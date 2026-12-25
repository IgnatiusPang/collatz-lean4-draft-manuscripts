/* Collatz Wall Observatory: Interactive App Controller
 * Classic non-module script attached via window.CollatzObservatory.
 */
(function () {
  "use strict";

  var root = window.CollatzObservatory;
  var D = root.DATA;
  var M = root.MATH;
  var V = root.VIZ;

  var state = {
    activeTab: "map",
    selectedNodeId: "wall-1b",
    w1: { L: 10, B: 4, filterMode: "all", cOffset: 1, exciseAllOnes: false, rayA: 1 },
    phase: {
      landmarkId: "k620",
      cursorPt: { rho2: D.FRONTIER.rho620, rho3: 0.0247852373 },
      presetId: "3x+1@703",
      seed: "703",
      a: 3,
      c: 1,
      showSoliton: true
    },
    w3: { p: 3, r: 3, s: 1.0, A: "inf", c: 1, condKey: "3:3", cycleWord: "11010" },
    atlas: { query: "", wall: "ALL", mech: "ALL" },
    pgChecked: {}
  };

  var lastW1Analysis = null;
  var lastRayData = null;
  var lastOrbitData = null;
  var lastMitmData = null;
  var lastKirchRes = null;
  var lastWall3Frontier = null;
  var lastWall3Power653 = null;
  var lastWall3Dv666 = null;

  function $(id) {
    return document.getElementById(id);
  }

  function escapeHtml(s) {
    return String(s)
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  /* ---------------- Tab Navigation ---------------- */

  function switchTab(tabId) {
    state.activeTab = tabId;
    var btns = document.querySelectorAll(".tab-btn");
    btns.forEach(function (btn) {
      var active = btn.getAttribute("data-tab") === tabId;
      btn.classList.toggle("active", active);
      btn.setAttribute("aria-selected", active ? "true" : "false");
    });
    var panels = document.querySelectorAll(".tab-panel");
    panels.forEach(function (p) {
      p.classList.toggle("active", p.id === "tab-" + tabId);
    });
    /* Defer redraw one frame so newly visible container has true width */
    requestAnimationFrame(function () {
      renderActiveTab();
    });
  }

  function applyDeepLink(action) {
    if (!action) return;
    if (action.tab === "wall1") {
      if (action.L !== undefined) { state.w1.L = action.L; $("w1-L").value = String(action.L); }
      if (action.filterMode) { state.w1.filterMode = action.filterMode; $("w1-filter").value = action.filterMode; }
      if (action.cOffset !== undefined) { state.w1.cOffset = action.cOffset; $("w1-offset").value = String(action.cOffset); }
      if (action.exciseAllOnes !== undefined) { state.w1.exciseAllOnes = action.exciseAllOnes; $("w1-excise").checked = action.exciseAllOnes; }
    } else if (action.tab === "phase") {
      if (action.landmark) {
        state.phase.landmarkId = action.landmark;
        var lm = D.PHASE_LANDMARKS.find(function (l) { return l.id === action.landmark; });
        if (lm) state.phase.cursorPt = { rho2: lm.rho2, rho3: lm.rho3 };
      }
      if (action.preset) {
        var pr = D.ORBIT_PRESETS.find(function (o) { return o.id === action.preset; });
        if (pr) {
          state.phase.presetId = pr.id;
          state.phase.seed = pr.seed;
          state.phase.a = pr.a;
          state.phase.c = pr.c;
          $("orbit-preset").value = pr.id;
          $("orbit-custom-seed").value = pr.seed;
        }
      }
      if (action.showSoliton !== undefined) {
        state.phase.showSoliton = action.showSoliton;
        $("orbit-soliton-toggle").checked = action.showSoliton;
      }
    } else if (action.tab === "wall3") {
      if (action.p !== undefined) { state.w3.p = action.p; $("k-p").value = String(action.p); }
      if (action.r !== undefined) {
        state.w3.r = action.r;
        syncKirchhoffRBounds();
        $("k-r").value = String(state.w3.r);
      }
      if (action.s !== undefined) { state.w3.s = action.s; $("k-s").value = String(action.s); }
      if (action.A !== undefined) { state.w3.A = action.A; $("k-A").value = String(action.A); }
      if (action.c !== undefined) { state.w3.c = action.c; $("k-c").value = String(action.c); }
      if (action.cycleWord) { state.w3.cycleWord = action.cycleWord; $("seam-word").value = action.cycleWord; }
    }
    switchTab(action.tab || "map");
  }

  /* ---------------- Tab 1: Wall Map ---------------- */

  function renderWallMapTab() {
    V.renderWallMapSVG($("wall-map-container"), state.selectedNodeId, function (nodeId) {
      state.selectedNodeId = nodeId;
      renderWallMapTab();
    });
    var node = D.WALL_MAP_NODES.find(function (n) { return n.id === state.selectedNodeId; }) || D.WALL_MAP_NODES[0];
    var badge = $("insp-badge");
    if (node.kind === "wall") {
      badge.className = "badge badge-orange";
      badge.textContent = node.wallTag + " | OPEN";
    } else if (node.kind === "pillar") {
      badge.className = "badge badge-teal";
      badge.textContent = node.tag + " | SOLVED";
    } else {
      badge.className = "badge badge-blue";
      badge.textContent = node.tag + " | REDUCTION";
    }
    $("insp-title").textContent = node.title;
    $("insp-equation").textContent = node.equation || node.subtitle;
    $("insp-why").textContent = node.whyStalled || node.summary;
    $("insp-clue").textContent = node.clueSummary || "This pillar is already proved unconditionally with zero sorry axioms in Lean v4.36.0. Click one of the five orange Open Walls to see how it constrains the remaining gap.";
    $("insp-lean").textContent = (node.leanAnchors || []).join("; ");
    $("insp-de").textContent = (node.deIds && node.deIds.length) ? node.deIds.join(", ") : "Solved (no open barrier)";

    var openBtn = $("insp-open-lab");
    if (node.presetAction) {
      openBtn.style.display = "inline-block";
      openBtn.textContent = "Open " + node.wallTag + " Live Lab";
      openBtn.onclick = function () { applyDeepLink(node.presetAction); };
    } else {
      openBtn.style.display = "none";
    }
  }

  /* ---------------- Tab 2: Wall 1 Ballot & Fourier ---------------- */

  function renderWall1Tab() {
    var L = state.w1.L;
    var maxB = Math.max(2, L - 2);
    if (state.w1.B > maxB) state.w1.B = maxB;
    $("w1-B").max = String(maxB);
    $("w1-B").value = String(state.w1.B);
    $("w1-L-val").textContent = String(L);
    $("w1-B-val").textContent = String(state.w1.B);

    var res = M.analyseBallotSpectrum(L, state.w1.cOffset, state.w1.filterMode, state.w1.exciseAllOnes, state.w1.B);
    lastW1Analysis = res;

    $("m-w1-count").textContent = res.count + " / " + (res.boundaryFrac * 100).toFixed(1) + "%";
    $("m-w1-parseval").textContent = (res.reOddFrac * 100).toFixed(2) + "% / " + (res.imOddFrac * 100).toFixed(2) + "%";
    $("m-w1-impair").textContent = res.imCancel.toFixed(4) + " (err " + res.imIdentityErr.toExponential(1) + ")";
    $("m-w1-spike").textContent = res.boundarySpikeMag.toFixed(5);
    $("m-w1-poisson").textContent = res.sVar.toFixed(3) + " >= " + res.slidePoissonFloor.toFixed(3);
    $("m-w1-halo").textContent = (res.haloEnergyFrac * 100).toFixed(1) + "%";

    V.renderBallotConeCanvas($("canvas-ballot-cone"), res);
    V.renderResidueCircleCanvas($("canvas-residue-circle"), res);
    V.renderFourierMellinCanvas($("canvas-fourier-mellin"), res);

    var ray = M.analyseCompositeRayAndUnwrappedPoly(res, state.w1.rayA);
    lastRayData = ray;
    $("m-ray-adams").textContent = ray.adamsErr.toExponential(1);
    $("m-ray-recip").textContent = ray.reciprocityErr.toExponential(1);
    $("m-ray-minz").textContent = ray.minZPos + " / " + ray.minZNeg;
    $("m-ray-dom").textContent = (ray.lowestTermDomFrac * 100).toFixed(1) + "%";
    V.renderCompositeRayPhasorCanvas($("canvas-ray-phasor"), ray);
  }

  /* ---------------- Tab 3: Wall 1C Phase & Carries ---------------- */

  function initPhaseControls() {
    var lmBar = $("phase-landmarks");
    lmBar.innerHTML = "";
    D.PHASE_LANDMARKS.forEach(function (lm) {
      var btn = document.createElement("button");
      btn.type = "button";
      btn.className = "lm-btn";
      btn.setAttribute("data-lm", lm.id);
      btn.textContent = lm.label;
      btn.addEventListener("click", function () {
        state.phase.landmarkId = lm.id;
        state.phase.cursorPt = { rho2: lm.rho2, rho3: lm.rho3 };
        renderPhaseTab();
      });
      lmBar.appendChild(btn);
    });

    var sel = $("orbit-preset");
    sel.innerHTML = "";
    D.ORBIT_PRESETS.forEach(function (pr) {
      var opt = document.createElement("option");
      opt.value = pr.id;
      opt.textContent = pr.label + " (" + pr.role + ")";
      sel.appendChild(opt);
    });
    sel.value = state.phase.presetId;

    var pCanvas = $("canvas-phase-2d");
    pCanvas.addEventListener("click", function (ev) {
      var rect = pCanvas.getBoundingClientRect();
      var pad = { l: 56, r: 22, t: 30, b: 46 };
      var x = ev.clientX - rect.left - pad.l;
      var y = ev.clientY - rect.top - pad.t;
      var pw = rect.width - pad.l - pad.r;
      var ph = rect.height - pad.t - pad.b;
      if (x >= 0 && x <= pw && y >= 0 && y <= ph) {
        var r2 = (x / pw) * 0.165;
        var r3 = (1 - y / ph) * 0.145;
        state.phase.landmarkId = "";
        state.phase.cursorPt = { rho2: Math.max(0, r2), rho3: Math.max(0, Math.min(r2, r3)) };
        renderPhaseTab();
      }
    });
  }

  function renderPhaseTab() {
    var pt = state.phase.cursorPt;
    var g = M.gammaStar(pt.rho2, pt.rho3);
    var ent = M.sliceEntropy2D(pt.rho2, pt.rho3);
    var badge = $("phase-status-badge");
    if (g > 1e-6) {
      badge.className = "badge badge-teal";
      badge.textContent = "Subcritical (exp. decay)";
    } else if (g < -1e-6) {
      badge.className = "badge badge-orange";
      badge.textContent = "Supercritical (DE-0267 spikes)";
    } else {
      badge.className = "badge badge-blue";
      badge.textContent = "Critical Boundary";
    }

    document.querySelectorAll(".lm-btn").forEach(function (b) {
      b.classList.toggle("active", b.getAttribute("data-lm") === state.phase.landmarkId);
    });

    var lm = D.PHASE_LANDMARKS.find(function (l) { return l.id === state.phase.landmarkId; });
    $("phase-readout").textContent =
      "rho_2 = " + pt.rho2.toFixed(6) +
      " | rho_3 = " + pt.rho3.toFixed(6) +
      " | Gamma* = " + (g >= 0 ? "+" : "") + g.toFixed(6) +
      " | H = " + (Number.isNaN(ent) ? "infeasible" : ent.toFixed(5) + " bits/L") +
      (lm ? "\n" + lm.label + ": " + lm.note : "");

    V.renderPhaseDiagram2DCanvas($("canvas-phase-2d"), pt, state.phase.landmarkId);

    var orb = M.traceShortcutOrbit(state.phase.seed, state.phase.a, state.phase.c, 80);
    lastOrbitData = orb;
    $("m-orb-steps").textContent = String(orb.rows.length);
    $("m-orb-carry").textContent = (orb.carryDensity * 100).toFixed(1) + "%";
    $("m-orb-hmin").textContent = orb.hMin > 0 ? String(orb.hMin) : "-";
    $("m-orb-h2").textContent = String(orb.shortPairCount);
    $("m-orb-exit").textContent = orb.strictBallotExit > 0 ? "t = " + orb.strictBallotExit : "None in trace";

    var prObj = D.ORBIT_PRESETS.find(function (o) { return o.id === state.phase.presetId && o.seed === state.phase.seed; });
    $("orbit-note").textContent = prObj
      ? prObj.note
      : ("Custom orbit for " + orb.a + "x " + (orb.c >= 0 ? "+ " : "- ") + Math.abs(orb.c) + " starting at " + orb.seed + ".");

    V.renderCarryMatrixCanvas($("canvas-carry-matrix"), orb, state.phase.showSoliton);

    var mitm = M.analyseMitmLocksAndSUnitChain(orb);
    lastMitmData = mitm;
    var okAll = mitm.pastViolations === 0 && mitm.futureViolations === 0 && mitm.chainViolations === 0;
    var mb = $("mitm-status-badge");
    mb.className = okAll ? "badge badge-teal" : "badge badge-orange";
    mb.textContent = okAll ? "0 Violations (Exact)" : "Violation Detected";
    $("m-mitm-both").textContent = mitm.bothLockedCount + " / " + Math.max(0, mitm.locks.length);
    $("m-mitm-pv").textContent = String(mitm.pastViolations);
    $("m-mitm-fv").textContent = String(mitm.futureViolations);
    $("m-mitm-chains").textContent = String(mitm.chainCount);
    $("m-mitm-cv").textContent = String(mitm.chainViolations);
    $("mitm-chain-eqs").textContent = mitm.chainEqs.length
      ? mitm.chainEqs.join("\n")
      : "No complete run-pair transitions inside current trace.";
    V.renderMitmLockCanvas($("canvas-mitm-lock"), mitm);
  }

  /* ---------------- Tab 4: Wall 2 & 3 Kirchhoff & Seam2B ---------------- */

  function syncKirchhoffRBounds() {
    var p = state.w3.p;
    var rMax = p === 3 ? 5 : (p === 5 ? 3 : 2);
    if (state.w3.r > rMax) state.w3.r = rMax;
    $("k-r").max = String(rMax);
    $("k-r").value = String(state.w3.r);
  }

  function renderTminTable() {
    var tb = $("tmin-tbody");
    tb.innerHTML = D.TMIN_TABLE.map(function (row) {
      return "<tr>" +
        "<td class=\"id-cell\">" + row.m + "</td>" +
        "<td class=\"id-cell\">" + row.tMin.toFixed(6) + "</td>" +
        "<td class=\"id-cell\">" + (row.tMacro !== null ? row.tMacro.toFixed(6) : "-") + "</td>" +
        "<td class=\"id-cell\">" + (row.klExp !== null ? row.klExp.toFixed(6) : "-") + "</td>" +
        "</tr>";
    }).join("");
  }

  function renderSeam2B() {
    var res = M.analyseCycleWord(state.w3.cycleWord);
    var badge = $("seam-badge");
    var out = $("seam-output");
    if (!res.valid) {
      badge.className = "badge badge-orange";
      badge.textContent = "Invalid Word";
      out.textContent = res.error;
      return;
    }
    if (res.isTrivial) {
      badge.className = "badge badge-teal";
      badge.textContent = "Trivial Integer Cycle";
    } else if (res.isInteger) {
      badge.className = "badge badge-teal";
      badge.textContent = "Nontrivial Integer Cycle";
    } else {
      badge.className = "badge badge-orange";
      badge.textContent = "Rational Pseudo-Cycle";
    }
    var msg =
      "w = " + res.word + "   (S = " + res.S + ", m = " + res.m + ", m/S = " + res.oddFrac.toFixed(5) + " < log_3(2) = " + M.ALPHA_BALLOT.toFixed(5) + ")\n" +
      "C(w) = " + res.C + "\n" +
      "D = 2^S - 3^m = " + res.D + "   (mod 3 = " + res.dMod3 + ", mod 4 = " + res.dMod4 + ")\n" +
      "gcd(C, D) = " + res.gcd + "   =>   x_0 = " + res.num + " / " + res.den + "  (~" + res.x0Approx.toFixed(6) + ")\n" +
      "Cycle min (rotation t=" + res.minRot + "): x_min = " + res.minNum + " / " + res.den + "  (~" + res.xMinApprox.toFixed(6) + ")";
    out.textContent = msg;
  }

  function renderWall3Tab() {
    syncKirchhoffRBounds();
    $("k-r-val").textContent = String(state.w3.r);
    $("k-s-val").textContent = state.w3.s.toFixed(2);

    var kRes = M.computeKirchhoffOperator(state.w3.p, state.w3.r, state.w3.s, state.w3.A, state.w3.c);
    lastKirchRes = kRes;

    $("m-k-lam").textContent = kRes.lambda.toFixed(5);
    $("m-k-res").textContent = kRes.rank1ResAtR.toExponential(2);
    $("m-k-corner").textContent = "y=" + kRes.yStar + " (" + kRes.cornerVal.toFixed(2) + "x)";
    $("m-k-dead").textContent = kRes.deadCosets.length > 0
      ? kRes.deadCosets.length + " ({" + kRes.deadCosets.slice(0, 4).join(",") + (kRes.deadCosets.length > 4 ? ".." : "") + "})"
      : "0 (all > 0)";
    $("m-k-crit").textContent =
      (kRes.sSing !== null ? kRes.sSing.toFixed(3) : "none") + " / " +
      (kRes.sStar !== null ? kRes.sStar.toFixed(3) : "subcrit");
    $("m-k-fid").textContent = kRes.fidelityExact ? "Exact (ord|A)" : "Broken (ord=" + kRes.ord2p + ")";

    V.renderKirchhoffVectorsCanvas($("canvas-kirch-vec"), kRes);
    var kpInfo = M.computeKahanePeyriereProfile(state.w3.p, state.w3.s);
    V.renderKirchhoffPhaseCanvas($("canvas-kirch-phase"), kRes, kpInfo);
    V.renderNilpotencyCanvas($("canvas-kirch-nilp"), kRes);
    renderTminTable();
    renderWall3FrontierSection(kRes, kpInfo);
    renderSeam2B();
  }

  function renderWall3FrontierSection(kRes, kpInfo) {
    var parts = String(state.w3.condKey || "3:3").split(":");
    var cp = Number(parts[0]) || 3;
    var ck = Number(parts[1]) || 3;
    var condData = M.computeConductorShiftAnalysis(cp, state.w3.c, ck, state.w3.s);
    var bellData = M.solveExactBellmanEigenmeasure(state.w3.p, state.w3.c, state.w3.p === 5 ? 2 : 3, state.w3.s);
    lastWall3Frontier = { kp: kpInfo, conductor: condData, bellman: bellData };

    var kpEl = $("m-w3-kp");
    if (kpEl) {
      kpEl.textContent = kpInfo.alphaKP.toFixed(4) + (kpInfo.alphaKP > 1 ? " (>1 unfrozen)" : " (<1 frozen)");
    }
    var lqEl = $("m-w3-lq");
    if (lqEl) {
      lqEl.textContent = kpInfo.lam34Pow43.toFixed(4) + (kpInfo.lt3940 ? " (< 39/40)" : " (> 1!)");
    }
    var belEl = $("m-w3-bellman");
    if (belEl) {
      belEl.textContent = bellData.rhoNL.toFixed(4) + " / " + bellData.eqErr.toExponential(1);
    }
    var nilpEl = $("m-w3-nilp");
    if (nilpEl) {
      nilpEl.textContent = condData.nilpErr.toExponential(1) + " / " + condData.orthErr.toExponential(1);
    }
    var badge = $("t4-tm-badge");
    if (badge) {
      badge.className = kpInfo.alphaKP > 1 ? "badge badge-orange" : "badge badge-teal";
      badge.textContent = kpInfo.alphaKP > 1
        ? "p=" + kpInfo.p + " Unfrozen (TV -> 1 if mu < 1)"
        : "p=" + kpInfo.p + " Frozen Below alpha=1";
    }

    V.renderWall3SingularityCanvas($("canvas-w3-singularity"), D.WALL3_FRONTIER_DATA, kpInfo, state.w3.p);
    V.renderConductorShiftCanvas($("canvas-w3-conductor"), condData, D.WALL3_FRONTIER_DATA.convolutionRegimes651);
    renderWall3Power653Section();
    renderWall3DoobDv666Section();
    renderTwoMap648Card(kRes, bellData, condData);
  }

  function renderWall3Power653Section() {
    var ps = M.computePowerScalingCheck653(state.w3.p, state.w3.c, state.w3.s);
    lastWall3Power653 = ps;

    var b10El = $("m-w3-b10");
    if (b10El) {
      var lad = D.WALL3_FRONTIER_DATA.bellmanLadder653;
      b10El.textContent = state.w3.p === 5
        ? "p=5 B7: " + lad.p5.muB[lad.p5.muB.length - 1].toFixed(6)
        : lad.p3.muB[lad.p3.muB.length - 1].toFixed(6);
    }
    var powEl = $("m-w3-pow653");
    if (powEl) {
      powEl.textContent = ps.margin.toExponential(2) + (ps.powerScalingOk ? " (PASS)" : " (FAIL)");
    }
    var badge653 = $("t4-653-badge");
    if (badge653) {
      badge653.className = ps.powerScalingOk ? "badge badge-orange" : "badge badge-teal";
      badge653.textContent = ps.powerScalingOk
        ? "N1: 1/B Fit R^2=0.997"
        : "Check #653 Margin";
    }
    var live653 = $("t4-653-live");
    if (live653) {
      var psData = D.WALL3_FRONTIER_DATA.bellmanLadder653.powerScalingB3;
      var fbNote = ps.isFallback ? " [fallback from p=" + state.w3.p + "]" : "";
      var ineqStr = ps.alpha <= 1.0
        ? "R(1)^a = " + ps.lhs.toFixed(6) + " <= R(a) = " + ps.rhs.toFixed(6)
        : "R(a)^(1/a) = " + ps.lhs.toFixed(6) + " <= R(1) = " + ps.rhs.toFixed(6);
      live653.textContent =
        "Live #653 Power-Scaling Check (p=" + ps.p + ", B=" + ps.B + ", a=" + ps.alpha.toFixed(2) + ")" + fbNote + "\n" +
        ineqStr + "   |   margin = " + ps.margin.toExponential(3) +
        "   |   deltaLog = " + ps.deltaLog.toFixed(6) + "\n" +
        "G(a)=log(R)/a = " + ps.gAlpha.toFixed(6) +
        "  vs  G(1) = " + ps.gOne.toFixed(6) +
        "   |   B4 pointwise: " + psData.b4ChecksPassed + "/" + psData.b4ChecksPassed +
        " ok (max " + psData.b4MaxRatio.toFixed(6) + ")   |   p=3 B12=0.917079";
    }

    V.renderBellmanLadderCanvas($("canvas-w3-ladder"), D.WALL3_FRONTIER_DATA, state.w3.p);
    V.renderPowerScalingAndTailCanvas($("canvas-w3-power653"), D.WALL3_FRONTIER_DATA, state.w3.p);
  }

  function renderWall3DoobDv666Section() {
    var dv = M.computeDoobDvAnalysis666(state.w3.p, state.w3.c);
    lastWall3Dv666 = dv;

    var qmEl = $("m-w3-qmax");
    if (qmEl) qmEl.textContent = dv.qMax.toFixed(4) + " / " + dv.rhoInvPowB.toFixed(2);
    var qklEl = $("m-w3-qkl");
    if (qklEl) qklEl.textContent = dv.klQPi.toFixed(4) + " / " + dv.tvQPi.toFixed(4);
    var dvEl = $("m-w3-dv");
    if (dvEl) dvEl.textContent = dv.klFull.toFixed(4) + " / " + Math.max(dv.dvErr, dv.feResidual).toExponential(1);
    var mrEl = $("m-w3-mrev");
    if (mrEl) mrEl.textContent = dv.vBar.toFixed(2) + " / " + dv.phi1.toFixed(3) + " / " + dv.wrappedProb.toExponential(1);

    var b666 = $("t4-666-badge");
    if (b666) {
      b666.className = dv.allOk ? "badge badge-orange" : "badge badge-teal";
      b666.textContent = dv.allOk
        ? "Zero-Gap DV & Free Energy (#667) | 3 Routes"
        : "Check #666/#667 Parity";
    }
    var live666 = $("t4-666-live");
    if (live666) {
      var fb666 = dv.isFallback ? " [fallback from p=" + state.w3.p + "]" : "";
      live666.textContent =
        "Live #664-#667 Audit (p=" + dv.p + ", B=" + dv.B + ", a=1.00, N=" + dv.nStates + ")" + fb666 +
        " | rho_B = " + dv.rho.toFixed(6) + "\n" +
        "#664: q_max=" + dv.qMax.toFixed(4) + " <= rho^-B=" + dv.rhoInvPowB.toFixed(4) +
        " | 2*TV^2=" + (2 * dv.tvQPi * dv.tvQPi).toFixed(5) + " <= KL=" + dv.klQPi.toFixed(5) +
        " <= B*log(1/rho)=" + dv.bLogInvRho.toFixed(5) + "\n" +
        "#666: KL_full=" + dv.klFull.toFixed(6) + " = KL_Mrev(" + dv.klMrev.toFixed(6) + ") + E[-log th](" +
        dv.eLogTheta.toExponential(2) + ") | dvErr=" + dv.dvErr.toExponential(1) +
        " | nilpErr=" + dv.revNilpErr.toExponential(1) +
        " | pinsk: " + dv.pinskLhs.toFixed(5) + " <= " + dv.klInc.toFixed(5) + "\n" +
        "#667: v_bar=" + dv.vBar.toFixed(4) + " | H_rate=" + dv.hRate.toFixed(4) +
        " | exc=" + dv.nonGeomExcess.toFixed(4) + " | phi_1=" + dv.phi1.toFixed(4) +
        " >= " + dv.pinskerFloor667.toFixed(4) + " | wrap=" + dv.wrappedProb.toExponential(2) +
        " <= " + dv.wrappedCap.toExponential(2) + " | kpDeriv=" + dv.kpDeriv1.toFixed(4) +
        " | feErr=" + dv.feResidual.toExponential(1);
    }

    V.renderDoobQuotientCanvas($("canvas-w3-doob664"), D.WALL3_FRONTIER_DATA, state.w3.p);
    V.renderDonskerVaradhan666Canvas($("canvas-w3-dv666"), D.WALL3_FRONTIER_DATA, state.w3.p);
  }

  function renderTwoMap648Card(kRes, bellData, condData) {
    var tm = D.TWO_MAP_TRANSFER_DATA;
    if (!tm) return;
    var p = state.w3.p;
    var s = state.w3.s;
    var sStar = tm.criticalSlopes625[p];
    var capMu1 = (Math.pow(2, s) - 1) / Math.pow(p, s);
    var compFloor = 1 - capMu1;
    var liveBox = $("t4-tm-live");
    if (liveBox) {
      liveBox.textContent =
        "Selected (p=" + p + ", s=" + s.toFixed(2) + ") | #625 s_*(" + p + ") = " +
        (sStar !== undefined ? sStar.toFixed(6) : (kRes.sStar !== null ? kRes.sStar.toFixed(6) : "subcrit")) +
        " | #648 level-2 cap (mu=1): " + capMu1.toFixed(6) +
        " (comp >= " + compFloor.toFixed(6) + ")\n" +
        "Live Bellman (p=" + bellData.p + ", B=" + bellData.B + "): rho_NL=" + bellData.rhoNL.toFixed(6) +
        " | mu=" + bellData.muOpt.toFixed(6) +
        " | TV=" + bellData.tvHaar.toFixed(4) +
        " | KL=" + bellData.klHaar.toFixed(4) +
        " | L^2=" + bellData.l2NormSq.toFixed(4) +
        " | #651 c0Err=" + condData.c0Err.toExponential(1) +
        " shiftErr=" + condData.maxShiftErr.toExponential(1);
    }
    var tbody = $("t4-tm-tbody");
    if (tbody && !tbody.hasChildNodes()) {
      tm.diagnostics.forEach(function (r) {
        var tr = document.createElement("tr");
        tr.innerHTML =
          "<td>" + r.p + "</td>" +
          "<td>" + r.alpha.toFixed(r.alpha === 0.650919 ? 6 : 2) + "</td>" +
          "<td>" + r.maxB + "</td>" +
          "<td>" + r.rhoNl.toFixed(6) + "</td>" +
          "<td>" + r.maxResidHeur.toFixed(6) + "</td>" +
          "<td>" + r.muCertGlobal.toFixed(2) + "</td>" +
          "<td>" + r.hCondOverLogP.toFixed(6) + "</td>" +
          "<td>" + r.shellMass.toFixed(6) + "</td>";
        tbody.appendChild(tr);
      });
    }
  }

  function hydrateFrontierCounts() {
    var f = D.FRONTIER;
    var padDe = String(f.deTotal).padStart(4, "0");
    var padAf = String(f.afTotal).padStart(4, "0");
    var setText = function (id, txt) { var el = $(id); if (el) el.textContent = txt; };
    setText("kpi-lean-decls", f.leanDeclTotal + " Lean 4 Decls");
    setText("kpi-de-af", f.deTotal + " DE Barriers + " + f.afTotal + " AF");
    setText("tab-btn-atlas", "5. Barrier Atlas (" + f.deTotal + ")");
    setText("t1-lean-total", String(f.leanDeclTotal));
    setText("t1-lean-ver", f.leanVersion);
    setText("t1-lean-sb", String(f.leanSbDecls));
    setText("t1-lean-pt", String(f.leanPtDecls));
    setText("t1-comp-cnt", String(f.comparatorTheorems));
    setText("t1-de-total", String(f.deTotal));
    setText("t1-de-range", "DE-0001..DE-" + padDe);
    setText("t5-atlas-heading", "How to Read " + f.deTotal + " Dead Ends & The Six Universal Anti-Mirage Lessons");
    setText("t5-de-total", String(f.deTotal));
    setText("t5-chart-total", String(f.deTotal));
    setText("t5-landmark-total", String(D.BARRIER_ENTRIES.length));
    setText("t5-af-total", String(f.afTotal));
    var foot = $("footer-frontier");
    if (foot) {
      foot.innerHTML =
        "Collatz Wall Observatory &amp; Clue Workbench | Grounded in <code>collatz-lean4-draft-manuscripts</code> (<code>" +
        f.leanDeclTotal + "</code> Lean 4 declarations, <code>DE-0001..DE-" + padDe +
        "</code>, <code>AF-0001..AF-" + padAf + "</code>) | Zero CDN, offline-ready";
    }
  }

  /* ---------------- Tab 5: Barrier Atlas ---------------- */

  function renderAtlasTab() {
    V.renderAtlasTaxonomyCanvas($("canvas-atlas-tax"), D.BARRIER_FAMILIES);
    var q = state.atlas.query.trim().toLowerCase();
    var wf = state.atlas.wall;
    var mf = state.atlas.mech;

    var rows = D.BARRIER_ENTRIES.filter(function (e) {
      if (wf !== "ALL" && e.wall !== wf) return false;
      if (mf !== "ALL" && e.mechanism !== mf) return false;
      if (q) {
        var hay = (e.id + " " + e.wall + " " + e.mechanism + " " + e.title + " " + e.killSummary + " " + e.ruleOut + " " + e.leanRef).toLowerCase();
        if (hay.indexOf(q) === -1) return false;
      }
      return true;
    });

    $("atlas-count-pill").textContent = rows.length + " / " + D.BARRIER_ENTRIES.length + " landmark entries";
    $("atlas-tbody").innerHTML = rows.map(function (e) {
      return "<tr>" +
        "<td class=\"id-cell\">" + escapeHtml(e.id) + "</td>" +
        "<td><span class=\"badge badge-blue\">" + escapeHtml(e.wall) + "</span></td>" +
        "<td>" + escapeHtml(e.mechanism) + "</td>" +
        "<td><strong>" + escapeHtml(e.title) + "</strong></td>" +
        "<td>" + escapeHtml(e.killSummary) + "</td>" +
        "<td><code>" + escapeHtml(e.leanRef) + "</code></td>" +
        "</tr>";
    }).join("");
  }

  /* ---------------- Tab 6: Clue Engine & Paper-Gate ---------------- */

  function renderCluesTab() {
    var pgList = $("paper-gate-list");
    if (!pgList.hasChildNodes()) {
      D.PAPER_GATE_QUESTIONS.forEach(function (q) {
        var lbl = document.createElement("label");
        lbl.className = "pg-item";
        var cb = document.createElement("input");
        cb.type = "checkbox";
        cb.id = q.id;
        cb.checked = Boolean(state.pgChecked[q.id]);
        cb.addEventListener("change", function () {
          state.pgChecked[q.id] = cb.checked;
          updatePaperGateVerdict();
        });
        var wrap = document.createElement("span");
        wrap.className = "pg-text";
        var title = document.createElement("span");
        title.className = "pg-title";
        title.textContent = q.label;
        wrap.appendChild(title);
        if (q.explain) {
          var sub = document.createElement("span");
          sub.className = "pg-sub";
          sub.textContent = q.explain;
          wrap.appendChild(sub);
        }
        lbl.appendChild(cb);
        lbl.appendChild(wrap);
        pgList.appendChild(lbl);
      });
    } else {
      D.PAPER_GATE_QUESTIONS.forEach(function (q) {
        var el = $(q.id);
        if (el) el.checked = Boolean(state.pgChecked[q.id]);
      });
    }
    updatePaperGateVerdict();

    var grid = $("clues-grid");
    if (!grid.hasChildNodes()) {
      D.SOLVER_CLUES.forEach(function (c) {
        var card = document.createElement("div");
        card.className = "card clue-card";
        card.innerHTML =
          "<div>" +
          "<span class=\"badge badge-teal\">" + escapeHtml(c.wall) + " | " + escapeHtml(c.status) + "</span>" +
          "<h3>" + escapeHtml(c.title) + "</h3>" +
          "<p>" + escapeHtml(c.why) + "</p>" +
          "<p class=\"muted-note\"><strong>Live test:</strong> " + escapeHtml(c.experiment) + "</p>" +
          "</div>";
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "btn btn-primary btn-sm";
        btn.textContent = c.buttonLabel;
        btn.addEventListener("click", function () { applyDeepLink(c.deepLink); });
        card.appendChild(btn);
        grid.appendChild(card);
      });
    }
  }

  function updatePaperGateVerdict() {
    var missing = D.PAPER_GATE_QUESTIONS.filter(function (q) {
      return !state.pgChecked[q.id];
    });
    var box = $("paper-gate-verdict");
    if (missing.length === 0) {
      box.className = "verdict-box verdict-open";
      box.innerHTML = "<strong>VERDICT: GENUINELY OPEN FRONTIER CANDIDATE (7/7 PASSED)</strong><br>" +
        "Your mechanism clears the repository's 7 pre-flight falsification gates. Next step: test exact identities at small L against 3x-1, 3x+5, 3x+9, and matched random nulls before investing in Lean 4.";
    } else {
      var first = missing[0];
      box.className = "verdict-box verdict-blocked";
      box.innerHTML = "<strong>VERDICT: BLOCKED (" + (D.PAPER_GATE_QUESTIONS.length - missing.length) + "/7 PASSED)</strong><br>" +
        "First failing gate: <strong>" + escapeHtml(first.label) + "</strong><br>" +
        escapeHtml(first.failMsg) + "<br><em>Reference:</em> <code>" + escapeHtml(first.failRef) + "</code>";
    }
  }

  function renderActiveTab() {
    if (state.activeTab === "map") renderWallMapTab();
    else if (state.activeTab === "wall1") renderWall1Tab();
    else if (state.activeTab === "phase") renderPhaseTab();
    else if (state.activeTab === "wall3") renderWall3Tab();
    else if (state.activeTab === "atlas") renderAtlasTab();
    else if (state.activeTab === "clues") renderCluesTab();
  }

  /* ---------------- Wire Events & Bootstrap ---------------- */

  function bindEvents() {
    document.querySelectorAll(".tab-btn").forEach(function (btn) {
      btn.addEventListener("click", function () {
        switchTab(btn.getAttribute("data-tab"));
      });
    });

    $("theme-toggle").addEventListener("click", function () {
      var cur = document.documentElement.getAttribute("data-theme");
      var next = cur === "light" ? "dark" : "light";
      document.documentElement.setAttribute("data-theme", next);
      $("theme-toggle").textContent = next === "light" ? "Dark Mode" : "Light Mode";
      renderActiveTab();
    });

    $("guides-toggle").addEventListener("click", function () {
      var hidden = document.body.classList.toggle("compact-guides");
      $("guides-toggle").textContent = hidden ? "Show Guides" : "Hide Guides";
      requestAnimationFrame(function () { renderActiveTab(); });
    });

    /* Guided Experiments: Tab 2 (Wall 1) */
    $("exp-w1-subshift").addEventListener("click", function () {
      state.w1.L = 10; $("w1-L").value = "10";
      state.w1.cOffset = 1; $("w1-offset").value = "1";
      state.w1.exciseAllOnes = false; $("w1-excise").checked = false;
      state.w1.filterMode = state.w1.filterMode === "no00" ? "no000" : "no00";
      $("w1-filter").value = state.w1.filterMode;
      $("exp-w1-feedback").textContent = state.w1.filterMode === "no00"
        ? "Now viewing 00-free (#615): watch the orange DE-0267 boundary spike drop! Click again for 000-free."
        : "Now viewing 000-free: the orange DE-0267 spike immediately jumps back up!";
      renderWall1Tab();
    });
    $("exp-w1-mirror").addEventListener("click", function () {
      state.w1.cOffset = state.w1.cOffset === -1 ? 1 : -1;
      $("w1-offset").value = String(state.w1.cOffset);
      $("exp-w1-feedback").textContent = state.w1.cOffset === -1
        ? "Switched to 3x - 1 (Foil 1a): residue clock flipped exactly across 2^L; Im pairing reversed sign!"
        : "Restored 3x + 1 (Collatz): outer 3 + 4Z support active.";
      renderWall1Tab();
    });
    $("exp-w1-ray5").addEventListener("click", function () {
      state.w1.rayA = 5; $("w1-ray-a").value = "5";
      $("exp-w1-feedback").textContent = "Loaded composite ray 5 * 3^v below: Adams err stays 0.0 and +1/-1 reflect vertically.";
      renderWall1Tab();
    });

    /* Guided Experiments: Tab 3 (Phase & Carries) */
    $("exp-p-wedge").addEventListener("click", function () {
      var lm = D.PHASE_LANDMARKS.find(function (l) { return l.id === "wedge"; });
      if (lm) {
        state.phase.landmarkId = "wedge";
        state.phase.cursorPt = { rho2: lm.rho2, rho3: lm.rho3 };
      }
      $("exp-p-feedback").textContent = "Selected #621 Wedge (0.11, 0.09): Gamma* > 0 (subcritical!) strictly past #620's 0.09564 limit.";
      renderPhaseTab();
    });
    $("exp-p-foil5").addEventListener("click", function () {
      state.phase.presetId = "3x-1@5";
      state.phase.seed = "5"; state.phase.a = 3; state.phase.c = -1;
      $("orbit-preset").value = "3x-1@5";
      $("orbit-custom-seed").value = "5";
      $("exp-p-feedback").textContent = "Tracing 3x - 1 @ 5 cycle: hits the exact 1/3 carry-active floor (#563) and stays locked.";
      renderPhaseTab();
    });
    $("exp-p-soliton").addEventListener("click", function () {
      state.phase.showSoliton = !state.phase.showSoliton;
      $("orbit-soliton-toggle").checked = state.phase.showSoliton;
      $("exp-p-feedback").textContent = state.phase.showSoliton
        ? "Showing #617's 2/3-stationary rational phantom wave beside the real binary orbit."
        : "Hidden #617 overlay: viewing raw binary carry ripples only.";
      renderPhaseTab();
    });

    /* Guided Experiments: Tab 4 (Wall 2 & 3) */
    $("exp-w3-kakutani").addEventListener("click", function () {
      state.w3.p = 3; state.w3.r = 4; state.w3.s = 1.0; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = "3"; syncKirchhoffRBounds(); $("k-r").value = "4";
      $("k-s").value = "1.00"; $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = "p=3, r=4, s=1: watch the orange Kakutani spike climb at y_* = 80 (3^4 - 1)!";
      renderWall3Tab();
    });
    $("exp-w3-dead7").addEventListener("click", function () {
      state.w3.p = 7; state.w3.r = 1; state.w3.s = 1.0; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = "7"; syncKirchhoffRBounds(); $("k-r").value = "1";
      $("k-s").value = "1.00"; $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = "p=7 has ord_7(2) = 3 < 6: purple dead cosets {3, 5, 6} receive exactly zero weight (#625)!";
      renderWall3Tab();
    });
    $("exp-w3-a3a4").addEventListener("click", function () {
      var nextA = state.w3.A === "4" ? "3" : "4";
      state.w3.p = 3; state.w3.r = 3; state.w3.s = 1.0; state.w3.A = nextA; state.w3.c = 1;
      $("k-p").value = "3"; syncKirchhoffRBounds(); $("k-r").value = "3";
      $("k-s").value = "1.00"; $("k-A").value = nextA; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = nextA === "4"
        ? "p=3, A=4: unique subcritical root s_*(4) = 0.6455 appears! Click again to compare A=3."
        : "p=3, A=3: strictly subcritical on all of (0, 1] with no root (#626 dichotomy).";
      renderWall3Tab();
    });
    $("exp-w3-kp").addEventListener("click", function () {
      var nextP = state.w3.p === 5 ? 3 : 5;
      state.w3.p = nextP; state.w3.s = 1.0; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = String(nextP); syncKirchhoffRBounds();
      $("k-s").value = "1.00"; $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = nextP === 3
        ? "p=3 at s=1: unfrozen (a_KP=1.355 > 1, L^q=1.155 > 1). Click again to compare p=5!"
        : "p=5 at s=1: already frozen (a_KP=0.794 < 1, L^q=0.975 < 39/40, past s_*(5)=0.651).";
      renderWall3Tab();
    });
    $("exp-w3-cond").addEventListener("click", function () {
      state.w3.condKey = "3:3";
      $("w3-cond-select").value = "3:3";
      $("exp-w3-feedback").textContent = "Loaded #651 matrix C_3 (18x54) for p=3, k=3: exact zero block forces W_imp^3 = 0 (~1e-16).";
      renderWall3Tab();
    });
    $("exp-w3-653").addEventListener("click", function () {
      state.w3.p = 3; state.w3.r = 3; state.w3.s = 0.80; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = "3"; syncKirchhoffRBounds(); $("k-r").value = "3";
      $("k-s").value = "0.80"; $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = "Set p=3, s=0.80: live #653 power scaling verified below, where R(0.8, B=8) = 1.01358 > 1 and B=12 reaches mu_12 = 0.917079.";
      renderWall3Tab();
    });
    $("exp-w3-666").addEventListener("click", function () {
      var nextP = state.w3.p === 5 ? 3 : 5;
      var nextR = nextP === 5 ? 2 : 3;
      state.w3.p = nextP; state.w3.r = nextR; state.w3.s = 1.00; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = String(nextP); syncKirchhoffRBounds(); $("k-r").value = String(nextR);
      $("k-s").value = "1.00"; $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = nextP === 3
        ? "p=3, B=3 (#664-#667): kpDeriv=-0.288 (unfrozen), v_bar=2.982, phi_1=0.165, flat q_max~1.43! Click again for Foil-2 p=5."
        : "p=5, B=2 (Foil 2): kpDeriv=+0.223 (frozen), v_bar=5.207, phi_1=1.062, KL_full=3.427 >> log 5 + log(40/39)!";
      renderWall3Tab();
    });
    $("w3-cond-select").addEventListener("change", function (e) {
      state.w3.condKey = e.target.value;
      renderWall3Tab();
    });

    /* Wall 1 */
    $("w1-L").addEventListener("input", function (e) { state.w1.L = Number(e.target.value); renderWall1Tab(); });
    $("w1-B").addEventListener("input", function (e) { state.w1.B = Number(e.target.value); renderWall1Tab(); });
    $("w1-filter").addEventListener("change", function (e) { state.w1.filterMode = e.target.value; renderWall1Tab(); });
    $("w1-offset").addEventListener("change", function (e) { state.w1.cOffset = Number(e.target.value); renderWall1Tab(); });
    $("w1-excise").addEventListener("change", function (e) { state.w1.exciseAllOnes = e.target.checked; renderWall1Tab(); });
    $("w1-ray-a").addEventListener("change", function (e) { state.w1.rayA = Number(e.target.value); renderWall1Tab(); });

    /* Phase & Carries */
    $("orbit-preset").addEventListener("change", function (e) {
      var pr = D.ORBIT_PRESETS.find(function (o) { return o.id === e.target.value; });
      if (pr) {
        state.phase.presetId = pr.id;
        state.phase.seed = pr.seed;
        state.phase.a = pr.a;
        state.phase.c = pr.c;
        $("orbit-custom-seed").value = pr.seed;
        renderPhaseTab();
      }
    });
    $("orbit-run-btn").addEventListener("click", function () {
      state.phase.seed = $("orbit-custom-seed").value.trim() || "27";
      renderPhaseTab();
    });
    $("orbit-soliton-toggle").addEventListener("change", function (e) {
      state.phase.showSoliton = e.target.checked;
      renderPhaseTab();
    });

    /* Wall 2 & 3 */
    $("k-p").addEventListener("change", function (e) { state.w3.p = Number(e.target.value); renderWall3Tab(); });
    $("k-r").addEventListener("input", function (e) { state.w3.r = Number(e.target.value); renderWall3Tab(); });
    $("k-s").addEventListener("input", function (e) { state.w3.s = Number(e.target.value); renderWall3Tab(); });
    $("k-A").addEventListener("change", function (e) { state.w3.A = e.target.value; renderWall3Tab(); });
    $("k-c").addEventListener("change", function (e) { state.w3.c = Number(e.target.value); renderWall3Tab(); });

    $("seam-eval-btn").addEventListener("click", function () {
      state.w3.cycleWord = $("seam-word").value;
      renderSeam2B();
    });
    document.querySelectorAll("[data-seam]").forEach(function (b) {
      b.addEventListener("click", function () {
        state.w3.cycleWord = b.getAttribute("data-seam");
        $("seam-word").value = state.w3.cycleWord;
        renderSeam2B();
      });
    });

    /* Atlas */
    $("atlas-search").addEventListener("input", function (e) { state.atlas.query = e.target.value; renderAtlasTab(); });
    $("atlas-wall-filter").addEventListener("change", function (e) { state.atlas.wall = e.target.value; renderAtlasTab(); });
    $("atlas-mech-filter").addEventListener("change", function (e) { state.atlas.mech = e.target.value; renderAtlasTab(); });

    /* Paper-Gate */
    $("pg-reset").addEventListener("click", function () {
      state.pgChecked = {};
      renderCluesTab();
    });
    $("pg-preset-fourier").addEventListener("click", function () {
      state.pgChecked = { "pg-horizon": true, "pg-arity": true };
      renderCluesTab();
    });
    $("pg-preset-lp").addEventListener("click", function () {
      state.pgChecked = { "pg-foil1a": true, "pg-phase": true, "pg-exactzero": true, "pg-horizon": true };
      renderCluesTab();
    });
    $("pg-preset-ideal").addEventListener("click", function () {
      state.pgChecked = {};
      D.PAPER_GATE_QUESTIONS.forEach(function (q) { state.pgChecked[q.id] = true; });
      renderCluesTab();
    });

    /* Responsive redraw */
    var resizeTimer = null;
    window.addEventListener("resize", function () {
      clearTimeout(resizeTimer);
      resizeTimer = setTimeout(function () {
        renderActiveTab();
      }, 90);
    });
  }

  /* Expose lightweight inspection hook for automated Playwright verification */
  root.getDebugSnapshot = function () {
    return {
      activeTab: state.activeTab,
      selectedNodeId: state.selectedNodeId,
      w1: lastW1Analysis ? {
        L: lastW1Analysis.L,
        count: lastW1Analysis.count,
        reFrac: lastW1Analysis.reFrac,
        imFrac: lastW1Analysis.imFrac,
        reOddFrac: lastW1Analysis.reOddFrac,
        imOddFrac: lastW1Analysis.imOddFrac,
        imIdentityErr: lastW1Analysis.imIdentityErr,
        windowReconErr: lastW1Analysis.windowReconErr,
        boundarySpikeMag: lastW1Analysis.boundarySpikeMag,
        sVar: lastW1Analysis.sVar,
        slidePoissonFloor: lastW1Analysis.slidePoissonFloor
      } : null,
      ray: lastRayData ? {
        oddA: lastRayData.oddA,
        adamsErr: lastRayData.adamsErr,
        reciprocityErr: lastRayData.reciprocityErr,
        minZPos: lastRayData.minZPos,
        minZNeg: lastRayData.minZNeg,
        lowestTermDomFrac: lastRayData.lowestTermDomFrac
      } : null,
      mitm: lastMitmData ? {
        L: lastMitmData.L,
        bothLockedCount: lastMitmData.bothLockedCount,
        pastViolations: lastMitmData.pastViolations,
        futureViolations: lastMitmData.futureViolations,
        chainCount: lastMitmData.chainCount,
        chainViolations: lastMitmData.chainViolations
      } : null,
      kirchhoff: lastKirchRes ? {
        p: lastKirchRes.p,
        r: lastKirchRes.r,
        s: lastKirchRes.s,
        aCap: lastKirchRes.aCap === Infinity ? "inf" : lastKirchRes.aCap,
        yStar: lastKirchRes.yStar,
        rank1ResAtR: lastKirchRes.rank1ResAtR,
        deadCosets: lastKirchRes.deadCosets,
        sStar: lastKirchRes.sStar,
        sSing: lastKirchRes.sSing
      } : null,
      wall3Frontier: lastWall3Frontier ? {
        kp: {
          p: lastWall3Frontier.kp.p,
          alphaKP: lastWall3Frontier.kp.alphaKP,
          lam34Pow43: lastWall3Frontier.kp.lam34Pow43,
          lt3940: lastWall3Frontier.kp.lt3940,
          inFrozenZone: lastWall3Frontier.kp.inFrozenZone
        },
        conductor: {
          p: lastWall3Frontier.conductor.p,
          k: lastWall3Frontier.conductor.k,
          orthErr: lastWall3Frontier.conductor.orthErr,
          c0Err: lastWall3Frontier.conductor.c0Err,
          maxShiftErr: lastWall3Frontier.conductor.maxShiftErr,
          nilpErr: lastWall3Frontier.conductor.nilpErr
        },
        bellman: {
          p: lastWall3Frontier.bellman.p,
          B: lastWall3Frontier.bellman.B,
          rhoNL: lastWall3Frontier.bellman.rhoNL,
          eqErr: lastWall3Frontier.bellman.eqErr,
          tvHaar: lastWall3Frontier.bellman.tvHaar,
          klHaar: lastWall3Frontier.bellman.klHaar,
          l2NormSq: lastWall3Frontier.bellman.l2NormSq
        }
      } : null,
      wall3Power653: lastWall3Power653 ? {
        p: lastWall3Power653.p,
        B: lastWall3Power653.B,
        alpha: lastWall3Power653.alpha,
        rA: lastWall3Power653.rA,
        r1: lastWall3Power653.r1,
        margin: lastWall3Power653.margin,
        deltaLog: lastWall3Power653.deltaLog,
        gAlpha: lastWall3Power653.gAlpha,
        gOne: lastWall3Power653.gOne,
        powerScalingOk: lastWall3Power653.powerScalingOk
      } : null,
      wall3Dv666: lastWall3Dv666 ? {
        p: lastWall3Dv666.p,
        B: lastWall3Dv666.B,
        qMax: lastWall3Dv666.qMax,
        klQPi: lastWall3Dv666.klQPi,
        tvQPi: lastWall3Dv666.tvQPi,
        revNilpErr: lastWall3Dv666.revNilpErr,
        klFull: lastWall3Dv666.klFull,
        klMrev: lastWall3Dv666.klMrev,
        eLogTheta: lastWall3Dv666.eLogTheta,
        dvErr: lastWall3Dv666.dvErr,
        mrevErr: lastWall3Dv666.mrevErr,
        vBar: lastWall3Dv666.vBar,
        hRate: lastWall3Dv666.hRate,
        nonGeomExcess: lastWall3Dv666.nonGeomExcess,
        phi1: lastWall3Dv666.phi1,
        pinskerFloor667: lastWall3Dv666.pinskerFloor667,
        wrappedProb: lastWall3Dv666.wrappedProb,
        feResidual: lastWall3Dv666.feResidual,
        fe667Ok: lastWall3Dv666.fe667Ok,
        pinsker664Ok: lastWall3Dv666.pinsker664Ok,
        dpOk: lastWall3Dv666.dpOk,
        pinsk666Ok: lastWall3Dv666.pinsk666Ok,
        foil2Ok: lastWall3Dv666.foil2Ok,
        allOk: lastWall3Dv666.allOk
      } : null,
      orbit: lastOrbitData ? {
        seed: lastOrbitData.seed,
        steps: lastOrbitData.rows.length,
        hMin: lastOrbitData.hMin,
        carryDensity: lastOrbitData.carryDensity
      } : null
    };
  };

  document.addEventListener("DOMContentLoaded", function () {
    hydrateFrontierCounts();
    initPhaseControls();
    bindEvents();
    renderWallMapTab();
  });
})();
