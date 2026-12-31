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
    mapQuadrantFilter: "all",
    flagship: { viewMode: "triptych", ladderScale: "log", contractGroup: "ALL", selectedContractId: "pt-2" },
    w1: { L: 10, B: 4, filterMode: "all", cOffset: 1, exciseAllOnes: false, rayA: 1 },
    phase: {
      landmarkId: "k620",
      cursorPt: { rho2: D.FRONTIER.rho620, rho3: 0.0247852373 },
      presetId: "3x+1@703",
      seed: "703",
      a: 3,
      c: 1,
      showSoliton: true,
      foilProps: { sign_blind: true, odd_c_cov: false, fixed_sunit: false, gowers_u: false },
      w1cFigView: "fig1",
      w1cSmPair: "7:4"
    },
    w3: {
      p: 3, r: 3, s: 1.0, A: "inf", c: 1, condKey: "3:3", cycleWord: "11010",
      sawRegime: "p3_a1", bindKey: "3:5",
      dphasePair: "p3", dphaseKey: "3:8", dphaseColor: "padic",
      dualPair: "p3", dualKey: "3:8",
      addFftKey: "5:2",
      v173View: "v182",
      w2RaceScale: "log"
    },
    atlas: { query: "", wall: "ALL", mech: "ALL", wallCluster: "ALL" },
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
  var lastWall3Q1Tower = null;
  var lastWall3Sawtooth = null;
  var lastWall3Binding = null;
  var lastWall3DoobPhase = null;
  var lastWall3DualNu = null;
  var lastWall3AdditiveFft = null;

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
      if (node.id === "wall-3") {
        badge.className = "badge badge-teal";
        badge.textContent = node.wallTag + " | " + node.tag;
      } else {
        badge.className = "badge badge-orange";
        badge.textContent = node.wallTag + " | OPEN";
      }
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
    renderFlagshipShowcase();
    renderLandscapeQuadrant();
  }

  function renderFlagshipShowcase() {
    var canvas = $("canvas-flagship-triptych");
    if (!canvas || !D.FLAGSHIP_SHOWCASE || !D.CHALLENGE_CONTRACTS) return;
    V.renderFlagshipShowcaseCanvas(canvas, D.FLAGSHIP_SHOWCASE, state.flagship.viewMode, state.flagship.ladderScale);
    var live = $("flagship-live-readout");
    if (live) {
      live.textContent =
        "v1.87.0 (1,101 = 762 SB + 339 PT decls, 32 Challenge.lean contracts, DE-0001..DE-0681) | " +
        "Panel: " + state.flagship.viewMode + " | Ladder scale: " + state.flagship.ladderScale + " | " +
        "p5_twin M=13: 2.205e-3 (SB #762 floor 632/1000, alpha_max < 9/7) | " +
        "0.050044 (PT #337) -> 0.07014 (rStation 498) -> 1.000 (Lundberg cliff) | " +
        "collatz_conjecture_closed=false, p5_twin_q1_closed_ours=false";
    }
    renderChallengeContracts();
  }

  function renderChallengeContracts() {
    var listEl = $("challenge-contracts-list");
    var detailEl = $("challenge-contract-detail");
    var cc = D.CHALLENGE_CONTRACTS;
    if (!listEl || !detailEl || !cc) return;
    var grp = state.flagship.contractGroup || "ALL";
    var shown = cc.contracts.filter(function (c) {
      return grp === "ALL" || c.group === grp;
    });
    var cntEl = $("challenge-contracts-count");
    if (cntEl) cntEl.textContent = shown.length + " / " + cc.contracts.length + " contracts";

    var selected = shown.find(function (c) { return c.id === state.flagship.selectedContractId; }) || shown[0];
    if (selected) state.flagship.selectedContractId = selected.id;

    listEl.innerHTML = shown.map(function (c) {
      var activeCls = (selected && c.id === selected.id) ? " active" : "";
      var badgeCls = c.pkg === "PT" ? "badge badge-teal" : (c.pkg === "ATLAS" ? "badge badge-purple" : "badge badge-blue");
      return "<button type=\"button\" class=\"contract-row" + activeCls + "\" data-cid=\"" + escapeHtml(c.id) + "\" data-pkg=\"" + escapeHtml(c.pkg) + "\" role=\"option\" aria-selected=\"" + (activeCls ? "true" : "false") + "\">" +
        "<span class=\"contract-row-main\"><strong>" + escapeHtml(c.shortName) + "</strong><span>" + escapeHtml(c.name) + "</span></span>" +
        "<span class=\"" + badgeCls + "\" style=\"flex-shrink:0;\">" + escapeHtml(c.pkg) + "</span>" +
      "</button>";
    }).join("");

    listEl.querySelectorAll(".contract-row").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.flagship.selectedContractId = btn.getAttribute("data-cid");
        renderChallengeContracts();
      });
    });

    if (selected) {
      var m = selected.pkg === "PT" ? cc.meta.pt : (selected.pkg === "ATLAS" ? cc.meta.atlas : cc.meta.sb);
      detailEl.innerHTML =
        "<div class=\"cd-title\">" + escapeHtml(m.namespace) + "." + escapeHtml(selected.name) + "</div>" +
        "<div><strong>File:</strong> <code>" + escapeHtml(m.file) + "</code></div>" +
        "<div><strong>Tier / Anchor:</strong> " + escapeHtml(selected.tier) + " | <code>" + escapeHtml(selected.leanAnchor) + "</code></div>" +
        "<div><strong>Kernels:</strong> " + escapeHtml(m.kernels) + "</div>" +
        "<div><strong>Axioms:</strong> <code>" + escapeHtml(m.axioms) + "</code></div>" +
        "<div class=\"cd-sig\">" + escapeHtml(selected.signature) + "</div>" +
        "<div>" + escapeHtml(selected.statement) + "</div>" +
        "<div class=\"cd-actions\">" +
          "<button type=\"button\" class=\"btn btn-primary btn-sm\" id=\"btn-contract-focus-panel\">Focus Linked Panel (" + escapeHtml(selected.focus) + ")</button>" +
          "<button type=\"button\" class=\"btn btn-ghost btn-sm\" id=\"btn-contract-open-tab\">Open Lab Tab</button>" +
        "</div>";
      var fpBtn = $("btn-contract-focus-panel");
      if (fpBtn) {
        fpBtn.addEventListener("click", function () {
          state.flagship.viewMode = selected.focus;
          var sel = $("flagship-view-mode");
          if (sel) sel.value = selected.focus;
          renderFlagshipShowcase();
        });
      }
      var tabBtn = $("btn-contract-open-tab");
      if (tabBtn) {
        tabBtn.addEventListener("click", function () { switchTab(selected.targetTab || "wall3"); });
      }
    }
  }

  function renderLandscapeQuadrant() {
    var canvas = $("canvas-landscape-quadrant");
    if (!canvas || !D.LANDSCAPE_2026) return;
    V.renderLandscapeQuadrantCanvas(canvas, D.LANDSCAPE_2026, state.mapQuadrantFilter);
    var shown = D.LANDSCAPE_2026.rigourQuadrant.filter(function (nd) {
      return state.mapQuadrantFilter === "all" || nd.group === state.mapQuadrantFilter;
    });
    var live = $("quadrant-live");
    if (live) {
      live.textContent =
        "Showing " + shown.length + " / " + D.LANDSCAPE_2026.rigourQuadrant.length +
        " landmark groups (filter=" + state.mapQuadrantFilter + ") | " +
        "Our corpus: 1,099 = 760 SB + 339 PT (v1.84.0, 26 Challenge.lean contracts) | " +
        "r/collatz audited: 516 accepted papers & 236 forum posts (94.3% non-Lean prose) | " +
        "Caution: Lai Mahler11.pdf excluded (EXT-LAI-ERR).";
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
    renderWall1CABAndFoilCard();
  }

  function renderWall1CABAndFoilCard() {
    var abCanvas = $("canvas-ab-grid-748");
    if (abCanvas && D.LANDSCAPE_2026) {
      V.renderABGrid748Canvas(abCanvas, D.LANDSCAPE_2026.abGrid748);
    }
    var grid = $("foil-stress-grid");
    var verdict = $("foil-stress-verdict");
    if (!grid || !D.LANDSCAPE_2026) return;
    var activeProps = Object.keys(state.phase.foilProps).filter(function (k) {
      return Boolean(state.phase.foilProps[k]);
    });
    var hitCount = 0;
    grid.innerHTML = D.LANDSCAPE_2026.foilStressCases.map(function (fc) {
      var hits = fc.killedBy.filter(function (pk) { return activeProps.indexOf(pk) >= 0; });
      var isHit = hits.length > 0;
      if (isHit) hitCount += 1;
      return "<div class=\"foil-chip " + (isHit ? "foil-hit" : "foil-pass") + "\" data-foil-id=\"" + escapeHtml(fc.id) + "\">" +
        "<span class=\"foil-state\">" + (isHit ? "REFUTED BY FOIL" : "CLEARED") + "</span>" +
        "<strong>" + escapeHtml(fc.label) + "</strong>" +
        "<span>" + escapeHtml(fc.note) + "</span>" +
        "</div>";
    }).join("");
    if (verdict) {
      verdict.textContent = hitCount > 0
        ? "Stress-Test Verdict: " + hitCount + " / " + D.LANDSCAPE_2026.foilStressCases.length +
          " foil counterexamples refute your ticked properties (" + activeProps.join(", ") + "). Un-tick to inspect how a valid proof must break them."
        : "Stress-Test Verdict: 0 / " + D.LANDSCAPE_2026.foilStressCases.length +
          " foils triggered! Note: you still need an unconditional global proof coupling all ~0.241 L carries past DE-0652..0663.";
    }
    renderWall1CDeepFiguresCard();
  }

  function renderWall1CDeepFiguresCard() {
    var canvas = $("canvas-w1c-deep-figures");
    var data = D.WALL1C_DEEP_FIGURES;
    if (!canvas || !data) return;
    var parts = String(state.phase.w1cSmPair || "7:4").split(":");
    var sVal = Number(parts[0]) || 7;
    var mVal = Number(parts[1]) || 4;
    var live = M.computeChristoffelVsFloor752(sVal, mVal);
    var aff = M.computePost235AffineCheck(27);
    var viewKey = state.phase.w1cFigView || "fig1";
    V.renderWall1CDeepFiguresCanvas(canvas, data, viewKey, live);

    var cEl = $("m-w1c-chris");
    if (cEl) cEl.textContent = live.christoffelRhs + "/" + live.floorAlphaDiv3 + " (" + live.ratio.toFixed(3) + ")";
    var pEl = $("m-w1c-p235");
    if (pEl) pEl.textContent = "0.8191 / " + aff.err.toExponential(0);
    var nEl = $("m-w1c-neck");
    if (nEl) nEl.textContent = data.fig4.int3x1 + " / " + data.fig4.intFoil;

    var capEl = $("t3-w1c-fig-caption");
    var liveEl = $("t3-w1c-fig-live");
    var tbody = $("t3-w1c-fig-tbody");
    var rows = [];
    if (viewKey === "fig2") {
      if (capEl) capEl.innerHTML = "<strong>How to read Fig 2 (<code>SB #761</code> Glide-Epoch):</strong> Left plots the complexity-counter domination chain on the explicit <code>111</code>-free family <code>(110)^{11M}(10100)^M</code>: <code>2*alt=52M &gt;= superBlock=24M-1 &gt;= ascRun=11M</code> vs. <code>h2GlideAscCount=1</code> (teal), strictly below the Wu logarithmic cutoff <code>log L / log gamma_H2</code>. Right traces exact shortcut heights <code>log_2(x_t)</code> over <code>L = 38</code> steps for <code>SB #761 M=1</code>, champion <code>3x+1@703</code>, and <code>Foil 1a 3x-1@5</code>.";
      if (liveEl) liveEl.textContent = "SB #761 gamma_H2 = " + data.fig2.gammaH2.toFixed(6) + " | M=1 (L=38): h2=" + data.fig2.sb752M1.h2 + ", asc=" + data.fig2.sb752M1.asc + " | 3x+1@703: h2=" + data.fig2.champ703.h2 + " | Foil 1a 3x-1@5: h2=" + data.fig2.foilNeg1At5.h2 + ", asc=" + data.fig2.foilNeg1At5.asc;
      rows = [
        ["SB #761 M=1 (L=38)", "ascRun = 11", "superBlock = 23", "h2 = 1", "111-free separation witness"],
        ["SB #761 M=8 (L=304)", "ascRun = 88", "superBlock = 191", "h2 = 1 (< 10.91)", "Wu cutoff log L / log gamma_H2"],
        ["3x+1 @ 703 (L=38)", "ascRun = " + data.fig2.champ703.asc, "h2 = " + data.fig2.champ703.h2, "Sustained", "Multiple glide epochs"],
        ["3x-1 @ 5 (Foil 1a)", "ascRun = " + data.fig2.foilNeg1At5.asc, "h2 = " + data.fig2.foilNeg1At5.h2, "Periodic (110)^inf", "Carry floor exactly 1/3"]
      ];
    } else if (viewKey === "fig3") {
      if (capEl) capEl.innerHTML = "<strong>How to read Fig 3 (<code>post/235</code> &amp; Exclusion Frontier):</strong> Left plots <code>cassian_mahler</code>'s multi-window barriers vs. window width <code>B</code>: decoupled Holder drops to <code>0.8602</code> (<code>B_crit = 3.851 &lt; 4</code>) and iterated Gowers <code>U^inf</code> drops to <code>0.81906</code> (<code>B_crit = 3.8992 &lt; 4</code>). Right compares infinite-<code>m</code> zero-axiom Lean 4 exclusions (teal) against the remaining <code>0.949956 bits/step</code> aperiodic bulk (orange).";
      if (liveEl) liveEl.textContent = "Live post/235 affine check (x=27): 4*T_0110=" + aff.lhs4 + " | 3*T_1001+T_1010=" + aff.rhs4 + " | (9x+10)/4=" + aff.expected4 + " | err=" + aff.err.toExponential(1) + " | collatz_conjecture_closed=false";
      rows = [
        ["SB #748 (3,2) / (3,inf)", "0.3209 bits", "0.3592 bits", "EXCLUDED (0-axiom)", "All m -> inf in Lean 4"],
        ["SB #742 00-free", "0.6942 bits", "Schlickewei-free", "EXCLUDED (0-axiom)", "All-d finiteness"],
        ["SB #761 / #621 Wedge", "0.7200 bits", "0.9284 bits", "EXCLUDED (0-axiom)", "Gap +0.0216 bits to bulk"],
        ["post/235 B=4 Gowers", "Holder 0.8602", "U^inf 0.8191", "B_crit = 3.8992", "Exact 4-for-4 affine identity"]
      ];
    } else if (viewKey === "fig4") {
      if (capEl) capEl.innerHTML = "<strong>How to read Fig 4 (Necklaces &amp; Carry-Epoch Phase):</strong> Left plots exact fractional distance <code>min(frac, 1 - frac)</code> for primitive cyclic necklaces: <code>3x+1</code> at <code>(13, 8, D=+1631)</code> yields <code>0</code> integer hits, whereas <code>3x-1</code> (<code>5, 17</code>) and <code>3x+5</code> (<code>19, 23</code>) hit exact distance <code>0</code> (purple stars). Right maps carry-active fraction vs. <code>h2GlideAscCount / L</code> across <code>11</code> orbits beside <code>#563</code>'s <code>1/3</code> floor.";
      if (liveEl) liveEl.textContent = "Necklace audit: 3x+1 (13,8, D=+1631) = 99 primitive necklaces, 0 integer hits | Exact foil hits: 3x-1@5 (3,2), 3x-1@17 (11,7), 3x+5@19 (5,3), 3x+5@23 (5,3) | 3x+1@703 carry=0.5741, h2/L=0.1296";
      rows = [
        ["3x+1 (13,8) D=+1631", "99 necklaces", "0 integer hits", "TARGET B OPEN", "All m -> inf open"],
        ["3x-1 (3,2) / (11,7)", "D = -1 / -139", "x_min = 5, 17", "EXACT FOIL HIT", "Positive cycles exist"],
        ["3x+5 (5,3) D=+5", "2 necklaces", "x_min = 19, 23", "EXACT FOIL HIT", "Open Problem II foil"],
        ["3x-1@5 vs 3x+1@703", "0.3333 vs 0.5741", "0.0208 vs 0.1296", "Cleanly separated", "#563 floor & SB #761 band"]
      ];
    } else {
      if (capEl) capEl.innerHTML = "<strong>How to read Fig 1 (<code>SB #761</code> Christoffel &amp; Cliff):</strong> Left plots the exact ratio <code>christoffelCarryRhs(S, m) / (floorAlphaRotMinRhs(S, m) / 3)</code> across tight pairs <code>3^m &lt; 2^S &lt; 3^{m+1}</code> for <code>S = 4..16</code>, spotlighting strict domination at <code>(7, 4): 303 &lt; 357</code> and Beatty equality at <code>(8, 5): 957 = 957</code>. Right compares sparse <code>2</code>-adic survivors (<code>~2^{0.950 S}</code>) against the polynomial Wu window across <code>log_2 3</code> convergents up to <code>S = 485</code>.";
      if (liveEl) liveEl.textContent = "Live BigInt SB #761 (" + live.S + "," + live.m + "): D=" + live.denom + " | christoffelRhs=" + live.christoffelRhs + " | floorAlpha/3=" + live.floorAlphaDiv3 + " | 3*chr=" + (3n * BigInt(live.christoffelRhs)).toString() + " <= floor=" + live.floorAlphaRhs + " | ratio=" + live.ratio.toFixed(6) + " | strictDom=" + live.strictDom + " | beattyEq=" + live.equalBeatty;
      rows = [
        ["(7, 4) SB #761 witness", "3*chr = 303", "floor = 357", "0.8487 (STRICT)", "D = 47 > 0"],
        ["(8, 5) SB #761 witness", "3*chr = 957", "floor = 957", "1.0000 (BEATTY)", "D = 13 > 0"],
        ["(11, 6) tight pair", "chr = 1,805", "floor/3 = 2,795", "0.6458 (STRICT)", "Largest gap in S=4..16"],
        ["Convergent S = 485", "0.950 S = 460.7b", "Wu S^10 = 89.2b", "Deficit ~24.3b", "DE-0652..0663 cliff"]
      ];
    }

    if (tbody) {
      tbody.innerHTML = rows.map(function (r) {
        return "<tr><td><strong>" + escapeHtml(r[0]) + "</strong></td><td><code>" + escapeHtml(r[1]) +
          "</code></td><td><code>" + escapeHtml(r[2]) + "</code></td><td><code>" + escapeHtml(r[3]) +
          "</code></td><td>" + escapeHtml(r[4]) + "</td></tr>";
      }).join("");
    }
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
    renderWall3Q1Tower677Section();
    renderWall3MicroscopeSection();
    renderWall3DeepDiagnosticsSection();
    renderWall2RaceSection();
    renderWall3ClosureSection();
    renderWall3V173FrontierSection();
    renderTwoMap648Card(kRes, bellData, condData);
  }

  function renderWall2RaceSection() {
    var canvas = $("canvas-wall2-race");
    if (!canvas || !D.LANDSCAPE_2026) return;
    V.renderWall2RaceCanvas(canvas, D.LANDSCAPE_2026, state.w3.w2RaceScale);
    var live = $("t4-w2-race-live");
    if (live) {
      var r = D.LANDSCAPE_2026.fixedBarrierRace;
      var gapLean = (r.lundbergCliff / r.lean[r.lean.length - 1].c).toFixed(2);
      var gapProse = (r.lundbergCliff / r.prose[r.prose.length - 1].c).toFixed(2);
      live.textContent =
        "Scale=" + state.w3.w2RaceScale.toUpperCase() +
        " | Lean 4 Record (W108 PT #335-#337): c'=" + r.lean[3].c.toFixed(8) + " (" + r.lean[3].mult.toFixed(2) + "x Nashida, " + gapLean + "x below c'=1)\n" +
        "Prose Record (rStation collatz_498): c'=" + r.prose[3].c.toFixed(5) + " (6-win + U^3 + Subspace, ineff., " + gapProse + "x below c'=1) | post/235 U^inf B_crit=" + r.post235BCrit;
    }
  }

  function renderWall3ClosureSection() {
    var canvas = $("canvas-wall3-closure");
    if (!canvas || !D.LANDSCAPE_2026) return;
    V.renderWall3ClosureCanvas(canvas, D.LANDSCAPE_2026);
    var live = $("t4-w3-closure-live");
    if (live) {
      var aP5 = 0.650919;
      var muP5 = Math.pow(2, aP5) / (Math.pow(2, aP5) - 1);
      var fP5 = (Math.pow(2, aP5) - 1) * Math.pow(2, (1 - aP5) * muP5);
      live.textContent =
        "Classical p=3, a=1, c=1: CLOSED externally (El Jaouhari, doi:10.5281/zenodo.23377671 & 24143728, ELJAOUHARI_KERNEL_AUDIT.json: VERIFIED_KERNEL_CLEAN).\n" +
        "DE-0664 Appendix D base: a=1.00 -> 1.00000 (unique dip) | p5_twin (a=0.650919) -> " + fP5.toFixed(5) + "^d | SB #731 q_*(5)=1.53629 < 2 | W113 M=13: 976,562,500 units, min H_13=2.205e-3.";
    }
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

  function renderWall3Q1Tower677Section() {
    var td = D.WALL3_FRONTIER_DATA.q1Tower668To677;
    if (!td) return;
    var q1 = M.computeQ1Tower668To677(state.w3.p, state.w3.s);
    lastWall3Q1Tower = q1;

    var cminEl = $("m-w3-cmin671");
    if (cminEl) {
      cminEl.textContent = q1.cMinTwoBranch.toFixed(5) + (q1.inUniformUnitBand ? " (in band)" : " (a>1)");
    }
    var cfEl = $("m-w3-cf674");
    if (cfEl) {
      cfEl.textContent = q1.cF2.toFixed(3) + " / " + (q1.kpEntropy >= 0 ? "+" : "") + q1.kpEntropy.toFixed(3);
    }
    var ledEl = $("m-w3-ledger");
    if (ledEl) {
      ledEl.textContent = td.sunsetLedger.retired + "/" + td.sunsetLedger.total + " RETIRED";
    }
    var decEl = $("m-w3-dec677");
    if (decEl) {
      decEl.textContent = q1.eW2.toFixed(4) + " / +" + q1.tauNegAtQ2.toFixed(2);
    }
    var b677 = $("t4-677-badge");
    if (b677) {
      b677.className = q1.allOk ? "badge badge-orange" : "badge badge-teal";
      b677.textContent = q1.allOk
        ? "4-Regime Gate PASS | " + D.FRONTIER.releaseTag
        : "Check #668-#677 Parity";
    }
    var live677 = $("t4-677-live");
    if (live677) {
      live677.textContent =
        "Live #668-#677 Oracle (p=" + q1.p + ", a=" + q1.alpha.toFixed(2) + ", q=" + q1.q.toFixed(4) + ")" +
        " | c_F(2)=" + q1.cF2.toFixed(6) + (q1.l2Diverges ? " (L^2 div.)" : " (L^2<=1)") +
        " | kp=" + (q1.kpEntropy >= 0 ? "+" : "") + q1.kpEntropy.toFixed(6) +
        " | cF2Err=" + q1.cF2Err.toExponential(1) + " kpErr=" + q1.kpDerivErr.toExponential(1) + "\n" +
        "#671 p=3 Tree-Doubling: r_lo=" + q1.rLo3.toFixed(4) + " r_mid=" + q1.rMid3.toFixed(4) +
        " r_hi=" + q1.rHi3.toFixed(4) + " | c_min=" + q1.cMinTwoBranch.toFixed(6) +
        " | factorErr=" + q1.factorErr.toExponential(1) +
        " | #677 cascade: E[W^2]=" + q1.eW2.toFixed(4) + "<3, Z2<=" + q1.z2Cap.toFixed(4) +
        ", tau(-2)>=" + q1.tauNegAtQ2.toFixed(4);
    }

    var tbody = $("t4-677-tbody");
    if (tbody && !tbody.hasChildNodes()) {
      tbody.innerHTML = td.milestones668To677.map(function (m) {
        return "<tr>" +
          "<td class=\"id-cell\">" + escapeHtml(m.id) + "</td>" +
          "<td><strong>" + escapeHtml(m.title) + "</strong></td>" +
          "<td><code>" + escapeHtml(m.keyFormula) + "</code></td>" +
          "<td><span class=\"badge badge-blue\">" + escapeHtml(m.status) + "</span></td>" +
          "</tr>";
      }).join("");
    }

    V.renderQ1Tower668To677Canvas($("canvas-w3-q1tower"), td, q1);
  }

  function renderWall3MicroscopeSection() {
    var sawCanvas = $("canvas-w3-sawtooth");
    var bindCanvas = $("canvas-w3-binding");
    if (!sawCanvas || !bindCanvas) return;

    var saw = M.computeDiscreteLogSawtoothTower(state.w3.sawRegime);
    lastWall3Sawtooth = saw;

    var parts = String(state.w3.bindKey || "3:5").split(":");
    var bp = Number(parts[0]) === 5 ? 5 : 3;
    var bLvl = Number(parts[1]) || (bp === 5 ? 3 : 5);
    var bAlpha = bp === 5 ? (state.w3.sawRegime === "p5_a1" ? 1.0 : 0.65091864) : (state.w3.sawRegime === "p3_a2" ? 2.0 : (state.w3.sawRegime === "p3_a150" ? 1.5 : 1.0));
    var bind = M.computeBindingPolicyPortrait(bp, bLvl, bAlpha);
    lastWall3Binding = bind;

    var rEl = $("m-w3-saw-range");
    if (rEl) rEl.textContent = saw.topMinVal.toFixed(4) + " / " + saw.topMaxVal.toFixed(1);
    var pEl = $("m-w3-saw-pole");
    if (pEl) pEl.textContent = saw.topArgmaxTheta.toFixed(3) + " / " + saw.topArgminTheta.toFixed(3);
    var brEl = $("m-w3-bind-rho");
    if (brEl) brEl.textContent = bind.rhoB.toFixed(5) + " / " + bind.bOneMinusRho.toFixed(3);
    var bsEl = $("m-w3-bind-slack");
    if (bsEl) bsEl.textContent = (bind.tightFrac * 100).toFixed(1) + "% / " + bind.qSpread.toFixed(2) + "x";

    V.renderDiscreteLogSawtoothCanvas(sawCanvas, saw);
    V.renderBindingPolicyPortraitCanvas(bindCanvas, bind);

    var liveEl = $("t4-micro-live");
    if (liveEl) {
      var levelSummary = saw.levels.map(function (lv) {
        return "M=" + lv.M + ":[" + lv.minVal.toFixed(3) + ".." + lv.maxVal.toFixed(1) + " @r=" + lv.minRes + "]";
      }).join("  ");
      var brSummary = bind.branchCounts.map(function (cnt, j) {
        return "j=" + j + ":" + cnt + "(" + ((cnt / bind.nStates) * 100).toFixed(1) + "%)";
      }).join("  ");
      liveEl.textContent =
        "Sawtooth (" + saw.regimeId + ", maxM=" + saw.maxM + ", meanErr=" + saw.maxMeanErr.toExponential(1) +
        ", recErr=" + saw.maxRecErr.toExponential(1) + ", pole@y*=" + saw.topPoleTheta.toFixed(4) + " ok=" + saw.poleAtHalf + ")\n" +
        levelSummary + "\n" +
        "Binding Policy (p=" + bind.p + ", B=" + bind.B + ", a=" + bind.alpha.toFixed(4) +
        ", N=" + bind.nStates + ", gap=" + bind.bellmanGap.toExponential(1) +
        ", q=[" + bind.qMin.toFixed(3) + ".." + bind.qMax.toFixed(3) + "])\n" +
        brSummary + "  |  tight(<2%)=" + (bind.tightFrac * 100).toFixed(1) +
        "%  medSlack=" + (bind.medianSlack * 100).toFixed(2) + "%";
    }
  }

  function renderWall3DeepDiagnosticsSection() {
    var dpCanvas = $("canvas-w3-doob-phase");
    var nuCanvas = $("canvas-w3-dual-nu");
    var fftCanvas = $("canvas-w3-additive-fft");
    if (!dpCanvas || !nuCanvas || !fftCanvas) return;

    var dpParts = String(state.w3.dphaseKey || "3:8").split(":");
    var dpPair = Number(dpParts[0]) === 5 ? "p5" : "p3";
    var dpB = Number(dpParts[1]) || (dpPair === "p5" ? 5 : 8);
    state.w3.dphasePair = dpPair;
    var dpData = M.computeDoobPhasePortraitPair(dpPair, dpB);
    lastWall3DoobPhase = dpData;
    V.renderDoobPhasePortraitCanvas(dpCanvas, dpData, state.w3.dphaseColor);

    var nuParts = String(state.w3.dualKey || "3:8").split(":");
    var nuPair = Number(nuParts[0]) === 5 ? "p5" : "p3";
    var nuB = Number(nuParts[1]) || (nuPair === "p5" ? 5 : 8);
    state.w3.dualPair = nuPair;
    var nuData = M.computeDualEigenmeasurePair(nuPair, nuB);
    lastWall3DualNu = nuData;
    V.renderDualEigenmeasureCanvas(nuCanvas, nuData, D.WALL3_FRONTIER_DATA.dualEigenmeasureCurves);

    var fftParts = String(state.w3.addFftKey || "5:2").split(":");
    var fL = Number(fftParts[0]) || 5;
    var fR = Number(fftParts[1]) || 2;
    var fftData = M.computeAdditiveBlockFourierComparison(fL, fR);
    lastWall3AdditiveFft = fftData;
    V.renderAdditiveBlockFourierCanvas(fftCanvas, fftData);

    var dpTile = $("m-w3-dphase-cloud");
    if (dpTile) {
      dpTile.textContent = (dpData.left.cloudThicknessRatio * 100).toFixed(0) + "% / " + (dpData.right.cloudThicknessRatio * 100).toFixed(0) + "%";
    }
    var nuTile = $("m-w3-dual-dims");
    if (nuTile) {
      nuTile.textContent = nuData.top.hDim.toFixed(3) + " / " + nuData.top.d2Dim.toFixed(3);
    }
    var mhTile = $("m-w3-addfft-maxhi");
    if (mhTile) {
      mhTile.textContent = fftData.regimes.p3_a1.maxHi.toFixed(3) + " / " + fftData.regimes.sb677_zc.maxHi.toFixed(3);
    }
    var l1Tile = $("m-w3-addfft-l1hi");
    if (l1Tile) {
      l1Tile.textContent = fftData.regimes.p3_a1.l1Hi.toFixed(0) + " / " + fftData.regimes.p3_a150.l1Hi.toFixed(0);
    }

    var liveEl = $("t4-deep-live");
    if (liveEl) {
      var a1 = fftData.regimes.p3_a1;
      var a15 = fftData.regimes.p3_a150;
      var sb = fftData.regimes.sb677_zc;
      liveEl.textContent =
        "Plot 3 Doob Cloud (p=" + dpData.p + ", B=" + dpData.B + ", N=" + dpData.left.nStates + "): " +
        "Unfr[qMax=" + dpData.left.qMax.toFixed(3) + " R2=" + dpData.left.olsR2.toFixed(3) + " sigma_c=" + dpData.left.condStdRms.toFixed(3) + " (" + (dpData.left.cloudThicknessRatio * 100).toFixed(1) + "%)]  vs  " +
        "Sub[qMax=" + dpData.right.qMax.toFixed(3) + " R2=" + dpData.right.olsR2.toFixed(3) + " sigma_c=" + dpData.right.condStdRms.toFixed(3) + " (" + (dpData.right.cloudThicknessRatio * 100).toFixed(1) + "%)]\n" +
        "Plot 2 Dual nu_B (p=" + nuData.p + ", B=" + nuData.B + "): " +
        "Unfr[H_dim=" + nuData.top.hDim.toFixed(4) + " D2=" + nuData.top.d2Dim.toFixed(4) + " TV=" + nuData.top.tvHaar.toFixed(4) + " eq=" + nuData.top.eqErr.toExponential(1) + "]  vs  " +
        "Sub[H_dim=" + nuData.bottom.hDim.toFixed(4) + " D2=" + nuData.bottom.d2Dim.toFixed(4) + " TV=" + nuData.bottom.tvHaar.toFixed(4) + " eq=" + nuData.bottom.eqErr.toExponential(1) + "]\n" +
        "Plot 1 Additive FFT (L=" + fftData.L + ", r=" + fftData.r + ", M=" + fftData.M + ", parseval=" + fftData.maxParsevalErr.toExponential(1) + "): " +
        "p3_a1[maxHi=" + a1.maxHi.toFixed(6) + " l1Hi=" + a1.l1Hi.toFixed(2) + " csHi=" + a1.csHi.toFixed(2) + "]  |  " +
        "p3_a150[maxHi=" + a15.maxHi.toFixed(6) + " l1Hi=" + a15.l1Hi.toFixed(2) + "]  |  " +
        "SB#677[maxHi=" + sb.maxHi.toFixed(6) + " l1Hi=" + sb.l1Hi.toFixed(2) + "]";
    }
  }

  function renderWall3V173FrontierSection() {
    var canvas = $("canvas-w3-v173-frontier");
    var data = D.FRONTIER_V173;
    if (!canvas || !data) return;
    var viewKey = state.w3.v173View || "v182";
    V.renderV173FrontierCanvas(canvas, data, viewKey);

    var capEl = $("t4-v173-caption");
    var liveEl = $("t4-v173-live");
    var tbody = $("t4-v173-tbody");
    var rows = [];
    if (viewKey === "v182") {
      if (capEl) capEl.innerHTML = "<strong>How to read v1.87.0 (SB #762 + PT #337):</strong> Left plots unconditional odd-<code>c</code> (<code>3 !| c</code>) fixed-barrier power-saving density multipliers vs. Nashida <code>r8</code> (discharging <code>StepHyp</code> and <code>NDM2Bounds</code> in <code>PT #327-#332</code>, plus Wave <code>108</code> <strong><code>PT #335-#337</code></strong> gold bar at <code>0.05004447</code>, <code>14,273.38x</code>). Right plots the complete <code>SB #746-#748</code> <code>(1^A, 0^B)</code>-free Chernoff classification: strictly sub-half (<code>&lt; 1/2</code>, teal) iff <code>A = 2</code> or <code>(A = 3, B &gt;= 2)</code>. <code>SB #761</code> adds the <code>h_min = 2</code> glide-epoch Wu floor and <strong><code>SB #762</code></strong> doubles the pure-kernel <code>p5_twin</code> Fekete floor to <code>632/1000</code> (<code>alpha_max &lt; 9/7</code>).";
      if (liveEl) liveEl.textContent = "v1.87.0 (1,101 = 762 SB + 339 PT decls, 32 Challenge.lean contracts, DE-0001..DE-0681, 79/168 Q1 RETIRED) | SB #762 p5_twin >= 632/1000 (alpha_max < 9/7) | PT #337=0.05004447 (14,273.38x) | collatz_conjecture_closed=false";
      rows = [
        ["PT #331 Tier 1", "1/200 (0.0050)", "33/(9000 ln 2)", "0.005290 (1,509x)", "Discharges StepHyp/NDM2Bounds"],
        ["PT #332 Tier 2", "7/500 (0.0140)", "132/(13000 ln 2)", "0.016681 (4,758x)", "All odd c, 3 !| c; Tier 3 B-spline #334"],
        ["PT #337 W108", "1/20 (0.0500)", "1-h_2(1/log2 3)", "0.050044 (14,273x)", "1st 0-axiom Lean 4 1-win Cramer ceiling"],
        ["SB #748 (1^A,0^B)", "(3,2): 0.3209", "(3,inf): 0.3592", "(4,2): 0.5507", "Sub-half iff A=2 or (A=3, B>=2)"],
        ["SB #761 #110^M", "gammaH2=1.6731", "(7,4): 303<357", "(8,5): 957=957", "Regime-II-free midpoint bi-radix lock"]
      ];
    } else if (viewKey === "req20") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-20:</strong> Exact <code>d = 1</code> forward Syracuse pushforward <code>Q_M^{M-1}</code> on <code>p = 3, M = 2..15</code> and <code>p = 5, M = 2..9</code> (<code>row/nu err &lt;= 8.8e-14</code>). Unfrozen <code>p3_a1</code> attains flat Doeblin minorisation <code>delta(15) = 0.149965</code> and rapid mixing <code>sigma_2(15) = 0.258126</code>, cleanly separating from frozen controls <code>p3_a2</code> (<code>0.005310 / 0.817185</code>) and <code>p5_a1</code> (<code>0.000729 / 0.896554</code>). Companion to <code>SB #710/#711</code> (<code>DE-0543/0544</code>).";
      if (liveEl) liveEl.textContent = "REQ-20 (exact Q_M^{M-1}, err <= 8.8e-14): p3_a1 M=15 delta=0.149965 sigma2=0.258126 osc=2.2515 | p3_a150 0.025639 / 0.634647 | p3_a2 0.005310 / 0.817185 | p5_twin M=9 0.026254 / 0.585788 | p5_a1 0.000729 / 0.896554";
      rows = [
        ["p3_a1 (unfrozen)", "0.0909 / 0.6742 (M=2)", "0.1471 / 0.4199 (M=8)", "0.1500 / 0.2581 (M=15)", "osc=2.2515; Phi(q=0.01, M=14)=0.9852"],
        ["p3_a150 (subcrit)", "0.0210 / 0.7955 (M=2)", "0.0256 / 0.7048 (M=8)", "0.0256 / 0.6346 (M=15)", "osc=3.9596; Phi(q=0.01, M=14)=0.9942"],
        ["p3_a2 (frozen)", "0.0049 / 0.8639 (M=2)", "0.0053 / 0.8372 (M=8)", "0.0053 / 0.8172 (M=15)", "osc=5.4602; Phi(S_1.25, M=10)=0.5169"],
        ["p5_twin / p5_a1", "0.0024 / 0.0001 (M=2)", "0.0194 / 0.0007 (M=6)", "0.0263 / 0.0007 (M=9)", "sigma2=0.5858 vs 0.8966"]
      ];
    } else if (viewKey === "sb707") {
      if (capEl) capEl.innerHTML = "<strong>How to read SB #707/#708 (DE-0540):</strong> Zero-crate radix-<code>p</code> Cooley-Tukey FFT (<code>Parseval err &lt;= 1.88e-12</code>) of the full-period <code>T_d</code> odometer and <code>1/M</code>-pole-capped Fejer discrepancy. Left compares raw <code>D_M</code> (orange) against <code>1/M</code>-capped <code>D_M</code> (teal): capping slashes <code>p3_a1</code> from <code>43.79</code> to <code>1.30</code> (<code>E_1 = 99.05%</code>). Right shows every Syracuse regime and <code>SB #677</code> pinning onto the universal Rayleigh ceiling <code>sqrt(pi)/2 = 0.8862</code>.";
      if (liveEl) liveEl.textContent = "SB #707/#708 (DE-0539/0540, Parseval err <= 1.88e-12): p3_a1 M=11 rawD=43.79 capD=1.30 rawW=371.48 capW=11.58 capE1=99.05% sat=0.8606 | p3_a2 capD=27.19 sat=0.8841 | p5_twin M=7 capD=3.66 sat=0.8796 | Rayleigh=0.886227";
      rows = [
        ["p3_a1 (M=11)", "rawD=43.79", "capD=1.30", "sat=0.8606", "j_max=11; capE1=99.05% (flat white tail)"],
        ["p3_a150 / p3_a2", "rawD=319.7 / 1094.0", "capD=9.57 / 27.19", "sat=0.8812 / 0.8841", "j_max=53 / 143; pins onto Rayleigh"],
        ["p5_twin / p5_a1", "rawD=47.41 / 201.26", "capD=3.66 / 14.46", "sat=0.8796 / 0.8852", "M=7; capE1=88.38% / 45.12%"],
        ["SB #677 i.i.d.", "p3 rawD=191.74", "p3 capD=74.36", "sat=0.8876 / 0.8865", "M=10 (p3) / M=6 (p5); zero pole gain"]
      ];
    } else if (viewKey === "req18") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-18:</strong> Exact streaming <code>SB #682</code> entry band (<code>p = 3, M = 2..16</code>, <code>14.3M</code> states). On <code>p3_a1</code>, <code>gamma = 1.20</code> peaks at <code>M = 9</code> and extinguishes at <code>M = 14</code> (<code>N = 0</code>), while <code>gamma = 1.15</code> turns over to <code>b_cond = 0.9845 &lt; 1</code> (<code>p_dead = 51.3%</code>) at <code>M = 16</code>. Frozen <code>p3_a2</code> remains flat near <code>0.92</code> (<code>DE-0536</code>).";
      if (liveEl) liveEl.textContent = "REQ-18 (p=3 M=16 14.3M states, p=5 M=10): p3_a1 d_max=1.1791 | g=1.20 extinct @ M=14 | g=1.15 f_16=0.6580 b_cond=0.9845 p_dead=51.3% | p5_twin g=1.30 N=3 p_dead=96.6%";
      rows = [
        ["p3_a1 g=1.15", "0.4206 (M=3)", "0.7358 (M=10)", "0.6580 (M=16)", "b_cond=0.9845 < 1, p_dead=51.3%"],
        ["p3_a1 g=1.20", "0.3333 (M=3)", "0.6364 (M=10)", "extinct (M=14)", "N=0 from M=14..16"],
        ["p3_a2 g=1.20", "0.5436 (M=3)", "0.8674 (M=10)", "0.9204 (M=16)", "Frozen control stays near 1"],
        ["p5_twin g=1.20", "0.2871 (M=3)", "0.5722 (M=6)", "0.6174 (M=10)", "b_cond=2.7244 (flattening)"]
      ];
    } else if (viewKey === "req19") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-19:</strong> Exact Haar-marginal affine shift <code>A_Delta</code> (<code>Delta = p(p-1)</code>) on <code>SB #682</code> entry band (<code>p = 3, M = 4..16</code>, <code>4.78M</code> states). On <code>p3_a1</code>, <code>log kappa_{M,2}(q)</code> stays flat and strictly negative through <code>M = 16, q = 32</code> (<code>-19.69</code>) while <code>k * Delta log E[H_k^{-4}]</code> decays to <code>0.685</code> (vs. <code>15.553</code> frozen). Retired as <code>DE-0541</code> (<code>15/102</code>) due to <code>alpha</code>-blindness and failure of <code>kappa_fine -&gt; 1</code>.";
      if (liveEl) liveEl.textContent = "REQ-19 (DE-0538/0541, exact A_Delta shift): p3_a1 M=16 log_kap q2=-0.302 q4=-1.197 q8=-3.641 q16=-8.773 q32=-19.687 | k*Delta(q=4): p3_a1 0.685, p5_twin 2.701, p3_a2 15.553";
      rows = [
        ["p3_a1 log_kap q=4", "-1.332 (M=4)", "-1.203 (M=10)", "-1.197 (M=16)", "Dead flat negative plateau"],
        ["p3_a1 log_kap q=32", "-23.327 (M=4)", "-19.562 (M=10)", "-19.687 (M=16)", "Zero positive-slope blow-up"],
        ["p3_a1 k*Delta q=4", "3.919 (M=4)", "1.354 (M=10)", "0.685 (M=16)", "Monotonic decay toward 0"],
        ["p3_a2 k*Delta q=4", "17.584 (M=4)", "13.818 (M=10)", "15.553 (M=16)", "High frozen floor"]
      ];
    } else if (viewKey === "req06") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-06:</strong> Exact striped-bitset counts of uncovered units on <code>S = 2M + 2</code> (blue) and <code>S = 2M + 3</code> (orange, extended to <code>M = 22</code> via <code>DE-0497</code> gold dashes). The <code>S = 2M + 3</code> holes peak at <code>1,182</code> (<code>M = 16</code>), drop monotonically to <code>12</code> (<code>M = 22</code>), and lock <code>100%</code> onto <code>w === 2^{S-2} (mod 9)</code>.";
      if (liveEl) liveEl.textContent = "REQ-06 (M=8..19, DE-0497 M=20..22): S=2M+3 peak 1,182 @ M=16 -> 1,110 -> 770 -> 430 -> 183 -> 43 -> 12 | S=2M+2 @ M=19: 138,363 (step ratio 1.167x) | dom mod 9 cycle: 5 -> 2 -> 8";
      rows = [
        ["S=2M+2 holes", "169 (M=8)", "9,739 (M=13)", "138,363 (M=19)", "Growth ratio decelerating to 1.167x"],
        ["S=2M+3 holes", "22 (M=8)", "1,182 (M=16)", "430 (M=19)", "100% locked on 2^{S-2} mod 9"],
        ["DE-0497 ext.", "430 (M=19)", "183 (M=20)", "12 (M=22)", "Monotonic turnover, zero mod-6 beat"]
      ];
    } else if (viewKey === "req13") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-13:</strong> Exact log-space Bellman iteration (<code>f64::NEG_INFINITY</code> for true <code>0</code>) confirms <code>DE-0524</code>: global <code>rho_lo</code> stays flat at <code>0.2000</code> (<code>a=1.0</code>) and <code>0.0353</code> (<code>a=2.0</code>) while bulk <code>rho_hi</code> jumps only after linear-space subnormal underflow. Left compares <code>K = 5</code> (solid) against <code>K = inf</code> (dashed) on <code>p = 3, B = 3..14</code>.";
      if (liveEl) liveEl.textContent = "REQ-13 (exact log-space, DE-0524 fixed): p3 K=inf a=1.0 B=14 rho=0.9249 (b_gap=1.0511) vs K=5 rho=0.8948 (b_gap=1.4722, diff=0.0301) | p5 K=inf twin B=9 rho=0.7664 (b_gap=2.1026) vs K=12 rho=0.7441 (b_gap=2.3030)";
      rows = [
        ["p3 K=inf a=1.0", "0.5759 (B=3)", "0.8595 (B=8)", "0.9249 (B=14)", "B(1-rho) flat at 1.0511"],
        ["p3 K=5 a=1.0", "0.5806 (B=3)", "0.8322 (B=8)", "0.8948 (B=14)", "b_gap peaks 1.4750 (B=13) -> 1.4722"],
        ["p3 K=4 audit a=1", "lo=0.2000", "hi=0.2000 (B=10)", "hi=0.8497 (B=12)", "DE-0524 subnormal drop confirmed"],
        ["p5 K=inf/K=12 twin", "0.3445/0.3128", "0.6470/0.6220", "0.7664/0.7441", "b_gap=2.1026 vs 2.3030 at B=9"]
      ];
    } else if (viewKey === "req16") {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-16:</strong> Exact biorthogonal Doob measure <code>pi_Doob = nu_B v_B</code> (<code>dual_err &lt;= 9.97e-9</code>). Only unfrozen <code>p3_a1</code> crosses <code>E_pi[log S_{3,1}] = D_KL + log rho_B &gt; 0</code> across <code>B = 10..13</code> (reaching <code>+0.0396</code>), while <code>a = 1.355 (KP)</code>, <code>a = 2.0</code>, and <code>p5</code> controls stay strictly negative. Right tracks Kolmogorov-Sinai entropy <code>h_KS</code> (<code>~0.51</code> on <code>p3_a1</code>, <code>~0.60</code> on <code>p5_twin</code> vs <code>0</code> on <code>SB #677</code>).";
      if (liveEl) liveEl.textContent = "REQ-16 (p=3 B=13, p=5 B=8): p3_a1 E_pi[log S]=+0.0396, h_KS=0.5099, H(pi)=0.7270, D_KL=0.1261 | p3_a1355 E=-0.0479 | p3_a2 E=-0.3301 | p5_twin E=-0.1289, h_KS=0.6018";
      rows = [
        ["p3_a1 E_pi[log S]", "-0.3215 (B=3)", "-0.0391 (B=8)", "+0.0396 (B=13)", "Crosses > 0 at B=10 (+0.0024)"],
        ["p3_a1355 (KP)", "-0.5280 (B=3)", "-0.1872 (B=8)", "-0.0479 (B=13)", "Strictly negative throughout"],
        ["p3_a2 (frozen)", "-0.9061 (B=3)", "-0.5423 (B=8)", "-0.3301 (B=13)", "Deeply negative control"],
        ["p5_twin / p5_a1", "-0.9774/-1.7626", "-0.1764/-0.3932", "-0.1289/-0.3999", "h_KS=0.6018 vs 0.4461 (B=8)"]
      ];
    } else {
      if (capEl) capEl.innerHTML = "<strong>How to read REQ-17:</strong> Exact 1-parameter Feynman-Kac zero-crossing <code>beta_*(B) - 1</code> versus <code>1/B</code> (<code>DE-0532</code> parity <code>7.9240 / 18.5028 / 13.8372</code>). On <code>p3_a1</code>, <code>beta_*(B) - 1</code> falls cleanly linearly in <code>1/B</code> to <code>0.8562</code> (<code>beta_* = 1.8562</code> at <code>B = 13</code>) aiming toward <code>0</code>, while frozen <code>p3_a2</code> sits at <code>3.7791</code> (<code>beta_* = 4.7791</code>). Note that <code>beta_*(inf) = 1</code> is algebraically equivalent to <code>Q1</code>.";
      if (liveEl) liveEl.textContent = "REQ-17 (DE-0532 exact parity): p3_a1 beta_*(13)=1.8562 | p3_a1355(KP)=2.8411 | p3_a150=3.2659 | p3_a2=4.7791 || p5_twin beta_*(8)=4.0320 | p5_a0794=4.7769 | p5_a085=5.0648 | p5_a1=5.8797";
      rows = [
        ["p3_a1 (unfrozen)", "7.9240 (B=3)", "3.0511 (B=8)", "1.8562 (B=13)", "beta_*-1 = 0.8562 heading to 0"],
        ["p3_a1355 (KP)", "15.7603 (B=3)", "4.4973 (B=8)", "2.8411 (B=13)", "Linear gap above p3_a1"],
        ["p3_a2 (frozen)", "18.5028 (B=3)", "7.0536 (B=8)", "4.7791 (B=13)", "Extrapolates strictly > 1"],
        ["p5_twin / p5_a1", "13.8372/14.9801", "5.5574/7.5388", "4.0320/5.8797", "Analogous 1/B separation at B=8"]
      ];
    }

    if (tbody) {
      tbody.innerHTML = rows.map(function (r) {
        return "<tr><td><strong>" + escapeHtml(r[0]) + "</strong></td><td><code>" + escapeHtml(r[1]) +
          "</code></td><td><code>" + escapeHtml(r[2]) + "</code></td><td><code>" + escapeHtml(r[3]) +
          "</code></td><td>" + escapeHtml(r[4]) + "</td></tr>";
      }).join("");
    }
  }

  function exportCanvasPng(canvasId, filename) {
    var c = $(canvasId);
    if (!c || typeof c.toDataURL !== "function") return;
    var a = document.createElement("a");
    a.href = c.toDataURL("image/png");
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    document.body.removeChild(a);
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
        "Collatz Wall Observatory &amp; Clue Workbench | Grounded in <code>collatz-lean4-draft-manuscripts</code> <code>" +
        escapeHtml(f.releaseTag) + "</code> (<code>" +
        f.leanDeclTotal + "</code> Lean 4 decls: <code>" + f.leanSbDecls + " SB + " + f.leanPtDecls + " PT</code>, <code>" +
        f.comparatorTheorems + "</code> <code>Challenge.lean</code> contracts, <code>DE-0001..DE-" + padDe +
        "</code>, <code>AF-0001..AF-" + padAf + "</code>, <code>" + (f.rstationPapersAudited || 516) + "</code> r/collatz papers audited) | Zero CDN, offline-ready";
    }
  }

  /* ---------------- Tab 5: Barrier Atlas & Twelve Irreducible Walls ---------------- */

  function renderTwelveWallsGrid() {
    var grid = $("twelve-walls-grid");
    var tax = D.IRREDUCIBLE_TAXONOMY;
    if (!grid || !tax) return;
    var cf = state.atlas.wallCluster || "ALL";
    var shown = tax.twelveWalls.filter(function (w) {
      return cf === "ALL" || w.cluster === cf;
    });
    var cntEl = $("twelve-walls-count");
    if (cntEl) cntEl.textContent = shown.length + " / " + tax.twelveWalls.length + " walls";

    grid.innerHTML = shown.map(function (w) {
      return "<article class=\"wall-tax-card\" data-wall-id=\"" + escapeHtml(w.id) + "\" style=\"border-top-color:" + escapeHtml(w.badgeColor) + ";\">" +
        "<div class=\"wall-tax-head\">" +
          "<span class=\"badge badge-blue\">Wall " + escapeHtml(w.num) + "</span>" +
          "<span class=\"badge badge-purple\">" + escapeHtml(w.cluster) + "</span>" +
        "</div>" +
        "<h4 class=\"wall-tax-title\">" + escapeHtml(w.title) + "</h4>" +
        "<p class=\"wall-tax-mech\">" + escapeHtml(w.mechanism) + "</p>" +
        "<div class=\"wall-tax-meta\"><strong>Anchors:</strong> <code>" + escapeHtml(w.anchors) + "</code></div>" +
        "<div class=\"wall-kill-box\"><strong>Mandatory Kill Test:</strong> " + escapeHtml(w.killTest) + "</div>" +
        "<div class=\"wall-tax-actions\">" +
          "<button class=\"btn btn-primary btn-sm btn-wall-filter-atlas\" type=\"button\" data-wall=\"" + escapeHtml(w.atlasWall) + "\" data-query=\"" + escapeHtml(w.atlasQuery) + "\">Filter Atlas</button>" +
          "<button class=\"btn btn-ghost btn-sm btn-wall-open-lab\" type=\"button\" data-tab=\"" + escapeHtml(w.targetTab) + "\">Open Lab</button>" +
        "</div>" +
      "</article>";
    }).join("");

    grid.querySelectorAll(".btn-wall-filter-atlas").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.atlas.wall = btn.getAttribute("data-wall") || "ALL";
        state.atlas.query = btn.getAttribute("data-query") || "";
        state.atlas.mech = "ALL";
        $("atlas-wall-filter").value = state.atlas.wall;
        $("atlas-mech-filter").value = "ALL";
        $("atlas-search").value = state.atlas.query;
        renderAtlasTab();
        var sEl = $("atlas-search");
        if (sEl && typeof sEl.scrollIntoView === "function") {
          sEl.scrollIntoView({ behavior: "smooth", block: "center" });
        }
      });
    });

    grid.querySelectorAll(".btn-wall-open-lab").forEach(function (btn) {
      btn.addEventListener("click", function () {
        switchTab(btn.getAttribute("data-tab") || "map");
      });
    });
  }

  function renderAtlasTab() {
    V.renderAtlasTaxonomyCanvas($("canvas-atlas-tax"), D.BARRIER_FAMILIES);
    if (D.IRREDUCIBLE_TAXONOMY && $("canvas-atlas-epochs")) {
      V.renderCampaignEpochsCanvas($("canvas-atlas-epochs"), D.IRREDUCIBLE_TAXONOMY.epochs, D.FRONTIER);
      renderTwelveWallsGrid();
    }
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

    var btGrid = $("breakthrough-spec-grid");
    if (btGrid && !btGrid.hasChildNodes() && D.IRREDUCIBLE_TAXONOMY) {
      D.IRREDUCIBLE_TAXONOMY.breakthroughSpecs.forEach(function (s) {
        var card = document.createElement("div");
        card.className = "bt-card" + (s.tone === "teal" ? " bt-teal" : "");
        var badgeCls = s.tone === "teal" ? "badge badge-teal" : "badge badge-orange";
        card.innerHTML =
          "<span class=\"" + badgeCls + "\" style=\"align-self:flex-start;\">" + escapeHtml(s.badge) + "</span>" +
          "<h3>" + escapeHtml(s.title) + "</h3>" +
          "<p>" + escapeHtml(s.body) + "</p>";
        var btn = document.createElement("button");
        btn.type = "button";
        btn.className = "btn btn-ghost btn-sm";
        btn.textContent = s.buttonLabel;
        btn.addEventListener("click", function () { switchTab(s.targetTab); });
        card.appendChild(btn);
        btGrid.appendChild(card);
      });
    }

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
    var expW1cFigs = $("exp-p-w1c-figs");
    if (expW1cFigs) {
      expW1cFigs.addEventListener("click", function () {
        var order = ["fig1", "fig2", "fig3", "fig4"];
        var idx = order.indexOf(state.phase.w1cFigView);
        state.phase.w1cFigView = order[(idx + 1) % order.length];
        if ($("w1c-fig-view")) $("w1c-fig-view").value = state.phase.w1cFigView;
        $("exp-p-feedback").textContent = "Wall 1C Deep Figures switched to " + state.phase.w1cFigView.toUpperCase() + ".";
        renderWall1CDeepFiguresCard();
        var fc = $("wall1c-deep-figures-card");
        if (fc && typeof fc.scrollIntoView === "function") fc.scrollIntoView({ behavior: "smooth", block: "start" });
      });
    }
    var w1cViewSel = $("w1c-fig-view");
    if (w1cViewSel) {
      w1cViewSel.addEventListener("change", function (e) {
        state.phase.w1cFigView = e.target.value;
        renderWall1CDeepFiguresCard();
      });
    }
    var w1cSmSel = $("w1c-sm-pair");
    if (w1cSmSel) {
      w1cSmSel.addEventListener("change", function (e) {
        state.phase.w1cSmPair = e.target.value;
        renderWall1CDeepFiguresCard();
      });
    }
    var w1cExpBtn = $("btn-export-w1c-fig");
    if (w1cExpBtn) {
      w1cExpBtn.addEventListener("click", function () {
        exportCanvasPng("canvas-w1c-deep-figures", "collatz_w1c_deep_" + state.phase.w1cFigView + ".png");
      });
    }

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
    $("exp-w3-677").addEventListener("click", function () {
      var nextP = state.w3.p === 5 ? 3 : 5;
      var nextS = nextP === 5 ? 0.65 : 1.00;
      var nextR = nextP === 5 ? 2 : 3;
      state.w3.p = nextP; state.w3.r = nextR; state.w3.s = nextS; state.w3.A = "inf"; state.w3.c = 1;
      $("k-p").value = String(nextP); syncKirchhoffRBounds(); $("k-r").value = String(nextR);
      $("k-s").value = nextS.toFixed(2); $("k-A").value = "inf"; $("k-c").value = "1";
      $("exp-w3-feedback").textContent = nextP === 3
        ? "#668-#677 p=3, a=1.00: unfrozen (kp=-0.288), c_F(2)=1.000, c_min=3/64 (0.046875)! Click again for Foil-2 p5_twin."
        : "#668-#677 p5_twin (p=5, a=0.65): unfrozen (kp=-0.196 < 0) with c_F(2)=1.108 > 1 (L^2 diverges!).";
      renderWall3Tab();
    });
    $("exp-w3-micro").addEventListener("click", function () {
      var curSaw = state.w3.sawRegime;
      var curBind = state.w3.bindKey;
      if (curSaw === "p3_a1" && curBind === "3:6") {
        state.w3.sawRegime = "p3_a150";
        state.w3.bindKey = "3:6";
        $("exp-w3-feedback").textContent = "Microscope loaded: #650-subcritical p3_a150 (alpha=1.50 > alpha_KP=1.355), B=6 (N=486)!";
      } else if (curSaw === "p3_a150" && curBind === "3:6") {
        state.w3.sawRegime = "p5_twin";
        state.w3.bindKey = "5:4";
        $("exp-w3-feedback").textContent = "Microscope loaded: p5_twin (M=2..5) + binding policy p=5, B=4 (N=500)!";
      } else {
        state.w3.sawRegime = "p3_a1";
        state.w3.bindKey = "3:6";
        $("exp-w3-feedback").textContent = "Microscope loaded: p3_a1 sawtooth (M=2..8, N=4,374) + binding policy p=3, B=6 (N=486, rho_6=0.830458)!";
      }
      $("w3-saw-regime").value = state.w3.sawRegime;
      $("w3-bind-level").value = state.w3.bindKey;
      renderWall3MicroscopeSection();
      var card = $("wall3-microscope-card");
      if (card && typeof card.scrollIntoView === "function") {
        card.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });
    $("w3-saw-regime").addEventListener("change", function (e) {
      state.w3.sawRegime = e.target.value;
      renderWall3MicroscopeSection();
    });
    $("w3-bind-level").addEventListener("change", function (e) {
      state.w3.bindKey = e.target.value;
      renderWall3MicroscopeSection();
    });
    $("btn-export-sawtooth").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-sawtooth", "collatz_sawtooth_" + state.w3.sawRegime + ".png");
    });
    $("btn-export-binding").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-binding", "collatz_binding_policy_" + state.w3.bindKey.replace(":", "_B") + ".png");
    });
    $("exp-w3-deep").addEventListener("click", function () {
      if (state.w3.dphasePair === "p3") {
        state.w3.dphasePair = "p5"; state.w3.dphaseKey = "5:5";
        state.w3.dualPair = "p5"; state.w3.dualKey = "5:5";
        state.w3.addFftKey = "6:2";
        $("exp-w3-feedback").textContent = "Deep Q1 Portraits loaded: p=5 B=5 (N=2,500) Doob cloud & dual nu_B + Additive FFT L=6, r=2 (M=12)!";
      } else {
        state.w3.dphasePair = "p3"; state.w3.dphaseKey = "3:8";
        state.w3.dualPair = "p3"; state.w3.dualKey = "3:8";
        state.w3.addFftKey = "5:2";
        $("exp-w3-feedback").textContent = "Deep Q1 Portraits loaded: p=3 B=8 (N=4,374) Doob cloud & dual nu_B + Additive FFT L=5, r=2 (M=10)!";
      }
      $("w3-dphase-pair").value = state.w3.dphasePair;
      $("w3-dphase-level").value = state.w3.dphaseKey;
      $("w3-dual-pair").value = state.w3.dualPair;
      $("w3-dual-level").value = state.w3.dualKey;
      $("w3-addfft-config").value = state.w3.addFftKey;
      renderWall3DeepDiagnosticsSection();
      var deepCard = $("wall3-deep-diagnostics-card");
      if (deepCard && typeof deepCard.scrollIntoView === "function") {
        deepCard.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });
    $("w3-dphase-pair").addEventListener("change", function (e) {
      var pr = e.target.value === "p5" ? "p5" : "p3";
      state.w3.dphasePair = pr;
      state.w3.dphaseKey = pr === "p5" ? "5:5" : "3:8";
      $("w3-dphase-level").value = state.w3.dphaseKey;
      renderWall3DeepDiagnosticsSection();
    });
    $("w3-dphase-level").addEventListener("change", function (e) {
      state.w3.dphaseKey = e.target.value;
      state.w3.dphasePair = e.target.value.startsWith("5:") ? "p5" : "p3";
      $("w3-dphase-pair").value = state.w3.dphasePair;
      renderWall3DeepDiagnosticsSection();
    });
    $("w3-dphase-color").addEventListener("change", function (e) {
      state.w3.dphaseColor = e.target.value === "mod9" ? "mod9" : "padic";
      renderWall3DeepDiagnosticsSection();
    });
    $("w3-dual-pair").addEventListener("change", function (e) {
      var pr = e.target.value === "p5" ? "p5" : "p3";
      state.w3.dualPair = pr;
      state.w3.dualKey = pr === "p5" ? "5:5" : "3:8";
      $("w3-dual-level").value = state.w3.dualKey;
      renderWall3DeepDiagnosticsSection();
    });
    $("w3-dual-level").addEventListener("change", function (e) {
      state.w3.dualKey = e.target.value;
      state.w3.dualPair = e.target.value.startsWith("5:") ? "p5" : "p3";
      $("w3-dual-pair").value = state.w3.dualPair;
      renderWall3DeepDiagnosticsSection();
    });
    $("w3-addfft-config").addEventListener("change", function (e) {
      state.w3.addFftKey = e.target.value;
      renderWall3DeepDiagnosticsSection();
    });
    $("btn-export-dphase").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-doob-phase", "collatz_plot3_doob_phase_" + state.w3.dphaseKey.replace(":", "_B") + ".png");
    });
    $("btn-export-dual").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-dual-nu", "collatz_plot2_dual_nu_" + state.w3.dualKey.replace(":", "_B") + ".png");
    });
    $("btn-export-addfft").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-additive-fft", "collatz_plot1_additive_fft_L" + state.w3.addFftKey.replace(":", "_r") + ".png");
    });
    $("exp-w3-v173").addEventListener("click", function () {
      var order = ["v182", "req20", "sb707", "req19", "req18", "req17", "req16", "req13", "req06"];
      var idx = order.indexOf(state.w3.v173View);
      state.w3.v173View = order[(idx + 1) % order.length];
      $("w3-v173-view").value = state.w3.v173View;
      $("exp-w3-feedback").textContent = "Switched v1.87.0 (SB #762) Frontier Explorer to " + state.w3.v173View.toUpperCase() + " (exact verified data).";
      renderWall3V173FrontierSection();
      var vCard = $("wall3-v173-frontier-card");
      if (vCard && typeof vCard.scrollIntoView === "function") {
        vCard.scrollIntoView({ behavior: "smooth", block: "start" });
      }
    });
    $("w3-v173-view").addEventListener("change", function (e) {
      state.w3.v173View = e.target.value;
      renderWall3V173FrontierSection();
    });
    $("btn-export-v173").addEventListener("click", function () {
      exportCanvasPng("canvas-w3-v173-frontier", "collatz_v173_frontier_" + state.w3.v173View + ".png");
    });
    /* Phase 15 events: Quadrant filter, 5-Foil toggles, Wall 2 race scale, Wall 3 closure export */
    var qSel = $("quadrant-filter");
    if (qSel) {
      qSel.addEventListener("change", function (e) {
        state.mapQuadrantFilter = e.target.value;
        renderLandscapeQuadrant();
      });
    }
    var qExp = $("btn-export-quadrant");
    if (qExp) {
      qExp.addEventListener("click", function () {
        exportCanvasPng("canvas-landscape-quadrant", "collatz_2026_landscape_quadrant.png");
      });
    }
    [
      ["foil-prop-sign", "sign_blind"],
      ["foil-prop-oddc", "odd_c_cov"],
      ["foil-prop-sunit", "fixed_sunit"],
      ["foil-prop-gowers", "gowers_u"]
    ].forEach(function (pair) {
      var el = $(pair[0]);
      if (el) {
        el.addEventListener("change", function () {
          state.phase.foilProps[pair[1]] = el.checked;
          renderWall1CABAndFoilCard();
        });
      }
    });
    var w2Scale = $("w2-race-scale");
    if (w2Scale) {
      w2Scale.addEventListener("change", function (e) {
        state.w3.w2RaceScale = e.target.value === "linear" ? "linear" : "log";
        renderWall2RaceSection();
      });
    }
    var w2Exp = $("btn-export-w2-race");
    if (w2Exp) {
      w2Exp.addEventListener("click", function () {
        exportCanvasPng("canvas-wall2-race", "collatz_wall2_fixed_barrier_race_" + state.w3.w2RaceScale + ".png");
      });
    }
    var w3cExp = $("btn-export-w3-closure");
    if (w3cExp) {
      w3cExp.addEventListener("click", function () {
        exportCanvasPng("canvas-wall3-closure", "collatz_wall3_closure_and_trichotomy.png");
      });
    }
    var expW2Race = $("exp-w2-race");
    if (expW2Race) {
      expW2Race.addEventListener("click", function () {
        state.w3.w2RaceScale = state.w3.w2RaceScale === "linear" ? "log" : "linear";
        if ($("w2-race-scale")) $("w2-race-scale").value = state.w3.w2RaceScale;
        $("exp-w3-feedback").textContent = "Wall 2 Fixed-Barrier Race set to " + state.w3.w2RaceScale.toUpperCase() + " scale (Lundberg cliff c' = 1.000).";
        renderWall2RaceSection();
        var card = $("wall2-race-card");
        if (card && typeof card.scrollIntoView === "function") card.scrollIntoView({ behavior: "smooth", block: "start" });
      });
    }
    var expW3Clos = $("exp-w3-closure");
    if (expW3Clos) {
      expW3Clos.addEventListener("click", function () {
        $("exp-w3-feedback").textContent = "Wall 3 Closure Story: p=3,a=1 CLOSED (El Jaouhari '26); DE-0664 blows up 1.110^d on p5_twin; SB #731 q_*(5)=1.536 < 2.";
        renderWall3ClosureSection();
        var card = $("wall3-closure-card");
        if (card && typeof card.scrollIntoView === "function") card.scrollIntoView({ behavior: "smooth", block: "start" });
      });
    }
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

    /* Phase 18: Flagship Showcase & Challenge.lean Contracts */
    var kpiCC = $("kpi-challenge-contracts");
    if (kpiCC) {
      kpiCC.addEventListener("click", function () {
        switchTab("map");
        requestAnimationFrame(function () {
          var card = $("flagship-showcase-card");
          if (card && typeof card.scrollIntoView === "function") {
            card.scrollIntoView({ behavior: "smooth", block: "start" });
          }
        });
      });
    }
    var fsMode = $("flagship-view-mode");
    if (fsMode) {
      fsMode.addEventListener("change", function (e) {
        state.flagship.viewMode = e.target.value;
        renderFlagshipShowcase();
      });
    }
    var fsScale = $("flagship-ladder-scale");
    if (fsScale) {
      fsScale.addEventListener("change", function (e) {
        state.flagship.ladderScale = e.target.value;
        renderFlagshipShowcase();
      });
    }
    var fsExport = $("btn-export-flagship");
    if (fsExport) {
      fsExport.addEventListener("click", function () {
        exportCanvasPng("canvas-flagship-triptych", "collatz_v184_flagship_" + state.flagship.viewMode + ".png");
      });
    }
    document.querySelectorAll("#challenge-filter-bar .cluster-btn").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.flagship.contractGroup = btn.getAttribute("data-group") || "ALL";
        document.querySelectorAll("#challenge-filter-bar .cluster-btn").forEach(function (b) {
          b.classList.toggle("active", b === btn);
        });
        renderChallengeContracts();
      });
    });

    /* Atlas */
    var kpi12 = $("kpi-12-walls");
    if (kpi12) {
      kpi12.addEventListener("click", function () {
        switchTab("atlas");
        requestAnimationFrame(function () {
          var card = $("twelve-walls-card");
          if (card && typeof card.scrollIntoView === "function") {
            card.scrollIntoView({ behavior: "smooth", block: "start" });
          }
        });
      });
    }
    var epExport = $("btn-export-epochs");
    if (epExport) {
      epExport.addEventListener("click", function () {
        exportCanvasPng("canvas-atlas-epochs", "collatz_campaign_epochs_de0001_de0677.png");
      });
    }
    document.querySelectorAll("#twelve-wall-filter .cluster-btn").forEach(function (btn) {
      btn.addEventListener("click", function () {
        state.atlas.wallCluster = btn.getAttribute("data-cluster") || "ALL";
        document.querySelectorAll("#twelve-wall-filter .cluster-btn").forEach(function (b) {
          b.classList.toggle("active", b === btn);
        });
        renderTwelveWallsGrid();
      });
    });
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
      wall3Q1Tower: lastWall3Q1Tower ? {
        p: lastWall3Q1Tower.p,
        alpha: lastWall3Q1Tower.alpha,
        cF2: lastWall3Q1Tower.cF2,
        cF2Err: lastWall3Q1Tower.cF2Err,
        kpEntropy: lastWall3Q1Tower.kpEntropy,
        kpDerivErr: lastWall3Q1Tower.kpDerivErr,
        l2Diverges: lastWall3Q1Tower.l2Diverges,
        rLo3: lastWall3Q1Tower.rLo3,
        rMid3: lastWall3Q1Tower.rMid3,
        rHi3: lastWall3Q1Tower.rHi3,
        factorErr: lastWall3Q1Tower.factorErr,
        cMinTwoBranch: lastWall3Q1Tower.cMinTwoBranch,
        inUniformUnitBand: lastWall3Q1Tower.inUniformUnitBand,
        fourRegimeKpSeparates: lastWall3Q1Tower.fourRegimeKpSeparates,
        p5TwinL2Diverges: lastWall3Q1Tower.p5TwinL2Diverges,
        allOk: lastWall3Q1Tower.allOk
      } : null,
      wall3Sawtooth: lastWall3Sawtooth ? {
        regimeId: lastWall3Sawtooth.regimeId,
        p: lastWall3Sawtooth.p,
        alpha: lastWall3Sawtooth.alpha,
        maxM: lastWall3Sawtooth.maxM,
        topMinVal: lastWall3Sawtooth.topMinVal,
        topMaxVal: lastWall3Sawtooth.topMaxVal,
        topMinRes: lastWall3Sawtooth.topMinRes,
        topArgminTheta: lastWall3Sawtooth.topArgminTheta,
        topArgmaxTheta: lastWall3Sawtooth.topArgmaxTheta,
        maxMeanErr: lastWall3Sawtooth.maxMeanErr,
        maxRecErr: lastWall3Sawtooth.maxRecErr,
        poleAtHalf: lastWall3Sawtooth.poleAtHalf,
        allOk: lastWall3Sawtooth.allOk
      } : null,
      wall3Binding: lastWall3Binding ? {
        p: lastWall3Binding.p,
        B: lastWall3Binding.B,
        alpha: lastWall3Binding.alpha,
        nStates: lastWall3Binding.nStates,
        rhoB: lastWall3Binding.rhoB,
        bOneMinusRho: lastWall3Binding.bOneMinusRho,
        bellmanGap: lastWall3Binding.bellmanGap,
        qMin: lastWall3Binding.qMin,
        qMax: lastWall3Binding.qMax,
        qSpread: lastWall3Binding.qSpread,
        tightFrac: lastWall3Binding.tightFrac,
        branchCounts: lastWall3Binding.branchCounts,
        allOk: lastWall3Binding.allOk
      } : null,
      wall3DoobPhase: lastWall3DoobPhase ? {
        pairId: lastWall3DoobPhase.pairId,
        p: lastWall3DoobPhase.p,
        B: lastWall3DoobPhase.B,
        nStates: lastWall3DoobPhase.left.nStates,
        allOk: lastWall3DoobPhase.allOk,
        left: {
          rhoB: lastWall3DoobPhase.left.rhoB,
          bellmanGap: lastWall3DoobPhase.left.bellmanGap,
          qMin: lastWall3DoobPhase.left.qMin,
          qMax: lastWall3DoobPhase.left.qMax,
          olsR2: lastWall3DoobPhase.left.olsR2,
          condStdRms: lastWall3DoobPhase.left.condStdRms,
          cloudThicknessRatio: lastWall3DoobPhase.left.cloudThicknessRatio
        },
        right: {
          rhoB: lastWall3DoobPhase.right.rhoB,
          bellmanGap: lastWall3DoobPhase.right.bellmanGap,
          qMin: lastWall3DoobPhase.right.qMin,
          qMax: lastWall3DoobPhase.right.qMax,
          olsR2: lastWall3DoobPhase.right.olsR2,
          condStdRms: lastWall3DoobPhase.right.condStdRms,
          cloudThicknessRatio: lastWall3DoobPhase.right.cloudThicknessRatio
        }
      } : null,
      wall3DualNu: lastWall3DualNu ? {
        pairId: lastWall3DualNu.pairId,
        p: lastWall3DualNu.p,
        B: lastWall3DualNu.B,
        nStates: lastWall3DualNu.top.nStates,
        allOk: lastWall3DualNu.allOk,
        top: {
          eqErr: lastWall3DualNu.top.eqErr,
          tvHaar: lastWall3DualNu.top.tvHaar,
          hDim: lastWall3DualNu.top.hDim,
          d2Dim: lastWall3DualNu.top.d2Dim,
          massOnCold: lastWall3DualNu.top.massOnCold,
          topAtom: lastWall3DualNu.top.topAtoms[0]
        },
        bottom: {
          eqErr: lastWall3DualNu.bottom.eqErr,
          tvHaar: lastWall3DualNu.bottom.tvHaar,
          hDim: lastWall3DualNu.bottom.hDim,
          d2Dim: lastWall3DualNu.bottom.d2Dim,
          massOnCold: lastWall3DualNu.bottom.massOnCold,
          topAtom: lastWall3DualNu.bottom.topAtoms[0]
        }
      } : null,
      wall3AdditiveFft: lastWall3AdditiveFft ? {
        L: lastWall3AdditiveFft.L,
        r: lastWall3AdditiveFft.r,
        M: lastWall3AdditiveFft.M,
        mod: lastWall3AdditiveFft.mod,
        maxParsevalErr: lastWall3AdditiveFft.maxParsevalErr,
        allOk: lastWall3AdditiveFft.allOk,
        p3_a1: {
          delta: lastWall3AdditiveFft.regimes.p3_a1.delta,
          maxHi: lastWall3AdditiveFft.regimes.p3_a1.maxHi,
          l1Hi: lastWall3AdditiveFft.regimes.p3_a1.l1Hi,
          csHi: lastWall3AdditiveFft.regimes.p3_a1.csHi
        },
        p3_a150: {
          delta: lastWall3AdditiveFft.regimes.p3_a150.delta,
          maxHi: lastWall3AdditiveFft.regimes.p3_a150.maxHi,
          l1Hi: lastWall3AdditiveFft.regimes.p3_a150.l1Hi,
          csHi: lastWall3AdditiveFft.regimes.p3_a150.csHi
        },
        sb677_zc: {
          delta: lastWall3AdditiveFft.regimes.sb677_zc.delta,
          maxHi: lastWall3AdditiveFft.regimes.sb677_zc.maxHi,
          l1Hi: lastWall3AdditiveFft.regimes.sb677_zc.l1Hi,
          csHi: lastWall3AdditiveFft.regimes.sb677_zc.csHi
        }
      } : null,
      orbit: lastOrbitData ? {
        seed: lastOrbitData.seed,
        steps: lastOrbitData.rows.length,
        hMin: lastOrbitData.hMin,
        carryDensity: lastOrbitData.carryDensity
      } : null,
      v173Frontier: D.FRONTIER_V173 ? {
        view: state.w3.v173View,
        releaseTag: D.FRONTIER.releaseTag,
        leanDeclTotal: D.FRONTIER.leanDeclTotal,
        deTotal: D.FRONTIER.deTotal,
        w3FamiliesRetired: D.FRONTIER.w3FamiliesRetired,
        w3FamiliesTotal: D.FRONTIER.w3FamiliesTotal,
        p3_a1_beta13: D.FRONTIER_V173.req17.p3_a1[D.FRONTIER_V173.req17.p3_a1.length - 1][1],
        p3_a1_elogs13: D.FRONTIER_V173.req16.p3_a1[D.FRONTIER_V173.req16.p3_a1.length - 1][5],
        req06_h3_m19: D.FRONTIER_V173.req06.h3[D.FRONTIER_V173.req06.h3.length - 1],
        p3_a1_bcond115_m16: D.FRONTIER_V173.req18.p3_a1[D.FRONTIER_V173.req18.p3_a1.length - 1][5],
        p3_a1_logkap32_m16: D.FRONTIER_V173.req19.p3_a1[D.FRONTIER_V173.req19.p3_a1.length - 1][5],
        p3_a1_doeblin15: D.FRONTIER_V173.req20 ? D.FRONTIER_V173.req20.p3_a1[D.FRONTIER_V173.req20.p3_a1.length - 1][1] : null,
        p3_a1_sigma2_15: D.FRONTIER_V173.req20 ? D.FRONTIER_V173.req20.p3_a1[D.FRONTIER_V173.req20.p3_a1.length - 1][2] : null,
        sb707_p3a1_capD11: D.FRONTIER_V173.sb707 ? D.FRONTIER_V173.sb707.regimes.p3_a1.capD : null,
        sb707_rayleigh: D.FRONTIER_V173.sb707 ? D.FRONTIER_V173.sb707.rayleigh : null,
        pt332_supremum_c: D.FRONTIER_V173.v182 ? D.FRONTIER_V173.v182.ptFixedBarrier[5].c : null,
        sb748_h3inf: D.FRONTIER_V173.v182 ? D.FRONTIER_V173.v182.abChernoff748[3].h : null
      } : null,
      landscape2026: D.LANDSCAPE_2026 ? (function () {
        var activeProps = Object.keys(state.phase.foilProps).filter(function (k) { return Boolean(state.phase.foilProps[k]); });
        var qShown = D.LANDSCAPE_2026.rigourQuadrant.filter(function (nd) {
          return state.mapQuadrantFilter === "all" || nd.group === state.mapQuadrantFilter;
        });
        var foilHits = D.LANDSCAPE_2026.foilStressCases.filter(function (fc) {
          return fc.killedBy.some(function (pk) { return activeProps.indexOf(pk) >= 0; });
        });
        var aP5 = 0.650919;
        var muP5 = Math.pow(2, aP5) / (Math.pow(2, aP5) - 1);
        var fP5 = (Math.pow(2, aP5) - 1) * Math.pow(2, (1 - aP5) * muP5);
        var fA1 = (Math.pow(2, 1.0) - 1) * Math.pow(2, 0.0);
        return {
          quadrantFilter: state.mapQuadrantFilter,
          quadrantCount: qShown.length,
          ab748SubHalfCount: 12,
          foilHitsCount: foilHits.length,
          foilHitIds: foilHits.map(function (f) { return f.id; }),
          w2RaceScale: state.w3.w2RaceScale,
          pt337SupremumC: D.LANDSCAPE_2026.fixedBarrierRace.lean[D.LANDSCAPE_2026.fixedBarrierRace.lean.length - 1].c,
          rstation498C: D.LANDSCAPE_2026.fixedBarrierRace.prose[D.LANDSCAPE_2026.fixedBarrierRace.prose.length - 1].c,
          qStarP5: D.LANDSCAPE_2026.wall3Closure.oddPrimeQStar[1].qStar,
          de0664BlowupP5: fP5,
          de0664DipA1: fA1
        };
      })() : null,
      wall1cDeepFigures: D.WALL1C_DEEP_FIGURES ? (function () {
        var c74 = M.computeChristoffelVsFloor752(7, 4);
        var c85 = M.computeChristoffelVsFloor752(8, 5);
        var aff = M.computePost235AffineCheck(27);
        return {
          view: state.phase.w1cFigView,
          smPair: state.phase.w1cSmPair,
          christoffel74: (3n * BigInt(c74.christoffelRhs)).toString(),
          floorAlpha74: c74.floorAlphaRhs,
          christoffel85: (3n * BigInt(c85.christoffelRhs)).toString(),
          post235Err: aff.err,
          h2M1Count: D.WALL1C_DEEP_FIGURES.fig2.sb752M1.h2,
          necklace3x1IntHits: D.WALL1C_DEEP_FIGURES.fig4.int3x1,
          necklaceFoilIntHits: D.WALL1C_DEEP_FIGURES.fig4.intFoil
        };
      })() : null,
      irreducibleTaxonomy: D.IRREDUCIBLE_TAXONOMY ? {
        wallsCount: D.IRREDUCIBLE_TAXONOMY.twelveWalls.length,
        epochsCount: D.IRREDUCIBLE_TAXONOMY.epochs.length,
        epochsLoggedTotal: D.IRREDUCIBLE_TAXONOMY.epochs.reduce(function (a, e) { return a + e.total; }, 0),
        breakthroughCount: D.IRREDUCIBLE_TAXONOMY.breakthroughSpecs.length,
        activeCluster: state.atlas.wallCluster
      } : null,
      flagshipShowcase: (D.FLAGSHIP_SHOWCASE && D.CHALLENGE_CONTRACTS) ? {
        viewMode: state.flagship.viewMode,
        ladderScale: state.flagship.ladderScale,
        contractGroup: state.flagship.contractGroup,
        selectedContractId: state.flagship.selectedContractId,
        totalContracts: D.CHALLENGE_CONTRACTS.contracts.length,
        sbContracts: D.CHALLENGE_CONTRACTS.meta.sb.count,
        atlasContracts: D.CHALLENGE_CONTRACTS.meta.atlas.count,
        ptContracts: D.CHALLENGE_CONTRACTS.meta.pt.count,
        phase4PrimesCount: D.FLAGSHIP_SHOWCASE.phase4Curves.length,
        p5TwinTopM: D.FLAGSHIP_SHOWCASE.p5TwinFrontier.ms[D.FLAGSHIP_SHOWCASE.p5TwinFrontier.ms.length - 1],
        p5TwinMinH13: D.FLAGSHIP_SHOWCASE.p5TwinFrontier.minH[D.FLAGSHIP_SHOWCASE.p5TwinFrontier.minH.length - 1],
        ladderCramer: D.FLAGSHIP_SHOWCASE.fixedBarrierLadder[4].c,
        ladderProseRec: D.FLAGSHIP_SHOWCASE.fixedBarrierLadder[6].c,
        ladderCliff: D.FLAGSHIP_SHOWCASE.fixedBarrierLadder[7].c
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
