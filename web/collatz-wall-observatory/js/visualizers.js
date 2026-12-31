/* Collatz Wall Observatory: HiDPI Canvas & SVG Visualisation Suite
 * Attaches to window.CollatzObservatory.VIZ (classic non-module script, zero CDN).
 * Uses Okabe-Ito CVD-safe palette and CSS theme variables for Dark/Light contrast.
 */
(function () {
  "use strict";

  var root = window.CollatzObservatory = window.CollatzObservatory || {};

  var OI = {
    blue: "#0072B2",
    orange: "#D55E00",
    teal: "#009E73",
    gold: "#E69F00",
    purple: "#CC79A7",
    sky: "#56B4E9",
    slate: "#64748B",
    crimson: "#C2410C"
  };

  function getThemeColors() {
    var cs = getComputedStyle(document.documentElement);
    function v(name, fallback) {
      var val = cs.getPropertyValue(name);
      return val && val.trim() ? val.trim() : fallback;
    }
    return {
      bg: v("--canvas-bg", "#0b1220"),
      panel: v("--surface-2", "#111b2e"),
      border: v("--border", "#243451"),
      text: v("--text", "#e2e8f0"),
      muted: v("--text-muted", "#94a3b8"),
      grid: v("--grid-line", "rgba(148,163,184,0.16)"),
      isLight: document.documentElement.getAttribute("data-theme") === "light"
    };
  }

  function prepCanvas(canvas, minH) {
    var parent = canvas.parentElement;
    var rect = parent ? parent.getBoundingClientRect() : canvas.getBoundingClientRect();
    var cssW = Math.max(280, Math.floor(rect.width - 2));
    var cssH = Math.max(minH || 240, Number(canvas.getAttribute("data-height")) || minH || 240);
    var dpr = Math.min(2, window.devicePixelRatio || 1);
    canvas.width = Math.floor(cssW * dpr);
    canvas.height = Math.floor(cssH * dpr);
    canvas.style.width = cssW + "px";
    canvas.style.height = cssH + "px";
    var ctx = canvas.getContext("2d");
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    var tc = getThemeColors();
    ctx.fillStyle = tc.bg;
    ctx.fillRect(0, 0, cssW, cssH);
    return { ctx: ctx, w: cssW, h: cssH, tc: tc };
  }

  function drawRoundedRect(ctx, x, y, w, h, r) {
    ctx.beginPath();
    ctx.moveTo(x + r, y);
    ctx.lineTo(x + w - r, y);
    ctx.quadraticCurveTo(x + w, y, x + w, y + r);
    ctx.lineTo(x + w, y + h - r);
    ctx.quadraticCurveTo(x + w, y + h, x + w - r, y + h);
    ctx.lineTo(x + r, y + h);
    ctx.quadraticCurveTo(x, y + h, x, y + h - r);
    ctx.lineTo(x, y + r);
    ctx.quadraticCurveTo(x, y, x + r, y);
    ctx.closePath();
  }

  /* ---------------- 1. Grand Wall Map SVG ---------------- */

  function renderWallMapSVG(container, selectedId, onSelectNode) {
    var data = root.DATA;
    var tc = getThemeColors();
    var W = 1040;
    var H = 452;
    var ns = "http://www.w3.org/2000/svg";

    function el(tag, attrs, parent) {
      var node = document.createElementNS(ns, tag);
      if (attrs) {
        Object.keys(attrs).forEach(function (k) {
          node.setAttribute(k, String(attrs[k]));
        });
      }
      if (parent) parent.appendChild(node);
      return node;
    }

    container.innerHTML = "";
    var svg = el("svg", {
      viewBox: "0 0 " + W + " " + H,
      class: "wall-map-svg",
      role: "img",
      "aria-label": "Collatz Proof Architecture and Five Open Mathematical Walls"
    }, container);

    /* Draw subtle layer band backgrounds (labels drawn after arrows for crispness) */
    var bands = [
      { y: 12, h: 108, label: "SOLVED PILLARS (0 sorry, Lean v4.36.0)", fill: tc.isLight ? "rgba(0,158,115,0.06)" : "rgba(0,158,115,0.08)", stroke: "rgba(0,158,115,0.28)" },
      { y: 138, h: 108, label: "EXACT REDUCTIONS & PARTIAL FRONTIER", fill: tc.isLight ? "rgba(0,114,178,0.06)" : "rgba(0,114,178,0.09)", stroke: "rgba(0,114,178,0.28)" },
      { y: 266, h: 174, label: "FIVE WALLS: CLASSICAL WALL 3 EXT. CLOSED | CIRCUIT-BREAKER GATES BLOCK COLLATZ", fill: tc.isLight ? "rgba(213,94,0,0.06)" : "rgba(213,94,0,0.09)", stroke: "rgba(213,94,0,0.34)" }
    ];
    bands.forEach(function (b) {
      el("rect", { x: 10, y: b.y, width: W - 20, height: b.h, rx: 10, fill: b.fill, stroke: b.stroke, "stroke-width": 1 }, svg);
    });

    /* Compute node geometry */
    var pos = {};
    data.WALL_MAP_NODES.forEach(function (n) {
      if (n.row === 0 || n.row === 1) {
        var bw = 232;
        var gap = 18;
        var startX = 28;
        pos[n.id] = {
          x: startX + n.col * (bw + gap),
          y: n.row === 0 ? 40 : 166,
          w: bw,
          h: 66
        };
      } else {
        var ww = 188;
        var wgap = 13;
        var wStart = 24;
        pos[n.id] = {
          x: wStart + n.col * (ww + wgap),
          y: 298,
          w: ww,
          h: 82
        };
      }
    });

    /* Defs for arrow heads */
    var defs = el("defs", {}, svg);
    var mk = el("marker", { id: "wm-arrow", markerWidth: 8, markerHeight: 8, refX: 7, refY: 3.5, orient: "auto" }, defs);
    el("polygon", { points: "0 0, 8 3.5, 0 7", fill: tc.muted }, mk);
    var mkW = el("marker", { id: "wm-arrow-wall", markerWidth: 8, markerHeight: 8, refX: 7, refY: 3.5, orient: "auto" }, defs);
    el("polygon", { points: "0 0, 8 3.5, 0 7", fill: OI.orange }, mkW);

    /* Draw curved connector edges */
    data.WALL_MAP_EDGES.forEach(function (pair) {
      var a = pos[pair[0]];
      var b = pos[pair[1]];
      if (!a || !b) return;
      var x1 = a.x + a.w / 2;
      var y1 = a.y + a.h;
      var x2 = b.x + b.w / 2;
      var y2 = b.y;
      var isToWall = pair[1].indexOf("wall-") === 0;
      var my = (y1 + y2) / 2;
      el("path", {
        d: "M " + x1 + " " + y1 + " C " + x1 + " " + my + ", " + x2 + " " + my + ", " + x2 + " " + (y2 - 2),
        fill: "none",
        stroke: isToWall ? OI.orange : tc.muted,
        "stroke-width": isToWall ? 1.5 : 1.3,
        "stroke-dasharray": isToWall ? "5 4" : "none",
        opacity: isToWall ? 0.72 : 0.55,
        "marker-end": isToWall ? "url(#wm-arrow-wall)" : "url(#wm-arrow)"
      }, svg);
    });

      /* Draw band labels with pill backing so arrows never collide with text */
      bands.forEach(function (b) {
        var lw = b.label.length * 6.4 + 18;
        el("rect", {
          x: 20, y: b.y + 5, width: lw, height: 17, rx: 4,
          fill: tc.isLight ? "#f8fafc" : "#0b1324", opacity: 0.94
        }, svg);
        var lbl = el("text", {
          x: 28, y: b.y + 17, fill: tc.muted,
          "font-size": 10.2, "font-weight": 700, "letter-spacing": 0.4
        }, svg);
        lbl.textContent = b.label;
      });

      /* Draw nodes */
      data.WALL_MAP_NODES.forEach(function (n) {
      var g = pos[n.id];
      var isSelected = n.id === selectedId;
      var isWall3Closed = n.id === "wall-3";
      var strokeCol = (n.kind === "pillar" || isWall3Closed) ? OI.teal : (n.kind === "reduction" ? OI.blue : OI.orange);
      var fillCol = tc.isLight ? "#ffffff" : "#0f172a";
      if (isSelected) {
        fillCol = isWall3Closed
          ? (tc.isLight ? "#ecfdf5" : "#0a2822")
          : (n.kind === "wall"
            ? (tc.isLight ? "#fff7ed" : "#27170e")
            : (tc.isLight ? "#f0f9ff" : "#0e2238"));
      }

      var clipId = "clip-" + n.id;
      var cp = el("clipPath", { id: clipId }, defs);
      el("rect", { x: g.x + 6, y: g.y + 2, width: g.w - 12, height: g.h - 4, rx: 4 }, cp);

      var grp = el("g", {
        class: "wm-node " + (isSelected ? "wm-selected" : ""),
        "data-node-id": n.id,
        style: "cursor:pointer;",
        tabindex: "0",
        role: "button",
        "aria-label": n.title + " (" + n.tag + ")"
      }, svg);

      if (isSelected) {
        el("rect", {
          x: g.x - 3, y: g.y - 3, width: g.w + 6, height: g.h + 6, rx: 10,
          fill: "none", stroke: strokeCol, "stroke-width": 2.4, opacity: 0.9
        }, grp);
      }

      el("rect", {
        x: g.x, y: g.y, width: g.w, height: g.h, rx: 8,
        fill: fillCol, stroke: strokeCol, "stroke-width": n.kind === "wall" ? 1.9 : 1.4
      }, grp);

      /* Top accent bar */
      el("rect", {
        x: g.x + 1, y: g.y + 1, width: g.w - 2, height: 5, rx: 3,
        fill: strokeCol, opacity: 0.88
      }, grp);

      var inner = el("g", { "clip-path": "url(#" + clipId + ")" }, grp);

      /* Badge */
      var badgeText = n.kind === "wall"
        ? (isWall3Closed ? "Wall 3 | CLOSED (p=3,a=1)" : n.wallTag + " | OPEN")
        : n.tag;
      var badgeEl = el("text", {
        x: g.x + 10, y: g.y + 20, fill: strokeCol, "font-size": 9.6, "font-weight": 700
      }, inner);
      badgeEl.textContent = badgeText;

      /* Title (wrap carefully if long on narrow wall boxes) */
      var titleEl = el("text", {
        x: g.x + 10, y: g.y + 37, fill: tc.text,
        "font-size": n.kind === "wall" ? 10.9 : 12.1, "font-weight": 700
      }, inner);
      var maxChars = n.kind === "wall" ? 23 : 30;
      if (n.title.length <= maxChars) {
        titleEl.textContent = n.title;
      } else {
        var cut = n.title.lastIndexOf(" ", maxChars);
        if (cut < 8) cut = maxChars;
        var s1 = el("tspan", { x: g.x + 10, dy: 0 }, titleEl);
        s1.textContent = n.title.slice(0, cut);
        var s2 = el("tspan", { x: g.x + 10, dy: 13 }, titleEl);
        s2.textContent = n.title.slice(cut + 1);
      }

      if (isWall3Closed) {
        /* Amber inset chip highlighting open Flagship 2 sequels */
        el("rect", {
          x: g.x + 10, y: g.y + 60, width: g.w - 20, height: 15, rx: 4,
          fill: tc.isLight ? "rgba(230,159,0,0.18)" : "rgba(230,159,0,0.22)",
          stroke: OI.gold, "stroke-width": 0.9
        }, inner);
        var seqEl = el("text", {
          x: g.x + g.w / 2, y: g.y + 70.5, fill: tc.isLight ? "#92400e" : "#fbbf24",
          "font-size": 8.4, "font-weight": 700, "text-anchor": "middle"
        }, inner);
        seqEl.textContent = "Sequels: a<1, p=5 OPEN";
      } else {
        /* Subtitle strictly clamped inside box width */
        var subY = n.kind === "wall" ? (n.title.length > maxChars ? g.y + 68 : g.y + 58) : g.y + 55;
        var maxSub = n.kind === "wall" ? 28 : 34;
        var subEl = el("text", {
          x: g.x + 10, y: subY, fill: tc.muted,
          "font-size": n.kind === "wall" ? 8.6 : 9.4,
          "font-family": "ui-monospace, SFMono-Regular, Menlo, monospace"
        }, inner);
        subEl.textContent = n.subtitle.length > maxSub ? n.subtitle.slice(0, maxSub - 2) + ".." : n.subtitle;
      }

      grp.addEventListener("click", function () {
        if (onSelectNode) onSelectNode(n.id);
      });
      grp.addEventListener("keydown", function (ev) {
        if (ev.key === "Enter" || ev.key === " ") {
          ev.preventDefault();
          if (onSelectNode) onSelectNode(n.id);
        }
      });
    });

    /* Two vermilion Circuit-Breaker Gates leaving Wall 3 toward Wall 1C and Wall 2 */
    var w3Pos = pos["wall-3"];
    var w2Pos = pos["wall-2"];
    var w1cPos = pos["wall-1c"];
    if (w3Pos && w2Pos && w1cPos) {
      var cb1StartX = w3Pos.x + w3Pos.w * 0.35;
      var cb1EndX = w1cPos.x + w1cPos.w * 0.5;
      var cb1StartY = w3Pos.y + w3Pos.h;
      var cb1Y = 420;
      el("path", {
        d: "M " + cb1StartX + " " + cb1StartY + " C " + cb1StartX + " " + cb1Y + ", " + cb1EndX + " " + cb1Y + ", " + cb1EndX + " " + (w1cPos.y + w1cPos.h + 2),
        fill: "none", stroke: OI.orange, "stroke-width": 1.6, "stroke-dasharray": "5 3", opacity: 0.9,
        "marker-end": "url(#wm-arrow-wall)"
      }, svg);

      var cb2StartX = w3Pos.x + w3Pos.w * 0.72;
      var cb2EndX = w2Pos.x + w2Pos.w * 0.5;
      var cb2Y = 398;
      el("path", {
        d: "M " + cb2StartX + " " + cb1StartY + " C " + cb2StartX + " " + cb2Y + ", " + cb2EndX + " " + cb2Y + ", " + cb2EndX + " " + (w2Pos.y + w2Pos.h + 2),
        fill: "none", stroke: OI.orange, "stroke-width": 1.6, "stroke-dasharray": "5 3", opacity: 0.9,
        "marker-end": "url(#wm-arrow-wall)"
      }, svg);

      function drawGatePill(cx, cy, txt) {
        var pw = txt.length * 5.25 + 22;
        el("rect", {
          x: cx - pw / 2, y: cy - 9, width: pw, height: 18, rx: 9,
          fill: tc.isLight ? "#fff7ed" : "#2b130a",
          stroke: OI.orange, "stroke-width": 1.3
        }, svg);
        var tEl = el("text", {
          x: cx, y: cy + 3.2, fill: tc.isLight ? "#9a3412" : "#fdba74",
          "font-size": 8.6, "font-weight": 700, "text-anchor": "middle"
        }, svg);
        tEl.textContent = txt;
      }
      drawGatePill((cb1StartX + cb1EndX) / 2 - 42, 419, "GATE: Sign-Symmetry (3x-1 / 3x+5)");
      drawGatePill((cb2StartX + cb2EndX) / 2 + 12, 396, "GATE: Lundberg Cliff (c' = 0.07 -> 1.00)");
    }
  }

  /* ---------------- 2. Strict-Ballot Cone Canvas ---------------- */

  function renderBallotConeCanvas(canvas, analysis) {
    var p = prepCanvas(canvas, 290);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 50, r: 22, t: 28, b: 42 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var L = analysis.L;
    var a0 = root.MATH.ALPHA_BALLOT;

    function sx(t) { return pad.l + (t / L) * pw; }
    function sy(m) { return pad.t + ph - (m / L) * ph; }

    /* Forbidden region below critical line */
    ctx.beginPath();
    ctx.moveTo(sx(0), sy(0));
    ctx.lineTo(sx(L), sy(0));
    ctx.lineTo(sx(L), sy(L * a0));
    ctx.closePath();
    ctx.fillStyle = tc.isLight ? "rgba(213,94,0,0.09)" : "rgba(213,94,0,0.14)";
    ctx.fill();

    /* Allowed ballot cone */
    ctx.beginPath();
    ctx.moveTo(sx(0), sy(0));
    ctx.lineTo(sx(L), sy(L * a0));
    ctx.lineTo(sx(L), sy(L));
    ctx.lineTo(sx(0), sy(L));
    ctx.closePath();
    ctx.fillStyle = tc.isLight ? "rgba(0,158,115,0.06)" : "rgba(0,158,115,0.10)";
    ctx.fill();

    /* Grid */
    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    var stepG = L <= 10 ? 2 : 3;
    ctx.font = "11px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "center";
    for (var gx = 0; gx <= L; gx += stepG) {
      ctx.beginPath();
      ctx.moveTo(sx(gx), pad.t);
      ctx.lineTo(sx(gx), pad.t + ph);
      ctx.stroke();
      ctx.fillText(String(gx), sx(gx), pad.t + ph + 16);
    }
    ctx.textAlign = "right";
    for (var gy = 0; gy <= L; gy += stepG) {
      ctx.beginPath();
      ctx.moveTo(pad.l, sy(gy));
      ctx.lineTo(pad.l + pw, sy(gy));
      ctx.stroke();
      ctx.fillText(String(gy), pad.l - 8, sy(gy) + 4);
    }

    /* Sample strict-ballot paths (capped to 180 for clarity & crispness) */
    var words = analysis.words || [];
    var stride = Math.max(1, Math.floor(words.length / 180));
    ctx.lineWidth = 1.1;
    for (var wi = 0; wi < words.length; wi += stride) {
      var wd = words[wi];
      if (analysis.exciseAllOnes && wd.isAllOnes) continue;
      var isBoundary = wd.m === analysis.mMin;
      ctx.strokeStyle = isBoundary
        ? "rgba(213,94,0,0.48)"
        : (tc.isLight ? "rgba(0,114,178,0.18)" : "rgba(86,180,233,0.19)");
      ctx.beginPath();
      ctx.moveTo(sx(0), sy(0));
      var mCur = 0;
      for (var t = 0; t < L; t += 1) {
        mCur += wd.bits[t];
        ctx.lineTo(sx(t + 1), sy(mCur));
      }
      ctx.stroke();
    }

    /* 1^L spine anchor */
    if (analysis.allOnesPresent) {
      ctx.strokeStyle = OI.gold;
      ctx.lineWidth = 2.6;
      ctx.beginPath();
      ctx.moveTo(sx(0), sy(0));
      ctx.lineTo(sx(L), sy(L));
      ctx.stroke();
    }

    /* Critical line m = L * log_3(2) */
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 2.2;
    ctx.setLineDash([6, 4]);
    ctx.beginPath();
    ctx.moveTo(sx(0), sy(0));
    ctx.lineTo(sx(L), sy(L * a0));
    ctx.stroke();
    ctx.setLineDash([]);

    /* Titles & labels */
    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Strict-Ballot Tree C_L (" + analysis.count + " words, m_min = " + analysis.mMin + ")", pad.l, 18);

    ctx.fillStyle = tc.muted;
    ctx.font = "11px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("Shortcut step t (0 to L = " + L + ")", pad.l + pw / 2, h - 8);

    ctx.save();
    ctx.translate(15, pad.t + ph / 2);
    ctx.rotate(-Math.PI / 2);
    ctx.fillText("Odd steps m(t)", 0, 0);
    ctx.restore();

    /* Non-overlapping labels inside regions */
    ctx.font = "bold 10.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange;
    ctx.textAlign = "right";
    ctx.fillText("Forbidden: 2^t >= 3^m", pad.l + pw - 8, pad.t + ph - 12);

    ctx.fillStyle = OI.teal;
    ctx.textAlign = "left";
    ctx.fillText("Filter: " + analysis.filterMode + " | Boundary: " + (analysis.boundaryFrac * 100).toFixed(1) + "%", pad.l + 8, pad.t + 16);
    if (analysis.allOnesPresent) {
      ctx.fillStyle = OI.gold;
      ctx.fillText("1^L anchor active", pad.l + 8, pad.t + 31);
    }
  }

  /* ---------------- 3. Residue Circle & Shifted-Box Histogram (DE-0183 / #614) ---------------- */

  function renderResidueCircleCanvas(canvas, analysis) {
    var p = prepCanvas(canvas, 300);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var splitX = Math.floor(w * 0.56);
    var cx = Math.floor(splitX * 0.5);
    var cy = Math.floor(h * 0.54);
    var rad = Math.max(66, Math.min(splitX * 0.36, h * 0.36));
    var N = analysis.N;
    var W = analysis.W;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Odd Residues mod 2^" + analysis.L + " & Mirror (+1 vs -1)", 14, 18);

    /* Shaded target zero-box t = 0: [1, W) */
    var startAng = -Math.PI / 2;
    var winAng = startAng + (W / N) * Math.PI * 2;
    ctx.beginPath();
    ctx.moveTo(cx, cy);
    ctx.arc(cx, cy, rad + 12, startAng, winAng);
    ctx.closePath();
    ctx.fillStyle = tc.isLight ? "rgba(230,159,0,0.18)" : "rgba(230,159,0,0.22)";
    ctx.fill();
    ctx.strokeStyle = OI.gold;
    ctx.lineWidth = 1.4;
    ctx.stroke();

    /* Base circle */
    ctx.beginPath();
    ctx.arc(cx, cy, rad, 0, Math.PI * 2);
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1.5;
    ctx.stroke();

    /* Plot Z_L^(+1) on outer ring, Z_L^(-1) on inner ring */
    var i, z, ang;
    var posArr = analysis.zPosSet;
    var negArr = analysis.zNegSet;
    var pStride = Math.max(1, Math.floor(posArr.length / 260));
    ctx.fillStyle = OI.blue;
    for (i = 0; i < posArr.length; i += pStride) {
      z = posArr[i];
      ang = -Math.PI / 2 + (z / N) * Math.PI * 2;
      ctx.beginPath();
      ctx.arc(cx + Math.cos(ang) * (rad + 2), cy + Math.sin(ang) * (rad + 2), 2.3, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.fillStyle = OI.orange;
    for (i = 0; i < negArr.length; i += pStride) {
      z = negArr[i];
      ang = -Math.PI / 2 + (z / N) * Math.PI * 2;
      ctx.beginPath();
      ctx.arc(cx + Math.cos(ang) * (rad - 8), cy + Math.sin(ang) * (rad - 8), 2.1, 0, Math.PI * 2);
      ctx.fill();
    }

    /* Highlight 1^L anchors */
    if (analysis.allOnesPresent) {
      var aPos = -Math.PI / 2 + ((N - 1) / N) * Math.PI * 2;
      var aNeg = -Math.PI / 2 + (1 / N) * Math.PI * 2;
      ctx.fillStyle = OI.gold;
      ctx.strokeStyle = tc.bg;
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.arc(cx + Math.cos(aPos) * (rad + 2), cy + Math.sin(aPos) * (rad + 2), 5.2, 0, Math.PI * 2);
      ctx.fill(); ctx.stroke();

      ctx.beginPath();
      ctx.arc(cx + Math.cos(aNeg) * (rad - 8), cy + Math.sin(aNeg) * (rad - 8), 5.2, 0, Math.PI * 2);
      ctx.fill(); ctx.stroke();
    }

    /* Centre annotation */
    ctx.fillStyle = tc.text;
    ctx.font = "bold 11px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    ctx.fillText("N = " + N, cx, cy - 5);
    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("W = " + W + " (t = 0)", cx, cy + 10);

    /* Legend bottom-left */
    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.blue;
    ctx.fillText("Outer: +1 (3+4Z)", 12, h - 22);
    ctx.fillStyle = OI.orange;
    ctx.fillText("Inner: -1 (1+4Z)", 12, h - 8);
    ctx.fillStyle = OI.gold;
    ctx.fillText("Gold: 1^L anchor", splitX - 102, h - 8);

    /* Right panel: shifted-box counts across 2^(L-B) boxes (DE-0183) */
    var rx = splitX + 12;
    var rw = w - rx - 16;
    var ry = 46;
    var rh = h - 82;
    var boxes = analysis.boxCounts;
    var maxB = 1;
    for (i = 0; i < boxes.length; i += 1) {
      if (boxes[i] > maxB) maxB = boxes[i];
    }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Shifted Boxes t = 0.." + (boxes.length - 1), rx, 34);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(rx, ry + rh);
    ctx.lineTo(rx + rw, ry + rh);
    ctx.stroke();

    var barW = rw / boxes.length;
    for (i = 0; i < boxes.length; i += 1) {
      var bh = (boxes[i] / maxB) * rh;
      ctx.fillStyle = i === 0 ? OI.gold : (analysis.cOffset === -1 ? OI.orange : OI.blue);
      ctx.fillRect(rx + i * barW + 1, ry + rh - bh, Math.max(1.5, barW - 2), bh);
    }

    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("t=0 count: " + boxes[0] + " | Hit boxes: " + analysis.hitBoxes + "/" + boxes.length, rx, h - 22);
    ctx.fillText("Mean/box: " + analysis.winMean.toFixed(2) + " | #612 floor: " + analysis.slidePoissonFloor.toFixed(3), rx, h - 8);
  }

  /* ---------------- 4. Dual Fourier/Mellin & 50/50 Parseval Canvas ---------------- */

  function renderFourierMellinCanvas(canvas, analysis) {
    var p = prepCanvas(canvas, 330);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 52, r: 20, t: 28, b: 28 };
    var topH = Math.floor(h * 0.56);
    var pw = w - pad.l - pad.r;
    var ph = topH - pad.t - 18;
    var midY = pad.t + ph / 2;

    var freqs = analysis.oddFreqs;
    var maxAbs = 0.01;
    var i;
    for (i = 0; i < freqs.length; i += 1) {
      maxAbs = Math.max(maxAbs, Math.abs(freqs[i].re), Math.abs(freqs[i].im));
    }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Signed Odd Fourier Spectrum: Re(mu_hat) [above] vs Im(mu_hat) [below] | c = " + (analysis.cOffset > 0 ? "+" : "") + analysis.cOffset, pad.l, 18);

    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(pad.l, midY);
    ctx.lineTo(pad.l + pw, midY);
    ctx.stroke();

    var nF = freqs.length;
    var step = Math.max(1, Math.floor(nF / Math.max(120, pw)));
    var barW = Math.max(1, pw / Math.ceil(nF / step));

    for (i = 0; i < nF; i += step) {
      var f = freqs[i];
      var x = pad.l + (i / nF) * pw;
      var hRe = (Math.abs(f.re) / maxAbs) * (ph * 0.45);
      var hIm = (Math.abs(f.im) / maxAbs) * (ph * 0.45);
      ctx.fillStyle = f.isSpike ? OI.orange : (f.isBackbone ? OI.teal : OI.blue);
      ctx.globalAlpha = f.isSpike ? 1 : (f.isBackbone ? 0.9 : 0.62);
      ctx.fillRect(x, midY - hRe, Math.max(1, barW - 0.3), hRe);
      ctx.globalAlpha = f.isSpike ? 0.95 : 0.58;
      ctx.fillStyle = f.isSpike ? OI.orange : OI.purple;
      ctx.fillRect(x, midY + 1, Math.max(1, barW - 0.3), hIm);
    }
    ctx.globalAlpha = 1;

    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText("+" + maxAbs.toFixed(2), pad.l - 6, pad.t + 10);
    ctx.fillText("0", pad.l - 6, midY + 4);
    ctx.fillText("-" + maxAbs.toFixed(2), pad.l - 6, pad.t + ph - 2);

    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.teal;
    ctx.fillText("Teal: low-v 3^v rays (v <= m_min+1)", pad.l, topH - 2);
    ctx.fillStyle = OI.blue;
    ctx.fillText("Blue: high-v off-backbone halo", pad.l + 188, topH - 2);
    ctx.fillStyle = OI.orange;
    ctx.fillText("Orange: DE-0267 spike r = 3^" + analysis.spikeExp + " (" + analysis.spikeFreq + ")", pad.l + 362, topH - 2);

    /* Bottom section: #615 50/50 Parseval bar + #595 Mellin Clearance Ladder */
    var by0 = topH + 18;
    var barH = 22;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("#615 Odd-Frequency Re/Im Parseval Split (Exact 50/50 on 3+4Z, L >= 3)", pad.l, by0);

    var reW = pw * analysis.reOddFrac;
    ctx.fillStyle = OI.blue;
    ctx.fillRect(pad.l, by0 + 8, reW, barH);
    ctx.fillStyle = OI.purple;
    ctx.fillRect(pad.l + reW, by0 + 8, pw - reW, barH);

    ctx.fillStyle = "#ffffff";
    ctx.font = "bold 11px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    ctx.fillText("Re (odd r): " + (analysis.reOddFrac * 100).toFixed(2) + "%", pad.l + reW / 2, by0 + 23);
    ctx.fillText("Im (odd r): " + (analysis.imOddFrac * 100).toFixed(2) + "%", pad.l + reW + (pw - reW) / 2, by0 + 23);

    /* Mellin clearance ladder (#593 -> #595 -> g4=0 CS ceiling -> 100%) */
    var my0 = by0 + 52;
    ctx.textAlign = "left";
    ctx.fillStyle = tc.text;
    ctx.font = "bold 11px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Mellin Bit-Clearance Ladder at delta = 0.06 (#593 -> #595 -> Hard Unsigned CS Cap)", pad.l, my0);

    var ly = my0 + 18;
    var minPct = 90;
    function mx(pct) { return pad.l + ((pct - minPct) / (100 - minPct)) * pw; }
    ctx.fillStyle = tc.isLight ? "#e2e8f0" : "#1e293b";
    ctx.fillRect(pad.l, ly, pw, 22);

    ctx.fillStyle = OI.teal;
    ctx.fillRect(pad.l, ly, mx(93.179) - pad.l, 22);
    ctx.fillStyle = OI.blue;
    ctx.fillRect(mx(93.179), ly, mx(96.374) - mx(93.179), 22);
    ctx.fillStyle = OI.gold;
    ctx.fillRect(mx(96.374), ly, mx(96.693) - mx(96.374), 22);
    ctx.fillStyle = tc.isLight ? "rgba(213,94,0,0.22)" : "rgba(213,94,0,0.34)";
    ctx.fillRect(mx(96.693), ly, mx(100) - mx(96.693), 22);

    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 2;
    ctx.beginPath();
    ctx.moveTo(mx(96.693), ly - 3);
    ctx.lineTo(mx(96.693), ly + 25);
    ctx.stroke();

    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("90%", pad.l, ly + 36);
    ctx.fillText("#593: 93.18%", mx(93.179) - 28, ly + 36);
    ctx.fillText("#595: 96.37%", mx(96.374) - 62, ly + 36);
    ctx.fillStyle = OI.orange;
    ctx.fillText("CS cap 96.69%", mx(96.693) - 18, ly - 5);
    ctx.textAlign = "right";
    ctx.fillStyle = tc.muted;
    ctx.fillText("100%", pad.l + pw, ly + 36);
  }

  /* ---------------- 5. Exact 2D (k_00, k_000) Phase Diagram (#620 / #621) ---------------- */

  function renderPhaseDiagram2DCanvas(canvas, cursorPt, selectedLandmarkId) {
    var p = prepCanvas(canvas, 340);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 56, r: 22, t: 30, b: 46 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;

    var xMax = 0.165;
    var yMax = 0.145;
    function sx(r2) { return pad.l + (r2 / xMax) * pw; }
    function sy(r3) { return pad.t + ph - (r3 / yMax) * ph; }

    var M = root.MATH;

    /* Heatmap pixels for Gamma*(rho_2, rho_3) */
    var step = 3;
    for (var py = 0; py < ph; py += step) {
      var r3 = (1 - py / ph) * yMax;
      for (var px = 0; px < pw; px += step) {
        var r2 = (px / pw) * xMax;
        if (r3 > r2 + 0.0005) {
          ctx.fillStyle = tc.isLight ? "rgba(100,116,139,0.08)" : "rgba(15,23,42,0.55)";
        } else {
          var g = M.gammaStar(r2, r3);
          var intensity = Math.min(1, Math.abs(g) / 0.032);
          if (g > 0) {
            ctx.fillStyle = "rgba(0,158,115," + (0.14 + 0.42 * intensity).toFixed(2) + ")";
          } else {
            ctx.fillStyle = "rgba(213,94,0," + (0.14 + 0.44 * intensity).toFixed(2) + ")";
          }
        }
        ctx.fillRect(pad.l + px, pad.t + py, step, step);
      }
    }

    /* Diagonal feasibility rho_3 = rho_2 */
    ctx.strokeStyle = tc.muted;
    ctx.lineWidth = 1;
    ctx.setLineDash([4, 4]);
    ctx.beginPath();
    ctx.moveTo(sx(0), sy(0));
    ctx.lineTo(sx(Math.min(xMax, yMax)), sy(Math.min(xMax, yMax)));
    ctx.stroke();
    ctx.setLineDash([]);

    /* Exact Gamma*(rho_2, rho_3) = 0 curve:
     * rho_3 = ((2*a0 - 1 + r2)^2) / a0 - (1 - a0 - 2*r2) */
    var a0 = M.ALPHA_BALLOT;
    ctx.strokeStyle = tc.isLight ? "#0f172a" : "#ffffff";
    ctx.lineWidth = 2.6;
    ctx.beginPath();
    var started = false;
    for (var s = 0; s <= 240; s += 1) {
      var r2v = (s / 240) * xMax;
      var r3v = (Math.pow(2 * a0 - 1 + r2v, 2) / a0) - (1 - a0 - 2 * r2v);
      if (r3v >= 0 && r3v <= r2v && r3v <= yMax) {
        if (!started) { ctx.moveTo(sx(r2v), sy(r3v)); started = true; }
        else ctx.lineTo(sx(r2v), sy(r3v));
      }
    }
    ctx.stroke();

    /* Grid ticks */
    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "10.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "center";
    for (var xt = 0; xt <= 0.16; xt += 0.04) {
      ctx.beginPath();
      ctx.moveTo(sx(xt), pad.t);
      ctx.lineTo(sx(xt), pad.t + ph);
      ctx.stroke();
      ctx.fillText(xt.toFixed(2), sx(xt), pad.t + ph + 16);
    }
    ctx.textAlign = "right";
    for (var yt = 0; yt <= 0.14; yt += 0.03) {
      ctx.beginPath();
      ctx.moveTo(pad.l, sy(yt));
      ctx.lineTo(pad.l + pw, sy(yt));
      ctx.stroke();
      ctx.fillText(yt.toFixed(2), pad.l - 8, sy(yt) + 4);
    }

    /* Landmarks with non-overlapping label offsets */
    var offsets = {
      "no00": { dx: 8, dy: -8, align: "left" },
      "no000": { dx: -8, dy: -6, align: "right" },
      "no0000": { dx: -4, dy: -32, align: "right" },
      "k620": { dx: 8, dy: -8, align: "left" },
      "peak": { dx: -10, dy: -8, align: "right" },
      "wedge": { dx: -10, dy: -6, align: "right" },
      "clump": { dx: 8, dy: 4, align: "left" },
      "collatz-bulk": { dx: -8, dy: -10, align: "right" }
    };

    root.DATA.PHASE_LANDMARKS.forEach(function (lm) {
      var lx = sx(lm.rho2);
      var ly = sy(lm.rho3);
      var sel = lm.id === selectedLandmarkId;
      ctx.beginPath();
      ctx.arc(lx, ly, sel ? 6.5 : 4.2, 0, Math.PI * 2);
      ctx.fillStyle = lm.id === "collatz-bulk" ? OI.orange : (lm.id === "wedge" ? OI.sky : OI.gold);
      ctx.fill();
      ctx.strokeStyle = tc.isLight ? "#0f172a" : "#ffffff";
      ctx.lineWidth = sel ? 2 : 1.2;
      ctx.stroke();

      if (lm.id === "no0000") return; /* Keep bottom axis uncluttered; shown as button & readout */
      var off = offsets[lm.id] || { dx: 6, dy: -6, align: "left" };
      ctx.font = sel ? "bold 10.5px ui-sans-serif, system-ui, sans-serif" : "10px ui-sans-serif, system-ui, sans-serif";
      ctx.fillStyle = tc.text;
      ctx.textAlign = off.align;
      ctx.fillText(lm.label, lx + off.dx, ly + off.dy);
    });

    /* Interactive cursor crosshair */
    if (cursorPt) {
      var cx = sx(cursorPt.rho2);
      var cy = sy(cursorPt.rho3);
      ctx.strokeStyle = OI.gold;
      ctx.lineWidth = 1.2;
      ctx.setLineDash([3, 3]);
      ctx.beginPath();
      ctx.moveTo(cx, pad.t);
      ctx.lineTo(cx, pad.t + ph);
      ctx.moveTo(pad.l, cy);
      ctx.lineTo(pad.l + pw, cy);
      ctx.stroke();
      ctx.setLineDash([]);
    }

    /* Region text placed cleanly away from 000-free landmark */
    ctx.font = "bold 10.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillStyle = OI.teal;
    ctx.fillText("SUBCRITICAL (Gamma* > 0): exp. spike decay", pad.l + 10, pad.t + 18);
    ctx.textAlign = "right";
    ctx.fillStyle = OI.orange;
    ctx.fillText("SUPERCRITICAL (Gamma* < 0)", pad.l + pw - 8, pad.t + ph - 22);
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("DE-0267 boundary spikes persist", pad.l + pw - 8, pad.t + ph - 9);

    /* Titles & axis labels */
    ctx.textAlign = "left";
    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Exact 2D (k_00, k_000) Saddle-Point Boundary Gamma* = 0 (#620 / #621)", pad.l, 18);

    ctx.fillStyle = tc.muted;
    ctx.font = "11px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("Adjacent double-zero density rho_2 = k_00 / L", pad.l + pw / 2, h - 10);

    ctx.save();
    ctx.translate(15, pad.t + ph / 2);
    ctx.rotate(-Math.PI / 2);
    ctx.fillText("Triple-zero density rho_3 = k_000 / L", 0, 0);
    ctx.restore();
  }

  /* ---------------- 6. Carry-Ripple Matrix & #617 Soliton Notch ---------------- */

  function renderCarryMatrixCanvas(canvas, orbitData, showSoliton) {
    var p = prepCanvas(canvas, 330);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 56, r: 16, t: 32, b: 30 };
    var rows = orbitData.rows;
    var showRows = Math.min(rows.length, 36);
    var splitW = showSoliton ? Math.floor((w - pad.l - pad.r) * 0.68) : (w - pad.l - pad.r);
    var bitsW = Math.min(18, Math.max(8, orbitData.maxBits));
    var cellW = Math.max(8, Math.floor(splitW / bitsW));
    var cellH = Math.max(6, Math.floor((h - pad.t - pad.b) / showRows));

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Bit-Level Carry Ripple: " + orbitData.a + "x " + (orbitData.c >= 0 ? "+ " : "- ") + Math.abs(orbitData.c) + " @ " + orbitData.seed + " (first " + showRows + " steps)", pad.l, 18);

    /* Column labels (MSB -> LSB) */
    ctx.fillStyle = tc.muted;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    for (var b = 0; b < bitsW; b += 2) {
      var bitPos = bitsW - 1 - b;
      ctx.fillText(String(bitPos), pad.l + b * cellW + cellW / 2, pad.t - 4);
    }

    for (var r = 0; r < showRows; r += 1) {
      var row = rows[r];
      var y = pad.t + r * cellH;
      /* Row tick */
      if (r % 5 === 0) {
        ctx.fillStyle = tc.muted;
        ctx.textAlign = "right";
        ctx.fillText("t=" + row.t, pad.l - 12, y + cellH * 0.8);
      }
      /* Ballot margin strip */
      ctx.fillStyle = row.inBallot ? OI.teal : OI.orange;
      ctx.fillRect(pad.l - 7, y + 1, 4, Math.max(2, cellH - 2));

      for (var c = 0; c < bitsW; c += 1) {
        var bp = BigInt(bitsW - 1 - c);
        var bit = Number((row.x >> bp) & 1n);
        var cbit = Number((row.carryBits >> bp) & 1n);
        if (cbit === 1 && row.w === 1) {
          ctx.fillStyle = OI.orange;
        } else if (bit === 1) {
          ctx.fillStyle = OI.blue;
        } else {
          ctx.fillStyle = tc.isLight ? "#e2e8f0" : "#172235";
        }
        ctx.fillRect(pad.l + c * cellW + 0.5, y + 0.5, Math.max(2, cellW - 1), Math.max(2, cellH - 1));
      }
    }

    /* Highlight h_min = 2 run-pair markers on right edge of bit grid */
    var gxEdge = pad.l + bitsW * cellW + 4;
    orbitData.pairs.forEach(function (pair) {
      if (pair.start >= showRows) return;
      if (pair.h === 2) {
        ctx.fillStyle = OI.gold;
        var py = pad.t + pair.start * cellH;
        var ph = Math.min(showRows - pair.start, pair.h) * cellH;
        ctx.fillRect(gxEdge, py + 1, 5, Math.max(3, ph - 2));
      }
    });

    /* Right side: #617 2/3-stationary rational soliton-notch wave */
    if (showSoliton) {
      var sx0 = pad.l + splitW + 24;
      var sw = Math.max(60, w - sx0 - 16);
      var sol = root.MATH.solitonNotchProfile(showRows);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 11px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "left";
      ctx.fillText("#617 2/3 Soliton", sx0, 18);

      ctx.strokeStyle = tc.grid;
      ctx.beginPath();
      ctx.moveTo(sx0 + sw * (2 / 3), pad.t);
      ctx.lineTo(sx0 + sw * (2 / 3), pad.t + showRows * cellH);
      ctx.stroke();

      for (var sr = 0; sr < showRows; sr += 1) {
        var val = sol.weights[sr];
        var sy = pad.t + sr * cellH;
        ctx.fillStyle = sr === 0 ? OI.gold : (val > 0.5 ? OI.purple : OI.sky);
        ctx.fillRect(sx0, sy + 1, Math.max(3, val * sw), Math.max(2, cellH - 2));
      }
      ctx.fillStyle = tc.muted;
      ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText("sum = (2L+2)/3", sx0, h - 10);
    }

    /* Legend bottom */
    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.blue;
    ctx.fillText("Blue: bit = 1", pad.l, h - 10);
    ctx.fillStyle = OI.orange;
    ctx.fillText("Orange: carry ripple", pad.l + 82, h - 10);
    ctx.fillStyle = OI.gold;
    ctx.fillText("Gold bar: h_min = 2 block", pad.l + 206, h - 10);
  }

  /* ---------------- 7. Kirchhoff Stationary Weight Vector (#623-#628) ---------------- */

  function renderKirchhoffVectorsCanvas(canvas, kRes) {
    var p = prepCanvas(canvas, 270);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 48, r: 18, t: 30, b: 38 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var n = kRes.n;
    var maxH = Math.max(1.2, kRes.maxH * 1.12);

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Stationary Weight h_{" + kRes.p + "," + kRes.r + "}(y) on (Z/" + kRes.q + "Z)* (N = " + n + ")", pad.l, 18);

    /* Horizontal reference y = 1 */
    var yOne = pad.t + ph - (1 / maxH) * ph;
    ctx.strokeStyle = tc.muted;
    ctx.lineWidth = 1;
    ctx.setLineDash([4, 4]);
    ctx.beginPath();
    ctx.moveTo(pad.l, yOne);
    ctx.lineTo(pad.l + pw, yOne);
    ctx.stroke();
    ctx.setLineDash([]);

    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText(maxH.toFixed(1), pad.l - 6, pad.t + 10);
    ctx.fillText("1.0", pad.l - 6, yOne + 3);
    ctx.fillText("0.0", pad.l - 6, pad.t + ph + 3);

    var barW = pw / n;
    for (var i = 0; i < n; i += 1) {
      var st = kRes.states[i];
      var val = kRes.hVec[i];
      var x = pad.l + i * barW;
      var bh = (val / maxH) * ph;
      var isCorner = st === kRes.yStar;
      var isDead = val < 1e-12;
      if (isDead) {
        ctx.fillStyle = OI.purple;
        ctx.fillRect(x + 0.5, pad.t + ph - 5, Math.max(2, barW - 1), 5);
      } else {
        ctx.fillStyle = isCorner ? OI.orange : OI.blue;
        ctx.fillRect(x + 0.5, pad.t + ph - bh, Math.max(1.5, barW - 1), bh);
      }

      if (n <= 18) {
        ctx.fillStyle = isDead ? OI.purple : (isCorner ? OI.orange : tc.muted);
        ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(String(st), x + barW / 2, pad.t + ph + 14);
      }
    }

    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange;
    ctx.fillText("Corner y_* = " + kRes.yStar + " (" + kRes.cornerVal.toFixed(2) + "x)", pad.l, h - 8);
    if (kRes.deadCosets.length > 0) {
      ctx.fillStyle = OI.purple;
      ctx.fillText("Dead cosets: {" + kRes.deadCosets.slice(0, 8).join(",") + (kRes.deadCosets.length > 8 ? ",..." : "") + "}", pad.l + 172, h - 8);
    } else {
      ctx.fillStyle = OI.teal;
      ctx.fillText("Strictly positive on all coprime classes", pad.l + 172, h - 8);
    }
  }

  /* ---------------- 8. Kirchhoff Eigenvalue Phase Curve (#624-#627) ---------------- */

  function renderKirchhoffPhaseCanvas(canvas, kRes, kpInfo) {
    var p = prepCanvas(canvas, 250);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 50, r: 20, t: 28, b: 36 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;

    var sMin = 0.2;
    var sMax = 1.55;
    var lMax = Math.max(1.5, Math.min(4.0, kRes.curve.reduce(function (m, c) { return Math.max(m, c.lam); }, 1.5)));
    function sx(sv) { return pad.l + ((sv - sMin) / (sMax - sMin)) * pw; }
    function sy(lv) { return pad.t + ph - (Math.min(lMax, lv) / lMax) * ph; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    var aLbl = kRes.aCap === Infinity ? "inf" : String(kRes.aCap);
    ctx.fillText("Eigenvalue lambda_" + kRes.p + "^(" + aLbl + ")(s) & #650 Freezing", pad.l, 18);

    /* #650 all-alpha > s_*(p) Krasikov collapse zone shading */
    if (kpInfo && kRes.aCap === Infinity && kpInfo.sStar >= sMin && kpInfo.sStar <= sMax) {
      var xStart = sx(kpInfo.sStar);
      ctx.fillStyle = tc.isLight ? "rgba(213,94,0,0.09)" : "rgba(213,94,0,0.14)";
      ctx.fillRect(xStart, pad.t, pad.l + pw - xStart, ph);
    }

    /* Horizontal line lambda = 1 */
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.3;
    ctx.setLineDash([5, 4]);
    ctx.beginPath();
    ctx.moveTo(pad.l, sy(1));
    ctx.lineTo(pad.l + pw, sy(1));
    ctx.stroke();
    ctx.setLineDash([]);

    /* Vertical line s_sing */
    if (kRes.sSing !== null && kRes.sSing >= sMin && kRes.sSing <= sMax) {
      ctx.strokeStyle = OI.gold;
      ctx.lineWidth = 1.4;
      ctx.setLineDash([3, 3]);
      ctx.beginPath();
      ctx.moveTo(sx(kRes.sSing), pad.t);
      ctx.lineTo(sx(kRes.sSing), pad.t + ph);
      ctx.stroke();
      ctx.setLineDash([]);
    }

    /* Vertical line alpha_KP (#650 Kahane-Peyriere freezing threshold) */
    if (kpInfo && kRes.aCap === Infinity && kpInfo.alphaKP >= sMin && kpInfo.alphaKP <= sMax) {
      var xKp = sx(kpInfo.alphaKP);
      ctx.strokeStyle = OI.purple;
      ctx.lineWidth = 1.6;
      ctx.setLineDash([6, 3]);
      ctx.beginPath();
      ctx.moveTo(xKp, pad.t);
      ctx.lineTo(xKp, pad.t + ph);
      ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = OI.purple;
      ctx.font = "bold 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = xKp > pad.l + pw - 74 ? "right" : "left";
      ctx.fillText("a_KP=" + kpInfo.alphaKP.toFixed(2), xKp + (xKp > pad.l + pw - 74 ? -4 : 4), pad.t + 12);
    }

    /* Curve */
    ctx.strokeStyle = OI.blue;
    ctx.lineWidth = 2.4;
    ctx.beginPath();
    kRes.curve.forEach(function (pt, idx) {
      if (idx === 0) ctx.moveTo(sx(pt.s), sy(pt.lam));
      else ctx.lineTo(sx(pt.s), sy(pt.lam));
    });
    ctx.stroke();

    /* Current s marker */
    if (kRes.s >= sMin && kRes.s <= sMax) {
      ctx.beginPath();
      ctx.arc(sx(kRes.s), sy(kRes.lambda), 5.5, 0, Math.PI * 2);
      ctx.fillStyle = OI.teal;
      ctx.fill();
      ctx.strokeStyle = tc.bg;
      ctx.lineWidth = 1.5;
      ctx.stroke();
    }

    /* Subcritical root s_* marker */
    if (kRes.sStar !== null && kRes.sStar >= sMin && kRes.sStar <= sMax) {
      ctx.beginPath();
      ctx.arc(sx(kRes.sStar), sy(1), 5, 0, Math.PI * 2);
      ctx.fillStyle = OI.orange;
      ctx.fill();
    }

    /* Axis ticks */
    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    [0.2, 0.5, 0.8, 1.0, 1.2, 1.5].forEach(function (t) {
      ctx.fillText(t.toFixed(1), sx(t), pad.t + ph + 15);
    });
    ctx.textAlign = "right";
    ctx.fillText(lMax.toFixed(1), pad.l - 6, pad.t + 10);
    ctx.fillText("1.0", pad.l - 6, sy(1) + 4);
    ctx.fillText("0.0", pad.l - 6, pad.t + ph + 4);

    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.gold;
    ctx.fillText("s_sing=" + (kRes.sSing !== null ? kRes.sSing.toFixed(3) : "none"), pad.l, h - 8);
    if (kpInfo && kRes.aCap === Infinity) {
      ctx.textAlign = "center";
      ctx.fillStyle = OI.purple;
      ctx.fillText("a_KP=" + kpInfo.alphaKP.toFixed(3) + (kpInfo.alphaKP > 1 ? " (>1)" : " (<1)"), pad.l + pw * 0.52, h - 8);
    }
    ctx.textAlign = "right";
    ctx.fillStyle = OI.orange;
    ctx.fillText(kRes.sStar !== null ? "s_*=" + kRes.sStar.toFixed(4) : "s_*=1.0 (p=3)", pad.l + pw, h - 8);
  }

  /* ---------------- 9. r-Step Rank-1 Nilpotency Collapse ---------------- */

  function renderNilpotencyCanvas(canvas, kRes) {
    var p = prepCanvas(canvas, 250);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 52, r: 20, t: 28, b: 36 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var res = kRes.nilpotencyResiduals;
    var minLog = -15;
    var maxLog = 1;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("log_10 ||K^k - lambda^k h 1^T / N||_max (Collapse at k = r = " + kRes.r + ")", pad.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0, -4, -8, -12, -15].forEach(function (lv) {
      var yy = pad.t + ((maxLog - lv) / (maxLog - minLog)) * ph;
      ctx.beginPath();
      ctx.moveTo(pad.l, yy);
      ctx.lineTo(pad.l + pw, yy);
      ctx.stroke();
      ctx.fillText("1e" + lv, pad.l - 6, yy + 3);
    });

    var barW = pw / res.length;
    res.forEach(function (pt, idx) {
      var lg = Math.max(minLog, Math.min(maxLog, Math.log10(Math.max(1e-16, pt.residual))));
      var bh = ((lg - minLog) / (maxLog - minLog)) * ph;
      var x = pad.l + idx * barW + barW * 0.16;
      var bw = barW * 0.68;
      var isHit = pt.k >= kRes.r;
      ctx.fillStyle = isHit ? OI.teal : OI.blue;
      ctx.fillRect(x, pad.t + ph - bh, bw, Math.max(3, bh));

      ctx.fillStyle = tc.text;
      ctx.textAlign = "center";
      ctx.font = "bold 10.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText("k=" + pt.k, x + bw / 2, pad.t + ph + 15);
      ctx.fillStyle = tc.muted;
      ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText(pt.residual < 1e-13 ? "~0" : pt.residual.toExponential(1), x + bw / 2, Math.max(pad.t + 10, pad.t + ph - bh - 4));
    });
  }

  /* ---------------- 10. Barrier Atlas Taxonomy Horizontal Bars ---------------- */

  function renderAtlasTaxonomyCanvas(canvas, families) {
    var p = prepCanvas(canvas, 340);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 224, r: 54, t: 28, b: 22 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var maxC = Math.max.apply(null, families.map(function (f) { return f.count; }));
    var rowH = ph / families.length;

    var totDE = families.reduce(function (acc, f) { return acc + f.count; }, 0);
    var padDe = String(totDE).padStart(4, "0");
    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("All " + totDE + " Catalogued Barriers (DE-0001 to DE-" + padDe + ") by Mathematical Family", 14, 18);

    families.forEach(function (f, i) {
      var y = pad.t + i * rowH;
      var bh = Math.max(10, rowH - 6);
      var bw = (f.count / maxC) * pw;

      ctx.fillStyle = tc.text;
      ctx.font = "10.8px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "right";
      ctx.fillText(f.name, pad.l - 10, y + bh * 0.78);

      ctx.fillStyle = f.color;
      drawRoundedRect(ctx, pad.l, y + 2, Math.max(4, bw), bh, 3);
      ctx.fill();

      ctx.fillStyle = tc.muted;
      ctx.font = "bold 10.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "left";
      ctx.fillText(String(f.count), pad.l + bw + 6, y + bh * 0.78);
    });
  }

  /* ---------------- 10b. Historical Campaign Epochs (15 Traps + 657 DEs) ---------------- */

  function renderCampaignEpochsCanvas(canvas, epochs, frontier) {
    if (!canvas || !epochs || !epochs.length) return;
    var p = prepCanvas(canvas, 255);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var narrow = w < 760;
    var pad = { l: narrow ? 168 : 206, r: narrow ? 54 : 18, t: 32, b: 28 };
    var barAreaW = narrow ? Math.max(120, w - pad.l - pad.r) : Math.max(180, Math.floor((w - pad.l - pad.r) * 0.46));
    var themeX = pad.l + barAreaW + 76;
    var pw = barAreaW;
    var ph = h - pad.t - pad.b;
    var maxTot = Math.max.apply(null, epochs.map(function (ep) { return ep.total; }));
    var rowH = ph / epochs.length;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    var hdr = narrow
      ? "7 Campaign Epochs: 15 Traps + 657 DEs = 672 Headings"
      : "7 Historical Campaign Epochs: 15 Traps + 657 DEs = 672 Logged Headings (" +
        ((frontier && frontier.sbRefsDistinct) || 67) + " SB | " +
        ((frontier && frontier.ptRefsDistinct) || 25) + " PT | " +
        ((frontier && frontier.w3FamiliesRetired) || 78) + "/" +
        ((frontier && frontier.w3FamiliesTotal) || 166) + " W3 Retired)";
    ctx.fillText(hdr, 14, 19);

    epochs.forEach(function (ep, i) {
      var y = pad.t + i * rowH;
      var bh = Math.max(14, rowH - 7);
      var totalW = Math.max(6, (ep.total / maxTot) * pw);

      ctx.fillStyle = tc.text;
      ctx.font = narrow ? "9.5px ui-monospace, SFMono-Regular, Menlo, monospace" : "10.3px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText(ep.range, pad.l - 10, y + bh * 0.68);

      if (ep.traps > 0) {
        var trapW = Math.max(4, (ep.traps / maxTot) * pw);
        var desW = Math.max(4, totalW - trapW);
        ctx.fillStyle = OI.gold;
        drawRoundedRect(ctx, pad.l, y + 1, trapW, bh, 3);
        ctx.fill();
        ctx.fillStyle = ep.color;
        drawRoundedRect(ctx, pad.l + trapW + 1, y + 1, Math.max(3, desW - 1), bh, 3);
        ctx.fill();
      } else {
        ctx.fillStyle = ep.color;
        drawRoundedRect(ctx, pad.l, y + 1, totalW, bh, 3);
        ctx.fill();
      }

      var countTxt = ep.traps > 0 ? (ep.traps + "+" + ep.des + "=" + ep.total) : String(ep.total);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 10.1px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "left";
      ctx.fillText(countTxt, pad.l + totalW + 6, y + bh * 0.68);

      if (!narrow) {
        var availW = w - themeX - 12;
        if (availW > 120) {
          ctx.save();
          ctx.beginPath();
          ctx.rect(themeX, y, availW, rowH);
          ctx.clip();
          ctx.fillStyle = tc.muted;
          ctx.font = "9.6px ui-sans-serif, system-ui, sans-serif";
          ctx.fillText(ep.theme, themeX, y + bh * 0.68);
          ctx.restore();
        }
      }
    });

    /* Subtle bottom legend for stacked epoch 0 */
    ctx.fillStyle = OI.gold;
    ctx.fillRect(pad.l, h - 16, 10, 8);
    ctx.fillStyle = tc.muted;
    ctx.font = "9.6px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Traps #1..#15 (DE-0001..0015)", pad.l + 14, h - 8.5);
    ctx.fillStyle = OI.blue;
    ctx.fillRect(pad.l + 185, h - 16, 10, 8);
    ctx.fillStyle = tc.muted;
    ctx.fillText("Appended DE-0016..0677 headings (by epoch)", pad.l + 199, h - 8.5);
  }

  /* ---------------- 11. MO-Q1 Composite-Ray Phasor Walk & Reciprocity ---------------- */

  function renderCompositeRayPhasorCanvas(canvas, rayData) {
    var p = prepCanvas(canvas, 265);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var splitX = Math.floor(w * 0.44);
    var pts = rayData.points || [];
    var i;

    /* Left panel: complex plane (Re, Im) phasors showing +1 vs -1 reflection */
    var cx = Math.floor(splitX * 0.52);
    var cy = Math.floor(h * 0.54);
    var maxM = 0.02;
    for (i = 0; i < pts.length; i += 1) {
      maxM = Math.max(maxM, Math.hypot(pts[i].rePos, pts[i].imPos), Math.hypot(pts[i].reNeg, pts[i].imNeg));
    }
    var rad = Math.max(54, Math.min(splitX * 0.36, h * 0.34));

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Complex Phasors on r_v = " + rayData.oddA + " * 3^v (mod " + rayData.N + ")", 14, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(cx - rad - 10, cy); ctx.lineTo(cx + rad + 10, cy);
    ctx.moveTo(cx, cy - rad - 10); ctx.lineTo(cx, cy + rad + 10);
    ctx.stroke();

    ctx.beginPath();
    ctx.arc(cx, cy, rad, 0, Math.PI * 2);
    ctx.strokeStyle = tc.border;
    ctx.stroke();

    for (i = 0; i < pts.length; i += 1) {
      var pt = pts[i];
      var px = cx + (pt.rePos / maxM) * rad;
      var py = cy - (pt.imPos / maxM) * rad;
      var nx = cx + (pt.reNeg / maxM) * rad;
      var ny = cy - (pt.imNeg / maxM) * rad;

      ctx.strokeStyle = "rgba(0,114,178,0.45)";
      ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(px, py); ctx.stroke();

      ctx.strokeStyle = "rgba(213,94,0,0.45)";
      ctx.beginPath(); ctx.moveTo(cx, cy); ctx.lineTo(nx, ny); ctx.stroke();

      ctx.fillStyle = OI.blue;
      ctx.beginPath(); ctx.arc(px, py, i === 0 ? 4.2 : 2.6, 0, Math.PI * 2); ctx.fill();

      ctx.fillStyle = OI.orange;
      ctx.beginPath(); ctx.arc(nx, ny, i === 0 ? 4.2 : 2.6, 0, Math.PI * 2); ctx.fill();
    }

    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillStyle = OI.blue; ctx.fillText("Blue: c = +1", 14, h - 10);
    ctx.fillStyle = OI.orange; ctx.fillText("Orange: c = -1 (exact reflection)", 92, h - 10);

    /* Right panel: cumulative signed Im sum vs v */
    var rx = splitX + 46;
    var rw = w - rx - 18;
    var ry = 36;
    var rh = h - 72;
    var maxC = 0.05;
    for (i = 0; i < pts.length; i += 1) {
      maxC = Math.max(maxC, Math.abs(pts[i].cumImPos), Math.abs(pts[i].cumImNeg));
    }
    var midY = ry + rh / 2;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Cumulative Signed Im(mu_hat) Along Ray (v = 0.." + Math.max(0, pts.length - 1) + ")", rx, 18);

    ctx.strokeStyle = tc.border;
    ctx.beginPath(); ctx.moveTo(rx, midY); ctx.lineTo(rx + rw, midY); ctx.stroke();

    ctx.fillStyle = tc.muted;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText("+" + maxC.toFixed(2), rx - 6, ry + 8);
    ctx.fillText("0", rx - 6, midY + 3);
    ctx.fillText("-" + maxC.toFixed(2), rx - 6, ry + rh);

    function plotLine(key, col) {
      ctx.strokeStyle = col;
      ctx.lineWidth = 2.1;
      ctx.beginPath();
      for (var k = 0; k < pts.length; k += 1) {
        var xk = rx + (pts.length > 1 ? (k / (pts.length - 1)) * rw : 0);
        var yk = midY - (pts[k][key] / maxC) * (rh * 0.45);
        if (k === 0) ctx.moveTo(xk, yk);
        else ctx.lineTo(xk, yk);
      }
      ctx.stroke();
    }
    plotLine("cumImPos", OI.blue);
    plotLine("cumImNeg", OI.orange);

    ctx.textAlign = "left";
    ctx.fillStyle = tc.muted;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText(
      "Adams err: " + rayData.adamsErr.toExponential(1) +
      " | Recip err: " + rayData.reciprocityErr.toExponential(1) +
      " | min z+/z-: " + rayData.minZPos + "/" + rayData.minZNeg,
      rx, h - 10
    );
  }

  /* ---------------- 12. #597 Pillar 3 Bi-Radix MITM Interior State-Lock Canvas ---------------- */

  function renderMitmLockCanvas(canvas, mitmData) {
    var p = prepCanvas(canvas, 255);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 52, r: 22, t: 30, b: 36 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var locks = mitmData.locks || [];
    var L = Math.max(2, mitmData.L || 2);

    var maxLog = 10;
    var i;
    for (i = 0; i < locks.length; i += 1) {
      maxLog = Math.max(maxLog, locks[i].logX, locks[i].logPast, locks[i].logFut);
    }
    maxLog = Math.ceil(maxLog * 1.06);

    function sx(t) { return pad.l + (t / L) * pw; }
    function sy(v) { return pad.t + ph - (v / maxLog) * ph; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#597 Pillar 3 Bi-Radix MITM Lock Plateau: log_2(x_t) vs min(log_2 3^{m_t}, L - t)", pad.l, 18);

    /* Shaded both-locked vertical bands */
    ctx.fillStyle = tc.isLight ? "rgba(0,158,115,0.13)" : "rgba(0,158,115,0.18)";
    var colW = Math.max(3, pw / L);
    for (i = 0; i < locks.length; i += 1) {
      if (locks[i].bothLocked) {
        ctx.fillRect(sx(locks[i].t) - colW / 2, pad.t, colW, ph);
      }
    }

    /* Grid */
    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "10px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    var yStep = Math.max(5, Math.ceil(maxLog / 4 / 5) * 5);
    for (var yv = 0; yv <= maxLog; yv += yStep) {
      ctx.beginPath(); ctx.moveTo(pad.l, sy(yv)); ctx.lineTo(pad.l + pw, sy(yv)); ctx.stroke();
      ctx.fillText(String(yv), pad.l - 6, sy(yv) + 3);
    }
    ctx.textAlign = "center";
    var xStep = Math.max(4, Math.ceil(L / 8));
    for (var xv = 0; xv <= L; xv += xStep) {
      ctx.fillText(String(xv), sx(xv), pad.t + ph + 15);
    }

    function drawSeries(key, col, dash) {
      ctx.strokeStyle = col;
      ctx.lineWidth = 2.1;
      ctx.setLineDash(dash || []);
      ctx.beginPath();
      for (var k = 0; k < locks.length; k += 1) {
        var xk = sx(locks[k].t);
        var yk = sy(locks[k][key]);
        if (k === 0) ctx.moveTo(xk, yk);
        else ctx.lineTo(xk, yk);
      }
      ctx.stroke();
      ctx.setLineDash([]);
    }
    drawSeries("logPast", OI.teal, [5, 3]);
    drawSeries("logFut", OI.blue, [5, 3]);
    drawSeries("logX", OI.gold, []);

    ctx.textAlign = "left";
    ctx.font = "10px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.gold; ctx.fillText("Gold: log_2(x_t)", pad.l, h - 8);
    ctx.fillStyle = OI.teal; ctx.fillText("Teal: past 3^{m_t}", pad.l + 108, h - 8);
    ctx.fillStyle = OI.blue; ctx.fillText("Blue: future 2^{L-t}", pad.l + 214, h - 8);
    ctx.fillStyle = OI.teal; ctx.fillText("Shaded: BOTH locked (r_3 = x_t = r_2)", pad.l + 328, h - 8);
  }

  /* ---------------- 13. #649 / #650 Prime Dichotomy & Haar Mutual Singularity ---------------- */

  function renderWall3SingularityCanvas(canvas, frontierData, kpInfo, selectedP) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var rows = frontierData.primeDichotomy;
    var traj = frontierData.singularityTrajectories;

    var splitX = Math.floor(w * 0.52);
    /* Left panel: Prime dichotomy bars (lambda_p(3/4)^(4/3) vs 39/40, alpha_KP vs 1.0) */
    var lp = { l: 40, r: 16, t: 32, b: 42 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var yMax = 1.5;
    function syL(val) { return lp.t + lh - (Math.min(yMax, val) / yMax) * lh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#649/#650 Prime Dichotomy (p=3 Unique)", lp.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.5, 1.0, 1.5].forEach(function (tv) {
      ctx.beginPath();
      ctx.moveTo(lp.l, syL(tv));
      ctx.lineTo(lp.l + lw, syL(tv));
      ctx.stroke();
      ctx.fillText(tv.toFixed(1), lp.l - 5, syL(tv) + 3);
    });

    /* Threshold lines: alpha = 1.0 (orange) and 39/40 = 0.975 (teal) */
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.2;
    ctx.setLineDash([4, 3]);
    ctx.beginPath(); ctx.moveTo(lp.l, syL(1.0)); ctx.lineTo(lp.l + lw, syL(1.0)); ctx.stroke();
    ctx.setLineDash([]);

    var grpW = lw / rows.length;
    rows.forEach(function (row, idx) {
      var x0 = lp.l + idx * grpW + grpW * 0.14;
      var bw = Math.max(6, grpW * 0.34);
      var isSel = row.p === selectedP;
      var hLq = (row.lam34Pow43 / yMax) * lh;
      var hKp = (row.alphaKP / yMax) * lh;

      ctx.fillStyle = row.lt3940 ? OI.blue : OI.orange;
      ctx.fillRect(x0, lp.t + lh - hLq, bw, hLq);
      ctx.fillStyle = row.alphaKP > 1 ? OI.purple : OI.teal;
      ctx.fillRect(x0 + bw + 2, lp.t + lh - hKp, bw, hKp);

      if (isSel) {
        ctx.strokeStyle = tc.text;
        ctx.lineWidth = 1.4;
        ctx.strokeRect(x0 - 2, lp.t + 2, bw * 2 + 6, lh - 2);
      }
      ctx.fillStyle = isSel ? tc.text : tc.muted;
      ctx.font = (isSel ? "bold " : "") + "10px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText("p=" + row.p, x0 + bw + 1, lp.t + lh + 14);
    });

    ctx.textAlign = "left";
    ctx.font = "9.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange; ctx.fillText("L^q > 1", lp.l, h - 8);
    ctx.fillStyle = OI.blue; ctx.fillText("L^q < 39/40", lp.l + 48, h - 8);
    ctx.fillStyle = OI.purple; ctx.fillText("a_KP > 1", lp.l + 120, h - 8);
    ctx.fillStyle = OI.teal; ctx.fillText("a_KP < 1", lp.l + 174, h - 8);

    /* Right panel: TV(nu_k, Haar) mutual-singularity trajectories (#649 / #650) */
    var rx = splitX + 38;
    var rw = w - rx - 16;
    var ry = 32;
    var rh = h - ry - 42;
    function sxR(k) { return rx + ((k - 1) / 4) * rw; }
    function syR(tv) { return ry + rh - tv * rh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Haar Singularity TV(nu_k, Haar) -> 1", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(rx, syR(tv)); ctx.lineTo(rx + rw, syR(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(2), rx - 5, syR(tv) + 3);
    });
    ctx.textAlign = "center";
    [1, 2, 3, 4, 5].forEach(function (kv) {
      ctx.fillText("k=" + kv, sxR(kv), ry + rh + 14);
    });

    function drawTvLine(vals, color, labelTxt, offY) {
      ctx.strokeStyle = color;
      ctx.lineWidth = 2.3;
      ctx.beginPath();
      vals.forEach(function (v, idx) {
        var xx = sxR(idx + 1), yy = syR(v);
        if (idx === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      vals.forEach(function (v, idx) {
        ctx.beginPath();
        ctx.arc(sxR(idx + 1), syR(v), 3.6, 0, Math.PI * 2);
        ctx.fillStyle = color;
        ctx.fill();
      });
      ctx.textAlign = "left";
      ctx.font = "bold 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText(labelTxt, rx + 6, ry + offY);
    }

    drawTvLine(traj.p5.tv, OI.blue, "p=5, B=5 (TV->0.95, L^2=68.0)", 13);
    drawTvLine(traj.p3.tv, OI.orange, "p=3, B=8 (TV->0.43, L^2=1.76)", 27);

    ctx.textAlign = "left";
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.fillText("D1 4-step L^2 ratio: 0.83 -> 2.38 (DE-0367)", rx, h - 8);
  }

  /* ---------------- 14. #651 Conductor-Shift Heatmap & Convolution Smoothing ---------------- */

  function renderConductorShiftCanvas(canvas, condData, regimes651) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;

    var splitX = Math.floor(w * 0.49);
    /* Left panel: Live |C_k(t, s)| heatmap ordered by conductor */
    var lp = { l: 34, r: 16, t: 32, b: 40 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var nR = condData.dK;
    var nC = condData.dK1;
    var cw = lw / nC;
    var ch = lh / nR;
    var maxM = Math.max(0.05, condData.maxMag);

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("|C_" + condData.k + "(t, s)| p=" + condData.p + " (" + nR + "x" + nC + ")", lp.l, 18);

    for (var ri = 0; ri < nR; ri += 1) {
      for (var ci = 0; ci < nC; ci += 1) {
        var mv = condData.magOrdered[ri][ci];
        var frac = mv / maxM;
        if (mv < 1e-10) {
          ctx.fillStyle = tc.isLight ? "#f1f5f9" : "#0b1220";
        } else {
          ctx.fillStyle = tc.isLight
            ? "rgba(0,114,178," + (0.18 + 0.82 * frac).toFixed(2) + ")"
            : "rgba(86,180,233," + (0.22 + 0.78 * frac).toFixed(2) + ")";
        }
        ctx.fillRect(lp.l + ci * cw, lp.t + ri * ch, Math.max(1, cw - 0.5), Math.max(1, ch - 0.5));
      }
    }

    /* Draw conductor shell dividers */
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.1;
    for (var rDiv = 1; rDiv < nR; rDiv += 1) {
      if (condData.rowOrder[rDiv].cond !== condData.rowOrder[rDiv - 1].cond) {
        var yD = lp.t + rDiv * ch;
        ctx.beginPath(); ctx.moveTo(lp.l, yD); ctx.lineTo(lp.l + lw, yD); ctx.stroke();
      }
    }
    for (var cDiv = 1; cDiv < nC; cDiv += 1) {
      if (condData.colOrder[cDiv].cond !== condData.colOrder[cDiv - 1].cond) {
        var xD = lp.l + cDiv * cw;
        ctx.beginPath(); ctx.moveTo(xD, lp.t); ctx.lineTo(xD, lp.t + lh); ctx.stroke();
      }
    }

    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(lp.l, lp.t, lw, lh);

    ctx.textAlign = "left";
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.fillText(
      "orth:" + condData.orthErr.toExponential(1) +
      " shift:" + condData.maxShiftErr.toExponential(1) +
      " W^k:" + condData.nilpErr.toExponential(1),
      lp.l, h - 8
    );
    ctx.fillText("Exact zero block = shift vanishing", lp.l, h - 21);

    /* Right panel: #651 multiplicative convolution smoothing ratios */
    var rx = splitX + 36;
    var rw = w - rx - 16;
    var ry = 32;
    var rh = h - ry - 52;
    var grpW2 = rw / regimes651.length;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#651 Convolution Ratios (sigma vs gamma)", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (yv) {
      var yy = ry + rh - yv * rh;
      ctx.beginPath(); ctx.moveTo(rx, yy); ctx.lineTo(rx + rw, yy); ctx.stroke();
      ctx.fillText(yv.toFixed(2), rx - 5, yy + 3);
    });

    regimes651.forEach(function (reg, idx) {
      var gx = rx + idx * grpW2 + grpW2 * 0.1;
      var bw = Math.max(5, grpW2 * 0.24);
      var rMax = reg.maxSig / reg.maxGam;
      var rC2 = reg.c2Sig / reg.c2Gam;
      var rH = reg.hGam / reg.hSig;
      var vals = [
        { v: rMax, col: OI.blue },
        { v: rC2, col: OI.teal },
        { v: rH, col: OI.gold }
      ];
      vals.forEach(function (it, j) {
        var bh = Math.min(1, it.v) * rh;
        ctx.fillStyle = it.col;
        ctx.fillRect(gx + j * (bw + 1.5), ry + rh - bh, bw, bh);
      });
      var shortLbl = reg.label.replace("p=", "p").replace(", a=", " a=").replace(", s*(5)", " s*").replace(".0", "");
      ctx.fillStyle = tc.muted;
      ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(shortLbl, gx + bw * 1.5 + 1.5, ry + rh + 13);
    });

    ctx.textAlign = "left";
    ctx.font = "9px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.blue; ctx.fillText("max s/g", rx, h - 21);
    ctx.fillStyle = OI.teal; ctx.fillText("c2 s/g", rx + 52, h - 21);
    ctx.fillStyle = OI.gold; ctx.fillText("H g/s", rx + 98, h - 21);
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("DE-0370: E_prim ~3x/lv | DE-0371: dH flips +/-", rx, h - 8);
  }

  /* ---------------- 15. #653 Bellman Ladder (B=10) & Retired Shortcuts ---------------- */

  function renderBellmanLadderCanvas(canvas, frontierData, selectedP) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var traj = frontierData.singularityTrajectories;
    var lad = frontierData.bellmanLadder653;

    var splitX = Math.floor(w * 0.51);
    /* Left panel: Bellman Ladder mu_B (B1) & Literature Benchmarks */
    var lp = { l: 42, r: 16, t: 32, b: 48 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var bMin = 2;
    var bMax = 12;
    var yMax = 1.06;
    function sxL(bv) { return lp.l + ((bv - bMin) / (bMax - bMin)) * lw; }
    function syL(yv) { return lp.t + lh - (Math.min(yMax, Math.max(0, yv)) / yMax) * lh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Bellman Ladder mu_B (N1) & Benchmarks", lp.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(lp.l, syL(tv)); ctx.lineTo(lp.l + lw, syL(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(2), lp.l - 5, syL(tv) + 3);
    });
    ctx.textAlign = "center";
    [2, 4, 6, 8, 10, 12].forEach(function (bv) {
      ctx.fillText("B=" + bv, sxL(bv), lp.t + lh + 13);
    });

    /* Benchmark dashed reference lines: Q1 target 1.00, sharpe 0.8676, KL 2003 0.84 */
    function drawRefLine(val, col, lbl, alignRight) {
      ctx.strokeStyle = col;
      ctx.lineWidth = 1.1;
      ctx.setLineDash([4, 3]);
      ctx.beginPath(); ctx.moveTo(lp.l, syL(val)); ctx.lineTo(lp.l + lw, syL(val)); ctx.stroke();
      ctx.setLineDash([]);
      ctx.fillStyle = col;
      ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = alignRight ? "right" : "left";
      ctx.fillText(lbl, alignRight ? lp.l + lw - 2 : lp.l + 4, syL(val) - 3);
    }
    drawRefLine(1.0, OI.teal, "Q1: 1.00", true);
    drawRefLine(lad.benchmarks.sharpe, OI.purple, "sharpe 0.868", false);
    drawRefLine(lad.benchmarks.kl2003, OI.gold, "KL03 0.84", false);

    function drawLadderCurve(levels, vals, col, active) {
      ctx.strokeStyle = col;
      ctx.lineWidth = active ? 2.6 : 1.9;
      ctx.beginPath();
      levels.forEach(function (bv, idx) {
        var xx = sxL(bv), yy = syL(vals[idx]);
        if (idx === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      levels.forEach(function (bv, idx) {
        ctx.beginPath();
        ctx.arc(sxL(bv), syL(vals[idx]), idx === levels.length - 1 ? 4.2 : 2.8, 0, Math.PI * 2);
        ctx.fillStyle = col;
        ctx.fill();
      });
    }
    drawLadderCurve(traj.p3.levelsB, traj.p3.rhoNL, OI.orange, selectedP !== 5);
    drawLadderCurve(traj.p5.levelsB, traj.p5.rhoNL, OI.blue, selectedP === 5);

    ctx.textAlign = "left";
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = OI.orange;
    ctx.fillText("p=3 B12=0.9171", lp.l, h - 20);
    ctx.fillStyle = OI.blue;
    ctx.fillText("p=5 B7=0.4683", lp.l + 96, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.fillText("B(1-mu_12)=0.995 | 1/B R^2=0.997", lp.l, h - 7);

    /* Right panel: DE-0377..0381 Retired Shortcuts (p=3, B=4..12) */
    var rx = splitX + 38;
    var rw = w - rx - 16;
    var ry = 32;
    var rh = h - ry - 48;
    var p3L = lad.p3;
    var kMin = 4;
    var kMax = 12;
    function sxR(bv) { return rx + ((bv - kMin) / (kMax - kMin)) * rw; }
    function syR(yv) { return ry + rh - Math.min(1, Math.max(0, yv)) * rh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("DE-0377..0381 Retired Shortcuts (p=3)", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(rx, syR(tv)); ctx.lineTo(rx + rw, syR(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(2), rx - 5, syR(tv) + 3);
    });
    ctx.textAlign = "center";
    [4, 6, 8, 10, 12].forEach(function (bv) {
      ctx.fillText("B=" + bv, sxR(bv), ry + rh + 13);
    });

    /* kappa_B normalised bars (DE-0377) */
    var maxKap = p3L.kappaB[0];
    var barW = Math.max(8, (rw / p3L.levelsB.length) * 0.42);
    p3L.levelsB.forEach(function (bv, idx) {
      var frac = p3L.kappaB[idx] / maxKap;
      var bh = frac * rh * 0.85;
      ctx.fillStyle = tc.isLight ? "rgba(204,121,167,0.45)" : "rgba(204,121,167,0.52)";
      ctx.fillRect(sxR(bv) - barW / 2, ry + rh - bh, barW, Math.max(2, bh));
    });

    /* Baseline 1/3 for top-3 policy accuracy */
    ctx.strokeStyle = tc.muted;
    ctx.lineWidth = 1;
    ctx.setLineDash([3, 3]);
    ctx.beginPath(); ctx.moveTo(rx, syR(1 / 3)); ctx.lineTo(rx + rw, syR(1 / 3)); ctx.stroke();
    /* DE-0379 1-step telescoping saturation at 0.540 */
    ctx.strokeStyle = OI.gold;
    ctx.lineWidth = 1.4;
    ctx.setLineDash([5, 3]);
    ctx.beginPath(); ctx.moveTo(rx, syR(p3L.oneStepSatM13)); ctx.lineTo(rx + rw, syR(p3L.oneStepSatM13)); ctx.stroke();
    ctx.setLineDash([]);
    ctx.fillStyle = OI.gold;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText("DE-0379 1-step=0.540", rx + rw - 2, syR(p3L.oneStepSatM13) - 3);

    /* top-3 majority accuracy curve (DE-0378) */
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 2.3;
    ctx.beginPath();
    p3L.levelsB.forEach(function (bv, idx) {
      var xx = sxR(bv), yy = syR(p3L.top3Acc[idx]);
      if (idx === 0) ctx.moveTo(xx, yy);
      else ctx.lineTo(xx, yy);
    });
    ctx.stroke();
    p3L.levelsB.forEach(function (bv, idx) {
      ctx.beginPath();
      ctx.arc(sxR(bv), syR(p3L.top3Acc[idx]), 3.0, 0, Math.PI * 2);
      ctx.fillStyle = OI.teal;
      ctx.fill();
    });

    ctx.textAlign = "left";
    ctx.font = "9px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.teal; ctx.fillText("top-3 acc -> 1/3", rx, h - 20);
    ctx.fillStyle = OI.purple; ctx.fillText("kappa_B bars (~0.631^B)", rx + 92, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("k_4=0.0303 -> k_12=0.00073 (DE-0377..0381)", rx, h - 7);
  }

  /* ---------------- 16. #653 Power Scaling (B3) & Track 1 Haar Left Tail (L2) ---------------- */

  function renderPowerScalingAndTailCanvas(canvas, frontierData, selectedP) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var ps = frontierData.bellmanLadder653.powerScalingB3;
    var lf = frontierData.linearFloorTrack1;

    var splitX = Math.floor(w * 0.51);
    /* Left panel: #653 Power Scaling R(a) & R(a)^(1/a) (B3) */
    var lp = { l: 42, r: 16, t: 32, b: 48 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var aMin = 0.6;
    var aMax = 1.0;
    var yMax = 1.48;
    function sxL(av) { return lp.l + ((av - aMin) / (aMax - aMin)) * lw; }
    function syL(yv) { return lp.t + lh - (Math.min(yMax, Math.max(0, yv)) / yMax) * lh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#653 Power Scaling R(a) & R(a)^(1/a)", lp.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.2, 0.6, 1.0, 1.4].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(lp.l, syL(tv)); ctx.lineTo(lp.l + lw, syL(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(1), lp.l - 5, syL(tv) + 3);
    });
    ctx.textAlign = "center";
    ps.alphas.forEach(function (av) {
      ctx.fillText(av.toFixed(1), sxL(av), lp.t + lh + 13);
    });

    /* Horizontal line 1.0 */
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 1.2;
    ctx.setLineDash([4, 3]);
    ctx.beginPath(); ctx.moveTo(lp.l, syL(1.0)); ctx.lineTo(lp.l + lw, syL(1.0)); ctx.stroke();
    ctx.setLineDash([]);

    function drawAlphaSeries(vals, col, dash, active) {
      ctx.strokeStyle = col;
      ctx.lineWidth = active ? 2.4 : 1.8;
      ctx.setLineDash(dash || []);
      ctx.beginPath();
      ps.alphas.forEach(function (av, idx) {
        var xx = sxL(av), yy = syL(vals[idx]);
        if (idx === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      ctx.setLineDash([]);
      ps.alphas.forEach(function (av, idx) {
        ctx.beginPath();
        ctx.arc(sxL(av), syL(vals[idx]), 3.0, 0, Math.PI * 2);
        ctx.fillStyle = col;
        ctx.fill();
      });
    }
    drawAlphaSeries(ps.p3B8RInvA, OI.purple, [5, 3], selectedP !== 5);
    drawAlphaSeries(ps.p3B8R, OI.orange, [], selectedP !== 5);
    drawAlphaSeries(ps.p5B4R, OI.blue, [], selectedP === 5);

    /* Highlight strictness witness R(0.8, B=8) = 1.0136 > 1 */
    ctx.fillStyle = OI.orange;
    ctx.font = "bold 9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("R(0.8)=1.014>1", sxL(0.8) + 4, syL(1.01358) - 6);

    ctx.font = "9px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange; ctx.fillText("p3 B8 R", lp.l, h - 20);
    ctx.fillStyle = OI.purple; ctx.fillText("p3 R^(1/a)", lp.l + 52, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p5 B4 R", lp.l + 118, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("B4 pointwise: 1,600/1,600 ok", lp.l, h - 7);

    /* Right panel: Track 1 Haar Left Tail P(h_M <= 2^-i) (L2) */
    var rx = splitX + 38;
    var rw = w - rx - 16;
    var ry = 32;
    var rh = h - ry - 48;
    var nBins = lf.p3M13Tail.length;
    function sxR(i) { return rx + (i / (nBins - 1)) * rw; }
    function syR(yv) { return ry + rh - Math.min(1, Math.max(0, yv)) * rh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Track 1 Haar Left Tail P(h_M <= 2^-i)", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(rx, syR(tv)); ctx.lineTo(rx + rw, syR(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(2), rx - 5, syR(tv) + 3);
    });
    ctx.textAlign = "center";
    [0, 2, 4, 6, 8].forEach(function (iv) {
      ctx.fillText("2^-" + iv, sxR(iv), ry + rh + 13);
    });

    function drawTailCurve(vals, col) {
      ctx.strokeStyle = col;
      ctx.lineWidth = 2.3;
      ctx.beginPath();
      vals.forEach(function (v, idx) {
        var xx = sxR(idx), yy = syR(v);
        if (idx === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      vals.forEach(function (v, idx) {
        ctx.beginPath();
        ctx.arc(sxR(idx), syR(v), 3.0, 0, Math.PI * 2);
        ctx.fillStyle = col;
        ctx.fill();
      });
    }
    drawTailCurve(lf.p5M7Tail, OI.blue);
    drawTailCurve(lf.p3M13Tail, OI.orange);

    ctx.textAlign = "left";
    ctx.font = "9px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange; ctx.fillText("p3 M13 (0 at 1/32)", rx, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p5 M7 (4.1% at 1/256)", rx + 104, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("p3: 0 exp thr, 2x 7mod9 | p5: 24 exp thr", rx, h - 7);
  }

  /* ---------------- 17. #664 Doob Quotient max q_B & Relative Entropy KL(q_B || pi) ---------------- */

  function renderDoobQuotientCanvas(canvas, frontierData, selectedP) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var d664 = frontierData.doobDvFrontier666.doob664;

    var splitX = Math.floor(w * 0.50);
    /* Left panel: max q_B = v_B / h_{B-1} */
    var lp = { l: 42, r: 16, t: 32, b: 48 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var bMin = 2;
    var bMax = 6;
    var yMax = 4.8;
    function sxL(bv) { return lp.l + ((bv - bMin) / (bMax - bMin)) * lw; }
    function syL(yv) { return lp.t + lh - (Math.min(yMax, Math.max(0, yv)) / yMax) * lh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#664 Doob Quotient max q_B = v_B/h_{B-1}", lp.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0, 1, 2, 3, 4].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(lp.l, syL(tv)); ctx.lineTo(lp.l + lw, syL(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(1), lp.l - 5, syL(tv) + 3);
    });
    ctx.textAlign = "center";
    [2, 3, 4, 5, 6].forEach(function (bv) {
      ctx.fillText("B=" + bv, sxL(bv), lp.t + lh + 13);
    });

    /* Ideal flat reference q = 1.0 */
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 1.2;
    ctx.setLineDash([4, 3]);
    ctx.beginPath(); ctx.moveTo(lp.l, syL(1.0)); ctx.lineTo(lp.l + lw, syL(1.0)); ctx.stroke();
    ctx.setLineDash([]);

    function drawPts(levels, vals, col, sxFn, syFn, active) {
      ctx.strokeStyle = col;
      ctx.lineWidth = active ? 2.6 : 2.0;
      ctx.beginPath();
      levels.forEach(function (bv, idx) {
        var xx = sxFn(bv), yy = syFn(vals[idx]);
        if (idx === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      levels.forEach(function (bv, idx) {
        ctx.beginPath();
        ctx.arc(sxFn(bv), syFn(vals[idx]), 3.3, 0, Math.PI * 2);
        ctx.fillStyle = col;
        ctx.fill();
      });
    }
    drawPts(d664.p5.levelsB, d664.p5.qMax, OI.blue, sxL, syL, selectedP === 5);
    drawPts(d664.p3.levelsB, d664.p3.qMax, OI.orange, sxL, syL, selectedP !== 5);

    ctx.textAlign = "left";
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = OI.orange; ctx.fillText("p=3 flat ~1.39", lp.l, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p=5 -> 4.34", lp.l + 96, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.fillText("#663 L^2 sandwich: p3 [3/5,5/3]", lp.l, h - 7);

    /* Right panel: KL(q_B || pi_{B-1}) */
    var rx = splitX + 42;
    var rw = w - rx - 16;
    var ry = 32;
    var rh = h - ry - 48;
    var kMax = 0.50;
    function sxR(bv) { return rx + ((bv - bMin) / (bMax - bMin)) * rw; }
    function syR(yv) { return ry + rh - (Math.min(kMax, Math.max(0, yv)) / kMax) * rh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#664 Relative Entropy KL(q_B || pi_{B-1})", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.1, 0.2, 0.3, 0.4, 0.5].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(rx, syR(tv)); ctx.lineTo(rx + rw, syR(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(1), rx - 5, syR(tv) + 3);
    });
    ctx.textAlign = "center";
    [2, 3, 4, 5, 6].forEach(function (bv) {
      ctx.fillText("B=" + bv, sxR(bv), ry + rh + 13);
    });

    drawPts(d664.p5.levelsB, d664.p5.klQPi, OI.blue, sxR, syR, selectedP === 5);
    drawPts(d664.p3.levelsB, d664.p3.klQPi, OI.orange, sxR, syR, selectedP !== 5);

    ctx.textAlign = "left";
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = OI.orange; ctx.fillText("p=3: 0.046 -> 0.018", rx, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p=5: 0.12 -> 0.45", rx + 114, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.fillText("2 TV^2 <= KL(q_B||pi) <= B log(1/rho)", rx, h - 7);
  }

  /* ---------------- 18. #667 Thermodynamic Free-Energy Split & #666 Pinsker L^2 ---------------- */

  function renderDonskerVaradhan666Canvas(canvas, frontierData, selectedP) {
    var p = prepCanvas(canvas, 285);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var dv = frontierData.doobDvFrontier666.dv666;
    var fe = frontierData.doobDvFrontier666.freeEnergy667;

    var splitX = Math.floor(w * 0.52);
    /* Left panel: #667 Stacked Free-Energy Split log(1/rho_B) = nonGeomExcess + phi_1 */
    var lp = { l: 42, r: 16, t: 32, b: 48 };
    var lw = splitX - lp.l - lp.r;
    var lh = h - lp.t - lp.b;
    var yMax = 2.05;
    function syL(yv) { return lp.t + lh - (Math.min(yMax, Math.max(0, yv)) / yMax) * lh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#667 Free-Energy Split: log(1/rho_B)", lp.l, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.5, 1.0, 1.5, 2.0].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(lp.l, syL(tv)); ctx.lineTo(lp.l + lw, syL(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(1), lp.l - 5, syL(tv) + 3);
    });

    /* Horizontal log(4/3) = 0.2877 headroom reference for p = 3, alpha = 1 */
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 1.2;
    ctx.setLineDash([4, 3]);
    ctx.beginPath(); ctx.moveTo(lp.l, syL(fe.headroomP3)); ctx.lineTo(lp.l + lw, syL(fe.headroomP3)); ctx.stroke();
    ctx.setLineDash([]);
    ctx.fillStyle = OI.teal;
    ctx.font = "8.8px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("log(4/3)=0.288", lp.l + 4, syL(fe.headroomP3) - 3);

    var feItems = [
      { lbl: "p3 B2", exc: fe.p3.nonGeomExcess[0], phi: fe.p3.phi1[0], c1: OI.purple, c2: OI.orange, isP5: false },
      { lbl: "p3 B3", exc: fe.p3.nonGeomExcess[1], phi: fe.p3.phi1[1], c1: OI.purple, c2: OI.orange, isP5: false },
      { lbl: "p3 B4", exc: fe.p3.nonGeomExcess[2], phi: fe.p3.phi1[2], c1: OI.purple, c2: OI.orange, isP5: false },
      { lbl: "p3 B5", exc: fe.p3.nonGeomExcess[3], phi: fe.p3.phi1[3], c1: OI.purple, c2: OI.orange, isP5: false },
      { lbl: "p5 B2", exc: fe.p5.nonGeomExcess[0], phi: fe.p5.phi1[0], c1: OI.blue, c2: OI.gold, isP5: true },
      { lbl: "p5 B3", exc: fe.p5.nonGeomExcess[1], phi: fe.p5.phi1[1], c1: OI.blue, c2: OI.gold, isP5: true }
    ];
    var grpWL = lw / feItems.length;
    feItems.forEach(function (it, idx) {
      var bx = lp.l + idx * grpWL + grpWL * 0.22;
      var bw = Math.max(10, grpWL * 0.56);
      var hExc = (it.exc / yMax) * lh;
      var hPhi = (it.phi / yMax) * lh;
      var yExcTop = lp.t + lh - hExc;
      var yPhiTop = yExcTop - hPhi;
      ctx.fillStyle = it.c1;
      ctx.fillRect(bx, yExcTop, bw, Math.max(2, hExc));
      ctx.fillStyle = it.c2;
      ctx.fillRect(bx, yPhiTop, bw, Math.max(2, hPhi));
      if ((selectedP === 5 && it.isP5) || (selectedP !== 5 && !it.isP5)) {
        ctx.strokeStyle = tc.text;
        ctx.lineWidth = 0.8;
        ctx.strokeRect(bx, yPhiTop, bw, hExc + hPhi);
      }
      ctx.fillStyle = tc.muted;
      ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(it.lbl, bx + bw / 2, lp.t + lh + 13);
    });

    ctx.textAlign = "left";
    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.purple; ctx.fillText("p3 exc", lp.l, h - 20);
    ctx.fillStyle = OI.orange; ctx.fillText("p3 phi1", lp.l + 44, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p5 exc", lp.l + 94, h - 20);
    ctx.fillStyle = OI.gold; ctx.fillText("p5 phi1", lp.l + 138, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.font = "8.8px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("p3 wrap: 2.3e-2 -> 7.8e-17 | ~0.5/B", lp.l, h - 7);

    /* Right panel: All-Policy Pinsker L^2(pi) <= Delta KL (#666) */
    var rx = splitX + 36;
    var rw = w - rx - 14;
    var ry = 32;
    var rh = h - ry - 48;
    var barMax = 0.36;
    function syR(yv) { return ry + rh - (Math.min(barMax, Math.max(0, yv)) / barMax) * rh; }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#666/#667 Pinsker L^2(pi) <= Delta KL", rx, 18);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.font = "9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    [0.0, 0.1, 0.2, 0.3].forEach(function (tv) {
      ctx.beginPath(); ctx.moveTo(rx, syR(tv)); ctx.lineTo(rx + rw, syR(tv)); ctx.stroke();
      ctx.fillText(tv.toFixed(1), rx - 5, syR(tv) + 3);
    });

    var items = [
      { lbl: "p3 B2", inc: dv.p3.klInc[0], lhs: dv.p3.pinskLhs[0], c1: OI.orange, c2: OI.teal },
      { lbl: "p3 B3", inc: dv.p3.klInc[1], lhs: dv.p3.pinskLhs[1], c1: OI.orange, c2: OI.teal },
      { lbl: "p3 B4", inc: dv.p3.klInc[2], lhs: dv.p3.pinskLhs[2], c1: OI.orange, c2: OI.teal },
      { lbl: "p3 B5", inc: dv.p3.klInc[3], lhs: dv.p3.pinskLhs[3], c1: OI.orange, c2: OI.teal },
      { lbl: "p5 B2", inc: dv.p5.klInc[0], lhs: dv.p5.pinskLhs[0], c1: OI.blue, c2: OI.purple },
      { lbl: "p5 B3", inc: dv.p5.klInc[1], lhs: dv.p5.pinskLhs[1], c1: OI.blue, c2: OI.purple }
    ];
    var grpW = rw / items.length;
    items.forEach(function (it, idx) {
      var gx = rx + idx * grpW + grpW * 0.16;
      var bw = Math.max(5, grpW * 0.32);
      var h1 = (it.inc / barMax) * rh;
      var h2 = (it.lhs / barMax) * rh;
      ctx.fillStyle = it.c1;
      ctx.fillRect(gx, ry + rh - h1, bw, Math.max(2, h1));
      ctx.fillStyle = it.c2;
      ctx.fillRect(gx + bw + 2, ry + rh - h2, bw, Math.max(2, h2));
      ctx.fillStyle = tc.muted;
      ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(it.lbl, gx + bw + 1, ry + rh + 13);
    });

    ctx.textAlign = "left";
    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.orange; ctx.fillText("p3 dKL", rx, h - 20);
    ctx.fillStyle = OI.teal; ctx.fillText("p3 L^2", rx + 44, h - 20);
    ctx.fillStyle = OI.blue; ctx.fillText("p5 dKL", rx + 88, h - 20);
    ctx.fillStyle = OI.purple; ctx.fillText("p5 L^2", rx + 132, h - 20);
    ctx.fillStyle = tc.muted;
    ctx.font = "8.8px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("p3: H(M^rev)>log3 | p>=5: <log4<log p", rx, h - 7);
  }

  /* ---------------- 17. #668-#677 Q1 Tower, 4-Regime Gate & Sunset Ledger ---------------- */

  function renderQ1Tower668To677Canvas(canvas, towerData, q1Live) {
    var p = prepCanvas(canvas, 295);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var halfW = Math.floor(w * 0.50);

    /* Left Panel: #674 4-Regime Gate: kp(p, q) vs c_F(p, q, 2) */
    var lp = { l: 48, r: 16, t: 36, b: 48 };
    var lw = halfW - lp.l - lp.r;
    var lh = h - lp.t - lp.b;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("#674 Four-Regime Gate: kp(p, q) & c_F(2)", 12, 18);

    var kpMin = -0.36;
    var kpMax = 0.85;
    function syKP(val) {
      var clamped = Math.max(kpMin, Math.min(kpMax, val));
      return lp.t + lh - ((clamped - kpMin) / (kpMax - kpMin)) * lh;
    }

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    [-0.3, 0.0, 0.3, 0.6, 0.8].forEach(function (tv) {
      var yy = syKP(tv);
      ctx.beginPath();
      ctx.moveTo(lp.l, yy);
      ctx.lineTo(lp.l + lw, yy);
      ctx.stroke();
      ctx.fillStyle = tc.muted;
      ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText(tv.toFixed(1), lp.l - 5, yy + 3);
    });

    /* Zero line (KP freezing threshold) */
    var yZero = syKP(0);
    ctx.strokeStyle = tc.text;
    ctx.lineWidth = 1.25;
    ctx.beginPath();
    ctx.moveTo(lp.l, yZero);
    ctx.lineTo(lp.l + lw, yZero);
    ctx.stroke();

    ctx.fillStyle = tc.muted;
    ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("frozen (kp > 0)", lp.l + 4, lp.t + 10);
    ctx.textAlign = "right";
    ctx.fillText("unfrozen (kp < 0)", lp.l + lw - 4, lp.t + lh - 4);

    var regs = q1Live.regimes;
    var slotW = lw / regs.length;
    var barW = Math.min(44, Math.max(20, slotW * 0.56));
    regs.forEach(function (reg, idx) {
      var cx = lp.l + idx * slotW + slotW / 2;
      var bx = cx - barW / 2;
      var yVal = syKP(reg.kpEntropy);
      var col = reg.kpEntropy < 0 ? OI.teal : OI.orange;
      ctx.fillStyle = col;
      if (reg.kpEntropy < 0) {
        ctx.fillRect(bx, yZero, barW, Math.max(2, yVal - yZero));
      } else {
        ctx.fillRect(bx, yVal, barW, Math.max(2, yZero - yVal));
      }

      /* Value label for kp */
      ctx.fillStyle = tc.text;
      ctx.font = "bold 9px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      var kpLbl = (reg.kpEntropy >= 0 ? "+" : "") + reg.kpEntropy.toFixed(3);
      var lblY = reg.kpEntropy < 0 ? yVal + 11 : yVal - 4;
      ctx.fillText(kpLbl, cx, lblY);

      /* Highlight current regime slightly */
      var isSel = reg.p === q1Live.p && Math.abs(reg.alpha - q1Live.alpha) < 0.03;
      if (isSel) {
        ctx.strokeStyle = OI.gold;
        ctx.lineWidth = 2;
        var topY = Math.min(yZero, yVal);
        ctx.strokeRect(bx - 1.5, topY - 1.5, barW + 3, Math.max(4, Math.abs(yVal - yZero)) + 3);
      }

      /* Regime name + c_F(2) badge under axis */
      ctx.fillStyle = isSel ? OI.gold : tc.text;
      ctx.font = "bold 9.5px ui-sans-serif, system-ui, sans-serif";
      ctx.fillText(reg.label, cx, lp.t + lh + 14);
      ctx.fillStyle = reg.l2Diverges ? OI.purple : tc.muted;
      ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText("cF2=" + reg.cF2.toFixed(2), cx, lp.t + lh + 26);
    });

    ctx.fillStyle = tc.muted;
    ctx.font = "8.6px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("Purple cF2>1: p5_twin L^2 diverges while kp<0", lp.l, h - 7);

    /* Right Panel Top: Pattern #18 Sunset Ledger (43 Families) */
    var rx = halfW + 24;
    var rw = w - rx - 18;
    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    var led = towerData.sunsetLedger;
    ctx.fillText("Pattern #18 Ledger (" + led.total + " Q1 Families)", rx, 18);

    var segY = 36;
    var segH = 26;
    var curX = rx;
    led.stageBreakdown.forEach(function (st) {
      var sw = (st.count / led.total) * rw;
      ctx.fillStyle = st.color;
      ctx.fillRect(curX, segY, Math.max(3, sw), segH);
      if (sw >= 26) {
        ctx.fillStyle = "#ffffff";
        ctx.font = "bold 10px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(String(st.count), curX + sw / 2, segY + 17);
      }
      curX += sw;
    });
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(rx, segY, rw, segH);

    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillStyle = OI.orange;
    ctx.fillText(led.retired + " Retired", rx, segY + segH + 14);
    ctx.fillStyle = OI.gold;
    ctx.fillText(led.oneKill + " Active (1 kill)", rx + 76, segY + segH + 14);
    ctx.fillStyle = OI.sky;
    ctx.fillText(led.zeroKill + " Active (0)", rx + 184, segY + segH + 14);

    /* Right Panel Bottom: #671 All-alpha Tree-Doubling [2/7, 11/7] */
    var ry = 108;
    var rh = h - ry - 44;
    ctx.fillStyle = tc.text;
    ctx.font = "bold 10.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("#671 Tree-Doubling p=3, alpha in [0.2, 1.0]", rx, ry - 8);

    var aMin = 0.2;
    var aMax = 1.0;
    var yLo = 0.0;
    var yHi = 1.85;
    function sxA(a) { return rx + ((a - aMin) / (aMax - aMin)) * rw; }
    function syT(v) { return ry + rh - ((v - yLo) / (yHi - yLo)) * rh; }

    /* Shaded uniform [2/7, 11/7] band */
    var bandTop = syT(11 / 7);
    var bandBot = syT(2 / 7);
    ctx.fillStyle = tc.isLight ? "rgba(0,158,115,0.08)" : "rgba(0,158,115,0.12)";
    ctx.fillRect(rx, bandTop, rw, bandBot - bandTop);

    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(rx, ry, rw, rh);

    ctx.setLineDash([4, 3]);
    ctx.strokeStyle = OI.teal;
    [2 / 7, 11 / 7].forEach(function (bv) {
      var yy = syT(bv);
      ctx.beginPath();
      ctx.moveTo(rx, yy);
      ctx.lineTo(rx + rw, yy);
      ctx.stroke();
    });
    ctx.setLineDash([]);

    ctx.fillStyle = OI.teal;
    ctx.font = "8.4px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("11/7", rx + 3, bandTop - 3);
    ctx.fillText("2/7", rx + 3, bandBot + 9);

    function drawTdCurve(fn, col) {
      ctx.strokeStyle = col;
      ctx.lineWidth = 2;
      ctx.beginPath();
      for (var i = 0; i <= 40; i += 1) {
        var av = aMin + (i / 40) * (aMax - aMin);
        var tv = Math.pow(2, av);
        var denom = tv * tv * tv * tv + tv * tv + 1;
        var val = fn(tv, denom);
        var xx = sxA(av);
        var yy = syT(val);
        if (i === 0) ctx.moveTo(xx, yy);
        else ctx.lineTo(xx, yy);
      }
      ctx.stroke();
    }

    drawTdCurve(function (t, d) { return (3 * t) / d; }, OI.blue);
    drawTdCurve(function (t, d) { return (3 * t * t * t) / d; }, OI.purple);
    drawTdCurve(function (t, d) { return (3 * (t * t * t * t - t * t * t + t * t - t + 1)) / d; }, OI.orange);

    /* Marker at current alpha clamped into [0.2, 1.0] */
    if (q1Live.alpha <= 1.001) {
      var ma = Math.max(aMin, Math.min(aMax, q1Live.alpha));
      var mx = sxA(ma);
      ctx.strokeStyle = OI.gold;
      ctx.lineWidth = 1.2;
      ctx.beginPath();
      ctx.moveTo(mx, ry);
      ctx.lineTo(mx, ry + rh);
      ctx.stroke();
      ctx.fillStyle = OI.gold;
      ctx.beginPath();
      ctx.arc(mx, syT(q1Live.rLo3), 3.3, 0, Math.PI * 2);
      ctx.fill();
      ctx.beginPath();
      ctx.arc(mx, syT(q1Live.rMid3), 3.3, 0, Math.PI * 2);
      ctx.fill();
      ctx.beginPath();
      ctx.arc(mx, syT(q1Live.rHi3), 3.3, 0, Math.PI * 2);
      ctx.fill();
    }

    ctx.fillStyle = tc.muted;
    ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("0.2", rx, ry + rh + 12);
    ctx.textAlign = "center";
    ctx.fillText("alpha", rx + rw / 2, ry + rh + 12);
    ctx.textAlign = "right";
    ctx.fillText("1.0", rx + rw, ry + rh + 12);

    ctx.textAlign = "left";
    ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.blue; ctx.fillText("r_lo", rx, h - 7);
    ctx.fillStyle = OI.purple; ctx.fillText("r_mid", rx + 32, h - 7);
    ctx.fillStyle = OI.orange; ctx.fillText("r_hi", rx + 72, h - 7);
    ctx.fillStyle = tc.muted;
    ctx.fillText("c_min(1) = 3/64 | 9 OOP models", rx + 106, h - 7);
  }

  /* ---------------- 18. Phase 9: Discrete-Log Sawtooth Heatmap ---------------- */

  function divergingHeatColor(val, maxAbs, isLight) {
    var t = Math.max(-1, Math.min(1, val / Math.max(maxAbs, 0.5)));
    var r, g, b;
    var midR = isLight ? 241 : 30;
    var midG = isLight ? 245 : 41;
    var midB = isLight ? 249 : 59;
    if (t < 0) {
      var u = -t;
      /* Slate -> Okabe-Ito Blue (#0072B2) -> deep midnight blue */
      var tgtR = u < 0.5 ? 0 : 4;
      var tgtG = u < 0.5 ? 114 : 38;
      var tgtB = u < 0.5 ? 178 : 102;
      var s = u < 0.5 ? (u * 2) : ((u - 0.5) * 2);
      var bR = u < 0.5 ? midR : 0;
      var bG = u < 0.5 ? midG : 114;
      var bB = u < 0.5 ? midB : 178;
      r = Math.round(bR + (tgtR - bR) * s);
      g = Math.round(bG + (tgtG - bG) * s);
      b = Math.round(bB + (tgtB - bB) * s);
    } else {
      /* Slate -> Okabe-Ito Gold (#E69F00) -> Orange (#D55E00) */
      var s2 = t < 0.5 ? (t * 2) : ((t - 0.5) * 2);
      var bR2 = t < 0.5 ? midR : 230;
      var bG2 = t < 0.5 ? midG : 159;
      var bB2 = t < 0.5 ? midB : 0;
      var tR2 = t < 0.5 ? 230 : 213;
      var tG2 = t < 0.5 ? 159 : 94;
      var tB2 = t < 0.5 ? 0 : 0;
      r = Math.round(bR2 + (tR2 - bR2) * s2);
      g = Math.round(bG2 + (tG2 - bG2) * s2);
      b = Math.round(bB2 + (tB2 - bB2) * s2);
    }
    return "rgb(" + r + "," + g + "," + b + ")";
  }

  function renderDiscreteLogSawtoothCanvas(canvas, tower) {
    var p = prepCanvas(canvas, 320);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 88, r: 22, t: 44, b: 36 };
    var pw = w - pad.l - pad.r;
    var levels = tower.levels;
    var nRows = levels.length;
    var gapCascade = 16;
    var cascadeH = 26;
    var heatH = h - pad.t - pad.b - gapCascade - cascadeH;
    var rowH = heatH / nRows;
    var maxAbs = 4.0;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Discrete-Log Sawtooth: log2 H_M(2^k mod " + tower.p + "^M)  [" + tower.label + "]", 12, 18);

    /* Top-right colourbar legend (-4..+4 bits) */
    var cbW = 148;
    var cbH = 9;
    var cbX = w - pad.r - cbW;
    var cbY = 10;
    for (var cx = 0; cx < cbW; cx += 2) {
      var cv = ((cx / cbW) * 2 - 1) * maxAbs;
      ctx.fillStyle = divergingHeatColor(cv, maxAbs, tc.isLight);
      ctx.fillRect(cbX + cx, cbY, 2.5, cbH);
    }
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 0.8;
    ctx.strokeRect(cbX, cbY, cbW, cbH);
    ctx.fillStyle = tc.muted;
    ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("-4", cbX - 15, cbY + 8);
    ctx.textAlign = "center";
    ctx.fillText("0 (mean)", cbX + cbW / 2, cbY + 19);
    ctx.textAlign = "right";
    ctx.fillText("+4 bits", cbX + cbW + 38 > w ? cbX + cbW : cbX + cbW, cbY + 19);

    function drawHeatRow(arr, ry, rh) {
      var len = arr.length;
      var bins = Math.min(len, Math.max(120, Math.floor(pw)));
      var cellW = pw / bins;
      for (var bi = 0; bi < bins; bi += 1) {
        var i0 = Math.floor((bi / bins) * len);
        var i1 = Math.floor(((bi + 1) / bins) * len);
        if (i1 <= i0) i1 = i0 + 1;
        var sum = 0;
        var ext = arr[i0];
        for (var ii = i0; ii < i1; ii += 1) {
          var v = arr[ii];
          sum += v;
          if (Math.abs(v) > Math.abs(ext)) ext = v;
        }
        var avg = sum / (i1 - i0);
        var val = (i1 - i0) > 3 ? (0.65 * avg + 0.35 * ext) : avg;
        ctx.fillStyle = divergingHeatColor(val, maxAbs, tc.isLight);
        ctx.fillRect(pad.l + bi * cellW, ry, Math.ceil(cellW) + 0.4, Math.max(1, rh));
      }
    }

    /* Render scale rows M = 2..maxM */
    for (var ri = 0; ri < nRows; ri += 1) {
      var lv = levels[ri];
      var ry = pad.t + ri * rowH;
      drawHeatRow(lv.log2Vals, ry, rowH - 1.5);

      ctx.fillStyle = tc.text;
      ctx.font = "bold 9.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText("M=" + lv.M + " (" + lv.dCyc + ")", pad.l - 7, ry + rowH * 0.56);

      /* Gold diamond marking global argmin phase */
      var mx = pad.l + lv.argminTheta * pw;
      var my = ry + (rowH - 1.5) / 2;
      ctx.fillStyle = OI.gold;
      ctx.strokeStyle = "#0b1220";
      ctx.lineWidth = 0.8;
      ctx.beginPath();
      ctx.arc(mx, my, 3.0, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
    }

    /* Separator + SB #677 independent Mandelbrot cascade row */
    var casY = pad.t + heatH + gapCascade;
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(pad.l, casY - gapCascade / 2);
    ctx.lineTo(pad.l + pw, casY - gapCascade / 2);
    ctx.stroke();
    drawHeatRow(tower.cascadeLog2, casY, cascadeH);
    ctx.strokeStyle = tc.border;
    ctx.strokeRect(pad.l, casY, pw, cascadeH);

    ctx.fillStyle = tc.muted;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "right";
    ctx.fillText("SB #677", pad.l - 7, casY + 11);
    ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.fillText("i.i.d. (no pole)", pad.l - 7, casY + 21);

    /* Vertical Kakutani pole marker at exact top-scale y_* = -(p-2)^-1 mod p^M */
    var poleFrac = tower.topPoleTheta !== undefined ? tower.topPoleTheta : 0.5;
    var pxPole = pad.l + poleFrac * pw;
    ctx.save();
    ctx.setLineDash([4, 3]);
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    ctx.moveTo(pxPole, pad.t - 5);
    ctx.lineTo(pxPole, casY + cascadeH + 2);
    ctx.stroke();
    ctx.restore();

    ctx.fillStyle = OI.orange;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = poleFrac < 0.2 ? "left" : (poleFrac > 0.8 ? "right" : "center");
    var poleLbl = "Kakutani pole y_*=" + tower.topYStar + " (theta = " + poleFrac.toFixed(4) + ")";
    ctx.fillText(poleLbl, pxPole, pad.t - 9);

    /* X-axis ticks */
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (th) {
      var tx = pad.l + th * pw;
      ctx.textAlign = th === 0 ? "left" : (th === 1 ? "right" : "center");
      var lbl = th === 0 ? "0 (+1)" : (th === 0.5 ? "0.5 (-1)" : th.toFixed(2));
      ctx.fillText(lbl, tx, h - 18);
    });
    ctx.fillStyle = OI.gold;
    ctx.textAlign = "left";
    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Gold dot: global argmin H_M", pad.l, h - 5);
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    ctx.fillText("Cold trough family: " + tower.coldRes + " mod " + tower.coldMod + " | Halving phase theta = k / phi(" + tower.p + "^M)", pad.l + pw, h - 5);
  }

  /* ---------------- 19. Phase 9: Binding Bellman-Policy Portrait ---------------- */

  function renderBindingPolicyPortraitCanvas(canvas, portrait) {
    var p = prepCanvas(canvas, 335);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 64, r: 22, t: 32, b: 36 };
    var pw = w - pad.l - pad.r;
    var n = portrait.nStates;
    var branchColors = [OI.blue, OI.teal, OI.orange, OI.purple, OI.gold];

    /* Vertical layout of three aligned strips */
    var s1Y = pad.t + 10;
    var s1H = 44;
    var s2Y = s1Y + s1H + 30;
    var s2H = 74;
    var s3Y = s2Y + s2H + 32;
    var s3H = h - s3Y - pad.b;

    /* Title + branch share summary */
    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "Binding Bellman Policy sigma_B* & Doob Quotient q_B  (p=" + portrait.p + ", B=" + portrait.B + ", a=" + portrait.alpha.toFixed(2) + ", N=" + n + ")",
      12, 18
    );

    var bxLegend = w - pad.r;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    for (var bj = portrait.p - 1; bj >= 0; bj -= 1) {
      var pct = ((portrait.branchCounts[bj] / n) * 100).toFixed(1) + "%";
      var txt = "j=" + bj + ":" + pct;
      ctx.fillStyle = branchColors[bj];
      ctx.fillText(txt, bxLegend, 18);
      bxLegend -= Math.max(58, txt.length * 6.0 + 10);
    }

    /* Strip 1: Binding Lift Branch Barcode */
    ctx.fillStyle = tc.muted;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("1. Binding lift branch j*(2^k mod " + portrait.p + "^" + portrait.B + ")", pad.l, s1Y - 5);
    var bw = pw / n;
    for (var k1 = 0; k1 < n; k1 += 1) {
      ctx.fillStyle = branchColors[portrait.bindBranch[k1] % branchColors.length];
      ctx.fillRect(pad.l + k1 * bw, s1Y, Math.ceil(bw) + 0.3, s1H);
    }
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(pad.l, s1Y, pw, s1H);
    ctx.fillStyle = tc.muted;
    ctx.font = "8.8px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText("j* in", pad.l - 6, s1Y + 18);
    ctx.fillText("0.." + (portrait.p - 1), pad.l - 6, s1Y + 30);

    /* Strip 2: Runner-Up Margin Delta_bind */
    ctx.fillStyle = tc.muted;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "2. Runner-up margin (Lv_2nd / Lv_min - 1)   |   tight (<2%): " + (portrait.tightFrac * 100).toFixed(1) + "%   |   med: " + (portrait.medianSlack * 100).toFixed(1) + "%",
      pad.l, s2Y - 6
    );
    var maxS = Math.max(0.10, Math.min(1.0, portrait.maxSlack * 1.05));
    /* Subtle shaded <2% near-tie zone */
    var y2pct = s2Y + s2H - (Math.min(0.02, maxS) / maxS) * s2H;
    ctx.fillStyle = tc.isLight ? "rgba(0,158,115,0.12)" : "rgba(0,158,115,0.18)";
    ctx.fillRect(pad.l, y2pct, pw, s2Y + s2H - y2pct);

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.strokeRect(pad.l, s2Y, pw, s2H);

    ctx.fillStyle = OI.sky;
    for (var k2 = 0; k2 < n; k2 += 1) {
      var sv = Math.min(maxS, portrait.runnerUpSlack[k2]);
      var sh = (sv / maxS) * s2H;
      var xx2 = pad.l + k2 * bw;
      ctx.fillStyle = portrait.runnerUpSlack[k2] < 0.02 ? OI.teal : OI.sky;
      ctx.fillRect(xx2, s2Y + s2H - sh, Math.max(1, bw - 0.1), sh);
    }
    ctx.fillStyle = tc.muted;
    ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText((maxS * 100).toFixed(0) + "%", pad.l - 6, s2Y + 9);
    ctx.fillText("0%", pad.l - 6, s2Y + s2H);

    /* Strip 3: Doob Quotient q_B = v_B / h_{B-1} */
    ctx.fillStyle = tc.muted;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "3. Doob quotient q_B = v_B / h_{B-1}   |   rho_B = " + portrait.rhoB.toFixed(6) +
      "   |   B(1-rho_B) = " + portrait.bOneMinusRho.toFixed(3) +
      "   |   spread = " + portrait.qSpread.toFixed(2) + "x",
      pad.l, s3Y - 6
    );
    var qLo = Math.max(0, Math.min(0.4, portrait.qMin * 0.9));
    var qHi = Math.max(1.4, portrait.qMax * 1.08);
    function syQ(qv) { return s3Y + s3H - ((qv - qLo) / (qHi - qLo)) * s3H; }

    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 1;
    ctx.strokeRect(pad.l, s3Y, pw, s3H);

    var yOne = syQ(1.0);
    ctx.save();
    ctx.setLineDash([4, 3]);
    ctx.strokeStyle = tc.muted;
    ctx.beginPath();
    ctx.moveTo(pad.l, yOne);
    ctx.lineTo(pad.l + pw, yOne);
    ctx.stroke();
    ctx.restore();

    ctx.strokeStyle = OI.blue;
    ctx.lineWidth = 1.6;
    ctx.beginPath();
    for (var k3 = 0; k3 < n; k3 += 1) {
      var xx3 = pad.l + (k3 + 0.5) * bw;
      var yy3 = syQ(portrait.qVals[k3]);
      if (k3 === 0) ctx.moveTo(xx3, yy3);
      else ctx.lineTo(xx3, yy3);
    }
    ctx.stroke();

    /* Gold dots for cold-trough family (7 mod 9 or 11 mod 25) */
    var dotStep = Math.max(1, Math.floor(n / 180));
    ctx.fillStyle = OI.gold;
    for (var k4 = 0; k4 < n; k4 += dotStep) {
      if (portrait.isColdTrough[k4]) {
        var xd = pad.l + (k4 + 0.5) * bw;
        var yd = syQ(portrait.qVals[k4]);
        ctx.beginPath();
        ctx.arc(xd, yd, 2.3, 0, Math.PI * 2);
        ctx.fill();
      }
    }

    ctx.fillStyle = tc.muted;
    ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "right";
    ctx.fillText(qHi.toFixed(2), pad.l - 6, s3Y + 9);
    ctx.fillText("1.00", pad.l - 6, yOne + 3);
    ctx.fillText(qLo.toFixed(2), pad.l - 6, s3Y + s3H);

    /* Shared vertical Kakutani pole line across all 3 strips (y_* = -(p-2)^-1 mod p^B) */
    var poleFracB = portrait.poleThetaB !== undefined ? portrait.poleThetaB : 0.5;
    var pxHalf = pad.l + poleFracB * pw;
    ctx.save();
    ctx.setLineDash([4, 3]);
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.4;
    ctx.beginPath();
    ctx.moveTo(pxHalf, s1Y - 2);
    ctx.lineTo(pxHalf, s3Y + s3H + 2);
    ctx.stroke();
    ctx.restore();

    /* X-axis ticks */
    ctx.fillStyle = tc.muted;
    ctx.font = "9px ui-monospace, SFMono-Regular, Menlo, monospace";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (th) {
      var tx = pad.l + th * pw;
      ctx.textAlign = th === 0 ? "left" : (th === 1 ? "right" : "center");
      var lbl = th === 0 ? "0 (+1)" : (th === 0.5 ? "0.5 (-1)" : th.toFixed(2));
      ctx.fillText(lbl, tx, h - 18);
    });
    ctx.fillStyle = OI.gold;
    ctx.textAlign = "left";
    ctx.font = "8.6px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Gold dot: " + portrait.coldRes + " mod " + portrait.coldMod + " cold trough", pad.l, h - 5);
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    ctx.fillText("Shared axis: halving-circle phase theta = k / phi(" + portrait.p + "^" + portrait.B + ")", pad.l + pw, h - 5);
  }

  /* ---------------- 20. Phase 10 (Plot 3): Doob Quotient Phase Portrait ---------------- */

  function renderDoobPhasePortraitCanvas(canvas, pairData, colorMode) {
    var p = prepCanvas(canvas, 360);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var mode = colorMode === "mod9" ? "mod9" : "padic";
    var pad = { l: 54, r: 20, t: 46, b: 48 };
    var gap = 42;
    var panelW = Math.floor((w - pad.l - pad.r - gap) / 2);
    var ph = h - pad.t - pad.b;

    var xPad = Math.max(0.15, (pairData.sharedXMax - pairData.sharedXMin) * 0.045);
    var yPad = Math.max(0.12, (pairData.sharedYMax - pairData.sharedYMin) * 0.06);
    var xMin = pairData.sharedXMin - xPad;
    var xMax = pairData.sharedXMax + xPad;
    var yMin = pairData.sharedYMin - yPad;
    var yMax = pairData.sharedYMax + yPad;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "Plot 3: Doob Quotient Phase Portrait  log2 q_B(y) vs. log2 h_{B-1}(y)  (p=" + pairData.p + ", B=" + pairData.B + ", N=" + pairData.left.nStates + ")",
      12, 18
    );

    /* Legend top-right */
    ctx.font = "9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "right";
    if (mode === "padic") {
      ctx.fillStyle = OI.orange; ctx.fillText("v_p>=3", w - 14, 18);
      ctx.fillStyle = OI.teal;   ctx.fillText("v_p=2", w - 58, 18);
      ctx.fillStyle = OI.sky;    ctx.fillText("v_p=1", w - 98, 18);
      ctx.fillStyle = tc.muted;  ctx.fillText("v_p(y-y*)=0", w - 138, 18);
    } else {
      ctx.fillStyle = OI.gold;   ctx.fillText(pairData.left.coldRes + " mod " + pairData.left.coldMod + " cold", w - 14, 18);
      ctx.fillStyle = OI.blue;   ctx.fillText("other mod " + (pairData.p === 3 ? "9" : "5"), w - 102, 18);
    }

    var vpColors = [
      tc.isLight ? "rgba(100,116,139,0.28)" : "rgba(148,163,184,0.26)",
      "rgba(86,180,233,0.58)",
      "rgba(0,158,115,0.78)",
      "rgba(213,94,0,0.92)"
    ];
    var modPalette = [
      "rgba(100,116,139,0.34)",
      "rgba(0,114,178,0.44)",
      "rgba(86,180,233,0.46)",
      "rgba(0,158,115,0.44)",
      "rgba(204,121,167,0.46)",
      "rgba(213,94,0,0.44)",
      "rgba(71,85,105,0.38)",
      "rgba(14,165,233,0.42)",
      "rgba(147,51,234,0.42)"
    ];

    function drawPanel(panel, x0) {
      function sx(xv) { return x0 + ((xv - xMin) / (xMax - xMin)) * panelW; }
      function sy(yv) { return pad.t + ph - ((yv - yMin) / (yMax - yMin)) * ph; }

      /* Grid */
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.8;
      var xStep = (xMax - xMin) > 8 ? 3 : ((xMax - xMin) > 4 ? 2 : 1);
      var gx0 = Math.ceil(xMin / xStep) * xStep;
      ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillStyle = tc.muted;
      for (var gx = gx0; gx <= xMax; gx += xStep) {
        var xPx = sx(gx);
        ctx.beginPath(); ctx.moveTo(xPx, pad.t); ctx.lineTo(xPx, pad.t + ph); ctx.stroke();
        ctx.textAlign = "center";
        ctx.fillText(gx.toFixed(0), xPx, pad.t + ph + 12);
      }
      var yStep = (yMax - yMin) > 4 ? 1 : 0.5;
      var gy0 = Math.ceil(yMin / yStep) * yStep;
      for (var gy = gy0; gy <= yMax; gy += yStep) {
        var yPx = sy(gy);
        ctx.beginPath(); ctx.moveTo(x0, yPx); ctx.lineTo(x0 + panelW, yPx); ctx.stroke();
        if (x0 === pad.l || Math.abs(gy - Math.round(gy)) < 1e-6) {
          ctx.textAlign = "right";
          ctx.fillText(gy.toFixed(yStep < 1 ? 1 : 0), x0 - 5, yPx + 3);
        }
      }

      /* Box border */
      ctx.strokeStyle = tc.border;
      ctx.lineWidth = 1;
      ctx.strokeRect(x0, pad.t, panelW, ph);

      /* Reference lines: q = 1 (log2 q = 0) and DE-0480 power-damping -0.20 * log2 h */
      if (0 >= yMin && 0 <= yMax) {
        ctx.save();
        ctx.setLineDash([4, 3]);
        ctx.strokeStyle = tc.muted;
        ctx.lineWidth = 1;
        ctx.beginPath(); ctx.moveTo(x0, sy(0)); ctx.lineTo(x0 + panelW, sy(0)); ctx.stroke();
        ctx.restore();
      }
      ctx.save();
      ctx.setLineDash([6, 4]);
      ctx.strokeStyle = OI.purple;
      ctx.lineWidth = 1.25;
      ctx.beginPath();
      var pdX0 = xMin, pdY0 = -0.20 * pdX0;
      var pdX1 = xMax, pdY1 = -0.20 * pdX1;
      ctx.moveTo(sx(pdX0), Math.max(pad.t, Math.min(pad.t + ph, sy(pdY0))));
      ctx.lineTo(sx(pdX1), Math.max(pad.t, Math.min(pad.t + ph, sy(pdY1))));
      ctx.stroke();
      ctx.restore();

      /* Scatter points: draw bulk first, then rare highlighted classes on top */
      var n = panel.nStates;
      var ptR = n > 6000 ? 1.3 : (n > 2000 ? 1.65 : 2.1);
      for (var pass = 0; pass < 2; pass += 1) {
        for (var i = 0; i < n; i += 1) {
          var isHi = mode === "padic" ? (panel.vpPole[i] >= 2) : (panel.isCold[i] === 1);
          if ((pass === 0 && isHi) || (pass === 1 && !isHi)) continue;
          var px = sx(panel.log2H[i]);
          var py = sy(panel.log2Q[i]);
          if (mode === "padic") {
            ctx.fillStyle = vpColors[panel.vpPole[i]];
          } else {
            ctx.fillStyle = isHi ? "rgba(230,159,0,0.82)" : modPalette[panel.modClass[i] % modPalette.length];
          }
          ctx.fillRect(px - ptR * 0.5, py - ptR * 0.5, ptR * 1.4, ptR * 1.4);
        }
      }

      /* Binned IQR ribbon + median curve */
      var bins = panel.bins;
      if (bins.length >= 2) {
        ctx.fillStyle = tc.isLight ? "rgba(15,23,42,0.12)" : "rgba(248,250,252,0.14)";
        ctx.beginPath();
        for (var b1 = 0; b1 < bins.length; b1 += 1) {
          var bx1 = sx(bins[b1].logHMean), by1 = sy(bins[b1].q75);
          if (b1 === 0) ctx.moveTo(bx1, by1); else ctx.lineTo(bx1, by1);
        }
        for (var b2 = bins.length - 1; b2 >= 0; b2 -= 1) {
          ctx.lineTo(sx(bins[b2].logHMean), sy(bins[b2].q25));
        }
        ctx.closePath();
        ctx.fill();

        ctx.strokeStyle = tc.isLight ? "#0f172a" : "#f8fafc";
        ctx.lineWidth = 2;
        ctx.beginPath();
        for (var b3 = 0; b3 < bins.length; b3 += 1) {
          var bx3 = sx(bins[b3].logHMean), by3 = sy(bins[b3].logQMed);
          if (b3 === 0) ctx.moveTo(bx3, by3); else ctx.lineTo(bx3, by3);
        }
        ctx.stroke();
      }

      /* Kakutani pole marker y_* */
      var pxP = sx(panel.poleLog2H);
      var pyP = sy(panel.poleLog2Q);
      ctx.fillStyle = OI.orange;
      ctx.strokeStyle = tc.isLight ? "#0f172a" : "#ffffff";
      ctx.lineWidth = 1.4;
      ctx.beginPath();
      ctx.arc(pxP, pyP, 4.8, 0, Math.PI * 2);
      ctx.fill();
      ctx.stroke();
      ctx.font = "bold 8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = pxP > x0 + panelW - 56 ? "right" : "left";
      ctx.fillStyle = OI.orange;
      var pLblY = pyP > pad.t + 16 ? (pyP - 8) : (pyP + 12);
      ctx.fillText("y*=" + panel.yStarB, pxP + (pxP > x0 + panelW - 56 ? -7 : 7), pLblY);

      /* Panel header & quantitative fit badge */
      ctx.textAlign = "left";
      ctx.fillStyle = tc.text;
      ctx.font = "bold 10.2px ui-sans-serif, system-ui, sans-serif";
      ctx.fillText(panel.label, x0, pad.t - 15);
      ctx.fillStyle = tc.muted;
      ctx.font = "8.8px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText(
        "rho=" + panel.rhoB.toFixed(4) + "  q_max=" + panel.qMax.toFixed(2) +
        "  R^2=" + panel.olsR2.toFixed(2) + "  sigma_c=" + panel.condStdRms.toFixed(3) +
        " (" + (panel.cloudThicknessRatio * 100).toFixed(0) + "%)",
        x0, pad.t - 4
      );
    }

    drawPanel(pairData.left, pad.l);
    drawPanel(pairData.right, pad.l + panelW + gap);

    /* Shared axis labels & bottom legend */
    ctx.fillStyle = tc.muted;
    ctx.font = "9.5px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("log2 h_{B-1}(y)  (stationary linear density)", pad.l + (2 * panelW + gap) / 2, h - 20);

    ctx.save();
    ctx.translate(14, pad.t + ph / 2);
    ctx.rotate(-Math.PI / 2);
    ctx.fillText("log2 q_B(y) = log2(v_B / h_{B-1})", 0, 0);
    ctx.restore();

    ctx.textAlign = "left";
    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.purple;
    ctx.fillText("Purple dashed: DE-0480 global power damping (slope -0.20)", pad.l, h - 6);
    ctx.fillStyle = tc.text;
    ctx.textAlign = "right";
    ctx.fillText("Solid curve + ribbon: 12-bin median & IQR  |  Orange dot: Kakutani pole y_*", w - pad.r, h - 6);
  }

  /* ---------------- 21. Phase 10 (Plot 2): Dual Bellman Eigenmeasure Support & Scaling ---------------- */

  function renderDualEigenmeasureCanvas(canvas, dualPair, precomputedCurves) {
    var p = prepCanvas(canvas, 420);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var padL = 62, padR = 20;
    var fullW = w - padL - padR;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "Plot 2: Dual Bellman Eigenmeasure nu_B  (Panel A: Support at B=" + dualPair.B + "  |  Panel B: Scaling Curves)",
      12, 18
    );

    /* Panel A: two stacked aligned halving-circle strips */
    var stripH = 74;
    var strip1Y = 42;
    var strip2Y = strip1Y + stripH + 26;
    var yMinA = Math.max(-9.5, Math.min(dualPair.top.minLog10, dualPair.bottom.minLog10, dualPair.top.haarLog10 - 3.5));
    var yMaxA = Math.max(dualPair.top.maxLog10, dualPair.bottom.maxLog10) + 0.35;

    function drawSupportStrip(panel, y0) {
      function sy(lv) { return y0 + stripH - ((Math.max(yMinA, Math.min(yMaxA, lv)) - yMinA) / (yMaxA - yMinA)) * stripH; }
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.8;
      ctx.strokeRect(padL, y0, fullW, stripH);

      /* Haar uniform reference */
      var yHaar = sy(panel.haarLog10);
      ctx.save();
      ctx.setLineDash([4, 3]);
      ctx.strokeStyle = tc.muted;
      ctx.beginPath(); ctx.moveTo(padL, yHaar); ctx.lineTo(padL + fullW, yHaar); ctx.stroke();
      ctx.restore();

      /* Vertical Kakutani pole line */
      var xPole = padL + panel.poleThetaB * fullW;
      ctx.save();
      ctx.setLineDash([3, 3]);
      ctx.strokeStyle = OI.orange;
      ctx.lineWidth = 1.3;
      ctx.beginPath(); ctx.moveTo(xPole, y0); ctx.lineTo(xPole, y0 + stripH); ctx.stroke();
      ctx.restore();

      /* Profile binned to pixel width preserving max spike */
      var n = panel.nStates;
      var bins = Math.min(n, Math.max(160, Math.floor(fullW)));
      var bw = fullW / bins;
      ctx.strokeStyle = OI.blue;
      ctx.lineWidth = 1.25;
      ctx.beginPath();
      for (var bi = 0; bi < bins; bi += 1) {
        var i0 = Math.floor((bi / bins) * n);
        var i1 = Math.floor(((bi + 1) / bins) * n);
        if (i1 <= i0) i1 = i0 + 1;
        var mx = -99;
        for (var ii = i0; ii < i1; ii += 1) {
          if (panel.log10Nu[ii] > mx) mx = panel.log10Nu[ii];
        }
        var px = padL + (bi + 0.5) * bw;
        var py = sy(mx);
        if (bi === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
      }
      ctx.stroke();

      /* Gold dots on cold-trough residues (top peaks only if dense) */
      ctx.fillStyle = OI.gold;
      var stepCold = Math.max(1, Math.floor(n / 180));
      for (var k = 0; k < n; k += stepCold) {
        if (panel.isCold[k] === 1 && panel.log10Nu[k] >= panel.haarLog10 - 0.8) {
          ctx.beginPath();
          ctx.arc(padL + (k / n) * fullW, sy(panel.log10Nu[k]), 2.0, 0, Math.PI * 2);
          ctx.fill();
        }
      }

      /* Labels */
      ctx.fillStyle = tc.muted;
      ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText(yMaxA.toFixed(1), padL - 5, y0 + 8);
      ctx.fillText("Haar", padL - 5, Math.max(y0 + 16, Math.min(y0 + stripH - 10, yHaar + 3)));
      ctx.fillText(yMinA.toFixed(1), padL - 5, y0 + stripH);

      var ta = panel.topAtoms[0];
      ctx.textAlign = "left";
      ctx.fillStyle = tc.text;
      ctx.font = "bold 9.3px ui-sans-serif, system-ui, sans-serif";
      ctx.fillText(panel.label, padL, y0 - 5);
      ctx.textAlign = "right";
      ctx.fillStyle = tc.muted;
      ctx.font = "8.4px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText(
        "H_dim=" + panel.hDim.toFixed(3) + "  D2=" + panel.d2Dim.toFixed(3) +
        "  TV=" + panel.tvHaar.toFixed(3) + "  cold=" + (panel.massOnCold * 100).toFixed(1) + "%" +
        (ta ? ("  top=u" + ta.u + " (" + (ta.mass * 100).toFixed(1) + "%)") : ""),
        padL + fullW, y0 - 5
      );
    }

    drawSupportStrip(dualPair.top, strip1Y);
    drawSupportStrip(dualPair.bottom, strip2Y);

    /* Shared theta axis under Panel A */
    ctx.fillStyle = tc.muted;
    ctx.font = "8.3px ui-monospace, SFMono-Regular, Menlo, monospace";
    [0.0, 0.25, 0.5, 0.75, 1.0].forEach(function (th) {
      var tx = padL + th * fullW;
      ctx.textAlign = th === 0 ? "left" : (th === 1 ? "right" : "center");
      ctx.fillText(th === 0.5 ? "0.5 (-1)" : th.toFixed(2), tx, strip2Y + stripH + 11);
    });
    ctx.textAlign = "center";
    ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Halving-circle phase theta = k / phi(" + dualPair.p + "^" + dualPair.B + ")  |  log10 nu_B(y)  (orange dashed = Kakutani pole y_*)", padL + fullW / 2, strip2Y + stripH + 22);

    /* Panel B: Scaling Curves across B */
    var bTopY = strip2Y + stripH + 46;
    var bH = h - bTopY - 34;
    var bGap = 44;
    var bW = Math.floor((fullW - bGap) / 2);
    var curves = precomputedCurves || {};
    var series = [
      { key: "p3_a1", label: "p3_a1", col: OI.orange },
      { key: "p3_a150", label: "p3_a150", col: OI.purple },
      { key: "p5_twin", label: "p5_twin", col: OI.teal },
      { key: "p5_a085", label: "p5_a085", col: OI.blue },
      { key: "sb677", label: "SB#677", col: tc.muted }
    ];
    var bMin = 2, bMax = 13;
    function sxB(x0, bv) { return x0 + ((bv - bMin) / (bMax - bMin)) * bW; }

    /* Bottom-left: H_dim (solid) & D2 (dashed) */
    var lx = padL;
    function syD(dv) { return bTopY + bH - (Math.max(0, Math.min(1, dv)) / 1.0) * bH; }
    ctx.strokeStyle = tc.grid;
    ctx.lineWidth = 0.8;
    [0, 0.25, 0.5, 0.75, 1.0].forEach(function (dv) {
      var yy = syD(dv);
      ctx.beginPath(); ctx.moveTo(lx, yy); ctx.lineTo(lx + bW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right"; ctx.fillText(dv.toFixed(2), lx - 5, yy + 3);
    });
    ctx.strokeStyle = tc.border; ctx.strokeRect(lx, bTopY, bW, bH);
    ctx.textAlign = "left"; ctx.fillStyle = tc.text; ctx.font = "bold 9.3px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Panel B1: Shannon D_1 (solid) & Renyi-2 D_2 (dashed)", lx, bTopY - 6);

    series.forEach(function (sr) {
      var rows = curves[sr.key];
      if (!rows || !rows.length) return;
      ctx.strokeStyle = sr.col; ctx.lineWidth = 1.9;
      ctx.beginPath();
      rows.forEach(function (r, idx) {
        var xx = sxB(lx, r.B), yy = syD(r.hDim);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();

      if (sr.key !== "sb677") {
        ctx.save(); ctx.setLineDash([4, 3]); ctx.lineWidth = 1.35;
        ctx.beginPath();
        rows.forEach(function (r, idx) {
          var xx = sxB(lx, r.B), yy = syD(r.d2Dim);
          if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
        });
        ctx.stroke(); ctx.restore();
      }
    });

    /* Bottom-right: TV(nu_B, Haar) (DE-0385) */
    var rx = padL + bW + bGap;
    var tvLo = 0.65, tvHi = 1.01;
    function syT(tv) { return bTopY + bH - ((Math.max(tvLo, Math.min(tvHi, tv)) - tvLo) / (tvHi - tvLo)) * bH; }
    ctx.strokeStyle = tc.grid;
    [0.7, 0.8, 0.9, 1.0].forEach(function (tv) {
      var yy = syT(tv);
      ctx.beginPath(); ctx.moveTo(rx, yy); ctx.lineTo(rx + bW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right"; ctx.fillText(tv.toFixed(1), rx - 5, yy + 3);
    });
    ctx.strokeStyle = tc.border; ctx.strokeRect(rx, bTopY, bW, bH);
    ctx.textAlign = "left"; ctx.fillStyle = tc.text; ctx.font = "bold 9.3px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Panel B2: TV(nu_B, Haar)  [DE-0385 -> 1]", rx, bTopY - 6);

    series.forEach(function (sr) {
      var rows = curves[sr.key];
      if (!rows || !rows.length) return;
      ctx.strokeStyle = sr.col; ctx.lineWidth = sr.key === "sb677" ? 1.3 : 1.9;
      if (sr.key === "sb677") { ctx.save(); ctx.setLineDash([2, 3]); }
      ctx.beginPath();
      rows.forEach(function (r, idx) {
        var xx = sxB(rx, r.B), yy = syT(r.tvHaar);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      if (sr.key === "sb677") ctx.restore();
    });

    /* B-axis ticks & legend */
    [2, 4, 6, 8, 10, 12, 13].forEach(function (bv) {
      ctx.fillStyle = tc.muted; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(String(bv), sxB(lx, bv), bTopY + bH + 12);
      ctx.fillText(String(bv), sxB(rx, bv), bTopY + bH + 12);
    });
    var legX = padL;
    ctx.font = "bold 8.6px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    series.forEach(function (sr) {
      ctx.fillStyle = sr.col;
      ctx.fillText(sr.label, legX, h - 6);
      legX += 64;
    });
    ctx.textAlign = "right";
    ctx.fillStyle = tc.muted;
    ctx.font = "8.4px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Level B (p=3: B=4..13 | p=5: B=2..8 | eqErr < 2e-11)", w - padR, h - 6);
  }

  /* ---------------- 22. Phase 10 (Plot 1): Additive-Group Z/3^M Z Block-Product Fourier Spectrum ---------------- */

  function renderAdditiveBlockFourierCanvas(canvas, fftData) {
    var p = prepCanvas(canvas, 370);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 56, r: 22, t: 48, b: 48 };
    var gap = 46;
    var panelW = Math.floor((w - pad.l - pad.r - gap) / 2);
    var ph = h - pad.t - pad.b;
    var M = fftData.M;
    var L = fftData.L;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      "Plot 1: Additive-Group Z/3^" + M + "Z Block-Product Fourier Spectrum  (L=" + L + ", r=" + fftData.r + ", N=" + fftData.mod.toLocaleString() + ")",
      12, 18
    );

    var regimes = [
      { key: "p3_a1", name: "p3_a1 (Unfrozen)", col: OI.orange },
      { key: "p3_a150", name: "p3_a150 (#650-Subcrit)", col: OI.purple },
      { key: "sb677_zc", name: "SB #677 (Zero-Carry)", col: OI.teal }
    ];

    /* Top legend */
    var lxTop = w - pad.r;
    ctx.font = "bold 9px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "right";
    for (var li = regimes.length - 1; li >= 0; li -= 1) {
      ctx.fillStyle = regimes[li].col;
      ctx.fillText(regimes[li].name, lxTop, 18);
      lxTop -= regimes[li].name.length * 5.6 + 18;
    }

    function sxT(x0, t) { return x0 + ((t - 1) / Math.max(1, M - 1)) * panelW; }

    /* Left Panel: Single-block max (solid) & RMS (dashed) */
    var lx = pad.l;
    var y1Lo = -3.0, y1Hi = 0.05;
    function sy1(v) {
      var lv = Math.max(y1Lo, Math.min(y1Hi, Math.log10(Math.max(v, 1e-12))));
      return pad.t + ph - ((lv - y1Lo) / (y1Hi - y1Lo)) * ph;
    }
    ctx.strokeStyle = tc.grid; ctx.lineWidth = 0.8;
    [0, -0.5, -1, -1.5, -2, -2.5, -3].forEach(function (lv) {
      var yy = pad.t + ph - ((lv - y1Lo) / (y1Hi - y1Lo)) * ph;
      ctx.beginPath(); ctx.moveTo(lx, yy); ctx.lineTo(lx + panelW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right"; ctx.fillText("10^" + (lv === Math.round(lv) ? lv : lv.toFixed(1)), lx - 5, yy + 3);
    });
    ctx.strokeStyle = tc.border; ctx.strokeRect(lx, pad.t, panelW, ph);

    /* Vertical carry boundary t = L */
    var xCutL = sxT(lx, L);
    ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = tc.muted;
    ctx.beginPath(); ctx.moveTo(xCutL, pad.t); ctx.lineTo(xCutL, pad.t + ph); ctx.stroke();
    ctx.restore();
    ctx.fillStyle = tc.muted; ctx.font = "8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left"; ctx.fillText("carry t>L", xCutL + 3, pad.t + 11);

    regimes.forEach(function (rg) {
      var shells = fftData.regimes[rg.key].shells;
      ctx.strokeStyle = rg.col; ctx.lineWidth = 2.0;
      ctx.beginPath();
      shells.forEach(function (sh, idx) {
        var xx = sxT(lx, sh.t), yy = sy1(sh.singleMax);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      shells.forEach(function (sh) {
        ctx.fillStyle = rg.col;
        ctx.beginPath(); ctx.arc(sxT(lx, sh.t), sy1(sh.singleMax), 2.8, 0, Math.PI * 2); ctx.fill();
      });

      ctx.save(); ctx.setLineDash([4, 3]); ctx.lineWidth = 1.35;
      ctx.beginPath();
      shells.forEach(function (sh, idx) {
        var xx = sxT(lx, sh.t), yy = sy1(sh.singleRms);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke(); ctx.restore();
    });

    ctx.textAlign = "left"; ctx.fillStyle = tc.text; ctx.font = "bold 9.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Single-Block |hat(mu_block)(xi)|: max (solid), RMS (dashed)", lx, pad.t - 8);

    /* Right Panel: Multi-block product shell L^1 sum S_t */
    var rx = pad.l + panelW + gap;
    var sMaxAll = 10;
    var sMinAll = 0.2;
    regimes.forEach(function (rg) {
      fftData.regimes[rg.key].shells.forEach(function (sh) {
        if (sh.prodL1 > sMaxAll) sMaxAll = sh.prodL1;
        if (sh.prodL1 > 0 && sh.prodL1 < sMinAll) sMinAll = sh.prodL1;
      });
    });
    var y2Lo = Math.floor(Math.log10(Math.max(sMinAll, 0.05))) - 0.1;
    var y2Hi = Math.ceil(Math.log10(Math.max(sMaxAll, 10))) + 0.1;
    function sy2(v) {
      var lv = Math.max(y2Lo, Math.min(y2Hi, Math.log10(Math.max(v, 1e-12))));
      return pad.t + ph - ((lv - y2Lo) / (y2Hi - y2Lo)) * ph;
    }

    ctx.strokeStyle = tc.grid; ctx.lineWidth = 0.8;
    for (var lv2 = Math.ceil(y2Lo); lv2 <= Math.floor(y2Hi); lv2 += 1) {
      var yy2 = sy2(Math.pow(10, lv2));
      ctx.beginPath(); ctx.moveTo(rx, yy2); ctx.lineTo(rx + panelW, yy2); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right"; ctx.fillText("10^" + lv2, rx - 5, yy2 + 3);
    }
    ctx.strokeStyle = tc.border; ctx.strokeRect(rx, pad.t, panelW, ph);

    /* S_t = 1 threshold & carry boundary */
    if (0 >= y2Lo && 0 <= y2Hi) {
      var yOne = sy2(1);
      ctx.save(); ctx.setLineDash([5, 3]); ctx.strokeStyle = OI.blue; ctx.lineWidth = 1.25;
      ctx.beginPath(); ctx.moveTo(rx, yOne); ctx.lineTo(rx + panelW, yOne); ctx.stroke();
      ctx.restore();
      ctx.fillStyle = OI.blue; ctx.font = "8.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right"; ctx.fillText("S_t = 1 (Varju threshold)", rx + panelW - 6, yOne + 11);
    }
    var xCutR = sxT(rx, L);
    ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = tc.muted;
    ctx.beginPath(); ctx.moveTo(xCutR, pad.t); ctx.lineTo(xCutR, pad.t + ph); ctx.stroke();
    ctx.restore();

    regimes.forEach(function (rg) {
      var shells = fftData.regimes[rg.key].shells;
      ctx.strokeStyle = rg.col; ctx.lineWidth = 2.1;
      ctx.beginPath();
      shells.forEach(function (sh, idx) {
        var xx = sxT(rx, sh.t), yy = sy2(sh.prodL1);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      shells.forEach(function (sh) {
        ctx.fillStyle = rg.col;
        ctx.beginPath(); ctx.arc(sxT(rx, sh.t), sy2(sh.prodL1), 2.8, 0, Math.PI * 2); ctx.fill();
      });
    });

    /* Summary readout box in upper-left of right panel */
    var boxX = rx + 8, boxY = pad.t + 8, boxW = Math.min(204, panelW - 16), boxH = 49;
    ctx.fillStyle = tc.isLight ? "rgba(255,255,255,0.88)" : "rgba(15,23,42,0.84)";
    ctx.fillRect(boxX, boxY, boxW, boxH);
    ctx.strokeStyle = tc.border; ctx.lineWidth = 0.8; ctx.strokeRect(boxX, boxY, boxW, boxH);
    ctx.font = "8.1px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    regimes.forEach(function (rg, idx) {
      var rObj = fftData.regimes[rg.key];
      ctx.fillStyle = rg.col;
      ctx.fillText(
        rg.key.padEnd(8, " ") + " max=" + rObj.maxHi.toFixed(3) + "  L1=" + rObj.l1Hi.toFixed(0),
        boxX + 6, boxY + 14 + idx * 14
      );
    });

    ctx.textAlign = "left"; ctx.fillStyle = tc.text; ctx.font = "bold 9.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Multi-Block Product Shell L^1 Sum  S_t  (log10)", rx, pad.t - 8);

    /* X-axis ticks */
    ctx.fillStyle = tc.muted; ctx.font = "8.4px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "center";
    for (var tt = 1; tt <= M; tt += 1) {
      ctx.fillText(String(tt), sxT(lx, tt), pad.t + ph + 13);
      ctx.fillText(String(tt), sxT(rx, tt), pad.t + ph + 13);
    }
    ctx.font = "9.2px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Additive conductor shell t = M - v_3(xi)  (1..M)", pad.l + (2 * panelW + gap) / 2, h - 18);
    ctx.font = "8.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("High frequencies: t > L  (v_3(xi) < M - L)  |  Parseval err: " + fftData.maxParsevalErr.toExponential(1), pad.l, h - 5);
    ctx.textAlign = "right";
    ctx.fillText("alpha_step = 3^L * 2^(-Delta) mod 3^M  (zero-carry: 3^L)", w - pad.r, h - 5);
  }

  /* ---------------- 22. Phase 12: v1.73.0 Frontier Explorer (REQ-06/13/16/17) ---------------- */

  function renderV173FrontierCanvas(canvas, v173Data, viewKey) {
    var p = prepCanvas(canvas, 360);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 58, r: 24, t: 44, b: 48 };
    var gap = 52;
    var panelW = Math.floor((w - pad.l - pad.r - gap) / 2);
    var lx = pad.l;
    var rx = pad.l + panelW + gap;
    var ph = h - pad.t - pad.b;

    function drawBox(x0, title, yTicks, yFmt, xTicks, xFmt, xMap, yMap) {
      ctx.fillStyle = tc.isLight ? "rgba(15,23,42,0.025)" : "rgba(148,163,184,0.04)";
      ctx.fillRect(x0, pad.t, panelW, ph);
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.8;
      yTicks.forEach(function (tv) {
        var yy = yMap(tv);
        ctx.beginPath(); ctx.moveTo(x0, yy); ctx.lineTo(x0 + panelW, yy); ctx.stroke();
        ctx.fillStyle = tc.muted;
        ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "right";
        ctx.fillText(yFmt(tv), x0 - 6, yy + 3);
      });
      xTicks.forEach(function (xv) {
        var xx = xMap(xv);
        ctx.beginPath(); ctx.moveTo(xx, pad.t); ctx.lineTo(xx, pad.t + ph); ctx.stroke();
        ctx.fillStyle = tc.muted;
        ctx.font = "8.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(xFmt(xv), xx, pad.t + ph + 13);
      });
      ctx.strokeStyle = tc.border;
      ctx.lineWidth = 1;
      ctx.strokeRect(x0, pad.t, panelW, ph);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 10.2px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "left";
      ctx.fillText(title, x0, pad.t - 9);
    }

    function drawSeries(pts, xFn, yFn, col, dashed, radius) {
      ctx.save();
      ctx.strokeStyle = col;
      ctx.lineWidth = 2.0;
      if (dashed) ctx.setLineDash([5, 3]);
      ctx.beginPath();
      pts.forEach(function (pt, idx) {
        var xx = xFn(pt), yy = yFn(pt);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      ctx.restore();
      pts.forEach(function (pt) {
        ctx.fillStyle = col;
        ctx.beginPath();
        ctx.arc(xFn(pt), yFn(pt), radius || 2.8, 0, Math.PI * 2);
        ctx.fill();
      });
    }

    function drawLegend(x0, items) {
      ctx.font = "8.6px ui-sans-serif, system-ui, sans-serif";
      var cx = x0;
      var cy = pad.t + 14;
      items.forEach(function (it) {
        var tw = ctx.measureText(it.label).width + 20;
        if (cx + tw > x0 + panelW - 6) { cx = x0; cy += 13; }
        ctx.strokeStyle = it.col;
        ctx.lineWidth = 2;
        ctx.beginPath(); ctx.moveTo(cx + 6, cy - 3); ctx.lineTo(cx + 18, cy - 3); ctx.stroke();
        ctx.fillStyle = tc.text;
        ctx.textAlign = "left";
        ctx.fillText(it.label, cx + 21, cy);
        cx += tw + 8;
      });
    }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 12px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";

    if (viewKey === "v182" && v173Data.v182) {
      var v182 = v173Data.v182;
      ctx.fillText("v1.86.0 (SB #761 + PT #337): Odd-c Fixed-Barrier Records (PT #331-#337) & (1^A, 0^B)-Free Chernoff (#748)", 12, 18);

      var ptRows = v182.ptFixedBarrier;
      var yPt = function (logM) { return pad.t + ph - (logM / 4.75) * ph; };
      drawBox(lx, "PT #331-#337: Multiplier vs. Nashida r8 (log10)", [0, 1, 2, 3, 4], function (e) { return "10^" + e + "x"; }, [], String, function () { return lx; }, yPt);
      var ptSlot = panelW / ptRows.length;
      var ptBarW = Math.max(12, ptSlot * 0.62);
      ptRows.forEach(function (row, idx) {
        var bx = lx + idx * ptSlot + (ptSlot - ptBarW) / 2;
        var logVal = Math.max(0.08, Math.log10(row.mult));
        var by = yPt(logVal);
        var bh = (pad.t + ph) - by;
        ctx.fillStyle = idx === 0 ? "#64748B" : (idx <= 2 ? OI.blue : (idx === ptRows.length - 1 ? OI.gold : OI.teal));
        ctx.fillRect(bx, by, ptBarW, bh);
        ctx.fillStyle = tc.text;
        ctx.font = "bold 7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        var topTxt = idx === 0 ? "1x" : Math.round(row.mult) + "x";
        ctx.fillText(topTxt, bx + ptBarW / 2, Math.max(pad.t + 11, by - 4));
        ctx.fillStyle = tc.muted;
        ctx.font = "7.0px ui-sans-serif, system-ui, sans-serif";
        ctx.fillText(row.label.replace("PT ", ""), bx + ptBarW / 2, pad.t + ph + 12);
        ctx.fillText(row.c.toFixed(idx === 0 ? 6 : 4), bx + ptBarW / 2, pad.t + ph + 23);
      });

      var abRows = v182.abChernoff748;
      var yAb = function (val) { return pad.t + ph - (val / 1.08) * ph; };
      drawBox(rx, "SB #748: (1^A, 0^B)-Free Chernoff h_{A,B}(1/alpha)", [0.0, 0.25, 0.5, 0.75, 1.0], function (v) { return v.toFixed(2); }, [], String, function () { return rx; }, yAb);
      ctx.save(); ctx.setLineDash([5, 3]); ctx.strokeStyle = tc.text; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(rx, yAb(0.5)); ctx.lineTo(rx + panelW, yAb(0.5)); ctx.stroke(); ctx.restore();
      ctx.fillStyle = tc.text; ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText("1/2 sub-half cliff", rx + 5, yAb(0.5) - 4);
      var abSlot = panelW / abRows.length;
      var abBarW = Math.max(12, abSlot * 0.62);
      abRows.forEach(function (row, idx) {
        var bx = rx + idx * abSlot + (abSlot - abBarW) / 2;
        var by = yAb(row.h);
        var bh = (pad.t + ph) - by;
        ctx.fillStyle = row.subHalf ? OI.teal : OI.orange;
        ctx.fillRect(bx, by, abBarW, bh);
        ctx.fillStyle = tc.text;
        ctx.font = "bold 7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(row.h.toFixed(2), bx + abBarW / 2, Math.max(pad.t + 10, by - 4));
        ctx.fillStyle = tc.muted;
        ctx.font = "7.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.fillText(row.label, bx + abBarW / 2, pad.t + ph + 13);
      });
      ctx.fillStyle = tc.muted; ctx.font = "8.7px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("SB #761 adds h_min=2 (110)^M glide-epoch Wu floor (gamma=1.673), Christoffel minimax (303 < 357 @ (7,4)), & Regime-II-free midpoint lock", w / 2, h - 10);
      return;
    }

    if (viewKey === "req20" && v173Data.req20) {
      var r20 = v173Data.req20;
      ctx.fillText("REQ-20: Exact Forward Syracuse Markov Doeblin delta_M & sigma_2(M) (SB #710/#711, DE-0543/0544)", 12, 18);
      var x20 = function (m) { return lx + ((m - 2) / 13) * panelW; };
      var y20L = function (v) { return pad.t + ph - ((Math.log10(Math.max(4e-5, v)) + 4.4) / 3.95) * ph; };
      drawBox(lx, "Doeblin Minorisation delta_M (log10)", [-4, -3, -2, -1], function (e) { return "1e" + e; }, [2, 5, 9, 12, 15], String, x20, function (e) { return pad.t + ph - ((e + 4.4) / 3.95) * ph; });
      drawSeries(r20.p3_a1, function (d) { return x20(d[0]); }, function (d) { return y20L(d[1]); }, OI.teal, false, 2.5);
      drawSeries(r20.p3_a150, function (d) { return x20(d[0]); }, function (d) { return y20L(d[1]); }, OI.gold, false, 2.2);
      drawSeries(r20.p3_a2, function (d) { return x20(d[0]); }, function (d) { return y20L(d[1]); }, OI.orange, false, 2.2);
      drawSeries(r20.p5_twin, function (d) { return x20(d[0]); }, function (d) { return y20L(d[1]); }, OI.purple, true, 2.4);
      drawSeries(r20.p5_a1, function (d) { return x20(d[0]); }, function (d) { return y20L(d[1]); }, OI.sky, true, 2.2);
      drawLegend(lx, [{ label: "p3_a1 (0.150)", col: OI.teal }, { label: "p3_a150", col: OI.gold }, { label: "p3_a2", col: OI.orange }, { label: "p5_twin", col: OI.purple }, { label: "p5_a1", col: OI.sky }]);

      var x20R = function (m) { return rx + ((m - 2) / 13) * panelW; };
      var y20R = function (v) { return pad.t + ph - ((v - 0.15) / 1.04) * ph; };
      drawBox(rx, "Subdominant Singular Value sigma_2(M)", [0.2, 0.4, 0.6, 0.8, 1.0], function (v) { return v.toFixed(1); }, [2, 5, 9, 12, 15], String, x20R, y20R);
      drawSeries(r20.p3_a1, function (d) { return x20R(d[0]); }, function (d) { return y20R(d[2]); }, OI.teal, false, 2.6);
      drawSeries(r20.p3_a150, function (d) { return x20R(d[0]); }, function (d) { return y20R(d[2]); }, OI.gold, false, 2.2);
      drawSeries(r20.p3_a2, function (d) { return x20R(d[0]); }, function (d) { return y20R(d[2]); }, OI.orange, false, 2.2);
      drawSeries(r20.p5_twin, function (d) { return x20R(d[0]); }, function (d) { return y20R(d[2]); }, OI.purple, true, 2.4);
      drawSeries(r20.p5_a1, function (d) { return x20R(d[0]); }, function (d) { return y20R(d[2]); }, OI.sky, true, 2.2);
      drawLegend(rx, [{ label: "p3_a1 (0.258)", col: OI.teal }, { label: "p5_twin (0.586)", col: OI.purple }, { label: "p3_a2 (0.817)", col: OI.orange }, { label: "p5_a1 (0.897)", col: OI.sky }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.7px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Level M (exact forward pushforward Q_M^{M-1} to p=3 M=15, p=5 M=9; row/nu err <= 8.8e-14)", w / 2, h - 10);
      return;
    }

    if (viewKey === "sb707" && v173Data.sb707) {
      var s7 = v173Data.sb707;
      var sKeys = [
        { k: "p3_a1", lbl: "p3_a1" },
        { k: "p3_a150", lbl: "p3_a1.5" },
        { k: "p3_a2", lbl: "p3_a2" },
        { k: "p3_sb677_iid", lbl: "p3_#677" },
        { k: "p5_twin", lbl: "p5_twin" },
        { k: "p5_a1", lbl: "p5_a1" },
        { k: "p5_sb677_iid", lbl: "p5_#677" }
      ];
      ctx.fillText("SB #707/#708: Pole-Capped Fejer Discrepancy D_M & Rayleigh sqrt(pi)/2 Saturation (DE-0540)", 12, 18);
      var y7L = function (lv) { return pad.t + ph - (lv / 3.55) * ph; };
      drawBox(lx, "Raw D_M vs. 1/M-Capped D_M (log10)", [0, 1, 2, 3], function (e) { return "10^" + e; }, [], String, function () { return lx; }, y7L);
      var sSlot = panelW / sKeys.length;
      var sbW = Math.max(8, sSlot * 0.31);
      sKeys.forEach(function (it, idx) {
        var rec = s7.regimes[it.k];
        var gx = lx + idx * sSlot + sSlot * 0.14;
        var hRaw = (pad.t + ph) - y7L(Math.log10(Math.max(1, rec.rawD)));
        var hCap = (pad.t + ph) - y7L(Math.log10(Math.max(1, rec.capD)));
        ctx.fillStyle = OI.orange;
        ctx.fillRect(gx, pad.t + ph - hRaw, sbW, hRaw);
        ctx.fillStyle = OI.teal;
        ctx.fillRect(gx + sbW + 2, pad.t + ph - hCap, sbW, hCap);
        ctx.fillStyle = tc.muted;
        ctx.font = "7.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(it.lbl, gx + sbW + 1, pad.t + ph + 13);
      });
      drawLegend(lx, [{ label: "Raw D_M (p3_a1: 43.8)", col: OI.orange }, { label: "1/M-Capped D_M (1.30)", col: OI.teal }]);

      var y7R = function (v) { return pad.t + ph - ((v - 0.80) / 0.13) * ph; };
      drawBox(rx, "Top-Shell l^1 / CS Ratio vs. Rayleigh sqrt(pi)/2", [0.80, 0.84, 0.88, 0.92], function (v) { return v.toFixed(2); }, [], String, function () { return rx; }, y7R);
      ctx.save(); ctx.setLineDash([5, 3]); ctx.strokeStyle = tc.text; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(rx, y7R(s7.rayleigh)); ctx.lineTo(rx + panelW, y7R(s7.rayleigh)); ctx.stroke(); ctx.restore();
      ctx.fillStyle = tc.text; ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText("Rayleigh sqrt(pi)/2 = 0.8862", rx + 6, y7R(s7.rayleigh) - 5);
      sKeys.forEach(function (it, idx) {
        var rec = s7.regimes[it.k];
        var cx = rx + idx * sSlot + sSlot / 2;
        ctx.fillStyle = it.k.indexOf("sb677") >= 0 ? OI.purple : (it.k === "p3_a1" || it.k === "p5_twin" ? OI.teal : OI.orange);
        ctx.beginPath();
        ctx.arc(cx, y7R(rec.satTop), 4.8, 0, Math.PI * 2);
        ctx.fill();
        ctx.fillStyle = tc.text;
        ctx.font = "7.5px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText(rec.satTop.toFixed(3), cx, y7R(rec.satTop) + (rec.satTop > 0.883 ? -8 : 13));
        ctx.fillStyle = tc.muted;
        ctx.fillText(it.lbl, cx, pad.t + ph + 13);
      });
      ctx.fillStyle = tc.muted; ctx.font = "8.7px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Zero-crate radix-p Cooley-Tukey FFT (Parseval err <= 1.88e-12); all 6 Syracuse regimes + SB #677 pin onto sqrt(pi)/2", w / 2, h - 10);
      return;
    }

    if (viewKey === "req06") {
      var r06 = v173Data.req06;
      ctx.fillText("REQ-06: S = 2M + 2 & S = 2M + 3 Hole Turnover (M = 8..22, Mod-9 Phase Lock)", 12, 18);
      var xL = function (m) { return lx + ((m - 8) / 14) * panelW; };
      var yL = function (v) { return pad.t + ph - ((Math.log10(Math.max(10, v)) - 1.0) / 4.35) * ph; };
      drawBox(lx, "Hole Counts (log10) vs. Level M", [1, 2, 3, 4, 5], function (e) { return "1e" + e; }, [8, 12, 16, 19, 22], String, xL, function (e) { return pad.t + ph - ((e - 1.0) / 4.35) * ph; });
      var sH2 = r06.M.map(function (m, i) { return [m, r06.h2[i]]; });
      var sH3 = r06.M.map(function (m, i) { return [m, r06.h3[i]]; });
      var sExt = r06.extM.map(function (m, i) { return [m, r06.extH3[i]]; });
      drawSeries(sH2, function (d) { return xL(d[0]); }, function (d) { return yL(d[1]); }, OI.blue, false, 2.8);
      drawSeries(sH3, function (d) { return xL(d[0]); }, function (d) { return yL(d[1]); }, OI.orange, false, 3.0);
      drawSeries(sExt, function (d) { return xL(d[0]); }, function (d) { return yL(d[1]); }, OI.gold, true, 3.2);
      drawLegend(lx, [{ label: "S=2M+2 (M<=19)", col: OI.blue }, { label: "S=2M+3 (REQ-06)", col: OI.orange }, { label: "DE-0497 (M=19..22)", col: OI.gold }]);

      var xR = function (m) { return rx + ((m - 8) / 11) * panelW; };
      var yR = function (v) { return pad.t + ph - ((v - 0.8) / 1.8) * ph; };
      drawBox(rx, "Step Ratio h(M) / h(M-1) & S=2M+3 Peak (1,182)", [1.0, 1.5, 2.0, 2.5], function (v) { return v.toFixed(1) + "x"; }, [9, 12, 15, 17, 19], String, xR, yR);
      ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = OI.teal;
      ctx.beginPath(); ctx.moveTo(rx, yR(1.0)); ctx.lineTo(rx + panelW, yR(1.0)); ctx.stroke(); ctx.restore();
      var gH2 = [];
      var gH3 = [];
      for (var i0 = 1; i0 < r06.M.length; i0 += 1) {
        gH2.push([r06.M[i0], r06.h2[i0] / r06.h2[i0 - 1]]);
        gH3.push([r06.M[i0], r06.h3[i0] / r06.h3[i0 - 1]]);
      }
      drawSeries(gH2, function (d) { return xR(d[0]); }, function (d) { return yR(d[1]); }, OI.blue, false, 2.8);
      drawSeries(gH3, function (d) { return xR(d[0]); }, function (d) { return yR(d[1]); }, OI.orange, false, 2.8);
      drawLegend(rx, [{ label: "h2(M)/h2(M-1)", col: OI.blue }, { label: "h3(M)/h3(M-1)", col: OI.orange }, { label: "Turnover (1.0x)", col: OI.teal }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Level M (exact striped bitset; S=2M+3 locks 100% onto 2^{S-2} mod 9)", w / 2, h - 10);
      return;
    }

    if (viewKey === "req13") {
      var r13 = v173Data.req13;
      ctx.fillText("REQ-13: Exact Log-Space K = 5 / 12 vs. K = inf & DE-0524 Audit (p = 3, B = 3..14)", 12, 18);
      var x13L = function (b) { return lx + ((b - 3) / 11) * panelW; };
      var y13L = function (v) { return pad.t + ph - ((v - 0.5) / 6.1) * ph; };
      drawBox(lx, "p = 3: B (1 - rho_B) (K = 5 solid vs. K = inf dashed)", [1, 2, 3, 4, 5, 6], String, [3, 6, 9, 12, 14], String, x13L, y13L);
      drawSeries(r13.p3_K5_a1, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.teal, false, 2.6);
      drawSeries(r13.p3_inf_a1, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.teal, true, 2.2);
      drawSeries(r13.p3_K5_a1355, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.gold, false, 2.4);
      drawSeries(r13.p3_inf_a1355, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.gold, true, 2.0);
      drawSeries(r13.p3_K5_a2, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.orange, false, 2.4);
      drawSeries(r13.p3_inf_a2, function (d) { return x13L(d[0]); }, function (d) { return y13L(d[1]); }, OI.orange, true, 2.0);
      drawLegend(lx, [{ label: "a=1.0", col: OI.teal }, { label: "a=1.355 (KP)", col: OI.gold }, { label: "a=2.0", col: OI.orange }]);

      var x13R = function (b) { return rx + ((b - 3) / 9) * panelW; };
      var y13R = function (v) { return pad.t + ph - (v / 1.25) * ph; };
      drawBox(rx, "DE-0524 Audit: Global rho_lo vs. Bulk rho_hi (K = 4)", [0.0, 0.3, 0.6, 0.9, 1.2], function (v) { return v.toFixed(1); }, [3, 6, 9, 11, 12], String, x13R, y13R);
      drawSeries(r13.aud_p3_K4_a1, function (d) { return x13R(d[0]); }, function (d) { return y13R(d[2]); }, OI.blue, false, 2.6);
      drawSeries(r13.aud_p3_K4_a1, function (d) { return x13R(d[0]); }, function (d) { return y13R(d[3]); }, OI.sky, true, 2.5);
      drawSeries(r13.aud_p3_K4_a2, function (d) { return x13R(d[0]); }, function (d) { return y13R(d[2]); }, OI.orange, false, 2.6);
      drawSeries(r13.aud_p3_K4_a2, function (d) { return x13R(d[0]); }, function (d) { return y13R(d[3]); }, OI.purple, true, 2.5);
      drawLegend(rx, [{ label: "a=1 lo (0.200)", col: OI.blue }, { label: "a=1 hi", col: OI.sky }, { label: "a=2 lo (0.035)", col: OI.orange }, { label: "a=2 hi", col: OI.purple }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Precision B (log-space f64::NEG_INFINITY fix removes DE-0524 underflow jumps completely)", w / 2, h - 10);
      return;
    }

    if (viewKey === "req16") {
      var r16 = v173Data.req16;
      ctx.fillText("REQ-16: Doob Biorthogonal Measure pi, KS Entropy & E_pi[log S_{p,alpha}] Crossing", 12, 18);
      var x16L = function (b) { return lx + ((b - 3) / 10) * panelW; };
      var y16L = function (v) { return pad.t + ph - ((v + 1.0) / 1.18) * ph; };
      drawBox(lx, "p = 3: E_pi[log S_{3,a}] = D_KL + log rho_B (B = 3..13)", [-0.9, -0.6, -0.3, 0.0, 0.15], function (v) { return v.toFixed(2); }, [3, 6, 9, 11, 13], String, x16L, y16L);
      ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = tc.text;
      ctx.beginPath(); ctx.moveTo(lx, y16L(0)); ctx.lineTo(lx + panelW, y16L(0)); ctx.stroke(); ctx.restore();
      drawSeries(r16.p3_a1, function (d) { return x16L(d[0]); }, function (d) { return y16L(d[5]); }, OI.teal, false, 2.8);
      drawSeries(r16.p3_a1355, function (d) { return x16L(d[0]); }, function (d) { return y16L(d[5]); }, OI.gold, false, 2.4);
      drawSeries(r16.p3_a2, function (d) { return x16L(d[0]); }, function (d) { return y16L(d[5]); }, OI.orange, false, 2.4);
      drawLegend(lx, [{ label: "p3_a1 (+0.0396!)", col: OI.teal }, { label: "a=1.355 (KP)", col: OI.gold }, { label: "a=2.0", col: OI.orange }]);

      var y16R = function (v) { return pad.t + ph - ((v - 0.15) / 0.65) * ph; };
      var x16P5 = function (b) { return rx + ((b - 3) / 10) * panelW; };
      drawBox(rx, "KS Entropy Rate h_KS & Normalised H(pi) (p = 3, 5)", [0.2, 0.4, 0.6, 0.8], function (v) { return v.toFixed(1); }, [3, 6, 9, 11, 13], String, x16P5, y16R);
      drawSeries(r16.p3_a1, function (d) { return x16P5(d[0]); }, function (d) { return y16R(d[2]); }, OI.teal, false, 2.6);
      drawSeries(r16.p3_a1, function (d) { return x16P5(d[0]); }, function (d) { return y16R(d[1]); }, OI.blue, true, 2.2);
      drawSeries(r16.p3_a2, function (d) { return x16P5(d[0]); }, function (d) { return y16R(d[2]); }, OI.orange, false, 2.2);
      drawSeries(r16.p5_twin, function (d) { return x16P5(d[0]); }, function (d) { return y16R(d[2]); }, OI.purple, false, 2.8);
      drawLegend(rx, [{ label: "p3_a1 h_KS", col: OI.teal }, { label: "p3_a1 H(pi)", col: OI.blue }, { label: "p3_a2 h_KS", col: OI.orange }, { label: "p5_twin h_KS", col: OI.purple }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Precision B (only p3_a1 crosses E_pi[log S] > 0 at B = 10..13; dual_err <= 9.97e-9)", w / 2, h - 10);
      return;
    }

    if (viewKey === "req18") {
      var r18 = v173Data.req18;
      ctx.fillText("REQ-18: Deep Cold-Sublevel Spectrum f_M(g) & Branching b_cond (p = 3, M = 2..16)", 12, 18);
      var x18L = function (m) { return lx + ((m - 2) / 14) * panelW; };
      var y18L = function (v) { return pad.t + ph - (v / 1.02) * ph; };
      drawBox(lx, "f_M(g) = log N_M / (M log 3) (a1 solid, a2 dashed)", [0.0, 0.25, 0.5, 0.75, 1.0], function (v) { return v.toFixed(2); }, [2, 6, 10, 14, 16], String, x18L, y18L);
      drawSeries(r18.p3_a1.filter(function (d) { return d[2] !== null; }), function (d) { return x18L(d[0]); }, function (d) { return y18L(d[2]); }, OI.teal, false, 2.5);
      drawSeries(r18.p3_a1.filter(function (d) { return d[3] !== null; }), function (d) { return x18L(d[0]); }, function (d) { return y18L(d[3]); }, OI.sky, false, 2.5);
      drawSeries(r18.p3_a1.filter(function (d) { return d[4] !== null; }), function (d) { return x18L(d[0]); }, function (d) { return y18L(d[4]); }, OI.gold, false, 2.5);
      drawSeries(r18.p3_a2.filter(function (d) { return d[4] !== null; }), function (d) { return x18L(d[0]); }, function (d) { return y18L(d[4]); }, OI.orange, true, 2.1);
      drawLegend(lx, [{ label: "a1 g=1.10", col: OI.teal }, { label: "a1 g=1.15", col: OI.sky }, { label: "a1 g=1.20 (ext@14)", col: OI.gold }, { label: "a2 g=1.20", col: OI.orange }]);

      var x18R = function (m) { return rx + ((m - 3) / 13) * panelW; };
      var y18R = function (v) { return pad.t + ph - (v / 3.15) * ph; };
      drawBox(rx, "p3_a1: Cold-Tree Branching b_cond(M-1 -> M)", [0.0, 1.0, 2.0, 3.0], function (v) { return v.toFixed(1); }, [3, 6, 9, 12, 16], String, x18R, y18R);
      ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = OI.orange;
      ctx.beginPath(); ctx.moveTo(rx, y18R(1.0)); ctx.lineTo(rx + panelW, y18R(1.0)); ctx.stroke(); ctx.restore();
      drawSeries(r18.p3_a1.filter(function (d) { return d[5] !== null; }), function (d) { return x18R(d[0]); }, function (d) { return y18R(d[5]); }, OI.sky, false, 2.6);
      drawSeries(r18.p3_a1.filter(function (d) { return d[6] !== null; }), function (d) { return x18R(d[0]); }, function (d) { return y18R(d[6]); }, OI.gold, false, 2.6);
      drawLegend(rx, [{ label: "g=1.15 (0.985 @ M=16)", col: OI.sky }, { label: "g=1.20 (0 @ M=14)", col: OI.gold }, { label: "b_cond = 1.0", col: OI.orange }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Level M (exact streaming SB #682 entry band; DE-0536 companion, 14.3M states at M = 16)", w / 2, h - 10);
      return;
    }

    if (viewKey === "req19") {
      var r19 = v173Data.req19;
      ctx.fillText("REQ-19: Multi-Branch Decorrelation log kappa_{M,2}(q) & Moment Increment (DE-0538/0541)", 12, 18);
      var x19L = function (m) { return lx + ((m - 4) / 12) * panelW; };
      var y19L = function (v) { return pad.t + ph - ((v + 25.0) / 29.5) * ph; };
      drawBox(lx, "p3_a1: log kappa_{M,2}(q) (flat negative through M=16)", [-24, -18, -12, -6, 0], String, [4, 7, 10, 13, 16], String, x19L, y19L);
      ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = tc.text;
      ctx.beginPath(); ctx.moveTo(lx, y19L(0)); ctx.lineTo(lx + panelW, y19L(0)); ctx.stroke(); ctx.restore();
      drawSeries(r19.p3_a1, function (d) { return x19L(d[0]); }, function (d) { return y19L(d[1]); }, OI.sky, false, 2.3);
      drawSeries(r19.p3_a1, function (d) { return x19L(d[0]); }, function (d) { return y19L(d[2]); }, OI.teal, false, 2.4);
      drawSeries(r19.p3_a1, function (d) { return x19L(d[0]); }, function (d) { return y19L(d[3]); }, OI.gold, false, 2.3);
      drawSeries(r19.p3_a1, function (d) { return x19L(d[0]); }, function (d) { return y19L(d[4]); }, OI.purple, false, 2.3);
      drawSeries(r19.p3_a1, function (d) { return x19L(d[0]); }, function (d) { return y19L(d[5]); }, OI.orange, false, 2.5);
      drawLegend(lx, [{ label: "q=2", col: OI.sky }, { label: "q=4", col: OI.teal }, { label: "q=8", col: OI.gold }, { label: "q=16", col: OI.purple }, { label: "q=32 (-19.69)", col: OI.orange }]);

      var x19R = function (m) { return rx + ((m - 4) / 12) * panelW; };
      var y19R = function (v) { return pad.t + ph - (v / 19.0) * ph; };
      drawBox(rx, "Scaled Increment k * Delta log E[H_k^{-4}] (q = 4)", [0, 5, 10, 15], String, [4, 7, 10, 13, 16], String, x19R, y19R);
      drawSeries(r19.p3_a1, function (d) { return x19R(d[0]); }, function (d) { return y19R(d[6]); }, OI.teal, false, 2.7);
      drawSeries(r19.p5_twin, function (d) { return x19R(d[0]); }, function (d) { return y19R(d[6]); }, OI.purple, false, 2.6);
      drawSeries(r19.p3_a2, function (d) { return x19R(d[0]); }, function (d) { return y19R(d[6]); }, OI.orange, true, 2.3);
      drawLegend(rx, [{ label: "p3_a1 (0.69)", col: OI.teal }, { label: "p5_twin (2.70)", col: OI.purple }, { label: "p3_a2 (15.55)", col: OI.orange }]);
      ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Level M (exact A_Delta shift; flat kappa_{M,2}(q) yet DE-0541 retired due to alpha-blindness)", w / 2, h - 10);
      return;
    }

    /* Default: req17 Feynman-Kac beta_*(B) - 1 vs 1/B */
    var r17 = v173Data.req17;
    ctx.fillText("REQ-17: Feynman-Kac Zero-Crossing beta_*(B) - 1 vs. 1/B (Exact DE-0532 Parity)", 12, 18);
    var x17L = function (b) { return lx + ((1 / b) / 0.35) * panelW; };
    var y17L = function (bs) { return pad.t + ph - ((bs - 1) / 18.0) * ph; };
    drawBox(lx, "p = 3 (B = 3..13): beta_*(B) - 1 vs. 1/B", [0, 4, 8, 12, 16], String, [0.0, 0.1, 0.2, 0.3], function (v) { return v.toFixed(1); }, function (iv) { return lx + (iv / 0.35) * panelW; }, function (v) { return pad.t + ph - (v / 18.0) * ph; });
    drawSeries(r17.p3_a1, function (d) { return x17L(d[0]); }, function (d) { return y17L(d[1]); }, OI.teal, false, 2.8);
    drawSeries(r17.p3_a1355, function (d) { return x17L(d[0]); }, function (d) { return y17L(d[1]); }, OI.gold, false, 2.4);
    drawSeries(r17.p3_a150, function (d) { return x17L(d[0]); }, function (d) { return y17L(d[1]); }, OI.sky, false, 2.2);
    drawSeries(r17.p3_a2, function (d) { return x17L(d[0]); }, function (d) { return y17L(d[1]); }, OI.orange, false, 2.6);
    drawLegend(lx, [{ label: "a=1.0 (0.86)", col: OI.teal }, { label: "a=1.355 (1.84)", col: OI.gold }, { label: "a=1.50 (2.27)", col: OI.sky }, { label: "a=2.0 (3.78)", col: OI.orange }]);

    var x17R = function (b) { return rx + ((1 / b) / 0.35) * panelW; };
    var y17R = function (bs) { return pad.t + ph - ((bs - 1) / 14.5) * ph; };
    drawBox(rx, "p = 5 (B = 3..8): beta_*(B) - 1 vs. 1/B", [0, 3, 6, 9, 12], String, [0.0, 0.1, 0.2, 0.3], function (v) { return v.toFixed(1); }, function (iv) { return rx + (iv / 0.35) * panelW; }, function (v) { return pad.t + ph - (v / 14.5) * ph; });
    drawSeries(r17.p5_twin, function (d) { return x17R(d[0]); }, function (d) { return y17R(d[1]); }, OI.teal, false, 2.8);
    drawSeries(r17.p5_a0794, function (d) { return x17R(d[0]); }, function (d) { return y17R(d[1]); }, OI.gold, false, 2.4);
    drawSeries(r17.p5_a085, function (d) { return x17R(d[0]); }, function (d) { return y17R(d[1]); }, OI.sky, false, 2.2);
    drawSeries(r17.p5_a1, function (d) { return x17R(d[0]); }, function (d) { return y17R(d[1]); }, OI.orange, false, 2.6);
    drawLegend(rx, [{ label: "twin (3.03)", col: OI.teal }, { label: "0.794 (3.78)", col: OI.gold }, { label: "0.85 (4.06)", col: OI.sky }, { label: "1.00 (4.88)", col: OI.orange }]);

    ctx.fillStyle = tc.muted; ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
    ctx.fillText("1 / B (0 = infinite-precision limit; beta_*(inf) = 1 <=> Q1; exact CGF bound beta_* >= 1)", w / 2, h - 10);
  }

  /* ---------------- Phase 15: 2026 Research Landscape Quadrant ---------------- */

  function renderLandscapeQuadrantCanvas(canvas, landscapeData, filterMode) {
    var prep = prepCanvas(canvas, 340);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    var pad = { l: 96, r: 34, t: 36, b: 50 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;

    function sx(x) { return pad.l + (x / 3.7) * pw; }
    function sy(y) { return pad.t + ph - (y / 3.55) * ph; }

    ctx.fillStyle = tc.panel;
    ctx.fillRect(pad.l, pad.t, pw, ph);
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1;
    ctx.strokeRect(pad.l, pad.t, pw, ph);

    /* Quadrant divider lines */
    ctx.save();
    ctx.setLineDash([5, 4]);
    ctx.strokeStyle = tc.grid;
    ctx.beginPath();
    ctx.moveTo(sx(1.85), pad.t);
    ctx.lineTo(sx(1.85), pad.t + ph);
    ctx.moveTo(pad.l, sy(1.85));
    ctx.lineTo(pad.l + pw, sy(1.85));
    ctx.stroke();
    ctx.restore();

    /* Subtle quadrant titles */
    ctx.font = "bold 8.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "left";
    ctx.fillText("PROSE / BARRIER DISCOVERY", pad.l + 8, pad.t + 14);
    ctx.fillText("FINITE / LOCAL PROSE", pad.l + 8, pad.t + ph - 8);
    ctx.textAlign = "right";
    ctx.fillText("KERNEL-VERIFIED FRONTIER (GOAL)", pad.l + pw - 8, pad.t + 14);
    ctx.fillText("LEAN 4 FINITE / SPECIALISED", pad.l + pw - 8, pad.t + ph - 8);

    /* Axes tick labels */
    var xTicks = [
      { v: 0.55, l: "Prose + Python" },
      { v: 1.55, l: "Partial Certs" },
      { v: 2.55, l: "0-Axiom Lean 4" },
      { v: 3.35, l: "6-Kernel Comp." }
    ];
    ctx.font = "8.8px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "center";
    xTicks.forEach(function (t) {
      ctx.fillText(t.l, sx(t.v), pad.t + ph + 16);
      ctx.strokeStyle = tc.grid;
      ctx.beginPath();
      ctx.moveTo(sx(t.v), pad.t + ph);
      ctx.lineTo(sx(t.v), pad.t + ph + 4);
      ctx.stroke();
    });
    ctx.fillStyle = tc.text;
    ctx.font = "bold 9.5px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Formal Verification Depth (2026 Audit)", pad.l + pw / 2, h - 10);

    var yTicks = [
      { v: 0.78, l: "Finite-m" },
      { v: 1.72, l: "Wall 3 p-Adic" },
      { v: 2.45, l: "Wall 2 Density" },
      { v: 3.15, l: "Wall 1C Cycles" }
    ];
    ctx.font = "8.6px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "right";
    yTicks.forEach(function (t) {
      ctx.fillText(t.l, pad.l - 8, sy(t.v) + 3);
      ctx.strokeStyle = tc.grid;
      ctx.beginPath();
      ctx.moveTo(pad.l - 4, sy(t.v));
      ctx.lineTo(pad.l, sy(t.v));
      ctx.stroke();
    });

    /* Title & Legend */
    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("2026 Collatz Research Landscape: Formal Rigour vs. Problem Scope", 12, 19);

    var leg = [
      { lbl: "Our Corpus (Lean v4.36)", col: OI.blue },
      { lbl: "External Lean 4", col: OI.teal },
      { lbl: "External Prose (r/collatz)", col: OI.gold }
    ];
    var lx = w - 16;
    ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif";
    for (var li = leg.length - 1; li >= 0; li -= 1) {
      var tw = ctx.measureText(leg[li].lbl).width;
      lx -= tw;
      ctx.fillStyle = tc.text;
      ctx.textAlign = "left";
      ctx.fillText(leg[li].lbl, lx, 19);
      ctx.fillStyle = leg[li].col;
      ctx.beginPath();
      ctx.arc(lx - 8, 15.5, 4, 0, Math.PI * 2);
      ctx.fill();
      lx -= 24;
    }

    var labelOffsets = {
      ours: [-22, 4, "right"],
      eljaouhari: [-12, 22, "center"],
      banthia: [-16, -6, "right"],
      lau: [14, -4, "left"],
      nashida: [-14, 4, "right"],
      morris: [14, 10, "left"],
      tauber236: [0, -14, "center"],
      rs498: [16, -2, "left"],
      rs448: [14, 10, "left"],
      rs146: [14, 2, "left"],
      rs422: [13, 6, "left"],
      post235: [14, 4, "left"],
      rscloud: [0, -24, "center"]
    };

    var nodes = (landscapeData.rigourQuadrant || []).filter(function (nd) {
      return !filterMode || filterMode === "all" || nd.group === filterMode;
    });

    nodes.forEach(function (nd) {
      var col = nd.group === "ours" ? OI.blue : (nd.group === "lean_ext" ? OI.teal : OI.gold);
      var cx = sx(nd.x);
      var cy = sy(nd.y);
      ctx.fillStyle = col;
      ctx.globalAlpha = nd.id === "rscloud" ? 0.36 : 0.85;
      ctx.beginPath();
      ctx.arc(cx, cy, nd.r, 0, Math.PI * 2);
      ctx.fill();
      ctx.globalAlpha = 1.0;
      ctx.strokeStyle = tc.bg;
      ctx.lineWidth = nd.id === "ours" ? 2.2 : 1.3;
      ctx.stroke();

      var off = labelOffsets[nd.id] || [12, 4, "left"];
      ctx.fillStyle = nd.id === "ours" ? (tc.isLight ? "#0369a1" : "#7dd3fc") : tc.text;
      ctx.font = (nd.id === "ours" || nd.id === "eljaouhari" || nd.id === "rs498") ? "bold 8.8px ui-sans-serif, system-ui, sans-serif" : "8.1px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = off[2];
      ctx.fillText(nd.label, cx + off[0], cy + off[1]);
    });
  }

  /* ---------------- Phase 15: SB #748 (1^A, 0^B)-Free 6x6 Grid ---------------- */

  function renderABGrid748Canvas(canvas, abGridData) {
    var prep = prepCanvas(canvas, 275);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    var pad = { l: 58, r: 18, t: 38, b: 36 };
    var pw = w - pad.l - pad.r;
    var ph = h - pad.t - pad.b;
    var As = abGridData.As;
    var Bs = abGridData.Bs;
    var cellW = pw / Bs.length;
    var cellH = ph / As.length;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.2px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("SB #748: (1^A, 0^B)-Free Chernoff h_{A,B}(1/alpha) vs. 0.50 Cliff", 12, 20);

    As.forEach(function (A, ri) {
      var y = pad.t + ri * cellH;
      ctx.fillStyle = tc.text;
      ctx.font = "bold 9.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText("A=" + A, pad.l - 8, y + cellH / 2 + 3);

      Bs.forEach(function (B, ci) {
        var x = pad.l + ci * cellW;
        var subHalf = (A === 2) || (A === 3 && B >= 2);
        var key = A + "," + B;
        var val = abGridData.exactMap[key];

        ctx.fillStyle = subHalf
          ? (tc.isLight ? "rgba(0,158,115,0.22)" : "rgba(0,158,115,0.30)")
          : (tc.isLight ? "rgba(213,94,0,0.18)" : "rgba(213,94,0,0.28)");
        ctx.fillRect(x + 2, y + 2, cellW - 4, cellH - 4);
        ctx.strokeStyle = subHalf ? OI.teal : OI.orange;
        ctx.lineWidth = 1.0;
        ctx.strokeRect(x + 2, y + 2, cellW - 4, cellH - 4);

        ctx.textAlign = "center";
        ctx.fillStyle = tc.text;
        ctx.font = "bold 8.4px ui-monospace, SFMono-Regular, Menlo, monospace";
        if (A === 2) {
          ctx.fillText("Infeas.", x + cellW / 2, y + cellH / 2 + 1);
          ctx.fillStyle = tc.isLight ? "#047857" : "#5eead4";
          ctx.font = "7.0px ui-sans-serif, system-ui, sans-serif";
          ctx.fillText("(< 0.50)", x + cellW / 2, y + cellH / 2 + 11);
        } else {
          ctx.fillText(val !== undefined ? val.toFixed(A <= 4 ? 3 : 2) : "-", x + cellW / 2, y + cellH / 2 + 1);
          ctx.fillStyle = subHalf ? (tc.isLight ? "#047857" : "#5eead4") : (tc.isLight ? "#9a3412" : "#fdba74");
          ctx.font = "6.8px ui-sans-serif, system-ui, sans-serif";
          ctx.fillText(subHalf ? "EXCL." : "OPEN", x + cellW / 2, y + cellH / 2 + 11);
        }
      });
    });

    Bs.forEach(function (B, ci) {
      var x = pad.l + ci * cellW + cellW / 2;
      ctx.fillStyle = tc.text;
      ctx.font = "bold 9.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText("B=" + B, x, pad.t + ph + 15);
    });
    ctx.fillStyle = tc.muted;
    ctx.font = "8.2px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Max zero-run cap B (teal = 0-axiom excluded in Lean 4; orange = >= 0.50 open)", pad.l + pw / 2, h - 7);
  }

  /* ---------------- Phase 15: Wall 2 Fixed-Barrier Race & Positive-Density Tower ---------------- */

  function renderWall2RaceCanvas(canvas, landscapeData, scaleMode) {
    var prep = prepCanvas(canvas, 340);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    var race = landscapeData.fixedBarrierRace;
    var dens = landscapeData.posDensityRace;
    var isLinear = scaleMode === "linear";

    var splitX = Math.floor(w * 0.62);
    var lx = 138;
    var lw = Math.max(140, splitX - lx - 26);
    var pt = 48;
    var pb = 46;
    var ph = h - pt - pb;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      isLinear
        ? "Wall 2 Fixed-Barrier Exponent c' (LINEAR 0 -> 1.05 Cliff View)"
        : "Wall 2 Fixed-Barrier Exponent c' (LOG10 Scale: 3.5e-6 to 1.00)",
      12, 19
    );

    /* Left panel background */
    ctx.fillStyle = tc.panel;
    ctx.fillRect(lx, pt, lw, ph);
    ctx.strokeStyle = tc.border;
    ctx.strokeRect(lx, pt, lw, ph);

    function mapX(c) {
      if (isLinear) {
        return lx + (Math.min(1.06, Math.max(0, c)) / 1.06) * lw;
      }
      var lMin = -5.7;
      var lMax = 0.08;
      var lv = Math.log10(Math.max(1e-6, c));
      return lx + ((lv - lMin) / (lMax - lMin)) * lw;
    }

    /* Ticks */
    var xTicks = isLinear
      ? [{ v: 0.0, l: "0.0" }, { v: 0.25, l: "0.25" }, { v: 0.5, l: "0.50" }, { v: 0.75, l: "0.75" }, { v: 1.0, l: "1.00" }]
      : [{ v: 1e-5, l: "1e-5" }, { v: 1e-4, l: "1e-4" }, { v: 1e-3, l: "1e-3" }, { v: 0.01, l: "0.01" }, { v: 0.05, l: "0.05" }, { v: 0.2, l: "0.2" }, { v: 1.0, l: "1.0" }];
    ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace";
    xTicks.forEach(function (t) {
      var xx = mapX(t.v);
      ctx.strokeStyle = tc.grid;
      ctx.beginPath(); ctx.moveTo(xx, pt); ctx.lineTo(xx, pt + ph); ctx.stroke();
      ctx.fillStyle = tc.muted;
      ctx.textAlign = "center";
      ctx.fillText(t.l, xx, pt + ph + 13);
    });

    /* Structural markers: 1-win Cramer & Lundberg Cliff */
    var xCram = mapX(race.cramer1Win);
    ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = OI.teal; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(xCram, pt); ctx.lineTo(xCram, pt + ph); ctx.stroke(); ctx.restore();
    ctx.fillStyle = tc.isLight ? "#047857" : "#5eead4";
    ctx.font = "bold 7.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = isLinear ? "left" : "center";
    ctx.fillText("1-win Cramer", isLinear ? xCram + 3 : xCram, pt - 6);

    var xCliff = mapX(race.lundbergCliff);
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 3.0;
    ctx.beginPath(); ctx.moveTo(xCliff, pt); ctx.lineTo(xCliff, pt + ph); ctx.stroke();
    ctx.fillStyle = tc.isLight ? "#9a3412" : "#fdba74";
    ctx.textAlign = "right";
    ctx.fillText("LUNDBERG c'=1", xCliff - 4, pt - 6);

    var combined = []
      .concat(race.lean.map(function (r) { return { label: r.label, c: r.c, kind: "lean", note: r.note }; }))
      .concat(race.prose.map(function (r) { return { label: r.label, c: r.c, kind: "prose", note: r.note }; }));
    var rowH = ph / combined.length;
    var barH = Math.max(12, rowH * 0.62);

    combined.forEach(function (item, idx) {
      var yc = pt + idx * rowH + (rowH - barH) / 2;
      var xEnd = mapX(item.c);
      var bw = Math.max(3, xEnd - lx);
      ctx.fillStyle = item.kind === "lean" ? (idx === 4 ? OI.teal : OI.blue) : OI.gold;
      ctx.fillRect(lx, yc, bw, barH);

      ctx.fillStyle = tc.text;
      ctx.font = (idx === 4 || idx === 8) ? "bold 8.0px ui-sans-serif, system-ui, sans-serif" : "7.8px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "right";
      ctx.fillText(item.label, lx - 6, yc + barH / 2 + 2.8);

      ctx.textAlign = "left";
      ctx.font = "bold 7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
      var valLbl = item.c < 0.001 ? item.c.toExponential(2) : item.c.toFixed(5);
      var lblX = Math.min(lx + lw - 46, xEnd + 4);
      if (isLinear && xEnd + 48 > xCliff - 4) lblX = xEnd + 4;
      ctx.fillText(valLbl, lblX, yc + barH / 2 + 2.8);
    });

    /* Subtle legend beneath left panel */
    ctx.fillStyle = OI.blue; ctx.fillRect(lx, h - 20, 9, 8);
    ctx.fillStyle = tc.muted; ctx.font = "7.8px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "left";
    ctx.fillText("Lean 4 (0 axioms)", lx + 12, h - 13);
    ctx.fillStyle = OI.teal; ctx.fillRect(lx + 100, h - 20, 9, 8);
    ctx.fillStyle = tc.muted;
    ctx.fillText("PT #335-#337 (W108)", lx + 112, h - 13);
    ctx.fillStyle = OI.gold; ctx.fillRect(lx + 210, h - 20, 9, 8);
    ctx.fillStyle = tc.muted;
    ctx.fillText("Prose (unformalised)", lx + 222, h - 13);

    /* Right panel: Positive-Density Compression Tower */
    var rx = splitX + 18;
    var rw = w - rx - 16;
    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.0px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("2026 Pos.-Density Tower", rx, 19);

    ctx.fillStyle = tc.panel;
    ctx.fillRect(rx, pt, rw, ph);
    ctx.strokeStyle = tc.border;
    ctx.strokeRect(rx, pt, rw, ph);

    ctx.fillStyle = tc.muted;
    ctx.font = "7.8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("Tower-height compression (smaller = stronger bound)", rx + rw / 2, pt - 6);

    var dRowH = ph / dens.length;
    var dBarH = Math.max(18, dRowH * 0.56);
    dens.forEach(function (d, idx) {
      var yc = pt + idx * dRowH + (dRowH - dBarH) / 2;
      var frac = d.towerDepth / 4.2;
      var bw = Math.max(24, frac * (rw - 24));
      ctx.fillStyle = idx === dens.length - 1 ? OI.teal : (idx >= 3 ? OI.blue : OI.purple);
      ctx.globalAlpha = 0.85;
      ctx.fillRect(rx + 12, yc, bw, dBarH);
      ctx.globalAlpha = 1.0;

      ctx.fillStyle = tc.text;
      ctx.font = "bold 8.1px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "left";
      ctx.fillText(d.label + "  [" + d.badge + "]", rx + 14, yc - 3);
      ctx.fillStyle = "#ffffff";
      ctx.font = "bold 7.9px ui-monospace, SFMono-Regular, Menlo, monospace";
      if (bw > 95) {
        ctx.fillText(d.expr, rx + 17, yc + dBarH / 2 + 3);
      } else {
        ctx.fillStyle = tc.text;
        ctx.fillText(d.expr, rx + 16 + bw, yc + dBarH / 2 + 3);
      }
    });
    ctx.fillStyle = tc.muted;
    ctx.font = "7.7px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("Linear c_0 X/a alone cannot bound cycles without c' > 1", rx + rw / 2, h - 13);
  }

  /* ---------------- Phase 15: Wall 3 Closure Story, DE-0664 & SB #731 Trichotomy ---------------- */

  function renderWall3ClosureCanvas(canvas, landscapeData) {
    var prep = prepCanvas(canvas, 350);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    var wc = landscapeData.wall3Closure;
    var gap = 22;
    var marginL = 16;
    var marginR = 14;
    var panelW = (w - marginL - marginR - gap * 2) / 3;
    var pt = 48;
    var pb = 54;
    var ph = h - pt - pb;

    var p1x = marginL;
    var p2x = p1x + panelW + gap;
    var p3x = p2x + panelW + gap;

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("Wall 3 Closure (p=3, a=1), DE-0664 Blow-Up at a != 1, & SB #731 Odd-Prime Trichotomy", 12, 19);

    function drawPanelBox(x0, title) {
      ctx.fillStyle = tc.panel;
      ctx.fillRect(x0, pt, panelW, ph);
      ctx.strokeStyle = tc.border;
      ctx.strokeRect(x0, pt, panelW, ph);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 8.8px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "center";
      ctx.fillText(title, x0 + panelW / 2, pt - 7);
    }

    /* Panel 1: Krasikov-Lagarias Convergence Ladder */
    drawPanelBox(p1x, "1. p=3, a=1 KL Exponent -> 1.00");
    var kl = wc.klLadder;
    var y1 = function (v) { return pt + ph - ((v - 0.78) / 0.25) * ph; };
    [0.80, 0.85, 0.90, 0.95, 1.00].forEach(function (tv) {
      var yy = y1(tv);
      ctx.strokeStyle = tc.grid;
      ctx.beginPath(); ctx.moveTo(p1x, yy); ctx.lineTo(p1x + panelW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "7.2px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText(tv.toFixed(2), p1x + 3, yy - 2);
    });
    var klSlot = (panelW - 34) / kl.length;
    var klBw = Math.max(16, klSlot * 0.62);
    kl.forEach(function (it, idx) {
      var bx = p1x + 30 + idx * klSlot + (klSlot - klBw) / 2;
      var by = y1(it.val);
      var bh = (pt + ph) - by;
      ctx.fillStyle = it.kind === "closed" ? OI.teal : (it.kind === "ours" ? OI.blue : (it.kind === "lean" ? OI.sky : "#64748B"));
      ctx.fillRect(bx, by, klBw, bh);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 7.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(it.val.toFixed(3), bx + klBw / 2, Math.max(pt + 11, by - 3));
      ctx.fillStyle = tc.muted;
      ctx.font = "6.7px ui-sans-serif, system-ui, sans-serif";
      var shortLbl = it.label.replace("Krasikov-Lag. ", "KL ").replace("Our Bellman ", "Bell.").replace("El Jaouhari ", "EJ ");
      ctx.fillText(shortLbl, bx + klBw / 2, pt + ph + 13);
    });
    ctx.fillStyle = tc.isLight ? "#047857" : "#5eead4";
    ctx.font = "bold 7.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("CLOSED Oct/Nov 2026 (Lean 4, kernel-audited)", p1x + panelW / 2, h - 13);

    /* Panel 2: DE-0664 Box-Packing Blow-Up Factor ((2^a - 1) 2^{(1-a) mu(a)}) */
    drawPanelBox(p2x, "2. DE-0664 Blow-Up Base at alpha != 1");
    var aMin = 0.50;
    var aMax = 1.40;
    var y2 = function (v) { return pt + ph - ((v - 0.94) / 0.36) * ph; };
    var x2 = function (a) { return p2x + 30 + ((a - aMin) / (aMax - aMin)) * (panelW - 40); };
    [1.00, 1.05, 1.10, 1.15, 1.20, 1.25].forEach(function (tv) {
      var yy = y2(tv);
      ctx.strokeStyle = tv === 1.0 ? OI.teal : tc.grid;
      ctx.lineWidth = tv === 1.0 ? 1.4 : 1.0;
      ctx.beginPath(); ctx.moveTo(p2x, yy); ctx.lineTo(p2x + panelW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "7.2px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText(tv.toFixed(2), p2x + 3, yy - 2);
    });
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 2.4;
    ctx.beginPath();
    var steps = 80;
    for (var si = 0; si <= steps; si += 1) {
      var a = aMin + (si / steps) * (aMax - aMin);
      var mu = Math.pow(2, a) / (Math.pow(2, a) - 1);
      var fVal = (Math.pow(2, a) - 1) * Math.pow(2, (1 - a) * mu);
      var px = x2(a);
      var py = Math.max(pt + 2, Math.min(pt + ph - 2, y2(fVal)));
      if (si === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    }
    ctx.stroke();

    /* Highlight a = 1.00 (1.000) & p5_twin (0.6509 -> 1.11017) */
    ctx.fillStyle = OI.teal;
    ctx.beginPath(); ctx.arc(x2(1.0), y2(1.0), 5.2, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = tc.text; ctx.font = "bold 7.4px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "center";
    ctx.fillText("a=1.00: 1.000", x2(1.0), y2(1.0) + 15);

    var aP5 = 0.650919;
    var muP5 = Math.pow(2, aP5) / (Math.pow(2, aP5) - 1);
    var fP5 = (Math.pow(2, aP5) - 1) * Math.pow(2, (1 - aP5) * muP5);
    ctx.fillStyle = OI.purple;
    ctx.beginPath(); ctx.arc(x2(aP5), y2(fP5), 5.2, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = tc.isLight ? "#86198f" : "#f0abfc";
    ctx.fillText("p5_twin: " + fP5.toFixed(3) + "^d", x2(aP5) + 12, y2(fP5) - 9);

    [0.5, 0.75, 1.0, 1.25].forEach(function (at) {
      ctx.fillStyle = tc.muted; ctx.font = "7.2px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "center";
      ctx.fillText(at.toFixed(2), x2(at), pt + ph + 13);
    });
    ctx.fillStyle = tc.muted; ctx.font = "7.4px ui-sans-serif, system-ui, sans-serif";
    ctx.fillText("Unique zero-blowup dip at a = 1 (Appendix D)", p2x + panelW / 2, h - 13);

    /* Panel 3: SB #731 3 + 2 sqrt(2) Odd-Prime q_*(p) Trichotomy */
    drawPanelBox(p3x, "3. SB #731: q_*(p) vs. L^2 Threshold (q = 2)");
    var qs = wc.oddPrimeQStar;
    var y3 = function (q) { return pt + ph - (Math.min(11.0, q) / 11.4) * ph; };
    [0, 2, 4, 6, 8, 10].forEach(function (qv) {
      var yy = y3(qv);
      ctx.strokeStyle = qv === 2 ? OI.orange : tc.grid;
      ctx.lineWidth = qv === 2 ? 1.5 : 1.0;
      ctx.beginPath(); ctx.moveTo(p3x, yy); ctx.lineTo(p3x + panelW, yy); ctx.stroke();
      ctx.fillStyle = tc.muted; ctx.font = "7.2px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText(String(qv), p3x + 4, yy - 2);
    });

    var qSlot = (panelW - 26) / qs.length;
    var qBw = Math.max(12, qSlot * 0.62);
    qs.forEach(function (it, idx) {
      var bx = p3x + 20 + idx * qSlot + (qSlot - qBw) / 2;
      var by = y3(it.qStar);
      var bh = (pt + ph) - by;
      ctx.fillStyle = it.subL2 ? OI.purple : (it.critical ? OI.teal : OI.blue);
      ctx.fillRect(bx, by, qBw, bh);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 7.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(it.qStar.toFixed(it.qStar < 3 ? 2 : 1), bx + qBw / 2, Math.max(pt + 11, by - 3));
      ctx.fillStyle = tc.muted;
      ctx.fillText("p=" + it.p, bx + qBw / 2, pt + ph + 13);
    });

    /* Redraw crisp L^2 threshold pill above bars so it is never occluded */
    ctx.save();
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.6;
    ctx.setLineDash([4, 3]);
    ctx.beginPath(); ctx.moveTo(p3x + 18, y3(2)); ctx.lineTo(p3x + panelW - 2, y3(2)); ctx.stroke();
    ctx.restore();
    var l2PillW = 74;
    ctx.fillStyle = tc.isLight ? "#fff7ed" : "#2b130a";
    ctx.fillRect(p3x + panelW - l2PillW - 6, y3(2) - 18, l2PillW, 14);
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 0.9;
    ctx.strokeRect(p3x + panelW - l2PillW - 6, y3(2) - 18, l2PillW, 14);
    ctx.fillStyle = tc.isLight ? "#9a3412" : "#fdba74";
    ctx.font = "bold 7.1px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("L^2 line (q = 2)", p3x + panelW - l2PillW / 2 - 6, y3(2) - 8.5);

    /* Wave 113 inset pill inside Panel 3 top-left */
    ctx.fillStyle = tc.isLight ? "rgba(204,121,167,0.16)" : "rgba(204,121,167,0.22)";
    ctx.fillRect(p3x + 22, pt + 8, Math.min(panelW - 30, 178), 32);
    ctx.strokeStyle = OI.purple;
    ctx.lineWidth = 0.9;
    ctx.strokeRect(p3x + 22, pt + 8, Math.min(panelW - 30, 178), 32);
    ctx.fillStyle = tc.text;
    ctx.font = "bold 7.1px ui-monospace, SFMono-Regular, Menlo, monospace";
    ctx.textAlign = "left";
    ctx.fillText("W113 p5_twin M=13: 976.56M", p3x + 26, pt + 21);
    ctx.fillText("min=2.21e-3 | .81->.86->.94", p3x + 26, pt + 33);

    ctx.fillStyle = tc.muted; ctx.font = "7.4px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "center";
    ctx.fillText("p = 5 unique below L^2 (p < 3 + 2 sqrt(2))", p3x + panelW / 2, h - 13);
  }

  /* ---------------- Phase 16: Wall 1C Deep Figures Interactive Explorer ---------------- */

  function renderWall1CDeepFiguresCanvas(canvas, figData, viewKey, liveCheck) {
    var prep = prepCanvas(canvas, 375);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    var gap = 46;
    var pad = { l: 58, r: 22, t: 46, b: 48 };
    var panelW = (w - pad.l - pad.r - gap) / 2;
    var ph = h - pad.t - pad.b;
    var lx = pad.l;
    var rx = pad.l + panelW + gap;

    function drawBox(x0, title, yTicks, yFmt, xTicks, xFmt, xFn, yFn) {
      ctx.fillStyle = tc.panel;
      ctx.fillRect(x0, pad.t, panelW, ph);
      ctx.strokeStyle = tc.border;
      ctx.lineWidth = 1;
      ctx.strokeRect(x0, pad.t, panelW, ph);
      ctx.fillStyle = tc.text;
      ctx.font = "bold 9.8px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "center";
      ctx.fillText(title, x0 + panelW / 2, pad.t - 8);
      ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      yTicks.forEach(function (tv) {
        var yy = yFn(tv);
        if (yy < pad.t - 2 || yy > pad.t + ph + 2) return;
        ctx.strokeStyle = tc.grid;
        ctx.beginPath(); ctx.moveTo(x0, yy); ctx.lineTo(x0 + panelW, yy); ctx.stroke();
        ctx.fillStyle = tc.muted; ctx.textAlign = "right";
        ctx.fillText(yFmt(tv), x0 - 6, yy + 3);
      });
      xTicks.forEach(function (tx) {
        var xx = xFn(tx);
        if (xx < x0 - 2 || xx > x0 + panelW + 2) return;
        ctx.strokeStyle = tc.grid;
        ctx.beginPath(); ctx.moveTo(xx, pad.t); ctx.lineTo(xx, pad.t + ph); ctx.stroke();
        ctx.fillStyle = tc.muted; ctx.textAlign = "center";
        ctx.fillText(xFmt(tx), xx, pad.t + ph + 14);
      });
    }

    function drawLine(pts, xFn, yFn, col, dashed, lw, radius) {
      ctx.save();
      ctx.strokeStyle = col;
      ctx.lineWidth = lw || 2.1;
      if (dashed) ctx.setLineDash([5, 3]);
      ctx.beginPath();
      pts.forEach(function (pt, idx) {
        var xx = xFn(pt), yy = yFn(pt);
        if (idx === 0) ctx.moveTo(xx, yy); else ctx.lineTo(xx, yy);
      });
      ctx.stroke();
      ctx.restore();
      if (radius > 0) {
        pts.forEach(function (pt) {
          ctx.fillStyle = col;
          ctx.beginPath();
          ctx.arc(xFn(pt), yFn(pt), radius, 0, Math.PI * 2);
          ctx.fill();
        });
      }
    }

    function drawLegend(x0, items, topOffset) {
      ctx.font = "8.0px ui-sans-serif, system-ui, sans-serif";
      var cx = x0 + 6;
      var cy = pad.t + (topOffset || 13);
      items.forEach(function (it) {
        var tw = ctx.measureText(it.label).width + 20;
        if (cx + tw > x0 + panelW - 4) { cx = x0 + 6; cy += 12; }
        ctx.strokeStyle = it.col;
        ctx.lineWidth = 2.2;
        ctx.beginPath(); ctx.moveTo(cx, cy - 3); ctx.lineTo(cx + 12, cy - 3); ctx.stroke();
        ctx.fillStyle = tc.text;
        ctx.textAlign = "left";
        ctx.fillText(it.label, cx + 15, cy);
        cx += tw + 6;
      });
    }

    ctx.fillStyle = tc.text;
    ctx.font = "bold 11.8px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";

    if (viewKey === "fig2") {
      var f2 = figData.fig2;
      ctx.fillText("Wall 1C Fig 2: SB #761 h_min = 2 (110)^M Glide-Epoch Domination & Altitude Profiles", 12, 19);
      var x2L = function (m) { return lx + ((m - 1) / 7) * (panelW - 14) + 7; };
      var y2L = function (v) { return pad.t + ph - ((Math.log10(Math.max(0.8, v)) + 0.1) / 2.95) * ph; };
      drawBox(lx, "A. (110)^{11M}(10100)^M Counters (log10)", [0, 1, 2], function (e) { return "10^" + e; }, [1, 2, 4, 6, 8], function (m) { return "M=" + m; }, x2L, function (e) { return pad.t + ph - ((e + 0.1) / 2.95) * ph; });
      drawLine(f2.domRows, function (r) { return x2L(r.M); }, function (r) { return y2L(r.a2); }, "#94A3B8", true, 1.8, 2.4);
      drawLine(f2.domRows, function (r) { return x2L(r.M); }, function (r) { return y2L(r.sb); }, OI.sky, false, 2.0, 2.6);
      drawLine(f2.domRows, function (r) { return x2L(r.M); }, function (r) { return y2L(r.ar); }, OI.orange, false, 2.2, 2.8);
      drawLine(f2.domRows, function (r) { return x2L(r.M); }, function (r) { return y2L(r.wu); }, OI.purple, true, 2.0, 0);
      drawLine(f2.domRows, function (r) { return x2L(r.M); }, function (r) { return y2L(r.h2); }, OI.teal, false, 2.7, 3.4);
      drawLegend(lx, [{ label: "2*alt (52M)", col: "#94A3B8" }, { label: "superBlk", col: OI.sky }, { label: "ascRun (11M)", col: OI.orange }, { label: "Wu log L", col: OI.purple }, { label: "h2Glide=1", col: OI.teal }]);

      var x2R = function (t) { return rx + (t / 37) * panelW; };
      var y2R = function (v) { return pad.t + ph - ((v - 1.0) / 39.5) * ph; };
      drawBox(rx, "B. Shortcut Altitude log_2(x_t) (L = 38)", [5, 15, 25, 35], String, [0, 10, 20, 30, 37], String, x2R, y2R);
      var mkPts = function (arr) { return arr.map(function (v, idx) { return [idx, v]; }); };
      drawLine(mkPts(f2.sb752M1.y), function (p) { return x2R(p[0]); }, function (p) { return y2R(p[1]); }, OI.teal, false, 2.3, 0);
      drawLine(mkPts(f2.champ703.y), function (p) { return x2R(p[0]); }, function (p) { return y2R(p[1]); }, OI.blue, false, 2.2, 0);
      drawLine(mkPts(f2.foilNeg1At5.y), function (p) { return x2R(p[0]); }, function (p) { return y2R(p[1]); }, OI.orange, true, 2.1, 0);
      drawLegend(rx, [{ label: "SB#761 M=1 (h2=1, asc=11)", col: OI.teal }, { label: "3x+1@703 (h2=6)", col: OI.blue }, { label: "3x-1@5 (h2=1)", col: OI.orange }], 115);
      ctx.fillStyle = tc.muted; ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("gamma_H2 = (2/3)(log 3 / log 2)^2 = 1.673118 | h2GlideAscCount = 1 strictly under Wu log L cutoff", w / 2, h - 11);
      return;
    }

    if (viewKey === "fig3") {
      var f3 = figData.fig3;
      ctx.fillText("Wall 1C Fig 3: post/235 Gowers U^inf Ceiling & Zero-Axiom Cycle-Exclusion Frontier", 12, 19);
      var x3L = function (b) { return lx + ((b - 1) / 7) * (panelW - 14) + 7; };
      var y3L = function (v) { return pad.t + ph - ((v - 0.58) / 0.78) * ph; };
      drawBox(lx, "A. post/235 Multi-Window Ceiling (B = 1..8)", [0.6, 0.8, 1.0, 1.2], function (v) { return v.toFixed(1); }, [1, 2, 3, 4, 5, 6, 7, 8], function (b) { return "B=" + b; }, x3L, y3L);
      ctx.save(); ctx.setLineDash([5, 3]); ctx.strokeStyle = OI.teal; ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.moveTo(lx, y3L(1.0)); ctx.lineTo(lx + panelW, y3L(1.0)); ctx.stroke(); ctx.restore();
      ctx.save(); ctx.setLineDash([2, 3]); ctx.strokeStyle = "#94A3B8"; ctx.lineWidth = 1.2;
      ctx.beginPath(); ctx.moveTo(x3L(4), pad.t); ctx.lineTo(x3L(4), pad.t + ph); ctx.stroke(); ctx.restore();
      var mkB = function (vals) { return f3.bs.map(function (b, idx) { return [b, vals[idx]]; }); };
      drawLine(mkB(f3.holder), function (p) { return x3L(p[0]); }, function (p) { return y3L(p[1]); }, OI.gold, false, 2.3, 3.0);
      drawLine(mkB(f3.gowers), function (p) { return x3L(p[0]); }, function (p) { return y3L(p[1]); }, OI.orange, false, 2.4, 3.0);
      ctx.fillStyle = OI.gold; ctx.font = "bold 8.0px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
      ctx.fillText("0.8602", x3L(4) + 6, y3L(0.8602) - 5);
      ctx.fillStyle = OI.orange;
      ctx.fillText("0.8191", x3L(4) - 6, y3L(0.81906) + 18);
      ctx.fillStyle = tc.isLight ? "#fff7ed" : "#1f1410";
      ctx.fillRect(lx + panelW - 180, pad.t + 8, 172, 34);
      ctx.strokeStyle = OI.orange; ctx.lineWidth = 0.9;
      ctx.strokeRect(lx + panelW - 180, pad.t + 8, 172, 34);
      ctx.fillStyle = tc.text; ctx.font = "bold 7.2px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.fillText("4T_0110 = 3T_1001 + T_1010", lx + panelW - 174, pad.t + 21);
      ctx.fillText("= (9x+10)/4 | err = 0.0", lx + panelW - 174, pad.t + 34);
      drawLegend(lx, [{ label: "Holder (B_crit=3.851)", col: OI.gold }, { label: "U^inf (B_crit=3.899)", col: OI.orange }], ph - 12);

      var ef = f3.exclusionFrontier;
      drawBox(rx, "B. Infinite-m Exclusions vs. Bulk Entropy", [], String, [0.0, 0.25, 0.5, 0.75, 1.0], function (v) { return v.toFixed(2); }, function (v) { return rx + (v / 1.08) * panelW; }, function () { return pad.t; });
      var rowH = ph / ef.length;
      ef.forEach(function (it, idx) {
        var yc = pad.t + idx * rowH + rowH * 0.20;
        var bh = rowH * 0.60;
        var bw = (it.bitsPerStep / 1.08) * panelW;
        ctx.fillStyle = it.kind === "lean_inf" ? OI.teal : OI.orange;
        ctx.fillRect(rx + 2, yc, bw, bh);
        ctx.fillStyle = tc.text; ctx.font = "bold 7.6px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = "left";
        ctx.fillText(it.label + " (" + it.bitsPerStep.toFixed(4) + ")", rx + 6, yc + bh / 2 + 2.8);
      });
      ctx.fillStyle = tc.muted; ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Finite-m records: Tauber post/236 (Lean m <= 89 / 132) | Bonam (m <= 136) | Barina (2^71)", w / 2, h - 11);
      return;
    }

    if (viewKey === "fig4") {
      var f4 = figData.fig4;
      ctx.fillText("Wall 1C Fig 4: Target B Necklace Integrality & Carry-Epoch Phase Portrait", 12, 19);
      var x4L = function (v) { return lx + ((v - 2.0) / 45.0) * panelW; };
      var y4L = function (d) { return pad.t + ph - ((Math.log10(Math.max(5e-5, d)) + 4.3) / 4.75) * ph; };
      drawBox(lx, "A. Primitive Necklace min(frac, 1-frac)", [-4, -3, -2, -1], function (e) { return "1e" + e; }, [5, 15, 25, 35, 45], String, x4L, function (e) { return pad.t + ph - ((e + 4.3) / 4.75) * ph; });
      function scatterArr(arr, col, sz) {
        ctx.fillStyle = col;
        ctx.globalAlpha = 0.78;
        arr.forEach(function (pt) {
          var xx = x4L(pt[0]);
          var yy = y4L(pt[1]);
          if (xx < lx || xx > lx + panelW) return;
          ctx.beginPath(); ctx.arc(xx, yy, sz, 0, Math.PI * 2); ctx.fill();
        });
        ctx.globalAlpha = 1.0;
      }
      scatterArr(f4.c1, OI.blue, 2.5);
      scatterArr(f4.cm1, OI.orange, 2.5);
      scatterArr(f4.c5, OI.gold, 2.4);
      f4.fh.forEach(function (fh) {
        var xx = x4L(fh[0]);
        var yy = y4L(1.4e-4);
        ctx.fillStyle = OI.purple;
        ctx.beginPath(); ctx.arc(xx, yy, 5.2, 0, Math.PI * 2); ctx.fill();
        ctx.font = "bold 7.2px ui-monospace, SFMono-Regular, Menlo, monospace";
        ctx.textAlign = "center";
        ctx.fillText("c=" + fh[1] + "@" + fh[2], xx + (fh[2] === 17 ? -6 : (fh[2] === 19 ? 6 : 0)), yy + (fh[2] === 17 ? 13 : -9));
      });
      drawLegend(lx, [{ label: "3x+1 (13,8): 0 int", col: OI.blue }, { label: "3x-1 (11,7)", col: OI.orange }, { label: "3x+5 (13,8)", col: OI.gold }, { label: "Foil int", col: OI.purple }]);

      var x4R = function (c) { return rx + ((c - 0.28) / 0.50) * panelW; };
      var y4R = function (h2) { return pad.t + ph - ((h2 + 0.01) / 0.24) * ph; };
      drawBox(rx, "B. Carry-Active vs. h2GlideAscCount / L", [0.00, 0.05, 0.10, 0.15, 0.20], function (v) { return v.toFixed(2); }, [0.3, 0.4, 0.5, 0.6, 0.7], function (v) { return v.toFixed(1); }, x4R, y4R);
      ctx.fillStyle = tc.isLight ? "rgba(0,158,115,0.12)" : "rgba(0,158,115,0.18)";
      ctx.fillRect(rx, y4R(0.032), panelW, y4R(-0.01) - y4R(0.032));
      ctx.save(); ctx.setLineDash([4, 3]); ctx.strokeStyle = OI.orange; ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.moveTo(x4R(1 / 3), pad.t); ctx.lineTo(x4R(1 / 3), pad.t + ph); ctx.stroke(); ctx.restore();
      var gCols = { champ: OI.blue, foil1a: OI.orange, foil1c: OI.gold, foil2: OI.purple };
      var lOff = { "5x+1@13": [-6, 12, "right"], "5x+1@17": [6, -5, "left"], "3x+1@9663": [-6, 12, "right"], "3x+1@27": [6, -3, "left"] };
      f4.orbits.forEach(function (o) {
        var xx = x4R(o.carryDensity);
        var yy = y4R(o.h2Density);
        ctx.fillStyle = gCols[o.group] || OI.blue;
        ctx.beginPath(); ctx.arc(xx, yy, 4.6, 0, Math.PI * 2); ctx.fill();
        var off = lOff[o.label] || [6, -4, "left"];
        ctx.fillStyle = tc.text; ctx.font = "7.2px ui-monospace, SFMono-Regular, Menlo, monospace"; ctx.textAlign = off[2];
        ctx.fillText(o.label, xx + off[0], yy + off[1]);
      });
      ctx.fillStyle = tc.muted; ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
      ctx.fillText("Exact positive cycle hits: 3x-1@{5,17} & 3x+5@{19,23} | #563 floor = 1/3 | SB #761 low-epoch band shaded teal", w / 2, h - 11);
      return;
    }

    /* Default: fig1 SB #761 Christoffel Carry Supremum & Survivor Counting Cliff */
    var f1 = figData.fig1;
    ctx.fillText("Wall 1C Fig 1: SB #761 Christoffel Carry Supremum & Sparse Survivor Counting Cliff", 12, 19);
    var x1L = function (s) { return lx + ((s - 3.5) / 13.0) * panelW; };
    var y1L = function (r) { return pad.t + ph - ((r - 0.58) / 0.48) * ph; };
    drawBox(lx, "A. christoffelRhs / (floorAlpha / 3)", [0.6, 0.7, 0.8, 0.9, 1.0], function (v) { return v.toFixed(1); }, [4, 7, 10, 13, 16], String, x1L, y1L);
    ctx.save(); ctx.setLineDash([5, 3]); ctx.strokeStyle = OI.teal; ctx.lineWidth = 1.4;
    ctx.beginPath(); ctx.moveTo(lx, y1L(1.0)); ctx.lineTo(lx + panelW, y1L(1.0)); ctx.stroke(); ctx.restore();
    drawLine(f1.tightRows, function (r) { return x1L(r.S); }, function (r) { return y1L(r.r); }, OI.blue, false, 2.2, 3.6);
    if (liveCheck) {
      ctx.fillStyle = OI.gold;
      ctx.font = "bold 7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText("(7,4): 101/119", x1L(7), y1L(0.8487) + 15);
      ctx.fillStyle = OI.teal;
      ctx.fillText("(8,5): 319/319", x1L(8), y1L(1.0) - 9);
    }

    var x1R = function (s) { return rx + ((s - 8) / 477) * (panelW - 14) + 7; };
    var y1R = function (v) { return pad.t + ph - ((v + 10) / 515) * ph; };
    drawBox(rx, "B. Survivor Cliff (log_2 3 Convergents)", [0, 100, 200, 300, 400, 500], String, [8, 100, 200, 350, 485], String, x1R, y1R);
    drawLine(f1.cliffRows, function (r) { return x1R(r.S); }, function (r) { return y1R(r.lF); }, "#94A3B8", true, 1.3, 0);
    drawLine(f1.cliffRows, function (r) { return x1R(r.S); }, function (r) { return y1R(r.lS); }, OI.orange, false, 2.4, 3.0);
    drawLine(f1.cliffRows, function (r) { return x1R(r.S); }, function (r) { return y1R(r.lW); }, OI.teal, true, 1.9, 0);
    drawLine(f1.cliffRows, function (r) { return x1R(r.S); }, function (r) { return y1R(r.lX); }, OI.purple, false, 2.0, 3.0);
    drawLine(f1.cliffRows, function (r) { return x1R(r.S); }, function (r) { return y1R(r.l5); }, OI.blue, true, 1.6, 0);
    drawLegend(rx, [{ label: "2^S", col: "#94A3B8" }, { label: "E_{S,m} (~0.95S)", col: OI.orange }, { label: "Wu S^10", col: OI.teal }, { label: "X_hi", col: OI.purple }, { label: "#542", col: OI.blue }]);
    ctx.fillStyle = tc.muted; ctx.font = "8.5px ui-sans-serif, system-ui, sans-serif"; ctx.textAlign = "center";
    ctx.fillText("Exact BigInt Christoffel minimax supremum (SB #761) vs. 0.05004*S sparse survivor deficit (DE-0652..0663)", w / 2, h - 11);
  }

  /* ---------------- Phase 18: v1.86.0 Flagship Showcase Triptych ---------------- */

  function _drawPhase4Panel(ctx, box, showcase, tc, compact) {
    var x0 = box.x, y0 = box.y, bw = box.w, bh = box.h;
    var pl = compact ? 38 : 54;
    var pr = 14;
    var pt = 34;
    var pb = compact ? 48 : 50;
    var pw = Math.max(90, bw - pl - pr);
    var ph = Math.max(80, bh - pt - pb);
    var px0 = x0 + pl;
    var py0 = y0 + pt;

    var pMin = 2.0, pMax = 20.0;
    var aMin = 0.0, aMax = 2.22;
    function mx(pv) { return px0 + ((pv - pMin) / (pMax - pMin)) * pw; }
    function my(av) { return py0 + ph - ((av - aMin) / (aMax - aMin)) * ph; }

    ctx.fillStyle = tc.text;
    ctx.font = (compact ? "bold 9.6px" : "bold 11.4px") + " ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(compact ? "A. 4-Regime (p, alpha) Phase Diagram" : "Panel A: 4-Regime p-Adic Phase Diagram (SB #650, #731, #753, #758)", x0 + 6, y0 + 18);

    ctx.fillStyle = tc.panel;
    ctx.fillRect(px0, py0, pw, ph);

    var curves = showcase.phase4Curves;
    /* Shaded unfrozen region below alpha_KP(p) */
    ctx.save();
    ctx.beginPath();
    ctx.moveTo(mx(curves[0].p), my(0));
    curves.forEach(function (c) { ctx.lineTo(mx(c.p), my(c.alphaKP)); });
    ctx.lineTo(mx(curves[curves.length - 1].p), my(0));
    ctx.closePath();
    ctx.fillStyle = tc.isLight ? "rgba(0, 158, 115, 0.13)" : "rgba(0, 158, 115, 0.16)";
    ctx.fill();

    /* Shaded frozen region above alpha_KP(p) */
    ctx.beginPath();
    ctx.moveTo(mx(curves[0].p), my(aMax));
    curves.forEach(function (c) { ctx.lineTo(mx(c.p), my(c.alphaKP)); });
    ctx.lineTo(mx(curves[curves.length - 1].p), my(aMax));
    ctx.closePath();
    ctx.fillStyle = tc.isLight ? "rgba(213, 94, 0, 0.08)" : "rgba(213, 94, 0, 0.11)";
    ctx.fill();

    /* SB #731 3 + 2 sqrt(2) strip isolating p = 5 */
    var xCut = mx(3 + 2 * Math.sqrt(2));
    ctx.fillStyle = tc.isLight ? "rgba(204, 121, 167, 0.14)" : "rgba(204, 121, 167, 0.16)";
    ctx.fillRect(mx(3.9), py0, xCut - mx(3.9), ph);
    ctx.setLineDash([3, 3]);
    ctx.strokeStyle = OI.purple;
    ctx.lineWidth = 1.2;
    ctx.beginPath(); ctx.moveTo(xCut, py0); ctx.lineTo(xCut, py0 + ph); ctx.stroke();
    ctx.restore();

    /* Grid & ticks */
    [0.0, 0.5, 1.0, 1.5, 2.0].forEach(function (av) {
      var yy = my(av);
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.8;
      ctx.beginPath(); ctx.moveTo(px0, yy); ctx.lineTo(px0 + pw, yy); ctx.stroke();
      ctx.fillStyle = tc.muted;
      ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText(av.toFixed(1), px0 - 5, yy + 3);
    });
    [3, 5, 7, 11, 13, 17, 19].forEach(function (pv) {
      var xx = mx(pv);
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.7;
      ctx.beginPath(); ctx.moveTo(xx, py0); ctx.lineTo(xx, py0 + ph); ctx.stroke();
      ctx.fillStyle = tc.muted;
      ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(String(pv), xx, py0 + ph + 12);
    });
    ctx.strokeStyle = tc.border;
    ctx.lineWidth = 1.0;
    ctx.strokeRect(px0, py0, pw, ph);

    /* Phase boundary curves */
    function strokeCurve(key, col, width, dash) {
      ctx.save();
      ctx.strokeStyle = col;
      ctx.lineWidth = width;
      ctx.setLineDash(dash);
      ctx.beginPath();
      curves.forEach(function (c, i) {
        if (i === 0) ctx.moveTo(mx(c.p), my(c[key]));
        else ctx.lineTo(mx(c.p), my(c[key]));
      });
      ctx.stroke();
      ctx.restore();
    }
    strokeCurve("alphaKP", OI.orange, 2.2, []);
    strokeCurve("sStar", OI.blue, 1.8, [5, 3]);
    strokeCurve("alphaCrit", OI.teal, 1.6, [2, 3]);

    /* 4 regimes + 2 #650 controls */
    var offsets = {
      p3_a1: [8, 12, "left"],
      p5_twin: [8, -4, "left"],
      p3_a2: [8, 3, "left"],
      p5_a1: [8, -6, "left"],
      p3_a150: [8, 4, "left"],
      p5_a085: [8, 3, "left"]
    };
    showcase.fourRegimes.forEach(function (rg) {
      var rx = mx(rg.p);
      var ry = my(rg.alpha);
      var col = rg.phase === "unfrozen" ? (rg.id === "p5_twin" ? OI.purple : OI.teal) : (rg.phase === "frozen" ? OI.orange : OI.gold);
      ctx.fillStyle = col;
      ctx.beginPath();
      ctx.arc(rx, ry, rg.phase === "subcritical_650" ? 4.0 : 5.4, 0, Math.PI * 2);
      ctx.fill();
      ctx.strokeStyle = tc.isLight ? "#0f172a" : "#ffffff";
      ctx.lineWidth = 1.0;
      ctx.stroke();
      var off = offsets[rg.id] || [6, 3, "left"];
      ctx.fillStyle = tc.text;
      ctx.font = (rg.phase === "subcritical_650" ? "7.2px" : "bold 7.6px") + " ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = off[2];
      ctx.fillText(compact ? rg.id : rg.label, rx + off[0], ry + off[1]);
    });

    /* Cut-line label */
    ctx.fillStyle = tc.isLight ? "#86198f" : "#f0abfc";
    ctx.font = "bold 7.2px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("3+2sqrt(2) = 5.83", xCut + 4, py0 + 13);

    /* Phase region tags */
    ctx.fillStyle = tc.isLight ? "#9a3412" : "#fdba74";
    ctx.font = "bold 7.6px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "right";
    ctx.fillText("FROZEN (rho_* < 1)", px0 + pw - 7, py0 + 14);
    var ufLbl = compact ? "UNFROZEN" : "UNFROZEN (alpha < alpha_KP)";
    ctx.font = "bold 7.4px ui-sans-serif, system-ui, sans-serif";
    var ufW = ctx.measureText(ufLbl).width + 8;
    ctx.fillStyle = tc.isLight ? "rgba(255,255,255,0.88)" : "rgba(11,18,32,0.82)";
    ctx.fillRect(px0 + pw - ufW - 4, py0 + ph - 20, ufW, 13);
    ctx.fillStyle = tc.isLight ? "#047857" : "#5eead4";
    ctx.fillText(ufLbl, px0 + pw - 8, py0 + ph - 10.5);

    /* Legend strip */
    var ly = py0 + ph + 28;
    ctx.textAlign = "left";
    ctx.font = "7.5px ui-sans-serif, system-ui, sans-serif";
    ctx.strokeStyle = OI.orange; ctx.lineWidth = 2.0; ctx.beginPath(); ctx.moveTo(px0, ly); ctx.lineTo(px0 + 14, ly); ctx.stroke();
    ctx.fillStyle = tc.muted; ctx.fillText("alpha_KP", px0 + 17, ly + 3);
    ctx.save(); ctx.setLineDash([4, 2]); ctx.strokeStyle = OI.blue; ctx.lineWidth = 1.6; ctx.beginPath(); ctx.moveTo(px0 + 68, ly); ctx.lineTo(px0 + 82, ly); ctx.stroke(); ctx.restore();
    ctx.fillText("s_*(p)", px0 + 85, ly + 3);
    ctx.save(); ctx.setLineDash([2, 2]); ctx.strokeStyle = OI.teal; ctx.lineWidth = 1.6; ctx.beginPath(); ctx.moveTo(px0 + 124, ly); ctx.lineTo(px0 + 138, ly); ctx.stroke(); ctx.restore();
    ctx.fillText("log_2(p/(p-1))", px0 + 141, ly + 3);
    ctx.fillStyle = tc.muted;
    ctx.textAlign = "center";
    ctx.fillText("Odd prime p (SB #731, #753, #758)", px0 + pw / 2, y0 + bh - 6);
  }

  function _drawP5TwinPanel(ctx, box, showcase, tc, compact) {
    var x0 = box.x, y0 = box.y, bw = box.w, bh = box.h;
    var pf = showcase.p5TwinFrontier;
    var pl = compact ? 42 : 58;
    var pr = compact ? 36 : 48;
    var pt = 34;
    var pb = compact ? 48 : 50;
    var pw = Math.max(90, bw - pl - pr);
    var ph = Math.max(80, bh - pt - pb);
    var px0 = x0 + pl;
    var py0 = y0 + pt;

    function mx(m) { return px0 + ((m - 1) / 12) * pw; }
    function myL(v) {
      var lMin = -3.05, lMax = 0.05;
      return py0 + ph - ((Math.log10(Math.max(1e-4, v)) - lMin) / (lMax - lMin)) * ph;
    }
    function myR(r) { return py0 + ph - ((r - 0.18) / 0.98) * ph; }

    ctx.fillStyle = tc.text;
    ctx.font = (compact ? "bold 9.6px" : "bold 11.4px") + " ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(compact ? "B. p=5 p5_twin Frontier (M=1..13)" : "Panel B: Open p = 5 p5_twin Frontier (M = 1..13, 976.56M Units, SB #754/#755)", x0 + 6, y0 + 18);

    ctx.fillStyle = tc.panel;
    ctx.fillRect(px0, py0, pw, ph);

    /* Horizontal log grid */
    [0.001, 0.003, 0.01, 0.03, 0.1, 0.3, 1.0].forEach(function (v) {
      var yy = myL(v);
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.7;
      ctx.beginPath(); ctx.moveTo(px0, yy); ctx.lineTo(px0 + pw, yy); ctx.stroke();
      ctx.fillStyle = OI.purple;
      ctx.font = "7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "right";
      ctx.fillText(v < 0.01 ? v.toExponential(0) : String(v), px0 - 5, yy + 3);
    });
    /* Right ratio ticks */
    [0.3, 0.5, 0.7, 0.9, 1.0].forEach(function (rv) {
      var yy = myR(rv);
      ctx.fillStyle = OI.teal;
      ctx.font = "7.5px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "left";
      ctx.fillText(rv.toFixed(1), px0 + pw + 4, yy + 3);
    });
    /* M ticks */
    [1, 3, 5, 7, 9, 11, 13].forEach(function (mv) {
      var xx = mx(mv);
      ctx.fillStyle = tc.muted;
      ctx.font = "8.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(String(mv), xx, py0 + ph + 12);
    });
    ctx.strokeStyle = tc.border;
    ctx.strokeRect(px0, py0, pw, ph);

    /* Reference lines: ratio = 1.0, SB #762 floor = 0.632, & SB #755 floor = 0.316 */
    ctx.save();
    ctx.setLineDash([2, 3]);
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 1.0;
    ctx.beginPath(); ctx.moveTo(px0, myR(1.0)); ctx.lineTo(px0 + pw, myR(1.0)); ctx.stroke();
    if (pf.sb762Floor) {
      ctx.strokeStyle = OI.blue;
      ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.moveTo(px0, myR(pf.sb762Floor)); ctx.lineTo(px0 + pw, myR(pf.sb762Floor)); ctx.stroke();
    }
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.moveTo(px0, myR(pf.sb755Floor)); ctx.lineTo(px0 + pw, myR(pf.sb755Floor)); ctx.stroke();
    ctx.restore();
    if (pf.sb762Floor) {
      ctx.fillStyle = tc.isLight ? "#0369a1" : "#7dd3fc";
      ctx.font = "bold 7.1px ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "left";
      ctx.fillText("SB #762 B=6 floor: 0.632 (a_max < 9/7)", px0 + 5, myR(pf.sb762Floor) - 3);
    }
    ctx.fillStyle = tc.isLight ? "#9a3412" : "#fdba74";
    ctx.font = "bold 7.1px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText("SB #755 floor: 0.316", px0 + 5, myR(pf.sb755Floor) + 10);

    /* min H_M exact M=1..9 solid, M=9..13 dashed */
    ctx.strokeStyle = OI.purple;
    ctx.lineWidth = 2.0;
    ctx.beginPath();
    for (var i = 0; i < 9; i += 1) {
      if (i === 0) ctx.moveTo(mx(pf.ms[i]), myL(pf.minH[i]));
      else ctx.lineTo(mx(pf.ms[i]), myL(pf.minH[i]));
    }
    ctx.stroke();
    ctx.save();
    ctx.setLineDash([4, 3]);
    ctx.beginPath();
    for (var j = 8; j < 13; j += 1) {
      if (j === 8) ctx.moveTo(mx(pf.ms[j]), myL(pf.minH[j]));
      else ctx.lineTo(mx(pf.ms[j]), myL(pf.minH[j]));
    }
    ctx.stroke();
    ctx.restore();
    pf.ms.forEach(function (mv, idx) {
      ctx.fillStyle = idx < 9 ? OI.purple : tc.panel;
      ctx.beginPath();
      ctx.arc(mx(mv), myL(pf.minH[idx]), idx === 12 ? 4.4 : 3.3, 0, Math.PI * 2);
      ctx.fill();
      ctx.strokeStyle = OI.purple;
      ctx.lineWidth = 1.3;
      ctx.stroke();
    });

    /* Step ratios M=2..13 */
    ctx.save();
    ctx.strokeStyle = OI.teal;
    ctx.lineWidth = 1.8;
    ctx.setLineDash([5, 3]);
    ctx.beginPath();
    pf.ratios.forEach(function (rv, idx) {
      var xx = mx(idx + 2);
      var yy = myR(rv);
      if (idx === 0) ctx.moveTo(xx, yy);
      else ctx.lineTo(xx, yy);
    });
    ctx.stroke();
    ctx.restore();
    pf.ratios.forEach(function (rv, idx) {
      ctx.fillStyle = OI.teal;
      ctx.fillRect(mx(idx + 2) - 2.3, myR(rv) - 2.3, 4.6, 4.6);
    });

    /* Callouts */
    ctx.fillStyle = tc.isLight ? "#047857" : "#5eead4";
    ctx.font = "bold 7.2px ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "right";
    ctx.fillText("Rebound: 0.814 -> 0.864 -> 0.936", px0 + pw - 5, myR(0.936) - 8);
    var m13Lbl = "M=13: 2.205e-3";
    var m13W = ctx.measureText(m13Lbl).width + 8;
    var m13Y = myL(pf.minH[12]) - 18;
    ctx.fillStyle = tc.isLight ? "rgba(255,255,255,0.88)" : "rgba(11,18,32,0.82)";
    ctx.fillRect(mx(13) - m13W - 2, m13Y - 10, m13W, 13);
    ctx.fillStyle = tc.isLight ? "#86198f" : "#f0abfc";
    ctx.textAlign = "right";
    ctx.fillText(m13Lbl, mx(13) - 6, m13Y - 0.5);
    if (!compact) {
      ctx.fillStyle = tc.muted;
      ctx.textAlign = "left";
      ctx.fillText("SB #754: H_M(64 r_min) = 14.99 min H_M (4 mod 25) | DE-0664 KL blow-up: 1.1102^d", px0 + 8, py0 + 14);
    }

    /* Legend strip */
    var ly = py0 + ph + 28;
    ctx.textAlign = "left";
    ctx.font = "7.4px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.purple; ctx.fillRect(px0, ly - 3, 12, 3);
    ctx.fillStyle = tc.muted; ctx.fillText("min H_M (log)", px0 + 15, ly + 2);
    ctx.fillStyle = OI.teal; ctx.fillRect(px0 + 92, ly - 3, 12, 3);
    ctx.fillStyle = tc.muted; ctx.fillText("step ratio", px0 + 107, ly + 2);
    ctx.textAlign = "center";
    ctx.fillText("5-adic level M (SB #754, #755, DE-0669)", px0 + pw / 2, y0 + bh - 6);
  }

  function _drawFixedBarrierLadderPanel(ctx, box, showcase, tc, ladderScale, compact) {
    var x0 = box.x, y0 = box.y, bw = box.w, bh = box.h;
    var items = showcase.fixedBarrierLadder;
    var isLinear = ladderScale === "linear";
    var pl = compact ? 98 : 132;
    var pr = compact ? 16 : 24;
    var pt = 34;
    var pb = compact ? 48 : 50;
    var pw = Math.max(90, bw - pl - pr);
    var ph = Math.max(80, bh - pt - pb);
    var px0 = x0 + pl;
    var py0 = y0 + pt;

    function mapX(c) {
      if (isLinear) {
        return px0 + (Math.min(1.06, Math.max(0, c)) / 1.06) * pw;
      }
      var lMin = -5.75, lMax = 0.08;
      return px0 + ((Math.log10(Math.max(1e-6, c)) - lMin) / (lMax - lMin)) * pw;
    }

    ctx.fillStyle = tc.text;
    ctx.font = (compact ? "bold 9.6px" : "bold 11.4px") + " ui-sans-serif, system-ui, sans-serif";
    ctx.textAlign = "left";
    ctx.fillText(
      compact
        ? ("C. Fixed-Barrier Ladder (" + (isLinear ? "LINEAR" : "LOG") + ")")
        : ("Panel C: Fixed-Barrier Ladder 0.050044 -> 0.07014 -> 1.000 (" + (isLinear ? "LINEAR Cliff View" : "LOG10 Scale") + ")"),
      x0 + 6, y0 + 18
    );

    ctx.fillStyle = tc.panel;
    ctx.fillRect(px0, py0, pw, ph);

    var ticks = isLinear
      ? [{ v: 0, l: "0" }, { v: 0.25, l: "0.25" }, { v: 0.5, l: "0.5" }, { v: 0.75, l: "0.75" }, { v: 1.0, l: "1.0" }]
      : [{ v: 1e-5, l: "1e-5" }, { v: 1e-3, l: "1e-3" }, { v: 0.01, l: "0.01" }, { v: 0.05, l: "0.05" }, { v: 1.0, l: "1.0" }];
    ticks.forEach(function (t) {
      var xx = mapX(t.v);
      ctx.strokeStyle = tc.grid;
      ctx.lineWidth = 0.7;
      ctx.beginPath(); ctx.moveTo(xx, py0); ctx.lineTo(xx, py0 + ph); ctx.stroke();
      ctx.fillStyle = tc.muted;
      ctx.font = "7.6px ui-monospace, SFMono-Regular, Menlo, monospace";
      ctx.textAlign = "center";
      ctx.fillText(t.l, xx, py0 + ph + 12);
    });
    ctx.strokeStyle = tc.border;
    ctx.strokeRect(px0, py0, pw, ph);

    /* 1-win Cramer line & Lundberg cliff */
    var xCram = mapX(0.05004447);
    ctx.save(); ctx.setLineDash([3, 3]); ctx.strokeStyle = OI.teal; ctx.lineWidth = 1.3;
    ctx.beginPath(); ctx.moveTo(xCram, py0); ctx.lineTo(xCram, py0 + ph); ctx.stroke(); ctx.restore();
    var xCliff = mapX(1.0);
    ctx.strokeStyle = OI.orange;
    ctx.lineWidth = 2.6;
    ctx.beginPath(); ctx.moveTo(xCliff, py0); ctx.lineTo(xCliff, py0 + ph); ctx.stroke();

    var rowH = ph / items.length;
    var barH = Math.max(10, rowH * 0.58);
    items.forEach(function (it, idx) {
      var yc = py0 + idx * rowH + (rowH - barH) / 2;
      var xEnd = mapX(it.c);
      var col = it.kind === "challenge" ? OI.teal : (it.kind === "cliff" ? OI.orange : (it.kind === "prose" ? OI.gold : OI.blue));
      ctx.fillStyle = col;
      ctx.fillRect(px0, yc, Math.max(3, xEnd - px0), barH);

      ctx.fillStyle = tc.text;
      ctx.font = (it.kind === "challenge" || it.kind === "cliff" ? "bold 7.6px" : "7.2px") + " ui-sans-serif, system-ui, sans-serif";
      ctx.textAlign = "right";
      ctx.fillText(compact ? it.label.replace(" (Challenge)", " *").replace("Avitia ", "") : it.label, px0 - 5, yc + barH / 2 + 2.6);

      var valTxt = it.c < 0.001 ? it.c.toExponential(1) : (it.c === 1.0 ? "1.000" : it.c.toFixed(compact ? 4 : 6));
      ctx.font = "bold 7.0px ui-monospace, SFMono-Regular, Menlo, monospace";
      if (xEnd + 46 < px0 + pw) {
        ctx.fillStyle = tc.text;
        ctx.textAlign = "left";
        ctx.fillText(valTxt, xEnd + 3, yc + barH / 2 + 2.5);
      } else {
        ctx.fillStyle = "#ffffff";
        ctx.textAlign = "right";
        ctx.fillText(valTxt, xEnd - 3, yc + barH / 2 + 2.5);
      }
    });

    /* Subtle legend strip */
    var ly = py0 + ph + 28;
    ctx.textAlign = "left";
    ctx.font = "7.3px ui-sans-serif, system-ui, sans-serif";
    ctx.fillStyle = OI.teal; ctx.fillRect(px0, ly - 5, 8, 7);
    ctx.fillStyle = tc.muted; ctx.fillText("PT #337", px0 + 11, ly + 1);
    ctx.fillStyle = OI.gold; ctx.fillRect(px0 + 56, ly - 5, 8, 7);
    ctx.fillStyle = tc.muted; ctx.fillText("Prose", px0 + 67, ly + 1);
    ctx.fillStyle = OI.orange; ctx.fillRect(px0 + 102, ly - 5, 8, 7);
    ctx.fillStyle = tc.muted; ctx.fillText("Cliff", px0 + 113, ly + 1);
    ctx.textAlign = "center";
    ctx.fillText("0.050044 -> 0.07014 -> 1.000 (14x-20x cliff)", px0 + pw / 2, y0 + bh - 6);
  }

  function renderFlagshipShowcaseCanvas(canvas, showcase, viewMode, ladderScale) {
    if (!canvas || !showcase) return;
    var mode = viewMode || "triptych";
    var prep = prepCanvas(canvas, 365);
    var ctx = prep.ctx, w = prep.w, h = prep.h, tc = prep.tc;
    if (mode === "phase4") {
      _drawPhase4Panel(ctx, { x: 4, y: 2, w: w - 8, h: h - 4 }, showcase, tc, false);
      return;
    }
    if (mode === "p5twin") {
      _drawP5TwinPanel(ctx, { x: 4, y: 2, w: w - 8, h: h - 4 }, showcase, tc, false);
      return;
    }
    if (mode === "ladder") {
      _drawFixedBarrierLadderPanel(ctx, { x: 4, y: 2, w: w - 8, h: h - 4 }, showcase, tc, ladderScale || "log", false);
      return;
    }
    var gap = 12;
    var pw = Math.floor((w - 16 - gap * 2) / 3);
    if (w < 860) {
      /* On narrow screens fall back cleanly to equal-weight 3 columns with compact typography */
      pw = Math.floor((w - 12 - 16) / 3);
      gap = 8;
    }
    _drawPhase4Panel(ctx, { x: 6, y: 2, w: pw, h: h - 4 }, showcase, tc, true);
    _drawP5TwinPanel(ctx, { x: 6 + pw + gap, y: 2, w: pw, h: h - 4 }, showcase, tc, true);
    _drawFixedBarrierLadderPanel(ctx, { x: 6 + (pw + gap) * 2, y: 2, w: w - (6 + (pw + gap) * 2) - 6, h: h - 4 }, showcase, tc, ladderScale || "log", true);
  }

  root.VIZ = {
    OI: OI,
    renderWallMapSVG: renderWallMapSVG,
    renderBallotConeCanvas: renderBallotConeCanvas,
    renderResidueCircleCanvas: renderResidueCircleCanvas,
    renderFourierMellinCanvas: renderFourierMellinCanvas,
    renderPhaseDiagram2DCanvas: renderPhaseDiagram2DCanvas,
    renderCarryMatrixCanvas: renderCarryMatrixCanvas,
    renderKirchhoffVectorsCanvas: renderKirchhoffVectorsCanvas,
    renderKirchhoffPhaseCanvas: renderKirchhoffPhaseCanvas,
    renderNilpotencyCanvas: renderNilpotencyCanvas,
    renderAtlasTaxonomyCanvas: renderAtlasTaxonomyCanvas,
    renderCampaignEpochsCanvas: renderCampaignEpochsCanvas,
    renderCompositeRayPhasorCanvas: renderCompositeRayPhasorCanvas,
    renderMitmLockCanvas: renderMitmLockCanvas,
    renderWall3SingularityCanvas: renderWall3SingularityCanvas,
    renderConductorShiftCanvas: renderConductorShiftCanvas,
    renderBellmanLadderCanvas: renderBellmanLadderCanvas,
    renderPowerScalingAndTailCanvas: renderPowerScalingAndTailCanvas,
    renderDoobQuotientCanvas: renderDoobQuotientCanvas,
    renderDonskerVaradhan666Canvas: renderDonskerVaradhan666Canvas,
    renderQ1Tower668To677Canvas: renderQ1Tower668To677Canvas,
    renderDiscreteLogSawtoothCanvas: renderDiscreteLogSawtoothCanvas,
    renderBindingPolicyPortraitCanvas: renderBindingPolicyPortraitCanvas,
    renderDoobPhasePortraitCanvas: renderDoobPhasePortraitCanvas,
    renderDualEigenmeasureCanvas: renderDualEigenmeasureCanvas,
    renderAdditiveBlockFourierCanvas: renderAdditiveBlockFourierCanvas,
    renderV173FrontierCanvas: renderV173FrontierCanvas,
    renderLandscapeQuadrantCanvas: renderLandscapeQuadrantCanvas,
    renderABGrid748Canvas: renderABGrid748Canvas,
    renderWall2RaceCanvas: renderWall2RaceCanvas,
    renderWall3ClosureCanvas: renderWall3ClosureCanvas,
    renderWall1CDeepFiguresCanvas: renderWall1CDeepFiguresCanvas,
    renderFlagshipShowcaseCanvas: renderFlagshipShowcaseCanvas
  };
})();
