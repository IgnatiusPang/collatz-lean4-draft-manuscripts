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
    var H = 410;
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
      { y: 266, h: 130, label: "FIVE OPEN WALLS (click to inspect)", fill: tc.isLight ? "rgba(213,94,0,0.06)" : "rgba(213,94,0,0.09)", stroke: "rgba(213,94,0,0.34)" }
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
      var strokeCol = n.kind === "pillar" ? OI.teal : (n.kind === "reduction" ? OI.blue : OI.orange);
      var fillCol = tc.isLight ? "#ffffff" : "#0f172a";
      if (isSelected) {
        fillCol = n.kind === "wall"
          ? (tc.isLight ? "#fff7ed" : "#27170e")
          : (tc.isLight ? "#f0f9ff" : "#0e2238");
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
        fill: fillCol, stroke: strokeCol, "stroke-width": n.kind === "wall" ? 1.8 : 1.4
      }, grp);

      /* Top accent bar */
      el("rect", {
        x: g.x + 1, y: g.y + 1, width: g.w - 2, height: 5, rx: 3,
        fill: strokeCol, opacity: 0.85
      }, grp);

      var inner = el("g", { "clip-path": "url(#" + clipId + ")" }, grp);

      /* Badge */
      var badgeText = n.kind === "wall" ? n.wallTag + " | OPEN" : n.tag;
      var badgeEl = el("text", {
        x: g.x + 10, y: g.y + 20, fill: strokeCol, "font-size": 9.8, "font-weight": 700
      }, inner);
      badgeEl.textContent = badgeText;

      /* Title (wrap carefully if long on narrow wall boxes) */
      var titleEl = el("text", {
        x: g.x + 10, y: g.y + 38, fill: tc.text,
        "font-size": n.kind === "wall" ? 11.1 : 12.1, "font-weight": 700
      }, inner);
      var maxChars = n.kind === "wall" ? 23 : 30;
      if (n.title.length <= maxChars) {
        titleEl.textContent = n.title;
      } else {
        var cut = n.title.lastIndexOf(" ", maxChars);
        if (cut < 8) cut = maxChars;
        var s1 = el("tspan", { x: g.x + 10, dy: 0 }, titleEl);
        s1.textContent = n.title.slice(0, cut);
        var s2 = el("tspan", { x: g.x + 10, dy: 14 }, titleEl);
        s2.textContent = n.title.slice(cut + 1);
      }

      /* Subtitle strictly clamped inside box width */
      var subY = n.kind === "wall" ? (n.title.length > maxChars ? g.y + 68 : g.y + 58) : g.y + 55;
      var maxSub = n.kind === "wall" ? 28 : 34;
      var subEl = el("text", {
        x: g.x + 10, y: subY, fill: tc.muted,
        "font-size": n.kind === "wall" ? 8.8 : 9.4,
        "font-family": "ui-monospace, SFMono-Regular, Menlo, monospace"
      }, inner);
      subEl.textContent = n.subtitle.length > maxSub ? n.subtitle.slice(0, maxSub - 2) + ".." : n.subtitle;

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
    var p = prepCanvas(canvas, 300);
    var ctx = p.ctx, w = p.w, h = p.h, tc = p.tc;
    var pad = { l: 214, r: 48, t: 28, b: 22 };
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
    renderCompositeRayPhasorCanvas: renderCompositeRayPhasorCanvas,
    renderMitmLockCanvas: renderMitmLockCanvas,
    renderWall3SingularityCanvas: renderWall3SingularityCanvas,
    renderConductorShiftCanvas: renderConductorShiftCanvas,
    renderBellmanLadderCanvas: renderBellmanLadderCanvas,
    renderPowerScalingAndTailCanvas: renderPowerScalingAndTailCanvas,
    renderDoobQuotientCanvas: renderDoobQuotientCanvas,
    renderDonskerVaradhan666Canvas: renderDonskerVaradhan666Canvas
  };
})();
