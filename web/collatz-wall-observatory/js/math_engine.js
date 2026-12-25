/* Collatz Wall Observatory: Exact Mathematical Compute Engine
 * Attaches to window.CollatzObservatory.MATH (classic non-module script, zero CDN).
 * Mirrors Lean #595, #612, #614, #615, #617, #620, #621, #623-#631 in exact BigInt / IEEE-754.
 */
(function () {
  "use strict";

  var root = window.CollatzObservatory = window.CollatzObservatory || {};
  var ALPHA_BALLOT = Math.log(2) / Math.log(3);

  /* ---------------- BigInt Arithmetic Primitives ---------------- */

  function posMod(a, m) {
    var r = a % m;
    return r < 0n ? r + m : r;
  }

  function gcdBig(a, b) {
    var x = a < 0n ? -a : a;
    var y = b < 0n ? -b : b;
    while (y !== 0n) {
      var t = x % y;
      x = y;
      y = t;
    }
    return x;
  }

  function modPowBig(base, exp, mod) {
    var result = 1n;
    var b = posMod(base, mod);
    var e = BigInt(exp);
    while (e > 0n) {
      if ((e & 1n) === 1n) {
        result = (result * b) % mod;
      }
      e >>= 1n;
      b = (b * b) % mod;
    }
    return result;
  }

  /* Exact multiplicative inverse of odd integer a modulo 2^L via Hensel lifting */
  function modInvPow2Big(oddVal, L) {
    var mod = 1n << BigInt(L);
    var a = posMod(BigInt(oddVal), mod);
    var x = 1n;
    var k = 1;
    while (k < L) {
      k = Math.min(k * 2, L);
      var mk = 1n << BigInt(k);
      x = posMod(x * (2n - a * x), mk);
    }
    return posMod(x, mod);
  }

  /* Exact multiplicative inverse of a modulo m (assuming gcd(a, m) = 1) via extended Euclid */
  function modInvBig(aVal, modVal) {
    var m = BigInt(modVal);
    if (m === 1n) return 0n;
    var a = posMod(BigInt(aVal), m);
    var t = 0n;
    var newT = 1n;
    var r = m;
    var newR = a;
    while (newR !== 0n) {
      var q = r / newR;
      var tmpT = t - q * newT;
      t = newT;
      newT = tmpT;
      var tmpR = r - q * newR;
      r = newR;
      newR = tmpR;
    }
    if (r !== 1n) return 0n;
    return posMod(t, m);
  }

  function multOrder2(modM) {
    var m = BigInt(modM);
    var cur = 2n % m;
    var ord = 1;
    while (cur !== 1n && ord < modM * 2) {
      cur = (cur * 2n) % m;
      ord += 1;
    }
    return ord;
  }

  /* ---------------- Strict-Ballot Tree Enumeration ---------------- */

  function enumerateStrictBallot(L, filterMode) {
    var maxL = Math.max(4, Math.min(13, L | 0));
    var mode = filterMode || "all";
    var modL = 1n << BigInt(maxL);
    var pow2 = new Array(maxL + 1);
    var pow3 = new Array(maxL + 1);
    var inv3 = new Array(maxL + 1);
    var i;
    pow2[0] = 1n;
    pow3[0] = 1n;
    for (i = 1; i <= maxL; i += 1) {
      pow2[i] = pow2[i - 1] << 1n;
      pow3[i] = pow3[i - 1] * 3n;
    }
    inv3[0] = 1n;
    var inv3Base = modInvPow2Big(3n, maxL);
    for (i = 1; i <= maxL; i += 1) {
      inv3[i] = (inv3[i - 1] * inv3Base) % modL;
    }

    var k00CritCap = Math.floor(0.0956425305 * maxL);
    var words = [];
    var bits = new Uint8Array(maxL);

    function dfs(t, m, cVal, zeroRun, k00, k000) {
      if (t === maxL) {
        var zPos1 = posMod(-cVal * inv3[m], modL);
        var isAllOnes = m === maxL;
        words.push({
          bits: bits.slice(),
          m: m,
          k00: k00,
          k000: k000,
          isAllOnes: isAllOnes,
          wordC: cVal,
          zPos1: zPos1,
          zForOffset: function (cOff) {
            return posMod(BigInt(cOff) * zPos1, modL);
          }
        });
        return;
      }

      var nextT = t + 1;
      /* Branch w_t = 0 (even step) */
      if (pow2[nextT] < pow3[m]) {
        var nRun = zeroRun + 1;
        var nK00 = k00 + (nRun >= 2 ? 1 : 0);
        var nK000 = k000 + (nRun >= 3 ? 1 : 0);
        var okZero = true;
        if (mode === "no00" && nRun >= 2) okZero = false;
        if (mode === "no000" && nRun >= 3) okZero = false;
        if (mode === "k00crit" && nK00 > k00CritCap) okZero = false;
        if (okZero) {
          bits[t] = 0;
          dfs(nextT, m, cVal, nRun, nK00, nK000);
        }
      }

      /* Branch w_t = 1 (odd step) */
      if (pow2[nextT] < pow3[m + 1]) {
        bits[t] = 1;
        dfs(nextT, m + 1, 3n * cVal + pow2[t], 0, k00, k000);
      }
    }

    dfs(0, 0, 0n, 0, 0, 0);

    var mMin = 1;
    while (pow3[mMin] <= pow2[maxL]) {
      mMin += 1;
    }

    return {
      L: maxL,
      modL: modL,
      mMin: mMin,
      filterMode: mode,
      k00CritCap: k00CritCap,
      words: words
    };
  }

  /* ---------------- Radix-2 Cooley-Tukey FFT ---------------- */

  function radix2FFT(reIn, imIn) {
    var n = reIn.length;
    var re = new Float64Array(reIn);
    var im = new Float64Array(imIn);
    var i, j, k, len, half;

    j = 0;
    for (i = 1; i < n; i += 1) {
      var bit = n >> 1;
      for (; j & bit; bit >>= 1) {
        j ^= bit;
      }
      j ^= bit;
      if (i < j) {
        var tr = re[i]; re[i] = re[j]; re[j] = tr;
        var ti = im[i]; im[i] = im[j]; im[j] = ti;
      }
    }

    for (len = 2; len <= n; len <<= 1) {
      half = len >> 1;
      var ang = (-2 * Math.PI) / len;
      var wlenR = Math.cos(ang);
      var wlenI = Math.sin(ang);
      for (i = 0; i < n; i += len) {
        var wR = 1;
        var wI = 0;
        for (k = 0; k < half; k += 1) {
          var uR = re[i + k];
          var uI = im[i + k];
          var vR = re[i + k + half] * wR - im[i + k + half] * wI;
          var vI = re[i + k + half] * wI + im[i + k + half] * wR;
          re[i + k] = uR + vR;
          im[i + k] = uI + vI;
          re[i + k + half] = uR - vR;
          im[i + k + half] = uI - vI;
          var nwR = wR * wlenR - wI * wlenI;
          wI = wR * wlenI + wI * wlenR;
          wR = nwR;
        }
      }
    }

    return { re: re, im: im };
  }

  /* ---------------- Full Wall 1 Spectral, #612, #614, #615 & DE-0267 Analysis ---------------- */

  function isPureThreePowOrbit(r, L) {
    var N = 1 << L;
    var cur = 1;
    var ord = L >= 3 ? (1 << (L - 2)) : 1;
    for (var v = 0; v < ord; v += 1) {
      if (cur === r || (N - cur) === r) {
        return v;
      }
      cur = (cur * 3) & (N - 1);
    }
    return -1;
  }

  function analyseBallotSpectrum(L, cOffset, filterMode, exciseAllOnes, windowBits) {
    var tree = enumerateStrictBallot(L, filterMode);
    var N = 1 << tree.L;
    var mask = N - 1;
    var c = cOffset | 0;
    var B = Math.max(2, Math.min(tree.L - 2, windowBits | 0));
    var W = 1 << B;
    var nBoxes = N / W;
    var minusCycleSeeds = { 1: true, 5: true, 17: true };

    var filtered = [];
    var i;
    for (i = 0; i < tree.words.length; i += 1) {
      var w = tree.words[i];
      if (exciseAllOnes && w.isAllOnes) {
        continue;
      }
      var z = Number(w.zForOffset(c));
      if (exciseAllOnes && c === -1 && minusCycleSeeds[z]) {
        continue;
      }
      filtered.push({
        word: w,
        z: z,
        zPos: Number(w.zPos1),
        zNeg: Number(posMod(-w.zPos1, tree.modL))
      });
    }

    var count = filtered.length;
    var muRe = new Float64Array(N);
    var muIm = new Float64Array(N);
    var boxCounts = new Int32Array(nBoxes);
    var boundaryCounts = new Float64Array(N);
    var boundaryTotal = 0;
    var zPosSet = [];
    var zNegSet = [];

    for (i = 0; i < count; i += 1) {
      var item = filtered[i];
      muRe[item.z] += 1 / Math.max(1, count);
      boxCounts[Math.floor(item.z / W)] += 1;
      zPosSet.push(item.zPos);
      zNegSet.push(item.zNeg);
      if (item.word.m === tree.mMin) {
        boundaryCounts[item.z] += 1;
        boundaryTotal += 1;
      }
    }

    /* Window W = [1, 2^B) (matching #614 reflection barrier window) */
    var wRe = new Float64Array(N);
    var wIm = new Float64Array(N);
    for (i = 1; i < W; i += 1) {
      wRe[i] = 1;
    }

    var muHat = radix2FFT(muRe, muIm);
    var wHat = radix2FFT(wRe, wIm);

    /* #615 Re/Im Parseval energy split (over ALL r != 0 and odd r) */
    var reEnergy = 0;
    var imEnergy = 0;
    var reEnergyOdd = 0;
    var imEnergyOdd = 0;
    var rePair = 0;
    var imCancel = 0;

    for (i = 1; i < N; i += 1) {
      var mr = muHat.re[i];
      var mi = muHat.im[i];
      var wr = wHat.re[i];
      var wi = wHat.im[i];
      reEnergy += mr * mr;
      imEnergy += mi * mi;
      if ((i & 1) === 1) {
        reEnergyOdd += mr * mr;
        imEnergyOdd += mi * mi;
      }
      /* Real part of mu_hat(r) * conj(w_hat(r)) = mr*wr + mi*wi.
       * For the reflected window -W: Im(hat(-W)) = -Im(hat(W)), so
       * (mu(W) - mu(-W)) / 2 = +(1/N) sum Im(wHat[r]) Im(muHat[r]) (note sign convention). */
      rePair += (mr * wr) / N;
      imCancel += (mi * wi) / N;
    }

    var mu0 = (muHat.re[0] * wHat.re[0]) / N;
    var muWinExact = 0;
    var muNegWinExact = 0;
    for (i = 1; i < W; i += 1) {
      muWinExact += muRe[i];
      muNegWinExact += muRe[(N - i) & mask];
    }
    var imIdentityCheck = (muWinExact - muNegWinExact) / 2;
    var imIdentityErr = Math.abs(imCancel - imIdentityCheck);
    var windowReconErr = Math.abs((mu0 + rePair + imCancel) - muWinExact);

    var totEnergy = reEnergy + imEnergy;
    var reFrac = totEnergy > 0 ? reEnergy / totEnergy : 0.5;
    var imFrac = totEnergy > 0 ? imEnergy / totEnergy : 0.5;
    var totOdd = reEnergyOdd + imEnergyOdd;
    var reOddFrac = totOdd > 0 ? reEnergyOdd / totOdd : 0.5;
    var imOddFrac = totOdd > 0 ? imEnergyOdd / totOdd : 0.5;

    /* #612 exact Poisson translation variance floor for window width W */
    var winMean = count / nBoxes;
    var winVar = 0;
    var hitBoxes = 0;
    for (i = 0; i < nBoxes; i += 1) {
      var diff = boxCounts[i] - winMean;
      winVar += diff * diff;
      if (boxCounts[i] > 0) hitBoxes += 1;
    }
    winVar /= nBoxes;
    var poissonFloor = winMean * (1 - winMean);
    /* Exact Bernoulli lower bound over ALL cyclic translates of [0, W) */
    var slideCount = new Int32Array(N);
    var curSum = 0;
    for (i = 0; i < W; i += 1) {
      curSum += muRe[i] > 0 ? 1 : 0;
    }
    slideCount[0] = curSum;
    for (i = 1; i < N; i += 1) {
      curSum += (muRe[(i + W - 1) & mask] > 0 ? 1 : 0) - (muRe[i - 1] > 0 ? 1 : 0);
      slideCount[i] = curSum;
    }
    var sMean = 0;
    for (i = 0; i < N; i += 1) sMean += slideCount[i];
    sMean /= N;
    var sVar = 0;
    for (i = 0; i < N; i += 1) {
      var sd = slideCount[i] - sMean;
      sVar += sd * sd;
    }
    sVar /= N;
    var slidePoissonFloor = sMean * (1 - sMean);

    /* Frequency decomposition: pure 3^v backbone vs composite a * 3^v rays & DE-0267 spike */
    var oddFreqs = [];
    var backboneEnergy = 0;
    var haloEnergy = 0;
    var spikeExp = Math.max(0, tree.mMin - 4);
    var spikeFreq = Number(modPowBig(3n, spikeExp, tree.modL));
    var spikeMag = 0;

    for (i = 1; i < N; i += 2) {
      var vOrd = isPureThreePowOrbit(i, tree.L);
      var mag = Math.hypot(muHat.re[i], muHat.im[i]);
      var en = mag * mag;
      /* Since <+-3> = (Z/2^L Z)* for L >= 3, distinguish low-exponent rays (v <= mMin + 1)
       * from the high-exponent off-backbone halo where #595's composite a*3^v spikes sit. */
      var isBackbone = vOrd >= 0 && vOrd <= (tree.mMin + 1);
      if (isBackbone) {
        backboneEnergy += en;
      } else {
        haloEnergy += en;
      }
      var isSpike = i === spikeFreq || (N - i) === spikeFreq;
      if (isSpike && mag > spikeMag) {
        spikeMag = mag;
      }
      oddFreqs.push({
        r: i,
        re: muHat.re[i],
        im: muHat.im[i],
        mag: mag,
        isBackbone: isBackbone,
        isSpike: isSpike,
        vOrd: vOrd
      });
    }

    /* Boundary-slice Fourier max (exact DE-0267 diagnostic on m == m_min) */
    var boundaryFrac = count > 0 ? boundaryTotal / count : 0;
    var bRe = new Float64Array(N);
    var bIm = new Float64Array(N);
    if (count > 0) {
      for (i = 0; i < N; i += 1) {
        bRe[i] = boundaryCounts[i] / count;
      }
    }
    var bHat = radix2FFT(bRe, bIm);
    var boundarySpikeMag = Math.hypot(bHat.re[spikeFreq], bHat.im[spikeFreq]);
    var maxOddBoundaryMag = 0;
    for (i = 1; i < N; i += 2) {
      var bm = Math.hypot(bHat.re[i], bHat.im[i]);
      if (bm > maxOddBoundaryMag) maxOddBoundaryMag = bm;
    }

    var anchorZPos = N - 1;
    var anchorZNeg = 1;
    var allOnesPresent = filtered.some(function (f) { return f.word.isAllOnes; });
    var muAnchor = allOnesPresent ? (1 / count) : 0;

    return {
      L: tree.L,
      N: N,
      B: B,
      W: W,
      nBoxes: nBoxes,
      cOffset: c,
      filterMode: tree.filterMode,
      exciseAllOnes: Boolean(exciseAllOnes),
      mMin: tree.mMin,
      k00CritCap: tree.k00CritCap,
      rawCount: tree.words.length,
      count: count,
      boundaryTotal: boundaryTotal,
      boundaryFrac: boundaryFrac,
      boundarySpikeMag: boundarySpikeMag,
      maxOddBoundaryMag: maxOddBoundaryMag,
      boxCounts: boxCounts,
      hitBoxes: hitBoxes,
      zPosSet: zPosSet,
      zNegSet: zNegSet,
      muAnchor: muAnchor,
      anchorZPos: anchorZPos,
      anchorZNeg: anchorZNeg,
      allOnesPresent: allOnesPresent,
      reFrac: reFrac,
      imFrac: imFrac,
      reOddFrac: reOddFrac,
      imOddFrac: imOddFrac,
      mu0: mu0,
      rePair: rePair,
      imCancel: imCancel,
      muWinExact: muWinExact,
      muNegWinExact: muNegWinExact,
      imIdentityCheck: imIdentityCheck,
      imIdentityErr: imIdentityErr,
      windowReconErr: windowReconErr,
      winMean: winMean,
      winVar: winVar,
      poissonFloor: poissonFloor,
      sMean: sMean,
      sVar: sVar,
      slidePoissonFloor: slidePoissonFloor,
      backboneEnergyFrac: totOdd > 0 ? backboneEnergy / totOdd : 0,
      haloEnergyFrac: totOdd > 0 ? haloEnergy / totOdd : 0,
      spikeFreq: spikeFreq,
      spikeExp: spikeExp,
      spikeMag: spikeMag,
      oddFreqs: oddFreqs,
      words: tree.words
    };
  }

  /* ---------------- #620 / #621 Exact 2D Phase Transition ---------------- */

  function gammaStar(rho2, rho3) {
    var a0 = ALPHA_BALLOT;
    return a0 * (1 - a0 - 2 * rho2 + rho3) - Math.pow(2 * a0 - 1 + rho2, 2);
  }

  function hTerm(x) {
    return x <= 0 ? 0 : -x * Math.log2(x);
  }

  function binomEntropyBits(n, k) {
    if (n <= 0 || k < 0 || k > n) return 0;
    if (k === 0 || k === n) return 0;
    var p = k / n;
    return n * (hTerm(p) + hTerm(1 - p));
  }

  /* Exact Stirling limit (bits/step) of #621 3-binomial slice count at m/L = a0 */
  function sliceEntropy2D(rho2, rho3) {
    var a0 = ALPHA_BALLOT;
    var r = 1 - a0 - rho2;
    var r2 = rho2 - rho3;
    if (rho2 < 0 || rho3 < 0 || rho3 > rho2 || r2 < 0 || r2 > r || r < 0 || r > a0) {
      return NaN;
    }
    return binomEntropyBits(a0, r) + binomEntropyBits(r, r2) + binomEntropyBits(rho2, rho3);
  }

  /* ---------------- Carry-Ripple, Run-Pairs & #617 Soliton Notch ---------------- */

  function traceShortcutOrbit(seedStr, aMul, cOff, maxSteps) {
    var x;
    try {
      x = BigInt(String(seedStr).trim() || "27");
    } catch (e) {
      x = 27n;
    }
    if (x < 1n) x = 1n;
    var a = BigInt(aMul | 0);
    var c = BigInt(cOff | 0);
    var steps = Math.max(8, Math.min(120, maxSteps | 0));
    var rows = [];
    var seen = {};
    var m = 0;
    var carryActive = 0;
    var strictBallotExit = -1;
    var cyclePeriod = -1;

    for (var t = 0; t < steps; t += 1) {
      var key = x.toString();
      if (seen[key] !== undefined && cyclePeriod < 0) {
        cyclePeriod = t - seen[key];
      }
      seen[key] = t;

      var isOdd = (x & 1n) === 1n;
      var wBit = isOdd ? 1 : 0;
      var carryBits = 0n;
      var hasCarry = false;
      var nxt;
      if (isOdd) {
        var prod = a * x + c;
        /* Exact addition carry mask for 3x + c = x + 2x + c */
        if (a === 3n) {
          var s0 = x ^ (x << 1n);
          var cAbs = c < 0n ? -c : c;
          carryBits = c >= 0n ? (prod ^ s0 ^ cAbs) : (prod ^ x ^ (x << 1n));
          hasCarry = (carryBits >> 2n) !== 0n;
        } else {
          carryBits = prod ^ x;
          hasCarry = carryBits !== 0n;
        }
        nxt = prod / 2n;
        if (nxt < 1n) nxt = 1n;
        m += 1;
      } else {
        nxt = x / 2n;
      }

      if (hasCarry) carryActive += 1;
      var pow2 = 1n << BigInt(t + 1);
      var pow3 = 3n ** BigInt(m);
      var inBallot = pow2 < pow3;
      if (!inBallot && strictBallotExit < 0) {
        strictBallotExit = t + 1;
      }

      rows.push({
        t: t,
        x: x,
        w: wBit,
        mAfter: m,
        inBallot: inBallot,
        hasCarry: hasCarry,
        carryBits: carryBits,
        bitLen: x.toString(2).length
      });

      x = nxt;
      if (a === 3n && c === 1n && x === 1n) {
        break;
      }
      if (cyclePeriod > 0 && rows.length >= seen[key] + cyclePeriod + 4) {
        break;
      }
    }

    /* Run-pair decomposition (u_j odd-run, r_j even-run, height h_j = u_j + r_j) */
    var pairs = [];
    var idx = 0;
    while (idx < rows.length) {
      while (idx < rows.length && rows[idx].w === 0) idx += 1;
      if (idx >= rows.length) break;
      var uStart = idx;
      while (idx < rows.length && rows[idx].w === 1) idx += 1;
      var uLen = idx - uStart;
      var rStart = idx;
      while (idx < rows.length && rows[idx].w === 0) idx += 1;
      var rLen = idx - rStart;
      if (rLen > 0) {
        pairs.push({ start: uStart, u: uLen, r: rLen, h: uLen + rLen });
      }
    }

    var hMin = pairs.length > 0 ? Math.min.apply(null, pairs.map(function (p) { return p.h; })) : 0;
    var shortPairs = pairs.filter(function (p) { return p.h === 2; }).length;
    var carryDensity = rows.length > 0 ? carryActive / rows.length : 0;
    var maxBits = Math.min(20, rows.reduce(function (mx, r) { return Math.max(mx, r.bitLen); }, 4));

    return {
      seed: String(seedStr),
      a: Number(a),
      c: Number(c),
      rows: rows,
      pairs: pairs,
      hMin: hMin,
      shortPairCount: shortPairs,
      carryDensity: carryDensity,
      strictBallotExit: strictBallotExit,
      cyclePeriod: cyclePeriod,
      maxBits: maxBits
    };
  }

  /* Exact #617 2/3-stationary rational soliton-notch wave */
  function solitonNotchProfile(L) {
    var len = Math.max(4, Math.min(40, L | 0));
    var w = [];
    var sum = 0;
    for (var t = 0; t < len; t += 1) {
      var val = t === 0 ? 1 : ((t % 2 === 1) ? 1 / 3 : 2 / 3);
      w.push(val);
      sum += val;
    }
    return {
      L: len,
      weights: w,
      paritySum: sum,
      exactFormula: (2 * len + 2) / 3
    };
  }

  /* ---------------- Exact Odd-Prime Truncated Kirchhoff Engine (#623-#631) ---------------- */

  function kirchhoffEigenvalue(p, s, aCap) {
    var num = Math.pow(p, s - 1);
    var trunc = aCap === Infinity ? 1 : (1 - Math.pow(2, -s * aCap));
    var den = Math.pow(2, s) - 1;
    return (num * trunc) / den;
  }

  function solveCriticalRootS(p, aCap) {
    if (aCap !== Infinity && aCap <= p) {
      return null;
    }
    if (aCap === Infinity && p === 3) {
      return null;
    }
    var lo = 0.01;
    var hi = 0.999999;
    for (var iter = 0; iter < 65; iter += 1) {
      var mid = (lo + hi) * 0.5;
      var val = kirchhoffEigenvalue(p, mid, aCap);
      if (val > 1) {
        lo = mid;
      } else {
        hi = mid;
      }
    }
    return (lo + hi) * 0.5;
  }

  function solveSingularityS(p, aCap) {
    var sSingUntrunc = Math.log2(p / (p - 1));
    if (aCap === Infinity) {
      return sSingUntrunc;
    }
    if (aCap <= p) {
      return null;
    }
    /* Exact threshold where (p - 1) * (1 - 2^{-s A}) / (2^s - 1) = 1 */
    var lo = 0.001;
    var hi = sSingUntrunc;
    for (var iter = 0; iter < 60; iter += 1) {
      var mid = (lo + hi) * 0.5;
      var f = ((p - 1) * (1 - Math.pow(2, -mid * aCap))) / (Math.pow(2, mid) - 1);
      if (f > 1) {
        lo = mid;
      } else {
        hi = mid;
      }
    }
    return (lo + hi) * 0.5;
  }

  function matMulDense(A, B, n) {
    var C = new Float64Array(n * n);
    for (var i = 0; i < n; i += 1) {
      for (var k = 0; k < n; k += 1) {
        var aik = A[i * n + k];
        if (aik === 0) continue;
        for (var j = 0; j < n; j += 1) {
          C[i * n + j] += aik * B[k * n + j];
        }
      }
    }
    return C;
  }

  function computeKirchhoffOperator(pIn, rIn, sIn, aCapIn, cOffIn) {
    var p = pIn | 0;
    var rMax = p === 3 ? 5 : (p === 5 ? 3 : 2);
    var r = Math.max(1, Math.min(rMax, rIn | 0));
    var s = Math.max(0.2, Math.min(1.6, Number(sIn)));
    var aCap = (aCapIn === "inf" || aCapIn === Infinity || !aCapIn) ? Infinity : Math.max(1, Math.min(8, Number(aCapIn)));
    var c = cOffIn | 0;
    if (posMod(BigInt(c), BigInt(p)) === 0n) {
      c = 1;
    }

    var pBig = BigInt(p);
    var qBig = pBig ** BigInt(r);
    var q = Number(qBig);
    var states = [];
    var idxOf = {};
    for (var u = 1; u < q; u += 1) {
      if (u % p !== 0) {
        idxOf[u] = states.length;
        states.push(u);
      }
    }
    var n = states.length;
    var mat = new Float64Array(n * n);

    var ord2p = multOrder2(p);
    var period = multOrder2(p * q);
    var isFiniteA = aCap !== Infinity;
    var aMax = isFiniteA ? aCap : Math.min(period, 220);
    var geomFactor = 1;
    if (!isFiniteA) {
      if (aMax === period && s * period < 52) {
        geomFactor = 1 / (1 - Math.pow(2, -s * period));
      }
    }
    var pScale = Math.pow(p, s - 1) * geomFactor;
    var cBig = BigInt(c);

    for (var row = 0; row < n; row += 1) {
      var yVal = BigInt(states[row]);
      for (var j = 0; j < p; j += 1) {
        var yLift = yVal + BigInt(j) * qBig;
        var pow2a = 1n;
        for (var a = 1; a <= aMax; a += 1) {
          pow2a <<= 1n;
          var num = pow2a * yLift - cBig;
          if (posMod(num, pBig) === 0n) {
            var xBig = posMod(num / pBig, qBig);
            var xInt = Number(xBig);
            if (xInt % p !== 0) {
              var col = idxOf[xInt];
              mat[row * n + col] += pScale * Math.pow(2, -s * a);
            }
          }
        }
      }
    }

    var lam = kirchhoffEigenvalue(p, s, aCap);
    /* Iterate K^k for k = 1 .. r + 1 and track exact rank-1 residual */
    var powers = [];
    var cur = new Float64Array(mat);
    var k;
    for (k = 1; k <= r + 1; k += 1) {
      powers.push(cur);
      if (k < r + 1) {
        cur = matMulDense(cur, mat, n);
      }
    }

    var kR = powers[r - 1];
    var hVec = new Float64Array(n);
    var lamR = Math.pow(lam, r);
    for (var i = 0; i < n; i += 1) {
      var rs = 0;
      for (var jj = 0; jj < n; jj += 1) {
        rs += kR[i * n + jj];
      }
      hVec[i] = rs / (lamR > 0 ? lamR : 1);
    }

    /* Normalise h so coprime mean = 1 (matches Lean stationary normalisation) */
    var hSum = 0;
    for (i = 0; i < n; i += 1) hSum += hVec[i];
    var hMean = hSum / n;
    var hNorm = new Float64Array(n);
    for (i = 0; i < n; i += 1) {
      hNorm[i] = hMean > 0 ? hVec[i] / hMean : 0;
    }

    var nilpotencyResiduals = [];
    for (k = 1; k <= r + 1; k += 1) {
      var pk = powers[k - 1];
      var lamK = Math.pow(lam, k);
      var maxRes = 0;
      for (var ri = 0; ri < n; ri += 1) {
        for (var ci = 0; ci < n; ci += 1) {
          var target = (lamK * hNorm[ri]) / n;
          var err = Math.abs(pk[ri * n + ci] - target);
          if (err > maxRes) maxRes = err;
        }
      }
      nilpotencyResiduals.push({ k: k, residual: maxRes });
    }

    /* Kakutani corner y_* = -c * (p - 2)^{-1} mod p^r (at c = 1: -(p-2)^{-1} mod p^r) */
    var pm2 = BigInt(p - 2);
    var invPm2 = 1n;
    for (var t = 1n; t < qBig; t += 1n) {
      if ((pm2 * t) % qBig === 1n) {
        invPm2 = t;
        break;
      }
    }
    var yStar = Number(posMod(-cBig * invPm2, qBig));
    var yStarIdx = idxOf[yStar];
    var cornerVal = yStarIdx !== undefined ? hNorm[yStarIdx] : 0;

    var deadCosets = [];
    var maxH = 0;
    for (i = 0; i < n; i += 1) {
      if (hNorm[i] > maxH) maxH = hNorm[i];
      if (hNorm[i] < 1e-12) deadCosets.push(states[i]);
    }

    var sStar = solveCriticalRootS(p, aCap);
    var sSing = solveSingularityS(p, aCap);
    var fidelityExact = isFiniteA ? (aCap % ord2p === 0) : true;
    var allPositiveTheo = (ord2p === p - 1) && (!isFiniteA || aCap >= p - 1);

    /* Sample eigenvalue curve for phase plot */
    var curve = [];
    for (var si = 0; si <= 65; si += 1) {
      var sv = 0.2 + (si / 65) * 1.3;
      curve.push({ s: sv, lam: kirchhoffEigenvalue(p, sv, aCap) });
    }

    return {
      p: p,
      r: r,
      q: q,
      n: n,
      s: s,
      c: c,
      aCap: aCap,
      ord2p: ord2p,
      period: period,
      states: states,
      hVec: hNorm,
      hMeanRaw: hMean,
      maxH: maxH,
      yStar: yStar,
      cornerVal: cornerVal,
      deadCosets: deadCosets,
      lambda: lam,
      nilpotencyResiduals: nilpotencyResiduals,
      rank1ResAtR: nilpotencyResiduals[r - 1].residual,
      sStar: sStar,
      sSing: sSing,
      sSingUntrunc: Math.log2(p / (p - 1)),
      fidelityExact: fidelityExact,
      allPositiveTheo: allPositiveTheo,
      curve: curve
    };
  }

  /* ---------------- Exact BigInt Seam2B Rational Pseudo-Cycle Analyser ---------------- */

  function analyseCycleWord(rawStr) {
    var clean = String(rawStr || "").replace(/[^01]/g, "");
    if (clean.length < 2) {
      return { valid: false, error: "Enter at least 2 binary digits (0 and 1), e.g. 10 or 11010." };
    }
    if (clean.length > 80) {
      clean = clean.slice(0, 80);
    }
    var S = clean.length;
    var m = 0;
    var i;
    for (i = 0; i < S; i += 1) {
      if (clean[i] === "1") m += 1;
    }
    if (m === 0) {
      return { valid: false, error: "Word must contain at least one odd step (1)." };
    }
    var twoS = 1n << BigInt(S);
    var threeM = 3n ** BigInt(m);
    if (twoS <= threeM) {
      return {
        valid: false,
        S: S,
        m: m,
        error: "Positive cycle requires 2^S > 3^m (here m/S = " + (m / S).toFixed(4) + " >= log_3(2) = " + ALPHA_BALLOT.toFixed(4) + ")."
      };
    }

    function cOfWord(str) {
      var cVal = 0n;
      for (var t = 0; t < str.length; t += 1) {
        if (str[t] === "1") {
          cVal = 3n * cVal + (1n << BigInt(t));
        }
      }
      return cVal;
    }

    var D = twoS - threeM;
    var C = cOfWord(clean);
    var g = gcdBig(C, D);
    var num = C / g;
    var den = D / g;
    var isInteger = den === 1n;

    var minNum = num;
    var minRot = 0;
    var orbitSamples = [];
    for (var rot = 0; rot < S; rot += 1) {
      var rStr = clean.slice(rot) + clean.slice(0, rot);
      var rNum = cOfWord(rStr) / g;
      if (rNum < minNum) {
        minNum = rNum;
        minRot = rot;
      }
      if (orbitSamples.length < 18) {
        orbitSamples.push({
          t: rot,
          w: clean[rot],
          valApprox: Number(rNum) / Number(den),
          num: rNum.toString(),
          den: den.toString()
        });
      }
    }

    var isTrivial = isInteger && (minNum === 1n || minNum === 2n);

    return {
      valid: true,
      word: clean,
      S: S,
      m: m,
      oddFrac: m / S,
      D: D.toString(),
      C: C.toString(),
      gcd: g.toString(),
      num: num.toString(),
      den: den.toString(),
      minNum: minNum.toString(),
      minRot: minRot,
      x0Approx: Number(num) / Number(den),
      xMinApprox: Number(minNum) / Number(den),
      isInteger: isInteger,
      isTrivial: isTrivial,
      dMod3: Number(D % 3n),
      dMod4: Number(D % 4n),
      orbitSamples: orbitSamples
    };
  }

  /* ---------------- MO-Q1: Composite Ray Phasors & Unwrapped Polynomial Reciprocity ---------------- */

  function logSumExp(arr) {
    if (!arr.length) return -Infinity;
    var maxV = arr[0];
    var i;
    for (i = 1; i < arr.length; i += 1) {
      if (arr[i] > maxV) maxV = arr[i];
    }
    var sum = 0;
    for (i = 0; i < arr.length; i += 1) {
      sum += Math.exp(arr[i] - maxV);
    }
    return maxV + Math.log(sum);
  }

  function analyseCompositeRayAndUnwrappedPoly(analysis, oddAIn) {
    var oddA = Math.max(1, (oddAIn | 0) | 1);
    var N = analysis.N;
    var mask = N - 1;
    var B = analysis.B;
    var cCur = analysis.cOffset | 0;
    var excise = Boolean(analysis.exciseAllOnes);
    var words = analysis.words || [];
    var modL = 1n << BigInt(analysis.L);
    var minusCycleSeeds = { 1: true, 5: true, 17: true };

    var zPosList = [];
    var zNegList = [];
    var zCurList = [];
    var i;
    for (i = 0; i < words.length; i += 1) {
      var w = words[i];
      if (excise && w.isAllOnes) continue;
      var zc = Number(w.zForOffset(cCur));
      if (excise && cCur === -1 && minusCycleSeeds[zc]) continue;
      var zp = Number(w.zPos1);
      var zn = Number(posMod(-w.zPos1, modL));
      zPosList.push(zp);
      zNegList.push(zn);
      zCurList.push(zc);
    }

    var count = Math.max(1, zPosList.length);
    var muPos = new Float64Array(N);
    var muNeg = new Float64Array(N);
    var muCur = new Float64Array(N);
    var zeroIm = new Float64Array(N);
    for (i = 0; i < zPosList.length; i += 1) {
      muPos[zPosList[i]] += 1 / count;
      muNeg[zNegList[i]] += 1 / count;
      muCur[zCurList[i]] += 1 / count;
    }

    var hatPos = radix2FFT(muPos, zeroIm);
    var hatNeg = radix2FFT(muNeg, zeroIm);
    var hatCur = radix2FFT(muCur, zeroIm);

    var nSteps = Math.min(24, Math.max(4, Math.floor(N / 4)));
    var points = [];
    var cumImPos = 0;
    var cumImNeg = 0;
    var rCur = oddA & mask;
    var adamsErr = 0;

    for (var v = 0; v < nSteps; v += 1) {
      var reP = hatPos.re[rCur];
      var imP = hatPos.im[rCur];
      var reN = hatNeg.re[rCur];
      var imN = hatNeg.im[rCur];
      cumImPos += imP;
      cumImNeg += imN;
      points.push({
        v: v,
        r: rCur,
        rePos: reP,
        imPos: imP,
        reNeg: reN,
        imNeg: imN,
        cumImPos: cumImPos,
        cumImNeg: cumImNeg
      });

      /* Verify Adams quotient covariance: F^(c)(zeta^r) == F^(+1)(zeta^(c*r mod N)) */
      var rMapped = ((cCur * rCur) % N + N) % N;
      var errRe = hatCur.re[rCur] - hatPos.re[rMapped];
      var errIm = hatCur.im[rCur] - hatPos.im[rMapped];
      var err = Math.hypot(errRe, errIm);
      if (err > adamsErr) adamsErr = err;

      rCur = (rCur * 3) & mask;
    }

    /* Unwrapped polynomial reciprocity at q = exp(-2^{-B}) using log-sum-exp */
    var lnQ = -Math.pow(2, -B);
    var expPos = new Array(zPosList.length);
    var expNeg = new Array(zPosList.length);
    var expInv = new Array(zPosList.length);
    var minZPos = zPosList.length ? zPosList[0] : 0;
    var minZNeg = zPosList.length ? (N - zPosList[0]) : 0;
    for (i = 0; i < zPosList.length; i += 1) {
      var zpV = zPosList[i];
      var znV = N - zpV;
      if (zpV < minZPos) minZPos = zpV;
      if (znV < minZNeg) minZNeg = znV;
      expPos[i] = zpV * lnQ;
      expNeg[i] = znV * lnQ;
      expInv[i] = -zpV * lnQ;
    }
    var lsePos = logSumExp(expPos);
    var lseNeg = logSumExp(expNeg);
    var lseRecip = N * lnQ + logSumExp(expInv);
    var reciprocityErr = Math.abs(lseNeg - lseRecip);
    var lowestTermDomFrac = zPosList.length ? Math.exp(minZPos * lnQ - lsePos) : 0;

    return {
      L: analysis.L,
      N: N,
      oddA: oddA,
      cOffset: cCur,
      points: points,
      adamsErr: adamsErr,
      reciprocityErr: reciprocityErr,
      minZPos: minZPos,
      minZNeg: minZNeg,
      lowestTermDomFrac: lowestTermDomFrac,
      qVal: Math.exp(lnQ)
    };
  }

  /* ---------------- #597 Pillar 3: Bi-Radix MITM Locks & MO-Q2 {2,3}-Unit Chain ---------------- */

  function analyseMitmLocksAndSUnitChain(orbitData) {
    var rows = orbitData.rows || [];
    var L = Math.min(rows.length - 1, 48);
    var a = BigInt(orbitData.a || 3);
    var c = BigInt(orbitData.c || 1);
    var locks = [];
    var pastViolations = 0;
    var futureViolations = 0;
    var bothLockedCount = 0;
    var pastLockedCount = 0;
    var futureLockedCount = 0;
    var i;

    if (L >= 2) {
      /* Prefix word C(w[0..t)) and m_t */
      var cPref = new Array(L + 1);
      var mPref = new Array(L + 1);
      cPref[0] = 0n;
      mPref[0] = 0;
      for (i = 0; i < L; i += 1) {
        if (rows[i].w === 1) {
          cPref[i + 1] = a * cPref[i] + (1n << BigInt(i));
          mPref[i + 1] = mPref[i] + 1;
        } else {
          cPref[i + 1] = cPref[i];
          mPref[i + 1] = mPref[i];
        }
      }

      for (var t = 1; t < L; t += 1) {
        var xt = rows[t].x;
        var mt = mPref[t];
        var modPast = a ** BigInt(mt);
        var pastOk = true;
        var pastLocked = false;
        if (mt >= 1) {
          var inv2t = modInvBig(1n << BigInt(t), modPast);
          var r3 = posMod(inv2t * c * cPref[t], modPast);
          pastOk = posMod(xt, modPast) === r3;
          if (!pastOk) pastViolations += 1;
          pastLocked = xt < modPast;
        }

        /* Future word w[t..L) */
        var rem = L - t;
        var modFut = 1n << BigInt(rem);
        var cFut = 0n;
        var mFut = 0;
        for (var s = t; s < L; s += 1) {
          if (rows[s].w === 1) {
            cFut = a * cFut + (1n << BigInt(s - t));
            mFut += 1;
          }
        }
        var invAM = modInvPow2Big(a ** BigInt(mFut), rem);
        var r2 = posMod(-c * invAM * cFut, modFut);
        var futOk = posMod(xt, modFut) === r2;
        if (!futOk) futureViolations += 1;
        var futureLocked = xt < modFut;

        var bothLocked = pastLocked && futureLocked;
        if (pastLocked) pastLockedCount += 1;
        if (futureLocked) futureLockedCount += 1;
        if (bothLocked) bothLockedCount += 1;

        var logX = xt > 0n ? Math.log2(Number(xt)) : 0;
        var logPast = mt * Math.log2(Number(a));
        var logFut = rem;
        locks.push({
          t: t,
          logX: logX,
          logPast: logPast,
          logFut: logFut,
          pastLocked: pastLocked,
          futureLocked: futureLocked,
          bothLocked: bothLocked
        });
      }
    }

    /* MO-Q2 ordered {2, a}-unit run-pair chain verification */
    var pairs = orbitData.pairs || [];
    var chainEqs = [];
    var chainViolations = 0;
    var aMinus2 = a - 2n;
    for (i = 0; i < pairs.length; i += 1) {
      var pr = pairs[i];
      var endIdx = pr.start + pr.u + pr.r;
      if (endIdx >= rows.length) continue;
      var qj = rows[pr.start].x;
      var qNext = rows[endIdx].x;
      var lhs = (1n << BigInt(pr.u + pr.r)) * qNext;
      var aU = a ** BigInt(pr.u);
      var twoU = 1n << BigInt(pr.u);
      var carryFactor = aMinus2 !== 0n ? (aU - twoU) / aMinus2 : 0n;
      var rhs = aU * qj + c * carryFactor;
      var ok = lhs === rhs;
      if (!ok) chainViolations += 1;
      if (chainEqs.length < 6) {
        var cSign = c >= 0n ? "+ " + (c * carryFactor).toString() : "- " + ((-c) * carryFactor).toString();
        chainEqs.push(
          "2^" + (pr.u + pr.r) + " * " + qNext.toString() +
          " = " + a.toString() + "^" + pr.u + " * " + qj.toString() +
          " " + cSign + "   (u=" + pr.u + ", r=" + pr.r + ", h=" + pr.h + ")"
        );
      }
    }

    return {
      L: L,
      a: Number(a),
      c: Number(c),
      locks: locks,
      pastViolations: pastViolations,
      futureViolations: futureViolations,
      pastLockedCount: pastLockedCount,
      futureLockedCount: futureLockedCount,
      bothLockedCount: bothLockedCount,
      chainCount: pairs.filter(function (pr) { return pr.start + pr.u + pr.r < rows.length; }).length,
      chainViolations: chainViolations,
      chainEqs: chainEqs
    };
  }

  /* ---------------- #649-#651 Wall 3 Frontier Live Engines ---------------- */

  function kahanePeyrierePsi(p, alpha) {
    var twoA = Math.pow(2, alpha);
    var denom = twoA - 1;
    return Math.log(p) + Math.log(denom) - (alpha * twoA * Math.LN2) / denom;
  }

  function computeKahanePeyriereProfile(pIn, sIn) {
    var p = Math.max(3, pIn | 0);
    var s = Math.max(0.2, Math.min(1.6, Number(sIn)));
    var sStar = p === 3 ? 1.0 : solveCriticalRootS(p, Infinity);
    var lo = 1e-4;
    var hi = 5.0;
    for (var i = 0; i < 80; i += 1) {
      var mid = 0.5 * (lo + hi);
      if (kahanePeyrierePsi(p, mid) < 0) lo = mid;
      else hi = mid;
    }
    var alphaKP = 0.5 * (lo + hi);
    var lam34Pow43 = Math.pow(kirchhoffEigenvalue(p, 0.75, Infinity), 4 / 3);
    var lamHalfSq = Math.pow(kirchhoffEigenvalue(p, 0.5, Infinity), 2);
    return {
      p: p,
      s: s,
      sStar: sStar,
      alphaKP: alphaKP,
      psiAt1: kahanePeyrierePsi(p, 1.0),
      psiAtS: kahanePeyrierePsi(p, s),
      lam34Pow43: lam34Pow43,
      lt3940: lam34Pow43 < 39 / 40,
      lamHalfSq: lamHalfSq,
      le6DivP: lamHalfSq <= 6 / p,
      inCollapseZone: s > sStar,
      inFrozenZone: s >= alphaKP
    };
  }

  function totientPow(p, k) {
    return (p - 1) * Math.pow(p, k - 1);
  }

  function conductorValP(p, k, freq) {
    if (freq === 0) return 0;
    if (k === 1) return 1;
    var rem = freq;
    var lv = k;
    for (var i = 0; i < k; i += 1) {
      if (lv > 1 && rem % p === 0) {
        rem = Math.floor(rem / p);
        lv -= 1;
      }
    }
    return lv;
  }

  function buildPow2Cycle(p, k) {
    var pk = Math.pow(p, k);
    var dCyc = totientPow(p, k);
    var cyc = new Int32Array(dCyc);
    var dl = new Int32Array(pk);
    dl.fill(-1);
    var cur = 1;
    for (var j = 0; j < dCyc; j += 1) {
      cyc[j] = cur;
      dl[cur] = j;
      cur = (cur * 2) % pk;
    }
    return { pk: pk, dCyc: dCyc, cyc: cyc, dl: dl };
  }

  function complexMatMul(A, B, n) {
    var re = new Float64Array(n * n);
    var im = new Float64Array(n * n);
    for (var i = 0; i < n; i += 1) {
      for (var m = 0; m < n; m += 1) {
        var ar = A.re[i * n + m];
        var ai = A.im[i * n + m];
        if (ar === 0 && ai === 0) continue;
        for (var j = 0; j < n; j += 1) {
          var br = B.re[m * n + j];
          var bi = B.im[m * n + j];
          re[i * n + j] += ar * br - ai * bi;
          im[i * n + j] += ar * bi + ai * br;
        }
      }
    }
    return { re: re, im: im };
  }

  function computeConductorShiftAnalysis(pIn, cIn, kIn, alphaIn) {
    var rawP = pIn | 0;
    var isFallback = !(rawP === 3 || rawP === 5);
    var p = isFallback ? 3 : rawP;
    var maxK = p === 3 ? 3 : 2;
    var k = Math.max(1, Math.min(maxK, isFallback ? 2 : (kIn | 0)));
    var c = cIn | 0;
    if (((c % p) + p) % p === 0) c = 1;
    var alpha = Math.max(0.2, Math.min(2.0, Number(alphaIn) || 1.0));

    var cycK = buildPow2Cycle(p, k);
    var cycK1 = buildPow2Cycle(p, k + 1);
    var dK = cycK.dCyc;
    var dK1 = cycK1.dCyc;
    var pk = cycK.pk;
    var pk1 = cycK1.pk;
    var inv2K1 = (pk1 + 1) / 2;

    var uLogs = [];
    var kLogs = [];
    for (var u = 1; u < pk; u += 1) {
      if (u % p === 0) continue;
      var kid = (((p * u + c) * inv2K1) % pk1 + pk1) % pk1;
      uLogs.push(cycK.dl[u]);
      kLogs.push(cycK1.dl[kid]);
    }
    var nLive = uLogs.length;

    /* Precompute C_k(t, s) via discrete Dirichlet-Fourier characters */
    var reMat = new Float64Array(dK * dK1);
    var imMat = new Float64Array(dK * dK1);
    var invDk1 = 1 / dK1;
    var twoPi = -2 * Math.PI;
    for (var t = 0; t < dK; t += 1) {
      for (var s = 0; s < dK1; s += 1) {
        var sr = 0;
        var si = 0;
        for (var idx = 0; idx < nLive; idx += 1) {
          var ang = twoPi * ((-t * uLogs[idx]) / dK + (s * kLogs[idx]) / dK1);
          sr += Math.cos(ang);
          si += Math.sin(ang);
        }
        reMat[t * dK1 + s] = sr * invDk1;
        imMat[t * dK1 + s] = si * invDk1;
      }
    }

    var invP = 1 / p;
    var orthErr = 0;
    for (var t1 = 0; t1 < dK; t1 += 1) {
      for (var t2 = 0; t2 < dK; t2 += 1) {
        var pr = 0;
        var pi = 0;
        for (var ss = 0; ss < dK1; ss += 1) {
          var aR = reMat[t1 * dK1 + ss];
          var aI = imMat[t1 * dK1 + ss];
          var bR = reMat[t2 * dK1 + ss];
          var bI = -imMat[t2 * dK1 + ss];
          pr += aR * bR - aI * bI;
          pi += aR * bI + aI * bR;
        }
        var target = t1 === t2 ? invP : 0;
        var eO = Math.hypot(pr - target, pi);
        if (eO > orthErr) orthErr = eO;
      }
    }

    var c0Err = 0;
    var maxShiftErr = 0;
    for (var tt = 1; tt < dK; tt += 1) {
      var e0 = Math.hypot(reMat[tt * dK1], imMat[tt * dK1]);
      if (e0 > c0Err) c0Err = e0;
      var ct = conductorValP(p, k, tt);
      for (var sf = 0; sf < dK1; sf += 1) {
        if (conductorValP(p, k + 1, sf) <= ct) {
          var es = Math.hypot(reMat[tt * dK1 + sf], imMat[tt * dK1 + sf]);
          if (es > maxShiftErr) maxShiftErr = es;
        }
      }
    }

    /* Non-trivial imprimitive block W_imp(t, r) = C_k(t, p * r), t, r = 1..dK-1 */
    var nNt = dK - 1;
    var nilpErr = 0;
    if (nNt > 0) {
      var wBase = { re: new Float64Array(nNt * nNt), im: new Float64Array(nNt * nNt) };
      for (var wi = 0; wi < nNt; wi += 1) {
        for (var wj = 0; wj < nNt; wj += 1) {
          var col = p * (wj + 1);
          wBase.re[wi * nNt + wj] = reMat[(wi + 1) * dK1 + col];
          wBase.im[wi * nNt + wj] = imMat[(wi + 1) * dK1 + col];
        }
      }
      var wPow = wBase;
      for (var step = 1; step < k; step += 1) {
        wPow = complexMatMul(wPow, wBase, nNt);
      }
      for (var ni = 0; ni < nNt * nNt; ni += 1) {
        var mag = Math.hypot(wPow.re[ni], wPow.im[ni]);
        if (mag > nilpErr) nilpErr = mag;
      }
    }

    /* Order rows and columns by conductor shell for visual clarity */
    var rowOrder = [];
    for (var ro = 0; ro < dK; ro += 1) {
      rowOrder.push({ f: ro, cond: conductorValP(p, k, ro) });
    }
    rowOrder.sort(function (a, b) { return a.cond !== b.cond ? a.cond - b.cond : a.f - b.f; });

    var colOrder = [];
    for (var co = 0; co < dK1; co += 1) {
      colOrder.push({ f: co, cond: conductorValP(p, k + 1, co) });
    }
    colOrder.sort(function (a, b) { return a.cond !== b.cond ? a.cond - b.cond : a.f - b.f; });

    var magOrdered = [];
    var maxMag = 0;
    for (var ri = 0; ri < dK; ri += 1) {
      var rowArr = [];
      var fRow = rowOrder[ri].f;
      for (var ci = 0; ci < dK1; ci += 1) {
        var fCol = colOrder[ci].f;
        var mv = Math.hypot(reMat[fRow * dK1 + fCol], imMat[fRow * dK1 + fCol]);
        if (mv > maxMag) maxMag = mv;
        rowArr.push(mv);
      }
      magOrdered.push(rowArr);
    }

    /* Exact geometric convolution kernel gamma_{alpha, k} moments */
    var q = Math.pow(2, -alpha);
    var pref = (1 - q) / (1 - Math.pow(q, dK));
    var gammaMax = pref;
    var gammaC2 = ((1 - q) / (1 + q)) * ((1 + Math.pow(q, dK)) / (1 - Math.pow(q, dK)));
    var gammaH = 0;
    for (var gj = 0; gj < dK; gj += 1) {
      var gv = pref * Math.pow(q, gj);
      if (gv > 0) gammaH -= gv * Math.log(gv);
    }

    return {
      p: p,
      c: c,
      k: k,
      dK: dK,
      dK1: dK1,
      isFallback: isFallback,
      note: isFallback ? "Showing primitive-root fallback (p = 3, k = 2); #651 requires ord_p(2) = p - 1." : "",
      orthErr: orthErr,
      c0Err: c0Err,
      maxShiftErr: maxShiftErr,
      nilpErr: nilpErr,
      rowOrder: rowOrder,
      colOrder: colOrder,
      magOrdered: magOrdered,
      maxMag: maxMag,
      gammaMax: gammaMax,
      gammaC2: gammaC2,
      gammaH: gammaH
    };
  }

  function cycGeomApply(arrIn, dCyc, we, coeff, sign) {
    var out = new Float64Array(dCyc);
    var wePows = new Float64Array(dCyc);
    var cur = 1;
    for (var j = 0; j < dCyc; j += 1) {
      wePows[j] = cur;
      cur *= we;
    }
    for (var i = 0; i < dCyc; i += 1) {
      var sum = 0;
      for (var step = 0; step < dCyc; step += 1) {
        var idx = sign < 0 ? ((i + step) % dCyc) : ((i - step + dCyc) % dCyc);
        sum += wePows[step] * arrIn[idx];
      }
      out[i] = coeff * sum;
    }
    return out;
  }

  function solveExactBellmanEigenmeasure(pIn, cIn, bIn, alphaIn) {
    var rawP = pIn | 0;
    var isFallback = !(rawP === 3 || rawP === 5);
    var p = isFallback ? 3 : rawP;
    var B = p === 5 ? 2 : Math.max(2, Math.min(3, isFallback ? 3 : (bIn | 0)));
    var c = cIn | 0;
    if (((c % p) + p) % p === 0) c = 1;
    var alpha = Math.max(0.25, Math.min(1.5, Number(alphaIn) || 1.0));

    var kTop = B + 1;
    var pm = Math.pow(p, B);
    var pk = Math.pow(p, kTop);
    var cycInfo = buildPow2Cycle(p, kTop);
    var dCyc = cycInfo.dCyc;
    var inv2 = (pk + 1) / 2;

    var uLive = [];
    var destPos = [];
    var liftPos = [];
    for (var u = 1; u < pm; u += 1) {
      if (u % p === 0) continue;
      uLive.push(u);
      var kid = (((p * u + c) * inv2) % pk + pk) % pk;
      destPos.push(cycInfo.dl[kid]);
      var rowL = [];
      for (var j = 0; j < p; j += 1) {
        rowL.push(cycInfo.dl[u + j * pm]);
      }
      liftPos.push(rowL);
    }
    var nU = uLive.length;
    var we = Math.pow(2, -alpha);
    var wo = Math.pow(p / 2, alpha);
    var coeff = wo / (1 - Math.pow(we, dCyc));
    var lam = kirchhoffEigenvalue(p, alpha, Infinity);

    function applyFwd(vIn) {
      var cCyc = new Float64Array(dCyc);
      for (var i = 0; i < nU; i += 1) cCyc[destPos[i]] = vIn[i];
      return cycGeomApply(cCyc, dCyc, we, coeff, -1);
    }

    function applyAdj(wCyc) {
      var rCyc = cycGeomApply(wCyc, dCyc, we, coeff, +1);
      var out = new Float64Array(nU);
      for (var i = 0; i < nU; i += 1) out[i] = rCyc[destPos[i]];
      return out;
    }

    var v = new Float64Array(nU);
    v.fill(1);
    for (var it = 0; it < 420; it += 1) {
      var fw = applyFwd(v);
      var vNext = new Float64Array(nU);
      var mx = 0;
      for (var i = 0; i < nU; i += 1) {
        var mn = fw[liftPos[i][0]];
        for (var j = 1; j < p; j += 1) {
          var cand = fw[liftPos[i][j]];
          if (cand < mn) mn = cand;
        }
        vNext[i] = mn;
        if (mn > mx) mx = mn;
      }
      var maxDiff = 0;
      for (var i2 = 0; i2 < nU; i2 += 1) {
        var nv = mx > 0 ? vNext[i2] / mx : vNext[i2];
        var d = Math.abs(nv - v[i2]);
        if (d > maxDiff) maxDiff = d;
        v[i2] = nv;
      }
      if (maxDiff < 1e-15) break;
    }

    var fwFinal = applyFwd(v);
    var pol = new Int32Array(nU);
    var selPos = new Int32Array(nU);
    var muLo = Infinity;
    var muHi = 0;
    for (var ui = 0; ui < nU; ui += 1) {
      var bestJ = 0;
      var bestVal = fwFinal[liftPos[ui][0]];
      for (var jj = 1; jj < p; jj += 1) {
        var val = fwFinal[liftPos[ui][jj]];
        if (val < bestVal) {
          bestVal = val;
          bestJ = jj;
        }
      }
      pol[ui] = bestJ;
      selPos[ui] = liftPos[ui][bestJ];
      var rat = bestVal / Math.max(v[ui], 1e-300);
      if (rat < muLo) muLo = rat;
      if (rat > muHi) muHi = rat;
    }

    var muOpt = muLo;
    var rhoNL = muOpt / lam;

    /* Solve exact left eigenvector nu_B on the winning deterministic policy */
    var nu = new Float64Array(nU);
    nu.fill(1 / nU);
    for (var pit = 0; pit < 2400; pit += 1) {
      var wCyc = new Float64Array(dCyc);
      for (var wi = 0; wi < nU; wi += 1) wCyc[selPos[wi]] = nu[wi];
      var nxt = applyAdj(wCyc);
      var sum = 0;
      for (var si = 0; si < nU; si += 1) sum += nxt[si];
      if (sum <= 0) break;
      var err = 0;
      for (var ei = 0; ei < nU; ei += 1) {
        var nuNext = 0.5 * nu[ei] + 0.5 * (nxt[ei] / sum);
        var ed = Math.abs(nuNext - nu[ei]);
        if (ed > err) err = ed;
        nu[ei] = nuNext;
      }
      if (err < 1e-15) break;
    }

    var wCheck = new Float64Array(dCyc);
    for (var ci = 0; ci < nU; ci += 1) wCheck[selPos[ci]] = nu[ci];
    var adjNu = applyAdj(wCheck);
    var sumAdj = 0;
    for (var ai = 0; ai < nU; ai += 1) sumAdj += adjNu[ai];
    muOpt = sumAdj > 0 ? sumAdj : muOpt;
    rhoNL = muOpt / lam;
    var eqErr = 0;
    var tvHaar = 0;
    var klHaar = 0;
    var l2Sum = 0;
    var unif = 1 / nU;
    for (var qi = 0; qi < nU; qi += 1) {
      var eQ = Math.abs((adjNu[qi] / Math.max(muOpt, 1e-300)) - nu[qi]);
      if (eQ > eqErr) eqErr = eQ;
      tvHaar += 0.5 * Math.abs(nu[qi] - unif);
      if (nu[qi] > 1e-300) klHaar += nu[qi] * Math.log(nU * nu[qi]);
      l2Sum += nu[qi] * nu[qi];
    }

    return {
      p: p,
      c: c,
      B: B,
      alpha: alpha,
      isFallback: isFallback,
      nStates: nU,
      muOpt: muOpt,
      muGap: muHi - muLo,
      rhoNL: rhoNL,
      eqErr: eqErr,
      tvHaar: tvHaar,
      klHaar: klHaar,
      l2NormSq: nU * l2Sum
    };
  }

  function computePowerScalingCheck653(pIn, cIn, alphaIn) {
    var rawP = pIn | 0;
    var isFallback = !(rawP === 3 || rawP === 5);
    var p = isFallback ? 3 : rawP;
    var bLvl = p === 5 ? 2 : 3;
    var bA = solveExactBellmanEigenmeasure(p, cIn, bLvl, alphaIn);
    var b1 = solveExactBellmanEigenmeasure(p, cIn, bLvl, 1.0);
    var alpha = bA.alpha;
    var rA = bA.muOpt;
    var r1 = b1.muOpt;
    var lhs = alpha <= 1.0 ? Math.pow(r1, alpha) : Math.pow(rA, 1 / alpha);
    var rhs = alpha <= 1.0 ? rA : r1;
    var margin = rhs - lhs;
    var deltaLog = alpha <= 1.0
      ? Math.log(rA) - alpha * Math.log(r1)
      : Math.log(r1) - (1 / alpha) * Math.log(rA);
    var gAlpha = Math.log(rA) / alpha;
    var gOne = Math.log(r1);
    return {
      p: bA.p,
      B: bA.B,
      isFallback: isFallback,
      alpha: alpha,
      rA: rA,
      r1: r1,
      lhs: lhs,
      rhs: rhs,
      margin: margin,
      deltaLog: deltaLog,
      gAlpha: gAlpha,
      gOne: gOne,
      powerScalingOk: margin >= -1e-11
    };
  }

  /* ---------------- #664-#666 Doob Quotient, M_B^{rev} & Zero-Gap DV Verifier ---------------- */

  function computeDoobDvAnalysis666(pIn, cIn) {
    var rawP = pIn | 0;
    var isFallback = !(rawP === 3 || rawP === 5);
    var p = isFallback ? 3 : rawP;
    var B = p === 5 ? 2 : 3;
    var c = cIn | 0;
    if (((c % p) + p) % p === 0) c = 1;

    var pf = p;
    var pB = Math.pow(p, B);
    var pBp1 = pB * p;
    var copByLv = {};
    function copList(lv) {
      if (copByLv[lv]) return copByLv[lv];
      var pk = Math.pow(p, lv);
      var arr = [];
      for (var x = 1; x < pk; x += 1) {
        if (x % p !== 0) arr.push(x);
      }
      copByLv[lv] = arr;
      return arr;
    }

    function klStepAlpha1(lv, fPrev) {
      var modQ = Math.pow(p, lv);
      var prev = copList(lv - 1);
      var cur = copList(lv);
      var hm = (modQ + 1) / 2;
      var scale = 0.5 * pf;
      var rhs = new Float64Array(modQ);
      for (var i = 0; i < prev.length; i += 1) {
        var w = prev[i];
        var dst = (((p * w + c) * hm) % modQ + modQ) % modQ;
        rhs[dst] += scale * fPrev[w];
      }
      var period = (p - 1) * Math.pow(p, lv - 1);
      var denom = 1 - Math.pow(0.5, period);
      var res = new Float64Array(modQ);
      var cyc = buildPow2Cycle(p, lv);
      var wePows = new Float64Array(period);
      var pw = 1;
      for (var j = 0; j < period; j += 1) {
        wePows[j] = pw;
        pw *= 0.5;
      }
      for (var ci = 0; ci < cur.length; ci += 1) {
        var r = cur[ci];
        var pos = cyc.dl[r];
        var acc = 0;
        for (var st = 0; st < period; st += 1) {
          var srcPos = (pos + st) % period;
          acc += wePows[st] * rhs[cyc.cyc[srcPos]];
        }
        res[r] = acc / denom;
      }
      return res;
    }

    /* Level-1 stationary seed statSeedModP (#662) and statSyracuseDensity h_{B-1}, h_B */
    var cop1 = copList(1);
    var ones1 = new Float64Array(p);
    for (var o1 = 0; o1 < cop1.length; o1 += 1) ones1[cop1[o1]] = 1;
    var h1Seed = klStepAlpha1(2, ones1);
    var hSeq = [];
    var seedArr = new Float64Array(p);
    for (var s1 = 0; s1 < cop1.length; s1 += 1) {
      var u1 = cop1[s1];
      var sm = 0;
      for (var jj = 0; jj < p; jj += 1) sm += h1Seed[u1 + jj * p];
      seedArr[u1] = sm / pf;
    }
    hSeq.push(seedArr);
    for (var lv = 2; lv <= B + 1; lv += 1) {
      hSeq.push(klStepAlpha1(lv, hSeq[hSeq.length - 1]));
    }
    var hPrev = hSeq[B - 1];
    var hCur = hSeq[B];

    var copB = copList(B);
    var copBp1 = copList(B + 1);
    var nB = copB.length;
    var idxOf = {};
    for (var bi = 0; bi < nB; bi += 1) idxOf[copB[bi]] = bi;

    var piB = new Float64Array(nB);
    for (var pi = 0; pi < nB; pi += 1) piB[pi] = hPrev[copB[pi]] / nB;

    /* Exact forward column kernel Q_cols[wi][r] on (Z/p^(B+1)Z)^x (each col sums to p) */
    var hmBp1 = (pBp1 + 1) / 2;
    var cycBp1 = buildPow2Cycle(p, B + 1);
    var dCyc = cycBp1.dCyc;
    var coeff = (0.5 * pf) / (1 - Math.pow(0.5, dCyc));
    var halfPows = new Float64Array(dCyc);
    var hp = 1;
    for (var hi = 0; hi < dCyc; hi += 1) {
      halfPows[hi] = hp;
      hp *= 0.5;
    }

    var qCols = new Array(nB);
    var stepCols = new Array(nB);
    var mRev = new Array(nB);
    for (var wi = 0; wi < nB; wi += 1) {
      var w = copB[wi];
      var colMap = new Float64Array(pBp1);
      var stepMap = new Int32Array(pBp1);
      stepMap.fill(-1);
      var r0 = (((p * w + c) * hmBp1) % pBp1 + pBp1) % pBp1;
      var pos0 = cycBp1.dl[r0];
      for (var step = 0; step < dCyc; step += 1) {
        var rVal = cycBp1.cyc[(pos0 - step + dCyc) % dCyc];
        colMap[rVal] = coeff * halfPows[step];
        stepMap[rVal] = step;
      }
      qCols[wi] = colMap;
      stepCols[wi] = stepMap;

      var rowM = new Float64Array(nB);
      for (var ui = 0; ui < nB; ui += 1) {
        var u = copB[ui];
        var mSum = 0;
        for (var jf = 0; jf < p; jf += 1) mSum += colMap[u + jf * pB];
        rowM[ui] = mSum / pf;
      }
      mRev[wi] = rowM;
    }

    /* Check B-step rank-1 nilpotency of M_B^{rev} to pi_{B-1} */
    var mPow = new Array(nB);
    for (var i0 = 0; i0 < nB; i0 += 1) {
      mPow[i0] = new Float64Array(nB);
      mPow[i0][i0] = 1;
    }
    for (var mk = 0; mk < B; mk += 1) {
      var nxtM = new Array(nB);
      for (var mr = 0; mr < nB; mr += 1) {
        var outR = new Float64Array(nB);
        for (var mc = 0; mc < nB; mc += 1) {
          var sM = 0;
          for (var mz = 0; mz < nB; mz += 1) sM += mPow[mr][mz] * mRev[mz][mc];
          outR[mc] = sM;
        }
        nxtM[mr] = outR;
      }
      mPow = nxtM;
    }
    var revNilpErr = 0;
    for (var er = 0; er < nB; er += 1) {
      for (var ec = 0; ec < nB; ec += 1) {
        var dN = Math.abs(mPow[er][ec] - piB[ec]);
        if (dN > revNilpErr) revNilpErr = dN;
      }
    }

    function applyL(vec) {
      var out = new Float64Array(pBp1);
      for (var wi = 0; wi < nB; wi += 1) {
        var vw = vec[wi];
        var col = qCols[wi];
        for (var j = 0; j < copBp1.length; j += 1) {
          var rv = copBp1[j];
          out[rv] += col[rv] * vw;
        }
      }
      return out;
    }

    /* Exact Bellman value iteration at alpha = 1 */
    var v = new Float64Array(nB);
    v.fill(1);
    for (var it = 0; it < 550; it += 1) {
      var gc = applyL(v);
      var vNext = new Float64Array(nB);
      var mx = 0;
      for (var ui2 = 0; ui2 < nB; ui2 += 1) {
        var u2 = copB[ui2];
        var mn = gc[u2];
        for (var j2 = 1; j2 < p; j2 += 1) {
          var cv = gc[u2 + j2 * pB];
          if (cv < mn) mn = cv;
        }
        vNext[ui2] = mn;
        if (mn > mx) mx = mn;
      }
      var maxD = 0;
      for (var ui3 = 0; ui3 < nB; ui3 += 1) {
        var nv = mx > 0 ? vNext[ui3] / mx : vNext[ui3];
        var dd = Math.abs(nv - v[ui3]);
        if (dd > maxD) maxD = dd;
        v[ui3] = nv;
      }
      if (maxD < 1e-15) break;
    }

    /* Normalise v so sum(piB * (v / hPrev)) == 1 (matches #664 Haar/pi convention) */
    var qSum = 0;
    for (var qs = 0; qs < nB; qs += 1) {
      qSum += piB[qs] * (v[qs] / Math.max(hPrev[copB[qs]], 1e-300));
    }
    for (var qn = 0; qn < nB; qn += 1) v[qn] /= qSum;

    var gFinal = applyL(v);
    var sigma = new Int32Array(nB);
    var rhoSum = 0;
    var qMax = 0;
    var klQPi = 0;
    var tvQPi = 0;
    for (var si = 0; si < nB; si += 1) {
      var uS = copB[si];
      var bestJ = 0;
      var bestG = gFinal[uS];
      for (var sj = 1; sj < p; sj += 1) {
        var cg = gFinal[uS + sj * pB];
        if (cg < bestG) {
          bestG = cg;
          bestJ = sj;
        }
      }
      sigma[si] = uS + bestJ * pB;
      rhoSum += bestG / v[si];
      var qVal = v[si] / Math.max(hPrev[uS], 1e-300);
      if (qVal > qMax) qMax = qVal;
      if (qVal > 1e-300) klQPi += piB[si] * qVal * Math.log(qVal);
      tvQPi += 0.5 * piB[si] * Math.abs(qVal - 1);
    }
    var rho = rhoSum / nB;
    var rhoInvPowB = Math.pow(rho, -B);
    var bLogInvRho = B * Math.log(1 / rho);
    var pinsker664Ok =
      (2 * tvQPi * tvQPi <= klQPi + 1e-11) &&
      (klQPi <= bLogInvRho + 1e-11) &&
      (qMax <= rhoInvPowB + 1e-10);

    /* Left eigenvector nu_raw and Doob-twisted stationary chain tmu */
    var nuRaw = new Float64Array(nB);
    nuRaw.fill(1 / nB);
    for (var pit = 0; pit < 1400; pit += 1) {
      var nxtNu = new Float64Array(nB);
      var sumNu = 0;
      for (var nw = 0; nw < nB; nw += 1) {
        var colW = qCols[nw];
        var accW = 0;
        for (var nu = 0; nu < nB; nu += 1) accW += colW[sigma[nu]] * nuRaw[nu];
        nxtNu[nw] = accW;
        sumNu += accW;
      }
      var errNu = 0;
      for (var ne = 0; ne < nB; ne += 1) {
        var valN = 0.5 * nuRaw[ne] + 0.5 * (nxtNu[ne] / sumNu);
        var edN = Math.abs(valN - nuRaw[ne]);
        if (edN > errNu) errNu = edN;
        nuRaw[ne] = valN;
      }
      if (errNu < 1e-15) break;
    }

    var zNv = 0;
    for (var zi = 0; zi < nB; zi += 1) zNv += nuRaw[zi] * v[zi];
    var tmu = new Float64Array(nB);
    for (var ti = 0; ti < nB; ti += 1) tmu[ti] = (nuRaw[ti] * v[ti]) / zNv;

    var dB = (p - 1) * Math.pow(p, B - 1);
    var klFull = 0;
    var klMrev = 0;
    var eLogTheta = 0;
    var klTmuPi = 0;
    var vBar = 0;
    var hRate = 0;
    var wrappedProb = 0;
    for (var wi2 = 0; wi2 < nB; wi2 += 1) {
      var tw = tmu[wi2];
      if (tw > 1e-18 && piB[wi2] > 0) klTmuPi += tw * Math.log(tw / piB[wi2]);
      if (tw <= 1e-18 || nuRaw[wi2] <= 1e-18) continue;
      var colW2 = qCols[wi2];
      var stepW2 = stepCols[wi2];
      var mRow2 = mRev[wi2];
      for (var ui4 = 0; ui4 < nB; ui4 += 1) {
        if (nuRaw[ui4] <= 1e-18) continue;
        var sigU = sigma[ui4];
        var qEntry = colW2[sigU];
        if (qEntry <= 0) continue;
        var tq = (qEntry * nuRaw[ui4]) / (rho * nuRaw[wi2]);
        var sIdx = stepW2[sigU];
        klFull += tw * tq * Math.log((pf * nuRaw[ui4]) / (rho * nuRaw[wi2]));
        klMrev += tw * tq * Math.log(tq / mRow2[ui4]);
        eLogTheta += tw * tq * Math.log((pf * mRow2[ui4]) / qEntry);
        vBar += tw * tq * (sIdx + 1);
        hRate -= tw * tq * Math.log(tq);
        if (sIdx >= dB) wrappedProb += tw * tq;
      }
    }

    var hMaxVbar = vBar * Math.log(vBar) - (vBar - 1) * Math.log(vBar - 1);
    var nonGeomGap = hMaxVbar - hRate;
    var nonGeomExcess = nonGeomGap - Math.log(pf);
    var phi1 = vBar * Math.LN2 - hMaxVbar;
    var pinskerFloor667 = 2 * vBar * Math.pow(1 / vBar - 0.5, 2);
    var wrappedCap = Math.log(pf / rho) / (dB * Math.LN2);
    var hInf1 = 2 * Math.LN2;
    var kpDeriv1 = Math.log(pf) - hInf1;
    var feResidual = Math.abs(
      (Math.log(pf / rho) - Math.log(1 - Math.pow(0.5, dCyc))) - (nonGeomGap + phi1)
    );
    var fe667Ok =
      (feResidual < 1e-11) &&
      (phi1 + 1e-12 >= pinskerFloor667) &&
      (wrappedProb <= wrappedCap + 1e-12);

    var klTmuPiOverB = klTmuPi / B;
    var klInc = 0;
    for (var ri = 0; ri < copBp1.length; ri += 1) {
      var rC = copBp1[ri];
      if (hCur[rC] > 0) klInc += hCur[rC] * Math.log(hCur[rC] / hPrev[rC % pB]);
    }
    klInc /= (nB * pf);
    var pinskLhs = 0;
    for (var pk = 0; pk < nB; pk += 1) {
      var uPk = copB[pk];
      var diffP = hCur[sigma[pk]] / hPrev[uPk] - 1;
      pinskLhs += piB[pk] * diffP * diffP;
    }
    pinskLhs /= (2 * pf * pf);

    var targetLog = Math.log(pf / rho);
    var dvErr = Math.abs(klFull - targetLog);
    var mrevErr = Math.abs(klFull - (klMrev + eLogTheta));
    var dpOk = klTmuPiOverB + eLogTheta <= targetLog + 1e-10;
    var pinsk666Ok = pinskLhs <= klInc + 1e-12;
    var foil2Ok = p === 3 ? true : (klFull >= Math.log(pf) + Math.log(40 / 39) - 1e-10);
    var allOk =
      (revNilpErr < 1e-11) &&
      (dvErr < 1e-10) &&
      (mrevErr < 1e-10) &&
      pinsker664Ok &&
      dpOk &&
      pinsk666Ok &&
      foil2Ok &&
      fe667Ok;

    return {
      p: p,
      c: c,
      B: B,
      isFallback: isFallback,
      nStates: nB,
      rho: rho,
      qMax: qMax,
      rhoInvPowB: rhoInvPowB,
      klQPi: klQPi,
      tvQPi: tvQPi,
      bLogInvRho: bLogInvRho,
      revNilpErr: revNilpErr,
      klFull: klFull,
      klMrev: klMrev,
      eLogTheta: eLogTheta,
      klTmuPiOverB: klTmuPiOverB,
      pinskLhs: pinskLhs,
      klInc: klInc,
      dvErr: dvErr,
      mrevErr: mrevErr,
      vBar: vBar,
      hRate: hRate,
      nonGeomGap: nonGeomGap,
      nonGeomExcess: nonGeomExcess,
      phi1: phi1,
      pinskerFloor667: pinskerFloor667,
      wrappedProb: wrappedProb,
      wrappedCap: wrappedCap,
      kpDeriv1: kpDeriv1,
      feResidual: feResidual,
      pinsker664Ok: pinsker664Ok,
      dpOk: dpOk,
      pinsk666Ok: pinsk666Ok,
      foil2Ok: foil2Ok,
      fe667Ok: fe667Ok,
      allOk: allOk
    };
  }

  root.MATH = {
    ALPHA_BALLOT: ALPHA_BALLOT,
    posMod: posMod,
    gcdBig: gcdBig,
    modPowBig: modPowBig,
    modInvPow2Big: modInvPow2Big,
    modInvBig: modInvBig,
    multOrder2: multOrder2,
    enumerateStrictBallot: enumerateStrictBallot,
    radix2FFT: radix2FFT,
    analyseBallotSpectrum: analyseBallotSpectrum,
    analyseCompositeRayAndUnwrappedPoly: analyseCompositeRayAndUnwrappedPoly,
    analyseMitmLocksAndSUnitChain: analyseMitmLocksAndSUnitChain,
    gammaStar: gammaStar,
    sliceEntropy2D: sliceEntropy2D,
    traceShortcutOrbit: traceShortcutOrbit,
    solitonNotchProfile: solitonNotchProfile,
    kirchhoffEigenvalue: kirchhoffEigenvalue,
    computeKirchhoffOperator: computeKirchhoffOperator,
    computeKahanePeyriereProfile: computeKahanePeyriereProfile,
    computeConductorShiftAnalysis: computeConductorShiftAnalysis,
    solveExactBellmanEigenmeasure: solveExactBellmanEigenmeasure,
    computePowerScalingCheck653: computePowerScalingCheck653,
    computeDoobDvAnalysis666: computeDoobDvAnalysis666,
    analyseCycleWord: analyseCycleWord
  };
})();
