(* ============================================================================
   ENGINE 2: STANDALONE WOLFRAMSCRIPT 15.0 EXACT RATIONAL + INTERVAL VERIFIER
   for World Record #4: C_{82a} LOWER BOUND (Zhang-Zagier height essential minimum).

   Zero code sharing with Engine 1 (Julia MPFR):
     - SEC-INV-01 safe rational string parser (no ToExpression / eval)
     - Exact Rational hypothesis checks (t > 0, c_j >= 0, primitive Q_j, |p_m|^2 < 1, B < 1)
     - 30-digit outward-rounded Mathematica Interval[...] arithmetic
     - Symbolic TrigReduce |Q_j(w)|^2 + Symbolic D[expr, {th, 1..3}] for all 4 polys & 9 poles!
     - Batched level-by-level Taylor-3 global min G certification over [0, pi] with zero gaps!
     - Zagier 2-poly benchmark + 4/4 adversarial negative controls!
   ============================================================================ *)

wp = 30;
wpBatch = 28;
piIv = N[Interval[Pi], wp];
pi3Iv = piIv / 3;

parseIntSafe[s_String] := Module[{neg = False, d = StringTrim[s]},
  If[StringStartsQ[d, "-"], neg = True; d = StringDrop[d, 1]];
  If[!StringMatchQ[d, RegularExpression["[0-9]+"]], Throw["Bad integer: " <> s]];
  If[neg, -FromDigits[d], FromDigits[d]]
];

parseRat[s_String] := Module[{parts = StringSplit[StringTrim[s], "/"]},
  Which[
    Length[parts] == 1, parseIntSafe[parts[[1]]],
    Length[parts] == 2,
      With[{den = parseIntSafe[parts[[2]]]},
        If[den <= 0, Throw["Non-positive denominator: " <> s]];
        parseIntSafe[parts[[1]]] / den
      ],
    True, Throw["Bad rational: " <> s]
  ]
];

toIv[x_] := N[Interval[x], wp];
ivAbsUb[x_Interval] := Max[Abs[Min[x]], Abs[Max[x]]];
ivSpan[a_Interval, b_Interval] := Interval[{Min[a], Max[b]}];

ccCache = <||>;
getCC[nReq_Integer] := Module[{allowed = {16, 32, 48, 64, 96, 128, 160, 192, 256, 320}, nUse, half, cosTab, xs, coeffs, ws, w1, j, m, cj, s, step, twoN},
  nUse = First[Select[allowed, # >= nReq &], Last[allowed]];
  If[KeyExistsQ[ccCache, nUse], Return[ccCache[nUse]]];
  half = nUse / 2; twoN = 2 * nUse;
  cosTab = Table[Cos[piIv * k / nUse], {k, 0, twoN - 1}];
  xs = cosTab[[1 ;; nUse + 1]];
  coeffs = Table[toIv[If[m == half, 1, 2] / (4 m^2 - 1)], {m, 1, half}];
  ws = Table[
    cj = If[j == 0 || j == nUse, 1, 2];
    step = Mod[2 j, twoN];
    s = Total[Table[coeffs[[m]] * cosTab[[Mod[step * m, twoN] + 1]], {m, 1, half}]];
    (toIv[cj / nUse]) * (toIv[1] - s)
    , {j, 0, nUse}];
  w1 = Total[ivAbsUb /@ ws];
  ccCache[nUse] = {nUse, xs, ws, w1};
  ccCache[nUse]
];

evalF0U1Batch[thIvs_List, branch_String, tIv_, aNum_, aOver2kNum_, ks_, pReNum_, pImNum_, pR2Num_, bNum_, lF0Ub_, lU1Ub_] := Module[
  {thMid, thRad, piN, c1, s1, twoS, rho, phi, g0, f0N, u1N, cosThM, cosPhiM, rhoMat, kMax, m, xr, yi, r2, omr2,
   d1, d2, a1, a2, f0Ivs, u1Ivs, radF0, radU1, cPhi, sPhi, tMid},
  thMid = Table[SetPrecision[(Min[thIvs[[j]]] + Max[thIvs[[j]]]) / 2, wpBatch], {j, 1, Length[thIvs]}];
  thRad = Max[Table[(Max[thIvs[[j]]] - Min[thIvs[[j]]]) / 2, {j, 1, Length[thIvs]}]];
  piN = N[Pi, wpBatch];
  c1 = Cos[thMid]; s1 = Sin[thMid];
  twoS = 2 * Sin[thMid / 2];
  If[branch === "inner",
    rho = twoS; phi = (thMid - piN) / 2; g0 = ConstantArray[N[0, wpBatch], Length[thMid]];
    ,
    rho = 1 / twoS; phi = (piN - thMid) / 2; g0 = Log[twoS];
  ];
  tMid = N[Min[tIv] + Max[tIv], wpBatch] / 4;
  f0N = ConstantArray[tMid, Length[thMid]];
  u1N = tMid * g0;
  kMax = Length[aNum];
  If[kMax > 0,
    cosThM = Cos[Outer[Times, thMid, ks]];
    cosPhiM = Cos[Outer[Times, phi, ks]];
    rhoMat = Table[FoldList[Times, rho[[j]], ConstantArray[rho[[j]], kMax - 1]], {j, 1, Length[thMid]}];
    f0N = f0N + cosThM . aNum;
    u1N = u1N - (rhoMat * cosPhiM) . aOver2kNum;
  ];
  cPhi = Cos[phi]; sPhi = Sin[phi];
  Do[
    xr = pReNum[[m]]; yi = pImNum[[m]]; r2 = pR2Num[[m]]; omr2 = 1 - r2;
    d1 = (c1 - xr)^2 + (s1 - yi)^2;
    d2 = (c1 - xr)^2 + (s1 + yi)^2;
    f0N = f0N + bNum[[m]] * (omr2 / d1 + omr2 / d2 - 2) / 2;
    a1 = 1 + r2 * rho^2 - 2 * rho * (xr * cPhi - yi * sPhi);
    a2 = 1 + r2 * rho^2 - 2 * rho * (xr * cPhi + yi * sPhi);
    u1N = u1N + bNum[[m]] * (Log[a1] + Log[a2]) / 4;
    , {m, 1, Length[bNum]}];
  If[Min[Accuracy /@ f0N] < 20 || Min[Accuracy /@ u1N] < 20,
    Throw["Accuracy loss in evalF0U1Batch!"]];
  radF0 = Max[Interval[thRad] * Interval[lF0Ub]] + 10^-19;
  radU1 = Max[Interval[thRad] * Interval[lU1Ub]] + 10^-19;
  f0Ivs = Table[Interval[f0N[[j]]] + Interval[{-radF0, radF0}], {j, 1, Length[thMid]}];
  u1Ivs = Table[Interval[u1N[[j]]] + Interval[{-radU1, radU1}], {j, 1, Length[thMid]}];
  {f0Ivs, u1Ivs}
];

boundFOnRect[xLo_, xHi_, yMax_, branch_String, tIv_, aAbs_, ks_, pReIv_, pImIv_, pRIv_, pR2Iv_, bAbs_, nSubX_: 4] := Module[
  {yIv, eMy, ePy, f0TrigUb, mMax = 0, dx, idx, xIv, cx, sx, epRe, epIm, emRe, emIm, f0Ub, m, xr, yi, r2, omr2,
   d1a, d1b, d2a, d2b, z1pRe, z1pIm, z1mRe, z1mIm, rU, g0Ub, dZ1p, dZ1m, sRe, sIm, rLo, rHi, u1Ub, rUk, prodUb, mBox, cabsLb, cabsUb},
  cabsLb[re_, im_] := With[{r2v = re^2 + im^2}, If[Min[r2v] <= 0, 0, Min[Sqrt[Interval[Min[r2v]]]]]];
  cabsUb[re_, im_] := Max[Sqrt[Interval[Max[re^2 + im^2]]]];

  yIv = Interval[{-yMax, yMax}];
  eMy = Exp[-yIv]; ePy = Exp[yIv];
  f0TrigUb = Max[tIv / 2];
  If[Length[aAbs] > 0, f0TrigUb = Max[Interval[f0TrigUb] + Total[aAbs * Cosh[ks * Interval[yMax]]]]];

  dx = (xHi - xLo) / nSubX;
  Do[
    xIv = Interval[{xLo + (idx - 1) dx, If[idx == nSubX, xHi, xLo + idx dx]}];
    cx = Cos[xIv]; sx = Sin[xIv];
    epRe = eMy * cx; epIm = eMy * sx; emRe = ePy * cx; emIm = -ePy * sx;

    f0Ub = Interval[f0TrigUb];
    Do[
      xr = pReIv[[m]]; yi = pImIv[[m]]; r2 = pR2Iv[[m]]; omr2 = Max[toIv[1] - r2];
      d1a = cabsLb[epRe - xr, epIm - yi]; d1b = cabsLb[emRe - xr, emIm + yi];
      d2a = cabsLb[epRe - xr, epIm + yi]; d2b = cabsLb[emRe - xr, emIm - yi];
      If[!(d1a > 0 && d1b > 0 && d2a > 0 && d2b > 0), Throw["Holomorphicity failed f0 pole " <> ToString[m]]];
      f0Ub = Interval[Max[f0Ub + Interval[bAbs[[m]]] * (Interval[omr2] / (Interval[d1a] * Interval[d1b]) + Interval[omr2] / (Interval[d2a] * Interval[d2b]) + 2) / 2]];
      , {m, 1, Length[bAbs]}];

    z1pRe = 1 - epRe; z1pIm = -epIm; z1mRe = 1 - emRe; z1mIm = -emIm;
    If[branch === "inner",
      rU = Max[cabsUb[z1pRe, z1pIm], cabsUb[z1mRe, z1mIm]]; g0Ub = Interval[0];
      ,
      dZ1p = cabsLb[z1pRe, z1pIm]; dZ1m = cabsLb[z1mRe, z1mIm];
      If[!(dZ1p > 0 && dZ1m > 0), Throw["Holomorphicity failed 1 - exp(+-i zeta)"]];
      rU = Max[1 / Interval[dZ1p], 1 / Interval[dZ1m]];
      sRe = Sin[xIv / 2] * Cosh[yIv / 2]; sIm = Cos[xIv / 2] * Sinh[yIv / 2];
      If[!(Min[sRe] > 0), Throw["Holomorphicity failed log(2 sin(zeta/2))"]];
      rLo = Min[2 * Interval[cabsLb[sRe, sIm]]]; rHi = Max[2 * Interval[cabsUb[sRe, sIm]]];
      g0Ub = Interval[Max[Max[ivAbsUb[Log[Interval[rLo]]], ivAbsUb[Log[Interval[rHi]]]] + piIv / 2]];
    ];

    u1Ub = Interval[Max[(tIv / 2) * g0Ub]];
    If[Length[aAbs] > 0,
      rUk = FoldList[Times, Interval[rU], ConstantArray[Interval[rU], Length[aAbs] - 1]];
      u1Ub = Interval[Max[u1Ub + Total[(aAbs / (2 * ks)) * rUk]]];
    ];
    Do[
      prodUb = Max[pRIv[[m]] * Interval[rU]];
      If[!(prodUb < 1), Throw["Holomorphicity failed U_pm: |p|*Ru >= 1"]];
      u1Ub = Interval[Max[u1Ub + Interval[bAbs[[m]]] * (-Log[1 - Interval[prodUb]])]];
      , {m, 1, Length[bAbs]}];

    mBox = Max[f0Ub * u1Ub];
    If[mBox > mMax, mMax = mBox];
    , {idx, 1, nSubX}];
  mMax
];

certifyI01[tIv_, aRat_, aIv_, ks_, pReRat_, pImRat_, pReIv_, pImIv_, pRIv_, pR2Iv_, bRat_, bIv_] := Module[
  {aAbs, bAbs, aNum, aOver2kNum, pReNum, pImNum, pR2Num, bNum, lF0Ub, lU1Ub,
   piF, pi3F, poleAngs, poleDists, buildKnots, totalInt = toIv[0], totalErr = 0,
   totalPanels = 0, totalEvals = 0, branchSpec, branch, loIv, hiIv, loF, hiF, knots, eps, idx,
   aPt, bPt, mid, hIv, hF, midF, minPoleD, m, dxp, dp, distPi3, safePi3, capY, yMaxF, sVal, rhoF,
   estLogM, nReq, nCC, xs, ws, w1, rhoIv, xRad, yRad, xLo, xHi, mUb, errPanel, qSum, j, thIvs, f0Ivs, u1Ivs},
  aAbs = ivAbsUb /@ aIv; bAbs = ivAbsUb /@ bIv;
  aNum = N[aRat, wpBatch];
  aOver2kNum = If[Length[aRat] > 0, Table[N[aRat[[k]] / (2 k), wpBatch], {k, 1, Length[aRat]}], {}];
  pReNum = N[pReRat, wpBatch]; pImNum = N[pImRat, wpBatch];
  pR2Num = Table[N[pReRat[[m]]^2 + pImRat[[m]]^2, wpBatch], {m, 1, Length[bRat]}];
  bNum = N[bRat, wpBatch];
  lF0Ub = Max[If[Length[aAbs] > 0, Total[ks * aAbs], 0] +
              If[Length[bAbs] > 0, Total[Table[Interval[bAbs[[m]]] * 4 / (1 - pRIv[[m]])^3, {m, 1, Length[bAbs]}]], 0]];
  lU1Ub = Max[tIv / 2 + If[Length[aAbs] > 0, Total[aAbs / 2], 0] +
              If[Length[bAbs] > 0, Total[Table[Interval[bAbs[[m]]] * 2 / (1 - pRIv[[m]]), {m, 1, Length[bAbs]}]], 0]];
  piF = N[Pi, 16]; pi3F = N[Pi / 3, 16];
  poleAngs = Table[N[ArcTan[Min[pReIv[[m]]], Min[pImIv[[m]]]], 16], {m, 1, Length[bIv]}];
  poleDists = Table[1.0 - N[Max[pRIv[[m]]], 16], {m, 1, Length[bIv]}];

  buildKnots[lF_, hF_] := Module[{pts = {}, stepC, nC, i, q, singPts, sp, d, sgn, val, uniqAngs},
    stepC = If[Length[aIv] > 0, 0.08, 0.25];
    nC = Max[2, Ceiling[(hF - lF) / stepC]];
    Do[
      q = Round[(lF + (hF - lF) * i / nC) * 10^6] / 10^6;
      If[lF + 10^-6 < q < hF - 10^-6, AppendTo[pts, q]];
      , {i, 1, nC - 1}];
    uniqAngs = DeleteDuplicates[poleAngs, Abs[#1 - #2] < 10^-4 &];
    singPts = If[Length[bIv] > 0, Join[uniqAngs, {pi3F}], {}];
    Do[
      Do[
        Do[
          val = sp + sgn * d; q = Round[val * 10^6] / 10^6;
          If[lF + 10^-7 < q < hF - 10^-7, AppendTo[pts, q]];
          , {sgn, {-1, 0, 1}}];
        , {d, {0.018, 0.005, 0.0012, 0.0003}}];
      , {sp, singPts}];
    Sort[DeleteDuplicates[pts]]
  ];

  Do[
    {branch, loIv, hiIv, loF, hiF} = branchSpec;
    knots = buildKnots[loF, hiF];
    eps = Join[{loIv}, toIv /@ knots, {hiIv}];
    Do[
      aPt = eps[[idx]]; bPt = eps[[idx + 1]];
      mid = (aPt + bPt) / 2; hIv = (bPt - aPt) / 2;
      hF = N[Max[hIv], 16]; midF = N[Min[mid], 16];
      If[hF < 10^-12, Continue[]];

      minPoleD = 1.0;
      Do[
        dxp = Max[0.0, Abs[midF - poleAngs[[m]]] - hF];
        dp = Sqrt[dxp^2 + poleDists[[m]]^2];
        If[dp < minPoleD, minPoleD = dp];
        , {m, 1, Length[bIv]}];
      distPi3 = Max[0.0, Abs[midF - pi3F] - hF];
      safePi3 = If[Length[bIv] > 0, 0.00022 + 0.40 * distPi3, 0.1 + 0.35 * distPi3];
      capY = If[Length[aIv] > 0, 0.018, 0.15];
      yMaxF = Min[capY, 0.42 * minPoleD, safePi3, 0.9 * hF];
      sVal = yMaxF / hF; rhoF = sVal + Sqrt[1.0 + sVal^2];
      estLogM = If[Length[aIv] > 0, 1200.0 * yMaxF, 2.0] + 6.0;
      nReq = Ceiling[(24.0 + estLogM) / Log[rhoF]];
      {nCC, xs, ws, w1} = getCC[nReq];

      rhoIv = toIv[Rationalize[rhoF, 10^-10]];
      xRad = Max[hIv * (rhoIv + 1 / rhoIv) / 2]; yRad = Max[hIv * (rhoIv - 1 / rhoIv) / 2];
      xLo = Min[mid] - xRad; xHi = Max[mid] + xRad;

      mUb = boundFOnRect[xLo, xHi, yRad, branch, tIv, aAbs, ks, pReIv, pImIv, pRIv, pR2Iv, bAbs, 4];
      errPanel = Max[(bPt - aPt) * Interval[mUb] * (2 + Interval[w1]) / (rhoIv^(nCC + 1) * (1 - 1 / rhoIv))];
      If[errPanel > 10^-13 && nCC < 320,
        {nCC, xs, ws, w1} = getCC[Max[nCC + 32, Ceiling[(Log[Max[mUb, 1.0]] + 34.0) / Log[rhoF]]]];
        errPanel = Max[(bPt - aPt) * Interval[mUb] * (2 + Interval[w1]) / (rhoIv^(nCC + 1) * (1 - 1 / rhoIv))];
      ];

      thIvs = Table[mid + hIv * xs[[j]], {j, 1, nCC + 1}];
      {f0Ivs, u1Ivs} = evalF0U1Batch[thIvs, branch, tIv, aNum, aOver2kNum, ks, pReNum, pImNum, pR2Num, bNum, lF0Ub, lU1Ub];
      qSum = Total[Table[ws[[j]] * f0Ivs[[j]] * u1Ivs[[j]], {j, 1, nCC + 1}]];
      totalInt = totalInt + hIv * qSum + Interval[{-errPanel, errPanel}];
      totalErr = Max[Interval[totalErr] + Interval[errPanel]];
      totalEvals += (nCC + 1); totalPanels += 1;
      , {idx, 1, Length[eps] - 1}];
    , {branchSpec, {{"inner", toIv[0], pi3Iv, 0.0, pi3F}, {"outer", pi3Iv, piIv, pi3F, piF}}}];

  {totalInt / piIv, totalPanels, totalEvals, N[Max[Interval[totalErr] / piIv], 10]}
];

(* Exact symbolic derivatives 0..3 for |Q_j(w)|^2 and Poisson poles *)
buildPolyCosReps3[polys_] := Module[{thSym},
  Table[
    Module[{wc = polys[[j]], polyVal, abs2Trig, r1, r2, r3},
      polyVal = Sum[wc[[r]] * (Exp[I thSym] * (1 - Exp[I thSym]))^(r - 1), {r, 1, Length[wc]}];
      abs2Trig = Expand[TrigReduce[ComplexExpand[Re[polyVal]^2 + Im[polyVal]^2]]];
      r1 = D[abs2Trig, thSym]; r2 = D[r1, thSym]; r3 = D[r2, thSym];
      {Function @@ {thSym, abs2Trig}, Function @@ {thSym, r1}, Function @@ {thSym, r2}, Function @@ {thSym, r3}}
    ]
    , {j, 1, Length[polys]}]
];

buildPoleSmoothFuncs3[pReRat_, pImRat_, bRat_] := Module[
  {thSym, xr, yi, r2, exprIn, exprOut, twoS, phiIn, phiOut, rhoIn, rhoOut, c1, s1, termZ, termUIn, termUOut},
  c1 = Cos[thSym]; s1 = Sin[thSym]; twoS = 2 * Sin[thSym / 2];
  rhoIn = twoS; phiIn = (thSym - Pi) / 2;
  rhoOut = 1 / twoS; phiOut = (Pi - thSym) / 2;
  Table[
    xr = pReRat[[m]]; yi = pImRat[[m]]; r2 = xr^2 + yi^2;
    termZ = (Log[(c1 - xr)^2 + (s1 + yi)^2] + Log[(c1 - xr)^2 + (s1 - yi)^2]) / 4;
    termUIn = (Log[(1 - xr * rhoIn * Cos[phiIn] + yi * rhoIn * Sin[phiIn])^2 + (xr * rhoIn * Sin[phiIn] + yi * rhoIn * Cos[phiIn])^2] +
               Log[(1 - xr * rhoIn * Cos[phiIn] - yi * rhoIn * Sin[phiIn])^2 + (xr * rhoIn * Sin[phiIn] - yi * rhoIn * Cos[phiIn])^2]) / 4;
    termUOut = (Log[(1 - xr * rhoOut * Cos[phiOut] + yi * rhoOut * Sin[phiOut])^2 + (xr * rhoOut * Sin[phiOut] + yi * rhoOut * Cos[phiOut])^2] +
                Log[(1 - xr * rhoOut * Cos[phiOut] - yi * rhoOut * Sin[phiOut])^2 + (xr * rhoOut * Sin[phiOut] - yi * rhoOut * Cos[phiOut])^2]) / 4;
    exprIn = termZ + termUIn; exprOut = termZ + termUOut;
    {
      Function @@ {thSym, exprIn},
      Function @@ {thSym, D[exprIn, thSym]},
      Function @@ {thSym, D[exprIn, {thSym, 2}]},
      Function @@ {thSym, D[exprIn, {thSym, 3}]},
      Function @@ {thSym, exprOut},
      Function @@ {thSym, D[exprOut, thSym]},
      Function @@ {thSym, D[exprOut, {thSym, 2}]},
      Function @@ {thSym, D[exprOut, {thSym, 3}]}
    }
    , {m, 1, Length[bRat]}]
];

certifyC82a[cert_Association, targetRat_Rational, verbose_: True, precompEnergy_: None] := Catch[Module[
  {t0 = AbsoluteTime[], tRat, polys, degs, pRec, wc, degZ, cRat, bRat, aRat, pReRat, pImRat, bBudget,
   tIv, cIv, aIv, bIv, pReIv, pImIv, pR2Iv, pRIv, ks, kMax,
   i00, m, m1, m2, x1, y1, x2, y2, a1r, a1i, a2r, a2i,
   i01Iv, nQPan, nQEv, qErr, iNuIv, enIv, tQ0, tQ1,
   targetIv, reqGIv, m1Cos, m2Cos, m3Cos, m3OutEx, m1TrigUb, m2TrigIn, m2TrigOut, m3TrigIn, m3TrigOut,
   polyReps, poleFns, aNumB, aHalfB, a2kB, kaHalfB, piNB, evalGG1G2Batch, boundGd3, certifyCap,
   q0Hi, qPi3Lo, qPi3Hi, qP5Lo, qP5Hi, q3P5Lo, q3P5Hi,
   capsChecked = {}, lbC, minGCert, arcs, totalGPanels = 0, maxDepth = 0, tG0, tG1,
   arcSpec, branch, arcLo, arcHi, m3TrigUb, nInit, active, nextActive, depth, batchSize = 256,
   bStart, bEnd, batch, midIvs, gList, g1List, g2List, kIdx, aPt, bPt, mid, hUb, thIv,
   gm, g1m, g2m, m3Val, h2, h3, rem3, g1Ub, c2Lo, qEnd, qMin, lbT3, totalLb, passed},

  tRat = parseRat[cert["t_mass"]];
  If[!(tRat > 0), Return[<|"passed" -> False, "reason" -> "t_mass <= 0"|>]];

  polys = {}; degs = {};
  Do[
    wc = pRec["coeffs_low_to_high"];
    If[!AllTrue[wc, IntegerQ] || Length[wc] < 2 || Last[wc] == 0,
      Return[<|"passed" -> False, "reason" -> "Invalid polynomial"|>]];
    If[Apply[GCD, Abs /@ wc] =!= 1, Return[<|"passed" -> False, "reason" -> "Polynomial not primitive"|>]];
    degZ = 2 * (Length[wc] - 1);
    If[degZ =!= pRec["deg_z"], Return[<|"passed" -> False, "reason" -> "deg_z mismatch"|>]];
    AppendTo[polys, wc]; AppendTo[degs, degZ];
    , {pRec, cert["polynomials_in_w_z_1_minus_z"]}];

  cRat = parseRat /@ cert["c_weights"];
  If[Length[cRat] =!= Length[polys] || AnyTrue[cRat, # < 0 &],
    Return[<|"passed" -> False, "reason" -> "Invalid c_weights"|>]];

  bBudget = (tRat + Total[cRat * degs]) / 2;
  If[!(bBudget < 1), Return[<|"passed" -> False, "reason" -> "Budget B >= 1: " <> ToString[N[bBudget, 12]]|>]];

  pReRat = {}; pImRat = {};
  Do[
    With[{xr = parseRat[pole["re"]], yr = parseRat[pole["im"]]},
      If[!(xr^2 + yr^2 < 1), Return[<|"passed" -> False, "reason" -> "Pole not strictly inside unit disk"|>]];
      AppendTo[pReRat, xr]; AppendTo[pImRat, yr];
    ]
    , {pole, cert["poisson_poles_xy"]}];

  bRat = parseRat /@ cert["b_pole_weights"];
  aRat = parseRat /@ cert["a_cos_weights"];
  If[Length[bRat] =!= Length[pReRat], Return[<|"passed" -> False, "reason" -> "b_pole_weights length mismatch"|>]];

  kMax = Length[aRat]; ks = Range[1, kMax];
  tIv = toIv[tRat]; cIv = toIv /@ cRat; aIv = toIv /@ aRat; bIv = toIv /@ bRat;
  pReIv = toIv /@ pReRat; pImIv = toIv /@ pImRat;
  pR2Iv = Table[toIv[pReRat[[m]]^2 + pImRat[[m]]^2], {m, 1, Length[bRat]}];
  pRIv = Sqrt /@ pR2Iv;

  If[verbose,
    Print["  [1/4] Exact rational hypotheses PASS: B = ", N[bBudget, 16], " < 1, ", Length[polys], " primitive polys, ", Length[bRat], " poles in D, K=", kMax];
  ];

  tQ0 = AbsoluteTime[];
  If[precompEnergy =!= None,
    {i00, i01Iv, enIv, nQPan, nQEv, qErr} = precompEnergy;
    ,
    i00 = toIv[0];
    If[kMax > 0, i00 = i00 - Total[aIv^2 / (4 * ks)]];
    Do[
      Module[{th0, rPows, sCross},
        th0 = Which[
          pReRat[[m]] > 0, ArcTan[pImIv[[m]] / pReIv[[m]]],
          pReRat[[m]] < 0 && pImRat[[m]] >= 0, piIv + ArcTan[pImIv[[m]] / pReIv[[m]]],
          pReRat[[m]] < 0 && pImRat[[m]] < 0, -piIv + ArcTan[pImIv[[m]] / pReIv[[m]]],
          True, Sign[pImRat[[m]]] * piIv / 2
        ];
        If[kMax > 0,
          rPows = FoldList[Times, pRIv[[m]], ConstantArray[pRIv[[m]], kMax - 1]];
          sCross = (aIv / ks) . (rPows * Cos[ks * th0]);
          i00 = i00 - bIv[[m]] * sCross;
        ];
      ];
      , {m, 1, Length[bRat]}];
    Do[
      Do[
        x1 = pReRat[[m1]]; y1 = pImRat[[m1]]; x2 = pReRat[[m2]]; y2 = pImRat[[m2]];
        a1r = 1 - x1 x2 + y1 y2; a1i = -(x1 y2 + y1 x2);
        a2r = 1 - x1 x2 - y1 y2; a2i = -(-x1 y2 + y1 x2);
        i00 = i00 + (toIv[bRat[[m1]] * bRat[[m2]] / 4]) * (Log[toIv[a1r^2 + a1i^2]] + Log[toIv[a2r^2 + a2i^2]]);
        , {m2, 1, Length[bRat]}];
      , {m1, 1, Length[bRat]}];

    {i01Iv, nQPan, nQEv, qErr} = certifyI01[tIv, aRat, aIv, ks, pReRat, pImRat, pReIv, pImIv, pRIv, pR2Iv, bRat, bIv];
    iNuIv = 2 * (i00 + i01Iv);
    enIv = iNuIv / (2 * tIv);
  ];
  tQ1 = AbsoluteTime[];
  If[verbose,
    Print["  [2/4] Energy certified (", Round[tQ1 - tQ0, 0.01], "s, ", nQPan, " CC panels, ", nQEv, " pts, err <= ", qErr, "):"];
    Print["        I00    in [", ToString[N[Min[i00], 18], InputForm], ", ", ToString[N[Max[i00], 18], InputForm], "]"];
    Print["        I01    in [", ToString[N[Min[i01Iv], 18], InputForm], ", ", ToString[N[Max[i01Iv], 18], InputForm], "]"];
    Print["        I/(2t) in [", ToString[N[Min[enIv], 16], InputForm], ", ", ToString[N[Max[enIv], 16], InputForm], "]"];
  ];

  targetIv = toIv[targetRat];
  reqGIv = Interval[Max[targetIv - enIv]];

  m1Cos = If[kMax > 0, Total[(ivAbsUb /@ aIv) / 2], 0];
  m2Cos = If[kMax > 0, Total[(ks * (ivAbsUb /@ aIv)) / 2], 0];
  m3Cos = If[kMax > 0, Total[(ks^2 * (ivAbsUb /@ aIv)) / 2], 0];
  m3OutEx = If[kMax > 0, Total[((6 * ks + 6) * (ivAbsUb /@ aIv)) / 2], 0];
  m1TrigUb = Max[2 * Interval[m1Cos]];
  m2TrigIn = Max[2 * Interval[m2Cos]];
  m2TrigOut = Max[2 * Interval[m2Cos] + 2 * Interval[m1Cos]];
  m3TrigIn = Max[2 * Interval[m3Cos]];
  m3TrigOut = Max[2 * Interval[m3Cos] + Interval[m3OutEx]];

  polyReps = buildPolyCosReps3[polys];
  poleFns = buildPoleSmoothFuncs3[pReRat, pImRat, bRat];
  aNumB = N[aRat, wpBatch]; aHalfB = aNumB / 2;
  a2kB = If[kMax > 0, Table[N[aRat[[k]] / (2 k), wpBatch], {k, 1, kMax}], {}];
  kaHalfB = If[kMax > 0, Table[N[(k * aRat[[k]]) / 2, wpBatch], {k, 1, kMax}], {}];
  piNB = N[Pi, wpBatch];

  (* Batched vectorized evaluation of G, G', G'' on a list of point intervals! *)
  evalGG1G2Batch[thList_List, br_String] := Module[
    {nP = Length[thList], thMid, thRad, rhoN, phiN, cosKth, sinKth, kPhiMat, cosKphi, cosPsi, sinPsi, cosKphiTh,
     rhoMat, rhoM1Mat, rhoM2Mat, rhoP1Mat, rhoP2Mat, gTr, g1Tr, g2Tr, rad0, rad1, rad2,
     gOut, g1Out, g2Out, j, th, twoS, gV, g1V, g2V, pIdx, r0, r1, r2, m, fnIdx, km1, kp1},
    If[kMax > 0,
      thMid = Table[SetPrecision[(Min[thList[[i]]] + Max[thList[[i]]]) / 2, wpBatch], {i, 1, nP}];
      thRad = Max[Table[(Max[thList[[i]]] - Min[thList[[i]]]) / 2, {i, 1, nP}]];
      If[br === "inner",
        rhoN = 2 * Sin[thMid / 2]; phiN = (thMid - piNB) / 2;
        ,
        rhoN = 1 / (2 * Sin[thMid / 2]); phiN = (piNB - thMid) / 2;
      ];
      cosKth = Cos[Outer[Times, thMid, ks]];
      sinKth = Sin[Outer[Times, thMid, ks]];
      kPhiMat = Outer[Times, phiN, ks];
      cosKphi = Cos[kPhiMat];
      cosPsi = Cos[kPhiMat + thMid / 2];
      sinPsi = Sin[kPhiMat + thMid / 2];
      cosKphiTh = Cos[kPhiMat + thMid];
      rhoMat = Table[FoldList[Times, rhoN[[i]], ConstantArray[rhoN[[i]], kMax - 1]], {i, 1, nP}];
      gTr = (cosKth + rhoMat * cosKphi) . a2kB;
      If[br === "inner",
        rhoM1Mat = Table[Prepend[Most[rhoMat[[i]]], N[1, wpBatch]], {i, 1, nP}];
        rhoM2Mat = Table[Prepend[Most[rhoM1Mat[[i]]], N[0, wpBatch]], {i, 1, nP}];
        km1 = Range[0, kMax - 1];
        g1Tr = (-sinKth + rhoM1Mat * cosPsi) . aHalfB;
        g2Tr = -cosKth . kaHalfB + (rhoM2Mat * cosKphiTh) . (km1 * aHalfB) - (rhoM1Mat * sinPsi) . aHalfB;
        ,
        rhoP1Mat = rhoN * rhoMat;
        rhoP2Mat = rhoN * rhoP1Mat;
        kp1 = Range[2, kMax + 1];
        g1Tr = (-sinKth - rhoP1Mat * cosPsi) . aHalfB;
        g2Tr = -cosKth . kaHalfB + (rhoP1Mat * sinPsi) . aHalfB + (rhoP2Mat * cosKphiTh) . (kp1 * aHalfB);
      ];
      If[Min[Accuracy /@ gTr] < 18 || Min[Accuracy /@ g1Tr] < 18 || Min[Accuracy /@ g2Tr] < 16,
        Throw["Accuracy loss in evalGG1G2Batch!"]];
      rad0 = Max[Interval[thRad] * Interval[m1TrigUb]] + 10^-17;
      rad1 = Max[Interval[thRad] * Interval[If[br === "inner", m2TrigIn, m2TrigOut]]] + 10^-16;
      rad2 = Max[Interval[thRad] * Interval[If[br === "inner", m3TrigIn, m3TrigOut]]] + 10^-15;
    ];

    fnIdx = If[br === "inner", 1, 5];
    gOut = Table[0, {nP}]; g1Out = Table[0, {nP}]; g2Out = Table[0, {nP}];
    Do[
      th = thList[[j]];
      If[br === "inner",
        gV = toIv[0]; g1V = toIv[0]; g2V = toIv[0];
        ,
        twoS = 2 * Sin[th / 2];
        gV = (1 - tIv / 2) * Log[twoS];
        g1V = (1 - tIv / 2) * (Cos[th / 2] / twoS);
        g2V = -(1 - tIv / 2) / (4 * Sin[th / 2]^2);
      ];
      Do[
        r0 = polyReps[[pIdx, 1]][th]; r1 = polyReps[[pIdx, 2]][th]; r2 = polyReps[[pIdx, 3]][th];
        gV = gV - cIv[[pIdx]] * Log[r0] / 2;
        g1V = g1V - cIv[[pIdx]] * (r1 / (2 * r0));
        g2V = g2V - cIv[[pIdx]] * ((r2 * r0 - r1^2) / (2 * r0^2));
        , {pIdx, 1, Length[polys]}];
      If[kMax > 0,
        gV = gV + Interval[gTr[[j]]] + Interval[{-rad0, rad0}];
        g1V = g1V + Interval[g1Tr[[j]]] + Interval[{-rad1, rad1}];
        g2V = g2V + Interval[g2Tr[[j]]] + Interval[{-rad2, rad2}];
      ];
      Do[
        gV = gV - bIv[[m]] * poleFns[[m, fnIdx]][th];
        g1V = g1V - bIv[[m]] * poleFns[[m, fnIdx + 1]][th];
        g2V = g2V - bIv[[m]] * poleFns[[m, fnIdx + 2]][th];
        , {m, 1, Length[bRat]}];
      gOut[[j]] = gV; g1Out[[j]] = g1V; g2Out[[j]] = g2V;
      , {j, 1, nP}];
    {gOut, g1Out, g2Out}
  ];

  (* Rigorous upper bound M3 >= sup_{th in thI} |G'''(th)| via symbolic 3rd derivatives *)
  boundGd3[thI_Interval, br_String, m3TrUb_] := Module[{d3Sm, j, r0, r1, r2, r3, m, fnIdx},
    d3Sm = If[br === "inner", toIv[0], (1 - tIv / 2) * Cos[thI / 2] / (4 * Sin[thI / 2]^3)];
    Do[
      r0 = polyReps[[j, 1]][thI];
      If[!(Min[r0] > 0), Return[$Failed]];
      r1 = polyReps[[j, 2]][thI]; r2 = polyReps[[j, 3]][thI]; r3 = polyReps[[j, 4]][thI];
      (* d^3/dth^3 (0.5 log r0) = (r3*r0^2 - 3*r2*r1*r0 + 2*r1^3) / (2*r0^3) *)
      d3Sm = d3Sm - cIv[[j]] * (r3 * r0^2 - 3 * r2 * r1 * r0 + 2 * r1^3) / (2 * r0^3);
      , {j, 1, Length[polys]}];
    fnIdx = If[br === "inner", 4, 8];
    Do[
      With[{v = Quiet[poleFns[[m, fnIdx]][thI]]},
        If[!MatchQ[v, _Interval] || !NumberQ[Min[v]] || !NumberQ[Max[v]] || !NumericQ[ivAbsUb[v]] || ivAbsUb[v] === Infinity,
          Return[$Failed]];
        d3Sm = d3Sm - bIv[[m]] * v;
      ];
      , {m, 1, Length[bRat]}];
    Max[Interval[ivAbsUb[d3Sm]] + Interval[m3TrUb]]
  ];

  (* Rigorous cap check around root of polys[[rootIdx]] *)
  certifyCap[aP_Interval, bP_Interval, rootIdx_Integer, brMode_String] := Module[
    {thI, midP, hU, twoSm, rhoM, phiM, trigMid, rhoPows, gLb, j, r0, m, cI, sI, twoSI,
     rhoInI, rhoOutI, rhoU, cosPhiU, sinPhiU, phiInI, phiOutI, xr, yi, r2, dZ1, dZ2, dU1, dU2},
    thI = ivSpan[aP, bP]; midP = (aP + bP) / 2; hU = Max[(bP - aP) / 2];
    trigMid = toIv[0];
    If[kMax > 0,
      Module[{thM = SetPrecision[(Min[midP] + Max[midP]) / 2, wpBatch], thR = (Max[midP] - Min[midP]) / 2, twoSMN, rhoMN, phiMN, rpN, gTN, radM},
        twoSMN = 2 * Sin[thM / 2];
        If[brMode === "inner" || twoSMN <= 1,
          rhoMN = twoSMN; phiMN = (thM - piNB) / 2;
          ,
          rhoMN = 1 / twoSMN; phiMN = (piNB - thM) / 2;
        ];
        rpN = FoldList[Times, rhoMN, ConstantArray[rhoMN, kMax - 1]];
        gTN = a2kB . (Cos[ks * thM] + rpN * Cos[ks * phiMN]);
        radM = Max[Interval[thR] * Interval[m1TrigUb]] + 10^-17;
        trigMid = Interval[gTN] + Interval[{-radM, radM}];
      ];
    ];
    gLb = Interval[Min[trigMid - Interval[m1TrigUb] * Interval[hU]]];
    If[brMode === "outer",
      With[{twoSO = 2 * Sin[thI / 2]},
        If[!(Min[twoSO] > 1), Throw["Outer cap must have 2 sin(th/2) > 1"]];
        gLb = Interval[Min[gLb + (1 - tIv / 2) * Log[twoSO]]];
      ];
    ];
    Do[
      r0 = polyReps[[j, 1]][thI];
      If[!(Max[r0] > 0), Throw["Zero upper bound in cap"]];
      gLb = Interval[Min[gLb - cIv[[j]] * Log[Interval[Max[r0]]] / 2]];
      , {j, 1, Length[polys]}];

    cI = Cos[thI]; sI = Sin[thI]; twoSI = 2 * Sin[thI / 2];
    phiInI = (thI - piIv) / 2; phiOutI = (piIv - thI) / 2;
    Which[
      brMode === "inner", rhoU = twoSI; cosPhiU = Cos[phiInI]; sinPhiU = Sin[phiInI];,
      brMode === "outer", rhoU = 1 / twoSI; cosPhiU = Cos[phiOutI]; sinPhiU = Sin[phiOutI];,
      True,
        rhoInI = twoSI; rhoOutI = 1 / twoSI;
        rhoU = Interval[{Min[Min[rhoInI], Min[rhoOutI]], Max[Max[rhoInI], Max[rhoOutI]]}];
        cosPhiU = Interval[{Min[Min[Cos[phiInI]], Min[Cos[phiOutI]]], Max[Max[Cos[phiInI]], Max[Cos[phiOutI]]]}];
        sinPhiU = Interval[{Min[Min[Sin[phiInI]], Min[Sin[phiOutI]]], Max[Max[Sin[phiInI]], Max[Sin[phiOutI]]]}];
    ];
    Do[
      xr = pReIv[[m]]; yi = pImIv[[m]];
      dZ1 = (cI - xr)^2 + (sI + yi)^2; dZ2 = (cI - xr)^2 + (sI - yi)^2;
      With[{uR = rhoU * cosPhiU, uI = rhoU * sinPhiU},
        dU1 = (1 - xr * uR + yi * uI)^2 + (xr * uI + yi * uR)^2;
        dU2 = (1 - xr * uR - yi * uI)^2 + (xr * uI - yi * uR)^2;
      ];
      If[!(Min[dZ1] > 0 && Min[dZ2] > 0 && Min[dU1] > 0 && Min[dU2] > 0), Throw["Pole denom <= 0 in cap"]];
      gLb = Interval[Min[gLb - bIv[[m]] * (Log[dZ1] + Log[dZ2] + Log[dU1] + Log[dU2]) / 4]];
      , {m, 1, Length[bRat]}];

    If[!(Min[gLb] > Max[reqGIv]), Throw["Cap certification failed around poly " <> ToString[rootIdx]]];
    gLb
  ];

  (* 4. Global min G certification via batched level-by-level Taylor-3 bisection *)
  tG0 = AbsoluteTime[];
  q0Hi = 1/100000; qPi3Lo = 104719750/100000000; qPi3Hi = 104719760/100000000;
  If[!(Max[toIv[qPi3Lo]] < Min[pi3Iv] && Max[pi3Iv] < Min[toIv[qPi3Hi]]), Throw["Bad pi/3 bracket"]];

  lbC = certifyCap[toIv[0], toIv[q0Hi], 1, "inner"];
  AppendTo[capsChecked, {"theta=0 (Q1)", N[Min[lbC], 8]}]; minGCert = lbC;

  lbC = certifyCap[toIv[qPi3Lo], toIv[qPi3Hi], 2, "straddle"];
  AppendTo[capsChecked, {"theta=pi/3 (Q2)", N[Min[lbC], 8]}];
  If[Min[lbC] < Min[minGCert], minGCert = lbC];

  If[Length[polys] >= 3,
    qP5Lo = 62831852/100000000; qP5Hi = 62831854/100000000;
    If[!(Max[toIv[qP5Lo]] < Min[piIv / 5] && Max[piIv / 5] < Min[toIv[qP5Hi]]), Throw["Bad pi/5 bracket"]];
    lbC = certifyCap[toIv[qP5Lo], toIv[qP5Hi], 3, "inner"];
    AppendTo[capsChecked, {"theta=pi/5 (Q3)", N[Min[lbC], 8]}];
    If[Min[lbC] < Min[minGCert], minGCert = lbC];

    q3P5Lo = 188495558/100000000; q3P5Hi = 188495561/100000000;
    If[!(Max[toIv[q3P5Lo]] < Min[3 * piIv / 5] && Max[3 * piIv / 5] < Min[toIv[q3P5Hi]]), Throw["Bad 3pi/5 bracket"]];
    lbC = certifyCap[toIv[q3P5Lo], toIv[q3P5Hi], 3, "outer"];
    AppendTo[capsChecked, {"theta=3pi/5 (Q3)", N[Min[lbC], 8]}];
    If[Min[lbC] < Min[minGCert], minGCert = lbC];

    arcs = {
      {"inner", toIv[q0Hi], toIv[qP5Lo]},
      {"inner", toIv[qP5Hi], toIv[qPi3Lo]},
      {"outer", toIv[qPi3Hi], toIv[q3P5Lo]},
      {"outer", toIv[q3P5Hi], piIv}
    };
    ,
    arcs = {
      {"inner", toIv[q0Hi], toIv[qPi3Lo]},
      {"outer", toIv[qPi3Hi], piIv}
    };
  ];

  Do[
    {branch, arcLo, arcHi} = arcSpec;
    m3TrigUb = If[branch === "inner", m3TrigIn, m3TrigOut];
    nInit = Max[8, Ceiling[N[Max[arcHi - arcLo], 16] / 0.015]];
    active = Table[{arcLo + (arcHi - arcLo) * (i - 1) / nInit, arcLo + (arcHi - arcLo) * i / nInit}, {i, 1, nInit}];
    depth = 0;

    While[Length[active] > 0,
      If[depth > maxDepth, maxDepth = depth];
      If[depth >= 36, Return[<|"passed" -> False, "reason" -> "Max bisection depth reached"|>]];
      nextActive = {};
      For[bStart = 1, bStart <= Length[active], bStart += batchSize,
        bEnd = Min[bStart + batchSize - 1, Length[active]];
        batch = active[[bStart ;; bEnd]];
        midIvs = Table[(batch[[kIdx, 1]] + batch[[kIdx, 2]]) / 2, {kIdx, 1, Length[batch]}];
        {gList, g1List, g2List} = evalGG1G2Batch[midIvs, branch];

        Do[
          aPt = batch[[kIdx, 1]]; bPt = batch[[kIdx, 2]]; mid = midIvs[[kIdx]];
          gm = gList[[kIdx]]; g1m = g1List[[kIdx]]; g2m = g2List[[kIdx]];
          If[Max[gm] < Min[reqGIv],
            Return[<|"passed" -> False, "reason" -> "Counterexample at th=" <> ToString[N[Min[mid], 12]] <> ": G <= " <> ToString[N[Max[gm], 15]]|>]];

          hUb = Max[(bPt - aPt) / 2];
          thIv = ivSpan[aPt, bPt];
          m3Val = boundGd3[thIv, branch, m3TrigUb];
          lbT3 = None;
          If[m3Val =!= $Failed,
            h2 = Interval[hUb]^2; h3 = h2 * Interval[hUb];
            rem3 = Max[(Interval[m3Val] * h3) / 6];
            g1Ub = ivAbsUb[g1m]; c2Lo = Min[g2m];
            qEnd = Min[-Interval[g1Ub] * Interval[hUb] + (Interval[c2Lo] * h2) / 2];
            qMin = If[c2Lo > 0,
              If[g1Ub >= Max[Interval[c2Lo] * Interval[hUb]], qEnd, Min[-Interval[g1Ub]^2 / (2 * Interval[c2Lo])]],
              qEnd
            ];
            With[{cand = Interval[Min[gm + Interval[qMin] - Interval[rem3]]]},
              If[Min[cand] > Max[reqGIv], lbT3 = cand];
            ];
          ];

          If[lbT3 =!= None,
            totalGPanels += 1;
            If[Min[lbT3] < Min[minGCert], minGCert = lbT3];
            ,
            AppendTo[nextActive, {aPt, mid}];
            AppendTo[nextActive, {mid, bPt}];
          ];
          , {kIdx, 1, Length[batch]}];
      ];
      active = nextActive;
      depth += 1;
    ];
    , {arcSpec, arcs}];

  tG1 = AbsoluteTime[];
  totalLb = Interval[Min[minGCert + enIv]];
  passed = TrueQ[Min[totalLb] > Max[targetIv]];

  If[verbose,
    Print["  [3/4] Global min G certified (", Round[tG1 - tG0, 0.01], "s, ", totalGPanels, " panels + ", Length[capsChecked], " caps, max_depth=", maxDepth, "):"];
    Print["        Caps: ", capsChecked];
    Print["        Certified min_G >= ", ToString[N[Min[minGCert], 16], InputForm]];
    Print["  [4/4] FINAL OUTWARD-ROUNDED TOTAL LOWER BOUND:"];
    Print["        C_{82a} >= ", ToString[N[Min[totalLb], 16], InputForm], " > ", ToString[Numerator[targetRat]], "/", ToString[Denominator[targetRat]], " = ", N[targetRat, 12], "  [PASS=", passed, "]"];
    Print["        Elapsed: ", Round[AbsoluteTime[] - t0, 0.01], "s"];
  ];

  <|
    "engine" -> "WolframScript 15.0 exact Rational + 30-digit outward Interval[...] (batched polar Bernstein-CC + symbolic D Taylor-3)",
    "passed" -> passed,
    "target_rational" -> ToString[Numerator[targetRat]] <> "/" <> ToString[Denominator[targetRat]],
    "B_exact" -> ToString[Numerator[bBudget]] <> "/" <> ToString[Denominator[bBudget]],
    "B_float" -> N[bBudget, 16],
    "I00_interval" -> {ToString[N[Min[i00], 18], InputForm], ToString[N[Max[i00], 18], InputForm]},
    "I01_interval" -> {ToString[N[Min[i01Iv], 18], InputForm], ToString[N[Max[i01Iv], 18], InputForm]},
    "energy_term_interval" -> {ToString[N[Min[enIv], 16], InputForm], ToString[N[Max[enIv], 16], InputForm]},
    "I01_cc_panels" -> nQPan,
    "I01_cc_evals" -> nQEv,
    "I01_analytic_err_bound" -> N[qErr, 10],
    "G_certified_panels" -> totalGPanels,
    "G_max_depth" -> maxDepth,
    "certified_min_G_lb" -> ToString[N[Min[minGCert], 18], InputForm],
    "certified_total_lb" -> ToString[N[Min[totalLb], 18], InputForm],
    "margin_above_target" -> N[Min[totalLb - targetIv], 10],
    "elapsed_seconds" -> Round[AbsoluteTime[] - t0, 0.01],
    "precomp" -> {i00, i01Iv, enIv, nQPan, nQEv, qErr}
  |>
]];

Print["========================================================================================"];
Print["ENGINE 2 (WOLFRAMSCRIPT 15.0 EXACT RATIONAL + TAYLOR-3 INTERVAL) — C_{82a} LB VERIFIER"];
Print["========================================================================================"];

certPath = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c82a_lb_cert.json";
cert = Import[certPath, "RawJSON"];
sha = FileHash[certPath, "SHA256", "HexString"];
Print["Certificate: ", certPath, " (SHA-256: ", sha, ")"];

Print["\n--- BENCHMARK SANITY CHECK (Zagier 2-poly baseline -> C_82a >= 0.2380) ---"];
benchCert = <|
  "polynomials_in_w_z_1_minus_z" -> Take[cert["polynomials_in_w_z_1_minus_z"], 2],
  "t_mass" -> "1/1000", "c_weights" -> {"1/4", "1/4"},
  "poisson_poles_xy" -> {}, "b_pole_weights" -> {}, "a_cos_weights" -> {}
|>;
bRes = certifyC82a[benchCert, 238/1000, True];
If[!TrueQ[bRes["passed"]], Print["BENCHMARK FAILED: ", bRes]; Exit[1]];
Print["  BENCHMARK PASS! (certified >= ", bRes["certified_total_lb"], ")"];

Print["\n--- MAIN WORLD RECORD #4 CERTIFICATION: C_{82a} >= 24983253/100000000 = 0.24983253 ---"];
targetRat = parseRat[cert["claimed_certified_bound_rational"]];
mainRes = certifyC82a[cert, targetRat, True];
If[!TrueQ[mainRes["passed"]], Print["MAIN CERTIFICATION FAILED: ", mainRes]; Exit[1]];

Print["\n--- ADVERSARIAL NEGATIVE CONTROLS (4/4 MUST REJECT) ---"];
nc1 = certifyC82a[cert, 24983255/100000000, False, mainRes["precomp"]];
Print["  NC1 (overclaimed target 0.24983255): rejected=", !TrueQ[nc1["passed"]], " | ", Lookup[nc1, "reason", ""]];
If[TrueQ[nc1["passed"]], Exit[2]];

cNC2 = cert;
cNC2["poisson_poles_xy"] = ReplacePart[cNC2["poisson_poles_xy"], 1 -> <|"re" -> "9/10", "im" -> "6/10"|>];
nc2 = certifyC82a[cNC2, targetRat, False];
Print["  NC2 (pole outside unit disk):       rejected=", !TrueQ[nc2["passed"]], " | ", Lookup[nc2, "reason", ""]];
If[TrueQ[nc2["passed"]], Exit[2]];

cNC3 = cert;
cNC3["c_weights"] = ReplacePart[cNC3["c_weights"], 1 -> "9/10"];
nc3 = certifyC82a[cNC3, targetRat, False];
Print["  NC3 (budget B >= 1):                rejected=", !TrueQ[nc3["passed"]], " | ", Lookup[nc3, "reason", ""]];
If[TrueQ[nc3["passed"]], Exit[2]];

cNC4 = cert;
a1Bad = parseRat[cert["a_cos_weights"][[1]]] + 1/100;
cNC4["a_cos_weights"] = ReplacePart[cNC4["a_cos_weights"], 1 -> ToString[Numerator[a1Bad]] <> "/" <> ToString[Denominator[a1Bad]]];
nc4 = certifyC82a[cNC4, targetRat, False];
Print["  NC4 (corrupted a_1 by +0.01):       rejected=", !TrueQ[nc4["passed"]], " | ", Lookup[nc4, "reason", ""]];
If[TrueQ[nc4["passed"]], Exit[2]];

receiptOut = KeyDrop[mainRes, "precomp"];
receiptOut["certificate_sha256"] = sha;
receiptOut["benchmark_2poly_lb"] = bRes["certified_total_lb"];
receiptOut["negative_controls"] = <|
  "NC1_overclaim" -> <|"rejected" -> True, "reason" -> Lookup[nc1, "reason", ""]|>,
  "NC2_pole_outside_D" -> <|"rejected" -> True, "reason" -> Lookup[nc2, "reason", ""]|>,
  "NC3_budget_ge_1" -> <|"rejected" -> True, "reason" -> Lookup[nc3, "reason", ""]|>,
  "NC4_corrupted_a1" -> <|"rejected" -> True, "reason" -> Lookup[nc4, "reason", ""]|>
|>;

outPath = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c82a_wolfram_receipt.json";
Export[outPath, receiptOut, "RawJSON"];
Print["\nALL WOLFRAMSCRIPT CHECKS PASSED! Saved receipt to ", outPath];
Exit[0];
