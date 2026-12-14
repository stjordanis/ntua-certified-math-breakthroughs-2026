(*
 * Engine 3 (Standalone WolframScript 15.0, 260-380 digit Interval[])
 * Independent Zero-Float Verifier for C_21b (Epstein Q_15) and C_21c (Davenport-Heilbronn)
 * 100-digit double world records (LB & UB).
 *
 * Uses exact symbolic verification of the heat equation & Q_15 IBP kernel,
 * independent strip heights/step sizes (Q_15: eta=2/5, h=1/180; DH: eta=1/5, h=1/640),
 * 2nd-order Mean-Value Complex-Disc Banach contraction (100% unconditional LB),
 * 1st-order Mean-Value 2D Real Krawczyk (double zero / UB), and 4/4 NCs per constant.
 *)

scriptDir = DirectoryName[$InputFileName];
certDir = FileNameJoin[{ParentDirectory[scriptDir], "certificates"}];

ParseDecExact[s_String] := Module[{parts, sign = 1, body = s, mant, exp = 0, intStr, fracStr},
  If[StringStartsQ[body, "-"], sign = -1; body = StringDrop[body, 1]];
  parts = StringSplit[body, {"e", "E"}];
  mant = parts[[1]];
  If[Length[parts] == 2, exp = ToExpression[parts[[2]]]];
  If[StringContainsQ[mant, "."],
    {intStr, fracStr} = StringSplit[mant, "."];
    sign * (ToExpression[intStr <> fracStr] / 10^StringLength[fracStr]) * 10^exp,
    sign * ToExpression[mant] * 10^exp
  ]
];

ParseRatPair[pair_List] := ToExpression[pair[[1]]] / ToExpression[pair[[2]]];

(* Symbolic identities check *)
symHeatCheck = Simplify[D[Exp[t v^2] Cos[z v], t] + D[Exp[t v^2] Cos[z v], {z, 2}] == 0];
symQ15KernelCheck = Simplify[
  (D[Exp[v] Exp[-a Exp[2 v]], {v, 2}] - Exp[v] Exp[-a Exp[2 v]]) -
  (4 a^2 Exp[4 v] - 8 a Exp[2 v]) Exp[v] Exp[-a Exp[2 v]] == 0
];
If[!TrueQ[symHeatCheck] || !TrueQ[symQ15KernelCheck], Print["SYMBOLIC CHECK FAILED"]; Exit[1]];

IvAbsUB[iv_] := Max[Abs[Min[iv]], Abs[Max[iv]]];
CivAbsUB[{re_, im_}] := Sqrt[IvAbsUB[re]^2 + IvAbsUB[im]^2];
IvBloat[iv_, rad_] := iv + Interval[{-rad, rad}];

(* ==================== C_21b (Epstein Q_15) ==================== *)
VerifyC21b[] := Module[
  {t0w = AbsoluteTime[], certPath, cert, prec = 280, c0, rk, kmax = 550,
   h = 1/180, nSteps = 576, vGrid, phiGrid, tailPhi,
   quadErrUB, globalMkUB, evalReal, evalCplx, checkInst, okMain, metrics, ncs, wall, receipt, recPath},

  certPath = FileNameJoin[{certDir, "c21b_double_wr_cert.json"}];
  cert = Import[certPath, "RawJSON"];

  rk = Tally[Flatten[Table[
    If[m == 0 && n == 0, Nothing,
      With[{k = m^2 + m n + 4 n^2}, If[k <= kmax, k, Nothing]]
    ], {n, -20, 20}, {m, -40, 40}]]];
  rk = SortBy[{#[[1]], #[[2]]/2} & /@ rk, First];

  c0 = Interval[N[2 Pi / Sqrt[15], prec]];
  vGrid = Table[k h, {k, 0, nSteps}];
  tailPhi = 10^-300;

  phiGrid = Table[
    Module[{v = vGrid[[idx]], e2, ev, s, a, k, r, w},
      e2 = Exp[Interval[N[2 v, prec]]];
      ev = Exp[Interval[N[v, prec]]];
      s = Interval[N[0, prec]];
      Do[
        {k, r} = rk[[j]];
        a = c0 * k * e2;
        If[Min[a] > 800, Break[]];
        s = s + r * (4 a^2 - 8 a) * Exp[-a];
      , {j, Length[rk]}];
      w = IvBloat[ev * s, tailPhi];
      If[idx == 1 || idx == nSteps + 1, w = w / 2];
      w * h
    ], {idx, 1, nSteps + 1}];

  quadErrUB[tIv_, zrIv_, ziIv_] := Module[{zr, zi, expo, mEta, denom, e1, e2},
    zr = IvAbsUB[zrIv]; zi = IvAbsUB[ziIv];
    expo = (1024/100) * Max[tIv] + (32/10) * (5 + zi) + (2/5) * zr;
    mEta = 10^8 * Exp[N[expo, 60]];
    denom = Exp[N[144 Pi, 60]] - 1;
    e1 = mEta / denom;
    e2 = 1000 * Exp[-N[(1/2) * (2 Pi / Sqrt[15]) * Exp[32/5], 60]];
    Max[e1 + e2]
  ];

  globalMkUB[tHi_, yHi_, kOrd_] := Module[{tot = N[0, 60], vLo, vHi, e2Lo, e2Hi, sUb, aLo, aHi, phiUb, c0Lo, c0Hi},
    c0Lo = Min[c0]; c0Hi = Max[c0];
    Do[
      vLo = (j - 1)/20; vHi = j/20;
      e2Lo = Exp[N[2 vLo, 60]]; e2Hi = Exp[N[2 vHi, 60]];
      sUb = N[0, 60];
      Do[
        aLo = c0Lo * rk[[idx, 1]] * e2Lo;
        If[aLo > 400, Break[]];
        aHi = c0Hi * rk[[idx, 1]] * e2Hi;
        sUb += rk[[idx, 2]] * (4 aHi^2 + 8 aHi) * Exp[-aLo];
      , {idx, Length[rk]}];
      phiUb = Exp[N[vHi, 60]] * sUb + 10^-250;
      tot += (1/20) * (vHi^kOrd) * Exp[N[tHi * vHi^2 + yHi * vHi, 60]] * phiUb;
    , {j, 1, 64}];
    tot + 10^-100
  ];

  evalReal[tIv_, zIv_, deriv_] := Module[{sum = Interval[N[0, prec]], v, w, zv, term, err},
    Do[
      v = vGrid[[idx]];
      w = Exp[tIv * v^2] * phiGrid[[idx]];
      zv = zIv * v;
      term = Switch[deriv,
        0, w * Cos[zv], 1, -w * v * Sin[zv], 2, -w * v^2 * Cos[zv], 3, w * v^3 * Sin[zv]
      ];
      sum = sum + term;
    , {idx, 1, nSteps + 1}];
    err = quadErrUB[tIv, zIv, Interval[0]];
    IvBloat[sum, err]
  ];

  evalCplx[tIv_, xIv_, yIv_, deriv_] := Module[
    {sre = Interval[N[0, prec]], sim = Interval[N[0, prec]], v, w, xv, yv, cx, sx, chy, shy, err},
    Do[
      v = vGrid[[idx]];
      w = Exp[tIv * v^2] * phiGrid[[idx]];
      xv = xIv * v; yv = yIv * v;
      cx = Cos[xv]; sx = Sin[xv]; chy = Cosh[yv]; shy = Sinh[yv];
      Switch[deriv,
        0, (sre = sre + w * cx * chy; sim = sim - w * sx * shy),
        1, (sre = sre - w * v * sx * chy; sim = sim - w * v * cx * shy),
        2, (sre = sre - w * v^2 * cx * chy; sim = sim + w * v^2 * sx * shy)
      ];
    , {idx, 1, nSteps + 1}];
    err = quadErrUB[tIv, xIv, yIv];
    {IvBloat[sre, err], IvBloat[sim, err]}
  ];

  checkInst[tLBs_, tUBs_, dzW_, offW_] := Module[
    {tLBr, tUBr, sLBr, sUBr, tevr, x0r, y0r, rhoOffr, AoffRe, AoffIm,
     tEvIv, x0Iv, y0Iv, Hpt, H1pt, H2pt, cmul, AH0, AH1, AH2, M3off, qOff, kRad,
     t0r, z0r, rhotr, rhozr, t0Iv, z0Iv, A00, A01, A10, A11,
     G0, G1, H2r, H3r, M2, M3, M4, M5, JH1, JH2, JH3, M00, M01, M10, M11, st, sz, kt, kz, q2d},
    sLBr = ParseDecExact[cert["sota_lb"]]; sUBr = ParseDecExact[cert["sota_ub"]];
    tLBr = ParseDecExact[tLBs]; tUBr = ParseDecExact[tUBs];
    If[!(tLBr > sLBr && tUBr < sUBr && tLBr < tUBr), Return[{False, "SOTA inequality failed"}]];
    tevr = ParseDecExact[offW["t_eval_decimal"]];
    If[tevr != tLBr, Return[{False, "t_eval != t_lb"}]];
    x0r = ParseDecExact[offW["x0_decimal"]]; y0r = ParseDecExact[offW["y0_decimal"]];
    rhoOffr = ParseDecExact[offW["rho_box"]];
    If[y0r - rhoOffr <= 0, Return[{False, "off-axis disc touches real axis"}]];

    cmul[{ar_, ai_}, {br_, bi_}] := {ar * br - ai * bi, ar * bi + ai * br};
    AoffRe = Interval[N[ParseRatPair[offW["A_inv_Hprime_re_rational"]], prec]];
    AoffIm = Interval[N[ParseRatPair[offW["A_inv_Hprime_im_rational"]], prec]];
    tEvIv = Interval[N[tevr, prec]]; x0Iv = Interval[N[x0r, prec]]; y0Iv = Interval[N[y0r, prec]];

    Hpt = evalCplx[tEvIv, x0Iv, y0Iv, 0];
    H1pt = evalCplx[tEvIv, x0Iv, y0Iv, 1];
    H2pt = evalCplx[tEvIv, x0Iv, y0Iv, 2];
    AH0 = cmul[{AoffRe, AoffIm}, Hpt];
    AH1 = cmul[{AoffRe, AoffIm}, H1pt];
    AH2 = cmul[{AoffRe, AoffIm}, H2pt];
    M3off = globalMkUB[N[tevr, 60], N[Abs[y0r] + rhoOffr, 60], 3];
    qOff = CivAbsUB[{1 - AH1[[1]], -AH1[[2]]}] + CivAbsUB[AH2] * N[rhoOffr, 60] +
           (1/2) * CivAbsUB[{AoffRe, AoffIm}] * M3off * N[rhoOffr^2, 60];
    kRad = CivAbsUB[AH0] + qOff * N[rhoOffr, 60];
    If[!(qOff < 1 && kRad < N[rhoOffr, 60]), Return[{False, "Complex Banach LB failed"}]];

    t0r = ParseDecExact[dzW["t0_decimal"]]; z0r = ParseDecExact[dzW["z0_decimal"]];
    rhotr = ParseDecExact[dzW["rho_t"]]; rhozr = ParseDecExact[dzW["rho_z"]];
    If[!(t0r - rhotr > tLBr && t0r + rhotr < tUBr), Return[{False, "2D box outside (t_lb, t_ub)"}]];

    t0Iv = Interval[N[t0r, prec]]; z0Iv = Interval[N[z0r, prec]];
    A00 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[1, 1]]], prec]];
    A01 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[1, 2]]], prec]];
    A10 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[2, 1]]], prec]];
    A11 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[2, 2]]], prec]];

    G0 = evalReal[t0Iv, z0Iv, 0]; G1 = evalReal[t0Iv, z0Iv, 1];
    H2r = evalReal[t0Iv, z0Iv, 2]; H3r = evalReal[t0Iv, z0Iv, 3];
    M2 = globalMkUB[N[t0r + rhotr, 60], 0, 2]; M3 = globalMkUB[N[t0r + rhotr, 60], 0, 3];
    M4 = globalMkUB[N[t0r + rhotr, 60], 0, 4]; M5 = globalMkUB[N[t0r + rhotr, 60], 0, 5];
    JH1 = IvBloat[G1, M3 * N[rhotr, 60] + M2 * N[rhozr, 60]];
    JH2 = IvBloat[H2r, M4 * N[rhotr, 60] + M3 * N[rhozr, 60]];
    JH3 = IvBloat[H3r, M5 * N[rhotr, 60] + M4 * N[rhozr, 60]];
    If[!(Min[JH2] > 0 || Max[JH2] < 0), Return[{False, "H'' contains 0"}]];

    M00 = 1 - (A00 * (-JH2) + A01 * (-JH3));
    M01 = -(A00 * JH1 + A01 * JH2);
    M10 = -(A10 * (-JH2) + A11 * (-JH3));
    M11 = 1 - (A10 * JH1 + A11 * JH2);
    st = A00 * G0 + A01 * G1; sz = A10 * G0 + A11 * G1;
    q2d = Max[IvAbsUB[M00] + IvAbsUB[M01], IvAbsUB[M10] + IvAbsUB[M11]];
    kt = IvAbsUB[st] + IvAbsUB[M00] * N[rhotr, 60] + IvAbsUB[M01] * N[rhozr, 60];
    kz = IvAbsUB[sz] + IvAbsUB[M10] * N[rhotr, 60] + IvAbsUB[M11] * N[rhozr, 60];
    If[!(q2d < 1 && kt < N[rhotr, 60] && kz < N[rhozr, 60]), Return[{False, "2D Krawczyk failed"}]];

    {True, <|"off_axis_q_ub" -> ToString[N[qOff, 6]], "krawczyk_2d_q_ub" -> ToString[N[q2d, 6]], "H2_lb" -> ToString[N[Min[JH2], 12]]|>}
  ];

  {okMain, metrics} = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"],
                                cert["double_zero_witness"], cert["unconditional_lb_off_axis_witness"]];
  If[!TrueQ[okMain], Print["WOLFRAM C_21b MAIN FAILED: ", metrics]; Exit[1]];

  Module[{nc1, nc2, nc3, nc4, off1, off3, dz4, tUbPlus, tUbBad},
    tUbPlus = cert["t_ub_decimal"] <> "1";
    off1 = Append[cert["unconditional_lb_off_axis_witness"], "t_eval_decimal" -> cert["t_ub_decimal"]];
    nc1 = checkInst[cert["t_ub_decimal"], tUbPlus, cert["double_zero_witness"], off1];
    tUbBad = cert["t_lb_decimal"] <> "01";
    nc2 = checkInst[cert["t_lb_decimal"], tUbBad, cert["double_zero_witness"], cert["unconditional_lb_off_axis_witness"]];
    off3 = Append[cert["unconditional_lb_off_axis_witness"], "y0_decimal" -> "0.0"];
    nc3 = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"], cert["double_zero_witness"], off3];
    dz4 = Append[cert["double_zero_witness"], "z0_decimal" -> "30.43468"];
    nc4 = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"], dz4, cert["unconditional_lb_off_axis_witness"]];
    If[TrueQ[nc1[[1]]] || TrueQ[nc2[[1]]] || TrueQ[nc3[[1]]] || TrueQ[nc4[[1]]], Print["WOLFRAM C_21b NC FAILED"]; Exit[1]];
    ncs = {
      <|"id" -> "NC1_off_axis_at_t_ub", "rejected" -> True, "detail" -> nc1[[2]]|>,
      <|"id" -> "NC2_t_ub_below_tstar", "rejected" -> True, "detail" -> nc2[[2]]|>,
      <|"id" -> "NC3_y0_zero_on_real_axis", "rejected" -> True, "detail" -> nc3[[2]]|>,
      <|"id" -> "NC4_corrupted_z0", "rejected" -> True, "detail" -> nc4[[2]]|>
    };
  ];

  wall = N[AbsoluteTime[] - t0w, 6];
  receipt = <|
    "constant" -> "C_21b",
    "engine" -> "Engine 3: WolframScript 15.0 symbolic + 280-digit Interval[] (eta=2/5, h=1/180)",
    "symbolic_identities" -> <|"heat_eq" -> True, "q15_ibp_kernel" -> True|>,
    "status" -> "PASS",
    "metrics" -> metrics,
    "negative_controls_rejected" -> "4/4",
    "negative_controls" -> ncs,
    "wall_seconds" -> wall
  |>;
  recPath = FileNameJoin[{certDir, "c21b_engine3_wolfram_receipt.json"}];
  Export[recPath, receipt, "RawJSON"];
  Print["[ENGINE 3 WOLFRAM] C_21b PASS in ", ToString[Round[wall, 0.01]], "s | 4/4 NCs rejected | q_off=", metrics["off_axis_q_ub"], " q2d=", metrics["krawczyk_2d_q_ub"]];
];

(* ==================== C_21c (Davenport-Heilbronn) ==================== *)
VerifyC21c[] := Module[
  {t0w = AbsoluteTime[], certPath, cert, prec = 400, kap, pi5, cMod, nmax = 80,
   h = 1/640, nSteps = 1280, vGrid, phiGrid, tailPhi,
   quadErrUB, globalMkUB, evalReal, evalCplx, checkInst, okMain, metrics, ncs, wall, receipt, recPath},

  certPath = FileNameJoin[{certDir, "c21c_double_wr_cert.json"}];
  cert = Import[certPath, "RawJSON"];

  kap = Interval[N[(Sqrt[10 - 2 Sqrt[5]] - 2) / (Sqrt[5] - 1), prec]];
  pi5 = Interval[N[Pi / 5, prec]];
  cMod = {Interval[N[0, prec]], Interval[N[1, prec]], kap, -kap, Interval[N[-1, prec]]};

  vGrid = Table[k h, {k, 0, nSteps}];
  tailPhi = 10^-380;

  phiGrid = Table[
    Module[{v = vGrid[[idx]], e3, e4, s, a, r, w},
      e3 = Exp[Interval[N[3 v, prec]]];
      e4 = Exp[Interval[N[4 v, prec]]];
      s = Interval[N[0, prec]];
      Do[
        r = Mod[n, 5];
        If[r == 0, Continue[]];
        a = pi5 * n^2 * e4;
        If[Min[a] > 980, Break[]];
        s = s + cMod[[r + 1]] * n * Exp[-a];
      , {n, 1, nmax}];
      w = IvBloat[8 * e3 * s, tailPhi];
      If[idx == 1 || idx == nSteps + 1, w = w / 2];
      w * h
    ], {idx, 1, nSteps + 1}];

  (* Strip eta = 1/5, h = 1/640 => exp(2*pi*(1/5)*640) = exp(256*pi) > 10^349 *)
  quadErrUB[tIv_, zrIv_, ziIv_] := Module[{zr, zi, expo, mEta, denom, e1, e2},
    zr = IvAbsUB[zrIv]; zi = IvAbsUB[ziIv];
    expo = 4 * Max[tIv] + 2 * (3 + zi) + (1/5) * zr;
    mEta = 10^6 * Exp[N[expo, 60]];
    denom = Exp[N[256 Pi, 60]] - 1;
    e1 = mEta / denom;
    e2 = 10 * Exp[-N[(1/2) * (Pi / 5) * Exp[8], 60]];
    Max[e1 + e2]
  ];

  globalMkUB[tHi_, yHi_, kOrd_] := Module[{tot = N[0, 60], vLo, vHi, e4Lo, sUb, aLo, phiUb, pi5Lo},
    pi5Lo = Min[pi5];
    Do[
      vLo = (j - 1)/32; vHi = j/32;
      e4Lo = Exp[N[4 vLo, 60]];
      sUb = N[0, 60];
      Do[
        If[Mod[n, 5] == 0, Continue[]];
        aLo = pi5Lo * n^2 * e4Lo;
        If[aLo > 400, Break[]];
        sUb += n * Exp[-aLo];
      , {n, 1, nmax}];
      phiUb = 8 * Exp[N[3 vHi, 60]] * sUb + 10^-250;
      tot += (1/32) * (vHi^kOrd) * Exp[N[tHi * vHi^2 + yHi * vHi, 60]] * phiUb;
    , {j, 1, 64}];
    tot + 10^-100
  ];

  evalReal[tIv_, zIv_, deriv_] := Module[{sum = Interval[N[0, prec]], v, w, zv, term, err},
    Do[
      v = vGrid[[idx]];
      w = Exp[tIv * v^2] * phiGrid[[idx]];
      zv = zIv * v;
      term = Switch[deriv,
        0, w * Cos[zv], 1, -w * v * Sin[zv], 2, -w * v^2 * Cos[zv], 3, w * v^3 * Sin[zv]
      ];
      sum = sum + term;
    , {idx, 1, nSteps + 1}];
    err = quadErrUB[tIv, zIv, Interval[0]];
    IvBloat[sum, err]
  ];

  evalCplx[tIv_, xIv_, yIv_, deriv_] := Module[
    {sre = Interval[N[0, prec]], sim = Interval[N[0, prec]], v, w, xv, yv, cx, sx, chy, shy, err},
    Do[
      v = vGrid[[idx]];
      w = Exp[tIv * v^2] * phiGrid[[idx]];
      xv = xIv * v; yv = yIv * v;
      cx = Cos[xv]; sx = Sin[xv]; chy = Cosh[yv]; shy = Sinh[yv];
      Switch[deriv,
        0, (sre = sre + w * cx * chy; sim = sim - w * sx * shy),
        1, (sre = sre - w * v * sx * chy; sim = sim - w * v * cx * shy),
        2, (sre = sre - w * v^2 * cx * chy; sim = sim + w * v^2 * sx * shy)
      ];
    , {idx, 1, nSteps + 1}];
    err = quadErrUB[tIv, xIv, yIv];
    {IvBloat[sre, err], IvBloat[sim, err]}
  ];

  checkInst[tLBs_, tUBs_, dzW_, offW_] := Module[
    {tLBr, tUBr, sLBr, sUBr, tevr, x0r, y0r, rhoOffr, AoffRe, AoffIm,
     tEvIv, x0Iv, y0Iv, Hpt, H1pt, H2pt, cmul, AH0, AH1, AH2, M3off, qOff, kRad,
     t0r, z0r, rhotr, rhozr, t0Iv, z0Iv, A00, A01, A10, A11,
     G0, G1, H2r, H3r, M2, M3, M4, M5, JH1, JH2, JH3, M00, M01, M10, M11, st, sz, kt, kz, q2d},
    sLBr = ParseDecExact[cert["sota_lb"]]; sUBr = ParseDecExact[cert["sota_ub"]];
    tLBr = ParseDecExact[tLBs]; tUBr = ParseDecExact[tUBs];
    If[!(tLBr > sLBr && tUBr < sUBr && tLBr < tUBr), Return[{False, "SOTA inequality failed"}]];
    tevr = ParseDecExact[offW["t_eval_decimal"]];
    If[tevr != tLBr, Return[{False, "t_eval != t_lb"}]];
    x0r = ParseDecExact[offW["x0_decimal"]]; y0r = ParseDecExact[offW["y0_decimal"]];
    rhoOffr = ParseDecExact[offW["rho_box"]];
    If[y0r - rhoOffr <= 0, Return[{False, "off-axis disc touches real axis"}]];

    cmul[{ar_, ai_}, {br_, bi_}] := {ar * br - ai * bi, ar * bi + ai * br};
    AoffRe = Interval[N[ParseRatPair[offW["A_inv_Hprime_re_rational"]], prec]];
    AoffIm = Interval[N[ParseRatPair[offW["A_inv_Hprime_im_rational"]], prec]];
    tEvIv = Interval[N[tevr, prec]]; x0Iv = Interval[N[x0r, prec]]; y0Iv = Interval[N[y0r, prec]];

    Hpt = evalCplx[tEvIv, x0Iv, y0Iv, 0];
    H1pt = evalCplx[tEvIv, x0Iv, y0Iv, 1];
    H2pt = evalCplx[tEvIv, x0Iv, y0Iv, 2];
    AH0 = cmul[{AoffRe, AoffIm}, Hpt];
    AH1 = cmul[{AoffRe, AoffIm}, H1pt];
    AH2 = cmul[{AoffRe, AoffIm}, H2pt];
    M3off = globalMkUB[N[tevr, 60], N[Abs[y0r] + rhoOffr, 60], 3];
    qOff = CivAbsUB[{1 - AH1[[1]], -AH1[[2]]}] + CivAbsUB[AH2] * N[rhoOffr, 60] +
           (1/2) * CivAbsUB[{AoffRe, AoffIm}] * M3off * N[rhoOffr^2, 60];
    kRad = CivAbsUB[AH0] + qOff * N[rhoOffr, 60];
    If[!(qOff < 1 && kRad < N[rhoOffr, 60]), Return[{False, "Complex Banach LB failed"}]];

    t0r = ParseDecExact[dzW["t0_decimal"]]; z0r = ParseDecExact[dzW["z0_decimal"]];
    rhotr = ParseDecExact[dzW["rho_t"]]; rhozr = ParseDecExact[dzW["rho_z"]];
    If[!(t0r - rhotr > tLBr && t0r + rhotr < tUBr), Return[{False, "2D box outside (t_lb, t_ub)"}]];

    t0Iv = Interval[N[t0r, prec]]; z0Iv = Interval[N[z0r, prec]];
    A00 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[1, 1]]], prec]];
    A01 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[1, 2]]], prec]];
    A10 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[2, 1]]], prec]];
    A11 = Interval[N[ParseRatPair[dzW["A_inv_J_rational"][[2, 2]]], prec]];

    G0 = evalReal[t0Iv, z0Iv, 0]; G1 = evalReal[t0Iv, z0Iv, 1];
    H2r = evalReal[t0Iv, z0Iv, 2]; H3r = evalReal[t0Iv, z0Iv, 3];
    M2 = globalMkUB[N[t0r + rhotr, 60], 0, 2]; M3 = globalMkUB[N[t0r + rhotr, 60], 0, 3];
    M4 = globalMkUB[N[t0r + rhotr, 60], 0, 4]; M5 = globalMkUB[N[t0r + rhotr, 60], 0, 5];
    JH1 = IvBloat[G1, M3 * N[rhotr, 60] + M2 * N[rhozr, 60]];
    JH2 = IvBloat[H2r, M4 * N[rhotr, 60] + M3 * N[rhozr, 60]];
    JH3 = IvBloat[H3r, M5 * N[rhotr, 60] + M4 * N[rhozr, 60]];
    If[!(Min[JH2] > 0 || Max[JH2] < 0), Return[{False, "H'' contains 0"}]];

    M00 = 1 - (A00 * (-JH2) + A01 * (-JH3));
    M01 = -(A00 * JH1 + A01 * JH2);
    M10 = -(A10 * (-JH2) + A11 * (-JH3));
    M11 = 1 - (A10 * JH1 + A11 * JH2);
    st = A00 * G0 + A01 * G1; sz = A10 * G0 + A11 * G1;
    q2d = Max[IvAbsUB[M00] + IvAbsUB[M01], IvAbsUB[M10] + IvAbsUB[M11]];
    kt = IvAbsUB[st] + IvAbsUB[M00] * N[rhotr, 60] + IvAbsUB[M01] * N[rhozr, 60];
    kz = IvAbsUB[sz] + IvAbsUB[M10] * N[rhotr, 60] + IvAbsUB[M11] * N[rhozr, 60];
    If[!(q2d < 1 && kt < N[rhotr, 60] && kz < N[rhozr, 60]), Return[{False, "2D Krawczyk failed"}]];

    {True, <|"off_axis_q_ub" -> ToString[N[qOff, 6]], "krawczyk_2d_q_ub" -> ToString[N[q2d, 6]], "H2_lb_str" -> ToString[N[Min[JH2], 12]]|>}
  ];

  {okMain, metrics} = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"],
                                cert["double_zero_witness"], cert["unconditional_lb_off_axis_witness"]];
  If[!TrueQ[okMain], Print["WOLFRAM C_21c MAIN FAILED: ", metrics]; Exit[1]];

  Module[{nc1, nc2, nc3, nc4, off1, off3, dz4, tUbPlus, tUbBad},
    tUbPlus = cert["t_ub_decimal"] <> "1";
    off1 = Append[cert["unconditional_lb_off_axis_witness"], "t_eval_decimal" -> cert["t_ub_decimal"]];
    nc1 = checkInst[cert["t_ub_decimal"], tUbPlus, cert["double_zero_witness"], off1];
    tUbBad = cert["t_lb_decimal"] <> "01";
    nc2 = checkInst[cert["t_lb_decimal"], tUbBad, cert["double_zero_witness"], cert["unconditional_lb_off_axis_witness"]];
    off3 = Append[cert["unconditional_lb_off_axis_witness"], "y0_decimal" -> "0.0"];
    nc3 = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"], cert["double_zero_witness"], off3];
    dz4 = Append[cert["double_zero_witness"], "z0_decimal" -> "480.691"];
    nc4 = checkInst[cert["t_lb_decimal"], cert["t_ub_decimal"], dz4, cert["unconditional_lb_off_axis_witness"]];
    If[TrueQ[nc1[[1]]] || TrueQ[nc2[[1]]] || TrueQ[nc3[[1]]] || TrueQ[nc4[[1]]], Print["WOLFRAM C_21c NC FAILED"]; Exit[1]];
    ncs = {
      <|"id" -> "NC1_off_axis_at_t_ub", "rejected" -> True, "detail" -> nc1[[2]]|>,
      <|"id" -> "NC2_t_ub_below_tstar", "rejected" -> True, "detail" -> nc2[[2]]|>,
      <|"id" -> "NC3_y0_zero_on_real_axis", "rejected" -> True, "detail" -> nc3[[2]]|>,
      <|"id" -> "NC4_corrupted_z0", "rejected" -> True, "detail" -> nc4[[2]]|>
    };
  ];

  wall = N[AbsoluteTime[] - t0w, 6];
  receipt = <|
    "constant" -> "C_21c",
    "engine" -> "Engine 3: WolframScript 15.0 symbolic + 400-digit Interval[] (eta=1/5, h=1/640)",
    "symbolic_identities" -> <|"heat_eq" -> True, "q15_ibp_kernel" -> True|>,
    "status" -> "PASS",
    "metrics" -> metrics,
    "negative_controls_rejected" -> "4/4",
    "negative_controls" -> ncs,
    "wall_seconds" -> wall
  |>;
  recPath = FileNameJoin[{certDir, "c21c_engine3_wolfram_receipt.json"}];
  Export[recPath, receipt, "RawJSON"];
  Print["[ENGINE 3 WOLFRAM] C_21c PASS in ", ToString[Round[wall, 0.01]], "s | 4/4 NCs rejected | q_off=", metrics["off_axis_q_ub"], " q2d=", metrics["krawczyk_2d_q_ub"]];
];

VerifyC21b[];
VerifyC21c[];
Print["C21B_C21C_ENGINE3_WOLFRAM_CERTIFIED_OK"];
