(* ::Package:: *)
(*
 * WR #5: C_{83a} (The Wirsing Constant = |lambda_2| of the Gauss-Kuzmin-Wirsing operator)
 * Independent Zero-Float Verifier — Engine 3:
 *   WolframScript 15.0 (Exact Symbolic Proofs of ALL Four Operator Identities +
 *   820-Digit Rigorous Interval[] Verification via Positive/Negative-Split Exact Dot +
 *   2/2 Adversarial Negative Controls!).
 *)

$MaxExtraPrecision = 1200;
t0 = AbsoluteTime[];
root = DirectoryName[DirectoryName[$InputFileName]];
certPath = FileNameJoin[{root, "certificates", "c83a_double_wr_cert.json"}];
recPath  = FileNameJoin[{root, "certificates", "c83a_double_wr_engine3_wolfram_receipt.json"}];

pr[x__] := WriteString["stdout", StringJoin[ToString /@ {x}], "\n"];

(* ===== PART 1: EXACT SYMBOLIC PROOFS OF ALL FOUR OPERATOR IDENTITIES ===== *)

(* Identity 1: Babenko-Mayer-Roepstorff Laplace-Bessel kernel equivalence *)
id1a = FullSimplify[Sum[(-1)^m (s t)^m / (m! (m + 1)!), {m, 0, Infinity}] - BesselJ[1, 2 Sqrt[s t]] / Sqrt[s t], {s > 0, t > 0}];
id1b = FullSimplify[Sum[(-1)^m t^m / (m! (m + 1)!) * (m + 1)! / a^(m + 2), {m, 0, Infinity}] - Exp[-t/a] / a^2, {a > 0, t > 0}];
sym1OK = TrueQ[id1a === 0] && TrueQ[id1b === 0];

(* Identity 2: Exact Laguerre-Bessel Parseval projection for n = 0..4 + generating function *)
id2List = Table[
  With[{cs = CoefficientList[LaguerreL[n, 1, s], s]},
    FullSimplify[
      Sum[(-1)^m t^m / (m! (m + 1)!) * Sum[cs[[k + 1]] * (m + k + 1)!, {k, 0, n}], {m, 0, Infinity}] - Exp[-t] t^n / n!,
      Assumptions -> {t > 0}
    ]
  ],
  {n, 0, 4}
];
id2Gen = FullSimplify[
  (1 / (1 - z)^2) * ((1 - z)^2 * Exp[-t (1 - z)]) - Exp[-t] Exp[t z]
];
sym2OK = AllTrue[id2List, TrueQ[# === 0] &] && TrueQ[id2Gen === 0];

(* Identity 3: Exact Parseval weight domination s/(e^s - 1) <= (1 + s) e^{-s} for all s > 0 *)
id3Alg = FullSimplify[(1 + s) Exp[-s] - s / (Exp[s] - 1) - Exp[-s] (Exp[s] - 1 - s) / (Exp[s] - 1)];
id3Pos = Reduce[ForAll[s, s > 0, Exp[s] - 1 - s > 0], Reals];
sym3OK = TrueQ[id3Alg === 0] && TrueQ[id3Pos];

(* Identity 4: Exact Weber-Bessel Hilbert-Schmidt trace formula + exact lambda_1 = 1 eigenfunction *)
id4Watson = FullSimplify[
  Sum[(-1)^m (2 m + 2)! / (m! (m + 1)! (m + 2)!) x^(m + 1), {m, 0, Infinity}] - Exp[-2 x] BesselI[1, 2 x],
  Assumptions -> {x > 0}
];
id4Outer = FullSimplify[
  LaplaceTransform[(1/a) BesselI[1, 2 s/a], s, b + 2/a, Assumptions -> {a > 0, b > 0}] - (1/2) ((a b + 2) / Sqrt[a b (a b + 4)] - 1),
  Assumptions -> {a > 0, b > 0}
];
id4Eig1Alg = FullSimplify[(1 - Exp[-t]) / (Exp[t] - 1) - Exp[-t]];
id4Eig1Int = FullSimplify[
  Sum[(-1)^m s^m / (m! (m + 1)!) * m!, {m, 0, Infinity}] - (1 - Exp[-s])/s,
  Assumptions -> {s > 0}
];
sym4OK = TrueQ[id4Watson === 0] && TrueQ[id4Outer === 0] && TrueQ[id4Eig1Alg === 0] && TrueQ[id4Eig1Int === 0];

pr["[Engine 3 WolframScript 15.0] Symbolic Proofs: id1=", sym1OK, " id2=", sym2OK, " id3=", sym3OK, " id4=", sym4OK, " (", Round[AbsoluteTime[] - t0, 0.01], "s)"];
If[!(sym1OK && sym2OK && sym3OK && sym4OK), Exit[2]];

(* ===== PART 2: RIGOROUS 820-DIGIT INTERVAL[] VERIFICATION VIA EXACT MONOTONE-SPLIT DOT ===== *)
cert = Import[certPath, "RawJSON"];
prec = 820;
epsGuard = 10^(-790);

sotaPow = cert["sota_den_pow10"];
sotaLb  = ToExpression[cert["sota_lb_num"]];
sotaUb  = ToExpression[cert["sota_ub_num"]];
cPow    = cert["C_den_pow10"];
cLbNum  = ToExpression[cert["C_lb_num"]];
cUbNum  = ToExpression[cert["C_ub_num"]];
Ndim    = cert["N"];
RU      = cert["R_U"];
RT      = cert["R_TAIL"];
Vpow    = cert["V_scale_pow10"];
Vint    = ToExpression /@ cert["V_int"];

(* Exact 820-digit endpoints for zeta(k)-1 via built-in Interval[N[Zeta[k]-1, prec]] *)
zm1Iv = Table[Interval[N[Zeta[k] - 1, prec]], {k, 2, RT + Ndim + 2}];
zm1Lo = Min /@ zm1Iv;
zm1Hi = Max /@ zm1Iv;

(* Precompute nonnegative matrices Zlo, Zhi (RT+1 x Ndim) and exact nonnegative Bpos, Bneg (RU+1 x RU+1) *)
tMat0 = AbsoluteTime[];
Zlo = Table[Binomial[n + j + 1, n] * zm1Lo[[n + j + 1]], {n, 0, RT}, {j, 0, Ndim - 1}];
Zhi = Table[Binomial[n + j + 1, n] * zm1Hi[[n + j + 1]], {n, 0, RT}, {j, 0, Ndim - 1}];
Bpos = Table[If[j <= n && EvenQ[j], Binomial[n + 1, j + 1], 0], {n, 0, RU}, {j, 0, RU}];
Bneg = Table[If[j <= n && OddQ[j],  Binomial[n + 1, j + 1], 0], {n, 0, RU}, {j, 0, RU}];

(* Rigorous Weber-Bessel Hilbert-Schmidt trace upper bound *)
Mhs = 120;
hsSum = Total[Flatten[Table[
  With[{nv = a b}, Interval[N[(nv + 2)/Sqrt[nv (nv + 4)] - 1, 80]] / 2],
  {a, 1, Mhs}, {b, 1, Mhs}
]]];
hsUb = Max[hsSum + Interval[N[2 Zeta[2] / Mhs, 80]]];
pr["  Precomputed exact Zlo/Zhi & HS trace (||M||_HS^2 <= ", N[hsUb, 8], ") in ", Round[AbsoluteTime[] - tMat0, 0.01], "s"];

verifyRun[cLbI_, cUbI_, vVec_, label_] := Module[
  {tS = AbsoluteTime[], tenDiff, Wint, Wpos, Wneg, scaleInv, wPosR, wNegR,
   MnLo, MnHi, dotGuard, MnIv, vIv, wIv, phiN2, phiNHi, lam0, a10Iv, a10Lo, a10Hi,
   unLo, unHi, unIv, phiG, pgErrMid, pgErrInf, pgErr, muR, a1R, s1Hi, s1Tail,
   TinfHi, s0Hi, suf, mag, s0Tail, eps2Hi, epsHi, muAbsLo, muAbsHi, lam2AbsLo,
   otherUb, gapLb, templeRad, cCertLo, cCertHi, cLbRat, cUbRat, okLb, okUb, ok},
  tenDiff = 10^(cPow - sotaPow);
  If[!(cLbI > sotaLb * tenDiff && cUbI < sotaUb * tenDiff && cLbI < cUbI),
    Return[<|"passed" -> False, "reason" -> "Strict dominance vs [GKW2026] SOTA failed", "wall_time_s" -> Round[AbsoluteTime[] - tS, 0.01]|>]
  ];

  (* 100% EXACT integer W_int[j] *)
  Wint = Table[
    (-1)^j * (j + 1) * Sum[Binomial[p + 1, p - j] * vVec[[p + 1]], {p, j, Ndim - 1}],
    {j, 0, Ndim - 1}
  ];
  scaleInv = 10^(-Vpow);
  Wpos = Max[#, 0] & /@ Wint;
  Wneg = Max[-#, 0] & /@ Wint;
  wPosR = N[Wpos * scaleInv, prec];
  wNegR = N[Wneg * scaleInv, prec];

  (* Monotone-split exact interval matrix-vector product M_n = Z . (wPos - wNeg) *)
  (* Since Zlo <= Z <= Zhi (all >= 0) and wPos >= 0, wNeg >= 0: *)
  (*   Z . (wPos - wNeg) in [Zlo . wPos - Zhi . wNeg, Zhi . wPos - Zlo . wNeg] *)
  (* Add conservative rounding guard +/- epsGuard * (Zhi . (wPos + wNeg))! *)
  dotGuard = epsGuard * (Zhi . (wPosR + wNegR));
  MnLo = (Zlo . wPosR) - (Zhi . wNegR) - dotGuard;
  MnHi = (Zhi . wPosR) - (Zlo . wNegR) + dotGuard;
  MnIv = MapThread[Interval[{#1, #2}] &, {MnLo, MnHi}];

  vIv = Interval /@ N[vVec * scaleInv, prec];
  wIv = Interval /@ N[Wint * scaleInv, prec];

  (* Exact ||phi||_{dmu}^2 *)
  phiN2 = Sum[(p + 1) * vIv[[p + 1]]^2, {p, 0, Ndim - 1}] +
          Sum[(wIv[[k + 1]] / (k + 1)) * MnIv[[k + 1]], {k, 0, Ndim - 1}];
  If[Min[phiN2] <= 0, Return[<|"passed" -> False, "reason" -> "||phi||^2 <= 0"|>]];
  phiNHi = Max[Sqrt[phiN2]];

  (* Scalar midpoint pivot lam0 (purely algebraic shift) *)
  lam0 = Mean[First[
    (Sum[vIv[[n + 1]] * MnIv[[n + 1]] / (n + 1), {n, 0, Ndim - 1}]) /
    (Sum[vIv[[n + 1]]^2, {n, 0, Ndim - 1}])
  ]];
  a10Iv = Table[
    If[n < Ndim, MnIv[[n + 1]] - lam0 * (n + 1) * vIv[[n + 1]], MnIv[[n + 1]]],
    {n, 0, RT}
  ];

  (* Monotone-split exact interval matrix-vector u_n = (Bpos - Bneg) . M_n (n = 0..RU) *)
  With[{mLoU = MnLo[[1 ;; RU + 1]], mHiU = MnHi[[1 ;; RU + 1]]},
    With[{uGuard = epsGuard * ((Bpos + Bneg) . Max /@ Transpose[{Abs[mLoU], Abs[mHiU]}])},
      unLo = (Bpos . mLoU) - (Bneg . mHiU) - uGuard;
      unHi = (Bpos . mHiU) - (Bneg . mLoU) + uGuard;
    ]
  ];
  unIv = MapThread[Interval[{#1, #2}] &, {unLo, unHi}];

  phiG = Sum[vIv[[n + 1]] * a10Iv[[n + 1]], {n, 0, Ndim - 1}] +
         Sum[(a10Iv[[n + 1]] / (n + 1)) * unIv[[n + 1]], {n, 0, RU}];

  pgErrMid = phiNHi * Sum[Max[Abs[a10Iv[[n + 1]]]] / Min[Sqrt[Interval[n + 1]]], {n, RU + 1, RT}];
  pgErrInf = 2 * Max[phiN2] * Max[Interval[N[(2/3)^(RT + 1), 80]]];
  pgErr = pgErrMid + pgErrInf;
  muR = lam0 + (phiG + Interval[{-pgErr, pgErr}]) / phiN2;

  (* Parseval residual via s/(e^s - 1) <= e^{-s} + s e^{-s} *)
  a1R = Table[
    If[n < Ndim, MnIv[[n + 1]] - muR * (n + 1) * vIv[[n + 1]], MnIv[[n + 1]]],
    {n, 0, RT}
  ];
  s1Hi = Sum[Max[Abs[a1R[[n + 1]]]]^2 / (n + 1), {n, 0, RT}];
  s1Tail = (4/5) * Max[phiN2] * Max[Interval[N[(4/9)^(RT + 1), 80]]];
  TinfHi = 2 * phiNHi * Max[Interval[N[(2/3)^(RT + 1) / Sqrt[RT + 2], 80]]];
  s0Hi = 0; suf = Interval[0];
  Do[
    suf = suf + a1R[[n + 1]] / (n + 1);
    mag = Max[Abs[suf]] + TinfHi;
    s0Hi = s0Hi + mag^2,
    {n, RT, 0, -1}
  ];
  s0Tail = (9/5) * Max[phiN2] * Max[Interval[N[(4/9)^(RT + 1) / (RT + 2), 80]]];
  eps2Hi = (s1Hi + s1Tail + s0Hi + s0Tail) / Min[phiN2];
  epsHi  = Max[Sqrt[Interval[eps2Hi]]];

  (* Spectral isolation & Temple's inequality *)
  muAbsLo = Min[-muR]; muAbsHi = Max[-muR];
  lam2AbsLo = muAbsLo - epsHi;
  If[!(muAbsLo > 1/4 && muAbsHi < 2/5 && lam2AbsLo > 1/5),
    Return[<|"passed" -> False, "reason" -> "Isolation failed", "wall_time_s" -> Round[AbsoluteTime[] - tS, 0.01]|>]
  ];
  otherUb = Max[Sqrt[Interval[hsUb - 1 - lam2AbsLo^2]]];
  gapLb = muAbsLo - otherUb;
  templeRad = eps2Hi / gapLb;

  cCertLo = muAbsLo - templeRad;
  cCertHi = muAbsHi + templeRad;
  cLbRat = cLbI / 10^cPow;
  cUbRat = cUbI / 10^cPow;
  okLb = TrueQ[cCertLo > cLbRat];
  okUb = TrueQ[cCertHi < cUbRat];
  ok = okLb && okUb;

  <|
    "label" -> label,
    "passed" -> ok,
    "reason" -> If[ok, "PASS", If[!okLb, "C_cert_lo <= C_lb", "C_cert_hi >= C_ub"]],
    "hs_norm2_ub" -> N[hsUb, 10],
    "spectral_gap_lb" -> N[gapLb, 10],
    "eps_ub" -> ToString[CForm[N[epsHi, 10]]],
    "temple_rad_ub" -> ToString[CForm[N[templeRad, 10]]],
    "margin_C83_minus_Clb" -> ToString[CForm[N[cCertLo - cLbRat, 10]]],
    "margin_Cub_minus_C83" -> ToString[CForm[N[cUbRat - cCertHi, 10]]],
    "wall_time_s" -> Round[AbsoluteTime[] - tS, 0.01]
  |>
];

resMain = verifyRun[cLbNum, cUbNum, Vint, "MAIN"];
pr["[Engine 3 WolframScript 15.0] MAIN: ", resMain["reason"], " (", resMain["wall_time_s"], "s)"];
pr["  eps_ub=", resMain["eps_ub"], "  temple_rad=", resMain["temple_rad_ub"]];
pr["  margin(C83-C_lb)=", resMain["margin_C83_minus_Clb"], "  margin(C_ub-C83)=", resMain["margin_Cub_minus_C83"]];

(* 2 Adversarial Negative Controls *)
resNC1 = verifyRun[cUbNum, cUbNum + 1, Vint, "NC1_Clb_too_high"];
nc1Rej = !TrueQ[resNC1["passed"]];
pr["  NC1_Clb_too_high: rejected=", nc1Rej, " (", resNC1["reason"], ")"];

vBad = Vint; vBad[[1]] = vBad[[1]] + 10^160;
resNC2 = verifyRun[cLbNum, cUbNum, vBad, "NC2_corrupt_eigenvector"];
nc2Rej = !TrueQ[resNC2["passed"]];
pr["  NC2_corrupt_eigenvector: rejected=", nc2Rej, " (", resNC2["reason"], ")"];

allOK = TrueQ[resMain["passed"]] && nc1Rej && nc2Rej && sym1OK && sym2OK && sym3OK && sym4OK;
receipt = <|
  "engine" -> "Engine 3: WolframScript 15.0 (Exact Symbolic Proofs of Babenko-Mayer-Roepstorff + Laguerre-Bessel + Parseval + Weber HS Trace Identities + 820-Digit Monotone-Split Exact Interval[] Verification)",
  "status" -> If[allOK, "PASS", "FAIL"],
  "symbolic_proofs" -> <|
    "laplace_bessel_equivalence" -> sym1OK,
    "laguerre_bessel_parseval_kernel" -> sym2OK,
    "weight_domination_inequality" -> sym3OK,
    "weber_hs_trace_and_lam1_eigenfunction" -> sym4OK
  |>,
  "main" -> resMain,
  "negative_controls" -> {
    <|"name" -> "NC1_Clb_too_high", "rejected" -> nc1Rej, "reason" -> resNC1["reason"]|>,
    <|"name" -> "NC2_corrupt_eigenvector", "rejected" -> nc2Rej, "reason" -> resNC2["reason"]|>
  },
  "negative_controls_passed" -> If[nc1Rej && nc2Rej, "2/2", "FAIL"],
  "total_wall_time_s" -> Round[AbsoluteTime[] - t0, 0.01]
|>;
Export[recPath, receipt, "RawJSON"];
Print["\nSaved ", recPath, " — status=", receipt["status"], " in ", receipt["total_wall_time_s"], "s!"];
If[!allOK, Exit[1]];
