(* ============================================================================
   Engine 2 (Standalone WolframScript 15.0, ZERO shared code with Engine 1):
   Independent exact Interval[] certification of C_{51a} lower bound via the
   algebraic polynomial Q(x) = 4*x * |sum_{n=0}^{16} K^{-T_n} e^{i alpha T_n} R_n(x)|^2
   on x = cos^2(theta) in [0, 1], where R_0 = 1, R_1 = 4x - 3, R_{n+1} = (4x-2)R_n - R_{n-1}.
   ============================================================================ *)

tStart = AbsoluteTime[];
prec = 100;

certFile = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c51a_lb_cert.json"}];
cert = Import[certFile, "RawJSON"];

K = ToExpression[cert["K_exact_num"]] / ToExpression[cert["K_exact_den"]];
alpha = ToExpression[cert["alpha_exact_num"]] / ToExpression[cert["alpha_exact_den"]];
Ntrunc = cert["N_trunc"];
targetBeta = ToExpression[cert["certified_lower_bound_num"]] / ToExpression[cert["certified_lower_bound_den"]];
targetMaxP = 1 / targetBeta;

(* Exact outward-rounded Interval coefficients for Q(x) *)
toIv[r_] := Interval[N[r, prec]];
Kiv = toIv[K];
aiv = toIv[alpha];

(* Exact uniform tail bound: 2 * K^{-T_{N+1}} / (1 - K^{-(N+2)}) *)
Tnext = (Ntrunc + 1) * (Ntrunc + 2) / 2;
tailIv = 2 * Kiv^(-Tnext) / (1 - Kiv^(-(Ntrunc + 2)));
tailHi = Max[tailIv];

(* Build exact algebraic expressions for Re(S(x)) and Im(S(x)) where S(x) = sum_{n=0}^N w_n R_n(x) *)
Rpoly[0, x_] := 1;
Rpoly[1, x_] := 4*x - 3;
Rpoly[n_, x_] := Rpoly[n, x] = Expand[(4*x - 2)*Rpoly[n - 1, x] - Rpoly[n - 2, x]];

(* Precompute exact Interval polynomial coefficients of Q(x), Q'(x), Q''(x) in monomial basis! *)
RePoly[x_] := Sum[Interval[N[2*K^(-(n*(n+1)/2))*Cos[alpha*(n*(n+1)/2)], prec]] * Rpoly[n, x], {n, 0, Ntrunc}];
ImPoly[x_] := Sum[Interval[N[2*K^(-(n*(n+1)/2))*Sin[alpha*(n*(n+1)/2)], prec]] * Rpoly[n, x], {n, 0, Ntrunc}];

(* Wait: Q(x) = x * (RePoly(x)^2 + ImPoly(x)^2) because P(theta) = 2*cos(theta)*sum K^{-Tn} e^{i a Tn} R_n(cos^2 theta)! *)
(* Check factor of 4: in RePoly we ALREADY included factor 2! So P(th) = cos(th) * (RePoly + i ImPoly) -> |P(th)|^2 = x * (RePoly^2 + ImPoly^2)! *)
(* Let's verify at x=1 (theta=0): R_n(1) = 1 for all n, so RePoly(1) = 2*sum K^{-Tn} cos(a Tn) = Re(P(0)), x=1 -> Q(1) = |P(0)|^2! EXACT! *)

(* Extract monomial coefficient lists (exact Intervals) for fast Horner evaluation *)
reCoeffs = CoefficientList[Expand[Sum[c[n] * Rpoly[n, x], {n, 0, Ntrunc}]], x] /.
           Table[c[n] -> Interval[N[K^(-(n*(n+1)/2))*Cos[alpha*(n*(n+1)/2)], prec]], {n, 0, Ntrunc}];
imCoeffs = CoefficientList[Expand[Sum[c[n] * Rpoly[n, x], {n, 0, Ntrunc}]], x] /.
           Table[c[n] -> Interval[N[K^(-(n*(n+1)/2))*Sin[alpha*(n*(n+1)/2)], prec]], {n, 0, Ntrunc}];

(* Multiply by 2: P_N(theta) = 2*cos(theta)*(S_re(x) + i S_im(x)) => Q(x) = 4*x*(S_re(x)^2 + S_im(x)^2) *)
hornerDerivs[coeffs_, xval_] := Module[{p = Interval[0], dp = Interval[0], d2p = Interval[0], k},
  For[k = Length[coeffs], k >= 1, k--,
    d2p = d2p * xval + 2 * dp;
    dp  = dp * xval + p;
    p   = p * xval + coeffs[[k]];
  ];
  {p, dp, d2p}
];

evalQ[xval_] := Module[{sr, sr1, sr2, si, si1, si2, s2, s2d1, s2d2, q, q1, q2},
  {sr, sr1, sr2} = hornerDerivs[reCoeffs, xval];
  {si, si1, si2} = hornerDerivs[imCoeffs, xval];
  s2 = sr^2 + si^2;
  s2d1 = 2 * (sr*sr1 + si*si1);
  s2d2 = 2 * (sr*sr2 + sr1^2 + si*si2 + si1^2);
  q  = 4 * xval * s2;
  q1 = 4 * (s2 + xval * s2d1);
  q2 = 4 * (2 * s2d1 + xval * s2d2);
  {q, q1, q2}
];

(* 1) Exact calibration on [R2026b]: verify beta([R2026b]) < targetBeta! *)
Kold = 35681854310698435 / 10^16;
aold = 39615431126097391 / 10^16;
thOld = 64554155451825961285 / 10^20;
xOld = Interval[N[Cos[thOld]^2, prec]];
reOld = CoefficientList[Expand[Sum[c[n] * Rpoly[n, x], {n, 0, Ntrunc}]], x] /.
        Table[c[n] -> Interval[N[Kold^(-(n*(n+1)/2))*Cos[aold*(n*(n+1)/2)], prec]], {n, 0, Ntrunc}];
imOld = CoefficientList[Expand[Sum[c[n] * Rpoly[n, x], {n, 0, Ntrunc}]], x] /.
        Table[c[n] -> Interval[N[Kold^(-(n*(n+1)/2))*Sin[aold*(n*(n+1)/2)], prec]], {n, 0, Ntrunc}];
srOld = hornerDerivs[reOld, xOld][[1]];
siOld = hornerDerivs[imOld, xOld][[1]];
tailOld = 2 * Interval[N[Kold, prec]]^(-Tnext) / (1 - Interval[N[Kold, prec]]^(-(Ntrunc + 2)));
PoldLB = Sqrt[4 * xOld * (srOld^2 + siOld^2)] - tailOld;
betaOldUB = Max[1 / PoldLB];
Print["[WL15 CALIBRATION] beta([R2026b]) <= ", NumberForm[betaOldUB, 40]];

(* 2) Adaptive Interval certification of Q(x) < (targetMaxP - tailHi)^2 on x in [0, 1] *)
gLim = Min[(toIv[targetMaxP] - tailIv)^2];

certifyRange[a0_, b0_, gLimit_, maxCells_:15000] := Module[
  {stack, accepted = 0, maxQHi = 0, a, b, depth, mid, h, cell, qm, q1m, q2m, qc, q1c, q2c, ub, abs1, abs2},
  stack = Table[{a0 + (b0 - a0)*(k - 1)/64, a0 + (b0 - a0)*k/64, 0}, {k, 1, 64}];
  While[Length[stack] > 0,
    If[accepted + Length[stack] > maxCells, Return[{False, accepted, maxQHi}]];
    {a, b, depth} = stack[[-1]];
    stack = Drop[stack, -1];
    mid = (a + b)/2;
    h = (b - a)/2;
    cell = Interval[{N[a, prec], N[b, prec]}];
    {qm, q1m, q2m} = evalQ[Interval[N[mid, prec]]];
    {qc, q1c, q2c} = evalQ[cell];
    If[Min[q1c] > 0,
      ub = Max[evalQ[Interval[N[b, prec]]][[1]]],
    If[Max[q1c] < 0,
      ub = Max[evalQ[Interval[N[a, prec]]][[1]]],
    If[Max[q2c] < 0,
      abs1 = Max[Abs[Min[q1m]], Abs[Max[q1m]]];
      abs2 = -Max[q2c];
      ub = Max[qm + Interval[abs1]^2 / (2 * Interval[abs2])],
      abs1 = Max[Abs[Min[q1m]], Abs[Max[q1m]]];
      ub = Max[qm + Interval[abs1]*Interval[N[h, prec]] + Interval[1/2]*Interval[Max[0, Max[q2c]]]*Interval[N[h, prec]]^2]
    ]]];
    If[ub < gLimit,
      accepted++;
      If[ub > maxQHi, maxQHi = ub],
      If[Min[qm] >= gLimit || depth > 140, Return[{False, accepted, Max[maxQHi, Min[qm]]}]];
      AppendTo[stack, {a, mid, depth + 1}];
      AppendTo[stack, {mid, b, depth + 1}];
    ];
  ];
  {True, accepted, maxQHi}
];

{ok, nCells, maxQHi} = certifyRange[0, 1, gLim];
maxPHi = Max[Sqrt[Interval[maxQHi]] + tailIv];
betaLo = Min[1 / Interval[maxPHi]];

(* Negative control: impossible bound beta* + 1e-18 MUST FAIL *)
gLimNC = Min[(toIv[1 / (5850788196745135932 / 10^19)] - tailIv)^2];
{okNC, ncCells, ncMaxQ} = certifyRange[0, 1, gLimNC, 3000];

elapsed = AbsoluteTime[] - tStart;
fmt[val_, dig_] := ToString[NumberForm[val, {dig, dig - 1}, ExponentFunction -> (Null &)]];
Print["[WL15 VERIFIER] PASS=", ok, " | cells=", nCells, " | time=", ToString[N[elapsed, 4]], "s"];
Print["  max|P| <= ", fmt[maxPHi, 40]];
Print["  beta >=   ", fmt[betaLo, 40]];
Print["  NC1 rejected = ", !okNC];
Print["  Strictly beats [R2026b] UB: ", betaLo > betaOldUB, " (margin ", ToString[CForm[N[betaLo - betaOldUB, 15]]], ")"];

If[!ok || okNC || !(betaLo > targetBeta) || !(betaLo > betaOldUB), Exit[1]];

receipt = <|
  "engine" -> "WolframScript 15.0 (100-digit exact Interval[] algebraic Q(x) on [0,1])",
  "verified" -> True,
  "accepted_cells" -> nCells,
  "tail_upper_bound" -> ToString[CForm[N[tailHi, 15]]],
  "max_abs_P_upper" -> fmt[maxPHi, 45],
  "beta_lower_enclosure" -> fmt[betaLo, 45],
  "calibration_R2026b_upper_bound" -> fmt[betaOldUB, 45],
  "margin_over_R2026b_actual" -> ToString[CForm[N[betaLo - betaOldUB, 15]]],
  "nc1_impossible_target_rejected" -> !okNC,
  "elapsed_sec" -> N[elapsed, 5]
|>;
recFile = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c51a_wolfram_receipt.json"}];
Export[recFile, receipt, "RawJSON"];
Print["Saved ", recFile];
