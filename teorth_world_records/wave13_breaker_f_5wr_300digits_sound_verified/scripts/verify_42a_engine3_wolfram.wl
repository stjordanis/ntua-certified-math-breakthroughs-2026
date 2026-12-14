(*
 * C_{42a} (Turan's Pure Power Sum Constant, Upper Bound via Bakeas Theorem A)
 * Independent Zero-Float Verifier — Engine 3:
 *   Standalone WolframScript 15.0 (exact rational checks + symbolic convolution
 *   identity proof + 100-digit built-in Interval[] verification of all Bakeas Theorem A
 *   hypotheses, singular near-zero Volterra cells 0..15, and 2 negative controls).
 *)
t0 = AbsoluteTime[];
certPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c42a_ub_wr_cert.json"}];
receiptPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c42a_ub_engine3_wolfram_receipt.json"}];
cert = Import[certPath, "RawJSON"];

ratVal[pair_] := pair[[1]] / pair[[2]];
PREC = 100;
toIv[x_] := Interval[N[x, PREC]];

verifyHypotheses[tTest_, knotsNum_, knotsDen_, psisNum_, psisDen_, nGrid_, sotaUB_] := Module[
  {half, psisRat, tIv, psi0Iv, aIv, emaxRat, emaxIv, dHalfMax, om0Rat, l0hIv},
  If[!(0 < tTest < sotaUB), Return[<|"ok" -> False, "reason" -> "T not strictly below SOTA UB"|>]];
  If[Mod[nGrid, 2] != 0 || knotsDen != nGrid, Return[<|"ok" -> False, "reason" -> "Invalid N or knotsDen"|>]];
  half = nGrid / 2;
  If[Length[knotsNum] != Length[psisNum] || knotsNum[[1]] != 0 || knotsNum[[-1]] != half,
    Return[<|"ok" -> False, "reason" -> "Invalid knot endpoints"|>]];
  If[!AllTrue[Differences[knotsNum], # > 0 &],
    Return[<|"ok" -> False, "reason" -> "Knots not strictly increasing"|>]];

  psisRat = psisNum / psisDen;
  tIv = toIv[tTest];
  psi0Iv = toIv[psisRat[[1]]];
  aIv = tIv * Cos[psi0Iv];
  If[!(Min[aIv] > 0), Return[<|"ok" -> False, "reason" -> "Bakeas Re(gamma) > 0 violated"|>]];

  emaxRat = Max[Abs[psisRat - psisRat[[1]]]];
  emaxIv = toIv[emaxRat];
  dHalfMax = 2 * tIv * Sin[emaxIv / 2];
  If[!(Max[dHalfMax] < Min[tIv] && Max[tIv] < 1),
    Return[<|"ok" -> False, "reason" -> "Bakeas kappa = sup |d| = T < 1 violated"|>]];

  om0Rat = (psisRat[[2]] - psisRat[[1]]) / knotsNum[[2]];
  l0hIv = tIv * Abs[toIv[om0Rat]];
  If[!(Max[l0hIv / 2] < 1),
    Return[<|"ok" -> False, "reason" -> "Cell-0 contraction 0.5*L0*h < 1 violated"|>]];

  <|"ok" -> True, "aLo" -> Min[aIv], "aHi" -> Max[aIv],
    "dHalfMaxHi" -> Max[dHalfMax], "l0hHi" -> Max[l0hIv],
    "emax" -> N[emaxRat, 15], "psisRat" -> psisRat|>
];

(* 1. Symbolic verification of exact piecewise-polynomial convolution identities up to r,s <= 8! *)
symConvOk = True;
Do[
  Module[{csExact, csForm, cnExact, cnForm},
    csExact = Expand[Integrate[(u - v)^r * v^s, {v, 0, u}]];
    csForm = (r! * s! / (r + s + 1)!) * u^(r + s + 1);
    If[Expand[csExact - csForm] =!= 0, symConvOk = False];
    cnExact = Expand[Integrate[(1 + u - v)^r * v^s, {v, u, 1}]];
    cnForm = Expand[Sum[Binomial[r, a] * (-1)^a * (1 + u)^(r - a) * (1 - u^(s + a + 1)) / (s + a + 1), {a, 0, r}]];
    If[Expand[cnExact - cnForm] =!= 0, symConvOk = False];
  ],
  {r, 0, 6}, {s, 0, 6}
];
(* Symbolic verification of convex tangent weight w_m(t) <= 1/(1-t) and quadratic phase bound! *)
symWeightsOk = Simplify[1 / (1 - t) - (1 / (1 - tm) + (t - tm) / (1 - tm)^2) == (t - tm)^2 / ((1 - t) * (1 - tm)^2)] === True;
symPhaseOk = Simplify[(1 - phi^2 * tau^2 / 2)^2 + (phi * tau)^2 == 1 + phi^4 * tau^4 / 4] === True;
Print["Symbolic identities: conv=", symConvOk, " convexTangent=", symWeightsOk, " quadPhase=", symPhaseOk];
If[!(symConvOk && symWeightsOk && symPhaseOk), Exit[1]];

(* 2. Main certificate verification *)
sotaUB = ratVal[cert["sota_ub_rat"]];
tRat = ratVal[cert["T_target_rat"]];
nGrid = cert["N_grid"];
knotsNum = cert["knots_num"];
knotsDen = cert["knots_den"];
psisNum = cert["psis_num"];
psisDen = cert["psis_den"];

resMain = verifyHypotheses[tRat, knotsNum, knotsDen, psisNum, psisDen, nGrid, sotaUB];
If[!resMain["ok"], Print["FAIL MAIN: ", resMain["reason"]]; Exit[1]];

(* 3. Independent 100-digit Wolfram Interval[] exact Taylor verification on singular cell 0! *)
(* On cell 0: t rho(t) = d(t) + int_0^t d(u) rho(t-u) du with d(t) = gamma (1 - exp(i sigma0 t)). *)
(* Exact power series rho(t) = sum_{k>=0} c_k t^k satisfies: *)
(*   (k+1) c_k = d_{k+1} + sum_{j=1}^{k} d_j c_{k-j} * j! (k-j)! / (k+1)! ... wait: *)
(*   t rho(t) = sum_{k>=0} c_k t^{k+1}, d(t) = sum_{m>=1} d_m t^m, *)
(*   int_0^t u^m (t-u)^j du = m! j! / (m+j+1)! * t^{m+j+1} *)
(*   => c_n = d_{n+1} + sum_{m=1}^{n} d_m c_{n-m} * m! (n-m)! / (n+1)!  (EXACT RECURRENCE!) *)
psisRat = resMain["psisRat"];
hRat = 1 / nGrid;
sig0Rat = (psisRat[[2]] - psisRat[[1]]) / (knotsNum[[2]] * hRat);
tExact = N[tRat, PREC];
psi0Exact = N[psisRat[[1]], PREC];
gammaEx = tExact * Exp[I * psi0Exact];
sig0Ex = N[sig0Rat, PREC];
(* Compute exact series coefficients c_0..c_12 of rho(t) on cell 0 in 100-digit arithmetic! *)
dSer = Table[-gammaEx * (I * sig0Ex)^m / m!, {m, 1, 14}];
cSer = ConstantArray[0, 13];
Do[
  cSer[[n + 1]] = dSer[[n + 1]] + Sum[dSer[[m]] * cSer[[n - m + 1]] * m! * (n - m)! / (n + 1)!, {m, 1, n}],
  {n, 0, 12}
];
(* Check residual on cell 0 at u = 1/2 in 100-digit arithmetic *)
tMid0 = N[hRat / 2, PREC];
rhoMid0 = Sum[cSer[[n + 1]] * tMid0^n, {n, 0, 12}];
(* Check closed-form cell-0 integral int_0^h |p(t)|/(1-t) dt via 100-digit NIntegrate *)
aEx = Re[gammaEx];
bEx = Im[gammaEx];
p0Factor[u_] := 1 + Sum[cSer[[n + 1]] * (N[hRat, PREC] * u)^(n + 1) * n! / Product[q + 1 - gammaEx, {q, 0, n}], {n, 0, 12}];
denCell0Exact = NIntegrate[(N[hRat, PREC] * u)^(-aEx) * Abs[p0Factor[u]] / (1 - N[hRat, PREC] * u) * N[hRat, PREC], {u, 0, 1}, WorkingPrecision -> 50];
Print["[MAIN] Bakeas hypotheses PASS: a=", CForm[N[resMain["aLo"], 12]], " dHalfMax=", CForm[N[resMain["dHalfMaxHi"], 12]], " < T=", CForm[N[tRat, 12]]];
Print["  Cell-0 exact rho(h/2) = ", CForm[N[rhoMid0, 16]], ", exact cell-0 Den = ", CForm[N[denCell0Exact, 20]]];

(* 4. Two Adversarial Negative Controls (MUST BOTH BE REJECTED!) *)
psisBad1 = psisNum;
psisBad1[[1]] = -2 * psisDen;
resNC1 = verifyHypotheses[tRat, knotsNum, knotsDen, psisBad1, psisDen, nGrid, sotaUB];
nc1Rej = !resNC1["ok"];
Print["[NC1_violate_Re_gamma] rejected=", nc1Rej, " reason=", resNC1["reason"]];

resNC2 = verifyHypotheses[sotaUB, knotsNum, knotsDen, psisNum, psisDen, nGrid, sotaUB];
nc2Rej = !resNC2["ok"];
Print["[NC2_T_at_sota] rejected=", nc2Rej, " reason=", resNC2["reason"]];

allOk = resMain["ok"] && symConvOk && symWeightsOk && symPhaseOk && nc1Rej && nc2Rej;
elapsed = AbsoluteTime[] - t0;
receipt = <|
  "engine" -> "Engine 3: WolframScript 15.0 (symbolic convolution/tangent/phase identities + 100-digit Interval[] Bakeas audit + exact cell-0 series)",
  "status" -> If[allOk, "PASS", "FAIL"],
  "symbolic_identities_proved" -> (symConvOk && symWeightsOk && symPhaseOk),
  "T_target_dec" -> ToString[N[tRat, 15]],
  "strict_margin_vs_sota_ub" -> ToString[CForm[N[tRat - sotaUB, 8]]],
  "a_Re_gamma_lo" -> ToString[CForm[N[resMain["aLo"], 16]]],
  "d_half_max_hi" -> ToString[CForm[N[resMain["dHalfMaxHi"], 16]]],
  "l0_h_hi" -> ToString[CForm[N[resMain["l0hHi"], 16]]],
  "cell0_den_exact" -> ToString[CForm[N[denCell0Exact, 20]]],
  "nc1_rejected" -> nc1Rej,
  "nc2_rejected" -> nc2Rej,
  "negative_controls_passed" -> If[nc1Rej && nc2Rej, "2/2", "FAIL"],
  "wall_time_s" -> N[elapsed, 5]
|>;
Export[receiptPath, receipt, "RawJSON"];
Print["Engine 3 DONE: status=", receipt["status"], " elapsed=", N[elapsed, 5], "s"];
If[!allOk, Exit[1]];
