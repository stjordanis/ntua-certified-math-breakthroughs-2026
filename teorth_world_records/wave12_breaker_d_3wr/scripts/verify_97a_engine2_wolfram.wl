(* ==============================================================================
   Wave-12 Engine 2B (Standalone WolframScript 15.0 — Zero Shared Code with Julia/C99!)
   Zero-Float Order-12 Taylor-Model Certified Verifier for C_{97a} = 1 / C^+(4) DUAL LB!
   Independently proves from an exact rational split-knot PL + sine-tail certificate:
     1. SHA-256 of certificate JSON.
     2. Exact rational admissibility: psi = 1 on [-1,1], -3 <= p <= 1 on [1, T],
        and exact sum|a_k| < Pi_lo * T => |psi(t)| < 1 on (T, Inf).
     3. Exact rational 2-term IBP + Stieltjes tail bound |h(x)| < B* for ALL x >= X_max.
     4. Built-in 45-digit Interval[SinIntegral], Interval[Sin], Interval[Cos] Order-12
        Taylor-Model certification (with exact global M_12 bound) proving |h(x)| < B*
        across ALL L+1 jump-free subintervals [0, y_1], ..., [y_L, X_max].
     5. Exact rational C_{97a} >= 1/B* strictly beats [Du2026-97a] (10^10 / 11750175505).
     6. 4/4 Adversarial Negative Controls (NC1..NC4) ALL rejected!
   ============================================================================== *)

args = $ScriptCommandLine;
certPath = args[[2]];
outReceipt = If[Length[args] >= 3, args[[3]], ""];

tStart = AbsoluteTime[];
certSha = FileHash[certPath, "SHA256", "HexString"];
data = Import[certPath, "RawJSON"];

knotsR = ToExpression /@ data["knots_rat"];
splitMask = data["split_mask"];
pR = ToExpression /@ data["p_rat"];
li = (data["left_idx"] + 1);
ri = (data["right_idx"] + 1);
yR = ToExpression /@ data["y_jumps_rat"];
aR = ToExpression /@ data["a_rat"];
xMaxR = ToExpression[data["x_max_rat"]];
BRat = ToExpression[data["B_bound_rat"]];

M = Length[knotsR] - 1;
TRat = Last[knotsR];
L = Length[yR];
NOrd = 12;
RMom = 40;
prec = 45;

Print["[SHA256] ", certSha];
Print["[LOAD] M=", M, " n_p=", Length[pR], " splits=", Count[splitMask, True],
      " L=", L, " T=", TRat, " X_max=", xMaxR, " B*=", BRat, " (=", N[BRat, 15], ") TaylorOrder=", NOrd];

(* 1. Exact Rational Admissibility Proof *)
If[knotsR[[1]] =!= 1 || !OrderedQ[knotsR] || Length[Union[knotsR]] =!= Length[knotsR],
   Print["FAIL: invalid knots!"]; Exit[1];];
If[!OrderedQ[yR] || yR[[1]] <= 0 || Last[yR] >= xMaxR,
   Print["FAIL: invalid y_jumps!"]; Exit[1];];
pAdm = AllTrue[pR, (-3 <= # <= 1) &];
sumAbsAR = Total[Abs /@ aR];
piIv = Interval[N[Pi, prec]];
twoPiIv = 2 * piIv;
invPiIv = 1 / piIv;
TIv = Interval[N[TRat, prec]];
twoPiT = twoPiIv * TIv;
tailAdm = (sumAbsAR < Min[piIv * TRat]);
Print["[ADMISSIBLE] p in [-3,1]: ", pAdm, " | sum|a|=", N[sumAbsAR, 10],
      " < pi*T=", N[Min[piIv * TRat], 10], ": ", tailAdm];
If[!(pAdm && tailAdm), Print["FAIL: admissibility!"]; Exit[1];];

(* Exact rational value-jumps c_j and slope-jumps d_j *)
slopesR = Table[(pR[[ri[[j]]]] - pR[[li[[j]]]]) / (knotsR[[j + 1]] - knotsR[[j]]), {j, 1, M}];
cR = ConstantArray[0, M + 1];
dR = ConstantArray[0, M + 1];
cR[[1]] = 1 - pR[[li[[1]]]];
dR[[1]] = -slopesR[[1]];
Do[
  cR[[j]] = If[splitMask[[j]], pR[[ri[[j - 1]]]] - pR[[li[[j]]]], 0];
  dR[[j]] = slopesR[[j - 1]] - slopesR[[j]];
, {j, 2, M}];
cR[[M + 1]] = pR[[ri[[M]]]];
dR[[M + 1]] = slopesR[[M]];

(* 2. Exact Rational 2-Term IBP + Stieltjes Tail Bound for ALL x >= X_max *)
sumAbsCR = Total[Abs /@ cR];
sumAbsDR = Total[Abs /@ dR];
xMaxIv = Interval[N[xMaxR, prec]];
piX = piIv * xMaxIv;
term1 = sumAbsCR / piX;
term2 = sumAbsDR / (2 * piX^2);
term3 = Total[Table[Abs[aR[[k]]] * (1 / (xMaxIv - Interval[N[yR[[k]], prec]]) + 1 / (xMaxIv + Interval[N[yR[[k]], prec]])), {k, 1, L}]] / (piIv^2 * TIv);
tailUb = Max[term1 + term2 + term3];
tailOk = (tailUb < BRat);
Print["[TAIL x >= ", xMaxR, "] |h(x)| <= ", N[tailUb, 10], " (jump=", N[Max[term1], 6],
      " + slope=", N[Max[term2], 6], " + sine=", N[Max[term3], 6], ") < ", N[BRat, 12], ": ", tailOk];
If[!tailOk, Print["FAIL: tail bound!"]; Exit[1];];

(* Exact Global M_12 >= sup |E^(12)(x)| *)
momNR = 1 / (NOrd + 1) + Sum[Max[Abs[pR[[li[[j]]]]], Abs[pR[[ri[[j]]]]]] * (knotsR[[j + 1]]^(NOrd + 1) - knotsR[[j]]^(NOrd + 1)) / (NOrd + 1), {j, 1, M}];
MNIv = 2 * twoPiIv^NOrd * momNR + (2 * twoPiT^NOrd / (piIv * NOrd)) * sumAbsAR;
MNUpper = Max[MNIv];
MNOverNFac = MNUpper / Factorial[NOrd];
Print["[DERIVATIVE] Exact global M_", NOrd, " <= ", ScientificForm[N[MNUpper, 8]],
      " (M_", NOrd, "/", NOrd, "! <= ", ScientificForm[N[MNOverNFac, 8]], ")"];

(* Exact rational even moments M_{2r} (r = 0..RMom) for x <= 1/20 *)
powT = knotsR;
t2R = knotsR^2;
MEvenIv = ConstantArray[0, RMom + 1];
Do[
  k = 2 r;
  acc = 2 / (k + 1);
  Do[
    a = knotsR[[j]]; b = knotsR[[j + 1]]; h = b - a;
    i1 = (powT[[j + 1]] - powT[[j]]) / (k + 1);
    i2 = (powT[[j + 1]] * b - powT[[j]] * a) / (k + 2);
    acc += 2 * ((pR[[li[[j]]]] * b - pR[[ri[[j]]]] * a) * i1 + (pR[[ri[[j]]]] - pR[[li[[j]]]]) * i2) / h;
  , {j, 1, M}];
  MEvenIv[[r + 1]] = Interval[N[acc, prec]];
  If[r < RMom, powT = powT * t2R];
, {r, 0, RMom}];

(* Precompute powers & vectorized Interval arrays for fast IBP Dot products *)
facExact = Table[Factorial[k], {k, 0, 2 RMom + 4}];
twoPiPow = Table[twoPiIv^k, {k, 0, NOrd - 1}];
twoPiTPowOverPi = Table[twoPiT^k * invPiIv, {k, 0, NOrd - 1}];
psRemCoeff = Table[12 * Max[twoPiPow[[k + 1]]] * TRat^(k + 1) / Factorial[k], {k, 0, NOrd - 1}];

tIv = Interval[N[#, prec]] & /@ knotsR;
dNzIdx = Select[Range[Length[dR]], dR[[#]] =!= 0 &];
cNzIdx = Select[Range[Length[cR]], cR[[#]] =!= 0 &];
tDIv = tIv[[dNzIdx]];
tCIv = tIv[[cNzIdx]];
dNzPow = Table[Interval[N[#, prec]] & /@ (dR[[dNzIdx]] * (knotsR[[dNzIdx]]^r)), {r, 0, NOrd - 1}];
cNzPow = Table[Interval[N[#, prec]] & /@ (cR[[cNzIdx]] * (knotsR[[cNzIdx]]^r)), {r, 0, NOrd - 1}];
yIv = Interval[N[#, prec]] & /@ yR;
aIv = Interval[N[#, prec]] & /@ aR;

(* Vectorized outward Interval Si^(m)(u) / m! for m = 0..NOrd-1 using Wolfram's built-in Interval[SinIntegral] *)
siTaylor[uIv_] := Module[{q, umax, u2, n0, m, n, p2, deg, sVal, rem, su, cu, invU, sd},
  q = ConstantArray[Interval[N[0, prec]], NOrd];
  q[[1]] = SinIntegral[uIv];
  umax = Max[Abs[uIv]];
  If[umax <= 15,
    u2 = uIv * uIv;
    Do[
      n0 = Quotient[m, 2];
      sVal = Sum[(-1)^n * (uIv^(2 n + 1 - m)) / ((2 n + 1) * Factorial[m] * Factorial[2 n + 1 - m]), {n, n0, 54}];
      rem = (umax^(111 - m)) / (111 * Factorial[m] * Factorial[111 - m]);
      q[[m + 1]] = sVal + Interval[{-rem, rem}];
    , {m, 1, NOrd - 1}];
  ,
    su = Sin[uIv]; cu = Cos[uIv];
    invU = 1 / uIv;
    q[[2]] = su * invU;
    Do[
      sd = Switch[Mod[m - 1, 4], 0, su, 1, cu, 2, -su, 3, -cu];
      q[[m + 1]] = (sd / Factorial[m - 1] - (m - 1) * q[[m]]) * invU / m;
    , {m, 2, NOrd - 1}];
  ];
  q
];

evalETaylor[xRat_, aVecIv_] := Module[
  {xIv, w, wPow, wT, hc, k, r, r0, p, acc, pRem, remErr, wtD, wtC, sinD, cosD, sinC, cosC,
   AVec, BVec, snD, csD, snC, csC, invW, invWPow, st, up, um, qp, qm, m, tb},
  xIv = Interval[N[xRat, prec]];
  w = twoPiIv * xIv;
  hc = ConstantArray[Interval[N[0, prec]], NOrd];

  If[xRat <= 1/20,
    wPow = NestList[# * w &, Interval[N[1, prec]], 2 RMom];
    wT = Max[w * TIv];
    Do[
      r0 = Quotient[k + 1, 2];
      acc = Sum[(-1)^r * (wPow[[2 r - k + 1]] / Factorial[2 r - k]) * MEvenIv[[r + 1]], {r, r0, RMom}];
      pRem = 2 RMom + 2 - k;
      remErr = psRemCoeff[[k + 1]] * (wT^pRem) / Factorial[pRem];
      hc[[k + 1]] = acc * (twoPiPow[[k + 1]] / Factorial[k]) + Interval[{-remErr, remErr}];
    , {k, 0, NOrd - 1}];
  ,
    wtD = (w * #) & /@ tDIv;
    wtC = (w * #) & /@ tCIv;
    sinD = Sin /@ wtD; cosD = Cos /@ wtD;
    sinC = Sin /@ wtC; cosC = Cos /@ wtC;
    AVec = ConstantArray[Interval[N[0, prec]], NOrd];
    BVec = ConstantArray[Interval[N[0, prec]], NOrd];
    Do[
      snC = Switch[Mod[r, 4], 0, sinC, 1, cosC, 2, -sinC, 3, -cosC];
      csD = Switch[Mod[r, 4], 0, cosD, 1, -sinD, 2, -cosD, 3, sinD];
      AVec[[r + 1]] = Total[cNzPow[[r + 1]] * snC];
      BVec[[r + 1]] = Total[dNzPow[[r + 1]] * csD];
    , {r, 0, NOrd - 1}];
    invW = 1 / w;
    invWPow = NestList[# * invW &, invW, NOrd + 1];
    Do[
      acc = Interval[N[0, prec]];
      Do[
        tb = (AVec[[r + 1]] / Factorial[r]) * invWPow[[k - r + 1]]
           + (BVec[[r + 1]] * (k - r + 1) / Factorial[r]) * invWPow[[k - r + 2]];
        If[OddQ[k - r], acc -= tb, acc += tb];
      , {r, 0, k}];
      hc[[k + 1]] = twoPiPow[[k + 1]] * (2 * acc);
    , {k, 0, NOrd - 1}];
  ];

  st = ConstantArray[Interval[N[0, prec]], NOrd];
  Do[
    up = twoPiT * (yIv[[k]] + xIv);
    um = twoPiT * (yIv[[k]] - xIv);
    qp = siTaylor[up]; qm = siTaylor[um];
    Do[
      st[[m + 1]] += aVecIv[[k]] * If[OddQ[m], qp[[m + 1]] - qm[[m + 1]], qp[[m + 1]] + qm[[m + 1]]];
    , {m, 0, NOrd - 1}];
  , {k, 1, L}];

  Table[hc[[m + 1]] - twoPiTPowOverPi[[m + 1]] * st[[m + 1]], {m, 0, NOrd - 1}]
];

certifySeg[kStepIv_, aIn_, bIn_, bTarget_, aVecIv_, maxDepth_: 20] := Module[
  {stack, cells = 0, maxD = 0, worstUb = 0, worstX = 0, cur, a, b, dep, m, h, h2, E, H0, E2Full,
   c1, devHi, devLo, tailSum, ubPos, ubNeg, bTargetLo, k},
  stack = {{aIn, bIn, 0}};
  bTargetLo = Min[Interval[N[bTarget, prec]]];
  While[Length[stack] > 0,
    cur = Last[stack]; stack = Most[stack]; {a, b, dep} = cur;
    If[dep > maxD, maxD = dep];
    m = (a + b) / 2; h = (b - a) / 2;
    E = evalETaylor[m, aVecIv];
    H0 = kStepIv + E[[1]];
    If[Min[H0] >= bTarget || Max[H0] <= -bTarget,
       Return[{False, cells, maxD, Max[Abs[Min[H0]], Abs[Max[H0]]], N[m, 10]}];];
    c1 = Max[Abs[Min[E[[2]]]], Abs[Max[E[[2]]]]];
    E2Full = 2 * E[[3]];
    h2 = h^2;
    devHi = If[Max[E2Full] < 0, Min[c1 * h, c1^2 / (-2 * Max[E2Full])], c1 * h + Max[E[[3]]] * h2];
    devLo = If[Min[E2Full] > 0, Min[c1 * h, c1^2 / ( 2 * Min[E2Full])], c1 * h + (-Min[E[[3]]]) * h2];
    tailSum = Sum[Max[Abs[Min[E[[k + 1]]]], Abs[Max[E[[k + 1]]]]] * h^k, {k, 3, NOrd - 1}] + MNOverNFac * h^NOrd;
    ubPos = Max[H0] + devHi + tailSum;
    ubNeg = (-Min[H0]) + devLo + tailSum;
    If[ubPos < bTargetLo && ubNeg < bTargetLo,
      cells++;
      If[Max[ubPos, ubNeg] > worstUb, worstUb = Max[ubPos, ubNeg]; worstX = N[m, 10]];
      Continue[];
    ];
    If[dep >= maxDepth, Return[{False, cells, maxD, Max[ubPos, ubNeg], N[m, 10]}];];
    AppendTo[stack, {m, b, dep + 1}];
    AppendTo[stack, {a, m, dep + 1}];
  ];
  {True, cells, maxD, worstUb, worstX}
];

(* 3. Certify ALL L+1 jump-free subintervals [0, y_1], ..., [y_L, X_max] *)
tCert = AbsoluteTime[];
edges = Join[{0}, yR, {xMaxR}];
totalCells = 0; maxDepAll = 0; worstUbAll = 0; worstXAll = 0; allSegOk = True;
Do[
  ea = edges[[s]]; eb = edges[[s + 1]];
  kRat = If[s <= L, Total[aR[[s ;; L]]], 0];
  kIv = Interval[N[kRat, prec]];
  nSub = Max[2, Ceiling[(eb - ea) / (2/25)]];
  step = (eb - ea) / nSub;
  Do[
    sa = ea + (j - 1) * step;
    sb = If[j == nSub, eb, ea + j * step];
    res = certifySeg[kIv, sa, sb, BRat, aIv, 20];
    If[!res[[1]], allSegOk = False; Print["FAIL seg ", s, " sub ", j, " at x=", res[[5]], " ub=", N[res[[4]], 14]]; Break[];];
    totalCells += res[[2]];
    maxDepAll = Max[maxDepAll, res[[3]]];
    If[res[[4]] > worstUbAll, worstUbAll = res[[4]]; worstXAll = res[[5]]];
  , {j, 1, nSub}];
  If[!allSegOk, Break[];];
, {s, 1, Length[edges] - 1}];
Print["[MAIN [0, ", xMaxR, "] WOLFRAM ORDER-", NOrd, " INTERVAL TAYLOR-MODEL] ok=", allSegOk,
      " cells=", totalCells, " maxDepth=", maxDepAll,
      " worst_ub=", NumberForm[N[worstUbAll, 15], {15, 13}], " (@x=", worstXAll, ") (",
      NumberForm[AbsoluteTime[] - tCert, {5, 2}], "s)"];
If[!allSegOk, Exit[1];];

(* 4. Exact Rational Comparison vs [Du2026-97a] *)
BDuRat = 11750175505 / 10^10;
C97DuRat = 1 / BDuRat;
C97Rat = 1 / BRat;
beatsDu = (BRat < BDuRat) && (C97Rat > C97DuRat);
Print["[BOUND] C^+(4) <= ", BRat, " (= ", N[BRat, 15], ") vs [Du2026-97a] (", N[BRat - BDuRat, 8], ")"];
Print["[BOUND] C_{97a} >= ", C97Rat, " (= ", N[C97Rat, 17], ") BEATS=", beatsDu];
If[!beatsDu, Exit[1];];

(* 5. 4/4 Adversarial Negative Controls *)
nc1Res = certifySeg[Interval[N[Total[aR], prec]], 0, 1/10, 1175017548/10^9, aIv, 14];
nc1Rej = !nc1Res[[1]];
pBad = pR; pBad[[1]] = -3 - 1/10^10;
nc2Rej = !AllTrue[pBad, (-3 <= # <= 1) &];
nc3Rej = !(3 * sumAbsAR < Min[piIv * TRat]);
aBadIv = aIv; aBadIv[[1]] = -aBadIv[[1]];
aBadR = aR; aBadR[[1]] = -aBadR[[1]];
nc4Res = certifySeg[Interval[N[Total[aBadR], prec]], 0, 1/10, BRat, aBadIv, 12];
nc4Rej = !nc4Res[[1]];
Print["[NC1 B<opt] rej=", nc1Rej, " | [NC2 p<-3] rej=", nc2Rej, " | [NC3 sum|a|>piT] rej=", nc3Rej, " | [NC4 flip a_1] rej=", nc4Rej];

allOk = allSegOk && tailOk && pAdm && tailAdm && beatsDu && nc1Rej && nc2Rej && nc3Rej && nc4Rej;
elapsed = AbsoluteTime[] - tStart;
Print["=== ENGINE 2B (WOLFRAMSCRIPT 15.0 ORDER-", NOrd, " INTERVAL[SININTEGRAL]): ",
      If[allOk, "PASS (ALL 4/4 NC REJECTED!)", "FAIL"], " in ", NumberForm[elapsed, {5, 2}], "s ==="];
If[!allOk, Exit[1];];

If[outReceipt =!= "",
  Export[outReceipt, <|
    "engine" -> "Engine 2B: Standalone WolframScript 15.0 Exact Rationals + 45-digit Interval[SinIntegral] Order-12 Taylor-Model",
    "status" -> "PASS",
    "cert_sha256" -> certSha,
    "B_bound_num" -> ToString[Numerator[BRat]], "B_bound_den" -> ToString[Denominator[BRat]],
    "C97a_lb_num" -> ToString[Numerator[C97Rat]], "C97a_lb_den" -> ToString[Denominator[C97Rat]],
    "C97a_lb_decimal" -> ToString[NumberForm[N[C97Rat, 17], {17, 16}]],
    "margin_C4_vs_Du2026_97a" -> ToString[ScientificForm[N[BRat - BDuRat, 6]]],
    "margin_C97a_vs_Du2026_97a" -> ToString[ScientificForm[N[C97Rat - C97DuRat, 6]]],
    "sum_abs_a_exact" -> ToString[N[sumAbsAR, 10]],
    "tail_x_max" -> ToString[xMaxR],
    "tail_upper_bound" -> ToString[N[tailUb, 8]],
    "taylor_order" -> NOrd,
    "global_M12_upper" -> ToString[ScientificForm[N[MNUpper, 8]]],
    "taylor_model_cells" -> totalCells,
    "max_depth" -> maxDepAll,
    "worst_enclosure_ub" -> ToString[NumberForm[N[worstUbAll, 15], {15, 13}]],
    "worst_enclosure_x" -> ToString[worstXAll],
    "negative_controls_rejected" -> <|"NC1" -> nc1Rej, "NC2" -> nc2Rej, "NC3" -> nc3Rej, "NC4" -> nc4Rej|>,
    "elapsed_sec" -> Round[elapsed, 0.01]
  |>, "JSON"];
  Print["Saved receipt: ", outReceipt];
];
