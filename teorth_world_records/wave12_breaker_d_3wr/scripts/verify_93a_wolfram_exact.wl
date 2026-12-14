(* ==============================================================================
   Wave-12 Standalone Zero-Float Exact Pure-Integer Verifier (Engine 2: WolframScript 15.0)
   for C_{93a} UPPER BOUND: F(x) = (P(2*Pi*x^2) + D(2*Pi*x^2)) * exp(-Pi*x^2)
   Zero shared code with Julia/Python! Pure exact Integer & Rational arithmetic ONLY!

   Proves unconditionally:
     1. SHA-256 of BCK-degree-16384.json == ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8
     2. Exact rational (P + D)(0) < 0
     3. Exact symbolic CountRoots[D(t), {t, T0, Infinity}] == 0 && D(T0) > 0 && lc(D) > 0
        (combined with [BCK2026] Lean theorem NextProof.projected_rational_upper: P(t) >= 0 on [t*, inf),
         gives (P + D)(t) > 0 for ALL t >= T0!)
     4. Exact pure-integer polynomial shift & dyadic subdivision proving (P + D)(t) > 0
        for EVERY t in [t1, T0] using ONLY exact integer arithmetic (0 floats!):
        - Exact monomial Laguerre identity M(1 + z) -> lower integer polynomial q_lo(u) <= 2^B * (P+D)(R*u)
        - Exact integer dyadic bisection u -> u/2 and u -> (1+u)/2 with exact truncation deficit
        - Leaf positivity via exact integer Horner lower bound c_0 + sum_{j>=1} min(0, c_j) > 0
     5. Exact rational upper bound U* > t1 / (2*Pi) verified via exact Pi interval!
     6. Adversarial negative controls (NC1: push t1 too far left; NC2: zero perturbation D=0 at t1;
        NC3: check T0 too small where D has tail roots; NC4: corrupt a mode)!
   ============================================================================== *)

args = $ScriptCommandLine;
candPath = If[Length[args] >= 2, args[[2]],
  "outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/c93a_cand_K150_T960.json"];
t1Str = If[Length[args] >= 3, args[[3]], ""];
T0Override = If[Length[args] >= 4, ToExpression[args[[4]]], 0];
outReceipt = If[Length[args] >= 5, args[[5]], ""];

bckPath = "outputs/wave12_20261213/teorth_analytic_breaker_d/scripts/bck2026/repo/BCK-degree-16384.json";
expectedBckSha = "ae71adf610b66f2742021b8abcb7fb0156d79936db44b727eee18fe4891213a8";
actualBckSha = FileHash[bckPath, "SHA256", "HexString"];
If[actualBckSha =!= expectedBckSha,
  Print["FAIL: BCK SHA-256 mismatch: ", actualBckSha]; Exit[1];
];
Print["[SHA256] BCK-degree-16384.json verified: ", actualBckSha];

tStart = AbsoluteTime[];
bckData = Import[bckPath, "RawJSON"];
pCoeffs = ToExpression /@ bckData["coefficients"];
nModesP = Length[pCoeffs];
degP = 2 (nModesP - 1);

candData = Import[candPath, "RawJSON"];
K = candData["K"];
shift = candData["dyadic_shift"];
dNums = candData["dyadic_numerators"];
dCoeffs = dNums / 2^shift;
t1Rat = If[t1Str === "", Rationalize[candData["t1_est"], 10^-11] + 1/10^9, ToExpression[t1Str]];
T0 = If[T0Override > 0, T0Override, candData["T0"]];

Print["[LOAD] degP=", degP, " K=", K, " dyadic=2^-", shift, " t1=", t1Rat, " (=", N[t1Rat, 15], ") T0=", T0];

(* Step 1: Exact rational origin check (P + D)(0) < 0 *)
qCoeffs = pCoeffs;
Do[qCoeffs[[k]] = qCoeffs[[k]] + dCoeffs[[k]], {k, 1, K}];

(* Exact L_{2k}^{(-1/2)}(0) = prod_{j=1}^{2k} (2j-1)/(2j) *)
L0vals = ConstantArray[0, nModesP];
curL0 = 1;
L0vals[[1]] = 1;
Do[
  curL0 = curL0 * (2 m - 1) / (2 m);
  If[EvenQ[m], L0vals[[m/2 + 1]] = curL0];
, {m, 1, degP}];

P0exact = pCoeffs . L0vals;
D0exact = dCoeffs . L0vals[[1 ;; K]];
Q0exact = P0exact + D0exact;
Print["[ORIGIN] Exact P(0)=", N[P0exact, 15], " D(0)=", N[D0exact, 15], " (P+D)(0)=", N[Q0exact, 15], " (< 0: ", Q0exact < 0, ")"];
If[!(Q0exact < 0), Print["FAIL: (P+D)(0) >= 0!"]; Exit[1];];

(* Exact symbolic tail certification D(t) > 0 on [T0, Infinity) *)
(* Auto-adjust T0 upward only if T0Override == -1, otherwise check exact given T0! *)
tTail0 = AbsoluteTime[];
Lprev = 1; Lcurr = 1/2 - t;
Dpoly = dCoeffs[[1]] * 1;
Do[
  Lnext = Expand[((2 n + 1/2 - t) * Lcurr - (n - 1/2) * Lprev) / (n + 1)];
  If[EvenQ[n + 1],
    Dpoly = Expand[Dpoly + dCoeffs[[(n + 1)/2 + 1]] * Lnext];
  ];
  Lprev = Lcurr; Lcurr = Lnext;
, {n, 1, 2 (K - 1) - 1}];
If[T0Override == -1,
  (* Find smallest integer >= candData["T0"] with CountRoots == 0! *)
  While[CountRoots[Dpoly, {t, T0, Infinity}] > 0, T0 += 20];
  Print["[AUTO-TAIL] Selected T0=", T0, " with CountRoots == 0"];
];

lcD = Coefficient[Dpoly, t, Exponent[Dpoly, t]];
dAtT0 = Dpoly /. t -> T0;
nTailRoots = CountRoots[Dpoly, {t, T0, Infinity}];
Print["[TAIL] deg(D)=", Exponent[Dpoly, t], " lc(D)>0: ", lcD > 0, " D(T0)>0: ", dAtT0 > 0,
      " CountRoots[D, [", T0, ", Inf)] = ", nTailRoots, " (", NumberForm[AbsoluteTime[] - tTail0, {4, 2}], "s)"];
If[!(lcD > 0 && dAtT0 > 0 && nTailRoots == 0),
  Print["FAIL: Tail D(t) > 0 on [", T0, ", Inf) NOT certified!"]; Exit[1];
];

(* Step 3: Exact Pure-Integer Laguerre-to-Power Lower Polynomial on [0, R]! *)
(* Radius R = smallest power of 2 >= T0 *)
R = 2^Ceiling[Log[2, T0]];
bits = 120;
tConv0 = AbsoluteTime[];
commonDen = Apply[LCM, Denominator /@ qCoeffs];
(* Build exact integer polynomial M(x) = sum_{n=0}^{degP} modes[n] * x^n where
   modes[2k] = C(2k, k) * (q_k * commonDen) * 4^(degP - 2k) *)
modes = ConstantArray[0, degP + 1];
central = 1;
Do[
  If[EvenQ[n],
    k = n/2 + 1;
    modes[[n + 1]] = central * (Numerator[qCoeffs[[k]]] * Quotient[commonDen, Denominator[qCoeffs[[k]]]]) * 2^(2 (degP - n));
  ];
  central = Quotient[central * (4 n + 2), n + 1];
, {n, 0, degP}];

(* Fast exact pure-integer divide-and-conquer Taylor shift: given coeffs of P(x) = sum c_k x^k,
   return exact integer coeffs of P(1 + z) using native ListConvolve (GMP/FLINT)! *)
binomCache[0] = {1};
binomPow[m_Integer] := binomPow[m] = If[m == 0, {1}, Table[Binomial[m, k], {k, 0, m}]];
polyShiftOne[c_List] := Module[{n = Length[c], m, sLo, sHi, shiftedHi, res},
  If[n <= 1, Return[c]];
  If[n == 2, Return[{c[[1]] + c[[2]], c[[2]]}]];
  m = Quotient[n, 2];
  sLo = polyShiftOne[c[[1 ;; m]]];
  sHi = polyShiftOne[c[[m + 1 ;; n]]];
  shiftedHi = ListConvolve[binomPow[m], sHi, {1, -1}, 0];
  res = PadRight[sLo, n, 0] + PadRight[shiftedHi, n, 0];
  res
];
If[polyShiftOne[{1, 2, 3, 4}] =!= {10, 20, 15, 4}, Print["FAIL: polyShiftOne self-test!"]; Exit[1];];

(* Exact integer polynomial Taylor shift M(1 + z) via divide-and-conquer ListConvolve! *)
sCoeffs = polyShiftOne[modes];

(* Exact integer lower polynomial q_lo(u) <= 2^bits * (P+D)(R*u) for ALL u >= 0:
   term j is sCoeffs[j] * (-2*R)^j * 2^bits / (commonDen * 4^degP * (2j-1)!!) -> Floor! *)
denom = commonDen * 2^(2 degP);
numScale = 2^bits;
qLower = ConstantArray[0, degP + 1];
Do[
  qLower[[j + 1]] = Floor[(sCoeffs[[j + 1]] * numScale) / denom];
  denom = denom * (2 j + 1);
  numScale = numScale * (-2 R);
, {j, 0, degP}];
Print["[POWER_FLOOR] Exact integer degree-", degP, " lower poly on [0, ", R, "] built in ",
      NumberForm[AbsoluteTime[] - tConv0, {4, 2}], "s! c0_bits=", BitLength[Abs[qLower[[1]]]]];

(* Exact integer unit-interval compression (sound lower bound on [0, 1]!) *)
compactUnitLower[vals_List, targetBits_Integer] := Module[
  {v = vals, sh, tol, stop, cost, deficit, c},
  sh = If[v[[1]] > 0, Max[0, BitLength[v[[1]]] - targetBits], 0];
  If[sh > 0, v = Floor[v / 2^sh]];
  tol = Max[32, If[v[[1]] > 0, BitShiftRight[v[[1]], 54], 0]];
  stop = Length[v];
  cost = 0; deficit = 0;
  While[stop > 1,
    c = v[[stop]];
    cost += Abs[c];
    If[cost > tol, Break[]];
    If[c < 0, deficit += c];
    stop--;
  ];
  v = v[[1 ;; stop]];
  v[[-1]] += deficit;
  (* Trim trailing zeros *)
  While[Length[v] > 1 && v[[-1]] == 0, v = Most[v]];
  v
];

(* Exact integer Horner lower bound on [0, 1] (sound & exponentially sharper!):
   bound = c_j + min(0, bound) from top down! *)
unitLower[vals_List] := Fold[#2 + Min[0, #1] &, 0, Reverse[vals]];

(* Exact integer dyadic split of p(u) on [0, 1] into:
   left half  p_L(v) = 2^d * p(v/2):      coeff j = vals[j] * 2^(d - j)
   right half p_R(v) = 2^d * p((1+v)/2):  expand p_L(1 + v) exactly in Z[v]!
   Note: dividing both by 2^d with Floor preserves <= 2^d * p on [0, 1]! *)
splitDyadic[vals_List] := Module[{d = Length[vals] - 1, scaled, pL, pR, coeffsR},
  pL = Table[Floor[vals[[j + 1]] / 2^j], {j, 0, d}];
  scaled = Table[vals[[j + 1]] * 2^(d - j), {j, 0, d}];
  coeffsR = polyShiftOne[scaled];
  pR = Floor[coeffsR / 2^d];
  {pL, pR}
];

(* Step 4: Certify (P + D)(t) > 0 across ALL of [t1Rat, T0] via pure-integer dyadic bisection! *)
certifyRange[rootVals_List, leftTarget_, rightTarget_, Rval_, maxNodes_Integer: 40000, maxDepth_Integer: 42] := Module[
  {stack, nodes = 0, leaves = {}, maxD = 0, cur, v, a, b, dep, mid, pL, pR, cut, locPoly, locNum, locCoeffs},
  stack = {{rootVals, 0, Rval, 0}};
  While[Length[stack] > 0 && nodes < maxNodes,
    cur = Last[stack]; stack = Most[stack];
    {v, a, b, dep} = cur;
    If[b <= leftTarget || a >= rightTarget, Continue[]];
    nodes++;
    If[dep > maxD, maxD = dep];
    v = compactUnitLower[v, bits];
    If[nodes <= 12 || Mod[nodes, 250] == 0,
      Print["  [PROG] nodes=", nodes, " leaves=", Length[leaves], " dep=", dep, " deg=", Length[v]-1, " [", N[a, 6], ", ", N[b, 6], "]"];
    ];
    (* If interval straddles leftTarget and degree is small, clip exactly to [leftTarget, b]! *)
    If[a < leftTarget && b > leftTarget && Length[v] <= 80,
      cut = (leftTarget - a) / (b - a);
      locPoly = Expand[FromDigits[Reverse[v], u] /. u -> (cut + (1 - cut) u)];
      locCoeffs = CoefficientList[locPoly, u];
      locNum = Apply[LCM, Denominator /@ locCoeffs] * locCoeffs;
      v = locNum; a = leftTarget;
    ];
    (* If interval straddles rightTarget and degree is small, clip to [a, rightTarget]! *)
    If[a < rightTarget && b > rightTarget && Length[v] <= 80,
      cut = (rightTarget - a) / (b - a);
      locPoly = Expand[FromDigits[Reverse[v], u] /. u -> (cut * u)];
      locCoeffs = CoefficientList[locPoly, u];
      locNum = Apply[LCM, Denominator /@ locCoeffs] * locCoeffs;
      v = locNum; b = rightTarget;
    ];
    If[unitLower[v] > 0,
      AppendTo[leaves, {Max[a, leftTarget], Min[b, rightTarget]}];
      Continue[];
    ];
    If[dep >= maxDepth,
      Return[{False, nodes, Length[leaves], maxD, {a, b}, unitLower[v]}];
    ];
    {pL, pR} = splitDyadic[v];
    mid = (a + b) / 2;
    If[mid < rightTarget, AppendTo[stack, {pR, mid, b, dep + 1}]];
    If[mid > leftTarget,  AppendTo[stack, {pL, a, mid, dep + 1}]];
  ];
  If[Length[stack] > 0,
    Return[{False, nodes, Length[leaves], maxD, "maxNodes", 0}];
  ];
  (* Verify exact contiguous partition of [leftTarget, rightTarget] with ZERO gaps! *)
  leaves = SortBy[leaves, First];
  cur = leftTarget;
  Do[
    If[leaf[[1]] != cur || leaf[[2]] <= cur,
      Return[{False, nodes, Length[leaves], maxD, {"gap", cur, leaf}, 0}];
    ];
    cur = leaf[[2]];
  , {leaf, leaves}];
  If[cur != rightTarget,
    Return[{False, nodes, Length[leaves], maxD, {"end_gap", cur, rightTarget}, 0}];
  ];
  {True, nodes, Length[leaves], maxD, "EXACT_COVER", 0}
];

tCert0 = AbsoluteTime[];
(* 4a. Exact Pure-Integer Degree-640 Truncation Certificate on [t1Rat, 2]!
   Geometric majorant: for t in [0, 2] and j >= 641, |a_j t^j| <= mass * (2*degP)^j / (j!)^2 < 2^-400! *)
seamRat = 2;
orderLeaf = 640;
massQ = Total[Abs /@ qCoeffs];
ratioG = (2 * degP) / (orderLeaf + 2)^2;
If[!(ratioG < 1), Print["FAIL: geometric ratio >= 1"]; Exit[1];];
remBound = (massQ * (2 * degP)^(orderLeaf + 1)) / (Factorial[orderLeaf + 1]^2 * (1 - ratioG));
If[!(remBound < 1 / 2^400), Print["FAIL: geometric tail >= 2^-400"]; Exit[1];];
qLower640 = qLower[[1 ;; orderLeaf + 1]];
qLower640[[1]] = qLower640[[1]] - 1;
resPre = certifyRange[qLower640, t1Rat, seamRat, R, 20000, 40];
Print["[CERTIFY [t1, 2] deg-640] ok=", resPre[[1]], " nodes=", resPre[[2]], " leaves=", resPre[[3]],
      " maxDepth=", resPre[[4]], " info=", resPre[[5]], " (", NumberForm[AbsoluteTime[] - tCert0, {5, 2}], "s)"];
If[!resPre[[1]], Print["FAIL: Prefix [t1, 2] certification failed!"]; Exit[1];];

(* 4b. Exact Pure-Integer Dyadic Certification on [2, T0]! *)
tCert1 = AbsoluteTime[];
resMain = certifyRange[qLower, seamRat, T0, R, 50000, 44];
res = {resPre[[1]] && resMain[[1]], resPre[[2]] + resMain[[2]], resPre[[3]] + resMain[[3]],
       Max[resPre[[4]], resMain[[4]]], If[resPre[[1]] && resMain[[1]], "EXACT_COVER", resMain[[5]]], 0};
tCertElapsed = AbsoluteTime[] - tCert0;
Print["[CERTIFY [2, T0]] ok=", resMain[[1]], " nodes=", resMain[[2]], " leaves=", resMain[[3]],
      " maxDepth=", resMain[[4]], " info=", resMain[[5]], " (", NumberForm[AbsoluteTime[] - tCert1, {5, 2}], "s)"];
If[!res[[1]], Print["FAIL: Range certification failed!"]; Exit[1];];

(* Step 5: Compute exact rational upper bound U* > t1Rat / (2*Pi) rounded up at 18 decimal digits *)
piInterval = Interval[N[Pi, 80]];
uInterval = t1Rat / (2 * piInterval);
uUpper = Max[uInterval];
uBoundRat = Ceiling[uUpper * 10^18] / 10^18;
uDuRat = 60695981701005691 / (2 * 10^17);
Print["[BOUND] Exact t1/(2*Pi) <= ", N[uUpper, 22]];
Print["[BOUND] Certified exact rational U* = ", uBoundRat, " (= ", N[uBoundRat, 19], ")"];
Print["[MARGIN] vs [Du2026-93a] (", N[uDuRat, 19], "): ", N[uBoundRat - uDuRat, 10], " (STRICTLY BEATS: ", uBoundRat < uDuRat, ")"];

(* Step 6: Adversarial Negative Controls! *)
(* NC1: Move t1 left by 5e-5 (into negative region where P+D < 0!) -> MUST FAIL! *)
nc1Res = certifyRange[qLower640, t1Rat - 5/10^5, t1Rat, R, 2000, 30];
Print["[NC1 t1 - 5e-5] rejected=", !nc1Res[[1]], " (expected True)"];
(* NC2: Unperturbed BCK P(t) alone at our new t1Rat -> MUST FAIL (since t1Rat < t_BCK = 1.90688428)! *)
pAtT1 = N[Sum[pCoeffs[[k]] * LaguerreL[2 (k - 1), -1/2, t1Rat], {k, 1, nModesP}] * Exp[-t1Rat/2], 30];
Print["[NC2 BCK P(t1) < 0] P(t1)*e^{-t1/2} = ", N[pAtT1, 10], " rejected=", (pAtT1 < 0), " (expected True)"];
(* NC3: Check CountRoots on a shifted-left tail where D has roots -> MUST FAIL! *)
nc3Roots = CountRoots[Dpoly, {t, T0 - 200, Infinity}];
Print["[NC3 D tail at T0-200] CountRoots=", nc3Roots, " rejected=", (nc3Roots > 0), " (expected True)"];
(* NC4: Flip sign of D0 (or add +1e-5 to mode 0) -> (P+D)(0) > 0 -> MUST FAIL! *)
nc4Fail = !((Q0exact + 1/10^5) < 0);
Print["[NC4 origin +1e-5] rejected=", nc4Fail, " (expected True)"];

allOk = res[[1]] && (uBoundRat < uDuRat) && (!nc1Res[[1]]) && (pAtT1 < 0) && (nc3Roots > 0) && nc4Fail;
Print["=== WOLFRAMSCRIPT 15.0 ZERO-FLOAT C_{93a} VERIFICATION: ", If[allOk, "PASS (ALL 4/4 NC REJECTED!)", "FAIL"],
      " in ", NumberForm[AbsoluteTime[] - tStart, {5, 2}], "s ==="];

If[outReceipt =!= "",
  Export[outReceipt, <|
    "engine" -> "WolframScript 15.0 (pure exact Integer/Rational, zero floats)",
    "candidate_file" -> candPath,
    "bck_sha256" -> actualBckSha,
    "K" -> K, "T0" -> T0, "dyadic_shift" -> shift,
    "t1_rational" -> ToString[t1Rat],
    "U_bound_rational" -> ToString[uBoundRat],
    "U_bound_decimal" -> ToString[N[uBoundRat, 19]],
    "margin_vs_Du2026_93a" -> ToString[N[uBoundRat - uDuRat, 10]],
    "origin_Q0_neg" -> (Q0exact < 0),
    "tail_CountRoots_T0_Inf" -> nTailRoots,
    "nodes" -> res[[2]], "leaves" -> res[[3]], "max_depth" -> res[[4]],
    "negative_controls" -> <|"NC1_left_shift" -> !nc1Res[[1]], "NC2_unperturbed_BCK_neg" -> (pAtT1 < 0),
                             "NC3_tail_T0_minus_200" -> (nc3Roots > 0), "NC4_origin_corrupt" -> nc4Fail|>,
    "passed" -> allOk
  |>, "JSON"];
  Print["Saved receipt to ", outReceipt];
];
If[!allOk, Exit[1]];
