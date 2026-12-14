(* ==============================================================================
   WAVE 9 INDEPENDENT WOLFRAMSCRIPT 15.0 SYMBOLIC & 60-DIGIT DUAL VERIFIER
   For Adaptive 1D/2D/3D Odd-Chebyshev Moment (mu, T_3, T_5) + Laplace-RKHS SDP
   ============================================================================== *)

outDir = "outputs/wave9_20261212/c1a_133_push";
toRat[s_String] := ToExpression[s];
toRat[x_?NumericQ] := Rationalize[x, 0];

Print["=== WAVE 9 WOLFRAMSCRIPT 15.0 INDEPENDENT DUAL VERIFICATION ==="];
tStart = AbsoluteTime[];

c1aData = Import[FileNameJoin[{outDir, "c1a_wave9_certs.json"}], "RawJSON"];
deg = c1aData["deg"];
n = deg + 1;
certs = c1aData["certificates"];
nCells = Length[certs];
alphas = Map[toRat, certs[[1]]["alphas"]];

(* 1. Exact Symbolic Verification of Odd Chebyshev Identities T_3 & T_5 *)
Clear[uu, vv, tt];
okT3 = Expand[ChebyshevT[3, uu] - ((8/5)*LegendreP[3, uu] - (3/5)*LegendreP[1, uu])] === 0;
okT5 = Expand[ChebyshevT[5, uu] - ((128/63)*LegendreP[5, uu] - (8/9)*LegendreP[3, uu] - (1/7)*LegendreP[1, uu])] === 0;
Print["Exact symbolic T_3, T_5 Legendre identities: T3=", okT3, " T5=", okT5];
If[!(okT3 && okT5), Exit[1]];

(* 2. Exact Rational 3D Cover Verification: Volume == 1 & Pairwise Disjoint Interiors *)
boxes = Table[
  {toRat[c["muL"]], toRat[c["muU"]], toRat[c["t3L"]], toRat[c["t3U"]], toRat[c["t5L"]], toRat[c["t5U"]]},
  {c, certs}
];
volSum = Total[Map[(#[[2]] - #[[1]])*(#[[4]] - #[[3]])*(#[[6]] - #[[5]]) &, boxes]];
okBounds = AllTrue[boxes, 0 <= #[[1]] < #[[2]] <= 1/4 && -1 <= #[[3]] < #[[4]] <= 1 && -1 <= #[[5]] < #[[6]] <= 1 &];
okDisjoint = True;
Do[
  With[{b1 = boxes[[i]], b2 = boxes[[j]]},
    If[b1[[1]] < b2[[2]] && b2[[1]] < b1[[2]] && b1[[3]] < b2[[4]] && b2[[3]] < b1[[4]] && b1[[5]] < b2[[6]] && b2[[5]] < b1[[6]],
      okDisjoint = False; Break[];
    ]
  ],
  {i, 1, nCells}, {j, i + 1, nCells}
];
Print["Exact 3D cover check: nCells=", nCells, " vol=", volSum, " bounds=", okBounds, " disjoint=", okDisjoint];
If[!(volSum === 1 && okBounds && okDisjoint), Exit[2]];

(* 3. Exact Symbolic LegendreP / ChebyshevT Basis + 65-Digit H_alpha^-1 *)
L2m = Table[Coefficient[LegendreP[j, uu], uu, m], {j, 0, deg}, {m, 0, deg}];
m2L = Inverse[L2m];
buildLegMat[polyUV_] := Module[{Cmono},
  Cmono = Table[Coefficient[Coefficient[polyUV, uu, p], vv, q], {p, 0, deg}, {q, 0, deg}];
  Transpose[m2L] . Cmono . m2L
];
MphiNum60 = N[Table[buildLegMat[Expand[ChebyshevT[k, (uu + vv)/2]]], {k, 0, deg}], 65];
MpsiNum60 = N[Table[buildLegMat[Expand[ChebyshevT[2 k, (uu - vv)/2]]], {k, 0, deg/2}], 65];

evenIdx = Range[1, n, 2];
buildHalpha[al_] := Table[
  If[EvenQ[j + k], With[{m = Min[j, k]}, 2*m*(m + 1)/al + 1 + If[j == k, al/(4*(2*j + 1)), 0]], 0],
  {j, 0, deg}, {k, 0, deg}
];
Mw0Num60 = Table[Inverse[N[buildHalpha[al], 65]], {al, alphas}];
Mw1Num60 = Table[
  Module[{He = buildHalpha[al][[evenIdx, evenIdx]], M = ConstantArray[0, {n, n}]},
    M[[evenIdx, evenIdx]] = 2*Inverse[N[He, 65]]; M
  ],
  {al, alphas}
];

addRank260[Q0_, zVec_, vVec_] := Module[{Q = Q0, zN = N[zVec, 65], vN = N[vVec, 65]},
  Q + Outer[Times, zN, vN] + Outer[Times, vN, zN]
];

assembleQ60[cert_] := Module[{muM, t3M, t5M, aR, bR, w1R, w0R, alpR, LR, Q, z1, z3, z5},
  muM = (toRat[cert["muL"]] + toRat[cert["muU"]])/2;
  t3M = (toRat[cert["t3L"]] + toRat[cert["t3U"]])/2;
  t5M = (toRat[cert["t5L"]] + toRat[cert["t5U"]])/2;
  aR = Map[toRat, cert["a"]]; bR = Map[toRat, cert["b"]];
  w1R = Map[toRat, cert["w1"]]; w0R = Map[toRat, cert["w0"]];
  alpR = Map[toRat, cert["alp"]]; LR = toRat[cert["L"]];
  Q = Sum[aR[[k]]*MphiNum60[[k]], {k, 1, n}] +
      Sum[bR[[k]]*MpsiNum60[[k]], {k, 1, deg/2 + 1}] +
      Sum[w1R[[m]]*Mw1Num60[[m]], {m, 1, Length[alphas]}] +
      Sum[w0R[[m]]*Mw0Num60[[m]], {m, 1, Length[alphas]}];
  z1 = ConstantArray[0, n]; z1[[1]] = -muM; z1[[2]] = 1/4;
  Q = addRank260[Q, z1, alpR];
  If[TrueQ[cert["use_t3"]],
    z3 = ConstantArray[0, n]; z3[[1]] = -t3M; z3[[2]] = -3/5; z3[[4]] = 8/5;
    Q = addRank260[Q, z3, Map[toRat, cert["eta3"]]];
  ];
  If[TrueQ[cert["use_t5"]],
    z5 = ConstantArray[0, n]; z5[[1]] = -t5M; z5[[2]] = -1/7; z5[[4]] = -8/9; z5[[6]] = 128/63;
    Q = addRank260[Q, z5, Map[toRat, cert["eta5"]]];
  ];
  Q[[1, 1]] -= N[LR, 65];
  (Q + Transpose[Q])/2
];

(* 4. Verify 60-Digit Cholesky Strict PD on ALL nCells! *)
allPD = True;
minChol = Infinity;
minCholIdx = -1;
Do[
  Module[{Q60 = assembleQ60[certs[[i]]], chol, mpiv},
    chol = Quiet[Check[CholeskyDecomposition[Q60], $Failed]];
    If[chol === $Failed,
      allPD = False; Print["FAILED Cholesky on idx=", certs[[i]]["idx"]],
      mpiv = Min[Diagonal[chol]]^2;
      If[mpiv < minChol, minChol = mpiv; minCholIdx = certs[[i]]["idx"]];
    ];
  ],
  {i, 1, nCells}
];
Print["ALL ", nCells, "/", nCells, " cells 60-digit Cholesky PD: ", allPD, " | global min_piv=", NumberForm[N[minChol, 8], 6], " (idx=", minCholIdx, ")"];

(* 5. Full 45-Digit Independent Continuous Bound Verification on 10 Tightest Cells! *)
verifyFullCellWL[cert_] := Module[
  {muL, muU, dMu, t3L, t3U, dT3, t5L, t5U, dT5, aR, bR, w1R, w0R, alpR, e3R, e5R,
   lam1R, mu0R, gamR, LR, p1, p2, p3, combos, Rmax, phiPos, phiNeg, psiPos,
   Apos, Aneg, Aiv, Bsq, Biv, Gmax, rhsIv, sqrtM, Mlb},
  muL = toRat[cert["muL"]]; muU = toRat[cert["muU"]]; dMu = (muU - muL)/2;
  t3L = toRat[cert["t3L"]]; t3U = toRat[cert["t3U"]]; dT3 = (t3U - t3L)/2;
  t5L = toRat[cert["t5L"]]; t5U = toRat[cert["t5U"]]; dT5 = (t5U - t5L)/2;
  aR = Map[toRat, cert["a"]]; bR = Map[toRat, cert["b"]];
  w1R = Map[toRat, cert["w1"]]; w0R = Map[toRat, cert["w0"]];
  alpR = Map[toRat, cert["alp"]];
  e3R = If[TrueQ[cert["use_t3"]], Map[toRat, cert["eta3"]], ConstantArray[0, n]];
  e5R = If[TrueQ[cert["use_t5"]], Map[toRat, cert["eta5"]], ConstantArray[0, n]];
  lam1R = toRat[cert["lam1"]]; mu0R = toRat[cert["mu0"]]; gamR = toRat[cert["gamma"]]; LR = toRat[cert["L"]];

  p1[x_] = Expand[dMu * Sum[alpR[[r]]*LegendreP[r - 1, x], {r, 1, n}]];
  p2[x_] = If[TrueQ[cert["use_t3"]], Expand[dT3 * Sum[e3R[[r]]*LegendreP[r - 1, x], {r, 1, n}]], 0];
  p3[x_] = If[TrueQ[cert["use_t5"]], Expand[dT5 * Sum[e5R[[r]]*LegendreP[r - 1, x], {r, 1, n}]], 0];

  combos = Which[
    !TrueQ[cert["use_t3"]] && !TrueQ[cert["use_t5"]], {p1[uu]},
    TrueQ[cert["use_t3"]] && !TrueQ[cert["use_t5"]], {p1[uu] + p2[uu], p1[uu] - p2[uu]},
    !TrueQ[cert["use_t3"]] && TrueQ[cert["use_t5"]], {p1[uu] + p3[uu], p1[uu] - p3[uu]},
    True, {p1[uu] + p2[uu] + p3[uu], p1[uu] + p2[uu] - p3[uu], p1[uu] - p2[uu] + p3[uu], p1[uu] - p2[uu] - p3[uu]}
  ];
  Rmax = Max[Map[
    Max[Abs[NMaxValue[{#, -1 <= uu <= 1}, uu, WorkingPrecision -> 50]],
        Abs[NMinValue[{#, -1 <= uu <= 1}, uu, WorkingPrecision -> 50]]] &,
    combos
  ]] + 10^-30;

  phiPos[x_] = Expand[Sum[aR[[k]]*ChebyshevT[k - 1, 2 x], {k, 1, n}] - lam1R - gamR*x] +
               Sum[If[w1R[[m]] > 0, w1R[[m]]*Exp[-alphas[[m]]*x], 0], {m, 1, Length[alphas]}];
  phiNeg[x_] = Expand[Sum[aR[[k]]*ChebyshevT[k - 1, -2 x], {k, 1, n}] - lam1R + gamR*x] +
               Sum[If[w1R[[m]] > 0, w1R[[m]]*Exp[-alphas[[m]]*x], 0], {m, 1, Length[alphas]}];
  psiPos[x_] = Expand[Sum[bR[[k]]*ChebyshevT[2 (k - 1), 2 x], {k, 1, deg/2 + 1}] - mu0R] +
               Sum[If[w1R[[m]] + w0R[[m]] > 0, (w1R[[m]] + w0R[[m]])*Exp[-alphas[[m]]*x], 0], {m, 1, Length[alphas]}];

  Apos = NIntegrate[Max[0, phiPos[tt]], {tt, 0, 1/2}, WorkingPrecision -> 45, PrecisionGoal -> 28, MaxRecursion -> 30];
  Aneg = NIntegrate[Max[0, phiNeg[tt]], {tt, 0, 1/2}, WorkingPrecision -> 45, PrecisionGoal -> 28, MaxRecursion -> 30];
  Aiv = Apos + Aneg;
  Bsq = 2*NIntegrate[Max[0, psiPos[tt]]^2, {tt, 0, 1/2}, WorkingPrecision -> 45, PrecisionGoal -> 28, MaxRecursion -> 30];
  Biv = Sqrt[Bsq];
  Gmax = Max[2*gamR*muL, 2*gamR*muU];
  rhsIv = N[LR - lam1R - mu0R - Gmax, 50] - 2*Rmax;
  sqrtM = (2*rhsIv)/(Biv + Sqrt[Biv^2 + 4*Aiv*rhsIv]);
  Mlb = sqrtM^2;
  <|"idx" -> cert["idx"], "dim" -> cert["dim"],
    "muL" -> cert["muL"], "muU" -> cert["muU"],
    "t3L" -> cert["t3L"], "t3U" -> cert["t3U"],
    "t5L" -> cert["t5L"], "t5U" -> cert["t5U"],
    "R_max_wolfram" -> N[Rmax, 15], "M_lb_wolfram" -> ToString[NumberForm[Mlb, 25]], "M_lb_float" -> N[Mlb, 16]|>
];

orderByLb = Ordering[Map[#["M_lb_float"] &, certs]];
spotIndices = orderByLb[[1 ;; Min[10, nCells]]];
spotRes = Map[verifyFullCellWL[certs[[#]]] &, spotIndices];
minSpot = MinimalBy[spotRes, #["M_lb_float"] &][[1]];
Print["Wolfram 45-digit check on 10 tightest cells DONE! Min M_lb = ", minSpot["M_lb_wolfram"], " (idx=", minSpot["idx"], ", dim=", minSpot["dim"], ")"];

outWL = <|
  "verifier" -> "WolframScript 15.0 Exact Symbolic & 60-Digit Cholesky + 45-Digit NIntegrate Independent Dual Verifier",
  "elapsed_sec" -> N[AbsoluteTime[] - tStart, 5],
  "n_cells" -> nCells,
  "exact_symbolic_T3_T5_identities" -> (okT3 && okT5),
  "exact_3d_cover_vol1_disjoint" -> (volSum === 1 && okBounds && okDisjoint),
  "all_cells_60dps_cholesky_PD" -> allPD,
  "global_min_cholesky_pivot_sq" -> N[minChol, 12],
  "global_min_cholesky_pivot_idx" -> minCholIdx,
  "binding_cell_wolfram_min" -> minSpot,
  "tightest_10_cells_45dps" -> spotRes
|>;
Export[FileNameJoin[{outDir, "c1a_wave9_wolfram15_verified.json"}], outWL, "JSON"];
Print["Saved c1a_wave9_wolfram15_verified.json in ", NumberForm[AbsoluteTime[] - tStart, 4], "s!"];
