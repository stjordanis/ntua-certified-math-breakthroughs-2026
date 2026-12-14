(* Engine 2 (Independent Zero-Float Verifier): WolframScript 15.0 Exact Rational + 80-Digit Interval[] for C_10c UB *)
(* Zero shared code with Engine 1. Reads witnesses/c10c_ub_world_record.json directly. *)

certPath = "outputs/wave13_20261213/teorth_combinatorial_breaker_g/witnesses/c10c_ub_world_record.json";
cert = Import[certPath, "RawJSON"];

parseRat[s_String] := ToExpression[s];
toI[r_] := Interval[N[r, 80]];
iBox[a_, b_] := Interval[{Min[Interval[N[a, 80]]], Max[Interval[N[b, 80]]]}];
posI[iv_] := Min[iv] > 0;
negI[iv_] := Max[iv] < 0;

(* 1. Exact Rational Bernstein Check *)
polyToBern[coeffs_List, deg_Integer] := Module[{d = Length[coeffs] - 1},
  Table[Sum[coeffs[[k + 1]] * Binomial[j, k] / Binomial[deg, k], {k, 0, Min[j, d]}], {j, 0, deg}]
];

verifyBarrier[bname_String, bspec_Association] := Module[
  {r0, afs, gam, del, bn, bb, M, oneMRho, nppPoly, prodPoly, diffPoly, bNpp, bBud},
  r0 = parseRat[bspec["rho0"]];
  afs = parseRat /@ bspec["a_coeffs"];
  gam = parseRat[bspec["gamma"]];
  del = parseRat[bspec["delta"]];
  bn = bspec["bern_deg_npp"];
  bb = bspec["bern_deg_budget"];
  M = Length[afs];
  If[Total[afs] =!= r0, Throw["FAIL sum(a) != rho0 in " <> bname]];
  oneMRho = Prepend[afs, 1 - r0];
  nppPoly = Table[2 m (2 m - 1) afs[[m]], {m, 1, M}];
  prodPoly = Table[0, {2 M}];
  Do[prodPoly[[i + j - 1]] += nppPoly[[i]] * oneMRho[[j]], {i, 1, M}, {j, 1, M + 1}];
  diffPoly = prodPoly;
  diffPoly[[1]] -= 2 gam;
  bNpp = polyToBern[nppPoly, bn];
  bBud = polyToBern[diffPoly, bb];
  If[Min[bNpp] <= 0 || Min[bBud] <= 0, Throw["FAIL Bernstein in " <> bname]];
  Print["  [PASS] Wolfram exact rational Bernstein ", bname, ": min_npp>0, min_bud>0"];
  <|"rho0" -> r0, "afs" -> afs, "gamma" -> gam, "delta" -> del|>
];

verifyAll[cSpec_Association, quiet_: False] := Module[
  {pp, cR, exps, dRs, x0R, xtR, g3R, bAll, bAsy, evalParts, p0, b0, b1, b2, cU0, cU1, cU2, q0, q1, q2,
   stack, leaves, maxD, item, aR, bR, dp, xB, ev, mR, evm, wXt, wB, Dt, Dpt, Dppt, Pt, Qt, A2t, A0t, Am2t,
   xt2, xt4, tVal, tSlope, invPhi, invRho, uAll, cAsy, addAsy, nSplit, xdA, marA, sA, kA, remA, usA, BA, netA,
   peakUb, peakN, tN, xN, dN, xInfA, tail300, xdS, marS, sS, kS, remS, usS, BS, netS, xInfS, cAsyV},

  pp = cSpec["phi_plus"];
  cR = parseRat[pp["c"]];
  exps = pp["exps"];
  dRs = parseRat /@ pp["d_coeffs"];
  x0R = parseRat[pp["x0"]];
  xtR = parseRat[pp["x_tail"]];
  g3R = parseRat[pp["g3_gluing"]];
  If[Min[dRs] < 0 || x0R <= 1 || xtR <= x0R || g3R <= 0, Throw["Bad phi_plus params"]];

  bAll = verifyBarrier["rho_all", cSpec["barriers"]["rho_all"]];
  bAsy = verifyBarrier["rho_asym", cSpec["barriers"]["rho_asym"]];

  evalParts[xI_] := Module[{w, Dv, Dp, Dpp, Pv, Qv, A2, A0, Am2, x2, x4, cl, ph, psiN, p2N, wp, wpp, g1, g2, pp1, pp2, psi, xa, xb, wa, wb},
    If[Min[xI] >= 1,
      xa = Interval[{Min[xI], Min[xI]}];
      xb = Interval[{Max[xI], Max[xI]}];
      wa = toI[cR] * xa * Exp[-xa^2 / 2];
      wb = toI[cR] * xb * Exp[-xb^2 / 2];
      w = Interval[{Min[wb], Max[wa]}],
      w = toI[cR] * xI * Exp[-xI^2 / 2]
    ];
    Dv = Interval[{1, 1}]; Dp = Interval[{0, 0}]; Dpp = Interval[{0, 0}];
    Do[
      With[{k = exps[[idx]], dk = toI[dRs[[idx]]]},
        Dv -= dk * w^k;
        If[k == 1, Dp -= dk, Dp -= dk * k * w^(k - 1)];
        If[k == 2, Dpp -= dk * 2, If[k > 2, Dpp -= dk * k * (k - 1) * w^(k - 2)]];
      ],
      {idx, 1, Length[exps]}
    ];
    Pv = Dv - w * Dp;
    Qv = -w * Dpp * Dv - 2 * Dp * Pv;
    A2 = Dv * Pv - (Dv - w) * Qv;
    A0 = -2 * Dv^2 * Dp - 3 * Dv * Pv + 2 * (Dv - w) * Qv;
    Am2 = -(Dv - w) * Qv;
    x2 = xI^2; x4 = x2^2;
    cl = A2 * x4 + A0 * x2 + Am2;
    ph = w / Dv;
    psiN = (x2 - 1) * Pv - 2 * Dv;
    p2N = w * Qv * (x2 - 1)^2 + Dv * Pv * x2 * (x2 - 3);
    wp = w * (1/xI - xI);
    wpp = w * (x2 - 3);
    g1 = Pv / Dv^2; g2 = Qv / Dv^3;
    pp1 = g1 * wp; pp2 = g2 * wp^2 + g1 * wpp;
    psi = -xI * pp1 - 2 * ph;
    <|"D" -> Dv, "P" -> Pv, "Q" -> Qv, "cleared" -> cl, "phi" -> ph,
      "phi_p" -> pp1, "phi_pp" -> pp2, "psi" -> psi, "psi_num" -> psiN, "p2_num" -> p2N|>
  ];

  (* 2. Gluing on (0, x0] *)
  p0 = evalParts[toI[x0R]];
  If[!(posI[p0["D"]] && Min[p0["phi"]] > 1 && negI[p0["phi_p"]] && posI[p0["phi_pp"]] && posI[p0["psi"]]),
    Throw["Gluing boundary failed"]];
  b0 = p0["phi"];
  b1 = -toI[x0R]^2 * p0["phi_p"];
  b2 = toI[x0R]^4 * p0["phi_pp"] / 2 - toI[x0R] * b1;
  If[!(posI[b1] && (Min[b2] >= 0 || Max[b2^2 - 3 * b1 * toI[g3R]] < 0)), Throw["Gluing phi'<0 failed"]];
  cU0 = p0["psi"]; cU1 = 2 * b2 / toI[x0R] - b1; cU2 = 3 * toI[g3R] / toI[x0R];
  If[!(posI[cU0] && (Min[cU1] >= 0 || Max[cU1^2 - 4 * cU0 * cU2] < 0)), Throw["Gluing psi>0 failed"]];
  q0 = 2 * b1 / toI[x0R] + 2 * b2;
  q1 = 2 * b1 + 4 * b2 / toI[x0R] + 6 * toI[g3R];
  q2 = 4 * b2 + 6 * toI[g3R] / toI[x0R];
  If[!(posI[q0] && posI[q1] && posI[q2]), Throw["Gluing phi''>0 failed"]];
  If[!quiet, Print["  [PASS] Wolfram C^2 inverse-gluing verified"]];

  (* 3. Adaptive compact cover of [x0, x_tail] *)
  stack = {{x0R, xtR, 0}};
  leaves = 0; maxD = 0;
  While[Length[stack] > 0,
    item = stack[[-1]]; stack = Drop[stack, -1];
    {aR, bR, dp} = item;
    If[dp > 20, Throw["Cover depth exceeded"]];
    xB = iBox[aR, bR];
    ev = evalParts[xB];
    If[posI[ev["D"]] && posI[ev["P"]] && posI[ev["psi_num"]] && posI[ev["p2_num"]] && posI[ev["cleared"]],
      leaves++; If[dp > maxD, maxD = dp],
      mR = (aR + bR) / 2;
      evm = evalParts[toI[mR]];
      If[!posI[evm["D"]] || !posI[evm["P"]] || !posI[evm["psi_num"]] || !posI[evm["p2_num"]] || !posI[evm["cleared"]],
        Throw["Pointwise violation in compact cover"]];
      AppendTo[stack, {mR, bR, dp + 1}];
      AppendTo[stack, {aR, mR, dp + 1}];
    ];
  ];
  If[!quiet, Print["  [PASS] Wolfram 80-digit Interval compact cover: ", leaves, " leaves (max_depth=", maxD, ")"]];

  (* 4. Analytic tail [x_tail, +inf) *)
  wXt = toI[cR] * toI[xtR] * Exp[-toI[xtR]^2 / 2];
  wB = Interval[{0, Max[wXt]}];
  Dt = Interval[{1, 1}]; Dpt = Interval[{0, 0}]; Dppt = Interval[{0, 0}];
  Do[
    With[{k = exps[[idx]], dk = toI[dRs[[idx]]]},
      Dt -= dk * wB^k;
      If[k == 1, Dpt -= dk, Dpt -= dk * k * wB^(k - 1)];
      If[k == 2, Dppt -= dk * 2, If[k > 2, Dppt -= dk * k * (k - 1) * wB^(k - 2)]];
    ],
    {idx, 1, Length[exps]}
  ];
  Pt = Dt - wB * Dpt;
  Qt = -wB * Dppt * Dt - 2 * Dpt * Pt;
  A2t = Dt * Pt - (Dt - wB) * Qt;
  A0t = -2 * Dt^2 * Dpt - 3 * Dt * Pt + 2 * (Dt - wB) * Qt;
  Am2t = -(Dt - wB) * Qt;
  xt2 = toI[xtR]^2; xt4 = xt2^2;
  tVal = A2t * xt4 + A0t * xt2 + Am2t;
  tSlope = 2 * A2t * xt2 + A0t;
  If[!(Min[xt2] >= 3 && posI[Dt] && posI[Pt] && Min[Qt] >= 0 && posI[(xt2 - 1)*Pt - 2*Dt] && posI[A2t] && posI[tSlope] && posI[tVal]),
    Throw["Analytic tail failed"]];
  If[!quiet, Print["  [PASS] Wolfram analytic tail [", xtR, ", +inf): tail_val_lb=", N[Min[tVal], 10]]];

  (* 5. Outward root inversion helpers *)
  invPhi[targetR_] := Module[{lo = x0R, hi = 10, mid, pm, tI = toI[targetR]},
    If[!(Min[evalParts[toI[lo]]["phi"]] > Max[tI] && Max[evalParts[toI[hi]]["phi"]] < Min[tI]), Throw["Bracket fail"]];
    Do[
      mid = (lo + hi)/2;
      pm = evalParts[toI[mid]]["phi"];
      If[Min[pm] > Max[tI], lo = mid, If[Max[pm] < Min[tI], hi = mid, Break[]]],
      {70}
    ];
    iBox[lo, hi]
  ];
  invRho[remR_, afs_] := Module[{lo = 0, hi = 1, mid, evalR},
    evalR[u_] := Sum[afs[[m]] * (1 - u^(2 m)), {m, 1, Length[afs]}];
    Do[mid = (lo + hi)/2; If[evalR[mid] > remR, lo = mid, hi = mid], {70}];
    iBox[lo, hi]
  ];

  (* 6. All-n & asymptotic envelopes *)
  uAll = toI[parseRat[cSpec["target_all_n"]]];
  cAsy = toI[parseRat[cSpec["target_asym_coeff"]]];
  addAsy = toI[parseRat[cSpec["target_asym_add"]]];
  If[!(Max[Sqrt[toI[8]]] < Min[uAll]), Throw["n<=8 failed"]];

  nSplit = cSpec["barriers"]["rho_all"]["n_split"];
  xdA = invPhi[bAll["delta"]];
  marA = Sqrt[toI[bAll["delta"] / bAll["gamma"]]] * xdA;
  sA = 1 + bAll["delta"]; kA = Floor[sA / bAll["rho0"]]; remA = sA - kA * bAll["rho0"];
  usA = If[remA > 0, invRho[remA, bAll["afs"]], Interval[{1, 1}]];
  BA = toI[kA] + (1 - usA);
  netA = BA - marA;
  If[!posI[netA], Throw["Expected netA > 0"]];

  peakUb = 0; peakN = 0;
  Do[
    tN = bAll["rho0"] - 1/n;
    If[n * bAll["rho0"] <= 1 + bAll["delta"], Throw["n*rho0 <= 1+delta"]];
    xN = invPhi[tN / 2];
    dN = Sqrt[toI[tN / bAll["gamma"]]] * xN + netA / Sqrt[toI[n]];
    If[!(Max[dN] < Min[uAll]), Throw["Finite-n bound failed at n=" <> ToString[n]]];
    If[Max[dN] > peakUb, peakUb = Max[dN]; peakN = n],
    {n, 9, nSplit}
  ];
  xInfA = invPhi[bAll["rho0"] / 2];
  tail300 = Sqrt[toI[bAll["rho0"] / bAll["gamma"]]] * xInfA + netA / Sqrt[toI[nSplit]];
  If[!(Max[tail300] < Min[uAll]), Throw["Large-n tail failed"]];

  (* Asymptotic barrier *)
  xdS = invPhi[bAsy["delta"]];
  marS = Sqrt[toI[bAsy["delta"] / bAsy["gamma"]]] * xdS;
  sS = 1 + bAsy["delta"]; kS = Floor[sS / bAsy["rho0"]]; remS = sS - kS * bAsy["rho0"];
  usS = If[remS > 0, invRho[remS, bAsy["afs"]], Interval[{1, 1}]];
  BS = toI[kS] + (1 - usS);
  netS = BS - marS;
  xInfS = invPhi[bAsy["rho0"] / 2];
  cAsyV = Sqrt[toI[bAsy["rho0"] / bAsy["gamma"]]] * xInfS;
  If[!(Max[cAsyV] < Min[cAsy] && Max[netS] < Min[addAsy]), Throw["Asymptotic bound failed"]];

  If[!quiet,
    Print["  [PASS] Wolfram all-n peak = ", N[peakUb, 10], " (@n=", peakN, "), n>=", nSplit, " ub = ", N[Max[tail300], 10], " < ", cSpec["target_all_n"]];
    Print["  [PASS] Wolfram asymptotic = ", N[Max[cAsyV], 10], "*sqrt(n) + ", N[Max[netS], 8], " < ", cSpec["target_asym_coeff"], "*sqrt(n) + ", cSpec["target_asym_add"]];
  ];
  True
];

Print["=== Engine 2 (WolframScript 15.0 Exact Rational + 80-Digit Interval[]) ==="];
res = Catch[verifyAll[cert, False]];
If[res =!= True, Print["FAILED: ", res]; Exit[1]];

(* Negative controls *)
cBad1 = cert;
ppBad = cBad1["phi_plus"];
dcBad = ppBad["d_coeffs"];
dcBad[[1]] = "501/1000";
ppBad["d_coeffs"] = dcBad;
cBad1["phi_plus"] = ppBad;
r1 = Catch[verifyAll[cBad1, True]];
If[r1 === True, Print["FAIL NC1 passed!"]; Exit[1], Print["  [PASS] Wolfram NC1 (d1>1/2 tail) REJECTED: ", r1]];

cBad2 = cert;
bAllBad = cBad2["barriers"]["rho_all"];
bAllBad["gamma"] = "279/1000";
bsBad = cBad2["barriers"];
bsBad["rho_all"] = bAllBad;
cBad2["barriers"] = bsBad;
r2 = Catch[verifyAll[cBad2, True]];
If[r2 === True, Print["FAIL NC2 passed!"]; Exit[1], Print["  [PASS] Wolfram NC2 (inflated gamma Bernstein) REJECTED: ", r2]];

cBad3 = cert;
ppBad3 = cBad3["phi_plus"];
ppBad3["g3_gluing"] = "1/100";
cBad3["phi_plus"] = ppBad3;
r3 = Catch[verifyAll[cBad3, True]];
If[r3 === True, Print["FAIL NC3 passed!"]; Exit[1], Print["  [PASS] Wolfram NC3 (weak g3 gluing) REJECTED: ", r3]];

Print["WOLFRAM_C10C_ENGINE3_CERTIFIED_OK"];
