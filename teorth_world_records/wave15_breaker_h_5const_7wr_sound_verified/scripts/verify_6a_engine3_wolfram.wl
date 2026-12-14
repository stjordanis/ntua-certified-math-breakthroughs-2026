(* ::Package:: *)
(* Engine 3 (WolframScript 15.0 Symbolic Lemma Proofs + 140-digit / 40-digit Interval[])
   independent verifier for C_6a >= 0.38288525996679779655820455520290980187032023097207. *)

tStart = AbsoluteTime[];
baseDir = DirectoryName[$InputFileName];
certPath = FileNameJoin[{ParentDirectory[baseDir], "certificates", "c6a_lb_wr_cert.json"}];
outPath = FileNameJoin[{ParentDirectory[baseDir], "certificates", "c6a_engine3_wolfram_receipt.json"}];

cert = Import[certPath, "RawJSON"];
toExactRat[pair_] := ToExpression[pair[[1]]] / ToExpression[pair[[2]]];
cLbRat = toExactRat[cert["c_lb_rational"]];
sotaRat = toExactRat[cert["sota_lb_rational"]];
ell0Rat = toExactRat[cert["ell0_rational"]];
alpha0Rat = toExactRat[cert["alpha0_rational"]];
beta0Rat = toExactRat[cert["beta0_rational"]];
tcRat = toExactRat[cert["tc_rational"]];
hRat = toExactRat[cert["convexity_box_halfwidth_rational"]];

If[!(cLbRat > sotaRat), Print["FAIL: c_lb does not strictly beat SOTA"]; Exit[1]];

(* ========================================================================
   PART 1: EXACT SYMBOLIC PROOFS OF LEMMA 6.1, LEMMA 6.2 & PROP A.5 TAILS
   ======================================================================== *)
(* 1. Lemma 6.1 algebraic identity: W * r_xy - r_x*r_y/(x*y) == tau*x*y *)
Wsym = 1 + tau (1 - x) (1 - y);
rsym = x y Wsym;
lem61Id = FullSimplify[Wsym * D[rsym, x, y] - D[rsym, x] D[rsym, y] / (x y) - tau x y];
If[lem61Id =!= 0, Print["FAIL Lemma 6.1 identity"]; Exit[1]];

(* 2. Exact G(u) = e^u H(e^-u) derivative identities *)
Gsym[u_] := u - (Exp[u] - 1) Log[1 - Exp[-u]];
g1Check = FullSimplify[D[Gsym[u], u] + Exp[u] Log[1 - Exp[-u]], Assumptions -> u > 0];
g2Check = FullSimplify[D[Gsym[u], {u, 2}] + Exp[u] Log[1 - Exp[-u]] + 1 / (1 - Exp[-u]), Assumptions -> u > 0];
If[g1Check =!= 0 || g2Check =!= 0, Print["FAIL G', G'' symbolic identities"]; Exit[1]];

(* 3. Prop A.5 small-v elementary inequalities:
      For 0 < v <= 1/1000, 0 < tau < 1:
      e^(2v) r_v = e^(2v) - 1 - tau(1 - e^-v)^2 >= 2v
      and H(r) >= r (Log[1/r] + 1 - r) (follows from -Log[1-r] >= r on (0,1)). *)
logIneq = Reduce[ForAll[r, 0 < r < 1, -Log[1 - r] >= r], Reals];
If[logIneq =!= True, Print["FAIL -Log[1-r] >= r"]; Exit[1]];
evIneq = Reduce[ForAll[v, v > 0, Exp[2 v] - 1 - (1 - Exp[-v])^2 >= 2 v], Reals];
If[evIneq =!= True, Print["FAIL e^(2v) r_v >= 2v"]; Exit[1]];
(* Verify G(v) <= v + v(1+v)Log[1/(v(1-v/2))] via e^v - 1 <= v(1+v) and 1 - e^-v >= v(1-v/2) on (0, 1/1000] *)
smallGIneq = Reduce[ForAll[v, 0 < v <= 1/1000, Exp[v] - 1 <= v (1 + v) && 1 - Exp[-v] >= v (1 - v/2)], Reals];
If[smallGIneq =!= True, Print["FAIL small-v G(v) envelope"]; Exit[1]];
(* Verify monotonicity of fractional-linear lower bounds in L = Log[1/v] >= Log[1000] *)
monW = Reduce[ForAll[L, L >= Log[1000], 2 (L - Log[2] + 998/1000) / (1 + (1001/1000) (L + 1/1000)) > 8/5], Reals];
monG16 = Reduce[ForAll[L, L >= Log[1000], 16 (1 - Log[16] + L) / (1 + (1001/1000) (L + 1/1000)) > 178/25], Reals];
If[monW =!= True || monG16 =!= True, Print["FAIL small-v tail ratios"]; Exit[1]];

(* 4. Prop A.5 large-v (v >= 8) elementary inequalities: G(16v)/G(v) >= 16/(9/8) = 128/9 > 178/25 *)
If[!(128/9 > 178/25), Print["FAIL large-v G16 ratio"]; Exit[1]];

(* ========================================================================
   PART 2: INTERVAL ARITHMETIC VERIFICATION (140-DIGIT POINT + 40-DIGIT COVERS)
   ======================================================================== *)
G0[u_] := Module[{e = Exp[-u]}, u - (Exp[u] - 1) Log[1 - e]];
G1[u_] := -Exp[u] Log[1 - Exp[-u]];
G2[u_] := Module[{e = Exp[-u]}, -Exp[u] Log[1 - e] - 1 / (1 - e)];

W0Val[u_, tau_] := Module[{z = Exp[-u], g},
  g = z^2 (1 + tau (1 - z)^2);
  Exp[2 u] (-g Log[g] - (1 - g) Log[1 - g])
];

W0Jet1[u_, tau_] := Module[{z = Exp[-u], z1, omz, omz1, fac, fac1, z2, z21, g, g1, hg, hg1, e2u},
  z1 = -z; omz = 1 - z; omz1 = -z1;
  fac = 1 + tau omz^2; fac1 = 2 tau omz omz1;
  z2 = z^2; z21 = 2 z z1;
  g = z2 fac; g1 = z21 fac + z2 fac1;
  hg = -g Log[g] - (1 - g) Log[1 - g];
  hg1 = g1 Log[(1 - g) / g];
  e2u = Exp[2 u];
  {e2u hg, e2u (2 hg + hg1)}
];

jMul[a_, b_] := {a[[1]] b[[1]], a[[2]] b[[1]] + a[[1]] b[[2]], a[[3]] b[[1]] + 2 a[[2]] b[[2]] + a[[1]] b[[3]]};
jLog[a_] := {Log[a[[1]]], a[[2]] / a[[1]], (a[[3]] a[[1]] - a[[2]]^2) / a[[1]]^2};
jSqrt[a_] := Module[{r0 = Sqrt[a[[1]]], r1, r2},
  r1 = a[[2]] / (2 r0);
  r2 = (a[[3]] - 2 r1^2) / (2 r0);
  {r0, r1, r2}
];

W0Jet2[u_, tau_] := Module[{z0 = Exp[-u], z, omz, g, omg, hg, e2u0},
  z = {z0, -z0, z0};
  omz = {1 - z0, z0, -z0};
  g = jMul[jMul[z, z], {1, 0, 0} + tau * jMul[omz, omz]];
  omg = {1, 0, 0} - g;
  hg = -jMul[g, jLog[g]] - jMul[omg, jLog[omg]];
  e2u0 = Exp[2 u];
  jMul[{e2u0, 2 e2u0, 4 e2u0}, hg]
];

F0HessTD[t_, d_, m0_, a0_, b0_, tau0_] := Module[{s = t - d, sg = t + d, g2t, gs, gsg, Rs, Rsg, val, ft, ftt, ftd, fdd},
  g2t = {G0[2 t], 2 G1[2 t], 4 G2[2 t]};
  gs = {G0[s], G1[s], G2[s]};
  gsg = {G0[sg], G1[sg], G2[sg]};
  Rs = jSqrt[W0Jet2[s, tau0]];
  Rsg = jSqrt[W0Jet2[sg, tau0]];
  val = a0 g2t[[1]] - (gs[[1]] + gsg[[1]]) / (2 m0) + b0 Rs[[1]] Rsg[[1]];
  ft = a0 g2t[[2]] - (gs[[2]] + gsg[[2]]) / (2 m0) + b0 (Rs[[2]] Rsg[[1]] + Rs[[1]] Rsg[[2]]);
  ftt = a0 g2t[[3]] - (gs[[3]] + gsg[[3]]) / (2 m0) + b0 (Rs[[3]] Rsg[[1]] + 2 Rs[[2]] Rsg[[2]] + Rs[[1]] Rsg[[3]]);
  fdd = -(gs[[3]] + gsg[[3]]) / (2 m0) + b0 (Rs[[3]] Rsg[[1]] - 2 Rs[[2]] Rsg[[2]] + Rs[[1]] Rsg[[3]]);
  ftd = -(-gs[[3]] + gsg[[3]]) / (2 m0) + b0 (-Rs[[3]] Rsg[[1]] + Rs[[1]] Rsg[[3]]);
  {val, ft, ftt, ftd, fdd}
];

verifyCase[cR_, ellR_, aR_, bR_, tcR_, hR_, fullComp_] := Module[
  {mR = 1 - cR, tauR = ellR^2, m140, a140, b140, tau140, tc140, g45, c1m, c2m, c3m,
   valTc, ftTc, fttTc, m40, a40, b40, tau40, tc40, h40,
   pStack, pCells = 0, pMin = 10^9, box, xb, yb, Wv, Pv, xm, ym,
   cover1D, wRes, g16Res, cTail, largeSlope, largeAt8,
   bStack, bCells = 0, minFtt = 10^9, minDet = 10^9, minLmin = 10^9,
   tb, db, Htt, Htd, Hdd, det, lmin, tm, dm, bGlobalLb,
   edges, xiMax, cStack, cCells = 0, cPruned = 0, cMin = 10^9,
   tL, tR, xL, xR, dt, dx, sm, sgm, vm, sb, sgb, Ws1, Wsg1, Rs0, Rsg0, Rs1, Rsg1,
   dFds, dFdsg, dFdt, dFdx, lb},
  If[!(0 < tauR < 1 && 0 < aR < 1 && 0 < bR < 1 && aR + bR == 1 && aR >= 1/(2 mR)),
    Return[<|"ok" -> False, "reason" -> "Parameter domain failed"|>]
  ];

  (* 140-digit point & scalar checks *)
  m140 = Interval[N[mR, 140]]; a140 = Interval[N[aR, 140]]; b140 = Interval[N[bR, 140]];
  tau140 = Interval[N[tauR, 140]]; tc140 = Interval[N[tcR, 140]];
  g45 = (45/64)^2 (1 + tau140 (19/64)^2);
  c1m = (8 b140 / 5) Sqrt[Interval[N[178/25, 140]]] - 1/(2 m140);
  c2m = b140 W0Val[Interval[N[2, 140]], tau140] - 1/(2 m140);
  c3m = 8 b140 Log[Interval[N[2, 140]]] - 1/(2 m140);
  {valTc, ftTc, fttTc} = F0HessTD[tc140, Interval[N[0, 140]], m140, a140, b140, tau140][[1 ;; 3]];
  If[!(Min[g45 - 1/2] > 0 && Min[c1m] > 0 && Min[c2m] > 0 && Min[c3m] > 0 && Min[valTc] > 0),
    Return[<|"ok" -> False, "reason" -> "Point or scalar check failed",
      "F0_tc_tc_lo" -> ToString[CForm[N[Min[valTc], 18]]]|>]
  ];

  (* 40-digit interval covers *)
  m40 = Interval[N[mR, 40]]; a40 = Interval[N[aR, 40]]; b40 = Interval[N[bR, 40]];
  tau40 = Interval[N[tauR, 40]]; tc40 = Interval[N[tcR, 40]]; h40 = Interval[N[hR, 40]];

  (* Prop A.4 on [0, 45/64]^2 *)
  pStack = {{0, 45/64, 0, 45/64}};
  While[Length[pStack] > 0,
    box = Last[pStack]; pStack = Most[pStack];
    xb = Interval[{N[box[[1]], 40], N[box[[2]], 40]}];
    yb = Interval[{N[box[[3]], 40], N[box[[4]], 40]}];
    Wv = 1 + tau40 (1 - xb) (1 - yb);
    Pv = Wv (1 + tau40 (1 - 2 xb) (1 - yb)) (1 + tau40 (1 - xb) (1 - 2 yb)) - tau40 (1 - xb yb Wv);
    If[Min[Pv] > 0,
      pCells++; pMin = Min[pMin, Min[Pv]];
      ,
      If[box[[2]] - box[[1]] >= box[[4]] - box[[3]],
        xm = (box[[1]] + box[[2]])/2;
        AppendTo[pStack, {box[[1]], xm, box[[3]], box[[4]]}];
        AppendTo[pStack, {xm, box[[2]], box[[3]], box[[4]]}];
        ,
        ym = (box[[3]] + box[[4]])/2;
        AppendTo[pStack, {box[[1]], box[[2]], box[[3]], ym}];
        AppendTo[pStack, {box[[1]], box[[2]], ym, box[[4]]}];
      ];
    ];
  ];

  (* Prop A.5 1D monotone covers on [1/1000, 8] *)
  cover1D[fn_] := Module[{st = {{1/1000, 8}}, cnt = 0, mn = 10^9, seg, v, mid},
    While[Length[st] > 0,
      seg = Last[st]; st = Most[st];
      v = fn[Interval[N[seg[[1]], 40]], Interval[N[seg[[2]], 40]]];
      If[Min[v] > 0,
        cnt++; mn = Min[mn, Min[v]];
        ,
        mid = (seg[[1]] + seg[[2]])/2;
        AppendTo[st, {seg[[1]], mid}]; AppendTo[st, {mid, seg[[2]]}];
      ];
    ];
    {cnt, mn}
  ];
  wRes = cover1D[W0Val[#1, tau40] - (8/5) G0[#2] &];
  g16Res = cover1D[G0[16 #1] - (178/25) G0[#2] &];
  cTail = 1 + tau40 (1 - Exp[Interval[N[-8, 40]]])^2;
  largeSlope = 2 cTail - 8/5;
  largeAt8 = cTail (16 - Log[1 + tau40] + 1 - 2 Exp[Interval[N[-16, 40]]]) - (8/5) 9;
  If[!(Min[largeSlope] > 0 && Min[largeAt8] > 0),
    Return[<|"ok" -> False, "reason" -> "Prop A.5 large-v tail failed"|>]
  ];

  (* Prop A.6: Strict convexity on B = [tc - h, tc + h] x [0, h] *)
  bStack = {{tcR - hR, tcR + hR, 0, hR}};
  While[Length[bStack] > 0,
    box = Last[bStack]; bStack = Most[bStack];
    tb = Interval[{N[box[[1]], 40], N[box[[2]], 40]}];
    db = Interval[{N[box[[3]], 40], N[box[[4]], 40]}];
    {Htt, Htd, Hdd} = F0HessTD[tb, db, m40, a40, b40, tau40][[3 ;; 5]];
    det = Htt Hdd - Htd^2;
    If[Min[Htt] > 0 && Min[det] > 0,
      bCells++;
      lmin = det / (Htt + Hdd);
      minFtt = Min[minFtt, Min[Htt]];
      minDet = Min[minDet, Min[det]];
      minLmin = Min[minLmin, Min[lmin]];
      ,
      If[box[[2]] - box[[1]] >= box[[4]] - box[[3]],
        tm = (box[[1]] + box[[2]])/2;
        AppendTo[bStack, {box[[1]], tm, box[[3]], box[[4]]}];
        AppendTo[bStack, {tm, box[[2]], box[[3]], box[[4]]}];
        ,
        dm = (box[[3]] + box[[4]])/2;
        AppendTo[bStack, {box[[1]], box[[2]], box[[3]], dm}];
        AppendTo[bStack, {box[[1]], box[[2]], dm, box[[4]]}];
      ];
    ];
  ];

  bGlobalLb = valTc - ftTc^2 / (2 Interval[SetPrecision[minLmin, 140]]);
  If[!(Min[bGlobalLb] > 0),
    Return[<|"ok" -> False, "reason" -> "B strong-convexity global LB <= 0"|>]
  ];

  (* Compact complement in (t, xi) centered form *)
  If[fullComp,
    edges = {1/2048, 1/1024, 1/512, 1/256, 1/128, 1/64, 1/32, 1/16, 1/8, 1/4, tcR - hR, tcR + hR, 1, 2, 4, 8, 17};
    xiMax = 15/17;
    cStack = Table[{edges[[i]], edges[[i + 1]], 0, xiMax}, {i, 1, Length[edges] - 1}];
    While[Length[cStack] > 0,
      box = Last[cStack]; cStack = Most[cStack];
      {tL, tR, xL, xR} = box;
      If[tL (1 - xR) > 2 || tR (1 + xR) < 1/1024 || (tL >= tcR - hR && tR <= tcR + hR && tR xR <= hR),
        cPruned++; Continue[];
      ];
      tm = Interval[N[(tL + tR)/2, 40]]; xm = Interval[N[(xL + xR)/2, 40]];
      dt = Interval[N[(tR - tL)/2, 40]]; dx = Interval[N[(xR - xL)/2, 40]];
      sm = tm (1 - xm); sgm = tm (1 + xm);
      vm = a40 G0[2 tm] - (G0[sm] + G0[sgm]) / (2 m40) + b40 Sqrt[W0Val[sm, tau40] W0Val[sgm, tau40]];
      If[Min[vm] > 0,
        tb = Interval[{N[tL, 40], N[tR, 40]}];
        xb = Interval[{N[xL, 40], N[xR, 40]}];
        sb = tb (1 - xb); sgb = tb (1 + xb);
        If[Min[sb] > 0,
          Ws1 = W0Jet1[sb, tau40]; Wsg1 = W0Jet1[sgb, tau40];
          Rs0 = Sqrt[Ws1[[1]]]; Rsg0 = Sqrt[Wsg1[[1]]];
          Rs1 = Ws1[[2]] / (2 Rs0); Rsg1 = Wsg1[[2]] / (2 Rsg0);
          dFds = -G1[sb] / (2 m40) + b40 Rs1 Rsg0;
          dFdsg = -G1[sgb] / (2 m40) + b40 Rs0 Rsg1;
          dFdt = 2 a40 G1[2 tb] + (1 - xb) dFds + (1 + xb) dFdsg;
          dFdx = tb (-dFds + dFdsg);
          lb = vm - Max[Abs[Min[dFdt]], Abs[Max[dFdt]]] dt - Max[Abs[Min[dFdx]], Abs[Max[dFdx]]] dx;
          If[Min[lb] > 0,
            cCells++; cMin = Min[cMin, Min[lb]]; Continue[];
          ];
        ];
      ];
      If[(tR - tL)/tL >= (xR - xL),
        AppendTo[cStack, {tL, (tL + tR)/2, xL, xR}];
        AppendTo[cStack, {(tL + tR)/2, tR, xL, xR}];
        ,
        AppendTo[cStack, {tL, tR, xL, (xL + xR)/2}];
        AppendTo[cStack, {tL, tR, (xL + xR)/2, xR}];
      ];
    ];
  ];

  <|
    "ok" -> True,
    "F0_tc_tc_lower" -> ToString[CForm[N[Min[valTc], 20]]],
    "B_global_lb_lower" -> ToString[CForm[N[Min[bGlobalLb], 20]]],
    "B_cells" -> bCells,
    "B_min_lmin" -> ToString[CForm[N[minLmin, 10]]],
    "prop_A4_cells" -> pCells,
    "prop_A4_min" -> ToString[CForm[N[pMin, 10]]],
    "prop_A5_W_cells" -> wRes[[1]],
    "prop_A5_G16_cells" -> g16Res[[1]],
    "complement_cells" -> cCells,
    "complement_pruned" -> cPruned,
    "complement_min" -> ToString[CForm[N[cMin, 10]]]
  |>
];

pos = verifyCase[cLbRat, ell0Rat, alpha0Rat, beta0Rat, tcRat, hRat, True];
If[!pos["ok"], Print["FAIL positive check: ", pos]; Exit[1]];

(* 4 Adversarial Negative Controls *)
cNC1 = cLbRat + 2 / 10^50; mNC1 = 1 - cNC1; aNC1 = 1 / (2 mNC1);
nc1 = verifyCase[cNC1, ell0Rat, aNC1, 1 - aNC1, tcRat, hRat, False];
nc2 = verifyCase[cLbRat, 1409/2000, alpha0Rat, beta0Rat, tcRat, hRat, False];
nc3 = verifyCase[cLbRat, 1, alpha0Rat, beta0Rat, tcRat, hRat, False];
aNC4 = alpha0Rat + 1 / 10^10;
nc4 = verifyCase[cLbRat, ell0Rat, aNC4, 1 - aNC4, tcRat, hRat, False];

ncs = <|
  "NC1_supercritical_c_above_C_star" -> <|"rejected" -> !nc1["ok"], "detail" -> nc1|>,
  "NC2_old_CS2026_ell0_off_peak" -> <|"rejected" -> !nc2["ok"], "detail" -> nc2|>,
  "NC3_invalid_tau_ge_1" -> <|"rejected" -> !nc3["ok"], "detail" -> nc3|>,
  "NC4_corrupted_alpha_perturbation" -> <|"rejected" -> !nc4["ok"], "detail" -> nc4|>
|>;
ncRej = Count[Values[ncs], _?(#["rejected"] &)];
If[ncRej =!= 4, Print["FAIL NCs rejected: ", ncRej]; Exit[1]];

elapsed = N[Round[AbsoluteTime[] - tStart, 0.001], 6];
certSha = FileHash[certPath, "SHA256", "HexString"];
receipt = <|
  "constant" -> "C_6a",
  "engine" -> "Engine 3: WolframScript 15.0 Symbolic Boundary Proofs + 140-digit/40-digit Interval[]",
  "status" -> "CERTIFIED_OK",
  "c_lb_decimal" -> cert["c_lb_decimal"],
  "sota_lb_decimal" -> cert["sota_lb_decimal"],
  "strict_beat_verified" -> True,
  "symbolic_proofs" -> <|
    "lemma_6_1_Wr_xy_identity" -> True,
    "G_prime_and_G_double_prime_identities" -> True,
    "neg_log_1_minus_r_ge_r" -> True,
    "exp_2v_rv_ge_2v" -> True,
    "small_v_G_envelope" -> True,
    "small_v_W0_and_G16_tail_ratios" -> True,
    "large_v_G16_tail_ratio" -> True
  |>,
  "positive_check" -> pos,
  "negative_controls" -> ncs,
  "negative_controls_rejected" -> ToString[ncRej] <> "/4",
  "elapsed_seconds" -> elapsed,
  "cert_sha256" -> certSha
|>;
Export[outPath, receipt, "RawJSON"];
Print["[Engine 3 Wolfram] C_6a CERTIFIED_OK in ", ToString[elapsed], "s | symbolic=7/7 | B_lb=", pos["B_global_lb_lower"], " | cells=B:", ToString[pos["B_cells"]], "+C:", ToString[pos["complement_cells"]], " | NCs=", ToString[ncRej], "/4"];
