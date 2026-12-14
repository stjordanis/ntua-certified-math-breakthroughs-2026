(* ::Package:: *)
(* Engine 3 (WolframScript 15.0 symbolic Z[w] exact recurrence + 160-digit Interval[])
   independent verifier for C_55a 50-digit world-record upper bound. *)

tStart = AbsoluteTime[];
baseDir = DirectoryName[$InputFileName];
certPath = FileNameJoin[{ParentDirectory[baseDir], "certificates", "c55a_ub_wr_cert.json"}];
outPath = FileNameJoin[{ParentDirectory[baseDir], "certificates", "c55a_engine3_wolfram_receipt.json"}];

cert = Import[certPath, "RawJSON"];
Nval = cert["N"];
Jval = cert["J"];

toExactRat[pair_] := ToExpression[pair[[1]]] / ToExpression[pair[[2]]];
gammaRat = toExactRat[cert["gamma_rational"]];
cUbRat = toExactRat[cert["c_ub_rational"]];
z0Rat = toExactRat[cert["z0_rational"]];
ARat = toExactRat[cert["A_rational"]];
y0Rat = toExactRat[cert["y0_rational"]];

If[cUbRat =!= 2 + gammaRat, Print["FAIL: c_ub != 2 + gamma"]; Exit[1]];
If[!(cUbRat < 3047766084/10^9), Print["FAIL: does not strictly beat SOTA"]; Exit[1]];

(* Independent exact symbolic Z[w] polynomial recurrence using CoefficientList *)
polyAdd[a_List, b_List] := Module[{la = Length[a], lb = Length[b], m},
  m = Max[la, lb];
  If[m == 0, Return[{}]];
  PadRight[a, m] + PadRight[b, m]
];
polySub[a_List, b_List] := Module[{la = Length[a], lb = Length[b], m},
  m = Max[la, lb];
  If[m == 0, Return[{}]];
  PadRight[a, m] - PadRight[b, m]
];
polyMul[a_List, b_List] := If[a === {} || b === {}, {}, ListConvolve[a, b, {1, -1}, 0]];
polyTrim[a_List] := Module[{k = Length[a]},
  While[k > 0 && a[[k]] === 0, k--];
  Take[a, k]
];
polyScaleVar[a_List, j_Integer, mult_Integer] := Module[{res},
  If[a === {}, Return[{}]];
  res = ConstantArray[0, (Length[a] - 1)*j + 1];
  Do[If[a[[k]] =!= 0, res[[(k - 1)*j + 1]] = mult * a[[k]]], {k, 1, Length[a]}];
  res
];

T = ConstantArray[{}, Nval];
T[[1]] = {1}; (* n=1: 1 * w^0 *)
Ep = ConstantArray[{}, Nval];
Em = ConstantArray[{}, Nval];
ap = ConstantArray[{}, Nval];
am = ConstantArray[{}, Nval];

(* Index helper: Ep0 = {1}, Em0 = {1}; Ep[[n]] stores z^n coeff for n >= 1 *)
addScaled[d_Integer] := Module[{td = T[[d]], m, sgn, sc},
  If[td === {}, Return[]];
  Do[
    m = d * j;
    sgn = If[EvenQ[j], 1, -1];
    sc = polyScaleVar[td, j, d];
    ap[[m]] = polyTrim[polyAdd[ap[[m]], sc]];
    am[[m]] = polyTrim[polyAdd[am[[m]], If[sgn == 1, sc, -sc]]];
    , {j, 1, Quotient[Nval, d]}
  ];
];

addScaled[1];

Do[
  sp = {}; sm = {};
  Do[
    epPrev = If[m == n, {1}, Ep[[n - m]]];
    emPrev = If[m == n, {1}, Em[[n - m]]];
    If[ap[[m]] =!= {} && epPrev =!= {}, sp = polyAdd[sp, polyMul[ap[[m]], epPrev]]];
    If[am[[m]] =!= {} && emPrev =!= {}, sm = polyAdd[sm, polyMul[am[[m]], emPrev]]];
    , {m, 1, n}
  ];
  If[!AllTrue[sp, Divisible[#, n] &], Print["FAIL Ep div at ", n]; Exit[1]];
  If[!AllTrue[sm, Divisible[#, n] &], Print["FAIL Em div at ", n]; Exit[1]];
  Ep[[n]] = polyTrim[sp / n];
  Em[[n]] = polyTrim[sm / n];

  sq = {};
  Do[
    If[T[[a]] =!= {} && T[[n - a]] =!= {}, sq = polyAdd[sq, polyMul[T[[a]], T[[n - a]]]]];
    , {a, 1, n - 1}
  ];
  If[EvenQ[n] && T[[n/2]] =!= {},
    sq = polyAdd[sq, polyScaleVar[T[[n/2]], 2, 1]];
  ];
  comb = polySub[polyAdd[Ep[[n]], Em[[n]]], sq];
  If[!AllTrue[comb, EvenQ], Print["FAIL odd Psi at ", n]; Exit[1]];
  psi = polyTrim[comb / 2];
  If[!AllTrue[psi, # >= 0 &], Print["FAIL neg tree at ", n + 1]; Exit[1]];
  T[[n + 1]] = If[psi === {}, {}, Prepend[psi, 0]];
  addScaled[n + 1];
  , {n, 1, Nval - 1}
];

(* Independent small-n combinatorial checks *)
If[T[[1]] =!= {1} || T[[2]] =!= {} || T[[5]] =!= {0, 1} || T[[7]] =!= {0, 1} || T[[9]] =!= {0, 1, 1},
  Print["FAIL small-n sanity"]; Exit[1];
];

(* Compute canonical SHA-256 of t(n, i) matching Python engines *)
digestLines = Reap[
  Do[
    p = T[[n]];
    Do[
      If[p[[k]] =!= 0, Sow[ToString[n] <> "," <> ToString[k - 1] <> ":" <> ToString[p[[k]]] <> "\n"]];
      , {k, 1, Length[p]}
    ];
    , {n, 1, Nval}
  ];
][[2, 1]];
tDigest = Hash[StringJoin[digestLines], "SHA256", "HexString"];

prec = 160;
toIv[q_?NumericQ] := Interval[N[q, prec]];
strictPos[iv_] := Min[iv] > 0;

verifyLemmaC[gR_, z0R_, AR_, y0R_] := Module[
  {g, z0, A, y0, q, a, r, dz, dA, dr, X, zj, Aj, maxI, AjPows, s, zPow, p, inner,
   spFin, smFin, rPow, scale, tailP, tailM, Sp, Sm, Psi, rhs, margin},
  g = toIv[gR];
  z0 = toIv[z0R];
  A = toIv[AR];
  y0 = toIv[y0R];
  If[!(strictPos[g] && strictPos[y0] && strictPos[A - 1] && strictPos[z0]),
    Return[<|"ok" -> False, "reason" -> "positivity"|>]
  ];
  q = 1 - Exp[-1 / g];
  a = 1 / (g * q);
  r = Sqrt[Sqrt[A]] * z0;
  dz = z0 - q;
  dA = A - a;
  dr = 1 - r;
  If[!(strictPos[dz] && strictPos[dA] && strictPos[dr]),
    Return[<|"ok" -> False, "reason" -> "domain",
      "dz_lo" -> ToString[CForm[N[Min[dz], 15]]],
      "dA_lo" -> ToString[CForm[N[Min[dA], 15]]],
      "r_hi" -> ToString[CForm[N[Max[r], 15]]]|>]
  ];

  maxI = Quotient[Nval, 4] + 2;
  X = ConstantArray[toIv[0], Jval];
  Do[
    zj = z0^j;
    Aj = A^j;
    AjPows = NestList[# * Aj &, toIv[1], maxI];
    s = toIv[0];
    zPow = zj;
    Do[
      p = T[[n]];
      If[p =!= {},
        inner = toIv[0];
        Do[
          If[p[[k]] =!= 0, inner = inner + p[[k]] * AjPows[[k]]];
          , {k, 1, Length[p]}
        ];
        s = s + inner * zPow;
      ];
      zPow = zPow * zj;
      , {n, 1, Nval}
    ];
    X[[j]] = s + (r^((j - 1) * (Nval + 1))) * y0;
    , {j, 2, Jval}
  ];

  spFin = toIv[0];
  smFin = toIv[0];
  rPow = r;
  Do[
    spFin = spFin + rPow / j;
    smFin = smFin + If[EvenQ[j], rPow / j, -rPow / j];
    rPow = rPow * r;
    , {j, 1, Jval}
  ];

  scale = X[[2]] / (r * r);
  tailP = scale * (-Log[1 - r] - spFin);
  tailM = scale * (-Log[1 + r] - smFin);

  Sp = y0 + tailP + Sum[X[[j]] / j, {j, 2, Jval}];
  Sm = -y0 + tailM + Sum[If[EvenQ[j], X[[j]] / j, -X[[j]] / j], {j, 2, Jval}];

  Psi = (Exp[Sp] + Exp[Sm]) / 2 - 1 - (y0 * y0 + X[[2]]) / 2;
  rhs = z0 * (1 + A * Psi);
  margin = y0 - rhs;

  <|
    "ok" -> strictPos[margin],
    "dz_lower" -> ToString[CForm[N[Min[dz], 15]]],
    "dA_lower" -> ToString[CForm[N[Min[dA], 15]]],
    "r_upper" -> ToString[CForm[N[Max[r], 20]]],
    "margin_lower" -> ToString[CForm[N[Min[margin], 20]]],
    "margin_upper" -> ToString[CForm[N[Max[margin], 20]]]
  |>
];

pos = verifyLemmaC[gammaRat, z0Rat, ARat, y0Rat];
If[!pos["ok"], Print["FAIL positive check: ", pos]; Exit[1]];

(* 4 Adversarial Negative Controls *)
gammaNC1 = gammaRat - 2 / 10^49;
g1Iv = toIv[gammaNC1];
q1Iv = 1 - Exp[-1 / g1Iv];
a1Iv = 1 / (g1Iv * q1Iv);
z0NC1 = (Ceiling[Max[q1Iv] * 10^54] + 2) / 10^54;
ANC1 = (Ceiling[Max[a1Iv] * 10^54] + 2) / 10^54;
nc1 = verifyLemmaC[gammaNC1, z0NC1, ANC1, y0Rat];
nc2 = verifyLemmaC[gammaRat, z0Rat - 1 / 10^45, ARat, y0Rat];
nc3 = verifyLemmaC[gammaRat, z0Rat, ARat - 1 / 10^45, y0Rat];
nc4 = verifyLemmaC[gammaRat, z0Rat, ARat, y0Rat + 1 / 10^20];

ncs = <|
  "NC1_supercritical_gamma_below_threshold" -> <|"rejected" -> !nc1["ok"], "detail" -> nc1|>,
  "NC2_z0_below_q" -> <|"rejected" -> !nc2["ok"], "detail" -> nc2|>,
  "NC3_A_below_a" -> <|"rejected" -> !nc3["ok"], "detail" -> nc3|>,
  "NC4_corrupted_y0" -> <|"rejected" -> !nc4["ok"], "detail" -> nc4|>
|>;
ncRej = Count[Values[ncs], _?(#["rejected"] &)];
If[ncRej =!= 4, Print["FAIL NCs rejected: ", ncRej]; Exit[1]];

elapsed = N[Round[AbsoluteTime[] - tStart, 0.001], 6];
certSha = FileHash[certPath, "SHA256", "HexString"];
receipt = <|
  "constant" -> "C_55a",
  "engine" -> "Engine 3: WolframScript 15.0 Exact Symbolic Z[w] Recurrence + 160-digit Interval[]",
  "status" -> "CERTIFIED_OK",
  "c_ub_decimal" -> cert["c_ub_decimal"],
  "sota_ub" -> cert["sota_ub"],
  "strict_beat_verified" -> True,
  "N" -> Nval,
  "J" -> Jval,
  "t_ni_sha256" -> tDigest,
  "positive_check" -> pos,
  "negative_controls" -> ncs,
  "negative_controls_rejected" -> ToString[ncRej] <> "/4",
  "elapsed_seconds" -> elapsed,
  "cert_sha256" -> certSha
|>;
Export[outPath, receipt, "RawJSON"];
Print["[Engine 3 Wolfram] C_55a CERTIFIED_OK in ", ToString[elapsed], "s | margin_lo=", pos["margin_lower"], " | NCs=", ToString[ncRej], "/4 | t_ni_sha256=", StringTake[tDigest, 16]];
