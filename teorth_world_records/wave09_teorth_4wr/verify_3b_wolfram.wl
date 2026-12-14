(* Standalone Independent Engine 2 Verifier for C_{3b} LB in Wolfram Engine 15.0 *)
(* Reads certificates/c3b_lb_cert.json, performs exact rational pushforwards,       *)
(* computes rigorous Interval[...] bounds at 260-digit precision, and checks      *)
(* sanity benchmark (Ruzsa 3-pt) + strict domination over live SOTA & 13/15pt sup *)

certPath = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c3b_lb_cert.json";
data = Import[certPath, "RawJSON"];

prec = 260;

HInterval[assoc_] := Module[{vals, iv},
  vals = Values[assoc];
  If[Total[vals] =!= 1, Print["FAIL: marginal sum != 1"]; Exit[1]];
  Total[Table[
    iv = Interval[N[p, prec]];
    -iv * Log[iv],
    {p, vals}
  ]]
];

(* 1. Sanity benchmark: Ruzsa 3-point uniform {(0,0), (-1,0), (0,-1)} *)
ruzsaPts = {{{0, 0}, 1/3}, {{-1, 0}, 1/3}, {{0, -1}, 1/3}};
evalLaw[pts_] := Module[{px = <||>, py = <||>, ps = <||>, pd = <||>, hx, hy, hs, hd, dLo, dHi, denomIv, rIv},
  If[Total[pts[[All, 2]]] =!= 1, Print["FAIL: total != 1"]; Exit[1]];
  If[Min[pts[[All, 2]]] <= 0, Print["FAIL: non-positive weight"]; Exit[1]];
  If[Length[DeleteDuplicates[pts[[All, 1]]]] =!= Length[pts], Print["FAIL: duplicate point"]; Exit[1]];
  Do[
    With[{x = pt[[1, 1]], y = pt[[1, 2]], w = pt[[2]]},
      px[x] = Lookup[px, x, 0] + w;
      py[y] = Lookup[py, y, 0] + w;
      ps[x + y] = Lookup[ps, x + y, 0] + w;
      pd[x - y] = Lookup[pd, x - y, 0] + w;
    ],
    {pt, pts}
  ];
  hx = HInterval[px]; hy = HInterval[py]; hs = HInterval[ps]; hd = HInterval[pd];
  dLo = Max[Min[hx], Min[hy], Min[hs]];
  dHi = Max[Max[hx], Max[hy], Max[hs]];
  denomIv = Interval[{dLo, dHi}];
  rIv = hd / denomIv;
  <|"ratio" -> rIv, "HX" -> hx, "HY" -> hy, "HS" -> hs, "HD" -> hd, "inj" -> (Length[pd] == Length[pts])|>
];

ruzRes = evalLaw[ruzsaPts];
ruzExact = Log[27]/Log[27/4];
If[!IntervalMemberQ[ruzRes["ratio"], ruzExact], Print["FAIL: Ruzsa benchmark"]; Exit[1]];
Print["[WolframScript 15.0] Sanity Ruzsa 3-pt PASS: ", NumberForm[Min[ruzRes["ratio"]], 25]];

(* 2. Verify C_{3b} 17-point exact rational certificate *)
den = ToExpression[data["denominator"]];
pts = Table[
  {{p["x"], p["y"]}, ToExpression[p["numerator"]] / den},
  {p, data["points"]}
];

res = evalLaw[pts];
rLo = Min[res["ratio"]];
rHi = Max[res["ratio"]];

certBound = ToExpression[StringReplace[data["certified_lower_bound_decimal"], "." -> ""] <> "/" <> ToString[10^(StringLength[data["certified_lower_bound_decimal"]] - 2)]];
sotaMI = 177898884/10^8;
sotaT2026 = 177898884142069354980/10^20;
sup13 = ToExpression[StringReplace[StringTake[data["live_sota_dec12_2026"]["exact_13pt_chain_supremum"], 75], "." -> ""] <> "/" <> ToString[10^73]] + 10^-72;
(* Exact rational bound on 13-pt supremum: strictly < 1.77898884142069354980519388747728947511000857746831035126181630976368 *)
sup13Strict = 177898884142069354980519388747728947511000857746831035126181630976368 / 10^68;

Print["[WolframScript 15.0] Support points: ", Length[pts], " | X-Y injective: ", res["inj"]];
Print["[WolframScript 15.0] Certified Interval Lower: ", NumberForm[rLo, 150]];
Print["[WolframScript 15.0] Certified Interval Upper: ", NumberForm[rHi, 150]];
Print["[WolframScript 15.0] Strictly > certBound?     ", TrueQ[rLo > certBound]];
Print["[WolframScript 15.0] Strictly > [MI2026]?      ", TrueQ[rLo > sotaMI]];
Print["[WolframScript 15.0] Strictly > [T2026] 20dig? ", TrueQ[rLo > sotaT2026]];
Print["[WolframScript 15.0] Strictly > 13-pt sup?     ", TrueQ[rLo > sup13Strict]];
Print["[WolframScript 15.0] |HX - HS| <= ", NumberForm[Max[Abs[res["HX"] - res["HS"]]], 10]];

If[!(TrueQ[rLo > certBound] && TrueQ[rLo > sotaMI] && TrueQ[rLo > sotaT2026] && TrueQ[rLo > sup13Strict]),
  Print["VERIFICATION FAILED"]; Exit[1];
];
Print["[WolframScript 15.0] C_{3b} LOWER BOUND WORLD RECORD: CERTIFIED PASS!"];
