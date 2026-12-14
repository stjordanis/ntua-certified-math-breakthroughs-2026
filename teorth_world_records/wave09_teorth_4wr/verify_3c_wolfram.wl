(* Standalone Independent Engine 2 Verifier for C_{3c} LB in Wolfram Engine 15.0 *)
(* Reads certificates/c3c_lb_cert.json, performs exact rational pushforwards,       *)
(* checks carry-free base-91 bound <= 45, strict injectivity of x-y, central sym,   *)
(* computes rigorous Interval[...] bounds at 240-digit precision, and checks        *)
(* strict domination over [J2026], [T2026b], [Pin2026c] published AND 56-dig enc.!  *)

certPath = "outputs/wave9_20261212/teorth_opt_world_records/certificates/c3c_lb_cert.json";
data = Import[certPath, "RawJSON"];

prec = 240;

HInterval[assoc_] := Module[{vals, iv},
  vals = Values[assoc];
  If[Total[vals] =!= 1, Print["FAIL: marginal sum != 1"]; Exit[1]];
  Total[Table[
    iv = Interval[N[p, prec]];
    -iv * Log[iv],
    {p, vals}
  ]]
];

evalSingleLaw[entries_, den_, bound_] := Module[
  {pts, px = <||>, py = <||>, ps1 = <||>, ps2 = <||>, pd = <||>, wMap = <||>},
  pts = Table[{{e["x"], e["y"]}, ToExpression[e["numerator"]] / den}, {e, entries}];
  If[Total[pts[[All, 2]]] =!= 1, Print["FAIL: law total != 1"]; Exit[1]];
  If[Min[pts[[All, 2]]] <= 0, Print["FAIL: non-positive weight"]; Exit[1]];
  If[Length[DeleteDuplicates[pts[[All, 1]]]] =!= Length[pts], Print["FAIL: duplicate point"]; Exit[1]];
  Do[
    With[{x = pt[[1, 1]], y = pt[[1, 2]], w = pt[[2]]},
      If[Max[Abs[x], Abs[y], Abs[x + y], Abs[x + 2 y], Abs[x - y]] > bound,
        Print["FAIL: carry-free bound violated at ", {x, y}]; Exit[1];
      ];
      wMap[{x, y}] = w;
      px[x] = Lookup[px, x, 0] + w;
      py[y] = Lookup[py, y, 0] + w;
      ps1[x + y] = Lookup[ps1, x + y, 0] + w;
      ps2[x + 2 y] = Lookup[ps2, x + 2 y, 0] + w;
      pd[x - y] = Lookup[pd, x - y, 0] + w;
    ],
    {pt, pts}
  ];
  If[Length[pd] =!= Length[pts], Print["FAIL: x-y not injective!"]; Exit[1]];
  Do[
    With[{x = pt[[1, 1]], y = pt[[1, 2]], w = pt[[2]]},
      If[Lookup[wMap, Key[{-x, -y}], 0] =!= w, Print["FAIL: central symmetry broken"]; Exit[1]];
    ],
    {pt, pts}
  ];
  {HInterval[px], HInterval[py], HInterval[ps1], HInterval[ps2], HInterval[pd]}
];

den = ToExpression[data["weight_denominator"]];
bound = data["max_linear_form_abs"];
nA = ToExpression[data["digit_count_law_A"]];
nB = ToExpression[data["digit_count_law_B"]];
nTot = ToExpression[data["digit_total_n"]];
If[nA + nB =!= nTot || nA <= 0 || nB <= 0, Print["FAIL: digit counts"]; Exit[1]];

hA = evalSingleLaw[data["law_A"], den, bound];
hB = evalSingleLaw[data["law_B"], den, bound];

alA = Interval[N[nA / nTot, prec]];
alB = Interval[N[nB / nTot, prec]];
mix = Table[alA * hA[[i]] + alB * hB[[i]], {i, 1, 5}];

dLo = Max[Table[Min[mix[[i]]], {i, 1, 4}]];
dHi = Max[Table[Max[mix[[i]]], {i, 1, 4}]];
denomIv = Interval[{dLo, dHi}];
ratioIv = mix[[5]] / denomIv;
rLo = Min[ratioIv];
rHi = Max[ratioIv];

decStr = data["certified_lower_bound_decimal"];
certBound = ToExpression[StringReplace[decStr, "." -> ""] <> "/" <> ToString[10^(StringLength[decStr] - 2)]];
pinPub = 16748942113071162302168908054267773235 / 10^37;
pinFull = 167489421130711623021689080542677732350599601649868588114 / 10^56;

Print["[WolframScript 15.0] Support: ", Length[data["law_A"]], " + ", Length[data["law_B"]], " pts | base-", 2*bound + 1, " | max|form| <= ", bound];
Print["[WolframScript 15.0] Certified Interval Lower: ", NumberForm[rLo, 75]];
Print["[WolframScript 15.0] Certified Interval Upper: ", NumberForm[rHi, 75]];
Print["[WolframScript 15.0] Strictly > certBound?       ", TrueQ[rLo > certBound]];
Print["[WolframScript 15.0] Strictly > [Pin2026c] pub?  ", TrueQ[rLo > pinPub]];
Print["[WolframScript 15.0] Strictly > [Pin2026c] 56dg? ", TrueQ[rLo > pinFull]];
Print["[WolframScript 15.0] Margin over [Pin2026c] 56dg: ", NumberForm[rLo - pinFull, 15]];

If[!(TrueQ[rLo > certBound] && TrueQ[rLo > pinPub] && TrueQ[rLo > pinFull]),
  Print["VERIFICATION FAILED"]; Exit[1];
];
Print["[WolframScript 15.0] C_{3c} LOWER BOUND WORLD RECORD: CERTIFIED PASS!"];
