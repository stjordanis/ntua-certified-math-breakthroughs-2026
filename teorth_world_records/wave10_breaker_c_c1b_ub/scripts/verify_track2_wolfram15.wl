(* Independent WolframScript 15.0 60-Digit Verifier for Tammes S^2 and Smale 7th Logarithmic Energy *)
args = Rest[$ScriptCommandLine];
mode = args[[1]];
inPath = args[[2]];
outPath = args[[3]];
d = Import[inPath, "RawJSON"];

If[mode == "tammes",
  raw = d["X_str_55dps"];
  parseHP[s_] := ToExpression[StringReplace[s, {"e" -> "*^", "E" -> "*^"}] <> "`70"];
  pts = Map[Function[row, Map[parseHP, row]], raw];
  u = Map[Function[v, v / Sqrt[Total[v^2]]], pts];
  n = Length[u];
  G = u . Transpose[u];
  mx = Max[Flatten[Table[G[[i, j]], {i, 1, n}, {j, i + 1, n}]]];
  thDeg = ArcCos[mx] * 180 / Pi;
  dmin = Sqrt[2 - 2*mx];
  maxNormErr = Max[Abs[Map[Total[#^2] &, u] - 1]];
  Export[outPath, <|
    "verifier" -> "WolframScript 15.0 70-digit Arbitrary Precision",
    "mode" -> "tammes", "n" -> n,
    "max_dot_60dps" -> ToString[NumberForm[N[mx, 60], {60, 58}, ExponentFunction -> (Null &)]],
    "theta_min_deg_60dps" -> ToString[NumberForm[N[thDeg, 55], {55, 50}, ExponentFunction -> (Null &)]],
    "d_min_60dps" -> ToString[NumberForm[N[dmin, 55], {55, 50}, ExponentFunction -> (Null &)]],
    "max_norm_err" -> ToString[ScientificForm[N[maxNormErr, 6]]]
  |>, "JSON"];
  Print["WOLFRAM15_TAMMES n=", n, " max_dot=", N[mx, 22]];
];

If[mode == "smale7",
  raw = d["X_str_exact"];
  parseHP[s_] := ToExpression[StringReplace[s, {"e" -> "*^", "E" -> "*^"}] <> "`70"];
  pts = Map[Function[row, Map[parseHP, row]], raw];
  u = Map[Function[v, v / Sqrt[Total[v^2]]], pts];
  n = Length[u];
  eHalf = Sum[-Log[Sqrt[Total[(u[[i]] - u[[j]])^2]]], {i, 1, n}, {j, i + 1, n}];
  Export[outPath, <|
    "verifier" -> "WolframScript 15.0 70-digit Arbitrary Precision",
    "mode" -> "smale7", "N" -> n,
    "E_log_half_sum_60dps" -> ToString[NumberForm[N[eHalf, 60], {60, 52}, ExponentFunction -> (Null &)]],
    "V_log_double_sum_60dps" -> ToString[NumberForm[N[2*eHalf, 60], {60, 52}, ExponentFunction -> (Null &)]]
  |>, "JSON"];
  Print["WOLFRAM15_SMALE7 N=", n, " E_log=", N[eHalf, 22]];
];
