(* Independent WolframScript 15.0 Zero-Float Exact Integer Verifier for Erdos #36 (C_1b) *)
args = Rest[$ScriptCommandLine];
inPath = args[[1]];
outPath = args[[2]];
d = Import[inPath, "RawJSON"];
n = d["N"];
den = d["D"];
q = d["q_ints"];
g = den - q;
okLen = (Length[q] == n);
okRange = (Min[q] >= 0 && Max[q] <= den);
okMass = (2*Total[q] == n*den);
corr = ListConvolve[q, Reverse[g], {1, -1}, 0];
mx = Max[corr];
pos = First[FirstPosition[corr, mx]];
lag = n - pos;
ub = 2*mx/(n*den^2);
num = Numerator[ub];
denom = Denominator[ub];
dec = StringTrim[ToString[NumberForm[N[ub, 25], {25, 22}]]];
Print["WOLFRAM15_C1B_EXACT: okLen=", okLen, " okRange=", okRange, " okMass=", okMass, " N=", n, " D=", den, " lag=", lag];
Print["  exact_fraction = ", num, "/", denom];
Export[outPath,
  <|
    "verifier" -> "WolframScript 15.0 Exact Integer ListConvolve[q, Reverse[D - q]]",
    "N" -> n,
    "D" -> ToString[den],
    "ok_length" -> okLen,
    "ok_range_0_D" -> okRange,
    "ok_exact_mass" -> okMass,
    "max_integer_overlap_T" -> ToString[mx],
    "argmax_lag_k" -> lag,
    "exact_numerator" -> ToString[num],
    "exact_denominator" -> ToString[denom],
    "decimal_25" -> dec,
    "passed" -> (okLen && okRange && okMass)
  |>, "JSON"];
