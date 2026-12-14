outDir = "outputs/wave9_20261212/c1a_133_push";
t0 = AbsoluteTime[];
d = Import[FileNameJoin[{outDir, "c1a_ub_wave9_exact_int.json"}], "RawJSON"];
n = d["n"];
A = d["A"];
If[!AllTrue[A, IntegerQ[#] && # >= 0 &], Print["ERROR: Non-integer or negative entry!"]; Exit[1]];
S = Total[A];
Cvec = ListConvolve[A, A, {1, -1}, 0];
If[Total[Cvec] =!= S^2, Print["ERROR: sum(C) != sum(A)^2!"]; Exit[2]];
maxC = Max[Cvec];
exactFrac = (2*n*maxC)/(S^2);
dec30 = ToString[NumberForm[N[exactFrac, 32], 31]];
Print["WolframScript 15.0 EXACT Integer ListConvolve verified (n=", n, ") in ", NumberForm[AbsoluteTime[] - t0, 4], "s"];
Print["EXACT RATIONAL C1a <= ", Numerator[exactFrac], " / ", Denominator[exactFrac]];
Print["Decimal (30 digits): ", dec30];
Export[FileNameJoin[{outDir, "c1a_ub_wave9_wolfram_verified.json"}], <|
  "verifier" -> "WolframScript 15.0 Exact Integer ListConvolve",
  "n" -> n,
  "exact_numerator" -> ToString[Numerator[exactFrac]],
  "exact_denominator" -> ToString[Denominator[exactFrac]],
  "decimal_30" -> dec30,
  "elapsed_sec" -> N[AbsoluteTime[] - t0, 4]
|>, "JSON"];
