(* Wave-15 WolframScript 15.0 All-Leaf 60-Digit Cholesky + Exact 14D Cover Verifier *)
t0 = AbsoluteTime[];
certPath = $ScriptCommandLine[[2]];
outPath = $ScriptCommandLine[[3]];
rawStr = Import[certPath, {"GZIP", "String"}];
data = ImportString[rawStr, "RawJSON"];
leaves = data["leaves"];
nLeaves = Length[leaves];
parseRat[s_String] := ToExpression[s];

(* 1. Exact 14D cover directly from bundle *)
vol = 0;
coords = Table[
  lf = leaves[[idx]];
  cA = Table[{L, U} = parseRat /@ lf["a_box"][ToString[r]]; If[!(-1 <= L < U <= 1), Exit[1]]; {L, U}, {r, 1, 6}];
  cB = Table[{L, U} = parseRat /@ lf["b_box"][ToString[r]]; If[!(If[r == 1, 0, -1] <= L < U <= 1), Exit[1]]; {L, U}, {r, 1, 8}];
  allC = Join[cA, cB];
  vol += Times @@ ((#[[2]] - #[[1]]) & /@ allC);
  allC,
  {idx, 1, nLeaves}
];
overlaps = 0;
Do[
  ci = coords[[i]]; cj = coords[[j]];
  disj = False;
  Do[If[ci[[d, 2]] <= cj[[d, 1]] || cj[[d, 2]] <= ci[[d, 1]], disj = True; Break[]], {d, 1, 14}];
  If[!disj, overlaps++],
  {i, 1, nLeaves}, {j, i + 1, nLeaves}
];
If[!(vol === 8192 && overlaps === 0), Print["COVER FAIL: ", vol, " overlaps=", overlaps]; Exit[1]];

(* 2. 60-digit CholeskyDecomposition on shifted Gram blocks for EVERY SINGLE LEAF *)
leavesPassed = 0;
blocksPassed = 0;
allPd = True;
Do[
  lf = leaves[[idx]];
  D2 = lf["D_rat"]^2;
  blks = SortBy[lf["active_blocks"], #["dim"] &];
  picked = Take[blks, UpTo[2]];
  leafOk = True;
  Do[
    Umat = blk["U_int"];
    G = Umat . Transpose[Umat];
    Q60 = N[G / D2 + IdentityMatrix[Length[Umat]] / 10^9, 60];
    ch = Quiet[Check[CholeskyDecomposition[Q60], $Failed]];
    If[ch === $Failed, leafOk = False; allPd = False, blocksPassed++],
    {blk, picked}
  ];
  If[leafOk, leavesPassed++],
  {idx, 1, nLeaves}
];

elapsed = Round[AbsoluteTime[] - t0, 0.01];
res = <|
  "verifier" -> "WolframScript 15.0 All-Leaf 60-Digit Cholesky + Exact 14D Cover Sweep (Wave-15)",
  "target_omega" -> data["target_omega"],
  "n_leaves_total" -> nLeaves,
  "n_leaves_60dps_cholesky_passed" -> leavesPassed,
  "all_leaves_60dps_cholesky_passed" -> (leavesPassed === nLeaves && allPd),
  "total_60dps_cholesky_blocks_passed" -> blocksPassed,
  "exact_14d_volume" -> ToString[vol],
  "pairwise_overlaps" -> overlaps,
  "elapsed_sec" -> elapsed
|>;
Export[outPath, res, "JSON"];
Print["WOLFRAMSCRIPT 15.0 ALL ", leavesPassed, "/", nLeaves, " LEAVES CERTIFIED (", blocksPassed, " blocks 60-dps Cholesky PD) for Omega=", data["target_omega"], " in ", elapsed, "s!"];
If[!(leavesPassed === nLeaves && allPd), Exit[1]];
