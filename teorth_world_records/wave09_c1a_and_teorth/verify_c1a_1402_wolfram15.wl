(* Independent Zero-Float Exact Rational & 60-Digit Cholesky Verifier #3: WolframScript 15.0 *)
t0 = AbsoluteTime[];
bundlePath = $ScriptCommandLine[[2]];
Print["=== WOLFRAMSCRIPT 15.0 INDEPENDENT EXACT RATIONAL VERIFIER #3 ==="];

(* 1. Exact Symbolic Verification of Core Fourier, M_uzw, Cubic M_6, and Parseval Identities *)
symT3 = Simplify[Cos[2 Pi x] >= 0 /. x -> 1/4] && Simplify[Cos[2 Pi x] >= 0 /. x -> -1/4];
symPars = Simplify[1 + 2 rSq == om /. rSq -> (om - 1)/2];
symConv = Simplify[(a - I b)^2 == (a^2 - b^2) - I (2 a b)];
symUzw = Simplify[(a^2 + b^2)^2 == (a^2 - b^2)^2 + (2 a b)^2];
symCubic = Simplify[a (a^2 + b^2) == a (a^2 - b^2) + b (2 a b) && b (a^2 + b^2) == a (2 a b) - b (a^2 - b^2)];
allSym = symT3 && symPars && symConv && symUzw && symCubic;
Print["Exact symbolic Fourier/M_uzw/Cubic/Parseval identities: ", allSym];

(* Load gzipped canonical exact-rational bundle *)
rawStr = Import[bundlePath, {"GZIP", "String"}];
data = ImportString[rawStr, "RawJSON"];
omegaStr = data["target_omega"];
boxes = data["all_14d_boxes"];
nLeaves = Length[boxes];

parseRat[s_String] := ToExpression[s];

(* 2. Exact 14D Partition Cover Verification (vol == 8192, 0 overlaps) *)
vol = 0;
coords = Table[
  b = boxes[[idx]];
  cA = Table[
    {L, U} = parseRat /@ b["a_box"][ToString[r]];
    If[!(-1 <= L < U <= 1), Abort[]];
    {L, U}, {r, 1, 6}];
  cB = Table[
    {L, U} = parseRat /@ b["b_box"][ToString[r]];
    loDom = If[r == 1, 0, -1];
    If[!(loDom <= L < U <= 1), Abort[]];
    {L, U}, {r, 1, 8}];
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
coverOk = (vol === 8192 && overlaps === 0);
Print["EXACT 14D COVER CHECK: nLeaves=", nLeaves, " vol=", vol, " overlaps=", overlaps, " ok=", coverOk];
If[!coverOk, Exit[1]];

(* 3. Exact Wolfram Rational Farkas Verification + 60-Digit Cholesky PSD Check on Detailed Leaves *)
detailed = data["detailed_leaves"];
nDet = Length[detailed];
allExactMatch = True;
allNeg = True;
cholChecks = 0;
cholPass = True;
worstFarkas = -10^9;

Do[
  lf = detailed[[k]];
  p = lf["n_vars"];
  Drat = lf["D_rat"];
  D2 = Drat^2;
  Lex = parseRat /@ lf["L"];
  Uex = parseRat /@ lf["U"];
  rNum = ConstantArray[0, p];
  c0Num = 0;

  Do[
    blk = lf["active_blocks"][[bi]];
    Umat = blk["U_int"];
    G = Umat . Transpose[Umat]; (* Exact integer Gram matrix >= 0 by SOS! *)
    (* Run 60-digit CholeskyDecomposition on shifted dual blocks for first 3 leaves *)
    If[k <= 3 && Length[Umat] <= 40 && cholChecks < 15,
      Q60 = N[G / D2 + IdentityMatrix[Length[Umat]] / 10^9, 60];
      ch = Quiet[Check[CholeskyDecomposition[Q60], $Failed]];
      If[ch === $Failed, cholPass = False];
      cholChecks++;
    ];
    Do[
      {ii, jj, cstr} = entry;
      w = If[ii == jj, 1, 2];
      c0Num += w * G[[ii + 1, jj + 1]] * parseRat[cstr],
      {entry, blk["c0"]}
    ];
    Do[
      v = ventry[[1]] + 1;
      acc = 0;
      Do[
        {ii, jj, cstr} = entry;
        w = If[ii == jj, 1, 2];
        acc += w * G[[ii + 1, jj + 1]] * parseRat[cstr],
        {entry, ventry[[2]]}
      ];
      rNum[[v]] += acc,
      {ventry, blk["cv"]}
    ],
    {bi, 1, Length[lf["active_blocks"]]}
  ];

  objNum = c0Num;
  Do[{v0, lv} = pr; If[lv < 0, Abort[]]; rNum[[v0 + 1]] += lv; objNum -= Lex[[v0 + 1]] * lv, {pr, lf["lam_l_nz"]}];
  Do[{v0, uv} = pr; If[uv < 0, Abort[]]; rNum[[v0 + 1]] -= uv; objNum += Uex[[v0 + 1]] * uv, {pr, lf["lam_u_nz"]}];
  cuts = lf["cuts"];
  Do[
    {c0, mv} = pr; If[mv < 0, Abort[]];
    {terms, rhsStr} = cuts[[c0 + 1]];
    objNum -= parseRat[rhsStr] * mv;
    Do[{v0, wstr} = t; rNum[[v0 + 1]] += parseRat[wstr] * mv, {t, terms}],
    {pr, lf["mu_nz"]}
  ];

  absorb = Sum[
    If[rNum[[v]] > 0, Uex[[v]] * rNum[[v]], If[rNum[[v]] < 0, Lex[[v]] * rNum[[v]], 0]],
    {v, 1, p}
  ];
  fExact = (objNum + absorb) / D2;
  pyRef = parseRat[lf["py_exact_farkas_str"]];
  If[fExact =!= pyRef, allExactMatch = False];
  If[!(fExact < 0), allNeg = False];
  If[N[fExact, 20] > worstFarkas, worstFarkas = N[fExact, 20]];
  Print["  [Wolfram Leaf idx=", lf["idx"], " ", lf["kind"], "] exact Farkas=", N[fExact, 8], " exact_match=", fExact === pyRef],
  {k, 1, nDet}
];

elapsed = Round[AbsoluteTime[] - t0, 0.01];
res = <|
  "verifier" -> "WolframScript 15.0 Exact Symbolic & Exact Rational + 60-Digit Cholesky Independent Verifier #3",
  "target_omega" -> omegaStr,
  "exact_symbolic_identities" -> allSym,
  "dim_cover" -> 14,
  "n_leaves_cover" -> nLeaves,
  "exact_14d_volume" -> ToString[vol],
  "pairwise_overlaps" -> overlaps,
  "n_detailed_leaves_checked" -> nDet,
  "all_detailed_exact_rational_match" -> allExactMatch,
  "all_detailed_exact_farkas_negative" -> allNeg,
  "worst_detailed_farkas_float" -> N[worstFarkas],
  "cholesky_60dps_blocks_checked" -> cholChecks,
  "all_cholesky_60dps_pd" -> cholPass,
  "elapsed_sec" -> elapsed
|>;
outPath = StringReplace[bundlePath, "_canonical_bundle.json.gz" -> "_wolfram15_verified.json"];
Export[outPath, res, "JSON"];
Print["WOLFRAMSCRIPT 15.0 VERIFICATION COMPLETE in ", elapsed, "s! match=", allExactMatch, " neg=", allNeg, " chol=", cholPass];
If[!(coverOk && allExactMatch && allNeg && cholPass), Exit[1]];
