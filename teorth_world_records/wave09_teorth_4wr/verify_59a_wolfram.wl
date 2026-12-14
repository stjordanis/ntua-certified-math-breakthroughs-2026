(* ENGINE 3: STANDALONE WOLFRAMSCRIPT 15.0 EXACT RATIONAL VERIFIER FOR C_{59a} LB! *)

verifyCert[certPath_String] := Module[
  {t0 = AbsoluteTime[], raw, degN, r, tailType, Dden, monoms, m, m2i, piIdx, shift1, phases, Kp, phaseOf,
   Y0int, Y0, Fflat, FbyP, rowSets, colSets, Pblks, Qblks, Psum, rPows, p, pSw, alphaIdx, deg, cp,
   rs, cs, nr, nc, rsSet, csSet, Mnz, a, b, val, ja, ka, jb, kb, pa, pb, dim, Z, Pp, Qp, i, j, ia, ib,
   Smain, l1y, Bval, Kterms = 60, tailIv, n, rad, M0, rad0, rIv, omr, totalIv, okAll = True},

  Print["\n=== WOLFRAMSCRIPT 15.0 EXACT VERIFICATION OF ", certPath, " ==="];
  raw = Import[certPath, "RawJSON"];
  degN = raw["N"];
  r = raw["r_num"] / raw["r_den"];
  tailType = raw["tail_type"];
  Dden = 2^raw["dyadic_shift_bits"];
  If[ToString[Dden] =!= ToString[raw["dyadic_denom"]], Print["FAIL: denom mismatch"]; Return[False]];

  monoms = Flatten[Table[{j, d - j}, {d, 0, degN}, {j, 0, d}], 1];
  m = Length[monoms];
  m2i = AssociationThread[monoms -> Range[m]];
  piIdx = Table[m2i[{monoms[[i, 2]], monoms[[i, 1]]}], {i, 1, m}];
  shift1 = Table[If[monoms[[i, 1]] + monoms[[i, 2]] + 1 <= degN, m2i[{monoms[[i, 1]] + 1, monoms[[i, 2]]}], 0], {i, 1, m}];
  phases = Select[Range[m], monoms[[#, 1]] + monoms[[#, 2]] >= 2 &];
  Kp = Length[phases];
  phaseOf = AssociationThread[phases -> Range[Kp]];

  (* 1. Exact rational Y0 + symmetry + border checks *)
  Y0int = raw["Y0_int"];
  Y0 = Table[
    Which[
      a == 1 && b > 1, If[monoms[[b, 1]] + monoms[[b, 2]] == 1, -r/2, 0],
      b == 1 && a > 1, If[monoms[[a, 1]] + monoms[[a, 2]] == 1, -r/2, 0],
      True, Y0int[[a, b]] / Dden
    ], {a, 1, m}, {b, 1, m}];
  If[Y0 =!= Transpose[Y0], Print["FAIL: Y0 not symmetric"]; Return[False]];
  If[Y0 =!= Y0[[piIdx, piIdx]], Print["FAIL: Y0 violates z1<->z2 symmetry"]; Return[False]];

  (* 2. Exact rational F_p (flat Association keyed by {p, a, b}) + border + symmetry checks *)
  Fflat = <||>;
  FbyP = Table[{}, {Kp}];
  Do[
    p = triple[[1]] + 1; a = triple[[2]] + 1; b = triple[[3]] + 1; val = triple[[4]] / Dden;
    If[a == 1 || b == 1, Print["FAIL: forbidden border in F_p"]; Return[False]];
    Fflat[{p, a, b}] = val;
    AppendTo[FbyP[[p]], {a, b, val}];
    , {triple, raw["F_int_triples"]}];
  KeyValueMap[
    Function[{k, v},
      pSw = phaseOf[piIdx[[phases[[k[[1]]]]]]];
      If[Lookup[Fflat, Key[{pSw, piIdx[[k[[2]]]], piIdx[[k[[3]]]]}], 0] =!= v,
        Print["FAIL: F_p symmetry violation at ", k]; okAll = False]],
    Fflat];
  If[!okAll, Return[False]];

  (* 3. All K' cube blocks Z_p: zero-leak + exact PositiveDefiniteMatrixQ! *)
  rowSets = Map[# + 1 &, raw["row_sets"], {2}];
  colSets = Map[# + 1 &, raw["col_sets"], {2}];
  Pblks = raw["P_blocks_int"];
  Qblks = raw["Q_blocks_int"];
  Psum = ConstantArray[0, {m, m}];
  rPows = Table[r^d, {d, 0, degN}];

  Do[
    alphaIdx = phases[[p]];
    deg = monoms[[alphaIdx, 1]] + monoms[[alphaIdx, 2]];
    cp = rPows[[deg + 1]] / 2;
    rs = rowSets[[p]]; cs = colSets[[p]];
    nr = Length[rs]; nc = Length[cs];
    rsSet = AssociationThread[rs -> True];
    csSet = AssociationThread[cs -> True];

    Mnz = <|{alphaIdx, 1} -> -cp|>;
    Do[
      a = entry[[1]]; b = entry[[2]]; val = entry[[3]];
      Mnz[{a, b}] = Lookup[Mnz, Key[{a, b}], 0] + val;
      ja = monoms[[a, 1]]; ka = monoms[[a, 2]];
      jb = monoms[[b, 1]]; kb = monoms[[b, 2]];
      If[ja >= 1 && jb >= 1,
        pa = m2i[{ja - 1, ka}]; pb = m2i[{jb - 1, kb}];
        Mnz[{pa, pb}] = Lookup[Mnz, Key[{pa, pb}], 0] - val;
      ];
      , {entry, FbyP[[p]]}];

    KeyValueMap[
      Function[{k, v},
        If[v =!= 0 && (!KeyExistsQ[rsSet, k[[1]]] || !KeyExistsQ[csSet, k[[2]]]),
          Print["FAIL: LEAK in phase ", p, " at ", k]; okAll = False]],
      Mnz];
    If[!okAll, Return[False]];

    dim = nr + nc;
    Z = ConstantArray[0, {dim, dim}];
    Pp = Pblks[[p]] / Dden;
    Qp = Qblks[[p]] / Dden;
    Z[[1 ;; nr, 1 ;; nr]] = Pp;
    Z[[nr + 1 ;; dim, nr + 1 ;; dim]] = Qp;
    Do[Psum[[rs[[i]], rs[[j]]]] += Pp[[i, j]], {i, 1, nr}, {j, 1, nr}];
    Do[Psum[[cs[[i]], cs[[j]]]] += Qp[[i, j]], {i, 1, nc}, {j, 1, nc}];
    Do[
      val = Lookup[Mnz, Key[{rs[[ia]], cs[[ib]]}], 0];
      If[val =!= 0, Z[[ia, nr + ib]] = val; Z[[nr + ib, ia]] = val];
      , {ia, 1, nr}, {ib, 1, nc}];

    If[!TrueQ[PositiveDefiniteMatrixQ[Z]],
      Print["FAIL: Z_", p, " is NOT strictly positive definite!"]; Return[False]];
    , {p, 1, Kp}];
  Print["  ALL ", Kp, " exact rational cube blocks Z_p PASSED PositiveDefiniteMatrixQ! (", Round[AbsoluteTime[] - t0, 0.01], "s)"];

  (* 4. Exact rational S_main = L1*(Y0) - sum(P_p + Q_p) *)
  Smain = Table[
    l1y = Y0[[a, b]] - If[shift1[[a]] > 0 && shift1[[b]] > 0, Y0[[shift1[[a]], shift1[[b]]]], 0];
    l1y - Psum[[a, b]], {a, 1, m}, {b, 1, m}];
  If[!TrueQ[PositiveDefiniteMatrixQ[Smain]],
    Print["FAIL: S_main is NOT strictly positive definite!"]; Return[False]];
  Print["  Main LMI S_main (", m, "x", m, ") PASSED PositiveDefiniteMatrixQ! (", Round[AbsoluteTime[] - t0, 0.01], "s)"];

  (* 5. Rigorous Interval[...] tail check at 60 digits *)
  Bval = 2 * Y0[[1, 1]];
  rIv = Interval[N[r, 60]];
  tailIv = Sum[
    rad = If[tailType === "newman", n, n + 1];
    2 * Sqrt[Interval[N[rad, 60]]] * rIv^n, {n, degN + 1, degN + Kterms}];
  M0 = degN + Kterms + 1;
  rad0 = If[tailType === "newman", M0, M0 + 1];
  omr = 1 - rIv;
  tailIv = tailIv + 2 * Sqrt[Interval[N[rad0, 60]]] * rIv^M0 * (1/omr + rIv / (2 * rad0 * omr^2));
  totalIv = Interval[N[Bval, 60]] + tailIv;

  Print["  Exact r = ", r, " (", N[r, 15], ") | tail = ", tailType];
  Print["  B + tail interval upper = ", N[Max[totalIv], 18], " | slack >= ", N[1 - Max[totalIv], 6]];
  If[Max[totalIv] < 1,
    Print["  >>> WOLFRAMSCRIPT 15.0 CERTIFIED PASS (", Round[AbsoluteTime[] - t0, 0.01], "s)!! <<<"];
    True,
    Print["  FAIL: B + tail not strictly < 1!"];
    False
  ]
];

res = verifyCert["outputs/wave9_20261212/teorth_opt_world_records/certificates/c59a_lb_cert.json"];
If[!res, Exit[1]];
