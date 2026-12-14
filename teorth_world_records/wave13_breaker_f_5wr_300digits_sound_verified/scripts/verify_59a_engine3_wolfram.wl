(*
 * C_{59a} (Bohr Radius for the Bidisc K_2, Upper Bound)
 * Independent Zero-Float Verifier — Engine 3:
 *   Standalone WolframScript 15.0 (105-digit built-in Interval[] + exact algebraic
 *   unitary-colligation identity proof + independent recurrence + 2 negative controls).
 *)
t0 = AbsoluteTime[];
certPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c59a_ub_wr_cert.json"}];
receiptPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c59a_ub_engine3_wolfram_receipt.json"}];
cert = Import[certPath, "RawJSON"];

ratVal[pair_] := pair[[1]] / pair[[2]];
sotaUB = ratVal[cert["sota_ub_rat"]];
rUB = ratVal[cert["r_ub_rat"]];
tRat = ratVal[cert["t_rat"]];
Eint = ToExpression[cert["cayley_E"]];
Ndeg = cert["N_deg"];

If[!(0 < rUB < sotaUB && 0 < tRat < 1 && Eint > 0),
  Print["FAIL: Exact rational parameter checks"]; Exit[1];
];

cRat = (1 - tRat^2) / (1 + tRat^2);
sRat = (2 * tRat) / (1 + tRat^2);
If[cRat^2 + sRat^2 =!= 1, Print["FAIL: Pythagorean identity"]; Exit[1];];

(* Exact symbolic unitary-colligation identity proof! *)
U = {{cRat, sRat}, {-sRat, cRat}};
If[Transpose[U] . U =!= IdentityMatrix[2], Print["FAIL: U not unitary"]; Exit[1];];
v = {1, I} / Sqrt[2];
Delta = DiagonalMatrix[{z, w}];
M = U . Delta;
Hsym = Simplify[Conjugate[v] . (IdentityMatrix[2] + M) . Inverse[IdentityMatrix[2] - M] . v];
Hexpected = (1 + I * sRat * (z + w) - z * w) / (1 - cRat * (z + w) + z * w);
If[Simplify[Hsym - Hexpected] =!= 0,
  Print["FAIL: Symbolic unitary-colligation identity mismatch!"]; Exit[1];
];
Print["Symbolic unitary-colligation identity v^* (I+U Delta)(I-U Delta)^-1 v == N/D: EXACTLY PROVED!"];

(* Exact symbolic Cayley & G_E factorization proof! *)
Dpoly = 1 - cRat * (z + w) + z * w;
Npoly = 1 + I * sRat * (z + w) - z * w;
fEsym = (Eint * Dpoly - Npoly) / (Eint * Dpoly + Npoly);
a1Sym = (Eint * cRat - I * sRat) / (Eint + 1);
a2Sym = (Eint - 1) / (Eint + 1);
b1Sym = (-2 * Eint * (cRat + I * sRat)) / (Eint + 1);
b2Sym = (4 * Eint) / (Eint + 1);
GEsym = (b1Sym * (z + w) + b2Sym * z * w) / (1 - a1Sym * (z + w) + a2Sym * z * w);
If[Simplify[fEsym - ((Eint - 1) / (Eint + 1) + GEsym / (Eint + 1))] =!= 0,
  Print["FAIL: Symbolic G_E factorization identity mismatch!"]; Exit[1];
];
Print["Symbolic G_E factorization f_E == (E-1)/(E+1) + G_E/(E+1): EXACTLY PROVED!"];

PREC = 115;
toIv[x_] := Interval[N[x, PREC]];

evalSchurMajorant[rTest_, tTest_, Ntest_] := Module[
  {cR, sR, cIv, sIv, Eiv, rIv, Ep1, Em1, a1r, a1i, a2, b1r, b1i, b2,
   Gr, Gi, d, j, k, vr, vi, pr, pi, rp, tot, sd, mag},
  cR = (1 - tTest^2) / (1 + tTest^2);
  sR = (2 * tTest) / (1 + tTest^2);
  cIv = toIv[cR]; sIv = toIv[sR]; Eiv = toIv[Eint]; rIv = toIv[rTest];
  Ep1 = Eiv + 1; Em1 = Eiv - 1;
  a1r = (Eiv * cIv) / Ep1; a1i = -sIv / Ep1; a2 = Em1 / Ep1;
  b1r = (-2 * Eiv * cIv) / Ep1; b1i = (-2 * Eiv * sIv) / Ep1; b2 = (4 * Eiv) / Ep1;

  Gr = ConstantArray[Interval[0], {Ntest + 1, Ntest + 1}];
  Gi = ConstantArray[Interval[0], {Ntest + 1, Ntest + 1}];
  Do[
    Do[
      k = d - j;
      vr = Interval[0]; vi = Interval[0];
      If[d == 1, vr = b1r; vi = b1i];
      If[j == 1 && k == 1, vr = b2];
      If[j > 0,
        pr = Gr[[j, k + 1]]; pi = Gi[[j, k + 1]];
        vr += (a1r * pr - a1i * pi); vi += (a1r * pi + a1i * pr);
      ];
      If[k > 0,
        pr = Gr[[j + 1, k]]; pi = Gi[[j + 1, k]];
        vr += (a1r * pr - a1i * pi); vi += (a1r * pi + a1i * pr);
      ];
      If[j > 0 && k > 0,
        vr -= a2 * Gr[[j, k]]; vi -= a2 * Gi[[j, k]];
      ];
      Gr[[j + 1, k + 1]] = vr; Gi[[j + 1, k + 1]] = vi;
      If[j != k, Gr[[k + 1, j + 1]] = vr; Gi[[k + 1, j + 1]] = vi;];
      , {j, 0, Floor[d / 2]}
    ],
    {d, 1, Ntest}
  ];

  rp = rIv;
  tot = Interval[0];
  Do[
    sd = Interval[0];
    Do[
      k = d - j;
      mag = Sqrt[Gr[[j + 1, k + 1]]^2 + Gi[[j + 1, k + 1]]^2];
      sd += If[j == k, mag, 2 * mag];
      , {j, 0, Floor[d / 2]}
    ];
    tot += sd * rp;
    rp = rp * rIv;
    , {d, 1, Ntest}
  ];
  (tot - 2) / Ep1
];

exMain = evalSchurMajorant[rUB, tRat, Ndeg];
passMain = Min[exMain] > 0;
Print["[MAIN] pass=", passMain, " excess=[", CForm[N[Min[exMain], 12]], ", ", CForm[N[Max[exMain], 12]], "]"];

exNC1 = evalSchurMajorant[rUB - 2 / 10^64, tRat, Ndeg];
nc1Rej = !(Min[exNC1] > 0);
Print["[NC1_r_below_star] rejected=", nc1Rej, " excess_max=", CForm[N[Max[exNC1], 12]]];

exNC2 = evalSchurMajorant[rUB, tRat, 80];
nc2Rej = !(Min[exNC2] > 0);
Print["[NC2_truncate_80] rejected=", nc2Rej, " excess_max=", CForm[N[Max[exNC2], 12]]];

allOk = passMain && nc1Rej && nc2Rej;
elapsed = AbsoluteTime[] - t0;
receipt = <|
  "engine" -> "Engine 3: WolframScript 15.0 (symbolic unitary-colligation proof + 105-digit built-in Interval[])",
  "status" -> If[allOk, "PASS", "FAIL"],
  "symbolic_colligation_proved" -> True,
  "excess_lo" -> ToString[CForm[N[Min[exMain], 18]]],
  "excess_hi" -> ToString[CForm[N[Max[exMain], 18]]],
  "nc1_rejected" -> nc1Rej,
  "nc2_rejected" -> nc2Rej,
  "negative_controls_passed" -> If[nc1Rej && nc2Rej, "2/2", "FAIL"],
  "wall_time_s" -> N[elapsed, 5]
|>;
Export[receiptPath, receipt, "RawJSON"];
Print["Engine 3 DONE: status=", receipt["status"], " elapsed=", N[elapsed, 5], "s"];
If[!allOk, Exit[1]];
