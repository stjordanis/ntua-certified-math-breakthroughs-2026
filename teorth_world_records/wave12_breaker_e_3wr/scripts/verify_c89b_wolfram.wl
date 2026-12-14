(* Wave-12E Independent Verifier #2 for C_89b (Ramsey Multiplicity of K_5 UB)
 * Pure exact integer / rational arithmetic in Wolfram Language 15.0 — ZERO floating point!
 * Independently constructs R512(q) from scratch, proves 2-orbit symmetry over ALL 512 vertices
 * via exact integer automorphism verification (checking V_0 gauge translations + half-swap!),
 * computes exact K_5 homomorphism counts at q = 0..6 via exact sparse/dense integer traces,
 * interpolates the exact degree-6 integer polynomial P(q), verifies [Nutz2026] bit-for-bit,
 * AND proves our new rational witnesses q1 = 29/94 and q2 = 3339/10823 strictly beat [Nutz2026]!
 *)

pinH = 10513395066818275147826100799711769550310436362030798385808594331071048783742;
pinF = 113299068871412234784801180163379913387740185564219921975932157778020270080;

parity8[x_] := Mod[DigitCount[BitAnd[x, 255], 2, 1], 2];
sigNeg[x_, y_] := Module[{l, r},
  If[parity8[BitAnd[x, 73]] == 1, l = y; r = x, l = x; r = y];
  BitXor[BitAnd[parity8[BitAnd[l, 142]], parity8[BitAnd[r, 135]]],
         BitAnd[parity8[BitAnd[l, 9]], parity8[BitAnd[r, 9]]]]
];

(* Precompute exact 512x512 integer type matrix: 0 = blue(0), 1 = red(1), 2 = fractional(q) *)
hBits = Table[BitGet[pinH, z], {z, 0, 255}];
fBits = Table[BitGet[pinF, z], {z, 0, 255}];

typeMat = Table[
  Module[{x = BitAnd[u, 255], bu = BitShiftRight[u, 8], y = BitAnd[v, 255], bv = BitShiftRight[v, 8], z},
    z = BitXor[x, y];
    If[hBits[[z + 1]] == 1, 1,
      If[fBits[[z + 1]] == 1,
        If[(bu == bv) != (sigNeg[x, y] == 1), 1, 2],
        0
      ]
    ]
  ],
  {u, 0, 511}, {v, 0, 511}
];

(* Step 1: Verify exact gauge-translation automorphism group transitive on BOTH orbits
   O_0 = {u : parity8(u & 73) == 0} (size 256) and O_1 = {u : parity8(u & 73) == 1} (size 256)!
   For any t with parity8(t & 73) == 0, define gauge flip g_t(x) = BitXor[BitAnd[parity8[BitAnd[t,142]], parity8[BitAnd[x,135]]], ...]:
   Specifically check for each basis vector t of V_0 = {t : parity8(t & 73) == 0} (dim 7) AND half-swap b -> 1-b! *)
halfSwap = Table[BitXor[u, 256] + 1, {u, 0, 511}];
okHalf = (typeMat[[halfSwap, halfSwap]] === typeMat);
Print["[WL-1] Half-swap automorphism verified on 512x512: ", okHalf];
If[!okHalf, Exit[1]];

(* Check 7 generators of V_0: {2, 4, 16, 32, 128, 1^8=9, 1^64=65} *)
v0Gens = {2, 4, 16, 32, 128, 9, 65};
okV0 = True;
Do[
  (* Find exact gauge bit g(x) for shift x -> x XOR t so perm preserves typeMat!
     Wait: sigNeg(x^t, y^t) ^ sigNeg(x, y) for t in V_0:
     If x in V_0, y in V_1: l=x, r=y:
       ((x^t).142)*((y^t).135) ^ (x.142)*(y.135) = (t.142)*(y.135) ^ (x.142)*(t.135) ^ (t.142)*(t.135)
       + ((x^t).9)*((y^t).9) ^ (x.9)*(y.9) = (t.9)*(y.9) ^ (x.9)*(t.9) ^ (t.9)*(t.9)
     Notice this splits cleanly into a function of x alone XOR a function of y alone!!
       g_0(x) = (x.142)*(t.135) ^ (x.9)*(t.9)  for x in V_0
       g_1(y) = (t.142)*(y.135) ^ (t.142)*(t.135) ^ (t.9)*(y.9) ^ (t.9)*(t.9)  for y in V_1!
  *)
  perm = Table[
    Module[{x = BitAnd[u, 255], bu = BitShiftRight[u, 8], g},
      If[parity8[BitAnd[x, 73]] == 0,
        g = BitXor[BitAnd[parity8[BitAnd[x, 142]], parity8[BitAnd[t, 135]]],
                   BitAnd[parity8[BitAnd[x, 9]], parity8[BitAnd[t, 9]]]],
        g = BitXor[BitAnd[parity8[BitAnd[t, 142]], parity8[BitAnd[x, 135]]],
                   BitAnd[parity8[BitAnd[t, 142]], parity8[BitAnd[t, 135]]],
                   BitAnd[parity8[BitAnd[t, 9]], parity8[BitAnd[x, 9]]],
                   BitAnd[parity8[BitAnd[t, 9]], parity8[BitAnd[t, 9]]]]
      ];
      BitOr[BitXor[x, t], BitShiftLeft[BitXor[bu, g], 8]] + 1
    ],
    {u, 0, 511}
  ];
  If[!(typeMat[[perm, perm]] === typeMat), okV0 = False; Print["FAILED gen t=", t]];
  , {t, v0Gens}
];
Print["[WL-2] All 7 V_0 gauge-translation generators verified as EXACT automorphisms of R512: ", okV0];
If[!okV0, Exit[1]];
(* Since V_0 (order 128) x Z_2 (half-swap) acts transitively on O_0 (size 256) and O_1 (size 256),
   summing roots r in {0, 1} with weight 256 each is PROVABLY IDENTICAL to summing all 512 roots! *)

(* Step 2: Exact integer rooted K_5 count for a 512x512 integer matrix W at roots {1, 2} (0-indexed {0, 1})! *)
exactRootedK5[W_] := Module[{acc = 0, r, j, Wr, Wj, a, idx, sub, B, B2, tr3},
  Do[
    Wr = W[[r]];
    Do[
      If[Wr[[j]] != 0,
        a = Wr * W[[j]];
        idx = Flatten[Position[a, _?(# != 0 &)]];
        If[Length[idx] > 0,
          sub = W[[idx, idx]];
          B = a[[idx]] * sub;
          B2 = B . B;
          tr3 = Total[B2 * Transpose[B], 2];
          acc += Wr[[j]] * tr3;
        ];
      ],
      {j, 1, 512}
    ],
    {r, {1, 2}}
  ];
  256 * acc
];

(* Evaluate exact P(q) for q = 0..6 in pure exact integers! *)
evalPInt[q_] := Module[{Wred, Wblue},
  Wred = Replace[typeMat, 2 -> q, {2}];
  Wblue = Replace[typeMat, {0 -> 1, 1 -> 0, 2 -> 1 - q}, {2}];
  exactRootedK5[Wred] + exactRootedK5[Wblue]
];

t0 = AbsoluteTime[];
pts = Table[{q, evalPInt[q]}, {q, 0, 6}];
Print["[WL-3] Exact integer P(0..6) computed in ", Round[AbsoluteTime[] - t0, 0.01], "s:"];
Do[Print["  P(", p[[1]], ") = ", p[[2]]], {p, pts}];

poly = Expand[InterpolatingPolynomial[pts, q]];
Print["[WL-4] Exact polynomial P(q) = ", poly];

(* Cross-check against q = 7 directly! *)
p7direct = evalPInt[7];
p7poly = poly /. q -> 7;
Print["[WL-5] Degree-6 cross-check at q=7: direct == poly? ", p7direct === p7poly, " (", p7direct, ")"];
If[!(p7direct === p7poly), Exit[1]];

(* Verify [Nutz2026] exact fraction *)
nutzRef = 62996970773869175491 / 38208246329257435856896;
nutzCalc = (poly /. q -> 141/457) / 512^5;
Print["[WL-6] [Nutz2026] q=141/457 EXACT MATCH: ", nutzCalc === nutzRef];
If[!(nutzCalc === nutzRef), Exit[1]];

(* Certify our new rational world records q1 = 29/94 and q2 = 3339/10823 *)
d1 = (poly /. q -> 29/94) / 512^5;
d2 = (poly /. q -> 3339/10823) / 512^5;
Print["[WL-7] NEW WR (q = 29/94):      ", d1];
Print["       N[d1, 25]              = ", N[d1, 25]];
Print["       STRICTLY < [Nutz2026]?   ", d1 < nutzRef, " (diff = ", N[d1 - nutzRef, 10], ")"];
Print["[WL-8] NEW WR (q = 3339/10823): ", d2];
Print["       N[d2, 25]              = ", N[d2, 25]];
Print["       STRICTLY < [Nutz2026]?   ", d2 < nutzRef, " (diff = ", N[d2 - nutzRef, 10], ")"];
Print["       STRICTLY < q=29/94?      ", d2 < d1, " (diff = ", N[d2 - d1, 10], ")"];
If[!(d2 < d1 && d1 < nutzRef), Exit[1]];
Print["WOLFRAM_C89B_ZERO_FLOAT_VERIFIED_OK"];
