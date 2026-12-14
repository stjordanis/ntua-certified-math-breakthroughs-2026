(* Engine 3: Standalone WolframScript 15.0 Zero-Float 85-Digit Interval Verifier
   for C_{16a} (Brezis-Gallouet-Wainger remainder constant on T^2) *)

prec = 95;
certPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c16a_double_wr_cert.json"}];
receiptPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c16a_engine3_wolfram_receipt.json"}];

t0 = AbsoluteTime[];
data = Import[certPath, "RawJSON"];

toRat[s_String] := ToExpression[s];
toIV[r_] := Interval[N[r, prec]];

lbTarget = toRat[data["certified_lb_exact"]];
ubTarget = toRat[data["certified_ub_exact"]];
muLB = toRat[data["lb_witness"]["mu_exact"]];

evalGS1S2[muRat_, Nrows_: 90, Mterms_: 42] := Module[
  {mu, pi, a2, a, Neff, G, S2s, x, s, shA, shS, tailG, tailS2, cBin, a2p, sgn, remG, remS2, expG, expS2, S2, S1, cothPi, expp},
  mu = toIV[muRat];
  pi = toIV[Pi];
  a2 = 1/mu;
  a = Sqrt[a2];
  Neff = Max[Nrows, Ceiling[Max[a] * 2.4] + 10];
  cothPi[u_] := 1 + 2/(Exp[2*pi*u] - 1);
  expp[u_] := 2/(Exp[2*pi*u] - 1);
  G = pi^2/3 - (pi/a)*cothPi[a] + 1/a2;
  shA = Sinh[pi*a];
  S2s = (pi/(2*a^3))*cothPi[a] + (pi^2/(2*a2))/shA^2 - 1/a2^2;
  Do[
    s = Sqrt[toIV[x]^2 + a2];
    G += 2*pi*((1/toIV[x] - 1/s) + (expp[toIV[x]]/toIV[x] - expp[s]/s));
    shS = Sinh[pi*s];
    S2s += 2*((pi/(2*s^3))*cothPi[s] + (pi^2/(2*(toIV[x]^2 + a2)))/shS^2);
    , {x, 1, Neff}
  ];
  tailG = toIV[0]; cBin = toIV[1]; a2p = toIV[1];
  Do[
    cBin = cBin * toIV[(2*m - 1)/(2*m)];
    a2p = a2p * a2;
    sgn = If[OddQ[m], 1, -1];
    tailG += sgn * cBin * a2p * Interval[N[Zeta[2*m + 1, Neff + 1], prec]];
    , {m, 1, Mterms}
  ];
  remG = (cBin * toIV[(2*Mterms + 1)/(2*Mterms + 2)]) * (a2p * a2) * Interval[N[Zeta[2*Mterms + 3, Neff + 1], prec]];
  tailG += Interval[{-Max[remG], Max[remG]}];

  tailS2 = toIV[0]; cBin = toIV[1]; a2p = toIV[1];
  Do[
    If[m > 0, cBin = cBin * toIV[(2*m - 1)/(2*m)]; a2p = a2p * a2];
    sgn = If[EvenQ[m], 1, -1];
    tailS2 += sgn * toIV[2*m + 1] * cBin * a2p * Interval[N[Zeta[2*m + 3, Neff + 1], prec]];
    , {m, 0, Mterms}
  ];
  remS2 = toIV[2*Mterms + 3] * (cBin * toIV[(2*Mterms + 1)/(2*Mterms + 2)]) * (a2p * a2) * Interval[N[Zeta[2*Mterms + 5, Neff + 1], prec]];
  tailS2 += Interval[{-Max[remS2], Max[remS2]}];

  expG = 20 * Exp[-2*pi*toIV[Neff]];
  expS2 = 250 * Exp[-2*pi*toIV[Neff]];
  G += 2*pi*tailG + Interval[{-Max[expG], Max[expG]}];
  S2s += pi*tailS2 + Interval[{-Max[expS2], Max[expS2]}];
  S2 = a2^2 * S2s;
  S1 = G - mu * S2;
  {G, S1, S2}
];

evalGOnly[muRat_, Nrows_: 45, Mterms_: 30] := Module[
  {mu, pi, a2, a, Neff, G, x, s, tailG, cBin, a2p, sgn, remG, expG, cothPi, expp},
  mu = toIV[muRat];
  pi = toIV[Pi];
  a2 = 1/mu;
  a = Sqrt[a2];
  Neff = Max[Nrows, Ceiling[Max[a] * 1.9] + 10];
  cothPi[u_] := 1 + 2/(Exp[2*pi*u] - 1);
  expp[u_] := 2/(Exp[2*pi*u] - 1);
  G = pi^2/3 - (pi/a)*cothPi[a] + 1/a2;
  Do[
    s = Sqrt[toIV[x]^2 + a2];
    G += 2*pi*((1/toIV[x] - 1/s) + (expp[toIV[x]]/toIV[x] - expp[s]/s));
    , {x, 1, Neff}
  ];
  tailG = toIV[0]; cBin = toIV[1]; a2p = toIV[1];
  Do[
    cBin = cBin * toIV[(2*m - 1)/(2*m)];
    a2p = a2p * a2;
    sgn = If[OddQ[m], 1, -1];
    tailG += sgn * cBin * a2p * Interval[N[Zeta[2*m + 1, Neff + 1], prec]];
    , {m, 1, Mterms}
  ];
  remG = (cBin * toIV[(2*Mterms + 1)/(2*Mterms + 2)]) * (a2p * a2) * Interval[N[Zeta[2*Mterms + 3, Neff + 1], prec]];
  tailG += Interval[{-Max[remG], Max[remG]}];
  expG = 20 * Exp[-2*pi*toIV[Neff]];
  G + 2*pi*tailG + Interval[{-Max[expG], Max[expG]}]
];

(* 1. Lower bound *)
{Gstar, S1star, S2star} = evalGS1S2[muLB, 95, 44];
deltaStar = S2star / S1star;
Lval = Gstar^2 / (toIV[Pi] * S1star) - Log[deltaStar] - Log[1 + Log[deltaStar]];
lbPass = Min[Lval] > Max[toIV[lbTarget]];
Print["LB Pass: ", lbPass, "  L.min = ", ToString[NumberForm[Min[Lval], 60]]];
If[!lbPass, Exit[1]];

(* 2. Full UB cover check *)
cov = data["ub_cover"];
ivs = cov["intervals"];
D0rat = toRat[cov["delta_tail_cutoff"]];
contigPass = (toRat[ivs[[1]]["dL"]] === 1) && (toRat[ivs[[-1]]["dR"]] === D0rat);
Do[
  If[toRat[ivs[[i]]["dR"]] =!= toRat[ivs[[i + 1]]["dL"]], contigPass = False];
  , {i, 1, Length[ivs] - 1}
];
If[!contigPass, Print["Contiguity FAILED"]; Exit[1]];

ubTargetIV = toIV[ubTarget];
ubPass = True;
worstUB = -1000;
Do[
  ivRec = ivs[[i]];
  dLr = toRat[ivRec["dL"]]; dRr = toRat[ivRec["dR"]]; mur = toRat[ivRec["mu"]];
  near = Abs[N[dLr, 15] - 3.9288361657] < 0.01;
  Ga = evalGOnly[mur, If[near, 80, 40], If[near, 38, 18]];
  dLi = toIV[dLr]; dRi = toIV[dRr]; mui = toIV[mur];
  uL = Ga*(1 + mui*dLi)/toIV[Pi] - Log[dLi] - Log[1 + Log[dLi]];
  uR = Ga*(1 + mui*dRi)/toIV[Pi] - Log[dRi] - Log[1 + Log[dRi]];
  If[!(Max[uL] < Min[ubTargetIV] && Max[uR] < Min[ubTargetIV]),
    ubPass = False; Print["UB FAILED at ", i]; Break[];
  ];
  worstUB = Max[worstUB, Max[uL], Max[uR]];
  , {i, 1, Length[ivs]}
];
Print["UB Cover (", Length[ivs], " intervals) Pass: ", ubPass, "  worst = ", ToString[NumberForm[worstUB, 60]]];
If[!ubPass, Exit[1]];

(* 3. Analytic tail *)
D0 = toIV[D0rat];
lnD0 = Log[D0];
a0sq = D0 * lnD0;
a0 = Sqrt[a0sq];
Mtail = cov["tail_M"];
Mh = toIV[Mtail + 1/2];
HM = toIV[HarmonicNumber[Mtail]];
expSum = Sum[1/(toIV[x]*(Exp[2*toIV[Pi]*toIV[x]] - 1)), {x, 1, 11}] + 2*Exp[-24*toIV[Pi]];
Ctail = toIV[Pi]/3 + 2*(HM - Log[2*Mh]) + 4*expSum + 1/(toIV[Pi]*a0sq) + 2*Log[Mh/a0 + Sqrt[1 + Mh^2/a0sq]];
monoPass = Min[lnD0] > Max[Exp[1 - Ctail]];
tailUB = 1 + Ctail + (Log[lnD0] + Ctail)/lnD0;
tailPass = monoPass && (Max[tailUB] < Min[ubTargetIV]);
Print["Tail Pass: ", tailPass, "  tailUB.max = ", ToString[NumberForm[Max[tailUB], 25]]];
If[!tailPass, Exit[1]];

(* 4. Two Negative Controls *)
nc1Rejected = !(Min[Lval] > Max[toIV[lbTarget + 2/10^52]]);
nc2Rejected = !(worstUB < Min[toIV[ubTarget - 2/10^52]]);
Print["NC1 (inflate LB) rejected: ", nc1Rejected, "  NC2 (deflate UB) rejected: ", nc2Rejected];
If[!(nc1Rejected && nc2Rejected), Exit[1]];

elapsed = AbsoluteTime[] - t0;
receipt = <|
  "engine" -> "Engine 3: WolframScript 15.0 (95-digit built-in Interval + Hurwitz Zeta)",
  "status" -> "PASS",
  "wall_seconds" -> Round[elapsed, 0.001],
  "L_lb_min" -> ToString[NumberForm[Min[Lval], 60]],
  "worst_ub_max" -> ToString[NumberForm[worstUB, 60]],
  "tail_ub_max" -> ToString[NumberForm[Max[tailUB], 25]],
  "num_intervals_checked" -> Length[ivs],
  "negative_controls_rejected" -> "2/2"
|>;
Export[receiptPath, receipt, "RawJSON"];
Print["WOLFRAM_C16A_DOUBLE_WR_VERIFIED_OK in ", elapsed, "s"];
