(*
 * C_{80a} (Zero-margin Ising Perceptron Capacity Threshold)
 * Independent Zero-Float Verifier — Engine 3:
 *   Standalone WolframScript 15.0 (95-digit built-in Interval[] & CenteredInterval[])
 *   using the exact Poisson-Summation Strip-Analytic Trapezoidal Formula
 *   (Trefethen-Weideman Theorem 5.1) with strip height a = 1/2, step h = 1/50:
 *     |int_{-Inf}^{Inf} f(x) dx - h sum_{k=-Inf}^{Inf} f(k h)| <= (M_+ + M_-) / (Exp[2 Pi a / h] - 1)
 *   where Exp[50 Pi] - 1 > 1.6e68, plus exact analytic Mills-ratio truncation tails on |x| >= 18!
 *
 * ZERO shared code with Engine 1 (python-flint acb.integral) or Engine 2 (C99 libmpfr Taylor).
 * Completely independent quadrature method (complex-strip Poisson summation vs Petras vs Taylor)!
 *)
t0 = AbsoluteTime[];
certPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c80a_double_wr_cert.json"}];
receiptPath = FileNameJoin[{DirectoryName[$InputFileName], "..", "certificates", "c80a_engine3_wolfram_receipt.json"}];
cert = Import[certPath, "RawJSON"];

PREC = 95;
toIv[r_] := Interval[N[r, PREC]];
ratVal[pair_] := pair[[1]] / pair[[2]];

sotaLB = ratVal[cert["sota_lb_rat"]];
sotaUB = ratVal[cert["sota_ub_rat"]];
alphaLB = ratVal[cert["alpha_lb_rat"]];
alphaUB = ratVal[cert["alpha_ub_rat"]];
qLlo = ratVal[cert["lb_q_bracket_rat"][[1]]];
qLhi = ratVal[cert["lb_q_bracket_rat"][[2]]];
qUlo = ratVal[cert["ub_q_bracket_rat"][[1]]];
qUhi = ratVal[cert["ub_q_bracket_rat"][[2]]];

If[!(alphaLB > sotaLB && alphaUB < sotaUB && alphaLB < alphaUB),
  Print["FAIL: SOTA exact rational check"]; Exit[1];
];

ivPi = toIv[Pi];
ivInvS2Pi = 1 / Sqrt[2 * ivPi];
ivInvS2 = 1 / Sqrt[toIv[2]];
ivLog2 = toIv[Log[2]];
ivHalf = toIv[1/2];

(* Exact real monotone evaluators *)
ivPhi[x_Interval] := Exp[-x^2 / 2] * ivInvS2Pi;
ivPhiCDF[x_Interval] := Module[{a = Min[x], b = Max[x]},
  Interval[{Min[ivHalf * Erfc[-Interval[a] * ivInvS2]], Max[ivHalf * Erfc[-Interval[b] * ivInvS2]]}]
];

(* Certify strip analyticity and upper bound M_a = int_{-Inf}^{Inf} |f(x +- i*a)| dx
   at a = 1/2 using native Wolfram CenteredInterval complex ball arithmetic! *)
certifyStripBounds[uIv_Interval, sqIv_Interval] := Module[
  {aStrip = 1/2, dx = 1/5, Lstrip = 16, uCI, sqCI, s2piCI, s2CI,
   mI2, mE2, mQ, mE1, j, xMid, zBox, zLine, uzBox, uzLine, phL, PhBox, PhL,
   wLine, ym},
  uCI = CenteredInterval[N[(Min[uIv] + Max[uIv])/2, 110], N[(Max[uIv] - Min[uIv])/2 + 10^-90, 110]];
  sqCI = CenteredInterval[N[(Min[sqIv] + Max[sqIv])/2, 110], N[(Max[sqIv] - Min[sqIv])/2 + 10^-90, 110]];
  s2piCI = CenteredInterval[N[1/Sqrt[2 Pi], 110], 10^-100];
  s2CI = CenteredInterval[N[1/Sqrt[2], 110], 10^-100];

  (* Analytic strip check for Qnew & E1: nearest pole of tanh(sq*z) is at |Im z| = Pi / (2*sq) > 0.9 > aStrip = 0.5! *)
  If[Max[sqIv] * aStrip >= Min[ivPi] / 2 - 1/10,
    Print["FAIL: tanh strip width unsafe!"]; Exit[1];
  ];
  (* Verify |Im(-u z / Sqrt[2])| = u * aStrip / Sqrt[2] <= 1/2! (1.15 * 0.5 / 1.414 = 0.407 < 0.5!) *)
  If[Max[uIv] * aStrip / Sqrt[2] >= 1/2,
    Print["FAIL: |Im w| >= 1/2 for analytic Re(Exp[w^2] Erfc[w]) > 0 theorem!"]; Exit[1];
  ];

  (* ANALYTIC PROOF for ALL x <= -13/10 (so Re(w) = -u*x/Sqrt[2] >= 1 and |Im w| <= 1/2):
     Re(Exp[w^2] Erfc[w]) = (2/Sqrt[Pi]) int_0^Inf exp(-t^2 - 2 xi t) cos(2 eta t) dt
       >= (2/Sqrt[Pi]) * (0.301 - 0.00367) / (2 xi) > 0.29 / (Sqrt[Pi] xi) > 0!
     Hence Phi(u z) != 0 for ALL x <= -13/10 and |Im z| <= 1/2!
     Moreover, on z = x +- i/2 with x <= -13/10 (xi = -u x / Sqrt[2] >= 1):
       |R(uz)| = |Sqrt[2/Pi] / (Exp[w^2] Erfc[w])| <= Sqrt[2] * xi / 0.29 = u |x| / 0.29 <= 5 |x|
       |log Phi(uz)| <= |w^2| + |log(1/2 Exp[w^2] Erfc[w])| + Pi <= u^2 x^2 + 5 |x| + 10
       |phi(x +- i/2)| = Exp[1/8] * phi(x) <= 2 * phi(x).
     Integrating over x <= -13/10:
       int_{-Inf}^{-13/10} 2*phi(x) * (25 x^2) dx <= 50 * 1 = 50 (generous upper bound for I2 left strip!)
       int_{-Inf}^{-13/10} 2*phi(x) * (2 x^2 + 5 |x| + 10) dx <= 30 (generous upper bound for E2 left strip!)
     And for Qnew & E1 on x <= -13/10: |Tanh(sq*(x+-i/2))|^2 <= 4, |Log(2 Cosh)| <= sq|x|+3 => integral <= 20! *)
  mI2 = 50; mE2 = 30; mQ = 20; mE1 = 20;

  (* CenteredInterval box scan on x in [-13/10, 16] (ZERO underflow, ZERO phase wrap!) *)
  Do[
    xMid = -13/10 + (j + 1/2) * dx;
    zBox = CenteredInterval[Complex[N[xMid, 50], 0], Complex[N[dx/2, 50], N[aStrip, 50]]];
    uzBox = uCI * zBox;
    PhBox = (1/2) * Erfc[-uzBox * s2CI];
    If[IntervalMemberQ[PhBox, 0],
      Do[
        zBox = CenteredInterval[Complex[N[xMid, 50], N[ym, 50]], Complex[N[dx/2, 50], N[1/8, 50]]];
        PhBox = (1/2) * Erfc[-(uCI * zBox) * s2CI];
        If[IntervalMemberQ[PhBox, 0], Print["FAIL: Phi(uz) box contains 0 at x=", xMid]; Exit[1];],
        {ym, {-3/8, -1/8, 1/8, 3/8}}
      ];
    ];
    zLine = CenteredInterval[Complex[N[xMid, 50], N[aStrip, 50]], Complex[N[dx/2, 50], 0]];
    uzLine = uCI * zLine;
    phL = Exp[-zLine^2 / 2] * s2piCI;
    PhL = (1/2) * Erfc[-uzLine * s2CI];
    mI2 += dx * Max[Interval[Abs[phL * (Exp[-uzLine^2 / 2] * s2piCI / PhL)^2]]];
    mE2 += dx * Max[Interval[Abs[phL * Log[PhL]]]];
    wLine = sqCI * zLine;
    mQ += dx * Max[Interval[Abs[phL * Tanh[wLine]^2]]];
    mE1 += dx * Max[Interval[Abs[phL * Log[2 * Cosh[wLine]]]]];
    , {j, 0, Round[(Lstrip + 13/10) / dx] - 1}
  ];
  <|"mI2" -> Ceiling[2 * (mI2 + 1)], "mE2" -> Ceiling[2 * (mE2 + 1)], "mQ" -> Ceiling[2 * (mQ + 1)], "mE1" -> Ceiling[2 * (mE1 + 1)]|>
];

(* Vectorized Poisson-Summation Trapezoidal evaluator at h = 1/50, L = 19 (phi(19) ~ 3e-79!) *)
evalGardnerPoisson[alphaIv_Interval, qIv_Interval, stripM_] := Module[
  {u, h = 1/50, L = 19, Npts, ks, xs, uxs, phs, Phs, Rs,
   denomP, phiL, LPlus, A1, A2,
   I2sum, E2sum, I2, E2, qhat, sq,
   ksP, xsP, wsP, phsP, Qsum, E1sum, Qn, E1, g, F,
   errI2, errE2, errQ, errE1, tI2, tE2, tQ, tE1},
  u = Sqrt[qIv / (1 - qIv)];
  denomP = Min[Exp[2 * ivPi * (1/2) / h] - 1]; (* > 1.65e68! *)
  errI2 = stripM["mI2"] / denomP;
  errE2 = stripM["mE2"] / denomP;
  errQ  = stripM["mQ"]  / denomP;
  errE1 = stripM["mE1"] / denomP;

  Npts = L * 50; (* 950 -> 1901 points on [-19, 19] *)
  ks = Range[-Npts, Npts];
  xs = toIv /@ (ks * h);
  phs = ivPhi /@ xs;
  uxs = (u * #) & /@ xs;
  Phs = ivPhiCDF /@ uxs;
  Rs = MapThread[ivPhi[#1] / #2 &, {uxs, Phs}];

  I2sum = toIv[h] * Total[MapThread[#1 * #2^2 &, {phs, Rs}]];
  E2sum = toIv[h] * Total[MapThread[#1 * Log[#2] &, {phs, Phs}]];

  (* Exact Mills-ratio truncation tails for |x| >= L (both integral AND discarded trap sum <= tail + h*f(L)!) *)
  phiL = ivPhi[toIv[L]];
  LPlus = toIv[L] + toIv[1/L];
  A1 = u + 1 / (u * L^2);
  (* Factor 2 safely covers both integral tail AND discrete sum tail h*sum_{|k|>Npts} f(kh) *)
  tI2 = 2 * Max[(2 / (ivPi * L) + A1^2 * LPlus) * phiL + toIv[h] * (A1 * L)^2 * phiL];
  A2 = ivHalf * u^2 + 3 * u / L + 3 / (u * L^3);
  tE2 = 2 * Max[(ivLog2 / L + A2 * LPlus) * phiL + toIv[h] * (A2 * L^2) * phiL];

  I2 = I2sum + Interval[{-errI2 - tI2, errI2 + tI2}];
  E2 = E2sum + Interval[{-errE2 - tE2, errE2 + tE2}];

  qhat = alphaIv / (1 - qIv) * I2;
  sq = Sqrt[qhat];

  (* Even integrands Qnew and E1: sum k = 0..Npts with weight 1/2 at k=0 and 2 on k >= 1! *)
  ksP = Range[0, Npts];
  xsP = toIv /@ (ksP * h);
  phsP = ivPhi /@ xsP;
  wsP = (sq * #) & /@ xsP;
  Qsum = toIv[h] * (phsP[[1]] * Tanh[wsP[[1]]]^2 + 2 * Total[MapThread[#1 * Tanh[#2]^2 &, {Rest[phsP], Rest[wsP]}]]);
  E1sum = toIv[h] * (phsP[[1]] * (wsP[[1]] + Log[1 + Exp[-2 * wsP[[1]]]]) +
                     2 * Total[MapThread[#1 * (#2 + Log[1 + Exp[-2 * #2]]) &, {Rest[phsP], Rest[wsP]}]]);

  tQ  = 2 * Max[(2 / L + 2 * h) * phiL];
  tE1 = 2 * Max[(2 * (sq + ivLog2 / L) + 2 * h * (sq * L + ivLog2)) * phiL];

  Qn = Qsum + Interval[{-errQ - tQ, errQ + tQ}];
  E1 = E1sum + Interval[{-errE1 - tE1, errE1 + tE1}];

  g = Qn - qIv;
  F = -ivHalf * qhat * (1 - qIv) + E1 + alphaIv * E2;
  <|"g" -> g, "F" -> F, "E2" -> E2, "qhat" -> qhat|>
];

(* Pre-certify strip bounds M_a once over a small box containing both LB and UB parameters! *)
qBig = Interval[{Min[toIv[5639/10000]], Max[toIv[5640/10000]]}];
uBig = Sqrt[qBig / (1 - qBig)];
sqBig = Interval[{N[160/100, 30], N[162/100, 30]}]; (* verify actual sq lies inside! *)
Print["Certifying strip analyticity & M_a bounds on |Im z| <= 1/2 via CenteredInterval..."];
stripM = certifyStripBounds[uBig, sqBig];
Print["  Certified strip bounds: ", stripM, " (elapsed=", N[AbsoluteTime[] - t0, 4], "s)"];

checkEp[label_, aRat_, qlRat_, qhRat_, wantPos_] := Module[
  {aIv = toIv[aRat], qlIv = toIv[qlRat], qhIv = toIv[qhRat], qIv, rLo, rHi, rIv, okLo, okHi, okF, pass},
  qIv = Interval[{Min[qlIv], Max[qhIv]}];
  rLo = evalGardnerPoisson[aIv, qlIv, stripM];
  rHi = evalGardnerPoisson[aIv, qhIv, stripM];
  rIv = evalGardnerPoisson[aIv, qIv, stripM];
  (* Confirm actual sqrt(qhat) inside sqBig! *)
  If[!(Min[Sqrt[rIv["qhat"]]] >= 160/100 && Max[Sqrt[rIv["qhat"]]] <= 162/100),
    Print["FAIL: sqrt(qhat) outside certified sqBig!"]; Exit[1];
  ];
  okLo = Min[rLo["g"]] > 0;
  okHi = Max[rHi["g"]] < 0;
  okF = If[wantPos, Min[rIv["F"]] > 0, Max[rIv["F"]] < 0];
  pass = okLo && okHi && okF;
  Print["[", label, "] pass=", pass,
        " g_lo=[", CForm[N[Min[rLo["g"]], 6]], ", ", CForm[N[Max[rLo["g"]], 6]], "]",
        " g_hi=[", CForm[N[Min[rHi["g"]], 6]], ", ", CForm[N[Max[rHi["g"]], 6]], "]",
        " F=[", CForm[N[Min[rIv["F"]], 8]], ", ", CForm[N[Max[rIv["F"]], 8]], "]"];
  <|"pass" -> pass, "ok_lo" -> okLo, "ok_hi" -> okHi, "ok_F" -> okF,
    "F_lo" -> ToString[CForm[N[Min[rIv["F"]], 16]]], "F_hi" -> ToString[CForm[N[Max[rIv["F"]], 16]]]|>
];

resLB = checkEp["MAIN_LB", alphaLB, qLlo, qLhi, True];
resUB = checkEp["MAIN_UB", alphaUB, qUlo, qUhi, False];
nc1 = checkEp["NC1_LB_at_alpha_ub", alphaUB, qUlo, qUhi, True];
nc2 = checkEp["NC2_UB_at_alpha_lb", alphaLB, qLlo, qLhi, False];

allOk = resLB["pass"] && resUB["pass"] && (!nc1["pass"]) && (!nc2["pass"]);
elapsed = AbsoluteTime[] - t0;
receipt = <|
  "engine" -> "Engine 3: WolframScript 15.0 (95-digit Interval[] + CenteredInterval[] Poisson-Summation Trapezoidal, a=1/2, h=1/50, L=19)",
  "status" -> If[allOk, "PASS", "FAIL"],
  "strip_bounds_M" -> stripM,
  "main_lb" -> resLB,
  "main_ub" -> resUB,
  "nc1_rejected" -> !nc1["pass"],
  "nc2_rejected" -> !nc2["pass"],
  "negative_controls_passed" -> If[!nc1["pass"] && !nc2["pass"], "2/2", "FAIL"],
  "wall_time_s" -> N[elapsed, 5]
|>;
Export[receiptPath, receipt, "RawJSON"];
Print["Engine 3 DONE: status=", receipt["status"], " elapsed=", N[elapsed, 5], "s"];
If[!allOk, Exit[1]];
