# Wave-18H Harvest Report: Kuramoto Synchronization, Maxwell Three-Charges, Nakamoto 2.0, Euler's Disk, Mathematicians & OpenAI ATG Registry Sync

> **Wave:** `Wave-18H` | **Completed:** `2026-12-17T14:28:17Z`  
> **Target Graph:** Local Private Black-Hole Math Graph (`bolt://127.0.0.1:7687`, Memgraph via WSL `Ubuntu-20.04` native `pymgclient`; zero Neo4j per `PLAN-INV-02`)  
> **Master Corpus Anchor:** `CORPUS-W18H-KURAMOTO-MAXWELL-HARVEST-20261217`  
> **Artifacts:** [`kuramoto_maxwell_dataset.json`](outputs/wave18_20261216/kuramoto_maxwell_harvest/kuramoto_maxwell_dataset.json) | [`ingest_kuramoto_maxwell_memgraph.py`](outputs/wave18_20261216/kuramoto_maxwell_harvest/ingest_kuramoto_maxwell_memgraph.py) | [`memgraph_receipt.json`](outputs/wave18_20261216/kuramoto_maxwell_harvest/memgraph_receipt.json)

---

## 1. Executive Summary & Memgraph Telemetry

All **19 user-requested papers and Lean 4 repositories**, **8 directly cited bridge papers**, **23 distinct mathematicians** (verified via OpenAlex, ORCID, and GitHub), **174 homonym-filtered & deduplicated related works**, and **18 extracted theorem/threshold milestones** have been verified live from primary APIs (`literature-search-arxiv`, `literature-search-openalex`, `pubmed-database`, Crossref, GitHub REST API) and idempotently ingested into Memgraph. All **4 OpenAI Arithmetic Tensor Geometry (ATG)** manuscripts were verified in Memgraph, enriched with live GitHub PDF links and internal citation edges, and synced into [`INGESTED_SOURCES_REGISTRY.md`](docs/INGESTED_SOURCES_REGISTRY.md) and [`ingested_sources_registry.jsonl`](docs/ingested_sources_registry.jsonl).

| Metric | Before Wave-18H | After Wave-18H | Delta |
| :--- | ---: | ---: | ---: |
| **Memgraph Total Nodes** | `1,230,614` | `1,230,857` | **`+243`** |
| **Memgraph Total Edges** | `2,907,086` | `2,907,678` | **`+592`** |
| **Missing Semantic Edge Targets** | — | **`0`** | `0` |
| **Memgraph `CREATE SNAPSHOT;`** | — | **Confirmed (`true`)** | `91.54s` elapsed |
| **Master Registry Registered Sources** | `538` | **`562`** | **`+24`** (`+4` ATG + `+19` primary + `+1` Wave-18H corpus) |

**Wave-18H Nodes by Label (`+243`):** `ResearchPaper` (188), `Researcher` (23), `InformalTheorem` (13), `GitHubRepo` (13), `FormalizedTheorem` (5), `Corpus` (1).  
**Wave-18H Edges by Type (`+592`):** `IN_CORPUS` (242), `AUTHORED` (224), `RELATES_TO` (34), `IMPROVES_BOUND` (29), `CITES` (29), `PROVES` (19), `FORMALIZES` (7), `ATTACKS_PROBLEM` (5), `REFUTES` (3).

---

## 2. Complete Timeline of Kuramoto Critical Connectivity ($\mu_c, \mu_g$) (2006–Dec 2026)

For a finite simple graph $G = (V, E)$ on $n$ vertices with homogeneous Kuramoto energy $E_G(\theta) = \sum_{\{u,v\} \in E} (1 - \cos(\theta_u - \theta_v))$, let $\mu_c$ be the static critical connectivity above which every local minimum is fully synchronized, and $\mu_g$ the dynamical critical connectivity above which Lebesgue-almost every initial condition converges to full synchrony ($\mu_c \le \mu_g$).

### 2.1 Lower-Bound Progression (Dense Networks That Resist Synchrony)

| Year | Source | Lower Bound | Construction / Proof Mechanism | Epistemic Tier (`MATH-INV-01`) |
| :---: | :--- | :---: | :--- | :--- |
| 2006 | **Wiley, Strogatz, Girvan** (*Chaos* 16, 015103; `DOI:10.1063/1.2165594`, `PMID:16599769`) | $\approx 0.6809$ ($k/n \approx 0.34$) | Sync-basin problem posed; $k$-nearest-neighbor rings admit stable $q$-twisted states below $k/n \approx 0.34$ | Tier 2 (Peer-Reviewed Journal) |
| 2015 | **Canale & Monzón** (*Chaos* 25, 023106; `PMID:25725642`) | $15/22 \approx 0.681818$ | Infinite regular graph family + exotic equilibria of Harary graphs | Tier 2 (Peer-Reviewed Journal) |
| 2020 | **Townsend, Stillman, Strogatz** (*Chaos* 30, 083142; `arXiv:1906.10627v4`) | $0.6828$ | Circulant networks; identified razor's-edge 4-cluster square state and conjectured $\mu_c = 3/4$ | Tier 2 (Peer-Reviewed Journal) |
| 2021 | **Yoneda, Tatsukawa, Teramae** (*Chaos* 31, 063124; `PMID:34241310`) | $0.6838$ | Systematic integer programming over twisted states on all circulant graphs | Tier 2 (Peer-Reviewed Journal) |
| 2022 | **Eduardo A. Canale** (`arXiv:2209.06362v3`) | $11/16 = 0.6875$ | Weighted-to-unweighted reduction; eight-cluster networks; proved Taylor's (2015) NP-hardness conjecture | Tier 2 (arXiv Preprint) |
| Oct 2026 | **Kevin P. O'Keeffe** (`arXiv:2610.21271v2`) | $\mu_0 = 0.69290770636958636\ldots$ | Seven-cluster ($S_7$) split of 4-cluster square state + rigorous interval-arithmetic stability proof; degree-8 algebraic number | Tier 2 (Computer-Assisted Preprint) |

### 2.2 Upper-Bound Progression & Exact Closure ($\mu_c = \mu_g = \mu_0$)

| Date | Source | Upper Bound | Proof Mechanism & Verification Stack | Epistemic Tier (`MATH-INV-01`) |
| :---: | :--- | :---: | :--- | :--- |
| 2012 | **Richard Taylor** (*J. Phys. A* 45, 055102; `arXiv:1109.4451v2`) | $0.9395$ | First deterministic upper bound; proved Verwoerd–Mason (2007) complete-graph conjecture | Tier 2 (Peer-Reviewed Journal) |
| 2019 | **Ling, Xu, Bandeira** (*SIAM J. Optim.* 29; `arXiv:1809.11083v2`) | $0.7929$ | Nonconvex Burer–Monteiro torus optimization landscape + Erdős–Rényi random graphs | Tier 2 (Peer-Reviewed Journal) |
| 2020 | **Lu & Steinerberger** (*Nonlinearity* 33; `arXiv:1911.12336v2`) | $0.7889$ | Refined second-order Kuramoto energy landscape inequality | Tier 2 (Peer-Reviewed Journal) |
| 2021 | **Kassabov, Strogatz, Townsend** (*Chaos* 31, 073135; `arXiv:2105.11406v1`) | $3/4 = 0.75$ | Amplification test functions; proved $3/4$ is the sharp limit of purely linear stability analysis | Tier 2 (Peer-Reviewed Journal) |
| Aug 2026 | **Saba Lepsveridze & Sam Zhang** (`arXiv:2608.20010v1`) | $3/4 - \eta$ ($\eta > 0$) | Broke the $3/4$ barrier; refuted conjecture of Townsend–Stillman–Strogatz (2020) & Bandeira–Kireeva–Maillard–Rödder (`arXiv:2504.20539`) | Tier 2 (arXiv Preprint) |
| Nov 30, 2026 | **Kevin P. O'Keeffe** (`arXiv:2611.40684v1`) | $\mu_c \le 0.717$ | First explicit bound below $3/4$: exact rational far certificates + near trial rotation + cubic square-state analysis | Tier 2 (Computer-Assisted Preprint) |
| Dec 1, 2026 | **Kevin P. O'Keeffe** (`arXiv:2612.02130v1`) | $\mu_g \le 0.717$ | Dynamical almost-global sync via product-cubic $x_1 x_2 x_3$ center flow around degenerate square saddles | Tier 2 (arXiv Preprint) |
| Dec 8, 2026 | **Ivan Bešević** ([`ivan-fr/kuramoto-sync-0702`](https://github.com/ivan-fr/kuramoto-sync-0702), `a96deb6fe6c2`, Zenodo `10.5281/zenodo.24942826`, HexagonMath `2612.00700`) | $\mu_c \le \mu_g \le 0.702$ | **Lean 4.36.0 pure kernel** (`54 .lean`, 20 audited theorems, `decide +kernel`, axioms `[propext, Classical.choice, Quot.sound]`): 69 Far Farkas leaves (`sp8_H9`) + 146,771 Near boxes; identified exact $7/10$ spectral-gap wall ($G_{10k}$) | **Tier 1** (Static) / **Tier 2** (Dynamical mod Łojasiewicz 1963 & Fenichel 1971) |
| Dec 8, 2026 | **Ivan Bešević** ([`ivan-fr/kuramoto-sync-0699`](https://github.com/ivan-fr/kuramoto-sync-0699), `902b66879bb9`, Zenodo `10.5281/zenodo.24972275`, HexagonMath `2612.00800`) | $\mu_c \le \mu_g \le 0.699$ | **Lean 4.36.0 pure kernel** (`97 .lean`, 18 audited theorems) + stdlib-only Python `fractions.Fraction` verifier: 141 Far leaves (`sp7_H9_allloc`) + 407,947 Near boxes + $d\in\{3,4,5\}$ disconnected-corner quadric-cubic engine valid down to $11/16$ | **Tier 1** (Static) / **Tier 2** (Dynamical mod Łojasiewicz 1963 & Fenichel 1971) |
| Dec 13–16, 2026 | **Ting-Chun Huang** ([`tch-netizen/kuramoto-critical-connectivity`](https://github.com/tch-netizen/kuramoto-critical-connectivity), `d7c3d4170e3d`, directed OpenAI Codex; crediting independent proof by O'Keeffe) | **EXACT:** $\mu_c = \mu_g = \mu_0 = 0.69290770636958636\ldots$ | **Lean 4.19.0 + Mathlib `c44e0c8`** (`1,501 .lean` files, `1,439` static modules): `criticalConnectivity_eq` uses strictly `[propext, Classical.choice, Quot.sound]`; dynamical proof extends to $\mu_0$ itself conditional on Łojasiewicz + Kurdyka–Mostowski–Parusiński (Annals 2000) hypotheses in `dynamics/lean/CitedTheorems.lean`. *Caveat:* Comparator does not support Lean 4.19.0 (textual header check via `scripts/integrity.py`). | **Tier 1** (Unconditional Static Exactness in Lean 4.19.0, pending Comparator/4.36 port) / **Tier 2** (Dynamical mod Łojasiewicz+KMP) |

**Exact Degree-8 Minimal Polynomial of $\mu_0$** (verified from `lean/CandidatePolynomial.lean` in `tch-netizen/kuramoto-critical-connectivity`):
$$312976\,x^8 - 1211776\,x^7 + 2547752\,x^6 - 3537088\,x^5 + 3260545\,x^4 - 1949592\,x^3 + 724012\,x^2 - 151504\,x + 13636 = 0,$$
with $\mu_0 = \frac{4 + 2q}{7 + q} \in \left(\frac{6929077063}{10^{10}}, \frac{6929077064}{10^{10}}\right) \approx 0.69290770636958636\ldots$.

---

## 3. Maxwell's Conjecture ($N_{\max} = 4$), Nakamoto 2.0 & Euler's Disk

### 3.1 Maxwell's Conjecture for Three Positive Point Charges (`ivan-fr/maxwell-three-charges-proof`)
- **Commit:** `cfc01e4088a1` (`2026-12-13`, MIT License; Zenodo [`10.5281/zenodo.25069237`](https://doi.org/10.5281/zenodo.25069237), HexagonMath `2612.01132`).
- **Theorem (`Maxwell3.maxwell3_equilibrium_count_le_4`):** For any 3 non-collinear positive point charges in $\mathbb{R}^3$, $V(x) = \sum_{i=1}^3 q_i/\|x - p_i\|$ has **at most 4 equilibrium points** (degenerate or non-degenerate), sharpening Gabrielov–Novikov–Novikov–Shapiro (`arXiv:2607.28785`, $12 \to 6$) and independently machine-certifying Shiva Kintali's Aug 2026 analytical bound via circumcircle blow-up, universal 3-cusped concave deltoid caustic strata (`2/3/2/4`), and the Mixed-Sign Vertex-Exterior Theorem ($\det H_{2D} < 0$).
- **Triple Verification Stack:**
  1. **Lean 4.36.0 pure kernel** (`7 .lean` files, **zero Mathlib**, 18 audited theorems, standard axioms only).
  2. **Standalone C99 outward-rounded 4D interval verifier** (`c/verify_maxwell3.c`, `31,537,432` boxes, `0` failed in `34.35s` on 10 cores).
  3. **Julia 1.11 + FLINT-Arb ball arithmetic** (`julia/verify_maxwell3_arb.jl`, 16 CI shards, `0` failed).
- **Context with General Counterexample:** Ingested alongside Arathoon–Ball–Kvalheim (`arXiv:2607.27197`, *The Maxwell Conjecture is False*: 5 positive charges with $\ge 24 > (5-1)^2 = 16$ non-degenerate critical points) and Ivan Bešević's signed lower bound (`Zenodo:10.5281/zenodo.24588867`, $M(n) \ge (3/4 - o(1)) n^2$).

### 3.2 Hardening Nakamoto Consensus (`ivan-fr/nakamoto-whitepaper-2-lean4`)
- **Commit:** `7c5ed3fa9ab8` (`2026-12-14`, MIT License).
- **Verification Stack:** **Pure-kernel Lean 4.36.0** (`13 .lean` files, **zero Mathlib, zero external dependencies**, **85 audited theorems** in `CheckAxioms.lean`) + Python 80-digit `mpmath.iv` + Julia 256-bit `FLINT-Arb` + SHA-256 mutation tests (**Tier 1**).
- **Core Results:** Proves Satoshi Section 11's Poisson formula strictly underestimates all `8/8` rows under `NB_tie` (and `5/8` under Rosenfeld strict overtaking); proves all `48` zero-delay confirmation thresholds ($\varepsilon \in \{10^{-3}, 10^{-6}, 10^{-9}\}$) are unique global minima over $z \in \mathbb{N}$; certifies `240` bounded-delay thresholds across `40` jumper-renewal regimes; certifies `17/17` infinite-state Bellman upper bounds (exact zero-gap honest optimality at `4/17` regimes); localizes the $\gamma = 0$ selfish-mining threshold to $\alpha^*(0) \in [0.32939, 0.33000)$ with strongly connected `73`-state (`1/3, 0`) and `150`-state (`33/100, 0`) Markov witnesses; certifies `6/6` two-pool 39-state Nash games; and proves Upgrade 6A/6B bounds plus an explicit epoch-boundary withholding counterexample.

### 3.3 Euler's Disk & Its Finite-Time Singularity (`Moffatt 2000`)
- **Source:** H. K. Moffatt, *Euler's disk and its finite-time singularity*, *Nature* **404**(6780), 833–834 (2000-04-20), `DOI:10.1038/35009017`, `PMID:10786779`, OpenAlex `W2043385642` (134 citations).
- **Result & Graph Integration:** Derives the viscous air-layer lubrication scaling $\alpha(t) \sim (t_0 - t)^{1/3}$ and precession divergence $\Omega(t) \sim (t_0 - t)^{-1/6}$ as $t \to t_0^-$ (**Tier 2** asymptotic physical model). Wired in Memgraph to Moffatt's reply *Numismatic gyrations* (*Nature* 2000, `W1654946825`), Moffatt's topological Euler-flow / vortex-knottedness landmarks (`W2012393256`, `W2009264854`), and the existing Euler/Navier-Stokes singularity cluster (`PAPER-ARXIV-2611.26772`, `CORPUS-OPENAI-NAVIER-STOKES-EULER`, `MILLENNIUM-06`).

---

## 4. All 23 Mathematicians & Related Works Harvested (OpenAlex + arXiv + GitHub)

After manual homonym auditing (excluding unrelated OpenAlex homonyms in Richard Taylor's profile, Jianfeng Lu's corrosion paper `W2621050259`, and off-domain engineering papers `W2335402858`, `W2285104643`, `W2281709997`), we ingested **23 verified `Researcher` profiles**, **8 cited bridge papers**, and **174 deduplicated related works** (`125` OpenAlex + `41` arXiv + `8` GitHub Lean 4 repos):

| Mathematician | OpenAlex / GitHub ID | Affiliation(s) | OpenAlex Cites / h-index | Harvested Related Works |
| :--- | :--- | :--- | :---: | :---: |
| **Steven H. Strogatz** | `A5029418921` | Cornell University | 110,244 / 87 | 8 |
| **Michelle Girvan** | `A5017906200` | U. Maryland / Santa Fe Institute | 42,156 / 35 | 8 |
| **Henry Keith Moffatt** | `A5063919952` | University of Cambridge | 15,645 / 50 | 8 |
| **Jianfeng Lu** | `A5061472917` | Duke University | 13,667 / 54 | 15 |
| **Afonso S. Bandeira** | `A5025529136` | ETH Zurich | 7,587 / 43 | 14 |
| **Stefan Steinerberger** | `A5054778975` | University of Washington | 5,118 / 29 | 16 |
| **Alex Townsend** | `A5003110773` | Cornell University | 4,275 / 36 | 13 |
| **Kevin P. O'Keeffe** | `A5035136886` | MIT / Starling Research Institute | 2,448 / 22 | 8 |
| **Michael Stillman** | `A5103218095` | Cornell University | 1,780 / 18 | 7 |
| **Jun-nosuke Teramae** | `A5030187397` | Kyoto University | 1,468 / 17 | 8 |
| **Shuyang Ling** | `A5047770219` | NYU Shanghai | 1,369 / 18 | 13 |
| **Martin Kassabov** | `A5027770198` | Cornell University | 1,221 / 21 | 10 |
| **Daniel A. Wiley** | `A5063929036` | U. Maryland / Cornell | 1,066 / 3 | 2 |
| **Pablo Monzón** | `A5012087722` | Univ. de la República (Uruguay) | 526 / 12 | 6 |
| **Eduardo A. Canale** | `A5085419342` | Univ. de la República (Uruguay) | 401 / 11 | 12 |
| **Richard Taylor** | `A5103127235`* | DSTG Australia (*homonyms filtered) | — | 1 |
| **Ruitu Xu** | `A5022885148` | New York University | 102 / 2 | 1 |
| **Tsuyoshi Tatsukawa** | `A5026854733` | Kyoto University | 57 / 3 | 3 |
| **Ryosuke Yoneda** | `A5062728162` | Kyoto University | 49 / 3 | 6 |
| **Saba Lepsveridze** | `A5093402664` | MIT | 19 / 3 | 7 |
| **Sam Zhang** | `A5147743551` | MIT | 6 / 1 | 0 (primary only) |
| **Ivan Bešević** | `A5019741223` / `ivan-fr` (`ORCID:0009-0004-4124-4165`) | Independent Researcher (Paris) | 5 / — (93 OA works, 155 repos) | 7 (curated Lean 4 repos + signed Maxwell bridge) |
| **Ting-Chun Huang** | `tch-netizen` | Independent / GitHub | — | 1 (`hk-freezing-time-exponent`) |

---

## 5. OpenAI Arithmetic Tensor Geometry (ATG) Registry & Graph Sync

All **4** OpenAI ATG manuscripts were verified as already present in Memgraph (`OpenAIManuscript`), enriched with their exact verified `openai/math` GitHub PDF URLs, wired with internal `CITES` edges and `ATTACKS_PROBLEM -> TEORTH-OPT-15A`, and added to both [`INGESTED_SOURCES_REGISTRY.md`](docs/INGESTED_SOURCES_REGISTRY.md) (Section 4) and [`ingested_sources_registry.jsonl`](docs/ingested_sources_registry.jsonl):

1. `SRC-W18H-OPENAI-ATG-EUCLIDEAN-NOV24` $\leftrightarrow$ `OAI-MS-Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026` (Family 379, Nov 24, 2026, `862 KB` PDF)
2. `SRC-W18H-OPENAI-ATG-DEC11` $\leftrightarrow$ `OAI-MS-Arithmetic-tensor-geometry-December-11-2026` (Family 382, Dec 11, 2026, `1.11 MB` PDF)
3. `SRC-W18H-OPENAI-ATG-ADELIC-HODGE-DEC11` $\leftrightarrow$ `OAI-MS-Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026` (Family 382, Dec 11, 2026, `2.12 MB` PDF)
4. `SRC-W18H-OPENAI-ATG-SIMULTANEOUS-DEC14` $\leftrightarrow$ `OAI-MS-Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026` (Family 385, Dec 14, 2026, `1.30 MB` PDF)

---

## 6. Research Opportunity Cross-Check (`teorth/optimizationproblems` & `lefttosolve`)

We audited all **137** `TEORTH-OPT-*` constants and **69,938** `OpenProblem` nodes (`62,802` `LeftToSolveProblem` + `7,136` canonical) in Memgraph. Honest findings:

1. **HIGH-PRIORITY OPEN TARGET — Maxwell's Conjecture Polynomial Bound (`lefttosolve` `OPEN`):**
   - **`LTS-Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound`** (*"Is the number of isolated critical points of $n$ point charges bounded by a polynomial in $n$?"*) is **genuinely OPEN** in `lefttosolve`! After Arathoon–Ball–Kvalheim (`arXiv:2607.27197`) disproved the quadratic $(n-1)^2$ bound at $n = 5$ ($\ge 24 > 16$, scaling $\ge 10n$ positive) and Bešević pushed signed configurations to $\ge (3/4 - o(1)) n^2$, the best known upper bound remains exponential/tower-type (Gabrielov–Novikov–Shapiro).
   - **Smallest Open Fixed-$n$ Case:** **$n = 4$ positive point charges ($N_{\max}(4)$ vs $(4-1)^2 = 9$)** and **arbitrary-sign $n = 3$ charges** remain strictly open (`n = 2` is $1$, `n = 3` positive is now closed at $4$, `n = 5` is $\ge 24 > 16$). Finding a $4$-charge counterexample with $> 9$ equilibria or proving $N_{\max}(4)$ via 3D/4D interval + algebraic blow-up certification is a clean, uncontested research target!
2. **Kuramoto Synchronization — No Direct `teorth` Entry, Exact $\mu_c$ Closed, Real Open Sub-Problems Remain:**
   - None of the 137 `TEORTH-OPT-*` constants currently tracks Kuramoto $\mu_c/\mu_g$, and exact static/dynamical closure $\mu_c = \mu_g = \mu_0$ has just been claimed in Lean 4.19.0 (`tch-netizen/kuramoto-critical-connectivity`) and independently by O'Keeffe.
   - **Remaining Open Kuramoto Bridges:**
     - **Unconditional Lean 4 dynamical certification:** Both `ivan-fr/kuramoto-sync-0699` and `tch-netizen/kuramoto-critical-connectivity` assume external analytic gradient-flow hypotheses (Łojasiewicz 1963 + Fenichel 1971 / Kurdyka–Mostowski–Parusiński 2000), and `tch-netizen` lacks Lean `Comparator` verification (pinned on Lean 4.19.0). Formalizing Łojasiewicz/KMP or porting `Round12Exact` to Lean 4.36+ Comparator is an actionable formalization contribution.
     - **Sparse globally synchronizing graphs (`Townsend–Stillman–Strogatz 2020`):** Ruling out all non-sync attractors on $n$-rings plus $O(n\log_2 n)$ edges remains open for all $n > 8$.
     - **5 Active `lefttosolve` Kuramoto Problems:** `LTS-arxiv-2504.01151` (Random Geometric Graphs on $S^2$, `OPEN_STATEMENT_FLAGGED`), `LTS-arxiv-2309.01893` (quaternionic Kuramoto), `LTS-arxiv-2001.11011` (subcritical bifurcations), `LTS-arxiv-2306.06532` (multiplex Kuramoto), and `LTS-mo-69752` (`LEAN_PROOF_UNREVIEWED`).
3. **High-Value `teorth/optimizationproblems` Bridges Uncovered via Harvested Mathematicians:**
   - **`TEORTH-OPT-1C`** (Barnard–Steinerberger autocorrelation constant $C_{1c}$) $\leftrightarrow$ **Stefan Steinerberger** (`AUTH-W18H-STEFAN-STEINERBERGER`).
   - **`TEORTH-OPT-10A`** (Real Grothendieck constant $K_G^{\mathbb{R}}$) $\leftrightarrow$ **`ivan-fr/grothendieck-kg3-lean4`** ($1.438842579 \le K_G(3) \le 1.447581355$) & **Afonso S. Bandeira**.
   - **`TEORTH-OPT-35A`** (Gradient Descent Exponent $C_{35a}$) $\leftrightarrow$ **`ivan-fr/nonconvex-hb-pep-lean4`** & **Shuyang Ling** (`arXiv:2611.06713`).
   - **`TEORTH-OPT-23A`** (Hadamard Conjecture) $\leftrightarrow$ **`ivan-fr/hadamard-maxdet-records-lean4`**.
   - **`TEORTH-OPT-15A`** (Matrix Multiplication Exponent $\omega$) $\leftrightarrow$ OpenAI ATG foundation paper `OAI-MS-Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026`.

---

## 7. Data Provenance & Science Skill Attribution

This report was produced using the `literature-search-arxiv`, `literature-search-openalex`, and `pubmed-database` skills (license notices recorded in [`.licenses/`](.licenses/)). Please consult the respective API Terms of Use ([arXiv](https://info.arxiv.org/help/api/index.html), [OpenAlex](https://help.openalex.org/), [NCBI/PubMed](https://pubmed.ncbi.nlm.nih.gov/disclaimer/)) and individual paper licenses before redistribution.

**All 19 Primary Source URLs + 8 Bridge Paper URLs Used:**
- https://pubs.aip.org/aip/cha/article-abstract/16/1/015103/321873/The-size-of-the-sync-basin?redirectedFrom=fulltext (`DOI:10.1063/1.2165594`, `PMID:16599769`)
- https://pubmed.ncbi.nlm.nih.gov/25725642/ (`DOI:10.1063/1.4907952`)
- https://arxiv.org/abs/1906.10627 (`DOI:10.1063/5.0018322`)
- https://pubmed.ncbi.nlm.nih.gov/34241310/ (`DOI:10.1063/5.0054271`)
- https://arxiv.org/abs/2209.06362
- https://arxiv.org/abs/2610.21271
- https://arxiv.org/abs/1109.4451 (`DOI:10.1088/1751-8113/45/5/055102`)
- https://arxiv.org/abs/1809.11083 (`DOI:10.1137/18M1217644`)
- https://arxiv.org/abs/1911.12336 (`DOI:10.1088/1361-6544/ab9baa`)
- https://arxiv.org/abs/2105.11406 (`DOI:10.1063/5.0057659`)
- https://arxiv.org/abs/2608.20010
- https://arxiv.org/abs/2611.40684
- https://arxiv.org/abs/2612.02130
- https://github.com/ivan-fr/kuramoto-sync-0702
- https://github.com/ivan-fr/kuramoto-sync-0699
- https://github.com/tch-netizen/kuramoto-critical-connectivity
- https://github.com/ivan-fr/maxwell-three-charges-proof
- https://github.com/ivan-fr/nakamoto-whitepaper-2-lean4
- https://www.nature.com/articles/35009017 (`DOI:10.1038/35009017`, `PMID:10786779`)
- Bridge papers: https://arxiv.org/abs/2607.27197 | https://arxiv.org/abs/2607.28785 | https://arxiv.org/abs/2504.20539 | https://arxiv.org/abs/2210.12788 | https://arxiv.org/abs/2203.03152 | https://doi.org/10.1137/23m1559270 | https://doi.org/10.1038/35046211 | https://doi.org/10.5281/zenodo.24588867
