# Wave-18K Black-Hole Math Graph Ingestion Report
## Eric W. Weisstein's *CRC Concise Encyclopedia of Mathematics* — Master Mathematical Constants Index (`c609.htm`, 134 Constants) + Steven R. Finch & Simon Plouffe Corpora

- **Ingested UTC:** `2026-12-17T17:34:11Z`
- **Memgraph Endpoint:** `bolt://127.0.0.1:7687` (`wsl python3` + native `mgclient`; **ZERO Neo4j**)
- **Snapshot:** `CREATE SNAPSHOT;` succeeded (`snapshot_created: true`)
- **Missing Endpoints:** **`0`** (`missing_edges_count: 0`)
- **Scripts & Machine Artifacts:**
  - Polite Crawler: [`scripts/crawl_crcmath_c609_constants.py`](scripts/crawl_crcmath_c609_constants.py)
  - Idempotent Ingester: [`private_ingest_scripts/wave18k_crcmath_c609.py`](private_ingest_scripts/wave18k_crcmath_c609.py)
  - Crawled Corpus JSON: [`crcmath_c609_constants_corpus.json`](outputs/wave18_20261216/blackhole_dec2026_expansion/crcmath_c609_constants_corpus.json)
  - Machine Receipt JSON: [`wave18k_crcmath_c609_receipt.json`](outputs/wave18_20261216/blackhole_dec2026_expansion/wave18k_crcmath_c609_receipt.json)
  - Cold-Tier Mutation Journal: [`wave18k_graph_mutations.jsonl`](outputs/wave18_20261216/blackhole_dec2026_expansion/wave18k_graph_mutations.jsonl) (`1,069` entries)
  - Master Registry Updated: [`docs/INGESTED_SOURCES_REGISTRY.md`](docs/INGESTED_SOURCES_REGISTRY.md) & [`docs/ingested_sources_registry.jsonl`](docs/ingested_sources_registry.jsonl)

---

## 1. Exact Memgraph Before / After Delta & Crawl Metrics

| Metric | Before (Post-Wave-18J) | After (Post-Wave-18K) | Exact Delta |
| :--- | :---: | :---: | :---: |
| **Live Memgraph Vertices (`V`)** | `1,231,320` | **`1,231,535`** | **`+215`** |
| **Live Memgraph Edges (`E`)** | `2,909,054` | **`2,909,908`** | **`+854`** |
| **Registered Sources** | `622` | **`625`** | **`+3`** |
| **Missing Edge Endpoints** | — | **`0`** | **`0` misses** |

### Crawl & Parsing Summary (`https://archive.lib.msu.edu/crcmath/math/math/c/c609.htm`)
- **Pages Fetched:** **`134 / 134`** linked constant `.htm` pages + **`1 / 1`** master index `c609.htm` (**100.0% HTTP 200**, `0` failures; raw HTML cached under `raw_cache/crcmath_c609/`).
- **LaTeX Formula Recovery:** Untruncated inline & display LaTeX extracted from `<!-- MATH ... -->` comments and `<IMG ALT="...">` attributes.
- **Numerical Values Extracted:** **`98 / 134`** entries with numerical approximations/bounds.
- **Open-Problem / Irrationality / Bound Notes Extracted:** **`40 / 134`** entries.
- **Internal Cross-Links Among the 134 Constants:** **`96`** directed `RELATED_CONSTANT` edges (`54` explicit `See also` + `42` prose links).
- **Bibliographic Citations Extracted:** **`656`** total references across the 134 entries:
  - **Steven R. Finch (*Favorite Mathematical Constants / Mathematical Constants*):** **`73`** citing constants (**`47`** with explicit *"detailed on-line essay by S. Finch was the starting point for this entry"* banners).
  - **Simon Plouffe (*Plouffe's Inverter / ISC / Computation Records*):** **`27`** citing constants.
  - **François Le Lionnais (*Les nombres remarquables*, 1983):** **`31`** citing constants.
  - **G. H. Hardy & E. M. Wright (*Introduction to the Theory of Numbers*):** **`3`** explicit citations + `6` canonical constant bridges.

### Graph Schema Breakdown (Wave-18K Additions)
- **Net New Nodes (`+215`):**
  - `3` `:Source:Corpus` nodes (`CORPUS-W18K-CRCMATH-C609`, `CORPUS-W18K-FINCH-MATH-CONSTANTS`, `CORPUS-W18K-PLOUFFE-INVERTER`)
  - `1` `:WebPage:Source` node (`PAGE-W18K-CRCMATH-C609-INDEX` for `c609.htm`)
  - `134` `:MathematicalConstant:Concept` nodes (`CONST-CRC-<CODE>`, indexed on `:MathematicalConstant(id)` and `:Concept(id)`)
  - `31` `:ResearchPaper:Paper` nodes (canonical reference compendia & landmark primary papers)
  - `46` `:Mathematician` nodes (reusing existing Wave-18I `RES-HSA-ANDREY-N-KOLMOGOROV` & `RES-HSA-SERGEI-L-SOBOLEV` without duplication)
- **Net New Edges (`+854`):**
  - `227` `CITES` (constants/index -> Finch, Plouffe, and 31 primary papers)
  - `212` `IN_CORPUS`
  - `102` `OPEN_PROBLEM_LINK` (`lefttosolve`, `FormalConjectures`, `Erdős`, `Wikipedia`, `Wolfram`, `Landau`, `Millennium`)
  - `96` `RELATED_CONSTANT` (internal cross-links among the 134 CRC constants)
  - `94` `BRIDGES_TO` (`teorth/optimizationproblems`, `RHConditionalTheorem`, `RHTransferBridge`, `OpenAIManuscript`, `MathConceptNode`, `Corpus`, `MathematicalMonograph`, `OEISSequence`)
  - `62` `NAMED_AFTER`
  - `37` `AUTHORED`
  - `24` `SAME_CONSTANT_AS` (exact constant identities to `TEORTH-OPT-*` and canonical open-problem anchors)

---

## 2. Top 10 Newly Exposed Research, Constant-Tightening & Lean-4 Proof Opportunities

Bridging the previously unindexed CRC constants (58 baseline missing; 63 strictly absent from `OpenProblem`/`FormalConjecture`/`OEISSequence`/`CanonicalConcept` title scans prior to Wave-18K) into `teorth/optimizationproblems` (`C_1a..C_103a`), `lefttosolve`, `FormalConjectures`, `Erdős`, and the RH/GRH/Zeta cluster immediately exposes ten high-value research and formalization targets:

1. **Gauss–Kuzmin–Wirsing Constant (`CONST-CRC-G060`) $\longleftrightarrow$ `TEORTH-OPT-83A` (`C_83a: The Wirsing Constant`)**
   - *Newly Bridged Identity:* Previously missed by name mismatch (`Gauss-Kuzmin-Wirsing` vs `The Wirsing Constant`). Now linked via `SAME_CONSTANT_AS` to `TEORTH-OPT-83A` ($\lvert\lambda_2\rvert \approx 0.3036630028987326586\ldots$, Dec 2026 SOTA $\pm 10^{-175}$).
   - *Opportunity:* Formalize the Gauss transfer operator $\mathcal{L}f(x) = \sum_{k=1}^\infty (x+k)^{-2} f(1/(x+k))$ and certified spectral enclosure of $\lambda_2$ in Lean 4 (via Hardy-space truncation + validated interval arithmetic), directly linking to `TEORTH-OPT-58A` (Zaremba) and `CONST-CRC-K059` (Khintchine).

2. **Landau–Kolmogorov Constants (`CONST-CRC-L072`) $\longleftrightarrow$ `RES-HSA-ANDREY-N-KOLMOGOROV` & `TEORTH-OPT-16A`**
   - *Status:* On the half-line $(0,\infty)$ (Schoenberg 1973), exact closed forms for $C(n,k)$ in $\|f^{(k)}\|_\infty \le C(n,k)\|f\|_\infty^{1-k/n}\|f^{(n)}\|_\infty^{k/n}$ remain open for general $(n,k)$ beyond small orders ($C(2,1)=2$, $C(3,1)\approx 2.97963$, $C(4,2)\approx 4.288$).
   - *Opportunity:* Prime candidate for a new `teorth/optimizationproblems` entry + SOS/B-spline convex optimization upper/lower-bound tightening in Julia/Certifying LP and Lean 4 formalization of Kolmogorov's whole-line Favard-constant theorem ($C_{\mathbb{R}}(n,k) = K_{n-k}/K_n^{1-k/n}$).

3. **Favard Constants (`CONST-CRC-F051`) $\longleftrightarrow$ `CONST-CRC-L072` & `TEORTH-OPT-60A`**
   - *Status:* Exact constants $K_r = \frac{4}{\pi}\sum_{k=0}^\infty \frac{(-1)^{k(r+1)}}{(2k+1)^{r+1}}$ govern sharp Jackson–Favard trigonometric approximation AND directly determine the whole-line Landau–Kolmogorov constants.
   - *Opportunity:* High-tractability **Tier-1 Lean 4 / Mathlib4 formalization** connecting Bernoulli/Euler numbers, Dirichlet $\beta$-values ($K_1 = \pi/2$, $K_2 = \pi^2/8$, $K_3 = \pi^3/24$), and sharp Sobolev–Periodic Kolmogorov inequalities, plus bridging periodic vs. non-periodic extremal analysis.

4. **Wirtinger–Sobolev Isoperimetric Constants (`CONST-CRC-W146`) $\longleftrightarrow$ `TEORTH-OPT-11A`, `TEORTH-OPT-11B`, `TEORTH-OPT-16A`, `OAI-PAPER-093-1`, `RES-HSA-SERGEI-L-SOBOLEV`**
   - *Status:* Optimal constants $\gamma(\Omega, p, q, N)$ in $\|f\|_{L^q(\Omega)} \le \gamma \|\nabla f\|_{L^p(\Omega)}$ are solved in special cases (Talenti 1976 on $\mathbb{R}^N$, 1D Wirtinger), while sharp constants on general bounded domains / discrete cubes / torus remain active optimization frontiers.
   - *Opportunity:* Unifies discrete Hamming Poincaré/isoperimetric constants (`C_11a`, `C_11b`), 2D torus Brezis–Gallouet–Wainger (`C_16a`), and dimension-free log-Sobolev (`OAI-PAPER-093-1`) under one variational constant hierarchy amenable to spectral/SDP tightening and Lean 4 formalization of Talenti's sharp constant.

5. **Cameron's Sum-Free Set Constant (`CONST-CRC-C020`) $\longleftrightarrow$ `ERDOS-0748`, `ERDOS-0877`, `TEORTH-OPT-5A`, `TEORTH-OPT-4C`**
   - *Status:* Probability $c$ that a random sum-free set of positive integers consists solely of odd integers has tight rigorous bounds $0.21759 \le c \le 0.21862$ in CRC/Finch (with exact closed form unknown), directly tied to the Cameron–Erdős sum-free subset count `ERDOS-0748` ($c_{\text{odd}} 2^{n/2}, c_{\text{even}} 2^{n/2}$).
   - *Opportunity:* Branch-and-bound / transfer-matrix interval arithmetic tightening of $c$ and $c_{\text{odd}}, c_{\text{even}}$ (pushing beyond 5 digits with certified computer-assisted bounds) plus a direct Lean 4 formalization target bridging `ERDOS-0748` and `TEORTH-OPT-5A`.

6. **Backhouse's Constant (`CONST-CRC-B012`) $\longleftrightarrow$ `CORPUS-AI26-TEORTH-IEANTN` & `PAPER-W18K-BACKHOUSE-1995-FLAJOLET-1995`**
   - *Status:* Reciprocal of the unique real root of $P(x) = 1 + \sum_{k=1}^\infty p_k x^k = 0$ gives $B = \lim_{n\to\infty} |q_{n+1}/q_n| \approx 1.45607494858268967\ldots$ (existence proved by Flajolet 1995); irrationality, transcendence, and closed form are completely open.
   - *Opportunity:* Explicit prime-counting bounds from `CORPUS-AI26-TEORTH-IEANTN` + `PNT+` yield certified tail bounds on $P(x)$, enabling a **machine-checked Lean 4 certified enclosure** of $B$ and automated analytic-combinatorics singularity verification.

7. **Fransén–Robinson Constant (`CONST-CRC-F304`) $\longleftrightarrow$ `CORPUS-AI26-TEORTH-IEANTN` & `CORPUS-W18K-PLOUFFE-INVERTER`**
   - *Status:* $F = \int_0^\infty \frac{dx}{\Gamma(x)} \approx 2.8077702420\ldots$; remarkably close to $e$, yet no closed form is known and even irrationality of $F$ remains strictly open.
   - *Opportunity:* Ideal Lean 4 numerical-integration & Hankel-contour formalization target (certifying $F = e + \int_0^\infty \frac{e^{-x}}{\pi^2 + (\ln x)^2} dx$ in Mathlib4) and an explicit testbed for Bost-slope / Padé irrationality diagnostics alongside `CONST-CRC-E317` ($\gamma$).

8. **Copeland–Erdős Constant (`CONST-CRC-C687`) $\longleftrightarrow$ `WIKI-332`, `WOLFRAM-NORMALNUMBER`, `CONST-CRC-C209` (Champernowne)**
   - *Status:* $0.23571113171923\ldots$ (OEIS `A033308`) was proved base-10 normal by Copeland & Erdős (1946); its transcendence (unlike Champernowne, proved transcendental by Mahler 1961) and normality in bases $b \neq 10$ remain open.
   - *Opportunity:* Formalize the Copeland–Erdős normality criterion in Lean 4 (building on `PNT+` prime density bounds) AND add transcendence / irrationality-measure bounds for $C_{\text{CE}}$ into `FormalConjectures` alongside `LTS-mo-501598`.

9. **Hardy–Littlewood Constants (`CONST-CRC-H072`) & Twin Primes Constant (`CONST-CRC-T438`) $\longleftrightarrow$ `LTS-HardyLittlewood.*`, `LANDAU-01`, `LANDAU-02`, `TEORTH-OPT-88A`, `IMP_A::18`**
   - *Status:* Singular-series Euler products $C_2 = \prod_{p>2}(1 - (p-1)^{-2}) \approx 0.6601618\ldots$ and general $k$-tuple constants control prime constellations, Goldbach (`LANDAU-01`), Twin Primes (`LANDAU-02`), and bounded prime gaps (`TEORTH-OPT-88A`/`88B`).
   - *Opportunity:* Formalize convergence and certified high-precision bounds for the Hardy–Littlewood singular series $C_2, C_3, C_4$ in Lean 4 inside `IEANTN` / `FormalConjectures`, directly supporting `LTS-HardyLittlewood.first_hardy_littlewood_conjecture` and `IMP_A::18`.

10. **Stolarsky–Harborth Constant (`CONST-CRC-S770`) $\longleftrightarrow$ `CORPUS-W18K-FINCH-MATH-CONSTANTS` & Digital-Sum Extremal Theory**
    - *Status:* Governs the minimum normalized count of odd binomial coefficients in the first $n$ rows of Pascal's triangle: $\alpha = \liminf_{n\to\infty} F(n) / n^{\log_2 3} \approx 0.8125565590\ldots$ (with $0.812556 < \alpha < 0.812557$ in CRC/Finch; exact closed form and algebraic nature unknown, achieved on a fractal Cantor-like extremizer).
    - *Opportunity:* Prime self-similar dynamic-programming / interval-branch-and-bound tightening target (directly analogous to `teorth/optimizationproblems` extremal constants) and a clean candidate for Lean 4 formalization of Harborth's recurrence $F(2^k + m) = 3^k + 2 F(m)$ and certified rational upper/lower brackets on $\alpha$.

*(Honorable mentions surfaced by Wave-18K: **One-Ninth / Varga / Halphen Constant** `o054`/`v023`/`h032` in rational approximation of $e^{-x}$ on $[0,\infty)$; **Masser–Gramain Constant** `m083` bridging to `TEORTH-OPT-7B` $\Gamma(1/4)$ irrationality; and **Hafner–Sarnak–McCurley Constant** `h020` for random integer matrix determinant coprimality.)*
