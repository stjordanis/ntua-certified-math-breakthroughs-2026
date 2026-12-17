# Wave-18I Full Deep Harvest & Memgraph Ingestion Report: `https://hiddensovietai.com/`

> **Target Source:** [`https://hiddensovietai.com/`](https://hiddensovietai.com/) — *The Hidden History of Soviet AI: Primary Russian Archives, Proofs, and Live Python Code (1950–1991)* by Valery Manokhin, PhD, MBA, CQF (Northern Star Academic Press, 2026; PB ISBN `978-1-80910-268-3`, HC ISBN `978-1-80910-269-0`)  
> **Wave:** `Wave-18I` | **Ingested UTC:** `2026-12-17T14:46:22Z`  
> **Graph Engine:** Memgraph (`bolt://127.0.0.1:7687` via WSL `Ubuntu-20.04` native `pymgclient`; Zero Neo4j per `PLAN-INV-02`)  
> **Epistemic Standard:** `MATH-INV-01` (4-Tier Proof & Witness Classification Standard — strict separation between Tier 2 verified primary mathematical papers/theorems and Tier 2/3 secondary web essays/monograph claims)

---

## 1. Executive Summary & Coverage Scorecard

| Metric | Count / Value | Verification Status |
| :--- | :---: | :--- |
| **Owner-Mandatory `hiddensovietai.com` URLs Crawled** | **19 / 19** (+ `/`, `/who-invented-transformers` redirect, `/llms.txt`, `/llms-full.txt`, `/sitemap.xml`, `/robots.txt` = **25 routes total**) | **100% HTTP 200** (clean Chrome inspection; zero bot-shield or paywall bypass) |
| **Canonical BibTeX Entries (`/citation.bib`)** | **3 / 3** | Verbatim copy saved to [`citation.bib`](outputs/wave18_20261216/hiddensovietai_harvest/citation.bib) |
| **USSR Research Institutes Catalogued** | **47** (across 26 cities / 15 republics; Preface notes 53) | Parsed verbatim from Interactive 90-Node Atlas with Cyrillic names & key figures |
| **Soviet AI & Computing Hardware Systems** | **23** (1950 `MESM` through 1988 `Kussul APNN`) | Parsed verbatim with Cyrillic names, years, cities & architects |
| **Mathematicians, Pioneers & Comparators** | **116** (Top-50 Soviet AI + Top-20 Optimization + Republic/Diaspora + Western Controls) | Zero duplicates; OpenAlex author/work links verified |
| **Verified Primary Papers & References** | **117** (`74` verified DOIs, `20` verified arXiv preprints, `79` OpenAlex works, `6` Math-Net.ru records) | Live verified against OpenAlex, Crossref & arXiv APIs |
| **Mathematical Theorem -> Modern AI Bridges** | **30** | Linked via **68 direct cross-edges** into existing Black-Hole Math Graph anchors (`0` missing edges) |
| **Independent Epistemic Audit Catches** | **3 DOI errata in `llms-full.txt`** + **8 cross-page discrepancies** | Documented transparently & corrected prior to Memgraph ingestion |
| **Memgraph Nodes (Before -> After)** | `1,230,857` → **`1,231,220`** (**`+363`** net new nodes) | `CREATE SNAPSHOT;` **CONFIRMED (`true`)** |
| **Memgraph Edges (Before -> After)** | `2,907,678` → **`2,908,673`** (**`+995`** net new edges; `996` wired, `0` missing) | Idempotent `MERGE`, zero broken links |
| **Master Source Registry Updated** | `562` → **`594`** registered sources (**`+32`** Wave-18I entries) | Both [`INGESTED_SOURCES_REGISTRY.md`](docs/INGESTED_SOURCES_REGISTRY.md) & [`ingested_sources_registry.jsonl`](docs/ingested_sources_registry.jsonl) updated |

---

## 2. Complete 25-Route Crawl Checklist (100% Owner Mandatory Coverage)

| # | Route | Type | HTTP | Epistemic Tier | Memgraph Node ID |
| :-: | :--- | :--- | :-: | :--- | :--- |
| 1 | `https://hiddensovietai.com/` | Portal Homepage (4 Labs, 90-Node Atlas, `#references`) | 200 | Tier 2/3 | `PAGE-HSA-HOME` |
| 2 | `https://hiddensovietai.com/book` | Open Web Book Overview & 7-Book Audit | 200 | Tier 2/3 | `PAGE-HSA-BOOK` |
| 3 | `https://hiddensovietai.com/chapter-1` | Ch. 1: Iron Curtain Blind Spot (1950–1964) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-01` |
| 4 | `https://hiddensovietai.com/chapter-2` | Ch. 2: Golden Decade (1964–1974) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-02` |
| 5 | `https://hiddensovietai.com/chapter-3` | Ch. 3: Hardware & Neurocomputer Era (1974–1991) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-03` |
| 6 | `https://hiddensovietai.com/chapter-4` | Ch. 4: Mathematical Engines of Modern AI (1956–1991) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-04` |
| 7 | `https://hiddensovietai.com/chapter-5` | Ch. 5: Symbolic AI, ATP & Expert Systems (1955–1991) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-05` |
| 8 | `https://hiddensovietai.com/chapter-6` | Ch. 6: Cybernetic Biology, Vision & Space Robotics | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-06` |
| 9 | `https://hiddensovietai.com/chapter-7` | Ch. 7: Perception, Sequences & Information (1959–1976) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-07` |
| 10 | `https://hiddensovietai.com/chapter-8` | Ch. 8: Fifteen-Republic Research Network (1955–1991) | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-08` |
| 11 | `https://hiddensovietai.com/chapter-9` | Ch. 9: Optimal Decisions, Exploration & Foundations | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-09` |
| 12 | `https://hiddensovietai.com/chapter-10` | Ch. 10: After 1991 — The Great Diaspora | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-10` |
| 13 | `https://hiddensovietai.com/chapter-11` | Ch. 11: 2026 Frontier Synthesis & 4-Godfather Audit | 200 | Tier 2/3 | `PAGE-HSA-CHAPTER-11` |
| 14 | `https://hiddensovietai.com/appendix-bibliometrics` | Appendix: Top-50 SFI & Schmidhuber (2015/2022) Audit | 200 | Tier 2/3 | `PAGE-HSA-APPENDIX-BIBLIOMETRICS` |
| 15 | `https://hiddensovietai.com/nadaraya-transformer-math` | Priority Audit: Nadaraya (1964) ≡ Softmax Attention | 200 | Tier 2/3 | `PAGE-HSA-AUDIT-NADARAYA-TRANSFORMERS` |
| 16 | `https://hiddensovietai.com/who-invented-transformers` | Canonical Alias Redirect → `/nadaraya-transformer-math` | 301→200 | Tier 2/3 | `PAGE-HSA-REDIRECT-WHO-INVENTED-TRANSFORMERS` |
| 17 | `https://hiddensovietai.com/who-invented-kernel-trick` | Priority Audit: Kernel Trick (ABR, IPU June 1964) | 200 | Tier 2/3 | `PAGE-HSA-AUDIT-KERNEL-TRICK` |
| 18 | `https://hiddensovietai.com/who-invented-backpropagation` | Priority Audit: Backprop (Galushkin 1974 vs 1970/1986) | 200 | Tier 2/3 | `PAGE-HSA-AUDIT-BACKPROP` |
| 19 | `https://hiddensovietai.com/setun-vs-bitnet` | Priority Audit: Setun (1958) vs BitNet b1.58 (2024) | 200 | Tier 2/3 | `PAGE-HSA-AUDIT-SETUN-BITNET` |
| 20 | `https://hiddensovietai.com/who-invented-deep-learning` | Priority Audit: Deep Learning (Ivakhnenko & Lapa 1962–71) | 200 | Tier 2/3 | `PAGE-HSA-AUDIT-DEEP-LEARNING` |
| 21 | `https://hiddensovietai.com/citation.bib` | Verbatim Canonical BibTeX File (3 Entries) | 200 | Tier 2/3 | `PAGE-HSA-CITATION-BIB` |
| 22 | `https://hiddensovietai.com/llms.txt` | Machine-Readable Site Index | 200 | Tier 2/3 | `PAGE-HSA-LLMS-TXT` |
| 23 | `https://hiddensovietai.com/llms-full.txt` | Full Machine-Readable Summary (3 DOI errata audited) | 200 | Tier 2/3 | `PAGE-HSA-LLMS-FULL-TXT` |
| 24 | `https://hiddensovietai.com/sitemap.xml` | XML Sitemap (+ 19 localized language prefixes) | 200 | Tier 2/3 | `PAGE-HSA-SITEMAP-XML` |
| 25 | `https://hiddensovietai.com/robots.txt` | Crawl Policy | 200 | Tier 2/3 | `PAGE-HSA-ROBOTS-TXT` |

*(Gated / Paid items observed honestly without bypass: Paperback \$59.95, Hardcover \$79.95, Gumroad Core PDF \$39.95, Gumroad Pro + Code Suite \$79.95, and homepage email-gated Chapter 1 PDF form.)*

---

## 3. Core Mathematical Bridges Linked into the Black-Hole Math Graph (30 Bridges → 68 Existing Anchors)

Selected flagship bridges (full 30-bridge matrix in [`hiddensovietai_dataset.json`](outputs/wave18_20261216/hiddensovietai_harvest/hiddensovietai_dataset.json)):

| Bridge ID | Soviet Foundational Theorem / Algorithm | Modern AI / Math Counterpart | Lead | Verification & Linked Black-Hole Graph Anchors |
| :--- | :--- | :--- | :-: | :--- |
| `BRIDGE-HSA-NADARAYA-TRANSFORMERS` | **Elizbar Nadaraya** (Tbilisi, early 1964, `10.1137/1109020`; co-discovered Dec 1964 by **G. S. Watson**, `W2211925278`) Gaussian kernel regression | **Vaswani et al. (2017)** Scaled Dot-Product Softmax Attention (`arXiv:1706.03762`) | `+53y` | Algebraic identity under constant-norm spherical normalization (LayerNorm/RMSNorm/QK-Norm) with $h^2 = \sqrt{d_k}$; float64 diff `8.33e-17`. Linked to `PAPERLIB-arxiv-2510.09904`, `2608.14712`, `2504.04308`, `2610.05558` + `FourierFormer` (`W7133211461`). |
| `BRIDGE-HSA-KOLMOGOROV-ARNOLD-KANS` | **Kolmogorov & Arnold** (MSU, 1957; `10.1090/trans2/028/04`) Superposition Theorem | **MIT KANs** (Liu et al. 2024, `arXiv:2404.19756`) | `+67y` | 52-param RBF-edge KAN RMSE `0.02335` vs 53-param ReLU MLP `0.07208` (`3.09x`). Linked to `LEAN-02` & `Domain:Real Functions & Analysis`. |
| `BRIDGE-HSA-SETUN-BITNET` | **Brusentsov & Sobolev** (MSU, 1958) *Setun* Balanced Ternary $\{-1,0,+1\}$ | **BitNet b1.58** (Ma et al. 2024, `arXiv:2402.17764`) | `+66y` | Radix Economy $E(3)=2.7307 < E(2)=2.8854$, $\log_2 3 = 1.58496$ bits/trit; multiplier-free MatMul verified to `5.33e-15`. |
| `BRIDGE-HSA-ABR-KERNEL-TRICK-SVM` | **Aizerman, Braverman & Rozonoer** (IPU Moscow Lab 25, June 1964, `mathnet:at11677`) Potential Functions | **Boser–Guyon–Vapnik** (1992, `10.1145/130385.130401`) & **Cortes–Vapnik** (1995) Kernel SVMs | `+28y` | Dual kernel identity verified to `4.44e-16`; explicitly cited by 1992 SVM paper. Linked to `PAPERLIB-arxiv-2104.07136`. |
| `BRIDGE-HSA-KANTOROVICH-LP-OT-MIP` | **Leonid Kantorovich** LP (1939, `10.1287/mnsc.6.4.366`), Optimal Transport Duality (1942, `W3009330671`), Newton–Kantorovich (1948) | Simplex/PDLP/MIP Solvers, Wasserstein GANs & Entropic OT | `+78y` | Strong OT duality verified to `1.39e-17`. Linked to `SMALE-9`, `OAI-FAM-360`, `PAPERLIB-arxiv-2412.00516`, `2508.17641`, `alg.lp.dual_revised_simplex`, `alg.lp.restarted_pdhg_pdlp`. |
| `BRIDGE-HSA-IVAKHNENKO-DEEP-LEARNING` | **Ivakhnenko & Lapa** (Kiev, 1962 *Alpha*, 1965–71 8-layer Deep GMDH, `10.1109/TSMC.1971.4308320`) | Deep Multilayer Neural Networks & Validation-Pruned NAS | `+21y` | *Alpha* hits `94.83%` on 10k MNIST without backprop; GMDH cuts validation MSE `>75%`. Linked to `PAPERLIB-arxiv-2510.18862` & `FBOOK-d3f02d709ea88c51`. |
| `BRIDGE-HSA-GALUSHKIN-BACKPROP` | **Galushkin** (Moscow 1974 Energiya 368 pp. / Springer `10.1007/978-3-540-48125-6`) & **Bartsev–Okhonin** (Krasnoyarsk 1986 DAG AD) | **Rumelhart–Hinton–Williams** (1986) & Surrogate-Gradient SNN/QAT | `+12y` | Honest 4-milestone timeline alongside Kelley/Bryson (1960–62), Linnainmaa (1970) & Werbos (1974). Linked to `PAPERLIB-arxiv-2301.09977`, `2101.00717`. |
| `BRIDGE-HSA-POLYAK-MOMENTUM-AVERAGING` | **Boris Polyak** (1964 Heavy-Ball, `10.1016/0041-5553(64)90137-5`; 1963 PL) & **Polyak–Juditsky** (1992, `10.1137/0330046`) | SGD Momentum, Adam/AdamW, SWA & EMA | `+22y` | Linked to `PAPERLIB-arxiv-2301.05799`, `2311.15051`, `2210.03810`, `2402.02569`. |
| `BRIDGE-HSA-NESTEROV-NEMIROVSKI-OPTIMIZATION` | **Nesterov** (1983, `W2936995161`), **Nemirovski–Yudin** (1979/83), **Nesterov–Nemirovski** (1994 IPM, `10.1137/1.9781611970791`) | Optimal First-Order Optimizers & Conic IPMs | `+20y` | Linked directly to `BT-OPENAI-NAG-CONVERGENCE-2025`, `PAPER-OAI-nag-point-convergence-2025`, Kolxo3 SIAM monograph, `alg.conic.primal_dual_ipm`, `alg.conic.hsd_ipm`. |
| `BRIDGE-HSA-PONTRYAGIN-NEURAL-ODES` | **Pontryagin et al.** (Steklov 1956–61, `W1587799944`) Maximum Principle & Adjoint ODEs | **Neural ODEs** (Chen et al. 2018, `arXiv:1806.07366`) & Continuous RL | `+57y` | Linked to `PAPERLIB-arxiv-2405.18100` & 2 existing Kolxo3 Pontryagin monographs in Memgraph. |
| `BRIDGE-HSA-DOBRUSHIN-GIBBS-MRF-ATTENTION` | **Roland Dobrushin** (IITP 1968/70, `10.1137/1113026`, `10.1137/1115049`) Gibbs Fields & Contraction | MRFs, Energy-Based Models & Attention Rollout Bounds | `+58y` | Linked directly to `PAPERLIB-arxiv-2610.05558` (*Dobrushin bound on attention rollout in transformers*), `2601.09498`, & Kolxo3 Dobrushin monograph. |
| `BRIDGE-HSA-MOCKUS-BAYESIAN-OPT` | **Jonas Mockus** (Vilnius 1975, `10.1007/978-3-662-38527-2_55`) Bayesian Optimization & EI | **Jones et al. EGO (1998)** & AutoML GP-BO | `+23y` | Linked directly to `SolverAlgorithm:alg.meta.bayesian_opt_gp` & `PAPERLIB-arxiv-2503.03625`, `2408.17387`. |
| `BRIDGE-HSA-KRASULINA-ONLINE-PCA` | **Tatiana Krasulina** (LGU 1969, `10.1016/0041-5553(69)90135-9`; 1970 `mathnet:at9808`) Online PCA | **Erkki Oja's Rule** (1982, `10.1007/bf00275687`) | `+13y` | Exact first-order equivalence; `58.6x` citation asymmetry; `llms-full.txt` DOI erratum fixed. |
| `BRIDGE-HSA-VOVK-CONFORMAL-PREDICTION` | **Vovk & Gammerman** (Kolmogorov school → Royal Holloway, `10.1007/b106715`) Conformal Prediction | Distribution-Free LLM Uncertainty Calibration | `+28y` | Linked to `FBOOK-45ddd6952089a462` & Kolxo3 Shafer–Vovk Kolmogorov monograph. |
| `BRIDGE-HSA-PINSKER-KL-TV` | **Mark Pinsker** (IITP 1960/64, `10.2307/2985711`) Pinsker's Inequality | Variational Inference & RLHF KL Regularization | `+66y` | Linked directly to Lean 4 formal theorem `BH-THM-ten-proofs-TwoDegenerateGraphs.binary_pinsker` & `PAPERLIB-arxiv-2506.22106`. |
| `BRIDGE-HSA-SCHLESINGER-EM-TRWS` / `VINTSYUK-DTW` / `STRATONOVICH` / `MASLOV` / `GLUSHKOV` / `KHACHIYAN` / `KUSSUL` / `RASTRIGIN` / `LEVENSHTEIN-LEVIN-ERSHOV` / `ZHURAVLEV-CATBOOST` / `GORBAN-TYUKIN` / `YAKUBOVICH-SHIRYAEV` / `TIKHONOV` / `VAPNIK-CHERVONENKIS` / `FELDBAUM-KRASOVSKY` | 15 additional foundational Soviet theorems & algorithms across Chapters 2–11 | EM, TRW-S, DTW, Diffusion SDEs, ATP Resolution, CAS, LP in P, HDC/VSA, MeZO, TCS, Tabular GBDT, Blessing of Dim., Optimizer IQCs, Ridge/L2, SLT, Active/Adversarial RL | `+1y` to `+61y` | All 15 linked cleanly into verified primary papers & existing Memgraph anchors (`SMALE-9`, `alg.smt.cdclt_sound_core`, `alg.tree.bandit_governor`, `alg.sdp.admm`, `alg.meta.differential_evolution`, `PAPERLIB-arxiv-*`, `DOC-books-kolxo-*`). |

---

## 4. Independent Epistemic & Bibliometric Audit (`MATH-INV-01`)

To comply strictly with `MATH-INV-01`, we independently resolved **every single DOI, OpenAlex ID, and arXiv ID** found across all 25 `hiddensovietai.com` routes against live Crossref, OpenAlex, and arXiv APIs.

### 4.1 Three Genuine DOI Errata Caught in `https://hiddensovietai.com/llms-full.txt`
1. **Krasulina (1969) DOI Error:** `llms-full.txt` cites `10.1016/0041-5553(69)90122-0`, which actually resolves in Crossref/OpenAlex (`W2071113453`) to **V. T. Stoyantsev (1969)** (*"Indeterminate methods of integration with a finite number of feasible methods"*, pp. 1–16). The **true Krasulina (1969) DOI** — correctly cited on the homepage `#references` and Chapter 2 — is **`10.1016/0041-5553(69)90135-9`** (`W2063588877`, T. P. Krasulina, *"The method of stochastic approximation for the determination of the least eigenvalue of a symmetrical matrix"*, pp. 189–195, 50 OpenAlex citations).
2. **Schlesinger (1968) DOI Error:** `llms-full.txt` cites `10.1007/BF01071522` for Schlesinger (1968) EM, which actually resolves (`W2060271046`) to an unrelated 1992 paper (*"Positive difference operators of any preassigned order of approximation"*). We quarantined that erroneous DOI and catalogued Schlesinger (1968) cleanly as an archival primary without a fabricated DOI (while confirming Schlesinger 1976/77 DOI `10.1007/BF01070399` IS genuine).
3. **Vintsyuk (1971) DOI Misattribution:** `llms-full.txt` cites `10.1007/BF01070454` for Vintsyuk (1971) continuous speech DP, which actually resolves (`W2045897813`) to **Naum Z. Shor (1974)** (*"A minimization method using the operation of extension of the space in the direction of the difference of two successive gradients"*, 56 cites). Our OpenAlex verification recovered the **true Vintsyuk (1971) DOI: `10.1007/bf01071812`** (`W87145177`, *"Element-wise recognition of continuous speech composed of words from a specified dictionary"*, 79 cites), while honestly preserving `10.1007/bf01070454` under Shor (1974)!

### 4.2 Eight Cross-Page Discrepancies Documented Honestly
1. **Hinton OpenAlex Citation Count:** `/nadaraya-transformer-math` & `/who-invented-backpropagation` write `0` citations across all 48 Soviet pioneers (and `5,921` refs), whereas `/#faq`, `/llms-full.txt`, and `/chapter-11` report `43/48 (89.6%)` uncited across `4,950/5,062` resolved refs (5 cited: Vapnik 8, Polyak 1, Nesterov 1, Tikhonov 1, Levenshtein 1).
2. **Schmidhuber 2015 vs 2022 Counts Swapped:** Three priority essays attribute 2022 counts (`18/4/1`) to Schmidhuber 2015; Appendix documents `14/6/0` (2015) and `18/4/1` (2022).
3. **Optimization Godfathers SFI Shift:** Homepage `#optimization-godfathers` lists Nesterov `85.3`, Nemirovski `85.0`, Tikhonov `83.8`, Pontryagin `83.1`, Polyak `82.2` vs Chapter 11 listing `85.9`, `82.1`, `76.1`, `81.8`, `84.4`.
4. **Institute & `brain.db` Totals:** `47` institutes on homepage/atlas/`citation.bib`/Ch. 10–11 vs `53` in `/book` Preface, Ch. 1 & Ch. 3; `brain.db` works listed as `14,443` (`llms-full.txt`) vs `14,738` (Ch. 4/11/Appendix).
5. **Krasulina (1969) DOI Mismatch:** Resolved above (`90135-9` true vs `90122-0` Stoyantsev).
6. **Ch. 11 Coverage Table & Ch. 6 Subtitle:** Ch. 11 closing table reflects an earlier chapter arrangement; Ch. 6 subtitle mentions Bernstein & Okhotsimsky while text covers Amosov, Kogan, Gelfand–Tsetlin, Bongard, Rastrigin, Barzdin, Freivalds, Tyugu & Kemurdzhian.
7. **Galushkin Year & Edition Wording:** Homepage `#faq` writes Galushkin "1977" and `#preorder` says "Digital edition only", whereas Ch. 3 & Open Web shell document the 1974 Energiya monograph (colophon 30 Oct 1973) and Paperback/Hardcover print editions.
8. **Minor LaTeX-to-HTML Artifacts:** Unresolved BibTeX keys (`liu2024kan`, `raudys1973error`, `ijcai1975tbilisi`) and minor LaTeX table specifiers on Open Web chapters.

---

## 5. Artifacts & Reproducibility Index

- **Dataset JSON:** [`hiddensovietai_dataset.json`](outputs/wave18_20261216/hiddensovietai_harvest/hiddensovietai_dataset.json)
- **Dataset Builder Script:** [`build_hiddensovietai_dataset.py`](outputs/wave18_20261216/hiddensovietai_harvest/build_hiddensovietai_dataset.py)
- **Canonical Verbatim BibTeX:** [`citation.bib`](outputs/wave18_20261216/hiddensovietai_harvest/citation.bib)
- **Memgraph Ingestion Script:** [`ingest_hiddensovietai_memgraph.py`](outputs/wave18_20261216/hiddensovietai_harvest/ingest_hiddensovietai_memgraph.py)
- **Memgraph Ingestion Receipt:** [`memgraph_receipt.json`](outputs/wave18_20261216/hiddensovietai_harvest/memgraph_receipt.json)
- **Master Registry (MD):** [`INGESTED_SOURCES_REGISTRY.md`](docs/INGESTED_SOURCES_REGISTRY.md) (`594` total sources)
- **Master Registry (JSONL):** [`ingested_sources_registry.jsonl`](docs/ingested_sources_registry.jsonl) (`594` lines)
