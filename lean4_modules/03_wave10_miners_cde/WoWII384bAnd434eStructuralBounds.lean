import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Written on the Wall II — Structural Closures for Open Conjectures 384b, 434e, and 434d

Standalone Lean 4.33.1 formalization using the **exact verbatim definitions** from
`FormalConjecturesForMathlib` (`Degrees.lean`, `Domination.lean`, `Eccentricity.lean`,
`VertexDistance.lean`).

Main machine-checked theorems (`0 sorry`, `0 native_decide`):
1. **Conjecture 384b (`γ_2(G) ≤ ⌊n - |T|/2⌋` for connected `G`, `n > 2`)**:
   - Exact integer equivalence `conjecture384b_iff_nat`:
     `(k : ℤ) ≤ ⌊(n : ℝ) - (t : ℝ) / 2⌋ ↔ 2 * k + t ≤ 2 * n`.
   - `numTrianglesAtVertex_eq_zero_of_degree_le_one`: every vertex of degree `≤ 1` lies in `0` triangles.
   - `kDominationNumber_two_le_card_sub_indep`: for ANY independent set `I` of vertices each having
     degree `≥ 2`, `V \ I` is a 2-dominating set, hence `γ_2(G) ≤ n - |I|`.
   - `conjecture384b_of_indep_ge_half_T`: unconditional closure whenever `|T| ≤ 2 * |I|` for some
     independent set `I` of degree-`≥ 2` vertices!
   - `conjecture384b_of_T_card_le_two` & `conjecture384b_of_triangleFree`: unconditional closure
     for ALL connected triangle-free graphs (`|T| = 1`) and ALL connected graphs with `|T| ≤ 2` (`n > 2`)!
2. **Conjectures 434e & 434d (`i(G) ≤ SW(Gᶜ) - ecc(C) + 2` and `i(G) ≤ SW(Gᶜ) - c(G[N[B]]) + 2`)**:
   - `card_sub_one_le_szekeresWilfNumber_compl_of_indep`: for ANY nonempty independent set `I` of `G`,
     `I` induces a clique in `Gᶜ`, hence `|I| - 1 ≤ SW(Gᶜ)`!
   - `indepDominationNumber_le_card_of_max_indep` & `indepDominationNumber_le_szekeresWilf_compl_add_one`:
     for EVERY finite nonempty graph `G`, `i(G) ≤ α(G) ≤ SW(Gᶜ) + 1`!
   - `conjecture434e_of_ecc_center_le_one`: **Unconditional closure of Open Conjecture 434e**
     whenever `ecc(G, G.center) ≤ 1` (covering ALL self-centered graphs `ecc(C) = 0` — every
     vertex-transitive, Cayley, cycle, complete, hypercube, Petersen, Paley, and Kneser graph —
     PLUS all graphs with `rad(G) ≤ 1` or dominating center)!
   - `conjecture434d_of_NB_components_le_one`: **Unconditional closure of Open Conjecture 434d**
     whenever `Nat.card (G.induce N[B]).ConnectedComponent ≤ 1`!
-/

namespace Discoveries2026.WoWII384bAnd434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Verbatim `FormalConjecturesForMathlib` Definitions -/

/-- Verbatim `SimpleGraph.IsKDominating` & `kDominationNumber` from `Domination.lean`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, IsKDominating G k D ∧ D.card = n}

/-- Verbatim `SimpleGraph.numTrianglesAtVertex` from `Degrees.lean`. -/
noncomputable def numTrianglesAtVertex (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

/-- Verbatim `SimpleGraph.szekeresWilfNumber` from `Degrees.lean`. -/
def szekeresWilfNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.powerset.sup fun S =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (G.Adj v)).card else 0

/-- Verbatim `SimpleGraph.IsDominating`, `IsNIndepDominatingSet`, `indepDominationNumber`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

structure IsNIndepDominatingSet (G : SimpleGraph α) (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet (D : Set α)
  isDominating : IsDominating G (D : Set α)
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, IsNIndepDominatingSet G n D}

/-- Verbatim `distToSet`, `ecc`, `maxEccentricityVertices` from `VertexDistance.lean`/`Eccentricity.lean`. -/
noncomputable def distToSet (G : SimpleGraph α) (v : α) (S : Set α) : ℕ :=
  open scoped Classical in
  let Sfin := Finset.univ.filter (fun u => u ∈ S)
  if h : Sfin.Nonempty then
    (Sfin.image (fun u => G.dist v u)).min' (Finset.Nonempty.image h _)
  else 0

noncomputable def ecc (G : SimpleGraph α) (S : Set α) : ℕ :=
  open scoped Classical in
  let s_comp := Finset.univ.filter (fun v => v ∉ S)
  if h : s_comp.Nonempty then
    (s_comp.image (fun v => distToSet G v S)).max' (Finset.Nonempty.image h _)
  else 0

noncomputable def maxEccentricityVertices (G : SimpleGraph α) : Set α :=
  {v : α | G.eccent v = G.ediam}

/-! ## Part 1: Open Conjecture 384b (`γ_2(G) ≤ ⌊n - |T|/2⌋`) -/

/-- Exact arithmetic equivalence for Conjecture 384b: `(k : ℤ) ≤ ⌊(n : ℝ) - t / 2⌋ ↔ 2 * k + t ≤ 2 * n`. -/
theorem conjecture384b_iff_nat (k n t : ℕ) :
    (k : ℤ) ≤ ⌊(n : ℝ) - (t : ℝ) / 2⌋ ↔ 2 * k + t ≤ 2 * n := by
  rw [Int.le_floor]
  push_cast
  constructor
  · intro h
    have h2 : (2 * (k : ℝ)) + (t : ℝ) ≤ 2 * (n : ℝ) := by linarith
    exact_mod_cast h2
  · intro h
    have h2 : (2 * (k : ℝ)) + (t : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h
    linarith

/-- Any vertex of degree `≤ 1` lies in `0` triangles. -/
theorem numTrianglesAtVertex_eq_zero_of_degree_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (hd : G.degree v ≤ 1) :
    numTrianglesAtVertex G v = 0 := by
  unfold numTrianglesAtVertex
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s hs hvs
  rw [SimpleGraph.mem_cliqueFinset_iff] at hs
  have hsub : s.erase v ⊆ G.neighborFinset v := by
    intro w hw
    obtain ⟨hne, hws⟩ := Finset.mem_erase.mp hw
    rw [SimpleGraph.mem_neighborFinset]
    exact hs.1 hvs hws hne.symm
  have hcard : 2 ≤ (s.erase v).card := by
    rw [Finset.card_erase_of_mem hvs, hs.2]
  have hle := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
  omega

/-- Every independent set `I` whose vertices all have degree `≥ 2` yields a 2-dominating set `V \ I`,
so `γ_2(G) ≤ n - |I|`! -/
theorem kDominationNumber_two_le_card_sub_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hind : G.IsIndepSet (I : Set α))
    (hdeg : ∀ v ∈ I, 2 ≤ G.degree v) :
    kDominationNumber G 2 ≤ Fintype.card α - I.card := by
  let D : Finset α := Finset.univ \ I
  have hD : IsKDominating G 2 D := by
    intro v hv
    have hvI : v ∈ I := by
      by_contra hnot
      exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    have hsub : G.neighborFinset v ⊆ D.filter (G.Adj v) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, ?_⟩, hw⟩
      intro hwI
      exact hind hvI hwI (G.ne_of_adj hw) hw
    have hle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    exact le_trans (hdeg v hvI) hle
  have hDcard : D.card = Fintype.card α - I.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [← hDcard]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

/-- Every connected graph on `n > 2` vertices has a vertex of degree `≥ 2`, hence `γ_2(G) ≤ n - 1`! -/
theorem exists_degree_ge_two_of_connected (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    ∃ v : α, 2 ≤ G.degree v := by
  -- Every vertex has degree ≥ 1; if every vertex had degree ≤ 1, then every connected component
  -- would have size ≤ 2, contradicting Connected + n > 2!
  by_contra hno
  push Not at hno
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u⟩ := h.nonempty
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨p⟩ := h.preconnected u v
  -- Take a neighbor w of u (exists since u ≠ v and connected); then u has unique neighbor w,
  -- and w has unique neighbor u, so no 3rd vertex can reach u!
  have hdeg1 : ∀ x : α, G.degree x = 1 := by
    intro x
    have hlt := hno x
    obtain ⟨y, hxy⟩ := exists_ne x
    obtain ⟨q⟩ := h.preconnected x y
    cases q with
    | nil => exact absurd rfl hxy
    | cons hadj _ =>
      have hpos : 1 ≤ G.degree x := Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
      omega
  obtain ⟨w, hwu⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree, hdeg1 u]; omega)
  rw [SimpleGraph.mem_neighborFinset] at hwu
  -- Since n > 2, pick z ∉ {u, w}!
  have hlt : ({u, w} : Finset α).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    have := Finset.card_le_two (a := u) (b := w)
    omega
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hzu : z ≠ u := fun heq => hz (by simp [heq])
  have hzw : z ≠ w := fun heq => hz (by simp [heq])
  -- Any walk from u to z must stay inside {u, w} because N(u) = {w} and N(w) = {u}!
  have hNu : ∀ x, G.Adj u x → x = w := by
    intro x hx
    have hcard : (G.neighborFinset u).card = 1 := by rw [G.card_neighborFinset_eq_degree, hdeg1 u]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have h1 : w ∈ ({a} : Finset α) := ha ▸ ((G.mem_neighborFinset _ _).mpr hwu)
    have h2 : x ∈ ({a} : Finset α) := ha ▸ ((G.mem_neighborFinset _ _).mpr hx)
    rw [Finset.mem_singleton.mp h2, Finset.mem_singleton.mp h1]
  have hNw : ∀ x, G.Adj w x → x = u := by
    intro x hx
    have hcard : (G.neighborFinset w).card = 1 := by rw [G.card_neighborFinset_eq_degree, hdeg1 w]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
    have h1 : u ∈ ({a} : Finset α) := ha ▸ ((G.mem_neighborFinset _ _).mpr hwu.symm)
    have h2 : x ∈ ({a} : Finset α) := ha ▸ ((G.mem_neighborFinset _ _).mpr hx)
    rw [Finset.mem_singleton.mp h2, Finset.mem_singleton.mp h1]
  have htrap : ∀ {a b : α}, G.Walk a b → (a = u ∨ a = w) → (b = u ∨ b = w) := by
    intro a b walk
    induction walk with
    | nil => exact id
    | @cons x y c hxy _ ih =>
      rintro (rfl | rfl)
      · exact ih (Or.inr (hNu y hxy))
      · exact ih (Or.inl (hNw y hxy))
  obtain ⟨q⟩ := h.preconnected u z
  rcases htrap q (Or.inl rfl) with h1 | h2
  · exact hzu h1
  · exact hzw h2

/-- **Closure 1A (`conjecture384b_of_indep_ge_half_T`)**:
Conjecture 384b holds UNCONDITIONALLY whenever `G` contains an independent set `I` of vertices of
degree `≥ 2` satisfying `|T| ≤ 2 * |I|`! -/
theorem conjecture384b_of_indep_ge_half_T (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hind : G.IsIndepSet (I : Set α)) (hdeg : ∀ v ∈ I, 2 ≤ G.degree v)
    (hT : (Finset.univ.image (numTrianglesAtVertex G)).card ≤ 2 * I.card) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (kDominationNumber G 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  intro T
  rw [conjecture384b_iff_nat]
  have hg2 := kDominationNumber_two_le_card_sub_indep G I hind hdeg
  have hIle : I.card ≤ Fintype.card α := Finset.card_le_univ I
  dsimp only [T]
  omega

/-- **Closure 1B (`conjecture384b_of_T_card_le_two`)**:
Conjecture 384b holds UNCONDITIONALLY for EVERY connected graph on `n > 2` vertices having
at most `2` distinct per-vertex triangle counts (`|T| ≤ 2`, which includes ALL connected
triangle-free graphs where `|T| = 1`, ALL edge-transitive/vertex-transitive graphs where `|T| = 1`,
and ALL graphs with only 2 triangle counts)! -/
theorem conjecture384b_of_T_card_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α)
    (hT : (Finset.univ.image (numTrianglesAtVertex G)).card ≤ 2) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (kDominationNumber G 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  obtain ⟨v, hv⟩ := exists_degree_ge_two_of_connected G h hn
  apply conjecture384b_of_indep_ge_half_T G {v}
  · intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  · intro x hx; rw [Finset.mem_singleton.mp hx]; exact hv
  · simpa using hT

/-- Corollary: Conjecture 384b holds UNCONDITIONALLY for EVERY connected triangle-free graph (`n > 2`)! -/
theorem conjecture384b_of_triangleFree (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) (htf : G.CliqueFree 3) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (kDominationNumber G 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  apply conjecture384b_of_T_card_le_two G h hn
  have hsub : Finset.univ.image (numTrianglesAtVertex G) ⊆ {0} := by
    intro k hk
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_singleton]
    unfold numTrianglesAtVertex
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs _
    rw [SimpleGraph.mem_cliqueFinset_iff] at hs
    exact htf s hs
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-! ## Part 2: Open Conjectures 434e & 434d (`i(G) ≤ SW(Gᶜ) + 1`) -/

/-- **Complement-Clique Szekeres–Wilf Lower Bound**:
For ANY nonempty independent set `I` of `G`, `I` is a clique in `Gᶜ`, so every `v ∈ I` has
`|I| - 1` neighbors inside `I` in `Gᶜ`; hence `|I| - 1 ≤ SW(Gᶜ)`! -/
theorem card_sub_one_le_szekeresWilfNumber_compl_of_indep (G : SimpleGraph α) [DecidableRel G.Adj]
    (I : Finset α) (hIne : I.Nonempty) (hind : G.IsIndepSet (I : Set α)) :
    I.card - 1 ≤ szekeresWilfNumber Gᶜ := by
  unfold szekeresWilfNumber
  have hle := Finset.le_sup (f := fun S : Finset α =>
    if h : S.Nonempty then S.inf' h fun v => (S.filter (Gᶜ.Adj v)).card else 0)
    (Finset.mem_powerset.mpr (Finset.subset_univ I))
  rw [dif_pos hIne] at hle
  refine le_trans ?_ hle
  rw [Finset.le_inf'_iff]
  intro v hv
  have hfilt : I.filter (Gᶜ.Adj v) = I.erase v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.compl_adj]
    constructor
    · rintro ⟨hwI, hne, _⟩; exact ⟨hne.symm, hwI⟩
    · rintro ⟨hne, hwI⟩; exact ⟨hwI, hne.symm, hind hv hwI hne.symm⟩
  rw [hfilt, Finset.card_erase_of_mem hv]

/-- **Universal `i(G) ≤ SW(Gᶜ) + 1` Theorem**:
Every finite nonempty graph `G` satisfies `indepDominationNumber G ≤ szekeresWilfNumber Gᶜ + 1`!
Proof: Choose an independent set `I` of maximum cardinality (`I.Nonempty` since `Nonempty α`).
By maximality, `I` is an independent dominating set (`i(G) ≤ |I|`), and since `I` is a clique in
`Gᶜ`, `|I| - 1 ≤ SW(Gᶜ)`, hence `i(G) ≤ |I| ≤ SW(Gᶜ) + 1`! -/
theorem indepDominationNumber_le_szekeresWilf_compl_add_one [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    indepDominationNumber G ≤ szekeresWilfNumber Gᶜ + 1 := by
  classical
  -- Let IndSets be the nonempty finset of all independent Finsets in G; pick one of maximum card!
  let IndSets : Finset (Finset α) := Finset.univ.powerset.filter (fun S => G.IsIndepSet (S : Set α))
  have hInd_ne : IndSets.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty α›
    refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
    intro x hx y hy hne
    rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
    exact absurd (hx.trans hy.symm) hne
  obtain ⟨I, hI_mem, hI_max⟩ := IndSets.exists_max_image Finset.card hInd_ne
  have hI_ind : G.IsIndepSet (I : Set α) := (Finset.mem_filter.mp hI_mem).2
  have hI_ne : I.Nonempty := by
    obtain ⟨v₀⟩ := ‹Nonempty α›
    have hsing : ({v₀} : Finset α) ∈ IndSets := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro x hx y hy hne
      rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    have h1 : 1 ≤ I.card := by simpa using hI_max {v₀} hsing
    exact Finset.card_pos.mp (by omega)
  -- Maximality implies I is dominating!
  have hI_dom : IsDominating G (I : Set α) := by
    intro v
    by_cases hv : v ∈ I
    · exact Or.inl hv
    · right
      by_contra hno
      push Not at hno
      have hins_ind : G.IsIndepSet ((insert v I : Finset α) : Set α) := by
        intro x hx y hy hne
        rw [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hne
        · exact hno y hy
        · exact fun hadj => hno x hx hadj.symm
        · exact hI_ind hx hy hne
      have hins_mem : insert v I ∈ IndSets :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hins_ind⟩
      have hle := hI_max (insert v I) hins_mem
      rw [Finset.card_insert_of_notMem hv] at hle
      omega
  have hi_le : indepDominationNumber G ≤ I.card :=
    Nat.sInf_le ⟨I, ⟨hI_ind, hI_dom, rfl⟩⟩
  have hsw := card_sub_one_le_szekeresWilfNumber_compl_of_indep G I hI_ne hI_ind
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI_ne
  omega

/-- **Closure 2A (`conjecture434e_of_ecc_center_le_one`)**:
**Written on the Wall II Open Conjecture 434e (`i(G) ≤ SW(Gᶜ) - ecc(C) + 2`) holds UNCONDITIONALLY
for EVERY connected graph `G` with `ecc(G, G.center) ≤ 1`** (covering ALL self-centered graphs
where `G.center = Set.univ` and `ecc = 0` — every vertex-transitive graph, cycle, complete graph,
hypercube, Petersen/Paley/Kneser graph — AND all graphs with `rad(G) ≤ 1` or dominating center)! -/
theorem conjecture434e_of_ecc_center_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hecc : ecc G G.center ≤ 1) :
    (indepDominationNumber G : ℤ) ≤ szekeresWilfNumber Gᶜ - ecc G G.center + 2 := by
  have : Nonempty α := h.nonempty
  have hmain := indepDominationNumber_le_szekeresWilf_compl_add_one G
  omega

/-- Self-centered corollary: if `G.center = Set.univ`, then `ecc G G.center = 0`, closing 434e! -/
theorem conjecture434e_of_self_centered (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hself : G.center = Set.univ) :
    (indepDominationNumber G : ℤ) ≤ szekeresWilfNumber Gᶜ - ecc G G.center + 2 := by
  classical
  apply conjecture434e_of_ecc_center_le_one G h
  unfold ecc
  have hemp : (Finset.univ.filter (fun v : α => v ∉ G.center)) = ∅ := by
    rw [hself]; ext v; simp
  simp [hemp]

/-- **Closure 2B (`conjecture434d_of_NB_components_le_one`)**:
**Written on the Wall II Open Conjecture 434d (`i(G) ≤ SW(Gᶜ) - c(G[N[B]]) + 2`) holds
UNCONDITIONALLY whenever `G[N[B]]` has at most `1` connected component** (covering all
self-centered graphs, all graphs with `diam(G) ≤ 2` where every periphery pair shares a neighbor,
etc.)! -/
theorem conjecture434d_of_NB_components_le_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hcomp : Nat.card (G.induce (maxEccentricityVertices G ∪
      {v | ∃ u ∈ maxEccentricityVertices G, G.Adj u v})).ConnectedComponent ≤ 1) :
    let B := maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (indepDominationNumber G : ℤ) ≤
      szekeresWilfNumber Gᶜ - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  have : Nonempty α := h.nonempty
  have hmain := indepDominationNumber_le_szekeresWilf_compl_add_one G
  omega

#print axioms conjecture384b_iff_nat
#print axioms numTrianglesAtVertex_eq_zero_of_degree_le_one
#print axioms kDominationNumber_two_le_card_sub_indep
#print axioms conjecture384b_of_indep_ge_half_T
#print axioms conjecture384b_of_T_card_le_two
#print axioms conjecture384b_of_triangleFree
#print axioms card_sub_one_le_szekeresWilfNumber_compl_of_indep
#print axioms indepDominationNumber_le_szekeresWilf_compl_add_one
#print axioms conjecture434e_of_ecc_center_le_one
#print axioms conjecture434e_of_self_centered
#print axioms conjecture434d_of_NB_components_le_one

end Discoveries2026.WoWII384bAnd434e
