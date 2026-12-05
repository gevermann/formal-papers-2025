module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Gamboa Quintero, Ida Kantor,
   "Minimum blocking sets for families of partitions", arXiv:2505.15362,
   https://arxiv.org/abs/2505.15362. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15362.BipartiteSubgraph

import Mathlib.Tactic.Ring

/-!
# Minimum Blocking Sets for Families of Partitions: Extremal `d = 3` Construction and Red Subgraph

This module formalizes the `n`-vertex `3`-uniform hypergraph construction `(V, E)` matching the
lower bound `⌈n(n - 2) / 3⌉` (partitioned into red and blue triples according to `n mod 3`) and the
connectivity analysis of the red link subgraph on `(A_0 ∪ A_1 ∪ A_2) \ X` from Guillermo Gamboa
Quintero and Ida Kantor, *Minimum blocking sets for families of partitions* (`arXiv:2505.15362`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_15362.ConstrVert`, `Papers.arxiv_2505_15362.constrGround`,
  `Papers.arxiv_2505_15362.partSet`, `Papers.arxiv_2505_15362.coreGround`, and
  `Papers.arxiv_2505_15362.partEmb`: the `n`-element vertex set `V` split into three disjoint
  `⌊n / 3⌋`-element cyclic parts `A_0, A_1, A_2` together with `0`, `1` (`inftyVert`), or `2`
  (`inftyOneVert`, `inftyTwoVert`) extra vertices according to `n % 3`.
* `Papers.arxiv_2505_15362.redTriples`, `Papers.arxiv_2505_15362.blueTriples`, and
  `Papers.arxiv_2505_15362.constrTriples`: the red triples `H(A_0, A_1) ∪ H(A_1, A_2) ∪
  H(A_2, A_0)`, the `n mod 3`-dependent blue triples (with uniform shift equivalence
  `blueShiftEquiv` for `n % 3 = 1`), and their union `E`, with `constrTriples_subset_powersetCard`,
  `disjoint_redTriples_blueTriples`, `card_redTriples`, `card_blueTriples`, `card_constrTriples`,
  and `card_constrTriples_eq_ceil`.
* `Papers.arxiv_2505_15362.redGraph`: the red link subgraph `G_H(X)` on `coreGround n \ X`, with
  reachability lifting from each bipartite link graph and into `linkGraph (constrGround n)
  (constrTriples n) X` (`redGraph_reachable_to_constrTriples`,
  `linkGraph_constrTriples_connected_of_redGraph_connected`).
* `Papers.arxiv_2505_15362.redGraph_connected_of_none_subset`,
  `Papers.arxiv_2505_15362.redGraph_connected_of_two_subset`,
  `Papers.arxiv_2505_15362.redGraph_connected_of_unique_subset_inter_nonempty`,
  `Papers.arxiv_2505_15362.redGraph_connected_of_two_or_one_subset`, and
  `Papers.arxiv_2505_15362.coreGround_subset_dichotomy`: connectedness criteria for `redGraph n X`
  and the exhaustive case-splitting dichotomy on `A_0, A_1, A_2` used across all three residue
  classes modulo `3`.

## Source correspondence

* Section 3 (`\label{sec:construction3}`, `Spanning_Turan_250721.tex`, lines 150–183):
  `ConstrVert`, `constrGround`, `partSet`, `coreGround`, `partEmb`, `inftyVert`, `inftyOneVert`,
  `inftyTwoVert` (lines 150–152); `redTriples`, `blueTriples`, `constrTriples` (lines 153–180); and
  `card_constrTriples` / `card_constrTriples_eq_ceil` (line 180).
* Section 7 (`Spanning_Turan_250721.tex`, lines 426–472): `redGraph` (lines 428–434),
  `redGraph_connected_of_none_subset` (`\label{lemma:connected123}`, lines 432–450), and
  `redGraph_connected_of_two_subset`, `redGraph_connected_of_unique_subset_inter_nonempty`, and
  `redGraph_connected_of_two_or_one_subset` (`\label{lemma:connected1}`, lines 454–471).
-/

public section

namespace Papers.arxiv_2505_15362

/-! ### Vertex set, parts `A_0, A_1, A_2`, and extra vertices -/

section VertexSet

/-- The `n`-element vertex type `(Fin 3 × Fin (n / 3)) ⊕ Fin (n % 3)` for the `d = 3` extremal
blocking-set construction, consisting of three `(n / 3)`-element parts `A_0, A_1, A_2` together
with `n % 3` extra vertices. -/
abbrev ConstrVert (n : ℕ) : Type :=
  (Fin 3 × Fin (n / 3)) ⊕ Fin (n % 3)

/-- The `n`-element ground finset `V` on `ConstrVert n`. -/
def constrGround (n : ℕ) : Finset (ConstrVert n) :=
  Finset.univ

/-- Unfolding characterization of `constrGround`. -/
theorem constrGround_def (n : ℕ) : constrGround n = Finset.univ := by
  rfl

/-- Every vertex of `ConstrVert n` belongs to `constrGround n`. -/
@[simp]
theorem mem_constrGround (n : ℕ) (v : ConstrVert n) : v ∈ constrGround n :=
  Finset.mem_univ v

/-- Exact cardinality `|V| = n` of `constrGround n` for all `n : ℕ`. -/
@[simp, grind =]
theorem card_constrGround (n : ℕ) : (constrGround n).card = n := by
  simp only [constrGround, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  exact Nat.div_add_mod n 3

/-- The `c`-th core part `A_c` (`c : Fin 3`) of size `n / 3` inside `ConstrVert n`. -/
def partSet (n : ℕ) (c : Fin 3) : Finset (ConstrVert n) :=
  (Finset.univ : Finset (Fin (n / 3))).map
    ⟨fun i ↦ Sum.inl (c, i), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩

/-- Unfolding characterization of `partSet`. -/
theorem partSet_def (n : ℕ) (c : Fin 3) :
    partSet n c =
      (Finset.univ : Finset (Fin (n / 3))).map
        ⟨fun i ↦ Sum.inl (c, i), fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2⟩ := by
  rfl

/-- Membership characterization for `partSet n c`. -/
@[grind =]
theorem mem_partSet {n : ℕ} {c : Fin 3} {v : ConstrVert n} :
    v ∈ partSet n c ↔ ∃ i : Fin (n / 3), v = Sum.inl (c, i) := by
  simp only [partSet, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Each part `partSet n c` has cardinality `n / 3`. -/
@[simp, grind =]
theorem card_partSet (n : ℕ) (c : Fin 3) : (partSet n c).card = n / 3 := by
  simp [partSet]

/-- Distinct indices `c₁ ≠ c₂` in `Fin 3` give disjoint parts `partSet n c₁` and `partSet n c₂`. -/
theorem disjoint_partSet {n : ℕ} {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    Disjoint (partSet n c₁) (partSet n c₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨i₁, rfl⟩ := mem_partSet.1 hv₁
  obtain ⟨i₂, heq⟩ := mem_partSet.1 hv₂
  exact hne (Prod.mk.inj (Sum.inl.inj heq)).1

/-- The union `A_0 ∪ A_1 ∪ A_2` of the three `(n / 3)`-element core parts. -/
def coreGround (n : ℕ) : Finset (ConstrVert n) :=
  partSet n 0 ∪ partSet n 1 ∪ partSet n 2

/-- Unfolding characterization of `coreGround`. -/
theorem coreGround_def (n : ℕ) : coreGround n = partSet n 0 ∪ partSet n 1 ∪ partSet n 2 := by
  rfl

/-- Every part `partSet n c` is contained in `coreGround n`. -/
theorem partSet_subset_coreGround (n : ℕ) (c : Fin 3) : partSet n c ⊆ coreGround n := by
  fin_cases c
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  · exact Finset.subset_union_right

/-- `coreGround n` is contained in `constrGround n`. -/
theorem coreGround_subset_constrGround (n : ℕ) : coreGround n ⊆ constrGround n :=
  fun _ _ ↦ Finset.mem_univ _

/-- Membership characterization for `coreGround n`: a vertex belongs to `A_0 ∪ A_1 ∪ A_2` if and
only if it has the form `Sum.inl (c, i)`. -/
@[grind =]
theorem mem_coreGround {n : ℕ} {v : ConstrVert n} :
    v ∈ coreGround n ↔ ∃ (c : Fin 3) (i : Fin (n / 3)), v = Sum.inl (c, i) := by
  constructor
  · intro hv
    simp only [coreGround, Finset.mem_union] at hv
    rcases hv with (hv | hv) | hv
    · obtain ⟨i, rfl⟩ := mem_partSet.1 hv; exact ⟨0, i, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_partSet.1 hv; exact ⟨1, i, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_partSet.1 hv; exact ⟨2, i, rfl⟩
  · rintro ⟨c, i, rfl⟩
    exact partSet_subset_coreGround n c (mem_partSet.2 ⟨i, rfl⟩)

/-- No `Sum.inr` vertex belongs to `partSet n c`. -/
@[simp]
theorem inr_notMem_partSet {n : ℕ} (c : Fin 3) (r : Fin (n % 3)) :
    (Sum.inr r : ConstrVert n) ∉ partSet n c := by
  simp [mem_partSet]

/-- No `Sum.inr` vertex belongs to `coreGround n`. -/
@[simp]
theorem inr_notMem_coreGround {n : ℕ} (r : Fin (n % 3)) :
    (Sum.inr r : ConstrVert n) ∉ coreGround n := by
  simp [mem_coreGround]

/-- Exact cardinality `|A_0 ∪ A_1 ∪ A_2| = 3 * (n / 3)` of `coreGround n`. -/
@[simp, grind =]
theorem card_coreGround (n : ℕ) : (coreGround n).card = 3 * (n / 3) := by
  have hd01 : Disjoint (partSet n 0) (partSet n 1) := disjoint_partSet (by decide)
  have hd012 : Disjoint (partSet n 0 ∪ partSet n 1) (partSet n 2) :=
    Finset.disjoint_union_left.2 ⟨disjoint_partSet (by decide), disjoint_partSet (by decide)⟩
  rw [coreGround, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
    card_partSet, card_partSet, card_partSet]
  ring

/-- `ZMod (n / 3)`-indexed embedding into the `c`-th part `A_c` when `n / 3 ≠ 0`. -/
def partEmb (n : ℕ) [NeZero (n / 3)] (c : Fin 3) : ZMod (n / 3) ↪ ConstrVert n where
  toFun i := Sum.inl (c, ⟨i.val, ZMod.val_lt i⟩)
  inj' _ _ h := ZMod.val_injective (n / 3) (Fin.ext_iff.1 (Prod.mk.inj (Sum.inl.inj h)).2)

/-- Applying `partEmb n c` at `i : ZMod (n / 3)`. -/
theorem partEmb_apply (n : ℕ) [NeZero (n / 3)] (c : Fin 3) (i : ZMod (n / 3)) :
    partEmb n c i = Sum.inl (c, ⟨i.val, ZMod.val_lt i⟩) := by
  rfl

/-- Equality of `partEmb` values across parts holds if and only if both the part indices and the
`ZMod (n / 3)` indices agree. -/
@[simp, grind =]
theorem partEmb_eq_partEmb_iff {n : ℕ} [NeZero (n / 3)] {c₁ c₂ : Fin 3} {i₁ i₂ : ZMod (n / 3)} :
    partEmb n c₁ i₁ = partEmb n c₂ i₂ ↔ c₁ = c₂ ∧ i₁ = i₂ := by
  constructor
  · intro h
    obtain ⟨hc, hi⟩ := Prod.mk.inj (Sum.inl.inj h)
    exact ⟨hc, ZMod.val_injective (n / 3) (Fin.ext_iff.1 hi)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Mapping `Finset.univ` along `partEmb n c` yields `partSet n c`. -/
@[simp, grind =]
theorem map_univ_partEmb (n : ℕ) [NeZero (n / 3)] (c : Fin 3) :
    (Finset.univ : Finset (ZMod (n / 3))).map (partEmb n c) = partSet n c := by
  ext v
  simp only [Finset.mem_map, Finset.mem_univ, true_and, mem_partSet, partEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.val, ZMod.val_lt i⟩, rfl⟩
  · rintro ⟨⟨m, hm⟩, rfl⟩
    exact ⟨(m : ZMod (n / 3)), by simp [ZMod.val_natCast_of_lt hm]⟩

/-- Membership of `partEmb n c₁ i` in `partSet n c₂` holds if and only if `c₁ = c₂`. -/
@[simp, grind =]
theorem partEmb_mem_partSet_iff {n : ℕ} [NeZero (n / 3)] {c₁ c₂ : Fin 3} {i : ZMod (n / 3)} :
    partEmb n c₁ i ∈ partSet n c₂ ↔ c₁ = c₂ := by
  rw [← map_univ_partEmb n c₂, Finset.mem_map]
  simp [eq_comm]

/-- Every image of `partEmb n c` lies in `coreGround n`. -/
@[simp]
theorem partEmb_mem_coreGround (n : ℕ) [NeZero (n / 3)] (c : Fin 3) (i : ZMod (n / 3)) :
    partEmb n c i ∈ coreGround n :=
  partSet_subset_coreGround n c (partEmb_mem_partSet_iff.2 rfl)

/-- The single extra vertex `∞` in `ConstrVert n` when `n % 3 = 1`. -/
def inftyVert {n : ℕ} (h : n % 3 = 1) : ConstrVert n :=
  Sum.inr ⟨0, by omega⟩

/-- The first extra vertex `∞_1` in `ConstrVert n` when `n % 3 = 2`. -/
def inftyOneVert {n : ℕ} (h : n % 3 = 2) : ConstrVert n :=
  Sum.inr ⟨0, by omega⟩

/-- The second extra vertex `∞_2` in `ConstrVert n` when `n % 3 = 2`. -/
def inftyTwoVert {n : ℕ} (h : n % 3 = 2) : ConstrVert n :=
  Sum.inr ⟨1, by omega⟩

/-- The two extra vertices `∞_1` and `∞_2` for `n % 3 = 2` are distinct. -/
@[simp]
theorem inftyOneVert_ne_inftyTwoVert {n : ℕ} (h : n % 3 = 2) :
    inftyOneVert h ≠ inftyTwoVert h := by
  simp [inftyOneVert, inftyTwoVert]

/-- Symmetry form `∞_2 ≠ ∞_1` for `n % 3 = 2`. -/
@[simp]
theorem inftyTwoVert_ne_inftyOneVert {n : ℕ} (h : n % 3 = 2) :
    inftyTwoVert h ≠ inftyOneVert h :=
  (inftyOneVert_ne_inftyTwoVert h).symm

/-- `∞` is distinct from every `partEmb` vertex. -/
@[simp] theorem inftyVert_ne_partEmb {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 1) (c : Fin 3)
    (i : ZMod (n / 3)) : inftyVert h ≠ partEmb n c i := by simp [inftyVert, partEmb_apply]

/-- Every `partEmb` vertex is distinct from `∞`. -/
@[simp] theorem partEmb_ne_inftyVert {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 1) (c : Fin 3)
    (i : ZMod (n / 3)) : partEmb n c i ≠ inftyVert h := (inftyVert_ne_partEmb h c i).symm

/-- `∞_1` is distinct from every `partEmb` vertex. -/
@[simp] theorem inftyOneVert_ne_partEmb {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 2) (c : Fin 3)
    (i : ZMod (n / 3)) : inftyOneVert h ≠ partEmb n c i := by simp [inftyOneVert, partEmb_apply]

/-- Every `partEmb` vertex is distinct from `∞_1`. -/
@[simp] theorem partEmb_ne_inftyOneVert {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 2) (c : Fin 3)
    (i : ZMod (n / 3)) : partEmb n c i ≠ inftyOneVert h := (inftyOneVert_ne_partEmb h c i).symm

/-- `∞_2` is distinct from every `partEmb` vertex. -/
@[simp] theorem inftyTwoVert_ne_partEmb {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 2) (c : Fin 3)
    (i : ZMod (n / 3)) : inftyTwoVert h ≠ partEmb n c i := by simp [inftyTwoVert, partEmb_apply]

/-- Every `partEmb` vertex is distinct from `∞_2`. -/
@[simp] theorem partEmb_ne_inftyTwoVert {n : ℕ} [NeZero (n / 3)] (h : n % 3 = 2) (c : Fin 3)
    (i : ZMod (n / 3)) : partEmb n c i ≠ inftyTwoVert h := (inftyTwoVert_ne_partEmb h c i).symm

/-- `inftyVert h` belongs to `constrGround n`. -/
theorem inftyVert_mem_constrGround {n : ℕ} (h : n % 3 = 1) : inftyVert h ∈ constrGround n :=
  Finset.mem_univ _

/-- `inftyOneVert h` belongs to `constrGround n`. -/
theorem inftyOneVert_mem_constrGround {n : ℕ} (h : n % 3 = 2) : inftyOneVert h ∈ constrGround n :=
  Finset.mem_univ _

/-- `inftyTwoVert h` belongs to `constrGround n`. -/
theorem inftyTwoVert_mem_constrGround {n : ℕ} (h : n % 3 = 2) : inftyTwoVert h ∈ constrGround n :=
  Finset.mem_univ _

/-- `inftyVert h` does not belong to `partSet n c`. -/
@[simp]
theorem inftyVert_notMem_partSet {n : ℕ} (h : n % 3 = 1) (c : Fin 3) :
    inftyVert h ∉ partSet n c := by simp [inftyVert]

/-- `inftyVert h` does not belong to `coreGround n`. -/
@[simp]
theorem inftyVert_notMem_coreGround {n : ℕ} (h : n % 3 = 1) : inftyVert h ∉ coreGround n := by
  simp [inftyVert]

/-- `inftyOneVert h` does not belong to `partSet n c`. -/
@[simp]
theorem inftyOneVert_notMem_partSet {n : ℕ} (h : n % 3 = 2) (c : Fin 3) :
    inftyOneVert h ∉ partSet n c := by simp [inftyOneVert]

/-- `inftyOneVert h` does not belong to `coreGround n`. -/
@[simp]
theorem inftyOneVert_notMem_coreGround {n : ℕ} (h : n % 3 = 2) :
    inftyOneVert h ∉ coreGround n := by simp [inftyOneVert]

/-- `inftyTwoVert h` does not belong to `partSet n c`. -/
@[simp]
theorem inftyTwoVert_notMem_partSet {n : ℕ} (h : n % 3 = 2) (c : Fin 3) :
    inftyTwoVert h ∉ partSet n c := by simp [inftyTwoVert]

/-- `inftyTwoVert h` does not belong to `coreGround n`. -/
@[simp]
theorem inftyTwoVert_notMem_coreGround {n : ℕ} (h : n % 3 = 2) :
    inftyTwoVert h ∉ coreGround n := by simp [inftyTwoVert]

/-- When `n % 3 = 0`, `coreGround n` is the entire ground set `constrGround n`. -/
theorem coreGround_eq_constrGround_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) :
    coreGround n = constrGround n := by
  ext v; rcases v with ⟨c, i⟩ | ⟨r, hr⟩
  · simp [mem_coreGround]
  · omega

/-- Classification of vertices outside `coreGround n` when `n % 3 = 0` (none exist). -/
theorem notMem_coreGround_iff_of_mod_eq_zero {n : ℕ} (h : n % 3 = 0) {v : ConstrVert n} :
    v ∉ coreGround n ↔ False := by
  rw [coreGround_eq_constrGround_of_mod_eq_zero h]; simp

/-- Classification of vertices outside `coreGround n` when `n % 3 = 1`: the unique such vertex is
`inftyVert h`. -/
theorem notMem_coreGround_iff_of_mod_eq_one {n : ℕ} (h : n % 3 = 1) {v : ConstrVert n} :
    v ∉ coreGround n ↔ v = inftyVert h := by
  rcases v with ⟨c, i⟩ | ⟨r, hr⟩
  · simp [mem_coreGround, inftyVert]
  · obtain rfl : r = 0 := by omega
    simp [inftyVert]

/-- Classification of vertices outside `coreGround n` when `n % 3 = 2`: the only such vertices are
`inftyOneVert h` and `inftyTwoVert h`. -/
theorem notMem_coreGround_iff_of_mod_eq_two {n : ℕ} (h : n % 3 = 2) {v : ConstrVert n} :
    v ∉ coreGround n ↔ v = inftyOneVert h ∨ v = inftyTwoVert h := by
  rcases v with ⟨c, i⟩ | ⟨r, hr⟩
  · simp [mem_coreGround, inftyOneVert, inftyTwoVert]
  · rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp [inftyOneVert, inftyTwoVert]

end VertexSet

/-! ### Red triples, blue triples, and exact cardinality -/

section Triples

/-- The family of red triples on `ConstrVert n`: for `3 ≤ n`, the union of
`bipHypergraph (partEmb n c) (partEmb n (c + 1))` over `c : Fin 3`; for `n < 3`, empty. -/
def redTriples (n : ℕ) : Finset (Finset (ConstrVert n)) :=
  if h : 3 ≤ n then
    have : NeZero (n / 3) := ⟨by omega⟩
    (Finset.univ : Finset (Fin 3)).biUnion
      (fun c ↦ bipHypergraph (partEmb n c) (partEmb n (c + 1)))
  else
    ∅

/-- When `n < 3`, `redTriples n` is empty. -/
@[simp, grind =]
theorem redTriples_of_lt_three {n : ℕ} (h : n < 3) : redTriples n = ∅ := by
  have hn : ¬ 3 ≤ n := by omega
  simp [redTriples, hn]

/-- When `n / 3 ≠ 0`, `redTriples n` is the union of the three cyclic bipartite hypergraphs
`bipHypergraph (partEmb n c) (partEmb n (c + 1))`. -/
theorem redTriples_eq_biUnion (n : ℕ) [NeZero (n / 3)] :
    redTriples n =
      (Finset.univ : Finset (Fin 3)).biUnion
        (fun c ↦ bipHypergraph (partEmb n c) (partEmb n (c + 1))) := by
  have h0 : n / 3 ≠ 0 := NeZero.ne (n / 3)
  have h3 : 3 ≤ n := by omega
  simp [redTriples, h3]

/-- Membership characterization for `redTriples n` when `n / 3 ≠ 0`. -/
@[simp, grind =]
theorem mem_redTriples {n : ℕ} [NeZero (n / 3)] {e : Finset (ConstrVert n)} :
    e ∈ redTriples n ↔
      ∃ c : Fin 3, e ∈ bipHypergraph (partEmb n c) (partEmb n (c + 1)) := by
  rw [redTriples_eq_biUnion, Finset.mem_biUnion]
  simp

/-- Each cyclic bipartite family `bipHypergraph (partEmb n c) (partEmb n (c + 1))` is contained in
`redTriples n`. -/
theorem bipHypergraph_partEmb_subset_redTriples (n : ℕ) [NeZero (n / 3)] (c : Fin 3) :
    bipHypergraph (partEmb n c) (partEmb n (c + 1)) ⊆ redTriples n :=
  fun _ he ↦ mem_redTriples.2 ⟨c, he⟩

/-- Every red triple is a `3`-element subset of `coreGround n`. -/
theorem redTriples_subset_powersetCard_coreGround (n : ℕ) :
    redTriples n ⊆ (coreGround n).powersetCard 3 := by
  by_cases h3 : 3 ≤ n
  · have : NeZero (n / 3) := ⟨by omega⟩
    intro e he
    obtain ⟨c, hec⟩ := mem_redTriples.1 he
    have hne : c ≠ c + 1 := by fin_cases c <;> decide
    have hdisj : Disjoint (Finset.univ.map (partEmb n c))
        (Finset.univ.map (partEmb n (c + 1))) := by
      rw [map_univ_partEmb, map_univ_partEmb]
      exact disjoint_partSet hne
    have hpow := bipHypergraph_subset_powersetCard hdisj hec
    rw [map_univ_partEmb, map_univ_partEmb] at hpow
    have hsub : partSet n c ∪ partSet n (c + 1) ⊆ coreGround n :=
      Finset.union_subset (partSet_subset_coreGround n c) (partSet_subset_coreGround n (c + 1))
    exact Finset.powersetCard_mono hsub hpow
  · rw [redTriples_of_lt_three (by omega)]
    exact Finset.empty_subset _

/-- Pairwise disjointness of the three cyclic bipartite hypergraphs `H(A_c, A_{c+1})`: any edge in
`H(A_c, A_{c+1})` contains two distinct vertices of `A_c` and one of `A_{c+1}`, uniquely
determining `c`. -/
theorem disjoint_bipHypergraph_partEmb (n : ℕ) [NeZero (n / 3)] {c₁ c₂ : Fin 3} (hne : c₁ ≠ c₂) :
    Disjoint (bipHypergraph (partEmb n c₁) (partEmb n (c₁ + 1)))
      (bipHypergraph (partEmb n c₂) (partEmb n (c₂ + 1))) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have extract : ∀ {c : Fin 3}, e ∈ bipHypergraph (partEmb n c) (partEmb n (c + 1)) →
      ∃ i j s : ZMod (n / 3), i ≠ j ∧
        e = {partEmb n c i, partEmb n c j, partEmb n (c + 1) s} := by
    intro c hec
    obtain ⟨i, j, hij, rfl | rfl⟩ := mem_bipHypergraph.1 hec
    · exact ⟨i, j, i + j, hij, rfl⟩
    · exact ⟨i, j, i + j + 1, hij, rfl⟩
  obtain ⟨i₁, j₁, s₁, hij₁, heq₁⟩ := extract he₁
  obtain ⟨i₂, j₂, s₂, -, heq₂⟩ := extract he₂
  have hi_mem : partEmb n c₁ i₁ ∈ ({partEmb n c₂ i₂, partEmb n c₂ j₂, partEmb n (c₂ + 1) s₂} :
      Finset (ConstrVert n)) :=
    heq₂ ▸ heq₁ ▸ Finset.mem_insert_self _ _
  have hj_mem : partEmb n c₁ j₁ ∈ ({partEmb n c₂ i₂, partEmb n c₂ j₂, partEmb n (c₂ + 1) s₂} :
      Finset (ConstrVert n)) :=
    heq₂ ▸ heq₁ ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hi_eq : partEmb n c₁ i₁ = partEmb n (c₂ + 1) s₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
    rcases hi_mem with h | h | h
    · exact absurd (partEmb_eq_partEmb_iff.1 h).1 hne
    · exact absurd (partEmb_eq_partEmb_iff.1 h).1 hne
    · exact h
  have hj_eq : partEmb n c₁ j₁ = partEmb n (c₂ + 1) s₂ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h | h | h
    · exact absurd (partEmb_eq_partEmb_iff.1 h).1 hne
    · exact absurd (partEmb_eq_partEmb_iff.1 h).1 hne
    · exact h
  exact hij₁ ((partEmb n c₁).injective (hi_eq.trans hj_eq.symm))

/-- Exact cardinality `|redTriples n| = 3 * (n / 3) * (n / 3 - 1)` for all `n : ℕ`. -/
@[simp, grind =]
theorem card_redTriples (n : ℕ) : (redTriples n).card = 3 * (n / 3) * (n / 3 - 1) := by
  by_cases h3 : 3 ≤ n
  · have : NeZero (n / 3) := ⟨by omega⟩
    rw [redTriples_eq_biUnion, Finset.card_biUnion]
    · have hterm : ∀ c : Fin 3,
          (bipHypergraph (partEmb n c) (partEmb n (c + 1))).card = (n / 3) * (n / 3 - 1) := by
        intro c
        have hne : c ≠ c + 1 := by fin_cases c <;> decide
        have hdisj : Disjoint (Finset.univ.map (partEmb n c))
            (Finset.univ.map (partEmb n (c + 1))) := by
          rw [map_univ_partEmb, map_univ_partEmb]
          exact disjoint_partSet hne
        exact card_bipHypergraph hdisj
      simp [hterm, mul_assoc]
    · intro c₁ _ c₂ _ hne
      exact disjoint_bipHypergraph_partEmb n hne
  · have h0 : n / 3 = 0 := by omega
    rw [redTriples_of_lt_three (by omega), h0]
    simp

/-- Cyclic index shift on `ZMod k` used by the `n % 3 = 1` blue triples: the identity for
`c = 0, 1`, and `+ 1` for `c = 2`. -/
def blueShiftEquiv (k : ℕ) (c : Fin 3) : ZMod k ≃ ZMod k :=
  if c = 2 then Equiv.addRight 1 else Equiv.refl (ZMod k)

/-- At `c = 0`, `blueShiftEquiv` acts as the identity. -/
@[simp, grind =]
theorem blueShiftEquiv_zero (k : ℕ) (i : ZMod k) : blueShiftEquiv k 0 i = i := by rfl

/-- At `c = 1`, `blueShiftEquiv` acts as the identity. -/
@[simp, grind =]
theorem blueShiftEquiv_one (k : ℕ) (i : ZMod k) : blueShiftEquiv k 1 i = i := by rfl

/-- At `c = 2`, `blueShiftEquiv` shifts by `+ 1`. -/
@[simp, grind =]
theorem blueShiftEquiv_two (k : ℕ) (i : ZMod k) : blueShiftEquiv k 2 i = i + 1 := by rfl

/-- The family of blue triples on `ConstrVert n` defined by `n mod 3` for `3 ≤ n` (and empty for
`n < 3`). -/
def blueTriples (n : ℕ) : Finset (Finset (ConstrVert n)) :=
  if h3 : 3 ≤ n then
    have : NeZero (n / 3) := ⟨by omega⟩
    if h0 : n % 3 = 0 then
      (Finset.univ : Finset (ZMod (n / 3))).image
        (fun i ↦ {partEmb n 0 i, partEmb n 1 i, partEmb n 2 i})
    else if h1 : n % 3 = 1 then
      (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 0 i, partEmb n 1 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 1 i, partEmb n 2 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 2 i, partEmb n 0 (i + 1)})
    else
      have h2 : n % 3 = 2 := by omega
      (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, partEmb n 0 i, partEmb n 1 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, partEmb n 1 i, partEmb n 2 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyTwoVert h2, partEmb n 2 i, partEmb n 0 (i + 1)}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyTwoVert h2, partEmb n 0 i, partEmb n 1 (i + 1)}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, inftyTwoVert h2, partEmb n 2 i})
  else
    ∅

/-- When `n < 3`, `blueTriples n` is empty. -/
@[simp, grind =]
theorem blueTriples_of_lt_three {n : ℕ} (h : n < 3) : blueTriples n = ∅ := by
  have hn : ¬ 3 ≤ n := by omega
  simp [blueTriples, hn]

/-- Explicit formula for `blueTriples n` when `n % 3 = 0` and `n / 3 ≠ 0`. -/
theorem blueTriples_of_mod_eq_zero {n : ℕ} [NeZero (n / 3)] (h0 : n % 3 = 0) :
    blueTriples n =
      (Finset.univ : Finset (ZMod (n / 3))).image
        (fun i ↦ {partEmb n 0 i, partEmb n 1 i, partEmb n 2 i}) := by
  have hne : n / 3 ≠ 0 := NeZero.ne (n / 3)
  have h3 : 3 ≤ n := by omega
  simp [blueTriples, h3, h0]

/-- Explicit formula for `blueTriples n` when `n % 3 = 1` and `n / 3 ≠ 0`. -/
theorem blueTriples_of_mod_eq_one {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1) :
    blueTriples n =
      (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 0 i, partEmb n 1 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 1 i, partEmb n 2 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyVert h1, partEmb n 2 i, partEmb n 0 (i + 1)}) := by
  have hne : n / 3 ≠ 0 := NeZero.ne (n / 3)
  have h3 : 3 ≤ n := by omega
  simp [blueTriples, h3, h1]

/-- Explicit formula for `blueTriples n` when `n % 3 = 2` and `n / 3 ≠ 0`. -/
theorem blueTriples_of_mod_eq_two {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) :
    blueTriples n =
      (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, partEmb n 0 i, partEmb n 1 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, partEmb n 1 i, partEmb n 2 i}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyTwoVert h2, partEmb n 2 i, partEmb n 0 (i + 1)}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyTwoVert h2, partEmb n 0 i, partEmb n 1 (i + 1)}) ∪
        (Finset.univ : Finset (ZMod (n / 3))).image
          (fun i ↦ {inftyOneVert h2, inftyTwoVert h2, partEmb n 2 i}) := by
  have hne : n / 3 ≠ 0 := NeZero.ne (n / 3)
  have h3 : 3 ≤ n := by omega
  have h0 : n % 3 ≠ 0 := by omega
  have h1 : n % 3 ≠ 1 := by omega
  simp [blueTriples, h3, h0, h1]

/-- Membership of `{u_i, v_i, w_i}` in `blueTriples n` when `n % 3 = 0`. -/
theorem blue_triple_mem_of_mod_eq_zero {n : ℕ} [NeZero (n / 3)] (h0 : n % 3 = 0)
    (i : ZMod (n / 3)) :
    ({partEmb n 0 i, partEmb n 1 i, partEmb n 2 i} : Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_zero h0]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- Uniform membership of `{∞, a_{c, i}, a_{c+1, blueShiftEquiv c i}}` in `blueTriples n` for all
`c : Fin 3` and `i : ZMod (n / 3)` when `n % 3 = 1`. -/
theorem blueShift_triple_mem_blueTriples {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1) (c : Fin 3)
    (i : ZMod (n / 3)) :
    ({inftyVert h1, partEmb n c i, partEmb n (c + 1) (blueShiftEquiv (n / 3) c i)} :
      Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_one h1]
  fin_cases c
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Uniform image characterization of `blueTriples n` when `n % 3 = 1`. -/
theorem blueTriples_eq_image_blueShiftEquiv {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1) :
    blueTriples n =
      (Finset.univ : Finset (Fin 3 × ZMod (n / 3))).image (fun p ↦
        ({inftyVert h1, partEmb n p.1 p.2,
          partEmb n (p.1 + 1) (blueShiftEquiv (n / 3) p.1 p.2)} : Finset (ConstrVert n))) := by
  ext e; constructor
  · intro he
    rw [blueTriples_of_mod_eq_one h1] at he
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Finset.mem_image.2 ⟨(0, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(1, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(2, i), Finset.mem_univ _, rfl⟩
  · intro he
    obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.1 he
    exact blueShift_triple_mem_blueTriples h1 c i

/-- Membership of `{∞_1, u_i, v_i}` in `blueTriples n` when `n % 3 = 2`. -/
theorem blue_triple_inftyOne_zero_one_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    (i : ZMod (n / 3)) :
    ({inftyOneVert h2, partEmb n 0 i, partEmb n 1 i} : Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_two h2]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))

/-- Membership of `{∞_1, v_i, w_i}` in `blueTriples n` when `n % 3 = 2`. -/
theorem blue_triple_inftyOne_one_two_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    (i : ZMod (n / 3)) :
    ({inftyOneVert h2, partEmb n 1 i, partEmb n 2 i} : Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_two h2]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))

/-- Membership of `{∞_2, w_i, u_{i+1}}` in `blueTriples n` when `n % 3 = 2`. -/
theorem blue_triple_inftyTwo_two_zero_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    (i : ZMod (n / 3)) :
    ({inftyTwoVert h2, partEmb n 2 i, partEmb n 0 (i + 1)} :
      Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_two h2]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

/-- Membership of `{∞_2, u_i, v_{i+1}}` in `blueTriples n` when `n % 3 = 2`. -/
theorem blue_triple_inftyTwo_zero_one_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    (i : ZMod (n / 3)) :
    ({inftyTwoVert h2, partEmb n 0 i, partEmb n 1 (i + 1)} :
      Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_two h2]
  exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Membership of `{∞_1, ∞_2, w_i}` in `blueTriples n` when `n % 3 = 2`. -/
theorem blue_triple_inftyOne_inftyTwo_two_mem {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2)
    (i : ZMod (n / 3)) :
    ({inftyOneVert h2, inftyTwoVert h2, partEmb n 2 i} :
      Finset (ConstrVert n)) ∈ blueTriples n := by
  rw [blueTriples_of_mod_eq_two h2]
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private def blueTripleModTwo {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) :
    Fin 5 × ZMod (n / 3) → Finset (ConstrVert n)
  | (0, i) => {inftyOneVert h2, partEmb n 0 i, partEmb n 1 i}
  | (1, i) => {inftyOneVert h2, partEmb n 1 i, partEmb n 2 i}
  | (2, i) => {inftyTwoVert h2, partEmb n 2 i, partEmb n 0 (i + 1)}
  | (3, i) => {inftyTwoVert h2, partEmb n 0 i, partEmb n 1 (i + 1)}
  | (4, i) => {inftyOneVert h2, inftyTwoVert h2, partEmb n 2 i}

private lemma blueTriples_eq_image_modTwo {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) :
    blueTriples n =
      (Finset.univ : Finset (Fin 5 × ZMod (n / 3))).image (blueTripleModTwo h2) := by
  ext e; constructor
  · intro he
    rw [blueTriples_of_mod_eq_two h2] at he
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact Finset.mem_image.2 ⟨(0, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(1, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(2, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(3, i), Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.2 ⟨(4, i), Finset.mem_univ _, rfl⟩
  · intro he
    obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 he
    fin_cases t
    · exact blue_triple_inftyOne_zero_one_mem h2 i
    · exact blue_triple_inftyOne_one_two_mem h2 i
    · exact blue_triple_inftyTwo_two_zero_mem h2 i
    · exact blue_triple_inftyTwo_zero_one_mem h2 i
    · exact blue_triple_inftyOne_inftyTwo_two_mem h2 i

private lemma triple_mem_powersetCard_constrGround {n : ℕ} {x y z : ConstrVert n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x, y, z} : Finset (ConstrVert n)) ∈ (constrGround n).powersetCard 3 := by
  rw [Finset.mem_powersetCard]
  refine ⟨fun _ _ ↦ mem_constrGround n _, ?_⟩
  have hx : x ∉ ({y, z} : Finset (ConstrVert n)) := by simp [hxy, hxz]
  rw [Finset.card_insert_of_notMem hx, Finset.card_pair hyz]

/-- Every blue triple is a `3`-element subset of `constrGround n`. -/
theorem blueTriples_subset_powersetCard (n : ℕ) :
    blueTriples n ⊆ (constrGround n).powersetCard 3 := by
  by_cases h3 : 3 ≤ n
  · have : NeZero (n / 3) := ⟨by omega⟩
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · rw [blueTriples_of_mod_eq_zero h0]; intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact triple_mem_powersetCard_constrGround (by simp) (by simp) (by simp)
    · rw [blueTriples_eq_image_blueShiftEquiv h1]; intro e he
      obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.1 he
      have hc : c ≠ c + 1 := by fin_cases c <;> decide
      exact triple_mem_powersetCard_constrGround (inftyVert_ne_partEmb h1 c i)
        (inftyVert_ne_partEmb h1 (c + 1) _) (fun h ↦ hc (partEmb_eq_partEmb_iff.1 h).1)
    · rw [blueTriples_eq_image_modTwo h2]; intro e he
      obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 he
      fin_cases t <;> exact triple_mem_powersetCard_constrGround (by simp) (by simp) (by simp)
  · rw [blueTriples_of_lt_three (by omega)]; exact Finset.empty_subset _

/-- Disjointness of `redTriples n` and `blueTriples n` for all `n : ℕ`. -/
theorem disjoint_redTriples_blueTriples (n : ℕ) : Disjoint (redTriples n) (blueTriples n) := by
  by_cases h3 : 3 ≤ n
  · have : NeZero (n / 3) := ⟨by omega⟩
    rw [Finset.disjoint_left]; intro e hred hblue
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · rw [blueTriples_of_mod_eq_zero h0] at hblue
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hblue
      obtain ⟨c, hec⟩ := mem_redTriples.1 hred
      obtain ⟨a, b, hab, heq⟩ := mem_bipHypergraph.1 hec
      have hpair : partEmb n c a ∈ ({partEmb n 0 i, partEmb n 1 i, partEmb n 2 i} :
            Finset (ConstrVert n)) ∧
          partEmb n c b ∈ ({partEmb n 0 i, partEmb n 1 i, partEmb n 2 i} :
            Finset (ConstrVert n)) := by
        rcases heq with heq | heq <;>
          exact ⟨heq ▸ Finset.mem_insert_self _ _,
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      obtain ⟨ha, hb⟩ := hpair
      fin_cases c <;> simp at ha hb <;> exact hab (ha.trans hb.symm)
    · have hsub := (Finset.mem_powersetCard.1 (redTriples_subset_powersetCard_coreGround n hred)).1
      rw [blueTriples_eq_image_blueShiftEquiv h1] at hblue
      obtain ⟨⟨c, i⟩, -, rfl⟩ := Finset.mem_image.1 hblue
      exact inftyVert_notMem_coreGround h1 (hsub (Finset.mem_insert_self _ _))
    · have hsub := (Finset.mem_powersetCard.1 (redTriples_subset_powersetCard_coreGround n hred)).1
      rw [blueTriples_eq_image_modTwo h2] at hblue
      obtain ⟨⟨t, i⟩, -, rfl⟩ := Finset.mem_image.1 hblue
      fin_cases t <;>
        first
        | exact inftyOneVert_notMem_coreGround h2 (hsub (Finset.mem_insert_self _ _))
        | exact inftyTwoVert_notMem_coreGround h2 (hsub (Finset.mem_insert_self _ _))
  · rw [redTriples_of_lt_three (by omega)]; exact Finset.disjoint_empty_left _

private lemma injective_blueShift_triple {n : ℕ} [NeZero (n / 3)] (h1 : n % 3 = 1) :
    Function.Injective (fun p : Fin 3 × ZMod (n / 3) ↦
      ({inftyVert h1, partEmb n p.1 p.2,
        partEmb n (p.1 + 1) (blueShiftEquiv (n / 3) p.1 p.2)} : Finset (ConstrVert n))) := by
  rintro ⟨c₁, i₁⟩ ⟨c₂, i₂⟩ heq
  dsimp only at heq
  have hmem_part : ∀ (c d : Fin 3) (i : ZMod (n / 3)),
      Disjoint ({inftyVert h1, partEmb n c i,
          partEmb n (c + 1) (blueShiftEquiv (n / 3) c i)} : Finset (ConstrVert n))
        (partSet n d) ↔ c ≠ d ∧ c + 1 ≠ d := fun c d i ↦ by
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left,
      inftyVert_notMem_partSet, not_false_eq_true, partEmb_mem_partSet_iff, true_and]
  have hiff : ∀ d : Fin 3, (c₁ ≠ d ∧ c₁ + 1 ≠ d) ↔ (c₂ ≠ d ∧ c₂ + 1 ≠ d) := fun d ↦ by
    rw [← hmem_part c₁ d i₁, ← hmem_part c₂ d i₂, heq]
  have hc : c₁ = c₂ := by
    by_contra hne
    have h0 := hiff 0; have h1' := hiff 1; have h2' := hiff 2
    fin_cases c₁ <;> fin_cases c₂ <;> simp at hne h0 h1' h2'
  subst hc
  have hne_c : c₁ ≠ c₁ + 1 := by fin_cases c₁ <;> decide
  have hi_mem : partEmb n c₁ i₁ ∈
      ({inftyVert h1, partEmb n c₁ i₂,
        partEmb n (c₁ + 1) (blueShiftEquiv (n / 3) c₁ i₂)} : Finset (ConstrVert n)) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton, partEmb_ne_inftyVert,
    partEmb_eq_partEmb_iff, true_and, hne_c, false_and, false_or, or_false] at hi_mem
  exact Prod.ext rfl hi_mem

private lemma injective_blueTripleModTwo {n : ℕ} [NeZero (n / 3)] (h2 : n % 3 = 2) :
    Function.Injective (blueTripleModTwo h2) := by
  rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ heq
  have h_one : inftyOneVert h2 ∈ blueTripleModTwo h2 (t₁, i₁) ↔
      inftyOneVert h2 ∈ blueTripleModTwo h2 (t₂, i₂) := by rw [heq]
  have h_two : inftyTwoVert h2 ∈ blueTripleModTwo h2 (t₁, i₁) ↔
      inftyTwoVert h2 ∈ blueTripleModTwo h2 (t₂, i₂) := by rw [heq]
  have h_p0 : Disjoint (blueTripleModTwo h2 (t₁, i₁)) (partSet n 0) ↔
      Disjoint (blueTripleModTwo h2 (t₂, i₂)) (partSet n 0) := by rw [heq]
  have h_p1 : Disjoint (blueTripleModTwo h2 (t₁, i₁)) (partSet n 1) ↔
      Disjoint (blueTripleModTwo h2 (t₂, i₂)) (partSet n 1) := by rw [heq]
  have ht : t₁ = t₂ := by
    by_contra hne
    fin_cases t₁ <;> fin_cases t₂ <;>
      simp [blueTripleModTwo, Finset.disjoint_insert_left,
        Finset.disjoint_singleton_left] at hne h_one h_two h_p0 h_p1
  subst ht
  fin_cases t₁
  · exact Prod.ext rfl (by simpa [blueTripleModTwo] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) :
        partEmb n 0 i₁ ∈ blueTripleModTwo h2 (0, i₂)))
  · exact Prod.ext rfl (by simpa [blueTripleModTwo] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) :
        partEmb n 1 i₁ ∈ blueTripleModTwo h2 (1, i₂)))
  · exact Prod.ext rfl (by simpa [blueTripleModTwo] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) :
        partEmb n 2 i₁ ∈ blueTripleModTwo h2 (2, i₂)))
  · exact Prod.ext rfl (by simpa [blueTripleModTwo] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) :
        partEmb n 0 i₁ ∈ blueTripleModTwo h2 (3, i₂)))
  · exact Prod.ext rfl (by simpa [blueTripleModTwo] using
      (heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) :
        partEmb n 2 i₁ ∈ blueTripleModTwo h2 (4, i₂)))

/-- Exact cardinality of `blueTriples n` for all `n : ℕ`: `(2 * (n % 3) + 1) * (n / 3)` (i.e.,
`n / 3` when `n % 3 = 0`, `3 * (n / 3)` when `n % 3 = 1`, and `5 * (n / 3)` when `n % 3 = 2`). -/
@[simp, grind =]
theorem card_blueTriples (n : ℕ) : (blueTriples n).card = (2 * (n % 3) + 1) * (n / 3) := by
  by_cases h3 : 3 ≤ n
  · have : NeZero (n / 3) := ⟨by omega⟩
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · have hcard : (blueTriples n).card = n / 3 := by
        rw [blueTriples_of_mod_eq_zero h0, Finset.card_image_of_injective]
        · simp [ZMod.card]
        · intro i₁ i₂ heq; dsimp only at heq
          simpa using (heq ▸ Finset.mem_insert_self _ _ :
            partEmb n 0 i₁ ∈ ({partEmb n 0 i₂, partEmb n 1 i₂, partEmb n 2 i₂} :
              Finset (ConstrVert n)))
      rw [hcard, h0]; ring
    · have hcard : (blueTriples n).card = 3 * (n / 3) := by
        rw [blueTriples_eq_image_blueShiftEquiv h1,
          Finset.card_image_of_injective _ (injective_blueShift_triple h1)]
        simp [ZMod.card]
      rw [hcard, h1]
    · have hcard : (blueTriples n).card = 5 * (n / 3) := by
        rw [blueTriples_eq_image_modTwo h2,
          Finset.card_image_of_injective _ (injective_blueTripleModTwo h2)]
        simp [ZMod.card]
      rw [hcard, h2]
  · have h0 : n / 3 = 0 := by omega
    have hemp : (blueTriples n).card = 0 := by rw [blueTriples_of_lt_three (by omega)]; rfl
    rw [hemp, h0]; ring

/-- Cardinality of `blueTriples n` when `n % 3 = 0`. -/
theorem card_blueTriples_of_mod_eq_zero {n : ℕ} (h0 : n % 3 = 0) :
    (blueTriples n).card = n / 3 := by rw [card_blueTriples, h0]; ring

/-- Cardinality of `blueTriples n` when `n % 3 = 1`. -/
theorem card_blueTriples_of_mod_eq_one {n : ℕ} (h1 : n % 3 = 1) :
    (blueTriples n).card = 3 * (n / 3) := by rw [card_blueTriples, h1]

/-- Cardinality of `blueTriples n` when `n % 3 = 2`. -/
theorem card_blueTriples_of_mod_eq_two {n : ℕ} (h2 : n % 3 = 2) :
    (blueTriples n).card = 5 * (n / 3) := by rw [card_blueTriples, h2]

/-- The full `d = 3` extremal hyperedge family `E = redTriples n ∪ blueTriples n` on
`constrGround n`. -/
def constrTriples (n : ℕ) : Finset (Finset (ConstrVert n)) :=
  redTriples n ∪ blueTriples n

/-- Unfolding characterization of `constrTriples`. -/
theorem constrTriples_def (n : ℕ) : constrTriples n = redTriples n ∪ blueTriples n := by rfl

/-- Every red triple belongs to `constrTriples n`. -/
theorem redTriples_subset_constrTriples (n : ℕ) : redTriples n ⊆ constrTriples n :=
  Finset.subset_union_left

/-- Every blue triple belongs to `constrTriples n`. -/
theorem blueTriples_subset_constrTriples (n : ℕ) : blueTriples n ⊆ constrTriples n :=
  Finset.subset_union_right

/-- Every triple in `constrTriples n` is a `3`-element subset of `constrGround n`. -/
theorem constrTriples_subset_powersetCard (n : ℕ) :
    constrTriples n ⊆ (constrGround n).powersetCard 3 :=
  Finset.union_subset
    ((redTriples_subset_powersetCard_coreGround n).trans
      (Finset.powersetCard_mono (coreGround_subset_constrGround n)))
    (blueTriples_subset_powersetCard n)

private lemma card_constrTriples_sum (n : ℕ) :
    (constrTriples n).card = 3 * (n / 3) * (n / 3 - 1) + (2 * (n % 3) + 1) * (n / 3) := by
  rw [constrTriples, Finset.card_union_of_disjoint (disjoint_redTriples_blueTriples n),
    card_redTriples, card_blueTriples]

/-- Exact natural-number cardinality `|constrTriples n| = (n * (n - 2) + 2) / 3` for all `n : ℕ`. -/
@[simp, grind =]
theorem card_constrTriples (n : ℕ) : (constrTriples n).card = (n * (n - 2) + 2) / 3 := by
  rw [card_constrTriples_sum]
  by_cases h3 : 3 ≤ n
  · obtain ⟨m, hm⟩ : ∃ m, n / 3 = m + 1 := ⟨n / 3 - 1, by omega⟩
    obtain ⟨r, hr_eq, hr⟩ : ∃ r, n % 3 = r ∧ (r = 0 ∨ r = 1 ∨ r = 2) := ⟨n % 3, rfl, by omega⟩
    have hn : n = 3 * (m + 1) + r := by omega
    rw [hm, hr_eq]; simp only [Nat.add_sub_cancel]
    rcases hr with rfl | rfl | rfl
    · have hsub : n - 2 = 3 * m + 1 := by omega
      have hrew : n * (n - 2) + 2 = 3 * (3 * (m + 1) * m + (m + 1)) + 2 := by rw [hsub, hn]; ring
      rw [hrew]; omega
    · have hsub : n - 2 = 3 * m + 2 := by omega
      have hrew : n * (n - 2) + 2 = 3 * (3 * (m + 1) * m + 3 * (m + 1)) + 1 := by
        rw [hsub, hn]; ring
      rw [hrew]; omega
    · have hsub : n - 2 = 3 * m + 3 := by omega
      have hrew : n * (n - 2) + 2 = 3 * (3 * (m + 1) * m + 5 * (m + 1)) + 2 := by
        rw [hsub, hn]; ring
      rw [hrew]; omega
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide

/-- Exact ceiling cardinality `(|constrTriples n| : ℤ) = ⌈n(n - 2) / 3⌉` matching the `d = 3` lower
bound for all `n : ℕ`. -/
theorem card_constrTriples_eq_ceil (n : ℕ) :
    ((constrTriples n).card : ℤ) = ⌈((n : ℚ) * ((n : ℚ) - 2)) / 3⌉ := by
  by_cases h3 : 3 ≤ n
  · rw [card_constrTriples_sum]
    obtain ⟨m, hm⟩ : ∃ m, n / 3 = m + 1 := ⟨n / 3 - 1, by omega⟩
    obtain ⟨r, hr_eq, hr⟩ : ∃ r, n % 3 = r ∧ (r = 0 ∨ r = 1 ∨ r = 2) := ⟨n % 3, rfl, by omega⟩
    have hn : n = 3 * (m + 1) + r := by omega
    rw [hm, hr_eq]; symm; rw [Int.ceil_eq_iff]
    rcases hr with rfl | rfl | rfl <;> (rw [hn]; push_cast; constructor <;> linarith)
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> norm_num [card_constrTriples]

end Triples

/-! ### The red subgraph and case-exhaustion dichotomy -/

section RedSubgraph

/-- The red link subgraph `G_H(X)` on vertex set `coreGround n \ X = (A_0 ∪ A_1 ∪ A_2) \ X`. -/
def redGraph (n : ℕ) (X : Finset (ConstrVert n)) : SimpleGraph ↥(coreGround n \ X) :=
  linkGraph (coreGround n) (redTriples n) X

/-- Unfolding characterization of `redGraph`. -/
theorem redGraph_def (n : ℕ) (X : Finset (ConstrVert n)) :
    redGraph n X = linkGraph (coreGround n) (redTriples n) X := by
  rfl

/-- Adjacency characterization in `redGraph n X`. -/
@[simp, grind =]
theorem redGraph_adj {n : ℕ} {X : Finset (ConstrVert n)} {u v : ↥(coreGround n \ X)} :
    (redGraph n X).Adj u v ↔
      (u : ConstrVert n) ≠ (v : ConstrVert n) ∧
        ∃ x ∈ X, ({x, (u : ConstrVert n), (v : ConstrVert n)} : Finset (ConstrVert n)) ∈
          redTriples n := by
  rw [redGraph_def, linkGraph_adj]

private lemma union_partEmb_subset_coreGround (n : ℕ) [NeZero (n / 3)] (c : Fin 3) :
    Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1)) ⊆ coreGround n := by
  rw [map_univ_partEmb, map_univ_partEmb]
  exact Finset.union_subset (partSet_subset_coreGround n c) (partSet_subset_coreGround n (c + 1))

private lemma disjoint_map_partEmb_succ (n : ℕ) [NeZero (n / 3)] (c : Fin 3) :
    Disjoint (Finset.univ.map (partEmb n c)) (Finset.univ.map (partEmb n (c + 1))) := by
  rw [map_univ_partEmb, map_univ_partEmb]
  exact disjoint_partSet (by fin_cases c <;> decide)

private lemma lift_bip_reachable {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} {u v : ConstrVert n}
    (hu_bip : u ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
    (hv_bip : v ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
    (hu_core : u ∈ coreGround n \ X) (hv_core : v ∈ coreGround n \ X)
    (hr : (linkGraph (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1)))
        (bipHypergraph (partEmb n c) (partEmb n (c + 1))) X).Reachable
      ⟨u, hu_bip⟩ ⟨v, hv_bip⟩) :
    (redGraph n X).Reachable ⟨u, hu_core⟩ ⟨v, hv_core⟩ := by
  rw [redGraph_def]
  exact linkGraph_reachable_of_subset (union_partEmb_subset_coreGround n c)
    (bipHypergraph_partEmb_subset_redTriples n c) hu_bip hv_bip hu_core hv_core hr

/-- Reachability in the `c`-th bipartite link graph `G_{H(A_c, A_{c+1})}(X)` lifts to reachability
in `redGraph n X`. -/
theorem redGraph_reachable_of_bipHypergraph {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} {u v : ConstrVert n}
    (hu_bip : u ∈ (partSet n c ∪ partSet n (c + 1)) \ X)
    (hv_bip : v ∈ (partSet n c ∪ partSet n (c + 1)) \ X)
    (hu_core : u ∈ coreGround n \ X) (hv_core : v ∈ coreGround n \ X)
    (hr : (linkGraph (partSet n c ∪ partSet n (c + 1))
        (bipHypergraph (partEmb n c) (partEmb n (c + 1))) X).Reachable
      ⟨u, hu_bip⟩ ⟨v, hv_bip⟩) :
    (redGraph n X).Reachable ⟨u, hu_core⟩ ⟨v, hv_core⟩ := by
  rw [redGraph_def]
  exact linkGraph_reachable_of_subset
    (Finset.union_subset (partSet_subset_coreGround n c) (partSet_subset_coreGround n (c + 1)))
    (bipHypergraph_partEmb_subset_redTriples n c) hu_bip hv_bip hu_core hv_core hr

/-- Graph homomorphism embedding `redGraph n X` into the full link graph
`linkGraph (constrGround n) (constrTriples n) X`. -/
def redGraphToConstrHom (n : ℕ) (X : Finset (ConstrVert n)) :
    redGraph n X →g linkGraph (constrGround n) (constrTriples n) X :=
  linkGraphHomOfSubset (coreGround_subset_constrGround n) (redTriples_subset_constrTriples n) X

/-- `redGraphToConstrHom n X` preserves the underlying vertex in `ConstrVert n`. -/
@[simp, grind =]
theorem coe_redGraphToConstrHom_apply (n : ℕ) (X : Finset (ConstrVert n))
    (v : ↥(coreGround n \ X)) :
    ((redGraphToConstrHom n X v : ↥(constrGround n \ X)) : ConstrVert n) = v :=
  coe_linkGraphHomOfSubset_apply _ _ X v

/-- Reachability in `redGraph n X` transfers to `linkGraph (constrGround n) (constrTriples n) X`. -/
theorem redGraph_reachable_to_constrTriples {n : ℕ} {X : Finset (ConstrVert n)}
    {u v : ↥(coreGround n \ X)} (hr : (redGraph n X).Reachable u v) :
    (linkGraph (constrGround n) (constrTriples n) X).Reachable
      (redGraphToConstrHom n X u) (redGraphToConstrHom n X v) :=
  hr.map (redGraphToConstrHom n X)

/-- When `constrGround n \ X ⊆ coreGround n \ X` (so all extra vertices lie in `X`), connectedness
of `redGraph n X` implies connectedness of `linkGraph (constrGround n) (constrTriples n) X`. -/
theorem linkGraph_constrTriples_connected_of_redGraph_connected {n : ℕ}
    {X : Finset (ConstrVert n)} (hsub : constrGround n \ X ⊆ coreGround n \ X)
    (hconn : (redGraph n X).Connected) :
    (linkGraph (constrGround n) (constrTriples n) X).Connected := by
  obtain ⟨u₀⟩ := hconn.nonempty
  refine (SimpleGraph.connected_iff _).2 ⟨fun v w ↦ ?_, ⟨redGraphToConstrHom n X u₀⟩⟩
  have hr := redGraph_reachable_to_constrTriples
    (hconn.preconnected ⟨v.1, hsub v.2⟩ ⟨w.1, hsub w.2⟩)
  have hv_eq : redGraphToConstrHom n X ⟨v.1, hsub v.2⟩ = v :=
    Subtype.ext (coe_redGraphToConstrHom_apply n X _)
  have hw_eq : redGraphToConstrHom n X ⟨w.1, hsub w.2⟩ = w :=
    Subtype.ext (coe_redGraphToConstrHom_apply n X _)
  rwa [hv_eq, hw_eq] at hr

private lemma mem_coreGround_iff_exists_partSet {n : ℕ} {v : ConstrVert n} :
    v ∈ coreGround n ↔ ∃ c : Fin 3, v ∈ partSet n c := by
  simp only [mem_coreGround, mem_partSet]

private lemma mem_partSet_cyclic_cases {n : ℕ} {v : ConstrVert n} (hv : v ∈ coreGround n)
    (i : Fin 3) : v ∈ partSet n i ∨ v ∈ partSet n (i + 1) ∨ v ∈ partSet n (i + 2) := by
  obtain ⟨c, hc⟩ := mem_coreGround_iff_exists_partSet.1 hv
  rcases (by fin_cases i <;> fin_cases c <;> decide : c = i ∨ c = i + 1 ∨ c = i + 2) with
    rfl | rfl | rfl
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

private lemma three_le_of_partSet_nonempty {n : ℕ} {c : Fin 3} (h : (partSet n c).Nonempty) :
    3 ≤ n := by
  have hpos : 0 < (partSet n c).card := h.card_pos
  rw [card_partSet] at hpos; omega

private lemma mem_bip_sdiff_left {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} {u : ConstrVert n} (hu : u ∈ partSet n c) (hnotX : u ∉ X) :
    u ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X := by
  rw [map_univ_partEmb, map_univ_partEmb]
  exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hu, hnotX⟩

private lemma exists_right_reachable_in_redGraph {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)} (hAX : (partSet n c ∩ X).Nonempty)
    (hAnX : (partSet n c \ X).Nonempty) (hBnX : (partSet n (c + 1) \ X).Nonempty)
    {u : ConstrVert n} (hu : u ∈ (partSet n c ∪ partSet n (c + 1)) \ X) :
    ∃ v ∈ partSet n (c + 1) \ X,
      ∀ (hu_core : u ∈ coreGround n \ X) (hv_core : v ∈ coreGround n \ X),
        (redGraph n X).Reachable ⟨u, hu_core⟩ ⟨v, hv_core⟩ := by
  let a := partEmb n c
  let b := partEmb n (c + 1)
  have hAB : Disjoint (Finset.univ.map a) (Finset.univ.map b) := disjoint_map_partEmb_succ n c
  have hAX' : (Finset.univ.map a ∩ X).Nonempty := by rwa [map_univ_partEmb]
  have hAnX' : (Finset.univ.map a \ X).Nonempty := by rwa [map_univ_partEmb]
  have hu' : u ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by
    rwa [map_univ_partEmb, map_univ_partEmb]
  let G := linkGraph (Finset.univ.map a ∪ Finset.univ.map b) (bipHypergraph a b) X
  by_cases hconn : G.Connected
  · obtain ⟨v, hv⟩ := hBnX
    have hv' : v ∈ (Finset.univ.map a ∪ Finset.univ.map b) \ X := by
      rw [map_univ_partEmb, map_univ_partEmb]
      exact Finset.mem_sdiff.2
        ⟨Finset.mem_union_right _ (Finset.mem_sdiff.1 hv).1, (Finset.mem_sdiff.1 hv).2⟩
    exact ⟨v, hv, fun hu_c hv_c ↦
      lift_bip_reachable hu' hv' hu_c hv_c (hconn.preconnected ⟨u, hu'⟩ ⟨v, hv'⟩)⟩
  · obtain ⟨I, T, hIT, hcov, j₀, hj₀, ha₀, hI₀⟩ :=
      bipHypergraph_exists_two_components_of_not_connected hAB hAX' hAnX' hconn
    obtain ⟨-, -, -, ⟨sI, hbsI, hsI⟩, ⟨sT, hbsT, hsT⟩⟩ :=
      bipHypergraph_two_components_structure hAB hIT hj₀ ha₀ hI₀
    rcases hcov (G.connectedComponentMk ⟨u, hu'⟩) with huI | huT
    · exact ⟨b sI, Finset.mem_sdiff.2 ⟨partEmb_mem_partSet_iff.2 rfl,
          (Finset.mem_sdiff.1 hbsI).2⟩, fun hu_c hv_c ↦
        lift_bip_reachable hu' hbsI hu_c hv_c
          (SimpleGraph.ConnectedComponent.exact (huI.trans hsI.symm))⟩
    · exact ⟨b sT, Finset.mem_sdiff.2 ⟨partEmb_mem_partSet_iff.2 rfl,
          (Finset.mem_sdiff.1 hbsT).2⟩, fun hu_c hv_c ↦
        lift_bip_reachable hu' hbsT hu_c hv_c
          (SimpleGraph.ConnectedComponent.exact (huT.trans hsT.symm))⟩

private lemma redGraph_connected_of_bip_connected {n : ℕ} [NeZero (n / 3)] {c : Fin 3}
    {X : Finset (ConstrVert n)}
    (hconn_c : (linkGraph (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1)))
      (bipHypergraph (partEmb n c) (partEmb n (c + 1))) X).Connected)
    (hprev_X : (partSet n (c + 2) ∩ X).Nonempty)
    (hprev_nX : (partSet n (c + 2) \ X).Nonempty)
    (hc_nX : (partSet n c \ X).Nonempty) :
    (redGraph n X).Connected := by
  obtain ⟨v₀, hv₀_c⟩ := id hc_nX
  have hv₀_core : v₀ ∈ coreGround n \ X :=
    Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n c (Finset.mem_sdiff.1 hv₀_c).1,
      (Finset.mem_sdiff.1 hv₀_c).2⟩
  have hv₀_bip := mem_bip_sdiff_left (Finset.mem_sdiff.1 hv₀_c).1 (Finset.mem_sdiff.1 hv₀_c).2
  have hreach_bip : ∀ {u : ConstrVert n} (hu_core : u ∈ coreGround n \ X),
      u ∈ partSet n c ∪ partSet n (c + 1) →
      (redGraph n X).Reachable ⟨u, hu_core⟩ ⟨v₀, hv₀_core⟩ := fun {u} hu_core hu_un ↦ by
    have hu_bip : u ∈
        (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X := by
      rw [map_univ_partEmb, map_univ_partEmb]
      exact Finset.mem_sdiff.2 ⟨hu_un, (Finset.mem_sdiff.1 hu_core).2⟩
    exact lift_bip_reachable hu_bip hv₀_bip hu_core hv₀_core
      (hconn_c.preconnected ⟨u, hu_bip⟩ ⟨v₀, hv₀_bip⟩)
  have hall : ∀ w : ↥(coreGround n \ X), (redGraph n X).Reachable w ⟨v₀, hv₀_core⟩ := by
    intro ⟨w, hw⟩
    obtain ⟨hw_core, hw_notX⟩ := Finset.mem_sdiff.1 hw
    rcases mem_partSet_cyclic_cases hw_core c with hwc | hwc1 | hwc2
    · exact hreach_bip hw (Finset.mem_union_left _ hwc)
    · exact hreach_bip hw (Finset.mem_union_right _ hwc1)
    · have hsucc : c + 2 + 1 = c := by fin_cases c <;> decide
      have hc2_nX : (partSet n (c + 2 + 1) \ X).Nonempty := by rwa [hsucc]
      have hw_un : w ∈ (partSet n (c + 2) ∪ partSet n (c + 2 + 1)) \ X :=
        Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hwc2, hw_notX⟩
      obtain ⟨v, hv, hrv⟩ := exists_right_reachable_in_redGraph hprev_X hprev_nX hc2_nX hw_un
      rw [hsucc] at hv
      have hv_core : v ∈ coreGround n \ X :=
        Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n c (Finset.mem_sdiff.1 hv).1,
          (Finset.mem_sdiff.1 hv).2⟩
      exact (hrv hw hv_core).trans
        (hreach_bip hv_core (Finset.mem_union_left _ (Finset.mem_sdiff.1 hv).1))
  exact (SimpleGraph.connected_iff _).2
    ⟨fun w₁ w₂ ↦ (hall w₁).trans (hall w₂).symm, ⟨⟨v₀, hv₀_core⟩⟩⟩

/-- If none of `A_0, A_1, A_2` is a subset of `X`, and two consecutive parts `A_i` and `A_{i+1}`
both intersect `X`, then `redGraph n X` is connected. -/
theorem redGraph_connected_of_none_subset {n : ℕ} {X : Finset (ConstrVert n)}
    (hnone : ∀ c : Fin 3, ¬ partSet n c ⊆ X)
    (hadj : ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧ (partSet n (i + 1) ∩ X).Nonempty) :
    (redGraph n X).Connected := by
  obtain ⟨i, hiX, hi1X⟩ := hadj
  have hnX : ∀ c : Fin 3, (partSet n c \ X).Nonempty := fun c ↦ Finset.sdiff_nonempty.2 (hnone c)
  obtain ⟨x₀, hx₀⟩ := id hiX
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨x₀, (Finset.mem_inter.1 hx₀).1⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  by_cases hi2X : (partSet n (i + 2) ∩ X).Nonempty
  · have hallX : ∀ c : Fin 3, (partSet n c ∩ X).Nonempty := fun c ↦ by
      rcases (by fin_cases i <;> fin_cases c <;> decide : c = i ∨ c = i + 1 ∨ c = i + 2) with
        rfl | rfl | rfl
      · exact hiX
      · exact hi1X
      · exact hi2X
    let Gc (c : Fin 3) :=
      linkGraph (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1)))
        (bipHypergraph (partEmb n c) (partEmb n (c + 1))) X
    by_cases hex_conn : ∃ c : Fin 3, (Gc c).Connected
    · obtain ⟨c, hc_conn⟩ := hex_conn
      exact redGraph_connected_of_bip_connected hc_conn (hallX (c + 2)) (hnX (c + 2)) (hnX c)
    · push Not at hex_conn
      by_contra hnotR
      let R := redGraph n X
      have hex_IT : ∀ c : Fin 3,
          ∃ (I T : (Gc c).ConnectedComponent) (j₀ s₀ : ZMod (n / 3))
            (ha₀ : partEmb n c (j₀ + 1) ∈
              (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
            (hb₀ : partEmb n (c + 1) (s₀ + 1) ∈
              (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X),
            I ≠ T ∧ (∀ C : (Gc c).ConnectedComponent, C = I ∨ C = T) ∧
            partEmb n c j₀ ∈ X ∧ partEmb n (c + 1) s₀ ∈ X ∧
            (Gc c).connectedComponentMk ⟨partEmb n c (j₀ + 1), ha₀⟩ = I ∧
            (Gc c).connectedComponentMk ⟨partEmb n (c + 1) (s₀ + 1), hb₀⟩ = T ∧
            (∀ j : ZMod (n / 3), partEmb n c j ∈ X →
              ∀ ha : partEmb n c (j + 1) ∈
                (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X,
              (Gc c).connectedComponentMk ⟨partEmb n c (j + 1), ha⟩ = I) := fun c ↦ by
        have hcX' : (Finset.univ.map (partEmb n c) ∩ X).Nonempty := by
          rw [map_univ_partEmb]; exact hallX c
        have hcnX' : (Finset.univ.map (partEmb n c) \ X).Nonempty := by
          rw [map_univ_partEmb]; exact hnX c
        obtain ⟨I, T, hIT, hcov, j₀, hj₀, ha₀, hI₀⟩ :=
          bipHypergraph_exists_two_components_of_not_connected (disjoint_map_partEmb_succ n c)
            hcX' hcnX' (hex_conn c)
        obtain ⟨⟨hinit, -⟩, -, ⟨s₀, hs₀X, hb₀, hT₀⟩, -⟩ :=
          bipHypergraph_two_components_structure (disjoint_map_partEmb_succ n c) hIT hj₀ ha₀ hI₀
        exact ⟨I, T, j₀, s₀, ha₀, hb₀, hIT, hcov, hj₀, hs₀X, hI₀, hT₀, hinit⟩
      choose I T j₀ s₀ ha₀ hb₀ hIT hcov hj₀ hs₀X hI₀ hT₀ hinit using hex_IT
      have ha₀_core : ∀ c : Fin 3, partEmb n c (j₀ c + 1) ∈ coreGround n \ X := fun c ↦
        Finset.mem_sdiff.2 ⟨partEmb_mem_coreGround n c _, (Finset.mem_sdiff.1 (ha₀ c)).2⟩
      have hb₀_core : ∀ c : Fin 3, partEmb n (c + 1) (s₀ c + 1) ∈ coreGround n \ X := fun c ↦
        Finset.mem_sdiff.2 ⟨partEmb_mem_coreGround n (c + 1) _, (Finset.mem_sdiff.1 (hb₀ c)).2⟩
      let C_init (c : Fin 3) : R.ConnectedComponent :=
        R.connectedComponentMk ⟨partEmb n c (j₀ c + 1), ha₀_core c⟩
      let C_term (c : Fin 3) : R.ConnectedComponent :=
        R.connectedComponentMk ⟨partEmb n (c + 1) (s₀ c + 1), hb₀_core c⟩
      have hbip_in_R : ∀ (c : Fin 3) {u : ConstrVert n}
          (hu_bip : u ∈ (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X)
          (hu_core : u ∈ coreGround n \ X),
          R.connectedComponentMk ⟨u, hu_core⟩ = C_init c ∨
            R.connectedComponentMk ⟨u, hu_core⟩ = C_term c := fun c {u} hu_bip hu_core ↦
        (hcov c ((Gc c).connectedComponentMk ⟨u, hu_bip⟩)).imp
          (fun huI ↦ SimpleGraph.ConnectedComponent.sound
            (lift_bip_reachable hu_bip (ha₀ c) hu_core (ha₀_core c)
              (SimpleGraph.ConnectedComponent.exact (huI.trans (hI₀ c).symm))))
          (fun huT ↦ SimpleGraph.ConnectedComponent.sound
            (lift_bip_reachable hu_bip (hb₀ c) hu_core (hb₀_core c)
              (SimpleGraph.ConnectedComponent.exact (huT.trans (hT₀ c).symm))))
      have hcovR : ∀ (c : Fin 3) (C : R.ConnectedComponent),
          C = C_init c ∨ C = C_term c := fun c ↦
        SimpleGraph.ConnectedComponent.ind fun ⟨w, hw⟩ ↦ by
          obtain ⟨hw_core, hw_notX⟩ := Finset.mem_sdiff.1 hw
          rcases mem_partSet_cyclic_cases hw_core c with hwc | hwc1 | hwc2
          · exact hbip_in_R c (mem_bip_sdiff_left hwc hw_notX) hw
          · have hw_bip : w ∈
                (Finset.univ.map (partEmb n c) ∪ Finset.univ.map (partEmb n (c + 1))) \ X := by
              rw [map_univ_partEmb, map_univ_partEmb]
              exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hwc1, hw_notX⟩
            exact hbip_in_R c hw_bip hw
          · have hsucc : c + 2 + 1 = c := by fin_cases c <;> decide
            have hc2_nX : (partSet n (c + 2 + 1) \ X).Nonempty := by rw [hsucc]; exact hnX c
            have hw_un : w ∈ (partSet n (c + 2) ∪ partSet n (c + 2 + 1)) \ X :=
              Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hwc2, hw_notX⟩
            obtain ⟨v, hv, hrv⟩ :=
              exists_right_reachable_in_redGraph (hallX (c + 2)) (hnX (c + 2)) hc2_nX hw_un
            rw [hsucc] at hv
            have hv_core : v ∈ coreGround n \ X :=
              Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n c (Finset.mem_sdiff.1 hv).1,
                (Finset.mem_sdiff.1 hv).2⟩
            rw [SimpleGraph.ConnectedComponent.sound (hrv hw hv_core)]
            exact hbip_in_R c (mem_bip_sdiff_left (Finset.mem_sdiff.1 hv).1
              (Finset.mem_sdiff.1 hv).2) hv_core
      have hneR : ∀ c : Fin 3, C_init c ≠ C_term c := fun c heq ↦
        hnotR ((SimpleGraph.connected_iff _).2
          ⟨fun w₁ w₂ ↦ SimpleGraph.ConnectedComponent.exact
            (((hcovR c (R.connectedComponentMk w₁)).elim id (·.trans heq.symm)).trans
              ((hcovR c (R.connectedComponentMk w₂)).elim id (·.trans heq.symm)).symm),
            ⟨⟨partEmb n c (j₀ c + 1), ha₀_core c⟩⟩⟩)
      have hshift : ∀ c : Fin 3, C_init (c + 1) = C_term c := fun c ↦ by
        have ha_next := mem_bip_sdiff_left (c := c + 1) (partEmb_mem_partSet_iff.2 rfl)
          (Finset.mem_sdiff.1 (hb₀ c)).2
        have h_in_Gc1 := hinit (c + 1) (s₀ c) (hs₀X c) ha_next
        have hr_Gc1 := SimpleGraph.ConnectedComponent.exact
          (h_in_Gc1.trans (hI₀ (c + 1)).symm)
        exact (SimpleGraph.ConnectedComponent.sound
          (lift_bip_reachable ha_next (ha₀ (c + 1)) (hb₀_core c) (ha₀_core (c + 1)) hr_Gc1)).symm
      have h1_init : C_init 1 = C_term 0 := hshift 0
      have h1_term : C_term 1 = C_init 0 :=
        (hcovR 0 (C_term 1)).resolve_right (h1_init ▸ (hneR 1).symm)
      have h2_init : C_init 2 = C_init 0 := (hshift 1).trans h1_term
      have h2_term : C_term 2 = C_term 0 :=
        (hcovR 0 (C_term 2)).resolve_left (h2_init ▸ (hneR 2).symm)
      have h21 : (2 : Fin 3) + 1 = 0 := by decide
      have h0_eq : C_init 0 = C_term 0 := by
        have h := hshift 2; rw [h21] at h; exact h.trans h2_term
      exact hneR 0 h0_eq
  · rw [Finset.not_nonempty_iff_eq_empty] at hi2X
    have hsucc : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
    have hi1_X' : (Finset.univ.map (partEmb n (i + 1)) ∩ X).Nonempty := by
      rw [map_univ_partEmb]; exact hi1X
    have hi1_nX' : (Finset.univ.map (partEmb n (i + 1)) \ X).Nonempty := by
      rw [map_univ_partEmb]; exact hnX (i + 1)
    have hi2_X' : Finset.univ.map (partEmb n (i + 1 + 1)) ∩ X = ∅ := by
      rw [map_univ_partEmb, hsucc]; exact hi2X
    have hconn_i1 := bipHypergraph_connected_of_disjoint_right
      (disjoint_map_partEmb_succ n (i + 1)) hi1_X' hi1_nX' hi2_X'
    have hi_prev : i + 1 + 2 = i := by fin_cases i <;> decide
    exact redGraph_connected_of_bip_connected hconn_i1
      (by rw [hi_prev]; exact hiX) (by rw [hi_prev]; exact hnX i) (hnX (i + 1))

/-- If exactly two of `A_0, A_1, A_2` are subsets of `X`, then `redGraph n X` is connected. -/
theorem redGraph_connected_of_two_subset {n : ℕ} {X : Finset (ConstrVert n)}
    (htwo : ((Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)).card = 2) :
    (redGraph n X).Connected := by
  let S := (Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)
  have hcard_compl : ((Finset.univ : Finset (Fin 3)) \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin, htwo]
  obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.1 hcard_compl
  have hj_mem : j ∈ (Finset.univ : Finset (Fin 3)) \ S := hj_eq ▸ Finset.mem_singleton_self j
  have hj_not_sub : ¬ partSet n j ⊆ X := fun hsub ↦
    (Finset.mem_sdiff.1 hj_mem).2 (Finset.mem_filter.2 ⟨Finset.mem_univ j, hsub⟩)
  have hother_sub : ∀ c : Fin 3, c ≠ j → partSet n c ⊆ X := fun c hcj ↦ by
    by_contra hnsub
    have hc_compl : c ∈ (Finset.univ : Finset (Fin 3)) \ S :=
      Finset.mem_sdiff.2 ⟨Finset.mem_univ c, fun hcS ↦ hnsub (Finset.mem_filter.1 hcS).2⟩
    rw [hj_eq, Finset.mem_singleton] at hc_compl
    exact hcj hc_compl
  obtain ⟨v₀, hv₀⟩ := Finset.sdiff_nonempty.2 hj_not_sub
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨v₀, (Finset.mem_sdiff.1 hv₀).1⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  have hj1_sub : Finset.univ.map (partEmb n (j + 1)) ⊆ X := by
    rw [map_univ_partEmb]; exact hother_sub (j + 1) (by fin_cases j <;> decide)
  have hpre := bipHypergraph_induce_left_preconnected_of_subset (a := partEmb n j) hj1_sub
  have hmem_j : ∀ w : ↥(coreGround n \ X), (w : ConstrVert n) ∈ partSet n j := fun ⟨w, hw⟩ ↦ by
    obtain ⟨hw_core, hw_notX⟩ := Finset.mem_sdiff.1 hw
    obtain ⟨c, hc⟩ := mem_coreGround_iff_exists_partSet.1 hw_core
    exact if hcj : c = j then hcj ▸ hc else absurd (hother_sub c hcj hc) hw_notX
  have hv₀_core : v₀ ∈ coreGround n \ X :=
    Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n j (Finset.mem_sdiff.1 hv₀).1,
      (Finset.mem_sdiff.1 hv₀).2⟩
  refine (SimpleGraph.connected_iff _).2 ⟨fun w₁ w₂ ↦ ?_, ⟨⟨v₀, hv₀_core⟩⟩⟩
  have hw₁_bip := mem_bip_sdiff_left (hmem_j w₁) (Finset.mem_sdiff.1 w₁.2).2
  have hw₂_bip := mem_bip_sdiff_left (hmem_j w₂) (Finset.mem_sdiff.1 w₂.2).2
  exact lift_bip_reachable hw₁_bip hw₂_bip w₁.2 w₂.2
    (bipHypergraph_reachable_of_induce_left_preconnected hpre
      (y := ⟨w₁.1, hw₁_bip⟩) (z := ⟨w₂.1, hw₂_bip⟩)
      (by simpa using hmem_j w₁)
      (by simpa using hmem_j w₂))

/-- If at least two of `A_0, A_1, A_2` are subsets of `X`, then `redGraph n X` is preconnected. -/
theorem redGraph_preconnected_of_two_le_subset {n : ℕ} {X : Finset (ConstrVert n)}
    (htwo : 2 ≤ ((Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)).card) :
    (redGraph n X).Preconnected := by
  let S := (Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)
  have hge : 2 ≤ S.card := htwo
  have hle : S.card ≤ 3 :=
    (Finset.card_le_card (Finset.subset_univ S)).trans_eq (Finset.card_fin 3)
  rcases (by omega : S.card = 2 ∨ S.card = 3) with h2 | h3
  · exact (redGraph_connected_of_two_subset h2).preconnected
  · have huniv : S = Finset.univ := Finset.eq_univ_of_card S h3
    have hcore_sub : coreGround n ⊆ X := fun v hv ↦ by
      obtain ⟨c, hc⟩ := mem_coreGround_iff_exists_partSet.1 hv
      have hcS : c ∈ S := huniv ▸ Finset.mem_univ c
      exact (Finset.mem_filter.1 hcS).2 hc
    have hsub : Subsingleton ↥(coreGround n \ X) :=
      ⟨fun a _ ↦ absurd (hcore_sub (Finset.mem_sdiff.1 a.2).1) (Finset.mem_sdiff.1 a.2).2⟩
    exact SimpleGraph.Preconnected.of_subsingleton

/-- If `A_i` is the unique part among `A_0, A_1, A_2` contained in `X`, and `A_{i+1} ∩ X` is
nonempty, then `redGraph n X` is connected. -/
theorem redGraph_connected_of_unique_subset_inter_nonempty {n : ℕ} {X : Finset (ConstrVert n)}
    (huniq : ∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧
      (partSet n (i + 1) ∩ X).Nonempty) :
    (redGraph n X).Connected := by
  obtain ⟨i, hiff, hi1X⟩ := huniq
  have hi_sub : partSet n i ⊆ X := (hiff i).2 rfl
  have hi1_nX : (partSet n (i + 1) \ X).Nonempty :=
    Finset.sdiff_nonempty.2 ((hiff (i + 1)).not.2 (by fin_cases i <;> decide))
  have hi2_nX : (partSet n (i + 2) \ X).Nonempty :=
    Finset.sdiff_nonempty.2 ((hiff (i + 2)).not.2 (by fin_cases i <;> decide))
  obtain ⟨x₀, hx₀⟩ := id hi1X
  have h3 : 3 ≤ n := three_le_of_partSet_nonempty ⟨x₀, (Finset.mem_inter.1 hx₀).1⟩
  have : NeZero (n / 3) := ⟨by omega⟩
  have hmem_12 : ∀ w : ↥(coreGround n \ X),
      (w : ConstrVert n) ∈ (partSet n (i + 1) ∪ partSet n (i + 2)) \ X := fun ⟨w, hw⟩ ↦ by
    obtain ⟨hw_core, hw_notX⟩ := Finset.mem_sdiff.1 hw
    rcases mem_partSet_cyclic_cases hw_core i with hwi | hwi1 | hwi2
    · exact absurd (hi_sub hwi) hw_notX
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hwi1, hw_notX⟩
    · exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hwi2, hw_notX⟩
  have hsucc12 : i + 1 + 1 = i + 2 := by fin_cases i <;> decide
  by_cases hi2X : (partSet n (i + 2) ∩ X).Nonempty
  · have hsucc20 : i + 2 + 1 = i := by fin_cases i <;> decide
    have hi_sub_map : Finset.univ.map (partEmb n (i + 2 + 1)) ⊆ X := by
      rw [map_univ_partEmb, hsucc20]; exact hi_sub
    have hpre_i2 := bipHypergraph_induce_left_preconnected_of_subset
      (a := partEmb n (i + 2)) hi_sub_map
    obtain ⟨v₀, hv₀⟩ := id hi2_nX
    have hv₀_core : v₀ ∈ coreGround n \ X :=
      Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n (i + 2) (Finset.mem_sdiff.1 hv₀).1,
        (Finset.mem_sdiff.1 hv₀).2⟩
    have hv₀_bip := mem_bip_sdiff_left (Finset.mem_sdiff.1 hv₀).1 (Finset.mem_sdiff.1 hv₀).2
    have hreach_i2 : ∀ {u : ConstrVert n} (hu : u ∈ partSet n (i + 2) \ X)
        (hu_core : u ∈ coreGround n \ X),
        (redGraph n X).Reachable ⟨u, hu_core⟩ ⟨v₀, hv₀_core⟩ := fun {u} hu hu_core ↦ by
      have hu_bip := mem_bip_sdiff_left (Finset.mem_sdiff.1 hu).1 (Finset.mem_sdiff.1 hu).2
      exact lift_bip_reachable hu_bip hv₀_bip hu_core hv₀_core
        (bipHypergraph_reachable_of_induce_left_preconnected hpre_i2
          (y := ⟨u, hu_bip⟩) (z := ⟨v₀, hv₀_bip⟩)
          (by simpa using (Finset.mem_sdiff.1 hu).1)
          (by simpa using (Finset.mem_sdiff.1 hv₀).1))
    have hall : ∀ w : ↥(coreGround n \ X), (redGraph n X).Reachable w ⟨v₀, hv₀_core⟩ := fun w ↦ by
      have hw_12 : (w : ConstrVert n) ∈ (partSet n (i + 1) ∪ partSet n (i + 1 + 1)) \ X := by
        rw [hsucc12]; exact hmem_12 w
      have hi11_nX : (partSet n (i + 1 + 1) \ X).Nonempty := by rw [hsucc12]; exact hi2_nX
      obtain ⟨v, hv, hrv⟩ := exists_right_reachable_in_redGraph hi1X hi1_nX hi11_nX hw_12
      rw [hsucc12] at hv
      have hv_core : v ∈ coreGround n \ X :=
        Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n (i + 2) (Finset.mem_sdiff.1 hv).1,
          (Finset.mem_sdiff.1 hv).2⟩
      exact (hrv w.2 hv_core).trans (hreach_i2 hv hv_core)
    exact (SimpleGraph.connected_iff _).2
      ⟨fun w₁ w₂ ↦ (hall w₁).trans (hall w₂).symm, ⟨⟨v₀, hv₀_core⟩⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hi2X
    have hi1_X' : (Finset.univ.map (partEmb n (i + 1)) ∩ X).Nonempty := by
      rw [map_univ_partEmb]; exact hi1X
    have hi1_nX' : (Finset.univ.map (partEmb n (i + 1)) \ X).Nonempty := by
      rw [map_univ_partEmb]; exact hi1_nX
    have hi2_X' : Finset.univ.map (partEmb n (i + 1 + 1)) ∩ X = ∅ := by
      rw [map_univ_partEmb, hsucc12]; exact hi2X
    have hconn_12 := bipHypergraph_connected_of_disjoint_right
      (disjoint_map_partEmb_succ n (i + 1)) hi1_X' hi1_nX' hi2_X'
    obtain ⟨v₀, hv₀⟩ := hi1_nX
    have hv₀_core : v₀ ∈ coreGround n \ X :=
      Finset.mem_sdiff.2 ⟨partSet_subset_coreGround n (i + 1) (Finset.mem_sdiff.1 hv₀).1,
        (Finset.mem_sdiff.1 hv₀).2⟩
    refine (SimpleGraph.connected_iff _).2 ⟨fun w₁ w₂ ↦ ?_, ⟨⟨v₀, hv₀_core⟩⟩⟩
    have hw₁_bip : (w₁ : ConstrVert n) ∈
        (Finset.univ.map (partEmb n (i + 1)) ∪ Finset.univ.map (partEmb n (i + 1 + 1))) \ X := by
      rw [map_univ_partEmb, map_univ_partEmb, hsucc12]; exact hmem_12 w₁
    have hw₂_bip : (w₂ : ConstrVert n) ∈
        (Finset.univ.map (partEmb n (i + 1)) ∪ Finset.univ.map (partEmb n (i + 1 + 1))) \ X := by
      rw [map_univ_partEmb, map_univ_partEmb, hsucc12]; exact hmem_12 w₂
    exact lift_bip_reachable hw₁_bip hw₂_bip w₁.2 w₂.2
      (hconn_12.preconnected ⟨w₁.1, hw₁_bip⟩ ⟨w₂.1, hw₂_bip⟩)

/-- Combined connectedness criterion for `redGraph n X` when either two of `A_0, A_1, A_2` are
subsets of `X`, or a unique `A_i` is a subset of `X` and `A_{i+1} ∩ X` is nonempty. -/
theorem redGraph_connected_of_two_or_one_subset {n : ℕ} {X : Finset (ConstrVert n)}
    (h : ((Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)).card = 2 ∨
      ∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧
        (partSet n (i + 1) ∩ X).Nonempty) :
    (redGraph n X).Connected :=
  h.elim redGraph_connected_of_two_subset redGraph_connected_of_unique_subset_inter_nonempty

/-- Exhaustive case dichotomy on `(coreGround n ∩ X).Nonempty` and `¬ coreGround n ⊆ X`: either
`redGraph n X` is already connected, or `A_i` is the unique part contained in `X` with
`A_{i+1} ∩ X = ∅`, or no part is contained in `X` and a unique part `A_i` intersects `X`. -/
theorem coreGround_subset_dichotomy {n : ℕ} {X : Finset (ConstrVert n)}
    (hne : (coreGround n ∩ X).Nonempty) (hnot_sub : ¬ coreGround n ⊆ X) :
    (redGraph n X).Connected ∨
      (∃ i : Fin 3, (∀ c : Fin 3, partSet n c ⊆ X ↔ c = i) ∧ partSet n (i + 1) ∩ X = ∅) ∨
      ((∀ c : Fin 3, ¬ partSet n c ⊆ X) ∧
        ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧
          ∀ c : Fin 3, (partSet n c ∩ X).Nonempty → c = i) := by
  let S := (Finset.univ : Finset (Fin 3)).filter (fun c ↦ partSet n c ⊆ X)
  have hScard_le : S.card ≤ 3 :=
    (Finset.card_le_card (Finset.subset_univ S)).trans_eq (Finset.card_fin 3)
  have hScard_ne3 : S.card ≠ 3 := fun h3 ↦ by
    have huniv : S = Finset.univ := Finset.eq_univ_of_card S h3
    refine hnot_sub fun v hv ↦ ?_
    obtain ⟨c, hc⟩ := mem_coreGround_iff_exists_partSet.1 hv
    have hcS : c ∈ S := huniv ▸ Finset.mem_univ c
    exact (Finset.mem_filter.1 hcS).2 hc
  rcases (by omega : S.card = 2 ∨ S.card = 1 ∨ S.card = 0) with hS2 | hS1 | hS0
  · exact Or.inl (redGraph_connected_of_two_subset hS2)
  · obtain ⟨i, hiS⟩ := Finset.card_eq_one.1 hS1
    have hiff : ∀ c : Fin 3, partSet n c ⊆ X ↔ c = i := fun c ↦ by
      have hmem : c ∈ S ↔ c = i := by rw [hiS, Finset.mem_singleton]
      simpa [S] using hmem
    by_cases hi1 : (partSet n (i + 1) ∩ X).Nonempty
    · exact Or.inl (redGraph_connected_of_unique_subset_inter_nonempty ⟨i, hiff, hi1⟩)
    · exact Or.inr (Or.inl ⟨i, hiff, Finset.not_nonempty_iff_eq_empty.1 hi1⟩)
  · have hnone : ∀ c : Fin 3, ¬ partSet n c ⊆ X := fun c hc ↦ by
      have hcS : c ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
      rw [Finset.card_eq_zero.1 hS0] at hcS
      exact Finset.notMem_empty c hcS
    let T := (Finset.univ : Finset (Fin 3)).filter (fun c ↦ (partSet n c ∩ X).Nonempty)
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv_core, hvX⟩ := Finset.mem_inter.1 hv
    obtain ⟨c₀, hc₀⟩ := mem_coreGround_iff_exists_partSet.1 hv_core
    have hc₀T : c₀ ∈ T :=
      Finset.mem_filter.2 ⟨Finset.mem_univ c₀, ⟨v, Finset.mem_inter.2 ⟨hc₀, hvX⟩⟩⟩
    have hTpos : 1 ≤ T.card := Finset.card_pos.2 ⟨c₀, hc₀T⟩
    by_cases hT1 : T.card = 1
    · obtain ⟨i, hiT⟩ := Finset.card_eq_one.1 hT1
      have hi_mem : i ∈ T := hiT ▸ Finset.mem_singleton_self i
      refine Or.inr (Or.inr ⟨hnone, i, (Finset.mem_filter.1 hi_mem).2, fun c hc ↦ ?_⟩)
      have hcT : c ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ c, hc⟩
      rwa [hiT, Finset.mem_singleton] at hcT
    · obtain ⟨a, haT, b, hbT, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < T.card)
      have haX : (partSet n a ∩ X).Nonempty := (Finset.mem_filter.1 haT).2
      have hbX : (partSet n b ∩ X).Nonempty := (Finset.mem_filter.1 hbT).2
      have hex_adj : ∃ i : Fin 3, (partSet n i ∩ X).Nonempty ∧
          (partSet n (i + 1) ∩ X).Nonempty := by
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact ⟨0, haX, hbX⟩
        · exact ⟨2, hbX, haX⟩
        · exact ⟨0, hbX, haX⟩
        · exact absurd rfl hab
        · exact ⟨1, haX, hbX⟩
        · exact ⟨2, haX, hbX⟩
        · exact ⟨1, hbX, haX⟩
        · exact absurd rfl hab
      exact Or.inl (redGraph_connected_of_none_subset hnone hex_adj)

end RedSubgraph

end Papers.arxiv_2505_15362
