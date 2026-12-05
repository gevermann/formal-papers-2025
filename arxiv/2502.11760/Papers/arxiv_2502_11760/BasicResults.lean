module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun J Manattu, Aparna Lakshmanan S, "An
   edge labeling of graphs from Rados partition regularity condition", arXiv:2502.11760,
   https://arxiv.org/abs/2502.11760v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2502_11760.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Basic Results on AR-Vertices

Formalizes all thirteen lemmas and observations from Section 2 of Manattu and Lakshmanan S
(`arXiv:2502.11760`), providing both finite subset-sum criteria on `DistinctSubsetSums` and
graph-level AR-vertex criteria on `IsARVertex` via `incidentLabelFinset`, together with the
independent-edge labeling theorems for sets of $k \ge 4$ independent edges.

## Main declarations

- `Papers.arxiv_2502_11760.incidentLabelFinset`: Finset of edge labels incident on a vertex `v`.
- `Papers.arxiv_2502_11760.distinctSubsetSums_of_card_le_two`,
  `Papers.arxiv_2502_11760.isARVertex_of_degree_le_two`: Degree-$\le 2$ AR-vertex criterion.
- `Papers.arxiv_2502_11760.distinctSubsetSums_of_card_le_three_of_odd`,
  `Papers.arxiv_2502_11760.isARVertex_of_degree_three_of_odd`: Three odd labels criterion.
- `Papers.arxiv_2502_11760.distinctSubsetSums_triple_iff_abs`,
  `Papers.arxiv_2502_11760.distinctSubsetSums_triple_of_lt`: Exact three-label characterizations.
- `Papers.arxiv_2502_11760.distinctSubsetSums_ap_three`,
  `Papers.arxiv_2502_11760.isARVertex_degree_three_ap`: Three-term AP criterion.
- `Papers.arxiv_2502_11760.exists_independentEdgeLabeling_four`,
  `Papers.arxiv_2502_11760.exists_independentEdgeLabeling_of_four_le`: Bijective labeling of
  $k \ge 4$ independent edges avoiding vertex labels of multiplicity at most $2$.
- `Papers.arxiv_2502_11760.distinctSubsetSums_shift_of_card_le_four`,
  `Papers.arxiv_2502_11760.distinctSubsetSums_shift_four`: Shift invariance for $|A| \le 4$.
- `Papers.arxiv_2502_11760.distinctSubsetSums_insert_odd_of_even`: Even set plus odd label.
- `Papers.arxiv_2502_11760.forbiddenFourthValues`,
  `Papers.arxiv_2502_11760.distinctSubsetSums_quadruple_iff`,
  `Papers.arxiv_2502_11760.ncard_badFourthValues_le_ten`: At most $10$ forbidden fourth values
  and degree-$4$ consequences (`distinctSubsetSums_three_odd_insert_even`,
  `distinctSubsetSums_quadruple_of_odd`, `distinctSubsetSums_ap_three_insert`).
- `Papers.arxiv_2502_11760.distinctSubsetSums_insert_gt_sum`: Adjoining $b > \sum_{x \in A} x$.

## Source correspondence

- `An_Edge_Labeling_arxiv.tex:99-105`: Lemma 2.1 (`isARVertex_of_degree_le_two`).
- `An_Edge_Labeling_arxiv.tex:107-113`: Lemma 2.2 (`isARVertex_of_degree_three_of_odd`).
- `An_Edge_Labeling_arxiv.tex:114-121`: Lemma 2.3 (`distinctSubsetSums_triple_iff_abs`,
  `distinctSubsetSums_triple_of_lt`, `isARVertex_degree_three_iff`,
  `isARVertex_degree_three_of_lt`).
- `An_Edge_Labeling_arxiv.tex:122-128`: Lemma 2.4 (`distinctSubsetSums_ap_three`,
  `isARVertex_degree_three_ap`).
- `An_Edge_Labeling_arxiv.tex:129-154`: Lemma 2.5 (`exists_independentEdgeLabeling_four`,
  `exists_independentEdgeLabeling_four_pairs`).
- `An_Edge_Labeling_arxiv.tex:162-179`: Observation 2.6
  (`exists_independentEdgeLabeling_of_four_le`, `exists_independentEdgeLabeling_pairs_of_four_le`).
- `An_Edge_Labeling_arxiv.tex:181-187`: Lemma 2.7 (`distinctSubsetSums_shift_of_card_le_four`,
  `distinctSubsetSums_shift_four`, `distinctSubsetSums_shift_three`,
  `isARVertex_of_shift_le_four`).
- `An_Edge_Labeling_arxiv.tex:188-193`: Lemma 2.8 (`distinctSubsetSums_insert_odd_of_even`,
  `isARVertex_insert_odd_of_even`).
- `An_Edge_Labeling_arxiv.tex:194-199`: Lemma 2.9 (`forbiddenFourthValues`,
  `distinctSubsetSums_quadruple_iff`, `ncard_badFourthValues_le_ten`,
  `isARVertex_degree_four_iff`).
- `An_Edge_Labeling_arxiv.tex:200-205`: Observation 2.10
  (`distinctSubsetSums_three_odd_insert_even`, `isARVertex_three_odd_insert_even`).
- `An_Edge_Labeling_arxiv.tex:206-211`: Observation 2.11 (`distinctSubsetSums_quadruple_of_odd`,
  `isARVertex_degree_four_of_odd`).
- `An_Edge_Labeling_arxiv.tex:212-217`: Observation 2.12 (`distinctSubsetSums_ap_three_insert`,
  `isARVertex_degree_four_ap_insert`).
- `An_Edge_Labeling_arxiv.tex:218-224`: Lemma 2.13 (`distinctSubsetSums_insert_gt_sum`,
  `isARVertex_insert_gt_sum`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_11760

open Finset SimpleGraph

/-! ### Incident Edge Label Finsets -/

/-- The finset of edge labels on edges incident to a vertex `v` in `G` under `f`. -/
noncomputable def incidentLabelFinset {V : Type*} (G : SimpleGraph V) (f : G.EdgeLabeling ℕ)
    (v : V) [Fintype (G.incidenceSet v)] : Finset ℕ :=
  (univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).image
    fun e ↦ f ⟨e.1, G.incidenceSet_subset v e.2⟩

lemma incidentLabelFinset_def {V : Type*} (G : SimpleGraph V) (f : G.EdgeLabeling ℕ)
    (v : V) [Fintype (G.incidenceSet v)] :
    incidentLabelFinset G f v =
      (univ : Finset {e : Sym2 V // e ∈ G.incidenceSet v}).image
        fun e ↦ f ⟨e.1, G.incidenceSet_subset v e.2⟩ := by
  rfl

/-- Membership in `incidentLabelFinset G f v` holds iff `x` is the label of an edge incident on
`v`. -/
@[simp]
lemma mem_incidentLabelFinset_iff {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    {v : V} [Fintype (G.incidenceSet v)] {x : ℕ} :
    x ∈ incidentLabelFinset G f v ↔ ∃ w : V, ∃ h : G.Adj v w, f ⟨s(v, w), h⟩ = x := by
  simp only [incidentLabelFinset_def, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases G.mk'_mem_incidenceSet_iff.mp he with ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, congrArg f (Subtype.ext Sym2.eq_swap)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨s(v, w), (G.mem_incidenceSet v w).mpr hw⟩, rfl⟩

/-- Characterization of `incidentLabelFinset` via `G.neighborSet v`. -/
lemma incidentLabelFinset_eq_image_neighborSet {V : Type*} (G : SimpleGraph V)
    (f : G.EdgeLabeling ℕ) (v : V) [Fintype (G.neighborSet v)] :
    incidentLabelFinset G f v =
      (univ : Finset (G.neighborSet v)).image fun w ↦ f ⟨s(v, w.1), w.2⟩ := by
  ext x
  simp [Subtype.exists, mem_neighborSet]

/-- Under an injective edge labeling `f`, `v` is an AR-vertex iff `incidentLabelFinset G f v`
has distinct subset sums. -/
theorem isARVertex_iff_incidentLabelFinset {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] :
    IsARVertex G f v ↔ DistinctSubsetSums (incidentLabelFinset G f v) := by
  rw [incidentLabelFinset_def]
  exact isARVertex_iff_distinctSubsetSums hinj

/-- Under an injective edge labeling `f`, `#(incidentLabelFinset G f v)` equals `G.degree v`. -/
theorem card_incidentLabelFinset {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) (v : V) [Fintype (G.neighborSet v)] :
    #(incidentLabelFinset G f v) = G.degree v := by
  rw [incidentLabelFinset_def, card_image_of_injective, card_univ, G.card_incidenceSet_eq_degree]
  intro a b hab
  exact Subtype.ext (Subtype.mk.inj (hinj hab))

/-! ### Internal Subset-Sum Helpers -/

private lemma le_sum_of_mem {T : Finset ℕ} {y : ℕ} (hy : y ∈ T) : y ≤ ∑ x ∈ T, x := by
  rw [← insert_erase hy, sum_insert (notMem_erase y T)]; omega

private lemma sum_le_sum_of_sub {S A : Finset ℕ} (h : S ⊆ A) : (∑ x ∈ S, x) ≤ ∑ x ∈ A, x := by
  have heq : (∑ x ∈ S, x) + ∑ x ∈ A \ S, x = ∑ x ∈ A, x := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset h]
  omega

private lemma distinctSubsetSums_iff_disjoint {A : Finset ℕ} :
    DistinctSubsetSums A ↔
      ∀ S ⊆ A, ∀ T ⊆ A, Disjoint S T → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = ∅ ∧ T = ∅ := by
  rw [distinctSubsetSums_iff]
  constructor
  · intro hA S hS T hT hdisj hsum
    have hST := hA S hS T hT hsum; subst hST
    exact ⟨disjoint_self.mp hdisj, disjoint_self.mp hdisj⟩
  · intro hdisj S hS T hT hsum
    have h1 : (∑ x ∈ S \ T, x) + ∑ x ∈ S ∩ T, x = ∑ x ∈ S, x := by
      rw [← sum_union (disjoint_sdiff_inter S T), sdiff_union_inter]
    have h2 : (∑ x ∈ T \ S, x) + ∑ x ∈ S ∩ T, x = ∑ x ∈ T, x := by
      rw [inter_comm, ← sum_union (disjoint_sdiff_inter T S), sdiff_union_inter]
    have ⟨he₁, he₂⟩ := hdisj (S \ T) (sdiff_subset.trans hS) (T \ S) (sdiff_subset.trans hT)
      disjoint_sdiff_sdiff (by omega)
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp he₁) (sdiff_eq_empty_iff_subset.mp he₂)

private lemma sum_subset_pair {x y : ℕ} (hxy : x ≠ y) {U : Finset ℕ}
    (hU : U ⊆ ({x, y} : Finset ℕ)) :
    (∑ a ∈ U, a) = (if x ∈ U then x else 0) + (if y ∈ U then y else 0) := by
  have hfilter : ({x, y} : Finset ℕ).filter (· ∈ U) = U := by
    ext a; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU h, h⟩⟩
  conv_lhs => rw [← hfilter, sum_filter, sum_pair hxy]

private lemma sum_subset_triple {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {U : Finset ℕ} (hU : U ⊆ ({x, y, z} : Finset ℕ)) :
    (∑ a ∈ U, a) =
      (if x ∈ U then x else 0) + (if y ∈ U then y else 0) + (if z ∈ U then z else 0) := by
  have hfilter : ({x, y, z} : Finset ℕ).filter (· ∈ U) = U := by
    ext a; simp only [mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hU h, h⟩⟩
  conv_lhs => rw [← hfilter, sum_filter, sum_insert (by simp [hxy, hxz]), sum_pair hyz]
  simp only [add_assoc]

private lemma ite_disjoint_cases {x : ℕ} {S₀ T : Finset ℕ} (hdisj : Disjoint S₀ T) :
    ((if x ∈ S₀ then x else 0) = 0 ∧ (if x ∈ T then x else 0) = 0) ∨
      ((if x ∈ S₀ then x else 0) = x ∧ (if x ∈ T then x else 0) = 0) ∨
      ((if x ∈ S₀ then x else 0) = 0 ∧ (if x ∈ T then x else 0) = x) := by
  by_cases hS : x ∈ S₀ <;> by_cases hT : x ∈ T
  · exact False.elim (Finset.disjoint_left.mp hdisj hS hT)
  · simp [hS, hT]
  · simp [hS, hT]
  · simp [hS, hT]

/-! ### Degree at Most Two -/

/-- A singleton `{x}` of a positive natural number has distinct subset sums. -/
theorem distinctSubsetSums_singleton {x : ℕ} (hx : 0 < x) : DistinctSubsetSums {x} := by
  rw [distinctSubsetSums_iff_disjoint]
  intro S hS T hT hdisj hsum
  rcases subset_singleton_iff.mp hS with rfl | rfl <;>
    rcases subset_singleton_iff.mp hT with rfl | rfl <;> simp_all

/-- A pair `{x, y}` of positive natural numbers has distinct subset sums. -/
theorem distinctSubsetSums_pair {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    DistinctSubsetSums ({x, y} : Finset ℕ) := by
  by_cases hxy : x = y
  · subst hxy; simpa using distinctSubsetSums_singleton hx
  · rw [distinctSubsetSums_iff_disjoint]
    intro S hS T hT hdisj hsum
    rw [sum_subset_pair hxy hS, sum_subset_pair hxy hT] at hsum
    have hxST : ¬ (x ∈ S ∧ x ∈ T) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    have hyST : ¬ (y ∈ S ∧ y ∈ T) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    have hemp : ∀ U : Finset ℕ, U ⊆ {x, y} → x ∉ U → y ∉ U → U = ∅ := fun U hU hxU hyU ↦
      eq_empty_iff_forall_notMem.mpr fun a ha ↦ by
        rcases mem_insert.mp (hU ha) with rfl | ha'
        · exact hxU ha
        · exact hyU (mem_singleton.mp ha' ▸ ha)
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    all_goals
      try exact False.elim (hxST ⟨hxS, hxT⟩)
      try exact False.elim (hyST ⟨hyS, hyT⟩)
      try (simp only [hxS, hyS, hxT, hyT, ↓reduceIte] at hsum; omega)
    exact ⟨hemp S hS hxS hyS, hemp T hT hxT hyT⟩

/-- Any finset `A : Finset ℕ` of at most two positive integers has distinct subset sums. -/
theorem distinctSubsetSums_of_card_le_two {A : Finset ℕ} (hpos : ∀ x ∈ A, 0 < x)
    (hcard : #A ≤ 2) : DistinctSubsetSums A := by
  rcases eq_or_lt_of_le hcard with h2 | hlt
  · obtain ⟨x, y, _, rfl⟩ := card_eq_two.mp h2
    exact distinctSubsetSums_pair (hpos x (by simp)) (hpos y (by simp))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
    · rw [card_eq_zero.mp (Nat.lt_one_iff.mp h0)]; exact distinctSubsetSums_empty
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1; exact distinctSubsetSums_singleton (hpos x (by simp))

/-- Every vertex of degree at most `2` is an AR-vertex under any injective positive edge
labeling. -/
theorem isARVertex_of_degree_le_two {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) (hpos : ∀ e, 0 < f e) {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v ≤ 2) : IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj]
  refine distinctSubsetSums_of_card_le_two (fun x hx ↦ ?_) (card_incidentLabelFinset hinj v ▸ hdeg)
  obtain ⟨w, hw, rfl⟩ := mem_incidentLabelFinset_iff.mp hx
  exact hpos ⟨s(v, w), hw⟩

/-! ### Three Odd Incident Labels and General Degree-Three Criteria -/

/-- Three distinct positive natural numbers `{x, y, z}` have distinct subset sums if and only if
none equals the sum of the other two. -/
theorem distinctSubsetSums_triple_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    DistinctSubsetSums ({x, y, z} : Finset ℕ) ↔ x + y ≠ z ∧ x + z ≠ y ∧ y + z ≠ x := by
  constructor
  · intro hA
    refine ⟨fun h ↦ hxz ?_, fun h ↦ hxy ?_, fun h ↦ hxy.symm ?_⟩
    · have heq := distinctSubsetSums_iff.mp hA {x, y} (by simp) {z} (by simp)
        (by rw [sum_pair hxy, sum_singleton, h])
      exact mem_singleton.mp (heq ▸ mem_insert_self x {y})
    · have heq := distinctSubsetSums_iff.mp hA {x, z} (by simp) {y} (by simp)
        (by rw [sum_pair hxz, sum_singleton, h])
      exact mem_singleton.mp (heq ▸ mem_insert_self x {z})
    · have heq := distinctSubsetSums_iff.mp hA {y, z} (by simp) {x} (by simp)
        (by rw [sum_pair hyz, sum_singleton, h])
      exact mem_singleton.mp (heq ▸ mem_insert_self y {z})
  · rintro ⟨h1, h2, h3⟩
    rw [distinctSubsetSums_iff_disjoint]
    intro S hS T hT hdisj hsum
    rw [sum_subset_triple hxy hxz hyz hS, sum_subset_triple hxy hxz hyz hT] at hsum
    have hxST : ¬ (x ∈ S ∧ x ∈ T) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    have hyST : ¬ (y ∈ S ∧ y ∈ T) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    have hzST : ¬ (z ∈ S ∧ z ∈ T) := fun h ↦ Finset.disjoint_left.mp hdisj h.1 h.2
    have hempty : ∀ U : Finset ℕ, U ⊆ {x, y, z} → x ∉ U → y ∉ U → z ∉ U → U = ∅ :=
      fun U hU hxU hyU hzU ↦ eq_empty_iff_forall_notMem.mpr fun a haU ↦ by
        rcases mem_insert.mp (hU haU) with rfl | ha'
        · exact hxU haU
        · rcases mem_insert.mp ha' with rfl | ha''
          · exact hyU haU
          · exact hzU (mem_singleton.mp ha'' ▸ haU)
    by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;> by_cases hzS : z ∈ S <;>
      by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T <;> by_cases hzT : z ∈ T
    all_goals
      try exact False.elim (hxST ⟨hxS, hxT⟩)
      try exact False.elim (hyST ⟨hyS, hyT⟩)
      try exact False.elim (hzST ⟨hzS, hzT⟩)
      try (simp only [hxS, hyS, hzS, hxT, hyT, hzT, ↓reduceIte] at hsum; omega)
    exact ⟨hempty S hS hxS hyS hzS, hempty T hT hxT hyT hzT⟩

/-- Any finset `A : Finset ℕ` of at most three odd integers has distinct subset sums. -/
theorem distinctSubsetSums_of_card_le_three_of_odd {A : Finset ℕ} (hcard : #A ≤ 3)
    (hodd : ∀ x ∈ A, Odd x) : DistinctSubsetSums A := by
  have hpos : ∀ x ∈ A, 0 < x := fun x hx ↦ Odd.pos (hodd x hx)
  rcases lt_or_eq_of_le hcard with hlt | h3
  · exact distinctSubsetSums_of_card_le_two hpos (Nat.lt_succ_iff.mp hlt)
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h3
    rw [distinctSubsetSums_triple_iff (hpos x (by simp)) (hpos y (by simp)) (hpos z (by simp))
      hxy hxz hyz]
    rcases hodd x (by simp) with ⟨kx, rfl⟩; rcases hodd y (by simp) with ⟨ky, rfl⟩
    rcases hodd z (by simp) with ⟨kz, rfl⟩; omega

/-- A vertex of degree at most `3` whose incident edge labels are all odd under an injective edge
labeling is an AR-vertex. -/
theorem isARVertex_of_degree_le_three_of_odd {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v ≤ 3) (hodd : ∀ x ∈ incidentLabelFinset G f v, Odd x) :
    IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj]
  exact distinctSubsetSums_of_card_le_three_of_odd (card_incidentLabelFinset hinj v ▸ hdeg) hodd

/-- A vertex of degree `3` whose incident edge labels are distinct odd numbers is an AR-vertex. -/
theorem isARVertex_of_degree_three_of_odd {V : Type*} {G : SimpleGraph V}
    {f : G.EdgeLabeling ℕ} (hinj : Function.Injective f) {v : V} [Fintype (G.neighborSet v)]
    (hdeg : G.degree v = 3) (hodd : ∀ x ∈ incidentLabelFinset G f v, Odd x) :
    IsARVertex G f v :=
  isARVertex_of_degree_le_three_of_odd hinj hdeg.le hodd

/-- Three distinct positive natural numbers `{x, y, z}` have distinct subset sums if and only if
`x + y ≠ z` and `|(x : ℤ) - y| ≠ z`. -/
theorem distinctSubsetSums_triple_iff_abs {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    DistinctSubsetSums ({x, y, z} : Finset ℕ) ↔ x + y ≠ z ∧ |(x : ℤ) - y| ≠ (z : ℤ) := by
  rw [distinctSubsetSums_triple_iff hx hy hz hxy hxz hyz]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun habs ↦ ?_⟩,
    fun ⟨h1, habs⟩ ↦ ⟨h1, fun h2 ↦ habs ?_, fun h3 ↦ habs ?_⟩⟩
  · rcases le_total x y with hle | hle
    · rw [abs_of_nonpos (by omega)] at habs; exact h2 (by omega)
    · rw [abs_of_nonneg (by omega)] at habs; exact h3 (by omega)
  · rw [← h2, abs_of_nonpos (by omega)]; omega
  · rw [← h3, abs_of_nonneg (by omega)]; omega

/-- For strictly increasing positive integers `x < y < z`, `{x, y, z}` has distinct subset sums
if and only if `x + y ≠ z`. -/
theorem distinctSubsetSums_triple_of_lt {x y z : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    DistinctSubsetSums ({x, y, z} : Finset ℕ) ↔ x + y ≠ z := by
  rw [distinctSubsetSums_triple_iff hx (hx.trans hxy) ((hx.trans hxy).trans hyz)
    hxy.ne (hxy.trans hyz).ne hyz.ne]
  omega

/-- Graph-level characterization of a degree-three AR-vertex with distinct positive incident
labels `{x, y, z}` via `x + y ≠ z` and `|(x : ℤ) - y| ≠ z`. -/
theorem isARVertex_degree_three_iff {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {x y z : ℕ}
    (hlabels : incidentLabelFinset G f v = {x, y, z})
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsARVertex G f v ↔ x + y ≠ z ∧ |(x : ℤ) - y| ≠ (z : ℤ) := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_triple_iff_abs hx hy hz hxy hxz hyz

/-- Graph-level characterization of a degree-three AR-vertex with strictly ordered positive
incident labels `x < y < z`. -/
theorem isARVertex_degree_three_of_lt {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {x y z : ℕ}
    (hlabels : incidentLabelFinset G f v = {x, y, z})
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    IsARVertex G f v ↔ x + y ≠ z := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_triple_of_lt hx hxy hyz

/-! ### Three Incident Labels in Arithmetic Progression -/

/-- Three positive integers `{x, x + d, x + 2 * d}` in arithmetic progression (`0 < d`) have
distinct subset sums if and only if `x ≠ d`. -/
theorem distinctSubsetSums_ap_three {x d : ℕ} (hx : 0 < x) (hd : 0 < d) :
    DistinctSubsetSums ({x, x + d, x + 2 * d} : Finset ℕ) ↔ x ≠ d := by
  rw [distinctSubsetSums_triple_of_lt hx (by omega) (by omega)]; omega

/-- A vertex whose incident edge labels under an injective labeling are `{x, x + d, x + 2 * d}`
(`0 < x`, `0 < d`) is an AR-vertex if and only if `x ≠ d`. -/
theorem isARVertex_degree_three_ap {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {x d : ℕ}
    (hlabels : incidentLabelFinset G f v = {x, x + d, x + 2 * d}) (hx : 0 < x) (hd : 0 < d) :
    IsARVertex G f v ↔ x ≠ d := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_ap_three hx hd

/-! ### Labeling Independent Edges Avoiding Vertex Labels of Multiplicity at Most Two -/

private lemma allowedLabels_card_ge {V : Type*} (ℓ : V → ℕ) (X : Finset ℕ) (e : Sym2 V)
    [inst : DecidablePred fun c ↦ ∀ v ∈ e, c ≠ ℓ v] :
    #X - 2 ≤ #(X.filter fun c ↦ ∀ v ∈ e, c ≠ ℓ v) := by
  revert inst
  induction e using Sym2.inductionOn with
  | hf a b =>
    intro inst
    have hsdiff : X \ (X.filter fun c ↦ ∀ v ∈ s(a, b), c ≠ ℓ v) ⊆ ({ℓ a, ℓ b} : Finset ℕ) := by
      intro c hc
      rw [mem_sdiff, mem_filter] at hc
      have hnot : ¬ (c ≠ ℓ a ∧ c ≠ ℓ b) := fun h ↦ hc.2 ⟨hc.1, fun v hv ↦ by
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact h.1
        · exact h.2⟩
      rcases not_and_or.mp hnot with h1 | h2 <;> [rw [not_not] at h1; rw [not_not] at h2] <;>
        simp [‹_›]
    have hcard_sdiff : #(X \ (X.filter fun c ↦ ∀ v ∈ s(a, b), c ≠ ℓ v)) ≤ 2 :=
      (card_le_card hsdiff).trans (card_insert_le _ _)
    have hunion : X ⊆ (X.filter fun c ↦ ∀ v ∈ s(a, b), c ≠ ℓ v) ∪
        (X \ (X.filter fun c ↦ ∀ v ∈ s(a, b), c ≠ ℓ v)) := fun c hc ↦ by
      by_cases hct : c ∈ X.filter fun c ↦ ∀ v ∈ s(a, b), c ≠ ℓ v
      · exact mem_union_left _ hct
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hc, hct⟩)
    have hle := (card_le_card hunion).trans (card_union_le _ _)
    omega

/-- Given a finite vertex set `U` labelled by `ℓ : V → ℕ` with each label value appearing at most
twice in `U`, a set `M` of `4` pairwise vertex-disjoint edges with endpoints in `U`, and a set `X`
of `4` distinct numbers, there exists a bijection `g : M ≃ X` such that every edge label `g e` is
distinct from the vertex labels of its incident vertices. -/
theorem exists_independentEdgeLabeling_four {V : Type*} {U : Finset V} {ℓ : V → ℕ}
    (hℓ : ∀ c : ℕ, #(U.filter fun v ↦ ℓ v = c) ≤ 2) {M : Finset (Sym2 V)} (hM_card : #M = 4)
    (hM_disj : (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V))
    (hM_sub : ∀ e ∈ M, ∀ v ∈ e, v ∈ U) {X : Finset ℕ} (hX_card : #X = 4) :
    ∃ g : M ≃ X, ∀ e : M, ∀ v ∈ e.1, (g e : ℕ) ≠ ℓ v := by
  classical
  let t : M → Finset ℕ := fun e ↦ X.filter fun c ↦ ∀ v ∈ e.1, c ≠ ℓ v
  have ht_ge : ∀ e : M, 2 ≤ #(t e) := fun e ↦ by
    dsimp only [t]; convert (allowedLabels_card_ge ℓ X e.1).trans' (by omega : 2 ≤ #X - 2)
  have hbad_le_two : ∀ c ∈ X, ∀ S : Finset M, (∀ e ∈ S, c ∉ t e) → #S ≤ 2 := by
    intro c hcX S hSbad
    have hex : ∀ e : S, ∃ v ∈ e.1.1, ℓ v = c := fun e ↦ by
      have hnot := hSbad e.1 e.2
      simp only [t, mem_filter, hcX, true_and, not_forall, Decidable.not_not] at hnot
      obtain ⟨v, hv, hcv⟩ := hnot; exact ⟨v, hv, hcv.symm⟩
    choose φ hφ_mem hφ_eq using hex
    have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦ by
      by_contra hne
      have he_ne : e₁.1.1 ≠ e₂.1.1 := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      exact Set.disjoint_left.mp (hM_disj e₁.1.2 e₂.1.2 he_ne) (hφ_mem e₁) (heq ▸ hφ_mem e₂)
    have hφ_sub : univ.image φ ⊆ U.filter (fun v ↦ ℓ v = c) := fun v hv ↦ by
      obtain ⟨e, _, rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr ⟨hM_sub e.1.1 e.1.2 (φ e) (hφ_mem e), hφ_eq e⟩
    calc #S = Fintype.card S := (Fintype.card_coe S).symm
      _ = #(univ.image φ) := (card_image_of_injective univ hφ_inj).symm
      _ ≤ #(U.filter fun v ↦ ℓ v = c) := card_le_card hφ_sub
      _ ≤ 2 := hℓ c
  have hHall : ∀ S : Finset M, #S ≤ #(S.biUnion t) := fun S ↦ by
    by_cases hS0 : S = ∅
    · simp [hS0]
    · obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hS0
      by_cases hS2 : #S ≤ 2
      · exact hS2.trans ((ht_ge e₀).trans (card_le_card (subset_biUnion_of_mem t he₀)))
      · have hbi_eq : S.biUnion t = X := by
          ext c; simp only [mem_biUnion]
          refine ⟨fun ⟨e, _, hc⟩ ↦ (mem_filter.mp hc).1, fun hcX ↦ ?_⟩
          by_contra hnot; push Not at hnot
          have := hbad_le_two c hcX S hnot; omega
        have hS_le : #S ≤ #M := by simpa [Fintype.card_coe] using (card_le_univ S)
        rw [hbi_eq]; omega
  obtain ⟨g₀, hg₀_inj, hg₀_mem⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let g₁ : M → X := fun e ↦ ⟨g₀ e, (mem_filter.mp (hg₀_mem e)).1⟩
  have hg₁_bij : Function.Bijective g₁ := (Fintype.bijective_iff_injective_and_card g₁).mpr
    ⟨fun _ _ h ↦ hg₀_inj (congrArg Subtype.val h), by simp [hM_card, hX_card]⟩
  exact ⟨Equiv.ofBijective g₁ hg₁_bij, fun e v hv ↦ (mem_filter.mp (hg₀_mem e)).2 v hv⟩

/-- For any `k ≥ 4`, given a finite vertex set `U` labelled by `ℓ : V → ℕ` with each label value
appearing at most twice in `U`, a set `M` of `k` pairwise vertex-disjoint edges with endpoints in
`U`, and a set `X` of `k` distinct numbers, there exists a bijection `g : M ≃ X` such that every
edge label `g e` is distinct from the vertex labels of its incident vertices. -/
theorem exists_independentEdgeLabeling_of_four_le {V : Type*} {k : ℕ} (hk : 4 ≤ k)
    {U : Finset V} {ℓ : V → ℕ} (hℓ : ∀ c : ℕ, #(U.filter fun v ↦ ℓ v = c) ≤ 2)
    {M : Finset (Sym2 V)} (hM_card : #M = k)
    (hM_disj : (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V))
    (hM_sub : ∀ e ∈ M, ∀ v ∈ e, v ∈ U) {X : Finset ℕ} (hX_card : #X = k) :
    ∃ g : M ≃ X, ∀ e : M, ∀ v ∈ e.1, (g e : ℕ) ≠ ℓ v := by
  classical
  induction k, hk using Nat.le_induction generalizing M X with
  | base => exact exists_independentEdgeLabeling_four hℓ hM_card hM_disj hM_sub hX_card
  | succ m hm ih =>
    obtain ⟨e₀, he₀⟩ := card_pos.mp (by omega : 0 < #M)
    have ht_pos : 0 < #(X.filter fun c ↦ ∀ v ∈ e₀, c ≠ ℓ v) := by
      have h := allowedLabels_card_ge ℓ X e₀
      convert lt_of_lt_of_le (by omega : 0 < #X - 2) h
    obtain ⟨c₀, hc₀⟩ := card_pos.mp ht_pos
    obtain ⟨hc₀X, hc₀_ok⟩ := mem_filter.mp hc₀
    have hM'_card : #(M.erase e₀) = m := by rw [card_erase_of_mem he₀, hM_card]; omega
    have hX'_card : #(X.erase c₀) = m := by rw [card_erase_of_mem hc₀X, hX_card]; omega
    have hM'_disj : ((M.erase e₀ : Finset (Sym2 V)) : Set (Sym2 V)).Pairwise
        fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) :=
      hM_disj.mono fun _ hx ↦ mem_of_mem_erase hx
    have hM'_sub : ∀ e ∈ M.erase e₀, ∀ v ∈ e, v ∈ U :=
      fun e he ↦ hM_sub e (mem_of_mem_erase he)
    obtain ⟨g', hg'⟩ := ih hM'_card hM'_disj hM'_sub hX'_card
    let toFun : M → X := fun e ↦
      if h : e.1 = e₀ then ⟨c₀, hc₀X⟩
      else ⟨(g' ⟨e.1, mem_erase.mpr ⟨h, e.2⟩⟩).1,
        mem_of_mem_erase (g' ⟨e.1, mem_erase.mpr ⟨h, e.2⟩⟩).2⟩
    have htoFun_inj : Function.Injective toFun := fun e₁ e₂ heq ↦ by
      have hval := congrArg Subtype.val heq
      simp only [toFun] at hval
      split_ifs at hval with h1 h2 h2
      · exact Subtype.ext (h1.trans h2.symm)
      · exact False.elim ((mem_erase.mp (g' ⟨e₂.1, mem_erase.mpr ⟨h2, e₂.2⟩⟩).2).1 hval.symm)
      · exact False.elim ((mem_erase.mp (g' ⟨e₁.1, mem_erase.mpr ⟨h1, e₁.2⟩⟩).2).1 hval)
      · have hg'eq : (⟨e₁.1, mem_erase.mpr ⟨h1, e₁.2⟩⟩ : M.erase e₀) =
            ⟨e₂.1, mem_erase.mpr ⟨h2, e₂.2⟩⟩ := g'.injective (Subtype.ext hval)
        exact Subtype.ext (Subtype.mk.inj hg'eq)
    have hbij : Function.Bijective toFun :=
      (Fintype.bijective_iff_injective_and_card toFun).mpr
        ⟨htoFun_inj, by simp [hM_card, hX_card]⟩
    refine ⟨Equiv.ofBijective toFun hbij, fun ⟨e_val, he_mem⟩ v hv ↦ ?_⟩
    change (toFun ⟨e_val, he_mem⟩).1 ≠ ℓ v
    simp only [toFun]
    split_ifs with h
    · subst h; exact hc₀_ok v hv
    · exact hg' ⟨e_val, mem_erase.mpr ⟨h, he_mem⟩⟩ v hv

/-- Endpoint-pair formulation for any `k ≥ 4`: given `k` pairs of `2k` pairwise distinct vertices
with each vertex label appearing at most twice among those `2k` vertices, and a set `X` of `k`
distinct numbers, there exists a bijection `g : Fin k ≃ X` avoiding both endpoint labels on every
pair. -/
theorem exists_independentEdgeLabeling_pairs_of_four_le {V : Type*} {k : ℕ} (hk : 4 ≤ k)
    (p : Fin k → V × V) (ℓ : V → ℕ)
    (hinj : Function.Injective (fun ib : Fin k × Bool ↦ cond ib.2 (p ib.1).1 (p ib.1).2))
    (hℓ : ∀ c : ℕ,
      #(univ.filter fun ib : Fin k × Bool ↦ ℓ (cond ib.2 (p ib.1).1 (p ib.1).2) = c) ≤ 2)
    {X : Finset ℕ} (hX_card : #X = k) :
    ∃ g : Fin k ≃ X, ∀ i : Fin k, (g i : ℕ) ≠ ℓ (p i).1 ∧ (g i : ℕ) ≠ ℓ (p i).2 := by
  classical
  let endpt : Fin k × Bool → V := fun ib ↦ cond ib.2 (p ib.1).1 (p ib.1).2
  let U : Finset V := univ.image endpt
  let edgeOf : Fin k → Sym2 V := fun i ↦ s((p i).1, (p i).2)
  have hedge_inj : Function.Injective edgeOf := fun i j hij ↦ by
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg Prod.fst (hinj (show endpt (i, true) = endpt (j, true) from h1))
    · exact absurd (hinj (show endpt (i, true) = endpt (j, false) from h1)) (by simp)
  let M : Finset (Sym2 V) := univ.image edgeOf
  have hM_card : #M = k := by
    rw [card_image_of_injective univ hedge_inj, card_univ, Fintype.card_fin]
  have hM_disj : (M : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) := by
    intro e₁ he₁ e₂ he₂ hij
    obtain ⟨i, _, rfl⟩ := mem_image.mp he₁
    obtain ⟨j, _, rfl⟩ := mem_image.mp he₂
    have hij' : i ≠ j := fun h ↦ hij (congrArg edgeOf h)
    rw [Set.disjoint_left]; intro v hvi hvj
    rcases Sym2.mem_iff.mp hvi with rfl | rfl <;> rcases Sym2.mem_iff.mp hvj with h | h
    · exact hij' (congrArg Prod.fst (hinj (show endpt (i, true) = endpt (j, true) from h)))
    · exact absurd (hinj (show endpt (i, true) = endpt (j, false) from h)) (by simp)
    · exact absurd (hinj (show endpt (i, false) = endpt (j, true) from h)) (by simp)
    · exact hij' (congrArg Prod.fst (hinj (show endpt (i, false) = endpt (j, false) from h)))
  have hM_sub : ∀ e ∈ M, ∀ v ∈ e, v ∈ U := fun e he v hv ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact mem_image.mpr ⟨(i, true), mem_univ _, rfl⟩
    · exact mem_image.mpr ⟨(i, false), mem_univ _, rfl⟩
  have hℓU : ∀ c : ℕ, #(U.filter fun v ↦ ℓ v = c) ≤ 2 := fun c ↦ by
    have heq : U.filter (fun v ↦ ℓ v = c) =
        (univ.filter fun ib : Fin k × Bool ↦ ℓ (endpt ib) = c).image endpt := by
      ext v; simp only [U, mem_filter, mem_image, mem_univ, true_and]
      exact ⟨fun ⟨⟨ib, hib⟩, hc⟩ ↦ ⟨ib, hib.symm ▸ hc, hib⟩,
        fun ⟨ib, hc, hib⟩ ↦ ⟨⟨ib, hib⟩, hib ▸ hc⟩⟩
    rw [heq, card_image_of_injective _ hinj]; exact hℓ c
  obtain ⟨gM, hgM⟩ :=
    exists_independentEdgeLabeling_of_four_le hk hℓU hM_card hM_disj hM_sub hX_card
  let eFin : Fin k ≃ M :=
    Equiv.ofBijective (fun i ↦ ⟨edgeOf i, mem_image_of_mem edgeOf (mem_univ i)⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ hedge_inj (congrArg Subtype.val h), by simp [hM_card]⟩)
  refine ⟨eFin.trans gM, fun i ↦ ⟨hgM (eFin i) (p i).1 (Sym2.mem_mk_left _ _),
    hgM (eFin i) (p i).2 (Sym2.mem_mk_right _ _)⟩⟩

/-- Endpoint-pair formulation of the `4`-edge labeling lemma (`8` distinct vertices, `#X = 4`). -/
theorem exists_independentEdgeLabeling_four_pairs {V : Type*} (p : Fin 4 → V × V) (ℓ : V → ℕ)
    (hinj : Function.Injective (fun ib : Fin 4 × Bool ↦ cond ib.2 (p ib.1).1 (p ib.1).2))
    (hℓ : ∀ c : ℕ,
      #(univ.filter fun ib : Fin 4 × Bool ↦ ℓ (cond ib.2 (p ib.1).1 (p ib.1).2) = c) ≤ 2)
    {X : Finset ℕ} (hX_card : #X = 4) :
    ∃ g : Fin 4 ≃ X, ∀ i : Fin 4, (g i : ℕ) ≠ ℓ (p i).1 ∧ (g i : ℕ) ≠ ℓ (p i).2 :=
  exists_independentEdgeLabeling_pairs_of_four_le (le_refl 4) p ℓ hinj hℓ hX_card

/-! ### Translation of Sets of Size at Most Four -/

private lemma eq_empty_of_disjoint_shift_sum {A S T : Finset ℕ} (hcard : #A ≤ 4)
    (hA : DistinctSubsetSums A) {k : ℕ} (hk : ∀ x ∈ A, x ≤ k)
    (hS : S ⊆ A) (hT : T ⊆ A) (hdisj : Disjoint S T) (hle : #S ≤ #T)
    (hsum : #S * k + (∑ x ∈ S, x) = #T * k + ∑ x ∈ T, x) : S = ∅ ∧ T = ∅ := by
  have hST_card : #S + #T ≤ 4 := by
    rw [← card_union_of_disjoint hdisj]; exact (card_le_card (union_subset hS hT)).trans hcard
  rcases eq_or_lt_of_le hle with heq_card | hlt_card
  · rw [heq_card] at hsum; exact distinctSubsetSums_iff_disjoint.mp hA S hS T hT hdisj (by omega)
  · exfalso
    rcases eq_or_ne #S 0 with hS0 | hSne
    · rw [card_eq_zero.mp hS0] at hsum hlt_card
      simp only [card_empty, zero_mul, sum_empty, zero_add] at hsum hlt_card
      obtain ⟨y, hy⟩ := card_pos.mp hlt_card
      have := pos_of_mem_distinctSubsetSums hA (hT hy); have := le_sum_of_mem hy; omega
    · obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : #S = 1)
      have ha_le : a ≤ k := hk a (hS (mem_singleton_self a))
      obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < #T)
      have := pos_of_mem_distinctSubsetSums hA (hT hy); have := le_sum_of_mem hy
      have hTk : 2 * k ≤ #T * k := Nat.mul_le_mul_right k (by omega : 2 ≤ #T)
      simp only [card_singleton, one_mul, sum_singleton] at hsum; omega

/-- If `A : Finset ℕ` has at most `4` elements and `DistinctSubsetSums A`, then for every `k`
at least as large as every element of `A`, the translated set `A.image (k + ·)` also has distinct
subset sums. -/
theorem distinctSubsetSums_shift_of_card_le_four {A : Finset ℕ} (hcard : #A ≤ 4)
    (hA : DistinctSubsetSums A) {k : ℕ} (hk : ∀ x ∈ A, x ≤ k) :
    DistinctSubsetSums (A.image (k + ·)) := by
  rw [distinctSubsetSums_iff_disjoint]
  intro S' hS' T' hT' hdisj' hsum'
  let S := A.filter fun x ↦ k + x ∈ S'
  let T := A.filter fun x ↦ k + x ∈ T'
  have hS_img : S.image (k + ·) = S' := by
    ext y; simp only [S, mem_image, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, hxA, rfl⟩ := mem_image.mp (hS' hy); exact ⟨x, ⟨hxA, hy⟩, rfl⟩
  have hT_img : T.image (k + ·) = T' := by
    ext y; simp only [T, mem_image, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, hxA, rfl⟩ := mem_image.mp (hT' hy); exact ⟨x, ⟨hxA, hy⟩, rfl⟩
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT ↦
    Finset.disjoint_left.mp hdisj' (mem_filter.mp hxS).2 (mem_filter.mp hxT).2
  have hsum : #S * k + (∑ x ∈ S, x) = #T * k + ∑ x ∈ T, x := by
    rw [← hS_img, ← hT_img, sum_image (fun _ _ _ _ h ↦ add_left_cancel h),
      sum_image (fun _ _ _ _ h ↦ add_left_cancel h), sum_add_distrib, sum_add_distrib,
      sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hsum'
    exact hsum'
  have ⟨hS0, hT0⟩ : S = ∅ ∧ T = ∅ := by
    rcases le_total #S #T with hle | hle
    · exact eq_empty_of_disjoint_shift_sum hcard hA hk (filter_subset _ _) (filter_subset _ _)
        hdisj hle hsum
    · obtain ⟨hT0, hS0⟩ := eq_empty_of_disjoint_shift_sum hcard hA hk (filter_subset _ _)
        (filter_subset _ _) hdisj.symm hle hsum.symm
      exact ⟨hS0, hT0⟩
  rw [← hS_img, ← hT_img, hS0, hT0, image_empty]; exact ⟨rfl, rfl⟩

/-- If `{a₁, a₂, a₃, a₄}` (`a₁ < a₂ < a₃ < a₄`) has distinct subset sums and `a₄ ≤ k`, then
`{k + a₁, k + a₂, k + a₃, k + a₄}` also has distinct subset sums. -/
theorem distinctSubsetSums_shift_four {a₁ a₂ a₃ a₄ k : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (h₃₄ : a₃ < a₄) (hk : a₄ ≤ k) (hA : DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ)) :
    DistinctSubsetSums ({k + a₁, k + a₂, k + a₃, k + a₄} : Finset ℕ) := by
  have hcard : #({a₁, a₂, a₃, a₄} : Finset ℕ) ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  have hkA : ∀ x ∈ ({a₁, a₂, a₃, a₄} : Finset ℕ), x ≤ k := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl | rfl <;> omega
  simpa [image_insert] using distinctSubsetSums_shift_of_card_le_four hcard hA hkA

/-- Three-element specialization of translation invariance: if `{a₁, a₂, a₃}` (`a₁ < a₂ < a₃`) has
distinct subset sums and `a₃ ≤ k`, then `{k + a₁, k + a₂, k + a₃}` also has distinct subset
sums. -/
theorem distinctSubsetSums_shift_three {a₁ a₂ a₃ k : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hk : a₃ ≤ k) (hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ)) :
    DistinctSubsetSums ({k + a₁, k + a₂, k + a₃} : Finset ℕ) := by
  have hcard : #({a₁, a₂, a₃} : Finset ℕ) ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have hkA : ∀ x ∈ ({a₁, a₂, a₃} : Finset ℕ), x ≤ k := fun x hx ↦ by
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
  simpa [image_insert] using distinctSubsetSums_shift_of_card_le_four hcard hA hkA

/-- Graph-level shift criterion: if `u` is an AR-vertex of degree at most `4` with all incident
labels at most `k`, any vertex `v` whose incident labels equal `(incidentLabelFinset H g u).image
(k + ·)` under an injective labeling is an AR-vertex. -/
theorem isARVertex_of_shift_le_four {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {f : G.EdgeLabeling ℕ} {g : H.EdgeLabeling ℕ} (hinj_f : Function.Injective f)
    (hinj_g : Function.Injective g) {v : V} {u : W}
    [Fintype (G.incidenceSet v)] [Fintype (H.neighborSet u)]
    (hu : IsARVertex H g u) (hdeg : H.degree u ≤ 4)
    {k : ℕ} (hk : ∀ x ∈ incidentLabelFinset H g u, x ≤ k)
    (hlabels : incidentLabelFinset G f v = (incidentLabelFinset H g u).image (k + ·)) :
    IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj_f, hlabels]
  exact distinctSubsetSums_shift_of_card_le_four
    (card_incidentLabelFinset hinj_g u ▸ hdeg)
    ((isARVertex_iff_incidentLabelFinset hinj_g).mp hu) hk

/-! ### Adjoining an Odd Label to Even Labels -/

private lemma two_dvd_sum_of_even {A S : Finset ℕ} (heven : ∀ x ∈ A, Even x) (hS : S ⊆ A) :
    2 ∣ ∑ x ∈ S, x :=
  Finset.dvd_sum fun x hx ↦ even_iff_two_dvd.mp (heven x (hS hx))

/-- If `A` has distinct subset sums and all elements of `A` are even, then adjoining any odd
number `b` preserves `DistinctSubsetSums`. -/
theorem distinctSubsetSums_insert_odd_of_even {A : Finset ℕ} (hA : DistinctSubsetSums A)
    (heven : ∀ x ∈ A, Even x) {b : ℕ} (hb : Odd b) :
    DistinctSubsetSums (insert b A) := by
  have hb_not_dvd : ¬ (2 ∣ b) := by rcases hb with ⟨m, rfl⟩; omega
  rw [distinctSubsetSums_iff]
  intro S hS T hT hsum
  by_cases hbS : b ∈ S <;> by_cases hbT : b ∈ T
  · rw [← insert_erase hbS, ← insert_erase hbT, sum_insert (notMem_erase b _),
      sum_insert (notMem_erase b _)] at hsum
    have heq := distinctSubsetSums_iff.mp hA (S.erase b) (subset_insert_iff.mp hS)
      (T.erase b) (subset_insert_iff.mp hT) (by omega)
    rw [← insert_erase hbS, ← insert_erase hbT, heq]
  · exfalso
    rw [← insert_erase hbS, sum_insert (notMem_erase b _)] at hsum
    have := two_dvd_sum_of_even heven (subset_insert_iff.mp hS)
    have := two_dvd_sum_of_even heven ((subset_insert_iff_of_notMem hbT).mp hT)
    exact hb_not_dvd (by omega)
  · exfalso
    rw [← insert_erase hbT, sum_insert (notMem_erase b _)] at hsum
    have := two_dvd_sum_of_even heven ((subset_insert_iff_of_notMem hbS).mp hS)
    have := two_dvd_sum_of_even heven (subset_insert_iff.mp hT)
    exact hb_not_dvd (by omega)
  · exact distinctSubsetSums_iff.mp hA S ((subset_insert_iff_of_notMem hbS).mp hS)
      T ((subset_insert_iff_of_notMem hbT).mp hT) hsum

/-- Graph-level criterion for adjoining an odd edge label `b` to an even-labelled set `A` with
distinct subset sums. -/
theorem isARVertex_insert_odd_of_even {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {A : Finset ℕ} {b : ℕ}
    (hlabels : incidentLabelFinset G f v = insert b A) (hA : DistinctSubsetSums A)
    (heven : ∀ x ∈ A, Even x) (hb : Odd b) : IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_insert_odd_of_even hA heven hb

/-! ### At Most Ten Forbidden Fourth Labels and Degree-Four Consequences -/

/-- The at most `10` positive integer values of `a₄ ∉ {a₁, a₂, a₃}` that can create duplicate
subset sums when adjoined to `{a₁, a₂, a₃}` (`a₁ < a₂ < a₃`). -/
def forbiddenFourthValues (a₁ a₂ a₃ : ℕ) : Finset ℕ :=
  {a₂ - a₁, a₃ - a₂, a₃ - a₁, Int.natAbs ((a₃ : ℤ) - (a₁ + a₂)),
   a₃ + a₁ - a₂, a₃ + a₂ - a₁, a₁ + a₂, a₁ + a₃, a₂ + a₃, a₁ + a₂ + a₃}

lemma forbiddenFourthValues_def (a₁ a₂ a₃ : ℕ) :
    forbiddenFourthValues a₁ a₂ a₃ =
      {a₂ - a₁, a₃ - a₂, a₃ - a₁, Int.natAbs ((a₃ : ℤ) - (a₁ + a₂)),
       a₃ + a₁ - a₂, a₃ + a₂ - a₁, a₁ + a₂, a₁ + a₃, a₂ + a₃, a₁ + a₂ + a₃} := by
  rfl

@[simp]
lemma mem_forbiddenFourthValues_iff {a₁ a₂ a₃ x : ℕ} :
    x ∈ forbiddenFourthValues a₁ a₂ a₃ ↔
      x = a₂ - a₁ ∨ x = a₃ - a₂ ∨ x = a₃ - a₁ ∨ x = Int.natAbs ((a₃ : ℤ) - (a₁ + a₂)) ∨
        x = a₃ + a₁ - a₂ ∨ x = a₃ + a₂ - a₁ ∨ x = a₁ + a₂ ∨ x = a₁ + a₃ ∨
        x = a₂ + a₃ ∨ x = a₁ + a₂ + a₃ := by
  simp [forbiddenFourthValues_def]

/-- `forbiddenFourthValues a₁ a₂ a₃` has cardinality at most `10`. -/
theorem card_forbiddenFourthValues_le (a₁ a₂ a₃ : ℕ) :
    #(forbiddenFourthValues a₁ a₂ a₃) ≤ 10 := by
  rw [forbiddenFourthValues_def]
  repeat refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

private lemma insert_fourth_eq_quadruple (a₁ a₂ a₃ a₄ : ℕ) :
    ({a₁, a₂, a₃, a₄} : Finset ℕ) = insert a₄ {a₁, a₂, a₃} := by
  ext x; simp [or_comm, or_left_comm]

private lemma not_distinctSubsetSums_insert_of_sum_eq {B S₀ T : Finset ℕ} {a₄ : ℕ}
    (ha₄ : a₄ ∉ B) (hS₀ : S₀ ⊆ B) (hT : T ⊆ B)
    (hsum : a₄ + (∑ x ∈ S₀, x) = ∑ x ∈ T, x) :
    ¬ DistinctSubsetSums (insert a₄ B) := fun h ↦ by
  have ha₄S₀ : a₄ ∉ S₀ := fun hm ↦ ha₄ (hS₀ hm)
  have ha₄T : a₄ ∉ T := fun hm ↦ ha₄ (hT hm)
  have heq := distinctSubsetSums_iff.mp h (insert a₄ S₀) (insert_subset_insert a₄ hS₀)
    T (hT.trans (subset_insert a₄ B)) (by rw [sum_insert ha₄S₀, hsum])
  exact ha₄T (heq ▸ mem_insert_self a₄ S₀)

private lemma diff_mem_forbiddenFourthValues {a₁ a₂ a₃ a₄ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (ha₄_pos : 0 < a₄)
    (ha₄_ne : a₄ ≠ a₁ ∧ a₄ ≠ a₂ ∧ a₄ ≠ a₃) {S₀ T : Finset ℕ}
    (hS₀ : S₀ ⊆ {a₁, a₂, a₃}) (hT : T ⊆ {a₁, a₂, a₃}) (hdisj : Disjoint S₀ T)
    (heq : a₄ + (∑ x ∈ S₀, x) = ∑ x ∈ T, x) :
    a₄ ∈ forbiddenFourthValues a₁ a₂ a₃ := by
  rw [sum_subset_triple h₁₂.ne (h₁₂.trans h₂₃).ne h₂₃.ne hS₀,
    sum_subset_triple h₁₂.ne (h₁₂.trans h₂₃).ne h₂₃.ne hT] at heq
  rcases ite_disjoint_cases (x := a₁) hdisj with ⟨h1S, h1T⟩ | ⟨h1S, h1T⟩ | ⟨h1S, h1T⟩ <;>
    rcases ite_disjoint_cases (x := a₂) hdisj with ⟨h2S, h2T⟩ | ⟨h2S, h2T⟩ | ⟨h2S, h2T⟩ <;>
    rcases ite_disjoint_cases (x := a₃) hdisj with ⟨h3S, h3T⟩ | ⟨h3S, h3T⟩ | ⟨h3S, h3T⟩ <;>
    rw [h1S, h1T, h2S, h2T, h3S, h3T] at heq
  all_goals try omega
  · simp [forbiddenFourthValues_def, show a₄ = a₃ - a₂ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₂ + a₃ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₃ - a₁ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = Int.natAbs ((a₃ : ℤ) - (a₁ + a₂)) by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₂ - a₁ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₃ + a₂ - a₁ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₁ + a₃ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₃ + a₁ - a₂ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₁ + a₂ by omega]
  · simp [forbiddenFourthValues_def, show a₄ = Int.natAbs ((a₃ : ℤ) - (a₁ + a₂)) by omega]
  · simp [forbiddenFourthValues_def, show a₄ = a₁ + a₂ + a₃ by omega]

/-- If `{a₁, a₂, a₃}` (`a₁ < a₂ < a₃`) has distinct subset sums and `a₄` is a positive integer
not in `{a₁, a₂, a₃}`, then `{a₁, a₂, a₃, a₄}` has distinct subset sums if and only if
`a₄ ∉ forbiddenFourthValues a₁ a₂ a₃`. -/
theorem distinctSubsetSums_quadruple_iff {a₁ a₂ a₃ a₄ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ)) (ha₄_pos : 0 < a₄)
    (ha₄_notMem : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ)) :
    DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ) ↔ a₄ ∉ forbiddenFourthValues a₁ a₂ a₃ := by
  have ha₁_pos : 0 < a₁ := pos_of_mem_distinctSubsetSums hA (by simp)
  have hsum_ne : a₁ + a₂ ≠ a₃ := (distinctSubsetSums_triple_of_lt ha₁_pos h₁₂ h₂₃).mp hA
  have ha₄_ne : a₄ ≠ a₁ ∧ a₄ ≠ a₂ ∧ a₄ ≠ a₃ := by simpa [not_or] using ha₄_notMem
  rw [insert_fourth_eq_quadruple]
  constructor
  · intro hquad hmem
    rw [mem_forbiddenFourthValues_iff] at hmem
    rcases hmem with rfl | rfl | rfl | h4 | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₁}) (T := {a₂})
        (by simp) (by simp) (by simp; omega) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₂}) (T := {a₃})
        (by simp) (by simp) (by simp; omega) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₁}) (T := {a₃})
        (by simp) (by simp) (by simp; omega) hquad
    · rcases lt_or_gt_of_ne hsum_ne with hlt | hgt
      · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₁, a₂}) (T := {a₃})
          (by simp [insert_subset_iff]) (by simp)
          (by rw [sum_pair h₁₂.ne, sum_singleton]; omega) hquad
      · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₃}) (T := {a₁, a₂})
          (by simp) (by simp [insert_subset_iff])
          (by rw [sum_singleton, sum_pair h₁₂.ne]; omega) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₂}) (T := {a₁, a₃})
        (by simp) (by simp [insert_subset_iff])
        (by rw [sum_singleton, sum_pair (h₁₂.trans h₂₃).ne]; omega) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := {a₁}) (T := {a₂, a₃})
        (by simp) (by simp) (by rw [sum_singleton, sum_pair h₂₃.ne]; omega) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := ∅) (T := {a₁, a₂})
        (empty_subset _) (by simp [insert_subset_iff])
        (by rw [sum_empty, add_zero, sum_pair h₁₂.ne]) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := ∅) (T := {a₁, a₃})
        (empty_subset _) (by simp [insert_subset_iff])
        (by rw [sum_empty, add_zero, sum_pair (h₁₂.trans h₂₃).ne]) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := ∅) (T := {a₂, a₃})
        (empty_subset _) (by simp) (by rw [sum_empty, add_zero, sum_pair h₂₃.ne]) hquad
    · exact not_distinctSubsetSums_insert_of_sum_eq ha₄_notMem (S₀ := ∅) (T := {a₁, a₂, a₃})
        (empty_subset _) Subset.rfl
        (by rw [sum_empty, add_zero, sum_insert (by simp [h₁₂.ne, (h₁₂.trans h₂₃).ne]),
          sum_pair h₂₃.ne, add_assoc]) hquad
  · intro hnotMem
    rw [distinctSubsetSums_iff_disjoint]
    intro S hS T hT hdisj hsum
    by_cases ha₄S : a₄ ∈ S
    · exfalso
      have ha₄T : a₄ ∉ T := Finset.disjoint_left.mp hdisj ha₄S
      rw [← insert_erase ha₄S, sum_insert (notMem_erase a₄ S)] at hsum
      exact hnotMem (diff_mem_forbiddenFourthValues h₁₂ h₂₃ ha₄_pos ha₄_ne
        (subset_insert_iff.mp hS) ((subset_insert_iff_of_notMem ha₄T).mp hT)
        (disjoint_of_subset_left (erase_subset a₄ S) hdisj) hsum)
    · by_cases ha₄T : a₄ ∈ T
      · exfalso
        rw [← insert_erase ha₄T, sum_insert (notMem_erase a₄ T)] at hsum
        exact hnotMem (diff_mem_forbiddenFourthValues h₁₂ h₂₃ ha₄_pos ha₄_ne
          (subset_insert_iff.mp hT) ((subset_insert_iff_of_notMem ha₄S).mp hS)
          (disjoint_of_subset_left (erase_subset a₄ T) hdisj.symm) hsum.symm)
      · exact distinctSubsetSums_iff_disjoint.mp hA
          S ((subset_insert_iff_of_notMem ha₄S).mp hS)
          T ((subset_insert_iff_of_notMem ha₄T).mp hT) hdisj hsum

/-- If `{a₁, a₂, a₃}` (`a₁ < a₂ < a₃`) has distinct subset sums, there are at most `10` positive
integers `a₄ ∉ {a₁, a₂, a₃}` for which `{a₁, a₂, a₃, a₄}` fails to have distinct subset sums. -/
theorem ncard_badFourthValues_le_ten {a₁ a₂ a₃ : ℕ} (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃)
    (hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ)) :
    {a₄ : ℕ | 0 < a₄ ∧ a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ) ∧
      ¬ DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ)}.ncard ≤ 10 := by
  have hsub : {a₄ : ℕ | 0 < a₄ ∧ a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ) ∧
      ¬ DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ)} ⊆
      (forbiddenFourthValues a₁ a₂ a₃ : Set ℕ) := by
    rintro a₄ ⟨hpos, hnotMem, hbad⟩
    rw [Finset.mem_coe]; by_contra h
    exact hbad ((distinctSubsetSums_quadruple_iff h₁₂ h₂₃ hA hpos hnotMem).mpr h)
  calc _ ≤ (forbiddenFourthValues a₁ a₂ a₃ : Set ℕ).ncard :=
      Set.ncard_le_ncard hsub (forbiddenFourthValues a₁ a₂ a₃).finite_toSet
    _ = #(forbiddenFourthValues a₁ a₂ a₃) := Set.ncard_coe_finset _
    _ ≤ 10 := card_forbiddenFourthValues_le a₁ a₂ a₃

/-- Graph-level characterization of a degree-four AR-vertex extending `{a₁, a₂, a₃}`
(`a₁ < a₂ < a₃`) by `a₄ ∉ {a₁, a₂, a₃}`. -/
theorem isARVertex_degree_four_iff {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {a₁ a₂ a₃ a₄ : ℕ}
    (hlabels : incidentLabelFinset G f v = {a₁, a₂, a₃, a₄})
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ))
    (ha₄_pos : 0 < a₄) (ha₄_notMem : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ)) :
    IsARVertex G f v ↔ a₄ ∉ forbiddenFourthValues a₁ a₂ a₃ := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_quadruple_iff h₁₂ h₂₃ hA ha₄_pos ha₄_notMem

/-! ### Three Odd Labels Plus an Even Label, Odd Label, or AP Extension -/

private lemma distinctSubsetSums_three_odd_insert_even_lt {a₁ a₂ a₃ c : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (ha₁ : Odd a₁) (ha₂ : Odd a₂) (ha₃ : Odd a₃)
    (hc : Even c) (ha₃c : a₃ < c)
    (h12 : a₁ + a₂ ≠ c) (h13 : a₁ + a₃ ≠ c) (h23 : a₂ + a₃ ≠ c) :
    DistinctSubsetSums ({a₁, a₂, a₃, c} : Finset ℕ) := by
  have hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ) := by
    refine distinctSubsetSums_of_card_le_three_of_odd
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))) fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hc_pos : 0 < c := (Odd.pos ha₃).trans ha₃c
  have hc_notMem : c ∉ ({a₁, a₂, a₃} : Finset ℕ) := by simp; omega
  rw [distinctSubsetSums_quadruple_iff h₁₂ h₂₃ hA hc_pos hc_notMem, mem_forbiddenFourthValues_iff]
  rcases ha₁ with ⟨k₁, rfl⟩; rcases ha₂ with ⟨k₂, rfl⟩
  rcases ha₃ with ⟨k₃, rfl⟩; rcases hc with ⟨kc, rfl⟩; omega

/-- If `a₁, a₂, a₃` are distinct odd numbers and `c` is an even number greater than all three
such that no pair of `{a₁, a₂, a₃}` sums to `c`, then `{a₁, a₂, a₃, c}` has distinct subset
sums. -/
theorem distinctSubsetSums_three_odd_insert_even {a₁ a₂ a₃ c : ℕ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) (ha₃ : Odd a₃) (hc : Even c)
    (hc₁ : a₁ < c) (hc₂ : a₂ < c) (hc₃ : a₃ < c)
    (hsum₁₂ : a₁ + a₂ ≠ c) (hsum₁₃ : a₁ + a₃ ≠ c) (hsum₂₃ : a₂ + a₃ ≠ c) :
    DistinctSubsetSums ({a₁, a₂, a₃, c} : Finset ℕ) := by
  have hperm : ∀ x y z : ℕ, (∀ u, u ∈ ({x, y, z} : Finset ℕ) ↔ u ∈ ({a₁, a₂, a₃} : Finset ℕ)) →
      x < y → y < z → Odd x → Odd y → Odd z → z < c →
      x + y ≠ c → x + z ≠ c → y + z ≠ c →
      DistinctSubsetSums ({a₁, a₂, a₃, c} : Finset ℕ) := by
    intro x y z heq hxy hyz hx hy hz hzc hxyc hxzc hyzc
    rw [insert_fourth_eq_quadruple, ← Finset.ext_iff.mpr heq, ← insert_fourth_eq_quadruple]
    exact distinctSubsetSums_three_odd_insert_even_lt hxy hyz hx hy hz hc hzc hxyc hxzc hyzc
  rcases lt_or_gt_of_ne h₁₂ with l12 | l21 <;>
    rcases lt_or_gt_of_ne h₁₃ with l13 | l31 <;>
    rcases lt_or_gt_of_ne h₂₃ with l23 | l32
  · exact hperm a₁ a₂ a₃ (fun _ ↦ Iff.rfl) l12 l23 ha₁ ha₂ ha₃ hc₃ hsum₁₂ hsum₁₃ hsum₂₃
  · exact hperm a₁ a₃ a₂ (by intro u; simp only [mem_insert, mem_singleton]; tauto) l13 l32
      ha₁ ha₃ ha₂ hc₂ hsum₁₃ hsum₁₂ (by omega)
  · omega
  · exact hperm a₃ a₁ a₂ (by intro u; simp only [mem_insert, mem_singleton]; tauto) l31 l12
      ha₃ ha₁ ha₂ hc₂ (by omega) (by omega) hsum₁₂
  · exact hperm a₂ a₁ a₃ (by intro u; simp only [mem_insert, mem_singleton]; tauto) l21 l13
      ha₂ ha₁ ha₃ hc₃ (by omega) hsum₂₃ hsum₁₃
  · omega
  · exact hperm a₂ a₃ a₁ (by intro u; simp only [mem_insert, mem_singleton]; tauto) l23 l31
      ha₂ ha₃ ha₁ hc₁ hsum₂₃ (by omega) (by omega)
  · exact hperm a₃ a₂ a₁ (by intro u; simp only [mem_insert, mem_singleton]; tauto) l32 l21
      ha₃ ha₂ ha₁ hc₁ (by omega) (by omega) (by omega)

/-- Graph-level version of the three-odd-plus-even AR-vertex criterion. -/
theorem isARVertex_three_odd_insert_even {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {a₁ a₂ a₃ c : ℕ}
    (hlabels : incidentLabelFinset G f v = {a₁, a₂, a₃, c})
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) (ha₃ : Odd a₃) (hc : Even c)
    (hc₁ : a₁ < c) (hc₂ : a₂ < c) (hc₃ : a₃ < c)
    (hsum₁₂ : a₁ + a₂ ≠ c) (hsum₁₃ : a₁ + a₃ ≠ c) (hsum₂₃ : a₂ + a₃ ≠ c) :
    IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_three_odd_insert_even h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hc
    hc₁ hc₂ hc₃ hsum₁₂ hsum₁₃ hsum₂₃

/-- If `a₁ < a₂ < a₃ < a₄` are odd numbers, `{a₁, a₂, a₃, a₄}` has distinct subset sums if
(and in fact if and only if) `a₁ + a₂ + a₃ ≠ a₄` and `a₁ + a₄ ≠ a₂ + a₃`. -/
theorem distinctSubsetSums_quadruple_of_odd {a₁ a₂ a₃ a₄ : ℕ}
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄)
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) (ha₃ : Odd a₃) (ha₄ : Odd a₄)
    (hsum3 : a₁ + a₂ + a₃ ≠ a₄) (hsum2 : a₁ + a₄ ≠ a₂ + a₃) :
    DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
  have hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ) := by
    refine distinctSubsetSums_of_card_le_three_of_odd
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _))) fun x hx ↦ ?_
    simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have ha₄_pos : 0 < a₄ := Odd.pos ha₄
  have ha₄_notMem : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ) := by simp; omega
  rw [distinctSubsetSums_quadruple_iff h₁₂ h₂₃ hA ha₄_pos ha₄_notMem, mem_forbiddenFourthValues_iff]
  rcases ha₁ with ⟨k₁, rfl⟩; rcases ha₂ with ⟨k₂, rfl⟩
  rcases ha₃ with ⟨k₃, rfl⟩; rcases ha₄ with ⟨k₄, rfl⟩; omega

/-- Graph-level version of the four-odd-labels AR-vertex criterion (`a₁ < a₂ < a₃ < a₄`). -/
theorem isARVertex_degree_four_of_odd {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {a₁ a₂ a₃ a₄ : ℕ}
    (hlabels : incidentLabelFinset G f v = {a₁, a₂, a₃, a₄})
    (h₁₂ : a₁ < a₂) (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄)
    (ha₁ : Odd a₁) (ha₂ : Odd a₂) (ha₃ : Odd a₃) (ha₄ : Odd a₄)
    (hsum3 : a₁ + a₂ + a₃ ≠ a₄) (hsum2 : a₁ + a₄ ≠ a₂ + a₃) :
    IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_quadruple_of_odd h₁₂ h₂₃ h₃₄ ha₁ ha₂ ha₃ ha₄ hsum3 hsum2

/-- If `a₁, a₂, a₃` are in arithmetic progression (`a₂ = a₁ + d`, `a₃ = a₁ + 2 * d`) with
`0 < d < a₁`, and `a₄` is a positive integer outside `{a₁, a₂, a₃}` and outside the `8`-element
forbidden set `{d, 2 * d, a₁ - d, a₃ + d, a₁ + a₂, a₁ + a₃, a₂ + a₃, a₁ + a₂ + a₃}`, then
`{a₁, a₂, a₃, a₄}` has distinct subset sums. -/
theorem distinctSubsetSums_ap_three_insert {a₁ a₂ a₃ a₄ d : ℕ}
    (ha₂ : a₂ = a₁ + d) (ha₃ : a₃ = a₁ + 2 * d) (hd_pos : 0 < d) (hd_lt : d < a₁)
    (ha₄_pos : 0 < a₄) (ha₄_notMem : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ))
    (ha₄_forb : a₄ ∉ ({d, 2 * d, a₁ - d, a₃ + d, a₁ + a₂, a₁ + a₃, a₂ + a₃,
      a₁ + a₂ + a₃} : Finset ℕ)) :
    DistinctSubsetSums ({a₁, a₂, a₃, a₄} : Finset ℕ) := by
  have hA : DistinctSubsetSums ({a₁, a₂, a₃} : Finset ℕ) := by
    rw [ha₂, ha₃]
    exact (distinctSubsetSums_ap_three (hd_pos.trans hd_lt) hd_pos).mpr (by omega)
  rw [distinctSubsetSums_quadruple_iff (by omega) (by omega) hA ha₄_pos ha₄_notMem,
    mem_forbiddenFourthValues_iff]
  simp only [mem_insert, mem_singleton, not_or] at ha₄_notMem ha₄_forb; omega

/-- Graph-level version of the three-term arithmetic progression plus fourth label criterion. -/
theorem isARVertex_degree_four_ap_insert {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {a₁ a₂ a₃ a₄ d : ℕ}
    (hlabels : incidentLabelFinset G f v = {a₁, a₂, a₃, a₄})
    (ha₂ : a₂ = a₁ + d) (ha₃ : a₃ = a₁ + 2 * d) (hd_pos : 0 < d) (hd_lt : d < a₁)
    (ha₄_pos : 0 < a₄) (ha₄_notMem : a₄ ∉ ({a₁, a₂, a₃} : Finset ℕ))
    (ha₄_forb : a₄ ∉ ({d, 2 * d, a₁ - d, a₃ + d, a₁ + a₂, a₁ + a₃, a₂ + a₃,
      a₁ + a₂ + a₃} : Finset ℕ)) :
    IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_ap_three_insert ha₂ ha₃ hd_pos hd_lt ha₄_pos ha₄_notMem ha₄_forb

/-! ### Adjoining a Label Exceeding the Total Sum -/

/-- If `A` has distinct subset sums and `b > ∑ x ∈ A, x`, then `insert b A` also has distinct
subset sums. -/
theorem distinctSubsetSums_insert_gt_sum {A : Finset ℕ} (hA : DistinctSubsetSums A) {b : ℕ}
    (hb : (∑ x ∈ A, x) < b) : DistinctSubsetSums (insert b A) := by
  rw [distinctSubsetSums_iff]
  intro S hS T hT hsum
  by_cases hbS : b ∈ S <;> by_cases hbT : b ∈ T
  · rw [← insert_erase hbS, ← insert_erase hbT, sum_insert (notMem_erase b _),
      sum_insert (notMem_erase b _)] at hsum
    have heq := distinctSubsetSums_iff.mp hA (S.erase b) (subset_insert_iff.mp hS)
      (T.erase b) (subset_insert_iff.mp hT) (by omega)
    rw [← insert_erase hbS, ← insert_erase hbT, heq]
  · exfalso
    have := sum_le_sum_of_sub ((subset_insert_iff_of_notMem hbT).mp hT)
    have := le_sum_of_mem hbS; omega
  · exfalso
    have := sum_le_sum_of_sub ((subset_insert_iff_of_notMem hbS).mp hS)
    have := le_sum_of_mem hbT; omega
  · exact distinctSubsetSums_iff.mp hA S ((subset_insert_iff_of_notMem hbS).mp hS)
      T ((subset_insert_iff_of_notMem hbT).mp hT) hsum

/-- Graph-level version of adjoining an incident edge label `b` strictly exceeding `∑ x ∈ A, x`. -/
theorem isARVertex_insert_gt_sum {V : Type*} {G : SimpleGraph V} {f : G.EdgeLabeling ℕ}
    (hinj : Function.Injective f) {v : V} [Fintype (G.incidenceSet v)] {A : Finset ℕ} {b : ℕ}
    (hlabels : incidentLabelFinset G f v = insert b A) (hA : DistinctSubsetSums A)
    (hb : (∑ x ∈ A, x) < b) : IsARVertex G f v := by
  rw [isARVertex_iff_incidentLabelFinset hinj, hlabels]
  exact distinctSubsetSums_insert_gt_sum hA hb

end Papers.arxiv_2502_11760
