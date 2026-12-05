module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Emmerich, "Minimum Riesz s-Energy
   Subset Selection in Ordered Point Sets via Dynamic Programming", arXiv:2502.01163,
   https://arxiv.org/abs/2502.01163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Riesz `s`-Energy Subset Selection: Core Definitions and Dynamic Programming

This module formalizes the core definitions and dynamic programming algorithms from
Michael Emmerich, *"Minimum Riesz s-Energy Subset Selection in Ordered Point Sets via Dynamic
Programming"* (`arXiv:2502.01163`), Sections 1--3.

## Main definitions

* `rieszEnergy`: Riesz `s`-energy `E(S) = ∑_{p < q in S} 1 / dist (P p) (P q) ^ s` of an indexed
  subset `S : Finset (Fin n)` in any pseudo-metric space (`main.tex` Sections 1, 2.1, 3.2).
* `rieszDelta`: incremental Riesz `s`-energy cost `Δ(S, i) = ∑_{p ∈ S} 1 / dist (P p) (P i) ^ s`
  incurred when appending point `i` to a prefix subset `S` (`main.tex` Sections 2.2, 3.3).
* `IsOptimalSubset`, `IsUniqueOptimalSubset`: global optimality predicates over `k`-element subsets.
* `mkPoint2D`, `ParetoDominates`, `IsNonDominated`, `IsSortedParetoFront`,
  `IsStrictlySortedParetoFront`: 2D biobjective Pareto front predicates on canonical
  `EuclideanSpace ℝ (Fin 2)` (`main.tex` Section 3.2).
* `DPEntry`, `updateBest`, `dpTable`, `dpSelect`, `dp1D`, `dp2D`: exact formalizations of
  Algorithm 1 (`alg:dp1d`, `main.tex:105-127`) and Algorithm 2 (`alg:dp2d`, `main.tex:284-310`).

## Main results

* `rieszEnergy_insert_of_lt`: exact additive decomposition
  `E(S ∪ {i}) = E(S) + Δ(S, i)` whenever every index in `S` precedes `i`.
* `rieszEnergy_eq_half_sum_offDiag`: equivalence between the ordered-pair sum and half the
  unordered off-diagonal sum.
* `rieszEnergy_1d_eq`: specialization to the 1D formula `∑_{p < q} 1 / (x q - x p) ^ s` for
  strictly increasing `x : Fin n → ℝ`.
* `exists_isOptimalSubset`: existence of a globally optimal `k`-subset whenever `k ≤ n`.
* `updateBest_foldl_eq_of_strictMin`: unique strict minimizer characterization for strict-`<`
  DP selection folds.
-/

public section

namespace Papers.arxiv_2502_01163

/-! ### Riesz `s`-energy and incremental cost -/

section RieszEnergy

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- The Riesz `s`-energy of a subset of indices `S : Finset (Fin n)` with respect to points
`P : Fin n → X` and exponent `s : ℝ`, defined as
`E(S) = ∑_{p ∈ S} ∑_{q ∈ S, p < q} 1 / dist (P p) (P q) ^ s`. -/
noncomputable def rieszEnergy (P : Fin n → X) (s : ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s)

/-- The incremental Riesz `s`-energy cost `Δ(S, i) = ∑_{p ∈ S} 1 / dist (P p) (P i) ^ s`
of adding index `i` to an existing index subset `S`. -/
noncomputable def rieszDelta (P : Fin n → X) (s : ℝ) (S : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ p ∈ S, 1 / (dist (P p) (P i) ^ s)

@[simp]
theorem rieszEnergy_empty (P : Fin n → X) (s : ℝ) :
    rieszEnergy P s ∅ = 0 := by
  simp [rieszEnergy]

@[simp]
theorem rieszEnergy_singleton (P : Fin n → X) (s : ℝ) (i : Fin n) :
    rieszEnergy P s {i} = 0 := by
  simp [rieszEnergy, Finset.filter_singleton]

/-- The Riesz `s`-energy of a two-point subset `{i, j}` with `i < j`. -/
theorem rieszEnergy_pair (P : Fin n → X) (s : ℝ) {i j : Fin n} (hij : i < j) :
    rieszEnergy P s {i, j} = 1 / (dist (P i) (P j) ^ s) := by
  have hne : i ≠ j := ne_of_lt hij
  have hfi : ({i, j} : Finset (Fin n)).filter (fun q ↦ i < q) = {j} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hlt⟩
      · exact (lt_irrefl _ hlt).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hij⟩
  have hfj : ({i, j} : Finset (Fin n)).filter (fun q ↦ j < q) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl)
    · exact not_lt.mpr (le_of_lt hij)
    · exact lt_irrefl _
  simp [rieszEnergy, Finset.sum_pair hne, hfi, hfj]

@[simp]
theorem rieszDelta_empty (P : Fin n → X) (s : ℝ) (i : Fin n) :
    rieszDelta P s ∅ i = 0 := by
  simp [rieszDelta]

@[simp]
theorem rieszDelta_singleton (P : Fin n → X) (s : ℝ) (p i : Fin n) :
    rieszDelta P s {p} i = 1 / (dist (P p) (P i) ^ s) := by
  simp [rieszDelta]

/-- Incremental cost of inserting a fresh index into `S`. -/
theorem rieszDelta_insert (P : Fin n → X) (s : ℝ) {S : Finset (Fin n)} {p i : Fin n}
    (hp : p ∉ S) :
    rieszDelta P s (insert p S) i = 1 / (dist (P p) (P i) ^ s) + rieszDelta P s S i := by
  simp [rieszDelta, Finset.sum_insert hp]

/-- Exact additive decomposition of Riesz `s`-energy when appending an index `i` strictly larger
than every index in `S`: `E(S ∪ {i}) = E(S) + Δ(S, i)` (`main.tex` Sections 2.2 and 3.3). -/
theorem rieszEnergy_insert_of_lt (P : Fin n → X) (s : ℝ) {S : Finset (Fin n)} {i : Fin n}
    (hS : ∀ p ∈ S, p < i) :
    rieszEnergy P s (insert i S) = rieszEnergy P s S + rieszDelta P s S i := by
  have hi_notMem : i ∉ S := fun hi ↦ lt_irrefl i (hS i hi)
  have hfilter_i : (insert i S).filter (fun q ↦ i < q) = ∅ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | hq)
    · exact lt_irrefl _
    · exact not_lt.mpr (le_of_lt (hS q hq))
  have hfilter_p : ∀ p ∈ S,
      (insert i S).filter (fun q ↦ p < q) = insert i (S.filter (fun q ↦ p < q)) := by
    intro p hp
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hq, hpq⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hq, hpq⟩
    · rintro (rfl | ⟨hq, hpq⟩)
      · exact ⟨Or.inl rfl, hS p hp⟩
      · exact ⟨Or.inr hq, hpq⟩
  unfold rieszEnergy rieszDelta
  rw [Finset.sum_insert hi_notMem, hfilter_i, Finset.sum_empty, zero_add]
  have hterm : ∀ p ∈ S,
      ∑ q ∈ (insert i S).filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s) =
        1 / (dist (P p) (P i) ^ s) +
          ∑ q ∈ S.filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s) := by
    intro p hp
    rw [hfilter_p p hp, Finset.sum_insert]
    simp [hi_notMem]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_comm]

/-- Nonnegativity of each incremental Riesz `s`-energy term. -/
theorem rieszDelta_nonneg (P : Fin n → X) (s : ℝ) (S : Finset (Fin n)) (i : Fin n) :
    0 ≤ rieszDelta P s S i :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Nonnegativity of Riesz `s`-energy. -/
theorem rieszEnergy_nonneg (P : Fin n → X) (s : ℝ) (S : Finset (Fin n)) :
    0 ≤ rieszEnergy P s S :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Pointwise comparison for incremental Riesz `s`-energy costs. -/
theorem rieszDelta_le_rieszDelta (P : Fin n → X) (s : ℝ) {S : Finset (Fin n)} {i j : Fin n}
    (h : ∀ p ∈ S, 1 / (dist (P p) (P i) ^ s) ≤ 1 / (dist (P p) (P j) ^ s)) :
    rieszDelta P s S i ≤ rieszDelta P s S j :=
  Finset.sum_le_sum h

/-- Strict pointwise comparison for incremental Riesz `s`-energy costs on a nonempty subset. -/
theorem rieszDelta_lt_rieszDelta (P : Fin n → X) (s : ℝ) {S : Finset (Fin n)} (hS : S.Nonempty)
    {i j : Fin n}
    (h : ∀ p ∈ S, 1 / (dist (P p) (P i) ^ s) < 1 / (dist (P p) (P j) ^ s)) :
    rieszDelta P s S i < rieszDelta P s S j :=
  Finset.sum_lt_sum_of_nonempty hS h

/-- Pointwise comparison of Riesz `s`-energies across two point configurations. -/
theorem rieszEnergy_le_rieszEnergy {Y : Type*} [PseudoMetricSpace Y] (P : Fin n → X)
    (Q : Fin n → Y) (s : ℝ) (S : Finset (Fin n))
    (h : ∀ p ∈ S, ∀ q ∈ S, p < q →
      1 / (dist (P p) (P q) ^ s) ≤ 1 / (dist (Q p) (Q q) ^ s)) :
    rieszEnergy P s S ≤ rieszEnergy Q s S := by
  unfold rieszEnergy
  refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq
  exact h p hp q hq.1 hq.2

/-- Two-sided pairwise-bound transfer for `rieszEnergy`. -/
theorem rieszEnergy_bounds (P : Fin n → X) (s : ℝ) (S : Finset (Fin n))
    (L U : Fin n → Fin n → ℝ)
    (h : ∀ p ∈ S, ∀ q ∈ S, p < q →
      L p q ≤ 1 / (dist (P p) (P q) ^ s) ∧ 1 / (dist (P p) (P q) ^ s) ≤ U p q) :
    (∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), L p q) ≤ rieszEnergy P s S ∧
      rieszEnergy P s S ≤ ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), U p q := by
  unfold rieszEnergy
  constructor
  · refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
    rw [Finset.mem_filter] at hq
    exact (h p hp q hq.1 hq.2).1
  · refine Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ ?_
    rw [Finset.mem_filter] at hq
    exact (h p hp q hq.1 hq.2).2

/-- Exact formula evaluation of `rieszEnergy` from pairwise values. -/
theorem rieszEnergy_eq_sum_of_eq (P : Fin n → X) (s : ℝ) (S : Finset (Fin n))
    (f : Fin n → Fin n → ℝ)
    (h : ∀ p ∈ S, ∀ q ∈ S, p < q → 1 / (dist (P p) (P q) ^ s) = f p q) :
    rieszEnergy P s S = ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), f p q := by
  unfold rieszEnergy
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_filter] at hq
  exact h p hp q hq.1 hq.2

/-- Monotonicity of Riesz `s`-energy under subset inclusion. -/
@[gcongr]
theorem rieszEnergy_mono (P : Fin n → X) (s : ℝ) {S₁ S₂ : Finset (Fin n)} (hsub : S₁ ⊆ S₂) :
    rieszEnergy P s S₁ ≤ rieszEnergy P s S₂ := by
  unfold rieszEnergy
  calc
    ∑ p ∈ S₁, ∑ q ∈ S₁.filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s)
        ≤ ∑ p ∈ S₁, ∑ q ∈ S₂.filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · exact Finset.filter_subset_filter _ hsub
          · intro _ _ _; positivity
    _ ≤ ∑ p ∈ S₂, ∑ q ∈ S₂.filter (fun q ↦ p < q), 1 / (dist (P p) (P q) ^ s) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
          intro _ _ _
          exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Positivity of Riesz `s`-energy on subsets of size at least `2` when points are distinct
in a metric space. -/
theorem rieszEnergy_pos {Y : Type*} [MetricSpace Y] {m : ℕ} {P : Fin m → Y}
    (hP : Function.Injective P) (s : ℝ) {S : Finset (Fin m)} (hcard : 2 ≤ S.card) :
    0 < rieszEnergy P s S := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hpair : ({a, b} : Finset (Fin m)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < 1 / (dist (P a) (P b) ^ s) := by
      have hd : 0 < dist (P a) (P b) := dist_pos.mpr (hP.ne hab)
      have hr : 0 < dist (P a) (P b) ^ s := Real.rpow_pos_of_pos hd s
      positivity
    calc
      0 < 1 / (dist (P a) (P b) ^ s) := hpos
      _ = rieszEnergy P s {a, b} := (rieszEnergy_pair P s hlt).symm
      _ ≤ rieszEnergy P s S := rieszEnergy_mono P s hpair
  · have hpair : ({b, a} : Finset (Fin m)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpos : 0 < 1 / (dist (P b) (P a) ^ s) := by
      have hd : 0 < dist (P b) (P a) := dist_pos.mpr (hP.ne hab.symm)
      have hr : 0 < dist (P b) (P a) ^ s := Real.rpow_pos_of_pos hd s
      positivity
    calc
      0 < 1 / (dist (P b) (P a) ^ s) := hpos
      _ = rieszEnergy P s {b, a} := (rieszEnergy_pair P s hgt).symm
      _ ≤ rieszEnergy P s S := rieszEnergy_mono P s hpair

/-- Equivalence between the ordered-pair definition of Riesz `s`-energy and half the symmetric
off-diagonal sum (`main.tex` Section 1). -/
theorem rieszEnergy_eq_half_sum_offDiag (P : Fin n → X) (s : ℝ) (S : Finset (Fin n)) :
    rieszEnergy P s S =
      (1 / 2 : ℝ) * ∑ x ∈ S.offDiag, 1 / (dist (P x.1) (P x.2) ^ s) := by
  have hpart : S.offDiag =
      S.offDiag.filter (fun x ↦ x.1 < x.2) ∪ S.offDiag.filter (fun x ↦ x.2 < x.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb, hab⟩, hlt⟩
      · exact Or.inr ⟨⟨ha, hb, hab⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint (S.offDiag.filter (fun x ↦ x.1 < x.2))
      (S.offDiag.filter (fun x ↦ x.2 < x.1)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact lt_asymm h1 h2
  have hsymm :
      ∑ x ∈ S.offDiag.filter (fun x ↦ x.2 < x.1), 1 / (dist (P x.1) (P x.2) ^ s) =
        ∑ x ∈ S.offDiag.filter (fun x ↦ x.1 < x.2), 1 / (dist (P x.1) (P x.2) ^ s) := by
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hx ⊢
      exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2.symm⟩, hx.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · intro ⟨a, b⟩ hx
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hx ⊢
      exact ⟨⟨hx.1.2.1, hx.1.1, hx.1.2.2.symm⟩, hx.2⟩
    · intro ⟨a, b⟩ _
      rw [dist_comm]
  have hlt_eq :
      rieszEnergy P s S =
        ∑ x ∈ S.offDiag.filter (fun x ↦ x.1 < x.2), 1 / (dist (P x.1) (P x.2) ^ s) := by
    unfold rieszEnergy
    rw [Finset.sum_sigma' S (fun p ↦ S.filter (fun q ↦ p < q))
      (fun p q ↦ 1 / (dist (P p) (P q) ^ s))]
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      exact ⟨⟨hx.1, hx.2.1, ne_of_lt hx.2.2⟩, hx.2.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      cases h
      rfl
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_filter, Finset.mem_offDiag] at hx
      refine ⟨⟨a, b⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hx.1.1, hx.1.2.1, hx.2⟩
    · intro ⟨a, b⟩ _
      rfl
  rw [hpart, Finset.sum_union hdisj, hsymm, ← hlt_eq]
  ring

/-- For a strictly increasing 1D point sequence `x : Fin n → ℝ`, the general metric Riesz
`s`-energy coincides with the paper's 1D formula `∑_{p < q} 1 / (x q - x p) ^ s`
(`main.tex` Section 2.1). -/
theorem rieszEnergy_1d_eq {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ) (S : Finset (Fin n)) :
    rieszEnergy x s S =
      ∑ p ∈ S, ∑ q ∈ S.filter (fun q ↦ p < q), 1 / ((x q - x p) ^ s) := by
  unfold rieszEnergy
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hpq : p < q := (Finset.mem_filter.mp hq).2
  have hsub : 0 ≤ x q - x p := sub_nonneg.mpr (le_of_lt (hx hpq))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub]

/-- Specialization of `rieszDelta` for a strictly increasing 1D point sequence when `p < i`
for all `p ∈ S` (`main.tex` Section 2.2). -/
theorem rieszDelta_1d_eq {x : Fin n → ℝ} (hx : StrictMono x) (s : ℝ)
    {S : Finset (Fin n)} {i : Fin n} (hS : ∀ p ∈ S, p < i) :
    rieszDelta x s S i = ∑ p ∈ S, 1 / ((x i - x p) ^ s) := by
  unfold rieszDelta
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsub : 0 ≤ x i - x p := sub_nonneg.mpr (le_of_lt (hx (hS p hp)))
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub]

end RieszEnergy

/-! ### Global optimality predicates -/

section Optimality

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- A `k`-element subset `S ⊆ Fin n` is globally optimal if its Riesz `s`-energy is at most
that of every other `k`-element subset of `Fin n`. -/
def IsOptimalSubset (P : Fin n → X) (s : ℝ) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → rieszEnergy P s S ≤ rieszEnergy P s T

/-- Characterization of `IsOptimalSubset`. -/
theorem isOptimalSubset_iff (P : Fin n → X) (s : ℝ) (k : ℕ) (S : Finset (Fin n)) :
    IsOptimalSubset P s k S ↔
      S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → rieszEnergy P s S ≤ rieszEnergy P s T :=
  Iff.rfl

/-- A `k`-element subset `S` is the unique global minimizer of Riesz `s`-energy. -/
def IsUniqueOptimalSubset (P : Fin n → X) (s : ℝ) (k : ℕ) (S : Finset (Fin n)) : Prop :=
  S.card = k ∧ ∀ T : Finset (Fin n), T.card = k → T ≠ S → rieszEnergy P s S < rieszEnergy P s T

/-- Characterization of `IsUniqueOptimalSubset`. -/
theorem isUniqueOptimalSubset_iff (P : Fin n → X) (s : ℝ) (k : ℕ) (S : Finset (Fin n)) :
    IsUniqueOptimalSubset P s k S ↔
      S.card = k ∧
        ∀ T : Finset (Fin n), T.card = k → T ≠ S → rieszEnergy P s S < rieszEnergy P s T :=
  Iff.rfl

/-- A unique optimal subset is in particular optimal. -/
theorem IsUniqueOptimalSubset.isOptimalSubset {P : Fin n → X} {s : ℝ} {k : ℕ}
    {S : Finset (Fin n)} (h : IsUniqueOptimalSubset P s k S) :
    IsOptimalSubset P s k S := by
  refine ⟨h.1, fun T hT ↦ ?_⟩
  by_cases hEq : T = S
  · subst hEq; exact le_rfl
  · exact le_of_lt (h.2 T hT hEq)

/-- Uniqueness of any optimal subset when a unique optimal subset exists. -/
theorem IsUniqueOptimalSubset.eq_of_isOptimalSubset {P : Fin n → X} {s : ℝ} {k : ℕ}
    {S T : Finset (Fin n)} (hS : IsUniqueOptimalSubset P s k S)
    (hT : IsOptimalSubset P s k T) : T = S := by
  by_contra hne
  have hlt := hS.2 T hT.1 hne
  have hle := hT.2 S hS.1
  linarith

/-- Whenever `k ≤ n`, a globally optimal `k`-element subset exists. -/
theorem exists_isOptimalSubset (P : Fin n → X) (s : ℝ) {k : ℕ} (hk : k ≤ n) :
    ∃ S : Finset (Fin n), IsOptimalSubset P s k S := by
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa using hk
  obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image _ (rieszEnergy P s) hne
  rw [Finset.mem_powersetCard] at hSmem
  refine ⟨S, hSmem.2, fun T hT ↦ ?_⟩
  exact hSmin T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩)

end Optimality

/-! ### 2D Pareto front definitions -/

section Pareto2D

/-- Canonical constructor for a point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mkPoint2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
theorem mkPoint2D_zero (x y : ℝ) : mkPoint2D x y 0 = x := by
  rfl

@[simp]
theorem mkPoint2D_one (x y : ℝ) : mkPoint2D x y 1 = y := by
  rfl

/-- Exact Euclidean distance formula for points constructed with `mkPoint2D`. -/
theorem dist_mkPoint2D (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPoint2D x₁ y₁) (mkPoint2D x₂ y₂) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [mkPoint2D_zero, mkPoint2D_one, Real.dist_eq]

/-- In biobjective minimization (`main.tex` Section 3.2), `P` Pareto-dominates `Q` if `P` is
no worse than `Q` in both coordinates and strictly better in at least one coordinate. -/
def ParetoDominates (P Q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  P 0 ≤ Q 0 ∧ P 1 ≤ Q 1 ∧ (P 0 < Q 0 ∨ P 1 < Q 1)

/-- Characterization of `ParetoDominates`. -/
theorem paretoDominates_iff (P Q : EuclideanSpace ℝ (Fin 2)) :
    ParetoDominates P Q ↔ P 0 ≤ Q 0 ∧ P 1 ≤ Q 1 ∧ (P 0 < Q 0 ∨ P 1 < Q 1) :=
  Iff.rfl

/-- A family of 2D points is mutually non-dominated if no point Pareto-dominates another
(`main.tex` Section 3.2). -/
def IsNonDominated {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin n, ¬ ParetoDominates (P i) (P j)

/-- Characterization of `IsNonDominated`. -/
theorem isNonDominated_iff {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsNonDominated P ↔ ∀ i j : Fin n, ¬ ParetoDominates (P i) (P j) :=
  Iff.rfl

/-- A 2D Pareto front sorted weakly by non-decreasing `f₁` and non-increasing `f₂`
(`main.tex` lines 239--244). -/
def IsSortedParetoFront {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Monotone (fun i ↦ P i 0) ∧ Antitone (fun i ↦ P i 1)

/-- Characterization of `IsSortedParetoFront`. -/
theorem isSortedParetoFront_iff {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsSortedParetoFront P ↔ Monotone (fun i ↦ P i 0) ∧ Antitone (fun i ↦ P i 1) :=
  Iff.rfl

/-- A strictly sorted 2D Pareto front with strictly increasing `f₁` and strictly decreasing `f₂`. -/
def IsStrictlySortedParetoFront {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  StrictMono (fun i ↦ P i 0) ∧ StrictAnti (fun i ↦ P i 1)

/-- Characterization of `IsStrictlySortedParetoFront`. -/
theorem isStrictlySortedParetoFront_iff {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsStrictlySortedParetoFront P ↔ StrictMono (fun i ↦ P i 0) ∧ StrictAnti (fun i ↦ P i 1) :=
  Iff.rfl

/-- Every strictly sorted 2D Pareto front is weakly sorted. -/
theorem IsStrictlySortedParetoFront.isSortedParetoFront {n : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} (h : IsStrictlySortedParetoFront P) :
    IsSortedParetoFront P :=
  ⟨h.1.monotone, h.2.antitone⟩

/-- Every strictly sorted 2D Pareto front is mutually non-dominated and injective. -/
theorem IsStrictlySortedParetoFront.isNonDominated {n : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} (h : IsStrictlySortedParetoFront P) :
    IsNonDominated P := by
  intro i j ⟨h0, h1, hlt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact not_lt.mpr h1 (h.2 hij)
  · exact hlt.elim (lt_irrefl _) (lt_irrefl _)
  · exact not_lt.mpr h0 (h.1 hji)

/-- Every strictly sorted 2D Pareto front has pairwise distinct points. -/
theorem IsStrictlySortedParetoFront.injective {n : ℕ}
    {P : Fin n → EuclideanSpace ℝ (Fin 2)} (h : IsStrictlySortedParetoFront P) :
    Function.Injective P := by
  intro i j hij
  exact h.1.injective (congrArg (fun v ↦ v 0) hij)

end Pareto2D

/-! ### Dynamic programming algorithm (`alg:dp1d` and `alg:dp2d`) -/

section DPAlgorithm

/-- A dynamic programming state entry `(DP(i, r), S(i, r))` storing the energy and selected
index subset ending at point `i` of size `r`. -/
@[ext]
structure DPEntry (n : ℕ) where
  /-- The energy `DP(i, r)` of the stored subset. -/
  energy : ℝ
  /-- The stored index subset `S(i, r)`. -/
  subset : Finset (Fin n)

/-- Strict-improvement update matching `if DP(p, r-1) + Δ(p, i) < DP(i, r)` in Algorithms 1
and 2 (`main.tex:118-120` and `main.tex:301-303`), where `none` represents `+∞`. -/
noncomputable def updateBest {n : ℕ} (best : Option (DPEntry n)) (cand : DPEntry n) :
    Option (DPEntry n) :=
  match best with
  | none => some cand
  | some cur => if cand.energy < cur.energy then some cand else some cur

/-- Optional-candidate version of `updateBest`, ignoring unreachable (`+∞`) states. -/
noncomputable def updateBestOpt {n : ℕ} (best : Option (DPEntry n))
    (cand : Option (DPEntry n)) : Option (DPEntry n) :=
  match cand with
  | none => best
  | some c => updateBest best c

@[simp]
theorem updateBest_none {n : ℕ} (cand : DPEntry n) :
    updateBest none cand = some cand := by
  rfl

/-- When the candidate has strictly smaller energy, `updateBest` replaces the current entry. -/
theorem updateBest_some_of_lt {n : ℕ} {cur cand : DPEntry n} (h : cand.energy < cur.energy) :
    updateBest (some cur) cand = some cand := by
  simp [updateBest, h]

/-- When the current entry has energy at most the candidate's, `updateBest` retains it. -/
theorem updateBest_some_of_le {n : ℕ} {cur cand : DPEntry n} (h : cur.energy ≤ cand.energy) :
    updateBest (some cur) cand = some cur := by
  simp [updateBest, not_lt.mpr h]

@[simp]
theorem updateBestOpt_none {n : ℕ} (best : Option (DPEntry n)) :
    updateBestOpt best none = best := by
  rfl

@[simp]
theorem updateBestOpt_some {n : ℕ} (best : Option (DPEntry n)) (cand : DPEntry n) :
    updateBestOpt best (some cand) = updateBest best cand := by
  rfl

/-- Auxiliary fold invariant for `updateBest` starting from an already-initialized entry. -/
theorem foldl_updateBest_some {n : ℕ} (l : List (DPEntry n)) (a : DPEntry n) :
    ∃ e : DPEntry n, l.foldl updateBest (some a) = some e ∧
      (e = a ∨ e ∈ l) ∧ e.energy ≤ a.energy ∧ ∀ c ∈ l, e.energy ≤ c.energy := by
  induction l generalizing a with
  | nil =>
      exact ⟨a, rfl, Or.inl rfl, le_rfl, fun _ h ↦ nomatch h⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases hlt : x.energy < a.energy
      · rw [updateBest_some_of_lt hlt]
        obtain ⟨e, hfold, hmem, hle_x, hle_xs⟩ := ih x
        refine ⟨e, hfold, ?_, le_trans hle_x (le_of_lt hlt), ?_⟩
        · rcases hmem with rfl | hmem
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem _ hmem)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hle_x
          · exact hle_xs c hc
      · rw [updateBest_some_of_le (not_lt.mp hlt)]
        obtain ⟨e, hfold, hmem, hle_a, hle_xs⟩ := ih a
        refine ⟨e, hfold, ?_, hle_a, ?_⟩
        · rcases hmem with rfl | hmem
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem _ hmem)
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_trans hle_a (not_lt.mp hlt)
          · exact hle_xs c hc

/-- Folding `updateBest` over a nonempty list from `none` (`+∞`) returns an element of the list
whose energy is minimum among all entries in the list. -/
theorem foldl_updateBest_nonempty {n : ℕ} {l : List (DPEntry n)} (hl : l ≠ []) :
    ∃ e : DPEntry n, l.foldl updateBest none = some e ∧
      e ∈ l ∧ ∀ c ∈ l, e.energy ≤ c.energy := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons a xs =>
      simp only [List.foldl_cons, updateBest_none]
      obtain ⟨e, hfold, hmem, hle_a, hle_xs⟩ := foldl_updateBest_some xs a
      refine ⟨e, hfold, ?_, ?_⟩
      · rcases hmem with rfl | hmem
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ hmem
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hle_a
        · exact hle_xs c hc

/-- If an entry `e ∈ l` has strictly smaller energy than every other entry in `l`, then folding
`updateBest` from `none` over `l` returns `some e`. -/
theorem foldl_updateBest_eq_of_strictMin {n : ℕ} {l : List (DPEntry n)} {e : DPEntry n}
    (he : e ∈ l) (hmin : ∀ c ∈ l, c ≠ e → e.energy < c.energy) :
    l.foldl updateBest none = some e := by
  have hl : l ≠ [] := List.ne_nil_of_mem he
  obtain ⟨e', hfold, he'mem, he'min⟩ := foldl_updateBest_nonempty hl
  have heq : e' = e := by
    by_contra hne
    have hlt := hmin e' he'mem hne
    have hle := he'min e he
    linarith
  rw [hfold, heq]

/-- Predecessor indices `p ∈ {r - 1, ..., i - 1}` (in 0-indexed coordinates: `rPrev ≤ p < i`)
scanned in the inner loop of Algorithms 1 and 2 (`main.tex:116` and `main.tex:299`). -/
def dpPredIndices (n rPrev : ℕ) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun p ↦ rPrev ≤ p.1 ∧ p.1 < i.1)

/-- Filter characterization of `dpPredIndices`. -/
theorem dpPredIndices_eq_filter (n rPrev : ℕ) (i : Fin n) :
    dpPredIndices n rPrev i = (List.finRange n).filter (fun p ↦ rPrev ≤ p.1 ∧ p.1 < i.1) := by
  rfl

/-- Membership characterization for `dpPredIndices`. -/
theorem mem_dpPredIndices_iff {n rPrev : ℕ} {i p : Fin n} :
    p ∈ dpPredIndices n rPrev i ↔ rPrev ≤ p.1 ∧ p.1 < i.1 := by
  simp [dpPredIndices]

/-- The predecessor list `dpPredIndices n rPrev i` has length at most `n`. -/
theorem length_dpPredIndices_le (n rPrev : ℕ) (i : Fin n) :
    (dpPredIndices n rPrev i).length ≤ n := by
  calc
    (dpPredIndices n rPrev i).length ≤ (List.finRange n).length := List.length_filter_le ..
    _ = n := List.length_finRange

/-- Candidate endpoint indices `i ∈ {k - 1, ..., n - 1}` scanned in the return step of
Algorithms 1 and 2 (`main.tex:125` and `main.tex:308`). -/
def dpEndIndices (n kPrev : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun i ↦ kPrev ≤ i.1)

/-- Filter characterization of `dpEndIndices`. -/
theorem dpEndIndices_eq_filter (n kPrev : ℕ) :
    dpEndIndices n kPrev = (List.finRange n).filter (fun i ↦ kPrev ≤ i.1) := by
  rfl

/-- Membership characterization for `dpEndIndices`. -/
theorem mem_dpEndIndices_iff {n kPrev : ℕ} {i : Fin n} :
    i ∈ dpEndIndices n kPrev ↔ kPrev ≤ i.1 := by
  simp [dpEndIndices]

/-- The endpoint list `dpEndIndices n kPrev` has length at most `n`. -/
theorem length_dpEndIndices_le (n kPrev : ℕ) :
    (dpEndIndices n kPrev).length ≤ n := by
  calc
    (dpEndIndices n kPrev).length ≤ (List.finRange n).length := List.length_filter_le ..
    _ = n := List.length_finRange

variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

/-- One transition step computing `DP(i, r + 2)` from row `prevRow` (representing `DP(·, r + 1)`),
matching lines 115--122 of Algorithm 1 and lines 298--305 of Algorithm 2. -/
noncomputable def dpStep (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prevRow : Fin n → Option (DPEntry n)) (i : Fin n) : Option (DPEntry n) :=
  (dpPredIndices n rPrev i).foldl
    (fun best p ↦
      match prevRow p with
      | none => best
      | some e =>
          updateBest best ⟨e.energy + rieszDelta P s e.subset i, insert i e.subset⟩)
    none

/-- The dynamic programming table `dpTable P s r i`, representing the pair `(DP(i, r), S(i, r))`
for 1-indexed subset size `r` and 0-indexed endpoint `i : Fin n` (`main.tex` Algorithms 1 & 2).
Unreachable states (`r = 0` or `i.1 + 1 < r`) evaluate to `none` (`+∞`). -/
noncomputable def dpTable (P : Fin n → X) (s : ℝ) : ℕ → Fin n → Option (DPEntry n)
  | 0, _ => none
  | 1, i => some ⟨0, {i}⟩
  | r + 2, i => dpStep P s r (dpTable P s (r + 1)) i

@[simp]
theorem dpTable_zero (P : Fin n → X) (s : ℝ) (i : Fin n) :
    dpTable P s 0 i = none := by
  rfl

@[simp]
theorem dpTable_one (P : Fin n → X) (s : ℝ) (i : Fin n) :
    dpTable P s 1 i = some ⟨0, {i}⟩ := by
  rfl

/-- Recurrence equation for `dpTable` at subset size `r + 2`. -/
theorem dpTable_succ_succ (P : Fin n → X) (s : ℝ) (r : ℕ) (i : Fin n) :
    dpTable P s (r + 2) i = dpStep P s r (dpTable P s (r + 1)) i := by
  rfl

/-- When `i.1 ≤ rPrev`, the predecessor list `dpPredIndices n rPrev i` is empty. -/
theorem dpPredIndices_eq_nil_of_le {n rPrev : ℕ} {i : Fin n} (hi : i.1 ≤ rPrev) :
    dpPredIndices n rPrev i = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro p hp
  rw [mem_dpPredIndices_iff] at hp
  omega

/-- When `rPrev < i.1`, the predecessor list `dpPredIndices n rPrev i` is nonempty. -/
theorem dpPredIndices_ne_nil_of_lt {n rPrev : ℕ} {i : Fin n} (hi : rPrev < i.1) :
    dpPredIndices n rPrev i ≠ [] := by
  intro hnil
  have hmem : (⟨rPrev, lt_trans hi i.2⟩ : Fin n) ∈ dpPredIndices n rPrev i := by
    rw [mem_dpPredIndices_iff]
    exact ⟨le_rfl, hi⟩
  rw [hnil] at hmem
  exact nomatch hmem

/-- Fold equation for `dpStep`. -/
theorem dpStep_eq_foldl (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prevRow : Fin n → Option (DPEntry n)) (i : Fin n) :
    dpStep P s rPrev prevRow i =
      (dpPredIndices n rPrev i).foldl
        (fun best p ↦
          match prevRow p with
          | none => best
          | some e =>
              updateBest best ⟨e.energy + rieszDelta P s e.subset i, insert i e.subset⟩)
        none := by
  rfl

/-- `dpStep` evaluates to `none` when `i.1 ≤ rPrev`. -/
theorem dpStep_eq_none_of_le (P : Fin n → X) (s : ℝ) {rPrev : ℕ}
    (prevRow : Fin n → Option (DPEntry n)) {i : Fin n} (hi : i.1 ≤ rPrev) :
    dpStep P s rPrev prevRow i = none := by
  simp [dpStep, dpPredIndices_eq_nil_of_le hi]

/-- Expresses `dpStep` as a plain `updateBest` fold when every predecessor in `dpPredIndices`
has a populated entry `prevRow p = some (f p)`. -/
theorem dpStep_eq_foldl_map (P : Fin n → X) (s : ℝ) (rPrev : ℕ)
    (prevRow : Fin n → Option (DPEntry n)) (i : Fin n) (f : Fin n → DPEntry n)
    (hf : ∀ p ∈ dpPredIndices n rPrev i, prevRow p = some (f p)) :
    dpStep P s rPrev prevRow i =
      ((dpPredIndices n rPrev i).map fun p ↦
        ⟨(f p).energy + rieszDelta P s (f p).subset i, insert i (f p).subset⟩).foldl
          updateBest none := by
  unfold dpStep
  rw [List.foldl_map]
  suffices ∀ (l : List (Fin n)) (init : Option (DPEntry n)),
      (∀ p ∈ l, prevRow p = some (f p)) →
      l.foldl (fun best p ↦
        match prevRow p with
        | none => best
        | some e =>
            updateBest best ⟨e.energy + rieszDelta P s e.subset i, insert i e.subset⟩) init =
      l.foldl (fun best p ↦
        updateBest best ⟨(f p).energy + rieszDelta P s (f p).subset i, insert i (f p).subset⟩)
        init from this _ none hf
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons p ps ih =>
      intro init h
      simp only [List.foldl_cons, h p (List.mem_cons_self ..)]
      exact ih _ (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-- Final selection step returning `min_{i = k, ..., n} DP(i, k)` and its corresponding subset
(`main.tex:125` and `main.tex:308`). Returns `none` when `k = 0` or `n < k`. -/
noncomputable def dpSelect (P : Fin n → X) (s : ℝ) : ℕ → Option (DPEntry n)
  | 0 => none
  | k + 1 =>
      (dpEndIndices n k).foldl
        (fun best i ↦ updateBestOpt best (dpTable P s (k + 1) i))
        none

@[simp]
theorem dpSelect_zero (P : Fin n → X) (s : ℝ) :
    dpSelect P s 0 = none := by
  rfl

/-- Equation for `dpSelect` at positive subset size `k + 1`. -/
theorem dpSelect_succ (P : Fin n → X) (s : ℝ) (k : ℕ) :
    dpSelect P s (k + 1) =
      (dpEndIndices n k).foldl
        (fun best i ↦ updateBestOpt best (dpTable P s (k + 1) i))
        none := by
  rfl

/-- Expresses `dpSelect P s (k + 1)` as a plain `updateBest` fold when every endpoint in
`dpEndIndices n k` has a populated entry `dpTable P s (k + 1) i = some (f i)`. -/
theorem dpSelect_succ_eq_foldl_map (P : Fin n → X) (s : ℝ) (k : ℕ) (f : Fin n → DPEntry n)
    (hf : ∀ i ∈ dpEndIndices n k, dpTable P s (k + 1) i = some (f i)) :
    dpSelect P s (k + 1) = ((dpEndIndices n k).map f).foldl updateBest none := by
  rw [dpSelect_succ, List.foldl_map]
  suffices ∀ (l : List (Fin n)) (init : Option (DPEntry n)),
      (∀ i ∈ l, dpTable P s (k + 1) i = some (f i)) →
      l.foldl (fun best i ↦ updateBestOpt best (dpTable P s (k + 1) i)) init =
      l.foldl (fun best i ↦ updateBest best (f i)) init from this _ none hf
  intro l
  induction l with
  | nil => intro _ _; rfl
  | cons i is ih =>
      intro init h
      simp only [List.foldl_cons, h i (List.mem_cons_self ..), updateBestOpt_some]
      exact ih _ (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

/-- Algorithm 1 (`alg:dp1d`, `main.tex:105-127`): Dynamic programming subset selection for
minimizing Riesz `s`-energy in 1D. -/
noncomputable abbrev dp1D (x : Fin n → ℝ) (s : ℝ) (k : ℕ) : Option (DPEntry n) :=
  dpSelect x s k

/-- Algorithm 2 (`alg:dp2d`, `main.tex:284-310`): Dynamic programming subset selection for
minimizing Riesz `s`-energy on a 2D Pareto front in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable abbrev dp2D (P : Fin n → EuclideanSpace ℝ (Fin 2)) (s : ℝ) (k : ℕ) :
    Option (DPEntry n) :=
  dpSelect P s k

end DPAlgorithm

end Papers.arxiv_2502_01163

end
