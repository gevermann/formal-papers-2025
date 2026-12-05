/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20847.BinomialSeries
public import Papers.arxiv_2507_20847.DefsHypergraph
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Section 7 Counterexample: Converse of Proposition `nonnegative` (`arXiv:2507.20847v2`)

Formalization of the Section 7 counterexample from `arXiv:2507.20847v2`
(`main-myversionupdatedoct26.tex`, lines 1732–1859), refuting the
converse of Proposition `nonnegative`, i.e., showing that `I(H, -x)^{-1} ≥ 0` does not hold for
all simple even hypergraphs:

1. **Simple even hypergraph `sec7CounterexampleHypergraph`**: 6-vertex hypergraph on `Fin 6` with
   edges `{0, 1, 2, 4}` and `{1, 3, 4, 5}` (0-indexed from `{1, 2, 3, 5}` and `{2, 4, 5, 6}`),
   proved simple and even.
2. **Inclusion-exclusion formula (`evalNegX_markedIndepSeries_sec7Counterexample`)**: exact
   algebraic expression for `I(G, -x)` via inclusion-exclusion on the two edges.
3. **Negative coefficient and refutation (`coeff_212211_negInv_sec7Counterexample`,
   `not_seriesNonneg_negInv_sec7Counterexample`, `not_converse_seriesNonneg_of_isEvenHypergraph`)**:
   explicit proof that the coefficient of `x₀² x₁ x₂² x₃² x₄ x₅` in `I(G, -x)⁻¹` equals `-1`,
   refuting the converse of Proposition `nonnegative`.

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`):
  Section 7.1 (`\subsection{}`, lines 1732–1859).
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Hypergraph
open MvPowerSeries

/-! ### 1. Section 7 Counterexample Hypergraph -/

section CounterexampleHypergraph

/-- Six-vertex hypergraph from Section 7 of `arXiv:2507.20847v2`, with edges `{0, 1, 2, 4}` and
`{1, 3, 4, 5}` (0-indexed from `{1, 2, 3, 5}` and `{2, 4, 5, 6}`). -/
def sec7CounterexampleHypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {({0, 1, 2, 4} : Set (Fin 6)), {1, 3, 4, 5}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma sec7CounterexampleHypergraph_def :
    sec7CounterexampleHypergraph =
      { vertexSet := Set.univ
        edgeSet := {({0, 1, 2, 4} : Set (Fin 6)), {1, 3, 4, 5}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rfl

@[simp] theorem sec7CounterexampleHypergraph_vertexSet :
    V(sec7CounterexampleHypergraph) = Set.univ := by
  rfl

@[simp] theorem mem_edgeSet_sec7CounterexampleHypergraph_iff {e : Set (Fin 6)} :
    e ∈ E(sec7CounterexampleHypergraph) ↔ e = {0, 1, 2, 4} ∨ e = {1, 3, 4, 5} := by
  rfl

private lemma ncard_sec7_edge1 : ({0, 1, 2, 4} : Set (Fin 6)).ncard = 4 := by
  rw [show ({0, 1, 2, 4} : Set (Fin 6)) = (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) by simp,
    Set.ncard_coe_finset]; decide

private lemma ncard_sec7_edge2 : ({1, 3, 4, 5} : Set (Fin 6)).ncard = 4 := by
  rw [show ({1, 3, 4, 5} : Set (Fin 6)) = (({1, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) by simp,
    Set.ncard_coe_finset]; decide

/-- `sec7CounterexampleHypergraph` is a simple hypergraph. -/
theorem isSimpleHypergraph_sec7CounterexampleHypergraph :
    IsSimpleHypergraph sec7CounterexampleHypergraph := by
  rw [isSimpleHypergraph_iff]
  refine ⟨sec7CounterexampleHypergraph_vertexSet, ?_, ?_⟩
  · intro e he
    rcases mem_edgeSet_sec7CounterexampleHypergraph_iff.mp he with rfl | rfl
    · rw [ncard_sec7_edge1]; decide
    · rw [ncard_sec7_edge2]; decide
  · intro e he f hf hsub
    rcases mem_edgeSet_sec7CounterexampleHypergraph_iff.mp he with rfl | rfl <;>
      rcases mem_edgeSet_sec7CounterexampleHypergraph_iff.mp hf with rfl | rfl
    · rfl
    · exfalso; have : (0 : Fin 6) ∈ ({1, 3, 4, 5} : Set (Fin 6)) := hsub (by simp); simp at this
    · exfalso; have : (3 : Fin 6) ∈ ({0, 1, 2, 4} : Set (Fin 6)) := hsub (by simp); simp at this
    · rfl

/-- `sec7CounterexampleHypergraph` is an even hypergraph (both edges have cardinality `4`). -/
theorem isEvenHypergraph_sec7CounterexampleHypergraph :
    IsEvenHypergraph sec7CounterexampleHypergraph := by
  rw [isEvenHypergraph_iff]
  intro e he
  rcases mem_edgeSet_sec7CounterexampleHypergraph_iff.mp he with rfl | rfl
  · rw [ncard_sec7_edge1]; exact ⟨2, rfl⟩
  · rw [ncard_sec7_edge2]; exact ⟨2, rfl⟩

end CounterexampleHypergraph

/-! ### 2. Inclusion-Exclusion Expansion of `I(G, -x)` -/

section InclusionExclusion

private lemma evalNegX_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin n) ℚ) :
    evalNegX (∑ i ∈ s, f i) = ∑ i ∈ s, evalNegX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext d; simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, evalNegX_add, ih]

private lemma evalNegX_prod {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin n) ℚ) :
    evalNegX (∏ i ∈ s, f i) = ∏ i ∈ s, evalNegX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, evalNegX_mul, ih]

private lemma sum_filter_subset_prod {n : ℕ} {R : Type*} [CommRing R] (E : Finset (Fin n))
    (f : Fin n → R) :
    (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ E ⊆ I), ∏ i ∈ I, f i) =
      (∏ i ∈ E, f i) * ∏ i ∈ Finset.univ \ E, (1 + f i) := by
  classical
  have hdisj : ∀ J ∈ (Finset.univ \ E).powerset, Disjoint E J := fun J hJ ↦
    Finset.disjoint_left.mpr fun i hiE hiJ ↦
      (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hJ hiJ)).2 hiE
  have hbij :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ E ⊆ I), ∏ i ∈ I, f i) =
        ∑ J ∈ (Finset.univ \ E).powerset, ∏ i ∈ E ∪ J, f i := by
    symm
    refine Finset.sum_bij (fun J _ ↦ E ∪ J)
      (fun J _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩)
      (fun J₁ hJ₁ J₂ hJ₂ heq ↦ by
        simpa [Finset.union_sdiff_cancel_left (hdisj J₁ hJ₁),
          Finset.union_sdiff_cancel_left (hdisj J₂ hJ₂)] using
          congrArg (fun S : Finset (Fin n) ↦ S \ E) heq)
      (fun I hI ↦ ⟨I \ E, Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl),
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hI).2⟩) (fun _ _ ↦ rfl)
  rw [hbij, show (∑ J ∈ (Finset.univ \ E).powerset, ∏ i ∈ E ∪ J, f i) =
      ∑ J ∈ (Finset.univ \ E).powerset, (∏ i ∈ E, f i) * ∏ i ∈ J, f i from
    Finset.sum_congr rfl fun J hJ ↦ Finset.prod_union (hdisj J hJ),
    ← Finset.mul_sum, Finset.prod_one_add]

/-- Inclusion-exclusion formula for `I(G, -x)` (`arXiv:2507.20847v2`, Section 7). -/
theorem evalNegX_markedIndepSeries_sec7Counterexample :
    evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) =
      (∏ i : Fin 6, (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))) -
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 4 *
          (1 - MvPowerSeries.X 3) * (1 - MvPowerSeries.X 5) -
        MvPowerSeries.X 1 * MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 *
          (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 2) +
        MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3 *
          MvPowerSeries.X 4 * MvPowerSeries.X 5 := by
  classical
  let e₁ : Finset (Fin 6) := {0, 1, 2, 4}
  let e₂ : Finset (Fin 6) := {1, 3, 4, 5}
  let s₁ : Finset (Finset (Fin 6)) := Finset.univ.filter fun I ↦ e₁ ⊆ I
  let s₂ : Finset (Finset (Fin 6)) := Finset.univ.filter fun I ↦ e₂ ⊆ I
  let F : Finset (Fin 6) → MvPowerSeries (Fin 6) ℚ :=
    fun I ↦ ∏ i ∈ I, -(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)
  have hser : evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) =
      ∑ I ∈ indepFinset sec7CounterexampleHypergraph, F I := by
    rw [markedIndepSeries_eq_subsetSeries, subsetSeries_def, evalNegX_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [show subsetTerm (∅ : Finset (Fin 6)) I =
        ∏ i ∈ I, (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ) from by simp [subsetTerm_def],
      evalNegX_prod]
    simp [F]
  have hind : indepFinset sec7CounterexampleHypergraph = Finset.univ \ (s₁ ∪ s₂) := by
    ext I
    simp only [mem_indepFinset_iff, isIndepSet_iff, mem_edgeSet_sec7CounterexampleHypergraph_iff,
      Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, s₁, s₂,
      e₁, e₂, not_or]
    have hcoe1 : ({0, 1, 2, 4} : Set (Fin 6)) = (({0, 1, 2, 4} : Finset (Fin 6)) : Set (Fin 6)) :=
      by simp
    have hcoe2 : ({1, 3, 4, 5} : Set (Fin 6)) = (({1, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
      by simp
    exact ⟨fun h ↦ ⟨fun hs ↦ h _ (Or.inl rfl) (hcoe1 ▸ Finset.coe_subset.mpr hs),
      fun hs ↦ h _ (Or.inr rfl) (hcoe2 ▸ Finset.coe_subset.mpr hs)⟩,
      fun ⟨h1, h2⟩ e he hsub ↦ by
        rcases he with rfl | rfl
        · exact h1 (Finset.coe_subset.mp (hcoe1 ▸ hsub))
        · exact h2 (Finset.coe_subset.mp (hcoe2 ▸ hsub))⟩
  have hincl : ∑ I ∈ Finset.univ \ (s₁ ∪ s₂), F I =
      (∑ I : Finset (Fin 6), F I) - (∑ I ∈ s₁, F I) - (∑ I ∈ s₂, F I) + ∑ I ∈ s₁ ∩ s₂, F I := by
    have hA := Finset.sum_sdiff (f := F) (Finset.subset_univ (s₁ ∪ s₂))
    have hB := Finset.sum_union_inter (f := F) (s₁ := s₁) (s₂ := s₂)
    linear_combination hA - hB
  have hUniv : (∑ I : Finset (Fin 6), F I) =
      ∏ i : Fin 6, (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) := by
    simpa [Finset.filter_true, ← sub_eq_add_neg] using sum_filter_subset_prod (∅ : Finset (Fin 6))
      (fun i ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))
  have hs1 : (∑ I ∈ s₁, F I) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 4 *
        (1 - MvPowerSeries.X 3) * (1 - MvPowerSeries.X 5) := by
    have h0 := sum_filter_subset_prod e₁ (fun i ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))
    rw [show Finset.univ \ e₁ = ({3, 5} : Finset (Fin 6)) from by decide] at h0
    dsimp only [s₁, F]; rw [h0]; simp only [e₁]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, ← sub_eq_add_neg]; ring
  have hs2 : (∑ I ∈ s₂, F I) =
      MvPowerSeries.X 1 * MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 *
        (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 2) := by
    have h0 := sum_filter_subset_prod e₂ (fun i ↦ -(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))
    rw [show Finset.univ \ e₂ = ({0, 2} : Finset (Fin 6)) from by decide] at h0
    dsimp only [s₂, F]; rw [h0]; simp only [e₂]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton, ← sub_eq_add_neg]; ring
  have hs12 : (∑ I ∈ s₁ ∩ s₂, F I) =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 * MvPowerSeries.X 3 *
        MvPowerSeries.X 4 * MvPowerSeries.X 5 := by
    have hu : e₁ ∪ e₂ = Finset.univ := by decide
    have hinter : s₁ ∩ s₂ = {Finset.univ} := by
      ext I
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, s₁, s₂, ← Finset.union_subset_iff, hu, Finset.univ_subset_iff]
    rw [hinter, Finset.sum_singleton]; dsimp only [F]; rw [Fin.prod_univ_six]; ring
  rw [hser, hind, hincl, hUniv, hs1, hs2, hs12]

end InclusionExclusion

/-! ### 3. Negative Coefficient Computation and Conjecture Refutation -/

section Refutation

private noncomputable def inv1m (i : Fin 6) : MvPowerSeries (Fin 6) ℚ :=
  MvPowerSeries.binomialPow (-1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))

private noncomputable def yVar (i : Fin 6) : MvPowerSeries (Fin 6) ℚ :=
  (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ) * inv1m i

private lemma one_sub_X_mul_inv1m (i : Fin 6) :
    (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) * inv1m i = 1 := by
  have h1 : (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) =
      MvPowerSeries.binomialPow (1 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) := by
    rw [MvPowerSeries.binomialPow_one_left (by simp), sub_eq_add_neg]
  rw [h1, inv1m]
  exact MvPowerSeries.binomialPow_mul_neg_self (1 : ℤ) (by simp)

private lemma one_sub_X_mul_yVar (i : Fin 6) :
    (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) * yVar i = MvPowerSeries.X i := by
  dsimp only [yVar]; rw [mul_left_comm, one_sub_X_mul_inv1m, mul_one]

private lemma coeff_binomialPow_neg_X (k : ℤ) (i : Fin 6) (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e
        (MvPowerSeries.binomialPow k (-(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))) =
      if ∀ j, j ≠ i → e j = 0 then Ring.choose k (e i) • (-1 : ℚ) ^ (e i) else 0 := by
  classical
  have hpow : ∀ m : ℕ, (-(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) ^ m =
      MvPowerSeries.monomial (Finsupp.single i m) ((-1 : ℚ) ^ m) := fun m ↦ by
    rw [MvPowerSeries.X_def, ← map_neg, MvPowerSeries.monomial_pow, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  rw [MvPowerSeries.coeff_binomialPow_eq_sum_range (by simp)]
  simp_rw [hpow, MvPowerSeries.coeff_monomial]
  by_cases h : ∀ j, j ≠ i → e j = 0
  · have he : e = Finsupp.single i (e i) := by ext j; by_cases hj : j = i <;> simp [hj, h]
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), Finset.sum_eq_single (e i)]
    · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn he).elim)]
    · intro m _ hm
      have hne : e ≠ Finsupp.single i m := fun heq ↦ hm (by
        have := DFunLike.congr_fun heq i; simp at this; exact this.symm)
      simp [hne]
    · intro hn; exact (hn (Finset.mem_range.mpr (by rw [he]; simp))).elim
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]
    exact Finset.sum_eq_zero fun m _ ↦ by
      simp [show e ≠ Finsupp.single i m from fun heq ↦ h fun j hj ↦ by simp [heq, hj]]

private lemma coeff_inv1m (i : Fin 6) (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e (inv1m i) = if ∀ j, j ≠ i → e j = 0 then 1 else 0 := by
  rw [inv1m, coeff_binomialPow_neg_X]
  refine if_congr Iff.rfl ?_ rfl
  rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, Ring.choose_neg,
    show (1 : ℤ) + (e i : ℤ) - 1 = (e i : ℤ) by omega,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, smul_eq_mul, mul_one,
    zsmul_eq_mul, Int.coe_negOnePow_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma coeff_inv1m_mul_yVar (i : Fin 6) (e : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff e (inv1m i * yVar i) =
      if ∀ j, j ≠ i → e j = 0 then (e i : ℚ) else 0 := by
  have heq : inv1m i * yVar i =
      (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ) *
        MvPowerSeries.binomialPow (-2 : ℤ) (-(MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) := by
    have hadd := MvPowerSeries.binomialPow_add (-1 : ℤ) (-1 : ℤ) (f := -(MvPowerSeries.X i :
      MvPowerSeries (Fin 6) ℚ)) (by simp)
    rw [show (-1 : ℤ) + (-1 : ℤ) = -2 by norm_num] at hadd
    dsimp only [yVar, inv1m]; rw [mul_left_comm, ← hadd]
  rw [heq]; conv_lhs => arg 2; arg 1; rw [MvPowerSeries.X_def]
  rw [MvPowerSeries.coeff_monomial_mul]
  by_cases hle : Finsupp.single i (1 : ℕ) ≤ e
  · let e' : Fin 6 →₀ ℕ := e - Finsupp.single i 1
    have h1 : 1 ≤ e i := by simpa using hle i
    have hiff : (∀ j, j ≠ i → e' j = 0) ↔ ∀ j, j ≠ i → e j = 0 :=
      forall_congr' fun j ↦ imp_congr_right fun hj ↦ by simp [e', hj]
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hle).elim), one_mul, coeff_binomialPow_neg_X,
      show e - Finsupp.single i 1 = e' from rfl, if_congr hiff rfl rfl]
    split_ifs
    · have hsub : e' i + 1 = e i := by
        dsimp only [e']; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, Ring.choose_neg,
        show (2 : ℤ) + (e' i : ℤ) - 1 = ((e' i + 1 : ℕ) : ℤ) by push_cast; omega,
        Ring.choose_natCast, Nat.choose_succ_self_right, Units.smul_def, smul_eq_mul,
        zsmul_eq_mul, Int.coe_negOnePow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast, mul_right_comm, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul, hsub]
    · rfl
  · rw [ite_eq_right_iff.mpr (fun hy ↦ (hle hy).elim)]
    have he0 : e i = 0 := by
      by_contra hnz; apply hle; intro j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    simp [he0]

private lemma coeff_prod_univariate {n : ℕ} (T : Finset (Fin n))
    (u : Fin n → MvPowerSeries (Fin n) ℚ)
    (hu : ∀ i ∈ T, ∀ e : Fin n →₀ ℕ, (∃ j, j ≠ i ∧ e j ≠ 0) → MvPowerSeries.coeff e (u i) = 0)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (∏ i ∈ T, u i) =
      if ∀ j, j ∉ T → d j = 0 then
        ∏ i ∈ T, MvPowerSeries.coeff (Finsupp.single i (d i)) (u i)
      else 0 := by
  classical
  induction T using Finset.induction_on generalizing d with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_true_left]
    rw [MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [hd, show ¬ ∀ j : Fin n, d j = 0 from fun h ↦ hd (Finsupp.ext h)]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
    let d₁ : Fin n →₀ ℕ := Finsupp.single a (d a)
    let d₂ : Fin n →₀ ℕ := d - d₁
    have hsum : d₁ + d₂ = d := by ext j; by_cases hj : j = a <;> simp [d₁, d₂, hj]
    have ih' := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_eq_single (d₁, d₂)]
    · rw [ih' d₂]
      have hcond : (∀ j, j ∉ T → d₂ j = 0) ↔ ∀ j, j ∉ insert a T → d j = 0 :=
        ⟨fun h j hj ↦ by
          simpa [d₁, d₂, show j ≠ a from fun heq ↦ hj (heq ▸ Finset.mem_insert_self a T)] using
            h j fun hm ↦ hj (Finset.mem_insert_of_mem hm),
         fun h j hj ↦ by
          by_cases hja : j = a
          · subst hja; simp [d₁, d₂]
          · simp [d₁, d₂, hja, h j (by simp [Finset.mem_insert, hja, hj])]⟩
      rw [if_congr hcond rfl rfl]
      by_cases h : ∀ j, j ∉ insert a T → d j = 0
      · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
          ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), Finset.prod_insert ha]
        congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [d₁, d₂, show i ≠ a from fun heq ↦ ha (heq ▸ hi)]
      · rw [ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim),
          ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim), mul_zero]
    · rintro ⟨p₁, p₂⟩ hp hne
      have hp_sum : p₁ + p₂ = d := Finset.mem_antidiagonal.mp hp
      by_cases hc1 : MvPowerSeries.coeff p₁ (u a) = 0
      · simp [hc1]
      · by_cases hc2 : MvPowerSeries.coeff p₂ (∏ i ∈ T, u i) = 0
        · simp [hc2]
        · exfalso
          have hp1_supp : ∀ j, j ≠ a → p₁ j = 0 := fun j hj ↦ by
            by_contra hnz; exact hc1 (hu a (Finset.mem_insert_self a T) p₁ ⟨j, hj, hnz⟩)
          have hp2_supp : ∀ j, j ∉ T → p₂ j = 0 := by
            rw [ih'] at hc2; by_contra hnot
            exact hc2 (ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
          have hp2a : p₂ a = 0 := hp2_supp a ha
          have hp1_eq : p₁ = d₁ := by
            ext j; by_cases hj : j = a
            · subst hj
              have hda := DFunLike.congr_fun hp_sum j
              simp only [Finsupp.coe_add, Pi.add_apply, hp2a, add_zero] at hda; simp [d₁, hda]
            · simp [d₁, hj, hp1_supp j hj]
          have hp2_eq : p₂ = d₂ := by
            ext j; have hdj := DFunLike.congr_fun hp_sum j
            have hsumj := DFunLike.congr_fun hsum j; have hp1j := DFunLike.congr_fun hp1_eq j
            simp only [Finsupp.coe_add, Pi.add_apply] at hdj hsumj; omega
          exact hne (Prod.ext hp1_eq hp2_eq)
    · intro hn; exact (hn (Finset.mem_antidiagonal.mpr hsum)).elim

private lemma prod_one_sub_X_mul_prod_yVar (E : Finset (Fin 6)) :
    (∏ i : Fin 6, (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))) * (∏ i ∈ E, yVar i) =
      (∏ i ∈ E, (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) *
        ∏ i ∈ Finset.univ \ E, (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ)) := by
  classical
  rw [← Finset.prod_sdiff (Finset.subset_univ E), mul_assoc, ← Finset.prod_mul_distrib]
  simp_rw [one_sub_X_mul_yVar, mul_comm]

private lemma coeff_Pinv_mul_prod_yVar (E : Finset (Fin 6)) (d : Fin 6 →₀ ℕ) :
    MvPowerSeries.coeff d ((∏ i : Fin 6, inv1m i) * ∏ i ∈ E, yVar i) =
      ∏ i : Fin 6, if i ∈ E then (d i : ℚ) else 1 := by
  classical
  have hE : (∏ i ∈ E, yVar i) = ∏ i : Fin 6, if i ∈ E then yVar i else 1 := by
    simp
  have hprod : (∏ i : Fin 6, inv1m i) * (∏ i ∈ E, yVar i) =
      ∏ i : Fin 6, if i ∈ E then inv1m i * yVar i else inv1m i := by
    rw [hE, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have h := coeff_prod_univariate Finset.univ
    (fun i : Fin 6 ↦ if i ∈ E then inv1m i * yVar i else inv1m i) (fun i _ e ⟨j, hj, hnz⟩ ↦ by
      have hnot : ¬ ∀ j, j ≠ i → e j = 0 := fun hf ↦ hnz (hf j hj)
      split_ifs
      · rw [coeff_inv1m_mul_yVar, ite_eq_right_iff.mpr fun hy ↦ (hnot hy).elim]
      · rw [coeff_inv1m, ite_eq_right_iff.mpr fun hy ↦ (hnot hy).elim]) d
  have hvac : ∀ j : Fin 6, j ∉ (Finset.univ : Finset (Fin 6)) → d j = 0 :=
    fun j hj ↦ (hj (Finset.mem_univ j)).elim
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hvac).elim)] at h
  rw [hprod, h]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs
  · rw [coeff_inv1m_mul_yVar, ite_eq_left_iff.mpr fun hn ↦
      (hn fun j hj ↦ Finsupp.single_eq_of_ne hj).elim, Finsupp.single_eq_same]
  · rw [coeff_inv1m, ite_eq_left_iff.mpr fun hn ↦
      (hn fun j hj ↦ Finsupp.single_eq_of_ne hj).elim]

/-- Explicit coefficient computation (`arXiv:2507.20847v2`, Section 7): the coefficient of
`x₀² x₁ x₂² x₃² x₄ x₅` in `I(G, -x)⁻¹` equals `-1`. -/
theorem coeff_212211_negInv_sec7Counterexample :
    MvPowerSeries.coeff (monomDeg ![2, 1, 2, 2, 1, 1])
        (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
          (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1))) = -1 := by
  let P : MvPowerSeries (Fin 6) ℚ :=
    ∏ i : Fin 6, (1 - (MvPowerSeries.X i : MvPowerSeries (Fin 6) ℚ))
  let Pinv : MvPowerSeries (Fin 6) ℚ := ∏ i : Fin 6, inv1m i
  let a : MvPowerSeries (Fin 6) ℚ := ∏ i ∈ ({0, 1, 2, 4} : Finset (Fin 6)), yVar i
  let b : MvPowerSeries (Fin 6) ℚ := ∏ i ∈ ({1, 3, 4, 5} : Finset (Fin 6)), yVar i
  let c : MvPowerSeries (Fin 6) ℚ := ∏ i : Fin 6, yVar i
  let f : MvPowerSeries (Fin 6) ℚ := a + b - c
  let inv1mf : MvPowerSeries (Fin 6) ℚ := MvPowerSeries.binomialPow (-1 : ℤ) (-f)
  let S : MvPowerSeries (Fin 6) ℚ :=
    evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
      (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1))
  have hPinv : P * Pinv = 1 := by
    dsimp only [P, Pinv]; rw [← Finset.prod_mul_distrib]; simp [one_sub_X_mul_inv1m]
  have hPa : P * a = MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 *
      MvPowerSeries.X 4 * (1 - MvPowerSeries.X 3) * (1 - MvPowerSeries.X 5) := by
    dsimp only [P, a]; rw [prod_one_sub_X_mul_prod_yVar, show Finset.univ \ ({0, 1, 2, 4} :
      Finset (Fin 6)) = {3, 5} from by decide]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]; ring
  have hPb : P * b = MvPowerSeries.X 1 * MvPowerSeries.X 3 * MvPowerSeries.X 4 *
      MvPowerSeries.X 5 * (1 - MvPowerSeries.X 0) * (1 - MvPowerSeries.X 2) := by
    dsimp only [P, b]; rw [prod_one_sub_X_mul_prod_yVar, show Finset.univ \ ({1, 3, 4, 5} :
      Finset (Fin 6)) = {0, 2} from by decide]
    repeat rw [Finset.prod_insert (by decide)]
    simp only [Finset.prod_singleton]; ring
  have hPc : P * c = MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 *
      MvPowerSeries.X 3 * MvPowerSeries.X 4 * MvPowerSeries.X 5 := by
    dsimp only [P, c]; rw [prod_one_sub_X_mul_prod_yVar, Finset.sdiff_self, Finset.prod_empty,
      mul_one, Fin.prod_univ_six]
  have hEval_eq : evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) = P * (1 - f) := by
    rw [evalNegX_markedIndepSeries_sec7Counterexample, ← hPa, ← hPb, ← hPc]; dsimp only [f]; ring
  have hf0 : MvPowerSeries.constantCoeff (-f) = 0 := by
    simp [f, a, b, c, yVar]
  have h1mf : (1 - f) * inv1mf = 1 := by
    rw [show 1 - f = MvPowerSeries.binomialPow (1 : ℤ) (-f) from by
      rw [MvPowerSeries.binomialPow_one_left hf0, sub_eq_add_neg]]
    exact MvPowerSeries.binomialPow_mul_neg_self (1 : ℤ) hf0
  have hInv_right : evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) *
      (Pinv * (1 + f + f ^ 2 * inv1mf)) = 1 := by
    calc evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) *
          (Pinv * (1 + f + f ^ 2 * inv1mf))
        = (P * Pinv) * ((1 - f) * (1 + f) + f ^ 2 * ((1 - f) * inv1mf)) := by rw [hEval_eq]; ring
      _ = 1 := by rw [hPinv, h1mf]; ring
  have hInv_left : S * evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) = 1 := by
    have hc : MvPowerSeries.constantCoeff
        (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1) = 0 := by
      simp [constantCoeff_markedIndepSeries ∅
        isSimpleHypergraph_sec7CounterexampleHypergraph.hasNonemptyEdges]
    have hmul : MvPowerSeries.binomialPow (-1 : ℤ)
          (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1) *
          markedIndepSeries ∅ sec7CounterexampleHypergraph = 1 := by
      conv_lhs => rhs; rw [show markedIndepSeries ∅ sec7CounterexampleHypergraph =
        MvPowerSeries.binomialPow (1 : ℤ) (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1)
        from by rw [MvPowerSeries.binomialPow_one_left hc, add_sub_cancel]]
      exact MvPowerSeries.binomialPow_neg_mul_self (1 : ℤ) hc
    simpa [S, evalNegX_mul, evalNegX_one] using congrArg evalNegX hmul
  have hS_eq : S = Pinv * (1 + f) + Pinv * (f ^ 2 * inv1mf) := by
    calc S = S * (evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph) *
            (Pinv * (1 + f + f ^ 2 * inv1mf))) := by rw [hInv_right, mul_one]
      _ = (S * evalNegX (markedIndepSeries ∅ sec7CounterexampleHypergraph)) *
            (Pinv * (1 + f + f ^ 2 * inv1mf)) := by ring
      _ = Pinv * (1 + f) + Pinv * (f ^ 2 * inv1mf) := by rw [hInv_left, one_mul]; ring
  let d : Fin 6 →₀ ℕ := monomDeg ![2, 1, 2, 2, 1, 1]
  have hquad_zero : MvPowerSeries.coeff d (Pinv * (f ^ 2 * inv1mf)) = 0 := by
    have hfac : ∀ E : Finset (Fin 6), (1 : Fin 6) ∈ E →
        ∃ g, (∏ i ∈ E, yVar i) = (MvPowerSeries.X 1 : MvPowerSeries (Fin 6) ℚ) * g := fun E h1 ↦
      ⟨inv1m 1 * ∏ i ∈ E.erase 1, yVar i, by
        rw [← Finset.mul_prod_erase E yVar h1, yVar]; ring⟩
    obtain ⟨ga, hga⟩ := hfac {0, 1, 2, 4} (by decide)
    obtain ⟨gb, hgb⟩ := hfac {1, 3, 4, 5} (by decide)
    obtain ⟨gc, hgc⟩ := hfac Finset.univ (by decide)
    have hf_eq : f = (MvPowerSeries.X 1 : MvPowerSeries (Fin 6) ℚ) * (ga + gb - gc) := by
      dsimp only [f, a, b, c]; rw [hga, hgb, hgc]; ring
    have hpow2 : (MvPowerSeries.X 1 : MvPowerSeries (Fin 6) ℚ) ^ 2 =
        MvPowerSeries.monomial (Finsupp.single 1 2) (1 : ℚ) := by
      rw [MvPowerSeries.X_def, MvPowerSeries.monomial_pow, Finsupp.smul_single, smul_eq_mul,
        mul_one, one_pow]
    rw [show Pinv * (f ^ 2 * inv1mf) =
        MvPowerSeries.monomial (Finsupp.single 1 2) (1 : ℚ) *
          (Pinv * (ga + gb - gc) ^ 2 * inv1mf) from by rw [← hpow2, hf_eq]; ring,
      MvPowerSeries.coeff_monomial_mul,
      ite_eq_right_iff.mpr fun hle ↦ by have h1 := hle 1; simp [d] at h1]
  have hC1 : MvPowerSeries.coeff d Pinv = 1 := by
    simpa [Pinv] using coeff_Pinv_mul_prod_yVar ∅ d
  have hCa : MvPowerSeries.coeff d (Pinv * a) = 4 := by
    dsimp only [Pinv, a]; rw [coeff_Pinv_mul_prod_yVar, Fin.prod_univ_six]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue]; simp [d]; norm_num
  have hCb : MvPowerSeries.coeff d (Pinv * b) = 2 := by
    dsimp only [Pinv, b]; rw [coeff_Pinv_mul_prod_yVar, Fin.prod_univ_six]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue]; simp [d]
  have hCc : MvPowerSeries.coeff d (Pinv * c) = 8 := by
    dsimp only [Pinv, c]; rw [coeff_Pinv_mul_prod_yVar, Fin.prod_univ_six]; simp [d]; norm_num
  change MvPowerSeries.coeff d S = -1
  rw [hS_eq, map_add, hquad_zero, add_zero,
    show Pinv * (1 + f) = Pinv + Pinv * a + Pinv * b - Pinv * c from by dsimp only [f]; ring,
    map_sub, map_add, map_add, hC1, hCa, hCb, hCc]
  norm_num

/-- `I(sec7CounterexampleHypergraph, -x)⁻¹` is not coefficientwise nonnegative. -/
theorem not_seriesNonneg_negInv_sec7Counterexample :
    ¬ SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
      (markedIndepSeries ∅ sec7CounterexampleHypergraph - 1))) := by
  intro hnonneg
  have hge := (seriesNonneg_iff.mp hnonneg) (monomDeg ![2, 1, 2, 2, 1, 1])
  rw [coeff_212211_negInv_sec7Counterexample] at hge
  norm_num at hge

/-- Refutation of the converse of Proposition `nonnegative` (`arXiv:2507.20847v2`,
Section 7, `main-myversionupdatedoct26.tex:1732–1859`): `sec7CounterexampleHypergraph` is
simple and even, yet `I(G, -x)⁻¹` has a negative coefficient. -/
theorem not_converse_seriesNonneg_of_isEvenHypergraph :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)),
      IsSimpleHypergraph H → IsEvenHypergraph H →
        SeriesNonneg (evalNegX (MvPowerSeries.binomialPow (-1 : ℤ)
          (markedIndepSeries ∅ H - 1))) := by
  intro hconv
  exact not_seriesNonneg_negInv_sec7Counterexample
    (hconv 6 sec7CounterexampleHypergraph isSimpleHypergraph_sec7CounterexampleHypergraph
      isEvenHypergraph_sec7CounterexampleHypergraph)

end Refutation

end Papers.arxiv_2507_20847
