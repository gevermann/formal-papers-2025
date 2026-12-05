module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08121.FullCycles

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Pivot Cycle-Cover Polynomial Coefficients and Gluing Identities

This module defines the cleared Schur-complement polynomial coefficients `alphaPivotCoeff` and
`betaPivotCoeff`, expresses them as factorial-weighted sums over pivot cycle covers, and proves
the splitting and gluing bijections for directed cycle covers used in Aditi Laddha and
Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a Permanental Schur
Inequality"* (`arXiv:2509.08121v1`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `alphaPivotCoeff`, `betaPivotCoeff`, `cycleSum_schurCleared_eq_sum_alpha`,
  `permanent_schurCleared_eq_sum_beta`: polynomial expansion of the cleared Schur full-cycle sum
  and permanent in powers of `M none none`.
* `alphaPivotCoeff_zero`, `alphaPivotCoeff_one`, `betaPivotCoeff_zero`,
  `betaPivotCoeff_eq_zero_of_lt`, `betaPivotCoeff_nonneg`, `permanent_option_split`: base
  identities for pivot coefficients and permanent expansion on `Option α`.
* `betaPivotCoeff_eq_factorial_sum`, `alphaPivotCoeff_eq_factorial_sum`: factorial-weighted
  identities expressing `betaPivotCoeff` and `alphaPivotCoeff` via pivot cycle covers.
* `sum_cycleCover_eq_equiv`, `sum_cycleCover_eq_split`, `sum_cycleCover_glue`: equivalence
  invariance, distinguished-vertex splitting, and binomial gluing identities for cycle-cover sums.

## Source correspondence

Corresponds to the polynomial expansions, factorial cycle-cover formulas, and splitting/gluing
identities of `\label{lem:cycles_bound}` in `main.tex`
(lines 863–950).
-/

public section

namespace Papers.arxiv_2509_08121

open Equiv Finset
open scoped Matrix

/-! ### 1. Pivot Coefficients `alphaPivotCoeff` and `betaPivotCoeff` -/

section PivotCoefficients

private lemma sum_filter_eq_sum_subtype {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    ∑ x ∈ Finset.univ.filter p, f x = ∑ x : {x : α // p x}, f x.1 := by
  rw [← Finset.sum_coe_sort (Finset.univ.filter p)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x ↦ by simp) _ _ fun _ ↦ rfl

/-- Coefficient of `(M none none) ^ (|S| - ℓ)` in the cleared Schur full-cycle sum over `S`. -/
noncomputable def alphaPivotCoeff {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (ℓ : ℕ) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (Equiv.Perm.IsFullCycle (α := S)),
    ∑ R ∈ (Finset.univ : Finset S).powersetCard ℓ,
      (∏ i ∈ Finset.univ \ R, M (some i) (some (σ i))) *
        (∏ i ∈ R, M (some i) none * M none (some (σ i)))

/-- Definitional equation for `alphaPivotCoeff`. -/
theorem alphaPivotCoeff_def {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (ℓ : ℕ) :
    alphaPivotCoeff M ℓ =
      ∑ σ ∈ Finset.univ.filter (Equiv.Perm.IsFullCycle (α := S)),
        ∑ R ∈ (Finset.univ : Finset S).powersetCard ℓ,
          (∏ i ∈ Finset.univ \ R, M (some i) (some (σ i))) *
            (∏ i ∈ R, M (some i) none * M none (some (σ i))) := by rfl

/-- Coefficient of `(M none none) ^ (|S₀| - m + 1)` in the cleared Schur permanent over `S₀`. -/
noncomputable def betaPivotCoeff {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) (m : ℕ) : ℝ :=
  ∑ π : Equiv.Perm S₀,
    ∑ T ∈ (Finset.univ : Finset S₀).powersetCard m,
      (∏ s ∈ Finset.univ \ T, M (some s) (some (π s))) *
        (∏ s ∈ T, M (some s) none * M none (some (π s)))

/-- Definitional equation for `betaPivotCoeff`. -/
theorem betaPivotCoeff_def {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) (m : ℕ) :
    betaPivotCoeff M m =
      ∑ π : Equiv.Perm S₀,
        ∑ T ∈ (Finset.univ : Finset S₀).powersetCard m,
          (∏ s ∈ Finset.univ \ T, M (some s) (some (π s))) *
            (∏ s ∈ T, M (some s) none * M none (some (π s))) := by rfl

/-- `betaPivotCoeff M m` is non-negative whenever `M` has entrywise non-negative entries. -/
theorem betaPivotCoeff_nonneg {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    {M : Matrix (Option S₀) (Option S₀) ℝ} (hM : ∀ x y, 0 ≤ M x y) (m : ℕ) :
    0 ≤ betaPivotCoeff M m :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg
    (Finset.prod_nonneg fun _ _ ↦ hM _ _)
    (Finset.prod_nonneg fun _ _ ↦ mul_nonneg (hM _ _) (hM _ _))

/-- `betaPivotCoeff M m` vanishes whenever `Fintype.card S₀ < m`. -/
theorem betaPivotCoeff_eq_zero_of_lt {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) {m : ℕ} (hm : Fintype.card S₀ < m) :
    betaPivotCoeff M m = 0 := by
  have hemp : (Finset.univ : Finset S₀).powersetCard m = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hm)
  simp [betaPivotCoeff_def, hemp]

/-- At degree `m = 0`, `betaPivotCoeff M 0` equals the permanent of `M.submatrix some some`. -/
theorem betaPivotCoeff_zero {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) :
    betaPivotCoeff M 0 = (M.submatrix some some).permanent := by
  rw [betaPivotCoeff_def, ← Matrix.permanent_transpose, Matrix.permanent]
  simp [Finset.powersetCard_zero, Matrix.submatrix_apply]

private lemma prod_schurCleared_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix (Option α) (Option α) ℝ) (σ : Equiv.Perm α) :
    (∏ i : α, (M none none * M (some i) (some (σ i)) +
        M (some i) none * M none (some (σ i)))) =
      ∑ ℓ ∈ Finset.range (Fintype.card α + 1),
        (∑ R ∈ (Finset.univ : Finset α).powersetCard ℓ,
          (∏ i ∈ Finset.univ \ R, M (some i) (some (σ i))) *
            (∏ i ∈ R, M (some i) none * M none (some (σ i)))) *
        M none none ^ (Fintype.card α - ℓ) := by
  have hadd : (∏ i : α, (M none none * M (some i) (some (σ i)) +
      M (some i) none * M none (some (σ i)))) =
      ∑ R ∈ (Finset.univ : Finset α).powerset,
        (∏ i ∈ R, M (some i) none * M none (some (σ i))) *
          ∏ i ∈ Finset.univ \ R, M none none * M (some i) (some (σ i)) := by
    simpa [add_comm] using Finset.prod_add
      (fun i ↦ M (some i) none * M none (some (σ i)))
      (fun i ↦ M none none * M (some i) (some (σ i))) Finset.univ
  rw [hadd, Finset.sum_powerset, Finset.card_univ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hcard : (Finset.univ \ R).card = Fintype.card α - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
      (Finset.mem_powersetCard.mp hR).2]
  conv_lhs => rhs; rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

/-- Polynomial expansion of the cleared Schur full-cycle sum in powers of `M none none`. -/
theorem cycleSum_schurCleared_eq_sum_alpha {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) :
    ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle,
      ∏ i : S, (M none none * M (some i) (some (σ i)) +
        M (some i) none * M none (some (σ i))) =
    ∑ ℓ ∈ Finset.range (Fintype.card S + 1),
      alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ) := by
  simp_rw [prod_schurCleared_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ by rw [← Finset.sum_mul, alphaPivotCoeff_def]

/-- Polynomial expansion of the cleared Schur permanent in powers of `M none none`. -/
theorem permanent_schurCleared_eq_sum_beta {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) :
    M none none * (Matrix.of fun i j : S₀ ↦
      M none none * M (some i) (some j) + M (some i) none * M none (some j)).permanent =
    ∑ m ∈ Finset.range (Fintype.card S₀ + 1),
      betaPivotCoeff M m * M none none ^ (Fintype.card S₀ - m + 1) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  simp only [Matrix.transpose_apply, Matrix.of_apply, prod_schurCleared_eq_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.sum_mul, betaPivotCoeff_def]; ring

/-- At degree `ℓ = 0`, `alphaPivotCoeff M 0` equals `cycleSum (M.submatrix some some)`. -/
theorem alphaPivotCoeff_zero {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) :
    alphaPivotCoeff M 0 = cycleSum (M.submatrix some some) := by
  simp [alphaPivotCoeff_def, cycleSum_def, Finset.powersetCard_zero, Matrix.submatrix_apply]

/-- On a nonempty finite type `S`, `alphaPivotCoeff M 1` equals `cycleSum M` on `Option S`. -/
theorem alphaPivotCoeff_one {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (M : Matrix (Option S) (Option S) ℝ) :
    alphaPivotCoeff M 1 = cycleSum M := by
  rw [alphaPivotCoeff_def, cycleSum_def]
  simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
    Finset.sdiff_singleton_eq_erase, Finset.prod_singleton]
  have h1 : (∑ σ ∈ Finset.univ.filter (Equiv.Perm.IsFullCycle (α := S)),
      ∑ r : S, (∏ i ∈ Finset.univ.erase r, M (some i) (some (σ i))) *
        (M (some r) none * M none (some (σ r)))) =
      ∑ p : {σ : Equiv.Perm S // Equiv.Perm.IsFullCycle σ} × S,
        (∏ i ∈ Finset.univ.erase p.2, M (some i) (some (p.1.1 i))) *
          (M (some p.2) none * M none (some (p.1.1 p.2))) := by
    rw [Fintype.sum_prod_type, sum_filter_eq_sum_subtype]
  rw [h1, sum_filter_eq_sum_subtype]
  refine Fintype.sum_equiv (fullCycleOptionEquiv (β := S)).symm _ _ fun ⟨⟨σ, hσ⟩, r⟩ ↦ ?_
  have hnone := fullCycleOptionEquiv_symm_none (⟨σ, hσ⟩, r)
  have hsome : ∀ s : S, ((fullCycleOptionEquiv (β := S)).symm (⟨σ, hσ⟩, r)).1 (some s) =
      if s = r then none else some (σ s) := fun s ↦ fullCycleOptionEquiv_symm_some (⟨σ, hσ⟩, r) s
  rw [Fintype.prod_option, hnone, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
    hsome r, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hprod : ∏ x ∈ Finset.univ.erase r,
      M (some x) (((fullCycleOptionEquiv (β := S)).symm (⟨σ, hσ⟩, r)).1 (some x)) =
      ∏ x ∈ Finset.univ.erase r, M (some x) (some (σ x)) :=
    Finset.prod_congr rfl fun x hx ↦ by
      rw [hsome x, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)]
  rw [hprod]; ring

private lemma cycleCoverWeight_permFinset {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (p : Equiv.Perm S × Finset S) :
    (∏ s ∈ Finset.univ \ p.2, M (some s) (some (p.1 s))) *
        (∏ s ∈ p.2, M (some s) none * M none (some (p.1 s))) =
      cycleCoverWeight M (permFinsetEquivCycleCover p).1.1 := by
  let f := (permFinsetEquivCycleCover p).1.1
  have hf_app : ∀ s : S, f s = if s ∈ p.2 then none else some (p.1 s) :=
    permFinsetEquivCycleCover_apply_fn p
  have hout : outNone f = p.2.image p.1 := by
    ext s'; simp only [mem_outNone, Finset.mem_image]
    refine ⟨fun hs' ↦ ⟨p.1.symm s', ?_, Equiv.apply_symm_apply _ _⟩, ?_⟩
    · by_contra hnot
      exact hs' (p.1.symm s') (by rw [hf_app]; simp [hnot])
    · rintro ⟨s, hs, rfl⟩ u hu
      rw [hf_app] at hu
      split_ifs at hu with huT; exact huT (p.1.injective (Option.some.inj hu) ▸ hs)
  have hprod_out : ∏ s' ∈ outNone f, M none (some s') = ∏ s ∈ p.2, M none (some (p.1 s)) := by
    rw [hout, Finset.prod_image fun _ _ _ _ h ↦ p.1.injective h]
  have hprod_in : (∏ s : S, Option.elim (f s) (M (some s) none) fun s' ↦ M (some s) (some s')) =
      (∏ s ∈ p.2, M (some s) none) * ∏ s ∈ Finset.univ \ p.2, M (some s) (some (p.1 s)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ s ∈ p.2)]
    have hf1 : Finset.univ.filter (fun s ↦ s ∈ p.2) = p.2 := by ext; simp
    have hf2 : Finset.univ.filter (fun s ↦ ¬ s ∈ p.2) = Finset.univ \ p.2 := by ext; simp
    rw [hf1, hf2]; congr 1
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [hf_app]; simp [hs]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hnot : s ∉ p.2 := (Finset.mem_sdiff.mp hs).2
      rw [hf_app, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Option.elim_some]
  dsimp only [f] at hprod_in hprod_out
  rw [cycleCoverWeight_def, hprod_in, hprod_out, Finset.prod_mul_distrib]; ring

/-- Exact factorial-weighted cycle-cover formula for `betaPivotCoeff`. -/
theorem betaPivotCoeff_eq_factorial_sum {S₀ : Type*} [Fintype S₀] [DecidableEq S₀]
    (M : Matrix (Option S₀) (Option S₀) ℝ) (m : ℕ) :
    betaPivotCoeff M m = (Nat.factorial m : ℝ) *
      ∑ f ∈ Finset.univ.filter (fun f : S₀ → Option S₀ ↦
        IsCycleCover f ∧ (inNone f).card = m), cycleCoverWeight M f := by
  have h1 : betaPivotCoeff M m = ∑ p : Equiv.Perm S₀ × Finset S₀,
      if p.2.card = m then cycleCoverWeight M (permFinsetEquivCycleCover p).1.1 else 0 := by
    rw [betaPivotCoeff_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have hflt : Finset.univ.filter (fun T : Finset S₀ ↦ T.card = m) =
        (Finset.univ : Finset S₀).powersetCard m := by ext T; simp [Finset.mem_powersetCard]
    rw [← Finset.sum_filter, hflt]
    exact Finset.sum_congr rfl fun T _ ↦ cycleCoverWeight_permFinset M (π, T)
  have h2 := Fintype.sum_equiv permFinsetEquivCycleCover
    (fun p ↦ if p.2.card = m then cycleCoverWeight M (permFinsetEquivCycleCover p).1.1 else 0)
    (fun q ↦ if (inNone q.1.1).card = m then cycleCoverWeight M q.1.1 else 0)
    fun p ↦ by rw [permFinsetEquivCycleCover_inNone]
  rw [h1, h2, Fintype.sum_sigma]
  have h3 : ∀ f : {f : S₀ → Option S₀ // IsCycleCover f},
      (∑ _e : inNone f.1 ≃ outNone f.1,
        if (inNone f.1).card = m then cycleCoverWeight M f.1 else 0) =
      if (inNone f.1).card = m then (Nat.factorial m : ℝ) * cycleCoverWeight M f.1 else 0 :=
    fun f ↦ by
      by_cases hm : (inNone f.1).card = m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, ite_eq_left_iff.mpr fun h ↦ absurd hm h,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have he : inNone f.1 ≃ outNone f.1 :=
          Fintype.equivOfCardEq
            (by simp only [Fintype.card_coe]; exact card_inNone_eq_card_outNone f.2)
        rw [Fintype.card_equiv he, Fintype.card_coe, hm]
      · simp [hm]
  simp_rw [h3]
  rw [← sum_filter_eq_sum_subtype (IsCycleCover (S := S₀))
      (fun f ↦ if (inNone f).card = m then (Nat.factorial m : ℝ) * cycleCoverWeight M f else 0),
    Finset.sum_filter, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ by
    by_cases hcov : IsCycleCover f <;> by_cases hc : (inNone f).card = m <;> simp [hc]

/-- Exact factorial-weighted cycle-cover formula for `alphaPivotCoeff` when `1 ≤ ℓ`. -/
theorem alphaPivotCoeff_eq_factorial_sum {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    alphaPivotCoeff M ℓ = (Nat.factorial (ℓ - 1) : ℝ) *
      ∑ f ∈ Finset.univ.filter (fun f : S → Option S ↦
        IsCycleCover f ∧ NoPureCycles f ∧ (inNone f).card = ℓ), cycleCoverWeight M f := by
  have h1 : alphaPivotCoeff M ℓ = ∑ p : Equiv.Perm S × Finset S,
      if Equiv.Perm.IsFullCycle p.1 ∧ p.2.card = ℓ then
        cycleCoverWeight M (permFinsetEquivCycleCover p).1.1 else 0 := by
    rw [alphaPivotCoeff_def, Fintype.sum_prod_type, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσ : Equiv.Perm.IsFullCycle σ
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h]
      have hflt : (Finset.univ : Finset S).powersetCard ℓ =
          Finset.univ.filter (fun R : Finset S ↦ R.card = ℓ) := by
        ext R; simp [Finset.mem_powersetCard]
      rw [hflt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      by_cases hR : R.card = ℓ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hR⟩ h]
        exact cycleCoverWeight_permFinset M (σ, R)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hR]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
      exact (Finset.sum_eq_zero fun R _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hσ).symm
  have h2 := Fintype.sum_equiv permFinsetEquivCycleCover
    (fun p ↦ if Equiv.Perm.IsFullCycle p.1 ∧ p.2.card = ℓ then
      cycleCoverWeight M (permFinsetEquivCycleCover p).1.1 else 0)
    (fun q ↦ if Equiv.Perm.IsFullCycle (permOfCycleCover q.1.1 q.1.2 q.2) ∧
        (inNone q.1.1).card = ℓ then
      cycleCoverWeight M q.1.1 else 0)
    fun p ↦ by
      have hp : permOfCycleCover (permFinsetEquivCycleCover p).1.1
          (permFinsetEquivCycleCover p).1.2 (permFinsetEquivCycleCover p).2 = p.1 := by
        rw [← permFinsetEquivCycleCover_symm_fst, Equiv.symm_apply_apply]
      rw [permFinsetEquivCycleCover_inNone, hp]
  rw [h1, h2, Fintype.sum_sigma]
  have h3 : ∀ f : {f : S → Option S // IsCycleCover f},
      (∑ e : inNone f.1 ≃ outNone f.1,
        if Equiv.Perm.IsFullCycle (permOfCycleCover f.1 f.2 e) ∧ (inNone f.1).card = ℓ then
          cycleCoverWeight M f.1 else 0) =
      if NoPureCycles f.1 ∧ (inNone f.1).card = ℓ then
        (Nat.factorial (ℓ - 1) : ℝ) * cycleCoverWeight M f.1 else 0 := fun f ↦ by
    by_cases hcond : NoPureCycles f.1 ∧ (inNone f.1).card = ℓ
    · rcases hcond with ⟨hn, hcard⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hcard⟩ h]
      have hsum_eq : (∑ e : inNone f.1 ≃ outNone f.1,
          if Equiv.Perm.IsFullCycle (permOfCycleCover f.1 f.2 e) ∧ (inNone f.1).card = ℓ then
            cycleCoverWeight M f.1 else 0) =
          ∑ τ : Equiv.Perm (inNone f.1),
            if Equiv.Perm.IsFullCycle τ then cycleCoverWeight M f.1 else 0 := by
        let ex := exitOf f.1 f.2 hn
        refine Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) ex) _ _ fun e ↦ ?_
        have hcyc := isFullCycle_permOfCycleCover_iff f.1 f.2 hn e
        rw [Equiv.equivCongr_refl_left]
        by_cases h_e : Equiv.Perm.IsFullCycle (permOfCycleCover f.1 f.2 e)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h_e, hcard⟩ h,
            ite_eq_left_iff.mpr fun h ↦ absurd (hcyc.mp h_e) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 h_e,
            ite_eq_right_iff.mpr fun h ↦ absurd (hcyc.mpr h) h_e]
      rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : Nonempty (inNone f.1) := by
        rw [← Fintype.card_pos_iff, Fintype.card_coe, hcard]; omega
      rw [card_isFullCycle, Fintype.card_coe, hcard]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      refine Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
      exfalso
      have h1' := noPureCycles_of_isFullCycle hc.1 (by omega : 1 ≤ (inNone f.1).card)
      have h2' :
          (permFinsetEquivCycleCover (permOfCycleCover f.1 f.2 e, inNone f.1)).1.1 = f.1 := by
        rw [← permFinsetEquivCycleCover_symm_apply ⟨f, e⟩]
        exact congrArg (fun q ↦ q.1.1) (permFinsetEquivCycleCover.right_inv ⟨f, e⟩)
      exact hcond ⟨h2' ▸ h1', hc.2⟩
  simp_rw [h3]
  rw [← sum_filter_eq_sum_subtype (IsCycleCover (S := S))
      (fun f ↦ if NoPureCycles f ∧ (inNone f).card = ℓ then
        (Nat.factorial (ℓ - 1) : ℝ) * cycleCoverWeight M f else 0),
    Finset.sum_filter, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hcov : IsCycleCover f <;> by_cases hnp : NoPureCycles f <;>
    by_cases hc : (inNone f).card = ℓ <;>
    simp only [hcov, hnp, hc, and_self, and_true, and_false, ↓reduceIte]

/-- Splitting the permanent on `Option α` according to whether `none` is a fixed point. -/
theorem permanent_option_split {α : Type*} [Fintype α] [DecidableEq α]
    (N : Matrix (Option α) (Option α) ℝ) :
    N.permanent = N none none * betaPivotCoeff N 0 + betaPivotCoeff N 1 := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  have hsum := Fintype.sum_equiv Equiv.Perm.decomposeOption
    (fun σ : Equiv.Perm (Option α) ↦ ∏ o : Option α, Nᵀ (σ o) o)
    (fun p : Option α × Equiv.Perm α ↦ ∏ o : Option α, N o (Equiv.Perm.decomposeOption.symm p o))
    fun σ ↦ Fintype.prod_equiv (Equiv.refl _) _ _ fun o ↦ by simp [Matrix.transpose_apply]
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_option]
  congr 1
  · rw [betaPivotCoeff_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ by
      simp [Finset.powersetCard_zero, Fintype.prod_option, Equiv.Perm.decomposeOption_symm_apply]
  · rw [betaPivotCoeff_def]
    simp only [Finset.powersetCard_one, Finset.sum_map, Function.Embedding.coeFn_mk,
      Finset.sdiff_singleton_eq_erase, Finset.prod_singleton]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ Fintype.sum_equiv π.symm _ _ fun y ↦ ?_
    have hy : π (π.symm y) = y := Equiv.apply_symm_apply π y
    have hnone : Equiv.Perm.decomposeOption.symm (some y, π) none = some y := by simp
    have hsome : ∀ s : α, Equiv.Perm.decomposeOption.symm (some y, π) (some s) =
        if s = π.symm y then none else some (π s) := fun s ↦ by
      simpa [hy] using decomposeOption_symm_some_apply π (π.symm y) s
    rw [Fintype.prod_option, hnone,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (π.symm y)), hsome (π.symm y),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    have hprod : ∏ x ∈ Finset.univ.erase (π.symm y),
        N (some x) (Equiv.Perm.decomposeOption.symm (some y, π) (some x)) =
        ∏ x ∈ Finset.univ.erase (π.symm y), N (some x) (some (π x)) :=
      Finset.prod_congr rfl fun x hx ↦ by
        rw [hsome x, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx)]
    rw [hprod, hy]; ring

end PivotCoefficients

/-! ### 2. Transport, Splitting, and Gluing of Pivot Cycle Covers -/

section CycleCoverAlgebra

private def mapCover {α β : Type*} (e : α ≃ β) (f : α → Option α) (b : β) : Option β :=
  Option.map e (f (e.symm b))

private lemma mapCover_symm {α β : Type*} (e : α ≃ β) (f : α → Option α) :
    mapCover e.symm (mapCover e f) = f := by
  ext a; simp [mapCover, Option.map_map]

private lemma isCycleCover_mapCover {α β : Type*} (e : α ≃ β) {f : α → Option α}
    (hf : IsCycleCover f) : IsCycleCover (mapCover e f) := by
  rw [isCycleCover_iff]
  intro b₁ b₂ b' h₁ h₂
  simp only [mapCover, Option.map_eq_some_iff] at h₁ h₂
  rcases h₁ with ⟨a₁, ha₁, rfl⟩; rcases h₂ with ⟨a₂, ha₂, ha₂'⟩
  exact e.symm.injective ((isCycleCover_iff f).mp hf _ _ a₁ ha₁ (e.injective ha₂'.symm ▸ ha₂))

private lemma inNone_mapCover {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : α → Option α) :
    inNone (mapCover e f) = (inNone f).map e.toEmbedding := by
  ext b; simp [mem_inNone, mapCover]

private lemma outNone_mapCover {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (f : α → Option α) :
    outNone (mapCover e f) = (outNone f).map e.toEmbedding := by
  ext b'; simp only [mem_outNone, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun h ↦ ⟨e.symm b', fun a ha ↦ h (e a) (by simp [mapCover, ha]),
    Equiv.apply_symm_apply _ _⟩, ?_⟩
  rintro ⟨a', ha', rfl⟩ b hb
  simp only [mapCover, Option.map_eq_some_iff] at hb
  rcases hb with ⟨u, hu, heu⟩; exact ha' (e.symm b) (e.injective heu ▸ hu)

private lemma stepOpt_mapCover {α β : Type*} (e : α ≃ β) (f : α → Option α) :
    ∀ (n : ℕ) (a : α), (stepOpt (mapCover e f))^[n] (some (e a)) =
      Option.map e ((stepOpt f)^[n] (some a)) := fun n ↦ by
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro a; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih a]
    cases (stepOpt f)^[n] (some a) with
    | none => simp [stepOpt_none]
    | some a' => simp [mapCover]

private lemma noPureCycles_mapCover {α β : Type*} (e : α ≃ β) {f : α → Option α}
    (hf : NoPureCycles f) : NoPureCycles (mapCover e f) := by
  rw [noPureCycles_iff]
  intro b
  obtain ⟨n, hn⟩ := (reachesNone_iff _ _).mp ((noPureCycles_iff f).mp hf (e.symm b))
  have h := stepOpt_mapCover e f n (e.symm b)
  rw [Equiv.apply_symm_apply, hn] at h
  exact (reachesNone_iff _ _).mpr ⟨n, h⟩

private lemma cycleCoverWeight_mapCover {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (N : Matrix (Option β) (Option β) ℝ) (e : α ≃ β) (f : α → Option α) :
    cycleCoverWeight (N.submatrix (Option.map e) (Option.map e)) f =
      cycleCoverWeight N (mapCover e f) := by
  rw [cycleCoverWeight_def, cycleCoverWeight_def, outNone_mapCover, Finset.prod_map]
  congr 1
  refine Fintype.prod_equiv e _ _ fun a ↦ ?_
  cases ha : f a <;> simp [mapCover, ha, Matrix.submatrix_apply]

/-- Equivalence invariance of pure-cycle-free pivot cycle-cover sums. -/
theorem sum_cycleCover_eq_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (N : Matrix (Option β) (Option β) ℝ) (e : α ≃ β) (k : ℕ) :
    ∑ f ∈ Finset.univ.filter (fun f : α → Option α ↦
        IsCycleCover f ∧ NoPureCycles f ∧ (inNone f).card = k),
        cycleCoverWeight (N.submatrix (Option.map e) (Option.map e)) f =
      ∑ g ∈ Finset.univ.filter (fun g : β → Option β ↦
        IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k), cycleCoverWeight N g := by
  refine Finset.sum_bij (fun f _ ↦ mapCover e f) ?_
    (fun _ _ _ _ h ↦ by simpa [mapCover_symm] using congrArg (mapCover e.symm) h) ?_
    (fun f _ ↦ cycleCoverWeight_mapCover N e f)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨isCycleCover_mapCover e hf.1, noPureCycles_mapCover e hf.2.1,
      by rw [inNone_mapCover, Finset.card_map, hf.2.2]⟩
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨mapCover e.symm g, ?_, by simpa using mapCover_symm e.symm g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨isCycleCover_mapCover e.symm hg.1, noPureCycles_mapCover e.symm hg.2.1,
      by rw [inNone_mapCover, Finset.card_map, hg.2.2]⟩

private def glueCover {α : Type*} [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) (a : α) : Option α :=
  if ha : a ∈ Y then Option.map Subtype.val (f ⟨a, ha⟩)
  else Option.map Subtype.val (g ⟨a, ha⟩)

private def restrictSub {α : Type*} (h : α → Option α) (P : α → Prop) [DecidablePred P]
    (y : {a : α // P a}) : Option {a : α // P a} :=
  Option.bind (h y.1) fun a' ↦ if ha' : P a' then some ⟨a', ha'⟩ else none

private lemma isCycleCover_glue {α : Type*} [DecidableEq α] (Y : Finset α)
    {f : Y → Option Y} {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}}
    (hf : IsCycleCover f) (hg : IsCycleCover g) : IsCycleCover (glueCover Y f g) := by
  rw [isCycleCover_iff]
  intro s₁ s₂ s' h₁ h₂
  simp only [glueCover] at h₁ h₂
  by_cases hs₁ : s₁ ∈ Y <;> by_cases hs₂ : s₂ ∈ Y <;>
    simp only [hs₁, hs₂, ↓reduceDIte, Option.map_eq_some_iff] at h₁ h₂
  · rcases h₁ with ⟨y₁, hy₁, rfl⟩; rcases h₂ with ⟨y₂, hy₂, hy₂'⟩
    exact congrArg Subtype.val
      ((isCycleCover_iff f).mp hf ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ y₁ hy₁ (Subtype.ext hy₂'.symm ▸ hy₂))
  · rcases h₁ with ⟨y₁, _, rfl⟩; rcases h₂ with ⟨z₂, _, hz₂⟩; exact absurd (hz₂ ▸ y₁.2) z₂.2
  · rcases h₁ with ⟨z₁, _, rfl⟩; rcases h₂ with ⟨y₂, _, hy₂⟩; exact absurd (hy₂ ▸ y₂.2) z₁.2
  · rcases h₁ with ⟨z₁, hz₁, rfl⟩; rcases h₂ with ⟨z₂, hz₂, hz₂'⟩
    exact congrArg Subtype.val
      ((isCycleCover_iff g).mp hg ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ z₁ hz₁ (Subtype.ext hz₂'.symm ▸ hz₂))

private lemma isCycleCover_restrictSub {α : Type*} {h : α → Option α}
    (hh : IsCycleCover h) (P : α → Prop) [DecidablePred P] :
    IsCycleCover (restrictSub h P) := by
  rw [isCycleCover_iff]
  intro y₁ y₂ z h₁ h₂
  simp only [restrictSub, Option.bind_eq_some_iff] at h₁ h₂
  rcases h₁ with ⟨a₁, ha₁, hP₁⟩; rcases h₂ with ⟨a₂, ha₂, hP₂⟩
  split_ifs at hP₁ hP₂
  have heq₁ : a₁ = z.1 := congrArg Subtype.val (Option.some.inj hP₁)
  have heq₂ : a₂ = z.1 := congrArg Subtype.val (Option.some.inj hP₂)
  exact Subtype.ext ((isCycleCover_iff h).mp hh y₁.1 y₂.1 z.1 (heq₁ ▸ ha₁) (heq₂ ▸ ha₂))

private lemma disjoint_map_sub {α : Type*} {Y : Finset α}
    (A : Finset Y) (B : Finset {a : α // a ∉ Y}) :
    Disjoint (A.map ⟨Subtype.val, Subtype.val_injective⟩)
      (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [Finset.disjoint_left]
  intro _ ha₁ ha₂
  rcases Finset.mem_map.mp ha₁ with ⟨y, _, rfl⟩
  rcases Finset.mem_map.mp ha₂ with ⟨z, _, hz⟩
  change z.1 = y.1 at hz; exact z.2 (hz ▸ y.2)

private lemma inNone_glue_eq {α : Type*} [Fintype α] [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    inNone (glueCover Y f g) =
      ((inNone f).map ⟨Subtype.val, Subtype.val_injective⟩).disjUnion
        ((inNone g).map ⟨Subtype.val, Subtype.val_injective⟩) (disjoint_map_sub _ _) := by
  ext a; simp only [mem_inNone, glueCover, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk, Subtype.exists]
  by_cases ha : a ∈ Y <;> simp [ha]

private lemma inNone_glue_card {α : Type*} [Fintype α] [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    (inNone (glueCover Y f g)).card = (inNone f).card + (inNone g).card := by
  rw [inNone_glue_eq, Finset.card_disjUnion, Finset.card_map, Finset.card_map]

private lemma outNone_glue_eq {α : Type*} [Fintype α] [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    outNone (glueCover Y f g) =
      ((outNone f).map ⟨Subtype.val, Subtype.val_injective⟩).disjUnion
        ((outNone g).map ⟨Subtype.val, Subtype.val_injective⟩) (disjoint_map_sub _ _) := by
  ext s'; simp only [mem_outNone, Finset.mem_disjUnion, Finset.mem_map,
    Function.Embedding.coeFn_mk, Subtype.exists, glueCover]
  by_cases hs' : s' ∈ Y
  · refine ⟨fun h ↦ Or.inl ⟨s', hs', fun y hy ↦ h y.1 (by simp [y.2, hy]), rfl⟩, ?_⟩
    rintro (⟨y, hy, hfy, rfl⟩ | ⟨z, hz, _, rfl⟩)
    · intro a ha; by_cases haY : a ∈ Y <;>
        simp only [haY, ↓reduceDIte, Option.map_eq_some_iff] at ha
      · rcases ha with ⟨u, hu, hu'⟩; exact hfy ⟨a, haY⟩ ((Subtype.ext hu' : u = ⟨y, hy⟩) ▸ hu)
      · rcases ha with ⟨u, _, hu'⟩; exact u.2 (hu' ▸ hy)
    · exact absurd hs' hz
  · refine ⟨fun h ↦ Or.inr ⟨s', hs', fun z hz ↦ h z.1 (by simp [z.2, hz]), rfl⟩, ?_⟩
    rintro (⟨y, hy, _, rfl⟩ | ⟨z, hz, hgz, rfl⟩)
    · exact absurd hy hs'
    · intro a ha; by_cases haY : a ∈ Y <;>
        simp only [haY, ↓reduceDIte, Option.map_eq_some_iff] at ha
      · rcases ha with ⟨u, _, hu'⟩; exact hz (hu' ▸ u.2)
      · rcases ha with ⟨u, hu, hu'⟩; exact hgz ⟨a, haY⟩ ((Subtype.ext hu' : u = ⟨z, hz⟩) ▸ hu)

private lemma cycleCoverWeight_glue {α : Type*} [Fintype α] [DecidableEq α]
    (N : Matrix (Option α) (Option α) ℝ) (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    cycleCoverWeight N (glueCover Y f g) =
      cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f *
      cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g := by
  let e : Y ⊕ {a : α // a ∉ Y} ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun a ↦ if ha : a ∈ Y then Sum.inl ⟨a, ha⟩ else Sum.inr ⟨a, ha⟩
      left_inv := fun x ↦ by cases x with | inl y => simp [y.2] | inr z => simp [z.2]
      right_inv := fun a ↦ by by_cases ha : a ∈ Y <;> simp [ha] }
  have hprod1 : (∏ a : α, Option.elim (glueCover Y f g a) (N (some a) none)
      fun s' ↦ N (some a) (some s')) =
      (∏ y : Y, Option.elim (f y) (N (some y.1) none) fun y' ↦ N (some y.1) (some y'.1)) *
      (∏ z : {a : α // a ∉ Y},
        Option.elim (g z) (N (some z.1) none) fun z' ↦ N (some z.1) (some z'.1)) := by
    rw [← Fintype.prod_equiv e _ _ fun _ ↦ rfl, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hg : glueCover Y f g (e (Sum.inl y)) = Option.map Subtype.val (f y) := by
        simp [e, glueCover, y.2]
      rw [hg]; cases f y <;> rfl
    · refine Finset.prod_congr rfl fun z _ ↦ ?_
      have hg : glueCover Y f g (e (Sum.inr z)) = Option.map Subtype.val (g z) := by
        simp [e, glueCover, z.2]
      rw [hg]; cases g z <;> rfl
  rw [cycleCoverWeight_def, cycleCoverWeight_def, cycleCoverWeight_def, hprod1, outNone_glue_eq,
    Finset.prod_disjUnion, Finset.prod_map, Finset.prod_map]
  simp only [Matrix.submatrix_apply, Option.map_none, Option.map_some, Function.Embedding.coeFn_mk]
  ring

private lemma stepOpt_glue_in {α : Type*} [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    ∀ k : ℕ, ∀ y : Y, (stepOpt (glueCover Y f g))^[k] (some y.1) =
      Option.map Subtype.val ((stepOpt f)^[k] (some y)) := fun k ↦ by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih y]
    cases (stepOpt f)^[k] (some y) with
    | none => simp [stepOpt_none]
    | some y' => simp [glueCover, y'.2]

private lemma stepOpt_glue_out {α : Type*} [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    ∀ k : ℕ, ∀ z : {a : α // a ∉ Y}, (stepOpt (glueCover Y f g))^[k] (some z.1) =
      Option.map Subtype.val ((stepOpt g)^[k] (some z)) := fun k ↦ by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro z; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih z]
    cases (stepOpt g)^[k] (some z) with
    | none => simp [stepOpt_none]
    | some z' => simp [glueCover, z'.2]

private lemma noPureCycles_glue_iff {α : Type*} [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) :
    NoPureCycles (glueCover Y f g) ↔ NoPureCycles f ∧ NoPureCycles g := by
  simp only [noPureCycles_iff, reachesNone_iff]
  refine ⟨fun hn ↦ ⟨fun y ↦ ?_, fun z ↦ ?_⟩, fun ⟨hf, hg⟩ a ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hn y.1; rw [stepOpt_glue_in] at hk; exact ⟨k, by simpa using hk⟩
  · obtain ⟨k, hk⟩ := hn z.1; rw [stepOpt_glue_out] at hk; exact ⟨k, by simpa using hk⟩
  · by_cases ha : a ∈ Y
    · obtain ⟨k, hk⟩ := hf ⟨a, ha⟩
      have h := stepOpt_glue_in Y f g k ⟨a, ha⟩; rw [hk] at h; exact ⟨k, h⟩
    · obtain ⟨k, hk⟩ := hg ⟨a, ha⟩
      have h := stepOpt_glue_out Y f g k ⟨a, ha⟩; rw [hk] at h; exact ⟨k, h⟩

private lemma glue_restrictSub_eq {α : Type*} [DecidableEq α] (h : α → Option α)
    (Y : Finset α) (hinv : ∀ a a', h a = some a' → (a ∈ Y ↔ a' ∈ Y)) :
    glueCover Y (restrictSub h (· ∈ Y)) (restrictSub h (· ∉ Y)) = h := by
  ext a
  by_cases ha : a ∈ Y <;> simp only [glueCover, ha, ↓reduceDIte, restrictSub] <;> cases ha0 : h a
  · rfl
  · simp [(hinv a _ ha0).mp ha]
  · rfl
  · have : _ ∉ Y := fun hm ↦ ha ((hinv a _ ha0).mpr hm); simp [this]

private lemma stepOpt_restrictSub {α : Type*} (h : α → Option α) (P : α → Prop)
    [DecidablePred P] (hinv : ∀ a a', h a = some a' → (P a ↔ P a')) :
    ∀ k : ℕ, ∀ y : {a : α // P a},
      Option.map Subtype.val ((stepOpt (restrictSub h P))^[k] (some y)) =
        (stepOpt h)^[k] (some y.1) := fun k ↦ by
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih y]
    cases (stepOpt (restrictSub h P))^[k] (some y) with
    | none => simp [stepOpt_none]
    | some y' =>
      simp only [Option.map_some, stepOpt_some, restrictSub]
      cases hy' : h y'.1 with | none => rfl | some a' => simp [(hinv y'.1 a' hy').mp y'.2]

private lemma reachesNone_restrictSub_iff {α : Type*} (h : α → Option α) (P : α → Prop)
    [DecidablePred P] (hinv : ∀ a a', h a = some a' → (P a ↔ P a')) (y : {a : α // P a}) :
    reachesNone (restrictSub h P) y ↔ reachesNone h y.1 := by
  simp only [reachesNone_iff]
  refine exists_congr fun k ↦ ?_; rw [← stepOpt_restrictSub h P hinv k y]; simp

private lemma restrictSub_eq_none_iff {α : Type*} (h : α → Option α) (P : α → Prop)
    [DecidablePred P] (hinv : ∀ a a', h a = some a' → (P a ↔ P a')) (y : {a : α // P a}) :
    restrictSub h P y = none ↔ h y.1 = none := by
  simp only [restrictSub]
  cases hy : h y.1 with | none => simp | some a' => simp [(hinv y.1 a' hy).mp y.2]

private lemma map_val_restrictSub_eq {α : Type*} (h : α → Option α) (P : α → Prop)
    [DecidablePred P] (hinv : ∀ a a', h a = some a' → (P a ↔ P a')) (y : {a : α // P a}) :
    Option.map Subtype.val (restrictSub h P y) = h y.1 := by
  simp only [restrictSub]
  cases hy : h y.1 with | none => rfl | some a' => simp [(hinv y.1 a' hy).mp y.2]

private lemma inv_reaches_vertex {S : Type*} [Fintype S]
    (f : S → Option S) (r₀ : S) (hr₀ : r₀ ∈ inNone f) (s s' : S) (hfs : f s = some s') :
    (∃ k : ℕ, (stepOpt f)^[k] (some s) = some r₀) ↔
      (∃ k : ℕ, (stepOpt f)^[k] (some s') = some r₀) :=
  ⟨fun ⟨k, hk⟩ ↦ match k with
    | 0 => by rw [Option.some.inj hk, mem_inNone.mp hr₀] at hfs; contradiction
    | k' + 1 => ⟨k', by rwa [Function.iterate_succ_apply, stepOpt_some, hfs] at hk⟩,
   fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [Function.iterate_succ_apply, stepOpt_some, hfs, hk]⟩⟩

private noncomputable def splitCoverEquiv {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    {f : S → Option S // IsCycleCover f ∧ NoPureCycles f ∧ (inNone f).card = ℓ} ≃
      Σ X : {X : Finset S // i₀ ∈ X ∧ X.card < Fintype.card S},
        {fX : X.1 → Option X.1 // IsCycleCover fX ∧ NoPureCycles fX ∧ (inNone fX).card = 1} ×
        {g : {s : S // s ∉ X.1} → Option {s : S // s ∉ X.1} //
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1} := by
  classical
  exact
    { toFun := fun ⟨f, hf, hn, hc⟩ ↦
        let r₀ := termOf f hn i₀; have hr₀ := termOf_inNone f hn i₀
        let X : Finset S :=
          Finset.univ.filter fun s ↦ ∃ k : ℕ, (stepOpt f)^[k] (some s) = some r₀
        have hinv : ∀ s s', f s = some s' → (s ∈ X ↔ s' ∈ X) := fun s s' hfs ↦ by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact inv_reaches_vertex f r₀ hr₀ s s' hfs
        have hi₀ : i₀ ∈ X := by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨stepsToNone f hn i₀ - 1, some_termOf f hn i₀⟩
        have hr₀X : r₀ ∈ X := by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨0, rfl⟩
        have hlt : X.card < Fintype.card S := by
          obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hr₀, hc]; omega : 0 < ((inNone f).erase r₀).card)
          have hr₁_not : r₁ ∉ X := fun hX ↦ by
            rcases (Finset.mem_filter.mp hX).2 with ⟨k, hk⟩
            cases k with
            | zero => exact Finset.ne_of_mem_erase hr₁ (Option.some.inj hk)
            | succ k' =>
              rw [Function.iterate_succ_apply, stepOpt_some,
                mem_inNone.mp (Finset.mem_of_mem_erase hr₁), stepOpt_iter_none] at hk
              contradiction
          exact Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr fun hU ↦ hr₁_not (hU ▸ Finset.mem_univ _))
        let fX := restrictSub f (· ∈ X); let g := restrictSub f (· ∉ X)
        have hfX_in : inNone fX = {⟨r₀, hr₀X⟩} := by
          ext ⟨y, hy⟩
          rw [mem_inNone, show fX = restrictSub f (· ∈ X) from rfl,
            restrictSub_eq_none_iff f (· ∈ X) hinv ⟨y, hy⟩]
          simp only [Finset.mem_singleton, Subtype.mk.injEq]
          refine ⟨fun hy_in ↦ ?_, fun h ↦ h ▸ mem_inNone.mp hr₀⟩
          rcases (Finset.mem_filter.mp hy).2 with ⟨k, hk⟩
          cases k with
          | zero => exact Option.some.inj hk
          | succ k' =>
            rw [Function.iterate_succ_apply, stepOpt_some, hy_in, stepOpt_iter_none] at hk
            contradiction
        have hfX_card : (inNone fX).card = 1 := by rw [hfX_in, Finset.card_singleton]
        have hg_card : (inNone g).card = ℓ - 1 := by
          have hc_eq := inNone_glue_card X fX g
          rw [glue_restrictSub_eq f X hinv, hc, hfX_card] at hc_eq; omega
        ⟨⟨X, hi₀, hlt⟩,
          ⟨fX, isCycleCover_restrictSub hf _,
            (noPureCycles_iff _).mpr fun y ↦
              (reachesNone_restrictSub_iff f _ hinv y).mpr ((noPureCycles_iff f).mp hn y.1),
            hfX_card⟩,
          ⟨g, isCycleCover_restrictSub hf _,
            (noPureCycles_iff _).mpr fun z ↦ (reachesNone_restrictSub_iff f _
              (fun a a' h ↦ not_congr (hinv a a' h)) z).mpr ((noPureCycles_iff f).mp hn z.1),
            hg_card⟩⟩
      invFun := fun ⟨⟨X, _, _⟩, ⟨fX, hfX, hnfX, hcfX⟩, ⟨g, hg, hng, hcg⟩⟩ ↦
        ⟨glueCover X fX g, isCycleCover_glue X hfX hg,
          (noPureCycles_glue_iff X fX g).mpr ⟨hnfX, hng⟩,
          by rw [inNone_glue_card, hcfX, hcg]; omega⟩
      left_inv := fun ⟨f, _, hn, _⟩ ↦ Subtype.ext <| glue_restrictSub_eq f _ fun s s' hfs ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact inv_reaches_vertex f _ (termOf_inNone f hn i₀) s s' hfs
      right_inv := fun ⟨⟨X, hi₀, hlt⟩, ⟨fX, hfX, hnfX, hcfX⟩, ⟨g, hg, hng, hcg⟩⟩ ↦ by
        let h := glueCover X fX g
        have hnh : NoPureCycles h := (noPureCycles_glue_iff X fX g).mpr ⟨hnfX, hng⟩
        have hterm_in : ∀ s ∈ X, termOf h hnh s ∈ X := fun s hs ↦ by
          have hst := some_termOf h hnh s
          rw [show s = (⟨s, hs⟩ : X).1 from rfl, stepOpt_glue_in] at hst
          rcases Option.map_eq_some_iff.mp hst with ⟨y, _, hy⟩; exact hy ▸ y.2
        have hr₀_inX := hterm_in i₀ hi₀
        let X' : Finset S := Finset.univ.filter fun s : S ↦
          ∃ k : ℕ, (stepOpt h)^[k] (some s) = some (termOf h hnh i₀)
        have hX_eq : X' = X := by
          ext s; simp only [X', Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hsX ↦ ?_⟩
          · by_contra hs_not
            rw [show s = (⟨s, hs_not⟩ : {a : S // a ∉ X}).1 from rfl, stepOpt_glue_out] at hk
            rcases Option.map_eq_some_iff.mp hk with ⟨z, _, hz⟩; exact z.2 (hz ▸ hr₀_inX)
          · have hmem_in : ∀ u (hu : u ∈ X), (⟨termOf h hnh u, hterm_in u hu⟩ : X) ∈ inNone fX :=
              fun u hu ↦ by
                have ht := mem_inNone.mp (termOf_inNone h hnh u)
                rw [mem_inNone]
                simpa [h, glueCover, hterm_in u hu] using ht
            have heq : termOf h hnh s = termOf h hnh i₀ := congrArg Subtype.val
              (Finset.card_le_one.mp (le_of_eq hcfX) _ (hmem_in s hsX) _ (hmem_in i₀ hi₀))
            exact ⟨stepsToNone h hnh s - 1, heq ▸ some_termOf h hnh s⟩
        have hinv_X' : ∀ a a', h a = some a' → (a ∈ X' ↔ a' ∈ X') := fun a a' ha ↦ by
          simp only [X', Finset.mem_filter, Finset.mem_univ, true_and]
          exact inv_reaches_vertex h _ (termOf_inNone h hnh i₀) a a' ha
        have hsub : ∀ {X₁ X₂ : {X : Finset S // i₀ ∈ X ∧ X.card < Fintype.card S}}
            (hX : X₁.1 = X₂.1) {f₁ f₂ g₁ g₂},
            (∀ x₁ x₂, x₁.1 = x₂.1 →
              Option.map Subtype.val (f₁.1 x₁) = Option.map Subtype.val (f₂.1 x₂)) →
            (∀ z₁ z₂, z₁.1 = z₂.1 →
              Option.map Subtype.val (g₁.1 z₁) = Option.map Subtype.val (g₂.1 z₂)) →
            (⟨X₁, (f₁, g₁)⟩ :
              Σ X : {X : Finset S // i₀ ∈ X ∧ X.card < Fintype.card S},
                {fX : X.1 → Option X.1 //
                  IsCycleCover fX ∧ NoPureCycles fX ∧ (inNone fX).card = 1} ×
                {g : {s : S // s ∉ X.1} → Option {s : S // s ∉ X.1} //
                  IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1}) =
              ⟨X₂, (f₂, g₂)⟩ := by
          rintro ⟨X₁, _⟩ ⟨X₂, _⟩ hX f₁ f₂ g₁ g₂ hf' hg'
          dsimp only at hX; subst hX; congr 1
          exact Prod.ext
            (Subtype.ext (funext fun x ↦ Option.map_injective Subtype.val_injective (hf' x x rfl)))
            (Subtype.ext (funext fun z ↦ Option.map_injective Subtype.val_injective (hg' z z rfl)))
        refine hsub hX_eq (fun x₁ x₂ hx ↦ ?_) (fun z₁ z₂ hz ↦ ?_)
        · rw [map_val_restrictSub_eq h _ hinv_X', hx]; simp [h, glueCover, x₂.2]
        · rw [map_val_restrictSub_eq h _ (fun a a' ha ↦ not_congr (hinv_X' a a' ha)), hz]
          simp [h, glueCover, z₂.2] }

/-- Splitting a pure-cycle-free pivot cycle cover along the unique pivot component of `i₀`. -/
theorem sum_cycleCover_eq_split {S : Type*} [Fintype S] [DecidableEq S]
    (M : Matrix (Option S) (Option S) ℝ) (i₀ : S) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∑ f ∈ Finset.univ.filter (fun f : S → Option S ↦
        IsCycleCover f ∧ NoPureCycles f ∧ (inNone f).card = ℓ), cycleCoverWeight M f =
      ∑ X ∈ Finset.univ.filter (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S),
        (∑ fX ∈ Finset.univ.filter (fun fX : X → Option X ↦
            IsCycleCover fX ∧ NoPureCycles fX ∧ (inNone fX).card = 1),
          cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) fX) *
        (∑ g ∈ Finset.univ.filter (fun g : {s : S // s ∉ X} → Option {s : S // s ∉ X} ↦
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
          cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g) := by
  classical
  let eqv := splitCoverEquiv i₀ hℓ
  rw [sum_filter_eq_sum_subtype, Fintype.sum_equiv eqv
    (fun f ↦ cycleCoverWeight M f.1)
    (fun q ↦ cycleCoverWeight M (glueCover q.1.1 q.2.1.1 q.2.2.1))
    (fun f ↦ (congrArg Subtype.val (eqv.left_inv f)).symm ▸ rfl),
    Fintype.sum_sigma, sum_filter_eq_sum_subtype
      (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S)]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hwg : ∀ fX : {fX : X.1 → Option X.1 //
      IsCycleCover fX ∧ NoPureCycles fX ∧ (inNone fX).card = 1},
      ∀ g : {g : {s : S // s ∉ X.1} → Option {s : S // s ∉ X.1} //
        IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1},
      cycleCoverWeight M (glueCover X.1 fX.1 g.1) =
        cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) fX.1 *
        cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g.1 :=
    fun fX g ↦ cycleCoverWeight_glue M X.1 fX.1 g.1
  simp_rw [hwg, ← Finset.sum_mul_sum]
  rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype]

private def reachesSet {α : Type*} (h : α → Option α) (R : Finset α) (a : α) : Prop :=
  ¬ reachesNone h a ∨ ∃ k : ℕ, ∃ r ∈ R, (stepOpt h)^[k] (some a) = some r

private lemma inv_reachesSet {α : Type*} [Fintype α]
    (h : α → Option α) (T : Finset α) (hT : T ⊆ inNone h)
    (a a' : α) (ha : h a = some a') : reachesSet h T a ↔ reachesSet h T a' := by
  have hreach : reachesNone h a ↔ reachesNone h a' := by
    simp only [reachesNone_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ match j with
      | 0 => by simp at hj
      | j' + 1 => ⟨j', by rwa [Function.iterate_succ_apply, stepOpt_some, ha] at hj⟩,
     fun ⟨j, hj⟩ ↦ ⟨j + 1, by rw [Function.iterate_succ_apply, stepOpt_some, ha, hj]⟩⟩
  refine or_congr (not_congr hreach)
    ⟨fun ⟨j, r, hr, hj⟩ ↦ match j with
      | 0 => by rw [mem_inNone.mp (hT (Option.some.inj hj ▸ hr))] at ha; contradiction
      | j' + 1 => ⟨j', r, hr, by rwa [Function.iterate_succ_apply, stepOpt_some, ha] at hj⟩,
     fun ⟨j, r, hr, hj⟩ ↦ ⟨j + 1, r, hr, by rw [Function.iterate_succ_apply, stepOpt_some, ha, hj]⟩⟩

private lemma inNone_restrictSub_reachesSet {α : Type*} [Fintype α] [DecidableEq α]
    (h : α → Option α) (T : Finset α) (hT : T ⊆ inNone h)
    [DecidablePred (reachesSet h T)] :
    let Y := Finset.univ.filter (reachesSet h T)
    (inNone (restrictSub h (· ∈ Y))).map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
  intro Y
  have hinv : ∀ a a', h a = some a' → (a ∈ Y ↔ a' ∈ Y) := fun a a' ha ↦ by
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    exact inv_reachesSet h T hT a a' ha
  ext a; simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Subtype.exists, mem_inNone]
  refine ⟨fun ⟨a', ha'Y, ha'_in, heq⟩ ↦ ?_, fun haT ↦ ?_⟩
  · subst heq
    have h0 : h a' = none := (restrictSub_eq_none_iff h (· ∈ Y) hinv ⟨a', ha'Y⟩).mp ha'_in
    rcases (Finset.mem_filter.mp ha'Y).2 with hnot | ⟨j, r, hr, hj⟩
    · exact absurd ((reachesNone_iff _ _).mpr
        ⟨1, by rw [Function.iterate_one, stepOpt_some, h0]⟩) hnot
    · cases j with
      | zero => exact Option.some.inj hj ▸ hr
      | succ j' =>
        rw [Function.iterate_succ_apply, stepOpt_some, h0, stepOpt_iter_none] at hj; contradiction
  · have haY : a ∈ Y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨0, a, haT, rfl⟩⟩
    exact ⟨a, haY, (restrictSub_eq_none_iff h (· ∈ Y) hinv ⟨a, haY⟩).mpr (mem_inNone.mp (hT haT)),
      rfl⟩

private lemma glue_reachesSet_eq {α : Type*} [Fintype α] [DecidableEq α] (Y : Finset α)
    (f : Y → Option Y) (g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y}) (hng : NoPureCycles g)
    [DecidablePred
      (reachesSet (glueCover Y f g) ((inNone f).map ⟨Subtype.val, Subtype.val_injective⟩))] :
    Finset.univ.filter
      (reachesSet (glueCover Y f g) ((inNone f).map ⟨Subtype.val, Subtype.val_injective⟩)) = Y := by
  classical
  let h := glueCover Y f g
  let T : Finset α := (inNone f).map ⟨Subtype.val, Subtype.val_injective⟩
  ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, reachesSet]
  refine ⟨fun ha_reach ↦ ?_, fun haY ↦ ?_⟩
  · by_contra ha_not
    rcases ha_reach with hnot | ⟨j, r, hr, hj⟩
    · obtain ⟨j, hj⟩ := (reachesNone_iff _ _).mp ((noPureCycles_iff _).mp hng ⟨a, ha_not⟩)
      have hst := stepOpt_glue_out Y f g j ⟨a, ha_not⟩; rw [hj] at hst
      exact hnot ((reachesNone_iff _ _).mpr ⟨j, hst⟩)
    · rw [show a = (⟨a, ha_not⟩ : {x // x ∉ Y}).1 from rfl, stepOpt_glue_out] at hj
      rcases Option.map_eq_some_iff.mp hj with ⟨z, _, hz⟩
      rcases Finset.mem_map.mp hr with ⟨y, _, hy⟩
      exact z.2 (hz.trans hy.symm ▸ y.2)
  · by_cases hnr : reachesNone f ⟨a, haY⟩
    · right
      have hnr' : ∃ k : ℕ, (stepOpt f)^[k] (some ⟨a, haY⟩) = none :=
        (reachesNone_iff _ _).mp hnr
      let j₀ := Nat.find hnr'
      have hj₀_spec : (stepOpt f)^[j₀] (some ⟨a, haY⟩) = none := Nat.find_spec hnr'
      have hj₀_pos : 0 < j₀ := Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, Function.iterate_zero_apply] at hj₀_spec; contradiction
      rcases Option.ne_none_iff_exists'.mp
        (Nat.find_min hnr' (Nat.sub_lt hj₀_pos one_pos)) with ⟨r, hr⟩
      have hr_in : r ∈ inNone f := by
        rw [mem_inNone, ← stepOpt_some f r]
        rw [← hr, ← Function.iterate_succ_apply' (stepOpt f) (j₀ - 1) (some ⟨a, haY⟩),
          Nat.succ_eq_add_one, Nat.sub_add_cancel hj₀_pos]; exact hj₀_spec
      exact ⟨j₀ - 1, r.1, Finset.mem_map.mpr ⟨r, hr_in, rfl⟩, by
        rw [show a = (⟨a, haY⟩ : Y).1 from rfl, stepOpt_glue_in, hr, Option.map_some]⟩
    · left; intro hja
      obtain ⟨j, hj⟩ := (reachesNone_iff _ _).mp hja
      rw [show a = (⟨a, haY⟩ : Y).1 from rfl, stepOpt_glue_in] at hj
      exact hnr ((reachesNone_iff _ _).mpr ⟨j, by simpa using hj⟩)

private noncomputable def glueCoverEquiv {α : Type*} [Fintype α] [DecidableEq α] (m k : ℕ) :
    (Σ Y : Finset α,
      {f : Y → Option Y // IsCycleCover f ∧ (inNone f).card = m} ×
      {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} //
        IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k}) ≃
    Σ h : {h : α → Option α // IsCycleCover h ∧ (inNone h).card = m + k},
      {T : Finset α // T ∈ (inNone h.1).powersetCard m} := by
  classical
  exact
    { toFun := fun ⟨Y, ⟨f, hf, hcf⟩, ⟨g, hg, _, hcg⟩⟩ ↦
        let h := glueCover Y f g
        let T : Finset α := (inNone f).map ⟨Subtype.val, Subtype.val_injective⟩
        ⟨⟨h, isCycleCover_glue Y hf hg, by rw [inNone_glue_card, hcf, hcg]⟩,
          ⟨T, Finset.mem_powersetCard.mpr ⟨fun a ha ↦ by
            rw [inNone_glue_eq, Finset.mem_disjUnion]; exact Or.inl ha,
            by rw [Finset.card_map, hcf]⟩⟩⟩
      invFun := fun ⟨⟨h, hh, hch⟩, ⟨T, hT⟩⟩ ↦
        have hT_sub : T ⊆ inNone h := (Finset.mem_powersetCard.mp hT).1
        have hT_card : T.card = m := (Finset.mem_powersetCard.mp hT).2
        let Y : Finset α := Finset.univ.filter (reachesSet h T)
        have hinv : ∀ a a', h a = some a' → (a ∈ Y ↔ a' ∈ Y) := fun a a' ha ↦ by
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
          exact inv_reachesSet h T hT_sub a a' ha
        let f := restrictSub h (· ∈ Y); let g := restrictSub h (· ∉ Y)
        have hf_card : (inNone f).card = m := by
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩,
            inNone_restrictSub_reachesSet h T hT_sub, hT_card]
        have hg_card : (inNone g).card = k := by
          have hc_eq := inNone_glue_card Y f g
          rw [glue_restrictSub_eq h Y hinv, hch, hf_card] at hc_eq; omega
        have hg_np : NoPureCycles g := (noPureCycles_iff _).mpr fun z ↦ by
          rw [reachesNone_restrictSub_iff h _ (fun a a' ha ↦ not_congr (hinv a a' ha)) z]
          by_contra hnr
          exact (by simpa [Y] using z.2 : ¬ reachesSet h T z.1) (Or.inl hnr)
        ⟨Y, ⟨f, isCycleCover_restrictSub hh _, hf_card⟩,
          ⟨g, isCycleCover_restrictSub hh _, hg_np, hg_card⟩⟩
      left_inv := fun ⟨Y, ⟨f, hf, hcf⟩, ⟨g, hg, hng, hcg⟩⟩ ↦ by
        let h := glueCover Y f g
        let T : Finset α := (inNone f).map ⟨Subtype.val, Subtype.val_injective⟩
        have hT_sub : T ⊆ inNone h := fun a ha ↦ by
          rw [inNone_glue_eq, Finset.mem_disjUnion]; exact Or.inl ha
        let Y' : Finset α := Finset.univ.filter (reachesSet h T)
        have hY_eq : Y' = Y := glue_reachesSet_eq Y f g hng
        have hinv_Y' : ∀ a a', h a = some a' → (a ∈ Y' ↔ a' ∈ Y') := fun a a' ha ↦ by
          simp only [Y', Finset.mem_filter, Finset.mem_univ, true_and]
          exact inv_reachesSet h T hT_sub a a' ha
        have hsub : ∀ {Y₁ Y₂ : Finset α} (hY : Y₁ = Y₂) {f₁ f₂ g₁ g₂},
            (∀ y₁ y₂, y₁.1 = y₂.1 →
              Option.map Subtype.val (f₁.1 y₁) = Option.map Subtype.val (f₂.1 y₂)) →
            (∀ z₁ z₂, z₁.1 = z₂.1 →
              Option.map Subtype.val (g₁.1 z₁) = Option.map Subtype.val (g₂.1 z₂)) →
            (⟨Y₁, (f₁, g₁)⟩ :
              Σ Y : Finset α,
                {f : Y → Option Y // IsCycleCover f ∧ (inNone f).card = m} ×
                {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} //
                  IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k}) =
              ⟨Y₂, (f₂, g₂)⟩ := by
          intro Y₁ Y₂ hY f₁ f₂ g₁ g₂ hf' hg'; subst hY; congr 1
          exact Prod.ext
            (Subtype.ext (funext fun y ↦ Option.map_injective Subtype.val_injective (hf' y y rfl)))
            (Subtype.ext (funext fun z ↦ Option.map_injective Subtype.val_injective (hg' z z rfl)))
        refine hsub hY_eq (fun y₁ y₂ hy ↦ ?_) (fun z₁ z₂ hz ↦ ?_)
        · rw [map_val_restrictSub_eq h _ hinv_Y', hy]; simp [h, glueCover, y₂.2]
        · rw [map_val_restrictSub_eq h _ (fun a a' ha ↦ not_congr (hinv_Y' a a' ha)), hz]
          simp [h, glueCover, z₂.2]
      right_inv := fun ⟨⟨h, hh, hch⟩, ⟨T, hT⟩⟩ ↦ by
        have hT_sub : T ⊆ inNone h := (Finset.mem_powersetCard.mp hT).1
        let Y : Finset α := Finset.univ.filter (reachesSet h T)
        have hinv : ∀ a a', h a = some a' → (a ∈ Y ↔ a' ∈ Y) := fun a a' ha ↦ by
          simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
          exact inv_reachesSet h T hT_sub a a' ha
        have hh_eq := glue_restrictSub_eq h Y hinv
        have hT_eq := inNone_restrictSub_reachesSet h T hT_sub
        have hR_ext : ∀ {h₁ h₂ : {h : α → Option α // IsCycleCover h ∧ (inNone h).card = m + k}}
            (hh' : h₁.1 = h₂.1) {T₁ : {T // T ∈ (inNone h₁.1).powersetCard m}}
            {T₂ : {T // T ∈ (inNone h₂.1).powersetCard m}}, T₁.1 = T₂.1 →
            (⟨h₁, T₁⟩ :
              Σ h : {h : α → Option α // IsCycleCover h ∧ (inNone h).card = m + k},
                {T : Finset α // T ∈ (inNone h.1).powersetCard m}) = ⟨h₂, T₂⟩ := by
          rintro ⟨h₁, _⟩ ⟨h₂, _⟩ hh' T₁ T₂ hTT; dsimp only at hh'; subst hh'
          exact congrArg (Sigma.mk _) (Subtype.ext hTT)
        exact hR_ext hh_eq hT_eq }

/-- Binomial gluing identity combining arbitrary cycle covers on `Y` with pure-cycle-free covers
on `Yᶜ`. -/
theorem sum_cycleCover_glue {α : Type*} [Fintype α] [DecidableEq α]
    (N : Matrix (Option α) (Option α) ℝ) (m k : ℕ) :
    ∑ Y : Finset α,
      (∑ f ∈ Finset.univ.filter (fun f : Y → Option Y ↦
          IsCycleCover f ∧ (inNone f).card = m),
        cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f) *
      (∑ g ∈ Finset.univ.filter (fun g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} ↦
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k),
        cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g) =
    (Nat.choose (m + k) m : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : α → Option α ↦
          IsCycleCover h ∧ (inNone h).card = m + k), cycleCoverWeight N h := by
  classical
  let eqv := glueCoverEquiv (α := α) m k
  have hlhs : ∑ Y : Finset α,
      (∑ f ∈ Finset.univ.filter (fun f : Y → Option Y ↦
          IsCycleCover f ∧ (inNone f).card = m),
        cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f) *
      (∑ g ∈ Finset.univ.filter (fun g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} ↦
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k),
        cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g) =
      ∑ p : Σ Y : Finset α,
          {f : Y → Option Y // IsCycleCover f ∧ (inNone f).card = m} ×
          {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} //
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k},
        cycleCoverWeight N (glueCover p.1 p.2.1.1 p.2.2.1) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [Fintype.sum_prod_type]
    have hwg : ∀ f : {f : Y → Option Y // IsCycleCover f ∧ (inNone f).card = m},
        ∀ g : {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} //
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k},
        cycleCoverWeight N (glueCover Y f.1 g.1) =
          cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f.1 *
          cycleCoverWeight (N.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g.1 :=
      fun f g ↦ cycleCoverWeight_glue N Y f.1 g.1
    simp_rw [hwg, ← Finset.sum_mul_sum]
    rw [sum_filter_eq_sum_subtype, sum_filter_eq_sum_subtype]
  have hrhs : (∑ p : Σ Y : Finset α,
          {f : Y → Option Y // IsCycleCover f ∧ (inNone f).card = m} ×
          {g : {a : α // a ∉ Y} → Option {a : α // a ∉ Y} //
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k},
        cycleCoverWeight N (glueCover p.1 p.2.1.1 p.2.2.1)) =
      (Nat.choose (m + k) m : ℝ) *
      ∑ h ∈ Finset.univ.filter (fun h : α → Option α ↦
          IsCycleCover h ∧ (inNone h).card = m + k), cycleCoverWeight N h := by
    rw [Fintype.sum_equiv eqv
      (fun p ↦ cycleCoverWeight N (glueCover p.1 p.2.1.1 p.2.2.1))
      (fun q ↦ cycleCoverWeight N q.1.1) (fun _ ↦ rfl), Fintype.sum_sigma]
    have hconst : ∀ h : {h : α → Option α // IsCycleCover h ∧ (inNone h).card = m + k},
        (∑ _T : {T : Finset α // T ∈ (inNone h.1).powersetCard m}, cycleCoverWeight N h.1) =
        (Nat.choose (m + k) m : ℝ) * cycleCoverWeight N h.1 := fun h ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
        h.2.2, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
    rw [sum_filter_eq_sum_subtype]
  exact hlhs.trans hrhs

end CycleCoverAlgebra

end Papers.arxiv_2509_08121
