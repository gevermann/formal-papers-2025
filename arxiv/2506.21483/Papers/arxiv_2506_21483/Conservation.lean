module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Werner, Jochen Schmid, Lorenz T.
   Biegler, Michael Bortz, "An equation-based batch distillation simulation to evaluate the
   effect of multiplicities in thermodynamic activity coefficients", arXiv:2506.21483v1,
   https://arxiv.org/abs/2506.21483v1, DOI: https://doi.org/10.1016/j.fluid.2025.114465. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_21483.Equations
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Apparatus Conservation Laws and Enthalpy Denominators

Apparatus molar holdup and composition balance identities, infinite-reflux conservation laws
(`ε ≡ 0`), and strict negativity of the inner-loop enthalpy denominators for batch distillation
columns under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_21483.sum_totMoleVal_eq`,
  `Papers.arxiv_2506_21483.sum_origCompVal_eq`: telescoping stage sums of the total and
  conservative component mole balance right-hand sides.
* `Papers.arxiv_2506_21483.hasDerivWithinAt_apparatusHoldup`,
  `Papers.arxiv_2506_21483.apparatusHoldup_const_of_eps_eq_zero`,
  `Papers.arxiv_2506_21483.hasDerivWithinAt_apparatusComp_num`,
  `Papers.arxiv_2506_21483.apparatusComp_const_of_eps_eq_zero`: exact apparatus holdup and
  component accumulation rates, and conservation under infinite reflux (`ε ≡ 0`).
* `Papers.arxiv_2506_21483.phaseEnthalpyDiff_eq_neg_sum_integral`,
  `Papers.arxiv_2506_21483.phaseEnthalpyDiff_lt_zero`,
  `Papers.arxiv_2506_21483.phaseEnthalpyDiff_ne_zero`: exact integral formula and strict
  negativity for the enthalpy denominators `f_{hl}(T^{j+1}, y^j) - f_{hv}(T^j, y^j)`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.1 (`sec:setting`), Section 2.3
  (`eq:comp-mole,original`), Section 2.4 (`sec:initial-value-problem`,
  `eq:inner-algo-well-defined`), and Appendix A.6 (`app:infinite-reflux-initialization`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Apparatus Holdup and Composition Conservation -/

section ApparatusConservation

private lemma sum_fin_succ_prev {m : ℕ} (g : Fin m → ℝ) :
    (∑ j : Fin (m + 1), if h : 0 < j.val then g ⟨j.val - 1, by omega⟩ else 0) =
      ∑ j : Fin m, g j := by
  rw [Fin.sum_univ_succ]
  simp

private lemma sum_fin_castSucc_next {m : ℕ} (g : Fin m → ℝ) (endVal : ℝ) :
    (∑ j : Fin (m + 1), if h : j.val < m then g ⟨j.val, h⟩ else endVal) =
      (∑ j : Fin m, g j) + endVal := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_castSucc, Fin.val_last]

/-- Sum of stage total mole balance RHS values across all stages equals `-ε V^S`
(`sec:setting`). -/
theorem sum_totMoleVal_eq {S : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) :
    (∑ j : Fin S, totMoleVal eps L V j) = -eps * V ⟨S - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hdec : ∀ j : Fin (m + 1),
      totMoleVal eps L V j =
        ((if hjS : j.val < m then L ⟨j.val, hjS⟩ else -eps * V ⟨m, Nat.lt_succ_self m⟩) -
          (if hj0 : 0 < j.val then L ⟨j.val - 1, by omega⟩ else 0)) +
          ((if hj0 : 0 < j.val then V ⟨j.val - 1, by omega⟩ else 0) -
            (if hjS : j.val < m then V ⟨j.val, by omega⟩ else 0)) := by
    intro j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0
      rw [hj, totMoleVal_pot hS]
      have hmpos : 0 < m := by omega
      simp [hmpos]
      ring
    · by_cases hjs : j.val < m
      · have hjS : j.val + 1 < m + 1 := by omega
        rw [totMoleVal_mid hjpos hjS]
        have heq1 : (⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ : Fin (m + 1 - 1)) = ⟨j.val, hjs⟩ := rfl
        have heq2 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (m + 1 - 1)) =
            ⟨j.val - 1, by omega⟩ := rfl
        have heq3 : (⟨j.val, by omega⟩ : Fin (m + 1)) = j := rfl
        simp [hjpos, hjs, heq1, heq2, heq3]
        ring
      · have hmpos : 0 < m := by omega
        have hj : j = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; dsimp only [Fin.val_mk]; have := j.isLt; omega
        have hjeq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
        have heqL : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1 - 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have heqV : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hpos_m : 0 < (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val := hmpos
        have hnotlt : ¬ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m := lt_irrefl m
        rw [hj]
        have hhead := totMoleVal_head hS eps L V
        rw [hjeq, heqL, heqV] at hhead
        rw [hhead]
        simp only [hnotlt, hpos_m, ↓reduceDIte]
        have heqL' : (⟨m - 1, by omega⟩ : Fin (m + 1 - 1)) = ⟨m - 1, by omega⟩ := rfl
        rw [heqL']
        ring
  simp_rw [hdec, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_fin_castSucc_next (fun j : Fin m ↦ L ⟨j.val, j.isLt⟩),
    sum_fin_succ_prev (fun j : Fin m ↦ L ⟨j.val, j.isLt⟩),
    sum_fin_castSucc_next (fun j : Fin m ↦ V ⟨j.val, by omega⟩) 0,
    sum_fin_succ_prev (fun j : Fin m ↦ V ⟨j.val, by omega⟩)]
  have hmlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
  rw [hmlast]
  ring

/-- Sum of conservative component mole balance RHS values across all stages equals
`-ε V^S y_i^S` (`eq:comp-mole,original`). -/
theorem sum_origCompVal_eq {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) (i : Fin C) :
    (∑ j : Fin S, origCompVal eps L V x y j i) =
      -eps * V ⟨S - 1, by omega⟩ * y ⟨S - 1, by omega⟩ i := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hdec : ∀ j : Fin (m + 1),
      origCompVal eps L V x y j i =
        ((if hjS : j.val < m then
            L ⟨j.val, hjS⟩ * x ⟨j.val + 1, by omega⟩ i
          else
            -eps * V ⟨m, Nat.lt_succ_self m⟩ * y ⟨m, Nat.lt_succ_self m⟩ i) -
          (if hj0 : 0 < j.val then L ⟨j.val - 1, by omega⟩ * x j i else 0)) +
          ((if hj0 : 0 < j.val then
              V ⟨j.val - 1, by omega⟩ * y ⟨j.val - 1, by omega⟩ i else 0) -
            (if hjS : j.val < m then V ⟨j.val, by omega⟩ * y ⟨j.val, by omega⟩ i else 0)) := by
    intro j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0
      rw [hj, origCompVal_pot hS]
      have hmpos : 0 < m := by omega
      simp [hmpos]
      ring
    · by_cases hjs : j.val < m
      · have hjS : j.val + 1 < m + 1 := by omega
        rw [origCompVal_mid hjpos hjS]
        have heq1 : (⟨j.val, Nat.lt_sub_of_add_lt hjS⟩ : Fin (m + 1 - 1)) = ⟨j.val, hjs⟩ := rfl
        have heq2 : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin (m + 1 - 1)) =
            ⟨j.val - 1, by omega⟩ := rfl
        have heq3 : (⟨j.val, by omega⟩ : Fin (m + 1)) = j := rfl
        have heq4 : (⟨j.val + 1, hjS⟩ : Fin (m + 1)) = ⟨j.val + 1, by omega⟩ := rfl
        simp [hjpos, hjs, heq1, heq2, heq3, heq4]
        ring
      · have hmpos : 0 < m := by omega
        have hj : j = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; dsimp only [Fin.val_mk]; have := j.isLt; omega
        have hjeq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
        have heqL : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1 - 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have heqV : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        have hpos_m : 0 < (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val := hmpos
        have hnotlt : ¬ (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m := lt_irrefl m
        rw [hj]
        have hhead := origCompVal_head hS eps L V x y i
        rw [hjeq, heqL, heqV] at hhead
        rw [hhead]
        simp only [hnotlt, hpos_m, ↓reduceDIte]
        have heqL' : (⟨m - 1, by omega⟩ : Fin (m + 1 - 1)) = ⟨m - 1, by omega⟩ := rfl
        rw [heqL']
        ring
  have hprevL :
      (∑ j : Fin (m + 1), if hj0 : 0 < j.val then L ⟨j.val - 1, by omega⟩ * x j i else 0) =
        ∑ j : Fin m, L ⟨j.val, j.isLt⟩ * x ⟨j.val + 1, by omega⟩ i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_irrefl, ↓reduceDIte, Fin.val_succ, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.succ_pos, ↓reduceDIte]
    have h1 : (⟨(j.val + 1) - 1, by omega⟩ : Fin (m + 1 - 1)) = ⟨j.val, j.isLt⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : j.succ = ⟨j.val + 1, by omega⟩ := rfl
    rw [h1, h2]
  simp_rw [hdec, Finset.sum_add_distrib, Finset.sum_sub_distrib, hprevL,
    sum_fin_castSucc_next (fun j : Fin m ↦ L ⟨j.val, j.isLt⟩ * x ⟨j.val + 1, by omega⟩ i),
    sum_fin_castSucc_next (fun j : Fin m ↦ V ⟨j.val, by omega⟩ * y ⟨j.val, by omega⟩ i) 0,
    sum_fin_succ_prev (fun j : Fin m ↦ V ⟨j.val, by omega⟩ * y ⟨j.val, by omega⟩ i)]
  have hmlast : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := rfl
  rw [hmlast]
  ring

private lemma constant_on_convex_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {I : Set ℝ}
    (hconv : Convex ℝ I) (huniq : UniqueDiffOn ℝ I)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    f t₁ = f t₂ := by
  have hdiff : DifferentiableOn ℝ f I := fun t ht ↦ (hderiv t ht).differentiableWithinAt
  have hfd : ∀ t ∈ I, fderivWithin ℝ f I t = 0 := by
    intro t ht
    have hf := (hderiv t ht).hasFDerivWithinAt.fderivWithin (huniq t ht)
    simpa using hf
  exact hconv.is_const_of_fderivWithin_eq_zero hdiff hfd ht₁ ht₂

/-- Along a trajectory satisfying the stage total mole balances, `apparatusHoldup` has
derivative `-ctrl.eps t * traj.V ⟨S - 1, _⟩ t` within `I`. -/
theorem hasDerivWithinAt_apparatusHoldup {S C : ℕ} (hS : 2 ≤ S)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hnDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (apparatusHoldup traj)
      (-ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t) I t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin S, traj.n j s)
      (∑ j : Fin S, totMoleRHS ctrl traj j t) I t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ hnDeriv j t ht
  have heq : (∑ j : Fin S, totMoleRHS ctrl traj j t) =
      -ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t := by
    simp_rw [totMoleRHS_def]
    exact sum_totMoleVal_eq hS (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
  have hfun : (fun s ↦ ∑ j : Fin S, traj.n j s) = apparatusHoldup traj := by
    funext s
    rw [apparatusHoldup_def]
  rwa [heq, hfun] at hsum

/-- Under infinite reflux (`ctrl.eps ≡ 0` on a convex interval `I`), `apparatusHoldup` is
constant along any trajectory satisfying the stage total mole balances. -/
theorem apparatusHoldup_const_of_eps_eq_zero {S C : ℕ} (hS : 2 ≤ S)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hconv : Convex ℝ I) (huniq : UniqueDiffOn ℝ I)
    (hnDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t)
    (heps : ∀ t ∈ I, ctrl.eps t = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    apparatusHoldup traj t₁ = apparatusHoldup traj t₂ := by
  refine constant_on_convex_of_hasDerivWithinAt_zero hconv huniq (fun t ht ↦ ?_) ht₁ ht₂
  have hd := hasDerivWithinAt_apparatusHoldup hS hnDeriv ht
  rwa [heps t ht, neg_zero, zero_mul] at hd

/-- Along a trajectory satisfying conservative component mole balances, the total apparatus
molar holdup of component `i`, `∑_j n^j x_i^j`, has derivative
`-ctrl.eps t * V^S(t) * y_i^S(t)`. -/
theorem hasDerivWithinAt_apparatusComp_num {S C : ℕ} (hS : 2 ≤ S)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hnxDeriv : ∀ j i, ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ traj.n j s * traj.x j i s)
        (origCompMoleRHS ctrl traj j i t) I t)
    (i : Fin C) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ∑ j : Fin S, traj.n j s * traj.x j i s)
      (-ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t * traj.y ⟨S - 1, by omega⟩ i t) I t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ j : Fin S, traj.n j s * traj.x j i s)
      (∑ j : Fin S, origCompMoleRHS ctrl traj j i t) I t :=
    HasDerivWithinAt.fun_sum fun j _ ↦ hnxDeriv j i t ht
  have heq : (∑ j : Fin S, origCompMoleRHS ctrl traj j i t) =
      -ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t * traj.y ⟨S - 1, by omega⟩ i t := by
    simp_rw [origCompMoleRHS_def]
    exact sum_origCompVal_eq hS (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
      (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) i
  rwa [heq] at hsum

/-- Under infinite reflux (`ctrl.eps ≡ 0` on a convex interval `I`) and nonvanishing holdups
`n^j`, the apparatus composition `apparatusComp traj` is constant along `SolvesUnpert`
solutions. -/
theorem apparatusComp_const_of_eps_eq_zero {S C : ℕ} (hS : 2 ≤ S)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hconv : Convex ℝ I) (huniq : UniqueDiffOn ℝ I)
    (hsol : SolvesUnpert laws ctrl traj I)
    (hxDerivAll : ∀ j i, ∀ t ∈ I,
      HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t)
    (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (heps : ∀ t ∈ I, ctrl.eps t = 0) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    apparatusComp traj t₁ = apparatusComp traj t₂ := by
  have hnx : ∀ j i, ∀ t ∈ I,
      HasDerivWithinAt (fun s ↦ traj.n j s * traj.x j i s)
        (origCompMoleRHS ctrl traj j i t) I t := by
    intro j i t ht
    have hmul := (hsol.nDeriv j t ht).fun_mul (hxDerivAll j i t ht)
    have heq :
        totMoleRHS ctrl traj j t * traj.x j i t + traj.n j t * compMoleRHS ctrl traj 0 j i t =
          origCompMoleRHS ctrl traj j i t := by
      rw [totMoleRHS_def, compMoleRHS_def, origCompMoleRHS_def,
        mul_div_cancel₀ _ (hn j t ht)]
      exact totMoleVal_mul_add_compNumVal_zero hS (ctrl.eps t) (fun k ↦ traj.L k t)
        (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) j i
    rwa [heq] at hmul
  have hnappEq : apparatusHoldup traj t₁ = apparatusHoldup traj t₂ :=
    apparatusHoldup_const_of_eps_eq_zero hS hconv huniq hsol.nDeriv heps ht₁ ht₂
  ext i
  rw [apparatusComp_apply, apparatusComp_apply, hnappEq]
  have hnum : (∑ j : Fin S, traj.n j t₁ * traj.x j i t₁) =
      ∑ j : Fin S, traj.n j t₂ * traj.x j i t₂ := by
    refine constant_on_convex_of_hasDerivWithinAt_zero
      (f := fun s ↦ ∑ j : Fin S, traj.n j s * traj.x j i s)
      hconv huniq (fun t ht ↦ ?_) ht₁ ht₂
    have hd := hasDerivWithinAt_apparatusComp_num hS hnx i ht
    rwa [heps t ht, neg_zero, zero_mul, zero_mul] at hd
  rw [hnum]

end ApparatusConservation

/-! ### 2. Positivity of Enthalpy Denominators (`app:infinite-reflux-initialization`) -/

section EnthalpyDenominators

/-- Exact integral formula for `f_{hl}(T^{j+1}, y^j) - f_{hv}(T^j, y^j)` when molar enthalpies
come from liquid heat capacities `c_{l,i}` and vaporization enthalpies `h_{vap,i}`
(`app:infinite-reflux-initialization`). -/
theorem phaseEnthalpyDiff_eq_neg_sum_integral {C : ℕ} {laws : ColumnLaws C}
    {hl hv hvap cl : Fin C → ℝ → ℝ} (y : Fin C → ℝ) {Tcur Tnext : ℝ}
    (hfhl : ∀ t v, laws.fhl t v = ∑ i : Fin C, v i * hl i t)
    (hfhv : ∀ t v, laws.fhv t v = ∑ i : Fin C, v i * hv i t)
    (hhv : ∀ i t, hv i t = hl i t + hvap i t)
    (hderiv : ∀ i, ∀ t ∈ Set.uIcc Tnext Tcur, HasDerivAt (hl i) (cl i t) t)
    (hcont : ∀ i, ContinuousOn (cl i) (Set.uIcc Tnext Tcur)) :
    laws.fhl Tnext y - laws.fhv Tcur y =
      -∑ i : Fin C, y i * ((∫ t in Tnext..Tcur, cl i t) + hvap i Tcur) := by
  have hint : ∀ i, ∫ t in Tnext..Tcur, cl i t = hl i Tcur - hl i Tnext := fun i ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (hderiv i) (hcont i).intervalIntegrable
  rw [hfhl Tnext y, hfhv Tcur y]
  simp_rw [hint, hhv]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Physical conditions (i)-(iv) of `app:infinite-reflux-initialization` imply strict negativity
of the inner-loop denominator `f_{hl}(T^{j+1}, y^j) - f_{hv}(T^j, y^j) < 0`
(`eq:inner-algo-well-defined`). -/
theorem phaseEnthalpyDiff_lt_zero {C : ℕ} {laws : ColumnLaws C}
    {hl hv hvap cl : Fin C → ℝ → ℝ} {y : Fin C → ℝ} {Tcur Tnext : ℝ}
    (hfhl : ∀ t v, laws.fhl t v = ∑ i : Fin C, v i * hl i t)
    (hfhv : ∀ t v, laws.fhv t v = ∑ i : Fin C, v i * hv i t)
    (hhv : ∀ i t, hv i t = hl i t + hvap i t)
    (hderiv : ∀ i, ∀ t ∈ Set.uIcc Tnext Tcur, HasDerivAt (hl i) (cl i t) t)
    (hy : y ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hT : Tnext < Tcur)
    (hcont : ∀ i, ContinuousOn (cl i) (Set.Icc Tnext Tcur))
    (hclPos : ∀ i, ∀ t ∈ Set.Icc Tnext Tcur, 0 < cl i t)
    (hhvapPos : ∀ i, 0 < hvap i Tcur) :
    laws.fhl Tnext y - laws.fhv Tcur y < 0 := by
  have hcontU : ∀ i, ContinuousOn (cl i) (Set.uIcc Tnext Tcur) := fun i ↦ by
    simpa only [Set.uIcc_of_le hT.le] using hcont i
  rw [phaseEnthalpyDiff_eq_neg_sum_integral y hfhl hfhv hhv hderiv hcontU, neg_lt_zero]
  have htermPos : ∀ i : Fin C, 0 < (∫ t in Tnext..Tcur, cl i t) + hvap i Tcur := by
    intro i
    have hintNonneg : 0 ≤ ∫ t in Tnext..Tcur, cl i t :=
      intervalIntegral.integral_nonneg hT.le fun t ht ↦ (hclPos i t ht).le
    linarith [hhvapPos i]
  obtain ⟨hy0, hsum⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hy
  have hex : ∃ i : Fin C, 0 < y i := by
    by_contra hnone
    push Not at hnone
    have h0 : ∀ i : Fin C, y i = 0 := fun i ↦ le_antisymm (hnone i) (hy0 i)
    simp_rw [h0, Finset.sum_const_zero] at hsum
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hy0 i) (htermPos i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (htermPos i₀)⟩

/-- Physical conditions (i)-(iv) of `app:infinite-reflux-initialization` imply nonvanishing of
the inner-loop denominator `f_{hl}(T^{j+1}, y^j) - f_{hv}(T^j, y^j) ≠ 0`
(`eq:inner-algo-well-defined`). -/
theorem phaseEnthalpyDiff_ne_zero {C : ℕ} {laws : ColumnLaws C}
    {hl hv hvap cl : Fin C → ℝ → ℝ} {y : Fin C → ℝ} {Tcur Tnext : ℝ}
    (hfhl : ∀ t v, laws.fhl t v = ∑ i : Fin C, v i * hl i t)
    (hfhv : ∀ t v, laws.fhv t v = ∑ i : Fin C, v i * hv i t)
    (hhv : ∀ i t, hv i t = hl i t + hvap i t)
    (hderiv : ∀ i, ∀ t ∈ Set.uIcc Tnext Tcur, HasDerivAt (hl i) (cl i t) t)
    (hy : y ∈ Set.range (fun w : Convexity.StdSimplex ℝ (Fin C) ↦ (w.weights : Fin C → ℝ)))
    (hT : Tnext < Tcur)
    (hcont : ∀ i, ContinuousOn (cl i) (Set.Icc Tnext Tcur))
    (hclPos : ∀ i, ∀ t ∈ Set.Icc Tnext Tcur, 0 < cl i t)
    (hhvapPos : ∀ i, 0 < hvap i Tcur) :
    laws.fhl Tnext y - laws.fhv Tcur y ≠ 0 :=
  (phaseEnthalpyDiff_lt_zero hfhl hfhv hhv hderiv hy hT hcont hclPos hhvapPos).ne

end EnthalpyDenominators

end Papers.arxiv_2506_21483
