/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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

public import Papers.arxiv_2506_21483.Equations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Equivalences of Batch Distillation DAE Formulations

Equivalences connecting the basic conservative DAE system (`SolvesBasic`), the modified basic
system (`SolvesModBasic`), the intermediary unperturbed index-reduced system (`SolvesUnpert`), and
the traditional vapor-summation system (`SolvesAlternative`). See
`Papers/arxiv_2506_21483/EquivalencesCounterexamples.lean` for the smooth `C^2`, `Q > 0`
counterexamples separating the unguarded forward implication `SolvesModBasic → SolvesAlternative`.

## Main declarations

* `Papers.arxiv_2506_21483.sum_origCompVal_eq_totMoleVal`: component sum of conservative stage
  mole balances equals the total stage mole balance RHS.
* `Papers.arxiv_2506_21483.ysum_of_solvesModBasic`: automatic vapor mole fraction summation along
  solutions of `SolvesModBasic` with nonvanishing `ε`, `n^j`, and `V^j`.
* `Papers.arxiv_2506_21483.solvesModBasic_to_solvesBasic`,
  `Papers.arxiv_2506_21483.solvesBasic_to_solvesModBasic`,
  `Papers.arxiv_2506_21483.solvesModBasic_iff_solvesBasic`: equivalence between the modified basic
  system and the basic conservative system under `ε(t) ≠ 0`, `n^j(t) ≠ 0`, `V^j(t) ≠ 0`.
* `Papers.arxiv_2506_21483.solvesModBasic_to_solvesUnpert`,
  `Papers.arxiv_2506_21483.solvesUnpert_to_solvesModBasic`,
  `Papers.arxiv_2506_21483.solvesModBasic_iff_solvesUnpert`,
  `Papers.arxiv_2506_21483.vaporSum_mul_of_solvesUnpert`: equivalence between `SolvesModBasic`
  and `SolvesUnpert` (`δ = 0`) under `n^j(t) ≠ 0`, and modified vapor summation laws.
* `Papers.arxiv_2506_21483.solvesModBasic_to_solvesAlternative`,
  `Papers.arxiv_2506_21483.solvesAlternative_to_solvesModBasic`,
  `Papers.arxiv_2506_21483.solvesModBasic_iff_solvesAlternative`: equivalence with the
  traditional vapor-summation system `SolvesAlternative` requiring `ε(t) ≠ 0` and `V^j(t) ≠ 0` in
  addition to `n^j(t) ≠ 0` and `∑ ∂_T fvle ≠ 0`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.2 (`(372)-(374)`),
  Section 2.3 (`sec:index-reduction`), Appendix A.2 (`(1221)-(1275)`), and Appendix A.3
  (`prop:equivalence-of-basic-and-modified-basic-system`,
  `prop:equivalence-of-modified-basic-and-unperturbed-system`,
  `prop:equivalence-of-modified-basic-and-alternative-system`).

## Formalization notes

* `prop:equivalence-of-modified-basic-and-alternative-system`: forward implication
  (`SolvesModBasic → SolvesAlternative`) additionally requires `ctrl.eps t ≠ 0` and `traj.V j t ≠ 0`
  along with differentiability of `ctrl.P` and `traj.T` on `I` (counterexamples in
  `EquivalencesCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2506_21483

open BigOperators

/-! ### 1. Differentiation and Balance Summation Helpers -/

section Helpers

private lemma hasDerivWithinAt_sum_eq_zero {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {I : Set ℝ} {t : ℝ} (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hderiv : ∀ i, HasDerivWithinAt (f i) (f' i) I t)
    (hconst : ∀ s ∈ I, (∑ i : ι, f i s) = 1) :
    (∑ i : ι, f' i) = 0 := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i : ι, f i s) (∑ i : ι, f' i) I t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ hderiv i
  have hzero : HasDerivWithinAt (fun s ↦ ∑ i : ι, f i s) 0 I t :=
    (hasDerivWithinAt_const t I 1).congr hconst (hconst t ht)
  exact hI.eq_deriv I hsum hzero

private lemma sum_fin_split_last {C : ℕ} (hC : 1 ≤ C) (f : Fin C → ℝ) :
    (∑ k : Fin C, f k) =
      (∑ k : Fin (C - 1), f ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩) +
        f ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
  rw [Fin.sum_univ_castSucc]
  congr 1

/-- Component sum of conservative stage mole balance right-hand sides equals the total mole
balance right-hand side (`app:simple-equivalences`). -/
lemma sum_origCompVal_eq_totMoleVal {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ) {j : Fin S}
    (hx : ∀ k, (∑ i : Fin C, x k i) = 1) (hy : ∀ k, (∑ i : Fin C, y k i) = 1) :
    (∑ i : Fin C, origCompVal eps L V x y j i) = totMoleVal eps L V j := by
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj]
    simp_rw [origCompVal_pot hS, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy,
      totMoleVal_pot hS]
    ring
  · by_cases hjS : j.val + 1 < S
    · simp_rw [origCompVal_mid hjpos hjS, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx, hy, totMoleVal_mid hjpos hjS]
      ring
    · have hj : j = ⟨S - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      rw [hj]
      simp_rw [origCompVal_head hS, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hx, hy, totMoleVal_head hS]
      ring

private lemma sum_compNumVal_zero_pot {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (hx0 : (∑ i : Fin C, x ⟨0, by omega⟩ i) = 1)
    (hx1 : (∑ i : Fin C, x ⟨1, by omega⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y 0 ⟨0, by omega⟩ i) =
      -V ⟨0, by omega⟩ * ((∑ i : Fin C, y ⟨0, by omega⟩ i) - 1) := by
  rw [sum_compNumVal_pot hS eps L V x y 0 hx0 hx1]
  simp

private lemma sum_compNumVal_zero_mid {S C : ℕ} {j : Fin S} (hj0 : 0 < j.val)
    (hjS : j.val + 1 < S) (eps : ℝ) (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ)
    (x y : Fin S → Fin C → ℝ)
    (hxj : (∑ i : Fin C, x j i) = 1) (hx1 : (∑ i : Fin C, x ⟨j.val + 1, hjS⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y 0 j i) =
      -V j * ((∑ i : Fin C, y j i) - 1) +
        V ⟨j.val - 1, by have := j.isLt; omega⟩ *
          ((∑ i : Fin C, y ⟨j.val - 1, by have := j.isLt; omega⟩ i) - 1) := by
  rw [sum_compNumVal_mid hj0 hjS eps L V x y 0 hxj hx1]
  simp

private lemma sum_compNumVal_zero_head {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (hxS : (∑ i : Fin C, x ⟨S - 1, by omega⟩ i) = 1) :
    (∑ i : Fin C, compNumVal eps L V x y 0 ⟨S - 1, by omega⟩ i) =
      -eps * V ⟨S - 1, by omega⟩ * ((∑ i : Fin C, y ⟨S - 1, by omega⟩ i) - 1) +
        V ⟨S - 2, by omega⟩ * ((∑ i : Fin C, y ⟨S - 2, by omega⟩ i) - 1) := by
  rw [sum_compNumVal_head hS eps L V x y 0 hxS]
  simp

private lemma vaporSum_mul_of_sum_compNumVal_zero {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (hx : ∀ j, (∑ i : Fin C, x j i) = 1)
    (hsum : ∀ j, (∑ i : Fin C, compNumVal eps L V x y 0 j i) = 0) :
    (∀ k (hk : k + 1 < S),
      V ⟨k, by omega⟩ * ((∑ i : Fin C, y ⟨k, by omega⟩ i) - 1) = 0) ∧
    eps * V ⟨S - 1, by omega⟩ * ((∑ i : Fin C, y ⟨S - 1, by omega⟩ i) - 1) = 0 := by
  have hlower : ∀ k (hk : k + 1 < S),
      V ⟨k, by omega⟩ * ((∑ i : Fin C, y ⟨k, by omega⟩ i) - 1) = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hz := hsum ⟨0, by omega⟩
      rw [sum_compNumVal_zero_pot hS eps L V x y (hx _) (hx _)] at hz
      linarith
    | succ m ih =>
      intro hm
      have hz := hsum ⟨m + 1, by omega⟩
      rw [sum_compNumVal_zero_mid (Nat.succ_pos m) hm eps L V x y (hx _) (hx _)] at hz
      have hsub : (⟨(m + 1) - 1, by omega⟩ : Fin S) = ⟨m, by omega⟩ := Fin.ext rfl
      rw [hsub, ih (by omega), add_zero] at hz
      linarith
  refine ⟨hlower, ?_⟩
  have hz := hsum ⟨S - 1, by omega⟩
  rw [sum_compNumVal_zero_head hS eps L V x y (hx _), hlower (S - 2) (by omega), add_zero] at hz
  linarith

private lemma ysum_of_stage_sum_zero {S C : ℕ} (hS : 2 ≤ S) (eps : ℝ)
    (L : Fin (S - 1) → ℝ) (V : Fin S → ℝ) (x y : Fin S → Fin C → ℝ)
    (hx : ∀ j, (∑ i : Fin C, x j i) = 1)
    (haux : ∀ j, (∑ i : Fin C, compNumVal eps L V x y 0 j i) = 0)
    (heps : eps ≠ 0) (hV : ∀ j, V j ≠ 0) :
    ∀ j, (∑ i : Fin C, y j i) = 1 := by
  obtain ⟨hlower, hhead⟩ := vaporSum_mul_of_sum_compNumVal_zero hS eps L V x y hx haux
  intro j
  by_cases hjS : j.val + 1 < S
  · have hmul := hlower j.val hjS
    have hj : (⟨j.val, by omega⟩ : Fin S) = j := Fin.ext rfl
    rw [hj] at hmul
    rcases mul_eq_zero.mp hmul with hVj | hyj
    · exact False.elim (hV j hVj)
    · linarith
  · have hj : j = ⟨S - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
    rw [hj]
    rcases mul_eq_zero.mp hhead with hepsV | hyS
    · rcases mul_eq_zero.mp hepsV with he | hVS
      · exact False.elim (heps he)
      · exact False.elim (hV ⟨S - 1, by omega⟩ hVS)
    · linarith

private lemma hasDerivWithinAt_last_x {S C : ℕ} (hC : 1 ≤ C)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ} {j : Fin S} {t : ℝ}
    (ht : t ∈ I) (hn : traj.n j t ≠ 0)
    (hxDeriv : ∀ i : Fin (C - 1),
      HasDerivWithinAt (traj.x j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩)
        (compMoleRHS ctrl traj 0 j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t) I t)
    (hxsum : ∀ s ∈ I, (∑ i : Fin C, traj.x j i s) = 1)
    (hsumZero : (∑ k : Fin C, compNumVal (ctrl.eps t) (fun r ↦ traj.L r t)
      (fun r ↦ traj.V r t) (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) 0 j k) = 0) :
    ∀ i : Fin C, HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t := by
  intro i
  by_cases hi : i.val < C - 1
  · exact hxDeriv ⟨i.val, hi⟩
  · have hilast : i = ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    rw [hilast]
    have hderivsum : HasDerivWithinAt
        (fun s ↦ 1 - ∑ k : Fin (C - 1),
          traj.x j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩ s)
        (-∑ k : Fin (C - 1),
          compMoleRHS ctrl traj 0 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩ t) I t :=
      (HasDerivWithinAt.fun_sum fun k _ ↦ hxDeriv k).const_sub 1
    have heqfun : ∀ s ∈ I,
        traj.x j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ s =
          1 - ∑ k : Fin (C - 1),
            traj.x j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩ s :=
      fun s hs ↦ (last_eq_one_sub_sum_iff hC (fun m ↦ traj.x j m s)).mpr (hxsum s hs)
    have hderiv := hderivsum.congr heqfun (heqfun t ht)
    have hfull := sum_fin_split_last hC (fun k ↦ compNumVal (ctrl.eps t) (fun r ↦ traj.L r t)
      (fun r ↦ traj.V r t) (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) 0 j k)
    have hcomp : -∑ k : Fin (C - 1),
        compNumVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
          (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) 0 j
          ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩ =
        compNumVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
          (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) 0 j
          ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ := by linarith
    have hrhs : (-∑ k : Fin (C - 1),
        compMoleRHS ctrl traj 0 j ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le C 1)⟩ t) =
        compMoleRHS ctrl traj 0 j ⟨C - 1, Nat.sub_lt hC Nat.zero_lt_one⟩ t := by
      simp_rw [compMoleRHS_def, ← Finset.sum_div, ← neg_div, hcomp]
    have _ := hn
    rwa [hrhs] at hderiv

end Helpers

/-! ### 2. Modified Basic ↔ Basic Conservative System (`app:simple-equivalences`) -/

section BasicEquivalence

variable {S C : ℕ}

/-- Vapor mole fractions along any solution of the modified basic system automatically sum to `1`
whenever `ε(t) ≠ 0`, `n^j(t) ≠ 0`, and `V^j(t) ≠ 0` for all `j` and `t ∈ I` (`eq:y-sum`,
`prop:equivalence-of-basic-and-modified-basic-system`). -/
theorem ysum_of_solvesModBasic (hS : 2 ≤ S) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hsol : SolvesModBasic laws ctrl traj I)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0) :
    ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1 := by
  intro j t ht
  have haux : ∀ k,
      (∑ i : Fin C, compNumVal (ctrl.eps t) (fun m ↦ traj.L m t) (fun m ↦ traj.V m t)
        (fun m r ↦ traj.x m r t) (fun m r ↦ traj.y m r t) 0 k i) = 0 := by
    intro k
    have hsum0 := hasDerivWithinAt_sum_eq_zero ht (hI t ht)
      (fun i ↦ hsol.xDeriv k i t ht) (fun s hs ↦ hsol.xsum k s hs)
    have hdiv : (∑ i : Fin C, compMoleRHS ctrl traj 0 k i t) =
        (∑ i : Fin C, compNumVal (ctrl.eps t) (fun m ↦ traj.L m t) (fun m ↦ traj.V m t)
          (fun m r ↦ traj.x m r t) (fun m r ↦ traj.y m r t) 0 k i) / traj.n k t := by
      simp_rw [compMoleRHS_def, ← Finset.sum_div]
    rw [hsum0] at hdiv
    exact (div_eq_zero_iff.mp hdiv.symm).resolve_right (hn k t ht)
  exact ysum_of_stage_sum_zero hS (ctrl.eps t) (fun m ↦ traj.L m t) (fun m ↦ traj.V m t)
    (fun m r ↦ traj.x m r t) (fun m r ↦ traj.y m r t) (fun k ↦ hsol.xsum k t ht)
    haux (heps t ht) (fun k ↦ hV k t ht) j

/-- Every solution of `SolvesModBasic` with nonvanishing `ε`, `n^j`, and `V^j` solves the basic
conservative system `SolvesBasic` (`prop:equivalence-of-basic-and-modified-basic-system`). -/
theorem solvesModBasic_to_solvesBasic (hS : 2 ≤ S) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hsol : SolvesModBasic laws ctrl traj I)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0) :
    SolvesBasic laws ctrl traj I where
  nxDeriv j i t ht := by
    have hmul := (hsol.nDeriv j t ht).fun_mul (hsol.xDeriv j i t ht)
    have heq :
        totMoleRHS ctrl traj j t * traj.x j i t + traj.n j t * compMoleRHS ctrl traj 0 j i t =
          origCompMoleRHS ctrl traj j i t := by
      rw [totMoleRHS_def, compMoleRHS_def, origCompMoleRHS_def, mul_div_cancel₀ _ (hn j t ht)]
      exact totMoleVal_mul_add_compNumVal_zero hS (ctrl.eps t) (fun k ↦ traj.L k t)
        (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) j i
    rwa [heq] at hmul
  HDeriv := hsol.HDeriv
  ysum := ysum_of_solvesModBasic hS hI hsol heps hn hV
  xsum := hsol.xsum
  ydef := hsol.ydef
  edef := hsol.edef
  holdup := hsol.holdup

/-- Every solution of `SolvesBasic` with nonvanishing `n^j` solves `SolvesModBasic`
(`prop:equivalence-of-basic-and-modified-basic-system`). -/
theorem solvesBasic_to_solvesModBasic (hS : 2 ≤ S)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    {I : Set ℝ} (hsol : SolvesBasic laws ctrl traj I)
    (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0) :
    SolvesModBasic laws ctrl traj I := by
  have hnDeriv : ∀ j, ∀ t ∈ I, HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t := by
    intro j t ht
    have hsum : HasDerivWithinAt (fun s ↦ ∑ i : Fin C, traj.n j s * traj.x j i s)
        (∑ i : Fin C, origCompMoleRHS ctrl traj j i t) I t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ hsol.nxDeriv j i t ht
    have heq : ∀ s ∈ I, traj.n j s = ∑ i : Fin C, traj.n j s * traj.x j i s := fun s hs ↦ by
      rw [← Finset.mul_sum, hsol.xsum j s hs, mul_one]
    have hcon := hsum.congr heq (heq t ht)
    have hrhs : (∑ i : Fin C, origCompMoleRHS ctrl traj j i t) = totMoleRHS ctrl traj j t := by
      simp_rw [origCompMoleRHS_def, totMoleRHS_def]
      exact sum_origCompVal_eq_totMoleVal hS (ctrl.eps t) (fun m ↦ traj.L m t)
        (fun m ↦ traj.V m t) (fun m r ↦ traj.x m r t) (fun m r ↦ traj.y m r t)
        (fun m ↦ hsol.xsum m t ht) (fun m ↦ hsol.ysum m t ht)
    rwa [hrhs] at hcon
  exact
    { nDeriv := hnDeriv
      xDeriv := fun j i t ht ↦ by
        have hdiv := (hsol.nxDeriv j i t ht).fun_div (hnDeriv j t ht) (hn j t ht)
        have hcon : ∀ s ∈ I, traj.x j i s = (traj.n j s * traj.x j i s) / traj.n j s :=
          fun s hs ↦ (mul_div_cancel_left₀ _ (hn j s hs)).symm
        have hcon' := hdiv.congr hcon (hcon t ht)
        have hrhs : (origCompMoleRHS ctrl traj j i t * traj.n j t -
            (traj.n j t * traj.x j i t) * totMoleRHS ctrl traj j t) / traj.n j t ^ 2 =
            compMoleRHS ctrl traj 0 j i t := by
          rw [origCompMoleRHS_def, totMoleRHS_def, compMoleRHS_def]
          rw [← totMoleVal_mul_add_compNumVal_zero hS (ctrl.eps t) (fun k ↦ traj.L k t)
            (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) j i]
          have hnz : traj.n j t ≠ 0 := hn j t ht
          field_simp
          ring
        rwa [hrhs] at hcon'
      HDeriv := hsol.HDeriv
      xsum := hsol.xsum
      ydef := hsol.ydef
      edef := hsol.edef
      holdup := hsol.holdup }

/-- Equivalence of `SolvesModBasic` and `SolvesBasic` on intervals of uniqueness
(`prop:equivalence-of-basic-and-modified-basic-system`). -/
theorem solvesModBasic_iff_solvesBasic (hS : 2 ≤ S) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0) :
    SolvesModBasic laws ctrl traj I ↔ SolvesBasic laws ctrl traj I :=
  ⟨fun h ↦ solvesModBasic_to_solvesBasic hS hI h heps hn hV,
   fun h ↦ solvesBasic_to_solvesModBasic hS h hn⟩

end BasicEquivalence

/-! ### 3. Modified Basic ↔ Unperturbed System (`app:simple-equivalences`) -/

section UnperturbedEquivalence

variable {S C : ℕ}

/-- Every solution of `SolvesModBasic` with `n^j(t) ≠ 0` solves the intermediary unperturbed system
`SolvesUnpert` (`prop:equivalence-of-modified-basic-and-unperturbed-system`). -/
theorem solvesModBasic_to_solvesUnpert {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hsol : SolvesModBasic laws ctrl traj I) :
    SolvesUnpert laws ctrl traj I where
  nDeriv := hsol.nDeriv
  xDeriv j i t ht := hsol.xDeriv j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t ht
  HDeriv := hsol.HDeriv
  xsum := hsol.xsum
  ydef := hsol.ydef
  edef := hsol.edef
  holdup := hsol.holdup
  auxZero j t ht := by
    have hsum0 := hasDerivWithinAt_sum_eq_zero ht (hI t ht)
      (fun i ↦ hsol.xDeriv j i t ht) (fun s hs ↦ hsol.xsum j s hs)
    have haux : auxVal (ctrl.eps t) (fun k ↦ traj.L k t) (fun k ↦ traj.V k t)
        (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t) 0 (fun k ↦ traj.n k t) j =
        ∑ i : Fin C, compMoleRHS ctrl traj 0 j i t := by
      rw [auxVal_def]
      simp_rw [compMoleRHS_def, Finset.sum_div]
    rw [haux, hsum0]

/-- Along any solution of `SolvesUnpert` with `n^j(t) ≠ 0`, the modified vapor summation equations
`V^j ∑ y_i^j = V^j` (`j < S`) and `ε V^S ∑ y_i^S = ε V^S` hold (`(A.24)`, `eq:V*y-sum,2`). -/
theorem vaporSum_mul_of_solvesUnpert (hS : 2 ≤ S)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hsol : SolvesUnpert laws ctrl traj I) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0) :
    (∀ j : Fin (S - 1), ∀ t ∈ I,
      traj.V ⟨j.val, by omega⟩ t * (∑ i : Fin C, traj.y ⟨j.val, by omega⟩ i t) =
        traj.V ⟨j.val, by omega⟩ t) ∧
    (∀ t ∈ I,
      ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t * (∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) =
        ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t) := by
  have hzero : ∀ t ∈ I,
      (∀ k (hk : k + 1 < S),
        traj.V ⟨k, by omega⟩ t * ((∑ i : Fin C, traj.y ⟨k, by omega⟩ i t) - 1) = 0) ∧
      ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t *
        ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1) = 0 := by
    intro t ht
    refine vaporSum_mul_of_sum_compNumVal_zero hS (ctrl.eps t) (fun k ↦ traj.L k t)
      (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t)
      (fun k ↦ hsol.xsum k t ht) fun j ↦ ?_
    have hz := hsol.auxZero j t ht
    rw [auxVal_def, div_eq_zero_iff] at hz
    exact hz.resolve_right (hn j t ht)
  exact ⟨fun j t ht ↦ by linarith [(hzero t ht).1 j.val (by omega)],
         fun t ht ↦ by linarith [(hzero t ht).2]⟩

/-- Every solution of `SolvesUnpert` with `n^j(t) ≠ 0` solves `SolvesModBasic`
(`prop:equivalence-of-modified-basic-and-unperturbed-system`). -/
theorem solvesUnpert_to_solvesModBasic (hC : 1 ≤ C)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hsol : SolvesUnpert laws ctrl traj I) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0) :
    SolvesModBasic laws ctrl traj I where
  nDeriv := hsol.nDeriv
  xDeriv j i t ht := by
    have hz := hsol.auxZero j t ht
    rw [auxVal_def, div_eq_zero_iff] at hz
    have hsumzero := hz.resolve_right (hn j t ht)
    exact hasDerivWithinAt_last_x hC ht (hn j t ht) (fun k ↦ hsol.xDeriv j k t ht)
      (hsol.xsum j) hsumzero i
  HDeriv := hsol.HDeriv
  xsum := hsol.xsum
  ydef := hsol.ydef
  edef := hsol.edef
  holdup := hsol.holdup

/-- Equivalence of `SolvesModBasic` and `SolvesUnpert`
(`prop:equivalence-of-modified-basic-and-unperturbed-system`). Requires `hC : 1 ≤ C` for `C - 1`
indexing. -/
theorem solvesModBasic_iff_solvesUnpert (hC : 1 ≤ C) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {laws : ColumnLaws C} {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0) :
    SolvesModBasic laws ctrl traj I ↔ SolvesUnpert laws ctrl traj I :=
  ⟨fun h ↦ solvesModBasic_to_solvesUnpert hI h,
   fun h ↦ solvesUnpert_to_solvesModBasic hC h hn⟩

end UnperturbedEquivalence

/-! ### 4. Modified Basic ↔ Alternative System and Forward Counterexamples -/

section AlternativeEquivalence

variable {S C : ℕ}

private lemma sum_fvle_deriv_eq_zero {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {P : ℝ → ℝ} {T : ℝ → ℝ} {x : Fin C → ℝ → ℝ} {I : Set ℝ}
    {t P' T' : ℝ} {x' : Fin C → ℝ} (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hmem : ∀ s ∈ I, (P s, T s, fun k ↦ x k s) ∈ Ufvle)
    (hP : HasDerivWithinAt P P' I t) (hT : HasDerivWithinAt T T' I t)
    (hx : ∀ k, HasDerivWithinAt (x k) (x' k) I t)
    (hysum : ∀ s ∈ I, (∑ i : Fin C, laws.fvle i (P s) (T s) (fun k ↦ x k s)) = 1) :
    (∑ i : Fin C, partialPvle laws i (P t) (T t) (fun k ↦ x k t)) * P' +
      (∑ i : Fin C, partialTvle laws i (P t) (T t) (fun k ↦ x k t)) * T' +
      (∑ k : Fin C, (∑ i : Fin C, partialXvle laws i (P t) (T t) (fun m ↦ x m t) k) * x' k) =
      0 := by
  have hderiv : ∀ i : Fin C, HasDerivWithinAt
      (fun s ↦ laws.fvle i (P s) (T s) (fun k ↦ x k s))
      (partialPvle laws i (P t) (T t) (fun k ↦ x k t) * P' +
        partialTvle laws i (P t) (T t) (fun k ↦ x k t) * T' +
        ∑ k : Fin C, partialXvle laws i (P t) (T t) (fun m ↦ x m t) k * x' k) I t :=
    hasDerivWithinAt_fvle_comp hc1 (hmem t ht) hP hT hx
  have hsum0 := hasDerivWithinAt_sum_eq_zero ht hI hderiv hysum
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hswap : (∑ k : Fin C, ∑ i : Fin C,
      partialXvle laws i (P t) (T t) (fun m ↦ x m t) k * x' k) =
      ∑ k : Fin C, (∑ i : Fin C, partialXvle laws i (P t) (T t) (fun m ↦ x m t) k) * x' k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_mul]
  rwa [← hswap]

private lemma aebal_deriv_relation {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ} {j : Fin S} {t : ℝ}
    (ht : t ∈ I) (hI : UniqueDiffWithinAt ℝ I t)
    (hmemVle : ∀ s ∈ I, (ctrl.P s, traj.T j s, traj.xVec j s) ∈ Ufvle)
    (hmemHl : (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hn : traj.n j t ≠ 0)
    (hTvle : (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0)
    (hPdiff : DifferentiableWithinAt ℝ ctrl.P I t)
    (hTdiff : DifferentiableWithinAt ℝ (traj.T j) I t)
    (hnDeriv : HasDerivWithinAt (traj.n j) (totMoleRHS ctrl traj j t) I t)
    (hxDeriv : ∀ i, HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t)
    (hed : ∀ s ∈ I, traj.H j s = traj.n j s * laws.fhl (traj.T j s) (traj.xVec j s))
    (hysum : ∀ s ∈ I, (∑ i : Fin C, laws.fvle i (ctrl.P s) (traj.T j s) (traj.xVec j s)) = 1) :
    HasDerivWithinAt (traj.H j)
      (aebalVal laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        (derivWithin ctrl.P I t) (fun k ↦ traj.n k t) (fun k ↦ traj.L k t)
        (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t)
        (fun k ↦ traj.T k t) j + enthRHS laws ctrl traj j t) I t := by
  let xv : Fin C → ℝ := fun k ↦ traj.x j k t
  let cnum : Fin C → ℝ := fun k ↦
    compNumVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
      (fun r m ↦ traj.x r m t) (fun r m ↦ traj.y r m t) 0 j k
  let sTvle : ℝ := ∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) xv
  have hP := hPdiff.hasDerivWithinAt
  have hT := hTdiff.hasDerivWithinAt
  have hchainVle := sum_fvle_deriv_eq_zero hc1 ht hI hmemVle hP hT (fun i ↦ hxDeriv i) hysum
  have hTdot : derivWithin (traj.T j) I t =
      -((∑ i : Fin C, partialPvle laws i (ctrl.P t) (traj.T j t) xv) * derivWithin ctrl.P I t +
        ∑ k : Fin C, (∑ i : Fin C, partialXvle laws i (ctrl.P t) (traj.T j t) xv k) *
          compMoleRHS ctrl traj 0 j k t) / sTvle := by
    have h1 : sTvle * derivWithin (traj.T j) I t =
        -((∑ i : Fin C, partialPvle laws i (ctrl.P t) (traj.T j t) xv) *
            derivWithin ctrl.P I t +
          ∑ k : Fin C, (∑ i : Fin C, partialXvle laws i (ctrl.P t) (traj.T j t) xv k) *
            compMoleRHS ctrl traj 0 j k t) := by
      dsimp only [sTvle, xv]
      change (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (fun k ↦ traj.xVec j t k)) *
        derivWithin (traj.T j) I t =
        -((∑ i : Fin C, partialPvle laws i (ctrl.P t) (traj.T j t) (fun k ↦ traj.xVec j t k)) *
            derivWithin ctrl.P I t +
          ∑ k : Fin C, (∑ i : Fin C,
            partialXvle laws i (ctrl.P t) (traj.T j t) (fun m ↦ traj.xVec j t m) k) *
            compMoleRHS ctrl traj 0 j k t)
      linarith
    exact eq_div_of_mul_eq hTvle (by rw [mul_comm]; exact h1)
  have hfhl := hasDerivWithinAt_fhl_comp hc1 hmemHl hT (fun i ↦ hxDeriv i)
  have hcon : HasDerivWithinAt (traj.H j)
      (totMoleRHS ctrl traj j t * laws.fhl (traj.T j t) (fun k ↦ traj.x j k t) +
        traj.n j t * (partialThl laws (traj.T j t) (fun k ↦ traj.x j k t) *
          derivWithin (traj.T j) I t +
          ∑ k : Fin C, partialXhl laws (traj.T j t) (fun k ↦ traj.x j k t) k *
            compMoleRHS ctrl traj 0 j k t)) I t :=
    (hnDeriv.fun_mul hfhl).congr (fun s hs ↦ by rw [hed s hs, ColumnTrajectory.xVec_def])
      (by rw [hed t ht, ColumnTrajectory.xVec_def])
  have hrhs : totMoleRHS ctrl traj j t * laws.fhl (traj.T j t) xv +
      traj.n j t * (partialThl laws (traj.T j t) xv * derivWithin (traj.T j) I t +
        ∑ k : Fin C, partialXhl laws (traj.T j t) xv k * compMoleRHS ctrl traj 0 j k t) =
      aebalVal laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        (derivWithin ctrl.P I t) (fun k ↦ traj.n k t) (fun k ↦ traj.L k t)
        (fun k ↦ traj.V k t) (fun k m ↦ traj.x k m t) (fun k m ↦ traj.y k m t)
        (fun k ↦ traj.T k t) j + enthRHS laws ctrl traj j t := by
    rw [aebalVal_def, enthRHS_def, totMoleRHS_def, sub_add_cancel, hTdot]
    simp_rw [aVec_apply, bScalar_def, compMoleRHS_def]
    have hsum_k : (∑ k : Fin C, (partialXhl laws (traj.T j t) xv k -
          partialThl laws (traj.T j t) xv *
            (∑ i : Fin C, partialXvle laws i (ctrl.P t) (traj.T j t) xv k) / sTvle) *
          cnum k) =
        traj.n j t * (∑ k : Fin C, partialXhl laws (traj.T j t) xv k * (cnum k / traj.n j t)) -
          traj.n j t * partialThl laws (traj.T j t) xv *
            (∑ k : Fin C, (∑ i : Fin C, partialXvle laws i (ctrl.P t) (traj.T j t) xv k) *
              (cnum k / traj.n j t)) / sTvle := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, div_mul_eq_mul_div,
        ← Finset.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_; field_simp [hn]
      · congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [cnum]
        rw [← Finset.mul_sum]
        field_simp [hn]
    change _ = totMoleVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t) j *
      laws.fhl (traj.T j t) xv + _ + _
    rw [hsum_k]
    change totMoleVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t) j *
      laws.fhl (traj.T j t) xv + _ = _
    dsimp only [cnum]
    field_simp [hTvle, hn]
    ring
  rwa [hrhs] at hcon

/-- Forward equivalence (`prop:equivalence-of-modified-basic-and-alternative-system`): every
solution of `SolvesModBasic` with `C^1` submodels, `ctrl.P` and `traj.T` differentiable on `I`,
nonvanishing `ε`, `n^j`, `V^j`, and `∑ ∂_T fvle ≠ 0` solves `SolvesAlternative`. -/
theorem solvesModBasic_to_solvesAlternative (hS : 2 ≤ S) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hsol : SolvesModBasic laws ctrl traj I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hPdiff : ∀ t ∈ I, DifferentiableWithinAt ℝ ctrl.P I t)
    (hTdiff : ∀ j, ∀ t ∈ I, DifferentiableWithinAt ℝ (traj.T j) I t)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0)
    (hTvle : ∀ j, ∀ t ∈ I,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) :
    SolvesAlternative laws ctrl traj I := by
  have hysum := ysum_of_solvesModBasic hS hI hsol heps hn hV
  have hysumVle : ∀ j, ∀ t ∈ I,
      (∑ i : Fin C, laws.fvle i (ctrl.P t) (traj.T j t) (traj.xVec j t)) = 1 := fun j t ht ↦ by
    have hy := hysum j t ht
    simp_rw [hsol.ydef j _ t ht] at hy
    exact hy
  refine ⟨hPdiff, hsol.nDeriv,
    fun j i t ht ↦ hsol.xDeriv j ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le C 1)⟩ t ht,
    fun j t ht ↦ ?_, hsol.xsum, hsol.ydef, hsol.edef, hsol.holdup, hysumVle⟩
  have ha := aebal_deriv_relation hc1 ht (hI t ht) (hmemVle j) (hmemHl j t ht) (hn j t ht)
    (hTvle j t ht) (hPdiff t ht) (hTdiff j t ht) (hsol.nDeriv j t ht)
    (fun i ↦ hsol.xDeriv j i t ht) (hsol.edef j) (hysumVle j)
  have hdiff := (hI t ht).eq_deriv I ha (hsol.HDeriv j t ht)
  linarith

/-- Backward equivalence (`prop:equivalence-of-modified-basic-and-alternative-system`): every
solution of `SolvesAlternative` with `C^1` submodels, `traj.T` differentiable on `I`, `n^j(t) ≠ 0`,
and `∑ ∂_T fvle ≠ 0` solves `SolvesModBasic` (without requiring `ε ≠ 0` or `V^j ≠ 0`). -/
theorem solvesAlternative_to_solvesModBasic (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hsol : SolvesAlternative laws ctrl traj I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hTdiff : ∀ j, ∀ t ∈ I, DifferentiableWithinAt ℝ (traj.T j) I t)
    (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hTvle : ∀ j, ∀ t ∈ I,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) :
    SolvesModBasic laws ctrl traj I := by
  have hysum : ∀ j, ∀ t ∈ I, (∑ i : Fin C, traj.y j i t) = 1 := fun j t ht ↦ by
    simp_rw [hsol.ydef j _ t ht]; exact hsol.ysumVle j t ht
  have hxDerivAll :
      ∀ j i, ∀ t ∈ I, HasDerivWithinAt (traj.x j i) (compMoleRHS ctrl traj 0 j i t) I t := by
    intro j i t ht
    have hsumZero : (∑ k : Fin C, compNumVal (ctrl.eps t) (fun r ↦ traj.L r t)
        (fun r ↦ traj.V r t) (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) 0 j k) = 0 := by
      rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
      · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj, sum_compNumVal_zero_pot hS _ _ _ _ _ (hsol.xsum _ t ht) (hsol.xsum _ t ht),
          hysum _ t ht]; ring
      · by_cases hjS : j.val + 1 < S
        · rw [sum_compNumVal_zero_mid hjpos hjS _ _ _ _ _ (hsol.xsum _ t ht) (hsol.xsum _ t ht),
            hysum j t ht, hysum ⟨j.val - 1, _⟩ t ht]; ring
        · have hj : j = ⟨S - 1, by omega⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
          rw [hj, sum_compNumVal_zero_head hS _ _ _ _ _ (hsol.xsum _ t ht),
            hysum ⟨S - 1, _⟩ t ht, hysum ⟨S - 2, _⟩ t ht]; ring
    exact hasDerivWithinAt_last_x hC ht (hn j t ht) (fun k ↦ hsol.xDeriv j k t ht)
      (hsol.xsum j) hsumZero i
  refine ⟨hsol.nDeriv, hxDerivAll, fun j t ht ↦ ?_, hsol.xsum, hsol.ydef, hsol.edef, hsol.holdup⟩
  have ha := aebal_deriv_relation hc1 ht (hI t ht) (hmemVle j) (hmemHl j t ht) (hn j t ht)
    (hTvle j t ht) (hsol.ctrlPdiff t ht) (hTdiff j t ht) (hsol.nDeriv j t ht)
    (fun i ↦ hxDerivAll j i t ht) (hsol.edef j) (hsol.ysumVle j)
  rwa [hsol.aebal j t ht, zero_add] at ha

/-- Bidirectional equivalence between `SolvesModBasic` and `SolvesAlternative`
(`prop:equivalence-of-modified-basic-and-alternative-system`). -/
theorem solvesModBasic_iff_solvesAlternative (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold)
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hPdiff : ∀ t ∈ I, DifferentiableWithinAt ℝ ctrl.P I t)
    (hTdiff : ∀ j, ∀ t ∈ I, DifferentiableWithinAt ℝ (traj.T j) I t)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0)
    (hTvle : ∀ j, ∀ t ∈ I,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) :
    SolvesModBasic laws ctrl traj I ↔ SolvesAlternative laws ctrl traj I :=
  ⟨fun h ↦ solvesModBasic_to_solvesAlternative hS hI hc1 h hmemVle hmemHl hPdiff hTdiff
      heps hn hV hTvle,
   fun h ↦ solvesAlternative_to_solvesModBasic hS hC hI hc1 h hmemVle hmemHl hTdiff hn hTvle⟩

end AlternativeEquivalence

end Papers.arxiv_2506_21483
