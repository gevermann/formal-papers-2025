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
/- Copyright (c) 2026 The Formal Papers contributors. All rights reserved. Apache-2.0 LICENSE. -/

public import Papers.arxiv_2506_21483.AlternativeJacobianBlocks

/-!
# Alternative Index-Reduced System Regularity

Exact non-singularity characterization for the traditional vapor-summation index-reduced batch
distillation DAE system (`SolvesAlternative`), building on the Jacobian block structure in
`Papers.arxiv_2506_21483.AlternativeJacobianBlocks`.

## Main declarations

* `Papers.arxiv_2506_21483.altAlgMap_altAlgOfTraj_eq_zero`: vanishing of the algebraic residual
  map along any `SolvesAlternative` trajectory.
* `Papers.arxiv_2506_21483.regularity_of_alternative_system_at`,
  `Papers.arxiv_2506_21483.regularity_of_alternative_system`: pointwise and interval-wide
  necessary and sufficient conditions for invertibility of `D_η g(ζ(t))`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Appendix A.2 (`(1231)-(1273)`) and Appendix A.5.3
  (`prop:regularity-of-alternative-system`, eqs. `(1664)-(1686)`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators Matrix

/-! ### 1. Residual Vanishing Along Solutions -/

section AlternativeResidual

/-- Along any solution of `SolvesAlternative`, the algebraic residual map `altAlgMap` vanishes at
`altAlgOfTraj hC traj t`. -/
theorem altAlgMap_altAlgOfTraj_eq_zero {S C : ℕ} (hC : 1 ≤ C)
    {laws : ColumnLaws C} {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {I : Set ℝ}
    (hsol : SolvesAlternative laws ctrl traj I) {t : ℝ} (ht : t ∈ I) :
    altAlgMap laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t) (derivWithin ctrl.P I t)
      (fun k ↦ traj.n k t) (diffXHat traj t) (altAlgOfTraj hC traj t) = 0 := by
  ext idx
  have hx : (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) = trajXLast hC traj t := by
    ext m; rw [altAlgOfTraj_xLast, trajXLast_apply]
  cases idx with
  | vaporRev r =>
    rw [Pi.zero_apply, altAlgMap_vaporRev, hx]
    have hV : (fun m ↦ altAlgOfTraj hC traj t (.vaporRev (revFin m))) = fun m ↦ traj.V m t := by
      ext m; rw [altAlgOfTraj_vaporRev, revFin_revFin]
    have hX : assembledX (diffXHat traj t) (trajXLast hC traj t) = fun m c ↦ traj.x m c t := by
      ext m c
      have := congr_fun (assembledX_traj hC traj t m) c
      simpa [ColumnTrajectory.xVec_apply] using this
    rw [hV, hX]
    exact hsol.aebal (revFin r) t ht
  | yMole j i =>
    rw [Pi.zero_apply, altAlgMap_yMole, hx, assembledX_traj hC, altAlgOfTraj_yMole,
      altAlgOfTraj_temp, sub_eq_zero]
    exact hsol.ydef j i t ht
  | enth j =>
    rw [Pi.zero_apply, altAlgMap_enth, hx, assembledX_traj hC, altAlgOfTraj_enth,
      altAlgOfTraj_temp, sub_eq_zero]
    exact hsol.edef j t ht
  | temp j =>
    rw [Pi.zero_apply, altAlgMap_temp, hx, assembledX_traj hC, altAlgOfTraj_temp, sub_eq_zero]
    exact hsol.ysumVle j t ht
  | xLast j =>
    rw [Pi.zero_apply, altAlgMap_xLast, altAlgOfTraj_xLast, sub_eq_zero]
    obtain ⟨m, rfl⟩ : ∃ m, C = m + 1 := ⟨C - 1, (Nat.sub_add_cancel hC).symm⟩
    have hsum : (∑ i : Fin (m + 1 - 1), diffXHat traj t j i) +
        traj.x j ⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ t =
        ∑ i : Fin (m + 1), traj.x j i t := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsum]
    exact hsol.xsum j t ht
  | liquid j =>
    rw [Pi.zero_apply, altAlgMap_liquid, altAlgOfTraj_liquid, sub_eq_zero]
    exact hsol.holdup j t ht

end AlternativeResidual

/-! ### 2. Regularity Characterization of the Alternative System -/

section AlternativeRegularity

private lemma altAlgOfTraj_mem_vle {S C : ℕ} (hC : 1 ≤ C)
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    {t : ℝ} (hmem : ∀ j, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle) (k : Fin S) :
    (ctrl.P t, altAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) k) ∈ Ufvle := by
  have hx : (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) = trajXLast hC traj t := by
    ext m; rw [altAlgOfTraj_xLast, trajXLast_apply]
  rw [altAlgOfTraj_temp, hx, assembledX_traj hC]
  exact hmem k

private lemma altAlgOfTraj_mem_hl {S C : ℕ} (hC : 1 ≤ C)
    {Ufhl : Set (ℝ × (Fin C → ℝ))} {traj : ColumnTrajectory S C}
    {t : ℝ} (hmem : ∀ j, (traj.T j t, traj.xVec j t) ∈ Ufhl) (k : Fin S) :
    (altAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) k) ∈ Ufhl := by
  have hx : (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) = trajXLast hC traj t := by
    ext m; rw [altAlgOfTraj_xLast, trajXLast_apply]
  rw [altAlgOfTraj_temp, hx, assembledX_traj hC]
  exact hmem k

private lemma altAlgOfTraj_mem_hv {S C : ℕ} (hC : 1 ≤ C)
    {Ufhv : Set (ℝ × (Fin C → ℝ))} {traj : ColumnTrajectory S C}
    {t : ℝ} (hmem : ∀ j, (traj.T j t, traj.yVec j t) ∈ Ufhv) (k : Fin S) :
    (altAlgOfTraj hC traj t (.temp k), fun i ↦ altAlgOfTraj hC traj t (.yMole k i)) ∈ Ufhv := by
  have hy : (fun i ↦ altAlgOfTraj hC traj t (.yMole k i)) = traj.yVec k t := by
    ext i; rw [altAlgOfTraj_yMole, ColumnTrajectory.yVec_apply]
  rw [altAlgOfTraj_temp, hy]
  exact hmem k

private lemma altAlgOfTraj_mem_cond {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C)
    {Ufhl : Set (ℝ × (Fin C → ℝ))} {ctrl : ColumnControls} {traj : ColumnTrajectory S C}
    {t : ℝ} (hmemCond : (ctrl.Tcond t, traj.yVec ⟨S - 1, by omega⟩ t) ∈ Ufhl) :
    (ctrl.Tcond t, fun i ↦ altAlgOfTraj hC traj t (.yMole ⟨S - 1, by omega⟩ i)) ∈ Ufhl := by
  have hy : (fun i ↦ altAlgOfTraj hC traj t (.yMole ⟨S - 1, by omega⟩ i)) =
      traj.yVec ⟨S - 1, by omega⟩ t := by
    ext i; rw [altAlgOfTraj_yMole, ColumnTrajectory.yVec_apply]
  rw [hy]
  exact hmemCond

private lemma altAlgOfTraj_Tvle {S C : ℕ} (hC : 1 ≤ C) {laws : ColumnLaws C}
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {t : ℝ}
    (hTvle : ∀ j,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0)
    (k : Fin S) :
    (∑ i : Fin C, partialTvle laws i (ctrl.P t) (altAlgOfTraj hC traj t (.temp k))
      (assembledX (diffXHat traj t) (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) k)) ≠ 0 := by
  have hx : (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) = trajXLast hC traj t := by
    ext m; rw [altAlgOfTraj_xLast, trajXLast_apply]
  rw [altAlgOfTraj_temp, hx, assembledX_traj hC]
  exact hTvle k

/-- Pointwise regularity characterization for the alternative system at time `t`:
`D_η g(ζ(t))` is invertible if and only if the `S` vapor diagonal entries `(1674)-(1678)` are all
nonzero. -/
theorem regularity_of_alternative_system_at {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C)
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} {t : ℝ} (Pdot : ℝ)
    (hmemVle : ∀ j, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHv : ∀ j, (traj.T j t, traj.yVec j t) ∈ Ufhv)
    (hmemCond : (ctrl.Tcond t, traj.yVec ⟨S - 1, by omega⟩ t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), traj.L j t ∈ Ufhold)
    (hhold : ∀ j : Fin (S - 1), derivHold laws (traj.L j t) ≠ 0)
    (hTvle : ∀ j,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) :
    IsUnit (coordJacobian (altAlgMap laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
      Pdot (fun k ↦ traj.n k t) (diffXHat traj t)) (altAlgOfTraj hC traj t)) ↔
      (-ctrl.eps t * laws.fhl (traj.T ⟨S - 1, by omega⟩ t) (traj.xVec ⟨S - 1, by omega⟩ t) -
        ctrl.eps t * (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T ⟨S - 1, by omega⟩ t)
          (traj.xVec ⟨S - 1, by omega⟩ t) i *
          (traj.y ⟨S - 1, by omega⟩ i t - traj.x ⟨S - 1, by omega⟩ i t)) -
        (1 - ctrl.eps t) * laws.fhl (ctrl.Tcond t) (traj.yVec ⟨S - 1, by omega⟩ t) +
        laws.fhv (traj.T ⟨S - 1, by omega⟩ t) (traj.yVec ⟨S - 1, by omega⟩ t) ≠ 0) ∧
      (∀ j : Fin S, j.val + 1 < S →
        -laws.fhl (traj.T j t) (traj.xVec j t) -
          (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T j t) (traj.xVec j t) i *
            (traj.y j i t - traj.x j i t)) +
          laws.fhv (traj.T j t) (traj.yVec j t) ≠ 0) := by
  have hmv := altAlgOfTraj_mem_vle hC hmemVle
  have hmh := altAlgOfTraj_mem_hl hC hmemHl
  have hmhv := altAlgOfTraj_mem_hv hC hmemHv
  have hmc := altAlgOfTraj_mem_cond hS hC hmemCond
  have hmhold : ∀ k : Fin (S - 1), altAlgOfTraj hC traj t (.liquid k) ∈ Ufhold := hmemHold
  have htv := altAlgOfTraj_Tvle hC hTvle
  have hx : (fun m ↦ altAlgOfTraj hC traj t (.xLast m)) = trajXLast hC traj t := by
    ext m; rw [altAlgOfTraj_xLast, trajXLast_apply]
  have hy : ∀ k, (fun i ↦ altAlgOfTraj hC traj t (.yMole k i)) = traj.yVec k t := fun k ↦ by
    ext i; rw [altAlgOfTraj_yMole, ColumnTrajectory.yVec_apply]
  have hut := alt_jacobian_isUpperTriangular hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t)
    (ctrl.Tcond t) Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hut,
    Finset.prod_ne_zero_iff]
  have hhead : coordJacobian (altAlgMap laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t)) (altAlgOfTraj hC traj t)
        (.vaporRev ⟨0, by omega⟩) (.vaporRev ⟨0, by omega⟩) =
      -ctrl.eps t * laws.fhl (traj.T ⟨S - 1, by omega⟩ t) (traj.xVec ⟨S - 1, by omega⟩ t) -
        ctrl.eps t * (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T ⟨S - 1, by omega⟩ t)
          (traj.xVec ⟨S - 1, by omega⟩ t) i *
          (traj.y ⟨S - 1, by omega⟩ i t - traj.x ⟨S - 1, by omega⟩ i t)) -
        (1 - ctrl.eps t) * laws.fhl (ctrl.Tcond t) (traj.yVec ⟨S - 1, by omega⟩ t) +
        laws.fhv (traj.T ⟨S - 1, by omega⟩ t) (traj.yVec ⟨S - 1, by omega⟩ t) := by
    rw [alt_jacobian_diag_vapor_head hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
      Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv,
      altAlgOfTraj_temp, hx, assembledX_traj hC, hy]
    simp_rw [altAlgOfTraj_yMole, ColumnTrajectory.xVec_apply]
  have hstage : ∀ (r : Fin S) (hr : (revFin r).val + 1 < S),
      coordJacobian (altAlgMap laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t)) (altAlgOfTraj hC traj t)
        (.vaporRev r) (.vaporRev r) =
      -laws.fhl (traj.T (revFin r) t) (traj.xVec (revFin r) t) -
        (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T (revFin r) t)
          (traj.xVec (revFin r) t) i *
          (traj.y (revFin r) i t - traj.x (revFin r) i t)) +
        laws.fhv (traj.T (revFin r) t) (traj.yVec (revFin r) t) := by
    intro r hr
    rw [alt_jacobian_diag_vapor_stage hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
      Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv hr,
      altAlgOfTraj_temp, hx, assembledX_traj hC, hy]
    simp_rw [altAlgOfTraj_yMole, ColumnTrajectory.xVec_apply]
  constructor
  · intro hall
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [← hhead]
      exact hall (.vaporRev ⟨0, by omega⟩) (Finset.mem_univ _)
    · have hr : (revFin (revFin j)).val + 1 < S := by rw [revFin_revFin]; exact hj
      have hs := hstage (revFin j) hr
      rw [revFin_revFin] at hs
      rw [← hs]
      exact hall (.vaporRev (revFin j)) (Finset.mem_univ _)
  · rintro ⟨hH, hSt⟩ idx _
    cases idx with
    | vaporRev r =>
      by_cases hr : (revFin r).val + 1 < S
      · rw [hstage r hr]
        exact hSt (revFin r) hr
      · have hr0 : r = ⟨0, by omega⟩ := by
          apply Fin.ext
          have hval := revFin_val r
          have hlt := (revFin r).isLt
          dsimp only [Fin.val_mk]
          omega
        rw [hr0, hhead]
        exact hH
    | yMole j i =>
      rw [alt_jacobian_diag_yMole hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv j i]
      exact one_ne_zero
    | enth j =>
      rw [alt_jacobian_diag_enth hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv j]
      exact one_ne_zero
    | temp j =>
      rw [alt_jacobian_diag_temp hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv j]
      exact htv j
    | xLast j =>
      rw [alt_jacobian_diag_xLast hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv j]
      exact one_ne_zero
    | liquid j =>
      rw [alt_jacobian_diag_liquid hS hc2 (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        Pdot (fun k ↦ traj.n k t) (diffXHat traj t) hmv hmh hmhv hmc hmhold htv j]
      exact neg_ne_zero.mpr (hhold j)

/-- Exact regularity characterization for the alternative vapor-summation DAE system
(`prop:regularity-of-alternative-system`, `L1664-L1682`). -/
theorem regularity_of_alternative_system {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc2 : LawsC2On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C}
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHv : ∀ j, ∀ t ∈ I, (traj.T j t, traj.yVec j t) ∈ Ufhv)
    (hmemCond : ∀ t ∈ I, (ctrl.Tcond t, traj.yVec ⟨S - 1, by omega⟩ t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (hhold : ∀ j : Fin (S - 1), ∀ t ∈ I, derivHold laws (traj.L j t) ≠ 0)
    (hTvle : ∀ j, ∀ t ∈ I,
      (∑ i : Fin C, partialTvle laws i (ctrl.P t) (traj.T j t) (traj.xVec j t)) ≠ 0) :
    (∀ t ∈ I,
      IsUnit (coordJacobian (altAlgMap laws (ctrl.eps t) (ctrl.P t) (ctrl.Q t) (ctrl.Tcond t)
        (derivWithin ctrl.P I t) (fun k ↦ traj.n k t) (diffXHat traj t))
        (altAlgOfTraj hC traj t))) ↔
      (∀ t ∈ I,
        (-ctrl.eps t * laws.fhl (traj.T ⟨S - 1, by omega⟩ t) (traj.xVec ⟨S - 1, by omega⟩ t) -
          ctrl.eps t * (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T ⟨S - 1, by omega⟩ t)
            (traj.xVec ⟨S - 1, by omega⟩ t) i *
            (traj.y ⟨S - 1, by omega⟩ i t - traj.x ⟨S - 1, by omega⟩ i t)) -
          (1 - ctrl.eps t) * laws.fhl (ctrl.Tcond t) (traj.yVec ⟨S - 1, by omega⟩ t) +
          laws.fhv (traj.T ⟨S - 1, by omega⟩ t) (traj.yVec ⟨S - 1, by omega⟩ t) ≠ 0) ∧
        (∀ j : Fin S, j.val + 1 < S →
          -laws.fhl (traj.T j t) (traj.xVec j t) -
            (∑ i : Fin C, aVec laws (ctrl.P t) (traj.T j t) (traj.xVec j t) i *
              (traj.y j i t - traj.x j i t)) +
            laws.fhv (traj.T j t) (traj.yVec j t) ≠ 0)) :=
  forall₂_congr fun t ht ↦
    regularity_of_alternative_system_at hS hC hc2 (derivWithin ctrl.P I t)
      (fun j ↦ hmemVle j t ht) (fun j ↦ hmemHl j t ht) (fun j ↦ hmemHv j t ht)
      (hmemCond t ht) (fun j ↦ hmemHold j t ht) (fun j ↦ hhold j t ht) (fun j ↦ hTvle j t ht)

end AlternativeRegularity

end Papers.arxiv_2506_21483
