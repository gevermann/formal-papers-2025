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

public import Papers.arxiv_2506_21483.Equivalences
public import Papers.arxiv_2506_21483.JacobianPerturbedCore

/-!
# Perturbed DAE Singularity and Index-1 Regularity

Singularity of the unperturbed system (`δ = 0`) and index-1 regularity criteria for the perturbed
index-reduced batch distillation DAE system, building on the Jacobian block structure in
`Papers.arxiv_2506_21483.JacobianPerturbedCore`.

## Main declarations

* `Papers.arxiv_2506_21483.singularity_of_unperturbed_system_diag_vapor`,
  `Papers.arxiv_2506_21483.singularity_of_unperturbed_system`: vanishing of all `S` vapor
  diagonal entries and singularity along `δ = 0` solutions.
* `Papers.arxiv_2506_21483.perturbed_vaporSum_mul_eq`,
  `Papers.arxiv_2506_21483.regularity_of_perturbed_system`,
  `Papers.arxiv_2506_21483.perturbed_uniform_delta_regularity`: explicit perturbed vapor sums
  and index-1 regularity for `0 < δ¹ ≤ ... ≤ δ^S` and uniform `δ > 0`.

## Source correspondence

* `paper.tex` (`arXiv:2506.21483v1`): Section 2.3.1 (`(494)`), and Appendix A.5.1
  (`prop:singularity-of-unperturbed-system`, `prop:regularity-of-perturbed-system`,
  eqs. `(1473)-(1534)`).

## Formalization notes

* `(1530)`: the source prints `V^{j-1}(\delta^{j-1}-\delta^j)` in the stage-`S` vapor sum, where
  the derivation `(1522)` gives `V^{S-1}(\delta^{S-1}-\delta^S)`; `perturbed_vaporSum_mul_eq` and
  `regularity_of_perturbed_system` formalize the stage-`S` expression from `(1522)`.
-/

public section

namespace Papers.arxiv_2506_21483

open AdjointSensitivity BigOperators Matrix

/-! ### Perturbed System Singularity (`δ = 0`) and Regularity -/

section PerturbedJacobian


/-- All `S` vapor diagonal entries of the unperturbed Jacobian `D_η g_0(ζ(t))` vanish along any
solution of `SolvesUnpert` (`prop:singularity-of-unperturbed-system`, `L1484`). -/
theorem singularity_of_unperturbed_system_diag_vapor {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C)
    {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {laws : ColumnLaws C}
    {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))} {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} (hsol : SolvesUnpert laws ctrl traj I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    ∀ r : Fin S,
      coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) 0
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
        (pertAlgOfTraj hC traj t) (.vaporRev r) (.vaporRev r) = 0 := by
  have hmod : SolvesModBasic laws ctrl traj I :=
    solvesUnpert_to_solvesModBasic hC hsol hn
  have hysum : ∀ j, ∀ s ∈ I, (∑ i : Fin C, traj.y j i s) = 1 :=
    ysum_of_solvesModBasic hS hI hmod heps hn hV
  have hmv : ∀ k, (ctrl.P t, pertAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ pertAlgOfTraj hC traj t (.xLast m)) k) ∈ Ufvle := by
    intro k
    change (ctrl.P t, traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufvle
    rw [assembledX_traj hC]
    exact hmemVle k t ht
  have hmh : ∀ k, (pertAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl := by
    intro k
    change (traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl
    rw [assembledX_traj hC]
    exact hmemHl k t ht
  have hmhold : ∀ k : Fin (S - 1), pertAlgOfTraj hC traj t (.liquid k) ∈ Ufhold :=
    fun k ↦ hmemHold k t ht
  intro r
  rw [pert_jacobian_diag_vapor hS hc1 (ctrl.eps t) (ctrl.P t) 0
    (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold r]
  have hsumZero : (∑ i : Fin C, (pertAlgOfTraj hC traj t (.yMole (revFin r) i) -
      assembledX (diffXHat traj t) (fun m ↦ pertAlgOfTraj hC traj t (.xLast m))
        (revFin r) i - 0)) = 0 := by
    change (∑ i : Fin C, (traj.y (revFin r) i t -
      assembledX (diffXHat traj t) (trajXLast hC traj t) (revFin r) i - 0)) = 0
    rw [assembledX_traj hC]
    simp_rw [sub_zero, Finset.sum_sub_distrib, ColumnTrajectory.xVec_apply,
      hysum (revFin r) t ht, hsol.xsum (revFin r) t ht, sub_self]
  simp only [Pi.zero_apply, hsumZero]
  split_ifs <;> simp

/-- Singularity of the unperturbed system along its solutions
(`prop:singularity-of-unperturbed-system`, `L1473-L1485`): all `S` diagonal entries of
`D_η g_0(ζ(t))` corresponding to `V^S, ..., V^1` vanish, so `D_η g_0(ζ(t))` has determinant `0`
and is non-invertible for every `t ∈ I`. -/
theorem singularity_of_unperturbed_system {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    (hI : UniqueDiffOn ℝ I) {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} (hsol : SolvesUnpert laws ctrl traj I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, traj.V j t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    let η := pertAlgOfTraj hC traj t
    let J := coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) 0
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t)) η
    J.det = 0 ∧ ¬ IsUnit J := by
  have hmv : ∀ k, (ctrl.P t, pertAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (fun m ↦ pertAlgOfTraj hC traj t (.xLast m)) k) ∈ Ufvle := by
    intro k
    change (ctrl.P t, traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufvle
    rw [assembledX_traj hC]
    exact hmemVle k t ht
  have hmh : ∀ k, (pertAlgOfTraj hC traj t (.temp k),
      assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl := by
    intro k
    change (traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl
    rw [assembledX_traj hC]
    exact hmemHl k t ht
  have hmhold : ∀ k : Fin (S - 1), pertAlgOfTraj hC traj t (.liquid k) ∈ Ufhold :=
    fun k ↦ hmemHold k t ht
  have hut : (coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) 0
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
      (pertAlgOfTraj hC traj t)).IsUpperTriangular :=
    pert_jacobian_isUpperTriangular hS hc1 (ctrl.eps t) (ctrl.P t) 0
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold
  have hdiag0 := singularity_of_unperturbed_system_diag_vapor hS hC hI hc1 hsol
    hmemVle hmemHl hmemHold heps hn hV ht ⟨0, by omega⟩
  have hdet0 : (coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) 0
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
      (pertAlgOfTraj hC traj t)).det = 0 := by
    rw [Matrix.det_of_isUpperTriangular hut]
    exact Finset.prod_eq_zero (Finset.mem_univ (.vaporRev ⟨0, by omega⟩)) hdiag0
  refine ⟨hdet0, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det, hdet0]
  exact not_isUnit_zero

private lemma sum_fin_ite_le_succ {N : ℕ} {k : ℕ} (hk : k + 1 < N) (f : Fin N → ℝ) :
    (∑ m : Fin N, if m.val ≤ k + 1 then f m else 0) =
      (∑ m : Fin N, if m.val ≤ k then f m else 0) + f ⟨k + 1, hk⟩ := by
  have hpt : ∀ m : Fin N, (if m.val ≤ k + 1 then f m else 0) =
      (if m.val ≤ k then f m else 0) + if m = ⟨k + 1, hk⟩ then f m else 0 := by
    intro m
    by_cases h1 : m.val ≤ k
    · have hne : m ≠ ⟨k + 1, hk⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      simp [h1, Nat.le_succ_of_le h1, hne]
    · by_cases h2 : m.val = k + 1
      · have heq : m = ⟨k + 1, hk⟩ := Fin.ext h2
        rw [heq]
        have hnk : ¬ (k + 1 ≤ k) := by omega
        dsimp only
        simp only [Nat.le_refl, ↓reduceIte, hnk, zero_add]
      · have hgt : ¬ m.val ≤ k + 1 := by omega
        have hne : m ≠ ⟨k + 1, hk⟩ := fun h ↦ h2 (congr_arg Fin.val h)
        simp [h1, hgt, hne]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

private lemma sum_fin_ite_lt_succ {N : ℕ} {k : ℕ} (hk : k < N) (f : Fin N → ℝ) :
    (∑ m : Fin N, if m.val < k + 1 then f m else 0) =
      (∑ m : Fin N, if m.val < k then f m else 0) + f ⟨k, hk⟩ := by
  have hpt : ∀ m : Fin N, (if m.val < k + 1 then f m else 0) =
      (if m.val < k then f m else 0) + if m = ⟨k, hk⟩ then f m else 0 := by
    intro m
    by_cases h1 : m.val < k
    · have hne : m ≠ ⟨k, hk⟩ := by
        intro h; have hv := congr_arg Fin.val h; dsimp only at hv; omega
      simp [h1, Nat.lt_succ_of_lt h1, hne]
    · by_cases h2 : m.val = k
      · have heq : m = ⟨k, hk⟩ := Fin.ext h2
        rw [heq]
        have hnk : ¬ (k < k) := by omega
        dsimp only
        simp only [Nat.lt_succ_self, ↓reduceIte, hnk, zero_add]
      · have hgt : ¬ m.val < k + 1 := by omega
        have hne : m ≠ ⟨k, hk⟩ := fun h ↦ h2 (congr_arg Fin.val h)
        simp [h1, hgt, hne]
  simp_rw [hpt, Finset.sum_add_distrib]
  simp

/-- Inductive perturbed vapor-sum multiplier identity `(1517)-(1522)` along any solution of
`SolvesPerturbed` with nonvanishing `n^j(t)`. -/
theorem perturbed_vaporSum_mul_eq {S C : ℕ} (hS : 2 ≤ S) {laws : ColumnLaws C}
    {ctrl : ColumnControls} {traj : ColumnTrajectory S C} {δ : Fin S → Fin C → ℝ} {I : Set ℝ}
    (hsol : SolvesPerturbed laws ctrl traj δ I) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    {t : ℝ} (ht : t ∈ I) :
    let dSum := fun k : Fin S ↦ ∑ i : Fin C, δ k i
    (∀ k : Fin S, k.val + 1 < S →
      traj.V k t * ((∑ i : Fin C, traj.y k i t) - 1 - dSum k) =
        -(∑ m : Fin (S - 1), if m.val ≤ k.val then
            traj.L m t * dSum ⟨m.val, by omega⟩ else 0) +
          (∑ m : Fin (S - 1), if m.val < k.val then
            traj.V ⟨m.val, by omega⟩ t *
              (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0)) ∧
    ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t *
      ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩) =
      -(∑ m : Fin (S - 1), traj.L m t * dSum ⟨m.val, by omega⟩) +
        (∑ m : Fin (S - 1),
          traj.V ⟨m.val, by omega⟩ t *
            (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩)) := by
  intro dSum
  have hsumComp : ∀ k : Fin S,
      (∑ i : Fin C, compNumVal (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
        (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) δ k i) = 0 := by
    intro k
    have haux := hsol.auxZero k t ht
    rw [auxVal_def, div_eq_zero_iff] at haux
    exact haux.resolve_right (hn k t ht)
  have hprefix : ∀ (k : ℕ) (hk : k + 1 < S),
      traj.V ⟨k, by omega⟩ t * ((∑ i : Fin C, traj.y ⟨k, by omega⟩ i t) - 1 -
          dSum ⟨k, by omega⟩) =
        -(∑ m : Fin (S - 1), if m.val ≤ k then
            traj.L m t * dSum ⟨m.val, by omega⟩ else 0) +
          (∑ m : Fin (S - 1), if m.val < k then
            traj.V ⟨m.val, by omega⟩ t *
              (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 := hsumComp ⟨0, by omega⟩
      have hpot := sum_compNumVal_pot hS (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
        (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) δ
        (hsol.xsum ⟨0, by omega⟩ t ht) (hsol.xsum ⟨1, by omega⟩ t ht)
      rw [hpot] at h0
      have hs1 : (∑ m : Fin (S - 1), if m.val ≤ 0 then
          traj.L m t * dSum ⟨m.val, by omega⟩ else 0) =
          traj.L ⟨0, by omega⟩ t * dSum ⟨0, by omega⟩ := by
        have hpt : ∀ m : Fin (S - 1),
            (if m.val ≤ 0 then traj.L m t * dSum ⟨m.val, by omega⟩ else 0) =
              if m = ⟨0, by omega⟩ then traj.L m t * dSum ⟨m.val, by omega⟩ else 0 := fun m ↦ by
          have : m.val ≤ 0 ↔ m = ⟨0, by omega⟩ :=
            ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ by subst h; rfl⟩
          simp [this]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hs2 : (∑ m : Fin (S - 1), if m.val < 0 then
          traj.V ⟨m.val, by omega⟩ t *
            (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0) = 0 :=
        Finset.sum_eq_zero fun m _ ↦ by split_ifs <;> first | rfl | omega
      rw [hs1, hs2]
      dsimp only [dSum] at h0 ⊢
      linarith
    | succ k ih =>
      intro hkS
      have ih' := ih (by omega)
      have hkmid := hsumComp ⟨k + 1, by omega⟩
      have hmid := sum_compNumVal_mid (j := ⟨k + 1, by omega⟩) (Nat.succ_pos k) hkS
        (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
        (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) δ
        (hsol.xsum ⟨k + 1, by omega⟩ t ht)
        (hsol.xsum ⟨(⟨k + 1, by omega⟩ : Fin S).val + 1, hkS⟩ t ht)
      rw [hmid] at hkmid
      have hprev : (⟨(⟨k + 1, by omega⟩ : Fin S).val - 1, by omega⟩ : Fin S) = ⟨k, by omega⟩ := by
        apply Fin.ext; dsimp only [Fin.val_mk]; omega
      rw [hprev] at hkmid
      have hsumL := sum_fin_ite_le_succ (N := S - 1) (k := k) (by omega)
        (fun m ↦ traj.L m t * dSum ⟨m.val, by omega⟩)
      have hsumV := sum_fin_ite_lt_succ (N := S - 1) (k := k) (by omega)
        (fun m ↦ traj.V ⟨m.val, by omega⟩ t *
          (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩))
      rw [hsumL, hsumV]
      dsimp only [Fin.val_mk, dSum] at hprev hkmid ih' ⊢
      linear_combination -hkmid + ih'
  refine ⟨fun k hk ↦ hprefix k.val hk, ?_⟩
  have hhead := hsumComp ⟨S - 1, by omega⟩
  have hhd := sum_compNumVal_head hS (ctrl.eps t) (fun r ↦ traj.L r t) (fun r ↦ traj.V r t)
    (fun r c ↦ traj.x r c t) (fun r c ↦ traj.y r c t) δ (hsol.xsum ⟨S - 1, by omega⟩ t ht)
  rw [hhd] at hhead
  have hprev := hprefix (S - 2) (by omega)
  have hs1 : (∑ m : Fin (S - 1), if m.val ≤ S - 2 then
      traj.L m t * dSum ⟨m.val, by omega⟩ else 0) =
      ∑ m : Fin (S - 1), traj.L m t * dSum ⟨m.val, by omega⟩ :=
    Finset.sum_congr rfl fun m _ ↦ by
      have hm : m.val ≤ S - 2 := by have := m.isLt; omega
      simp only [hm, ↓reduceIte]
  have hs2 : (∑ m : Fin (S - 1), if m.val < S - 2 then
      traj.V ⟨m.val, by omega⟩ t *
        (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0) +
      traj.V ⟨S - 2, by omega⟩ t *
        (dSum ⟨S - 2, by omega⟩ - dSum ⟨S - 1, by omega⟩) =
      ∑ m : Fin (S - 1), traj.V ⟨m.val, by omega⟩ t *
        (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) := by
    have hlt := sum_fin_ite_lt_succ (N := S - 1) (k := S - 2) (by omega)
      (fun m ↦ traj.V ⟨m.val, by omega⟩ t *
        (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩))
    have heq : (⟨S - 2 + 1, by omega⟩ : Fin S) = ⟨S - 1, by omega⟩ := by
      apply Fin.ext; dsimp only; omega
    dsimp only at hlt
    rw [heq] at hlt
    rw [← hlt]
    exact Finset.sum_congr rfl fun m _ ↦ by
      have hm : m.val < S - 2 + 1 := by have := m.isLt; omega
      simp only [hm, ↓reduceIte]
  dsimp only [Fin.val_mk, dSum] at hhead hprev hs1 hs2 ⊢
  linear_combination -hhead + hprev - hs1 + hs2

private lemma dSum_pos_of_mono {S C : ℕ} (hS : 2 ≤ S) {δ : Fin S → Fin C → ℝ}
    (hδPos : 0 < ∑ i : Fin C, δ ⟨0, by omega⟩ i)
    (hδMono : ∀ j : Fin (S - 1),
      (∑ i : Fin C, δ ⟨j.val, by omega⟩ i) ≤ ∑ i : Fin C, δ ⟨j.val + 1, by omega⟩ i) :
    ∀ k : Fin S, 0 < ∑ i : Fin C, δ k i := by
  have hrec : ∀ m (hm : m < S), 0 < ∑ i : Fin C, δ ⟨m, hm⟩ i := by
    intro m
    induction m with
    | zero => intro _; exact hδPos
    | succ k ih =>
      intro hk
      exact lt_of_lt_of_le (ih (by omega)) (hδMono ⟨k, by omega⟩)
  exact fun k ↦ hrec k.val k.isLt

/-- Index-1 regularity of the perturbed DAE system (`prop:regularity-of-perturbed-system`,
`L1487-L1534`) together with the explicit perturbed vapor summation identities `(1528)-(1531)`.
Note `(1530)` prints `V^{j-1}(\delta^{j-1}-\delta^j)` in the source; the stage-`S` formula
stated here matches `(1522)`. -/
theorem regularity_of_perturbed_system {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} {δ : Fin S → Fin C → ℝ}
    (hsol : SolvesPerturbed laws ctrl traj δ I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (hδPos : 0 < ∑ i : Fin C, δ ⟨0, by omega⟩ i)
    (hδMono : ∀ j : Fin (S - 1),
      (∑ i : Fin C, δ ⟨j.val, by omega⟩ i) ≤ ∑ i : Fin C, δ ⟨j.val + 1, by omega⟩ i)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, 0 < traj.V j t) (hL : ∀ j : Fin (S - 1), ∀ t ∈ I, 0 < traj.L j t)
    (hhold : ∀ j : Fin (S - 1), ∀ t ∈ I, derivHold laws (traj.L j t) ≠ 0)
    (hThl : ∀ j, ∀ t ∈ I, partialThl laws (traj.T j t) (traj.xVec j t) ≠ 0) :
    let dSum := fun k : Fin S ↦ ∑ i : Fin C, δ k i
    (∀ t ∈ I,
      IsUnit (coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
        (pertAlgOfTraj hC traj t))) ∧
    (∀ t ∈ I,
      (∑ i : Fin C, traj.y ⟨0, by omega⟩ i t) =
        1 + dSum ⟨0, by omega⟩ -
          (traj.L ⟨0, by omega⟩ t / traj.V ⟨0, by omega⟩ t) * dSum ⟨0, by omega⟩) ∧
    (∀ t ∈ I, ∀ (k : Fin S), k.val + 1 < S →
      (∑ i : Fin C, traj.y k i t) =
        1 + dSum k -
          ((∑ m : Fin (S - 1), if m.val ≤ k.val then
              traj.L m t * dSum ⟨m.val, by omega⟩ else 0) -
            (∑ m : Fin (S - 1), if m.val < k.val then
              traj.V ⟨m.val, by omega⟩ t *
                (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0)) /
            traj.V k t) ∧
    (∀ t ∈ I,
      (∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) =
        1 + dSum ⟨S - 1, by omega⟩ -
          ((∑ m : Fin (S - 1), traj.L m t * dSum ⟨m.val, by omega⟩) -
            (∑ m : Fin (S - 1), traj.V ⟨m.val, by omega⟩ t *
              (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩))) /
            (ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t)) := by
  intro dSum
  have hdPosAll := dSum_pos_of_mono hS hδPos hδMono
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht k hk ↦ ?_, fun t ht ↦ ?_⟩
  · have hmv : ∀ k, (ctrl.P t, pertAlgOfTraj hC traj t (.temp k),
        assembledX (diffXHat traj t) (fun m ↦ pertAlgOfTraj hC traj t (.xLast m)) k) ∈ Ufvle := by
      intro k
      change (ctrl.P t, traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufvle
      rw [assembledX_traj hC]; exact hmemVle k t ht
    have hmh : ∀ k, (pertAlgOfTraj hC traj t (.temp k),
        assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl := by
      intro k
      change (traj.T k t, assembledX (diffXHat traj t) (trajXLast hC traj t) k) ∈ Ufhl
      rw [assembledX_traj hC]; exact hmemHl k t ht
    have hmhold : ∀ k : Fin (S - 1), pertAlgOfTraj hC traj t (.liquid k) ∈ Ufhold :=
      fun k ↦ hmemHold k t ht
    have hut := pert_jacobian_isUpperTriangular hS hc1 (ctrl.eps t) (ctrl.P t) δ
      (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_of_isUpperTriangular hut,
      Finset.prod_ne_zero_iff]
    obtain ⟨hmulPref, hmulHead⟩ := perturbed_vaporSum_mul_eq hS hsol hn ht
    intro idx _
    cases idx with
    | vaporRev r =>
      rw [pert_jacobian_diag_vapor hS hc1 (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold r]
      refine div_ne_zero ?_ (hn (revFin r) t ht)
      have hxsum : (∑ i : Fin C, (pertAlgOfTraj hC traj t (.yMole (revFin r) i) -
          assembledX (diffXHat traj t) (fun m ↦ pertAlgOfTraj hC traj t (.xLast m))
            (revFin r) i - δ (revFin r) i)) =
          (∑ i : Fin C, traj.y (revFin r) i t) - 1 - dSum (revFin r) := by
        change (∑ i : Fin C, (traj.y (revFin r) i t -
          assembledX (diffXHat traj t) (trajXLast hC traj t) (revFin r) i - δ (revFin r) i)) = _
        rw [assembledX_traj hC]
        simp_rw [Finset.sum_sub_distrib, ColumnTrajectory.xVec_apply, hsol.xsum (revFin r) t ht]
        rfl
      rw [hxsum]
      split_ifs with hlast
      · have hrS : revFin r = ⟨S - 1, by omega⟩ := by
          apply Fin.ext; dsimp only [Fin.val_mk]; omega
        rw [hrS]
        have hVpos := hV ⟨S - 1, by omega⟩ t ht
        have hLpos : 0 < ∑ m : Fin (S - 1), traj.L m t * dSum ⟨m.val, by omega⟩ :=
          Finset.sum_pos' (fun m _ ↦ (mul_pos (hL m t ht) (hdPosAll _)).le)
            ⟨⟨0, by omega⟩, Finset.mem_univ _, mul_pos (hL _ t ht) (hdPosAll _)⟩
        have hVnonpos : (∑ m : Fin (S - 1), traj.V ⟨m.val, by omega⟩ t *
            (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩)) ≤ 0 :=
          Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonneg_of_nonpos
            (hV _ t ht).le (sub_nonpos.mpr (hδMono m))
        have hneg : traj.V ⟨S - 1, by omega⟩ t * (ctrl.eps t *
            ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩)) < 0 := by
          have hmul : traj.V ⟨S - 1, by omega⟩ t * (ctrl.eps t *
              ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩)) =
              ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t *
                ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩) := by
            ring
          rw [hmul, hmulHead]
          linarith
        have hne : ctrl.eps t *
            ((∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩) ≠ 0 :=
          right_ne_zero_of_mul hneg.ne
        simpa [neg_mul] using neg_ne_zero.mpr hne
      · have hjS : (revFin r).val + 1 < S := by have := (revFin r).isLt; omega
        have hLpos : 0 < ∑ m : Fin (S - 1),
            if m.val ≤ (revFin r).val then traj.L m t * dSum ⟨m.val, by omega⟩ else 0 := by
          refine Finset.sum_pos'
            (fun m _ ↦ by
              split_ifs
              · exact (mul_pos (hL m t ht) (hdPosAll _)).le
              · exact le_rfl)
            ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
          dsimp only [Fin.val_mk]
          simp only [Nat.zero_le, ↓reduceIte]
          exact mul_pos (hL ⟨0, by omega⟩ t ht) (hdPosAll _)
        have hVnonpos : (∑ m : Fin (S - 1),
            if m.val < (revFin r).val then
              traj.V ⟨m.val, by omega⟩ t *
                (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩)
            else 0) ≤ 0 :=
          Finset.sum_nonpos fun m _ ↦ by
            split_ifs
            · exact mul_nonpos_of_nonneg_of_nonpos (hV _ t ht).le (sub_nonpos.mpr (hδMono m))
            · exact le_rfl
        have hneg : traj.V (revFin r) t *
            ((∑ i : Fin C, traj.y (revFin r) i t) - 1 - dSum (revFin r)) < 0 := by
          rw [hmulPref (revFin r) hjS]
          linarith
        exact neg_ne_zero.mpr (right_ne_zero_of_mul hneg.ne)
    | yMole j i =>
      rw [pert_jacobian_diag_yMole hc1 (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j i]
      exact one_ne_zero
    | temp j =>
      rw [pert_jacobian_diag_temp hc1 (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j]
      change -traj.n j t * partialThl laws (traj.T j t)
          (assembledX (diffXHat traj t) (trajXLast hC traj t) j) ≠ 0
      rw [assembledX_traj hC]
      exact mul_ne_zero (neg_ne_zero.mpr (hn j t ht)) (hThl j t ht)
    | xLast j =>
      rw [pert_jacobian_diag_xLast hc1 (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j]
      exact one_ne_zero
    | liquid j =>
      rw [pert_jacobian_diag_liquid hc1 (ctrl.eps t) (ctrl.P t) δ
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t) hmv hmh hmhold j]
      exact neg_ne_zero.mpr (hhold j t ht)
  · obtain ⟨hmulPref, _⟩ := perturbed_vaporSum_mul_eq hS hsol hn ht
    have hlt0 : (⟨0, by omega⟩ : Fin S).val + 1 < S := by dsimp only [Fin.val_mk]; omega
    have h0 := hmulPref ⟨0, by omega⟩ hlt0
    have hs1 : (∑ m : Fin (S - 1), if m.val ≤ (⟨0, by omega⟩ : Fin S).val then
        traj.L m t * dSum ⟨m.val, by omega⟩ else 0) =
        traj.L ⟨0, by omega⟩ t * dSum ⟨0, by omega⟩ := by
      have hpt : ∀ m : Fin (S - 1),
          (if m.val ≤ (⟨0, by omega⟩ : Fin S).val then
            traj.L m t * dSum ⟨m.val, by omega⟩ else 0) =
            if m = ⟨0, by omega⟩ then traj.L m t * dSum ⟨m.val, by omega⟩ else 0 := fun m ↦ by
        have : m.val ≤ 0 ↔ m = ⟨0, by omega⟩ :=
          ⟨fun h ↦ Fin.ext (Nat.le_zero.mp h), fun h ↦ by subst h; rfl⟩
        simp only [this]
      simp_rw [hpt]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hs2 : (∑ m : Fin (S - 1), if m.val < (⟨0, by omega⟩ : Fin S).val then
        traj.V ⟨m.val, by omega⟩ t *
          (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        dsimp only [Fin.val_mk]
        split_ifs <;> first | rfl | omega
    rw [hs1, hs2] at h0
    have hV0 := (hV ⟨0, by omega⟩ t ht).ne'
    have hdiv : (∑ i : Fin C, traj.y ⟨0, by omega⟩ i t) - 1 - dSum ⟨0, by omega⟩ =
        -(traj.L ⟨0, by omega⟩ t / traj.V ⟨0, by omega⟩ t) * dSum ⟨0, by omega⟩ := by
      have hmul : traj.V ⟨0, by omega⟩ t *
          (-(traj.L ⟨0, by omega⟩ t / traj.V ⟨0, by omega⟩ t) * dSum ⟨0, by omega⟩) =
          -(traj.L ⟨0, by omega⟩ t * dSum ⟨0, by omega⟩) + 0 := by
        field_simp [hV0]
        ring
      exact mul_left_cancel₀ hV0 (h0.trans hmul.symm)
    linarith
  · obtain ⟨hmulPref, _⟩ := perturbed_vaporSum_mul_eq hS hsol hn ht
    have hk' := hmulPref k hk
    have hVk := (hV k t ht).ne'
    have hdiv : (∑ i : Fin C, traj.y k i t) - 1 - dSum k =
        (-(∑ m : Fin (S - 1), if m.val ≤ k.val then
            traj.L m t * dSum ⟨m.val, by omega⟩ else 0) +
          (∑ m : Fin (S - 1), if m.val < k.val then
            traj.V ⟨m.val, by omega⟩ t *
              (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩) else 0)) /
          traj.V k t :=
      (eq_div_iff hVk).mpr (by rw [mul_comm]; exact hk')
    dsimp only [dSum] at hdiv ⊢
    have hneg :
        (-(∑ m : Fin (S - 1), if m.val ≤ k.val then
            traj.L m t * ∑ i : Fin C, δ ⟨m.val, by omega⟩ i else 0) +
          (∑ m : Fin (S - 1), if m.val < k.val then
            traj.V ⟨m.val, by omega⟩ t *
              ((∑ i : Fin C, δ ⟨m.val, by omega⟩ i) -
                ∑ i : Fin C, δ ⟨m.val + 1, by omega⟩ i) else 0)) /
          traj.V k t =
        -(((∑ m : Fin (S - 1), if m.val ≤ k.val then
            traj.L m t * ∑ i : Fin C, δ ⟨m.val, by omega⟩ i else 0) -
          (∑ m : Fin (S - 1), if m.val < k.val then
            traj.V ⟨m.val, by omega⟩ t *
              ((∑ i : Fin C, δ ⟨m.val, by omega⟩ i) -
                ∑ i : Fin C, δ ⟨m.val + 1, by omega⟩ i) else 0)) /
          traj.V k t) := by ring
    linarith [hdiv, hneg]
  · obtain ⟨_, hhead⟩ := perturbed_vaporSum_mul_eq hS hsol hn ht
    have hden : ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t ≠ 0 :=
      mul_ne_zero (heps t ht) (hV ⟨S - 1, by omega⟩ t ht).ne'
    have hdiv : (∑ i : Fin C, traj.y ⟨S - 1, by omega⟩ i t) - 1 - dSum ⟨S - 1, by omega⟩ =
        (-(∑ m : Fin (S - 1), traj.L m t * dSum ⟨m.val, by omega⟩) +
          (∑ m : Fin (S - 1),
            traj.V ⟨m.val, by omega⟩ t *
              (dSum ⟨m.val, by omega⟩ - dSum ⟨m.val + 1, by omega⟩))) /
          (ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t) :=
      (eq_div_iff hden).mpr (by rw [mul_comm]; exact hhead)
    dsimp only [dSum] at hdiv ⊢
    have hneg :
        (-(∑ m : Fin (S - 1), traj.L m t * ∑ i : Fin C, δ ⟨m.val, by omega⟩ i) +
          (∑ m : Fin (S - 1),
            traj.V ⟨m.val, by omega⟩ t *
              ((∑ i : Fin C, δ ⟨m.val, by omega⟩ i) -
                ∑ i : Fin C, δ ⟨m.val + 1, by omega⟩ i))) /
          (ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t) =
        -(((∑ m : Fin (S - 1), traj.L m t * ∑ i : Fin C, δ ⟨m.val, by omega⟩ i) -
          (∑ m : Fin (S - 1),
            traj.V ⟨m.val, by omega⟩ t *
              ((∑ i : Fin C, δ ⟨m.val, by omega⟩ i) -
                ∑ i : Fin C, δ ⟨m.val + 1, by omega⟩ i))) /
          (ctrl.eps t * traj.V ⟨S - 1, by omega⟩ t)) := by ring
    linarith [hdiv, hneg]

/-- Uniform-perturbation specialization `(494)` of `regularity_of_perturbed_system`: choosing
`δ j i = d i` across all stages with `0 < ∑ i, d i` (in particular any positive component vector
`∀ i, 0 < d i`) guarantees index-1 regularity. -/
theorem perturbed_uniform_delta_regularity {S C : ℕ} (hS : 2 ≤ S) (hC : 1 ≤ C) {I : Set ℝ}
    {laws : ColumnLaws C} {Ufvle : Set (ℝ × ℝ × (Fin C → ℝ))}
    {Ufhl Ufhv : Set (ℝ × (Fin C → ℝ))} {Ufhold : Set ℝ}
    (hc1 : LawsC1On laws Ufvle Ufhl Ufhv Ufhold) {ctrl : ColumnControls}
    {traj : ColumnTrajectory S C} {d : Fin C → ℝ}
    (hsol : SolvesPerturbed laws ctrl traj (fun _ i ↦ d i) I)
    (hmemVle : ∀ j, ∀ t ∈ I, (ctrl.P t, traj.T j t, traj.xVec j t) ∈ Ufvle)
    (hmemHl : ∀ j, ∀ t ∈ I, (traj.T j t, traj.xVec j t) ∈ Ufhl)
    (hmemHold : ∀ j : Fin (S - 1), ∀ t ∈ I, traj.L j t ∈ Ufhold)
    (hdPos : 0 < ∑ i : Fin C, d i)
    (heps : ∀ t ∈ I, ctrl.eps t ≠ 0) (hn : ∀ j, ∀ t ∈ I, traj.n j t ≠ 0)
    (hV : ∀ j, ∀ t ∈ I, 0 < traj.V j t) (hL : ∀ j : Fin (S - 1), ∀ t ∈ I, 0 < traj.L j t)
    (hhold : ∀ j : Fin (S - 1), ∀ t ∈ I, derivHold laws (traj.L j t) ≠ 0)
    (hThl : ∀ j, ∀ t ∈ I, partialThl laws (traj.T j t) (traj.xVec j t) ≠ 0) :
    ∀ t ∈ I,
      IsUnit (coordJacobian (pertAlgMap laws (ctrl.eps t) (ctrl.P t) (fun _ i ↦ d i)
        (fun k ↦ traj.n k t) (diffXHat traj t) (fun k ↦ traj.H k t))
        (pertAlgOfTraj hC traj t)) :=
  (regularity_of_perturbed_system hS hC hc1 hsol hmemVle hmemHl hmemHold hdPos
    (fun _ ↦ le_rfl) heps hn hV hL hhold hThl).1

end PerturbedJacobian

end Papers.arxiv_2506_21483
