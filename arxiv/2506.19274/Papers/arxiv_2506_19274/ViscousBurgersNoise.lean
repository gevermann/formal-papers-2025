module
/- Source paper attribution (adapted work):
   Authors: Saad Qadeer, Panos Stinis, and Hui Wan.
   Title: "Stabilizing PDE--ML coupled systems", arXiv:2506.19274 (2025-10-23),
   https://arxiv.org/abs/2506.19274. Copyright (c) 2025 Saad Qadeer, Panos Stinis, Hui Wan.
   Source licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode; provided without warranties per
   Section 5). Adapted into an AI-generated Lean 4 formalization; no author endorsement is
   implied. -/

public import Papers.arxiv_2506_19274.ViscousBurgersTrunc

import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Initial Orthogonal Noise and Physical-Space Liouville Identities for Viscous Burgers

Formalization of the initial orthogonal noise and physical-space Liouville--Koopman identities in
Section 4 (`\label{SecAltVB}`, lines 438--468) of Qadeer, Stinis, and Wan, *"Stabilizing PDE--ML
coupled systems"* (`arXiv:2506.19274`, `2025-10-23`):
1. **Initial orthogonal noise & spectral Liouville action**: `vb_initial_noise_phi`,
   `vb_initial_noise_psi`, `vb_liouvilleOp_initial_noise_phi_spectral`, and
   `vb_liouvilleOp_initial_noise_psi_spectral`.
2. **Physical-space noise forcing (`\eqref{VBf1term}`--`\eqref{VBf2term}`) & Koopman flow**:
   `burgersFullProfile`, `vbPhysicalNoiseForcing`,
   `vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum`,
   `vb_liouvilleOp_initial_noise_phi_eq_physical`, `vb_liouvilleOp_initial_noise_psi_eq_physical`,
   `vb_koopmanOp_liouvilleOp_initial_noise_phi`, and `vb_koopmanOp_liouvilleOp_initial_noise_psi`.
3. **Bandlimited dealiasing non-vacuity**: `burgersFourierRhs_eq_zero_of_bandlimited`,
   `vb_bandlimited_dealias_phi_witness`, and `vb_bandlimited_dealias_psi_witness` ($M = 1, N = 4,
   L = 2, \nu = 0.1$).

## Source correspondence

* `\label{VBf1term}`, `\label{VBf2term}` (lines 438--468): `vb_initial_noise_phi`,
  `vb_initial_noise_psi`, `vb_liouvilleOp_initial_noise_phi_spectral`,
  `vb_liouvilleOp_initial_noise_psi_spectral`, `burgersFullProfile`, `vbPhysicalNoiseForcing`,
  `vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum`,
  `vb_liouvilleOp_initial_noise_phi_eq_physical`, `vb_liouvilleOp_initial_noise_psi_eq_physical`,
  `vb_koopmanOp_liouvilleOp_initial_noise_phi`, `vb_koopmanOp_liouvilleOp_initial_noise_psi`.

## Formalization Notes

* `\eqref{VBf1term}` and `\eqref{VBf2term}` (lines 462 and 467) print `(-u u_z - \nu u_{zz})`
  instead of `-u u_z + \nu u_{zz}`; this module proves the exact physical-space identities using the
  true viscous Burgers spatial operator `TauCeti.PDE.viscousBurgersSpatialOp ν`, while
  `ViscousBurgersROM.lean` proves concrete counterexamples for the printed minus sign.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19274

open MeasureTheory Finset
open scoped ContDiff Interval

/-! ### Initial orthogonal noise, physical-space Liouville formulas, and Koopman flow -/

section InitialNoiseAndPhysicalSpace

private lemma sum_Icc_sub_resolved_eq_tail {α : Type*} [AddCommGroup α] {M N : ℕ} (hMN : M ≤ N)
    (κ : ℤ) (f f₀ : ℤ → α)
    (hf_res : ∀ p : ℤ, |p| ≤ (M : ℤ) ∧ |κ - p| ≤ (M : ℤ) → f p = f₀ p)
    (hf₀_gt : ∀ p : ℤ, |p| ≤ (M : ℤ) → (M : ℤ) < |κ - p| → f₀ p = 0) :
    (∑ p ∈ Finset.Icc (-(N : ℤ)) N, f p) - (∑ p ∈ Finset.Icc (-(M : ℤ)) M, f₀ p) =
      ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
        (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|), f p := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(N : ℤ)) N)
    (fun p ↦ |p| ≤ (M : ℤ) ∧ |κ - p| ≤ (M : ℤ)) f).symm
  have hnot : (Finset.Icc (-(N : ℤ)) N).filter
      (fun p ↦ ¬ (|p| ≤ (M : ℤ) ∧ |κ - p| ≤ (M : ℤ))) =
      (Finset.Icc (-(N : ℤ)) N).filter (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|) := by
    ext p; simp only [Finset.mem_filter, not_and_or, not_le]
  have hres_eq : (∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
      (fun p ↦ |p| ≤ (M : ℤ) ∧ |κ - p| ≤ (M : ℤ)), f p) =
      ∑ p ∈ Finset.Icc (-(M : ℤ)) M, f₀ p := by
    have hsub : (Finset.Icc (-(N : ℤ)) N).filter (fun p ↦ |p| ≤ (M : ℤ) ∧ |κ - p| ≤ (M : ℤ)) ⊆
        Finset.Icc (-(M : ℤ)) M := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc, abs_le] at hp; exact Finset.mem_Icc.mpr hp.2.1
    refine (Finset.sum_congr rfl fun p hp ↦ hf_res p (Finset.mem_filter.mp hp).2).trans
      (Finset.sum_subset hsub fun p hpM hpnot ↦ ?_)
    rw [Finset.mem_filter, not_and_or, not_and_or, not_le, not_le] at hpnot
    rw [Finset.mem_Icc] at hpM
    rcases hpnot with hpN | hpM' | hκp
    · exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hpN
    · exact absurd (abs_le.mpr hpM) (not_le.mpr hpM')
    · exact hf₀_gt p (abs_le.mpr hpM) hκp
  rw [hsplit, hnot, hres_eq, add_sub_cancel_left]

private lemma sum_tail_swap_Icc {α : Type*} [NonUnitalNonAssocSemiring α]
    {M N : ℕ} (κ : ℤ) (a b : ℤ → α)
    (ha : ∀ p : ℤ, (N : ℤ) < |p| → a p = 0) (hb : ∀ p : ℤ, (N : ℤ) < |p| → b p = 0) :
    (∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
        (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|), a p * b (κ - p)) =
      ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
        (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|), a (κ - p) * b p := by
  set T_tail := (Finset.Icc (-(N : ℤ)) N).filter (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|)
  set T_symm := T_tail.filter (fun p ↦ |κ - p| ≤ (N : ℤ))
  have hl : (∑ p ∈ T_tail, a p * b (κ - p)) = ∑ p ∈ T_symm, a p * b (κ - p) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_).symm
    rw [hb (κ - p) (not_le.mp fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hp, h⟩)), mul_zero]
  have hr : (∑ p ∈ T_tail, a (κ - p) * b p) = ∑ p ∈ T_symm, a (κ - p) * b p := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_).symm
    rw [ha (κ - p) (not_le.mp fun h ↦ hpnot (Finset.mem_filter.mpr ⟨hp, h⟩)), zero_mul]
  rw [hl, hr]
  refine Finset.sum_nbij' (fun p ↦ κ - p) (fun p ↦ κ - p)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    (fun _ _ ↦ sub_sub_cancel κ _) (fun _ _ ↦ sub_sub_cancel κ _)
    (fun _ _ ↦ by rw [sub_sub_cancel])
  · rw [Finset.mem_filter, Finset.mem_filter] at hp ⊢
    refine ⟨⟨Finset.mem_Icc.mpr (abs_le.mp hp.2), ?_⟩, ?_⟩
    · rw [sub_sub_cancel]; exact hp.1.2.symm
    · rw [sub_sub_cancel]; exact abs_le.mpr (Finset.mem_Icc.mp hp.1.1)
  · rw [Finset.mem_filter, Finset.mem_filter] at hp ⊢
    refine ⟨⟨Finset.mem_Icc.mpr (abs_le.mp hp.2), ?_⟩, ?_⟩
    · rw [sub_sub_cancel]; exact hp.1.2.symm
    · rw [sub_sub_cancel]; exact abs_le.mpr (Finset.mem_Icc.mp hp.1.1)

private lemma burgersFullPhi_zero_right_of_le {M N : ℕ} (hMN : M ≤ N) (x : BurgersTruncState M N)
    {p : ℤ} (hp : |p| ≤ (M : ℤ)) :
    burgersFullPhi (M := M) (N := N) (x.1, 0) p = burgersFullPhi x p := by
  have hnat : p.natAbs ≤ M := by have := Int.natCast_natAbs p; omega
  have hnatN : p.natAbs ≤ N := hnat.trans hMN
  by_cases h0 : p.natAbs = 0 <;> simp [burgersFullPhi_def, h0, hnat, hnatN]

private lemma burgersFullPsi_zero_right_of_le {M N : ℕ} (hMN : M ≤ N) (x : BurgersTruncState M N)
    {p : ℤ} (hp : |p| ≤ (M : ℤ)) :
    burgersFullPsi (M := M) (N := N) (x.1, 0) p = burgersFullPsi x p := by
  have hnat : p.natAbs ≤ M := by have := Int.natCast_natAbs p; omega
  have hnatN : p.natAbs ≤ N := hnat.trans hMN
  by_cases h0 : p.natAbs = 0 <;> simp [burgersFullPsi_def, h0, hnat, hnatN]

/-- **Initial orthogonal noise $A_k^{(1)}(0; \vec{x}, \vec{y})$** for $\phi_k$ (line 440). -/
theorem vb_initial_noise_phi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M) :
    zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPhiIdx M k))) x =
      ((k.1 + 1 : ℤ) : ℝ) *
        ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
            (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |(k.1 + 1 : ℤ) - p|),
          burgersFullPhi x p * burgersFullPsi x ((k.1 + 1 : ℤ) - p) := by
  rw [zwanzigQ_liouvilleOp_resCoord, orthoField_apply]
  change (burgersTruncField M N ν x).1 (splitPhiIdx M k) -
    (burgersTruncField M N ν (x.1, 0)).1 (splitPhiIdx M k) = _
  rw [← markovField_apply (burgersTruncField M N ν) x.1 (splitPhiIdx M k),
    burgersTruncField_fst_phi, markovField_burgersTruncField_phi hMN ν x.1 k,
    burgersRealPhiRhs_apply, burgersRealPhiRhs_apply,
    show burgersFullPhi (M := M) (N := N) (x.1, 0) (k.1 + 1 : ℤ) =
      burgersFullPhi x (k.1 + 1 : ℤ) by simp [hMN],
    sub_sub_sub_cancel_right, ← mul_sub, sum_Icc_sub_resolved_eq_tail hMN (k.1 + 1 : ℤ)
    (fun p ↦ burgersFullPhi x p * burgersFullPsi x ((k.1 + 1 : ℤ) - p))
    (fun p ↦ burgersFullPhi (M := M) (N := N) (x.1, 0) p *
      burgersFullPsi (M := M) (N := N) (x.1, 0) ((k.1 + 1 : ℤ) - p))
    (fun p hp ↦ by
      rw [burgersFullPhi_zero_right_of_le hMN x hp.1, burgersFullPsi_zero_right_of_le hMN x hp.2])
    (fun _ _ hκp ↦ by rw [burgersFullPsi_zero_right_of_gt x.1 hκp, mul_zero])]

/-- **Initial orthogonal noise $A_k^{(2)}(0; \vec{x}, \vec{y})$** for $\psi_k$ (line 465). -/
theorem vb_initial_noise_psi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M) :
    zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPsiIdx M k))) x =
      -(((k.1 + 1 : ℤ) : ℝ) / 2) *
        ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
            (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |(k.1 + 1 : ℤ) - p|),
          (burgersFullPhi x p * burgersFullPhi x ((k.1 + 1 : ℤ) - p) -
           burgersFullPsi x p * burgersFullPsi x ((k.1 + 1 : ℤ) - p)) := by
  rw [zwanzigQ_liouvilleOp_resCoord, orthoField_apply]
  change (burgersTruncField M N ν x).1 (splitPsiIdx M k) -
    (burgersTruncField M N ν (x.1, 0)).1 (splitPsiIdx M k) = _
  rw [← markovField_apply (burgersTruncField M N ν) x.1 (splitPsiIdx M k),
    burgersTruncField_fst_psi, markovField_burgersTruncField_psi hMN ν x.1 k,
    burgersRealPsiRhs_apply, burgersRealPsiRhs_apply,
    show burgersFullPsi (M := M) (N := N) (x.1, 0) (k.1 + 1 : ℤ) =
      burgersFullPsi x (k.1 + 1 : ℤ) by simp [hMN],
    sub_sub_sub_cancel_right, ← mul_sub, sum_Icc_sub_resolved_eq_tail hMN (k.1 + 1 : ℤ)
    (fun p ↦ burgersFullPhi x p * burgersFullPhi x ((k.1 + 1 : ℤ) - p) -
      burgersFullPsi x p * burgersFullPsi x ((k.1 + 1 : ℤ) - p))
    (fun p ↦ burgersFullPhi (M := M) (N := N) (x.1, 0) p *
        burgersFullPhi (M := M) (N := N) (x.1, 0) ((k.1 + 1 : ℤ) - p) -
      burgersFullPsi (M := M) (N := N) (x.1, 0) p *
        burgersFullPsi (M := M) (N := N) (x.1, 0) ((k.1 + 1 : ℤ) - p))
    (fun p hp ↦ by
      rw [burgersFullPhi_zero_right_of_le hMN x hp.1, burgersFullPhi_zero_right_of_le hMN x hp.2,
        burgersFullPsi_zero_right_of_le hMN x hp.1, burgersFullPsi_zero_right_of_le hMN x hp.2])
    (fun _ _ hκp ↦ by
      rw [burgersFullPhi_zero_right_of_gt x.1 hκp, burgersFullPsi_zero_right_of_gt x.1 hκp]; ring)]

private lemma liouvilleOp_snd_coord {M N : ℕ} (ν : ℝ)
    (x : BurgersTruncState M N) (i : Fin (2 * (N - M))) :
    liouvilleOp (burgersTruncField M N ν) (fun y : BurgersTruncState M N ↦ y.2 i) x =
      (burgersTruncField M N ν x).2 i := by
  let projCLM : BurgersTruncState M N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin (2 * M) → ℝ) (Fin (2 * (N - M)) → ℝ))
  rw [liouvilleOp_apply, show fderiv ℝ (fun y : BurgersTruncState M N ↦ y.2 i) x = projCLM from
    projCLM.hasFDerivAt.fderiv]; rfl

private lemma liouvilleOp_burgersFullPhi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) {p : ℤ} (hp : p ∈ Finset.Icc (-(N : ℤ)) N) :
    liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y p) x =
      burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) p := by
  rw [Finset.mem_Icc] at hp; have hnat : p.natAbs ≤ N := by omega
  by_cases h0 : p.natAbs = 0
  · rw [Int.natAbs_eq_zero.mp h0,
      show (fun y : BurgersTruncState M N ↦ burgersFullPhi y 0) = fun _ ↦ 0 from
        funext burgersFullPhi_zero, liouvilleOp_const, burgersRealPhiRhs_zero]
  · have hstep : ∀ q : ℤ, q.natAbs ≠ 0 → q.natAbs ≤ N → 0 < q →
        liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y q) x =
          burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x)
            (Finset.Icc (-(N : ℤ)) N) q := by
      intro q hq0 hqN hqpos
      by_cases hqM : q.natAbs ≤ M
      · let k : Fin M := ⟨q.natAbs - 1, by omega⟩
        rw [show q = (k.1 + 1 : ℤ) by dsimp [k]; omega,
          show (fun y : BurgersTruncState M N ↦ burgersFullPhi y (k.1 + 1 : ℤ)) =
            resCoord (splitPhiIdx M k) from funext fun y ↦ by rw [resCoord_apply]; simp [hMN],
          liouvilleOp_resCoord, burgersTruncField_fst_phi]
      · let j : Fin (N - M) := ⟨q.natAbs - M - 1, by omega⟩
        rw [show q = (M + j.1 + 1 : ℤ) by dsimp [j]; omega,
          show (fun y : BurgersTruncState M N ↦ burgersFullPhi y (M + j.1 + 1 : ℤ)) =
            fun y ↦ y.2 (splitPhiIdx (N - M) j) from
            funext fun y ↦ burgersFullPhi_unresolved_pos hMN y j,
          liouvilleOp_snd_coord, burgersTruncField_snd_phi]
    by_cases hpos : 0 < p
    · exact hstep p h0 hnat hpos
    · rw [show (fun y : BurgersTruncState M N ↦ burgersFullPhi y p) =
          fun y ↦ burgersFullPhi y (-p) from funext fun y ↦ (burgersFullPhi_neg y p).symm,
        hstep (-p) (by simpa using h0) (by simpa using hnat) (by omega),
        burgersRealPhiRhs_neg (burgersFullPhi_neg x) (burgersFullPsi_neg x)
          (fun r ↦ by rw [Finset.mem_Icc, Finset.mem_Icc]; omega) p]

private lemma liouvilleOp_burgersFullPsi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) {p : ℤ} (hp : p ∈ Finset.Icc (-(N : ℤ)) N) :
    liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y p) x =
      burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
        (Finset.Icc (-(N : ℤ)) N) p := by
  rw [Finset.mem_Icc] at hp; have hnat : p.natAbs ≤ N := by omega
  by_cases h0 : p.natAbs = 0
  · rw [Int.natAbs_eq_zero.mp h0,
      show (fun y : BurgersTruncState M N ↦ burgersFullPsi y 0) = fun _ ↦ 0 from
        funext burgersFullPsi_zero, liouvilleOp_const, burgersRealPsiRhs_zero]
  · have hstep : ∀ q : ℤ, q.natAbs ≠ 0 → q.natAbs ≤ N → 0 < q →
        liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y q) x =
          burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x)
            (Finset.Icc (-(N : ℤ)) N) q := by
      intro q hq0 hqN hqpos
      by_cases hqM : q.natAbs ≤ M
      · let k : Fin M := ⟨q.natAbs - 1, by omega⟩
        rw [show q = (k.1 + 1 : ℤ) by dsimp [k]; omega,
          show (fun y : BurgersTruncState M N ↦ burgersFullPsi y (k.1 + 1 : ℤ)) =
            resCoord (splitPsiIdx M k) from funext fun y ↦ by rw [resCoord_apply]; simp [hMN],
          liouvilleOp_resCoord, burgersTruncField_fst_psi]
      · let j : Fin (N - M) := ⟨q.natAbs - M - 1, by omega⟩
        rw [show q = (M + j.1 + 1 : ℤ) by dsimp [j]; omega,
          show (fun y : BurgersTruncState M N ↦ burgersFullPsi y (M + j.1 + 1 : ℤ)) =
            fun y ↦ y.2 (splitPsiIdx (N - M) j) from
            funext fun y ↦ burgersFullPsi_unresolved_pos hMN y j,
          liouvilleOp_snd_coord, burgersTruncField_snd_psi]
    by_cases hpos : 0 < p
    · exact hstep p h0 hnat hpos
    · rw [show (fun y : BurgersTruncState M N ↦ burgersFullPsi y p) =
          fun y ↦ (-1 : ℝ) * burgersFullPsi y (-p) from
          funext fun y ↦ by rw [burgersFullPsi_neg]; ring,
        liouvilleOp_const_mul _ (-1) (((contDiff_burgersFullPsi (-p)).of_le le_top).differentiable
          one_ne_zero x), hstep (-p) (by simpa using h0) (by simpa using hnat) (by omega),
        burgersRealPsiRhs_neg (burgersFullPhi_neg x) (burgersFullPsi_neg x)
          (fun r ↦ by rw [Finset.mem_Icc, Finset.mem_Icc]; omega) p]
      ring

private lemma liouvilleOp_burgersFullPhi_of_gt {M N : ℕ} (ν : ℝ)
    (x : BurgersTruncState M N) {p : ℤ} (hp : (N : ℤ) < |p|) :
    liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y p) x = 0 := by
  rw [show (fun y : BurgersTruncState M N ↦ burgersFullPhi y p) = fun _ ↦ 0 from
    funext fun y ↦ burgersFullPhi_of_gt hp, liouvilleOp_const]

private lemma liouvilleOp_burgersFullPsi_of_gt {M N : ℕ} (ν : ℝ)
    (x : BurgersTruncState M N) {p : ℤ} (hp : (N : ℤ) < |p|) :
    liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y p) x = 0 := by
  rw [show (fun y : BurgersTruncState M N ↦ burgersFullPsi y p) = fun _ ↦ 0 from
    funext fun y ↦ burgersFullPsi_of_gt hp, liouvilleOp_const]

/-- **Spectral Liouville action $\mathcal{L} A_k^{(1)}(0; \vec{x}, \vec{y})$** (lines 444--454). -/
theorem vb_liouvilleOp_initial_noise_phi_spectral {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M) :
    liouvilleOp (burgersTruncField M N ν)
        (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPhiIdx M k)))) x =
      -(Complex.I * ((k.1 + 1 : ℤ) : ℂ) *
        ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
            (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |(k.1 + 1 : ℤ) - p|),
          burgersFullComplex x ((k.1 + 1 : ℤ) - p) *
            burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p).re := by
  set κ : ℤ := (k.1 + 1 : ℤ)
  set S_N := Finset.Icc (-(N : ℤ)) N
  set T_tail := S_N.filter (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|)
  have hfn : zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPhiIdx M k))) =
      fun y ↦ (κ : ℝ) * ∑ p ∈ T_tail, burgersFullPhi y p * burgersFullPsi y (κ - p) :=
    funext fun y ↦ vb_initial_noise_phi hMN ν y k
  have hdp : ∀ q : ℤ, DifferentiableAt ℝ (fun y : BurgersTruncState M N ↦ burgersFullPhi y q) x :=
    fun q ↦ ((contDiff_burgersFullPhi q).of_le le_top).differentiable one_ne_zero x
  have hdq : ∀ q : ℤ, DifferentiableAt ℝ (fun y : BurgersTruncState M N ↦ burgersFullPsi y q) x :=
    fun q ↦ ((contDiff_burgersFullPsi q).of_le le_top).differentiable one_ne_zero x
  have hdiff : ∀ p : ℤ, DifferentiableAt ℝ
      (fun y : BurgersTruncState M N ↦ burgersFullPhi y p * burgersFullPsi y (κ - p)) x :=
    fun p ↦ (hdp p).mul (hdq (κ - p))
  rw [hfn, liouvilleOp_const_mul _ (κ : ℝ) (DifferentiableAt.fun_sum fun p _ ↦ hdiff p),
    liouvilleOp_finsetSum _ T_tail fun p _ ↦ hdiff p]
  have hswap := sum_tail_swap_Icc (M := M) (N := N) κ (fun p ↦ burgersFullPhi x p)
    (fun q ↦ liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y q) x)
    (fun _ hp ↦ burgersFullPhi_of_gt hp)
    (fun _ hq ↦ liouvilleOp_burgersFullPsi_of_gt ν x hq)
  have hprod : (∑ p ∈ T_tail, liouvilleOp (burgersTruncField M N ν)
      (fun y ↦ burgersFullPhi y p * burgersFullPsi y (κ - p)) x) =
      ∑ p ∈ T_tail,
        (burgersFullPsi x (κ - p) *
            burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p +
          burgersFullPhi x (κ - p) *
            burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p) := by
    have h1 : (∑ p ∈ T_tail, liouvilleOp (burgersTruncField M N ν)
        (fun y ↦ burgersFullPhi y p * burgersFullPsi y (κ - p)) x) =
        (∑ p ∈ T_tail, burgersFullPsi x (κ - p) *
            burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p) +
          ∑ p ∈ T_tail, burgersFullPhi x p *
            liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y (κ - p)) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [liouvilleOp_mul _ (hdp p) (hdq (κ - p)),
        liouvilleOp_burgersFullPhi hMN ν x (Finset.mem_filter.mp hp).1]
    rw [h1, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [liouvilleOp_burgersFullPsi hMN ν x (Finset.mem_filter.mp hp).1]
  have hsum_im : (∑ p ∈ T_tail,
      (burgersFullPsi x (κ - p) *
          burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p +
        burgersFullPhi x (κ - p) *
          burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p)) =
      (∑ p ∈ T_tail, burgersFullComplex x (κ - p) *
        burgersFourierRhs ν (burgersFullComplex x) S_N p).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [S_N]
    rw [burgersFourierRhs_burgersFullComplex_eq ν x p, burgersFullComplex_def]
    dsimp only
    simp only [mul_add, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hprod, hsum_im]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_im]; ring

/-- **Spectral Liouville action $\mathcal{L} A_k^{(2)}(0; \vec{x}, \vec{y})$** (line 467). -/
theorem vb_liouvilleOp_initial_noise_psi_spectral {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M) :
    liouvilleOp (burgersTruncField M N ν)
        (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPsiIdx M k)))) x =
      -(Complex.I * ((k.1 + 1 : ℤ) : ℂ) *
        ∑ p ∈ (Finset.Icc (-(N : ℤ)) N).filter
            (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |(k.1 + 1 : ℤ) - p|),
          burgersFullComplex x ((k.1 + 1 : ℤ) - p) *
            burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p).im := by
  set κ : ℤ := (k.1 + 1 : ℤ)
  set S_N := Finset.Icc (-(N : ℤ)) N
  set T_tail := S_N.filter (fun p ↦ (M : ℤ) < |p| ∨ (M : ℤ) < |κ - p|)
  have hfn : zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPsiIdx M k))) =
      fun y ↦ -((κ : ℝ) / 2) * ∑ p ∈ T_tail,
        (burgersFullPhi y p * burgersFullPhi y (κ - p) -
         burgersFullPsi y p * burgersFullPsi y (κ - p)) :=
    funext fun y ↦ vb_initial_noise_psi hMN ν y k
  have hdp : ∀ q : ℤ, DifferentiableAt ℝ (fun y : BurgersTruncState M N ↦ burgersFullPhi y q) x :=
    fun q ↦ ((contDiff_burgersFullPhi q).of_le le_top).differentiable one_ne_zero x
  have hdq : ∀ q : ℤ, DifferentiableAt ℝ (fun y : BurgersTruncState M N ↦ burgersFullPsi y q) x :=
    fun q ↦ ((contDiff_burgersFullPsi q).of_le le_top).differentiable one_ne_zero x
  have hdiff : ∀ p : ℤ, DifferentiableAt ℝ (fun y : BurgersTruncState M N ↦
      burgersFullPhi y p * burgersFullPhi y (κ - p) -
        burgersFullPsi y p * burgersFullPsi y (κ - p)) x :=
    fun p ↦ ((hdp p).mul (hdp (κ - p))).sub ((hdq p).mul (hdq (κ - p)))
  rw [hfn, liouvilleOp_const_mul _ (-((κ : ℝ) / 2)) (DifferentiableAt.fun_sum fun p _ ↦ hdiff p),
    liouvilleOp_finsetSum _ T_tail fun p _ ↦ hdiff p]
  have hswap_phi := sum_tail_swap_Icc (M := M) (N := N) κ (fun p ↦ burgersFullPhi x p)
    (fun q ↦ liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y q) x)
    (fun _ hp ↦ burgersFullPhi_of_gt hp)
    (fun _ hq ↦ liouvilleOp_burgersFullPhi_of_gt ν x hq)
  have hswap_psi := sum_tail_swap_Icc (M := M) (N := N) κ (fun p ↦ burgersFullPsi x p)
    (fun q ↦ liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y q) x)
    (fun _ hp ↦ burgersFullPsi_of_gt hp)
    (fun _ hq ↦ liouvilleOp_burgersFullPsi_of_gt ν x hq)
  have hprod : (∑ p ∈ T_tail, liouvilleOp (burgersTruncField M N ν)
      (fun y ↦ burgersFullPhi y p * burgersFullPhi y (κ - p) -
        burgersFullPsi y p * burgersFullPsi y (κ - p)) x) =
      2 * ∑ p ∈ T_tail,
        (burgersFullPhi x (κ - p) *
            burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p -
          burgersFullPsi x (κ - p) *
            burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p) := by
    have hsub_term : ∀ p : ℤ, liouvilleOp (burgersTruncField M N ν)
        (fun y ↦ burgersFullPhi y p * burgersFullPhi y (κ - p) -
          burgersFullPsi y p * burgersFullPsi y (κ - p)) x =
        (burgersFullPhi x (κ - p) *
            liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y p) x +
          burgersFullPhi x p *
            liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y (κ - p)) x) -
        (burgersFullPsi x (κ - p) *
            liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y p) x +
          burgersFullPsi x p *
            liouvilleOp (burgersTruncField M N ν)
              (fun y ↦ burgersFullPsi y (κ - p)) x) := fun p ↦ by
      have hsub_pt : liouvilleOp (burgersTruncField M N ν)
          (fun y ↦ burgersFullPhi y p * burgersFullPhi y (κ - p) -
            burgersFullPsi y p * burgersFullPsi y (κ - p)) x =
          liouvilleOp (burgersTruncField M N ν)
            (fun y ↦ burgersFullPhi y p * burgersFullPhi y (κ - p)) x -
          liouvilleOp (burgersTruncField M N ν)
            (fun y ↦ burgersFullPsi y p * burgersFullPsi y (κ - p)) x :=
        liouvilleOp_sub _ ((hdp p).mul (hdp (κ - p))) ((hdq p).mul (hdq (κ - p)))
      rw [hsub_pt, liouvilleOp_mul _ (hdp p) (hdp (κ - p)),
        liouvilleOp_mul _ (hdq p) (hdq (κ - p))]
    simp_rw [hsub_term]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    dsimp only [T_tail, S_N]
    rw [hswap_phi, hswap_psi,
      ← two_mul (∑ p ∈ _, burgersFullPhi x (κ - p) *
        liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPhi y p) x),
      ← two_mul (∑ p ∈ _, burgersFullPsi x (κ - p) *
        liouvilleOp (burgersTruncField M N ν) (fun y ↦ burgersFullPsi y p) x),
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [liouvilleOp_burgersFullPhi hMN ν x (Finset.mem_filter.mp hp).1,
      liouvilleOp_burgersFullPsi hMN ν x (Finset.mem_filter.mp hp).1]
  have hsum_re : (∑ p ∈ T_tail,
      (burgersFullPhi x (κ - p) *
          burgersRealPhiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p -
        burgersFullPsi x (κ - p) *
          burgersRealPsiRhs ν (burgersFullPhi x) (burgersFullPsi x) S_N p)) =
      (∑ p ∈ T_tail, burgersFullComplex x (κ - p) *
        burgersFourierRhs ν (burgersFullComplex x) S_N p).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [S_N]
    rw [burgersFourierRhs_burgersFullComplex_eq ν x p, burgersFullComplex_def]
    dsimp only
    simp only [mul_add, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [hprod, hsum_re]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_im]; ring

/-- Full $N$-mode real trigonometric profile
$u_x(z) = \mathrm{Re}\sum_{|j| \le N} v_j e^{i j z}$ reconstructed from
`x : BurgersTruncState M N`. -/
noncomputable def burgersFullProfile {M N : ℕ} (x : BurgersTruncState M N) (z : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
    burgersFullComplex x j * Complex.exp (Complex.I * (j : ℂ) * z)).re
theorem burgersFullProfile_def {M N : ℕ} (x : BurgersTruncState M N) :
    burgersFullProfile x = fun z : ℝ ↦ (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      burgersFullComplex x j * Complex.exp (Complex.I * (j : ℂ) * z)).re := by rfl
@[simp, grind =] theorem burgersFullProfile_apply {M N : ℕ} (x : BurgersTruncState M N) (z : ℝ) :
    burgersFullProfile x z = (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
      burgersFullComplex x j * Complex.exp (Complex.I * (j : ℂ) * z)).re := by rfl

/-- Physical-space Mori--Zwanzig noise forcing functional
$-\left\{ \partial_z\left[ u \, \mathcal{R}[u] - (\mathcal{P}_M u)\,
\mathcal{P}_M(\mathcal{R}[u]) \right] \right\}^{\wedge}_k$ (`\eqref{VBf1term}`--`\eqref{VBf2term}`).
-/
noncomputable def vbPhysicalNoiseForcing (M : ℕ) (op : (ℝ → ℝ) → ℝ → ℝ)
    (u : ℝ → ℝ) (k : ℤ) : ℂ :=
  -(periodicFourierCoeff (fun z ↦ ((deriv (fun y ↦ u y * op u y -
    lowPassFilterReal M u y * lowPassFilterReal M (op u) y) z : ℝ) : ℂ)) k)
theorem vbPhysicalNoiseForcing_def (M : ℕ) (op : (ℝ → ℝ) → ℝ → ℝ) (u : ℝ → ℝ) (k : ℤ) :
    vbPhysicalNoiseForcing M op u k = -(periodicFourierCoeff (fun z ↦
      ((deriv (fun y ↦ u y * op u y -
        lowPassFilterReal M u y * lowPassFilterReal M (op u) y) z : ℝ) : ℂ)) k) := by rfl

private lemma periodicFourierCoeff_trigProd {N L : ℕ} (a b : ℤ → ℂ) (κ : ℤ) :
    periodicFourierCoeff
        (fun z : ℝ ↦
          (∑ q ∈ Finset.Icc (-(N : ℤ)) N, a q * Complex.exp (Complex.I * (q : ℂ) * z)) *
          (∑ p ∈ Finset.Icc (-(L : ℤ)) L, b p * Complex.exp (Complex.I * (p : ℂ) * z))) κ =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) N, a q * (if |κ - q| ≤ (L : ℤ) then b (κ - q) else 0) := by
  have hprod : (fun z : ℝ ↦
      (∑ q ∈ Finset.Icc (-(N : ℤ)) N, a q * Complex.exp (Complex.I * (q : ℂ) * z)) *
      (∑ p ∈ Finset.Icc (-(L : ℤ)) L, b p * Complex.exp (Complex.I * (p : ℂ) * z))) =
      fun z : ℝ ↦ ∑ q ∈ Finset.Icc (-(N : ℤ)) N, ∑ p ∈ Finset.Icc (-(L : ℤ)) L,
        (a q * b p) * Complex.exp (Complex.I * ((q + p : ℤ) : ℂ) * z) := by
    ext z; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show Complex.I * ((q + p : ℤ) : ℂ) * (z : ℂ) =
        Complex.I * (q : ℂ) * (z : ℂ) + Complex.I * (p : ℂ) * (z : ℂ) by push_cast; ring,
      Complex.exp_add]; ring
  rw [hprod, periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
  simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
  by_cases hκq : κ - q ∈ Finset.Icc (-(L : ℤ)) L
  · have htabs : |κ - q| ≤ (L : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hκq)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htabs h), Finset.sum_eq_single (κ - q)]
    · simp [show q + (κ - q) = κ by ring]
    · intro p _ hp; simp [show q + p ≠ κ by omega]
    · intro hmem; exact absurd hκq hmem
  · have htabs : ¬ |κ - q| ≤ (L : ℤ) := fun h ↦ hκq (Finset.mem_Icc.mpr (abs_le.mp h))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h htabs), mul_zero]
    exact Finset.sum_eq_zero fun p hp ↦ by
      simp [show q + p ≠ κ from fun h ↦ hκq ((show p = κ - q by omega) ▸ hp)]

/-- Exact Fourier expansion of `vbPhysicalNoiseForcing` for `TauCeti.PDE.viscousBurgersSpatialOp ν`.
-/
theorem vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M) :
    vbPhysicalNoiseForcing M (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile x) (k.1 + 1 : ℤ) =
      -(Complex.I * ((k.1 + 1 : ℤ) : ℂ) *
        ∑ q ∈ (Finset.Icc (-(N : ℤ)) N).filter
            (fun q ↦ (M : ℤ) < |q| ∨ (M : ℤ) < |(k.1 + 1 : ℤ) - q|),
          burgersFullComplex x q *
            burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N)
              ((k.1 + 1 : ℤ) - q)) := by
  set u : ℝ → ℝ := burgersFullProfile x
  set opu : ℝ → ℝ := TauCeti.PDE.viscousBurgersSpatialOp ν u
  set v : ℤ → ℂ := burgersFullComplex x
  set R_v : ℤ → ℂ := burgersFourierRhs ν v (Finset.Icc (-(N : ℤ)) N)
  set κ : ℤ := (k.1 + 1 : ℤ)
  have hu_c : ∀ z : ℝ, (u z : ℂ) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, v j * Complex.exp (Complex.I * (j : ℂ) * z) :=
    ofReal_re_trigSum (burgersFullComplex_neg x)
  have hopu_spec : ∀ p : ℤ, periodicFourierCoeff (fun z ↦ (opu z : ℂ)) p = R_v p := fun p ↦ by
    have htrig := periodicFourierCoeff_viscousBurgersSpatialOp_trig (burgersFullComplex_neg x) N ν p
    have hv_trunc : (fun m : ℤ ↦ if |m| ≤ (N : ℤ) then v m else 0) = v := by
      ext m; by_cases hm : |m| ≤ (N : ℤ)
      · simp [hm]
      · dsimp only [v]; rw [ite_eq_right hm, burgersFullComplex_of_gt (not_le.mp hm)]
    rwa [hv_trunc] at htrig
  have hopu_2N : ∀ p : ℤ, (2 * N : ℤ) < |p| → R_v p = 0 := fun p hp ↦ by
    dsimp only [R_v, v]; rw [burgersFourierRhs_apply]
    have hsum0 : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
        burgersFullComplex x r * burgersFullComplex x (p - r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hgt : (N : ℤ) < |p - r| := by
        rw [lt_abs] at hp ⊢
        rcases hp with hp1 | hp2
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [burgersFullComplex_of_gt hgt, mul_zero]
    have hpN : (N : ℤ) < |p| := by rw [lt_abs] at hp ⊢; omega
    rw [hsum0, burgersFullComplex_of_gt hpN]; ring
  have hu_smooth : ContDiff ℝ ⊤ u := contDiff_re_trigSum N v
  have hu_per : Function.Periodic u (2 * Real.pi) := periodic_re_trigSum N v
  have hopu_eq_div : opu = burgersDivergenceRhs ν u := funext fun z ↦
    (burgersDivergenceRhs_eq_viscousBurgersSpatialOp
      ((hu_smooth.of_le (by simp)).differentiable one_ne_zero z)).symm
  have hopu_smooth : ContDiff ℝ ⊤ opu := by
    rw [hopu_eq_div]
    exact (contDiff_const.mul (hu_smooth.pow 2)).deriv'.add
      (contDiff_const.mul ((hu_smooth.deriv').deriv'))
  have hopu_per : Function.Periodic opu (2 * Real.pi) := fun z ↦ by
    rw [hopu_eq_div]; simp only [burgersDivergenceRhs_def]
    have hp1 : Function.Periodic (fun y ↦ -(1 / 2 : ℝ) * (u y) ^ 2) (2 * Real.pi) :=
      fun y ↦ by simp [hu_per y]
    rw [hp1.deriv z, hu_per.deriv.deriv z]
  have hopu_c : ∀ z : ℝ, (opu z : ℂ) =
      ∑ p ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
        R_v p * Complex.exp (Complex.I * (p : ℂ) * z) := by
    intro z
    have hcont_rhs : Continuous (fun y : ℝ ↦
        ∑ p ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
          R_v p * Complex.exp (Complex.I * (p : ℂ) * y)) := by fun_prop
    have heq := eq_of_periodic_of_periodicFourierCoeff_eq
      (f := fun y : ℝ ↦ (opu y : ℂ))
      (Complex.continuous_ofReal.comp hopu_smooth.continuous) hcont_rhs
      (fun y ↦ congr_arg Complex.ofReal (hopu_per y))
      (fun y ↦ by
        refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 1
        rw [show Complex.I * (p : ℂ) * ((y + 2 * Real.pi : ℝ) : ℂ) =
            Complex.I * (p : ℂ) * (y : ℂ) + (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
            push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
      fun p ↦ ?_
    · exact congr_fun heq z
    · rw [hopu_spec p, periodicFourierCoeff_finset_sum _ _ fun _ _ ↦
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
      simp_rw [periodicFourierCoeff_const_mul, periodicFourierCoeff_exp]
      by_cases hp : p ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ)
      · rw [Finset.sum_eq_single p (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd hp h)]; simp
      · rw [Finset.sum_eq_zero fun j hj ↦ by simp [show j ≠ p from fun h ↦ hp (h ▸ hj)] ]
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hp
        push_cast at hp
        refine hopu_2N p ?_
        rw [lt_abs]; rcases hp with h1 | h2
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
  have hprod1 : periodicFourierCoeff (fun z : ℝ ↦ ((u z * opu z : ℝ) : ℂ)) κ =
      ∑ q ∈ Finset.Icc (-(N : ℤ)) N, v q * R_v (κ - q) := by
    rw [show (fun z : ℝ ↦ ((u z * opu z : ℝ) : ℂ)) =
        fun z : ℝ ↦
          (∑ j ∈ Finset.Icc (-(N : ℤ)) N, v j * Complex.exp (Complex.I * (j : ℂ) * z)) *
          (∑ p ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) ((2 * N : ℕ) : ℤ),
            R_v p * Complex.exp (Complex.I * (p : ℂ) * z)) from
        funext fun z ↦ by rw [Complex.ofReal_mul, hu_c z, hopu_c z],
      periodicFourierCoeff_trigProd (N := N) (L := 2 * N) v R_v κ]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_Icc] at hq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp only [κ]; rw [abs_le]; push_cast; omega) h]
  have hprod2 : periodicFourierCoeff
      (fun z : ℝ ↦ ((lowPassFilterReal M u z * lowPassFilterReal M opu z : ℝ) : ℂ)) κ =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) M,
        v q * (if |κ - q| ≤ (M : ℤ) then R_v (κ - q) else 0) := by
    have hfn : (fun z : ℝ ↦ ((lowPassFilterReal M u z * lowPassFilterReal M opu z : ℝ) : ℂ)) =
        fun z : ℝ ↦
          (∑ j ∈ Finset.Icc (-(M : ℤ)) M, v j * Complex.exp (Complex.I * (j : ℂ) * z)) *
          (∑ p ∈ Finset.Icc (-(M : ℤ)) M, R_v p * Complex.exp (Complex.I * (p : ℂ) * z)) := by
      ext z; rw [Complex.ofReal_mul, ofReal_lowPassFilterReal, ofReal_lowPassFilterReal,
        lowPassFilter_def, lowPassFilter_def]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hfc : periodicFourierCoeff (fun y ↦ (u y : ℂ)) j = v j := by
          dsimp only [u, burgersFullProfile]
          rw [periodicFourierCoeff_re_trigSum (burgersFullComplex_neg x) j,
            ite_eq_left_iff.mpr fun h ↦
              absurd (by rw [Finset.mem_Icc] at hj; rw [abs_le]; omega) h]
        rw [hfc]
      · refine Finset.sum_congr rfl fun p _ ↦ by rw [hopu_spec p]
    rw [hfn, periodicFourierCoeff_trigProd (N := M) (L := M) v R_v κ]
  let g : ℝ → ℝ := fun y ↦ u y * opu y - lowPassFilterReal M u y * lowPassFilterReal M opu y
  have hg_smooth : ContDiff ℝ 1 g :=
    ((hu_smooth.of_le (by simp)).mul (hopu_smooth.of_le (by simp))).sub
      (((contDiff_lowPassFilterReal M u).of_le (by simp)).mul
        ((contDiff_lowPassFilterReal M opu).of_le (by simp)))
  have hg_per : Function.Periodic g (2 * Real.pi) := fun z ↦ by
    simp only [g, hu_per z, hopu_per z, periodic_lowPassFilterReal M u z,
      periodic_lowPassFilterReal M opu z]
  rw [vbPhysicalNoiseForcing_def]
  change -(periodicFourierCoeff (fun z ↦ ((deriv g z : ℝ) : ℂ)) κ) = _
  have hint_prod1 : IntervalIntegrable (fun z : ℝ ↦ ((u z * opu z : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp
      (hu_smooth.continuous.mul hopu_smooth.continuous)).intervalIntegrable 0 (2 * Real.pi)
  have hint_prod2 : IntervalIntegrable
      (fun z : ℝ ↦ ((lowPassFilterReal M u z * lowPassFilterReal M opu z : ℝ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp ((contDiff_lowPassFilterReal M u).continuous.mul
      (contDiff_lowPassFilterReal M opu).continuous)).intervalIntegrable 0 (2 * Real.pi)
  rw [periodicFourierCoeff_ofReal_deriv hg_smooth hg_per κ,
    show (fun z : ℝ ↦ (g z : ℂ)) = fun z : ℝ ↦ ((u z * opu z : ℝ) : ℂ) -
      ((lowPassFilterReal M u z * lowPassFilterReal M opu z : ℝ) : ℂ) from
      funext fun z ↦ by simp [g],
    periodicFourierCoeff_sub hint_prod1 hint_prod2, hprod1, hprod2]
  congr 1; congr 1
  exact sum_Icc_sub_resolved_eq_tail hMN κ (fun q ↦ v q * R_v (κ - q))
    (fun q ↦ v q * (if |κ - q| ≤ (M : ℤ) then R_v (κ - q) else 0))
    (fun _ hq ↦ by rw [ite_eq_left_iff.mpr fun h ↦ absurd hq.2 h])
    (fun _ _ hκq ↦ by rw [ite_eq_right (not_le.mpr hκq), mul_zero])

/-- Physical-space Liouville formula (`\eqref{VBf1term}`, line 462, with true $+ \nu u_{zz}$). -/
theorem vb_liouvilleOp_initial_noise_phi_eq_physical {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M)
    (hdealias : ∀ p : ℤ, (N : ℤ) < |p| →
      burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p = 0) :
    liouvilleOp (burgersTruncField M N ν)
        (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPhiIdx M k)))) x =
      (vbPhysicalNoiseForcing M (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile x) (k.1 + 1 : ℤ)).re := by
  rw [vb_liouvilleOp_initial_noise_phi_spectral hMN ν x k,
    vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum hMN ν x k]
  congr 2; congr 1
  exact (sum_tail_swap_Icc (M := M) (N := N) (k.1 + 1 : ℤ) (burgersFullComplex x)
    (burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N))
    (fun _ hq ↦ burgersFullComplex_of_gt hq) hdealias).symm

/-- Physical-space Liouville formula (`\eqref{VBf2term}`, line 467, with true $+ \nu u_{zz}$). -/
theorem vb_liouvilleOp_initial_noise_psi_eq_physical {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (x : BurgersTruncState M N) (k : Fin M)
    (hdealias : ∀ p : ℤ, (N : ℤ) < |p| →
      burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p = 0) :
    liouvilleOp (burgersTruncField M N ν)
        (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPsiIdx M k)))) x =
      (vbPhysicalNoiseForcing M (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile x) (k.1 + 1 : ℤ)).im := by
  rw [vb_liouvilleOp_initial_noise_psi_spectral hMN ν x k,
    vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum hMN ν x k]
  congr 2; congr 1
  exact (sum_tail_swap_Icc (M := M) (N := N) (k.1 + 1 : ℤ) (burgersFullComplex x)
    (burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N))
    (fun _ hq ↦ burgersFullComplex_of_gt hq) hdealias).symm

/-- **Koopman evolution $e^{t\mathcal{L}} \mathcal{L} A_k^{(1)}(0; x)$** (line 462). -/
theorem vb_koopmanOp_liouvilleOp_initial_noise_phi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (Φ : ℝ → BurgersTruncState M N → BurgersTruncState M N) (t : ℝ)
    (x : BurgersTruncState M N) (k : Fin M)
    (hdealias : ∀ p : ℤ, (N : ℤ) < |p| →
      burgersFourierRhs ν (burgersFullComplex (Φ t x)) (Finset.Icc (-(N : ℤ)) N) p = 0) :
    Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp (burgersTruncField M N ν)
          (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPhiIdx M k))))) x =
      (vbPhysicalNoiseForcing M (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile (Φ t x)) (k.1 + 1 : ℤ)).re :=
  (Dynamics.Semigroup.koopmanOp_apply Φ t _ x).trans
    (vb_liouvilleOp_initial_noise_phi_eq_physical hMN ν (Φ t x) k hdealias)

/-- **Koopman evolution $e^{t\mathcal{L}} \mathcal{L} A_k^{(2)}(0; x)$** (line 467). -/
theorem vb_koopmanOp_liouvilleOp_initial_noise_psi {M N : ℕ} (hMN : M ≤ N) (ν : ℝ)
    (Φ : ℝ → BurgersTruncState M N → BurgersTruncState M N) (t : ℝ)
    (x : BurgersTruncState M N) (k : Fin M)
    (hdealias : ∀ p : ℤ, (N : ℤ) < |p| →
      burgersFourierRhs ν (burgersFullComplex (Φ t x)) (Finset.Icc (-(N : ℤ)) N) p = 0) :
    Dynamics.Semigroup.koopmanOp Φ t
        (liouvilleOp (burgersTruncField M N ν)
          (zwanzigQ (liouvilleOp (burgersTruncField M N ν) (resCoord (splitPsiIdx M k))))) x =
      (vbPhysicalNoiseForcing M (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile (Φ t x)) (k.1 + 1 : ℤ)).im :=
  (Dynamics.Semigroup.koopmanOp_apply Φ t _ x).trans
    (vb_liouvilleOp_initial_noise_psi_eq_physical hMN ν (Φ t x) k hdealias)

end InitialNoiseAndPhysicalSpace

/-! ### Bandlimited dealiasing non-vacuity (`2 * L ≤ N`) -/

section BandlimitedDealiasing

/-- Sufficiency of the $2/3$-rule bandlimit hypothesis (`2 * L ≤ N` and vanishing above mode $L$)
for the dealiasing hypothesis `hdealias` of `vb_liouvilleOp_initial_noise_phi_eq_physical` and
`vb_liouvilleOp_initial_noise_psi_eq_physical`. -/
theorem burgersFourierRhs_eq_zero_of_bandlimited {M N L : ℕ} (h2LN : 2 * L ≤ N) (ν : ℝ)
    {x : BurgersTruncState M N}
    (hband : ∀ r : ℤ, (L : ℤ) < |r| → burgersFullComplex x r = 0)
    {p : ℤ} (hp : (N : ℤ) < |p|) :
    burgersFourierRhs ν (burgersFullComplex x) (Finset.Icc (-(N : ℤ)) N) p = 0 := by
  rw [burgersFourierRhs_apply]
  have hpL : (L : ℤ) < |p| := by rw [lt_abs] at hp ⊢; omega
  have hsum0 : (∑ r ∈ Finset.Icc (-(N : ℤ)) N,
      burgersFullComplex x r * burgersFullComplex x (p - r)) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : (L : ℤ) < |r|
    · rw [hband r hr, zero_mul]
    · have hpr : (L : ℤ) < |p - r| := by
        rw [not_lt, abs_le] at hr; rw [lt_abs] at hp ⊢; omega
      rw [hband (p - r) hpr, mul_zero]
  rw [hsum0, hband p hpL]; ring

private noncomputable def bandlimitedStateOneFour (a b c d : ℝ) : BurgersTruncState 1 4 :=
  (splitModeEquiv 1 (fun _ ↦ a, fun _ ↦ b),
   splitModeEquiv (4 - 1)
     (fun j ↦ if j.1 = 0 then c else 0, fun j ↦ if j.1 = 0 then d else 0))

private lemma bandlimitedStateOneFour_band {a b c d : ℝ} {r : ℤ} (hr : (2 : ℤ) < |r|) :
    burgersFullComplex (bandlimitedStateOneFour a b c d) r = 0 := by
  have hnat : 2 < r.natAbs := by rw [← Int.natCast_natAbs] at hr; exact_mod_cast hr
  have hphi : burgersFullPhi (bandlimitedStateOneFour a b c d) r = 0 := by
    rw [burgersFullPhi_def]
    dsimp only [bandlimitedStateOneFour]
    by_cases hr4 : r.natAbs ≤ 4
    · have hne0 : r.natAbs - 1 - 1 ≠ 0 := by omega
      simp only [show r.natAbs ≠ 0 by omega, ↓reduceDIte, show ¬ r.natAbs ≤ 1 by omega, hr4,
        splitModeEquiv_apply_phiIdx, hne0, ↓reduceIte]
    · simp only [show r.natAbs ≠ 0 by omega, ↓reduceDIte, hr4]
  have hpsi : burgersFullPsi (bandlimitedStateOneFour a b c d) r = 0 := by
    rw [burgersFullPsi_def]
    dsimp only [bandlimitedStateOneFour]
    by_cases hr4 : r.natAbs ≤ 4
    · have hne0 : r.natAbs - 1 - 1 ≠ 0 := by omega
      simp only [show r.natAbs ≠ 0 by omega, ↓reduceDIte, show ¬ r.natAbs ≤ 1 by omega, hr4,
        splitModeEquiv_apply_psiIdx, hne0, ↓reduceIte]
      split_ifs <;> simp
    · simp only [show r.natAbs ≠ 0 by omega, ↓reduceDIte, hr4]
  simp [burgersFullComplex_apply, hphi, hpsi]

private lemma bandlimitedStateOneFour_modes (a b c d : ℝ) :
    let x := bandlimitedStateOneFour a b c d
    burgersFullPhi x 1 = a ∧ burgersFullPhi x (-1) = a ∧
      burgersFullPsi x 1 = b ∧ burgersFullPsi x (-1) = -b ∧
      burgersFullPhi x 2 = c ∧ burgersFullPhi x (-2) = c ∧
      burgersFullPsi x 2 = d ∧ burgersFullPsi x (-2) = -d ∧
      burgersFullComplex x 1 = (a : ℂ) + Complex.I * (b : ℂ) ∧
      burgersFullComplex x (-1) = (a : ℂ) - Complex.I * (b : ℂ) ∧
      burgersFullComplex x 2 = (c : ℂ) + Complex.I * (d : ℂ) ∧
      burgersFullComplex x (-2) = (c : ℂ) - Complex.I * (d : ℂ) := by
  intro x
  have hp1 : burgersFullPhi x 1 = a := by
    dsimp only [x, bandlimitedStateOneFour]; rw [burgersFullPhi_def]
    norm_num [splitModeEquiv_apply_phiIdx]
  have hpm1 : burgersFullPhi x (-1) = a := by rw [burgersFullPhi_neg, hp1]
  have hq1 : burgersFullPsi x 1 = b := by
    dsimp only [x, bandlimitedStateOneFour]; rw [burgersFullPsi_def]
    norm_num [splitModeEquiv_apply_psiIdx]
  have hqm1 : burgersFullPsi x (-1) = -b := by rw [burgersFullPsi_neg, hq1]
  have hp2 : burgersFullPhi x 2 = c := by
    dsimp only [x, bandlimitedStateOneFour]; rw [burgersFullPhi_def]
    norm_num [splitModeEquiv_apply_phiIdx]
  have hpm2 : burgersFullPhi x (-2) = c := by rw [burgersFullPhi_neg, hp2]
  have hq2 : burgersFullPsi x 2 = d := by
    dsimp only [x, bandlimitedStateOneFour]; rw [burgersFullPsi_def]
    norm_num [splitModeEquiv_apply_psiIdx]
  have hqm2 : burgersFullPsi x (-2) = -d := by rw [burgersFullPsi_neg, hq2]
  refine ⟨hp1, hpm1, hq1, hqm1, hp2, hpm2, hq2, hqm2, ?_, ?_, ?_, ?_⟩
  · rw [burgersFullComplex_apply, hp1, hq1]
  · rw [burgersFullComplex_apply, hpm1, hqm1]; push_cast; ring
  · rw [burgersFullComplex_apply, hp2, hq2]
  · rw [burgersFullComplex_apply, hpm2, hqm2]; push_cast; ring

private lemma vbPhysicalNoiseForcing_one_four_bandlimited_eq (ν a b c d : ℝ) :
    let x := bandlimitedStateOneFour a b c d
    vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp ν)
        (burgersFullProfile x) 1 =
      -(Complex.I *
        (burgersFullComplex x (-2) *
            (-(Complex.I * 3 / 2) * (2 * burgersFullComplex x 1 * burgersFullComplex x 2)) +
          burgersFullComplex x (-1) *
            (-(Complex.I * 2 / 2) * (burgersFullComplex x 1 * burgersFullComplex x 1) -
              (ν : ℂ) * 4 * burgersFullComplex x 2) +
          burgersFullComplex x 2 *
            (-(Complex.I * (-1) / 2) * (2 * burgersFullComplex x (-2) * burgersFullComplex x 1) -
              (ν : ℂ) * 1 * burgersFullComplex x (-1)))) := by
  intro x
  have h1 : (1 : ℤ) = ((0 : Fin 1).1 + 1 : ℤ) := rfl
  have hIcc : Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ) =
      {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
  have hfilter : ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ).filter
      (fun q ↦ ((1 : ℕ) : ℤ) < |q| ∨ ((1 : ℕ) : ℤ) < |((0 : Fin 1).1 + 1 : ℤ) - q|) =
      {-4, -3, -2, -1, 2, 3, 4} := by decide
  rw [h1, vbPhysicalNoiseForcing_viscousBurgersSpatialOp_eq_sum (by decide : 1 ≤ 4) ν x 0,
    hIcc, hfilter]
  simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add]
  have hsub_outer :
      (∑ q ∈ ({-4, -3, -2, -1, 2, 3, 4} : Finset ℤ),
        burgersFullComplex x q * burgersFourierRhs ν (burgersFullComplex x)
          {-4, -3, -2, -1, 0, 1, 2, 3, 4} (1 - q)) =
      ∑ q ∈ ({-2, -1, 2} : Finset ℤ),
        burgersFullComplex x q * burgersFourierRhs ν (burgersFullComplex x)
          {-4, -3, -2, -1, 0, 1, 2, 3, 4} (1 - q) := by
    refine (Finset.sum_subset (by decide) fun q _ hq ↦ ?_).symm
    have hgt : (2 : ℤ) < |q| := by revert q; decide
    rw [bandlimitedStateOneFour_band hgt, zero_mul]
  have hsub_inner : ∀ κ : ℤ,
      (∑ r ∈ ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ),
        burgersFullComplex x r * burgersFullComplex x (κ - r)) =
      ∑ r ∈ ({-2, -1, 1, 2} : Finset ℤ),
        burgersFullComplex x r * burgersFullComplex x (κ - r) := fun κ ↦
    (Finset.sum_subset (by decide) fun r _ hr ↦ by
      by_cases hr0 : r = 0
      · subst hr0; simp
      · have hgt : (2 : ℤ) < |r| := by revert r hr hr0; decide
        rw [bandlimitedStateOneFour_band hgt, zero_mul]).symm
  rw [hsub_outer, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [burgersFourierRhs_apply, hsub_inner]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
  have hgt_phi : ∀ {p : ℤ}, (2 : ℤ) < |p| → burgersFullPhi x p = 0 := fun hr ↦ by
    simpa [burgersFullComplex_apply] using congrArg Complex.re (bandlimitedStateOneFour_band hr)
  have hgt_psi : ∀ {p : ℤ}, (2 : ℤ) < |p| → burgersFullPsi x p = 0 := fun hr ↦ by
    simpa [burgersFullComplex_apply] using congrArg Complex.im (bandlimitedStateOneFour_band hr)
  simp only [hgt_phi (by decide : (2 : ℤ) < |3|), hgt_psi (by decide : (2 : ℤ) < |3|),
    hgt_phi (by decide : (2 : ℤ) < |-3|), hgt_psi (by decide : (2 : ℤ) < |-3|),
    hgt_phi (by decide : (2 : ℤ) < |4|), hgt_psi (by decide : (2 : ℤ) < |4|),
    hgt_phi (by decide : (2 : ℤ) < |5|), hgt_psi (by decide : (2 : ℤ) < |5|),
    Complex.ofReal_zero]
  norm_num [Complex.I_sq]; ring

/-- **Non-vacuity witness for `\eqref{VBf1term}` under `hdealias`**: at $M = 1, N = 4, L = 2,
\nu = 0.1$ with $v_1 = 1, v_2 = i$ (`bandlimitedStateOneFour 1 0 0 1`), the dealiasing condition
`hdealias` holds genuinely (`2 * L ≤ N`) alongside nonzero initial noise ($1$) and nonzero
physical-space Liouville forcing (`-(7 / 2)`). -/
theorem vb_bandlimited_dealias_phi_witness :
    ∃ x : BurgersTruncState 1 4,
      (∀ p : ℤ, (4 : ℤ) < |p| →
        burgersFourierRhs (1 / 10) (burgersFullComplex x) (Finset.Icc (-4 : ℤ) 4) p = 0) ∧
      zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPhiIdx 1 0))) x = 1 ∧
      liouvilleOp (burgersTruncField 1 4 (1 / 10))
          (zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPhiIdx 1 0)))) x =
        -(7 / 2) ∧
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re = -(7 / 2) := by
  let x : BurgersTruncState 1 4 := bandlimitedStateOneFour 1 0 0 1
  have hdealias : ∀ p : ℤ, (4 : ℤ) < |p| →
      burgersFourierRhs (1 / 10) (burgersFullComplex x) (Finset.Icc (-4 : ℤ) 4) p = 0 :=
    fun p hp ↦ burgersFourierRhs_eq_zero_of_bandlimited (L := 2) (by decide) (1 / 10)
      (fun _ hr ↦ bandlimitedStateOneFour_band hr) hp
  obtain ⟨hp1, hpm1, hq1, hqm1, hp2, hpm2, hq2, hqm2, hv1, hvm1, hv2, hvm2⟩ :=
    bandlimitedStateOneFour_modes 1 0 0 1
  have hnoise :
      zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPhiIdx 1 0))) x =
        1 := by
    have hIcc : Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ) =
        {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
    have hfilter : ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ).filter
        (fun p ↦ ((1 : ℕ) : ℤ) < |p| ∨ ((1 : ℕ) : ℤ) < |((0 : Fin 1).1 + 1 : ℤ) - p|) =
        {-4, -3, -2, -1, 2, 3, 4} := by decide
    rw [vb_initial_noise_phi (by decide : 1 ≤ 4) (1 / 10) x 0, hIcc, hfilter]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add]
    have hsub :
        (∑ p ∈ ({-4, -3, -2, -1, 2, 3, 4} : Finset ℤ),
          burgersFullPhi x p * burgersFullPsi x (1 - p)) =
        ∑ p ∈ ({-2, -1, 2} : Finset ℤ),
          burgersFullPhi x p * burgersFullPsi x (1 - p) := by
      refine (Finset.sum_subset (by decide) fun p _ hp ↦ ?_).symm
      have hgt : (2 : ℤ) < |p| := by revert p; decide
      have hbc := bandlimitedStateOneFour_band (a := 1) (b := 0) (c := 0) (d := 1) hgt
      have hphi0 : burgersFullPhi x p = 0 := by
        simpa [burgersFullComplex_apply] using congrArg Complex.re hbc
      rw [hphi0, zero_mul]
    rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hpsi3 : burgersFullPsi x 3 = 0 := by
      simpa [burgersFullComplex_apply] using congrArg Complex.im
        (bandlimitedStateOneFour_band (a := 1) (b := 0) (c := 0) (d := 1)
          (by decide : (2 : ℤ) < |3|))
    dsimp only [x]
    norm_num [hp2, hpm2, hpm1, hq2, hqm1, hpsi3]
  have hphys :
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).re = -(7 / 2) := by
    dsimp only [x]; rw [vbPhysicalNoiseForcing_one_four_bandlimited_eq, hv1, hvm1, hv2, hvm2]
    norm_num [Complex.I_sq]
  exact ⟨x, hdealias, hnoise,
    (vb_liouvilleOp_initial_noise_phi_eq_physical (by decide : 1 ≤ 4) (1 / 10) x 0 hdealias).trans
      hphys,
    hphys⟩

/-- **Non-vacuity witness for `\eqref{VBf2term}` under `hdealias`**: at $M = 1, N = 4, L = 2,
\nu = 0.1$ with $v_1 = 1, v_2 = 1$ (`bandlimitedStateOneFour 1 0 1 0`), the dealiasing condition
`hdealias` holds genuinely (`2 * L ≤ N`) alongside nonzero initial noise (`-1`) and nonzero
physical-space Liouville forcing (`1 / 2`). -/
theorem vb_bandlimited_dealias_psi_witness :
    ∃ x : BurgersTruncState 1 4,
      (∀ p : ℤ, (4 : ℤ) < |p| →
        burgersFourierRhs (1 / 10) (burgersFullComplex x) (Finset.Icc (-4 : ℤ) 4) p = 0) ∧
      zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPsiIdx 1 0))) x =
        -1 ∧
      liouvilleOp (burgersTruncField 1 4 (1 / 10))
          (zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPsiIdx 1 0)))) x =
        1 / 2 ∧
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im = 1 / 2 := by
  let x : BurgersTruncState 1 4 := bandlimitedStateOneFour 1 0 1 0
  have hdealias : ∀ p : ℤ, (4 : ℤ) < |p| →
      burgersFourierRhs (1 / 10) (burgersFullComplex x) (Finset.Icc (-4 : ℤ) 4) p = 0 :=
    fun p hp ↦ burgersFourierRhs_eq_zero_of_bandlimited (L := 2) (by decide) (1 / 10)
      (fun _ hr ↦ bandlimitedStateOneFour_band hr) hp
  obtain ⟨hp1, hpm1, hq1, hqm1, hp2, hpm2, hq2, hqm2, hv1, hvm1, hv2, hvm2⟩ :=
    bandlimitedStateOneFour_modes 1 0 1 0
  have hnoise :
      zwanzigQ (liouvilleOp (burgersTruncField 1 4 (1 / 10)) (resCoord (splitPsiIdx 1 0))) x =
        -1 := by
    have hIcc : Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ) =
        {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide
    have hfilter : ({-4, -3, -2, -1, 0, 1, 2, 3, 4} : Finset ℤ).filter
        (fun p ↦ ((1 : ℕ) : ℤ) < |p| ∨ ((1 : ℕ) : ℤ) < |((0 : Fin 1).1 + 1 : ℤ) - p|) =
        {-4, -3, -2, -1, 2, 3, 4} := by decide
    rw [vb_initial_noise_psi (by decide : 1 ≤ 4) (1 / 10) x 0, hIcc, hfilter]
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_add]
    have hsub :
        (∑ p ∈ ({-4, -3, -2, -1, 2, 3, 4} : Finset ℤ),
          (burgersFullPhi x p * burgersFullPhi x (1 - p) -
           burgersFullPsi x p * burgersFullPsi x (1 - p))) =
        ∑ p ∈ ({-2, -1, 2} : Finset ℤ),
          (burgersFullPhi x p * burgersFullPhi x (1 - p) -
           burgersFullPsi x p * burgersFullPsi x (1 - p)) := by
      refine (Finset.sum_subset (by decide) fun p _ hp ↦ ?_).symm
      have hgt : (2 : ℤ) < |p| := by revert p; decide
      have hbc := bandlimitedStateOneFour_band (a := 1) (b := 0) (c := 1) (d := 0) hgt
      have hphi0 : burgersFullPhi x p = 0 := by
        simpa [burgersFullComplex_apply] using congrArg Complex.re hbc
      have hpsi0 : burgersFullPsi x p = 0 := by
        simpa [burgersFullComplex_apply] using congrArg Complex.im hbc
      rw [hphi0, hpsi0, zero_mul, zero_mul, sub_zero]
    rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hphi3 : burgersFullPhi x 3 = 0 := by
      simpa [burgersFullComplex_apply] using congrArg Complex.re
        (bandlimitedStateOneFour_band (a := 1) (b := 0) (c := 1) (d := 0)
          (by decide : (2 : ℤ) < |3|))
    have hpsi3 : burgersFullPsi x 3 = 0 := by
      simpa [burgersFullComplex_apply] using congrArg Complex.im
        (bandlimitedStateOneFour_band (a := 1) (b := 0) (c := 1) (d := 0)
          (by decide : (2 : ℤ) < |3|))
    dsimp only [x] at hphi3 hpsi3 ⊢
    norm_num [hp2, hpm2, hpm1, hq2, hqm2, hqm1, hphi3, hpsi3]
  have hphys :
      (vbPhysicalNoiseForcing 1 (TauCeti.PDE.viscousBurgersSpatialOp (1 / 10))
        (burgersFullProfile x) 1).im = 1 / 2 := by
    dsimp only [x]; rw [vbPhysicalNoiseForcing_one_four_bandlimited_eq, hv1, hvm1, hv2, hvm2]
    norm_num [Complex.I_sq]
  exact ⟨x, hdealias, hnoise,
    (vb_liouvilleOp_initial_noise_psi_eq_physical (by decide : 1 ≤ 4) (1 / 10) x 0 hdealias).trans
      hphys,
    hphys⟩

end BandlimitedDealiasing

end Papers.arxiv_2506_19274
end
