module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dyachenko, Dmitry E. Pelinovsky,
   "Bifurcations of unstable eigenvalues for Stokes waves derived from conserved energy",
   arXiv:2503.15713 (v1), https://arxiv.org/abs/2503.15713. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15713.BifurcationContinuity

/-!
# Scalar Lyapunov--Schmidt Bifurcation Equation and Eigenfunction Reconstruction

This module proves the bordered Lyapunov--Schmidt reduction identities needed for Section 4 of
`arXiv:2503.15713v1`:

* Eigenfunction reconstruction (`spectralReal_of_bifurcationOp`,
  `spectralComplex_of_bifurcationOp`) from bordered solutions `bifurcationOp c η σ x =
  bifurcationRhs η` with `domBeta x = 0` to the real and purely imaginary spectral eigenvalue
  problems `\eqref{spec-Bab-eq}`.
* Zeroth- and first-order bordered solutions `bifX0` and `bifU0`, connecting the unperturbed
  inverse `(bifurcationOp0 c (η c)).inverse` to `criticalDeterminant c (η c) (dη c)` and
  `normalFormB`.
* Scalar bifurcation function `bifScalar η dη c σ := D(c) + σ * bifG η c σ`, continuity of
  `bifG` at `(c₀, 0)` with `bifG η c₀ 0 = B`,
  and equivalence between `bifScalar η dη c σ = 0` and the solvability condition `domBeta x = 0`.

## Main declarations

* `Papers.arxiv_2503_15713.spectralReal_of_bifurcationOp`,
  `Papers.arxiv_2503_15713.spectralComplex_of_bifurcationOp`: eigenfunction reconstruction.
* `Papers.arxiv_2503_15713.bifX0`, `Papers.arxiv_2503_15713.bifurcationOp0_bifX0`,
  `Papers.arxiv_2503_15713.domBeta_bifurcationOp0_inverse`,
  `Papers.arxiv_2503_15713.inner0_derivOp_bifurcationPerturb_bifX0`,
  `Papers.arxiv_2503_15713.domBeta_inverse_bifurcationPerturb_bifX0`: bordered operator
  reduction identities.
* `Papers.arxiv_2503_15713.bifG`, `Papers.arxiv_2503_15713.bifScalar`,
  `Papers.arxiv_2503_15713.bifG_at_crit`,
  `Papers.arxiv_2503_15713.domBeta_eq_zero_of_bifScalar_eq_zero`,
  `Papers.arxiv_2503_15713.continuousAt_bifG_at_crit`,
  `Papers.arxiv_2503_15713.continuousOn_bifScalar_sigma`: scalar bifurcation equation
  `D(c) + σ * g(c, σ) = 0` and its regularity.

## Source correspondence

* `main.tex` (`\label{sec-4}`, lines 625–713):
  * Theorem 2: Puiseux-scaled
    bordered Lyapunov--Schmidt reduction to a scalar equation in `σ = λ²`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology UnitAddTorus
open scoped InnerProductSpace

namespace Papers.arxiv_2503_15713

/-! ### Helper Sobolev & Fourier Identities -/

private lemma toLower_toLower_nf {m₁ m₂ m₃ : ℕ} (h12 : m₁ ≤ m₂) (h23 : m₂ ≤ m₃) (u : Hper m₃) :
    PeriodicSobolev.toLower h12 (PeriodicSobolev.toLower h23 u) =
      PeriodicSobolev.toLower (h12.trans h23) u :=
  PeriodicSobolev.ext (by simp [PeriodicSobolev.val_toLower])

private lemma inner0_zero_right_nf (f : Hper 0) : inner0 f 0 = 0 := by
  rw [inner0_def, inner_zero_right, mul_zero]

private lemma inner0_constOne_kOp0_nf (w : Hper 1) : inner0 (constOne 0) (kOp 0 w) = 0 := by
  have h := inner0_constOne_kOp 0 w
  rwa [toLower_self_zero_pub] at h

private lemma toLower_derivOp2_eq_derivOp0_nf (η : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) =
      derivOp 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) η) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_) <;>
    simp [PeriodicSobolev.val_toLower]

private lemma kInv0_derivOp_lower (η : Hper 3) :
    PeriodicSobolev.toLower (Nat.zero_le 1)
        (kInv0 0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))) =
      PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 η) := by
  rw [toLower_derivOp2_eq_derivOp0_nf, kInv0_derivOp, ← toLower_hilbertOp (by omega : 1 ≤ 3),
    toLower_toLower_nf]

private lemma inner0_derivOp_hilbertOp_nf (η : Hper 3) (v : Hper 1) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
        (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v)) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
        (PeriodicSobolev.toLower (Nat.zero_le 1) v) := by
  rw [inner0_hilbertOp_skew, toLower_derivOp2_eq_derivOp0_nf, ← inner0_neg_left,
    neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) η]

private lemma inner0_derivOp_self_ne_zero {η : Hper 3} (hd : derivOp 2 η ≠ 0) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η))
      (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)) ≠ 0 := by
  have hd0 : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) ≠ 0 := fun h ↦
    hd (PeriodicSobolev.toLower_injective (Nat.zero_le 2) (h.trans (map_zero _).symm))
  rw [inner0_def, real_inner_self_eq_norm_sq]
  exact mul_ne_zero (inv_pos.2 Real.two_pi_pos).ne'
    (sq_pos_of_ne_zero (norm_ne_zero_iff.2 hd0)).ne'

/-! ### Eigenfunction Reconstruction from Bordered Lyapunov--Schmidt Solutions -/

private lemma bifurcationOp_eq_rhs_parts {c : ℝ} {η : Hper 3}
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    (hd : derivOp 2 η ≠ 0) {σ : ℝ} (hσ1 : σ ≠ 1) {x : BifurcationDom}
    (hsol : bifurcationOp c η σ x = bifurcationRhs η) (hbeta : domBeta x = 0) :
    let vOdd : Hper 1 := x.1.1
    let vEven : Hper 1 := x.2.1
    let wEven : Hper 1 := x.2.2
    let wOdd : Hper 1 := kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd))
    vOdd ≠ 0 ∧
      kOp 0 wOdd = mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd) ∧
      kOp 0 wEven = σ • mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) vEven) ∧
      lOp c η vOdd = σ • (mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wOdd) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vEven)) ∧
      lOp c η vEven = mAdjOp η (PeriodicSobolev.toLower (Nat.zero_le 1) wEven) -
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) vOdd) := by
  rcases x with ⟨⟨vO, β⟩, ⟨vE, wE⟩⟩
  rw [domBeta_apply] at hbeta
  subst hbeta
  dsimp only
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let vO₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1) (vO : Hper 1)
  let vE₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1) (vE : Hper 1)
  let wE₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1) (wE : Hper 1)
  let wO : Hper 1 := kInv0 0 (mOp η vO₀)
  let wO₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 1) wO
  have hvO_prop : IsOddPeriodic vO₀ := (mem_oddSubmodule_iff 1 _).1 vO.2
  have hvE_prop : IsEvenPeriodic vE₀ := (mem_evenSubmodule_iff 1 _).1 vE.2
  have hwE_prop : IsEvenPeriodic wE₀ := (mem_evenSubmodule_iff 1 _).1 wE.2
  have hm_vO_odd : IsOddPeriodic (mOp η vO₀) := heven.mOp_odd hvO_prop
  have hwO_odd : IsOddPeriodic wO₀ := isOddPeriodic_kInv0_pub hm_vO_odd
  have hm_vE_even : IsEvenPeriodic (mOp η vE₀) := heven.mOp_even hvE_prop
  rw [bifurcationOp_apply, bifurcationOp0_apply, bifurcationPerturb_apply,
    bifurcationRhs_def] at hsol
  have h12 : inner0 dη₀ vO₀ = inner0 dη₀ dη₀ := by
    have h := congrArg (fun z : BifurcationCod ↦ z.1.2) hsol
    change inner0 dη₀ vO₀ - σ * 0 = inner0 dη₀ dη₀ at h
    simpa only [mul_zero, sub_zero] using h
  have hvO_ne : (vO : Hper 1) ≠ 0 := by
    intro h0
    have hv0 : vO₀ = 0 := by dsimp only [vO₀]; rw [h0, map_zero]
    rw [hv0, inner0_zero_right_nf] at h12
    exact inner0_derivOp_self_ne_zero hd h12.symm
  let γ : ℝ := inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 η))
    vE₀
  have h22_raw : kOp 0 (wE : Hper 1) + γ • constOne 0 - σ • mOp η vE₀ = 0 := by
    have h := congrArg (fun z : BifurcationCod ↦ (z.2.2 : Hper 0)) hsol
    change (evenProj 0 (kOp 0 (wE : Hper 1) + γ • constOne 0) : Hper 0) -
        σ • (evenProj 0 (mOp η vE₀) : Hper 0) = 0 at h
    have hk_even : IsEvenPeriodic (kOp 0 (wE : Hper 1)) := by
      have hk' := IsEvenPeriodic.kOp (m := 0) hwE_prop
      rwa [toLower_self_zero_pub] at hk'
    rwa [evenProj0_eq_self (hk_even.add (IsEvenPeriodic.smul γ isEvenPeriodic_constOne)),
      evenProj0_eq_self hm_vE_even] at h
  have hγ0 : γ = 0 := by
    have h0 := congrArg (inner0 (constOne 0)) h22_raw
    have hm1 : inner0 (constOne 0) (mOp η vE₀) = γ := by
      rw [inner0_comm (constOne 0), inner0_mOp_left, mAdjOp_constOne, inner0_comm]
    rw [inner0_sub_right, inner0_add_right, inner0_smul_right, inner0_smul_right,
      inner0_constOne_kOp0_nf, zero_add, inner0_constOne_self, mul_one, hm1,
      inner0_zero_right_nf] at h0
    have hfac : (1 - σ) * γ = 0 := by linarith
    exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hσ1.symm)
  have hk_wE : kOp 0 (wE : Hper 1) = σ • mOp η vE₀ := by
    rw [hγ0, zero_smul, add_zero] at h22_raw
    exact sub_eq_zero.1 h22_raw
  have hk_wO : kOp 0 wO = mOp η vO₀ := by
    refine kOp_kInv0_of_zeroMean ?_
    rw [toLower_self_zero_pub]
    exact inner0_eq_zero_of_even_odd isEvenPeriodic_constOne hm_vO_odd
  have hl_vE : lOp c η (vE : Hper 1) = mAdjOp η wE₀ - (2 * c) • hilbertOp 0 vO₀ := by
    have h := congrArg (fun z : BifurcationCod ↦ (z.2.1 : Hper 0)) hsol
    change (evenProj 0 (lOp c η (vE : Hper 1) - mAdjOp η wE₀ +
        (2 * c) • hilbertOp 0 vO₀) : Hper 0) - σ • (0 : Hper 0) = 0 at h
    have hH_even : IsEvenPeriodic (hilbertOp 0 vO₀) := by
      rw [← toLower_hilbertOp (Nat.zero_le 1)]
      exact hvO_prop.hilbertOp
    rw [evenProj0_eq_self
        (((heven.lOp_even c hvE_prop).sub (heven.mAdjOp_even hwE_prop)).add
          (IsEvenPeriodic.smul _ hH_even)),
      smul_zero, sub_zero] at h
    calc
      lOp c η (vE : Hper 1)
          = (lOp c η (vE : Hper 1) - mAdjOp η wE₀ + (2 * c) • hilbertOp 0 vO₀) +
              (mAdjOp η wE₀ - (2 * c) • hilbertOp 0 vO₀) := by module
      _ = mAdjOp η wE₀ - (2 * c) • hilbertOp 0 vO₀ := by rw [h, zero_add]
  have hl_vO : lOp c η (vO : Hper 1) = σ • (mAdjOp η wO₀ - (2 * c) • hilbertOp 0 vE₀) := by
    have h := congrArg (fun z : BifurcationCod ↦ (z.1.1 : Hper 0)) hsol
    change (oddProj 0 (lOp c η (vO : Hper 1) + (0 : ℝ) • dη₀) : Hper 0) -
        σ • (oddProj 0 (mAdjOp η wO₀ - (2 * c) • hilbertOp 0 vE₀) : Hper 0) = 0 at h
    have hH_odd : IsOddPeriodic (hilbertOp 0 vE₀) := by
      rw [← toLower_hilbertOp (Nat.zero_le 1)]
      exact hvE_prop.hilbertOp
    rw [zero_smul, add_zero, oddProj0_eq_self (heven.lOp_odd c hvO_prop),
      oddProj0_eq_self ((heven.mAdjOp_odd hwO_odd).sub (IsOddPeriodic.smul _ hH_odd))] at h
    exact sub_eq_zero.1 h
  exact ⟨hvO_ne, hk_wO, hk_wE, hl_vO, hl_vE⟩

/-- Eigenfunction reconstruction for real eigenvalues (`σ > 0`, `r ^ 2 = σ`): any solution `x`
of `bifurcationOp c η σ x = bifurcationRhs η` with `domBeta x = 0` yields an eigenfunction of
`IsSpectralEigenvalueReal c η r`. -/
theorem spectralReal_of_bifurcationOp {c : ℝ} {η : Hper 3}
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    (hd : derivOp 2 η ≠ 0) {σ r : ℝ} (hσ1 : σ ≠ 1) (hr : r ^ 2 = σ)
    {x : BifurcationDom} (hsol : bifurcationOp c η σ x = bifurcationRhs η)
    (hbeta : domBeta x = 0) :
    let v : Hper 1 := (x.1.1 : Hper 1) + r • (x.2.1 : Hper 1)
    let w : Hper 1 :=
      r • kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (x.1.1 : Hper 1))) +
        (x.2.2 : Hper 1)
    IsSpectralEigenvalueReal c η r v w := by
  obtain ⟨hvO_ne, hk_wO, hk_wE, hl_vO, hl_vE⟩ :=
    bifurcationOp_eq_rhs_parts heven hd hσ1 hsol hbeta
  dsimp only
  let vO := x.1.1
  let vE := x.2.1
  let wE := x.2.2
  let wO : Hper 1 := kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (vO : Hper 1)))
  have hv_ne : (vO : Hper 1) + r • (vE : Hper 1) ≠ 0 := by
    intro h0
    have hsum : ((r • vE : evenSubmodule 1) : Hper 1) + (vO : Hper 1) = 0 := by
      rw [SetLike.val_smul, add_comm, h0]
    have hvO_zero := ((evenSubmodule_add_oddSubmodule_eq_zero_iff (r • vE) vO).1 hsum).2
    exact hvO_ne (congrArg Subtype.val hvO_zero)
  rw [← hr] at hk_wE hl_vO
  rw [isSpectralEigenvalueReal_iff]
  refine ⟨Or.inl hv_ne, ?_, ?_⟩
  · simp only [map_add, map_smul, hk_wO, hk_wE]
    module
  · simp only [map_add, map_smul, hl_vO, hl_vE, smul_sub]
    module

/-- Eigenfunction reconstruction for purely imaginary eigenvalues (`σ < 0`, `ω ^ 2 = -σ`): any
solution `x` of `bifurcationOp c η σ x = bifurcationRhs η` with `domBeta x = 0` yields an
eigenfunction of `IsSpectralEigenvalueComplex c η ((ω : ℂ) * Complex.I)`. -/
theorem spectralComplex_of_bifurcationOp {c : ℝ} {η : Hper 3}
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    (hd : derivOp 2 η ≠ 0) {σ ω : ℝ} (hσ1 : σ ≠ 1) (hω : ω ^ 2 = -σ)
    {x : BifurcationDom} (hsol : bifurcationOp c η σ x = bifurcationRhs η)
    (hbeta : domBeta x = 0) :
    let vRe : Hper 1 := x.1.1
    let vIm : Hper 1 := ω • (x.2.1 : Hper 1)
    let wRe : Hper 1 := x.2.2
    let wIm : Hper 1 :=
      ω • kInv0 0 (mOp η (PeriodicSobolev.toLower (Nat.zero_le 1) (x.1.1 : Hper 1)))
    IsSpectralEigenvalueComplex c η ((ω : ℂ) * Complex.I) vRe vIm wRe wIm := by
  obtain ⟨hvO_ne, hk_wO, hk_wE, hl_vO, hl_vE⟩ :=
    bifurcationOp_eq_rhs_parts heven hd hσ1 hsol hbeta
  have hω2 : σ = -(ω ^ 2) := by linarith
  rw [hω2] at hk_wE hl_vO
  refine isSpectralEigenvalueComplex_of_imag (Or.inl hvO_ne) ?_ ?_ ?_ ?_
  · simp only [map_smul, hk_wE]
    module
  · simp only [map_smul, hk_wO]
  · simp only [map_smul, hl_vO, smul_sub, neg_sub]
    module
  · simp only [map_smul, hl_vE, smul_sub]

/-! ### Bordered Lyapunov--Schmidt Identities -/

/-- Zeroth-order bordered solution `x₀(c) = ((η', 0), (-∂_c η, 0))` in `BifurcationDom`. -/
def bifX0 {I : Set ℝ} {η dη : ℝ → Hper 3} (hbr : StokesWaveBranch I η dη)
    {c : ℝ} (hc : c ∈ I) : BifurcationDom :=
  ((⟨PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c)), by
      rw [mem_oddSubmodule_iff, toLower_toLower_nf]
      exact (hbr.even c hc).derivOp⟩,
    0),
   (⟨-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c)), by
      rw [mem_evenSubmodule_iff, map_neg, toLower_toLower_nf]
      exact (isEvenPeriodic_deriv_speed hbr hc).neg⟩,
    0))

/-- `bifX0 hbr hc` solves `bifurcationOp0 c (η c) (bifX0 hbr hc) = bifurcationRhs (η c)` for
every `c ∈ I`. -/
theorem bifurcationOp0_bifX0 {I : Set ℝ} {η dη : ℝ → Hper 3} (hbr : StokesWaveBranch I η dη)
    {c : ℝ} (hc : c ∈ I) :
    bifurcationOp0 c (η c) (bifX0 hbr hc) = bifurcationRhs (η c) := by
  unfold bifX0
  rw [bifurcationOp0_apply, bifurcationRhs_def]
  simp only [ZeroMemClass.coe_zero, map_zero, zero_smul, add_zero, sub_zero, map_neg,
    toLower_toLower_nf, inner0_neg_right, inner0_one_plus_two_kOp_deriv_speed hbr hc, neg_zero]
  have h11 : lOp c (η c) (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))) = 0 :=
    lOp_derivOp c (η c) (hbr.babenko c hc)
  have h21 : -(lOp c (η c) (PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c))) +
      (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))) = 0 := by
    have hspeed := lOp_deriv_speed_add hbr hc
    have hhd : hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))) =
        -(PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c))) := by
      rw [toLower_derivOp2_eq_derivOp0_nf, hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) (η c)]
    rw [hhd, smul_neg, ← neg_add, hspeed, neg_zero]
  simp only [h11, h21, map_zero]

/-- Explicit scalar formula for `domBeta ((bifurcationOp0 c (η c)).inverse g)` whenever
`bifurcationOp0 c (η c)` is invertible. -/
theorem domBeta_bifurcationOp0_inverse {c : ℝ} {η : Hper 3}
    (hη : IsBabenkoSolution c η)
    (heven : IsEvenPeriodic (PeriodicSobolev.toLower (Nat.zero_le 3) η))
    (hinv : (bifurcationOp0 c η).IsInvertible) (g : BifurcationCod) :
    let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
    domBeta ((bifurcationOp0 c η).inverse g) = inner0 dη₀ (g.1.1 : Hper 0) / inner0 dη₀ dη₀ := by
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η)
  let dη₁ : Hper 1 := PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 η)
  let u : BifurcationDom := (bifurcationOp0 c η).inverse g
  have happ : bifurcationOp0 c η u = g := hinv.self_apply_inverse g
  have h11 : oddProj 0 (lOp c η (domVOdd u) + domBeta u • dη₀) = g.1.1 := by
    have h := congrArg (fun z : BifurcationCod ↦ z.1.1) happ
    rcases u with ⟨⟨vO, β⟩, ⟨vE, wE⟩⟩
    simpa only [bifurcationOp0_apply, domVOdd_apply, domBeta_apply] using h
  have h11_val : lOp c η (domVOdd u) + domBeta u • dη₀ = (g.1.1 : Hper 0) := by
    have h := congrArg Subtype.val h11
    have hvO_odd : IsOddPeriodic (PeriodicSobolev.toLower (Nat.zero_le 1) (domVOdd u)) := by
      rcases u with ⟨⟨vO, β⟩, ⟨vE, wE⟩⟩
      simpa only [domVOdd_apply] using (mem_oddSubmodule_iff 1 _).1 vO.2
    rwa [oddProj0_eq_self ((heven.lOp_odd c hvO_odd).add (IsOddPeriodic.smul _ heven.derivOp))]
      at h
  have hd_inner : inner0 dη₀ (lOp c η (domVOdd u)) = 0 := by
    have hlow : PeriodicSobolev.toLower (Nat.zero_le 1) dη₁ = dη₀ := toLower_toLower_nf _ _ _
    rw [← hlow, ← inner0_lOp_symm, lOp_derivOp c η hη, inner0_def, inner_zero_left, mul_zero]
  have h0 := congrArg (inner0 dη₀) h11_val
  rw [inner0_add_right, inner0_smul_right, hd_inner, zero_add] at h0
  refine eq_div_of_mul_eq (fun hd0 ↦ ?_) h0
  have hd_zero : PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 η) = 0 :=
    inner0_self_eq_zero.1 hd0
  have happ0 : bifurcationOp0 c η ((0, (1 : ℝ)), (0, 0)) =
      bifurcationOp0 c η (0 : BifurcationDom) := by
    rw [map_zero, bifurcationOp0_apply, hd_zero]
    simp only [ZeroMemClass.coe_zero, map_zero, smul_zero, zero_smul, add_zero, sub_zero,
      inner0_zero_right_nf]
    rfl
  have hinj := congrArg (fun x : BifurcationDom ↦ x.1.2) (hinv.injective happ0)
  norm_num at hinj

/-- Identity `inner0 dη₀ (P(c) (bifX0 hbr hc)).1.1 = criticalDeterminant c (η c) (dη c)` for
every `c ∈ I`. -/
theorem inner0_derivOp_bifurcationPerturb_bifX0 {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I) :
    let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
    inner0 dη₀ ((bifurcationPerturb c (η c) (bifX0 hbr hc)).1.1 : Hper 0) =
      criticalDeterminant c (η c) (dη c) := by
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  have hev_η := hbr.even c hc
  have hev_dη := isEvenPeriodic_deriv_speed hbr hc
  have hp11_eq : ((bifurcationPerturb c (η c) (bifX0 hbr hc)).1.1 : Hper 0) =
      mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c))) +
        (2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) := by
    unfold bifX0
    rw [bifurcationPerturb_apply]
    simp only [toLower_toLower_nf, mOp_derivOp, kInv0_derivOp_lower, map_neg, smul_neg,
      sub_neg_eq_add]
    have hodd1 : IsOddPeriodic
        (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)))) :=
      hev_η.mAdjOp_odd hev_η.hilbertOp
    have hodd2 : IsOddPeriodic
        ((2 * c) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) :=
      IsOddPeriodic.smul _ (by rw [← toLower_hilbertOp (Nat.zero_le 3)]; exact hev_dη.hilbertOp)
    exact oddProj0_eq_self (hodd1.add hodd2)
  change inner0 dη₀ ((bifurcationPerturb c (η c) (bifX0 hbr hc)).1.1 : Hper 0) =
    criticalDeterminant c (η c) (dη c)
  rw [hp11_eq, inner0_add_right, inner0_smul_right, criticalDeterminant_def]
  have h1 : inner0 dη₀
      (mAdjOp (η c) (PeriodicSobolev.toLower (Nat.zero_le 3) (hilbertOp 3 (η c)))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (η c)) := by
    have hlow : PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c))) = dη₀ :=
      toLower_toLower_nf _ _ _
    rw [← hlow, ← inner0_mOp_left, toLower_toLower_nf, mOp_derivOp,
      toLower_hilbertOp (Nat.zero_le 3), inner0_hilbertOp_skew, toLower_derivOp2_eq_derivOp0_nf,
      ← inner0_neg_left, neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) (η c)]
  have h2 : inner0 dη₀ (hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c))) =
      inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c)))
        (PeriodicSobolev.toLower (Nat.zero_le 3) (dη c)) := by
    dsimp only [dη₀]
    rw [inner0_hilbertOp_skew, toLower_derivOp2_eq_derivOp0_nf, ← inner0_neg_left,
      neg_hilbertOp_derivOp, ← toLower_kOp (Nat.zero_le 2) (η c)]
  rw [h1, h2]

/-- At any `c ∈ I` where `bifurcationOp0 c (η c)` is invertible,
`domBeta ((bifurcationOp0 c (η c)).inverse (bifurcationPerturb c (η c) (bifX0 hbr hc))) =
criticalDeterminant c (η c) (dη c) / inner0 dη₀ dη₀`. -/
theorem domBeta_inverse_bifurcationPerturb_bifX0 {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c : ℝ} (hc : c ∈ I)
    (hinv : (bifurcationOp0 c (η c)).IsInvertible) :
    let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
    domBeta ((bifurcationOp0 c (η c)).inverse (bifurcationPerturb c (η c) (bifX0 hbr hc))) =
      criticalDeterminant c (η c) (dη c) / inner0 dη₀ dη₀ := by
  rw [domBeta_bifurcationOp0_inverse (hbr.babenko c hc) (hbr.even c hc) hinv,
    inner0_derivOp_bifurcationPerturb_bifX0 hbr hc]

/-- Canonical first-order Jordan-chain solution `u₀(c₀)` in `BifurcationDom` at a critical
point `c₀` where `criticalDeterminant c₀ (η c₀) (dη c₀) = 0`. -/
private def bifU0 {I : Set ℝ} {η dη : ℝ → Hper 3} (hbr : StokesWaveBranch I η dη)
    {c₀ : ℝ} (hc₀ : c₀ ∈ I) (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀)) : BifurcationDom :=
  let v2 := reducedChain2V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  let w2 := reducedChain2W (η c₀) (dη c₀)
  let v3 := reducedChain3V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  let α : ℝ := inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2)
    (kOp 2 (η c₀))) (PeriodicSobolev.toLower (Nat.zero_le 1) v3)
  ((⟨v2, by
      rw [mem_oddSubmodule_iff]
      exact (reducedChain2_spec hbr hc₀ hker₀).2.2.2.2.2⟩, 0),
   (⟨v3 - α • constOne 1, by
      rw [mem_evenSubmodule_iff, map_sub, map_smul, toLower_constOne]
      exact (reducedChain3_spec hbr hc₀ hker₀).2.2.2.2.2.sub
        (IsEvenPeriodic.smul α isEvenPeriodic_constOne)⟩,
    ⟨w2 + α • constOne 1, by
      rw [mem_evenSubmodule_iff, map_add, map_smul, toLower_constOne]
      exact (reducedChain2_spec hbr hc₀ hker₀).2.2.2.2.1.add
        (IsEvenPeriodic.smul α isEvenPeriodic_constOne)⟩))

private lemma inverse_bifurcationPerturb_bifX0_at_crit {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ : ℝ} (hc₀ : c₀ ∈ I)
    (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀))
    (hdet₀ : criticalDeterminant c₀ (η c₀) (dη c₀) = 0)
    (hinv₀ : (bifurcationOp0 c₀ (η c₀)).IsInvertible) :
    (bifurcationOp0 c₀ (η c₀)).inverse (bifurcationPerturb c₀ (η c₀) (bifX0 hbr hc₀)) =
      bifU0 hbr hc₀ hker₀ := by
  refine (hinv₀.inverse_apply_eq).2 ?_
  symm
  obtain ⟨hkw2, hlv2, _, _, _, _⟩ := reducedChain2_spec hbr hc₀ hker₀
  obtain ⟨_, hlv3, _, _, _, _⟩ := reducedChain3_spec hbr hc₀ hker₀
  unfold bifU0 bifX0
  rw [bifurcationOp0_apply, bifurcationPerturb_apply]
  dsimp only
  have h11 : lOp c₀ (η c₀) (reducedChain2V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
        (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)) +
      (0 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c₀)) =
      mAdjOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1) (kInv0 0 (mOp (η c₀)
        (PeriodicSobolev.toLower (Nat.zero_le 1) (PeriodicSobolev.toLower (Nat.le_succ 1)
          (derivOp 2 (η c₀))))))) -
        (2 * c₀) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
          (-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c₀)))) := by
    rw [zero_smul, add_zero, hlv2, hdet₀, zero_div, zero_smul, sub_zero, toLower_toLower_nf,
      mOp_derivOp, kInv0_derivOp_lower, map_neg, map_neg, toLower_toLower_nf, smul_neg,
      sub_neg_eq_add, add_comm]
  have h12 : inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c₀)))
      (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain2V (hbr.babenko c₀ hc₀)
        (hbr.nonStagnation c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) = 0 :=
    (reducedChain2_spec hbr hc₀ hker₀).2.2.2.1
  have h21 : lOp c₀ (η c₀) (reducedChain3V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
        (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) -
        inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c₀)))
          (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V (hbr.babenko c₀ hc₀)
            (hbr.nonStagnation c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) • constOne 1) -
      mAdjOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1)
        (reducedChain2W (η c₀) (dη c₀) +
          inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c₀)))
            (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V (hbr.babenko c₀ hc₀)
              (hbr.nonStagnation c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) •
            constOne 1)) +
      (2 * c₀) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (reducedChain2V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
          (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) = 0 := by
    simp only [map_sub, map_add, map_smul, toLower_constOne, lOp_constOne, mAdjOp_constOne,
      hlv3]
    module
  have h22 : kOp 0 (reducedChain2W (η c₀) (dη c₀) +
        inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c₀)))
          (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V (hbr.babenko c₀ hc₀)
            (hbr.nonStagnation c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) •
          constOne 1) +
      inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c₀)))
        (PeriodicSobolev.toLower (Nat.zero_le 1)
          (reducedChain3V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
            (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) -
            inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2) (kOp 2 (η c₀)))
              (PeriodicSobolev.toLower (Nat.zero_le 1) (reducedChain3V (hbr.babenko c₀ hc₀)
                (hbr.nonStagnation c₀ hc₀) (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀))) •
              constOne 1)) • constOne 0 =
      mOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1)
        (-(PeriodicSobolev.toLower (by omega : 1 ≤ 3) (dη c₀)))) := by
    have hm1 : inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2)
        (kOp 2 (η c₀))) (constOne 0) = 1 := by
      rw [inner0_add_left, inner0_constOne_self, inner0_smul_left, inner0_comm,
        inner0_constOne_kOp 2 (η c₀), mul_zero, add_zero]
    rw [map_add, map_smul, kOp_constOne, smul_zero, add_zero, hkw2, map_sub, map_smul,
      toLower_constOne, inner0_sub_right, inner0_smul_right, hm1, mul_one, sub_self, zero_smul,
      add_zero, (PeriodicSobolev.toLower (Nat.zero_le 1)).map_neg, toLower_toLower_nf,
      (mOp (η c₀)).map_neg]
  simp only [h11, h12, h21, h22, map_zero]

private lemma inner0_derivOp_bifurcationPerturb_bifU0 {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ : ℝ} (hc₀ : c₀ ∈ I)
    (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀)) :
    inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c₀)))
        ((bifurcationPerturb c₀ (η c₀) (bifU0 hbr hc₀ hker₀)).1.1 : Hper 0) =
      normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
        (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) := by
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c₀))
  let v2 := reducedChain2V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  let v3 := reducedChain3V (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  let w3 := reducedChain3W (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
    (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀)
  have hev_η := hbr.even c₀ hc₀
  obtain ⟨hkw3, _, hw3_zm, _, hw3_odd, hv3_even⟩ := reducedChain3_spec hbr hc₀ hker₀
  have hw3_eq : kInv0 0 (mOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1) v2)) = w3 :=
    (eq_kInv0_of_kOp_eq hkw3 hw3_zm).symm
  have hp11_eq : ((bifurcationPerturb c₀ (η c₀) (bifU0 hbr hc₀ hker₀)).1.1 : Hper 0) =
      mAdjOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1) w3) -
        (2 * c₀) • hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3) := by
    unfold bifU0
    rw [bifurcationPerturb_apply]
    dsimp only
    rw [hw3_eq]
    have hc1 : hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1)
        (v3 - inner0 (constOne 0 + (2 : ℝ) • PeriodicSobolev.toLower (Nat.zero_le 2)
          (kOp 2 (η c₀))) (PeriodicSobolev.toLower (Nat.zero_le 1) v3) • constOne 1)) =
        hilbertOp 0 (PeriodicSobolev.toLower (Nat.zero_le 1) v3) := by
      rw [map_sub, map_smul, toLower_constOne, map_sub, map_smul, hilbertOp_constOne,
        smul_zero, sub_zero]
    rw [hc1]
    exact oddProj0_eq_self ((hev_η.mAdjOp_odd hw3_odd).sub
      (IsOddPeriodic.smul _
        (by rw [← toLower_hilbertOp (Nat.zero_le 1)]; exact hv3_even.hilbertOp)))
  rw [hp11_eq, inner0_sub_right, inner0_smul_right, normalFormB_def]
  have h1 : inner0 dη₀ (mAdjOp (η c₀) (PeriodicSobolev.toLower (Nat.zero_le 1) w3)) =
      inner0 dη₀ (PeriodicSobolev.toLower (Nat.zero_le 1) w3) := by
    have hlow : PeriodicSobolev.toLower (Nat.zero_le 1)
        (PeriodicSobolev.toLower (Nat.le_succ 1) (derivOp 2 (η c₀))) = dη₀ :=
      toLower_toLower_nf _ _ _
    rw [← hlow, ← inner0_mOp_left, toLower_toLower_nf, mOp_derivOp]
  rw [h1, inner0_derivOp_hilbertOp_nf]

/-! ### Perturbative Normal Form Reduction -/

/-- Perturbative normal-form feedback coefficient `bifG η c σ`, satisfying
`bifG η c₀ 0 = normalFormB ...` at a critical point `c₀`. -/
def bifG (η : ℝ → Hper 3) (c σ : ℝ) : ℝ :=
  let dη₀ : Hper 0 := PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))
  let x : BifurcationDom := (bifurcationOp c (η c) σ).inverse (bifurcationRhs (η c))
  let y : BifurcationDom := (bifurcationOp0 c (η c)).inverse (bifurcationPerturb c (η c) x)
  inner0 dη₀ ((bifurcationPerturb c (η c) y).1.1 : Hper 0)

/-- Scalar Lyapunov--Schmidt bifurcation function
`bifScalar η dη c σ := D(c) + σ * bifG η c σ`. -/
def bifScalar (η dη : ℝ → Hper 3) (c σ : ℝ) : ℝ :=
  criticalDeterminant c (η c) (dη c) + σ * bifG η c σ

/-- Definitional unfolding of `bifScalar`. -/
theorem bifScalar_def (η dη : ℝ → Hper 3) (c σ : ℝ) :
    bifScalar η dη c σ = criticalDeterminant c (η c) (dη c) + σ * bifG η c σ := by
  unfold bifScalar
  rfl

/-- Evaluation of `bifScalar` at `σ = 0`. -/
@[simp]
theorem bifScalar_zero (η dη : ℝ → Hper 3) (c : ℝ) :
    bifScalar η dη c 0 = criticalDeterminant c (η c) (dη c) := by
  unfold bifScalar
  ring

/-- At a critical point `c₀`, `bifG η c₀ 0` equals the normal form coefficient `normalFormB`. -/
theorem bifG_at_crit {I : Set ℝ} {η dη : ℝ → Hper 3} (hbr : StokesWaveBranch I η dη)
    {c₀ : ℝ} (hc₀ : c₀ ∈ I) (hker₀ : IsSimpleTranslationalKernel c₀ (η c₀))
    (hdet₀ : criticalDeterminant c₀ (η c₀) (dη c₀) = 0)
    (hinv₀ : (bifurcationOp0 c₀ (η c₀)).IsInvertible) :
    bifG η c₀ 0 = normalFormB (hbr.babenko c₀ hc₀) (hbr.nonStagnation c₀ hc₀)
      (hbr.deriv_ne_zero c₀ hc₀) hker₀ (dη c₀) := by
  unfold bifG
  dsimp only
  have hT0 : bifurcationOp c₀ (η c₀) 0 = bifurcationOp0 c₀ (η c₀) := by
    simp only [bifurcationOp_def, zero_smul, sub_zero]
  have hx : (bifurcationOp c₀ (η c₀) 0).inverse (bifurcationRhs (η c₀)) = bifX0 hbr hc₀ := by
    rw [hT0]
    exact (hinv₀.inverse_apply_eq).2 (bifurcationOp0_bifX0 hbr hc₀).symm
  rw [hx, inverse_bifurcationPerturb_bifX0_at_crit hbr hc₀ hker₀ hdet₀ hinv₀,
    inner0_derivOp_bifurcationPerturb_bifU0 hbr hc₀ hker₀]

/-- Solving the scalar bifurcation equation `bifScalar η dη c σ = 0` annihilates the border
parameter `domBeta ((bifurcationOp c (η c) σ).inverse (bifurcationRhs (η c)))`. -/
theorem domBeta_eq_zero_of_bifScalar_eq_zero {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c σ : ℝ} (hc : c ∈ I)
    (hinv₀ : (bifurcationOp0 c (η c)).IsInvertible)
    (hinv : (bifurcationOp c (η c) σ).IsInvertible)
    (hs : bifScalar η dη c σ = 0) :
    domBeta ((bifurcationOp c (η c) σ).inverse (bifurcationRhs (η c))) = 0 := by
  let T₀ := bifurcationOp0 c (η c)
  let P := bifurcationPerturb c (η c)
  let R := bifurcationRhs (η c)
  let x := (bifurcationOp c (η c) σ).inverse R
  let y := T₀.inverse (P x)
  have hx_sol : bifurcationOp c (η c) σ x = R := hinv.self_apply_inverse R
  have hx_split : T₀ x = T₀ (bifX0 hbr hc + σ • y) := by
    rw [map_add, map_smul, bifurcationOp0_bifX0 hbr hc, hinv₀.self_apply_inverse (P x)]
    have hx' : T₀ x - σ • P x = R := by
      rwa [bifurcationOp_apply] at hx_sol
    exact eq_add_of_sub_eq hx'
  have hx_eq : x = bifX0 hbr hc + σ • y := hinv₀.injective hx_split
  have hbeta_x0 : domBeta (bifX0 hbr hc) = 0 := by
    unfold bifX0
    exact domBeta_apply _ _ _ _
  have hbeta_x : domBeta x = σ * domBeta y := by
    rw [hx_eq, map_add, map_smul, smul_eq_mul, hbeta_x0, zero_add]
  have hy_eq : y = T₀.inverse (P (bifX0 hbr hc)) + σ • T₀.inverse (P y) := by
    dsimp only [y]
    conv_lhs => rw [hx_eq]
    rw [map_add, map_smul, map_add, map_smul]
  have hbeta_y : domBeta y =
      bifScalar η dη c σ /
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)))
          (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))) := by
    have h1 := domBeta_inverse_bifurcationPerturb_bifX0 hbr hc hinv₀
    have h2 := domBeta_bifurcationOp0_inverse (hbr.babenko c hc) (hbr.even c hc) hinv₀ (P y)
    rw [hy_eq, map_add, map_smul, smul_eq_mul, h1, h2]
    change _ = (criticalDeterminant c (η c) (dη c) + σ * bifG η c σ) / _
    have hG : bifG η c σ =
        inner0 (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c)))
          ((P y).1.1 : Hper 0) := rfl
    rw [hG]
    ring
  rw [hbeta_x, hbeta_y, hs, zero_div, mul_zero]

/-- Joint continuity of `(c, σ) ↦ bifG η c σ` at `(c₀, 0)` when `η` is continuous at `c₀` and
`bifurcationOp0 c₀ (η c₀)` is invertible. -/
theorem continuousAt_bifG_at_crit {η : ℝ → Hper 3} {c₀ : ℝ}
    (hη : ContinuousAt η c₀) (hinv₀ : (bifurcationOp0 c₀ (η c₀)).IsInvertible) :
    ContinuousAt (fun p : ℝ × ℝ ↦ bifG η p.1 p.2) (c₀, 0) := by
  have hinv_op0 : ContinuousAt (fun c ↦ (bifurcationOp0 c (η c)).inverse) c₀ :=
    (eventually_isInvertible_bifurcationOp0 hη hinv₀).2
  have hinv0' : (bifurcationOp c₀ (η c₀) 0).IsInvertible := by
    simpa only [bifurcationOp_def, zero_smul, sub_zero] using hinv₀
  have hinv_op : ContinuousAt (fun p : ℝ × ℝ ↦ (bifurcationOp p.1 (η p.1) p.2).inverse) (c₀, 0) :=
    (eventually_isInvertible_bifurcationOp_at hη hinv0').2
  have hη_p : ContinuousAt (fun p : ℝ × ℝ ↦ η p.1) (c₀, (0 : ℝ)) :=
    hη.comp (continuousAt_fst (p := (c₀, (0 : ℝ))))
  have hR : ContinuousAt (fun p : ℝ × ℝ ↦ bifurcationRhs (η p.1)) (c₀, (0 : ℝ)) :=
    continuous_bifurcationRhs.continuousAt.comp hη_p
  have hx : ContinuousAt
      (fun p : ℝ × ℝ ↦ (bifurcationOp p.1 (η p.1) p.2).inverse (bifurcationRhs (η p.1)))
      (c₀, (0 : ℝ)) :=
    hinv_op.clm_apply hR
  have hP : ContinuousAt (fun p : ℝ × ℝ ↦ bifurcationPerturb p.1 (η p.1)) (c₀, (0 : ℝ)) :=
    continuous_bifurcationPerturb.continuousAt.comp
      (continuousAt_fst.prodMk hη_p)
  have hPx : ContinuousAt
      (fun p : ℝ × ℝ ↦ bifurcationPerturb p.1 (η p.1)
        ((bifurcationOp p.1 (η p.1) p.2).inverse (bifurcationRhs (η p.1))))
      (c₀, (0 : ℝ)) :=
    hP.clm_apply hx
  have hinv_op0_p : ContinuousAt (fun p : ℝ × ℝ ↦ (bifurcationOp0 p.1 (η p.1)).inverse)
      (c₀, (0 : ℝ)) :=
    ContinuousAt.comp (g := fun c ↦ (bifurcationOp0 c (η c)).inverse) (f := Prod.fst)
      hinv_op0 continuousAt_fst
  have hy : ContinuousAt
      (fun p : ℝ × ℝ ↦ (bifurcationOp0 p.1 (η p.1)).inverse
        (bifurcationPerturb p.1 (η p.1)
          ((bifurcationOp p.1 (η p.1) p.2).inverse (bifurcationRhs (η p.1)))))
      (c₀, (0 : ℝ)) :=
    hinv_op0_p.clm_apply hPx
  have hPy : ContinuousAt
      (fun p : ℝ × ℝ ↦ ((bifurcationPerturb p.1 (η p.1)
        ((bifurcationOp0 p.1 (η p.1)).inverse
          (bifurcationPerturb p.1 (η p.1)
            ((bifurcationOp p.1 (η p.1) p.2).inverse (bifurcationRhs (η p.1)))))).1.1 : Hper 0))
      (c₀, (0 : ℝ)) :=
    continuous_subtype_val.continuousAt.comp
      (continuous_fst.continuousAt.comp (continuous_fst.continuousAt.comp (hP.clm_apply hy)))
  have hdη₀ : ContinuousAt
      (fun p : ℝ × ℝ ↦ PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η p.1)))
      (c₀, (0 : ℝ)) :=
    ((PeriodicSobolev.toLower (Nat.zero_le 2)).comp (derivOp 2)).continuous.continuousAt.comp hη_p
  change ContinuousAt
    (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ *
      inner ℝ (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η p.1))) _) (c₀, (0 : ℝ))
  exact continuousAt_const.mul (hdη₀.inner hPy)

/-- Continuity of `σ ↦ bifScalar η dη c σ` on a closed interval `[a, b]` on which
`bifurcationOp c (η c) σ` remains invertible. -/
theorem continuousOn_bifScalar_sigma {η dη : ℝ → Hper 3} {c a b : ℝ}
    (hinv : ∀ σ ∈ Icc a b, (bifurcationOp c (η c) σ).IsInvertible) :
    ContinuousOn (fun σ ↦ bifScalar η dη c σ) (Icc a b) := by
  intro σ hσ
  have hσ_op : Continuous (fun t : ℝ ↦ bifurcationOp c (η c) t) :=
    continuous_bifurcationOp.comp
      ((continuous_const : Continuous fun _ : ℝ ↦ (c, η c)).prodMk continuous_id)
  have hinv_at : ContinuousAt (fun t : ℝ ↦ (bifurcationOp c (η c) t).inverse) σ :=
    (continuousAt_inverse_of_isInvertible (hinv σ hσ)).comp
      (f := fun t : ℝ ↦ bifurcationOp c (η c) t) hσ_op.continuousAt
  have hx : ContinuousAt
      (fun t : ℝ ↦ (bifurcationOp c (η c) t).inverse (bifurcationRhs (η c))) σ :=
    hinv_at.clm_apply continuousAt_const
  have hPx : ContinuousAt
      (fun t : ℝ ↦ bifurcationPerturb c (η c)
        ((bifurcationOp c (η c) t).inverse (bifurcationRhs (η c)))) σ :=
    (bifurcationPerturb c (η c)).continuous.continuousAt.comp hx
  have hy : ContinuousAt
      (fun t : ℝ ↦ (bifurcationOp0 c (η c)).inverse
        (bifurcationPerturb c (η c)
          ((bifurcationOp c (η c) t).inverse (bifurcationRhs (η c))))) σ :=
    (bifurcationOp0 c (η c)).inverse.continuous.continuousAt.comp hPx
  have hPy : ContinuousAt
      (fun t : ℝ ↦ ((bifurcationPerturb c (η c)
        ((bifurcationOp0 c (η c)).inverse
          (bifurcationPerturb c (η c)
            ((bifurcationOp c (η c) t).inverse (bifurcationRhs (η c)))))).1.1 : Hper 0)) σ :=
    continuous_subtype_val.continuousAt.comp
      (continuous_fst.continuousAt.comp
        (continuous_fst.continuousAt.comp
          ((bifurcationPerturb c (η c)).continuous.continuousAt.comp hy)))
  have hG : ContinuousAt (fun t : ℝ ↦ bifG η c t) σ := by
    change ContinuousAt
      (fun t : ℝ ↦ (2 * Real.pi)⁻¹ *
        inner ℝ (PeriodicSobolev.toLower (Nat.zero_le 2) (derivOp 2 (η c))) _) σ
    exact continuousAt_const.mul (continuousAt_const.inner hPy)
  exact (continuousAt_const.add (continuousAt_id.mul hG)).continuousWithinAt

/-- Equivalence between `HasDerivAt (fun c ↦ criticalDeterminant c (η c) (dη c)) dP2 c₀` and
`HasDerivAt (deriv (fun c ↦ waveMomentum c (η c))) dP2 c₀` on a `StokesWaveBranch`. -/
theorem hasDerivAt_criticalDeterminant_iff_deriv_waveMomentum {I : Set ℝ} {η dη : ℝ → Hper 3}
    (hbr : StokesWaveBranch I η dη) {c₀ dP2 : ℝ} (hc₀ : c₀ ∈ I) :
    HasDerivAt (fun c ↦ criticalDeterminant c (η c) (dη c)) dP2 c₀ ↔
      HasDerivAt (deriv (fun c ↦ waveMomentum c (η c))) dP2 c₀ := by
  have hev : (fun c ↦ criticalDeterminant c (η c) (dη c)) =ᶠ[𝓝 c₀]
      deriv (fun c ↦ waveMomentum c (η c)) :=
    Filter.eventuallyEq_of_mem (hbr.isOpen.mem_nhds hc₀) fun c hc ↦
      (hasDerivAt_waveMomentum hbr hc).deriv.symm
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

end Papers.arxiv_2503_15713
