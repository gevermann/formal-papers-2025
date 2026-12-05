module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14500.BesselAndCirculant
public import Papers.arxiv_2509_14500.DiskMatrices

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectra and Fourier Integral Formulas for Disk Trefftz Matrices

Explicit discrete Fourier eigenvalues, unitary DFT diagonalization, exact Fourier integral
identities, and algebraic multiplicity parity for the single-element mass
($\mathtt{M}^{\mathrm{disk}}$), cross ($\mathtt{S}^{\mathrm{disk}}$), stiffness
($\mathtt{D}^{\mathrm{disk}}$), and system ($\mathtt{SyS}^{\mathrm{disk}}$) matrices on an
origin-centered disk of radius `h > 0` (Section 3, Theorems 3.3, 3.4, and 3.5 of
`arXiv:2509.14500v1`).

## Main declarations

- **Mass matrix spectrum (Theorem 3.3)**: `circulantEig_diskMassMatrix`,
  `circulantEig_diskMassMatrix_eq_cos_sum`, `circulantEig_diskMassMatrix_zero`,
  `circulantEig_diskMassMatrix_half_of_even`, `diskMassMatrix_diagEig`,
  `fourier_diskMassGenFun_zero`, `fourier_diskMassGenFun_cos`, `fourier_diskMassGenFun_exp`,
  `diskMassMatrix_roots_count_parity_odd`, `diskMassMatrix_roots_count_parity_even`.
- **Cross matrix spectrum (Theorem 3.4, repaired)**: `circulantEig_diskCrossMatrix`,
  `circulantEig_diskCrossMatrix_eq_cos_sum`, `circulantEig_diskCrossMatrix_zero`,
  `circulantEig_diskCrossMatrix_half_of_even`, `diskCrossMatrix_diagEig`,
  `fourier_diskCrossGenFun_zero`, `fourier_diskCrossGenFun_cos`,
  `fourier_diskCrossGenFun_cos_eq_deriv`, `diskCrossMatrix_roots_count_parity_odd`,
  `diskCrossMatrix_roots_count_parity_even`.
- **Stiffness and system matrix spectra (Theorem 3.5, repaired)**:
  `circulantEig_diskStiffnessMatrix`, `circulantEig_diskStiffnessMatrix_eq_cos_sum`,
  `circulantEig_diskStiffnessMatrix_zero`, `circulantEig_diskStiffnessMatrix_half_of_even`,
  `diskStiffnessMatrix_diagEig`, `fourier_diskStiffnessGenFun_zero`,
  `fourier_diskStiffnessGenFun_cos`, `diskStiffnessMatrix_roots_count_parity_odd`,
  `diskStiffnessMatrix_roots_count_parity_even`, `circulantEig_diskSystemMatrix`,
  `diskSystemMatrix_diagEig`.

## Source correspondence

- `CoyleNigamArxiv_2025.tex`, Section 3, Theorem 3.3,
  Theorem 3.4, and Theorem 3.5.

## Formalization Notes

- Lines 472 and Theorems 3.3–3.5 state that $\lambda_0$ (and $\lambda_{p/2}$ for even $p$) have
  multiplicity $1$ while all remaining eigenvalues have multiplicity $2$. In general, real symmetric
  circulant structure yields algebraic multiplicity parity (proved here); accidental degeneracies of
  multiplicity $3$ at $p = 3$ are constructed in `DiskConditioning.lean`.
- Line 481 (`\label{thm:mass_spectrum}` item 2) writes $\int_0^{2\pi} J_0(2\kappa h)\sin(x)\,dx$
  instead of $\int_0^{2\pi} J_0(2\kappa h \sin(x))\,dx$ (matching line 505 of the paper's proof).
- Lines 600–655: in addition to the $-\kappa h$ vs $+\kappa h^2$
  scaling erratum from `\label{eq:grad}`, lines 608 and 613 write
  $J_{2L+1}(\sin(2\kappa h \sin(x)))$ and invert the sign of $J_{2L-1} - J_{2L+1}$; the true
  repaired integral proved in `fourier_diskCrossGenFun_cos` is
  $2 p \kappa h \int_0^{\pi/2} \sin t \, [J_{2L-1}(2\kappa h \sin t) -
  J_{2L+1}(2\kappa h \sin t)]\,dt$.
- Lines 687–724: the stiffness generating function scales as
  $\pi \kappa^2 h$ rather than $\pi \kappa^2 h^3$, and lines 689 and 707 contain an extraneous $\pi$
  inside the integral; lines 719 and 723 also misprint $\mathtt{S}^{\mathrm{disk}}$ for
  $\mathtt{D}^{\mathrm{disk}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex MeasureTheory
open scoped BigOperators ComplexConjugate Matrix

/-! ### 1. Shared Spectral and Fourier Integral Helpers -/

theorem circulantEig_add {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (A + B) q = circulantEig A q + circulantEig B q := by
  simp only [circulantEig_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem circulantEig_smul {p : ℕ} (c : ℂ) (A : Matrix (Fin p) (Fin p) ℂ) (q : Fin p) :
    circulantEig (c • A) q = c * circulantEig A q := by
  simp only [circulantEig_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma continuous_besselJ_zero_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ ↦ Real.besselJ 0 (f x)) := by
  rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num]
  exact (Real.continuous_besselJ_int 0).comp hf

private lemma continuous_besselJ_one_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ ↦ Real.besselJ 1 (f x)) := by
  rw [show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num]
  exact (Real.continuous_besselJ_int 1).comp hf

private lemma continuous_besselJ_two_comp {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x : ℝ ↦ Real.besselJ 2 (f x)) := by
  rw [show (2 : ℝ) = ((2 : ℤ) : ℝ) by norm_num]
  exact (Real.continuous_besselJ_int 2).comp hf

private lemma circulantEig_rowCirculant_ofReal {p : ℕ} (g : ℝ → ℝ) (q : Fin p) :
    circulantEig (Matrix.rowCirculant fun j : Fin p ↦ (g (dirAngle p j.1) : ℂ)) q =
      ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by
  have : NeZero p := ⟨q.pos.ne'⟩
  rw [circulantEig_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change Matrix.rowCirculant (fun k : Fin p ↦ (g (dirAngle p k.1) : ℂ)) 0 j * _ = _
  rw [Matrix.rowCirculant_row_zero]

private lemma circulantEig_eq_cos_sum_of_im_zero {p : ℕ} (g : ℝ → ℝ) {C : Matrix (Fin p) (Fin p) ℂ}
    {q : Fin p} (hsum : circulantEig C q = ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) *
      Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)))
    (him : (circulantEig C q).im = 0) :
    circulantEig C q =
      ((∑ j : Fin p, g (dirAngle p j.1) * Real.cos ((j.1 : ℝ) * dirAngle p q.1) : ℝ) : ℂ) := by
  apply Complex.ext _ (by rw [Complex.ofReal_im, him])
  rw [Complex.ofReal_re, hsum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.re_ofReal_mul,
    show -Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ) =
      ((-(j.1 : ℝ) * dirAngle p q.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, neg_mul, Real.cos_neg]

private lemma circulantEig_eq_pos_exp_of_im_zero {p : ℕ} (g : ℝ → ℝ) {C : Matrix (Fin p) (Fin p) ℂ}
    {q : Fin p} (hsum : circulantEig C q = ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) *
      Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)))
    (him : (circulantEig C q).im = 0) :
    circulantEig C q =
      ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) *
        Complex.exp (Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by
  have hconj := Complex.conj_eq_iff_im.mpr him
  conv_lhs => rw [← hconj, hsum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2; simp

private lemma circulantEig_zero_ofReal {p : ℕ} [NeZero p] (g : ℝ → ℝ) {C : Matrix (Fin p) (Fin p) ℂ}
    (hsum : circulantEig C 0 = ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) *
      Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p (0 : Fin p).1 : ℂ))) :
    circulantEig C 0 = ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) := by
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ by simp

private lemma circulantEig_half_of_even_ofReal {p : ℕ} [NeZero p] (hp : Even p) (g : ℝ → ℝ)
    {C : Matrix (Fin p) (Fin p) ℂ}
    (hsum : circulantEig C ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ =
      ∑ j : Fin p, (g (dirAngle p j.1) : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) *
        (dirAngle p (⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ : Fin p).1 : ℂ))) :
    circulantEig C ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ =
      ∑ j : Fin p, (-1 : ℂ) ^ j.1 * (g (dirAngle p j.1) : ℂ) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hp_even : 2 * (p / 2) = p := Nat.mul_div_cancel' hp.two_dvd
  have hang : dirAngle p (p / 2 : ℕ) = Real.pi := by
    rw [dirAngle_def, Int.cast_natCast, show 2 * Real.pi * ((p / 2 : ℕ) : ℝ) / p =
      Real.pi * (((2 * (p / 2) : ℕ) : ℝ) / p) by push_cast; ring, hp_even, div_self hpR, mul_one]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hang, show -Complex.I * (j.1 : ℂ) * (Real.pi : ℂ) = (j.1 : ℂ) * (-((Real.pi : ℂ) * Complex.I))
    by ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_comm]

private lemma integral_mul_exp_neg_eq_cos_of_refl {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF_refl : ∀ x : ℝ, F (2 * Real.pi - x) = F x) (L : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        (F x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x)) =
      ((∫ x in (0 : ℝ)..(2 * Real.pi), F x * Real.cos (L * x) : ℝ) : ℂ) := by
  have hc : Continuous fun x : ℝ ↦ (F x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x) :=
    (Complex.continuous_ofReal.comp hF_cont).mul (by fun_prop)
  have hint_im : (∫ x in (0 : ℝ)..(2 * Real.pi),
      ((F x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x)).im) = 0 := by
    let g : ℝ → ℝ := fun x ↦ -F x * Real.sin (L * x)
    have hcongr : ∀ x : ℝ, ((F x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x)).im = g x :=
      fun x ↦ by
        rw [Complex.im_ofReal_mul,
          show -Complex.I * (L : ℂ) * (x : ℂ) = ((-(L * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        dsimp [g]; ring
    simp_rw [hcongr]
    have hrefl :=
      intervalIntegral.integral_comp_sub_left g (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    rw [sub_self, sub_zero] at hrefl
    have hneg : (∫ x in (0 : ℝ)..(2 * Real.pi), g (2 * Real.pi - x)) =
        -(∫ x in (0 : ℝ)..(2 * Real.pi), g x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp [g]
      rw [hF_refl x, show (L : ℝ) * (2 * Real.pi - x) = L * (2 * Real.pi) - L * x by ring,
        show (L : ℝ) * (2 * Real.pi) - L * x = -(L * x) + (L : ℤ) * (2 * Real.pi) by ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg]
      ring
    linarith
  apply Complex.ext
  · rw [Complex.ofReal_re, ← RCLike.re_to_complex,
      ← intervalIntegral.intervalIntegral_re (hc.intervalIntegrable 0 (2 * Real.pi))]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul,
      show -Complex.I * (L : ℂ) * (x : ℂ) = ((-(L * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [Complex.ofReal_im, ← RCLike.im_to_complex,
      ← intervalIntegral.intervalIntegral_im (hc.intervalIntegrable 0 (2 * Real.pi))]
    exact hint_im

private lemma integral_besselJ_one_mul_sin_int (B : ℝ) {q : ℤ} (hq : Odd q) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Real.besselJ 1 (B * Real.sin s) * Real.sin (q * s)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t * Real.besselJ q (B * Real.sin t) := by
  let K : ℝ → ℝ → ℂ := fun s t ↦
    Complex.exp (Complex.I * (B : ℂ) * Real.sin s * Real.sin t - Complex.I * t) *
      (Real.sin (q * s) : ℂ)
  have hK_cont : Continuous K.uncurry := by
    change Continuous fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (B : ℂ) * Real.sin p.1 * Real.sin p.2 - Complex.I * p.2) *
        (Real.sin (q * p.1) : ℂ)
    fun_prop
  have hK_int : IntegrableOn K.uncurry
      (Set.uIoc (0 : ℝ) (2 * Real.pi) ×ˢ Set.uIoc (0 : ℝ) (2 * Real.pi)) :=
    (hK_cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hL : ((∫ s in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 1 (B * Real.sin s) * Real.sin (q * s) : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi), K s t := by
    rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [Complex.ofReal_mul, show (Real.besselJ 1 (B * Real.sin s) : ℂ) =
      (Real.besselJ (1 : ℤ) (B * Real.sin s) : ℂ) by simp,
      besselJ_int_eq_integral_two_pi 1 (B * Real.sin s)]
    simp only [Int.cast_one, mul_one, mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [K]; push_cast; ring
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap hK_int
  have hR : (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..(2 * Real.pi), K s t =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.I * Complex.exp (-Complex.I * t) * (Real.besselJ q (B * Real.sin t) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hinner : (∫ s in (0 : ℝ)..(2 * Real.pi), K s t) =
        Complex.exp (-Complex.I * t) * ∫ s in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((B * Real.sin t : ℝ) : ℂ) * Real.sin (s - 0)) *
            (Real.cos (q * s - Real.pi / 2) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [sub_zero, Real.cos_sub_pi_div_two]
      dsimp [K]
      rw [show Complex.I * (B : ℂ) * Real.sin s * Real.sin t - Complex.I * t =
        (-Complex.I * t) + Complex.I * ((B * Real.sin t : ℝ) : ℂ) * Real.sin s by push_cast; ring,
        Complex.exp_add]
      ring
    rw [hinner, integral_exp_sin_mul_cos_of_odd (B * Real.sin t) 0 (Real.pi / 2) hq,
      mul_zero, zero_sub, Real.sin_neg, Real.sin_pi_div_two]
    push_cast; field_simp [hpi]
  have hC := hL.trans (by rw [hswap, hR])
  have hre := congrArg Complex.re hC
  have hc_int : Continuous fun t : ℝ ↦
      Complex.I * Complex.exp (-Complex.I * t) * (Real.besselJ q (B * Real.sin t) : ℂ) :=
    (continuous_const.mul (by fun_prop)).mul
      (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int q).comp (by fun_prop)))
  rw [Complex.ofReal_re, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re (hc_int.intervalIntegrable 0 (2 * Real.pi))] at hre
  rw [hre]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [RCLike.re_to_complex, show Complex.I * Complex.exp (-Complex.I * t) *
      (Real.besselJ q (B * Real.sin t) : ℂ) =
      (Real.besselJ q (B * Real.sin t) : ℂ) * (Complex.I * Complex.exp (((-t : ℝ) : ℂ) * Complex.I))
    by push_cast; ring,
    Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

private lemma integral_sin_mul_besselJ_odd_two_pi (B : ℝ) {q : ℤ} (hq : Odd q) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin t * Real.besselJ q (B * Real.sin t)) =
      4 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t * Real.besselJ q (B * Real.sin t) := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t * Real.besselJ q (B * Real.sin t)
  have hg_cont : Continuous g :=
    Real.continuous_sin.mul ((Real.continuous_besselJ_int q).comp (by fun_prop))
  have hg_pi : ∀ t : ℝ, g (t + Real.pi) = g t := fun t ↦ by
    dsimp [g]
    rw [Real.sin_add_pi, mul_neg, Real.besselJ_int_neg, hq.neg_one_zpow]
    ring
  have hg_refl : ∀ t : ℝ, g (Real.pi - t) = g t := fun t ↦ by
    dsimp [g]; rw [Real.sin_pi_sub]
  have h1 : (∫ t in (0 : ℝ)..(2 * Real.pi), g t) = 2 * ∫ t in (0 : ℝ)..Real.pi, g t := by
    have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
    rw [zero_add, ← two_mul] at hc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi)),
      ← hc, intervalIntegral.integral_congr fun t _ ↦ hg_pi t, two_mul]
  have h2 : (∫ t in (0 : ℝ)..Real.pi, g t) = 2 * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (Real.pi / 2))
      (hg_cont.intervalIntegrable (Real.pi / 2) Real.pi),
      ← hc, intervalIntegral.integral_congr fun t _ ↦ hg_refl t, two_mul]
  rw [h1, h2]; ring

/-! ### 2. Theorem 3.3: Spectrum of the Disk Mass Matrix -/

/-- Exact discrete Fourier eigenvalue of `diskMassMatrix κ h p`. -/
theorem circulantEig_diskMassMatrix {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskMassMatrix κ h p) q =
      ∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by
  rw [diskMassMatrix_eq_rowCirculant hh p, circulantEig_rowCirculant_ofReal]

/-- Every eigenvalue of `diskMassMatrix κ h p` is real (`h > 0`). -/
theorem circulantEig_diskMassMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    (circulantEig (diskMassMatrix κ h p) q).im = 0 := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact (isCirculantMatrix_diskMassMatrix hh p).circulantEig_im_eq_zero_of_real_isSymm
    (diskMassMatrix_im_eq_zero hh) (isSymm_diskMassMatrix hh p) q

/-- Positive-exponential form of `circulantEig (diskMassMatrix κ h p) q` (Theorem 3.3 item 3). -/
theorem circulantEig_diskMassMatrix_eq_pos_exp {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskMassMatrix κ h p) q =
      ∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) :=
  circulantEig_eq_pos_exp_of_im_zero (diskMassGenFun κ h)
    (circulantEig_diskMassMatrix hh q) (circulantEig_diskMassMatrix_im_eq_zero hh q)

/-- Real cosine-sum formula for `circulantEig (diskMassMatrix κ h p) q`. -/
theorem circulantEig_diskMassMatrix_eq_cos_sum {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskMassMatrix κ h p) q =
      ((∑ j : Fin p, diskMassGenFun κ h (dirAngle p j.1) *
        Real.cos ((j.1 : ℝ) * dirAngle p q.1) : ℝ) : ℂ) :=
  circulantEig_eq_cos_sum_of_im_zero (diskMassGenFun κ h)
    (circulantEig_diskMassMatrix hh q) (circulantEig_diskMassMatrix_im_eq_zero hh q)

/-- Zeroth eigenvalue $\lambda_0(\mathtt{M}^{\mathrm{disk}})$ (Theorem 3.3 item 2). -/
theorem circulantEig_diskMassMatrix_zero {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    circulantEig (diskMassMatrix κ h p) 0 =
      ∑ j : Fin p, (diskMassGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_zero_ofReal (diskMassGenFun κ h) (circulantEig_diskMassMatrix hh (0 : Fin p))

/-- Alternating eigenvalue $\lambda_{p/2}(\mathtt{M}^{\mathrm{disk}})$ for even `p`
(Theorem 3.3 item 4). -/
theorem circulantEig_diskMassMatrix_half_of_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    circulantEig (diskMassMatrix κ h p) ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ =
      ∑ j : Fin p, (-1 : ℂ) ^ j.1 * (diskMassGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_half_of_even_ofReal hp (diskMassGenFun κ h) (circulantEig_diskMassMatrix hh _)

/-- Symmetry $\lambda_{-q}(\mathtt{M}^{\mathrm{disk}}) = \lambda_q(\mathtt{M}^{\mathrm{disk}})$. -/
theorem circulantEig_diskMassMatrix_neg {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskMassMatrix κ h p) (-q) = circulantEig (diskMassMatrix κ h p) q := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact ((isCirculantMatrix_diskMassMatrix hh p).circulantEig_eq_neg_of_isSymm
    (isSymm_diskMassMatrix hh p) q).symm

/-- Spectral circulant synthesis $\mathtt{M}^{\mathrm{disk}} =
\mathtt{U}\,\mathrm{diag}(\lambda(\mathtt{M}^{\mathrm{disk}}))\,\mathtt{U}^*$. -/
theorem diskMassMatrix_eq_spectralCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskMassMatrix κ h p = spectralCirculant (circulantEig (diskMassMatrix κ h p)) :=
  (isCirculantMatrix_diskMassMatrix hh p).eq_spectralCirculant

/-- Unitary DFT diagonalization $\mathtt{M}^{\mathrm{disk}} =
\mathtt{U}^* \Lambda(\mathtt{M}^{\mathrm{disk}}) \mathtt{U}$. -/
theorem diskMassMatrix_diagEig {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskMassMatrix κ h p = (unitaryDFT p)ᴴ * diagEigMatrix (diskMassMatrix κ h p) * unitaryDFT p :=
  (isCirculantMatrix_diskMassMatrix hh p).eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm
    (isSymm_diskMassMatrix hh p)

/-- Exact Fourier-cosine integral of `diskMassGenFun κ h` at integer mode `L`
(Theorem 3.3 items 3–4). -/
theorem fourier_diskMassGenFun_cos (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos (L * x) =
      h * (p : ℝ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) := by
  have hc := besselFourierCoeff_eq_cos_integral (2 * κ * h) 0 L
  have hre := congrArg Complex.re hc
  have hcont : Continuous fun x : ℝ ↦
      (Real.besselJ (2 * (0 : ℤ) : ℤ) (2 * κ * h * Real.sin (x / 2)) : ℂ) *
        Complex.exp (-Complex.I * (L : ℂ) * x) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int 0).comp (by fun_prop))).mul
      (by fun_prop)
  rw [besselFourierCoeff_def, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re (hcont.intervalIntegrable 0 (2 * Real.pi)),
    Complex.ofReal_re] at hre
  have hJ : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) * Real.cos (L * x)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) := by
    have hL : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) * Real.cos (L * x)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), RCLike.re
          ((Real.besselJ (2 * (0 : ℤ) : ℤ) (2 * κ * h * Real.sin (x / 2)) : ℂ) *
            Complex.exp (-Complex.I * (L : ℂ) * x)) :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [RCLike.re_to_complex, Complex.re_ofReal_mul,
          show -Complex.I * (L : ℂ) * (x : ℂ) = ((-(L * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]; simp
    have hR : (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * ((0 : ℤ) : ℝ) * t)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) :=
      intervalIntegral.integral_congr fun t _ ↦ by simp
    rw [hL, hre, hR]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hfac : (∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos (L * x)) =
      (2 * Real.pi * h) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) * Real.cos (L * x) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [diskMassGenFun_def]; ring
  rw [hfac, hJ]; field_simp [hpi]

/-- Exact zeroth Fourier integral of `diskMassGenFun κ h` (Theorem 3.3 item 2, repaired from
the proof line 505 integrand $J_0(2\kappa h \sin s)$). -/
theorem fourier_diskMassGenFun_zero (κ h : ℝ) (p : ℕ) :
    ((p : ℝ) / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x =
      h * (p : ℝ) * ∫ s in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (2 * κ * h * Real.sin s) := by
  simpa using fourier_diskMassGenFun_cos κ h p 0

/-- Complex Fourier integral of `diskMassGenFun κ h` at integer mode `L`. -/
theorem fourier_diskMassGenFun_exp (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (diskMassGenFun κ h x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x) =
      (h : ℂ) * (p : ℂ) *
        ((∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) : ℝ) : ℂ) := by
  have hcont : Continuous (diskMassGenFun κ h) := by
    rw [funext (diskMassGenFun_def κ h)]
    exact continuous_const.mul
      (continuous_besselJ_zero_comp (f := fun x : ℝ ↦ 2 * κ * h * Real.sin (x / 2)) (by fun_prop))
  have hrefl : ∀ x : ℝ, diskMassGenFun κ h (2 * Real.pi - x) = diskMassGenFun κ h x := fun x ↦ by
    rw [diskMassGenFun_def, diskMassGenFun_def,
      show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
  rw [integral_mul_exp_neg_eq_cos_of_refl hcont hrefl L,
    show ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) =
      ((((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) by
      push_cast; rfl,
    fourier_diskMassGenFun_cos, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- Complex zeroth Fourier integral of `diskMassGenFun κ h`. -/
theorem fourier_diskMassGenFun_zero_complex (κ h : ℝ) (p : ℕ) :
    ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), (diskMassGenFun κ h x : ℂ) =
      (h : ℂ) * (p : ℂ) *
        ((∫ s in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (2 * κ * h * Real.sin s) : ℝ) : ℂ) := by
  simpa using fourier_diskMassGenFun_exp κ h p 0

/-- Fourier integral of `diskMassGenFun κ h` at `L = p / 2` for even `p` (Theorem 3.3 item 4). -/
theorem fourier_diskMassGenFun_half_of_even (κ h : ℝ) {p : ℕ} (hp : Even p) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskMassGenFun κ h x * Real.cos (((p / 2 : ℕ) : ℝ) * x) =
      h * (p : ℝ) *
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (p : ℤ) (2 * κ * h * Real.sin t) := by
  have h2 : 2 * ((p / 2 : ℕ) : ℤ) = (p : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' hp.two_dvd
  have hc := fourier_diskMassGenFun_cos κ h p ((p / 2 : ℕ) : ℤ)
  rwa [Int.cast_natCast, h2] at hc

/-- Algebraic multiplicity parity for `diskMassMatrix κ h p` when `p` is odd. -/
theorem diskMassMatrix_roots_count_parity_odd {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Odd p) :
    Odd ((diskMassMatrix κ h p).charpoly.roots.count
      (circulantEig (diskMassMatrix κ h p) ⟨0, NeZero.pos p⟩)) ∧
      ∀ μ : ℂ, μ ≠ circulantEig (diskMassMatrix κ h p) ⟨0, NeZero.pos p⟩ →
        Even ((diskMassMatrix κ h p).charpoly.roots.count μ) :=
  (isCirculantMatrix_diskMassMatrix hh p).roots_count_parity_of_isSymm_odd hp
    (isSymm_diskMassMatrix hh p)

/-- Algebraic multiplicity parity for `diskMassMatrix κ h p` when `p` is even. -/
theorem diskMassMatrix_roots_count_parity_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    let q₀ : Fin p := ⟨0, NeZero.pos p⟩
    let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
    (∀ μ : ℂ, μ ≠ circulantEig (diskMassMatrix κ h p) q₀ →
        μ ≠ circulantEig (diskMassMatrix κ h p) q_half →
        Even ((diskMassMatrix κ h p).charpoly.roots.count μ)) ∧
      ((circulantEig (diskMassMatrix κ h p) q₀ = circulantEig (diskMassMatrix κ h p) q_half ∧
          ∀ μ : ℂ, Even ((diskMassMatrix κ h p).charpoly.roots.count μ)) ∨
        (circulantEig (diskMassMatrix κ h p) q₀ ≠ circulantEig (diskMassMatrix κ h p) q_half ∧
          Odd ((diskMassMatrix κ h p).charpoly.roots.count
            (circulantEig (diskMassMatrix κ h p) q₀)) ∧
          Odd ((diskMassMatrix κ h p).charpoly.roots.count
            (circulantEig (diskMassMatrix κ h p) q_half)))) :=
  (isCirculantMatrix_diskMassMatrix hh p).roots_count_parity_of_isSymm_even hp
    (isSymm_diskMassMatrix hh p)

/-! ### 3. Theorem 3.4 (Repaired): Spectrum of the Disk Cross Matrix -/

/-- Exact discrete Fourier eigenvalue of `diskCrossMatrix κ h p`. -/
theorem circulantEig_diskCrossMatrix {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskCrossMatrix κ h p) q =
      ∑ j : Fin p, (diskCrossGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by
  rw [diskCrossMatrix_eq_rowCirculant hh p, circulantEig_rowCirculant_ofReal]

/-- Every eigenvalue of `diskCrossMatrix κ h p` is real (`h > 0`). -/
theorem circulantEig_diskCrossMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    (circulantEig (diskCrossMatrix κ h p) q).im = 0 := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact (isCirculantMatrix_diskCrossMatrix hh p).circulantEig_im_eq_zero_of_real_isSymm
    (diskCrossMatrix_im_eq_zero hh) (isSymm_diskCrossMatrix hh p) q

/-- Real cosine-sum formula for `circulantEig (diskCrossMatrix κ h p) q`. -/
theorem circulantEig_diskCrossMatrix_eq_cos_sum {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskCrossMatrix κ h p) q =
      ((∑ j : Fin p, diskCrossGenFun κ h (dirAngle p j.1) *
        Real.cos ((j.1 : ℝ) * dirAngle p q.1) : ℝ) : ℂ) :=
  circulantEig_eq_cos_sum_of_im_zero (diskCrossGenFun κ h)
    (circulantEig_diskCrossMatrix hh q) (circulantEig_diskCrossMatrix_im_eq_zero hh q)

/-- Zeroth eigenvalue $\lambda_0(\mathtt{S}^{\mathrm{disk}})$ (Theorem 3.4 item 2). -/
theorem circulantEig_diskCrossMatrix_zero {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    circulantEig (diskCrossMatrix κ h p) 0 =
      ∑ j : Fin p, (diskCrossGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_zero_ofReal (diskCrossGenFun κ h) (circulantEig_diskCrossMatrix hh (0 : Fin p))

/-- Alternating eigenvalue $\lambda_{p/2}(\mathtt{S}^{\mathrm{disk}})$ for even `p`
(Theorem 3.4 item 4). -/
theorem circulantEig_diskCrossMatrix_half_of_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    circulantEig (diskCrossMatrix κ h p) ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ =
      ∑ j : Fin p, (-1 : ℂ) ^ j.1 * (diskCrossGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_half_of_even_ofReal hp (diskCrossGenFun κ h) (circulantEig_diskCrossMatrix hh _)

/-- Symmetry $\lambda_{-q}(\mathtt{S}^{\mathrm{disk}}) = \lambda_q(\mathtt{S}^{\mathrm{disk}})$. -/
theorem circulantEig_diskCrossMatrix_neg {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskCrossMatrix κ h p) (-q) = circulantEig (diskCrossMatrix κ h p) q := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact ((isCirculantMatrix_diskCrossMatrix hh p).circulantEig_eq_neg_of_isSymm
    (isSymm_diskCrossMatrix hh p) q).symm

/-- Spectral circulant synthesis of `diskCrossMatrix κ h p`. -/
theorem diskCrossMatrix_eq_spectralCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskCrossMatrix κ h p = spectralCirculant (circulantEig (diskCrossMatrix κ h p)) :=
  (isCirculantMatrix_diskCrossMatrix hh p).eq_spectralCirculant

/-- Unitary DFT diagonalization of `diskCrossMatrix κ h p`. -/
theorem diskCrossMatrix_diagEig {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskCrossMatrix κ h p =
      (unitaryDFT p)ᴴ * diagEigMatrix (diskCrossMatrix κ h p) * unitaryDFT p :=
  (isCirculantMatrix_diskCrossMatrix hh p).eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm
    (isSymm_diskCrossMatrix hh p)

/-- Repaired zeroth Fourier integral of `diskCrossGenFun κ h` (Theorem 3.4 item 2). -/
theorem fourier_diskCrossGenFun_zero (κ h : ℝ) (p : ℕ) :
    ((p : ℝ) / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x =
      -(p : ℝ) * κ * h * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2)) := by
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x) =
      (-2 * Real.pi * κ * h) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [diskCrossGenFun_def]; ring
  rw [hcongr]; field_simp [hpi]

/-- Half-angle change of variables for the zeroth Fourier integral of `diskCrossGenFun κ h`. -/
theorem fourier_diskCrossGenFun_zero_half (κ h : ℝ) (p : ℕ) :
    ((p : ℝ) / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x =
      -2 * (p : ℝ) * κ * h * ∫ s in (0 : ℝ)..Real.pi,
        Real.sin s * Real.besselJ 1 (2 * κ * h * Real.sin s) := by
  rw [fourier_diskCrossGenFun_zero]
  have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
    (f := fun x : ℝ ↦ Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2)))
    (2 : ℝ)).symm
  rw [mul_zero, smul_eq_mul] at hcomp
  have hsub : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin (x / 2) * Real.besselJ 1 (2 * κ * h * Real.sin (x / 2))) =
      2 * ∫ s in (0 : ℝ)..Real.pi, Real.sin s * Real.besselJ 1 (2 * κ * h * Real.sin s) := by
    rw [hcomp]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [mul_div_cancel_left₀ s two_ne_zero]
  rw [hsub]; ring

/-- Repaired general-mode Fourier-cosine integral of `diskCrossGenFun κ h`
(Theorem 3.4 items 3–4). -/
theorem fourier_diskCrossGenFun_cos (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) =
      2 * (p : ℝ) * κ * h * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L - 1 : ℤ) (2 * κ * h * Real.sin t) -
          Real.besselJ (2 * L + 1 : ℤ) (2 * κ * h * Real.sin t)) := by
  let B : ℝ := 2 * κ * h
  let g : ℝ → ℝ := fun s ↦ Real.sin s * Real.besselJ 1 (B * Real.sin s) * Real.cos (2 * L * s)
  have hb1 : Continuous fun s : ℝ ↦ Real.besselJ 1 (B * Real.sin s) :=
    continuous_besselJ_one_comp (by fun_prop)
  have hg_cont : Continuous g :=
    (Real.continuous_sin.mul hb1).mul (by fun_prop)
  have hg_pi : ∀ s : ℝ, g (s + Real.pi) = g s := fun s ↦ by
    dsimp [g]
    rw [Real.sin_add_pi, mul_neg,
      show Real.besselJ 1 (-(B * Real.sin s)) = Real.besselJ (1 : ℤ) (-(B * Real.sin s)) by simp,
      Real.besselJ_int_neg, show ((-1 : ℝ) ^ (1 : ℤ)) = -1 by norm_num,
      show 2 * (L : ℝ) * (s + Real.pi) = 2 * L * s + L * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
    simp
  have hcomp := (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := Real.pi)
    (f := fun x : ℝ ↦
      Real.sin (x / 2) * Real.besselJ 1 (B * Real.sin (x / 2)) * Real.cos (L * x)) (2 : ℝ)).symm
  rw [mul_zero, smul_eq_mul] at hcomp
  have hhalf : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.sin (x / 2) * Real.besselJ 1 (B * Real.sin (x / 2)) * Real.cos (L * x)) =
      ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
    have h2 : 2 * (∫ s in (0 : ℝ)..Real.pi, g s) = ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
      have hc := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := Real.pi)
      rw [zero_add, ← two_mul] at hc
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable 0 Real.pi) (hg_cont.intervalIntegrable Real.pi (2 * Real.pi)),
        ← hc, intervalIntegral.integral_congr fun s _ ↦ hg_pi s, two_mul]
    rw [← h2, hcomp]; congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      dsimp [g]; rw [mul_div_cancel_left₀ s two_ne_zero, show (L : ℝ) * (2 * s) = 2 * L * s by ring]
  have hsplit : ∀ s : ℝ, g s =
      (1 / 2 : ℝ) * (Real.besselJ 1 (B * Real.sin s) * Real.sin (((2 * L + 1 : ℤ) : ℝ) * s)) -
        (1 / 2 : ℝ) * (Real.besselJ 1 (B * Real.sin s) * Real.sin (((2 * L - 1 : ℤ) : ℝ) * s)) :=
    fun s ↦ by
      dsimp [g]
      have htri : Real.sin (((2 * L + 1 : ℤ) : ℝ) * s) - Real.sin (((2 * L - 1 : ℤ) : ℝ) * s) =
          2 * Real.sin s * Real.cos (2 * L * s) := by
        rw [show (((2 * L + 1 : ℤ) : ℝ) * s) = 2 * L * s + s by push_cast; ring,
          show (((2 * L - 1 : ℤ) : ℝ) * s) = 2 * L * s - s by push_cast; ring,
          Real.sin_add, Real.sin_sub]
        ring
      linear_combination -(1 / 2 : ℝ) * Real.besselJ 1 (B * Real.sin s) * htri
  have hc1 : Continuous fun s : ℝ ↦
      (1 / 2 : ℝ) * (Real.besselJ 1 (B * Real.sin s) * Real.sin (((2 * L + 1 : ℤ) : ℝ) * s)) :=
    continuous_const.mul (hb1.mul (by fun_prop))
  have hc2 : Continuous fun s : ℝ ↦
      (1 / 2 : ℝ) * (Real.besselJ 1 (B * Real.sin s) * Real.sin (((2 * L - 1 : ℤ) : ℝ) * s)) :=
    continuous_const.mul (hb1.mul (by fun_prop))
  have hodd1 : Odd (2 * L + 1) := ⟨L, rfl⟩
  have hodd2 : Odd (2 * L - 1) := ⟨L - 1, by omega⟩
  have hIg : (∫ s in (0 : ℝ)..(2 * Real.pi), g s) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t) -
          Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t)) := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (2 * Real.pi))
        (hc2.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_besselJ_one_mul_sin_int B hodd1, integral_besselJ_one_mul_sin_int B hodd2,
      integral_sin_mul_besselJ_odd_two_pi B hodd1, integral_sin_mul_besselJ_odd_two_pi B hodd2]
    have hci1 : Continuous fun t : ℝ ↦ Real.sin t * Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t) :=
      Real.continuous_sin.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))
    have hci2 : Continuous fun t : ℝ ↦ Real.sin t * Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t) :=
      Real.continuous_sin.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))
    have hlin : (1 / 2 : ℝ) * (4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t)) -
        (1 / 2 : ℝ) * (4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t)) =
      2 * ((∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t)) -
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t * Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t)) := by ring
    rw [hlin, ← intervalIntegral.integral_sub (hci1.intervalIntegrable 0 (Real.pi / 2))
      (hci2.intervalIntegrable 0 (Real.pi / 2))]
    have hsub2 : (∫ t in (0 : ℝ)..(Real.pi / 2),
          (Real.sin t * Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t) -
            Real.sin t * Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t))) =
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
          (Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t) -
            Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t)) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsub2]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmain : ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) =
      -(p : ℝ) * κ * h * ∫ s in (0 : ℝ)..(2 * Real.pi), g s := by
    rw [← hhalf]
    have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x)) =
        (-2 * Real.pi * κ * h) * ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.sin (x / 2) * Real.besselJ 1 (B * Real.sin (x / 2)) * Real.cos (L * x) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [diskCrossGenFun_def]; dsimp [B]; ring
    rw [hcongr, ← mul_assoc,
      show (p : ℝ) / (2 * Real.pi) * (-2 * Real.pi * κ * h) = -(p : ℝ) * κ * h by
        field_simp [hpi]]
  rw [hmain, hIg]
  have hflip : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t) -
          Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t))) =
      -(∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L - 1 : ℤ) (B * Real.sin t) -
          Real.besselJ (2 * L + 1 : ℤ) (B * Real.sin t))) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hflip]; dsimp [B]; ring

/-- Bessel-derivative form of `fourier_diskCrossGenFun_cos` (repaired lines 660–666). -/
theorem fourier_diskCrossGenFun_cos_eq_deriv (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) =
      4 * (p : ℝ) * κ * h * ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * deriv (Real.besselJ (2 * L : ℤ)) (2 * κ * h * Real.sin t) := by
  rw [fourier_diskCrossGenFun_cos]
  have hcongr : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L - 1 : ℤ) (2 * κ * h * Real.sin t) -
          Real.besselJ (2 * L + 1 : ℤ) (2 * κ * h * Real.sin t))) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
        Real.sin t * deriv (Real.besselJ (2 * L : ℤ)) (2 * κ * h * Real.sin t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.deriv_besselJ_int_eq_sub_div (2 * L) (2 * κ * h * Real.sin t)]
    push_cast; ring
  rw [hcongr]; ring

/-- Complex Fourier integral of `diskCrossGenFun κ h` at integer mode `L`. -/
theorem fourier_diskCrossGenFun_exp (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (diskCrossGenFun κ h x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x) =
      ((2 * (p : ℝ) * κ * h * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ (2 * L - 1 : ℤ) (2 * κ * h * Real.sin t) -
          Real.besselJ (2 * L + 1 : ℤ) (2 * κ * h * Real.sin t)) : ℝ) : ℂ) := by
  have hcont : Continuous (diskCrossGenFun κ h) := by
    rw [funext (diskCrossGenFun_def κ h)]
    have hb1 : Continuous fun x : ℝ ↦ Real.besselJ 1 (2 * κ * h * Real.sin (x / 2)) :=
      continuous_besselJ_one_comp (by fun_prop)
    exact (continuous_const.mul (by fun_prop)).mul hb1
  have hrefl : ∀ x : ℝ, diskCrossGenFun κ h (2 * Real.pi - x) = diskCrossGenFun κ h x := fun x ↦ by
    rw [diskCrossGenFun_def, diskCrossGenFun_def,
      show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
  rw [integral_mul_exp_neg_eq_cos_of_refl hcont hrefl L,
    show ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) =
      ((((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) by
      push_cast; rfl,
    fourier_diskCrossGenFun_cos]

/-- Fourier integral of `diskCrossGenFun κ h` at `L = p / 2` for even `p` (Theorem 3.4 item 4). -/
theorem fourier_diskCrossGenFun_half_of_even (κ h : ℝ) {p : ℕ} (hp : Even p) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskCrossGenFun κ h x * Real.cos (((p / 2 : ℕ) : ℝ) * x) =
      2 * (p : ℝ) * κ * h * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
        (Real.besselJ ((p : ℤ) - 1) (2 * κ * h * Real.sin t) -
          Real.besselJ ((p : ℤ) + 1) (2 * κ * h * Real.sin t)) := by
  have h2 : 2 * ((p / 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hp.two_dvd
  have hc := fourier_diskCrossGenFun_cos κ h p ((p / 2 : ℕ) : ℤ)
  rw [Int.cast_natCast, h2] at hc
  simpa using hc

/-- Algebraic multiplicity parity for `diskCrossMatrix κ h p` when `p` is odd. -/
theorem diskCrossMatrix_roots_count_parity_odd {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Odd p) :
    Odd ((diskCrossMatrix κ h p).charpoly.roots.count
      (circulantEig (diskCrossMatrix κ h p) ⟨0, NeZero.pos p⟩)) ∧
      ∀ μ : ℂ, μ ≠ circulantEig (diskCrossMatrix κ h p) ⟨0, NeZero.pos p⟩ →
        Even ((diskCrossMatrix κ h p).charpoly.roots.count μ) :=
  (isCirculantMatrix_diskCrossMatrix hh p).roots_count_parity_of_isSymm_odd hp
    (isSymm_diskCrossMatrix hh p)

/-- Algebraic multiplicity parity for `diskCrossMatrix κ h p` when `p` is even. -/
theorem diskCrossMatrix_roots_count_parity_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    let q₀ : Fin p := ⟨0, NeZero.pos p⟩
    let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
    (∀ μ : ℂ, μ ≠ circulantEig (diskCrossMatrix κ h p) q₀ →
        μ ≠ circulantEig (diskCrossMatrix κ h p) q_half →
        Even ((diskCrossMatrix κ h p).charpoly.roots.count μ)) ∧
      ((circulantEig (diskCrossMatrix κ h p) q₀ = circulantEig (diskCrossMatrix κ h p) q_half ∧
          ∀ μ : ℂ, Even ((diskCrossMatrix κ h p).charpoly.roots.count μ)) ∨
        (circulantEig (diskCrossMatrix κ h p) q₀ ≠ circulantEig (diskCrossMatrix κ h p) q_half ∧
          Odd ((diskCrossMatrix κ h p).charpoly.roots.count
            (circulantEig (diskCrossMatrix κ h p) q₀)) ∧
          Odd ((diskCrossMatrix κ h p).charpoly.roots.count
            (circulantEig (diskCrossMatrix κ h p) q_half)))) :=
  (isCirculantMatrix_diskCrossMatrix hh p).roots_count_parity_of_isSymm_even hp
    (isSymm_diskCrossMatrix hh p)

/-! ### 4. Theorem 3.5 (Repaired): Spectrum of the Disk Stiffness and System Matrices -/

/-- Exact discrete Fourier eigenvalue of `diskStiffnessMatrix κ h p`. -/
theorem circulantEig_diskStiffnessMatrix {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskStiffnessMatrix κ h p) q =
      ∑ j : Fin p, (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ) *
        Complex.exp (-Complex.I * (j.1 : ℂ) * (dirAngle p q.1 : ℂ)) := by
  rw [diskStiffnessMatrix_eq_rowCirculant hh p, circulantEig_rowCirculant_ofReal]

/-- Every eigenvalue of `diskStiffnessMatrix κ h p` is real (`h > 0`). -/
theorem circulantEig_diskStiffnessMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    (circulantEig (diskStiffnessMatrix κ h p) q).im = 0 := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact (isCirculantMatrix_diskStiffnessMatrix hh p).circulantEig_im_eq_zero_of_real_isSymm
    (diskStiffnessMatrix_im_eq_zero hh) (isSymm_diskStiffnessMatrix hh p) q

/-- Real cosine-sum formula for `circulantEig (diskStiffnessMatrix κ h p) q`. -/
theorem circulantEig_diskStiffnessMatrix_eq_cos_sum {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskStiffnessMatrix κ h p) q =
      ((∑ j : Fin p, diskStiffnessGenFun κ h (dirAngle p j.1) *
        Real.cos ((j.1 : ℝ) * dirAngle p q.1) : ℝ) : ℂ) :=
  circulantEig_eq_cos_sum_of_im_zero (diskStiffnessGenFun κ h)
    (circulantEig_diskStiffnessMatrix hh q) (circulantEig_diskStiffnessMatrix_im_eq_zero hh q)

/-- Zeroth eigenvalue $\lambda_0(\mathtt{D}^{\mathrm{disk}})$ (Theorem 3.5 item 2). -/
theorem circulantEig_diskStiffnessMatrix_zero {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    circulantEig (diskStiffnessMatrix κ h p) 0 =
      ∑ j : Fin p, (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_zero_ofReal (diskStiffnessGenFun κ h)
    (circulantEig_diskStiffnessMatrix hh (0 : Fin p))

/-- Alternating eigenvalue $\lambda_{p/2}(\mathtt{D}^{\mathrm{disk}})$ for even `p`
(Theorem 3.5 item 4). -/
theorem circulantEig_diskStiffnessMatrix_half_of_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    circulantEig (diskStiffnessMatrix κ h p) ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩ =
      ∑ j : Fin p, (-1 : ℂ) ^ j.1 * (diskStiffnessGenFun κ h (dirAngle p j.1) : ℂ) :=
  circulantEig_half_of_even_ofReal hp (diskStiffnessGenFun κ h)
    (circulantEig_diskStiffnessMatrix hh _)

/-- Symmetry $\lambda_{-q}(\mathtt{D}^{\mathrm{disk}}) = \lambda_q(\mathtt{D}^{\mathrm{disk}})$. -/
theorem circulantEig_diskStiffnessMatrix_neg {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskStiffnessMatrix κ h p) (-q) =
      circulantEig (diskStiffnessMatrix κ h p) q := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact ((isCirculantMatrix_diskStiffnessMatrix hh p).circulantEig_eq_neg_of_isSymm
    (isSymm_diskStiffnessMatrix hh p) q).symm

/-- Spectral circulant synthesis of `diskStiffnessMatrix κ h p`. -/
theorem diskStiffnessMatrix_eq_spectralCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskStiffnessMatrix κ h p = spectralCirculant (circulantEig (diskStiffnessMatrix κ h p)) :=
  (isCirculantMatrix_diskStiffnessMatrix hh p).eq_spectralCirculant

/-- Unitary DFT diagonalization of `diskStiffnessMatrix κ h p`. -/
theorem diskStiffnessMatrix_diagEig {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskStiffnessMatrix κ h p =
      (unitaryDFT p)ᴴ * diagEigMatrix (diskStiffnessMatrix κ h p) * unitaryDFT p :=
  (isCirculantMatrix_diskStiffnessMatrix hh p).eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm
    (isSymm_diskStiffnessMatrix hh p)

/-- Repaired zeroth Fourier integral of `diskStiffnessGenFun κ h` (Theorem 3.5 item 2). -/
theorem fourier_diskStiffnessGenFun_zero (κ h : ℝ) (p : ℕ) :
    ((p : ℝ) / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x =
      (1 / 2 : ℝ) * (p : ℝ) * κ ^ 2 * h * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.cos x * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) +
          Real.besselJ 2 (2 * κ * h * Real.sin (x / 2))) := by
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcongr : (∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x) =
      (Real.pi * κ ^ 2 * h) * ∫ x in (0 : ℝ)..(2 * Real.pi),
        (Real.cos x * Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) +
          Real.besselJ 2 (2 * κ * h * Real.sin (x / 2))) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by rw [diskStiffnessGenFun_def]
  rw [hcongr]; field_simp [hpi]

private lemma integral_besselFourierCoeff_re (B : ℝ) (M L : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) * Real.cos (L * x)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * M * t) := by
  have hre := congrArg Complex.re (besselFourierCoeff_eq_cos_integral B M L)
  have hcont : Continuous fun x : ℝ ↦
      (Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
        Complex.exp (-Complex.I * (L : ℂ) * x) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul
      (by fun_prop)
  rw [besselFourierCoeff_def, ← RCLike.re_to_complex,
    ← intervalIntegral.intervalIntegral_re (hcont.intervalIntegrable 0 (2 * Real.pi)),
    Complex.ofReal_re] at hre
  have hL : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) * Real.cos (L * x)) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), RCLike.re
        ((Real.besselJ (2 * M : ℤ) (B * Real.sin (x / 2)) : ℂ) *
          Complex.exp (-Complex.I * (L : ℂ) * x)) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      rw [RCLike.re_to_complex, Complex.re_ofReal_mul,
        show -Complex.I * (L : ℂ) * (x : ℂ) = ((-(L * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hL, hre]

/-- Repaired general-mode Fourier-cosine integral of `diskStiffnessGenFun κ h`
(Theorem 3.5 items 3–4). -/
theorem fourier_diskStiffnessGenFun_cos (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos (L * x) =
      (1 / 4 : ℝ) * (p : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * L - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)) := by
  let B : ℝ := 2 * κ * h
  have hb0 : Continuous fun x : ℝ ↦ Real.besselJ 0 (B * Real.sin (x / 2)) :=
    continuous_besselJ_zero_comp (by fun_prop)
  have hb2 : Continuous fun x : ℝ ↦ Real.besselJ 2 (B * Real.sin (x / 2)) :=
    continuous_besselJ_two_comp (by fun_prop)
  have hc0 : Continuous fun x : ℝ ↦
      Real.cos x * Real.besselJ 0 (B * Real.sin (x / 2)) * Real.cos (L * x) :=
    (Real.continuous_cos.mul hb0).mul (by fun_prop)
  have hc2 : Continuous fun x : ℝ ↦ Real.besselJ 2 (B * Real.sin (x / 2)) * Real.cos (L * x) :=
    hb2.mul (by fun_prop)
  have hp1 : Continuous fun x : ℝ ↦
      (1 / 2 : ℝ) * (Real.besselJ (2 * (0 : ℤ) : ℤ) (B * Real.sin (x / 2)) *
        Real.cos (((L + 1 : ℤ) : ℝ) * x)) :=
    continuous_const.mul (((Real.continuous_besselJ_int _).comp (by fun_prop)).mul (by fun_prop))
  have hm1 : Continuous fun x : ℝ ↦
      (1 / 2 : ℝ) * (Real.besselJ (2 * (0 : ℤ) : ℤ) (B * Real.sin (x / 2)) *
        Real.cos (((L - 1 : ℤ) : ℝ) * x)) :=
    continuous_const.mul (((Real.continuous_besselJ_int _).comp (by fun_prop)).mul (by fun_prop))
  have hI0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.cos x * Real.besselJ 0 (B * Real.sin (x / 2)) * Real.cos (L * x)) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) +
          Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t)) := by
    have htrig : ∀ x : ℝ, Real.cos x * Real.besselJ 0 (B * Real.sin (x / 2)) * Real.cos (L * x) =
        (1 / 2 : ℝ) * (Real.besselJ (2 * (0 : ℤ) : ℤ) (B * Real.sin (x / 2)) *
            Real.cos (((L + 1 : ℤ) : ℝ) * x)) +
          (1 / 2 : ℝ) * (Real.besselJ (2 * (0 : ℤ) : ℤ) (B * Real.sin (x / 2)) *
            Real.cos (((L - 1 : ℤ) : ℝ) * x)) := fun x ↦ by
      have h2 := Real.two_mul_cos_mul_cos (L * x) x
      rw [show (L : ℝ) * x + x = ((L + 1 : ℤ) : ℝ) * x by push_cast; ring,
        show (L : ℝ) * x - x = ((L - 1 : ℤ) : ℝ) * x by push_cast; ring] at h2
      simp only [mul_zero, Int.cast_zero]
      linear_combination (1 / 2 : ℝ) * Real.besselJ 0 (B * Real.sin (x / 2)) * h2
    simp_rw [htrig]
    rw [intervalIntegral.integral_add (hp1.intervalIntegrable 0 (2 * Real.pi))
        (hm1.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_besselFourierCoeff_re B 0 (L + 1), integral_besselFourierCoeff_re B 0 (L - 1)]
    have hr1 : (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * (L + 1) : ℤ) (B * Real.sin t) * Real.cos (2 * ((0 : ℤ) : ℝ) * t)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show 2 * (L + 1 : ℤ) = 2 * L + 2 by ring]; simp
    have hr2 : (∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * (L - 1) : ℤ) (B * Real.sin t) * Real.cos (2 * ((0 : ℤ) : ℝ) * t)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [show 2 * (L - 1 : ℤ) = 2 * L - 2 by ring]; simp
    rw [hr1, hr2]
    have hci1 : Continuous fun t : ℝ ↦ Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) :=
      (Real.continuous_besselJ_int _).comp (by fun_prop)
    have hci2 : Continuous fun t : ℝ ↦ Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t) :=
      (Real.continuous_besselJ_int _).comp (by fun_prop)
    rw [← mul_add, ← intervalIntegral.integral_add (hci1.intervalIntegrable 0 (2 * Real.pi))
      (hci2.intervalIntegrable 0 (2 * Real.pi))]
  have hI2 : (∫ x in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ 2 (B * Real.sin (x / 2)) * Real.cos (L * x)) =
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t) := by
    simpa using integral_besselFourierCoeff_re B 1 L
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hsplit : (∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos (L * x)) =
      (Real.pi * κ ^ 2 * h) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi),
            Real.cos x * Real.besselJ 0 (B * Real.sin (x / 2)) * Real.cos (L * x)) +
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            Real.besselJ 2 (B * Real.sin (x / 2)) * Real.cos (L * x)) := by
    rw [← intervalIntegral.integral_add (hc0.intervalIntegrable 0 (2 * Real.pi))
        (hc2.intervalIntegrable 0 (2 * Real.pi)),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      rw [diskStiffnessGenFun_def]; dsimp [B]; ring
  rw [hsplit, hI0, hI2]
  have hj1 : Continuous fun t : ℝ ↦
      Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) +
        Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t) :=
    ((Real.continuous_besselJ_int _).comp (by fun_prop)).add
      ((Real.continuous_besselJ_int _).comp (by fun_prop))
  have hj2 : Continuous fun t : ℝ ↦
      2 * Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t) :=
    (continuous_const.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul (by fun_prop)
  have hcomb : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) +
          Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t))) +
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L + 2 : ℤ) (B * Real.sin t) +
          Real.besselJ (2 * L - 2 : ℤ) (B * Real.sin t) +
          2 * Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t)) := by
    have h2 : (∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t)) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(2 * Real.pi),
          2 * Real.besselJ (2 * L : ℤ) (B * Real.sin t) * Real.cos (2 * t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [h2, ← mul_add, ← intervalIntegral.integral_add (hj1.intervalIntegrable 0 (2 * Real.pi))
      (hj2.intervalIntegrable 0 (2 * Real.pi))]
  rw [hcomb]; dsimp [B]; field_simp [hpi]; ring

/-- Complex Fourier integral of `diskStiffnessGenFun κ h` at integer mode `L`. -/
theorem fourier_diskStiffnessGenFun_exp (κ h : ℝ) (p : ℕ) (L : ℤ) :
    ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (diskStiffnessGenFun κ h x : ℂ) * Complex.exp (-Complex.I * (L : ℂ) * x) =
      (((1 / 4 : ℝ) * (p : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * L + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * L - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * L : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)) : ℝ) : ℂ) := by
  have hcont : Continuous (diskStiffnessGenFun κ h) := by
    rw [funext (diskStiffnessGenFun_def κ h)]
    have hb0 : Continuous fun x : ℝ ↦ Real.besselJ 0 (2 * κ * h * Real.sin (x / 2)) :=
      continuous_besselJ_zero_comp (by fun_prop)
    have hb2 : Continuous fun x : ℝ ↦ Real.besselJ 2 (2 * κ * h * Real.sin (x / 2)) :=
      continuous_besselJ_two_comp (by fun_prop)
    exact continuous_const.mul ((Real.continuous_cos.mul hb0).add hb2)
  have hrefl : ∀ x : ℝ, diskStiffnessGenFun κ h (2 * Real.pi - x) = diskStiffnessGenFun κ h x :=
    fun x ↦ by
      rw [diskStiffnessGenFun_def, diskStiffnessGenFun_def, Real.cos_two_pi_sub,
        show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
  rw [integral_mul_exp_neg_eq_cos_of_refl hcont hrefl L,
    show ((p : ℂ) / (2 * (Real.pi : ℂ))) *
        ((∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) =
      ((((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi), diskStiffnessGenFun κ h x * Real.cos (L * x) : ℝ) : ℂ) by
      push_cast; rfl,
    fourier_diskStiffnessGenFun_cos]

/-- Fourier integral of `diskStiffnessGenFun κ h` at `L = p / 2` for even `p`
(Theorem 3.5 item 4). -/
theorem fourier_diskStiffnessGenFun_half_of_even (κ h : ℝ) {p : ℕ} (hp : Even p) :
    ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          diskStiffnessGenFun κ h x * Real.cos (((p / 2 : ℕ) : ℝ) * x) =
      (1 / 4 : ℝ) * (p : ℝ) * κ ^ 2 * h * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ ((p : ℤ) + 2) (2 * κ * h * Real.sin t) +
          Real.besselJ ((p : ℤ) - 2) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (p : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)) := by
  have h2 : 2 * ((p / 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hp.two_dvd
  have hc := fourier_diskStiffnessGenFun_cos κ h p ((p / 2 : ℕ) : ℤ)
  rw [Int.cast_natCast, h2] at hc
  simpa using hc

/-- Algebraic multiplicity parity for `diskStiffnessMatrix κ h p` when `p` is odd. -/
theorem diskStiffnessMatrix_roots_count_parity_odd {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Odd p) :
    Odd ((diskStiffnessMatrix κ h p).charpoly.roots.count
      (circulantEig (diskStiffnessMatrix κ h p) ⟨0, NeZero.pos p⟩)) ∧
      ∀ μ : ℂ, μ ≠ circulantEig (diskStiffnessMatrix κ h p) ⟨0, NeZero.pos p⟩ →
        Even ((diskStiffnessMatrix κ h p).charpoly.roots.count μ) :=
  (isCirculantMatrix_diskStiffnessMatrix hh p).roots_count_parity_of_isSymm_odd hp
    (isSymm_diskStiffnessMatrix hh p)

/-- Algebraic multiplicity parity for `diskStiffnessMatrix κ h p` when `p` is even. -/
theorem diskStiffnessMatrix_roots_count_parity_even {κ h : ℝ} (hh : 0 < h) {p : ℕ} [NeZero p]
    (hp : Even p) :
    let q₀ : Fin p := ⟨0, NeZero.pos p⟩
    let q_half : Fin p := ⟨p / 2, Nat.div_lt_self (NeZero.pos p) (by decide)⟩
    (∀ μ : ℂ, μ ≠ circulantEig (diskStiffnessMatrix κ h p) q₀ →
        μ ≠ circulantEig (diskStiffnessMatrix κ h p) q_half →
        Even ((diskStiffnessMatrix κ h p).charpoly.roots.count μ)) ∧
      ((circulantEig (diskStiffnessMatrix κ h p) q₀ =
            circulantEig (diskStiffnessMatrix κ h p) q_half ∧
          ∀ μ : ℂ, Even ((diskStiffnessMatrix κ h p).charpoly.roots.count μ)) ∨
        (circulantEig (diskStiffnessMatrix κ h p) q₀ ≠
            circulantEig (diskStiffnessMatrix κ h p) q_half ∧
          Odd ((diskStiffnessMatrix κ h p).charpoly.roots.count
            (circulantEig (diskStiffnessMatrix κ h p) q₀)) ∧
          Odd ((diskStiffnessMatrix κ h p).charpoly.roots.count
            (circulantEig (diskStiffnessMatrix κ h p) q_half)))) :=
  (isCirculantMatrix_diskStiffnessMatrix hh p).roots_count_parity_of_isSymm_even hp
    (isSymm_diskStiffnessMatrix hh p)

/-- Exact discrete Fourier eigenvalue of `diskSystemMatrix κ h p` (`h > 0`). -/
theorem circulantEig_diskSystemMatrix {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    circulantEig (diskSystemMatrix κ h p) q =
      (κ : ℂ) ^ 2 * circulantEig (diskMassMatrix κ h p) q +
        circulantEig (diskStiffnessMatrix κ h p) q := by
  rw [diskSystemMatrix_eq_add hh p, circulantEig_add, circulantEig_smul]

/-- Every eigenvalue of `diskSystemMatrix κ h p` is real (`h > 0`). -/
theorem circulantEig_diskSystemMatrix_im_eq_zero {κ h : ℝ} (hh : 0 < h) {p : ℕ} (q : Fin p) :
    (circulantEig (diskSystemMatrix κ h p) q).im = 0 := by
  have : NeZero p := ⟨q.pos.ne'⟩
  exact (isCirculantMatrix_diskSystemMatrix hh p).circulantEig_im_eq_zero_of_real_isSymm
    (diskSystemMatrix_im_eq_zero hh) (isSymm_diskSystemMatrix hh p) q

/-- Spectral circulant synthesis of `diskSystemMatrix κ h p`. -/
theorem diskSystemMatrix_eq_spectralCirculant {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskSystemMatrix κ h p = spectralCirculant (circulantEig (diskSystemMatrix κ h p)) :=
  (isCirculantMatrix_diskSystemMatrix hh p).eq_spectralCirculant

/-- Unitary DFT diagonalization of `diskSystemMatrix κ h p`. -/
theorem diskSystemMatrix_diagEig {κ h : ℝ} (hh : 0 < h) (p : ℕ) [NeZero p] :
    diskSystemMatrix κ h p =
      (unitaryDFT p)ᴴ * diagEigMatrix (diskSystemMatrix κ h p) * unitaryDFT p :=
  (isCirculantMatrix_diskSystemMatrix hh p).eq_conjTranspose_mul_diagEigMatrix_mul_of_isSymm
    (isSymm_diskSystemMatrix hh p)

end Papers.arxiv_2509_14500
