module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonah A. Reeger, "Observations on Recurrent
   Loss in the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion
   Equation", arXiv:2503.19036, https://arxiv.org/abs/2503.19036. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.ComplexRoot
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Dahlquist
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.GStability
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2503_19036.MultistepStability.AdamsBashforth
public import Papers.arxiv_2503_19036.MultistepStability.LinearStability

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# AB-2 and AB-3 Stability Regions, Schur--Cohn Criteria, and Critical Step Sizes

Formalization of the quadratic and cubic Schur--Cohn stability criteria, AB-2 imaginary-axis
instability, closedness of the AB-2 stability region, AB-3 imaginary-axis stability up to
$12\sqrt{11}/55$, left-half-plane small-step stability, and strictly positive critical step sizes
$h_{t,N,\nu,2}$ and $h_{t,N,\nu,3}$ from Sections 8 and 9 of *Observations on Recurrent Loss in
the Neural Network Model of a Partial Differential Equation: the Advection-Diffusion Equation*
(`arXiv:2503.19036`) under standard Lean axioms.

## Main declarations

- `quadratic_schurCohn_necessary`, `quadratic_schurCohn_strict`,
  `paperLiteralBoundaryCurve_ab2_counterexample`, `not_mem_ab2_stabilityRegion_pure_imag`,
  `isClosed_ab2_stabilityRegion`, `ab2_mem_stabilityRegion_of_re_neg`.
- `abAdmissibleStepSet`, `ab2_admissibleStepSet_critical_pos`.
- `ab3_mem_stabilityRegion_pure_imag`, `ab3_mem_stabilityRegion_pure_imag_concrete`,
  `ab3_mem_stabilityRegion_of_re_nonpos`, `ab3_admissibleStepSet_critical_pos`.

## Source correspondence

- Sections 8--9 (`arXiv:2503.19036`): imaginary-axis instability and critical step size
  $h_{t,N,\nu,2}$ for AB-2, and imaginary-axis and left-half-plane stability thresholds for AB-3.

## Formalization Notes

- **Section 5 (`arXiv:2503.19036`, line 251)**: writes `-i(s - 1 - l)\theta` in the denominator
  exponent instead of `+i(s - 1 - l)\theta` (`paperLiteralBoundaryCurve_ab2_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2503_19036

open Polynomial

section AB2AndAB3

private lemma complex_quadratic_roots (b c : ℂ) :
    ∃ ζ₁ ζ₂ : ℂ, b = -(ζ₁ + ζ₂) ∧ c = ζ₁ * ζ₂ ∧
      X ^ 2 + C b * X + C c = (X - C ζ₁) * (X - C ζ₂) := by
  have hdeg : (0 : WithBot ℕ) < (X ^ 2 + C b * X + C c).degree := by
    have hnat : (X ^ 2 + C b * X + C c).natDegree = 2 := by compute_degree!
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by omega : 0 < _)), hnat]; decide
  obtain ⟨ζ₁, hζ₁⟩ := Complex.exists_root hdeg
  have hc : c = ζ₁ * (-b - ζ₁) := by
    linear_combination (by simpa [IsRoot] using hζ₁ : ζ₁ ^ 2 + b * ζ₁ + c = 0)
  refine ⟨ζ₁, -b - ζ₁, by ring, hc, ?_⟩
  rw [hc]; simp only [map_mul, map_sub, map_neg]; ring

private lemma complex_quadratic_schur_identity (ζ₁ ζ₂ : ℂ) :
    star (-(ζ₁ + ζ₂)) - star (ζ₁ * ζ₂) * (-(ζ₁ + ζ₂)) =
      -star ζ₁ * (1 - ((‖ζ₂‖ ^ 2 : ℝ) : ℂ)) - star ζ₂ * (1 - ((‖ζ₁‖ ^ 2 : ℝ) : ℂ)) := by
  have hz₁ : ζ₁ * star ζ₁ = ((‖ζ₁‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hz₂ : ζ₂ * star ζ₂ = ((‖ζ₂‖ ^ 2 : ℝ) : ℂ) := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [star_neg, star_add, star_mul]
  linear_combination (star ζ₁ * hz₂) + (star ζ₂ * hz₁)

/-- Necessary algebraic Schur--Cohn condition for a complex monic quadratic $\zeta^2 + b \zeta + c$
to satisfy the Dahlquist root condition. -/
theorem quadratic_schurCohn_necessary {b c : ℂ}
    (h : LinearMultistep.SatisfiesDahlquistRootCondition (X ^ 2 + C b * X + C c)) :
    ‖c‖ ≤ 1 ∧ ‖star b - star c * b‖ ≤ 1 - ‖c‖ ^ 2 := by
  obtain ⟨ζ₁, ζ₂, hb, hc, hfac⟩ := complex_quadratic_roots b c
  have h1 : ‖ζ₁‖ ≤ 1 := (h ζ₁ (by simp [hfac])).1
  have h2 : ‖ζ₂‖ ≤ 1 := (h ζ₂ (by simp [hfac])).1
  have hid := complex_quadratic_schur_identity ζ₁ ζ₂; rw [← hb, ← hc] at hid
  refine ⟨by rw [hc, norm_mul]; nlinarith [norm_nonneg ζ₁, norm_nonneg ζ₂], ?_⟩
  rw [hid]
  calc ‖-star ζ₁ * (1 - ((‖ζ₂‖ ^ 2 : ℝ) : ℂ)) - star ζ₂ * (1 - ((‖ζ₁‖ ^ 2 : ℝ) : ℂ))‖
      ≤ ‖-star ζ₁ * (1 - ((‖ζ₂‖ ^ 2 : ℝ) : ℂ))‖ + ‖star ζ₂ * (1 - ((‖ζ₁‖ ^ 2 : ℝ) : ℂ))‖ :=
        norm_sub_le _ _
    _ = ‖ζ₁‖ * (1 - ‖ζ₂‖ ^ 2) + ‖ζ₂‖ * (1 - ‖ζ₁‖ ^ 2) := by
        rw [show (1 : ℂ) - ((‖ζ₂‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖ζ₂‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
          show (1 : ℂ) - ((‖ζ₁‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖ζ₁‖ ^ 2 : ℝ) : ℂ) by push_cast; ring]
        simp only [norm_neg, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [norm_nonneg ζ₂] : 0 ≤ 1 - ‖ζ₂‖ ^ 2),
          abs_of_nonneg (by nlinarith [norm_nonneg ζ₁] : 0 ≤ 1 - ‖ζ₁‖ ^ 2)]
    _ ≤ 1 - ‖c‖ ^ 2 := by
        rw [hc, norm_mul]
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
          mul_nonneg (norm_nonneg ζ₁) (norm_nonneg ζ₂), mul_le_of_le_one_left (norm_nonneg ζ₂) h1]

/-- Sufficient strict algebraic Schur--Cohn criterion: if $\|c\| < 1$ and
$\|\overline{b} - \overline{c} b\| < 1 - \|c\|^2$, then every root satisfies $\|\zeta\| < 1$. -/
theorem quadratic_schurCohn_strict {b c : ℂ} (hc : ‖c‖ < 1)
    (hsc : ‖star b - star c * b‖ < 1 - ‖c‖ ^ 2) :
    (∀ ζ : ℂ, (X ^ 2 + C b * X + C c).eval ζ = 0 → ‖ζ‖ < 1) ∧
      LinearMultistep.SatisfiesDahlquistRootCondition (X ^ 2 + C b * X + C c) := by
  obtain ⟨ζ₁, ζ₂, hb, hc_eq, hfac⟩ := complex_quadratic_roots b c
  have hcontra : ∀ u v : ℂ, u * v = c →
      ‖-star u * (1 - ((‖v‖ ^ 2 : ℝ) : ℂ)) - star v * (1 - ((‖u‖ ^ 2 : ℝ) : ℂ))‖ <
        1 - ‖c‖ ^ 2 →
      ‖u‖ < 1 := fun u v huv hlt ↦ by
    by_contra! hu
    have huv_lt : ‖u‖ * ‖v‖ < 1 := by simpa [← huv, norm_mul] using hc
    have hv : ‖v‖ < 1 := by nlinarith [norm_nonneg v]
    have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hu1 : 0 ≤ ‖u‖ ^ 2 - 1 := by nlinarith [norm_nonneg u]
    have hrev := norm_sub_norm_le (star u * ((1 - ‖v‖ ^ 2 : ℝ) : ℂ))
      (star v * ((‖u‖ ^ 2 - 1 : ℝ) : ℂ))
    rw [show ‖star u * ((1 - ‖v‖ ^ 2 : ℝ) : ℂ) - star v * ((‖u‖ ^ 2 - 1 : ℝ) : ℂ)‖ =
        ‖-star u * (1 - ((‖v‖ ^ 2 : ℝ) : ℂ)) - star v * (1 - ((‖u‖ ^ 2 : ℝ) : ℂ))‖ by
      rw [← norm_neg]; congr 1; push_cast; ring] at hrev
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1v,
      abs_of_nonneg hu1] at hrev
    have hbd : 1 - ‖c‖ ^ 2 ≤ ‖u‖ * (1 - ‖v‖ ^ 2) - ‖v‖ * (‖u‖ ^ 2 - 1) := by
      rw [← huv, norm_mul]; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv.le),
        mul_nonneg (norm_nonneg u) (norm_nonneg v)]
    linarith
  have hid1 := complex_quadratic_schur_identity ζ₁ ζ₂; rw [← hb, ← hc_eq] at hid1
  have hid2 := complex_quadratic_schur_identity ζ₂ ζ₁
  rw [add_comm ζ₂ ζ₁, mul_comm ζ₂ ζ₁, ← hb, ← hc_eq] at hid2
  have hr1 : ‖ζ₁‖ < 1 := hcontra ζ₁ ζ₂ hc_eq.symm (hid1 ▸ hsc)
  have hr2 : ‖ζ₂‖ < 1 := hcontra ζ₂ ζ₁ (mul_comm ζ₁ ζ₂ ▸ hc_eq.symm) (hid2 ▸ hsc)
  have hall : ∀ ζ : ℂ, (X ^ 2 + C b * X + C c).eval ζ = 0 → ‖ζ‖ < 1 := fun ζ hζ ↦ by
    rw [hfac, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C] at hζ
    rcases mul_eq_zero.mp hζ with h1 | h2
    · exact (sub_eq_zero.mp h1) ▸ hr1
    · exact (sub_eq_zero.mp h2) ▸ hr2
  exact ⟨hall, fun ζ hζ ↦
    have hlt := hall ζ (by simpa using hζ); ⟨hlt.le, fun h1 ↦ absurd h1 hlt.ne⟩⟩

private lemma ab2_charpoly_eq (ξ : ℂ) :
    (multistepAmpMatrix 2 (adamsBashforthWeight 2) ξ).charpoly =
      X ^ 2 + C (-(1 + (3 / 2 : ℂ) * ξ)) * X + C ((1 / 2 : ℂ) * ξ) := by
  rw [charpoly_multistepAmpMatrix (by decide)]
  have her : (Finset.univ : Finset (Fin 2)).erase ⟨0, by decide⟩ = {⟨1, by decide⟩} := by decide
  rw [her, Finset.sum_singleton]
  have hw0 : (adamsBashforthWeight 2 ⟨0, by decide⟩ : ℂ) = 3 / 2 := by
    change (adamsBashforthWeight 2 0 : ℂ) = 3 / 2
    rw [adamsBashforthWeight_two_zero]; push_cast; ring
  have hw1 : (adamsBashforthWeight 2 ⟨1, by decide⟩ : ℂ) = -(1 / 2 : ℂ) := by
    change (adamsBashforthWeight 2 1 : ℂ) = -(1 / 2 : ℂ)
    rw [adamsBashforthWeight_two_one]; push_cast; ring
  rw [hw0, hw1]; simp only [map_add, map_neg, map_mul, map_one]; ring

/-- Counterexample showing the sign-flipped denominator fails root-locus membership: for AB-2 at
$\theta = \pi/2$, `paperLiteralBoundaryCurve` gives $4/5 - 2i/5$ ($\mathrm{Re} > 0$),
failing both the root-locus equation at $e^{i\pi/2}$ and AB-2 stability. -/
theorem paperLiteralBoundaryCurve_ab2_counterexample :
    let ξ := paperLiteralBoundaryCurve 2 (adamsBashforthWeight 2) (Real.pi / 2)
    ξ = 4 / 5 - 2 / 5 * Complex.I ∧ 0 < ξ.re ∧
      (multistepAmpMatrix 2 (adamsBashforthWeight 2) ξ).charpoly.eval
        (Complex.exp (Complex.I * (Real.pi / 2))) ≠ 0 ∧
      ξ ∉ multistepStabilityRegion 2 (adamsBashforthWeight 2) := by
  have hexp1 : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
  have hexp2 : Complex.exp (Complex.I * (2 : ℂ) * ((Real.pi : ℂ) / 2)) = -1 := by
    rw [show Complex.I * (2 : ℂ) * ((Real.pi : ℂ) / 2) = (Real.pi : ℂ) * Complex.I by ring]
    exact Complex.exp_pi_mul_I
  have hsum : (∑ l : Fin 2, (adamsBashforthWeight 2 l : ℂ) *
      Complex.exp (-Complex.I * ((2 - 1 - l.1 : ℕ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ))) =
      (-1 / 2 : ℂ) - (3 / 2 : ℂ) * Complex.I := by
    rw [Fin.sum_univ_two, adamsBashforthWeight_two_zero, adamsBashforthWeight_two_one]
    have he : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
      rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = -(Complex.I * ((Real.pi : ℂ) / 2)) by
        push_cast; ring, Complex.exp_neg, hexp1, Complex.inv_I]
    simp only [Fin.val_zero, Fin.val_one]
    rw [show (2 - 1 - 0 : ℕ) = 1 by decide, show (2 - 1 - 1 : ℕ) = 0 by decide]
    simp only [Nat.cast_one, Nat.cast_zero, mul_one, mul_zero, zero_mul, Complex.exp_zero]
    rw [he]; push_cast; ring
  have hval : paperLiteralBoundaryCurve 2 (adamsBashforthWeight 2) (Real.pi / 2) =
      4 / 5 - 2 / 5 * Complex.I := by
    rw [paperLiteralBoundaryCurve_def, hsum, show (2 - 1 : ℕ) = 1 by decide]
    simp only [Nat.cast_ofNat, Nat.cast_one, mul_one]; push_cast; rw [hexp2, hexp1]
    apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq] <;> norm_num
  refine ⟨hval, by rw [hval]; simp, ?_, ?_⟩
  · rw [hval, ab2_charpoly_eq, hexp1]; intro h0
    have him := congrArg Complex.im h0; simp at him; norm_num at him
  · rw [hval, mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab2_charpoly_eq]
    intro hsc
    have hnec := (quadratic_schurCohn_necessary hsc).2
    have hsq := sq_le_sq' (by linarith [norm_nonneg (star (-(1 + (3 / 2 : ℂ) *
      (4 / 5 - 2 / 5 * Complex.I))) - star ((1 / 2 : ℂ) * (4 / 5 - 2 / 5 * Complex.I)) *
      (-(1 + (3 / 2 : ℂ) * (4 / 5 - 2 / 5 * Complex.I))))]) hnec
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
    simp [Complex.normSq] at hsq; norm_num at hsq

/-- AB-2 is unstable along the entire nonzero imaginary axis. -/
theorem not_mem_ab2_stabilityRegion_pure_imag {y : ℝ} (hy : y ≠ 0) :
    Complex.I * (y : ℂ) ∉ multistepStabilityRegion 2 (adamsBashforthWeight 2) := by
  rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide), ab2_charpoly_eq]
  intro hsc; obtain ⟨_, hnec⟩ := quadratic_schurCohn_necessary hsc
  have hsq : ‖star (-(1 + (3 / 2 : ℂ) * (Complex.I * (y : ℂ)))) -
      star ((1 / 2 : ℂ) * (Complex.I * (y : ℂ))) *
        (-(1 + (3 / 2 : ℂ) * (Complex.I * (y : ℂ))))‖ ^ 2 ≤
      (1 - ‖(1 / 2 : ℂ) * (Complex.I * (y : ℂ))‖ ^ 2) ^ 2 := by
    have := (quadratic_schurCohn_necessary hsc).1
    nlinarith [norm_nonneg (star (-(1 + (3 / 2 : ℂ) * (Complex.I * (y : ℂ)))) -
      star ((1 / 2 : ℂ) * (Complex.I * (y : ℂ))) * (-(1 + (3 / 2 : ℂ) * (Complex.I * (y : ℂ)))))]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq] at hsq
  simp [Complex.normSq] at hsq
  have hy4 : 0 < y ^ 4 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring]; exact pow_pos (sq_pos_iff.mpr hy) 2
  linarith

private lemma ab2_no_double_root_ge_one (ξ ζ : ℂ)
    (hroot : (multistepAmpMatrix 2 (adamsBashforthWeight 2) ξ).charpoly.eval ζ = 0)
    (hderiv : (multistepAmpMatrix 2 (adamsBashforthWeight 2) ξ).charpoly.derivative.eval ζ = 0) :
    ‖ζ‖ < 1 := by
  rw [ab2_charpoly_eq] at hroot hderiv
  rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, mul_one,
    derivative_C, add_zero] at hderiv
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at hroot hderiv
  have hξ : ξ = (4 * ζ - 2) / 3 := by
    have : 2 * ζ + -(1 + 3 / 2 * ξ) = 0 := by simpa using hderiv
    linear_combination -(2 / 3 : ℂ) * this
  rw [hξ] at hroot
  have hroot' : 3 * ζ ^ 2 - 2 * ζ + 1 = 0 := by
    field_simp at hroot; linear_combination -(1 / 2 : ℂ) * hroot
  have hq : (3 * ζ - 1) ^ 2 = -2 := by linear_combination 3 * hroot'
  have hre_im : (3 * ζ.re - 1) * (3 * ζ.im) = 0 := by
    have := congrArg Complex.im hq; simp [sq] at this; linarith
  have hre_sq : (3 * ζ.re - 1) ^ 2 - (3 * ζ.im) ^ 2 = -2 := by
    have := congrArg Complex.re hq; simp [sq] at this; linarith
  have hzr : 3 * ζ.re - 1 = 0 := by
    rcases mul_eq_zero.mp hre_im with h1 | h2
    · exact h1
    · exfalso; rw [h2] at hre_sq; nlinarith
  have hnsq : ‖ζ‖ ^ 2 = 1 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rw [hzr] at hre_sq; nlinarith
  nlinarith [norm_nonneg ζ]

/-- The AB-2 linear stability region is closed in $\mathbb{C}$. -/
theorem isClosed_ab2_stabilityRegion :
    IsClosed (multistepStabilityRegion 2 (adamsBashforthWeight 2)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro ξ₀ hξ₀
  rw [Set.mem_compl_iff, mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition
    (by decide)] at hξ₀
  rw [LinearMultistep.satisfiesDahlquistRootCondition_iff] at hξ₀
  simp only [not_forall, not_and] at hξ₀
  obtain ⟨ζ₀, hζ₀, hcase⟩ := hξ₀
  have hgt : 1 < ‖ζ₀‖ := by
    by_contra! hle
    obtain ⟨_, hderiv⟩ := hcase hle
    rw [not_not] at hderiv
    linarith [ab2_no_double_root_ge_one ξ₀ ζ₀ (by simpa using hζ₀) (by simpa using hderiv)]
  have hζ₀_eval : (X ^ 2 + C (-(1 + (3 / 2 : ℂ) * ξ₀)) * X +
      C ((1 / 2 : ℂ) * ξ₀)).eval ζ₀ = 0 := by simpa [ab2_charpoly_eq] using hζ₀
  let b : ℂ → ℂ := fun ξ ↦ -(1 + (3 / 2 : ℂ) * ξ)
  let c : ℂ → ℂ := fun ξ ↦ (1 / 2 : ℂ) * ξ
  let d : ℂ := 2 * ζ₀ + b ξ₀
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have hderiv0 : (multistepAmpMatrix 2 (adamsBashforthWeight 2) ξ₀).charpoly.derivative.eval
        ζ₀ = 0 := by
      rw [ab2_charpoly_eq, derivative_add, derivative_add, derivative_X_pow, derivative_C_mul,
        derivative_X, mul_one, derivative_C, add_zero]; simpa [d, b] using hd0
    linarith [ab2_no_double_root_ge_one ξ₀ ζ₀ (by simpa using hζ₀) hderiv0]
  have hd_sq : d ^ 2 = b ξ₀ ^ 2 - 4 * c ξ₀ := by
    have hev : ζ₀ ^ 2 + b ξ₀ * ζ₀ + c ξ₀ = 0 := by simpa [b, c] using hζ₀_eval
    dsimp only [d]; linear_combination 4 * hev
  let Δ : ℂ → ℂ := fun ξ ↦ (b ξ ^ 2 - 4 * c ξ) / d ^ 2
  let ζfn : ℂ → ℂ := fun ξ ↦ (-b ξ + d * Complex.exp ((1 / 2 : ℂ) * Complex.log (Δ ξ))) / 2
  have hΔ_at : Δ ξ₀ = 1 := by simp [Δ, ← hd_sq, div_self (pow_ne_zero 2 hd_ne)]
  have hΔ_cont : Continuous Δ := by fun_prop
  have hlog_cont : ContinuousAt (fun ξ ↦ Complex.log (Δ ξ)) ξ₀ :=
    hΔ_cont.continuousAt.clog (by rw [hΔ_at]; exact Complex.one_mem_slitPlane)
  have hζ_cont : ContinuousAt ζfn ξ₀ := ContinuousAt.div_const
    ((show Continuous b from by fun_prop).continuousAt.neg.add (continuousAt_const.mul
      (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul hlog_cont)))) 2
  have hζ_at : ζfn ξ₀ = ζ₀ := by simp [ζfn, hΔ_at, d]
  filter_upwards [(hΔ_cont.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds
      (by rw [hΔ_at]; exact Complex.one_mem_slitPlane))).and
    (hζ_cont.norm.eventually (lt_mem_nhds (show 1 < ‖ζfn ξ₀‖ by rw [hζ_at]; exact hgt)))] with
      ξ ⟨hΔ_slit, hζ_gt⟩
  rw [Set.mem_compl_iff, mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition
    (by decide), ab2_charpoly_eq]
  intro hsc
  have hexp_sq : Complex.exp ((1 / 2 : ℂ) * Complex.log (Δ ξ)) ^ 2 = Δ ξ := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * Complex.log (Δ ξ)) =
      Complex.log (Δ ξ) by ring, Complex.exp_log (Complex.slitPlane_ne_zero hΔ_slit)]
  have hroot_ξ : (X ^ 2 + C (b ξ) * X + C (c ξ)).eval (ζfn ξ) = 0 := by
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]; dsimp only [ζfn]
    have hdsq_val : d ^ 2 * Complex.exp ((1 / 2 : ℂ) * Complex.log (Δ ξ)) ^ 2 =
        b ξ ^ 2 - 4 * c ξ := by rw [hexp_sq]; simp [Δ, mul_div_cancel₀ _ (pow_ne_zero 2 hd_ne)]
    linear_combination (1 / 4 : ℂ) * hdsq_val
  exact not_lt_of_ge (hsc (ζfn ξ) (by simpa [b, c] using hroot_ξ)).1 hζ_gt

/-- Open-left-half-plane small-step stability for AB-2. -/
theorem ab2_mem_stabilityRegion_of_re_neg {lam : ℂ} (hlam : lam = 0 ∨ lam.re < 0) :
    ∃ h_max > 0, ∀ h_t ∈ Set.Ioo (0 : ℝ) h_max,
      (h_t : ℂ) * lam ∈ multistepStabilityRegion 2 (adamsBashforthWeight 2) := by
  rcases hlam with rfl | hre
  · refine ⟨1, zero_lt_one, fun h_t _ ↦ ?_⟩
    rw [mul_zero, mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab2_charpoly_eq]
    intro ζ hζ
    have hζ' : ζ * (ζ - 1) = 0 := by
      simp only [mul_zero, add_zero, map_zero, map_add, map_mul, map_pow, map_neg, map_one,
        aeval_X] at hζ
      linear_combination hζ
    rcases mul_eq_zero.mp hζ' with rfl | h1
    · exact ⟨by simp, fun h ↦ by simp at h⟩
    · exact ⟨by rw [sub_eq_zero.mp h1]; simp,
        fun _ ↦ by rw [sub_eq_zero.mp h1]; simp [derivative_add]⟩
  · let x : ℝ := -lam.re
    have hx : 0 < x := neg_pos.mpr hre
    have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
    let h_max : ℝ := min (1 / ‖lam‖) (min 1 (x / (2 * x * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 + 1)))
    have hh_max : 0 < h_max := lt_min (one_div_pos.mpr hlam_pos)
      (lt_min zero_lt_one (div_pos hx (by positivity)))
    refine ⟨h_max, hh_max, fun h_t hh ↦ ?_⟩
    rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab2_charpoly_eq]
    let ξ : ℂ := (h_t : ℂ) * lam
    have hht0 : 0 < h_t := hh.1
    have hh1 : h_t < 1 / ‖lam‖ := hh.2.trans_le (min_le_left _ _)
    have hh2 : h_t < 1 := hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hh3 : h_t < x / (2 * x * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 + 1) :=
      hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hnorm_ξ : ‖ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hht0]
      exact (lt_div_iff₀ hlam_pos).mp hh1
    have hc_lt : ‖(1 / 2 : ℂ) * ξ‖ < 1 := by rw [norm_mul]; norm_num; linarith
    have hc_pos : 0 < 1 - ‖(1 / 2 : ℂ) * ξ‖ ^ 2 := by
      have := norm_nonneg ((1 / 2 : ℂ) * ξ); nlinarith
    have hdiff : ‖star (-(1 + (3 / 2 : ℂ) * ξ)) -
        star ((1 / 2 : ℂ) * ξ) * (-(1 + (3 / 2 : ℂ) * ξ))‖ ^ 2 <
        (1 - ‖(1 / 2 : ℂ) * ξ‖ ^ 2) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      let u : ℝ := ξ.re; let v : ℝ := ξ.im
      have hu_eq : u = -h_t * x := by simp [u, ξ, x]
      have hr2 : u ^ 2 + v ^ 2 = h_t ^ 2 * ‖lam‖ ^ 2 := by
        rw [show u ^ 2 + v ^ 2 = Complex.normSq ξ by simp [u, v, Complex.normSq_apply, sq],
          Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hht0, mul_pow]
      have halg : (1 - Complex.normSq ((1 / 2 : ℂ) * ξ)) ^ 2 -
          Complex.normSq (star (-(1 + (3 / 2 : ℂ) * ξ)) -
            star ((1 / 2 : ℂ) * ξ) * (-(1 + (3 / 2 : ℂ) * ξ))) =
          -2 * u + (3 / 2 : ℝ) * u * (u ^ 2 + v ^ 2) - (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 := by
        simp [u, v, Complex.normSq_apply]; ring
      have hpoly : -2 * u + (3 / 2 : ℝ) * u * (u ^ 2 + v ^ 2) - (1 / 2 : ℝ) * (u ^ 2 + v ^ 2) ^ 2 =
          h_t * (2 * x - (3 / 2 : ℝ) * h_t ^ 2 * x * ‖lam‖ ^ 2 -
            (1 / 2 : ℝ) * h_t ^ 3 * ‖lam‖ ^ 4) := by rw [hr2, hu_eq]; ring
      have hsub_le : (3 / 2 : ℝ) * h_t ^ 2 * x * ‖lam‖ ^ 2 + (1 / 2 : ℝ) * h_t ^ 3 * ‖lam‖ ^ 4 ≤
          h_t * ((3 / 2 : ℝ) * x * ‖lam‖ ^ 2 + (1 / 2 : ℝ) * ‖lam‖ ^ 4) := by
        have hp2 : h_t ^ 2 ≤ h_t := by nlinarith
        have hp3 : h_t ^ 3 ≤ h_t := by nlinarith
        nlinarith [mul_nonneg hx.le (sq_nonneg ‖lam‖), pow_nonneg (norm_nonneg lam) 4]
      have hmul_lt : h_t * ((3 / 2 : ℝ) * x * ‖lam‖ ^ 2 + (1 / 2 : ℝ) * ‖lam‖ ^ 4) < 2 * x := by
        have hlt_x := (lt_div_iff₀ (by positivity : 0 < 2 * x * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 + 1)).mp hh3
        have hcoeff : (3 / 2 : ℝ) * x * ‖lam‖ ^ 2 + (1 / 2 : ℝ) * ‖lam‖ ^ 4 ≤
            2 * x * ‖lam‖ ^ 2 + ‖lam‖ ^ 4 + 1 := by
          nlinarith [mul_nonneg hx.le (sq_nonneg ‖lam‖), pow_nonneg (norm_nonneg lam) 4]
        linarith [mul_le_mul_of_nonneg_left hcoeff hht0.le]
      linarith [mul_pos hht0 (by linarith :
        0 < 2 * x - (3 / 2 : ℝ) * h_t ^ 2 * x * ‖lam‖ ^ 2 - (1 / 2 : ℝ) * h_t ^ 3 * ‖lam‖ ^ 4)]
    exact (quadratic_schurCohn_strict hc_lt (by
      nlinarith [norm_nonneg (star (-(1 + (3 / 2 : ℂ) * ξ)) -
        star ((1 / 2 : ℂ) * ξ) * (-(1 + (3 / 2 : ℂ) * ξ)))])).2

/-- Set of positive step sizes $h_t > 0$ stabilizing all eigenvalues $\lambda_k$. -/
def abAdmissibleStepSet {ι : Type*} (s : ℕ) (α : Fin s → ℝ) (lam : ι → ℂ) : Set ℝ :=
  {h_t : ℝ | 0 < h_t ∧ ∀ k : ι, (h_t : ℂ) * lam k ∈ multistepStabilityRegion s α}

/-- Definitional unfolding of `abAdmissibleStepSet`. -/
theorem abAdmissibleStepSet_def {ι : Type*} (s : ℕ) (α : Fin s → ℝ) (lam : ι → ℂ) :
    abAdmissibleStepSet s α lam =
      {h_t : ℝ | 0 < h_t ∧ ∀ k : ι, (h_t : ℂ) * lam k ∈ multistepStabilityRegion s α} := rfl

/-- Membership characterization of `abAdmissibleStepSet`. -/
@[simp, grind =]
theorem mem_abAdmissibleStepSet_iff {ι : Type*} (s : ℕ) (α : Fin s → ℝ) (lam : ι → ℂ)
    (h_t : ℝ) :
    h_t ∈ abAdmissibleStepSet s α lam ↔
      0 < h_t ∧ ∀ k : ι, (h_t : ℂ) * lam k ∈ multistepStabilityRegion s α := Iff.rfl

/-- Critical AB-2 step size $h_{t,N,\nu,2} > 0$: admissible step-size set is nonempty, bounded
above, and attains its strictly positive supremum. -/
theorem ab2_admissibleStepSet_critical_pos {ι : Type*} [Finite ι] (lam : ι → ℂ)
    (hlam : ∀ k : ι, lam k = 0 ∨ (lam k).re < 0) (hne : ∃ k : ι, lam k ≠ 0) :
    let S := abAdmissibleStepSet 2 (adamsBashforthWeight 2) lam
    (∃ h_max > 0, Set.Ioo 0 h_max ⊆ S) ∧ BddAbove S ∧ 0 < sSup S ∧ sSup S ∈ S := by
  classical
  let := Fintype.ofFinite ι; intro S
  choose hk hk_pos hk_mem using fun k : ι ↦ ab2_mem_stabilityRegion_of_re_neg (hlam k)
  obtain ⟨k₀, hk₀_ne⟩ := hne
  let h_max : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ hk
  have hh_max : 0 < h_max := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hk_pos k
  have hsub : Set.Ioo 0 h_max ⊆ S := fun h_t hh ↦ ⟨hh.1, fun k ↦
    hk_mem k h_t ⟨hh.1, hh.2.trans_le (Finset.inf'_le hk (Finset.mem_univ k))⟩⟩
  have hbdd : BddAbove S := ⟨2 / ‖lam k₀‖, fun h_t hh ↦ by
    have hstab := hh.2 k₀
    rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab2_charpoly_eq] at hstab
    have hc := (quadratic_schurCohn_necessary hstab).1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh.1] at hc
    norm_num at hc; exact (le_div_iff₀ (norm_pos_iff.mpr hk₀_ne)).mpr (by linarith)⟩
  have hneS : S.Nonempty := ⟨h_max / 2, hsub ⟨half_pos hh_max, half_lt_self hh_max⟩⟩
  have hsup_pos : 0 < sSup S :=
    lt_of_lt_of_le (half_pos hh_max) (le_csSup hbdd (hsub ⟨half_pos hh_max, half_lt_self hh_max⟩))
  let T : Set ℝ := Set.Ici 0 ∩ ⋂ k : ι,
    (fun t : ℝ ↦ (t : ℂ) * lam k) ⁻¹' multistepStabilityRegion 2 (adamsBashforthWeight 2)
  have hT_closed : IsClosed T := isClosed_Ici.inter (isClosed_iInter fun k ↦
    isClosed_ab2_stabilityRegion.preimage (by fun_prop))
  have hmemT : sSup S ∈ T := hT_closed.closure_eq ▸
    closure_mono (fun _ hx ↦
      let hx' := (mem_abAdmissibleStepSet_iff _ _ _ _).mp hx
      Set.mem_inter hx'.1.le (Set.mem_iInter.mpr hx'.2)) (csSup_mem_closure hneS hbdd)
  exact ⟨⟨h_max, hh_max, hsub⟩, hbdd, hsup_pos,
    (mem_abAdmissibleStepSet_iff _ _ _ _).mpr ⟨hsup_pos, fun k ↦ Set.mem_iInter.mp hmemT.2 k⟩⟩

private lemma cubic_schur_rouche_helper (a₂ a₁ a₀ : ℂ) (ha₀ : ‖a₀‖ < 1)
    (hc_lt : ‖a₁ - a₀ * star a₂‖ < 1 - ‖a₀‖ ^ 2)
    (hsc : ‖(1 - ‖a₀‖ ^ 2) * star (a₂ - a₀ * star a₁) -
        star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)‖ <
      (1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2) :
    LinearMultistep.SatisfiesDahlquistRootCondition (X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀) := by
  let d : ℝ := 1 - ‖a₀‖ ^ 2
  have hd : 0 < d := by have := norm_nonneg a₀; nlinarith
  let b₀ : ℂ := a₂ - a₀ * star a₁; let c₀ : ℂ := a₁ - a₀ * star a₂
  have hq_roots : ∀ ζ : ℂ, (d : ℂ) * ζ ^ 2 + b₀ * ζ + c₀ = 0 → ‖ζ‖ < 1 := by
    have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    have hc_div : ‖c₀ / (d : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact (div_lt_one hd).mpr hc_lt
    have hsc_div : ‖star (b₀ / (d : ℂ)) - star (c₀ / (d : ℂ)) * (b₀ / (d : ℂ))‖ <
        1 - ‖c₀ / (d : ℂ)‖ ^ 2 := by
      have hsc' : ‖(d : ℂ) * star b₀ - star c₀ * b₀‖ < d ^ 2 - ‖c₀‖ ^ 2 := by
        dsimp only [d, b₀, c₀]; simpa using hsc
      rw [show star (b₀ / (d : ℂ)) - star (c₀ / (d : ℂ)) * (b₀ / (d : ℂ)) =
          ((d : ℂ) * star b₀ - star c₀ * b₀) / ((d : ℂ) ^ 2) by
        simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; field_simp [hd0],
        show 1 - ‖c₀ / (d : ℂ)‖ ^ 2 = (d ^ 2 - ‖c₀‖ ^ 2) / d ^ 2 by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]; field_simp [hd.ne'],
        norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      exact div_lt_div_of_pos_right hsc' (sq_pos_of_pos hd)
    intro ζ hζ
    refine (quadratic_schurCohn_strict hc_div hsc_div).1 ζ ?_
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rw [show ζ ^ 2 + b₀ / (d : ℂ) * ζ + c₀ / (d : ℂ) =
      ((d : ℂ) * ζ ^ 2 + b₀ * ζ + c₀) / (d : ℂ) by field_simp [hd0], hζ, zero_div]
  let P : ℂ → ℂ := fun w ↦ w ^ 3 + a₂ * w ^ 2 + a₁ * w + a₀
  let Pstar : ℂ → ℂ := fun w ↦ star a₀ * w ^ 3 + star a₁ * w ^ 2 + star a₂ * w + 1
  let Qstar : ℂ → ℂ := fun w ↦ star c₀ * w ^ 2 + star b₀ * w + (d : ℂ)
  have hd_coe : (d : ℂ) = 1 - a₀ * star a₀ := by
    dsimp only [d]; rw [← Complex.normSq_eq_norm_sq]; push_cast; rw [← Complex.mul_conj]; rfl
  have hQstar_nz : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Qstar w ≠ 0 := fun w hw hw0 ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    by_cases hwz : w = 0
    · have hd0 : (d : ℂ) = 0 := by simpa [Qstar, hwz] using hw0
      exact hd.ne' (Complex.ofReal_eq_zero.mp hd0)
    · have hζ_ge : 1 ≤ ‖(star w)⁻¹‖ := by
        rw [norm_inv, norm_star]; exact (one_le_inv₀ (norm_pos_iff.mpr hwz)).mpr hw
      have hQζ : (d : ℂ) * ((star w)⁻¹) ^ 2 + b₀ * (star w)⁻¹ + c₀ = 0 := by
        have hst : star (Qstar w) = 0 := by rw [hw0, star_zero]
        have hst' : star (star c₀ * w ^ 2 + star b₀ * w + (d : ℂ)) = 0 := hst
        simp only [star_add, star_mul, star_pow, star_star] at hst'
        rw [show star (d : ℂ) = (d : ℂ) from Complex.conj_ofReal d] at hst'
        have hsw : star w ≠ 0 := star_ne_zero.mpr hwz
        rw [show (d : ℂ) * ((star w)⁻¹) ^ 2 + b₀ * (star w)⁻¹ + c₀ =
          (c₀ * star w ^ 2 + b₀ * star w + (d : ℂ)) / star w ^ 2 by field_simp [hsw]; ring,
          show c₀ * star w ^ 2 + b₀ * star w + (d : ℂ) = 0 by linear_combination hst', zero_div]
      linarith [hq_roots _ hQζ]
  have hPstar_norm : ∀ w ∈ Metric.sphere (0 : ℂ) 1, ‖Pstar w‖ = ‖P w‖ := fun w hw ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw_inv : star w = w⁻¹ := by
      have hm := Complex.mul_conj w
      rw [Complex.normSq_eq_norm_sq, hw, one_pow, Complex.ofReal_one] at hm
      exact (inv_eq_of_mul_eq_one_right hm).symm
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    rw [show Pstar w = w ^ 3 * star (P w) by
      simp [P, Pstar, hw_inv]; field_simp [hw0]; ring, norm_mul, norm_pow, hw, one_pow, one_mul,
      norm_star]
  have hP_nz : ∀ w ∈ Metric.sphere (0 : ℂ) 1, P w ≠ 0 := fun w hw hPw ↦ by
    have hPs : Pstar w = 0 := norm_eq_zero.mp ((hPstar_norm w hw).trans (by rw [hPw, norm_zero]))
    have hid : P w - a₀ * Pstar w = w * ((d : ℂ) * w ^ 2 + b₀ * w + c₀) := by
      simp only [P, Pstar, b₀, c₀]; rw [hd_coe]; ring
    rw [hPw, hPs, mul_zero, sub_zero] at hid
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    linarith [hq_roots w ((mul_eq_zero.mp hid.symm).resolve_left hw0)]
  have hrouche : (∃ w ∈ Metric.ball (0 : ℂ) 1, Pstar w = 0) ↔
      ∃ w ∈ Metric.ball (0 : ℂ) 1, Qstar w = 0 := by
    refine TauCeti.rouche_exists_eq_zero_iff (by fun_prop) (by fun_prop) fun w hw ↦ ?_
    rw [show Pstar w - Qstar w = star a₀ * P w by
        simp only [Pstar, Qstar, P, b₀, c₀, star_sub, star_mul, star_star]; rw [hd_coe]; ring,
      norm_mul, norm_star, ← hPstar_norm w hw]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr fun h0 ↦
      hP_nz w hw (norm_eq_zero.mp ((hPstar_norm w hw).symm.trans (by rw [h0, norm_zero])))) ha₀
  have hPstar_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, Pstar w ≠ 0 := fun w hw h0 ↦ by
    obtain ⟨w', hw', hQw'⟩ := hrouche.mp ⟨w, hw, h0⟩
    exact hQstar_nz w' (Metric.ball_subset_closedBall hw') hQw'
  intro ζ hζ; have hPζ : P ζ = 0 := by simpa [P] using hζ
  have hlt1 : ‖ζ‖ < 1 := by
    by_contra! hge1
    rcases eq_or_lt_of_le hge1 with h1 | hgt1
    · exact hP_nz ζ (by simpa [Metric.mem_sphere, dist_zero_right] using h1.symm) hPζ
    · have hw_ball : (star ζ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_inv, norm_star]; exact inv_lt_one_of_one_lt₀ hgt1
      have hsz : star ζ ≠ 0 := star_ne_zero.mpr (norm_pos_iff.mp (by linarith))
      have hPs0 : Pstar ((star ζ)⁻¹) = 0 := by
        have hst : star (P ζ) = 0 := by rw [hPζ, star_zero]
        have hst' : star ζ ^ 3 + star a₂ * star ζ ^ 2 + star a₁ * star ζ + star a₀ = 0 := by
          simpa [P] using hst
        rw [show Pstar ((star ζ)⁻¹) =
          (star ζ ^ 3 + star a₂ * star ζ ^ 2 + star a₁ * star ζ + star a₀) / star ζ ^ 3 by
            simp only [Pstar]; field_simp [hsz]; ring, hst', zero_div]
      exact hPstar_ball _ hw_ball hPs0
  exact ⟨hlt1.le, fun h1 ↦ absurd h1 hlt1.ne⟩

private lemma ab3_charpoly_eq (ξ : ℂ) :
    (multistepAmpMatrix 3 (adamsBashforthWeight 3) ξ).charpoly =
      X ^ 3 + C (-(1 + (23 / 12 : ℂ) * ξ)) * X ^ 2 + C ((4 / 3 : ℂ) * ξ) * X +
        C (-(5 / 12 : ℂ) * ξ) := by
  rw [charpoly_multistepAmpMatrix (by decide)]
  have her : (Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩ =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [her, Finset.sum_pair (by decide)]
  have hw0 : (adamsBashforthWeight 3 ⟨0, by decide⟩ : ℂ) = 23 / 12 := by
    change (adamsBashforthWeight 3 0 : ℂ) = 23 / 12
    rw [adamsBashforthWeight_three_zero]; push_cast; ring
  have hw1 : (adamsBashforthWeight 3 ⟨1, by decide⟩ : ℂ) = -(4 / 3 : ℂ) := by
    change (adamsBashforthWeight 3 1 : ℂ) = -(4 / 3 : ℂ)
    rw [adamsBashforthWeight_three_one]; push_cast; ring
  have hw2 : (adamsBashforthWeight 3 ⟨2, by decide⟩ : ℂ) = 5 / 12 := by
    change (adamsBashforthWeight 3 2 : ℂ) = 5 / 12
    rw [adamsBashforthWeight_three_two]; push_cast; ring
  rw [hw0, hw1, hw2]; simp only [map_add, map_neg, map_mul, map_one]; ring

/-- Exact imaginary-axis stability for AB-3: $|y| < \frac{12\sqrt{11}}{55}$ implies
$i y \in \mathrm{multistepStabilityRegion}\,3\,(\mathrm{adamsBashforthWeight}\,3)$. -/
theorem ab3_mem_stabilityRegion_pure_imag {y : ℝ} (hy : |y| < 12 * Real.sqrt 11 / 55) :
    Complex.I * (y : ℂ) ∈ multistepStabilityRegion 3 (adamsBashforthWeight 3) := by
  rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide), ab3_charpoly_eq]
  rcases eq_or_ne y 0 with rfl | hy0
  · intro ζ hζ
    have hζ' : ζ ^ 2 * (ζ - 1) = 0 := by
      simp only [map_add, map_mul, map_pow, map_neg, map_one, aeval_X, aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply] at hζ
      rw [show Complex.I * ((0 : ℝ) : ℂ) = 0 by simp] at hζ
      linear_combination hζ
    rcases mul_eq_zero.mp hζ' with h0 | h1
    · obtain rfl : ζ = 0 := eq_zero_of_pow_eq_zero h0; exact ⟨by simp, fun h ↦ by simp at h⟩
    · exact ⟨by rw [sub_eq_zero.mp h1]; simp,
        fun _ ↦ by rw [sub_eq_zero.mp h1]; simp [derivative_add]; norm_num⟩
  · let ξ := Complex.I * (y : ℂ)
    let a₂ := -(1 + (23 / 12 : ℂ) * ξ); let a₁ := (4 / 3 : ℂ) * ξ; let a₀ := -(5 / 12 : ℂ) * ξ
    have hy_sq : y ^ 2 < 144 / 275 := by
      have hsq := sq_lt_sq' (by linarith [abs_nonneg y]) hy; rw [sq_abs] at hsq
      have hr : (12 * Real.sqrt 11 / 55) ^ 2 = 144 / 275 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hy4 : 0 < y ^ 4 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring]; exact pow_pos (sq_pos_iff.mpr hy0) 2
    have ha0 : ‖a₀‖ < 1 := by
      have hsq : ‖a₀‖ ^ 2 < 1 := by
        rw [← Complex.normSq_eq_norm_sq]; simp [a₀, ξ, Complex.normSq]; nlinarith
      nlinarith [norm_nonneg a₀]
    have hd_pos : 0 < 1 - ‖a₀‖ ^ 2 := by have := norm_nonneg a₀; nlinarith
    have hc_lt : ‖a₁ - a₀ * star a₂‖ < 1 - ‖a₀‖ ^ 2 := by
      have hsq : ‖a₁ - a₀ * star a₂‖ ^ 2 < (1 - ‖a₀‖ ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        simp [a₂, a₁, a₀, ξ, Complex.normSq]
        nlinarith [show y ^ 4 ≤ 144 / 275 * y ^ 2 by nlinarith [sq_nonneg y]]
      nlinarith [norm_nonneg (a₁ - a₀ * star a₂)]
    have hsc : ‖(1 - ‖a₀‖ ^ 2) * star (a₂ - a₀ * star a₁) -
        star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)‖ <
        (1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2 := by
      have hdiff_pos : 0 < (1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2 := by
        have := norm_nonneg (a₁ - a₀ * star a₂); nlinarith
      have hfac : ((1 - Complex.normSq a₀) ^ 2 - Complex.normSq (a₁ - a₀ * star a₂)) ^ 2 -
          Complex.normSq (((1 - Complex.normSq a₀ : ℝ) : ℂ) * star (a₂ - a₀ * star a₁) -
            star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)) =
          y ^ 4 / 27648 * (144 - 275 * y ^ 2) * (144 - 25 * y ^ 2) := by
        simp [a₂, a₁, a₀, ξ, Complex.normSq]; ring
      have hpos : 0 < y ^ 4 / 27648 * (144 - 275 * y ^ 2) * (144 - 25 * y ^ 2) :=
        mul_pos (mul_pos (div_pos hy4 (by norm_num)) (by linarith)) (by linarith)
      have hdiff_sq : Complex.normSq (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * star (a₂ - a₀ * star a₁) -
          star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)) <
          ((1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq a₀, ← Complex.normSq_eq_norm_sq (a₁ - a₀ * star a₂)]
        linarith
      have hsq : ‖((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * star (a₂ - a₀ * star a₁) -
          star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)‖ ^ 2 <
          ((1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; exact hdiff_sq
      have hlt' : ‖((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * star (a₂ - a₀ * star a₁) -
          star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁)‖ <
          (1 - ‖a₀‖ ^ 2) ^ 2 - ‖a₁ - a₀ * star a₂‖ ^ 2 := by
        nlinarith [norm_nonneg (((1 - ‖a₀‖ ^ 2 : ℝ) : ℂ) * star (a₂ - a₀ * star a₁) -
          star (a₁ - a₀ * star a₂) * (a₂ - a₀ * star a₁))]
      simpa using hlt'
    exact cubic_schur_rouche_helper a₂ a₁ a₀ ha0 hc_lt hsc

/-- Concrete imaginary-axis stability segment for AB-3 covering $|y| \le 7/10$. -/
theorem ab3_mem_stabilityRegion_pure_imag_concrete {y : ℝ} (hy : |y| ≤ 7 / 10) :
    Complex.I * (y : ℂ) ∈ multistepStabilityRegion 3 (adamsBashforthWeight 3) := by
  refine ab3_mem_stabilityRegion_pure_imag (hy.trans_lt ?_)
  have h11 : (7 / 10 : ℝ) ^ 2 < (12 * Real.sqrt 11 / 55) ^ 2 := by
    rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h11

private lemma hasDerivAt_star_0 {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t ↦ star (f t)) (star f') 0 :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf

private lemma hasDerivAt_normSq_0 {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t ↦ Complex.normSq (f t)) (2 * (f 0 * star f').re) 0 := by
  have hm := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hf.mul (hasDerivAt_star_0 hf))
  have heq : (⇑Complex.reCLM ∘ (f * fun t ↦ star (f t))) = fun t ↦ Complex.normSq (f t) := by
    ext t; simp [Complex.mul_conj]
  rw [heq] at hm; refine hm.congr_deriv ?_
  have hs : (f' * star (f 0)).re = (f 0 * star f').re := by
    rw [← Complex.conj_re (f' * star (f 0))]; simp [mul_comm]
  simp [Complex.add_re]; linarith

/-- Open-left-half-plane and imaginary-axis small-step stability for AB-3
($\mathrm{Re}\,\lambda \le 0$). -/
theorem ab3_mem_stabilityRegion_of_re_nonpos {lam : ℂ} (hlam : lam.re ≤ 0) :
    ∃ h_max > 0, ∀ h_t ∈ Set.Ioo (0 : ℝ) h_max,
      (h_t : ℂ) * lam ∈ multistepStabilityRegion 3 (adamsBashforthWeight 3) := by
  rcases eq_or_lt_of_le hlam with h0 | hre
  · by_cases him : lam.im = 0
    · obtain rfl : lam = 0 := Complex.ext h0 him
      exact ⟨1, zero_lt_one, fun _ _ ↦ by
        simpa using ab3_mem_stabilityRegion_pure_imag (y := 0) (by norm_num)⟩
    · refine ⟨(7 / 10) / |lam.im|, div_pos (by norm_num) (abs_pos.mpr him), fun h_t hh ↦ ?_⟩
      have hlam_eq : lam = Complex.I * (lam.im : ℂ) := Complex.ext (by simp [h0]) (by simp)
      rw [show (h_t : ℂ) * lam = Complex.I * ((h_t * lam.im : ℝ) : ℂ) by
        conv_lhs => rw [hlam_eq]
        push_cast; ring]
      exact ab3_mem_stabilityRegion_pure_imag_concrete
        (by rw [abs_mul, abs_of_pos hh.1]; exact ((lt_div_iff₀ (abs_pos.mpr him)).mp hh.2).le)
  · let ξ : ℝ → ℂ := fun t ↦ (t : ℂ) * lam
    let a₂ : ℝ → ℂ := fun t ↦ -(1 + (23 / 12 : ℂ) * ξ t)
    let a₁ : ℝ → ℂ := fun t ↦ (4 / 3 : ℂ) * ξ t
    let a₀ : ℝ → ℂ := fun t ↦ -(5 / 12 : ℂ) * ξ t
    let d_fn : ℝ → ℝ := fun t ↦ 1 - Complex.normSq (a₀ t)
    let b₀ : ℝ → ℂ := fun t ↦ a₂ t - a₀ t * star (a₁ t)
    let c₀ : ℝ → ℂ := fun t ↦ a₁ t - a₀ t * star (a₂ t)
    let w_fn : ℝ → ℂ := fun t ↦ (d_fn t : ℂ) * star (b₀ t) - star (c₀ t) * b₀ t
    let A_fn : ℝ → ℝ := fun t ↦ d_fn t ^ 2 - Complex.normSq (c₀ t)
    let G : ℝ → ℝ := fun t ↦ A_fn t ^ 2 - Complex.normSq (w_fn t)
    have hξ0 : HasDerivAt ξ lam 0 := by
      simpa [ξ] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_id (0 : ℝ))).mul_const lam
    have ha₂0 : HasDerivAt a₂ (-(23 / 12 : ℂ) * lam) 0 := by
      have ha₂_eq : a₂ = fun t ↦ -1 + -(23 / 12 : ℂ) * ξ t := funext fun t ↦ by simp only [a₂]; ring
      rw [ha₂_eq]; exact (hξ0.const_mul (-(23 / 12 : ℂ))).const_add (-1)
    have ha₁0 : HasDerivAt a₁ ((4 / 3 : ℂ) * lam) 0 := hξ0.const_mul _
    have ha₀0 : HasDerivAt a₀ (-(5 / 12 : ℂ) * lam) 0 := hξ0.const_mul _
    have hd0 : HasDerivAt d_fn 0 0 := by
      have hm := (hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_normSq_0 ha₀0)
      have heq : ((fun _ : ℝ ↦ (1 : ℝ)) - fun t ↦ Complex.normSq (a₀ t)) = d_fn := rfl
      rw [heq] at hm; simpa [a₀, ξ] using hm
    have hb₀0 : HasDerivAt b₀ (-(23 / 12 : ℂ) * lam) 0 := by
      have hm := ha₂0.sub (ha₀0.mul (hasDerivAt_star_0 ha₁0))
      have heq : (a₂ - (a₀ * fun t ↦ star (a₁ t))) = b₀ := rfl
      rw [heq] at hm; simpa [a₀, a₁, ξ] using hm
    have hc₀0 : HasDerivAt c₀ ((11 / 12 : ℂ) * lam) 0 := by
      have hm := ha₁0.sub (ha₀0.mul (hasDerivAt_star_0 ha₂0))
      have heq : (a₁ - (a₀ * fun t ↦ star (a₂ t))) = c₀ := rfl
      rw [heq] at hm
      exact hm.congr_deriv (by simp [a₀, a₂, ξ]; ring)
    have hw0 : HasDerivAt w_fn (-star lam) 0 := by
      have hdℂ : HasDerivAt (fun t ↦ (d_fn t : ℂ)) 0 0 :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd0
      have hm := (hdℂ.mul (hasDerivAt_star_0 hb₀0)).sub ((hasDerivAt_star_0 hc₀0).mul hb₀0)
      have heq : ((fun t ↦ (d_fn t : ℂ)) * (fun t ↦ star (b₀ t)) -
          (fun t ↦ star (c₀ t)) * b₀) = w_fn := rfl
      rw [heq] at hm
      exact hm.congr_deriv (by simp [d_fn, b₀, c₀, a₂, a₁, a₀, ξ]; ring)
    have hA0 : HasDerivAt A_fn 0 0 := by
      have hm := ((hasDerivAt_pow 2 (d_fn 0)).comp 0 hd0).sub (hasDerivAt_normSq_0 hc₀0)
      have heq : ((fun x ↦ x ^ 2) ∘ d_fn - fun t ↦ Complex.normSq (c₀ t)) = A_fn := rfl
      rw [heq] at hm; simpa [d_fn, c₀, a₁, a₀, ξ] using hm
    have hG0 : HasDerivAt G (-2 * lam.re) 0 := by
      have hm := ((hasDerivAt_pow 2 (A_fn 0)).comp 0 hA0).sub (hasDerivAt_normSq_0 hw0)
      have heq : ((fun x ↦ x ^ 2) ∘ A_fn - fun t ↦ Complex.normSq (w_fn t)) = G := rfl
      rw [heq] at hm
      refine hm.congr_deriv ?_
      have hw_val : w_fn 0 = -1 := by simp [w_fn, d_fn, b₀, c₀, a₂, a₁, a₀, ξ]
      rw [hw_val]; simp [A_fn, d_fn, c₀, a₁, a₀, ξ]
    have hG_at_0 : G 0 = 0 := by simp [G, A_fn, w_fn, d_fn, b₀, c₀, a₂, a₁, a₀, ξ]
    have hslope_pos : 0 < -2 * lam.re := by linarith
    have hev_G : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < G t := by
      filter_upwards [hG0.tendsto_slope_zero_right.eventually (lt_mem_nhds hslope_pos),
        self_mem_nhdsWithin] with t ht_slope ht_pos
      have hpos_div : 0 < t⁻¹ * G t := by simpa [hG_at_0, smul_eq_mul] using ht_slope
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht_pos)).mp hpos_div
    have hcont_A : Continuous A_fn := by
      have hcn : ∀ f : ℝ → ℂ, Continuous f → Continuous (fun t ↦ Complex.normSq (f t)) :=
        fun f hf ↦ by simp only [Complex.normSq_apply]; fun_prop
      dsimp only [A_fn, d_fn, c₀, a₂, a₁, a₀, ξ]
      exact (continuous_const.sub (hcn _ (by fun_prop))).pow 2 |>.sub (hcn _ (by fun_prop))
    have hev_a0 : ∀ᶠ t in nhds (0 : ℝ), (5 / 12 : ℝ) * |t| * ‖lam‖ < 1 :=
      (Continuous.continuousAt (by fun_prop)).eventually (gt_mem_nhds (by simp))
    have hev_A : ∀ᶠ t in nhds (0 : ℝ), 0 < A_fn t :=
      hcont_A.continuousAt.eventually (lt_mem_nhds (by simp [A_fn, d_fn, c₀, a₁, a₀, ξ]))
    have hev_all : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < G t ∧ (5 / 12 : ℝ) * |t| * ‖lam‖ < 1 ∧ 0 < A_fn t :=
      hev_G.and ((hev_a0.and hev_A).filter_mono nhdsWithin_le_nhds)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_all
    obtain ⟨δ, hδ_pos, hδ⟩ := hev_all
    refine ⟨δ, hδ_pos, fun h_t hh ↦ ?_⟩
    obtain ⟨hG_pos, ha0_lt, hA_pos⟩ :=
      hδ (by simpa [Real.dist_eq, abs_of_pos hh.1] using hh.2) hh.1
    rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab3_charpoly_eq]
    have h_a0 : ‖a₀ h_t‖ < 1 := by
      simpa [a₀, ξ, norm_mul, norm_neg, Complex.norm_div, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, mul_assoc] using ha0_lt
    have hd_pos' : 0 < 1 - ‖a₀ h_t‖ ^ 2 := by have := norm_nonneg (a₀ h_t); nlinarith
    have hd_eq : (1 - ‖a₀ h_t‖ ^ 2 : ℝ) = d_fn h_t := by
      dsimp only [d_fn]; rw [← Complex.normSq_eq_norm_sq]
    have hA_eq : A_fn h_t = (1 - ‖a₀ h_t‖ ^ 2) ^ 2 - ‖c₀ h_t‖ ^ 2 := by
      dsimp only [A_fn]; rw [← hd_eq, Complex.normSq_eq_norm_sq (c₀ h_t)]
    have hc_lt : ‖c₀ h_t‖ < 1 - ‖a₀ h_t‖ ^ 2 := by
      rw [hA_eq] at hA_pos; nlinarith [norm_nonneg (c₀ h_t)]
    have hsc : ‖(1 - ‖a₀ h_t‖ ^ 2) * star (b₀ h_t) - star (c₀ h_t) * b₀ h_t‖ <
        (1 - ‖a₀ h_t‖ ^ 2) ^ 2 - ‖c₀ h_t‖ ^ 2 := by
      have hsq : ‖w_fn h_t‖ ^ 2 < (A_fn h_t) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq]; exact sub_pos.mp hG_pos
      have hw_eq : ((1 - ‖a₀ h_t‖ ^ 2 : ℝ) : ℂ) * star (b₀ h_t) - star (c₀ h_t) * b₀ h_t =
          w_fn h_t := by dsimp only [w_fn]; rw [← hd_eq]
      have hlt' : ‖((1 - ‖a₀ h_t‖ ^ 2 : ℝ) : ℂ) * star (b₀ h_t) - star (c₀ h_t) * b₀ h_t‖ <
          (1 - ‖a₀ h_t‖ ^ 2) ^ 2 - ‖c₀ h_t‖ ^ 2 := by
        rw [hw_eq, ← hA_eq]; nlinarith [norm_nonneg (w_fn h_t)]
      simpa using hlt'
    exact cubic_schur_rouche_helper (a₂ h_t) (a₁ h_t) (a₀ h_t) h_a0 hc_lt hsc

/-- Critical AB-3 step size $h_{t,N,\nu,3} > 0$ for any finite family with
$\mathrm{Re}\,\lambda_k \le 0$. -/
theorem ab3_admissibleStepSet_critical_pos {ι : Type*} [Finite ι] (lam : ι → ℂ)
    (hlam : ∀ k : ι, (lam k).re ≤ 0) (hne : ∃ k : ι, lam k ≠ 0) :
    let S := abAdmissibleStepSet 3 (adamsBashforthWeight 3) lam
    (∃ h_max > 0, Set.Ioo 0 h_max ⊆ S) ∧ BddAbove S ∧ 0 < sSup S := by
  classical
  let := Fintype.ofFinite ι; intro S
  choose hk hk_pos hk_mem using fun k : ι ↦ ab3_mem_stabilityRegion_of_re_nonpos (hlam k)
  obtain ⟨k₀, hk₀_ne⟩ := hne
  let h_max : ℝ := Finset.univ.inf' ⟨k₀, Finset.mem_univ k₀⟩ hk
  have hh_max : 0 < h_max := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hk_pos k
  have hsub : Set.Ioo 0 h_max ⊆ S := fun h_t hh ↦ ⟨hh.1, fun k ↦
    hk_mem k h_t ⟨hh.1, hh.2.trans_le (Finset.inf'_le hk (Finset.mem_univ k))⟩⟩
  have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have hm_prod_le_one : ∀ m : Multiset ℝ, (∀ r ∈ m, 0 ≤ r ∧ r ≤ 1) → m.prod ≤ 1 := fun m hm ↦ by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha := hm a (Multiset.mem_cons_self a s)
      have hs := ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr)
      have hprod0 : 0 ≤ s.prod := Multiset.prod_nonneg
        fun r hr ↦ (hm r (Multiset.mem_cons_of_mem hr)).1
      rw [Multiset.prod_cons]
      exact (mul_le_mul_of_nonneg_right ha.2 hprod0).trans (by linarith)
  have hbdd : BddAbove S := ⟨12 / (5 * ‖lam k₀‖), fun h_t hh ↦ by
    have hstab := hh.2 k₀
    rw [mem_multistepStabilityRegion_iff_satisfiesDahlquistRootCondition (by decide),
      ab3_charpoly_eq] at hstab
    let P := X ^ 3 + C (-(1 + (23 / 12 : ℂ) * ((h_t : ℂ) * lam k₀))) * X ^ 2 +
      C ((4 / 3 : ℂ) * ((h_t : ℂ) * lam k₀)) * X + C (-(5 / 12 : ℂ) * ((h_t : ℂ) * lam k₀))
    have hmon : P.Monic := by
      dsimp only [P]; rw [add_assoc, add_assoc]
      refine (monic_X_pow 3).add_of_left ?_; compute_degree!
    have hprod := (IsAlgClosed.splits P).eq_prod_roots_of_monic hmon
    have hconst : -(5 / 12 : ℂ) * ((h_t : ℂ) * lam k₀) =
        (-1 : ℂ) ^ P.roots.card * P.roots.prod := by
      have h0 := congrArg (fun Q : ℂ[X] ↦ Q.coeff 0) hprod
      have hcp0 : P.coeff 0 = -(5 / 12 : ℂ) * ((h_t : ℂ) * lam k₀) := by
        dsimp [P]; simp [coeff_X_pow, coeff_C]
      rw [hcp0] at h0
      have hprod_eval : ((P.roots.map fun a ↦ X - C a).prod).eval 0 =
          (-1 : ℂ) ^ P.roots.card * P.roots.prod := by
        rw [eval_multiset_prod, Multiset.map_map]; simp [Multiset.prod_map_neg]
      rwa [← coeff_zero_eq_eval_zero, h0.symm] at hprod_eval
    have hle1 : ‖-(5 / 12 : ℂ) * ((h_t : ℂ) * lam k₀)‖ ≤ 1 := by
      rw [hconst, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_prod]
      refine hm_prod_le_one _ fun r hr ↦ ?_
      obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hr
      exact ⟨norm_nonneg ζ,
        (hstab ζ (by simpa [P, IsRoot] using Polynomial.isRoot_of_mem_roots hζ)).1⟩
    rw [norm_mul, norm_neg, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh.1] at hle1
    exact (le_div_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hk₀_ne))).mpr (by linarith)⟩
  exact ⟨⟨h_max, hh_max, hsub⟩, hbdd,
    lt_of_lt_of_le (half_pos hh_max) (le_csSup hbdd (hsub ⟨half_pos hh_max, half_lt_self hh_max⟩))⟩

end AB2AndAB3

end Papers.arxiv_2503_19036
