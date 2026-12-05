/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Ege Özkan, "Expected values for SUSY hierarchies of Jaynes-Cummings Hamiltonians",
   arXiv:2512.12647 (v3), https://arxiv.org/abs/2512.12647v3, DOI:
   https://doi.org/10.1088/1402-4896/ae6e2c. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12647.TimeEvolution
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Atomic Inversion, Coherent Revival, and Classical Times for SUSY Jaynes-Cummings Partners

Formalization under standard Lean axioms of Section 3 and Section 3.1 of `arXiv:2512.12647v3`
(`26_JCarxiv_revised2.tex`), deriving the explicit
Fock-state evolution spinor, generalized Rabi frequency, Fock and coherent atomic inversions,
classical and revival times, consecutive-partner comparison bounds, and Figures 3--6 parameters.

## Main declarations

* `fockEvolution_eq_explicit`, `fockEvolution_resonant`: explicit $\Psi_n(t)$ and resonance.
* `rabiFreq`, `rabiFreq_eq_eigval_diff`: generalized Rabi frequency $\Omega(n, \delta)$.
* `atomicInversion`, `atomicInversionFock`, `atomicInversionFock_eq_explicit`,
  `atomicInversionFock_degenerate`, `atomicInversionFock_resonant`: Fock atomic inversion $W_n$.
* `atomicInversionCoherent`, `hasSum_atomicInversionCoherent_terms`,
  `hasSum_atomicInversionCoherent`: coherent atomic inversion series $W_\alpha(t, k, \delta)$.
* `classicalTime`, `revivalTime`, `revivalTimeDiff`, `revivalTimeDiff_sub_classicalTime_le`,
  `figs_three_to_six_params_nonempty`: revival/classical times, bound, and Fig. 3--6 parameters.

## Source correspondence

Corresponds to `26_JCarxiv_revised2.tex`:
Eqs. (3.4)--(3.8),
Eq. (3.12), Eqs. (3.13)--(3.15), and Figures 3--6.

## Formalization notes

* Eq. (3.5) (`\label{phittr}`, `26_JCarxiv_revised2.tex:376-383`,
  `arXiv:2512.12647v3`) requires $\lambda \ge 0$ (`fockEvolution_resonant`), while the
  unrestricted identity for arbitrary $\lambda \in \mathbb{R}$ (`fockEvolution_resonant_real`)
  has second component $-i \sin(\lambda \sqrt{n + 1}\, t)\,\psi_{n+1}$, witnessed at
  $\lambda = -1, n = 0, t = \pi/2$ by `fockEvolution_resonant_sign_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_12647

open Complex Filter Set Submodule SymmetricFock PaperLib.SymmetricFock TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

/-! ### 1. Explicit Fock-State Evolution Spinor -/

private lemma rabiRad_sq_add {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (n : ℕ) :
    (Real.sqrt (δ ^ 2 + k * lam ^ 2)) ^ 2 + ((n : ℝ) + 1) * lam ^ 2 =
      δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := by
  rw [Real.sq_sqrt hcond]; ring

private lemma complex_exp_mul_I_real (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]

private lemma complex_exp_neg_mul_I_real (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) - Complex.I * ((Real.sin θ : ℝ) : ℂ) := by
  rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- Explicit time-dependent spinor for the evolved excited $n$-photon state $\Psi_n(t)$ under
$H_{\mathrm{JC}}^{(k)}(\delta, \lambda)$. -/
theorem fockEvolution_eq_explicit (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) (t : ℝ) :
    fockEvolution k δ lam hcond n t =
      Complex.exp (-Complex.I * (((n : ℝ) + 1 + k : ℝ) : ℂ) * (t : ℂ)) •
        jcMk
          ((((Real.cos (t * Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)) : ℝ) : ℂ) -
              Complex.I *
                ((Real.sqrt (δ ^ 2 + k * lam ^ 2) /
                    Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) : ℝ) : ℂ) *
                ((Real.sin (t * Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)) : ℝ) : ℂ)) •
            fockState n)
          ((-Complex.I *
              ((lam * Real.sqrt ((n : ℝ) + 1) /
                  Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) : ℝ) : ℂ) *
              ((Real.sin (t * Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)) : ℝ) : ℂ)) •
            fockState (n + 1)) := by
  set Δ := Real.sqrt (δ ^ 2 + k * lam ^ 2)
  set R := Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)
  set c := dressedCos Δ lam n
  set s := dressedSin Δ lam n
  set E := Complex.exp (-Complex.I * (((n : ℝ) + 1 + k : ℝ) : ℂ) * (t : ℂ))
  have hrad := rabiRad_sq_add hcond n
  have hEp : Complex.exp (-Complex.I * (t : ℂ) *
      (partnerEigval k δ lam (some (n, true)) : ℂ)) =
      E * Complex.exp (-Complex.I * ((t * R : ℝ) : ℂ)) := by
    rw [partnerEigval_some_true hcond, ← Complex.exp_add]; congr 1; push_cast; ring
  have hEm : Complex.exp (-Complex.I * (t : ℂ) *
      (partnerEigval k δ lam (some (n, false)) : ℂ)) =
      E * Complex.exp (Complex.I * ((t * R : ℝ) : ℂ)) := by
    rw [partnerEigval_some_false hcond, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [fockEvolution_eq_dressed, coe_partnerBasis, coe_partnerBasis, dressedVec_some_true,
    dressedVec_some_false, hEp, hEm, jcMk_smul, jcMk_smul, jcMk_add, jcMk_smul]
  congr 1
  · simp only [smul_smul, ← add_smul]; congr 1
    rw [complex_exp_neg_mul_I_real, complex_exp_mul_I_real]
    have hnorm : c ^ 2 + s ^ 2 = 1 := dressedCos_sq_add_dressedSin_sq Δ lam n
    have hsumC : (c : ℂ) * c + (s : ℂ) * s = 1 := by norm_cast; linear_combination hnorm
    by_cases hR0 : δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 = 0
    · simp only [show R = 0 by simp [R, hR0], mul_zero, Real.cos_zero, Real.sin_zero,
        Complex.ofReal_one, Complex.ofReal_zero]
      linear_combination E * hsumC
    · have hR' : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 ≠ 0 := by rw [hrad]; exact hR0
      have hdiff := dressedCos_sq_sub_dressedSin_sq hR'
      rw [hrad] at hdiff
      have hdiffC : (c : ℂ) * c - (s : ℂ) * s = ((Δ / R : ℝ) : ℂ) := by
        norm_cast; linear_combination hdiff
      linear_combination E * (((Real.cos (t * R) : ℝ) : ℂ) * hsumC -
        Complex.I * ((Real.sin (t * R) : ℝ) : ℂ) * hdiffC)
  · simp only [smul_smul, ← add_smul]; congr 1
    rw [complex_exp_neg_mul_I_real, complex_exp_mul_I_real]
    by_cases hR0 : δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 = 0
    · simp [show R = 0 by simp [R, hR0]]; ring
    · have hR' : Δ ^ 2 + ((n : ℝ) + 1) * lam ^ 2 ≠ 0 := by rw [hrad]; exact hR0
      have hprod := two_mul_dressedCos_mul_dressedSin hR'
      rw [hrad] at hprod
      have hprodC : 2 * (c : ℂ) * s = ((lam * Real.sqrt ((n : ℝ) + 1) / R : ℝ) : ℂ) := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hprod]
      linear_combination -Complex.I * E * ((Real.sin (t * R) : ℝ) : ℂ) * hprodC

/-- Resonant specialization ($k = 0$, $\delta = 0$) of the Fock-state evolution spinor for
arbitrary real coupling $\lambda \in \mathbb{R}$. -/
theorem fockEvolution_resonant_real (lam : ℝ) (n : ℕ) (t : ℝ) :
    fockEvolution 0 0 lam (by simp) n t =
      Complex.exp (-Complex.I * (((n : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ)) •
        jcMk
          (((Real.cos (lam * Real.sqrt ((n : ℝ) + 1) * t) : ℝ) : ℂ) • fockState n)
          ((-Complex.I * ((Real.sin (lam * Real.sqrt ((n : ℝ) + 1) * t) : ℝ) : ℂ)) •
            fockState (n + 1)) := by
  rw [fockEvolution_eq_explicit]
  simp only [Int.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.sqrt_zero, zero_div, Complex.ofReal_zero, mul_zero, sub_zero]
  rcases lt_trichotomy lam 0 with hlam_neg | rfl | hlam_pos
  · have hsqn : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt : Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = Real.sqrt ((n : ℝ) + 1) * (-lam) := by
      rw [Real.sqrt_mul (by positivity), ← neg_sq lam, Real.sqrt_sq (neg_pos.mpr hlam_neg).le]
    have hratio : lam * Real.sqrt ((n : ℝ) + 1) / Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = -1 := by
      rw [hsqrt]
      field_simp [hlam_neg.ne, hsqn.ne']
    rw [hratio, Complex.ofReal_neg, Complex.ofReal_one, hsqrt,
      show t * (Real.sqrt ((n : ℝ) + 1) * -lam) = -(lam * Real.sqrt ((n : ℝ) + 1) * t) by ring,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    congr 1
    apply jcHilbert_ext <;> simp only [jcMk_fst, jcMk_snd]
    congr 1
    ring
  · simp
  · have hsqn : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt : Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = Real.sqrt ((n : ℝ) + 1) * lam := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam_pos.le]
    have hratio : lam * Real.sqrt ((n : ℝ) + 1) / Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = 1 := by
      rw [hsqrt]
      field_simp [hlam_pos.ne', hsqn.ne']
    rw [hratio, Complex.ofReal_one, mul_one, hsqrt,
      show t * (Real.sqrt ((n : ℝ) + 1) * lam) = lam * Real.sqrt ((n : ℝ) + 1) * t by ring]

/-- Resonant specialization ($k = 0$, $\delta = 0$, $\lambda \ge 0$) of the Fock-state evolution
spinor. -/
theorem fockEvolution_resonant {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (t : ℝ) :
    fockEvolution 0 0 lam (by simp) n t =
      Complex.exp (-Complex.I * (((n : ℝ) + 1 : ℝ) : ℂ) * (t : ℂ)) •
        jcMk
          (((Real.cos (t * Real.sqrt (((n : ℝ) + 1) * lam ^ 2)) : ℝ) : ℂ) • fockState n)
          ((-Complex.I * ((Real.sin (t * Real.sqrt (((n : ℝ) + 1) * lam ^ 2)) : ℝ) : ℂ)) •
            fockState (n + 1)) := by
  rw [fockEvolution_eq_explicit]
  simp only [Int.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.sqrt_zero, zero_div, Complex.ofReal_zero, mul_zero, sub_zero]
  by_cases hlam0 : lam = 0
  · subst hlam0; simp
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
    have hsqn : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt : Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = Real.sqrt ((n : ℝ) + 1) * lam := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlam]
    have hratio : lam * Real.sqrt ((n : ℝ) + 1) / Real.sqrt (((n : ℝ) + 1) * lam ^ 2) = 1 := by
      rw [hsqrt]; field_simp [hlam_pos.ne', hsqn.ne']
    rw [hratio, Complex.ofReal_one, mul_one]

/-- Counterexample at $\lambda = -1$, $n = 0$, $t = \pi / 2$ showing the
$\sqrt{\lambda^2 (n + 1)}$ resonant sign form differs from `fockEvolution_resonant_real`. -/
theorem fockEvolution_resonant_sign_counterexample :
    fockEvolution 0 0 (-1) (by simp) 0 (Real.pi / 2) ≠
      Complex.exp (-Complex.I * (((0 : ℝ) + 1 : ℝ) : ℂ) * (Real.pi / 2 : ℂ)) •
        jcMk
          (((Real.cos ((Real.pi / 2) * Real.sqrt (((0 : ℝ) + 1) * (-1) ^ 2)) : ℝ) : ℂ) •
            fockState 0)
          ((-Complex.I *
              ((Real.sin ((Real.pi / 2) * Real.sqrt (((0 : ℝ) + 1) * (-1) ^ 2)) : ℝ) : ℂ)) •
            fockState 1) := by
  rw [fockEvolution_resonant_real]
  intro h
  have h1 := congr_arg
    (fun ψ : JCHilbert ↦
      (Complex.exp (-Complex.I * (((0 : ℝ) + 1 : ℝ) : ℂ) * (Real.pi / 2 : ℂ)))⁻¹ • ψ) h
  have h1' :
      jcMk
        (((Real.cos (-1 * Real.sqrt ((0 : ℝ) + 1) * (Real.pi / 2)) : ℝ) : ℂ) • fockState 0)
        ((-Complex.I * ((Real.sin (-1 * Real.sqrt ((0 : ℝ) + 1) * (Real.pi / 2)) : ℝ) : ℂ)) •
          fockState 1) =
      jcMk
        (((Real.cos ((Real.pi / 2) * Real.sqrt (((0 : ℝ) + 1) * (-1) ^ 2)) : ℝ) : ℂ) •
          fockState 0)
        ((-Complex.I *
            ((Real.sin ((Real.pi / 2) * Real.sqrt (((0 : ℝ) + 1) * (-1) ^ 2)) : ℝ) : ℂ)) •
          fockState 1) := by
    simpa [smul_smul, Complex.exp_ne_zero] using h1
  have h2 := congr_arg (fun ψ : JCHilbert ↦ ⟪jcMk 0 (fockState 1), ψ⟫_ℂ) h1'
  have hneg1 : ((-1 : ℝ) ^ 2) = 1 := by norm_num
  simp only [zero_add, hneg1, Real.sqrt_one, mul_one, neg_mul, one_mul, Real.cos_neg,
    Real.cos_pi_div_two, Complex.ofReal_zero, zero_smul, Real.sin_neg, Real.sin_pi_div_two,
    Complex.ofReal_neg, Complex.ofReal_one, mul_neg, neg_neg, inner_jcMk, inner_zero_left,
    inner_smul_right, inner_fockState, ↓reduceIte, zero_add] at h2
  have hI : (2 : ℂ) * Complex.I = 0 := by linear_combination h2
  exact Complex.I_ne_zero (by simp at hI)

/-! ### 2. Generalized Rabi Frequency and Fock Atomic Inversion -/

/-- Generalized Rabi frequency $\Omega(n, \delta) = 2\sqrt{\delta^2 + (n + k + 1)\lambda^2}$. -/
def rabiFreq (k : ℤ) (δ lam : ℝ) (n : ℕ) : ℝ :=
  2 * Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)

theorem rabiFreq_def (k : ℤ) (δ lam : ℝ) (n : ℕ) :
    rabiFreq k δ lam n = 2 * Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) := by rfl

/-- The generalized Rabi frequency equals the dressed-doublet level splitting. -/
theorem rabiFreq_eq_eigval_diff {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) :
    partnerEigval k δ lam (some (n, true)) - partnerEigval k δ lam (some (n, false)) =
      rabiFreq k δ lam n := by
  rw [partnerEigval_some_true hcond, partnerEigval_some_false hcond, rabiFreq_def]; ring

/-- Atomic inversion expectation value $W(\psi) = \langle \psi, \sigma_3 \psi \rangle$. -/
def atomicInversion (ψ : JCHilbert) : ℝ := (⟪ψ, sigmaZ ψ⟫_ℂ).re

theorem atomicInversion_def (ψ : JCHilbert) :
    atomicInversion ψ = (⟪ψ, sigmaZ ψ⟫_ℂ).re := by rfl

/-- Hermiticity of `sigmaZ` implies $\langle \psi, \sigma_3 \psi \rangle$ is real. -/
theorem inner_sigmaZ_eq_ofReal (ψ : JCHilbert) :
    ⟪ψ, sigmaZ ψ⟫_ℂ = (atomicInversion ψ : ℂ) := by
  have hsym : ⟪sigmaZ ψ, ψ⟫_ℂ = ⟪ψ, sigmaZ ψ⟫_ℂ :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_sigmaZ) ψ ψ
  exact (Complex.conj_eq_iff_re.mp (by rw [inner_conj_symm, hsym])).symm

/-- Explicit form of `atomicInversion` on spinor pairs: $W(u, v) = \|u\|^2 - \|v\|^2$. -/
@[simp] theorem atomicInversion_jcMk (u v : SymFock ℂ) :
    atomicInversion (jcMk u v) = ‖u‖ ^ 2 - ‖v‖ ^ 2 := by
  rw [atomicInversion_def, sigmaZ_apply, inner_jcMk, inner_neg_right, Complex.add_re,
    Complex.neg_re, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    RCLike.re_to_complex, RCLike.re_to_complex]
  ring

private lemma atomicInversion_smul (c : ℂ) (ψ : JCHilbert) :
    atomicInversion (c • ψ) = ‖c‖ ^ 2 * atomicInversion ψ := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  change atomicInversion (c • jcMk u v) = ‖c‖ ^ 2 * atomicInversion (jcMk u v)
  rw [jcMk_smul, atomicInversion_jcMk, atomicInversion_jcMk, norm_smul, norm_smul, mul_pow,
    mul_pow]
  ring

private lemma abs_atomicInversion_le_norm_sq (ψ : JCHilbert) :
    |atomicInversion ψ| ≤ ‖ψ‖ ^ 2 := by
  obtain ⟨⟨u, v⟩⟩ := ψ
  change |atomicInversion (jcMk u v)| ≤ ‖jcMk u v‖ ^ 2
  rw [atomicInversion_jcMk, norm_sq_jcMk, abs_le]
  constructor <;> linarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]

/-- Atomic inversion $W_n(t, k, \delta) = \langle \Psi_n(t), \sigma_3 \Psi_n(t) \rangle$. -/
def atomicInversionFock (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) (t : ℝ) : ℝ :=
  atomicInversion (fockEvolution k δ lam hcond n t)

theorem atomicInversionFock_def (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (n : ℕ) (t : ℝ) :
    atomicInversionFock k δ lam hcond n t =
      atomicInversion (fockEvolution k δ lam hcond n t) := by rfl

/-- Physical bound $|W_n(t, k, \delta)| \le 1$. -/
theorem abs_atomicInversionFock_le_one (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (n : ℕ) (t : ℝ) :
    |atomicInversionFock k δ lam hcond n t| ≤ 1 := by
  rw [atomicInversionFock_def]
  exact (abs_atomicInversion_le_norm_sq _).trans_eq (by rw [norm_fockEvolution, one_pow])

private lemma norm_exp_neg_I_mul_real (a : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) = ((-a : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_sq_real_sub_I_real (x y : ℝ) :
    ‖(x : ℂ) - Complex.I * (y : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]; ring

/-- Explicit closed-form formula for the Fock-state atomic inversion $W_n(t, k, \delta)$ when
$\delta^2 + (n + 1 + k)\lambda^2 \ne 0$. -/
theorem atomicInversionFock_eq_explicit {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    {n : ℕ} (hne : δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 ≠ 0) (t : ℝ) :
    atomicInversionFock k δ lam hcond n t =
      (δ ^ 2 + k * lam ^ 2 + lam ^ 2 * ((n : ℝ) + 1) * Real.cos (rabiFreq k δ lam n * t)) /
        (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) := by
  set Δ := Real.sqrt (δ ^ 2 + k * lam ^ 2)
  set R := Real.sqrt (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2)
  have hrad_pos : 0 < δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 :=
    lt_of_le_of_ne (by rw [← rabiRad_sq_add hcond n]; positivity) (Ne.symm hne)
  have hR2 : R ^ 2 = δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 := Real.sq_sqrt hrad_pos.le
  have hΔ2 : Δ ^ 2 = δ ^ 2 + k * lam ^ 2 := Real.sq_sqrt hcond
  have hsqn : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  rw [atomicInversionFock_def, fockEvolution_eq_explicit, atomicInversion_smul]
  have hE : ‖Complex.exp (-Complex.I * (((n : ℝ) + 1 + k : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_exp_neg_I_mul_real _
  rw [hE, one_pow, one_mul, atomicInversion_jcMk, norm_smul, norm_smul, norm_fockState,
    norm_fockState, mul_one, mul_one]
  have h1 : (((Real.cos (t * R) : ℝ) : ℂ) -
        Complex.I * ((Δ / R : ℝ) : ℂ) * ((Real.sin (t * R) : ℝ) : ℂ)) =
      ((Real.cos (t * R) : ℝ) : ℂ) - Complex.I * (((Δ / R) * Real.sin (t * R) : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : ‖-Complex.I * ((lam * Real.sqrt ((n : ℝ) + 1) / R : ℝ) : ℂ) *
        ((Real.sin (t * R) : ℝ) : ℂ)‖ ^ 2 =
      ((lam * Real.sqrt ((n : ℝ) + 1) / R) * Real.sin (t * R)) ^ 2 := by
    rw [mul_assoc, norm_mul, norm_neg, Complex.norm_I, one_mul, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1, norm_sq_real_sub_I_real, h2,
    show Real.cos (rabiFreq k δ lam n * t) = Real.cos (t * R) ^ 2 - Real.sin (t * R) ^ 2 by
      rw [show rabiFreq k δ lam n * t = 2 * (t * R) by rw [rabiFreq_def]; ring,
        Real.cos_two_mul'],
    show δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 = R ^ 2 from hR2.symm]
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  field_simp [hR_ne]
  have htrig : Real.cos (t * R) ^ 2 + Real.sin (t * R) ^ 2 = 1 := Real.cos_sq_add_sin_sq (t * R)
  rw [hR2, hΔ2, hsqn]
  calc (δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2) * Real.cos (t * R) ^ 2 +
        (δ ^ 2 + k * lam ^ 2) * Real.sin (t * R) ^ 2 -
        Real.sin (t * R) ^ 2 * lam ^ 2 * ((n : ℝ) + 1)
      = (δ ^ 2 + k * lam ^ 2) * (Real.cos (t * R) ^ 2 + Real.sin (t * R) ^ 2) +
          lam ^ 2 * ((n : ℝ) + 1) * (Real.cos (t * R) ^ 2 - Real.sin (t * R) ^ 2) := by ring
    _ = _ := by rw [htrig, mul_one]; ring

/-- Degenerate limit: when $\delta^2 + (n + 1 + k)\lambda^2 = 0$, the inversion stays $1$. -/
theorem atomicInversionFock_degenerate {k : ℤ} {δ lam : ℝ} (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    {n : ℕ} (hdeg : δ ^ 2 + ((n : ℝ) + 1 + k) * lam ^ 2 = 0) (t : ℝ) :
    atomicInversionFock k δ lam hcond n t = 1 := by
  rw [atomicInversionFock_def, fockEvolution_eq_explicit]
  simp only [hdeg, Real.sqrt_zero, mul_zero, Real.cos_zero, Real.sin_zero, Complex.ofReal_zero,
    mul_zero, sub_zero, Complex.ofReal_one, one_smul, zero_smul]
  rw [atomicInversion_smul]
  have hE : ‖Complex.exp (-Complex.I * (((n : ℝ) + 1 + k : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    rw [mul_assoc, ← Complex.ofReal_mul]; exact norm_exp_neg_I_mul_real _
  rw [hE, one_pow, one_mul, atomicInversion_jcMk, norm_fockState, norm_zero]; norm_num

/-- Resonant specialization ($k = 0$, $\delta = 0$) of the Fock atomic inversion for all
$\lambda \in \mathbb{R}$. -/
theorem atomicInversionFock_resonant (lam : ℝ) (n : ℕ) (t : ℝ) :
    atomicInversionFock 0 0 lam (by simp) n t = Real.cos (rabiFreq 0 0 lam n * t) := by
  by_cases h0 : (0 : ℝ) ^ 2 + ((n : ℝ) + 1 + ((0 : ℤ) : ℝ)) * lam ^ 2 = 0
  · rw [atomicInversionFock_degenerate (by simp) h0, rabiFreq_def]
    simp only [Int.cast_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add,
      add_zero] at h0 ⊢
    rw [h0, Real.sqrt_zero, mul_zero, zero_mul, Real.cos_zero]
  · rw [atomicInversionFock_eq_explicit (by simp) h0]
    simp only [Int.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at h0 ⊢
    have hlam : lam ≠ 0 := by intro h; simp [h] at h0
    field_simp [h0, hlam]

/-- Initial Fock-state atomic inversion $W_n(0, k, \delta) = 1$. -/
@[simp] theorem atomicInversionFock_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (n : ℕ) :
    atomicInversionFock k δ lam hcond n 0 = 1 := by
  rw [atomicInversionFock_def, fockEvolution_zero, ketExcited_def, atomicInversion_jcMk,
    norm_fockState, norm_zero]
  norm_num

/-! ### 3. Coherent-State Atomic Inversion Series -/

/-- Atomic inversion $W_\alpha(t, k, \delta) = \langle \Psi_\alpha(t), \sigma_3 \Psi_\alpha(t)
\rangle$ for a Glauber coherent initial state. -/
def atomicInversionCoherent (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (α : ℂ) (t : ℝ) : ℝ :=
  atomicInversion (coherentEvolution k δ lam hcond α t)

theorem atomicInversionCoherent_def (k : ℤ) (δ lam : ℝ) (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2)
    (α : ℂ) (t : ℝ) :
    atomicInversionCoherent k δ lam hcond α t =
      atomicInversion (coherentEvolution k δ lam hcond α t) := by rfl

/-- Physical bound $|W_\alpha(t, k, \delta)| \le 1$. -/
theorem abs_atomicInversionCoherent_le_one (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    |atomicInversionCoherent k δ lam hcond α t| ≤ 1 := by
  rw [atomicInversionCoherent_def]
  exact (abs_atomicInversion_le_norm_sq _).trans_eq (by rw [norm_coherentEvolution, one_pow])

private lemma inner_sum_fockEvolution_sigmaZ (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) (s : Finset ℕ) :
    atomicInversion (∑ m ∈ s, coherentCoeff α m • fockEvolution k δ lam hcond m t) =
      ∑ m ∈ s, ‖coherentCoeff α m‖ ^ 2 * atomicInversionFock k δ lam hcond m t := by
  let ψ : ℕ → JCHilbert := fun m ↦ fockEvolution k δ lam hcond m t
  let c : ℕ → ℂ := coherentCoeff α
  rw [atomicInversion_def, map_sum, sum_inner]
  have hdiag : ∀ m ∈ s,
      ⟪c m • ψ m, ∑ n ∈ s, sigmaZ (c n • ψ n)⟫_ℂ =
        ((‖c m‖ ^ 2 * atomicInversionFock k δ lam hcond m t : ℝ) : ℂ) := by
    intro m hm
    rw [inner_sum, Finset.sum_eq_single m]
    · rw [map_smul, inner_smul_left, inner_smul_right, inner_sigmaZ_eq_ofReal (ψ m),
        ← mul_assoc, Complex.conj_mul']
      push_cast; rfl
    · intro n _ hnm
      rw [map_smul, inner_smul_left, inner_smul_right,
        inner_fockEvolution_sigmaZ_eq_zero_of_ne k δ lam hcond hnm.symm t, mul_zero, mul_zero]
    · intro hnot; exact (hnot hm).elim
  rw [Finset.sum_congr rfl hdiag, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Unconditional Fock-weight series $W_\alpha(t, k, \delta) = \sum_{m=0}^\infty |C_m(\alpha)|^2
W_m(t, k, \delta)$. -/
theorem hasSum_atomicInversionCoherent_terms (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) (t : ℝ) :
    HasSum (fun m : ℕ ↦ ‖coherentCoeff α m‖ ^ 2 * atomicInversionFock k δ lam hcond m t)
      (atomicInversionCoherent k δ lam hcond α t) := by
  have hcont : Continuous (fun φ : JCHilbert ↦ atomicInversion φ) :=
    Complex.continuous_re.comp (continuous_id.inner sigmaZ.continuous)
  have hlim : Tendsto
      (fun s : Finset ℕ ↦
        atomicInversion (∑ m ∈ s, coherentCoeff α m • fockEvolution k δ lam hcond m t))
      atTop (𝓝 (atomicInversionCoherent k δ lam hcond α t)) :=
    (hcont.tendsto _).comp (hasSum_coherentEvolution k δ lam hcond α t)
  exact hlim.congr fun s ↦ inner_sum_fockEvolution_sigmaZ k δ lam hcond α t s

/-- Explicit coherent-state atomic inversion series when $(\delta, \lambda) \ne (0, 0)$. -/
theorem hasSum_atomicInversionCoherent {k : ℤ} {δ lam : ℝ}
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (hne : δ ≠ 0 ∨ lam ≠ 0) (α : ℂ) (t : ℝ) :
    HasSum
      (fun m : ℕ ↦ ‖coherentCoeff α m‖ ^ 2 *
        ((δ ^ 2 + k * lam ^ 2 + lam ^ 2 * ((m : ℝ) + 1) * Real.cos (rabiFreq k δ lam m * t)) /
          (δ ^ 2 + ((m : ℝ) + 1 + k) * lam ^ 2)))
      (atomicInversionCoherent k δ lam hcond α t) := by
  refine (hasSum_atomicInversionCoherent_terms k δ lam hcond α t).congr_fun fun m ↦ ?_
  have hpos : 0 < δ ^ 2 + ((m : ℝ) + 1 + k) * lam ^ 2 := by
    rw [show δ ^ 2 + ((m : ℝ) + 1 + k) * lam ^ 2 =
        (δ ^ 2 + k * lam ^ 2) + ((m : ℝ) + 1) * lam ^ 2 by ring]
    rcases hne with hδ | hlam
    · by_cases hlam0 : lam = 0
      · subst hlam0; simpa using sq_pos_iff.mpr hδ
      · have : 0 < ((m : ℝ) + 1) * lam ^ 2 := by positivity
        linarith
    · have : 0 < ((m : ℝ) + 1) * lam ^ 2 := by positivity
      linarith
  rw [atomicInversionFock_eq_explicit hcond hpos.ne']

/-- Initial coherent-state atomic inversion $W_\alpha(0, k, \delta) = 1$. -/
@[simp] theorem atomicInversionCoherent_zero (k : ℤ) (δ lam : ℝ)
    (hcond : 0 ≤ δ ^ 2 + k * lam ^ 2) (α : ℂ) :
    atomicInversionCoherent k δ lam hcond α 0 = 1 := by
  rw [atomicInversionCoherent_def, coherentEvolution_zero, coherentInitial_def,
    atomicInversion_jcMk, norm_coherentState, norm_zero]
  norm_num

/-- Degenerate coherent-state inversion $W_\alpha(t, k, 0) = 1$ at $\delta = \lambda = 0$. -/
theorem atomicInversionCoherent_degenerate (k : ℤ) (α : ℂ) (t : ℝ) :
    atomicInversionCoherent k 0 0 (by simp) α t = 1 := by
  have ht := (hasSum_atomicInversionCoherent_terms k 0 0 (by simp) α t).congr_fun fun m ↦ by
    rw [atomicInversionFock_degenerate (by simp) (by simp) t]
  have h0 := (hasSum_atomicInversionCoherent_terms k 0 0 (by simp) α 0).congr_fun fun m ↦ by
    rw [atomicInversionFock_zero]
  rw [atomicInversionCoherent_zero] at h0
  exact ht.unique h0

/-! ### 4. Classical and Revival Times and Consecutive-Partner Comparison -/

/-- Classical oscillation half-period $t_{\mathrm{c}} = \pi / \sqrt{\delta^2 + (\bar n + k + 1)
\lambda^2}$. -/
def classicalTime (k : ℤ) (δ lam nbar : ℝ) : ℝ :=
  Real.pi / Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2)

theorem classicalTime_def (k : ℤ) (δ lam nbar : ℝ) :
    classicalTime k δ lam nbar =
      Real.pi / Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) := by rfl

/-- Revival time $t_{\mathrm{r}} = 2\pi\sqrt{\delta^2 + (\bar n + k + 1)\lambda^2}/\lambda^2$. -/
def revivalTime (k : ℤ) (δ lam nbar : ℝ) : ℝ :=
  2 * Real.pi * Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) / lam ^ 2

theorem revivalTime_def (k : ℤ) (δ lam nbar : ℝ) :
    revivalTime k δ lam nbar =
      2 * Real.pi * Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) / lam ^ 2 := by rfl

/-- Derivative of $\bar n \mapsto \sqrt{\delta^2 + (\bar n + k + 1)\lambda^2}$. -/
theorem hasDerivAt_rabiArgSqrt {k : ℤ} {δ lam nbar : ℝ}
    (hpos : 0 < δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (δ ^ 2 + (x + (k : ℝ) + 1) * lam ^ 2))
      (lam ^ 2 / (2 * Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2))) nbar := by
  have hlin : HasDerivAt (fun x : ℝ ↦ δ ^ 2 + (x + (k : ℝ) + 1) * lam ^ 2) (1 * lam ^ 2) nbar :=
    ((((hasDerivAt_id nbar).add_const (k : ℝ)).add_const 1).mul_const (lam ^ 2)).const_add (δ ^ 2)
  simpa [one_mul, div_eq_mul_inv] using (hlin.sqrt hpos.ne').congr_deriv (by
    rw [one_mul, mul_comm, div_eq_mul_inv, mul_inv])

/-- Closed-form revival time $t_{\mathrm{r}} = \pi / \frac{d}{d\bar n} \sqrt{\delta^2 +
(\bar n + k + 1)\lambda^2}$. -/
theorem revivalTime_eq_pi_div_deriv {k : ℤ} {δ lam nbar : ℝ}
    (hpos : 0 < δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) (hlam : lam ≠ 0) :
    Real.pi / deriv (fun x : ℝ ↦ Real.sqrt (δ ^ 2 + (x + (k : ℝ) + 1) * lam ^ 2)) nbar =
      revivalTime k δ lam nbar := by
  have hR : Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  rw [(hasDerivAt_rabiArgSqrt hpos).deriv, revivalTime_def]
  field_simp [hlam, hR]

/-- Consecutive-partner revival time difference $\Delta t_{\mathrm{r}}(k) = t_{\mathrm{r}}(k) -
t_{\mathrm{r}}(k - 1)$. -/
def revivalTimeDiff (k : ℤ) (δ lam nbar : ℝ) : ℝ :=
  revivalTime k δ lam nbar - revivalTime (k - 1) δ lam nbar

theorem revivalTimeDiff_def (k : ℤ) (δ lam nbar : ℝ) :
    revivalTimeDiff k δ lam nbar =
      revivalTime k δ lam nbar - revivalTime (k - 1) δ lam nbar := by rfl

private lemma rabiArg_pred_eq (k : ℤ) (nbar : ℝ) :
    nbar + (((k - 1 : ℤ) : ℝ)) + 1 = nbar + (k : ℝ) := by push_cast; ring

private lemma sqrt_rabiArg_lt {k : ℤ} {δ lam nbar : ℝ} (hlam : lam ≠ 0)
    (hnonneg : 0 ≤ δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) <
      Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  exact Real.sqrt_lt_sqrt hnonneg (by nlinarith)

/-- Rationalized form $\Delta t_{\mathrm{r}}(k) = 2\pi / (\sqrt{\dots + (k+1)\lambda^2} +
\sqrt{\dots + k\lambda^2})$. -/
theorem revivalTimeDiff_eq_rationalized {k : ℤ} {δ lam nbar : ℝ}
    (hlam : lam ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    revivalTimeDiff k δ lam nbar =
      2 * Real.pi /
        (Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) +
          Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)) := by
  set A := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2)
  set B := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hA_pos : 0 < δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2 := by nlinarith
  have hAB : 0 < A + B := by
    linarith [Real.sqrt_pos.mpr hA_pos, Real.sqrt_nonneg (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)]
  have hsq : A ^ 2 - B ^ 2 = lam ^ 2 := by
    rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hnonneg]; ring
  rw [revivalTimeDiff_def, revivalTime_def, revivalTime_def, rabiArg_pred_eq]
  change 2 * Real.pi * A / lam ^ 2 - 2 * Real.pi * B / lam ^ 2 = 2 * Real.pi / (A + B)
  field_simp [hlam, hAB.ne']; rw [← hsq]; ring

/-- Lower bracket $t_{\mathrm{c}}(k) < \Delta t_{\mathrm{r}}(k)$. -/
theorem classicalTime_lt_revivalTimeDiff {k : ℤ} {δ lam nbar : ℝ}
    (hlam : lam ≠ 0) (hpos : 0 < δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    classicalTime k δ lam nbar < revivalTimeDiff k δ lam nbar := by
  rw [classicalTime_def, revivalTimeDiff_eq_rationalized hlam hpos.le]
  have hBA := sqrt_rabiArg_lt hlam hpos.le
  have hB_pos : 0 < Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) := Real.sqrt_pos.mpr hpos
  rw [div_lt_div_iff₀ (hB_pos.trans hBA) (by linarith)]; nlinarith [Real.pi_pos]

/-- Upper bracket $\Delta t_{\mathrm{r}}(k) < t_{\mathrm{c}}(k - 1)$. -/
theorem revivalTimeDiff_lt_classicalTime_pred {k : ℤ} {δ lam nbar : ℝ}
    (hlam : lam ≠ 0) (hpos : 0 < δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    revivalTimeDiff k δ lam nbar < classicalTime (k - 1) δ lam nbar := by
  rw [revivalTimeDiff_eq_rationalized hlam hpos.le, classicalTime_def, rabiArg_pred_eq]
  have hBA := sqrt_rabiArg_lt hlam hpos.le
  have hB_pos : 0 < Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) := Real.sqrt_pos.mpr hpos
  rw [div_lt_div_iff₀ (by linarith) hB_pos]; nlinarith [Real.pi_pos]

/-- Exact algebraic identity for $\Delta t_{\mathrm{r}}(k) - t_{\mathrm{c}}(k)$. -/
theorem revivalTimeDiff_sub_classicalTime_eq {k : ℤ} {δ lam nbar : ℝ}
    (hlam : lam ≠ 0) (hnonneg : 0 ≤ δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    revivalTimeDiff k δ lam nbar - classicalTime k δ lam nbar =
      Real.pi * lam ^ 2 /
        (Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) *
          (Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2) +
            Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)) ^ 2) := by
  rw [revivalTimeDiff_eq_rationalized hlam hnonneg, classicalTime_def]
  set A := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2)
  set B := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hA_pos : 0 < δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2 := by nlinarith
  have hA_ne : A ≠ 0 := (Real.sqrt_pos.mpr hA_pos).ne'
  have hAB : 0 < A + B := by
    linarith [Real.sqrt_pos.mpr hA_pos, Real.sqrt_nonneg (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)]
  have hsq : A ^ 2 - B ^ 2 = lam ^ 2 := by
    rw [Real.sq_sqrt hA_pos.le, Real.sq_sqrt hnonneg]; ring
  field_simp [hA_ne, hAB.ne']; rw [← hsq]; ring

/-- Quantitative error bound $\Delta t_{\mathrm{r}}(k) - t_{\mathrm{c}}(k) \le \pi \lambda^2 /
(4 (\delta^2 + (\bar n + k)\lambda^2)^{3/2})$. -/
theorem revivalTimeDiff_sub_classicalTime_le {k : ℤ} {δ lam nbar : ℝ}
    (hlam : lam ≠ 0) (hpos : 0 < δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2) :
    revivalTimeDiff k δ lam nbar - classicalTime k δ lam nbar ≤
      Real.pi * lam ^ 2 / (4 * (Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)) ^ 3) := by
  rw [revivalTimeDiff_sub_classicalTime_eq hlam hpos.le]
  set A := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ) + 1) * lam ^ 2)
  set B := Real.sqrt (δ ^ 2 + (nbar + (k : ℝ)) * lam ^ 2)
  have hBA : B < A := sqrt_rabiArg_lt hlam hpos.le
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hpos
  have hA_pos : 0 < A := hB_pos.trans hBA
  have hden_le : 4 * B ^ 3 ≤ A * (A + B) ^ 2 := by
    have h1 : (2 * B) ^ 2 ≤ (A + B) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h2 : B * (2 * B) ^ 2 ≤ A * (A + B) ^ 2 := mul_le_mul hBA.le h1 (by positivity) hA_pos.le
    linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le

/-- Strict monotonicity of the revival time $t_{\mathrm{r}}$ in the mean photon number $\bar n$
for $\lambda \ne 0$. -/
theorem revivalTime_strictMono_nbar {k : ℤ} {δ lam nbar₁ nbar₂ : ℝ} (hlam : lam ≠ 0)
    (hpos₁ : 0 < δ ^ 2 + (nbar₁ + (k : ℝ) + 1) * lam ^ 2) (hn : nbar₁ < nbar₂) :
    revivalTime k δ lam nbar₁ < revivalTime k δ lam nbar₂ := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hlt : δ ^ 2 + (nbar₁ + (k : ℝ) + 1) * lam ^ 2 <
      δ ^ 2 + (nbar₂ + (k : ℝ) + 1) * lam ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (δ ^ 2 + (nbar₁ + (k : ℝ) + 1) * lam ^ 2) <
      Real.sqrt (δ ^ 2 + (nbar₂ + (k : ℝ) + 1) * lam ^ 2) :=
    Real.sqrt_lt_sqrt hpos₁.le hlt
  rw [revivalTime_def, revivalTime_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt (by positivity)) hlam2

/-- Strict monotonicity of the revival time $t_{\mathrm{r}}$ in the SUSY partner index $k$
for $\lambda \ne 0$. -/
theorem revivalTime_strictMono_k {k₁ k₂ : ℤ} {δ lam nbar : ℝ} (hlam : lam ≠ 0)
    (hpos₁ : 0 < δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2) (hk : k₁ < k₂) :
    revivalTime k₁ δ lam nbar < revivalTime k₂ δ lam nbar := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hkR : (k₁ : ℝ) < (k₂ : ℝ) := Int.cast_lt.mpr hk
  have hlt : δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2 <
      δ ^ 2 + (nbar + (k₂ : ℝ) + 1) * lam ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2) <
      Real.sqrt (δ ^ 2 + (nbar + (k₂ : ℝ) + 1) * lam ^ 2) :=
    Real.sqrt_lt_sqrt hpos₁.le hlt
  rw [revivalTime_def, revivalTime_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsqrt (by positivity)) hlam2

/-- Strict antitonicity of the classical oscillation half-period $t_{\mathrm{c}}$ in the SUSY
partner index $k$ for $\lambda \ne 0$. -/
theorem classicalTime_strictAnti_k {k₁ k₂ : ℤ} {δ lam nbar : ℝ} (hlam : lam ≠ 0)
    (hpos₁ : 0 < δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2) (hk : k₁ < k₂) :
    classicalTime k₂ δ lam nbar < classicalTime k₁ δ lam nbar := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_iff.mpr hlam
  have hkR : (k₁ : ℝ) < (k₂ : ℝ) := Int.cast_lt.mpr hk
  have hlt : δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2 <
      δ ^ 2 + (nbar + (k₂ : ℝ) + 1) * lam ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2) <
      Real.sqrt (δ ^ 2 + (nbar + (k₂ : ℝ) + 1) * lam ^ 2) :=
    Real.sqrt_lt_sqrt hpos₁.le hlt
  have hs1 : 0 < Real.sqrt (δ ^ 2 + (nbar + (k₁ : ℝ) + 1) * lam ^ 2) := Real.sqrt_pos.mpr hpos₁
  rw [classicalTime_def, classicalTime_def]
  exact div_lt_div_of_pos_left Real.pi_pos hs1 hsqrt

/-- Non-vacuity and parameter admissibility witness ($\delta = 3$, $\lambda = 1$, $\alpha = 2$,
$k = 0, 1, 2$) for the revival/classical-time regime, verifying effective detunings
$3, \sqrt{10}, \sqrt{11}$ and mean photon number $|\alpha|^2 = 4$. -/
theorem figs_three_to_six_params_nonempty :
    (0 ≤ (3 : ℝ) ^ 2 + ((0 : ℤ) : ℝ) * 1 ^ 2 ∧
      Real.sqrt ((3 : ℝ) ^ 2 + ((0 : ℤ) : ℝ) * 1 ^ 2) = 3) ∧
    (0 ≤ (3 : ℝ) ^ 2 + ((1 : ℤ) : ℝ) * 1 ^ 2 ∧
      Real.sqrt ((3 : ℝ) ^ 2 + ((1 : ℤ) : ℝ) * 1 ^ 2) = Real.sqrt 10) ∧
    (0 ≤ (3 : ℝ) ^ 2 + ((2 : ℤ) : ℝ) * 1 ^ 2 ∧
      Real.sqrt ((3 : ℝ) ^ 2 + ((2 : ℤ) : ℝ) * 1 ^ 2) = Real.sqrt 11) ∧
    ‖(2 : ℂ)‖ ^ 2 = 4 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ?_⟩
  · rw [show (3 : ℝ) ^ 2 + ((0 : ℤ) : ℝ) * 1 ^ 2 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · norm_num
  · norm_num
  · norm_num

/-- Admissibility and consecutive-partner ordering of the revival/classical-time parameters
$\delta = 3$, $\lambda = 1$, $\bar{n} = 4$ for $-13 \le k \le 10$, together with the partner
condition $\delta^2 + k\lambda^2 \ge 0 \iff k \ge -9$. -/
theorem fig3_params_admissible :
    (∀ k : ℤ, -13 ≤ k → k ≤ 10 →
      0 < classicalTime k 3 1 4 ∧ 0 < revivalTime k 3 1 4) ∧
    classicalTime (-13) 3 1 4 = Real.pi ∧
    revivalTime (-13) 3 1 4 = 2 * Real.pi ∧
    (∀ k : ℤ, -12 ≤ k → k ≤ 10 →
      classicalTime k 3 1 4 < revivalTimeDiff k 3 1 4 ∧
        revivalTimeDiff k 3 1 4 < classicalTime (k - 1) 3 1 4) ∧
    (∀ k : ℤ, 0 ≤ (3 : ℝ) ^ 2 + (k : ℝ) * 1 ^ 2 ↔ -9 ≤ k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk _
    have hkR : (-13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < (3 : ℝ) ^ 2 + (4 + (k : ℝ) + 1) * 1 ^ 2 := by linarith
    have hsq : 0 < Real.sqrt ((3 : ℝ) ^ 2 + (4 + (k : ℝ) + 1) * 1 ^ 2) :=
      Real.sqrt_pos.mpr hpos
    rw [classicalTime_def, revivalTime_def]
    exact ⟨div_pos Real.pi_pos hsq, by positivity⟩
  · rw [classicalTime_def]
    norm_num
  · rw [revivalTime_def]
    norm_num
  · intro k hk _
    have hkR : (-12 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : 0 < (3 : ℝ) ^ 2 + (4 + (k : ℝ)) * 1 ^ 2 := by linarith
    exact ⟨classicalTime_lt_revivalTimeDiff one_ne_zero hpos,
      revivalTimeDiff_lt_classicalTime_pred one_ne_zero hpos⟩
  · intro k
    constructor
    · intro h
      have hkR : ((-9 : ℤ) : ℝ) ≤ (k : ℝ) := by push_cast; linarith
      exact Int.cast_le.mp hkR
    · intro hk
      have hkR : (-9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith

/-- Witness showing $\delta^2 + k\lambda^2 \ne (\sqrt{9.5})^2$ for all $k \in \mathbb{Z}$ at
$\delta = 3$, $\lambda = 1$. -/
theorem figs_six_non_partner_witness :
    ∀ k : ℤ, (3 : ℝ) ^ 2 + (k : ℝ) * 1 ^ 2 ≠ (Real.sqrt 9.5) ^ 2 := by
  intro k hk
  rw [Real.sq_sqrt (by norm_num)] at hk
  have h2k : ((2 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
  exact absurd (Int.cast_injective h2k) (by omega)

end Papers.arxiv_2512_12647

end
