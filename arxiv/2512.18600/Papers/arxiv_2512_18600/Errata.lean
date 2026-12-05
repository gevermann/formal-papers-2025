module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juha Park, Seokho Kim, Wonjae Shin, H.
   Vincent Poor, "Embracing Beam-Squint Effects for Wideband LEO Satellite Communications: A 3D
   Rainbow Beamforming Approach", arXiv:2512.18600 (v1), https://arxiv.org/abs/2512.18600.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_18600/README.md.
-/

public import Papers.arxiv_2512_18600.SystemModel
public import Papers.arxiv_2512_18600.RainbowBeamforming
public import Papers.arxiv_2512_18600.ResourceAllocation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Compiled-Source Discrepancy Counterexamples for arXiv:2512.18600v1

This module provides compiling Lean 4 counterexamples on genuine carriers for four statement
discrepancies in Juha Park, Seokho Kim, Wonjae Shin, and H. Vincent Poor, *Embracing Beam-Squint
Effects for Wideband LEO Satellite Communications: A 3D Rainbow Beamforming Approach*
(`arXiv:2512.18600v1`), together with the corresponding repaired identities:

1. **Missing $\pi$ factor in $\delta_m^{(n_x,n_y)}$ (`erratum_deltaPhase_missing_pi`)**:
   In Section III-B (`Arxiv.tex` line 269), $\delta_m^{(n_x,n_y)}$ is printed without the factor
   $\pi$ from the URA steering vector exponent. On a $2 \times 1$ URA (`Nx = 2, Ny = 1, M = 1,
   fc = 1, df = 1`) with UV-disk direction `(1, 0)`, `α = 1`, `T = 0`, and `Phi = 0`, we have
   `InUVDisk 1 0`, `rainbowObjectiveF = 0`, whereas the unscaled formula `unscaledObjectiveF`
   equals `1 + Real.cos 1 ≠ 0` (`0 < 1 + Real.cos 1`), and the resulting phase shift
   `-(unscaledElemSum ...).arg` fails to maximize `rainbowObjectiveF` over `Phi`.
2. **Upper bound vs. lower bound in Remark 1 (`erratum_remark1_upper_bound`)**:
   In Remark 1 (`Arxiv.tex` line 300), $F(\boldsymbol{\alpha}, \mathbf{T}, \boldsymbol{\Phi})$
   is stated to be bounded below by $M N_{\mathrm{rx}}$. On a $1 \times 1$ URA (`Nx = 1, Ny = 1,
   M = 1, fc = 1, df = 1, uDes = 0, vDes = 0, T = 0, Phi = 0`) with unit-modulus `α = fun _ ↦ -1`,
   `rainbowObjectiveF` evaluates to `-1 < 1 = M * N_{\mathrm{rx}}`, confirming $M N_{\mathrm{rx}}$
   is an upper bound rather than a lower bound (as proved in `rainbowObjectiveF_bounds`).
3. **Logarithmic periodicity and algebraic fraction steps in Appendix A
   (`erratum_appendixA_algebra`, `appendixA_periodicity_repaired`, `appendixA_fraction_repaired`)**:
   In Appendix A (`Arxiv.tex` lines 669 and 676), taking complex logarithms writes
   $\frac{\beta}{2\pi(f_p - f_q)}$ instead of $\frac{\beta}{f_p - f_q}$, and the subsequent
   algebraic rewrite writes $u_{\mathrm{des}}^{(p)}$ instead of
   $\frac{u_{\mathrm{des}}^{(p)}}{2 f_{\mathrm{c}}}$. Both intermediate equalities are refuted by
   concrete numerical counterexamples alongside the repaired intermediate identities.
4. **Swapped summation indices in the Section IV-C Lagrangian
   (`erratum_lagrangian_index_swap`, `jspaLagrangian_eq_repairedPowerSum`)**:
   In Section IV-C (`Arxiv.tex` line 373), the third sum of the Lagrangian is printed as
   $\sum_{m=1}^M \mu_k (\sum_{k'=1}^K p_{k'}^{(m)} - P_k)$ with free index $k$ rather than
   $\sum_{k=1}^K \mu_k (\sum_{m=1}^M p_k^{(m)} - P_k)$. On `K = 2, M = 1` with `P = ![1, 2]`,
   `μ = ![1, 0]`, and `p = 0`, the printed sum evaluates to `-1` at `k = 0` and `0` at `k = 1`
   while the repaired sum evaluates to `-1` (and for `μ = ![0, 1], p = 0` the printed sum at
   `k = 1` is `-2 ≠ 0` while at `k = 0` it is `0 ≠ -2`; for `μ = ![1, 0]` and `p` saturating
   `P = ![1, 2]`, the repaired sum is `0` while the printed sum at `k = 0` is `2 ≠ 0`), confirming
   `jspaLagrangian` uses the repaired sum matching the partial derivative and complementary
   slackness equations.
-/

@[expose] public section

namespace Papers.arxiv_2512_18600

open scoped ComplexConjugate InnerProductSpace

/-! ### 1. Missing Factor of Pi in Section III-B Phase Residual -/

/-- Unscaled phase residual without the factor `\pi` in the directional cosine term. -/
noncomputable def unscaledDeltaPhase {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (m : Fin M) (nx : Fin Nx) (ny : Fin Ny) : ℝ :=
  -(α m).arg + (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m)

/-- Definitional unfolding of `unscaledDeltaPhase`. -/
lemma unscaledDeltaPhase_def {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (m : Fin M) (nx : Fin Nx) (ny : Fin Ny) :
    unscaledDeltaPhase fc df M uDes vDes α m nx ny =
      -(α m).arg + (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m) :=
  rfl

@[simp, grind =]
lemma unscaledDeltaPhase_apply {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (m : Fin M) (nx : Fin Nx) (ny : Fin Ny) :
    unscaledDeltaPhase fc df M uDes vDes α m nx ny =
      -(α m).arg + (subcarrierFreq fc df M m / fc) * ((nx : ℝ) * uDes m + (ny : ℝ) * vDes m) :=
  rfl

/-- Unscaled element-wise subcarrier sum formed with `unscaledDeltaPhase`. -/
noncomputable def unscaledElemSum {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ : ℝ) : ℂ :=
  ∑ m : Fin M,
    Complex.exp (Complex.I *
      ((unscaledDeltaPhase fc df M uDes vDes α m nx ny -
        2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ))

/-- Definitional unfolding of `unscaledElemSum`. -/
lemma unscaledElemSum_def {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ : ℝ) :
    unscaledElemSum fc df M uDes vDes α nx ny τ =
      ∑ m : Fin M,
        Complex.exp (Complex.I *
          ((unscaledDeltaPhase fc df M uDes vDes α m nx ny -
            2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ)) :=
  rfl

@[simp, grind =]
lemma unscaledElemSum_apply {Nx Ny : ℕ} (fc df : ℝ) (M : ℕ)
    (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) (nx : Fin Nx) (ny : Fin Ny) (τ : ℝ) :
    unscaledElemSum fc df M uDes vDes α nx ny τ =
      ∑ m : Fin M,
        Complex.exp (Complex.I *
          ((unscaledDeltaPhase fc df M uDes vDes α m nx ny -
            2 * Real.pi * subcarrierFreq fc df M m * τ : ℝ) : ℂ)) :=
  rfl

/-- Unscaled element-wise objective expression obtained by substituting `unscaledElemSum` into the
antenna-element decomposition of the rainbow beamforming objective. -/
noncomputable def unscaledObjectiveF (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) : ℝ :=
  ∑ nx : Fin Nx, ∑ ny : Fin Ny,
    Complex.re (Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
      unscaledElemSum fc df M uDes vDes α nx ny (T nx ny))

/-- Definitional unfolding of `unscaledObjectiveF`. -/
lemma unscaledObjectiveF_def (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    unscaledObjectiveF Nx Ny fc df M T Phi uDes vDes α =
      ∑ nx : Fin Nx, ∑ ny : Fin Ny,
        Complex.re (Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
          unscaledElemSum fc df M uDes vDes α nx ny (T nx ny)) :=
  rfl

@[simp, grind =]
lemma unscaledObjectiveF_apply (Nx Ny : ℕ) (fc df : ℝ) (M : ℕ)
    (T Phi : Matrix (Fin Nx) (Fin Ny) ℝ) (uDes vDes : Fin M → ℝ) (α : Fin M → ℂ) :
    unscaledObjectiveF Nx Ny fc df M T Phi uDes vDes α =
      ∑ nx : Fin Nx, ∑ ny : Fin Ny,
        Complex.re (Complex.exp (Complex.I * (Phi nx ny : ℂ)) *
          unscaledElemSum fc df M uDes vDes α nx ny (T nx ny)) :=
  rfl

/-- Counterexample on a `2 × 1` URA (`Nx = 2, Ny = 1, M = 1, fc = 1, df = 1`) with UV-disk
direction `(1, 0)`, `α = 1`, `T = 0`, `Phi = 0`: `InUVDisk 1 0` holds and `rainbowObjectiveF`
equals `0`, whereas `unscaledObjectiveF` equals `1 + Real.cos 1 ≠ 0` (`0 < 1 + Real.cos 1`), and
the resulting phase shift `-(unscaledElemSum ...).arg` fails to maximize `rainbowObjectiveF` over
`Phi`. -/
theorem erratum_deltaPhase_missing_pi :
    let uDes : Fin 1 → ℝ := fun _ ↦ 1
    let vDes : Fin 1 → ℝ := fun _ ↦ 0
    let α : Fin 1 → ℂ := fun _ ↦ 1
    let T : Matrix (Fin 2) (Fin 1) ℝ := 0
    let Phi : Matrix (Fin 2) (Fin 1) ℝ := 0
    let PhiUnscaled : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun nx ny ↦ -(unscaledElemSum 1 1 1 uDes vDes α nx ny (T nx ny)).arg
    InUVDisk 1 0 ∧
      rainbowObjectiveF 2 1 1 1 1 T Phi uDes vDes α = 0 ∧
      unscaledObjectiveF 2 1 1 1 1 T Phi uDes vDes α = 1 + Real.cos 1 ∧
      1 + Real.cos 1 ≠ 0 ∧
      0 < 1 + Real.cos 1 ∧
      rainbowObjectiveF 2 1 1 1 1 T PhiUnscaled uDes vDes α <
        rainbowObjectiveF 2 1 1 1 1 T (optimalPhi 2 1 1 1 1 T uDes vDes α) uDes vDes α ∧
      ¬ (∀ Phi' : Matrix (Fin 2) (Fin 1) ℝ,
        rainbowObjectiveF 2 1 1 1 1 T Phi' uDes vDes α ≤
          rainbowObjectiveF 2 1 1 1 1 T PhiUnscaled uDes vDes α) := by
  dsimp only
  set uDes : Fin 1 → ℝ := fun _ ↦ 1
  set vDes : Fin 1 → ℝ := fun _ ↦ 0
  set α : Fin 1 → ℂ := fun _ ↦ 1
  set T : Matrix (Fin 2) (Fin 1) ℝ := 0
  set Phi : Matrix (Fin 2) (Fin 1) ℝ := 0
  set PhiUnscaled : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun nx ny ↦ -(unscaledElemSum 1 1 1 uDes vDes α nx ny (T nx ny)).arg
  have hα : ∀ m : Fin 1, ‖α m‖ = 1 := fun _ ↦ norm_one
  have hf : subcarrierFreq 1 1 1 0 = 1 := by
    rw [subcarrierFreq_def]
    norm_num
  have hcos_pos : 0 < Real.cos 1 := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [Real.pi_gt_three]
  have huv : InUVDisk 1 0 := by
    rw [inUVDisk_iff]
    norm_num
  have hF0 : rainbowObjectiveF 2 1 1 1 1 T Phi uDes vDes α = 0 := by
    rw [rainbowObjectiveF_eq_sum_elemSubcarrierSum 2 1 1 1 1 T Phi uDes vDes α hα,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [elemSubcarrierSum_def, deltaPhase_def, Fin.sum_univ_one, T, Phi, Matrix.zero_apply,
      α, Complex.arg_one, neg_zero, zero_add, hf, div_one, uDes, vDes, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.cast_zero, add_zero, mul_zero, sub_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, Nat.one_mod, Nat.cast_one, mul_one]
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm]
      exact Complex.exp_pi_mul_I
    rw [hpi]
    norm_num
  have hFunscaled : unscaledObjectiveF 2 1 1 1 1 T Phi uDes vDes α = 1 + Real.cos 1 := by
    rw [unscaledObjectiveF_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [unscaledElemSum_apply, unscaledDeltaPhase_apply, Fin.sum_univ_one, T, Phi,
      Matrix.zero_apply, α, Complex.arg_one, neg_zero, zero_add, hf, div_one, uDes, vDes,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, add_zero, mul_zero, sub_zero,
      Complex.ofReal_zero, Complex.exp_zero, one_mul, Complex.one_re, Nat.one_mod, Nat.cast_one,
      Complex.ofReal_one, mul_one]
    rw [← one_mul (Complex.I : ℂ), ← Complex.ofReal_one, Complex.exp_ofReal_mul_I_re]
  have hPhiUnscaled_lt :
      rainbowObjectiveF 2 1 1 1 1 T PhiUnscaled uDes vDes α <
        rainbowObjectiveF 2 1 1 1 1 T (optimalPhi 2 1 1 1 1 T uDes vDes α) uDes vDes α := by
    have harg1 : (Complex.exp Complex.I).arg = 1 := by
      rw [← one_mul (Complex.I : ℂ), ← Complex.ofReal_one, Complex.arg_exp_mul_I,
        toIocMod_eq_self Real.two_pi_pos]
      exact ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    have hval_unscaled :
        rainbowObjectiveF 2 1 1 1 1 T PhiUnscaled uDes vDes α = 1 - Real.cos 1 := by
      rw [rainbowObjectiveF_eq_sum_elemSubcarrierSum 2 1 1 1 1 T PhiUnscaled uDes vDes α hα,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [PhiUnscaled, Matrix.of_apply, elemSubcarrierSum_def, deltaPhase_def,
        unscaledElemSum_apply, unscaledDeltaPhase_apply, Fin.sum_univ_one, T, Matrix.zero_apply, α,
        Complex.arg_one, neg_zero, zero_add, hf, div_one, uDes, vDes, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Nat.cast_zero, add_zero, mul_zero, sub_zero, Complex.ofReal_zero,
        Complex.exp_zero, mul_one, Complex.one_re, Nat.one_mod, Nat.cast_one, Complex.ofReal_one]
      rw [harg1]
      have hexp_neg : Complex.exp (Complex.I * ((-1 : ℝ) : ℂ)) =
          Complex.exp (((-1 : ℝ) : ℂ) * Complex.I) := by
        congr 1
        ring
      have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
        rw [mul_comm]
        exact Complex.exp_pi_mul_I
      rw [hexp_neg, hpi, mul_neg_one, Complex.neg_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    have hval_opt :
        rainbowObjectiveF 2 1 1 1 1 T (optimalPhi 2 1 1 1 1 T uDes vDes α) uDes vDes α = 2 := by
      rw [rainbowObjectiveF_optimalPhi 2 1 1 1 1 T uDes vDes α hα,
        Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [elemSubcarrierSum_def, deltaPhase_def, Fin.sum_univ_one, T, Matrix.zero_apply, α,
        Complex.arg_one, neg_zero, zero_add, hf, div_one, uDes, vDes, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Nat.cast_zero, add_zero, mul_zero, sub_zero, Complex.ofReal_zero,
        Complex.exp_zero, norm_one, Nat.one_mod, Nat.cast_one, mul_one]
      rw [mul_comm (Complex.I : ℂ) (Real.pi : ℂ), Complex.norm_exp_ofReal_mul_I]
      norm_num
    rw [hval_unscaled, hval_opt]
    linarith
  refine ⟨huv, hF0, hFunscaled, by linarith, by linarith, hPhiUnscaled_lt, ?_⟩
  intro hmax
  exact absurd (hmax (optimalPhi 2 1 1 1 1 T uDes vDes α)) (not_le_of_gt hPhiUnscaled_lt)

/-! ### 2. Upper Bound vs. Lower Bound in Remark 1 -/

/-- Counterexample on a `1 × 1` URA (`Nx = 1, Ny = 1, M = 1, fc = 1, df = 1, uDes = 0, vDes = 0,
T = 0, Phi = 0`) with unit-modulus `α = fun _ ↦ -1`: `rainbowObjectiveF` evaluates to `-1`, which
is strictly less than `M * N_{\mathrm{rx}} = 1`, confirming `M * N_{\mathrm{rx}}` is an upper
bound rather than a lower bound (as proved in `rainbowObjectiveF_bounds`). -/
theorem erratum_remark1_upper_bound :
    let α : Fin 1 → ℂ := fun _ ↦ -1
    (∀ m : Fin 1, ‖α m‖ = 1) ∧
      rainbowObjectiveF 1 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) α = -1 ∧
      rainbowObjectiveF 1 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) α <
        ((1 * (1 * 1) : ℕ) : ℝ) := by
  dsimp only
  have hval : rainbowObjectiveF 1 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ -1) = -1 := by
    rw [rainbowObjectiveF_def, Fin.sum_univ_one, PiLp.inner_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_one, uraSteering_apply, jptaBeamformer_apply]
    simp
  refine ⟨fun _ ↦ (norm_neg (1 : ℂ)).trans norm_one, hval, ?_⟩
  rw [hval]
  norm_num

/-! ### 3. Logarithmic Periodicity and Algebraic Fraction Steps in Appendix A -/

/-- Repaired logarithmic periodicity step: when `fp ≠ fq` and `fc ≠ 0`, complex exponential
equality yields integer multiples `β / (fp - fq)` rather than `β / (2 * π * (fp - fq))`. -/
theorem appendixA_periodicity_repaired {fp fq fc : ℝ} (hfpq : fp ≠ fq) (hfc : fc ≠ 0)
    (up uq dTau : ℝ) :
    Complex.exp (-Complex.I * ((2 * Real.pi * (fp - fq) * dTau : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / fc * (fp * up - fq * uq) : ℝ) : ℂ)) ↔
      ∃ β : ℤ, dTau = (up * fp - uq * fq) / (2 * fc * (fp - fq)) + (β : ℝ) / (fp - fq) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsub : fp - fq ≠ 0 := sub_ne_zero.mpr hfpq
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, mul_zero, add_zero, zero_add] at him
    have hre2 : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp
    rw [hre2, mul_one] at him
    refine ⟨-k, ?_⟩
    have him_cleared : -1 * (2 * (fp - fq) * dTau) * fc =
        -1 * (fp * up - fq * uq) + (k : ℝ) * 2 * fc := by
      field_simp at him ⊢
      linarith
    have hden : 2 * Real.pi * (fp - fq) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hpi) hsub
    have hmul : (2 * Real.pi * (fp - fq)) * dTau =
        (2 * Real.pi * (fp - fq)) *
          ((up * fp - uq * fq) / (2 * fc * (fp - fq)) + ((-k : ℤ) : ℝ) / (fp - fq)) := by
      push_cast
      field_simp
      linear_combination -him_cleared
    exact mul_left_cancel₀ hden hmul
  · rintro ⟨β, hdTau⟩
    refine ⟨-β, ?_⟩
    have him : -(2 * Real.pi * (fp - fq) * dTau) =
        -(Real.pi / fc * (fp * up - fq * uq)) + ((-β : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hdTau]
      push_cast
      field_simp
      ring
    apply Complex.ext <;> simp [him]

/-- Repaired algebraic fraction identity: dividing by `2 * fc` yields `up / (2 * fc)` as the
leading term rather than `up`. -/
theorem appendixA_fraction_repaired {fp fq fc : ℝ} (hfpq : fp ≠ fq) (hfc : fc ≠ 0)
    (up uq : ℝ) :
    (up * fp - uq * fq) / (2 * fc * (fp - fq)) =
      up / (2 * fc) + (up - uq) / (2 * fc * (fp - fq)) * fq := by
  have hsub : fp - fq ≠ 0 := sub_ne_zero.mpr hfpq
  field_simp
  ring

/-- Concrete counterexamples on valid OFDMA subcarrier frequencies (`fc = 2`, `df = 1`, `M = 2`,
`fp = subcarrierFreq 2 1 2 1 = 5 / 2`, `fq = subcarrierFreq 2 1 2 0 = 3 / 2`) and UV-disk
coordinates (`InUVDisk 0 0`, `InUVDisk 1 0`) refuting both directions of the printed logarithmic
periodicity step and the printed algebraic fraction rewrite. -/
theorem erratum_appendixA_algebra :
    let fc : ℝ := 2
    let df : ℝ := 1
    let fp : ℝ := subcarrierFreq fc df 2 1
    let fq : ℝ := subcarrierFreq fc df 2 0
    0 < fq ∧ 0 < fp ∧ fp ≠ fq ∧ InUVDisk 0 0 ∧ InUVDisk 1 0 ∧
      Complex.exp (-Complex.I * ((2 * Real.pi * (fp - fq) * 1 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Real.pi / fc * (fp * 0 - fq * 0) : ℝ) : ℂ)) ∧
      (¬ ∃ β : ℤ, (1 : ℝ) =
        (0 * fp - 0 * fq) / (2 * fc * (fp - fq)) + (β : ℝ) / (2 * Real.pi * (fp - fq))) ∧
      Complex.exp (-Complex.I * ((2 * Real.pi * (fp - fq) *
        ((0 * fp - 0 * fq) / (2 * fc * (fp - fq)) +
          (1 : ℝ) / (2 * Real.pi * (fp - fq))) : ℝ) : ℂ)) ≠
        Complex.exp (-Complex.I * ((Real.pi / fc * (fp * 0 - fq * 0) : ℝ) : ℂ)) ∧
      (1 * fp - 0 * fq) / (2 * fc * (fp - fq)) ≠
        1 + (1 - 0) / (2 * fc * (fp - fq)) * fq := by
  dsimp only
  have hfp : subcarrierFreq 2 1 2 1 = 5 / 2 := by
    rw [subcarrierFreq_def]
    norm_num
  have hfq : subcarrierFreq 2 1 2 0 = 3 / 2 := by
    rw [subcarrierFreq_def]
    norm_num
  rw [hfp, hfq]
  have huv0 : InUVDisk 0 0 := by rw [inUVDisk_iff]; norm_num
  have huv1 : InUVDisk 1 0 := by rw [inUVDisk_iff]; norm_num
  have hexp_dTau1 :
      Complex.exp (-Complex.I * ((2 * Real.pi * (5 / 2 - 3 / 2) * 1 : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((Real.pi / 2 * (5 / 2 * 0 - 3 / 2 * 0) : ℝ) : ℂ)) := by
    have hlhs : -Complex.I * ((2 * Real.pi * (5 / 2 - 3 / 2) * 1 : ℝ) : ℂ) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    have hrhs : -Complex.I * ((Real.pi / 2 * (5 / 2 * 0 - 3 / 2 * 0) : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hlhs, hrhs, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_zero]
  have hno_beta : ¬ ∃ β : ℤ, (1 : ℝ) =
      (0 * (5 / 2 : ℝ) - 0 * (3 / 2)) / (2 * 2 * (5 / 2 - 3 / 2)) +
        (β : ℝ) / (2 * Real.pi * (5 / 2 - 3 / 2)) := by
    rintro ⟨β, hβ⟩
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hβ_eq : (β : ℝ) = 2 * Real.pi := by
      have h1 : (1 : ℝ) = (β : ℝ) / (2 * Real.pi) := by
        convert hβ using 1
        ring
      exact ((eq_div_iff hpi_ne).mp h1).symm.trans (one_mul _)
    have hgt6 : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hlt7 : 2 * Real.pi < (7 : ℝ) := by linarith [Real.pi_lt_d2]
    by_cases hle : β ≤ 6
    · have hcast : (β : ℝ) ≤ 6 := by exact_mod_cast hle
      linarith
    · have hge : 7 ≤ β := by omega
      have hcast : (7 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hge
      linarith
  have hexp_beta1 :
      Complex.exp (-Complex.I * ((2 * Real.pi * (5 / 2 - 3 / 2) *
        ((0 * (5 / 2) - 0 * (3 / 2)) / (2 * 2 * (5 / 2 - 3 / 2)) +
          (1 : ℝ) / (2 * Real.pi * (5 / 2 - 3 / 2))) : ℝ) : ℂ)) ≠
        Complex.exp (-Complex.I * ((Real.pi / 2 * (5 / 2 * 0 - 3 / 2 * 0) : ℝ) : ℂ)) := by
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hlhs_arg : (2 * Real.pi * (5 / 2 - 3 / 2) *
        ((0 * (5 / 2) - 0 * (3 / 2)) / (2 * 2 * (5 / 2 - 3 / 2)) +
          (1 : ℝ) / (2 * Real.pi * (5 / 2 - 3 / 2))) : ℝ) = 1 := by
      field_simp
      ring
    have hrhs_arg : (Real.pi / 2 * (5 / 2 * 0 - 3 / 2 * 0) : ℝ) = 0 := by ring
    rw [hlhs_arg, hrhs_arg, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      Complex.exp_zero]
    have hexp_neg : Complex.exp (-Complex.I) = Complex.exp (((-1 : ℝ) : ℂ) * Complex.I) := by
      congr 1
      simp
    rw [hexp_neg]
    intro hEq
    have hre := congrArg Complex.re hEq
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.one_re] at hre
    have hlt : Real.cos 1 < Real.cos 0 := by
      refine Real.strictAntiOn_cos ⟨le_rfl, Real.pi_nonneg⟩ ⟨zero_le_one, ?_⟩ zero_lt_one
      linarith [Real.pi_gt_three]
    rw [Real.cos_zero] at hlt
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, huv0, huv1, hexp_dTau1, hno_beta, hexp_beta1,
    by norm_num⟩

/-! ### 4. Swapped Summation Indices in Section IV-C Lagrangian -/

/-- Printed third sum in the Lagrangian with free user index `k` and outer sum over subcarriers
`m`. -/
def printedLagrangianPowerSum {K : ℕ} (M : ℕ) (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, μ k * ((∑ k' : Fin K, p k' m) - P k)

/-- Definitional unfolding of `printedLagrangianPowerSum`. -/
lemma printedLagrangianPowerSum_def {K : ℕ} (M : ℕ) (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) (k : Fin K) :
    printedLagrangianPowerSum M P p μ k =
      ∑ m : Fin M, μ k * ((∑ k' : Fin K, p k' m) - P k) :=
  rfl

@[simp, grind =]
lemma printedLagrangianPowerSum_apply {K : ℕ} (M : ℕ) (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) (k : Fin K) :
    printedLagrangianPowerSum M P p μ k =
      ∑ m : Fin M, μ k * ((∑ k' : Fin K, p k' m) - P k) :=
  rfl

/-- Repaired per-user power budget multiplier sum `∑ k, μ k * (∑ m, p k m - P k)`. -/
def repairedLagrangianPowerSum {K M : ℕ} (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, μ k * ((∑ m : Fin M, p k m) - P k)

/-- Definitional unfolding of `repairedLagrangianPowerSum`. -/
lemma repairedLagrangianPowerSum_def {K M : ℕ} (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) :
    repairedLagrangianPowerSum P p μ =
      ∑ k : Fin K, μ k * ((∑ m : Fin M, p k m) - P k) :=
  rfl

@[simp, grind =]
lemma repairedLagrangianPowerSum_apply {K M : ℕ} (P : Fin K → ℝ) (p : Fin K → Fin M → ℝ)
    (μ : Fin K → ℝ) :
    repairedLagrangianPowerSum P p μ =
      ∑ k : Fin K, μ k * ((∑ m : Fin M, p k m) - P k) :=
  rfl

/-- Confirmation that `jspaLagrangian` uses `repairedLagrangianPowerSum` matching the power
partial derivative and complementary slackness conditions. -/
theorem jspaLagrangian_eq_repairedPowerSum {K M : ℕ} (df : ℝ) (γ : Fin K → Fin M → ℝ)
    (P : Fin K → ℝ) (B p : Fin K → Fin M → ℝ) (lam : Fin M → ℝ) (μ : Fin K → ℝ)
    (ρ ν : Fin K → Fin M → ℝ) :
    jspaLagrangian df γ P B p lam μ ρ ν = -jspaThroughput df γ B p +
      (∑ m : Fin M, lam m * (∑ k : Fin K, B k m - 1)) +
      repairedLagrangianPowerSum P p μ -
      (∑ m : Fin M, ∑ k : Fin K, ρ k m * B k m) -
      (∑ m : Fin M, ∑ k : Fin K, ν k m * p k m) := by
  rw [jspaLagrangian_apply, repairedLagrangianPowerSum_apply]

/-- Counterexample on `K = 2, M = 1` with `P = ![1, 2]`:
1. For `μ = ![1, 0]` and `p = 0`, the printed sum equals `-1` at `k = 0` and `0` at `k = 1`, while
   the repaired sum equals `-1` (`printed 1 ≠ repaired`).
2. For `μ = ![0, 1]` and `p = 0`, the printed sum equals `0` at `k = 0` and `-2 ≠ 0` at `k = 1`,
   while the repaired sum equals `-2` (`printed 0 ≠ repaired`).
3. For `μ = ![1, 0]` and `p` saturating `P = ![1, 2]`, the repaired sum equals `0` whereas the
   printed sum at `k = 0` equals `2 ≠ 0`. -/
theorem erratum_lagrangian_index_swap :
    let P : Fin 2 → ℝ := ![1, 2]
    let μ₁ : Fin 2 → ℝ := ![1, 0]
    let μ₂ : Fin 2 → ℝ := ![0, 1]
    let p₀ : Fin 2 → Fin 1 → ℝ := 0
    let pSat : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 2
    printedLagrangianPowerSum 1 P p₀ μ₁ 0 = -1 ∧
      printedLagrangianPowerSum 1 P p₀ μ₁ 1 = 0 ∧
      repairedLagrangianPowerSum P p₀ μ₁ = -1 ∧
      printedLagrangianPowerSum 1 P p₀ μ₁ 1 ≠ repairedLagrangianPowerSum P p₀ μ₁ ∧
      printedLagrangianPowerSum 1 P p₀ μ₂ 0 = 0 ∧
      printedLagrangianPowerSum 1 P p₀ μ₂ 1 = -2 ∧
      (-2 : ℝ) ≠ 0 ∧
      repairedLagrangianPowerSum P p₀ μ₂ = -2 ∧
      printedLagrangianPowerSum 1 P p₀ μ₂ 0 ≠ repairedLagrangianPowerSum P p₀ μ₂ ∧
      repairedLagrangianPowerSum P pSat μ₁ = 0 ∧
      printedLagrangianPowerSum 1 P pSat μ₁ 0 = 2 ∧
      (2 : ℝ) ≠ 0 ∧
      printedLagrangianPowerSum 1 P pSat μ₁ 0 ≠ repairedLagrangianPowerSum P pSat μ₁ ∧
      jspaLagrangian 1 0 P 0 pSat 0 μ₁ 0 0 = 0 := by
  dsimp only
  simp only [jspaLagrangian_eq_repairedPowerSum, jspaThroughput_apply,
    printedLagrangianPowerSum_apply, repairedLagrangianPowerSum_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

end Papers.arxiv_2512_18600

end
