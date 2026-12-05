/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florian Kogelbauer and Ilya Karlin, "A Note on Non-Hydrodynamic Solutions of Kinetic Systems",
arXiv:2508.17370 (staged 2025-10-21), https://arxiv.org/abs/2508.17370. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2508_17370.Divergence

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Viscosity-Capillarity Energy-Dissipation Balance on the Slow Manifold

This module formalizes Remark 3.1 (`\eqref{visccap}`, lines 318--324) of Kogelbauer--Karlin
(`arXiv:2508.17370`, staged 2025-10-21; `main.tex`), establishing the
non-local viscosity-capillarity energy-dissipation balance law on the two-dimensional slow
hydrodynamic manifold and its time-monotonicity.

## Main declarations

* `Papers.arxiv_2508_17370.viscCapEnergy`, `Papers.arxiv_2508_17370.viscCapDissipation`,
  `Papers.arxiv_2508_17370.capillarity_weight_nonneg`,
  `Papers.arxiv_2508_17370.viscCapDissipation_nonpos`,
  `Papers.arxiv_2508_17370.viscCap_hasDerivAt`, `Papers.arxiv_2508_17370.viscCap_antitone`

## Source correspondence

* `main.tex` (`arXiv:2508.17370`, staged 2025-10-21):
  - Remark 3.1, `\eqref{visccap}` (lines 318--324): `viscCapEnergy`, `viscCapDissipation`,
    `viscCap_hasDerivAt`, `viscCap_antitone`

## Formalization Notes

* Line 321 writes `-\frac{5}{3} k^2 B(k^2) |\hat{p}|^2` in the capillary term; differentiating
  `\frac{1}{2} \int (\frac{3}{5} |p|^2 + |u|^2) dx` along `\eqref{slowhydro}` gives the exact
  capillarity weight `-\frac{3}{10} k^2 B(k^2, \varepsilon) |\hat{p}|^2`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Complex Matrix
open scoped Filter Topology

namespace Papers.arxiv_2508_17370

section ViscCapHelpers

open scoped Matrix.Norms.L2Operator

private lemma continuous_exp_gradMatrix_vc (ε : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ NormedSpace.exp (p.1 • gradMatrix ε p.2)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 3) (Fin 3) ℂ) := .restrictScalars ℚ ℂ _
  have hcont_g : Continuous (gradMatrix ε) := continuous_pi fun a ↦
    continuous_pi fun b ↦ by fin_cases a <;> fin_cases b <;> simp only [gradMatrix_apply,
      Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> fun_prop
  exact NormedSpace.exp_continuous.comp
    (continuous_fst.smul (hcont_g.comp continuous_snd))

private lemma aestronglyMeasurable_gradFreqFlow {ε : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (s : ℝ) (i : Fin 3) :
    AEStronglyMeasurable (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) volume := by
  have hcont : Continuous (fun k : ℝ ↦ NormedSpace.exp (s • gradMatrix ε k)) :=
    (continuous_exp_gradMatrix_vc ε).comp (continuous_const.prodMk continuous_id)
  rw [show (fun k : ℝ ↦ gradFreqFlow ε y₀ s k i) = fun k : ℝ ↦ ∑ j : Fin 3,
      NormedSpace.exp (s • gradMatrix ε k) i j * y₀ k j from funext fun k ↦ by
        rw [gradFreqFlow_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ((continuous_apply j).comp
    ((continuous_apply i).comp hcont)).aestronglyMeasurable.mul
    ((continuous_apply j).comp_aestronglyMeasurable hy₂.aestronglyMeasurable)

private lemma l2_opNorm_mulVec_pi3 (A : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) (i : Fin 3) :
    ‖(A *ᵥ v) i‖ ≤ Real.sqrt 3 * ‖A‖ * ‖v‖ := by
  have h3 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 3))‖ ≤ Real.sqrt 3 * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ j : Fin 3, ‖v j‖ ^ 2 ≤ ∑ _j : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
      _ = 3 * ‖v‖ ^ 2 := by simp
  calc ‖(A *ᵥ v) i‖ ≤ ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3))‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ (Fin 3)) i
    _ ≤ ‖A‖ * (Real.sqrt 3 * ‖v‖) := (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)).trans
        (mul_le_mul_of_nonneg_left h3 (norm_nonneg A))
    _ = Real.sqrt 3 * ‖A‖ * ‖v‖ := by ring

private lemma integrable_gradSynthReal_sq {ε R : ℝ} (hR : 0 ≤ R) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i)) (i : Fin 3) (t : ℝ) :
    Integrable (fun x : ℝ ↦ gradSynthReal ε y₀ i t x ^ 2) volume := by
  have hm := (isRealBandLimited_gradSynthReal (ε := ε) hR hy₂ hy_supp hy_conj i t).memLp_two
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

private lemma integrable_gradFreqFlow_norm_sq {ε R : ℝ} {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0) (i : Fin 3) (t : ℝ) :
    Integrable (fun k : ℝ ↦ ‖gradFreqFlow ε y₀ t k i‖ ^ 2) volume := by
  have hmeas := aestronglyMeasurable_gradFreqFlow (ε := ε) hy₂ t i
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -max R 0) (b := max R 0)).exists_bound_of_continuousOn
    ((continuous_exp_gradMatrix_vc ε).comp (continuous_const.prodMk continuous_id :
      Continuous fun k : ℝ ↦ (t, k))).continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by linarith [le_max_right R 0],
    le_max_right R 0⟩)
  refine (((memLp_two_iff_integrable_sq_norm hy₂.aestronglyMeasurable).mp hy₂).const_mul
    ((Real.sqrt 3 * C) ^ 2)).mono' (hmeas.norm.pow 2) (.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hk : |k| ≤ max R 0
  · have hpi : ‖gradFreqFlow ε y₀ t k i‖ ≤ Real.sqrt 3 * C * ‖y₀ k‖ := by
      rw [gradFreqFlow_apply]
      exact (l2_opNorm_mulVec_pi3 _ _ i).trans (by gcongr; exact hC k (abs_le.mp hk))
    calc ‖gradFreqFlow ε y₀ t k i‖ ^ 2 ≤ (Real.sqrt 3 * C * ‖y₀ k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpi 2
      _ = (Real.sqrt 3 * C) ^ 2 * ‖y₀ k‖ ^ 2 := by ring
  · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp (lt_of_le_of_lt (le_max_left R 0) (lt_of_not_ge hk)),
      Pi.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun r ↦ ‖f r‖ ^ 2) (2 * ((f s).re * f'.re + (f s).im * f'.im)) s := by
  have hadd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf)).add
    ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf).mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf))
  rw [show (fun r ↦ ‖f r‖ ^ 2) = (⇑Complex.reCLM ∘ f) * (⇑Complex.reCLM ∘ f) +
      (⇑Complex.imCLM ∘ f) * (⇑Complex.imCLM ∘ f) from funext fun r ↦ by simp [Function.comp_def,
        Complex.sq_norm, Complex.normSq_apply]]
  refine hadd.congr_deriv ?_; simp; ring

end ViscCapHelpers

/-! ### 4. Viscosity-Capillarity Balance on the Slow Manifold (Remark 3, `\eqref{visccap}`) -/

section ViscosityCapillarity

/-- Viscosity-capillarity energy functional at time `t` on the slow manifold (Remark 3,
`\eqref{visccap}`, with corrected capillarity coefficient `-3 / 10`):
`(1/2) ∫ ((3/5) p(t,x)² + u(t,x)²) dx + ∫ -(3/10) k² B(k², ε) ‖p̂(t,k)‖² dk`. -/
def viscCapEnergy (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 +
    gradSynthReal ε y₀ 1 t x ^ 2) +
    ∫ k : ℝ, -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ t k 0‖ ^ 2

/-- Definitional formula for `viscCapEnergy`. -/
theorem viscCapEnergy_def (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) : viscCapEnergy ε y₀ t =
    (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 + gradSynthReal ε y₀ 1 t
      x ^ 2) + ∫ k : ℝ, -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k * ‖gradFreqFlow ε y₀ t k 0‖ ^ 2 :=
  rfl

@[simp, grind =] theorem viscCapEnergy_apply (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) :
    viscCapEnergy ε y₀ t = (1 / 2 : ℝ) * (∫ x : ℝ, (3 / 5 : ℝ) * gradSynthReal ε y₀ 0 t x ^ 2 +
      gradSynthReal ε y₀ 1 t x ^ 2) + ∫ k : ℝ, -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k *
      ‖gradFreqFlow ε y₀ t k 0‖ ^ 2 := rfl

/-- Viscosity dissipation functional `∫ k² A(k², ε) ‖û(t, k)‖² dk` in `\eqref{visccap}`. -/
def viscCapDissipation (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) : ℝ :=
  ∫ k : ℝ, k ^ 2 * slowClosureA ε k * ‖gradFreqFlow ε y₀ t k 1‖ ^ 2

/-- Definitional formula for `viscCapDissipation`. -/
theorem viscCapDissipation_def (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) : viscCapDissipation ε y₀ t =
    ∫ k : ℝ, k ^ 2 * slowClosureA ε k * ‖gradFreqFlow ε y₀ t k 1‖ ^ 2 := rfl

@[simp, grind =] theorem viscCapDissipation_apply (ε : ℝ) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) :
    viscCapDissipation ε y₀ t = ∫ k : ℝ, k ^ 2 * slowClosureA ε k *
      ‖gradFreqFlow ε y₀ t k 1‖ ^ 2 := rfl

/-- Nonnegativity of the capillarity weight `-(3 / 10) k² slowClosureB ε k` for `0 < ε`. -/
theorem capillarity_weight_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℝ) :
    0 ≤ -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k := by
  have hB : slowClosureB ε k < 0 := slowClosureB_neg hε k; nlinarith [sq_nonneg k]

/-- Nonpositivity of the viscous dissipation `viscCapDissipation ε y₀ t` for `0 < ε`. -/
theorem viscCapDissipation_nonpos {ε : ℝ} (hε : 0 < ε) (y₀ : ℝ → Fin 3 → ℂ) (t : ℝ) :
    viscCapDissipation ε y₀ t ≤ 0 := by
  rw [viscCapDissipation_def]; refine integral_nonpos fun k ↦ ?_
  have hA : slowClosureA ε k < 0 := slowClosureA_neg hε k
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hA.le)
    (sq_nonneg _)

private lemma continuous_slowClosureA {ε : ℝ} (hε : 0 < ε) : Continuous (slowClosureA ε) := by
  rw [show slowClosureA ε = fun k : ℝ ↦ 4 * lambdaDiff ε k / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)
    from funext (slowClosureA_eq hε)]; have hlam := continuous_lambdaDiff ε
  refine (continuous_const.mul hlam).div ((continuous_const.mul (hlam.pow 2)).add
    (continuous_const.mul (continuous_pow 2))) fun k ↦ ?_
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k); positivity

private lemma continuous_slowClosureB {ε : ℝ} (hε : 0 < ε) : Continuous (slowClosureB ε) := by
  rw [show slowClosureB ε = fun k : ℝ ↦ -4 / (3 * lambdaDiff ε k ^ 2 + 5 * k ^ 2)
    from funext (slowClosureB_eq hε)]; have hlam := continuous_lambdaDiff ε
  refine continuous_const.div ((continuous_const.mul (hlam.pow 2)).add
    (continuous_const.mul (continuous_pow 2))) fun k ↦ ?_
  have hsq : 0 < lambdaDiff ε k ^ 2 := sq_pos_of_ne_zero (lambdaDiff_ne_zero hε k); positivity

section ViscCapProof
open scoped Matrix.Norms.L2Operator

/-- Viscosity-capillarity energy balance `\eqref{visccap}` on the slow manifold (Remark 3):
for any `0 < ε` and compactly supported Hermitian `L²` initial profile `y₀` lying in
`slowManifold ε k` for all `k ≠ 0`, `viscCapEnergy ε y₀` is everywhere differentiable in `t` with
derivative `viscCapDissipation ε y₀ t`. -/
theorem viscCap_hasDerivAt {ε R : ℝ} (hε : 0 < ε) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = star (y₀ k i))
    (hy_slow : ∀ k : ℝ, k ≠ 0 → y₀ k ∈ slowManifold ε k) (t : ℝ) :
    HasDerivAt (viscCapEnergy ε y₀) (viscCapDissipation ε y₀ t) t := by
  let R' : ℝ := max R 0; have hR' : 0 ≤ R' := le_max_right R 0
  have hy_supp' : ∀ k : ℝ, R' < |k| → y₀ k = 0 :=
    fun k hk ↦ hy_supp k (lt_of_le_of_lt (le_max_left R 0) hk)
  have hy_conj' : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = starRingEnd ℂ (y₀ k i) :=
    fun k i ↦ by rw [← Complex.star_def]; exact hy_conj k i
  let F : ℝ → ℝ → ℝ := fun s k ↦ (1 / 2 : ℝ) * ((3 / 5 : ℝ) * ‖gradFreqFlow ε y₀ s k 0‖ ^ 2 +
    ‖gradFreqFlow ε y₀ s k 1‖ ^ 2) + -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k *
    ‖gradFreqFlow ε y₀ s k 0‖ ^ 2
  let F' : ℝ → ℝ → ℝ := fun s k ↦ k ^ 2 * slowClosureA ε k * ‖gradFreqFlow ε y₀ s k 1‖ ^ 2
  have hcap_int : ∀ s : ℝ, Integrable (fun k : ℝ ↦ -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k *
      ‖gradFreqFlow ε y₀ s k 0‖ ^ 2) volume := fun s ↦ by
    have h0_fr := integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hy_supp' 0 s
    have hcw : Continuous (fun k : ℝ ↦ -(3 / 10 : ℝ) * k ^ 2 * slowClosureB ε k) :=
      (continuous_const.mul (continuous_pow 2)).mul (continuous_slowClosureB hε)
    obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
      hcw.continuousOn
    refine (h0_fr.const_mul Cw).mono' (hcw.aestronglyMeasurable.mul h0_fr.aestronglyMeasurable)
      (.of_forall fun k ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]; by_cases hk : |k| ≤ R'
    · exact mul_le_mul_of_nonneg_right (hCw k (abs_le.mp hk)) (sq_nonneg _)
    · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp' (lt_of_not_ge hk), Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero, mul_zero]
      have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 ⟨by linarith, hR'⟩); positivity
  have hE_eq : ∀ s : ℝ, viscCapEnergy ε y₀ s = ∫ k : ℝ, F s k := fun s ↦ by
    have h0_fr := integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hy_supp' 0 s
    have h1_fr := integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hy_supp' 1 s
    rw [viscCapEnergy_def, integral_add ((integrable_gradSynthReal_sq (ε := ε) hR' hy₂ hy_supp'
      hy_conj' 0 s).const_mul _) (integrable_gradSynthReal_sq (ε := ε) hR' hy₂ hy_supp' hy_conj' 1
      s), integral_const_mul, integral_gradSynthReal_sq_eq hy₂ hy_supp' hy_conj' 0 s,
      integral_gradSynthReal_sq_eq hy₂ hy_supp' hy_conj' 1 s, ← integral_const_mul, ← integral_add
      (h0_fr.const_mul (3 / 5 : ℝ)) h1_fr, ← integral_const_mul, ← integral_add (((h0_fr.const_mul
      (3 / 5 : ℝ)).add h1_fr).const_mul (1 / 2 : ℝ) |> fun h ↦ by
        simpa [Pi.add_def, Pi.smul_def] using h) (hcap_int s)]
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := .of_forall fun s ↦ by
    have hm0 := (aestronglyMeasurable_gradFreqFlow (ε := ε) hy₂ s 0).norm.pow 2
    have hm1 := (aestronglyMeasurable_gradFreqFlow (ε := ε) hy₂ s 1).norm.pow 2
    exact ((hm0.const_mul _).add hm1 |>.const_mul _).add (((continuous_const.mul
      (continuous_pow 2)).mul (continuous_slowClosureB hε)).aestronglyMeasurable.mul hm0)
  have hF_int : Integrable (F t) volume := ((((integrable_gradFreqFlow_norm_sq (ε := ε) hy₂
    hy_supp' 0 t).const_mul _).add (integrable_gradFreqFlow_norm_sq (ε := ε) hy₂ hy_supp' 1
    t)).const_mul _).add (hcap_int t)
  have hF'_meas : AEStronglyMeasurable (F' t) volume := ((continuous_pow 2).mul
    (continuous_slowClosureA hε)).aestronglyMeasurable.mul ((aestronglyMeasurable_gradFreqFlow
    (ε := ε) hy₂ t 1).norm.pow 2)
  obtain ⟨Ce, hCe⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod (isCompact_Icc (a := -R')
    (b := R'))).exists_bound_of_continuousOn (continuous_exp_gradMatrix_vc ε).continuousOn
  obtain ⟨Cw, hCw⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    ((continuous_pow 2).mul (continuous_slowClosureA hε)).continuousOn
  have hCe0 : 0 ≤ Ce := (norm_nonneg _).trans (hCe (t, 0) ⟨⟨by linarith, by linarith⟩, ⟨by
    linarith, hR'⟩⟩); have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (hCw 0 ⟨by linarith, hR'⟩)
  have hB : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1),
      ‖F' s k‖ ≤ Cw * (Real.sqrt 3 * Ce) ^ 2 * ‖y₀ k‖ ^ 2 := .of_forall fun k s hs ↦ by
    dsimp only [F']; rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]; by_cases hk : |k| ≤ R'
    · have hpi : ‖gradFreqFlow ε y₀ s k 1‖ ≤ Real.sqrt 3 * Ce * ‖y₀ k‖ := by
        rw [gradFreqFlow_apply]
        exact (l2_opNorm_mulVec_pi3 _ _ 1).trans (by gcongr; exact hCe (s, k) ⟨hs, abs_le.mp hk⟩)
      calc ‖k ^ 2 * slowClosureA ε k‖ * ‖gradFreqFlow ε y₀ s k 1‖ ^ 2 ≤ Cw *
            (Real.sqrt 3 * Ce * ‖y₀ k‖) ^ 2 := mul_le_mul (hCw k (abs_le.mp hk))
            (pow_le_pow_left₀ (norm_nonneg _) hpi 2) (sq_nonneg _) hCw0
        _ = Cw * (Real.sqrt 3 * Ce) ^ 2 * ‖y₀ k‖ ^ 2 := by ring
    · rw [gradFreqFlow_eq_zero_of_lt_abs hy_supp' (lt_of_not_ge hk), Pi.zero_apply, norm_zero,
        zero_pow two_ne_zero, mul_zero]; positivity
  have hdiff : ∀ᵐ k : ℝ ∂volume, ∀ s ∈ Set.Icc (t - 1) (t + 1), HasDerivAt (F · k) (F' s k) s :=
    .of_forall fun k s _ ↦ by
      have hode := gradFreqFlow_isGradFreqODESolution ε y₀ k s
      have hp_deriv : HasDerivAt (fun r ↦ gradFreqFlow ε y₀ r k 0)
          (-((5 / 3 : ℝ) : ℂ) * Complex.I * (k : ℂ) * gradFreqFlow ε y₀ s k 1) s :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 0 : (Fin 3 → ℂ) →L[ℝ]
          ℂ).hasFDerivAt.comp_hasDerivAt s hode).congr_deriv <| by
            change (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ s k) 0 = _
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp [gradMatrix_apply]
      have hu_deriv : HasDerivAt (fun r ↦ gradFreqFlow ε y₀ r k 1)
          (-(Complex.I * (k : ℂ) * (1 - ((k ^ 2 : ℝ) : ℂ) * (slowClosureB ε k : ℂ))) *
              gradFreqFlow ε y₀ s k 0 + ((k ^ 2 : ℝ) : ℂ) * (slowClosureA ε k : ℂ) *
              gradFreqFlow ε y₀ s k 1) s := by
        refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) 1 : (Fin 3 → ℂ) →L[ℝ]
          ℂ).hasFDerivAt.comp_hasDerivAt s hode).congr_deriv ?_
        change (gradMatrix ε k *ᵥ gradFreqFlow ε y₀ s k) 1 = _
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp only [gradMatrix_apply, zero_mul,
          add_zero]
        by_cases hk : k = 0
        · subst hk; simp
        · have hmem := isGradFreqODESolution_mem_slowManifold hε hk
            (gradFreqFlow_isGradFreqODESolution ε y₀ k) (by simpa using hy_slow k hk) s
          rw [(mem_slowManifold_iff_closure hε hk _).mp hmem]; push_cast
          linear_combination -(k : ℂ) ^ 2 * (slowClosureA ε k : ℂ) *
            gradFreqFlow ε y₀ s k 1 * Complex.I_sq
      rw [show (fun r ↦ F r k) = fun r ↦ (3 / 10 : ℝ) * (1 - k ^ 2 * slowClosureB ε k) *
          ‖gradFreqFlow ε y₀ r k 0‖ ^ 2 + (1 / 2 : ℝ) * ‖gradFreqFlow ε y₀ r k 1‖ ^ 2 from
        funext fun r ↦ by dsimp [F]; ring]
      refine (((hasDerivAt_norm_sq_complex hp_deriv).const_mul ((3 / 10 : ℝ) * (1 - k ^ 2 *
        slowClosureB ε k))).add ((hasDerivAt_norm_sq_complex hu_deriv).const_mul
        (1 / 2 : ℝ))).congr_deriv ?_
      dsimp only [F']; rw [show ‖gradFreqFlow ε y₀ s k 1‖ ^ 2 = (gradFreqFlow ε y₀ s k 1).re *
        (gradFreqFlow ε y₀ s k 1).re + (gradFreqFlow ε y₀ s k 1).im *
        (gradFreqFlow ε y₀ s k 1).im from by rw [Complex.sq_norm, Complex.normSq_apply]]
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]; ring
  rw [funext hE_eq, viscCapDissipation_def]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds (by linarith) (by linarith))
    hF_meas hF_int hF'_meas hB (((memLp_two_iff_integrable_sq_norm hy₂.aestronglyMeasurable).mp
    hy₂).const_mul _) hdiff).2

end ViscCapProof

/-- On the slow manifold, `viscCapEnergy ε y₀` is monotonically nonincreasing in time `t`. -/
theorem viscCap_antitone {ε R : ℝ} (hε : 0 < ε) {y₀ : ℝ → Fin 3 → ℂ}
    (hy₂ : MemLp y₀ 2 volume) (hy_supp : ∀ k : ℝ, R < |k| → y₀ k = 0)
    (hy_conj : ∀ k : ℝ, ∀ i : Fin 3, y₀ (-k) i = star (y₀ k i))
    (hy_slow : ∀ k : ℝ, k ≠ 0 → y₀ k ∈ slowManifold ε k) : Antitone (viscCapEnergy ε y₀) :=
  antitone_of_deriv_nonpos (fun t ↦ (viscCap_hasDerivAt hε hy₂ hy_supp hy_conj hy_slow
    t).differentiableAt) fun t ↦ (viscCap_hasDerivAt hε hy₂ hy_supp hy_conj hy_slow t).deriv ▸
    viscCapDissipation_nonpos hε y₀ t

end ViscosityCapillarity

end Papers.arxiv_2508_17370

end
