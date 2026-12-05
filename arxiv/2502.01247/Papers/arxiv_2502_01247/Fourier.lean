module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Khalfaoui-Hassani, Stefan
   Kesselheim, "Polynomial, trigonometric, and tropical activations", arXiv:2502.01247 (v3),
   https://arxiv.org/abs/2502.01247v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CantorUniqueness.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2502_01247.Basic
public import TauCeti.Analysis.SpecialFunctions.BesselI
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Variance-Preserving Initialization for Fourier Activations

Formalization of Section 3.3, Section 3.5, and Appendix D (`appendix:fourier`) of *Polynomial,
trigonometric, and tropical activations* (`arXiv:2502.01247v3`), under standard Lean axioms:
`fourierActivation`, `fourierActivationAmpPhase`, `fourierActivationScaled` (and
`Fourier.trigPartialSum` bridge); repaired orthogonality (`property:fourier_ortho`) with
counterexamples; forward/backward moments and repaired `√2` Lipschitz bounds with
counterexamples; and `fourier_moments_eq_iff`, `fourier_variance_preserving`,
`tendsto_fourierNormCoeff_moments`, `tendsto_fourierNormCoeff_gains`,
`tendsto_fourierAllOnesNorm_gains`, `fourierActivationAmpPhase_normCoeff_gains`, and
`U(-π, π)` / `U(-√3, √3)` gain-factor counterexamples (`thm:fourier`, `coro:fourier`,
Section 3.5, Appendix D).
-/

public section

namespace Papers.arxiv_2502_01247

open Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

/-! ### 1. Fourier Activation and Amplitude-Phase Equivalence -/

/-- Frequency-rescaled truncated Fourier activation on `(-l, l)` (`eq:fourier_final`). -/
noncomputable def fourierActivationScaled (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.Icc 1 n, (a k * Real.cos ((k : ℝ) * π * x / l) +
    b k * Real.sin ((k : ℝ) * π * x / l)) / (k.factorial : ℝ)

/-- Definitional equality for `fourierActivationScaled`. -/
theorem fourierActivationScaled_def (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) :
    fourierActivationScaled l n a b = fun x : ℝ => a 0 + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * π * x / l) +
        b k * Real.sin ((k : ℝ) * π * x / l)) / (k.factorial : ℝ) := by rfl

/-- Pointwise evaluation equality for `fourierActivationScaled`. -/
@[simp]
theorem fourierActivationScaled_apply (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierActivationScaled l n a b x = a 0 + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * π * x / l) +
        b k * Real.sin ((k : ℝ) * π * x / l)) / (k.factorial : ℝ) := by rfl

/-- Truncated Fourier activation of degree `n` (`def:fourier_main`, `def:fourier`). -/
noncomputable def fourierActivation (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.Icc 1 n,
    (a k * Real.cos ((k : ℝ) * x) + b k * Real.sin ((k : ℝ) * x)) / (k.factorial : ℝ)

/-- Definitional equality for `fourierActivation`. -/
theorem fourierActivation_def (n : ℕ) (a b : ℕ → ℝ) :
    fourierActivation n a b = fun x : ℝ => a 0 + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * x) +
        b k * Real.sin ((k : ℝ) * x)) / (k.factorial : ℝ) := by rfl

/-- Pointwise evaluation equality for `fourierActivation`. -/
@[simp]
theorem fourierActivation_apply (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierActivation n a b x = a 0 + ∑ k ∈ Finset.Icc 1 n,
      (a k * Real.cos ((k : ℝ) * x) +
        b k * Real.sin ((k : ℝ) * x)) / (k.factorial : ℝ) := by rfl

/-- At `l = π`, `fourierActivationScaled` reduces to `fourierActivation`. -/
theorem fourierActivationScaled_pi (n : ℕ) (a b : ℕ → ℝ) :
    fourierActivationScaled π n a b = fourierActivation n a b := by
  ext x; simp only [fourierActivationScaled_apply, fourierActivation_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (k : ℝ) * π * x / π = (k : ℝ) * x by field_simp [Real.pi_ne_zero]]

/-- `fourierActivationScaled` expressed as a trigonometric partial sum via
`Fourier.trigPartialSum`. -/
theorem fourierActivationScaled_eq_trigPartialSum (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    fourierActivationScaled l n a b x = Fourier.trigPartialSum l (2 * a 0)
      (fun k => a k / (k.factorial : ℝ)) (fun k => b k / (k.factorial : ℝ)) n x := by
  rw [fourierActivationScaled_apply, Fourier.trigPartialSum_def,
    show 2 * a 0 / 2 = a 0 by ring]
  exact congrArg (a 0 + ·) (Finset.sum_congr rfl fun k _ => by ring)

/-- Amplitude-phase form of the truncated Fourier activation (Section 3.5). -/
noncomputable def fourierActivationAmpPhase (n : ℕ) (a f φ : ℕ → ℝ) (x : ℝ) : ℝ :=
  a 0 + Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 n, a k * Real.cos (f k * x - φ k) / (k.factorial : ℝ)

/-- Definitional equality for `fourierActivationAmpPhase`. -/
theorem fourierActivationAmpPhase_def (n : ℕ) (a f φ : ℕ → ℝ) :
    fourierActivationAmpPhase n a f φ = fun x : ℝ => a 0 + Real.sqrt 2 *
      ∑ k ∈ Finset.Icc 1 n, a k * Real.cos (f k * x - φ k) / (k.factorial : ℝ) := by rfl

/-- Pointwise evaluation equality for `fourierActivationAmpPhase`. -/
@[simp]
theorem fourierActivationAmpPhase_apply (n : ℕ) (a f φ : ℕ → ℝ) (x : ℝ) :
    fourierActivationAmpPhase n a f φ x = a 0 + Real.sqrt 2 *
      ∑ k ∈ Finset.Icc 1 n, a k * Real.cos (f k * x - φ k) / (k.factorial : ℝ) := by rfl

/-- Amplitude-phase equality when `f_k = k` and `φ_k = π / 4` (Section 3.5). -/
theorem fourierActivationAmpPhase_eq_fourierActivation {n : ℕ} {a f φ : ℕ → ℝ}
    (hf : ∀ k ∈ Finset.Icc 1 n, f k = (k : ℝ)) (hφ : ∀ k ∈ Finset.Icc 1 n, φ k = π / 4)
    (x : ℝ) : fourierActivationAmpPhase n a f φ x = fourierActivation n a a x := by
  simp only [fourierActivationAmpPhase_apply, fourierActivation_apply, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hf k hk, hφ k hk, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 * (a k * (Real.cos ((k : ℝ) * x) * (Real.sqrt 2 / 2) +
          Real.sin ((k : ℝ) * x) * (Real.sqrt 2 / 2)) / (k.factorial : ℝ))
      = a k * ((Real.sqrt 2 * Real.sqrt 2) / 2) *
          (Real.cos ((k : ℝ) * x) + Real.sin ((k : ℝ) * x)) / (k.factorial : ℝ) := by ring
    _ = (a k * Real.cos ((k : ℝ) * x) + a k * Real.sin ((k : ℝ) * x)) /
          (k.factorial : ℝ) := by rw [h2]; ring

/-- `fourierActivationScaled` is differentiable everywhere. -/
@[fun_prop]
theorem differentiable_fourierActivationScaled (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) :
    Differentiable ℝ (fourierActivationScaled l n a b) := by
  rw [fourierActivationScaled_def]; fun_prop

/-- `fourierActivationScaled` is continuous everywhere. -/
@[fun_prop]
theorem continuous_fourierActivationScaled (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) :
    Continuous (fourierActivationScaled l n a b) :=
  (differentiable_fourierActivationScaled l n a b).continuous

/-- `fourierActivation` is differentiable everywhere. -/
@[fun_prop]
theorem differentiable_fourierActivation (n : ℕ) (a b : ℕ → ℝ) :
    Differentiable ℝ (fourierActivation n a b) := by
  rw [← fourierActivationScaled_pi]; exact differentiable_fourierActivationScaled π n a b

/-- `fourierActivation` is continuous everywhere. -/
@[fun_prop]
theorem continuous_fourierActivation (n : ℕ) (a b : ℕ → ℝ) :
    Continuous (fourierActivation n a b) :=
  (differentiable_fourierActivation n a b).continuous

/-! ### 2. Trigonometric Orthogonality (`property:fourier_ortho`) -/

/-- Repaired cosine orthogonality on `[-π, π]` for `1 ≤ m, 1 ≤ n`. -/
theorem integral_cos_mul_cos_Icc_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in -π..π, Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) = if m = n then π else 0 := by
  have h := Fourier.integral_cos_mul_cos_Icc Real.pi_ne_zero m n
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte] at h
  refine Eq.trans ?_ h; congr 1 with x
  rw [show (m : ℝ) * x = (m : ℝ) * π * x / π by field_simp [Real.pi_ne_zero],
    show (n : ℝ) * x = (n : ℝ) * π * x / π by field_simp [Real.pi_ne_zero]]

/-- Repaired sine orthogonality on `[-π, π]` for `1 ≤ m, 1 ≤ n`. -/
theorem integral_sin_mul_sin_Icc_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in -π..π, Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) = if m = n then π else 0 := by
  have h := Fourier.integral_sin_mul_sin_Icc Real.pi_ne_zero m n
  simp only [Nat.pos_iff_ne_zero.mp hn, ↓reduceIte] at h
  refine Eq.trans ?_ h; congr 1 with x
  rw [show (m : ℝ) * x = (m : ℝ) * π * x / π by field_simp [Real.pi_ne_zero],
    show (n : ℝ) * x = (n : ℝ) * π * x / π by field_simp [Real.pi_ne_zero]]

/-- Cosine-sine orthogonality on `[-π, π]` holds for all `m, n : ℤ`. -/
theorem integral_cos_mul_sin_Icc_int (m n : ℤ) :
    ∫ x in -π..π, Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) = 0 := by
  have h_nat (j k : ℕ) : ∫ x in -π..π, Real.cos ((j : ℝ) * x) * Real.sin ((k : ℝ) * x) = 0 := by
    refine Eq.trans ?_ (Fourier.integral_cos_mul_sin_Icc Real.pi_ne_zero j k); congr 1 with x
    rw [show (j : ℝ) * x = (j : ℝ) * π * x / π by field_simp [Real.pi_ne_zero],
      show (k : ℝ) * x = (k : ℝ) * π * x / π by field_simp [Real.pi_ne_zero]]
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩ <;>
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using h_nat j k
  · simp [neg_mul, Real.sin_neg, mul_neg, intervalIntegral.integral_neg, h_nat j k]
  · simp [neg_mul, Real.cos_neg, h_nat j k]
  · simp [neg_mul, Real.cos_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg, h_nat j k]

/-- Counterexample to `property:fourier_ortho` at `m = 0, n = 0`: cosine integral is `2 * π ≠ π`
and sine integral is `0 ≠ π`. -/
theorem fourier_ortho_counterexample_zero :
    (∫ x in -π..π, Real.cos (((0 : ℤ) : ℝ) * x) * Real.cos (((0 : ℤ) : ℝ) * x) = 2 * π ∧
      ∫ x in -π..π, Real.cos (((0 : ℤ) : ℝ) * x) * Real.cos (((0 : ℤ) : ℝ) * x) ≠ π) ∧
    (∫ x in -π..π, Real.sin (((0 : ℤ) : ℝ) * x) * Real.sin (((0 : ℤ) : ℝ) * x) = 0 ∧
      ∫ x in -π..π, Real.sin (((0 : ℤ) : ℝ) * x) * Real.sin (((0 : ℤ) : ℝ) * x) ≠ π) := by
  have hcos : ∫ x in -π..π, Real.cos (((0 : ℤ) : ℝ) * x) * Real.cos (((0 : ℤ) : ℝ) * x) =
      2 * π := by
    simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  have hsin : ∫ x in -π..π, Real.sin (((0 : ℤ) : ℝ) * x) * Real.sin (((0 : ℤ) : ℝ) * x) =
      0 := by simp
  exact ⟨⟨hcos, by rw [hcos]; linarith [Real.pi_pos]⟩,
    ⟨hsin, Real.pi_ne_zero.symm ∘ Eq.trans hsin.symm⟩⟩

/-- Counterexample to `property:fourier_ortho` at `m = -1, n = 1`: cosine integral is `π ≠ 0`
and sine integral is `-π ≠ 0`. -/
theorem fourier_ortho_counterexample_neg :
    (∫ x in -π..π, Real.cos (((-1 : ℤ) : ℝ) * x) * Real.cos (((1 : ℤ) : ℝ) * x) = π ∧
      ∫ x in -π..π, Real.cos (((-1 : ℤ) : ℝ) * x) * Real.cos (((1 : ℤ) : ℝ) * x) ≠ 0) ∧
    (∫ x in -π..π, Real.sin (((-1 : ℤ) : ℝ) * x) * Real.sin (((1 : ℤ) : ℝ) * x) = -π ∧
      ∫ x in -π..π, Real.sin (((-1 : ℤ) : ℝ) * x) * Real.sin (((1 : ℤ) : ℝ) * x) ≠ 0) := by
  have hcos1 := integral_cos_mul_cos_Icc_nat (m := 1) (n := 1) le_rfl le_rfl
  have hsin1 := integral_sin_mul_sin_Icc_nat (m := 1) (n := 1) le_rfl le_rfl
  simp only [Nat.cast_one, one_mul, ↓reduceIte] at hcos1 hsin1
  have hcos : ∫ x in -π..π, Real.cos (((-1 : ℤ) : ℝ) * x) * Real.cos (((1 : ℤ) : ℝ) * x) = π := by
    simpa [Real.cos_neg] using hcos1
  have hsin : ∫ x in -π..π, Real.sin (((-1 : ℤ) : ℝ) * x) * Real.sin (((1 : ℤ) : ℝ) * x) =
      -π := by simpa [Real.sin_neg, intervalIntegral.integral_neg] using congrArg Neg.neg hsin1
  exact ⟨⟨hcos, by rw [hcos]; exact Real.pi_ne_zero⟩,
    ⟨hsin, by rw [hsin]; exact neg_ne_zero.mpr Real.pi_ne_zero⟩⟩

/-! ### 3. Forward Moment, Derivative, Lipschitz Bound, and Backward Moment -/

private noncomputable def trigPoly (l c₀ : ℝ) (c d : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  c₀ + ∑ k ∈ Finset.Icc 1 n,
    (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l))

private theorem intervalIntegral_trigPoly {l : ℝ} (hl : l ≠ 0) (c₀ : ℝ) (c d : ℕ → ℝ) (n : ℕ) :
    ∫ x in (-l)..l, trigPoly l c₀ c d n x = 2 * l * c₀ := by
  unfold trigPoly
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-l) l :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint _ (by fun_prop)),
    intervalIntegral.integral_finsetSum fun k _ => hint _ (by fun_prop)]
  have hsum : ∑ k ∈ Finset.Icc 1 n, ∫ x in (-l)..l, (c k * Real.cos ((k : ℝ) * π * x / l) +
      d k * Real.sin ((k : ℝ) * π * x / l)) = 0 := Finset.sum_eq_zero fun k hk => by
    have hk_ne : (k : ℤ) ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show ∫ x in (-l)..l, Real.cos ((k : ℝ) * π * x / l) = 0 from by
        simpa using Fourier.integral_cos_int_mul_pi_div hl hk_ne,
      show ∫ x in (-l)..l, Real.sin ((k : ℝ) * π * x / l) = 0 from by
        simpa using Fourier.integral_sin_int_mul_pi_div hl (k : ℤ)]
    ring
  rw [hsum, add_zero]; simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem integral_uniformMeasure_trigPoly_sq {l : ℝ} (hl : 0 < l)
    (c₀ : ℝ) (c d : ℕ → ℝ) (n : ℕ) :
    ∫ x, (trigPoly l c₀ c d n x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-l) l =
      c₀ ^ 2 + (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((c k) ^ 2 + (d k) ^ 2) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : -l ≤ l)]
  let S : ℝ → ℝ := fun x => ∑ k ∈ Finset.Icc 1 n,
    (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l))
  have hint : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-l) l :=
    fun f hf => hf.intervalIntegrable _ _
  have hS_int : ∫ x in (-l)..l, S x = 0 := by
    simpa [trigPoly, S] using intervalIntegral_trigPoly hl.ne' 0 c d n
  have h_pair (j k : ℕ) (hk : k ∈ Finset.Icc 1 n) : ∫ x in (-l)..l,
      (c j * Real.cos ((j : ℝ) * π * x / l) + d j * Real.sin ((j : ℝ) * π * x / l)) *
        (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l)) =
      if k = j then ((c j) ^ 2 + (d j) ^ 2) * l else 0 := by
    have h_prod (x : ℝ) :
        (c j * Real.cos ((j : ℝ) * π * x / l) + d j * Real.sin ((j : ℝ) * π * x / l)) *
          (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l)) =
          (c j * c k * (Real.cos ((j : ℝ) * π * x / l) * Real.cos ((k : ℝ) * π * x / l)) +
            c j * d k * (Real.cos ((j : ℝ) * π * x / l) * Real.sin ((k : ℝ) * π * x / l))) +
          (d j * c k * (Real.cos ((k : ℝ) * π * x / l) * Real.sin ((j : ℝ) * π * x / l)) +
            d j * d k *
              (Real.sin ((j : ℝ) * π * x / l) * Real.sin ((k : ℝ) * π * x / l))) := by ring
    simp_rw [h_prod]
    rw [intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
      intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
      intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      Fourier.integral_cos_mul_cos_Icc hl.ne' j k, Fourier.integral_cos_mul_sin_Icc hl.ne' j k,
      Fourier.integral_cos_mul_sin_Icc hl.ne' k j, Fourier.integral_sin_mul_sin_Icc hl.ne' j k]
    have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    simp only [hk0, ↓reduceIte, mul_zero, add_zero, zero_add]
    rcases eq_or_ne k j with rfl | hkj
    · simp; ring
    · simp [Ne.symm hkj, hkj]
  have hS_sq : ∫ x in (-l)..l, (S x) ^ 2 = l * ∑ k ∈ Finset.Icc 1 n, ((c k) ^ 2 + (d k) ^ 2) := by
    have h_exp (x : ℝ) : (S x) ^ 2 = ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (c j * Real.cos ((j : ℝ) * π * x / l) + d j * Real.sin ((j : ℝ) * π * x / l)) *
          (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l)) := by
      dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    simp_rw [h_exp]; rw [intervalIntegral.integral_finsetSum fun j _ => hint _ (by fun_prop)]
    have h_inner : ∀ j ∈ Finset.Icc 1 n, ∫ x in (-l)..l, (∑ k ∈ Finset.Icc 1 n,
        (c j * Real.cos ((j : ℝ) * π * x / l) + d j * Real.sin ((j : ℝ) * π * x / l)) *
          (c k * Real.cos ((k : ℝ) * π * x / l) + d k * Real.sin ((k : ℝ) * π * x / l))) =
        ((c j) ^ 2 + (d j) ^ 2) * l := fun j hj => by
      rw [intervalIntegral.integral_finsetSum fun k _ => hint _ (by fun_prop),
        Finset.sum_congr rfl (h_pair j · ·), Finset.sum_ite_eq']; simp [hj]
    rw [Finset.sum_congr rfl h_inner, ← Finset.sum_mul, mul_comm]
  have h_total : ∫ x in (-l)..l, (trigPoly l c₀ c d n x) ^ 2 =
      2 * l * c₀ ^ 2 + l * ∑ k ∈ Finset.Icc 1 n, ((c k) ^ 2 + (d k) ^ 2) := by
    simp_rw [show ∀ x, (trigPoly l c₀ c d n x) ^ 2 = c₀ ^ 2 + (2 * c₀ * S x + (S x) ^ 2) from
      fun x => by have ht : trigPoly l c₀ c d n x = c₀ + S x := rfl; rw [ht]; ring]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint _ (by fun_prop)),
      intervalIntegral.integral_add (hint _ (by fun_prop)) (hint _ (by fun_prop)),
      intervalIntegral.integral_const_mul, hS_int, mul_zero, zero_add, hS_sq]
    simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [h_total, smul_eq_mul]; field_simp [hl.ne']; ring

/-- Forward second moment of `fourierActivationScaled` under `U(-l, l)` (`0 < l`):
independent of `l` (Remark in Appendix D). -/
theorem fourierActivationScaled_sq_integral {l : ℝ} (hl : 0 < l) (n : ℕ) (a b : ℕ → ℝ) :
    ∫ x, (fourierActivationScaled l n a b x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-l) l =
      (a 0) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / ((k.factorial : ℝ) ^ 2) := by
  have h_eq : fourierActivationScaled l n a b =
      trigPoly l (a 0) (fun k => a k / (k.factorial : ℝ))
        (fun k => b k / (k.factorial : ℝ)) n := by
    ext x; simp only [fourierActivationScaled_apply, trigPoly]; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h_eq, integral_uniformMeasure_trigPoly_sq hl]
  congr 2; exact Finset.sum_congr rfl fun k _ => by ring

/-- Forward second moment of `fourierActivation` under `U(-π, π)` (`prop:fourier_forward_gain`). -/
theorem fourierActivation_sq_integral (n : ℕ) (a b : ℕ → ℝ) :
    ∫ x, (fourierActivation n a b x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-π) π =
      (a 0) ^ 2 +
        (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / ((k.factorial : ℝ) ^ 2) := by
  rw [← fourierActivationScaled_pi]; exact fourierActivationScaled_sq_integral Real.pi_pos n a b

/-- Derivative of `fourierActivationScaled` (Appendix D). -/
theorem deriv_fourierActivationScaled (l : ℝ) (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    deriv (fourierActivationScaled l n a b) x = (π / l) * ∑ k ∈ Finset.Icc 1 n,
      (-a k * Real.sin ((k : ℝ) * π * x / l) +
        b k * Real.cos ((k : ℝ) * π * x / l)) / ((k - 1).factorial : ℝ) := by
  have h_term : ∀ k ∈ Finset.Icc 1 n, HasDerivAt
      (fun y : ℝ => (a k * Real.cos ((k : ℝ) * π * y / l) +
        b k * Real.sin ((k : ℝ) * π * y / l)) / (k.factorial : ℝ))
      ((π / l) * (-a k * Real.sin ((k : ℝ) * π * x / l) +
        b k * Real.cos ((k : ℝ) * π * x / l)) / ((k - 1).factorial : ℝ)) x := by
    intro k hk
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have h_lin : HasDerivAt (fun y : ℝ => (k : ℝ) * π * y / l) ((k : ℝ) * π / l) x := by
      simpa using ((hasDerivAt_id x).const_mul ((k : ℝ) * π)).div_const l
    have hd : (a k * (-Real.sin ((k : ℝ) * π * x / l) * ((k : ℝ) * π / l)) +
        b k * (Real.cos ((k : ℝ) * π * x / l) * ((k : ℝ) * π / l))) / (k.factorial : ℝ) =
        (π / l) * (-a k * Real.sin ((k : ℝ) * π * x / l) +
          b k * Real.cos ((k : ℝ) * π * x / l)) / ((k - 1).factorial : ℝ) := by
      have h_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred hk_pos.ne').symm
      rw [h_fac]; field_simp [Nat.cast_ne_zero.mpr hk_pos.ne']
    rw [← hd]
    exact (((Real.hasDerivAt_cos ((k : ℝ) * π * x / l)).comp x h_lin).const_mul (a k) |>.add
      (((Real.hasDerivAt_sin ((k : ℝ) * π * x / l)).comp x h_lin).const_mul (b k))).div_const _
  have h_all : HasDerivAt (fourierActivationScaled l n a b)
      (∑ k ∈ Finset.Icc 1 n, (π / l) * (-a k * Real.sin ((k : ℝ) * π * x / l) +
        b k * Real.cos ((k : ℝ) * π * x / l)) / ((k - 1).factorial : ℝ)) x := by
    rw [fourierActivationScaled_def]; exact (HasDerivAt.fun_sum h_term).const_add (a 0)
  rw [h_all.deriv, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

/-- Derivative of `fourierActivation` (Appendix D). -/
theorem deriv_fourierActivation (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    deriv (fourierActivation n a b) x = ∑ k ∈ Finset.Icc 1 n,
      (-a k * Real.sin ((k : ℝ) * x) +
        b k * Real.cos ((k : ℝ) * x)) / ((k - 1).factorial : ℝ) := by
  rw [← fourierActivationScaled_pi, deriv_fourierActivationScaled,
    div_self Real.pi_ne_zero, one_mul]
  exact Finset.sum_congr rfl fun k _ => by
    rw [show (k : ℝ) * π * x / π = (k : ℝ) * x by field_simp [Real.pi_ne_zero]]

private theorem abs_neg_mul_sin_add_mul_cos_le (a b θ : ℝ) :
    |-a * Real.sin θ + b * Real.cos θ| ≤ Real.sqrt 2 * max |a| |b| := by
  let M : ℝ := max |a| |b|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  have ha : a ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) (le_max_left _ _) 2
  have hb : b ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) (le_max_right _ _) 2
  have h_sq : (-a * Real.sin θ + b * Real.cos θ) ^ 2 ≤ (Real.sqrt 2 * M) ^ 2 := by
    have h_id : (-a * Real.sin θ + b * Real.cos θ) ^ 2 + (a * Real.cos θ + b * Real.sin θ) ^ 2 =
        (a ^ 2 + b ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    have h1 : (-a * Real.sin θ + b * Real.cos θ) ^ 2 ≤ a ^ 2 + b ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; nlinarith [sq_nonneg (a * Real.cos θ + b * Real.sin θ)]
    have h3 : (Real.sqrt 2 * M) ^ 2 = 2 * M ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' h_sq (by positivity))

private theorem sum_Icc_one_pred (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f (k - 1) = ∑ j ∈ Finset.range n, f j := by
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
  · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro j hj; rw [Finset.mem_range] at hj
    exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro k _; rfl

private theorem sum_Icc_one_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) :=
  (Finset.sum_congr rfl fun k hk => by
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1]).symm.trans
    (sum_Icc_one_pred n (fun j => f (j + 1)))

private theorem sum_inv_factorial_le_exp_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ)⁻¹ ≤ Real.exp 1 := by
  rw [sum_Icc_one_pred n (fun j => (j.factorial : ℝ)⁻¹)]
  have h_sum : HasSum (fun j : ℕ => (j.factorial : ℝ)⁻¹) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)
  exact sum_le_hasSum (Finset.range n) (fun j _ => by positivity) h_sum

/-- Repaired sharp derivative bound for `fourierActivation` restoring `√2` (Appendix D). -/
theorem abs_deriv_fourierActivation_le (n : ℕ) (a b : ℕ → ℝ) (x : ℝ) :
    let M : ℝ := (((Finset.Icc 1 n).sup fun k => max ‖a k‖₊ ‖b k‖₊ : ℝ≥0) : ℝ)
    |deriv (fourierActivation n a b) x| ≤
        Real.sqrt 2 * M * ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ)⁻¹ ∧
      Real.sqrt 2 * M * ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ)⁻¹ ≤
        Real.sqrt 2 * Real.exp 1 * M := by
  intro M
  have hM : ∀ k ∈ Finset.Icc 1 n, max |a k| |b k| ≤ M := fun k hk => by
    exact_mod_cast Finset.le_sup (f := fun k => max ‖a k‖₊ ‖b k‖₊) hk
  refine ⟨?_, ?_⟩
  · rw [deriv_fourierActivation]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k - 1).factorial : ℝ)),
      div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      ((abs_neg_mul_sin_add_mul_cos_le (a k) (b k) ((k : ℝ) * x)).trans
        (mul_le_mul_of_nonneg_left (hM k hk) (Real.sqrt_nonneg 2))) (by positivity)
  · calc Real.sqrt 2 * M * ∑ k ∈ Finset.Icc 1 n, ((k - 1).factorial : ℝ)⁻¹
        ≤ Real.sqrt 2 * M * Real.exp 1 :=
          mul_le_mul_of_nonneg_left (sum_inv_factorial_le_exp_one n) (by positivity)
      _ = Real.sqrt 2 * Real.exp 1 * M := by ring

/-- Global Lipschitz continuity of `fourierActivation` (Appendix D). -/
theorem lipschitzWith_fourierActivation (n : ℕ) (a b : ℕ → ℝ) :
    LipschitzWith ⟨Real.sqrt 2 * Real.exp 1 *
      (((Finset.Icc 1 n).sup fun k => max ‖a k‖₊ ‖b k‖₊ : ℝ≥0) : ℝ), by positivity⟩
      (fourierActivation n a b) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_fourierActivation n a b) fun x => ?_
  refine NNReal.coe_le_coe.mp ?_; rw [coe_nnNorm, Real.norm_eq_abs]
  exact (abs_deriv_fourierActivation_le n a b x).1.trans (abs_deriv_fourierActivation_le n a b x).2

/-- Counterexample to the derivative bound in Appendix D without `√2`: for `n = 1`,
`a_1 = -1`, `b_1 = 1`, and `x = π / 4`, `|F'(π / 4)| = √2 > 1`. -/
theorem fourier_lip_counterexample :
    let a : ℕ → ℝ := fun k => if k = 1 then -1 else 0
    let b : ℕ → ℝ := fun k => if k = 1 then 1 else 0
    |deriv (fourierActivation 1 a b) (π / 4)| = Real.sqrt 2 ∧
      (1 : ℝ) < |deriv (fourierActivation 1 a b) (π / 4)| := by
  intro a b
  have h_deriv : deriv (fourierActivation 1 a b) (π / 4) = Real.sqrt 2 := by
    rw [deriv_fourierActivation]
    simp only [Finset.Icc_self, Finset.sum_singleton, a, b, ↓reduceIte, Nat.cast_one, one_mul,
      neg_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]; norm_num
  have h_abs : |deriv (fourierActivation 1 a b) (π / 4)| = Real.sqrt 2 := by
    rw [h_deriv, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact ⟨h_abs, by rw [h_abs]; exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)⟩

/-- Counterexample showing even the outer `e * M` bound of Appendix D fails without `√2`:
for `n = 3`, `x = π / 4`, `max |a_k| |b_k| ≤ 1` yet `|F'(π / 4)| = 1 + (3/2) * √2 > exp 1`. -/
theorem fourier_lip_counterexample_exp :
    let a : ℕ → ℝ := fun k => if k = 1 ∨ k = 2 ∨ k = 3 then -1 else 0
    let b : ℕ → ℝ := fun k => if k = 1 then 1 else if k = 3 then -1 else 0
    (∀ k ∈ Finset.Icc 1 3, max |a k| |b k| ≤ 1) ∧
      Real.exp 1 < |deriv (fourierActivation 3 a b) (π / 4)| := by
  intro a b
  refine ⟨fun k _ => by dsimp only [a, b]; split_ifs <;> norm_num, ?_⟩
  have h_deriv : deriv (fourierActivation 3 a b) (π / 4) = 1 + (3 / 2 : ℝ) * Real.sqrt 2 := by
    rw [deriv_fourierActivation, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, a, b, ↓reduceIte,
      Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [show (2 : ℝ) * (π / 4) = π / 2 by ring, show (3 : ℝ) * (π / 4) = π - π / 4 by ring,
      Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_four, Real.cos_pi_div_four]; norm_num [Nat.factorial]; ring
  rw [h_deriv, abs_of_nonneg (by positivity)]
  have hsqrt : (14 / 10 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith [Real.exp_one_lt_d9]

/-- Backward second moment of `fourierActivationScaled` under `U(-l, l)` (`0 < l`). -/
theorem deriv_fourierActivationScaled_sq_integral {l : ℝ} (hl : 0 < l) (n : ℕ) (a b : ℕ → ℝ) :
    ∫ x, (deriv (fourierActivationScaled l n a b) x) ^ 2
        ∂TauCeti.Probability.uniformMeasure (-l) l =
      (π / l) ^ 2 * ((1 / 2) *
        ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / (((k - 1).factorial : ℝ) ^ 2)) := by
  have h_eq : deriv (fourierActivationScaled l n a b) =
      trigPoly l 0 (fun k => (π / l) * b k / ((k - 1).factorial : ℝ))
        (fun k => -((π / l) * a k / ((k - 1).factorial : ℝ))) n := by
    ext x; rw [deriv_fourierActivationScaled, trigPoly, zero_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h_eq, integral_uniformMeasure_trigPoly_sq hl, zero_pow two_ne_zero, zero_add, mul_left_comm]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring

/-- Backward second moment of `fourierActivation` under `U(-π, π)`
(`prop:fourier_backward_gain`). -/
theorem deriv_fourierActivation_sq_integral (n : ℕ) (a b : ℕ → ℝ) :
    ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-π) π =
      (1 / 2) *
        ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / (((k - 1).factorial : ℝ) ^ 2) := by
  rw [← fourierActivationScaled_pi, deriv_fourierActivationScaled_sq_integral Real.pi_pos,
    div_self Real.pi_ne_zero, one_pow, one_mul]

/-! ### 4. Moment Equality, Theorem `thm:fourier`, Corollary `coro:fourier`, and Rescaling -/

/-- Moment equality criterion (`prop:fourier_equality`, `iclr2026_conference.tex:973-979`). -/
theorem fourier_moments_eq_iff (n : ℕ) (a b : ℕ → ℝ) :
    (∫ x, (fourierActivation n a b x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-π) π =
      ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂TauCeti.Probability.uniformMeasure (-π) π) ↔
    (a 0) ^ 2 = (1 / 2) * ∑ k ∈ Finset.Icc 1 n,
      (((k : ℝ) ^ 2 - 1) / ((k.factorial : ℝ) ^ 2)) * ((a k) ^ 2 + (b k) ^ 2) := by
  rw [fourierActivation_sq_integral, deriv_fourierActivation_sq_integral]
  have h_diff :
      (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / (((k - 1).factorial : ℝ) ^ 2) -
        (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / ((k.factorial : ℝ) ^ 2) =
      (1 / 2) * ∑ k ∈ Finset.Icc 1 n,
        (((k : ℝ) ^ 2 - 1) / ((k.factorial : ℝ) ^ 2)) * ((a k) ^ 2 + (b k) ^ 2) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
    have h_fac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hk_pos.ne').symm
    rw [h_fac]
    field_simp [Nat.cast_ne_zero.mpr hk_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((k - 1).factorial : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Variance-preserving cosine coefficient initialization `a_k` for degree `n` (`thm:fourier`). -/
noncomputable def fourierInitCoeff (n k : ℕ) : ℝ :=
  if k = 0 then Real.sqrt (1 - 1 / ((n.factorial : ℝ) ^ 2)) else 1

/-- Definitional equality for `fourierInitCoeff`. -/
theorem fourierInitCoeff_def (n : ℕ) : fourierInitCoeff n = fun k : ℕ =>
    if k = 0 then Real.sqrt (1 - 1 / ((n.factorial : ℝ) ^ 2)) else 1 := by rfl

/-- Pointwise evaluation equality for `fourierInitCoeff`. -/
@[simp]
theorem fourierInitCoeff_apply (n k : ℕ) : fourierInitCoeff n k =
    if k = 0 then Real.sqrt (1 - 1 / ((n.factorial : ℝ) ^ 2)) else 1 := by rfl

/-- Second moments under `U(-π, π)` for `fourierInitCoeff n` and `b = 1` (`thm:fourier`). -/
theorem fourier_moments_eq_sum (n : ℕ) :
    let a := fourierInitCoeff n
    let b : ℕ → ℝ := fun _ => 1
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    ∫ x, (fourierActivation n a b x) ^ 2 ∂μ = ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ ∧
      ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ =
        ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ := by
  intro a b μ
  have hn_pos : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have h1 : 1 / ((n.factorial : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
  have ha0 : (a 0) ^ 2 = 1 - 1 / ((n.factorial : ℝ) ^ 2) := by
    simp only [a, fourierInitCoeff_apply, ↓reduceIte, Real.sq_sqrt (sub_nonneg.mpr h1)]
  have h_bwd : ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ := by
    rw [deriv_fourierActivation_sq_integral,
      show ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / (((k - 1).factorial : ℝ) ^ 2) =
          2 * ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ from by
        rw [← sum_Icc_one_pred n (fun j => ((j.factorial : ℝ) ^ 2)⁻¹), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        simp only [a, b, fourierInitCoeff_apply, hk0, ↓reduceIte]; ring]
    ring
  have h_fwd : ∫ x, (fourierActivation n a b x) ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ := by
    rw [fourierActivation_sq_integral, ha0,
      show (1 / 2) * ∑ k ∈ Finset.Icc 1 n, ((a k) ^ 2 + (b k) ^ 2) / ((k.factorial : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ 2)⁻¹ from by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
        simp only [a, b, fourierInitCoeff_apply, hk0, ↓reduceIte]; ring]
    have h_tel := (Finset.sum_range_succ (fun j : ℕ => ((j.factorial : ℝ) ^ 2)⁻¹) n).symm.trans
      (Finset.sum_range_succ' (fun j : ℕ => ((j.factorial : ℝ) ^ 2)⁻¹) n)
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, inv_one] at h_tel
    rw [sum_Icc_one_succ, one_div]; linarith
  exact ⟨h_fwd, h_bwd⟩

/-- Theorem `thm:fourier` under `U(-π, π)`: `a = fourierInitCoeff n`, `b = 1` equalize moments
at `(∑_{k=0}^{n-1} (k!)⁻²)⁻¹` and gains at `(π² / 3) * (∑_{k=0}^{n-1} (k!)⁻²)⁻¹`. -/
theorem fourier_variance_preserving {n : ℕ} (hn : 1 ≤ n) :
    let a := fourierInitCoeff n
    let b : ℕ → ℝ := fun _ => 1
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    let F := fourierActivation n a b
    (∫ x, (F x) ^ 2 ∂μ)⁻¹ = (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ ∧
      (∫ x, (deriv F x) ^ 2 ∂μ)⁻¹ = (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ ∧
      forwardGain μ F = (π ^ 2 / 3) * (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ ∧
      backwardGain μ F = (π ^ 2 / 3) * (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ ∧
      forwardGain μ F = backwardGain μ F ∧ 0 < forwardGain μ F := by
  intro a b μ F
  obtain ⟨h_fwd, h_bwd⟩ := fourier_moments_eq_sum n
  have hvar : variance id μ = π ^ 2 / 3 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith [Real.pi_pos])]; ring
  have h_fg : forwardGain μ F =
      (π ^ 2 / 3) * (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ := by
    rw [forwardGain_def, hvar, h_fwd]
  have h_bg : backwardGain μ F =
      (π ^ 2 / 3) * (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ := by
    rw [backwardGain_def, hvar, h_bwd]
  have h_sum_pos : 0 < ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ :=
    Finset.sum_pos' (fun k _ => by positivity) ⟨0, Finset.mem_range.mpr hn, by norm_num⟩
  have h_pos : 0 < forwardGain μ F := by
    rw [h_fg]; exact mul_pos (div_pos (pow_pos Real.pi_pos 2) (by norm_num)) (inv_pos.mpr h_sum_pos)
  exact ⟨congrArg Inv.inv h_fwd, congrArg Inv.inv h_bwd, h_fg, h_bg, h_fg.trans h_bg.symm, h_pos⟩

/-- Discrepancy witness for `thm:fourier` and `coro:fourier` under `U(-π, π)`: for `1 ≤ n` with
`a = fourierInitCoeff n` and `b = fun _ => 1`, `forwardGain μ F = backwardGain μ F` yet differs
from `(∑_{k=0}^{n-1} (k!)⁻²)⁻¹` because `Var[U(-π, π)] = π² / 3 ≠ 1`. -/
theorem fourier_uniform_pi_gain_counterexample {n : ℕ} (hn : 1 ≤ n) :
    let a := fourierInitCoeff n
    let b : ℕ → ℝ := fun _ => 1
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    let F := fourierActivation n a b
    variance id μ = π ^ 2 / 3 ∧ (π ^ 2 / 3 : ℝ) ≠ 1 ∧ forwardGain μ F = backwardGain μ F ∧
      forwardGain μ F ≠ (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ := by
  intro a b μ F
  obtain ⟨_, _, h_fg, _, h_eq, _⟩ := fourier_variance_preserving hn
  have hvar : variance id μ = π ^ 2 / 3 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith [Real.pi_pos])]; ring
  have hpi2 : (π ^ 2 / 3 : ℝ) ≠ 1 := by
    intro h
    have : π ^ 2 = 3 := by linarith
    nlinarith [Real.pi_gt_three]
  have h_inv_pos : 0 < (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ := inv_pos.mpr
    (Finset.sum_pos' (fun k _ => by positivity) ⟨0, Finset.mem_range.mpr hn, by norm_num⟩)
  refine ⟨hvar, hpi2, h_eq, ?_⟩
  rw [h_fg]; intro heq
  have heq' : (π ^ 2 / 3 - 1) * (∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)⁻¹ = 0 := by
    linarith
  rcases mul_eq_zero.mp heq' with h0 | h0
  · apply hpi2; linarith
  · exact h_inv_pos.ne' h0

/-- Normalized Fourier initialization coefficients scaled by `(I_0(2))⁻¹/²` (`coro:fourier`). -/
noncomputable def fourierNormCoeff (n k : ℕ) : ℝ :=
  (Real.sqrt (Real.besselI 0 2))⁻¹ * fourierInitCoeff n k

/-- Definitional equality for `fourierNormCoeff`. -/
theorem fourierNormCoeff_def (n : ℕ) : fourierNormCoeff n = fun k : ℕ =>
    (Real.sqrt (Real.besselI 0 2))⁻¹ * fourierInitCoeff n k := by rfl

/-- Pointwise evaluation equality for `fourierNormCoeff`. -/
@[simp]
theorem fourierNormCoeff_apply (n k : ℕ) : fourierNormCoeff n k =
    (Real.sqrt (Real.besselI 0 2))⁻¹ * fourierInitCoeff n k := by rfl

private theorem fourierNormCoeff_moments_eq (n : ℕ) :
    let a := fourierNormCoeff n
    let b : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    ∫ x, (fourierActivation n a b x) ^ 2 ∂μ =
        (Real.besselI 0 2)⁻¹ * ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ ∧
      ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ =
        (Real.besselI 0 2)⁻¹ * ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹ := by
  intro a b μ
  let c : ℝ := (Real.sqrt (Real.besselI 0 2))⁻¹
  have hc2 : c ^ 2 = (Real.besselI 0 2)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt (Real.besselI_zero_left_pos 2).le]
  have hF (x : ℝ) : fourierActivation n a b x =
      c * fourierActivation n (fourierInitCoeff n) (fun _ => 1) x := by
    rw [fourierActivation_apply, fourierActivation_apply, mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    simp [a, b, fourierNormCoeff_apply, hk0, c]; ring
  have hdF (x : ℝ) : deriv (fourierActivation n a b) x =
      c * deriv (fourierActivation n (fourierInitCoeff n) (fun _ => 1)) x := by
    rw [show fourierActivation n a b =
        fun y => c * fourierActivation n (fourierInitCoeff n) (fun _ => 1) y from funext hF]
    exact deriv_const_mul _ (differentiable_fourierActivation _ _ _ x)
  obtain ⟨h_fwd0, h_bwd0⟩ := fourier_moments_eq_sum n
  exact ⟨by simp_rw [hF, mul_pow]; rw [integral_const_mul, hc2, h_fwd0],
    by simp_rw [hdF, mul_pow]; rw [integral_const_mul, hc2, h_bwd0]⟩

/-- Corollary `coro:fourier` (moments): both second moments converge to `1`. -/
theorem tendsto_fourierNormCoeff_moments :
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    let b : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    Tendsto (fun n => ∫ x, (fourierActivation n (fourierNormCoeff n) b x) ^ 2 ∂μ) atTop (𝓝 1) ∧
      Tendsto (fun n => ∫ x, (deriv (fourierActivation n (fourierNormCoeff n) b) x) ^ 2 ∂μ)
        atTop (𝓝 1) := by
  intro μ b
  have hI0 : Real.besselI 0 2 ≠ 0 := (Real.besselI_zero_left_pos 2).ne'
  have h_has : HasSum (fun k : ℕ => ((k.factorial : ℝ) ^ 2)⁻¹) (Real.besselI 0 2) := by
    simpa [sq] using Real.hasSum_besselI_natCast 0 2
  have h_lim :
      Tendsto (fun n => (Real.besselI 0 2)⁻¹ * ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)
        atTop (𝓝 1) := by
    have h1 := h_has.tendsto_sum_nat.const_mul (Real.besselI 0 2)⁻¹
    rwa [inv_mul_cancel₀ hI0] at h1
  exact ⟨h_lim.congr fun n => (fourierNormCoeff_moments_eq n).1.symm,
    h_lim.congr fun n => (fourierNormCoeff_moments_eq n).2.symm⟩

/-- Corollary `coro:fourier` (gains): reciprocal moments → `1` and gains → `π² / 3`. -/
theorem tendsto_fourierNormCoeff_gains :
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    let b : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    Tendsto (fun n => (∫ x, (fourierActivation n (fourierNormCoeff n) b x) ^ 2 ∂μ)⁻¹)
        atTop (𝓝 1) ∧
      Tendsto (fun n => (∫ x, (deriv (fourierActivation n (fourierNormCoeff n) b) x) ^ 2 ∂μ)⁻¹)
        atTop (𝓝 1) ∧
      Tendsto (fun n => forwardGain μ (fourierActivation n (fourierNormCoeff n) b))
        atTop (𝓝 (π ^ 2 / 3)) ∧
      Tendsto (fun n => backwardGain μ (fourierActivation n (fourierNormCoeff n) b))
        atTop (𝓝 (π ^ 2 / 3)) := by
  intro μ b
  obtain ⟨hf, hb⟩ := tendsto_fourierNormCoeff_moments
  have hf_inv : Tendsto (fun n => (∫ x, (fourierActivation n (fourierNormCoeff n) b x) ^ 2 ∂μ)⁻¹)
      atTop (𝓝 1) := by simpa using hf.inv₀ one_ne_zero
  have hb_inv : Tendsto
      (fun n => (∫ x, (deriv (fourierActivation n (fourierNormCoeff n) b) x) ^ 2 ∂μ)⁻¹)
      atTop (𝓝 1) := by simpa using hb.inv₀ one_ne_zero
  have hvar : variance id μ = π ^ 2 / 3 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith [Real.pi_pos])]; ring
  exact ⟨hf_inv, hb_inv, by simpa [forwardGain_def, hvar] using hf_inv.const_mul (π ^ 2 / 3),
    by simpa [backwardGain_def, hvar] using hb_inv.const_mul (π ^ 2 / 3)⟩

/-- Asymptotic all-ones Fourier limit (Appendix D, `iclr2026_conference.tex:987-989`, normalized
by `√(I_0(2))` as in `coro:fourier`): initializing all coefficients `a k = b k = (√(I_0(2)))⁻¹`
(including `a_0`), both second moments under `U(-π, π)` converge to `1` and both gains converge
to `π² / 3` as `n → +∞`. -/
theorem tendsto_fourierAllOnesNorm_gains :
    let a : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    let b : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    Tendsto (fun n => ∫ x, (fourierActivation n a b x) ^ 2 ∂μ) atTop (𝓝 1) ∧
      Tendsto (fun n => ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ) atTop (𝓝 1) ∧
      Tendsto (fun n => forwardGain μ (fourierActivation n a b)) atTop (𝓝 (π ^ 2 / 3)) ∧
      Tendsto (fun n => backwardGain μ (fourierActivation n a b)) atTop (𝓝 (π ^ 2 / 3)) := by
  intro a b μ
  have hc2 : ((Real.sqrt (Real.besselI 0 2))⁻¹) ^ 2 = (Real.besselI 0 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Real.besselI_zero_left_pos 2).le]
  have hfwd_eq (n : ℕ) : ∫ x, (fourierActivation n a b x) ^ 2 ∂μ =
      (Real.besselI 0 2)⁻¹ * ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ) ^ 2)⁻¹ := by
    rw [fourierActivation_sq_integral]
    have ha0 : (a 0) ^ 2 = (Real.besselI 0 2)⁻¹ := hc2
    have hsum : (1 / 2) * ∑ k ∈ Finset.Icc 1 n,
          ((a k) ^ 2 + (b k) ^ 2) / ((k.factorial : ℝ) ^ 2) =
        (Real.besselI 0 2)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ((k.factorial : ℝ) ^ 2)⁻¹ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [a, b]
      rw [hc2]
      ring
    rw [ha0, hsum, sum_Icc_one_succ, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, inv_one]
    ring
  have hbwd_eq (n : ℕ) : ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ =
      (Real.besselI 0 2)⁻¹ * ∑ j ∈ Finset.range n, ((j.factorial : ℝ) ^ 2)⁻¹ := by
    rw [deriv_fourierActivation_sq_integral, Finset.mul_sum,
      ← sum_Icc_one_pred n (fun j => ((j.factorial : ℝ) ^ 2)⁻¹), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [a, b]
    rw [hc2]
    ring
  have hI0 : Real.besselI 0 2 ≠ 0 := (Real.besselI_zero_left_pos 2).ne'
  have h_has : HasSum (fun k : ℕ => ((k.factorial : ℝ) ^ 2)⁻¹) (Real.besselI 0 2) := by
    simpa [sq] using Real.hasSum_besselI_natCast 0 2
  have hS : Tendsto (fun n => ∑ k ∈ Finset.range n, ((k.factorial : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (Real.besselI 0 2)) := h_has.tendsto_sum_nat
  have hS1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (Real.besselI 0 2)) := hS.comp (tendsto_add_atTop_nat 1)
  have hmom_fwd : Tendsto (fun n => ∫ x, (fourierActivation n a b x) ^ 2 ∂μ) atTop (𝓝 1) := by
    have h1 := hS1.const_mul (Real.besselI 0 2)⁻¹
    rw [inv_mul_cancel₀ hI0] at h1
    exact h1.congr fun n => (hfwd_eq n).symm
  have hmom_bwd :
      Tendsto (fun n => ∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ) atTop (𝓝 1) := by
    have h1 := hS.const_mul (Real.besselI 0 2)⁻¹
    rw [inv_mul_cancel₀ hI0] at h1
    exact h1.congr fun n => (hbwd_eq n).symm
  have hvar : variance id μ = π ^ 2 / 3 := by
    rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith [Real.pi_pos])]; ring
  have hgain_fwd : Tendsto (fun n => forwardGain μ (fourierActivation n a b))
      atTop (𝓝 (π ^ 2 / 3)) := by
    have hinv : Tendsto (fun n => (∫ x, (fourierActivation n a b x) ^ 2 ∂μ)⁻¹)
        atTop (𝓝 1) := by simpa using hmom_fwd.inv₀ one_ne_zero
    simpa [forwardGain_def, hvar] using hinv.const_mul (π ^ 2 / 3)
  have hgain_bwd : Tendsto (fun n => backwardGain μ (fourierActivation n a b))
      atTop (𝓝 (π ^ 2 / 3)) := by
    have hinv : Tendsto (fun n => (∫ x, (deriv (fourierActivation n a b) x) ^ 2 ∂μ)⁻¹)
        atTop (𝓝 1) := by simpa using hmom_bwd.inv₀ one_ne_zero
    simpa [backwardGain_def, hvar] using hinv.const_mul (π ^ 2 / 3)
  exact ⟨hmom_fwd, hmom_bwd, hgain_fwd, hgain_bwd⟩

/-- Amplitude-phase form (Section 3.5, `iclr2026_conference.tex:371-376`) with `f_k = k`,
`φ_k = π / 4`, and `coro:fourier` coefficients coincides with `fourierActivation`, so both
second moments under `U(-π, π)` converge to `1` and both gains converge to `π² / 3`. -/
theorem fourierActivationAmpPhase_normCoeff_gains :
    let μ := TauCeti.Probability.uniformMeasure (-π) π
    let f : ℕ → ℝ := fun k => (k : ℝ)
    let φ : ℕ → ℝ := fun _ => π / 4
    let b : ℕ → ℝ := fun _ => (Real.sqrt (Real.besselI 0 2))⁻¹
    let F : ℕ → ℝ → ℝ := fun n => fourierActivationAmpPhase n (fourierNormCoeff n) f φ
    (∀ n : ℕ, F n = fourierActivation n (fourierNormCoeff n) b) ∧
      Tendsto (fun n => ∫ x, (F n x) ^ 2 ∂μ) atTop (𝓝 1) ∧
      Tendsto (fun n => ∫ x, (deriv (F n) x) ^ 2 ∂μ) atTop (𝓝 1) ∧
      Tendsto (fun n => forwardGain μ (F n)) atTop (𝓝 (π ^ 2 / 3)) ∧
      Tendsto (fun n => backwardGain μ (F n)) atTop (𝓝 (π ^ 2 / 3)) := by
  intro μ f φ b F
  have hF : ∀ n : ℕ, F n = fourierActivation n (fourierNormCoeff n) b := fun n => by
    ext x; dsimp only [F]
    rw [fourierActivationAmpPhase_eq_fourierActivation (f := f) (φ := φ)
      (fun _ _ => rfl) (fun _ _ => rfl) x, fourierActivation_apply, fourierActivation_apply]
    refine congrArg (fourierNormCoeff n 0 + ·) (Finset.sum_congr rfl fun k hk => ?_)
    have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    have hc : fourierNormCoeff n k = b k := by
      rw [fourierNormCoeff_apply, fourierInitCoeff_apply]; split_ifs
      · omega
      · rw [mul_one]
    rw [hc]
  obtain ⟨hmf, hmb⟩ := tendsto_fourierNormCoeff_moments
  obtain ⟨_, _, hgf, hgb⟩ := tendsto_fourierNormCoeff_gains
  exact ⟨hF, hmf.congr fun n => congrArg (fun g : ℝ → ℝ => ∫ x, (g x) ^ 2 ∂μ) (hF n).symm,
    hmb.congr fun n => congrArg (fun g : ℝ → ℝ => ∫ x, (deriv g x) ^ 2 ∂μ) (hF n).symm,
    hgf.congr fun n => congrArg (forwardGain μ) (hF n).symm,
    hgb.congr fun n => congrArg (backwardGain μ) (hF n).symm⟩

/-- Unit variance of `U(-√3, √3)` (Remark in Appendix D). -/
theorem variance_id_uniformMeasure_sqrt_three :
    variance id (TauCeti.Probability.uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) = 1 := by
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [TauCeti.Probability.variance_id_uniformMeasure (by linarith)]
  have hsq : (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 12 := by
    calc (Real.sqrt 3 - -Real.sqrt 3) ^ 2 = 4 * Real.sqrt 3 ^ 2 := by ring
      _ = 12 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hsq]; norm_num

/-- Counterexample to the rescaling remark in Appendix D: for `x ~ U(-√3, √3)` with
`fourierActivationScaled (√3) 1`, `a = fourierInitCoeff 1`, `b = fun _ => 1`, the forward
second moment equals `1`, whereas the backward second moment equals `π² / 3` (not `1` and not
`π / √3`), and `forwardGain = 1 ≠ 3 / π² = backwardGain`. -/
theorem fourier_scaled_sqrt_three_counterexample :
    let l := Real.sqrt 3
    let a := fourierInitCoeff 1
    let b : ℕ → ℝ := fun _ => 1
    let μ := TauCeti.Probability.uniformMeasure (-l) l
    let F := fourierActivationScaled l 1 a b
    ∫ x, (F x) ^ 2 ∂μ = 1 ∧ ∫ x, (deriv F x) ^ 2 ∂μ = π ^ 2 / 3 ∧
      ∫ x, (deriv F x) ^ 2 ∂μ ≠ 1 ∧ ∫ x, (deriv F x) ^ 2 ∂μ ≠ π / l ∧
      forwardGain μ F = 1 ∧ backwardGain μ F = 3 / π ^ 2 ∧
      forwardGain μ F ≠ backwardGain μ F := by
  intro l a b μ F
  have hl_pos : 0 < l := Real.sqrt_pos.mpr (by norm_num)
  have hl2 : l ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha0 : a 0 = 0 := by simp [a, fourierInitCoeff_apply]
  have ha1 : a 1 = 1 := by simp [a, fourierInitCoeff_apply]
  have h_fwd : ∫ x, (F x) ^ 2 ∂μ = 1 := by
    rw [fourierActivationScaled_sq_integral hl_pos, ha0, Finset.Icc_self, Finset.sum_singleton,
      ha1]; simp [b]; norm_num
  have h_bwd : ∫ x, (deriv F x) ^ 2 ∂μ = π ^ 2 / 3 := by
    rw [deriv_fourierActivationScaled_sq_integral hl_pos, Finset.Icc_self, Finset.sum_singleton,
      ha1]; simp only [b]; norm_num [Nat.factorial]; rw [div_pow, hl2]
  have hpi2 : (9 : ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h_ne_pi : ∫ x, (deriv F x) ^ 2 ∂μ ≠ π / l := by
    rw [h_bwd]; intro heq
    have h1 : π * l = 3 := by
      field_simp [Real.pi_ne_zero, hl_pos.ne'] at heq; linarith
    have h2 : (π * l) ^ 2 = 9 := by rw [h1]; norm_num
    rw [mul_pow, hl2] at h2; linarith
  have h_fg : forwardGain μ F = 1 := by
    rw [forwardGain_eq_inv_of_variance_eq_one variance_id_uniformMeasure_sqrt_three, h_fwd, inv_one]
  have h_bg : backwardGain μ F = 3 / π ^ 2 := by
    rw [backwardGain_eq_inv_of_variance_eq_one variance_id_uniformMeasure_sqrt_three, h_bwd,
      inv_div]
  refine ⟨h_fwd, h_bwd, by rw [h_bwd]; linarith, h_ne_pi, h_fg, h_bg, ?_⟩
  rw [h_fg, h_bg]; intro heq
  have h2 : π ^ 2 = 3 := by
    have hpi2_ne : π ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hpi2_ne] at heq; linarith
  linarith

end Papers.arxiv_2502_01247
