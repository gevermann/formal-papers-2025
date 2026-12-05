module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Riabinin, Egor Shulgin, Kaja
   Gruntkowska, Peter Richtárik, "Gluon: Making Muon & Scion Great Again! (Bridging Theory and
   Practice of LMO-based Optimizers for LLMs)", arXiv:2505.13416 (v1),
   https://arxiv.org/abs/2505.13416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_13416.AuxiliaryLemmas
public import Papers.arxiv_2505_13416.Examples

import all Papers.arxiv_2505_13416.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Counterexamples for Stochastic Gluon with Momentum (Errata 4a & 4b)

This module formalizes two counterexamples to claims in the convergence analysis of Stochastic
`Gluon` with momentum (`arXiv:2505.13416v1`, Theorem 8 / `\label{theorem:3_appendix}`, lines
1108–1123 and proof lines 1190–1196):

1. **Errata 4a (`errata_martingale_l1_counterexample`, proof lines 1190–1196)**:
   On `Matrix (Fin 2) (Fin 1) ℝ` equipped with `l1ToLinftySeminorm 2 1` (dual norm `ℓ_1`), two
   i.i.d. uniform coordinate-signed gradient-noise steps `γ 0, γ 1` satisfy `𝔼[γ_τ] = 0`,
   Frobenius orthogonality `𝔼[⟪γ_1, γ_0⟫] = 0`, and `𝔼[‖γ_τ‖_{1⋆}^2] = 1`, yet with the
   `k = 1` momentum weights `c₀ = 1 - 2^(-1/2)` and `c₁ = 2^(-1/2)`,
   `√(c₀^2 + c₁^2) = √(2 - √2) < (2 + √2) / 4 = 𝔼[‖c₀ γ_0 + c₁ γ_1‖_{1⋆}]`.
2. **Errata 4b (`errata_theorem8_part1_counterexample`, `errata_theorem8_part2_counterexample`)**:
   In the non-Euclidean family `S _ = EuclideanSpace ℝ (Fin (m + 1))` (`m = 4 K^2`) with layer
   norm `N_0 z = |z 0| + max_{j < m} |z (j + 1)|` (dual norm `max |g 0| (∑_j |g (j + 1)|)`),
   objective `f(X) = (1/2) (X 0 0)^2`, and uniform coordinate-perturbation noise (`σ = 2`), on the
   collision-free event `E_dist` of probability `≥ 7 / 8` every `IsStochGluonTrajectory` with
   `β_k = 1 - (k + 1)^(-1/2)` keeps `X^k_0(0) = 1` for all `k < K`. Consequently
   `7 / 8 ≤ min_{k < K} 𝔼[‖∇_0 f(X^k)‖_{0⋆}]`, strictly exceeding the dimension-free Euclidean
   upper bounds of Theorem 8 Part 1 (`L¹ = 0`, `K = 2^44`) and Part 2 (`L¹ = 1/12`, `K = 2^48`).

## Main declarations

* `Papers.arxiv_2505_13416.errata4aNoiseMeasure`,
  `Papers.arxiv_2505_13416.errata4aSampleMeasure`,
  `Papers.arxiv_2505_13416.errata4aGradNoise`,
  `Papers.arxiv_2505_13416.errata_martingale_l1_counterexample`.
* `Papers.arxiv_2505_13416.ceMomSeminorm`, `Papers.arxiv_2505_13416.dualNorm_ceMomSeminorm`,
  `Papers.arxiv_2505_13416.ceMomObj`, `Papers.arxiv_2505_13416.isLayerwiseL0L1Smooth_ceMomObj`,
  `Papers.arxiv_2505_13416.ceMomStochGrad`,
  `Papers.arxiv_2505_13416.isUnbiasedBoundedVar_ceMomStochGrad`.
* `Papers.arxiv_2505_13416.ceMomDistinctEvent`,
  `Papers.arxiv_2505_13416.ceMomSampleMeasure_distinctEvent_ge`,
  `Papers.arxiv_2505_13416.ceMom_traj_invariant_on_distinct`,
  `Papers.arxiv_2505_13416.errata_theorem8_part1_counterexample`,
  `Papers.arxiv_2505_13416.errata_theorem8_part2_counterexample`.

## Source correspondence

* `arxiv.tex` (`arXiv:2505.13416v1`), lines 1108–1123 and
  1190–1196.

## Formalization Notes

* Line 1190 of `arXiv:2505.13416v1` omits the norm-equivalence ratio `dualNormEquivRatio (N i)`
  when bounding `𝔼[‖∑ c_τ γ_i^τ‖_{(i)⋆}]` via Euclidean orthogonality, and Theorem 8
  (`\label{theorem:3_appendix}`, lines 1108–1123) omits `dualNormEquivRatio (N i)` from the
  general non-Euclidean noise term, failing for both Part 1 and Part 2 on `ceMomSeminorm`.
-/

public section

namespace Papers.arxiv_2505_13416

open MeasureTheory ProbabilityTheory Optimization Set
open scoped InnerProductSpace NNReal ENNReal

/-! ### 1. Finite Uniform PMF Helpers -/

section UniformPMFHelpers

private noncomputable def uniformFinPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

private lemma uniformFinPMF_toMeasure_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformFinPMF α).toMeasure {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [PMF.toMeasure_apply_singleton (uniformFinPMF α) a (measurableSet_singleton a)]
  simp [uniformFinPMF, PMF.ofFintype_apply]

private lemma uniformFinPMF_toMeasure_real_singleton {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (a : α) :
    (uniformFinPMF α).toMeasure.real {a} = (Fintype.card α : ℝ)⁻¹ := by
  rw [measureReal_def, uniformFinPMF_toMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma integral_uniformFinPMF {α F : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (φ : α → F) :
    ∫ a, φ a ∂(uniformFinPMF α).toMeasure = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, φ a := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [uniformFinPMF_toMeasure_real_singleton, ← Finset.smul_sum]

end UniformPMFHelpers

/-! ### 2. Errata 4a: Two-Step `ℓ₁` Martingale Orthogonality Counterexample -/

section Errata4a

/-- Uniform probability measure on `Fin 2 × Bool` for the two-step `ℓ₁` counterexample. -/
noncomputable def errata4aNoiseMeasure : Measure (Fin 2 × Bool) :=
  (uniformFinPMF (Fin 2 × Bool)).toMeasure

private lemma errata4aNoiseMeasure_eq :
    errata4aNoiseMeasure = (uniformFinPMF (Fin 2 × Bool)).toMeasure := rfl

@[simp]
theorem errata4aNoiseMeasure_singleton (q : Fin 2 × Bool) :
    errata4aNoiseMeasure {q} = 1 / 4 := by
  rw [errata4aNoiseMeasure_eq, uniformFinPMF_toMeasure_singleton]
  norm_num

theorem isProbabilityMeasure_errata4aNoiseMeasure :
    IsProbabilityMeasure errata4aNoiseMeasure := by
  rw [errata4aNoiseMeasure_eq]
  exact PMF.toMeasure.isProbabilityMeasure _

/-- Infinite-product sample probability measure on `ℕ → Fin 2 × Bool`. -/
noncomputable def errata4aSampleMeasure : Measure (ℕ → Fin 2 × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ errata4aNoiseMeasure)

lemma errata4aSampleMeasure_def :
    errata4aSampleMeasure = Measure.infinitePi (fun _ : ℕ ↦ errata4aNoiseMeasure) := by
  rfl

theorem isIIDSample_errata4aSampleMeasure :
    IsIIDSample (fun (k : ℕ) (ω : ℕ → Fin 2 × Bool) ↦ ω k) errata4aNoiseMeasure
      errata4aSampleMeasure := by
  have : IsProbabilityMeasure errata4aNoiseMeasure := isProbabilityMeasure_errata4aNoiseMeasure
  exact isIIDSample_eval_infinitePi errata4aNoiseMeasure

private noncomputable def errata4aVec (q : Fin 2 × Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  (if q.2 then (1 : ℝ) else -1) • Matrix.of (fun r _ ↦ if r = q.1 then 1 else 0)

/-- Coordinate-signed gradient noise vector `γ_τ(ω)` on `Matrix (Fin 2) (Fin 1) ℝ`. -/
noncomputable def errata4aGradNoise (τ : ℕ) (ω : ℕ → Fin 2 × Bool) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  errata4aVec (ω τ)

lemma errata4aGradNoise_def (τ : ℕ) (ω : ℕ → Fin 2 × Bool) :
    errata4aGradNoise τ ω =
      (if (ω τ).2 then (1 : ℝ) else -1) • Matrix.of (fun r _ ↦ if r = (ω τ).1 then 1 else 0) := by
  rfl

@[simp]
lemma errata4aGradNoise_apply (τ : ℕ) (ω : ℕ → Fin 2 × Bool) (r : Fin 2) (c : Fin 1) :
    errata4aGradNoise τ ω r c =
      (if (ω τ).2 then (1 : ℝ) else -1) * (if r = (ω τ).1 then 1 else 0) := by
  rw [errata4aGradNoise_def]
  simp

private lemma dualNorm_errata4aVec (q : Fin 2 × Bool) :
    dualNorm (l1ToLinftySeminorm 2 1) (errata4aVec q) = 1 := by
  rw [dualNorm_l1ToLinftySeminorm]
  rcases q with ⟨r0, s0⟩
  fin_cases r0 <;> cases s0 <;> simp [errata4aVec, Fin.sum_univ_two]

@[simp]
theorem dualNorm_errata4aGradNoise (τ : ℕ) (ω : ℕ → Fin 2 × Bool) :
    dualNorm (l1ToLinftySeminorm 2 1) (errata4aGradNoise τ ω) = 1 :=
  dualNorm_errata4aVec (ω τ)

private lemma errata4aVec_sum_zero : ∑ q : Fin 2 × Bool, errata4aVec q = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, errata4aVec]
  ext r c
  fin_cases r <;> simp

private lemma errata4a_inner_sum_zero :
    ∑ q1 : Fin 2 × Bool, ∑ q0 : Fin 2 × Bool, ⟪errata4aVec q1, errata4aVec q0⟫_ℝ = 0 := by
  simp_rw [← inner_sum, errata4aVec_sum_zero, inner_zero_right, Finset.sum_const_zero]

private lemma errata4a_weighted_dualNorm_sum {c₀ c₁ : ℝ} (hc0 : 0 ≤ c₀) (hc1 : 0 ≤ c₁)
    (hsum : c₀ + c₁ = 1) (hdiff : c₀ ≤ c₁) :
    ∑ q0 : Fin 2 × Bool, ∑ q1 : Fin 2 × Bool,
      dualNorm (l1ToLinftySeminorm 2 1) (c₀ • errata4aVec q0 + c₁ • errata4aVec q1) =
      4 * (2 + 2 * c₁) := by
  have hpos : 0 ≤ c₁ - c₀ := sub_nonneg.mpr hdiff
  have h1 : |c₀ + -c₁| = c₁ - c₀ := by
    rw [show c₀ + -c₁ = -(c₁ - c₀) by ring, abs_neg, abs_of_nonneg hpos]
  have h2 : |-c₀ + c₁| = c₁ - c₀ := by
    rw [show -c₀ + c₁ = c₁ - c₀ by ring, abs_of_nonneg hpos]
  have h3 : |c₀ + c₁| = 1 := by rw [abs_of_nonneg (by linarith), hsum]
  have h4 : |-c₀ + -c₁| = 1 := by
    rw [show -c₀ + -c₁ = -(c₀ + c₁) by ring, abs_neg, abs_of_nonneg (by linarith), hsum]
  have hinner : ∀ q0 : Fin 2 × Bool,
      ∑ q1 : Fin 2 × Bool,
        dualNorm (l1ToLinftySeminorm 2 1) (c₀ • errata4aVec q0 + c₁ • errata4aVec q1) =
        2 + 2 * c₁ := by
    intro ⟨r0, s0⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fintype.sum_bool, dualNorm_l1ToLinftySeminorm, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, errata4aVec, Matrix.of_apply]
    fin_cases r0 <;> cases s0 <;> simp <;>
      linarith [abs_of_nonneg hc0, abs_of_nonneg hc1, h1, h2, h3, h4]
  simp [hinner]
  ring

/-- **Errata 4a (`arXiv:2505.13416v1`, proof lines 1190–1196)**:
for `N = l1ToLinftySeminorm 2 1` (dual norm `ℓ₁`), the i.i.d. uniform coordinate-signed gradient
noise steps `γ_τ` satisfy `𝔼[γ_τ] = 0`, `𝔼[⟪γ_1, γ_0⟫] = 0`, and `𝔼[‖γ_τ‖_{1⋆}^2] = 1`, yet for
the `k = 1` momentum weights `c₀ = 1 - 2^(-1/2)` and `c₁ = 2^(-1/2)`,
`√(c₀^2 + c₁^2) = √(2 - √2) < (2 + √2)/4 = 𝔼[‖c₀ γ_0 + c₁ γ_1‖_{1⋆}]`. -/
theorem errata_martingale_l1_counterexample :
    let N := l1ToLinftySeminorm 2 1
    let D := errata4aNoiseMeasure
    let P := errata4aSampleMeasure
    let ξ : ℕ → (ℕ → Fin 2 × Bool) → Fin 2 × Bool := fun k ω ↦ ω k
    let γ := errata4aGradNoise
    let c₀ : ℝ := 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))
    let c₁ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    IsIIDSample ξ D P ∧
      (∀ τ : ℕ, ∫ ω, γ τ ω ∂P = 0) ∧
      (∫ ω, ⟪γ 1 ω, γ 0 ω⟫_ℝ ∂P = 0) ∧
      (∀ τ : ℕ, ∫ ω, dualNorm N (γ τ ω) ^ 2 ∂P = 1) ∧
      Real.sqrt (c₀ ^ 2 * 1 + c₁ ^ 2 * 1) = Real.sqrt (2 - Real.sqrt 2) ∧
      ∫ ω, dualNorm N (c₀ • γ 0 ω + c₁ • γ 1 ω) ∂P = (2 + Real.sqrt 2) / 4 ∧
      Real.sqrt (c₀ ^ 2 * 1 + c₁ ^ 2 * 1) <
        ∫ ω, dualNorm N (c₀ • γ 0 ω + c₁ • γ 1 ω) ∂P := by
  intro N D P ξ γ c₀ c₁
  have hP_prob : IsProbabilityMeasure P :=
    isIIDSample_errata4aSampleMeasure.isProbabilityMeasure_left
  have hD_prob : IsProbabilityMeasure D := isProbabilityMeasure_errata4aNoiseMeasure
  have hc₁_eq : c₁ = Real.sqrt 2 / 2 := by
    dsimp [c₁]
    rw [Real.rpow_neg zero_le_two, ← Real.sqrt_eq_rpow, inv_eq_one_div, div_eq_iff (by positivity)]
    linarith [Real.mul_self_sqrt zero_le_two]
  have hc0 : 0 ≤ c₀ := by
    rw [show c₀ = 1 - c₁ by rfl, hc₁_eq]
    have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hc1 : 0 ≤ c₁ := by rw [hc₁_eq]; positivity
  have hsum : c₀ + c₁ = 1 := by dsimp [c₀, c₁]; ring
  have hdiff : c₀ ≤ c₁ := by
    rw [show c₀ = 1 - c₁ by rfl, hc₁_eq]
    linarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have hmean : ∀ τ : ℕ, ∫ ω, γ τ ω ∂P = 0 := fun τ ↦ by
    have hrew : (fun ω ↦ γ τ ω) = fun ω ↦ errata4aVec (ξ τ ω) := rfl
    rw [hrew, ← integral_map (isIIDSample_errata4aSampleMeasure.measurable τ).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      isIIDSample_errata4aSampleMeasure.map_eq τ, errata4aNoiseMeasure_eq, integral_uniformFinPMF,
      errata4aVec_sum_zero, smul_zero]
  have hmap01 : P.map (fun ω ↦ (ξ 0 ω, ξ 1 ω)) = D.prod D := by
    simpa [P, D, errata4aSampleMeasure_def] using
      Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ D) Nat.zero_ne_one
  have hm01 : Measurable (fun ω : ℕ → Fin 2 × Bool ↦ (ξ 0 ω, ξ 1 ω)) :=
    (isIIDSample_errata4aSampleMeasure.measurable 0).prodMk
      (isIIDSample_errata4aSampleMeasure.measurable 1)
  have hD_eq : D = (uniformFinPMF (Fin 2 × Bool)).toMeasure := rfl
  have horth : ∫ ω, ⟪γ 1 ω, γ 0 ω⟫_ℝ ∂P = 0 := by
    let ψ : (Fin 2 × Bool) × (Fin 2 × Bool) → ℝ := fun p ↦ ⟪errata4aVec p.2, errata4aVec p.1⟫_ℝ
    have hrew : (fun ω ↦ ⟪γ 1 ω, γ 0 ω⟫_ℝ) = fun ω ↦ ψ (ξ 0 ω, ξ 1 ω) := rfl
    rw [hrew, ← integral_map hm01.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      hmap01, integral_prod ψ Integrable.of_finite]
    simp_rw [ψ, hD_eq, integral_uniformFinPMF, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, ← Finset.mul_sum]
    rw [Finset.sum_comm, errata4a_inner_sum_zero, mul_zero, mul_zero]
  have hunit : ∀ τ : ℕ, ∫ ω, dualNorm N (γ τ ω) ^ 2 ∂P = 1 := fun τ ↦ by
    have h1 : (fun ω ↦ dualNorm N (γ τ ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω; rw [dualNorm_errata4aGradNoise, one_pow]
    rw [h1, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hlhs_eq : Real.sqrt (c₀ ^ 2 * 1 + c₁ ^ 2 * 1) = Real.sqrt (2 - Real.sqrt 2) := by
    congr 1
    rw [show c₀ = 1 - c₁ by rfl, hc₁_eq]
    ring_nf
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hrhs_eq : ∫ ω, dualNorm N (c₀ • γ 0 ω + c₁ • γ 1 ω) ∂P = (2 + Real.sqrt 2) / 4 := by
    let φ : (Fin 2 × Bool) × (Fin 2 × Bool) → ℝ :=
      fun p ↦ dualNorm N (c₀ • errata4aVec p.1 + c₁ • errata4aVec p.2)
    have hrew : (fun ω ↦ dualNorm N (c₀ • γ 0 ω + c₁ • γ 1 ω)) = fun ω ↦ φ (ξ 0 ω, ξ 1 ω) := rfl
    rw [hrew, ← integral_map hm01.aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      hmap01, integral_prod φ Integrable.of_finite]
    simp_rw [φ, hD_eq, integral_uniformFinPMF, smul_eq_mul, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, ← Finset.mul_sum]
    rw [errata4a_weighted_dualNorm_sum hc0 hc1 hsum hdiff, hc₁_eq]
    norm_num
    ring
  have hlt : Real.sqrt (c₀ ^ 2 * 1 + c₁ ^ 2 * 1) <
      ∫ ω, dualNorm N (c₀ • γ 0 ω + c₁ • γ 1 ω) ∂P := by
    rw [hlhs_eq, hrhs_eq, Real.sqrt_lt' (by positivity)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith [Real.sqrt_nonneg 2]
  exact ⟨isIIDSample_errata4aSampleMeasure, hmean, horth, hunit, hlhs_eq, hrhs_eq, hlt⟩

end Errata4a

/-! ### 3. Errata 4b: Unified Non-Euclidean Family, Objective, and Stochastic Oracle -/

section Errata4bSetup

/-- Non-Euclidean layer norm `N_0 z = |z 0| + max_{j < m} |z (j + 1)|` on
`EuclideanSpace ℝ (Fin (m + 1))` (`hm : 0 < m`). -/
noncomputable def ceMomSeminorm (m : ℕ) (hm : 0 < m) :
    Seminorm ℝ (EuclideanSpace ℝ (Fin (m + 1))) where
  toFun z := |z 0| + Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z j.succ|)
  map_zero' := by
    simp only [PiLp.zero_apply, abs_zero, zero_add]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin m ↦ (0 : ℝ)) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
  add_le' x y := by
    simp only [PiLp.add_apply]
    have hsup :
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |x j.succ + y j.succ|) ≤
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |x j.succ|) +
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |y j.succ|) :=
      Finset.sup'_le _ _ fun j hj ↦ (abs_add_le _ _).trans (add_le_add
        (Finset.le_sup' (fun j : Fin m ↦ |x j.succ|) hj)
        (Finset.le_sup' (fun j : Fin m ↦ |y j.succ|) hj))
    linarith [abs_add_le (x 0) (y 0)]
  neg' x := by simp
  smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j : Fin m ↦ |x j.succ|)
    have hsup :
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |r| * |x j.succ|) =
          |r| * Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |x j.succ|) := by
      refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j : Fin m ↦ |x j.succ|) hj) (abs_nonneg r)) ?_
      rw [hmax]
      exact Finset.le_sup' (fun j : Fin m ↦ |r| * |x j.succ|) hj₀
    rw [hsup]
    ring

lemma ceMomSeminorm_def (m : ℕ) (hm : 0 < m) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    ceMomSeminorm m hm z =
      |z 0| + Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z j.succ|) := by
  rfl

@[simp, grind =]
lemma ceMomSeminorm_apply (m : ℕ) (hm : 0 < m) (z : EuclideanSpace ℝ (Fin (m + 1))) :
    ceMomSeminorm m hm z =
      |z 0| + Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z j.succ|) := by
  rfl

theorem isDefinite_ceMomSeminorm (m : ℕ) (hm : 0 < m) : (ceMomSeminorm m hm).IsDefinite := by
  rw [Seminorm.isDefinite_iff]
  intro z hz
  rw [ceMomSeminorm_apply] at hz
  have hsup_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z j.succ|) :=
    (abs_nonneg (z (⟨0, hm⟩ : Fin m).succ)).trans
      (Finset.le_sup' (fun j : Fin m ↦ |z j.succ|) (Finset.mem_univ ⟨0, hm⟩))
  have hz0 : z 0 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (z 0)])
  have hzj : ∀ j : Fin m, z j.succ = 0 := fun j ↦ by
    have hle := Finset.le_sup' (fun k : Fin m ↦ |z k.succ|) (Finset.mem_univ j)
    exact abs_eq_zero.mp (by linarith [abs_nonneg (z 0), abs_nonneg (z j.succ)])
  ext i
  simp only [PiLp.zero_apply]
  exact Fin.cases hz0 hzj i

/-- Exact dual-norm formula `dualNorm (ceMomSeminorm m hm) g = max |g 0| (∑ j : Fin m, |g j.succ|)`.
-/
@[simp]
theorem dualNorm_ceMomSeminorm (m : ℕ) (hm : 0 < m) (g : EuclideanSpace ℝ (Fin (m + 1))) :
    dualNorm (ceMomSeminorm m hm) g = max |g 0| (∑ j : Fin m, |g j.succ|) := by
  classical
  have hdef := isDefinite_ceMomSeminorm m hm
  refine le_antisymm ((dualNorm_le_iff hdef).mpr fun z hz ↦ ?_) (max_le ?_ ?_)
  · rw [mem_seminormBall_zero_iff, ceMomSeminorm_apply] at hz
    set b : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z j.succ|)
    set M : ℝ := max |g 0| (∑ j : Fin m, |g j.succ|)
    have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (le_max_left _ _)
    have hsum_tail : ∑ j : Fin m, z j.succ * g j.succ ≤ b * ∑ j : Fin m, |g j.succ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : z j.succ * g j.succ ≤ |z j.succ| * |g j.succ| := by
        rw [← abs_mul]; exact le_abs_self _
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun k : Fin m ↦ |z k.succ|) (Finset.mem_univ j)) (abs_nonneg _))
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [RCLike.inner_apply, conj_trivial]
    have h0 : z 0 * g 0 ≤ |z 0| * |g 0| := by rw [← abs_mul]; exact le_abs_self _
    have hle1 : |z 0| * |g 0| + b * ∑ j : Fin m, |g j.succ| ≤ (|z 0| + b) * M := by
      nlinarith [le_max_left |g 0| (∑ j : Fin m, |g j.succ|),
        le_max_right |g 0| (∑ j : Fin m, |g j.succ|), abs_nonneg (z 0),
        (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin m ↦ |z j.succ|)
          (Finset.mem_univ (⟨0, hm⟩ : Fin m)))]
    linarith [mul_le_of_le_one_left hM_nn hz]
  · let z0 : EuclideanSpace ℝ (Fin (m + 1)) :=
      (if 0 ≤ g 0 then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
    have hz0_mem : z0 ∈ seminormBall (ceMomSeminorm m hm) 0 1 := by
      rw [mem_seminormBall_zero_iff, ceMomSeminorm_apply]
      have hz0_0 : |z0 0| = 1 := by dsimp [z0]; split_ifs <;> simp
      have hz0_s : ∀ j : Fin m, |z0 j.succ| = 0 := fun j ↦ by
        dsimp [z0]; simp [Fin.succ_ne_zero j]
      have hsup :
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z0 j.succ|) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hz0_s j).le) ?_
        rw [← hz0_s ⟨0, hm⟩]
        exact Finset.le_sup' (fun j : Fin m ↦ |z0 j.succ|) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      rw [hz0_0, hsup]; norm_num
    have hle := inner_le_dualNorm_of_mem_unitBall hdef g hz0_mem
    have hinner : ⟪g, z0⟫_ℝ = |g 0| := by
      dsimp [z0]
      rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    rwa [hinner] at hle
  · let z1 : EuclideanSpace ℝ (Fin (m + 1)) :=
      WithLp.toLp 2 (Fin.cases (0 : ℝ) (fun j : Fin m ↦ if 0 ≤ g j.succ then (1 : ℝ) else -1))
    have hz1_mem : z1 ∈ seminormBall (ceMomSeminorm m hm) 0 1 := by
      rw [mem_seminormBall_zero_iff, ceMomSeminorm_apply]
      have hz1_0 : |z1 0| = 0 := by simp [z1]
      have hz1_s : ∀ j : Fin m, |z1 j.succ| = 1 := fun j ↦ by
        simp [z1]; split_ifs <;> norm_num
      have hsup :
          Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |z1 j.succ|) = 1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ (hz1_s j).le) ?_
        rw [← hz1_s ⟨0, hm⟩]
        exact Finset.le_sup' (fun j : Fin m ↦ |z1 j.succ|) (Finset.mem_univ (⟨0, hm⟩ : Fin m))
      rw [hz1_0, hsup]; norm_num
    have hle := inner_le_dualNorm_of_mem_unitBall hdef g hz1_mem
    have hinner : ⟪g, z1⟫_ℝ = ∑ j : Fin m, |g j.succ| := by
      rw [PiLp.inner_apply, Fin.sum_univ_succ]
      simp only [z1, Fin.cases_zero, Fin.cases_succ, RCLike.inner_apply, conj_trivial, zero_mul,
        zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
    rwa [hinner] at hle

/-- Smooth convex single-layer objective `f(X) = (1 / 2) (X 0 0)^2`. -/
noncomputable def ceMomObj (m : ℕ)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) : ℝ :=
  (1 / 2 : ℝ) * (X 0 0) ^ 2

lemma ceMomObj_def (m : ℕ) (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    ceMomObj m X = (1 / 2 : ℝ) * (X 0 0) ^ 2 := by
  rfl

@[simp, grind =]
lemma ceMomObj_apply (m : ℕ) (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    ceMomObj m X = (1 / 2 : ℝ) * (X 0 0) ^ 2 := by
  rfl

theorem convexOn_ceMomObj (m : ℕ) : ConvexOn ℝ Set.univ (ceMomObj m) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  simp only [ceMomObj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hid :
      (a + b) * (a * (X 0 0) ^ 2 + b * (Y 0 0) ^ 2) - (a * X 0 0 + b * Y 0 0) ^ 2 =
        a * b * (X 0 0 - Y 0 0) ^ 2 := by
    ring
  rw [hab, one_mul] at hid
  linarith [show 0 ≤ a * b * (X 0 0 - Y 0 0) ^ 2 by positivity]

private noncomputable def ceMomCoord0 (m : ℕ) :
    PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) →L[ℝ] ℝ :=
  (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin (m + 1) ↦ ℝ) 0).comp
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) 0)

theorem contDiff_ceMomObj (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ceMomObj m) := by
  have heq : ceMomObj m = fun X ↦ (1 / 2 : ℝ) * (ceMomCoord0 m X) ^ 2 := by ext X; rfl
  rw [heq]
  exact contDiff_const.mul ((ceMomCoord0 m).contDiff.pow 2)

theorem hasGradientAt_ceMomObj (m : ℕ)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    HasGradientAt (ceMomObj m)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ (X 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))
      X := by
  have h0 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (X 0 0) (ceMomCoord0 m X) := by
    refine ((hasDerivAt_pow 2 (ceMomCoord0 m X)).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp [ceMomCoord0]
  have heq : ceMomObj m = fun Z ↦ (1 / 2 : ℝ) * (ceMomCoord0 m Z) ^ 2 := by ext Z; rfl
  have hf : HasFDerivAt (ceMomObj m) ((X 0 0) • ceMomCoord0 m) X := by
    rw [heq]
    exact h0.comp_hasFDerivAt X (ceMomCoord0 m).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext Z
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_one]
  simp only [smul_apply, smul_eq_mul, ceMomCoord0, ContinuousLinearMap.comp_apply,
    PiLp.proj_apply, inner_smul_left, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
    one_mul]

theorem layerGrad_ceMomObj (m : ℕ) (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    layerGrad (ceMomObj m) X 0 =
      (X 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
  rw [layerGrad_apply, (hasGradientAt_ceMomObj m X).gradient]

theorem bddBelow_range_ceMomObj (m : ℕ) : BddBelow (Set.range (ceMomObj m)) :=
  ⟨0, by rintro _ ⟨X, rfl⟩; rw [ceMomObj_apply]; positivity⟩

@[simp]
theorem sInf_range_ceMomObj (m : ℕ) : sInf (Set.range (ceMomObj m)) = 0 := by
  refine le_antisymm (csInf_le (bddBelow_range_ceMomObj m) ⟨0, by simp⟩)
    (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨X, rfl⟩
  rw [ceMomObj_apply]
  positivity

theorem isLayerwiseL0L1Smooth_ceMomObj (m : ℕ) (hm : 0 < m) {L1_val : ℝ} (hL1 : 0 ≤ L1_val) :
    IsLayerwiseL0L1Smooth (fun _ : Fin 1 ↦ ceMomSeminorm m hm) ![1] ![L1_val] (ceMomObj m) := by
  rw [isLayerwiseL0L1Smooth_def]
  refine ⟨fun X ↦ (hasGradientAt_ceMomObj m X).differentiableAt, fun i ↦ by
    fin_cases i; exact ⟨zero_le_one, hL1⟩, fun i X Y ↦ ?_⟩
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hcoef : 1 ≤ ![1] (0 : Fin 1) + ![L1_val] (0 : Fin 1) *
      dualNorm (ceMomSeminorm m hm) (layerGrad (ceMomObj m) X 0) := by
    have hd := dualNorm_nonneg (ceMomSeminorm m hm) (isDefinite_ceMomSeminorm m hm)
      (layerGrad (ceMomObj m) X 0)
    simp only [Matrix.cons_val_zero]
    nlinarith
  have hgrad_le : dualNorm (ceMomSeminorm m hm)
      (layerGrad (ceMomObj m) X 0 - layerGrad (ceMomObj m) Y 0) ≤
      ceMomSeminorm m hm (X 0 - Y 0) := by
    rw [layerGrad_ceMomObj, layerGrad_ceMomObj, ← sub_smul, dualNorm_ceMomSeminorm]
    have h0 : |((X 0 0 - Y 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0| =
        |X 0 0 - Y 0 0| := by simp
    have h1 :
        ∑ j : Fin m, |((X 0 0 - Y 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) j.succ| =
          0 := Finset.sum_eq_zero fun j _ ↦ by simp [Fin.succ_ne_zero j]
    rw [h0, h1, max_eq_left (abs_nonneg _), ceMomSeminorm_apply]
    have hsup_nn : 0 ≤
        Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |(X 0 - Y 0) j.succ|) :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun j : Fin m ↦ |(X 0 - Y 0) j.succ|) (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    simp only [PiLp.sub_apply] at hsup_nn ⊢
    linarith
  exact hgrad_le.trans (le_mul_of_one_le_left (apply_nonneg (ceMomSeminorm m hm) _) hcoef)

/-- Initial iterate `X⁰` with `X⁰ 0 0 = 1` and `X⁰ 0 j.succ = 0`. -/
noncomputable def ceMomX0 (m : ℕ) : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))

lemma ceMomX0_def (m : ℕ) :
    ceMomX0 m =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) := by
  rfl

@[simp]
lemma ceMomX0_apply_zero_zero (m : ℕ) : ceMomX0 m 0 0 = 1 := by
  simp [ceMomX0]

@[simp]
lemma ceMomX0_apply_zero_succ (m : ℕ) (j : Fin m) : ceMomX0 m 0 j.succ = 0 := by
  simp [ceMomX0, Fin.succ_ne_zero j]

@[simp]
theorem initSuboptimality_ceMomObj_ceMomX0 (m : ℕ) :
    initSuboptimality (ceMomObj m) (ceMomX0 m) = 1 / 2 := by
  rw [initSuboptimality_def, sInf_range_ceMomObj, sub_zero, ceMomObj_apply, ceMomX0_apply_zero_zero]
  norm_num

/-- Uniform probability measure on `Fin m × Bool` (`hm : 0 < m`). -/
noncomputable def ceMomNoiseMeasure (m : ℕ) (hm : 0 < m) : Measure (Fin m × Bool) :=
  let _ : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, false)⟩
  (uniformFinPMF (Fin m × Bool)).toMeasure

private lemma ceMomNoiseMeasure_eq (m : ℕ) (hm : 0 < m) :
    ceMomNoiseMeasure m hm =
      let _ : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, false)⟩
      (uniformFinPMF (Fin m × Bool)).toMeasure := rfl

theorem isProbabilityMeasure_ceMomNoiseMeasure (m : ℕ) (hm : 0 < m) :
    IsProbabilityMeasure (ceMomNoiseMeasure m hm) := by
  let _ : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, false)⟩
  rw [ceMomNoiseMeasure_eq]
  exact PMF.toMeasure.isProbabilityMeasure _

@[simp]
theorem ceMomNoiseMeasure_singleton (m : ℕ) (hm : 0 < m) (q : Fin m × Bool) :
    ceMomNoiseMeasure m hm {q} = ((2 * m : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, false)⟩
  rw [ceMomNoiseMeasure_eq, uniformFinPMF_toMeasure_singleton]
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Infinite-product sample probability measure on `ℕ → Fin m × Bool`. -/
noncomputable def ceMomSampleMeasure (m : ℕ) (hm : 0 < m) : Measure (ℕ → Fin m × Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ ceMomNoiseMeasure m hm)

lemma ceMomSampleMeasure_def (m : ℕ) (hm : 0 < m) :
    ceMomSampleMeasure m hm = Measure.infinitePi (fun _ : ℕ ↦ ceMomNoiseMeasure m hm) := by
  rfl

theorem isIIDSample_ceMomSampleMeasure (m : ℕ) (hm : 0 < m) :
    IsIIDSample (fun (k : ℕ) (ω : ℕ → Fin m × Bool) ↦ ω k) (ceMomNoiseMeasure m hm)
      (ceMomSampleMeasure m hm) := by
  have : IsProbabilityMeasure (ceMomNoiseMeasure m hm) :=
    isProbabilityMeasure_ceMomNoiseMeasure m hm
  exact isIIDSample_eval_infinitePi (ceMomNoiseMeasure m hm)

/-- Stochastic gradient `g_stoch (j, s) X = ∇ f(X) + (±2) • e_{j+1}`. -/
noncomputable def ceMomStochGrad (m : ℕ) (q : Fin m × Bool)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦
    layerGrad (ceMomObj m) X 0 +
      (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ))

lemma ceMomStochGrad_def (m : ℕ) (q : Fin m × Bool)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) :
    ceMomStochGrad m q X =
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        layerGrad (ceMomObj m) X 0 +
          (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ)) := by
  rfl

@[simp, grind =]
lemma ceMomStochGrad_apply (m : ℕ) (q : Fin m × Bool)
    (X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))) (i : Fin 1) :
    ceMomStochGrad m q X i =
      layerGrad (ceMomObj m) X 0 +
        (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ) := by
  rfl

theorem measurable_ceMomStochGrad (m : ℕ) : Measurable (Function.uncurry (ceMomStochGrad m)) := by
  have hgrad : Measurable (fun X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) ↦
      layerGrad (ceMomObj m) X 0) := by
    have heq : (fun X : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) ↦
        layerGrad (ceMomObj m) X 0) =
        fun X ↦ (ceMomCoord0 m X) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
      ext X j; rw [layerGrad_ceMomObj]; simp [ceMomCoord0]
    rw [heq]
    exact (ceMomCoord0 m).continuous.measurable.smul measurable_const
  have hpert : Measurable (fun q : Fin m × Bool ↦
      (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ)) :=
    measurable_of_countable _
  have heq : Function.uncurry (ceMomStochGrad m) =
      fun p : (Fin m × Bool) × PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) ↦
        WithLp.toLp 2 (fun _ : Fin 1 ↦
          layerGrad (ceMomObj m) p.2 0 +
            (if p.1.2 then (2 : ℝ) else -2) • EuclideanSpace.single p.1.1.succ (1 : ℝ)) := by
    ext ⟨q, X⟩ i j; rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval fun _ ↦ (hgrad.comp measurable_snd).add (hpert.comp measurable_fst))

theorem isUnbiasedBoundedVar_ceMomStochGrad (m : ℕ) (hm : 0 < m) :
    IsUnbiasedBoundedVar (fun _ : Fin 1 ↦ ceMomSeminorm m hm) (ceMomNoiseMeasure m hm)
      (ceMomObj m) (ceMomStochGrad m) 2 := by
  let _ : Nonempty (Fin m × Bool) := ⟨(⟨0, hm⟩, false)⟩
  have : IsProbabilityMeasure (ceMomNoiseMeasure m hm) :=
    isProbabilityMeasure_ceMomNoiseMeasure m hm
  rw [isUnbiasedBoundedVar_def]
  refine ⟨measurable_ceMomStochGrad m, by norm_num, fun X ↦ ⟨Integrable.of_finite, ?_⟩,
    fun X i ↦ ⟨Integrable.of_finite, ?_⟩⟩
  · rw [ceMomNoiseMeasure_eq m hm, integral_uniformFinPMF]
    have hsum_single : ∀ q : Fin m × Bool,
        ceMomStochGrad m q X = gradient (ceMomObj m) X +
          WithLp.toLp 2 (fun _ : Fin 1 ↦
            (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ)) := fun q ↦ by
      ext i j; have hi : i = 0 := Subsingleton.elim i 0; subst hi
      simp [ceMomStochGrad_apply, layerGrad_apply]
    have hnoise_sum :
        (∑ q : Fin m × Bool, WithLp.toLp 2 (fun _ : Fin 1 ↦
          (if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ))) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Fintype.sum_bool]
      ext i j; simp
    have hsum : (∑ q : Fin m × Bool, ceMomStochGrad m q X) =
        (Fintype.card (Fin m × Bool) : ℝ) • gradient (ceMomObj m) X := by
      simp_rw [hsum_single]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hnoise_sum, add_zero,
        ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
  · have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have hpw : ∀ q : Fin m × Bool,
        dualNorm (ceMomSeminorm m hm) (ceMomStochGrad m q X 0 - layerGrad (ceMomObj m) X 0) ^ 2 =
          2 ^ 2 := fun q ↦ by
      rw [ceMomStochGrad_apply, add_sub_cancel_left, dualNorm_ceMomSeminorm]
      have h0 :
          |((if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ)) 0| = 0 := by
        cases q.2 <;> simp [Fin.succ_ne_zero q.1]
      have h1 :
          ∑ j : Fin m,
            |((if q.2 then (2 : ℝ) else -2) • EuclideanSpace.single q.1.succ (1 : ℝ)) j.succ| =
            2 := by
        rw [Finset.sum_eq_single q.1 (fun j _ hj ↦ by
            cases q.2 <;> simp [EuclideanSpace.single, hj])
          (fun hq ↦ absurd (Finset.mem_univ q.1) hq)]
        cases q.2 <;> simp
      rw [h0, h1, max_eq_right (by norm_num)]
    simp_rw [hpw, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact le_rfl

end Errata4bSetup

/-! ### 4. Distinct-Coordinate Event, Trajectory Invariant, and Theorem 8 Counterexamples -/

section Errata4bCounterexample

/-- Collision-free event `E_dist`: the first `K` coordinate samples `(ω a).1` (`a < K`) are
pairwise distinct. -/
def ceMomDistinctEvent (m K : ℕ) : Set (ℕ → Fin m × Bool) :=
  {ω | ∀ a b : Fin K, a ≠ b → (ω (a : ℕ)).1 ≠ (ω (b : ℕ)).1}

lemma ceMomDistinctEvent_def (m K : ℕ) :
    ceMomDistinctEvent m K = {ω | ∀ a b : Fin K, a ≠ b → (ω (a : ℕ)).1 ≠ (ω (b : ℕ)).1} := by
  rfl

theorem mem_ceMomDistinctEvent_iff {m K : ℕ} {ω : ℕ → Fin m × Bool} :
    ω ∈ ceMomDistinctEvent m K ↔ ∀ a b : Fin K, a ≠ b → (ω (a : ℕ)).1 ≠ (ω (b : ℕ)).1 :=
  Iff.rfl

theorem measurableSet_ceMomDistinctEvent (m K : ℕ) :
    MeasurableSet (ceMomDistinctEvent m K) := by
  have heq : ceMomDistinctEvent m K =
      ⋂ a : Fin K, ⋂ b : Fin K,
        if a = b then Set.univ else {ω : ℕ → Fin m × Bool | (ω (a : ℕ)).1 ≠ (ω (b : ℕ)).1} := by
    ext ω
    simp only [mem_ceMomDistinctEvent_iff, Set.mem_iInter]
    refine ⟨fun h a b ↦ by split_ifs with hab; exacts [trivial, h a b hab], fun h a b hab ↦ ?_⟩
    simpa [hab] using h a b
  rw [heq]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ ?_
  split_ifs
  · exact MeasurableSet.univ
  · exact (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply (a : ℕ)))
      (measurable_fst.comp (measurable_pi_apply (b : ℕ)))).compl

private lemma ceMomSampleMeasure_coord_eq (m : ℕ) (hm : 0 < m) {a b : ℕ} (hab : a ≠ b) :
    (ceMomSampleMeasure m hm).real {ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1} =
      (m : ℝ)⁻¹ := by
  let D := ceMomNoiseMeasure m hm
  let P := ceMomSampleMeasure m hm
  let ξ : ℕ → (ℕ → Fin m × Bool) → Fin m × Bool := fun k ω ↦ ω k
  have hP_prob : IsProbabilityMeasure P :=
    (isIIDSample_ceMomSampleMeasure m hm).isProbabilityMeasure_left
  have hD_prob : IsProbabilityMeasure D := isProbabilityMeasure_ceMomNoiseMeasure m hm
  have hdisj :
      ({ω : ℕ → Fin m × Bool | (ω a).1 = (ω b).1} : Set (ℕ → Fin m × Bool)) =
        ⋃ j : Fin m,
          (ξ a ⁻¹' ({j} ×ˢ (Set.univ : Set Bool)) ∩ ξ b ⁻¹' ({j} ×ˢ (Set.univ : Set Bool))) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, ξ]
    exact ⟨fun h ↦ ⟨(ω a).1, rfl, h.symm⟩, fun ⟨j, h1, h2⟩ ↦ h1.trans h2.symm⟩
  have hpair_disj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint
      (ξ a ⁻¹' ({j₁} ×ˢ (Set.univ : Set Bool)) ∩ ξ b ⁻¹' ({j₁} ×ˢ (Set.univ : Set Bool)))
      (ξ a ⁻¹' ({j₂} ×ˢ (Set.univ : Set Bool)) ∩ ξ b ⁻¹' ({j₂} ×ˢ (Set.univ : Set Bool)))) := by
    intro j₁ j₂ hj
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hj (h1.1.1.symm.trans h2.1.1)
  have hmeas_set : ∀ j : Fin m, MeasurableSet
      (ξ a ⁻¹' ({j} ×ˢ (Set.univ : Set Bool)) ∩ ξ b ⁻¹' ({j} ×ˢ (Set.univ : Set Bool))) :=
    fun j ↦ ((isIIDSample_ceMomSampleMeasure m hm).measurable a (MeasurableSet.prod
        (measurableSet_singleton j) MeasurableSet.univ)).inter
      ((isIIDSample_ceMomSampleMeasure m hm).measurable b (MeasurableSet.prod
        (measurableSet_singleton j) MeasurableSet.univ))
  have hslice : ∀ j : Fin m, D ({j} ×ˢ (Set.univ : Set Bool)) = ((m : ℝ≥0∞))⁻¹ := fun j ↦ by
    have hset : ({j} ×ˢ (Set.univ : Set Bool) : Set (Fin m × Bool)) =
        {(j, false), (j, true)} := by
      ext ⟨k, s⟩; cases s <;> simp [and_comm]
    rw [hset, Set.insert_eq, measure_union (Set.disjoint_singleton.mpr (by simp))
        (measurableSet_singleton _),
      ceMomNoiseMeasure_singleton m hm (j, false), ceMomNoiseMeasure_singleton m hm (j, true),
      Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    calc (2 : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞)⁻¹
        = ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹) * (m : ℝ≥0∞)⁻¹ := by ring
      _ = 1 * (m : ℝ≥0∞)⁻¹ := by rw [ENNReal.inv_two_add_inv_two]
      _ = (m : ℝ≥0∞)⁻¹ := one_mul _
  have hterm : ∀ j : Fin m,
      (ceMomSampleMeasure m hm)
          (ξ a ⁻¹' ({j} ×ˢ (Set.univ : Set Bool)) ∩ ξ b ⁻¹' ({j} ×ˢ (Set.univ : Set Bool))) =
        ((m : ℝ≥0∞))⁻¹ * ((m : ℝ≥0∞))⁻¹ := fun j ↦ by
    have hs := (isIIDSample_ceMomSampleMeasure m hm).measure_biInter_preimage_eq_prod {a, b}
      (A := fun _ ↦ {j} ×ˢ (Set.univ : Set Bool))
      (fun _ _ ↦ MeasurableSet.prod (measurableSet_singleton j) MeasurableSet.univ)
    simp only [Finset.mem_insert, Finset.mem_singleton, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left] at hs
    rw [hs, Finset.prod_pair hab, hslice j]
  rw [measureReal_def, hdisj, measure_iUnion hpair_disj hmeas_set]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

theorem ceMomSampleMeasure_distinctEvent_compl_le (m K : ℕ) (hm : 0 < m) :
    (ceMomSampleMeasure m hm).real (ceMomDistinctEvent m K)ᶜ ≤ (K : ℝ) ^ 2 / (2 * (m : ℝ)) := by
  let P := ceMomSampleMeasure m hm
  have hP_prob : IsProbabilityMeasure P :=
    (isIIDSample_ceMomSampleMeasure m hm).isProbabilityMeasure_left
  let S_lt : Finset (Fin K × Fin K) := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 < p.2)
  have hcompl : (ceMomDistinctEvent m K)ᶜ ⊆
      ⋃ p ∈ S_lt, {ω : ℕ → Fin m × Bool | (ω (p.1 : ℕ)).1 = (ω (p.2 : ℕ)).1} := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_ceMomDistinctEvent_iff, not_forall, not_not] at hω
    obtain ⟨a, b, hab, heq⟩ := hω
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact Set.mem_iUnion₂.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, heq⟩
    · exact Set.mem_iUnion₂.mpr
        ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, heq.symm⟩
  have hcard : 2 * S_lt.card ≤ K ^ 2 := by
    let S_gt : Finset (Fin K × Fin K) := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.2 < p.1)
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
      lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hcard_eq : S_gt.card = S_lt.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_)
        (fun p q _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hle : (S_lt ∪ S_gt).card ≤ (Finset.univ : Finset (Fin K × Fin K)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hle
    linarith [show K * K = K ^ 2 by ring]
  have hcardR : (S_lt.card : ℝ) ≤ (K : ℝ) ^ 2 / 2 := by
    have : 2 * (S_lt.card : ℝ) ≤ (K : ℝ) ^ 2 := by exact_mod_cast hcard
    linarith
  calc P.real (ceMomDistinctEvent m K)ᶜ
      ≤ P.real (⋃ p ∈ S_lt, {ω : ℕ → Fin m × Bool | (ω (p.1 : ℕ)).1 = (ω (p.2 : ℕ)).1}) :=
        measureReal_mono hcompl (measure_ne_top P _)
    _ ≤ ∑ p ∈ S_lt, P.real {ω : ℕ → Fin m × Bool | (ω (p.1 : ℕ)).1 = (ω (p.2 : ℕ)).1} :=
        measureReal_biUnion_finset_le S_lt _
    _ = ∑ _p ∈ S_lt, (m : ℝ)⁻¹ := Finset.sum_congr rfl fun p hp ↦
        ceMomSampleMeasure_coord_eq m hm (Fin.val_ne_of_ne (Finset.mem_filter.mp hp).2.ne)
    _ = (S_lt.card : ℝ) * (m : ℝ)⁻¹ := by simp
    _ ≤ ((K : ℝ) ^ 2 / 2) * (m : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcardR (by positivity)
    _ = (K : ℝ) ^ 2 / (2 * (m : ℝ)) := by ring

theorem ceMomSampleMeasure_distinctEvent_ge {K : ℕ} (hK : 1 ≤ K) :
    let m := 4 * K ^ 2
    have hm : 0 < m := by positivity
    (7 / 8 : ℝ) ≤ (ceMomSampleMeasure m hm).real (ceMomDistinctEvent m K) := by
  intro m hm
  have hP_prob : IsProbabilityMeasure (ceMomSampleMeasure m hm) :=
    (isIIDSample_ceMomSampleMeasure m hm).isProbabilityMeasure_left
  have hcomp := ceMomSampleMeasure_distinctEvent_compl_le m K hm
  have h18 : (K : ℝ) ^ 2 / (2 * (m : ℝ)) = 1 / 8 := by
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [m]; push_cast; field_simp; ring
  have hc := measureReal_compl (measurableSet_ceMomDistinctEvent m K) (μ := ceMomSampleMeasure m hm)
  rw [probReal_univ] at hc
  linarith

private lemma ceMom_beta_weights_sum (k : ℕ) :
    let β : ℕ → ℝ := fun n ↦ 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    ∑ τ ∈ Finset.range (k + 1), (∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ) = 1 := by
  intro β
  induction k with
  | zero => simp [β]
  | succ k ih =>
    rw [Finset.sum_range_succ, show Finset.Icc (k + 1 + 1) (k + 1) = ∅ by simp,
      Finset.prod_empty, one_mul]
    have hfac :
        (∑ τ ∈ Finset.range (k + 1),
          (∏ κ ∈ Finset.Icc (τ + 1) (k + 1), β κ) * (1 - β τ)) =
          β (k + 1) *
            ∑ τ ∈ Finset.range (k + 1), (∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      rw [Finset.prod_Icc_succ_top (Finset.mem_range.mp hτ)]
      ring
    rw [hfac, ih, mul_one]
    ring

private lemma ceMom_beta_weights_nonneg (k τ : ℕ) :
    let β : ℕ → ℝ := fun n ↦ 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    0 ≤ (∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ) := by
  intro β
  have hβ_nn : ∀ n : ℕ, 0 ≤ β n := fun n ↦ by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show β n = 1 - ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) from rfl, Real.rpow_neg (by positivity)]
    linarith [inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 1 / 2))]
  have h1β_nn : 0 ≤ 1 - β τ := by dsimp [β]; rw [sub_sub_cancel]; positivity
  exact mul_nonneg (Finset.prod_nonneg fun κ _ ↦ hβ_nn κ) h1β_nn

private lemma ceMom_lmo_preserve_zero {m : ℕ} (hm : 0 < m)
    {x mVec v : EuclideanSpace ℝ (Fin (m + 1))} {t : ℝ} (ht : 0 ≤ t)
    (hm0 : mVec 0 = 1) (hm_tail : ∑ j : Fin m, |mVec j.succ| = 2)
    (hlmo : IsLinearMinOracle (seminormBall (ceMomSeminorm m hm) x t) mVec v) :
    v 0 = x 0 := by
  have hdef := isDefinite_ceMomSeminorm m hm
  have hdual : dualNorm (ceMomSeminorm m hm) mVec = 2 := by
    rw [dualNorm_ceMomSeminorm, hm0, abs_one, hm_tail]; norm_num
  have hinner := inner_sub_eq_neg_mul_dualNorm hdef ht hlmo
  rw [hdual] at hinner
  have hball := mem_seminormBall_iff.mp hlmo.mem
  rw [ceMomSeminorm_apply] at hball
  set dx : ℝ := v 0 - x 0
  set b : ℝ :=
    Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j : Fin m ↦ |(v - x) j.succ|)
  have hinner_lb : -(|dx| + 2 * b) ≤ ⟪mVec, v - x⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [RCLike.inner_apply, conj_trivial, hm0, mul_one, PiLp.sub_apply]
    have hsum_le : ∑ j : Fin m, |v j.succ - x j.succ| * |mVec j.succ| ≤ 2 * b := by
      calc ∑ j : Fin m, |v j.succ - x j.succ| * |mVec j.succ|
          ≤ ∑ j : Fin m, b * |mVec j.succ| := Finset.sum_le_sum fun j _ ↦ by
            have hzj : |v j.succ - x j.succ| ≤ b := by
              change |(v - x) j.succ| ≤ b
              exact Finset.le_sup' (fun k : Fin m ↦ |(v - x) k.succ|) (Finset.mem_univ j)
            exact mul_le_mul_of_nonneg_right hzj (abs_nonneg _)
        _ = b * ∑ j : Fin m, |mVec j.succ| := (Finset.mul_sum _ _ _).symm
        _ = 2 * b := by rw [hm_tail]; ring
    have hneg_le : -(∑ j : Fin m, |v j.succ - x j.succ| * |mVec j.succ|) ≤
        ∑ j : Fin m, (v j.succ - x j.succ) * mVec j.succ := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact neg_abs_le _
    linarith [neg_abs_le dx]
  have hdx0 : |dx| = 0 :=
    le_antisymm (by simp only [PiLp.sub_apply] at hball; linarith) (abs_nonneg dx)
  linarith [abs_eq_zero.mp hdx0]

/-- **Trajectory invariant on `ceMomDistinctEvent` (`Errata 4b`)**: for ANY
`IsStochGluonTrajectory` with `β_k = 1 - (k + 1)^(-1/2)`, on `ceMomDistinctEvent m K` every step
`k < K` satisfies `X k ω 0 0 = 1`, `M k ω 0 0 = 1`, and `∑ j, |M k ω 0 j.succ| = 2`. -/
theorem ceMom_traj_invariant_on_distinct {K m : ℕ} (hm : 0 < m)
    {t : ℕ → (ℕ → Fin m × Bool) → Fin 1 → ℝ}
    {M_init : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))}
    {X M : ℕ → (ℕ → Fin m × Bool) → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1)))}
    (hX : IsStochGluonTrajectory (fun _ : Fin 1 ↦ ceMomSeminorm m hm) (fun k ω ↦ ω k)
      (ceMomStochGrad m) (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) t (ceMomX0 m) M_init X M)
    {ω : ℕ → Fin m × Bool} (hω : ω ∈ ceMomDistinctEvent m K) :
    let β : ℕ → ℝ := fun n ↦ 1 - ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    ∀ k < K, X k ω 0 0 = 1 ∧ M k ω 0 0 = 1 ∧
      (∀ j : Fin m, M k ω 0 j.succ = ∑ τ ∈ Finset.range (k + 1),
        if (ω τ).1 = j then
          ((∏ κ ∈ Finset.Icc (τ + 1) k, β κ) * (1 - β τ)) * (if (ω τ).2 then (2 : ℝ) else -2)
        else 0) ∧
      ∑ j : Fin m, |M k ω 0 j.succ| = 2 := by
  intro β k hk
  have htail_eq : ∀ k' < K,
      (∀ j : Fin m, M k' ω 0 j.succ = ∑ τ ∈ Finset.range (k' + 1),
        if (ω τ).1 = j then
          ((∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ)) * (if (ω τ).2 then (2 : ℝ) else -2)
        else 0) →
      ∑ j : Fin m, |M k' ω 0 j.succ| = 2 := fun k' hk' hM_tail ↦ by
    have huniq : ∀ j : Fin m,
        |∑ τ ∈ Finset.range (k' + 1),
          if (ω τ).1 = j then
            ((∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ)) * (if (ω τ).2 then (2 : ℝ) else -2)
          else 0| =
        ∑ τ ∈ Finset.range (k' + 1),
          if (ω τ).1 = j then 2 * ((∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ)) else 0 := by
      intro j
      by_cases hex : ∃ τ ∈ Finset.range (k' + 1), (ω τ).1 = j
      · obtain ⟨τ₀, hτ₀, hω₀⟩ := hex
        have hother : ∀ τ ∈ Finset.range (k' + 1), τ ≠ τ₀ → (ω τ).1 ≠ j := fun τ hτ hne heq ↦ by
          have h1 := mem_ceMomDistinctEvent_iff.mp hω
            ⟨τ, (Finset.mem_range.mp hτ).trans_le hk'⟩
            ⟨τ₀, (Finset.mem_range.mp hτ₀).trans_le hk'⟩
            (Fin.ne_of_val_ne hne)
          exact h1 (heq.trans hω₀.symm)
        rw [Finset.sum_eq_single τ₀ (fun τ hτ hne ↦ by simp [hother τ hτ hne])
            (fun h ↦ absurd hτ₀ h),
          Finset.sum_eq_single τ₀ (fun τ hτ hne ↦ by simp [hother τ hτ hne])
            (fun h ↦ absurd hτ₀ h),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hω₀ hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hω₀ hn),
          abs_mul, abs_of_nonneg (ceMom_beta_weights_nonneg k' τ₀)]
        have hs : |if (ω τ₀).2 then (2 : ℝ) else -2| = 2 := by cases (ω τ₀).2 <;> norm_num
        rw [hs, mul_comm]
      · push Not at hex
        rw [Finset.sum_eq_zero (fun τ hτ ↦ by simp [hex τ hτ]),
          Finset.sum_eq_zero (fun τ hτ ↦ by simp [hex τ hτ]), abs_zero]
    simp_rw [hM_tail, huniq]
    rw [Finset.sum_comm]
    calc ∑ τ ∈ Finset.range (k' + 1), ∑ j : Fin m,
            (if (ω τ).1 = j then 2 * ((∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ)) else 0)
        = ∑ τ ∈ Finset.range (k' + 1),
            2 * ((∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ)) :=
          Finset.sum_congr rfl fun τ _ ↦ by
            rw [Finset.sum_eq_single (ω τ).1 (fun j _ hj ↦ by simp [hj.symm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            exact ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
      _ = 2 * ∑ τ ∈ Finset.range (k' + 1),
            (∏ κ ∈ Finset.Icc (τ + 1) k', β κ) * (1 - β τ) := (Finset.mul_sum _ _ _).symm
      _ = 2 := by rw [ceMom_beta_weights_sum k', mul_one]
  induction k with
  | zero =>
    have hX0 : X 0 ω 0 0 = 1 := by rw [hX.1 ω, ceMomX0_apply_zero_zero]
    have hβ0_eq : (1 : ℝ) - ((0 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by norm_num
    have hM0_0 : M 0 ω 0 0 = 1 := by
      rw [hX.2.2.1 ω 0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceMomStochGrad_apply]
      rw [layerGrad_ceMomObj, hX0]
      simp [Fin.succ_ne_zero (ω 0).1]
    have hM0_tail : ∀ j : Fin m, M 0 ω 0 j.succ = ∑ τ ∈ Finset.range 1,
        if (ω τ).1 = j then
          ((∏ κ ∈ Finset.Icc (τ + 1) 0, β κ) * (1 - β τ)) * (if (ω τ).2 then (2 : ℝ) else -2)
        else 0 := fun j ↦ by
      rw [hX.2.2.1 ω 0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ceMomStochGrad_apply]
      rw [layerGrad_ceMomObj]
      have hβ0 : β 0 = 0 := by simp [β]
      rw [show (1 : ℝ) - ((0 : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = 0 from hβ0_eq, zero_mul, zero_add,
        sub_zero, one_mul, Finset.sum_range_one, show Finset.Icc (0 + 1) 0 = ∅ by simp,
        Finset.prod_empty, one_mul, hβ0, sub_zero, one_mul]
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, Fin.succ_ne_zero j,
        ↓reduceIte, mul_zero, zero_add, PiLp.single_apply, Fin.succ_inj]
      by_cases heq : (ω 0).1 = j <;> simp [heq, Ne.symm]
    exact ⟨hX0, hM0_0, hM0_tail, htail_eq 0 hk hM0_tail⟩
  | succ k ih =>
    obtain ⟨ihX, ihM0, ihM_tail, ih_sum⟩ := ih (Nat.lt_of_succ_lt hk)
    obtain ⟨htk_nn, hlmo⟩ := hX.2.2.2.2 k ω 0
    have hX_succ : X (k + 1) ω 0 0 = 1 := by
      rw [ceMom_lmo_preserve_zero hm htk_nn ihM0 ih_sum hlmo, ihX]
    have hM_succ0 : M (k + 1) ω 0 0 = 1 := by
      rw [hX.2.2.2.1 k ω 0]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ihM0, mul_one, ceMomStochGrad_apply]
      rw [layerGrad_ceMomObj, hX_succ]
      simp [Fin.succ_ne_zero (ω (k + 1)).1]
    have hM_succ_tail : ∀ j : Fin m, M (k + 1) ω 0 j.succ = ∑ τ ∈ Finset.range (k + 2),
        if (ω τ).1 = j then
          ((∏ κ ∈ Finset.Icc (τ + 1) (k + 1), β κ) * (1 - β τ)) *
            (if (ω τ).2 then (2 : ℝ) else -2)
        else 0 := fun j ↦ by
      rw [hX.2.2.2.1 k ω 0, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, ceMomStochGrad_apply, PiLp.add_apply, layerGrad_ceMomObj, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      change β (k + 1) * M k ω 0 j.succ + (1 - β (k + 1)) * _ = _
      have hz : (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) j.succ = 0 := by
        simp [Fin.succ_ne_zero j]
      rw [hz, mul_zero, zero_add, ihM_tail j, Finset.mul_sum, Finset.sum_range_succ (n := k + 1),
        show Finset.Icc (k + 1 + 1) (k + 1) = ∅ by simp, Finset.prod_empty, one_mul]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ hτ ↦ ?_) ?_
      · by_cases h : (ω τ).1 = j
        · simp only [h, ↓reduceIte]
          rw [Finset.prod_Icc_succ_top (Finset.mem_range.mp hτ)]; ring
        · simp [h]
      · by_cases heq : (ω (k + 1)).1 = j <;> simp [EuclideanSpace.single, heq, Ne.symm]
    exact ⟨hX_succ, hM_succ0, hM_succ_tail, htail_eq (k + 1) hk hM_succ_tail⟩

theorem ceMom_integral_dualNorm_layerGrad_ge {K : ℕ} (hK : 1 ≤ K)
    {t : ℕ → (ℕ → Fin (4 * K ^ 2) × Bool) → Fin 1 → ℝ}
    (ht_eq : ∀ k ω, t k ω 0 = (k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
    {M_init : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (4 * K ^ 2 + 1)))}
    {X M : ℕ → (ℕ → Fin (4 * K ^ 2) × Bool) →
      PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (4 * K ^ 2 + 1)))}
    (hX : IsStochGluonTrajectory (fun _ : Fin 1 ↦ ceMomSeminorm (4 * K ^ 2) (by positivity))
      (fun k ω ↦ ω k) (ceMomStochGrad (4 * K ^ 2))
      (fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) t (ceMomX0 (4 * K ^ 2)) M_init X M)
    {k : ℕ} (hk : k < K) :
    let m := 4 * K ^ 2
    have hm : 0 < m := by positivity
    (7 / 8 : ℝ) ≤ ∫ ω, dualNorm (ceMomSeminorm m hm) (layerGrad (ceMomObj m) (X k ω) 0)
      ∂(ceMomSampleMeasure m hm) := by
  intro m hm
  let N0 := ceMomSeminorm m hm
  let P := ceMomSampleMeasure m hm
  have hP_prob : IsProbabilityMeasure P :=
    (isIIDSample_ceMomSampleMeasure m hm).isProbabilityMeasure_left
  have hdn_eq : ∀ Z : PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))),
      dualNorm N0 (layerGrad (ceMomObj m) Z 0) = |Z 0 0| := fun Z ↦ by
    rw [layerGrad_ceMomObj, dualNorm_ceMomSeminorm]
    have h0 : |((Z 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) 0| = |Z 0 0| := by simp
    have h1 :
        ∑ j : Fin m, |((Z 0 0) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) j.succ| = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [Fin.succ_ne_zero j]
    rw [h0, h1, max_eq_left (abs_nonneg _)]
  have hbound : ∀ (n : ℕ) (ω : ℕ → Fin m × Bool), |X n ω 0 0| ≤ n + 1 := fun n ω ↦ by
    induction n with
    | zero => rw [hX.1 ω, ceMomX0_apply_zero_zero]; norm_num
    | succ n ih =>
      have hball := mem_seminormBall_iff.mp (hX.2.2.2.2 n ω 0).2.mem
      rw [ceMomSeminorm_apply, ht_eq n ω] at hball
      have hsup_nn : 0 ≤ Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun j : Fin m ↦ |(X (n + 1) ω 0 - X n ω 0) j.succ|) :=
        (abs_nonneg _).trans
          (Finset.le_sup' (fun j : Fin m ↦ |(X (n + 1) ω 0 - X n ω 0) j.succ|)
            (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
      have hrp : ((n : ℝ) + 1) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by norm_num : (0 : ℝ) ≤ 3 / 4))
      have hdiff : |X (n + 1) ω 0 0 - X n ω 0 0| ≤ 1 := by
        simp only [PiLp.sub_apply] at hball hsup_nn; linarith
      have htri : |X (n + 1) ω 0 0| ≤ |X (n + 1) ω 0 0 - X n ω 0 0| + |X n ω 0 0| := by
        simpa [sub_add_cancel] using abs_add_le (X (n + 1) ω 0 0 - X n ω 0 0) (X n ω 0 0)
      push_cast; linarith
  have hmeas : Measurable (fun ω ↦ dualNorm N0 (layerGrad (ceMomObj m) (X k ω) 0)) := by
    simp_rw [hdn_eq]
    have hXk : Measurable (X k) :=
      measurable_of_blockSigma_lt (isIIDSample_ceMomSampleMeasure m hm) (hX.2.1 k)
    exact (continuous_abs.comp ((ceMomCoord0 m).continuous)).measurable.comp hXk
  have hint : Integrable (fun ω ↦ dualNorm N0 (layerGrad (ceMomObj m) (X k ω) 0)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable ((k : ℝ) + 1)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (dualNorm_nonneg N0 (isDefinite_ceMomSeminorm m hm) _), hdn_eq]
        exact hbound k ω)
  have hset_ge : (7 / 8 : ℝ) ≤
      ∫ ω in ceMomDistinctEvent m K, dualNorm N0 (layerGrad (ceMomObj m) (X k ω) 0) ∂P := by
    have hconst :
        ∫ _ in ceMomDistinctEvent m K, (1 : ℝ) ∂P = P.real (ceMomDistinctEvent m K) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
    have hmono := setIntegral_mono_on (integrable_const (1 : ℝ)).integrableOn
      hint.integrableOn (measurableSet_ceMomDistinctEvent m K) fun ω hω ↦ by
      rw [hdn_eq, (ceMom_traj_invariant_on_distinct hm hX hω k hk).1, abs_one]
    linarith [ceMomSampleMeasure_distinctEvent_ge hK]
  exact hset_ge.trans (setIntegral_le_integral hint
    (Filter.Eventually.of_forall fun ω ↦ dualNorm_nonneg N0 (isDefinite_ceMomSeminorm m hm) _))

private lemma errata4b_log_two_lt_one : Real.log 2 < 1 := by
  calc Real.log 2 < Real.log (Real.exp 1) :=
        Real.log_lt_log zero_lt_two (by linarith [Real.add_one_lt_exp (one_ne_zero)])
    _ = 1 := Real.log_exp 1

private lemma errata4b_sqrt_two_e_sq_lt : Real.sqrt (2 * Real.exp 1 ^ 2) < 9 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]
  have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  nlinarith [Real.exp_pos 1]

private lemma ceMom_stochGluonIter_traj {m : ℕ} (hm : 0 < m) {t : Fin 1 → ℝ}
    (ht : ∀ i, 0 ≤ t i) :
    let N : Fin 1 → Seminorm ℝ (EuclideanSpace ℝ (Fin (m + 1))) := fun _ ↦ ceMomSeminorm m hm
    let hN : ∀ i, (N i).IsDefinite := fun _ ↦ isDefinite_ceMomSeminorm m hm
    let lmo := fun i ↦ canonicalUnitBallLMO (N i) (hN i)
    let ξ : ℕ → (ℕ → Fin m × Bool) → Fin m × Bool := fun k ω ↦ ω k
    let β : ℕ → ℝ := fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let step : ℕ → PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) →
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) →
        PiLp 2 (fun _ : Fin 1 ↦ EuclideanSpace ℝ (Fin (m + 1))) → Fin 1 → ℝ :=
      fun k _ _ _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))
    IsStochGluonTrajectory N ξ (ceMomStochGrad m) β
      (fun k _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) (ceMomX0 m) (ceMomX0 m)
      (stochGluonIter lmo ξ (ceMomStochGrad m) β step (ceMomX0 m) (ceMomX0 m))
      (stochGluonMom lmo ξ (ceMomStochGrad m) β step (ceMomX0 m) (ceMomX0 m)) := by
  intro N hN lmo ξ β step
  exact isStochGluonTrajectory_stochGluonIter (N := N) hN (isMeasurableUnitBallLMO_canonical hN)
    ξ (measurable_ceMomStochGrad m) β (fun (_ : ℕ) (_ : Fin 1) ↦ measurable_const)
    (fun k _ _ _ i ↦ mul_nonneg (ht i) (by positivity)) (ceMomX0 m) (ceMomX0 m)

/-- **Errata 4b (Part 1, `arXiv:2505.13416v1`, `theorem:3_appendix`, lines 1108–1115)**:
all hypotheses of Theorem 8 Part 1 hold on `ceMomSeminorm (4 * K^2)` (`K = 2^44`, `L⁰ = ![1]`,
`L¹ = ![0]`, `σ = 2`, `t = ![1]`, `Δ⁰ = 1/2`), yet for `stochGluonIter` with
`canonicalUnitBallLMO`, the Theorem 8 Part 1 upper bound is strictly smaller than `7 / 8 ≤ LHS`. -/
theorem errata_theorem8_part1_counterexample :
    let K : ℕ := 2 ^ 44
    let m : ℕ := 4 * K ^ 2
    have hm : 0 < m := by positivity
    let N : Fin 1 → Seminorm ℝ (EuclideanSpace ℝ (Fin (m + 1))) := fun _ ↦ ceMomSeminorm m hm
    let hN : ∀ i, (N i).IsDefinite := fun _ ↦ isDefinite_ceMomSeminorm m hm
    let L0 : Fin 1 → ℝ := ![1]
    let L1 : Fin 1 → ℝ := ![0]
    let f := ceMomObj m
    let X0 := ceMomX0 m
    let σ : ℝ := 2
    let D := ceMomNoiseMeasure m hm
    let P := ceMomSampleMeasure m hm
    let ξ : ℕ → (ℕ → Fin m × Bool) → Fin m × Bool := fun k ω ↦ ω k
    let g_stoch := ceMomStochGrad m
    let t : Fin 1 → ℝ := ![1]
    let β : ℕ → ℝ := fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let lmo := fun i ↦ canonicalUnitBallLMO (N i) (hN i)
    let X := stochGluonIter lmo ξ g_stoch β (fun k _ _ _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))))
      X0 X0
    let M := stochGluonMom lmo ξ g_stoch β (fun k _ _ _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ))))
      X0 X0
    let lhs := (Finset.range K).inf' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun k ↦ ∑ i : Fin 1, t i * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)
    let rhs := initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
      (∑ i : Fin 1, (σ * t i * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
        L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K))) / (K : ℝ) ^ (1 / 4 : ℝ)
    (∀ i, (N i).IsDefinite) ∧ ConvexOn ℝ Set.univ f ∧
      IsLayerwiseL0L1Smooth N L0 L1 f ∧ BddBelow (Set.range f) ∧ (∀ i, L1 i = 0) ∧
      (∀ i, 0 < t i) ∧ 0 < initSuboptimality f X0 ∧
      IsUnbiasedBoundedVar N D f g_stoch σ ∧ IsIIDSample ξ D P ∧
      IsStochGluonTrajectory N ξ g_stoch β
        (fun k _ i ↦ t i * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 X0 X M ∧
      rhs < 7 / 8 ∧ (7 / 8 : ℝ) ≤ lhs ∧ rhs < lhs := by
  intro K m hm N hN L0 L1 f X0 σ D P ξ g_stoch t β lmo X M lhs rhs
  have htraj := ceMom_stochGluonIter_traj hm (t := t) (fun i ↦ by fin_cases i; norm_num [t])
  have hlhs_ge : (7 / 8 : ℝ) ≤ lhs := by
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    rw [Fin.sum_univ_one, show t 0 = 1 from rfl, one_mul]
    exact ceMom_integral_dualNorm_layerGrad_ge (by omega : 1 ≤ K)
      (fun n _ ↦ by simp [t]) htraj (Finset.mem_range.mp hk)
  have hrhs_lt : rhs < 7 / 8 := by
    have hK_rpow : (K : ℝ) ^ (1 / 4 : ℝ) = 2048 := by
      rw [show (K : ℝ) = ((2048 : ℝ) ^ (4 : ℕ)) by dsimp [K]; norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlogK : Real.log K < 44 := by
      rw [show (K : ℝ) = (2 : ℝ) ^ (44 : ℕ) by dsimp [K]; norm_num, Real.log_pow]
      push_cast
      linarith [errata4b_log_two_lt_one]
    have hnum : initSuboptimality f X0 +
        ∑ i : Fin 1, (σ * t i * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
          L0 i * t i ^ 2 * (87 / 2 + 14 * Real.log K)) < 1792 := by
      rw [initSuboptimality_ceMomObj_ceMomX0, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, t, L0, σ, one_pow, mul_one]
      have hmul : 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K ≤ 2 * (9 / 2) * 44 :=
        mul_le_mul (mul_le_mul_of_nonneg_left errata4b_sqrt_two_e_sq_lt.le zero_le_two)
          hlogK.le (Real.log_nonneg (by dsimp [K]; norm_num)) (by positivity)
      norm_num at hlogK hmul ⊢
      linarith
    dsimp [rhs]; rw [← add_div, hK_rpow]; linarith
  exact ⟨hN, convexOn_ceMomObj m, isLayerwiseL0L1Smooth_ceMomObj m hm (le_refl (0 : ℝ)),
    bddBelow_range_ceMomObj m, fun i ↦ by fin_cases i; rfl, fun i ↦ by fin_cases i; norm_num [t],
    by rw [initSuboptimality_ceMomObj_ceMomX0]; norm_num, isUnbiasedBoundedVar_ceMomStochGrad m hm,
    isIIDSample_ceMomSampleMeasure m hm, htraj, hrhs_lt, hlhs_ge, hrhs_lt.trans_le hlhs_ge⟩

/-- **Errata 4b (Part 2, `arXiv:2505.13416v1`, `theorem:3_appendix`, lines 1108–1121)**:
all hypotheses of Theorem 8 Part 2 hold on `ceMomSeminorm (4 * K^2)` (`K = 2^48`, `L⁰ = ![1]`,
`L¹ = ![1/12]`, `σ = 2`, `t_0 = (12 * L¹_0)⁻¹ = 1`, `Δ⁰ = 1/2`), yet for `stochGluonIter` with
`canonicalUnitBallLMO`, the Theorem 8 Part 2 upper bound is strictly smaller than `7 / 8 ≤ LHS`. -/
theorem errata_theorem8_part2_counterexample :
    let K : ℕ := 2 ^ 48
    let m : ℕ := 4 * K ^ 2
    have hm : 0 < m := by positivity
    let N : Fin 1 → Seminorm ℝ (EuclideanSpace ℝ (Fin (m + 1))) := fun _ ↦ ceMomSeminorm m hm
    let hN : ∀ i, (N i).IsDefinite := fun _ ↦ isDefinite_ceMomSeminorm m hm
    let L0 : Fin 1 → ℝ := ![1]
    let L1 : Fin 1 → ℝ := ![1 / 12]
    let f := ceMomObj m
    let X0 := ceMomX0 m
    let σ : ℝ := 2
    let D := ceMomNoiseMeasure m hm
    let P := ceMomSampleMeasure m hm
    let ξ : ℕ → (ℕ → Fin m × Bool) → Fin m × Bool := fun k ω ↦ ω k
    let g_stoch := ceMomStochGrad m
    let β : ℕ → ℝ := fun k ↦ 1 - ((k + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    let lmo := fun i ↦ canonicalUnitBallLMO (N i) (hN i)
    let X := stochGluonIter lmo ξ g_stoch β
      (fun k _ _ _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 X0
    let M := stochGluonMom lmo ξ g_stoch β
      (fun k _ _ _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 X0
    let lhs := (Finset.range K).inf' ⟨0, Finset.mem_range.mpr (by positivity)⟩
      (fun k ↦ ∑ i : Fin 1, (12 * L1 i)⁻¹ * ∫ ω, dualNorm (N i) (layerGrad f (X k ω) i) ∂P)
    let rhs := 2 * initSuboptimality f X0 / (K : ℝ) ^ (1 / 4 : ℝ) +
      (∑ i : Fin 1, (σ / (6 * L1 i) * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
        L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K))) / (K : ℝ) ^ (1 / 4 : ℝ)
    (∀ i, (N i).IsDefinite) ∧ ConvexOn ℝ Set.univ f ∧
      IsLayerwiseL0L1Smooth N L0 L1 f ∧ BddBelow (Set.range f) ∧ (∀ i, L1 i ≠ 0) ∧
      0 < initSuboptimality f X0 ∧
      IsUnbiasedBoundedVar N D f g_stoch σ ∧ IsIIDSample ξ D P ∧
      IsStochGluonTrajectory N ξ g_stoch β
        (fun k _ i ↦ (12 * L1 i)⁻¹ * ((k + 1 : ℝ) ^ (-(3 / 4 : ℝ)))) X0 X0 X M ∧
      rhs < 7 / 8 ∧ (7 / 8 : ℝ) ≤ lhs ∧ rhs < lhs := by
  intro K m hm N hN L0 L1 f X0 σ D P ξ g_stoch β lmo X M lhs rhs
  have htraj := ceMom_stochGluonIter_traj hm (t := fun i ↦ (12 * L1 i)⁻¹)
    (fun i ↦ by fin_cases i; norm_num [L1])
  have hlhs_ge : (7 / 8 : ℝ) ≤ lhs := by
    refine Finset.le_inf' _ _ fun k hk ↦ ?_
    rw [Fin.sum_univ_one, show (12 * L1 (0 : Fin 1))⁻¹ = 1 by norm_num [L1], one_mul]
    exact ceMom_integral_dualNorm_layerGrad_ge (by omega : 1 ≤ K)
      (fun n _ ↦ by simp [L1]) htraj (Finset.mem_range.mp hk)
  have hrhs_lt : rhs < 7 / 8 := by
    have hK_rpow : (K : ℝ) ^ (1 / 4 : ℝ) = 4096 := by
      rw [show (K : ℝ) = ((4096 : ℝ) ^ (4 : ℕ)) by dsimp [K]; norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlogK : Real.log K < 48 := by
      rw [show (K : ℝ) = (2 : ℝ) ^ (48 : ℕ) by dsimp [K]; norm_num, Real.log_pow]
      push_cast
      linarith [errata4b_log_two_lt_one]
    have hnum : 2 * initSuboptimality f X0 +
        ∑ i : Fin 1, (σ / (6 * L1 i) * (7 + 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K) +
          L0 i / (144 * L1 i ^ 2) * (87 + 28 * Real.log K)) < 3584 := by
      rw [initSuboptimality_ceMomObj_ceMomX0, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero, L1, L0, σ]
      have hmul : 2 * Real.sqrt (2 * Real.exp 1 ^ 2) * Real.log K ≤ 2 * (9 / 2) * 48 :=
        mul_le_mul (mul_le_mul_of_nonneg_left errata4b_sqrt_two_e_sq_lt.le zero_le_two)
          hlogK.le (Real.log_nonneg (by dsimp [K]; norm_num)) (by positivity)
      norm_num at hlogK hmul ⊢
      linarith
    dsimp [rhs]; rw [← add_div, hK_rpow]; linarith
  exact ⟨hN, convexOn_ceMomObj m,
    isLayerwiseL0L1Smooth_ceMomObj m hm (by norm_num : (0 : ℝ) ≤ 1 / 12),
    bddBelow_range_ceMomObj m, fun i ↦ by fin_cases i; norm_num [L1],
    by rw [initSuboptimality_ceMomObj_ceMomX0]; norm_num, isUnbiasedBoundedVar_ceMomStochGrad m hm,
    isIIDSample_ceMomSampleMeasure m hm, htraj, hrhs_lt, hlhs_ge, hrhs_lt.trans_le hlhs_ge⟩

end Errata4bCounterexample

end Papers.arxiv_2505_13416
