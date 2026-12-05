module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Faraz Ul Abrar, Nicolò Michelusi,
   Erik G. Larsson, "Time-Varying Optimization for Streaming Data Via Temporal Weighting",
   arXiv:2510.13052 (v1), https://arxiv.org/abs/2510.13052v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13052.DiscountedWeighting

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Scalar Quadratic Streaming Benchmark and Non-Vacuity Instantiation

This module formalizes the scalar quadratic loss model from Section 4 (`Numerical Results`,
Equations `(27)`–`(28)`) of Abrar, Michelusi, and Larsson (`arXiv:2510.13052v1`), proving that:
1. `f_t(w) = (μ / 2) * (w - c_t)^2` satisfies Assumption 1 with `L = μ`,
   has sample minimizer `w*_t = c_t`, and has time-varying weighted minimizer
   `w̄*_t = ∑_{i=1}^t a_i(t) c_i`.
2. Any bounded target sequence `|c_t| ≤ C_max` (including the clamped random walk
   `c_{t+1} = max(-C_max, min(c_t + z_{t+1}, C_max))` with `c_0 = 0`) satisfies Assumption 2
   with `C = C_max`.
3. The simulation parameters of Section 4 (`μ = 0.1`, `C_max = 100`, `γ = 0.7`, `η = 2` for
   uniform weights and `η = 2.85` for discounted weights, `E = 10`) jointly satisfy all
   hypotheses of the main tracking error theorems in Sections 3.1 and 3.2.

## Main declarations

* `Papers.arxiv_2510_13052.scalarQuadraticLoss`: scalar quadratic sample loss
  `f_t(w) = (μ / 2) * (w_0 - c_t)^2` on `EuclideanSpace ℝ (Fin 1)`.
* `Papers.arxiv_2510_13052.scalarQuadraticLoss_isSmoothStronglyConvexLossSeq`: Assumption 1
  instantiation with `L = μ`.
* `Papers.arxiv_2510_13052.sampleMinimizer_scalarQuadraticLoss`,
  `Papers.arxiv_2510_13052.globalMinimizer_scalarQuadraticLoss`: exact closed-form sample and
  weighted global minimizers.
* `Papers.arxiv_2510_13052.clampedStep`, `Papers.arxiv_2510_13052.clampedRandomWalk`,
  `Papers.arxiv_2510_13052.abs_clampedRandomWalk_le`: clamped random walk target sequence
  bounded in `[-C_max, C_max]`.
* `Papers.arxiv_2510_13052.uniform_benchmark_joint_bounds`,
  `Papers.arxiv_2510_13052.discounted_benchmark_joint_bounds`: non-vacuous joint instantiations
  of the main uniform and discounted tracking-error theorems on the Section 4 benchmark.

## Source correspondence

* `main.tex` (`arXiv:2510.13052v1`), Section 4:
  - Quadratic loss `f_t(w) = (μ / 2)(w - c_t)^2`: `scalarQuadraticLoss`,
    `scalarQuadraticLoss_isSmoothStronglyConvexLossSeq`.
  - Sample minimizer `w*_t = c_t` and global minimizer `w̄*_t = ∑_{i=1}^t a_i(t) c_i`:
    `sampleMinimizer_scalarQuadraticLoss`, `globalMinimizer_scalarQuadraticLoss`.
  - Clamped random walk `c_{t+1} = max(-C_max, min(c_t + z_{t+1}, C_max))`:
    `clampedStep`, `clampedRandomWalk`, `abs_clampedRandomWalk_le`.
  - Simulation parameter admissibility (`μ = 0.1`, `C_max = 100`, `η = 2`, `η = 2.85`, `γ = 0.7`):
    `uniform_benchmark_joint_bounds`, `discounted_benchmark_joint_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13052

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped BigOperators InnerProductSpace

section ScalarQuadratic

/-- Scalar quadratic sample loss `f_t(w) = (μ / 2) * (w_0 - c_t)^2` on
`EuclideanSpace ℝ (Fin 1)` (Section 4). -/
noncomputable def scalarQuadraticLoss (μ : ℝ) (c : ℕ → ℝ) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (μ / 2) * (w.ofLp 0 - c t) ^ 2

theorem scalarQuadraticLoss_def (μ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    scalarQuadraticLoss μ c t = fun w : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * (w.ofLp 0 - c t) ^ 2 :=
  rfl

@[simp]
theorem scalarQuadraticLoss_apply (μ : ℝ) (c : ℕ → ℝ) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin 1)) :
    scalarQuadraticLoss μ c t w = (μ / 2) * (w.ofLp 0 - c t) ^ 2 :=
  rfl

private lemma hasGradientAt_scalarQuadraticLoss (μ c₀ : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (μ / 2) * (z.ofLp 0 - c₀) ^ 2)
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ μ * (w.ofLp 0 - c₀))) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hcoord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0 - c₀)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).sub_const c₀
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z.ofLp 0 - c₀) ^ 2)
      ((w.ofLp 0 - c₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) +
        (w.ofLp 0 - c₀) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w := by
    convert hcoord.mul hcoord using 1
    ext z
    dsimp only [Pi.mul_apply]
    ring
  have hmul := HasFDerivAt.const_mul hsq (μ / 2)
  convert hmul using 1
  ext v
  simp [PiLp.inner_apply]
  ring

theorem gradient_scalarQuadraticLoss (μ : ℝ) (c : ℕ → ℝ) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin 1)) :
    gradient (scalarQuadraticLoss μ c t) w =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ μ * (w.ofLp 0 - c t)) :=
  (hasGradientAt_scalarQuadraticLoss μ (c t) w).gradient

/-- Each scalar quadratic sample loss is `μ`-smooth (`L = μ`). -/
theorem scalarQuadraticLoss_hasLipschitzGrad {μ : ℝ} (hμ : 0 < μ) (c : ℕ → ℝ) (t : ℕ) :
    TauCeti.HasLipschitzGrad μ (scalarQuadraticLoss μ c t)
      (gradient (scalarQuadraticLoss μ c t)) := by
  refine ⟨hμ.le, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [gradient_scalarQuadraticLoss]
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hasGradientAt_scalarQuadraticLoss μ (c t) w)
  · rw [gradient_scalarQuadraticLoss, gradient_scalarQuadraticLoss]
    have hdiff :
        WithLp.toLp 2 (fun _ : Fin 1 ↦ μ * (x.ofLp 0 - c t)) -
          WithLp.toLp 2 (fun _ : Fin 1 ↦ μ * (y.ofLp 0 - c t)) =
        μ • (x - y) := by
      ext i
      fin_cases i
      simp [sub_eq_add_neg]
      ring
    rw [hdiff, norm_smul, Real.norm_of_nonneg hμ.le]

/-- Each scalar quadratic sample loss is `μ`-strongly convex on `Set.univ`. -/
theorem scalarQuadraticLoss_strongConvexOn (μ : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    StrongConvexOn univ μ (scalarQuadraticLoss μ c t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [scalarQuadraticLoss_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  have hnorm_sq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sq_sqrt (sq_nonneg _)]
  rw [hnorm_sq]
  have hquad :
      (μ / 2) * (a * x.ofLp 0 + b * y.ofLp 0 - c t) ^ 2 +
        a * b * (μ / 2 * (x.ofLp 0 - y.ofLp 0) ^ 2) =
      a * ((μ / 2) * (x.ofLp 0 - c t) ^ 2) + b * ((μ / 2) * (y.ofLp 0 - c t) ^ 2) := by
    have ha1 : b = 1 - a := by linarith
    subst ha1
    ring
  linarith

/-- Assumption 1 holds for `scalarQuadraticLoss μ c` with `L = μ`. -/
theorem scalarQuadraticLoss_isSmoothStronglyConvexLossSeq {μ : ℝ} (hμ : 0 < μ) (c : ℕ → ℝ) :
    IsSmoothStronglyConvexLossSeq μ μ (scalarQuadraticLoss μ c) :=
  ⟨hμ, hμ, fun t _ ↦
    ⟨scalarQuadraticLoss_hasLipschitzGrad hμ c t, scalarQuadraticLoss_strongConvexOn μ c t⟩⟩

/-- Closed-form sample minimizer `w*_t = c_t` (Section 4). -/
theorem sampleMinimizer_scalarQuadraticLoss {μ : ℝ} (hμ : 0 < μ) (c : ℕ → ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    sampleMinimizer (scalarQuadraticLoss μ c) t = WithLp.toLp 2 (fun _ : Fin 1 ↦ c t) := by
  symm
  refine sampleMinimizer_eq_of_isMinOn
    (scalarQuadraticLoss_isSmoothStronglyConvexLossSeq hμ c) ht ?_
  intro w _
  simp only [scalarQuadraticLoss_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Closed-form time-varying weighted minimizer `w̄*_t = ∑_{i=1}^t a_i(t) c_i` (Section 4). -/
theorem globalMinimizer_scalarQuadraticLoss {μ : ℝ} (hμ : 0 < μ) (c : ℕ → ℝ)
    {a : ℕ → ℕ → ℝ} (ha : IsTemporalWeightSchedule a) {t : ℕ} (ht : 1 ≤ t) :
    globalMinimizer (scalarQuadraticLoss μ c) a t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ ∑ i ∈ Finset.Icc 1 t, a i t * c i) := by
  symm
  have hf := scalarQuadraticLoss_isSmoothStronglyConvexLossSeq hμ c
  refine globalMinimizer_eq_of_isMinOn hf ha ht ?_
  intro w _
  set m : ℝ := ∑ i ∈ Finset.Icc 1 t, a i t * c i
  change weightedObjective (scalarQuadraticLoss μ c) a t (WithLp.toLp 2 (fun _ : Fin 1 ↦ m)) ≤
    weightedObjective (scalarQuadraticLoss μ c) a t w
  have hcross : ∑ i ∈ Finset.Icc 1 t, a i t * (m - c i) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [ha.sum_eq_one ht, one_mul, sub_self]
  have hexp : weightedObjective (scalarQuadraticLoss μ c) a t w =
      weightedObjective (scalarQuadraticLoss μ c) a t (WithLp.toLp 2 (fun _ : Fin 1 ↦ m)) +
        (μ / 2) * (w.ofLp 0 - m) ^ 2 := by
    simp only [weightedObjective_apply, scalarQuadraticLoss_apply]
    have hterm : ∀ i ∈ Finset.Icc 1 t,
        a i t * ((μ / 2) * (w.ofLp 0 - c i) ^ 2) =
          a i t * ((μ / 2) * (m - c i) ^ 2) +
            μ * (w.ofLp 0 - m) * (a i t * (m - c i)) +
            a i t * ((μ / 2) * (w.ofLp 0 - m) ^ 2) := by
      intro i _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul, ha.sum_eq_one ht, one_mul]
  rw [hexp]
  have hnonneg : 0 ≤ (μ / 2) * (w.ofLp 0 - m) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  linarith

end ScalarQuadratic

section ClampedRandomWalkAndInstantiation

/-- One step of the clamped random walk `c_{t+1} = max(-C_max, min(c_t + z_{t+1}, C_max))`
(Equation `(28)`). -/
def clampedStep (cMax x z : ℝ) : ℝ :=
  max (-cMax) (min (x + z) cMax)

/-- Clamped random walk sequence initialized at `c_0 = 0` (Equation `(28)`). -/
def clampedRandomWalk (cMax : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => clampedStep cMax (clampedRandomWalk cMax z t) (z (t + 1))

theorem abs_clampedStep_le {cMax : ℝ} (hc : 0 < cMax) (x z : ℝ) :
    |clampedStep cMax x z| ≤ cMax := by
  rw [abs_le, clampedStep]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Every iterate of the clamped random walk lies in `[-C_max, C_max]`. -/
theorem abs_clampedRandomWalk_le {cMax : ℝ} (hc : 0 < cMax) (z : ℕ → ℝ) (t : ℕ) :
    |clampedRandomWalk cMax z t| ≤ cMax := by
  cases t with
  | zero => simp [clampedRandomWalk, hc.le]
  | succ t => exact abs_clampedStep_le hc _ _

/-- Assumption 2 holds for `scalarQuadraticLoss μ (clampedRandomWalk cMax z)` with `C = cMax`. -/
theorem scalarQuadraticLoss_hasBoundedSampleMinimizers {μ cMax : ℝ} (hμ : 0 < μ) (hc : 0 < cMax)
    (z : ℕ → ℝ) :
    HasBoundedSampleMinimizers cMax (scalarQuadraticLoss μ (clampedRandomWalk cMax z)) := by
  refine ⟨hc, fun t ht ↦ ?_⟩
  rw [sampleMinimizer_scalarQuadraticLoss hμ _ ht, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact abs_clampedRandomWalk_le hc z t

/-- **Non-vacuous joint instantiation (Section 4 uniform benchmark)**: with `μ = 0.1`,
`C_max = 100`, `η = 2`, `E = 10`, and `w_0 = 0`, all standing assumptions and step-size
conditions of Section 3.1 hold jointly, yielding both the `O(1 / t)` upper bound and
`ATE = 0`. -/
theorem uniform_benchmark_joint_bounds (z : ℕ → ℝ) :
    let μ : ℝ := 1 / 10
    let cMax : ℝ := 100
    let η : ℝ := 2
    let E : ℕ := 10
    let f := scalarQuadraticLoss μ (clampedRandomWalk cMax z)
    (∀ t ≥ max 1 (uniformThreshold (contractionFactor μ η E)),
      trackingError f uniformWeights η E 0 t ≤
        contractionFactor μ η E ^ t * ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          globalMinimizer f uniformWeights 1‖ +
          driftConstant μ μ cMax * (uniformConst (contractionFactor μ η E) / (t : ℝ))) ∧
    asymptoticTrackingError f uniformWeights η E 0 = 0 := by
  intro μ cMax η E f
  have hμ : 0 < μ := by norm_num [μ]
  have hc : 0 < cMax := by norm_num [cMax]
  have hη0 : 0 < η := by norm_num [η]
  have hη : η ≤ 2 / (μ + μ) := by norm_num [η, μ]
  have hE : 1 ≤ E := by norm_num [E]
  have hf := scalarQuadraticLoss_isSmoothStronglyConvexLossSeq hμ (clampedRandomWalk cMax z)
  have hb := scalarQuadraticLoss_hasBoundedSampleMinimizers hμ hc z
  exact ⟨fun t ht ↦ trackingError_uniform_le hf hb hη0 hη hE 0 ht,
    asymptoticTrackingError_uniform_eq_zero hf hb hη0 hη hE 0⟩

/-- **Non-vacuous joint instantiation (Section 4 discounted benchmark)**: with `μ = 0.1`,
`C_max = 100`, `γ = 0.7`, `η = 2.85`, `E = 10`, and `w_0 = 0`, all standing assumptions and
step-size conditions of Section 3.2 hold jointly, yielding both the finite-time bound
`\eqref{discount_TE_final}` and the asymptotic floor bound `\eqref{remark:ATE_discount}`. -/
theorem discounted_benchmark_joint_bounds (z : ℕ → ℝ) :
    let μ : ℝ := 1 / 10
    let cMax : ℝ := 100
    let γ : ℝ := 7 / 10
    let η : ℝ := 57 / 20
    let E : ℕ := 10
    let f := scalarQuadraticLoss μ (clampedRandomWalk cMax z)
    (∀ t ≥ max 1 (discountThreshold γ (contractionFactor μ η E)),
      trackingError f (discountedWeights γ) η E 0 t ≤
        contractionFactor μ η E ^ t * ‖(0 : EuclideanSpace ℝ (Fin 1)) -
          globalMinimizer f (discountedWeights γ) 1‖ +
          driftConstant μ μ cMax *
            (discountConst γ (contractionFactor μ η E) * (1 - γ) / (1 - γ ^ t))) ∧
    asymptoticTrackingError f (discountedWeights γ) η E 0 ≤
      driftConstant μ μ cMax *
        ((1 - γ) * contractionFactor μ η E / (1 - contractionFactor μ η E)) := by
  intro μ cMax γ η E f
  have hμ : 0 < μ := by norm_num [μ]
  have hc : 0 < cMax := by norm_num [cMax]
  have hγ0 : 0 < γ := by norm_num [γ]
  have hγ1 : γ < 1 := by norm_num [γ]
  have hη0 : 0 < η := by norm_num [η]
  have hη : η ≤ 2 / (μ + μ) := by norm_num [η, μ]
  have hE : 1 ≤ E := by norm_num [E]
  have hf := scalarQuadraticLoss_isSmoothStronglyConvexLossSeq hμ (clampedRandomWalk cMax z)
  have hb := scalarQuadraticLoss_hasBoundedSampleMinimizers hμ hc z
  exact ⟨fun t ht ↦ trackingError_discounted_le hf hb hγ0 hγ1 hη0 hη hE 0 ht,
    asymptoticTrackingError_discounted_le hf hb hγ0 hγ1 hη0 hη hE 0⟩

end ClampedRandomWalkAndInstantiation

end Papers.arxiv_2510_13052

end
