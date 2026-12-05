module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Count

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Adversarial Training Objectives, PGD Projection, and Knowledge-Distillation Loss

This module formalizes the general adversarial-training, projected gradient descent (PGD), and
soft-label knowledge-distillation adversarial training (KD-AT) objectives from Section 2 of
Zeming Wei, Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in
Adversarial Training"* (`arXiv:2506.05032v1`):

1. **Standard and min-max adversarial training objectives (`Section 2.1`)**:
   - `Papers.arxiv_2506_05032.empiricalStandardObjective`,
     `Papers.arxiv_2506_05032.worstCaseSampleLoss`, and
     `Papers.arxiv_2506_05032.empiricalATObjective`: empirical min-max adversarial training
     objective over any `[NormedAddCommGroup X]` perturbation ball (including $\ell_p$ and
     $\ell_\infty$ balls), with domination over standard empirical loss and radius monotonicity.
2. **Projected gradient descent (`Section 2.1`)**:
   - `Papers.arxiv_2506_05032.linftyBallProj` and `Papers.arxiv_2506_05032.pgdStep`: exact
     $\ell_\infty$-ball clamping projection (proven nearest-point optimal) and PGD ascent step.
3. **Softmax cross-entropy and KD-AT loss (`Section 2.3`)**:
   - `Papers.arxiv_2506_05032.crossEntropyLogits`,
     `Papers.arxiv_2506_05032.softmaxMeasure`, and `Papers.arxiv_2506_05032.kdATLoss`:
     multiclass cross-entropy on logits, temperature-scaled softmax probability measures on
     `Fin K`, exact finite-sum Kullback–Leibler divergence formula, and KD-AT loss nonnegativity.

## Main declarations

- `Papers.arxiv_2506_05032.empiricalStandardObjective`,
  `Papers.arxiv_2506_05032.worstCaseSampleLoss`,
  `Papers.arxiv_2506_05032.loss_le_worstCaseSampleLoss`,
  `Papers.arxiv_2506_05032.worstCaseSampleLoss_mono_radius`,
  `Papers.arxiv_2506_05032.empiricalATObjective`,
  `Papers.arxiv_2506_05032.empiricalStandardObjective_le_empiricalATObjective`,
  `Papers.arxiv_2506_05032.empiricalATObjective_mono_radius`.
- `Papers.arxiv_2506_05032.linftyBallProj`,
  `Papers.arxiv_2506_05032.linftyBallProj_mem_closedBall`,
  `Papers.arxiv_2506_05032.linftyBallProj_eq_self`,
  `Papers.arxiv_2506_05032.dist_linftyBallProj_le`,
  `Papers.arxiv_2506_05032.pgdStep`,
  `Papers.arxiv_2506_05032.pgdStep_mem_closedBall`.
- `Papers.arxiv_2506_05032.crossEntropyLogits`,
  `Papers.arxiv_2506_05032.crossEntropyLogits_eq_neg_log_softmax`,
  `Papers.arxiv_2506_05032.crossEntropyLogits_nonneg`,
  `Papers.arxiv_2506_05032.softmaxMeasure`,
  `Papers.arxiv_2506_05032.isProbabilityMeasure_softmaxMeasure`,
  `Papers.arxiv_2506_05032.klDiv_softmaxMeasure_eq`,
  `Papers.arxiv_2506_05032.kdATLoss`,
  `Papers.arxiv_2506_05032.kdATLoss_nonneg`.

## Source correspondence

- Section 2.1: `worstCaseSampleLoss`, `empiricalATObjective`,
  `empiricalStandardObjective_le_empiricalATObjective`, `empiricalATObjective_mono_radius`.
- Section 2.1: `linftyBallProj`, `linftyBallProj_mem_closedBall`,
  `dist_linftyBallProj_le`, `pgdStep`, `pgdStep_mem_closedBall`.
- Section 2.3: `crossEntropyLogits`, `softmaxMeasure`,
  `klDiv_softmaxMeasure_eq`, `kdATLoss`, `kdATLoss_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real InformationTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2506_05032

/-! ### Empirical standard and adversarial training objectives -/

section AdversarialObjectives

variable {X Y Z : Type*}

/-- Empirical standard training objective `(N : ℝ)⁻¹ * ∑ i, loss (f (samples i).1) (samples i).2`.
Evaluates to `0` when `N = 0`. -/
noncomputable def empiricalStandardObjective {N : ℕ} (f : X → Z) (loss : Z → Y → ℝ)
    (samples : Fin N → X × Y) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, loss (f (samples i).1) (samples i).2

/-- Definitional expansion of `empiricalStandardObjective`. -/
lemma empiricalStandardObjective_def {N : ℕ} (f : X → Z) (loss : Z → Y → ℝ)
    (samples : Fin N → X × Y) :
    empiricalStandardObjective f loss samples =
      (N : ℝ)⁻¹ * ∑ i : Fin N, loss (f (samples i).1) (samples i).2 :=
  rfl

section WithNorm

variable [NormedAddCommGroup X]

/-- Worst-case sample loss `sup_{‖δ‖ ≤ ε} loss (f (x + δ)) y` over the closed perturbation ball
of radius `ε` in `X`. -/
noncomputable def worstCaseSampleLoss (f : X → Z) (loss : Z → Y → ℝ) (ε : ℝ) (x : X)
    (y : Y) : ℝ :=
  sSup ((fun δ : X ↦ loss (f (x + δ)) y) '' Metric.closedBall 0 ε)

/-- Definitional expansion of `worstCaseSampleLoss`. -/
lemma worstCaseSampleLoss_def (f : X → Z) (loss : Z → Y → ℝ) (ε : ℝ) (x : X) (y : Y) :
    worstCaseSampleLoss f loss ε x y =
      sSup ((fun δ : X ↦ loss (f (x + δ)) y) '' Metric.closedBall 0 ε) :=
  rfl

/-- Clean sample loss is bounded above by the adversarial worst-case loss when `0 ≤ ε` and the
perturbed losses are bounded above on the perturbation ball. -/
theorem loss_le_worstCaseSampleLoss (f : X → Z) (loss : Z → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (x : X) (y : Y)
    (hbdd : BddAbove ((fun δ : X ↦ loss (f (x + δ)) y) '' Metric.closedBall 0 ε)) :
    loss (f x) y ≤ worstCaseSampleLoss f loss ε x y := by
  rw [worstCaseSampleLoss_def]
  refine le_csSup hbdd ⟨0, ?_, by simp⟩
  simp [Metric.mem_closedBall, hε]

/-- Worst-case sample loss is nondecreasing in the perturbation radius `ε` when perturbed losses
are bounded above on the larger ball. -/
theorem worstCaseSampleLoss_mono_radius (f : X → Z) (loss : Z → Y → ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (x : X) (y : Y)
    (hbdd : BddAbove ((fun δ : X ↦ loss (f (x + δ)) y) '' Metric.closedBall 0 ε₂)) :
    worstCaseSampleLoss f loss ε₁ x y ≤ worstCaseSampleLoss f loss ε₂ x y := by
  rw [worstCaseSampleLoss_def, worstCaseSampleLoss_def]
  refine csSup_le_csSup hbdd ?_ ?_
  · exact ⟨loss (f x) y, ⟨0, by simp [Metric.mem_closedBall, hε₁], by simp⟩⟩
  · exact Set.image_mono (Metric.closedBall_subset_closedBall hε)

/-- Empirical adversarial training objective
`(N : ℝ)⁻¹ * ∑ i, sup_{‖δ‖ ≤ ε} loss (f (x_i + δ)) y_i`. Evaluates to `0` when `N = 0`. -/
noncomputable def empiricalATObjective {N : ℕ} (f : X → Z) (loss : Z → Y → ℝ) (ε : ℝ)
    (samples : Fin N → X × Y) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, worstCaseSampleLoss f loss ε (samples i).1 (samples i).2

/-- Definitional expansion of `empiricalATObjective`. -/
lemma empiricalATObjective_def {N : ℕ} (f : X → Z) (loss : Z → Y → ℝ) (ε : ℝ)
    (samples : Fin N → X × Y) :
    empiricalATObjective f loss ε samples =
      (N : ℝ)⁻¹ * ∑ i : Fin N, worstCaseSampleLoss f loss ε (samples i).1 (samples i).2 :=
  rfl

/-- The empirical adversarial training objective dominates the empirical standard training
objective whenever `0 ≤ ε` and every sample perturbation ball has bounded-above losses. -/
theorem empiricalStandardObjective_le_empiricalATObjective {N : ℕ} (f : X → Z)
    (loss : Z → Y → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (samples : Fin N → X × Y)
    (hbdd : ∀ i : Fin N,
      BddAbove ((fun δ : X ↦
        loss (f ((samples i).1 + δ)) (samples i).2) '' Metric.closedBall 0 ε)) :
    empiricalStandardObjective f loss samples ≤ empiricalATObjective f loss ε samples := by
  rw [empiricalStandardObjective_def, empiricalATObjective_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact loss_le_worstCaseSampleLoss f loss hε (samples i).1 (samples i).2 (hbdd i)

/-- The empirical adversarial training objective is nondecreasing in the perturbation radius `ε`.
-/
theorem empiricalATObjective_mono_radius {N : ℕ} (f : X → Z) (loss : Z → Y → ℝ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) (samples : Fin N → X × Y)
    (hbdd : ∀ i : Fin N,
      BddAbove
        ((fun δ : X ↦ loss (f ((samples i).1 + δ)) (samples i).2) '' Metric.closedBall 0 ε₂)) :
    empiricalATObjective f loss ε₁ samples ≤ empiricalATObjective f loss ε₂ samples := by
  rw [empiricalATObjective_def, empiricalATObjective_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
  exact worstCaseSampleLoss_mono_radius f loss hε₁ hε (samples i).1 (samples i).2 (hbdd i)

end WithNorm

end AdversarialObjectives

/-! ### Projected gradient descent and `ℓ_∞` projection -/

section ProjectedGradientDescent

/-- Coordinatewise clamping projection `Π_{B_∞(x, ε)}(z)` onto the `ℓ_∞` closed ball of radius
`ε` centered at `x : Fin d → ℝ`. -/
def linftyBallProj {d : ℕ} (x : Fin d → ℝ) (ε : ℝ) (z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ max (x i - ε) (min (x i + ε) (z i))

/-- Definitional expansion of `linftyBallProj`. -/
lemma linftyBallProj_def {d : ℕ} (x : Fin d → ℝ) (ε : ℝ) (z : Fin d → ℝ) :
    linftyBallProj x ε z = fun i ↦ max (x i - ε) (min (x i + ε) (z i)) :=
  rfl

/-- Coordinatewise evaluation of `linftyBallProj`. -/
@[simp, grind =]
lemma linftyBallProj_apply {d : ℕ} (x : Fin d → ℝ) (ε : ℝ) (z : Fin d → ℝ) (i : Fin d) :
    linftyBallProj x ε z i = max (x i - ε) (min (x i + ε) (z i)) :=
  rfl

/-- For `0 ≤ ε`, the clamping projection `linftyBallProj x ε z` lies inside `Metric.closedBall x ε`.
-/
theorem linftyBallProj_mem_closedBall {d : ℕ} (x : Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (z : Fin d → ℝ) :
    linftyBallProj x ε z ∈ Metric.closedBall x ε := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hε]
  intro i
  rw [Real.dist_eq, abs_sub_le_iff, linftyBallProj_apply]
  constructor
  · have h1 : min (x i + ε) (z i) ≤ x i + ε := min_le_left _ _
    have h2 : x i - ε ≤ x i + ε := by linarith
    linarith [max_le h2 h1]
  · linarith [le_max_left (x i - ε) (min (x i + ε) (z i))]

/-- `linftyBallProj x ε` acts as the identity on points already inside `Metric.closedBall x ε`. -/
theorem linftyBallProj_eq_self {d : ℕ} {x z : Fin d → ℝ} {ε : ℝ}
    (hz : z ∈ Metric.closedBall x ε) :
    linftyBallProj x ε z = z := by
  have hε : 0 ≤ ε := dist_nonneg.trans (Metric.mem_closedBall.mp hz)
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hz
  ext i
  have hzi : x i - ε ≤ z i ∧ z i ≤ x i + ε := by
    have h := abs_sub_le_iff.mp (by simpa [Real.dist_eq] using hz i)
    exact ⟨by linarith, by linarith⟩
  rw [linftyBallProj_apply, min_eq_right hzi.2, max_eq_right hzi.1]

/-- Nearest-point optimality: for `0 ≤ ε` and every `y ∈ Metric.closedBall x ε`,
`linftyBallProj x ε z` is at least as close to `z` in `ℓ_∞` distance as `y`. -/
theorem dist_linftyBallProj_le {d : ℕ} (x : Fin d → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (z y : Fin d → ℝ)
    (hy : y ∈ Metric.closedBall x ε) :
    dist z (linftyBallProj x ε z) ≤ dist z y := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hε] at hy
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  have hyi : x i - ε ≤ y i ∧ y i ≤ x i + ε := by
    have h := abs_sub_le_iff.mp (by simpa [Real.dist_eq] using hy i)
    exact ⟨by linarith, by linarith⟩
  have hcoord : |z i - linftyBallProj x ε z i| ≤ |z i - y i| := by
    rw [linftyBallProj_apply]
    rcases le_total (z i) (x i - ε) with hlo | hlo
    · have hlt : z i ≤ x i + ε := by linarith
      rw [min_eq_right hlt, max_eq_left (by linarith)]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total (z i) (x i + ε) with hmid | hhi
      · rw [min_eq_right hmid, max_eq_right hlo, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [min_eq_left hhi, max_eq_right (by linarith)]
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
  calc
    dist (z i) (linftyBallProj x ε z i) = |z i - linftyBallProj x ε z i| := Real.dist_eq _ _
    _ ≤ |z i - y i| := hcoord
    _ = dist (z i) (y i) := (Real.dist_eq _ _).symm
    _ ≤ dist z y := dist_le_pi_dist z y i

/-- Single projected gradient ascent (PGD) update for `ℓ_∞` adversarial perturbation generation:
`Π_{B_∞(x, ε)}(x^t + α * sign(∇_x loss(x^t)))`. -/
noncomputable def pgdStep {d : ℕ} (loss : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε α : ℝ)
    (xt : Fin d → ℝ) : Fin d → ℝ :=
  linftyBallProj x ε (fun i ↦ xt i + α * Real.sign (fderiv ℝ loss xt (Pi.single i 1)))

/-- Definitional expansion of `pgdStep`. -/
lemma pgdStep_def {d : ℕ} (loss : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε α : ℝ)
    (xt : Fin d → ℝ) :
    pgdStep loss x ε α xt =
      linftyBallProj x ε (fun i ↦ xt i + α * Real.sign (fderiv ℝ loss xt (Pi.single i 1))) :=
  rfl

/-- Coordinatewise evaluation of `pgdStep`. -/
@[simp, grind =]
lemma pgdStep_apply {d : ℕ} (loss : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (ε α : ℝ)
    (xt : Fin d → ℝ) (i : Fin d) :
    pgdStep loss x ε α xt i =
      max (x i - ε) (min (x i + ε) (xt i + α * Real.sign (fderiv ℝ loss xt (Pi.single i 1)))) :=
  rfl

/-- Every PGD step remains inside the `ℓ_∞` ball `Metric.closedBall x ε` when `0 ≤ ε`. -/
theorem pgdStep_mem_closedBall {d : ℕ} (loss : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (α : ℝ) (xt : Fin d → ℝ) :
    pgdStep loss x ε α xt ∈ Metric.closedBall x ε :=
  linftyBallProj_mem_closedBall x hε _

end ProjectedGradientDescent

/-! ### Softmax cross-entropy and knowledge-distillation adversarial loss -/

section KnowledgeDistillationLoss

/-- Multiclass cross-entropy loss `-log (softmax(logits)_y) = logSumExp(logits) - logits_y`
for logits `logits : Fin K → ℝ` and target class `y : Fin K`. -/
noncomputable def crossEntropyLogits {K : ℕ} (logits : Fin K → ℝ) (y : Fin K) : ℝ :=
  Finset.univ.logSumExp logits - logits y

/-- Definitional expansion of `crossEntropyLogits`. -/
lemma crossEntropyLogits_def {K : ℕ} (logits : Fin K → ℝ) (y : Fin K) :
    crossEntropyLogits logits y = Finset.univ.logSumExp logits - logits y :=
  rfl

/-- Multiclass cross-entropy on logits equals the negative log-softmax probability. -/
theorem crossEntropyLogits_eq_neg_log_softmax {K : ℕ} [NeZero K] (logits : Fin K → ℝ)
    (y : Fin K) :
    crossEntropyLogits logits y = -Real.log (Finset.univ.softmax logits y) := by
  rw [crossEntropyLogits_def, Finset.log_softmax Finset.univ_nonempty]
  ring

/-- Multiclass cross-entropy loss is nonnegative. -/
theorem crossEntropyLogits_nonneg {K : ℕ} (logits : Fin K → ℝ) (y : Fin K) :
    0 ≤ crossEntropyLogits logits y := by
  rw [crossEntropyLogits_def, sub_nonneg]
  exact Finset.le_logSumExp logits (Finset.mem_univ y)

/-- Temperature-scaled softmax probability measure on `Fin K` with density
`j ↦ softmax (fun k ↦ logits k / T) j` with respect to counting measure. -/
noncomputable def softmaxMeasure {K : ℕ} (logits : Fin K → ℝ) (T : ℝ) : Measure (Fin K) :=
  Measure.count.withDensity fun j ↦
    ENNReal.ofReal (Finset.univ.softmax (fun k ↦ logits k / T) j)

/-- Definitional expansion of `softmaxMeasure`. -/
lemma softmaxMeasure_def {K : ℕ} (logits : Fin K → ℝ) (T : ℝ) :
    softmaxMeasure logits T =
      Measure.count.withDensity fun j ↦
        ENNReal.ofReal (Finset.univ.softmax (fun k ↦ logits k / T) j) :=
  rfl

/-- Singleton real mass under `softmaxMeasure logits T` equals the softmax probability weight. -/
theorem softmaxMeasure_real_singleton {K : ℕ} (logits : Fin K → ℝ) (T : ℝ) (j : Fin K) :
    (softmaxMeasure logits T).real {j} = Finset.univ.softmax (fun k ↦ logits k / T) j := by
  rw [softmaxMeasure_def, Measure.real, withDensity_apply _ (MeasurableSet.singleton j),
    lintegral_singleton _ j, Measure.count_singleton, mul_one]
  exact ENNReal.toReal_ofReal (Finset.softmax_nonneg _ _ j)

/-- When `K ≠ 0`, `softmaxMeasure logits T` is a probability measure on `Fin K`. -/
theorem isProbabilityMeasure_softmaxMeasure {K : ℕ} [NeZero K] (logits : Fin K → ℝ) (T : ℝ) :
    IsProbabilityMeasure (softmaxMeasure logits T) := by
  refine ⟨?_⟩
  rw [softmaxMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_fintype]
  have hsum : (∑ x : Fin K,
      ENNReal.ofReal (Finset.univ.softmax (fun k ↦ logits k / T) x) * Measure.count {x}) =
      ENNReal.ofReal (∑ x : Fin K, Finset.univ.softmax (fun k ↦ logits k / T) x) := by
    simp only [Measure.count_singleton, mul_one]
    exact (ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.softmax_nonneg _ _ x).symm
  rw [hsum, Finset.sum_softmax Finset.univ_nonempty, ENNReal.ofReal_one]

/-- Exact finite-sum log-ratio formula for the Kullback–Leibler divergence between two
temperature-scaled softmax probability distributions on `Fin K`. -/
theorem klDiv_softmaxMeasure_eq {K : ℕ} [NeZero K] (student teacher : Fin K → ℝ) (T : ℝ) :
    InformationTheory.klDiv (softmaxMeasure student T) (softmaxMeasure teacher T) =
      ENNReal.ofReal (∑ j : Fin K,
        Finset.univ.softmax (fun k ↦ student k / T) j *
          Real.log (Finset.univ.softmax (fun k ↦ student k / T) j /
            Finset.univ.softmax (fun k ↦ teacher k / T) j)) := by
  let _ : IsProbabilityMeasure (softmaxMeasure student T) :=
    isProbabilityMeasure_softmaxMeasure student T
  let _ : IsProbabilityMeasure (softmaxMeasure teacher T) :=
    isProbabilityMeasure_softmaxMeasure teacher T
  have hpos : ∀ j : Fin K, softmaxMeasure teacher T {j} ≠ 0 := by
    intro j hzero
    have hj : (softmaxMeasure teacher T).real {j} = 0 := by
      simp [Measure.real, hzero]
    rw [softmaxMeasure_real_singleton] at hj
    exact (Finset.softmax_pos Finset.univ_nonempty (fun k ↦ teacher k / T) j).ne' hj
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hpos]
  simp only [softmaxMeasure_real_singleton, probReal_univ, add_sub_cancel_right]

/-- Knowledge-distillation adversarial training sample loss
`(1 - λ) * crossEntropyLogits student y` plus `λ` times the KL divergence of temperature-scaled
softmax distributions. -/
noncomputable def kdATLoss {K : ℕ} (lam T : ℝ) (studentLogits teacherLogits : Fin K → ℝ)
    (y : Fin K) : ℝ :=
  (1 - lam) * crossEntropyLogits studentLogits y +
    lam * (InformationTheory.klDiv
      (softmaxMeasure studentLogits T) (softmaxMeasure teacherLogits T)).toReal

/-- Definitional expansion of `kdATLoss`. -/
lemma kdATLoss_def {K : ℕ} (lam T : ℝ) (studentLogits teacherLogits : Fin K → ℝ) (y : Fin K) :
    kdATLoss lam T studentLogits teacherLogits y =
      (1 - lam) * crossEntropyLogits studentLogits y +
        lam * (InformationTheory.klDiv
          (softmaxMeasure studentLogits T) (softmaxMeasure teacherLogits T)).toReal :=
  rfl

/-- For interpolation weights `lam ∈ [0, 1]`, `kdATLoss` is nonnegative. -/
theorem kdATLoss_nonneg {K : ℕ} {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (T : ℝ)
    (studentLogits teacherLogits : Fin K → ℝ) (y : Fin K) :
    0 ≤ kdATLoss lam T studentLogits teacherLogits y := by
  rw [kdATLoss_def]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr h1) (crossEntropyLogits_nonneg studentLogits y))
    (mul_nonneg h0 ENNReal.toReal_nonneg)

end KnowledgeDistillationLoss

end Papers.arxiv_2506_05032
