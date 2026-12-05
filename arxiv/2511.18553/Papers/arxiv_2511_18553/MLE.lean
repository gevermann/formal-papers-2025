module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya, Hemant Tyagi, "Matching
   correlated VAR time series", arXiv:2511.18553, https://arxiv.org/abs/2511.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import Papers.arxiv_2511_18553.Defs
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Maximum Likelihood Estimation, Closed-Form Updates, and Relaxed Algorithms for CVAR(1)

Joint Gaussian density and MLE of `CVAR(1)` (`lem:MLE_sigma_known`, `eq:MLE_sigma_known`,
`eq:MLE_2_sigma_known_mat`), noiseless `σ = 0` separability, fixed-`A` and fixed-`P` updates
(`eq:MLE_pi_fixed_A_known_sigma`, `eq:MLE_A_fixed_pi_known_sigma`,
`lem:MLE_A_pi_fixed_sigma_known`), unordered base-series invariance (`rem:unord_base_time_series`,
`rem:LA_agnostic_temporal`), and convex-relaxation and alternating minimization algorithms
(`eq:relaxed_general`, `eq:LA_rounding`, `alg:relaxMLE_round`, `alg:TS_matching_alternating`).

## Main declarations

* `Papers.«arxiv-2511.18553».mleMatObjective`, `Papers.«arxiv-2511.18553».mlePermObjective`,
  `Papers.«arxiv-2511.18553».mleObjective`,
  `Papers.«arxiv-2511.18553».mleMatObjective_eq_sum_colVec`:
  matrix and column-sum MLE objectives and their equivalence.
* `Papers.«arxiv-2511.18553».cvarObsPDFReal`, `Papers.«arxiv-2511.18553».cvarObsPDF`,
  `Papers.«arxiv-2511.18553».cvarMeasure_eq_withDensity`, `Papers.«arxiv-2511.18553».cvarNegLogLik`,
  `Papers.«arxiv-2511.18553».isMinOn_negLogLik_iff_isMinOn_mleObj`: joint observation density,
  pushforward density identity (`σ > 0`), negative log-likelihood, and MLE equivalence.
* `Papers.«arxiv-2511.18553».ae_unique_perm_and_separable_of_sigma_zero`: noiseless `σ = 0`
  uniqueness, penalty-vanishing equivalence, and `A`-objective reduction.
* `Papers.«arxiv-2511.18553».mleFixedAObjective`, `Papers.«arxiv-2511.18553».IsMLEFixedA`,
  `Papers.«arxiv-2511.18553».isMLEFixedA_zero_iff_isLAEstimator`: fixed-`A` MLE and `A = 0` LA
  reduction.
* `Papers.«arxiv-2511.18553».mleAGram`, `Papers.«arxiv-2511.18553».mleACross`,
  `Papers.«arxiv-2511.18553».mleAEstimator`, `Papers.«arxiv-2511.18553».isMinOn_mleAEstimator`,
  `Papers.«arxiv-2511.18553».eq_mleAEstimator_of_isMinOn_of_isUnit`: closed-form pseudoinverse
  `A`-update without invertibility assumptions, and uniqueness when invertible.
* `Papers.«arxiv-2511.18553».unordBaseMLEObjective`,
  `Papers.«arxiv-2511.18553».mleMatObjective_unord_base_invariant`,
  `Papers.«arxiv-2511.18553».convexOn_unordBaseMLEObjective`,
  `Papers.«arxiv-2511.18553».isLAEstimator_mul_permMat_transpose_iff`:
  base reordering invariance and LA temporal agnosticism.
* `Papers.«arxiv-2511.18553».relaxedMLEObj`, `Papers.«arxiv-2511.18553».convexOn_relaxedMLEObj`,
  `Papers.«arxiv-2511.18553».IsRelaxedMLE`, `Papers.«arxiv-2511.18553».IsRoundedPerm`,
  `Papers.«arxiv-2511.18553».relaxMLERoundStep`, `Papers.«arxiv-2511.18553».alternatingMLEIterate`,
  `Papers.«arxiv-2511.18553».mleMatObjective_alternating_A_step_le`:
  convex relaxations, LA rounding, and alternating minimization.

## Source correspondence

* `problem_setup.tex` (`\label{sec:MLE_pi}`, `\label{sec:LA}`),
  `appendix_proofs.tex`
  (`\label{app:proof_MLE_A_pi_fixed_sigma_known}`), and
  `algorithms.tex` (`\label{sec:algos_pi_fixed_A}`,
  `\label{sec:algos_iter}`).

-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix InnerProductSpace Matrix.Norms.Frobenius
namespace Papers.arxiv_2511_18553

/-! ### 1. MLE objectives and joint Gaussian density -/

section Objectives

/-- Matrix Frobenius form of the `CVAR(1)` maximum likelihood objective at noise scale `σ`. -/
def mleMatObjective {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ‖X - A * X * shiftMat T‖ ^ 2 +
    (1 / σ ^ 2) * ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2

/-- Definitional expansion of `mleMatObjective`. -/
lemma mleMatObjective_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    mleMatObjective σ X XSharp A P = ‖X - A * X * shiftMat T‖ ^ 2 + (1 / σ ^ 2) *
      ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2 := rfl

/-- Specialization of `mleMatObjective` to a permutation `π : Equiv.Perm (Fin T)`. -/
def mlePermObjective {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) : ℝ :=
  mleMatObjective σ X XSharp A (permMat π)

/-- Definitional expansion of `mlePermObjective`. -/
lemma mlePermObjective_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) :
    mlePermObjective σ X XSharp A π = mleMatObjective σ X XSharp A (permMat π) := rfl

/-- Column-sum form of the `CVAR(1)` maximum likelihood objective at noise scale `σ`. -/
def mleObjective {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) : ℝ :=
  ∑ t : Fin T, (‖if (t : ℕ) = 0 then colVec X t
      else colVec X t - A.toEuclideanLin (colVec X ⟨(t : ℕ) - 1, by omega⟩)‖ ^ 2 + (1 / σ ^ 2) *
    ‖(if (t : ℕ) = 0 then colVec XSharp (π.symm t) else colVec XSharp (π.symm t) -
        A.toEuclideanLin (colVec XSharp (π.symm ⟨(t : ℕ) - 1, by omega⟩))) -
      (if (t : ℕ) = 0 then colVec X t
        else colVec X t - A.toEuclideanLin (colVec X ⟨(t : ℕ) - 1, by omega⟩))‖ ^ 2)

/-- Definitional expansion of `mleObjective`. -/
lemma mleObjective_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) :
    mleObjective σ X XSharp A π = ∑ t : Fin T, (‖if (t : ℕ) = 0 then colVec X t
        else colVec X t - A.toEuclideanLin (colVec X ⟨(t : ℕ) - 1, by omega⟩)‖ ^ 2 + (1 / σ ^ 2) *
      ‖(if (t : ℕ) = 0 then colVec XSharp (π.symm t) else colVec XSharp (π.symm t) -
          A.toEuclideanLin (colVec XSharp (π.symm ⟨(t : ℕ) - 1, by omega⟩))) -
        (if (t : ℕ) = 0 then colVec X t
          else colVec X t - A.toEuclideanLin (colVec X ⟨(t : ℕ) - 1, by omega⟩))‖ ^ 2) := rfl

/-- Column `t` of `XSharp * permMat π - A * XSharp * permMat π * shiftMat T`. -/
theorem colVec_perm_sub_mul_shiftMat {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (XSharp : Matrix (Fin d) (Fin T) ℝ) (π : Equiv.Perm (Fin T)) (t : Fin T) :
    colVec (XSharp * permMat π - A * XSharp * permMat π * shiftMat T) t =
      if (t : ℕ) = 0 then colVec XSharp (π.symm t)
      else colVec XSharp (π.symm t) -
        A.toEuclideanLin (colVec XSharp (π.symm ⟨(t : ℕ) - 1, by omega⟩)) := by
  have h := colVec_sub_mul_shiftMat A (XSharp * permMat π) t
  rw [← Matrix.mul_assoc A XSharp (permMat π)] at h; simpa only [colVec_mul_permMat] using h

/-- Equivalence between the matrix Frobenius MLE objective and the column-sum MLE objective. -/
theorem mleMatObjective_eq_sum_colVec {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) :
    mleMatObjective σ X XSharp A (permMat π) = mleObjective σ X XSharp A π := by
  rw [mleMatObjective_def, mleObjective_def, frobenius_norm_sq_eq_sum_colVec,
    frobenius_norm_sq_eq_sum_colVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [colVec_sub_mul_shiftMat, colVec_sub, colVec_perm_sub_mul_shiftMat, colVec_sub_mul_shiftMat]

/-- Equivalence between `mlePermObjective` and `mleObjective`. -/
theorem mlePermObjective_eq_mleObjective {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) :
    mlePermObjective σ X XSharp A π = mleObjective σ X XSharp A π :=
  mleMatObjective_eq_sum_colVec σ X XSharp A π

end Objectives

section JointDensity

/-- Real-valued joint probability density of `(X, XSharp)` under `CVAR(1, d, T; A, π, σ)`. -/
def cvarObsPDFReal {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) (σ : ℝ)
    (p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) : ℝ :=
  (2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) * σ ^ (-((d * T : ℕ) : ℝ)) *
    Real.exp (-(1 / 2 : ℝ) * mleMatObjective σ p.1 p.2 A (permMat π))

/-- Definitional expansion of `cvarObsPDFReal`. -/
lemma cvarObsPDFReal_def {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T))
    (σ : ℝ) (p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :
    cvarObsPDFReal A π σ p = (2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) * σ ^ (-((d * T : ℕ) : ℝ)) *
      Real.exp (-(1 / 2 : ℝ) * mleMatObjective σ p.1 p.2 A (permMat π)) := rfl

/-- `ℝ≥0∞`-valued joint probability density of `CVAR(1, d, T; A, π, σ)`. -/
def cvarObsPDF {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) (σ : ℝ)
    (p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cvarObsPDFReal A π σ p)

/-- Definitional expansion of `cvarObsPDF`. -/
lemma cvarObsPDF_def {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T))
    (σ : ℝ) (p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :
    cvarObsPDF A π σ p = ENNReal.ofReal (cvarObsPDFReal A π σ p) := rfl

/-- When `0 < σ`, `cvarObsPDFReal` is strictly positive everywhere. -/
theorem cvarObsPDFReal_pos {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T))
    {σ : ℝ} (hσ : 0 < σ) (p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :
    0 < cvarObsPDFReal A π σ p := by rw [cvarObsPDFReal_def]; positivity

/-- The real-valued density `cvarObsPDFReal` is continuous in `(X, XSharp)`. -/
@[fun_prop] theorem continuous_cvarObsPDFReal {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (π : Equiv.Perm (Fin T)) (σ : ℝ) : Continuous (cvarObsPDFReal (d := d) (T := T) A π σ) := by
  change Continuous fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
    (2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) * σ ^ (-((d * T : ℕ) : ℝ)) * Real.exp (-(1 / 2 : ℝ) *
      (‖p.1 - A * p.1 * shiftMat T‖ ^ 2 + (1 / σ ^ 2) *
        ‖p.2 * permMat π - A * p.2 * permMat π * shiftMat T - (p.1 - A * p.1 * shiftMat T)‖ ^ 2))
  fun_prop

/-- The real-valued density `cvarObsPDFReal` is Borel measurable. -/
@[fun_prop] theorem measurable_cvarObsPDFReal {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (π : Equiv.Perm (Fin T)) (σ : ℝ) : Measurable (cvarObsPDFReal (d := d) (T := T) A π σ) :=
  (continuous_cvarObsPDFReal A π σ).measurable

/-- The `ℝ≥0∞`-valued density `cvarObsPDF` is Borel measurable. -/
@[fun_prop] theorem measurable_cvarObsPDF {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (π : Equiv.Perm (Fin T)) (σ : ℝ) : Measurable (cvarObsPDF (d := d) (T := T) A π σ) :=
  (measurable_cvarObsPDFReal A π σ).ennreal_ofReal

private lemma cvarNoiseMeasure_eq_withDensity (d T : ℕ) :
    cvarNoiseMeasure d T = (volume : Measure (NoiseSpace d T)).withDensity fun ω ↦
      ENNReal.ofReal ((2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * (∑ t : Fin T, ‖ω.1 t‖ ^ 2 + ∑ t : Fin T, ‖ω.2 t‖ ^ 2))) := by
  let w₁ : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal
    ((2 * Real.pi) ^ (-((d * T : ℕ) : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * ∑ t : Fin T, ‖ξ t‖ ^ 2))
  have hw₁ : Measurable w₁ := Measurable.ennreal_ofReal (measurable_const.mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul (Finset.measurable_sum _ fun t _ ↦
      ((continuous_norm.comp (continuous_apply t)).pow 2).measurable))))
  have hpi : (Measure.pi fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
      (volume : Measure (Fin T → EuclideanSpace ℝ (Fin d))).withDensity w₁ := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
      ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
    have hstd : (fun _ : Fin T ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) =
        fun _ : Fin T ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity g :=
      funext fun _ ↦ TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)
    have hsig : ∀ _ : Fin T, SigmaFinite
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity g) := fun _ ↦ by
      rw [← TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin d)]; infer_instance
    rw [hstd, @TauCeti.pi_withDensity (Fin T) _ (fun _ ↦ EuclideanSpace ℝ (Fin d)) _
      (fun _ ↦ volume) _ (fun _ ↦ g) (fun _ ↦ by dsimp only [g]; fun_prop) hsig]
    refine withDensity_congr_ae (.of_forall fun ξ ↦ ?_)
    have hnn : ∀ t ∈ (Finset.univ : Finset (Fin T)),
        0 ≤ (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Real.exp (-‖ξ t‖ ^ 2 / 2) :=
      fun _ _ ↦ by positivity
    dsimp only [g, w₁]; rw [← ENNReal.ofReal_prod_of_nonneg hnn, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.exp_sum]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [cvarNoiseMeasure_def, hpi]
  change (Measure.withDensity volume w₁).prod (Measure.withDensity volume w₁) = _
  rw [prod_withDensity hw₁ hw₁]; refine withDensity_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only [w₁]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [mul_mul_mul_comm, ← Real.rpow_add (by positivity), ← Real.exp_add]; congr 2 <;> ring

private lemma measurePreserving_shear_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddGroup β] [MeasurableAdd₂ β] (ν : Measure β) (μ : Measure α) [SFinite μ] [SFinite ν]
    [ν.IsAddRightInvariant] {g : α → β} (hg : Measurable g) :
    MeasurePreserving (fun p : β × α ↦ (p.1 + g p.2, p.2)) (ν.prod μ) (ν.prod μ) := by
  have hm : Measurable (fun p : β × α ↦ (p.1 + g p.2, p.2)) :=
    (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun x ↦ ?_
  have hpre : (fun y : β ↦ (y, x)) ⁻¹' ((fun p : β × α ↦ (p.1 + g p.2, p.2)) ⁻¹' s) =
      (· + g x) ⁻¹' ((fun y : β ↦ (y, x)) ⁻¹' s) := rfl
  rw [hpre, measure_preimage_add_right]

private lemma trajMatrix_varTrajectory_colVec_sub {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin T) ℝ) :
    trajMatrix (varTrajectory A (colVec (Z - A * Z * shiftMat T))) = Z := by
  cases T with
  | zero => ext i t; exact Fin.elim0 t
  | succ _ =>
    conv_rhs => rw [← trajMatrix_colVec Z]
    congr 1; funext t; induction t using Fin.induction with
    | zero => rw [varTrajectory_zero_index, colVec_sub_mul_shiftMat_zero]
    | succ k hk => rw [varTrajectory_succ, hk, colVec_sub_mul_shiftMat_succ]; abel

private lemma measurePreserving_varTrajectory {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    MeasurePreserving (varTrajectory (T := T) A) volume volume := by
  induction T with
  | zero =>
    refine ⟨measurable_varTrajectory A, ?_⟩
    rw [show varTrajectory (T := 0) A = id from by ext ξ t; exact Fin.elim0 t, Measure.map_id]
  | succ T' ih =>
    let E := EuclideanSpace ℝ (Fin d)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (T' + 1) ↦ E) (Fin.last T')
    let g : (Fin T' → E) → E := fun u ↦ ∑ s : Fin T', (A ^ (T' - (s : ℕ))).toEuclideanLin (u s)
    have hg : Measurable g := Finset.measurable_sum _ fun s _ ↦
      ((A ^ (T' - (s : ℕ))).toEuclideanLin.continuous_of_finiteDimensional).measurable.comp
        (measurable_pi_apply s)
    have hcomp := (((volume_preserving_piFinSuccAbove (fun _ : Fin (T' + 1) ↦ E)
      (Fin.last T')).symm).comp (((MeasurePreserving.id volume).prod ih).comp
      (measurePreserving_shear_left volume volume hg))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin (T' + 1) ↦ E) (Fin.last T'))
    refine hcomp.congr (measurable_varTrajectory A) (ae_of_all _ fun ξ ↦ ?_)
    have he : e ξ = (ξ (Fin.last T'), fun j : Fin T' ↦ ξ j.castSucc) := Prod.ext rfl
      (funext fun j ↦
        congrArg (fun f : Fin T' → Fin (T' + 1) ↦ ξ (f j)) (Fin.succAbove_last (n := T')))
    simp only [Function.comp_apply, Prod.map_apply, id_eq]
    change e.symm (Prod.map id (varTrajectory A) ((e ξ).1 + g (e ξ).2, (e ξ).2)) =
      varTrajectory A ξ
    rw [he, e.symm_apply_eq]; refine Prod.ext ?_ (funext fun j ↦ ?_)
    · change ξ (Fin.last T') + g (fun j : Fin T' ↦ ξ j.castSucc) = varTrajectory A ξ (Fin.last T')
      rw [varTrajectory_apply, Fin.sum_univ_castSucc, add_comm]
      have hlast : (if ((Fin.last T' : Fin (T' + 1)) : ℕ) ≤ ((Fin.last T' : Fin (T' + 1)) : ℕ)
          then (A ^ (((Fin.last T' : Fin (T' + 1)) : ℕ) -
            ((Fin.last T' : Fin (T' + 1)) : ℕ))).toEuclideanLin (ξ (Fin.last T')) else 0) =
          ξ (Fin.last T') := by simp
      rw [hlast]; congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_of_lt s.isLt) h]
    · change varTrajectory A (fun k : Fin T' ↦ ξ k.castSucc) j =
        varTrajectory A ξ ((Fin.last T').succAbove j)
      rw [Fin.succAbove_last, varTrajectory_apply, varTrajectory_apply, Fin.sum_univ_castSucc]
      have hnot : ¬ ((Fin.last T' : Fin (T' + 1)) : ℕ) ≤ (j.castSucc : ℕ) := by
        simp only [Fin.val_last, Fin.val_castSucc]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
      exact Finset.sum_congr rfl fun s _ ↦ by simp only [Fin.val_castSucc]

private noncomputable def trajMatrixEquiv (d T : ℕ) :
    (Fin T → EuclideanSpace ℝ (Fin d)) ≃ᵐ Matrix (Fin d) (Fin T) ℝ where
  toFun := trajMatrix; invFun := colVec
  left_inv := fun ξ ↦ funext (colVec_trajMatrix ξ); right_inv := trajMatrix_colVec
  measurable_toFun := measurable_trajMatrix
  measurable_invFun := measurable_pi_iff.mpr fun t ↦ measurable_colVec t

private lemma measurePreserving_trajMatrixEquiv (d T : ℕ) :
    MeasurePreserving (trajMatrixEquiv d T) volume volume := by
  let e₁ := MeasurableEquiv.piCongrRight fun _ : Fin T ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let e₂ := (MeasurableEquiv.piCurry fun (_ : Fin T) (_ : Fin d) ↦ ℝ).symm
  let e₃ := MeasurableEquiv.piCongrLeft (fun _ : Fin T × Fin d ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin T) (Fin d))
  let e₄ := MeasurableEquiv.toLp 2 ((Fin T × Fin d) → ℝ)
  let e₅ : EuclideanSpace ℝ (Fin T × Fin d) ≃ᵐ Matrix (Fin d) (Fin T) ℝ :=
    (TauCeti.matrixVecMeasurableEquiv 2).symm
  have hcomp :=
    (TauCeti.volume_preserving_matrixVecMeasurableEquiv (m := Fin d) (n := Fin T)).symm.comp
      ((PiLp.volume_preserving_toLp (Fin T × Fin d)).comp
        ((volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ)
          (Equiv.sigmaEquivProd (Fin T) (Fin d))).comp
          ((by simpa [volume_pi] using (TauCeti.measurePreserving_piCurry
              fun (_ : Fin T) (_ : Fin d) ↦ (volume : Measure ℝ)).symm :
            MeasurePreserving e₂ volume volume).comp
            (volume_preserving_pi fun _ ↦ PiLp.volume_preserving_ofLp (Fin d)))))
  refine hcomp.congr (trajMatrixEquiv d T).measurable (ae_of_all _ fun ξ ↦ ?_)
  ext i t; change (e₅ (e₄ (e₃ (e₂ (e₁ ξ))))) i t = trajMatrix ξ i t
  rw [TauCeti.matrixVecMeasurableEquiv_symm_apply]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (Equiv.sigmaEquivProd (Fin T) (Fin d))
    (β := fun _ ↦ ℝ) (e₂ (e₁ ξ)) ⟨t, i⟩)

private lemma map_pi_smul_volume (d T : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    (volume : Measure (Fin T → EuclideanSpace ℝ (Fin d))).map (σ • ·) =
      ENNReal.ofReal |(σ ^ (d * T))⁻¹| • volume := by
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ σ • x) =
      ENNReal.ofReal |(σ ^ d)⁻¹| • volume := by
    simpa [finrank_euclideanSpace_fin] using
      Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hσ
  have hsmul : ENNReal.ofReal |(σ ^ d)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      (ENNReal.ofReal |(σ ^ d)⁻¹|).toNNReal • volume := (ENNReal.smul_def _ _).symm
  have hsig : ∀ _ : Fin T, SigmaFinite
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ σ • x)) := fun _ ↦ by
    rw [h1, hsmul]; infer_instance
  have hsig2 : ∀ _ : Fin T, SigmaFinite
      (ENNReal.ofReal |(σ ^ d)⁻¹| • (volume : Measure (EuclideanSpace ℝ (Fin d)))) := fun _ ↦ by
    rw [hsmul]; infer_instance
  change (Measure.pi fun _ : Fin T ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
    (fun ξ t ↦ σ • ξ t) = _
  rw [Measure.pi_map_pi (hμ := hsig) (fun _ ↦ (measurable_const_smul σ).aemeasurable)]; simp_rw [h1]
  have hpi_eq := @Measure.pi_eq (Fin T) (fun _ ↦ EuclideanSpace ℝ (Fin d)) _ _
    (fun _ ↦ ENNReal.ofReal |(σ ^ d)⁻¹| • volume) hsig2
    (ENNReal.ofReal |(σ ^ (d * T))⁻¹| • volume) fun s _ ↦ by
    rw [smul_apply, smul_eq_mul, volume_pi, Measure.pi_pi]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 2; simp only [abs_inv, abs_pow, inv_pow, ← pow_mul]
  convert hpi_eq

private lemma map_pi_add_left_volume {d T : ℕ} (ξ₁ : Fin T → EuclideanSpace ℝ (Fin d)) :
    (volume : Measure (Fin T → EuclideanSpace ℝ (Fin d))).map (ξ₁ + ·) = volume := by
  have hsig : ∀ i : Fin T,
      SigmaFinite ((volume : Measure (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ξ₁ i + x)) :=
    fun i ↦ by rw [map_add_left_eq_self]; infer_instance
  change (Measure.pi fun _ : Fin T ↦ (volume : Measure (EuclideanSpace ℝ (Fin d)))).map
    (fun ξ t ↦ ξ₁ t + ξ t) = _
  rw [Measure.pi_map_pi (hμ := hsig) (fun t ↦ (measurable_const_add (ξ₁ t)).aemeasurable)]
  exact congrArg Measure.pi (funext fun t ↦ map_add_left_eq_self volume (ξ₁ t))

private lemma measurePreserving_noiseShear (d T : ℕ) :
    MeasurePreserving (fun ω : NoiseSpace d T ↦ (ω.1, ω.1 + ω.2)) volume volume := by
  have hm : Measurable (fun ω : NoiseSpace d T ↦ (ω.1, ω.1 + ω.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  refine ⟨hm, ?_⟩
  change ((volume : Measure (Fin T → EuclideanSpace ℝ (Fin d))).prod volume).map
    (fun ω : NoiseSpace d T ↦ (ω.1, ω.1 + ω.2)) = volume.prod volume
  ext s hs; rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  refine lintegral_congr fun ξ₁ ↦ ?_
  have hpre : Prod.mk ξ₁ ⁻¹' ((fun ω : NoiseSpace d T ↦ (ω.1, ω.1 + ω.2)) ⁻¹' s) =
      (ξ₁ + ·) ⁻¹' (Prod.mk ξ₁ ⁻¹' s) := by ext ξ₂; rfl
  rw [hpre, ← Measure.map_apply (measurable_const_add ξ₁) (measurable_prodMk_left hs),
    map_pi_add_left_volume ξ₁]

/-- Pushforward of `cvarMeasure AStar πStar σ` equals product Lebesgue measure weighted by
`cvarObsPDF AStar πStar σ` whenever `0 < σ`. -/
theorem cvarMeasure_eq_withDensity {d T : ℕ} (AStar : Matrix (Fin d) (Fin d) ℝ)
    (πStar : Equiv.Perm (Fin T)) {σ : ℝ} (hσ : 0 < σ) :
    cvarMeasure AStar πStar σ = volume.withDensity (cvarObsPDF AStar πStar σ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Φ₁ : NoiseSpace d T ≃ᵐ NoiseSpace d T :=
    { toFun := fun ω ↦ (ω.1, σ • ω.2), invFun := fun ω ↦ (ω.1, σ⁻¹ • ω.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (inv_smul_smul₀ hσ.ne' _)
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (smul_inv_smul₀ hσ.ne' _)
      measurable_toFun := measurable_fst.prodMk (measurable_snd.const_smul σ)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.const_smul σ⁻¹) }
  let varEquiv : (Fin T → E) ≃ᵐ (Fin T → E) :=
    { toFun := varTrajectory AStar
      invFun := fun y ↦ colVec (trajMatrix y - AStar * trajMatrix y * shiftMat T)
      left_inv := fun _ ↦ funext fun t ↦ by
        dsimp only; rw [trajMatrix_varTrajectory_sub_mul_shiftMat, colVec_trajMatrix]
      right_inv := fun y ↦ funext fun t ↦ by
        dsimp only
        conv_rhs =>
          rw [← colVec_trajMatrix y t, ← trajMatrix_varTrajectory_colVec_sub AStar (trajMatrix y)]
        rw [colVec_trajMatrix]
      measurable_toFun := measurable_varTrajectory AStar
      measurable_invFun := by
        change Measurable fun y : Fin T → E ↦
          colVec (trajMatrix y - AStar * trajMatrix y * shiftMat T)
        refine measurable_pi_iff.mpr fun t ↦ (measurable_colVec t).comp
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_)
        simp only [Matrix.sub_apply, Matrix.mul_apply, trajMatrix_apply]; dsimp only [E]; fun_prop }
  let Φ₂ : NoiseSpace d T ≃ᵐ NoiseSpace d T := varEquiv.prodCongr varEquiv
  let Φ₃ : NoiseSpace d T ≃ᵐ NoiseSpace d T :=
    { toFun := fun ω ↦ (ω.1, ω.1 + ω.2), invFun := fun ω ↦ (ω.1, ω.2 - ω.1)
      left_inv := fun ⟨ξ₁, ξ₂⟩ ↦ Prod.ext rfl (add_sub_cancel_left ξ₁ ξ₂)
      right_inv := fun ⟨ξ₁, ξ₂⟩ ↦ Prod.ext rfl (add_sub_cancel ξ₁ ξ₂)
      measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst) }
  let πEquiv : (Fin T → E) ≃ᵐ (Fin T → E) := MeasurableEquiv.piCongrLeft (fun _ ↦ E) πStar.symm
  let Φ₄ : NoiseSpace d T ≃ᵐ NoiseSpace d T := (MeasurableEquiv.refl _).prodCongr πEquiv
  let Φ₅ : NoiseSpace d T ≃ᵐ Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ :=
    (trajMatrixEquiv d T).prodCongr (trajMatrixEquiv d T)
  let Φrest := Φ₂.trans (Φ₃.trans (Φ₄.trans Φ₅))
  have hΦ₁_vol : (volume : Measure (NoiseSpace d T)).map Φ₁ =
      ENNReal.ofReal (σ ^ (-((d * T : ℕ) : ℝ))) • volume := by
    have hmp : (volume : Measure (NoiseSpace d T)).map Φ₁ =
        (volume : Measure (Fin T → E)).prod ((volume : Measure (Fin T → E)).map (σ • ·)) := by
      change (volume.prod volume).map (Prod.map id (σ • ·)) = _
      rw [← Measure.map_prod_map volume volume measurable_id (measurable_const_smul σ),
        Measure.map_id]
    rw [hmp, map_pi_smul_volume d T hσ.ne', Measure.prod_smul_right]
    congr 1
    rw [abs_of_pos (inv_pos.mpr (pow_pos hσ _)), ← Real.rpow_natCast, ← Real.rpow_neg hσ.le]
  have hΦrest_mp : MeasurePreserving Φrest volume volume :=
    ((measurePreserving_trajMatrixEquiv d T).prod (measurePreserving_trajMatrixEquiv d T)).comp
      (((MeasurePreserving.id volume).prod
        (volume_measurePreserving_piCongrLeft (fun _ ↦ E) πStar.symm)).comp
        ((measurePreserving_noiseShear d T).comp
          ((measurePreserving_varTrajectory AStar).prod (measurePreserving_varTrajectory AStar))))
  have hπ_apply (u : Fin T → E) (t : Fin T) : πEquiv u t = u (πStar t) := by
    simpa [πEquiv] using
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ E) πStar.symm u (πStar t)
  have hcvar_eq : cvarObsMap AStar πStar σ = ⇑(Φ₁.trans Φrest) := by
    funext ω; apply Prod.ext
    · rfl
    · change trajMatrix (cvarSharpTraj AStar πStar σ ω) =
        trajMatrix (πEquiv (varTrajectory AStar ω.1 + varTrajectory AStar (σ • ω.2)))
      congr 1; funext t
      rw [cvarSharpTraj_apply, cvarPrimeTraj_apply, hπ_apply, Pi.add_apply, varTrajectory_smul,
        Pi.smul_apply]
  have hstep1 : (cvarNoiseMeasure d T).map Φ₁ =
      (volume : Measure (NoiseSpace d T)).withDensity fun ω ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) * σ ^ (-((d * T : ℕ) : ℝ)) *
          Real.exp (-(1 / 2 : ℝ) *
            (∑ t : Fin T, ‖ω.1 t‖ ^ 2 + (1 / σ ^ 2) * ∑ t : Fin T, ‖ω.2 t‖ ^ 2))) := by
    rw [cvarNoiseMeasure_eq_withDensity, MeasurableEquiv.map_withDensity, hΦ₁_vol,
      withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    refine withDensity_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hnorm : ∑ t : Fin T, ‖(Φ₁.symm ω).2 t‖ ^ 2 = (1 / σ ^ 2) * ∑ t : Fin T, ‖ω.2 t‖ ^ 2 := by
      rw [show (Φ₁.symm ω).2 = σ⁻¹ • ω.2 from rfl]
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, mul_pow,
        ← Finset.mul_sum]; ring
    rw [show (Φ₁.symm ω).1 = ω.1 from rfl, hnorm]; ring
  rw [cvarMeasure_def, hcvar_eq, MeasurableEquiv.coe_trans,
    ← Measure.map_map Φrest.measurable Φ₁.measurable, hstep1, MeasurableEquiv.map_withDensity,
    hΦrest_mp.map_eq]
  refine withDensity_congr_ae (.of_forall fun p ↦ ?_)
  rw [cvarObsPDF_def, cvarObsPDFReal_def]
  have hp_inv := Φrest.apply_symm_apply p
  have h1 : trajMatrix (varTrajectory AStar (Φrest.symm p).1) = p.1 := by
    simpa [Φrest, Φ₂, Φ₃, Φ₄, Φ₅, varEquiv, trajMatrixEquiv, MeasurableEquiv.prodCongr] using
      congrArg Prod.fst hp_inv
  have h1' : (Φrest.symm p).1 = colVec (p.1 - AStar * p.1 * shiftMat T) := by
    funext t; rw [← colVec_trajMatrix (Φrest.symm p).1 t,
      ← trajMatrix_varTrajectory_sub_mul_shiftMat AStar (Φrest.symm p).1, h1]
  have h2 : trajMatrix (πEquiv (varTrajectory AStar (Φrest.symm p).1 +
      varTrajectory AStar (Φrest.symm p).2)) = p.2 := by
    simpa [Φrest, Φ₂, Φ₃, Φ₄, Φ₅, varEquiv, trajMatrixEquiv, MeasurableEquiv.prodCongr] using
      congrArg Prod.snd hp_inv
  have h2_perm : trajMatrix (varTrajectory AStar ((Φrest.symm p).1 + (Φrest.symm p).2)) =
      p.2 * permMat πStar := by
    rw [← h2, ← trajMatrix_colVec (trajMatrix _ * permMat πStar)]
    congr 1; funext t; rw [colVec_mul_permMat, colVec_trajMatrix, varTrajectory_add, Pi.add_apply,
      hπ_apply (varTrajectory AStar (Φrest.symm p).1 + varTrajectory AStar (Φrest.symm p).2)
        (πStar.symm t), Equiv.apply_symm_apply, Pi.add_apply]
  have h2' : (Φrest.symm p).2 = colVec (p.2 * permMat πStar -
      AStar * p.2 * permMat πStar * shiftMat T - (p.1 - AStar * p.1 * shiftMat T)) := by
    have hsub := congrArg (fun M ↦ colVec (M - AStar * M * shiftMat T)) h2_perm
    rw [trajMatrix_varTrajectory_sub_mul_shiftMat] at hsub
    have hadd : (Φrest.symm p).1 + (Φrest.symm p).2 =
        colVec (p.2 * permMat πStar - AStar * (p.2 * permMat πStar) * shiftMat T) := by
      funext t; rw [← colVec_trajMatrix ((Φrest.symm p).1 + (Φrest.symm p).2) t]
      exact congrFun hsub t
    calc (Φrest.symm p).2 = ((Φrest.symm p).1 + (Φrest.symm p).2) - (Φrest.symm p).1 := by abel
      _ = colVec (p.2 * permMat πStar - AStar * p.2 * permMat πStar * shiftMat T -
          (p.1 - AStar * p.1 * shiftMat T)) := by
        rw [hadd, h1']; funext t; simp only [Pi.sub_apply, colVec_sub, Matrix.mul_assoc]
  dsimp only
  rw [h1', h2', ← frobenius_norm_sq_eq_sum_colVec, ← frobenius_norm_sq_eq_sum_colVec,
    mleMatObjective_def]

/-- Negative log-likelihood `L(A, π, σ) = -log f_{A, π, σ}(X, XSharp)`. -/
def cvarNegLogLik {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) (σ : ℝ) : ℝ :=
  -Real.log (cvarObsPDFReal A π σ (X, XSharp))

/-- Definitional expansion of `cvarNegLogLik`. -/
lemma cvarNegLogLik_def {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) (σ : ℝ) :
    cvarNegLogLik X XSharp A π σ = -Real.log (cvarObsPDFReal A π σ (X, XSharp)) := rfl

/-- Explicit negative log-likelihood formula for `0 < σ`. -/
theorem neg_log_cvarObsPDFReal {d T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T))
    {σ : ℝ} (hσ : 0 < σ) (X XSharp : Matrix (Fin d) (Fin T) ℝ) :
    -Real.log (cvarObsPDFReal A π σ (X, XSharp)) = (d * T : ℝ) * Real.log σ +
      (d * T : ℝ) * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * mleMatObjective σ X XSharp A (permMat π) := by
  rw [cvarObsPDFReal_def]
  have h2pi : (0 : ℝ) < (2 * Real.pi) ^ (-((d * T : ℕ) : ℝ)) := by positivity
  have hsig : (0 : ℝ) < σ ^ (-((d * T : ℕ) : ℝ)) := by positivity
  have hexp : (0 : ℝ) < Real.exp (-(1 / 2 : ℝ) * mleMatObjective σ X XSharp A (permMat π)) := by
    positivity
  rw [Real.log_mul (mul_pos h2pi hsig).ne' hexp.ne', Real.log_mul h2pi.ne' hsig.ne',
    Real.log_rpow (by positivity), Real.log_rpow hσ, Real.log_exp]; push_cast; ring

/-- Expansion of `cvarNegLogLik` for `0 < σ`. -/
theorem cvarNegLogLik_eq {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) {σ : ℝ} (hσ : 0 < σ) :
    cvarNegLogLik X XSharp A π σ = (d * T : ℝ) * Real.log σ +
      (d * T : ℝ) * Real.log (2 * Real.pi) +
      (1 / 2 : ℝ) * mleMatObjective σ X XSharp A (permMat π) :=
  neg_log_cvarObsPDFReal A π hσ X XSharp

/-- At fixed `σ > 0`, minimizing `cvarNegLogLik` is equivalent to minimizing `mleObjective`. -/
theorem isMinOn_negLogLik_iff_isMinOn_mleObj {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (S : Set (Equiv.Perm (Fin T) × Matrix (Fin d) (Fin d) ℝ))
    (p₀ : Equiv.Perm (Fin T) × Matrix (Fin d) (Fin d) ℝ) :
    IsMinOn (fun p ↦ cvarNegLogLik X XSharp p.2 p.1 σ) S p₀ ↔
      IsMinOn (fun p ↦ mleObjective σ X XSharp p.2 p.1) S p₀ := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, cvarNegLogLik_eq _ _ _ _ hσ,
    mleMatObjective_eq_sum_colVec]
  constructor <;> intro h p hp <;> have hle := h p hp <;> linarith

/-- At fixed `σ > 0`, minimizing `cvarNegLogLik` is equivalent to minimizing `mleMatObjective`. -/
theorem isMinOn_negLogLik_iff_isMinOn_mleMatObj {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    {σ : ℝ} (hσ : 0 < σ) (S : Set (Equiv.Perm (Fin T) × Matrix (Fin d) (Fin d) ℝ))
    (p₀ : Equiv.Perm (Fin T) × Matrix (Fin d) (Fin d) ℝ) :
    IsMinOn (fun p ↦ cvarNegLogLik X XSharp p.2 p.1 σ) S p₀ ↔
      IsMinOn (fun p ↦ mleMatObjective σ X XSharp p.2 (permMat p.1)) S p₀ := by
  simp_rw [isMinOn_negLogLik_iff_isMinOn_mleObj X XSharp hσ S p₀, mleMatObjective_eq_sum_colVec]

end JointDensity

/-! ### 2. Noiseless `σ = 0` separability -/

section NoiselessSeparability

/-- Right multiplication of `XSharp` by `permMat π` equals `X` iff each column `t` of `XSharp`
matches column `π t` of `X`. -/
theorem mul_permMat_eq_iff_colVec {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (π : Equiv.Perm (Fin T)) :
    XSharp * permMat π = X ↔ ∀ t : Fin T, colVec XSharp t = colVec X (π t) := by
  constructor
  · intro h t; simpa only [colVec_mul_permMat, Equiv.symm_apply_apply] using
      congrArg (fun M ↦ colVec M (π t)) h
  · intro h; rw [← trajMatrix_colVec (XSharp * permMat π), ← trajMatrix_colVec X]
    congr 1; funext s; rw [colVec_mul_permMat, h (π.symm s), Equiv.apply_symm_apply]

/-- When `XSharp * P = X` and `σ ≠ 0`, `mleMatObjective` reduces to
`‖X - A * X * shiftMat T‖ ^ 2`. -/
theorem mleMatObjective_of_mul_permMat_eq {d T : ℕ} {σ : ℝ} (_hσ : σ ≠ 0)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (hmatch : XSharp * P = X) :
    mleMatObjective σ X XSharp A P = ‖X - A * X * shiftMat T‖ ^ 2 := by
  rw [mleMatObjective_def, Matrix.mul_assoc A XSharp P, hmatch, sub_self, norm_zero]; norm_num

/-- In the noiseless `CVAR(1)` model (`σ = 0`, `d > 0`), almost surely `πStar` is the unique
permutation with `XSharp * permMat π = X`, the residual difference vanishes iff `π = πStar` for
every `A`, and for any `σ ≠ 0` at `πStar` the objective reduces to
`‖X - A * X * shiftMat T‖ ^ 2`. -/
theorem ae_unique_perm_and_separable_of_sigma_zero {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (hd : 0 < d) {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar 0 μ) :
    ∀ᵐ ω ∂μ,
      (∀ π : Equiv.Perm (Fin T), XSharp ω * permMat π = X ω ↔ π = πStar) ∧
        (∀ (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)),
          XSharp ω * permMat π - A * XSharp ω * permMat π * shiftMat T -
            (X ω - A * X ω * shiftMat T) = 0 ↔ π = πStar) ∧
        ∀ {σ : ℝ}, σ ≠ 0 → ∀ (A : Matrix (Fin d) (Fin d) ℝ),
          mleMatObjective σ (X ω) (XSharp ω) A (permMat πStar) =
            ‖X ω - A * X ω * shiftMat T‖ ^ 2 := by
  filter_upwards [hdata.ae_unique_perm_of_sigma_zero hd] with ω huniq
  have hiff : ∀ π : Equiv.Perm (Fin T), XSharp ω * permMat π = X ω ↔ π = πStar := fun π ↦
    (mul_permMat_eq_iff_colVec (X ω) (XSharp ω) π).trans (huniq π)
  refine ⟨hiff, fun A π ↦ ?_, fun hσ A ↦
    mleMatObjective_of_mul_permMat_eq hσ (X ω) (XSharp ω) A (permMat πStar) ((hiff πStar).mpr rfl)⟩
  constructor
  · intro hres; let Z := XSharp ω * permMat π - X ω
    have hZ : Z - A * Z * shiftMat T = 0 := by
      have heq : Z - A * Z * shiftMat T = XSharp ω * permMat π -
          A * XSharp ω * permMat π * shiftMat T - (X ω - A * X ω * shiftMat T) := by
        simp only [Z, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
      rw [heq, hres]
    have h0 : Z = 0 := by
      have hrec := trajMatrix_varTrajectory_colVec_sub A Z
      have hcol0 : colVec (0 : Matrix (Fin d) (Fin T) ℝ) = 0 := funext colVec_zero
      have hv0 : varTrajectory A (0 : Fin T → EuclideanSpace ℝ (Fin d)) = 0 := by
        ext t : 1; simp [varTrajectory_apply]
      rw [hZ, hcol0, hv0, trajMatrix_zero] at hrec; exact hrec.symm
    exact (hiff π).mp (sub_eq_zero.mp h0)
  · intro hπ; rw [hπ, Matrix.mul_assoc A (XSharp ω) (permMat πStar), (hiff πStar).mpr rfl, sub_self]

end NoiselessSeparability

/-! ### 3. Fixed-`A` and fixed-`P` MLE subproblems -/

section FixedAAndFixedPi

/-- Relaxed fixed-`A` matching objective `f(P; X, XSharp, A, S)`. -/
def relaxedMLEObj {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2

/-- Definitional expansion of `relaxedMLEObj`. -/
lemma relaxedMLEObj_def {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    relaxedMLEObj X XSharp A P =
      ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2 := rfl

/-- Fixed-`A` MLE objective over permutations `π : Equiv.Perm (Fin T)`. -/
def mleFixedAObjective {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) : ℝ :=
  relaxedMLEObj X XSharp A (permMat π)

/-- Definitional expansion of `mleFixedAObjective`. -/
lemma mleFixedAObjective_def {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (π : Equiv.Perm (Fin T)) :
    mleFixedAObjective X XSharp A π = ‖XSharp * permMat π -
      A * XSharp * permMat π * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2 := rfl

/-- Optimality predicate for the fixed-`A` permutation MLE problem. -/
def IsMLEFixedA {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (πHat : Equiv.Perm (Fin T)) : Prop :=
  ∀ π : Equiv.Perm (Fin T), mleFixedAObjective X XSharp A πHat ≤ mleFixedAObjective X XSharp A π

/-- Definitional characterization of `IsMLEFixedA`. -/
@[simp, grind =] lemma isMLEFixedA_iff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (πHat : Equiv.Perm (Fin T)) :
    IsMLEFixedA X XSharp A πHat ↔ ∀ π : Equiv.Perm (Fin T),
      mleFixedAObjective X XSharp A πHat ≤ mleFixedAObjective X XSharp A π := Iff.rfl

/-- At fixed `A` and `0 < σ`, minimizing `mleMatObjective` over `π` is independent of `σ` and
equivalent to `IsMLEFixedA`. -/
theorem isMinOn_mleMatObjective_perm_iff_isMLEFixedA {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (πHat : Equiv.Perm (Fin T)) :
    (∀ π : Equiv.Perm (Fin T),
      mleMatObjective σ X XSharp A (permMat πHat) ≤ mleMatObjective σ X XSharp A (permMat π)) ↔
      IsMLEFixedA X XSharp A πHat := by
  have hc : 0 < 1 / σ ^ 2 := by positivity
  simp only [mleMatObjective_def, isMLEFixedA_iff, mleFixedAObjective_def]
  constructor <;> intro h π <;> have hle := h π <;> nlinarith

/-- Right multiplication by a permutation matrix preserves the Frobenius norm. -/
theorem frobenius_norm_sq_mul_permMat {d T : ℕ} (XSharp : Matrix (Fin d) (Fin T) ℝ)
    (π : Equiv.Perm (Fin T)) : ‖XSharp * permMat π‖ ^ 2 = ‖XSharp‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec]
  simp_rw [colVec_mul_permMat]; exact Equiv.sum_comp π.symm fun t ↦ ‖colVec XSharp t‖ ^ 2

/-- For `A = 0`, fixed-`A` MLE optimality reduces to linear assignment optimality
`IsLAEstimator`. -/
theorem isMLEFixedA_zero_iff_isLAEstimator {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (πHat : Equiv.Perm (Fin T)) : IsMLEFixedA X XSharp 0 πHat ↔ IsLAEstimator X XSharp πHat := by
  have hexp (π : Equiv.Perm (Fin T)) :
      mleFixedAObjective X XSharp 0 π = ‖XSharp‖ ^ 2 - 2 * ⟪XSharp * permMat π, X⟫_ℝ + ‖X‖ ^ 2 := by
    rw [mleFixedAObjective_def]; simp only [Matrix.zero_mul, sub_zero]
    rw [norm_sub_sq_real, frobenius_norm_sq_mul_permMat]
  simp only [isMLEFixedA_iff, isLAEstimator_iff, hexp]
  constructor <;> intro h π <;> have hle := h π <;> linarith

/-- Gram matrix `(X S)(X S)ᵀ + σ⁻² (XSharp P S - X S)(XSharp P S - X S)ᵀ`. -/
def mleAGram {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (X * shiftMat T) * (X * shiftMat T)ᵀ + (1 / σ ^ 2) •
    ((XSharp * P * shiftMat T - X * shiftMat T) * (XSharp * P * shiftMat T - X * shiftMat T)ᵀ)

/-- Definitional expansion of `mleAGram`. -/
lemma mleAGram_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : mleAGram σ X XSharp P = (X * shiftMat T) * (X * shiftMat T)ᵀ +
      (1 / σ ^ 2) • ((XSharp * P * shiftMat T - X * shiftMat T) *
        (XSharp * P * shiftMat T - X * shiftMat T)ᵀ) := rfl

/-- Cross matrix `X (X S)ᵀ + σ⁻² (XSharp P - X)(XSharp P S - X S)ᵀ`. -/
def mleACross {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  X * (X * shiftMat T)ᵀ +
    (1 / σ ^ 2) • ((XSharp * P - X) * (XSharp * P * shiftMat T - X * shiftMat T)ᵀ)

/-- Definitional expansion of `mleACross`. -/
lemma mleACross_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : mleACross σ X XSharp P = X * (X * shiftMat T)ᵀ +
      (1 / σ ^ 2) • ((XSharp * P - X) * (XSharp * P * shiftMat T - X * shiftMat T)ᵀ) := rfl

/-- Closed-form MLE estimator of `A` given `P`:
`mleACross σ X XSharp P * (mleAGram σ X XSharp P).hermitianPseudoInverse`. -/
def mleAEstimator {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  mleACross σ X XSharp P * (mleAGram σ X XSharp P).hermitianPseudoInverse

/-- Definitional expansion of `mleAEstimator`. -/
lemma mleAEstimator_def {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : mleAEstimator σ X XSharp P =
      mleACross σ X XSharp P * (mleAGram σ X XSharp P).hermitianPseudoInverse := rfl

/-- The Gram matrix `mleAGram σ X XSharp P` is positive semidefinite. -/
theorem posSemidef_mleAGram {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) : (mleAGram σ X XSharp P).PosSemidef := by
  rw [mleAGram_def]
  have h1 : ((X * shiftMat T) * (X * shiftMat T)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (X * shiftMat T)
  have h2 : ((XSharp * P * shiftMat T - X * shiftMat T) *
      (XSharp * P * shiftMat T - X * shiftMat T)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (XSharp * P * shiftMat T - X * shiftMat T)
  exact h1.add (h2.smul (by positivity))

private lemma frobenius_norm_sq_eq_trace_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
  have h : ‖M‖ ^ 2 = ⟪M, M⟫_ℝ := (real_inner_self_eq_norm_sq M).symm
  rw [h, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm]

private lemma frobenius_inner_mul_right {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (M : Matrix m n ℝ) (Δ : Matrix m k ℝ) (N : Matrix k n ℝ) : ⟪M, Δ * N⟫_ℝ = ⟪M * Nᵀ, Δ⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc Mᵀ Δ N, Matrix.trace_mul_comm (Mᵀ * Δ) N, Matrix.mul_assoc N Mᵀ Δ]

/-- Range-absorption normal equation `mleAEstimator * mleAGram = mleACross` for `0 < σ`,
without assuming invertibility of `mleAGram`. -/
theorem mleAEstimator_mul_mleAGram {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ) :
    mleAEstimator σ X XSharp P * mleAGram σ X XSharp P = mleACross σ X XSharp P := by
  let B := X * shiftMat T; let Y := XSharp * P - X
  let Z := XSharp * P * shiftMat T - X * shiftMat T
  let c : ℝ := 1 / σ ^ 2; let G := mleAGram σ X XSharp P; let H := mleACross σ X XSharp P
  have hG_herm : G.IsHermitian := (posSemidef_mleAGram σ X XSharp P).isHermitian
  let Q : Matrix (Fin d) (Fin d) ℝ := 1 - G.hermitianRangeProj
  have hQ_symm : Qᵀ = Q := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isHermitian_one.sub (Matrix.isHermitian_hermitianRangeProj G)).eq
  have hQGQ : Q * G * Qᵀ = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.hermitianRangeProj_mul_eq hG_herm, sub_self,
      Matrix.zero_mul]
  have htrace : ‖Q * B‖ ^ 2 + c * ‖Q * Z‖ ^ 2 = 0 := by
    have h0 : (Q * G * Qᵀ).trace = 0 := by rw [hQGQ, Matrix.trace_zero]
    have hBB : Q * (B * Bᵀ) * Qᵀ = (Q * B) * (Q * B)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have hZZ : Q * (Z * Zᵀ) * Qᵀ = (Q * Z) * (Q * Z)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [show G = B * Bᵀ + c • (Z * Zᵀ) from rfl, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hBB, hZZ,
      ← frobenius_norm_sq_eq_trace_mul_transpose, ← frobenius_norm_sq_eq_trace_mul_transpose] at h0
    exact h0
  have hc_pos : 0 < c := by positivity
  have hQB_zero : Q * B = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have : 0 ≤ c * ‖Q * Z‖ ^ 2 := mul_nonneg hc_pos.le (sq_nonneg _); linarith) (sq_nonneg _)))
  have hQZ_zero : Q * Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have : 0 ≤ ‖Q * B‖ ^ 2 := sq_nonneg _; nlinarith) (sq_nonneg _)))
  have hQH_t : Q * Hᵀ = 0 := by
    simp only [show H = X * Bᵀ + c • (Y * Zᵀ) from rfl, Matrix.transpose_add,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
      Matrix.mul_smul, ← Matrix.mul_assoc Q B, ← Matrix.mul_assoc Q Z, hQB_zero, hQZ_zero,
      Matrix.zero_mul, smul_zero, add_zero]
  have hHQ : H * Q = 0 := by
    simpa only [Matrix.transpose_mul, hQ_symm, Matrix.transpose_transpose,
      Matrix.transpose_zero] using congrArg Matrix.transpose hQH_t
  have hH_proj : H * G.hermitianRangeProj = H := by
    rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at hHQ
  rw [mleAEstimator_def, Matrix.mul_assoc, (Matrix.commute_hermitianPseudoInverse G).symm.eq,
    ← Matrix.hermitianRangeProj_def, hH_proj]

/-- Exact quadratic decomposition of `mleMatObjective` around `mleAEstimator σ X XSharp P` for
`0 < σ`. -/
theorem mleMatObjective_eq_mleAEstimator_add {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) :
    mleMatObjective σ X XSharp A P =
      mleMatObjective σ X XSharp (mleAEstimator σ X XSharp P) P +
        ‖(A - mleAEstimator σ X XSharp P) * (X * shiftMat T)‖ ^ 2 + (1 / σ ^ 2) *
          ‖(A - mleAEstimator σ X XSharp P) * (XSharp * P * shiftMat T - X * shiftMat T)‖ ^ 2 := by
  let A_hat := mleAEstimator σ X XSharp P; let Δ := A - A_hat
  let B := X * shiftMat T; let Y := XSharp * P - X
  let Z := XSharp * P * shiftMat T - X * shiftMat T; let c : ℝ := 1 / σ ^ 2
  have hA : A = A_hat + Δ := (add_sub_cancel A_hat A).symm
  have h1 : X - A * X * shiftMat T = (X - A_hat * B) - Δ * B := by
    rw [hA]; simp only [B, Matrix.add_mul, Matrix.mul_assoc]; abel
  have h2 : XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T) =
      (Y - A_hat * Z) - Δ * Z := by
    rw [show XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T) = Y - A * Z by
      simp only [Y, Z, Matrix.mul_sub, Matrix.mul_assoc]; abel, hA, Matrix.add_mul]; abel
  have h3 : X - A_hat * X * shiftMat T = X - A_hat * B := by
    rw [Matrix.mul_assoc A_hat X (shiftMat T)]
  have h4 : XSharp * P - A_hat * XSharp * P * shiftMat T - (X - A_hat * X * shiftMat T) =
      Y - A_hat * Z := by simp only [Y, Z, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hcross : ⟪X - A_hat * B, Δ * B⟫_ℝ + c * ⟪Y - A_hat * Z, Δ * Z⟫_ℝ = 0 := by
    have hzero : (X - A_hat * B) * Bᵀ + c • ((Y - A_hat * Z) * Zᵀ) = 0 := by
      have hcoeff : (X - A_hat * B) * Bᵀ + c • ((Y - A_hat * Z) * Zᵀ) =
          mleACross σ X XSharp P - A_hat * mleAGram σ X XSharp P := by
        change (X - A_hat * B) * Bᵀ + c • ((Y - A_hat * Z) * Zᵀ) =
          (X * Bᵀ + c • (Y * Zᵀ)) - A_hat * (B * Bᵀ + c • (Z * Zᵀ))
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
        abel
      rw [hcoeff, mleAEstimator_mul_mleAGram hσ, sub_self]
    have hiz : ⟪(X - A_hat * B) * Bᵀ + c • ((Y - A_hat * Z) * Zᵀ), Δ⟫_ℝ = 0 := by
      rw [hzero, inner_zero_left]
    simpa only [inner_add_left, Matrix.frobenius_inner_smul_left, RCLike.conj_to_real,
      ← frobenius_inner_mul_right] using hiz
  have hn1 : ‖X - A * X * shiftMat T‖ ^ 2 =
      ‖X - A_hat * B‖ ^ 2 - 2 * ⟪X - A_hat * B, Δ * B⟫_ℝ + ‖Δ * B‖ ^ 2 := by
    rw [h1, norm_sub_sq_real]
  have hn2 : ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2 =
      ‖Y - A_hat * Z‖ ^ 2 - 2 * ⟪Y - A_hat * Z, Δ * Z⟫_ℝ + ‖Δ * Z‖ ^ 2 := by
    rw [h2, norm_sub_sq_real]
  have hn3 : mleMatObjective σ X XSharp A_hat P =
      ‖X - A_hat * B‖ ^ 2 + c * ‖Y - A_hat * Z‖ ^ 2 := by rw [mleMatObjective_def, h4, h3]
  rw [mleMatObjective_def, hn1, hn2, hn3]
  change ‖X - A_hat * B‖ ^ 2 - 2 * ⟪X - A_hat * B, Δ * B⟫_ℝ + ‖Δ * B‖ ^ 2 +
      c * (‖Y - A_hat * Z‖ ^ 2 - 2 * ⟪Y - A_hat * Z, Δ * Z⟫_ℝ + ‖Δ * Z‖ ^ 2) =
    ‖X - A_hat * B‖ ^ 2 + c * ‖Y - A_hat * Z‖ ^ 2 + ‖Δ * B‖ ^ 2 + c * ‖Δ * Z‖ ^ 2
  linarith

/-- Global optimality of `mleAEstimator σ X XSharp P` for fixed `P` and `0 < σ`, without any
invertibility hypothesis on `mleAGram σ X XSharp P`. -/
theorem isMinOn_mleAEstimator {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    mleMatObjective σ X XSharp (mleAEstimator σ X XSharp P) P ≤ mleMatObjective σ X XSharp A P := by
  nth_rw 2 [mleMatObjective_eq_mleAEstimator_add hσ]
  have h1 : 0 ≤ ‖(A - mleAEstimator σ X XSharp P) * (X * shiftMat T)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 / σ ^ 2) *
      ‖(A - mleAEstimator σ X XSharp P) * (XSharp * P * shiftMat T - X * shiftMat T)‖ ^ 2 := by
    positivity
  linarith

/-- When `mleAGram σ X XSharp P` is invertible (`IsUnit`), `mleAEstimator` equals the ordinary
matrix inverse formula. -/
theorem mleAEstimator_eq_mul_inv_of_isUnit {d T : ℕ} {σ : ℝ} (_hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (hu : IsUnit (mleAGram σ X XSharp P)) :
    mleAEstimator σ X XSharp P = mleACross σ X XSharp P * (mleAGram σ X XSharp P)⁻¹ := by
  rw [mleAEstimator_def,
    Matrix.hermitianPseudoInverse_of_isUnit (posSemidef_mleAGram σ X XSharp P).isHermitian hu]

/-- Uniqueness of the fixed-`P` MLE minimizer when `0 < σ` and `mleAGram σ X XSharp P` is
invertible. -/
theorem eq_mleAEstimator_of_isMinOn_of_isUnit {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hu : IsUnit (mleAGram σ X XSharp P))
    (hmin : ∀ B : Matrix (Fin d) (Fin d) ℝ,
      mleMatObjective σ X XSharp A P ≤ mleMatObjective σ X XSharp B P) :
    A = mleAEstimator σ X XSharp P := by
  let A_hat := mleAEstimator σ X XSharp P; let Δ := A - A_hat
  let B := X * shiftMat T; let Z := XSharp * P * shiftMat T - X * shiftMat T
  have hle := hmin A_hat; rw [mleMatObjective_eq_mleAEstimator_add hσ] at hle
  have hc_pos : 0 < 1 / σ ^ 2 := by positivity
  have hDB : Δ * B = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have : 0 ≤ (1 / σ ^ 2) * ‖Δ * Z‖ ^ 2 := by positivity
        dsimp only [A_hat, Δ, B, Z] at *; linarith) (sq_nonneg _)))
  have hDZ : Δ * Z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by have : 0 ≤ ‖Δ * B‖ ^ 2 := sq_nonneg _
        dsimp only [A_hat, Δ, B, Z] at *; nlinarith) (sq_nonneg _)))
  have hDG : Δ * mleAGram σ X XSharp P = 0 := by
    rw [mleAGram_def, Matrix.mul_add, ← Matrix.mul_assoc Δ B, hDB, Matrix.zero_mul, zero_add,
      Matrix.mul_smul, ← Matrix.mul_assoc Δ Z, hDZ, Matrix.zero_mul, smul_zero]
  have hΔ : Δ = 0 := by
    have h := congrArg (· * (mleAGram σ X XSharp P)⁻¹) hDG
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one, Matrix.zero_mul] at h
  exact sub_eq_zero.mp hΔ

end FixedAAndFixedPi

/-! ### 4. Unordered base series, convex relaxations, and alternating minimization -/

section UnorderedAndAlgorithms

/-- MLE objective when the base time series ordering is also unknown (`Y = X P₁ᵀ`). -/
def unordBaseMLEObjective {d T : ℕ} (σ : ℝ) (Y XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P₁ P : Matrix (Fin T) (Fin T) ℝ) : ℝ :=
  mleMatObjective σ (Y * P₁) XSharp A P

/-- Definitional expansion of `unordBaseMLEObjective`. -/
lemma unordBaseMLEObjective_def {d T : ℕ} (σ : ℝ) (Y XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (P₁ P : Matrix (Fin T) (Fin T) ℝ) :
    unordBaseMLEObjective σ Y XSharp A P₁ P = mleMatObjective σ (Y * P₁) XSharp A P := rfl

/-- Invariance of the unordered-base MLE objective under `Y = X * (permMat π₁)ᵀ` and
`P₁ = permMat π₁`. -/
theorem mleMatObjective_unord_base_invariant {d T : ℕ} (σ : ℝ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (π₁ : Equiv.Perm (Fin T)) (P : Matrix (Fin T) (Fin T) ℝ) :
    unordBaseMLEObjective σ (X * (permMat π₁)ᵀ) XSharp A (permMat π₁) P =
      mleMatObjective σ X XSharp A P := by
  rw [unordBaseMLEObjective_def, Matrix.mul_assoc, permMat_transpose_mul_self, Matrix.mul_one]

/-- Linear assignment is agnostic to shuffling the columns of the base series: `π` is an LA
estimator for `(X * (permMat π₁)ᵀ, XSharp)` iff `π.trans π₁` is an LA estimator for
`(X, XSharp)`. -/
theorem isLAEstimator_mul_permMat_transpose_iff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (π₁ π : Equiv.Perm (Fin T)) :
    IsLAEstimator (X * (permMat π₁)ᵀ) XSharp π ↔ IsLAEstimator X XSharp (π.trans π₁) := by
  have hinner (τ : Equiv.Perm (Fin T)) :
      ⟪XSharp * permMat τ, X * (permMat π₁)ᵀ⟫_ℝ = ⟪XSharp * permMat (τ.trans π₁), X⟫_ℝ := by
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, permMat_trans,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc XSharpᵀ X (permMat π₁)ᵀ,
      ← Matrix.mul_assoc (permMat τ)ᵀ (XSharpᵀ * X) (permMat π₁)ᵀ,
      Matrix.trace_mul_comm ((permMat τ)ᵀ * (XSharpᵀ * X)) (permMat π₁)ᵀ]
  simp only [isLAEstimator_iff, hinner]
  constructor
  · intro h σ; simpa [Equiv.trans_assoc] using h (σ.trans π₁.symm)
  · intro h τ; exact h (τ.trans π₁)

private lemma convexOn_frobenius_norm_sub_sq {d T : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : F →ₗ[ℝ] Matrix (Fin d) (Fin T) ℝ) (C : Matrix (Fin d) (Fin T) ℝ) {K : Set F}
    (hK : Convex ℝ K) : ConvexOn ℝ K fun x ↦ ‖L x - C‖ ^ 2 := by
  refine ⟨hK, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  let u : Matrix (Fin d) (Fin T) ℝ := L x₁ - C; let v : Matrix (Fin d) (Fin T) ℝ := L x₂ - C
  have hlin : L (a • x₁ + b • x₂) - C = a • u + b • v := by
    rw [map_add, map_smul, map_smul]
    calc a • L x₁ + b • L x₂ - C = a • L x₁ + b • L x₂ - (a + b) • C := by rw [hab, one_smul]
      _ = a • u + b • v := by simp only [u, v, add_smul, smul_sub]; abel
  have huv : ⟪a • u, b • v⟫_ℝ = a * b * ⟪u, v⟫_ℝ := by
    rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      Matrix.frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm v u]; ring
  have hsub : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, huv, hsub]
    calc a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ((a * ‖u‖) ^ 2 + 2 * (a * b * ⟪u, v⟫_ℝ) + (b * ‖v‖) ^ 2)
        = a * (a + b) * ‖u‖ ^ 2 + b * (a + b) * ‖v‖ ^ 2 -
          ((a * ‖u‖) ^ 2 + 2 * (a * b * ⟪u, v⟫_ℝ) + (b * ‖v‖) ^ 2) := by rw [hab, mul_one, mul_one]
      _ = a * b * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2) := by ring
  have hnonneg : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
  change ‖L (a • x₁ + b • x₂) - C‖ ^ 2 ≤ a * ‖L x₁ - C‖ ^ 2 + b * ‖L x₂ - C‖ ^ 2
  rw [hlin]; dsimp only [u, v] at hdiff hnonneg ⊢; linarith

/-- Convexity of the relaxed fixed-`A` MLE objective `relaxedMLEObj X XSharp A` on any convex
constraint set `K`. -/
theorem convexOn_relaxedMLEObj {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) {K : Set (Matrix (Fin T) (Fin T) ℝ)} (hK : Convex ℝ K) :
    ConvexOn ℝ K (relaxedMLEObj X XSharp A) := by
  let L : Matrix (Fin T) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin T) ℝ :=
    { toFun := fun P ↦ XSharp * P - A * XSharp * P * shiftMat T
      map_add' := fun P Q ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r P ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  exact convexOn_frobenius_norm_sub_sq L (X - A * X * shiftMat T) hK

/-- Convexity of `unordBaseMLEObjective` in `(P₁, P)` on any convex set `K` for fixed `A` and
`0 < σ`. -/
theorem convexOn_unordBaseMLEObjective {d T : ℕ} {σ : ℝ} (_hσ : 0 < σ)
    (Y XSharp : Matrix (Fin d) (Fin T) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    {K : Set (Matrix (Fin T) (Fin T) ℝ × Matrix (Fin T) (Fin T) ℝ)} (hK : Convex ℝ K) :
    ConvexOn ℝ K fun p ↦ unordBaseMLEObjective σ Y XSharp A p.1 p.2 := by
  let L₁ : (Matrix (Fin T) (Fin T) ℝ × Matrix (Fin T) (Fin T) ℝ) →ₗ[ℝ]
      Matrix (Fin d) (Fin T) ℝ :=
    { toFun := fun p ↦ Y * p.1 - A * (Y * p.1) * shiftMat T
      map_add' := fun p q ↦ by simp only [Prod.fst_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  let L₂ : (Matrix (Fin T) (Fin T) ℝ × Matrix (Fin T) (Fin T) ℝ) →ₗ[ℝ]
      Matrix (Fin d) (Fin T) ℝ :=
    { toFun := fun p ↦ XSharp * p.2 - A * XSharp * p.2 * shiftMat T -
        (Y * p.1 - A * (Y * p.1) * shiftMat T)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mul_smul,
          Matrix.smul_mul, smul_sub] }
  refine ⟨hK, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have h1 := (convexOn_frobenius_norm_sub_sq L₁ 0 hK).2 hp hq ha hb hab
  have h2 := (convexOn_frobenius_norm_sub_sq L₂ 0 hK).2 hp hq ha hb hab
  have hc : 0 ≤ 1 / σ ^ 2 := by positivity
  simp only [unordBaseMLEObjective_def, mleMatObjective_def, L₁, L₂, LinearMap.coe_mk,
    AddHom.coe_mk, sub_zero, smul_eq_mul, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Matrix.mul_assoc] at h1 h2 ⊢
  nlinarith

/-- Specialization of `convexOn_relaxedMLEObj` to `hyperplaneConstraint T`. -/
theorem convexOn_relaxedMLEObj_hyperplane {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ (hyperplaneConstraint T) (relaxedMLEObj X XSharp A) :=
  convexOn_relaxedMLEObj X XSharp A (convex_hyperplaneConstraint T)

/-- Specialization of `convexOn_relaxedMLEObj` to `simplexConstraint T`. -/
theorem convexOn_relaxedMLEObj_simplex {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ (simplexConstraint T) (relaxedMLEObj X XSharp A) :=
  convexOn_relaxedMLEObj X XSharp A (convex_simplexConstraint T)

/-- Specialization of `convexOn_relaxedMLEObj` to `birkhoffConstraint T`. -/
theorem convexOn_relaxedMLEObj_birkhoff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ (birkhoffConstraint T) (relaxedMLEObj X XSharp A) :=
  convexOn_relaxedMLEObj X XSharp A (convex_birkhoffConstraint T)

/-- Optimality predicate for the relaxed MLE subproblem over `K`. -/
def IsRelaxedMLE {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ))
    (PRel : Matrix (Fin T) (Fin T) ℝ) : Prop :=
  PRel ∈ K ∧ ∀ P ∈ K, relaxedMLEObj X XSharp A PRel ≤ relaxedMLEObj X XSharp A P

/-- Definitional characterization of `IsRelaxedMLE`. -/
@[simp, grind =] lemma isRelaxedMLE_iff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ))
    (PRel : Matrix (Fin T) (Fin T) ℝ) :
    IsRelaxedMLE X XSharp A K PRel ↔
      PRel ∈ K ∧ ∀ P ∈ K, relaxedMLEObj X XSharp A PRel ≤ relaxedMLEObj X XSharp A P := Iff.rfl

/-- Optimality predicate for rounding `PRel` to a permutation via linear assignment. -/
def IsRoundedPerm {T : ℕ} (PRel : Matrix (Fin T) (Fin T) ℝ) (πHat : Equiv.Perm (Fin T)) : Prop :=
  ∀ π : Equiv.Perm (Fin T), ⟪permMat π, PRel⟫_ℝ ≤ ⟪permMat πHat, PRel⟫_ℝ

/-- Definitional characterization of `IsRoundedPerm`. -/
@[simp, grind =] lemma isRoundedPerm_iff {T : ℕ} (PRel : Matrix (Fin T) (Fin T) ℝ)
    (πHat : Equiv.Perm (Fin T)) : IsRoundedPerm PRel πHat ↔
      ∀ π : Equiv.Perm (Fin T), ⟪permMat π, PRel⟫_ℝ ≤ ⟪permMat πHat, PRel⟫_ℝ := Iff.rfl

/-- Existence of a rounded permutation maximizing `⟪permMat π, PRel⟫_ℝ`. -/
theorem exists_isRoundedPerm {T : ℕ} (PRel : Matrix (Fin T) (Fin T) ℝ) :
    ∃ πHat : Equiv.Perm (Fin T), IsRoundedPerm PRel πHat := by
  obtain ⟨πHat, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun π : Equiv.Perm (Fin T) ↦ ⟪permMat π, PRel⟫_ℝ) Finset.univ_nonempty
  exact ⟨πHat, fun π ↦ hmax π (Finset.mem_univ π)⟩

/-- Deterministic rounding permutation maximizing `⟪permMat π, PRel⟫_ℝ`. -/
def roundPerm {T : ℕ} (PRel : Matrix (Fin T) (Fin T) ℝ) : Equiv.Perm (Fin T) := by
  classical
  let e := Fintype.equivFin (Equiv.Perm (Fin T))
  let S := Finset.univ.filter fun k ↦ IsRoundedPerm PRel (e.symm k)
  have hS : S.Nonempty := by
    obtain ⟨πHat, hπHat⟩ := exists_isRoundedPerm PRel
    exact ⟨e πHat, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπHat⟩⟩
  exact e.symm (S.min' hS)

/-- `roundPerm PRel` satisfies `IsRoundedPerm`. -/
theorem isRoundedPerm_roundPerm {T : ℕ} (PRel : Matrix (Fin T) (Fin T) ℝ) :
    IsRoundedPerm PRel (roundPerm PRel) := by
  classical
  unfold roundPerm
  let e := Fintype.equivFin (Equiv.Perm (Fin T))
  let S := Finset.univ.filter fun k ↦ IsRoundedPerm PRel (e.symm k)
  have hS : S.Nonempty := by
    obtain ⟨πHat, hπHat⟩ := exists_isRoundedPerm PRel
    exact ⟨e πHat, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hπHat⟩⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2

/-- Continuity of `relaxedMLEObj X XSharp A`. -/
@[fun_prop] theorem continuous_relaxedMLEObj {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (relaxedMLEObj X XSharp A) := by
  change Continuous fun P ↦
    ‖XSharp * P - A * XSharp * P * shiftMat T - (X - A * X * shiftMat T)‖ ^ 2
  fun_prop

/-- Existence of a relaxed MLE solution on any nonempty compact set `K`. -/
theorem exists_isRelaxedMLE_of_isCompact {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) {K : Set (Matrix (Fin T) (Fin T) ℝ)}
    (hK_ne : K.Nonempty) (hK_cpct : IsCompact K) :
    ∃ PRel : Matrix (Fin T) (Fin T) ℝ, IsRelaxedMLE X XSharp A K PRel := by
  obtain ⟨PRel, hmem, hmin⟩ :=
    hK_cpct.exists_isMinOn hK_ne (continuous_relaxedMLEObj X XSharp A).continuousOn
  exact ⟨PRel, hmem, fun P hP ↦ hmin hP⟩

private lemma isCompact_entryBox (T : ℕ) (b : ℝ) :
    IsCompact {Z : Matrix (Fin T) (Fin T) ℝ | ∀ t s, Z t s ∈ Set.Icc (0 : ℝ) b} := by
  have heq : {Z : Matrix (Fin T) (Fin T) ℝ | ∀ t s, Z t s ∈ Set.Icc (0 : ℝ) b} =
      Set.pi Set.univ fun t : Fin T ↦ Set.pi Set.univ fun _ : Fin T ↦ Set.Icc (0 : ℝ) b := by
    ext Z; constructor <;> intro h
    · intro t _ s _; exact h t s
    · intro t s; exact h t (Set.mem_univ t) s (Set.mem_univ s)
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `birkhoffConstraint T` is compact. -/
theorem isCompact_birkhoffConstraint (T : ℕ) : IsCompact (birkhoffConstraint T) := by
  have hsub : birkhoffConstraint T ⊆
      {Z : Matrix (Fin T) (Fin T) ℝ | ∀ t s, Z t s ∈ Set.Icc 0 1} := by
    intro Z hZ t s; rw [mem_birkhoffConstraint_iff] at hZ
    have hle := Finset.single_le_sum (fun s' _ ↦ hZ.1 t s') (Finset.mem_univ s)
    exact ⟨hZ.1 t s, by linarith [hZ.2.1 t]⟩
  have hclosed : IsClosed (birkhoffConstraint T) := by
    have heq : birkhoffConstraint T =
        (⋂ t : Fin T, ⋂ s : Fin T, {Z : Matrix (Fin T) (Fin T) ℝ | 0 ≤ Z t s}) ∩
        ((⋂ t : Fin T, {Z | ∑ s : Fin T, Z t s = 1}) ∩
        (⋂ s : Fin T, {Z | ∑ t : Fin T, Z t s = 1})) := by
      ext Z; simp only [mem_birkhoffConstraint_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
      isClosed_le continuous_const ((continuous_apply s).comp (continuous_apply t)))
      (IsClosed.inter (isClosed_iInter fun t ↦ isClosed_eq (continuous_finsetSum Finset.univ
        fun s _ ↦ (continuous_apply s).comp (continuous_apply t)) continuous_const)
        (isClosed_iInter fun s ↦ isClosed_eq (continuous_finsetSum Finset.univ
          fun t _ ↦ (continuous_apply s).comp (continuous_apply t)) continuous_const))
  exact (isCompact_entryBox T 1).of_isClosed_subset hclosed hsub

/-- `simplexConstraint T` is compact. -/
theorem isCompact_simplexConstraint (T : ℕ) : IsCompact (simplexConstraint T) := by
  have hsub : simplexConstraint T ⊆
      {Z : Matrix (Fin T) (Fin T) ℝ | ∀ t s, Z t s ∈ Set.Icc 0 (T : ℝ)} := by
    intro Z hZ t s; rw [mem_simplexConstraint_iff] at hZ
    have hle1 := Finset.single_le_sum (fun s' _ ↦ hZ.2 t s') (Finset.mem_univ s)
    have hle2 : ∑ s' : Fin T, Z t s' ≤ ∑ t' : Fin T, ∑ s' : Fin T, Z t' s' :=
      Finset.single_le_sum (f := fun t' ↦ ∑ s' : Fin T, Z t' s')
        (fun t' _ ↦ Finset.sum_nonneg fun s' _ ↦ hZ.2 t' s') (Finset.mem_univ t)
    exact ⟨hZ.2 t s, by linarith [hZ.1]⟩
  have hclosed : IsClosed (simplexConstraint T) := by
    have heq : simplexConstraint T =
        {Z : Matrix (Fin T) (Fin T) ℝ | ∑ t : Fin T, ∑ s : Fin T, Z t s = (T : ℝ)} ∩
        (⋂ t : Fin T, ⋂ s : Fin T, {Z : Matrix (Fin T) (Fin T) ℝ | 0 ≤ Z t s}) := by
      ext Z; simp only [mem_simplexConstraint_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
    rw [heq]
    exact IsClosed.inter (isClosed_eq (continuous_finsetSum Finset.univ fun t _ ↦
      continuous_finsetSum Finset.univ fun s _ ↦ (continuous_apply s).comp (continuous_apply t))
      continuous_const) (isClosed_iInter fun t ↦ isClosed_iInter fun s ↦
        isClosed_le continuous_const ((continuous_apply s).comp (continuous_apply t)))
  exact (isCompact_entryBox T (T : ℝ)).of_isClosed_subset hclosed hsub

/-- Existence of a relaxed MLE solution on `birkhoffConstraint T`. -/
theorem exists_isRelaxedMLE_birkhoff {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : ∃ PRel, IsRelaxedMLE X XSharp A (birkhoffConstraint T) PRel :=
  exists_isRelaxedMLE_of_isCompact X XSharp A
    ⟨permMat 1, permMatSet_subset_birkhoffConstraint T (permMat_mem_permMatSet 1)⟩
    (isCompact_birkhoffConstraint T)

/-- Existence of a relaxed MLE solution on `simplexConstraint T`. -/
theorem exists_isRelaxedMLE_simplex {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) : ∃ PRel, IsRelaxedMLE X XSharp A (simplexConstraint T) PRel :=
  exists_isRelaxedMLE_of_isCompact X XSharp A
    ⟨permMat 1, permMatSet_subset_simplexConstraint T (permMat_mem_permMatSet 1)⟩
    (isCompact_simplexConstraint T)

/-- Existence of a relaxed MLE solution on `hyperplaneConstraint T`. -/
theorem exists_isRelaxedMLE_hyperplane {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) :
    ∃ PRel, IsRelaxedMLE X XSharp A (hyperplaneConstraint T) PRel := by
  let L : Matrix (Fin T) (Fin T) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin T) ℝ :=
    { toFun := fun P ↦ XSharp * P - A * XSharp * P * shiftMat T
      map_add' := fun P Q ↦ by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun r P ↦ by
        simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  let f : Matrix (Fin T) (Fin T) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Z ↦ ∑ t : Fin T, ∑ s : Fin T, Z t s
      map_add' := fun P Q ↦ by simp only [Matrix.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r P ↦ by
        simp only [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
  have h1_mem : (1 : Matrix (Fin T) (Fin T) ℝ) ∈ hyperplaneConstraint T := by
    rw [← permMat_one T]
    exact permMatSet_subset_hyperplaneConstraint T (permMat_mem_permMatSet 1)
  let Kaff := AffineSubspace.mk' (1 : Matrix (Fin T) (Fin T) ℝ) (LinearMap.ker f)
  have hK_eq : (Kaff : Set (Matrix (Fin T) (Fin T) ℝ)) = hyperplaneConstraint T := by
    ext Z; rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      sub_eq_zero, mem_hyperplaneConstraint_iff]
    change f Z = f 1 ↔ f Z = (T : ℝ)
    rw [show f 1 = (T : ℝ) from (mem_hyperplaneConstraint_iff 1).mp h1_mem]
  let Saff := Kaff.map L.toAffineMap
  have hS_closed : IsClosed (Saff : Set (Matrix (Fin d) (Fin T) ℝ)) :=
    Saff.isClosed_of_finiteDimensional
  have hS_eq : (Saff : Set (Matrix (Fin d) (Fin T) ℝ)) = L '' hyperplaneConstraint T := by
    change ((Kaff : Set _)).image L = _; rw [hK_eq]
  let C : Matrix (Fin d) (Fin T) ℝ := X - A * X * shiftMat T
  let B := (Saff : Set (Matrix (Fin d) (Fin T) ℝ)) ∩ Metric.closedBall C ‖L 1 - C‖
  have h1B : L 1 ∈ B :=
    ⟨hS_eq ▸ ⟨1, h1_mem, rfl⟩, Metric.mem_closedBall.mpr (le_of_eq (dist_eq_norm (L 1) C))⟩
  have hB_cpct : IsCompact B := (isCompact_closedBall C ‖L 1 - C‖).inter_left hS_closed
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := hB_cpct.exists_isMinOn ⟨L 1, h1B⟩
    (((continuous_id.sub continuous_const).norm).pow 2).continuousOn
  obtain ⟨PRel, hPRel_mem, rfl⟩ := hS_eq ▸ hy₀_mem.1
  refine ⟨PRel, hPRel_mem, fun P hP ↦ ?_⟩
  by_cases hball : L P ∈ Metric.closedBall C ‖L 1 - C‖
  · exact hy₀_min ⟨hS_eq ▸ ⟨P, hP, rfl⟩, hball⟩
  · have hlt : ‖L 1 - C‖ < ‖L P - C‖ := by
      rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at hball
    exact (hy₀_min h1B).trans (pow_le_pow_left₀ (norm_nonneg _) hlt.le 2)

/-- Selection of a relaxed MLE matrix `PRel` in `K`. -/
def relaxedMLEStep {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) :
    Matrix (Fin T) (Fin T) ℝ := by
  classical
  exact if h : ∃ PRel, IsRelaxedMLE X XSharp A K PRel then Classical.choose h else permMat 1

/-- When a minimizer exists on `K`, `relaxedMLEStep X XSharp A K` satisfies `IsRelaxedMLE`. -/
theorem isRelaxedMLE_relaxedMLEStep {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ))
    (hex : ∃ PRel, IsRelaxedMLE X XSharp A K PRel) :
    IsRelaxedMLE X XSharp A K (relaxedMLEStep X XSharp A K) := by
  classical
  rw [relaxedMLEStep, dite_eq_left_of_eq_true (eq_true hex)]; exact Classical.choose_spec hex

/-- Permutation output of `RelaxMLE-Round`: solve the relaxed MLE over `K`, then round via LA. -/
def relaxMLERoundPerm {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) : Equiv.Perm (Fin T) :=
  roundPerm (relaxedMLEStep X XSharp A K)

/-- Matrix output of `RelaxMLE-Round` (`permMat (relaxMLERoundPerm X XSharp A K)`). -/
def relaxMLERoundStep {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) :
    Matrix (Fin T) (Fin T) ℝ := permMat (relaxMLERoundPerm X XSharp A K)

/-- Definitional expansion of `relaxMLERoundStep`. -/
lemma relaxMLERoundStep_def {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) :
    relaxMLERoundStep X XSharp A K = permMat (relaxMLERoundPerm X XSharp A K) := rfl

/-- `relaxMLERoundStep` always returns a valid permutation matrix in `permMatSet T`. -/
theorem relaxMLERoundStep_mem_permMatSet {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) :
    relaxMLERoundStep X XSharp A K ∈ permMatSet T := permMat_mem_permMatSet _

/-- `relaxMLERoundPerm` satisfies `IsRoundedPerm` with respect to `relaxedMLEStep`. -/
theorem isRoundedPerm_relaxMLERoundPerm {d T : ℕ} (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ)) :
    IsRoundedPerm (relaxedMLEStep X XSharp A K) (relaxMLERoundPerm X XSharp A K) :=
  isRoundedPerm_roundPerm _

/-- Alternating minimization permutation sequence `P^(k)`. -/
def alternatingMLEIterate {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (K : Set (Matrix (Fin T) (Fin T) ℝ)) (P₀ : Matrix (Fin T) (Fin T) ℝ) :
    ℕ → Matrix (Fin T) (Fin T) ℝ
  | 0 => P₀
  | k + 1 => relaxMLERoundStep X XSharp
      (mleAEstimator σ X XSharp (alternatingMLEIterate σ X XSharp K P₀ k)) K

/-- Closed-form `A`-update `A^(k+1) = mleAEstimator σ X XSharp P^(k)` at step `k`. -/
def alternatingMLEAUpdate {d T : ℕ} (σ : ℝ) (X XSharp : Matrix (Fin d) (Fin T) ℝ)
    (K : Set (Matrix (Fin T) (Fin T) ℝ)) (P₀ : Matrix (Fin T) (Fin T) ℝ) (k : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  mleAEstimator σ X XSharp (alternatingMLEIterate σ X XSharp K P₀ k)

/-- If `P₀ ∈ permMatSet T`, every iterate `alternatingMLEIterate σ X XSharp K P₀ k` lies in
`permMatSet T`. -/
theorem alternatingMLEIterate_mem_permMatSet {d T : ℕ} (σ : ℝ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ))
    {P₀ : Matrix (Fin T) (Fin T) ℝ} (hP₀ : P₀ ∈ permMatSet T) :
    ∀ k : ℕ, alternatingMLEIterate σ X XSharp K P₀ k ∈ permMatSet T
  | 0 => hP₀
  | _ + 1 => relaxMLERoundStep_mem_permMatSet _ _ _ _

/-- Every `A`-update in alternating minimization is non-increasing in `mleMatObjective` when
`0 < σ`. -/
theorem mleMatObjective_alternating_A_step_le {d T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (X XSharp : Matrix (Fin d) (Fin T) ℝ) (K : Set (Matrix (Fin T) (Fin T) ℝ))
    (P₀ : Matrix (Fin T) (Fin T) ℝ) (k : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    mleMatObjective σ X XSharp (alternatingMLEAUpdate σ X XSharp K P₀ k)
      (alternatingMLEIterate σ X XSharp K P₀ k) ≤
      mleMatObjective σ X XSharp A (alternatingMLEIterate σ X XSharp K P₀ k) :=
  isMinOn_mleAEstimator hσ X XSharp (alternatingMLEIterate σ X XSharp K P₀ k) A

end UnorderedAndAlgorithms

end Papers.arxiv_2511_18553
