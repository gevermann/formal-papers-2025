module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nevland, Inga Berre, Jakub Wiktor
   Both, Eirik Keilegavlen, "Augmented Lagrangian Solvers for Poroelasticity with Fracture
   Contact Mechanics", arXiv:2508.11508, https://arxiv.org/abs/2508.11508. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11508.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cell-Volume Weighted Norms, Solver Schedules, and 2D/3D Poroelastic-Contact Benchmarks

Formalization under standard Lean axioms of the finite-volume cell-weighted residual norms,
constitutive aperture model hierarchy, non-converged aperture cutoff conditioning, outer-loop
augmentation schedules, adaptive time-stepping and termination rules, crystalline geothermal rock
parameters, 3D anisotropic boundary stress slip mechanics, and non-degenerate 2D and 3D coupled
poroelastic-contact realizations of Nevland, Berre, Both, and Keilegavlen (`arXiv:2508.11508`).

## Main declarations

- Weighted norm: `cellVolumeWeightedNormSq`, `cellVolumeWeightedNorm`,
  `cellVolumeWeightedNorm_eq_zero_iff`, `cellVolumeWeightedNorm_smul`,
  `cellVolumeWeightedNorm_add_le`, `cellVolumeWeightedNorm_bounds_piLp`.
- Aperture models & cutoffs: `ApertureModel`, `modelVolAperture`, `modelHydAperture`,
  `apertureModel_strict_hierarchy_of_shearDilation`, `cutoffVolAperture`, `cutoffHydAperture`,
  `cutoffVolAperture_pos`, `cutoffVolAperture_eq_of_isNonpenetrating`,
  `cutoffHydAperture_eq_of_isNonpenetrating`.
- IRM schedules: `paperIRMScheduleLiteral`, `paperIRMScheduleLiteral_zero_of_lt`,
  `paperIRMScheduleLiteral_zero_eq_of_le`, `tendsto_paperIRMScheduleLiteral_atTop`,
  `irmAugmentationSchedule`, `irmAugmentationSchedule_zero`, `monotone_irmAugmentationSchedule`,
  `irmAugmentationSchedule_le_cMax`, `exists_irmAugmentationSchedule_eq_cMax`.
- Time-stepping & schedules: `adaptiveTimeStep`, `adaptiveTimeStep2D`, `adaptiveTimeStep3D`,
  `adaptiveTimeStep3DChallenging`, `recomputeTimeStep`, `wellInjectionPressure`,
  `IsStepNonConvergent`, `IsSimulationTerminated`, `isSimulationTerminated_of_four_le_attempts`,
  `not_isSimulationTerminated_three_attempts`.
- Geothermal rock, 3D stress & realizations: `crystallineBiotCoeff`–`crystallineRefPressure`,
  `stress3DStandard`, `stress3DChallenging`, `stress3DChallenging_amplifies_slip_tendency`,
  `stress3D_hydrostatic_stick_vs_slip_45deg`, `coupledPoroelasticContactRealization_2D`,
  `coupledPoroelasticContactRealization_3D`.

## Source correspondence

- `Manuscript_Revised.tex`:
  - `\label{sec:alg_full_disc}`, `\label{sec:main_objectives}`: `cellVolumeWeightedNormSq`,
    `cellVolumeWeightedNorm`.
  - `\label{tab:models_experiments}`, `\label{sec:technical_details}`: `ApertureModel`,
    `modelVolAperture`, `modelHydAperture`, `cutoffVolAperture`, `cutoffHydAperture`.
  - `\label{sec:classic_return}`, `\label{sec:main_objectives}`: `paperIRMScheduleLiteral`,
    `irmAugmentationSchedule`.
  - `\label{sec:technical_details}`, `\label{fig:bar_chart_difficult}`:
    `adaptiveTimeStep`, `recomputeTimeStep`, `wellInjectionPressure`, `IsStepNonConvergent`,
    `IsSimulationTerminated`.
  - `\label{material_constants}`,
    `\label{eq:new_stress_field}`: `crystallineBiotCoeff`–`crystallineRefPressure`,
    `stress3DStandard`, `stress3DChallenging`, `coupledPoroelasticContactRealization_2D`,
    `coupledPoroelasticContactRealization_3D`.

## Formalization Notes

- In `arXiv:2508.11508` (`Manuscript_Revised.tex`, Section 4.1), the
  outer-loop augmentation parameter update for IRM from starting value $c$ is written as
  $c^{(k)} = \max(10^3, 10^k \cdot c)$, whereas Section 3.2 states
  that $c$ is gradually increased with outer iterations and stopped once an upper limit is reached.
  Under the literal $\max$ expression (`paperIRMScheduleLiteral`), every starting value $c < 10^3$
  (such as $10^{-3}, 10^{-2}, 10^{-1}, 1, 10, 10^2$) evaluates at $k = 0$ to $c^{(0)} = 10^3 \ne c$
  (`paperIRMScheduleLiteral_zero_of_lt`), collapses all starting values $c_1, c_2 \le 10^3$ at
  $k = 0$ (`paperIRMScheduleLiteral_zero_eq_of_le`), and diverges to $+\infty$ as $k \to \infty$
  for $c > 0$ (`tendsto_paperIRMScheduleLiteral_atTop`). Replacing $\max$ by $\min$
  (`irmAugmentationSchedule`) starts at $c^{(0)} = c$ for $c \le c_{\max}$, increases
  monotonically, respects $c^{(k)} \le c_{\max}$, and saturates at $c_{\max}$ in finitely many
  outer iterations.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2508_11508

open Filter InnerProductSpace Matrix Topology
open scoped InnerProductSpace Matrix Topology

/-! ### 1. Cell-Volume Weighted Euclidean Norm -/

section CellVolumeWeightedNorm

variable {ι : Type*} [Fintype ι]

/-- Squared cell-volume weighted Euclidean norm $\sum_i \mathrm{vol}_i \|x_i\|^2$. -/
def cellVolumeWeightedNormSq {E : Type*} [SeminormedAddCommGroup E]
    (vol : ι → ℝ) (x : ι → E) : ℝ := ∑ i, vol i * ‖x i‖ ^ 2
theorem cellVolumeWeightedNormSq_def {E : Type*} [SeminormedAddCommGroup E]
    (vol : ι → ℝ) (x : ι → E) : cellVolumeWeightedNormSq vol x = ∑ i, vol i * ‖x i‖ ^ 2 := rfl
@[simp, grind =] theorem cellVolumeWeightedNormSq_zero_right {E : Type*}
    [SeminormedAddCommGroup E] (vol : ι → ℝ) : cellVolumeWeightedNormSq vol (0 : ι → E) = 0 := by
  rw [cellVolumeWeightedNormSq_def]; simp
@[simp, grind =] theorem cellVolumeWeightedNormSq_zero_left {E : Type*}
    [SeminormedAddCommGroup E] (x : ι → E) : cellVolumeWeightedNormSq (0 : ι → ℝ) x = 0 := by
  rw [cellVolumeWeightedNormSq_def]; simp
@[simp, grind =] theorem cellVolumeWeightedNormSq_neg {E : Type*} [SeminormedAddCommGroup E]
    (vol : ι → ℝ) (x : ι → E) :
    cellVolumeWeightedNormSq vol (-x) = cellVolumeWeightedNormSq vol x := by
  rw [cellVolumeWeightedNormSq_def, cellVolumeWeightedNormSq_def]; simp
/-- Quadratic scaling of `cellVolumeWeightedNormSq` under scalar multiplication. -/
theorem cellVolumeWeightedNormSq_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : ι → ℝ) (c : ℝ) (x : ι → E) :
    cellVolumeWeightedNormSq vol (c • x) = c ^ 2 * cellVolumeWeightedNormSq vol x := by
  rw [cellVolumeWeightedNormSq_def, cellVolumeWeightedNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
/-- Nonnegativity of `cellVolumeWeightedNormSq` for nonnegative cell volumes. -/
theorem cellVolumeWeightedNormSq_nonneg {E : Type*} [SeminormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (x : ι → E) : 0 ≤ cellVolumeWeightedNormSq vol x := by
  rw [cellVolumeWeightedNormSq_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvol i) (sq_nonneg ‖x i‖)
/-- Definiteness of `cellVolumeWeightedNormSq` when all cell volumes are strictly positive. -/
theorem cellVolumeWeightedNormSq_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 < vol i) (x : ι → E) : cellVolumeWeightedNormSq vol x = 0 ↔ x = 0 := by
  rw [cellVolumeWeightedNormSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hvol i).le (sq_nonneg ‖x i‖))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hx i _ ↦ by simp [hx]⟩
  rcases mul_eq_zero.mp (h i (Finset.mem_univ i)) with hvi | hni
  · exact absurd hvi (hvol i).ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hni)
@[simp, grind =] theorem cellVolumeWeightedNormSq_const_one_piLp {E : Type*}
    [SeminormedAddCommGroup E] (x : PiLp 2 (fun _ : ι ↦ E)) :
    cellVolumeWeightedNormSq (fun _ ↦ 1) (WithLp.ofLp x) = ‖x‖ ^ 2 := by
  rw [cellVolumeWeightedNormSq_def, PiLp.norm_sq_eq_of_L2]; simp

/-- Cell-volume weighted Euclidean norm $\bigl(\sum_i \mathrm{vol}_i \|x_i\|^2\bigr)^{1/2}$. -/
def cellVolumeWeightedNorm {E : Type*} [SeminormedAddCommGroup E] (vol : ι → ℝ) (x : ι → E) : ℝ :=
  Real.sqrt (cellVolumeWeightedNormSq vol x)
theorem cellVolumeWeightedNorm_def {E : Type*} [SeminormedAddCommGroup E] (vol : ι → ℝ)
    (x : ι → E) : cellVolumeWeightedNorm vol x = Real.sqrt (cellVolumeWeightedNormSq vol x) := rfl
@[simp, grind =] theorem cellVolumeWeightedNorm_zero_right {E : Type*} [SeminormedAddCommGroup E]
    (vol : ι → ℝ) : cellVolumeWeightedNorm vol (0 : ι → E) = 0 := by
  rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNormSq_zero_right, Real.sqrt_zero]
@[simp, grind =] theorem cellVolumeWeightedNorm_zero_left {E : Type*} [SeminormedAddCommGroup E]
    (x : ι → E) : cellVolumeWeightedNorm (0 : ι → ℝ) x = 0 := by
  rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNormSq_zero_left, Real.sqrt_zero]
@[simp, grind =] theorem cellVolumeWeightedNorm_neg {E : Type*} [SeminormedAddCommGroup E]
    (vol : ι → ℝ) (x : ι → E) : cellVolumeWeightedNorm vol (-x) = cellVolumeWeightedNorm vol x := by
  rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNorm_def, cellVolumeWeightedNormSq_neg]
/-- Nonnegativity of `cellVolumeWeightedNorm`. -/
theorem cellVolumeWeightedNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] (vol : ι → ℝ)
    (x : ι → E) : 0 ≤ cellVolumeWeightedNorm vol x := Real.sqrt_nonneg _
/-- Squaring `cellVolumeWeightedNorm` recovers `cellVolumeWeightedNormSq` for nonnegative volumes.
-/
theorem sq_cellVolumeWeightedNorm {E : Type*} [SeminormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (x : ι → E) :
    cellVolumeWeightedNorm vol x ^ 2 = cellVolumeWeightedNormSq vol x :=
  Real.sq_sqrt (cellVolumeWeightedNormSq_nonneg hvol x)
/-- Definiteness of `cellVolumeWeightedNorm` when all cell volumes are strictly positive. -/
theorem cellVolumeWeightedNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 < vol i) (x : ι → E) : cellVolumeWeightedNorm vol x = 0 ↔ x = 0 := by
  rw [cellVolumeWeightedNorm_def,
    Real.sqrt_eq_zero (cellVolumeWeightedNormSq_nonneg (fun i ↦ (hvol i).le) x),
    cellVolumeWeightedNormSq_eq_zero_iff hvol]
/-- Strict positivity characterization of `cellVolumeWeightedNorm` for positive cell volumes. -/
theorem cellVolumeWeightedNorm_pos_iff {E : Type*} [NormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 < vol i) (x : ι → E) : 0 < cellVolumeWeightedNorm vol x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, cellVolumeWeightedNorm_eq_zero_iff hvol]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cellVolumeWeightedNorm_nonneg vol x, h⟩⟩
/-- Absolute homogeneity of `cellVolumeWeightedNorm` under scalar multiplication. -/
theorem cellVolumeWeightedNorm_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (vol : ι → ℝ) (c : ℝ) (x : ι → E) :
    cellVolumeWeightedNorm vol (c • x) = |c| * cellVolumeWeightedNorm vol x := by
  rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNorm_def, cellVolumeWeightedNormSq_smul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma weighted_cauchy_schwarz_sq {vol : ι → ℝ} (hvol : ∀ i, 0 ≤ vol i) (a b : ι → ℝ) :
    (∑ i, vol i * (a i * b i)) ^ 2 ≤ (∑ i, vol i * a i ^ 2) * (∑ i, vol i * b i ^ 2) := by
  let X := ∑ i, vol i * a i ^ 2; let Y := ∑ i, vol i * b i ^ 2; let Z := ∑ i, vol i * (a i * b i)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvol i) (sq_nonneg (a i)))
    with hX0 | hXpos
  · have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (hvol i) (sq_nonneg (a i)))).mp hX0.symm
    have hZ0 : Z = 0 := Finset.sum_eq_zero fun i _ ↦ sq_eq_zero_iff.mp <| by
      have hsq : (vol i * (a i * b i)) ^ 2 = vol i * (vol i * a i ^ 2) * b i ^ 2 := by ring
      rw [hall i (Finset.mem_univ i), mul_zero, zero_mul] at hsq; exact hsq
    have hX0' : 0 = X := hX0; change Z ^ 2 ≤ X * Y; rw [hZ0, ← hX0']; simp
  · have hquad : 0 ≤ ∑ i, vol i * (X * b i - Z * a i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hvol i) (sq_nonneg _)
    have h1 : ∀ i, vol i * (X * b i - Z * a i) ^ 2 =
        X ^ 2 * (vol i * b i ^ 2) - (2 * X * Z) * (vol i * (a i * b i)) +
          Z ^ 2 * (vol i * a i ^ 2) := fun _ ↦ by ring
    have hexp : (∑ i, vol i * (X * b i - Z * a i) ^ 2) = X * (X * Y - Z ^ 2) := by
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change X ^ 2 * Y - (2 * X * Z) * Z + Z ^ 2 * X = X * (X * Y - Z ^ 2); ring
    have hdiff : 0 ≤ X * Y - Z ^ 2 := nonneg_of_mul_nonneg_right (hexp ▸ hquad) hXpos
    change Z ^ 2 ≤ X * Y; linarith

/-- Minkowski triangle inequality for `cellVolumeWeightedNorm` under nonnegative cell volumes. -/
theorem cellVolumeWeightedNorm_add_le {E : Type*} [SeminormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (x y : ι → E) :
    cellVolumeWeightedNorm vol (x + y) ≤
      cellVolumeWeightedNorm vol x + cellVolumeWeightedNorm vol y := by
  have hcs : ∑ i, vol i * (‖x i‖ * ‖y i‖) ≤
      cellVolumeWeightedNorm vol x * cellVolumeWeightedNorm vol y := by
    rcases le_or_gt (∑ i, vol i * (‖x i‖ * ‖y i‖)) 0 with hle | _
    · exact hle.trans (mul_nonneg (cellVolumeWeightedNorm_nonneg vol x)
        (cellVolumeWeightedNorm_nonneg vol y))
    · rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNorm_def,
        ← Real.sqrt_mul (cellVolumeWeightedNormSq_nonneg hvol x)]
      exact Real.le_sqrt_of_sq_le (weighted_cauchy_schwarz_sq hvol (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖))
  have hpt : cellVolumeWeightedNormSq vol (x + y) ≤
      cellVolumeWeightedNormSq vol x + 2 * (∑ i, vol i * (‖x i‖ * ‖y i‖)) +
        cellVolumeWeightedNormSq vol y := by
    rw [cellVolumeWeightedNormSq_def, cellVolumeWeightedNormSq_def, cellVolumeWeightedNormSq_def,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x i) (y i)) 2) (hvol i)
    rw [Pi.add_apply]; linarith
  have hx2 := sq_cellVolumeWeightedNorm hvol x; have hy2 := sq_cellVolumeWeightedNorm hvol y
  rw [cellVolumeWeightedNorm_def]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (cellVolumeWeightedNorm_nonneg vol x)
    (cellVolumeWeightedNorm_nonneg vol y), by nlinarith⟩

/-- Subadditivity of `cellVolumeWeightedNorm` on differences $x - y$. -/
theorem cellVolumeWeightedNorm_sub_le {E : Type*} [SeminormedAddCommGroup E] {vol : ι → ℝ}
    (hvol : ∀ i, 0 ≤ vol i) (x y : ι → E) :
    cellVolumeWeightedNorm vol (x - y) ≤
      cellVolumeWeightedNorm vol x + cellVolumeWeightedNorm vol y := by
  rw [sub_eq_add_neg, ← cellVolumeWeightedNorm_neg vol y]
  exact cellVolumeWeightedNorm_add_le hvol x (-y)
@[simp, grind =] theorem cellVolumeWeightedNorm_const_one_piLp {E : Type*}
    [SeminormedAddCommGroup E] (x : PiLp 2 (fun _ : ι ↦ E)) :
    cellVolumeWeightedNorm (fun _ ↦ 1) (WithLp.ofLp x) = ‖x‖ := by
  rw [cellVolumeWeightedNorm_def, cellVolumeWeightedNormSq_const_one_piLp,
    Real.sqrt_sq (norm_nonneg x)]

/-- Two-sided norm equivalence between `cellVolumeWeightedNorm` and the `PiLp 2` norm under uniform
positive lower and upper cell-volume bounds $0 < v_{\min} \le \mathrm{vol}_i \le v_{\max}$. -/
theorem cellVolumeWeightedNorm_bounds_piLp {E : Type*} [SeminormedAddCommGroup E] {vol : ι → ℝ}
    {vMin vMax : ℝ} (hvMin : 0 < vMin) (hlow : ∀ i, vMin ≤ vol i) (hhigh : ∀ i, vol i ≤ vMax)
    (x : PiLp 2 (fun _ : ι ↦ E)) :
    Real.sqrt vMin * ‖x‖ ≤ cellVolumeWeightedNorm vol (WithLp.ofLp x) ∧
      cellVolumeWeightedNorm vol (WithLp.ofLp x) ≤ Real.sqrt vMax * ‖x‖ := by
  have hsq_low : vMin * ‖x‖ ^ 2 ≤ cellVolumeWeightedNormSq vol (WithLp.ofLp x) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, cellVolumeWeightedNormSq_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hlow i) (sq_nonneg _)
  have hsq_high : cellVolumeWeightedNormSq vol (WithLp.ofLp x) ≤ vMax * ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, cellVolumeWeightedNormSq_def]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hhigh i) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hvMin.le, cellVolumeWeightedNorm_def]
    exact Real.sqrt_le_sqrt hsq_low
  · by_cases hx : ‖x‖ = 0
    · have h0 : cellVolumeWeightedNormSq vol (WithLp.ofLp x) = 0 :=
        le_antisymm (by simpa [hx] using hsq_high)
          (cellVolumeWeightedNormSq_nonneg (fun i ↦ hvMin.le.trans (hlow i)) (WithLp.ofLp x))
      rw [cellVolumeWeightedNorm_def, h0, Real.sqrt_zero, hx, mul_zero]
    · have hvMax : 0 ≤ vMax := nonneg_of_mul_nonneg_left
        ((cellVolumeWeightedNormSq_nonneg (fun i ↦ hvMin.le.trans (hlow i))
          (WithLp.ofLp x)).trans hsq_high) (sq_pos_of_ne_zero hx)
      rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hvMax, cellVolumeWeightedNorm_def]
      exact Real.sqrt_le_sqrt hsq_high

end CellVolumeWeightedNorm

/-! ### 2. Constitutive Aperture Hierarchy and Non-Converged Cutoff Conditioning -/

section ApertureModelsAndCutoff

/-- Three fracture-aperture constitutive models: constant volume and permeability (`modelA`),
displacement-dependent volume with constant permeability (`modelB`), and displacement-dependent
volume and cubic permeability (`modelC`). -/
inductive ApertureModel : Type | modelA | modelB | modelC deriving DecidableEq, Repr

/-- Volumetric fracture aperture selected by `ApertureModel`. -/
def modelVolAperture (m : ApertureModel) (aRef d_n : ℝ) : ℝ :=
  match m with | .modelA => aRef | .modelB | .modelC => fractureVolAperture aRef d_n
theorem modelVolAperture_def (m : ApertureModel) (aRef d_n : ℝ) :
    modelVolAperture m aRef d_n =
      match m with | .modelA => aRef | .modelB | .modelC => fractureVolAperture aRef d_n := rfl
@[simp, grind =] theorem modelVolAperture_modelA (aRef d_n : ℝ) :
    modelVolAperture .modelA aRef d_n = aRef := rfl
@[simp, grind =] theorem modelVolAperture_modelB (aRef d_n : ℝ) :
    modelVolAperture .modelB aRef d_n = fractureVolAperture aRef d_n := rfl
@[simp, grind =] theorem modelVolAperture_modelC (aRef d_n : ℝ) :
    modelVolAperture .modelC aRef d_n = fractureVolAperture aRef d_n := rfl
/-- Hydraulic fracture aperture selected by `ApertureModel`. -/
def modelHydAperture (m : ApertureModel) (ARef d_n : ℝ) : ℝ :=
  match m with | .modelA | .modelB => ARef | .modelC => fractureHydAperture ARef d_n
theorem modelHydAperture_def (m : ApertureModel) (ARef d_n : ℝ) :
    modelHydAperture m ARef d_n =
      match m with | .modelA | .modelB => ARef | .modelC => fractureHydAperture ARef d_n := rfl
@[simp, grind =] theorem modelHydAperture_modelA (ARef d_n : ℝ) :
    modelHydAperture .modelA ARef d_n = ARef := rfl
@[simp, grind =] theorem modelHydAperture_modelB (ARef d_n : ℝ) :
    modelHydAperture .modelB ARef d_n = ARef := rfl
@[simp, grind =] theorem modelHydAperture_modelC (ARef d_n : ℝ) :
    modelHydAperture .modelC ARef d_n = fractureHydAperture ARef d_n := rfl
@[simp, grind =] theorem modelVolAperture_zero_jump (m : ApertureModel) (aRef : ℝ) :
    modelVolAperture m aRef 0 = aRef := by cases m <;> simp
@[simp, grind =] theorem modelHydAperture_zero_jump (m : ApertureModel) (ARef : ℝ) :
    modelHydAperture m ARef 0 = ARef := by cases m <;> simp
/-- Exact coincidence of volumetric and hydraulic apertures across all models at $d_n = 0$. -/
theorem apertureModel_coincide_zero_jump (m₁ m₂ : ApertureModel) (aRef ARef : ℝ) :
    modelVolAperture m₁ aRef 0 = modelVolAperture m₂ aRef 0 ∧
      modelHydAperture m₁ ARef 0 = modelHydAperture m₂ ARef 0 := by simp
/-- Models B and C share identical volumetric apertures. -/
theorem modelVolAperture_modelB_eq_modelC (aRef d_n : ℝ) :
    modelVolAperture .modelB aRef d_n = modelVolAperture .modelC aRef d_n := rfl
/-- Models A and B share identical cubic interface permeabilities. -/
theorem interfacePermeability_modelA_eq_modelB (ARef d_n : ℝ) :
    interfacePermeability (modelHydAperture .modelA ARef d_n) =
      interfacePermeability (modelHydAperture .modelB ARef d_n) := rfl

/-- Strict volumetric aperture increase from `modelA` to `modelB` under active shear dilation. -/
theorem modelVolAperture_modelA_lt_modelB_of_shearDilation {E : Type*} [NormedAddCommGroup E]
    {ψ d_n : ℝ} {uJumpTau : E} (aRef : ℝ) (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hu : uJumpTau ≠ 0) (hd : d_n = shearDilationGap ψ uJumpTau) :
    modelVolAperture .modelA aRef d_n < modelVolAperture .modelB aRef d_n := by
  have hgap : 0 < d_n := hd ▸ shearDilationGap_pos hψ₀ hψ₁ hu
  rw [modelVolAperture_modelA, modelVolAperture_modelB, fractureVolAperture_def]; linarith

/-- Strict cubic interface permeability increase from `modelB` to `modelC` under active shear
dilation for $\mathcal{A}_{\mathrm{ref}} \ge 0$. -/
theorem interfacePermeability_modelB_lt_modelC_of_shearDilation {E : Type*} [NormedAddCommGroup E]
    {ψ ARef d_n : ℝ} {uJumpTau : E} (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hu : uJumpTau ≠ 0) (hd : d_n = shearDilationGap ψ uJumpTau) (hARef : 0 ≤ ARef) :
    interfacePermeability (modelHydAperture .modelB ARef d_n) <
      interfacePermeability (modelHydAperture .modelC ARef d_n) := by
  have hgap : 0 < d_n := hd ▸ shearDilationGap_pos hψ₀ hψ₁ hu
  rw [modelHydAperture_modelB, modelHydAperture_modelC, fractureHydAperture_def,
    interfacePermeability_def, interfacePermeability_def]
  have hsq : ARef ^ 2 < (ARef + d_n) ^ 2 := by nlinarith
  linarith

/-- Full strict constitutive hierarchy across Models A, B, and C under active shear dilation. -/
theorem apertureModel_strict_hierarchy_of_shearDilation {E : Type*} [NormedAddCommGroup E]
    {ψ aRef ARef d_n : ℝ} {uJumpTau : E} (hψ₀ : 0 < ψ) (hψ₁ : ψ < Real.pi / 2)
    (hu : uJumpTau ≠ 0) (hd : d_n = shearDilationGap ψ uJumpTau)
    (haRef : 0 < aRef) (hARef : 0 < ARef) :
    0 < modelVolAperture .modelA aRef d_n ∧
      modelVolAperture .modelA aRef d_n < modelVolAperture .modelB aRef d_n ∧
      modelVolAperture .modelB aRef d_n = modelVolAperture .modelC aRef d_n ∧
      0 < interfacePermeability (modelHydAperture .modelA ARef d_n) ∧
      interfacePermeability (modelHydAperture .modelA ARef d_n) =
        interfacePermeability (modelHydAperture .modelB ARef d_n) ∧
      interfacePermeability (modelHydAperture .modelB ARef d_n) <
        interfacePermeability (modelHydAperture .modelC ARef d_n) :=
  ⟨haRef, modelVolAperture_modelA_lt_modelB_of_shearDilation aRef hψ₀ hψ₁ hu hd, rfl,
    interfacePermeability_pos hARef.ne', rfl,
    interfacePermeability_modelB_lt_modelC_of_shearDilation hψ₀ hψ₁ hu hd hARef.le⟩

/-- Residual-aperture lower-cutoff volumetric aperture $\max(a_{\mathrm{ref}}, a_{\mathrm{ref}} +
d_n)$ preventing nonpositive apertures on non-converged penetrating iterates. -/
def cutoffVolAperture (aRef d_n : ℝ) : ℝ := max aRef (fractureVolAperture aRef d_n)
theorem cutoffVolAperture_def (aRef d_n : ℝ) :
    cutoffVolAperture aRef d_n = max aRef (fractureVolAperture aRef d_n) := rfl
/-- Additive decomposition `cutoffVolAperture aRef d_n = aRef + max 0 d_n`. -/
theorem cutoffVolAperture_eq_add_max_zero (aRef d_n : ℝ) :
    cutoffVolAperture aRef d_n = aRef + max 0 d_n := by
  rw [cutoffVolAperture_def, fractureVolAperture_def]; rcases le_total 0 d_n with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, add_zero, max_eq_left (by linarith)]
/-- Lower bound `aRef ≤ cutoffVolAperture aRef d_n` for all normal jumps $d_n$. -/
theorem le_cutoffVolAperture (aRef d_n : ℝ) : aRef ≤ cutoffVolAperture aRef d_n := by
  rw [cutoffVolAperture_def]; exact le_max_left _ _
/-- Strict positivity of `cutoffVolAperture aRef d_n` for all $d_n \in \mathbb{R}$ when
$a_{\mathrm{ref}} > 0$. -/
theorem cutoffVolAperture_pos {aRef : ℝ} (haRef : 0 < aRef) (d_n : ℝ) :
    0 < cutoffVolAperture aRef d_n := haRef.trans_le (le_cutoffVolAperture aRef d_n)
/-- On deeply penetrating iterates $d_n < -a_{\mathrm{ref}}$, `fractureVolAperture` is negative
whereas `cutoffVolAperture` remains strictly positive at $a_{\mathrm{ref}}$. -/
theorem fractureVolAperture_neg_and_cutoffVolAperture_eq_of_lt_neg {aRef d_n : ℝ}
    (haRef : 0 < aRef) (hd : d_n < -aRef) :
    fractureVolAperture aRef d_n < 0 ∧ cutoffVolAperture aRef d_n = aRef ∧
      0 < cutoffVolAperture aRef d_n := by
  have hneg : fractureVolAperture aRef d_n < 0 := by rw [fractureVolAperture_def]; linarith
  have hcut : cutoffVolAperture aRef d_n = aRef := by
    rw [cutoffVolAperture_def]; exact max_eq_left (hneg.le.trans haRef.le)
  exact ⟨hneg, hcut, cutoffVolAperture_pos haRef d_n⟩

/-- Residual-aperture lower-cutoff hydraulic aperture
$\max(\mathcal{A}_{\mathrm{ref}}, \mathcal{A}_{\mathrm{ref}} + d_n)$. -/
def cutoffHydAperture (ARef d_n : ℝ) : ℝ := max ARef (fractureHydAperture ARef d_n)
theorem cutoffHydAperture_def (ARef d_n : ℝ) :
    cutoffHydAperture ARef d_n = max ARef (fractureHydAperture ARef d_n) := rfl
/-- Additive decomposition `cutoffHydAperture ARef d_n = ARef + max 0 d_n`. -/
theorem cutoffHydAperture_eq_add_max_zero (ARef d_n : ℝ) :
    cutoffHydAperture ARef d_n = ARef + max 0 d_n := by
  rw [cutoffHydAperture_def, fractureHydAperture_def]; rcases le_total 0 d_n with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left h, add_zero, max_eq_left (by linarith)]
/-- Lower bound `ARef ≤ cutoffHydAperture ARef d_n` for all normal jumps $d_n$. -/
theorem le_cutoffHydAperture (ARef d_n : ℝ) : ARef ≤ cutoffHydAperture ARef d_n := by
  rw [cutoffHydAperture_def]; exact le_max_left _ _
/-- Strict positivity of `cutoffHydAperture ARef d_n` for all $d_n \in \mathbb{R}$ when
$\mathcal{A}_{\mathrm{ref}} > 0$. -/
theorem cutoffHydAperture_pos {ARef : ℝ} (hARef : 0 < ARef) (d_n : ℝ) :
    0 < cutoffHydAperture ARef d_n := hARef.trans_le (le_cutoffHydAperture ARef d_n)
/-- Exact converged-state agreement for volumetric aperture on any Signorini nonpenetrating state
with dilation angle $0 \le \psi < \pi / 2$. -/
theorem cutoffVolAperture_eq_of_isNonpenetrating {E : Type*} [SeminormedAddCommGroup E]
    {d_n ψ lam_n : ℝ} {uJumpTau : E} (aRef : ℝ)
    (h : IsNonpenetrating d_n (shearDilationGap ψ uJumpTau) lam_n)
    (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ < Real.pi / 2) :
    cutoffVolAperture aRef d_n = fractureVolAperture aRef d_n := by
  have hgap := shearDilationGap_nonneg hψ₀ hψ₁ uJumpTau; rw [isNonpenetrating_iff] at h
  rw [cutoffVolAperture_def, fractureVolAperture_def]; exact max_eq_right (by linarith [h.1])
/-- Exact converged-state agreement for hydraulic aperture on any Signorini nonpenetrating state
with dilation angle $0 \le \psi < \pi / 2$. -/
theorem cutoffHydAperture_eq_of_isNonpenetrating {E : Type*} [SeminormedAddCommGroup E]
    {d_n ψ lam_n : ℝ} {uJumpTau : E} (ARef : ℝ)
    (h : IsNonpenetrating d_n (shearDilationGap ψ uJumpTau) lam_n)
    (hψ₀ : 0 ≤ ψ) (hψ₁ : ψ < Real.pi / 2) :
    cutoffHydAperture ARef d_n = fractureHydAperture ARef d_n := by
  have hgap := shearDilationGap_nonneg hψ₀ hψ₁ uJumpTau; rw [isNonpenetrating_iff] at h
  rw [cutoffHydAperture_def, fractureHydAperture_def]; exact max_eq_right (by linarith [h.1])

end ApertureModelsAndCutoff

/-! ### 3. IRM Augmentation Parameter Schedule and Capped Update Analysis -/

section IRMAugmentationSchedule

/-- Literal outer-loop IRM augmentation parameter formula $\max(10^3, 10^k \cdot c)$. -/
def paperIRMScheduleLiteral (c : ℝ) (k : ℕ) : ℝ := max (10 ^ 3) ((10 : ℝ) ^ k * c)
theorem paperIRMScheduleLiteral_def (c : ℝ) (k : ℕ) :
    paperIRMScheduleLiteral c k = max (10 ^ 3) ((10 : ℝ) ^ k * c) := rfl
/-- Discrepancy at $k = 0$: for every starting augmentation parameter $c < 10^3$, the literal
`max` expression immediately evaluates to $10^3 \ne c$ rather than starting at $c$. -/
theorem paperIRMScheduleLiteral_zero_of_lt {c : ℝ} (hc : c < 10 ^ 3) :
    paperIRMScheduleLiteral c 0 = 10 ^ 3 ∧ paperIRMScheduleLiteral c 0 ≠ c := by
  have h0 : paperIRMScheduleLiteral c 0 = 10 ^ 3 := by
    rw [paperIRMScheduleLiteral_def, pow_zero, one_mul, max_eq_left hc.le]
  exact ⟨h0, h0 ▸ hc.ne'⟩
/-- Degeneracy at $k = 0$: `paperIRMScheduleLiteral` assigns the exact same initial value to all
starting parameters $c_1, c_2 \le 10^3$. -/
theorem paperIRMScheduleLiteral_zero_eq_of_le {c₁ c₂ : ℝ}
    (hc₁ : c₁ ≤ 10 ^ 3) (hc₂ : c₂ ≤ 10 ^ 3) :
    paperIRMScheduleLiteral c₁ 0 = paperIRMScheduleLiteral c₂ 0 := by
  simp only [paperIRMScheduleLiteral_def, pow_zero, one_mul, max_eq_left hc₁, max_eq_left hc₂]
/-- Concrete verification of the literal `max` discrepancy on $c \in \{10^{-3}, 10^{-1}, 1, 10\}$.
-/
theorem paperIRMScheduleLiteral_benchmark_counterexamples :
    (paperIRMScheduleLiteral ((10 : ℝ) ^ (-3 : ℤ)) 0 = 10 ^ 3 ∧
      paperIRMScheduleLiteral ((10 : ℝ) ^ (-3 : ℤ)) 0 ≠ (10 : ℝ) ^ (-3 : ℤ)) ∧
    (paperIRMScheduleLiteral (10 : ℝ)⁻¹ 0 = 10 ^ 3 ∧
      paperIRMScheduleLiteral (10 : ℝ)⁻¹ 0 ≠ (10 : ℝ)⁻¹) ∧
    (paperIRMScheduleLiteral 1 0 = 10 ^ 3 ∧ paperIRMScheduleLiteral 1 0 ≠ 1) ∧
    (paperIRMScheduleLiteral 10 0 = 10 ^ 3 ∧ paperIRMScheduleLiteral 10 0 ≠ 10) :=
  ⟨paperIRMScheduleLiteral_zero_of_lt (by norm_num),
    paperIRMScheduleLiteral_zero_of_lt (by norm_num),
    paperIRMScheduleLiteral_zero_of_lt (by norm_num),
    paperIRMScheduleLiteral_zero_of_lt (by norm_num)⟩
private lemma natCast_le_ten_pow (k : ℕ) : (k : ℝ) ≤ (10 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    push_cast; have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    simpa [pow_succ'] using (by linarith : (n : ℝ) + 1 ≤ 10 * (10 : ℝ) ^ n)
private lemma tendsto_ten_pow_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ (10 : ℝ) ^ k * c) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b; obtain ⟨N, hN⟩ := exists_nat_ge (b / c)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpow := (hN.trans (Nat.cast_le.mpr hk)).trans (natCast_le_ten_pow k)
  exact (by field_simp [hc.ne'] : b = (b / c) * c).trans_le (mul_le_mul_of_nonneg_right hpow hc.le)
/-- Unbounded divergence of `paperIRMScheduleLiteral c` as $k \to \infty$ for $c > 0$. -/
theorem tendsto_paperIRMScheduleLiteral_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (paperIRMScheduleLiteral c) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) (tendsto_ten_pow_mul_atTop hc)
  rw [paperIRMScheduleLiteral_def]; exact le_max_right _ _

/-- Repaired upper-capped geometric IRM augmentation schedule $\min(c_{\max}, 10^k \cdot c)$. -/
def irmAugmentationSchedule (cMax c : ℝ) (k : ℕ) : ℝ := min cMax ((10 : ℝ) ^ k * c)
theorem irmAugmentationSchedule_def (cMax c : ℝ) (k : ℕ) :
    irmAugmentationSchedule cMax c k = min cMax ((10 : ℝ) ^ k * c) := rfl
@[simp, grind =] theorem irmAugmentationSchedule_zero {cMax c : ℝ} (hc : c ≤ cMax) :
    irmAugmentationSchedule cMax c 0 = c := by
  rw [irmAugmentationSchedule_def, pow_zero, one_mul, min_eq_right hc]
/-- Upper-cap bound `irmAugmentationSchedule cMax c k ≤ cMax` for all outer iterations $k$. -/
theorem irmAugmentationSchedule_le_cMax (cMax c : ℝ) (k : ℕ) :
    irmAugmentationSchedule cMax c k ≤ cMax := by
  rw [irmAugmentationSchedule_def]; exact min_le_left _ _
/-- Strict positivity of `irmAugmentationSchedule cMax c k` for $c_{\max} > 0$ and $c > 0$. -/
theorem irmAugmentationSchedule_pos {cMax c : ℝ} (hcMax : 0 < cMax) (hc : 0 < c) (k : ℕ) :
    0 < irmAugmentationSchedule cMax c k := by
  rw [irmAugmentationSchedule_def]; exact lt_min hcMax (mul_pos (pow_pos (by norm_num) k) hc)
/-- Monotonicity of `irmAugmentationSchedule cMax c` in $k$ for $c \ge 0$. -/
theorem monotone_irmAugmentationSchedule {c : ℝ} (cMax : ℝ) (hc : 0 ≤ c) :
    Monotone (irmAugmentationSchedule cMax c) := fun _ _ hij ↦ by
  rw [irmAugmentationSchedule_def, irmAugmentationSchedule_def]
  exact min_le_min_left cMax (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) hc)
/-- Finite-step upper-cap saturation for $c > 0$ and $c_{\max} > 0$. -/
theorem exists_irmAugmentationSchedule_eq_cMax {cMax c : ℝ} (hcMax : 0 < cMax) (hc : 0 < c) :
    (∀ k, 0 < irmAugmentationSchedule cMax c k) ∧
      ∃ K : ℕ, ∀ k ≥ K, irmAugmentationSchedule cMax c k = cMax := by
  refine ⟨irmAugmentationSchedule_pos hcMax hc, ?_⟩
  obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp (tendsto_ten_pow_mul_atTop hc)) cMax
  exact ⟨K, fun k hk ↦ by rw [irmAugmentationSchedule_def]; exact min_eq_left (hK k hk)⟩

end IRMAugmentationSchedule

/-! ### 4. Adaptive Time-Stepping, Injection Schedule, and Termination Guarantees -/

section AdaptiveTimeSteppingAndInjection

/-- Adaptive time-step controller based on the open iteration interval
$(\mathrm{low}, \mathrm{high})$ (endpoints excluded). -/
def adaptiveTimeStep (low high : ℕ) (dt : ℝ) (iters : ℕ) : ℝ :=
  if iters ≤ low then 3 * dt else if iters < high then dt else (7 / 10 : ℝ) * dt
theorem adaptiveTimeStep_def (low high : ℕ) (dt : ℝ) (iters : ℕ) :
    adaptiveTimeStep low high dt iters =
      if iters ≤ low then 3 * dt else if iters < high then dt else (7 / 10 : ℝ) * dt := rfl
@[simp, grind =] theorem adaptiveTimeStep_of_le {low high iters : ℕ} (h : iters ≤ low) (dt : ℝ) :
    adaptiveTimeStep low high dt iters = 3 * dt := by rw [adaptiveTimeStep_def]; split_ifs; rfl
@[simp, grind =] theorem adaptiveTimeStep_of_mem_Ioo {low high iters : ℕ} (hlow : low < iters)
    (hhigh : iters < high) (dt : ℝ) : adaptiveTimeStep low high dt iters = dt := by
  rw [adaptiveTimeStep_def]; split_ifs <;> first | rfl | omega
@[simp, grind =] theorem adaptiveTimeStep_of_ge {low high iters : ℕ} (hlow : low < high)
    (h : high ≤ iters) (dt : ℝ) : adaptiveTimeStep low high dt iters = (7 / 10 : ℝ) * dt := by
  rw [adaptiveTimeStep_def]; split_ifs <;> first | rfl | omega
/-- Two-dimensional adaptive time-step specialization with open target range $(4, 20)$. -/
def adaptiveTimeStep2D (dt : ℝ) (iters : ℕ) : ℝ := adaptiveTimeStep 4 20 dt iters
theorem adaptiveTimeStep2D_def (dt : ℝ) (iters : ℕ) :
    adaptiveTimeStep2D dt iters = adaptiveTimeStep 4 20 dt iters := rfl
/-- Standard three-dimensional adaptive time-step specialization with open target range $(8, 20)$.
-/
def adaptiveTimeStep3D (dt : ℝ) (iters : ℕ) : ℝ := adaptiveTimeStep 8 20 dt iters
theorem adaptiveTimeStep3D_def (dt : ℝ) (iters : ℕ) :
    adaptiveTimeStep3D dt iters = adaptiveTimeStep 8 20 dt iters := rfl
/-- Challenging three-dimensional adaptive time-step specialization with open range $(10, 20)$. -/
def adaptiveTimeStep3DChallenging (dt : ℝ) (iters : ℕ) : ℝ := adaptiveTimeStep 10 20 dt iters
theorem adaptiveTimeStep3DChallenging_def (dt : ℝ) (iters : ℕ) :
    adaptiveTimeStep3DChallenging dt iters = adaptiveTimeStep 10 20 dt iters := rfl
/-- Open-endpoint behavior of the three benchmark controllers `(4, 20)`, `(8, 20)`, `(10, 20)`. -/
theorem adaptiveTimeStep_benchmark_endpoints (dt : ℝ) :
    adaptiveTimeStep2D dt 4 = 3 * dt ∧ adaptiveTimeStep2D dt 5 = dt ∧
      adaptiveTimeStep2D dt 20 = (7 / 10 : ℝ) * dt ∧
      adaptiveTimeStep3D dt 8 = 3 * dt ∧ adaptiveTimeStep3D dt 9 = dt ∧
      adaptiveTimeStep3D dt 20 = (7 / 10 : ℝ) * dt ∧
      adaptiveTimeStep3DChallenging dt 10 = 3 * dt ∧ adaptiveTimeStep3DChallenging dt 11 = dt ∧
      adaptiveTimeStep3DChallenging dt 20 = (7 / 10 : ℝ) * dt := by
  simp [adaptiveTimeStep2D_def, adaptiveTimeStep3D_def, adaptiveTimeStep3DChallenging_def]
/-- Strict positivity preservation of `adaptiveTimeStep` for $\Delta t > 0$. -/
theorem adaptiveTimeStep_pos (low high : ℕ) {dt : ℝ} (hdt : 0 < dt) (iters : ℕ) :
    0 < adaptiveTimeStep low high dt iters := by rw [adaptiveTimeStep_def]; split_ifs <;> linarith
/-- Two-sided scaling bounds $0.7 \Delta t \le \mathrm{adaptiveTimeStep} \le 3 \Delta t$ for
$\Delta t \ge 0$. -/
theorem adaptiveTimeStep_bounds (low high : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) (iters : ℕ) :
    (7 / 10 : ℝ) * dt ≤ adaptiveTimeStep low high dt iters ∧
      adaptiveTimeStep low high dt iters ≤ 3 * dt := by
  rw [adaptiveTimeStep_def]; split_ifs <;> constructor <;> linarith
/-- `adaptiveTimeStep` is antitone in the iteration count for $\Delta t \ge 0$. -/
theorem antitone_adaptiveTimeStep (low high : ℕ) {dt : ℝ} (hdt : 0 ≤ dt) :
    Antitone (adaptiveTimeStep low high dt) := fun _ _ hij ↦ by
  rw [adaptiveTimeStep_def, adaptiveTimeStep_def]; split_ifs <;> first | omega | linarith

/-- Step-halving recomputation rule $\Delta t / 2^{\mathrm{attempts}}$ after failed steps. -/
def recomputeTimeStep (dt : ℝ) (attempts : ℕ) : ℝ := dt / (2 : ℝ) ^ attempts
theorem recomputeTimeStep_def (dt : ℝ) (attempts : ℕ) :
    recomputeTimeStep dt attempts = dt / (2 : ℝ) ^ attempts := rfl
@[simp, grind =] theorem recomputeTimeStep_zero (dt : ℝ) : recomputeTimeStep dt 0 = dt := by
  rw [recomputeTimeStep_def, pow_zero, div_one]
/-- One additional recomputation attempt halves `recomputeTimeStep`. -/
theorem recomputeTimeStep_succ (dt : ℝ) (attempts : ℕ) :
    recomputeTimeStep dt (attempts + 1) = recomputeTimeStep dt attempts / 2 := by
  rw [recomputeTimeStep_def, recomputeTimeStep_def, pow_succ, div_div]
/-- Strict positivity of `recomputeTimeStep dt attempts` for $\Delta t > 0$. -/
theorem recomputeTimeStep_pos {dt : ℝ} (hdt : 0 < dt) (attempts : ℕ) :
    0 < recomputeTimeStep dt attempts := by
  rw [recomputeTimeStep_def]; exact div_pos hdt (pow_pos (by norm_num) attempts)
/-- Strict geometric decay of `recomputeTimeStep` in `attempts` for $\Delta t > 0$. -/
theorem strictAnti_recomputeTimeStep {dt : ℝ} (hdt : 0 < dt) :
    StrictAnti (recomputeTimeStep dt) := fun i _ hij ↦ by
  rw [recomputeTimeStep_def, recomputeTimeStep_def]
  exact div_lt_div_of_pos_left hdt (pow_pos (by norm_num) i) (pow_lt_pow_right₀ (by norm_num) hij)
/-- Four consecutive step halvings strictly fall below the one-tenth step-size floor
$\Delta t_{\mathrm{init}} / 10$ for $\Delta t_{\mathrm{init}} > 0$. -/
theorem recomputeTimeStep_four_lt_tenth {dtInit : ℝ} (hdt : 0 < dtInit) :
    recomputeTimeStep dtInit 4 < dtInit / 10 := by rw [recomputeTimeStep_def]; linarith

/-- Stepwise well injection pressure schedule $p_{\mathrm{bg}} + (\mathrm{phase} + 1) \Delta p$. -/
def wellInjectionPressure (pBg dp : ℝ) (phase : ℕ) : ℝ := pBg + (phase + 1 : ℝ) * dp
theorem wellInjectionPressure_def (pBg dp : ℝ) (phase : ℕ) :
    wellInjectionPressure pBg dp phase = pBg + (phase + 1 : ℝ) * dp := rfl
@[simp, grind =] theorem wellInjectionPressure_zero (pBg dp : ℝ) :
    wellInjectionPressure pBg dp 0 = pBg + dp := by rw [wellInjectionPressure_def]; norm_num
/-- Each subsequent injection phase increments `wellInjectionPressure` by $\Delta p$. -/
theorem wellInjectionPressure_succ (pBg dp : ℝ) (phase : ℕ) :
    wellInjectionPressure pBg dp (phase + 1) = wellInjectionPressure pBg dp phase + dp := by
  rw [wellInjectionPressure_def, wellInjectionPressure_def]; push_cast; ring
/-- Strict monotonicity of `wellInjectionPressure` across phases when $\Delta p > 0$. -/
theorem strictMono_wellInjectionPressure (pBg : ℝ) {dp : ℝ} (hdp : 0 < dp) :
    StrictMono (wellInjectionPressure pBg dp) := fun i j hij ↦ by
  rw [wellInjectionPressure_def, wellInjectionPressure_def]
  have hcast : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith
/-- Wellhead pressures $21\text{ MPa}$, $22\text{ MPa}$, and $23\text{ MPa}$ across the three
one-hour geothermal stimulation phases above $20\text{ MPa}$ background pressure. -/
theorem wellInjectionPressure_geothermal_three_phases :
    wellInjectionPressure 2e7 1e6 0 = 2.1e7 ∧ wellInjectionPressure 2e7 1e6 1 = 2.2e7 ∧
      wellInjectionPressure 2e7 1e6 2 = 2.3e7 := by
  rw [wellInjectionPressure_def, wellInjectionPressure_def, wellInjectionPressure_def]; norm_num

/-- Single-step non-convergence detection predicate ($30 < \mathrm{nlIters}$, $10^5 < \|r\|$, or
$300 < \mathrm{gmresIters}$). -/
def IsStepNonConvergent (nlIters gmresIters : ℕ) (resNorm : ℝ) : Prop :=
  30 < nlIters ∨ (10 : ℝ) ^ 5 < resNorm ∨ 300 < gmresIters
theorem isStepNonConvergent_def (nlIters gmresIters : ℕ) (resNorm : ℝ) :
    IsStepNonConvergent nlIters gmresIters resNorm =
      (30 < nlIters ∨ (10 : ℝ) ^ 5 < resNorm ∨ 300 < gmresIters) := rfl
@[simp, grind =] theorem isStepNonConvergent_iff (nlIters gmresIters : ℕ) (resNorm : ℝ) :
    IsStepNonConvergent nlIters gmresIters resNorm ↔
      30 < nlIters ∨ (10 : ℝ) ^ 5 < resNorm ∨ 300 < gmresIters := Iff.rfl

/-- Simulation-level termination criterion ($800 < \mathrm{totalNlIters}$,
$\Delta t < \Delta t_{\mathrm{init}} / 10$, or $6 \le \mathrm{failedAttempts}$). -/
def IsSimulationTerminated (totalNlIters : ℕ) (dtInit dt : ℝ) (failedAttempts : ℕ) : Prop :=
  800 < totalNlIters ∨ dt < dtInit / 10 ∨ 6 ≤ failedAttempts
theorem isSimulationTerminated_def (totalNlIters : ℕ) (dtInit dt : ℝ) (failedAttempts : ℕ) :
    IsSimulationTerminated totalNlIters dtInit dt failedAttempts =
      (800 < totalNlIters ∨ dt < dtInit / 10 ∨ 6 ≤ failedAttempts) := rfl
@[simp, grind =] theorem isSimulationTerminated_iff (totalNlIters : ℕ) (dtInit dt : ℝ)
    (failedAttempts : ℕ) :
    IsSimulationTerminated totalNlIters dtInit dt failedAttempts ↔
      800 < totalNlIters ∨ dt < dtInit / 10 ∨ 6 ≤ failedAttempts := Iff.rfl

/-- Guaranteed termination within $4$ step halvings prior to the $6$-attempt cap. -/
theorem isSimulationTerminated_of_four_le_attempts (totalNlIters : ℕ) {dtInit : ℝ}
    (hdt : 0 < dtInit) {attempts : ℕ} (hatt : 4 ≤ attempts) :
    IsSimulationTerminated totalNlIters dtInit (recomputeTimeStep dtInit attempts) attempts := by
  rw [isSimulationTerminated_iff]; right; left
  rcases eq_or_lt_of_le hatt with rfl | hgt
  · exact recomputeTimeStep_four_lt_tenth hdt
  · exact (strictAnti_recomputeTimeStep hdt hgt).trans (recomputeTimeStep_four_lt_tenth hdt)

/-- Sharpness of the $4$-halving threshold: $3$ halvings do not trigger termination when
$\mathrm{totalNlIters} \le 800$. -/
theorem not_isSimulationTerminated_three_attempts {totalNlIters : ℕ} (htot : totalNlIters ≤ 800)
    {dtInit : ℝ} (hdt : 0 < dtInit) :
    ¬ IsSimulationTerminated totalNlIters dtInit (recomputeTimeStep dtInit 3) 3 := by
  rw [isSimulationTerminated_iff, recomputeTimeStep_def]; push Not
  exact ⟨htot, by linarith, by omega⟩

end AdaptiveTimeSteppingAndInjection

/-! ### 5. Crystalline Rock Parameters, 3D Stress Anisotropy, and 2D/3D Coupled Realizations -/

section GeothermalRockAndCoupledRealizations

/-- Crystalline rock Biot–Willis coefficient $\alpha = 4/5$. -/
def crystallineBiotCoeff : ℝ := 4 / 5
theorem crystallineBiotCoeff_def : crystallineBiotCoeff = 4 / 5 := rfl
/-- Crystalline fracture Coulomb friction coefficient $\mu = 1/2$. -/
def crystallineFrictionCoeff : ℝ := 1 / 2
theorem crystallineFrictionCoeff_def : crystallineFrictionCoeff = 1 / 2 := rfl
/-- Crystalline rock matrix permeability $k = 10^{-15}\text{ m}^2$. -/
def crystallineMatrixPerm : ℝ := 1e-15
theorem crystallineMatrixPerm_def : crystallineMatrixPerm = 1e-15 := rfl
/-- Crystalline rock reference porosity $\phi_{\mathrm{ref}} = 10^{-2}$. -/
def crystallineRefPorosity : ℝ := 1e-2
theorem crystallineRefPorosity_def : crystallineRefPorosity = 1e-2 := rfl
/-- Crystalline rock shear modulus $G = 1.7 \times 10^{10}\text{ Pa}$. -/
def crystallineShearModulus : ℝ := 1.7e10
theorem crystallineShearModulus_def : crystallineShearModulus = 1.7e10 := rfl
/-- Crystalline rock Lamé first parameter $\lambda_{\mathrm{Lam\acute{e}}} = 1.111 \times
10^{10}\text{ Pa}$. -/
def crystallineLameParam : ℝ := 1.111e10
theorem crystallineLameParam_def : crystallineLameParam = 1.111e10 := rfl
/-- Slightly compressible fluid compressibility $\gamma = 4 \times 10^{-10}\text{ Pa}^{-1}$. -/
def crystallineFluidCompressibility : ℝ := 4e-10
theorem crystallineFluidCompressibility_def : crystallineFluidCompressibility = 4e-10 := rfl
/-- Reference water density $\rho_{\mathrm{ref}}^f = 1000\text{ kg m}^{-3}$. -/
def crystallineRefFluidDensity : ℝ := 1000
theorem crystallineRefFluidDensity_def : crystallineRefFluidDensity = 1000 := rfl
/-- Crystalline solid grain density $\rho^s = 2700\text{ kg m}^{-3}$. -/
def crystallineSolidDensity : ℝ := 2700
theorem crystallineSolidDensity_def : crystallineSolidDensity = 2700 := rfl
/-- Dynamic fluid viscosity $\eta = 10^{-3}\text{ Pa s}$. -/
def crystallineFluidViscosity : ℝ := 1e-3
theorem crystallineFluidViscosity_def : crystallineFluidViscosity = 1e-3 := rfl
/-- Residual fracture volumetric aperture $a_{\mathrm{ref}} = 5 \times 10^{-4}\text{ m}$. -/
def crystallineRefVolAperture : ℝ := 5e-4
theorem crystallineRefVolAperture_def : crystallineRefVolAperture = 5e-4 := rfl
/-- Residual fracture hydraulic aperture $\mathcal{A}_{\mathrm{ref}} = 5 \times 10^{-4}\text{ m}$.
-/
def crystallineRefHydAperture : ℝ := 5e-4
theorem crystallineRefHydAperture_def : crystallineRefHydAperture = 5e-4 := rfl
/-- Fracture shear-dilation angle $\psi = 5 \pi / 180$ radians ($5^\circ$). -/
def crystallineDilationAngle : ℝ := 5 * Real.pi / 180
theorem crystallineDilationAngle_def : crystallineDilationAngle = 5 * Real.pi / 180 := rfl
/-- Reservoir reference pore pressure $p_{\mathrm{ref}} = 2 \times 10^7\text{ Pa}$. -/
def crystallineRefPressure : ℝ := 2e7
theorem crystallineRefPressure_def : crystallineRefPressure = 2e7 := rfl

/-- Positivity of all moduli, Biot–porosity ordering $0 < \phi_{\mathrm{ref}} < \alpha < 1$,
positive bulk modulus $\lambda + \frac{2}{3} G > 0$, and positive specific storage numerator
$(\alpha - \phi_{\mathrm{ref}})(1 - \alpha) > 0$ for crystalline geothermal rock. -/
theorem crystallineRock_physical_bounds :
    0 < crystallineRefPorosity ∧ crystallineRefPorosity < crystallineBiotCoeff ∧
      crystallineBiotCoeff < 1 ∧ 0 < crystallineFrictionCoeff ∧ 0 < crystallineMatrixPerm ∧
      0 < crystallineShearModulus ∧ 0 < crystallineLameParam ∧
      0 < crystallineLameParam + (2 / 3 : ℝ) * crystallineShearModulus ∧
      0 < (crystallineBiotCoeff - crystallineRefPorosity) * (1 - crystallineBiotCoeff) ∧
      0 < crystallineFluidCompressibility ∧ 0 < crystallineRefFluidDensity ∧
      0 < crystallineSolidDensity ∧ 0 < crystallineFluidViscosity ∧
      0 < crystallineRefVolAperture ∧ 0 < crystallineRefHydAperture ∧
      0 < crystallineRefPressure := by
  rw [crystallineRefPorosity_def, crystallineBiotCoeff_def, crystallineFrictionCoeff_def,
    crystallineMatrixPerm_def, crystallineShearModulus_def, crystallineLameParam_def,
    crystallineFluidCompressibility_def, crystallineRefFluidDensity_def,
    crystallineSolidDensity_def, crystallineFluidViscosity_def, crystallineRefVolAperture_def,
    crystallineRefHydAperture_def, crystallineRefPressure_def]; norm_num

/-- Acute-angle bounds $0 < \psi < \pi / 2$ for `crystallineDilationAngle`. -/
theorem crystallineDilationAngle_bounds :
    0 < crystallineDilationAngle ∧ crystallineDilationAngle < Real.pi / 2 := by
  rw [crystallineDilationAngle_def]; have hpi := Real.pi_pos; exact ⟨by linarith, by linarith⟩

/-- Strict positivity of `shearDilationGap crystallineDilationAngle uJumpTau` on nonzero jumps. -/
theorem crystalline_shearDilationGap_pos {E : Type*} [NormedAddCommGroup E] {uJumpTau : E}
    (hu : uJumpTau ≠ 0) : 0 < shearDilationGap crystallineDilationAngle uJumpTau :=
  shearDilationGap_pos crystallineDilationAngle_bounds.1 crystallineDilationAngle_bounds.2 hu

/-- Standard 3D anisotropic compressive boundary stress tensor
$\mathrm{diag}(-0.6 \rho^s g z, -0.6 \rho^s g z, -\rho^s g z)$. -/
def stress3DStandard (ρs g depth : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-0.6 * ρs * g * depth, -0.6 * ρs * g * depth, -ρs * g * depth]
theorem stress3DStandard_def (ρs g depth : ℝ) :
    stress3DStandard ρs g depth =
      Matrix.diagonal ![-0.6 * ρs * g * depth, -0.6 * ρs * g * depth, -ρs * g * depth] := rfl
/-- Challenging 3D strongly anisotropic compressive boundary stress tensor
$\mathrm{diag}(-0.6 \rho^s g z, -0.4 \rho^s g z, -\rho^s g z)$ with reduced $y$-compression. -/
def stress3DChallenging (ρs g depth : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-0.6 * ρs * g * depth, -0.4 * ρs * g * depth, -ρs * g * depth]
theorem stress3DChallenging_def (ρs g depth : ℝ) :
    stress3DChallenging ρs g depth =
      Matrix.diagonal ![-0.6 * ρs * g * depth, -0.4 * ρs * g * depth, -ρs * g * depth] := rfl

private lemma norm_sq_toLp2 (x0 x1 : ℝ) :
    ‖(WithLp.toLp 2 ![x0, x1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  change ‖x0‖ ^ 2 + ‖x1‖ ^ 2 = x0 ^ 2 + x1 ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
private lemma inner_toLp2 (x0 x1 y0 y1 : ℝ) :
    ⟪(WithLp.toLp 2 ![x0, x1] : EuclideanSpace ℝ (Fin 2)), WithLp.toLp 2 ![y0, y1]⟫_ℝ =
      x0 * y0 + x1 * y1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change y0 * x0 + y1 * x1 = x0 * y0 + x1 * y1; ring
private lemma norm_sq_toLp3 (x0 x1 x2 : ℝ) :
    ‖(WithLp.toLp 2 ![x0, x1, x2] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  change ‖x0‖ ^ 2 + ‖x1‖ ^ 2 + ‖x2‖ ^ 2 = x0 ^ 2 + x1 ^ 2 + x2 ^ 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
private lemma inner_toLp3 (x0 x1 x2 y0 y1 y2 : ℝ) :
    ⟪(WithLp.toLp 2 ![x0, x1, x2] : EuclideanSpace ℝ (Fin 3)),
      WithLp.toLp 2 ![y0, y1, y2]⟫_ℝ = x0 * y0 + x1 * y1 + x2 * y2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  change y0 * x0 + y1 * x1 + y2 * x2 = x0 * y0 + x1 * y1 + x2 * y2; ring
private lemma diagonal3_toEuclideanLin (d0 d1 d2 x0 x1 x2 : ℝ) :
    (Matrix.diagonal ![d0, d1, d2]).toEuclideanLin (WithLp.toLp 2 ![x0, x1, x2]) =
      WithLp.toLp 2 ![d0 * x0, d1 * x1, d2 * x2] := by
  ext i
  change (Matrix.diagonal ![d0, d1, d2]).mulVec ![x0, x1, x2] i = ![d0 * x0, d1 * x1, d2 * x2] i
  fin_cases i <;> simp [Matrix.mulVec_diagonal]
private lemma toLp3_linear_comb (a0 a1 a2 c b0 b1 b2 : ℝ) :
    (WithLp.toLp 2 ![a0, a1, a2] : EuclideanSpace ℝ (Fin 3)) +
        c • WithLp.toLp 2 ![b0, b1, b2] =
      WithLp.toLp 2 ![a0 + c * b0, a1 + c * b1, a2 + c * b2] := by ext i; fin_cases i <;> rfl

private lemma diag_traction_normal_and_tangential {cy ρs g depth p ny nz : ℝ}
    (hunit : ny ^ 2 + nz ^ 2 = 1) :
    normalComp (WithLp.toLp 2 ![0, ny, nz])
      ((Matrix.diagonal ![-0.6 * ρs * g * depth, -cy * ρs * g * depth, -ρs * g * depth]
        ).toEuclideanLin (WithLp.toLp 2 ![0, ny, nz]) + p • WithLp.toLp 2 ![0, ny, nz]) =
        p - ρs * g * depth * (cy * ny ^ 2 + nz ^ 2) ∧
    ‖tangentialComp (WithLp.toLp 2 ![0, ny, nz])
      ((Matrix.diagonal ![-0.6 * ρs * g * depth, -cy * ρs * g * depth, -ρs * g * depth]
        ).toEuclideanLin (WithLp.toLp 2 ![0, ny, nz]) + p • WithLp.toLp 2 ![0, ny, nz])‖ ^ 2 =
        ((1 - cy) * ρs * g * depth * ny * nz) ^ 2 := by
  rw [diagonal3_toEuclideanLin, toLp3_linear_comb]
  have hnc : normalComp (WithLp.toLp 2 ![0, ny, nz])
      (WithLp.toLp 2 ![-0.6 * ρs * g * depth * 0 + p * 0,
        -cy * ρs * g * depth * ny + p * ny, -ρs * g * depth * nz + p * nz]) =
      p - ρs * g * depth * (cy * ny ^ 2 + nz ^ 2) := by
    rw [normalComp_def, inner_toLp3]; linear_combination p * hunit
  refine ⟨hnc, ?_⟩
  rw [tangentialComp_eq_sub_normalComp_smul, hnc, sub_eq_add_neg, ← neg_smul,
    toLp3_linear_comb, norm_sq_toLp3]
  have hc1 : -cy * ρs * g * depth * ny + p * ny +
      -(p - ρs * g * depth * (cy * ny ^ 2 + nz ^ 2)) * ny =
      ρs * g * depth * ny * (cy * (ny ^ 2 + nz ^ 2) + (1 - cy) * nz ^ 2 - cy) := by ring
  have hc2 : -ρs * g * depth * nz + p * nz +
      -(p - ρs * g * depth * (cy * ny ^ 2 + nz ^ 2)) * nz =
      ρs * g * depth * nz * ((ny ^ 2 + nz ^ 2) - (1 - cy) * ny ^ 2 - 1) := by ring
  rw [hunit] at hc1 hc2
  rw [hc1, hc2]
  linear_combination (((1 - cy) * ρs * g * depth * ny * nz) ^ 2) * hunit

/-- Simultaneous slip-amplification theorem on any dipping fracture normal $n = (0, n_y, n_z)$
with $n_y > 0$, $n_y^2 + n_z^2 = 1$, and $n_z \ne 0$: reducing $y$-compression from
`stress3DStandard` to `stress3DChallenging` simultaneously strictly increases the tangential shear
traction norm and strictly decreases the Coulomb friction resistance `frictionBound`. -/
theorem stress3DChallenging_amplifies_slip_tendency {ρs g depth μ p ny nz : ℝ}
    (hρs : 0 < ρs) (hg : 0 < g) (hdepth : 0 < depth) (hμ : 0 < μ)
    (hny : 0 < ny) (hunit : ny ^ 2 + nz ^ 2 = 1) (hnz : nz ≠ 0) :
    (let n : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, ny, nz]
      let lamStd := (stress3DStandard ρs g depth).toEuclideanLin n + p • n
      let lamChal := (stress3DChallenging ρs g depth).toEuclideanLin n + p • n
      ‖tangentialComp n lamStd‖ < ‖tangentialComp n lamChal‖ ∧
        frictionBound μ (normalComp n lamChal) < frictionBound μ (normalComp n lamStd)) := by
  dsimp only; rw [stress3DStandard_def, stress3DChallenging_def]
  have hstd := diag_traction_normal_and_tangential (cy := 0.6) (ρs := ρs) (g := g)
    (depth := depth) (p := p) hunit
  have hchal := diag_traction_normal_and_tangential (cy := 0.4) (ρs := ρs) (g := g)
    (depth := depth) (p := p) hunit
  have hS : 0 < ρs * g * depth := mul_pos (mul_pos hρs hg) hdepth
  have hprod : 0 < (ρs * g * depth * ny * nz) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hS.ne' hny.ne') hnz)
  refine ⟨?_, ?_⟩
  · by_contra hge; push Not at hge
    have hle_sq := pow_le_pow_left₀ (norm_nonneg _) hge 2
    rw [hstd.2, hchal.2] at hle_sq; nlinarith
  · rw [frictionBound_def, frictionBound_def, hstd.1, hchal.1]
    have hpos3 : 0 < μ * (ρs * g * depth) * ny ^ 2 :=
      mul_pos (mul_pos hμ hS) (sq_pos_of_pos hny)
    linarith

/-- Unit normal $n = (0, 1/\sqrt{2}, 1/\sqrt{2})$ of a $45^\circ$-dipping fracture in
$\mathbb{R}^3$. -/
def fractureNormal45_3D : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2]
theorem fractureNormal45_3D_def :
    fractureNormal45_3D = WithLp.toLp 2 ![0, 1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl

/-- Unit-norm verification `‖fractureNormal45_3D‖ = 1`. -/
theorem norm_fractureNormal45_3D : ‖fractureNormal45_3D‖ = 1 := by
  have hsq : ‖fractureNormal45_3D‖ ^ 2 = 1 := by
    rw [fractureNormal45_3D_def, norm_sq_toLp3, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg fractureNormal45_3D])

/-- Hydrostatic stick versus Phase-2 injection slip versus immediate slip on a $45^\circ$-dipping
fracture in crystalline rock ($\rho^f_{\mathrm{ref}} = 1000$, $\rho^s = 2700$, $\mu = 1/2$). -/
theorem stress3D_hydrostatic_stick_vs_slip_45deg {g depth : ℝ} (hg : 0 < g) (hdepth : 0 < depth) :
    (let n := fractureNormal45_3D; let ρs := crystallineSolidDensity
      let μ := crystallineFrictionCoeff; let p0 := crystallineRefFluidDensity * g * depth
      let lamStd : ℝ → EuclideanSpace ℝ (Fin 3) := fun dp ↦
        (stress3DStandard ρs g depth).toEuclideanLin n + (p0 + dp) • n
      let lamChal := (stress3DChallenging ρs g depth).toEuclideanLin n + p0 • n
      (normalComp n (lamStd 0) < 0 ∧
        ‖tangentialComp n (lamStd 0)‖ < frictionBound μ (normalComp n (lamStd 0)) ∧
        ∀ dp : ℝ, frictionBound μ (normalComp n (lamStd dp)) ≤ ‖tangentialComp n (lamStd dp)‖ →
          80 * g * depth ≤ dp) ∧
      (let pMid := crystallineRefFluidDensity * (9.81 : ℝ) * 2000
        let lamMid : ℕ → EuclideanSpace ℝ (Fin 3) := fun phase ↦
          (stress3DStandard ρs 9.81 2000).toEuclideanLin n +
            wellInjectionPressure pMid 1e6 phase • n
        ‖tangentialComp n (lamMid 0)‖ < frictionBound μ (normalComp n (lamMid 0)) ∧
          normalComp n (lamMid 1) < 0 ∧
          frictionBound μ (normalComp n (lamMid 1)) < ‖tangentialComp n (lamMid 1)‖) ∧
      (normalComp n lamChal < 0 ∧
        frictionBound μ (normalComp n lamChal) < ‖tangentialComp n lamChal‖)) := by
  dsimp only
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hunit : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by linarith
  have hW : 0 < g * depth := mul_pos hg hdepth
  have eval_std : ∀ (gv zv q : ℝ), 0 < gv * zv →
      normalComp fractureNormal45_3D
        ((stress3DStandard crystallineSolidDensity gv zv).toEuclideanLin fractureNormal45_3D +
          q • fractureNormal45_3D) = q - 2160 * (gv * zv) ∧
      ‖tangentialComp fractureNormal45_3D
        ((stress3DStandard crystallineSolidDensity gv zv).toEuclideanLin fractureNormal45_3D +
          q • fractureNormal45_3D)‖ = 540 * (gv * zv) := by
    intro gv zv q hgz; rw [fractureNormal45_3D_def, stress3DStandard_def]
    obtain ⟨hn, ht⟩ := diag_traction_normal_and_tangential (cy := 0.6)
      (ρs := crystallineSolidDensity) (g := gv) (depth := zv) (p := q) hunit
    have htsq : ((1 - 0.6) * crystallineSolidDensity * gv * zv *
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ^ 2 = (540 * (gv * zv)) ^ 2 := by
      rw [show ((1 - 0.6) * crystallineSolidDensity * gv * zv * (1 / Real.sqrt 2) *
          (1 / Real.sqrt 2)) ^ 2 =
          ((0.4 * crystallineSolidDensity * (gv * zv)) * (1 / Real.sqrt 2) ^ 2) ^ 2 by ring,
        hsq2, crystallineSolidDensity_def]; ring
    exact ⟨by rw [hn, hsq2, crystallineSolidDensity_def]; ring,
      by rw [← Real.sqrt_sq (norm_nonneg _), ht, htsq, Real.sqrt_sq (by linarith)]⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hn0, ht0⟩ := eval_std g depth (crystallineRefFluidDensity * g * depth + 0) hW
    refine ⟨by rw [hn0, crystallineRefFluidDensity_def]; linarith, ?_, fun dp hdp ↦ ?_⟩
    · rw [frictionBound_def, hn0, ht0, crystallineRefFluidDensity_def, crystallineFrictionCoeff_def]
      linarith
    · obtain ⟨hndp, htdp⟩ := eval_std g depth (crystallineRefFluidDensity * g * depth + dp) hW
      rw [frictionBound_def, hndp, htdp, crystallineRefFluidDensity_def,
        crystallineFrictionCoeff_def] at hdp; linarith
  · obtain ⟨hn_p0, ht_p0⟩ := eval_std 9.81 2000
      (wellInjectionPressure (crystallineRefFluidDensity * 9.81 * 2000) 1e6 0) (by norm_num)
    obtain ⟨hn_p1, ht_p1⟩ := eval_std 9.81 2000
      (wellInjectionPressure (crystallineRefFluidDensity * 9.81 * 2000) 1e6 1) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [frictionBound_def, hn_p0, ht_p0, wellInjectionPressure_def,
        crystallineRefFluidDensity_def, crystallineFrictionCoeff_def]; norm_num
    · rw [hn_p1, wellInjectionPressure_def, crystallineRefFluidDensity_def]; norm_num
    · rw [frictionBound_def, hn_p1, ht_p1, wellInjectionPressure_def,
        crystallineRefFluidDensity_def, crystallineFrictionCoeff_def]; norm_num
  · rw [fractureNormal45_3D_def, stress3DChallenging_def]
    obtain ⟨hn, ht⟩ := diag_traction_normal_and_tangential (cy := 0.4)
      (ρs := crystallineSolidDensity) (g := g) (depth := depth)
      (p := crystallineRefFluidDensity * g * depth) hunit
    have htsq : ((1 - 0.4) * crystallineSolidDensity * g * depth *
        (1 / Real.sqrt 2) * (1 / Real.sqrt 2)) ^ 2 = (810 * (g * depth)) ^ 2 := by
      rw [show ((1 - 0.4) * crystallineSolidDensity * g * depth * (1 / Real.sqrt 2) *
          (1 / Real.sqrt 2)) ^ 2 =
          ((0.6 * crystallineSolidDensity * (g * depth)) * (1 / Real.sqrt 2) ^ 2) ^ 2 by ring,
        hsq2, crystallineSolidDensity_def]; ring
    have htnorm := congrArg Real.sqrt ht
    rw [Real.sqrt_sq (norm_nonneg _), htsq, Real.sqrt_sq (by linarith)] at htnorm
    rw [frictionBound_def, hn, htnorm, hsq2, crystallineRefFluidDensity_def,
      crystallineSolidDensity_def, crystallineFrictionCoeff_def]; exact ⟨by linarith, by linarith⟩

/-! #### Coupled 2D and 3D Active-Sliding Poroelastic-Contact Realizations -/

private def orthonormalStrainMatrix {D : ℕ} (n τ : EuclideanSpace ℝ (Fin D))
    (an aτ : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i m ↦ an * (n i * n m - τ i * τ m) + aτ * (τ i * n m + n i * τ m)

private lemma isSymm_orthonormalStrainMatrix {D : ℕ} (n τ : EuclideanSpace ℝ (Fin D))
    (an aτ : ℝ) : (orthonormalStrainMatrix n τ an aτ).IsSymm := by
  ext i m; simp only [Matrix.transpose_apply, orthonormalStrainMatrix, Matrix.of_apply]; ring

private lemma sum_sq_eq_one_of_norm {D : ℕ} {v : EuclideanSpace ℝ (Fin D)} (hv : ‖v‖ = 1) :
    ∑ i : Fin D, v i * v i = 1 := by
  have h := real_inner_self_eq_norm_sq v
  rwa [hv, one_pow, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
private lemma sum_mul_eq_zero_of_inner {D : ℕ} {τ n : EuclideanSpace ℝ (Fin D)}
    (horth : ⟪τ, n⟫_ℝ = 0) : ∑ i : Fin D, τ i * n i = 0 := by
  have h := horth
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h
  simpa [mul_comm] using h

private lemma trace_orthonormalStrainMatrix {D : ℕ} {n τ : EuclideanSpace ℝ (Fin D)}
    (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪τ, n⟫_ℝ = 0) (an aτ : ℝ) :
    (orthonormalStrainMatrix n τ an aτ).trace = 0 := by
  rw [Matrix.trace]
  have hsum : (∑ i : Fin D, (orthonormalStrainMatrix n τ an aτ).diag i) =
      an * ((∑ i : Fin D, n i * n i) - ∑ i : Fin D, τ i * τ i) +
        (2 * aτ) * ∑ i : Fin D, τ i * n i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.diag_apply, orthonormalStrainMatrix, Matrix.of_apply]; ring
  rw [hsum, sum_sq_eq_one_of_norm hn, sum_sq_eq_one_of_norm hτ, sum_mul_eq_zero_of_inner horth]
  ring

private lemma orthonormalStrainMatrix_mul_normal {D : ℕ} {n τ : EuclideanSpace ℝ (Fin D)}
    (hn : ‖n‖ = 1) (horth : ⟪τ, n⟫_ℝ = 0) (an aτ : ℝ) :
    (orthonormalStrainMatrix n τ an aτ).toEuclideanLin n = an • n + aτ • τ := by
  ext i; change ((orthonormalStrainMatrix n τ an aτ).mulVec n.ofLp) i = an * n i + aτ * τ i
  rw [Matrix.mulVec, dotProduct]
  have hsplit : (∑ m : Fin D, orthonormalStrainMatrix n τ an aτ i m * n m) =
      (an * n i) * (∑ m : Fin D, n m * n m) - (an * τ i) * (∑ m : Fin D, τ m * n m) +
        (aτ * τ i) * (∑ m : Fin D, n m * n m) + (aτ * n i) * (∑ m : Fin D, τ m * n m) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      simp only [orthonormalStrainMatrix, Matrix.of_apply]; ring
  rw [hsplit, sum_sq_eq_one_of_norm hn, sum_mul_eq_zero_of_inner horth]; ring

private lemma poroelasticStressTensor_orthonormalStrainMatrix_normal {D : ℕ}
    {n τ : EuclideanSpace ℝ (Fin D)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪τ, n⟫_ℝ = 0)
    {G : ℝ} (hG : 0 < G) (lam α p0 lamN b : ℝ) :
    (poroelasticStressTensor G lam α
      (orthonormalStrainMatrix n τ ((lamN - (1 - α) * p0) / (2 * G)) (b / (2 * G)))
      p0).toEuclideanLin n = (lamN - p0) • n + b • τ := by
  set an := (lamN - (1 - α) * p0) / (2 * G); set aτ := b / (2 * G)
  set A := orthonormalStrainMatrix n τ an aτ
  have hσ : poroelasticStressTensor G lam α A p0 = (2 * G) • A - (α * p0) • 1 := by
    rw [poroelasticStressTensor_def, isSymm_orthonormalStrainMatrix n τ an aτ,
      trace_orthonormalStrainMatrix hn hτ horth an aτ, mul_zero, zero_smul, add_zero]
    ext i m; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hone : ((α * p0) • (1 : Matrix (Fin D) (Fin D) ℝ)).toEuclideanLin n = (α * p0) • n := by
    ext i; change (((α * p0) • (1 : Matrix (Fin D) (Fin D) ℝ)).mulVec n.ofLp) i = ((α * p0) • n) i
    simp [Matrix.smul_mulVec]
  rw [hσ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    orthonormalStrainMatrix_mul_normal hn horth an aτ, hone, smul_add, smul_smul, smul_smul]
  have h1 : 2 * G * an = lamN - (1 - α) * p0 := by dsimp [an]; field_simp [hG.ne']
  have h2 : 2 * G * aτ = b := by dsimp [aτ]; field_simp [hG.ne']
  rw [h1, h2]; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma gradMatrix_affine {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (c0 x : EuclideanSpace ℝ (Fin D)) :
    PaperLib.Analysis.PDE.gradMatrix (fun y ↦ A.toEuclideanLin y + c0) x = A := by
  ext i m; rw [PaperLib.Analysis.PDE.gradMatrix_apply]
  have hdiff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin D) ↦ (A.toEuclideanLin y) i) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap).differentiableAt
  change PaperLib.Analysis.PDE.partialDeriv m (fun y ↦ (A.toEuclideanLin y) i + c0 i) x = A i m
  rw [PaperLib.Analysis.PDE.partialDeriv_add m hdiff (differentiableAt_const _),
    PaperLib.Analysis.PDE.partialDeriv_const, add_zero, ← PaperLib.Analysis.PDE.gradMatrix_apply,
    PaperLib.Analysis.PDE.gradMatrix_toEuclideanLin]
private lemma divMatrix_const {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : PaperLib.Analysis.PDE.divMatrix (fun _ ↦ M) x = 0 := by
  ext i; rw [PaperLib.Analysis.PDE.divMatrix_apply]
  simp [PaperLib.Analysis.PDE.partialDeriv_const]
private lemma spatialGrad_const {D : ℕ} (p0 : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    PaperLib.Analysis.PDE.spatialGrad (fun _ ↦ p0) x = 0 := by
  ext i; rw [PaperLib.Analysis.PDE.spatialGrad_apply, PaperLib.Analysis.PDE.partialDeriv_const]
  rfl
private lemma spatialDiv_const_vec {d : ℕ} (v0 : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : PaperLib.Analysis.PDE.spatialDiv (fun _ ↦ v0) x = 0 := by
  rw [PaperLib.Analysis.PDE.spatialDiv_apply]; simp [PaperLib.Analysis.PDE.partialDeriv_const]
private lemma darcyFluxField_const_zero {d : ℕ} (η p0 ρ0 : ℝ) (K : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    darcyFluxField η (fun _ ↦ K) (fun _ ↦ p0) (fun _ ↦ ρ0) 0 z = 0 := by
  rw [darcyFluxField_def, spatialGrad_const, smul_zero, sub_self, map_zero, smul_zero]

/-- Coupled discrete cell state space pairing bulk/interface jump-pressure state $([[\bm{u}]], p_l)$
with contact traction $(\lambda_n, \bm{\lambda}_\tau)$. -/
abbrev CoupledCellState (D : ℕ) : Type :=
  WithLp 2 ((EuclideanSpace ℝ (Fin D) × ℝ) × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin D)))

/-- Bulk/interface equilibrium residual pairing matrix–fracture force balance with fracture–matrix
averaged Darcy flux. -/
def coupledBulkResidual {D : ℕ} (η ARef aRef p0 ρRef : ℝ)
    (n : EuclideanSpace ℝ (Fin D)) (σ0 : Matrix (Fin D) (Fin D) ℝ)
    (r : EuclideanSpace ℝ (Fin D) × ℝ) (lam : ℝ × EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) × ℝ :=
  ((lam.1 • n + lam.2) - r.2 • n - σ0.toEuclideanLin n,
    interfaceDarcyFlux η (interfacePermeability (fractureHydAperture ARef (normalComp n r.1)))
      (cutoffVolAperture aRef (normalComp n r.1)) r.2 p0 ρRef 0 n)
theorem coupledBulkResidual_def {D : ℕ} (η ARef aRef p0 ρRef : ℝ)
    (n : EuclideanSpace ℝ (Fin D)) (σ0 : Matrix (Fin D) (Fin D) ℝ)
    (r : EuclideanSpace ℝ (Fin D) × ℝ) (lam : ℝ × EuclideanSpace ℝ (Fin D)) :
    coupledBulkResidual η ARef aRef p0 ρRef n σ0 r lam =
      ((lam.1 • n + lam.2) - r.2 • n - σ0.toEuclideanLin n,
        interfaceDarcyFlux η (interfacePermeability (fractureHydAperture ARef (normalComp n r.1)))
          (cutoffVolAperture aRef (normalComp n r.1)) r.2 p0 ρRef 0 n) := rfl

/-- Full coupled cell residual map assembling `coupledBulkResidual`, `normalComplFun`, and
`tangentialComplFun` via `fullSystemResidual`. -/
def coupledCellFullResidual {D : ℕ} (η ARef aRef p0 ρRef ψ μ c : ℝ)
    (n : EuclideanSpace ℝ (Fin D)) (σ0 : Matrix (Fin D) (Fin D) ℝ) (x : CoupledCellState D) :
    (EuclideanSpace ℝ (Fin D) × ℝ) × ℝ × EuclideanSpace ℝ (Fin D) :=
  fullSystemResidual
    (fun y : CoupledCellState D ↦ coupledBulkResidual η ARef aRef p0 ρRef n σ0
      (WithLp.ofLp y).1 (WithLp.ofLp (WithLp.ofLp y).2))
    (fun y ↦ normalComp n (WithLp.ofLp y).1.1)
    (fun y ↦ shearDilationGap ψ (tangentialComp n (WithLp.ofLp y).1.1))
    (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).1) (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).2)
    (fun y ↦ tangentialSlipIncrement (tangentialComp n (WithLp.ofLp y).1.1) 0) μ c x
theorem coupledCellFullResidual_def {D : ℕ} (η ARef aRef p0 ρRef ψ μ c : ℝ)
    (n : EuclideanSpace ℝ (Fin D)) (σ0 : Matrix (Fin D) (Fin D) ℝ) (x : CoupledCellState D) :
    coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0 x =
      fullSystemResidual
        (fun y : CoupledCellState D ↦ coupledBulkResidual η ARef aRef p0 ρRef n σ0
          (WithLp.ofLp y).1 (WithLp.ofLp (WithLp.ofLp y).2))
        (fun y ↦ normalComp n (WithLp.ofLp y).1.1)
        (fun y ↦ shearDilationGap ψ (tangentialComp n (WithLp.ofLp y).1.1))
        (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).1) (fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).2)
        (fun y ↦ tangentialSlipIncrement (tangentialComp n (WithLp.ofLp y).1.1) 0) μ c x := rfl

private lemma differentiableAt_coupledCellFullResidual {D : ℕ}
    {η ARef aRef p0 ρRef ψ μ c dn slip lamN : ℝ} {n τ : EuclideanSpace ℝ (Fin D)}
    {σ0 : Matrix (Fin D) (Fin D) ℝ} (hτ : ‖τ‖ = 1) (haRef : 0 < aRef) (hdn : 0 < dn)
    (hslip : 0 < slip) (hlamN : lamN < 0) (hμ : 0 < μ) (hc : 0 < c)
    (hn_u : normalComp n (dn • n + slip • τ) = dn)
    (htau_u : tangentialComp n (dn • n + slip • τ) = slip • τ)
    (hgap : shearDilationGap ψ (slip • τ) = dn) :
    DifferentiableAt ℝ (coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0)
      (WithLp.toLp 2 ((dn • n + slip • τ, p0),
        WithLp.toLp 2 (lamN, frictionBound μ lamN • τ))) := by
  set xStar : CoupledCellState D :=
    WithLp.toLp 2 ((dn • n + slip • τ, p0), WithLp.toLp 2 (lamN, frictionBound μ lamN • τ))
  let topEq := (WithLp.linearEquiv 2 ℝ
    ((EuclideanSpace ℝ (Fin D) × ℝ) × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin D)))
    ).toContinuousLinearMap
  let botEq := (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin D))).toContinuousLinearMap
  let fstTop := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin D) × ℝ) _).comp topEq
  let sndTop := botEq.comp ((ContinuousLinearMap.snd ℝ _ (WithLp 2 _)).comp topEq)
  let projU := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin D)) ℝ).comp fstTop
  let projP := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin D)) ℝ).comp fstTop
  let projLamN := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin D))).comp sndTop
  let projLamTau := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin D))).comp sndTop
  let dnFun : CoupledCellState D → ℝ := fun y ↦ normalCompCLM n (projU y)
  let tauFun := fun y : CoupledCellState D ↦ tangentialCompCLM n (projU y)
  let trialN := fun y : CoupledCellState D ↦ -projLamN y - c * (dnFun y - Real.tan ψ * ‖tauFun y‖)
  let bFun : CoupledCellState D → ℝ := fun y ↦ -μ * projLamN y
  let trialTau := fun y : CoupledCellState D ↦ projLamTau y + c • tauFun y
  let FSmooth : CoupledCellState D →
      (EuclideanSpace ℝ (Fin D) × ℝ) × ℝ × EuclideanSpace ℝ (Fin D) := fun y ↦
    (((projLamN y • n + projLamTau y) - projP y • n - σ0.toEuclideanLin n,
      -(((ARef + dnFun y) ^ 2 / 12) / η) * ((2 * (aRef + dnFun y)⁻¹) * (projP y - p0) - 0)),
      projLamN y + trialN y, bFun y • trialTau y - ‖trialTau y‖ • projLamTau y)
  have hcont_dn : Continuous dnFun := (normalCompCLM n).continuous.comp projU.continuous
  have hcont_tau : Continuous tauFun := (tangentialCompCLM n).continuous.comp projU.continuous
  have hcont_trialN : Continuous trialN := projLamN.continuous.neg.sub
    (continuous_const.mul (hcont_dn.sub (continuous_const.mul hcont_tau.norm)))
  have hcont_b : Continuous bFun := continuous_const.mul projLamN.continuous
  have hcont_trialTau : Continuous trialTau := projLamTau.continuous.add (hcont_tau.const_smul c)
  have hdn_at : dnFun xStar = dn := hn_u
  have htau_at : tauFun xStar = slip • τ := htau_u
  have hb_pos : 0 < frictionBound μ lamN := frictionBound_pos hμ hlamN
  have htrial_norm : ‖frictionBound μ lamN • τ + c • (slip • τ)‖ =
      frictionBound μ lamN + c * slip := by
    rw [smul_smul, ← add_smul, norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htrialN_at : 0 < trialN xStar := by
    change 0 < -lamN - c * (dnFun xStar - Real.tan ψ * ‖tauFun xStar‖)
    rw [hdn_at, htau_at, ← shearDilationGap_def, hgap]; linarith
  have hb_at : 0 < bFun xStar := by change 0 < -μ * lamN; rwa [← frictionBound_def]
  have htrialTau_gt : bFun xStar < ‖trialTau xStar‖ := by
    change -μ * lamN < ‖frictionBound μ lamN • τ + c • tauFun xStar‖
    rw [htau_at, htrial_norm, ← frictionBound_def]; nlinarith
  have hev_eq : coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0 =ᶠ[𝓝 xStar] FSmooth := by
    filter_upwards [hcont_dn.continuousAt.eventually (Ioi_mem_nhds (hdn_at.symm ▸ hdn)),
      hcont_trialN.continuousAt.eventually (Ioi_mem_nhds htrialN_at),
      hcont_b.continuousAt.eventually (Ioi_mem_nhds hb_at),
      hcont_b.continuousAt.eventually_lt hcont_trialTau.norm.continuousAt htrialTau_gt]
      with y hydn hytN hyb hytTau
    have hydn' : 0 ≤ normalComp n (WithLp.ofLp y).1.1 := hydn.le
    rw [coupledCellFullResidual_def, fullSystemResidual_def, coupledBulkResidual_def,
      interfaceDarcyFlux_def, interfacePermeability_def, fractureHydAperture_def,
      cutoffVolAperture_eq_add_max_zero, max_eq_right hydn', div_eq_mul_inv (2 : ℝ),
      inner_zero_left, mul_zero, normalComplFun_def, shearDilationGap_def,
      tangentialSlipIncrement_zero_right]
    have hbnz : frictionBound μ (WithLp.ofLp (WithLp.ofLp y).2).1 ≠ 0 := by
      rw [frictionBound_def]; exact hyb.ne'
    rw [tangentialComplFun_of_frictionBound_ne_zero hbnz]
    have hm1 : max 0 (-(WithLp.ofLp (WithLp.ofLp y).2).1 - c * (normalComp n (WithLp.ofLp y).1.1 -
        Real.tan ψ * ‖tangentialComp n (WithLp.ofLp y).1.1‖)) = trialN y := max_eq_right hytN.le
    have hm2 : max (frictionBound μ (WithLp.ofLp (WithLp.ofLp y).2).1)
        ‖(WithLp.ofLp (WithLp.ofLp y).2).2 + c • tangentialComp n (WithLp.ofLp y).1.1‖ =
        ‖trialTau y‖ := by rw [frictionBound_def]; exact max_eq_right hytTau.le
    rw [hm1, hm2, frictionBound_def]; rfl
  have hdiff_dn : DifferentiableAt ℝ dnFun xStar :=
    (normalCompCLM n).differentiableAt.comp xStar projU.differentiableAt
  have hdiff_tau : DifferentiableAt ℝ tauFun xStar :=
    (tangentialCompCLM n).differentiableAt.comp xStar projU.differentiableAt
  have htau_ne : tauFun xStar ≠ 0 := by
    rw [htau_at]; exact norm_ne_zero_iff.mp
      (by rw [norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos hslip]; exact hslip.ne')
  have hdiff_trialN : DifferentiableAt ℝ trialN xStar := projLamN.differentiableAt.neg.sub
    ((hdiff_dn.sub ((hdiff_tau.norm ℝ htau_ne).const_mul (Real.tan ψ))).const_mul c)
  have hdiff_b : DifferentiableAt ℝ bFun xStar := projLamN.differentiableAt.const_mul (-μ)
  have hdiff_trialTau : DifferentiableAt ℝ trialTau xStar :=
    projLamTau.differentiableAt.add (hdiff_tau.const_smul c)
  have htrialTau_ne : trialTau xStar ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at htrialTau_gt; linarith
  have hdenom_ne : aRef + dnFun xStar ≠ 0 := by rw [hdn_at]; linarith
  have hdiff_F11 : DifferentiableAt ℝ
      (fun y ↦ (projLamN y • n + projLamTau y) - projP y • n - σ0.toEuclideanLin n) xStar :=
    (((projLamN.differentiableAt.smul_const n).add projLamTau.differentiableAt).sub
      (projP.differentiableAt.smul_const n)).sub_const _
  have hdiff_perm : DifferentiableAt ℝ (fun y ↦ -(((ARef + dnFun y) ^ 2 / 12) / η)) xStar := by
    simp_rw [div_eq_mul_inv]
    exact ((((hdiff_dn.const_add ARef).pow 2).mul_const (12 : ℝ)⁻¹).mul_const η⁻¹).neg
  have hdiff_F12 : DifferentiableAt ℝ
      (fun y ↦ -(((ARef + dnFun y) ^ 2 / 12) / η) *
        ((2 * (aRef + dnFun y)⁻¹) * (projP y - p0) - 0)) xStar :=
    hdiff_perm.mul (((((hdiff_dn.const_add aRef).inv hdenom_ne).const_mul 2).mul
      (projP.differentiableAt.sub_const p0)).sub_const 0)
  exact hev_eq.differentiableAt_iff.mpr ((hdiff_F11.prodMk hdiff_F12).prodMk
    ((projLamN.differentiableAt.add hdiff_trialN).prodMk
      ((hdiff_b.smul hdiff_trialTau).sub
        ((hdiff_trialTau.norm ℝ htrialTau_ne).smul projLamTau.differentiableAt))))

private lemma coupledPoroelasticContactRealization_of_orthonormal {D : ℕ}
    {n τ : EuclideanSpace ℝ (Fin D)} (hn : ‖n‖ = 1) (hτ : ‖τ‖ = 1) (horth : ⟪τ, n⟫_ℝ = 0)
    {c tol1 tol2 : ℝ} (hc : 0 < c) (htol1 : 0 < tol1) (htol2 : 0 < tol2) :
    ∃ (u_j u_k : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
      (pField : EuclideanSpace ℝ (Fin D) → ℝ) (σ0 : Matrix (Fin D) (Fin D) ℝ)
      (rStar : EuclideanSpace ℝ (Fin D) × ℝ) (lamStar : ℝ × EuclideanSpace ℝ (Fin D)),
      (let GMod := crystallineShearModulus; let lamMod := crystallineLameParam
        let α := crystallineBiotCoeff; let μ := crystallineFrictionCoeff
        let kPerm := crystallineMatrixPerm; let φRef := crystallineRefPorosity
        let γ := crystallineFluidCompressibility; let ρRef := crystallineRefFluidDensity
        let ρs := crystallineSolidDensity; let η := crystallineFluidViscosity
        let aRef := crystallineRefVolAperture; let ARef := crystallineRefHydAperture
        let ψ := crystallineDilationAngle; let p0 := crystallineRefPressure
        let ρ0 := fluidDensity ρRef γ p0 p0
        let xStar : CoupledCellState D := WithLp.toLp 2 (rStar, WithLp.toLp 2 lamStar)
        let F := coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0
        let dn := normalDispJump n (u_k 0) (u_j 0)
        let uJumpTau := tangentialDispJump n (u_k 0) (u_j 0)
        ‖n‖ = 1 ∧ uJumpTau ≠ 0 ∧ 0 < dn ∧ dn = shearDilationGap ψ uJumpTau ∧
          lamStar.1 < 0 ∧ ‖lamStar.2‖ = -μ * lamStar.1 ∧ 0 < ‖lamStar.2‖ ∧
          (∀ x, momentumBalanceResidual (poroelasticStressField GMod lamMod α u_j pField)
            (fun z ↦ poroelasticBodyForce (matrixPorosity φRef α lamMod GMod p0 u_j pField z)
              (fluidDensity ρRef γ p0 (pField z)) ρs 0) x = 0) ∧
          (∀ t x, fluidMassBalanceResidual (∅ : Finset Unit) (fun _ _ ↦ specificVolume D D 1)
            (fun _ z ↦ fluidDensity ρRef γ p0 (pField z))
            (fun _ z ↦ matrixPorosity φRef α lamMod GMod p0 u_j pField z) (fun _ _ ↦ 0)
            (fun _ z ↦ darcyFluxField η (fun _ ↦ matrixPermeability D kPerm) pField
              (fun w ↦ fluidDensity ρRef γ p0 (pField w)) 0 z) (fun _ _ ↦ 0) t x = 0) ∧
          (∀ t (y : EuclideanSpace ℝ (Fin (D - 1))),
            fluidMassBalanceResidual (∅ : Finset Unit)
              (fun _ _ ↦ specificVolume D (D - 1) (fractureVolAperture aRef dn))
              (fun _ _ ↦ ρ0) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
              (fun _ z ↦ darcyFluxField η
                (fun _ ↦ fracturePermeability (D - 1) (fractureHydAperture ARef dn))
                (fun _ ↦ p0) (fun _ ↦ ρ0) 0 z) (fun _ _ ↦ 0) t y = 0) ∧
          (∀ x, IsInterfaceForceBalanced (lamStar.1 • n + lamStar.2) (lamStar.1 • n + lamStar.2)
            p0 p0 n n n (-n) (poroelasticStressField GMod lamMod α u_j pField x)
            (poroelasticStressField GMod lamMod α u_k pField x)) ∧
          IsInternalFluxContinuous (specificVolume D D 1) ρ0 0 n
            (interfaceDarcyFlux η (interfacePermeability (fractureHydAperture ARef dn))
              (fractureVolAperture aRef dn) p0 p0 ρ0 0 n) ∧
          IsNonpenetrating dn (shearDilationGap ψ uJumpTau) lamStar.1 ∧
          IsCoulombFriction μ lamStar.1 lamStar.2 (tangentialSlipIncrement uJumpTau 0) ∧
          F xStar = 0 ∧
          IsIRMStep (coupledBulkResidual η ARef aRef p0 ρRef n σ0)
            (fun r ↦ normalComp n r.1) (fun r ↦ shearDilationGap ψ (tangentialComp n r.1))
            (fun r ↦ tangentialSlipIncrement (tangentialComp n r.1) 0) μ c
            lamStar (rStar, lamStar) ∧
          IsGNMStep F xStar xStar ∧ IsGNMRMStep F μ tol1 tol2 xStar xStar) := by
  have hp := crystallineRock_physical_bounds; have hψ := crystallineDilationAngle_bounds
  have hG : 0 < crystallineShearModulus := hp.2.2.2.2.2.1
  have hμ : 0 < crystallineFrictionCoeff := hp.2.2.2.1
  have haRef : 0 < crystallineRefVolAperture := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  set lamN : ℝ := -1e7; set slip : ℝ := 1e-3
  have hlamN : lamN < 0 := by norm_num [lamN]
  have hslip : 0 < slip := by norm_num [slip]
  set b := frictionBound crystallineFrictionCoeff lamN
  set uJumpTau := slip • τ; set dn := shearDilationGap crystallineDilationAngle uJumpTau
  set uJump := dn • n + uJumpTau; set lamTau := b • τ
  set A := orthonormalStrainMatrix n τ
    ((lamN - (1 - crystallineBiotCoeff) * crystallineRefPressure) / (2 * crystallineShearModulus))
    (b / (2 * crystallineShearModulus))
  set σ0 := poroelasticStressTensor crystallineShearModulus crystallineLameParam
    crystallineBiotCoeff A crystallineRefPressure
  have hb_pos : 0 < b := frictionBound_pos hμ hlamN
  have hnorm_u : ‖uJumpTau‖ = slip := by
    rw [norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos hslip]
  have hu_ne : uJumpTau ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hdn_pos : 0 < dn := shearDilationGap_pos hψ.1 hψ.2 hu_ne
  have hnorm_lt : ‖lamTau‖ = -crystallineFrictionCoeff * lamN := by
    rw [norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos hb_pos,
      show b = frictionBound crystallineFrictionCoeff lamN from rfl, frictionBound_def]
  have horth_u : ⟪uJumpTau, n⟫_ℝ = 0 := by rw [real_inner_smul_left, horth, mul_zero]
  have hn_u : normalComp n uJump = dn := by
    rw [normalComp_add, normalComp_smul, normalComp_self hn, mul_one, normalComp_def, horth_u,
      add_zero]
  have htau_u : tangentialComp n uJump = uJumpTau := by
    rw [tangentialComp_add, tangentialComp_smul, tangentialComp_self_of_norm_eq_one hn, smul_zero,
      zero_add, tangentialComp_eq_self_of_inner_eq_zero horth_u]
  have hj0 : displacementJump (A.toEuclideanLin 0 + uJump) (A.toEuclideanLin 0) = uJump := by
    rw [displacementJump_def]; abel
  have hndisp : normalDispJump n (A.toEuclideanLin 0 + uJump) (A.toEuclideanLin 0) = dn := by
    rw [normalDispJump_def, hj0, hn_u]
  have htdisp :
      tangentialDispJump n (A.toEuclideanLin 0 + uJump) (A.toEuclideanLin 0) = uJumpTau := by
    rw [tangentialDispJump_def, hj0, htau_u]
  have hσ_j : ∀ x, poroelasticStressField crystallineShearModulus crystallineLameParam
      crystallineBiotCoeff (fun y ↦ A.toEuclideanLin y) (fun _ ↦ crystallineRefPressure) x = σ0 :=
    fun _ ↦ by rw [poroelasticStressField_def, PaperLib.Analysis.PDE.gradMatrix_toEuclideanLin]
  have hσ_k : ∀ x, poroelasticStressField crystallineShearModulus crystallineLameParam
      crystallineBiotCoeff (fun y ↦ A.toEuclideanLin y + uJump)
      (fun _ ↦ crystallineRefPressure) x = σ0 :=
    fun _ ↦ by rw [poroelasticStressField_def, gradMatrix_affine]
  have hσ0n : σ0.toEuclideanLin n = (lamN - crystallineRefPressure) • n + lamTau :=
    poroelasticStressTensor_orthonormalStrainMatrix_normal hn hτ horth hG crystallineLameParam
      crystallineBiotCoeff crystallineRefPressure lamN b
  have hG_star : coupledBulkResidual crystallineFluidViscosity crystallineRefHydAperture
      crystallineRefVolAperture crystallineRefPressure crystallineRefFluidDensity n σ0
      (uJump, crystallineRefPressure) (lamN, lamTau) = 0 := by
    rw [coupledBulkResidual_def]; refine Prod.ext ?_ ?_
    · dsimp; rw [hσ0n]; ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
    · dsimp; rw [hn_u, interfaceDarcyFlux_def, inner_zero_left]; ring
  have htrial_norm : ‖lamTau + c • uJumpTau‖ = b + c * slip := by
    have hsum : lamTau + c • uJumpTau = (b + c * slip) • τ := by
      dsimp [lamTau, uJumpTau]; rw [smul_smul, ← add_smul]
    rw [hsum, norm_smul, hτ, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  set xStar : CoupledCellState D :=
    WithLp.toLp 2 ((uJump, crystallineRefPressure), WithLp.toLp 2 (lamN, lamTau))
  have hF_star : coupledCellFullResidual crystallineFluidViscosity crystallineRefHydAperture
      crystallineRefVolAperture crystallineRefPressure crystallineRefFluidDensity
      crystallineDilationAngle crystallineFrictionCoeff c n σ0 xStar = 0 := by
    rw [coupledCellFullResidual_def, fullSystemResidual_eq_zero_iff]; refine ⟨hG_star, ?_, ?_⟩
    · dsimp [xStar]; rw [hn_u, htau_u, normalComplFun_def]
      have harg : -lamN - c * (dn - shearDilationGap crystallineDilationAngle uJumpTau) = -lamN :=
        by dsimp [dn]; ring
      rw [harg, max_eq_right (by linarith)]; ring
    · dsimp [xStar]; rw [htau_u, tangentialSlipIncrement_zero_right,
        tangentialComplFun_of_frictionBound_ne_zero hb_pos.ne', htrial_norm,
        max_eq_right (by dsimp [b]; nlinarith)]
      ext i; simp only [lamTau, uJumpTau, b, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply]; ring
  have hdiff_F := differentiableAt_coupledCellFullResidual (η := crystallineFluidViscosity)
    (ARef := crystallineRefHydAperture) (p0 := crystallineRefPressure)
    (ρRef := crystallineRefFluidDensity) (σ0 := σ0) hτ haRef hdn_pos hslip hlamN hμ hc hn_u htau_u
    rfl
  have hgnm : IsGNMStep _ xStar xStar :=
    IsGNMStep.of_root hF_star ⟨_, VariationalAnalysis.fderiv_mem_clarkeJacobian hdiff_F⟩
  refine ⟨fun y ↦ A.toEuclideanLin y, fun y ↦ A.toEuclideanLin y + uJump,
    fun _ ↦ crystallineRefPressure, σ0, (uJump, crystallineRefPressure), (lamN, lamTau), ?_⟩
  dsimp only
  refine ⟨hn, ?_, ?_, ?_, hlamN, hnorm_lt, by rw [hnorm_lt, ← frictionBound_def]; exact hb_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hF_star, ?_, hgnm, ?_⟩
  · rwa [htdisp]
  · rwa [hndisp]
  · rw [hndisp, htdisp]
  · intro x
    rw [momentumBalanceResidual_def, show poroelasticStressField _ _ _ _ _ = fun _ ↦ σ0 from
      funext hσ_j, divMatrix_const, poroelasticBodyForce_zero_gravity, neg_zero, sub_zero]
  · intro t x; rw [fluidMassBalanceResidual_empty, deriv_const]
    simp_rw [darcyFluxField_const_zero, smul_zero]; rw [spatialDiv_const_vec]; ring
  · intro t y; rw [fluidMassBalanceResidual_empty, deriv_const]
    simp_rw [darcyFluxField_const_zero, smul_zero]; rw [spatialDiv_const_vec]; ring
  · intro x; rw [isInterfaceForceBalanced_iff, hσ_j x, hσ_k x, map_neg, neg_neg, hσ0n]
    have hlhs : lamN • n + lamTau - crystallineRefPressure • n =
        (lamN - crystallineRefPressure) • n + lamTau := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    exact ⟨hlhs, hlhs⟩
  · rw [isInternalFluxContinuous_iff, interfaceDarcyFlux_def, inner_zero_left]; ring
  · rw [hndisp, htdisp, isNonpenetrating_iff]
    exact ⟨by dsimp [dn]; linarith, hlamN.le, by dsimp [dn]; ring⟩
  · rw [htdisp, isCoulombFriction_iff, tangentialSlipIncrement_zero_right]
    refine ⟨fun h0 ↦ absurd h0 hlamN.ne, fun _ ↦ ⟨hnorm_lt.le, fun hlt ↦ absurd hnorm_lt hlt.ne,
      fun _ ↦ ⟨slip / b, div_nonneg hslip.le hb_pos.le, ?_⟩⟩⟩
    dsimp [uJumpTau, lamTau]; rw [smul_smul, div_mul_cancel₀ slip hb_pos.ne']
  · rw [isIRMStep_iff]; refine ⟨hG_star, ?_⟩; dsimp
    rw [hn_u, htau_u, tangentialSlipIncrement_zero_right,
      show shearDilationGap crystallineDilationAngle uJumpTau = dn from rfl,
      trialNormalTraction_eq_gap, trialTangentialTraction_def, contactReturnMap_def,
      normalReturnMap_of_nonpos hlamN.le]
    ext
    · rfl
    · dsimp
      have hgt : frictionBound crystallineFrictionCoeff lamN < ‖lamTau + c • uJumpTau‖ := by
        rw [htrial_norm]; dsimp [b]; nlinarith
      rw [tangentialReturnMap_of_lt_norm hgt, htrial_norm]
      have hsum : lamTau + c • uJumpTau = (b + c * slip) • τ := by
        dsimp [lamTau, uJumpTau]; rw [smul_smul, ← add_smul]
      rw [hsum, smul_smul, show frictionBound crystallineFrictionCoeff lamN = b from rfl,
        div_mul_cancel₀ b (by positivity)]
  · rw [isGNMRMStep_iff]; refine ⟨xStar, hgnm, Or.inl ⟨?_, rfl⟩⟩
    rw [isSolverConvergedAt_iff, sub_self, norm_zero, hF_star, norm_zero]; exact ⟨htol1, htol2⟩

/-- Unit normal $n = (1/\sqrt{2}, 1/\sqrt{2})$ of a $45^\circ$-inclined fracture in $\mathbb{R}^2$.
-/
def fractureNormal45_2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
theorem fractureNormal45_2D_def :
    fractureNormal45_2D = WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2] := rfl
/-- Unit tangent $\tau = (1/\sqrt{2}, -1/\sqrt{2})$ along a $45^\circ$-inclined fracture in
$\mathbb{R}^2$. -/
def fractureTangent45_2D : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
theorem fractureTangent45_2D_def :
    fractureTangent45_2D = WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := rfl
/-- Unit tangent $\tau = (0, 1/\sqrt{2}, -1/\sqrt{2})$ along a $45^\circ$-dipping fracture in
$\mathbb{R}^3$. -/
def fractureTangent45_3D : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
theorem fractureTangent45_3D_def :
    fractureTangent45_3D = WithLp.toLp 2 ![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := rfl

/-- Non-degenerate 2D coupled poroelastic-contact realization on `EuclideanSpace ℝ (Fin 2)` with
crystalline geothermal rock constants and an inclined $45^\circ$ fracture. -/
theorem coupledPoroelasticContactRealization_2D {c tol1 tol2 : ℝ}
    (hc : 0 < c) (htol1 : 0 < tol1) (htol2 : 0 < tol2) :
    ∃ (u_j u_k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (pField : EuclideanSpace ℝ (Fin 2) → ℝ) (σ0 : Matrix (Fin 2) (Fin 2) ℝ)
      (rStar : EuclideanSpace ℝ (Fin 2) × ℝ) (lamStar : ℝ × EuclideanSpace ℝ (Fin 2)),
      (let GMod := crystallineShearModulus; let lamMod := crystallineLameParam
        let α := crystallineBiotCoeff; let μ := crystallineFrictionCoeff
        let kPerm := crystallineMatrixPerm; let φRef := crystallineRefPorosity
        let γ := crystallineFluidCompressibility; let ρRef := crystallineRefFluidDensity
        let ρs := crystallineSolidDensity; let η := crystallineFluidViscosity
        let aRef := crystallineRefVolAperture; let ARef := crystallineRefHydAperture
        let ψ := crystallineDilationAngle; let p0 := crystallineRefPressure
        let ρ0 := fluidDensity ρRef γ p0 p0; let n := fractureNormal45_2D
        let xStar : CoupledCellState 2 := WithLp.toLp 2 (rStar, WithLp.toLp 2 lamStar)
        let F := coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0
        let dn := normalDispJump n (u_k 0) (u_j 0)
        let uJumpTau := tangentialDispJump n (u_k 0) (u_j 0)
        ‖n‖ = 1 ∧ uJumpTau ≠ 0 ∧ 0 < dn ∧ dn = shearDilationGap ψ uJumpTau ∧
          lamStar.1 < 0 ∧ ‖lamStar.2‖ = -μ * lamStar.1 ∧ 0 < ‖lamStar.2‖ ∧
          (∀ x, momentumBalanceResidual (poroelasticStressField GMod lamMod α u_j pField)
            (fun z ↦ poroelasticBodyForce (matrixPorosity φRef α lamMod GMod p0 u_j pField z)
              (fluidDensity ρRef γ p0 (pField z)) ρs 0) x = 0) ∧
          (∀ t x, fluidMassBalanceResidual (∅ : Finset Unit) (fun _ _ ↦ specificVolume 2 2 1)
            (fun _ z ↦ fluidDensity ρRef γ p0 (pField z))
            (fun _ z ↦ matrixPorosity φRef α lamMod GMod p0 u_j pField z) (fun _ _ ↦ 0)
            (fun _ z ↦ darcyFluxField η (fun _ ↦ matrixPermeability 2 kPerm) pField
              (fun w ↦ fluidDensity ρRef γ p0 (pField w)) 0 z) (fun _ _ ↦ 0) t x = 0) ∧
          (∀ t (y : EuclideanSpace ℝ (Fin 1)),
            fluidMassBalanceResidual (∅ : Finset Unit)
              (fun _ _ ↦ specificVolume 2 1 (fractureVolAperture aRef dn))
              (fun _ _ ↦ ρ0) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
              (fun _ z ↦ darcyFluxField η
                (fun _ ↦ fracturePermeability 1 (fractureHydAperture ARef dn))
                (fun _ ↦ p0) (fun _ ↦ ρ0) 0 z) (fun _ _ ↦ 0) t y = 0) ∧
          (∀ x, IsInterfaceForceBalanced (lamStar.1 • n + lamStar.2) (lamStar.1 • n + lamStar.2)
            p0 p0 n n n (-n) (poroelasticStressField GMod lamMod α u_j pField x)
            (poroelasticStressField GMod lamMod α u_k pField x)) ∧
          IsInternalFluxContinuous (specificVolume 2 2 1) ρ0 0 n
            (interfaceDarcyFlux η (interfacePermeability (fractureHydAperture ARef dn))
              (fractureVolAperture aRef dn) p0 p0 ρ0 0 n) ∧
          IsNonpenetrating dn (shearDilationGap ψ uJumpTau) lamStar.1 ∧
          IsCoulombFriction μ lamStar.1 lamStar.2 (tangentialSlipIncrement uJumpTau 0) ∧
          F xStar = 0 ∧
          IsIRMStep (coupledBulkResidual η ARef aRef p0 ρRef n σ0)
            (fun r ↦ normalComp n r.1) (fun r ↦ shearDilationGap ψ (tangentialComp n r.1))
            (fun r ↦ tangentialSlipIncrement (tangentialComp n r.1) 0) μ c
            lamStar (rStar, lamStar) ∧
          IsGNMStep F xStar xStar ∧ IsGNMRMStep F μ tol1 tol2 xStar xStar) := by
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hn : ‖fractureNormal45_2D‖ = 1 := by
    have hsq : ‖fractureNormal45_2D‖ ^ 2 = 1 := by
      rw [fractureNormal45_2D_def, norm_sq_toLp2, hsq2]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg fractureNormal45_2D])
  have hτ : ‖fractureTangent45_2D‖ = 1 := by
    have hsq : ‖fractureTangent45_2D‖ ^ 2 = 1 := by
      rw [fractureTangent45_2D_def, norm_sq_toLp2, neg_sq, hsq2]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg fractureTangent45_2D])
  have horth : ⟪fractureTangent45_2D, fractureNormal45_2D⟫_ℝ = 0 := by
    rw [fractureNormal45_2D_def, fractureTangent45_2D_def, inner_toLp2]; ring
  exact coupledPoroelasticContactRealization_of_orthonormal hn hτ horth hc htol1 htol2

/-- Non-degenerate 3D coupled poroelastic-contact realization on `EuclideanSpace ℝ (Fin 3)` with
crystalline geothermal rock constants and a $45^\circ$-dipping fracture. -/
theorem coupledPoroelasticContactRealization_3D {c tol1 tol2 : ℝ}
    (hc : 0 < c) (htol1 : 0 < tol1) (htol2 : 0 < tol2) :
    ∃ (u_j u_k : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (pField : EuclideanSpace ℝ (Fin 3) → ℝ) (σ0 : Matrix (Fin 3) (Fin 3) ℝ)
      (rStar : EuclideanSpace ℝ (Fin 3) × ℝ) (lamStar : ℝ × EuclideanSpace ℝ (Fin 3)),
      (let GMod := crystallineShearModulus; let lamMod := crystallineLameParam
        let α := crystallineBiotCoeff; let μ := crystallineFrictionCoeff
        let kPerm := crystallineMatrixPerm; let φRef := crystallineRefPorosity
        let γ := crystallineFluidCompressibility; let ρRef := crystallineRefFluidDensity
        let ρs := crystallineSolidDensity; let η := crystallineFluidViscosity
        let aRef := crystallineRefVolAperture; let ARef := crystallineRefHydAperture
        let ψ := crystallineDilationAngle; let p0 := crystallineRefPressure
        let ρ0 := fluidDensity ρRef γ p0 p0; let n := fractureNormal45_3D
        let xStar : CoupledCellState 3 := WithLp.toLp 2 (rStar, WithLp.toLp 2 lamStar)
        let F := coupledCellFullResidual η ARef aRef p0 ρRef ψ μ c n σ0
        let dn := normalDispJump n (u_k 0) (u_j 0)
        let uJumpTau := tangentialDispJump n (u_k 0) (u_j 0)
        ‖n‖ = 1 ∧ uJumpTau ≠ 0 ∧ 0 < dn ∧ dn = shearDilationGap ψ uJumpTau ∧
          lamStar.1 < 0 ∧ ‖lamStar.2‖ = -μ * lamStar.1 ∧ 0 < ‖lamStar.2‖ ∧
          (∀ x, momentumBalanceResidual (poroelasticStressField GMod lamMod α u_j pField)
            (fun z ↦ poroelasticBodyForce (matrixPorosity φRef α lamMod GMod p0 u_j pField z)
              (fluidDensity ρRef γ p0 (pField z)) ρs 0) x = 0) ∧
          (∀ t x, fluidMassBalanceResidual (∅ : Finset Unit) (fun _ _ ↦ specificVolume 3 3 1)
            (fun _ z ↦ fluidDensity ρRef γ p0 (pField z))
            (fun _ z ↦ matrixPorosity φRef α lamMod GMod p0 u_j pField z) (fun _ _ ↦ 0)
            (fun _ z ↦ darcyFluxField η (fun _ ↦ matrixPermeability 3 kPerm) pField
              (fun w ↦ fluidDensity ρRef γ p0 (pField w)) 0 z) (fun _ _ ↦ 0) t x = 0) ∧
          (∀ t (y : EuclideanSpace ℝ (Fin 2)),
            fluidMassBalanceResidual (∅ : Finset Unit)
              (fun _ _ ↦ specificVolume 3 2 (fractureVolAperture aRef dn))
              (fun _ _ ↦ ρ0) (fun _ _ ↦ 1) (fun _ _ ↦ 0)
              (fun _ z ↦ darcyFluxField η
                (fun _ ↦ fracturePermeability 2 (fractureHydAperture ARef dn))
                (fun _ ↦ p0) (fun _ ↦ ρ0) 0 z) (fun _ _ ↦ 0) t y = 0) ∧
          (∀ x, IsInterfaceForceBalanced (lamStar.1 • n + lamStar.2) (lamStar.1 • n + lamStar.2)
            p0 p0 n n n (-n) (poroelasticStressField GMod lamMod α u_j pField x)
            (poroelasticStressField GMod lamMod α u_k pField x)) ∧
          IsInternalFluxContinuous (specificVolume 3 3 1) ρ0 0 n
            (interfaceDarcyFlux η (interfacePermeability (fractureHydAperture ARef dn))
              (fractureVolAperture aRef dn) p0 p0 ρ0 0 n) ∧
          IsNonpenetrating dn (shearDilationGap ψ uJumpTau) lamStar.1 ∧
          IsCoulombFriction μ lamStar.1 lamStar.2 (tangentialSlipIncrement uJumpTau 0) ∧
          F xStar = 0 ∧
          IsIRMStep (coupledBulkResidual η ARef aRef p0 ρRef n σ0)
            (fun r ↦ normalComp n r.1) (fun r ↦ shearDilationGap ψ (tangentialComp n r.1))
            (fun r ↦ tangentialSlipIncrement (tangentialComp n r.1) 0) μ c
            lamStar (rStar, lamStar) ∧
          IsGNMStep F xStar xStar ∧ IsGNMRMStep F μ tol1 tol2 xStar xStar) := by
  have hsq2 : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hn : ‖fractureNormal45_3D‖ = 1 := norm_fractureNormal45_3D
  have hτ : ‖fractureTangent45_3D‖ = 1 := by
    have hsq : ‖fractureTangent45_3D‖ ^ 2 = 1 := by
      rw [fractureTangent45_3D_def, norm_sq_toLp3, neg_sq, hsq2]; norm_num
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg fractureTangent45_3D])
  have horth : ⟪fractureTangent45_3D, fractureNormal45_3D⟫_ℝ = 0 := by
    rw [fractureNormal45_3D_def, fractureTangent45_3D_def, inner_toLp3]; ring
  exact coupledPoroelasticContactRealization_of_orthonormal hn hτ horth hc htol1 htol2

end GeothermalRockAndCoupledRealizations

end Papers.arxiv_2508_11508

end
