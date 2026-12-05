module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Updike, Nicholas Bohlsen, Hong Qin,
   Nathaniel Fisch, "On Minimizing Phase Space Energies", arXiv:2503.07965 (v1),
   https://arxiv.org/abs/2503.07965v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Linear vs. Nonlinear Operations on Bump-on-Tail Distributions

This module formalizes Appendix Section 4.3 of Updike, Bohlsen, Qin, and Fisch
(`arXiv:2503.07965v1`, *On Minimizing Phase Space Energies*) under standard Lean axioms, comparing
nonlinear Gardner restacking against affine volume-preserving linear operations on idealized 1D and
3D bump-on-tail Borel measures `f_eq + n₁ δ_{p₀}`.

## Main declarations

* `Papers.arxiv_2503_07965.maxwellian1D`, `Papers.arxiv_2503_07965.kineticEnergy1D`, and
  `Papers.arxiv_2503_07965.bumpOnTailMeasure1D`: 1D thermal Maxwellian density, kinetic energy
  `p² / 2`, and idealized bump-on-tail measure `f_eq(p) dp + n₁ δ(p - p₀) dp`.
* `Papers.arxiv_2503_07965.integral_kineticEnergy1D_bumpOnTail`,
  `Papers.arxiv_2503_07965.integral_kineticEnergy1D_bumpAtZero`,
  `Papers.arxiv_2503_07965.bumpOnTail1D_extracted_energy_eq`, and
  `Papers.arxiv_2503_07965.le_integral_kineticEnergy1D_rearrangement`: initial 1D energy,
  nonlinear Gardner energy `n₀ T / 2` achieved by moving the bump to `p = 0`, exact extracted
  energy `n₁ p₀² / 2`, and global lower bound over volume-preserving rearrangements.
* `Papers.arxiv_2503_07965.integral_kineticEnergy1D_map_shift`,
  `Papers.arxiv_2503_07965.integral_momentum1D_map_shift_eq_zero_iff`, and
  `Papers.arxiv_2503_07965.iInf_kineticEnergy1D_map_shift`: shifted 1D energy, zero-net-momentum
  characterization `δp = -(n₁ p₀) / (n₀ + n₁)`, and optimal shift energy.
* `Papers.arxiv_2503_07965.maxwellian3D`, `Papers.arxiv_2503_07965.kineticEnergy3D`,
  `Papers.arxiv_2503_07965.bumpOnTailMeasure3D`,
  `Papers.arxiv_2503_07965.integral_kineticEnergy3D_bumpOnTail`,
  `Papers.arxiv_2503_07965.iInf_kineticEnergy3D_map_shift_along`, and
  `Papers.arxiv_2503_07965.iInf_kineticEnergy3D_affine_specialLinear`: 3D bump-on-tail measure,
  initial and pure-shift energies, and optimal `SL(3, ℝ)` anisotropic squeezing energy strictly
  between the nonlinear Gardner bound `(3 / 2) n₀ T` and the pure-shift bound.

## Source correspondence

* Appendix Section 4.3 (`\label{lvsnl}`, `2nd_draft.tex`, lines 318–330): `maxwellian1D`,
  `kineticEnergy1D`, `bumpOnTailMeasure1D`, `maxwellian1D_even_and_antitoneOn`,
  `integral_kineticEnergy1D_bumpOnTail`, `integral_kineticEnergy1D_bumpAtZero`,
  `bumpOnTail1D_extracted_energy_eq`, `bumpOnTail1D_extracted_energy_ne_unhalved`,
  `le_integral_kineticEnergy1D_rearrangement`, `integral_kineticEnergy1D_map_shift` (Eq. (19),
  lines 326–328), `integral_momentum1D_map_shift_eq_zero_iff`, and
  `iInf_kineticEnergy1D_map_shift`.
* Appendix Section 4.3 (`\label{lvsnl}`, `2nd_draft.tex`, lines 331–337): `maxwellian3D`,
  `kineticEnergy3D`, `bumpOnTailMeasure3D`, `integral_kineticEnergy3D_bumpOnTail`,
  `iInf_kineticEnergy3D_map_shift_along`, and `iInf_kineticEnergy3D_affine_specialLinear`.

## Formalization Notes

* In Appendix Section 4.3 (`2nd_draft.tex`, line 323), the prose states that moving the bump
  `n₁ δ(p - p₀)` to `p = 0` under `ℰ(p) = p² / 2` extracts energy per unit volume `p₀² n₁` to
  reach Gardner energy density `n₀ T / 2`; consistent with Eq. (19) on line 327 at `δp = 0`, the
  initial energy density is `n₀ T / 2 + n₁ p₀² / 2`, so the exact extracted energy is
  `n₁ p₀² / 2` (`bumpOnTail1D_extracted_energy_eq` and counterexample
  `bumpOnTail1D_extracted_energy_ne_unhalved`). On line 329, `p₁` in `δp = -n₁ p₁ / (n₀ + n₁)` is
  a typographical slip for `p₀` (`integral_momentum1D_map_shift_eq_zero_iff`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.SpecialLinearGroup MatrixOrder Topology NNReal ENNReal

namespace Papers.arxiv_2503_07965

/-! ### 1D bump-on-tail measure, Gardner restacking, and shift minimization -/

/-- 1D thermal Maxwellian density `f_eq(p) = (n₀ / √(2 π T)) exp(-p² / (2 T))`. -/
noncomputable def maxwellian1D (n₀ T p : ℝ) : ℝ :=
  n₀ / Real.sqrt (2 * Real.pi * T) * Real.exp (-p ^ 2 / (2 * T))

lemma maxwellian1D_def (n₀ T : ℝ) :
    maxwellian1D n₀ T = fun p ↦
      n₀ / Real.sqrt (2 * Real.pi * T) * Real.exp (-p ^ 2 / (2 * T)) := by rfl

@[simp]
lemma maxwellian1D_apply (n₀ T p : ℝ) :
    maxwellian1D n₀ T p =
      n₀ / Real.sqrt (2 * Real.pi * T) * Real.exp (-p ^ 2 / (2 * T)) := by rfl

/-- Classical 1D kinetic energy `ℰ(p) = p² / 2`. -/
noncomputable def kineticEnergy1D (p : ℝ) : ℝ :=
  p ^ 2 / 2

lemma kineticEnergy1D_def : kineticEnergy1D = fun p ↦ p ^ 2 / 2 := by rfl

@[simp]
lemma kineticEnergy1D_apply (p : ℝ) : kineticEnergy1D p = p ^ 2 / 2 := by rfl

/-- Idealized 1D bump-on-tail Borel measure `f_eq(p) dp + n₁ δ(p - p₀) dp`. -/
noncomputable def bumpOnTailMeasure1D (n₀ T n₁ p₀ : ℝ) : Measure ℝ :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (maxwellian1D n₀ T p)) +
    ENNReal.ofReal n₁ • Measure.dirac p₀

lemma bumpOnTailMeasure1D_def (n₀ T n₁ p₀ : ℝ) :
    bumpOnTailMeasure1D n₀ T n₁ p₀ =
      volume.withDensity (fun p ↦ ENNReal.ofReal (maxwellian1D n₀ T p)) +
        ENNReal.ofReal n₁ • Measure.dirac p₀ := by rfl

private lemma maxwellian1D_eq_mul_gaussianPDFReal (n₀ : ℝ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    maxwellian1D n₀ T p = n₀ * gaussianPDFReal 0 T.toNNReal p := by
  rw [maxwellian1D_apply, gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal T hT.le]
  rw [congrArg Real.exp (by ring : -p ^ 2 / (2 * T) = -(p ^ 2) / (2 * T))]
  ring

private lemma withDensity_maxwellian1D_eq {n₀ T : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T) :
    volume.withDensity (fun p ↦ ENNReal.ofReal (maxwellian1D n₀ T p)) =
      ENNReal.ofReal n₀ • gaussianReal 0 T.toNNReal := by
  have hv : T.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
  rw [gaussianReal_of_var_ne_zero 0 hv]
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_const_mul _ (measurable_gaussianPDF 0 T.toNNReal)]
  refine setLIntegral_congr_fun hs fun p _ ↦ ?_
  rw [gaussianPDF_def, maxwellian1D_eq_mul_gaussianPDFReal n₀ hT p, ENNReal.ofReal_mul hn₀]

private lemma integral_sq_gaussianReal_zero {T : ℝ} (hT : 0 < T) :
    (∫ p : ℝ, p ^ 2 ∂gaussianReal 0 T.toNNReal) = T := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := T.toNNReal)
  have hid : (∫ p : ℝ, p ∂gaussianReal 0 T.toNNReal) = 0 :=
    integral_id_gaussianReal (μ := 0) (v := T.toNNReal)
  have hv2 := variance_eq_sub (μ := gaussianReal 0 T.toNNReal) (X := fun x : ℝ ↦ x)
    (memLp_id_gaussianReal 2)
  rw [hv2] at hvar
  change (∫ p : ℝ, p ^ 2 ∂gaussianReal 0 T.toNNReal) -
      (∫ p : ℝ, p ∂gaussianReal 0 T.toNNReal) ^ 2 = (T.toNNReal : ℝ) at hvar
  rw [hid, Real.coe_toNNReal T hT.le] at hvar
  linarith

/-- Even symmetry and radial antitone decrease of `maxwellian1D` on `[0, ∞)` when `0 ≤ n₀` and
`0 < T`. -/
theorem maxwellian1D_even_and_antitoneOn {n₀ T : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T) :
    (∀ p : ℝ, maxwellian1D n₀ T (-p) = maxwellian1D n₀ T p) ∧
      AntitoneOn (maxwellian1D n₀ T) (Set.Ici 0) := by
  refine ⟨fun p ↦ by simp [maxwellian1D_apply], fun p hp q hq hpq ↦ ?_⟩
  rw [Set.mem_Ici] at hp hq
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hn₀ (Real.sqrt_nonneg _))
  have hsq : p ^ 2 ≤ q ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hp, abs_of_nonneg hq])
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity))

/-- Initial kinetic energy density `n₀ T / 2 + n₁ p₀² / 2` of `bumpOnTailMeasure1D`. -/
theorem integral_kineticEnergy1D_bumpOnTail {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ : ℝ) :
    (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D n₀ T n₁ p₀) =
      n₀ * T / 2 + n₁ * p₀ ^ 2 / 2 := by
  rw [bumpOnTailMeasure1D_def, withDensity_maxwellian1D_eq hn₀ hT]
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 T.toNNReal) := memLp_id_gaussianReal 2
  have hcont : Continuous kineticEnergy1D := (continuous_pow 2).div_const 2
  have hint_g : Integrable kineticEnergy1D (gaussianReal 0 T.toNNReal) := by
    simpa [kineticEnergy1D_def, div_eq_mul_inv] using hmem.integrable_sq.mul_const (2⁻¹ : ℝ)
  have hint₁ := hint_g.smul_measure (c := ENNReal.ofReal n₀) ENNReal.ofReal_ne_top
  have hint₂ : Integrable kineticEnergy1D (ENNReal.ofReal n₁ • Measure.dirac p₀) :=
    (integrable_dirac (a := p₀) (f := kineticEnergy1D) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hn₀, ENNReal.toReal_ofReal hn₁,
    integral_dirac' kineticEnergy1D p₀ hcont.measurable.stronglyMeasurable]
  have hg : (∫ p, kineticEnergy1D p ∂gaussianReal 0 T.toNNReal) = T / 2 := by
    simp only [kineticEnergy1D_apply, div_eq_mul_inv]
    rw [integral_mul_const, integral_sq_gaussianReal_zero hT]
  rw [hg, kineticEnergy1D_apply]
  simp only [smul_eq_mul]
  ring

/-- Moving the bump to `p = 0` yields the Gardner energy density `n₀ T / 2`. -/
theorem integral_kineticEnergy1D_bumpAtZero {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) :
    (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D n₀ T n₁ 0) = n₀ * T / 2 := by
  rw [integral_kineticEnergy1D_bumpOnTail hn₀ hT hn₁ 0]
  ring

/-- Exact nonlinearly extracted energy `(n₁ p₀²) / 2` obtained by moving the bump from `p₀` to
`p = 0`. -/
theorem bumpOnTail1D_extracted_energy_eq {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ : ℝ) :
    (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D n₀ T n₁ p₀) -
      (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D n₀ T n₁ 0) = n₁ * p₀ ^ 2 / 2 := by
  rw [integral_kineticEnergy1D_bumpOnTail hn₀ hT hn₁ p₀,
    integral_kineticEnergy1D_bumpAtZero hn₀ hT hn₁]
  ring

/-- Concrete witness (`n₀ = 1, T = 1, n₁ = 1, p₀ = 1`) showing that the energy difference between
`bumpOnTailMeasure1D` at `p₀` and at `0` equals `1 / 2` rather than the unhalved `p₀² n₁ = 1`. -/
theorem bumpOnTail1D_extracted_energy_ne_unhalved :
    (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D 1 1 1 1) -
      (∫ p, kineticEnergy1D p ∂bumpOnTailMeasure1D 1 1 1 0) ≠ (1 : ℝ) ^ 2 * 1 := by
  rw [bumpOnTail1D_extracted_energy_eq zero_le_one one_pos zero_le_one 1]
  norm_num

/-- Global optimality of `n₀ T / 2`: for any volume-preserving map `φ : ℝ → ℝ` rearranging the
thermal background and any measurable map `ψ : ℝ → ℝ` relocating the point bump, the total 1D
kinetic energy is at least `n₀ T / 2`. -/
theorem le_integral_kineticEnergy1D_rearrangement {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ : ℝ) {φ : ℝ → ℝ} (hφ : MeasurePreserving φ volume volume)
    (h_int : Integrable (fun p ↦ kineticEnergy1D p * maxwellian1D n₀ T (φ p)))
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) :
    n₀ * T / 2 ≤
      (∫ p, kineticEnergy1D p * maxwellian1D n₀ T (φ p)) +
        ∫ p, kineticEnergy1D p ∂((ENNReal.ofReal n₁ • Measure.dirac p₀).map ψ) := by
  have hk_meas : StronglyMeasurable kineticEnergy1D :=
    ((continuous_pow 2).div_const 2).measurable.stronglyMeasurable
  have hbump_nonneg :
      0 ≤ ∫ p, kineticEnergy1D p ∂((ENNReal.ofReal n₁ • Measure.dirac p₀).map ψ) := by
    rw [integral_map hψ.aemeasurable hk_meas.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal hn₁,
      integral_dirac' (fun p ↦ kineticEnergy1D (ψ p)) p₀ (hk_meas.comp_measurable hψ),
      smul_eq_mul, kineticEnergy1D_apply]
    positivity
  suffices hbg : n₀ * T / 2 ≤ ∫ p, kineticEnergy1D p * maxwellian1D n₀ T (φ p) by linarith
  rcases eq_or_lt_of_le hn₀ with rfl | hn₀_pos
  · simp [maxwellian1D_apply]
  have hf_cont : Continuous (maxwellian1D n₀ T) := by rw [maxwellian1D_def]; fun_prop
  have hk_cont : Continuous (fun q ↦ kineticEnergy1D q * maxwellian1D n₀ T q) :=
    ((continuous_pow 2).div_const 2).mul hf_cont
  have hf_int : Integrable (maxwellian1D n₀ T) :=
    ((integrable_gaussianPDFReal 0 T.toNNReal).const_mul n₀).congr
      (Filter.Eventually.of_forall fun p ↦ (maxwellian1D_eq_mul_gaussianPDFReal n₀ hT p).symm)
  have hg_int : Integrable (fun p ↦ maxwellian1D n₀ T (φ p)) :=
    (hφ.integrable_comp hf_int.aestronglyMeasurable).mpr hf_int
  have hqf_int : Integrable (fun q ↦ kineticEnergy1D q * maxwellian1D n₀ T q) := by
    have hv : T.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
    have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 T.toNNReal) := memLp_id_gaussianReal 2
    have hsq : Integrable kineticEnergy1D (gaussianReal 0 T.toNNReal) := by
      simpa [kineticEnergy1D_def, div_eq_mul_inv] using hmem.integrable_sq.mul_const (2⁻¹ : ℝ)
    rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at hsq
    refine (hsq.const_mul n₀).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [toReal_gaussianPDF, maxwellian1D_eq_mul_gaussianPDFReal n₀ hT q]
    ring
  have hcomp_int : Integrable (fun p ↦ kineticEnergy1D (φ p) * maxwellian1D n₀ T (φ p)) :=
    (hφ.integrable_comp hqf_int.aestronglyMeasurable).mpr hqf_int
  have hcomp_eq : (∫ p, kineticEnergy1D (φ p) * maxwellian1D n₀ T (φ p)) = n₀ * T / 2 := by
    have hm : (∫ p, kineticEnergy1D (φ p) * maxwellian1D n₀ T (φ p)) =
        ∫ q, kineticEnergy1D q * maxwellian1D n₀ T q := by
      conv_rhs => rw [← hφ.map_eq]
      exact (integral_map hφ.measurable.aemeasurable hk_cont.aestronglyMeasurable).symm
    rw [hm]
    have hb0 := integral_kineticEnergy1D_bumpAtZero hn₀ hT le_rfl
    rw [bumpOnTailMeasure1D_def, ENNReal.ofReal_zero, zero_smul, add_zero,
      integral_withDensity_eq_integral_toReal_smul hf_cont.measurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hb0
    rw [← hb0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    have hnn : 0 ≤ maxwellian1D n₀ T q := by
      rw [maxwellian1D_eq_mul_gaussianPDFReal n₀ hT q]
      exact mul_nonneg hn₀ (gaussianPDFReal_nonneg _ _ _)
    dsimp only
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hmass_eq : (∫ p, maxwellian1D n₀ T (φ p)) = ∫ q, maxwellian1D n₀ T q := by
    conv_rhs => rw [← hφ.map_eq]
    exact (integral_map hφ.measurable.aemeasurable hf_cont.aestronglyMeasurable).symm
  have hpt : ∀ p : ℝ,
      T * (maxwellian1D n₀ T (φ p) - maxwellian1D n₀ T p) ≤
        kineticEnergy1D p * maxwellian1D n₀ T (φ p) -
          kineticEnergy1D (φ p) * maxwellian1D n₀ T (φ p) := fun p ↦ by
    let g : ℝ := maxwellian1D n₀ T (φ p)
    have hg_pos : 0 < g :=
      mul_pos (div_pos hn₀_pos (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
    have hfg : maxwellian1D n₀ T p = g * Real.exp ((φ p ^ 2 - p ^ 2) / (2 * T)) := by
      dsimp only [g]
      rw [maxwellian1D_apply, maxwellian1D_apply, mul_assoc _ (Real.exp _) (Real.exp _),
        ← Real.exp_add]
      congr 2; ring
    have hmul := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp ((φ p ^ 2 - p ^ 2) / (2 * T))) hg_pos.le
    rw [← hfg, show g * ((φ p ^ 2 - p ^ 2) / (2 * T) + 1) =
      g + (φ p ^ 2 / 2 * g - p ^ 2 / 2 * g) / T by field_simp [hT.ne']; ring] at hmul
    have hmulT := mul_le_mul_of_nonneg_left hmul hT.le
    have hsimp : T * (g + (φ p ^ 2 / 2 * g - p ^ 2 / 2 * g) / T) =
        T * g + (φ p ^ 2 / 2 * g - p ^ 2 / 2 * g) := by field_simp [hT.ne']
    simp only [kineticEnergy1D_apply]
    linarith
  have h_lhs_int : Integrable (fun p ↦ T * (maxwellian1D n₀ T (φ p) - maxwellian1D n₀ T p)) :=
    (hg_int.sub hf_int).const_mul T
  have h_rhs_int : Integrable (fun p ↦
      kineticEnergy1D p * maxwellian1D n₀ T (φ p) -
        kineticEnergy1D (φ p) * maxwellian1D n₀ T (φ p)) :=
    h_int.sub hcomp_int
  have hint_le := integral_mono h_lhs_int h_rhs_int hpt
  rw [integral_const_mul, integral_sub hg_int hf_int, hmass_eq, sub_self, mul_zero,
    integral_sub h_int hcomp_int, hcomp_eq] at hint_le
  linarith

/-- Shifted 1D bump-on-tail energy density `(n₀ / 2) (δp² + T) + n₁ (p₀ + δp)² / 2`. -/
theorem integral_kineticEnergy1D_map_shift {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ δp : ℝ) :
    (∫ p, kineticEnergy1D p ∂((bumpOnTailMeasure1D n₀ T n₁ p₀).map (fun p ↦ p + δp))) =
      n₀ / 2 * (δp ^ 2 + T) + n₁ * (p₀ + δp) ^ 2 / 2 := by
  have hmeas_shift : Measurable (fun p : ℝ ↦ p + δp) := measurable_id.add_const δp
  have hcont : Continuous kineticEnergy1D := (continuous_pow 2).div_const 2
  rw [integral_map hmeas_shift.aemeasurable hcont.aestronglyMeasurable,
    bumpOnTailMeasure1D_def, withDensity_maxwellian1D_eq hn₀ hT]
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 T.toNNReal) := memLp_id_gaussianReal 2
  have h1 : Integrable (fun q : ℝ ↦ q ^ 2) (gaussianReal 0 T.toNNReal) := hmem.integrable_sq
  have h2 : Integrable (fun q : ℝ ↦ 2 * δp * q) (gaussianReal 0 T.toNNReal) :=
    (hmem.integrable one_le_two).const_mul (2 * δp)
  have h12 : Integrable (fun q : ℝ ↦ q ^ 2 + 2 * δp * q) (gaussianReal 0 T.toNNReal) := h1.add h2
  have h3 : Integrable (fun _ : ℝ ↦ δp ^ 2) (gaussianReal 0 T.toNNReal) := integrable_const _
  have heq : (fun q : ℝ ↦ kineticEnergy1D (q + δp)) =
      fun q ↦ (2⁻¹ : ℝ) * ((q ^ 2 + 2 * δp * q) + δp ^ 2) := by
    ext q; simp [kineticEnergy1D_apply]; ring
  have hint_g : Integrable (fun q : ℝ ↦ kineticEnergy1D (q + δp)) (gaussianReal 0 T.toNNReal) :=
    heq ▸ (h12.add h3).const_mul _
  have hint₁ := hint_g.smul_measure (c := ENNReal.ofReal n₀) ENNReal.ofReal_ne_top
  have hint₂ : Integrable (fun q : ℝ ↦ kineticEnergy1D (q + δp))
      (ENNReal.ofReal n₁ • Measure.dirac p₀) :=
    (integrable_dirac (a := p₀) (f := fun q ↦ kineticEnergy1D (q + δp))
      (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hn₀, ENNReal.toReal_ofReal hn₁,
    integral_dirac' (fun q ↦ kineticEnergy1D (q + δp)) p₀
      (hcont.measurable.comp hmeas_shift).stronglyMeasurable]
  have hg : (∫ q : ℝ, kineticEnergy1D (q + δp) ∂gaussianReal 0 T.toNNReal) =
      (δp ^ 2 + T) / 2 := by
    rw [heq, integral_const_mul, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_sq_gaussianReal_zero hT]
    have hid : (∫ q : ℝ, q ∂gaussianReal 0 T.toNNReal) = 0 := integral_id_gaussianReal
    have hc : (∫ _ : ℝ, δp ^ 2 ∂gaussianReal 0 T.toNNReal) = δp ^ 2 := by simp
    rw [hid, hc]; ring
  rw [hg, kineticEnergy1D_apply]
  simp only [smul_eq_mul]
  ring

/-- Net momentum of the shifted 1D bump-on-tail measure, vanishing if and only if
`δp = -(n₁ * p₀) / (n₀ + n₁)` when `0 < n₀ + n₁`. -/
theorem integral_momentum1D_map_shift_eq_zero_iff {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (hsum : 0 < n₀ + n₁) (p₀ δp : ℝ) :
    (∫ p, p ∂((bumpOnTailMeasure1D n₀ T n₁ p₀).map (fun p ↦ p + δp))) = 0 ↔
      δp = -(n₁ * p₀) / (n₀ + n₁) := by
  have hmeas_shift : Measurable (fun p : ℝ ↦ p + δp) := measurable_id.add_const δp
  rw [integral_map hmeas_shift.aemeasurable continuous_id'.aestronglyMeasurable,
    bumpOnTailMeasure1D_def, withDensity_maxwellian1D_eq hn₀ hT]
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 T.toNNReal) := memLp_id_gaussianReal 2
  have h_id : Integrable (fun q : ℝ ↦ q) (gaussianReal 0 T.toNNReal) := hmem.integrable one_le_two
  have h_c : Integrable (fun _ : ℝ ↦ δp) (gaussianReal 0 T.toNNReal) := integrable_const δp
  have hlin_g : Integrable (fun q : ℝ ↦ q + δp) (gaussianReal 0 T.toNNReal) := h_id.add h_c
  have hint₁ := hlin_g.smul_measure (c := ENNReal.ofReal n₀) ENNReal.ofReal_ne_top
  have hint₂ : Integrable (fun q : ℝ ↦ q + δp) (ENNReal.ofReal n₁ • Measure.dirac p₀) :=
    (integrable_dirac (a := p₀) (f := fun q ↦ q + δp) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hn₀, ENNReal.toReal_ofReal hn₁,
    integral_dirac' (fun q ↦ q + δp) p₀ hmeas_shift.stronglyMeasurable,
    integral_add h_id h_c]
  have hid : (∫ q : ℝ, q ∂gaussianReal 0 T.toNNReal) = 0 := integral_id_gaussianReal
  have hc : (∫ _ : ℝ, δp ∂gaussianReal 0 T.toNNReal) = δp := by simp
  rw [hid, hc]
  simp only [smul_eq_mul, zero_add]
  constructor <;> intro h
  · exact eq_div_of_mul_eq hsum.ne' (by linarith)
  · rw [h]; field_simp [hsum.ne']; ring

/-- Minimum 1D kinetic energy under momentum shifts `p ↦ p + δp`, uniquely attained at
`δp = -(n₁ * p₀) / (n₀ + n₁)`. -/
theorem iInf_kineticEnergy1D_map_shift {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (hsum : 0 < n₀ + n₁) (p₀ : ℝ) :
    (⨅ δp : ℝ, ∫ p, kineticEnergy1D p ∂((bumpOnTailMeasure1D n₀ T n₁ p₀).map (fun p ↦ p + δp))) =
      n₀ * T / 2 + n₀ * n₁ * p₀ ^ 2 / (2 * (n₀ + n₁)) := by
  have hsq (δp : ℝ) :
      n₀ / 2 * (δp ^ 2 + T) + n₁ * (p₀ + δp) ^ 2 / 2 =
        (n₀ * T / 2 + n₀ * n₁ * p₀ ^ 2 / (2 * (n₀ + n₁))) +
          (n₀ + n₁) / 2 * (δp + n₁ * p₀ / (n₀ + n₁)) ^ 2 := by
    field_simp [hsum.ne']; ring
  apply le_antisymm
  · refine ciInf_le_of_le ?_ (-(n₁ * p₀) / (n₀ + n₁)) ?_
    · refine ⟨n₀ * T / 2 + n₀ * n₁ * p₀ ^ 2 / (2 * (n₀ + n₁)), ?_⟩
      rintro _ ⟨δp, rfl⟩
      dsimp only
      rw [integral_kineticEnergy1D_map_shift hn₀ hT hn₁ p₀ δp, hsq δp]
      linarith [show 0 ≤ (n₀ + n₁) / 2 * (δp + n₁ * p₀ / (n₀ + n₁)) ^ 2 by positivity]
    · rw [integral_kineticEnergy1D_map_shift hn₀ hT hn₁ p₀, hsq]
      rw [show -(n₁ * p₀) / (n₀ + n₁) + n₁ * p₀ / (n₀ + n₁) = 0 by ring]
      linarith
  · refine le_ciInf fun δp ↦ ?_
    rw [integral_kineticEnergy1D_map_shift hn₀ hT hn₁ p₀ δp, hsq δp]
    linarith [show 0 ≤ (n₀ + n₁) / 2 * (δp + n₁ * p₀ / (n₀ + n₁)) ^ 2 by positivity]

/-! ### 3D bump-on-tail measure, pure shift, and volume-preserving squeezing -/

/-- 3D thermal Maxwellian density `f_eq(p) = n₀ (1 / (2 π T))^{3/2} exp(-|p|² / (2 T))` on
`Fin 3 → ℝ`. -/
noncomputable def maxwellian3D (n₀ T : ℝ) (p : Fin 3 → ℝ) : ℝ :=
  n₀ * (1 / (2 * Real.pi * T)) ^ ((3 : ℝ) / 2) * Real.exp (-(∑ i : Fin 3, p i ^ 2) / (2 * T))

lemma maxwellian3D_def (n₀ T : ℝ) :
    maxwellian3D n₀ T = fun p ↦
      n₀ * (1 / (2 * Real.pi * T)) ^ ((3 : ℝ) / 2) *
        Real.exp (-(∑ i : Fin 3, p i ^ 2) / (2 * T)) := by rfl

@[simp]
lemma maxwellian3D_apply (n₀ T : ℝ) (p : Fin 3 → ℝ) :
    maxwellian3D n₀ T p =
      n₀ * (1 / (2 * Real.pi * T)) ^ ((3 : ℝ) / 2) *
        Real.exp (-(∑ i : Fin 3, p i ^ 2) / (2 * T)) := by rfl

/-- Classical 3D kinetic energy `ℰ(p) = |p|² / 2 = (∑ i, p_i²) / 2`. -/
noncomputable def kineticEnergy3D (p : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, p i ^ 2) / 2

lemma kineticEnergy3D_def : kineticEnergy3D = fun p ↦ (∑ i : Fin 3, p i ^ 2) / 2 := by rfl

@[simp]
lemma kineticEnergy3D_apply (p : Fin 3 → ℝ) :
    kineticEnergy3D p = (∑ i : Fin 3, p i ^ 2) / 2 := by rfl

/-- Idealized 3D bump-on-tail Borel measure `f_eq(p) d³p + n₁ δ(p - p₀) d³p` on `Fin 3 → ℝ`. -/
noncomputable def bumpOnTailMeasure3D (n₀ T n₁ : ℝ) (p₀ : Fin 3 → ℝ) : Measure (Fin 3 → ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (maxwellian3D n₀ T p)) +
    ENNReal.ofReal n₁ • Measure.dirac p₀

lemma bumpOnTailMeasure3D_def (n₀ T n₁ : ℝ) (p₀ : Fin 3 → ℝ) :
    bumpOnTailMeasure3D n₀ T n₁ p₀ =
      volume.withDensity (fun p ↦ ENNReal.ofReal (maxwellian3D n₀ T p)) +
        ENNReal.ofReal n₁ • Measure.dirac p₀ := by rfl

private lemma maxwellian3D_eq_prod_gaussianPDFReal (n₀ : ℝ) {T : ℝ} (hT : 0 < T)
    (p : Fin 3 → ℝ) :
    maxwellian3D n₀ T p = n₀ * ∏ i : Fin 3, gaussianPDFReal 0 T.toNNReal (p i) := by
  rw [maxwellian3D_apply]
  have h2piT : 0 < 2 * Real.pi * T := by positivity
  have hrpow : (1 / (2 * Real.pi * T)) ^ ((3 : ℝ) / 2) =
      ((Real.sqrt (2 * Real.pi * T))⁻¹) ^ 3 := by
    rw [one_div, (by norm_num : (3 : ℝ) / 2 = (1 / 2 : ℝ) * (3 : ℕ)),
      Real.rpow_mul (inv_nonneg.mpr h2piT.le), Real.rpow_natCast,
      Real.inv_rpow h2piT.le, ← Real.sqrt_eq_rpow]
  rw [hrpow, Fin.sum_univ_three, Fin.prod_univ_three]
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal T hT.le]
  have hexp : Real.exp (-(p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / (2 * T)) =
      Real.exp (-(p 0 ^ 2) / (2 * T)) * Real.exp (-(p 1 ^ 2) / (2 * T)) *
        Real.exp (-(p 2 ^ 2) / (2 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]; ring

private lemma gaussianPDFReal_moments {T : ℝ} (hT : 0 < T) :
    Integrable (gaussianPDFReal 0 T.toNNReal) ∧
      (∫ x, gaussianPDFReal 0 T.toNNReal x) = 1 ∧
      Integrable (fun x ↦ x * gaussianPDFReal 0 T.toNNReal x) ∧
      (∫ x, x * gaussianPDFReal 0 T.toNNReal x) = 0 ∧
      Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 T.toNNReal x) ∧
      (∫ x, x ^ 2 * gaussianPDFReal 0 T.toNNReal x) = T := by
  have hv : T.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hT).ne'
  have hmem : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 T.toNNReal) := memLp_id_gaussianReal 2
  have h1 : Integrable (fun x ↦ x) (gaussianReal 0 T.toNNReal) := hmem.integrable one_le_two
  have h2 : Integrable (fun x ↦ x ^ 2) (gaussianReal 0 T.toNNReal) := hmem.integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff (measurable_gaussianPDF _ _)
    (Filter.Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1 h2
  have h1' : Integrable (fun x ↦ x * gaussianPDFReal 0 T.toNNReal x) :=
    h1.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [toReal_gaussianPDF])
  have h2' : Integrable (fun x ↦ x ^ 2 * gaussianPDFReal 0 T.toNNReal x) :=
    h2.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [toReal_gaussianPDF])
  have hid : (∫ x, x * gaussianPDFReal 0 T.toNNReal x) = 0 := by
    have h := integral_id_gaussianReal (μ := 0) (v := T.toNNReal)
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    simpa [smul_eq_mul, mul_comm] using h
  have hsq : (∫ x, x ^ 2 * gaussianPDFReal 0 T.toNNReal x) = T := by
    have h := integral_sq_gaussianReal_zero hT
    rw [integral_gaussianReal_eq_integral_smul hv] at h
    simpa [smul_eq_mul, mul_comm] using h
  exact ⟨integrable_gaussianPDFReal 0 T.toNNReal, integral_gaussianPDFReal_eq_one 0 hv,
    h1', hid, h2', hsq⟩

private lemma maxwellian3D_moments {n₀ T : ℝ} (hT : 0 < T) :
    Integrable (maxwellian3D n₀ T) ∧
      (∫ p, maxwellian3D n₀ T p) = n₀ ∧
      (∀ j : Fin 3, Integrable (fun p ↦ p j * maxwellian3D n₀ T p) ∧
        (∫ p, p j * maxwellian3D n₀ T p) = 0) ∧
      (∀ j k : Fin 3, Integrable (fun p ↦ p j * p k * maxwellian3D n₀ T p) ∧
        (∫ p, p j * p k * maxwellian3D n₀ T p) = if j = k then n₀ * T else 0) := by
  obtain ⟨hi0, hm0, hi1, hm1, hi2, hm2⟩ := gaussianPDFReal_moments hT
  have hvol : (volume : Measure (Fin 3 → ℝ)) = Measure.pi fun _ : Fin 3 ↦ volume := volume_pi
  have hprod_int : ∀ g : Fin 3 → ℝ → ℝ, (∀ i, Integrable (g i)) →
      Integrable (fun p : Fin 3 → ℝ ↦ n₀ * ∏ i : Fin 3, g i (p i)) := fun g hg ↦ by
    rw [hvol]; exact (Integrable.fintype_prod_dep hg).const_mul n₀
  refine ⟨?_, ?_, fun j ↦ ?_, fun j k ↦ ?_⟩
  · exact (hprod_int _ fun _ ↦ hi0).congr
      (Filter.Eventually.of_forall fun p ↦ (maxwellian3D_eq_prod_gaussianPDFReal n₀ hT p).symm)
  · rw [funext (maxwellian3D_eq_prod_gaussianPDFReal n₀ hT), integral_const_mul,
      integral_fintype_prod_volume_eq_pow, hm0]
    simp
  · let g : Fin 3 → ℝ → ℝ := fun i x ↦
      if i = j then x * gaussianPDFReal 0 T.toNNReal x else gaussianPDFReal 0 T.toNNReal x
    have hg : ∀ i, Integrable (g i) := fun i ↦ by dsimp [g]; split_ifs <;> assumption
    have hfun : (fun p : Fin 3 → ℝ ↦ p j * maxwellian3D n₀ T p) =
        fun p ↦ n₀ * ∏ i : Fin 3, g i (p i) := by
      ext p; rw [maxwellian3D_eq_prod_gaussianPDFReal n₀ hT p]
      fin_cases j <;> simp [g, Fin.prod_univ_three] <;> ring
    refine ⟨hfun ▸ hprod_int g hg, ?_⟩
    rw [hfun, integral_const_mul, integral_fintype_prod_volume_eq_prod]
    fin_cases j <;> simp [g, Fin.prod_univ_three, hm1]
  · let g : Fin 3 → ℝ → ℝ := fun i x ↦
      (if i = j then x else 1) * (if i = k then x else 1) * gaussianPDFReal 0 T.toNNReal x
    have hg : ∀ i, Integrable (g i) := fun i ↦ by
      dsimp [g]
      have hi2' : Integrable (fun x ↦ x * x * gaussianPDFReal 0 T.toNNReal x) := by
        simpa [sq] using hi2
      split_ifs <;> simp [hi0, hi1, hi2']
    have hfun : (fun p : Fin 3 → ℝ ↦ p j * p k * maxwellian3D n₀ T p) =
        fun p ↦ n₀ * ∏ i : Fin 3, g i (p i) := by
      ext p; rw [maxwellian3D_eq_prod_gaussianPDFReal n₀ hT p]
      fin_cases j <;> fin_cases k <;> simp [g, Fin.prod_univ_three] <;> ring
    refine ⟨hfun ▸ hprod_int g hg, ?_⟩
    rw [hfun, integral_const_mul, integral_fintype_prod_volume_eq_prod]
    have hm2' : (∫ x, x * x * gaussianPDFReal 0 T.toNNReal x) = T := by simpa [sq] using hm2
    fin_cases j <;> fin_cases k <;> simp [g, Fin.prod_univ_three, hm0, hm1, hm2']

private lemma integral_bumpOnTailMeasure3D {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ : Fin 3 → ℝ) {g : (Fin 3 → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_int : Integrable (fun p ↦ g p * maxwellian3D n₀ T p)) :
    (∫ p, g p ∂bumpOnTailMeasure3D n₀ T n₁ p₀) =
      (∫ p, g p * maxwellian3D n₀ T p) + n₁ * g p₀ := by
  rw [bumpOnTailMeasure3D_def]
  have hf_meas : Measurable (fun p ↦ ENNReal.ofReal (maxwellian3D n₀ T p)) := by
    have hm : Measurable (maxwellian3D n₀ T) := by rw [maxwellian3D_def]; fun_prop
    exact hm.ennreal_ofReal
  have hnn : ∀ p, 0 ≤ maxwellian3D n₀ T p := fun p ↦ by
    rw [maxwellian3D_eq_prod_gaussianPDFReal n₀ hT p]
    exact mul_nonneg hn₀ (Finset.prod_nonneg fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)
  have hlt_top : ∀ᵐ p : Fin 3 → ℝ, ENNReal.ofReal (maxwellian3D n₀ T p) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hwd_int : Integrable g
      (volume.withDensity fun p ↦ ENNReal.ofReal (maxwellian3D n₀ T p)) := by
    rw [integrable_withDensity_iff hf_meas hlt_top]
    exact hg_int.congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hnn p)])
  have hdir_int : Integrable g (ENNReal.ofReal n₁ • Measure.dirac p₀) :=
    (integrable_dirac (a := p₀) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hwd_int hdir_int,
    integral_withDensity_eq_integral_toReal_smul hf_meas hlt_top,
    integral_smul_measure, ENNReal.toReal_ofReal hn₁,
    integral_dirac' g p₀ hg_cont.measurable.stronglyMeasurable]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hnn p), smul_eq_mul, mul_comm])

/-- Initial kinetic energy `(3 / 2) n₀ T + (1 / 2) n₁ |p₀|²` of `bumpOnTailMeasure3D`, reducing to
the Gardner energy `(3 / 2) n₀ T` when the bump is moved to `p₀ = 0`. -/
theorem integral_kineticEnergy3D_bumpOnTail {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (p₀ : Fin 3 → ℝ) :
    (∫ p, kineticEnergy3D p ∂bumpOnTailMeasure3D n₀ T n₁ p₀) =
      (3 / 2) * n₀ * T + (1 / 2) * n₁ * ∑ i : Fin 3, p₀ i ^ 2 := by
  obtain ⟨_, _, _, hm2⟩ := maxwellian3D_moments (n₀ := n₀) hT
  have hk_cont : Continuous kineticEnergy3D := by rw [kineticEnergy3D_def]; fun_prop
  have heq : (fun p ↦ kineticEnergy3D p * maxwellian3D n₀ T p) =
      fun p ↦ ∑ i : Fin 3, (2⁻¹ : ℝ) * (p i * p i * maxwellian3D n₀ T p) := by
    ext p; simp only [kineticEnergy3D_apply, sq, div_eq_mul_inv, Fin.sum_univ_three]; ring
  have hg_int : Integrable (fun p ↦ kineticEnergy3D p * maxwellian3D n₀ T p) :=
    heq ▸ integrable_finsetSum Finset.univ fun i _ ↦ (hm2 i i).1.const_mul _
  rw [integral_bumpOnTailMeasure3D hn₀ hT hn₁ p₀ hk_cont hg_int, heq,
    integral_finsetSum Finset.univ (fun i _ ↦ (hm2 i i).1.const_mul _)]
  simp only [integral_const_mul, fun i ↦ (hm2 i i).2, ↓reduceIte, Fin.sum_univ_three,
    kineticEnergy3D_apply]
  ring

private lemma integral_kineticEnergy3D_map_affine {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (hsum : 0 < n₀ + n₁) (p₀ : Fin 3 → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) :
    let H₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      (n₀ * T) • 1 + (n₀ * n₁ / (n₀ + n₁)) • Matrix.of (fun i j ↦ p₀ i * p₀ j)
    let c₀ : Fin 3 → ℝ := (n₁ / (n₀ + n₁)) • p₀
    (∫ p, kineticEnergy3D p ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A *ᵥ q + b))) =
      (2⁻¹ : ℝ) * (A * H₃ * Aᵀ).trace +
        (n₀ + n₁) / 2 * ∑ i : Fin 3, ((A *ᵥ c₀) i + b i) ^ 2 := by
  intro H₃ c₀
  obtain ⟨hm0_i, hm0_v, hm1, hm2⟩ := maxwellian3D_moments (n₀ := n₀) hT
  have hcont_aff : Continuous (fun q : Fin 3 → ℝ ↦ A *ᵥ q + b) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' A)).add continuous_const
  have hcont_k : Continuous kineticEnergy3D := by rw [kineticEnergy3D_def]; fun_prop
  rw [integral_map hcont_aff.measurable.aemeasurable hcont_k.aestronglyMeasurable]
  have heq : (fun q ↦ kineticEnergy3D (A *ᵥ q + b) * maxwellian3D n₀ T q) =
      fun q ↦ (2⁻¹ : ℝ) * ∑ i : Fin 3,
        (((∑ j : Fin 3, ∑ k : Fin 3, A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) +
          (∑ j : Fin 3, 2 * b i * A i j * (q j * maxwellian3D n₀ T q))) +
          b i ^ 2 * maxwellian3D n₀ T q) := by
    ext q
    simp only [kineticEnergy3D_apply, Pi.add_apply, mulVec, dotProduct, div_eq_mul_inv,
      Fin.sum_univ_three]
    ring
  have hint_q : ∀ i : Fin 3, Integrable (fun q ↦
      ∑ j : Fin 3, ∑ k : Fin 3, A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hm2 j k).1.const_mul _
  have hint_l : ∀ i : Fin 3, Integrable (fun q ↦
      ∑ j : Fin 3, 2 * b i * A i j * (q j * maxwellian3D n₀ T q)) := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hm1 j).1.const_mul _
  have hint_ql : ∀ i : Fin 3, Integrable (fun q ↦
      (∑ j : Fin 3, ∑ k : Fin 3, A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) +
        (∑ j : Fin 3, 2 * b i * A i j * (q j * maxwellian3D n₀ T q))) := fun i ↦
    (hint_q i).add (hint_l i)
  have hint_qlc : ∀ i : Fin 3, Integrable (fun q ↦
      ((∑ j : Fin 3, ∑ k : Fin 3, A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) +
        (∑ j : Fin 3, 2 * b i * A i j * (q j * maxwellian3D n₀ T q))) +
        b i ^ 2 * maxwellian3D n₀ T q) := fun i ↦
    (hint_ql i).add (hm0_i.const_mul _)
  have hg_int : Integrable (fun q ↦ kineticEnergy3D (A *ᵥ q + b) * maxwellian3D n₀ T q) :=
    heq ▸ (integrable_finsetSum Finset.univ fun i _ ↦ hint_qlc i).const_mul _
  rw [integral_bumpOnTailMeasure3D (g := fun q ↦ kineticEnergy3D (A *ᵥ q + b))
      hn₀ hT hn₁ p₀ (hcont_k.comp hcont_aff) hg_int, heq,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_qlc i]
  have hterm : ∀ i : Fin 3,
      (∫ q, ((∑ j : Fin 3, ∑ k : Fin 3, A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) +
        (∑ j : Fin 3, 2 * b i * A i j * (q j * maxwellian3D n₀ T q))) +
        b i ^ 2 * maxwellian3D n₀ T q) =
        n₀ * T * (∑ j : Fin 3, A i j ^ 2) + b i ^ 2 * n₀ := fun i ↦ by
    rw [integral_add (hint_ql i) (hm0_i.const_mul _), integral_add (hint_q i) (hint_l i),
      integral_finsetSum Finset.univ (fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ (hm2 j k).1.const_mul _),
      integral_finsetSum Finset.univ (fun j _ ↦ (hm1 j).1.const_mul _)]
    have hq_i : (∑ j : Fin 3, ∫ q, ∑ k : Fin 3,
        A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) =
        n₀ * T * ∑ j : Fin 3, A i j ^ 2 := by
      have hs : ∀ j : Fin 3, (∫ q, ∑ k : Fin 3,
          A i j * A i k * (q j * q k * maxwellian3D n₀ T q)) = A i j ^ 2 * (n₀ * T) := fun j ↦ by
        rw [integral_finsetSum Finset.univ (fun k _ ↦ (hm2 j k).1.const_mul _)]
        simp only [integral_const_mul, (hm2 j _).2, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, sq]
      rw [Finset.sum_congr rfl fun j _ ↦ hs j, ← Finset.sum_mul, mul_comm]
    have hl_i : (∑ j : Fin 3, ∫ q, 2 * b i * A i j * (q j * maxwellian3D n₀ T q)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (hm1 j).2, mul_zero]
    rw [hq_i, hl_i, add_zero, integral_const_mul, hm0_v]
  simp only [hterm]
  dsimp [H₃, c₀, kineticEnergy3D]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.transpose_apply,
    Pi.smul_apply, mulVec, dotProduct, smul_eq_mul, Fin.sum_univ_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, h02, h12, h20, h21]
  field_simp [hsum.ne']; ring

/-- Minimizing the 3D kinetic energy over shifts `p ↦ p + δ • p₀` along `p₀` yields
`(3 / 2) n₀ T + (n₀ n₁ / (2 (n₀ + n₁))) |p₀|²` at `δ = -n₁ / (n₀ + n₁)`. -/
theorem iInf_kineticEnergy3D_map_shift_along {n₀ T n₁ : ℝ} (hn₀ : 0 ≤ n₀) (hT : 0 < T)
    (hn₁ : 0 ≤ n₁) (hsum : 0 < n₀ + n₁) (p₀ : Fin 3 → ℝ) :
    (⨅ δ : ℝ, ∫ p, kineticEnergy3D p
      ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun p ↦ p + δ • p₀))) =
      (3 / 2) * n₀ * T + n₀ * n₁ / (2 * (n₀ + n₁)) * ∑ i : Fin 3, p₀ i ^ 2 := by
  let r2 : ℝ := ∑ i : Fin 3, p₀ i ^ 2
  have heval (δ : ℝ) :
      (∫ p, kineticEnergy3D p ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun p ↦ p + δ • p₀))) =
        ((3 / 2) * n₀ * T + n₀ * n₁ / (2 * (n₀ + n₁)) * r2) +
          (n₀ + n₁) / 2 * (δ + n₁ / (n₀ + n₁)) ^ 2 * r2 := by
    have h1 := integral_kineticEnergy3D_map_affine hn₀ hT hn₁ hsum p₀ 1 (δ • p₀)
    rw [show (fun q : Fin 3 → ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ q + δ • p₀) =
      fun p ↦ p + δ • p₀ by ext q i; simp] at h1
    rw [h1]
    dsimp [r2]
    simp only [one_mul, transpose_one, mul_one, one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, ↓reduceIte, Fin.sum_univ_three]
    field_simp [hsum.ne']; ring
  have hr2 : 0 ≤ r2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  apply le_antisymm
  · refine ciInf_le_of_le ?_ (-n₁ / (n₀ + n₁)) ?_
    · refine ⟨(3 / 2) * n₀ * T + n₀ * n₁ / (2 * (n₀ + n₁)) * r2, ?_⟩
      rintro _ ⟨δ, rfl⟩
      dsimp only
      rw [heval δ]
      linarith [show 0 ≤ (n₀ + n₁) / 2 * (δ + n₁ / (n₀ + n₁)) ^ 2 * r2 by positivity]
    · rw [heval, show -n₁ / (n₀ + n₁) + n₁ / (n₀ + n₁) = 0 by ring]; linarith
  · refine le_ciInf fun δ ↦ ?_
    rw [heval δ]
    linarith [show 0 ≤ (n₀ + n₁) / 2 * (δ + n₁ / (n₀ + n₁)) ^ 2 * r2 by positivity]

private lemma det_smul_one_add_rankOne (c d : ℝ) (v : Fin 3 → ℝ) :
    (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) + d • Matrix.of (fun i j ↦ v i * v j)).det =
      c ^ 2 * (c + d * ∑ i : Fin 3, v i ^ 2) := by
  rw [Matrix.det_fin_three, Fin.sum_univ_three]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    Fin.isValue, zero_ne_one, one_ne_zero, h02, h12, h20, h21, ↓reduceIte]
  ring

/-- Optimal affine volume-preserving (`SL(3, ℝ)`) energy of the 3D bump-on-tail measure achieved
by shifting to zero net momentum and squeezing along `p₀` while uniformly expanding the orthogonal
plane, together with strict intermediate bounds between the nonlinear Gardner energy `(3 / 2) n₀ T`
and the pure-shift energy whenever `0 < n₀`, `0 < T`, `0 < n₁`, and `p₀ ≠ 0`. -/
theorem iInf_kineticEnergy3D_affine_specialLinear {n₀ T n₁ : ℝ} (hn₀ : 0 < n₀) (hT : 0 < T)
    (hn₁ : 0 < n₁) {p₀ : Fin 3 → ℝ} (hp₀ : p₀ ≠ 0) :
    let r2 := ∑ i : Fin 3, p₀ i ^ 2
    let E_opt := (3 / 2) * (n₀ * T) ^ ((2 : ℝ) / 3) *
      (n₀ * T + n₀ * n₁ / (n₀ + n₁) * r2) ^ ((1 : ℝ) / 3)
    (⨅ (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ),
      ∫ p, kineticEnergy3D p
        ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A.1 *ᵥ q + b))) = E_opt ∧
      (3 / 2) * n₀ * T < E_opt ∧
      E_opt < (3 / 2) * n₀ * T + n₀ * n₁ / (2 * (n₀ + n₁)) * r2 := by
  intro r2 E_opt
  have hsum : 0 < n₀ + n₁ := by linarith
  have hr2_pos : 0 < r2 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hp₀
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  let β : ℝ := n₀ * T
  let γ : ℝ := n₀ * n₁ / (n₀ + n₁)
  let α : ℝ := β + γ * r2
  have hβ : 0 < β := mul_pos hn₀ hT
  have hγ : 0 < γ := div_pos (mul_pos hn₀ hn₁) hsum
  have hα : 0 < α := by dsimp [α]; positivity
  have hβα : β < α := by dsimp [α]; linarith [mul_pos hγ hr2_pos]
  let Pmat : Matrix (Fin 3) (Fin 3) ℝ := r2⁻¹ • Matrix.of (fun i j ↦ p₀ i * p₀ j)
  have hP_symm : Pmatᵀ = Pmat := by ext i j; simp [Pmat, mul_comm]
  have hP_sq : Pmat * Pmat = Pmat := by
    ext i j
    simp only [Pmat, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hsum_r2 : (∑ k : Fin 3, r2⁻¹ * (p₀ i * p₀ k) * (r2⁻¹ * (p₀ k * p₀ j))) =
        r2⁻¹ * (p₀ i * p₀ j) * (r2⁻¹ * ∑ k : Fin 3, p₀ k ^ 2) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_r2, show (∑ k : Fin 3, p₀ k ^ 2) = r2 from rfl, inv_mul_cancel₀ hr2_pos.ne', mul_one]
  have hP_tr : Pmat.trace = 1 := by
    simp only [Pmat, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ← Finset.mul_sum, ← sq]
    exact inv_mul_cancel₀ hr2_pos.ne'
  let H₃ : Matrix (Fin 3) (Fin 3) ℝ := β • 1 + γ • Matrix.of (fun i j ↦ p₀ i * p₀ j)
  have hH₃_eq : H₃ = β • (1 - Pmat) + α • Pmat := by
    ext i j
    simp only [H₃, Pmat, α, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    field_simp [hr2_pos.ne']; ring
  have hH₃_psd : H₃.PosSemidef := by
    refine (Matrix.PosSemidef.one.smul hβ.le).add (Matrix.PosSemidef.smul ?_ hγ.le)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp [mul_comm], fun x ↦ ?_⟩
    rw [star_trivial, show dotProduct x (Matrix.of (fun i j ↦ p₀ i * p₀ j) *ᵥ x) =
      (dotProduct p₀ x) ^ 2 by simp [dotProduct, mulVec, Fin.sum_univ_three]; ring]
    exact sq_nonneg _
  have hH₃_det : H₃.det = β ^ 2 * α := det_smul_one_add_rankOne β γ p₀
  have h_lower (A : Matrix.SpecialLinearGroup (Fin 3) ℝ) (b : Fin 3 → ℝ) :
      E_opt ≤ ∫ p, kineticEnergy3D p
        ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A.1 *ᵥ q + b)) := by
    rw [integral_kineticEnergy3D_map_affine hn₀.le hT hn₁.le hsum p₀ A.1 b]
    let M : Matrix (Fin 3) (Fin 3) ℝ := A.1 * H₃ * A.1ᵀ
    have hM_psd : M.PosSemidef := by
      simpa only [M, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hH₃_psd.mul_mul_conjTranspose_same A.1
    have hM_det : M.det = β ^ 2 * α := by
      dsimp [M]; rw [det_mul, det_mul, det_transpose, A.2, hH₃_det]; ring
    have hamgm := hM_psd.det_le_trace_div_card_pow
    rw [Fintype.card_fin, hM_det] at hamgm
    have hpow := Real.rpow_le_rpow (by positivity) hamgm (by positivity : (0 : ℝ) ≤ 1 / 3)
    have hrhs : ((M.trace / (3 : ℕ)) ^ 3) ^ ((1 : ℝ) / 3) = M.trace / 3 := by
      rw [← Real.rpow_natCast (M.trace / (3 : ℕ)) 3,
        ← Real.rpow_mul (div_nonneg hM_psd.trace_nonneg (by norm_num))]
      norm_num
    have hlhs : (β ^ 2 * α) ^ ((1 : ℝ) / 3) = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
      rw [Real.mul_rpow (by positivity) hα.le, ← Real.rpow_natCast β 2, ← Real.rpow_mul hβ.le]
      norm_num
    rw [hrhs, hlhs] at hpow
    have hsh : 0 ≤ (n₀ + n₁) / 2 *
        ∑ i : Fin 3, ((A.1 *ᵥ ((n₁ / (n₀ + n₁)) • p₀)) i + b i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [E_opt, α, β, γ] at hpow ⊢
    linarith
  let lam : ℝ := (α / β) ^ ((1 : ℝ) / 6)
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hα hβ) _
  let A_mat : Matrix (Fin 3) (Fin 3) ℝ := lam • (1 - Pmat) + (lam⁻¹ ^ 2) • Pmat
  have hA_symm : A_matᵀ = A_mat := by
    simp only [A_mat, transpose_add, transpose_smul, transpose_sub, transpose_one, hP_symm]
  have hA_det : A_mat.det = 1 := by
    have heq : A_mat = lam • 1 + ((lam⁻¹ ^ 2 - lam) * r2⁻¹) •
        Matrix.of (fun i j ↦ p₀ i * p₀ j) := by
      ext i j
      simp only [A_mat, Pmat, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq, det_smul_one_add_rankOne, show (∑ i : Fin 3, p₀ i ^ 2) = r2 from rfl]
    field_simp [hlam.ne', hr2_pos.ne']; ring
  let A_opt : Matrix.SpecialLinearGroup (Fin 3) ℝ := ⟨A_mat, hA_det⟩
  let b_opt : Fin 3 → ℝ := -(A_mat *ᵥ ((n₁ / (n₀ + n₁)) • p₀))
  have h_achieve : (∫ p, kineticEnergy3D p
      ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A_opt.1 *ᵥ q + b_opt))) = E_opt := by
    rw [integral_kineticEnergy3D_map_affine hn₀.le hT hn₁.le hsum p₀ A_opt.1 b_opt]
    have hb0 : ∀ i, (A_opt.1 *ᵥ ((n₁ / (n₀ + n₁)) • p₀)) i + b_opt i = 0 := fun i ↦ by
      simp [A_opt, b_opt]
    simp only [hb0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero, add_zero]
    have hprod : A_mat * H₃ * A_matᵀ =
        (lam ^ 2 * β) • (1 - Pmat) + (lam⁻¹ ^ 4 * α) • Pmat := by
      have hQ_sq : (1 - Pmat) * (1 - Pmat) = 1 - Pmat := by
        simp [mul_sub, sub_mul, hP_sq]
      have hQP : (1 - Pmat) * Pmat = 0 := by rw [sub_mul, one_mul, hP_sq, sub_self]
      have hPQ : Pmat * (1 - Pmat) = 0 := by rw [mul_sub, mul_one, hP_sq, sub_self]
      have h1 : A_mat * H₃ = (lam * β) • (1 - Pmat) + (lam⁻¹ ^ 2 * α) • Pmat := by
        rw [hH₃_eq]
        simp only [A_mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hQ_sq, hQP, hPQ,
          hP_sq, smul_zero, add_zero, zero_add, smul_smul]
        simp_rw [mul_comm β lam, mul_comm α (lam⁻¹ ^ 2)]
      rw [hA_symm, h1]
      simp only [A_mat, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hQ_sq, hQP, hPQ,
        hP_sq, smul_zero, add_zero, zero_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    change (2⁻¹ : ℝ) * (A_mat * H₃ * A_matᵀ).trace = E_opt
    rw [hprod, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, Fintype.card_fin, hP_tr]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    have hlam2 : lam ^ 2 * β = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
      calc lam ^ 2 * β
          = ((α / β) ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) * β := rfl
        _ = (α / β) ^ ((1 : ℝ) / 3) * β := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (div_nonneg hα.le hβ.le)]; norm_num
        _ = α ^ ((1 : ℝ) / 3) * (β ^ (-(1 : ℝ) / 3) * β ^ (1 : ℝ)) := by
            rw [Real.div_rpow hα.le hβ.le, div_eq_mul_inv,
              show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hβ.le, Real.rpow_one,
              mul_assoc]
        _ = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hβ, show -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 by norm_num, mul_comm]
    have hlam4 : lam⁻¹ ^ 4 * α = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
      calc lam⁻¹ ^ 4 * α
          = (((α / β) ^ ((1 : ℝ) / 6)) ^ (4 : ℕ))⁻¹ * α := by rw [inv_pow]
        _ = ((α / β) ^ ((2 : ℝ) / 3))⁻¹ * α := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (div_nonneg hα.le hβ.le)]; norm_num
        _ = β ^ ((2 : ℝ) / 3) * (α ^ (-(2 : ℝ) / 3) * α ^ (1 : ℝ)) := by
            rw [Real.div_rpow hα.le hβ.le, inv_div, div_eq_mul_inv,
              show -(2 : ℝ) / 3 = -((2 : ℝ) / 3) by ring, Real.rpow_neg hα.le, Real.rpow_one,
              mul_assoc]
        _ = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hα, show -(2 : ℝ) / 3 + 1 = (1 : ℝ) / 3 by norm_num]
    dsimp only [E_opt, α, β, γ] at hlam2 hlam4 ⊢
    linarith [hlam2, hlam4]
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · have houter : BddBelow (Set.range fun A : Matrix.SpecialLinearGroup (Fin 3) ℝ ↦
          ⨅ b : Fin 3 → ℝ, ∫ p, kineticEnergy3D p
            ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A.1 *ᵥ q + b))) :=
        ⟨E_opt, by rintro _ ⟨A, rfl⟩; exact le_ciInf fun b ↦ h_lower A b⟩
      have hinner : BddBelow (Set.range fun b : Fin 3 → ℝ ↦
          ∫ p, kineticEnergy3D p
            ∂((bumpOnTailMeasure3D n₀ T n₁ p₀).map (fun q ↦ A_opt.1 *ᵥ q + b))) :=
        ⟨E_opt, by rintro _ ⟨b, rfl⟩; exact h_lower A_opt b⟩
      exact (ciInf_le houter A_opt).trans ((ciInf_le hinner b_opt).trans_eq h_achieve)
    · exact le_ciInf fun A ↦ le_ciInf fun b ↦ h_lower A b
  · have hlt : β ^ ((1 : ℝ) / 3) < α ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow hβ.le hβα (by positivity)
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos (by positivity : (0 : ℝ) < 3 / 2)
      (Real.rpow_pos_of_pos hβ ((2 : ℝ) / 3)))
    have hβ1 : (3 / 2) * β ^ ((2 : ℝ) / 3) * β ^ ((1 : ℝ) / 3) = (3 / 2) * n₀ * T := by
      rw [mul_assoc, ← Real.rpow_add hβ, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one]
      dsimp only [β]; ring
    dsimp only [E_opt, α, β, γ] at hmul hβ1 ⊢
    linarith
  · let x : ℝ := (α / β) ^ ((1 : ℝ) / 3)
    have hx_gt : 1 < x := by
      calc (1 : ℝ) = 1 ^ ((1 : ℝ) / 3) := (Real.one_rpow _).symm
        _ < (α / β) ^ ((1 : ℝ) / 3) :=
            Real.rpow_lt_rpow zero_le_one ((one_lt_div hβ).mpr hβα) (by positivity)
    have hx3 : x ^ 3 = α / β := by
      dsimp [x]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg hα.le hβ.le),
        show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hpoly : 0 < x ^ 3 + 2 - 3 * x := by
      rw [show x ^ 3 + 2 - 3 * x = (x - 1) ^ 2 * (x + 2) by ring]
      exact mul_pos (sq_pos_of_pos (sub_pos.mpr hx_gt)) (by linarith)
    rw [hx3] at hpoly
    have hmulβ := mul_lt_mul_of_pos_left hpoly (half_pos hβ)
    have h1 : β / 2 * (α / β + 2 - 3 * x) = (2 * β + α) / 2 - (3 / 2) * β * x := by
      field_simp [hβ.ne']; ring
    have h2 : β * x = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
      calc β * x
          = β ^ (1 : ℝ) * (α ^ ((1 : ℝ) / 3) * β ^ (-(1 : ℝ) / 3)) := by
              dsimp only [x]
              rw [Real.rpow_one, Real.div_rpow hα.le hβ.le, div_eq_mul_inv,
                show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg hβ.le]
        _ = (β ^ (1 : ℝ) * β ^ (-(1 : ℝ) / 3)) * α ^ ((1 : ℝ) / 3) := by ring
        _ = β ^ ((2 : ℝ) / 3) * α ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_add hβ, show (1 : ℝ) + -(1 : ℝ) / 3 = (2 : ℝ) / 3 by norm_num]
    have h3 : (2 * β + α) / 2 = (3 / 2) * n₀ * T + n₀ * n₁ / (2 * (n₀ + n₁)) * r2 := by
      dsimp only [α, β, γ]
      field_simp [hsum.ne']; ring
    dsimp only [E_opt, α, β, γ] at hmulβ h1 h2 h3 ⊢
    linarith [hmulβ, h1, h2, h3]

end Papers.arxiv_2503_07965
