module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marta Pérez-Casany, Ariel Duarte-López, and
   Jordi Valero, "Exploring the Zipf Distribution Through the Lens of Mixtures", arXiv:2511.11530
   (v1), https://arxiv.org/abs/2511.11530v1. Original paper copyright (c) 2025 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2511_11530/README.md.
-/

public import Papers.arxiv_2511_11530.ShiftedGeometricMZTP
public import Papers.arxiv_2511_11530.ZipfAnalytic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Geometric.Measurability

/-!
# Section 3 & Appendix A.1: The Zipf Distribution as a Mixture of Geometric Distributions

Formalization of Theorem 1 (`\label{prop:teo-geozipf}`, lines 237–269) and Appendix A.1
(`\label{app_proof}`, lines 399–416) from Marta Pérez-Casany, Ariel Duarte-López, and Jordi
Valero, *Exploring the Zipf Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`),
building on the shifted geometric and Valero et al. (2022) Theorem 3 module
`Papers.arxiv_2511_11530.ShiftedGeometricMZTP`.

## Main declarations

- **Zipf distribution as a geometric mixture (`s = -log(1 - p)` parametrization)**:
  - `Papers.arxiv_2511_11530.zipfGeomMixDensity`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensity_def`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensity_of_pos`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensity_of_nonpos`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensity_nonneg`,
    `Papers.arxiv_2511_11530.measurable_zipfGeomMixDensity`,
    `Papers.arxiv_2511_11530.zipfGeomMixMeasure`,
    `Papers.arxiv_2511_11530.zipfGeomMixMeasure_def`,
    `Papers.arxiv_2511_11530.integrableOn_zipfGeomMixDensity`,
    `Papers.arxiv_2511_11530.integral_zipfGeomMixDensity_eq_one`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipfGeomMixMeasure`,
    `Papers.arxiv_2511_11530.zipfGeomMixMeasure_singleton_zero`:
    mixing density `f(s; α)` on `(0, ∞)` and probability normalization via the boundary
    Bose--Einstein integral `Complex.boseEinsteinIntegral_one_eq_riemannZeta`.
  - `Papers.arxiv_2511_11530.integrableOn_geom_pmf_mul_zipfGeomMixDensity`,
    `Papers.arxiv_2511_11530.zipf_pmf_eq_integral_geom_pmf`,
    `Papers.arxiv_2511_11530.integrableOn_geom_pgf_mul_zipfGeomMixDensity`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_boseEinstein_integral_form`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_integral_geom_pgf`,
    `Papers.arxiv_2511_11530.pgf_bind_zipfGeomMixMeasure_shiftedGeometricMeasure`,
    `Papers.arxiv_2511_11530.zipfMeasure_eq_bind_shiftedGeometricMeasure`:
    PMF proof (Appendix A.1), PGF proof (Section 3), and measure-level mixture identity for
    `1 < α`.
- **Success-probability parametrization (`p ∈ (0, 1)`)**:
  - `Papers.arxiv_2511_11530.zipfGeomMixDensityP`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensityP_def`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensityP_of_mem`,
    `Papers.arxiv_2511_11530.zipfGeomMixDensityP_nonneg`,
    `Papers.arxiv_2511_11530.measurable_zipfGeomMixDensityP`,
    `Papers.arxiv_2511_11530.zipfGeomMixMeasureP`,
    `Papers.arxiv_2511_11530.zipfGeomMixMeasureP_def`,
    `Papers.arxiv_2511_11530.integrableOn_zipfGeomMixDensityP`,
    `Papers.arxiv_2511_11530.integral_Ioo_zipfGeomMixDensityP_eq_one`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipfGeomMixMeasureP`,
    `Papers.arxiv_2511_11530.zipf_pmf_eq_integral_geom_pmf_p`,
    `Papers.arxiv_2511_11530.zipfMeasure_eq_bind_shiftedGeometricMeasure_p`:
    change of variables `s = -log (1 - p)` on `(0, 1)`, normalization, PMF identity, and
    measure-level mixture identity.
- **Statement discrepancy and repaired PGF integral**:
  - `Papers.arxiv_2511_11530.zipfEq12PrintedExpr`,
    `Papers.arxiv_2511_11530.zipfEq12PrintedExpr_def`,
    `Papers.arxiv_2511_11530.zipf_eq12_repaired`,
    `Papers.arxiv_2511_11530.erratum_eq12_line255_counterexample`:
    exact counterexample at `α = 3, z = 1 / 2` and repaired identity with `(Real.Gamma α)⁻¹`.
- **Concrete benchmark witness**:
  - `Papers.arxiv_2511_11530.zipf_two_geometric_mixture_witness`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`):
  - Main geometric-mixture statement `\label{prop:teo-geozipf}` and density
    `\label{eq:mixinggeozipf}` (lines 237–243), PGF proof `\label{eq:formula1}` & `\label{eq:lio1}`
    (lines 245–260, 297–299): `zipfGeomMixDensity`, `zipfGeomMixMeasure`,
    `integral_zipfGeomMixDensity_eq_one`, `isProbabilityMeasure_zipfGeomMixMeasure`,
    `zipf_pgf_eq_integral_geom_pgf`, `zipf_pgf_eq_boseEinstein_integral_form`,
    `zipfMeasure_eq_bind_shiftedGeometricMeasure`.
  - Appendix A.1 PMF proof `\label{eq:altproofT1}` (lines 399–416):
    `zipf_pmf_eq_integral_geom_pmf`.
  - `p`-parametrization of the mixing density (Figure `\label{fig:mixingDist}`, line 262):
    `zipfGeomMixDensityP`, `zipfGeomMixMeasureP`, `integral_Ioo_zipfGeomMixDensityP_eq_one`,
    `isProbabilityMeasure_zipfGeomMixMeasureP`, `zipf_pmf_eq_integral_geom_pmf_p`,
    `zipfMeasure_eq_bind_shiftedGeometricMeasure_p`.

## Formalization notes

- **Section 3, Eq. (12), line 255 (`\label{eq:formula1}`, `arXiv:2511.11530v1`)**: The middle
  equality in `\label{eq:formula1}` drops the factor `1 / Γ(α)`, printing
  `1 / ζ(α) * ∫₀^∞ s ^ (α - 1) / (e ^ s / z - 1) ds` instead of
  `1 / (ζ(α) * Γ(α)) * ∫₀^∞ s ^ (α - 1) / (e ^ s / z - 1) ds`. At `α = 3` and `z = 1 / 2`,
  `Γ(3) = 2`, so the printed expression `zipfEq12PrintedExpr 3 (1 / 2)` equals twice the actual
  Zipf PGF (`erratum_eq12_line255_counterexample`). The repaired identity `zipf_eq12_repaired` holds
  for all `1 < α`, `|z| < 1`, and `z ≠ 0`, while the numerator-cleared form
  `zipf_pgf_eq_boseEinstein_integral_form` also covers `z = 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_11530

/-! ### Theorem 1: The Zipf Distribution as a Mixture of Geometric Distributions -/

/-- Mixing density `f(s; α)` on `(0, ∞)` representing `zipfMeasure α` as a mixture of shifted
geometric distributions in `s = -log (1 - p)`. -/
def zipfGeomMixDensity (α s : ℝ) : ℝ :=
  if 0 < s then s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α) else 0

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfGeomMixDensity`. -/
lemma zipfGeomMixDensity_def (α s : ℝ) :
    zipfGeomMixDensity α s =
      if 0 < s then s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α)
      else 0 :=
  rfl

/-- Evaluation of `zipfGeomMixDensity α s` for `0 < s`. -/
lemma zipfGeomMixDensity_of_pos (α : ℝ) {s : ℝ} (hs : 0 < s) :
    zipfGeomMixDensity α s =
      s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α) := by
  simp [zipfGeomMixDensity_def, hs]

/-- Evaluation of `zipfGeomMixDensity α s` for `s ≤ 0`. -/
lemma zipfGeomMixDensity_of_nonpos (α : ℝ) {s : ℝ} (hs : s ≤ 0) :
    zipfGeomMixDensity α s = 0 := by
  simp [zipfGeomMixDensity_def, hs.not_gt]

/-- Nonnegativity of `zipfGeomMixDensity α s` when `1 < α`. -/
lemma zipfGeomMixDensity_nonneg {α : ℝ} (hα : 1 < α) (s : ℝ) : 0 ≤ zipfGeomMixDensity α s := by
  by_cases hs : 0 < s
  · rw [zipfGeomMixDensity_of_pos α hs]
    have hζ : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
    have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (zero_lt_one.trans hα)
    have hexp : 0 < Real.exp s - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)
    positivity
  · rw [zipfGeomMixDensity_of_nonpos α (not_lt.mp hs)]

/-- Measurability of `s ↦ zipfGeomMixDensity α s`. -/
@[fun_prop]
theorem measurable_zipfGeomMixDensity (α : ℝ) : Measurable (zipfGeomMixDensity α) := by
  simp_rw [funext (zipfGeomMixDensity_def α)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Mixing measure on `ℝ≥0` associated with `zipfGeomMixDensity α`. -/
def zipfGeomMixMeasure (α : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    fun s ↦ ENNReal.ofReal (zipfGeomMixDensity α s)).map Real.toNNReal

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfGeomMixMeasure`. -/
lemma zipfGeomMixMeasure_def (α : ℝ) :
    zipfGeomMixMeasure α =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        fun s ↦ ENNReal.ofReal (zipfGeomMixDensity α s)).map Real.toNNReal :=
  rfl

private lemma ofReal_zipfBoseEinsteinOneKernel {α s : ℝ} (hs : 0 < s) :
    ((s ^ (α - 1) / (Real.exp s - 1) : ℝ) : ℂ) =
      (s : ℂ) ^ ((α : ℂ) - 1) * 1 / (Complex.exp (s : ℂ) - 1) := by
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one,
    Complex.ofReal_cpow hs.le, mul_one]
  push_cast
  rfl

private lemma integrableOn_zipfBoseEinsteinOneKernel {α : ℝ} (hα : 1 < α) :
    IntegrableOn (fun s : ℝ ↦ s ^ (α - 1) / (Real.exp s - 1)) (Set.Ioi (0 : ℝ)) := by
  have hc := Complex.integrableOn_boseEinsteinKernel_one (α := (α : ℂ)) (by simpa using hα)
  have hre : IntegrableOn
      (fun s : ℝ ↦ ((s : ℂ) ^ ((α : ℂ) - 1) * 1 / (Complex.exp (s : ℂ) - 1)).re)
      (Set.Ioi (0 : ℝ)) :=
    Complex.reCLM.integrable_comp hc
  refine hre.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← ofReal_zipfBoseEinsteinOneKernel (Set.mem_Ioi.mp hs), Complex.ofReal_re]

/-- Integrability of `zipfGeomMixDensity α` on `(0, ∞)` for `1 < α`. -/
theorem integrableOn_zipfGeomMixDensity {α : ℝ} (hα : 1 < α) :
    IntegrableOn (zipfGeomMixDensity α) (Set.Ioi (0 : ℝ)) := by
  have hζ_ne : (riemannZeta α).re ≠ 0 :=
    (zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)).ne'
  have hΓ_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (zero_lt_one.trans hα)).ne'
  refine IntegrableOn.congr_fun
    ((integrableOn_zipfBoseEinsteinOneKernel hα).const_mul ((riemannZeta α).re * Real.Gamma α)⁻¹)
    (fun s hs ↦ ?_) measurableSet_Ioi
  have hexp_ne : Real.exp s - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hs))).ne'
  rw [zipfGeomMixDensity_of_pos α (Set.mem_Ioi.mp hs)]
  field_simp [hζ_ne, hΓ_ne, hexp_ne]

/-- For `1 < α`, `zipfGeomMixDensity α` integrates to `1` over `(0, ∞)`. -/
theorem integral_zipfGeomMixDensity_eq_one {α : ℝ} (hα : 1 < α) :
    ∫ s in Set.Ioi (0 : ℝ), zipfGeomMixDensity α s = 1 := by
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (zero_lt_one.trans hα)
  have hfR := integrableOn_zipfBoseEinsteinOneKernel hα
  have hbe := Complex.boseEinsteinIntegral_one_eq_riemannZeta (α := (α : ℂ)) (by simpa using hα)
  rw [Complex.boseEinsteinIntegral_def, Complex.Gamma_ofReal] at hbe
  have hcomm := Complex.ofRealCLM.integral_comp_comm hfR
  simp only [Complex.ofRealCLM_apply] at hcomm
  have hc_int : ∫ s in Set.Ioi (0 : ℝ),
      (s : ℂ) ^ ((α : ℂ) - 1) * 1 / (Complex.exp (s : ℂ) - 1) =
      ((∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - 1) : ℝ) : ℂ) := by
    rw [← hcomm]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      (ofReal_zipfBoseEinsteinOneKernel (Set.mem_Ioi.mp hs)).symm
  rw [hc_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at hbe
  have hre : (Real.Gamma α)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - 1) =
      (riemannZeta α).re := by
    simpa [Complex.ofReal_re] using congrArg Complex.re hbe
  have hcongr : Set.EqOn (zipfGeomMixDensity α)
      (fun s : ℝ ↦ ((riemannZeta α).re * Real.Gamma α)⁻¹ * (s ^ (α - 1) / (Real.exp s - 1)))
      (Set.Ioi (0 : ℝ)) := fun s hs ↦ by
    have hexp_ne : Real.exp s - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hs))).ne'
    rw [zipfGeomMixDensity_of_pos α (Set.mem_Ioi.mp hs)]
    field_simp [hexp_ne, hζ_pos.ne', hΓ_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hint_eq : ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - 1) =
      Real.Gamma α * (riemannZeta α).re := by
    calc ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - 1)
        = Real.Gamma α * ((Real.Gamma α)⁻¹ *
            ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - 1)) := by
          field_simp [hΓ_pos.ne']
      _ = Real.Gamma α * (riemannZeta α).re := by rw [hre]
  rw [hint_eq]
  field_simp [hζ_pos.ne', hΓ_pos.ne']

/-- For `1 < α`, `zipfGeomMixMeasure α` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_zipfGeomMixMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (zipfGeomMixMeasure α) := by
  refine ⟨?_⟩
  rw [zipfGeomMixMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_zipfGeomMixDensity hα
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] zipfGeomMixDensity α :=
    ae_of_all _ (zipfGeomMixDensity_nonneg hα)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_zipfGeomMixDensity_eq_one hα,
    ENNReal.ofReal_one]

/-- Every `zipfGeomMixMeasure α` assigns zero mass to `{0}`. -/
@[simp]
theorem zipfGeomMixMeasure_singleton_zero (α : ℝ) : zipfGeomMixMeasure α {0} = 0 := by
  rw [zipfGeomMixMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hpre : Real.toNNReal ⁻¹' {(0 : ℝ≥0)} = Set.Iic (0 : ℝ) := by
    ext x
    simp
  rw [hpre, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi]
  simp

private lemma integral_zipfGeomMixMeasure_eq_integral_Ioi {α : ℝ} (hα : 1 < α) {g : ℝ≥0 → ℝ}
    (hg : Measurable g) :
    ∫ s : ℝ≥0, g s ∂(zipfGeomMixMeasure α) =
      ∫ s in Set.Ioi (0 : ℝ), g (Real.toNNReal s) * zipfGeomMixDensity α s := by
  rw [zipfGeomMixMeasure_def, integral_map (by fun_prop) hg.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_zipfGeomMixDensity α).aemeasurable
      (ae_of_all _ (zipfGeomMixDensity_nonneg hα))]
  simp only [smul_eq_mul, mul_comm]

private lemma geom_pmf_mul_zipfGeomMixDensity_eq {α : ℝ} (hα : 1 < α) (x : ℕ) {s : ℝ}
    (hs : 0 < s) :
    (Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s))) * zipfGeomMixDensity α s =
      ((riemannZeta α).re * Real.Gamma α)⁻¹ * (s ^ (α - 1) * Real.exp (-((x : ℝ) * s))) := by
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (zero_lt_one.trans hα)
  have hexp_ne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have he1 : Real.exp (-s * ((x : ℝ) - 1)) = Real.exp (-((x : ℝ) * s)) * Real.exp s := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp s * (1 - Real.exp (-s)) = Real.exp s - 1 := by
    rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [zipfGeomMixDensity_of_pos α hs]
  calc (Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s))) *
        (s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α))
      = (Real.exp (-((x : ℝ) * s)) * (Real.exp s * (1 - Real.exp (-s)))) *
          (s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α)) := by
        rw [he1]; ring
    _ = (Real.exp (-((x : ℝ) * s)) * (Real.exp s - 1)) *
          (s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α)) := by
        rw [he2]
    _ = ((riemannZeta α).re * Real.Gamma α)⁻¹ * (s ^ (α - 1) * Real.exp (-((x : ℝ) * s))) := by
        field_simp [hexp_ne, hζ_pos.ne', hΓ_pos.ne']

/-- Integrability on `(0, ∞)` of the shifted geometric PMF kernel weighted by
`zipfGeomMixDensity α` for `1 < α` and `1 ≤ x`. -/
theorem integrableOn_geom_pmf_mul_zipfGeomMixDensity {α : ℝ} (hα : 1 < α) {x : ℕ}
    (hx : 1 ≤ x) :
    IntegrableOn
      (fun s : ℝ ↦ (Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s))) *
        zipfGeomMixDensity α s)
      (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (zero_lt_one.trans hα)
      (Nat.cast_pos.mpr hx)).const_mul ((riemannZeta α).re * Real.Gamma α)⁻¹)
    (fun _ hs ↦ (geom_pmf_mul_zipfGeomMixDensity_eq hα x (Set.mem_Ioi.mp hs)).symm)
    measurableSet_Ioi

/-- PMF geometric-mixture identity for `zipfMeasure α`: for `1 < α` and `1 ≤ x`,
`(zipfMeasure α).real {x} = ∫ s in Ioi 0, (exp (-s * (x - 1)) * (1 - exp (-s))) * f(s; α)`. -/
theorem zipf_pmf_eq_integral_geom_pmf {α : ℝ} (hα : 1 < α) {x : ℕ} (hx : 1 ≤ x) :
    (zipfMeasure α).real {x} =
      ∫ s in Set.Ioi (0 : ℝ),
        (Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s))) * zipfGeomMixDensity α s := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s hs ↦ geom_pmf_mul_zipfGeomMixDensity_eq hα x (Set.mem_Ioi.mp hs)),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hα_pos hx_pos,
    one_div, Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le, zipf_pmf_eq hα x]
  field_simp [hζ_pos.ne', hΓ_pos.ne']

private lemma geom_pgf_mul_zipfGeomMixDensity_eq {α z : ℝ} (hα : 1 < α) (hz : z < 1) {s : ℝ}
    (hs : 0 < s) :
    ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s =
      ((riemannZeta α).re * Real.Gamma α)⁻¹ * (s ^ (α - 1) * z / (Real.exp s - z)) := by
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (zero_lt_one.trans hα)
  have hexp_ne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hsub_ne : Real.exp s - z ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hs]
  rw [zipfGeomMixDensity_of_pos α hs]
  field_simp [hexp_ne, hsub_ne, hζ_pos.ne', hΓ_pos.ne']

/-- Integrability on `(0, ∞)` of the shifted geometric PGF kernel weighted by
`zipfGeomMixDensity α` for `1 < α` and `z < 1`. -/
theorem integrableOn_geom_pgf_mul_zipfGeomMixDensity {α z : ℝ} (hα : 1 < α) (hz : z < 1) :
    IntegrableOn
      (fun s : ℝ ↦ ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s)
      (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun
    ((Real.integrableOn_boseEinsteinKernel (zero_lt_one.trans hα) hz).const_mul
      ((riemannZeta α).re * Real.Gamma α)⁻¹)
    (fun _ hs ↦ (geom_pgf_mul_zipfGeomMixDensity_eq hα hz (Set.mem_Ioi.mp hs)).symm)
    measurableSet_Ioi

/-- Numerator-cleared Bose--Einstein integral form of the geometric-mixture PGF integral: for
`1 < α` and `z < 1`,
`∫ s in Ioi 0, ((exp s - 1) * z / (exp s - z)) * f(s; α) =
  z / (ζ(α) * Γ(α)) * ∫ s in Ioi 0, s ^ (α - 1) / (exp s - z)`. -/
theorem zipf_pgf_eq_boseEinstein_integral_form {α z : ℝ} (hα : 1 < α) (hz : z < 1) :
    ∫ s in Set.Ioi (0 : ℝ), ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s =
      z / ((riemannZeta α).re * Real.Gamma α) *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s - z) := by
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s)
      (fun s : ℝ ↦ (z / ((riemannZeta α).re * Real.Gamma α)) *
        (s ^ (α - 1) / (Real.exp s - z)))
      (Set.Ioi (0 : ℝ)) := fun s hs ↦ by
    dsimp only
    rw [geom_pgf_mul_zipfGeomMixDensity_eq hα hz (Set.mem_Ioi.mp hs)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]

/-- PGF geometric-mixture identity for `zipfMeasure α`: for `1 < α` and `|z| < 1`,
`TauCeti.Probability.pgf id (zipfMeasure α) z =
  ∫ s in Ioi 0, ((exp s - 1) * z / (exp s - z)) * f(s; α)`. -/
theorem zipf_pgf_eq_integral_geom_pgf {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      ∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s hs ↦ geom_pgf_mul_zipfGeomMixDensity_eq hα (abs_lt.mp hz).2 (Set.mem_Ioi.mp hs)),
    integral_const_mul, zipf_pgf_eq_real_boseEinsteinIntegral_div hα hz,
    Real.boseEinsteinIntegral_def]
  ring

/-- PGF of the `zipfGeomMixMeasure α`-mixture of shifted geometric laws on `|z| ≤ 1`. -/
theorem pgf_bind_zipfGeomMixMeasure_shiftedGeometricMeasure {α z : ℝ} (hα : 1 < α)
    (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id
        ((zipfGeomMixMeasure α).bind fun s : ℝ≥0 ↦
          ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ)))
        z =
      ∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp s - 1) * z / (Real.exp s - z)) * zipfGeomMixDensity α s := by
  have hprob_mix := isProbabilityMeasure_zipfGeomMixMeasure hα
  have hker_meas :
      Measurable
        (fun s : ℝ≥0 ↦ ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) :=
    by fun_prop
  let μ : Measure ℕ :=
    (zipfGeomMixMeasure α).bind fun s : ℝ≥0 ↦
      ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))
  have hprob_μ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_bind hker_meas.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  have hint : Integrable (fun k : ℕ ↦ z ^ k) μ :=
    TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id hz
  rw [TauCeti.Probability.pgf_def]
  simp only [id_eq]
  rw [Measure.integral_bind hker_meas.aemeasurable hint]
  have hpgf_eq : ∀ s : ℝ≥0,
      ∫ k : ℕ, z ^ k ∂ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ)) =
        if s = 0 then z else (Real.exp (s : ℝ) - 1) * z / (Real.exp (s : ℝ) - z) := by
    intro s
    rw [show ∫ k : ℕ, z ^ k ∂ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ)) =
        TauCeti.Probability.pgf id
          (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) z from
      (TauCeti.Probability.pgf_def id _ z).symm]
    by_cases hs0 : s = 0
    · subst hs0
      have h0 : expGeomParam 0 = 0 := Subtype.ext (by simp)
      simp only [↓reduceIte, NNReal.coe_zero]
      rw [h0, ProbabilityTheory.shiftedGeometricMeasure_zero, TauCeti.Probability.pgf_def,
        integral_dirac]
      simp
    · have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
      simp only [hs0, ↓reduceIte]
      exact pgf_shiftedGeometricMeasure_expGeomParam hs_pos hz
  simp_rw [hpgf_eq]
  have hmeas : Measurable (fun s : ℝ≥0 ↦
      if s = 0 then z else (Real.exp (s : ℝ) - 1) * z / (Real.exp (s : ℝ) - z)) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
  rw [integral_zipfGeomMixMeasure_eq_integral_Ioi hα hmeas]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hnn_ne : Real.toNNReal s ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact hs_pos.not_ge
  simp only [hnn_ne, ↓reduceIte, Real.coe_toNNReal s hs_pos.le]

/-- Measure-level geometric-mixture identity: for `1 < α`, `zipfMeasure α` is the mixture of
`ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)` against `zipfGeomMixMeasure α`. -/
theorem zipfMeasure_eq_bind_shiftedGeometricMeasure {α : ℝ} (hα : 1 < α) :
    zipfMeasure α =
      (zipfGeomMixMeasure α).bind fun s : ℝ≥0 ↦
        ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ)) := by
  have hprob_z := isProbabilityMeasure_zipf hα
  have hprob_mix := isProbabilityMeasure_zipfGeomMixMeasure hα
  have hker_meas :
      Measurable
        (fun s : ℝ≥0 ↦ ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) :=
    by fun_prop
  have hprob_bind : IsProbabilityMeasure
      ((zipfGeomMixMeasure α).bind fun s : ℝ≥0 ↦
        ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) :=
    isProbabilityMeasure_bind hker_meas.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_lt : |z| < 1 := abs_lt.mpr hz
  rw [zipf_pgf_eq_integral_geom_pgf hα hz_lt,
    pgf_bind_zipfGeomMixMeasure_shiftedGeometricMeasure hα hz_lt.le]

/-! ### Success-Probability Parametrization (Figure `\label{fig:mixingDist}`, line 262) -/

/-- Mixing density `f_p(p; α)` on `(0, 1)` obtained from `zipfGeomMixDensity α` via the
reparametrization `s = -log (1 - p)`. -/
def zipfGeomMixDensityP (α p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then (-Real.log (1 - p)) ^ (α - 1) / (p * (riemannZeta α).re * Real.Gamma α)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfGeomMixDensityP`. -/
lemma zipfGeomMixDensityP_def (α p : ℝ) :
    zipfGeomMixDensityP α p =
      if 0 < p ∧ p < 1 then
        (-Real.log (1 - p)) ^ (α - 1) / (p * (riemannZeta α).re * Real.Gamma α)
      else 0 :=
  rfl

/-- Evaluation of `zipfGeomMixDensityP α p` on `(0, 1)`. -/
lemma zipfGeomMixDensityP_of_mem (α : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    zipfGeomMixDensityP α p =
      (-Real.log (1 - p)) ^ (α - 1) / (p * (riemannZeta α).re * Real.Gamma α) := by
  simp [zipfGeomMixDensityP_def, hp.1, hp.2]

/-- Nonnegativity of `zipfGeomMixDensityP α p` when `1 < α`. -/
lemma zipfGeomMixDensityP_nonneg {α : ℝ} (hα : 1 < α) (p : ℝ) : 0 ≤ zipfGeomMixDensityP α p := by
  by_cases hp : 0 < p ∧ p < 1
  · rw [zipfGeomMixDensityP_of_mem α hp]
    have hp_pos : 0 < p := hp.1
    have hζ : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
    have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (zero_lt_one.trans hα)
    have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp.2
    have hlog_pos : 0 < -Real.log (1 - p) :=
      neg_pos.mpr (Real.log_neg h1mp_pos (by linarith [hp.1]))
    exact div_nonneg (Real.rpow_nonneg hlog_pos.le _) (by positivity)
  · simp [zipfGeomMixDensityP_def, hp]

/-- Measurability of `p ↦ zipfGeomMixDensityP α p`. -/
@[fun_prop]
theorem measurable_zipfGeomMixDensityP (α : ℝ) : Measurable (zipfGeomMixDensityP α) := by
  simp_rw [funext (zipfGeomMixDensityP_def α)]
  exact Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

/-- Mixing measure on `unitInterval` associated with `zipfGeomMixDensityP α`. -/
def zipfGeomMixMeasureP (α : ℝ) : Measure unitInterval :=
  ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
    fun p ↦ ENNReal.ofReal (zipfGeomMixDensityP α p)).map (Set.projIcc 0 1 zero_le_one)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfGeomMixMeasureP`. -/
lemma zipfGeomMixMeasureP_def (α : ℝ) :
    zipfGeomMixMeasureP α =
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        fun p ↦ ENNReal.ofReal (zipfGeomMixDensityP α p)).map (Set.projIcc 0 1 zero_le_one) :=
  rfl

private lemma neg_log_one_sub_image :
    (fun p : ℝ ↦ -Real.log (1 - p)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
  constructor
  · rintro ⟨p, ⟨hp0, hp1⟩, rfl⟩
    exact neg_pos.mpr (Real.log_neg (sub_pos.mpr hp1) (by linarith))
  · intro hs
    refine ⟨1 - Real.exp (-s), ⟨?_, ?_⟩, ?_⟩
    · linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)]
    · linarith [Real.exp_pos (-s)]
    · simp

private lemma neg_log_one_sub_injOn :
    Set.InjOn (fun p : ℝ ↦ -Real.log (1 - p)) (Set.Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hlog : Real.log (1 - p₁) = Real.log (1 - p₂) := by linarith
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (sub_pos.mpr hp₁.2), Real.exp_log (sub_pos.mpr hp₂.2)] at hexp
  linarith

private lemma neg_log_one_sub_hasDerivWithinAt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun x : ℝ ↦ -Real.log (1 - x)) (1 - p)⁻¹ (Set.Ioo (0 : ℝ) 1) p := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp.2
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) p :=
    (hasDerivAt_id p).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x)) (-((1 - p)⁻¹ * (-1))) p :=
    ((Real.hasDerivAt_log h1mp.ne').comp p hsub).neg
  refine hlog.hasDerivWithinAt.congr_deriv ?_
  ring

private lemma inv_one_sub_mul_zipfGeomMixDensity_neg_log {α p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    |(1 - p)⁻¹| * (zipfGeomMixDensity α (-Real.log (1 - p))) = zipfGeomMixDensityP α p := by
  have hp_pos : 0 < p := hp.1
  have h1mp : 0 < 1 - p := sub_pos.mpr hp.2
  have hs_pos : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg h1mp (by linarith))
  have hexp : Real.exp (-Real.log (1 - p)) = (1 - p)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log h1mp]
  have hexp_sub : Real.exp (-Real.log (1 - p)) - 1 = p / (1 - p) := by
    rw [hexp]
    field_simp [h1mp.ne']
    ring
  rw [abs_of_pos (inv_pos.mpr h1mp), zipfGeomMixDensity_of_pos α hs_pos,
    zipfGeomMixDensityP_of_mem α hp, hexp_sub]
  by_cases hζ : (riemannZeta α).re = 0
  · simp [hζ]
  · by_cases hΓ : Real.Gamma α = 0
    · simp [hΓ]
    · field_simp [hp_pos.ne', h1mp.ne', hζ, hΓ]

private lemma integrableOn_Ioo_mul_zipfGeomMixDensityP_iff (α : ℝ) (h : ℝ → ℝ) :
    IntegrableOn (fun p : ℝ ↦ h (-Real.log (1 - p)) * zipfGeomMixDensityP α p)
        (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun s : ℝ ↦ h s * zipfGeomMixDensity α s) (Set.Ioi (0 : ℝ)) := by
  have himg := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f := fun p : ℝ ↦ -Real.log (1 - p)) (f' := fun p : ℝ ↦ (1 - p)⁻¹)
    measurableSet_Ioo (fun p hp ↦ neg_log_one_sub_hasDerivWithinAt hp) neg_log_one_sub_injOn
    (fun s : ℝ ↦ h s * zipfGeomMixDensity α s)
  rw [neg_log_one_sub_image] at himg
  rw [himg]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul]
  rw [← inv_one_sub_mul_zipfGeomMixDensity_neg_log hp]
  ring

private lemma integral_Ioo_mul_zipfGeomMixDensityP_eq (α : ℝ) (h : ℝ → ℝ) :
    ∫ p in Set.Ioo (0 : ℝ) 1, h (-Real.log (1 - p)) * zipfGeomMixDensityP α p =
      ∫ s in Set.Ioi (0 : ℝ), h s * zipfGeomMixDensity α s := by
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := fun p : ℝ ↦ -Real.log (1 - p)) (f' := fun p : ℝ ↦ (1 - p)⁻¹)
    measurableSet_Ioo (fun p hp ↦ neg_log_one_sub_hasDerivWithinAt hp) neg_log_one_sub_injOn
    (fun s : ℝ ↦ h s * zipfGeomMixDensity α s)
  rw [neg_log_one_sub_image] at himg
  rw [himg]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
  simp only [smul_eq_mul]
  rw [← inv_one_sub_mul_zipfGeomMixDensity_neg_log hp]
  ring

/-- Integrability of `zipfGeomMixDensityP α` on `(0, 1)` for `1 < α`. -/
theorem integrableOn_zipfGeomMixDensityP {α : ℝ} (hα : 1 < α) :
    IntegrableOn (zipfGeomMixDensityP α) (Set.Ioo (0 : ℝ) 1) := by
  have h := (integrableOn_Ioo_mul_zipfGeomMixDensityP_iff α (fun _ ↦ 1)).mpr
    (by simpa using integrableOn_zipfGeomMixDensity hα)
  simpa using h

/-- Change-of-variables normalization: for `1 < α`, `∫ p in Ioo 0 1, zipfGeomMixDensityP α p = 1`.
-/
theorem integral_Ioo_zipfGeomMixDensityP_eq_one {α : ℝ} (hα : 1 < α) :
    ∫ p in Set.Ioo (0 : ℝ) 1, zipfGeomMixDensityP α p = 1 := by
  have h := integral_Ioo_mul_zipfGeomMixDensityP_eq α (fun _ ↦ 1)
  simp only [one_mul] at h
  rw [h, integral_zipfGeomMixDensity_eq_one hα]

/-- For `1 < α`, `zipfGeomMixMeasureP α` is a probability measure on `unitInterval`. -/
theorem isProbabilityMeasure_zipfGeomMixMeasureP {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (zipfGeomMixMeasureP α) := by
  refine ⟨?_⟩
  rw [zipfGeomMixMeasureP_def, Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_zipfGeomMixDensityP hα
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] zipfGeomMixDensityP α :=
    ae_of_all _ (zipfGeomMixDensityP_nonneg hα)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioo_zipfGeomMixDensityP_eq_one hα,
    ENNReal.ofReal_one]

/-- PMF geometric-mixture identity in the success-probability parametrization `p ∈ (0, 1)`:
for `1 < α` and `1 ≤ x`,
`(zipfMeasure α).real {x} = ∫ p in Ioo 0 1, ((1 - p) ^ (x - 1) * p) * zipfGeomMixDensityP α p`.
-/
theorem zipf_pmf_eq_integral_geom_pmf_p {α : ℝ} (hα : 1 < α) {x : ℕ} (hx : 1 ≤ x) :
    (zipfMeasure α).real {x} =
      ∫ p in Set.Ioo (0 : ℝ) 1, ((1 - p) ^ (x - 1) * p) * zipfGeomMixDensityP α p := by
  rw [zipf_pmf_eq_integral_geom_pmf hα hx,
    ← integral_Ioo_mul_zipfGeomMixDensityP_eq α
      (fun s ↦ Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s)))]
  refine setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
  have h1mp : 0 < 1 - p := sub_pos.mpr hp.2
  have hexp1 : Real.exp (-(-Real.log (1 - p)) * ((x : ℝ) - 1)) = (1 - p) ^ (x - 1) := by
    rw [neg_neg, ← Real.rpow_natCast (1 - p) (x - 1), Real.rpow_def_of_pos h1mp,
      Nat.cast_sub hx, Nat.cast_one]
  have hexp2 : 1 - Real.exp (-(-Real.log (1 - p))) = p := by
    rw [neg_neg, Real.exp_log h1mp]
    ring
  rw [hexp1, hexp2]

/-- Measure-level geometric-mixture identity in the success-probability parametrization
`p ∈ [0, 1]`: for `1 < α`,
`zipfMeasure α = (zipfGeomMixMeasureP α).bind ProbabilityTheory.shiftedGeometricMeasure`. -/
theorem zipfMeasure_eq_bind_shiftedGeometricMeasure_p {α : ℝ} (hα : 1 < α) :
    zipfMeasure α =
      (zipfGeomMixMeasureP α).bind ProbabilityTheory.shiftedGeometricMeasure := by
  have hprob_z := isProbabilityMeasure_zipf hα
  have hprob_p := isProbabilityMeasure_zipfGeomMixMeasureP hα
  have hker_meas :
      Measurable (ProbabilityTheory.shiftedGeometricMeasure : unitInterval → Measure ℕ) := by
    simp_rw [funext ProbabilityTheory.shiftedGeometricMeasure_def]
    exact (Measure.measurable_map Nat.succ .of_discrete).comp
      TauCeti.Probability.measurable_geometricMeasure
  have hprob_bind : IsProbabilityMeasure
      ((zipfGeomMixMeasureP α).bind ProbabilityTheory.shiftedGeometricMeasure) :=
    isProbabilityMeasure_bind hker_meas.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  refine MeasureTheory.ext_iff_measureReal_singleton.mpr fun x ↦ ?_
  rw [Measure.bind_apply_real hker_meas.aemeasurable (measurableSet_singleton x)
    (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  have hm_x :
      Measurable (fun q : unitInterval ↦ (ProbabilityTheory.shiftedGeometricMeasure q).real {x}) :=
    ((Measure.measurable_coe (measurableSet_singleton x)).comp hker_meas).ennreal_toReal
  rw [zipfGeomMixMeasureP_def,
    integral_map continuous_projIcc.measurable.aemeasurable hm_x.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_zipfGeomMixDensityP α).aemeasurable
      (ae_of_all _ (zipfGeomMixDensityP_nonneg hα))]
  simp only [smul_eq_mul]
  rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx
  · simp [Measure.real, ProbabilityTheory.shiftedGeometricMeasure_singleton_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hx
    rw [zipf_pmf_eq_integral_geom_pmf_p hα hx]
    refine setIntegral_congr_fun measurableSet_Ioo fun p hp ↦ ?_
    have hq_mem : p ∈ unitInterval := ⟨hp.1.le, hp.2.le⟩
    have hq_ne : Set.projIcc 0 1 zero_le_one p ≠ 0 := by
      intro h
      have hcoe := congrArg (Subtype.val : unitInterval → ℝ) h
      rw [Set.projIcc_of_mem zero_le_one hq_mem] at hcoe
      exact hp.1.ne' hcoe
    rw [mul_comm, ProbabilityTheory.shiftedGeometricMeasure_real_singleton hq_ne n,
      Set.projIcc_of_mem zero_le_one hq_mem, Nat.add_sub_cancel]

/-! ### Statement Discrepancy 2 (Eq. (12), line 255):
Missing `1 / Γ(α)` Factor -/

/-- Bose–Einstein quotient integral omitting the `(Real.Gamma α)⁻¹` factor:
`((riemannZeta α).re)⁻¹ * ∫ s in Ioi 0, s ^ (α - 1) / (Real.exp s / z - 1)`. -/
def zipfEq12PrintedExpr (α z : ℝ) : ℝ :=
  ((riemannZeta α).re)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s / z - 1)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfEq12PrintedExpr`. -/
lemma zipfEq12PrintedExpr_def (α z : ℝ) :
    zipfEq12PrintedExpr α z =
      ((riemannZeta α).re)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s / z - 1) :=
  rfl

/-- Repaired reciprocal-exponential Bose–Einstein identity for `zipfMeasure α`: restoring
`(Real.Gamma α)⁻¹`, for `1 < α`, `|z| < 1`, and `z ≠ 0`,
`((riemannZeta α).re)⁻¹ * (Real.Gamma α)⁻¹ *
  ∫ s in Ioi 0, s ^ (α - 1) / (Real.exp s / z - 1) = pgf id (zipfMeasure α) z`. -/
theorem zipf_eq12_repaired {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) (hz0 : z ≠ 0) :
    ((riemannZeta α).re)⁻¹ * (Real.Gamma α)⁻¹ *
        ∫ s in Set.Ioi (0 : ℝ), s ^ (α - 1) / (Real.exp s / z - 1) =
      TauCeti.Probability.pgf id (zipfMeasure α) z := by
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ s ^ (α - 1) / (Real.exp s / z - 1))
      (fun s : ℝ ↦ s ^ (α - 1) * z / (Real.exp s - z))
      (Set.Ioi (0 : ℝ)) := by
    intro s hs
    have hsub_ne : Real.exp s - z ≠ 0 := by
      linarith [Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hs), (abs_lt.mp hz).2]
    have hdiv_ne : Real.exp s / z - 1 ≠ 0 := by
      intro h
      apply hsub_ne
      have he : Real.exp s / z = 1 := sub_eq_zero.mp h
      exact sub_eq_zero.mpr (by simpa [div_eq_iff hz0] using he)
    field_simp [hz0, hsub_ne, hdiv_ne]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    zipf_pgf_eq_real_boseEinsteinIntegral_div hα hz, Real.boseEinsteinIntegral_def]
  ring

/-- Counterexample showing `zipfEq12PrintedExpr` differs from `pgf id (zipfMeasure 3)`: at `α = 3`
and `z = 1 / 2`, `zipfEq12PrintedExpr 3 (1 / 2) = 2 * pgf id (zipfMeasure 3) (1 / 2)`. -/
theorem erratum_eq12_line255_counterexample :
    zipfEq12PrintedExpr 3 (1 / 2) = 2 * TauCeti.Probability.pgf id (zipfMeasure 3) (1 / 2) ∧
      zipfEq12PrintedExpr 3 (1 / 2) ≠ TauCeti.Probability.pgf id (zipfMeasure 3) (1 / 2) := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  have hz : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hz0 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hrep := zipf_eq12_repaired h3 hz hz0
  have hΓ3 : Real.Gamma (3 : ℝ) = 2 := by
    simp [Nat.factorial]
  rw [hΓ3] at hrep
  have heq : zipfEq12PrintedExpr 3 (1 / 2) =
      2 * TauCeti.Probability.pgf id (zipfMeasure 3) (1 / 2) := by
    rw [zipfEq12PrintedExpr_def, ← hrep]
    ring
  have hprob := isProbabilityMeasure_zipf h3
  have hpos : 0 < TauCeti.Probability.pgf id (zipfMeasure 3) (1 / 2) := by
    rw [TauCeti.Probability.pgf_eq_tsum (zipfMeasure 3) hz.le]
    have hsum := (TauCeti.Probability.hasSum_pgf (zipfMeasure 3) hz.le).summable
    refine hsum.tsum_pos (fun n ↦ ?_) 1 ?_
    · exact mul_nonneg measureReal_nonneg (by positivity)
    · exact mul_pos (zipf_pmf_pos h3 le_rfl) (by norm_num)
  exact ⟨heq, by linarith⟩

/-! ### Concrete Benchmark Witness -/

/-- Benchmark witness for the Zipf geometric-mixture representation at `α = 2`: both mixing
densities integrate to `1`, both mixing measures are probability measures, and both `s`- and
`p`-parametrizations bind to `zipfMeasure 2`. -/
theorem zipf_two_geometric_mixture_witness :
    IsProbabilityMeasure (zipfGeomMixMeasure 2) ∧
      IsProbabilityMeasure (zipfGeomMixMeasureP 2) ∧
      ∫ s in Set.Ioi (0 : ℝ), zipfGeomMixDensity 2 s = 1 ∧
      ∫ p in Set.Ioo (0 : ℝ) 1, zipfGeomMixDensityP 2 p = 1 ∧
      zipfMeasure 2 = (zipfGeomMixMeasure 2).bind
        (fun s : ℝ≥0 ↦ ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) ∧
      zipfMeasure 2 = (zipfGeomMixMeasureP 2).bind ProbabilityTheory.shiftedGeometricMeasure := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  exact ⟨isProbabilityMeasure_zipfGeomMixMeasure h2,
    isProbabilityMeasure_zipfGeomMixMeasureP h2,
    integral_zipfGeomMixDensity_eq_one h2,
    integral_Ioo_zipfGeomMixDensityP_eq_one h2,
    zipfMeasure_eq_bind_shiftedGeometricMeasure h2,
    zipfMeasure_eq_bind_shiftedGeometricMeasure_p h2⟩

end Papers.arxiv_2511_11530

end
