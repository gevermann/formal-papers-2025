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

public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import Papers.arxiv_2511_11530.ZipfAnalytic
public import Papers.arxiv_2511_11530.GeometricMixture

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Density

/-!
# Section 3 & Appendix A.2: Zipf as a Mixed Zero-Truncated Poisson and Non-ZTMP Obstruction

Formalization of Theorem 2(a), Theorem 2(b), the strict MZTP overdispersion remark, and Appendix
A.2 from Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero, *Exploring the Zipf Distribution
Through the Lens of Mixtures* (`arXiv:2511.11530v1`), using `TauCeti.Probability.zipfMeasure`,
`ProbabilityTheory.mixedZTPoissonMeasure`, `ProbabilityTheory.IsMixedZTPoisson`, and
`ProbabilityTheory.IsZTMixedPoisson` as canonical carriers.

## Main declarations

- **MZTP mixing density and measure**:
  - `Papers.arxiv_2511_11530.zipfZTPMixDensity`,
    `Papers.arxiv_2511_11530.zipfZTPMixDensity_def`,
    `Papers.arxiv_2511_11530.zipfZTPMixDensity_of_pos`,
    `Papers.arxiv_2511_11530.zipfZTPMixDensity_of_nonpos`,
    `Papers.arxiv_2511_11530.integrableOn_exp_sub_mul_exp_mul_rpow`,
    `Papers.arxiv_2511_11530.zipfZTPMixDensity_pos`,
    `Papers.arxiv_2511_11530.zipfZTPMixDensity_nonneg`,
    `Papers.arxiv_2511_11530.measurable_zipfZTPMixDensity`,
    `Papers.arxiv_2511_11530.integrableOn_zipfZTPMixDensity`,
    `Papers.arxiv_2511_11530.integral_zipfZTPMixDensity_eq_one`:
    mixing density `f(λ; α)` on `(0, ∞)`, strict positivity, measurability, integrability, and
    normalization via Tonelli/Fubini on the geometric-to-ZTP and Zipf-to-geometric densities.
  - `Papers.arxiv_2511_11530.zipfZTPMixMeasure`,
    `Papers.arxiv_2511_11530.zipfZTPMixMeasure_def`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_zipfZTPMixMeasure`,
    `Papers.arxiv_2511_11530.zipfZTPMixMeasure_singleton`,
    `Papers.arxiv_2511_11530.zipfZTPMixMeasure_map_singleton`,
    `Papers.arxiv_2511_11530.zipfZTPMixMeasure_Ioo_pos`,
    `Papers.arxiv_2511_11530.zipfZTPMixMeasure_ne_dirac`:
    mixing probability measure on `ℝ≥0`, atomlessness (non-Diracness), and positive mass on open
    subintervals of `(0, ∞)`.
- **Theorem 2(a) — Zipf as an MZTP distribution (PGF and Appendix A.2 PMF proofs)**:
  - `Papers.arxiv_2511_11530.zipf_pgf_eq_integral_ztp`,
    `Papers.arxiv_2511_11530.zipf_pgf_eq_integral_ztp_exp`:
    PGF mixture identity via Fubini exchange on `zipf_pgf_eq_integral_geom_pgf` and
    `expGeom_pgf_eq_integral_ztp`.
  - `Papers.arxiv_2511_11530.zipf_pmf_eq_integral_ztp`:
    Appendix A.2 PMF identity via Fubini exchange on `zipf_pmf_eq_integral_geom_pmf` and
    `expGeom_pmf_eq_integral_ztp`.
  - `Papers.arxiv_2511_11530.zipfMeasure_eq_mixedZTPoissonMeasure`,
    `Papers.arxiv_2511_11530.isMixedZTPoisson_zipfMeasure`:
    measure-level MZTP identity and `IsMixedZTPoisson` membership for `1 < α`.
- **Strict MZTP overdispersion**:
  - `Papers.arxiv_2511_11530.memLp_two_ztpMean_zipfZTPMixMeasure`,
    `Papers.arxiv_2511_11530.integral_natCast_ztPoissonMeasure_ztpMeanInv_zipfMeasure`,
    `Papers.arxiv_2511_11530.variance_ztPoissonMeasure_lt_variance_zipfMeasure`:
    square-integrability of the ZTP conditional mean under `zipfZTPMixMeasure α` for `3 < α`,
    mean-matching of `ztPoissonMeasure rStar` for `2 < α`, and strict variance excess of
    `zipfMeasure α` over the mean-matched `ztPoissonMeasure`.
- **Theorem 2(b) — Non-ZTMP obstruction**:
  - `Papers.arxiv_2511_11530.not_isZTMixedPoisson_zipfMeasure`:
    proof via `not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot` applied to the Bose–Einstein
    analytic continuation `zipf_pgf_boseEinstein_analytic_continuation` for all `1 < α`.
- **Concrete benchmark witnesses**:
  - `Papers.arxiv_2511_11530.zipf_two_mztp_not_ztmp_witness`,
    `Papers.arxiv_2511_11530.zipf_four_strict_mztp_overdispersion_witness`.

## Source correspondence

- `template.tex` (`arXiv:2511.11530v1`):
  - Section 3, line 216 (strict MZTP overdispersion relative to mean-matched ZTP law):
    `memLp_two_ztpMean_zipfZTPMixMeasure`,
    `integral_natCast_ztPoissonMeasure_ztpMeanInv_zipfMeasure`,
    `variance_ztPoissonMeasure_lt_variance_zipfMeasure`,
    `zipf_four_strict_mztp_overdispersion_witness`.
  - Section 3, lines 271–278 (Valero et al. (2010) analytic PGF characterization of ZTMP vs MZTP
    even without finite mean) & Theorem 2 `\label{prop:teorema2}` (lines 280–319):
    - Part (a) & mixing density `\label{eq:mixingzipf}` (lines 283–286):
      `zipfZTPMixDensity`, `zipfZTPMixMeasure`, `integral_zipfZTPMixDensity_eq_one`,
      `isProbabilityMeasure_zipfZTPMixMeasure`, `zipfMeasure_eq_mixedZTPoissonMeasure`,
      `isMixedZTPoisson_zipfMeasure`.
    - PGF proof via `\label{eq:lio1}` (line 298), `\label{eq:lio2}` (line 302), and Fubini swap
      (lines 306–309): `zipf_pgf_eq_integral_ztp`, `zipf_pgf_eq_integral_ztp_exp`.
    - Part (b) (lines 287, 310–319): `not_isZTMixedPoisson_zipfMeasure`,
      `zipf_two_mztp_not_ztmp_witness`.
  - Appendix A.2 `\label{app_proof}` (lines 417–437), target `\label{eq:altproofT2}` (line 420)
    via `\label{eq:eqT2-1}` (line 425) and `\label{eq:eqT2-2}` (line 429):
    `zipf_pmf_eq_integral_ztp`.

## Formalization notes

None (strict MZTP overdispersion requires `3 < α` for finite variance as noted in Section 2,
line 174).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_11530

/-! ### MZTP Mixing Density `f(λ; α)` and Mixing Measure -/

/-- MZTP mixing density `f(λ; α)` on `(0, ∞)` representing `zipfMeasure α` as a mixture of
zero-truncated Poisson distributions. -/
def zipfZTPMixDensity (α lam : ℝ) : ℝ :=
  if 0 < lam then
    (Real.exp lam - 1) *
      (∫ s in Set.Ioi (0 : ℝ), Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) /
      (Real.Gamma α * (riemannZeta α).re)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfZTPMixDensity`. -/
lemma zipfZTPMixDensity_def (α lam : ℝ) :
    zipfZTPMixDensity α lam =
      if 0 < lam then
        (Real.exp lam - 1) *
          (∫ s in Set.Ioi (0 : ℝ), Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) /
          (Real.Gamma α * (riemannZeta α).re)
      else 0 :=
  rfl

/-- Evaluation of `zipfZTPMixDensity α lam` for `0 < lam`. -/
lemma zipfZTPMixDensity_of_pos (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    zipfZTPMixDensity α lam =
      (Real.exp lam - 1) *
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) /
        (Real.Gamma α * (riemannZeta α).re) := by
  simp [zipfZTPMixDensity_def, hlam]

/-- Evaluation of `zipfZTPMixDensity α lam` for `lam ≤ 0`. -/
lemma zipfZTPMixDensity_of_nonpos (α : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    zipfZTPMixDensity α lam = 0 := by
  simp [zipfZTPMixDensity_def, hlam.not_gt]

/-- Integrability of the inner kernel `s ↦ Real.exp (s - lam * Real.exp s) * s ^ (α - 1)` on
`(0, ∞)` for `0 < α` and `0 < lam`. -/
theorem integrableOn_exp_sub_mul_exp_mul_rpow {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) (Set.Ioi (0 : ℝ)) := by
  have hbase : IntegrableOn (fun s : ℝ ↦ Real.exp (4 / lam) * (s ^ (α - 1) * Real.exp (-(1 * s))))
      (Set.Ioi (0 : ℝ)) :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hα zero_lt_one).const_mul (Real.exp (4 / lam))
  refine hbase.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs_pos : 0 < s := Set.mem_Ioi.mp hs
  have hexp_half : s / 2 ≤ Real.exp (s / 2) := by linarith [Real.add_one_le_exp (s / 2)]
  have hexp_sq : s ^ 2 / 4 ≤ Real.exp s := by
    have hsq : (s / 2) ^ 2 ≤ (Real.exp (s / 2)) ^ 2 := by gcongr
    have he2 : (Real.exp (s / 2)) ^ 2 = Real.exp s := by
      rw [← Real.exp_nat_mul]
      ring_nf
    linarith
  have hquad : s - lam * Real.exp s ≤ 4 / lam - s := by
    have h1 : s - lam * Real.exp s ≤ s - lam * (s ^ 2 / 4) := by nlinarith
    have h2 : 0 ≤ (lam / 4) * (s - 4 / lam) ^ 2 := by positivity
    have hid : (4 / lam - s) - (s - lam * (s ^ 2 / 4)) = (lam / 4) * (s - 4 / lam) ^ 2 := by
      field_simp [hlam.ne']
      ring
    linarith
  have hnorm : ‖Real.exp (s - lam * Real.exp s) * s ^ (α - 1)‖ =
      Real.exp (s - lam * Real.exp s) * s ^ (α - 1) :=
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs_pos.le _))
  rw [hnorm]
  calc Real.exp (s - lam * Real.exp s) * s ^ (α - 1)
      ≤ Real.exp (4 / lam - s) * s ^ (α - 1) := by
        gcongr
    _ = Real.exp (4 / lam) * (s ^ (α - 1) * Real.exp (-(1 * s))) := by
        rw [sub_eq_add_neg, Real.exp_add, one_mul]
        ring

/-- Strict positivity of `zipfZTPMixDensity α lam` for `1 < α` and `0 < lam`. -/
theorem zipfZTPMixDensity_pos {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    0 < zipfZTPMixDensity α lam := by
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hint := integrableOn_exp_sub_mul_exp_mul_rpow hα_pos hlam
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun s : ℝ ↦ Real.exp (s - lam * Real.exp s) * s ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (Set.mem_Ioi.mp hs).le _)
  have hsupp : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun s : ℝ ↦ Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) := by
    intro s hs
    rw [Function.mem_support]
    exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (Set.mem_Ioi.mp hs) _)).ne'
  have hint_pos : 0 < ∫ s in Set.Ioi (0 : ℝ), Real.exp (s - lam * Real.exp s) * s ^ (α - 1) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    rw [Set.inter_eq_right.mpr hsupp, Real.volume_Ioi]
    simp
  have hexp_pos : 0 < Real.exp lam - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)
  have hΓ_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα_pos
  have hζ_pos : 0 < (riemannZeta α).re := zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)
  rw [zipfZTPMixDensity_of_pos α hlam]
  positivity

/-- Nonnegativity of `zipfZTPMixDensity α lam` when `1 < α`. -/
theorem zipfZTPMixDensity_nonneg {α : ℝ} (hα : 1 < α) (lam : ℝ) :
    0 ≤ zipfZTPMixDensity α lam := by
  by_cases hlam : 0 < lam
  · exact (zipfZTPMixDensity_pos hα hlam).le
  · rw [zipfZTPMixDensity_of_nonpos α (not_lt.mp hlam)]

/-- Measurability of `lam ↦ zipfZTPMixDensity α lam`. -/
@[fun_prop]
theorem measurable_zipfZTPMixDensity (α : ℝ) : Measurable (zipfZTPMixDensity α) := by
  have hk_meas : Measurable (Function.uncurry fun s lam : ℝ ↦
      Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) := by
    simp only [Function.uncurry_def]
    fun_prop
  have hint_meas : Measurable fun lam : ℝ ↦
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (s - lam * Real.exp s) * s ^ (α - 1) :=
    hk_meas.stronglyMeasurable.integral_prod_left.measurable
  simp_rw [funext (zipfZTPMixDensity_def α)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Mixing measure on `ℝ≥0` associated with `zipfZTPMixDensity α`. -/
def zipfZTPMixMeasure (α : ℝ) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    fun lam ↦ ENNReal.ofReal (zipfZTPMixDensity α lam)).map Real.toNNReal

/-- Definitional unfolding of `Papers.arxiv_2511_11530.zipfZTPMixMeasure`. -/
lemma zipfZTPMixMeasure_def (α : ℝ) :
    zipfZTPMixMeasure α =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        fun lam ↦ ENNReal.ofReal (zipfZTPMixDensity α lam)).map Real.toNNReal :=
  rfl

/-- Every `zipfZTPMixMeasure α` is atomless: it assigns zero measure to every singleton `{r}`. -/
@[simp]
theorem zipfZTPMixMeasure_singleton (α : ℝ) (r : ℝ≥0) : zipfZTPMixMeasure α {r} = 0 := by
  rw [zipfZTPMixMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton r),
    withDensity_apply _ ((measurableSet_singleton r).preimage (by fun_prop)),
    Measure.restrict_restrict ((measurableSet_singleton r).preimage (by fun_prop))]
  have hnull : volume ((Real.toNNReal ⁻¹' {r}) ∩ Set.Ioi (0 : ℝ)) = 0 := by
    refine measure_mono_null (t := {(r : ℝ)}) (fun x hx ↦ ?_) (measure_singleton (r : ℝ))
    rcases hx with ⟨hx_eq, hx_pos⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx_eq
    have hcoe := congrArg NNReal.toReal hx_eq
    rw [Real.coe_toNNReal x (le_of_lt hx_pos)] at hcoe
    exact Set.mem_singleton_iff.mpr hcoe
  rw [Measure.restrict_eq_zero.mpr hnull]
  simp

/-- Atomlessness of the pushed-forward real mixing measure
`(zipfZTPMixMeasure α).map NNReal.toReal`: every real singleton `{x}` has measure `0`. -/
@[simp]
theorem zipfZTPMixMeasure_map_singleton (α x : ℝ) :
    ((zipfZTPMixMeasure α).map NNReal.toReal) {x} = 0 := by
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton x)]
  by_cases hx : 0 ≤ x
  · let r₀ : ℝ≥0 := ⟨x, hx⟩
    have hpre : (NNReal.toReal ⁻¹' {x} : Set ℝ≥0) = {r₀} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, NNReal.eq_iff]
      rfl
    rw [hpre, zipfZTPMixMeasure_singleton]
  · have hpre : (NNReal.toReal ⁻¹' {x} : Set ℝ≥0) = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hrx
      exact hx (hrx ▸ r.2)
    rw [hpre, measure_empty]

/-- For `1 < α` and `0 ≤ a < b`, the pushed-forward real mixing measure assigns strictly positive
mass to `(a, b)`. -/
theorem zipfZTPMixMeasure_Ioo_pos {α a b : ℝ} (hα : 1 < α) (ha : 0 ≤ a) (hab : a < b) :
    0 < ((zipfZTPMixMeasure α).map NNReal.toReal) (Set.Ioo a b) := by
  rw [zipfZTPMixMeasure_def, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) measurableSet_Ioo]
  have hpre : ((NNReal.toReal ∘ Real.toNNReal) ⁻¹' Set.Ioo a b : Set ℝ) = Set.Ioo a b := by
    ext lam
    simp only [Set.mem_preimage, Function.comp_apply, Real.coe_toNNReal', Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hpos : 0 < max lam 0 := lt_of_le_of_lt ha h1
      have hlam : 0 < lam := (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
      rw [max_eq_left hlam.le] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      have hlam : 0 < lam := lt_of_le_of_lt ha h1
      rw [max_eq_left hlam.le]
      exact ⟨h1, h2⟩
  have hsub : Set.Ioo a b ⊆ Set.Ioi (0 : ℝ) := fun lam hlam ↦ lt_of_le_of_lt ha hlam.1
  rw [hpre, withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.mpr hsub, lintegral_pos_iff_support (by fun_prop)]
  have hsupp : Set.Ioo a b ⊆
      Function.support (fun lam : ℝ ↦ ENNReal.ofReal (zipfZTPMixDensity α lam)) := by
    intro lam hlam
    rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact zipfZTPMixDensity_pos hα (hsub hlam)
  rw [Measure.restrict_apply' measurableSet_Ioo, Set.inter_comm, Set.inter_eq_left.mpr hsupp,
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- `zipfZTPMixMeasure α` is never a Dirac point mass. -/
theorem zipfZTPMixMeasure_ne_dirac (α : ℝ) (r₀ : ℝ≥0) :
    zipfZTPMixMeasure α ≠ Measure.dirac r₀ := by
  intro heq
  have h0 := congrArg (fun μ : Measure ℝ≥0 ↦ μ {r₀}) heq
  simp only [zipfZTPMixMeasure_singleton, Measure.dirac_apply_of_mem (Set.mem_singleton r₀)] at h0
  exact zero_ne_one h0

/-! ### Private Joint Density & Tonelli/Fubini Helpers -/

private lemma measurable_geomZtpMixDensityExp_uncurry :
    Measurable (Function.uncurry fun s lam : ℝ ↦ geomZtpMixDensityExp lam s) := by
  simp only [Function.uncurry_def, geomZtpMixDensityExp_def]
  fun_prop

private lemma geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq {α : ℝ} (hα : 1 < α)
    {s lam : ℝ} (hs : 0 < s) :
    geomZtpMixDensityExp lam s * zipfGeomMixDensity α s =
      ((Real.exp lam - 1) / (Real.Gamma α * (riemannZeta α).re)) *
        (Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) := by
  have hexp_ne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  have hΓ_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (zero_lt_one.trans hα)).ne'
  have hζ_ne : (riemannZeta α).re ≠ 0 :=
    (zero_lt_one.trans (one_lt_riemannZeta_re_of_one_lt hα)).ne'
  have he : Real.exp s * Real.exp (-lam * Real.exp s) = Real.exp (s - lam * Real.exp s) := by
    rw [← Real.exp_add, sub_eq_add_neg, neg_mul]
  rw [geomZtpMixDensityExp_def, zipfGeomMixDensity_of_pos α hs]
  calc Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1) *
        (s ^ (α - 1) / ((Real.exp s - 1) * (riemannZeta α).re * Real.Gamma α))
      = ((Real.exp lam - 1) / (Real.Gamma α * (riemannZeta α).re)) *
          ((Real.exp s * Real.exp (-lam * Real.exp s)) * s ^ (α - 1)) *
          ((Real.exp s - 1) / (Real.exp s - 1)) := by
        field_simp [hexp_ne, hΓ_ne, hζ_ne]
    _ = ((Real.exp lam - 1) / (Real.Gamma α * (riemannZeta α).re)) *
          (Real.exp (s - lam * Real.exp s) * s ^ (α - 1)) := by
        rw [div_self hexp_ne, mul_one, he]

private lemma integrableOn_geomZtpMixDensityExp_Ioi {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun lam : ℝ ↦ geomZtpMixDensityExp lam s) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_ztpPgf_mul_geomZtpMixDensityExp (s := s) (z := 1)
    (Real.one_lt_exp_iff.mpr hs)
  refine h.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioi
  have hne : Real.exp lam - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hlam))).ne'
  simp [mul_one, div_self hne]

private lemma integral_Ioi_geomZtpMixDensityExp_eq_one {s : ℝ} (hs : 0 < s) :
    ∫ lam in Set.Ioi (0 : ℝ), geomZtpMixDensityExp lam s = 1 := by
  have h := (expGeom_pgf_eq_integral_ztp (s := s) (z := 1) (Real.one_lt_exp_iff.mpr hs)).symm
  have hs_ne : Real.exp s - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hs)).ne'
  rw [mul_one, div_self hs_ne] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_ne : Real.exp lam - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hlam))).ne'
  simp [mul_one, div_self hlam_ne]

private lemma integrable_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod {α : ℝ}
    (hα : 1 < α) :
    Integrable
      (Function.uncurry fun s lam : ℝ ↦ geomZtpMixDensityExp lam s * zipfGeomMixDensity α s)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun s lam : ℝ ↦ geomZtpMixDensityExp lam s * zipfGeomMixDensity α s)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (measurable_geomZtpMixDensityExp_uncurry.mul
      ((measurable_zipfGeomMixDensity α).comp measurable_fst)).aestronglyMeasurable
  rw [integrable_prod_iff hmeas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    simpa only [Function.uncurry_apply_pair] using
      (integrableOn_geomZtpMixDensityExp_Ioi (Set.mem_Ioi.mp hs)).mul_const _
  · refine (integrableOn_zipfGeomMixDensity hα).congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hnn_z : 0 ≤ zipfGeomMixDensity α s := zipfGeomMixDensity_nonneg hα s
    have heq : ∫ lam in Set.Ioi (0 : ℝ), ‖geomZtpMixDensityExp lam s * zipfGeomMixDensity α s‖ =
        ∫ lam in Set.Ioi (0 : ℝ), geomZtpMixDensityExp lam s * zipfGeomMixDensity α s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg
        (geomZtpMixDensityExp_nonneg hs_pos.le (Set.mem_Ioi.mp hlam).le) hnn_z)]
    simp only [Function.uncurry_apply_pair]
    rw [heq, integral_mul_const, integral_Ioi_geomZtpMixDensityExp_eq_one hs_pos, one_mul]

private lemma integrable_mul_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod
    {α : ℝ} (hα : 1 < α) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_bd : ∀ lam : ℝ, 0 < lam → |g lam| ≤ 1) :
    Integrable
      (Function.uncurry fun s lam : ℝ ↦
        g lam * (geomZtpMixDensityExp lam s * zipfGeomMixDensity α s))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
  have hm1 : Measurable (Function.uncurry fun _ lam : ℝ ↦ g lam) := hg_meas.comp measurable_snd
  have hm2 : Measurable (Function.uncurry fun s lam : ℝ ↦
      geomZtpMixDensityExp lam s * zipfGeomMixDensity α s) :=
    measurable_geomZtpMixDensityExp_uncurry.mul
      ((measurable_zipfGeomMixDensity α).comp measurable_fst)
  refine (integrable_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod hα).mono'
    (hm1.mul hm2).aestronglyMeasurable ?_
  refine (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)) |>.mono
    fun p ⟨hs, hlam⟩ ↦ ?_
  have hs_pos : 0 < p.1 := Set.mem_Ioi.mp hs
  have hlam_pos : 0 < p.2 := Set.mem_Ioi.mp hlam
  have hg_nn : 0 ≤ geomZtpMixDensityExp p.2 p.1 :=
    geomZtpMixDensityExp_nonneg hs_pos.le hlam_pos.le
  have hz_nn : 0 ≤ zipfGeomMixDensity α p.1 := zipfGeomMixDensity_nonneg hα p.1
  simp only [Function.uncurry_def, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg hg_nn, abs_of_nonneg hz_nn]
  calc |g p.2| * (geomZtpMixDensityExp p.2 p.1 * zipfGeomMixDensity α p.1)
      ≤ 1 * (geomZtpMixDensityExp p.2 p.1 * zipfGeomMixDensity α p.1) :=
        mul_le_mul_of_nonneg_right (hg_bd p.2 hlam_pos) (mul_nonneg hg_nn hz_nn)
    _ = geomZtpMixDensityExp p.2 p.1 * zipfGeomMixDensity α p.1 := one_mul _

private lemma integral_Ioi_geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq {α lam : ℝ}
    (hα : 1 < α) (hlam : 0 < lam) :
    ∫ s in Set.Ioi (0 : ℝ), geomZtpMixDensityExp lam s * zipfGeomMixDensity α s =
      zipfZTPMixDensity α lam := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun s hs ↦ geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq hα (Set.mem_Ioi.mp hs)),
    integral_const_mul, zipfZTPMixDensity_of_pos α hlam]
  ring

private lemma integral_zipfZTPMixMeasure_eq_integral_Ioi {α : ℝ} (hα : 1 < α) {g : ℝ≥0 → ℝ}
    (hg : Measurable g) :
    ∫ lam : ℝ≥0, g lam ∂(zipfZTPMixMeasure α) =
      ∫ lam in Set.Ioi (0 : ℝ), g (Real.toNNReal lam) * zipfZTPMixDensity α lam := by
  rw [zipfZTPMixMeasure_def, integral_map (by fun_prop) hg.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_zipfZTPMixDensity α).aemeasurable
      (ae_of_all _ (zipfZTPMixDensity_nonneg hα))]
  simp only [smul_eq_mul, mul_comm]

/-! ### Integrability, Normalization, and Probability Measure -/

/-- Integrability of `zipfZTPMixDensity α` on `(0, ∞)` for `1 < α`. -/
theorem integrableOn_zipfZTPMixDensity {α : ℝ} (hα : 1 < α) :
    IntegrableOn (zipfZTPMixDensity α) (Set.Ioi (0 : ℝ)) := by
  have hprod := (integrable_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod hα).integral_prod_right
  refine hprod.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
  exact integral_Ioi_geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq hα (Set.mem_Ioi.mp hlam)

/-- For `1 < α`, `zipfZTPMixDensity α` integrates to `1` over `(0, ∞)`. -/
theorem integral_zipfZTPMixDensity_eq_one {α : ℝ} (hα : 1 < α) :
    ∫ lam in Set.Ioi (0 : ℝ), zipfZTPMixDensity α lam = 1 := by
  have hswap := integral_integral_swap
    (integrable_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod hα)
  have hleft :
      ∫ s in Set.Ioi (0 : ℝ), ∫ lam in Set.Ioi (0 : ℝ),
        geomZtpMixDensityExp lam s * zipfGeomMixDensity α s = 1 := by
    calc ∫ s in Set.Ioi (0 : ℝ), ∫ lam in Set.Ioi (0 : ℝ),
          geomZtpMixDensityExp lam s * zipfGeomMixDensity α s
        = ∫ s in Set.Ioi (0 : ℝ), zipfGeomMixDensity α s := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
          rw [integral_mul_const, integral_Ioi_geomZtpMixDensityExp_eq_one (Set.mem_Ioi.mp hs),
            one_mul]
      _ = 1 := integral_zipfGeomMixDensity_eq_one hα
  have hright :
      ∫ lam in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ),
          geomZtpMixDensityExp lam s * zipfGeomMixDensity α s =
        ∫ lam in Set.Ioi (0 : ℝ), zipfZTPMixDensity α lam :=
    setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦
      integral_Ioi_geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq hα (Set.mem_Ioi.mp hlam)
  rw [← hright, ← hswap, hleft]

/-- For `1 < α`, `zipfZTPMixMeasure α` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_zipfZTPMixMeasure {α : ℝ} (hα : 1 < α) :
    IsProbabilityMeasure (zipfZTPMixMeasure α) := by
  refine ⟨?_⟩
  rw [zipfZTPMixMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_zipfZTPMixDensity hα
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] zipfZTPMixDensity α :=
    ae_of_all _ (zipfZTPMixDensity_nonneg hα)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_zipfZTPMixDensity_eq_one hα,
    ENNReal.ofReal_one]

/-! ### Theorem 2(a): Zipf as a Mixed Zero-Truncated Poisson (PGF & Appendix A.2 PMF) -/

/-- PGF representation of `zipfMeasure α` as a mixed zero-truncated Poisson distribution: for
`1 < α` and `|z| < 1`,
`TauCeti.Probability.pgf id (zipfMeasure α) z = ∫ lam in Ioi 0, ztpPgfFun lam z * f(lam; α)`. -/
theorem zipf_pgf_eq_integral_ztp {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      ∫ lam in Set.Ioi (0 : ℝ), ztpPgfFun lam z * zipfZTPMixDensity α lam := by
  let F : ℝ → ℝ → ℝ := fun s lam ↦
    ztpPgfFun lam z * (geomZtpMixDensityExp lam s * zipfGeomMixDensity α s)
  have hint_F : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    integrable_mul_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod hα
      (continuous_ztpPgfFun_fst z).measurable fun lam hlam ↦ by
        simpa only [Real.coe_toNNReal lam hlam.le] using
          abs_ztpPgfFun_le_one (Real.toNNReal lam) hz.le
  have hswap := integral_integral_swap hint_F
  have hz_lt : ∀ {s : ℝ}, 0 < s → z < Real.exp s := fun hs ↦
    (abs_lt.mp hz).2.trans (Real.one_lt_exp_iff.mpr hs)
  have hinner_s :
      ∫ s in Set.Ioi (0 : ℝ), ∫ lam in Set.Ioi (0 : ℝ), F s lam =
        TauCeti.Probability.pgf id (zipfMeasure α) z := by
    rw [zipf_pgf_eq_integral_geom_pgf hα hz]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    rw [expGeom_pgf_eq_integral_ztp s z (hz_lt hs_pos), ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    simp only [F, ztpPgfFun_of_ne_zero hlam_pos.ne']
    ring
  have hinner_lam :
      ∫ lam in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ), F s lam =
        ∫ lam in Set.Ioi (0 : ℝ), ztpPgfFun lam z * zipfZTPMixDensity α lam := by
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    dsimp only [F]
    rw [integral_const_mul, integral_Ioi_geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq hα hlam_pos]
  rw [← hinner_s, hswap, hinner_lam]

/-- Explicit exponential-ratio form of `zipf_pgf_eq_integral_ztp`. -/
theorem zipf_pgf_eq_integral_ztp_exp {α z : ℝ} (hα : 1 < α) (hz : |z| < 1) :
    TauCeti.Probability.pgf id (zipfMeasure α) z =
      ∫ lam in Set.Ioi (0 : ℝ),
        ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * zipfZTPMixDensity α lam := by
  rw [zipf_pgf_eq_integral_ztp hα hz]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [ztpPgfFun_of_ne_zero (Set.mem_Ioi.mp hlam).ne']

/-- PMF mixed zero-truncated Poisson representation of `zipfMeasure α`: for `1 < α` and `1 ≤ x`,
`(zipfMeasure α).real {x} =
  ∫ lam in Ioi 0, (exp (-lam) * lam ^ x / ((1 - exp (-lam)) * x!)) * f(lam; α)`. -/
theorem zipf_pmf_eq_integral_ztp {α : ℝ} (hα : 1 < α) {x : ℕ} (hx : 1 ≤ x) :
    (zipfMeasure α).real {x} =
      ∫ lam in Set.Ioi (0 : ℝ),
        (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * (x ! : ℝ))) *
          zipfZTPMixDensity α lam := by
  let k : ℝ → ℝ := fun lam ↦
    Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * (x ! : ℝ))
  let F : ℝ → ℝ → ℝ := fun s lam ↦
    k lam * (geomZtpMixDensityExp lam s * zipfGeomMixDensity α s)
  have hint_F : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    integrable_mul_geomZtpMixDensityExp_mul_zipfGeomMixDensity_prod hα
      (by dsimp only [k]; fun_prop) fun lam hlam ↦ by
        have hnn_ne : Real.toNNReal lam ≠ 0 := by
          rw [ne_eq, Real.toNNReal_eq_zero]
          exact hlam.not_ge
        have hk_eq : k lam = (ztPoissonMeasure (Real.toNNReal lam)).real {x} := by
          rw [ztPoissonMeasure_real_singleton_exp_neg hnn_ne (Nat.pos_iff_ne_zero.mp hx),
            Real.coe_toNNReal lam hlam.le]
        rw [hk_eq, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
  have hswap := integral_integral_swap hint_F
  have hinner_s :
      ∫ s in Set.Ioi (0 : ℝ), ∫ lam in Set.Ioi (0 : ℝ), F s lam = (zipfMeasure α).real {x} := by
    rw [zipf_pmf_eq_integral_geom_pmf hα hx]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [expGeom_pmf_eq_integral_ztp s x, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    simp only [F, k]
    ring
  have hinner_lam :
      ∫ lam in Set.Ioi (0 : ℝ), ∫ s in Set.Ioi (0 : ℝ), F s lam =
        ∫ lam in Set.Ioi (0 : ℝ), k lam * zipfZTPMixDensity α lam := by
    refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    dsimp only [F]
    rw [integral_const_mul, integral_Ioi_geomZtpMixDensityExp_mul_zipfGeomMixDensity_eq hα hlam_pos]
  rw [← hinner_s, hswap, hinner_lam]

/-- Mixed zero-truncated Poisson representation: for `1 < α`,
`zipfMeasure α = mixedZTPoissonMeasure (zipfZTPMixMeasure α)`. -/
theorem zipfMeasure_eq_mixedZTPoissonMeasure {α : ℝ} (hα : 1 < α) :
    zipfMeasure α = mixedZTPoissonMeasure (zipfZTPMixMeasure α) := by
  have hprob_z := isProbabilityMeasure_zipf hα
  have hprob_mix := isProbabilityMeasure_zipfZTPMixMeasure hα
  have hprob_mztp : IsProbabilityMeasure (mixedZTPoissonMeasure (zipfZTPMixMeasure α)) :=
    isProbabilityMeasure_mixedZTPoissonMeasure (zipfZTPMixMeasure α)
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_lt : |z| < 1 := abs_lt.mpr hz
  rw [zipf_pgf_eq_integral_ztp hα hz_lt,
    pgf_mixedZTPoissonMeasure (zipfZTPMixMeasure α) hz_lt.le]
  have hmeas : Measurable (fun r : ℝ≥0 ↦ ztpPgfFun (r : ℝ) z) :=
    (continuous_ztpPgfFun_fst z).measurable.comp measurable_subtype_coe
  rw [integral_zipfZTPMixMeasure_eq_integral_Ioi hα hmeas]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  rw [Real.coe_toNNReal lam (Set.mem_Ioi.mp hlam).le]

/-- Membership in `IsMixedZTPoisson`: for every `1 < α`, `zipfMeasure α` is a Mixed Zero-Truncated
Poisson distribution. -/
theorem isMixedZTPoisson_zipfMeasure {α : ℝ} (hα : 1 < α) :
    IsMixedZTPoisson (zipfMeasure α) :=
  ⟨zipfZTPMixMeasure α, isProbabilityMeasure_zipfZTPMixMeasure hα,
    zipfMeasure_eq_mixedZTPoissonMeasure hα⟩

/-! ### Strict MZTP Overdispersion Remark (Section 3, line 216) -/

/-- For `3 < α`, the conditional ZTP mean `r ↦ ztpMean (r : ℝ)` is square-integrable under
`zipfZTPMixMeasure α`. -/
theorem memLp_two_ztpMean_zipfZTPMixMeasure {α : ℝ} (hα : 3 < α) :
    MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 (zipfZTPMixMeasure α) := by
  have hα1 : 1 < α := by linarith
  have hzipf_L2 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (zipfMeasure α) :=
    (zipf_var_natCast_finite_iff hα1).mpr hα
  rw [zipfMeasure_eq_mixedZTPoissonMeasure hα1,
    memLp_two_natCast_mixedZTPoissonMeasure_iff] at hzipf_L2
  exact hzipf_L2

/-- Mean-matching property for the zero-truncated Poisson comparator of `zipfMeasure α`:
for `2 < α`, `ztPoissonMeasure (ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂zipfMeasure α))` has the same
expectation as `zipfMeasure α`. -/
theorem integral_natCast_ztPoissonMeasure_ztpMeanInv_zipfMeasure {α : ℝ} (hα : 2 < α) :
    let rStar := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂zipfMeasure α)
    ∫ k : ℕ, (k : ℝ) ∂ztPoissonMeasure rStar = ∫ k : ℕ, (k : ℝ) ∂zipfMeasure α := by
  have hα1 : 1 < α := by linarith
  have hprob : IsProbabilityMeasure (zipfMeasure α) := isProbabilityMeasure_zipf hα1
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) (zipfMeasure α) :=
    (zipf_mean_natCast_integrable_iff hα1).mpr hα
  have hge1 : 1 ≤ ∫ k : ℕ, (k : ℝ) ∂zipfMeasure α := by
    have hae : ∀ᵐ k : ℕ ∂zipfMeasure α, (1 : ℝ) ≤ (k : ℝ) :=
      (TauCeti.Probability.ae_pos_zipfMeasure α).mono fun k hk ↦ by exact_mod_cast hk
    have hmono := integral_mono_ae (integrable_const (1 : ℝ)) hint hae
    rwa [integral_const, smul_eq_mul, probReal_univ, one_mul] at hmono
  dsimp only
  rw [integral_natCast_ztPoissonMeasure, ztpMeanInv_spec hge1]

/-- Strict MZTP overdispersion: for `3 < α`, the variance of `zipfMeasure α` strictly exceeds the
variance of the mean-matched zero-truncated Poisson distribution `ztPoissonMeasure rStar`. -/
theorem variance_ztPoissonMeasure_lt_variance_zipfMeasure {α : ℝ} (hα : 3 < α) :
    let rStar := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂zipfMeasure α)
    variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure rStar) <
      variance (fun k : ℕ ↦ (k : ℝ)) (zipfMeasure α) := by
  have hα1 : 1 < α := by linarith
  have hprob := isProbabilityMeasure_zipfZTPMixMeasure hα1
  have hmem := memLp_two_ztpMean_zipfZTPMixMeasure hα
  have hdirac := zipfZTPMixMeasure_ne_dirac α
  simpa only [← zipfMeasure_eq_mixedZTPoissonMeasure hα1] using
    variance_ztPoissonMeasure_lt_variance_mixedZTPoissonMeasure (zipfZTPMixMeasure α) hmem hdirac

/-! ### Theorem 2(b): Non-ZTMP Obstruction (`\label{prop:teorema2}` b) -/

/-- Non-ZTMP obstruction: for every `1 < α`, `zipfMeasure α` is NOT a zero-truncated mixed
Poisson distribution (`¬ IsZTMixedPoisson`). -/
theorem not_isZTMixedPoisson_zipfMeasure {α : ℝ} (hα : 1 < α) :
    ¬ IsZTMixedPoisson (zipfMeasure α) := by
  obtain ⟨_, hAn, hPgf, hBot⟩ := zipf_pgf_boseEinstein_analytic_continuation hα
  exact not_isZTMixedPoisson_of_analytic_pgf_tendsto_atBot (zipfMeasure α) hAn hPgf hBot

/-! ### Concrete Benchmark Witnesses -/

/-- Benchmark witness at `α = 2`: `zipfMeasure 2` (which has infinite mean) is a mixed
zero-truncated Poisson distribution with explicit probability mixing measure `zipfZTPMixMeasure 2`
and is NOT a zero-truncated mixed Poisson distribution, demonstrating the strict inclusion
`ZTMP ⊂ MZTP`. -/
theorem zipf_two_mztp_not_ztmp_witness :
    IsProbabilityMeasure (zipfZTPMixMeasure 2) ∧
      ∫ lam in Set.Ioi (0 : ℝ), zipfZTPMixDensity 2 lam = 1 ∧
      zipfMeasure 2 = mixedZTPoissonMeasure (zipfZTPMixMeasure 2) ∧
      IsMixedZTPoisson (zipfMeasure 2) ∧
      ¬ IsZTMixedPoisson (zipfMeasure 2) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  exact ⟨isProbabilityMeasure_zipfZTPMixMeasure h2,
    integral_zipfZTPMixDensity_eq_one h2,
    zipfMeasure_eq_mixedZTPoissonMeasure h2,
    isMixedZTPoisson_zipfMeasure h2,
    not_isZTMixedPoisson_zipfMeasure h2⟩

/-- Concrete benchmark witness at `α = 4`: `zipfZTPMixMeasure 4` satisfies `ztpMean ∈ L²` and
`zipfMeasure 4` exhibits strict MZTP variance excess over its mean-matched zero-truncated Poisson
law. -/
theorem zipf_four_strict_mztp_overdispersion_witness :
    MemLp (fun r : ℝ≥0 ↦ ztpMean (r : ℝ)) 2 (zipfZTPMixMeasure 4) ∧
      let rStar := ztpMeanInv (∫ k : ℕ, (k : ℝ) ∂zipfMeasure 4)
      variance (fun k : ℕ ↦ (k : ℝ)) (ztPoissonMeasure rStar) <
        variance (fun k : ℕ ↦ (k : ℝ)) (zipfMeasure 4) := by
  have h4 : (3 : ℝ) < 4 := by norm_num
  exact ⟨memLp_two_ztpMean_zipfZTPMixMeasure h4,
    variance_ztPoissonMeasure_lt_variance_zipfMeasure h4⟩

end Papers.arxiv_2511_11530

end
