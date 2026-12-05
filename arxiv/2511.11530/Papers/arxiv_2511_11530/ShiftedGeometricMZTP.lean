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

public import PaperLib.Probability.Concentration.GeometricSum
public import PaperLib.Probability.Distributions.MixedZTPoisson.Basic
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Geometric.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Geometric.Measurability

/-!
# Section 3 & Appendix A.2: Shifted Geometric Distribution as a Mixed Zero-Truncated Poisson Law

Formalization of the shifted geometric distribution on `{1, 2, ...}`, its exponential
parametrization `s = -log (1 - p)`, and the Valero et al. (2022) Theorem 3 representation of the
shifted geometric distribution as a mixed zero-truncated Poisson (`MZTP`) distribution from
Section 3 (`\label{sec_zipfContrib}`, lines 225–236 and 300–305) and Appendix A.2
(`\label{eq:eqT2-2}`, lines 427–430) of Marta Pérez-Casany, Ariel Duarte-López, and Jordi Valero,
*Exploring the Zipf Distribution Through the Lens of Mixtures* (`arXiv:2511.11530v1`),
using `ProbabilityTheory.shiftedGeometricMeasure` and `ProbabilityTheory.mixedZTPoissonMeasure`.

## Main declarations

- **Shifted geometric law and exponential parametrization**:
  - `ProbabilityTheory.shiftedGeometricMeasure`,
    `Papers.arxiv_2511_11530.pgf_shiftedGeometricMeasure`,
    `Papers.arxiv_2511_11530.pgf_shiftedGeometricMeasure_of_abs_le_one`:
    shifted geometric distribution on `{1, 2, ...}` with PMF `(1 - p) ^ (x - 1) * p` and PGF
    `p * z / (1 - (1 - p) * z)`.
  - `Papers.arxiv_2511_11530.expGeomParam`, `Papers.arxiv_2511_11530.expGeomParam_coe`,
    `Papers.arxiv_2511_11530.expGeomParam_coe_of_nonneg`,
    `Papers.arxiv_2511_11530.measurable_expGeomParam`,
    `Papers.arxiv_2511_11530.measurable_shiftedGeometricMeasure_expGeomParam`,
    `Papers.arxiv_2511_11530.expGeomParam_ne_zero`,
    `Papers.arxiv_2511_11530.expGeomParam_ne_one`,
    `Papers.arxiv_2511_11530.expGeomParam_neg_log_one_sub`,
    `Papers.arxiv_2511_11530.neg_log_one_sub_expGeomParam`,
    `Papers.arxiv_2511_11530.shiftedGeometricMeasure_expGeomParam_real_singleton`,
    `Papers.arxiv_2511_11530.pgf_shiftedGeometricMeasure_expGeomParam`:
    exponential parameter map `s ↦ 1 - exp (-max s 0)` and its mutual inverse
    `p ↦ -log (1 - p)` between `[0, ∞)` and `[0, 1)`, with PMF `exp (-s * (x - 1)) * (1 - exp (-s))`
    and PGF `(exp s - 1) * z / (exp s - z)`.
- **Valero et al. (2022) geometric-as-MZTP theorem**:
  - `Papers.arxiv_2511_11530.geomZtpMixDensity`,
    `Papers.arxiv_2511_11530.geomZtpMixDensity_def`,
    `Papers.arxiv_2511_11530.geomZtpMixDensity_of_pos`,
    `Papers.arxiv_2511_11530.geomZtpMixDensity_of_nonpos`,
    `Papers.arxiv_2511_11530.geomZtpMixDensity_nonneg`,
    `Papers.arxiv_2511_11530.measurable_geomZtpMixDensity`,
    `Papers.arxiv_2511_11530.geomZtpMixMeasure`,
    `Papers.arxiv_2511_11530.geomZtpMixMeasure_def`,
    `Papers.arxiv_2511_11530.integrableOn_geomZtpMixDensity`,
    `Papers.arxiv_2511_11530.integral_geomZtpMixDensity_eq_one`,
    `Papers.arxiv_2511_11530.isProbabilityMeasure_geomZtpMixMeasure`,
    `Papers.arxiv_2511_11530.geomZtpMixMeasure_singleton_zero`,
    `Papers.arxiv_2511_11530.geometric_pgf_eq_integral_ztp`,
    `Papers.arxiv_2511_11530.pgf_shiftedGeometricMeasure_eq_pgf_mixedZTPoissonMeasure`,
    `Papers.arxiv_2511_11530.shiftedGeometricMeasure_eq_mixedZTPoissonMeasure`,
    `Papers.arxiv_2511_11530.isMixedZTPoisson_shiftedGeometricMeasure`:
    mixing density `f(λ; p)` and proof that `ProbabilityTheory.shiftedGeometricMeasure p` is a
    mixed zero-truncated Poisson distribution for `p ≠ 0`, `p ≠ 1`.
  - `Papers.arxiv_2511_11530.geomZtpMixDensityExp`,
    `Papers.arxiv_2511_11530.geomZtpMixDensityExp_def`,
    `Papers.arxiv_2511_11530.geomZtpMixDensityExp_eq_div`,
    `Papers.arxiv_2511_11530.geomZtpMixDensityExp_nonneg`,
    `Papers.arxiv_2511_11530.geomZtpMixDensity_expGeomParam`,
    `Papers.arxiv_2511_11530.integrableOn_ztpPgf_mul_geomZtpMixDensityExp`,
    `Papers.arxiv_2511_11530.expGeom_pgf_eq_integral_ztp`,
    `Papers.arxiv_2511_11530.pgf_shiftedGeometricMeasure_expGeomParam_eq_integral_ztp`,
    `Papers.arxiv_2511_11530.integrableOn_ztPoisson_pmf_mul_geomZtpMixDensityExp`,
    `Papers.arxiv_2511_11530.expGeom_pmf_eq_integral_ztp`,
    `Papers.arxiv_2511_11530.shiftedGeometricMeasure_expGeomParam_pmf_eq_integral`,
    `Papers.arxiv_2511_11530.shiftedGeometricMeasure_expGeomParam_pmf_eq_integral_ztPoisson`:
    exponentially parametrized mixing density `f*(λ; s)` and both the PGF and PMF integral
    identities.
- **Concrete benchmark witness**:
  - `Papers.arxiv_2511_11530.geometric_half_isMixedZTPoisson_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_11530

/-! ### Private Exponential Integral Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun lam : ℝ ↦ Real.exp (-(r * lam))) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0
  refine IntegrableOn.congr_fun h (fun lam _ ↦ ?_) measurableSet_Ioi
  rw [neg_mul]

private lemma integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ lam in Set.Ioi (0 : ℝ), Real.exp (-(r * lam)) = r⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -r) (neg_lt_zero.mpr hr) 0
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
  rw [neg_mul]

/-! ### Shifted Geometric Distribution on `{1, 2, ...}` and Exponential Parametrization -/

/-- Probability-generating function of `ProbabilityTheory.shiftedGeometricMeasure p` on its full
convergence domain `|(1 - p) * z| < 1` for `p ≠ 0`. -/
theorem pgf_shiftedGeometricMeasure {p : unitInterval} (hp : p ≠ 0) {z : ℝ}
    (hz : |(1 - (p : ℝ)) * z| < 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure p) z =
      (p : ℝ) * z / (1 - (1 - (p : ℝ)) * z) := by
  rw [TauCeti.Probability.pgf_def, ProbabilityTheory.shiftedGeometricMeasure_def]
  simp only [id_eq]
  rw [integral_map Measurable.of_discrete.aemeasurable .of_discrete]
  have hpow : (fun n : ℕ ↦ z ^ Nat.succ n) = fun n : ℕ ↦ z * z ^ n := by
    funext n
    rw [pow_succ']
  rw [hpow, integral_const_mul, show (∫ n : ℕ, z ^ n ∂geometricMeasure p) =
      TauCeti.Probability.pgf id (geometricMeasure p) z from by simp [TauCeti.Probability.pgf_def],
    TauCeti.Probability.pgf_geometricMeasure hp hz]
  ring

/-- Probability-generating function of `ProbabilityTheory.shiftedGeometricMeasure p` on `|z| ≤ 1`
when `p ≠ 0`. -/
theorem pgf_shiftedGeometricMeasure_of_abs_le_one {p : unitInterval} (hp : p ≠ 0) {z : ℝ}
    (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure p) z =
      (p : ℝ) * z / (1 - (1 - (p : ℝ)) * z) := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have h1mp_nn : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hrad : |(1 - (p : ℝ)) * z| < 1 := by
    rw [abs_mul, abs_of_nonneg h1mp_nn]
    calc (1 - (p : ℝ)) * |z| ≤ (1 - (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left hz h1mp_nn
      _ = 1 - (p : ℝ) := mul_one _
      _ < 1 := by linarith
  exact pgf_shiftedGeometricMeasure hp hrad

/-- Exponential parameter map `s ↦ 1 - exp (-max s 0)` taking values in `unitInterval`,
corresponding to the change of variables `s = -log (1 - p)` for `s ≥ 0`. -/
def expGeomParam (s : ℝ) : unitInterval :=
  ⟨1 - Real.exp (-max s 0), by
    have h0 : 0 ≤ max s 0 := le_max_right s 0
    have h1 : Real.exp (-max s 0) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)
    have h2 : 0 < Real.exp (-max s 0) := Real.exp_pos _
    exact ⟨by linarith, by linarith⟩⟩

/-- Real coercion of `Papers.arxiv_2511_11530.expGeomParam`. -/
@[simp]
theorem expGeomParam_coe (s : ℝ) : (expGeomParam s : ℝ) = 1 - Real.exp (-max s 0) :=
  rfl

/-- For `0 ≤ s`, `(expGeomParam s : ℝ) = 1 - Real.exp (-s)`. -/
theorem expGeomParam_coe_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (expGeomParam s : ℝ) = 1 - Real.exp (-s) := by
  simp [max_eq_left hs]

/-- Measurability of `Papers.arxiv_2511_11530.expGeomParam`. -/
@[fun_prop]
theorem measurable_expGeomParam : Measurable expGeomParam :=
  Measurable.subtype_mk (by fun_prop)

/-- Measurability of `s ↦ ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))` on
`ℝ≥0`. -/
@[fun_prop]
theorem measurable_shiftedGeometricMeasure_expGeomParam :
    Measurable
      (fun s : ℝ≥0 ↦ ProbabilityTheory.shiftedGeometricMeasure (expGeomParam (s : ℝ))) := by
  simp_rw [funext ProbabilityTheory.shiftedGeometricMeasure_def]
  exact (Measure.measurable_map Nat.succ .of_discrete).comp
    (TauCeti.Probability.measurable_geometricMeasure.comp
      (measurable_expGeomParam.comp measurable_subtype_coe))

/-- For `0 < s`, `expGeomParam s ≠ 0`. -/
theorem expGeomParam_ne_zero {s : ℝ} (hs : 0 < s) : expGeomParam s ≠ 0 := by
  intro h
  have hc := congrArg (Subtype.val : unitInterval → ℝ) h
  change 1 - Real.exp (-max s 0) = 0 at hc
  rw [max_eq_left hs.le] at hc
  have hexp : Real.exp (-s) = 1 := by linarith
  rw [Real.exp_eq_one_iff, neg_eq_zero] at hexp
  exact hs.ne' hexp

/-- For every `s : ℝ`, `expGeomParam s ≠ 1`. -/
theorem expGeomParam_ne_one (s : ℝ) : expGeomParam s ≠ 1 := by
  intro h
  have hc := congrArg (Subtype.val : unitInterval → ℝ) h
  change 1 - Real.exp (-max s 0) = 1 at hc
  have hexp : Real.exp (-max s 0) = 0 := by linarith
  exact (Real.exp_pos (-max s 0)).ne' hexp

/-- Left inverse of `s ↦ 1 - exp (-s)`: for `p ∈ (0, 1)`, `expGeomParam (-log (1 - p)) = p`. -/
theorem expGeomParam_neg_log_one_sub {p : unitInterval} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    expGeomParam (-Real.log (1 - (p : ℝ))) = p := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
  have hs_nn : 0 ≤ -Real.log (1 - (p : ℝ)) :=
    neg_nonneg.mpr (Real.log_nonpos h1mp.le (by linarith))
  apply Subtype.ext
  rw [expGeomParam_coe_of_nonneg hs_nn, neg_neg, Real.exp_log h1mp]
  ring

/-- Right inverse of `p ↦ -log (1 - p)`: for `0 ≤ s`, `-log (1 - expGeomParam s) = s`. -/
theorem neg_log_one_sub_expGeomParam {s : ℝ} (hs : 0 ≤ s) :
    -Real.log (1 - (expGeomParam s : ℝ)) = s := by
  rw [expGeomParam_coe_of_nonneg hs]
  have hsub : 1 - (1 - Real.exp (-s)) = Real.exp (-s) := by ring
  rw [hsub, Real.log_exp, neg_neg]

/-- For `0 < s` and `1 ≤ x`, the PMF of
`ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)` at `x` is
`Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s))`. -/
theorem shiftedGeometricMeasure_expGeomParam_real_singleton {s : ℝ} (hs : 0 < s) {x : ℕ}
    (hx : 1 ≤ x) :
    (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)).real {x} =
      Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.mpr hx
  rw [ProbabilityTheory.shiftedGeometricMeasure_real_singleton (expGeomParam_ne_zero hs) n,
    expGeomParam_coe_of_nonneg hs.le]
  have hsub : 1 - (1 - Real.exp (-s)) = Real.exp (-s) := by ring
  rw [hsub, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    mul_comm (n : ℝ) (-s)]

/-- For `0 < s` and `|z| ≤ 1`, the PGF of
`ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)` at `z` is
`(Real.exp s - 1) * z / (Real.exp s - z)`. -/
theorem pgf_shiftedGeometricMeasure_expGeomParam {s z : ℝ} (hs : 0 < s) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)) z =
      (Real.exp s - 1) * z / (Real.exp s - z) := by
  rw [pgf_shiftedGeometricMeasure_of_abs_le_one (expGeomParam_ne_zero hs) hz,
    expGeomParam_coe_of_nonneg hs.le, Real.exp_neg]
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have hnum : (1 - (Real.exp s)⁻¹) * z = (Real.exp s - 1) * z / Real.exp s := by
    field_simp
  have hden : 1 - (1 - (1 - (Real.exp s)⁻¹)) * z = (Real.exp s - z) / Real.exp s := by
    field_simp
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ hexp_ne]

/-! ### Valero et al. (2022) Theorem 3: The Geometric Distribution as an MZTP Distribution -/

/-- Mixing density on `(0, ∞)` representing `shiftedGeometricMeasure p` as a mixed zero-truncated
Poisson distribution. -/
def geomZtpMixDensity (p lam : ℝ) : ℝ :=
  if 0 < lam then p / (1 - p) ^ 2 * Real.exp (-lam / (1 - p)) * (Real.exp lam - 1) else 0

/-- Definitional unfolding of `Papers.arxiv_2511_11530.geomZtpMixDensity`. -/
lemma geomZtpMixDensity_def (p lam : ℝ) :
    geomZtpMixDensity p lam =
      if 0 < lam then p / (1 - p) ^ 2 * Real.exp (-lam / (1 - p)) * (Real.exp lam - 1) else 0 :=
  rfl

/-- Evaluation of `geomZtpMixDensity p lam` for `0 < lam`. -/
lemma geomZtpMixDensity_of_pos (p : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    geomZtpMixDensity p lam = p / (1 - p) ^ 2 * Real.exp (-lam / (1 - p)) * (Real.exp lam - 1) := by
  simp [geomZtpMixDensity_def, hlam]

/-- Evaluation of `geomZtpMixDensity p lam` for `lam ≤ 0`. -/
lemma geomZtpMixDensity_of_nonpos (p : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    geomZtpMixDensity p lam = 0 := by
  simp [geomZtpMixDensity_def, hlam.not_gt]

/-- Nonnegativity of `geomZtpMixDensity p lam` when `0 ≤ p` and `p < 1`. -/
lemma geomZtpMixDensity_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (lam : ℝ) :
    0 ≤ geomZtpMixDensity p lam := by
  by_cases hlam : 0 < lam
  · rw [geomZtpMixDensity_of_pos p hlam]
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    have hexp1 : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam.le)
    positivity
  · rw [geomZtpMixDensity_of_nonpos p (not_lt.mp hlam)]

/-- Measurability of `lam ↦ geomZtpMixDensity p lam`. -/
@[fun_prop]
theorem measurable_geomZtpMixDensity (p : ℝ) : Measurable (geomZtpMixDensity p) := by
  simp_rw [funext (geomZtpMixDensity_def p)]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Mixing measure on `ℝ≥0` associated with `geomZtpMixDensity (p : ℝ)`. -/
def geomZtpMixMeasure (p : unitInterval) : Measure ℝ≥0 :=
  ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
    fun lam ↦ ENNReal.ofReal (geomZtpMixDensity (p : ℝ) lam)).map Real.toNNReal

/-- Definitional unfolding of `Papers.arxiv_2511_11530.geomZtpMixMeasure`. -/
lemma geomZtpMixMeasure_def (p : unitInterval) :
    geomZtpMixMeasure p =
      ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        fun lam ↦ ENNReal.ofReal (geomZtpMixDensity (p : ℝ) lam)).map Real.toNNReal :=
  rfl

private lemma geomZtpMixDensity_eq_exp_sub {p lam : ℝ} (hp1 : p < 1) (hlam : 0 < lam) :
    geomZtpMixDensity p lam =
      p / (1 - p) ^ 2 * (Real.exp (-(p / (1 - p) * lam)) - Real.exp (-((1 - p)⁻¹ * lam))) := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have he1 : -lam / (1 - p) + lam = -(p / (1 - p) * lam) := by
    field_simp [h1mp.ne']
    ring
  have he2 : -lam / (1 - p) = -((1 - p)⁻¹ * lam) := by
    field_simp [h1mp.ne']
  rw [geomZtpMixDensity_of_pos p hlam]
  calc p / (1 - p) ^ 2 * Real.exp (-lam / (1 - p)) * (Real.exp lam - 1)
      = p / (1 - p) ^ 2 *
          (Real.exp (-lam / (1 - p)) * Real.exp lam - Real.exp (-lam / (1 - p))) := by ring
    _ = p / (1 - p) ^ 2 *
          (Real.exp (-(p / (1 - p) * lam)) - Real.exp (-((1 - p)⁻¹ * lam))) := by
        rw [← Real.exp_add, he1, he2]

/-- Integrability of `geomZtpMixDensity (p : ℝ)` on `(0, ∞)` for `p ≠ 1`. -/
theorem integrableOn_geomZtpMixDensity {p : unitInterval} (hp1 : p ≠ 1) :
    IntegrableOn (geomZtpMixDensity (p : ℝ)) (Set.Ioi (0 : ℝ)) := by
  by_cases hp0 : p = 0
  · subst hp0
    have hzero : Set.EqOn (geomZtpMixDensity ((0 : unitInterval) : ℝ)) (fun _ ↦ 0)
        (Set.Ioi (0 : ℝ)) := fun lam hlam ↦ by
      simp [geomZtpMixDensity_of_pos _ (Set.mem_Ioi.mp hlam)]
    exact (integrableOn_zero (μ := volume) (s := Set.Ioi (0 : ℝ))).congr_fun hzero.symm
      measurableSet_Ioi
  · have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
    have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
    have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
    have h1 := integrableOn_exp_neg_mul_Ioi (div_pos hp_pos h1mp)
    have h2 := integrableOn_exp_neg_mul_Ioi (inv_pos.mpr h1mp)
    exact IntegrableOn.congr_fun ((h1.sub h2).const_mul ((p : ℝ) / (1 - (p : ℝ)) ^ 2))
      (fun lam hlam ↦ (geomZtpMixDensity_eq_exp_sub hp_lt (Set.mem_Ioi.mp hlam)).symm)
      measurableSet_Ioi

/-- For `p ≠ 0` and `p ≠ 1`, `geomZtpMixDensity (p : ℝ)` integrates to `1` over `(0, ∞)`. -/
theorem integral_geomZtpMixDensity_eq_one {p : unitInterval} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    ∫ lam in Set.Ioi (0 : ℝ), geomZtpMixDensity (p : ℝ) lam = 1 := by
  have hp_pos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
  have h1 := integrableOn_exp_neg_mul_Ioi (div_pos hp_pos h1mp)
  have h2 := integrableOn_exp_neg_mul_Ioi (inv_pos.mpr h1mp)
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun lam hlam ↦ geomZtpMixDensity_eq_exp_sub hp_lt (Set.mem_Ioi.mp hlam)),
    integral_const_mul, integral_sub h1 h2,
    integral_exp_neg_mul_Ioi (div_pos hp_pos h1mp), integral_exp_neg_mul_Ioi (inv_pos.mpr h1mp),
    inv_div, inv_inv]
  field_simp [hp_pos.ne', h1mp.ne']

/-- For `p ≠ 0` and `p ≠ 1`, `geomZtpMixMeasure p` is a probability measure on `ℝ≥0`. -/
theorem isProbabilityMeasure_geomZtpMixMeasure {p : unitInterval} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    IsProbabilityMeasure (geomZtpMixMeasure p) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  refine ⟨?_⟩
  rw [geomZtpMixMeasure_def, Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrableOn_geomZtpMixDensity hp1
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] geomZtpMixDensity (p : ℝ) :=
    ae_of_all _ (geomZtpMixDensity_nonneg p.2.1 hp_lt)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_geomZtpMixDensity_eq_one hp0 hp1,
    ENNReal.ofReal_one]

/-- Every `geomZtpMixMeasure p` assigns zero mass to `{0}`. -/
@[simp]
theorem geomZtpMixMeasure_singleton_zero (p : unitInterval) :
    geomZtpMixMeasure p {0} = 0 := by
  rw [geomZtpMixMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
  have hpre : Real.toNNReal ⁻¹' {(0 : ℝ≥0)} = Set.Iic (0 : ℝ) := by
    ext x
    simp
  rw [hpre, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Set.Iic_inter_Ioi]
  simp

private lemma integral_geomZtpMixMeasure_eq_integral_Ioi {p : unitInterval} (hp1 : p ≠ 1)
    {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    ∫ lam : ℝ≥0, g lam ∂(geomZtpMixMeasure p) =
      ∫ lam in Set.Ioi (0 : ℝ), g (Real.toNNReal lam) * geomZtpMixDensity (p : ℝ) lam := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  rw [geomZtpMixMeasure_def, integral_map (by fun_prop) hg.aestronglyMeasurable,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_geomZtpMixDensity (p : ℝ)).aemeasurable
      (ae_of_all _ (geomZtpMixDensity_nonneg p.2.1 hp_lt))]
  simp only [smul_eq_mul, mul_comm]

private lemma ztpPgf_mul_geomZtpMixDensity_eq {p : unitInterval} (hp1 : p ≠ 1) (z : ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensity (p : ℝ) lam =
      (p : ℝ) / (1 - (p : ℝ)) ^ 2 *
        (Real.exp (-(((1 - (p : ℝ))⁻¹ - z) * lam)) -
          Real.exp (-((1 - (p : ℝ))⁻¹ * lam))) := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
  have hexp_ne : Real.exp lam - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)).ne'
  have he1 : Real.exp (-lam / (1 - (p : ℝ))) * Real.exp (lam * z) =
      Real.exp (-(((1 - (p : ℝ))⁻¹ - z) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [h1mp.ne']
    ring
  have he2 : Real.exp (-lam / (1 - (p : ℝ))) = Real.exp (-((1 - (p : ℝ))⁻¹ * lam)) := by
    congr 1
    field_simp [h1mp.ne']
  rw [geomZtpMixDensity_of_pos (p : ℝ) hlam]
  calc ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) *
        ((p : ℝ) / (1 - (p : ℝ)) ^ 2 * Real.exp (-lam / (1 - (p : ℝ))) * (Real.exp lam - 1))
      = (p : ℝ) / (1 - (p : ℝ)) ^ 2 *
          (Real.exp (-lam / (1 - (p : ℝ))) * (Real.exp (lam * z) - 1)) := by
        field_simp [hexp_ne]
    _ = (p : ℝ) / (1 - (p : ℝ)) ^ 2 *
          (Real.exp (-(((1 - (p : ℝ))⁻¹ - z) * lam)) -
            Real.exp (-((1 - (p : ℝ))⁻¹ * lam))) := by
        rw [← he1, ← he2]; ring

/-- PGF identity for the geometric-as-MZTP representation: for `p ≠ 1` and `(1 - p) * z < 1`,
`p * z / (1 - (1 - p) * z) = ∫ lam in Ioi 0, ((exp (lam * z) - 1) / (exp lam - 1)) * f(lam; p)`. -/
theorem geometric_pgf_eq_integral_ztp {p : unitInterval} (hp1 : p ≠ 1) {z : ℝ}
    (hz : (1 - (p : ℝ)) * z < 1) :
    (p : ℝ) * z / (1 - (1 - (p : ℝ)) * z) =
      ∫ lam in Set.Ioi (0 : ℝ),
        ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensity (p : ℝ) lam := by
  have hp_lt : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 (fun h ↦ hp1 (Subtype.ext h))
  have h1mp : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt
  have hsub : (1 - (p : ℝ))⁻¹ - z = (1 - (1 - (p : ℝ)) * z) / (1 - (p : ℝ)) := by
    field_simp [h1mp.ne']
  have hrate1 : 0 < (1 - (p : ℝ))⁻¹ - z := hsub ▸ div_pos (by linarith) h1mp
  have h1 := integrableOn_exp_neg_mul_Ioi hrate1
  have h2 := integrableOn_exp_neg_mul_Ioi (inv_pos.mpr h1mp)
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun lam hlam ↦ ztpPgf_mul_geomZtpMixDensity_eq hp1 z (Set.mem_Ioi.mp hlam)),
    integral_const_mul, integral_sub h1 h2, integral_exp_neg_mul_Ioi hrate1,
    integral_exp_neg_mul_Ioi (inv_pos.mpr h1mp), hsub, inv_div, inv_inv]
  have hd_eq : 1 - (1 - (p : ℝ)) * z = 1 + (p : ℝ) * z - z := by ring
  have hd_ne : 1 + (p : ℝ) * z - z ≠ 0 := by linarith
  rw [hd_eq]
  field_simp [h1mp.ne', hd_ne]
  ring

/-- PGF equality between `ProbabilityTheory.shiftedGeometricMeasure p` and
`mixedZTPoissonMeasure (geomZtpMixMeasure p)` for `p ≠ 0`, `p ≠ 1`, and `|z| ≤ 1`. -/
theorem pgf_shiftedGeometricMeasure_eq_pgf_mixedZTPoissonMeasure {p : unitInterval} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) {z : ℝ} (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure p) z =
      TauCeti.Probability.pgf id (mixedZTPoissonMeasure (geomZtpMixMeasure p)) z := by
  have hprob := isProbabilityMeasure_geomZtpMixMeasure hp0 hp1
  have h1mp_nn : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hz_lt : (1 - (p : ℝ)) * z < 1 := by
    calc (1 - (p : ℝ)) * z ≤ (1 - (p : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.mp hz).2 h1mp_nn
      _ = 1 - (p : ℝ) := mul_one _
      _ < 1 := by linarith [unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)]
  rw [pgf_shiftedGeometricMeasure_of_abs_le_one hp0 hz,
    pgf_mixedZTPoissonMeasure (geomZtpMixMeasure p) hz]
  have hmeas : Measurable (fun r : ℝ≥0 ↦ ztpPgfFun (r : ℝ) z) :=
    (continuous_ztpPgfFun_fst z).measurable.comp measurable_subtype_coe
  rw [integral_geomZtpMixMeasure_eq_integral_Ioi hp1 hmeas]
  symm
  calc ∫ lam in Set.Ioi (0 : ℝ),
        ztpPgfFun (Real.toNNReal lam : ℝ) z * geomZtpMixDensity (p : ℝ) lam
      = ∫ lam in Set.Ioi (0 : ℝ),
          ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensity (p : ℝ) lam := by
        refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
        have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
        rw [Real.coe_toNNReal lam hlam_pos.le, ztpPgfFun_of_ne_zero hlam_pos.ne']
    _ = (p : ℝ) * z / (1 - (1 - (p : ℝ)) * z) := (geometric_pgf_eq_integral_ztp hp1 hz_lt).symm

/-- Measure identity for Valero et al. (2022) Theorem 3: for `p ≠ 0` and `p ≠ 1`,
`ProbabilityTheory.shiftedGeometricMeasure p` equals
`mixedZTPoissonMeasure (geomZtpMixMeasure p)`. -/
theorem shiftedGeometricMeasure_eq_mixedZTPoissonMeasure {p : unitInterval} (hp0 : p ≠ 0)
    (hp1 : p ≠ 1) :
    ProbabilityTheory.shiftedGeometricMeasure p = mixedZTPoissonMeasure (geomZtpMixMeasure p) := by
  have hprob := isProbabilityMeasure_geomZtpMixMeasure hp0 hp1
  refine TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  exact pgf_shiftedGeometricMeasure_eq_pgf_mixedZTPoissonMeasure hp0 hp1 (abs_lt.mpr hz).le

/-- Every interior shifted geometric distribution (`p ≠ 0`, `p ≠ 1`) belongs to `IsMixedZTPoisson`.
-/
theorem isMixedZTPoisson_shiftedGeometricMeasure {p : unitInterval} (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    IsMixedZTPoisson (ProbabilityTheory.shiftedGeometricMeasure p) :=
  ⟨geomZtpMixMeasure p, isProbabilityMeasure_geomZtpMixMeasure hp0 hp1,
    shiftedGeometricMeasure_eq_mixedZTPoissonMeasure hp0 hp1⟩

/-! ### Exponentially Parametrized Form `f*(λ; s)` (Eqs. `\label{eq:lio2}` & `\label{eq:eqT2-2}`) -/

/-- Exponentially parametrized geometric-to-ZTP mixing density `f*(λ; s)`:
`Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1)`. -/
def geomZtpMixDensityExp (lam s : ℝ) : ℝ :=
  Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1)

/-- Definitional unfolding of `Papers.arxiv_2511_11530.geomZtpMixDensityExp`. -/
lemma geomZtpMixDensityExp_def (lam s : ℝ) :
    geomZtpMixDensityExp lam s =
      Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1) :=
  rfl

/-- Reciprocal-exponential form of `geomZtpMixDensityExp lam s`:
`(1 - exp (-s)) / exp (-2 * s) * exp (-lam * exp s) * (exp lam - 1)`. -/
lemma geomZtpMixDensityExp_eq_div (lam s : ℝ) :
    geomZtpMixDensityExp lam s =
      (1 - Real.exp (-s)) / Real.exp (-2 * s) * Real.exp (-lam * Real.exp s) *
        (Real.exp lam - 1) := by
  rw [geomZtpMixDensityExp_def]
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h2 : Real.exp (-2 * s) = (Real.exp s)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [h2, Real.exp_neg]
  field_simp

/-- Nonnegativity of `geomZtpMixDensityExp lam s` for `0 ≤ s` and `0 ≤ lam`. -/
lemma geomZtpMixDensityExp_nonneg {lam s : ℝ} (hs : 0 ≤ s) (hlam : 0 ≤ lam) :
    0 ≤ geomZtpMixDensityExp lam s := by
  rw [geomZtpMixDensityExp_def]
  have h1 : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs)
  have h2 : 0 ≤ Real.exp lam - 1 := sub_nonneg.mpr (Real.one_le_exp hlam)
  positivity

/-- Identification `geomZtpMixDensity (expGeomParam s : ℝ) lam = geomZtpMixDensityExp lam s` for
`0 < s` and `0 < lam`. -/
theorem geomZtpMixDensity_expGeomParam {s lam : ℝ} (hs : 0 < s) (hlam : 0 < lam) :
    geomZtpMixDensity (expGeomParam s : ℝ) lam = geomZtpMixDensityExp lam s := by
  rw [geomZtpMixDensity_of_pos _ hlam, expGeomParam_coe_of_nonneg hs.le, geomZtpMixDensityExp_def]
  have hexp_ne : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  have h1mp : 1 - (1 - Real.exp (-s)) = (Real.exp s)⁻¹ := by
    rw [Real.exp_neg]
    ring
  have hexp_arg : -lam / (1 - (1 - Real.exp (-s))) = -lam * Real.exp s := by
    rw [h1mp, div_inv_eq_mul]
  rw [hexp_arg, h1mp, Real.exp_neg]
  field_simp

private lemma ztpPgf_mul_geomZtpMixDensityExp_eq (s z : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensityExp lam s =
      Real.exp s * (Real.exp s - 1) *
        (Real.exp (-((Real.exp s - z) * lam)) - Real.exp (-(Real.exp s * lam))) := by
  have hexp_ne : Real.exp lam - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hlam)).ne'
  have he1 : Real.exp (-lam * Real.exp s) * Real.exp (lam * z) =
      Real.exp (-((Real.exp s - z) * lam)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp (-lam * Real.exp s) = Real.exp (-(Real.exp s * lam)) := by
    congr 1
    ring
  rw [geomZtpMixDensityExp_def]
  calc ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) *
        (Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1))
      = Real.exp s * (Real.exp s - 1) *
          (Real.exp (-lam * Real.exp s) * (Real.exp (lam * z) - 1)) := by
        field_simp [hexp_ne]
    _ = Real.exp s * (Real.exp s - 1) *
          (Real.exp (-((Real.exp s - z) * lam)) - Real.exp (-(Real.exp s * lam))) := by
        rw [← he1, ← he2]; ring

/-- Integrability of the ZTP PGF kernel weighted by `geomZtpMixDensityExp · s` on `(0, ∞)` for
`z < Real.exp s`. -/
theorem integrableOn_ztpPgf_mul_geomZtpMixDensityExp (s z : ℝ) (hz : z < Real.exp s) :
    IntegrableOn
      (fun lam : ℝ ↦ ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) *
        geomZtpMixDensityExp lam s)
      (Set.Ioi (0 : ℝ)) := by
  have h1 := integrableOn_exp_neg_mul_Ioi (sub_pos.mpr hz)
  have h2 := integrableOn_exp_neg_mul_Ioi (Real.exp_pos s)
  exact IntegrableOn.congr_fun ((h1.sub h2).const_mul (Real.exp s * (Real.exp s - 1)))
    (fun lam hlam ↦ (ztpPgf_mul_geomZtpMixDensityExp_eq s z (Set.mem_Ioi.mp hlam)).symm)
    measurableSet_Ioi

/-- Exponentially parametrized ZTP PGF identity: for `z < Real.exp s`,
`(exp s - 1) * z / (exp s - z) =
  ∫ lam in Ioi 0, ((exp (lam * z) - 1) / (exp lam - 1)) * f*(lam; s)`. -/
theorem expGeom_pgf_eq_integral_ztp (s z : ℝ) (hz : z < Real.exp s) :
    (Real.exp s - 1) * z / (Real.exp s - z) =
      ∫ lam in Set.Ioi (0 : ℝ),
        ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensityExp lam s := by
  have hrate1 : 0 < Real.exp s - z := sub_pos.mpr hz
  have hrate2 : 0 < Real.exp s := Real.exp_pos s
  have h1 := integrableOn_exp_neg_mul_Ioi hrate1
  have h2 := integrableOn_exp_neg_mul_Ioi hrate2
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun lam hlam ↦ ztpPgf_mul_geomZtpMixDensityExp_eq s z (Set.mem_Ioi.mp hlam)),
    integral_const_mul, integral_sub h1 h2,
    integral_exp_neg_mul_Ioi hrate1, integral_exp_neg_mul_Ioi hrate2]
  field_simp [hrate2.ne', hrate1.ne']
  ring

/-- For `0 < s` and `|z| ≤ 1`, the PGF of
`ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)` equals the ZTP PGF integral against
`geomZtpMixDensityExp · s`. -/
theorem pgf_shiftedGeometricMeasure_expGeomParam_eq_integral_ztp {s z : ℝ} (hs : 0 < s)
    (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)) z =
      ∫ lam in Set.Ioi (0 : ℝ),
        ((Real.exp (lam * z) - 1) / (Real.exp lam - 1)) * geomZtpMixDensityExp lam s := by
  have hz_lt : z < Real.exp s := (abs_le.mp hz).2.trans_lt (Real.one_lt_exp_iff.mpr hs)
  rw [pgf_shiftedGeometricMeasure_expGeomParam hs hz, expGeom_pgf_eq_integral_ztp s z hz_lt]

private lemma ztPoisson_pmf_mul_geomZtpMixDensityExp_eq (s : ℝ) (x : ℕ) {lam : ℝ}
    (hlam : 0 < lam) :
    (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * x !)) * geomZtpMixDensityExp lam s =
      (Real.exp s * (Real.exp s - 1) / (x ! : ℝ)) * (lam ^ x * Real.exp (-(Real.exp s * lam))) := by
  have h1m_ne : 1 - Real.exp (-lam) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).ne'
  have hfac_ne : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
  have he : Real.exp (-lam) * (Real.exp lam - 1) = 1 - Real.exp (-lam) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [geomZtpMixDensityExp_def]
  calc (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * x !)) *
        (Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * (Real.exp lam - 1))
      = (Real.exp s * (Real.exp s - 1) * Real.exp (-lam * Real.exp s) * lam ^ x / (x ! : ℝ)) *
          ((Real.exp (-lam) * (Real.exp lam - 1)) / (1 - Real.exp (-lam))) := by
        field_simp [h1m_ne, hfac_ne]
    _ = (Real.exp s * (Real.exp s - 1) / (x ! : ℝ)) *
          (lam ^ x * Real.exp (-(Real.exp s * lam))) := by
        rw [he, div_self h1m_ne, mul_one, mul_comm (Real.exp s) lam, neg_mul]
        ring

/-- Integrability of the ZTP PMF kernel weighted by `geomZtpMixDensityExp · s` on `(0, ∞)`. -/
theorem integrableOn_ztPoisson_pmf_mul_geomZtpMixDensityExp (s : ℝ) (x : ℕ) :
    IntegrableOn
      (fun lam : ℝ ↦
        (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * x !)) *
          geomZtpMixDensityExp lam s)
      (Set.Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun
    ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi x (Real.exp_pos s)).const_mul
      (Real.exp s * (Real.exp s - 1) / (x ! : ℝ)))
    (fun _ hlam ↦
      (ztPoisson_pmf_mul_geomZtpMixDensityExp_eq s x (Set.mem_Ioi.mp hlam)).symm)
    measurableSet_Ioi

/-- Raw exponentially parametrized PMF-integral identity: for every `s : ℝ` and `x : ℕ`,
`exp (-s * ((x : ℝ) - 1)) * (1 - exp (-s)) =
  ∫ lam in Ioi 0, (exp (-lam) * lam ^ x / ((1 - exp (-lam)) * x!)) * f*(lam; s)`. -/
theorem expGeom_pmf_eq_integral_ztp (s : ℝ) (x : ℕ) :
    Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s)) =
      ∫ lam in Set.Ioi (0 : ℝ),
        (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * x !)) *
          geomZtpMixDensityExp lam s := by
  have hexp_pos : 0 < Real.exp s := Real.exp_pos s
  have hfac_ne : (x ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero x)
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun lam hlam ↦ ztPoisson_pmf_mul_geomZtpMixDensityExp_eq s x (Set.mem_Ioi.mp hlam)),
    integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi x hexp_pos]
  have hpow : Real.exp s ^ (x + 1) = Real.exp s * Real.exp (s * (x : ℝ)) := by
    rw [pow_succ', ← Real.exp_nat_mul, mul_comm s (x : ℝ)]
  have hexp_lhs : Real.exp (-s * ((x : ℝ) - 1)) * (1 - Real.exp (-s)) =
      (Real.exp s - 1) / Real.exp (s * (x : ℝ)) := by
    have h1 : Real.exp (-s * ((x : ℝ) - 1)) = Real.exp s * (Real.exp (s * (x : ℝ)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      congr 1
      ring
    rw [h1, Real.exp_neg]
    field_simp [hexp_pos.ne', (Real.exp_pos (s * (x : ℝ))).ne']
  rw [hpow, hexp_lhs]
  field_simp [hexp_pos.ne', (Real.exp_pos (s * (x : ℝ))).ne', hfac_ne]

/-- PMF ZTP-mixture identity for `ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)`: for
`0 < s` and `1 ≤ x`, `(ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)).real {x} =
  ∫ lam in Ioi 0, (exp (-lam) * lam ^ x / ((1 - exp (-lam)) * x!)) * f*(lam; s)`. -/
theorem shiftedGeometricMeasure_expGeomParam_pmf_eq_integral {s : ℝ} (hs : 0 < s) {x : ℕ}
    (hx : 1 ≤ x) :
    (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)).real {x} =
      ∫ lam in Set.Ioi (0 : ℝ),
        (Real.exp (-lam) * lam ^ x / ((1 - Real.exp (-lam)) * x !)) *
          geomZtpMixDensityExp lam s := by
  rw [shiftedGeometricMeasure_expGeomParam_real_singleton hs hx, expGeom_pmf_eq_integral_ztp s x]

/-- Version of `shiftedGeometricMeasure_expGeomParam_pmf_eq_integral` expressed directly via
`ztPoissonMeasure (Real.toNNReal lam)`. -/
theorem shiftedGeometricMeasure_expGeomParam_pmf_eq_integral_ztPoisson {s : ℝ} (hs : 0 < s)
    {x : ℕ} (hx : 1 ≤ x) :
    (ProbabilityTheory.shiftedGeometricMeasure (expGeomParam s)).real {x} =
      ∫ lam in Set.Ioi (0 : ℝ),
        (ztPoissonMeasure (Real.toNNReal lam)).real {x} * geomZtpMixDensityExp lam s := by
  rw [shiftedGeometricMeasure_expGeomParam_pmf_eq_integral hs hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
  have hnn_ne : Real.toNNReal lam ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact hlam_pos.not_ge
  have hx_ne : x ≠ 0 := Nat.pos_iff_ne_zero.mp hx
  rw [ztPoissonMeasure_real_singleton_exp_neg hnn_ne hx_ne, Real.coe_toNNReal lam hlam_pos.le]

/-! ### Concrete Benchmark Witness -/

/-- Benchmark witness for the geometric-as-MZTP representation at `p = 1 / 2`: `geomZtpMixMeasure`
is a probability measure mixing `ztPoissonMeasure` into
`ProbabilityTheory.shiftedGeometricMeasure (1 / 2)`, with PGF `1 / 3` at `z = 1 / 2`. -/
theorem geometric_half_isMixedZTPoisson_witness :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    IsProbabilityMeasure (geomZtpMixMeasure p) ∧
      ProbabilityTheory.shiftedGeometricMeasure p = mixedZTPoissonMeasure (geomZtpMixMeasure p) ∧
      IsMixedZTPoisson (ProbabilityTheory.shiftedGeometricMeasure p) ∧
      TauCeti.Probability.pgf id (ProbabilityTheory.shiftedGeometricMeasure p) (1 / 2) = 1 / 3 := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp0 : p ≠ 0 := by
    intro h
    have hcoe := congrArg (Subtype.val : unitInterval → ℝ) h
    change (1 / 2 : ℝ) = 0 at hcoe
    norm_num at hcoe
  have hp1 : p ≠ 1 := by
    intro h
    have hcoe := congrArg (Subtype.val : unitInterval → ℝ) h
    change (1 / 2 : ℝ) = 1 at hcoe
    norm_num at hcoe
  refine ⟨isProbabilityMeasure_geomZtpMixMeasure hp0 hp1,
    shiftedGeometricMeasure_eq_mixedZTPoissonMeasure hp0 hp1,
    isMixedZTPoisson_shiftedGeometricMeasure hp0 hp1, ?_⟩
  rw [pgf_shiftedGeometricMeasure_of_abs_le_one hp0 (z := 1 / 2) (by norm_num)]
  change (1 / 2 : ℝ) * (1 / 2) / (1 - (1 - 1 / 2) * (1 / 2)) = 1 / 3
  norm_num

end Papers.arxiv_2511_11530

end
