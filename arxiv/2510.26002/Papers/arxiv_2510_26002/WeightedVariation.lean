module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.WeightedVariation
public import Papers.arxiv_2510_26002.PearsonVajda

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Weighted Total Variation Representations and Rényi Divergence Power CKP Bounds

Pearson–Vajda Hölder bounds, Rényi divergence power integral-difference bounds across
$1 < \alpha \le 2$ and $2 \le \alpha$, dominating-measure density, Radon–Nikodym, and dual
test-function representations of `MeasureTheory.efVariationDist` and `MeasureTheory.fVariationDist`,
and the resulting weighted CKP inequalities in terms of $\|w\|_\beta$ and $T_\alpha(\nu \Vert \mu)$.

## Main declarations

* `Papers.arxiv_2510_26002.ac_of_pearsonVajdaDist_ne_top`,
  `Papers.arxiv_2510_26002.memLp_toReal_rnDeriv_of_pearsonVajdaDist_ne_top`,
  `Papers.arxiv_2510_26002.integrable_of_memLp_renyiConj_of_pearsonVajdaDist_ne_top`,
  `Papers.arxiv_2510_26002.integrable_of_memLp_renyiConj_of_tsallisDiv_ne_top`: absolute
  continuity and Hölder integrability of $u \in L^\beta(\mu)$ against $\nu$.
* `Papers.arxiv_2510_26002.ofReal_abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist`,
  `Papers.arxiv_2510_26002.abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist`: Pearson–Vajda
  Hölder bound $|\int u\,d\nu - \int u\,d\mu| \le \|u\|_\beta \chi_\alpha(\nu, \mu)^{1/\alpha}$.
* `Papers.arxiv_2510_26002.ofReal_abs_integral_sub_le_tsallisDiv_of_le_two`,
  `Papers.arxiv_2510_26002.abs_integral_sub_le_tsallisDiv_of_le_two`,
  `Papers.arxiv_2510_26002.abs_integral_sub_le_sqrt_tsallisDiv_of_le_one`,
  `Papers.arxiv_2510_26002.abs_integral_sub_le_rpow_tsallisDiv_of_one_le`,
  `Papers.arxiv_2510_26002.ofReal_abs_integral_sub_le_tsallisDiv_of_two_le`,
  `Papers.arxiv_2510_26002.abs_integral_sub_le_tsallisDiv_of_two_le`: Rényi divergence power
  bounds on $|\int u\,d\nu - \int u\,d\mu|$ for $1 < \alpha \le 2$ and $2 \le \alpha$.
* `Papers.arxiv_2510_26002.integral_posPart_sub_integral_negPart_toSignedMeasure_sub`,
  `Papers.arxiv_2510_26002.efVariationDist_le_of_forall_abs_integral_sub_le`,
  `Papers.arxiv_2510_26002.efVariationDist_eq_iSup_abs_integral_sub`,
  `Papers.arxiv_2510_26002.integral_withDensity_sub_integral_withDensity`,
  `Papers.arxiv_2510_26002.efVariationDist_withDensity_eq_lintegral`,
  `Papers.arxiv_2510_26002.efVariationDist_of_ac`,
  `Papers.arxiv_2510_26002.fVariationDist_of_ac`: dual test-function, dominating-measure density,
  and Radon–Nikodym representations of weighted total variation distance.
* `Papers.arxiv_2510_26002.efVariationDist_le_tsallisDiv_of_le_two`,
  `Papers.arxiv_2510_26002.fVariationDist_le_tsallisDiv_of_le_two`,
  `Papers.arxiv_2510_26002.efVariationDist_le_inv_mul_tsallisDiv_of_two_le`,
  `Papers.arxiv_2510_26002.fVariationDist_le_inv_mul_tsallisDiv_of_two_le`,
  `Papers.arxiv_2510_26002.efVariationDist_le_tsallisDiv_of_two_le`,
  `Papers.arxiv_2510_26002.fVariationDist_le_tsallisDiv_of_two_le`: weighted CKP inequalities.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`), Section 1
  (line `159`), Section 2 Theorem 2.1 (equations `(2.2)`–`(2.3)`, lines `229`–`238`), and Section 11
  (equation `(11.3)`, Proposition 11.2 equations `(11.5)`–`(11.7)`, line `1605`, and Proof of
  Theorem 2.1 at lines `1544`–`1629`).

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

/-! ### Pearson–Vajda Hölder bounds and Rényi divergence power integral-difference bounds -/

section IntegralSubBounds

variable {E : Type*} [MeasurableSpace E]

/-- Finiteness of $\chi_\alpha(\nu, \mu)$ forces $\nu \ll \mu$. -/
theorem ac_of_pearsonVajdaDist_ne_top {α : ℝ} {ν μ : Measure E}
    (hchi : pearsonVajdaDist α ν μ ≠ ∞) : ν ≪ μ := by
  by_contra hnac; exact hchi (pearsonVajdaDist_of_not_ac α hnac)

/-- When $1 < \alpha$, $\mu$ is finite, and $\chi_\alpha(\nu, \mu) \ne \infty$, the Radon–Nikodym
derivative `(ν.rnDeriv μ ·).toReal` belongs to $L^\alpha(\mu)$. -/
theorem memLp_toReal_rnDeriv_of_pearsonVajdaDist_ne_top {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsFiniteMeasure μ] (hchi : pearsonVajdaDist α ν μ ≠ ∞) :
    MemLp (fun x ↦ (ν.rnDeriv μ x).toReal) (ENNReal.ofReal α) μ := by
  have hsub := (memLp_rnDeriv_sub_one_iff_pearsonVajdaDist_ne_top hα
    (ac_of_pearsonVajdaDist_ne_top hchi)).mpr hchi
  exact (memLp_congr_ae (.of_forall fun x ↦ by simp)).mp (hsub.add (memLp_const (1 : ℝ)))

/-- When $1 < \alpha$, $\nu$ and $\mu$ are finite measures, $u \in L^\beta(\mu)$, and
$\chi_\alpha(\nu, \mu) \ne \infty$, the function $u$ is Bochner-integrable under $\nu$. -/
theorem integrable_of_memLp_renyiConj_of_pearsonVajdaDist_ne_top {α : ℝ} (hα : 1 < α)
    {ν μ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hchi : pearsonVajdaDist α ν μ ≠ ∞) :
    Integrable u ν := by
  have hmul : Integrable (fun x ↦ u x * (ν.rnDeriv μ x).toReal) μ := by
    simpa [mul_comm] using integrable_mul_of_memLp hα
      (memLp_toReal_rnDeriv_of_pearsonVajdaDist_ne_top hα hchi) hu
  have hwd := (integrable_withDensity_iff (Measure.measurable_rnDeriv ν μ)
    (Measure.rnDeriv_lt_top ν μ)).mpr hmul
  rwa [Measure.withDensity_rnDeriv_eq ν μ (ac_of_pearsonVajdaDist_ne_top hchi)] at hwd

/-- When $1 < \alpha$, $\nu$ and $\mu$ are probability measures, $u \in L^\beta(\mu)$, and
$T_\alpha(\nu \Vert \mu) \ne \infty$, the function $u$ is Bochner-integrable under $\nu$. -/
theorem integrable_of_memLp_renyiConj_of_tsallisDiv_ne_top {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hfin : tsallisDiv α ν μ ≠ ∞) :
    Integrable u ν :=
  integrable_of_memLp_renyiConj_of_pearsonVajdaDist_ne_top hα hu
    (memLp_rnDeriv_sub_one_of_tsallisDiv_ne_top hα hfin).2

private lemma integrable_and_integral_sub_rnDeriv {ν μ : Measure E} [IsFiniteMeasure ν]
    [SigmaFinite μ] (hνμ : ν ≪ μ) {u : E → ℝ} (huν : Integrable u ν) (huμ : Integrable u μ) :
    Integrable (fun x ↦ u x * ((ν.rnDeriv μ x).toReal - 1)) μ ∧
      ∫ x, u x ∂ν - ∫ x, u x ∂μ = ∫ x, u x * ((ν.rnDeriv μ x).toReal - 1) ∂μ := by
  have hwd : Integrable u (μ.withDensity (ν.rnDeriv μ)) := by
    rwa [Measure.withDensity_rnDeriv_eq ν μ hνμ]
  have huf := (integrable_withDensity_iff (Measure.measurable_rnDeriv ν μ)
    (Measure.rnDeriv_lt_top ν μ)).mp hwd
  refine ⟨(huf.sub huμ).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring), ?_⟩
  have hint_ν : ∫ x, u x ∂ν = ∫ x, u x * (ν.rnDeriv μ x).toReal ∂μ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hνμ]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν μ)
      (Measure.rnDeriv_lt_top ν μ)]
    exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hint_ν, ← integral_sub huf huμ]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Extended-nonnegative Pearson–Vajda Hölder bound for finite measures $\nu \ll \mu$, $1 < \alpha$,
$u \in L^\beta(\mu)$, and $u$ integrable under $\nu$:
`ENNReal.ofReal |∫ u dν - ∫ u dμ| ≤ ‖u‖_{L^β(μ)} * χ_α(ν, μ)^{1/α}`. -/
theorem ofReal_abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist {α : ℝ} (hα : 1 < α)
    {ν μ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hνμ : ν ≪ μ) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (huν : Integrable u ν) :
    ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      eLpNorm u (ENNReal.ofReal (renyiConj α)) μ * pearsonVajdaDist α ν μ ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hβ0 : 0 < renyiConj α := renyiConj_pos hα
  have huμ : Integrable u μ := hu.integrable (ENNReal.one_le_ofReal.mpr (one_lt_renyiConj hα).le)
  obtain ⟨hdiff_int, hdiff_eq⟩ := integrable_and_integral_sub_rnDeriv hνμ huν huμ
  have habs_le : |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      ∫ x, |u x| * |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
    rw [hdiff_eq]
    exact abs_integral_le_integral_abs.trans_eq
      (integral_congr_ae (.of_forall fun x ↦ abs_mul (u x) _))
  have hint_abs : Integrable (fun x ↦ |u x| * |(ν.rnDeriv μ x).toReal - 1|) μ :=
    hdiff_int.abs.congr (.of_forall fun x ↦ abs_mul (u x) _)
  let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |(ν.rnDeriv μ x).toReal - 1|
  have hg_meas : AEMeasurable g μ :=
    (continuous_abs.measurable.comp
      ((Measure.measurable_rnDeriv ν μ).ennreal_toReal.sub_const 1)).ennreal_ofReal.aemeasurable
  calc
    ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ|
      ≤ ∫⁻ x, ENNReal.ofReal (|u x| * |(ν.rnDeriv μ x).toReal - 1|) ∂μ :=
        (ENNReal.ofReal_le_ofReal habs_le).trans_eq (ofReal_integral_eq_lintegral_ofReal hint_abs
          (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    _ = ∫⁻ x, ((fun y ↦ ‖u y‖ₑ) * g) x ∂μ := lintegral_congr fun _ ↦ by
        simp only [Pi.mul_apply, g, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (abs_nonneg _)]
    _ ≤ (∫⁻ x, ‖u x‖ₑ ^ renyiConj α ∂μ) ^ (1 / renyiConj α) * (∫⁻ x, g x ^ α ∂μ) ^ (1 / α) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq μ (holderConjugate_renyiConj hα).symm
          hu.aestronglyMeasurable.eNorm hg_meas
    _ = eLpNorm u (ENNReal.ofReal (renyiConj α)) μ * pearsonVajdaDist α ν μ ^ (1 / α) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hβ0).ne'
            ENNReal.ofReal_ne_top hu.aestronglyMeasurable,
          ENNReal.toReal_ofReal hβ0.le, pearsonVajdaDist_of_ac α hνμ]
        congr 2
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hα0.le

private lemma toReal_le_mul_toReal_mul {e b d : ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (hb : b ≠ ∞)
    (hd : d ≠ ∞) (hle : e ≤ ENNReal.ofReal c * b * d) :
    e.toReal ≤ c * b.toReal * d.toReal := by
  have hfin := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c)) hb) hd
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono hfin hle

/-- Real-valued Pearson–Vajda Hölder bound for probability measures $\nu$ and $\mu$, $1 < \alpha$,
$u \in L^\beta(\mu)$, and $\chi_\alpha(\nu, \mu) \ne \infty$:
`|\int u\,d\nu - \int u\,d\mu| \le \|u\|_{L^\beta(\mu)} \chi_\alpha(\nu, \mu)^{1/\alpha}`. -/
theorem abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hchi : pearsonVajdaDist α ν μ ≠ ∞) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      (eLpNorm u (ENNReal.ofReal (renyiConj α)) μ).toReal *
        (pearsonVajdaDist α ν μ).toReal ^ (1 / α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have henn := ofReal_abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist hα
    (ac_of_pearsonVajdaDist_ne_top hchi) hu
    (integrable_of_memLp_renyiConj_of_pearsonVajdaDist_ne_top hα hu hchi)
  have h := toReal_le_mul_toReal_mul zero_le_one hu.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / α) hchi) (by simpa using henn)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), one_mul, ← ENNReal.toReal_rpow] at h

/-- Extended-nonnegative Rényi divergence power bound for $1 < \alpha \le 2$, probability measures
$\nu \ll \mu$, $u \in L^\beta(\mu)$, and $u$ integrable under $\nu$:
`ENNReal.ofReal |∫ u dν - ∫ u dμ| ≤ (16 / 3) * ‖u‖_{L^β(μ)} * max(T_α^{1/2}, T_α^{1/α})`. -/
theorem ofReal_abs_integral_sub_le_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (huν : Integrable u ν) :
    ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      ENNReal.ofReal (16 / 3 : ℝ) * eLpNorm u (ENNReal.ofReal (renyiConj α)) μ *
        max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α_nn : 0 ≤ 1 / α := by positivity
  have hc_pow : ENNReal.ofReal (16 / 3 : ℝ) ^ (1 / α) ≤ ENNReal.ofReal (16 / 3 : ℝ) := by
    conv_rhs => rw [← ENNReal.rpow_one (ENNReal.ofReal (16 / 3 : ℝ))]
    exact ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.mpr (by norm_num))
      ((div_le_one hα0).mpr hα.le)
  have hmono : Monotone (fun t : ℝ≥0∞ ↦ t ^ (1 / α)) :=
    fun _ _ hxy ↦ ENNReal.rpow_le_rpow hxy h1α_nn
  have hchi_rpow : pearsonVajdaDist α ν μ ^ (1 / α) ≤
      ENNReal.ofReal (16 / 3 : ℝ) *
        max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) := by
    calc
      pearsonVajdaDist α ν μ ^ (1 / α)
        ≤ (ENNReal.ofReal (16 / 3 : ℝ) *
            max (tsallisDiv α ν μ) (tsallisDiv α ν μ ^ (α / 2))) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (pearsonVajdaDist_le_mul_max_tsallisDiv_of_le_two hα hα2 ν μ) h1α_nn
      _ = ENNReal.ofReal (16 / 3 : ℝ) ^ (1 / α) *
            max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1α_nn, hmono.map_max, ← ENNReal.rpow_mul,
            show α / 2 * (1 / α) = (1 / 2 : ℝ) by field_simp [hα0.ne'], max_comm]
      _ ≤ ENNReal.ofReal (16 / 3 : ℝ) *
            max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) :=
          mul_le_mul_of_nonneg_right hc_pow zero_le
  exact (ofReal_abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist hα hνμ hu huν).trans
    ((mul_le_mul_of_nonneg_left hchi_rpow zero_le).trans_eq
      (by rw [← mul_assoc, mul_comm (eLpNorm u _ _)]))

private lemma max_rpow_tsallisDiv_fin_and_toReal {α : ℝ} (hα : 1 < α) {ν μ : Measure E}
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) ≠ ∞ ∧
      (max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α))).toReal =
        max (Real.sqrt (tsallisDiv α ν μ).toReal) ((tsallisDiv α ν μ).toReal ^ (1 / α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1 : tsallisDiv α ν μ ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin
  have h2 : tsallisDiv α ν μ ^ (1 / α) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / α) hfin
  refine ⟨(max_lt_iff.mpr ⟨h1.lt_top, h2.lt_top⟩).ne, ?_⟩
  have hmax : (max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α))).toReal =
      max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)).toReal (tsallisDiv α ν μ ^ (1 / α)).toReal := by
    rcases le_total (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) with hle | hge
    · rw [max_eq_right hle, max_eq_right (ENNReal.toReal_mono h2 hle)]
    · rw [max_eq_left hge, max_eq_left (ENNReal.toReal_mono h1 hge)]
  rw [hmax, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow]

/-- Real-valued Rényi divergence power bound for $1 < \alpha \le 2$, probability measures $\nu$ and
$\mu$, $u \in L^\beta(\mu)$, and $T_\alpha(\nu \Vert \mu) \ne \infty$:
$|\int u\,d\nu - \int u\,d\mu| \le (16 / 3) \|u\|_\beta \max(\sqrt{T_\alpha}, T_\alpha^{1/\alpha})$.
-/
theorem abs_integral_sub_le_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hfin : tsallisDiv α ν μ ≠ ∞) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      (16 / 3 : ℝ) * (eLpNorm u (ENNReal.ofReal (renyiConj α)) μ).toReal *
        max (Real.sqrt (tsallisDiv α ν μ).toReal) ((tsallisDiv α ν μ).toReal ^ (1 / α)) := by
  obtain ⟨hmax_fin, hmax_eq⟩ := max_rpow_tsallisDiv_fin_and_toReal hα hfin
  have h := toReal_le_mul_toReal_mul (by norm_num) hu.eLpNorm_ne_top hmax_fin
    (ofReal_abs_integral_sub_le_tsallisDiv_of_le_two hα hα2 (ac_of_tsallisDiv_ne_top hα hfin) hu
      (integrable_of_memLp_renyiConj_of_tsallisDiv_ne_top hα hu hfin))
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), hmax_eq] at h

/-- Small-divergence Rényi power bound when $1 < \alpha \le 2$, $u \in L^\beta(\mu)$, and
$T_\alpha(\nu \Vert \mu) \le 1$:
`|\int u\,d\nu - \int u\,d\mu| \le (16 / 3) \|u\|_{L^\beta(\mu)} \sqrt{T_\alpha(\nu \Vert \mu)}`. -/
theorem abs_integral_sub_le_sqrt_tsallisDiv_of_le_one {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hle1 : tsallisDiv α ν μ ≤ 1) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      (16 / 3 : ℝ) * (eLpNorm u (ENNReal.ofReal (renyiConj α)) μ).toReal *
        Real.sqrt (tsallisDiv α ν μ).toReal := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hfin : tsallisDiv α ν μ ≠ ∞ := (hle1.trans_lt ENNReal.one_lt_top).ne
  have ht_le1 : (tsallisDiv α ν μ).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hpow_le : (tsallisDiv α ν μ).toReal ^ (1 / α) ≤ Real.sqrt (tsallisDiv α ν μ).toReal := by
    rw [Real.sqrt_eq_rpow]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := tsallisDiv α ν μ)) with ht0 | ht_pos
    · rw [← ht0, Real.zero_rpow (by positivity), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le1 (one_div_le_one_div_of_le hα0 hα2)
  have hbound := abs_integral_sub_le_tsallisDiv_of_le_two hα hα2 hu hfin
  rwa [max_eq_left hpow_le] at hbound

/-- Large-divergence Rényi power bound when $1 < \alpha \le 2$, $u \in L^\beta(\mu)$,
$1 \le T_\alpha(\nu \Vert \mu)$, and $T_\alpha(\nu \Vert \mu) \ne \infty$:
`|\int u\,d\nu - \int u\,d\mu| \le (16 / 3) \|u\|_{L^\beta(\mu)} T_\alpha^{1/\alpha}`. -/
theorem abs_integral_sub_le_rpow_tsallisDiv_of_one_le {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2)
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hge1 : 1 ≤ tsallisDiv α ν μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      (16 / 3 : ℝ) * (eLpNorm u (ENNReal.ofReal (renyiConj α)) μ).toReal *
        (tsallisDiv α ν μ).toReal ^ (1 / α) := by
  have ht_ge1 : 1 ≤ (tsallisDiv α ν μ).toReal := by simpa using ENNReal.toReal_mono hfin hge1
  have hsqrt_le : Real.sqrt (tsallisDiv α ν μ).toReal ≤ (tsallisDiv α ν μ).toReal ^ (1 / α) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht_ge1
      (one_div_le_one_div_of_le (zero_lt_one.trans hα) hα2)
  have hbound := abs_integral_sub_le_tsallisDiv_of_le_two hα hα2 hu hfin
  rwa [max_eq_right hsqrt_le] at hbound

private lemma rpow_inv_mul_three_rpow_le {α : ℝ} (hα : 2 ≤ α) :
    (α⁻¹ * (3 : ℝ) ^ α) ^ (1 / α) ≤ α⁻¹ * (3 : ℝ) ^ α := by
  have hα0 : 0 < α := by linarith
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  have hα_le_pow : α ≤ (3 : ℝ) ^ (α - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_comm]
    have hmul : α - 1 ≤ (α - 1) * Real.log 3 := by
      simpa using mul_le_mul_of_nonneg_left hlog3 (by linarith : 0 ≤ α - 1)
    linarith [Real.add_one_le_exp ((α - 1) * Real.log 3)]
  have h3_le : (3 : ℝ) ≤ α⁻¹ * (3 : ℝ) ^ α := by
    rw [le_inv_mul_iff₀ hα0, mul_comm]
    calc
      3 * α ≤ 3 * (3 : ℝ) ^ (α - 1) := mul_le_mul_of_nonneg_left hα_le_pow (by norm_num)
      _ = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (α - 1) := by rw [Real.rpow_one]
      _ = (3 : ℝ) ^ α := by rw [← Real.rpow_add (by norm_num)]; ring_nf
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ α⁻¹ * (3 : ℝ) ^ α)
    ((div_le_one hα0).mpr (by linarith))).trans_eq (Real.rpow_one _)

/-- Extended-nonnegative Rényi divergence power bound for $2 \le \alpha$, probability measures
$\nu \ll \mu$, $u \in L^\beta(\mu)$, and $u$ integrable under $\nu$:
`ENNReal.ofReal |∫ u dν - ∫ u dμ| ≤ α⁻¹ * 3^α * ‖u‖_{L^β(μ)} * T_α(ν ‖ μ)^{1/α}`. -/
theorem ofReal_abs_integral_sub_le_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (huν : Integrable u ν) :
    ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * eLpNorm u (ENNReal.ofReal (renyiConj α)) μ *
        tsallisDiv α ν μ ^ (1 / α) := by
  have hα1 : 1 < α := by linarith
  have h1α_nn : 0 ≤ 1 / α := by positivity
  have hchi_rpow : pearsonVajdaDist α ν μ ^ (1 / α) ≤
      ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * tsallisDiv α ν μ ^ (1 / α) := by
    calc
      pearsonVajdaDist α ν μ ^ (1 / α)
        ≤ (ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * tsallisDiv α ν μ) ^ (1 / α) :=
          ENNReal.rpow_le_rpow (pearsonVajdaDist_le_tsallisDiv_of_two_le hα ν μ) h1α_nn
      _ = ENNReal.ofReal ((α⁻¹ * (3 : ℝ) ^ α) ^ (1 / α)) * tsallisDiv α ν μ ^ (1 / α) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h1α_nn,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) h1α_nn]
      _ ≤ ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * tsallisDiv α ν μ ^ (1 / α) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (rpow_inv_mul_three_rpow_le hα))
            zero_le
  exact (ofReal_abs_integral_sub_le_eLpNorm_mul_pearsonVajdaDist hα1 hνμ hu huν).trans
    ((mul_le_mul_of_nonneg_left hchi_rpow zero_le).trans_eq
      (by rw [← mul_assoc, mul_comm (eLpNorm u _ _)]))

/-- Real-valued Rényi divergence power bound for $2 \le \alpha$, probability measures $\nu$ and
$\mu$, $u \in L^\beta(\mu)$, and $T_\alpha(\nu \Vert \mu) \ne \infty$:
`|\int u\,d\nu - \int u\,d\mu| \le \alpha^{-1} 3^\alpha \|u\|_{L^\beta(\mu)} T_\alpha^{1/\alpha}`.
-/
theorem abs_integral_sub_le_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {u : E → ℝ}
    (hu : MemLp u (ENNReal.ofReal (renyiConj α)) μ) (hfin : tsallisDiv α ν μ ≠ ∞) :
    |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤
      α⁻¹ * (3 : ℝ) ^ α * (eLpNorm u (ENNReal.ofReal (renyiConj α)) μ).toReal *
        (tsallisDiv α ν μ).toReal ^ (1 / α) := by
  have hα1 : 1 < α := by linarith
  have h := toReal_le_mul_toReal_mul (by positivity) hu.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / α) hfin)
    (ofReal_abs_integral_sub_le_tsallisDiv_of_two_le hα (ac_of_tsallisDiv_ne_top hα1 hfin) hu
      (integrable_of_memLp_renyiConj_of_tsallisDiv_ne_top hα1 hu hfin))
  rwa [ENNReal.toReal_ofReal (abs_nonneg _), ← ENNReal.toReal_rpow] at h

end IntegralSubBounds

/-! ### Dual test-function and density representations of weighted total variation -/

section WeightedVariationRepresentations

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_abs_le_const {μ : Measure E} [IsFiniteMeasure μ] {u : E → ℝ}
    (hu : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M) : Integrable u μ :=
  Integrable.of_bound hu.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)

/-- For finite measures $\nu$ and $\mu$ and any function $u$ integrable under both $\nu$ and $\mu$,
the difference of integrals against the positive and negative Jordan parts of $\nu - \mu$ equals
$\int u\,d\nu - \int u\,d\mu$. -/
theorem integral_posPart_sub_integral_negPart_toSignedMeasure_sub {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] {u : E → ℝ} (huν : Integrable u ν)
    (huμ : Integrable u μ) :
    ∫ x, u x ∂(ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.posPart -
        ∫ x, u x ∂(ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.negPart =
      ∫ x, u x ∂ν - ∫ x, u x ∂μ := by
  have hu_pos := huν.mono_measure (posPart_toJordanDecomposition_toSignedMeasure_sub_le ν μ)
  have hu_neg := huμ.mono_measure (negPart_toJordanDecomposition_toSignedMeasure_sub_le ν μ)
  have hint_eq :
      ∫ x, u x ∂(ν + (ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.negPart) =
        ∫ x, u x ∂(μ + (ν.toSignedMeasure - μ.toSignedMeasure).toJordanDecomposition.posPart) := by
    rw [add_toJordanDecomposition_negPart_eq (μ := ν) (ν := μ)]
  rw [integral_add_measure huν hu_neg, integral_add_measure huμ hu_pos] at hint_eq
  linarith

/-- Bounded test-function upper-bound criterion for weighted total variation: to bound
`efVariationDist w ν μ ≤ B` for a nonnegative measurable weight $w$, it suffices to bound
`ENNReal.ofReal |∫ u dν - ∫ u dμ| ≤ B` over all bounded measurable $u$ with $|u| \le w$. -/
theorem efVariationDist_le_of_forall_abs_integral_sub_le {w : E → ℝ} {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) {B : ℝ≥0∞}
    (hB : ∀ u : E → ℝ, Measurable u → (∀ x, |u x| ≤ w x) → (∃ M : ℝ, ∀ x, |u x| ≤ M) →
      ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤ B) :
    efVariationDist w ν μ ≤ B := by
  let wn : ℕ → E → ℝ := fun n x ↦ min (w x) (n : ℝ)
  have hwn_meas (n : ℕ) : Measurable (wn n) := hw.min measurable_const
  have hwn_nn (n : ℕ) (x : E) : 0 ≤ wn n x := le_min (hw0 x) (Nat.cast_nonneg n)
  have hsup : (fun x ↦ ENNReal.ofReal (w x)) = fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (wn n x) := by
    funext x
    refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (w x)
    exact le_iSup_of_le n (by simp [wn, min_eq_left hn])
  rw [efVariationDist_eq_lintegral hw hw0 ν μ, hsup,
    lintegral_iSup (fun n ↦ (hwn_meas n).ennreal_ofReal)
      (fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hmn)))]
  refine iSup_le fun n ↦ ?_
  rw [← efVariationDist_eq_lintegral (hwn_meas n) (hwn_nn n) ν μ, efVariationDist_def]
  refine efVariationNorm_le fun u hu_meas hu_le _ ↦ ?_
  have hu_bdd : ∀ x, |u x| ≤ (n : ℝ) := fun x ↦ (hu_le x).trans (min_le_right _ _)
  rw [integral_posPart_sub_integral_negPart_toSignedMeasure_sub
    (integrable_of_abs_le_const hu_meas hu_bdd) (integrable_of_abs_le_const hu_meas hu_bdd)]
  exact hB u hu_meas (fun x ↦ (hu_le x).trans (min_le_left _ _)) ⟨n, hu_bdd⟩

/-- Dual test-function representation of weighted total variation distance for finite measures
$\nu$ and $\mu$ and a nonnegative measurable weight $w$: `efVariationDist w ν μ` equals the
supremum of `ENNReal.ofReal |∫ u dν - ∫ u dμ|` over measurable integrable $u$ with $|u| \le w$. -/
theorem efVariationDist_eq_iSup_abs_integral_sub {w : E → ℝ} {ν μ : Measure E}
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ =
      ⨆ (u : E → ℝ) (_ : Measurable u) (_ : ∀ x, |u x| ≤ w x) (_ : Integrable u ν)
        (_ : Integrable u μ), ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| := by
  refine le_antisymm ?_ ?_
  · refine efVariationDist_le_of_forall_abs_integral_sub_le hw hw0 fun u hu_meas hu_le ⟨M, hM⟩ ↦ ?_
    exact le_iSup_of_le u (le_iSup_of_le hu_meas (le_iSup_of_le hu_le
      (le_iSup_of_le (integrable_of_abs_le_const hu_meas hM)
        (le_iSup_of_le (integrable_of_abs_le_const hu_meas hM) le_rfl))))
  · refine iSup_le fun u ↦ iSup_le fun hu_meas ↦ iSup_le fun hu_le ↦ iSup_le fun huν ↦
      iSup_le fun huμ ↦ ?_
    rw [← integral_posPart_sub_integral_negPart_toSignedMeasure_sub huν huμ, efVariationDist_def]
    exact le_efVariationNorm hu_meas hu_le
      (integrable_totalVariation_toSignedMeasure_sub_of_integrable huν huμ)

private lemma integrable_and_integral_withDensity_ofReal {ρ : Measure E} {p u : E → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hu_p : Integrable u (ρ.withDensity (ENNReal.ofReal ∘ p))) :
    Integrable (fun x ↦ u x * p x) ρ ∧
      ∫ x, u x ∂(ρ.withDensity (ENNReal.ofReal ∘ p)) = ∫ x, u x * p x ∂ρ := by
  have hp_m : Measurable (ENNReal.ofReal ∘ p) := hp.ennreal_ofReal
  have hp_lt : ∀ᵐ x ∂ρ, (ENNReal.ofReal ∘ p) x < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine ⟨((integrable_withDensity_iff hp_m hp_lt).mp hu_p).congr
    (.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal (hp0 x)]), ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hp_m hp_lt]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [ENNReal.toReal_ofReal (hp0 x), mul_comm])

/-- Difference of Bochner integrals against two measures with nonnegative measurable densities $p$
and $q$ with respect to $\rho$, equal to $\int u (p - q)\,d\rho$. -/
theorem integral_withDensity_sub_integral_withDensity {ρ : Measure E} {p q u : E → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hu_p : Integrable u (ρ.withDensity (ENNReal.ofReal ∘ p)))
    (hu_q : Integrable u (ρ.withDensity (ENNReal.ofReal ∘ q))) :
    ∫ x, u x ∂(ρ.withDensity (ENNReal.ofReal ∘ p)) -
        ∫ x, u x ∂(ρ.withDensity (ENNReal.ofReal ∘ q)) =
      ∫ x, u x * (p x - q x) ∂ρ := by
  obtain ⟨hup, hint_p⟩ := integrable_and_integral_withDensity_ofReal hp hp0 hu_p
  obtain ⟨huq, hint_q⟩ := integrable_and_integral_withDensity_ofReal hq hq0 hu_q
  rw [hint_p, hint_q, ← integral_sub hup huq]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- Dominating-measure density representation of weighted total variation distance for finite
measures with nonnegative measurable densities $p$ and $q$ with respect to $\rho$:
`efVariationDist w ν_p μ_q = ∫⁻ x, ENNReal.ofReal (w x * |p x - q x|) ∂ρ`. -/
theorem efVariationDist_withDensity_eq_lintegral {ρ : Measure E} {p q w : E → ℝ}
    (hp : Measurable p) (hq : Measurable q) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    [IsFiniteMeasure (ρ.withDensity (ENNReal.ofReal ∘ p))]
    [IsFiniteMeasure (ρ.withDensity (ENNReal.ofReal ∘ q))]
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w (ρ.withDensity (ENNReal.ofReal ∘ p))
        (ρ.withDensity (ENNReal.ofReal ∘ q)) =
      ∫⁻ x, ENNReal.ofReal (w x * |p x - q x|) ∂ρ := by
  refine le_antisymm ?_ ?_
  · refine efVariationDist_le_of_forall_abs_integral_sub_le hw hw0 fun u hu_meas hu_le ⟨M, hM⟩ ↦ ?_
    have hu_p := integrable_of_abs_le_const (μ := ρ.withDensity (ENNReal.ofReal ∘ p)) hu_meas hM
    have hu_q := integrable_of_abs_le_const (μ := ρ.withDensity (ENNReal.ofReal ∘ q)) hu_meas hM
    have hup := (integrable_and_integral_withDensity_ofReal hp hp0 hu_p).1
    have huq := (integrable_and_integral_withDensity_ofReal hq hq0 hu_q).1
    have hudiff : Integrable (fun x ↦ u x * (p x - q x)) ρ :=
      (hup.sub huq).congr (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
    rw [integral_withDensity_sub_integral_withDensity hp hq hp0 hq0 hu_p hu_q]
    calc
      ENNReal.ofReal |∫ x, u x * (p x - q x) ∂ρ|
        ≤ ENNReal.ofReal (∫ x, |u x * (p x - q x)| ∂ρ) :=
          ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs
      _ = ∫⁻ x, ENNReal.ofReal |u x * (p x - q x)| ∂ρ :=
          ofReal_integral_eq_lintegral_ofReal hudiff.abs (.of_forall fun _ ↦ abs_nonneg _)
      _ ≤ ∫⁻ x, ENNReal.ofReal (w x * |p x - q x|) ∂ρ := lintegral_mono fun x ↦
          ENNReal.ofReal_le_ofReal (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hu_le x) (abs_nonneg _))
  · let wn : ℕ → E → ℝ := fun n x ↦ min (w x) (n : ℝ)
    let un : ℕ → E → ℝ := fun n x ↦ if q x ≤ p x then wn n x else -wn n x
    have hsup : (fun x ↦ ENNReal.ofReal (w x * |p x - q x|)) =
        fun x ↦ ⨆ n : ℕ, ENNReal.ofReal (wn n x * |p x - q x|) := by
      funext x
      refine le_antisymm ?_ (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)))
      obtain ⟨n, hn⟩ := exists_nat_ge (w x)
      exact le_iSup_of_le n (by simp [wn, min_eq_left hn])
    have hmeas_n (n : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (wn n x * |p x - q x|)) :=
      ((hw.min measurable_const).mul (continuous_abs.measurable.comp (hp.sub hq))).ennreal_ofReal
    rw [hsup, lintegral_iSup hmeas_n
      (fun _ _ hmn x ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min le_rfl (Nat.cast_le.2 hmn)) (abs_nonneg _)))]
    refine iSup_le fun n ↦ ?_
    have hun_meas : Measurable (un n) := Measurable.ite (measurableSet_le hq hp)
      (hw.min measurable_const) (hw.min measurable_const).neg
    have hwn_nn (x : E) : 0 ≤ wn n x := le_min (hw0 x) (Nat.cast_nonneg n)
    have hun_abs (x : E) : |un n x| = wn n x := by
      by_cases hx : q x ≤ p x <;> simp [un, hx, abs_of_nonneg (hwn_nn x)]
    have hbdd (x : E) : |un n x| ≤ (n : ℝ) := (hun_abs x).trans_le (min_le_right _ _)
    have hu_p := integrable_of_abs_le_const (μ := ρ.withDensity (ENNReal.ofReal ∘ p)) hun_meas hbdd
    have hu_q := integrable_of_abs_le_const (μ := ρ.withDensity (ENNReal.ofReal ∘ q)) hun_meas hbdd
    have hprod (x : E) : un n x * (p x - q x) = wn n x * |p x - q x| := by
      by_cases hx : q x ≤ p x
      · simp [un, hx, abs_of_nonneg (sub_nonneg.mpr hx)]
      · dsimp only [un]; rw [ite_eq_right hx, abs_of_neg (sub_neg.mpr (not_le.mp hx))]; ring
    have hudiff : Integrable (fun x ↦ wn n x * |p x - q x|) ρ :=
      (((integrable_and_integral_withDensity_ofReal hp hp0 hu_p).1.sub
        (integrable_and_integral_withDensity_ofReal hq hq0 hu_q).1).congr
        (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)).congr (.of_forall hprod)
    have hnn (x : E) : 0 ≤ wn n x * |p x - q x| := mul_nonneg (hwn_nn x) (abs_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hudiff (.of_forall hnn),
      ← abs_of_nonneg (integral_nonneg hnn), ← integral_congr_ae (.of_forall hprod),
      ← integral_withDensity_sub_integral_withDensity hp hq hp0 hq0 hu_p hu_q,
      efVariationDist_eq_iSup_abs_integral_sub hw hw0]
    exact le_iSup_of_le (un n) (le_iSup_of_le hun_meas
      (le_iSup_of_le (fun x ↦ (hun_abs x).trans_le (min_le_left _ _))
        (le_iSup_of_le hu_p (le_iSup_of_le hu_q le_rfl))))

/-- Radon–Nikodym representation of extended weighted total variation distance for finite measures
$\nu \ll \mu$ and a nonnegative measurable weight $w$:
`efVariationDist w ν μ = ∫⁻ x, ENNReal.ofReal (w x * |(ν.rnDeriv μ x).toReal - 1|) ∂μ`. -/
theorem efVariationDist_of_ac {w : E → ℝ} {ν μ : Measure E} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] (hνμ : ν ≪ μ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ =
      ∫⁻ x, ENNReal.ofReal (w x * |(ν.rnDeriv μ x).toReal - 1|) ∂μ := by
  let p : E → ℝ := fun x ↦ (ν.rnDeriv μ x).toReal
  let q : E → ℝ := fun _ ↦ 1
  have hp_eq : μ.withDensity (ENNReal.ofReal ∘ p) = ν := withDensity_toReal_rnDeriv_eq hνμ
  have hq_eq : μ.withDensity (ENNReal.ofReal ∘ q) = μ := by
    have h1 : ENNReal.ofReal ∘ q = (1 : E → ℝ≥0∞) := by ext; simp [q]
    rw [h1, withDensity_one]
  have hp_fin : IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ p)) := hp_eq.symm ▸ inferInstance
  have hq_fin : IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ q)) := hq_eq.symm ▸ inferInstance
  have hwd := @efVariationDist_withDensity_eq_lintegral E _ μ p q w
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal measurable_const
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ zero_le_one) hp_fin hq_fin hw hw0
  simpa [p, q, hp_eq, hq_eq] using hwd

/-- Real Bochner Radon–Nikodym representation of weighted total variation distance for finite
measures $\nu \ll \mu$ and a nonnegative measurable weight $w$ when
`w * |(ν.rnDeriv μ ·).toReal - 1|` is $\mu$-integrable:
`fVariationDist w ν μ = ∫ x, w x * |(ν.rnDeriv μ x).toReal - 1| ∂μ`. -/
theorem fVariationDist_of_ac {w : E → ℝ} {ν μ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (hνμ : ν ≪ μ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hint : Integrable (fun x ↦ w x * |(ν.rnDeriv μ x).toReal - 1|) μ) :
    fVariationDist w ν μ = ∫ x, w x * |(ν.rnDeriv μ x).toReal - 1| ∂μ := by
  have hnn : ∀ x, 0 ≤ w x * |(ν.rnDeriv μ x).toReal - 1| :=
    fun x ↦ mul_nonneg (hw0 x) (abs_nonneg _)
  rw [fVariationDist_def, efVariationDist_of_ac hνμ hw hw0,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

end WeightedVariationRepresentations

/-! ### Weighted CKP inequalities involving Rényi divergence powers -/

section WeightedCKPInequalities

variable {E : Type*} [MeasurableSpace E]

private lemma efVariationDist_le_mul_eLpNorm_mul {p : ℝ≥0∞} {w : E → ℝ} {ν μ : Measure E}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    {c d : ℝ≥0∞}
    (hub : ∀ u : E → ℝ, MemLp u p μ → Integrable u ν →
      ENNReal.ofReal |∫ x, u x ∂ν - ∫ x, u x ∂μ| ≤ c * eLpNorm u p μ * d) :
    efVariationDist w ν μ ≤ c * eLpNorm w p μ * d := by
  refine efVariationDist_le_of_forall_abs_integral_sub_le hw hw0 fun u hu_meas hu_le ⟨M, hM⟩ ↦ ?_
  have hu_lp : MemLp u p μ := MemLp.of_bound hu_meas.aestronglyMeasurable M
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
  have hmono : eLpNorm u p μ ≤ eLpNorm w p μ :=
    eLpNorm_mono_real hu_meas.aestronglyMeasurable fun x ↦ by
      rw [Real.norm_eq_abs]; exact hu_le x
  exact (hub u hu_lp (integrable_of_abs_le_const hu_meas hM)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono zero_le) zero_le)

/-- Extended-nonnegative weighted CKP inequality for $1 < \alpha \le 2$, probability measures
$\nu \ll \mu$, and a nonnegative measurable weight $w$:
`efVariationDist w ν μ ≤ (16 / 3) * ‖w‖_{L^β(μ)} * max(T_α(ν ‖ μ)^{1/2}, T_α(ν ‖ μ)^{1/α})`. -/
theorem efVariationDist_le_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ ≤
      ENNReal.ofReal (16 / 3 : ℝ) * eLpNorm w (ENNReal.ofReal (renyiConj α)) μ *
        max (tsallisDiv α ν μ ^ (1 / 2 : ℝ)) (tsallisDiv α ν μ ^ (1 / α)) :=
  efVariationDist_le_mul_eLpNorm_mul hw hw0 fun _ hu_lp huν ↦
    ofReal_abs_integral_sub_le_tsallisDiv_of_le_two hα hα2 hνμ hu_lp huν

/-- Real-valued weighted CKP inequality for $1 < \alpha \le 2$, probability measures $\nu$ and
$\mu$, measurable $w \ge 0$ in $L^\beta(\mu)$, and $T_\alpha(\nu \Vert \mu) \ne \infty$:
`fVariationDist w ν μ ≤ (16 / 3) * ‖w‖_{L^β(μ)} * max(\sqrt{T_α}, T_α^{1/α})`. -/
theorem fVariationDist_le_tsallisDiv_of_le_two {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw_lp : MemLp w (ENNReal.ofReal (renyiConj α)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      (16 / 3 : ℝ) * (eLpNorm w (ENNReal.ofReal (renyiConj α)) μ).toReal *
        max (Real.sqrt (tsallisDiv α ν μ).toReal) ((tsallisDiv α ν μ).toReal ^ (1 / α)) := by
  obtain ⟨hmax_fin, hmax_eq⟩ := max_rpow_tsallisDiv_fin_and_toReal hα hfin
  have h := toReal_le_mul_toReal_mul (by norm_num) hw_lp.eLpNorm_ne_top hmax_fin
    (efVariationDist_le_tsallisDiv_of_le_two hα hα2 (ac_of_tsallisDiv_ne_top hα hfin) hw hw0)
  rwa [← fVariationDist_def, hmax_eq] at h

/-- Sharpened extended-nonnegative weighted CKP inequality for $2 \le \alpha$ with factor
$\alpha^{-1} 3^\alpha$, probability measures $\nu \ll \mu$, and a nonnegative measurable weight $w$:
`efVariationDist w ν μ ≤ α⁻¹ * 3^α * ‖w‖_{L^β(μ)} * T_α(ν ‖ μ)^{1/α}`. -/
theorem efVariationDist_le_inv_mul_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ ≤
      ENNReal.ofReal (α⁻¹ * (3 : ℝ) ^ α) * eLpNorm w (ENNReal.ofReal (renyiConj α)) μ *
        tsallisDiv α ν μ ^ (1 / α) :=
  efVariationDist_le_mul_eLpNorm_mul hw hw0 fun _ hu_lp huν ↦
    ofReal_abs_integral_sub_le_tsallisDiv_of_two_le hα hνμ hu_lp huν

/-- Sharpened real-valued weighted CKP inequality for $2 \le \alpha$ with factor
$\alpha^{-1} 3^\alpha$, probability measures $\nu$ and $\mu$, $w \in L^\beta(\mu)$, and
$T_\alpha(\nu \Vert \mu) \ne \infty$:
`fVariationDist w ν μ ≤ α⁻¹ * 3^α * ‖w‖_{L^β(μ)} * T_α(ν ‖ μ)^{1/α}`. -/
theorem fVariationDist_le_inv_mul_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw_lp : MemLp w (ENNReal.ofReal (renyiConj α)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      α⁻¹ * (3 : ℝ) ^ α * (eLpNorm w (ENNReal.ofReal (renyiConj α)) μ).toReal *
        (tsallisDiv α ν μ).toReal ^ (1 / α) := by
  have hα1 : 1 < α := by linarith
  have h := toReal_le_mul_toReal_mul (by positivity) hw_lp.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / α) hfin)
    (efVariationDist_le_inv_mul_tsallisDiv_of_two_le hα (ac_of_tsallisDiv_ne_top hα1 hfin) hw hw0)
  rwa [← fVariationDist_def, ← ENNReal.toReal_rpow] at h

/-- Extended-nonnegative weighted CKP inequality for $2 \le \alpha$, probability measures
$\nu \ll \mu$, and a nonnegative measurable weight $w$:
`efVariationDist w ν μ ≤ 3^α * ‖w‖_{L^β(μ)} * T_α(ν ‖ μ)^{1/α}`. -/
theorem efVariationDist_le_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    efVariationDist w ν μ ≤
      ENNReal.ofReal ((3 : ℝ) ^ α) * eLpNorm w (ENNReal.ofReal (renyiConj α)) μ *
        tsallisDiv α ν μ ^ (1 / α) := by
  have hc : α⁻¹ * (3 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
    mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  exact (efVariationDist_le_inv_mul_tsallisDiv_of_two_le hα hνμ hw hw0).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc) zero_le) zero_le)

/-- Real-valued weighted CKP inequality for $2 \le \alpha$, probability measures $\nu$ and $\mu$,
a nonnegative measurable weight $w \in L^\beta(\mu)$, and $T_\alpha(\nu \Vert \mu) \ne \infty$:
`fVariationDist w ν μ ≤ 3^α * ‖w‖_{L^β(μ)} * T_α(ν ‖ μ)^{1/α}`. -/
theorem fVariationDist_le_tsallisDiv_of_two_le {α : ℝ} (hα : 2 ≤ α) {w : E → ℝ}
    {ν μ : Measure E} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw_lp : MemLp w (ENNReal.ofReal (renyiConj α)) μ)
    (hfin : tsallisDiv α ν μ ≠ ∞) :
    fVariationDist w ν μ ≤
      (3 : ℝ) ^ α * (eLpNorm w (ENNReal.ofReal (renyiConj α)) μ).toReal *
        (tsallisDiv α ν μ).toReal ^ (1 / α) := by
  have hc : α⁻¹ * (3 : ℝ) ^ α ≤ (3 : ℝ) ^ α :=
    mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  refine (fVariationDist_le_inv_mul_tsallisDiv_of_two_le hα hw hw0 hw_lp hfin).trans ?_
  gcongr

end WeightedCKPInequalities

end Papers.arxiv_2510_26002
