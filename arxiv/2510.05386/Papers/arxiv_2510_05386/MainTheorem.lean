module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikil Foss, Andrew Lamperski, "A Neural
   Network Algorithm for KL Divergence Estimation with Quantitative Error Bounds",
   arXiv:2510.05386 (v1), https://arxiv.org/abs/2510.05386. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05386.Defs
public import Papers.arxiv_2510_05386.NormalizationTracking
public import Papers.arxiv_2510_05386.RandomFeatureMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Tilted
import Papers.arxiv_2510_05386.KlApproxAndRate
import Papers.arxiv_2510_05386.OptimizationAnalysis
import Papers.arxiv_2510_05386.OptimizationConstants
import Papers.arxiv_2510_05386.RandomFeatureApprox

/-!
# Main Quantitative KL Divergence Estimation Bounds, Witnesses, and Source Discrepancies

Completes Foss and Lamperski (`arXiv:2510.05386v1`), combining `prop:generalApproximation`,
`lem:approx`, and `lem:cvx` into `thm:main`, together with non-vacuity witnesses and errata
counterexamples.

## Main declarations

- `klObjective_add_klDiv_le_of_ae_volume_approx`, `lem_approx_of_continuous`, `lem_approx_of_ac`
  (`lem:approx`);
- `thm_main_general_of_continuous`, `thm_main_general_of_ac`, `thm_main_opt_schedule_of_continuous`,
  `thm_main_opt_schedule_of_ac`, `thm_main_repaired_vanishing_rate`,
  `thm_main_repaired_vanishing_rate_of_ac` (`thm:main`);
- `exists_thm_main_uniform_witness`, `exists_nontrivial_distinct_kl_witness`;
- `b1RawPaper_lt_b1Const`, `b2RawPaper_lt_b2Const`, `b3RawPaper_lt_b3Const`,
  `b4RawPaper_gt_b4Const_of_large`, `b4RawPaper_lt_b4Const_of_small`, `optAlpha_two_eq_one`,
  `errata_printed_constants_at_one_one`, `errata_b4_small_regime`, `errata_opt_drift_diverges`.

## Source correspondence

- `mainProof.tex` (`\label{lem:approx}`, `\label{appss:klApprox}`, `\label{appss:pf}`),
  `algorithm.tex` (`\label{thm:main}`).

## Formalization notes

- `b1RawPaper`–`b4RawPaper` differ by constant factors; `optAlpha 2 = 1` violates
  $\alpha < 1$; and `optR m T R CΘ` gives diverging drift $(1 - \alpha) r m b_{3,1} \to \infty$,
  repaired to $O(m^{-1/2} + T^{-1/6})$ by $r_{\mathrm{rep}} = T^{-1/6}/m$.
-/

namespace Papers.arxiv_2510_05386

open MeasureTheory Set
open scoped ENNReal FourierTransform

public section

private lemma integrable_rfNet_of_ball {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hR : 0 ≤ R)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hb : ∀ i, |b i| ≤ R)
    (θ : EuclideanSpace ℝ (Fin m)) : Integrable (fun x ↦ rfNet w b θ x) P := by
  have := hsupp.isProbability_left
  refine Integrable.of_bound (continuous_rfNet_right w b θ).aestronglyMeasurable
    (2 * R * Real.sqrt m * ‖θ‖) ?_
  filter_upwards [ae_mem_closedBall_left hsupp] with x hx
  rw [Real.norm_eq_abs, rfNet_def]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hx) (norm_nonneg _))

/-! ### Optimal Variational Approximation Bounds (`lem:approx`) -/

/-- Pointwise variational KL upper bound from a Lebesgue-a.e. uniform approximation on
$\overline{B}_R(0)$ when $\mathbb{P}, \mathbb{Q} \ll \mathrm{vol}$. -/
theorem klObjective_add_klDiv_le_of_ae_volume_approx {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ ε : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsupp : HasBallSupport P Q Ω R) (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ)
    (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal) (hPac : P ≪ volume) (hQac : Q ≪ volume)
    (hR : 0 ≤ R) {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hb : ∀ i, |b i| ≤ R)
    {θTilde : EuclideanSpace ℝ (Fin m)}
    (happrox : ∀ᵐ x ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R),
      |rfNet w b θTilde x - g x| ≤ ε) :
    klObjective P Q w b θTilde + (InformationTheory.klDiv P Q).toReal ≤ 2 * ε := by
  have := hsupp.isProbability_left; have := hsupp.isProbability_right
  have hae_vol := (ae_restrict_iff' measurableSet_closedBall).mp happrox
  have hae_P : ∀ᵐ x ∂P, |rfNet w b θTilde x - g x| ≤ ε := by
    filter_upwards [ae_mem_closedBall_left hsupp, hPac.ae_le hae_vol] with x hx hle; exact hle hx
  have hae_Q : ∀ᵐ y ∂Q, |rfNet w b θTilde y - g y| ≤ ε := by
    filter_upwards [ae_mem_closedBall_right hsupp, hQac.ae_le hae_vol] with y hy hle; exact hle hy
  have hkl_eq : (InformationTheory.klDiv P Q).toReal = ∫ x, MeasureTheory.llr P Q x ∂P := by
    rw [InformationTheory.toReal_klDiv hsmooth.ac hsmooth.integrable_llr, probReal_univ,
      probReal_univ]; ring
  have hg_ae_P : ∀ᵐ x ∂P, g x = MeasureTheory.llr P Q x + ξ := by
    filter_upwards [ae_iff.mpr hsupp.support_left] with x hx
    rw [hsmooth.extends_logRatio x hx, MeasureTheory.llr_def]
  have hg_int_P : Integrable g P := (hsmooth.integrable_llr.add (integrable_const ξ)).congr
    (by filter_upwards [hg_ae_P] with x hx; exact hx.symm)
  have hP_bound :
      -(∫ x, rfNet w b θTilde x ∂P) ≤ -(InformationTheory.klDiv P Q).toReal - ξ + ε := by
    have hmono : ∫ x, (g x - ε) ∂P ≤ ∫ x, rfNet w b θTilde x ∂P := by
      refine integral_mono_ae (hg_int_P.sub (integrable_const ε))
        (integrable_rfNet_of_ball hsupp hR hw hb θTilde) ?_
      filter_upwards [hae_P] with x hx; linarith [(abs_le.mp hx).1]
    rw [integral_sub hg_int_P (integrable_const ε), integral_congr_ae hg_ae_P,
      integral_add hsmooth.integrable_llr (integrable_const ξ), integral_const,
      integral_const] at hmono
    simp only [probReal_univ, one_smul, ← hkl_eq] at hmono
    linarith
  have hexp_ae_Q : ∀ᵐ y ∂Q,
      Real.exp (rfNet w b θTilde y) ≤ Real.exp (ξ + ε) * (P.rnDeriv Q y).toReal := by
    filter_upwards [ae_iff.mpr hsupp.support_right, hpos, hae_Q] with y hy hposy hy_approx
    have hle : rfNet w b θTilde y ≤ Real.log ((P.rnDeriv Q y).toReal) + (ξ + ε) := by
      have hg := hsmooth.extends_logRatio y hy; linarith [(abs_le.mp hy_approx).2]
    exact (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_add, Real.exp_log hposy, mul_comm])
  have hQ_int_le : ∫ y, Real.exp (rfNet w b θTilde y) ∂Q ≤ Real.exp (ξ + ε) :=
    (integral_mono_ae (integrable_exp_rfNet hsupp hR hw hb θTilde)
      (Measure.integrable_toReal_rnDeriv.const_mul _) hexp_ae_Q).trans_eq (by
        rw [integral_const_mul, Measure.integral_toReal_rnDeriv hsmooth.ac, probReal_univ, mul_one])
  have hQ_pos : 0 < ∫ y, Real.exp (rfNet w b θTilde y) ∂Q := by
    refine lt_of_lt_of_le (Real.exp_pos (-(2 * R * Real.sqrt m * ‖θTilde‖))) ?_
    refine (by simp : Real.exp (-(2 * R * Real.sqrt m * ‖θTilde‖)) =
      ∫ _y, Real.exp (-(2 * R * Real.sqrt m * ‖θTilde‖)) ∂Q).trans_le
      (integral_mono_ae (integrable_const _) (integrable_exp_rfNet hsupp hR hw hb θTilde) ?_)
    filter_upwards [ae_mem_closedBall_right hsupp] with y hy
    have habs : |rfNet w b θTilde y| ≤ 2 * R * Real.sqrt m * ‖θTilde‖ := by
      rw [rfNet_def]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_randomFeature_le hR hw hb hy) (norm_nonneg _))
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp habs).1])
  have hlog_bound : Real.log (∫ y, Real.exp (rfNet w b θTilde y) ∂Q) ≤ ξ + ε :=
    (Real.log_le_log hQ_pos hQ_int_le).trans_eq (Real.log_exp _)
  rw [klObjective_def]; linarith

/-- High-probability variational KL approximation bound (`lem:approx`) when $g$ is continuous. -/
theorem lem_approx_of_continuous {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hR : 0 < R) (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hg_int : Integrable g volume) (hg_cont : Continuous g) :
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E,
        ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
          (∀ i, |(wb i).2| ≤ R)) ∧
        0 ≤ sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ∧
        sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  obtain ⟨E, c, hE_meas, _, hE_prob, hE_mem⟩ :=
    prop_generalApproximation_of_continuous hn hm hR hρ.le hδ0 hδ1 hg_int hg_cont
      hsmooth.smooth_bound
  refine ⟨E, hE_meas, hE_prob, fun wb hwb ↦ ?_⟩
  obtain ⟨⟨hw, hb⟩, hc_box, hpt⟩ := hE_mem wb hwb
  have hbd := sInf_klObjective_add_klDiv_bounds hsupp hsmooth hpos hR.le hρ.le hw hb hc_box
    (fun x hx ↦ hpt x (hsupp.subset_closedBall hx))
  exact ⟨⟨hw, hb⟩, hbd.1, hbd.2.trans_eq (by ring)⟩

/-- High-probability variational KL approximation bound (`lem:approx`) when
$\mathbb{P}, \mathbb{Q} \ll \mathrm{vol}$. -/
theorem lem_approx_of_ac {n m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hPac : P ≪ volume) (hQac : Q ≪ volume) (hn : 1 ≤ n) (hm : 1 ≤ m) (hR : 0 < R)
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg_int : Integrable g volume) :
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E,
        ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
          (∀ i, |(wb i).2| ≤ R)) ∧
        0 ≤ sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ∧
        sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) := by
  obtain ⟨E, c, hE_meas, _, hE_prob, hE_mem⟩ :=
    prop_generalApproximation_ae hn hm hR hρ.le hδ0 hδ1 hg_int hsmooth.smooth_bound
  refine ⟨E, hE_meas, hE_prob, fun wb hwb ↦ ?_⟩
  obtain ⟨⟨hw, hb⟩, hc_box, hae, _⟩ := hE_mem wb hwb
  obtain ⟨θStar, hθStar, hmin⟩ :=
    exists_minimizer_klObjective hsupp hR.le (paramBoundConst_pos (n := n) hR hρ).le hw hb
  have hleast : IsLeast (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
      paramBox m (paramBoundConst n R ρ))
      (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θStar) :=
    ⟨⟨θStar, hθStar, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
  rw [hleast.csInf_eq]
  have hlo := neg_klDiv_toReal_le_klObjective hsupp hsmooth hR.le hw hb θStar
  have hle := hmin (c wb) hc_box
  have hub := klObjective_add_klDiv_le_of_ae_volume_approx hsupp hsmooth hpos hPac hQac hR.le
    hw hb hae
  exact ⟨⟨hw, hb⟩, hlo,
    (by linarith : klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θStar +
      (InformationTheory.klDiv P Q).toReal ≤ 2 * (approxConst n R ρ / Real.sqrt m *
        (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)))).trans_eq (by ring)⟩

/-! ### Main High-Probability KL Estimation Error Bounds (`thm:main`) -/

private lemma expected_klObjective_algAvgTheta_general_of_sInf_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R CΘ α r Eapprox : ℝ} (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hT : 1 ≤ T)
    (hR : 0 ≤ R) (hC : 0 ≤ CΘ) (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r)
    {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ)
    (hlo : 0 ≤ sInf (klObjective P Q w b '' paramBox m CΘ) + (InformationTheory.klDiv P Q).toReal)
    (hhi : sInf (klObjective P Q w b '' paramBox m CΘ) +
      (InformationTheory.klDiv P Q).toReal ≤ Eapprox) :
    let b31 := 16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))
    let b32 := 2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2
    0 ≤ (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
        (InformationTheory.klDiv P Q).toReal ∧
      |(∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
          (InformationTheory.klDiv P Q).toReal| ≤
        Eapprox + b1Const R CΘ / (α * (T : ℝ)) + b2Const CΘ / (α * r * (T : ℝ) * (m : ℝ)) +
          r * (m : ℝ) * b31 + α * r * (m : ℝ) * b32 + Real.sqrt α * b4Const R CΘ := by
  intro b31 b32
  have := hsupp.isProbability_left; have := hsupp.isProbability_right
  have : IsProbabilityMeasure (trajMeasure P Q) := by rw [trajMeasure_def]; infer_instance
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have havg_mem : ∀ᵐ ζ ∂(trajMeasure P Q), algAvgTheta CΘ α r w b θ₀ z₀ ζ T ∈ paramBox m CΘ := by
    filter_upwards [ae_traj_mem_closedBall hsupp] with ζ hζ
    rw [algAvgTheta_def, Finset.smul_sum]
    exact (convex_paramBox m CΘ).sum_mem (z := fun k ↦ (algIter CΘ α r w b θ₀ z₀ ζ k).1)
      (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) (by simp [mul_inv_cancel₀ hT_pos.ne'])
      (fun k _ ↦ (algIter_mem_invariantSet hm hR hC hα0.le hα1.le hw hb hθ₀ hz₀ hζ k).1)
  have hleast_int : sInf (klObjective P Q w b '' paramBox m CΘ) ≤
      ∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) ∂(trajMeasure P Q) := by
    obtain ⟨θStar, hθStar, hmin⟩ := exists_minimizer_klObjective hsupp hR hC hw hb
    have hleast : IsLeast (klObjective P Q w b '' paramBox m CΘ) (klObjective P Q w b θStar) :=
      ⟨⟨θStar, hθStar, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hmin θ hθ⟩
    rw [hleast.csInf_eq]
    have hmeas : Measurable (fun ζ ↦ algAvgTheta CΘ α r w b θ₀ z₀ ζ T) := by
      simp only [algAvgTheta_def]
      exact (Finset.measurable_sum _ fun k _ ↦
        (measurable_algIter CΘ α r w b θ₀ z₀ k).fst).const_smul (T : ℝ)⁻¹
    have hint : Integrable
        (fun ζ ↦ klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T)) (trajMeasure P Q) := by
      refine Integrable.of_bound
        ((continuous_klObjective hsupp hR hw hb).measurable.comp hmeas).aestronglyMeasurable
        (2 * R * CΘ + 2 * R * CΘ) ?_
      filter_upwards [havg_mem] with ζ hζm
      rw [Real.norm_eq_abs, klObjective_def, ← zStar_def]
      have h1 : |∫ x, rfNet w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T) x ∂P| ≤ 2 * R * CΘ :=
        abs_integral_le_integral_abs.trans
          ((integral_mono_ae (integrable_rfNet_of_ball hsupp hR hw hb _).abs (integrable_const _)
            (by filter_upwards [ae_mem_closedBall_left hsupp] with x hx
                exact abs_rfNet_le hm hR hC hw hb hx hζm)).trans_eq (by simp))
      have h2 : |Real.log (zStar Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T))| ≤ 2 * R * CΘ := by
        have hz_mem := zStar_mem_zInterval hsupp hm hR hC hw hb hζm
        rw [zInterval_def, mem_Icc] at hz_mem
        exact abs_le.mpr
          ⟨by have h := Real.log_le_log (Real.exp_pos _) hz_mem.1; rw [Real.log_exp] at h; linarith,
           by have h := Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hz_mem.1) hz_mem.2
              rwa [Real.log_exp] at h⟩
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add h1 h2)
    exact (by simp : klObjective P Q w b θStar = ∫ _ζ, klObjective P Q w b θStar
      ∂(trajMeasure P Q)).trans_le (integral_mono_ae (integrable_const _) hint
        (by filter_upwards [havg_mem] with ζ hζm; exact hmin _ hζm))
  have hnonneg : 0 ≤ (∫ ζ, klObjective P Q w b (algAvgTheta CΘ α r w b θ₀ z₀ ζ T)
      ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal := by linarith
  refine ⟨hnonneg, ?_⟩; rw [abs_of_nonneg hnonneg]
  have hopt := expected_klObjective_algAvgTheta_sub_sInf_le
    hsupp hm hT hR hC hα0 hα1 hr hw hb hθ₀ hz₀
  obtain ⟨hb3_1, hb3_2, _⟩ := b3Const_eq_split hm R CΘ
  have ht1 : (lipF m R CΘ * diamTheta m CΘ * diamZ R CΘ) / (α * (T : ℝ)) =
      b1Const R CΘ / (α * (T : ℝ)) := by rw [b1Const_eq_product hm R CΘ]
  have ht2 : (diamTheta m CΘ) ^ 2 / (2 * α * r * (T : ℝ)) =
      b2Const CΘ / (α * r * (T : ℝ) * (m : ℝ)) := by
    rw [← b2Const_eq_product hm CΘ]; field_simp [hm_pos.ne', hα0.ne', hr.ne', hT_pos.ne']
  have ht3 : r * lipF m R CΘ * lipZ m R CΘ * diamTheta m CΘ * gradBoundG m R CΘ =
      r * (m : ℝ) * b31 := by linear_combination r * hb3_1
  have ht4 : α * r * ((gradBoundG m R CΘ) ^ 2 / 2) = α * r * (m : ℝ) * b32 := by
    dsimp [b32]; rw [hb3_2]; ring
  have ht5 : Real.sqrt α * varBoundNu R CΘ * lipF m R CΘ * diamTheta m CΘ =
      Real.sqrt α * b4Const R CΘ := by linear_combination Real.sqrt α * b4Const_eq_product hm R CΘ
  rw [ht1, ht2, ht3, ht4, ht5] at hopt; linarith

private lemma opt_schedule_of_sInf_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R CΘ Eapprox : ℝ} (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hT : 3 ≤ T)
    (hR : 0 < R) (hC : 0 < CΘ) {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ)
    (hlo : 0 ≤ sInf (klObjective P Q w b '' paramBox m CΘ) + (InformationTheory.klDiv P Q).toReal)
    (hhi : sInf (klObjective P Q w b '' paramBox m CΘ) +
      (InformationTheory.klDiv P Q).toReal ≤ Eapprox) :
    |(∫ ζ, klObjective P Q w b
          (algAvgTheta CΘ (optAlpha T) (optR m T R CΘ) w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
        (InformationTheory.klDiv P Q).toReal| ≤
      Eapprox + beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
        beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
        (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
          (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) := by
  have hT1 : 1 ≤ T := by omega
  have hgen := expected_klObjective_algAvgTheta_general_of_sInf_le (T := T) hsupp hm hT1
    hR.le hC.le (optAlpha_pos hT1) (optAlpha_lt_one hT)
    (optR_pos hm hT1 hR hC) hw hb hθ₀ hz₀ hlo hhi
  linarith [hgen.2, opt_rate_with_drift_identity hm hT1 hR hC]

private lemma repaired_schedule_of_sInf_le {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R CΘ Eapprox : ℝ} (hsupp : HasBallSupport P Q Ω R) (hm : 1 ≤ m) (hT : 3 ≤ T)
    (hR : 0 < R) (hC : 0 < CΘ) {w : Fin m → EuclideanSpace ℝ (Fin n)} {b : Fin m → ℝ}
    (hw : ∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hb : ∀ i, |b i| ≤ R)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m CΘ) (hz₀ : z₀ ∈ zInterval R CΘ)
    (hlo : 0 ≤ sInf (klObjective P Q w b '' paramBox m CΘ) + (InformationTheory.klDiv P Q).toReal)
    (hhi : sInf (klObjective P Q w b '' paramBox m CΘ) +
      (InformationTheory.klDiv P Q).toReal ≤ Eapprox) :
    let r_rep := (T : ℝ) ^ (-(1 : ℝ) / 6) / (m : ℝ)
    |(∫ ζ, klObjective P Q w b
          (algAvgTheta CΘ (optAlpha T) r_rep w b θ₀ z₀ ζ T) ∂(trajMeasure P Q)) +
        (InformationTheory.klDiv P Q).toReal| ≤
      Eapprox + beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
        ((2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ +
          16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
          (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2)) *
          (T : ℝ) ^ (-(1 : ℝ) / 6) := by
  intro r_rep
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT1 : 1 ≤ T := by omega
  have hr_pos : 0 < r_rep := by dsimp [r_rep]; positivity
  have hgen := expected_klObjective_algAvgTheta_general_of_sInf_le (T := T) hsupp hm hT1
    hR.le hC.le (optAlpha_pos hT1) (optAlpha_lt_one hT) hr_pos hw hb hθ₀ hz₀ hlo hhi
  have hb1_pos : 0 < b1Const R CΘ := by rw [b1Const_def]; positivity
  have hterm1 : b1Const R CΘ / (optAlpha T * (T : ℝ)) =
      (2 : ℝ) ^ (-(2 : ℝ) / 3) * b1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [show optAlpha T * (T : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 3) by
      rw [optAlpha_def, mul_assoc]; congr 1; rw [← Real.rpow_add_one hT_pos.ne']; norm_num,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hT_pos.le]; ring_nf
  have hsqrt_α : Real.sqrt (optAlpha T) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [optAlpha_def, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hT_pos.le]; norm_num
  have hpair14 : b1Const R CΘ / (optAlpha T * (T : ℝ)) +
      Real.sqrt (optAlpha T) * b4Const R CΘ = beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) := by
    rw [hterm1, hsqrt_α, beta1Const_def, show b4Const R CΘ = b1Const R CΘ by rw [b4Const_def,
      b1Const_def], mul_assoc _ ((b1Const R CΘ) ^ ((1 : ℝ) / 3)), ← Real.rpow_add hb1_pos]
    norm_num; ring
  have hrm : r_rep * (m : ℝ) = (T : ℝ) ^ (-(1 : ℝ) / 6) := div_mul_cancel₀ _ hm_pos.ne'
  have hterm2 : b2Const CΘ / (optAlpha T * r_rep * (T : ℝ) * (m : ℝ)) =
      (2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ * (T : ℝ) ^ (-(1 : ℝ) / 6) := by
    have hden : optAlpha T * r_rep * (T : ℝ) * (m : ℝ) =
        (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((1 : ℝ) / 6) := by
      calc optAlpha T * r_rep * (T : ℝ) * (m : ℝ)
          = optAlpha T * (r_rep * (m : ℝ)) * (T : ℝ) := by ring
        _ = (2 : ℝ) ^ ((2 : ℝ) / 3) * ((T : ℝ) ^ (-(2 : ℝ) / 3) *
              (T : ℝ) ^ (-(1 : ℝ) / 6) * (T : ℝ)) := by rw [optAlpha_def, hrm]; ring
        _ = _ := by rw [← Real.rpow_add hT_pos, ← Real.rpow_add_one hT_pos.ne']; norm_num
    rw [hden, div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg hT_pos.le]
    ring_nf
  have hterm4_pow : optAlpha T * r_rep * (m : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(1 : ℝ) / 6) := by
    rw [show optAlpha T * r_rep * (m : ℝ) = (2 : ℝ) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ (-(5 : ℝ) / 6) by
      rw [optAlpha_def, mul_assoc _ r_rep, hrm, mul_assoc, ← Real.rpow_add hT_pos]; norm_num]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hT1) (by norm_num)) (by positivity)
  have hterm4 : optAlpha T * r_rep * (m : ℝ) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) ≤
      (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2) *
        (T : ℝ) ^ (-(1 : ℝ) / 6) :=
    (mul_le_mul_of_nonneg_right hterm4_pow (by positivity)).trans_eq (by ring)
  have hbd := hgen.2; rw [hterm2, hrm] at hbd; linarith

private lemma exists_rfEvent_bound {n m : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin n))} {R ρ δ : ℝ}
    (hE : ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E,
        ((∀ i, (wb i).1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
          (∀ i, |(wb i).2| ≤ R)) ∧
        0 ≤ sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ∧
        sInf (klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) ''
              paramBox m (paramBoundConst n R ρ)) + (InformationTheory.klDiv P Q).toReal ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)))
    {Φ : (Fin m → EuclideanSpace ℝ (Fin n)) → (Fin m → ℝ) → Prop}
    (hΦ : ∀ {w b}, (∀ i, w i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) →
      (∀ i, |b i| ≤ R) →
      0 ≤ sInf (klObjective P Q w b '' paramBox m (paramBoundConst n R ρ)) +
        (InformationTheory.klDiv P Q).toReal →
      sInf (klObjective P Q w b '' paramBox m (paramBoundConst n R ρ)) +
        (InformationTheory.klDiv P Q).toReal ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) →
      Φ w b) :
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧ Φ (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) := by
  obtain ⟨E, hE_m, hE_p, hE_bd⟩ := hE
  refine ⟨E, hE_m, hE_p, fun wb hwb ↦ ?_⟩
  obtain ⟨⟨hw, hb⟩, hlo, hhi⟩ := hE_bd wb hwb
  exact ⟨(validRFParamSet_def n m R).symm ▸ ⟨hw, hb⟩, hΦ hw hb hlo hhi⟩

/-- High-probability expected KL estimation error bound (`thm:main`) for arbitrary $\alpha \in
(0, 1)$ and $r > 0$ when $g$ is continuous. -/
theorem thm_main_general_of_continuous {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ α r δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 1 ≤ T) (hR : 0 < R) (hρ : 0 < ρ) (hα0 : 0 < α)
    (hα1 : α < 1) (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg_int : Integrable g volume)
    (hg_cont : Continuous g) {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    let b31 := 16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))
    let b32 := 2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ α r (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            b1Const R CΘ / (α * (T : ℝ)) + b2Const CΘ / (α * r * (T : ℝ) * (m : ℝ)) +
            r * (m : ℝ) * b31 + α * r * (m : ℝ) * b32 + Real.sqrt α * b4Const R CΘ :=
  exists_rfEvent_bound
    (lem_approx_of_continuous hsupp hsmooth hpos hn hm hR hρ hδ0 hδ1 hg_int hg_cont)
    fun hw hb hlo hhi ↦ (expected_klObjective_algAvgTheta_general_of_sInf_le (T := T) hsupp hm hT
      hR.le (paramBoundConst_pos hR hρ).le hα0 hα1 hr hw hb hθ₀ hz₀ hlo hhi).2

/-- High-probability expected KL estimation error bound (`thm:main`) for arbitrary $\alpha \in
(0, 1)$ and $r > 0$ when $\mathbb{P}, \mathbb{Q} \ll \mathrm{vol}$. -/
theorem thm_main_general_of_ac {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ α r δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hPac : P ≪ volume) (hQac : Q ≪ volume) (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 1 ≤ T)
    (hR : 0 < R) (hρ : 0 < ρ) (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hg_int : Integrable g volume) {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ}
    (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    let b31 := 16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))
    let b32 := 2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ α r (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            b1Const R CΘ / (α * (T : ℝ)) + b2Const CΘ / (α * r * (T : ℝ) * (m : ℝ)) +
            r * (m : ℝ) * b31 + α * r * (m : ℝ) * b32 + Real.sqrt α * b4Const R CΘ :=
  exists_rfEvent_bound
    (lem_approx_of_ac hsupp hsmooth hpos hPac hQac hn hm hR hρ hδ0 hδ1 hg_int)
    fun hw hb hlo hhi ↦ (expected_klObjective_algAvgTheta_general_of_sInf_le (T := T) hsupp hm hT
      hR.le (paramBoundConst_pos hR hρ).le hα0 hα1 hr hw hb hθ₀ hz₀ hlo hhi).2

/-- High-probability expected KL error bound at $\alpha = \mathrm{optAlpha}\,T$ and
$r = \mathrm{optR}\,m\,T\,R\,C_\Theta$ for $T \ge 3$ when $g$ is continuous. -/
theorem thm_main_opt_schedule_of_continuous {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 3 ≤ T) (hR : 0 < R) (hρ : 0 < ρ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hg_int : Integrable g volume) (hg_cont : Continuous g)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ} (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ (optAlpha T) (optR m T R CΘ)
                (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
            beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
            (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
              (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) :=
  exists_rfEvent_bound
    (lem_approx_of_continuous hsupp hsmooth hpos hn hm hR hρ hδ0 hδ1 hg_int hg_cont)
    fun hw hb hlo hhi ↦ opt_schedule_of_sInf_le (T := T) hsupp hm hT hR
      (paramBoundConst_pos hR hρ) hw hb hθ₀ hz₀ hlo hhi

/-- High-probability expected KL error bound at $\alpha = \mathrm{optAlpha}\,T$ and
$r = \mathrm{optR}\,m\,T\,R\,C_\Theta$ for $T \ge 3$ when $\mathbb{P}, \mathbb{Q} \ll
\mathrm{vol}$. -/
theorem thm_main_opt_schedule_of_ac {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hPac : P ≪ volume) (hQac : Q ≪ volume) (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 3 ≤ T)
    (hR : 0 < R) (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg_int : Integrable g volume)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ} (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ (optAlpha T) (optR m T R CΘ)
                (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
            beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
            (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
              (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) :=
  exists_rfEvent_bound
    (lem_approx_of_ac hsupp hsmooth hpos hPac hQac hn hm hR hρ hδ0 hδ1 hg_int)
    fun hw hb hlo hhi ↦ opt_schedule_of_sInf_le (T := T) hsupp hm hT hR
      (paramBoundConst_pos hR hρ) hw hb hθ₀ hz₀ hlo hhi

/-- Sharp repaired vanishing-rate bound ($T \ge 3$, $g$ continuous):
$\alpha = \mathrm{optAlpha}\,T$, $r_{\mathrm{rep}} = T^{-1/6}/m$ achieves $O(m^{-1/2} + T^{-1/6})$
error. -/
theorem thm_main_repaired_vanishing_rate {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 3 ≤ T) (hR : 0 < R) (hρ : 0 < ρ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hg_int : Integrable g volume) (hg_cont : Continuous g)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ} (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    let r_rep := (T : ℝ) ^ (-(1 : ℝ) / 6) / (m : ℝ)
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ (optAlpha T) r_rep (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
            ((2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ +
              16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
              (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2)) *
              (T : ℝ) ^ (-(1 : ℝ) / 6) :=
  exists_rfEvent_bound
    (lem_approx_of_continuous hsupp hsmooth hpos hn hm hR hρ hδ0 hδ1 hg_int hg_cont)
    fun hw hb hlo hhi ↦ repaired_schedule_of_sInf_le (T := T) hsupp hm hT hR
      (paramBoundConst_pos hR hρ) hw hb hθ₀ hz₀ hlo hhi

/-- Sharp repaired vanishing-rate bound ($T \ge 3$, $\mathbb{P}, \mathbb{Q} \ll \mathrm{vol}$):
$\alpha = \mathrm{optAlpha}\,T$, $r_{\mathrm{rep}} = T^{-1/6}/m$ achieves $O(m^{-1/2} + T^{-1/6})$
error. -/
theorem thm_main_repaired_vanishing_rate_of_ac {n m T : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin n))} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {R ξ ρ δ : ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : HasBallSupport P Q Ω R)
    (hsmooth : HasSmoothLogRatio P Q Ω ξ g ρ) (hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal)
    (hPac : P ≪ volume) (hQac : Q ≪ volume) (hn : 1 ≤ n) (hm : 1 ≤ m) (hT : 3 ≤ T)
    (hR : 0 < R) (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hg_int : Integrable g volume)
    {θ₀ : EuclideanSpace ℝ (Fin m)} {z₀ : ℝ} (hθ₀ : θ₀ ∈ paramBox m (paramBoundConst n R ρ))
    (hz₀ : z₀ ∈ zInterval R (paramBoundConst n R ρ)) :
    let CΘ := paramBoundConst n R ρ
    let r_rep := (T : ℝ) ^ (-(1 : ℝ) / 6) / (m : ℝ)
    ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin n) × ℝ),
      MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure n m R).real E ∧
      ∀ wb ∈ E, wb ∈ validRFParamSet n m R ∧
        |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
              (algAvgTheta CΘ (optAlpha T) r_rep (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) θ₀ z₀ ζ T)
            ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
          (2 * approxConst n R ρ / Real.sqrt m) * (Real.sqrt n + Real.sqrt (Real.log δ⁻¹)) +
            beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
            ((2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ +
              16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
              (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2)) *
              (T : ℝ) ^ (-(1 : ℝ) / 6) :=
  exists_rfEvent_bound
    (lem_approx_of_ac hsupp hsmooth hpos hPac hQac hn hm hR hρ hδ0 hδ1 hg_int)
    fun hw hb hlo hhi ↦ repaired_schedule_of_sInf_le (T := T) hsupp hm hT hR
      (paramBoundConst_pos hR hρ) hw hb hθ₀ hz₀ hlo hhi

/-! ### Non-Vacuity Witnesses (Uniform and Strictly Positive-KL Pairs) -/

private lemma zero_mem_paramBox {m : ℕ} {CΘ : ℝ} (hC : 0 ≤ CΘ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ paramBox m CΘ := by
  rw [mem_paramBox_iff]; intro i; simp [div_nonneg hC (Nat.cast_nonneg m)]

private lemma one_mem_zInterval {R CΘ : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ CΘ) :
    (1 : ℝ) ∈ zInterval R CΘ := by
  rw [zInterval_def, mem_Icc]
  exact ⟨Real.exp_le_one_iff.mpr (by nlinarith), Real.one_le_exp (by positivity)⟩

private lemma uniformUnitBall1D_spec :
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let Q : Measure (EuclideanSpace ℝ (Fin 1)) := ENNReal.ofReal (1 / 2) • volume.restrict B
    IsProbabilityMeasure Q ∧ Q Bᶜ = 0 ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin 1)), IsOpen U → U.Nonempty → U ⊆ B → 0 < Q U := by
  intro B Q
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_vol : volume B = ENNReal.ofReal 2 := by
    rw [EuclideanSpace.volume_closedBall]
    simp only [Fintype.card_fin, Nat.cast_one, ENNReal.ofReal_one, one_mul, pow_one]
    congr 1; rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, smul_apply, MeasurableSet.univ, Measure.restrict_apply, univ_inter, hB_vol,
      smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩
  refine ⟨hQ_prob, by simp [Q, Measure.restrict_apply hB_meas.compl], fun U hUo hUne hUsub ↦ ?_⟩
  simp only [Q, smul_apply, smul_eq_mul, Measure.restrict_apply hUo.measurableSet,
    inter_eq_left.mpr hUsub]
  exact ENNReal.mul_pos (by simp) (hUo.measure_pos volume hUne).ne'

/-- Non-vacuity witness instantiating both the analytical-schedule bound and the repaired
vanishing-rate bound on the 1D uniform Lebesgue measure pair (`P = Q` on $[-1, 1]$). -/
theorem exists_thm_main_uniform_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (R ξ : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (ρ : ℝ),
      0 < R ∧ 0 < ρ ∧ HasBallSupport P Q Ω R ∧ HasSmoothLogRatio P Q Ω ξ g ρ ∧
      (∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal) ∧ Integrable g volume ∧ Continuous g ∧
      ∀ {m T : ℕ} {δ : ℝ}, 1 ≤ m → 3 ≤ T → 0 < δ → δ < 1 →
        let CΘ := paramBoundConst 1 R ρ
        let r_rep := (T : ℝ) ^ (-(1 : ℝ) / 6) / (m : ℝ)
        (0 : EuclideanSpace ℝ (Fin m)) ∈ paramBox m CΘ ∧ (1 : ℝ) ∈ zInterval R CΘ ∧
        (∃ E₁ : Set (Fin m → EuclideanSpace ℝ (Fin 1) × ℝ),
          MeasurableSet E₁ ∧ 1 - δ ≤ (rfParamMeasure 1 m R).real E₁ ∧ ∀ wb ∈ E₁,
            |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
                  (algAvgTheta CΘ (optAlpha T) (optR m T R CΘ)
                    (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) 0 1 ζ T)
                ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
              (2 * approxConst 1 R ρ / Real.sqrt m) * (Real.sqrt 1 + Real.sqrt (Real.log δ⁻¹)) +
                beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
                beta2Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 2) +
                (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
                  (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)))) ∧
        (∃ E₂ : Set (Fin m → EuclideanSpace ℝ (Fin 1) × ℝ),
          MeasurableSet E₂ ∧ 1 - δ ≤ (rfParamMeasure 1 m R).real E₂ ∧ ∀ wb ∈ E₂,
            |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
                  (algAvgTheta CΘ (optAlpha T) r_rep
                    (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) 0 1 ζ T)
                ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
              (2 * approxConst 1 R ρ / Real.sqrt m) * (Real.sqrt 1 + Real.sqrt (Real.log δ⁻¹)) +
                beta1Const R CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
                ((2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ +
                  16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) +
                  (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * R ^ 2 * (1 + Real.exp (4 * R * CΘ)) ^ 2)) *
                  (T : ℝ) ^ (-(1 : ℝ) / 6)) := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := ENNReal.ofReal (1 / 2) • volume.restrict B
  obtain ⟨hQ_prob, hB_compl, _⟩ := uniformUnitBall1D_spec
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ B | Q.rnDeriv Q x = 1}
  have hQ_compl : Q Ωᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hB_compl
      (ae_iff.mp (Measure.rnDeriv_self Q)))
    simp only [Ω, mem_compl_iff, mem_ofPred_eq, not_and] at hx
    by_cases hxB : x ∈ B
    · exact Or.inr (hx hxB)
    · exact Or.inl hxB
  have hsupp : HasBallSupport Q Q Ω 1 :=
    { isProbability_left := hQ_prob, isProbability_right := hQ_prob,
      subset_closedBall := fun _ hx ↦ hx.1,
      measurableSet_domain := Metric.isClosed_closedBall.measurableSet.inter
        ((Measure.measurable_rnDeriv Q Q) (measurableSet_singleton 1)),
      support_left := hQ_compl, support_right := hQ_compl }
  have hsmooth : HasSmoothLogRatio Q Q Ω 0 (fun _ ↦ 0) 1 :=
    { ac := Measure.AbsolutelyContinuous.rfl,
      integrable_llr := (integrable_zero _ _ Q).congr (MeasureTheory.llr_self Q).symm,
      smooth_bound := by
        rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def,
          show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ ((0 : ℝ) : ℂ)) = 0 by ext; simp,
          show (𝓕 (0 : EuclideanSpace ℝ (Fin 1) → ℂ)) = 0 by ext ω; simp [Real.fourier_eq]]
        simp
      extends_logRatio := fun x hx ↦ by simp [hx.2] }
  have hpos : ∀ᵐ y ∂Q, 0 < (Q.rnDeriv Q y).toReal := by
    filter_upwards [Measure.rnDeriv_self Q] with y hy; simp [hy]
  refine ⟨Q, Q, Ω, 1, 0, fun _ ↦ 0, 1, zero_lt_one, zero_lt_one, hsupp, hsmooth, hpos,
    integrable_zero _ _ volume, continuous_const, ?_⟩
  intro m T δ hm hT hδ0 hδ1
  have hC_pos := paramBoundConst_pos (n := 1) zero_lt_one zero_lt_one
  have hθ₀ := zero_mem_paramBox (m := m) hC_pos.le
  have hz₀ := one_mem_zInterval zero_le_one hC_pos.le
  obtain ⟨E₁, hE₁_m, hE₁_p, hE₁_bd⟩ := thm_main_opt_schedule_of_continuous hsupp hsmooth hpos
    le_rfl hm hT zero_lt_one zero_lt_one hδ0 hδ1 (integrable_zero _ _ volume) continuous_const
    hθ₀ hz₀
  obtain ⟨E₂, hE₂_m, hE₂_p, hE₂_bd⟩ := thm_main_repaired_vanishing_rate hsupp hsmooth hpos
    le_rfl hm hT zero_lt_one zero_lt_one hδ0 hδ1 (integrable_zero _ _ volume) continuous_const
    hθ₀ hz₀
  exact ⟨hθ₀, hz₀,
    ⟨E₁, hE₁_m, hE₁_p, fun wb hwb ↦ by simpa only [Nat.cast_one] using (hE₁_bd wb hwb).2⟩,
    ⟨E₂, hE₂_m, hE₂_p, fun wb hwb ↦ by simpa only [Nat.cast_one] using (hE₂_bd wb hwb).2⟩⟩

private lemma gaussian1D_fourier_smoothness :
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
    Integrable g volume ∧ Continuous g ∧ fourierSmoothnessNormReal 4 g ≤ ENNReal.ofReal 513 := by
  intro g
  have hcexp_eq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (g x : ℂ)) =
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x; rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_exp]
  have hc : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) volume := by
    simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 1)) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos) 0 0
  have hg_int : Integrable g volume := by
    simpa [show g = fun x ↦ (Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)).re from
      funext fun x ↦ by rw [← congr_fun hcexp_eq x, Complex.ofReal_re]] using
      Complex.reCLM.integrable_comp hc
  refine ⟨hg_int, Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)), ?_⟩
  rw [fourierSmoothnessNormReal_def, fourierSmoothnessNorm_def]
  refine essSup_le_of_ae_le _ (ae_of_all _ fun ω ↦ ENNReal.ofReal_le_ofReal ?_)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show 𝓕 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (g x : ℂ)) ω =
      (Real.exp (-Real.pi * ‖ω‖ ^ 2) : ℂ) by
    rw [hcexp_eq, fourier_gaussian_innerProductSpace (b := (Real.pi : ℂ))
      (by simpa using Real.pi_pos), div_self hpi_ne, Complex.one_cpow, one_mul,
      show -(Real.pi : ℂ) ^ 2 * (‖ω‖ : ℂ) ^ 2 / (Real.pi : ℂ) =
        ((-Real.pi * ‖ω‖ ^ 2 : ℝ) : ℂ) by field_simp [hpi_ne]; push_cast; ring,
      Complex.ofReal_exp], Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let u : ℝ := Real.pi * ‖ω‖ ^ 2
  have htaylor : 1 + u ^ 2 / 2 ≤ Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u by dsimp [u]; positivity) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum; linarith [show 0 ≤ u by dsimp [u]; positivity]
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hpoly : 1 + (2 * Real.pi * ‖ω‖) ^ 4 ≤ 513 * (1 + u ^ 2 / 2) := by
    rw [show (2 * Real.pi * ‖ω‖) ^ 4 = 32 * Real.pi ^ 2 * (u ^ 2 / 2) by dsimp [u]; ring]
    nlinarith [show 0 ≤ u ^ 2 / 2 by positivity]
  calc Real.exp (-Real.pi * ‖ω‖ ^ 2) * (1 + (2 * Real.pi * ‖ω‖) ^ 4)
      ≤ Real.exp (-u) * (513 * Real.exp u) := by
        rw [show -Real.pi * ‖ω‖ ^ 2 = -u by dsimp [u]; ring]
        exact mul_le_mul_of_nonneg_left
          (hpoly.trans (mul_le_mul_of_nonneg_left htaylor (by norm_num))) (Real.exp_pos _).le
    _ = 513 := by rw [← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, Real.exp_neg,
        inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one]

/-- Strictly nontrivial positive-KL witness: on $n = 1, R = 1$ with
$\mathbb{Q} = \frac{1}{2}\mathrm{vol}|_{\overline{B}_1(0)}$ and exponential tilt
$\mathbb{P} = Z^{-1} e^{g} \mathbb{Q}$ ($g(x) = e^{-\pi\|x\|^2}$), $P \ne Q$,
$D_{\mathrm{KL}}(\mathbb{P}\,\|\,\mathbb{Q}) > 0$, and the $O(m^{-1/2} + T^{-1/6})$ bound holds. -/
theorem exists_nontrivial_distinct_kl_witness :
    ∃ (P Q : Measure (EuclideanSpace ℝ (Fin 1))) (Ω : Set (EuclideanSpace ℝ (Fin 1)))
      (ξ : ℝ) (g : EuclideanSpace ℝ (Fin 1) → ℝ) (ρ : ℝ),
      0 < ρ ∧ HasBallSupport P Q Ω 1 ∧ HasSmoothLogRatio P Q Ω ξ g ρ ∧
      (∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal) ∧ Integrable g volume ∧ Continuous g ∧
      P ≠ Q ∧ 0 < (InformationTheory.klDiv P Q).toReal ∧
      ∀ {m T : ℕ} {δ : ℝ}, 1 ≤ m → 3 ≤ T → 0 < δ → δ < 1 →
        let CΘ := paramBoundConst 1 1 ρ
        let r_rep := (T : ℝ) ^ (-(1 : ℝ) / 6) / (m : ℝ)
        (0 : EuclideanSpace ℝ (Fin m)) ∈ paramBox m CΘ ∧ (1 : ℝ) ∈ zInterval 1 CΘ ∧
        ∃ E : Set (Fin m → EuclideanSpace ℝ (Fin 1) × ℝ),
          MeasurableSet E ∧ 1 - δ ≤ (rfParamMeasure 1 m 1).real E ∧ ∀ wb ∈ E,
            |(∫ ζ, klObjective P Q (fun i ↦ (wb i).1) (fun i ↦ (wb i).2)
                  (algAvgTheta CΘ (optAlpha T) r_rep
                    (fun i ↦ (wb i).1) (fun i ↦ (wb i).2) 0 1 ζ T)
                ∂(trajMeasure P Q)) + (InformationTheory.klDiv P Q).toReal| ≤
              (2 * approxConst 1 1 ρ / Real.sqrt m) * (Real.sqrt 1 + Real.sqrt (Real.log δ⁻¹)) +
                beta1Const 1 CΘ * (T : ℝ) ^ (-(1 : ℝ) / 3) +
                ((2 : ℝ) ^ (-(2 : ℝ) / 3) * b2Const CΘ +
                  16 * 1 ^ 3 * CΘ * (Real.exp (8 * 1 * CΘ) + Real.exp (12 * 1 * CΘ)) +
                  (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 * 1 ^ 2 * (1 + Real.exp (4 * 1 * CΘ)) ^ 2)) *
                  (T : ℝ) ^ (-(1 : ℝ) / 6) := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let Q : Measure (EuclideanSpace ℝ (Fin 1)) := ENNReal.ofReal (1 / 2) • volume.restrict B
  obtain ⟨hQ_prob, hB_compl, hQ_open⟩ := uniformUnitBall1D_spec
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2)
  obtain ⟨hg_int, hg_cont, hsmooth_bd⟩ := gaussian1D_fourier_smoothness
  have hg_bd : ∀ x, 0 < g x ∧ g x ≤ 1 := fun x ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _))⟩
  have hexp_g_int : Integrable (fun x ↦ Real.exp (g x)) Q := by
    refine Integrable.of_bound (Real.continuous_exp.comp hg_cont).aestronglyMeasurable
      (Real.exp 1) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hg_bd x).2
  let Z : ℝ := ∫ x, Real.exp (g x) ∂Q
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one ((by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂Q).trans_le
    (integral_mono (integrable_const _) hexp_g_int fun x ↦ Real.one_le_exp (hg_bd x).1.le))
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := Q.tilted g
  have hPQ_ac : P ≪ Q := tilted_absolutelyContinuous Q g
  have hrn_ae : P.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (Real.exp (g x) / Z) :=
    rnDeriv_tilted_left_self hg_cont.measurable.aemeasurable
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x ∈ B | (P.rnDeriv Q x).toReal = Real.exp (g x) / Z}
  have hQ_compl : Q Ωᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hB_compl (ae_iff.mp hrn_ae))
    simp only [Ω, mem_compl_iff, mem_ofPred_eq, not_and] at hx
    by_cases hxB : x ∈ B
    · exact Or.inr fun heq ↦ hx hxB
        (by rw [heq, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)])
    · exact Or.inl hxB
  have hsupp : HasBallSupport P Q Ω 1 :=
    { isProbability_left := isProbabilityMeasure_tilted hexp_g_int,
      isProbability_right := hQ_prob, subset_closedBall := fun _ hx ↦ hx.1,
      measurableSet_domain := Metric.isClosed_closedBall.measurableSet.inter
        (measurableSet_eq_fun (Measure.measurable_rnDeriv P Q).ennreal_toReal
          ((Real.continuous_exp.comp hg_cont).measurable.div_const Z)),
      support_left := hPQ_ac hQ_compl, support_right := hQ_compl }
  have hllr_int : Integrable (MeasureTheory.llr P Q) P := by
    rw [integrable_tilted_iff hexp_g_int]
    refine (Integrable.of_bound
      ((Real.continuous_exp.comp hg_cont).mul (hg_cont.sub continuous_const)).aestronglyMeasurable
      (Real.exp 1 * (1 + |Real.log Z|)) (ae_of_all _ fun x ↦ ?_)).congr (by
        filter_upwards [log_rnDeriv_tilted_left_self hexp_g_int] with x hx
        change Real.exp (g x) * (g x - Real.log (∫ y, Real.exp (g y) ∂Q)) =
          Real.exp (g x) * Real.log ((Q.tilted g).rnDeriv Q x).toReal; rw [hx])
    change ‖Real.exp (g x) * (g x - Real.log Z)‖ ≤ Real.exp 1 * (1 + |Real.log Z|)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hgx : |g x| ≤ 1 := by rw [abs_of_pos (hg_bd x).1]; exact (hg_bd x).2
    exact mul_le_mul (Real.exp_le_exp.mpr (hg_bd x).2)
      ((abs_sub _ _).trans (add_le_add hgx le_rfl)) (abs_nonneg _) (Real.exp_pos _).le
  have hsmooth : HasSmoothLogRatio P Q Ω (Real.log Z) g 513 :=
    { ac := hPQ_ac, integrable_llr := hllr_int, smooth_bound := hsmooth_bd,
      extends_logRatio := fun x hx ↦ by
        rw [hx.2, Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]; ring }
  have hpos : ∀ᵐ y ∂Q, 0 < (P.rnDeriv Q y).toReal := by
    filter_upwards [ae_iff.mpr hQ_compl] with y hy; rw [hy.2]; exact div_pos (Real.exp_pos _) hZ_pos
  have hPQ_ne : P ≠ Q := by
    intro hEq
    have h1 : P.rnDeriv Q =ᵐ[Q] fun _ ↦ (1 : ℝ≥0∞) := by simpa [hEq] using Measure.rnDeriv_self Q
    have hae_log : ∀ᵐ x ∂Q, g x = Real.log Z := by
      filter_upwards [h1, hrn_ae] with x hx1 hxr
      have hto := congrArg ENNReal.toReal (hxr.symm.trans hx1)
      rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le),
        ENNReal.toReal_one, div_eq_one_iff_eq hZ_pos.ne'] at hto
      have := congrArg Real.log hto; rwa [Real.log_exp] at this
    have hex : ∀ U, IsOpen U → U.Nonempty → U ⊆ B → ∃ x ∈ U, g x = Real.log Z := by
      intro U hUo hUne hUB; by_contra h; push Not at h
      exact (hQ_open U hUo hUne hUB).ne' (measure_mono_null (fun x hx ↦ h x hx) (ae_iff.mp hae_log))
    let c₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))
    have hc₂_norm : ‖c₂‖ = 3 / 4 := by
      have hsq : ‖c₂‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [c₂]
      nlinarith [norm_nonneg c₂]
    obtain ⟨x₁, hx₁, hx₁_log⟩ := hex (Metric.ball 0 (1 / 4)) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (by norm_num)⟩ fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hx; rw [Metric.mem_closedBall, dist_zero_right]
        linarith
    obtain ⟨x₂, hx₂, hx₂_log⟩ := hex (Metric.ball c₂ (1 / 8)) Metric.isOpen_ball
      ⟨c₂, Metric.mem_ball_self (by norm_num)⟩ fun x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx; rw [Metric.mem_closedBall, dist_zero_right]
        linarith [norm_add_le (x - c₂) c₂, show ‖(x - c₂) + c₂‖ = ‖x‖ by simp]
    rw [Metric.mem_ball, dist_zero_right] at hx₁
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hx₂
    have hx₂_norm : 5 / 8 < ‖x₂‖ := by
      linarith [norm_add_le (c₂ - x₂) x₂, show ‖(c₂ - x₂) + x₂‖ = ‖c₂‖ by simp]
    have hx_sq : ‖x₁‖ ^ 2 < ‖x₂‖ ^ 2 := by nlinarith [norm_nonneg x₁, norm_nonneg x₂]
    linarith [Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos] :
      -Real.pi * ‖x₂‖ ^ 2 < -Real.pi * ‖x₁‖ ^ 2)]
  have hkl_pos : 0 < (InformationTheory.klDiv P Q).toReal := ENNReal.toReal_pos
    (fun hz ↦ hPQ_ne (InformationTheory.klDiv_eq_zero_iff.mp hz))
    (InformationTheory.klDiv_ne_top hsmooth.ac hsmooth.integrable_llr)
  refine ⟨P, Q, Ω, Real.log Z, g, 513, by norm_num, hsupp, hsmooth, hpos, hg_int, hg_cont,
    hPQ_ne, hkl_pos, ?_⟩
  intro m T δ hm hT hδ0 hδ1
  have hC_pos : 0 < paramBoundConst 1 1 513 := paramBoundConst_pos zero_lt_one (by norm_num)
  have hθ₀ := zero_mem_paramBox (m := m) hC_pos.le
  have hz₀ := one_mem_zInterval zero_le_one hC_pos.le
  obtain ⟨E, hE_m, hE_p, hE_bd⟩ := thm_main_repaired_vanishing_rate hsupp hsmooth hpos
    le_rfl hm hT zero_lt_one (by norm_num) hδ0 hδ1 hg_int hg_cont hθ₀ hz₀
  exact ⟨hθ₀, hz₀, E, hE_m, hE_p, fun wb hwb ↦ by
    simpa only [Nat.cast_one] using (hE_bd wb hwb).2⟩

/-! ### Source Discrepancy Counterexamples (`thm:main` Constants and `lem:zError` Schedule) -/

/-- Errata: for $R, C_\Theta > 0$, $b_1^{\mathrm{raw}} < b_1$. -/
theorem b1RawPaper_lt_b1Const {R CΘ : ℝ} (hR : 0 < R) (hC : 0 < CΘ) :
    b1RawPaper R CΘ < b1Const R CΘ := by
  rw [b1RawPaper_def, b1Const_def]; linarith [show 0 < R * CΘ * Real.exp (8 * R * CΘ) by positivity]

/-- Errata: for $C_\Theta \ne 0$, $b_2^{\mathrm{raw}} = C_\Theta^2/2 < 2C_\Theta^2 = b_2$. -/
theorem b2RawPaper_lt_b2Const {CΘ : ℝ} (hC : CΘ ≠ 0) : b2RawPaper CΘ < b2Const CΘ := by
  rw [b2RawPaper_def, b2Const_def]; linarith [sq_pos_of_ne_zero hC]

/-- Errata: for $R, C_\Theta > 0$, $b_3^{\mathrm{raw}} < b_3$. -/
theorem b3RawPaper_lt_b3Const {R CΘ : ℝ} (hR : 0 < R) (hC : 0 < CΘ) :
    b3RawPaper R CΘ < b3Const R CΘ := by
  rw [b3RawPaper_def, b3Const_def]
  linarith [show 0 < R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) by positivity]

/-- Errata (large regime): $b_4 < b_4^{\mathrm{raw}}$ when $2 < e^{2 R C_\Theta}$. -/
theorem b4RawPaper_gt_b4Const_of_large {R CΘ : ℝ} (hR : 0 < R) (hC : 0 < CΘ)
    (h : 2 < Real.exp (2 * R * CΘ)) : b4Const R CΘ < b4RawPaper R CΘ := by
  rw [b4Const_def, b4RawPaper_def, show Real.exp (10 * R * CΘ) =
      Real.exp (8 * R * CΘ) * Real.exp (2 * R * CΘ) by rw [← Real.exp_add]; ring_nf,
    show 4 * R * CΘ * Real.exp (8 * R * CΘ) = (2 * R * CΘ * Real.exp (8 * R * CΘ)) * 2 by ring,
    show 2 * R * CΘ * (Real.exp (8 * R * CΘ) * Real.exp (2 * R * CΘ)) =
      (2 * R * CΘ * Real.exp (8 * R * CΘ)) * Real.exp (2 * R * CΘ) by ring]
  exact mul_lt_mul_of_pos_left h (by positivity)

/-- Errata (small regime): $b_4^{\mathrm{raw}} < b_4$ when $2 R C_\Theta < \log 2$. -/
theorem b4RawPaper_lt_b4Const_of_small {R CΘ : ℝ} (hR : 0 < R) (hC : 0 < CΘ)
    (h : 2 * R * CΘ < Real.log 2) : b4RawPaper R CΘ < b4Const R CΘ := by
  rw [b4RawPaper_def, b4Const_def, show Real.exp (10 * R * CΘ) =
      Real.exp (8 * R * CΘ) * Real.exp (2 * R * CΘ) by rw [← Real.exp_add]; ring_nf,
    show 2 * R * CΘ * (Real.exp (8 * R * CΘ) * Real.exp (2 * R * CΘ)) =
      (2 * R * CΘ * Real.exp (8 * R * CΘ)) * Real.exp (2 * R * CΘ) by ring,
    show 4 * R * CΘ * Real.exp (8 * R * CΘ) = (2 * R * CΘ * Real.exp (8 * R * CΘ)) * 2 by ring]
  exact mul_lt_mul_of_pos_left ((Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log zero_lt_two))
    (by positivity)

/-- Errata: at $T = 2$, $\mathrm{optAlpha}\,2 = 1$, violating $\alpha < 1$. -/
theorem optAlpha_two_eq_one : optAlpha 2 = 1 := by
  rw [optAlpha_def, Nat.cast_ofNat, ← Real.rpow_add zero_lt_two]; norm_num

/-- Numerical witness at $R = 1, C_\Theta = 1$ for $b_1^{\mathrm{raw}}$–$b_4^{\mathrm{raw}}$. -/
theorem errata_printed_constants_at_one_one :
    b1RawPaper 1 1 < b1Const 1 1 ∧ b2RawPaper 1 < b2Const 1 ∧
      b3RawPaper 1 1 < b3Const 1 1 ∧ b4Const 1 1 < b4RawPaper 1 1 := by
  refine ⟨b1RawPaper_lt_b1Const zero_lt_one zero_lt_one, b2RawPaper_lt_b2Const one_ne_zero,
    b3RawPaper_lt_b3Const zero_lt_one zero_lt_one,
    b4RawPaper_gt_b4Const_of_large zero_lt_one zero_lt_one ?_⟩
  linarith [Real.add_one_lt_exp (show (2 * (1 : ℝ) * 1 : ℝ) ≠ 0 by norm_num)]

/-- Small-parameter witness at $R = 1/10, C_\Theta = 1$ showing $b_4^{\mathrm{raw}} < b_4$. -/
theorem errata_b4_small_regime : b4RawPaper (1 / 10) 1 < b4Const (1 / 10) 1 := by
  refine b4RawPaper_lt_b4Const_of_small (by norm_num) zero_lt_one ?_
  linarith [Real.log_two_gt_d9]

/-- Under $r = \mathrm{optR}\,m\,T\,R\,C_\Theta$, drift $(1 - \alpha) r m b_{3,1} \to +\infty$. -/
theorem errata_opt_drift_diverges {m : ℕ} {R CΘ : ℝ}
    (hm : 1 ≤ m) (hR : 0 < R) (hC : 0 < CΘ) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 - optAlpha T) * optR m T R CΘ * (m : ℝ) *
        (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))))
      Filter.atTop Filter.atTop := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb31_pos : 0 < 16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)) := by
    positivity
  let c : ℝ := (1 - optAlpha 3) * ((2 : ℝ) ^ (-(2 : ℝ) / 3) *
    Real.sqrt (b2Const CΘ / b3Const R CΘ)) *
    (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ)))
  have hc_pos : 0 < c := by
    have := sub_pos.mpr (optAlpha_lt_one le_rfl)
    dsimp [c]; rw [b2Const_def, b3Const_def]; positivity
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos)
  filter_upwards [Filter.eventually_ge_atTop 3] with T hT
  have hα_le : optAlpha T ≤ optAlpha 3 := by
    rw [optAlpha_def, optAlpha_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hT) (by norm_num))
      (by positivity)
  have hr_eq : optR m T R CΘ * (m : ℝ) = (T : ℝ) ^ ((1 : ℝ) / 6) *
      ((2 : ℝ) ^ (-(2 : ℝ) / 3) * Real.sqrt (b2Const CΘ / b3Const R CΘ)) := by
    rw [optR_def, show (T : ℝ) ^ ((1 : ℝ) / 6) / (m : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt (b2Const CΘ / b3Const R CΘ) * (m : ℝ) = (T : ℝ) ^ ((1 : ℝ) / 6) *
        ((m : ℝ) / (m : ℝ)) * ((2 : ℝ) ^ (-(2 : ℝ) / 3) *
        Real.sqrt (b2Const CΘ / b3Const R CΘ)) by ring, div_self hm_pos.ne', mul_one]
  exact (show c * (T : ℝ) ^ ((1 : ℝ) / 6) = (1 - optAlpha 3) * (optR m T R CΘ * (m : ℝ)) *
      (16 * R ^ 3 * CΘ * (Real.exp (8 * R * CΘ) + Real.exp (12 * R * CΘ))) by
    dsimp [c]; rw [hr_eq]; ring).trans_le ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 1 - optAlpha 3 ≤ 1 - optAlpha T by linarith) (by rw [hr_eq]; positivity))
      hb31_pos.le).trans_eq (by ring))

/-- Errata (`approximation.tex` line 564): the intermediate inequality
$\Gamma((n+1)/2)/\Gamma(n/2) < \sqrt{(n-1)/2}$ fails at $n = 2$, where the true ratio is
$\Gamma(3/2)/\Gamma(1) = \sqrt{\pi}/2 > 1/\sqrt{2} = \sqrt{(2-1)/2}$. -/
theorem errata_gautschi_intermediate_false :
    Real.sqrt (((2 : ℝ) - 1) / 2) <
      Real.Gamma (((2 : ℝ) + 1) / 2) / Real.Gamma ((2 : ℝ) / 2) := by
  rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq, show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one,
    show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) ^ 2 * 2 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt zero_le_two (by linarith [Real.pi_gt_three]))
    (by norm_num)

end

end Papers.arxiv_2510_05386
