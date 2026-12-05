module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Bilyk, Johann S. Brauchart, "On the
   lower bounds for the spherical cap discrepancy", arXiv:2502.15984,
   https://arxiv.org/abs/2502.15984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15984.ZonalMoments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Stolarsky's Invariance Principle, Series Discrepancy Formula, and Beck's Lower Bound

Formalizes Section 1 and Section 2 of Dmitriy Bilyk and Johann S. Brauchart, *On the lower bounds
for the spherical cap discrepancy* (`arXiv:2502.15984`):
1. **Stolarsky's invariance principle** (`\label{eq:Stolarsky.s.invariance.principle}` and
   `\label{eq:Stolarsky.s.invariance.principle1}`) proved directly under standard Lean axioms for
   arbitrary Borel probability measures, discrete $N$-point configurations, and $s$-dimensional
   Hausdorff sets, plus the i.i.d. mean-square discrepancy formula from Section 1.
2. **Series representation of squared discrepancy**,
   series representation of the $\alpha$-power distance discrepancy, and the elementary proof of
   **Beck's lower bound**.

## Main declarations

* `Papers.arxiv_2502_15984.stolarsky_invariance_measure`,
  `Papers.arxiv_2502_15984.stolarsky_invariance_principle`,
  `Papers.arxiv_2502_15984.stolarsky_invariance_hausdorff`,
  `Papers.arxiv_2502_15984.expected_sq_sphericalCapDiscrepancy_iid`.
* `Papers.arxiv_2502_15984.norm_sub_rpow_diff_eq_tsum`,
  `Papers.arxiv_2502_15984.measureCapDiscrepancy_sq_eq_tsum`,
  `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_sq_eq_tsum`,
  `Papers.arxiv_2502_15984.powerDistDiscrepancy_eq_tsum`,
  `Papers.arxiv_2502_15984.sphericalCapDiscrepancy_sq_ge_even_tail`,
  `Papers.arxiv_2502_15984.beck_lower_bound`.

## Source correspondence

* `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (`arXiv:2502.15984`):
  `\label{eq:Beck}`, `\label{eq:discrepancy.formula.021}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_15984

open MeasureTheory ProbabilityTheory Metric Set Filter TauCeti.Probability
open scoped ENNReal NNReal Nat RealInnerProductSpace Topology

/-! ### Section 1: Stolarsky's invariance principle and random expectation -/

private lemma integral_abs_inner_uniformSphere {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    (∫ x : SpherePt d,
        |⟪v, (x : EuclideanSpace ℝ (Fin (d + 1)))⟫| ∂uniformSphere d) =
      2 * stolarskyConst d * ‖v‖ := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclid_succ]; omega
  have hmap := map_sq_inner_uniformSphereMeasure hfin v
  rw [finrank_euclid_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hmap
  have hd_half : 0 < (d : ℝ) / 2 := by positivity
  have hmeas_sq : Measurable (fun u : SpherePt d ↦
      ⟪v, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2) := by fun_prop
  have hscale_meas : Measurable (fun t : ℝ ↦ ‖v‖ ^ 2 * t) := by fun_prop
  have hsqrt_meas : AEStronglyMeasurable (fun s : ℝ ↦ Real.sqrt s)
      ((uniformSphere d).map (fun u : SpherePt d ↦
        ⟪v, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)) :=
    Real.continuous_sqrt.aestronglyMeasurable
  have hint1 := integral_map hmeas_sq.aemeasurable hsqrt_meas
  have habs : ∀ u : SpherePt d,
      Real.sqrt (⟪v, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2) =
        |⟪v, (u : EuclideanSpace ℝ (Fin (d + 1)))⟫| := fun u ↦ Real.sqrt_sq_eq_abs _
  simp_rw [habs] at hint1
  rw [← hint1, uniformSphere_def, hmap,
    integral_map hscale_meas.aemeasurable Real.continuous_sqrt.aestronglyMeasurable]
  have hpull : ∀ t : ℝ, Real.sqrt (‖v‖ ^ 2 * t) =
      ‖v‖ * (t ^ (1 / 2 : ℝ) * (1 - t) ^ (0 : ℝ)) := by
    intro t
    rw [Real.rpow_zero, mul_one, Real.sqrt_mul (sq_nonneg ‖v‖),
      Real.sqrt_sq (norm_nonneg v), Real.sqrt_eq_rpow]
  simp_rw [hpull]
  rw [integral_const_mul,
    integral_rpow_mul_one_sub_rpow_betaMeasure (by norm_num) hd_half (by norm_num) (by positivity)]
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
    show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, add_zero, Real.Gamma_one, one_mul,
    Real.Gamma_one_half_eq,
    show (1 : ℝ) + (d : ℝ) / 2 = (d : ℝ) / 2 + 1 by ring,
    Real.Gamma_add_one hd_half.ne',
    show (1 / 2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 by ring,
    stolarskyConst_def]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hG1 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hd_half).ne'
  have hG2 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hd_pos.ne', hG1, hG2, hpi]

private lemma cap_overlap_integral {d : ℕ} (hd : 1 ≤ d) (y z : SpherePt d) :
    (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) y *
          (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) z
        ∂uniformSphere d) =
      1 - stolarskyConst d *
        ‖(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
  let f : ℝ → SpherePt d → ℝ := fun t x₀ ↦
    (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) y *
      (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) z
  have hF_meas : Measurable (Function.uncurry f) := by
    have hm1 : MeasurableSet {q : ℝ × SpherePt d | y ∈ sphericalCap q.2 q.1} := by
      simp only [mem_sphericalCap]
      exact (isClosed_le continuous_fst
        (Continuous.inner continuous_const
          (continuous_subtype_val.comp continuous_snd))).measurableSet
    have hm2 : MeasurableSet {q : ℝ × SpherePt d | z ∈ sphericalCap q.2 q.1} := by
      simp only [mem_sphericalCap]
      exact (isClosed_le continuous_fst
        (Continuous.inner continuous_const
          (continuous_subtype_val.comp continuous_snd))).measurableSet
    have hF_eq : Function.uncurry f = (fun q ↦
        ({q : ℝ × SpherePt d | y ∈ sphericalCap q.2 q.1}).indicator (fun _ ↦ (1 : ℝ)) q *
          ({q : ℝ × SpherePt d | z ∈ sphericalCap q.2 q.1}).indicator (fun _ ↦ (1 : ℝ)) q) := by
      classical
      ext q
      dsimp only [Function.uncurry, f]
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, mem_sphericalCap]
    rw [hF_eq]
    exact (measurable_const.indicator hm1).mul (measurable_const.indicator hm2)
  have hF_int : Integrable (Function.uncurry f)
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d)) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 (Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, f]
    by_cases hy : y ∈ sphericalCap q.2 q.1 <;> by_cases hz : z ∈ sphericalCap q.2 q.1 <;>
      simp [hy, hz]
  rw [integral_integral_swap hF_int]
  dsimp only [f]
  have ht_int : ∀ x₀ : SpherePt d,
      (∫ t in Icc (-1 : ℝ) 1,
          (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) y *
            (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) z) =
        1 + (⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
              ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ -
              |⟪(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1))),
                (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫|) / 2 := by
    intro x₀
    set a := ⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫
    set b := ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫
    set m := min a b
    have ha := inner_mem_Icc_of_spherePt y x₀
    have hb := inner_mem_Icc_of_spherePt z x₀
    have hm_ge : -1 ≤ m := le_min ha.1 hb.1
    have hm_le : m ≤ 1 := (min_le_left a b).trans ha.2
    have hind_eq : ∀ t ∈ Icc (-1 : ℝ) 1,
        (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) y *
          (sphericalCap x₀ t).indicator (1 : SpherePt d → ℝ) z =
          (Icc (-1 : ℝ) m).indicator (fun _ ↦ (1 : ℝ)) t := by
      intro t ht
      by_cases htm : t ≤ m
      · have hta : y ∈ sphericalCap x₀ t := mem_sphericalCap.mpr (htm.trans (min_le_left a b))
        have htb : z ∈ sphericalCap x₀ t := mem_sphericalCap.mpr (htm.trans (min_le_right a b))
        rw [indicator_of_mem hta, indicator_of_mem htb,
          indicator_of_mem (show t ∈ Icc (-1 : ℝ) m from ⟨ht.1, htm⟩)]
        simp
      · have hnot_m : t ∉ Icc (-1 : ℝ) m := fun h ↦ htm h.2
        rw [indicator_of_notMem hnot_m]
        rw [le_min_iff, not_and_or] at htm
        rcases htm with hna | hnb
        · rw [indicator_of_notMem (mt mem_sphericalCap.mp hna), zero_mul]
        · rw [indicator_of_notMem (mt mem_sphericalCap.mp hnb), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Icc hind_eq,
      setIntegral_indicator measurableSet_Icc,
      inter_eq_self_of_subset_right (Icc_subset_Icc_right hm_le),
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      smul_eq_mul, mul_one, inner_sub_left]
    dsimp only [m]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]; ring
  simp_rw [ht_int]
  have h1 : Integrable (fun _ : SpherePt d ↦ (1 : ℝ)) (uniformSphere d) := integrable_const 1
  have h4 : Integrable (fun x₀ : SpherePt d ↦
      |⟪(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1))),
        (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫|)
      (uniformSphere d) := integrable_continuous_sphere (by fun_prop)
  have hsplit : (fun x₀ : SpherePt d ↦
      1 + (⟪(y : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
            ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫ -
            |⟪(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1))),
              (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫|) / 2) =
      fun x₀ : SpherePt d ↦ (1 : ℝ) +
        (1 / 2 : ℝ) * ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ +
        (1 / 2 : ℝ) * ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))),
          (z : EuclideanSpace ℝ (Fin (d + 1)))⟫ -
        (1 / 2 : ℝ) *
          |⟪(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1))),
            (x₀ : EuclideanSpace ℝ (Fin (d + 1)))⟫| := by
    ext x₀
    rw [real_inner_comm (y : EuclideanSpace ℝ (Fin (d + 1))),
      real_inner_comm (z : EuclideanSpace ℝ (Fin (d + 1)))]
    ring
  have h2' : Integrable (fun x₀ : SpherePt d ↦
      ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      (uniformSphere d) := integrable_continuous_sphere (by fun_prop)
  have h3' : Integrable (fun x₀ : SpherePt d ↦
      ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))), (z : EuclideanSpace ℝ (Fin (d + 1)))⟫)
      (uniformSphere d) := integrable_continuous_sphere (by fun_prop)
  have hodd1 : ∀ w : SpherePt d,
      (∫ x₀ : SpherePt d,
          ⟪(x₀ : EuclideanSpace ℝ (Fin (d + 1))),
            (w : EuclideanSpace ℝ (Fin (d + 1)))⟫ ∂uniformSphere d) = 0 :=
    fun w ↦ by simpa using integral_inner_pow_odd (m := 1) odd_one w
  rw [hsplit,
    integral_sub (integrable_continuous_sphere (by fun_prop)) (h4.const_mul _),
    integral_add (integrable_continuous_sphere (by fun_prop)) (h3'.const_mul _),
    integral_add h1 (h2'.const_mul _),
    integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hodd1 y, hodd1 z, integral_abs_inner_uniformSphere hd]
  ring

private lemma integral_norm_sub_uniformSphere_const {d : ℕ} (hd : 1 ≤ d) (y : SpherePt d) :
    (∫ z : SpherePt d,
        ‖(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1)))‖
        ∂uniformSphere d) =
      ∫ u : SpherePt d, ∫ v : SpherePt d,
        ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
        ∂uniformSphere d ∂uniformSphere d := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [finrank_euclid_succ]; omega
  have hindep : ∀ w : SpherePt d,
      (∫ z : SpherePt d,
          ‖(w : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂uniformSphere d) =
        ∫ x : ℝ, Real.sqrt (2 - 2 * (-1 + 2 * x))
          ∂betaMeasure ((d : ℝ) / 2) ((d : ℝ) / 2) := by
    intro w
    have hmap := map_inner_uniformSphereMeasure hfin (w : EuclideanSpace ℝ (Fin (d + 1)))
    rw [finrank_euclid_succ, norm_eq_of_mem_sphere w, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right] at hmap
    simp only [one_mul] at hmap
    have hmeas1 : Measurable (fun z : SpherePt d ↦
        ⟪(w : EuclideanSpace ℝ (Fin (d + 1))), (z : EuclideanSpace ℝ (Fin (d + 1)))⟫) := by
      fun_prop
    have hmeas2 : Measurable (fun x : ℝ ↦ (-1 : ℝ) + 2 * x) := by fun_prop
    have hg_cont : Continuous (fun t : ℝ ↦ Real.sqrt (2 - 2 * t)) := by fun_prop
    have hint := integral_map hmeas1.aemeasurable hg_cont.aestronglyMeasurable
      (μ := uniformSphere d)
    rw [uniformSphere_def, hmap, integral_map hmeas2.aemeasurable hg_cont.aestronglyMeasurable]
      at hint
    rw [← uniformSphere_def] at hint
    rw [hint]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsq := norm_sub_sq_spherePt w z
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [hindep y]
  simp_rw [hindep, integral_const, probReal_univ, one_smul]

private lemma cap_pair_integral {d : ℕ} (hd : 1 ≤ d) (μ₁ μ₂ : Measure (SpherePt d))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        μ₁.real (sphericalCap x₀ t) * μ₂.real (sphericalCap x₀ t)
        ∂uniformSphere d) =
      1 - stolarskyConst d *
        ∫ y : SpherePt d, ∫ z : SpherePt d,
          ‖(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂μ₂ ∂μ₁ := by
  let μTX : Measure (ℝ × SpherePt d) :=
    (volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d)
  let G : (ℝ × SpherePt d) × (SpherePt d × SpherePt d) → ℝ := fun p ↦
    (sphericalCap p.1.2 p.1.1).indicator (1 : SpherePt d → ℝ) p.2.1 *
      (sphericalCap p.1.2 p.1.1).indicator (1 : SpherePt d → ℝ) p.2.2
  have hG_meas : Measurable G := by
    have hm1 : MeasurableSet {p : (ℝ × SpherePt d) × (SpherePt d × SpherePt d) |
        p.2.1 ∈ sphericalCap p.1.2 p.1.1} := by
      simp only [mem_sphericalCap]
      exact (isClosed_le (continuous_fst.comp continuous_fst)
        (Continuous.inner (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).measurableSet
    have hm2 : MeasurableSet {p : (ℝ × SpherePt d) × (SpherePt d × SpherePt d) |
        p.2.2 ∈ sphericalCap p.1.2 p.1.1} := by
      simp only [mem_sphericalCap]
      exact (isClosed_le (continuous_fst.comp continuous_fst)
        (Continuous.inner (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).measurableSet
    have hG_eq : G = fun p ↦
        ({p : (ℝ × SpherePt d) × (SpherePt d × SpherePt d) |
            p.2.1 ∈ sphericalCap p.1.2 p.1.1}).indicator (fun _ ↦ (1 : ℝ)) p *
          ({p : (ℝ × SpherePt d) × (SpherePt d × SpherePt d) |
            p.2.2 ∈ sphericalCap p.1.2 p.1.1}).indicator (fun _ ↦ (1 : ℝ)) p := by
      classical
      ext p
      dsimp only [G]
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, mem_sphericalCap]
    rw [hG_eq]
    exact (measurable_const.indicator hm1).mul (measurable_const.indicator hm2)
  have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hG_int : Integrable (Function.uncurry fun q r ↦ G (q, r)) (μTX.prod (μ₁.prod μ₂)) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, G]
    by_cases h1 : p.2.1 ∈ sphericalCap p.1.2 p.1.1 <;>
      by_cases h2 : p.2.2 ∈ sphericalCap p.1.2 p.1.1 <;>
      simp [h1, h2]
  have hprod_yz : ∀ q : ℝ × SpherePt d,
      (∫ r : SpherePt d × SpherePt d, G (q, r) ∂(μ₁.prod μ₂)) =
        μ₁.real (sphericalCap q.2 q.1) * μ₂.real (sphericalCap q.2 q.1) := by
    intro q
    have hi1 : Integrable ((sphericalCap q.2 q.1).indicator (1 : SpherePt d → ℝ)) μ₁ :=
      (integrable_const 1).indicator (measurableSet_sphericalCap q.2 q.1)
    have hi2 : Integrable ((sphericalCap q.2 q.1).indicator (1 : SpherePt d → ℝ)) μ₂ :=
      (integrable_const 1).indicator (measurableSet_sphericalCap q.2 q.1)
    dsimp only [G]
    rw [integral_prod _ (hi1.mul_prod hi2)]
    simp_rw [integral_const_mul, integral_indicator_one (measurableSet_sphericalCap q.2 q.1)]
    rw [integral_mul_const, integral_indicator_one (measurableSet_sphericalCap q.2 q.1)]
  have hlhs : (∫ t in Icc (-1 : ℝ) 1,
        ∫ x₀ : SpherePt d,
          μ₁.real (sphericalCap x₀ t) * μ₂.real (sphericalCap x₀ t)
          ∂uniformSphere d) =
      ∫ q : ℝ × SpherePt d, (∫ r : SpherePt d × SpherePt d, G (q, r) ∂(μ₁.prod μ₂)) ∂μTX := by
    have hq_int : Integrable (fun q : ℝ × SpherePt d ↦
        ∫ r : SpherePt d × SpherePt d, G (q, r) ∂(μ₁.prod μ₂)) μTX := hG_int.integral_prod_left
    dsimp only [μTX] at hq_int ⊢
    rw [integral_prod _ hq_int]
    simp_rw [hprod_yz]
  rw [hlhs, integral_integral_swap hG_int]
  have hr_eval : ∀ r : SpherePt d × SpherePt d,
      (∫ q : ℝ × SpherePt d, G (q, r) ∂μTX) =
        1 - stolarskyConst d *
          ‖(r.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (r.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
    intro r
    have hslice : Integrable (fun q : ℝ × SpherePt d ↦ G (q, r)) μTX := by
      refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun q ↦ ?_)
      · exact (hG_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      · dsimp only [G]
        by_cases h1 : r.1 ∈ sphericalCap q.2 q.1 <;>
          by_cases h2 : r.2 ∈ sphericalCap q.2 q.1 <;>
          simp [h1, h2]
    dsimp only [μTX] at hslice ⊢
    rw [integral_prod _ hslice]
    exact cap_overlap_integral hd r.1 r.2
  simp_rw [hr_eval]
  have hd_int : Integrable (fun r : SpherePt d × SpherePt d ↦
      ‖(r.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (r.2 : EuclideanSpace ℝ (Fin (d + 1)))‖) (μ₁.prod μ₂) :=
    integrable_continuous_sphere_prod (by fun_prop)
  have : IsProbabilityMeasure (μ₁.prod μ₂) := inferInstance
  rw [integral_sub (integrable_const 1) (hd_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  congr 2
  exact integral_prod _ hd_int

/-- **Stolarsky's invariance principle for Borel probability measures**: for every $d \ge 1$ and
every Borel probability measure $\nu$ on $\mathbb{S}^d$,
$$\frac{1}{C_d} \left(D_{\mathbb{L}_2}^{\mathrm{C}}(\nu)\right)^2
  = \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y})
    - \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\nu(\mathbf{x}) \, d\nu(\mathbf{y}).$$ -/
theorem stolarsky_invariance_measure {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure (SpherePt d)) [IsProbabilityMeasure ν] :
    (1 / stolarskyConst d) * (measureCapDiscrepancy ν) ^ 2 =
      (∫ x : SpherePt d, ∫ y : SpherePt d,
          ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂uniformSphere d ∂uniformSphere d) -
        (∫ x : SpherePt d, ∫ y : SpherePt d,
          ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂ν ∂ν) := by
  have hC_pos := stolarskyConst_pos hd
  have hmeas_cap : ∀ μ : Measure (SpherePt d), [IsProbabilityMeasure μ] →
      Measurable (fun q : ℝ × SpherePt d ↦ μ.real (sphericalCap q.2 q.1)) := by
    intro μ _
    let G : (ℝ × SpherePt d) × SpherePt d → ℝ := fun p ↦
      (sphericalCap p.1.2 p.1.1).indicator (1 : SpherePt d → ℝ) p.2
    have hm : MeasurableSet {p : (ℝ × SpherePt d) × SpherePt d |
        p.2 ∈ sphericalCap p.1.2 p.1.1} := by
      simp only [mem_sphericalCap]
      exact (isClosed_le (continuous_fst.comp continuous_fst)
        (Continuous.inner (continuous_subtype_val.comp continuous_snd)
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).measurableSet
    have hG_eq : G = ({p : (ℝ × SpherePt d) × SpherePt d |
        p.2 ∈ sphericalCap p.1.2 p.1.1}).indicator (fun _ ↦ (1 : ℝ)) := by
      classical
      ext p
      dsimp only [G]
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, mem_sphericalCap]
    have hG_sm : StronglyMeasurable G := by
      rw [hG_eq]; exact stronglyMeasurable_const.indicator hm
    have h_int_eq : (fun q : ℝ × SpherePt d ↦ μ.real (sphericalCap q.2 q.1)) =
        fun q ↦ ∫ y : SpherePt d, G (q, y) ∂μ := by
      ext q; dsimp only [G]
      rw [integral_indicator_one (measurableSet_sphericalCap q.2 q.1)]
    rw [h_int_eq]
    exact hG_sm.integral_prod_right.measurable
  have : IsFiniteMeasure (volume.restrict (Icc (-1 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hpair_int : ∀ (μ₁ μ₂ : Measure (SpherePt d)),
      [IsProbabilityMeasure μ₁] → [IsProbabilityMeasure μ₂] →
      Integrable (fun q : ℝ × SpherePt d ↦
        μ₁.real (sphericalCap q.2 q.1) * μ₂.real (sphericalCap q.2 q.1))
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d)) := by
    intro μ₁ μ₂ _ _
    refine Integrable.of_bound ((hmeas_cap μ₁).mul (hmeas_cap μ₂)).aestronglyMeasurable 1
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one
  have hint_nonneg : 0 ≤ ∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        |ν.real (sphericalCap x₀ t) - (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
        ∂uniformSphere d :=
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  rw [measureCapDiscrepancy_def, Real.sq_sqrt hint_nonneg]
  have hsq_expand : (∫ t in Icc (-1 : ℝ) 1,
      ∫ x₀ : SpherePt d,
        |ν.real (sphericalCap x₀ t) - (uniformSphere d).real (sphericalCap x₀ t)| ^ 2
        ∂uniformSphere d) =
      (∫ t in Icc (-1 : ℝ) 1, ∫ x₀ : SpherePt d,
        ν.real (sphericalCap x₀ t) * ν.real (sphericalCap x₀ t) ∂uniformSphere d) -
        2 * (∫ t in Icc (-1 : ℝ) 1, ∫ x₀ : SpherePt d,
          ν.real (sphericalCap x₀ t) * (uniformSphere d).real (sphericalCap x₀ t)
          ∂uniformSphere d) +
        (∫ t in Icc (-1 : ℝ) 1, ∫ x₀ : SpherePt d,
          (uniformSphere d).real (sphericalCap x₀ t) *
            (uniformSphere d).real (sphericalCap x₀ t) ∂uniformSphere d) := by
    have hi1 := hpair_int ν ν
    have hi2 := hpair_int ν (uniformSphere d)
    have hi3 := hpair_int (uniformSphere d) (uniformSphere d)
    have hdiff_int := hi1.sub (hi2.const_mul 2)
    have hsum_int := hdiff_int.add hi3
    have hprod_tot : Integrable (fun q : ℝ × SpherePt d ↦
        |ν.real (sphericalCap q.2 q.1) - (uniformSphere d).real (sphericalCap q.2 q.1)| ^ 2)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d)) := by
      refine hsum_int.congr (Eventually.of_forall fun q ↦ ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [sq_abs]
      ring
    have hcongr : (∫ q : ℝ × SpherePt d,
          |ν.real (sphericalCap q.2 q.1) - (uniformSphere d).real (sphericalCap q.2 q.1)| ^ 2
          ∂((volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d))) =
        ∫ q : ℝ × SpherePt d,
          ((ν.real (sphericalCap q.2 q.1) * ν.real (sphericalCap q.2 q.1) -
              2 * (ν.real (sphericalCap q.2 q.1) *
                (uniformSphere d).real (sphericalCap q.2 q.1))) +
            (uniformSphere d).real (sphericalCap q.2 q.1) *
              (uniformSphere d).real (sphericalCap q.2 q.1))
          ∂((volume.restrict (Icc (-1 : ℝ) 1)).prod (uniformSphere d)) :=
      integral_congr_ae (Eventually.of_forall fun q ↦ by
        dsimp only
        rw [sq_abs]
        ring)
    have heval_sum := integral_add hdiff_int hi3
    have heval_diff := integral_sub hi1 (hi2.const_mul 2)
    dsimp only [Pi.add_apply, Pi.sub_apply] at heval_sum heval_diff
    rw [← integral_prod _ hprod_tot, ← integral_prod _ hi1, ← integral_prod _ hi2,
      ← integral_prod _ hi3, hcongr, heval_sum, heval_diff, integral_const_mul]
  rw [hsq_expand, cap_pair_integral hd ν ν, cap_pair_integral hd ν (uniformSphere d),
    cap_pair_integral hd (uniformSphere d) (uniformSphere d)]
  have hcross : (∫ y : SpherePt d, ∫ z : SpherePt d,
        ‖(y : EuclideanSpace ℝ (Fin (d + 1))) - (z : EuclideanSpace ℝ (Fin (d + 1)))‖
        ∂uniformSphere d ∂ν) =
      ∫ x : SpherePt d, ∫ y : SpherePt d,
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖
        ∂uniformSphere d ∂uniformSphere d := by
    rw [integral_congr_ae (Eventually.of_forall fun y ↦ integral_norm_sub_uniformSphere_const hd y),
      integral_const, probReal_univ, one_smul]
  rw [hcross]
  field_simp [hC_pos.ne']
  ring

/-- **Stolarsky's invariance principle** for $N$-point configurations on $\mathbb{S}^d$:
for $d \ge 2$ (and $d \ge 1$), $N \ge 1$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in
\mathbb{S}^d$,
$$\frac{1}{C_d} \left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  = \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y})
    - \frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \|\mathbf{x}_j - \mathbf{x}_k\|.$$ -/
theorem stolarsky_invariance_principle {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) :
    (1 / stolarskyConst d) * (sphericalCapDiscrepancy x) ^ 2 =
      (∫ u : SpherePt d, ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂uniformSphere d ∂uniformSphere d) -
        (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin N, ∑ k : Fin N,
            ‖(x j : EuclideanSpace ℝ (Fin (d + 1))) - (x k : EuclideanSpace ℝ (Fin (d + 1)))‖ := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [sphericalCapDiscrepancy_eq_measureCapDiscrepancy,
    stolarsky_invariance_measure (by omega : 1 ≤ d) (empiricalSphereMeasure x)]
  congr 1
  have hinner : ∀ u : SpherePt d,
      ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂empiricalSphereMeasure x =
        (1 / (N : ℝ)) * ∑ k : Fin N,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (x k : EuclideanSpace ℝ (Fin (d + 1)))‖ :=
    fun u ↦ empirical_integral_eq_sum x (by fun_prop)
  simp_rw [hinner]
  rw [empirical_integral_eq_sum x (by fun_prop), ← Finset.mul_sum, ← mul_assoc,
    one_div_mul_one_div, sq]

/-- **Stolarsky's invariance principle for $s$-dimensional Hausdorff sets**: for $d \ge 2$ and
$\mathbf{X} \subseteq \mathbb{S}^d$ with $0 < \mathcal{H}_s(\mathbf{X}) < \infty$,
$$\frac{1}{C_d} \left(D_{\mathbb{L}_2, s}^{\mathrm{C}}(\mathbf{X})\right)^2
  = \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y})
    - \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\mu_{\mathbf{X}}(\mathbf{x}) \, d\mu_{\mathbf{X}}(\mathbf{y}).$$ -/
theorem stolarsky_invariance_hausdorff {d : ℕ} (hd : 2 ≤ d) {s : ℝ} {X : Set (SpherePt d)}
    (hpos : 0 < μH[s] X) (hfin : μH[s] X ≠ ⊤) :
    (1 / stolarskyConst d) * (hausdorffCapDiscrepancy s X) ^ 2 =
      (∫ u : SpherePt d, ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂uniformSphere d ∂uniformSphere d) -
        (∫ u : SpherePt d, ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂normalizedHausdorffMeasure s X ∂normalizedHausdorffMeasure s X) := by
  let _ : IsProbabilityMeasure (normalizedHausdorffMeasure s X) :=
    isProbabilityMeasure_normalizedHausdorffMeasure hpos hfin
  rw [hausdorffCapDiscrepancy_eq_measureCapDiscrepancy]
  exact stolarsky_invariance_measure (by omega : 1 ≤ d) (normalizedHausdorffMeasure s X)

/-- Expected squared spherical cap $\mathbb{L}_2$-discrepancy of $N \ge 1$ independent uniformly
distributed random points on $\mathbb{S}^d$ ($d \ge 2$):
$$\mathbb{E}\big[(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{X}_1, \dots, \mathbf{X}_N))^2\big]
  = \left( C_d \int_{\mathbb{S}^d} \int_{\mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\| \,
      d\sigma_d(\mathbf{x}) \, d\sigma_d(\mathbf{y}) \right) \frac{1}{N}.$$ -/
theorem expected_sq_sphericalCapDiscrepancy_iid {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (∫ X : Fin N → SpherePt d, (sphericalCapDiscrepancy X) ^ 2
        ∂Measure.pi (fun _ : Fin N ↦ uniformSphere d)) =
      (stolarskyConst d *
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
          ∂uniformSphere d ∂uniformSphere d) * (1 / (N : ℝ)) := by
  classical
  set μP := Measure.pi (fun _ : Fin N ↦ uniformSphere d)
  set I_d := ∫ u : SpherePt d, ∫ v : SpherePt d,
    ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖
    ∂uniformSphere d ∂uniformSphere d
  have hC_pos := stolarskyConst_pos (by omega : 1 ≤ d)
  have hstol : ∀ X : Fin N → SpherePt d,
      (sphericalCapDiscrepancy X) ^ 2 =
        stolarskyConst d *
          (I_d - (1 / (N : ℝ) ^ 2) *
            ∑ j : Fin N, ∑ k : Fin N,
              ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) -
                (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) := by
    intro X
    have h := stolarsky_invariance_principle hd hN X
    dsimp only [I_d]
    calc (sphericalCapDiscrepancy X) ^ 2
        = stolarskyConst d * ((1 / stolarskyConst d) * (sphericalCapDiscrepancy X) ^ 2) := by
          field_simp [hC_pos.ne']
      _ = stolarskyConst d *
            (I_d - (1 / (N : ℝ) ^ 2) *
              ∑ j : Fin N, ∑ k : Fin N,
                ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) -
                  (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) := by
          rw [h]
  simp_rw [hstol]
  have hterm_int : ∀ j k : Fin N,
      Integrable (fun X : Fin N → SpherePt d ↦
        ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) - (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) μP := by
    intro j k
    have hc : Continuous (fun X : Fin N → SpherePt d ↦
        ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) - (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) := by
      fun_prop
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact Integrable.of_bound hc.aestronglyMeasurable M
      (Eventually.of_forall fun X ↦ hM X (mem_univ X))
  have hpair_eval : ∀ j k : Fin N,
      (∫ X : Fin N → SpherePt d,
          ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) - (X k : EuclideanSpace ℝ (Fin (d + 1)))‖ ∂μP) =
        if j = k then 0 else I_d := by
    intro j k
    split_ifs with hjk
    · subst hjk
      simp
    · have hmap_pair : μP.map (fun X : Fin N → SpherePt d ↦ (X j, X k)) =
          (uniformSphere d).prod (uniformSphere d) :=
        (TauCeti.measurePreserving_eval_pair (fun _ : Fin N ↦ uniformSphere d) hjk).map_eq
      have hg_cont : Continuous (fun p : SpherePt d × SpherePt d ↦
          ‖(p.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖) := by fun_prop
      have hint' := integral_map
        ((by fun_prop : Measurable fun X : Fin N → SpherePt d ↦ (X j, X k)).aemeasurable)
        (μ := μP) (f := fun p : SpherePt d × SpherePt d ↦
          ‖(p.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖)
        (by rw [hmap_pair]; exact hg_cont.aestronglyMeasurable)
      rw [hmap_pair, integral_prod _ (integrable_continuous_sphere_prod hg_cont)] at hint'
      exact hint'.symm
  have hsum_int : Integrable (fun X : Fin N → SpherePt d ↦
      ∑ j : Fin N, ∑ k : Fin N,
        ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) - (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) μP :=
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k
  rw [integral_const_mul, integral_sub (integrable_const I_d) (hsum_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hterm_int j k]
  have hinner_sum : ∀ j : Fin N,
      (∫ X : Fin N → SpherePt d,
          (∑ k : Fin N,
            ‖(X j : EuclideanSpace ℝ (Fin (d + 1))) -
              (X k : EuclideanSpace ℝ (Fin (d + 1)))‖) ∂μP) =
        ((N : ℝ) - 1) * I_d := by
    intro j
    rw [integral_finsetSum _ fun k _ ↦ hterm_int j k]
    simp_rw [hpair_eval j]
    have hcard : (Finset.univ.filter (fun k : Fin N ↦ ¬j = k)).card = N - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun k : Fin N ↦ j = k)
      have h2 : (Finset.univ.filter (fun k : Fin N ↦ j = k)).card = 1 := by
        rw [Finset.card_eq_one]; refine ⟨j, ?_⟩; ext k; simp [eq_comm]
      rw [h2, Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun k : Fin N ↦ j = k)]
    have hs1 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬j = k),
        (if j = k then (0 : ℝ) else I_d) = ((N - 1 : ℕ) : ℝ) * I_d := by
      rw [Finset.sum_congr rfl (fun k hk ↦ ite_eq_right (Finset.mem_filter.mp hk).2),
        Finset.sum_const, hcard, nsmul_eq_mul]
    have hs2 : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ j = k),
        (if j = k then (0 : ℝ) else I_d) = 0 := by
      rw [Finset.sum_congr rfl (fun k hk ↦ ite_eq_left (Finset.mem_filter.mp hk).2),
        Finset.sum_const_zero]
    rw [hs1, hs2, add_zero, Nat.cast_sub hN, Nat.cast_one]
  simp_rw [hinner_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]
  ring

/-! ### Section 2: Series representation of discrepancy and Beck's lower bound -/

private lemma integral_prod_norm_sub_rpow_eq_tsum {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure (SpherePt d)) [IsProbabilityMeasure μ] :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
        ∂μ ∂μ) =
      (2 : ℝ) ^ (α / 2) -
        (2 : ℝ) ^ (α / 2) * ∑' k : ℕ, binomCoeff α (k + 1) * zonalMomentEnergy (k + 1) μ := by
  let f : ℕ → SpherePt d × SpherePt d → ℝ := fun k p ↦
    (2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1) *
      ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
  have hf_meas : ∀ k : ℕ, AEStronglyMeasurable (f k) (μ.prod μ) := fun k ↦
    (Continuous.aestronglyMeasurable (by dsimp only [f]; fun_prop))
  have hf_norm_sum : ∑' k : ℕ, ∫⁻ p : SpherePt d × SpherePt d, ‖f k p‖ₑ ∂(μ.prod μ) ≠ ⊤ := by
    have hle : ∀ k : ℕ, ∫⁻ p : SpherePt d × SpherePt d, ‖f k p‖ₑ ∂(μ.prod μ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1)) := by
      intro k
      have hpt : ∀ p : SpherePt d × SpherePt d,
          ‖f k p‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1)) := by
        intro p
        rw [Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [f]
        rw [abs_mul, abs_pow,
          abs_of_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
            (binomCoeff_pos hα0 hα2 (by omega)))]
        have hip : |⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫| ≤ 1 :=
          abs_le.mpr (inner_mem_Icc_of_spherePt p.1 p.2)
        exact mul_le_of_le_one_right
          (mul_pos (Real.rpow_pos_of_pos two_pos _) (binomCoeff_pos hα0 hα2 (by omega))).le
          (pow_le_one₀ (abs_nonneg _) hip)
      have : IsProbabilityMeasure (μ.prod μ) := inferInstance
      calc ∫⁻ p, ‖f k p‖ₑ ∂(μ.prod μ)
          ≤ ∫⁻ _p, ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1)) ∂(μ.prod μ) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1)) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hsum_real : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1)) :=
      ((summable_binomCoeff hα0 hα2).comp_injective (add_left_injective 1)).mul_left _
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (α / 2) * binomCoeff α (k + 1))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
          (binomCoeff_pos hα0 hα2 (by omega)).le)
        hsum_real]
      exact ENNReal.ofReal_lt_top
    exact ne_top_of_le_ne_top hsum_enn.ne (tsum_le_tsum hle)
  have hpt_eq : ∀ p : SpherePt d × SpherePt d,
      ‖(p.1 : EuclideanSpace ℝ (Fin (d + 1))) - (p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α =
        (2 : ℝ) ^ (α / 2) - ∑' k : ℕ, f k p := by
    intro p
    have hs := (hasSum_norm_sub_rpow_sphere hα0 hα2 p.1 p.2).tsum_eq
    have hsum_all := (hasSum_norm_sub_rpow_sphere hα0 hα2 p.1 p.2).summable
    rw [← hs, hsum_all.tsum_eq_zero_add]
    simp only [pow_zero, Ring.choose_zero_right, mul_one]
    have htail : (∑' k : ℕ,
        (2 : ℝ) ^ (α / 2) *
          ((-1 : ℝ) ^ (k + 1) * Ring.choose (α / 2) (k + 1) *
            ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1))) =
        -(∑' k : ℕ, f k p) := by
      rw [← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      dsimp only [f]
      rw [neg_one_pow_mul_choose_half_eq_neg_binomCoeff]
      ring
    rw [htail]
    ring
  have hd_cont : Continuous (fun p : SpherePt d × SpherePt d ↦
      ‖(p.1 : EuclideanSpace ℝ (Fin (d + 1))) -
        (p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le
  rw [← integral_prod _ (integrable_continuous_sphere_prod hd_cont)]
  simp_rw [hpt_eq]
  have hf_tsum_int : Integrable (fun p : SpherePt d × SpherePt d ↦ ∑' k : ℕ, f k p) (μ.prod μ) := by
    have hsub : (fun p : SpherePt d × SpherePt d ↦ ∑' k : ℕ, f k p) =
        fun p ↦ (2 : ℝ) ^ (α / 2) -
          ‖(p.1 : EuclideanSpace ℝ (Fin (d + 1))) -
            (p.2 : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α := by
      ext p; linarith [hpt_eq p]
    rw [hsub]
    have : IsProbabilityMeasure (μ.prod μ) := inferInstance
    exact (integrable_const _).sub (integrable_continuous_sphere_prod hd_cont)
  have : IsProbabilityMeasure (μ.prod μ) := inferInstance
  rw [integral_sub (integrable_const _) hf_tsum_int, integral_const, probReal_univ, one_smul,
    integral_tsum hf_meas hf_norm_sum]
  have fk_eval : ∀ k : ℕ,
      (∫ p : SpherePt d × SpherePt d, f k p ∂(μ.prod μ)) =
        (2 : ℝ) ^ (α / 2) * (binomCoeff α (k + 1) * zonalMomentEnergy (k + 1) μ) := by
    intro k
    have hc : Continuous (fun p : SpherePt d × SpherePt d ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) := by fun_prop
    dsimp only [f]
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_const_mul,
      integral_prod _ (integrable_continuous_sphere_prod hc), ← zonalMomentEnergy_def]
  simp_rw [fk_eval, tsum_mul_left]

/-- **Power-series representation of the difference of $\alpha$-power distance energies**:
for $0 < \alpha < 2$, $d \ge 1$, and any Borel probability measure $\nu$ on $\mathbb{S}^d$,
$$\iint_{\mathbb{S}^d \times \mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\|^\alpha
    \, d\sigma_d \, d\sigma_d
  - \iint_{\mathbb{S}^d \times \mathbb{S}^d} \|\mathbf{x} - \mathbf{y}\|^\alpha \, d\nu \, d\nu
  = 2^{\alpha/2} \sum_{m=1}^\infty \frac{-(-\alpha/2)_m}{m!}
    \big(I_m(\nu) - I_m(\sigma_d)\big).$$ -/
theorem norm_sub_rpow_diff_eq_tsum {d : ℕ} {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ν : Measure (SpherePt d)) [IsProbabilityMeasure ν] :
    (∫ x : SpherePt d, ∫ y : SpherePt d,
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
        ∂uniformSphere d ∂uniformSphere d) -
      (∫ x : SpherePt d, ∫ y : SpherePt d,
        ‖(x : EuclideanSpace ℝ (Fin (d + 1))) - (y : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
        ∂ν ∂ν) =
      (2 : ℝ) ^ (α / 2) *
        ∑' k : ℕ, binomCoeff α (k + 1) *
          (zonalMomentEnergy (k + 1) ν - zonalMomentEnergy (k + 1) (uniformSphere d)) := by
  have hz_le_one : ∀ (m : ℕ) (μ : Measure (SpherePt d)), [IsProbabilityMeasure μ] →
      zonalMomentEnergy m μ ≤ 1 := by
    intro m μ _
    have : IsProbabilityMeasure (μ.prod μ) := inferInstance
    have hc : Continuous (fun p : SpherePt d × SpherePt d ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
          (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m) := by fun_prop
    rw [zonalMomentEnergy_def, ← integral_prod _ (integrable_continuous_sphere_prod hc)]
    calc ∫ p : SpherePt d × SpherePt d,
            ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂(μ.prod μ)
        ≤ ‖∫ p : SpherePt d × SpherePt d,
            ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m ∂(μ.prod μ)‖ := Real.le_norm_self _
      _ ≤ ∫ p : SpherePt d × SpherePt d,
            ‖⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ m‖ ∂(μ.prod μ) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _p : SpherePt d × SpherePt d, (1 : ℝ) ∂(μ.prod μ) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const 1) (ae_of_all _ fun p ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (inner_mem_Icc_of_spherePt p.1 p.2))
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  have hsum_bd : ∀ μ : Measure (SpherePt d), [IsProbabilityMeasure μ] →
      Summable (fun k : ℕ ↦ binomCoeff α (k + 1) * zonalMomentEnergy (k + 1) μ) := by
    intro μ _
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le
        (zonalMomentEnergy_nonneg (k + 1) μ))
      (fun k ↦ mul_le_of_le_one_right (binomCoeff_pos hα0 hα2 (by omega)).le
        (hz_le_one (k + 1) μ))
      ((summable_binomCoeff hα0 hα2).comp_injective (add_left_injective 1))
  rw [integral_prod_norm_sub_rpow_eq_tsum hα0 hα2 (uniformSphere d),
    integral_prod_norm_sub_rpow_eq_tsum hα0 hα2 ν]
  have hsub : (∑' k : ℕ, binomCoeff α (k + 1) * zonalMomentEnergy (k + 1) ν) -
      (∑' k : ℕ, binomCoeff α (k + 1) * zonalMomentEnergy (k + 1) (uniformSphere d)) =
      ∑' k : ℕ, binomCoeff α (k + 1) *
        (zonalMomentEnergy (k + 1) ν - zonalMomentEnergy (k + 1) (uniformSphere d)) := by
    rw [← Summable.tsum_sub (hsum_bd ν) (hsum_bd (uniformSphere d))]
    exact tsum_congr fun k ↦ (mul_sub _ _ _).symm
  linarith [congrArg ((2 : ℝ) ^ (α / 2) * ·) hsub]

/-- **Series representation of squared discrepancy for Borel probability measures**: for every
$d \ge 1$ and Borel probability measure $\nu$ on $\mathbb{S}^d$,
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\nu)\right)^2
  = \sqrt{2}\,C_d \sum_{m=1}^\infty \frac{-(-1/2)_m}{m!}
    \big(I_m(\nu) - I_m(\sigma_d)\big),$$
where every summand is nonnegative. -/
theorem measureCapDiscrepancy_sq_eq_tsum {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure (SpherePt d)) [IsProbabilityMeasure ν] :
    (measureCapDiscrepancy ν) ^ 2 =
      Real.sqrt 2 * stolarskyConst d *
        ∑' k : ℕ, binomCoeff 1 (k + 1) *
          (zonalMomentEnergy (k + 1) ν - zonalMomentEnergy (k + 1) (uniformSphere d)) := by
  have hC_pos := stolarskyConst_pos hd
  have hstol := stolarsky_invariance_measure hd ν
  have hser := norm_sub_rpow_diff_eq_tsum zero_lt_one (by norm_num) ν
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow] at hser
  rw [hser] at hstol
  field_simp [hC_pos.ne'] at hstol
  linarith

/-- Summability of the zonal-moment discrepancy series for any Borel probability measure $\nu$ on
$\mathbb{S}^d$ ($d \ge 1$) and $0 < \alpha < 2$. -/
theorem summable_binomCoeff_mul_zonalMoment_diff {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (ν : Measure (SpherePt d)) [IsProbabilityMeasure ν] :
    Summable (fun k : ℕ ↦
      binomCoeff α (k + 1) *
        (zonalMomentEnergy (k + 1) ν - zonalMomentEnergy (k + 1) (uniformSphere d))) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (binomCoeff_pos hα0 hα2 (by omega)).le
      (zonalMomentEnergy_sub_uniformSphere_nonneg hd (k + 1) ν))
    (fun k ↦ ?_)
    ((summable_binomCoeff hα0 hα2).comp_injective (add_left_injective 1))
  refine mul_le_of_le_one_right (binomCoeff_pos hα0 hα2 (by omega)).le ?_
  have hz_nn := zonalMomentEnergy_nonneg (k + 1) (uniformSphere d)
  have : IsProbabilityMeasure (ν.prod ν) := inferInstance
  have hc : Continuous (fun p : SpherePt d × SpherePt d ↦
      ⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
        (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) := by fun_prop
  have hz_le : zonalMomentEnergy (k + 1) ν ≤ 1 := by
    rw [zonalMomentEnergy_def, ← integral_prod _ (integrable_continuous_sphere_prod hc)]
    refine (Real.le_norm_self _).trans ((norm_integral_le_integral_norm _).trans ?_)
    calc ∫ p : SpherePt d × SpherePt d,
            ‖⟪(p.1 : EuclideanSpace ℝ (Fin (d + 1))),
              (p.2 : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)‖ ∂(ν.prod ν)
        ≤ ∫ _p : SpherePt d × SpherePt d, (1 : ℝ) ∂(ν.prod ν) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const 1) (ae_of_all _ fun p ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (inner_mem_Icc_of_spherePt p.1 p.2))
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  linarith

/-- **Series representation of squared spherical cap discrepancy** for $N$-point sets on
$\mathbb{S}^d$ ($d \ge 2$, $N \ge 1$):
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  = \sqrt{2}\,C_d \sum_{m=1}^\infty \frac{-(-1/2)_m}{m!}
    \left( \frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^m
      - \iint_{\mathbb{S}^d \times \mathbb{S}^d} \langle \mathbf{u}, \mathbf{v} \rangle^m
        \, d\sigma_d \, d\sigma_d \right).$$ -/
theorem sphericalCapDiscrepancy_sq_eq_tsum {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (x : Fin N → SpherePt d) :
    (sphericalCapDiscrepancy x) ^ 2 =
      Real.sqrt 2 * stolarskyConst d *
        ∑' k : ℕ, binomCoeff 1 (k + 1) *
          ((1 / (N : ℝ) ^ 2) *
              (∑ j : Fin N, ∑ l : Fin N,
                ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) -
            ∫ u : SpherePt d, ∫ v : SpherePt d,
              ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
                (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
              ∂uniformSphere d ∂uniformSphere d) := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [sphericalCapDiscrepancy_eq_measureCapDiscrepancy,
    measureCapDiscrepancy_sq_eq_tsum (by omega : 1 ≤ d) (empiricalSphereMeasure x)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]

/-- **Series representation of the $\alpha$-power distance discrepancy** $S_\alpha(\mathbf{x}_1,
\dots, \mathbf{x}_N)$ ($0 < \alpha < 2$, $N \ge 1$):
$$S_\alpha(\mathbf{x}_1, \dots, \mathbf{x}_N)
  = 2^{\alpha/2} \sum_{m=1}^\infty \frac{-(-\alpha/2)_m}{m!}
    \left( \frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^m
      - \iint_{\mathbb{S}^d \times \mathbb{S}^d} \langle \mathbf{u}, \mathbf{v} \rangle^m
        \, d\sigma_d \, d\sigma_d \right).$$ -/
theorem powerDistDiscrepancy_eq_tsum {d N : ℕ} (hN : 1 ≤ N) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (x : Fin N → SpherePt d) :
    powerDistDiscrepancy α x =
      (2 : ℝ) ^ (α / 2) *
        ∑' k : ℕ, binomCoeff α (k + 1) *
          ((1 / (N : ℝ) ^ 2) *
              (∑ j : Fin N, ∑ l : Fin N,
                ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) -
            ∫ u : SpherePt d, ∫ v : SpherePt d,
              ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
                (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
              ∂uniformSphere d ∂uniformSphere d) := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  have hemp : (∫ u : SpherePt d, ∫ v : SpherePt d,
        ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
        ∂empiricalSphereMeasure x ∂empiricalSphereMeasure x) =
      (1 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ l : Fin N,
          ‖(x j : EuclideanSpace ℝ (Fin (d + 1))) -
            (x l : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α := by
    have hinner : ∀ u : SpherePt d,
        ∫ v : SpherePt d,
            ‖(u : EuclideanSpace ℝ (Fin (d + 1))) - (v : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α
            ∂empiricalSphereMeasure x =
          (1 / (N : ℝ)) * ∑ l : Fin N,
            ‖(u : EuclideanSpace ℝ (Fin (d + 1))) -
              (x l : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ α := fun u ↦
      empirical_integral_eq_sum x (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le)
    simp_rw [hinner]
    rw [empirical_integral_eq_sum x (by
        refine Continuous.mul continuous_const (continuous_finsetSum _ fun l _ ↦ ?_)
        exact Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hα0.le),
      ← Finset.mul_sum, ← mul_assoc, one_div_mul_one_div, sq]
  rw [powerDistDiscrepancy_def, ← hemp,
    norm_sub_rpow_diff_eq_tsum hα0 hα2 (empiricalSphereMeasure x)]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]

theorem tsum_comp_le_tsum_of_nonneg {f : ℕ → ℝ} (hf : Summable f) (hnn : ∀ k, 0 ≤ f k)
    {g : ℕ → ℕ} (hg : Function.Injective g) :
    (∑' r : ℕ, f (g r)) ≤ ∑' k : ℕ, f k := by
  refine le_of_tendsto' (hf.comp_injective hg).hasSum.tendsto_sum_nat fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Finset.sum_image hg.injOn]
  exact hf.sum_le_tsum _ fun k _ ↦ hnn k

/-- **Even-index tail lower bound**: for
$d \ge 2$,
$N \ge 1$, $M \ge 1$, and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$\left(D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)\right)^2
  \ge \sqrt{2}\,C_d \sum_{r=M}^\infty \frac{-(-1/2)_{2r}}{(2r)!}
    \left( \frac{1}{N^2} \sum_{j=1}^N \sum_{k=1}^N \langle \mathbf{x}_j, \mathbf{x}_k \rangle^{2r}
      - \frac{(1/2)_r}{((d+1)/2)_r} \right).$$ -/
theorem sphericalCapDiscrepancy_sq_ge_even_tail {d N M : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hM : 1 ≤ M) (x : Fin N → SpherePt d) :
    Real.sqrt 2 * stolarskyConst d *
        (∑' r : ℕ, binomCoeff 1 (2 * (M + r)) *
          ((1 / (N : ℝ) ^ 2) *
              (∑ j : Fin N, ∑ l : Fin N,
                ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) -
            pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
  let _ : IsProbabilityMeasure (empiricalSphereMeasure x) :=
    isProbabilityMeasure_empiricalSphereMeasure hN x
  rw [sphericalCapDiscrepancy_sq_eq_tsum hd hN x]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
  let f : ℕ → ℝ := fun k ↦
    binomCoeff 1 (k + 1) *
      ((1 / (N : ℝ) ^ 2) *
          (∑ j : Fin N, ∑ l : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)) -
        ∫ u : SpherePt d, ∫ v : SpherePt d,
          ⟪(u : EuclideanSpace ℝ (Fin (d + 1))),
            (v : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (k + 1)
          ∂uniformSphere d ∂uniformSphere d)
  have hf_sum : Summable f := by
    refine (summable_binomCoeff_mul_zonalMoment_diff (by omega : 1 ≤ d)
      zero_lt_one (by norm_num) (empiricalSphereMeasure x)).congr fun k ↦ ?_
    dsimp only [f]
    rw [zonalMomentEnergy_empiricalSphereMeasure, zonalMomentEnergy_def]
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦
    mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
      (empirical_inner_pow_sub_integral_nonneg hd hN x (k + 1))
  let g : ℕ → ℕ := fun r ↦ 2 * (M + r) - 1
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    dsimp only [g] at hab; omega
  have hcomp_le := tsum_comp_le_tsum_of_nonneg hf_sum hf_nn hg_inj
  refine (le_of_eq ?_).trans hcomp_le
  refine tsum_congr fun r ↦ ?_
  dsimp only [f, g]
  have h2Mr : 2 * (M + r) - 1 + 1 = 2 * (M + r) := by omega
  rw [h2Mr, double_integral_inner_pow_even (by omega : 1 ≤ d) (M + r)]

/-- **Beck's lower bound** proved via the Section 2 series method: for every
dimension $d \ge 2$, there exists an explicit constant $c > 0$ depending only on $d$ such that for
every $N \ge 2$ and all $\mathbf{x}_1, \dots, \mathbf{x}_N \in \mathbb{S}^d$,
$$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N)
  \ge c \, N^{-1/2 - 1/(2d)}.$$ -/
theorem beck_lower_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ x : Fin N → SpherePt d,
      c * (N : ℝ) ^ (-(1 / 2 : ℝ) - 1 / (2 * (d : ℝ))) ≤ sphericalCapDiscrepancy x := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let β : ℝ := Real.Gamma (((d : ℝ) + 1) / 2) / Real.Gamma (1 / 2)
  have hβ_pos : 0 < β := div_pos (Real.Gamma_pos_of_pos (by positivity))
    (Real.Gamma_pos_of_pos (by norm_num))
  let Λ : ℝ := max 1 ((2 * β) ^ (2 / (d : ℝ)))
  have hΛ_ge_one : 1 ≤ Λ := le_max_left _ _
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge_one
  let c_sq : ℝ := stolarskyConst d / (4 * Real.sqrt Real.pi * Real.sqrt (2 * Λ))
  have hc_sq_pos : 0 < c_sq :=
    div_pos (stolarskyConst_pos (by omega)) (by positivity)
  refine ⟨Real.sqrt c_sq, Real.sqrt_pos.mpr hc_sq_pos, ?_⟩
  intro N hN x
  have hN1 : 1 ≤ N := by omega
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  set xN : ℝ := Λ * (N : ℝ) ^ (2 / (d : ℝ))
  have hxN_ge_one : 1 ≤ xN := by
    dsimp only [xN]
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Λ * (N : ℝ) ^ (2 / (d : ℝ)) :=
        mul_le_mul hΛ_ge_one
          (Real.one_le_rpow (by exact_mod_cast hN1) (by positivity)) zero_le_one hΛ_pos.le
  set M : ℕ := ⌈xN⌉₊
  have hM_ge_xN : xN ≤ (M : ℝ) := Nat.le_ceil xN
  have hM1 : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one (hxN_ge_one.trans hM_ge_xN)
    exact_mod_cast this
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_2xN : (M : ℝ) ≤ 2 * xN := by
    have hlt := (Nat.ceil_lt_add_one (le_trans zero_le_one hxN_ge_one)).le
    linarith
  have hMd2 : 2 * β * (N : ℝ) ≤ (M : ℝ) ^ ((d : ℝ) / 2) := by
    have hxN_ge_2β : (2 * β * (N : ℝ)) ^ (2 / (d : ℝ)) ≤ xN := by
      dsimp only [xN]
      rw [Real.mul_rpow (by positivity) hN_pos.le]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hpow := Real.rpow_le_rpow (by positivity) (hxN_ge_2β.trans hM_ge_xN)
      (by positivity : 0 ≤ (d : ℝ) / 2)
    rwa [← Real.rpow_mul (by positivity),
      show (2 / (d : ℝ)) * ((d : ℝ) / 2) = 1 by field_simp [hd_pos.ne'],
      Real.rpow_one] at hpow
  have hterm_lb : ∀ r : ℕ,
      (1 / (2 * (N : ℝ))) ≤
        (1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) -
          pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r) := by
    intro r
    have hsum_ge_N : (N : ℝ) ≤
        ∑ j : Fin N, ∑ l : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) := by
      have hinner_ge : ∀ j : Fin N, (1 : ℝ) ≤
          ∑ l : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) := by
        intro j
        calc (1 : ℝ)
            = ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x j : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) := by
              rw [inner_self_spherePt, one_pow]
          _ ≤ ∑ l : Fin N,
                ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                  (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) := by
              refine Finset.single_le_sum
                (f := fun l : Fin N ↦
                  ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                    (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)))
                (fun l _ ↦ ?_) (Finset.mem_univ j)
              rw [pow_mul]
              exact pow_nonneg (sq_nonneg _) _
      calc (N : ℝ) = ∑ _j : Fin N, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) :=
          Finset.sum_le_sum fun j _ ↦ hinner_ge j
    have hemp_ge : 1 / (N : ℝ) ≤
        (1 / (N : ℝ) ^ 2) *
          ∑ j : Fin N, ∑ l : Fin N,
            ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
              (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) := by
      calc 1 / (N : ℝ) = (1 / (N : ℝ) ^ 2) * (N : ℝ) := by field_simp [hN_pos.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge_N (by positivity)
    have hp_lt : pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r) ≤
        1 / (2 * (N : ℝ)) := by
      have h1 := (pochhammer_half_div_lt (by omega : 1 ≤ d) (by omega : 1 ≤ M + r)).le
      have hMr_ge : (M : ℝ) ^ ((d : ℝ) / 2) ≤ ((M + r : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow hM_pos.le (by exact_mod_cast Nat.le_add_right M r) (by positivity)
      calc pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)
          ≤ β * (1 / ((M + r : ℕ) : ℝ) ^ ((d : ℝ) / 2)) := h1
        _ ≤ β * (1 / (M : ℝ) ^ ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (Real.rpow_pos_of_pos hM_pos _) hMr_ge) hβ_pos.le
        _ ≤ β * (1 / (2 * β * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le (by positivity) hMd2) hβ_pos.le
        _ = 1 / (2 * (N : ℝ)) := by field_simp [hβ_pos.ne', hN_pos.ne']
    have hhalf : 1 / (N : ℝ) - 1 / (2 * (N : ℝ)) = 1 / (2 * (N : ℝ)) := by
      field_simp [hN_pos.ne']; ring
    linarith
  have htail_ge := sphericalCapDiscrepancy_sq_ge_even_tail hd hN1 hM1 x
  have hsum_even : Summable (fun r : ℕ ↦ binomCoeff 1 (2 * (M + r))) :=
    (summable_binomCoeff zero_lt_one (by norm_num)).comp_injective fun _ _ hab ↦
      Nat.add_left_cancel (Nat.mul_left_cancel two_pos hab)
  have hsum_rhs : Summable (fun r : ℕ ↦
      binomCoeff 1 (2 * (M + r)) *
        ((1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) -
          pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r))) := by
    refine Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
        (le_trans (by positivity) (hterm_lb r)))
      (fun r ↦ ?_) hsum_even
    refine mul_le_of_le_one_right (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le ?_
    have hp_nn : 0 ≤ pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r) :=
      div_nonneg (pochhammer_pos (by norm_num) _).le (pochhammer_pos (by positivity) _).le
    have hsum_le : ∑ j : Fin N, ∑ l : Fin N,
        ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
          (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r)) ≤ (N : ℝ) ^ 2 := by
      calc ∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))
          ≤ ∑ _j : Fin N, ∑ _l : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            exact (le_abs_self _).trans (by
              rw [abs_pow]
              exact pow_le_one₀ (abs_nonneg _)
                (abs_le.mpr (inner_mem_Icc_of_spherePt (x j) (x l))))
        _ = (N : ℝ) ^ 2 := by simp [sq]
    have h1 : (1 / (N : ℝ) ^ 2) *
        (∑ j : Fin N, ∑ l : Fin N,
          ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
            (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) ≤ 1 := by
      calc _ ≤ (1 / (N : ℝ) ^ 2) * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 := one_div_mul_cancel (pow_ne_zero 2 hN_pos.ne')
    linarith
  have hser_lb : (1 / (2 * (N : ℝ))) * (∑' r : ℕ, binomCoeff 1 (2 * (M + r))) ≤
      ∑' r : ℕ, binomCoeff 1 (2 * (M + r)) *
        ((1 / (N : ℝ) ^ 2) *
            (∑ j : Fin N, ∑ l : Fin N,
              ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) -
          pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun r ↦ ?_) (hsum_even.mul_left _) hsum_rhs
    rw [mul_comm (1 / (2 * (N : ℝ)))]
    exact mul_le_mul_of_nonneg_left (hterm_lb r)
      (binomCoeff_pos zero_lt_one (by norm_num) (by omega)).le
  have hM_sqrt_ub : (M : ℝ) ^ ((1 : ℝ) / 2) ≤
      Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 := Real.rpow_le_rpow hM_pos.le hM_le_2xN (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2xN : (2 * xN) ^ ((1 : ℝ) / 2) =
        Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ)) := by
      dsimp only [xN]
      rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le,
        show (2 / (d : ℝ)) * (1 / 2) = 1 / (d : ℝ) by ring]
    rwa [h2xN] at h1
  have htail_coef_gt := (tsum_binomCoeff_one_two_mul_gt hM1).le
  have hcoef_lb : 1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi *
      Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ))) ≤
      ∑' r : ℕ, binomCoeff 1 (2 * (M + r)) := by
    refine le_trans ?_ htail_coef_gt
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 2 * Real.sqrt 2 * Real.sqrt Real.pi * (M : ℝ) ^ ((1 : ℝ) / 2)
        ≤ 2 * Real.sqrt 2 * Real.sqrt Real.pi *
            (Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hM_sqrt_ub (by positivity)
      _ = 2 * Real.sqrt 2 * Real.sqrt Real.pi *
            Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ)) := by ring
  have hsq_lb : c_sq * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) ≤
      (sphericalCapDiscrepancy x) ^ 2 := by
    have hrpow_N : (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ)) =
        1 / ((N : ℝ) * (N : ℝ) ^ (1 / (d : ℝ))) := by
      rw [show -(1 : ℝ) - 1 / (d : ℝ) = -(1 + 1 / (d : ℝ)) by ring,
        Real.rpow_neg hN_pos.le, Real.rpow_add hN_pos, Real.rpow_one, ← one_div]
    calc c_sq * (N : ℝ) ^ (-(1 : ℝ) - 1 / (d : ℝ))
        = Real.sqrt 2 * stolarskyConst d *
            ((1 / (2 * (N : ℝ))) *
              (1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi *
                Real.sqrt (2 * Λ) * (N : ℝ) ^ (1 / (d : ℝ))))) := by
          dsimp only [c_sq]
          rw [hrpow_N]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
          have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hsL : Real.sqrt (2 * Λ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          have hrN : (N : ℝ) ^ (1 / (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          field_simp [hs2, hpi, hsL, hN_pos.ne', hrN]
          ring
      _ ≤ Real.sqrt 2 * stolarskyConst d *
            ((1 / (2 * (N : ℝ))) * ∑' r : ℕ, binomCoeff 1 (2 * (M + r))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcoef_lb (by positivity))
            (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
      _ ≤ Real.sqrt 2 * stolarskyConst d *
            ∑' r : ℕ, binomCoeff 1 (2 * (M + r)) *
              ((1 / (N : ℝ) ^ 2) *
                  (∑ j : Fin N, ∑ l : Fin N,
                    ⟪(x j : EuclideanSpace ℝ (Fin (d + 1))),
                      (x l : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ (2 * (M + r))) -
                pochhammer (1 / 2) (M + r) / pochhammer (((d : ℝ) + 1) / 2) (M + r)) :=
          mul_le_mul_of_nonneg_left hser_lb
            (mul_nonneg (Real.sqrt_nonneg 2) (stolarskyConst_pos (by omega)).le)
      _ ≤ (sphericalCapDiscrepancy x) ^ 2 := htail_ge
  have hsqrt_le := Real.sqrt_le_sqrt hsq_lb
  rw [Real.sqrt_sq (sphericalCapDiscrepancy_nonneg x),
    Real.sqrt_mul hc_sq_pos.le, Real.sqrt_eq_rpow ((N : ℝ) ^ _),
    ← Real.rpow_mul hN_pos.le,
    show (-(1 : ℝ) - 1 / (d : ℝ)) * (1 / 2) = -(1 / 2 : ℝ) - 1 / (2 * (d : ℝ)) by ring] at hsqrt_le
  exact hsqrt_le

end Papers.arxiv_2502_15984
