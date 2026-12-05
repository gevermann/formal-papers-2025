/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Melbourne, Michael Roysdon, Colin
   Tang, Tomasz Tkocz, "From simplex slicing to sharp reverse Hölder inequalities",
   arXiv:2505.00944v2, https://arxiv.org/abs/2505.00944v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Papers.arxiv_2505_00944.SimplexDensity
import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Regular Simplex Central Slicing Volume Formula

This module formalizes the geometric simplex-slicing identity (`\eqref{eq:vol-formula}`) from
Melbourne–Roysdon–Tang–Tkocz (`arXiv:2505.00944`, Section 1.1, lines 146–147, and Appendix,
lines 873–884):

- For every `n ≥ 1` and every unit vector `a ∈ ℝ^{n+1}` satisfying `∑_{j=0}^n a_j = 0`,
  `(μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal =
    Real.sqrt (n + 1) / (n - 1).factorial * expLinearCombPDF a 0`,
  proved via the Appendix Fubini + orthogonal-hyperplane + scaling derivation.

## Main declarations

- `simplex_central_slice_volume`: the central hyperplane slicing volume formula
  (`\eqref{eq:vol-formula}`).

## Source correspondence

- `simplex-slicing.tex`, Section 1.1 (`\eqref{eq:vol-formula}`,
  lines 146–147) and Appendix (`Proof of \eqref{eq:vol-formula}`, lines 873–884).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti.Probability ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace Pointwise

namespace Papers.arxiv_2505_00944

private lemma map_toLp_pi_volume_eq (m : ℕ) :
    (volume : Measure (Fin m → ℝ)).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (PiLp.volume_preserving_toLp (Fin m)).map_eq

/-- If two real functions are equal `volume`-almost everywhere and both are continuous at `0`,
then they agree at `0`. -/
private lemma eq_at_zero_of_ae_eq_of_continuousAt {f g : ℝ → ℝ} (hae : f =ᵐ[volume] g)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) :
    f 0 = g 0 := by
  by_contra hne
  have hpos : 0 < |f 0 - g 0| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hcont : ContinuousAt (fun x ↦ f x - g x) 0 := hf.sub hg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (|f 0 - g 0| / 2) hpos
  have hsub : Metric.ball (0 : ℝ) δ ⊆ {x : ℝ | f x ≠ g x} := by
    intro x hx heq
    have hd := hδ hx
    rw [Real.dist_eq, heq, sub_self, zero_sub, abs_neg] at hd
    linarith
  have hball_zero : volume (Metric.ball (0 : ℝ) δ) = 0 :=
    measure_mono_null hsub (ae_iff.mp hae)
  rw [Real.volume_ball] at hball_zero
  have h2δ : 0 < 2 * δ := by linarith
  exact (ENNReal.ofReal_pos.mpr h2δ).ne' hball_zero

/-- Standard exponential product density on `[0, ∞)^{n+1} ⊂ EuclideanSpace ℝ (Fin (n + 1))`. -/
private def orthantWeight (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if ∀ j : Fin (n + 1), 0 ≤ x j then Real.exp (-∑ j, x j) else 0

private lemma orthantWeight_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ orthantWeight n x := by
  unfold orthantWeight
  split_ifs <;> positivity

private lemma continuous_coordSum (n : ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∑ j : Fin (n + 1), x j) := by
  fun_prop

private lemma measurable_orthantWeight (n : ℕ) : Measurable (orthantWeight n) := by
  have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, 0 ≤ x j} := by
    have heq : {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ j, 0 ≤ x j} =
        ⋂ j : Fin (n + 1), {x | 0 ≤ x j} := by ext x; simp
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      (isClosed_le continuous_const (EuclideanSpace.proj j).continuous).measurableSet
  exact Measurable.ite hset
    (Real.continuous_exp.comp (continuous_coordSum n).neg).measurable measurable_const

private lemma expLinearCombMeasure_eq_map_inner {n : ℕ}
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    expLinearCombMeasure a =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).withDensity
        fun x ↦ ENNReal.ofReal (orthantWeight n x)).map (fun x ↦ ⟪a, x⟫) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let P_pi := Measure.pi fun _ : Fin (n + 1) ↦ expMeasure (1 : ℝ)
  have hinner_a_meas : Measurable (fun x : E ↦ ⟪a, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hP_to_E : P_pi.map (WithLp.toLp 2) =
      (volume : Measure E).withDensity fun x : E ↦ ENNReal.ofReal (orthantWeight n x) := by
    have hP_dens : P_pi = (volume : Measure (Fin (n + 1) → ℝ)).withDensity
        (fun y : Fin (n + 1) → ℝ ↦ ∏ j : Fin (n + 1), exponentialPDF 1 (y j)) := by
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
        ← lintegral_indicator (MeasurableSet.univ_pi hs)]
      have hind_prod : (Set.pi univ s).indicator
          (fun y : Fin (n + 1) → ℝ ↦ ∏ j : Fin (n + 1), exponentialPDF 1 (y j)) =
          fun y : Fin (n + 1) → ℝ ↦
            ∏ j : Fin (n + 1), (s j).indicator (exponentialPDF 1) (y j) := by
        ext y
        by_cases hy : y ∈ Set.pi univ s
        · rw [indicator_of_mem hy]
          exact (Finset.prod_congr rfl fun j _ ↦
            indicator_of_mem (hy j (mem_univ j)) (exponentialPDF 1)).symm
        · rw [indicator_of_notMem hy]
          simp only [mem_univ_pi, not_forall] at hy
          obtain ⟨j₀, hj₀⟩ := hy
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀ _)
      rw [hind_prod]
      have hvol_pi : (volume : Measure (Fin (n + 1) → ℝ)) = Measure.pi fun _ ↦ volume := rfl
      rw [hvol_pi, TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin (n + 1) ↦ volume)
        (f := fun (j : Fin (n + 1)) (t : ℝ) ↦ (s j).indicator (exponentialPDF 1) t)
        (fun j ↦ (measurable_exponentialPDFReal 1).ennreal_ofReal.indicator (hs j))]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [lintegral_indicator (hs j), ← withDensity_apply _ (hs j), ← expMeasure_eq_withDensity]
    let eLp : (Fin (n + 1) → ℝ) ≃ᵐ E := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    have heLp_coe : (eLp : (Fin (n + 1) → ℝ) → E) = WithLp.toLp 2 :=
      MeasurableEquiv.coe_toLp 2 (Fin (n + 1) → ℝ)
    rw [← heLp_coe, hP_dens, MeasurableEquiv.map_withDensity eLp,
      heLp_coe, map_toLp_pi_volume_eq (n + 1)]
    refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
    have hsymm : ∀ j : Fin (n + 1), (eLp.symm x) j = x j := fun _ ↦ rfl
    simp_rw [hsymm, exponentialPDF_eq, one_mul]
    unfold orthantWeight
    by_cases hall : ∀ j : Fin (n + 1), 0 ≤ x j
    · rw [ite_eq_left hall]
      have hprod : (∏ j : Fin (n + 1),
          ENNReal.ofReal (if 0 ≤ x j then Real.exp (-x j) else 0)) =
          ∏ j : Fin (n + 1), ENNReal.ofReal (Real.exp (-x j)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [ite_eq_left (hall j)]
      rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _),
        ← Real.exp_sum, Finset.sum_neg_distrib]
    · rw [ite_eq_right hall]
      simp only [not_forall, not_le] at hall
      obtain ⟨j₀, hj₀⟩ := hall
      rw [ENNReal.ofReal_zero]
      exact Finset.prod_eq_zero (Finset.mem_univ j₀)
        (by rw [ite_eq_right (not_le.mpr hj₀), ENNReal.ofReal_zero])
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → E) :=
    (MeasurableEquiv.coe_toLp 2 (Fin (n + 1) → ℝ)) ▸
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurable
  rw [expLinearCombMeasure_def, ← hP_to_E, Measure.map_map hinner_a_meas hmeas_toLp]
  congr 1; ext y
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma integrable_orthantWeight (n : ℕ) (a : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (orthantWeight n) (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hinner_a_meas : Measurable (fun x : E ↦ ⟪a, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have _ : IsProbabilityMeasure
      (((volume : Measure E).withDensity
        fun x ↦ ENNReal.ofReal (orthantWeight n x)).map (fun x ↦ ⟪a, x⟫)) :=
    expLinearCombMeasure_eq_map_inner a ▸ isProbabilityMeasure_expLinearCombMeasure a
  have _ : IsProbabilityMeasure
      ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (orthantWeight n x)) :=
    (Measure.isProbabilityMeasure_map_iff hinner_a_meas.aemeasurable).mp inferInstance
  exact integrable_of_eq_withDensity rfl (measurable_orthantWeight n).aemeasurable
    (.of_forall orthantWeight_nonneg)

/-- Orthogonal-slice density representation of `expLinearCombMeasure a` along a unit vector `a`. -/
private lemma expLinearCombMeasure_eq_withDensity_slice {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) :
    expLinearCombMeasure a =
      volume.withDensity fun z ↦
        ENNReal.ofReal
          (∫ y : (ℝ ∙ a)ᗮ, orthantWeight n ((y : EuclideanSpace ℝ (Fin (n + 1))) + z • a)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let K : Submodule ℝ E := (ℝ ∙ a)ᗮ
  have hinner_a_meas : Measurable (fun x : E ↦ ⟪a, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hw_meas : Measurable (orthantWeight n) := measurable_orthantWeight n
  have hw_int : Integrable (orthantWeight n) (volume : Measure E) := integrable_orthantWeight n a
  have hmp_a : MeasurePreserving (TauCeti.orthogonalLineEquiv a ha_norm)
      (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv a ha_norm
  rw [expLinearCombMeasure_eq_map_inner a]
  ext s hs
  have hs_pre : MeasurableSet ((fun x : E ↦ ⟪a, x⟫) ⁻¹' s) := hs.preimage hinner_a_meas
  rw [Measure.map_apply hinner_a_meas hs, withDensity_apply _ hs_pre,
    withDensity_apply _ hs, ← lintegral_indicator hs_pre, ← lintegral_indicator hs]
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line a ha_norm
    (hw_meas.ennreal_ofReal.indicator hs_pre).aemeasurable]
  have hswap : (∫⁻ y : K, ∫⁻ z : ℝ,
      ((fun x : E ↦ ⟪a, x⟫) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (orthantWeight n x))
        ((y : E) + z • a)) =
      ∫⁻ z : ℝ, ∫⁻ y : K,
        s.indicator (fun z' ↦ ENNReal.ofReal (orthantWeight n ((y : E) + z' • a))) z := by
    have hcongr1 : (∫⁻ y : K, ∫⁻ z : ℝ,
        ((fun x : E ↦ ⟪a, x⟫) ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (orthantWeight n x))
          ((y : E) + z • a)) =
        ∫⁻ y : K, ∫⁻ z : ℝ,
          s.indicator (fun z' ↦ ENNReal.ofReal (orthantWeight n ((y : E) + z' • a))) z := by
      refine lintegral_congr fun y ↦ lintegral_congr fun z ↦ ?_
      have hmem_iff : (y : E) + z • a ∈ (fun x : E ↦ ⟪a, x⟫) ⁻¹' s ↔ z ∈ s := by
        simp [TauCeti.inner_add_smul a ha_norm]
      by_cases hzs : z ∈ s <;> simp [hzs, hmem_iff]
    have hmeas_prod : Measurable (Function.uncurry fun (y : K) (z : ℝ) ↦
        s.indicator (fun z' ↦ ENNReal.ofReal (orthantWeight n ((y : E) + z' • a))) z) := by
      have h1 : Measurable fun p : K × ℝ ↦ ENNReal.ofReal (orthantWeight n ((p.1 : E) + p.2 • a)) :=
        hw_meas.ennreal_ofReal.comp
          (continuous_subtype_val.comp continuous_fst |>.add
            (continuous_snd.smul continuous_const)).measurable
      exact Measurable.ite (measurable_snd hs) h1 measurable_const
    rw [hcongr1, lintegral_lintegral_swap hmeas_prod.aemeasurable]
  rw [hswap]
  have hw_prod_int : Integrable (fun p : K × ℝ ↦ orthantWeight n ((p.1 : E) + p.2 • a))
      ((volume : Measure K).prod volume) := by
    have hcomp := hmp_a.integrable_comp_of_integrable hw_int
    refine hcomp.congr (.of_forall ?_)
    rintro ⟨y, z⟩
    simp [TauCeti.orthogonalLineEquiv_apply]
  have hae_z_int : ∀ᵐ z : ℝ ∂volume,
      Integrable (fun y : K ↦ orthantWeight n ((y : E) + z • a)) volume :=
    hw_prod_int.prod_left_ae
  refine lintegral_congr_ae (hae_z_int.mono fun z hz_int ↦ ?_)
  by_cases hzs : z ∈ s
  · simp only [hzs, indicator_of_mem]
    exact (ofReal_integral_eq_lintegral_ofReal hz_int
      (.of_forall fun _ ↦ orthantWeight_nonneg _)).symm
  · simp [hzs]

/-- Continuity at `0` of the hyperplane-slice integral
`z ↦ ∫ y : (ℝ ∙ a)ᗮ, orthantWeight n (y + z • a)`, assuming `y ↦ orthantWeight n y` is integrable on
`(ℝ ∙ a)ᗮ` and `∑ a_j = 0`. -/
private lemma continuousAt_zero_slice_integral {n : ℕ}
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (ha_sum : ∑ j, a j = 0)
    (hw_K0_int : Integrable (fun y : (ℝ ∙ a)ᗮ ↦
      orthantWeight n (y : EuclideanSpace ℝ (Fin (n + 1)))) volume) :
    ContinuousAt
      (fun z : ℝ ↦ ∫ y : (ℝ ∙ a)ᗮ,
        orthantWeight n ((y : EuclideanSpace ℝ (Fin (n + 1))) + z • a)) 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let K : Submodule ℝ E := (ℝ ∙ a)ᗮ
  have hw_meas : Measurable (orthantWeight n) := measurable_orthantWeight n
  let ones : E := WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  have hones_apply : ∀ j : Fin (n + 1), ones j = 1 := fun _ ↦ rfl
  have hones_mem_K : ones ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, dotProduct, ha_sum]
  let onesK : K := ⟨ones, hones_mem_K⟩
  have hcoord_add_za : ∀ (y : K) (z : ℝ) (j : Fin (n + 1)),
      ((y : E) + z • a) j = (y : E) j + z * a j := fun _ _ _ ↦ rfl
  have hcoord_add_ones : ∀ (y : K) (j : Fin (n + 1)),
      (((y + onesK : K) : E)) j = (y : E) j + 1 := fun _ _ ↦ rfl
  have hsum_add_za : ∀ (y : K) (z : ℝ),
      ∑ j : Fin (n + 1), ((y : E) + z • a) j = ∑ j : Fin (n + 1), (y : E) j := by
    intro y z
    simp_rw [hcoord_add_za, Finset.sum_add_distrib, ← Finset.mul_sum, ha_sum, mul_zero, add_zero]
  have hsum_add_ones : ∀ y : K,
      ∑ j : Fin (n + 1), (((y + onesK : K) : E)) j =
        (∑ j : Fin (n + 1), (y : E) j) + (n + 1 : ℝ) := by
    intro y
    simp_rw [hcoord_add_ones, Finset.sum_add_distrib]
    simp
  let boundK : K → ℝ := fun y ↦ Real.exp (n + 1) * orthantWeight n (((y + onesK : K) : E))
  have hboundK_int : Integrable boundK volume := by
    have hshift : Integrable (fun y : K ↦ orthantWeight n (((y + onesK : K) : E))) volume := by
      simpa [Function.comp_def] using
        (measurePreserving_add_right (volume : Measure K) onesK).integrable_comp_of_integrable
          hw_K0_int
    exact hshift.const_mul (Real.exp (n + 1))
  have hdom_ball : ∀ z ∈ Metric.ball (0 : ℝ) 1, ∀ y : K,
      ‖orthantWeight n ((y : E) + z • a)‖ ≤ boundK y := by
    intro z hz y
    have hz_abs : |z| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hz
      exact hz.le
    rw [Real.norm_of_nonneg (orthantWeight_nonneg _)]
    dsimp only [boundK]
    unfold orthantWeight
    by_cases hyz : ∀ j : Fin (n + 1), 0 ≤ ((y : E) + z • a) j
    · rw [ite_eq_left hyz]
      have hy1 : ∀ j : Fin (n + 1), 0 ≤ (((y + onesK : K) : E)) j := fun j ↦ by
        have hj_za := hyz j
        rw [hcoord_add_za] at hj_za
        have haj_le : |a j| ≤ 1 := by
          have hsq : |a j| ^ 2 ≤ ‖a‖ ^ 2 := by
            rw [sq_abs, EuclideanSpace.norm_sq_eq]
            refine le_trans ?_ (Finset.single_le_sum
              (fun i _ ↦ sq_nonneg ‖a i‖) (Finset.mem_univ j))
            simp [Real.norm_eq_abs, sq_abs]
          rw [ha_norm, one_pow] at hsq
          nlinarith [abs_nonneg (a j)]
        have hza_le : z * a j ≤ 1 := by
          calc z * a j ≤ |z * a j| := le_abs_self _
            _ = |z| * |a j| := abs_mul z (a j)
            _ ≤ 1 * 1 := mul_le_mul hz_abs haj_le (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        rw [hcoord_add_ones]
        linarith
      rw [ite_eq_left hy1, hsum_add_za, hsum_add_ones]
      have hexp_eq : Real.exp ((n : ℝ) + 1) *
          Real.exp (-((∑ j : Fin (n + 1), (y : E) j) + ((n : ℝ) + 1))) =
          Real.exp (-∑ j : Fin (n + 1), (y : E) j) := by
        rw [← Real.exp_add]
        congr 1
        ring
      exact hexp_eq.ge
    · rw [ite_eq_right hyz]
      exact mul_nonneg (Real.exp_nonneg _) (by split_ifs <;> positivity)
  have hae_nonzero_coord : ∀ᵐ y : K ∂volume, ∀ j : Fin (n + 1), (y : E) j ≠ 0 := by
    rw [ae_all_iff]
    intro j
    let L_j : K →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj j : E →L[ℝ] ℝ).toLinearMap.comp K.subtype
    have hset_eq : {y : K | (y : E) j = 0} = (LinearMap.ker L_j : Set K) := by
      ext y; rfl
    have hker_ne_top : LinearMap.ker L_j ≠ ⊤ := by
      intro htop
      have hmem : onesK ∈ LinearMap.ker L_j := htop ▸ Submodule.mem_top
      have h1 : (onesK : E) j = 0 := hmem
      have h2 : (onesK : E) j = 1 := hones_apply j
      linarith
    rw [ae_iff]
    change volume {y : K | ¬ (y : E) j ≠ 0} = 0
    simp only [not_not]
    rw [hset_eq]
    exact Measure.addHaar_submodule volume (LinearMap.ker L_j) hker_ne_top
  have hae_cont0 : ∀ᵐ y : K ∂volume,
      ContinuousAt (fun z : ℝ ↦ orthantWeight n ((y : E) + z • a)) 0 := by
    filter_upwards [hae_nonzero_coord] with y hy
    by_cases hpos_all : ∀ j : Fin (n + 1), 0 < (y : E) j
    · have hev : (fun _ : ℝ ↦ Real.exp (-∑ j, (y : E) j)) =ᶠ[𝓝 0]
          (fun z : ℝ ↦ orthantWeight n ((y : E) + z • a)) := by
        have hall_ev : ∀ j : Fin (n + 1), ∀ᶠ z : ℝ in 𝓝 (0 : ℝ), 0 ≤ ((y : E) + z • a) j := by
          intro j
          have hc : ContinuousAt (fun z : ℝ ↦ (y : E) j + z * a j) 0 :=
            continuousAt_const.add (continuousAt_id.mul continuousAt_const)
          have h0 : 0 < (y : E) j + (0 : ℝ) * a j := by simpa using hpos_all j
          exact (hc.eventually (lt_mem_nhds h0)).mono fun z hz ↦ by
            rw [hcoord_add_za]
            exact hz.le
        filter_upwards [Filter.eventually_all.mpr hall_ev] with z hz
        change Real.exp (-∑ j, (y : E) j) = orthantWeight n ((y : E) + z • a)
        unfold orthantWeight
        rw [ite_eq_left hz, hsum_add_za]
      exact continuousAt_const.congr hev
    · simp only [not_forall, not_lt] at hpos_all
      obtain ⟨j₀, hj₀_le⟩ := hpos_all
      have hj₀_lt : (y : E) j₀ < 0 := lt_of_le_of_ne hj₀_le (hy j₀)
      have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 0]
          (fun z : ℝ ↦ orthantWeight n ((y : E) + z • a)) := by
        have hc : ContinuousAt (fun z : ℝ ↦ (y : E) j₀ + z * a j₀) 0 :=
          continuousAt_const.add (continuousAt_id.mul continuousAt_const)
        have h0 : (y : E) j₀ + (0 : ℝ) * a j₀ < 0 := by simpa using hj₀_lt
        filter_upwards [hc.eventually (gt_mem_nhds h0)] with z hz
        unfold orthantWeight
        have hnot : ¬ ∀ j : Fin (n + 1), 0 ≤ ((y : E) + z • a) j := by
          intro hall
          have hj := hall j₀
          rw [hcoord_add_za] at hj
          linarith
        exact (ite_eq_right hnot).symm
      exact continuousAt_const.congr hev
  rw [ContinuousAt]
  refine tendsto_integral_filter_of_dominated_convergence boundK
    (Eventually.of_forall fun z ↦
      (hw_meas.comp (continuous_subtype_val.add continuous_const).measurable).aestronglyMeasurable)
    ?_ hboundK_int (hae_cont0.mono fun y hy ↦ hy.tendsto)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
  exact Eventually.of_forall fun y ↦ hdom_ball z hz y

/-- The Appendix proof of `\eqref{eq:vol-formula}` (`simplex-slicing.tex`, lines 146–147 and
873–884): for every `n ≥ 1` and every unit vector `a ∈ ℝ^{n+1}` with `∑_{j=0}^n a_j = 0`,
`(μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal =
  (Real.sqrt (n + 1) / (n - 1).factorial) * expLinearCombPDF a 0`. -/
theorem simplex_central_slice_volume {n : ℕ} (hn : 1 ≤ n)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha_norm : ‖a‖ = 1) (ha_sum : ∑ j, a j = 0) :
    (μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal =
      Real.sqrt (n + 1) / (n - 1).factorial * expLinearCombPDF a 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have ha_ne : a ≠ 0 := by intro h0; rw [h0, norm_zero] at ha_norm; norm_num at ha_norm
  have hfinE : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
  have _ : Fact (Module.finrank ℝ E = n + 1) := ⟨hfinE⟩
  have hw_meas : Measurable (orthantWeight n) := measurable_orthantWeight n
  let K : Submodule ℝ E := (ℝ ∙ a)ᗮ
  have hfinK : Module.finrank ℝ K = n :=
    Submodule.finrank_orthogonal_span_singleton (n := n) ha_ne
  let q : ℝ → ℝ := fun z ↦ ∫ y : K, orthantWeight n ((y : E) + z • a)
  have hq_nn : ∀ z, 0 ≤ q z := fun z ↦ integral_nonneg fun _ ↦ orthantWeight_nonneg _
  have hq_law : expLinearCombMeasure a = volume.withDensity fun z ↦ ENNReal.ofReal (q z) :=
    expLinearCombMeasure_eq_withDensity_slice ha_norm
  -- Construct the unit vector `u ∈ K` proportional to `ones = (1, ..., 1)` and slice `K` along `u`
  let ones : E := WithLp.toLp 2 (fun _ : Fin (n + 1) ↦ (1 : ℝ))
  have hones_norm_sq : ‖ones‖ ^ 2 = (n + 1 : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [ones]
  have hn1_pos : (0 : ℝ) < n + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr hn1_pos
  have hones_mem_K : ones ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, dotProduct, ha_sum]
  let uE : E := (Real.sqrt (n + 1))⁻¹ • ones
  have huE_norm : ‖uE‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
    have hnorm_ones : ‖ones‖ = Real.sqrt (n + 1) := by
      rw [← Real.sqrt_sq (norm_nonneg ones), hones_norm_sq]
    rw [hnorm_ones, inv_mul_cancel₀ hsqrt_pos.ne']
  have huE_mem_K : uE ∈ K := K.smul_mem _ hones_mem_K
  let u : K := ⟨uE, huE_mem_K⟩
  have hu_norm : ‖u‖ = 1 := by simpa [u] using huE_norm
  have hinner_u_eq : ∀ y : K, ⟪u, y⟫ = (Real.sqrt (n + 1))⁻¹ * ∑ j : Fin (n + 1), (y : E) j := by
    intro y
    change ⟪uE, (y : E)⟫ = _
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, dotProduct]
  have hsum_K : ∀ y : K, ∑ j : Fin (n + 1), (y : E) j = Real.sqrt (n + 1) * ⟪u, y⟫ := by
    intro y
    rw [hinner_u_eq y, ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  let W : Submodule ℝ K := (ℝ ∙ u)ᗮ
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have _ : Fact (Module.finrank ℝ K = n - 1 + 1) := ⟨by rw [hfinK]; omega⟩
  have hfinW : Module.finrank ℝ W = n - 1 :=
    Submodule.finrank_orthogonal_span_singleton (n := n - 1) hu_ne
  let t₀ : ℝ := (Real.sqrt (n + 1))⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hsqrt_pos
  let S₁ : Set W := {v : W | ∀ j : Fin (n + 1), 0 ≤ ((v : K) : E) j + t₀ * uE j}
  have hS₁_vol_eq : volume S₁ = μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a) := by
    let ΔK : Set K := (Subtype.val : K → E) ⁻¹' regularSimplex n
    have hΔ_closed : IsClosed (regularSimplex n) := by
      have heq : regularSimplex n =
          {x : E | ∑ j, x j = 1} ∩ ⋂ j : Fin (n + 1), {x : E | 0 ≤ x j} := by
        rw [regularSimplex_def]
        ext x
        simp only [mem_inter_iff, mem_iInter]
        rfl
      rw [heq]
      exact (isClosed_eq (continuous_coordSum n) continuous_const).inter
        (isClosed_iInter fun j ↦ isClosed_le continuous_const (EuclideanSpace.proj j).continuous)
    have hΔK_meas : MeasurableSet ΔK :=
      (hΔ_closed.preimage continuous_subtype_val).measurableSet
    have hS₁_eq_sec : S₁ = {v : W | (v : K) + t₀ • u ∈ ΔK} := by
      ext v
      change (∀ j : Fin (n + 1), 0 ≤ ((v : K) : E) j + t₀ * uE j) ↔
        ((∑ j : Fin (n + 1), (((v : K) + t₀ • u : K) : E) j = 1) ∧
          ∀ j : Fin (n + 1), 0 ≤ (((v : K) + t₀ • u : K) : E) j)
      have hsum_t₀ : ∑ j : Fin (n + 1), (((v : K) + t₀ • u : K) : E) j = 1 := by
        rw [hsum_K ((v : K) + t₀ • u), TauCeti.inner_add_smul u hu_norm,
          mul_inv_cancel₀ hsqrt_pos.ne']
      exact ⟨fun h ↦ ⟨hsum_t₀, h⟩, fun h ↦ h.2⟩
    have hsec_haus := Convex.volume_hyperplaneSection_eq_euclideanHausdorffMeasure hu_norm t₀
      hΔK_meas
    rw [hS₁_eq_sec, hsec_haus, hfinK]
    have hΔK_sub : ΔK ∩ {y : K | ⟪y, u⟫ = t₀} = ΔK := by
      ext y
      rw [mem_inter_iff, and_iff_left_iff_imp]
      intro hy
      change ⟪y, u⟫ = t₀
      rw [real_inner_comm]
      have hsy : ∑ j : Fin (n + 1), (y : E) j = 1 := hy.1
      rw [hinner_u_eq y, hsy, mul_one]
    rw [hΔK_sub]
    have hrange_K : Set.range (Subtype.val : K → E) = centralHyperplane n a := by
      ext x
      rw [Subtype.range_coe_subtype]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right
    rw [← hrange_K]
    exact isometry_subtype_coe.euclideanHausdorffMeasure_preimage (regularSimplex n)
  have hS₁_lt_top : volume S₁ < ∞ := by
    have hS₁_bdd : Bornology.IsBounded S₁ := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (n + 1) + 1, ?_⟩
      intro v hv
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoord_nn : ∀ j : Fin (n + 1), 0 ≤ (((v : K) + t₀ • u : K) : E) j := hv
      have hsum1 : ∑ j : Fin (n + 1), (((v : K) + t₀ • u : K) : E) j = 1 := by
        rw [hsum_K ((v : K) + t₀ • u), TauCeti.inner_add_smul u hu_norm,
          mul_inv_cancel₀ hsqrt_pos.ne']
      have hle1 : ∀ j : Fin (n + 1), (((v : K) + t₀ • u : K) : E) j ≤ 1 := fun j ↦ by
        rw [← hsum1]
        exact Finset.single_le_sum (fun i _ ↦ hcoord_nn i) (Finset.mem_univ j)
      have hnorm_sum : ‖((v : K) + t₀ • u : K)‖ ≤ Real.sqrt (n + 1) := by
        change ‖(((v : K) + t₀ • u : K) : E)‖ ≤ _
        refine Real.le_sqrt_of_sq_le ?_
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin (n + 1), ‖(((v : K) + t₀ • u : K) : E) j‖ ^ 2
            ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Real.norm_of_nonneg (hcoord_nn j)]
              nlinarith [hcoord_nn j, hle1 j]
          _ = (n + 1 : ℝ) := by simp
      have htri : ‖(v : K)‖ ≤ ‖(v : K) + t₀ • u‖ + ‖t₀ • u‖ := by
        simpa using norm_sub_le ((v : K) + t₀ • u) (t₀ • u)
      have ht₀u : ‖t₀ • u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀_pos.le, hu_norm, mul_one]
        exact inv_le_one_of_one_le₀ (by rw [Real.le_sqrt zero_le_one hn1_pos.le]; norm_cast; omega)
      have hv_eq : ‖v‖ = ‖(v : K)‖ := rfl
      linarith
    exact hS₁_bdd.measure_lt_top
  -- Compute `∫⁻ y : K, ENNReal.ofReal (orthantWeight n (y : E))` explicitly via slicing along `u`
  have hlint_K0 : ∫⁻ y : K, ENNReal.ofReal (orthantWeight n (y : E)) =
      ENNReal.ofReal ((Real.sqrt (n + 1))⁻¹ * (n - 1).factorial) * volume S₁ := by
    have hg0_meas : Measurable fun y : K ↦ ENNReal.ofReal (orthantWeight n (y : E)) :=
      hw_meas.ennreal_ofReal.comp continuous_subtype_val.measurable
    rw [TauCeti.lintegral_eq_lintegral_lintegral_line u hu_norm hg0_meas.aemeasurable]
    have hmeas2 : Measurable (Function.uncurry fun (v : W) (s : ℝ) ↦
        ENNReal.ofReal (orthantWeight n (((v : K) + s • u : K) : E))) :=
      hg0_meas.comp (continuous_subtype_val.comp continuous_fst |>.add
        (continuous_snd.smul continuous_const)).measurable
    rw [lintegral_lintegral_swap hmeas2.aemeasurable]
    let S_s : ℝ → Set W := fun s ↦ {v : W | ∀ j : Fin (n + 1), 0 ≤ ((v : K) : E) j + s * uE j}
    have hslice_s : ∀ s : ℝ,
        (∫⁻ v : W, ENNReal.ofReal (orthantWeight n (((v : K) + s • u : K) : E))) =
          ENNReal.ofReal (Real.exp (-(Real.sqrt (n + 1) * s))) * volume (S_s s) := by
      intro s
      have hSs_meas : MeasurableSet (S_s s) := by
        have heq : S_s s = ⋂ j : Fin (n + 1),
            {v : W | 0 ≤ ((v : K) : E) j + s * uE j} := by ext v; simp [S_s]
        rw [heq]
        exact MeasurableSet.iInter fun j ↦
          (isClosed_le continuous_const
            (((EuclideanSpace.proj j).continuous.comp
              (continuous_subtype_val.comp continuous_subtype_val)).add
                continuous_const)).measurableSet
      have hcongr_v : (fun v : W ↦ ENNReal.ofReal (orthantWeight n (((v : K) + s • u : K) : E))) =
          (S_s s).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-(Real.sqrt (n + 1) * s)))) := by
        ext v
        have hcoord : ∀ j : Fin (n + 1),
            (((v : K) + s • u : K) : E) j = ((v : K) : E) j + s * uE j := fun _ ↦ rfl
        have hsum_v : ∑ j : Fin (n + 1), (((v : K) : E) j + s * uE j) =
            Real.sqrt (n + 1) * s := by
          have h1 : ∑ j : Fin (n + 1), (((v : K) : E) j + s * uE j) =
              ∑ j : Fin (n + 1), (((v : K) + s • u : K) : E) j := rfl
          rw [h1, hsum_K ((v : K) + s • u), TauCeti.inner_add_smul u hu_norm]
        unfold orthantWeight
        simp_rw [hcoord]
        rw [hsum_v]
        by_cases hv : v ∈ S_s s
        · have hv' : ∀ j : Fin (n + 1), 0 ≤ ((v : K) : E) j + s * uE j := hv
          rw [indicator_of_mem hv, ite_eq_left hv']
        · have hv' : ¬ ∀ j : Fin (n + 1), 0 ≤ ((v : K) : E) j + s * uE j := hv
          rw [indicator_of_notMem hv, ite_eq_right hv', ENNReal.ofReal_zero]
      rw [hcongr_v, lintegral_indicator hSs_meas, setLIntegral_const]
    simp_rw [hslice_s]
    have hSs_neg : ∀ {s : ℝ}, s < 0 → S_s s = ∅ := fun {s} hs ↦ by
      ext v
      simp only [mem_empty_iff_false, iff_false]
      intro hv
      have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), (((v : K) : E) j + s * uE j) :=
        Finset.sum_nonneg fun j _ ↦ hv j
      have hsum_eq : ∑ j : Fin (n + 1), (((v : K) : E) j + s * uE j) = Real.sqrt (n + 1) * s := by
        have h1 : ∑ j : Fin (n + 1), (((v : K) : E) j + s * uE j) =
            ∑ j : Fin (n + 1), (((v : K) + s • u : K) : E) j := rfl
        rw [h1, hsum_K ((v : K) + s • u), TauCeti.inner_add_smul u hu_norm]
      rw [hsum_eq] at hsum_nn
      exact (mul_neg_of_pos_of_neg hsqrt_pos hs).not_ge hsum_nn
    have hSs_pos : ∀ {s : ℝ}, 0 < s → S_s s = (s * Real.sqrt (n + 1)) • S₁ := fun {s} hs ↦ by
      set r := s * Real.sqrt (n + 1)
      have hr_pos : 0 < r := mul_pos hs hsqrt_pos
      have hrt₀ : r * t₀ = s := mul_inv_cancel_right₀ hsqrt_pos.ne' s
      ext v
      rw [Set.mem_smul_set]
      constructor
      · intro hv
        refine ⟨r⁻¹ • v, fun j ↦ ?_, smul_inv_smul₀ hr_pos.ne' v⟩
        have hvj := hv j
        have hscale : (((r⁻¹ • v : W) : K) : E) j + t₀ * uE j =
            r⁻¹ * (((v : K) : E) j + s * uE j) := by
          have hc : (((r⁻¹ • v : W) : K) : E) j = r⁻¹ * ((v : K) : E) j := rfl
          rw [hc, ← hrt₀]
          field_simp [hr_pos.ne']
        rw [hscale]
        exact mul_nonneg (inv_nonneg.mpr hr_pos.le) hvj
      · rintro ⟨v₀, hv₀, rfl⟩ j
        have hv₀j := hv₀ j
        have hscale : (((r • v₀ : W) : K) : E) j + s * uE j =
            r * (((v₀ : K) : E) j + t₀ * uE j) := by
          have hc : (((r • v₀ : W) : K) : E) j = r * ((v₀ : K) : E) j := rfl
          rw [hc, ← hrt₀]
          ring
        rw [hscale]
        exact mul_nonneg hr_pos.le hv₀j
    have hae_s : (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-(Real.sqrt (n + 1) * s))) *
          volume (S_s s)) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun s ↦
          ENNReal.ofReal (Real.exp (-(Real.sqrt (n + 1) * s)) *
            (s * Real.sqrt (n + 1)) ^ (n - 1)) * volume S₁) := by
      have h0_null : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0_null] with s hs0
      rcases lt_or_gt_of_ne hs0 with hs_neg | hs_pos
      · rw [indicator_of_notMem (not_lt.mpr hs_neg.le), hSs_neg hs_neg, measure_empty, mul_zero]
      · rw [indicator_of_mem hs_pos, hSs_pos hs_pos,
          Measure.addHaar_smul_of_nonneg volume (mul_pos hs_pos hsqrt_pos).le S₁, hfinW,
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [lintegral_congr_ae hae_s, lintegral_indicator measurableSet_Ioi,
      lintegral_mul_const _ ?_]
    · congr 1
      have hint_Ioi : IntegrableOn
          (fun s : ℝ ↦ Real.exp (-(Real.sqrt (n + 1) * s)) * (s * Real.sqrt (n + 1)) ^ (n - 1))
          (Ioi 0) volume := by
        have hgam_conv : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ ((n : ℝ) - 1)) (Ioi 0) :=
          Real.GammaIntegral_convergent (Nat.cast_pos.mpr (by omega))
        have hmap_int : IntegrableOn
            (fun s : ℝ ↦ Real.exp (-(Real.sqrt (n + 1) * s)) *
              (Real.sqrt (n + 1) * s) ^ ((n : ℝ) - 1))
            (Ioi 0) := by
          have hind : Integrable
              ((Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-t) * t ^ ((n : ℝ) - 1))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hgam_conv
          have hcomp := hind.comp_mul_left' hsqrt_pos.ne'
          refine (integrable_indicator_iff measurableSet_Ioi).mp
            (hcomp.congr (.of_forall fun s ↦ ?_))
          by_cases hs : 0 < s
          · have hmul_pos : 0 < Real.sqrt (n + 1) * s := mul_pos hsqrt_pos hs
            simp [hs, hmul_pos]
          · have hmul_not : ¬ (0 < Real.sqrt (n + 1) * s) :=
              fun hm ↦ hs ((mul_pos_iff_of_pos_left hsqrt_pos).mp hm)
            simp [hs, hmul_not]
        refine hmap_int.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
        dsimp only
        have hn_cast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn, Nat.cast_one]
        rw [hn_cast, Real.rpow_natCast, mul_comm (Real.sqrt (n + 1)) s]
      have hreal_int : ∫ s in Ioi (0 : ℝ),
          Real.exp (-(Real.sqrt (n + 1) * s)) * (s * Real.sqrt (n + 1)) ^ (n - 1) =
          (Real.sqrt (n + 1))⁻¹ * (n - 1).factorial := by
        have hcongr : EqOn
            (fun s : ℝ ↦ Real.exp (-(Real.sqrt (n + 1) * s)) * (s * Real.sqrt (n + 1)) ^ (n - 1))
            (fun s : ℝ ↦ Real.sqrt (n + 1) ^ (n - 1) *
              (s ^ ((n : ℝ) - 1) * Real.exp (-(Real.sqrt (n + 1) * s))))
            (Ioi (0 : ℝ)) := by
          intro s _
          dsimp only
          have hpow : s ^ ((n : ℝ) - 1) = s ^ (n - 1 : ℕ) := by
            have hn_cast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hn, Nat.cast_one]
            rw [hn_cast, Real.rpow_natCast]
          rw [hpow, mul_pow]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
          Real.integral_rpow_mul_exp_neg_mul_Ioi (Nat.cast_pos.mpr (by omega)) hsqrt_pos]
        have hgamma : Real.Gamma (n : ℝ) = (n - 1).factorial := by
          have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
          rw [hn_eq, Real.Gamma_nat_eq_factorial]
        rw [hgamma, one_div, Real.inv_rpow hsqrt_pos.le, Real.rpow_natCast]
        have hpow_split : Real.sqrt (n + 1) ^ n =
            Real.sqrt (n + 1) ^ (n - 1) * Real.sqrt (n + 1) := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        rw [hpow_split, mul_inv]
        have hpow_ne : Real.sqrt (n + 1) ^ (n - 1) ≠ 0 := pow_ne_zero _ hsqrt_pos.ne'
        field_simp [hpow_ne, hsqrt_pos.ne']
      rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioi
        ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) ↦
          mul_nonneg (Real.exp_nonneg _) (pow_nonneg (mul_pos hs hsqrt_pos).le _)),
        hreal_int]
    · fun_prop
  have hw_K0_int : Integrable (fun y : K ↦ orthantWeight n (y : E)) volume := by
    refine ⟨(hw_meas.comp continuous_subtype_val.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (f := fun y : K ↦ orthantWeight n (y : E))
      (ae_of_all _ fun y ↦ orthantWeight_nonneg (y : E)), hlint_K0]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS₁_lt_top
  have hq0_eq : q 0 =
      (Real.sqrt (n + 1))⁻¹ * (n - 1).factorial *
        (μHE[n - 1] (regularSimplex n ∩ centralHyperplane n a)).toReal := by
    have hq0_def : q 0 = ∫ y : K, orthantWeight n (y : E) := by simp [q]
    have hofReal : ENNReal.ofReal (q 0) =
        ENNReal.ofReal ((Real.sqrt (n + 1))⁻¹ * (n - 1).factorial * (volume S₁).toReal) := by
      rw [hq0_def,
        ofReal_integral_eq_lintegral_ofReal hw_K0_int
          (.of_forall fun y ↦ orthantWeight_nonneg (y : E)),
        hlint_K0]
      conv_lhs => rw [← ENNReal.ofReal_toReal hS₁_lt_top.ne]
      rw [← ENNReal.ofReal_mul (by positivity)]
    rw [← hS₁_vol_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (hq_nn 0) (by positivity)).mp hofReal
  have hq_cont0 : ContinuousAt q 0 :=
    continuousAt_zero_slice_integral ha_norm ha_sum hw_K0_int
  have hpdf_eq_q0 : expLinearCombPDF a 0 = q 0 := by
    have hmeas_q : AEMeasurable (fun z ↦ ENNReal.ofReal (q z)) volume := by
      have hsm : StronglyMeasurable
          (Function.uncurry fun (y : K) (z : ℝ) ↦ orthantWeight n ((y : E) + z • a)) :=
        (hw_meas.comp (continuous_subtype_val.comp continuous_fst |>.add
          (continuous_snd.smul continuous_const)).measurable).stronglyMeasurable
      exact hsm.integral_prod_left.measurable.ennreal_ofReal.aemeasurable
    have hae_enn : (fun z ↦ ENNReal.ofReal (expLinearCombPDF a z)) =ᵐ[volume]
        fun z ↦ ENNReal.ofReal (q z) :=
      (withDensity_eq_iff_of_sigmaFinite
        (continuous_expLinearCombPDF a).measurable.ennreal_ofReal.aemeasurable hmeas_q).mp
        ((expLinearCombPDF_eq_withDensity ha_ne ha_sum).symm.trans hq_law)
    have hae_real : expLinearCombPDF a =ᵐ[volume] q :=
      hae_enn.mono fun z hz ↦
        (ENNReal.ofReal_eq_ofReal_iff (expLinearCombPDF_nonneg a z) (hq_nn z)).mp hz
    exact eq_at_zero_of_ae_eq_of_continuousAt hae_real
      (continuous_expLinearCombPDF a).continuousAt hq_cont0
  rw [hpdf_eq_q0, hq0_eq]
  have hfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hsqrt_pos.ne', hfac_ne]

end Papers.arxiv_2505_00944
