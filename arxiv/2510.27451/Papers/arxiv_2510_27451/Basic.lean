module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, "Bi-martingale optimal
   transport and its applications", arXiv:2510.27451, https://arxiv.org/abs/2510.27451v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import PaperLib.Probability.ConvexOrder.MultidimStrassen
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Moment Identities, Martingale Weak Tests, and Vector Radon--Nikodym Derivatives

This module formalizes the moment notation, bounded/linear-growth inner-product test
characterizations of classical martingale couplings, and finite-dimensional vector Radon--Nikodym
derivatives for Karol Bołbotowski, *"Bi-martingale optimal transport and its applications"*
(`arXiv:2510.27451v1`).

## Main declarations

* `Papers.arxiv_2510_27451.probMoment`: $p$-th absolute moment
  $m_p(\mu) = \int \|x\|^p\,\mathrm{d}\mu$.
* `Papers.arxiv_2510_27451.isMartingaleCouplingMeasure_iff_forall_bounded_inner`: bounded
  Borel test characterization (`\eqref{eq:classical_mart_cond}`) of classical martingale couplings.
* `Papers.arxiv_2510_27451.isMartingaleCouplingMeasure_iff_forall_linear_inner`: extension of
  `\eqref{eq:classical_mart_cond}` to linear-growth Borel vector fields in $L^2$.
* `Papers.arxiv_2510_27451.vecCoordSignedMeasure`,
  `Papers.arxiv_2510_27451.hasBoundedVariation_of_finiteDimensional`,
  `Papers.arxiv_2510_27451.vecRnDeriv`,
  `Papers.arxiv_2510_27451.absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq`: orthonormal-basis
  coordinates, bounded variation, and finite-dimensional vector Radon--Nikodym theorem.

## Source correspondence

* Section `\label{sec:notation}` (`\eqref{eq:classical_mart_cond}`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2510_27451

/-! ### Moments, means, and classical martingale test characterization -/

section MomentsAndMartingale

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The $p$-th absolute moment $m_p(\mu) = \int_E \|x\|^p \,\mathrm{d}\mu(x)$ of a measure $\mu$
on a real normed space $E$. -/
noncomputable def probMoment (μ : Measure E) (p : ℝ) : ℝ :=
  ∫ x : E, ‖x‖ ^ p ∂μ

/-- Definitional unfolding of `probMoment`. -/
lemma probMoment_def (μ : Measure E) (p : ℝ) :
    probMoment μ p = ∫ x : E, ‖x‖ ^ p ∂μ := by unfold probMoment; rfl

/-- Nonnegativity of `probMoment`. -/
lemma probMoment_nonneg (μ : Measure E) (p : ℝ) : 0 ≤ probMoment μ p :=
  integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p

/-- For $p = 2$, `probMoment μ 2 = ∫ x, ‖x‖ ^ 2 ∂μ`. -/
@[simp] lemma probMoment_two_eq (μ : Measure E) :
    probMoment μ 2 = ∫ x : E, ‖x‖ ^ 2 ∂μ := by
  simp [probMoment_def]

/-- Relation between the second moment `probMoment μ 2` and `measureVariance μ`. -/
lemma measureVariance_eq_probMoment_sub [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 2 μ) :
    measureVariance μ = probMoment μ 2 - ‖measureMean μ‖ ^ 2 := by
  rw [measureVariance_eq_integral_norm_sq_sub μ hμ, probMoment_two_eq]

/-- A finite measure with finite second moment has finite $p$-th moment for $0 \le p \le 2$. -/
lemma integrable_norm_rpow_of_memLp_two [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : MemLp (id : E → E) 2 μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun x : E ↦ ‖x‖ ^ p) μ := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := hμ.integrable_norm_pow two_ne_zero
  refine ((integrable_const (1 : ℝ)).add hsq).mono'
    ((continuous_norm.measurable.pow_const p).aestronglyMeasurable) (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p)]
  rcases le_total ‖x‖ 1 with hx | hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg x) hx hp0) (sq_nonneg _)
  · calc ‖x‖ ^ p ≤ ‖x‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hp2
      _ = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
      _ ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one

/-- On a Borel-compatible normed space, `MemLp id 2 μ` bounds `probMoment μ p` by
`1 + probMoment μ 2` for `0 ≤ p ≤ 2`. -/
lemma probMoment_rpow_le_one_add_two [OpensMeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (hμ : MemLp (id : E → E) 2 μ)
    {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    probMoment μ p ≤ 1 + probMoment μ 2 := by
  have hsq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := hμ.integrable_norm_pow two_ne_zero
  have hp_int := integrable_norm_rpow_of_memLp_two hμ hp0 hp2
  rw [probMoment_def, probMoment_two_eq]
  have h1 : (1 : ℝ) + ∫ x : E, ‖x‖ ^ 2 ∂μ = ∫ x : E, ((1 : ℝ) + ‖x‖ ^ 2) ∂μ := by
    rw [integral_add (integrable_const 1) hsq, integral_const, probReal_univ, one_smul]
  rw [h1]
  refine integral_mono hp_int ((integrable_const 1).add hsq) fun x ↦ ?_
  rcases le_total ‖x‖ 1 with hx | hx
  · exact le_add_of_le_of_nonneg (Real.rpow_le_one (norm_nonneg x) hx hp0) (sq_nonneg _)
  · calc ‖x‖ ^ p ≤ ‖x‖ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hp2
      _ = ‖x‖ ^ 2 := Real.rpow_two ‖x‖
      _ ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one

end MomentsAndMartingale

section MartingaleWeakTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Bounded-Borel inner-product test characterization of `IsMartingaleCouplingMeasure`. -/
theorem isMartingaleCouplingMeasure_iff_forall_bounded_inner
    {γ : Measure (E × E)} {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν) :
    IsMartingaleCouplingMeasure γ μ ν ↔
      TauCeti.IsCoupling γ μ ν ∧
        ∀ Φ : E → E, Measurable Φ → (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C) →
          ∫ p : E × E, ⟪Φ p.1, p.2 - p.1⟫ ∂γ = 0 := by
  have hμ_prob := hμ.isProbabilityMeasure
  have hν_prob := hν.isProbabilityMeasure
  constructor
  · intro hγ
    refine ⟨hγ.isCoupling, fun Φ hΦ ⟨C, hC⟩ ↦ ?_⟩
    have := hγ.isFiniteMeasure
    have h1 : Integrable (Prod.fst : E × E → E) γ := hγ.integrable_fst
    have h2 : Integrable (Prod.snd : E × E → E) γ := hγ.integrable_snd
    have hsub : Integrable (fun p : E × E ↦ p.2 - p.1) γ := h2.sub h1
    have hint : Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) γ := by
      refine (hsub.norm.const_mul (max C 0)).mono'
        ((hΦ.comp measurable_fst).aestronglyMeasurable.inner hsub.aestronglyMeasurable)
        (ae_of_all γ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (Φ p.1) (p.2 - p.1)).trans
        (mul_le_mul_of_nonneg_right ((hC p.1).trans (le_max_left C 0)) (norm_nonneg _))
    have hμκ : μ ⊗ₘ γ.condKernel = γ := hγ.isCoupling.compProd_condKernel
    have hint' : Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) (μ ⊗ₘ γ.condKernel) := by
      simpa only [hμκ] using hint
    have h2' : Integrable (Prod.snd : E × E → E) (μ ⊗ₘ γ.condKernel) := by
      simpa only [hμκ] using h2
    have hae_int : ∀ᵐ x ∂μ, Integrable (fun y : E ↦ y) (γ.condKernel x) := by
      have hcomp := (Measure.integrable_compProd_iff h2'.aestronglyMeasurable).mp h2'
      exact hcomp.1.mono fun x hx ↦ hx
    rw [← hμκ, Measure.integral_compProd hint']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hγ.ae_integral_condKernel_eq, hae_int] with x hmean hx_int
    rw [Pi.zero_apply]
    have hsub_x : Integrable (fun y : E ↦ y - x) (γ.condKernel x) :=
      hx_int.sub (integrable_const x)
    have hcomm : ∫ y : E, ⟪Φ x, y - x⟫ ∂(γ.condKernel x) =
        ⟪Φ x, ∫ y : E, (y - x) ∂(γ.condKernel x)⟫ :=
      (innerSL ℝ (Φ x)).integral_comp_comm hsub_x
    have hint_sub : ∫ y : E, (y - x) ∂(γ.condKernel x) =
        (∫ y : E, y ∂(γ.condKernel x)) - x := by
      rw [integral_sub hx_int (integrable_const x), integral_const, probReal_univ, one_smul]
    rw [hcomm, hint_sub, hmean, sub_self, inner_zero_right]
  · intro ⟨hcoup, htest⟩
    have := hcoup.isFiniteMeasure
    refine isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
      ⟨hcoup, inferInstance, hμ.integrable_id, hν.integrable_id, fun s hs ↦ ?_⟩
    have h1 : Integrable (Prod.fst : E × E → E) γ := hcoup.integrable_comp_fst hμ.integrable_id
    have h2 : Integrable (Prod.snd : E × E → E) γ := hcoup.integrable_comp_snd hν.integrable_id
    have hsub_on : IntegrableOn (fun p : E × E ↦ p.2 - p.1) (Prod.fst ⁻¹' s) γ :=
      (h2.sub h1).integrableOn
    set w : E := ∫ p in Prod.fst ⁻¹' s, (p.2 - p.1) ∂γ
    have hw_zero : w = 0 := by
      suffices ⟪w, w⟫ = 0 from inner_self_eq_zero.mp this
      have hcomm : ⟪w, w⟫ = ∫ p in Prod.fst ⁻¹' s, ⟪w, p.2 - p.1⟫ ∂γ := by
        simpa only [innerSL_apply_apply] using ((innerSL ℝ w).integral_comp_comm hsub_on).symm
      rw [hcomm, ← integral_indicator (measurable_fst hs)]
      have hind_eq : (fun p : E × E ↦ (Prod.fst ⁻¹' s).indicator (fun q ↦ ⟪w, q.2 - q.1⟫) p) =
          fun p : E × E ↦ ⟪s.indicator (fun _ ↦ w) p.1, p.2 - p.1⟫ := by
        ext p
        by_cases hp : p.1 ∈ s <;> simp [Set.mem_preimage, hp]
      rw [hind_eq]
      exact htest (s.indicator fun _ ↦ w) (measurable_const.indicator hs)
        ⟨‖w‖, fun x ↦ by
          by_cases hx : x ∈ s
          · simp [hx]
          · simp [hx]⟩
    have hfst_set : ∫ p in Prod.fst ⁻¹' s, p.1 ∂γ = ∫ x in s, x ∂μ := by
      have hmap : γ.map Prod.fst = μ := hcoup.fst_eq
      rw [← hmap, setIntegral_map hs (by rw [hmap]; exact hμ.integrable_id.aestronglyMeasurable)
        measurable_fst.aemeasurable]
    have hs_eq : ∫ p in Prod.fst ⁻¹' s, p.2 ∂γ - ∫ p in Prod.fst ⁻¹' s, p.1 ∂γ = 0 := by
      rw [← integral_sub h2.integrableOn h1.integrableOn]
      exact hw_zero
    rw [Set.prod_univ]
    exact (sub_eq_zero.mp hs_eq).trans hfst_set

/-- Linear-growth test extension of `isMartingaleCouplingMeasure_iff_forall_bounded_inner` when both
marginals have finite second moment. -/
theorem isMartingaleCouplingMeasure_iff_forall_linear_inner
    {γ : Measure (E × E)} {μ ν : Measure E}
    (hμ : HasFiniteFirstMoment μ) (hν : HasFiniteFirstMoment ν)
    (hμ2 : MemLp (id : E → E) 2 μ) (hν2 : MemLp (id : E → E) 2 ν) :
    IsMartingaleCouplingMeasure γ μ ν ↔
      TauCeti.IsCoupling γ μ ν ∧
        ∀ Φ : E → E, Measurable Φ → (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C * (1 + ‖x‖)) →
          ∫ p : E × E, ⟪Φ p.1, p.2 - p.1⟫ ∂γ = 0 := by
  have := hμ.isProbabilityMeasure
  have := hν.isProbabilityMeasure
  constructor
  · intro hγ
    refine ⟨hγ.isCoupling, fun Φ hΦ ⟨C, hC⟩ ↦ ?_⟩
    have := hγ.isFiniteMeasure
    have h1 : MemLp (Prod.fst : E × E → E) 2 γ :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable
        measurable_fst.aemeasurable).mp (by rw [← Measure.fst, hγ.fst_eq]; exact hμ2)
    have h2 : MemLp (Prod.snd : E × E → E) 2 γ :=
      (memLp_map_measure_iff continuous_id.aestronglyMeasurable
        measurable_snd.aemeasurable).mp (by rw [← Measure.snd, hγ.snd_eq]; exact hν2)
    have hsub : MemLp (fun p : E × E ↦ p.2 - p.1) 2 γ := h2.sub h1
    have hΦ1 : MemLp (fun p : E × E ↦ Φ p.1) 2 γ := by
      have hsq : Integrable (fun p : E × E ↦ ‖Φ p.1‖ ^ 2) γ := by
        have hdom : Integrable (fun p : E × E ↦ (max C 0) ^ 2 * (2 + 2 * ‖p.1‖ ^ 2)) γ :=
          ((integrable_const (2 : ℝ)).add
            ((h1.integrable_norm_pow two_ne_zero).const_mul 2)).const_mul _
        refine hdom.mono'
          (((hΦ.comp measurable_fst).norm.pow_const 2).aestronglyMeasurable)
          (ae_of_all γ fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1' : ‖Φ p.1‖ ≤ max C 0 * (1 + ‖p.1‖) :=
          (hC p.1).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
        have hsq' : ‖Φ p.1‖ ^ 2 ≤ (max C 0 * (1 + ‖p.1‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1' 2
        have h2' : (1 + ‖p.1‖) ^ 2 ≤ 2 + 2 * ‖p.1‖ ^ 2 := by
          nlinarith [sq_nonneg (1 - ‖p.1‖)]
        calc ‖Φ p.1‖ ^ 2 ≤ (max C 0) ^ 2 * (1 + ‖p.1‖) ^ 2 := by
              simpa [mul_pow] using hsq'
          _ ≤ (max C 0) ^ 2 * (2 + 2 * ‖p.1‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h2' (sq_nonneg _)
      exact (memLp_two_iff_integrable_sq_norm
        (hΦ.comp measurable_fst).aestronglyMeasurable).mpr hsq
    have hint : Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) γ := by
      refine ((hΦ1.integrable_norm_pow two_ne_zero).add
        (hsub.integrable_norm_pow two_ne_zero)).mono'
        ((hΦ.comp measurable_fst).aestronglyMeasurable.inner hsub.aestronglyMeasurable)
        (ae_of_all γ fun p ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [Pi.add_apply]
      nlinarith [abs_real_inner_le_norm (Φ p.1) (p.2 - p.1),
        sq_nonneg (‖Φ p.1‖ - ‖p.2 - p.1‖)]
    have hμκ : μ ⊗ₘ γ.condKernel = γ := hγ.isCoupling.compProd_condKernel
    have hint' : Integrable (fun p : E × E ↦ ⟪Φ p.1, p.2 - p.1⟫) (μ ⊗ₘ γ.condKernel) := by
      simpa only [hμκ] using hint
    have h2' : Integrable (Prod.snd : E × E → E) (μ ⊗ₘ γ.condKernel) := by
      simpa only [hμκ] using hγ.integrable_snd
    have hae_int : ∀ᵐ x ∂μ, Integrable (fun y : E ↦ y) (γ.condKernel x) :=
      ((Measure.integrable_compProd_iff h2'.aestronglyMeasurable).mp h2').1
    rw [← hμκ, Measure.integral_compProd hint']
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hγ.ae_integral_condKernel_eq, hae_int] with x hmean hx_int
    rw [Pi.zero_apply]
    have hsub_x : Integrable (fun y : E ↦ y - x) (γ.condKernel x) :=
      hx_int.sub (integrable_const x)
    have hcomm : ∫ y : E, ⟪Φ x, y - x⟫ ∂(γ.condKernel x) =
        ⟪Φ x, ∫ y : E, (y - x) ∂(γ.condKernel x)⟫ :=
      (innerSL ℝ (Φ x)).integral_comp_comm hsub_x
    have hint_sub : ∫ y : E, (y - x) ∂(γ.condKernel x) =
        (∫ y : E, y ∂(γ.condKernel x)) - x := by
      rw [integral_sub hx_int (integrable_const x), integral_const, probReal_univ, one_smul]
    rw [hcomm, hint_sub, hmean, sub_self, inner_zero_right]
  · intro ⟨hcoup, htest⟩
    refine (isMartingaleCouplingMeasure_iff_forall_bounded_inner hμ hν).mpr ⟨hcoup, ?_⟩
    intro Φ hΦ ⟨C, hC⟩
    refine htest Φ hΦ ⟨max C 0, fun x ↦ ?_⟩
    calc ‖Φ x‖ ≤ max C 0 := (hC x).trans (le_max_left C 0)
      _ = max C 0 * 1 := (mul_one _).symm
      _ ≤ max C 0 * (1 + ‖x‖) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg x)) (le_max_right C 0)

end MartingaleWeakTest

/-! ### Finite-dimensional vector measure coordinates and Radon--Nikodym derivatives -/

section VectorMeasureCoord

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Coordinate signed measure `s ↦ ⟪e_i, q s⟫` along `stdOrthonormalBasis ℝ E`. -/
noncomputable def vecCoordSignedMeasure (q : VectorMeasure α E)
    (i : Fin (Module.finrank ℝ E)) : SignedMeasure α :=
  q.mapRangeL (innerSL ℝ (stdOrthonormalBasis ℝ E i))

/-- Definitional unfolding of `vecCoordSignedMeasure`. -/
lemma vecCoordSignedMeasure_def (q : VectorMeasure α E) (i : Fin (Module.finrank ℝ E)) :
    vecCoordSignedMeasure q i = q.mapRangeL (innerSL ℝ (stdOrthonormalBasis ℝ E i)) := by
  unfold vecCoordSignedMeasure; rfl

/-- Evaluation of `vecCoordSignedMeasure`. -/
@[simp, grind =] lemma vecCoordSignedMeasure_apply (q : VectorMeasure α E)
    (i : Fin (Module.finrank ℝ E)) (s : Set α) :
    vecCoordSignedMeasure q i s = ⟪stdOrthonormalBasis ℝ E i, q s⟫ := by
  simp [vecCoordSignedMeasure_def, VectorMeasure.mapRangeL_apply]

/-- Orthonormal-basis reconstruction of a vector measure `q s = ∑ i, (q_i s) • e_i`. -/
lemma vecMeasure_apply_eq_sum (q : VectorMeasure α E) (s : Set α) :
    q s = ∑ i : Fin (Module.finrank ℝ E),
      vecCoordSignedMeasure q i s • stdOrthonormalBasis ℝ E i := by
  simpa only [vecCoordSignedMeasure_apply] using ((stdOrthonormalBasis ℝ E).sum_repr' (q s)).symm

/-- Reconstructing `q` as a finite sum of pushed-forward coordinate signed measures. -/
lemma vecMeasure_eq_sum_mapRangeL (q : VectorMeasure α E) :
    q = ∑ i : Fin (Module.finrank ℝ E),
      (vecCoordSignedMeasure q i).mapRangeL
        (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)) := by
  ext s hs
  simp only [FunLike.coe_sum, Finset.sum_apply, VectorMeasure.mapRangeL_apply,
    ContinuousLinearMap.toSpanSingleton_apply]
  exact vecMeasure_apply_eq_sum q s

/-- Every `VectorMeasure α E` valued in a finite-dimensional real inner product space has bounded
variation. -/
theorem hasBoundedVariation_of_finiteDimensional (q : VectorMeasure α E) :
    VectorMeasure.HasBoundedVariation q := by
  have hsum := vecMeasure_eq_sum_mapRangeL q
  rw [hsum]
  refine VectorMeasure.hasBoundedVariation_finset_sum Finset.univ _ fun i _ ↦ ?_
  have : VectorMeasure.HasBoundedVariation (vecCoordSignedMeasure q i) := inferInstance
  exact VectorMeasure.instHasBoundedVariationMapRangeL
    (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i))
    (vecCoordSignedMeasure q i)

/-- Every `VectorMeasure α E` valued in a finite-dimensional real inner product space has finite
total variation measure. -/
lemma isFiniteMeasure_variation_of_finiteDimensional (q : VectorMeasure α E) :
    IsFiniteMeasure q.variation :=
  ⟨(hasBoundedVariation_of_finiteDimensional q).variation_univ_lt_top⟩

/-- Vector-valued Radon--Nikodym derivative $\frac{\mathrm{d}q}{\mathrm{d}\gamma}$ in a
finite-dimensional real inner product space, built coordinatewise from `SignedMeasure.rnDeriv`. -/
noncomputable def vecRnDeriv (q : VectorMeasure α E) (γ : Measure α) (x : α) : E :=
  ∑ i : Fin (Module.finrank ℝ E),
    (vecCoordSignedMeasure q i).rnDeriv γ x • stdOrthonormalBasis ℝ E i

/-- Definitional unfolding of `vecRnDeriv`. -/
lemma vecRnDeriv_def (q : VectorMeasure α E) (γ : Measure α) :
    vecRnDeriv q γ = fun x ↦ ∑ i : Fin (Module.finrank ℝ E),
      (vecCoordSignedMeasure q i).rnDeriv γ x • stdOrthonormalBasis ℝ E i := by
  unfold vecRnDeriv; rfl

/-- Measurability of `vecRnDeriv`. -/
lemma measurable_vecRnDeriv [MeasurableSpace E] [BorelSpace E]
    (q : VectorMeasure α E) (γ : Measure α) :
    Measurable (vecRnDeriv q γ) := by
  rw [vecRnDeriv_def]
  exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (SignedMeasure.measurable_rnDeriv _ _).smul measurable_const

/-- Integrability of `vecRnDeriv q γ` with respect to `γ`. -/
lemma integrable_vecRnDeriv (q : VectorMeasure α E) (γ : Measure α) :
    Integrable (vecRnDeriv q γ) γ := by
  rw [vecRnDeriv_def]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (SignedMeasure.integrable_rnDeriv _ _).smul_const _

/-- Inner product of `vecRnDeriv q γ` against a basis vector equals the coordinate `rnDeriv`. -/
lemma inner_basis_vecRnDeriv (q : VectorMeasure α E) (γ : Measure α)
    (i : Fin (Module.finrank ℝ E)) (x : α) :
    ⟪stdOrthonormalBasis ℝ E i, vecRnDeriv q γ x⟫ = (vecCoordSignedMeasure q i).rnDeriv γ x := by
  rw [vecRnDeriv_def]
  exact (stdOrthonormalBasis ℝ E).orthonormal.inner_right_fintype
    (fun j ↦ (vecCoordSignedMeasure q j).rnDeriv γ x) i

omit [FiniteDimensional ℝ E] in
/-- `withDensityᵥ` distributes over finite sums of integrable functions. -/
private lemma withDensityᵥ_finset_sum {ι : Type*} (s : Finset ι) (γ : Measure α)
    (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) γ) :
    γ.withDensityᵥ (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, γ.withDensityᵥ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact withDensityᵥ_zero
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (f a) γ := hf a (Finset.mem_insert_self a s)
      have hs_int : ∀ i ∈ s, Integrable (f i) γ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, f i x) γ := integrable_finsetSum s hs_int
      change γ.withDensityᵥ (f a + fun x ↦ ∑ i ∈ s, f i x) =
        γ.withDensityᵥ (f a) + ∑ i ∈ s, γ.withDensityᵥ (f i)
      rw [withDensityᵥ_add ha_int hsum_int, ih hs_int]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `withDensityᵥ` intertwines with `ContinuousLinearMap` pushforward of range. -/
private lemma mapRangeL_withDensityᵥ {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
    (L : E' →L[ℝ] F') (γ : Measure α) {f : α → E'} (hf : Integrable f γ) :
    (γ.withDensityᵥ f).mapRangeL L = γ.withDensityᵥ (fun x ↦ L (f x)) := by
  ext s hs
  rw [VectorMeasure.mapRangeL_apply, withDensityᵥ_apply hf hs,
    withDensityᵥ_apply (L.integrable_comp hf) hs, L.integral_comp_comm hf.integrableOn]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Absolute continuity of `q` with respect to `γ.toENNRealVectorMeasure` is equivalent to
absolute continuity of `q.variation` with respect to `γ`. -/
lemma absolutelyContinuous_iff_variation (q : VectorMeasure α E) (γ : Measure α) :
    q ≪ᵥ γ.toENNRealVectorMeasure ↔ q.variation ≪ γ := by
  constructor
  · intro h s hγs
    obtain ⟨t, hst, ht_meas, hγt⟩ := exists_measurable_superset_of_null hγs
    have hvar0 : q.variation t = 0 := by
      rw [VectorMeasure.variation_apply_eq_zero ht_meas]
      intro u hut hum
      exact h (by
        rw [Measure.toENNRealVectorMeasure_apply_measurable hum]
        exact measure_mono_null hut hγt)
    exact measure_mono_null hst hvar0
  · intro h s hγs
    by_cases hs : MeasurableSet s
    · rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at hγs
      have hvar0 : q.variation s = 0 := h hγs
      exact eNorm_eq_zero.mp
        (le_zero_iff.mp ((VectorMeasure.eNorm_measure_le_variation q s).trans_eq hvar0))
    · exact q.not_measurable hs

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A vector measure with density `γ.withDensityᵥ ζ` is absolutely continuous with respect to
`γ.toENNRealVectorMeasure`. -/
lemma withDensityᵥ_absolutelyContinuous_toENNReal [NormedSpace ℝ E]
    (γ : Measure α) (ζ : α → E) :
    γ.withDensityᵥ ζ ≪ᵥ γ.toENNRealVectorMeasure :=
  (absolutelyContinuous_iff_variation _ _).mpr
    (Measure.variation_withDensityᵥ_absolutelyContinuous γ ζ)

/-- **Vector Radon--Nikodym theorem** in finite dimensions: `q ≪ᵥ γ.toENNRealVectorMeasure` iff
`γ.withDensityᵥ (vecRnDeriv q γ) = q`. -/
theorem absolutelyContinuous_iff_withDensityᵥ_vecRnDeriv_eq (q : VectorMeasure α E)
    (γ : Measure α) [SigmaFinite γ] :
    q ≪ᵥ γ.toENNRealVectorMeasure ↔ γ.withDensityᵥ (vecRnDeriv q γ) = q := by
  constructor
  · intro hqγ
    have hcoord : ∀ i : Fin (Module.finrank ℝ E),
        vecCoordSignedMeasure q i ≪ᵥ γ.toENNRealVectorMeasure := fun i s hγs ↦ by
      have hqs : q s = 0 := hqγ hγs
      simp [vecCoordSignedMeasure_apply, hqs]
    have hrn : ∀ i : Fin (Module.finrank ℝ E),
        γ.withDensityᵥ ((vecCoordSignedMeasure q i).rnDeriv γ) = vecCoordSignedMeasure q i :=
      fun i ↦ SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ (hcoord i)
    have hsum_wd : γ.withDensityᵥ (vecRnDeriv q γ) =
        ∑ i : Fin (Module.finrank ℝ E),
          γ.withDensityᵥ (fun x ↦
            (vecCoordSignedMeasure q i).rnDeriv γ x • stdOrthonormalBasis ℝ E i) :=
      withDensityᵥ_finset_sum Finset.univ γ _ fun i _ ↦
        (SignedMeasure.integrable_rnDeriv _ _).smul_const _
    rw [hsum_wd]
    conv_rhs => rw [vecMeasure_eq_sum_mapRangeL q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs =>
      rw [← hrn i, mapRangeL_withDensityᵥ _ γ (SignedMeasure.integrable_rnDeriv _ _)]
    rfl
  · intro h
    rw [← h]
    exact withDensityᵥ_absolutelyContinuous_toENNReal γ (vecRnDeriv q γ)

/-- Almost-everywhere uniqueness of the vector density `ζ` representing `q = γ.withDensityᵥ ζ`. -/
lemma ae_eq_vecRnDeriv_of_withDensityᵥ_eq {q : VectorMeasure α E} {γ : Measure α}
    [SigmaFinite γ] {ζ : α → E} (hζ : Integrable ζ γ) (hq : γ.withDensityᵥ ζ = q) :
    ζ =ᵐ[γ] vecRnDeriv q γ := by
  have hcoord : ∀ i : Fin (Module.finrank ℝ E),
      ∀ᵐ x ∂γ, ⟪stdOrthonormalBasis ℝ E i, ζ x⟫ = (vecCoordSignedMeasure q i).rnDeriv γ x := by
    intro i
    have hζ_i : Integrable (fun x ↦ ⟪stdOrthonormalBasis ℝ E i, ζ x⟫) γ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ (stdOrthonormalBasis ℝ E i)).integrable_comp hζ
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ ↦ hζ_i.integrableOn)
      (fun _ _ _ ↦ (SignedMeasure.integrable_rnDeriv _ _).integrableOn) fun s hs _ ↦ ?_
    have hL := mapRangeL_withDensityᵥ (innerSL ℝ (stdOrthonormalBasis ℝ E i)) γ hζ
    simp only [innerSL_apply_apply] at hL
    have h1 : γ.withDensityᵥ (fun x ↦ ⟪stdOrthonormalBasis ℝ E i, ζ x⟫) s =
        vecCoordSignedMeasure q i s := by
      have hL' := congrArg (fun m : SignedMeasure α ↦ m s) hL
      simpa [vecCoordSignedMeasure_def, hq] using hL'.symm
    have h2 : vecCoordSignedMeasure q i s =
        γ.withDensityᵥ ((vecCoordSignedMeasure q i).rnDeriv γ) s := by
      have hq_ac : q ≪ᵥ γ.toENNRealVectorMeasure := by
        rw [← hq]
        exact withDensityᵥ_absolutelyContinuous_toENNReal γ ζ
      have hac : vecCoordSignedMeasure q i ≪ᵥ γ.toENNRealVectorMeasure := fun t hγt ↦ by
        have hqt : q t = 0 := hq_ac hγt
        simp [vecCoordSignedMeasure_apply, hqt]
      rw [SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ hac]
    rw [withDensityᵥ_apply hζ_i hs] at h1
    rw [withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv _ _) hs] at h2
    exact h1.trans h2
  have hall : ∀ᵐ x ∂γ, ∀ i : Fin (Module.finrank ℝ E),
      ⟪stdOrthonormalBasis ℝ E i, ζ x⟫ = (vecCoordSignedMeasure q i).rnDeriv γ x :=
    ae_all_iff.mpr hcoord
  filter_upwards [hall] with x hx
  rw [← (stdOrthonormalBasis ℝ E).sum_repr' (ζ x), vecRnDeriv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i]

/-- Vector-measure pairing `∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); q]` equals
`∫ x, ⟪Φ x, ζ x⟫ ∂γ` when `q = γ.withDensityᵥ ζ`. -/
lemma integral_inner_withDensityᵥ {γ : Measure α} {ζ : α → E} (hζ : Integrable ζ γ)
    {Φ : α → E} (hΦ : (γ.withDensityᵥ ζ).Integrable Φ) :
    ∫ᵛ x, Φ x ∂[(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ); γ.withDensityᵥ ζ] = ∫ x, ⟪Φ x, ζ x⟫ ∂γ := by
  rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hζ hΦ]
  exact integral_congr_ae (ae_of_all γ fun x ↦ rfl)

/-- Bounded `q.variation`-a.e. strongly measurable `Φ : α → F` is integrable against any
finite-dimensional vector measure. -/
lemma vectorMeasure_integrable_of_bounded {F : Type*} [NormedAddCommGroup F]
    (q : VectorMeasure α E) {Φ : α → F}
    (hΦ : AEStronglyMeasurable Φ q.variation) {C : ℝ} (hC : ∀ x, ‖Φ x‖ ≤ C) : q.Integrable Φ := by
  have := isFiniteMeasure_variation_of_finiteDimensional q
  exact MemLp.integrable one_le_two <| MemLp.of_bound hΦ C (ae_of_all _ hC)

end VectorMeasureCoord

end Papers.arxiv_2510_27451
