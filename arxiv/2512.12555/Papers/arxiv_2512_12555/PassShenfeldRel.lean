module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.VelocityEquilibrium
import Papers.arxiv_2512_12555.InfConvOptimality
import Papers.arxiv_2512_12555.PassShenfeldLowerBound
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Relation Between `PS(μ₁, ..., μ_N)` and `DC(μ₁, ..., μ_N)` (Theorem 3.1)

This module formalizes Section 3 of Friedemann Krannich,
*A Benamou-Brenier formulation for the multi-marginal optimal transport problem with infimal
convolution cost* (`arXiv:2512.12555`) under standard Lean axioms:

* `diagonalCoupling`, `productDisplacementInterp`, `inducedCouplingCurve`, `productVelocity`:
  diagonal coupling `ω = (y ↦ (y, ..., y))_# ν̄`, interpolant `S_t(x) = (T^i_t(x_i))_i`,
  induced curve `γ̄_t = (S_t)_# ω`, and product velocity `V̄_t(z) = (v̄^i_t(z_i))_i`.
* `isContinuityEquation_inducedCouplingCurve`: `(γ̄, V̄)` solves the continuity equation on
  `Fin N → E` with `γ̄_0 = ω` and `π^i_# γ̄_1 = μ_i`.
* `action_inducedCouplingCurve_eq_dynamicalMMOTCost`, `passShenfeldCost_le_dynamicalMMOTCost`:
  action equality and unconditional upper bound `PS(μ₁, ..., μ_N) ≤ DC(μ₁, ..., μ_N)`.
* `dynamicalMMOTCost_le_passShenfeldCost`: unconditional lower bound `DC ≤ PS`.
* `passShenfeldCost_eq_dynamicalMMOTCost_and_attained`, `exists_minimizer_passShenfeldCost`:
  **Theorem 3.1**, proving `PS = DC` unconditionally along with full
  admissibility and attainment of `PS` and `DC` by `(γ̄, V̄)`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_12555

section MeasurableCouplings

/-- The decoupled product velocity field `V̄_t(z) = (v̄^1_t(z_1), ..., v̄^N_t(z_N))` on
`Fin N → E` (Section 3). -/
def productVelocity {E : Type*} {N : ℕ} (vbar : Fin N → ℝ → E → E) (t : ℝ) (z : Fin N → E) :
    Fin N → E :=
  fun i ↦ vbar i t (z i)

@[simp]
lemma productVelocity_apply {E : Type*} {N : ℕ} (vbar : Fin N → ℝ → E → E) (t : ℝ)
    (z : Fin N → E) (i : Fin N) :
    productVelocity vbar t z i = vbar i t (z i) := by
  rw [productVelocity]

variable {E : Type*} [MeasurableSpace E]

/-- The diagonal reference coupling `ω = (y ↦ (y, ..., y))_# ν̄` on `Fin N → E` (Section 3). -/
noncomputable def diagonalCoupling (N : ℕ) (ν : Measure E) : Measure (Fin N → E) :=
  ν.map fun y (_ : Fin N) ↦ y

theorem diagonalCoupling_def (N : ℕ) (ν : Measure E) :
    diagonalCoupling N ν = ν.map fun y (_ : Fin N) ↦ y := by
  rw [diagonalCoupling]

private lemma measurable_diagonalMap (N : ℕ) : Measurable (fun y : E ↦ fun _ : Fin N ↦ y) :=
  Measurable.of_eval fun _ ↦ measurable_id

scoped instance isProbabilityMeasure_diagonalCoupling (N : ℕ) (ν : Measure E)
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (diagonalCoupling N ν) := by
  rw [diagonalCoupling_def]
  exact ⟨by rw [Measure.map_apply (measurable_diagonalMap N) MeasurableSet.univ, preimage_univ,
    measure_univ]⟩

private lemma measurable_uncurry_productVelocity {N : ℕ} {vbar : Fin N → ℝ → E → E}
    (hv : ∀ i, Measurable (Function.uncurry (vbar i))) :
    Measurable (Function.uncurry (productVelocity vbar)) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Function.uncurry_def, productVelocity_apply]
  exact (hv i).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

end MeasurableCouplings

section NormedFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product displacement interpolant `S_t(x) = (T^1_t(x_1), ..., T^N_t(x_N))` on `Fin N → E`
(Section 3). -/
def productDisplacementInterp {N : ℕ} (T : Fin N → E → E) (t : ℝ) (x : Fin N → E) :
    Fin N → E :=
  fun i ↦ displacementInterp (T i) t (x i)

@[simp]
lemma productDisplacementInterp_apply {N : ℕ} (T : Fin N → E → E) (t : ℝ) (x : Fin N → E)
    (i : Fin N) :
    productDisplacementInterp T t x i = displacementInterp (T i) t (x i) := by
  rw [productDisplacementInterp]

@[simp]
lemma productDisplacementInterp_zero {N : ℕ} (T : Fin N → E → E) (x : Fin N → E) :
    productDisplacementInterp T 0 x = x := by
  ext i; exact (productDisplacementInterp_apply T 0 x i).trans (displacementInterp_zero (T i) (x i))

@[simp]
lemma productDisplacementInterp_one {N : ℕ} (T : Fin N → E → E) (x : Fin N → E) :
    productDisplacementInterp T 1 x = fun i ↦ T i (x i) := by
  ext i; exact (productDisplacementInterp_apply T 1 x i).trans (displacementInterp_one (T i) (x i))

private lemma hasDerivAt_productDisplacementInterp {N : ℕ} (T : Fin N → E → E) (x : Fin N → E)
    (t : ℝ) :
    HasDerivAt (fun s ↦ productDisplacementInterp T s x) (fun i ↦ T i (x i) - x i) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]
  intro i
  have hi := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_displacementInterp (T i) (x i) t)
  simpa [productDisplacementInterp_apply] using hi

private lemma measurable_productDisplacementInterp [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} {T : Fin N → E → E}
    (hT : ∀ i, Measurable (T i)) (t : ℝ) :
    Measurable (productDisplacementInterp T t) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [productDisplacementInterp_apply, displacementInterp_apply]
  exact (measurable_const.smul (measurable_pi_apply i)).add
    (measurable_const.smul ((hT i).comp (measurable_pi_apply i)))

private lemma measurable_uncurry_productDisplacementInterp [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {N : ℕ} {T : Fin N → E → E}
    (hT : ∀ i, Measurable (T i)) :
    Measurable
      (Function.uncurry fun (x : Fin N → E) (t : ℝ) ↦ productDisplacementInterp T t x) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Function.uncurry_def, productDisplacementInterp_apply, displacementInterp_apply]
  have h1 : Measurable (fun q : (Fin N → E) × ℝ ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  exact ((measurable_const.sub measurable_snd).smul h1).add (measurable_snd.smul ((hT i).comp h1))

end NormedFlows

section InducedCouplingCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The induced time-dependent coupling `γ̄_t = (S_t)_# ω` of finite measures on `Fin N → E`
(Section 3). -/
noncomputable def inducedCouplingCurve {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) (t : ℝ) :
    FiniteMeasure (Fin N → E) :=
  have := measurable_productDisplacementInterp hT t
  let P : ProbabilityMeasure (Fin N → E) := ⟨diagonalCoupling N ν, inferInstance⟩
  (P.map (productDisplacementInterp T t)).toFiniteMeasure

lemma coe_inducedCouplingCurve {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) (t : ℝ) :
    (inducedCouplingCurve ν hT t : Measure (Fin N → E)) =
      (diagonalCoupling N ν).map (productDisplacementInterp T t) := by
  let P : ProbabilityMeasure (Fin N → E) := ⟨diagonalCoupling N ν, inferInstance⟩
  rw [inducedCouplingCurve, ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_map P, ProbabilityMeasure.coe_mk]

lemma coe_inducedCouplingCurve_eq_map_diagonal {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) (t : ℝ) :
    (inducedCouplingCurve ν hT t : Measure (Fin N → E)) =
      ν.map fun y (i : Fin N) ↦ displacementInterp (T i) t y := by
  rw [coe_inducedCouplingCurve, diagonalCoupling_def,
    Measure.map_map (measurable_productDisplacementInterp hT t) (measurable_diagonalMap N)]
  rfl

lemma inducedCouplingCurve_zero {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) :
    (inducedCouplingCurve ν hT 0 : Measure (Fin N → E)) = diagonalCoupling N ν := by
  rw [coe_inducedCouplingCurve_eq_map_diagonal, diagonalCoupling_def]
  congr 1 with y i
  exact displacementInterp_zero (T i) y

lemma continuousOn_inducedCouplingCurve {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) :
    ContinuousOn (inducedCouplingCurve ν hT) (Icc 0 1) := by
  let P : ProbabilityMeasure (Fin N → E) := ⟨diagonalCoupling N ν, inferInstance⟩
  have hcont_x (x : Fin N → E) : Continuous (fun t : ℝ ↦ productDisplacementInterp T t x) :=
    continuous_pi fun i ↦ by
      simp only [productDisplacementInterp_apply, displacementInterp_apply]; fun_prop
  have hprob : Continuous (fun t : ℝ ↦ P.map (productDisplacementInterp T t)) :=
    P.continuous_map_of_ae_continuous
      (fun t ↦ (measurable_productDisplacementInterp hT t).aemeasurable)
      (ae_of_all _ hcont_x)
  exact (ProbabilityMeasure.toFiniteMeasure_continuous.comp hprob).continuousOn

/-- The induced coupling curve `γ̄_t = (S_t)_# ω` together with the product velocity field
`V̄_t(z) = (v̄^1_t(z_1), ..., v̄^N_t(z_N))` solves the continuity equation on `Fin N → E`
(Section 3). -/
theorem isContinuityEquation_inducedCouplingCurve {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (νbar : Measure E) [IsProbabilityMeasure νbar]
    {T : Fin N → E → E} (hT_meas : ∀ i, Measurable (T i))
    {vbar : Fin N → ℝ → E → E}
    (hv_meas : ∀ i, Measurable (Function.uncurry (vbar i)))
    (hae_vel : ∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
      vbar i t (displacementInterp (T i) t y) = T i y - y)
    (hfin_act : ∀ i, ∫⁻ y, ‖T i y - y‖ₑ ^ p.toReal ∂νbar < ∞) :
    TauCeti.IsContinuityEquation
      (fun t ↦ (inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E)))
      (productVelocity vbar) 0 1 := by
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
  let S : Set (ℝ × E) := {q : ℝ × E | ∀ i : Fin N,
    vbar i q.1 (displacementInterp (T i) q.1 q.2) = T i q.2 - q.2}
  have hS_meas : MeasurableSet S := by
    rw [show S = ⋂ i : Fin N,
        {q : ℝ × E | vbar i q.1 (displacementInterp (T i) q.1 q.2) = T i q.2 - q.2} by
      ext q; simp [S]]
    refine MeasurableSet.iInter fun i ↦ ?_
    have hdisp_i : Measurable (fun q : ℝ × E ↦ displacementInterp (T i) q.1 q.2) := by
      simp only [displacementInterp_apply]
      exact ((measurable_const.sub measurable_fst).smul measurable_snd).add
        (measurable_fst.smul ((hT_meas i).comp measurable_snd))
    exact measurableSet_eq_fun ((hv_meas i).comp (measurable_fst.prodMk hdisp_i))
      (((hT_meas i).comp measurable_snd).sub measurable_snd)
  have hae_ty : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ᵐ y ∂νbar, (t, y) ∈ S := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_all_iff.2 hae_vel] with t ht ht_mem
    exact ae_all_iff.2 fun i ↦ ht i ht_mem
  have hae_yt : ∀ᵐ y ∂νbar, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), (t, y) ∈ S :=
    (Measure.ae_ae_comm (μ := volume.restrict (Ioo (0 : ℝ) 1)) (ν := νbar) hS_meas).1 hae_ty
  have hae_prod : ∀ᵐ q ∂((volume.restrict (Ioo (0 : ℝ) 1)).prod νbar), q ∈ S :=
    (Measure.ae_prod_iff_ae_ae hS_meas).2 hae_ty
  rw [show (fun t ↦ (inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
      fun t ↦ (diagonalCoupling N νbar).map (productDisplacementInterp T t) from
    funext fun t ↦ coe_inducedCouplingCurve νbar hT_meas t]
  refine TauCeti.isContinuityEquation_map (diagonalCoupling N νbar)
    (measurable_uncurry_productDisplacementInterp hT_meas)
    (measurable_uncurry_productVelocity hv_meas) ?_ ?_ ?_
  · refine ae_of_all _ fun x ↦ (LipschitzWith.of_dist_le_mul
        (K := ∑ i : Fin N, ‖T i (x i) - x i‖₊) fun t₁ t₂ ↦ ?_).lipschitzOnWith
      |>.absolutelyContinuousOnInterval
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg), NNReal.coe_sum]
    intro i
    have hdiff : productDisplacementInterp T t₁ x i - productDisplacementInterp T t₂ x i =
        (t₁ - t₂) • (T i (x i) - x i) := by
      simp only [productDisplacementInterp_apply, displacementInterp_apply]; module
    rw [dist_eq_norm (a := productDisplacementInterp T t₁ x i), hdiff, norm_smul,
      Real.norm_eq_abs, ← Real.dist_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j : Fin N ↦ ‖T j (x j) - x j‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) (dist_nonneg (x := t₁) (y := t₂))
  · rw [diagonalCoupling_def, ae_iff]
    let err : (Fin N → E) × ℝ → ℝ≥0∞ := fun q ↦
      edist (productVelocity vbar q.2 (productDisplacementInterp T q.2 q.1))
        (fun i : Fin N ↦ T i (q.1 i) - q.1 i)
    have herr_meas : Measurable err :=
      ((measurable_uncurry_productVelocity hv_meas).comp (measurable_snd.prodMk
        (measurable_uncurry_productDisplacementInterp hT_meas))).edist
        (Measurable.of_eval fun i ↦
          ((hT_meas i).comp ((measurable_pi_apply i).comp measurable_fst)).sub
            ((measurable_pi_apply i).comp measurable_fst))
    let C : Set (Fin N → E) := {x : Fin N → E | ∫⁻ t in Ioo (0 : ℝ) 1, err (x, t) ≠ 0}
    have hC_meas : MeasurableSet C :=
      (measurableSet_eq_fun herr_meas.lintegral_prod_right' measurable_const).compl
    have hsub : {x : Fin N → E | ¬∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun s ↦ productDisplacementInterp T s x)
          (productVelocity vbar t (productDisplacementInterp T t x)) t} ⊆ C := by
      intro x hx hnotC
      have hae0 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), err (x, t) = 0 :=
        (lintegral_eq_zero_iff (herr_meas.comp measurable_prodMk_left)).1 hnotC
      rw [ae_restrict_iff' measurableSet_Ioo] at hae0
      refine hx ?_
      filter_upwards [hae0] with t ht ht_mem
      rw [edist_eq_zero.1 (ht ht_mem)]
      exact hasDerivAt_productDisplacementInterp T x t
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply (measurable_diagonalMap N) hC_meas, measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae_yt] with y hy
    change ¬(∫⁻ t in Ioo (0 : ℝ) 1, err ((fun _ : Fin N ↦ y), t) ≠ 0)
    push Not
    refine (lintegral_eq_zero_iff (herr_meas.comp measurable_prodMk_left)).2 ?_
    filter_upwards [hy] with t ht
    simp [err, show productVelocity vbar t (productDisplacementInterp T t (fun _ : Fin N ↦ y)) =
      fun i : Fin N ↦ T i y - y from funext fun i ↦ ht i]
  · have hinner_meas : Measurable (fun x : Fin N → E ↦
        ∫⁻ t in Ioo (0 : ℝ) 1, ‖productVelocity vbar t (productDisplacementInterp T t x)‖ₑ) :=
      ((measurable_uncurry_productVelocity hv_meas).comp (measurable_snd.prodMk
        (measurable_uncurry_productDisplacementInterp hT_meas))).eNorm.lintegral_prod_right'
    rw [diagonalCoupling_def, lintegral_map hinner_meas (measurable_diagonalMap N)]
    have hV_meas : Measurable (fun q : ℝ × E ↦
        ‖productVelocity vbar q.1 (productDisplacementInterp T q.1 (fun _ : Fin N ↦ q.2))‖ₑ) :=
      ((measurable_uncurry_productVelocity hv_meas).comp (measurable_fst.prodMk
        ((measurable_uncurry_productDisplacementInterp hT_meas).comp
          (((measurable_diagonalMap N).comp measurable_snd).prodMk measurable_fst)))).eNorm
    rw [lintegral_lintegral_swap (f := fun y t ↦
        ‖productVelocity vbar t (productDisplacementInterp T t (fun _ : Fin N ↦ y))‖ₑ)
      (hV_meas.comp measurable_swap).aemeasurable]
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y,
        ‖productVelocity vbar t (productDisplacementInterp T t (fun _ : Fin N ↦ y))‖ₑ ∂νbar =
        ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y, ‖fun i : Fin N ↦ T i y - y‖ₑ ∂νbar := by
      rw [← lintegral_prod (fun q : ℝ × E ↦ ‖productVelocity vbar q.1
            (productDisplacementInterp T q.1 (fun _ : Fin N ↦ q.2))‖ₑ) hV_meas.aemeasurable,
        ← lintegral_prod (fun q : ℝ × E ↦ ‖fun i : Fin N ↦ T i q.2 - q.2‖ₑ)
          ((Measurable.of_eval fun i ↦ ((hT_meas i).comp measurable_snd).sub
            measurable_snd).eNorm.aemeasurable)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_prod] with q hq
      rw [show productVelocity vbar q.1 (productDisplacementInterp T q.1 (fun _ : Fin N ↦ q.2)) =
        fun i : Fin N ↦ T i q.2 - q.2 from funext fun i ↦ hq i]
    rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one]
    have hnorm_le (y : E) : ‖fun i : Fin N ↦ T i y - y‖ₑ ≤
        ∑ i : Fin N, (1 + ‖T i y - y‖ₑ ^ p.toReal) := by
      refine le_trans (b := ∑ i : Fin N, ‖T i y - y‖ₑ) ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
      · simp_rw [← ofReal_norm]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun i ↦
            Finset.single_le_sum (f := fun j : Fin N ↦ ‖T j y - y‖) (fun _ _ ↦ norm_nonneg _)
              (Finset.mem_univ i))
      · rcases le_or_gt ‖T i y - y‖ₑ 1 with h1 | h1
        · exact h1.trans le_self_add
        · have hrpow : ‖T i y - y‖ₑ ≤ ‖T i y - y‖ₑ ^ p.toReal := by
            simpa using ENNReal.rpow_le_rpow_of_exponent_le h1.le hp_real.le
          exact hrpow.trans le_add_self
    refine (lintegral_mono hnorm_le).trans_lt ?_
    rw [lintegral_finsetSum (f := fun i y ↦ 1 + ‖T i y - y‖ₑ ^ p.toReal) Finset.univ fun i _ ↦
      measurable_const.add (((hT_meas i).sub measurable_id).eNorm.pow_const p.toReal)]
    refine ENNReal.sum_lt_top.2 fun i _ ↦ ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hfin_act i⟩

end InducedCouplingCurve

section PassShenfeldEquality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

lemma inducedCouplingCurve_map_eval {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i)) (t : ℝ) (i : Fin N) :
    (inducedCouplingCurve ν hT t : Measure (Fin N → E)).map (Function.eval i) =
      (displacementMeasureCurve ν (hT i) t : Measure E) := by
  have hcomp_meas : Measurable (fun y : E ↦ fun j : Fin N ↦ displacementInterp (T j) t y) :=
    (measurable_productDisplacementInterp hT t).comp (measurable_diagonalMap N)
  rw [coe_inducedCouplingCurve_eq_map_diagonal, coe_displacementMeasureCurve,
    Measure.map_map (measurable_pi_apply i) hcomp_meas]
  rfl

lemma inducedCouplingCurve_one_map_eval {N : ℕ} (ν : Measure E) [IsProbabilityMeasure ν]
    {T : Fin N → E → E} (hT : ∀ i, Measurable (T i))
    {μ : Fin N → Measure E} (hmap : ∀ i, ν.map (T i) = μ i) (i : Fin N) :
    (inducedCouplingCurve ν hT 1 : Measure (Fin N → E)).map (Function.eval i) = μ i := by
  rw [inducedCouplingCurve_map_eval, coe_displacementMeasureCurve,
    show displacementInterp (T i) 1 = T i from funext fun y ↦ displacementInterp_one (T i) y,
    hmap i]

/-- Derive finite `p`-Wasserstein distances `W_p(ν̄, μ_i) < ∞` from barycenter optimality `hνbar`
and finite `p`-th moments of the marginals `μ_i` by comparing against `Measure.dirac 0`. -/
private lemma wassersteinEDist_ne_top_of_isMinOn {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i))
    (νbar : Measure E)
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar) :
    ∀ i : Fin N, TauCeti.wassersteinEDist p νbar (μ i) ≠ ∞ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hdirac_ne (j : Fin N) : TauCeti.wassersteinEDist p (Measure.dirac (0 : E)) (μ j) ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist (0 : E) (μ j)).1
      (hmom j)
  have hdirac_lt :
      ∑ j : Fin N, TauCeti.wassersteinEDist p (Measure.dirac (0 : E)) (μ j) ^ p.toReal < ∞ :=
    ENNReal.sum_lt_top.2 fun j _ ↦ ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hdirac_ne j)
  have hν_le : ∑ j : Fin N, TauCeti.wassersteinEDist p νbar (μ j) ^ p.toReal ≤
      ∑ j : Fin N, TauCeti.wassersteinEDist p (Measure.dirac (0 : E)) (μ j) ^ p.toReal :=
    isMinOn_iff.1 hνbar (Measure.dirac (0 : E)) inferInstance
  intro i htop
  have hi_lt : TauCeti.wassersteinEDist p νbar (μ i) ^ p.toReal < ∞ :=
    (Finset.single_le_sum (f := fun j : Fin N ↦ TauCeti.wassersteinEDist p νbar (μ j) ^ p.toReal)
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans_lt (hν_le.trans_lt hdirac_lt)
  rw [htop, ENNReal.top_rpow_of_pos hp_real] at hi_lt
  exact lt_irrefl ∞ hi_lt

private lemma lintegral_enorm_sub_rpow_eq_wassersteinEDist_rpow {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) {νbar μi : Measure E} {Ti : E → E}
    (hTi_meas : Measurable Ti)
    (hTi_opt : TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar μi Ti) :
    (∫⁻ y, ‖Ti y - y‖ₑ ^ p.toReal ∂νbar) = TauCeti.wassersteinEDist p νbar μi ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hc_meas : Measurable (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) := by fun_prop
  have hopt_plan := (TauCeti.isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
    hTi_opt.toHasLaw hc_meas.aemeasurable).1 hTi_opt
  have htr := hopt_plan.lintegral_eq
  have hpair_meas : Measurable (fun x : E ↦ (x, Ti x)) := measurable_id.prodMk hTi_meas
  rw [TauCeti.graphPlan_def, lintegral_map hc_meas hpair_meas] at htr
  have hnorm_eq : (fun y : E ↦ edist y (Ti y) ^ p.toReal) =
      fun y : E ↦ ‖Ti y - y‖ₑ ^ p.toReal := by
    ext y; rw [eDist_eq_eNorm_sub, eNorm_sub_rev]
  rw [hnorm_eq] at htr
  exact htr.trans
    (TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top νbar μi).symm

/-- **Action equality for the induced Pass–Shenfeld competitor** (Section 3, proof of Theorem 3.1):
for a `p`-barycenter `ν̄` of finite-moment marginals `μ_i`, optimal transport maps `T^i`, and
optimal displacement velocities `v̄^i`, the Pass–Shenfeld action of `(γ̄, V̄)` equals
`DC(μ₁, ..., μ_N)`. -/
theorem action_inducedCouplingCurve_eq_dynamicalMMOTCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i))
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i))
    (vbar : Fin N → ℝ → E → E)
    (hv_meas : ∀ i, Measurable (Function.uncurry (vbar i)))
    (hae_vel : ∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
      vbar i t (displacementInterp (T i) t y) = T i y - y) :
    (∫⁻ t in Ioo 0 1, ∫⁻ z, infConvCost p.toReal (productVelocity vbar t z)
      ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
      dynamicalMMOTCost p μ := by
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (by simp) hp_top).2 hp
  have hfin := wassersteinEDist_ne_top_of_isMinOn hp hp_top μ hmom νbar hνbar
  have hinf_ae : ∀ᵐ y ∂νbar,
      infConvCost p.toReal (fun i : Fin N ↦ T i y - y) =
        ∑ i : Fin N, ‖T i y - y‖ₑ ^ p.toReal := by
    filter_upwards [sum_gradient_cost_transport_ae_eq_zero hp hp_top μ νbar hνbar T hT_meas
      hT_opt hfin] with y hy
    exact infConvCost_eq_sum_of_sum_gradient_eq_zero hp_real hy
  have hinf_meas : Measurable (infConvCost (E := E) (N := N) p.toReal) := by
    rw [show infConvCost (E := E) (N := N) p.toReal =
        fun x ↦ ENNReal.ofReal (infConvCostReal p.toReal x) from
      funext fun x ↦ infConvCost_eq_ofReal_infConvCostReal (zero_lt_one.trans hp_real) x]
    exact ENNReal.measurable_ofReal.comp
      (continuous_infConvCostReal (E := E) (N := N) hp_real.le).measurable
  have hslice (t : ℝ) :
      (∫⁻ z, infConvCost p.toReal (productVelocity vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        ∫⁻ y, infConvCost p.toReal (fun i : Fin N ↦ vbar i t (displacementInterp (T i) t y))
          ∂νbar := by
    rw [coe_inducedCouplingCurve_eq_map_diagonal]
    exact lintegral_map
      (hinf_meas.comp ((measurable_uncurry_productVelocity hv_meas).comp measurable_prodMk_left))
      ((measurable_productDisplacementInterp hT_meas t).comp (measurable_diagonalMap N))
  have hall_t : ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 →
      (∫⁻ z, infConvCost p.toReal (productVelocity vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        ∫⁻ y, ∑ i : Fin N, ‖T i y - y‖ₑ ^ p.toReal ∂νbar := by
    filter_upwards [ae_all_iff.2 hae_vel] with t ht ht_mem
    rw [hslice t]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun i ↦ ht i ht_mem, hinf_ae] with y hy hy_inf
    rw [show (fun i : Fin N ↦ vbar i t (displacementInterp (T i) t y)) =
      fun i : Fin N ↦ T i y - y from funext hy, hy_inf]
  rw [setLIntegral_congr_fun_ae measurableSet_Ioo hall_t, setLIntegral_const, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, mul_one,
    lintegral_finsetSum (f := fun i y ↦ ‖T i y - y‖ₑ ^ p.toReal) Finset.univ fun i _ ↦
      ((hT_meas i).sub measurable_id).eNorm.pow_const p.toReal]
  simp_rw [fun i : Fin N ↦
    lintegral_enorm_sub_rpow_eq_wassersteinEDist_rpow hp.le hp_top (hT_meas i) (hT_opt i)]
  rw [← wassersteinBarycenterCost_eq_dynamicalMMOTCost hp.le hp_top μ,
    wassersteinBarycenterCost_def]
  exact le_antisymm (le_iInf₂ fun ν hν ↦ isMinOn_iff.1 hνbar ν hν)
    (iInf₂_le νbar (inferInstance : IsProbabilityMeasure νbar))

/-- Unconditional upper bound `PS(μ₁, ..., μ_N) ≤ DC(μ₁, ..., μ_N)` for the diagonal reference
coupling `ω = (y ↦ (y, ..., y))_# ν̄` (Section 3, proof of Theorem 3.1). -/
theorem passShenfeldCost_le_dynamicalMMOTCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i))
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i))
    (vbar : Fin N → ℝ → E → E)
    (hv_meas : ∀ i, Measurable (Function.uncurry (vbar i)))
    (hae_vel : ∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
      vbar i t (displacementInterp (T i) t y) = T i y - y) :
    passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ ≤
      dynamicalMMOTCost p μ := by
  have hfin := wassersteinEDist_ne_top_of_isMinOn hp hp_top μ hmom νbar hνbar
  have hfin_act (i : Fin N) : ∫⁻ y, ‖T i y - y‖ₑ ^ p.toReal ∂νbar < ∞ :=
    (lintegral_enorm_sub_rpow_eq_wassersteinEDist_rpow hp.le hp_top (hT_meas i)
      (hT_opt i)).symm ▸ ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hfin i)
  have hce := isContinuityEquation_inducedCouplingCurve hp hp_top νbar hT_meas hv_meas
    hae_vel hfin_act
  have hcont := continuousOn_inducedCouplingCurve νbar hT_meas
  have h0 := inducedCouplingCurve_zero νbar hT_meas
  have h1 := inducedCouplingCurve_one_map_eval νbar hT_meas fun i ↦ (hT_opt i).map_eq
  have hact := action_inducedCouplingCurve_eq_dynamicalMMOTCost hp hp_top μ hmom νbar hνbar
    T hT_meas hT_opt vbar hv_meas hae_vel
  rw [passShenfeldCost_def, ← hact]
  exact (iInf₂_le (inducedCouplingCurve νbar hT_meas) (productVelocity vbar)).trans
    ((iInf_le _ hce).trans ((iInf_le _ hcont).trans ((iInf_le _ h0).trans (iInf_le _ h1))))

/-- Unconditional lower bound `DC(μ₁, ..., μ_N) ≤ PS(μ₁, ..., μ_N)` for any diagonal reference
coupling `diagonalCoupling N ν` (`1 ≤ p < ∞`). -/
theorem dynamicalMMOTCost_le_passShenfeldCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (ν : Measure E) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)] :
    dynamicalMMOTCost p μ ≤ passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N ν) μ := by
  rw [← mmotInfConvCost_eq_dynamicalMMOTCost hp hp_top μ, diagonalCoupling_def]
  exact mmotInfConvCost_toReal_le_passShenfeldCost hp hp_top ν μ

/-- **Theorem 3.1** of Krannich (`arXiv:2512.12555`):
For `1 < p < ∞`, finite-moment probability marginals `μ_i`, a `p`-Wasserstein barycenter `ν̄` with
optimal transport maps `T^i`, and optimal displacement velocities `v̄^i`, the coupled flow
`γ̄_t = (S_t)_# ω` (`ω = diagonalCoupling N ν̄`) and `V̄_t(z) = (v̄^1_t(z_1), ..., v̄^N_t(z_N))`
satisfy all four admissibility conditions of `passShenfeldCost`,
`PS(μ₁, ..., μ_N) = DC(μ₁, ..., μ_N)`, and `(γ̄, V̄)` attains both `PS(μ₁, ..., μ_N)` and
`DC(μ₁, ..., μ_N)`. -/
theorem passShenfeldCost_eq_dynamicalMMOTCost_and_attained {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i))
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i))
    (vbar : Fin N → ℝ → E → E)
    (hv_meas : ∀ i, Measurable (Function.uncurry (vbar i)))
    (hae_vel : ∀ i, ∀ᵐ t, t ∈ Ioo (0 : ℝ) 1 → ∀ᵐ y ∂νbar,
      vbar i t (displacementInterp (T i) t y) = T i y - y) :
    TauCeti.IsContinuityEquation
        (fun t ↦ (inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E)))
        (productVelocity vbar) 0 1 ∧
      ContinuousOn (inducedCouplingCurve νbar hT_meas) (Icc 0 1) ∧
      (inducedCouplingCurve νbar hT_meas 0 : Measure (Fin N → E)) = diagonalCoupling N νbar ∧
      (∀ i, (inducedCouplingCurve νbar hT_meas 1 : Measure (Fin N → E)).map (Function.eval i) =
        μ i) ∧
      passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ =
        dynamicalMMOTCost p μ ∧
      (∫⁻ t in Ioo 0 1, ∫⁻ z, infConvCost p.toReal (productVelocity vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ ∧
      (∫⁻ t in Ioo 0 1, ∫⁻ z, infConvCost p.toReal (productVelocity vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        dynamicalMMOTCost p μ := by
  have hfin := wassersteinEDist_ne_top_of_isMinOn hp hp_top μ hmom νbar hνbar
  have hfin_act (i : Fin N) : ∫⁻ y, ‖T i y - y‖ₑ ^ p.toReal ∂νbar < ∞ :=
    (lintegral_enorm_sub_rpow_eq_wassersteinEDist_rpow hp.le hp_top (hT_meas i)
      (hT_opt i)).symm ▸ ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hfin i)
  have hce := isContinuityEquation_inducedCouplingCurve hp hp_top νbar hT_meas hv_meas
    hae_vel hfin_act
  have hcont := continuousOn_inducedCouplingCurve νbar hT_meas
  have h0 := inducedCouplingCurve_zero νbar hT_meas
  have h1 := inducedCouplingCurve_one_map_eval νbar hT_meas fun i ↦ (hT_opt i).map_eq
  have hact := action_inducedCouplingCurve_eq_dynamicalMMOTCost hp hp_top μ hmom νbar hνbar
    T hT_meas hT_opt vbar hv_meas hae_vel
  have heq : passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ =
      dynamicalMMOTCost p μ :=
    le_antisymm (passShenfeldCost_le_dynamicalMMOTCost hp hp_top μ hmom νbar hνbar T hT_meas
      hT_opt vbar hv_meas hae_vel) (dynamicalMMOTCost_le_passShenfeldCost hp.le hp_top νbar μ)
  exact ⟨hce, hcont, h0, h1, heq, hact.trans heq.symm, hact⟩

/-- **Existence of an attaining Pass–Shenfeld velocity field** (Section 3, Theorem 3.1):
given a `p`-barycenter `ν̄` and optimal transport maps `T^i` (`1 < p < ∞`), combining
`exists_minimizer_dynamicalMMOTCost` with `passShenfeldCost_eq_dynamicalMMOTCost_and_attained`
constructs a velocity field `V̄` on `Fin N → E` such that `(γ̄, V̄)` is admissible and attains
`PS(μ₁, ..., μ_N) = DC(μ₁, ..., μ_N)`. -/
theorem exists_minimizer_passShenfeldCost {N : ℕ} {p : ℝ≥0∞}
    (hp : 1 < p) (hp_top : p ≠ ∞) (μ : Fin N → Measure E)
    [∀ i, IsProbabilityMeasure (μ i)]
    (hmom : ∀ i, TauCeti.HasFiniteMoment p (μ i))
    (νbar : Measure E) [IsProbabilityMeasure νbar]
    (hνbar : IsMinOn (fun ν ↦ ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal)
      {ν | IsProbabilityMeasure ν} νbar)
    (T : Fin N → E → E) (hT_meas : ∀ i, Measurable (T i))
    (hT_opt : ∀ i, TauCeti.IsKantorovichOptimalTransportMap
      (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) νbar (μ i) (T i)) :
    ∃ Vbar : ℝ → (Fin N → E) → (Fin N → E),
      TauCeti.IsContinuityEquation
        (fun t ↦ (inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) Vbar 0 1 ∧
      ContinuousOn (inducedCouplingCurve νbar hT_meas) (Icc 0 1) ∧
      (inducedCouplingCurve νbar hT_meas 0 : Measure (Fin N → E)) = diagonalCoupling N νbar ∧
      (∀ i, (inducedCouplingCurve νbar hT_meas 1 : Measure (Fin N → E)).map (Function.eval i) =
        μ i) ∧
      passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ =
        dynamicalMMOTCost p μ ∧
      (∫⁻ t in Ioo 0 1, ∫⁻ z, infConvCost p.toReal (Vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        passShenfeldCost (infConvCost p.toReal) (diagonalCoupling N νbar) μ ∧
      (∫⁻ t in Ioo 0 1, ∫⁻ z, infConvCost p.toReal (Vbar t z)
        ∂(inducedCouplingCurve νbar hT_meas t : Measure (Fin N → E))) =
        dynamicalMMOTCost p μ := by
  have hfin := wassersteinEDist_ne_top_of_isMinOn hp hp_top μ hmom νbar hνbar
  obtain ⟨vbar, hce, _, _, _, hae_vel, _, _⟩ :=
    exists_minimizer_dynamicalMMOTCost hp hp_top μ νbar hνbar T hT_meas hT_opt hfin
  exact ⟨productVelocity vbar, passShenfeldCost_eq_dynamicalMMOTCost_and_attained hp hp_top μ hmom
    νbar hνbar T hT_meas hT_opt vbar (fun i ↦ (hce i).measurable_velocity) hae_vel⟩

end PassShenfeldEquality

end Papers.arxiv_2512_12555
