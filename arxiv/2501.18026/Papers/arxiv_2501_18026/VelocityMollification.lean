module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander C. Hille, Rainey Lyons, Adrian
   Muntean, "Invariance properties of the solution operator for measure-valued semilinear
   transport equations", arXiv:2501.18026v1, https://arxiv.org/abs/2501.18026. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18026.VelocityDivergence
public import PaperLib.MeasureTheory.OptimalTransport.TransportFlow
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz

/-!
# Space-Time Mollification of Clamped Velocity Fields

Formalizes the time-clamped velocity field `vClamped`, smooth space-time bump mollifications
`mollField`, uniform convergence to `vClamped`, time-bump convolution convergence of divergence
bounds, and the uniform divergence bounds for `mollField` needed for Liouville's Jacobian
determinant formula, under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_18026

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff Convolution InnerProductSpace

private def coordCLM {d : ℕ} (i : Fin d) : EuclideanDomain d →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x.ofLp i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun x ↦ by change |x.ofLp i| ≤ 1 * ‖x‖; rw [one_mul]; exact PiLp.norm_apply_le x i

@[simp]
private theorem coordCLM_apply {d : ℕ} (i : Fin d) (x : EuclideanDomain d) :
    coordCLM i x = x.ofLp i := rfl

private abbrev stdBasis {d : ℕ} (i : Fin d) : EuclideanDomain d :=
  EuclideanSpace.basisFun (Fin d) ℝ i

private theorem norm_stdBasis {d : ℕ} (i : Fin d) : ‖stdBasis i‖ = 1 := by
  simp [stdBasis, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.norm_single]

private theorem abs_max_zero_sub_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rw [abs_sub_le_iff]; constructor
  · rcases le_total a 0 with ha | ha <;> linarith [max_eq_right ha, max_eq_left ha,
      le_max_right b 0, le_max_left b 0, abs_nonneg (a - b), le_abs_self (a - b)]
  · rcases le_total b 0 with hb | hb <;> linarith [max_eq_right hb, max_eq_left hb,
      le_max_right a 0, le_max_left a 0, abs_nonneg (a - b), neg_le_abs (a - b)]

/-- Velocity field `velocityLift v` clamped in time above `T : ℝ≥0`. -/
@[expose] def vClamped {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (τ : ℝ)
    (x : EuclideanDomain d) : EuclideanDomain d :=
  velocityLift v (min τ (T : ℝ)) x

/-- Definitional equality for `vClamped`. -/
theorem vClamped_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) :
    vClamped v T = fun τ x ↦ velocityLift v (min τ (T : ℝ)) x := rfl

/-- Joint continuity of `vClamped v T`. -/
theorem continuous_vClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    Continuous (Function.uncurry (vClamped v T)) :=
  (continuous_velocityLift hv).comp ((continuous_fst.min continuous_const).prodMk continuous_snd)

/-- Uniform spatial Lipschitz constant for `vClamped v T` over all `τ : ℝ`. -/
theorem vClamped_lip_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    ∃ L : ℝ≥0, ∀ τ : ℝ, LipschitzWith L (vClamped v T τ) := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩ (continuous_velocityLipConst v hv).continuousOn
  exact ⟨(velocityLipConst v t₀).toNNReal, fun τ ↦
    (lipschitzWith_velocityLift hv (min τ (T : ℝ))).weaken (Real.toNNReal_le_toNNReal
      (ht₀ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩))⟩

/-- Uniform spatial norm bound for `vClamped v T` over all `τ` and `x`. -/
theorem vClamped_norm_bound {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    ∃ M : ℝ, ∀ τ x, ‖vClamped v T τ x‖ ≤ M := by
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ≥0), Set.left_mem_Icc.mpr zero_le⟩ (continuous_velocitySupNorm v hv).continuousOn
  exact ⟨velocitySupNorm v t₀, fun τ x ↦ (norm_velocityLift_le hv (min τ (T : ℝ)) x).trans
    (ht₀ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩)⟩

/-- Agreement between `velocityLiftFlow` and `ODE.nonautonomousFlow` of `vClamped v T` for
`s ≤ T` and `t ≤ T`. -/
theorem velocityLiftFlow_eq_nonautonomousFlow_vClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    {T : ℝ≥0} {s t : ℝ} (hs : s ≤ T) (ht : t ≤ T) (x : EuclideanDomain d) :
    velocityLiftFlow v hv s t x =
      ODE.nonautonomousFlow (vClamped v T) (continuous_vClamped hv T)
        (vClamped_lip_bound hv T).choose_spec
        ⟨(vClamped_norm_bound hv T).choose, fun τ ↦ (vClamped_norm_bound hv T).choose_spec τ 0⟩
        s t x := by
  have hL := (vClamped_lip_bound hv T).choose_spec
  let hb : ∃ M, ∀ τ, ‖vClamped v T τ 0‖ ≤ M :=
    ⟨(vClamped_norm_bound hv T).choose, fun τ ↦ (vClamped_norm_bound hv T).choose_spec τ 0⟩
  let f : ℝ → EuclideanDomain d := fun u ↦ velocityLiftFlow v hv s u x
  let g : ℝ → EuclideanDomain d := fun u ↦
    ODE.nonautonomousFlow (vClamped v T) (continuous_vClamped hv T) hL hb s u x
  have hfc : ContinuousOn f (Set.Icc (min s t) (max s t)) :=
    ((continuous_velocityLiftFlow hv).comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).continuousOn
  have hgc : ContinuousOn g (Set.Icc (min s t) (max s t)) :=
    (ODE.continuous_nonautonomousFlow_right _ _ _ _ s x).continuousOn
  have hfd : ∀ τ ∈ Set.Icc (min s t) (max s t), HasDerivAt f (vClamped v T τ (f τ)) τ :=
    fun τ hτ ↦ by
      simpa [vClamped, min_eq_left (hτ.2.trans (max_le hs ht))] using
        hasDerivAt_velocityLiftFlow hv s τ x
  have hgd : ∀ τ ∈ Set.Icc (min s t) (max s t), HasDerivAt g (vClamped v T τ (g τ)) τ :=
    fun τ _ ↦ ODE.hasDerivAt_nonautonomousFlow (vClamped v T) (continuous_vClamped hv T) hL hb s τ x
  rcases le_or_gt s t with hst | hts
  · exact ODE_solution_unique_of_mem_Icc_right (v := vClamped v T) (s := fun _ ↦ Set.univ)
      (fun τ _ ↦ (hL τ).lipschitzOnWith) (hfc.mono (Set.Icc_subset_Icc_left (min_le_left s t)))
      (fun τ hτ ↦ (hfd τ ⟨(min_le_left s t).trans hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      (fun _ _ ↦ trivial) (hgc.mono (Set.Icc_subset_Icc_left (min_le_left s t)))
      (fun τ hτ ↦ (hgd τ ⟨(min_le_left s t).trans hτ.1, hτ.2.le⟩).hasDerivWithinAt)
      (fun _ _ ↦ trivial) (by simp [f, g]) ⟨hst, le_max_right s t⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := vClamped v T) (s := fun _ ↦ Set.univ)
      (fun τ _ ↦ (hL τ).lipschitzOnWith) (hfc.mono (Set.Icc_subset_Icc_right (le_max_left s t)))
      (fun τ hτ ↦ (hfd τ ⟨hτ.1.le, hτ.2.trans (le_max_left s t)⟩).hasDerivWithinAt)
      (fun _ _ ↦ trivial) (hgc.mono (Set.Icc_subset_Icc_right (le_max_left s t)))
      (fun τ hτ ↦ (hgd τ ⟨hτ.1.le, hτ.2.trans (le_max_left s t)⟩).hasDerivWithinAt)
      (fun _ _ ↦ trivial) (by simp [f, g]) ⟨min_le_right s t, hts.le⟩

private def timeBump (n : ℕ) : ContDiffBump (0 : ℝ) := ContDiffBump.shrinking one_pos n

private def spaceBump (d n : ℕ) : ContDiffBump (0 : EuclideanDomain d) :=
  ContDiffBump.shrinking one_pos n

private def mollKernel (d n : ℕ) (p : ℝ × EuclideanDomain d) : ℝ :=
  (timeBump n).normed volume p.1 * (spaceBump d n).normed volume p.2

private theorem mollKernel_nonneg (d n : ℕ) (p : ℝ × EuclideanDomain d) :
    0 ≤ mollKernel d n p :=
  mul_nonneg ((timeBump n).nonneg_normed p.1) ((spaceBump d n).nonneg_normed p.2)

private theorem contDiff_mollKernel (d n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (mollKernel d n) :=
  ((timeBump n).contDiff_normed.comp contDiff_fst).mul
    ((spaceBump d n).contDiff_normed.comp contDiff_snd)

private theorem support_mollKernel_subset (d n : ℕ) :
    Function.support (mollKernel d n) ⊆
      closedBall (0 : ℝ) (1 / ((n : ℝ) + 1)) ×ˢ
        closedBall (0 : EuclideanDomain d) (1 / ((n : ℝ) + 1)) := by
  intro p hp
  have h1 : p.1 ∈ Function.support ((timeBump n).normed volume) :=
    fun h ↦ hp (by simp [mollKernel, h])
  have h2 : p.2 ∈ Function.support ((spaceBump d n).normed volume) :=
    fun h ↦ hp (by simp [mollKernel, h])
  rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at h1 h2
  exact ⟨mem_closedBall_zero_iff.mpr (h1.le.trans_eq
      (by simp [timeBump, ContDiffBump.rOut_shrinking])),
    mem_closedBall_zero_iff.mpr (h2.le.trans_eq
      (by simp [spaceBump, ContDiffBump.rOut_shrinking]))⟩

private theorem hasCompactSupport_mollKernel (d n : ℕ) : HasCompactSupport (mollKernel d n) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (support_mollKernel_subset d n)

private theorem integral_mollKernel (d n : ℕ) :
    ∫ p : ℝ × EuclideanDomain d, mollKernel d n p = 1 := by
  rw [Measure.volume_eq_prod]
  change ∫ p : ℝ × EuclideanDomain d,
    (timeBump n).normed volume p.1 * (spaceBump d n).normed volume p.2 ∂(volume.prod volume) = 1
  rw [integral_prod_mul, ContDiffBump.integral_normed, ContDiffBump.integral_normed, one_mul]

private lemma integrable_mollKernel_smul {d n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ × EuclideanDomain d → F} (hg : Continuous g) :
    Integrable (fun q ↦ mollKernel d n q • g q) volume :=
  ((contDiff_mollKernel d n).continuous.smul hg).integrable_of_hasCompactSupport
    ((hasCompactSupport_mollKernel d n).smul_right (f' := g))

/-- Smooth space-time bump mollification of `vClamped v T` at index `n`. -/
def mollField {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (τ : ℝ)
    (x : EuclideanDomain d) : EuclideanDomain d :=
  (mollKernel d n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Function.uncurry (vClamped v T)) (τ, x)

private lemma mollField_eq {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (τ : ℝ)
    (x : EuclideanDomain d) :
    mollField v T n τ x =
      ∫ q : ℝ × EuclideanDomain d, mollKernel d n q • vClamped v T (τ - q.1) (x - q.2) := by
  rw [mollField, convolution_def]; rfl

/-- Infinite differentiability of `mollField v T n` jointly in `(τ, x)`. -/
theorem contDiff_mollField {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (mollField v T n)) := by
  have : (volume : Measure (ℝ × EuclideanDomain d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact (hasCompactSupport_mollKernel d n).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := (volume : Measure (ℝ × EuclideanDomain d)))
    (contDiff_mollKernel d n) (continuous_vClamped hv T).locallyIntegrable

/-- Global Lipschitz bound on the time-dependent suspension of `mollField v T n`. -/
theorem lipschitzWith_mollField_susp {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (TauCeti.timeDependentSuspension (mollField v T n)) := by
  have : (volume : Measure (ℝ × EuclideanDomain d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨M, hM⟩ := vClamped_norm_bound hv T
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, LipschitzWith C (Function.uncurry (mollField v T n)) :=
    ⟨_, (hasCompactSupport_mollKernel d n).lipschitzWith_convolution_left
      ((contDiff_mollKernel d n).of_le (by simp))
      (continuous_vClamped hv T).locallyIntegrable fun p ↦ hM p.1 p.2⟩
  refine ⟨C, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [TauCeti.timeDependentSuspension_apply, TauCeti.timeDependentSuspension_apply,
    Prod.dist_eq, dist_self]
  exact max_le (mul_nonneg C.2 dist_nonneg) (hC.dist_le_mul p q)

private theorem norm_integral_mollKernel_smul_le {d n : ℕ} {B : ℝ}
    {g : ℝ × EuclideanDomain d → EuclideanDomain d} (hgB : ∀ q, ‖g q‖ ≤ B) :
    ‖∫ q : ℝ × EuclideanDomain d, mollKernel d n q • g q‖ ≤ B := by
  calc ‖∫ q : ℝ × EuclideanDomain d, mollKernel d n q • g q‖
      ≤ ∫ q : ℝ × EuclideanDomain d, ‖mollKernel d n q • g q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × EuclideanDomain d, mollKernel d n q * B :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((contDiff_mollKernel d n).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_mollKernel d n)).mul_const _) (Eventually.of_forall fun q ↦ by
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg d n q)]
          exact mul_le_mul_of_nonneg_left (hgB q) (mollKernel_nonneg d n q))
    _ = B := by rw [integral_mul_const, integral_mollKernel, one_mul]

/-- Uniform spatial Lipschitz constant for each time slice `mollField v T n τ`. -/
theorem lipschitzWith_mollField_slice {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) :
    LipschitzWith (vClamped_lip_bound hv T).choose (mollField v T n τ) := by
  have hL := (vClamped_lip_bound hv T).choose_spec
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hint : ∀ z : EuclideanDomain d, Integrable (fun q : ℝ × EuclideanDomain d ↦
      mollKernel d n q • vClamped v T (τ - q.1) (z - q.2)) volume := fun z ↦
    integrable_mollKernel_smul ((continuous_vClamped hv T).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
  rw [dist_eq_norm, mollField_eq, mollField_eq, ← integral_sub (hint x) (hint y)]
  simp_rw [← smul_sub]
  exact norm_integral_mollKernel_smul_le fun q ↦ by
    simpa [dist_eq_norm] using (hL (τ - q.1)).dist_le_mul (x - q.2) (y - q.2)

/-- Uniform pointwise norm bound on `mollField v T n τ x`. -/
theorem norm_mollField_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) (x : EuclideanDomain d) :
    ‖mollField v T n τ x‖ ≤ (vClamped_norm_bound hv T).choose := by
  rw [mollField_eq]
  exact norm_integral_mollKernel_smul_le fun q ↦
    (vClamped_norm_bound hv T).choose_spec (τ - q.1) (x - q.2)

private theorem uniformContinuous_vClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    UniformContinuous (Function.uncurry (vClamped v T)) := by
  rw [Metric.uniformContinuous_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁, hV⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_velocityToBL v hv).continuousOn)
    (ε / 2) (half_pos hε)
  obtain ⟨L, hL⟩ := vClamped_lip_bound hv T
  refine ⟨min δ₁ (ε / (2 * ((L : ℝ) + 1))), lt_min hδ₁ (div_pos hε (by positivity)),
    fun {p q} hpq ↦ ?_⟩
  have ht_le : dist (min p.1 (T : ℝ)).toNNReal (min q.1 (T : ℝ)).toNNReal < δ₁ := by
    have hmin : |min p.1 (T : ℝ) - min q.1 (T : ℝ)| ≤ |p.1 - q.1| := by
      rw [abs_sub_le_iff]; constructor <;>
        (rcases le_total p.1 T with h | h <;> rcases le_total q.1 T with h' | h' <;>
          linarith [min_eq_left h, min_eq_right h, min_eq_left h', min_eq_right h',
            le_abs_self (p.1 - q.1), neg_le_abs (p.1 - q.1)])
    have h1 : |((min p.1 (T : ℝ)).toNNReal : ℝ) - ((min q.1 (T : ℝ)).toNNReal : ℝ)| ≤
        |p.1 - q.1| := by
      simpa only [Real.coe_toNNReal'] using (abs_max_zero_sub_le _ _).trans hmin
    rw [NNReal.dist_eq]; rw [← Real.dist_eq] at h1
    exact (h1.trans (le_max_left (dist p.1 q.1) (dist p.2 q.2))).trans_lt
      (hpq.trans_le (min_le_left _ _))
  have hmem : ∀ r : ℝ, (min r (T : ℝ)).toNNReal ∈ Set.Icc (0 : ℝ≥0) T := fun r ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (min_le_right _ _)⟩
  have h1 : dist (vClamped v T p.1 p.2) (vClamped v T q.1 p.2) < ε / 2 := by
    have hbl := ((velocityToBL v hv (min p.1 (T : ℝ)).toNNReal -
      velocityToBL v hv (min q.1 (T : ℝ)).toNNReal).norm_apply_le (domainMk d k p.2)).trans_lt
      (by simpa [dist_eq_norm] using hV _ (hmem p.1) _ (hmem q.1) ht_le)
    simpa [vClamped, velocityLift_apply, dist_eq_norm, BoundedLipschitzMap.sub_apply] using hbl
  have h2 : dist (vClamped v T q.1 p.2) (vClamped v T q.1 q.2) < ε / 2 := by
    have hx : dist p.2 q.2 < ε / (2 * ((L : ℝ) + 1)) :=
      (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right _ _))
    calc dist (vClamped v T q.1 p.2) (vClamped v T q.1 q.2)
        ≤ (L : ℝ) * dist p.2 q.2 := (hL q.1).dist_le_mul p.2 q.2
      _ ≤ (L : ℝ) * (ε / (2 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left hx.le L.2
      _ = ((L : ℝ) / ((L : ℝ) + 1)) * (ε / 2) := by field_simp
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith))
          (half_pos hε)
      _ = ε / 2 := one_mul _
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Uniform convergence of `mollField v T n` to `vClamped v T` as `n → ∞`. -/
theorem exists_norm_mollField_sub_le {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ τ x, ‖mollField v T n τ x - vClamped v T τ x‖ ≤ ε := by
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp (uniformContinuous_vClamped hv T) ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn τ x ↦ ?_⟩
  have h1n : (1 : ℝ) / ((n : ℝ) + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have hint_m : Integrable (fun q : ℝ × EuclideanDomain d ↦
      mollKernel d n q • vClamped v T (τ - q.1) (x - q.2)) volume :=
    integrable_mollKernel_smul ((continuous_vClamped hv T).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
  have hint_c : Integrable (fun q : ℝ × EuclideanDomain d ↦
      mollKernel d n q • vClamped v T τ x) volume :=
    ((contDiff_mollKernel d n).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollKernel d n)).smul_const _
  have hc : ∫ q : ℝ × EuclideanDomain d, mollKernel d n q • vClamped v T τ x =
      vClamped v T τ x := by rw [integral_smul_const, integral_mollKernel, one_smul]
  rw [mollField_eq]; conv_lhs => arg 1; rhs; rw [← hc]
  rw [← integral_sub hint_m hint_c]; simp_rw [← smul_sub]
  calc ‖∫ q : ℝ × EuclideanDomain d,
        mollKernel d n q • (vClamped v T (τ - q.1) (x - q.2) - vClamped v T τ x)‖
      ≤ ∫ q : ℝ × EuclideanDomain d,
          ‖mollKernel d n q • (vClamped v T (τ - q.1) (x - q.2) - vClamped v T τ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × EuclideanDomain d, mollKernel d n q * ε :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((contDiff_mollKernel d n).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_mollKernel d n)).mul_const _) (Eventually.of_forall fun q ↦ by
          dsimp only
          by_cases hq : q ∈ Function.support (mollKernel d n)
          · have hmem := support_mollKernel_subset d n hq
            have hd : dist (τ - q.1, x - q.2) (τ, x) ≤ 1 / ((n : ℝ) + 1) := by
              rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_le_iff]
              exact ⟨by simpa using mem_closedBall_zero_iff.mp hmem.1,
                by simpa using mem_closedBall_zero_iff.mp hmem.2⟩
            rw [norm_smul, Real.norm_of_nonneg (mollKernel_nonneg d n q)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [dist_eq_norm] using (huc (hd.trans_lt h1n)).le)
              (mollKernel_nonneg d n q)
          · simp [Function.notMem_support.mp hq])
    _ = ε := by rw [integral_mul_const, integral_mollKernel, one_mul]

/-- Clamped positive divergence norm `‖[div v_{min(τ, T)}⁺]‖_∞`. -/
@[expose] def bPosClamped {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (τ : ℝ) : ℝ :=
  velocityDivPosNorm v (min τ (T : ℝ)).toNNReal

/-- Definitional equality for `bPosClamped`. -/
theorem bPosClamped_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) :
    bPosClamped v T = fun τ ↦ velocityDivPosNorm v (min τ (T : ℝ)).toNNReal := rfl

/-- Evaluation of `bPosClamped` when `τ ≤ T`. -/
theorem bPosClamped_eq_of_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) {T : ℝ≥0} {τ : ℝ} (hτ : τ ≤ T) :
    bPosClamped v T τ = velocityDivPosNorm v τ.toNNReal := by
  simp [bPosClamped, min_eq_left hτ]

/-- Clamped negative divergence norm `‖[div v_{min(τ, T)}⁻]‖_∞`. -/
@[expose] def bNegClamped {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (τ : ℝ) : ℝ :=
  velocityDivNegNorm v (min τ (T : ℝ)).toNNReal

/-- Definitional equality for `bNegClamped`. -/
theorem bNegClamped_def {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) :
    bNegClamped v T = fun τ ↦ velocityDivNegNorm v (min τ (T : ℝ)).toNNReal := rfl

/-- Evaluation of `bNegClamped` when `τ ≤ T`. -/
theorem bNegClamped_eq_of_le {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) {T : ℝ≥0} {τ : ℝ} (hτ : τ ≤ T) :
    bNegClamped v T τ = velocityDivNegNorm v τ.toNNReal := by
  simp [bNegClamped, min_eq_left hτ]

/-- Continuity of `bPosClamped v T`. -/
theorem continuous_bPosClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    Continuous (bPosClamped v T) :=
  (continuous_velocityDivPosNorm hv).comp
    (continuous_real_toNNReal.comp (continuous_id.min continuous_const))

/-- Continuity of `bNegClamped v T`. -/
theorem continuous_bNegClamped {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v) (T : ℝ≥0) :
    Continuous (bNegClamped v T) :=
  (continuous_velocityDivNegNorm hv).comp
    (continuous_real_toNNReal.comp (continuous_id.min continuous_const))

/-- Convolution of a real function with the 1D temporal bump kernel at index `n`. -/
def timeMollConv (n : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  (timeBump n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g

/-- Continuity of `timeMollConv n g` for continuous `g`. -/
theorem continuous_timeMollConv (n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (timeMollConv n g) :=
  ((timeBump n).hasCompactSupport_normed (μ := volume)).continuous_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ((timeBump n).continuous_normed (μ := volume))
    hg.locallyIntegrable

/-- Convergence of `∫ τ in s..t, timeMollConv n g τ` to `∫ τ in s..t, g τ` for continuous `g`
and `s ≤ t`. -/
theorem tendsto_integral_timeMollConv {s t : ℝ} (hst : s ≤ t) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∫ τ in s..t, timeMollConv n g τ) atTop (𝓝 (∫ τ in s..t, g τ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ₁ := ε / (t - s + 1)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn :
      UniformContinuousOn g (Set.Icc (s - 1) (t + 1))) δ₁ (div_pos hε (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hδ one_pos)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1n : (1 : ℝ) / ((n : ℝ) + 1) < min δ 1 :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  have h_unif : ∀ τ ∈ Set.Icc s t, |timeMollConv n g τ - g τ| ≤ δ₁ := fun τ hτ ↦ by
    have hint1 : Integrable (fun u : ℝ ↦ (timeBump n).normed volume u * g (τ - u)) volume :=
      ((timeBump n).continuous_normed.mul (hg.comp (continuous_const.sub continuous_id))
        ).integrable_of_hasCompactSupport (timeBump n).hasCompactSupport_normed.mul_right
    have hint2 : Integrable (fun u : ℝ ↦ (timeBump n).normed volume u * g τ) volume :=
      (timeBump n).integrable_normed.mul_const (g τ)
    rw [timeMollConv, convolution_def]
    dsimp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [show g τ = ∫ u : ℝ, (timeBump n).normed volume u * g τ by
      rw [integral_mul_const, (timeBump n).integral_normed, one_mul], ← integral_sub hint1 hint2]
    calc |∫ u : ℝ, (timeBump n).normed volume u * g (τ - u) -
            (timeBump n).normed volume u * g τ|
        ≤ ∫ u : ℝ, |(timeBump n).normed volume u * (g (τ - u) - g τ)| := by
          simp_rw [← mul_sub]
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun u : ℝ ↦ (timeBump n).normed volume u * (g (τ - u) - g τ))
      _ ≤ ∫ u : ℝ, (timeBump n).normed volume u * δ₁ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            ((timeBump n).integrable_normed.mul_const δ₁) (Eventually.of_forall fun u ↦ by
              dsimp only
              by_cases hu : u ∈ Function.support ((timeBump n).normed volume)
              · rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs,
                  show (timeBump n).rOut = 1 / ((n : ℝ) + 1) by
                    simp [timeBump, ContDiffBump.rOut_shrinking]] at hu
                have hu1 : |u| < 1 := hu.trans (h1n.trans_le (min_le_right _ _))
                have hud : |u| < δ := hu.trans (h1n.trans_le (min_le_left _ _))
                have hτu : τ - u ∈ Set.Icc (s - 1) (t + 1) :=
                  ⟨by linarith [hτ.1, (abs_lt.mp hu1).2], by linarith [hτ.2, (abs_lt.mp hu1).1]⟩
                have hτm : τ ∈ Set.Icc (s - 1) (t + 1) :=
                  ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
                rw [abs_mul, abs_of_nonneg ((timeBump n).nonneg_normed u)]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [Real.dist_eq] using (huc (τ - u) hτu τ hτm
                    (by simpa [Real.dist_eq] using hud)).le) ((timeBump n).nonneg_normed u)
              · simp [Function.notMem_support.mp hu])
      _ = δ₁ := by rw [integral_mul_const, (timeBump n).integral_normed, one_mul]
  rw [Real.dist_eq, ← intervalIntegral.integral_sub
    ((continuous_timeMollConv n hg).intervalIntegrable s t) (hg.intervalIntegrable s t)]
  calc |∫ τ in s..t, timeMollConv n g τ - g τ|
      ≤ δ₁ * (t - s) := by
          rw [← abs_of_nonneg (sub_nonneg.mpr hst), ← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const (C := δ₁) fun τ hτ ↦ by
            rw [Real.norm_eq_abs]
            rw [Set.uIoc_of_le hst] at hτ
            exact h_unif τ (Set.Ioc_subset_Icc_self hτ)
    _ < ε := by
          rw [show δ₁ * (t - s) = (t - s) / (t - s + 1) * ε by simp [δ₁]; ring]
          exact mul_lt_of_lt_one_left hε ((div_lt_one (by linarith)).mpr (by linarith))

private def spaceMoll {d : ℕ} {k : DomainKind}
    (v : ℝ≥0 → DomainType d k → EuclideanDomain d) (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    EuclideanDomain d → EuclideanDomain d :=
  (spaceBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vClamped v T s

private theorem mollField_eq_integral_spaceMoll {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) (x : EuclideanDomain d) :
    mollField v T n τ x = ∫ s : ℝ, (timeBump n).normed volume s • spaceMoll v T n (τ - s) x := by
  have hint : Integrable (fun q : ℝ × EuclideanDomain d ↦
      mollKernel d n q • vClamped v T (τ - q.1) (x - q.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_mollKernel_smul ((continuous_vClamped hv T).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
  rw [mollField_eq, Measure.volume_eq_prod, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [mollKernel, mul_smul, integral_smul]; rfl

private theorem liftDiv_spaceMoll_bounds {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (s : ℝ) (x : EuclideanDomain d) :
    -bNegClamped v T s ≤ liftDiv (spaceMoll v T n s) x ∧
      liftDiv (spaceMoll v T n s) x ≤ bPosClamped v T s := by
  let L := (vClamped_lip_bound hv T).choose
  have hL := (vClamped_lip_bound hv T).choose_spec
  let ρ := (spaceBump d n).normed (volume : Measure (EuclideanDomain d))
  have hconv_coord : ∀ i : Fin d, (fun z ↦ (spaceMoll v T n s z).ofLp i) =
      ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y ↦ (vClamped v T s y).ofLp i := fun i ↦ by
    ext z
    have hint_z : Integrable (fun y ↦ ρ y • vClamped v T s (z - y)) volume :=
      ((spaceBump d n).continuous_normed.smul ((continuous_vClamped hv T).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))
      ).integrable_of_hasCompactSupport
        ((spaceBump d n).hasCompactSupport_normed.smul_right
          (f' := fun y ↦ vClamped v T s (z - y)))
    change coordCLM i ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vClamped v T s) z) = _
    rw [convolution_def, convolution_def]; dsimp only [ContinuousLinearMap.lsmul_apply]
    rw [← (coordCLM i).integral_comp_comm hint_z]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp)
  have hlip_i : ∀ i : Fin d, LipschitzWith L fun y ↦ (vClamped v T s y).ofLp i := fun i ↦
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, ← PiLp.sub_apply]
      exact (PiLp.norm_apply_le (vClamped v T s a - vClamped v T s b) i).trans
        (by simpa [dist_eq_norm] using (hL s).dist_le_mul a b)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (spaceMoll v T n s) :=
    (spaceBump d n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (spaceBump d n).contDiff_normed
      ((continuous_vClamped hv T).comp (continuous_const.prodMk continuous_id)).locallyIntegrable
  have hderiv_i : ∀ i : Fin d, (fderiv ℝ (spaceMoll v T n s) x (stdBasis i)).ofLp i =
      (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y ↦ lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) y (stdBasis i)) x := fun i ↦ by
    have hf2 : HasFDerivAt (fun z ↦ (spaceMoll v T n s z).ofLp i)
        ((coordCLM i).comp (fderiv ℝ (spaceMoll v T n s) x)) x :=
      (coordCLM i).hasFDerivAt.comp x ((hsmooth.differentiable (by simp)) x).hasFDerivAt
    rw [show (fderiv ℝ (spaceMoll v T n s) x (stdBasis i)).ofLp i =
      fderiv ℝ (fun z ↦ (spaceMoll v T n s z).ofLp i) x (stdBasis i) by rw [hf2.fderiv]; rfl,
      hconv_coord i]
    exact (hlip_i i).fderiv_normed_convolution_apply (spaceBump d n) x (stdBasis i)
  have hint_i : ∀ i : Fin d, Integrable (fun y ↦
      ρ y * lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i)) volume :=
    fun i ↦ ((spaceBump d n).integrable_normed.abs.mul_const (L : ℝ)).mono'
      ((spaceBump d n).continuous_normed.aestronglyMeasurable.mul
        ((measurable_lineDeriv (hlip_i i).continuous
          ).aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [norm_stdBasis] using
          norm_lineDeriv_le_of_lipschitz ℝ (hlip_i i) (x₀ := x - y) (v := stdBasis i))
  have hsum_eq : liftDiv (spaceMoll v T n s) x =
      ∫ y : EuclideanDomain d, ρ y * ∑ i : Fin d,
        lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i) := by
    rw [liftDiv_eq_sum]
    simp_rw [hderiv_i, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by simp_rw [← Finset.mul_sum])
  have hae_sum : ∀ᵐ y ∂(volume : Measure (EuclideanDomain d)),
      -bNegClamped v T s ≤ ∑ i : Fin d,
        lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i) ∧
      ∑ i : Fin d, lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i) ≤
        bPosClamped v T s := by
    have hqmp := (Measure.measurePreserving_sub_left (volume : Measure (EuclideanDomain d))
      x).quasiMeasurePreserving
    filter_upwards [hqmp.ae (hL s).ae_differentiableAt,
      hqmp.ae (ae_liftDiv_velocityLift_bounds hv (min s (T : ℝ)))] with y hy_diff hy_div
    have hline : ∀ i : Fin d,
        lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i) =
          (fderiv ℝ (vClamped v T s) (x - y) (stdBasis i)).ofLp i := fun i ↦ by
      have hd : HasFDerivAt (fun z ↦ (vClamped v T s z).ofLp i)
          ((coordCLM i).comp (fderiv ℝ (vClamped v T s) (x - y))) (x - y) :=
        (coordCLM i).hasFDerivAt.comp (x - y) hy_diff.hasFDerivAt
      rw [hd.differentiableAt.lineDeriv_eq_fderiv, hd.fderiv]; rfl
    change -bNegClamped v T s ≤ liftDiv (vClamped v T s) (x - y) ∧
      liftDiv (vClamped v T s) (x - y) ≤ bPosClamped v T s at hy_div
    simpa only [liftDiv_eq_sum, hline] using hy_div
  have hint_const : ∀ c : ℝ, Integrable (fun y : EuclideanDomain d ↦ ρ y * c) volume := fun c ↦
    (spaceBump d n).integrable_normed.mul_const c
  have hint_prod : Integrable (fun y : EuclideanDomain d ↦ ρ y * ∑ i : Fin d,
      lineDeriv ℝ (fun z ↦ (vClamped v T s z).ofLp i) (x - y) (stdBasis i)) volume := by
    simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ fun i _ ↦ hint_i i
  rw [hsum_eq]; constructor
  · calc -bNegClamped v T s = ∫ y, ρ y * (-bNegClamped v T s) := by
          rw [integral_mul_const, (spaceBump d n).integral_normed, one_mul]
      _ ≤ _ := integral_mono_ae (hint_const _) hint_prod (hae_sum.mono fun y hy ↦
          mul_le_mul_of_nonneg_left hy.1 ((spaceBump d n).nonneg_normed y))
  · calc _ ≤ ∫ y, ρ y * bPosClamped v T s := integral_mono_ae hint_prod (hint_const _)
          (hae_sum.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy.2 ((spaceBump d n).nonneg_normed y))
      _ = bPosClamped v T s := by rw [integral_mul_const, (spaceBump d n).integral_normed, one_mul]

/-- Pointwise divergence bounds for `mollField v T n τ x` in terms of temporal bump
convolutions of `bNegClamped` and `bPosClamped`. -/
theorem liftDiv_mollField_bounds {d : ℕ} {k : DomainKind}
    {v : ℝ≥0 → DomainType d k → EuclideanDomain d} (hv : IsAdmissibleVelocity v)
    (T : ℝ≥0) (n : ℕ) (τ : ℝ) (x : EuclideanDomain d) :
    -timeMollConv n (bNegClamped v T) τ ≤ liftDiv (mollField v T n τ) x ∧
      liftDiv (mollField v T n τ) x ≤ timeMollConv n (bPosClamped v T) τ := by
  let L := (vClamped_lip_bound hv T).choose
  have hL := (vClamped_lip_bound hv T).choose_spec
  obtain ⟨M, hM⟩ := vClamped_norm_bound hv T
  let ρt := (timeBump n).normed (volume : Measure ℝ)
  let ρx := (spaceBump d n).normed (volume : Measure (EuclideanDomain d))
  have hsmooth_s : ∀ s : ℝ, ContDiff ℝ (⊤ : ℕ∞) (spaceMoll v T n s) := fun s ↦
    (spaceBump d n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (spaceBump d n).contDiff_normed
      ((continuous_vClamped hv T).comp (continuous_const.prodMk continuous_id)).locallyIntegrable
  let F : EuclideanDomain d → ℝ → EuclideanDomain d := fun z s ↦ ρt s • spaceMoll v T n (τ - s) z
  let F' : EuclideanDomain d → ℝ → (EuclideanDomain d →L[ℝ] EuclideanDomain d) :=
    fun z s ↦ ρt s • fderiv ℝ (spaceMoll v T n (τ - s)) z
  have hcont_sm : ∀ z, Continuous fun s ↦ spaceMoll v T n (τ - s) z := fun z ↦ by
    change Continuous fun s ↦ ∫ y, ρx y • vClamped v T (τ - s) (z - y)
    refine continuous_of_dominated (fun s ↦
      ((spaceBump d n).continuous_normed.smul ((continuous_vClamped hv T).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable)
      (fun s ↦ Eventually.of_forall fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg ((spaceBump d n).nonneg_normed y)]
        exact mul_le_mul_of_nonneg_left (hM _ _) ((spaceBump d n).nonneg_normed y))
      ((spaceBump d n).integrable_normed.mul_const M)
      (Eventually.of_forall fun y ↦
        (continuous_const (y := ρx y)).smul ((continuous_vClamped hv T).comp
          ((continuous_const.sub continuous_id).prodMk continuous_const)))
  let pre : EuclideanDomain d →
      (EuclideanDomain d →L[ℝ] EuclideanDomain d →L[ℝ] EuclideanDomain d) := fun y ↦
    ContinuousLinearMap.precompL (EuclideanDomain d)
      (ContinuousLinearMap.lsmul ℝ (E := EuclideanDomain d) ℝ) (fderiv ℝ ρx y)
  have hf_deriv_eq : ∀ s : ℝ, fderiv ℝ (spaceMoll v T n (τ - s)) x =
      ∫ y : EuclideanDomain d, pre y (vClamped v T (τ - s) (x - y)) := fun s ↦ by
    have hvc : Continuous (vClamped v T (τ - s)) :=
      (continuous_vClamped hv T).comp (continuous_const.prodMk continuous_id)
    have hfd :=
      ((spaceBump d n).hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ (E := EuclideanDomain d) ℝ)
        (μ := (volume : Measure (EuclideanDomain d)))
      ((spaceBump d n).contDiff_normed (μ := volume) (n := 1))
      (hvc.locallyIntegrable (μ := volume)) x
    change fderiv ℝ (ρx ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] vClamped v T (τ - s)) x = _
    rw [hfd.fderiv, convolution_def]
  have hcont_fderiv : Continuous fun s ↦ fderiv ℝ (spaceMoll v T n (τ - s)) x := by
    simp_rw [hf_deriv_eq]
    have hpre_c : Continuous pre :=
      ((ContinuousLinearMap.lsmul ℝ (E := EuclideanDomain d) ℝ).precompL
        (EuclideanDomain d)).continuous.comp
        (((spaceBump d n).contDiff_normed (μ := volume) (n := 1)).continuous_fderiv one_ne_zero)
    have hpre_cs : HasCompactSupport pre :=
      ((spaceBump d n).hasCompactSupport_normed.fderiv ℝ).comp_left (map_zero _)
    refine continuous_of_dominated (fun s ↦ ?_) (fun s ↦ Eventually.of_forall fun y ↦ ?_)
      ((hpre_c.norm.integrable_of_hasCompactSupport hpre_cs.norm).mul_const (max M 0))
      (Eventually.of_forall fun y ↦ ?_)
    · exact (hpre_c.clm_apply ((continuous_vClamped hv T).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id)))).aestronglyMeasurable
    · exact ((pre y).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((hM _ _).trans (le_max_left M 0)) (norm_nonneg _))
    · exact (pre y).continuous.comp ((continuous_vClamped hv T).comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))
  have hF_deriv : HasFDerivAt (mollField v T n τ) (∫ s : ℝ, F' x s) x := by
    rw [show mollField v T n τ = fun z ↦ ∫ s : ℝ, F z s from
      funext (mollField_eq_integral_spaceMoll hv T n τ)]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) univ_mem
      (Eventually.of_forall fun z ↦
        ((timeBump n).continuous_normed.smul (hcont_sm z)).aestronglyMeasurable)
      (((timeBump n).continuous_normed.smul (hcont_sm x)).integrable_of_hasCompactSupport
        ((timeBump n).hasCompactSupport_normed.smul_right
          (f' := fun s ↦ spaceMoll v T n (τ - s) x)))
      ((timeBump n).continuous_normed.smul hcont_fderiv).aestronglyMeasurable
      (Eventually.of_forall fun s z _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg ((timeBump n).nonneg_normed s)]
        exact mul_le_mul_of_nonneg_left
          (norm_fderiv_le_of_lipschitz ℝ ((hL (τ - s)).normed_convolution (spaceBump d n)))
          ((timeBump n).nonneg_normed s))
      ((timeBump n).integrable_normed.mul_const (L : ℝ))
      (Eventually.of_forall fun s z _ ↦
        (((hsmooth_s (τ - s)).differentiable (by simp) z).hasFDerivAt).const_smul (ρt s))
  have hint_F' : Integrable (fun s : ℝ ↦ F' x s) volume :=
    ((timeBump n).continuous_normed.smul hcont_fderiv).integrable_of_hasCompactSupport
      ((timeBump n).hasCompactSupport_normed.smul_right
        (f' := fun s ↦ fderiv ℝ (spaceMoll v T n (τ - s)) x))
  have hint_div : Integrable (fun s : ℝ ↦ ρt s * liftDiv (spaceMoll v T n (τ - s)) x) volume := by
    refine ((timeBump n).integrable_normed.mul_const (d * (L : ℝ))).mono' ?_
      (Eventually.of_forall fun s ↦ by
        dsimp only [ρt]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((timeBump n).nonneg_normed s)]
        exact mul_le_mul_of_nonneg_left (abs_liftDiv_le_of_lipschitzWith
          ((hL (τ - s)).normed_convolution (spaceBump d n)) x) ((timeBump n).nonneg_normed s))
    simp_rw [liftDiv_eq_sum]
    exact ((timeBump n).continuous_normed.mul
      (continuous_finsetSum Finset.univ fun i _ ↦ (coordCLM i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanDomain d) (stdBasis i)).continuous.comp
          hcont_fderiv))).aestronglyMeasurable
  have hdiv_eq : liftDiv (mollField v T n τ) x =
      ∫ s : ℝ, ρt s * liftDiv (spaceMoll v T n (τ - s)) x := by
    rw [liftDiv_eq_sum, hF_deriv.fderiv]
    have hterm : ∀ i : Fin d, ((∫ s : ℝ, F' x s) (stdBasis i)).ofLp i =
        ∫ s : ℝ, ρt s * (fderiv ℝ (spaceMoll v T n (τ - s)) x (stdBasis i)).ofLp i := fun i ↦ by
      rw [ContinuousLinearMap.integral_apply hint_F' (stdBasis i)]
      exact ((coordCLM i).integral_comp_comm
        ((ContinuousLinearMap.apply ℝ (EuclideanDomain d) (stdBasis i)).integrable_comp
          hint_F')).symm
    have hint_term : ∀ i : Fin d, Integrable (fun s : ℝ ↦
        ρt s * (fderiv ℝ (spaceMoll v T n (τ - s)) x (stdBasis i)).ofLp i) volume := fun i ↦
      ((timeBump n).continuous_normed.mul ((coordCLM i).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanDomain d) (stdBasis i)).continuous.comp
          hcont_fderiv))).integrable_of_hasCompactSupport
        ((timeBump n).hasCompactSupport_normed.mul_right)
    simp_rw [hterm]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      simp_rw [liftDiv_eq_sum, Finset.mul_sum])
  have hint_pos : Integrable (fun s : ℝ ↦ ρt s * bPosClamped v T (τ - s)) volume :=
    ((timeBump n).continuous_normed.mul ((continuous_bPosClamped hv T).comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((timeBump n).hasCompactSupport_normed.mul_right)
  have hint_neg : Integrable (fun s : ℝ ↦ ρt s * (-bNegClamped v T (τ - s))) volume :=
    ((timeBump n).continuous_normed.mul ((continuous_bNegClamped hv T).comp
      (continuous_const.sub continuous_id)).neg).integrable_of_hasCompactSupport
      ((timeBump n).hasCompactSupport_normed.mul_right)
  rw [hdiv_eq]; constructor
  · have hconv : -timeMollConv n (bNegClamped v T) τ =
        ∫ s : ℝ, ρt s * (-bNegClamped v T (τ - s)) := by
      rw [timeMollConv, convolution_def, ← integral_neg]; simp [ρt, mul_neg]
    rw [hconv]
    exact integral_mono hint_neg hint_div fun s ↦
      mul_le_mul_of_nonneg_left (liftDiv_spaceMoll_bounds hv T n (τ - s) x).1
        ((timeBump n).nonneg_normed s)
  · have hconv : timeMollConv n (bPosClamped v T) τ =
        ∫ s : ℝ, ρt s * bPosClamped v T (τ - s) := by
      rw [timeMollConv, convolution_def]; rfl
    rw [hconv]
    exact integral_mono hint_div hint_pos fun s ↦
      mul_le_mul_of_nonneg_left (liftDiv_spaceMoll_bounds hv T n (τ - s) x).2
        ((timeBump n).nonneg_normed s)

end Papers.arxiv_2501_18026

end
