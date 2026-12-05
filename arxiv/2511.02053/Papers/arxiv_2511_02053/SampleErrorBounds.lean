module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.ConcentrationBounds
public import Papers.arxiv_2511_02053.EmpiricalNormalBounds
public import Papers.arxiv_2511_02053.EmpiricalRepresenter
public import Papers.arxiv_2511_02053.PopulationSpectrumAndRisk

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Finite-Sample Concentration and Noise-Free Sample Error Bounds

This module formalizes Appendix B Theorems B.2–B.3 (`\label{appendix:finitesample}`, lines
1622–1708) of Jinchao Feng, Charles Kulick, and Sui Tang, *Data-driven Learning of Interaction
Laws in Multispecies Particle Systems with Gaussian Processes: Convergence Theory and Applications*
(`arXiv:2511.02053v1`), under standard Lean axioms. Theorem 5 / B.4, Theorem 6, and Theorem B.5
are formalized in `NoisySampleBounds.lean` and `ConvergenceAndVariance.lean`.

## Main declarations

* `Papers.arxiv_2511_02053.empNormalOp_sub_popNormalOp_bound`,
  `Papers.arxiv_2511_02053.empNormalOp_sub_popNormalOp_confidence`:
  Theorem B.2, finite-sample concentration of
  $\|B_M \boldsymbol{\varphi} - B \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}$.
* `Papers.arxiv_2511_02053.popRegularizedEstimator`,
  `Papers.arxiv_2511_02053.noiseFreeKRREstimator`,
  `Papers.arxiv_2511_02053.sampleErrConstH`,
  `Papers.arxiv_2511_02053.sampleErrConstParam`,
  `Papers.arxiv_2511_02053.noiseFreeSampleErrBound`,
  `Papers.arxiv_2511_02053.noiseFree_sample_error_confidence`:
  Theorem B.3, noise-free sample error bound for
  $\|(B_M + \Lambda)^{-1} B_M \boldsymbol{\varphi} -
  (B + \Lambda)^{-1} B \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}}$.

## Source correspondence

* Appendix B, Theorem B.2:
  `empNormOpBound`, `empNormalOp_sub_popNormalOp_bound`, `empNormalOp_sub_popNormalOp_confidence`.
* Appendix B, Theorem B.3:
  `popRegularizedEstimator`, `noiseFreeKRREstimator`, `norm_popRegularizedEstimator_le`,
  `noiseFreeKRREstimator_sub_popRegularizedEstimator`, `norm_empResolvent_apply_le`,
  `sampleErrConstH`, `sampleErrConstParam`, `noiseFreeSampleErrBound`,
  `noiseFree_sample_error_confidence`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_02053

/-! ### Operator bridges and Theorem B.2 -/

section SampleConcentration

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Identification between `empNormalOpOnFunc H (prodRKHSExtendZero φ)` and `empNormalOp`. -/
theorem empNormalOpOnFunc_prodRKHSExtendZero_eq_empNormalOp {M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (φ : ProdRKHS H) :
    empNormalOpOnFunc H (prodRKHSExtendZero φ) Xdata = empNormalOp Xdata φ := by
  refine WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq ↦ ?_)
  simp only [empNormalOpOnFunc_apply, trajNormalOpOnFunc_apply, stateNormalOpOnFunc_apply,
    empNormalOp_apply, Finset.smul_sum, smul_smul]
  have hscale :
      ((M : ℝ)⁻¹) * (((L : ℝ)⁻¹) * (((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹)) =
        ((L * M * totalAgents N₁ N₂ ^ 3 : ℝ)⁻¹) := by
    rw [← mul_inv, ← mul_inv]; congr 1; ring
  simp_rw [hscale]

private noncomputable def singleVecCLM {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (pq : SpeciesPair) : H pq →L[ℝ] ProdRKHS H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun pq' ↦ if h : pq' = pq then h ▸ v else 0
      map_add' := fun x y ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ by
        by_cases h : pq' = pq
        · subst h; simp
        · simp [h])
      map_smul' := fun c x ↦ WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ by
        by_cases h : pq' = pq
        · subst h; simp
        · simp [h]) }
    1 fun x ↦ by
      rw [one_mul, PiLp.norm_eq_of_L2, Finset.sum_eq_single pq]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma singleVecCLM_apply {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (pq pq' : SpeciesPair) (v : H pq) :
    singleVecCLM pq v pq' = if h : pq' = pq then h ▸ v else 0 := rfl

private lemma sum_singleVecCLM {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (ψ : ProdRKHS H) :
    ∑ pq : SpeciesPair, singleVecCLM pq (ψ pq) = ψ := by
  refine WithLp.ofLp_injective (2 : ℝ≥0∞) (funext fun pq' ↦ ?_)
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single pq']
  · simp [singleVecCLM_apply]
  · intro b _ hb; simp [singleVecCLM_apply, Ne.symm hb]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma stronglyMeasurable_stateNormalOpOnFunc_prodRKHSExtendZero
    (hR : 0 ≤ R) (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) (φ : ProdRKHS H) :
    StronglyMeasurable (stateNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) H
      (prodRKHSExtendZero φ)) := by
  have hφ_meas (pq : SpeciesPair) : Measurable (prodRKHSExtendZero φ pq) := by
    rw [show prodRKHSExtendZero φ pq = extendZero (φ pq) from
      funext fun r ↦ prodRKHSExtendZero_apply φ pq r]
    exact measurable_extendZero hR hker_cont pq (φ pq)
  have hcomp_meas (pq : SpeciesPair) :
      StronglyMeasurable
        (fun X : StateVec d N₁ N₂ ↦ stateNormalOpOnFunc H (prodRKHSExtendZero φ) X pq) := by
    simp_rw [stateNormalOpOnFunc_apply]
    have hsum_meas : StronglyMeasurable
        (fun X : StateVec d N₁ N₂ ↦ ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
          if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
            (∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'')) •
              extendZeroKer H pq (pairDist X i i')
          else 0) := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i _ ↦
        Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (AgentIdx N₁ N₂)) fun i' _ ↦ ?_
      split_ifs
      · refine StronglyMeasurable.smul ?_
          ((stronglyMeasurable_extendZeroKer hR hker_cont pq).comp_measurable
            (measurable_pairDist i i'))
        refine (Finset.measurable_sum Finset.univ fun i'' _ ↦ ?_).stronglyMeasurable
        exact ((hφ_meas _).comp (measurable_pairDist i i'')).mul
          ((Continuous.inner continuous_fst continuous_snd).measurable.comp
            ((measurable_dispVec i i').prodMk (measurable_dispVec i i'')))
      · exact stronglyMeasurable_const
    exact hsum_meas.const_smul ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹
  have heq : stateNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) H (prodRKHSExtendZero φ) =
      fun X ↦ ∑ pq : SpeciesPair,
        singleVecCLM pq (stateNormalOpOnFunc H (prodRKHSExtendZero φ) X pq) := by
    ext1 X; exact (sum_singleVecCLM _).symm
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun pq _ ↦
    (singleVecCLM pq).continuous.comp_stronglyMeasurable (hcomp_meas pq)

private lemma sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero_measure]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' s μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ae_mem_Icc_trajState_component {L : ℕ}
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (l : Fin L) :
    ∀ᵐ X ∂(μ₀.map (traj l)), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R := by
  have h1 : (trajStateMeasure μ₀ traj)
      {X | ¬ ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} = 0 := hsupp
  rw [trajStateMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top L)),
    sum_measure_apply', Finset.sum_eq_zero_iff] at h1
  exact h1 l (Finset.mem_univ l)

private lemma measurableSet_all_pairDist_mem_Icc' (R : ℝ) :
    MeasurableSet {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} := by
  have heq : {X : StateVec d N₁ N₂ | ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R} =
      ⋂ (i : AgentIdx N₁ N₂) (i' : AgentIdx N₁ N₂),
        (fun X ↦ pairDist X i i') ⁻¹' Set.Icc (0 : ℝ) R := by ext X; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun i' ↦
    measurableSet_Icc.preimage (measurable_pairDist i i')

private lemma ae_mem_Icc_hasLaw_traj {L : ℕ}
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xtraj : Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ l, HasLaw (fun ω ↦ Xtraj ω l) (μ₀.map (traj l)) P) :
    ∀ᵐ ω ∂P, ∀ l : Fin L, ∀ i i', pairDist (Xtraj ω l) i i' ∈ Set.Icc (0 : ℝ) R := by
  refine ae_all_iff.2 fun l ↦ ?_
  have h1 := ae_mem_Icc_trajState_component hsupp l
  rwa [← (hlaw l).map_eq,
    ae_map_iff (hlaw l).aemeasurable (measurableSet_all_pairDist_mem_Icc' R)] at h1

private lemma bddAbove_abs_prodRKHSExtendZero (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) (φ : ProdRKHS H) (pq : SpeciesPair) :
    BddAbove ((fun r ↦ |prodRKHSExtendZero φ pq r|) '' Set.Icc (0 : ℝ) R) :=
  bddAbove_abs_of_le (R := R) (fun pq' r _ ↦ by
    rw [prodRKHSExtendZero_apply]
    exact (abs_extendZero_le hR hκ pq' (φ pq') r).trans
      (mul_le_mul (le_maxKappa κ pq') (PiLp.norm_apply_le φ pq') (norm_nonneg _)
        (maxKappa_nonneg hR hκ))) pq

private lemma supNorm_prodRKHSExtendZero_nonneg' (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ) (φ : ProdRKHS H) :
    0 ≤ supNorm R (prodRKHSExtendZero φ) :=
  supNorm_nonneg hR (bddAbove_abs_prodRKHSExtendZero hR hκ φ)

omit [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ] in
/-- Trajectory-state probability measure witness from `0 < L` and flow-map measurability. -/
theorem isProbabilityMeasure_trajState {L : ℕ} (hL : 0 < L)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l)) :
    IsProbabilityMeasure (trajStateMeasure μ₀ traj) := by
  have : NeZero L := ⟨hL.ne'⟩
  exact isProbabilityMeasure_trajStateMeasure htraj

private lemma integrable_trajNormalOpOnFunc_prodRKHSExtendZero {L : ℕ}
    (hR : 0 ≤ R) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtraj : Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ l, HasLaw (fun ω ↦ Xtraj ω l) (μ₀.map (traj l)) P) :
    Integrable (fun ω ↦ trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω)) P := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  have hmeas_op := stronglyMeasurable_stateNormalOpOnFunc_prodRKHSExtendZero (d := d) (N₁ := N₁)
    (N₂ := N₂) hR hker_cont φ
  have haesm_traj :
      AEStronglyMeasurable (fun ω ↦ trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω)) P := by
    simp_rw [trajNormalOpOnFunc_def]
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      hmeas_op.aestronglyMeasurable.comp_aemeasurable (hlaw l).aemeasurable).const_smul
        ((L : ℝ)⁻¹)
  refine Integrable.of_bound haesm_traj
    (8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2) ?_
  filter_upwards [ae_mem_Icc_hasLaw_traj hsupp hlaw] with ω hω
  exact norm_trajNormalOpOnFunc_le hR hκ (bddAbove_abs_prodRKHSExtendZero hR hκ φ) hω

/-- Expectation of `trajNormalOpOnFunc H (prodRKHSExtendZero φ)` equals `popNormalOp φ`. -/
theorem integral_trajNormalOpOnFunc_prodRKHSExtendZero_eq_popNormalOp {L : ℕ}
    (hR : 0 ≤ R) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xtraj : Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ l, HasLaw (fun ω ↦ Xtraj ω l) (μ₀.map (traj l)) P) :
    ∫ ω, trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω) ∂P =
      @popNormalOp d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
        (isProbabilityMeasure_trajState hL htraj) hsupp φ := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hint_traj := integrable_trajNormalOpOnFunc_prodRKHSExtendZero
    hR hL hker_cont hκ htraj hsupp φ hlaw
  have hmeas_op := stronglyMeasurable_stateNormalOpOnFunc_prodRKHSExtendZero (d := d) (N₁ := N₁)
    (N₂ := N₂) hR hker_cont φ
  have hbdd := bddAbove_abs_prodRKHSExtendZero hR hκ φ
  refine ext_inner_left ℝ fun ψ ↦ ?_
  have hint_comm :
      ⟪ψ, ∫ ω, trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω) ∂P⟫_ℝ =
        ∫ ω, ⟪ψ, trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω)⟫_ℝ ∂P := by
    simpa only [innerSL_apply_apply] using ((innerSL ℝ ψ).integral_comp_comm hint_traj).symm
  rw [hint_comm]
  have h_pt (X : StateVec d N₁ N₂) :
      ⟪ψ, stateNormalOpOnFunc H (prodRKHSExtendZero φ) X⟫_ℝ =
        ((totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ i : AgentIdx N₁ N₂,
          inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i)
            (interactionForce (prodRKHSExtendZero φ) X i) := by
    rw [PiLp.inner_apply]
    have hterm (pq : SpeciesPair) :
        ⟪ψ pq, stateNormalOpOnFunc H (prodRKHSExtendZero φ) X pq⟫_ℝ =
          ((totalAgents N₁ N₂ : ℝ) ^ 3)⁻¹ *
            ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
              if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
                ∑ i'' : AgentIdx N₁ N₂,
                  prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
                    prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                    inner ℝ (dispVec X i i') (dispVec X i i'')
              else 0 := by
      rw [stateNormalOpOnFunc_apply, inner_smul_right, inner_sum]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun i' _ ↦ ?_
      split_ifs with h
      · rw [inner_smul_right, inner_extendZeroKer_right, Finset.sum_mul, h.1, h.2]
        refine Finset.sum_congr rfl fun i'' _ ↦ by
          rw [show (pq.1, pq.2) = pq from rfl, prodRKHSExtendZero_apply, prodRKHSExtendZero_apply]
          ring
      · simp
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type]
    have hsplit : (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
        if agentSpecies i = a ∧ agentSpecies i' = b then
          ∑ i'' : AgentIdx N₁ N₂,
            prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
              inner ℝ (dispVec X i i') (dispVec X i i'')
        else 0) =
        ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂, ∑ i'' : AgentIdx N₁ N₂,
          prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
            prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
            inner ℝ (dispVec X i i') (dispVec X i i'') := by
      calc (∑ a : Fin 2, ∑ b : Fin 2, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
            if agentSpecies i = a ∧ agentSpecies i' = b then
              ∑ i'' : AgentIdx N₁ N₂,
                prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
                  prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                  inner ℝ (dispVec X i i') (dispVec X i i'')
            else 0)
          = ∑ a : Fin 2, ∑ i : AgentIdx N₁ N₂, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂, _ :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ i : AgentIdx N₁ N₂, ∑ a : Fin 2, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂, _ :=
            Finset.sum_comm
        _ = ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂, _ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc (∑ a : Fin 2, ∑ b : Fin 2, ∑ i' : AgentIdx N₁ N₂, _)
                = ∑ a : Fin 2, ∑ i' : AgentIdx N₁ N₂, ∑ b : Fin 2, _ :=
                  Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              _ = ∑ i' : AgentIdx N₁ N₂, ∑ a : Fin 2, ∑ b : Fin 2, _ := Finset.sum_comm
              _ = ∑ i' : AgentIdx N₁ N₂, _ := by
                  refine Finset.sum_congr rfl fun i' _ ↦ ?_
                  rw [Finset.sum_eq_single (agentSpecies i)
                    (fun a _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
                    fun h ↦ (h (Finset.mem_univ _)).elim]
                  rw [Finset.sum_eq_single (agentSpecies i')
                    (fun b _ hb ↦ by simp [hb.symm])
                    fun h ↦ (h (Finset.mem_univ _)).elim]
                  simp
    rw [hsplit]
    have hrhs (i : AgentIdx N₁ N₂) :
        inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i)
          (interactionForce (prodRKHSExtendZero φ) X i) =
          ((totalAgents N₁ N₂ : ℝ)⁻¹ * (totalAgents N₁ N₂ : ℝ)⁻¹) *
            ∑ i' : AgentIdx N₁ N₂, ∑ i'' : AgentIdx N₁ N₂,
              prodRKHSExtendZero ψ (agentSpecies i, agentSpecies i') (pairDist X i i') *
                prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'') (pairDist X i i'') *
                inner ℝ (dispVec X i i') (dispVec X i i'') := by
      simp only [interactionForce_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        sum_inner, inner_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun i'' _ ↦ by ring
    simp_rw [hrhs, ← Finset.mul_sum]; ring
  have hint_l (l : Fin L) :
      Integrable (fun ω ↦ ⟪ψ, stateNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω l)⟫_ℝ) P := by
    have hcomp := (innerSL ℝ ψ).integrable_comp (by
      have h_map : Integrable (fun X ↦ stateNormalOpOnFunc H (prodRKHSExtendZero φ) X)
          (μ₀.map (traj l)) := by
        refine Integrable.of_bound hmeas_op.aestronglyMeasurable
          (8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2) ?_
        filter_upwards [ae_mem_Icc_trajState_component hsupp l] with X hX
        have h2 := norm_trajNormalOpOnFunc_le (Xtraj := fun _ : Fin 1 ↦ X) hR hκ hbdd
          (fun _ i i' ↦ hX i i')
        simpa [trajNormalOpOnFunc_def] using h2
      rw [← (hlaw l).map_eq] at h_map
      exact (integrable_map_measure h_map.aestronglyMeasurable (hlaw l).aemeasurable).1 h_map)
    simpa only [Function.comp_apply, innerSL_apply_apply] using hcomp
  calc ∫ ω, ⟪ψ, trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω)⟫_ℝ ∂P
      = ((L : ℝ)⁻¹) * ∑ l : Fin L,
          ∫ ω, ⟪ψ, stateNormalOpOnFunc H (prodRKHSExtendZero φ) (Xtraj ω l)⟫_ℝ ∂P := by
        simp_rw [trajNormalOpOnFunc_def, inner_smul_right, inner_sum]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦ hint_l l]
    _ = ((L : ℝ)⁻¹) * ∑ l : Fin L,
          ∫ X, ⟪ψ, stateNormalOpOnFunc H (prodRKHSExtendZero φ) X⟫_ℝ ∂(μ₀.map (traj l)) := by
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← (hlaw l).map_eq]
        exact (integral_map (hlaw l).aemeasurable
          ((innerSL ℝ ψ).continuous.comp_aestronglyMeasurable hmeas_op.aestronglyMeasurable)).symm
    _ = ∫ X, ⟪ψ, stateNormalOpOnFunc H (prodRKHSExtendZero φ) X⟫_ℝ ∂(trajStateMeasure μ₀ traj) := by
        rw [trajStateMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, smul_eq_mul,
          integral_finset_sum_measure' Finset.univ _ _ fun l _ ↦ ?_]
        refine Integrable.of_bound
          ((innerSL ℝ ψ).continuous.comp_aestronglyMeasurable hmeas_op.aestronglyMeasurable)
          (‖ψ‖ * (8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2)) ?_
        filter_upwards [ae_mem_Icc_trajState_component hsupp l] with X hX
        have h2 := norm_trajNormalOpOnFunc_le (Xtraj := fun _ : Fin 1 ↦ X) hR hκ hbdd
          (fun _ i i' ↦ hX i i')
        simp only [trajNormalOpOnFunc_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Nat.cast_one, inv_one, one_smul] at h2
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg ψ))
    _ = stateL2Inner (trajStateMeasure μ₀ traj)
          (fun X ↦ interactionForce (prodRKHSExtendZero ψ) X)
          (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
        simp_rw [h_pt, integral_const_mul]
        rw [integral_finsetSum Finset.univ fun i _ ↦ ?_]
        · rw [stateL2Inner_def]
        · exact ((integrable_norm_sq_interactionForce hR hker_cont hκ hsupp ψ i).add
            (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ i)).mono'
            ((Continuous.inner continuous_fst continuous_snd).comp_aestronglyMeasurable
              ((measurable_interactionForce hR hker_cont ψ i).aestronglyMeasurable.prodMk
                (measurable_interactionForce hR hker_cont φ i).aestronglyMeasurable))
            (Filter.Eventually.of_forall fun X ↦ by
              rw [Real.norm_eq_abs]
              calc |inner ℝ (interactionForce (prodRKHSExtendZero ψ) X i)
                      (interactionForce (prodRKHSExtendZero φ) X i)|
                  ≤ ‖interactionForce (prodRKHSExtendZero ψ) X i‖ *
                      ‖interactionForce (prodRKHSExtendZero φ) X i‖ := abs_real_inner_le_norm _ _
                _ ≤ ‖interactionForce (prodRKHSExtendZero ψ) X i‖ ^ 2 +
                      ‖interactionForce (prodRKHSExtendZero φ) X i‖ ^ 2 := by
                    nlinarith [sq_nonneg (‖interactionForce (prodRKHSExtendZero ψ) X i‖ -
                      ‖interactionForce (prodRKHSExtendZero φ) X i‖)])
    _ = ⟪ψ, @popNormalOp d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
        (isProbabilityMeasure_trajState hL htraj) hsupp φ⟫_ℝ :=
        (inner_popNormalOp_right hR hker_cont hκ hsupp ψ φ).symm

omit [∀ pq, CompleteSpace (H pq)] in
/-- Deviation bound RHS in Theorem B.2:
$\frac{32 \kappa_{\max} R^2 \|\boldsymbol{\varphi}\|_\infty \log(2/\delta)}{M} +
2\sqrt{2} \kappa_{\max} R \|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}
\sqrt{\frac{\log(2/\delta)}{M}}$. -/
noncomputable def empNormOpBound (κ : SpeciesPair → ℝ) (R : ℝ) (φ : ProdRKHS H) (M : ℕ)
    (ρ : Measure (StateVec d N₁ N₂)) (δ : ℝ) : ℝ :=
  (32 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * Real.log (2 / δ)) / M +
    2 * Real.sqrt 2 * maxKappa κ * R *
      Real.sqrt (weightedL2NormSq ρ (prodRKHSExtendZero φ)) *
      Real.sqrt (Real.log (2 / δ) / M)

omit [∀ pq, CompleteSpace (H pq)] in
/-- Unfolding equation for `empNormOpBound`. -/
theorem empNormOpBound_def (κ : SpeciesPair → ℝ) (R : ℝ) (φ : ProdRKHS H) (M : ℕ)
    (ρ : Measure (StateVec d N₁ N₂)) (δ : ℝ) :
    empNormOpBound (H := H) κ R φ M ρ δ =
      (32 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * Real.log (2 / δ)) / M +
        2 * Real.sqrt 2 * maxKappa κ * R *
          Real.sqrt (weightedL2NormSq ρ (prodRKHSExtendZero φ)) *
          Real.sqrt (Real.log (2 / δ) / M) := by
  unfold empNormOpBound; rfl

/-- **Theorem B.2 (`\label{decomp}`, failure probability)**: for independent trajectory samples
$\{\mathbf{X}^{(m)}\}_{m=1}^M$, $\|B_M \boldsymbol{\varphi} - B \boldsymbol{\varphi}\|$ exceeds
`empNormOpBound κ R φ M ρ δ` with probability at most $\delta$. -/
theorem empNormalOp_sub_popNormalOp_bound {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindep : iIndepFun Xdata P)
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    P.real {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
      ‖empNormalOp (fun m ↦ Xdata m ω) φ -
        @popNormalOp d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
          (isProbabilityMeasure_trajState hL htraj) hsupp φ‖} ≤ δ := by
  have : ∀ pq, SecondCountableTopology (H pq) := fun pq ↦
    secondCountableTopology_of_continuous_rkhsKer
      ((funext fun r ↦ rkhsKer_def H pq r) ▸ hker_cont pq)
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  let : MeasurableSpace (ProdRKHS H) := borel (ProdRKHS H)
  have : BorelSpace (ProdRKHS H) := ⟨rfl⟩
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup : 0 ≤ supNorm R (prodRKHSExtendZero φ) :=
    supNorm_prodRKHSExtendZero_nonneg' hR hκ φ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL_log : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ₀).2 (by linarith))
  let ξ : Fin M → Ω → ProdRKHS H :=
    fun m ω ↦ trajNormalOpOnFunc H (prodRKHSExtendZero φ) (Xdata m ω)
  have hmeas_state := stronglyMeasurable_stateNormalOpOnFunc_prodRKHSExtendZero (d := d) (N₁ := N₁)
    (N₂ := N₂) hR hker_cont φ
  have hmeas_trajOp :
      Measurable (trajNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) (L := L) H
        (prodRKHSExtendZero φ)) := by
    have htraj_eq :
        trajNormalOpOnFunc (d := d) (N₁ := N₁) (N₂ := N₂) (L := L) H
          (prodRKHSExtendZero φ) =
          fun X ↦ ((L : ℝ)⁻¹) • ∑ l : Fin L, stateNormalOpOnFunc H (prodRKHSExtendZero φ) (X l) :=
      funext fun X ↦ trajNormalOpOnFunc_def (H := H) (prodRKHSExtendZero φ) X
    rw [htraj_eq]
    exact ((Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      hmeas_state.comp_measurable (measurable_pi_apply l)).const_smul ((L : ℝ)⁻¹)).measurable
  have hξ_indep : iIndepFun ξ P :=
    hindep.comp (fun _ ↦ trajNormalOpOnFunc H (prodRKHSExtendZero φ)) (fun _ ↦ hmeas_trajOp)
  have hξ_meas (m : Fin M) : AEMeasurable (ξ m) P := by
    simp_rw [ξ, trajNormalOpOnFunc_def]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
      hmeas_state.measurable.comp_aemeasurable (hlaw m l).aemeasurable).const_smul ((L : ℝ)⁻¹)
  have hbdd := bddAbove_abs_prodRKHSExtendZero hR hκ φ
  have hξ_bound (m : Fin M) :
      ∀ᵐ ω ∂P, ‖ξ m ω‖ ≤ 8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2 := by
    filter_upwards [ae_mem_Icc_hasLaw_traj hsupp (hlaw m)] with ω hω
    exact norm_trajNormalOpOnFunc_le hR hκ hbdd hω
  have hφ_meas (pq : SpeciesPair) : Measurable (prodRKHSExtendZero φ pq) := by
    rw [show prodRKHSExtendZero φ pq = extendZero (φ pq) from
      funext fun r ↦ prodRKHSExtendZero_apply φ pq r]
    exact measurable_extendZero hR hker_cont pq (φ pq)
  have hφ_bdd : ∀ pq r, |prodRKHSExtendZero φ pq r| ≤ maxKappa κ * ‖φ‖ := fun pq r ↦ by
    rw [prodRKHSExtendZero_apply]
    exact (abs_extendZero_le hR hκ pq (φ pq) r).trans
      (mul_le_mul (le_maxKappa κ pq) (PiLp.norm_apply_le φ pq) (norm_nonneg _) hkmax)
  set W : ℝ := weightedL2NormSq (trajStateMeasure μ₀ traj) (prodRKHSExtendZero φ)
  have hW_nn : 0 ≤ W := by
    dsimp only [W]; rw [weightedL2NormSq_def]
    exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  set σ : ℝ := Real.sqrt (2 * Real.sqrt 2 * W * maxKappa κ ^ 2 * R ^ 2)
  have hσ_sq : σ ^ 2 = 2 * Real.sqrt 2 * W * maxKappa κ ^ 2 * R ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hξ_sq (m : Fin M) : ∫ ω, ‖ξ m ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
    rw [hσ_sq]
    exact integral_norm_sq_trajNormalOpOnFunc_le hN₁ hN₂ hR hL hker_cont hκ htraj hsupp
      hφ_meas hφ_bdd (hlaw m)
  have hbern := hilbert_bernstein_bound hM hξ_indep hξ_meas hξ_bound hξ_sq hδ₀ hδ₁
  have hsub :
      {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖} ⊆
      {ω | 4 * (8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2) *
            Real.log (2 / δ) / M +
          Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M) <
        ‖(M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hmean_eq :
        (M : ℝ)⁻¹ • ∑ m : Fin M, (ξ m ω - ∫ ω', ξ m ω' ∂P) =
          empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ := by
      have h_eq (m : Fin M) :
          ∫ ω', ξ m ω' ∂P =
            @popNormalOp d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
              (isProbabilityMeasure_trajState hL htraj) hsupp φ :=
        integral_trajNormalOpOnFunc_prodRKHSExtendZero_eq_popNormalOp hR hL hker_cont hκ htraj
          hsupp φ (hlaw m)
      simp_rw [Finset.sum_sub_distrib, smul_sub, h_eq]
      rw [← empNormalOpOnFunc_prodRKHSExtendZero_eq_empNormalOp, empNormalOpOnFunc_def]
      congr 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hM_pos.ne', one_smul]
    rw [hmean_eq]
    have hfirst :
        4 * (8 * maxKappa κ * supNorm R (prodRKHSExtendZero φ) * R ^ 2) *
          Real.log (2 / δ) / M =
        (32 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * Real.log (2 / δ)) / M := by
      ring
    have hsecond :
        Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M) ≤
          2 * Real.sqrt 2 * maxKappa κ * R * Real.sqrt W * Real.sqrt (Real.log (2 / δ) / M) := by
      have hrhs_nn : 0 ≤
          2 * Real.sqrt 2 * maxKappa κ * R * Real.sqrt W * Real.sqrt (Real.log (2 / δ) / M) := by
        positivity
      have hsq_le :
          2 * σ ^ 2 * Real.log (2 / δ) / M ≤
            (2 * Real.sqrt 2 * maxKappa κ * R * Real.sqrt W *
              Real.sqrt (Real.log (2 / δ) / M)) ^ 2 := by
        rw [hσ_sq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt zero_le_two, Real.sq_sqrt hW_nn, Real.sq_sqrt (by positivity)]
        have hsqrt2_le : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
        have hfac : 0 ≤ W * maxKappa κ ^ 2 * R ^ 2 * (Real.log (2 / δ) / M) := by positivity
        calc 2 * (2 * Real.sqrt 2 * W * maxKappa κ ^ 2 * R ^ 2) * Real.log (2 / δ) / M
            = (4 * Real.sqrt 2) * (W * maxKappa κ ^ 2 * R ^ 2 * (Real.log (2 / δ) / M)) := by ring
          _ ≤ 8 * (W * maxKappa κ ^ 2 * R ^ 2 * (Real.log (2 / δ) / M)) := by nlinarith
          _ = 2 ^ 2 * 2 * maxKappa κ ^ 2 * R ^ 2 * W * (Real.log (2 / δ) / M) := by ring
      calc Real.sqrt (2 * σ ^ 2 * Real.log (2 / δ) / M)
          ≤ Real.sqrt ((2 * Real.sqrt 2 * maxKappa κ * R * Real.sqrt W *
              Real.sqrt (Real.log (2 / δ) / M)) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = 2 * Real.sqrt 2 * maxKappa κ * R * Real.sqrt W * Real.sqrt (Real.log (2 / δ) / M) :=
            Real.sqrt_sq hrhs_nn
    rw [empNormOpBound_def] at hω
    linarith
  exact (measureReal_mono hsub).trans hbern

/-- **Theorem B.2 (`\label{decomp}`, confidence form)**: with probability at least $1 - \delta$,
$\|B_M \boldsymbol{\varphi} - B \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}} \le
\frac{32 \kappa_{\max} R^2 \|\boldsymbol{\varphi}\|_\infty \log(2/\delta)}{M} +
2\sqrt{2}\kappa_{\max} R \|\boldsymbol{\varphi}\|_{L^2(\tilde\rho_T^L)}
\sqrt{\frac{\log(2/\delta)}{M}}$. -/
theorem empNormalOp_sub_popNormalOp_confidence {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindep : iIndepFun Xdata P)
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω |
      ‖empNormalOp (fun m ↦ Xdata m ω) φ -
        @popNormalOp d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
          (isProbabilityMeasure_trajState hL htraj) hsupp φ‖ ≤
        empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ} := by
  have : ∀ pq, SecondCountableTopology (H pq) := fun pq ↦
    secondCountableTopology_of_continuous_rkhsKer
      ((funext fun r ↦ rkhsKer_def H pq r) ▸ hker_cont pq)
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  let : MeasurableSpace (ProdRKHS H) := borel (ProdRKHS H)
  have : BorelSpace (ProdRKHS H) := ⟨rfl⟩
  have hmeas_state := stronglyMeasurable_stateNormalOpOnFunc_prodRKHSExtendZero (d := d) (N₁ := N₁)
    (N₂ := N₂) hR hker_cont φ
  have hmeas_emp : AEMeasurable (fun ω ↦ empNormalOp (fun m ↦ Xdata m ω) φ) P := by
    have heq : (fun ω ↦ empNormalOp (fun m ↦ Xdata m ω) φ) =
        fun ω ↦ ((M : ℝ)⁻¹) • ∑ m : Fin M, ((L : ℝ)⁻¹) • ∑ l : Fin L,
          stateNormalOpOnFunc H (prodRKHSExtendZero φ) (Xdata m ω l) := by
      ext ω
      rw [← empNormalOpOnFunc_prodRKHSExtendZero_eq_empNormalOp, empNormalOpOnFunc_def]
      simp_rw [trajNormalOpOnFunc_def]
    rw [heq]
    exact (Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦
      (Finset.aemeasurable_fun_sum Finset.univ fun l _ ↦
        hmeas_state.measurable.comp_aemeasurable (hlaw m l).aemeasurable).const_smul
          ((L : ℝ)⁻¹)).const_smul ((M : ℝ)⁻¹)
  have hmeas_norm : AEMeasurable (fun ω ↦
      ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖) P :=
    (hmeas_emp.sub aemeasurable_const).norm
  have hnull : NullMeasurableSet {ω |
      empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖} P :=
    hmeas_norm.nullMeasurable measurableSet_Ioi
  have hcompl : {ω | ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖ ≤
      empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ} =
      {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖}ᶜ := by
    ext ω; simp [not_lt]
  have hadd : P {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖} +
      P {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖}ᶜ = 1 := by
    rw [measure_add_measure_compl₀ hnull, measure_univ]
  have hreal : P.real {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖} +
      P.real {ω | empNormOpBound κ R φ M (trajStateMeasure μ₀ traj) δ <
        ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖}ᶜ = 1 := by
    simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      hadd, ENNReal.toReal_one]
  rw [hcompl]
  linarith [empNormalOp_sub_popNormalOp_bound hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp φ
    hindep hlaw hδ₀ hδ₁]

end SampleConcentration

/-! ### Noise-free sample error bound (Theorem B.3 `\label{sampleerror}`) -/

section NoiseFreeSampleError

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Infinite-data Tikhonov-regularized estimator
$\boldsymbol{\varphi}_{\prod_{p,q}\mathcal{H}_{K^{pq}}}^{\lambda, \infty} =
(B + \Lambda)^{-1} B \boldsymbol{\varphi}$. -/
noncomputable def popRegularizedEstimator (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (lam : SpeciesPair → ℝ) (φ : ProdRKHS H) : ProdRKHS H :=
  Ring.inverse (popNormalOp hR hker_cont hκ hsupp + diagPenaltyOp (H := H) lam)
    (popNormalOp hR hker_cont hκ hsupp φ)

/-- Unfolding equation for `popRegularizedEstimator`. -/
theorem popRegularizedEstimator_def (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (lam : SpeciesPair → ℝ) (φ : ProdRKHS H) :
    popRegularizedEstimator hR hker_cont hκ hsupp lam φ =
      Ring.inverse (popNormalOp hR hker_cont hκ hsupp + diagPenaltyOp (H := H) lam)
        (popNormalOp hR hker_cont hκ hsupp φ) := by
  unfold popRegularizedEstimator; rfl

/-- Defining normal equation $(B + \Lambda)\boldsymbol{\varphi}^{\lambda, \infty} =
B\boldsymbol{\varphi}$ when $\lambda^{pq} > 0$. -/
theorem popRegularizedEstimator_normalEq (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (φ : ProdRKHS H) :
    (popNormalOp hR hker_cont hκ hsupp + diagPenaltyOp (H := H) lam)
        (popRegularizedEstimator hR hker_cont hκ hsupp lam φ) =
      popNormalOp hR hker_cont hκ hsupp φ := by
  have hunit := isUnit_popNormalOp_add_diagPenaltyOp hR hker_cont hκ hsupp hlam
  change ((popNormalOp hR hker_cont hκ hsupp + diagPenaltyOp (H := H) lam) *
    Ring.inverse (popNormalOp hR hker_cont hκ hsupp + diagPenaltyOp (H := H) lam))
    (popNormalOp hR hker_cont hκ hsupp φ) = popNormalOp hR hker_cont hκ hsupp φ
  rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]

/-- Noise-free empirical KRR estimator $(B_M + \Lambda)^{-1} B_M \boldsymbol{\varphi}$. -/
noncomputable def noiseFreeKRREstimator {M L : ℕ}
    (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (φ : ProdRKHS H) : ProdRKHS H :=
  Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
    (empNormalOp (H := H) Xdata φ)

/-- Unfolding equation for `noiseFreeKRREstimator`. -/
theorem noiseFreeKRREstimator_def {M L : ℕ}
    (lam : SpeciesPair → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (φ : ProdRKHS H) :
    noiseFreeKRREstimator (H := H) lam Xdata φ =
      Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (empNormalOp (H := H) Xdata φ) := by
  unfold noiseFreeKRREstimator; rfl

/-- Defining normal equation $(B_M + \Lambda)\tilde{\boldsymbol{\varphi}}^{\lambda, M} =
B_M \boldsymbol{\varphi}$ when $\lambda^{pq} > 0$. -/
theorem noiseFreeKRREstimator_normalEq {M L : ℕ}
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (φ : ProdRKHS H) :
    (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (noiseFreeKRREstimator lam Xdata φ) =
      empNormalOp (H := H) Xdata φ := by
  have hunit := isUnit_empNormalOp_add_empDiagPenaltyOp (H := H) Xdata hlam
  change ((empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) *
    Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam))
    (empNormalOp (H := H) Xdata φ) = empNormalOp (H := H) Xdata φ
  rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]

/-- Resolvent bound $\|(B_M + \Lambda)^{-1} v\| \le \lambda_{\min}^{-1} \|v\|$. -/
theorem norm_empResolvent_apply_le {M L : ℕ}
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (v : ProdRKHS H) :
    ‖Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) v‖ ≤
      (minLambda lam)⁻¹ * ‖v‖ := by
  have hc_pos : 0 < minLambda lam := minLambda_pos hlam
  set u := Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) v
  have hu_eq : (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) u = v := by
    have hunit := isUnit_empNormalOp_add_empDiagPenaltyOp (H := H) Xdata hlam
    change ((empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam) *
      Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)) v = v
    rw [Ring.mul_inverse_cancel _ hunit, one_apply_eq_self]
  have hcoerc : minLambda lam * ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    rw [← hu_eq, add_apply, inner_add_right]
    have h1 : 0 ≤ ⟪u, empNormalOp (H := H) Xdata u⟫_ℝ := by
      rw [real_inner_comm]; exact (empNormalOp_isPositive Xdata).inner_nonneg_left u
    have h2 : minLambda lam * ‖u‖ ^ 2 ≤ ⟪u, empDiagPenaltyOp (H := H) lam u⟫_ℝ := by
      rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun pq _ ↦ ?_
      simp only [empDiagPenaltyOp_apply, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (minLambda_le lam pq) (sq_nonneg _)
    linarith
  by_cases hu0 : u = 0
  · rw [hu0, norm_zero]; exact mul_nonneg (inv_nonneg.2 hc_pos.le) (norm_nonneg _)
  · have hmul : minLambda lam * ‖u‖ ≤ ‖v‖ := by
      refine le_of_mul_le_mul_right (by
        calc minLambda lam * ‖u‖ * ‖u‖ = minLambda lam * ‖u‖ ^ 2 := by ring
          _ ≤ ⟪u, v⟫_ℝ := hcoerc
          _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
          _ = ‖v‖ * ‖u‖ := mul_comm _ _) (norm_pos_iff.2 hu0)
    exact (le_inv_mul_iff₀ hc_pos).2 hmul

/-- Second-order resolvent decomposition:
$(B_M + \Lambda)^{-1} B_M \boldsymbol{\varphi} - (B + \Lambda)^{-1} B \boldsymbol{\varphi} =
(B_M + \Lambda)^{-1}(B_M \boldsymbol{\varphi} - B \boldsymbol{\varphi}) +
(B_M + \Lambda)^{-1}((B - B_M)\boldsymbol{\varphi}^{\lambda, \infty})$. -/
theorem noiseFreeKRREstimator_sub_popRegularizedEstimator {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (φ : ProdRKHS H) :
    noiseFreeKRREstimator lam Xdata φ -
        popRegularizedEstimator hR hker_cont hκ hsupp lam φ =
      Ring.inverse (empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam)
        (empNormalOp Xdata φ - popNormalOp hR hker_cont hκ hsupp φ +
          (popNormalOp hR hker_cont hκ hsupp
              (popRegularizedEstimator hR hker_cont hκ hsupp lam φ) -
            empNormalOp Xdata
              (popRegularizedEstimator hR hker_cont hκ hsupp lam φ))) := by
  set T_M := empNormalOp (H := H) Xdata + empDiagPenaltyOp (H := H) lam
  set B_M := empNormalOp (H := H) Xdata
  set B := popNormalOp hR hker_cont hκ hsupp
  set Λ := empDiagPenaltyOp (H := H) lam
  set φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp lam φ
  have hunit := isUnit_empNormalOp_add_empDiagPenaltyOp (H := H) Xdata hlam
  have hΛ_eq : Λ = diagPenaltyOp (H := H) lam := by ext ψ pq; simp [Λ]
  have hT_M_diff :
      T_M (noiseFreeKRREstimator lam Xdata φ - φ_inf) =
        B_M φ - B φ + (B φ_inf - B_M φ_inf) := by
    rw [map_sub, noiseFreeKRREstimator_normalEq hlam Xdata φ]
    have h2 : B φ_inf + Λ φ_inf = B φ := by
      have h := popRegularizedEstimator_normalEq hR hker_cont hκ hsupp hlam φ
      rw [← hΛ_eq] at h
      simpa [add_comm] using h
    have h1 : T_M φ_inf = B_M φ_inf + Λ φ_inf := rfl
    calc B_M φ - T_M φ_inf
        = B_M φ - (B_M φ_inf + Λ φ_inf) := by rw [h1]
      _ = B_M φ - (B φ_inf + Λ φ_inf) + (B φ_inf - B_M φ_inf) := by abel
      _ = B_M φ - B φ + (B φ_inf - B_M φ_inf) := by rw [h2]
  rw [← hT_M_diff]
  have hid : Ring.inverse T_M (T_M (noiseFreeKRREstimator lam Xdata φ - φ_inf)) =
      noiseFreeKRREstimator lam Xdata φ - φ_inf := by
    change ((Ring.inverse T_M * T_M) (noiseFreeKRREstimator lam Xdata φ - φ_inf)) = _
    rw [Ring.inverse_mul_cancel _ hunit, one_apply_eq_self]
  exact hid.symm

omit [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ] in
/-- Coercivity-dependent constant $C_{\prod_{p,q}\mathcal{H}_{K^{pq}}} =
2\sqrt{\frac{2}{c_{\min}}} + 1$ in Theorem B.3. -/
noncomputable def sampleErrConstH (c : SpeciesPair → ℝ) : ℝ :=
  2 * Real.sqrt (2 / minCoercivity c) + 1

omit [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ] in
/-- Unfolding equation for `sampleErrConstH`. -/
theorem sampleErrConstH_def (c : SpeciesPair → ℝ) :
    sampleErrConstH c = 2 * Real.sqrt (2 / minCoercivity c) + 1 := by
  unfold sampleErrConstH; rfl

omit [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ] in
/-- Kernel/parameter constant $C_{\kappa, R, \lambda} = 8 \kappa_{\max} R +
4 \sqrt{\lambda_{\min}}$ in Theorem B.3. -/
noncomputable def sampleErrConstParam (κ : SpeciesPair → ℝ) (R : ℝ)
    (lam : SpeciesPair → ℝ) : ℝ :=
  8 * maxKappa κ * R + 4 * Real.sqrt (minLambda lam)

omit [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ] in
/-- Unfolding equation for `sampleErrConstParam`. -/
theorem sampleErrConstParam_def (κ : SpeciesPair → ℝ) (R : ℝ) (lam : SpeciesPair → ℝ) :
    sampleErrConstParam κ R lam = 8 * maxKappa κ * R + 4 * Real.sqrt (minLambda lam) := by
  unfold sampleErrConstParam; rfl

omit [∀ pq, CompleteSpace (H pq)] in
/-- Noise-free sample error bound in Theorem B.3:
$\frac{8 \kappa_{\max} R^2 \|\boldsymbol{\varphi}\|_\infty \sqrt{2\log(4/\delta)}}
{\sqrt{M}\lambda_{\min}} \left(C_{\prod_{p,q}\mathcal{H}_{K^{pq}}} +
\frac{C_{\kappa, R, \lambda} \sqrt{2\log(4/\delta)}}{\sqrt{M\lambda_{\min}}}\right)$. -/
noncomputable def noiseFreeSampleErrBound (κ c : SpeciesPair → ℝ) (R : ℝ)
    (lam : SpeciesPair → ℝ) (φ : ProdRKHS H) (M : ℕ) (δ : ℝ) : ℝ :=
  (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
      Real.sqrt (2 * Real.log (4 / δ)) / (Real.sqrt M * minLambda lam)) *
    (sampleErrConstH c +
      sampleErrConstParam κ R lam * Real.sqrt (2 * Real.log (4 / δ)) /
        Real.sqrt (M * minLambda lam))

omit [∀ pq, CompleteSpace (H pq)] in
/-- Unfolding equation for `noiseFreeSampleErrBound`. -/
theorem noiseFreeSampleErrBound_def (κ c : SpeciesPair → ℝ) (R : ℝ)
    (lam : SpeciesPair → ℝ) (φ : ProdRKHS H) (M : ℕ) (δ : ℝ) :
    noiseFreeSampleErrBound κ c R lam φ M δ =
      (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
          Real.sqrt (2 * Real.log (4 / δ)) / (Real.sqrt M * minLambda lam)) *
        (sampleErrConstH c +
          sampleErrConstParam κ R lam * Real.sqrt (2 * Real.log (4 / δ)) /
            Real.sqrt (M * minLambda lam)) := by
  unfold noiseFreeSampleErrBound; rfl

/-- A priori norm and $L^2(\rho_{\mathbf{X}})$ bounds for `popRegularizedEstimator`
(`eq1`–`eq3`, lines 1675–1692). -/
theorem norm_popRegularizedEstimator_le (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (φ : ProdRKHS H) :
    let φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp lam φ
    ‖φ_inf‖ ≤ (Real.sqrt (minLambda lam))⁻¹ *
        Real.sqrt (stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X)) ∧
      stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ_inf) X) ≤
        stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
  intro φ_inf
  set B := popNormalOp hR hker_cont hκ hsupp
  set Λ := diagPenaltyOp (H := H) lam
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  have hnormal := popRegularizedEstimator_normalEq hR hker_cont hκ hsupp hlam φ
  have hinner : ⟪φ_inf, (B + Λ) φ_inf⟫_ℝ = ⟪φ_inf, B φ⟫_ℝ := by rw [hnormal]
  rw [add_apply, inner_add_right, inner_popNormalOp_self,
    inner_diagPenaltyOp_right, inner_popNormalOp_right] at hinner
  set a := Real.sqrt (stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ_inf) X))
  set b := Real.sqrt (stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X))
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ_inf) X) := by
    refine Real.sq_sqrt ?_
    rw [← inner_popNormalOp_self hR hker_cont hκ hsupp φ_inf, real_inner_comm]
    exact (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left φ_inf
  have hb_sq : b ^ 2 = stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
    refine Real.sq_sqrt ?_
    rw [← inner_popNormalOp_self hR hker_cont hκ hsupp φ, real_inner_comm]
    exact (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left φ
  have hcs : stateL2Inner ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ_inf) X)
      (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤ a * b := by
    have hcs_sq := stateL2Inner_sq_le
      (fun i ↦ (measurable_interactionForce hR hker_cont φ_inf i).aestronglyMeasurable)
      (fun i ↦ (measurable_interactionForce hR hker_cont φ i).aestronglyMeasurable)
      (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ_inf)
      (integrable_norm_sq_interactionForce hR hker_cont hκ hsupp φ)
    rw [← ha_sq, ← hb_sq, ← mul_pow] at hcs_sq
    exact (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg ha_nn hb_nn)).2
  have hΛ_ge :
      minLambda lam * ‖φ_inf‖ ^ 2 ≤ ∑ pq : SpeciesPair, lam pq * ⟪φ_inf pq, φ_inf pq⟫_ℝ := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (minLambda_le lam pq) (sq_nonneg _)
  have ha_le_b : a ≤ b := by
    have hpen_nn : 0 ≤ ∑ pq : SpeciesPair, lam pq * ⟪φ_inf pq, φ_inf pq⟫_ℝ :=
      Finset.sum_nonneg fun pq _ ↦ mul_nonneg (hlam pq).le real_inner_self_nonneg
    nlinarith [sq_nonneg (a - b)]
  refine ⟨?_, by rw [← ha_sq, ← hb_sq]; exact pow_le_pow_left₀ ha_nn ha_le_b 2⟩
  have hnorm_sq : minLambda lam * ‖φ_inf‖ ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsq_lhs : (Real.sqrt (minLambda lam) * ‖φ_inf‖) ^ 2 ≤ b ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hlmin_pos.le]; exact hnorm_sq
  exact (le_inv_mul_iff₀ (Real.sqrt_pos.2 hlmin_pos)).2
    ((abs_le_of_sq_le_sq' hsq_lhs hb_nn).2)

private lemma sampleErr_algebraic_combine
    {kmax R S₀ S₁ W₀ W₁ lmin cmin M log4 : ℝ}
    (hkmax : 0 ≤ kmax) (hR : 0 ≤ R) (hS0 : 0 ≤ S₀)
    (hlmin : 0 < lmin) (hcmin : 0 < cmin) (hM : 0 < M) (hlog4 : 0 < log4)
    (hW0 : W₀ ≤ 2 * R * S₀)
    (hS1 : S₁ ≤ (kmax / Real.sqrt lmin) * (2 * Real.sqrt 2 * R * S₀))
    (hW1 : W₁ ≤ (1 / Real.sqrt cmin) * (2 * Real.sqrt 2 * R * S₀)) :
    lmin⁻¹ * (((32 * kmax * R ^ 2 * S₀ * log4) / M +
        2 * Real.sqrt 2 * kmax * R * W₀ * Real.sqrt (log4 / M)) +
      ((32 * kmax * R ^ 2 * S₁ * log4) / M +
        2 * Real.sqrt 2 * kmax * R * W₁ * Real.sqrt (log4 / M))) ≤
      (8 * kmax * R ^ 2 * S₀ * Real.sqrt (2 * log4) / (Real.sqrt M * lmin)) *
        ((2 * Real.sqrt (2 / cmin) + 1) +
          (8 * kmax * R + 4 * Real.sqrt lmin) * Real.sqrt (2 * log4) /
            Real.sqrt (M * lmin)) := by
  set sL := Real.sqrt (2 * log4); set sM := Real.sqrt M
  set sl := Real.sqrt lmin; set sc := Real.sqrt cmin
  have hsL : 0 < sL := Real.sqrt_pos.2 (by positivity)
  have hsM : 0 < sM := Real.sqrt_pos.2 hM
  have hsl : 0 < sl := Real.sqrt_pos.2 hlmin
  have hsc : 0 < sc := Real.sqrt_pos.2 hcmin
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have hsL_sq : sL ^ 2 = 2 * log4 := Real.sq_sqrt (by positivity)
  have hsM_sq : sM ^ 2 = M := Real.sq_sqrt hM.le
  have hsl_sq : sl ^ 2 = lmin := Real.sq_sqrt hlmin.le
  have hsqrt_div : Real.sqrt (log4 / M) = sL / (Real.sqrt 2 * sM) := by
    refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_
    rw [div_mul_div_comm, ← sq, ← sq, mul_pow, hsL_sq, hsM_sq, Real.sq_sqrt zero_le_two]
    field_simp
  have hsqrt_Mlam : Real.sqrt (M * lmin) = sM * sl := Real.sqrt_mul hM.le lmin
  have hsqrt_2c : Real.sqrt (2 / cmin) = Real.sqrt 2 / sc := Real.sqrt_div zero_le_two cmin
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  set F := 8 * kmax * R ^ 2 * S₀ * sL / (sM * lmin)
  have hF_nn : 0 ≤ F := by positivity
  have ht1a :
      lmin⁻¹ * ((32 * kmax * R ^ 2 * S₀ * log4) / M) ≤ F * (4 * sl * sL / (sM * sl)) := by
    have heq : lmin⁻¹ * ((32 * kmax * R ^ 2 * S₀ * log4) / M) =
        F * (2 * sl * sL / (sM * sl)) := by
      dsimp only [F]; rw [show log4 = sL ^ 2 / 2 by linarith [hsL_sq], ← hsM_sq, ← hsl_sq]
      field_simp [hsM.ne', hsl.ne', hsL.ne']; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left (by gcongr; linarith) hF_nn
  have ht1b : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * W₀ * Real.sqrt (log4 / M)) ≤ F * 1 := by
    have h1 : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * W₀ * Real.sqrt (log4 / M)) ≤
        lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * (2 * R * S₀) * (sL / (Real.sqrt 2 * sM))) := by
      rw [hsqrt_div]; gcongr
    have heq : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * (2 * R * S₀) * (sL / (Real.sqrt 2 * sM))) =
        F * (1 / 2) := by dsimp only [F]; field_simp [hlmin.ne', hsM.ne', hs2.ne']; ring
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left (by norm_num) hF_nn)
  have ht2a : lmin⁻¹ * ((32 * kmax * R ^ 2 * S₁ * log4) / M) ≤
      F * (8 * kmax * R * sL / (sM * sl)) := by
    have h1 : lmin⁻¹ * ((32 * kmax * R ^ 2 * S₁ * log4) / M) ≤ lmin⁻¹ * ((32 * kmax * R ^ 2 *
        ((kmax / sl) * (2 * Real.sqrt 2 * R * S₀)) * log4) / M) := by gcongr
    have heq : lmin⁻¹ * ((32 * kmax * R ^ 2 *
          ((kmax / sl) * (2 * Real.sqrt 2 * R * S₀)) * log4) / M) =
        F * ((4 * Real.sqrt 2) * kmax * R * sL / (sM * sl)) := by
      dsimp only [F]; rw [show log4 = sL ^ 2 / 2 by linarith [hsL_sq], ← hsM_sq, ← hsl_sq]
      field_simp [hsM.ne', hsl.ne', hsL.ne']; ring
    exact h1.trans (heq ▸ mul_le_mul_of_nonneg_left (by gcongr; linarith [hsqrt2_le2]) hF_nn)
  have ht2b : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * W₁ * Real.sqrt (log4 / M)) ≤
      F * (2 * (Real.sqrt 2 / sc)) := by
    have h1 : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * W₁ * Real.sqrt (log4 / M)) ≤
        lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * ((1 / sc) * (2 * Real.sqrt 2 * R * S₀)) *
          (sL / (Real.sqrt 2 * sM))) := by rw [hsqrt_div]; gcongr
    have heq : lmin⁻¹ * (2 * Real.sqrt 2 * kmax * R * ((1 / sc) * (2 * Real.sqrt 2 * R * S₀)) *
          (sL / (Real.sqrt 2 * sM))) = F * (Real.sqrt 2 / (2 * sc)) := by
      dsimp only [F]; field_simp [hlmin.ne', hsM.ne', hsc.ne', hs2.ne']
      nlinarith [Real.sq_sqrt zero_le_two]
    refine h1.trans (heq ▸ mul_le_mul_of_nonneg_left ?_ hF_nn)
    have hnonneg : 0 ≤ Real.sqrt 2 / sc := by positivity
    linarith [show Real.sqrt 2 / (2 * sc) = (1 / 2 : ℝ) * (Real.sqrt 2 / sc) by ring]
  have hsum := add_le_add (add_le_add ht1a ht1b) (add_le_add ht2a ht2b)
  rw [← mul_add, ← mul_add, ← mul_add] at hsum
  refine hsum.trans_eq ?_; rw [hsqrt_Mlam, hsqrt_2c]; dsimp only [F]; ring

private noncomputable def rankOneOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : E →L[ℝ] E :=
  (innerSL ℝ u).smulRight v

private lemma continuous_rankOneOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (fun p : E × E ↦ rankOneOp p.1 p.2) :=
  (ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
    (((innerSL ℝ).continuous.comp continuous_fst).prodMk continuous_snd)

private lemma inner_rankOneOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v ψ : E) : ⟪rankOneOp u v ψ, ψ⟫_ℝ = ⟪u, ψ⟫_ℝ * ⟪v, ψ⟫_ℝ := by
  simp only [rankOneOp, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real]

private lemma rankOneOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v ψ : E) : rankOneOp u v ψ = ⟪u, ψ⟫_ℝ • v := rfl

private noncomputable def empNormalOpIcc {M L : ℕ} (hR : 0 ≤ R) (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (x : Fin M → Fin L → StateVec d N₁ N₂) :
    ProdRKHS H →L[ℝ] ProdRKHS H :=
  ((L * M * totalAgents N₁ N₂ ^ 3 : ℝ)⁻¹) •
    ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ i' : AgentIdx N₁ N₂,
      ∑ i'' : AgentIdx N₁ N₂, ∑ pq : SpeciesPair,
        (if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
          inner ℝ (dispVec (x m l) i i') (dispVec (x m l) i i'') else 0) •
          rankOneOp
            (singleVecCLM (agentSpecies i, agentSpecies i'')
              (rkhsKer H (agentSpecies i, agentSpecies i'')
                (Set.projIcc 0 R hR (pairDist (x m l) i i''))))
            (singleVecCLM pq
              (rkhsKer H pq (Set.projIcc 0 R hR (pairDist (x m l) i i'))))

private lemma continuous_empNormalOpIcc {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq)) :
    Continuous (empNormalOpIcc (d := d) (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) hR H) := by
  unfold empNormalOpIcc
  refine Continuous.const_smul (c := ((L * M * totalAgents N₁ N₂ ^ 3 : ℝ)⁻¹)) ?_
  refine continuous_finsetSum Finset.univ fun m _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun l _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun i' _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun i'' _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun pq _ ↦ ?_
  have hxml : Continuous (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦ x m l) :=
    (continuous_apply l).comp (continuous_apply m)
  have hd1 := (continuous_dispVec (d := d) (N₁ := N₁) (N₂ := N₂) i i').comp hxml
  have hd2 := (continuous_dispVec (d := d) (N₁ := N₁) (N₂ := N₂) i i'').comp hxml
  have hu : Continuous (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦
      singleVecCLM (agentSpecies i, agentSpecies i'')
        (rkhsKer H (agentSpecies i, agentSpecies i'')
          (Set.projIcc 0 R hR (pairDist (x m l) i i'')))) :=
    (singleVecCLM _).continuous.comp
      ((hker_cont _).comp (continuous_projIcc.comp ((continuous_pairDist i i'').comp hxml)))
  have hv : Continuous (fun x : Fin M → Fin L → StateVec d N₁ N₂ ↦
      singleVecCLM pq (rkhsKer H pq (Set.projIcc 0 R hR (pairDist (x m l) i i')))) :=
    (singleVecCLM pq).continuous.comp
      ((hker_cont pq).comp (continuous_projIcc.comp ((continuous_pairDist i i').comp hxml)))
  by_cases h : agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2
  · simp only [h, and_self, ↓reduceIte]
    exact (Continuous.inner (𝕜 := ℝ) hd1 hd2).smul (continuous_rankOneOp.comp (hu.prodMk hv))
  · simp [h, continuous_const]

private lemma inner_empNormalOpIcc_nonneg {M L : ℕ} (hR : 0 ≤ R)
    (x : Fin M → Fin L → StateVec d N₁ N₂) (ψ : ProdRKHS H) :
    0 ≤ ⟪empNormalOpIcc hR H x ψ, ψ⟫_ℝ := by
  have hpsi_eval (pq' : SpeciesPair) (r : ℝ) :
      inner ℝ (singleVecCLM pq' (rkhsKer H pq' (Set.projIcc 0 R hR r))) ψ =
        ψ pq' (Set.projIcc 0 R hR r) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single pq']
    · simp [singleVecCLM_apply]
    · intro b _ hb; simp [singleVecCLM_apply, hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h2_eval (pq' : SpeciesPair) (v : H pq') :
      ⟪singleVecCLM pq' v, ψ⟫_ℝ = ⟪v, ψ pq'⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single pq']
    · simp [singleVecCLM_apply]
    · intro b _ hb; simp [singleVecCLM_apply, hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have heq : ⟪empNormalOpIcc hR H x ψ, ψ⟫_ℝ =
      ((L * M * totalAgents N₁ N₂ ^ 3 : ℝ)⁻¹) *
        ∑ m : Fin M, ∑ l : Fin L, ∑ i : AgentIdx N₁ N₂, ∑ α : Fin d,
          (∑ i' : AgentIdx N₁ N₂,
            dispVec (x m l) i i' α *
              ψ (agentSpecies i, agentSpecies i')
                (Set.projIcc 0 R hR (pairDist (x m l) i i'))) ^ 2 := by
    simp only [empNormalOpIcc, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, inner_smul_left, sum_inner, RCLike.conj_to_real,
      inner_rankOneOp_apply, hpsi_eval]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoll (i' : AgentIdx N₁ N₂) :
        (∑ i'' : AgentIdx N₁ N₂, ∑ pq' : SpeciesPair,
          (if agentSpecies i = pq'.1 ∧ agentSpecies i' = pq'.2 then
            ⟪dispVec (x m l) i i', dispVec (x m l) i i''⟫_ℝ else 0) *
            (ψ (agentSpecies i, agentSpecies i'')
                (Set.projIcc 0 R hR (pairDist (x m l) i i'')) *
              ψ pq' (Set.projIcc 0 R hR (pairDist (x m l) i i')))) =
        ∑ i'' : AgentIdx N₁ N₂,
          ⟪dispVec (x m l) i i', dispVec (x m l) i i''⟫_ℝ *
            (ψ (agentSpecies i, agentSpecies i'')
                (Set.projIcc 0 R hR (pairDist (x m l) i i'')) *
              ψ (agentSpecies i, agentSpecies i')
                (Set.projIcc 0 R hR (pairDist (x m l) i i'))) := by
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [Finset.sum_eq_single (agentSpecies i, agentSpecies i')]
      · simp
      · intro pq' _ hpq'
        have hnot : ¬ (agentSpecies i = pq'.1 ∧ agentSpecies i' = pq'.2) := fun h ↦
          hpq' (Prod.ext h.1.symm h.2.symm)
        simp [hnot]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [hcoll, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i' _ ↦ Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i'' _ ↦ by ring
  rw [heq]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma isUnit_empNormalOpIcc_add_empDiagPenaltyOp {M L : ℕ} (hR : 0 ≤ R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq) (x : Fin M → Fin L → StateVec d N₁ N₂) :
    IsUnit (empNormalOpIcc hR H x + empDiagPenaltyOp (H := H) lam) := by
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  refine ContinuousLinearMap.isUnit_of_coercive _ hlmin_pos fun ψ ↦ ?_
  rw [RCLike.re_to_real, add_apply, inner_add_left]
  have h1 : 0 ≤ ⟪empNormalOpIcc hR H x ψ, ψ⟫_ℝ := inner_empNormalOpIcc_nonneg hR x ψ
  have h2 : minLambda lam * ‖ψ‖ ^ 2 ≤ ⟪empDiagPenaltyOp (H := H) lam ψ, ψ⟫_ℝ := by
    rw [PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun pq _ ↦ ?_
    simp only [empDiagPenaltyOp_apply, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right (minLambda_le lam pq) (sq_nonneg _)
  linarith

private lemma empNormalOpIcc_eq_empNormalOp {M L : ℕ} (hR : 0 ≤ R)
    (x : Fin M → Fin L → StateVec d N₁ N₂)
    (hx : ∀ m l i i', pairDist (x m l) i i' ∈ Set.Icc (0 : ℝ) R) :
    empNormalOpIcc hR H x = empNormalOp (H := H) (fun m ↦ x m) := by
  refine ContinuousLinearMap.ext fun φ ↦ WithLp.ofLp_injective 2 (funext fun pq ↦ ?_)
  rw [empNormalOp_apply]
  simp only [empNormalOpIcc, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    rankOneOp_apply, PiLp.smul_apply, WithLp.ofLp_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_comm]
  have hterm (pq' : SpeciesPair) :
      (∑ i'' : AgentIdx N₁ N₂,
        (if agentSpecies i = pq'.1 ∧ agentSpecies i' = pq'.2 then
            inner ℝ (dispVec (x m l) i i') (dispVec (x m l) i i'') else 0) •
          (inner ℝ (singleVecCLM (agentSpecies i, agentSpecies i'')
              (rkhsKer H (agentSpecies i, agentSpecies i'')
                (Set.projIcc 0 R hR (pairDist (x m l) i i'')))) φ •
            (singleVecCLM pq'
              (rkhsKer H pq' (Set.projIcc 0 R hR (pairDist (x m l) i i')))) pq)) =
      if agentSpecies i = pq.1 ∧ agentSpecies i' = pq.2 then
        if pq' = pq then
          ∑ i'' : AgentIdx N₁ N₂,
            (prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'')
                (pairDist (x m l) i i'') *
              inner ℝ (dispVec (x m l) i i') (dispVec (x m l) i i'')) •
              extendZeroKer H pq (pairDist (x m l) i i')
        else 0
      else 0 := by
    by_cases hp : pq' = pq
    · subst hp
      by_cases h : agentSpecies i = pq'.1 ∧ agentSpecies i' = pq'.2
      · simp only [h, and_self, ↓reduceIte]
        have hker_pq :
            rkhsKer H pq' (Set.projIcc 0 R hR (pairDist (x m l) i i')) =
              extendZeroKer H pq' (pairDist (x m l) i i') := by
          rw [Set.projIcc_of_mem hR (hx m l i i'), extendZeroKer_of_mem H pq' (hx m l i i')]
        have h1 (i'' : AgentIdx N₁ N₂) :
            inner ℝ (singleVecCLM (agentSpecies i, agentSpecies i'')
                (rkhsKer H (agentSpecies i, agentSpecies i'')
                  (Set.projIcc 0 R hR (pairDist (x m l) i i'')))) φ =
              prodRKHSExtendZero φ (agentSpecies i, agentSpecies i'')
                (pairDist (x m l) i i'') := by
          rw [PiLp.inner_apply, Finset.sum_eq_single (agentSpecies i, agentSpecies i'')]
          · rw [prodRKHSExtendZero_apply, extendZero_of_mem _ (hx m l i i'')]
            simp [singleVecCLM_apply, Set.projIcc_of_mem hR (hx m l i i'')]
          · intro b _ hb; simp [singleVecCLM_apply, hb]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        refine Finset.sum_congr rfl fun i'' _ ↦ ?_
        simp only [singleVecCLM_apply, ↓reduceDIte, h1, hker_pq, smul_smul, h.1]
        congr 1; exact mul_comm _ _
      · simp [h]
    · have h0 :
          (singleVecCLM pq'
            (rkhsKer H pq' (Set.projIcc 0 R hR (pairDist (x m l) i i')))) pq = 0 := by
        simp [singleVecCLM_apply, Ne.symm hp]
      simp [h0, hp]
  simp_rw [hterm]
  rw [Finset.sum_eq_single pq (fun pq' _ hpq' ↦ by simp [hpq'])
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  simp only [↓reduceIte]
  split_ifs
  · rw [Finset.sum_smul]
  · rfl

private lemma aemeasurable_noiseFreeKRREstimator_sub {M L : ℕ} (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {μ₀ : Measure (StateVec d N₁ N₂)}
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (φ φ_inf : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P) :
    AEMeasurable (fun ω ↦
      ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖) P := by
  have hcont_Icc := continuous_empNormalOpIcc (d := d) (N₁ := N₁) (N₂ := N₂) (M := M) (L := L)
    (H := H) hR hker_cont
  let G_Icc (x : Fin M → Fin L → StateVec d N₁ N₂) : ℝ :=
    ‖Ring.inverse (empNormalOpIcc hR H x + empDiagPenaltyOp (H := H) lam)
      (empNormalOpIcc hR H x φ) - φ_inf‖
  have hcont_G_Icc : Continuous G_Icc := by
    refine (Continuous.sub ?_ continuous_const).norm
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨u, hu⟩ := isUnit_empNormalOpIcc_add_empDiagPenaltyOp (H := H) hR hlam x
    have hT_at : ContinuousAt
        (fun y ↦ empNormalOpIcc hR H y + empDiagPenaltyOp (H := H) lam) x :=
      (hcont_Icc.add continuous_const).continuousAt
    have hinv_at : ContinuousAt
        (fun y ↦ Ring.inverse (empNormalOpIcc hR H y + empDiagPenaltyOp (H := H) lam)) x := by
      have hinv_u : ContinuousAt Ring.inverse
          (empNormalOpIcc hR H x + empDiagPenaltyOp (H := H) lam) := by
        rw [← hu]; exact NormedRing.inverse_continuousAt u
      exact hinv_u.comp (f := fun y ↦ empNormalOpIcc hR H y + empDiagPenaltyOp (H := H) lam) hT_at
    exact hinv_at.clm_apply (hcont_Icc.continuousAt.clm_apply continuousAt_const)
  have hX_meas : AEMeasurable (fun ω (m : Fin M) (l : Fin L) ↦ Xdata m ω l) P :=
    aemeasurable_pi_iff.2 fun m ↦ aemeasurable_pi_iff.2 fun l ↦ (hlaw m l).aemeasurable
  have hG_aem : AEMeasurable (fun ω ↦ G_Icc (fun m l ↦ Xdata m ω l)) P :=
    hcont_G_Icc.measurable.comp_aemeasurable hX_meas
  have hae_eq : (fun ω ↦ G_Icc (fun m l ↦ Xdata m ω l)) =ᵐ[P]
      fun ω ↦ ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖ := by
    have hae_supp : ∀ᵐ ω ∂P, ∀ (m : Fin M) (l : Fin L) (i i' : AgentIdx N₁ N₂),
        pairDist (Xdata m ω l) i i' ∈ Set.Icc (0 : ℝ) R :=
      ae_all_iff.2 fun m ↦ ae_mem_Icc_hasLaw_traj hsupp (hlaw m)
    filter_upwards [hae_supp] with ω hω
    have hop_eq := empNormalOpIcc_eq_empNormalOp (H := H) hR (fun m l ↦ Xdata m ω l) hω
    simp only [G_Icc, hop_eq, noiseFreeKRREstimator]
  exact hG_aem.congr hae_eq

/-- **Theorem B.3 (`\label{sampleerror}`, confidence form)**: under coercivity
(`SatisfiesCoercivity`), with probability at least $1 - \delta$,
$\|(B_M + \Lambda)^{-1} B_M \boldsymbol{\varphi} -
(B + \Lambda)^{-1} B \boldsymbol{\varphi}\|_{\prod_{p,q}\mathcal{H}_{K^{pq}}} \le
\text{noiseFreeSampleErrBound}$. -/
theorem noiseFree_sample_error_confidence {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
    {lam : SpeciesPair → ℝ} (hlam : ∀ pq, 0 < lam pq)
    (φ : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindep : iIndepFun Xdata P)
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 - δ ≤ P.real {ω |
      ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ -
        @popRegularizedEstimator d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ
          (trajStateMeasure μ₀ traj) (isProbabilityMeasure_trajState hL htraj) hsupp lam φ‖ ≤
        noiseFreeSampleErrBound κ c R lam φ M δ} := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  set ρ := trajStateMeasure μ₀ traj
  set φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp lam φ
  have hδ2_pos : 0 < δ / 2 := half_pos hδ₀
  have hδ2_lt : δ / 2 < 1 := by linarith
  have hdiv2 : 2 / (δ / 2) = 4 / δ := by ring
  have hb1 := empNormalOp_sub_popNormalOp_bound hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp φ
    hindep hlaw hδ2_pos hδ2_lt
  have hb2 := empNormalOp_sub_popNormalOp_bound hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp φ_inf
    hindep hlaw hδ2_pos hδ2_lt
  set E1 := {ω | empNormOpBound κ R φ M ρ (δ / 2) <
    ‖empNormalOp (fun m ↦ Xdata m ω) φ - popNormalOp hR hker_cont hκ hsupp φ‖}
  set E2 := {ω | empNormOpBound κ R φ_inf M ρ (δ / 2) <
    ‖empNormalOp (fun m ↦ Xdata m ω) φ_inf - popNormalOp hR hker_cont hκ hsupp φ_inf‖}
  set Good := {ω |
    ‖noiseFreeKRREstimator lam (fun m ↦ Xdata m ω) φ - φ_inf‖ ≤
      noiseFreeSampleErrBound κ c R lam φ M δ}
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup_φ : 0 ≤ supNorm R (prodRKHSExtendZero φ) :=
    supNorm_prodRKHSExtendZero_nonneg' hR hκ φ
  have hlmin_pos : 0 < minLambda lam := minLambda_pos hlam
  have hcmin_pos : 0 < minCoercivity c := minCoercivity_pos hc
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hL4 : 0 < Real.log (4 / δ) := Real.log_pos ((one_lt_div hδ₀).2 (by linarith))
  -- Deterministic bound on `Goodᶜ ⊆ E1 ∪ E2`.
  have hsub_union : Goodᶜ ⊆ E1 ∪ E2 := by
    intro ω hω
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    obtain ⟨h1_le, h2_le⟩ := hnot
    simp only [E1, E2, Set.mem_ofPred_eq, not_lt] at h1_le h2_le
    apply hω
    simp only [Good, Set.mem_ofPred_eq]
    rw [noiseFreeKRREstimator_sub_popRegularizedEstimator hR hker_cont hκ hsupp hlam]
    have h2_le' :
        ‖popNormalOp hR hker_cont hκ hsupp φ_inf -
          empNormalOp (fun m ↦ Xdata m ω) φ_inf‖ ≤
          empNormOpBound κ R φ_inf M ρ (δ / 2) := by
      rw [norm_sub_rev]; exact h2_le
    have htri := (norm_empResolvent_apply_le hlam (fun m ↦ Xdata m ω) _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add h1_le h2_le'))
        (inv_nonneg.2 hlmin_pos.le))
    have hweighted_le (ψ : ProdRKHS H) :
        Real.sqrt (weightedL2NormSq ρ (prodRKHSExtendZero ψ)) ≤
          2 * R * supNorm R (prodRKHSExtendZero ψ) := by
      have hsup_ψ := supNorm_prodRKHSExtendZero_nonneg' hR hκ ψ
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hterm (pq : SpeciesPair) :
          ∫ r, (prodRKHSExtendZero ψ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) ≤
            (supNorm R (prodRKHSExtendZero ψ)) ^ 2 * R ^ 2 := by
        have hψ_meas : Measurable (prodRKHSExtendZero ψ pq) := by
          rw [show prodRKHSExtendZero ψ pq = extendZero (ψ pq) from
            funext fun r ↦ prodRKHSExtendZero_apply ψ pq r]
          exact measurable_extendZero hR hker_cont pq (ψ pq)
        have hψ_bdd : ∀ r, |prodRKHSExtendZero ψ pq r| ≤ supNorm R (prodRKHSExtendZero ψ) := by
          intro r
          by_cases hr : r ∈ Set.Icc (0 : ℝ) R
          · have hbdd : ∀ pq',
                BddAbove ((fun r ↦ |prodRKHSExtendZero ψ pq' r|) '' Set.Icc (0 : ℝ) R) :=
              fun pq' ↦ bddAbove_abs_of_le (R := R) (fun pq'' r' _ ↦ by
                rw [prodRKHSExtendZero_apply]
                exact (abs_extendZero_le hR hκ pq'' (ψ pq'') r').trans
                  (mul_le_mul (le_maxKappa κ pq'') (PiLp.norm_apply_le ψ pq'')
                    (norm_nonneg _) hkmax)) pq'
            exact abs_apply_le_supNorm hbdd pq hr
          · simp [prodRKHSExtendZero_apply, hr, hsup_ψ]
        exact integral_weightedPairDistMeasure_sq_le hsupp pq hψ_meas hψ_bdd
      calc weightedL2NormSq ρ (prodRKHSExtendZero ψ)
          = ∑ pq : SpeciesPair,
              ∫ r, (prodRKHSExtendZero ψ pq r) ^ 2 ∂(weightedPairDistMeasure ρ pq) :=
            weightedL2NormSq_def ρ (prodRKHSExtendZero ψ)
        _ ≤ ∑ _pq : SpeciesPair, (supNorm R (prodRKHSExtendZero ψ)) ^ 2 * R ^ 2 :=
            Finset.sum_le_sum fun pq _ ↦ hterm pq
        _ = (2 * R * supNorm R (prodRKHSExtendZero ψ)) ^ 2 := by
            simp [Fintype.card_prod]; ring
    have hF_norm_le :
        Real.sqrt (stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X)) ≤
          2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ) := by
      have h1 := stateL2NormSq_interactionForce_le_two_weighted hN₁ hN₂ hR hker_cont hκ hsupp φ
      have h2 := hweighted_le φ
      have hnn : 0 ≤ weightedL2NormSq ρ (prodRKHSExtendZero φ) := by
        rw [weightedL2NormSq_def]
        exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h2_sq : weightedL2NormSq ρ (prodRKHSExtendZero φ) ≤
          (2 * R * supNorm R (prodRKHSExtendZero φ)) ^ 2 := by
        rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      have h2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X)
          ≤ 2 * (2 * R * supNorm R (prodRKHSExtendZero φ)) ^ 2 := by linarith
        _ = 4 * Real.sqrt 2 ^ 2 * (R * supNorm R (prodRKHSExtendZero φ)) ^ 2 := by rw [h2sq]; ring
        _ = (2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ)) ^ 2 := by ring
    obtain ⟨hφinf_norm, hφinf_L2⟩ := norm_popRegularizedEstimator_le hR hker_cont hκ hsupp hlam φ
    have hsup_φinf_le : supNorm R (prodRKHSExtendZero φ_inf) ≤
        (maxKappa κ / Real.sqrt (minLambda lam)) *
          (2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ)) := by
      have h1 : supNorm R (prodRKHSExtendZero φ_inf) ≤ maxKappa κ * ‖φ_inf‖ := by
        rw [supNorm_def]; refine Finset.sup'_le _ _ fun pq _ ↦
          csSup_le ⟨|prodRKHSExtendZero φ_inf pq 0|, ⟨0, ⟨le_rfl, hR⟩, rfl⟩⟩ ?_
        rintro _ ⟨r, _, rfl⟩; dsimp only; rw [prodRKHSExtendZero_apply]
        exact (abs_extendZero_le hR hκ pq (φ_inf pq) r).trans
          (mul_le_mul (le_maxKappa κ pq) (PiLp.norm_apply_le φ_inf pq) (norm_nonneg _) hkmax)
      have h2 : ‖φ_inf‖ ≤ (Real.sqrt (minLambda lam))⁻¹ *
          (2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ)) :=
        hφinf_norm.trans (mul_le_mul_of_nonneg_left hF_norm_le (by positivity))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hkmax).trans_eq (by ring))
    have hW_φinf_le : Real.sqrt (weightedL2NormSq ρ (prodRKHSExtendZero φ_inf)) ≤
        (1 / Real.sqrt (minCoercivity c)) *
          (2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ)) := by
      have hcoerc_inf : minCoercivity c * weightedL2NormSq ρ (prodRKHSExtendZero φ_inf) ≤
          stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ_inf) X) := by
        rw [weightedL2NormSq_def, Finset.mul_sum]
        refine (Finset.sum_le_sum fun pq _ ↦ mul_le_mul_of_nonneg_right (minCoercivity_le c pq)
          (integral_nonneg fun _ ↦ sq_nonneg _)).trans (((satisfiesCoercivity_def H ρ c).1 hc).2 _)
      have hnn : 0 ≤ stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) := by
        rw [← inner_popNormalOp_self hR hker_cont hκ hsupp φ, real_inner_comm]
        exact (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left φ
      have hF_sq : stateL2NormSq ρ (fun X ↦ interactionForce (prodRKHSExtendZero φ) X) ≤
          (2 * Real.sqrt 2 * R * supNorm R (prodRKHSExtendZero φ)) ^ 2 := by
        rw [← Real.sq_sqrt hnn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hF_norm_le 2
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hcmin_pos.le, one_div, inv_mul_eq_div,
        le_div_iff₀' hcmin_pos]
      exact hcoerc_inf.trans (hφinf_L2.trans hF_sq)
    have htotal := sampleErr_algebraic_combine hkmax hR hsup_φ hlmin_pos hcmin_pos hM_pos hL4
      (hweighted_le φ) hsup_φinf_le hW_φinf_le
    simp only [empNormOpBound_def, hdiv2] at htri
    rw [noiseFreeSampleErrBound_def, sampleErrConstH_def, sampleErrConstParam_def]
    exact htri.trans htotal
  have hmeas_norm := aemeasurable_noiseFreeKRREstimator_sub hR hker_cont hsupp hlam φ φ_inf hlaw
  have hGood_null : NullMeasurableSet Good P :=
    hmeas_norm.nullMeasurable measurableSet_Iic
  have hcompl_le : P.real Goodᶜ ≤ δ := by
    calc P.real Goodᶜ ≤ P.real (E1 ∪ E2) := measureReal_mono hsub_union
      _ ≤ P.real E1 + P.real E2 := measureReal_union_le E1 E2
      _ ≤ δ / 2 + δ / 2 := add_le_add hb1 hb2
      _ = δ := add_halves δ
  have hadd : P Good + P Goodᶜ = 1 := by
    rw [measure_add_measure_compl₀ hGood_null, measure_univ]
  have hreal : P.real Good + P.real Goodᶜ = 1 := by
    simp only [Measure.real, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      hadd, ENNReal.toReal_one]
  linarith

end NoiseFreeSampleError

end Papers.arxiv_2511_02053
