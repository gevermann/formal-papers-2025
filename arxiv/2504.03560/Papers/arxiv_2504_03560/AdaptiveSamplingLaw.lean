module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.CoupledDualAveraging
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive Conditional Product Sampling and Martingale Disintegration

Adaptive conditional importance-sampling filtration structure `IsAdaptiveISSampling`, kernel
measurability of exponential tilting, conditional expectation disintegration, conditional
unbiasedness and second-moment bounds for `G_k` and `H_k`, and conditional cross-covariance
orthogonality (`arXiv:2504.03560`, Section 4) under standard Lean axioms.
-/

public section
open Bornology Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ
local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ

variable {p s r q m : ℕ}

/-! ### 1. Adaptive Conditional Product Sampling and Conditional Expectation Disintegration -/

/-- Adaptive conditional importance-sampling filtration structure: given `ℱ k`, the sample pair
`(X_IS k, X_nom k)` is `ℱ (k + 1)`-measurable with conditional joint law
`(ℙ_IS (μ_seq k ω)).prod ℙ₀`. -/
structure IsAdaptiveISSampling {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (P : Measure Ω) (ℙ₀ : Measure (EucV r)) (ℙ_IS : EucV m → Measure (EucV r))
    (μ_seq : ℕ → Ω → EucV m) (X_IS X_nom : ℕ → Ω → EucV r) : Prop where
  /-- Kernel measurability `μ ↦ ℙ_IS μ s` on Borel sets `s`. -/
  measurable_IS : ∀ s : Set (EucV r), MeasurableSet s → Measurable (fun μ ↦ ℙ_IS μ s)
  /-- Adaptedness of `μ_seq k` to `ℱ k`. -/
  stronglyMeasurable_μ : ∀ k, StronglyMeasurable[ℱ k] (μ_seq k)
  /-- Adaptedness of the importance-sampled draw `X_IS k` to `ℱ (k + 1)`. -/
  stronglyMeasurable_X_IS : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X_IS k)
  /-- Adaptedness of the nominal draw `X_nom k` to `ℱ (k + 1)`. -/
  stronglyMeasurable_X_nom : ∀ k, StronglyMeasurable[ℱ (k + 1)] (X_nom k)
  /-- Conditional joint distribution `(ℙ_IS (μ_seq k ω)).prod ℙ₀` given `ℱ k`. -/
  condExp_joint_indicator : ∀ k, ∀ E : Set (EucV r × EucV r), MeasurableSet E →
    P[Set.indicator E (fun _ ↦ (1 : ℝ)) ∘ (fun ω ↦ (X_IS k ω, X_nom k ω)) | ℱ k] =ᵐ[P]
      fun ω ↦ ((ℙ_IS (μ_seq k ω)).prod ℙ₀).real E

theorem isAdaptiveISSampling_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {P : Measure Ω} {ℙ₀ : Measure (EucV r)} {ℙ_IS : EucV m → Measure (EucV r)}
    {μ_seq : ℕ → Ω → EucV m} {X_IS X_nom : ℕ → Ω → EucV r} :
    IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS μ_seq X_IS X_nom ↔
      (∀ s : Set (EucV r), MeasurableSet s → Measurable (fun μ ↦ ℙ_IS μ s)) ∧
      (∀ k, StronglyMeasurable[ℱ k] (μ_seq k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (X_IS k)) ∧
      (∀ k, StronglyMeasurable[ℱ (k + 1)] (X_nom k)) ∧
      ∀ k, ∀ E : Set (EucV r × EucV r), MeasurableSet E →
        P[Set.indicator E (fun _ ↦ (1 : ℝ)) ∘ (fun ω ↦ (X_IS k ω, X_nom k ω)) | ℱ k] =ᵐ[P]
          fun ω ↦ ((ℙ_IS (μ_seq k ω)).prod ℙ₀).real E :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Kernel measurability of the exponentially tilted family `μ ↦ expTiltMeasure ℙ₀ μ s`. -/
theorem measurable_expTiltMeasure (ℙ₀ : Measure (EucV r)) [SFinite ℙ₀] {s : Set (EucV r)}
    (hs : MeasurableSet s) : Measurable (fun μ ↦ expTiltMeasure ℙ₀ μ s) := by
  have hmgf : Measurable fun μ : EucV r ↦ ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀ :=
    (StronglyMeasurable.integral_kernel_prod_right' (κ := Kernel.const (EucV r) ℙ₀)
      (by fun_prop : Continuous fun p : EucV r × EucV r ↦ Real.exp ⟪p.1, p.2⟫).stronglyMeasurable
      ).measurable
  have hdens : Measurable (Function.uncurry fun μ a : EucV r ↦
      ENNReal.ofReal (Real.exp ⟪μ, a⟫ / ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀)) :=
    ENNReal.measurable_ofReal.comp
      (((by fun_prop : Continuous fun p : EucV r × EucV r ↦ Real.exp ⟪p.1, p.2⟫).measurable).div
        (hmgf.comp measurable_fst))
  rw [show (fun μ ↦ expTiltMeasure ℙ₀ μ s) = fun μ ↦
      ∫⁻ a in s, ENNReal.ofReal (Real.exp ⟪μ, a⟫ / ∫ x, Real.exp ⟪μ, x⟫ ∂ℙ₀)
        ∂Kernel.const (EucV r) ℙ₀ μ by
    ext μ; rw [expTiltMeasure_apply_eq, tilted_apply, Kernel.const_apply]]
  exact hdens.setLIntegral_kernel_prod_right hs

private lemma measurable_triple_indicator {Ω α β : Type*} [mΩ' : MeasurableSpace Ω]
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    {s : Set Ω} (hs : MeasurableSet s) {f : Ω → α} (hf : StronglyMeasurable f)
    {g : Ω → β} (hg : StronglyMeasurable g) :
    Measurable fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω, f ω, g ω) :=
  (measurable_const.indicator hs).prodMk (hf.measurable.prodMk hg.measurable)

private lemma stronglyMeasurable_comp_pair {Ω α β E : Type*} [mΩ' : MeasurableSpace Ω]
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    [TopologicalSpace E] {h : α × β → E} (hh : StronglyMeasurable h)
    {f : Ω → α} (hf : StronglyMeasurable f) {g : Ω → β} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun ω ↦ h (f ω, g ω)) :=
  hh.comp_measurable (hf.measurable.prodMk hg.measurable)

private lemma stronglyMeasurable_comp_measurable {Ω α E : Type*} [mΩ' : MeasurableSpace Ω]
    [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {φ : α → E} (hφ : Measurable φ) {f : Ω → α} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun ω ↦ φ (f ω)) :=
  (hφ.comp hf.measurable).stronglyMeasurable

/-- Conditional expectation Bochner disintegration under `IsAdaptiveISSampling`: for any
`ℱ k`-strongly measurable `Z : Ω → α` and Borel-measurable `Φ : α × (EucV r × EucV r) → E` with
uniformly bounded fiber `L¹`-norm, `Φ(Z, (X_IS k, X_nom k))` is `P`-integrable and its `ℱ k`
conditional expectation equals the product-measure fiber integral `P`-almost everywhere. -/
theorem IsAdaptiveISSampling.integrable_and_condExp_ae_eq_integral_prod
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {ℙ_IS : EucV m → Measure (EucV r)} {μ_seq : ℕ → Ω → EucV m}
    {X_IS X_nom : ℕ → Ω → EucV r} (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS μ_seq X_IS X_nom)
    (k : ℕ) {M_set : Set (EucV m)} (hM_meas : MeasurableSet M_set)
    (hμ_mem : ∀ ω, μ_seq k ω ∈ M_set)
    (hprob : ∀ μ ∈ M_set, IsProbabilityMeasure (ℙ_IS μ))
    {α : Type*} [TopologicalSpace α] [TopologicalSpace.PseudoMetrizableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Z : Ω → α} (hZ : StronglyMeasurable[ℱ k] Z)
    {Φ : α × (EucV r × EucV r) → E} (hΦ : Measurable Φ) {B : ℝ}
    (hB_int : ∀ ω, Integrable (fun p ↦ Φ (Z ω, p)) ((ℙ_IS (μ_seq k ω)).prod ℙ₀) ∧
      ∫ p, ‖Φ (Z ω, p)‖ ∂((ℙ_IS (μ_seq k ω)).prod ℙ₀) ≤ B) :
    Integrable (fun ω ↦ Φ (Z ω, (X_IS k ω, X_nom k ω))) P ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ ∫ p, Φ (Z ω, p) ∂((ℙ_IS (μ_seq k ω)).prod ℙ₀)) ∧
      P[fun ω ↦ Φ (Z ω, (X_IS k ω, X_nom k ω)) | ℱ k] =ᵐ[P]
        fun ω ↦ ∫ p, Φ (Z ω, p) ∂((ℙ_IS (μ_seq k ω)).prod ℙ₀) := by
  classical
  let ℙ_IS' (μ : EucV m) : Measure (EucV r) := if μ ∈ M_set then ℙ_IS μ else ℙ₀
  have hprob' (μ : EucV m) : IsProbabilityMeasure (ℙ_IS' μ) := by
    dsimp only [ℙ_IS']; split_ifs with hμ
    · exact hprob μ hμ
    · infer_instance
  have hmeas_IS' : Measurable ℙ_IS' := Measure.measurable_of_measurable_coe _ fun t ht ↦ by
    rw [show (fun μ ↦ ℙ_IS' μ t) = M_set.piecewise (fun μ ↦ ℙ_IS μ t) (fun _ ↦ ℙ₀ t) by
      ext μ; by_cases hμ : μ ∈ M_set <;> simp [ℙ_IS', Set.piecewise, hμ]]
    exact Measurable.piecewise hM_meas (hAdapt.measurable_IS t ht) measurable_const
  let κ_IS : Kernel (EucV m) (EucV r) := Kernel.mk ℙ_IS' hmeas_IS'
  have : IsMarkovKernel κ_IS := ⟨fun μ ↦ hprob' μ⟩
  let κ_prod : Kernel (EucV m) (EucV r × EucV r) := κ_IS ×ₖ Kernel.const (EucV m) ℙ₀
  have hκ_eq (ω : Ω) : κ_prod (μ_seq k ω) = (ℙ_IS (μ_seq k ω)).prod ℙ₀ := by
    rw [Kernel.prod_apply, Kernel.const_apply]
    change (ℙ_IS' (μ_seq k ω)).prod ℙ₀ = _; simp [ℙ_IS', hμ_mem ω]
  let XY (ω : Ω) : EucV r × EucV r := (X_IS k ω, X_nom k ω)
  have hXY_m : Measurable XY :=
    (((hAdapt.stronglyMeasurable_X_IS k).mono (ℱ.le (k + 1))).measurable).prodMk
      (((hAdapt.stronglyMeasurable_X_nom k).mono (ℱ.le (k + 1))).measurable)
  let B₀ : ℝ := max B 0
  have hcore (s : Set Ω) (hs : MeasurableSet[ℱ k] s) :
      Integrable (fun ω ↦ (s.indicator (fun _ ↦ (1 : ℝ)) ω) • Φ (Z ω, XY ω)) P ∧
      ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω) • Φ (Z ω, XY ω) ∂P =
        ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω) •
          (∫ p, Φ (Z ω, p) ∂((ℙ_IS (μ_seq k ω)).prod ℙ₀)) ∂P := by
    let W (ω : Ω) : ℝ × α × EucV m := (s.indicator (fun _ ↦ (1 : ℝ)) ω, Z ω, μ_seq k ω)
    have hW_k : @Measurable Ω (ℝ × α × EucV m) (ℱ k) _ W :=
      measurable_triple_indicator (mΩ' := ℱ k) hs hZ (hAdapt.stronglyMeasurable_μ k)
    have hW_m : Measurable W := hW_k.mono (ℱ.le k) le_rfl
    let ρ : Measure (ℝ × α × EucV m) := P.map W
    have : IsProbabilityMeasure ρ :=
      ⟨by rw [Measure.map_apply hW_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let κ_Γ : Kernel (ℝ × α × EucV m) (EucV r × EucV r) :=
      κ_prod.comap (fun γ ↦ γ.2.2) (measurable_snd.comp measurable_snd)
    have : IsMarkovKernel κ_Γ := ⟨fun γ ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    let ν₁ := P.map (fun ω ↦ (W ω, XY ω))
    let ν₂ := ρ ⊗ₘ κ_Γ
    have : IsProbabilityMeasure ν₁ := ⟨by
      rw [Measure.map_apply (hW_m.prodMk hXY_m) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    have hν_eq : ν₁ = ν₂ := Measure.ext_prod fun {U E_set} hU hE ↦ by
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
      have hpre : (fun ω ↦ (W ω, XY ω)) ⁻¹' (U ×ˢ E_set) = W ⁻¹' U ∩ XY ⁻¹' E_set := rfl
      have hU_m : MeasurableSet (W ⁻¹' U) := hW_m hU
      have hE_m : MeasurableSet (XY ⁻¹' E_set) := hXY_m hE
      have hlhs : (ν₁ (U ×ˢ E_set)).toReal =
          ∫ ω in W ⁻¹' U, ((ℙ_IS (μ_seq k ω)).prod ℙ₀).real E_set ∂P := by
        have hind_eq : E_set.indicator (fun _ ↦ (1 : ℝ)) ∘ XY =
            (XY ⁻¹' E_set).indicator (fun _ ↦ (1 : ℝ)) := rfl
        have h1 : (ν₁ (U ×ˢ E_set)).toReal =
            ∫ ω in W ⁻¹' U, (E_set.indicator (fun _ ↦ (1 : ℝ)) ∘ XY) ω ∂P := by
          rw [Measure.map_apply (hW_m.prodMk hXY_m) (hU.prod hE), hpre, hind_eq,
            setIntegral_indicator hE_m, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
        rw [h1, hind_eq,
          ← setIntegral_condExp (ℱ.le k) ((integrable_const (1 : ℝ)).indicator hE_m) (hW_k hU)]
        simp_rw [← hind_eq]
        exact setIntegral_congr_ae hU_m
          ((hAdapt.condExp_joint_indicator k E_set hE).mono fun _ h _ ↦ h)
      have hrhs : (ν₂ (U ×ˢ E_set)).toReal =
          ∫ ω in W ⁻¹' U, ((ℙ_IS (μ_seq k ω)).prod ℙ₀).real E_set ∂P := by
        have hκ_meas : Measurable fun γ ↦ (κ_Γ γ).real E_set :=
          ENNReal.measurable_toReal.comp (Kernel.measurable_coe κ_Γ hE)
        rw [Measure.compProd_apply_prod hU hE,
          ← integral_toReal (Kernel.measurable_coe κ_Γ hE).aemeasurable
            (Eventually.of_forall fun γ ↦ measure_lt_top (κ_Γ γ) E_set)]
        change ∫ γ in U, (κ_Γ γ).real E_set ∂(P.map W) = _
        rw [setIntegral_map hU hκ_meas.aestronglyMeasurable hW_m.aemeasurable]
        refine setIntegral_congr_ae hU_m (Eventually.of_forall fun ω _ ↦ ?_)
        rw [Kernel.comap_apply]; dsimp only [W]; rw [hκ_eq ω]
      exact hlhs.trans hrhs.symm
    let F (q : (ℝ × α × EucV m) × (EucV r × EucV r)) : E := q.1.1 • Φ (q.1.2.1, q.2)
    have hF_m : Measurable F :=
      (measurable_fst.comp measurable_fst).smul
        (hΦ.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd))
    have hF_int_ν₂ : Integrable F ν₂ := by
      refine ⟨hF_m.aestronglyMeasurable, ?_⟩
      change ∫⁻ q, ‖F q‖ₑ ∂(ρ ⊗ₘ κ_Γ) < ⊤
      rw [Measure.lintegral_compProd hF_m.eNorm]
      have hinner_m : Measurable fun γ : ℝ × α × EucV m ↦
          ∫⁻ p, ‖F (γ, p)‖ₑ ∂(κ_Γ γ) :=
        hF_m.eNorm.lintegral_kernel_prod_right'
      rw [lintegral_map hinner_m hW_m]
      refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal B₀) fun ω ↦ ?_).trans_lt ?_
      · change ∫⁻ p, ‖(s.indicator (fun _ ↦ (1 : ℝ)) ω) • Φ (Z ω, p)‖ₑ ∂(κ_Γ (W ω)) ≤
          ENNReal.ofReal B₀
        rw [Kernel.comap_apply]; dsimp only [W]; rw [hκ_eq ω]
        have hle_pt (p : EucV r × EucV r) :
            ‖(s.indicator (fun _ ↦ (1 : ℝ)) ω) • Φ (Z ω, p)‖ₑ ≤ ‖Φ (Z ω, p)‖ₑ := by
          by_cases hω : ω ∈ s <;> simp [hω]
        refine (lintegral_mono hle_pt).trans ?_
        rw [← ofReal_integral_norm_eq_lintegral_eNorm (hB_int ω).1]
        exact ENNReal.ofReal_le_ofReal ((hB_int ω).2.trans (le_max_left B 0))
      · simp
    have hF_int_ν₁ : Integrable F ν₁ := hν_eq ▸ hF_int_ν₂
    have hF_int_P : Integrable (fun ω ↦ F (W ω, XY ω)) P :=
      (integrable_map_measure hF_m.aestronglyMeasurable (hW_m.prodMk hXY_m).aemeasurable).mp
        hF_int_ν₁
    refine ⟨hF_int_P, ?_⟩
    have hi1 : ∫ ω, F (W ω, XY ω) ∂P = ∫ q, F q ∂ν₁ :=
      (integral_map (hW_m.prodMk hXY_m).aemeasurable hF_m.aestronglyMeasurable).symm
    rw [hi1, hν_eq, Measure.integral_compProd hF_int_ν₂]
    have hg_m : StronglyMeasurable fun γ : ℝ × α × EucV m ↦ ∫ p, F (γ, p) ∂(κ_Γ γ) :=
      hF_m.stronglyMeasurable.integral_kernel_prod_right'
    rw [integral_map hW_m.aemeasurable hg_m.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [F]; rw [Kernel.comap_apply]; dsimp only [W]; rw [hκ_eq ω, integral_smul]
  have hint_main : Integrable (fun ω ↦ Φ (Z ω, XY ω)) P := by
    simpa using (hcore Set.univ MeasurableSet.univ).1
  let g (ω : Ω) : E := ∫ p, Φ (Z ω, p) ∂((ℙ_IS (μ_seq k ω)).prod ℙ₀)
  have hg_sm : StronglyMeasurable[ℱ k] g := by
    let κ_α : Kernel (α × EucV m) (EucV r × EucV r) := κ_prod.comap Prod.snd measurable_snd
    have : IsMarkovKernel κ_α := ⟨fun q ↦ by rw [Kernel.comap_apply]; infer_instance⟩
    have h1 : StronglyMeasurable fun q : α × EucV m ↦ ∫ p, Φ (q.1, p) ∂(κ_α q) :=
      (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
        ).stronglyMeasurable.integral_kernel_prod_right'
    have hg_eq : g = fun ω ↦ ∫ p, Φ ((Z ω, μ_seq k ω).1, p) ∂(κ_α (Z ω, μ_seq k ω)) := by
      funext ω; dsimp only [g, κ_α]; rw [Kernel.comap_apply, hκ_eq ω]
    rw [hg_eq]
    exact stronglyMeasurable_comp_pair (mΩ' := ℱ k) h1 hZ (hAdapt.stronglyMeasurable_μ k)
  have hg_int : Integrable g P := by
    refine Integrable.mono' (integrable_const B₀)
      (hg_sm.mono (ℱ.le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact (norm_integral_le_integral_norm _).trans ((hB_int ω).2.trans (le_max_left B 0))
  refine ⟨hint_main, hg_sm,
    (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le k) hint_main
      (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm⟩
  have h_eq := (hcore s hs).2
  have hl (f₀ : Ω → E) :
      ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω) • f₀ ω ∂P = ∫ ω in s, f₀ ω ∂P := by
    rw [← integral_indicator ((ℱ.le k) s hs)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ s <;> simp [hω])
  rw [← hl g, ← hl (fun ω ↦ Φ (Z ω, XY ω)), h_eq]

private lemma fiber_paramISStochGrad_bounds {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {ℙ_IS : EucV m → Measure (EucV r)} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) {θ : EucV s} (hθ : θ ∈ polyhedron A b)
    {μ : EucV m} (hμ : μ ∈ polyhedron C d) :
    Integrable (paramISStochGrad G ℓ μ θ) (ℙ_IS μ) ∧
      ∫ x₁, paramISStochGrad G ℓ μ θ x₁ ∂(ℙ_IS μ) = ∫ x, G θ x ∂ℙ₀ ∧
      ∫ x₁, ‖paramISStochGrad G ℓ μ θ x₁‖ ∂(ℙ_IS μ) ≤ G_M ^ 2 + 1 ∧
      Integrable (fun x₁ ↦ ‖paramISStochGrad G ℓ μ θ x₁‖ ^ 2) (ℙ_IS μ) ∧
      ∫ x₁, ‖paramISStochGrad G ℓ μ θ x₁‖ ^ 2 ∂(ℙ_IS μ) ≤ G_M ^ 2 := by
  have : IsProbabilityMeasure (ℙ_IS μ) := hF.isProb μ hμ
  have : ℙ₀.HaveLebesgueDecomposition (ℙ_IS μ) :=
    Measure.haveLebesgueDecomposition_of_sigmaFinite ℙ₀ (ℙ_IS μ)
  have hGθ_m : Measurable (G θ) := hG_meas.comp (measurable_const.prodMk measurable_id)
  have hm : AEStronglyMeasurable (paramISStochGrad G ℓ μ θ) (ℙ_IS μ) := by
    rw [paramISStochGrad_def]
    exact ((hF.measurable_ℓ μ hμ).smul hGθ_m).aestronglyMeasurable
  have hsq_int : Integrable (fun x₁ ↦ ‖paramISStochGrad G ℓ μ θ x₁‖ ^ 2) (ℙ_IS μ) := by
    refine ((integrable_rnDeriv_smul_iff (hF.absCont μ hμ)).mpr
      (hIS.integrable_G_sq θ hθ μ (hIS.polyhedron_subset_domain hμ))).congr ?_
    filter_upwards [hF.rnDeriv_ae_eq μ hμ] with x hx
    rw [smul_eq_mul, hx, paramISStochGrad_apply, norm_smul,
      Real.norm_of_nonneg (hF.nonneg_ℓ x μ)]; ring
  have hsq_le : ∫ x₁, ‖paramISStochGrad G ℓ μ θ x₁‖ ^ 2 ∂(ℙ_IS μ) ≤ G_M ^ 2 := by
    rw [hF.integral_norm_paramISStochGrad_sq_eq hμ G θ]; exact hIS.bound_G_sq θ hθ μ hμ
  have hint1 : Integrable (paramISStochGrad G ℓ μ θ) (ℙ_IS μ) :=
    (hsq_int.add (integrable_const 1)).mono' hm (Eventually.of_forall fun x ↦ by
      change ‖paramISStochGrad G ℓ μ θ x‖ ≤ ‖paramISStochGrad G ℓ μ θ x‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖paramISStochGrad G ℓ μ θ x‖ - 1)])
  have hle1 : ∫ x₁, ‖paramISStochGrad G ℓ μ θ x₁‖ ∂(ℙ_IS μ) ≤ G_M ^ 2 + 1 :=
    (integral_mono hint1.norm (hsq_int.add (integrable_const 1)) fun x ↦ by
      change ‖paramISStochGrad G ℓ μ θ x‖ ≤ ‖paramISStochGrad G ℓ μ θ x‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖paramISStochGrad G ℓ μ θ x‖ - 1)]).trans (by
      simp only [Pi.add_apply]
      rw [integral_add hsq_int (integrable_const 1), integral_const]
      simp only [probReal_univ, one_smul]; linarith)
  exact ⟨hint1, hF.integral_paramISStochGrad_eq hμ G θ, hle1, hsq_int, hsq_le⟩

private lemma fiber_isVarStochGrad_bounds {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m}
    {d : Fin q → ℝ} {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m}
    {G_M H_M : ℝ} (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    {θ : EucV s} (hθ : θ ∈ polyhedron A b) {μ : EucV m} (hμ : μ ∈ polyhedron C d) :
    Integrable (isVarStochGrad A b G ℓ θ μ) ℙ₀ ∧
      ∫ x₂, isVarStochGrad A b G ℓ θ μ x₂ ∂ℙ₀ = gradient (isVarObj A b ℙ₀ G ℓ θ) μ ∧
      ∫ x₂, ‖isVarStochGrad A b G ℓ θ μ x₂‖ ∂ℙ₀ ≤ H_M ^ 2 + 1 ∧
      Integrable (fun x₂ ↦ ‖isVarStochGrad A b G ℓ θ μ x₂‖ ^ 2) ℙ₀ ∧
      ∫ x₂, ‖isVarStochGrad A b G ℓ θ μ x₂‖ ^ 2 ∂ℙ₀ ≤ H_M ^ 2 := by
  have hGθ_m : AEStronglyMeasurable (G θ) ℙ₀ :=
    (hG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hℓ_m : ∀ μ' ∈ U_ℳ, AEStronglyMeasurable (fun x ↦ ℓ x μ') ℙ₀ := fun μ' _ ↦
    (hℓ_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hV_int (μ' : EucV m) (hμ' : μ' ∈ U_ℳ) := hIS.integrable_isVarLoss hθ hGθ_m hℓ_m hμ'
  have hμU := hIS.polyhedron_subset_domain hμ
  obtain ⟨hint1, hgrad⟩ :=
    (convexOn_and_hasGradientAt_isVarObj A b G θ hIS.isOpen_domain hIS.isClass hV_int).2 μ hμU
  have hpt_sq (x : EucV r) : ‖isVarStochGrad A b G ℓ θ μ x‖ ^ 2 =
      ‖activeProjector A b θ (G θ x)‖ ^ 4 * ‖gradient (fun μ' ↦ ℓ x μ') μ‖ ^ 2 := by
    rw [isVarStochGrad_apply, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]; ring
  have hsq_int : Integrable (fun x₂ ↦ ‖isVarStochGrad A b G ℓ θ μ x₂‖ ^ 2) ℙ₀ := by
    simp_rw [hpt_sq]; exact hIS.integrable_H_sq θ hθ μ hμ
  have hsq_le : ∫ x₂, ‖isVarStochGrad A b G ℓ θ μ x₂‖ ^ 2 ∂ℙ₀ ≤ H_M ^ 2 := by
    simp_rw [hpt_sq]; exact hIS.bound_H_sq θ hθ μ hμ
  have hle1 : ∫ x₂, ‖isVarStochGrad A b G ℓ θ μ x₂‖ ∂ℙ₀ ≤ H_M ^ 2 + 1 :=
    (integral_mono hint1.norm (hsq_int.add (integrable_const 1)) fun x ↦ by
      change ‖isVarStochGrad A b G ℓ θ μ x‖ ≤ ‖isVarStochGrad A b G ℓ θ μ x‖ ^ 2 + 1
      nlinarith [sq_nonneg (‖isVarStochGrad A b G ℓ θ μ x‖ - 1)]).trans (by
      simp only [Pi.add_apply]
      rw [integral_add hsq_int (integrable_const 1), integral_const]
      simp only [probReal_univ, one_smul]; linarith)
  exact ⟨hint1, hgrad.gradient.symm, hle1, hsq_int, hsq_le⟩

/-- General adapted `(θ_seq, μ_seq)` conditional expectation and conditional second-moment bound
for `paramISStochGrad` under `IsAdaptiveISSampling`. -/
theorem condExp_and_second_moment_paramISStochGrad
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
    {ℙ_IS : EucV m → Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    {θ_seq : ℕ → Ω → EucV s} {μ_seq : ℕ → Ω → EucV m} {X_IS X_nom : ℕ → Ω → EucV r}
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS μ_seq X_IS X_nom) (k : ℕ)
    (hθ_sm : StronglyMeasurable[ℱ k] (θ_seq k)) (hθ_mem : ∀ ω, θ_seq k ω ∈ polyhedron A b)
    (hμ_mem : ∀ ω, μ_seq k ω ∈ polyhedron C d) :
    let G_k := fun ω ↦ paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω)
    Integrable G_k P ∧ P[G_k | ℱ k] =ᵐ[P] (fun ω ↦ gradient f (θ_seq k ω)) ∧
      Integrable (fun ω ↦ ‖G_k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖G_k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G_M ^ 2 := by
  dsimp only
  have hM_meas := (isClosed_polyhedron C d).measurableSet
  have hZ : StronglyMeasurable[ℱ k] fun ω ↦ (θ_seq k ω, μ_seq k ω) :=
    hθ_sm.prodMk (hAdapt.stronglyMeasurable_μ k)
  have hΦG := measurable_paramISStochGrad_uncurry (s := s) (r := r) (m := m) hG_meas hℓ_meas
  let Φ₁ (z : (EucV s × EucV m) × (EucV r × EucV r)) : EucV s :=
    paramISStochGrad G ℓ z.1.2 z.1.1 z.2.1
  have hΦ₁_m : Measurable Φ₁ :=
    hΦG.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hdis₁ := hAdapt.integrable_and_condExp_ae_eq_integral_prod k hM_meas hμ_mem hF.isProb hZ
    hΦ₁_m (B := G_M ^ 2 + 1) fun ω ↦ by
      have hf_b := fiber_paramISStochGrad_bounds hF hIS hG_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (μ_seq k ω) (hμ_mem ω)
      refine ⟨hf_b.1.comp_fst ℙ₀, ?_⟩
      dsimp only [Φ₁]
      rw [integral_prod _ (hf_b.1.norm.comp_fst ℙ₀)]
      simpa using hf_b.2.2.1
  have hce₁ : P[fun ω ↦ paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω) | ℱ k] =ᵐ[P]
      fun ω ↦ gradient f (θ_seq k ω) :=
    hdis₁.2.2.trans (Eventually.of_forall fun ω ↦ by
      have hf_b := fiber_paramISStochGrad_bounds hF hIS hG_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (μ_seq k ω) (hμ_mem ω)
      dsimp only [Φ₁]
      rw [integral_prod _ (hf_b.1.comp_fst ℙ₀)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [hf_b.2.1, hmean (θ_seq k ω) (hθ_mem ω)])
  let Φ₂ (z : (EucV s × EucV m) × (EucV r × EucV r)) : ℝ := ‖Φ₁ z‖ ^ 2
  have hΦ₂_m : Measurable Φ₂ := hΦ₁_m.norm.pow_const 2
  have hdis₂ := hAdapt.integrable_and_condExp_ae_eq_integral_prod k hM_meas hμ_mem hF.isProb hZ
    hΦ₂_m (B := G_M ^ 2) fun ω ↦ by
      have hf_b := fiber_paramISStochGrad_bounds hF hIS hG_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (μ_seq k ω) (hμ_mem ω)
      refine ⟨hf_b.2.2.2.1.comp_fst ℙ₀, ?_⟩
      dsimp only [Φ₂, Φ₁]
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [integral_prod _ (hf_b.2.2.2.1.comp_fst ℙ₀)]; simpa using hf_b.2.2.2.2
  have hce₂ : P[fun ω ↦ ‖paramISStochGrad G ℓ (μ_seq k ω) (θ_seq k ω) (X_IS k ω)‖ ^ 2 | ℱ k]
      ≤ᵐ[P] fun _ ↦ G_M ^ 2 :=
    hdis₂.2.2.le.trans (Eventually.of_forall fun ω ↦ by
      have hf_b := fiber_paramISStochGrad_bounds hF hIS hG_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (μ_seq k ω) (hμ_mem ω)
      dsimp only [Φ₂, Φ₁]
      rw [integral_prod _ (hf_b.2.2.2.1.comp_fst ℙ₀)]; simpa using hf_b.2.2.2.2)
  exact ⟨hdis₁.1, hce₁, hdis₂.1, hce₂⟩

section CoupledCondExp
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P] {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
  {U_ℳ : Set (EucV m)} {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀]
  {ℙ_IS : EucV m → Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
  {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} {G_M H_M : ℝ}
  {α_seq : ℕ → ℝ} {X_IS X_nom : ℕ → Ω → EucV r} {θ₀ : EucV s} {μ₀ : EucV m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ℙ₀] in
private lemma coupledNDA_cond_setup
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    StronglyMeasurable[ℱ k] (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) ∧
      StronglyMeasurable[ℱ k] (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) ∧
      (∀ ω, coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω ∈ polyhedron A b) ∧
      (∀ ω, coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω ∈ polyhedron C d) :=
  let hsm := stronglyMeasurable_coupledNDA ℱ A b C d hIS.isOpen_domain
    hIS.polyhedron_subset_domain hG_meas hℓ_meas hIS.isClass.differentiableAt α_seq
    hAdapt.stronglyMeasurable_X_IS hAdapt.stronglyMeasurable_X_nom θ₀ hμ₀ k
  ⟨hsm.1, hsm.2.1, coupledNDATheta_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hθ₀ k,
    coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k⟩

private lemma condExp_coupledGSeq_bundle (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    let G_k := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k
    Integrable G_k P ∧
      P[G_k | ℱ k] =ᵐ[P]
        (fun ω ↦ gradient f (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)) ∧
      Integrable (fun ω ↦ ‖G_k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖G_k ω‖ ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ G_M ^ 2 := by
  have hst := coupledNDA_cond_setup hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hc := condExp_and_second_moment_paramISStochGrad hF hIS hG_meas hℓ_meas hmean hAdapt k
    hst.1 hst.2.2.1 hst.2.2.2
  have hG_eq : coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k = fun ω ↦
      paramISStochGrad G ℓ (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)
        (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (X_IS k ω) := by
    funext ω; exact coupledGSeq_apply A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω
  rw [hG_eq]; exact hc

/-- Conditional unbiasedness `P[G_k | ℱ k] =ᵐ[P] ∇f(θ_k)` along coupled NDA. -/
theorem condExp_coupledGSeq (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    Integrable (coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) P ∧
      P[coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k | ℱ k] =ᵐ[P]
        fun ω ↦ gradient f (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) :=
  let hb := condExp_coupledGSeq_bundle hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k
  ⟨hb.1, hb.2.1⟩

/-- Conditional second-moment bound `P[‖G_k‖² | ℱ k] ≤ᵐ[P] G_M²` along coupled NDA. -/
theorem condExp_norm_coupledGSeq_sq_le (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    Integrable (fun ω ↦ ‖coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ G_M ^ 2 :=
  (condExp_coupledGSeq_bundle hF hIS hG_meas hℓ_meas hmean hθ₀ hμ₀ hAdapt k).2.2

/-- Conditional unbiasedness `P[H_k | ℱ k] =ᵐ[P] ∇_μ v(θ_k, μ_k)` along coupled NDA. -/
theorem condExp_coupledHSeq (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    Integrable (coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k) P ∧
      StronglyMeasurable[ℱ k] (fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ
        (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
        (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)) ∧
      P[coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k | ℱ k] =ᵐ[P]
        fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ
          (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
          (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by
  obtain ⟨hθ_sm, hμ_sm, hθ_mem, hμ_mem⟩ :=
    coupledNDA_cond_setup hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hΦH := measurable_domISVarStochGrad A b hIS.isOpen_domain hG_meas hℓ_meas
    hIS.isClass.differentiableAt
  let Φ₁ (z : (EucV s × EucV m) × (EucV r × EucV r)) : EucV m :=
    domISVarStochGrad A b U_ℳ G ℓ (z.1, z.2.2)
  have hΦ₁_m : Measurable Φ₁ :=
    hΦH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hH_eq : coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k =
      fun ω ↦ Φ₁ ((coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω,
        coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω), (X_IS k ω, X_nom k ω)) := by
    funext ω; dsimp only [Φ₁]
    rw [coupledHSeq_apply,
      domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
  have hdis := hAdapt.integrable_and_condExp_ae_eq_integral_prod k
    (isClosed_polyhedron C d).measurableSet hμ_mem hF.isProb (hθ_sm.prodMk hμ_sm) hΦ₁_m
    (B := H_M ^ 2 + 1) fun ω ↦ by
      have hf_b := fiber_isVarStochGrad_bounds hIS hG_meas hℓ_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (hμ_mem ω)
      dsimp only [Φ₁]
      simp_rw [domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
      refine ⟨hf_b.1.comp_snd (ℙ_IS _), ?_⟩
      rw [integral_prod _ (hf_b.1.norm.comp_snd (ℙ_IS _))]; simpa using hf_b.2.2.1
  have hgrad_eq : (fun ω ↦ ∫ p, Φ₁ ((coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω,
        coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω), p)
        ∂((ℙ_IS (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω)).prod ℙ₀)) =
      fun ω ↦ gradient (isVarObj A b ℙ₀ G ℓ
        (coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω))
        (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) := by
    funext ω
    have hf_b := fiber_isVarStochGrad_bounds hIS hG_meas hℓ_meas (hθ_mem ω) (hμ_mem ω)
    have := hF.isProb (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (hμ_mem ω)
    dsimp only [Φ₁]
    simp_rw [domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
    rw [integral_prod _ (hf_b.1.comp_snd (ℙ_IS _))]
    simp only [integral_const, probReal_univ, one_smul]
    rw [hf_b.2.1]
  rw [hH_eq]
  rw [hgrad_eq] at hdis
  exact hdis

/-- Conditional second-moment bound `P[‖H_k‖² | ℱ k] ≤ᵐ[P] H_M²` along coupled NDA. -/
theorem condExp_norm_coupledHSeq_sq_le (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom) (k : ℕ) :
    Integrable (fun ω ↦ ‖coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun _ ↦ H_M ^ 2 := by
  obtain ⟨hθ_sm, hμ_sm, hθ_mem, hμ_mem⟩ :=
    coupledNDA_cond_setup hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hΦH := measurable_domISVarStochGrad A b hIS.isOpen_domain hG_meas hℓ_meas
    hIS.isClass.differentiableAt
  let Φ₂ (z : (EucV s × EucV m) × (EucV r × EucV r)) : ℝ :=
    ‖domISVarStochGrad A b U_ℳ G ℓ (z.1, z.2.2)‖ ^ 2
  have hΦ₂_m : Measurable Φ₂ :=
    ((hΦH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).norm).pow_const 2
  have hH_eq : (fun ω ↦ ‖coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω‖ ^ 2) =
      fun ω ↦ Φ₂ ((coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω,
        coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω), (X_IS k ω, X_nom k ω)) := by
    funext ω; dsimp only [Φ₂]
    rw [coupledHSeq_apply,
      domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
  have hdis := hAdapt.integrable_and_condExp_ae_eq_integral_prod k
    (isClosed_polyhedron C d).measurableSet hμ_mem hF.isProb (hθ_sm.prodMk hμ_sm) hΦ₂_m
    (B := H_M ^ 2) fun ω ↦ by
      have hf_b := fiber_isVarStochGrad_bounds hIS hG_meas hℓ_meas (hθ_mem ω) (hμ_mem ω)
      have := hF.isProb (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (hμ_mem ω)
      dsimp only [Φ₂]
      simp_rw [domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
      refine ⟨hf_b.2.2.2.1.comp_snd (ℙ_IS _), ?_⟩
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      rw [integral_prod _ (hf_b.2.2.2.1.comp_snd (ℙ_IS _))]
      simpa using hf_b.2.2.2.2
  rw [hH_eq]
  refine ⟨hdis.1, hdis.2.2.le.trans (Eventually.of_forall fun ω ↦ ?_)⟩
  have hf_b := fiber_isVarStochGrad_bounds hIS hG_meas hℓ_meas (hθ_mem ω) (hμ_mem ω)
  have := hF.isProb (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω) (hμ_mem ω)
  dsimp only [Φ₂]
  simp_rw [domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
  rw [integral_prod _ (hf_b.2.2.2.1.comp_snd (ℙ_IS _))]
  simpa using hf_b.2.2.2.2

private lemma centered_inner_fiber_bounds {n : ℕ} {ν : Measure (EucV r)} [IsProbabilityMeasure ν]
    (t : EucV n) {g : EucV r → EucV n} (hg : Integrable g ν) {M : ℝ}
    (hg_le : ∫ x, ‖g x‖ ∂ν ≤ M) :
    let c := ∫ x, g x ∂ν
    Integrable (fun x ↦ ⟪t, g x - c⟫) ν ∧ (∫ x, ⟪t, g x - c⟫ ∂ν = 0) ∧
      (∫ x, ‖⟪t, g x - c⟫‖ ∂ν ≤ 2 * ‖t‖ * M) ∧ 0 ≤ M := by
  dsimp only; set c := ∫ x, g x ∂ν
  have hc_le : ‖c‖ ≤ M := (norm_integral_le_integral_norm g).trans hg_le
  have hM_nn : 0 ≤ M := (norm_nonneg c).trans hc_le
  have hsub : Integrable (fun x ↦ g x - c) ν := hg.sub (integrable_const c)
  have hint : Integrable (fun x ↦ ⟪t, g x - c⟫) ν := (innerSL ℝ t).integrable_comp hsub
  have hzero : ∫ x, ⟪t, g x - c⟫ ∂ν = 0 := by
    have hc_comm := (innerSL ℝ t).integral_comp_comm hsub
    change ∫ x, ⟪t, g x - c⟫ ∂ν = ⟪t, ∫ x, (g x - c) ∂ν⟫ at hc_comm
    rw [hc_comm, integral_sub hg (integrable_const c), integral_const]
    simp [c]
  have hdom : Integrable (fun x ↦ ‖t‖ * (‖g x‖ + M)) ν :=
    (hg.norm.add (integrable_const M)).const_mul ‖t‖
  have hle : ∫ x, ‖⟪t, g x - c⟫‖ ∂ν ≤ 2 * ‖t‖ * M := by
    refine (integral_mono hint.norm hdom fun x ↦ ?_).trans ?_
    · dsimp only
      exact (norm_inner_le_norm t (g x - c)).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le (g x) c).trans (add_le_add_right hc_le _)) (norm_nonneg t))
    · rw [integral_const_mul, integral_add hg.norm (integrable_const M), integral_const]
      simp only [probReal_univ, one_smul]; nlinarith [norm_nonneg t]
  exact ⟨hint, hzero, hle, hM_nn⟩

/-- Conditional cross-covariance of `G_k - ∇f(θ_k)` and `H_k - ∇_μ v(θ_k, μ_k)` vanishes
`P`-almost everywhere by conditional product-measure independence. -/
theorem condExp_cross_coupledNoise_eq_zero (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hθ₀ : θ₀ ∈ polyhedron A b) (hμ₀ : μ₀ ∈ polyhedron C d)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀) X_IS X_nom)
    (k : ℕ) (t₁ : EucV s) (t₂ : EucV m) :
    let θ_k := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k
    let μ_k := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k
    let cross := fun ω ↦
      ⟪t₁, coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω - gradient f (θ_k ω)⟫ *
      ⟪t₂, coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
        gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫
    Integrable cross P ∧ P[cross | ℱ k] =ᵐ[P] 0 := by
  dsimp only
  set θ_k := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k
  set μ_k := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k
  obtain ⟨hθ_sm, hμ_sm, hθ_mem, hμ_mem⟩ :=
    coupledNDA_cond_setup hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k
  have hgv_sm := (condExp_coupledHSeq hF hIS hG_meas hℓ_meas hθ₀ hμ₀ hAdapt k).2.1
  have hgf_sm : StronglyMeasurable[ℱ k] (fun ω ↦ gradient f (θ_k ω)) :=
    stronglyMeasurable_comp_measurable (mΩ' := ℱ k) (TauCeti.measurable_gradient f) hθ_sm
  let Z (ω : Ω) : (EucV s × EucV m) × (EucV s × EucV m) :=
    ((θ_k ω, μ_k ω), (gradient f (θ_k ω), gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)))
  have hZ_sm : StronglyMeasurable[ℱ k] Z :=
    (hθ_sm.prodMk hμ_sm).prodMk (hgf_sm.prodMk hgv_sm)
  have hΦG := measurable_paramISStochGrad_uncurry (s := s) (r := r) (m := m) hG_meas hℓ_meas
  have hΦH := measurable_domISVarStochGrad A b hIS.isOpen_domain hG_meas hℓ_meas
    hIS.isClass.differentiableAt
  let Φ (z : ((EucV s × EucV m) × (EucV s × EucV m)) × (EucV r × EucV r)) : ℝ :=
    ⟪t₁, paramISStochGrad G ℓ z.1.1.2 z.1.1.1 z.2.1 - z.1.2.1⟫ *
      ⟪t₂, domISVarStochGrad A b U_ℳ G ℓ (z.1.1, z.2.2) - z.1.2.2⟫
  have hΦ_m : Measurable Φ := by
    have hm1 : Measurable fun z : ((EucV s × EucV m) × (EucV s × EucV m)) × (EucV r × EucV r) ↦
        paramISStochGrad G ℓ z.1.1.2 z.1.1.1 z.2.1 - z.1.2.1 :=
      (hΦG.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp measurable_snd))).sub
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hm2 : Measurable fun z : ((EucV s × EucV m) × (EucV s × EucV m)) × (EucV r × EucV r) ↦
        domISVarStochGrad A b U_ℳ G ℓ (z.1.1, z.2.2) - z.1.2.2 :=
      (hΦH.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.comp measurable_snd))).sub
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    exact ((innerSL ℝ t₁).measurable.comp hm1).mul ((innerSL ℝ t₂).measurable.comp hm2)
  have hcross_eq : (fun ω ↦
      ⟪t₁, coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω - gradient f (θ_k ω)⟫ *
      ⟪t₂, coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ k ω -
        gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫) =
      fun ω ↦ Φ (Z ω, (X_IS k ω, X_nom k ω)) := by
    funext ω; dsimp only [Φ, Z]
    rw [coupledGSeq_apply, coupledHSeq_apply,
      domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
  let B_prod : ℝ := (2 * ‖t₁‖ * (G_M ^ 2 + 1)) * (2 * ‖t₂‖ * (H_M ^ 2 + 1))
  have hfib (ω : Ω) : Integrable (fun p ↦ Φ (Z ω, p)) ((ℙ_IS (μ_k ω)).prod ℙ₀) ∧
      (∫ p, ‖Φ (Z ω, p)‖ ∂((ℙ_IS (μ_k ω)).prod ℙ₀) ≤ B_prod) ∧
      ∫ p, Φ (Z ω, p) ∂((ℙ_IS (μ_k ω)).prod ℙ₀) = 0 := by
    have hfG := fiber_paramISStochGrad_bounds hF hIS hG_meas (hθ_mem ω) (hμ_mem ω)
    have hfH := fiber_isVarStochGrad_bounds hIS hG_meas hℓ_meas (hθ_mem ω) (hμ_mem ω)
    have := hF.isProb (μ_k ω) (hμ_mem ω)
    have hb₁ := centered_inner_fiber_bounds t₁ hfG.1 hfG.2.2.1
    have hb₂ := centered_inner_fiber_bounds t₂ hfH.1 hfH.2.2.1
    rw [hfG.2.1, hmean (θ_k ω) (hθ_mem ω)] at hb₁
    rw [hfH.2.1] at hb₂
    have hfib_eq : (fun p : EucV r × EucV r ↦ Φ (Z ω, p)) = fun p ↦
        ⟪t₁, paramISStochGrad G ℓ (μ_k ω) (θ_k ω) p.1 - gradient f (θ_k ω)⟫ *
        ⟪t₂, isVarStochGrad A b G ℓ (θ_k ω) (μ_k ω) p.2 -
          gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫ := by
      funext p; dsimp only [Φ, Z]
      rw [domISVarStochGrad_eq_of_mem (hIS.polyhedron_subset_domain (hμ_mem ω))]
    have hfib_norm_eq : (fun p : EucV r × EucV r ↦ ‖Φ (Z ω, p)‖) = fun p ↦
        ‖⟪t₁, paramISStochGrad G ℓ (μ_k ω) (θ_k ω) p.1 - gradient f (θ_k ω)⟫‖ *
        ‖⟪t₂, isVarStochGrad A b G ℓ (θ_k ω) (μ_k ω) p.2 -
          gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫‖ := by
      funext p; rw [congrFun hfib_eq p, norm_mul]
    rw [hfib_eq]
    refine ⟨hb₁.1.mul_prod hb₂.1, ?_, ?_⟩
    · rw [hfib_norm_eq, MeasureTheory.integral_prod_mul
        (f := fun x : EucV r ↦
          ‖⟪t₁, paramISStochGrad G ℓ (μ_k ω) (θ_k ω) x - gradient f (θ_k ω)⟫‖)
        (g := fun y : EucV r ↦
          ‖⟪t₂, isVarStochGrad A b G ℓ (θ_k ω) (μ_k ω) y -
            gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫‖)]
      exact mul_le_mul hb₁.2.2.1 hb₂.2.2.1 (integral_nonneg fun _ ↦ norm_nonneg _)
        (by have := hb₁.2.2.2; positivity)
    · rw [MeasureTheory.integral_prod_mul
        (f := fun x : EucV r ↦
          ⟪t₁, paramISStochGrad G ℓ (μ_k ω) (θ_k ω) x - gradient f (θ_k ω)⟫)
        (g := fun y : EucV r ↦
          ⟪t₂, isVarStochGrad A b G ℓ (θ_k ω) (μ_k ω) y -
            gradient (isVarObj A b ℙ₀ G ℓ (θ_k ω)) (μ_k ω)⟫),
        hb₁.2.1, hb₂.2.1, mul_zero]
  have hdis := hAdapt.integrable_and_condExp_ae_eq_integral_prod k
    (isClosed_polyhedron C d).measurableSet hμ_mem hF.isProb hZ_sm hΦ_m (B := B_prod)
    fun ω ↦ ⟨(hfib ω).1, (hfib ω).2.1⟩
  rw [hcross_eq]
  exact ⟨hdis.1, hdis.2.2.trans (Eventually.of_forall fun ω ↦ (hfib ω).2.2)⟩
end CoupledCondExp

end Papers.arxiv_2504_03560
