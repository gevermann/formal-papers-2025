module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Jaenada, Juan Manuel Millán, Leandro
   Pardo, "Robust Estimation in Step-Stress Experiments under Exponential Lifetime
   Distributions", arXiv:2506.04445 (v1), https://arxiv.org/abs/2506.04445v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.DeltaMethod
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Probability.Moments.Covariance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-! # Asymptotic Tools for i.i.d. $M$- and $Z$-Estimators -/

public section
open Filter MeasureTheory ProbabilityTheory Real Set WithLp
open Metric (closedBall mem_closedBall mem_closedBall_self mem_ball)
open ContinuousLinearMap (toSpanSingleton toSpanSingleton_apply norm_toSpanSingleton smulRightL)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology
namespace Papers.arxiv_2506_04445

/-! ### 1. Multivariate and Scalar i.i.d. Lindeberg–Lévy CLTs -/
private lemma congr_target_law {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)] {P :
  (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
  [IsProbabilityMeasure P₁] [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
  [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : (i : J) → Ω i → E} {Z₁ : Ω₁
  → E} {Z₂ : Ω₂ → E} {l : Filter J} (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap :
  P₁.map Z₁ = P₂.map Z₂) : TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ :=
  let h : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  ⟨fun p ↦ ⟨p.forall_aemeasurable, hZ₂, h ▸ p.tendsto⟩,
    fun p ↦ ⟨p.forall_aemeasurable, hZ₁, h.symm ▸ p.tendsto⟩⟩

/-- Coordinate `(a, b)` of `TauCeti.covMatrix (P.map X)` equals `cov[X · a, X · b; P]`. -/
theorem covMatrix_map_apply {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω} {X : Ω →
  EuclideanSpace ℝ ι} (hX : MemLp X 2 P) (a b : ι) : TauCeti.covMatrix (P.map X) a b = cov[fun ω ↦ X
  ω a, fun ω ↦ X ω b; P] := by
  rw [TauCeti.covMatrix_apply, covariance_map_fun (by fun_prop) (by fun_prop)
    hX.aestronglyMeasurable.aemeasurable]

/-- Pushforward covariance matrix `TauCeti.covMatrix (P.map X)` is positive semidefinite. -/
theorem posSemidef_covMatrix_map {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 P) : (TauCeti.covMatrix (P.map
  X)).PosSemidef :=
  TauCeti.posSemidef_covMatrix (P.map X)
    ((memLp_map_measure_iff aestronglyMeasurable_id hX.aestronglyMeasurable.aemeasurable).mpr hX)

/-- Gaussian Cramér–Wold projection characterization on `EuclideanSpace ℝ ι`. -/
theorem tendstoInDistribution_multivariateGaussian_iff {J ι Ω' : Type*} [Fintype ι] [DecidableEq ι]
  {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i,
  IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {l :
  Filter J} [l.IsCountablyGenerated] {X : (i : J) → Ω i → EuclideanSpace ℝ ι} {Z : Ω' →
  EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (hX : ∀ i,
  AEMeasurable (X i) (P i)) (hZ : HasLaw Z (multivariateGaussian m S) P') : TendstoInDistribution X
  l Z P P' ↔ ∀ u : EuclideanSpace ℝ ι, TendstoInDistribution (fun i ω ↦ ⟪X i ω, u⟫) l (id : ℝ → ℝ) P
  (gaussianReal ⟪m, u⟫ (NNReal.mk (u.ofLp ⬝ᵥ S.mulVec u.ofLp) (hS.dotProduct_mulVec_nonneg
  u.ofLp))) := by
  refine Iff.trans ⟨fun h u ↦ h.continuous_comp (g := fun x : EuclideanSpace ℝ ι ↦ ⟪x, u⟫)
    (continuous_id.inner continuous_const), fun h ↦ (tendstoInDistribution_iff_forall_seq_tendsto
    hX hZ.aemeasurable).mpr fun s hs ↦ TendstoInDistribution.of_tendsto_charFun (fun n ↦ hX (s n))
    hZ.aemeasurable fun u ↦ (charFun_map_eq_charFun_map_inner_one hZ.aemeasurable u).symm ▸ (((h
    u).comp_tendsto hs).tendsto_charFun 1).congr fun n ↦ (charFun_map_eq_charFun_map_inner_one (hX
    (s n)) u).symm⟩ (forall_congr' fun u ↦ ?_); have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦
    ⟪z, u⟫) := (by fun_prop); have hnn : 0 ≤ u.ofLp ⬝ᵥ S.mulVec u.ofLp :=
    hS.dotProduct_mulVec_nonneg u.ofLp; have hv : ⟪u, S.toEuclideanLin u⟫.toNNReal = NNReal.mk
    (u.ofLp ⬝ᵥ S.mulVec u.ofLp) hnn := NNReal.coe_injective (by
      rw [show ⟪u, S.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ S.mulVec u.ofLp by simp only [PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        mul_comm], Real.coe_toNNReal _ hnn]; rfl)
  refine congr_target_law (hm.comp_aemeasurable hZ.aemeasurable) aemeasurable_id (by
    change P'.map ((fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) ∘ Z) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hZ.aemeasurable, hZ.map_eq, show (fun
      z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) = fun z ↦ ⟪u, z⟫ from funext fun z ↦ real_inner_comm u z,
      TauCeti.Probability.map_inner_multivariateGaussian m u hS, real_inner_comm m u, hv,
      Measure.map_id])

/-- **Multivariate i.i.d. Lindeberg–Lévy CLT** on `EuclideanSpace ℝ ι`. -/
theorem tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian {ι Ω Ω' : Type*} [Fintype
  ι] [DecidableEq ι] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace
  Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → EuclideanSpace ℝ ι} {Z : Ω' →
  EuclideanSpace ℝ ι} (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hLp :
  MemLp (X 0) 2 P) (hZ : HasLaw Z (multivariateGaussian 0 (TauCeti.covMatrix (P.map (X 0)))) P') :
  TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫
  ω', X 0 ω' ∂P)) atTop Z (fun _ ↦ P) P' := by
  have hS := posSemidef_covMatrix_map hLp; have hms (n : ℕ) : AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ •
      (∑ k ∈ Finset.range n, X k ω - (n : ℝ) • ∫ ω', X 0 ω' ∂P)) P := (measurable_const_smul
    _).comp_aemeasurable ((Finset.aemeasurable_fun_sum _ fun k _ ↦
      (hident k).aemeasurable_fst).sub_const _)
  rw [tendstoInDistribution_multivariateGaussian_iff hS hms hZ]; intro u
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ⟪X k ω, u⟫; have hnn : 0 ≤ u.ofLp ⬝ᵥ
    (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp := hS.dotProduct_mulVec_nonneg u.ofLp
  have hm : Measurable (fun z : EuclideanSpace ℝ ι ↦ ⟪z, u⟫) := (by fun_prop)
  let vu : ℝ≥0 := NNReal.mk (u.ofLp ⬝ᵥ (TauCeti.covMatrix (P.map (X 0))).mulVec u.ofLp) hnn
  have hv_eq : Var[Y 0; P].toNNReal = vu := NNReal.coe_injective (by
    have hXm := hLp.aestronglyMeasurable.aemeasurable; have hmap := (memLp_map_measure_iff
      aestronglyMeasurable_id hXm).mpr hLp; rw [show Var[Y 0; P] = u.ofLp ⬝ᵥ (TauCeti.covMatrix
      (P.map (X 0))).mulVec u.ofLp by rw [show Y 0 = (fun z : EuclideanSpace ℝ ι ↦ ⟪u, z⟫) ∘ X 0
        from funext fun ω ↦ real_inner_comm u (X 0 ω), ← variance_map (by fun_prop) hXm,
        ← covariance_self (by fun_prop), ← covarianceBilin_apply_eq_cov hmap,
        TauCeti.covarianceBilin_eq_covMatrix (P.map (X 0)) hmap u u]; simp only [PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        mul_comm], Real.coe_toNNReal _ hnn]; rfl)
  have hpt (n : ℕ) (ω : Ω) : (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, Y k ω - (n : ℝ) *
      ∫ ω', Y 0 ω' ∂P) = ⟪(√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, X k ω - (n : ℝ) •
      ∫ ω', X 0 ω' ∂P), u⟫ := (by
    rw [show ∫ ω', Y 0 ω' ∂P = ⟪∫ ω', X 0 ω' ∂P, u⟫ by rw [show Y 0 = fun ω' ↦ innerSL ℝ u (X 0 ω')
        from funext fun ω' ↦ real_inner_comm u (X 0 ω'), (innerSL ℝ u).integral_comp_comm
        (hLp.integrable one_le_two), innerSL_apply_apply, real_inner_comm], real_inner_smul_left,
      inner_sub_left, sum_inner, real_inner_smul_left])
  simpa only [inner_zero_left, hpt] using tendstoInDistribution_inv_sqrt_mul_sum_sub (X := Y)
    (P' := gaussianReal 0 vu) (Y := id) (hv_eq ▸ HasLaw.id) ((show Y 0 = ⇑(innerSL ℝ u) ∘ X 0
      from funext fun ω ↦ real_inner_comm u (X 0 ω)) ▸ (innerSL ℝ u).comp_memLp' hLp)
    (hindep.comp (fun _ z ↦ ⟪z, u⟫) fun _ ↦ hm) fun k ↦ (hident k).comp hm

/-- **Scalar i.i.d. Lindeberg–Lévy CLT** on `ℝ`. -/
theorem tendstoInDistribution_inv_sqrt_mul_sum_sub_gaussianReal {Ω Ω' : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hindep : iIndepFun X P) (hident : ∀ k,
  IdentDistrib (X k) (X 0) P P) (hLp : MemLp (X 0) 2 P) (hZ : HasLaw Z (gaussianReal 0 Var[X 0;
  P].toNNReal) P') : TendstoInDistribution (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * (∑ k ∈ Finset.range n, X
  k ω - (n : ℝ) * ∫ ω', X 0 ω' ∂P)) atTop Z (fun _ ↦ P) P' :=
  tendstoInDistribution_inv_sqrt_mul_sum_sub hZ hLp hindep hident

/-! ### 2. Normed Slutsky Perturbation, Bahadur Linearization, and Huber Sandwich -/

/-- **Metric Slutsky perturbation** via `Measure.real` norm-difference convergence to `0`. -/
theorem tendstoInDistribution_of_tendsto_measureReal_norm_sub_ge {ι E Ω' : Type*} {Ω : ι → Type*} [∀
  i, MeasurableSpace (Ω i)] {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] [NormedAddCommGroup E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] {l : Filter ι}
  [l.IsCountablyGenerated] {U Y : (i : ι) → Ω i → E} {Z : Ω' → E} (hU : TendstoInDistribution U l Z
  μ μ') (hY : ∀ i, AEMeasurable (Y i) (μ i)) (hdiff : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (μ i).real
  {ω | ε ≤ ‖Y i ω - U i ω‖}) l (𝓝 0)) : TendstoInDistribution Y l Z μ μ' :=
  have hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ μ i {ω | ε ≤ ‖Y i ω - U i ω‖}) l (𝓝 0) :=
    fun ε hε ↦ (by
      simpa only [ENNReal.ofReal_zero] using (ENNReal.tendsto_ofReal
        (hdiff ε hε)).congr fun i ↦ ofReal_measureReal (measure_ne_top (μ i) _))
  by
    simpa only [add_sub_cancel] using tendstoInDistribution_add_of_tendstoInProbability hU hV
      (by simpa only [add_sub_cancel] using hY)
private lemma bahadur_step1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E ≃L[ℝ] F} {Ψ : E → F} {θ₀ θ : E} {Ψ₀ Ψ₁ : F} {r c K
  : ℝ} (hr : 0 < r) (hc : 0 < c) (hV_lo : c * ‖θ - θ₀‖ ≤ ‖V (θ - θ₀)‖) (hΨ0 : Ψ θ₀ = 0) (hR : ‖Ψ θ -
  V (θ - θ₀)‖ ≤ (c / 4) * ‖θ - θ₀‖) (hΔ : ‖(Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)‖ < (c / 4) * (r⁻¹ + ‖θ - θ₀‖))
  (hr0 : r * ‖Ψ₀‖ < K) (hr1 : r * ‖Ψ₁‖ < 1) : r * ‖θ - θ₀‖ ≤ (2 / c) * (K + 1 + c / 4) := by
  have hV_ub : ‖V (θ - θ₀)‖ ≤ ‖Ψ₀‖ + ‖Ψ₁‖ + ‖(Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)‖ + ‖Ψ θ - V (θ - θ₀)‖ :=
    (by
      nth_rw 1 [show V (θ - θ₀) = Ψ₁ - Ψ₀ - ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)) - (Ψ θ - V (θ - θ₀)) by
        rw [hΨ0, sub_zero]; abel]
      linarith [norm_sub_le (Ψ₁ - Ψ₀ - ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀))) (Ψ θ - V (θ - θ₀)),
        norm_sub_le (Ψ₁ - Ψ₀) ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)), norm_sub_le Ψ₁ Ψ₀])
  have hprod : (c / 2) * (r * ‖θ - θ₀‖) ≤ K + 1 + c / 4 := (by
    linarith [mul_le_mul_of_nonneg_left (by linarith : (c / 2) * ‖θ - θ₀‖ ≤ ‖Ψ₀‖ + ‖Ψ₁‖ +
      (c / 4) * r⁻¹) hr.le, show r * ((c / 4) * r⁻¹) = c / 4 by field_simp [hr.ne'],
      show (c / 2) * (r * ‖θ - θ₀‖) = r * ((c / 2) * ‖θ - θ₀‖) by ring])
  exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq' (by
    field_simp [hc.ne'] : (2 / c) * ((c / 2) * (r * ‖θ - θ₀‖)) = r * ‖θ - θ₀‖)
private lemma bahadur_step2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {V : E ≃L[ℝ] F} {Ψ : E → F} {θ₀ θ : E} {Ψ₀ Ψ₁ : F} {r M α
  ε : ℝ} (hr : 0 < r) (hVpos : 0 < ‖(V.symm : F →L[ℝ] E)‖) (hα : 0 < α) (hε : 0 < ε) (hΨ0 : Ψ θ₀ =
  0) (hM : r * ‖θ - θ₀‖ ≤ M) (hR : ‖Ψ θ - V (θ - θ₀)‖ ≤ α * ‖θ - θ₀‖) (hΔ : ‖(Ψ₁ - Ψ θ) - (Ψ₀ - Ψ
  θ₀)‖ < α * (r⁻¹ + ‖θ - θ₀‖)) (h1 : ‖(V.symm : F →L[ℝ] E)‖ * ‖r • Ψ₁‖ < ε / 4) (h2 : ‖(V.symm : F
  →L[ℝ] E)‖ * (α * (1 + 2 * M)) ≤ ε / 2) : ‖r • (θ - θ₀) + V.symm (r • Ψ₀)‖ < ε := by
  have hid : r • (θ - θ₀) + V.symm (r • Ψ₀) = V.symm (r • Ψ₁ - r • ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)) -
      r • (Ψ θ - V (θ - θ₀))) := (by
    rw [← V.symm_apply_apply (r • (θ - θ₀)), ← map_add, map_smul, ← smul_add, show V (θ - θ₀) +
      Ψ₀ = Ψ₁ - ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)) - (Ψ θ - V (θ - θ₀)) by rw [hΨ0, sub_zero]; abel,
      smul_sub, smul_sub])
  have htri3 : ‖r • Ψ₁ - r • ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)) - r • (Ψ θ - V (θ - θ₀))‖ ≤ ‖r • Ψ₁‖ +
      r * ‖(Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)‖ + r * ‖Ψ θ - V (θ - θ₀)‖ := (by
    have hA := norm_sub_le (r • Ψ₁ - r • ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀))) (r • (Ψ θ - V (θ - θ₀)))
    have hB := norm_sub_le (r • Ψ₁) (r • ((Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)))
    rw [norm_smul r ((Ψ₁ - Ψ θ) - _), Real.norm_of_nonneg hr.le] at hB
    rw [norm_smul r (Ψ θ - _), Real.norm_of_nonneg hr.le] at hA; linarith)
  have hnorm_le := hid ▸ ((V.symm : F →L[ℝ] E).le_opNorm _).trans (mul_le_mul_of_nonneg_left htri3
    hVpos.le); have hsum := (mul_le_mul_of_nonneg_left (by
    linarith [((mul_le_mul_of_nonneg_left hΔ.le hr.le).trans_eq (by
      rw [mul_left_comm, mul_add, mul_inv_cancel₀ hr.ne'])).trans (mul_le_mul_of_nonneg_left
      (by linarith : 1 + r * ‖θ - θ₀‖ ≤ 1 + M) hα.le), ((mul_le_mul_of_nonneg_left hR hr.le
      ).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hM hα.le)] :
    r * ‖(Ψ₁ - Ψ θ) - (Ψ₀ - Ψ θ₀)‖ + r * ‖Ψ θ - V (θ - θ₀)‖ ≤ α * (1 + 2 * M)) hVpos.le).trans h2
  rw [add_assoc, mul_add] at hnorm_le; linarith
section BahadurSec
variable {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
  {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω']
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace Ω''] {P'' : Measure Ω''}
  [IsProbabilityMeasure P''] {l : Filter ι}
private lemma bahadur_quad_lt {r : ι → ℝ} {A B₁ B₂ B₃ B₄ : (i : ι) → Set (Ω i)} {q : ℝ} (hq : 0 < q)
  (hr : Tendsto r l atTop) (h1 : ∀ᶠ i in l, (P i).real (B₁ i) < q) (h2 : Tendsto (fun i ↦ (P i).real
  (B₂ i)) l (𝓝 0)) (h3 : Tendsto (fun i ↦ (P i).real (B₃ i)) l (𝓝 0)) (h4 : Tendsto (fun i ↦ (P
  i).real (B₄ i)) l (𝓝 0)) (hsub : ∀ i, 0 < r i → ∀ ω ∈ A i, (ω ∈ B₁ i ∨ ω ∈ B₂ i) ∨ (ω ∈ B₃ i ∨ ω ∈
  B₄ i)) : ∀ᶠ i in l, (P i).real (A i) < 4 * q := by
  filter_upwards [h1, h2.eventually (gt_mem_nhds hq), h3.eventually (gt_mem_nhds hq),
    h4.eventually (gt_mem_nhds hq), hr.eventually (eventually_gt_atTop 0)] with i h1 h2 h3 h4 hr
  exact (measureReal_mono (fun ω hω ↦ by simpa only [Set.mem_union] using hsub i hr ω hω
    )).trans_lt ((measureReal_union_le _ _).trans_lt ((add_le_add (measureReal_union_le _ _)
    (measureReal_union_le _ _)).trans_lt (by linarith)))

/-- **Normed-space Bahadur linearization in probability**. -/
theorem tendsto_bahadur_normed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {r : ι → ℝ} {Ψ : E →
  F} {V : E ≃L[ℝ] F} {θ₀ : E} {Ψ_est : (i : ι) → Ω i → E → F} {θ_hat : (i : ι) → Ω i → E} {Z : Ω' →
  F} (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀)
  (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
  (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖})
  l (𝓝 0)) (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω
  - θ₀‖) ≤ ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0)) (hCLT :
  TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P') {ε : ℝ} (hε : 0 < ε) : Tendsto (fun
  i ↦ (P i).real {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖}) l (𝓝 0) := by
  by_cases hE : Subsingleton E
  · have he (i : ι) : {ω : Ω i | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖} =
        ∅ := Set.eq_empty_of_forall_notMem fun ω h ↦ by
      have h0 : r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀) = 0 := Subsingleton.elim _ _
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h; exact not_lt_of_ge h hε
    simp_rw [he, measureReal_empty]; exact tendsto_const_nhds
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE; obtain ⟨v₀, hv₀⟩ := exists_ne
      (0 : E); let Vs := (V.symm : F →L[ℝ] E); have hV_inv_le (x : E) : ‖x‖ ≤ ‖Vs‖ * ‖V x‖ := (by
      simpa only [Vs, ContinuousLinearEquiv.coe_coe, V.symm_apply_apply] using Vs.le_opNorm (V x))
    have hVpos : 0 < ‖Vs‖ := (by
      by_contra! hnp; exact absurd (norm_pos_iff.mpr hv₀) (not_lt_of_ge ((hV_inv_le v₀).trans
        (mul_nonpos_of_nonpos_of_nonneg hnp (norm_nonneg _)))))
    let c : ℝ := ‖Vs‖⁻¹; have hc_pos : 0 < c := inv_pos.mpr hVpos; have hV_lo (h : E) :
      c * ‖h‖ ≤ ‖V h‖ := (mul_le_mul_of_nonneg_left (hV_inv_le h) hc_pos.le).trans_eq (by
        dsimp [c]; field_simp [hVpos.ne']); rw [Metric.tendsto_nhds]; intro η hη; have hη16 :
      0 < η / 16 := (by positivity); obtain ⟨K₀, _, hK₀⟩ := tendstoInDistribution_norm_tight hCLT
      (half_pos hη16); let K : ℝ := max 1 (K₀ + 1); have hev_K : ∀ᶠ i in l, (P i).real {ω | K ≤
        ‖r i • Ψ_est i ω θ₀‖} < η / 16 := hK₀.mono fun i hi ↦ ((ENNReal.toReal_mono
      ENNReal.ofReal_ne_top ((measure_mono fun _ hω ↦ lt_of_lt_of_le (lt_add_one K₀)
        ((le_max_right 1 (K₀ + 1)).trans hω)).trans hi)).trans_eq (ENNReal.toReal_ofReal (by
      positivity))).trans_lt (half_lt_self hη16); obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound (by positivity : 0 < c / 4))
    let M : ℝ := max 1 ((2 / c) * (K + 1 + c / 4)); have hev_M : ∀ᶠ i in l, (P i).real
        {ω | M < r i * ‖θ_hat i ω - θ₀‖} < η / 4 := by
      refine (bahadur_quad_lt hη16 hr hev_K (hθ_cons δ hδ_pos) (hZ_approx 1 zero_lt_one)
        (hequicont (c / 4) (by positivity)) fun i hri ω hω ↦ ?_).mono fun _ hi ↦
        hi.trans_eq (by ring)
      by_contra! hgood; obtain ⟨⟨hK_lt, hδ_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood; simp only
        [Set.mem_ofPred_eq, not_le, norm_smul, Real.norm_of_nonneg hri.le]
        at hω hK_lt hδ_lt hZ_lt heq_lt
      exact not_le_of_gt hω ((bahadur_step1 (θ := θ_hat i ω) hri hc_pos (hV_lo _) hΨ0 (by
        simpa only [hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using hδ (by
          rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ)) heq_lt hK_lt hZ_lt).trans
        (le_max_right _ _))
    let α : ℝ := ε / (2 * ‖Vs‖ * (1 + 2 * M)); have hα_pos : 0 < α := (by positivity)
    let β : ℝ := ε / (4 * ‖Vs‖); obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp
      (hΨ_deriv.isLittleO.bound hα_pos); refine (bahadur_quad_lt (A := fun i ↦ {ω | ε ≤ ‖r i •
      (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖}) (by positivity) hr hev_M (hθ_cons δ'
      hδ'_pos) (hZ_approx β (by positivity)) (hequicont α hα_pos) fun i hri ω hω ↦ ?_).mono fun
      i hi ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; linarith
    by_contra! hgood; obtain ⟨⟨hM_le, hδ'_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood; simp only
      [Set.mem_ofPred_eq, not_lt, not_le] at hω hM_le hδ'_lt hZ_lt heq_lt
    exact not_le_of_gt (bahadur_step2 (θ := θ_hat i ω) hri hVpos hα_pos hε hΨ0 hM_le (by
      simpa only [hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using hδ' (by
        rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ')) heq_lt ((by
      dsimp [β]; field_simp [hVpos.ne'] : ‖Vs‖ * β = ε / 4) ▸ mul_lt_mul_of_pos_left hZ_lt hVpos)
      (by
        dsimp [α]; have h12M : (0 : ℝ) < 1 + 2 * M := (by positivity)
        field_simp [hVpos.ne', h12M.ne']; rfl)) hω

/-- **Normed-space distributional Bahadur theorem**: `r i • (θ_hat i - θ₀) → -V.symm (Z)`. -/
theorem tendstoInDistribution_of_zEstimator_bahadur {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [l.IsCountablyGenerated] {r : ι → ℝ} {Ψ : E → F} {V : E ≃L[ℝ] F} {θ₀ : E} {Ψ_est : (i : ι) → Ω i →
  E → F} {θ_hat : (i : ι) → Ω i → E} {Z : Ω' → F} (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0)
  (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] F) θ₀) (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
  (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
  (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖})
  l (𝓝 0)) (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω
  - θ₀‖) ≤ ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0)) (hCLT :
  TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P') : TendstoInDistribution (fun i ω ↦
  r i • (θ_hat i ω - θ₀)) l (fun ω' ↦ -V.symm (Z ω')) P P' :=
  tendstoInDistribution_of_tendsto_measureReal_norm_sub_ge
    (hCLT.continuous_comp (g := fun y : F ↦ -V.symm y) V.symm.continuous.neg)
    (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀))
    fun ε hε ↦ (tendsto_bahadur_normed hr hΨ0 hΨ_deriv hθ_cons hZ_approx
      hequicont hCLT hε).congr fun i ↦ by congr 1; ext ω; simp [sub_neg_eq_add]

/-- **Huber sandwich asymptotic normality** on `EuclideanSpace ℝ I₀` from Bahadur hypotheses. -/
theorem tendstoInDistribution_huber_sandwich_of_bahadur {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  [l.IsCountablyGenerated] {r : ι → ℝ} {Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀} {V S : Matrix
  I₀ I₀ ℝ} {θ₀ : EuclideanSpace ℝ I₀} {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → EuclideanSpace
  ℝ I₀} {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀} {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' →
  EuclideanSpace ℝ I₀} (hV : IsUnit V.det) (hS : S.PosSemidef) (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀
  = 0) (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀) (hθ_meas : ∀ i, AEMeasurable
  (θ_hat i) (P i)) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω -
  θ₀‖}) l (𝓝 0)) (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω
  (θ_hat i ω)‖}) l (𝓝 0)) (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε * ((r
  i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤ ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l
  (𝓝 0)) (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P') (hZ : HasLaw Z
  (multivariateGaussian 0 S) P') (hW : HasLaw W (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose))
  P'') : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l W P P'' := by
  have hV_ne := isUnit_iff_ne_zero.mp hV; have hbah := tendstoInDistribution_of_zEstimator_bahadur
    (V := V.toEuclideanCLE hV_ne) hr hΨ0 (by rwa [Matrix.coe_toEuclideanCLE]) hθ_meas hθ_cons
    hZ_approx hequicont hCLT; exact (congr_target_law hbah.aemeasurable_limit hW.aemeasurable ((by
    rw [show (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) = (fun x ↦ (-V⁻¹).toEuclideanLin x
      + 0) ∘ Z from by ext ω' k; simp, ← AEMeasurable.map_map_of_aemeasurable (by
      fun_prop : Measurable _).aemeasurable hZ.aemeasurable, hZ.map_eq,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hS (-V⁻¹) 0, map_zero, add_zero,
      Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg] :
    P'.map (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) =
    multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)).trans hW.map_eq.symm)).mp hbah

/-- **Scalar 1D Huber sandwich asymptotic normality** on `ℝ` from Bahadur hypotheses. -/
theorem tendstoInDistribution_scalar_huber_sandwich [l.IsCountablyGenerated] {r : ι → ℝ} {Ψ : ℝ → ℝ}
  {J K θ₀ : ℝ} {Ψ_est : (i : ι) → Ω i → ℝ → ℝ} {θ_hat : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {W : Ω'' →
  ℝ} (hJ : 0 < J) (hK : 0 ≤ K) (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasDerivAt Ψ J
  θ₀) (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i)) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P
  i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0)) (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P
  i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0)) (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto
  (fun i ↦ (P i).real {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤ ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i
  ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0)) (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω
  θ₀) l Z P P') (hZ : HasLaw Z (gaussianReal 0 (Real.toNNReal K)) P') (hW : HasLaw W (gaussianReal 0
  (Real.toNNReal (J⁻¹ * K * J⁻¹))) P'') : TendstoInDistribution (fun i ω ↦ r i * (θ_hat i ω - θ₀)) l
  W P P'' := by
  let V : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 J hJ.ne'); have hbah :=
    tendstoInDistribution_of_zEstimator_bahadur (V := V) hr hΨ0 (by
      convert hΨ_deriv.hasFDerivAt using 1; exact ContinuousLinearMap.ext_ring
        (by simp [V, ContinuousLinearEquiv.unitsEquivAut])) hθ_meas hθ_cons hZ_approx hequicont hCLT
  exact (congr_target_law hbah.aemeasurable_limit hW.aemeasurable ((by
    rw [show (fun ω' ↦ -V.symm (Z ω')) = (fun x : ℝ ↦ (-J⁻¹) * x) ∘ Z from funext fun ω' ↦ (by
      change -(Z ω' * J⁻¹) = (-J⁻¹) * Z ω'; ring), ← AEMeasurable.map_map_of_aemeasurable (by
      fun_prop : Measurable _).aemeasurable hZ.aemeasurable, hZ.map_eq,
      gaussianReal_map_const_mul (-J⁻¹), mul_zero]; congr 1; apply NNReal.eq; rw [NNReal.coe_mul,
      Real.coe_toNNReal _ hK, Real.coe_toNNReal _ (by positivity)]; change (-J⁻¹) ^ 2 * K = J⁻¹ * K
      * J⁻¹; ring : P'.map (fun ω' ↦ -V.symm (Z ω')) = gaussianReal 0 (Real.toNNReal (J⁻¹ * K *
      J⁻¹))).trans hW.map_eq.symm)).mp hbah
end BahadurSec

/-! ### 3. Finite-Net Uniform SLLN, Wald Argmin Consistency, and Equicontinuity -/

/-- **Uniform SLLN in probability on compact sets for uniformly Lipschitz bounded families**. -/
theorem tendsto_measureReal_sup_sampleAvg_of_lipschitzOn {Ω E₀ P₀ F : Type*} [MeasurableSpace Ω] {μ
  : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E₀] [PseudoMetricSpace P₀]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F] {Θ : Set P₀} {Z : ℕ → Ω → E₀} {g : E₀ → P₀ → F} {L M : ℝ} (hΘ :
  IsCompact Θ) (hindep : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j) (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ
  μ) (hg_meas : ∀ θ ∈ Θ, Measurable (fun e ↦ g e θ)) (hg_bound : ∀ e, ∀ θ ∈ Θ, ‖g e θ‖ ≤ M) (hg_lip
  : ∀ e, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g e θ₁ - g e θ₂‖ ≤ L * dist θ₁ θ₂) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun
  n : ℕ ↦ μ.real {ω | ∃ θ ∈ Θ, ε ≤ ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) θ - ∫ ω', g (Z 0 ω')
  θ ∂μ‖}) atTop (𝓝 0) := by
  let L' : ℝ := max L 1; have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  let δ : ℝ := ε / (4 * L'); obtain ⟨J, hJ_sub, hJ_fin, hJ_cov⟩ :=
    Metric.finite_approx_of_totallyBounded hΘ.totallyBounded δ (by positivity)
  let Jf : Finset P₀ := hJ_fin.toFinset; let A : P₀ → ℕ → Set Ω := fun p₀ n ↦ {ω | ε / 4 ≤ ‖(n :
    ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) p₀ - ∫ ω', g (Z 0 ω') p₀ ∂μ‖}; have hg_int (θ : P₀)
    (hθ : θ ∈ Θ) : Integrable (fun ω ↦ g (Z 0 ω) θ) μ := Integrable.of_bound (((hg_meas θ
    hθ).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable) M (ae_of_all _ fun ω
    ↦ hg_bound (Z 0 ω) θ hθ); refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦
    (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le Jf
      (fun p₀ ↦ A p₀ n))) (by
    simpa using tendsto_finsetSum Jf fun p₀ hp₀ ↦ (fun hm : p₀ ∈ Θ ↦
      (tendstoInMeasure_iff_measureReal_norm.mp (tendstoInMeasure_of_tendsto_ae (fun n ↦
        ((Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦ (hg_meas p₀ hm).comp_aemeasurable
          (hident k).aemeasurable_fst).const_smul (n : ℝ)⁻¹).aestronglyMeasurable)
        (ProbabilityTheory.strong_law_ae (fun k ω ↦ g (Z k ω) p₀) (hg_int p₀ hm) (fun i j hij ↦
          (hindep hij).comp (hg_meas p₀ hm) (hg_meas p₀ hm)) fun k ↦ (hident k).comp (hg_meas p₀
          hm)))) (ε / 4) (by positivity)) (hJ_sub (hJ_fin.mem_toFinset.mp hp₀)))
  obtain ⟨θ, hθ, hge⟩ := hω; obtain ⟨p₀, hp₀_J, hdist⟩ := Set.mem_iUnion₂.mp (hJ_cov hθ); have
    hp₀_mem : p₀ ∈ Θ := hJ_sub hp₀_J; have hdist' : dist θ p₀ < δ := (by simpa using hdist)
  let avg (t : P₀) := (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g (Z k ω) t; let pop (t : P₀) := ∫ ω', g
    (Z 0 ω') t ∂μ; have havg_lip : ‖avg θ - avg p₀‖ ≤ ε / 4 := (by
    rw [show avg θ - avg p₀ = (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, (g (Z k ω) θ - g (Z k ω) p₀) by
        simp only [avg, ← smul_sub, ← Finset.sum_sub_distrib], norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg n))]; refine ((mul_le_mul_of_nonneg_left ((norm_sum_le _
      _).trans (Finset.sum_le_sum fun k _ ↦ (hg_lip (Z k ω) θ hθ p₀ hp₀_mem).trans (mul_le_mul
      (show L ≤ L' from le_max_left L 1) hdist'.le dist_nonneg hL'_pos.le))) (inv_nonneg.mpr
      (Nat.cast_nonneg n))).trans ?_); rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← mul_assoc]; exact (mul_le_mul_of_nonneg_right ((by by_cases hn : n = 0 <;> simp [hn]) :
      (n : ℝ)⁻¹ * (n : ℝ) ≤ 1) (by positivity)).trans_eq (by dsimp [δ]; field_simp [hL'_pos.ne']))
  have hpop_lip : ‖pop p₀ - pop θ‖ ≤ ε / 4 := (by
    rw [show pop p₀ - pop θ = ∫ ω', (g (Z 0 ω') p₀ - g (Z 0 ω') θ) ∂μ from
      (integral_sub (hg_int p₀ hp₀_mem) (hg_int θ hθ)).symm]; exact
      (norm_integral_le_of_norm_le_const (ae_of_all _ fun ω' ↦ (hg_lip (Z 0 ω') p₀ hp₀_mem θ
        hθ).trans (mul_le_mul (show L ≤ L' from le_max_left L 1) (dist_comm p₀ θ ▸ hdist'.le)
        dist_nonneg hL'_pos.le))).trans_eq (by rw [probReal_univ, mul_one]; dsimp [δ]; field_simp
        [hL'_pos.ne']))
  refine Set.mem_iUnion₂.mpr ⟨p₀, hJ_fin.mem_toFinset.mpr hp₀_J, ?_⟩; have htri := dist_triangle4
    (avg θ) (avg p₀) (pop p₀) (pop θ); simp only [dist_eq_norm] at htri; change ε / 4 ≤ ‖avg p₀ -
    pop p₀‖; linarith

/-- **Wald argmin consistency** on compact `D₀` from uniform convergence and strict minimum. -/
theorem tendsto_measureReal_dist_ge_of_isMinOn_uniform {ι Θ : Type*} {Ω : ι → Type*} [∀ i,
  MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [MetricSpace Θ]
  {l : Filter ι} {M : Θ → ℝ} {M_est : (i : ι) → Ω i → Θ → ℝ} {D₀ : Set Θ} {θ₀ : Θ} {θ_hat : (i : ι)
  → Ω i → Θ} (hD₀ : IsCompact D₀) (hθ₀_mem : θ₀ ∈ D₀) (hM_cont : ContinuousOn M D₀) (hM_strict : ∀ θ
  ∈ D₀, θ ≠ θ₀ → M θ₀ < M θ) (hθ_in : ∀ i ω, θ_hat i ω ∈ D₀) (hmin : ∀ i ω, IsMinOn (M_est i ω) D₀
  (θ_hat i ω)) (hM_unif : ∀ δ : ℝ, 0 < δ → Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ D₀, δ ≤ |M_est i ω
  θ - M θ|}) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω)
  θ₀}) l (𝓝 0) := by
  let K : Set Θ := D₀ ∩ {θ : Θ | ε ≤ dist θ θ₀}; by_cases hK_ne : K.Nonempty
  · obtain ⟨θ_star, hθ_star_K, hθ_star_min⟩ := (hD₀.inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))).exists_isMinOn hK_ne (hM_cont.mono inter_subset_left)
    let δ : ℝ := M θ_star - M θ₀; have hδ_pos : 0 < δ := sub_pos.mpr (hM_strict θ_star
      hθ_star_K.1 fun h ↦ by
        have hge : ε ≤ dist θ_star θ₀ := hθ_star_K.2; rw [h, dist_self] at hge; linarith)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hM_unif (δ / 2) (half_pos hδ_pos)); have hM_le : M θ_star ≤ M (θ_hat i ω) := hθ_star_min
      ⟨hθ_in i ω, hω⟩; have hmin_le : M_est i ω (θ_hat i ω) ≤ M_est i ω θ₀ := hmin i ω hθ₀_mem
    have hsum : δ ≤ |M_est i ω (θ_hat i ω) - M (θ_hat i ω)| + |M_est i ω θ₀ - M θ₀| := (by
      linarith [(abs_le.mp (le_rfl : |M_est i ω (θ_hat i ω) - M (θ_hat i ω)| ≤ _)).1,
        (abs_le.mp (le_rfl : |M_est i ω θ₀ - M θ₀| ≤ _)).2])
    exact (le_or_gt (δ / 2) |M_est i ω (θ_hat i ω) - M (θ_hat i ω)|).elim
      (fun h1 ↦ ⟨θ_hat i ω, hθ_in i ω, h1⟩) (fun _ ↦ ⟨θ₀, hθ₀_mem, by linarith⟩)
  · have he (i : ι) : {ω : Ω i | ε ≤ dist (θ_hat i ω) θ₀} = ∅ := Set.eq_empty_of_forall_notMem
      fun ω hω ↦ hK_ne ⟨θ_hat i ω, hθ_in i ω, hω⟩
    simp_rw [he, measureReal_empty]; exact tendsto_const_nhds

/-- **Mean-value stochastic equicontinuity bridge** on `Metric.closedBall θ₀ R`. -/
theorem hequicont_of_uniform_tendsto_fderiv {ι E F : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω
  i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] [NormedAddCommGroup E] [NormedSpace
  ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι} {r : ι → ℝ} {Ψ : E → F} {DΨ : E → E
  →L[ℝ] F} {θ₀ : E} {R : ℝ} {Ψ_est : (i : ι) → Ω i → E → F} {DΨ_est : (i : ι) → Ω i → E → E →L[ℝ] F}
  {θ_hat : (i : ι) → Ω i → E} (hR : 0 < R) (hΨ_diff : ∀ θ ∈ closedBall θ₀ R, HasFDerivAt Ψ (DΨ θ) θ)
  (hΨ_est_diff : ∀ i ω, ∀ θ ∈ closedBall θ₀ R, HasFDerivAt (Ψ_est i ω) (DΨ_est i ω θ) θ) (hr_pos :
  ∀ᶠ i in l, 0 < r i) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω -
  θ₀‖}) l (𝓝 0)) (hD_unif : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ∃ θ ∈ closedBall θ₀ R,
  ε ≤ ‖DΨ_est i ω θ - DΨ θ‖}) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) : Tendsto (fun i ↦ (P i).real {ω | ε *
  ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤ ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖})
  l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
    simpa only [add_zero] using (hθ_cons R hR).add (hD_unif ε hε)) (Eventually.of_forall fun _ ↦
    measureReal_nonneg) ?_; filter_upwards [hr_pos] with i hri_pos; refine (measureReal_mono
    ?_).trans (measureReal_union_le _ _); intro ω hω; simp only [Set.mem_union, Set.mem_ofPred_eq]
    at hω ⊢; by_contra! hgood; obtain ⟨hθ_lt, hD_lt⟩ := hgood; have hmvt := (convex_closedBall θ₀
    R).norm_image_sub_le_of_norm_fderiv_le (fun θ hθ ↦ ((hΨ_est_diff i ω θ hθ).sub (hΨ_diff θ
    hθ)).differentiableAt) (fun θ hθ ↦ ((hΨ_est_diff i ω θ hθ).sub (hΨ_diff θ hθ)).fderiv.symm ▸
    (hD_lt θ hθ).le) (mem_closedBall_self hR.le) (by simpa [mem_closedBall, dist_eq_norm] using
    hθ_lt.le); dsimp only [Pi.sub_apply] at hmvt; have hinv_pos : 0 < (r i)⁻¹ := inv_pos.mpr
    hri_pos; exact not_le_of_gt (by nlinarith : ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) -
    (Ψ_est i ω θ₀ - Ψ θ₀)‖ < _) hω

/-! ### 4. $C^1$ i.i.d. Lipschitz Huber Sandwich and `IsMinOn` Estimator Theorems -/

/-- **Interior minimizer implies approximate $Z$-estimator score zero** (`√n • empScore → 0`). -/
theorem tendsto_measureReal_inv_sqrt_smul_empScore_zero_of_isMinOn {Ω E : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D₀ : Set E}
  {θ₀ : E} {c : ℝ} {M_est : ℕ → Ω → E → ℝ} {empScore : ℕ → Ω → E → E} {θ_hat : ℕ → Ω → E} (hθ₀_int :
  θ₀ ∈ interior D₀) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖})
  atTop (𝓝 0)) (hc : c ≠ 0) (hmin : ∀ n, ∀ᵐ ω ∂P, IsMinOn (M_est n ω) D₀ (θ_hat n ω)) (hdiff : ∀ n,
  ∀ᵐ ω ∂P, ∀ θ ∈ interior D₀, HasFDerivAt (M_est n ω) (innerSL ℝ (c • empScore n ω θ)) θ) {ε : ℝ}
  (hε : 0 < ε) : Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖√(n : ℝ) • empScore n ω (θ_hat n ω)‖}) atTop
  (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int; refine squeeze_zero
    (fun _ ↦ measureReal_nonneg) (fun n ↦ ENNReal.toReal_mono (measure_ne_top P _)
    (measure_mono_ae ?_)) (hθ_cons δ hδ_pos); filter_upwards [hmin n, hdiff n] with ω hmin_ω
    hdiff_ω hge; by_contra! hlt; have h_in : θ_hat n ω ∈ interior D₀ := hball (by
      rwa [mem_ball, dist_eq_norm]); have h0 : innerSL ℝ (c • empScore n ω (θ_hat n ω)) (c •
    empScore n ω (θ_hat n ω)) = 0 := (by simp [(hmin_ω.isLocalMin (mem_of_superset
      (isOpen_interior.mem_nhds h_in) interior_subset)).hasFDerivAt_eq_zero (hdiff_ω (θ_hat n ω)
      h_in)]); rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
    smul_eq_zero] at h0; rw [h0.resolve_left hc, smul_zero, norm_zero] at hge
  exact not_le_of_gt hε hge
private lemma inv_sqrt_smul_eq_sqrt_smul_avg {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (v : ℕ → Ω → E) {m₀ : E} (hm₀ : m₀ = 0) : (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, v
  k ω - (n : ℝ) • m₀)) = fun (n : ℕ) ω ↦ √(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, v k ω) := by
  ext n ω; simp only [hm₀, smul_zero, sub_zero, smul_smul]; rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn); rw [show (√(n : ℝ))⁻¹
      = √(n : ℝ) * (n : ℝ)⁻¹ by field_simp [(Real.sqrt_pos.mpr hp).ne']; rw [Real.sq_sqrt hp.le]]
section C1IIDSec
variable {Ω E₀ Ω'' : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E₀] [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
  {Z : ℕ → Ω → E₀}
private lemma hequicont_c1_iid_of_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ψ : E₀ → E → F} {Dψ : E₀ → E → E →L[ℝ] F} {θ₀ : E} {R LD MD :
  ℝ} {θ_hat : ℕ → Ω → E} (hR : 0 < R) (hindep : iIndepFun Z μ) (hident : ∀ k, IdentDistrib (Z k) (Z
  0) μ μ) (hψ_diff : ∀ e, ∀ θ ∈ closedBall θ₀ R, HasFDerivAt (ψ e) (Dψ e θ) θ) (hψ_meas : ∀ θ ∈
  closedBall θ₀ R, Measurable (fun e ↦ ψ e θ)) (hDψ_meas : ∀ θ ∈ closedBall θ₀ R, Measurable (fun e
  ↦ Dψ e θ)) (hψ_int0 : Integrable (fun ω ↦ ψ (Z 0 ω) θ₀) μ) (hDψ_bound : ∀ e, ∀ θ ∈ closedBall θ₀
  R, ‖Dψ e θ‖ ≤ MD) (hDψ_lip : ∀ e, ∀ θ₁ ∈ closedBall θ₀ R, ∀ θ₂ ∈ closedBall θ₀ R, ‖Dψ e θ₁ - Dψ e
  θ₂‖ ≤ LD * ‖θ₁ - θ₂‖) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω -
  θ₀‖}) atTop (𝓝 0)) : HasFDerivAt (fun θ ↦ ∫ ω, ψ (Z 0 ω) θ ∂μ) (∫ ω, Dψ (Z 0 ω) θ₀ ∂μ) θ₀ ∧ ∀ ε :
  ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ.real {ω | ε * ((√(n : ℝ))⁻¹ + ‖θ_hat n ω - θ₀‖) ≤ ‖((n : ℝ)⁻¹ •
  ∑ k ∈ Finset.range n, ψ (Z k ω) (θ_hat n ω) - ∫ ω', ψ (Z 0 ω') (θ_hat n ω) ∂μ) - ((n : ℝ)⁻¹ • ∑ k
  ∈ Finset.range n, ψ (Z k ω) θ₀ - ∫ ω', ψ (Z 0 ω') θ₀ ∂μ)‖}) atTop (𝓝 0) := by
  have hsub := Metric.closedBall_subset_closedBall (x := θ₀) (half_le_self hR.le); have hZm :=
    (hident 0).aemeasurable_fst; have hΨ_ball : ∀ θ ∈ closedBall θ₀ (R / 2), HasFDerivAt (fun θ' ↦
      ∫ ω, ψ (Z 0 ω) θ' ∂μ) (∫ ω, Dψ (Z 0 ω) θ ∂μ) θ := fun θ hθ ↦ by
    have hs : closedBall θ₀ R ∈ 𝓝 θ := Metric.mem_nhds_iff.mpr ⟨R / 2, half_pos hR, fun θ' hθ' ↦
      (dist_triangle θ' θ θ₀).trans (by rw [mem_closedBall] at hθ; rw [mem_ball] at hθ'; linarith)⟩
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le hs (Filter.Eventually.mono hs fun θ' hθ' ↦
      ((hψ_meas θ' hθ').comp_aemeasurable hZm).aestronglyMeasurable) ((hψ_int0.norm.add
      (integrable_const (MD * R))).mono' (((hψ_meas θ (hsub hθ)).comp_aemeasurable
      hZm).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ by
        have hmvt := (convex_closedBall θ₀ R).norm_image_sub_le_of_norm_fderiv_le (fun x hx ↦
          (hψ_diff (Z 0 ω) x hx).differentiableAt) (fun x hx ↦ (hψ_diff (Z 0 ω) x hx).fderiv ▸
          hDψ_bound (Z 0 ω) x hx) (mem_closedBall_self hR.le) (hsub hθ)
        have hR_le : ‖θ - θ₀‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hsub hθ
        change ‖ψ (Z 0 ω) θ‖ ≤ ‖ψ (Z 0 ω) θ₀‖ + MD * R
        linarith [norm_sub_norm_le (ψ (Z 0 ω) θ) (ψ (Z 0 ω) θ₀),
          hmvt.trans (mul_le_mul_of_nonneg_left hR_le
            ((norm_nonneg _).trans (hDψ_bound (Z 0 ω) θ₀ (mem_closedBall_self hR.le))))]))
      ((hDψ_meas θ (hsub hθ)).comp_aemeasurable hZm).aestronglyMeasurable
      (Eventually.of_forall fun ω x hx ↦ hDψ_bound (Z 0 ω) x hx) (integrable_const MD)
      (Eventually.of_forall fun ω x hx ↦ hψ_diff (Z 0 ω) x hx)
  exact ⟨hΨ_ball θ₀ (mem_closedBall_self (by positivity)), fun ε hε ↦
    hequicont_of_uniform_tendsto_fderiv (half_pos hR) hΨ_ball (fun (n : ℕ) ω θ hθ ↦
      (HasFDerivAt.fun_sum fun k _ ↦ hψ_diff (Z k ω) θ (hsub hθ)).const_smul (n : ℝ)⁻¹)
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop
        0)) hθ_cons (fun δ hδ ↦ tendsto_measureReal_sup_sampleAvg_of_lipschitzOn (g := Dψ) (L :=
        LD) (M := MD) (isCompact_closedBall θ₀ (R / 2)) (fun _ _ hij ↦ hindep.indepFun hij) hident
        (fun θ hθ ↦ hDψ_meas θ (hsub hθ)) (fun e θ hθ ↦ hDψ_bound e θ (hsub hθ)) (fun e θ₁ h₁ θ₂
          h₂ ↦ by rw [dist_eq_norm]; exact hDψ_lip e θ₁ (hsub h₁) θ₂ (hsub h₂)) hδ) hε⟩

/-- **Huber sandwich asymptotic normality for $C^1$ i.i.d. Lipschitz $Z$-estimators**. -/
theorem tendsto_huber_sandwich_c1_iid_of_lipschitz {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : E₀ →
  EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {Dψ : E₀ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ]
  EuclideanSpace ℝ ι} {θ₀ : EuclideanSpace ℝ ι} {R LD MD : ℝ} {V S : Matrix ι ι ℝ} {θ_hat : ℕ → Ω →
  EuclideanSpace ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι} (hR : 0 < R) (hindep : iIndepFun Z μ) (hident :
  ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hψ_diff : ∀ e, ∀ θ ∈ closedBall θ₀ R, HasFDerivAt (ψ e) (Dψ e
  θ) θ) (hψ_meas : ∀ θ ∈ closedBall θ₀ R, Measurable (fun e ↦ ψ e θ)) (hDψ_meas : ∀ θ ∈ closedBall
  θ₀ R, Measurable (fun e ↦ Dψ e θ)) (hψ_memLp : MemLp (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ) (hDψ_bound : ∀ e,
  ∀ θ ∈ closedBall θ₀ R, ‖Dψ e θ‖ ≤ MD) (hDψ_lip : ∀ e, ∀ θ₁ ∈ closedBall θ₀ R, ∀ θ₂ ∈ closedBall θ₀
  R, ‖Dψ e θ₁ - Dψ e θ₂‖ ≤ LD * ‖θ₁ - θ₂‖) (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0) (hV : IsUnit V.det)
  (hV_eq : ∫ ω, Dψ (Z 0 ω) θ₀ ∂μ = Matrix.toEuclideanCLM (𝕜 := ℝ) V) (hS_eq : TauCeti.covMatrix
  (μ.map fun ω ↦ ψ (Z 0 ω) θ₀) = S) (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ) (hθ_cons : ∀ ε : ℝ, 0
  < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) (hZ_approx : ∀ ε : ℝ, 0 < ε
  → Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω)
  (θ_hat n ω))‖}) atTop (𝓝 0)) (hW : HasLaw W (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose))
  P'') : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W (fun _ ↦ μ)
  P'' := by
  obtain ⟨hΨ_d0, heq⟩ := hequicont_c1_iid_of_lipschitz hR hindep hident hψ_diff hψ_meas hDψ_meas
    (hψ_memLp.integrable one_le_two) hDψ_bound hDψ_lip hθ_cons; have hm0 := mem_closedBall_self
    (x := θ₀) hR.le; have hCLT := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (X := fun k ω ↦ ψ (Z k ω) θ₀) (Z := (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
    (P' := multivariateGaussian 0 S) (hindep.comp (fun _ e ↦ ψ e θ₀) fun _ ↦ hψ_meas θ₀ hm0)
    (fun k ↦ (hident k).comp (hψ_meas θ₀ hm0)) hψ_memLp (hS_eq ▸ HasLaw.id)
  exact tendstoInDistribution_huber_sandwich_of_bahadur (ι := ℕ) (Ψ := fun θ ↦ ∫ ω, ψ (Z 0 ω) θ
    ∂μ) (Ψ_est := fun (n : ℕ) ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ) hV
    (hS_eq ▸ posSemidef_covMatrix_map hψ_memLp) (Real.tendsto_sqrt_atTop.comp
    tendsto_natCast_atTop_atTop) hΨ0 (hV_eq ▸ hΨ_d0) hθ_meas hθ_cons hZ_approx heq
    (inv_sqrt_smul_eq_sqrt_smul_avg _ hΨ0 ▸ hCLT) HasLaw.id hW

/-- **Scalar 1D Huber sandwich CLT for $C^1$ i.i.d. Lipschitz $Z$-estimators**. -/
theorem tendsto_scalar_huber_sandwich_c1_iid_of_lipschitz {ψ dψ : E₀ → ℝ → ℝ} {θ₀ R LD MD J K : ℝ}
  {θ_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ} (hR : 0 < R) (hindep : iIndepFun Z μ) (hident : ∀ k,
  IdentDistrib (Z k) (Z 0) μ μ) (hψ_diff : ∀ e, ∀ θ ∈ closedBall θ₀ R, HasDerivAt (ψ e) (dψ e θ) θ)
  (hψ_meas : ∀ θ ∈ closedBall θ₀ R, Measurable (fun e ↦ ψ e θ)) (hdψ_meas : ∀ θ ∈ closedBall θ₀ R,
  Measurable (fun e ↦ dψ e θ)) (hψ_memLp : MemLp (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ) (hdψ_bound : ∀ e, ∀ θ ∈
  closedBall θ₀ R, |dψ e θ| ≤ MD) (hdψ_lip : ∀ e, ∀ θ₁ ∈ closedBall θ₀ R, ∀ θ₂ ∈ closedBall θ₀ R,
  |dψ e θ₁ - dψ e θ₂| ≤ LD * |θ₁ - θ₂|) (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0) (hJ : 0 < J) (hJ_eq : ∫ ω,
  dψ (Z 0 ω) θ₀ ∂μ = J) (hK_eq : Var[fun ω ↦ ψ (Z 0 ω) θ₀; μ] = K) (hθ_meas : ∀ n, AEMeasurable
  (θ_hat n) μ) (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop
  (𝓝 0)) (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ.real {ω | ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ •
  ∑ k ∈ Finset.range n, ψ (Z k ω) (θ_hat n ω))‖}) atTop (𝓝 0)) (hW : HasLaw W (gaussianReal 0
  (Real.toNNReal (J⁻¹ * K * J⁻¹))) P'') : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n
  ω - θ₀)) atTop W (fun _ ↦ μ) P'' := by
  let Dψ : E₀ → ℝ → ℝ →L[ℝ] ℝ := fun e θ ↦ toSpanSingleton ℝ (dψ e θ); have hDψ_m : ∀ θ ∈
    closedBall θ₀ R, Measurable (fun e ↦ Dψ e θ) := fun θ hθ ↦ ((smulRightL ℝ ℝ ℝ
    1).continuous.measurable).comp (hdψ_meas θ hθ)
  have hDψ_b : ∀ e, ∀ θ ∈ closedBall θ₀ R, ‖Dψ e θ‖ ≤ MD := fun e θ hθ ↦ (by
    simpa only [Dψ, norm_toSpanSingleton, Real.norm_eq_abs] using hdψ_bound e θ hθ)
  obtain ⟨hΨ_fd, heq⟩ := hequicont_c1_iid_of_lipschitz (Dψ := Dψ) hR
    hindep hident (fun e θ hθ ↦ (hψ_diff e θ hθ).hasFDerivAt) hψ_meas hDψ_m (hψ_memLp.integrable
    one_le_two) hDψ_b (fun e θ₁ h₁ θ₂ h₂ ↦ by
      rw [show Dψ e θ₁ - Dψ e θ₂ = toSpanSingleton ℝ (dψ e θ₁ - dψ e θ₂) from
        ContinuousLinearMap.ext_ring (by simp [Dψ]), norm_toSpanSingleton, Real.norm_eq_abs,
        Real.norm_eq_abs]; exact hdψ_lip e θ₁ h₁ θ₂ h₂) hθ_cons
  have hm0 := mem_closedBall_self (x := θ₀) hR.le; have hJ' : (∫ ω, Dψ (Z 0 ω) θ₀ ∂μ) 1 = J :=
    (ContinuousLinearMap.integral_apply (Integrable.of_bound (((hDψ_m θ₀ hm0).comp_aemeasurable
      (hident 0).aemeasurable_fst).aestronglyMeasurable) MD (ae_of_all _ fun ω ↦ hDψ_b (Z 0 ω)
      θ₀ hm0)) 1).trans (by
      simp only [Dψ, Function.comp_apply, toSpanSingleton_apply, one_smul]; exact hJ_eq)
  have hCLT := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun k ω ↦ ψ (Z k ω) θ₀) (Y :=
    (id : ℝ → ℝ)) (P' := gaussianReal 0 (Real.toNNReal K)) (hK_eq ▸ HasLaw.id) hψ_memLp (hindep.comp
    (fun _ e ↦ ψ e θ₀) fun _ ↦ hψ_meas θ₀ hm0) fun k ↦ (hident k).comp (hψ_meas θ₀ hm0)
  exact tendstoInDistribution_scalar_huber_sandwich (ι := ℕ) (Ψ := fun θ ↦ ∫ ω, ψ (Z 0 ω) θ ∂μ)
    (Ψ_est := fun (n : ℕ) ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ) hJ (hK_eq ▸
    variance_nonneg _ _) (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hΨ0
    (hJ' ▸ hΨ_fd.hasDerivAt) hθ_meas hθ_cons hZ_approx heq
    (inv_sqrt_smul_eq_sqrt_smul_avg _ hΨ0 ▸ hCLT) HasLaw.id hW
private lemma consistent_and_score_zero_of_isMinOn {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {D₀ : Set E} {m : E₀ → E → ℝ} {ψ : E₀ → E → E} {θ₀
  : E} {Lm Mm c : ℝ} {θ_hat : ℕ → Ω → E} (hD₀ : IsCompact D₀) (hθ₀_int : θ₀ ∈ interior D₀) (hindep :
  iIndepFun Z μ) (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hm_meas : ∀ θ ∈ D₀, Measurable (fun e
  ↦ m e θ)) (hm_bound : ∀ e, ∀ θ ∈ D₀, |m e θ| ≤ Mm) (hm_lip : ∀ e, ∀ θ₁ ∈ D₀, ∀ θ₂ ∈ D₀, |m e θ₁ -
  m e θ₂| ≤ Lm * ‖θ₁ - θ₂‖) (hm_strict : ∀ θ ∈ D₀, θ ≠ θ₀ → ∫ ω, m (Z 0 ω) θ₀ ∂μ < ∫ ω, m (Z 0 ω) θ
  ∂μ) (hm_diff : ∀ k, ∀ᵐ ω ∂μ, ∀ θ ∈ interior D₀, HasFDerivAt (m (Z k ω)) (innerSL ℝ (c • ψ (Z k ω)
  θ)) θ) (hc : c ≠ 0) (hθ_in : ∀ n ω, θ_hat n ω ∈ D₀) (hθ_min : ∀ (n : ℕ) ω, IsMinOn (fun θ ↦ (n :
  ℝ)⁻¹ • ∑ k ∈ Finset.range n, m (Z k ω) θ) D₀ (θ_hat n ω)) : (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
  μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop (𝓝 0)) ∧ (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ μ.real {ω
  | ε ≤ ‖√(n : ℝ) • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) (θ_hat n ω))‖}) atTop (𝓝 0)) := by
  have hm_int (θ : E) (hθ : θ ∈ D₀) : Integrable (fun ω ↦ m (Z 0 ω) θ) μ := Integrable.of_bound
    (((hm_meas θ hθ).comp_aemeasurable (hident 0).aemeasurable_fst).aestronglyMeasurable) Mm
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hm_bound (Z 0 ω) θ hθ)
  have hM_cont : ContinuousOn (fun θ ↦ ∫ ω, m (Z 0 ω) θ ∂μ) D₀ := ((lipschitzOnWith_iff_dist_le_mul
    (K := ⟨max Lm 0, le_max_right _ _⟩)).mpr fun θ₁ h₁ θ₂ h₂ ↦ by
      rw [Real.dist_eq, ← integral_sub (hm_int θ₁ h₁) (hm_int θ₂ h₂), ← Real.norm_eq_abs]; exact
        (norm_integral_le_of_norm_le_const (C := max Lm 0 * dist θ₁ θ₂) (ae_of_all _ fun ω ↦ by
          simpa only [Real.norm_eq_abs, dist_eq_norm] using (hm_lip (Z 0 ω) θ₁ h₁ θ₂ h₂).trans
            (mul_le_mul_of_nonneg_right (le_max_left Lm 0) (norm_nonneg _)))).trans_eq (by
          rw [probReal_univ, mul_one]; rfl)).continuousOn
  have hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ.real {ω | ε ≤ ‖θ_hat n ω - θ₀‖}) atTop
      (𝓝 0) := fun ε hε ↦ (by
    simpa only [dist_eq_norm] using tendsto_measureReal_dist_ge_of_isMinOn_uniform hD₀
      (interior_subset hθ₀_int) hM_cont hm_strict hθ_in hθ_min (fun δ hδ ↦ by
        simpa only [Real.norm_eq_abs] using tendsto_measureReal_sup_sampleAvg_of_lipschitzOn hD₀
          (fun _ _ hij ↦ hindep.indepFun hij) hident hm_meas (fun e θ hθ ↦ by
            simpa only [Real.norm_eq_abs] using hm_bound e θ hθ) (fun e θ₁ h₁ θ₂ h₂ ↦ by
            simpa only [Real.norm_eq_abs, dist_eq_norm] using hm_lip e θ₁ h₁ θ₂ h₂) hδ) hε)
  refine ⟨hθ_cons, fun ε hε ↦ tendsto_measureReal_inv_sqrt_smul_empScore_zero_of_isMinOn
    (M_est := fun n ω θ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, m (Z k ω) θ) (empScore := fun n ω θ ↦
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ) hθ₀_int hθ_cons hc (fun n ↦
      Eventually.of_forall (hθ_min n)) (fun n ↦ by
        filter_upwards [ae_all_iff.mpr hm_diff] with ω hω θ hθ
        have hd : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, innerSL ℝ (c • ψ (Z k ω) θ) =
          innerSL ℝ (c • ((n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, ψ (Z k ω) θ)) :=
          (by ext v; simp [Finset.smul_sum, smul_smul, mul_comm])
        exact hd ▸ (HasFDerivAt.fun_sum fun k _ ↦ hω k θ hθ).const_smul (n : ℝ)⁻¹) hε⟩

/-- **Huber sandwich CLT for empirical $M$-estimators** (`EuclideanSpace ℝ ι`). -/
theorem tendsto_huber_sandwich_c1_iid_of_isMinOn {ι : Type*} [Fintype ι] [DecidableEq ι] {D₀ : Set
  (EuclideanSpace ℝ ι)} {m : E₀ → EuclideanSpace ℝ ι → ℝ} {ψ : E₀ → EuclideanSpace ℝ ι →
  EuclideanSpace ℝ ι} {Dψ : E₀ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
  {θ₀ : EuclideanSpace ℝ ι} {Lm Mm LD MD c : ℝ} {V S : Matrix ι ι ℝ} {θ_hat : ℕ → Ω → EuclideanSpace
  ℝ ι} {W : Ω'' → EuclideanSpace ℝ ι} (hD₀ : IsCompact D₀) (hθ₀_int : θ₀ ∈ interior D₀) (hindep :
  iIndepFun Z μ) (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hm_meas : ∀ θ ∈ D₀, Measurable (fun e
  ↦ m e θ)) (hm_bound : ∀ e, ∀ θ ∈ D₀, |m e θ| ≤ Mm) (hm_lip : ∀ e, ∀ θ₁ ∈ D₀, ∀ θ₂ ∈ D₀, |m e θ₁ -
  m e θ₂| ≤ Lm * ‖θ₁ - θ₂‖) (hm_strict : ∀ θ ∈ D₀, θ ≠ θ₀ → ∫ ω, m (Z 0 ω) θ₀ ∂μ < ∫ ω, m (Z 0 ω) θ
  ∂μ) (hm_diff : ∀ k, ∀ᵐ ω ∂μ, ∀ θ ∈ interior D₀, HasFDerivAt (m (Z k ω)) (innerSL ℝ (c • ψ (Z k ω)
  θ)) θ) (hc : c ≠ 0) (hψ_diff : ∀ e, ∀ θ ∈ D₀, HasFDerivAt (ψ e) (Dψ e θ) θ) (hψ_meas : ∀ θ ∈ D₀,
  Measurable (fun e ↦ ψ e θ)) (hDψ_meas : ∀ θ ∈ D₀, Measurable (fun e ↦ Dψ e θ)) (hψ_memLp : MemLp
  (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ) (hDψ_bound : ∀ e, ∀ θ ∈ D₀, ‖Dψ e θ‖ ≤ MD) (hDψ_lip : ∀ e, ∀ θ₁ ∈ D₀,
  ∀ θ₂ ∈ D₀, ‖Dψ e θ₁ - Dψ e θ₂‖ ≤ LD * ‖θ₁ - θ₂‖) (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0) (hV : IsUnit
  V.det) (hV_eq : ∫ ω, Dψ (Z 0 ω) θ₀ ∂μ = Matrix.toEuclideanCLM (𝕜 := ℝ) V) (hS_eq :
  TauCeti.covMatrix (μ.map fun ω ↦ ψ (Z 0 ω) θ₀) = S) (hθ_meas : ∀ n, AEMeasurable (θ_hat n) μ)
  (hθ_in : ∀ n ω, θ_hat n ω ∈ D₀) (hθ_min : ∀ (n : ℕ) ω, IsMinOn (fun θ ↦ (n : ℝ)⁻¹ • ∑ k ∈
  Finset.range n, m (Z k ω) θ) D₀ (θ_hat n ω)) (hW : HasLaw W (multivariateGaussian 0 (V⁻¹ * S *
  V⁻¹.transpose)) P'') : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (θ_hat n ω - θ₀)) atTop W
  (fun _ ↦ μ) P'' := by
  obtain ⟨R, hR, hbi⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int
  have hs := (Metric.closedBall_subset_ball (half_lt_self hR)).trans (hbi.trans interior_subset)
  obtain ⟨hθ_c, hZ_a⟩ := consistent_and_score_zero_of_isMinOn hD₀ hθ₀_int hindep hident hm_meas
    hm_bound hm_lip hm_strict hm_diff hc hθ_in hθ_min; exact
    tendsto_huber_sandwich_c1_iid_of_lipschitz (half_pos hR) hindep hident (fun e θ hθ ↦ hψ_diff e
    θ (hs hθ)) (fun θ hθ ↦ hψ_meas θ (hs hθ)) (fun θ hθ ↦ hDψ_meas θ (hs hθ)) hψ_memLp (fun e θ
    hθ ↦ hDψ_bound e θ (hs hθ)) (fun e θ₁ h₁ θ₂ h₂ ↦ hDψ_lip e θ₁ (hs h₁) θ₂ (hs h₂)) hΨ0 hV
    hV_eq hS_eq hθ_meas hθ_c hZ_a hW

/-- **Scalar 1D Huber sandwich asymptotic normality for empirical $M$-estimators** on `ℝ`. -/
theorem tendsto_scalar_huber_sandwich_c1_iid_of_isMinOn {D₀ : Set ℝ} {m ψ dψ : E₀ → ℝ → ℝ} {θ₀ Lm Mm
  LD MD c J K : ℝ} {θ_hat : ℕ → Ω → ℝ} {W : Ω'' → ℝ} (hD₀ : IsCompact D₀) (hθ₀_int : θ₀ ∈ interior
  D₀) (hindep : iIndepFun Z μ) (hident : ∀ k, IdentDistrib (Z k) (Z 0) μ μ) (hm_meas : ∀ θ ∈ D₀,
  Measurable (fun e ↦ m e θ)) (hm_bound : ∀ e, ∀ θ ∈ D₀, |m e θ| ≤ Mm) (hm_lip : ∀ e, ∀ θ₁ ∈ D₀, ∀
  θ₂ ∈ D₀, |m e θ₁ - m e θ₂| ≤ Lm * |θ₁ - θ₂|) (hm_strict : ∀ θ ∈ D₀, θ ≠ θ₀ → ∫ ω, m (Z 0 ω) θ₀ ∂μ
  < ∫ ω, m (Z 0 ω) θ ∂μ) (hm_diff : ∀ k, ∀ᵐ ω ∂μ, ∀ θ ∈ interior D₀, HasDerivAt (m (Z k ω)) (c * ψ
  (Z k ω) θ) θ) (hc : c ≠ 0) (hψ_diff : ∀ e, ∀ θ ∈ D₀, HasDerivAt (ψ e) (dψ e θ) θ) (hψ_meas : ∀ θ ∈
  D₀, Measurable (fun e ↦ ψ e θ)) (hdψ_meas : ∀ θ ∈ D₀, Measurable (fun e ↦ dψ e θ)) (hψ_memLp :
  MemLp (fun ω ↦ ψ (Z 0 ω) θ₀) 2 μ) (hdψ_bound : ∀ e, ∀ θ ∈ D₀, |dψ e θ| ≤ MD) (hdψ_lip : ∀ e, ∀ θ₁
  ∈ D₀, ∀ θ₂ ∈ D₀, |dψ e θ₁ - dψ e θ₂| ≤ LD * |θ₁ - θ₂|) (hΨ0 : ∫ ω, ψ (Z 0 ω) θ₀ ∂μ = 0) (hJ : 0 <
  J) (hJ_eq : ∫ ω, dψ (Z 0 ω) θ₀ ∂μ = J) (hK_eq : Var[fun ω ↦ ψ (Z 0 ω) θ₀; μ] = K) (hθ_meas : ∀ n,
  AEMeasurable (θ_hat n) μ) (hθ_in : ∀ n ω, θ_hat n ω ∈ D₀) (hθ_min : ∀ (n : ℕ) ω, IsMinOn (fun θ ↦
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, m (Z k ω) θ) D₀ (θ_hat n ω)) (hW : HasLaw W (gaussianReal 0
  (Real.toNNReal (J⁻¹ * K * J⁻¹))) P'') : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (θ_hat n
  ω - θ₀)) atTop W (fun _ ↦ μ) P'' := by
  obtain ⟨R, hR, hbi⟩ := Metric.isOpen_iff.mp isOpen_interior θ₀ hθ₀_int
  have hs := (Metric.closedBall_subset_ball (half_lt_self hR)).trans (hbi.trans interior_subset)
  obtain ⟨hθ_c, hZ_a⟩ := consistent_and_score_zero_of_isMinOn (ψ := ψ) hD₀ hθ₀_int hindep hident
    hm_meas hm_bound (fun e θ₁ h₁ θ₂ h₂ ↦ by
      simpa only [Real.norm_eq_abs] using hm_lip e θ₁ h₁ θ₂ h₂) hm_strict (fun k ↦ by
      filter_upwards [hm_diff k] with ω hω θ hθ; convert (hω θ hθ).hasFDerivAt using 1
      exact ContinuousLinearMap.ext_ring (by simp [smul_eq_mul, mul_comm])) hc hθ_in hθ_min
  exact tendsto_scalar_huber_sandwich_c1_iid_of_lipschitz (half_pos hR) hindep hident (fun e θ hθ ↦
    hψ_diff e θ (hs hθ)) (fun θ hθ ↦ hψ_meas θ (hs hθ)) (fun θ hθ ↦ hdψ_meas θ (hs hθ))
    hψ_memLp (fun e θ hθ ↦ hdψ_bound e θ (hs hθ)) (fun e θ₁ h₁ θ₂ h₂ ↦ hdψ_lip e θ₁ (hs h₁) θ₂
    (hs h₂)) hΨ0 hJ hJ_eq hK_eq hθ_meas hθ_c hZ_a hW
end C1IIDSec
end Papers.arxiv_2506_04445
