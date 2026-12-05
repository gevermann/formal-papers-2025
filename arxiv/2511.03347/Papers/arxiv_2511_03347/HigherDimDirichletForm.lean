module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.ClosedFormSemigroup
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2511_03347.HigherDimBlock
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Limit
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Higher-Dimensional Slow-Fast and Effective Dirichlet Forms

This module formalizes the weighted $(d+m)$-dimensional slow-fast Dirichlet form $(E_n, D(E_n))$
on $L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$ and the limiting $d$-dimensional effective
Dirichlet form $(E, D(E))$ on $L^2(\mathbb{R}^d, \mu_\infty)$ with Bochner diffusion tensor
$\bar{M}_1$, together with entrywise continuity of the symmetric square root $\bar{\sigma}_1$,
completeness, explicit bilinear representations, and density of smooth compactly supported
functions, from Sections 4.4 and 4.5 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`)
under standard Lean axioms.

## Main declarations

* **Continuity of the effective square root**: `continuous_effectiveSqrtMatrix`.
* **Higher-dimensional slow-fast Dirichlet form**: `higherDimSlowFastDirichletForm`,
  `mem_higherDimSlowFastDirichletForm_domain_iff`, `higherDimSlowFastDirichletForm_bilinear_eq`,
  `contDiff_hasCompactSupport_mem_higherDimSlowFastDirichletForm_domain`,
  `dense_higherDimSlowFastDirichletForm_domain`.
* **Higher-dimensional effective Dirichlet form**: `higherDimEffectiveDirichletForm`,
  `mem_higherDimEffectiveDirichletForm_domain_iff`, `higherDimEffectiveDirichletForm_bilinear_eq`,
  `contDiff_hasCompactSupport_mem_higherDimEffectiveDirichletForm_domain`,
  `dense_higherDimEffectiveDirichletForm_domain`.

## Source correspondence

Corresponds to `main.tex` lines `886-940` (§4.4) and `950-953`
(§4.5).
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 4.4.5: Continuous Matrix Inverses and Effective Square Root -/

private lemma posDef_of_uniformElliptic {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hSymm : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hell : ∀ ξ : Fin r → ℝ, c * ∑ i : Fin r, ξ i ^ 2 ≤ dotProduct ξ (M *ᵥ ξ)) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun ξ hξ ↦ ?_⟩
  rw [star_trivial]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hsum_pos : 0 < ∑ i : Fin r, ξ i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (ξ i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact lt_of_lt_of_le (mul_pos hc hsum_pos) (hell ξ)

private lemma continuous_entrywise_matrix_inv {E : Type*} [TopologicalSpace E] {r : ℕ}
    {M : E → Matrix (Fin r) (Fin r) ℝ}
    (hM_cont : ∀ i j : Fin r, Continuous (fun p ↦ M p i j))
    (hM_posDef : ∀ p : E, (M p).PosDef) :
    ∀ i j : Fin r, Continuous (fun p ↦ (M p)⁻¹ i j) := by
  have hM : Continuous M := continuous_pi fun i ↦ continuous_pi fun j ↦ hM_cont i j
  have hdet : Continuous (fun p ↦ (M p).det) := hM.matrix_det
  have hdet_ne : ∀ p : E, (M p).det ≠ 0 := fun p ↦ (hM_posDef p).det_pos.ne'
  have hadj : Continuous (fun p ↦ (M p).adjugate) := hM.matrix_adjugate
  intro i j
  have heq : (fun p ↦ (M p)⁻¹ i j) = fun p ↦ ((M p).det)⁻¹ * (M p).adjugate i j := funext fun p ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet.inv₀ hdet_ne).mul ((continuous_apply j).comp ((continuous_apply i).comp hadj))

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Entrywise continuity of the symmetric square root `effectiveSqrtMatrix V σ₁` from entrywise
continuity of `effectiveDiffMatrix V σ₁`. -/
theorem continuous_effectiveSqrtMatrix {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j)) :
    ∀ i j : Fin d, Continuous (fun x ↦ effectiveSqrtMatrix V σ₁ x i j) := by
  let toL2 : (Fin d → Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun M ↦ M, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h_in := toL2.continuous_of_finiteDimensional.comp
    (continuous_pi fun i ↦ continuous_pi fun j ↦ hMeff_cont i j)
  have h_sqrt := CFC.continuousOn_sqrt.comp_continuous h_in fun x ↦
    Matrix.nonneg_iff_posSemidef.mpr (effectiveDiffMatrix_posSemidef V σ₁ x)
  intro i j
  let evalIJ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (evalIJ.continuous_of_finiteDimensional.comp h_sqrt).congr fun x ↦ by
    rw [effectiveSqrtMatrix_apply]; rfl

/-! ### Generic Weighted-Sobolev Completeness and Density Helpers -/

private lemma tendsto_finset_sum_zero_gen {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma cauchySeq_of_norm_sq_lt {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hx : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ‖x j - x k‖ ^ 2 < ε) : CauchySeq x := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N, hN⟩ := hx (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun j hj k hk ↦ ?_⟩
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (hN j hj k hk)

private lemma iSup_ball_nat_eq_top_space (E : Type*) [SeminormedAddCommGroup E] :
    (⨆ R : ℕ, (⟨Metric.ball (0 : E) ((R : ℝ) + 1), Metric.isOpen_ball⟩ : Opens E)) = ⊤ := by
  apply SetLike.coe_injective
  rw [Opens.coe_iSup, Opens.coe_top, eq_univ_iff_forall]
  intro x
  obtain ⟨R, hR⟩ := exists_nat_gt ‖x‖
  exact mem_iUnion.mpr ⟨R, Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith)⟩

private lemma measure_restrict_ball_le_smul_withDensity_gen {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x) :
    volume.restrict B ≤ (ENNReal.ofReal c)⁻¹ • (volume.withDensity w) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'),
    ← lintegral_indicator_one (hs.inter hBm), ← lintegral_indicator hs]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_imp_of_ae_restrict hw] with x hx
  by_cases hxs : x ∈ s
  · by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem (Set.mem_inter hxs hxB),
        Set.indicator_of_mem hxs, Pi.one_apply]
      rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (hx hxB) _
    · simp [hxs, hxB]
  · simp [hxs]

private lemma memLp_restrict_and_lintegral_enorm_le_gen {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B) (hBfin : volume B < ⊤)
    {c : ℝ} (hc : 0 < c) (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x)
    (u : E → ℝ) (hu : MemLp u 2 (volume.withDensity w)) :
    IntegrableOn u B volume ∧
      ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤
        ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w) := by
  have hmeas_le := measure_restrict_ball_le_smul_withDensity_gen hBm hc hw
  have hc_ne_top : (ENNReal.ofReal c)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'
  have hu2 : MemLp u 2 (volume.restrict B) := (hu.smul_measure hc_ne_top).mono_measure hmeas_le
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hBfin⟩
  refine ⟨memLp_one_iff_integrable.mp (hu2.mono_exponent one_le_two), ?_⟩
  have h2 : eLpNorm u 1 (volume.restrict B) ≤
      eLpNorm u 2 (volume.restrict B) * (volume B) ^ (1 / 2 : ℝ) := by
    have h0 : eLpNorm u 1 (volume.restrict B) ≤
        eLpNorm u 2 (volume.restrict B) * (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) := by
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hu2.aestronglyMeasurable
    have h3 : (volume.restrict B Set.univ) ^ (1 / 1 - 1 / 2 : ℝ) = (volume B) ^ (1 / 2 : ℝ) := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; norm_num
    rwa [h3] at h0
  have h4 : eLpNorm u 2 (volume.restrict B) ≤
      ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w) := by
    have hs := eLpNorm_smul_measure_le (ENNReal.ofReal c)⁻¹ u 2 (volume.withDensity w)
    have hp : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    rw [hp, smul_eq_mul] at hs
    exact (eLpNorm_mono_measure u hmeas_le (p := 2)).trans hs
  calc ∫⁻ x in B, ‖u x‖ₑ ∂volume ≤ eLpNorm u 1 (volume.restrict B) := lintegral_eNorm_le_eLpNorm_one
    _ ≤ eLpNorm u 2 (volume.restrict B) * (volume B) ^ (1 / 2 : ℝ) := h2
    _ ≤ (((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ)) * eLpNorm u 2 (volume.withDensity w)) *
          (volume B) ^ (1 / 2 : ℝ) := by gcongr
    _ = ((ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)) *
          eLpNorm u 2 (volume.withDensity w) := by ring

private lemma tendsto_lintegral_enorm_sub_of_tendsto_lp_gen {E : Type*} [MeasureSpace E]
    {w : E → ℝ≥0∞} {B : Set E} (hBm : MeasurableSet B) (hBfin : volume B < ⊤)
    {c : ℝ} (hc : 0 < c) (hw : ∀ᵐ x ∂(volume.restrict B), ENNReal.ofReal c ≤ w x)
    {u : ℕ → E → ℝ} {u₀ : E → ℝ} (hu : ∀ k, MemLp (u k - u₀) 2 (volume.withDensity w))
    (hlim : Tendsto (fun k ↦ eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫⁻ x in B, ‖u k x - u₀ x‖ₑ ∂volume) atTop (𝓝 0) := by
  let K : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hc).ne'))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) hBfin.ne)
  have hK0 : Tendsto (fun k ↦ K * eLpNorm (u k - u₀) 2 (volume.withDensity w)) atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hK)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hK0 (fun _ ↦ by positivity)
    fun k ↦ (memLp_restrict_and_lintegral_enorm_le_gen hBm hBfin hc hw (u k - u₀) (hu k)).2

private lemma isLocallyFiniteMeasure_withDensity_ofReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)] {ρ : E → ℝ} (hρ_cont : Continuous ρ) :
    IsLocallyFiniteMeasure (volume.withDensity fun p ↦ ENNReal.ofReal (ρ p)) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, _, hymax⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    ⟨x, Metric.mem_closedBall_self zero_le_one⟩ hρ_cont.continuousOn
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  rw [withDensity_apply _ Metric.isOpen_ball.measurableSet]
  have hle : ∫⁻ z in Metric.ball x 1, ENNReal.ofReal (ρ z) ∂volume ≤
      ∫⁻ _ in Metric.ball x 1, ENNReal.ofReal (ρ y) ∂volume :=
    setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
      (ae_of_all _ fun z hz ↦ ENNReal.ofReal_le_ofReal (hymax (Metric.ball_subset_closedBall hz)))
  rw [setLIntegral_const] at hle
  exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)

private lemma hasWeakLineDerivOn_of_contDiff_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : E) :
    HasWeakLineDerivOn volume ⊤ φ (fun p ↦ lineDeriv ℝ φ p v) v := by
  have hcont : Continuous (fun p ↦ lineDeriv ℝ φ p v) := by
    have heq : (fun p ↦ lineDeriv ℝ φ p v) = fun p ↦ fderiv ℝ φ p v :=
      funext fun p ↦ (hφ.differentiable (by simp) p).lineDeriv_eq_fderiv
    rw [heq]; exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    (hφ.continuous.locallyIntegrable.locallyIntegrableOn _)
    (hcont.locallyIntegrable.locallyIntegrableOn _)
    fun p _ ↦ ((hφ.differentiable (by simp) p).lineDifferentiableAt).hasLineDerivAt

private lemma hasCompactSupport_lineDeriv_gen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} (hφc : HasCompactSupport φ) (v : E) :
    HasCompactSupport (fun p ↦ lineDeriv ℝ φ p v) := by
  refine HasCompactSupport.of_support_subset_isCompact hφc fun x hx ↦ ?_
  by_contra hnot
  exact hx (TauCeti.lineDeriv_of_notMem_tsupport hnot v)

/-- Generic matrix-weighted weak-derivative limit lemma: given a uniformly elliptic continuous
matrix field `A : E → Matrix (Fin r) (Fin s) ℝ` with `M p := A p * (A p)ᵀ`, if `u k → f₀` in
`L²(μ)` and `Aᵀ *ᵥ (du k) → g₀` in `L²(μ)^s`, then `d₀ := M⁻¹ *ᵥ (A *ᵥ g₀)` gives the weak
derivatives of `f₀` and satisfies `Aᵀ *ᵥ d₀ =ᵐ[volume] g₀`. -/
private lemma matrixWeighted_weakLineDeriv_limit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsLocallyFiniteMeasure (volume : Measure E)]
    {r s : ℕ} {ρ : E → ℝ} (hρ_cont : Continuous ρ) (hρ_pos : ∀ p : E, 0 < ρ p)
    {μ : Measure E} (hμ : μ = volume.withDensity fun p ↦ ENNReal.ofReal (ρ p))
    {A : E → Matrix (Fin r) (Fin s) ℝ}
    (hA_cont : ∀ i ℓ, Continuous (fun p ↦ A p i ℓ))
    {c : ℝ} (hc : 0 < c)
    (hell : ∀ p (ξ : Fin r → ℝ),
      c * ∑ i : Fin r, ξ i ^ 2 ≤ dotProduct ξ ((A p * (A p).transpose) *ᵥ ξ))
    (v : Fin r → E)
    {u : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ} (hu : Tendsto u atTop (𝓝 f₀))
    {du : ℕ → Fin r → E → ℝ}
    (hdu_weak : ∀ k i, HasWeakLineDerivOn volume ⊤ (u k : E → ℝ) (du k i) (v i))
    {gSeq : Fin s → ℕ → Lp ℝ 2 μ} {g₀ : Fin s → Lp ℝ 2 μ}
    (hg : ∀ ℓ, Tendsto (gSeq ℓ) atTop (𝓝 (g₀ ℓ)))
    (hg_eq : ∀ k ℓ, (gSeq ℓ k : E → ℝ) =ᵐ[volume] fun p ↦ ∑ i : Fin r, A p i ℓ * du k i p) :
    let M : E → Matrix (Fin r) (Fin r) ℝ := fun p ↦ A p * (A p).transpose
    let d₀ : Fin r → E → ℝ :=
      fun i p ↦ ((M p)⁻¹ *ᵥ (A p *ᵥ fun ℓ ↦ (g₀ ℓ : E → ℝ) p)) i
    (∀ i : Fin r, HasWeakLineDerivOn volume ⊤ (f₀ : E → ℝ) (d₀ i) (v i)) ∧
      (∀ ℓ : Fin s, (fun p ↦ ∑ i : Fin r, A p i ℓ * d₀ i p) =ᵐ[volume] (g₀ ℓ : E → ℝ)) := by
  subst hμ
  have hvol_ac : (volume : Measure E) ≪ volume.withDensity fun p ↦ ENNReal.ofReal (ρ p) :=
    withDensity_absolutelyContinuous'
      (ENNReal.continuous_ofReal.comp hρ_cont).measurable.aemeasurable
      (ae_of_all _ fun p ↦ (ENNReal.ofReal_pos.mpr (hρ_pos p)).ne')
  let M : E → Matrix (Fin r) (Fin r) ℝ := fun p ↦ A p * (A p).transpose
  have hM_posDef : ∀ p, (M p).PosDef := fun p ↦ posDef_of_uniformElliptic
    (by dsimp [M]; rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]) hc (hell p)
  have hM_cont : ∀ i j : Fin r, Continuous (fun p ↦ M p i j) := fun i j ↦ by
    simp_rw [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun ℓ _ ↦ (hA_cont i ℓ).mul (hA_cont j ℓ)
  have hMinv_cont := continuous_entrywise_matrix_inv hM_cont hM_posDef
  let B : E → Matrix (Fin r) (Fin s) ℝ := fun p ↦ (M p)⁻¹ * A p
  have hB_cont : ∀ i ℓ, Continuous (fun p ↦ B p i ℓ) := fun i ℓ ↦ by
    simp_rw [B, Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ ↦ (hMinv_cont i j).mul (hA_cont j ℓ)
  let d₀ : Fin r → E → ℝ := fun i p ↦ ((M p)⁻¹ *ᵥ (A p *ᵥ fun ℓ ↦ (g₀ ℓ : E → ℝ) p)) i
  have hd₀_eq : ∀ i p, d₀ i p = ∑ ℓ : Fin s, B p i ℓ * (g₀ ℓ : E → ℝ) p := fun i p ↦ by
    dsimp [d₀, B]
    rw [Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have hdu_rec : ∀ k i, du k i =ᵐ[volume]
      fun p ↦ ∑ ℓ : Fin s, B p i ℓ * (gSeq ℓ k : E → ℝ) p := fun k i ↦ by
    have hall : ∀ᵐ p ∂volume, ∀ ℓ : Fin s,
        (gSeq ℓ k : E → ℝ) p = ∑ j : Fin r, A p j ℓ * du k j p :=
      ae_all_iff.mpr fun ℓ ↦ (hg_eq k ℓ).mono fun _ h ↦ h
    filter_upwards [hall] with p hp
    have hvec : (fun ℓ ↦ (gSeq ℓ k : E → ℝ) p) = (A p).transpose *ᵥ (fun j ↦ du k j p) := by
      ext ℓ; rw [hp ℓ]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    have hinv : (M p)⁻¹ * M p = 1 :=
      Matrix.nonsing_inv_mul (M p) (isUnit_iff_ne_zero.mpr (hM_posDef p).det_pos.ne')
    have hcalc : (B p *ᵥ fun ℓ ↦ (gSeq ℓ k : E → ℝ) p) = fun j ↦ du k j p := by
      rw [hvec, Matrix.mulVec_mulVec]; dsimp [B]; rw [Matrix.mul_assoc]
      change ((M p)⁻¹ * M p) *ᵥ (fun j ↦ du k j p) = _; rw [hinv, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using (congrFun hcalc i).symm
  have hd₀_meas : ∀ i : Fin r, AEStronglyMeasurable (d₀ i) volume := fun i ↦ by
    rw [show d₀ i = fun p ↦ ∑ ℓ : Fin s, B p i ℓ * (g₀ ℓ : E → ℝ) p from funext (hd₀_eq i)]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun ℓ _ ↦
      (hB_cont i ℓ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (g₀ ℓ)).mono_ac hvol_ac)
  have hball_data : ∀ R : ℕ,
      let Ball : Set E := Metric.ball 0 ((R : ℝ) + 1)
      LocallyIntegrableOn (f₀ : E → ℝ) (⟨Ball, Metric.isOpen_ball⟩ : Opens E) volume ∧
      (∀ i : Fin r, LocallyIntegrableOn (d₀ i) (⟨Ball, Metric.isOpen_ball⟩ : Opens E) volume) ∧
      Tendsto (fun k ↦ ∫⁻ p in Ball, ‖(u k : E → ℝ) p - (f₀ : E → ℝ) p‖ₑ ∂volume) atTop (𝓝 0) ∧
      (∀ ℓ : Fin s,
        Tendsto (fun k ↦ ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume)
          atTop (𝓝 0)) ∧
      (∀ i : Fin r,
        Tendsto (fun k ↦ ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume) atTop (𝓝 0)) := fun R ↦ by
    let Ball : Set E := Metric.ball 0 ((R : ℝ) + 1)
    have hK := isCompact_closedBall (0 : E) ((R : ℝ) + 1)
    have hne : (Metric.closedBall (0 : E) ((R : ℝ) + 1)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨pρ, _, hpρmin⟩ := hK.exists_isMinOn hne hρ_cont.continuousOn
    have hcρ : 0 < ρ pρ := hρ_pos pρ
    have hw_meas : ∀ᵐ p ∂(volume.restrict Ball), ENNReal.ofReal (ρ pρ) ≤ ENNReal.ofReal (ρ p) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun p hp ↦
        ENNReal.ofReal_le_ofReal (hpρmin (Metric.ball_subset_closedBall hp))
    have hBfin : volume Ball < ⊤ := measure_ball_lt_top
    have hf₀_loc : LocallyIntegrableOn (f₀ : E → ℝ) (⟨Ball, Metric.isOpen_ball⟩ : Opens E) volume :=
      ((memLp_restrict_and_lintegral_enorm_le_gen Metric.isOpen_ball.measurableSet hBfin hcρ
        hw_meas f₀ (Lp.memLp f₀)).1).locallyIntegrableOn
    have hmeas_le := measure_restrict_ball_le_smul_withDensity_gen Metric.isOpen_ball.measurableSet
      hcρ hw_meas
    have hg₀_mem : ∀ ℓ : Fin s, MemLp (g₀ ℓ : E → ℝ) 2 (volume.restrict Ball) := fun ℓ ↦
      ((Lp.memLp (g₀ ℓ)).smul_measure
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcρ).ne')).mono_measure hmeas_le
    have hB_bdd : ∀ i ℓ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ball, |B p i ℓ| ≤ C := fun i ℓ ↦ by
      obtain ⟨q, _, hqmax⟩ := hK.exists_isMaxOn hne (hB_cont i ℓ).abs.continuousOn
      exact ⟨|B q i ℓ|, abs_nonneg _, fun p hp ↦ hqmax (Metric.ball_subset_closedBall hp)⟩
    have : IsFiniteMeasure (volume.restrict Ball) := ⟨by simpa using hBfin⟩
    have hd₀_loc : ∀ i : Fin r,
        LocallyIntegrableOn (d₀ i) (⟨Ball, Metric.isOpen_ball⟩ : Opens E) volume := fun i ↦ by
      have hmem2 : MemLp (d₀ i) 2 (volume.restrict Ball) := by
        rw [show d₀ i = fun p ↦ ∑ ℓ : Fin s, B p i ℓ * (g₀ ℓ : E → ℝ) p from funext (hd₀_eq i)]
        refine memLp_finsetSum Finset.univ fun ℓ _ ↦ ?_
        obtain ⟨C, hC0, hC⟩ := hB_bdd i ℓ
        refine ((hg₀_mem ℓ).const_mul C).mono
          (((hB_cont i ℓ).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable (g₀ ℓ)).mono_ac hvol_ac)).restrict) ?_
        filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
        exact mul_le_mul_of_nonneg_right (hC p hp) (abs_nonneg _)
      exact IntegrableOn.locallyIntegrableOn
        (memLp_one_iff_integrable.mp (hmem2.mono_exponent one_le_two))
    have hlim_f : Tendsto (fun k ↦ ∫⁻ p in Ball, ‖(u k : E → ℝ) p - (f₀ : E → ℝ) p‖ₑ ∂volume)
        atTop (𝓝 0) :=
      tendsto_lintegral_enorm_sub_of_tendsto_lp_gen Metric.isOpen_ball.measurableSet hBfin hcρ
        hw_meas (fun k ↦ (Lp.memLp (u k)).sub (Lp.memLp f₀))
        (by rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hu; simpa using hu)
    have hlim_g : ∀ ℓ : Fin s,
        Tendsto (fun k ↦ ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume)
          atTop (𝓝 0) := fun ℓ ↦
      tendsto_lintegral_enorm_sub_of_tendsto_lp_gen Metric.isOpen_ball.measurableSet hBfin hcρ
        hw_meas (fun k ↦ (Lp.memLp (gSeq ℓ k)).sub (Lp.memLp (g₀ ℓ)))
        (by have hgl := hg ℓ; rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hgl; simpa using hgl)
    have hlim_d : ∀ i : Fin r,
        Tendsto (fun k ↦ ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume) atTop (𝓝 0) := fun i ↦ by
      choose C _ hC using fun ℓ ↦ hB_bdd i ℓ
      have hmono : ∀ k, ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume ≤
          ∑ ℓ : Fin s, ENNReal.ofReal (C ℓ) *
            ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume := fun k ↦ by
        have hpt : ∀ᵐ p ∂(volume.restrict Ball), ‖du k i p - d₀ i p‖ₑ ≤
            ∑ ℓ : Fin s, ENNReal.ofReal (C ℓ) * ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ := by
          filter_upwards [ae_restrict_of_ae (hdu_rec k i),
            ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hrec hpB
          rw [hrec, hd₀_eq i p, ← Finset.sum_sub_distrib]
          calc ‖∑ ℓ : Fin s, (B p i ℓ * (gSeq ℓ k : E → ℝ) p - B p i ℓ * (g₀ ℓ : E → ℝ) p)‖ₑ
              ≤ ∑ ℓ : Fin s, ‖B p i ℓ * ((gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p)‖ₑ := by
                simp_rw [← mul_sub]; exact eNorm_sum_le _ _
            _ ≤ ∑ ℓ : Fin s, ENNReal.ofReal (C ℓ) *
                  ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ := Finset.sum_le_sum fun ℓ _ ↦ by
                rw [eNorm_mul, ← ofReal_norm (B p i ℓ), Real.norm_eq_abs]
                exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC ℓ p hpB)) _
        calc ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume
            ≤ ∫⁻ p in Ball, ∑ ℓ : Fin s, ENNReal.ofReal (C ℓ) *
                ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume := lintegral_mono_ae hpt
          _ = ∑ ℓ : Fin s, ENNReal.ofReal (C ℓ) *
                ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume := by
              rw [lintegral_finsetSum' (f := fun ℓ p ↦ ENNReal.ofReal (C ℓ) *
                ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ) Finset.univ fun ℓ _ ↦
                ((((Lp.aestronglyMeasurable (gSeq ℓ k)).sub
                  (Lp.aestronglyMeasurable (g₀ ℓ))).mono_ac hvol_ac).eNorm.restrict).const_mul _]
              exact Finset.sum_congr rfl fun ℓ _ ↦ lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_finset_sum_zero_gen Finset.univ fun ℓ _ ↦ by
          simpa [mul_zero] using
            ENNReal.Tendsto.const_mul (hlim_g ℓ) (Or.inr ENNReal.ofReal_ne_top))
        (fun _ ↦ by positivity) hmono
    exact ⟨hf₀_loc, hd₀_loc, hlim_f, hlim_g, hlim_d⟩
  refine ⟨fun i ↦ ?_, fun ℓ ↦ ?_⟩
  · rw [← iSup_ball_nat_eq_top_space E, TauCeti.hasWeakLineDerivOn_iSup_iff]
    intro R; obtain ⟨hf₀_loc, hd₀_loc, hlim_f, _, hlim_d⟩ := hball_data R
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub hf₀_loc (hd₀_loc i)
      (fun k ↦ (hdu_weak k i).mono le_top) hlim_f (hlim_d i)
  · have hball_ae : ∀ R : ℕ, ∀ᵐ p ∂(volume.restrict (Metric.ball (0 : E) ((R : ℝ) + 1))),
        ∑ i : Fin r, A p i ℓ * d₀ i p = (g₀ ℓ : E → ℝ) p := fun R ↦ by
      let Ball : Set E := Metric.ball (0 : E) ((R : ℝ) + 1)
      obtain ⟨_, _, _, hlim_g, hlim_d⟩ := hball_data R
      have hK := isCompact_closedBall (0 : E) ((R : ℝ) + 1)
      have hne : (Metric.closedBall (0 : E) ((R : ℝ) + 1)).Nonempty :=
        ⟨0, Metric.mem_closedBall_self (by positivity)⟩
      have hA_bdd : ∀ i : Fin r, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ Ball, |A p i ℓ| ≤ C := fun i ↦ by
        obtain ⟨q, _, hqmax⟩ := hK.exists_isMaxOn hne (hA_cont i ℓ).abs.continuousOn
        exact ⟨|A q i ℓ|, abs_nonneg _, fun p hp ↦ hqmax (Metric.ball_subset_closedBall hp)⟩
      choose CA _ hCA using hA_bdd
      have hzero : ∫⁻ p in Ball, ‖(∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume =
          0 := by
        have hle : ∀ k : ℕ,
            ∫⁻ p in Ball, ‖(∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume ≤
              (∑ i : Fin r, ENNReal.ofReal (CA i) * ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume) +
              ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume := fun k ↦ by
          have hpt : ∀ᵐ p ∂(volume.restrict Ball),
              ‖(∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p‖ₑ ≤
                (∑ i : Fin r, ENNReal.ofReal (CA i) * ‖du k i p - d₀ i p‖ₑ) +
                ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ := by
            filter_upwards [ae_restrict_of_ae (hg_eq k ℓ),
              ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hgp hpB
            have htri : (∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p =
                (∑ i : Fin r, A p i ℓ * (d₀ i p - du k i p)) +
                  ((gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p) := by
              rw [hgp]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
            rw [htri]
            refine (eNorm_add_le _ _).trans (add_le_add_left ?_ _)
            calc ‖∑ i : Fin r, A p i ℓ * (d₀ i p - du k i p)‖ₑ
                ≤ ∑ i : Fin r, ‖A p i ℓ * (d₀ i p - du k i p)‖ₑ := eNorm_sum_le _ _
              _ ≤ ∑ i : Fin r, ENNReal.ofReal (CA i) * ‖du k i p - d₀ i p‖ₑ :=
                  Finset.sum_le_sum fun i _ ↦ by
                    rw [eNorm_mul, ← ofReal_norm (A p i ℓ), Real.norm_eq_abs,
                      show d₀ i p - du k i p = -(du k i p - d₀ i p) by ring, eNorm_neg]
                    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCA i p hpB)) _
          have hdu_aem : ∀ i : Fin r, AEMeasurable (fun p ↦ ‖du k i p - d₀ i p‖ₑ)
              (volume.restrict Ball) := fun i ↦
            (((hdu_weak k i).locallyIntegrableOn_deriv.aestronglyMeasurable.mono_measure
              (Measure.restrict_mono (Set.subset_univ _) le_rfl)).sub (hd₀_meas i).restrict).eNorm
          have hg_aem : AEMeasurable (fun p ↦ ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ)
              (volume.restrict Ball) :=
            (((Lp.aestronglyMeasurable (gSeq ℓ k)).sub
              (Lp.aestronglyMeasurable (g₀ ℓ))).mono_ac hvol_ac).eNorm.restrict
          calc ∫⁻ p in Ball, ‖(∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume
              ≤ ∫⁻ p in Ball, ((∑ i : Fin r, ENNReal.ofReal (CA i) * ‖du k i p - d₀ i p‖ₑ) +
                  ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ) ∂volume := lintegral_mono_ae hpt
            _ = (∑ i : Fin r, ENNReal.ofReal (CA i) * ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume) +
                  ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume := by
                rw [lintegral_add_right' _ hg_aem,
                  lintegral_finsetSum' (f := fun i p ↦
                    ENNReal.ofReal (CA i) * ‖du k i p - d₀ i p‖ₑ) Finset.univ
                    fun i _ ↦ (hdu_aem i).const_mul _]
                congr 1; exact Finset.sum_congr rfl fun i _ ↦
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        have hrhs0 : Tendsto (fun k : ℕ ↦
            (∑ i : Fin r, ENNReal.ofReal (CA i) * ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume) +
              ∫⁻ p in Ball, ‖(gSeq ℓ k : E → ℝ) p - (g₀ ℓ : E → ℝ) p‖ₑ ∂volume) atTop (𝓝 0) := by
          have h1 := tendsto_finset_sum_zero_gen (Finset.univ : Finset (Fin r))
            (f := fun i k ↦ ENNReal.ofReal (CA i) * ∫⁻ p in Ball, ‖du k i p - d₀ i p‖ₑ ∂volume)
            fun i _ ↦ by
              simpa [mul_zero] using
                ENNReal.Tendsto.const_mul (hlim_d i) (Or.inr ENNReal.ofReal_ne_top)
          simpa using h1.add (hlim_g ℓ)
        exact le_antisymm (ge_of_tendsto hrhs0 (Filter.Eventually.of_forall hle)) bot_le
      have haem : AEMeasurable (fun p ↦ ‖(∑ i : Fin r, A p i ℓ * d₀ i p) - (g₀ ℓ : E → ℝ) p‖ₑ)
          (volume.restrict Ball) :=
        (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (hA_cont i ℓ).aestronglyMeasurable.mul (hd₀_meas i)).sub
          ((Lp.aestronglyMeasurable (g₀ ℓ)).mono_ac hvol_ac)).eNorm).restrict
      filter_upwards [(lintegral_eq_zero_iff' haem).mp hzero] with p hp
      exact sub_eq_zero.mp (eNorm_eq_zero.mp hp)
    have hall : ∀ᵐ p ∂volume, ∀ R : ℕ, p ∈ Metric.ball (0 : E) ((R : ℝ) + 1) →
        ∑ i : Fin r, A p i ℓ * d₀ i p = (g₀ ℓ : E → ℝ) p :=
      ae_all_iff.mpr fun R ↦ ae_imp_of_ae_restrict (hball_ae R)
    filter_upwards [hall] with p hp
    obtain ⟨R, hR⟩ := exists_nat_gt ‖p‖
    exact hp R (Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith))

private lemma sum_mul_sigma_eq_dotProduct {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (u v : Fin r → ℝ) :
    ∑ ℓ : Fin s, (∑ i : Fin r, A i ℓ * u i) * (∑ j : Fin r, A j ℓ * v j) =
      dotProduct u ((A * A.transpose) *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ ℓ : Fin s, (∑ i : Fin r, A i ℓ * u i) * (∑ j : Fin r, A j ℓ * v j)
      = ∑ ℓ : Fin s, ∑ i : Fin r, ∑ j : Fin r, u i * (A i ℓ * A j ℓ * v j) :=
          Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin r, ∑ ℓ : Fin s, ∑ j : Fin r, u i * (A i ℓ * A j ℓ * v j) := Finset.sum_comm
    _ = ∑ i : Fin r, ∑ j : Fin r, ∑ ℓ : Fin s, u i * (A i ℓ * A j ℓ * v j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin r, u i * ∑ j : Fin r, (∑ ℓ : Fin s, A i ℓ * A j ℓ) * v j :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]

/-! ### Section 4.4.6: Higher-Dimensional Slow-Fast Dirichlet Form `(E_n, D(E_n))` -/

private noncomputable def higherDimSlowFastSubmodule {d m d' m' : ℕ} (n : ℕ)
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (Z_V : ℝ) (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2))
    (hZ : 0 < Z_V) :
    Submodule ℝ (Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) where
  carrier := {F : Lp ℝ 2 (higherDimGibbsMeasure V Z_V) |
    ∃ (dxF : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ)
      (dyF : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dxF i) (Pi.single i 1, 0)) ∧
      (∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dyF a) (0, Pi.single a 1)) ∧
      (∀ ℓ : Fin d', MemLp (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dxF i p) 2
        (higherDimGibbsMeasure V Z_V)) ∧
      (∀ r : Fin m', MemLp (fun p ↦ Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dyF a p) 2
        (higherDimGibbsMeasure V Z_V))}
  zero_mem' := by
    have h0 := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
      ((volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
        (Lp.coeFn_zero ℝ 2 (higherDimGibbsMeasure V Z_V)).symm)
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ hasWeakLineDerivOn_zero.congr_ae h0,
      fun _ ↦ hasWeakLineDerivOn_zero.congr_ae h0, fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro F G ⟨dxF, dyF, hFx, hFy, hmxF, hmyF⟩ ⟨dxG, dyG, hGx, hGy, hmxG, hmyG⟩
    have hae := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
      ((volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq (Lp.coeFn_add F G).symm)
    refine ⟨fun i ↦ dxF i + dxG i, fun a ↦ dyF a + dyG a,
      fun i ↦ ((hFx i).add (hGx i)).congr_ae hae, fun a ↦ ((hFy a).add (hGy a)).congr_ae hae,
      fun ℓ ↦ ?_, fun r ↦ ?_⟩
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * (dxF i + dxG i) p) =
          (fun p ↦ ∑ i, σ₁ p.1 p.2 i ℓ * dxF i p) + (fun p ↦ ∑ i, σ₁ p.1 p.2 i ℓ * dxG i p) from
        funext fun p ↦ by simp [mul_add, Finset.sum_add_distrib]]
      exact (hmxF ℓ).add (hmxG ℓ)
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * (dyF a + dyG a) p) =
          (fun p ↦ Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyF a p) +
          (fun p ↦ Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyG a p) from
        funext fun p ↦ by simp [mul_add, Finset.sum_add_distrib]]
      exact (hmyF r).add (hmyG r)
  smul_mem' := by
    rintro c F ⟨dxF, dyF, hFx, hFy, hmxF, hmyF⟩
    have hae := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
      ((volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
        (Lp.coeFn_smul c F).symm)
    refine ⟨fun i ↦ c • dxF i, fun a ↦ c • dyF a,
      fun i ↦ ((hFx i).const_smul c).congr_ae hae, fun a ↦ ((hFy a).const_smul c).congr_ae hae,
      fun ℓ ↦ ?_, fun r ↦ ?_⟩
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * (c • dxF i) p) =
          c • (fun p ↦ ∑ i, σ₁ p.1 p.2 i ℓ * dxF i p) from funext fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring]
      exact (hmxF ℓ).const_smul c
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
          Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * (c • dyF a) p) =
          c • (fun p ↦ Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyF a p) from funext fun p ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring]
      exact (hmyF r).const_smul c

private lemma hdGradXFun_ae {d m d' m' : ℕ} {n : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)}
    {hZ : 0 < Z_V} (ℓ : Fin d')
    (F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ)
    {dxF : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hFx : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dxF i) (Pi.single i 1, 0)) :
    ((F.2.choose_spec.choose_spec.2.2.1 ℓ).toLp _ : _ → ℝ) =ᵐ[volume]
      fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dxF i p := by
  have huniq : ∀ᵐ p ∂volume, ∀ i : Fin d, F.2.choose i p = dxF i p :=
    ae_all_iff.mpr fun i ↦ by
      have h0 := (F.2.choose_spec.choose_spec.1 i).ae_eq (hFx i)
      simp only [Opens.coe_top, Measure.restrict_univ] at h0
      exact h0.mono fun _ h ↦ h
  filter_upwards [(volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
      (F.2.choose_spec.choose_spec.2.2.1 ℓ).coeFn_toLp, huniq] with p hp hdx
  rw [hp]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdx i]

private lemma hdGradYFun_ae {d m d' m' n : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)}
    {hZ : 0 < Z_V} (r : Fin m')
    (F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ)
    {dyF : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hFy : ∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dyF a) (0, Pi.single a 1)) :
    ((F.2.choose_spec.choose_spec.2.2.2 r).toLp _ : _ → ℝ) =ᵐ[volume]
      fun p ↦ Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dyF a p := by
  have huniq : ∀ᵐ p ∂volume, ∀ a : Fin m, F.2.choose_spec.choose a p = dyF a p :=
    ae_all_iff.mpr fun a ↦ by
      have h0 := (F.2.choose_spec.choose_spec.2.1 a).ae_eq (hFy a)
      simp only [Opens.coe_top, Measure.restrict_univ] at h0; exact h0.mono fun _ h ↦ h
  filter_upwards [(volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
      (F.2.choose_spec.choose_spec.2.2.2 r).coeFn_toLp, huniq] with p hp hdy
  rw [hp]; congr 1; exact Finset.sum_congr rfl fun a _ ↦ by rw [hdy a]

section SlowFastHelpers
variable {d m d' m' : ℕ} (n : ℕ) (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
  (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
  (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
  (Z_V : ℝ) (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2))
  (hZ : 0 < Z_V)

private noncomputable def hdGradX (ℓ : Fin d') :
    higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ]
      Lp ℝ 2 (higherDimGibbsMeasure V Z_V) where
  toFun F := (F.2.choose_spec.choose_spec.2.2.1 ℓ).toLp _
  map_add' F G := by
    have hFx := F.2.choose_spec.choose_spec.1; have hGx := G.2.choose_spec.choose_spec.1
    have hae : (F.1 : _ → ℝ) + (G.1 : _ → ℝ) =ᵐ[volume]
        ((F + G : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_add] using
        (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_add F.1 G.1).symm
    have hadd : ∀ i, HasWeakLineDerivOn volume ⊤
        ((F + G : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ)
        (F.2.choose i + G.2.choose i) (Pi.single i 1, 0) :=
      fun i ↦ ((hFx i).add (hGx i)).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdGradXFun_ae ℓ (F + G) hadd),
      Lp.coeFn_add ((F.2.choose_spec.choose_spec.2.2.1 ℓ).toLp _)
        ((G.2.choose_spec.choose_spec.2.2.1 ℓ).toLp _),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradXFun_ae ℓ F hFx),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradXFun_ae ℓ G hGx)]
      with p hpFG haddLp hpF hpG
    rw [hpFG, haddLp]; simp only [Pi.add_apply, hpF, hpG, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    have hFx := F.2.choose_spec.choose_spec.1
    have hae : c • (F.1 : _ → ℝ) =ᵐ[volume]
        ((c • F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_smul] using
        (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_smul c F.1).symm
    have hsm : ∀ i, HasWeakLineDerivOn volume ⊤
        ((c • F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ)
        (c • F.2.choose i) (Pi.single i 1, 0) :=
      fun i ↦ ((hFx i).const_smul c).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdGradXFun_ae ℓ (c • F) hsm),
      Lp.coeFn_smul c ((F.2.choose_spec.choose_spec.2.2.1 ℓ).toLp _),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradXFun_ae ℓ F hFx)]
      with p hpcF hsmLp hpF
    rw [RingHom.id_apply, hpcF, hsmLp]
    simp only [Pi.smul_apply, smul_eq_mul, hpF, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def hdGradY (r : Fin m') :
    higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ]
      Lp ℝ 2 (higherDimGibbsMeasure V Z_V) where
  toFun F := (F.2.choose_spec.choose_spec.2.2.2 r).toLp _
  map_add' F G := by
    have hFy := F.2.choose_spec.choose_spec.2.1; have hGy := G.2.choose_spec.choose_spec.2.1
    have hae : (F.1 : _ → ℝ) + (G.1 : _ → ℝ) =ᵐ[volume]
        ((F + G : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_add] using
        (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_add F.1 G.1).symm
    have hadd : ∀ a, HasWeakLineDerivOn volume ⊤
        ((F + G : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ)
        (F.2.choose_spec.choose a + G.2.choose_spec.choose a) (0, Pi.single a 1) :=
      fun a ↦ ((hFy a).add (hGy a)).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdGradYFun_ae r (F + G) hadd),
      Lp.coeFn_add ((F.2.choose_spec.choose_spec.2.2.2 r).toLp _)
        ((G.2.choose_spec.choose_spec.2.2.2 r).toLp _),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradYFun_ae r F hFy),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradYFun_ae r G hGy)]
      with p hpFG haddLp hpF hpG
    rw [hpFG, haddLp]; simp only [Pi.add_apply, hpF, hpG, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    have hFy := F.2.choose_spec.choose_spec.2.1
    have hae : c • (F.1 : _ → ℝ) =ᵐ[volume]
        ((c • F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_smul] using
        (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
          (Lp.coeFn_smul c F.1).symm
    have hsm : ∀ a, HasWeakLineDerivOn volume ⊤
        ((c • F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ).1 : _ → ℝ)
        (c • F.2.choose_spec.choose a) (0, Pi.single a 1) :=
      fun a ↦ ((hFy a).const_smul c).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdGradYFun_ae r (c • F) hsm),
      Lp.coeFn_smul c ((F.2.choose_spec.choose_spec.2.2.2 r).toLp _),
      (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hdGradYFun_ae r F hFy)]
      with p hpcF hsmLp hpF
    rw [RingHom.id_apply, hpcF, hsmLp, Pi.smul_apply, smul_eq_mul, hpF]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

private noncomputable def hdSlowFastBilin :
    higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ]
      higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F G ↦
      (∑ ℓ : Fin d', ⟪hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F,
        hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ G⟫_ℝ) +
      (∑ r : Fin m', ⟪hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F,
        hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r G⟫_ℝ))
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, ← Finset.mul_sum, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [map_smul, real_inner_smul_right, ← Finset.mul_sum, smul_eq_mul]; ring)

end SlowFastHelpers

private lemma hdSlowFast_complete_aux {d m d' m' : ℕ} {n : ℕ} (hn : 0 < n)
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2))
    (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η))
    (u : ℕ → higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      ‖(u j : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) -
          (u k : Lp ℝ 2 (higherDimGibbsMeasure V Z_V))‖ ^ 2 +
        hdSlowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ (u j - u k) (u j - u k) < ε) :
    ∃ u₀ : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ,
      Tendsto (fun k ↦ (u k : Lp ℝ 2 (higherDimGibbsMeasure V Z_V))) atTop
        (𝓝 (u₀ : Lp ℝ 2 (higherDimGibbsMeasure V Z_V))) ∧
      Tendsto (fun k ↦ hdSlowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ (u k - u₀) (u k - u₀))
        atTop (𝓝 0) := by
  let gxSeq : Fin d' → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V) :=
    fun ℓ k ↦ hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ (u k)
  let gySeq : Fin m' → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V) :=
    fun r k ↦ hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r (u k)
  have hbilin_sq : ∀ F : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ,
      hdSlowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ F F =
        (∑ ℓ : Fin d', ‖hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F‖ ^ 2) +
        (∑ r : Fin m', ‖hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F‖ ^ 2) := fun F ↦ by
    change (∑ ℓ : Fin d', ⟪_, _⟫_ℝ) + (∑ r : Fin m', ⟪_, _⟫_ℝ) = _
    simp_rw [real_inner_self_eq_norm_sq]
  have hcu : CauchySeq (fun k ↦ (u k : Lp ℝ 2 (higherDimGibbsMeasure V Z_V))) :=
    cauchySeq_of_norm_sq_lt fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun j hj k hk ↦ by
      have hlt := hN j hj k hk; rw [hbilin_sq] at hlt
      have hnn := add_nonneg
        (Finset.sum_nonneg fun (ℓ : Fin d') (_ : ℓ ∈ Finset.univ) ↦
          sq_nonneg ‖hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ (u j - u k)‖)
        (Finset.sum_nonneg fun (r : Fin m') (_ : r ∈ Finset.univ) ↦
          sq_nonneg ‖hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r (u j - u k)‖)
      linarith⟩
  have hcgx : ∀ ℓ : Fin d', CauchySeq (gxSeq ℓ) := fun ℓ ↦
    cauchySeq_of_norm_sq_lt fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun j hj k hk ↦ by
      have hlt := hN j hj k hk; rw [hbilin_sq] at hlt
      have hle : ‖gxSeq ℓ j - gxSeq ℓ k‖ ^ 2 ≤
          ∑ ℓ' : Fin d', ‖hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ' (u j - u k)‖ ^ 2 := by
        simpa [gxSeq, map_sub] using Finset.single_le_sum (f := fun ℓ' : Fin d' ↦
            ‖hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ' (u j - u k)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      have h1 := sq_nonneg ‖(u j : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) - (u k : Lp ℝ 2 _)‖
      have h2 := Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) ↦
        sq_nonneg ‖hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r (u j - u k)‖
      linarith⟩
  have hcgy : ∀ r : Fin m', CauchySeq (gySeq r) := fun r ↦
    cauchySeq_of_norm_sq_lt fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun j hj k hk ↦ by
      have hlt := hN j hj k hk; rw [hbilin_sq] at hlt
      have hle : ‖gySeq r j - gySeq r k‖ ^ 2 ≤
          ∑ r' : Fin m', ‖hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r' (u j - u k)‖ ^ 2 := by
        simpa [gySeq, map_sub] using Finset.single_le_sum (f := fun r' : Fin m' ↦
            ‖hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r' (u j - u k)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
      have h1 := sq_nonneg ‖(u j : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) - (u k : Lp ℝ 2 _)‖
      have h2 := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) ↦
        sq_nonneg ‖hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ (u j - u k)‖
      linarith⟩
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcu
  choose gx₀ hgx₀ using fun ℓ ↦ cauchySeq_tendsto_of_complete (hcgx ℓ)
  choose gy₀ hgy₀ using fun r ↦ cauchySeq_tendsto_of_complete (hcgy r)
  have hρ_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Z_V⁻¹ * Real.exp (-V p.1 p.2)) :=
    continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)
  have hρ_pos : ∀ p : (Fin d → ℝ) × (Fin m → ℝ), 0 < Z_V⁻¹ * Real.exp (-V p.1 p.2) :=
    fun p ↦ mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have hlimX := matrixWeighted_weakLineDeriv_limit hρ_cont hρ_pos
    (higherDimGibbsMeasure_def V Z_V)
    (A := fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2) hσ₁_cont hc₁
    (fun p ξ ↦ hell₁ p.1 p.2 ξ) (fun i ↦ (Pi.single i 1, 0))
    hf₀ (fun k i ↦ (u k).2.choose_spec.choose_spec.1 i) hgx₀
    (fun k ℓ ↦ hdGradXFun_ae ℓ (u k) (u k).2.choose_spec.choose_spec.1)
  have hell₂' : ∀ (p : (Fin d → ℝ) × (Fin m → ℝ)) (η : Fin m → ℝ),
      ((n : ℝ) * c₂) * ∑ a : Fin m, η a ^ 2 ≤
        dotProduct η (((Real.sqrt (n : ℝ) • σ₂ p.1 p.2) *
          (Real.sqrt (n : ℝ) • σ₂ p.1 p.2).transpose) *ᵥ η) := fun p η ↦ by
    have hmul : (Real.sqrt (n : ℝ) • σ₂ p.1 p.2) * (Real.sqrt (n : ℝ) • σ₂ p.1 p.2).transpose =
        (n : ℝ) • (σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) := by
      rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt (Nat.cast_nonneg n)]
    rw [hmul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hell₂ p.1 p.2 η) (Nat.cast_nonneg n)
  have hlimY := matrixWeighted_weakLineDeriv_limit hρ_cont hρ_pos
    (higherDimGibbsMeasure_def V Z_V)
    (A := fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.sqrt (n : ℝ) • σ₂ p.1 p.2)
    (fun a b' ↦ by
      have heq : (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (Real.sqrt (n : ℝ) • σ₂ p.1 p.2) a b') =
          fun p ↦ Real.sqrt (n : ℝ) * σ₂ p.1 p.2 a b' :=
        funext fun p ↦ by simp only [Matrix.smul_apply, smul_eq_mul]
      rw [heq]; exact continuous_const.mul (hσ₂_cont a b'))
    (mul_pos (Nat.cast_pos.mpr hn) hc₂) hell₂' (fun a ↦ (0, Pi.single a 1))
    hf₀ (fun k a ↦ (u k).2.choose_spec.choose_spec.2.1 a) hgy₀
    (fun k r ↦ by
      filter_upwards [hdGradYFun_ae r (u k) (u k).2.choose_spec.choose_spec.2.1] with p hp
      dsimp only [gySeq, hdGradY, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc])
  let dx₀ : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ :=
    fun i p ↦ (((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose)⁻¹) *ᵥ
      (σ₁ p.1 p.2 *ᵥ fun ℓ ↦ (gx₀ ℓ : _ → ℝ) p)) i
  let dy₀ : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ :=
    fun a p ↦ ((((Real.sqrt (n : ℝ) • σ₂ p.1 p.2) *
      (Real.sqrt (n : ℝ) • σ₂ p.1 p.2).transpose)⁻¹) *ᵥ
      ((Real.sqrt (n : ℝ) • σ₂ p.1 p.2) *ᵥ fun r ↦ (gy₀ r : _ → ℝ) p)) a
  have hgx_ae_mu : ∀ ℓ : Fin d', (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx₀ i p) =ᵐ[
      higherDimGibbsMeasure V Z_V] (gx₀ ℓ : _ → ℝ) := fun ℓ ↦
    (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hlimX.2 ℓ)
  have hgy_ae_mu : ∀ r : Fin m',
      (fun p ↦ Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dy₀ a p) =ᵐ[
        higherDimGibbsMeasure V Z_V] (gy₀ r : _ → ℝ) := fun r ↦ by
    filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hlimY.2 r)]
      with p hp
    rw [← hp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]; rfl
  let u₀ : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ :=
    ⟨f₀, ⟨dx₀, dy₀, hlimX.1, hlimY.1,
      fun ℓ ↦ (Lp.memLp (gx₀ ℓ)).ae_eq (hgx_ae_mu ℓ).symm,
      fun r ↦ (Lp.memLp (gy₀ r)).ae_eq (hgy_ae_mu r).symm⟩⟩
  refine ⟨u₀, hf₀, ?_⟩
  have hgx_u₀ : ∀ ℓ : Fin d', hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ u₀ = gx₀ ℓ := fun ℓ ↦
    Lp.ext <| (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradXFun_ae ℓ u₀ hlimX.1) |>.trans (hgx_ae_mu ℓ)
  have hgy_u₀ : ∀ r : Fin m', hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r u₀ = gy₀ r := fun r ↦
    Lp.ext <| (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradYFun_ae r u₀ hlimY.1) |>.trans (hgy_ae_mu r)
  have h1 := tendsto_finset_sum_zero_gen (Finset.univ : Finset (Fin d')) fun ℓ _ ↦ by
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hgx₀ ℓ)).pow 2)
  have h2 := tendsto_finset_sum_zero_gen (Finset.univ : Finset (Fin m')) fun r _ ↦ by
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hgy₀ r)).pow 2)
  have h12 := h1.add h2; rw [zero_add] at h12
  exact h12.congr fun k ↦ by rw [hbilin_sq]; simp [gxSeq, gySeq, map_sub, hgx_u₀, hgy_u₀]

/-- Weighted $(d+m)$-dimensional slow-fast Dirichlet form $(E_n, D(E_n))$ on
$L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$ associated with the block-diagonal diffusion matrix
$M_n = \mathrm{diag}(\sigma_1 \sigma_1^\top, n\,\sigma_2 \sigma_2^\top)$. -/
noncomputable def higherDimSlowFastDirichletForm {d m d' m' : ℕ} (n : ℕ) (hn : 0 < n)
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (Z_V : ℝ) (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2))
    (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)) :
    Variational.ClosedQuadraticForm (Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) where
  domain := higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ
  bilinear := hdSlowFastBilin n V σ₁ σ₂ Z_V hV_cont hZ
  symm F G := by
    change (∑ ℓ : Fin d', ⟪_, _⟫_ℝ) + (∑ r : Fin m', ⟪_, _⟫_ℝ) =
      (∑ ℓ : Fin d', ⟪_, _⟫_ℝ) + (∑ r : Fin m', ⟪_, _⟫_ℝ)
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
    · exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  nonneg F := by
    change 0 ≤ (∑ ℓ : Fin d', ⟪_, _⟫_ℝ) + (∑ r : Fin m', ⟪_, _⟫_ℝ)
    exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
      (Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
  complete := hdSlowFast_complete_aux hn hV_cont hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂

/-- Membership characterization for `(higherDimSlowFastDirichletForm ...).domain`. -/
theorem mem_higherDimSlowFastDirichletForm_domain_iff {d m d' m' : ℕ} {n : ℕ} {hn : 0 < n}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)}
    {hZ : 0 < Z_V}
    {hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j')}
    {hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b')}
    {c₁ c₂ : ℝ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)}
    (F : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) :
    F ∈ (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).domain ↔
      ∃ (dxF : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ)
        (dyF : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ),
        (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dxF i) (Pi.single i 1, 0)) ∧
        (∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dyF a) (0, Pi.single a 1)) ∧
        (∀ ℓ : Fin d', MemLp (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dxF i p) 2
          (higherDimGibbsMeasure V Z_V)) ∧
        (∀ r : Fin m', MemLp (fun p ↦ Real.sqrt (n : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dyF a p) 2
          (higherDimGibbsMeasure V Z_V)) := by
  rfl

/-- Explicit integral representation of the bilinear form of `higherDimSlowFastDirichletForm`. -/
theorem higherDimSlowFastDirichletForm_bilinear_eq {d m d' m' : ℕ} {n : ℕ} {hn : 0 < n}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)}
    {hZ : 0 < Z_V}
    {hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j')}
    {hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b')}
    {c₁ c₂ : ℝ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)}
    {F G : (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).domain}
    {dxF dxG : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    {dyF dyG : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hFx : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dxF i) (Pi.single i 1, 0))
    (hFy : ∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (F : _ → ℝ) (dyF a) (0, Pi.single a 1))
    (hGx : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (G : _ → ℝ) (dxG i) (Pi.single i 1, 0))
    (hGy : ∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (G : _ → ℝ) (dyG a) (0, Pi.single a 1)) :
    (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).bilinear F G =
      ∫ p : (Fin d → ℝ) × (Fin m → ℝ),
        (dotProduct (fun i ↦ dxF i p)
            ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) *ᵥ (fun i ↦ dxG i p)) +
          (n : ℝ) * dotProduct (fun a ↦ dyF a p)
            ((σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) *ᵥ (fun a ↦ dyG a p)))
        ∂(higherDimGibbsMeasure V Z_V) := by
  let μ := higherDimGibbsMeasure V Z_V
  let F' : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ := F
  let G' : higherDimSlowFastSubmodule n V σ₁ σ₂ Z_V hV_cont hZ := G
  change (∑ ℓ : Fin d', ⟪hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F',
      hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ G'⟫_ℝ) +
    (∑ r : Fin m', ⟪hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F',
      hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r G'⟫_ℝ) = _
  have hcomm : ∀ a b : Lp ℝ 2 μ, ⟪a, b⟫_ℝ = ∫ p, a p * b p ∂μ := fun a b ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hcomm]
  have hintX : ∀ ℓ : Fin d', Integrable (fun p ↦
      (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F' p) * (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ G' p)) μ :=
    fun _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
  have hintY : ∀ r : Fin m', Integrable (fun p ↦
      (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F' p) * (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r G' p)) μ :=
    fun _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
  rw [← integral_finsetSum _ (fun ℓ _ ↦ hintX ℓ), ← integral_finsetSum _ (fun r _ ↦ hintY r),
    ← integral_add (integrable_finsetSum _ fun ℓ _ ↦ hintX ℓ)
      (integrable_finsetSum _ fun r _ ↦ hintY r)]
  have hFx_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
      (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F' : _ → ℝ) p = ∑ i, σ₁ p.1 p.2 i ℓ * dxF i p :=
    ae_all_iff.mpr fun ℓ ↦ ((higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradXFun_ae ℓ F' hFx)).mono fun _ h ↦ h
  have hGx_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
      (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ G' : _ → ℝ) p = ∑ i, σ₁ p.1 p.2 i ℓ * dxG i p :=
    ae_all_iff.mpr fun ℓ ↦ ((higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradXFun_ae ℓ G' hGx)).mono fun _ h ↦ h
  have hFy_all : ∀ᵐ p ∂μ, ∀ r : Fin m',
      (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F' : _ → ℝ) p =
        Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyF a p :=
    ae_all_iff.mpr fun r ↦ ((higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradYFun_ae r F' hFy)).mono fun _ h ↦ h
  have hGy_all : ∀ᵐ p ∂μ, ∀ r : Fin m',
      (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r G' : _ → ℝ) p =
        Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyG a p :=
    ae_all_iff.mpr fun r ↦ ((higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdGradYFun_ae r G' hGy)).mono fun _ h ↦ h
  refine integral_congr_ae ?_
  filter_upwards [hFx_all, hGx_all, hFy_all, hGy_all] with p h1 h2 h3 h4
  congr 1
  · calc ∑ ℓ : Fin d', (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ F' : _ → ℝ) p *
            (hdGradX n V σ₁ σ₂ Z_V hV_cont hZ ℓ G' : _ → ℝ) p
        = ∑ ℓ : Fin d', (∑ i, σ₁ p.1 p.2 i ℓ * dxF i p) * (∑ j, σ₁ p.1 p.2 j ℓ * dxG j p) :=
            Finset.sum_congr rfl fun ℓ _ ↦ by rw [h1 ℓ, h2 ℓ]
      _ = dotProduct (fun i ↦ dxF i p)
            ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) *ᵥ (fun i ↦ dxG i p)) :=
            sum_mul_sigma_eq_dotProduct (σ₁ p.1 p.2) (fun i ↦ dxF i p) (fun i ↦ dxG i p)
  · have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc ∑ r : Fin m', (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r F' : _ → ℝ) p *
            (hdGradY n V σ₁ σ₂ Z_V hV_cont hZ r G' : _ → ℝ) p
        = (n : ℝ) * ∑ r : Fin m',
            (∑ a, σ₂ p.1 p.2 a r * dyF a p) * (∑ b, σ₂ p.1 p.2 b r * dyG b p) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [h3 r, h4 r]
            calc (Real.sqrt (n : ℝ) * ∑ a, σ₂ p.1 p.2 a r * dyF a p) *
                  (Real.sqrt (n : ℝ) * ∑ b, σ₂ p.1 p.2 b r * dyG b p)
                = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
                    ((∑ a, σ₂ p.1 p.2 a r * dyF a p) * (∑ b, σ₂ p.1 p.2 b r * dyG b p)) := by ring
              _ = (n : ℝ) * ((∑ a, σ₂ p.1 p.2 a r * dyF a p) *
                    (∑ b, σ₂ p.1 p.2 b r * dyG b p)) := by rw [hsq]
      _ = (n : ℝ) * dotProduct (fun a ↦ dyF a p)
            ((σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) *ᵥ (fun a ↦ dyG a p)) := by
            rw [sum_mul_sigma_eq_dotProduct (σ₂ p.1 p.2) (fun a ↦ dyF a p) (fun a ↦ dyG a p)]

/-- Every compactly supported smooth function on $\mathbb{R}^d \times \mathbb{R}^m$ belongs to
`(higherDimSlowFastDirichletForm ...).domain`. -/
theorem contDiff_hasCompactSupport_mem_higherDimSlowFastDirichletForm_domain {d m d' m' : ℕ}
    {n : ℕ} {hn : 0 < n} {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} {hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)}
    {hZ : 0 < Z_V}
    {hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j')}
    {hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b')}
    {c₁ c₂ : ℝ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)}
    {F : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)} {g : (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hg : F =ᵐ[higherDimGibbsMeasure V Z_V] g) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ∞ g) :
    F ∈ (higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V hV_cont hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).domain := by
  rw [mem_higherDimSlowFastDirichletForm_domain_iff]
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have : IsLocallyFiniteMeasure (higherDimGibbsMeasure V Z_V) := by
    rw [higherDimGibbsMeasure_def]
    exact isLocallyFiniteMeasure_withDensity_ofReal
      (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg))
  have hae : g =ᵐ[volume] (F : _ → ℝ) :=
    (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq hg.symm
  have hcont_d : ∀ v : (Fin d → ℝ) × (Fin m → ℝ), Continuous (fun p ↦ lineDeriv ℝ g p v) :=
    fun v ↦ by
      have heq : (fun p ↦ lineDeriv ℝ g p v) = fun p ↦ fderiv ℝ g p v :=
        funext fun p ↦ (hgd.differentiable (by simp) p).lineDeriv_eq_fderiv
      rw [heq]; exact (hgd.continuous_fderiv (by simp)).clm_apply continuous_const
  refine ⟨fun i p ↦ lineDeriv ℝ g p (Pi.single i 1, 0),
    fun a p ↦ lineDeriv ℝ g p (0, Pi.single a 1),
    fun i ↦ (hasWeakLineDerivOn_of_contDiff_gen hgd _).congr_ae (ae_restrict_of_ae hae),
    fun a ↦ (hasWeakLineDerivOn_of_contDiff_gen hgd _).congr_ae (ae_restrict_of_ae hae),
    fun ℓ ↦ memLp_finsetSum Finset.univ fun i _ ↦
      ((hσ₁_cont i ℓ).mul (hcont_d _)).memLp_of_hasCompactSupport
        ((hasCompactSupport_lineDeriv_gen hgc _).mul_left),
    fun r ↦ ?_⟩
  change MemLp (Real.sqrt (n : ℝ) • fun p ↦ ∑ a : Fin m,
      σ₂ p.1 p.2 a r * lineDeriv ℝ g p (0, Pi.single a 1)) 2 _
  exact (memLp_finsetSum Finset.univ fun a _ ↦
    ((hσ₂_cont a r).mul (hcont_d _)).memLp_of_hasCompactSupport
      ((hasCompactSupport_lineDeriv_gen hgc _).mul_left)).const_smul _

/-- The domain of `higherDimSlowFastDirichletForm` is dense in
$L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$. -/
theorem dense_higherDimSlowFastDirichletForm_domain {d m d' m' : ℕ} {n : ℕ} {hn : 0 < n}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) {hZ : 0 < Z_V}
    {hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j')}
    {hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b')}
    {c₁ c₂ : ℝ} {hc₁ : 0 < c₁} {hc₂ : 0 < c₂}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)} :
    Dense ((higherDimSlowFastDirichletForm n hn V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).domain : Set (Lp ℝ 2 (higherDimGibbsMeasure V Z_V))) := by
  have := isFiniteMeasure_higherDimGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top).mono ?_
  rintro F ⟨g, hg, hgc, hgd⟩
  exact contDiff_hasCompactSupport_mem_higherDimSlowFastDirichletForm_domain hg hgc hgd

/-! ### Section 4.4.7: Higher-Dimensional Effective Dirichlet Form `(E, D(E))` -/

private noncomputable def higherDimEffectiveSubmodule {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) (hZ : 0 < Z_V) :
    Submodule ℝ (Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) where
  carrier := {f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V) |
    ∃ df : Fin d → (Fin d → ℝ) → ℝ,
      (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (f : _ → ℝ) (df i) (Pi.single i 1)) ∧
      (∀ ℓ : Fin d, MemLp (fun x ↦ ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * df i x) 2
        (higherDimMarginalGibbsMeasure V Z_V))}
  zero_mem' :=
    ⟨fun _ ↦ 0, fun _ ↦ hasWeakLineDerivOn_zero.congr_ae (ae_restrict_of_ae
      ((volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
        (Lp.coeFn_zero ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)).symm)), fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨df, hfw, hfm⟩ ⟨dg, hgw, hgm⟩
    have hae := ae_restrict_of_ae (s := ((⊤ : Opens (Fin d → ℝ)) : Set _))
      ((volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
        (Lp.coeFn_add f g).symm)
    refine ⟨fun i ↦ df i + dg i, fun i ↦ ((hfw i).add (hgw i)).congr_ae hae, fun ℓ ↦ ?_⟩
    rw [show (fun x : Fin d → ℝ ↦
        ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * (df i + dg i) x) =
        (fun x ↦ ∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * df i x) +
        (fun x ↦ ∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * dg i x) from
      funext fun x ↦ by simp [mul_add, Finset.sum_add_distrib]]
    exact (hfm ℓ).add (hgm ℓ)
  smul_mem' := by
    rintro c f ⟨df, hfw, hfm⟩
    have hae := ae_restrict_of_ae (s := ((⊤ : Opens (Fin d → ℝ)) : Set _))
      ((volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
        (Lp.coeFn_smul c f).symm)
    refine ⟨fun i ↦ c • df i, fun i ↦ ((hfw i).const_smul c).congr_ae hae, fun ℓ ↦ ?_⟩
    rw [show (fun x : Fin d → ℝ ↦
        ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * (c • df i) x) =
        c • (fun x ↦ ∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * df i x) from funext fun x ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring]
    exact (hfm ℓ).const_smul c

private lemma hdEffGradFun_ae {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} {hV : IsHigherDimConfining V} {hZ : 0 < Z_V} (ℓ : Fin d)
    (f : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ) {df : Fin d → (Fin d → ℝ) → ℝ}
    (hf : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (f : _ → ℝ) (df i) (Pi.single i 1)) :
    ((f.2.choose_spec.2 ℓ).toLp _ : _ → ℝ) =ᵐ[volume]
      fun x ↦ ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * df i x := by
  have huniq : ∀ᵐ x ∂volume, ∀ i : Fin d, f.2.choose i x = df i x :=
    ae_all_iff.mpr fun i ↦ by
      have h0 := (f.2.choose_spec.1 i).ae_eq (hf i)
      simp only [Opens.coe_top, Measure.restrict_univ] at h0
      exact h0.mono fun _ h ↦ h
  filter_upwards [(volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
      (f.2.choose_spec.2 ℓ).coeFn_toLp, huniq] with x hx hdx
  rw [hx]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hdx i]

private noncomputable def hdEffGrad {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) (hZ : 0 < Z_V) (ℓ : Fin d) :
    higherDimEffectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ]
      Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V) where
  toFun f := (f.2.choose_spec.2 ℓ).toLp _
  map_add' f g := by
    have hfw := f.2.choose_spec.1; have hgw := g.2.choose_spec.1
    have hae : (f.1 : _ → ℝ) + (g.1 : _ → ℝ) =ᵐ[volume]
        ((f + g : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_add] using
        (volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
          (Lp.coeFn_add f.1 g.1).symm
    have hadd : ∀ i, HasWeakLineDerivOn volume ⊤
        ((f + g : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ).1 : _ → ℝ)
        (f.2.choose i + g.2.choose i) (Pi.single i 1) :=
      fun i ↦ ((hfw i).add (hgw i)).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdEffGradFun_ae ℓ (f + g) hadd),
      Lp.coeFn_add ((f.2.choose_spec.2 ℓ).toLp _) ((g.2.choose_spec.2 ℓ).toLp _),
      (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdEffGradFun_ae ℓ f hfw),
      (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdEffGradFun_ae ℓ g hgw)] with x hxfg haddLp hxf hxg
    rw [hxfg, haddLp]; simp only [Pi.add_apply, hxf, hxg, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    have hfw := f.2.choose_spec.1
    have hae : c • (f.1 : _ → ℝ) =ᵐ[volume]
        ((c • f : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ).1 : _ → ℝ) := by
      simpa only [Submodule.coe_smul] using
        (volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq
          (Lp.coeFn_smul c f.1).symm
    have hsm : ∀ i, HasWeakLineDerivOn volume ⊤
        ((c • f : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ).1 : _ → ℝ)
        (c • f.2.choose i) (Pi.single i 1) :=
      fun i ↦ ((hfw i).const_smul c).congr_ae (ae_restrict_of_ae hae)
    apply Lp.ext
    filter_upwards [(higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdEffGradFun_ae ℓ (c • f) hsm),
      Lp.coeFn_smul c ((f.2.choose_spec.2 ℓ).toLp _),
      (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
        (hdEffGradFun_ae ℓ f hfw)] with x hxcf hsmLp hxf
    rw [RingHom.id_apply, hxcf, hsmLp]
    simp only [Pi.smul_apply, smul_eq_mul, hxf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def hdEffBilin {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) (hZ : 0 < Z_V) :
    higherDimEffectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ]
      higherDimEffectiveSubmodule V σ₁ Z_V hV hZ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g ↦
      ∑ ℓ : Fin d, ⟪hdEffGrad V σ₁ Z_V hV hZ ℓ f, hdEffGrad V σ₁ Z_V hV hZ ℓ g⟫_ℝ)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, ← Finset.mul_sum, smul_eq_mul])
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_right, ← Finset.mul_sum, smul_eq_mul])

private lemma hdEff_complete_aux {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hZ_cont : Continuous (avgPartitionZ V))
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (u : ℕ → higherDimEffectiveSubmodule V σ₁ Z_V hV hZ)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N,
      ‖(u j : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) -
          (u k : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))‖ ^ 2 +
        hdEffBilin V σ₁ Z_V hV hZ (u j - u k) (u j - u k) < ε) :
    ∃ u₀ : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ,
      Tendsto (fun k ↦ (u k : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))) atTop
        (𝓝 (u₀ : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))) ∧
      Tendsto (fun k ↦ hdEffBilin V σ₁ Z_V hV hZ (u k - u₀) (u k - u₀)) atTop (𝓝 0) := by
  let gSeq : Fin d → ℕ → Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V) :=
    fun ℓ k ↦ hdEffGrad V σ₁ Z_V hV hZ ℓ (u k)
  have hbilin_sq : ∀ f : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ,
      hdEffBilin V σ₁ Z_V hV hZ f f =
        ∑ ℓ : Fin d, ‖hdEffGrad V σ₁ Z_V hV hZ ℓ f‖ ^ 2 := fun f ↦ by
    change ∑ ℓ : Fin d, ⟪_, _⟫_ℝ = _; simp_rw [real_inner_self_eq_norm_sq]
  have hcu : CauchySeq (fun k ↦ (u k : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))) :=
    cauchySeq_of_norm_sq_lt fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun j hj k hk ↦ by
      have hlt := hN j hj k hk; rw [hbilin_sq] at hlt
      have hnn := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) ↦
        sq_nonneg ‖hdEffGrad V σ₁ Z_V hV hZ ℓ (u j - u k)‖
      linarith⟩
  have hcg : ∀ ℓ : Fin d, CauchySeq (gSeq ℓ) := fun ℓ ↦
    cauchySeq_of_norm_sq_lt fun ε hε ↦ let ⟨N, hN⟩ := hcauchy ε hε; ⟨N, fun j hj k hk ↦ by
      have hlt := hN j hj k hk; rw [hbilin_sq] at hlt
      have hle : ‖gSeq ℓ j - gSeq ℓ k‖ ^ 2 ≤
          ∑ ℓ' : Fin d, ‖hdEffGrad V σ₁ Z_V hV hZ ℓ' (u j - u k)‖ ^ 2 := by
        simpa [gSeq, map_sub] using Finset.single_le_sum (f := fun ℓ' : Fin d ↦
            ‖hdEffGrad V σ₁ Z_V hV hZ ℓ' (u j - u k)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      have hnn := sq_nonneg ‖(u j).1 - (u k).1‖; linarith⟩
  obtain ⟨f₀, hf₀⟩ := cauchySeq_tendsto_of_complete hcu
  choose g₀ hg₀ using fun ℓ ↦ cauchySeq_tendsto_of_complete (hcg ℓ)
  have hell_eff : ∀ (x ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((effectiveSqrtMatrix V σ₁ x *
        (effectiveSqrtMatrix V σ₁ x).transpose) *ᵥ ξ) := fun x ξ ↦ by
    rw [effectiveSqrtMatrix_mul_transpose_self]
    exact effectiveDiffMatrix_uniformElliptic hV.avgPartitionZ_pos
      ((isHigherDimConfining_iff V).mp hV).2.2 hσ₁_int hell₁ x ξ
  have hlim := matrixWeighted_weakLineDeriv_limit (continuous_const.mul hZ_cont)
    (fun x ↦ mul_pos (inv_pos.mpr hZ) (hV.avgPartitionZ_pos x))
    (higherDimMarginalGibbsMeasure_def V Z_V)
    (A := effectiveSqrtMatrix V σ₁) (continuous_effectiveSqrtMatrix hMeff_cont) hc₁ hell_eff
    (fun i ↦ Pi.single i 1) hf₀ (fun k i ↦ (u k).2.choose_spec.1 i) hg₀
    (fun k ℓ ↦ hdEffGradFun_ae ℓ (u k) (u k).2.choose_spec.1)
  let df₀ : Fin d → (Fin d → ℝ) → ℝ := fun i x ↦
    (((effectiveSqrtMatrix V σ₁ x * (effectiveSqrtMatrix V σ₁ x).transpose)⁻¹) *ᵥ
      (effectiveSqrtMatrix V σ₁ x *ᵥ fun ℓ ↦ (g₀ ℓ : _ → ℝ) x)) i
  have hg_ae_mu : ∀ ℓ : Fin d,
      (fun x ↦ ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * df₀ i x) =ᵐ[
        higherDimMarginalGibbsMeasure V Z_V] (g₀ ℓ : _ → ℝ) := fun ℓ ↦
    (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq (hlim.2 ℓ)
  let u₀ : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ :=
    ⟨f₀, ⟨df₀, hlim.1, fun ℓ ↦ (Lp.memLp (g₀ ℓ)).ae_eq (hg_ae_mu ℓ).symm⟩⟩
  refine ⟨u₀, hf₀, ?_⟩
  have hg_u₀ : ∀ ℓ : Fin d, hdEffGrad V σ₁ Z_V hV hZ ℓ u₀ = g₀ ℓ := fun ℓ ↦
    Lp.ext <| (higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdEffGradFun_ae ℓ u₀ hlim.1) |>.trans (hg_ae_mu ℓ)
  have h1 := tendsto_finset_sum_zero_gen (Finset.univ : Finset (Fin d)) fun ℓ _ ↦ by
    simpa [zero_pow (two_ne_zero (α := ℕ))] using
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hg₀ ℓ)).pow 2)
  exact h1.congr fun k ↦ by rw [hbilin_sq]; simp [gSeq, map_sub, hg_u₀]

/-- Weighted $d$-dimensional effective Dirichlet form $(E, D(E))$ on $L^2(\mathbb{R}^d, \mu_\infty)$
with Bochner effective diffusion tensor $\bar{M}_1(\mathbf{x}) =
\bar{\sigma}_1(\mathbf{x})\bar{\sigma}_1(\mathbf{x})^\top$. -/
noncomputable def higherDimEffectiveDirichletForm {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hZ_cont : Continuous (avgPartitionZ V))
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) :
    Variational.ClosedQuadraticForm (Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) where
  domain := higherDimEffectiveSubmodule V σ₁ Z_V hV hZ
  bilinear := hdEffBilin V σ₁ Z_V hV hZ
  symm f g := by
    change ∑ ℓ : Fin d, ⟪_, _⟫_ℝ = ∑ ℓ : Fin d, ⟪_, _⟫_ℝ
    exact Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _
  nonneg f := by
    change 0 ≤ ∑ ℓ : Fin d, ⟪_, _⟫_ℝ
    exact Finset.sum_nonneg fun _ _ ↦ real_inner_self_nonneg
  complete := hdEff_complete_aux hV hZ hZ_cont hMeff_cont hσ₁_int hc₁ hell₁

/-- Membership characterization for `(higherDimEffectiveDirichletForm ...).domain`. -/
theorem mem_higherDimEffectiveDirichletForm_domain_iff {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} {hV : IsHigherDimConfining V} {hZ : 0 < Z_V}
    {hZ_cont : Continuous (avgPartitionZ V)}
    {hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j)}
    {hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume}
    {c₁ : ℝ} {hc₁ : 0 < c₁}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :
    f ∈ (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).domain ↔
      ∃ df : Fin d → (Fin d → ℝ) → ℝ,
        (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (f : _ → ℝ) (df i) (Pi.single i 1)) ∧
        (∀ ℓ : Fin d, MemLp (fun x ↦ ∑ i : Fin d, effectiveSqrtMatrix V σ₁ x i ℓ * df i x) 2
          (higherDimMarginalGibbsMeasure V Z_V)) := by
  rfl

/-- Explicit integral representation of the bilinear form of `higherDimEffectiveDirichletForm`. -/
theorem higherDimEffectiveDirichletForm_bilinear_eq {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} {hV : IsHigherDimConfining V} {hZ : 0 < Z_V}
    {hZ_cont : Continuous (avgPartitionZ V)}
    {hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j)}
    {hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume}
    {c₁ : ℝ} {hc₁ : 0 < c₁}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {f g : (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).domain}
    {df dg : Fin d → (Fin d → ℝ) → ℝ}
    (hf : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (f : _ → ℝ) (df i) (Pi.single i 1))
    (hg : ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (g : _ → ℝ) (dg i) (Pi.single i 1)) :
    (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).bilinear f g =
      ∫ x : Fin d → ℝ,
        dotProduct (fun i ↦ df i x) (effectiveDiffMatrix V σ₁ x *ᵥ (fun i ↦ dg i x))
        ∂(higherDimMarginalGibbsMeasure V Z_V) := by
  let μ := higherDimMarginalGibbsMeasure V Z_V
  let f' : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ := f
  let g' : higherDimEffectiveSubmodule V σ₁ Z_V hV hZ := g
  change ∑ ℓ : Fin d, ⟪hdEffGrad V σ₁ Z_V hV hZ ℓ f', hdEffGrad V σ₁ Z_V hV hZ ℓ g'⟫_ℝ = _
  have hcomm : ∀ a b : Lp ℝ 2 μ, ⟪a, b⟫_ℝ = ∫ x, a x * b x ∂μ := fun a b ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hcomm]
  rw [← integral_finsetSum _ fun ℓ _ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)]
  have hf_all : ∀ᵐ x ∂μ, ∀ ℓ : Fin d,
      (hdEffGrad V σ₁ Z_V hV hZ ℓ f' : _ → ℝ) x = ∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * df i x :=
    ae_all_iff.mpr fun ℓ ↦ ((higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdEffGradFun_ae ℓ f' hf)).mono fun _ h ↦ h
  have hg_all : ∀ᵐ x ∂μ, ∀ ℓ : Fin d,
      (hdEffGrad V σ₁ Z_V hV hZ ℓ g' : _ → ℝ) x = ∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * dg i x :=
    ae_all_iff.mpr fun ℓ ↦ ((higherDimMarginalGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq
      (hdEffGradFun_ae ℓ g' hg)).mono fun _ h ↦ h
  refine integral_congr_ae ?_
  filter_upwards [hf_all, hg_all] with x h1 h2
  calc ∑ ℓ : Fin d, (hdEffGrad V σ₁ Z_V hV hZ ℓ f' : _ → ℝ) x *
          (hdEffGrad V σ₁ Z_V hV hZ ℓ g' : _ → ℝ) x
      = ∑ ℓ : Fin d, (∑ i, effectiveSqrtMatrix V σ₁ x i ℓ * df i x) *
          (∑ j, effectiveSqrtMatrix V σ₁ x j ℓ * dg j x) :=
          Finset.sum_congr rfl fun ℓ _ ↦ by rw [h1 ℓ, h2 ℓ]
    _ = dotProduct (fun i ↦ df i x) ((effectiveSqrtMatrix V σ₁ x *
          (effectiveSqrtMatrix V σ₁ x).transpose) *ᵥ (fun i ↦ dg i x)) :=
          sum_mul_sigma_eq_dotProduct (effectiveSqrtMatrix V σ₁ x) (fun i ↦ df i x) (fun i ↦ dg i x)
    _ = dotProduct (fun i ↦ df i x) (effectiveDiffMatrix V σ₁ x *ᵥ (fun i ↦ dg i x)) := by
          rw [effectiveSqrtMatrix_mul_transpose_self]

/-- Every compactly supported smooth function on $\mathbb{R}^d$ belongs to
`(higherDimEffectiveDirichletForm ...).domain`. -/
theorem contDiff_hasCompactSupport_mem_higherDimEffectiveDirichletForm_domain {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} {hV : IsHigherDimConfining V} {hZ : 0 < Z_V}
    {hZ_cont : Continuous (avgPartitionZ V)}
    {hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j)}
    {hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume}
    {c₁ : ℝ} {hc₁ : 0 < c₁}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)}
    {f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)} {g : (Fin d → ℝ) → ℝ}
    (hg : f =ᵐ[higherDimMarginalGibbsMeasure V Z_V] g) (hgc : HasCompactSupport g)
    (hgd : ContDiff ℝ ∞ g) :
    f ∈ (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).domain := by
  rw [mem_higherDimEffectiveDirichletForm_domain_iff]
  have : IsLocallyFiniteMeasure (higherDimMarginalGibbsMeasure V Z_V) := by
    rw [higherDimMarginalGibbsMeasure_def]
    exact isLocallyFiniteMeasure_withDensity_ofReal (continuous_const.mul hZ_cont)
  have hae : g =ᵐ[volume] (f : _ → ℝ) :=
    (volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq hg.symm
  have hcont_d : ∀ i : Fin d, Continuous (fun x ↦ lineDeriv ℝ g x (Pi.single i 1)) := fun i ↦ by
    have heq : (fun x ↦ lineDeriv ℝ g x (Pi.single i 1)) = fun x ↦ fderiv ℝ g x (Pi.single i 1) :=
      funext fun x ↦ (hgd.differentiable (by simp) x).lineDeriv_eq_fderiv
    rw [heq]; exact (hgd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsqrt_cont := continuous_effectiveSqrtMatrix hMeff_cont
  exact ⟨fun i x ↦ lineDeriv ℝ g x (Pi.single i 1),
    fun i ↦ (hasWeakLineDerivOn_of_contDiff_gen hgd _).congr_ae (ae_restrict_of_ae hae),
    fun ℓ ↦ memLp_finsetSum Finset.univ fun i _ ↦
      ((hsqrt_cont i ℓ).mul (hcont_d i)).memLp_of_hasCompactSupport
        ((hasCompactSupport_lineDeriv_gen hgc _).mul_left)⟩

/-- The domain of `higherDimEffectiveDirichletForm` is dense in
$L^2(\mathbb{R}^d, \mu_\infty)$. -/
theorem dense_higherDimEffectiveDirichletForm_domain {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) {hZ : 0 < Z_V}
    {hZ_cont : Continuous (avgPartitionZ V)}
    {hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j)}
    {hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume}
    {c₁ : ℝ} {hc₁ : 0 < c₁}
    {hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)} :
    Dense ((higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).domain : Set (Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))) := by
  have := isFiniteMeasure_higherDimMarginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  refine (MeasureTheory.Lp.dense_hasCompactSupport_contDiff (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top).mono ?_
  rintro f ⟨g, hg, hgc, hgd⟩
  exact contDiff_hasCompactSupport_mem_higherDimEffectiveDirichletForm_domain hg hgc hgd

end Papers.arxiv_2511_03347
end
