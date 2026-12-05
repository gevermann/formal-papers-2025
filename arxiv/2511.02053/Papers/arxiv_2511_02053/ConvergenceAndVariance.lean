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

public import Papers.arxiv_2511_02053.NoisySampleBounds
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Spectral Approximation Error, Convergence Rate, and Posterior Variance Bound

Formalizes the spectral fractional powers $B^\gamma$ and approximation error
`\eqref{eq: approx error}`, Theorem 6 (`\label{convergence}`, lines 893–901 and 1773–1795), and
Theorem B.5 (`\label{marginalpos}`, lines 902–903 and 1799–1828) of Jinchao Feng, Charles Kulick,
and Sui Tang, *Data-driven Learning of Interaction Laws in Multispecies Particle Systems with
Gaussian Processes: Convergence Theory and Applications* (`arXiv:2511.02053v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2511_02053.popNormalOp_isCompactOperator`,
  `Papers.arxiv_2511_02053.popNormalOp_nonneg`,
  `Papers.arxiv_2511_02053.popNormalPow`,
  `Papers.arxiv_2511_02053.popNormalPow_def`,
  `Papers.arxiv_2511_02053.popNormalPow_eq_rpow`,
  `Papers.arxiv_2511_02053.exists_hilbertBasis_popNormalOp`,
  `Papers.arxiv_2511_02053.norm_sq_popRegularizedEstimator_sub_eq_tsum`,
  `Papers.arxiv_2511_02053.norm_popRegularizedEstimator_sub_le_of_rpow`:
  compactness, spectral eigenbasis decomposition, spectral fractional powers $B^\gamma$, and the
  Tikhonov approximation-error series and bound
  $\|\boldsymbol{\phi}_{\prod \mathcal{H}}^{\lambda,\infty} - \boldsymbol{\phi}\| \le
  \lambda^\gamma \|B^{-\gamma} \boldsymbol{\phi}\|$ (`\eqref{eq: approx error}`).
* `Papers.arxiv_2511_02053.balancedRegSchedule`,
  `Papers.arxiv_2511_02053.balancedRegSchedule_def`,
  `Papers.arxiv_2511_02053.balancedRegSchedule_pos`,
  `Papers.arxiv_2511_02053.balancedRegSchedule_le_one`,
  `Papers.arxiv_2511_02053.convergenceErrConst`,
  `Papers.arxiv_2511_02053.convergenceErrConst_def`,
  `Papers.arxiv_2511_02053.krr_convergence_rate`:
  Theorem 6, finite-sample RKHS-norm convergence rate
  $M^{-\gamma/(2\gamma+2)}$ under the balanced regularization schedule
  $\lambda = M^{-1/(2\gamma+2)}$ (with the corrected `1/d`-free constant).
* `Papers.arxiv_2511_02053.kernelCrossTargetRKHS`,
  `Papers.arxiv_2511_02053.kernelCrossTargetRKHS_def`,
  `Papers.arxiv_2511_02053.empSamplingOp_kernelCrossTargetRKHS`,
  `Papers.arxiv_2511_02053.gpPosteriorVar_abs_confidence_sharp`,
  `Papers.arxiv_2511_02053.gpPosteriorVar_abs_confidence`:
  Theorem B.5, worst-case $L^\infty([0, R])$ bound on marginal GP
  posterior variances.

## Source correspondence

* Appendix B (`\eqref{eq: approx error}`): `popNormalOp_isCompactOperator`, `popNormalOp_nonneg`,
  `popNormalPow`, `exists_hilbertBasis_popNormalOp`,
  `norm_sq_popRegularizedEstimator_sub_eq_tsum`, `norm_popRegularizedEstimator_sub_le_of_rpow`.
* Section 4.4 / Appendix B, Theorem 6: `balancedRegSchedule`,
  `convergenceErrConst`, `krr_convergence_rate`.
* Appendix B, Theorem B.5: `kernelCrossTargetRKHS`,
  `empSamplingOp_kernelCrossTargetRKHS`, `gpPosteriorVar_abs_confidence_sharp`,
  `gpPosteriorVar_abs_confidence`.

## Formalization Notes

* In `arXiv:2511.02053v1`, Theorem 6 (`\label{convergence}`, lines 897–898 and 1785–1792) both
  inserts a spurious factor `1/d` into the noise term of the prefactor and chooses the suboptimal
  regularization schedule $\lambda = M^{-1/(2\gamma+1)}$ (under which $(\sqrt{M}\lambda)^{-1} =
  M^{(1-2\gamma)/(2(2\gamma+1))} \ge 1$ fails to decay for $0 < \gamma \le 1/2$). The theorem
  `krr_convergence_rate` formalizes the repaired bound with balanced schedule
  $\lambda = M^{-1/(2\gamma+2)}$ and `d`-independent constant `convergenceErrConst`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_02053

/-! ### Spectral fractional power $B^\gamma$ and approximation error (`\eqref{eq: approx error}`) -/

section SpectralAndApproximationError

private lemma mem_spectrum_of_apply_eq_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} {v : E} (hv0 : v ≠ 0)
    {μ : ℝ} (hv : T v = μ • v) : μ ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  intro hu
  have hker : (algebraMap ℝ (E →L[ℝ] E) μ - T) v = 0 := by
    simp [Algebra.algebraMap_eq_smul_one, hv]
  have hinv : ((hu.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
      (algebraMap ℝ (E →L[ℝ] E) μ - T) = 1 := by
    change ((hu.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (hu.unit : E →L[ℝ] E) = 1
    exact_mod_cast inv_mul_cancel hu.unit
  have h0 : v = 0 := by
    calc v = (1 : E →L[ℝ] E) v := rfl
      _ = (((hu.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) *
            (algebraMap ℝ (E →L[ℝ] E) μ - T)) v := by rw [hinv]
      _ = ((hu.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
            ((algebraMap ℝ (E →L[ℝ] E) μ - T) v) := rfl
      _ = ((hu.unit⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) 0 := by rw [hker]
      _ = 0 := map_zero _
  exact hv0 h0

private lemma cfc_apply_of_apply_eq_smul_cont {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : ℝ → ℝ) {T : E →L[ℝ] E}
    (hT : IsSelfAdjoint T) {v : E} {μ : ℝ} (hv : T v = μ • v)
    (hf : ContinuousOn f (spectrum ℝ T)) :
    cfc f T v = f μ • v := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hμ : μ ∈ spectrum ℝ T := mem_spectrum_of_apply_eq_smul hv0 hv
  have : CompactSpace (spectrum ℝ T) :=
    isCompact_iff_compactSpace.1 (ContinuousFunctionalCalculus.isCompact_spectrum T)
  let x₀ : spectrum ℝ T := ⟨μ, hμ⟩
  have hhom : ∀ g : C(spectrum ℝ T, ℝ), cfcHom hT g v = g x₀ • v := by
    intro g
    refine ContinuousMap.induction_on_of_compact
      (s := spectrum ℝ T) (p := fun g : C(spectrum ℝ T, ℝ) ↦ cfcHom hT g v = g x₀ • v)
      ?_ ?_ ?_ ?_ ?_ ?_ g
    · intro r
      have hr : ContinuousMap.const (spectrum ℝ T) r = algebraMap ℝ C(spectrum ℝ T, ℝ) r := rfl
      rw [hr, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self]
      rfl
    · rw [cfcHom_id hT]; exact hv
    · have hstar : star (ContinuousMap.restrict (spectrum ℝ T) (ContinuousMap.id ℝ)) =
          ContinuousMap.restrict (spectrum ℝ T) (ContinuousMap.id ℝ) := by ext; simp
      rw [hstar, cfcHom_id hT]; exact hv
    · intro g₁ g₂ ih₁ ih₂
      rw [map_add, add_apply, ih₁, ih₂, ContinuousMap.add_apply, add_smul]
    · intro g₁ g₂ ih₁ ih₂
      rw [map_mul]
      change cfcHom hT g₁ (cfcHom hT g₂ v) = (g₁ * g₂) x₀ • v
      rw [ih₂, map_smul, ih₁, ContinuousMap.mul_apply, smul_smul, mul_comm (g₁ x₀) (g₂ x₀)]
    · intro g hfreq
      have hcontL : Continuous (fun q : C(spectrum ℝ T, ℝ) ↦ cfcHom hT q v) :=
        (ContinuousLinearMap.apply ℝ E v).continuous.comp (cfcHom_continuous hT)
      have hev : Continuous (fun q : C(spectrum ℝ T, ℝ) ↦ q x₀) :=
        Metric.continuous_iff.2 fun q₀ ε hε ↦ ⟨ε, hε, fun q hq ↦ by
          rw [dist_eq_norm] at hq
          rw [Real.dist_eq]
          have hle := ContinuousMap.norm_coe_le_norm (q - q₀) x₀
          rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at hle
          exact hle.trans_lt hq⟩
      have hcontR : Continuous (fun q : C(spectrum ℝ T, ℝ) ↦ q x₀ • v) :=
        hev.smul continuous_const
      change g ∈ {q : C(spectrum ℝ T, ℝ) | cfcHom hT q v = q x₀ • v}
      rw [← (isClosed_eq hcontL hcontR).closure_eq, mem_closure_iff_frequently]
      exact hfreq
  rw [cfc_apply f T hT hf]
  exact hhom ⟨_, hf.domRestrict⟩

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Compactness of the population normal operator $B = A^* A$ on $\prod_{p,q} \mathcal{H}_{K^{pq}}$,
derived directly from trace-class membership `popNormalOp_nuclearENorm_lt_top`. -/
theorem popNormalOp_isCompactOperator (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    IsCompactOperator (popNormalOp hR hker_cont hκ hsupp) :=
  ContinuousLinearMap.isCompactOperator_of_nuclearENorm_ne_top
    (popNormalOp_nuclearENorm_lt_top hR hker_cont hκ hsupp).ne

/-- Nonnegativity $0 \le B$ in the `StarOrderedRing` operator order. -/
theorem popNormalOp_nonneg (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R) :
    0 ≤ popNormalOp hR hker_cont hκ hsupp :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (popNormalOp_isPositive hR hker_cont hκ hsupp)

/-- Spectral fractional power $B^\gamma := \mathrm{cfc}(t \mapsto t^\gamma, B)$ of the positive
self-adjoint population normal operator $B$ (`main_file.tex:894, 1781`). -/
noncomputable def popNormalPow (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (γ : ℝ) : ProdRKHS H →L[ℝ] ProdRKHS H :=
  cfc (fun t : ℝ ↦ t ^ γ) (popNormalOp hR hker_cont hκ hsupp)

/-- Unfolding equation for `popNormalPow`. -/
theorem popNormalPow_def (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (γ : ℝ) :
    popNormalPow hR hker_cont hκ hsupp γ =
      cfc (fun t : ℝ ↦ t ^ γ) (popNormalOp hR hker_cont hκ hsupp) := by
  unfold popNormalPow; rfl

/-- Identification of `popNormalPow` with `CFC.rpow` ($B^\gamma$). -/
theorem popNormalPow_eq_rpow (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    (γ : ℝ) :
    popNormalPow hR hker_cont hκ hsupp γ =
      (popNormalOp hR hker_cont hκ hsupp) ^ γ := by
  rw [popNormalPow_def, ← CFC.rpow_eq_cfc_real (popNormalOp_nonneg hR hker_cont hκ hsupp)]

/-- Spectral Hilbert-basis decomposition (`main_file.tex:1774–1775`): under coercivity and
support separation (`eq_of_popNormalOp_eq_of_coercive`), $B$ has an orthonormal Hilbert eigenbasis
$\{e_n\}$ with strictly positive eigenvalues $\lambda_n > 0$ such that
$B e_n = \lambda_n e_n$ and $B^\gamma e_n = \lambda_n^\gamma e_n$ for all $\gamma \ge 0$. -/
theorem exists_hilbertBasis_popNormalOp (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H ρ c)
    (hsep : ∀ (pq : SpeciesPair) (f g : H pq),
      (∀ (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) R),
        r ∈ (weightedPairDistMeasure ρ pq).support → f ⟨r, hr⟩ = g ⟨r, hr⟩) → f = g) :
    ∃ (s : Set (ProdRKHS H)) (b : HilbertBasis s ℝ (ProdRKHS H)) (nu : s → ℝ),
      ⇑b = ((↑) : s → ProdRKHS H) ∧
      (∀ i : s, 0 < nu i) ∧
      (∀ i : s, popNormalOp hR hker_cont hκ hsupp (b i) = nu i • b i) ∧
      (∀ (γ : ℝ), 0 ≤ γ → ∀ i : s,
        popNormalPow hR hker_cont hκ hsupp γ (b i) = nu i ^ γ • b i) := by
  set B := popNormalOp hR hker_cont hκ hsupp
  have hB_ker : LinearMap.ker (B : ProdRKHS H →ₗ[ℝ] ProdRKHS H) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro φ hφ
    have hB0 : B φ = B 0 := by
      have h0 : (B : ProdRKHS H →ₗ[ℝ] ProdRKHS H) φ = 0 := LinearMap.mem_ker.1 hφ
      rw [show B φ = (B : ProdRKHS H →ₗ[ℝ] ProdRKHS H) φ from rfl, h0, map_zero]
    exact eq_of_popNormalOp_eq_of_coercive hR hker_cont hκ hsupp hc hsep hB0
  have hB_sym : (B : ProdRKHS H →ₗ[ℝ] ProdRKHS H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (popNormalOp_isSymmetric hR hker_cont hκ hsupp)
  obtain ⟨s, b, nu, hb_coe, hnu_ne, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector_ne_zero
      (popNormalOp_isCompactOperator hR hker_cont hκ hsupp) hB_sym hB_ker
  have hBe (i : s) : B (b i) = nu i • b i := by rw [hb_coe]; exact (hev i).apply_eq_smul
  have hnu_pos (i : s) : 0 < nu i := by
    have hnn : 0 ≤ nu i := by
      have h1 : 0 ≤ ⟪B (b i), b i⟫_ℝ :=
        (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left (b i)
      rw [hBe i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
        b.orthonormal.1 i, one_pow, mul_one] at h1
      exact h1
    exact lt_of_le_of_ne hnn (hnu_ne i).symm
  refine ⟨s, b, nu, hb_coe, hnu_pos, hBe, fun γ hγ i ↦ ?_⟩
  rw [popNormalPow_def]
  exact cfc_apply_of_apply_eq_smul_cont (fun t : ℝ ↦ t ^ γ)
    (popNormalOp_isSymmetric hR hker_cont hκ hsupp) (hBe i)
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hγ)

private lemma diagPenaltyOp_const {H : SpeciesPair → Type*}
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    (lam₀ : ℝ) :
    diagPenaltyOp (H := H) (fun _ ↦ lam₀) = lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H) := by
  ext φ pq; simp

private lemma inv_add_smul_eq_cfc (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) :
    Ring.inverse (popNormalOp hR hker_cont hκ hsupp +
        diagPenaltyOp (H := H) (fun _ ↦ lam₀)) =
      cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) (popNormalOp hR hker_cont hκ hsupp) := by
  set B := popNormalOp hR hker_cont hκ hsupp
  have hB_sa : IsSelfAdjoint B := popNormalOp_isSymmetric hR hker_cont hκ hsupp
  have hB_nn : 0 ≤ B := popNormalOp_nonneg hR hker_cont hκ hsupp
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ B) : 0 ≤ t := spectrum_nonneg_of_nonneg hB_nn ht
  have hcont_add : ContinuousOn (fun t : ℝ ↦ t + lam₀) (spectrum ℝ B) :=
    (continuous_id.add continuous_const).continuousOn
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + lam₀)⁻¹) (spectrum ℝ B) := by
    refine ContinuousOn.inv₀ hcont_add fun t ht ↦ ?_
    linarith [hspec t ht]
  have hB_add : cfc (fun t : ℝ ↦ t + lam₀) B = B + lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H) := by
    rw [cfc_add B (fun t : ℝ ↦ t) (fun _ ↦ lam₀) continuousOn_id continuousOn_const,
      cfc_id' ℝ B hB_sa, cfc_const lam₀ B hB_sa, Algebra.algebraMap_eq_smul_one]
  have hmul : cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B * (B + lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H)) =
      1 := by
    rw [← hB_add, ← cfc_mul (fun t : ℝ ↦ (t + lam₀)⁻¹) (fun t : ℝ ↦ t + lam₀) B
      hcont_inv hcont_add]
    have hcongr : cfc (fun t : ℝ ↦ (t + lam₀)⁻¹ * (t + lam₀)) B = cfc (fun _ : ℝ ↦ (1 : ℝ)) B :=
      cfc_congr fun t ht ↦ inv_mul_cancel₀ (by linarith [hspec t ht])
    rw [hcongr, cfc_const_one ℝ B hB_sa]
  have hunit := isUnit_popNormalOp_add_diagPenaltyOp hR hker_cont hκ hsupp (fun _ ↦ hlam₀)
  rw [diagPenaltyOp_const] at hunit ⊢
  calc Ring.inverse (B + lam₀ • 1)
      = (cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B * (B + lam₀ • 1)) * Ring.inverse (B + lam₀ • 1) := by
        rw [hmul, one_mul]
    _ = cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B * ((B + lam₀ • 1) * Ring.inverse (B + lam₀ • 1)) := by
        rw [mul_assoc]
    _ = cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B := by rw [Ring.mul_inverse_cancel _ hunit, mul_one]

/-- Spectral series identity for the Tikhonov approximation error `\eqref{eq: approx error}`
(`main_file.tex:1779`):
$\|\boldsymbol{\phi}_{\prod \mathcal{H}}^{\lambda_0,\infty} -
\boldsymbol{\phi}\|_{\prod \mathcal{H}}^2 =
\sum_i \left(\frac{\lambda_0}{\lambda_i + \lambda_0}\right)^2
|\langle \boldsymbol{\phi}, e_i \rangle|^2$. -/
theorem norm_sq_popRegularizedEstimator_sub_eq_tsum (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {s : Set (ProdRKHS H)} (b : HilbertBasis s ℝ (ProdRKHS H)) (nu : s → ℝ)
    (hbe : ∀ i : s, popNormalOp hR hker_cont hκ hsupp (b i) = nu i • b i)
    (φ : ProdRKHS H) :
    ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ - φ‖ ^ 2 =
      ∑' i : s, (lam₀ / (nu i + lam₀)) ^ 2 * |⟪φ, b i⟫_ℝ| ^ 2 := by
  set B := popNormalOp hR hker_cont hκ hsupp
  set φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ
  set T : ProdRKHS H →L[ℝ] ProdRKHS H := B + lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H)
  have hB_sa : IsSelfAdjoint B := popNormalOp_isSymmetric hR hker_cont hκ hsupp
  have hnu_nn (i : s) : 0 ≤ nu i := by
    have h1 : 0 ≤ ⟪B (b i), b i⟫_ℝ :=
      (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left (b i)
    rw [hbe i, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  have hT_unit : IsUnit T := by
    simpa [T, diagPenaltyOp_const] using
      isUnit_popNormalOp_add_diagPenaltyOp hR hker_cont hκ hsupp (fun _ ↦ hlam₀)
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    have hB_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hB_sa
    intro x y
    simp only [T, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, one_apply_eq_self,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    exact congrArg (· + lam₀ * ⟪x, y⟫) (hB_sym x y)
  have hinv_sa : IsSelfAdjoint (Ring.inverse T) := by
    change star (Ring.inverse T) = Ring.inverse T
    have h1 : T * star (Ring.inverse T) = 1 := by
      calc T * star (Ring.inverse T)
          = star T * star (Ring.inverse T) := by rw [hT_sa.star_eq]
        _ = star (Ring.inverse T * T) := (star_mul _ _).symm
        _ = star (1 : ProdRKHS H →L[ℝ] ProdRKHS H) := by rw [Ring.inverse_mul_cancel _ hT_unit]
        _ = 1 := star_one _
    calc star (Ring.inverse T)
        = (Ring.inverse T * T) * star (Ring.inverse T) := by
          rw [Ring.inverse_mul_cancel _ hT_unit, one_mul]
      _ = Ring.inverse T * (T * star (Ring.inverse T)) := mul_assoc _ _ _
      _ = Ring.inverse T := by rw [h1, mul_one]
  have hinv_sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hinv_sa
  have hT_bi (i : s) : T (b i) = (nu i + lam₀) • b i := by
    simp only [T, add_apply, smul_apply, one_apply_eq_self, hbe i, add_smul]
  have hinv_bi (i : s) : Ring.inverse T (b i) = (nu i + lam₀)⁻¹ • b i := by
    have hpos : 0 < nu i + lam₀ := add_pos_of_nonneg_of_pos (hnu_nn i) hlam₀
    have h := congrArg (fun x ↦ Ring.inverse T x) (hT_bi i)
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hT_unit, one_apply_eq_self, map_smul] at h
    calc Ring.inverse T (b i)
        = (nu i + lam₀)⁻¹ • ((nu i + lam₀) • Ring.inverse T (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ = (nu i + lam₀)⁻¹ • b i := by rw [← h]
  have hdiff_eq : φ_inf - φ = -(lam₀ • Ring.inverse T φ) := by
    have hnorm := popRegularizedEstimator_normalEq hR hker_cont hκ hsupp (fun _ ↦ hlam₀) φ
    rw [diagPenaltyOp_const] at hnorm
    have hleft : T (φ_inf - φ) = -(lam₀ • φ) := by
      rw [map_sub]
      change B φ_inf + lam₀ • φ_inf - (B φ + lam₀ • φ) = -(lam₀ • φ)
      change B φ_inf + lam₀ • φ_inf = B φ at hnorm
      rw [hnorm]; abel
    calc φ_inf - φ
        = (Ring.inverse T * T) (φ_inf - φ) := by
          rw [Ring.inverse_mul_cancel _ hT_unit, one_apply_eq_self]
      _ = Ring.inverse T (-(lam₀ • φ)) := by
          change Ring.inverse T (T (φ_inf - φ)) = _
          rw [hleft]
      _ = -(lam₀ • Ring.inverse T φ) := by rw [map_neg, map_smul]
  have hinner_i (i : s) :
      ⟪φ_inf - φ, b i⟫_ℝ * ⟪b i, φ_inf - φ⟫_ℝ =
        (lam₀ / (nu i + lam₀)) ^ 2 * |⟪φ, b i⟫_ℝ| ^ 2 := by
    have h1 : ⟪b i, φ_inf - φ⟫_ℝ = -(lam₀ / (nu i + lam₀)) * ⟪φ, b i⟫_ℝ := by
      rw [hdiff_eq, inner_neg_right, inner_smul_right]
      have hsym_i : ⟪b i, Ring.inverse T φ⟫_ℝ = ⟪Ring.inverse T (b i), φ⟫_ℝ :=
        (hinv_sym (b i) φ).symm
      rw [hsym_i, hinv_bi i, inner_smul_left, RCLike.conj_to_real, real_inner_comm (b i) φ]
      ring
    calc ⟪φ_inf - φ, b i⟫_ℝ * ⟪b i, φ_inf - φ⟫_ℝ
        = ⟪b i, φ_inf - φ⟫_ℝ * ⟪b i, φ_inf - φ⟫_ℝ := by rw [real_inner_comm]
      _ = (-(lam₀ / (nu i + lam₀)) * ⟪φ, b i⟫_ℝ) * (-(lam₀ / (nu i + lam₀)) * ⟪φ, b i⟫_ℝ) := by
          rw [h1]
      _ = (lam₀ / (nu i + lam₀)) ^ 2 * |⟪φ, b i⟫_ℝ| ^ 2 := by rw [sq_abs]; ring
  rw [← real_inner_self_eq_norm_sq, ← b.tsum_inner_mul_inner (φ_inf - φ) (φ_inf - φ)]
  simp_rw [hinner_i]

/-- Tikhonov approximation-error bound (`main_file.tex:1781–1783`): for any $0 < \gamma \le 1$,
$\lambda_0 > 0$, and $u \in \prod_{p,q} \mathcal{H}_{K^{pq}}$,
$\|(B + \lambda_0 I)^{-1} B (B^\gamma u) - B^\gamma u\| \le \lambda_0^\gamma \|u\|$. -/
theorem norm_popRegularizedEstimator_sub_le_of_rpow (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {γ lam₀ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hlam₀ : 0 < lam₀) (u : ProdRKHS H) :
    ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀)
        (popNormalPow hR hker_cont hκ hsupp γ u) -
        popNormalPow hR hker_cont hκ hsupp γ u‖ ≤ lam₀ ^ γ * ‖u‖ := by
  set B := popNormalOp hR hker_cont hκ hsupp
  set φ := popNormalPow hR hker_cont hκ hsupp γ u
  set φ_inf := popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ
  have hB_nn : 0 ≤ B := popNormalOp_nonneg hR hker_cont hκ hsupp
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ B) : 0 ≤ t := spectrum_nonneg_of_nonneg hB_nn ht
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (t + lam₀)⁻¹) (spectrum ℝ B) :=
    ContinuousOn.inv₀ (continuous_id.add continuous_const).continuousOn fun t ht ↦
      by linarith [hspec t ht]
  have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ γ) (spectrum ℝ B) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hγ₀.le
  have hdiff_eq : φ_inf - φ =
      -(cfc (fun t : ℝ ↦ lam₀ * ((t + lam₀)⁻¹ * t ^ γ)) B u) := by
    have hnorm := popRegularizedEstimator_normalEq hR hker_cont hκ hsupp (fun _ ↦ hlam₀) φ
    rw [diagPenaltyOp_const] at hnorm
    have hleft : (B + lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H)) (φ_inf - φ) = -(lam₀ • φ) := by
      rw [map_sub]
      change B φ_inf + lam₀ • φ_inf - (B φ + lam₀ • φ) = -(lam₀ • φ)
      change B φ_inf + lam₀ • φ_inf = B φ at hnorm
      rw [hnorm]; abel
    have hunit := isUnit_popNormalOp_add_diagPenaltyOp hR hker_cont hκ hsupp (fun _ ↦ hlam₀)
    rw [diagPenaltyOp_const] at hunit
    have hcomp :
        lam₀ • (cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B * cfc (fun t : ℝ ↦ t ^ γ) B) =
          cfc (fun t : ℝ ↦ lam₀ * ((t + lam₀)⁻¹ * t ^ γ)) B := by
      rw [← cfc_mul (fun t : ℝ ↦ (t + lam₀)⁻¹) (fun t : ℝ ↦ t ^ γ) B hcont_inv hcont_pow,
        ← cfc_smul lam₀ (fun t : ℝ ↦ (t + lam₀)⁻¹ * t ^ γ) B (hcont_inv.mul hcont_pow)]
      rfl
    have hcfc := inv_add_smul_eq_cfc hR hker_cont hκ hsupp hlam₀
    rw [diagPenaltyOp_const] at hcfc
    calc φ_inf - φ
        = (Ring.inverse (B + lam₀ • 1) * (B + lam₀ • 1)) (φ_inf - φ) := by
          rw [Ring.inverse_mul_cancel _ hunit, one_apply_eq_self]
      _ = Ring.inverse (B + lam₀ • 1) (-(lam₀ • φ)) := by
          change Ring.inverse (B + lam₀ • 1) ((B + lam₀ • 1) (φ_inf - φ)) = _
          rw [hleft]
      _ = -(lam₀ • (Ring.inverse (B + lam₀ • 1) (popNormalPow hR hker_cont hκ hsupp γ u))) := by
          rw [map_neg, map_smul]
      _ = -((lam₀ • (cfc (fun t : ℝ ↦ (t + lam₀)⁻¹) B * cfc (fun t : ℝ ↦ t ^ γ) B)) u) := by
          rw [hcfc, popNormalPow_def]; rfl
      _ = -(cfc (fun t : ℝ ↦ lam₀ * ((t + lam₀)⁻¹ * t ^ γ)) B u) := by rw [hcomp]
  have hnorm_cfc : ‖cfc (fun t : ℝ ↦ lam₀ * ((t + lam₀)⁻¹ * t ^ γ)) B‖ ≤ lam₀ ^ γ := by
    refine norm_cfc_le (Real.rpow_nonneg hlam₀.le γ) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := hspec t ht
    have hval_nn : 0 ≤ lam₀ * ((t + lam₀)⁻¹ * t ^ γ) :=
      mul_nonneg hlam₀.le (mul_nonneg (inv_nonneg.2 (by linarith)) (Real.rpow_nonneg ht0 γ))
    rw [Real.norm_of_nonneg hval_nn]
    by_cases htl : t ≤ lam₀
    · have h1 : t ^ γ ≤ lam₀ ^ γ := Real.rpow_le_rpow ht0 htl hγ₀.le
      have h2 : lam₀ * (t + lam₀)⁻¹ ≤ 1 := (mul_inv_le_iff₀ (by linarith)).2 (by linarith)
      calc lam₀ * ((t + lam₀)⁻¹ * t ^ γ) = (lam₀ * (t + lam₀)⁻¹) * t ^ γ := by ring
        _ ≤ 1 * lam₀ ^ γ := mul_le_mul h2 h1 (Real.rpow_nonneg ht0 γ) zero_le_one
        _ = lam₀ ^ γ := one_mul _
    · push Not at htl
      have ht_pos : 0 < t := hlam₀.trans htl
      have h_inv : (t + lam₀)⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos (by linarith)
      have h_rpow : lam₀ * (t⁻¹ * t ^ γ) = lam₀ * t ^ (γ - 1) := by
        congr 1; rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring
      have h_le : t ^ (γ - 1) ≤ lam₀ ^ (γ - 1) :=
        Real.rpow_le_rpow_of_nonpos hlam₀ htl.le (by linarith)
      calc lam₀ * ((t + lam₀)⁻¹ * t ^ γ)
          ≤ lam₀ * (t⁻¹ * t ^ γ) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h_inv (Real.rpow_nonneg ht0 γ)) hlam₀.le
        _ = lam₀ * t ^ (γ - 1) := h_rpow
        _ ≤ lam₀ * lam₀ ^ (γ - 1) := mul_le_mul_of_nonneg_left h_le hlam₀.le
        _ = lam₀ ^ γ := by
            rw [Real.rpow_sub hlam₀, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos hlam₀ γ).ne']
  rw [hdiff_eq, norm_neg]
  exact (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right hnorm_cfc (norm_nonneg u))

end SpectralAndApproximationError

/-! ### Non-asymptotic RKHS-norm convergence rate (Theorem 6 `\label{convergence}`) -/

section Theorem6Convergence

private lemma two_lt_log_eight_div {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    2 < Real.log (8 / δ) := by
  have hexp2 : Real.exp 2 < 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 : ℝ)]
  have h8 : 8 < 8 / δ := (lt_div_iff₀ hδ₀).2 (by nlinarith)
  exact (Real.lt_log_iff_exp_lt (div_pos (by norm_num) hδ₀)).2 (hexp2.trans h8)

variable {d N₁ N₂ : ℕ} {R : ℝ} {H : SpeciesPair → Type*}
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Balanced Tikhonov regularization schedule $\lambda_M = M^{-1/(2\gamma + 2)}$ balancing the
`(\sqrt{M}\lambda)^{-1}` sample error against the `\lambda^\gamma` approximation error to yield
the minimax RKHS-norm rate $M^{-\gamma/(2\gamma + 2)}$. -/
noncomputable def balancedRegSchedule (M : ℕ) (γ : ℝ) : ℝ :=
  (M : ℝ) ^ (-(1 / (2 * γ + 2)))

/-- Unfolding equation for `balancedRegSchedule`. -/
theorem balancedRegSchedule_def (M : ℕ) (γ : ℝ) :
    balancedRegSchedule M γ = (M : ℝ) ^ (-(1 / (2 * γ + 2))) := by
  unfold balancedRegSchedule; rfl

/-- Positivity of `balancedRegSchedule M γ` for `0 < M`. -/
theorem balancedRegSchedule_pos {M : ℕ} (hM : 0 < M) (γ : ℝ) :
    0 < balancedRegSchedule M γ := by
  rw [balancedRegSchedule_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hM) _

/-- Upper bound `balancedRegSchedule M γ ≤ 1` for `1 ≤ M` and `0 < γ`. -/
theorem balancedRegSchedule_le_one {M : ℕ} (hM : 0 < M) {γ : ℝ} (hγ₀ : 0 < γ) :
    balancedRegSchedule M γ ≤ 1 := by
  rw [balancedRegSchedule_def]
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hexp : -(1 / (2 * γ + 2)) ≤ 0 := by
    have : 0 < 2 * γ + 2 := by positivity
    exact neg_nonpos.2 (div_nonneg zero_le_one this.le)
  exact Real.rpow_le_one_of_one_le_of_nonpos h1M hexp

omit [∀ pq, CompleteSpace (H pq)] in
/-- Explicit `d`-independent parameter prefactor $C(\boldsymbol{\phi}, \kappa, R, c, \sigma, L, N,
u)$ in Theorem 6. -/
noncomputable def convergenceErrConst (κ c : SpeciesPair → ℝ) (R σ : ℝ) (L N₁ N₂ : ℕ)
    (φ u : ProdRKHS H) : ℝ :=
  8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * sampleErrConstH c +
    8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * (8 * maxKappa κ * R + 4) * 2 +
    5 * maxKappa κ * R * σ / Real.sqrt (L * totalAgents N₁ N₂) + ‖u‖

omit [∀ pq, CompleteSpace (H pq)] in
/-- Unfolding equation for `convergenceErrConst`. -/
theorem convergenceErrConst_def (κ c : SpeciesPair → ℝ) (R σ : ℝ) (L N₁ N₂ : ℕ)
    (φ u : ProdRKHS H) :
    convergenceErrConst κ c R σ L N₁ N₂ φ u =
      8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * sampleErrConstH c +
        8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
          (8 * maxKappa κ * R + 4) * 2 +
        5 * maxKappa κ * R * σ / Real.sqrt (L * totalAgents N₁ N₂) + ‖u‖ := by
  unfold convergenceErrConst; rfl

/-- **Corollary A.5 (`\label{residual}`, square-root operator form)**: for any
$\boldsymbol{\varphi} \in \prod_{p,q} \mathcal{H}_{K^{pq}}$ and any unregularized expected risk
minimizer $\boldsymbol{\phi}_0$,
$\mathcal{E}^{0,\infty}(\boldsymbol{\varphi}) - \mathcal{E}^{0,\infty}(\boldsymbol{\phi}_0) =
\|B^{1/2}(\boldsymbol{\varphi} - \boldsymbol{\phi}_0)\|_{\prod_{p,q} \mathcal{H}_{K^{pq}}}^2$. -/
theorem expectedRisk_zero_sub_eq_norm_sq_sqrt (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {φ_true φ₀ : ProdRKHS H}
    (hmin : ∀ ψ, expectedRisk ρ 0 φ_true φ₀ ≤ expectedRisk ρ 0 φ_true ψ)
    (φ : ProdRKHS H) :
    expectedRisk ρ 0 φ_true φ - expectedRisk ρ 0 φ_true φ₀ =
      ‖popNormalPow hR hker_cont hκ hsupp (1 / 2) (φ - φ₀)‖ ^ 2 := by
  set B := popNormalOp hR hker_cont hκ hsupp
  set Bsqrt := popNormalPow hR hker_cont hκ hsupp (1 / 2)
  have hB_sa : IsSelfAdjoint B := popNormalOp_isSymmetric hR hker_cont hκ hsupp
  have hB_nn : 0 ≤ B := popNormalOp_nonneg hR hker_cont hκ hsupp
  have hspec (t : ℝ) (ht : t ∈ spectrum ℝ B) : 0 ≤ t := spectrum_nonneg_of_nonneg hB_nn ht
  have hcont_half : ContinuousOn (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (spectrum ℝ B) :=
    ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (by norm_num)
  have hBsqrt_sa : IsSelfAdjoint Bsqrt := by
    change IsSelfAdjoint (cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) B)
    rw [IsSelfAdjoint, ← cfc_star]
    exact cfc_congr fun t _ ↦ star_trivial _
  have hBsqrt_sq : Bsqrt * Bsqrt = B := by
    change cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) B * cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) B = B
    rw [← cfc_mul (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) B
      hcont_half hcont_half]
    have hcongr : cfc (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) B = cfc (fun t : ℝ ↦ t) B :=
      cfc_congr fun t ht ↦ by
        rcases eq_or_lt_of_le (hspec t ht) with rfl | htpos
        · simp
        · rw [← Real.rpow_add htpos]; norm_num
    rw [hcongr, cfc_id' ℝ B hB_sa]
  rw [(expectedRisk_zero_sub_eq hR hker_cont hκ hsupp hmin φ).2, ← real_inner_self_eq_norm_sq]
  have hsym : ⟪Bsqrt (φ - φ₀), Bsqrt (φ - φ₀)⟫_ℝ = ⟪φ - φ₀, Bsqrt (Bsqrt (φ - φ₀))⟫_ℝ :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hBsqrt_sa (φ - φ₀) (Bsqrt (φ - φ₀))
  rw [hsym]
  change ⟪φ - φ₀, B (φ - φ₀)⟫_ℝ = ⟪φ - φ₀, (Bsqrt * Bsqrt) (φ - φ₀)⟫_ℝ
  rw [hBsqrt_sq]

/-- **Theorem 6 (`\label{convergence}`, repaired with sharp schedule
$\lambda = M^{-1/(2\gamma+2)}$ and `1/d`-free constant)**: under coercivity and source condition
$\boldsymbol{\phi} = B^\gamma u$ ($0 < \gamma \le 1/2$), with probability at least $1 - \delta$,
$\|\boldsymbol{\phi}_{\prod \mathcal{H}}^{\lambda_M, M} - \boldsymbol{\phi}\|_{\prod \mathcal{H}}
\le C \log(8/\delta) M^{-\gamma/(2\gamma+2)}$. -/
theorem krr_convergence_rate {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1 / 2)
    (u : ProdRKHS H)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindepX : iIndepFun Xdata P)
    (hlawX : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {eps : ObsIdx d N₁ N₂ M L → Ω → ℝ}
    (hindepEps : iIndepFun eps P)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hlawEps : ∀ idx, HasLaw (eps idx) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
    (hindepXE : IndepFun (fun ω (m : Fin M) (l : Fin L) ↦ Xdata m ω l)
      (fun ω (idx : ObsIdx d N₁ N₂ M L) ↦ eps idx ω) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let φ := @popNormalPow d N₁ N₂ R H _ _ _ _ hR hker_cont κ hκ (trajStateMeasure μ₀ traj)
      (isProbabilityMeasure_trajState hL htraj) hsupp γ u
    let lam₀ := balancedRegSchedule M γ
    1 - δ ≤ P.real {ω |
      ‖krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
            (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) - φ‖ ≤
        convergenceErrConst κ c R σ L N₁ N₂ φ u * Real.log (8 / δ) *
          (M : ℝ) ^ (-(γ / (2 * γ + 2)))} := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  intro φ lam₀
  have hlam₀_pos : 0 < lam₀ := balancedRegSchedule_pos hM γ
  have hlam₀_le1 : lam₀ ≤ 1 := balancedRegSchedule_le_one hM hγ₀
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hN : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  have hN_pos : (0 : ℝ) < totalAgents N₁ N₂ := Nat.cast_pos.2 hN
  have hlog_gt2 : 2 < Real.log (8 / δ) := two_lt_log_eight_div hδ₀ hδ₁
  have hlog_pos : 0 < Real.log (8 / δ) := (by norm_num : (0 : ℝ) < 2).trans hlog_gt2
  have hsqrt_log : Real.sqrt (2 * Real.log (8 / δ)) ≤ Real.log (8 / δ) :=
    Real.sqrt_le_iff.2 ⟨hlog_pos.le, by nlinarith⟩
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsup_nn : 0 ≤ supNorm R (prodRKHSExtendZero φ) :=
    supNorm_nonneg hR (bddAbove_abs_of_le (fun pq' r _ ↦ by
      rw [prodRKHSExtendZero_apply]
      exact (abs_extendZero_le hR hκ pq' (φ pq') r).trans
        (mul_le_mul (le_maxKappa κ pq') (PiLp.norm_apply_le φ pq') (norm_nonneg _) hkmax)))
  have hcH_nn : 0 ≤ sampleErrConstH c := by
    rw [sampleErrConstH_def]; positivity
  have hminLam : minLambda (fun _ : SpeciesPair ↦ lam₀) = lam₀ := by
    rw [minLambda_def]; exact Finset.inf'_const _ _
  have hrate_pos : 0 < (M : ℝ) ^ (-(γ / (2 * γ + 2))) := Real.rpow_pos_of_pos hM_pos _
  have hexp_inv1 : (Real.sqrt M * lam₀)⁻¹ = (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
    rw [Real.sqrt_eq_rpow, show lam₀ = (M : ℝ) ^ (-(1 / (2 * γ + 2))) from
        balancedRegSchedule_def M γ,
      ← Real.rpow_add hM_pos, ← Real.rpow_neg hM_pos.le]
    congr 1; field_simp; ring
  have hexp_inv2 :
      (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹ ≤ (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
    have hsqrt_Mlam : Real.sqrt (M * lam₀) = Real.sqrt M * Real.sqrt lam₀ :=
      Real.sqrt_mul hM_pos.le lam₀
    have heq : (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹ =
        (M : ℝ) ^ (-(1 : ℝ) + (3 / 2 : ℝ) / (2 * γ + 2)) := by
      rw [hsqrt_Mlam, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        show lam₀ = (M : ℝ) ^ (-(1 / (2 * γ + 2))) from balancedRegSchedule_def M γ,
        ← Real.rpow_mul hM_pos.le, ← Real.rpow_add hM_pos, ← Real.rpow_add hM_pos,
        ← Real.rpow_add hM_pos, ← Real.rpow_neg hM_pos.le]
      congr 1; field_simp; ring
    rw [heq]
    refine Real.rpow_le_rpow_of_exponent_le h1M ?_
    have hden : 0 < 2 * γ + 2 := by positivity
    rw [neg_add_le_iff_le_add]
    have h1 : (3 / 2 : ℝ) / (2 * γ + 2) + γ / (2 * γ + 2) ≤ 1 := by
      rw [← add_div, div_le_one hden]; linarith
    linarith
  have hlam_pow : lam₀ ^ γ = (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
    dsimp only [lam₀]
    rw [balancedRegSchedule_def, ← Real.rpow_mul hM_pos.le]
    congr 1; ring
  have happrox :
      ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ - φ‖ ≤
        ‖u‖ * Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
    have ha := norm_popRegularizedEstimator_sub_le_of_rpow hR hker_cont hκ hsupp hγ₀
      (by linarith : γ ≤ 1) hlam₀_pos u
    rw [hlam_pow] at ha
    have h1_le : 1 ≤ Real.log (8 / δ) := by linarith
    have h2 : (M : ℝ) ^ (-(γ / (2 * γ + 2))) * ‖u‖ ≤
        ‖u‖ * Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
      calc (M : ℝ) ^ (-(γ / (2 * γ + 2))) * ‖u‖
          = ‖u‖ * 1 * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by ring
        _ ≤ ‖u‖ * Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
            gcongr
    exact ha.trans h2
  have hsample_bound_le :
      sampleErrBoundWithNoise κ c R (fun _ ↦ lam₀) σ φ M L N₁ N₂ δ +
          ‖u‖ * Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) ≤
        convergenceErrConst κ c R σ L N₁ N₂ φ u * Real.log (8 / δ) *
          (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
    rw [sampleErrBoundWithNoise_def, noiseFreeSampleErrBound_def, sampleErrConstParam_def,
      noiseErrBound_def, hminLam, show 4 / (δ / 2) = 8 / δ by ring]
    have ht1 :
        (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
            Real.sqrt (2 * Real.log (8 / δ)) / (Real.sqrt M * lam₀)) * sampleErrConstH c ≤
          (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * sampleErrConstH c) *
            Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
      have heq :
          (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
              Real.sqrt (2 * Real.log (8 / δ)) / (Real.sqrt M * lam₀)) * sampleErrConstH c =
            (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) * sampleErrConstH c) *
              Real.sqrt (2 * Real.log (8 / δ)) * (Real.sqrt M * lam₀)⁻¹ := by ring
      rw [heq, hexp_inv1]
      gcongr
    have ht2 :
        (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
            Real.sqrt (2 * Real.log (8 / δ)) / (Real.sqrt M * lam₀)) *
            ((8 * maxKappa κ * R + 4 * Real.sqrt lam₀) *
              Real.sqrt (2 * Real.log (8 / δ)) / Real.sqrt (M * lam₀)) ≤
          (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
              (8 * maxKappa κ * R + 4) * 2) *
            Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
      have hsq : Real.sqrt (2 * Real.log (8 / δ)) * Real.sqrt (2 * Real.log (8 / δ)) =
          2 * Real.log (8 / δ) := Real.mul_self_sqrt (by positivity)
      have hsqrt_lam_le : Real.sqrt lam₀ ≤ 1 := Real.sqrt_le_one.2 hlam₀_le1
      have heq :
          (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
              Real.sqrt (2 * Real.log (8 / δ)) / (Real.sqrt M * lam₀)) *
              ((8 * maxKappa κ * R + 4 * Real.sqrt lam₀) *
                Real.sqrt (2 * Real.log (8 / δ)) / Real.sqrt (M * lam₀)) =
            (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
                (8 * maxKappa κ * R + 4 * Real.sqrt lam₀) * 2) *
              Real.log (8 / δ) * (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹ := by
        calc _ = 8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
              (8 * maxKappa κ * R + 4 * Real.sqrt lam₀) *
              (Real.sqrt (2 * Real.log (8 / δ)) * Real.sqrt (2 * Real.log (8 / δ))) *
              (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹ := by ring
          _ = _ := by rw [hsq]; ring
      rw [heq]
      calc (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
              (8 * maxKappa κ * R + 4 * Real.sqrt lam₀) * 2) *
            Real.log (8 / δ) * (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹
          ≤ (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
                (8 * maxKappa κ * R + 4) * 2) *
              Real.log (8 / δ) * (Real.sqrt M * lam₀ * Real.sqrt (M * lam₀))⁻¹ := by
            have h4 : 8 * maxKappa κ * R + 4 * Real.sqrt lam₀ ≤ 8 * maxKappa κ * R + 4 := by
              linarith
            gcongr
        _ ≤ (8 * maxKappa κ * R ^ 2 * supNorm R (prodRKHSExtendZero φ) *
                (8 * maxKappa κ * R + 4) * 2) *
              Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
            gcongr
    have ht3 :
        5 * maxKappa κ * R * σ * Real.log (8 / δ) /
            (lam₀ * Real.sqrt (M * L * totalAgents N₁ N₂)) =
          (5 * maxKappa κ * R * σ / Real.sqrt (L * totalAgents N₁ N₂)) *
            Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := by
      have hsqrt_split :
          Real.sqrt (M * L * totalAgents N₁ N₂) =
            Real.sqrt M * Real.sqrt (L * totalAgents N₁ N₂) := by
        rw [mul_assoc, Real.sqrt_mul hM_pos.le]
      rw [hsqrt_split, ← hexp_inv1]; ring
    rw [mul_add, convergenceErrConst_def]
    linarith [ht1, ht2, ht3]
  have hns_conf := noisy_sample_error_confidence hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp hc
    (fun _ ↦ hlam₀_pos) φ hindepX hlawX hindepEps hσ hlawEps hindepXE hδ₀ hδ₁
  refine hns_conf.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  calc ‖krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
          (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) - φ‖
      ≤ ‖krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
            (empSamplingOp (fun m ↦ Xdata m ω) φ + fun idx ↦ eps idx ω) -
            popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ‖ +
          ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ - φ‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ sampleErrBoundWithNoise κ c R (fun _ ↦ lam₀) σ φ M L N₁ N₂ δ +
          ‖u‖ * Real.log (8 / δ) * (M : ℝ) ^ (-(γ / (2 * γ + 2))) := add_le_add hω happrox
    _ ≤ convergenceErrConst κ c R σ L N₁ N₂ φ u * Real.log (8 / δ) *
          (M : ℝ) ^ (-(γ / (2 * γ + 2))) := hsample_bound_le

end Theorem6Convergence

/-! ### Worst-case $L^\infty$ bound for marginal posterior variance
(Theorem B.5 `\label{marginalpos}`) -/

section TheoremB5PosteriorVariance

variable {d N₁ N₂ : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Single-block RKHS target $K_{r_*}^{pq} \in \prod_{p',q'} \mathcal{H}_{K^{p'q'}}$
whose image under `empSamplingOp` is `kernelTargetZdata`. -/
noncomputable def kernelCrossTargetRKHS (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) : ProdRKHS H :=
  PiLp.single 2 pq (rkhsKer H pq ⟨rStar, hrStar⟩)

/-- Unfolding equation for `kernelCrossTargetRKHS`. -/
theorem kernelCrossTargetRKHS_def (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    kernelCrossTargetRKHS H pq hrStar = PiLp.single 2 pq (rkhsKer H pq ⟨rStar, hrStar⟩) := by
  unfold kernelCrossTargetRKHS; rfl

/-- Image of `kernelCrossTargetRKHS` under `empSamplingOp` equals `kernelTargetZdata`. -/
theorem empSamplingOp_kernelCrossTargetRKHS {M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) {rStar : ℝ}
    (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    empSamplingOp (H := H) Xdata (kernelCrossTargetRKHS H pq hrStar) =
      kernelTargetZdata H Xdata pq rStar := by
  rcases pq with ⟨p, q⟩
  ext ⟨⟨m, l⟩, ⟨i, α⟩⟩
  rw [empSamplingOp_apply, interactionForce_apply, kernelTargetZdata_def,
    speciesComponentForce_apply, kernelCrossTargetRKHS_def]
  by_cases hi : agentSpecies i = p
  · simp only [hi, ↓reduceIte, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun i' _ ↦ ?_
    by_cases hi' : agentSpecies i' = q
    · simp only [hi', ↓reduceIte, prodRKHSExtendZero_apply]
      have hsing : (PiLp.single 2 (p, q) (rkhsKer H (p, q) ⟨rStar, hrStar⟩)) (p, q) =
          rkhsKer H (p, q) ⟨rStar, hrStar⟩ :=
        PiLp.single_eq_same (p := 2) (p, q) _
      rw [hsing]
      by_cases hmem : pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) R
      · rw [extendZero_of_mem _ hmem, rkhsKernelExtendZero_of_mem H (p, q) hmem hrStar,
          rkhsKernel_def, inner_rkhsKer_left]
        simp only [PiLp.smul_apply, smul_eq_mul]
      · have h0 : rkhsKernelExtendZero H (p, q) (pairDist (Xdata m l) i i') rStar = 0 := by
          simp [rkhsKernelExtendZero_def, hmem]
        rw [extendZero_of_notMem _ hmem, h0]
        simp only [zero_smul, PiLp.zero_apply, zero_mul]
    · have hne : (p, agentSpecies i') ≠ (p, q) := fun h ↦ hi' (congrArg Prod.snd h)
      have hsing : (PiLp.single 2 (p, q) (rkhsKer H (p, q) ⟨rStar, hrStar⟩))
          (p, agentSpecies i') = 0 :=
        PiLp.single_eq_of_ne (p := 2) hne _
      simp only [hi', ↓reduceIte, prodRKHSExtendZero_apply, hsing]
      by_cases hmem : pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) R
      · rw [extendZero_of_mem _ hmem, ← inner_rkhsKer_left (p, agentSpecies i') ⟨_, hmem⟩ 0,
          inner_zero_right, zero_mul]
        simp only [PiLp.zero_apply]
      · simp only [extendZero_of_notMem _ hmem, zero_mul, PiLp.zero_apply]
  · simp only [hi, ↓reduceIte, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      PiLp.zero_apply]
    rw [mul_eq_zero]; right
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hne : (agentSpecies i, agentSpecies i') ≠ (p, q) := fun h ↦ hi (congrArg Prod.fst h)
    have hsing : (PiLp.single 2 (p, q) (rkhsKer H (p, q) ⟨rStar, hrStar⟩))
        (agentSpecies i, agentSpecies i') = 0 :=
      PiLp.single_eq_of_ne (p := 2) hne _
    rw [prodRKHSExtendZero_apply, hsing]
    by_cases hmem : pairDist (Xdata m l) i i' ∈ Set.Icc (0 : ℝ) R
    · rw [extendZero_of_mem _ hmem,
        ← inner_rkhsKer_left (agentSpecies i, agentSpecies i') ⟨_, hmem⟩ 0,
        inner_zero_right, zero_mul]
    · simp only [extendZero_of_notMem _ hmem, zero_mul]

variable {H}

private lemma norm_kernelCrossTargetRKHS_le (hR : 0 ≤ R)
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    (pq : SpeciesPair) {rStar : ℝ} (hrStar : rStar ∈ Set.Icc (0 : ℝ) R) :
    ‖kernelCrossTargetRKHS H pq hrStar‖ ≤ maxKappa κ := by
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  rw [kernelCrossTargetRKHS_def, PiLp.norm_single]
  exact (norm_rkhsKer_le hκ pq ⟨rStar, hrStar⟩).trans (le_maxKappa κ pq)

private lemma norm_popRegularizedEstimator_sub_self_le (hR : 0 ≤ R)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {ρ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure ρ]
    (hsupp : ∀ᵐ X ∂ρ, ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (φ : ProdRKHS H) :
    ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ - φ‖ ≤ ‖φ‖ := by
  set B := popNormalOp hR hker_cont hκ hsupp
  set v := popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) φ - φ
  have hnorm := popRegularizedEstimator_normalEq hR hker_cont hκ hsupp (fun _ ↦ hlam₀) φ
  rw [diagPenaltyOp_const] at hnorm
  have hBv : (B + lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H)) v = -(lam₀ • φ) := by
    rw [map_sub]
    change B _ + lam₀ • _ - (B φ + lam₀ • φ) = -(lam₀ • φ)
    change B _ + lam₀ • _ = B φ at hnorm
    rw [hnorm]; abel
  have hcoerc : lam₀ * ‖v‖ ^ 2 ≤ ⟪v, -(lam₀ • φ)⟫_ℝ := by
    rw [← hBv, add_apply, inner_add_right]
    have h1 : 0 ≤ ⟪v, B v⟫_ℝ := by
      rw [real_inner_comm]
      exact (popNormalOp_isPositive hR hker_cont hκ hsupp).inner_nonneg_left v
    have h2 : ⟪v, (lam₀ • (1 : ProdRKHS H →L[ℝ] ProdRKHS H)) v⟫_ℝ = lam₀ * ‖v‖ ^ 2 := by
      rw [smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  by_cases hv0 : v = 0
  · rw [hv0, norm_zero]; exact norm_nonneg φ
  · have hmul : lam₀ * ‖v‖ ≤ lam₀ * ‖φ‖ := by
      refine le_of_mul_le_mul_right (by
        calc lam₀ * ‖v‖ * ‖v‖ = lam₀ * ‖v‖ ^ 2 := by ring
          _ ≤ ⟪v, -(lam₀ • φ)⟫_ℝ := hcoerc
          _ ≤ ‖v‖ * ‖-(lam₀ • φ)‖ := real_inner_le_norm v _
          _ = ‖-(lam₀ • φ)‖ * ‖v‖ := mul_comm _ _
          _ = (lam₀ * ‖φ‖) * ‖v‖ := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg hlam₀.le]) (norm_pos_iff.2 hv0)
    exact le_of_mul_le_mul_left hmul hlam₀

/-- **Theorem B.5 (`\label{marginalpos}`, sharp single-block constant)**: worst-case
$L^\infty([0, R])$ bound on the marginal posterior variance
$|\mathrm{Var}(\phi_M^{pq}(r_*) \mid \mathbb{X}_M)|$ with probability at least $1 - \delta$. -/
theorem gpPosteriorVar_abs_confidence_sharp {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
    {σ lam₀ : ℝ} (hσ : 0 < σ) (hlam₀ : 0 < lam₀)
    (pq : SpeciesPair) {rStar : ℝ} (hrStar : rStar ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindep : iIndepFun Xdata P)
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let k_vec := kernelCrossTargetRKHS H pq hrStar
    1 - δ ≤ P.real {ω |
      |gpPosteriorVar (scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam₀)
          (fun m ↦ Xdata m ω) σ pq rStar| ≤
        (maxKappa κ * σ ^ 2 / (M * L * lam₀ * totalAgents N₁ N₂)) *
          (maxKappa κ + noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ)} := by
  have : IsProbabilityMeasure (trajStateMeasure μ₀ traj) :=
    isProbabilityMeasure_trajState hL htraj
  intro k_vec
  have hM1 : 1 ≤ M := hM
  have hL1 : 1 ≤ L := hL
  have hN1 : 1 ≤ totalAgents N₁ N₂ := by simp only [totalAgents_def]; omega
  have hnf := noiseFree_sample_error_confidence hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp hc
    (fun _ ↦ hlam₀) k_vec hindep hlaw hδ₀ hδ₁
  refine hnf.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hvar_eq := gpPosteriorVar_eq_krrKernelBias H hM1 hL1 hN1 hσ hlam₀
    (fun m ↦ Xdata m ω) pq hrStar
  have hker_eval :
      rkhsKernelExtendZero H pq rStar rStar -
        (krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
          (kernelTargetZdata H (fun m ↦ Xdata m ω) pq rStar) pq) ⟨rStar, hrStar⟩ =
      (k_vec - noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec) pq
        ⟨rStar, hrStar⟩ := by
    have h1 : rkhsKernelExtendZero H pq rStar rStar = (k_vec pq) ⟨rStar, hrStar⟩ := by
      rw [rkhsKernelExtendZero_of_mem H pq hrStar hrStar, rkhsKernel_def, inner_rkhsKer_left]
      dsimp only [k_vec]
      simp [kernelCrossTargetRKHS_def]
    have h2 : krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
          (kernelTargetZdata H (fun m ↦ Xdata m ω) pq rStar) =
        noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec := by
      rw [← empSamplingOp_kernelCrossTargetRKHS H (fun m ↦ Xdata m ω) pq hrStar,
        krrEstimator_def, noiseFreeKRREstimator_def, empNormalOp_def,
        ContinuousLinearMap.comp_apply]
    rw [h1, h2]
    change (RKHS.coeCLM ℝ (k_vec.ofLp pq)) ⟨rStar, hrStar⟩ -
        (RKHS.coeCLM ℝ ((noiseFreeKRREstimator (fun _ ↦ lam₀)
          (fun m ↦ Xdata m ω) k_vec).ofLp pq)) ⟨rStar, hrStar⟩ =
      (RKHS.coeCLM ℝ ((k_vec - noiseFreeKRREstimator (fun _ ↦ lam₀)
        (fun m ↦ Xdata m ω) k_vec).ofLp pq)) ⟨rStar, hrStar⟩
    rw [PiLp.sub_apply, map_sub]; rfl
  have hdiff_le :
      |rkhsKernelExtendZero H pq rStar rStar -
        (krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
          (kernelTargetZdata H (fun m ↦ Xdata m ω) pq rStar) pq) ⟨rStar, hrStar⟩| ≤
        maxKappa κ * (maxKappa κ +
          noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ) := by
    rw [hker_eval]
    have hpt :
        |(k_vec - noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec) pq
            ⟨rStar, hrStar⟩| ≤
          maxKappa κ *
            ‖k_vec - noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec‖ := by
      calc _ ≤ κ pq * ‖(k_vec -
                noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec) pq‖ :=
            abs_apply_le_kappa_mul_norm hκ pq _ ⟨rStar, hrStar⟩
        _ ≤ maxKappa κ * ‖k_vec -
              noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec‖ :=
            mul_le_mul (le_maxKappa κ pq) (PiLp.norm_apply_le _ pq) (norm_nonneg _)
              (maxKappa_nonneg hR hκ)
    have hnorm_tot :
        ‖k_vec - noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec‖ ≤
          maxKappa κ + noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ := by
      rw [norm_sub_rev]
      calc ‖noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec - k_vec‖
          ≤ ‖noiseFreeKRREstimator (fun _ ↦ lam₀) (fun m ↦ Xdata m ω) k_vec -
                popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) k_vec‖ +
              ‖popRegularizedEstimator hR hker_cont hκ hsupp (fun _ ↦ lam₀) k_vec - k_vec‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ + ‖k_vec‖ :=
            add_le_add hω
              (norm_popRegularizedEstimator_sub_self_le hR hker_cont hκ hsupp hlam₀ k_vec)
        _ ≤ noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ + maxKappa κ := by
            gcongr; exact norm_kernelCrossTargetRKHS_le hR hκ pq hrStar
        _ = maxKappa κ + noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ := add_comm _ _
    exact hpt.trans (mul_le_mul_of_nonneg_left hnorm_tot (maxKappa_nonneg hR hκ))
  rw [hvar_eq, abs_mul,
    abs_of_nonneg (div_nonneg (sq_nonneg σ) (by positivity))]
  calc (σ ^ 2 / (M * L * lam₀ * totalAgents N₁ N₂)) *
        |rkhsKernelExtendZero H pq rStar rStar -
          (krrEstimator (H := H) (fun _ ↦ lam₀) (fun m ↦ Xdata m ω)
            (kernelTargetZdata H (fun m ↦ Xdata m ω) pq rStar) pq) ⟨rStar, hrStar⟩|
      ≤ (σ ^ 2 / (M * L * lam₀ * totalAgents N₁ N₂)) *
          (maxKappa κ * (maxKappa κ +
            noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ)) :=
        mul_le_mul_of_nonneg_left hdiff_le (div_nonneg (sq_nonneg σ) (by positivity))
    _ = _ := by ring

/-- **Theorem B.5 (`\label{marginalpos}`, paper's `\sqrt{2}\kappa_{\max}` constant)**:
worst-case $L^\infty([0, R])$ bound on $|\mathrm{Var}(\phi_M^{pq}(r_*) \mid \mathbb{X}_M)|$
matching `main_file.tex:1802`. -/
theorem gpPosteriorVar_abs_confidence {M L : ℕ}
    (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hR : 0 ≤ R) (hM : 0 < M) (hL : 0 < L)
    (hker_cont : ∀ pq, Continuous (rkhsKer H pq))
    {κ : SpeciesPair → ℝ} (hκ : HasBoundedKernel H κ)
    {μ₀ : Measure (StateVec d N₁ N₂)} [IsProbabilityMeasure μ₀]
    {traj : Fin L → StateVec d N₁ N₂ → StateVec d N₁ N₂}
    (htraj : ∀ l, Measurable (traj l))
    (hsupp : ∀ᵐ X ∂(trajStateMeasure μ₀ traj), ∀ i i', pairDist X i i' ∈ Set.Icc (0 : ℝ) R)
    {c : SpeciesPair → ℝ} (hc : SatisfiesCoercivity H (trajStateMeasure μ₀ traj) c)
    {σ lam₀ : ℝ} (hσ : 0 < σ) (hlam₀ : 0 < lam₀)
    (pq : SpeciesPair) {rStar : ℝ} (hrStar : rStar ∈ Set.Icc (0 : ℝ) R)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xdata : Fin M → Ω → Fin L → StateVec d N₁ N₂}
    (hindep : iIndepFun Xdata P)
    (hlaw : ∀ m l, HasLaw (fun ω ↦ Xdata m ω l) (μ₀.map (traj l)) P)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    let k_vec := kernelCrossTargetRKHS H pq hrStar
    1 - δ ≤ P.real {ω |
      |gpPosteriorVar (scaledPriorKernel (N₁ := N₁) (N₂ := N₂) (M := M) (L := L) H σ lam₀)
          (fun m ↦ Xdata m ω) σ pq rStar| ≤
        (maxKappa κ * σ ^ 2 / (M * L * lam₀ * totalAgents N₁ N₂)) *
          (Real.sqrt 2 * maxKappa κ +
            noiseFreeSampleErrBound κ c R (fun _ ↦ lam₀) k_vec M δ)} := by
  have hsharp := gpPosteriorVar_abs_confidence_sharp hN₁ hN₂ hR hM hL hker_cont hκ htraj hsupp hc
    hσ hlam₀ pq hrStar hindep hlaw hδ₀ hδ₁
  refine hsharp.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hkmax : 0 ≤ maxKappa κ := maxKappa_nonneg hR hκ
  have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hpre : 0 ≤ maxKappa κ * σ ^ 2 / (M * L * lam₀ * totalAgents N₁ N₂) := by positivity
  refine hω.trans ?_
  gcongr
  nlinarith

end TheoremB5PosteriorVariance

end Papers.arxiv_2511_02053
