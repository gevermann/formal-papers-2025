module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_17697.ExponentialFamilyProp4

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Theorem `varlaptheorem` in Natural Exponential Families

This module formalizes the exponential-family specialization of Theorem `varlaptheorem`
(consistency and asymptotic efficiency on compact parameter subsets) from Section `sec:expfam`
(`thesis.tex`, L2138–2176) of Janis Keck, *Frequentist
Asymptotics of Variational Laplace* (`arXiv:2507.17697`), together with a non-vacuity witness on
a 1D Gaussian natural exponential family with standard Gaussian prior.

## Main declarations

* `Papers.arxiv_2507_17697.expFam_sampleScore_add_grad_klDiv_eq`: exact cancellation identity
  for `n⁻¹ • ∇ ∑ log p(y_i | θ) + ∇ D_KL(P_{θ₀} ‖ P_θ)` (Eq. L2144–2148).
* `Papers.arxiv_2507_17697.expFam_sampleMean_isLittleOP`,
  `Papers.arxiv_2507_17697.expFam_uniform_score_tendsto`: i.i.d. strong law for the sufficient
  statistic and uniform convergence of the score–KL gradient discrepancy on arbitrary interior sets
  (L2150).
* `Papers.arxiv_2507_17697.norm_vlRemainder_expFam_le_of_isCompact`: deterministic `O(n⁻¹)`
  bound on `vlRemainder` over compact interior sets under `C¹` prior Hessians and log-concavity
  (Eqs. L2161–2172).
* `Papers.arxiv_2507_17697.varlaptheorem_expFam_consistency`,
  `Papers.arxiv_2507_17697.varlaptheorem_expFam_consistency_of_mem_interior`: consistency of
  Variational Laplace in natural exponential families (L2150–2171).
* `Papers.arxiv_2507_17697.varlaptheorem_expFam_asymptotic_efficiency`,
  `Papers.arxiv_2507_17697.varlaptheorem_expFam_asymptotic_efficiency_of_mem_interior`:
  asymptotic efficiency of Variational Laplace in natural exponential families (L2172–2176).
* `Papers.arxiv_2507_17697.exists_expFam_vl_witness`: concrete 1D Gaussian non-vacuity witness
  jointly satisfying `varlaptheorem_expFam_consistency`,
  `varlaptheorem_expFam_asymptotic_efficiency`, and `prop4_expFam`.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`), Section `sec:expfam`:

* L2138–2176: `\fullref{varlaptheorem}` in exponential families
  (`expFam_sampleScore_add_grad_klDiv_eq`, `expFam_uniform_score_tendsto`,
  `norm_vlRemainder_expFam_le_of_isCompact`, `varlaptheorem_expFam_consistency`,
  `varlaptheorem_expFam_asymptotic_efficiency`).

## Source notes

* In Eq. L2146, `thesis.tex` writes `-\mathbb{E}_\theta[T]` on the right-hand side where the
  exact cancellation of `∇_\theta \ln p(y|\theta) = \bar{T} - E_\theta[T]` and
  `∇_\theta D_KL(P_{\theta_0} ‖ P_\theta) = E_\theta[T] - E_{\theta_0}[T]` yields
  `\bar{T} - E_{\theta_0}[T]`; `expFam_sampleScore_add_grad_klDiv_eq` proves the exact identity.
* For `1 ≤ n`, assuming `P_obs.real {ω | μ n ω ∉ interior Θ₀} → 0` accommodates real estimators
  whose finite-sample maximizers exit a fixed compact `Θ₀` with vanishing tail probability.

## Formalization Notes

None (in L2097 and L2163, `thesis.tex` writes `+` instead of `-` before `n⁻¹ H_π`, whereas
L2058–2061 and `GeneralVariationalLaplace.lean` use `S_k = -H_k⁻¹` with `H_k = -n Cov^k + H_π^k`;
both yield the same `O(n⁻¹)` remainder bound and asymptotic limit).
-/

public section

open Filter InformationTheory Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.Elementwise

namespace Papers.arxiv_2507_17697

/-! ### 1. Score–KL Cancellation and Uniform Score Convergence (L2144–2150) -/

section ScoreCancellation

/-- **Exponential-family score–KL cancellation** (Eq. L2144–2148): for `1 ≤ n` and interior
natural parameters `θ, θ₀`, `n⁻¹ • ∇_θ ∑_{i<n} log p(y_i | θ) + ∇_θ D_KL(P_{θ₀} ‖ P_θ)`
equals `n⁻¹ • ∑_{i<n} T(y_i) - E_{θ₀}[T]`, independent of `θ`. -/
theorem expFam_sampleScore_add_grad_klDiv_eq {ι Ω 𝓨 : Type*} [Fintype ι] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T)
    {θ₀ θ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T))
    (hθ : θ ∈ interior (expFamNatDomain ν T)) (Y : ℕ → Ω → 𝓨) {n : ℕ} (hn : 1 ≤ n)
    (ω : Ω) :
    (n : ℝ)⁻¹ • gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) θ +
        gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ =
      (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀ := by
  have hgrad_sum :
      gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) θ =
        ∑ i ∈ Finset.range n, (T (Y i ω) - expFamMean ν T θ) := by
    have hf : HasFDerivAt (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (∑ i ∈ Finset.range n, (T (Y i ω) - expFamMean ν T θ))) θ := by
      rw [map_sum]
      exact HasFDerivAt.fun_sum fun i _ ↦ (hasGradientAt_expFamLogLik hT (Y i ω) hθ).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient
  have hgrad_kl :
      gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ =
        expFamMean ν T θ - expFamMean ν T θ₀ :=
    (hasGradientAt_toReal_klDiv_expFamMeasure hT hθ₀ hθ).gradient
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hgrad_sum, hgrad_kl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  abel

/-- **Strong law of large numbers for the sufficient statistic**: for i.i.d. observations
`Y_i ~ expFamMeasure ν T θ₀` (`θ₀ ∈ interior Θ`), the empirical sufficient statistic satisfies
`n⁻¹ • ∑_{i<n} T(Y_i) - E_{θ₀}[T] = o_P(1)`. -/
theorem expFam_sampleMean_isLittleOP {ι Ω 𝓨 : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {ν : Measure 𝓨} {T : 𝓨 → EuclideanSpace ℝ ι}
    (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) {P_obs : Measure Ω}
    [IsProbabilityMeasure P_obs] {Y : ℕ → Ω → 𝓨} (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs) :
    IsLittleOP P_obs
      (fun n ω ↦ (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀) := by
  let X : ℕ → Ω → EuclideanSpace ℝ ι := fun i ω ↦ T (Y i ω)
  have hX_meas (i : ℕ) : AEStronglyMeasurable (X i) P_obs :=
    (hT.comp_aemeasurable (hY_law i).aemeasurable).aestronglyMeasurable
  have hX_int : Integrable (X 0) P_obs := by
    refine (integrable_map_measure hT.aestronglyMeasurable (hY_law 0).aemeasurable).mp ?_
    rw [(hY_law 0).map_eq]
    exact integrable_stat_expFamMeasure hT hθ₀
  have hX_mean : ∫ ω, X 0 ω ∂P_obs = expFamMean ν T θ₀ := by
    change ∫ ω, T (Y 0 ω) ∂P_obs = expFamMean ν T θ₀
    rw [← integral_map (hY_law 0).aemeasurable hT.aestronglyMeasurable, (hY_law 0).map_eq,
      expFamMean_eq_integral hT hθ₀]
  have hX_indep : Pairwise (fun i j ↦ X i ⟂ᵢ[P_obs] X j) := fun i j hij ↦
    (hY_indep.indepFun hij).comp hT hT
  have hX_ident (i : ℕ) : IdentDistrib (X i) (X 0) P_obs P_obs :=
    ⟨hT.comp_aemeasurable (hY_law i).aemeasurable, hT.comp_aemeasurable (hY_law 0).aemeasurable,
      by
        change P_obs.map (T ∘ Y i) = P_obs.map (T ∘ Y 0)
        rw [← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hY_law i).aemeasurable,
          ← AEMeasurable.map_map_of_aemeasurable hT.aemeasurable (hY_law 0).aemeasurable,
          (hY_law i).map_eq, (hY_law 0).map_eq]⟩
  have hae := strong_law_ae X hX_int hX_indep hX_ident
  rw [hX_mean] at hae
  refine isLittleOP_sub_const_of_ae_tendsto (fun n ↦ ?_) hae
  exact (Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦ hX_meas i).const_smul
    (n : ℝ)⁻¹

/-- **Uniform score convergence** on any subset `Θ₀ ⊆ interior (expFamNatDomain ν T)` (L2150):
by `expFam_sampleScore_add_grad_klDiv_eq` and `expFam_sampleMean_isLittleOP`, the supremum over
`θ ∈ Θ₀` vanishes in `P_obs`-probability. -/
theorem expFam_uniform_score_tendsto {ι Ω 𝓨 : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι}
    (hT : Measurable T) {θ₀ : EuclideanSpace ℝ ι}
    (hθ₀ : θ₀ ∈ interior (expFamNatDomain ν T)) {Θ₀ : Set (EuclideanSpace ℝ ι)}
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T)) {P_obs : Measure Ω}
    [IsProbabilityMeasure P_obs] {Y : ℕ → Ω → 𝓨} (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | ∃ θ ∈ Θ₀, δ ≤ ‖(n : ℝ)⁻¹ •
          gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) θ +
        gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ‖})
      atTop (𝓝 0) := by
  intro δ hδ
  have hmean := expFam_sampleMean_isLittleOP hT hθ₀ hY_indep hY_law δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hmean
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun ω ⟨θ, hθ, hle⟩ ↦ ?_
  change δ ≤ ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀‖
  rwa [← expFam_sampleScore_add_grad_klDiv_eq hT hθ₀ (hΘ₀_sub hθ) Y hn ω]

end ScoreCancellation

/-! ### 2. Uniform Remainder Bound on Compact Interior Sets (L2157–2172) -/

section RemainderBound

private lemma continuousOn_gradient_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {s : Set E} (hs : IsOpen s) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f s) : ContinuousOn (gradient f) s := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs] at hf
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (contDiffOn_zero.mp hf.2.2)

private lemma contDiffOn_matrix_entry_of_contDiffOn {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype κ] {s : Set E} {P : E → Matrix κ κ ℝ}
    (hP : ContDiffOn ℝ 1 P s) (p q : κ) : ContDiffOn ℝ 1 (fun θ ↦ P θ p q) s := by
  let eval : Matrix κ κ ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A p q
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  exact eval.contDiff.comp_contDiffOn hP

private lemma continuousOn_matrix_of_contDiffOn {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype κ] {s : Set E} {P : E → Matrix κ κ ℝ}
    (hP : ContDiffOn ℝ 1 P s) : ContinuousOn P s :=
  hP.continuousOn

private lemma hasGradientAt_blockTrace {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    {n : ℕ} (hn : 1 ≤ n) (k : J) {μ : EuclideanSpace ℝ ι}
    (hμ : μ ∈ interior (expFamNatDomain ν T)) :
    HasGradientAt
      (fun τ ↦ ((expFamBlockJointHess block ν T priorHess n k μ)⁻¹ *
        expFamBlockJointHess block ν T priorHess n k τ).trace)
      (∑ p : {a : ι // block a = k}, ∑ q : {a : ι // block a = k},
        ((expFamBlockCovMatrix block ν T k μ - (n : ℝ)⁻¹ • priorHess k μ)⁻¹ p q) •
          (gradient (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ -
            (n : ℝ)⁻¹ • gradient (fun τ ↦ priorHess k τ q p) μ))
      μ := by
  let A : EuclideanSpace ℝ ι → Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
    fun τ ↦ expFamBlockCovMatrix block ν T k τ - (n : ℝ)⁻¹ • priorHess k τ
  have heq : (fun τ ↦ ((expFamBlockJointHess block ν T priorHess n k μ)⁻¹ *
      expFamBlockJointHess block ν T priorHess n k τ).trace) =
      fun τ ↦ ∑ p, ∑ q, (A μ)⁻¹ p q *
        (expFamCovMatrix ν T τ q.1 p.1 - (n : ℝ)⁻¹ * priorHess k τ q p) := by
    ext τ
    rw [expFamBlockJointHess_inv_mul_eq_scaled block ν T priorHess hn k (hI_dom μ hμ)
      (hprior_conc k μ hμ), Matrix.trace]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [A]
  rw [heq, hasGradientAt_iff_hasFDerivAt, map_sum]
  refine HasFDerivAt.fun_sum fun p _ ↦ ?_
  rw [map_sum]
  refine HasFDerivAt.fun_sum fun q _ ↦ ?_
  have hcov_diff : DifferentiableAt ℝ (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ :=
    ((contDiffOn_expFamCovMatrix_apply hT q.1 p.1).differentiableOn one_ne_zero).differentiableAt
      (isOpen_interior.mem_nhds hμ)
  have hpri_diff : DifferentiableAt ℝ (fun τ ↦ priorHess k τ q p) μ :=
    ((contDiffOn_matrix_entry_of_contDiffOn (hprior k) q p).differentiableOn
      one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hμ)
  have hsub : HasFDerivAt
      (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1 - (n : ℝ)⁻¹ * priorHess k τ q p)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (gradient (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ -
          (n : ℝ)⁻¹ • gradient (fun τ ↦ priorHess k τ q p) μ)) μ := by
    rw [map_sub, map_smul]
    exact hcov_diff.hasGradientAt.hasFDerivAt.sub
      (hpri_diff.hasGradientAt.hasFDerivAt.const_mul (n : ℝ)⁻¹)
  rw [map_smul]
  exact hsub.const_mul ((A μ)⁻¹ p q)

private lemma exists_bound_inv_block_cov_sub_smul_priorHess {ι J 𝓨 : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T)) (k : J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ Θ₀, ∀ c ∈ Set.Icc (0 : ℝ) 1,
      ∀ p q : {a : ι // block a = k},
        |(expFamBlockCovMatrix block ν T k μ - c • priorHess k μ)⁻¹ p q| ≤ M := by
  let F : EuclideanSpace ℝ ι × ℝ → Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
    fun z ↦ expFamBlockCovMatrix block ν T k z.1 - z.2 • priorHess k z.1
  have hcov_cont :
      ContinuousOn (expFamBlockCovMatrix block ν T k) (interior (expFamNatDomain ν T)) :=
    continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b ↦ by
      simp_rw [expFamBlockCovMatrix_apply]
      exact (contDiffOn_expFamCovMatrix_apply hT a.1 b.1).continuousOn
  have hpri_cont : ContinuousOn (priorHess k) (interior (expFamNatDomain ν T)) :=
    continuousOn_matrix_of_contDiffOn (hprior k)
  have hF_cont : ContinuousOn (fun z ↦ (F z)⁻¹) (Θ₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro z hz
    have hμ : z.1 ∈ interior (expFamNatDomain ν T) := hΘ₀_sub hz.1
    have hpos : (F z).PosDef := by
      dsimp [F]; rw [sub_eq_add_neg, ← smul_neg]
      exact (posDef_expFamBlockCovMatrix block ν T k (hI_dom z.1 hμ)).add_posSemidef
        ((hprior_conc k z.1 hμ).smul hz.2.1)
    have hFz : ContinuousAt F z :=
      ((hcov_cont.continuousAt (isOpen_interior.mem_nhds hμ)).comp continuousAt_fst).sub
        (continuousAt_snd.smul
          ((hpri_cont.continuousAt (isOpen_interior.mem_nhds hμ)).comp continuousAt_fst))
    exact ((continuousAt_matrix_inv (F z)
      (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hpos.det_pos.ne')).comp
      hFz).continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (hΘ₀_compact.prod isCompact_Icc).bddAbove_image hF_cont.norm
  refine ⟨max M₀ 0, le_max_right _ _, fun μ hμ c hc p q ↦ ?_⟩
  have hle : ‖(F (μ, c))⁻¹‖ ≤ M₀ := hM₀ ⟨(μ, c), ⟨hμ, hc⟩, rfl⟩
  rw [← Real.norm_eq_abs]
  exact (Matrix.norm_apply_le_norm _).trans (hle.trans (le_max_left _ _))

private lemma exists_bound_grad_blockTrace_of_isCompact {ι J 𝓨 : Type*} [Fintype ι]
    [DecidableEq ι] [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T)) (k : J) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n ≥ 1, ∀ μ ∈ Θ₀,
      ‖gradient (fun τ ↦ ((expFamBlockJointHess block ν T priorHess n k μ)⁻¹ *
        expFamBlockJointHess block ν T priorHess n k τ).trace) μ‖ ≤ M := by
  classical
  obtain ⟨M_inv, hM_inv_nn, hM_inv⟩ :=
    exists_bound_inv_block_cov_sub_smul_priorHess hT block priorHess hprior hprior_conc hI_dom
      hΘ₀_compact hΘ₀_sub k
  have hcov_bd (p q : {a : ι // block a = k}) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ Θ₀, ‖gradient (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ‖ ≤ M := by
    have hc : ContinuousOn (fun μ ↦ ‖gradient (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ‖) Θ₀ :=
      ((continuousOn_gradient_expFamCovMatrix_apply hT q.1 p.1).mono hΘ₀_sub).norm
    obtain ⟨M₀, hM₀⟩ := hΘ₀_compact.bddAbove_image hc
    exact ⟨max M₀ 0, le_max_right _ _, fun μ hμ ↦ (hM₀ ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)⟩
  have hpri_bd (p q : {a : ι // block a = k}) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ μ ∈ Θ₀, ‖gradient (fun τ ↦ priorHess k τ q p) μ‖ ≤ M := by
    have hc : ContinuousOn (fun μ ↦ ‖gradient (fun τ ↦ priorHess k τ q p) μ‖) Θ₀ :=
      ((continuousOn_gradient_of_contDiffOn isOpen_interior
        (contDiffOn_matrix_entry_of_contDiffOn (hprior k) q p)).mono hΘ₀_sub).norm
    obtain ⟨M₀, hM₀⟩ := hΘ₀_compact.bddAbove_image hc
    exact ⟨max M₀ 0, le_max_right _ _, fun μ hμ ↦ (hM₀ ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)⟩
  choose M_cov hM_cov_nn hM_cov using hcov_bd
  choose M_pri hM_pri_nn hM_pri using hpri_bd
  let M : ℝ := ∑ p, ∑ q, M_inv * (M_cov p q + M_pri p q)
  refine ⟨M, Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg hM_inv_nn (add_nonneg (hM_cov_nn p q) (hM_pri_nn p q)),
    fun n hn μ hμ ↦ ?_⟩
  rw [(hasGradientAt_blockTrace hT block priorHess hprior hprior_conc hI_dom hn k
    (hΘ₀_sub hμ)).gradient]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
  have hinv_mem : (n : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr (Nat.cast_nonneg n), inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩
  have h1 := hM_inv μ hμ (n : ℝ)⁻¹ hinv_mem p q
  have h2 : ‖gradient (fun τ ↦ expFamCovMatrix ν T τ q.1 p.1) μ -
      (n : ℝ)⁻¹ • gradient (fun τ ↦ priorHess k τ q p) μ‖ ≤ M_cov p q + M_pri p q := by
    refine (norm_sub_le _ _).trans (add_le_add (hM_cov p q μ hμ) ?_)
    rw [norm_smul, Real.norm_of_nonneg hinv_mem.1]
    exact (mul_le_mul_of_nonneg_right hinv_mem.2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using hM_pri p q μ hμ)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul h1 h2 (norm_nonneg _) hM_inv_nn

/-- **Uniform `O(n⁻¹)` remainder bound** on compact interior sets `Θ₀` (Eqs. L2161–2172):
under `C¹` `logPrior`, `C¹` `priorHess`, log-concavity, and positive definiteness of
`expFamCovMatrix`, `‖vlRemainder block logPrior (expFamBlockJointHess ... n) n μ‖ ≤ C / n`
uniformly for `μ ∈ Θ₀` and `1 ≤ n`. -/
theorem norm_vlRemainder_expFam_le_of_isCompact {ι J 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 1 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n ≥ 1, ∀ μ ∈ Θ₀,
      ‖vlRemainder block logPrior (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        n μ‖ ≤ C / (n : ℝ) := by
  have hlogPrior_cont : ContinuousOn (fun μ ↦ ‖gradient logPrior μ‖) Θ₀ :=
    ((continuousOn_gradient_of_contDiffOn isOpen_interior hlogPrior).mono hΘ₀_sub).norm
  obtain ⟨M₀_π, hM₀_π⟩ := hΘ₀_compact.bddAbove_image hlogPrior_cont
  let M_π : ℝ := max M₀_π 0
  have hM_π_nn : 0 ≤ M_π := le_max_right _ _
  have hM_π (μ : EuclideanSpace ℝ ι) (hμ : μ ∈ Θ₀) : ‖gradient logPrior μ‖ ≤ M_π :=
    (hM₀_π ⟨μ, hμ, rfl⟩).trans (le_max_left _ _)
  have htr_bd (k : J) :=
    exists_bound_grad_blockTrace_of_isCompact hT block priorHess hprior hprior_conc hI_dom
      hΘ₀_compact hΘ₀_sub k
  choose M_tr hM_tr_nn hM_tr using htr_bd
  let B : ℝ := M_π + 2⁻¹ * ∑ k : J, M_tr k
  have hB_nn : 0 ≤ B := add_nonneg hM_π_nn (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ hM_tr_nn k))
  let C : ℝ := √(Fintype.card ι : ℝ) * B
  refine ⟨C, by positivity, fun n hn μ hμ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcoord (a : ι) :
      |vlRemainder block logPrior (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        n μ a| ≤ B / (n : ℝ) := by
    rw [vlRemainder_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
      div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr hn_pos)]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ a).trans (hM_π μ hμ)
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hM_tr_nn k)
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ a).trans (hM_tr k n hn μ hμ)
  rw [EuclideanSpace.norm_eq]
  have hsum_le : ∑ a : ι,
      ‖vlRemainder block logPrior (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        n μ a‖ ^ 2 ≤ (Fintype.card ι : ℝ) * (B / (n : ℝ)) ^ 2 := by
    calc ∑ a : ι, ‖vlRemainder block logPrior
          (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n μ a‖ ^ 2
        ≤ ∑ _a : ι, (B / (n : ℝ)) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
      _ = (Fintype.card ι : ℝ) * (B / (n : ℝ)) ^ 2 := by simp
  calc √(∑ a : ι, ‖vlRemainder block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n μ a‖ ^ 2)
      ≤ √((Fintype.card ι : ℝ) * (B / (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = √(Fintype.card ι : ℝ) * (B / (n : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (div_nonneg hB_nn hn_pos.le)]
    _ = C / (n : ℝ) := by dsimp [C]; ring

end RemainderBound

/-! ### 3. Theorem `varlaptheorem` in Natural Exponential Families (L2150–2176) -/

section VarLapTheoremExpFam

private lemma expFam_vl_localMax_eq_remainder {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 1 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    (hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef)
    (Y : ℕ → Ω → 𝓨) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) {μ_val : EuclideanSpace ℝ ι}
    (hμ_int : μ_val ∈ interior (expFamNatDomain ν T))
    (hmax : ∀ j : J,
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) μ_val j) μ_val) :
    (n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) μ_val =
      vlRemainder block logPrior (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        n μ_val := by
  refine grad_logLik_eq_vlRemainder_of_isLocalMax block logPrior
    (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
    (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) n ?_ ?_ ?_ hmax
  · exact DifferentiableAt.fun_sum fun i _ ↦
      (hasGradientAt_expFamLogLik hT (Y i ω) hμ_int).differentiableAt
  · exact (hlogPrior.differentiableOn one_ne_zero).differentiableAt
      (isOpen_interior.mem_nhds hμ_int)
  · intro k
    exact (hasGradientAt_blockTrace hT block priorHess hprior hprior_conc hI_dom hn k
      hμ_int).differentiableAt

/-- **Theorem `varlaptheorem` in natural exponential families, Part 1 (Consistency)**
(L2150–2171): on a compact identifiable subset `Θ₀ ⊆ interior (expFamNatDomain ν T)` with
`θ₀ ∈ interior Θ₀`, i.i.d. observations `Y_i ~ expFamMeasure ν T θ₀`, `C³` log-prior `logPrior`,
`C¹` log-concave prior block Hessians `priorHess`, and coordinatewise local maximizers `μ^{(n)}`
satisfying `P_obs {μ^{(n)} ∉ interior Θ₀} → 0`, we have `μ^{(n)} - θ₀ = o_P(1)`. -/
theorem varlaptheorem_expFam_consistency {ι J Ω 𝓨 : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T)
    (block : ι → J) (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T))
    {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior Θ₀)
    (hident : ∀ θ ∈ Θ₀, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀)
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs] {Y : ℕ → Ω → 𝓨}
    (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι}
    (hμ_mem : Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ₀}) atTop (𝓝 0))
    (hμ_max : ∀ (n : ℕ) ω, μ n ω ∈ interior Θ₀ → ∀ j : J,
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω)) :
    IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) := by
  have hθ₀_dom : θ₀ ∈ interior (expFamNatDomain ν T) := hΘ₀_sub (interior_subset hθ₀)
  have hI₀ : (expFamCovMatrix ν T θ₀).PosDef :=
    posDef_expFamCovMatrix_of_identifiable hT isOpen_interior hθ₀
      (interior_subset.trans hΘ₀_sub) fun θ hθ ↦ hident θ (interior_subset hθ)
  have hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef :=
    fun θ hθ ↦ posDef_expFamCovMatrix_of_posDef hT hθ₀_dom hθ hI₀
  have hlogPrior1 : ContDiffOn ℝ 1 logPrior (interior (expFamNatDomain ν T)) :=
    hlogPrior.of_le (mod_cast (by norm_num : (1 : ℕ) ≤ 3))
  obtain ⟨C, _, hC_bd⟩ := norm_vlRemainder_expFam_le_of_isCompact hT block logPrior hlogPrior1
    priorHess hprior hprior_conc hI_dom hΘ₀_compact hΘ₀_sub
  have hsep := wellSeparated_gradient_klDiv_expFamMeasure_of_compact hT hΘ₀_compact
    (interior_subset hθ₀) hΘ₀_sub hident
  have hunif := expFam_uniform_score_tendsto hT hθ₀_dom hΘ₀_sub hY_indep hY_law
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hsep ε hε
  have hev_C : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ C / (n : ℝ) < δ / 2 := by
    have ht := (tendsto_const_nhds (x := C)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds (half_pos hδ_pos)))
  have hsum_tend : Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ₀} + P_obs.real
      {ω | ∃ θ ∈ Θ₀, δ / 2 ≤ ‖(n : ℝ)⁻¹ •
          gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) θ +
        gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using hμ_mem.add (hunif (δ / 2) (half_pos hδ_pos))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum_tend
  filter_upwards [hev_C] with n ⟨hn1, hnC⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  by_cases hmem : μ n ω ∈ interior Θ₀
  · right
    refine ⟨μ n ω, interior_subset hmem, ?_⟩
    have hfixed := expFam_vl_localMax_eq_remainder hT block logPrior hlogPrior1 priorHess hprior
      hprior_conc hI_dom Y hn1 ω (hΘ₀_sub (interior_subset hmem)) (hμ_max n ω hmem)
    have hR_lt : ‖(n : ℝ)⁻¹ •
        gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) (μ n ω)‖ < δ / 2 := by
      rw [hfixed]
      exact (hC_bd n hn1 (μ n ω) (interior_subset hmem)).trans_lt hnC
    have hsep_le := hδ (μ n ω) (interior_subset hmem) hω
    have htri :
        ‖-gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
            (μ n ω)‖ ≤
          ‖(n : ℝ)⁻¹ •
              gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) (μ n ω) +
            gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
              (μ n ω)‖ +
          ‖(n : ℝ)⁻¹ •
              gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) (μ n ω)‖ := by
      rw [norm_neg]
      simpa only [add_sub_cancel_left] using norm_sub_le
        ((n : ℝ)⁻¹ •
            gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) (μ n ω) +
          gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
            (μ n ω))
        ((n : ℝ)⁻¹ •
            gradient (fun τ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) (μ n ω))
    linarith
  · exact Or.inl hmem

/-- Convenience specialization of `varlaptheorem_expFam_consistency` when `μ n ω ∈ interior Θ₀`
everywhere. -/
theorem varlaptheorem_expFam_consistency_of_mem_interior {ι J Ω 𝓨 : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype J] [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace 𝓨]
    {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T)
    (block : ι → J) (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T))
    {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior Θ₀)
    (hident : ∀ θ ∈ Θ₀, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀)
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs] {Y : ℕ → Ω → 𝓨}
    (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι} (hμ_mem : ∀ n ω, μ n ω ∈ interior Θ₀)
    (hμ_max : ∀ (n : ℕ) ω (j : J),
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω)) :
    IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) :=
  varlaptheorem_expFam_consistency hT block logPrior hlogPrior priorHess hprior hprior_conc
    hΘ₀_compact hΘ₀_sub hθ₀ hident hY_indep hY_law
    (by
      have hemp (n : ℕ) : {ω : Ω | μ n ω ∉ interior Θ₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hnot ↦ hnot (hμ_mem n ω)
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds)
    fun n ω _ j ↦ hμ_max n ω j

/-- **Theorem `varlaptheorem` in natural exponential families, Part 2 (Asymptotic Efficiency)**
(L2172–2176): under the hypotheses of `varlaptheorem_expFam_consistency` and `AEMeasurable`
estimators `μ^{(n)}`, `√n • (μ^{(n)} - θ₀)` converges in distribution to
`multivariateGaussian 0 (expFamCovMatrix ν T θ₀)⁻¹`. -/
theorem varlaptheorem_expFam_asymptotic_efficiency {ι J Ω Ω' 𝓨 : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype J] [DecidableEq J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν] {T : 𝓨 → EuclideanSpace ℝ ι}
    (hT : Measurable T) (block : ι → J) (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T))
    {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior Θ₀)
    (hident : ∀ θ ∈ Θ₀, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀)
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → 𝓨} (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι} (hμ_meas : ∀ n, AEMeasurable (μ n) P_obs)
    (hμ_mem : Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ₀}) atTop (𝓝 0))
    (hμ_max : ∀ (n : ℕ) ω, μ n ω ∈ interior Θ₀ → ∀ j : J,
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω))
    {W : Ω' → EuclideanSpace ℝ ι}
    (hW : HasLaw W (multivariateGaussian 0 (expFamCovMatrix ν T θ₀)⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop W
      (fun _ ↦ P_obs) P' := by
  classical
  have hθ₀_dom : θ₀ ∈ interior (expFamNatDomain ν T) := hΘ₀_sub (interior_subset hθ₀)
  have hI₀ : (expFamCovMatrix ν T θ₀).PosDef :=
    posDef_expFamCovMatrix_of_identifiable hT isOpen_interior hθ₀
      (interior_subset.trans hΘ₀_sub) fun θ hθ ↦ hident θ (interior_subset hθ)
  have hI_dom : ∀ θ ∈ interior (expFamNatDomain ν T), (expFamCovMatrix ν T θ).PosDef :=
    fun θ hθ ↦ posDef_expFamCovMatrix_of_posDef hT hθ₀_dom hθ hI₀
  have hlogPrior1 : ContDiffOn ℝ 1 logPrior (interior (expFamNatDomain ν T)) :=
    hlogPrior.of_le (mod_cast (by norm_num : (1 : ℕ) ≤ 3))
  obtain ⟨C, _, hC_bd⟩ := norm_vlRemainder_expFam_le_of_isCompact hT block logPrior hlogPrior1
    priorHess hprior hprior_conc hI_dom hΘ₀_compact hΘ₀_sub
  have hμ_cons := varlaptheorem_expFam_consistency hT block logPrior hlogPrior priorHess hprior
    hprior_conc hΘ₀_compact hΘ₀_sub hθ₀ hident hY_indep hY_law hμ_mem hμ_max
  have hscore_meas : Measurable (fun y ↦ gradient (expFamLogLik ν T y) θ₀) := by
    rw [show (fun y ↦ gradient (expFamLogLik ν T y) θ₀) = fun y ↦ T y - expFamMean ν T θ₀ from
      funext fun y ↦ gradient_expFamLogLik_eq hT y hθ₀_dom]
    exact hT.sub measurable_const
  have hscore_Lp : MemLp (fun ω ↦ gradient (expFamLogLik ν T (Y 0 ω)) θ₀) 2 P_obs := by
    rw [show (fun ω ↦ gradient (expFamLogLik ν T (Y 0 ω)) θ₀) =
        fun ω ↦ T (Y 0 ω) - expFamMean ν T θ₀ from
      funext fun ω ↦ gradient_expFamLogLik_eq hT (Y 0 ω) hθ₀_dom]
    have hT0 : MemLp (fun ω ↦ T (Y 0 ω)) 2 P_obs := by
      refine (memLp_map_measure_iff hT.aestronglyMeasurable (hY_law 0).aemeasurable).mp ?_
      rw [(hY_law 0).map_eq]
      exact memLp_two_stat_expFamMeasure hT hθ₀_dom
    exact hT0.sub (memLp_const _)
  have hscore_mean : ∫ ω, gradient (expFamLogLik ν T (Y 0 ω)) θ₀ ∂P_obs = 0 := by
    rw [← integral_map (hY_law 0).aemeasurable hscore_meas.aestronglyMeasurable,
      (hY_law 0).map_eq]
    exact integral_gradient_expFamLogLik_eq_zero hT hθ₀_dom
  have hcov_eq :
      TauCeti.covMatrix (P_obs.map (fun ω ↦ gradient (expFamLogLik ν T (Y 0 ω)) θ₀)) =
        expFamCovMatrix ν T θ₀ := by
    change TauCeti.covMatrix (P_obs.map ((fun y ↦ gradient (expFamLogLik ν T y) θ₀) ∘ Y 0)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hscore_meas.aemeasurable (hY_law 0).aemeasurable,
      (hY_law 0).map_eq]
    exact covMatrix_gradient_expFamLogLik_eq hT hθ₀_dom
  have hkl_eq : ∃ c : ℝ,
      (fun θ' ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T θ')).toReal) =ᶠ[𝓝 θ₀]
        fun θ' ↦ c - ∫ y, expFamLogLik ν T y θ' ∂expFamMeasure ν T θ₀ := by
    refine ⟨⟪θ₀, expFamMean ν T θ₀⟫_ℝ - expFamCumulant ν T θ₀, ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hθ₀_dom] with θ' hθ'
    have _ := isProbabilityMeasure_expFamMeasure (interior_subset hθ₀_dom)
    have h_int : ∫ y, expFamLogLik ν T y θ' ∂expFamMeasure ν T θ₀ =
        ⟪θ', expFamMean ν T θ₀⟫_ℝ - expFamCumulant ν T θ' := by
      rw [show (fun y ↦ expFamLogLik ν T y θ') =
          fun y ↦ ⟪θ', T y⟫_ℝ - expFamCumulant ν T θ' from
        funext (expFamLogLik_eq_inner_sub_cumulant (interior_subset hθ'))]
      have h_in : Integrable (fun y ↦ ⟪θ', T y⟫_ℝ) (expFamMeasure ν T θ₀) :=
        (innerSL ℝ θ').integrable_comp (integrable_stat_expFamMeasure hT hθ₀_dom)
      rw [integral_sub h_in (integrable_const _), integral_const, probReal_univ, one_smul,
        integral_inner (integrable_stat_expFamMeasure hT hθ₀_dom),
        ← expFamMean_eq_integral hT hθ₀_dom]
    rw [h_int, toReal_klDiv_expFamMeasure_eq_cumulant hT hθ₀_dom (interior_subset hθ'),
      inner_sub_left]
    ring
  have hKL_deriv : HasFDerivAt
      (fun θ ↦ -gradient (fun τ ↦
        (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal) θ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-expFamCovMatrix ν T θ₀)) θ₀ := by
    have hd := (hasFDerivAt_gradient_toReal_klDiv_expFamMeasure hT hθ₀_dom hθ₀_dom).neg
    rwa [← map_neg] at hd
  have hR_rate : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | μ n ω ∈ interior Θ₀ ∧ ε ≤ ‖√(n : ℝ) • vlRemainder block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n (μ n ω)‖})
      atTop (𝓝 0) := by
    intro ε hε
    have hev_sqrt : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ C / √(n : ℝ) < ε := by
      have ht := (tendsto_const_nhds (x := C)).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      exact (eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds hε))
    refine tendsto_const_nhds.congr' (hev_sqrt.mono fun n ⟨hn1, hnC⟩ ↦ ?_)
    have hemp : {ω : Ω | μ n ω ∈ interior Θ₀ ∧ ε ≤ ‖√(n : ℝ) • vlRemainder block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n (μ n ω)‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨hmem, hle⟩ ↦ ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnorm_le : ‖√(n : ℝ) • vlRemainder block logPrior
          (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n (μ n ω)‖ ≤
          C / √(n : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        calc √(n : ℝ) * ‖vlRemainder block logPrior
              (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) n (μ n ω)‖
            ≤ √(n : ℝ) * (C / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left (hC_bd n hn1 (μ n ω) (interior_subset hmem))
                (Real.sqrt_nonneg _)
          _ = C / √(n : ℝ) := by
              calc √(n : ℝ) * (C / (n : ℝ)) = √(n : ℝ) * (C / (√(n : ℝ) * √(n : ℝ))) := by
                    rw [Real.mul_self_sqrt hn_pos.le]
                _ = C / √(n : ℝ) := by field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      exact not_lt_of_ge hle (hnorm_le.trans_lt hnC)
    dsimp only; rw [hemp, measureReal_empty]
  have hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ P_obs.real
      {ω | μ n ω ∈ interior Θ₀ ∧ ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, expFamLogLik ν T (Y k ω) θ)
              (μ n ω) +
            gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
              (μ n ω)) -
          ((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, expFamLogLik ν T (Y k ω) θ) θ₀ +
            gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
              θ₀)‖}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hemp : {ω : Ω | μ n ω ∈ interior Θ₀ ∧ ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) ≤
        ‖((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, expFamLogLik ν T (Y k ω) θ)
              (μ n ω) +
            gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
              (μ n ω)) -
          ((n : ℝ)⁻¹ • gradient (fun θ ↦ ∑ k ∈ Finset.range n, expFamLogLik ν T (Y k ω) θ) θ₀ +
            gradient (fun τ ↦ (klDiv (expFamMeasure ν T θ₀) (expFamMeasure ν T τ)).toReal)
              θ₀)‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω ⟨hmem, hle⟩ ↦ ?_
      have hmem_dom : μ n ω ∈ interior (expFamNatDomain ν T) := hΘ₀_sub (interior_subset hmem)
      rw [expFam_sampleScore_add_grad_klDiv_eq hT hθ₀_dom hmem_dom Y hn1 ω,
        expFam_sampleScore_add_grad_klDiv_eq hT hθ₀_dom hθ₀_dom Y hn1 ω, sub_self, norm_zero]
        at hle
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hpos : 0 < ε * ((√(n : ℝ))⁻¹ + ‖μ n ω - θ₀‖) :=
        mul_pos hε (add_pos_of_pos_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr hn_pos))
          (norm_nonneg _))
      linarith
    dsimp only; rw [hemp, measureReal_empty]
  refine varlaptheorem_asymptotic_efficiency_of_eventually_interior block (expFamMeasure ν T) Θ₀ θ₀
    (expFamLogLik ν T) logPrior (fun n _ k θ ↦ expFamBlockJointHess block ν T priorHess n k θ) Y μ
    hY_indep (fun k ↦ (hY_law k).identDistrib (hY_law 0)) (hY_law 0) hscore_meas hscore_Lp
    hscore_mean (fun k ω ↦ (hasGradientAt_expFamLogLik hT (Y k ω) hθ₀_dom).differentiableAt)
    hcov_eq.symm hI₀ hkl_eq (hasGradientAt_integral_expFamLogLik hT hθ₀_dom hθ₀_dom) hKL_deriv
    hμ_meas hμ_cons hμ_mem ?_ ?_ ?_ hμ_max hR_rate hequicont hW
  · exact fun n ω hmem ↦ DifferentiableAt.fun_sum fun i _ ↦
      (hasGradientAt_expFamLogLik hT (Y i ω) (hΘ₀_sub (interior_subset hmem))).differentiableAt
  · exact fun n ω hmem ↦ (hlogPrior1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_interior.mem_nhds (hΘ₀_sub (interior_subset hmem)))
  · intro n ω hmem k
    have hmem_dom : μ n ω ∈ interior (expFamNatDomain ν T) := hΘ₀_sub (interior_subset hmem)
    let A : Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ :=
      (expFamBlockJointHess block ν T priorHess n k (μ n ω))⁻¹
    have htr_eq : (fun θ ↦ (A * expFamBlockJointHess block ν T priorHess n k θ).trace) =
        fun θ ↦ ∑ p : {a : ι // block a = k}, ∑ q : {a : ι // block a = k},
          A p q * (-(n : ℝ) * expFamCovMatrix ν T θ q.1 p.1 + priorHess k θ q p) := by
      ext θ
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp [expFamBlockJointHess_apply, expFamBlockCovMatrix_apply]
    rw [htr_eq]
    refine DifferentiableAt.fun_sum fun p _ ↦ DifferentiableAt.fun_sum fun q _ ↦ ?_
    have hcov_diff : DifferentiableAt ℝ (fun θ ↦ expFamCovMatrix ν T θ q.1 p.1) (μ n ω) :=
      ((contDiffOn_expFamCovMatrix_apply hT q.1 p.1).differentiableOn one_ne_zero).differentiableAt
        (isOpen_interior.mem_nhds hmem_dom)
    have hpri_diff : DifferentiableAt ℝ (fun θ ↦ priorHess k θ q p) (μ n ω) :=
      ((contDiffOn_matrix_entry_of_contDiffOn (hprior k) q p).differentiableOn
        one_ne_zero).differentiableAt (isOpen_interior.mem_nhds hmem_dom)
    exact ((hcov_diff.const_mul (-(n : ℝ))).add hpri_diff).const_mul (A p q)

/-- Convenience specialization of `varlaptheorem_expFam_asymptotic_efficiency` when
`μ n ω ∈ interior Θ₀` everywhere. -/
theorem varlaptheorem_expFam_asymptotic_efficiency_of_mem_interior {ι J Ω Ω' 𝓨 : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace 𝓨] {ν : Measure 𝓨} [NeZero ν]
    {T : 𝓨 → EuclideanSpace ℝ ι} (hT : Measurable T) (block : ι → J)
    (logPrior : EuclideanSpace ℝ ι → ℝ)
    (hlogPrior : ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)))
    (priorHess : (k : J) → EuclideanSpace ℝ ι →
      Matrix {a : ι // block a = k} {a : ι // block a = k} ℝ)
    (hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)))
    (hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef)
    {Θ₀ : Set (EuclideanSpace ℝ ι)} (hΘ₀_compact : IsCompact Θ₀)
    (hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T))
    {θ₀ : EuclideanSpace ℝ ι} (hθ₀ : θ₀ ∈ interior Θ₀)
    (hident : ∀ θ ∈ Θ₀, θ ≠ θ₀ → expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀)
    {P_obs : Measure Ω} [IsProbabilityMeasure P_obs]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : ℕ → Ω → 𝓨} (hY_indep : iIndepFun Y P_obs)
    (hY_law : ∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs)
    {μ : ℕ → Ω → EuclideanSpace ℝ ι} (hμ_meas : ∀ n, AEMeasurable (μ n) P_obs)
    (hμ_mem : ∀ n ω, μ n ω ∈ interior Θ₀)
    (hμ_max : ∀ (n : ℕ) ω (j : J),
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω))
    {W : Ω' → EuclideanSpace ℝ ι}
    (hW : HasLaw W (multivariateGaussian 0 (expFamCovMatrix ν T θ₀)⁻¹) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop W
      (fun _ ↦ P_obs) P' :=
  varlaptheorem_expFam_asymptotic_efficiency hT block logPrior hlogPrior priorHess hprior
    hprior_conc hΘ₀_compact hΘ₀_sub hθ₀ hident hY_indep hY_law hμ_meas
    (by
      have hemp (n : ℕ) : {ω : Ω | μ n ω ∉ interior Θ₀} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hnot ↦ hnot (hμ_mem n ω)
      simp_rw [hemp, measureReal_empty]
      exact tendsto_const_nhds)
    (fun n ω _ j ↦ hμ_max n ω j) hW

end VarLapTheoremExpFam

/-! ### 4. Concrete Non-Vacuity Witness on 1D Gaussian Exponential Family -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness**: on the 1D standard Gaussian natural exponential
family `ν = gaussianReal 0 1` with `T y = (y)` (`ι = Fin 1`, `J = Fin 1`), compact neighborhood
`Θ₀ = closedBall 0 1`, `θ₀ = 0`, standard Gaussian prior `logPrior θ = -2⁻¹ * (θ 0)^2`
(`priorHess = -1`), i.i.d. observations `Y_i(ω) = ω i` under `infinitePi`, and exact posterior
mode `μ^{(n)} = (n + 1)⁻¹ • ∑_{i < n} T(ω i)`, all hypotheses and conclusions of
`varlaptheorem_expFam_consistency`, `varlaptheorem_expFam_asymptotic_efficiency`, and
`prop4_expFam` hold simultaneously. -/
theorem exists_expFam_vl_witness :
    let block : Fin 1 → Fin 1 := fun _ ↦ 0
    let ν : Measure ℝ := gaussianReal 0 1
    let T : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    let Θ₀ : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let θ₀ : EuclideanSpace ℝ (Fin 1) := 0
    let logPrior : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ -2⁻¹ * (θ 0) ^ 2
    let priorHess : (k : Fin 1) → EuclideanSpace ℝ (Fin 1) →
        Matrix {a : Fin 1 // block a = k} {a : Fin 1 // block a = k} ℝ :=
      fun _ _ ↦ -1
    let P_obs : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
    let Y : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let μ : ℕ → (ℕ → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun n ω ↦ ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range n, T (ω i)
    IsCompact Θ₀ ∧ Θ₀ ⊆ interior (expFamNatDomain ν T) ∧ θ₀ ∈ interior Θ₀ ∧
      (∀ θ ∈ interior (expFamNatDomain ν T), θ ≠ θ₀ →
        expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀) ∧
      ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)) ∧
      (∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T))) ∧
      (∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef) ∧
      iIndepFun Y P_obs ∧ (∀ i, HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs) ∧
      (∀ n, AEMeasurable (μ n) P_obs) ∧
      Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ₀}) atTop (𝓝 0) ∧
      (∀ n ω (j : Fin 1), IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω)) ∧
      IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop
        (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P_obs)
        (multivariateGaussian 0 (expFamCovMatrix ν T θ₀)⁻¹) ∧
      (∀ θ' ∈ interior (expFamNatDomain ν T),
        IsLittleOP P_obs (fun n ω ↦ μ n ω - θ') → θ' = θ₀) := by
  intro block ν T Θ₀ θ₀ logPrior priorHess P_obs Y μ
  have _ : IsProbabilityMeasure ν := inferInstance
  have _ : IsProbabilityMeasure P_obs := inferInstance
  have hT_cont : Continuous T :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
  have hT : Measurable T := hT_cont.measurable
  have hdom_univ : expFamNatDomain ν T = Set.univ := by
    ext θ; simp only [mem_expFamNatDomain_iff, Set.mem_univ, iff_true]
    have h_eq : (fun y : ℝ ↦ Real.exp ⟪θ, T y⟫_ℝ) = fun y ↦ Real.exp (θ 0 * y) := by
      ext y; simp [T, PiLp.inner_apply, mul_comm]
    rw [h_eq]
    exact integrable_exp_mul_gaussianReal (θ 0)
  have hint_univ : interior (expFamNatDomain ν T) = Set.univ := by
    rw [hdom_univ, interior_univ]
  have hcum (θ : EuclideanSpace ℝ (Fin 1)) : expFamCumulant ν T θ = (θ 0) ^ 2 / 2 := by
    rw [expFamCumulant_def]
    have h_eq : (fun y : ℝ ↦ Real.exp ⟪θ, T y⟫_ℝ) = fun y ↦ Real.exp (θ 0 * y) := by
      ext y; simp [T, PiLp.inner_apply, mul_comm]
    rw [h_eq]
    have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (θ 0)
    simp only [mgf, zero_mul, NNReal.coe_one, one_mul, zero_add] at hmgf
    rw [hmgf, Real.log_exp]
  have hmean (θ : EuclideanSpace ℝ (Fin 1)) : expFamMean ν T θ = θ := by
    have hgrad_quad : HasGradientAt (fun τ : EuclideanSpace ℝ (Fin 1) ↦ (τ 0) ^ 2 / 2) θ θ := by
      have hp : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 1) ↦ τ 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
      have hsq : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 1) ↦ (τ 0) ^ 2 / 2)
          ((θ 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) θ := by
        convert ((hp.pow 2).mul_const (2⁻¹ : ℝ)) using 1
        · ext τ; simp [div_eq_mul_inv]
        · ext v; simp; ring
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hsq.congr_fderiv ?_
      ext v
      simp [PiLp.inner_apply, mul_comm]
    have hgrad_cum := hasGradientAt_expFamCumulant hT (ν := ν) (θ := θ)
      (by rw [hint_univ]; trivial)
    rw [show expFamCumulant ν T = fun τ ↦ (τ 0) ^ 2 / 2 from funext hcum] at hgrad_cum
    exact hgrad_cum.unique hgrad_quad
  have hident : ∀ θ ∈ interior (expFamNatDomain ν T), θ ≠ θ₀ →
      expFamMeasure ν T θ ≠ expFamMeasure ν T θ₀ := fun θ _ hne heq ↦ by
    apply hne
    calc θ = expFamMean ν T θ := (hmean θ).symm
      _ = expFamMean ν T θ₀ := by rw [expFamMean_def, expFamMean_def, heq]
      _ = θ₀ := hmean θ₀
  have hΘ₀_compact : IsCompact Θ₀ := isCompact_closedBall _ _
  have hΘ₀_sub : Θ₀ ⊆ interior (expFamNatDomain ν T) := by rw [hint_univ]; exact Set.subset_univ _
  have hθ₀_int : θ₀ ∈ interior Θ₀ :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)
  have hlogPrior : ContDiffOn ℝ 3 logPrior (interior (expFamNatDomain ν T)) := by
    have hc : ContDiff ℝ 3 logPrior := by
      rw [show logPrior = fun θ : EuclideanSpace ℝ (Fin 1) ↦
          -2⁻¹ * ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) θ) ^ 2 from rfl]
      fun_prop
    exact hc.contDiffOn
  have hprior : ∀ k, ContDiffOn ℝ 1 (priorHess k) (interior (expFamNatDomain ν T)) :=
    fun _ ↦ contDiffOn_const
  have hprior_conc : ∀ k, ∀ θ ∈ interior (expFamNatDomain ν T), (-priorHess k θ).PosSemidef :=
    fun _ _ _ ↦ by
      change (-(-1 : Matrix _ _ ℝ)).PosSemidef
      rw [neg_neg]
      exact Matrix.PosDef.one.posSemidef
  have hY_indep : iIndepFun Y P_obs := by
    dsimp only [Y, P_obs]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ gaussianReal 0 1)
  have hY_law (i : ℕ) : HasLaw (Y i) (expFamMeasure ν T θ₀) P_obs := by
    refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
    change P_obs.map (fun ω : ℕ → ℝ ↦ ω i) = expFamMeasure ν T 0
    rw [Measure.infinitePi_map_eval _ i, expFamMeasure_zero]
  have hμ_meas (n : ℕ) : AEMeasurable (μ n) P_obs := by
    refine Measurable.aemeasurable ?_
    exact (Finset.measurable_sum (Finset.range n) fun i _ ↦
      hT.comp (measurable_pi_apply i)).const_smul ((n : ℝ) + 1)⁻¹
  have hmean_op : IsLittleOP P_obs
      (fun n ω ↦ (n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀) :=
    expFam_sampleMean_isLittleOP hT (by rw [hint_univ]; trivial) hY_indep hY_law
  have hμ_mem : Tendsto (fun n : ℕ ↦ P_obs.real {ω | μ n ω ∉ interior Θ₀}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hmean_op 1 zero_lt_one)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    refine measureReal_mono fun ω hω ↦ ?_
    have hnot_ball : μ n ω ∉ Metric.ball θ₀ 1 := fun hb ↦
      hω (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hb)
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hnot_ball
    change (1 : ℝ) ≤ ‖(n : ℝ)⁻¹ • (∑ i ∈ Finset.range n, T (Y i ω)) - expFamMean ν T θ₀‖
    rw [hmean θ₀, sub_zero]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsc : μ n ω = ((n : ℝ) / ((n : ℝ) + 1)) •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, T (Y i ω)) := by
      dsimp [μ, Y]
      rw [smul_smul]
      congr 1
      field_simp [hn_pos.ne']
    rw [hsc, norm_smul, Real.norm_of_nonneg (by positivity)] at hnot_ball
    have hle1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact hnot_ball.trans (mul_le_of_le_one_left (norm_nonneg _) hle1)
  have hobj_max (n : ℕ) (ω : ℕ → ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
      ((∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) + logPrior θ) ≤
        ((∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) (μ n ω)) + logPrior (μ n ω)) := by
    have hlik_eq (τ : EuclideanSpace ℝ (Fin 1)) :
        (∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ) + logPrior τ =
          (∑ i ∈ Finset.range n, ω i) * τ 0 - ((n : ℝ) + 1) / 2 * (τ 0) ^ 2 := by
      have h1 : ∀ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) τ =
          ω i * τ 0 - (τ 0) ^ 2 / 2 := fun i _ ↦ by
        rw [expFamLogLik_eq_inner_sub_cumulant (by rw [hdom_univ]; trivial), hcum]
        simp [Y, T, PiLp.inner_apply]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_mul]
      dsimp [logPrior]; ring
    rw [hlik_eq θ, hlik_eq (μ n ω)]
    have hμ0 : ((n : ℝ) + 1) * (μ n ω 0) = ∑ i ∈ Finset.range n, ω i := by
      dsimp [μ]
      simp only [T, WithLp.ofLp_sum, Finset.sum_apply, Matrix.cons_val_zero]
      have hc : (n : ℝ) + 1 ≠ 0 := by positivity
      calc ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.range n, ω i)
          = (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * ∑ i ∈ Finset.range n, ω i := by ring
        _ = ∑ i ∈ Finset.range n, ω i := by rw [mul_inv_cancel₀ hc, one_mul]
    rw [← hμ0]
    have hsq : 0 ≤ ((n : ℝ) + 1) / 2 * (θ 0 - μ n ω 0) ^ 2 := by positivity
    linarith
  have hμ_max (n : ℕ) (ω : ℕ → ℝ) (j : Fin 1) :
      IsLocalMax (vlFixedPointEnergy block logPrior
        (fun k θ ↦ expFamBlockJointHess block ν T priorHess n k θ)
        (fun θ ↦ ∑ i ∈ Finset.range n, expFamLogLik ν T (Y i ω) θ) (μ n ω) j) (μ n ω) := by
    refine Eventually.of_forall fun θ ↦ ?_
    have hupd : blockUpdate block (μ n ω) j θ = θ := by
      ext a; simp [block, Subsingleton.elim (0 : Fin 1) j]
    have herase : Finset.univ.erase j = ∅ := by
      ext k; simp [Subsingleton.elim k j]
    rw [vlFixedPointEnergy_def, hupd, herase, Finset.sum_empty, mul_zero, sub_zero,
      vlFixedPointEnergy_def, blockUpdate_self, herase, Finset.sum_empty, mul_zero, sub_zero]
    exact hobj_max n ω θ
  have hcons : IsLittleOP P_obs (fun n ω ↦ μ n ω - θ₀) :=
    varlaptheorem_expFam_consistency hT block logPrior hlogPrior priorHess hprior hprior_conc
      hΘ₀_compact hΘ₀_sub hθ₀_int (fun θ _ ↦ hident θ (by rw [hint_univ]; trivial))
      hY_indep hY_law hμ_mem fun n ω _ j ↦ hμ_max n ω j
  have heff : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (μ n ω - θ₀)) atTop
      (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) (fun _ ↦ P_obs)
      (multivariateGaussian 0 (expFamCovMatrix ν T θ₀)⁻¹) :=
    varlaptheorem_expFam_asymptotic_efficiency hT block logPrior hlogPrior priorHess hprior
      hprior_conc hΘ₀_compact hΘ₀_sub hθ₀_int (fun θ _ ↦ hident θ (by rw [hint_univ]; trivial))
      hY_indep hY_law hμ_meas hμ_mem (fun n ω _ j ↦ hμ_max n ω j) HasLaw.id
  have hprop4 : ∀ θ' ∈ interior (expFamNatDomain ν T),
      IsLittleOP P_obs (fun n ω ↦ μ n ω - θ') → θ' = θ₀ := fun θ' hθ' hμ' ↦ by
    have _ := isProbabilityMeasure_expFamMeasure (by rw [hdom_univ]; trivial : θ₀ ∈ _)
    refine prop4_expFam hT block logPrior hlogPrior.continuousOn priorHess
      (fun k ↦ continuousOn_matrix_of_contDiffOn (hprior k)) hprior_conc
      (by rw [hint_univ]; trivial) hθ' hident Y hμ' hmean_op (fun j ↦ ⟨0, ?_, ?_⟩) ?_
    · rw [hint_univ]; trivial
    · intro μ_j _
      change -(klDiv (expFamMeasure ν T θ₀) _).toReal ≤
        -(klDiv (expFamMeasure ν T θ₀) _).toReal
      have hupd0 : blockJoin block (Function.update (blockSplit block θ') j 0) = θ₀ := by
        rcases Subsingleton.elim j (0 : Fin 1) with rfl
        ext a; simp [block, θ₀]
      rw [hupd0, klDiv_self, ENNReal.toReal_zero, neg_zero, neg_nonpos]
      exact ENNReal.toReal_nonneg
    · intro n ω j μ_j _
      have herase : Finset.univ.erase j = ∅ := by
        ext k; simp [Subsingleton.elim k j]
      let θ₁ : EuclideanSpace ℝ (Fin 1) :=
        blockJoin block (Function.update (blockSplit block (μ n ω)) j μ_j)
      have hupd2 : blockJoin block (Function.update (blockSplit block (μ n ω)) j
          (blockSplit block (μ n ω) j)) = μ n ω := by
        rw [Function.update_eq_self, blockJoin_blockSplit]
      rw [vlModifiedEnergy_def, vlModifiedEnergy_def, herase, Finset.sum_empty, mul_zero,
        add_zero, hupd2]
      simp_rw [Finset.sum_sub_distrib]
      have hsub := hobj_max n ω θ₁
      linarith
  exact ⟨hΘ₀_compact, hΘ₀_sub, hθ₀_int, hident, hlogPrior, hprior, hprior_conc, hY_indep,
    hY_law, hμ_meas, hμ_mem, hμ_max, hcons, heff, hprop4⟩

end NonVacuityWitness

end Papers.arxiv_2507_17697
