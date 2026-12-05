module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2510_22464.CandidateDefs

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.Renewal.CramerLundberg
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Large-Sample Theory for the Projection-Based Spatial Confounding Candidate Estimator

Joint independent and identically distributed location–noise product bridges, empirical
inner-product strong and weak laws of large numbers, exact finite-sample conditional bias and
second-moment formulas, consistency in probability, and multivariate central limit / delta-method
asymptotic normality for the single-basis projection candidate estimator.

## Main declarations

* `Papers.arxiv_2510_22464.isIIDSample_loc_noise`,
  `Papers.arxiv_2510_22464.map_fin_loc_noise_eq_prod_pi`: joint i.i.d. product-measure bridges
  combining sampled spatial locations and independent error sequences.
* `Papers.arxiv_2510_22464.ae_tendsto_inv_nat_sum_mul`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_inv_nat_sum_mul`,
  `Papers.arxiv_2510_22464.ae_tendsto_inv_nat_dotProduct_basisEvalVec`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_inv_nat_dotProduct_basisEvalVec`,
  `Papers.arxiv_2510_22464.ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_exposureVec`,
  `Papers.arxiv_2510_22464.integral_mul_basisTrunc_eq_of_lt`,
  `Papers.arxiv_2510_22464.tendsto_integral_mul_basisTrunc`,
  `Papers.arxiv_2510_22464.integral_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `Papers.arxiv_2510_22464.integral_sq_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `Papers.arxiv_2510_22464.ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_noiseVec`:
  empirical inner-product limits for basis–basis, basis–signal, and basis–noise products.
* `Papers.arxiv_2510_22464.projCandidateEst_eq_of_dotProduct_ne_zero`,
  `Papers.arxiv_2510_22464.integral_projCandidateEst_fixed_locations`: single-basis 2SLS
  ratio identity and exact conditional expectation given fixed sampled locations.
* `Papers.arxiv_2510_22464.projAsympVar_nonneg`,
  `Papers.arxiv_2510_22464.basisProductVar_samplingMeasure`,
  `Papers.arxiv_2510_22464.basisProductCov_samplingMeasure`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_projCandidateEst_measure`,
  `Papers.arxiv_2510_22464.tendstoInDistribution_projCandidateEst_measure`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_projCandidateEst`,
  `Papers.arxiv_2510_22464.tendstoInDistribution_projCandidateEst`: non-negativity of the
  asymptotic variance, Lebesgue density integral representations, consistency toward `β + r_{j,d}`,
  and `√n`-asymptotic normality of the projection-based candidate estimator on
  `exposureSupportIndices`.
* `Papers.arxiv_2510_22464.projAsympVar_eq_of_mem_unconfoundedIndices`,
  `Papers.arxiv_2510_22464.tendstoInMeasure_projCandidateEst_of_mem_unconfoundedIndices`,
  `Papers.arxiv_2510_22464.tendstoInDistribution_projCandidateEst_of_mem_unconfoundedIndices`:
  consistency for `β` and simplified asymptotic variance on `unconfoundedIndices`.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{sec:projn-method}`, `\label{eq:iv-est}`:
  `projCandidateEst_eq_of_dotProduct_ne_zero`, `integral_projCandidateEst_fixed_locations`.
* `\label{lem:dot-prod-lim}` (Lemma 2, Section S3),
  `\label{basis-noise-dot}`:
  `isIIDSample_loc_noise`, `map_fin_loc_noise_eq_prod_pi`, `ae_tendsto_inv_nat_sum_mul`,
  `tendstoInMeasure_inv_nat_sum_mul`, `ae_tendsto_inv_nat_dotProduct_basisEvalVec`,
  `tendstoInMeasure_inv_nat_dotProduct_basisEvalVec`,
  `ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec`,
  `tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_exposureVec`,
  `integral_mul_basisTrunc_eq_of_lt`, `tendsto_integral_mul_basisTrunc`,
  `integral_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `integral_sq_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec`,
  `tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_noiseVec`.
* `\label{thm:IV-est-prop}`, `\label{eq:clt-ratio}`:
  `projAsympVar_nonneg`, `basisProductVar_samplingMeasure`, `basisProductCov_samplingMeasure`,
  `tendstoInMeasure_projCandidateEst_measure`, `tendstoInDistribution_projCandidateEst_measure`,
  `tendstoInMeasure_projCandidateEst`, `tendstoInDistribution_projCandidateEst`.
* `\label{cor:IV-consistent}`:
  `projAsympVar_eq_of_mem_unconfoundedIndices`,
  `tendstoInMeasure_projCandidateEst_of_mem_unconfoundedIndices`,
  `tendstoInDistribution_projCandidateEst_of_mem_unconfoundedIndices`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Joint i.i.d. Location–Noise Bridge and Empirical Inner-Product Limits -/

section LocationNoiseBridge

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {P : Measure Ω} {μ : Measure α}

/-- Combining an i.i.d. location sequence `S` of law `μ` with an independent i.i.d. real noise
sequence `ε` yields a joint i.i.d. sequence `i ↦ ω ↦ (S i ω, ε i ω)` with product marginal law
`μ.prod (P.map (ε 0))`. -/
theorem isIIDSample_loc_noise [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    {S : ℕ → Ω → α} {ε : ℕ → Ω → ℝ}
    (hS : IsIIDSample S μ P) (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P) :
    IsIIDSample (fun i ω ↦ (S i ω, ε i ω)) (μ.prod (P.map (ε 0))) P := by
  let ν : Measure ℝ := P.map (ε 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hε_meas 0).aemeasurable).mpr ‹_›
  have hε_map_eq : ∀ i, P.map (ε i) = ν := fun i ↦ (hε_ident i).map_eq
  have hpair_meas : ∀ i, Measurable (fun ω ↦ (S i ω, ε i ω)) :=
    fun i ↦ (hS.measurable i).prodMk (hε_meas i)
  have hS_traj_meas : Measurable (fun ω i ↦ S i ω) := measurable_pi_iff.mpr hS.measurable
  have hε_traj_meas : Measurable (fun ω i ↦ ε i ω) := measurable_pi_iff.mpr hε_meas
  have hS_traj_map : P.map (fun ω i ↦ S i ω) = Measure.infinitePi (fun _ : ℕ ↦ μ) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hS.measurable).mp hS.iIndepFun]
    simp_rw [hS.map_eq]
  have hε_traj_map : P.map (fun ω i ↦ ε i ω) = Measure.infinitePi (fun _ : ℕ ↦ ν) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hε_meas).mp hε_indep]
    simp_rw [hε_map_eq]
  let e := MeasurableEquiv.arrowProdEquivProdArrow α ℝ ℕ
  have htraj_eq : (fun ω i ↦ (S i ω, ε i ω)) =
      e.symm ∘ (fun ω ↦ (fun i ↦ S i ω, fun i ↦ ε i ω)) := by
    ext ω i <;> rfl
  have htraj_map :
      P.map (fun ω i ↦ (S i ω, ε i ω)) = Measure.infinitePi (fun _ : ℕ ↦ μ.prod ν) := by
    rw [htraj_eq, ← Measure.map_map e.symm.measurable (hS_traj_meas.prodMk hε_traj_meas),
      (indepFun_iff_map_prod_eq_prod_map_map hS_traj_meas.aemeasurable
        hε_traj_meas.aemeasurable).mp hSε,
      hS_traj_map, hε_traj_map, ← infinitePi_prod_map_arrowProdEquivProdArrow
        (fun _ : ℕ ↦ μ) (fun _ : ℕ ↦ ν),
      Measure.map_map e.symm.measurable e.measurable]
    simp
  have hpair_map : ∀ i, P.map (fun ω ↦ (S i ω, ε i ω)) = μ.prod ν := fun i ↦ by
    have hcomp : (fun ω ↦ (S i ω, ε i ω)) = (fun x : ℕ → α × ℝ ↦ x i) ∘
        (fun ω j ↦ (S j ω, ε j ω)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hpair_meas),
      htraj_map, Measure.infinitePi_map_eval]
  rw [isIIDSample_iff]
  refine ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hpair_meas).mpr ?_, hpair_meas, hpair_map⟩
  simp_rw [hpair_map]
  exact htraj_map

/-- Finite-prefix pushforward factorization for `n` i.i.d. spatial locations and independent
i.i.d. errors: `(S_0, ..., S_{n-1})` and `(ε_0, ..., ε_{n-1})` have joint law
`(Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ P.map (ε 0))`. -/
theorem map_fin_loc_noise_eq_prod_pi [IsProbabilityMeasure P] {S : ℕ → Ω → α} {ε : ℕ → Ω → ℝ}
    (hS : IsIIDSample S μ P) (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P) (n : ℕ) :
    P.map (fun ω ↦ (fun i : Fin n ↦ S i ω, fun i : Fin n ↦ ε i ω)) =
      (Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ P.map (ε 0)) := by
  let ν : Measure ℝ := P.map (ε 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hε_meas 0).aemeasurable).mpr ‹_›
  have hfin_indep : IndepFun (fun ω (i : Fin n) ↦ S i ω) (fun ω (i : Fin n) ↦ ε i ω) P :=
    hSε.comp (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ))
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ))
  have hS_fin_meas : ∀ i : Fin n, Measurable (fun ω ↦ S i ω) := fun i ↦ hS.measurable i
  have hε_fin_meas : ∀ i : Fin n, Measurable (fun ω ↦ ε i ω) := fun i ↦ hε_meas i
  have hS_fin_indep : iIndepFun (fun (i : Fin n) ω ↦ S i ω) P :=
    hS.iIndepFun.precomp Fin.val_injective
  have hε_fin_indep : iIndepFun (fun (i : Fin n) ω ↦ ε i ω) P :=
    hε_indep.precomp Fin.val_injective
  have hS_map : P.map (fun ω (i : Fin n) ↦ S i ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hS_fin_meas).mp hS_fin_indep,
      Measure.infinitePi_eq_pi]
    simp_rw [hS.map_eq]
  have hε_map : P.map (fun ω (i : Fin n) ↦ ε i ω) = Measure.pi (fun _ : Fin n ↦ ν) := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map hε_fin_meas).mp hε_fin_indep,
      Measure.infinitePi_eq_pi]
    have heq : (fun i : Fin n ↦ P.map (ε i)) = fun _ : Fin n ↦ ν :=
      funext fun i ↦ (hε_ident i).map_eq
    rw [heq]
  rw [(indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_iff.mpr hS_fin_meas).aemeasurable
      (measurable_pi_iff.mpr hε_fin_meas).aemeasurable).mp hfin_indep,
    hS_map, hε_map]

private lemma ae_tendsto_inv_nat_sum_of_isIIDSample {E : Type*} [MeasurableSpace E]
    {ν : Measure E} {Z : ℕ → Ω → E} (hZ : IsIIDSample Z ν P)
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ_int : Integrable φ ν) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (Z i ω))
      atTop (𝓝 (∫ z, φ z ∂ν)) := by
  let W : ℕ → Ω → ℝ := fun i ω ↦ φ (Z i ω)
  have hW_iid : IsIIDSample W (ν.map φ) P := hZ.comp_measurable hφ_meas
  have hW0_int : Integrable (W 0) P := by
    have hmap : P.map (Z 0) = ν := hZ.map_eq 0
    rw [← hmap] at hφ_int
    exact (integrable_map_measure hφ_int.aestronglyMeasurable (hZ.measurable 0).aemeasurable).mp
      hφ_int
  have hW0_mean : ∫ ω, W 0 ω ∂P = ∫ z, φ z ∂ν := by
    have h1 := integral_map (hZ.measurable 0).aemeasurable
      (hφ_meas.aestronglyMeasurable (μ := P.map (Z 0)))
    rw [hZ.map_eq 0] at h1
    exact h1.symm
  have hslln := strong_law_ae_real W hW0_int
    (fun i j hij ↦ hW_iid.iIndepFun.indepFun hij) (fun i ↦ hW_iid.identDistrib i 0)
  rw [hW0_mean] at hslln
  refine hslln.mono fun ω hω ↦ hω.congr fun n ↦ ?_
  rw [div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range (fun i ↦ W i ω) n]

/-- Strong law of large numbers for empirical inner products of measurable `L²(μ)` functions
evaluated at i.i.d. spatial locations `S`. -/
theorem ae_tendsto_inv_nat_sum_mul {S : ℕ → Ω → α}
    (hS : IsIIDSample S μ P) {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i ω) * g (S i ω))
      atTop (𝓝 (∫ s, f s * g s ∂μ)) :=
  ae_tendsto_inv_nat_sum_of_isIIDSample hS (hf_meas.mul hg_meas) (hf.integrable_mul hg)

/-- Weak law of large numbers (convergence in probability) for empirical inner products of
measurable `L²(μ)` functions evaluated at i.i.d. spatial locations `S`. -/
theorem tendstoInMeasure_inv_nat_sum_mul [IsProbabilityMeasure P]
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P) {f g : α → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i ω) * g (S i ω))
      atTop (fun _ ↦ ∫ s, f s * g s ∂μ) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_inv_nat_sum_mul hS hf_meas hg_meas hf hg)
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (S i ω) * g (S i ω)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦
      (hf_meas.comp (hS.measurable i)).mul (hg_meas.comp (hS.measurable i)))
  exact hm.aestronglyMeasurable

/-- Almost-sure convergence `n⁻¹ * (h_{n,j} ⬝ᵥ h_{n,l}) → δ_{j,l}` for evaluated basis vectors of
an `IsSpatialL4Basis`. -/
theorem ae_tendsto_inv_nat_dotProduct_basisEvalVec [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P) (j l : ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (basisEvalVec h S n l ω))
      atTop (𝓝 (if j = l then 1 else 0)) := by
  have hae := ae_tendsto_inv_nat_sum_mul hS (hb.measurable j) (hb.measurable l)
    (hb.memLp_two j) (hb.memLp_two l)
  rw [hb.integral_mul j l] at hae
  exact hae.mono fun ω hω ↦ hω.congr fun n ↦ by simp [dotProduct]

/-- Convergence in probability `n⁻¹ * (h_{n,j} ⬝ᵥ h_{n,l}) → δ_{j,l}` for evaluated basis vectors
of an `IsSpatialL4Basis`. -/
theorem tendstoInMeasure_inv_nat_dotProduct_basisEvalVec [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P) (j l : ℕ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (basisEvalVec h S n l ω))
      atTop (fun _ ↦ if j = l then 1 else 0) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_inv_nat_dotProduct_basisEvalVec hb hS j l)
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, h j (S i ω) * h l (S i ω)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hb.measurable j).comp (hS.measurable i)).mul ((hb.measurable l).comp (hS.measurable i)))
  exact hm.aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by simp [dotProduct])

/-- Almost-sure convergence `n⁻¹ * (h_{n,j} ⬝ᵥ g_n) → α_g^(j)` of the empirical basis projection of
a measurable `L²(μ)` function `g`. -/
theorem ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {g : α → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 μ) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec g S n ω))
      atTop (𝓝 (basisCoeff μ h g j)) := by
  have hae := ae_tendsto_inv_nat_sum_mul hS (hb.measurable j) hg_meas (hb.memLp_two j) hg
  have hint_eq : ∫ s, h j s * g s ∂μ = basisCoeff μ h g j := by
    rw [basisCoeff_def]
    exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  rw [hint_eq] at hae
  exact hae.mono fun ω hω ↦ hω.congr fun n ↦ by simp [dotProduct]

/-- Convergence in probability `n⁻¹ * (h_{n,j} ⬝ᵥ g_n) → α_g^(j)` of the empirical basis
projection of a measurable `L²(μ)` function `g`. -/
theorem tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_exposureVec [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {g : α → ℝ} (hg_meas : Measurable g) (hg : MemLp g 2 μ) (j : ℕ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec g S n ω))
      atTop (fun _ ↦ basisCoeff μ h g j) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hg_meas hg j)
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, h j (S i ω) * g (S i ω)) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hb.measurable j).comp (hS.measurable i)).mul (hg_meas.comp (hS.measurable i)))
  exact hm.aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by simp [dotProduct])

/-- Exact finite-truncation inner-product identity `∫ h_j * g_{≤ k} dμ = α_g^(j)` for all
`k > j`. -/
theorem integral_mul_basisTrunc_eq_of_lt [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) {j k : ℕ} (hjk : j < k) :
    ∫ s, h j s * basisTrunc μ h g k s ∂μ = basisCoeff μ h g j := by
  have hT : MemLp (basisTrunc μ h g k) 2 μ :=
    (hb.memLp_four_basisTrunc g k).mono_exponent (by norm_num)
  have hR : MemLp (basisTail μ h g k) 2 μ := hb.memLp_two_basisTail hg k
  have hsum : (fun s ↦ h j s * g s) =
      fun s ↦ h j s * basisTrunc μ h g k s + h j s * basisTail μ h g k s := by
    ext s; rw [← mul_add, basisTrunc_add_basisTail]
  have hint_eq : ∫ s, h j s * g s ∂μ =
      (∫ s, h j s * basisTrunc μ h g k s ∂μ) + ∫ s, h j s * basisTail μ h g k s ∂μ := by
    rw [hsum]
    exact integral_add (f := fun s ↦ h j s * basisTrunc μ h g k s)
      (g := fun s ↦ h j s * basisTail μ h g k s)
      ((hb.memLp_two j).integrable_mul hT) ((hb.memLp_two j).integrable_mul hR)
  rw [hb.integral_mul_basisTail_eq_zero hg hjk, add_zero] at hint_eq
  rw [← hint_eq, basisCoeff_def]
  exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)

/-- Partial-sum inner-product limit `∫ h_j * g_{≤ k} dμ → α_g^(j)` as `k → ∞`. -/
theorem tendsto_integral_mul_basisTrunc [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) (j : ℕ) :
    Tendsto (fun k ↦ ∫ s, h j s * basisTrunc μ h g k s ∂μ) atTop (𝓝 (basisCoeff μ h g j)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop j] with k hjk
  exact (integral_mul_basisTrunc_eq_of_lt hb hg hjk).symm

/-- Exact zero-mean identity `𝔼[n⁻¹ * (h_{n,j} ⬝ᵥ ζ_n)] = 0` for independent mean-zero noise. -/
theorem integral_inv_nat_dotProduct_basisEvalVec_noiseVec [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ζ : ℕ → Ω → ℝ} (hζ_meas : ∀ i, Measurable (ζ i))
    (hζ_ident : ∀ i, IdentDistrib (ζ i) (ζ 0) P P)
    (hSζ : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ζ i ω) P)
    (hζ_int : Integrable (ζ 0) P) (hζ_mean : ∫ ω, ζ 0 ω ∂P = 0) (j n : ℕ) :
    ∫ ω, ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω)) ∂P = 0 := by
  have hindep_i : ∀ i : Fin n, IndepFun (fun ω ↦ h j (S i ω)) (ζ i) P := fun i ↦ by
    have h1 : (fun ω ↦ h j (S i ω)) = (fun x : ℕ → α ↦ h j (x i)) ∘ (fun ω k ↦ S k ω) := rfl
    have h2 : ζ i = (fun y : ℕ → ℝ ↦ y i) ∘ (fun ω k ↦ ζ k ω) := rfl
    rw [h1, h2]
    exact hSζ.comp ((hb.measurable j).comp (measurable_pi_apply (i : ℕ)))
      (measurable_pi_apply (i : ℕ))
  have hint_h : ∀ i : Fin n, Integrable (fun ω ↦ h j (S i ω)) P := fun i ↦ by
    have hm : MemLp (h j) 2 μ := hb.memLp_two j
    have hint_μ : Integrable (h j) μ := hm.integrable one_le_two
    rw [← hS.map_eq i] at hint_μ
    exact (integrable_map_measure hint_μ.aestronglyMeasurable (hS.measurable i).aemeasurable).mp
      hint_μ
  have hint_ζ : ∀ i : Fin n, Integrable (ζ i) P :=
    fun i ↦ (hζ_ident i).integrable_iff.mpr hζ_int
  have hint_term : ∀ i : Fin n, Integrable (fun ω ↦ h j (S i ω) * ζ i ω) P :=
    fun i ↦ (hindep_i i).integrable_mul (hint_h i) (hint_ζ i)
  have hdot : (fun ω ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h j (S i ω) * ζ i ω := by
    ext ω; simp [dotProduct]
  rw [hdot, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_term i]
  have hzero : ∀ i : Fin n, ∫ ω, h j (S i ω) * ζ i ω ∂P = 0 := fun i ↦ by
    rw [(hindep_i i).integral_fun_mul_eq_mul_integral
      ((hb.measurable j).comp (hS.measurable i)).aestronglyMeasurable
      (hζ_meas i).aestronglyMeasurable,
      (hζ_ident i).integral_eq, hζ_mean, mul_zero]
  simp [hzero]

/-- Exact finite-sample second-moment identity `𝔼[(n⁻¹ * (h_{n,j} ⬝ᵥ ζ_n))²] = σ_ζ² / n` for `1 ≤ n`
under an `IsSpatialL4Basis` and independent mean-zero i.i.d. noise of variance `σ_ζ²`. -/
theorem integral_sq_inv_nat_dotProduct_basisEvalVec_noiseVec [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ζ : ℕ → Ω → ℝ} (hζ_indep : iIndepFun ζ P) (hζ_meas : ∀ i, Measurable (ζ i))
    (hζ_ident : ∀ i, IdentDistrib (ζ i) (ζ 0) P P)
    (hSζ : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ζ i ω) P)
    (hζ_L2 : MemLp (ζ 0) 2 P) (hζ_mean : ∫ ω, ζ 0 ω ∂P = 0)
    {σ_ζ : ℝ} (hζ_var : ∫ ω, (ζ 0 ω) ^ 2 ∂P = σ_ζ ^ 2) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ ω, ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω)) ^ 2 ∂P =
      σ_ζ ^ 2 / (n : ℝ) := by
  have hp_iid := isIIDSample_loc_noise hS hζ_indep hζ_meas hζ_ident hSζ
  let ν : Measure ℝ := P.map (ζ 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hζ_meas 0).aemeasurable).mpr ‹_›
  let W : ℕ → Ω → ℝ := fun i ω ↦ h j (S i ω) * ζ i ω
  have hW_iid : IsIIDSample W ((μ.prod ν).map fun p : α × ℝ ↦ h j p.1 * p.2) P :=
    hp_iid.comp_measurable (((hb.measurable j).comp measurable_fst).mul measurable_snd)
  have hindep_0 : IndepFun (fun ω ↦ h j (S 0 ω)) (ζ 0) P := by
    have h1 : (fun ω ↦ h j (S 0 ω)) = (fun x : ℕ → α ↦ h j (x 0)) ∘ (fun ω k ↦ S k ω) := rfl
    have h2 : ζ 0 = (fun y : ℕ → ℝ ↦ y 0) ∘ (fun ω k ↦ ζ k ω) := rfl
    rw [h1, h2]
    exact hSζ.comp ((hb.measurable j).comp (measurable_pi_apply 0)) (measurable_pi_apply 0)
  have hh0_sq_int : Integrable (fun ω ↦ (h j (S 0 ω)) ^ 2) P := by
    have hsq_μ : Integrable (fun s ↦ (h j s) ^ 2) μ := (hb.memLp_two j).integrable_sq
    rw [← hS.map_eq 0] at hsq_μ
    exact (integrable_map_measure hsq_μ.aestronglyMeasurable (hS.measurable 0).aemeasurable).mp
      hsq_μ
  have hh0_sq_val : ∫ ω, (h j (S 0 ω)) ^ 2 ∂P = 1 := by
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (((hb.measurable j).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    rw [← h1]
    simpa [sq] using hb.integral_mul j j
  have hζ0_sq_int : Integrable (fun ω ↦ (ζ 0 ω) ^ 2) P := hζ_L2.integrable_sq
  have hW0_sq_int : Integrable (fun ω ↦ (W 0 ω) ^ 2) P := by
    have hindep_sq : IndepFun (fun ω ↦ (h j (S 0 ω)) ^ 2) (fun ω ↦ (ζ 0 ω) ^ 2) P :=
      hindep_0.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have hmul := hindep_sq.integrable_mul hh0_sq_int hζ0_sq_int
    exact hmul.congr (ae_of_all _ fun ω ↦ by dsimp [W]; ring)
  have hW0_L2 : MemLp (W 0) 2 P :=
    (memLp_two_iff_integrable_sq (hW_iid.measurable 0).aestronglyMeasurable).mpr hW0_sq_int
  have hW_L2 : ∀ i : Fin n, MemLp (W i) 2 P :=
    fun i ↦ (hW_iid.identDistrib 0 i).memLp_snd hW0_L2
  have hW0_mean : ∫ ω, W 0 ω ∂P = 0 := by
    rw [hindep_0.integral_fun_mul_eq_mul_integral
      ((hb.measurable j).comp (hS.measurable 0)).aestronglyMeasurable
      (hζ_meas 0).aestronglyMeasurable, hζ_mean, mul_zero]
  have hW0_var : Var[W 0; P] = σ_ζ ^ 2 := by
    rw [variance_of_integral_eq_zero (hW_iid.measurable 0).aemeasurable hW0_mean]
    have hindep_sq : IndepFun (fun ω ↦ (h j (S 0 ω)) ^ 2) (fun ω ↦ (ζ 0 ω) ^ 2) P :=
      hindep_0.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    have heq : (fun ω ↦ W 0 ω ^ 2) = fun ω ↦ (h j (S 0 ω)) ^ 2 * (ζ 0 ω) ^ 2 := by
      ext ω; dsimp [W]; ring
    rw [heq, hindep_sq.integral_fun_mul_eq_mul_integral
      hh0_sq_int.aestronglyMeasurable hζ0_sq_int.aestronglyMeasurable,
      hh0_sq_val, hζ_var, one_mul]
  let Z : Ω → ℝ := fun ω ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω)
  have hZ_eq : Z = fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω := by
    ext ω; simp [Z, W, dotProduct]
  have hZ_meas : AEMeasurable Z P := by
    rw [hZ_eq]
    have hm : Measurable (fun ω ↦ ∑ i : Fin n, W i ω) :=
      Finset.measurable_sum Finset.univ fun (i : Fin n) _ ↦ hW_iid.measurable (i : ℕ)
    exact (hm.const_mul (n : ℝ)⁻¹).aemeasurable
  have hZ_mean : ∫ ω, Z ω ∂P = 0 :=
    integral_inv_nat_dotProduct_basisEvalVec_noiseVec hb hS hζ_meas hζ_ident hSζ
      (hζ_L2.integrable one_le_two) hζ_mean j n
  rw [← variance_of_integral_eq_zero hZ_meas hZ_mean, hZ_eq, variance_const_mul,
    variance_fun_sum hW_L2]
  have hcov : ∀ a b : Fin n, cov[W a, W b; P] = if a = b then σ_ζ ^ 2 else 0 := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [covariance_self (hW_iid.measurable a).aemeasurable,
        (hW_iid.identDistrib a 0).variance_eq, hW0_var]
    · simp only [hab, ↓reduceIte]
      exact (hW_iid.iIndepFun.indepFun (Fin.val_ne_of_ne hab)).covariance_eq_zero
        (hW_L2 a) (hW_L2 b)
  simp_rw [hcov]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Almost-sure convergence `n⁻¹ * (h_{n,j} ⬝ᵥ ζ_n) → 0` for evaluated basis functions paired with
independent mean-zero `L²` i.i.d. noise. -/
theorem ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ζ : ℕ → Ω → ℝ} (hζ_indep : iIndepFun ζ P) (hζ_meas : ∀ i, Measurable (ζ i))
    (hζ_ident : ∀ i, IdentDistrib (ζ i) (ζ 0) P P)
    (hSζ : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ζ i ω) P)
    (hζ_L2 : MemLp (ζ 0) 2 P) (hζ_mean : ∫ ω, ζ 0 ω ∂P = 0) (j : ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω))
      atTop (𝓝 0) := by
  have hp_iid := isIIDSample_loc_noise hS hζ_indep hζ_meas hζ_ident hSζ
  let ν : Measure ℝ := P.map (ζ 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hζ_meas 0).aemeasurable).mpr ‹_›
  let φ : α × ℝ → ℝ := fun p ↦ h j p.1 * p.2
  have hφ_meas : Measurable φ := ((hb.measurable j).comp measurable_fst).mul measurable_snd
  have hindep_0 : IndepFun (fun ω ↦ h j (S 0 ω)) (ζ 0) P := by
    have h1 : (fun ω ↦ h j (S 0 ω)) = (fun x : ℕ → α ↦ h j (x 0)) ∘ (fun ω k ↦ S k ω) := rfl
    have h2 : ζ 0 = (fun y : ℕ → ℝ ↦ y 0) ∘ (fun ω k ↦ ζ k ω) := rfl
    rw [h1, h2]
    exact hSζ.comp ((hb.measurable j).comp (measurable_pi_apply 0)) (measurable_pi_apply 0)
  have hh0_int : Integrable (fun ω ↦ h j (S 0 ω)) P := by
    have hm := (hb.memLp_two j).integrable one_le_two
    rw [← hS.map_eq 0] at hm
    exact (integrable_map_measure hm.aestronglyMeasurable (hS.measurable 0).aemeasurable).mp hm
  have hmul_int : Integrable (fun ω ↦ h j (S 0 ω) * ζ 0 ω) P :=
    hindep_0.integrable_mul hh0_int (hζ_L2.integrable one_le_two)
  have hφ_int : Integrable φ (μ.prod ν) := by
    rw [← hp_iid.map_eq 0]
    exact (integrable_map_measure hφ_meas.aestronglyMeasurable
      (hp_iid.measurable 0).aemeasurable).mpr hmul_int
  have hφ_mean : ∫ p, φ p ∂(μ.prod ν) = 0 := by
    have h1 := integral_map (hp_iid.measurable 0).aemeasurable
      (hφ_meas.aestronglyMeasurable (μ := P.map (fun ω ↦ (S 0 ω, ζ 0 ω))))
    rw [hp_iid.map_eq 0] at h1
    rw [h1]
    change ∫ ω, h j (S 0 ω) * ζ 0 ω ∂P = 0
    rw [hindep_0.integral_fun_mul_eq_mul_integral
      ((hb.measurable j).comp (hS.measurable 0)).aestronglyMeasurable
      (hζ_meas 0).aestronglyMeasurable, hζ_mean, mul_zero]
  have hae := ae_tendsto_inv_nat_sum_of_isIIDSample hp_iid hφ_meas hφ_int
  rw [hφ_mean] at hae
  exact hae.mono fun ω hω ↦ hω.congr fun n ↦ by simp [φ, dotProduct]

/-- Convergence in probability `n⁻¹ * (h_{n,j} ⬝ᵥ ζ_n) → 0` for evaluated basis functions paired
with independent mean-zero `L²` i.i.d. noise. -/
theorem tendstoInMeasure_inv_nat_dotProduct_basisEvalVec_noiseVec [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ζ : ℕ → Ω → ℝ} (hζ_indep : iIndepFun ζ P) (hζ_meas : ∀ i, Measurable (ζ i))
    (hζ_ident : ∀ i, IdentDistrib (ζ i) (ζ 0) P P)
    (hSζ : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ζ i ω) P)
    (hζ_L2 : MemLp (ζ 0) 2 P) (hζ_mean : ∫ ω, ζ 0 ω ∂P = 0) (j : ℕ) :
    TendstoInMeasure P
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ζ n ω))
      atTop (fun _ ↦ 0) := by
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec hb hS hζ_indep hζ_meas hζ_ident hSζ
      hζ_L2 hζ_mean j)
  have hm : Measurable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, h j (S i ω) * ζ i ω) :=
    measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
      ((hb.measurable j).comp (hS.measurable i)).mul (hζ_meas i))
  exact hm.aestronglyMeasurable.congr (ae_of_all _ fun ω ↦ by simp [dotProduct])

end LocationNoiseBridge

/-! ### 2. Single-Basis Projection Identity and Conditional Finite-Sample Bias -/

section FiniteSampleIdentity

variable {α Ω : Type*}

private lemma singleBasisProjMatrix_mulVec_eq {h : ℕ → α → ℝ} {S : ℕ → Ω → α}
    {n j : ℕ} {ω : Ω} (v : Fin n → ℝ) :
    (singleBasisProjMatrix h S n j ω).mulVec v =
      ((dotProduct (basisEvalVec h S n j ω) v) /
        (dotProduct (basisEvalVec h S n j ω) (basisEvalVec h S n j ω))) •
        basisEvalVec h S n j ω := by
  let hv := basisEvalVec h S n j ω
  let M : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ ↦ h j (S i ω)
  let c : ℝ := dotProduct hv hv
  have hMtM : Mᵀ * M = Matrix.of fun _ _ : Unit ↦ c := by
    ext ⟨⟩ ⟨⟩
    simp [M, c, hv, Matrix.mul_apply, dotProduct]
  have hdet : (Mᵀ * M).det = c := by
    rw [hMtM, Matrix.det_unique]
    rfl
  have hadj : (Mᵀ * M).adjugate = 1 := Matrix.adjugate_subsingleton _
  have hinv : (Mᵀ * M)⁻¹ = c⁻¹ • (1 : Matrix Unit Unit ℝ) := by
    rw [Matrix.inv_def, hdet, hadj, Ring.inverse_eq_inv']
  ext i
  rw [singleBasisProjMatrix_def, colProjMatrix_def]
  change ((M * (Mᵀ * M)⁻¹ * Mᵀ).mulVec v) i = ((dotProduct hv v / c) • hv) i
  rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.mul_apply, Fintype.univ_punit,
    Finset.sum_singleton, Matrix.transpose_apply, M, Matrix.of_apply, hv, basisEvalVec_apply,
    dotProduct]
  have hsum : (∑ x : Fin n, h j (S i ω) * h j (S x ω) * v x) =
      h j (S i ω) * ∑ x : Fin n, h j (S x ω) * v x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hsum]
  ring

/-- Single-basis 2SLS algebraic reduction: whenever `h_{n,j} ⬝ᵥ X_n ≠ 0`, the basis norm squared
`h_{n,j} ⬝ᵥ h_{n,j}` is nonzero and `projCandidateEst` decomposes into
`β + (h_{n,j} ⬝ᵥ U_n) / (h_{n,j} ⬝ᵥ X_n) + (h_{n,j} ⬝ᵥ ε_n) / (h_{n,j} ⬝ᵥ X_n)`. -/
theorem projCandidateEst_eq_of_dotProduct_ne_zero (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ)
    (S : ℕ → Ω → α) (ε : ℕ → Ω → ℝ) (j n : ℕ) (ω : Ω)
    (hX_ne : dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) ≠ 0) :
    dotProduct (basisEvalVec h S n j ω) (basisEvalVec h S n j ω) ≠ 0 ∧
      projCandidateEst β X U h S ε j n ω =
        β + dotProduct (basisEvalVec h S n j ω) (confounderVec U S n ω) /
            dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) +
          dotProduct (basisEvalVec h S n j ω) (noiseVec ε n ω) /
            dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) := by
  let hv := basisEvalVec h S n j ω
  have hhv_ne : dotProduct hv hv ≠ 0 := by
    intro h0
    have hv0 : hv = 0 := dotProduct_self_eq_zero.mp h0
    apply hX_ne
    change dotProduct hv (exposureVec X S n ω) = 0
    rw [hv0, zero_dotProduct]
  refine ⟨hhv_ne, ?_⟩
  rw [projCandidateEst_def]
  dsimp only
  rw [singleBasisProjMatrix_mulVec_eq (exposureVec X S n ω),
    singleBasisProjMatrix_mulVec_eq (outcomeVec β X U S ε n ω)]
  let dX := dotProduct hv (exposureVec X S n ω)
  let dY := dotProduct hv (outcomeVec β X U S ε n ω)
  let dU := dotProduct hv (confounderVec U S n ω)
  let dE := dotProduct hv (noiseVec ε n ω)
  let c := dotProduct hv hv
  have hdY : dY = β * dX + dU + dE := by
    simp only [dY, dX, dU, dE, dotProduct, outcomeVec_apply, exposureVec_apply,
      confounderVec_apply, noiseVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hdot1 : dotProduct ((dX / c) • hv) ((dX / c) • hv) = (dX / c) ^ 2 * c := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    ring
  have hdot2 : dotProduct ((dX / c) • hv) ((dY / c) • hv) = (dX / c) * (dY / c) * c := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
    ring
  change (dotProduct ((dX / c) • hv) ((dX / c) • hv))⁻¹ *
      dotProduct ((dX / c) • hv) ((dY / c) • hv) = β + dU / dX + dE / dX
  rw [hdot1, hdot2, hdY]
  have hdX_ne : dX ≠ 0 := hX_ne
  have hc_ne : c ≠ 0 := hhv_ne
  field_simp [hdX_ne, hc_ne]

/-- Exact finite-sample conditional expectation of `projCandidateEst` given deterministic sampled
locations `s : ℕ → α` satisfying `dotProduct (fun i : Fin n ↦ h j (s i)) (fun i ↦ X (s i)) ≠ 0`
and integrable mean-zero errors `ε`. -/
theorem integral_projCandidateEst_fixed_locations [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (β : ℝ) (X U : α → ℝ) (h : ℕ → α → ℝ) (s : ℕ → α)
    {ε : ℕ → Ω → ℝ} (j n : ℕ)
    (hsX : dotProduct (fun i : Fin n ↦ h j (s i)) (fun i : Fin n ↦ X (s i)) ≠ 0)
    (hε_int : ∀ i : Fin n, Integrable (ε i) P)
    (hε_mean : ∀ i : Fin n, ∫ ω, ε i ω ∂P = 0) :
    Integrable (projCandidateEst β X U h (fun i _ ↦ s i) ε j n) P ∧
      ∫ ω, projCandidateEst β X U h (fun i _ ↦ s i) ε j n ω ∂P =
        β + dotProduct (fun i : Fin n ↦ h j (s i)) (fun i : Fin n ↦ U (s i)) /
          dotProduct (fun i : Fin n ↦ h j (s i)) (fun i : Fin n ↦ X (s i)) := by
  let dX := dotProduct (fun i : Fin n ↦ h j (s i)) (fun i : Fin n ↦ X (s i))
  let dU := dotProduct (fun i : Fin n ↦ h j (s i)) (fun i : Fin n ↦ U (s i))
  have hpt : projCandidateEst β X U h (fun i _ ↦ s i) ε j n =
      fun ω ↦ (β + dU / dX) + (∑ i : Fin n, h j (s i) * ε i ω) / dX := by
    ext ω
    have hsX' : dotProduct (basisEvalVec h (fun i _ ↦ s i) n j ω)
        (exposureVec X (fun i _ ↦ s i) n ω) ≠ 0 := by
      simpa [dotProduct] using hsX
    have h1 := (projCandidateEst_eq_of_dotProduct_ne_zero β X U h (fun i _ ↦ s i) ε j n ω hsX').2
    simpa [dX, dU, dotProduct] using h1
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin n, h j (s i) * ε i ω) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hε_int i).const_mul (h j (s i))
  have hdiv_int : Integrable (fun ω ↦ (∑ i : Fin n, h j (s i) * ε i ω) / dX) P :=
    hsum_int.div_const dX
  have hint : Integrable (projCandidateEst β X U h (fun i _ ↦ s i) ε j n) P := by
    rw [hpt]
    exact (integrable_const (β + dU / dX)).add hdiv_int
  refine ⟨hint, ?_⟩
  rw [hpt, integral_add (integrable_const (β + dU / dX)) hdiv_int, integral_const, probReal_univ,
    one_smul, integral_div, integral_finsetSum Finset.univ fun i _ ↦
      (hε_int i).const_mul (h j (s i))]
  have hzero : (∑ i : Fin n, ∫ ω, h j (s i) * ε i ω ∂P) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hε_mean i, mul_zero]
  rw [hzero, zero_div, add_zero]

end FiniteSampleIdentity

/-! ### 3. Consistency, Asymptotic Normality, and Unconfounded Direction Specialization -/

section LargeSampleProperties

private lemma measurable_projCandidateEst {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {X U : α → ℝ} (hX_meas : Measurable X) (hU_meas : Measurable U)
    {h : ℕ → α → ℝ} (hh_meas : ∀ k, Measurable (h k))
    {S : ℕ → Ω → α} (hS_meas : ∀ i, Measurable (S i))
    {ε : ℕ → Ω → ℝ} (hε_meas : ∀ i, Measurable (ε i)) (β : ℝ) (j n : ℕ) :
    Measurable (projCandidateEst β X U h S ε j n) := by
  let c_fn : Ω → ℝ := fun ω ↦ ∑ i : Fin n, h j (S i ω) * h j (S i ω)
  have hc_meas : Measurable c_fn :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      ((hh_meas j).comp (hS_meas i)).mul ((hh_meas j).comp (hS_meas i))
  have hP_entry : ∀ a b : Fin n, Measurable (fun ω ↦ singleBasisProjMatrix h S n j ω a b) :=
    fun a b ↦ by
      have heq : (fun ω ↦ singleBasisProjMatrix h S n j ω a b) =
          fun ω ↦ h j (S a ω) * (c_fn ω)⁻¹ * h j (S b ω) := by
        ext ω
        let M : Matrix (Fin n) Unit ℝ := Matrix.of fun i _ ↦ h j (S i ω)
        have hMtM : Mᵀ * M = Matrix.of fun _ _ : Unit ↦ c_fn ω := by
          ext ⟨⟩ ⟨⟩; simp [M, c_fn, Matrix.mul_apply]
        have hinv : (Mᵀ * M)⁻¹ = (c_fn ω)⁻¹ • (1 : Matrix Unit Unit ℝ) := by
          rw [Matrix.inv_def, hMtM, Matrix.det_unique, Matrix.adjugate_subsingleton,
            Ring.inverse_eq_inv']
          rfl
        rw [singleBasisProjMatrix_def, colProjMatrix_def]
        change (M * (Mᵀ * M)⁻¹ * Mᵀ) a b = _
        rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
        simp only [Matrix.smul_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
          Matrix.transpose_apply, M, Matrix.of_apply, smul_eq_mul]
        ring
      rw [heq]
      exact (((hh_meas j).comp (hS_meas a)).mul hc_meas.inv).mul ((hh_meas j).comp (hS_meas b))
  have hpX_meas : ∀ a : Fin n,
      Measurable (fun ω ↦ ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a) :=
    fun a ↦ by
      have hm : Measurable (fun ω ↦ ∑ b : Fin n,
          singleBasisProjMatrix h S n j ω a b * X (S b ω)) :=
        Finset.measurable_sum Finset.univ fun b _ ↦
          (hP_entry a b).mul (hX_meas.comp (hS_meas b))
      have heq : (fun ω ↦ ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a) =
          fun ω ↦ ∑ b : Fin n, singleBasisProjMatrix h S n j ω a b * X (S b ω) := by
        ext ω; simp [Matrix.mulVec, dotProduct]
      rwa [heq]
  have hpY_meas : ∀ a : Fin n,
      Measurable
        (fun ω ↦ ((singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)) a) :=
    fun a ↦ by
      have hm : Measurable (fun ω ↦ ∑ b : Fin n,
          singleBasisProjMatrix h S n j ω a b * (β * X (S b ω) + U (S b ω) + ε b ω)) :=
        Finset.measurable_sum Finset.univ fun b _ ↦
          (hP_entry a b).mul
            (((measurable_const.mul (hX_meas.comp (hS_meas b))).add
              (hU_meas.comp (hS_meas b))).add (hε_meas b))
      have heq : (fun ω ↦
          ((singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)) a) =
          fun ω ↦ ∑ b : Fin n,
            singleBasisProjMatrix h S n j ω a b * (β * X (S b ω) + U (S b ω) + ε b ω) := by
        ext ω; simp [Matrix.mulVec, dotProduct]
      rwa [heq]
  have hm_est : Measurable (fun ω ↦
      (∑ a : Fin n, ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a *
        ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a)⁻¹ *
      (∑ a : Fin n, ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a *
        ((singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)) a)) :=
    (Finset.measurable_sum Finset.univ fun a _ ↦ (hpX_meas a).mul (hpX_meas a)).inv.mul
      (Finset.measurable_sum Finset.univ fun a _ ↦ (hpX_meas a).mul (hpY_meas a))
  have heq_est : projCandidateEst β X U h S ε j n = fun ω ↦
      (∑ a : Fin n, ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a *
        ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a)⁻¹ *
      (∑ a : Fin n, ((singleBasisProjMatrix h S n j ω).mulVec (exposureVec X S n ω)) a *
        ((singleBasisProjMatrix h S n j ω).mulVec (outcomeVec β X U S ε n ω)) a) := by
    ext ω; simp [projCandidateEst_def, dotProduct]
  rwa [heq_est]

private lemma hasFDerivAt_coord_div {θ : EuclideanSpace ℝ (Fin 2)} (hθ1 : θ 1 ≠ 0) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1)
      (innerSL ℝ (toLp 2 ![1 / θ 1, -θ 0 / θ 1 ^ 2])) θ := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p0 θ := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p1 θ := p1.hasFDerivAt
  have hinv_1d : HasFDerivAt (fun t : ℝ ↦ t⁻¹)
      (ContinuousLinearMap.toSpanSingleton ℝ (-(θ 1 ^ 2)⁻¹)) (θ 1) :=
    hasFDerivAt_inv hθ1
  have hinv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(θ 1 ^ 2)⁻¹)).comp p1) θ :=
    hinv_1d.comp θ hp1
  have hmul := hp0.mul hinv
  have hfn : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) *
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1)⁻¹) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 / z 1 := by
    ext z; simp [div_eq_mul_inv]
  rw [hfn] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  have hp0_v : p0 v = v 0 := rfl
  have hp1_v : p1 v = v 1 := rfl
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, hp0_v, hp1_v, smul_eq_mul, innerSL_apply_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Non-negativity `0 ≤ projAsympVar μ h X U σ_ε j` of the projection estimator's asymptotic
variance for any probability measure `μ` and fourth-power integrable `h j`, `X`, and `U`
(provided `α_X^(j) ≠ 0`, and equal to `0` by totalized division when `α_X^(j) = 0`). -/
theorem projAsympVar_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} {X U : α → ℝ} {j : ℕ}
    (hh : MemLp (h j) 4 μ) (hX : MemLp X 4 μ) (hU : MemLp U 4 μ) (σ_ε : ℝ) :
    0 ≤ projAsympVar μ h X U σ_ε j := by
  by_cases hαx : basisCoeff μ h X j = 0
  · rw [projAsympVar_def, hαx]
    simp
  · let αx := basisCoeff μ h X j
    let αu := basisCoeff μ h U j
    have hhX : MemLp (fun s ↦ h j s * X s) 2 μ := memLp_two_mul_of_memLp_four hh hX
    have hhU : MemLp (fun s ↦ h j s * U s) 2 μ := memLp_two_mul_of_memLp_four hh hU
    have hmeanX : ∫ s, h j s * X s ∂μ = αx := by
      dsimp [αx]; rw [basisCoeff_def]
      exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
    have hmeanU : ∫ s, h j s * U s ∂μ = αu := by
      dsimp [αu]; rw [basisCoeff_def]
      exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
    have hvarU : basisProductVar μ h U j = Var[fun s ↦ h j s * U s; μ] := by
      rw [basisProductVar_def, variance_eq_sub hhU, hmeanU]
      rfl
    have hvarX : basisProductVar μ h X j = Var[fun s ↦ h j s * X s; μ] := by
      rw [basisProductVar_def, variance_eq_sub hhX, hmeanX]
      rfl
    have hcovUX : basisProductCov μ h X U j =
        cov[fun s ↦ h j s * U s, fun s ↦ h j s * X s; μ] := by
      rw [basisProductCov_def, covariance_eq_sub hhU hhX, hmeanU, hmeanX]
      have hmul_comm : (∫ s, (h j s * X s) * (h j s * U s) ∂μ) =
          ∫ s, ((fun s' ↦ h j s' * U s') * (fun s' ↦ h j s' * X s')) s ∂μ :=
        integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
      rw [hmul_comm]
    let Z : α → ℝ := fun s ↦ (1 / αx) * (h j s * U s) + (-αu / αx ^ 2) * (h j s * X s)
    have hZ_var : Var[Z; μ] =
        (1 / αx) ^ 2 * Var[fun s ↦ h j s * U s; μ] +
          2 * ((1 / αx) * (-αu / αx ^ 2)) *
            cov[fun s ↦ h j s * U s, fun s ↦ h j s * X s; μ] +
          (-αu / αx ^ 2) ^ 2 * Var[fun s ↦ h j s * X s; μ] := by
      have h1 : MemLp (fun s ↦ (1 / αx) * (h j s * U s)) 2 μ := hhU.const_mul (1 / αx)
      have h2 : MemLp (fun s ↦ (-αu / αx ^ 2) * (h j s * X s)) 2 μ :=
        hhX.const_mul (-αu / αx ^ 2)
      rw [variance_fun_add h1 h2, variance_const_mul, variance_const_mul,
        covariance_const_mul_left, covariance_const_mul_right]
      ring
    have heq : projAsympVar μ h X U σ_ε j = Var[Z; μ] + σ_ε ^ 2 / αx ^ 2 := by
      rw [projAsympVar_def]
      change (basisProductVar μ h U j + σ_ε ^ 2) / αx ^ 2 +
        αu * ((αu / αx ^ 4) * basisProductVar μ h X j -
          (2 / αx ^ 3) * basisProductCov μ h X U j) = _
      rw [hvarU, hvarX, hcovUX, hZ_var]
      field_simp [hαx]
      ring
    rw [heq]
    exact add_nonneg (variance_nonneg Z μ) (div_nonneg (sq_nonneg σ_ε) (sq_nonneg αx))

/-- Weighted Lebesgue integral representation of `basisProductVar` on `samplingMeasure D f_S`
when `D` is compact and `f_S > 0` on `D`. -/
theorem basisProductVar_samplingMeasure {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    (hD : IsCompact D) {f_S : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf_meas : AEMeasurable f_S (volume.restrict D)) (hf_pos : ∀ s ∈ D, 0 < f_S s)
    (h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ) (g : EuclideanSpace ℝ (Fin dim) → ℝ) (j : ℕ) :
    basisProductVar (samplingMeasure D f_S) h g j =
      (∫ s in D, (h j s * g s) ^ 2 * f_S s) - (∫ s in D, g s * h j s * f_S s) ^ 2 := by
  have hf_nn : ∀ s ∈ D, 0 ≤ f_S s := fun s hs ↦ (hf_pos s hs).le
  rw [basisProductVar_def, basisCoeff_def,
    integral_samplingMeasure hD.measurableSet hf_meas hf_nn,
    integral_samplingMeasure hD.measurableSet hf_meas hf_nn]

/-- Weighted Lebesgue integral representation of `basisProductCov` on `samplingMeasure D f_S`
when `D` is compact and `f_S > 0` on `D`. -/
theorem basisProductCov_samplingMeasure {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    (hD : IsCompact D) {f_S : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf_meas : AEMeasurable f_S (volume.restrict D)) (hf_pos : ∀ s ∈ D, 0 < f_S s)
    (h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ) (X U : EuclideanSpace ℝ (Fin dim) → ℝ) (j : ℕ) :
    basisProductCov (samplingMeasure D f_S) h X U j =
      (∫ s in D, (h j s * X s) * (h j s * U s) * f_S s) -
        (∫ s in D, U s * h j s * f_S s) * (∫ s in D, X s * h j s * f_S s) := by
  have hf_nn : ∀ s ∈ D, 0 ≤ f_S s := fun s hs ↦ (hf_pos s hs).le
  rw [basisProductCov_def, basisCoeff_def, basisCoeff_def,
    integral_samplingMeasure hD.measurableSet hf_meas hf_nn,
    integral_samplingMeasure hD.measurableSet hf_meas hf_nn,
    integral_samplingMeasure hD.measurableSet hf_meas hf_nn]

/-- General-measure consistency in probability `projCandidateEst → β + r_{j,d}` for any index
`j ∈ exposureSupportIndices μ h X d`. -/
theorem tendstoInMeasure_projCandidateEst_measure {α Ω : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 2 μ)
    (hU_meas : Measurable U) (hU : MemLp U 2 μ)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ exposureSupportIndices μ h X d) :
    TendstoInMeasure P (projCandidateEst β X U h S ε j)
      atTop (fun _ ↦ β + confounderExposureRatio μ h X U j) := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := mem_exposureSupportIndices_iff.mp hj
  have hae_X := ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hX_meas hX j
  have hae_U := ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hU_meas hU j
  have hae_E := ae_tendsto_inv_nat_dotProduct_basisEvalVec_noiseVec hb hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean j
  refine tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (measurable_projCandidateEst hX_meas hU_meas hb.measurable hS.measurable hε_meas β
      j n).aestronglyMeasurable) ?_
  filter_upwards [hae_X, hae_U, hae_E] with ω hωX hωU hωE
  have hev_ne : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) ≠ 0 :=
    hωX.eventually_ne hαx_ne
  have hlim_ratio : Tendsto (fun n : ℕ ↦
      β + ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (confounderVec U S n ω)) /
          ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω)) +
        ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ε n ω)) /
          ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω)))
      atTop (𝓝 (β + confounderExposureRatio μ h X U j)) := by
    have h1 : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (confounderVec U S n ω)) /
          ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω)))
        atTop (𝓝 (basisCoeff μ h U j / basisCoeff μ h X j)) := by
      have hωU' : Tendsto (fun n : ℕ ↦
          (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (confounderVec U S n ω))
          atTop (𝓝 (basisCoeff μ h U j)) :=
        hωU.congr fun n ↦ by simp [dotProduct]
      exact hωU'.div hωX hαx_ne
    have h2 : Tendsto (fun n : ℕ ↦
        ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (noiseVec ε n ω)) /
          ((n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω)))
        atTop (𝓝 (0 / basisCoeff μ h X j)) :=
      hωE.div hωX hαx_ne
    have hsum := ((tendsto_const_nhds (x := β)).add h1).add h2
    simpa only [confounderExposureRatio_def, zero_div, add_zero] using hsum
  refine hlim_ratio.congr' ?_
  filter_upwards [hev_ne] with n hn_ne
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := left_ne_zero_of_mul hn_ne
  have hdot_ne : dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) ≠ 0 :=
    right_ne_zero_of_mul hn_ne
  rw [(projCandidateEst_eq_of_dotProduct_ne_zero β X U h S ε j n ω hdot_ne).2,
    mul_div_mul_left _ _ hn0, mul_div_mul_left _ _ hn0]

/-- General-measure asymptotic normality
`√n * (projCandidateEst - (β + r_{j,d})) → N(0, σ²_{j,d})` via the bivariate Lindeberg–Lévy
central limit theorem and Fréchet delta method for `j ∈ exposureSupportIndices μ h X d`. -/
theorem tendstoInDistribution_projCandidateEst_measure {α Ω Ω' : Type*} [MeasurableSpace α]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hX_meas : Measurable X) (hX : MemLp X 4 μ)
    (hU_meas : Measurable U) (hU : MemLp U 4 μ)
    {S : ℕ → Ω → α} (hS : IsIIDSample S μ P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σ_ε : ℝ} (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ_ε ^ 2)
    (β : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ exposureSupportIndices μ h X d)
    {W : Ω' → ℝ} (hW : HasLaw W (gaussianReal 0 (projAsympVar μ h X U σ_ε j).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (projCandidateEst β X U h S ε j n ω -
          (β + confounderExposureRatio μ h X U j)))
      atTop W (fun _ ↦ P) P' := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := mem_exposureSupportIndices_iff.mp hj
  have hp_iid := isIIDSample_loc_noise hS hε_indep hε_meas hε_ident hSε
  let ν : Measure ℝ := P.map (ε 0)
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hε_meas 0).aemeasurable).mpr ‹_›
  let Φ : α × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ toLp 2 ![h j p.1 * (U p.1 + p.2), h j p.1 * X p.1]
  have hΦ_meas : Measurable Φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ ?_)
    fin_cases k
    · exact ((hb.measurable j).comp measurable_fst).mul
        ((hU_meas.comp measurable_fst).add measurable_snd)
    · exact ((hb.measurable j).comp measurable_fst).mul (hX_meas.comp measurable_fst)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun i ω ↦ Φ (S i ω, ε i ω)
  have hV_iid : IsIIDSample V ((μ.prod ν).map Φ) P := hp_iid.comp_measurable hΦ_meas
  let A0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * U (S 0 ω)
  let E0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * ε 0 ω
  let B0 : Ω → ℝ := fun ω ↦ h j (S 0 ω) * X (S 0 ω)
  have hindep_S0_ε0 : IndepFun (S 0) (ε 0) P := by
    have h1 : S 0 = (fun x : ℕ → α ↦ x 0) ∘ (fun ω k ↦ S k ω) := rfl
    have h2 : ε 0 = (fun y : ℕ → ℝ ↦ y 0) ∘ (fun ω k ↦ ε k ω) := rfl
    rw [h1, h2]
    exact hSε.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hhU_μ : MemLp (fun s ↦ h j s * U s) 2 μ := memLp_two_mul_of_memLp_four (hb.memLp_four j) hU
  have hhX_μ : MemLp (fun s ↦ h j s * X s) 2 μ := memLp_two_mul_of_memLp_four (hb.memLp_four j) hX
  have hA0_L2 : MemLp A0 2 P := by
    have hm := hhU_μ
    rw [← hS.map_eq 0] at hm
    exact (memLp_map_measure_iff
      ((hb.measurable j).mul hU_meas).aestronglyMeasurable (hS.measurable 0).aemeasurable).mp hm
  have hB0_L2 : MemLp B0 2 P := by
    have hm := hhX_μ
    rw [← hS.map_eq 0] at hm
    exact (memLp_map_measure_iff
      ((hb.measurable j).mul hX_meas).aestronglyMeasurable (hS.measurable 0).aemeasurable).mp hm
  have hh0_sq_int : Integrable (fun ω ↦ (h j (S 0 ω)) ^ 2) P := by
    have hsq := (hb.memLp_two j).integrable_sq
    rw [← hS.map_eq 0] at hsq
    exact (integrable_map_measure hsq.aestronglyMeasurable (hS.measurable 0).aemeasurable).mp hsq
  have hh0_sq_val : ∫ ω, (h j (S 0 ω)) ^ 2 ∂P = 1 := by
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ (h j s) ^ 2)
      (((hb.measurable j).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    rw [← h1]; simpa [sq] using hb.integral_mul j j
  have hE0_L2 : MemLp E0 2 P := by
    have hindep_sq : IndepFun (fun ω ↦ (h j (S 0 ω)) ^ 2) (fun ω ↦ (ε 0 ω) ^ 2) P :=
      hindep_S0_ε0.comp ((hb.measurable j).pow_const 2) (measurable_id.pow_const 2)
    have hmul := hindep_sq.integrable_mul hh0_sq_int hε_L2.integrable_sq
    have hsq : Integrable (fun ω ↦ (E0 ω) ^ 2) P :=
      hmul.congr (ae_of_all _ fun ω ↦ by dsimp [E0]; ring)
    exact (memLp_two_iff_integrable_sq
      (((hb.measurable j).comp (hS.measurable 0)).mul (hε_meas 0)).aestronglyMeasurable).mpr hsq
  have hV0_coord0 : (fun ω ↦ V 0 ω 0) = fun ω ↦ A0 ω + E0 ω := by
    ext ω; simp [V, Φ, A0, E0, mul_add]
  have hV0_coord1 : (fun ω ↦ V 0 ω 1) = B0 := by
    ext ω; simp [V, Φ, B0]
  have hV0_L2 : MemLp (V 0) 2 P := by
    refine memLp_piLp_iff.mpr fun k ↦ ?_
    fin_cases k
    · change MemLp (fun ω ↦ V 0 ω 0) 2 P
      rw [hV0_coord0]; exact hA0_L2.add hE0_L2
    · change MemLp (fun ω ↦ V 0 ω 1) 2 P
      rw [hV0_coord1]; exact hB0_L2
  have hE0_mean : ∫ ω, E0 ω ∂P = 0 := by
    have hind : IndepFun (fun ω ↦ h j (S 0 ω)) (ε 0) P :=
      hindep_S0_ε0.comp (hb.measurable j) measurable_id
    change ∫ ω, h j (S 0 ω) * ε 0 ω ∂P = 0
    rw [hind.integral_fun_mul_eq_mul_integral
      ((hb.measurable j).comp (hS.measurable 0)).aestronglyMeasurable
      (hε_meas 0).aestronglyMeasurable, hε_mean, mul_zero]
  have hE0_var : Var[E0; P] = σ_ε ^ 2 := by
    have hE0_meas : AEMeasurable E0 P :=
      (((hb.measurable j).comp (hS.measurable 0)).mul (hε_meas 0)).aemeasurable
    rw [variance_of_integral_eq_zero hE0_meas hE0_mean]
    have hindep_sq : IndepFun (fun ω ↦ (h j (S 0 ω)) ^ 2) (fun ω ↦ (ε 0 ω) ^ 2) P :=
      hindep_S0_ε0.comp ((hb.measurable j).pow_const 2) (measurable_id.pow_const 2)
    have heq : (fun ω ↦ E0 ω ^ 2) = fun ω ↦ (h j (S 0 ω)) ^ 2 * (ε 0 ω) ^ 2 := by
      ext ω; dsimp [E0]; ring
    rw [heq, hindep_sq.integral_fun_mul_eq_mul_integral
      hh0_sq_int.aestronglyMeasurable hε_L2.integrable_sq.aestronglyMeasurable,
      hh0_sq_val, hε_var, one_mul]
  have hA0_mean : ∫ ω, A0 ω ∂P = basisCoeff μ h U j := by
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ h j s * U s)
      (((hb.measurable j).mul hU_meas).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h j (S 0 ω) * U (S 0 ω) ∂P = basisCoeff μ h U j
    rw [← h1, basisCoeff_def]
    exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  have hB0_mean : ∫ ω, B0 ω ∂P = basisCoeff μ h X j := by
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ h j s * X s)
      (((hb.measurable j).mul hX_meas).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, h j (S 0 ω) * X (S 0 ω) ∂P = basisCoeff μ h X j
    rw [← h1, basisCoeff_def]
    exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  let θ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![basisCoeff μ h U j, basisCoeff μ h X j]
  have hV0_mean : ∫ ω, V 0 ω ∂P = θ := by
    ext k
    have hint_coord : ∀ m : Fin 2, Integrable (fun ω ↦ V 0 ω m) P := fun m ↦ by
      have hm : MemLp (fun ω ↦ V 0 ω m) 2 P :=
        (EuclideanSpace.proj (𝕜 := ℝ) m).comp_memLp' hV0_L2
      exact hm.integrable one_le_two
    rw [eval_integral_piLp hint_coord k]
    fin_cases k
    · change ∫ ω, V 0 ω 0 ∂P = θ 0
      rw [hV0_coord0, integral_add (hA0_L2.integrable one_le_two) (hE0_L2.integrable one_le_two),
        hA0_mean, hE0_mean, add_zero]
      rfl
    · change ∫ ω, V 0 ω 1 ∂P = θ 1
      rw [hV0_coord1, hB0_mean]
      rfl
  have hcov_A0_E0 : cov[A0, E0; P] = 0 := by
    rw [covariance_eq_sub hA0_L2 hE0_L2, hE0_mean, mul_zero, sub_zero]
    have hind : IndepFun (fun ω ↦ h j (S 0 ω) * U (S 0 ω) * h j (S 0 ω)) (ε 0) P :=
      hindep_S0_ε0.comp (((hb.measurable j).mul hU_meas).mul (hb.measurable j)) measurable_id
    have heq : (A0 * E0) = fun ω ↦ (h j (S 0 ω) * U (S 0 ω) * h j (S 0 ω)) * ε 0 ω := by
      ext ω; dsimp [A0, E0]; ring
    have hmeas1 : AEStronglyMeasurable (fun ω ↦ h j (S 0 ω) * U (S 0 ω) * h j (S 0 ω)) P :=
      ((((hb.measurable j).comp (hS.measurable 0)).mul (hU_meas.comp (hS.measurable 0))).mul
        ((hb.measurable j).comp (hS.measurable 0))).aestronglyMeasurable
    change ∫ ω, (A0 * E0) ω ∂P = 0
    rw [heq, hind.integral_fun_mul_eq_mul_integral hmeas1 (hε_meas 0).aestronglyMeasurable,
      hε_mean, mul_zero]
  have hcov_E0_B0 : cov[E0, B0; P] = 0 := by
    rw [covariance_eq_sub hE0_L2 hB0_L2, hE0_mean, zero_mul, sub_zero]
    have hind : IndepFun (fun ω ↦ h j (S 0 ω) * h j (S 0 ω) * X (S 0 ω)) (ε 0) P :=
      hindep_S0_ε0.comp (((hb.measurable j).mul (hb.measurable j)).mul hX_meas) measurable_id
    have heq : (E0 * B0) = fun ω ↦ (h j (S 0 ω) * h j (S 0 ω) * X (S 0 ω)) * ε 0 ω := by
      ext ω; dsimp [E0, B0]; ring
    have hmeas1 : AEStronglyMeasurable (fun ω ↦ h j (S 0 ω) * h j (S 0 ω) * X (S 0 ω)) P :=
      ((((hb.measurable j).comp (hS.measurable 0)).mul
        ((hb.measurable j).comp (hS.measurable 0))).mul
        (hX_meas.comp (hS.measurable 0))).aestronglyMeasurable
    change ∫ ω, (E0 * B0) ω ∂P = 0
    rw [heq, hind.integral_fun_mul_eq_mul_integral hmeas1 (hε_meas 0).aestronglyMeasurable,
      hε_mean, mul_zero]
  have hvar_A0 : Var[A0; P] = basisProductVar μ h U j := by
    rw [variance_eq_sub hA0_L2, hA0_mean, basisProductVar_def]
    congr 1
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ (h j s * U s) ^ 2)
      ((((hb.measurable j).mul hU_meas).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    exact h1.symm
  have hvar_B0 : Var[B0; P] = basisProductVar μ h X j := by
    rw [variance_eq_sub hB0_L2, hB0_mean, basisProductVar_def]
    congr 1
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ (h j s * X s) ^ 2)
      ((((hb.measurable j).mul hX_meas).pow_const 2).aestronglyMeasurable (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    exact h1.symm
  have hcov_A0_B0 : cov[A0, B0; P] = basisProductCov μ h X U j := by
    rw [covariance_eq_sub hA0_L2 hB0_L2, hA0_mean, hB0_mean, basisProductCov_def]
    congr 1
    have h1 := integral_map (hS.measurable 0).aemeasurable
      (f := fun s ↦ (h j s * X s) * (h j s * U s))
      ((((hb.measurable j).mul hX_meas).mul ((hb.measurable j).mul hU_meas)).aestronglyMeasurable
        (μ := P.map (S 0)))
    rw [hS.map_eq 0] at h1
    change ∫ ω, A0 ω * B0 ω ∂P = _
    have hcomm : ∫ ω, A0 ω * B0 ω ∂P =
        ∫ ω, (h j (S 0 ω) * X (S 0 ω)) * (h j (S 0 ω) * U (S 0 ω)) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω ↦ mul_comm _ _)
    rw [hcomm, ← h1]
  have hS_psd : (TauCeti.covMatrix (P.map (V 0))).PosSemidef := posSemidef_covMatrix_map hV0_L2
  have hS00 : TauCeti.covMatrix (P.map (V 0)) 0 0 = basisProductVar μ h U j + σ_ε ^ 2 := by
    rw [covMatrix_map_apply hV0_L2 0 0, hV0_coord0]
    change cov[A0 + E0, A0 + E0; P] = _
    rw [covariance_self (hA0_L2.add hE0_L2).aestronglyMeasurable.aemeasurable,
      variance_add hA0_L2 hE0_L2, hvar_A0, hcov_A0_E0, hE0_var]
    ring
  have hS01 : TauCeti.covMatrix (P.map (V 0)) 0 1 = basisProductCov μ h X U j := by
    rw [covMatrix_map_apply hV0_L2 0 1, hV0_coord0, hV0_coord1]
    change cov[A0 + E0, B0; P] = _
    rw [covariance_add_left hA0_L2 hE0_L2 hB0_L2, hcov_A0_B0, hcov_E0_B0, add_zero]
  have hS10 : TauCeti.covMatrix (P.map (V 0)) 1 0 = basisProductCov μ h X U j := by
    rw [TauCeti.covMatrix_apply_comm, hS01]
  have hS11 : TauCeti.covMatrix (P.map (V 0)) 1 1 = basisProductVar μ h X j := by
    rw [covMatrix_map_apply hV0_L2 1 1, hV0_coord1,
      covariance_self hB0_L2.aestronglyMeasurable.aemeasurable, hvar_B0]
  let S_mat : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.covMatrix (P.map (V 0))
  have hclt := tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    (P' := multivariateGaussian 0 S_mat) (Z := id) hV_iid.iIndepFun
    (fun k ↦ hV_iid.identDistrib k 0) hV0_L2 HasLaw.id
  rw [hV0_mean] at hclt
  let V_bar : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
    fun n ω ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, V k ω
  have hclt_bar : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (V_bar n ω - θ))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (fun _ ↦ P)
      (multivariateGaussian 0 S_mat) := by
    have hV_bar_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ √(n : ℝ) • (V_bar n ω - θ)) P := fun n ↦
      (measurable_const_smul √(n : ℝ)).comp_aemeasurable
        (((measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable
          (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
            (hV_iid.measurable k).aemeasurable)).sub_const θ)
    refine hclt.congr_ae_eventually_eq hV_bar_meas (ae_of_all _ fun ω ↦ ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hscale : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
      field_simp [hn_pos.ne', hsqrt_ne]
      exact hsq
    ext k
    simp only [V_bar, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [mul_sub, ← mul_assoc, hscale, mul_sub]
    congr 1
    field_simp [hsqrt_ne]
    rw [hsq, mul_comm]
  let g_div : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 / z 1
  let grad : EuclideanSpace ℝ (Fin 2) :=
    toLp 2 ![1 / basisCoeff μ h X j, -basisCoeff μ h U j / (basisCoeff μ h X j) ^ 2]
  have hθ1_ne : θ 1 ≠ 0 := hαx_ne
  have hg_fderiv : HasFDerivAt g_div (innerSL ℝ grad) θ := hasFDerivAt_coord_div hθ1_ne
  have hV_bar_meas0 : ∀ n : ℕ, AEMeasurable (V_bar n) P := fun n ↦
    (measurable_const_smul (n : ℝ)⁻¹).comp_aemeasurable
      (Finset.aemeasurable_fun_sum (Finset.range n) fun k _ ↦
        (hV_iid.measurable k).aemeasurable)
  have hg_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦ g_div (V_bar n ω)) P := fun n ↦ by
    have h0 : AEMeasurable (fun ω ↦ V_bar n ω 0) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.comp_aemeasurable (hV_bar_meas0 n)
    have h1 : AEMeasurable (fun ω ↦ V_bar n ω 1) P :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).measurable.comp_aemeasurable (hV_bar_meas0 n)
    exact h0.div h1
  have hquad_eq : grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp = projAsympVar μ h X U σ_ε j := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, grad, Matrix.cons_val_zero,
      Matrix.cons_val_one, S_mat, hS00, hS01, hS10, hS11, projAsympVar_def]
    field_simp [hαx_ne]
    ring
  have hvar_nn : NNReal.mk (grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp)
      (hS_psd.dotProduct_mulVec_nonneg grad.ofLp) =
      (projAsympVar μ h X U σ_ε j).toNNReal := by
    apply NNReal.coe_injective
    change grad.ofLp ⬝ᵥ S_mat.mulVec grad.ofLp = ((projAsympVar μ h X U σ_ε j).toNNReal : ℝ)
    rw [hquad_eq, Real.coe_toNNReal _ (projAsympVar_nonneg (hb.memLp_four j) hX hU σ_ε)]
  have hr_top : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta := tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt
    hS_psd hr_top hclt_bar HasLaw.id hg_meas hg_fderiv (hvar_nn.symm ▸ hW)
  have htarget_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      √(n : ℝ) * (projCandidateEst β X U h S ε j n ω -
        (β + confounderExposureRatio μ h X U j))) P := fun n ↦
    (measurable_const.mul ((measurable_projCandidateEst hX_meas hU_meas hb.measurable
      hS.measurable hε_meas β j n).sub measurable_const)).aemeasurable
  have hae_X := ae_tendsto_inv_nat_dotProduct_basisEvalVec_exposureVec hb hS hX_meas
    (hX.mono_exponent (by norm_num)) j
  refine hdelta.congr_ae_eventually_eq htarget_meas ?_
  filter_upwards [hae_X] with ω hωX
  filter_upwards [hωX.eventually_ne hαx_ne] with n hn_ne
  have hn0 : (n : ℝ)⁻¹ ≠ 0 := left_ne_zero_of_mul hn_ne
  have hdotX_ne : dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) ≠ 0 :=
    right_ne_zero_of_mul hn_ne
  have hV_bar0 : V_bar n ω 0 =
      (n : ℝ)⁻¹ * (dotProduct (basisEvalVec h S n j ω) (confounderVec U S n ω) +
        dotProduct (basisEvalVec h S n j ω) (noiseVec ε n ω)) := by
    have hsum_eq : (∑ k ∈ Finset.range n, V k ω) 0 =
        ∑ k ∈ Finset.range n, V k ω 0 :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) (fun k ↦ V k ω) (Finset.range n)
    simp only [V_bar, PiLp.smul_apply, smul_eq_mul]
    rw [hsum_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ V k ω 0) n]
    simp only [V, Φ, Matrix.cons_val_zero, dotProduct, basisEvalVec_apply,
      confounderVec_apply, noiseVec_apply, ← Finset.sum_add_distrib, mul_add]
  have hV_bar1 : V_bar n ω 1 =
      (n : ℝ)⁻¹ * dotProduct (basisEvalVec h S n j ω) (exposureVec X S n ω) := by
    have hsum_eq : (∑ k ∈ Finset.range n, V k ω) 1 =
        ∑ k ∈ Finset.range n, V k ω 1 :=
      map_sum (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (fun k ↦ V k ω) (Finset.range n)
    simp only [V_bar, PiLp.smul_apply, smul_eq_mul]
    rw [hsum_eq, ← Fin.sum_univ_eq_sum_range (fun k ↦ V k ω 1) n]
    simp only [V, Φ, Matrix.cons_val_one, Matrix.cons_val_fin_one, dotProduct, basisEvalVec_apply,
      exposureVec_apply]
  have hg_θ : g_div θ = confounderExposureRatio μ h X U j := by
    rw [confounderExposureRatio_def]
    rfl
  rw [(projCandidateEst_eq_of_dotProduct_ne_zero β X U h S ε j n ω hdotX_ne).2, hg_θ]
  dsimp only [g_div]
  rw [hV_bar0, hV_bar1, mul_div_mul_left _ _ hn0, add_div]
  ring

/-- Consistency in probability `projCandidateEst → β + r_{j,d}` on `samplingMeasure D f_S` for any
candidate basis direction `j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d`. -/
theorem tendstoInMeasure_projCandidateEst {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d) :
    TendstoInMeasure P (projCandidateEst β X U h S ε j)
      atTop (fun _ ↦ β + confounderExposureRatio (samplingMeasure D f_S) h X U j) :=
  tendstoInMeasure_projCandidateEst_measure hb hX_meas (hX.mono_exponent (by norm_num))
    hU_meas (hU.mono_exponent (by norm_num)) hS hε_indep hε_meas hε_ident hSε hε_L2 hε_mean β hj

/-- Asymptotic normality `√n * (projCandidateEst - (β + r_{j,d})) → N(0, σ²_{j,d})` on
`samplingMeasure D f_S` for any candidate basis direction
`j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d`. -/
theorem tendstoInDistribution_projCandidateEst {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σ_ε : ℝ} (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ_ε ^ 2)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0 (projAsympVar (samplingMeasure D f_S) h X U σ_ε j).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        √(n : ℝ) * (projCandidateEst β X U h S ε j n ω -
          (β + confounderExposureRatio (samplingMeasure D f_S) h X U j)))
      atTop W (fun _ ↦ P) P' :=
  tendstoInDistribution_projCandidateEst_measure hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean hε_var β hj hW

/-- For an unconfounded exposure direction `j ∈ unconfoundedIndices μ h X U d`, `basisProductVar`
reduces to `∫ (h_j * U)² dμ` and `projAsympVar` simplifies to
`((∫ (h_j * U)² dμ) + σ_ε²) / (α_X^(j))²`. -/
theorem projAsympVar_eq_of_mem_unconfoundedIndices {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} (σ_ε : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices μ h X U d) :
    basisProductVar μ h U j = ∫ s, (h j s * U s) ^ 2 ∂μ ∧
      projAsympVar μ h X U σ_ε j =
        ((∫ s, (h j s * U s) ^ 2 ∂μ) + σ_ε ^ 2) / (basisCoeff μ h X j) ^ 2 := by
  have hαu : basisCoeff μ h U j = 0 := (mem_unconfoundedIndices_iff.mp hj).2
  have hvar : basisProductVar μ h U j = ∫ s, (h j s * U s) ^ 2 ∂μ := by
    rw [basisProductVar_def, hαu]
    simp
  refine ⟨hvar, ?_⟩
  rw [projAsympVar_def, hvar, hαu]
  simp

/-- Consistency in probability `projCandidateEst → β` for any valid unconfounded direction
`j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d`. -/
theorem tendstoInMeasure_projCandidateEst_of_mem_unconfoundedIndices
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d) :
    TendstoInMeasure P (projCandidateEst β X U h S ε j) atTop (fun _ ↦ β) := by
  obtain ⟨hαx, hαu⟩ := mem_unconfoundedIndices_iff.mp hj
  have hj_exp : j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d :=
    mem_exposureSupportIndices_iff.mpr hαx
  have hlim := tendstoInMeasure_projCandidateEst hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean β hj_exp
  have hrat : confounderExposureRatio (samplingMeasure D f_S) h X U j = 0 := by
    rw [confounderExposureRatio_def, hαu, zero_div]
  simpa only [hrat, add_zero] using hlim

/-- Asymptotic normality
`√n * (projCandidateEst - β) → N(0, ((∫ (h_j * U)² dμ) + σ_ε²) / (α_X^(j))²)` for any valid
unconfounded direction `j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d`. -/
theorem tendstoInDistribution_projCandidateEst_of_mem_unconfoundedIndices
    {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {Ω Ω' : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hX_meas : Measurable X) (hX : MemLp X 4 (samplingMeasure D f_S))
    (hU_meas : Measurable U) (hU : MemLp U 4 (samplingMeasure D f_S))
    {S : ℕ → Ω → EuclideanSpace ℝ (Fin dim)} (hS : IsIIDSample S (samplingMeasure D f_S) P)
    {ε : ℕ → Ω → ℝ} (hε_indep : iIndepFun ε P) (hε_meas : ∀ i, Measurable (ε i))
    (hε_ident : ∀ i, IdentDistrib (ε i) (ε 0) P P)
    (hSε : IndepFun (fun ω i ↦ S i ω) (fun ω i ↦ ε i ω) P)
    (hε_L2 : MemLp (ε 0) 2 P) (hε_mean : ∫ ω, ε 0 ω ∂P = 0)
    {σ_ε : ℝ} (hε_var : ∫ ω, (ε 0 ω) ^ 2 ∂P = σ_ε ^ 2)
    (β : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d)
    {W : Ω' → ℝ}
    (hW : HasLaw W
      (gaussianReal 0
        ((((∫ s, (h j s * U s) ^ 2 ∂samplingMeasure D f_S) + σ_ε ^ 2) /
          (basisCoeff (samplingMeasure D f_S) h X j) ^ 2).toNNReal)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (projCandidateEst β X U h S ε j n ω - β))
      atTop W (fun _ ↦ P) P' := by
  obtain ⟨hαx, hαu⟩ := mem_unconfoundedIndices_iff.mp hj
  have hj_exp : j ∈ exposureSupportIndices (samplingMeasure D f_S) h X d :=
    mem_exposureSupportIndices_iff.mpr hαx
  have hvar_eq := (projAsympVar_eq_of_mem_unconfoundedIndices σ_ε hj).2
  have hW' : HasLaw W
      (gaussianReal 0 (projAsympVar (samplingMeasure D f_S) h X U σ_ε j).toNNReal) P' := by
    rwa [hvar_eq]
  have hclt := tendstoInDistribution_projCandidateEst hb hX_meas hX hU_meas hU hS hε_indep hε_meas
    hε_ident hSε hε_L2 hε_mean hε_var β hj_exp hW'
  have hrat : confounderExposureRatio (samplingMeasure D f_S) h X U j = 0 := by
    rw [confounderExposureRatio_def, hαu, zero_div]
  simpa only [hrat, add_zero] using hclt

end LargeSampleProperties

end Papers.arxiv_2510_22464
