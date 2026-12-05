module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.BatchMoments

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# GRACE Trajectory Initial-Batch and Centroid Moment Contraction Bounds

Initial `b₀`-batch **GRACE** variance bounds at `i = 0`, measurable block-GRACE helpers, and
one-step centroid **GRACE** squared error contraction bounds along the coupled stochastic **DAMA**
trajectory `damaStochasticRun`.

## Main declarations

* `damaRun_init_centroid_err_le_x`, `damaRun_init_centroid_err_le_y`,
  `damaRun_init_agent_err_le_x`, `damaRun_init_agent_err_le_y`: initial `b₀`-batch GRACE
  estimator variance bounds at `i = 0`.
* `damaRun_centroid_grace_step_le_x`, `damaRun_centroid_grace_step_le_y`: one-step GRACE
  centroid error contraction along `damaStochasticRun` in both online (`isOnline = true`) and
  offline finite-sum (`isOnline = false`) regimes.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 2.3 lines 1033–1075, Section 3.1 lines
  1085–1141, Section 3.3 lines 1623–1663): Algorithm 4, Assumptions 1–3,
  and Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

/-! ### 1. Initial-Batch GRACE Variance Bounds (`i = 0`) -/

private structure PlayerOracle {Ξ : Type*} [MeasurableSpace Ξ] {K d₁ d₂ d : ℕ}
    (ν_data : Fin K → Measure Ξ) (gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d)
    (gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d) (L_f σ : ℝ) : Prop where
  hProb : ∀ k, IsProbabilityMeasure (ν_data k)
  hLf : 0 ≤ L_f
  hMem : ∀ k x y, MemLp (gradQ k x y) 2 (ν_data k)
  hLipQ : ∀ k x₁ x₂ y₁ y₂,
    ∫ ξ, ‖gradQ k x₁ y₁ ξ - gradQ k x₂ y₂ ξ‖ ^ 2 ∂(ν_data k) ≤
      L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)
  hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2
  hUnb : ∀ k x y, ∫ ξ, gradQ k x y ξ ∂(ν_data k) = gradJ k x y
  hVar : ∀ k x y, ∫ ξ, ‖gradQ k x y ξ - gradJ k x y‖ ^ 2 ∂(ν_data k) ≤ σ ^ 2
  hLipJ : ∀ k x₁ x₂ y₁ y₂,
    ‖gradJ k x₁ y₁ - gradJ k x₂ y₂‖ ^ 2 ≤ L_f ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)

private lemma playerOracle_x {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerOracle ν_data gradXQ gradXJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).1
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, hMX, _, hLX, _, hMsX, _, hUX, _, hVX, _⟩
  exact ⟨hP, hLf.le, hMX, hLX, hMsX, hUX, hVX, hLip⟩

private lemma playerOracle_y {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerOracle ν_data gradYQ gradYJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, _, hMY, _, hLY, _, hMsY, _, hUY, _, hVY⟩
  exact ⟨hP, hLf.le, hMY, hLY, hMsY, hUY, hVY, hLip⟩

private lemma memLp_fun_sub' {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω ↦ f ω - g ω) 2 μ := by
  rw [show (fun ω ↦ f ω - g ω) = f - g by ext ω; simp]
  exact hf.sub hg

private lemma centroid_blockCol_eq {K d : ℕ} (x : Fin K → LocalVec d) :
    centroid (blockCol x) = (K : ℝ)⁻¹ • ∑ k : Fin K, x k := by
  rw [centroid_def]; simp_rw [blockSlice_blockCol]

private lemma measurable_batchAvg_comp {α : Type*} [MeasurableSpace α] {m d : ℕ}
    {f : Fin m → α → LocalVec d} (hf : ∀ s, Measurable (f s)) :
    Measurable (fun a ↦ batchAvg fun s ↦ f s a) := by
  simp_rw [batchAvg_def]
  exact (Finset.measurable_sum Finset.univ fun s _ ↦ hf s).const_smul ((m : ℝ)⁻¹)

private lemma PlayerOracle.init_centroid_err_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {K d₁ d₂ d b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hP : PlayerOracle ν_data gradQ gradJ L_f σ) :
    ∫ ω, ‖centroid (blockCol (fun k ↦ damaInitGrad (gradQ k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k) (inp.initBatch ω k)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k))‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (b₀ : ℝ)) := by
  let Z : Ω → BlockVec K d₁ × BlockVec K d₂ := fun ω ↦ ((inp.init ω).x, (inp.init ω).y)
  have hZ : AEMeasurable Z μ :=
    hS.hInitX.aestronglyMeasurable.aemeasurable.prodMk hS.hInitY.aestronglyMeasurable.aemeasurable
  let fx : Fin K → BlockVec K d₁ × BlockVec K d₂ → LocalVec d₁ := fun k z ↦ blockSlice z.1 k
  let fy : Fin K → BlockVec K d₁ × BlockVec K d₂ → LocalVec d₂ := fun k z ↦ blockSlice z.2 k
  have heq : (fun ω ↦ ‖centroid (blockCol (fun k ↦ damaInitGrad (gradQ k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k) (inp.initBatch ω k)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k))‖ ^ 2) =
      fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        (batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (inp.initBatch ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω)))‖ ^ 2 := by
    ext ω; congr 2
    simp only [damaRunState_zero, damaInitGrad_def, fx, fy, Z, centroid_def, blockSlice_sub,
      blockSlice_blockCol]
  rw [heq]
  exact integral_norm_centroid_batchAvg_sub_sq_le (α := BlockVec K d₁ × BlockVec K d₂)
    (Z := Z) (fx := fx) (fy := fy) hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas
    hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hS.hInitLaw k s).1) (fun k s ↦ (hS.hInitLaw k s).2)
    hS.hInitInd
    (fun q₁ q₂ hq ↦ (hS.hInitPair q₁ q₂ hq).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)) measurable_id)
    (fun k ↦ (continuous_blockSlice k).measurable.comp measurable_fst)
    (fun k ↦ (continuous_blockSlice k).measurable.comp measurable_snd)
    (fun k ↦ memLp_blockSlice hS.hInitX k) (fun k ↦ memLp_blockSlice hS.hInitY k)

private lemma PlayerOracle.init_agent_err_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ d b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hP : PlayerOracle ν_data gradQ gradJ L_f σ) :
    (K : ℝ)⁻¹ * ∫ ω, ‖blockCol (fun k ↦ damaInitGrad (gradQ k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k) (inp.initBatch ω k)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k)‖ ^ 2 ∂μ ≤
      σ ^ 2 / (b₀ : ℝ) := by
  let Z : Ω → BlockVec K d₁ × BlockVec K d₂ := fun ω ↦ ((inp.init ω).x, (inp.init ω).y)
  have hZ : AEMeasurable Z μ :=
    hS.hInitX.aestronglyMeasurable.aemeasurable.prodMk hS.hInitY.aestronglyMeasurable.aemeasurable
  let fx : Fin K → BlockVec K d₁ × BlockVec K d₂ → LocalVec d₁ := fun k z ↦ blockSlice z.1 k
  let fy : Fin K → BlockVec K d₁ × BlockVec K d₂ → LocalVec d₂ := fun k z ↦ blockSlice z.2 k
  have heq : (fun ω ↦ ‖blockCol (fun k ↦ damaInitGrad (gradQ k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k) (inp.initBatch ω k)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y k)‖ ^ 2) =
      fun ω ↦ ‖blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx k (Z ω)) (fy k (Z ω)) (inp.initBatch ω k s)) -
          gradJ k (fx k (Z ω)) (fy k (Z ω))‖ ^ 2 := by
    ext ω; congr 2; apply blockVec_ext; intro k
    simp [damaRunState_zero, damaInitGrad_def, fx, fy, Z]
  rw [heq]
  exact integral_norm_blockCol_batchAvg_sub_sq_le (α := BlockVec K d₁ × BlockVec K d₂)
    (Z := Z) (fx := fx) (fy := fy) hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas
    hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hS.hInitLaw k s).1) (fun k s ↦ (hS.hInitLaw k s).2)
    hS.hInitInd
    (fun q₁ q₂ hq ↦ (hS.hInitPair q₁ q₂ hq).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)) measurable_id)
    (fun k ↦ (continuous_blockSlice k).measurable.comp measurable_fst)
    (fun k ↦ (continuous_blockSlice k).measurable.comp measurable_snd)
    (fun k ↦ memLp_blockSlice hS.hInitX k) (fun k ↦ memLp_blockSlice hS.hInitY k)

/-- Initial primal centroid **GRACE** squared error bound
`𝔼‖s^x_{c,0}‖² ≤ σ² / (K b₀)` at `i = 0`. -/
theorem damaRun_init_centroid_err_le_x {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    ∫ ω, ‖centroidGradErrX gradXJ (damaRunMx M gradXQ gradYQ μx μy β inp 0 ω)
        (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (b₀ : ℝ)) := by
  simpa only [centroidGradErrX_def, damaRunMx_zero, damaRunState_zero, stackedGradX_def] using
    (playerOracle_x hO).init_centroid_err_le hS

/-- Initial dual centroid **GRACE** squared error bound
`𝔼‖s^y_{c,0}‖² ≤ σ² / (K b₀)` at `i = 0`. -/
theorem damaRun_init_centroid_err_le_y {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    ∫ ω, ‖centroidGradErrY gradYJ (damaRunMy M gradXQ gradYQ μx μy β inp 0 ω)
        (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y‖ ^ 2 ∂μ ≤
      σ ^ 2 / ((K : ℝ) * (b₀ : ℝ)) := by
  simpa only [centroidGradErrY_def, damaRunMy_zero, damaRunState_zero, stackedGradY_def] using
    (playerOracle_y hO).init_centroid_err_le hS

/-- Initial network-averaged primal **GRACE** squared error bound
`K⁻¹ 𝔼‖M_{x,0} - ∇_x J_0‖² ≤ σ² / b₀` at `i = 0`. -/
theorem damaRun_init_agent_err_le_x {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaRunMx M gradXQ gradYQ μx μy β inp 0 ω -
        stackedGradX gradXJ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y‖ ^ 2 ∂μ ≤
      σ ^ 2 / (b₀ : ℝ) := by
  simpa only [damaRunMx_zero, damaRunState_zero, stackedGradX_def] using
    (playerOracle_x hO).init_agent_err_le hS

/-- Initial network-averaged dual **GRACE** squared error bound
`K⁻¹ 𝔼‖M_{y,0} - ∇_y J_0‖² ≤ σ² / b₀` at `i = 0`. -/
theorem damaRun_init_agent_err_le_y {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero b₀] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaRunMy M gradXQ gradYQ μx μy β inp 0 ω -
        stackedGradY gradYJ (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp 0 ω).y‖ ^ 2 ∂μ ≤
      σ ^ 2 / (b₀ : ℝ) := by
  simpa only [damaRunMy_zero, damaRunState_zero, stackedGradY_def] using
    (playerOracle_y hO).init_agent_err_le hS

/-! ### 2. Measurable Step Setup and Centroid GRACE Step Contraction -/

/-- Measurability of the `false` (`1 - p`) branch of `damaBlockGraceStep` on history tuples. -/
theorem measurable_damaBlockGrace_false_of_H {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2)
    (β : ℝ) {mProj : PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ ×
        PrimalDualState K d₁ d₂ → BlockVec K d}
    (hmProj : Measurable mProj) :
    Measurable fun p :
        (PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂) ×
          (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
      damaBlockGraceStep gradQ β false (mProj p.1) p.1.1.x p.1.2.2.2.x p.1.1.y p.1.2.2.2.y
        p.2.1 p.2.2 := by
  let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
  let fx0 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.1.x k
  let fy0 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.1.y k
  let fx1 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.2.2.2.x k
  let fy1 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.2.2.2.y k
  have hfx0 : ∀ k, Measurable (fx0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_x.comp measurable_fst)
  have hfy0 : ∀ k, Measurable (fy0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_y.comp measurable_fst)
  have hfx1 : ∀ k, Measurable (fx1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_x.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfy1 : ∀ k, Measurable (fy1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have heq : (fun p : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
        damaBlockGraceStep gradQ β false (mProj p.1) p.1.1.x p.1.2.2.2.x p.1.1.y p.1.2.2.2.y
          p.2.1 p.2.2) =
      fun p ↦ blockCol fun k ↦
        (1 - β) • (blockSlice (mProj p.1) k -
            batchAvg fun s ↦ gradQ k (fx0 k p.1) (fy0 k p.1) (p.2.2 k s)) +
          batchAvg fun s ↦ gradQ k (fx1 k p.1) (fy1 k p.1) (p.2.2 k s) := by
    ext p q; simp [damaBlockGraceStep_def, fx0, fy0, fx1, fy1]
  rw [heq]
  refine continuous_blockCol.measurable.comp (Measurable.of_eval fun k ↦ ?_)
  have hM : Measurable fun p : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
      blockSlice (mProj p.1) k :=
    (continuous_blockSlice k).measurable.comp (hmProj.comp measurable_fst)
  have hB0 : Measurable fun p : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
      batchAvg fun s ↦ gradQ k (fx0 k p.1) (fy0 k p.1) (p.2.2 k s) :=
    measurable_batchAvg_comp fun s ↦ (hMeas k).comp
      (((hfx0 k).comp measurable_fst).prodMk (((hfy0 k).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))))
  have hB1 : Measurable fun p : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
      batchAvg fun s ↦ gradQ k (fx1 k p.1) (fy1 k p.1) (p.2.2 k s) :=
    measurable_batchAvg_comp fun s ↦ (hMeas k).comp
      (((hfx1 k).comp measurable_fst).prodMk (((hfy1 k).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))))
  exact ((hM.sub hB0).const_smul (1 - β)).add hB1

/-- Measurability of the `true` (`p`) branch of `damaBlockGraceStep` on history tuples. -/
theorem measurable_damaBlockGrace_true_of_H {K d₁ d₂ d B b : ℕ} {Ξ : Type*}
    [MeasurableSpace Ξ] {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    (hMeas : ∀ k, Measurable fun p : LocalVec d₁ × LocalVec d₂ × Ξ ↦ gradQ k p.1 p.2.1 p.2.2) :
    Measurable fun p :
        (PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂) ×
          (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
      blockCol fun k ↦ batchAvg fun s ↦
        gradQ k (blockSlice p.1.2.2.2.x k) (blockSlice p.1.2.2.2.y k) (p.2.1 k s) := by
  let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
  have hfx1 : ∀ k, Measurable fun z : H ↦ blockSlice z.2.2.2.x k := fun k ↦
    (continuous_blockSlice k).measurable.comp
      (measurable_primalDualState_x.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfy1 : ∀ k, Measurable fun z : H ↦ blockSlice z.2.2.2.y k := fun k ↦
    (continuous_blockSlice k).measurable.comp
      (measurable_primalDualState_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  refine continuous_blockCol.measurable.comp (Measurable.of_eval fun k ↦ ?_)
  exact measurable_batchAvg_comp fun s ↦ (hMeas k).comp
    (((hfx1 k).comp measurable_fst).prodMk (((hfy1 k).comp measurable_fst).prodMk
      ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp
        (measurable_fst.comp measurable_snd)))))

private lemma PlayerOracle.step_grace_setup {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ d b₀ B b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν_data : Fin K → Measure Ξ} {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hP : PlayerOracle ν_data gradQ gradJ L_f σ)
    {i : ℕ} (hi : i < T) :
    let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
    let Z := damaStepHistory M gradXQ gradYQ μx μy β inp i
    let fx0 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.1.x k
    let fy0 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.1.y k
    let fx1 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.2.2.2.x k
    let fy1 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.2.2.2.y k
    AEMeasurable Z μ ∧
      (∀ k, Measurable (fx0 k)) ∧ (∀ k, Measurable (fy0 k)) ∧
      (∀ k, Measurable (fx1 k)) ∧ (∀ k, Measurable (fy1 k)) ∧
      (∀ k, MemLp (fun ω ↦ fx0 k (Z ω)) 2 μ) ∧ (∀ k, MemLp (fun ω ↦ fy0 k (Z ω)) 2 μ) ∧
      (∀ k, MemLp (fun ω ↦ fx1 k (Z ω)) 2 μ) ∧ (∀ k, MemLp (fun ω ↦ fy1 k (Z ω)) 2 μ) ∧
      (∀ ω, Z ω = (damaRunState M gradXQ gradYQ μx μy β inp i ω,
        damaRunMx M gradXQ gradYQ μx μy β inp i ω, damaRunMy M gradXQ gradYQ μx μy β inp i ω,
        damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω)) ∧
      MemLp (fun ω ↦ blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx1 k (Z ω)) (fy1 k (Z ω)) (inp.miniBatch i ω k s)) -
          gradJ k (fx1 k (Z ω)) (fy1 k (Z ω))) 2 μ ∧
      MemLp (fun ω ↦ blockCol fun k ↦
        batchAvg (fun s ↦ gradQ k (fx1 k (Z ω)) (fy1 k (Z ω)) (inp.miniBatch i ω k s) -
            gradQ k (fx0 k (Z ω)) (fy0 k (Z ω)) (inp.miniBatch i ω k s)) -
          (gradJ k (fx1 k (Z ω)) (fy1 k (Z ω)) - gradJ k (fx0 k (Z ω)) (fy0 k (Z ω)))) 2 μ := by
  intro H Z fx0 fy0 fx1 fy1
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  have hs1 := memLp_damaStochasticRun hO hS (i + 1) hi
  have hZ : AEMeasurable Z μ :=
    damaStepHistory_aemeasurable ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1⟩
  have hZ_eq : ∀ ω, Z ω = (damaRunState M gradXQ gradYQ μx μy β inp i ω,
      damaRunMx M gradXQ gradYQ μx μy β inp i ω, damaRunMy M gradXQ gradYQ μx μy β inp i ω,
      damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω) :=
    fun ω ↦ damaStepHistory_def M gradXQ gradYQ μx μy β inp i ω
  have hfx0_m : ∀ k, Measurable (fx0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_x.comp measurable_fst)
  have hfy0_m : ∀ k, Measurable (fy0 k) := fun k ↦
    (continuous_blockSlice k).measurable.comp (measurable_primalDualState_y.comp measurable_fst)
  have hfx1_m : ∀ k, Measurable (fx1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_x.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfy1_m : ∀ k, Measurable (fy1 k) := fun k ↦ (continuous_blockSlice k).measurable.comp
    (measurable_primalDualState_y.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have hfx0 : ∀ k, MemLp (fun ω ↦ fx0 k (Z ω)) 2 μ := fun k ↦ by
    simp only [fx0, hZ_eq]; exact memLp_blockSlice hs.1 k
  have hfy0 : ∀ k, MemLp (fun ω ↦ fy0 k (Z ω)) 2 μ := fun k ↦ by
    simp only [fy0, hZ_eq]; exact memLp_blockSlice hs.2.1 k
  have hfx1 : ∀ k, MemLp (fun ω ↦ fx1 k (Z ω)) 2 μ := fun k ↦ by
    simp only [fx1, hZ_eq]; exact memLp_blockSlice hs1.1 k
  have hfy1 : ∀ k, MemLp (fun ω ↦ fy1 k (Z ω)) 2 μ := fun k ↦ by
    simp only [fy1, hZ_eq]; exact memLp_blockSlice hs1.2.1 k
  have hm := (hS.hStep i hi).2.1
  have hMiniG := memLp_batchAvg_localGrad hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas hP.hUnb
    hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2) hm.2.1 hm.2.2
    hfx1_m hfy1_m hfx1 hfy1
  have hMiniD := memLp_batchAvg_localGrad_diff hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas hP.hUnb
    hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2) hm.2.1 hm.2.2
    hfx0_m hfy0_m hfx1_m hfy1_m hfx0 hfy0 hfx1 hfy1
  exact ⟨hZ, hfx0_m, hfy0_m, hfx1_m, hfy1_m, hfx0, hfy0, hfx1, hfy1, hZ_eq, hMiniG, hMiniD⟩

private lemma PlayerOracle.centroid_grace_step_le {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {K d₁ d₂ d b₀ B b : ℕ} [NeZero K] [NeZero B] [NeZero b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hP : PlayerOracle ν_data gradQ gradJ L_f σ) {i : ℕ}
    (hOff : isOnline = false → ∀ ω k,
      batchAvg (fun s : Fin B ↦
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) =
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))
    {MSeq : ℕ → Ω → BlockVec K d}
    {mProj : PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ ×
        PrimalDualState K d₁ d₂ → BlockVec K d}
    (hmProj : Measurable mProj)
    (hmEq : ∀ ω, MSeq i ω = mProj (damaStepHistory M gradXQ gradYQ μx μy β inp i ω))
    (hmSucc : ∀ ω, MSeq (i + 1) ω = damaBlockGraceStep gradQ β (inp.coin i ω) (MSeq i ω)
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
      (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
      (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
      (inp.largeBatch i ω) (inp.miniBatch i ω))
    (hM_L2 : MemLp (MSeq i) 2 μ) (hi : i < T) :
    ∫ ω, ‖centroid (MSeq (i + 1) ω - blockCol fun k ↦
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * ∫ ω, ‖centroid (MSeq i ω - blockCol fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k))‖ ^ 2 ∂μ +
        p * (onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ))) +
        (1 - p) * (2 * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) *
            ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
                ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ)) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  have hs1 := memLp_damaStochasticRun hO hS (i + 1) hi
  obtain ⟨hZ, hfx0_m, hfy0_m, hfx1_m, hfy1_m, hfx0, hfy0, hfx1, hfy1, hZ_eq, hMiniG, hMiniD⟩ :=
    hP.step_grace_setup hO hS hi
  let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
  let Z := damaStepHistory M gradXQ gradYQ μx μy β inp i
  let fx0 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.1.x k
  let fy0 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.1.y k
  let fx1 : Fin K → H → LocalVec d₁ := fun k z ↦ blockSlice z.2.2.2.x k
  let fy1 : Fin K → H → LocalVec d₂ := fun k z ↦ blockSlice z.2.2.2.y k
  let hm := (hS.hStep i hi).2.1
  let hCoin := (hS.hStep i hi).1
  have hGradJ : ∀ k, Measurable fun p' : LocalVec d₁ × LocalVec d₂ ↦ gradJ k p'.1 p'.2 :=
    fun k ↦ (continuous_of_localLip_sq hP.hLf (hP.hLipJ k)).measurable
  have hGradJ1_m : Measurable fun z : H ↦ blockCol fun k ↦ gradJ k (fx1 k z) (fy1 k z) :=
    continuous_blockCol.measurable.comp <| Measurable.of_eval fun k ↦
      (hGradJ k).comp ((hfx1_m k).prodMk (hfy1_m k))
  have hErrPrev_L2 : MemLp (fun ω ↦ centroid (MSeq i ω - blockCol fun k ↦
      gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k))) 2 μ := by
    refine memLp_centroid (memLp_fun_sub' hM_L2 (memLp_blockCol fun k ↦ ?_))
    simpa only [fx0, fy0, hZ_eq] using memLp_of_localLip_sq hP.hLf (hP.hLipJ k) (hfx0 k) (hfy0 k)
  have hMiniDiff_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.miniBatch i ω k s) -
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)
            (inp.miniBatch i ω k s)) -
        (gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)))) 2 μ := by
    have hC := memLp_centroid hMiniD
    simpa only [centroid_blockCol_eq, fx0, fy0, fx1, fy1, hZ_eq] using hC
  have hMiniGrad_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.miniBatch i ω k s)) -
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))) 2 μ := by
    have hC := memLp_centroid hMiniG
    simpa only [centroid_blockCol_eq, fx1, fy1, hZ_eq] using hC
  have hIndFalse : IndepFun (inp.coin i) (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β false
        (MSeq i ω) (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2) μ := by
    have hg : Measurable fun q : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
        ‖centroid (damaBlockGraceStep gradQ β false (mProj q.1) q.1.1.x q.1.2.2.2.x q.1.1.y
            q.1.2.2.2.y q.2.1 q.2.2 -
          blockCol fun k ↦ gradJ k (fx1 k q.1) (fy1 k q.1))‖ ^ 2 :=
      (continuous_norm.pow 2).measurable.comp <| continuous_centroid.measurable.comp <|
        (measurable_damaBlockGrace_false_of_H hP.hMeas β hmProj).sub (hGradJ1_m.comp measurable_fst)
    simpa only [Function.comp_def, id_eq, hmEq, fx1, fy1, hZ_eq] using
      hCoin.2.2.2.comp measurable_id hg
  let uErr : H → LocalVec d := fun z ↦ centroid (mProj z -
    blockCol fun k ↦ gradJ k (fx0 k z) (fy0 k z))
  have hu_m : Measurable uErr := continuous_centroid.measurable.comp <| hmProj.sub <|
    continuous_blockCol.measurable.comp <| Measurable.of_eval fun k ↦
      (hGradJ k).comp ((hfx0_m k).prodMk (hfy0_m k))
  have hu_eq : ∀ ω, uErr (damaStepHistory M gradXQ gradYQ μx μy β inp i ω) =
      centroid (MSeq i ω - blockCol fun k ↦
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) := by
    intro ω
    dsimp only [uErr, fx0, fy0]
    rw [← hmEq ω, hZ_eq ω]
  have hu_L2 : MemLp (fun ω ↦ uErr (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) 2 μ := by
    simpa only [hu_eq] using hErrPrev_L2
  have hOrthDiff := by
    have h0 := integral_inner_centroid_batchAvg_diff_sub_eq_zero hP.hProb hP.hLf hP.hMem hP.hLipQ
      hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2)
      hm.2.1 hm.2.2 hfx0_m hfy0_m hfx1_m hfy1_m hfx0 hfy0 hfx1 hfy1 hu_m hu_L2
    simp_rw [hu_eq] at h0
    simpa only [fx0, fy0, fx1, fy1, hZ_eq] using h0
  have hOrthGrad := by
    have h0 := integral_inner_centroid_batchAvg_sub_eq_zero hP.hProb hP.hLf hP.hMem hP.hLipQ
      hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2)
      hm.2.1 hm.2.2 hfx1_m hfy1_m hfx1 hfy1 hu_m hu_L2
    simp_rw [hu_eq] at h0
    simpa only [fx1, fy1, hZ_eq] using h0
  have hMiniGradBound := by
    simpa only [fx1, fy1, hZ_eq] using
      integral_norm_centroid_batchAvg_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas hP.hUnb
        hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2) hm.2.1 hm.2.2
        hfx1_m hfy1_m hfx1 hfy1
  have hMiniDiffBound : ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
      (batchAvg (fun s ↦ gradQ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.miniBatch i ω k s) -
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)
            (inp.miniBatch i ω k s)) -
        (gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)))‖ ^ 2 ∂μ ≤
      L_f ^ 2 / ((K : ℝ) * (b : ℝ)) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
            ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
    have hB := integral_norm_centroid_batchAvg_diff_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ
      hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2)
      hm.2.1 hm.2.2 hfx0_m hfy0_m hfx1_m hfy1_m hfx0 hfy0 hfx1 hfy1
    simp only [hZ_eq] at hB
    refine hB.trans_eq ?_
    have hSumK : ∑ k : Fin K, ∫ ω, (‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp
            (i + 1) ω).x k - blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k‖ ^ 2 +
          ‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k -
            blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k‖ ^ 2) ∂μ =
        ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
            ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ := by
      have hterm : ∀ k : Fin K, Integrable (fun ω ↦
          ‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k -
            blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k‖ ^ 2 +
          ‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k -
            blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k‖ ^ 2) μ := fun k ↦ by
        have hx := memLp_fun_sub' (hfx1 k) (hfx0 k)
        have hy := memLp_fun_sub' (hfy1 k) (hfy0 k)
        simp only [hZ_eq] at hx hy
        exact (hx.integrable_norm_pow two_ne_zero).add (hy.integrable_norm_pow two_ne_zero)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hterm k]
      congr 1; ext ω
      simp only [Finset.sum_add_distrib, ← blockSlice_sub, ← norm_blockVec_sq_eq_sum]
    rw [hSumK]
  have hLargeErr_L2 : MemLp (fun ω ↦ centroid (blockCol (fun k ↦ batchAvg fun s ↦
        gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.largeBatch i ω k s)) -
      blockCol fun k ↦ gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))) 2 μ := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ centroid (blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))) = 0 := by
        ext ω; simp only [Pi.zero_apply, hOff hOn ω, sub_self, centroid_zero]
      rw [h0]; exact MemLp.zero
    · have hl := (hS.hStep i hi).2.2; rw [hOn] at hl; simp only [↓reduceIte] at hl
      have hL := memLp_centroid (memLp_batchAvg_localGrad hP.hProb hP.hLf hP.hMem hP.hLipQ
        hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hl.1 k s).1) (fun k s ↦ (hl.1 k s).2)
        hl.2.1 hl.2.2 hfx1_m hfy1_m hfx1 hfy1)
      have hLeq : (fun ω ↦ centroid (blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))) =
          fun ω ↦ centroid (blockCol fun k ↦ batchAvg (fun s ↦ gradQ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) - gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) := by
        ext ω j; rfl
      rw [hLeq]
      simpa only [hZ_eq] using hL
  have hIndTrue : IndepFun (inp.coin i) (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β true
        (MSeq i ω) (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2) μ := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ ‖centroid (damaBlockGraceStep gradQ β true
            (MSeq i ω) (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
            (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
            (inp.largeBatch i ω) (inp.miniBatch i ω) -
            blockCol fun k ↦ gradJ k
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2) =
          fun _ ↦ 0 := by
        ext ω
        simp only [damaBlockGraceStep_def, damaGraceStep_true, hOff hOn ω, sub_self, centroid_zero,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [h0]
      simpa only [Function.comp_def, id_eq] using hCoin.2.2.2.comp measurable_id measurable_const
    · have hg : Measurable fun q : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
          ‖centroid ((blockCol fun k ↦ batchAvg fun s ↦
              gradQ k (blockSlice q.1.2.2.2.x k) (blockSlice q.1.2.2.2.y k) (q.2.1 k s)) -
            blockCol fun k ↦ gradJ k (fx1 k q.1) (fy1 k q.1))‖ ^ 2 :=
        (continuous_norm.pow 2).measurable.comp <| continuous_centroid.measurable.comp <|
          (measurable_damaBlockGrace_true_of_H hP.hMeas).sub (hGradJ1_m.comp measurable_fst)
      simpa only [Function.comp_def, id_eq, damaBlockGraceStep_def, damaGraceStep_true, fx1, fy1,
        hZ_eq] using hCoin.2.2.2.comp measurable_id hg
  have hLargeBound : ∫ ω, ‖centroid (blockCol (fun k ↦ batchAvg fun s ↦
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2 ∂μ ≤
      onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ)) := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ ‖centroid (blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2) =
          fun _ ↦ 0 := by
        ext ω
        simp only [hOff hOn ω, sub_self, centroid_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      rw [h0, integral_zero]; simp only [onlineIndicator_false, zero_mul, zero_div, le_refl]
    · have hl := (hS.hStep i hi).2.2; rw [hOn] at hl; simp only [↓reduceIte] at hl
      have hB := integral_norm_centroid_batchAvg_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ
        hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hl.1 k s).1) (fun k s ↦ (hl.1 k s).2)
        hl.2.1 hl.2.2 hfx1_m hfy1_m hfx1 hfy1
      have hBeq : (fun ω ↦ ‖centroid (blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2) =
          fun ω ↦ ‖(K : ℝ)⁻¹ • ∑ k : Fin K, (batchAvg (fun s ↦ gradQ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) - gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))‖ ^ 2 := by
        ext ω; congr 2
      rw [hBeq]
      simpa only [onlineIndicator_true, one_mul, hZ_eq] using hB
  simpa only [hmSucc] using
    integral_norm_centroid_damaGraceStep_sub_sq_le gradQ gradJ hS.hp hβ (inp.coin i) (MSeq i)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y)
      (inp.largeBatch i) (inp.miniBatch i) hCoin.1 hCoin.2.1 hCoin.2.2.1 hErrPrev_L2 hLargeErr_L2
      hMiniDiff_L2 hMiniGrad_L2 hIndTrue hIndFalse hOrthDiff hOrthGrad hLargeBound hMiniGradBound
      hMiniDiffBound

/-- Exact offline finite-sum large-batch identity for the `x`-player oracle. -/
theorem offline_largeBatch_eq_gradXJ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {i : ℕ} (hi : i < T) (hOn : isOnline = false) (ω : Ω) (k : Fin K) :
    batchAvg (fun s : Fin B ↦ gradXQ k
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
        (inp.largeBatch i ω k s)) =
      gradXJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) := by
  have h := (hS.hStep i hi).2.2
  rw [hOn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact (h ω k).1

/-- Exact offline finite-sum large-batch identity for the `y`-player oracle. -/
theorem offline_largeBatch_eq_gradYJ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} {μ : Measure Ω} {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    {i : ℕ} (hi : i < T) (hOn : isOnline = false) (ω : Ω) (k : Fin K) :
    batchAvg (fun s : Fin B ↦ gradYQ k
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
        (inp.largeBatch i ω k s)) =
      gradYJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) := by
  have h := (hS.hStep i hi).2.2
  rw [hOn] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact (h ω k).2

/-- One-step primal centroid **GRACE** squared error contraction along `damaStochasticRun`. -/
theorem damaRun_centroid_grace_step_le_x {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero B] [NeZero b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i < T) :
    ∫ ω, ‖centroidGradErrX gradXJ (damaRunMx M gradXQ gradYQ μx μy β inp (i + 1) ω)
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * ∫ ω, ‖centroidGradErrX gradXJ
          (damaRunMx M gradXQ gradYQ μx μy β inp i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2 ∂μ +
        p * (onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ))) +
        (1 - p) * (2 * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) *
            ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
                ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ)) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  simpa only [centroidGradErrX_def, stackedGradX_def] using
    (playerOracle_x hO).centroid_grace_step_le hO hS hβ (offline_largeBatch_eq_gradXJ hS hi)
      (mProj := fun z ↦ z.2.1) (measurable_fst.comp measurable_snd)
      (fun ω ↦ by simp only [damaStepHistory_def]) (fun ω ↦ by simp only [damaRunMx_succ])
      hs.2.2.2.2.1 hi

/-- One-step dual centroid **GRACE** squared error contraction along `damaStochasticRun`. -/
theorem damaRun_centroid_grace_step_le_y {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {K d₁ d₂ b₀ B b : ℕ} [NeZero K] [NeZero B] [NeZero b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν_data : Fin K → Measure Ξ}
    {M : CombinationMatrices K d₁ d₂}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂}
    {μx μy β p L_f σ : ℝ} {isOnline : Bool} {T : ℕ} {inp : DamaRandomInputs Ω Ξ K d₁ d₂ b₀ B b}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ)
    (hS : DamaStochasticSampling μ ν_data M gradXQ gradYQ gradXJ gradYJ μx μy β p isOnline T inp)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) {i : ℕ} (hi : i < T) :
    ∫ ω, ‖centroidGradErrY gradYJ (damaRunMy M gradXQ gradYQ μx μy β inp (i + 1) ω)
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y‖ ^ 2 ∂μ ≤
      (1 - barBeta p β) * ∫ ω, ‖centroidGradErrY gradYJ
          (damaRunMy M gradXQ gradYQ μx μy β inp i ω)
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2 ∂μ +
        p * (onlineIndicator isOnline * σ ^ 2 / ((K : ℝ) * (B : ℝ))) +
        (1 - p) * (2 * β ^ 2 * (σ ^ 2 / ((K : ℝ) * (b : ℝ))) +
          2 * (1 - β) ^ 2 * (L_f ^ 2 / ((K : ℝ) * (b : ℝ))) *
            ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
                ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                  (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ)) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  simpa only [centroidGradErrY_def, stackedGradY_def] using
    (playerOracle_y hO).centroid_grace_step_le hO hS hβ (offline_largeBatch_eq_gradYJ hS hi)
      (mProj := fun z ↦ z.2.2.1) (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (fun ω ↦ by simp only [damaStepHistory_def]) (fun ω ↦ by simp only [damaRunMy_succ])
      hs.2.2.2.2.2 hi

end

end Papers.arxiv_2512_13920
