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

public import Papers.arxiv_2512_13920.GraceTrajectoryMoments

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.L2Space

/-!
# GRACE Trajectory Increment Moment Bounds

One-step network-averaged **GRACE** estimator increment squared-norm bounds
`K⁻¹ 𝔼‖M_{x,i+1} - M_{x,i}‖²` and `K⁻¹ 𝔼‖M_{y,i+1} - M_{y,i}‖²` along the coupled stochastic
**DAMA** trajectory `damaStochasticRun`.

## Main declarations

* `damaRun_increment_grace_step_le_x`: one-step primal **GRACE** increment bound along
  `damaStochasticRun`.
* `damaRun_increment_grace_step_le_y`: one-step dual **GRACE** increment bound along
  `damaStochasticRun`.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 2.3 lines 1033–1075, Section 3.3 lines
  1623–1663): Algorithm 4 and Theorem 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

noncomputable section

private structure PlayerOracleIncr {Ξ : Type*} [MeasurableSpace Ξ] {K d₁ d₂ d : ℕ}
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

private lemma playerOracleIncr_x {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerOracleIncr ν_data gradXQ gradXJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).1
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, hMX, _, hLX, _, hMsX, _, hUX, _, hVX, _⟩
  exact ⟨hP, hLf.le, hMX, hLX, hMsX, hUX, hVX, hLip⟩

private lemma playerOracleIncr_y {K d₁ d₂ : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {ν_data : Fin K → Measure Ξ}
    {gradXQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₁}
    {gradYQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d₂}
    {gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁}
    {gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂} {L_f σ : ℝ}
    (hO : LocalOracleAssumption ν_data gradXQ gradYQ gradXJ gradYJ L_f σ) :
    PlayerOracleIncr ν_data gradYQ gradYJ L_f σ := by
  have hLip := fun k x₁ x₂ y₁ y₂ ↦ (norm_localGrad_sub_sq_le_of_localOracle hO k x₁ x₂ y₁ y₂).2
  rw [localOracleAssumption_iff] at hO
  rcases hO with ⟨hP, hLf, _, _, hMY, _, hLY, _, hMsY, _, hUY, _, hVY⟩
  exact ⟨hP, hLf.le, hMY, hLY, hMsY, hUY, hVY, hLip⟩

private lemma memLp_fun_sub_incr {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun ω ↦ f ω - g ω) 2 μ := by
  rw [show (fun ω ↦ f ω - g ω) = f - g by ext ω; simp]
  exact hf.sub hg

private lemma PlayerOracleIncr.step_grace_setup {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {K d₁ d₂ d b₀ B b : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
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
    (hP : PlayerOracleIncr ν_data gradQ gradJ L_f σ)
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

private lemma PlayerOracleIncr.increment_grace_step_le {Ω Ξ : Type*} [MeasurableSpace Ω]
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
    {gradQ : Fin K → LocalVec d₁ → LocalVec d₂ → Ξ → LocalVec d}
    {gradJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d}
    (hP : PlayerOracleIncr ν_data gradQ gradJ L_f σ) {i : ℕ}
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
    (K : ℝ)⁻¹ * ∫ ω, ‖MSeq (i + 1) ω - MSeq i ω‖ ^ 2 ∂μ ≤
      2 * betaPrime p β * ((K : ℝ)⁻¹ * ∫ ω, ‖MSeq i ω - blockCol fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)‖ ^ 2 ∂μ) +
        (p * (onlineIndicator isOnline * σ ^ 2 / (B : ℝ)) +
          2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
        (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
              ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  have hs1 := memLp_damaStochasticRun hO hS (i + 1) hi
  obtain ⟨hZ, hfx0_m, hfy0_m, hfx1_m, hfy1_m, hfx0, hfy0, hfx1, hfy1, hZ_eq, hMiniG, hMiniD⟩ :=
    hP.step_grace_setup hO hS hi
  let H := PrimalDualState K d₁ d₂ × BlockVec K d₁ × BlockVec K d₂ × PrimalDualState K d₁ d₂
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
  have hErrPrev_L2 : MemLp (fun ω ↦ MSeq i ω - blockCol fun k ↦
      gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) 2 μ := by
    refine memLp_fun_sub_incr hM_L2 (memLp_blockCol fun k ↦ ?_)
    simpa only [hZ_eq] using memLp_of_localLip_sq hP.hLf (hP.hLipJ k) (hfx0 k) (hfy0 k)
  have hTrueDiff_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) 2 μ := by
    refine memLp_blockCol fun k ↦ memLp_fun_sub_incr ?_ ?_
    · simpa only [hZ_eq] using memLp_of_localLip_sq hP.hLf (hP.hLipJ k) (hfx1 k) (hfy1 k)
    · simpa only [hZ_eq] using memLp_of_localLip_sq hP.hLf (hP.hLipJ k) (hfx0 k) (hfy0 k)
  have hMiniDiff_L2 : MemLp (fun ω ↦ blockCol fun k ↦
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
    simpa only [hZ_eq] using hMiniD
  have hMiniGrad_L2 : MemLp (fun ω ↦ blockCol fun k ↦
      (batchAvg (fun s ↦ gradQ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.miniBatch i ω k s)) -
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k))) 2 μ := by
    simpa only [hZ_eq] using hMiniG
  have hLargeErr_L2 : MemLp (fun ω ↦ blockCol (fun k ↦ batchAvg fun s ↦
        gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
          (inp.largeBatch i ω k s)) -
      blockCol fun k ↦ gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
        (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) 2 μ := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) = 0 := by
        ext ω; simp only [Pi.zero_apply, hOff hOn ω, sub_self]
      rw [h0]; exact MemLp.zero
    · have hl := (hS.hStep i hi).2.2; rw [hOn] at hl; simp only [↓reduceIte] at hl
      have hL := memLp_batchAvg_localGrad hP.hProb hP.hLf hP.hMem hP.hLipQ
        hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hl.1 k s).1) (fun k s ↦ (hl.1 k s).2)
        hl.2.1 hl.2.2 hfx1_m hfy1_m hfx1 hfy1
      have hLeq : (fun ω ↦ blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) =
          fun ω ↦ blockCol fun k ↦ batchAvg (fun s ↦ gradQ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) - gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) := by
        ext ω p'; rfl
      rw [hLeq]; simpa only [hZ_eq] using hL
  have hIndFalse : IndepFun (inp.coin i) (fun ω ↦ ‖damaBlockGraceStep gradQ β false
        (MSeq i ω) (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) - MSeq i ω‖ ^ 2) μ := by
    have hg : Measurable fun q : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
        ‖damaBlockGraceStep gradQ β false (mProj q.1) q.1.1.x q.1.2.2.2.x q.1.1.y
            q.1.2.2.2.y q.2.1 q.2.2 - mProj q.1‖ ^ 2 :=
      (continuous_norm.pow 2).measurable.comp <|
        (measurable_damaBlockGrace_false_of_H hP.hMeas β hmProj).sub (hmProj.comp measurable_fst)
    simpa only [Function.comp_def, id_eq, hmEq, hZ_eq] using hCoin.2.2.2.comp measurable_id hg
  have hIndTrue : IndepFun (inp.coin i) (fun ω ↦ ‖damaBlockGraceStep gradQ β true
        (MSeq i ω) (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
        (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
        (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
        (inp.largeBatch i ω) (inp.miniBatch i ω) - MSeq i ω‖ ^ 2) μ := by
    cases hOn : isOnline
    · have hg0 : Measurable fun q : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
          ‖(blockCol fun k ↦ gradJ k (fx1 k q.1) (fy1 k q.1)) - mProj q.1‖ ^ 2 :=
        (continuous_norm.pow 2).measurable.comp <|
          (hGradJ1_m.sub hmProj).comp measurable_fst
      have h0 : (fun ω ↦ ‖damaBlockGraceStep gradQ β true (MSeq i ω)
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).y
            (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y
            (inp.largeBatch i ω) (inp.miniBatch i ω) - MSeq i ω‖ ^ 2) =
          fun ω ↦ ‖(blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) -
            MSeq i ω‖ ^ 2 := by
        ext ω; simp only [damaBlockGraceStep_def, damaGraceStep_true, hOff hOn ω]
      rw [h0]
      simpa only [Function.comp_def, id_eq, hmEq, fx1, fy1, hZ_eq] using
        hCoin.2.2.2.comp measurable_id hg0
    · have hg1 : Measurable fun q : H × (Fin K → Fin B → Ξ) × (Fin K → Fin b → Ξ) ↦
          ‖(blockCol fun k ↦ batchAvg fun s ↦
              gradQ k (blockSlice q.1.2.2.2.x k) (blockSlice q.1.2.2.2.y k) (q.2.1 k s)) -
            mProj q.1‖ ^ 2 :=
        (continuous_norm.pow 2).measurable.comp <|
          (measurable_damaBlockGrace_true_of_H hP.hMeas).sub (hmProj.comp measurable_fst)
      simpa only [Function.comp_def, id_eq, damaBlockGraceStep_def, damaGraceStep_true, hmEq,
        hZ_eq] using hCoin.2.2.2.comp measurable_id hg1
  have hOrthLarge : ∫ ω, ⟪-(MSeq i ω - blockCol fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) +
          blockCol (fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
              gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)),
        blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)⟫ ∂μ = 0 := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ ⟪-(MSeq i ω - blockCol fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) +
          blockCol (fun k ↦
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
              gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)),
        blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)⟫) =
          fun _ ↦ 0 := by
        ext ω; simp only [hOff hOn ω, sub_self, inner_zero_right]
      rw [h0, integral_zero]
    · have hl := (hS.hStep i hi).2.2; rw [hOn] at hl; simp only [↓reduceIte] at hl
      let uLarge : Fin K → H → LocalVec d := fun k z ↦
        -(blockSlice (mProj z) k - gradJ k (fx0 k z) (fy0 k z)) +
          (gradJ k (fx1 k z) (fy1 k z) - gradJ k (fx0 k z) (fy0 k z))
      have hu_m : ∀ k, Measurable (uLarge k) := fun k ↦
        (((continuous_blockSlice k).measurable.comp hmProj).sub
          ((hGradJ k).comp ((hfx0_m k).prodMk (hfy0_m k)))).neg.add
          (((hGradJ k).comp ((hfx1_m k).prodMk (hfy1_m k))).sub
            ((hGradJ k).comp ((hfx0_m k).prodMk (hfy0_m k))))
      have hu_eq : ∀ ω, (blockCol fun k ↦
            uLarge k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) =
          -(MSeq i ω - blockCol fun k ↦
              gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) +
            blockCol (fun k ↦
              gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
                  (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
                gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
                  (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) := by
        intro ω; apply blockVec_ext; intro k
        dsimp only [uLarge, fx0, fy0, fx1, fy1]
        rw [blockSlice_blockCol, blockSlice_add, blockSlice_neg, blockSlice_sub,
          blockSlice_blockCol, blockSlice_blockCol, ← hmEq ω, hZ_eq ω]
      have hu_L2 : ∀ k, MemLp (fun ω ↦
          uLarge k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) 2 μ := fun k ↦ by
        have heq : (fun ω ↦ uLarge k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) =
            fun ω ↦ blockSlice (-(MSeq i ω - blockCol fun j ↦
              gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x j)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y j)) +
              blockCol fun j ↦
                gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x j)
                    (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y j) -
                  gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x j)
                    (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y j)) k := by
          ext ω; rw [← hu_eq ω, blockSlice_blockCol]
        rw [heq]; exact memLp_blockSlice (hErrPrev_L2.neg.add hTrueDiff_L2) k
      have h0 := integral_inner_blockCol_batchAvg_sub_eq_zero hP.hProb hP.hLf hP.hMem hP.hLipQ
        hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hl.1 k s).1) (fun k s ↦ (hl.1 k s).2)
        hl.2.1 hl.2.2 hfx1_m hfy1_m hfx1 hfy1 hu_m hu_L2
      have hcol : ∀ ω, (blockCol fun k ↦
            batchAvg (fun s ↦ gradQ k
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
                (inp.largeBatch i ω k s)) -
              gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)) =
          blockCol (fun k ↦ batchAvg fun s ↦ gradQ k
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) := by
        intro ω; apply blockVec_ext; intro k; simp
      simp_rw [hu_eq] at h0
      simpa only [hZ_eq, hcol] using h0
  let uMini : Fin K → H → LocalVec d := fun k z ↦
    (-β) • (blockSlice (mProj z) k - gradJ k (fx0 k z) (fy0 k z)) +
      (gradJ k (fx1 k z) (fy1 k z) - gradJ k (fx0 k z) (fy0 k z))
  have huMini_m : ∀ k, Measurable (uMini k) := fun k ↦
    ((((continuous_blockSlice k).measurable.comp hmProj).sub
      ((hGradJ k).comp ((hfx0_m k).prodMk (hfy0_m k)))).const_smul (-β)).add
      (((hGradJ k).comp ((hfx1_m k).prodMk (hfy1_m k))).sub
        ((hGradJ k).comp ((hfx0_m k).prodMk (hfy0_m k))))
  have huMini_eq : ∀ ω, (blockCol fun k ↦
        uMini k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) =
      (-β) • (MSeq i ω - blockCol fun k ↦
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) +
        blockCol (fun k ↦
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)) := by
    intro ω; apply blockVec_ext; intro k
    dsimp only [uMini, fx0, fy0, fx1, fy1]
    rw [blockSlice_blockCol, blockSlice_add, blockSlice_smul, blockSlice_sub,
      blockSlice_blockCol, blockSlice_blockCol, ← hmEq ω, hZ_eq ω]
  have huMini_L2 : ∀ k, MemLp (fun ω ↦
      uMini k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) 2 μ := fun k ↦ by
    have heq : (fun ω ↦ uMini k (damaStepHistory M gradXQ gradYQ μx μy β inp i ω)) =
        fun ω ↦ blockSlice ((-β) • (MSeq i ω - blockCol fun j ↦
          gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x j)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y j)) +
          blockCol fun j ↦
            gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x j)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y j) -
              gradJ j (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x j)
                (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y j)) k := by
      ext ω; rw [← huMini_eq ω, blockSlice_blockCol]
    rw [heq]; exact memLp_blockSlice ((hErrPrev_L2.const_smul (-β)).add hTrueDiff_L2) k
  have hOrthMiniDiff := by
    have h0 := integral_inner_blockCol_batchAvg_diff_sub_eq_zero hP.hProb hP.hLf hP.hMem hP.hLipQ
      hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2)
      hm.2.1 hm.2.2 hfx0_m hfy0_m hfx1_m hfy1_m hfx0 hfy0 hfx1 hfy1 huMini_m huMini_L2
    simp_rw [huMini_eq] at h0
    simpa only [hZ_eq] using h0
  have hOrthMiniGrad := by
    have h0 := integral_inner_blockCol_batchAvg_sub_eq_zero hP.hProb hP.hLf hP.hMem hP.hLipQ
      hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2)
      hm.2.1 hm.2.2 hfx1_m hfy1_m hfx1 hfy1 huMini_m huMini_L2
    simp_rw [huMini_eq] at h0
    simpa only [hZ_eq] using h0
  have hTrueDiffBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
      gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
        gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)‖ ^ 2 ∂μ ≤
      L_f ^ 2 * ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
          ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
    have hintL := hTrueDiff_L2.integrable_norm_pow two_ne_zero
    have hintR : Integrable (fun ω ↦ L_f ^ 2 * (‖(damaRunState M gradXQ gradYQ μx μy β inp
          (i + 1) ω).x - (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
        ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
          (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2)) μ :=
      (((hs1.1.sub hs.1).integrable_norm_pow two_ne_zero).add
        ((hs1.2.1.sub hs.2.1).integrable_norm_pow two_ne_zero)).const_mul (L_f ^ 2)
    have hpt : ∀ ω, ‖blockCol fun k ↦
          gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k) -
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)‖ ^ 2 ≤
        L_f ^ 2 * (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
            ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) := fun ω ↦ by
      rw [norm_blockCol_sq]
      calc ∑ k : Fin K, ‖gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp
              (i + 1) ω).x k) (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp
              (i + 1) ω).y k) -
            gradJ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k)‖ ^ 2
          ≤ ∑ k : Fin K, L_f ^ 2 * (‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp
                (i + 1) ω).x k - blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).x k‖ ^
                2 +
              ‖blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k -
                blockSlice (damaRunState M gradXQ gradYQ μx μy β inp i ω).y k‖ ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ hP.hLipJ k _ _ _ _
        _ = L_f ^ 2 * (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
              ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
            simp only [← blockSlice_sub, ← norm_blockVec_sq_eq_sum]
    have hm := mul_le_mul_of_nonneg_left (integral_mono hintL hintR hpt)
      (inv_nonneg.mpr (Nat.cast_nonneg K))
    rw [integral_const_mul] at hm
    nlinarith [hm]
  have hLargeBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol (fun k ↦ batchAvg fun s ↦
          gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) -
        blockCol fun k ↦ gradJ k
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
          (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)‖ ^ 2 ∂μ ≤
      onlineIndicator isOnline * σ ^ 2 / (B : ℝ) := by
    cases hOn : isOnline
    · have h0 : (fun ω ↦ ‖blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)‖ ^ 2) =
          fun _ ↦ 0 := by
        ext ω
        simp only [hOff hOn ω, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      rw [h0, integral_zero, mul_zero]
      simp only [onlineIndicator_false, zero_mul, zero_div, le_refl]
    · have hl := (hS.hStep i hi).2.2; rw [hOn] at hl; simp only [↓reduceIte] at hl
      have hB := integral_norm_blockCol_batchAvg_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ
        hP.hMeas hP.hUnb hP.hVar hP.hLipJ hZ (fun k s ↦ (hl.1 k s).1) (fun k s ↦ (hl.1 k s).2)
        hl.2.1 hl.2.2 hfx1_m hfy1_m hfx1 hfy1
      have hBeq : (fun ω ↦ ‖blockCol (fun k ↦ batchAvg fun s ↦
            gradQ k (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
              (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
              (inp.largeBatch i ω k s)) -
          blockCol fun k ↦ gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)‖ ^ 2) =
          fun ω ↦ ‖blockCol fun k ↦ batchAvg (fun s ↦ gradQ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)
            (inp.largeBatch i ω k s)) - gradJ k
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x k)
            (blockSlice (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y k)‖ ^ 2 := by
        ext ω; congr 2
      rw [hBeq]
      simpa only [onlineIndicator_true, one_mul, hZ_eq] using hB
  have hMiniGradBound := by
    simpa only [hZ_eq] using
      integral_norm_blockCol_batchAvg_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ hP.hMeas hP.hUnb
        hP.hVar hP.hLipJ hZ (fun k s ↦ (hm.1 k s).1) (fun k s ↦ (hm.1 k s).2) hm.2.1 hm.2.2
        hfx1_m hfy1_m hfx1 hfy1
  have hMiniDiffBound : (K : ℝ)⁻¹ * ∫ ω, ‖blockCol fun k ↦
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
      L_f ^ 2 / (b : ℝ) *
        ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
            ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
              (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
    have hB := integral_norm_blockCol_batchAvg_diff_sub_sq_le hP.hProb hP.hLf hP.hMem hP.hLipQ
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
        have hx := memLp_fun_sub_incr (hfx1 k) (hfx0 k)
        have hy := memLp_fun_sub_incr (hfy1 k) (hfy0 k)
        simp only [hZ_eq] at hx hy
        exact (hx.integrable_norm_pow two_ne_zero).add (hy.integrable_norm_pow two_ne_zero)
      rw [← integral_finsetSum Finset.univ fun k _ ↦ hterm k]
      congr 1; ext ω
      simp only [Finset.sum_add_distrib, ← blockSlice_sub, ← norm_blockVec_sq_eq_sum]
    rw [hSumK]
  simpa only [hmSucc] using
    integral_norm_damaGraceStep_sub_prev_sq_le gradQ gradJ hS.hp (inp.coin i) (MSeq i)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp i ω).y)
      (fun ω ↦ (damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y)
      (inp.largeBatch i) (inp.miniBatch i) hCoin.1 hCoin.2.1 hCoin.2.2.1 hErrPrev_L2 hTrueDiff_L2
      hLargeErr_L2 hMiniDiff_L2 hMiniGrad_L2 hIndTrue hIndFalse hOrthLarge hOrthMiniDiff
      hOrthMiniGrad hTrueDiffBound hLargeBound hMiniGradBound hMiniDiffBound

/-- One-step primal **GRACE** estimator increment bound along `damaStochasticRun`. -/
theorem damaRun_increment_grace_step_le_x {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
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
    {i : ℕ} (hi : i < T) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaRunMx M gradXQ gradYQ μx μy β inp (i + 1) ω -
        damaRunMx M gradXQ gradYQ μx μy β inp i ω‖ ^ 2 ∂μ ≤
      2 * betaPrime p β * ((K : ℝ)⁻¹ * ∫ ω, ‖damaRunMx M gradXQ gradYQ μx μy β inp i ω -
          stackedGradX gradXJ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2 ∂μ) +
        (p * (onlineIndicator isOnline * σ ^ 2 / (B : ℝ)) +
          2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
        (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
              ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  simpa only [stackedGradX_def] using
    (playerOracleIncr_x hO).increment_grace_step_le hO hS (offline_largeBatch_eq_gradXJ hS hi)
      (mProj := fun z ↦ z.2.1) (measurable_fst.comp measurable_snd)
      (fun ω ↦ by simp only [damaStepHistory_def]) (fun ω ↦ by simp only [damaRunMx_succ])
      hs.2.2.2.2.1 hi

/-- One-step dual **GRACE** estimator increment bound along `damaStochasticRun`. -/
theorem damaRun_increment_grace_step_le_y {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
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
    {i : ℕ} (hi : i < T) :
    (K : ℝ)⁻¹ * ∫ ω, ‖damaRunMy M gradXQ gradYQ μx μy β inp (i + 1) ω -
        damaRunMy M gradXQ gradYQ μx μy β inp i ω‖ ^ 2 ∂μ ≤
      2 * betaPrime p β * ((K : ℝ)⁻¹ * ∫ ω, ‖damaRunMy M gradXQ gradYQ μx μy β inp i ω -
          stackedGradY gradYJ (damaRunState M gradXQ gradYQ μx μy β inp i ω).x
            (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2 ∂μ) +
        (p * (onlineIndicator isOnline * σ ^ 2 / (B : ℝ)) +
          2 * (1 - p) * β ^ 2 * (σ ^ 2 / (b : ℝ))) +
        (2 + 2 * (1 - p) * (1 - β) ^ 2 / (b : ℝ)) * L_f ^ 2 *
          ((K : ℝ)⁻¹ * ∫ ω, (‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).x -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).x‖ ^ 2 +
              ‖(damaRunState M gradXQ gradYQ μx μy β inp (i + 1) ω).y -
                (damaRunState M gradXQ gradYQ μx μy β inp i ω).y‖ ^ 2) ∂μ) := by
  have hs := memLp_damaStochasticRun hO hS i (Nat.le_of_lt hi)
  simpa only [stackedGradY_def] using
    (playerOracleIncr_y hO).increment_grace_step_le hO hS (offline_largeBatch_eq_gradYJ hS hi)
      (mProj := fun z ↦ z.2.2.1) (measurable_fst.comp (measurable_snd.comp measurable_snd))
      (fun ω ↦ by simp only [damaStepHistory_def]) (fun ω ↦ by simp only [damaRunMy_succ])
      hs.2.2.2.2.2 hi

end

end Papers.arxiv_2512_13920
