module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cristian F. Nino, Omkar Sudhir Patil, Christopher D. Petersen, Sean Phillips, and Warren E. Dixon,
"Collaborative Spacecraft Servicing under Partial Feedback using Lyapunov-based Deep Neural
Networks", arXiv:2501.04160 (v1), https://arxiv.org/abs/2501.04160. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_04160.LbDNNStability

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Section 6 Simulation Validation (`Figure_4.pdf`) and Joint Non-Vacuity Witness

This module formalizes the 6-servicer simulation validation from Section 6 (`Figure_4.pdf`, lines
1064–1173) of `arXiv:2501.04160v1` together with a strictly positive, non-degenerate, full
trajectory/ODE partial-feedback joint non-vacuity witness for
`closedLoop_lbDNN_exponential_uub_stability` (and hence Theorem 1,
`closedLoop_exponential_uub_stability`, and `closedLoop_all_signals_bounded`).

## Main declarations

- `simulationGraph6`, `simulationPinning6`, `simulationRowDims6`, `simulationC6`
- `simulation_network_trackable`
- `witnessNet`, `witnessNet_eq`, `witnessNet_paramCount`, `witnessF0`, `witnessF`
- `closedLoop_hypotheses_jointly_satisfiable`

## Source correspondence

- Section 6 (`Figure_4.pdf`, `\label{fig:Plots-2}`, lines 1064–1173): `simulationGraph6`,
  `simulationPinning6`, `simulationRowDims6`, `simulationC6`, `simulation_network_trackable`.
-/

public section

open Filter Set Topology
open scoped BigOperators Kronecker Matrix InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2501_04160

/-! ### 1. Section 6 Simulation Network Trackability (`Figure_4.pdf`, `N = 6`) -/

section SimulationSection6

/-- Communication graph `\mathcal{G}` of the 6-servicer simulation (`Figure_4.pdf`, Section 6),
with undirected edges `\{1\text{-}2, 2\text{-}3, 2\text{-}4, 4\text{-}5, 4\text{-}6\}` (0-indexed
`\{0\text{-}1, 1\text{-}2, 1\text{-}3, 3\text{-}4, 3\text{-}5\}`). -/
@[expose] def simulationGraph6 : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
    (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)
  symm := ⟨fun i j h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

instance instDecidableRelSimulationGraph6Adj : DecidableRel simulationGraph6.Adj := fun i j ↦ by
  unfold simulationGraph6
  infer_instance

/-- Target-sensing pinning gains `b = [0, 1, 0, 1, 0, 0]^T` (`Figure_4.pdf`: servicers 2 and 4
sense the defunct target `q_0`). -/
@[expose] def simulationPinning6 : Fin 6 → ℝ := ![0, 1, 0, 1, 0, 0]

/-- Row dimensions `p_1, \dots, p_6 \in \{1, 2, 3\}` of the output matrices in Section 6
(`main.tex` lines 1142–1160). -/
@[expose] def simulationRowDims6 : Fin 6 → ℕ := ![1, 2, 2, 3, 3, 1]

/-- Output matrices `C_1, \dots, C_6` used in the Section 6 simulation
(`main.tex` lines 1142–1160). -/
@[expose] noncomputable def simulationC6 :
    ∀ i : Fin 6, Matrix (Fin (simulationRowDims6 i)) (Fin 3) ℝ
  | 0 => !![(1.5124 : ℝ), -1.8904, 0.6818]
  | 1 => !![(-0.2772 : ℝ), 1.7565, 1.1135; 0.8638, 1.2110, -1.6287]
  | 2 => !![(1.5055 : ℝ), 1.5784, -1.6598; -1.8437, -1.3206, 1.5125]
  | 3 => !![(0.3722 : ℝ), 0.6866, -0.3528;
            -1.2097, -0.8414, -1.4315;
            1.1332, -0.3498, -1.8633]
  | 4 => !![(1.9554 : ℝ), 0.9926, -0.8782;
            1.1571, -1.5870, -0.2084;
            1.6343, -0.8255, -0.8488]
  | 5 => !![(0.0991 : ℝ), -1.6655, 1.6674]

/-- **Section 6 Simulation Validation (`Figure_4.pdf`, `main.tex` lines 1064–1173)**:
The 6-servicer communication topology `simulationGraph6` is connected, the pinning gains
`simulationPinning6` are nonnegative, the target is collectively trackable
(`IsTrackable simulationPinning6 simulationC6`), and the 4-hidden-layer 4-neuron-per-layer
Lb-DNN architecture (`inDim = 6`, `outDim = 3`) has `103` total trainable weights. -/
theorem simulation_network_trackable :
    simulationGraph6.Connected ∧
    (∀ i : Fin 6, 0 ≤ simulationPinning6 i) ∧
    IsTrackable simulationPinning6 simulationC6 ∧
    ({ numHidden := 4, inDim := 6, outDim := 3,
       hiddenDim := fun _ ↦ 4, act := Real.sigmoid : LbDNN }).paramCount = 103 := by
  have hconn : simulationGraph6.Connected := by
    refine ⟨fun i j ↦ ?_⟩
    have hto1 : ∀ k : Fin 6, simulationGraph6.Reachable k 1 := by
      intro k
      fin_cases k
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : simulationGraph6.Adj 4 3)).trans
          (SimpleGraph.Adj.reachable (by decide : simulationGraph6.Adj 3 1))
      · exact (SimpleGraph.Adj.reachable (by decide : simulationGraph6.Adj 5 3)).trans
          (SimpleGraph.Adj.reachable (by decide : simulationGraph6.Adj 3 1))
    exact (hto1 i).trans (hto1 j).symm
  have hb_nn : ∀ i : Fin 6, 0 ≤ simulationPinning6 i := by
    intro i; fin_cases i <;> simp [simulationPinning6]
  have hC4_inj : ∀ v : Fin 3 → ℝ, simulationC6 3 *ᵥ v = 0 → v = 0 := by
    intro v hzero
    have h0 :
        (!![(0.3722 : ℝ), 0.6866, -0.3528;
            -1.2097, -0.8414, -1.4315;
            1.1332, -0.3498, -1.8633] *ᵥ v) 0 = 0 :=
      congrFun hzero ⟨0, by decide⟩
    have h1 :
        (!![(0.3722 : ℝ), 0.6866, -0.3528;
            -1.2097, -0.8414, -1.4315;
            1.1332, -0.3498, -1.8633] *ᵥ v) 1 = 0 :=
      congrFun hzero ⟨1, by decide⟩
    have h2 :
        (!![(0.3722 : ℝ), 0.6866, -0.3528;
            -1.2097, -0.8414, -1.4315;
            1.1332, -0.3498, -1.8633] *ᵥ v) 2 = 0 :=
      congrFun hzero ⟨2, by decide⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hv0 : v 0 = 0 := by linarith only [h0, h1, h2]
    have hv1 : v 1 = 0 := by linarith only [h0, h1, h2]
    have hv2 : v 2 = 0 := by linarith only [h0, h1, h2]
    ext a
    fin_cases a <;> simp [hv0, hv1, hv2]
  have htrack : IsTrackable simulationPinning6 simulationC6 := by
    rw [isTrackable_def]
    set M := collectiveObservabilityMatrix simulationPinning6 simulationC6
    have hM_pos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
      intro v hv
      have hquad :
          v ⬝ᵥ (M *ᵥ v) =
            ∑ i : Fin 6, simulationPinning6 i *
              ∑ r : Fin (simulationRowDims6 i), (simulationC6 i *ᵥ v) r ^ 2 := by
        simp only [M, collectiveObservabilityMatrix_def, Matrix.sum_mulVec, Matrix.smul_mulVec,
          dotProduct_sum, dotProduct_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp [dotProduct, sq]
      rw [hquad, Fin.sum_univ_six]
      simp only [simulationPinning6, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, zero_mul, one_mul, zero_add, add_zero]
      have h1_nn : 0 ≤ ∑ r : Fin (simulationRowDims6 1), (simulationC6 1 *ᵥ v) r ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hC4v_ne : simulationC6 3 *ᵥ v ≠ 0 := fun hzero ↦ hv (hC4_inj v hzero)
      have h3_pos : 0 < ∑ r : Fin (simulationRowDims6 3), (simulationC6 3 *ᵥ v) r ^ 2 := by
        refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ?_
        by_contra hall
        push Not at hall
        apply hC4v_ne
        ext r
        have hle := hall r (Finset.mem_univ r)
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      linarith
    have hker : LinearMap.ker M.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      by_contra hv_ne
      have hpos := hM_pos v hv_ne
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      simp [hv] at hpos
    have hrk := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
    simpa [Matrix.rank] using hrk
  have hparam :
      ({ numHidden := 4, inDim := 6, outDim := 3,
         hiddenDim := fun _ ↦ 4, act := Real.sigmoid : LbDNN }).paramCount = 103 := by
    let net : LbDNN :=
      { numHidden := 4, inDim := 6, outDim := 3, hiddenDim := fun _ ↦ 4, act := Real.sigmoid }
    change net.paramCount = 103
    rw [LbDNN.paramCount_eq_sum, Fin.sum_univ_five]
    have h0 : net.layerDim (0 : Fin 5).castSucc = 6 := LbDNN.layerDim_zero net
    have h1s : net.layerDim (0 : Fin 5).succ = 4 := LbDNN.layerDim_succ_castSucc net 0
    have h1c : net.layerDim (1 : Fin 5).castSucc = 4 := LbDNN.layerDim_succ_castSucc net 0
    have h2s : net.layerDim (1 : Fin 5).succ = 4 := LbDNN.layerDim_succ_castSucc net 1
    have h2c : net.layerDim (2 : Fin 5).castSucc = 4 := LbDNN.layerDim_succ_castSucc net 1
    have h3s : net.layerDim (2 : Fin 5).succ = 4 := LbDNN.layerDim_succ_castSucc net 2
    have h3c : net.layerDim (3 : Fin 5).castSucc = 4 := LbDNN.layerDim_succ_castSucc net 2
    have h4s : net.layerDim (3 : Fin 5).succ = 4 := LbDNN.layerDim_succ_castSucc net 3
    have h4c : net.layerDim (4 : Fin 5).castSucc = 4 := LbDNN.layerDim_succ_castSucc net 3
    have h5 : net.layerDim (4 : Fin 5).succ = 3 := LbDNN.layerDim_last net
    rw [h0, h1s, h1c, h2s, h2c, h3s, h3c, h4s, h4c, h5]
  exact ⟨hconn, hb_nn, htrack, hparam⟩

end SimulationSection6

/-! ### 2. Non-Degenerate Joint Non-Vacuity Witness for Theorem 1 and Lb-DNN Hypotheses -/

section JointNonVacuity

/-- Concrete 1-hidden-layer (`6 → 1 → 3`, `Real.sigmoid`) `LbDNN` architecture (`13` scalar
parameters) used in the joint non-vacuity witness. -/
@[expose] noncomputable def witnessNet : LbDNN := LbDNN.singleHiddenNet 6 1 3 Real.sigmoid

theorem witnessNet_eq : witnessNet = LbDNN.singleHiddenNet 6 1 3 Real.sigmoid := rfl

theorem witnessNet_inDim : witnessNet.inDim = 6 := rfl

theorem witnessNet_outDim : witnessNet.outDim = 3 := rfl

theorem witnessNet_act : witnessNet.act = Real.sigmoid := rfl

instance instNeZeroWitnessNetOutDim : NeZero witnessNet.outDim :=
  ⟨by rw [witnessNet_outDim]; norm_num⟩

theorem witnessNet_paramCount : witnessNet.paramCount = 13 := by
  rw [witnessNet_eq, LbDNN.paramCount_eq_sum]
  change (∑ j : Fin 2,
    ((LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim j.castSucc + 1) *
      (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim j.succ) = 13
  rw [Fin.sum_univ_two]
  have h0 : (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim (0 : Fin 2).castSucc = 6 :=
    LbDNN.layerDim_zero _
  have h1s : (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim (0 : Fin 2).succ = 1 :=
    (LbDNN.layerDim_succ_castSucc (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid) ⟨0, by decide⟩).trans
      rfl
  have h1c : (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim (1 : Fin 2).castSucc = 1 :=
    (LbDNN.layerDim_succ_castSucc (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid) ⟨0, by decide⟩).trans
      rfl
  have h2 : (LbDNN.singleHiddenNet 6 1 3 Real.sigmoid).layerDim (1 : Fin 2).succ = 3 :=
    LbDNN.layerDim_last _
  rw [h0, h1s, h1c, h2]

private noncomputable def qPartCLM :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun a : Fin 3 ↦
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 3 a))

private lemma qPartCLM_apply (κ : EuclideanSpace ℝ (Fin 6)) (a : Fin 3) :
    qPartCLM κ a = κ (Fin.castAdd 3 a) := rfl

private lemma qPartCLM_pack6 (x y : EuclideanSpace ℝ (Fin 3)) :
    qPartCLM (pack6 x y) = x := by
  ext a
  rw [qPartCLM_apply, pack6_apply_castAdd]

private lemma norm_qPartCLM_le (κ : EuclideanSpace ℝ (Fin 6)) :
    ‖qPartCLM κ‖ ≤ ‖κ‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.sum_univ_six, qPartCLM_apply]
  change κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 ≤
    κ 0 ^ 2 + κ 1 ^ 2 + κ 2 ^ 2 + κ 3 ^ 2 + κ 4 ^ 2 + κ 5 ^ 2
  nlinarith [sq_nonneg (κ 3), sq_nonneg (κ 4), sq_nonneg (κ 5)]

private noncomputable def witnessF0CLM :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (-((1 / 1000 : ℝ) ^ 2)) • qPartCLM

private noncomputable def witnessFCLM (i : Fin 3) :
    EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let p0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)
  let p2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)
  witnessF0CLM - (((1 / 1000000 : ℝ) • p0).smulRight e2) +
    ((((i : ℝ) / 1000000 : ℝ) • p2).smulRight e2)

/-- Nonzero smooth (`C^1`) circular-orbit target drift witness
`f_0(q, \dot{q}) = -(1/1000)^2 q : \mathbb{R}^6 \to \mathbb{R}^3`. -/
noncomputable def witnessF0 (κ : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 3) :=
  witnessF0CLM κ

/-- Nonzero smooth (`C^1`) servicer drift witness `f_i : \mathbb{R}^6 \to \mathbb{R}^3`
(`i ∈ Fin 3`), pairwise distinct and matching `witnessF0` along `q_2 = 0` up to
`-(1/10^6) q_0 e_2`. -/
noncomputable def witnessF (i : Fin 3) (κ : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 3) :=
  witnessFCLM i κ

private lemma witnessF0_apply (κ : EuclideanSpace ℝ (Fin 6)) (a : Fin 3) :
    witnessF0 κ a = -((1 / 1000 : ℝ) ^ 2) * κ (Fin.castAdd 3 a) := rfl

private lemma witnessF_apply (i : Fin 3) (κ : EuclideanSpace ℝ (Fin 6)) (a : Fin 3) :
    witnessF i κ a =
      witnessF0 κ a - (1 / 1000000 : ℝ) * κ 0 * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) a) +
        ((i : ℝ) / 1000000 : ℝ) * κ 2 * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) a) := by
  dsimp only [witnessF, witnessFCLM, witnessF0]
  rw [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply, smul_apply,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rfl

private lemma contDiff_witnessF0 : ContDiff ℝ 1 witnessF0 :=
  witnessF0CLM.contDiff.of_le le_top

private lemma contDiff_witnessF (i : Fin 3) : ContDiff ℝ 1 (witnessF i) :=
  (witnessFCLM i).contDiff.of_le le_top

private lemma norm_witnessF0_le_mul (κ : EuclideanSpace ℝ (Fin 6)) :
    ‖witnessF0 κ‖ ≤ (1 / 1000000 : ℝ) * ‖κ‖ := by
  dsimp only [witnessF0, witnessF0CLM]
  rw [smul_apply, norm_smul, Real.norm_eq_abs,
    show |(-((1 / 1000 : ℝ) ^ 2))| = (1 / 1000000 : ℝ) by norm_num]
  exact mul_le_mul_of_nonneg_left (norm_qPartCLM_le κ) (by norm_num)

private lemma norm_witnessF_sub_witnessF0_le (i : Fin 3) (κ : EuclideanSpace ℝ (Fin 6)) :
    ‖witnessF0 κ - witnessF i κ‖ ≤ (3 / 1000000 : ℝ) * ‖κ‖ := by
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let p0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 6)
  let p2 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 6)
  have he2 : ‖e2‖ = 1 := by simp [e2]
  have hp0 : |κ 0| ≤ ‖κ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le κ (0 : Fin 6)
  have hp2 : |κ 2| ≤ ‖κ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le κ (2 : Fin 6)
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) / 1000000 := by positivity
  have hi_le : (i : ℝ) / 1000000 ≤ 2 / 1000000 := by
    have hi2 : (i : ℝ) ≤ 2 := by
      have : (i : ℕ) ≤ 2 := Nat.lt_succ_iff.mp i.isLt
      exact_mod_cast this
    linarith only [hi2]
  have heq : witnessF0 κ - witnessF i κ =
      (((1 / 1000000 : ℝ) • p0).smulRight e2) κ -
        ((((i : ℝ) / 1000000 : ℝ) • p2).smulRight e2) κ := by
    dsimp only [witnessF0, witnessF, witnessFCLM]
    simp only [add_apply, sub_apply]
    abel
  have h1 : ‖(((1 / 1000000 : ℝ) • p0).smulRight e2) κ‖ ≤ (1 / 1000000 : ℝ) * ‖κ‖ := by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, he2, mul_one,
      smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000), PiLp.proj_apply]
    exact mul_le_mul_of_nonneg_left hp0 (by norm_num)
  have h2 : ‖((((i : ℝ) / 1000000 : ℝ) • p2).smulRight e2) κ‖ ≤ (2 / 1000000 : ℝ) * ‖κ‖ := by
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, he2, mul_one,
      smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hi_nn, PiLp.proj_apply]
    calc ((i : ℝ) / 1000000) * |κ 2| ≤ ((i : ℝ) / 1000000) * ‖κ‖ :=
          mul_le_mul_of_nonneg_left hp2 hi_nn
      _ ≤ (2 / 1000000 : ℝ) * ‖κ‖ := mul_le_mul_of_nonneg_right hi_le (norm_nonneg κ)
  rw [heq]
  calc ‖(((1 / 1000000 : ℝ) • p0).smulRight e2) κ -
          ((((i : ℝ) / 1000000 : ℝ) • p2).smulRight e2) κ‖
      ≤ ‖(((1 / 1000000 : ℝ) • p0).smulRight e2) κ‖ +
          ‖((((i : ℝ) / 1000000 : ℝ) • p2).smulRight e2) κ‖ := norm_sub_le _ _
    _ ≤ (1 / 1000000 : ℝ) * ‖κ‖ + (2 / 1000000 : ℝ) * ‖κ‖ := add_le_add h1 h2
    _ = (3 / 1000000 : ℝ) * ‖κ‖ := by ring

private lemma lipschitzOnWith_witnessF0 (R : ℝ) :
    LipschitzOnWith ⟨1 / 100000, by norm_num⟩ witnessF0
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) := by
  have hop : ‖witnessF0CLM‖ ≤ (1 / 100000 : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun κ ↦
      (norm_witnessF0_le_mul κ).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg κ))
  have hlip : LipschitzWith ⟨1 / 100000, by norm_num⟩ witnessF0 := by
    refine witnessF0CLM.lipschitzWith.weaken ?_
    change (‖witnessF0CLM‖₊ : ℝ) ≤ (1 / 100000 : ℝ)
    exact hop
  exact hlip.lipschitzOnWith

private lemma lipschitzOnWith_witnessF (i : Fin 3) (R : ℝ) :
    LipschitzOnWith ⟨1 / 100000, by norm_num⟩ (witnessF i)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) R) := by
  have hop : ‖witnessFCLM i‖ ≤ (1 / 100000 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun κ ↦ ?_
    change ‖witnessF i κ‖ ≤ (1 / 100000 : ℝ) * ‖κ‖
    have hid : witnessF i κ = witnessF0 κ - (witnessF0 κ - witnessF i κ) := by abel
    have htri : ‖witnessF i κ‖ ≤ ‖witnessF0 κ‖ + ‖witnessF0 κ - witnessF i κ‖ :=
      calc ‖witnessF i κ‖
          = ‖witnessF0 κ - (witnessF0 κ - witnessF i κ)‖ := congrArg norm hid
        _ ≤ ‖witnessF0 κ‖ + ‖witnessF0 κ - witnessF i κ‖ :=
            norm_sub_le (witnessF0 κ) (witnessF0 κ - witnessF i κ)
    have h1 := norm_witnessF0_le_mul κ
    have h2 := norm_witnessF_sub_witnessF0_le i κ
    have h3 : (1 / 1000000 : ℝ) * ‖κ‖ + (3 / 1000000 : ℝ) * ‖κ‖ ≤ (1 / 100000 : ℝ) * ‖κ‖ := by
      nlinarith only [norm_nonneg κ]
    exact htri.trans ((add_le_add h1 h2).trans h3)
  have hlip : LipschitzWith ⟨1 / 100000, by norm_num⟩ (witnessF i) := by
    refine (witnessFCLM i).lipschitzWith.weaken ?_
    change (‖witnessFCLM i‖₊ : ℝ) ≤ (1 / 100000 : ℝ)
    exact hop
  exact hlip.lipschitzOnWith

private lemma witnessNet_reparamEval_zero (κ : EuclideanSpace ℝ (Fin 6)) :
    witnessNet.reparamEval witnessNet_inDim witnessNet_outDim κ 0 = 0 := by
  rw [LbDNN.reparamEval_def, map_zero]
  have hev : witnessNet.eval (witnessNet.inEquiv witnessNet_inDim κ) 0 = 0 := by
    ext r
    rw [LbDNN.eval_apply, LbDNN.stageEval_succ]
    simp [Matrix.mulVec, dotProduct, LbDNN.weightMat_apply]
  rw [hev, map_zero]

private noncomputable def witnessQ0 (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos ((1 / 1000 : ℝ) * t), Real.sin ((1 / 1000 : ℝ) * t), 0]

private noncomputable def witnessQ0Dot (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![-(1 / 1000 : ℝ) * Real.sin ((1 / 1000 : ℝ) * t),
      (1 / 1000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t), 0]

private noncomputable def witnessOmega (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ((1 / 1000000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t)) •
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma witnessQ0_apply (t : ℝ) :
    witnessQ0 t 0 = Real.cos ((1 / 1000 : ℝ) * t) ∧
    witnessQ0 t 1 = Real.sin ((1 / 1000 : ℝ) * t) ∧
    witnessQ0 t 2 = 0 := ⟨rfl, rfl, rfl⟩

private lemma witnessQ0Dot_apply (t : ℝ) :
    witnessQ0Dot t 0 = -(1 / 1000 : ℝ) * Real.sin ((1 / 1000 : ℝ) * t) ∧
    witnessQ0Dot t 1 = (1 / 1000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t) ∧
    witnessQ0Dot t 2 = 0 := ⟨rfl, rfl, rfl⟩

private lemma hasDerivAt_witnessQ0 (t : ℝ) : HasDerivAt witnessQ0 (witnessQ0Dot t) t := by
  rw [hasDerivAt_euclid_iff]
  intro a
  fin_cases a
  · have hd := (Real.hasDerivAt_cos ((1 / 1000 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (1 / 1000 : ℝ))
    change HasDerivAt (fun s ↦ Real.cos ((1 / 1000 : ℝ) * s))
      (-(1 / 1000 : ℝ) * Real.sin ((1 / 1000 : ℝ) * t)) t
    exact hd.congr_deriv (by ring)
  · have hd := (Real.hasDerivAt_sin ((1 / 1000 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (1 / 1000 : ℝ))
    change HasDerivAt (fun s ↦ Real.sin ((1 / 1000 : ℝ) * s))
      ((1 / 1000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t)) t
    exact hd.congr_deriv (by ring)
  · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)

private lemma hasDerivAt_witnessQ0Dot (t : ℝ) :
    HasDerivAt witnessQ0Dot (witnessF0 (pack6 (witnessQ0 t) (witnessQ0Dot t))) t := by
  rw [hasDerivAt_euclid_iff]
  intro a
  have hf0_eq :
      witnessF0 (pack6 (witnessQ0 t) (witnessQ0Dot t)) a =
        -((1 / 1000 : ℝ) ^ 2) * witnessQ0 t a := by
    rw [witnessF0_apply, pack6_apply_castAdd]
  rw [hf0_eq]
  fin_cases a
  · have hd := ((Real.hasDerivAt_sin ((1 / 1000 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (1 / 1000 : ℝ))).const_mul (-(1 / 1000 : ℝ))
    change HasDerivAt (fun s ↦ -(1 / 1000 : ℝ) * Real.sin ((1 / 1000 : ℝ) * s))
      (-((1 / 1000 : ℝ) ^ 2) * Real.cos ((1 / 1000 : ℝ) * t)) t
    exact hd.congr_deriv (by ring)
  · have hd := ((Real.hasDerivAt_cos ((1 / 1000 : ℝ) * t)).comp t
      ((hasDerivAt_id t).const_mul (1 / 1000 : ℝ))).const_mul (1 / 1000 : ℝ)
    change HasDerivAt (fun s ↦ (1 / 1000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * s))
      (-((1 / 1000 : ℝ) ^ 2) * Real.sin ((1 / 1000 : ℝ) * t)) t
    exact hd.congr_deriv (by ring)
  · change HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-((1 / 1000 : ℝ) ^ 2) * 0) t
    rw [mul_zero]
    exact hasDerivAt_const t (0 : ℝ)

private lemma norm_witnessQ0 (t : ℝ) : ‖witnessQ0 t‖ = 1 := by
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change |witnessQ0 t 0| ^ 2 + |witnessQ0 t 1| ^ 2 + |witnessQ0 t 2| ^ 2 = 1 ^ 2
  rw [(witnessQ0_apply t).1, (witnessQ0_apply t).2.1, (witnessQ0_apply t).2.2, abs_zero]
  simp only [sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, one_pow]
  exact Real.cos_sq_add_sin_sq _

private lemma norm_witnessQ0Dot (t : ℝ) : ‖witnessQ0Dot t‖ = 1 / 1000 := by
  refine sq_eq_sq₀ (norm_nonneg _) (by norm_num) |>.mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change |witnessQ0Dot t 0| ^ 2 + |witnessQ0Dot t 1| ^ 2 + |witnessQ0Dot t 2| ^ 2 =
    (1 / 1000 : ℝ) ^ 2
  rw [(witnessQ0Dot_apply t).1, (witnessQ0Dot_apply t).2.1, (witnessQ0Dot_apply t).2.2, abs_zero]
  simp only [sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hsc : Real.sin ((1 / 1000 : ℝ) * t) ^ 2 + Real.cos ((1 / 1000 : ℝ) * t) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  calc (-(1 / 1000 : ℝ) * Real.sin ((1 / 1000 : ℝ) * t)) ^ 2 +
        ((1 / 1000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t)) ^ 2
      = (1 / 1000 : ℝ) ^ 2 *
          (Real.sin ((1 / 1000 : ℝ) * t) ^ 2 + Real.cos ((1 / 1000 : ℝ) * t) ^ 2) := by ring
    _ = (1 / 1000 : ℝ) ^ 2 := by rw [hsc, mul_one]

private lemma norm_witnessOmega_le (t : ℝ) : ‖witnessOmega t‖ ≤ 1 / 1000000 := by
  have he2 : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by simp
  have hc : |Real.cos ((1 / 1000 : ℝ) * t)| ≤ 1 := Real.abs_cos_le_one _
  dsimp only [witnessOmega]
  rw [norm_smul, he2, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000000)]
  nlinarith only [hc]

private lemma witnessF_add_witnessOmega_eq (i : Fin 3) (t : ℝ) :
    witnessF i (pack6 (witnessQ0 t) (witnessQ0Dot t)) + witnessOmega t =
      witnessF0 (pack6 (witnessQ0 t) (witnessQ0Dot t)) := by
  ext a
  rw [PiLp.add_apply, witnessF_apply]
  have h0 : pack6 (witnessQ0 t) (witnessQ0Dot t) 0 = Real.cos ((1 / 1000 : ℝ) * t) := by
    change pack6 (witnessQ0 t) (witnessQ0Dot t) (Fin.castAdd 3 0) = _
    rw [pack6_apply_castAdd, (witnessQ0_apply t).1]
  have h2 : pack6 (witnessQ0 t) (witnessQ0Dot t) 2 = 0 := by
    change pack6 (witnessQ0 t) (witnessQ0Dot t) (Fin.castAdd 3 2) = 0
    rw [pack6_apply_castAdd, (witnessQ0_apply t).2.2]
  have hω : witnessOmega t a =
      (1 / 1000000 : ℝ) * Real.cos ((1 / 1000 : ℝ) * t) *
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) a) := by
    simp [witnessOmega]
  rw [h0, h2, hω]
  ring

private lemma opNorm_one_toEuclideanLin_le :
    ‖(1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hid : (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin.toContinuousLinearMap v = v := by
    ext a
    simp [Matrix.toEuclideanLin]
  rw [hid, one_mul]

private lemma witness3_spectral_bounds (p : ℕ) [NeZero p] (hp : p = 13) :
    let G : SimpleGraph (Fin 3) := ⊤
    let b : Fin 3 → ℝ := ![1, 1, 1]
    let m : Fin 3 → ℕ := fun _ ↦ 2
    let C : ∀ i : Fin 3, Matrix (Fin (m i)) (Fin 3) ℝ
      | 0 => !![(2 : ℝ), 0, 0; 0, 2, 0]
      | 1 => !![(2 : ℝ), 0, 0; 0, 0, 2]
      | 2 => !![(0 : ℝ), 2, 0; 0, 0, 2]
    G.Connected ∧
    (∀ i : Fin 3, 0 ≤ b i) ∧
    IsTrackable b C ∧
    (4 / 3 : ℝ) ≤ minEigInteraction G b C ∧
    0 ≤ maxEigInteraction G b C ∧
    maxEigInteraction G b C ≤ 42 ∧
    1 ≤ minEigParamInteraction G p ∧
    maxEigParamInteraction G p ≤ 117 := by
  intro G b m C
  have hG : G.Connected := SimpleGraph.connected_top
  have hb : ∀ i : Fin 3, 0 ≤ b i := fun i ↦ by fin_cases i <;> simp [b]
  have hC0_mul : (C 0)ᵀ * C 0 = Matrix.diagonal ![(4 : ℝ), 4, 0] := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, zero_ne_one,
          one_ne_zero, Fin.reduceEq, not_false_eq_true, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Fin.sum_univ_two]
        norm_num
  have hC1_mul : (C 1)ᵀ * C 1 = Matrix.diagonal ![(4 : ℝ), 0, 4] := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, zero_ne_one,
          one_ne_zero, Fin.reduceEq, not_false_eq_true, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Fin.sum_univ_two]
        norm_num
  have hC2_mul : (C 2)ᵀ * C 2 = Matrix.diagonal ![(0 : ℝ), 4, 4] := by
    ext a c
    fin_cases a <;> fin_cases c <;>
      · simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, Nat.succ_eq_add_one, Nat.reduceAdd, ne_eq, zero_ne_one,
          one_ne_zero, Fin.reduceEq, not_false_eq_true, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Fin.sum_univ_two]
        norm_num
  have hobs_id : collectiveObservabilityMatrix b C = (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [collectiveObservabilityMatrix_def, Fin.sum_univ_three]
    simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul,
      hC0_mul, hC1_mul, hC2_mul]
    ext a c
    fin_cases a <;> fin_cases c <;> simp <;> norm_num
  have htrack : IsTrackable b C := by
    rw [isTrackable_def, hobs_id]
    set Mmat : Matrix (Fin 3) (Fin 3) ℝ := (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    have hker : LinearMap.ker Mmat.mulVecLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
      ext a
      have ha := congrFun hv a
      simp only [Mmat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at ha
      change v a = 0
      linarith only [ha]
    have hrk := LinearMap.finrank_range_add_finrank_ker Mmat.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hrk
    simpa [Matrix.rank] using hrk
  have hlamHMin_ge : (4 / 3 : ℝ) ≤ minEigInteraction G b C := by
    let hH := isHermitian_interactionMatrix G b C
    let idx : Fin (Fintype.card (Fin 3 × Fin 3)) :=
      ⟨Fintype.card (Fin 3 × Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 3 × Fin 3)))
    let v : EuclideanSpace ℝ (Fin 3 × Fin 3) := hH.eigenvectorBasis (e idx)
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx)
    have hv_eig : interactionMatrix G b C *ᵥ ⇑v = minEigInteraction G b C • ⇑v := by
      have heq : minEigInteraction G b C = hH.eigenvalues (e idx) :=
        (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH idx).symm
      rw [heq]
      exact hH.mulVec_eigenvectorBasis (e idx)
    have hvv : ⇑v ⬝ᵥ ⇑v = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hsq
    have hquad : (4 / 3 : ℝ) ≤ ⇑v ⬝ᵥ (interactionMatrix G b C *ᵥ ⇑v) := by
      rw [dotProduct_interactionMatrix_mulVec]
      have hnb0 : G.neighborFinset (0 : Fin 3) = {1, 2} := by decide
      have hnb1 : G.neighborFinset (1 : Fin 3) = {0, 2} := by decide
      have hnb2 : G.neighborFinset (2 : Fin 3) = {0, 1} := by decide
      have hLpart :
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3,
              (v.ofLp (i, a) - v.ofLp (j, a)) ^ 2 =
            ((v.ofLp (0, 0) - v.ofLp (1, 0)) ^ 2 + (v.ofLp (0, 0) - v.ofLp (2, 0)) ^ 2 +
              (v.ofLp (1, 0) - v.ofLp (2, 0)) ^ 2) +
            ((v.ofLp (0, 1) - v.ofLp (1, 1)) ^ 2 + (v.ofLp (0, 1) - v.ofLp (2, 1)) ^ 2 +
              (v.ofLp (1, 1) - v.ofLp (2, 1)) ^ 2) +
            ((v.ofLp (0, 2) - v.ofLp (1, 2)) ^ 2 + (v.ofLp (0, 2) - v.ofLp (2, 2)) ^ 2 +
              (v.ofLp (1, 2) - v.ofLp (2, 2)) ^ 2) := by
        simp only [Fin.sum_univ_three, hnb0, hnb1, hnb2, Finset.mem_singleton, zero_ne_one,
          Fin.reduceEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
        ring
      have hCv0 :
          (∑ r : Fin (m 0), (C 0 *ᵥ fun a ↦ v.ofLp (0, a)) r ^ 2) =
            4 * v.ofLp (0, 0) ^ 2 + 4 * v.ofLp (0, 1) ^ 2 := by
        change ∑ r : Fin 2, (C 0 *ᵥ fun a ↦ v.ofLp (0, a)) r ^ 2 = _
        rw [Fin.sum_univ_two]
        simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        ring
      have hCv1 :
          (∑ r : Fin (m 1), (C 1 *ᵥ fun a ↦ v.ofLp (1, a)) r ^ 2) =
            4 * v.ofLp (1, 0) ^ 2 + 4 * v.ofLp (1, 2) ^ 2 := by
        change ∑ r : Fin 2, (C 1 *ᵥ fun a ↦ v.ofLp (1, a)) r ^ 2 = _
        rw [Fin.sum_univ_two]
        simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        ring
      have hCv2 :
          (∑ r : Fin (m 2), (C 2 *ᵥ fun a ↦ v.ofLp (2, a)) r ^ 2) =
            4 * v.ofLp (2, 1) ^ 2 + 4 * v.ofLp (2, 2) ^ 2 := by
        change ∑ r : Fin 2, (C 2 *ᵥ fun a ↦ v.ofLp (2, a)) r ^ 2 = _
        rw [Fin.sum_univ_two]
        simp only [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        ring
      have hBpart :
          (∑ i : Fin 3, b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ v.ofLp (i, a)) r ^ 2) =
            (4 * v.ofLp (0, 0) ^ 2 + 4 * v.ofLp (1, 0) ^ 2) +
            (4 * v.ofLp (0, 1) ^ 2 + 4 * v.ofLp (2, 1) ^ 2) +
            (4 * v.ofLp (1, 2) ^ 2 + 4 * v.ofLp (2, 2) ^ 2) := by
        rw [Fin.sum_univ_three]
        simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul,
          hCv0, hCv1, hCv2]
        ring
      have hqeq :
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ G.neighborFinset i, ∑ a : Fin 3,
              (v.ofLp (i, a) - v.ofLp (j, a)) ^ 2 +
            ∑ i : Fin 3, b i * ∑ r : Fin (m i), (C i *ᵥ fun a ↦ v.ofLp (i, a)) r ^ 2 =
            ((v.ofLp (0, 0) - v.ofLp (1, 0)) ^ 2 + (v.ofLp (0, 0) - v.ofLp (2, 0)) ^ 2 +
              (v.ofLp (1, 0) - v.ofLp (2, 0)) ^ 2 + 4 * v.ofLp (0, 0) ^ 2 +
              4 * v.ofLp (1, 0) ^ 2) +
            ((v.ofLp (0, 1) - v.ofLp (1, 1)) ^ 2 + (v.ofLp (0, 1) - v.ofLp (2, 1)) ^ 2 +
              (v.ofLp (1, 1) - v.ofLp (2, 1)) ^ 2 + 4 * v.ofLp (0, 1) ^ 2 +
              4 * v.ofLp (2, 1) ^ 2) +
            ((v.ofLp (0, 2) - v.ofLp (1, 2)) ^ 2 + (v.ofLp (0, 2) - v.ofLp (2, 2)) ^ 2 +
              (v.ofLp (1, 2) - v.ofLp (2, 2)) ^ 2 + 4 * v.ofLp (1, 2) ^ 2 +
              4 * v.ofLp (2, 2) ^ 2) := by
        rw [hLpart, hBpart]
        ring
      have hvv3 :
          (v.ofLp (0, 0) ^ 2 + v.ofLp (1, 0) ^ 2 + v.ofLp (2, 0) ^ 2) +
            (v.ofLp (0, 1) ^ 2 + v.ofLp (2, 1) ^ 2 + v.ofLp (1, 1) ^ 2) +
            (v.ofLp (1, 2) ^ 2 + v.ofLp (2, 2) ^ 2 + v.ofLp (0, 2) ^ 2) = 1 := by
        rw [← hvv, dotProduct, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three]
        ring
      have hsos : ∀ x y z : ℝ,
          (4 / 3 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) ≤
            (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 + 4 * x ^ 2 + 4 * y ^ 2 := by
        intro x y z
        have hdiff :
            (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 + 4 * x ^ 2 + 4 * y ^ 2 -
              (4 / 3 : ℝ) * (x ^ 2 + y ^ 2 + z ^ 2) =
              (2 / 3 : ℝ) * (z - (3 / 2 : ℝ) * (x + y)) ^ 2 +
                (2 / 3 : ℝ) * (x ^ 2 + y ^ 2) + (5 / 2 : ℝ) * (x - y) ^ 2 := by
          ring
        have hpos :
            0 ≤ (2 / 3 : ℝ) * (z - (3 / 2 : ℝ) * (x + y)) ^ 2 +
              (2 / 3 : ℝ) * (x ^ 2 + y ^ 2) + (5 / 2 : ℝ) * (x - y) ^ 2 := by
          positivity
        linarith only [hdiff, hpos]
      have hcoord0 := hsos (v.ofLp (0, 0)) (v.ofLp (1, 0)) (v.ofLp (2, 0))
      have hcoord1 := hsos (v.ofLp (0, 1)) (v.ofLp (2, 1)) (v.ofLp (1, 1))
      have hcoord2 := hsos (v.ofLp (1, 2)) (v.ofLp (2, 2)) (v.ofLp (0, 2))
      rw [hqeq]
      linarith only [hcoord0, hcoord1, hcoord2, hvv3]
    rw [hv_eig, dotProduct_smul, smul_eq_mul, hvv, mul_one] at hquad
    exact hquad
  have hL_trace : (G.lapMatrix ℝ).trace = 6 := by
    rw [Matrix.trace, Fin.sum_univ_three]
    have hdiag : ∀ i : Fin 3, (G.lapMatrix ℝ) i i = (G.degree i : ℝ) := fun i ↦ by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix]
    have hd0 : G.degree (0 : Fin 3) = 2 := by decide
    have hd1 : G.degree (1 : Fin 3) = 2 := by decide
    have hd2 : G.degree (2 : Fin 3) = 2 := by decide
    simp only [Matrix.diag, hdiag 0, hdiag 1, hdiag 2, hd0, hd1, hd2]
    norm_num
  have hlamHBar_nn : 0 ≤ maxEigInteraction G b C :=
    (posSemidef_interactionMatrix G hb C).eigenvalues₀_nonneg ⟨0, Fintype.card_pos⟩
  have hlamHBar_le : maxEigInteraction G b C ≤ 42 := by
    have htr := (posSemidef_interactionMatrix G hb C).eigenvalues₀_zero_le_trace
    have htrace_eq : (interactionMatrix G b C).trace = 42 := by
      rw [interactionMatrix_def, Matrix.trace_add]
      have htrL : ((G.lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℝ)).trace = 18 := by
        rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, hL_trace]
        norm_num
      have htrB : (blockDiag3 (fun i ↦ b i • ((C i)ᵀ * C i))).trace = 24 := by
        rw [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_three]
        have hdiag_blk : ∀ i a,
            (blockDiag3 (fun j ↦ b j • ((C j)ᵀ * C j))) (i, a) (i, a) =
              b i * ((C i)ᵀ * C i) a a := fun i a ↦ by
          simp [blockDiag3_apply]
        simp_rw [Matrix.diag, hdiag_blk, b, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_mul, hC0_mul, hC1_mul, hC2_mul]
        simp only [Fin.sum_univ_three, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
        norm_num
      rw [htrL, htrB]
      norm_num
    exact htr.trans_eq htrace_eq
  have hlamJMin : 1 ≤ minEigParamInteraction G p :=
    one_le_minEigParamInteraction G p
  have hlamJMax_le : maxEigParamInteraction G p ≤ 117 := by
    have htr := (posSemidef_paramInteractionMatrix G p).eigenvalues₀_zero_le_trace
    have htrace_eq : (paramInteractionMatrix G p).trace = 117 := by
      rw [paramInteractionMatrix_def, Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
        Matrix.trace_add, hL_trace, hp]
      simp only [Matrix.trace, Matrix.diag, Matrix.one_apply, ↓reduceIte, Fin.sum_univ_three]
      norm_num
    exact htr.trans_eq htrace_eq
  exact ⟨hG, hb, htrack, hlamHMin_ge, hlamHBar_nn, hlamHBar_le, hlamJMin, hlamJMax_le⟩

/-- **Full Trajectory & ODE Joint Non-Vacuity Witness**: Exhibits a non-degenerate 3-agent
(`N = 3`) strict partial-feedback network (`G = \top`, `b = [1, 1, 1]^T`, rank-2 partial matrices
`C_0, C_1, C_2`), Section 6 proportional gain `k_1 = 65 / 100` (`\ne 1`), nonzero circular-orbit
smooth drifts `witnessF0` and pairwise-distinct `witnessF i` (`L = 1 / 100000`, `D = 1 / 5`),
time-varying disturbance `\omega(t) \ne 0`, non-constant target trajectory `(q_0, \dot{q}_0)`,
concrete `Real.sigmoid` `LbDNN` `witnessNet` (`6 → 1 → 3`), `outScale > 0`, nonzero ideal weights
`\theta_i^* \ne 0`, nonzero initial state `z(0) \in \mathcal{S}`, and closed-loop trajectories
`(q_i, \dot{q}_i, \hat{\eta}_i, \hat{\zeta}_i, \rho_i, \hat{\theta}_i)` simultaneously
satisfying **every** hypothesis of `closedLoop_lbDNN_exponential_uub_stability` as well as its
complete 6-part closed-loop stability and uniform boundedness conclusion. -/
theorem closedLoop_hypotheses_jointly_satisfiable :
    let G : SimpleGraph (Fin 3) := ⊤
    let b : Fin 3 → ℝ := ![1, 1, 1]
    let m : Fin 3 → ℕ := fun _ ↦ 2
    let C : ∀ i : Fin 3, Matrix (Fin (m i)) (Fin 3) ℝ
      | 0 => !![(2 : ℝ), 0, 0; 0, 2, 0]
      | 1 => !![(2 : ℝ), 0, 0; 0, 0, 2]
      | 2 => !![(0 : ℝ), 2, 0; 0, 0, 2]
    let net : LbDNN := witnessNet
    let Γ : Fin 3 → Matrix (Fin net.paramCount) (Fin net.paramCount) ℝ := fun _ ↦ 1
    let g : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
    let gInv : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
    let LNN : NNReal := ⟨1 / 100000, by norm_num⟩
    let L : ℝ := (LNN : ℝ)
    let q0Bar : ℝ := 1
    let q0DotBar : ℝ := 1
    let ωBar : ℝ := 1 / 100
    let θbar : ℝ := 1 / 10
    let εbar : ℝ := 1 / 10
    let M : ℝ := 1 / 50000
    let LPhi : ℝ := 1 / 50000
    let PhiBar : ℝ := 1 / 50000
    let DConst : ℝ := 1 / 5
    let gBar : ℝ := 1
    let gInvBar : ℝ := 1
    let eps : ℝ := 1
    let k1 : ℝ := 65 / 100
    let k2 : ℝ := 12
    let k3 : ℝ := 1
    let k4 : ℝ := 15
    let k5 : ℝ := 1
    let k6 : ℝ := 2
    let χ : ℝ := 100
    let t0 : ℝ := 0
    let lamInvMin : ℝ := 1
    let lamInvMax : ℝ := 1
    let lamΓMin : ℝ := 1
    let lamΓMax : ℝ := 1
    let lamHMin := minEigInteraction G b C
    let lamHBar := maxEigInteraction G b C
    let lamJMin := minEigParamInteraction G net.paramCount
    let lamJMax := maxEigParamInteraction G net.paramCount
    let lam1 : ℝ := (1 / 2 : ℝ) * min 1 lamInvMin
    let lam2 : ℝ := (1 / 2 : ℝ) * max 1 lamInvMax
    let α1 := alpha1Rate k1 L 3 lamHBar LPhi
    let α2 := alpha2Rate k1 k2 k3 L 3 lamHMin lamHBar LPhi
    let α3 := alpha3Rate k3 L 3 lamHBar LPhi
    let α4 := alpha4Rate k1 k2 k3 k4 L 3 lamHBar LPhi
    let α5 := alpha5Rate k5 L 3 lamHBar LPhi
    let α6 := alpha6Rate k1 k3 k6 lamHBar lamJMin LPhi
    let lam3 := minDecayRate α1 α2 α3 α4 α5 α6
    let deltaBar : ℝ := (3 : ℝ) * ((M / 2) * (1 + Real.sqrt (1 + eps)) ^ 2 * θbar ^ 2 + εbar)
    let δ := uubDisturbanceBound k2 k4 k6 L 3 q0Bar q0DotBar ωBar θbar deltaBar DConst
      lamHMin lamHBar lamJMax
    let uBar := gInvBar * (PhiBar + k2 * (((2 * k1 + 1) * lamHBar + 2 * k3 + 3) * χ))
    let θdotBar := (1 + lamΓMax / lamΓMin) * lamΓMax *
      (LPhi * (((2 * k1 + 1) * lamHBar + k3 + 2) * χ) +
        k6 * (1 + 2 * (3 : ℝ)) * (Real.sqrt (1 + eps) * θbar))
    let Υ := upsilonRadius lamHBar k1 k3 χ
    let R := max Υ (q0Bar + q0DotBar + (k1 + 2) * χ)
    ∃ (outScale : ℝ)
      (θstar : Fin 3 → EuclideanSpace ℝ (Fin net.paramCount))
      (ω q0 q0dot : ℝ → EuclideanSpace ℝ (Fin 3))
      (q qdot ηhat ζhat ρ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3))
      (θhat : Fin 3 → ℝ → EuclideanSpace ℝ (Fin net.paramCount)),
      let z := closedLoopStateOfTraj G b C θstar k1 k3 q0 q0dot q qdot ηhat ζhat ρ θhat
      0 < outScale ∧ 0 < L ∧ 0 < DConst ∧ 0 < PhiBar ∧ 0 < LPhi ∧ 0 < M ∧ 0 < εbar ∧ 0 < k1 ∧
      (∀ i : Fin 3, θstar i ≠ 0) ∧ q0dot t0 ≠ 0 ∧ ω t0 ≠ 0 ∧ witnessF0 ≠ 0 ∧
      (∀ i : Fin 3, witnessF i ≠ witnessF0) ∧
      (∀ i j : Fin 3, i ≠ j → witnessF i ≠ witnessF j) ∧
      0 < (z t0).norm ∧
      G.Connected ∧ (∀ i : Fin 3, 0 ≤ b i) ∧ IsTrackable b C ∧
      (∀ i : Fin 3, (Γ i).PosDef) ∧ IdealWeightsBounded θbar θstar ∧
      (∀ i qv, g i qv * gInv i qv = 1) ∧
      LipschitzOnWith LNN witnessF0 (Metric.closedBall 0 R) ∧
      (∀ i : Fin 3, LipschitzOnWith LNN (witnessF i) (Metric.closedBall 0 R)) ∧
      Continuous q0 ∧ (∀ i, Continuous (q i)) ∧
      (∀ i, Continuous (ηhat i)) ∧ (∀ i, Continuous (ρ i)) ∧
      TargetBounded q0Bar q0DotBar q0 q0dot t0 ∧ DisturbanceBounded ωBar ω t0 ∧
      (∀ i, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar) ∧
      (∀ i κ, ‖κ‖ ≤ Υ →
        ‖(witnessF0 κ - witnessF i κ) -
            outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ (θstar i)‖ ≤
          εbar) ∧
      (∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
        ‖outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ th‖ ≤ PhiBar) ∧
      (∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
        ‖fderiv ℝ (fun θ' ↦
          outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th‖ ≤ LPhi) ∧
      (∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
        outScale *
          ‖iteratedFDeriv ℝ 2
            (fun θ' ↦ net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th‖ ≤ M) ∧
      (∀ κ : Fin 3 → EuclideanSpace ℝ (Fin 6), (∀ i, ‖κ i‖ ≤ Υ) →
        ‖stack3 fun i ↦ witnessF0 (κ i) - witnessF i (κ i)‖ ≤ DConst) ∧
      (∀ i qv, ‖qv‖ ≤ q0Bar + χ → ‖(g i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gBar) ∧
      (∀ i qv, ‖qv‖ ≤ q0Bar + χ →
        ‖(gInv i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gInvBar) ∧
      (∀ t ≥ t0, TargetDynamics witnessF0 q0 q0dot t) ∧
      (∀ i, ∀ t ≥ t0, ServicerDynamics (witnessF i) (g i) ω (q i) (qdot i)
        (fun s ↦
          let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
          let ηtildes := ηs - ηhat i s
          let κs := pack6 ηs (ζhat i s)
          distributedController (gInv i (q i s))
            (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs (θhat i s))
            k1 k2 k3 ηs (ζhat i s) ηtildes (ρ i s)) t) ∧
      (∀ t ≥ t0, DistributedObserver G b C g k3 k4 k5 q
        (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ
        (fun i s ↦
          let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
          let ηtildes := ηs - ηhat i s
          let κs := pack6 ηs (ζhat i s)
          distributedController (gInv i (q i s))
            (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs (θhat i s))
            k1 k2 k3 ηs (ζhat i s) ηtildes (ρ i s)) t) ∧
      (∀ i s,
        ρ i s = rhoFilterIntegralRHS k3 k4 k5
          (fun u ↦ relPosError G b C (q0 u) (fun j ↦ q j u) i - ηhat i u) (ρ i) t0 s) ∧
      (∀ i, ∀ t ≥ t0,
        let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
        let κs := pack6 ηs (ζhat i t)
        let τi :=
          (fderiv ℝ (fun θ' ↦
              outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs θ')
              (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
            k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
        HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t) ∧
      0 < lam3 ∧ FeasibleDomainBound lam1 lam2 lam3 δ χ ∧
      z t0 ∈ stabilizingSet lam1 lam2 lam3 δ χ ∧
      (∀ t ≥ t0, z t ∈ localDomain χ) ∧
      (∀ t ≥ t0, ∀ i : Fin 3,
        pack6 (relPosError G b C (q0 t) (fun j ↦ q j t) i) (ζhat i t) ∈
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 6)) Υ) ∧
      (∀ t ≥ t0,
        lyapunovV Γ (z t) ≤ lyapunovV Γ (z t0) * Real.exp (-(lam3 / lam2) * (t - t0)) +
          ((lam2 * δ) / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))) ∧
      (∀ t ≥ t0,
        (z t).norm ≤ Real.sqrt (lam2 / lam1) *
          Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0))))) ∧
      Tendsto
        (fun t ↦ Real.sqrt (lam2 / lam1) *
          Real.sqrt ((z t0).norm ^ 2 * Real.exp (-(lam3 / lam2) * (t - t0)) +
            (δ / lam3) * (1 - Real.exp (-(lam3 / lam2) * (t - t0)))))
        atTop (𝓝 (Real.sqrt ((lam2 / lam1) * (δ / lam3)))) ∧
      (∀ t ≥ t0, ∀ i : Fin 3,
        let η := fun j s ↦ relPosError G b C (q0 s) (fun l ↦ q l s) j
        let u := fun j s ↦ distributedController (gInv j (q j s))
          (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim
            (pack6 (η j s) (ζhat j s)) (θhat j s))
          k1 k2 k3 (η j s) (ζhat j s) (η j s - ηhat j s) (ρ j s)
        let τ :=
          (fderiv ℝ (fun θ' ↦ outScale • net.reparamEval witnessNet_inDim witnessNet_outDim
              (pack6 (η i t) (ζhat i t)) θ') (θhat i t)).adjoint
            (ζhat i t + k1 • η i t) -
          k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
        ‖η i t‖ ≤ lamHBar * χ ∧
        ‖ζhat i t‖ ≤ (lamHBar * (k1 + 1) + k3 + 2) * χ ∧
        ‖ηhat i t‖ ≤ (lamHBar + 1) * χ ∧
        ‖ρ i t‖ ≤ χ ∧
        ‖q i t‖ ≤ q0Bar + χ ∧
        ‖qdot i t‖ ≤ q0DotBar + (k1 + 1) * χ ∧
        ‖θhat i t‖ ≤ Real.sqrt (1 + eps) * θbar ∧
        ‖u i t‖ ≤ uBar ∧
        ‖(∑ j ∈ G.neighborFinset i,
            ((g j (q j t)).toEuclideanLin (u j t) - (g i (q i t)).toEuclideanLin (u i t))) -
          b i • (((C i)ᵀ * C i).toEuclideanLin ((g i (q i t)).toEuclideanLin (u i t))) -
          (k3 ^ 2 - 2) • (η i t - ηhat i t) - (2 * k3 + k4 + k5) • ρ i t‖ ≤
          (2 * (3 : ℝ) + lamHBar) * gBar * uBar + (|k3 ^ 2 - 2| + |2 * k3 + k4 + k5|) * χ ∧
        ‖krsticProj (Γ i) θbar eps τ (θhat i t)‖ ≤ θdotBar) := by
  intro G b m C net Γ g gInv LNN L q0Bar q0DotBar ωBar θbar εbar M LPhi PhiBar DConst gBar
    gInvBar eps k1 k2 k3 k4 k5 k6 χ t0 lamInvMin lamInvMax lamΓMin lamΓMax lamHMin lamHBar
    lamJMin lamJMax lam1 lam2 α1 α2 α3 α4 α5 α6 lam3 deltaBar δ uBar θdotBar Υ R
  have : NeZero net.outDim := instNeZeroWitnessNetOutDim
  have : NeZero net.paramCount := ⟨(LbDNN.paramCount_pos_of_outDim_pos net).ne'⟩
  let idx0 : Fin net.paramCount := ⟨0, LbDNN.paramCount_pos_of_outDim_pos net⟩
  let θstar : Fin 3 → EuclideanSpace ℝ (Fin net.paramCount) :=
    fun _ ↦ EuclideanSpace.single idx0 (1 / 10 : ℝ)
  let ω : ℝ → EuclideanSpace ℝ (Fin 3) := witnessOmega
  let q0 : ℝ → EuclideanSpace ℝ (Fin 3) := witnessQ0
  let q0dot : ℝ → EuclideanSpace ℝ (Fin 3) := witnessQ0Dot
  let q : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ q0
  let qdot : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ q0dot
  let ηhat : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  let ζhat : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  let ρ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ _ ↦ 0
  let θhat : Fin 3 → ℝ → EuclideanSpace ℝ (Fin net.paramCount) := fun _ _ ↦ 0
  have hparam13 : net.paramCount = 13 := witnessNet_paramCount
  have hspec :
      G.Connected ∧ (∀ i : Fin 3, 0 ≤ b i) ∧ IsTrackable b C ∧
        (4 / 3 : ℝ) ≤ lamHMin ∧ 0 ≤ lamHBar ∧ lamHBar ≤ 42 ∧
        1 ≤ lamJMin ∧ lamJMax ≤ 117 :=
    witness3_spectral_bounds net.paramCount hparam13
  obtain ⟨hG, hb, htrack, hlamHMin_ge, hlamHBar_nn, hlamHBar_le, hlamJMin, hlamJMax_le⟩ := hspec
  have hΓ : ∀ i : Fin 3, (Γ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΓ_eig : ∀ (i : Fin 3) (idx : Fin (Fintype.card (Fin net.paramCount))),
      (hΓ i).isHermitian.eigenvalues₀ idx = 1 := by
    intro i idx
    let hH := (hΓ i).isHermitian
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin net.paramCount)))
    let v := hH.eigenvectorBasis (e idx)
    have hv_ne : (⇑v : Fin net.paramCount → ℝ) ≠ 0 := by
      intro h0
      have hn : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e idx)
      have hv0 : v = 0 := PiLp.ext (congrFun h0)
      simp [hv0] at hn
    have hmul : hH.eigenvalues (e idx) • (⇑v : Fin net.paramCount → ℝ) = (1 : ℝ) • ⇑v := by
      rw [← hH.mulVec_eigenvectorBasis (e idx), one_smul]
      change (1 : Matrix (Fin net.paramCount) (Fin net.paramCount) ℝ) *ᵥ ⇑v = ⇑v
      exact Matrix.one_mulVec ⇑v
    rw [← hH.eigenvalues_apply_equivOfCardEq idx]
    exact smul_left_injective ℝ hv_ne hmul
  have hlow_Γ : ∀ i : Fin 3,
      lamInvMin ≤ ((hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩)⁻¹ :=
    fun i ↦ by rw [hΓ_eig i]; dsimp only [lamInvMin]; norm_num
  have hhigh_Γ : ∀ i : Fin 3,
      ((hΓ i).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin net.paramCount) - 1,
          Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)⁻¹ ≤ lamInvMax := fun i ↦ by
    rw [hΓ_eig i]; dsimp only [lamInvMax]; norm_num
  have hΓ_low : ∀ i : Fin 3,
      lamΓMin ≤ (hΓ i).isHermitian.eigenvalues₀
        ⟨Fintype.card (Fin net.paramCount) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
    fun i ↦ by rw [hΓ_eig i]
  have hΓ_high : ∀ i : Fin 3,
      (hΓ i).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ lamΓMax :=
    fun i ↦ by rw [hΓ_eig i]
  have hg_inv : ∀ (i : Fin 3) (qv : EuclideanSpace ℝ (Fin 3)), g i qv * gInv i qv = 1 :=
    fun _ _ ↦ mul_one 1
  have hθstar : IdealWeightsBounded θbar θstar := by
    refine ⟨by dsimp only [θbar]; norm_num, fun i ↦ ?_⟩
    dsimp only [θbar, θstar]
    simp
  have hθstar_ne : ∀ i : Fin 3, θstar i ≠ 0 := fun i h0 ↦ by
    have hv := congrArg (fun v : EuclideanSpace ℝ (Fin net.paramCount) ↦ v idx0) h0
    simp [θstar] at hv
  have hLip0 : LipschitzOnWith LNN witnessF0 (Metric.closedBall 0 R) :=
    lipschitzOnWith_witnessF0 R
  have hLipi : ∀ i : Fin 3, LipschitzOnWith LNN (witnessF i) (Metric.closedBall 0 R) :=
    fun i ↦ lipschitzOnWith_witnessF i R
  have hact_c2 : ContDiff ℝ 2 net.act := by
    change ContDiff ℝ 2 witnessNet.act
    rw [witnessNet_act]
    exact ((contDiff_id : ContDiff ℝ ⊤ id).sigmoid).of_le (by norm_num)
  obtain ⟨_, _, PhiBar0, LPhi0, M0, _, hPhi0_nn, hLPhi0_nn, hM0_nn,
      _, _, _, hPhi0_bd, hDΦ0_bd, hM0_bd⟩ :=
    exists_lbDNN_compact_bounds witnessF0 witnessF contDiff_witnessF0 contDiff_witnessF
      net witnessNet_inDim witnessNet_outDim hact_c2 R Υ (Real.sqrt (1 + eps) * θbar)
  let denom : ℝ := 100000 * (1 + PhiBar0 + LPhi0 + M0)
  have hdenom_pos : 0 < denom := by positivity
  let outScale : ℝ := 1 / denom
  have houtScale_pos : 0 < outScale := by positivity
  have hmul_Phi0 : outScale * PhiBar0 ≤ 1 / 100000 := by
    rw [show outScale * PhiBar0 = PhiBar0 / (100000 * (1 + PhiBar0 + LPhi0 + M0)) by
      dsimp [outScale, denom]; ring]
    rw [div_le_iff₀ hdenom_pos]
    nlinarith only [hPhi0_nn, hLPhi0_nn, hM0_nn]
  have hmul_LPhi0 : outScale * LPhi0 ≤ 1 / 100000 := by
    rw [show outScale * LPhi0 = LPhi0 / (100000 * (1 + PhiBar0 + LPhi0 + M0)) by
      dsimp [outScale, denom]; ring]
    rw [div_le_iff₀ hdenom_pos]
    nlinarith only [hPhi0_nn, hLPhi0_nn, hM0_nn]
  have hmul_M0 : outScale * M0 ≤ 1 / 100000 := by
    rw [show outScale * M0 = M0 / (100000 * (1 + PhiBar0 + LPhi0 + M0)) by
      dsimp [outScale, denom]; ring]
    rw [div_le_iff₀ hdenom_pos]
    nlinarith only [hPhi0_nn, hLPhi0_nn, hM0_nn]
  have hθstar_norm : ∀ i : Fin 3, ‖θstar i‖ ≤ Real.sqrt (1 + eps) * θbar := fun i ↦ by
    have hsqrt1 : 1 ≤ Real.sqrt (1 + eps) := by
      dsimp only [eps]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + 1) := Real.sqrt_le_sqrt (by norm_num)
    calc ‖θstar i‖ ≤ θbar := hθstar.2 i
      _ ≤ Real.sqrt (1 + eps) * θbar :=
        le_mul_of_one_le_left (by dsimp only [θbar]; norm_num) hsqrt1
  have hΥ_le : Υ ≤ 12000 := by
    dsimp only [Υ, k1, k3, χ]
    rw [upsilonRadius_def]
    nlinarith only [hlamHBar_le]
  have hε_bd : ∀ i κ, ‖κ‖ ≤ Υ →
      ‖(witnessF0 κ - witnessF i κ) -
          outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ (θstar i)‖ ≤
        εbar := by
    intro i κ hκ
    have hPhi_i :
        ‖outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ (θstar i)‖ ≤
          1 / 100000 := by
      rw [norm_smul, Real.norm_of_nonneg houtScale_pos.le]
      exact (mul_le_mul_of_nonneg_left (hPhi0_bd κ (θstar i) hκ (hθstar_norm i))
        houtScale_pos.le).trans hmul_Phi0
    have hdiff_i : ‖witnessF0 κ - witnessF i κ‖ ≤ 9 / 250 := by
      calc ‖witnessF0 κ - witnessF i κ‖ ≤ (3 / 1000000 : ℝ) * ‖κ‖ :=
            norm_witnessF_sub_witnessF0_le i κ
        _ ≤ (3 / 1000000 : ℝ) * 12000 :=
            mul_le_mul_of_nonneg_left (hκ.trans hΥ_le) (by norm_num)
        _ = 9 / 250 := by norm_num
    dsimp only [εbar]
    calc ‖(witnessF0 κ - witnessF i κ) -
            outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ (θstar i)‖
        ≤ ‖witnessF0 κ - witnessF i κ‖ +
            ‖outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ (θstar i)‖ :=
          norm_sub_le _ _
      _ ≤ 9 / 250 + 1 / 100000 := add_le_add hdiff_i hPhi_i
      _ ≤ 1 / 10 := by norm_num
  have hPhi_bd : ∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
      ‖outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ th‖ ≤ PhiBar := by
    intro κ th hκ hth
    dsimp only [PhiBar]
    rw [norm_smul, Real.norm_of_nonneg houtScale_pos.le]
    exact (mul_le_mul_of_nonneg_left (hPhi0_bd κ th hκ hth) houtScale_pos.le).trans
      (hmul_Phi0.trans (by norm_num))
  have hDΦ_bd : ∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
      ‖fderiv ℝ (fun θ' ↦
        outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th‖ ≤ LPhi := by
    intro κ th hκ hth
    have hdiff :=
      (net.hasFDerivAt_reparamEval_weight witnessNet_inDim witnessNet_outDim
        (hact_c2.differentiable (by norm_num)) κ th).1
    have hfd :
        fderiv ℝ (fun θ' ↦
            outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th =
          outScale • fderiv ℝ (fun θ' ↦
            net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th :=
      (hdiff.hasFDerivAt.const_smul outScale).fderiv
    dsimp only [LPhi]
    rw [hfd, norm_smul, Real.norm_of_nonneg houtScale_pos.le]
    exact (mul_le_mul_of_nonneg_left (hDΦ0_bd κ th hκ hth) houtScale_pos.le).trans
      (hmul_LPhi0.trans (by norm_num))
  have hM_bd : ∀ κ th, ‖κ‖ ≤ Υ → ‖th‖ ≤ Real.sqrt (1 + eps) * θbar →
      outScale *
        ‖iteratedFDeriv ℝ 2
          (fun θ' ↦ net.reparamEval witnessNet_inDim witnessNet_outDim κ θ') th‖ ≤ M := by
    intro κ th hκ hth
    dsimp only [M]
    exact (mul_le_mul_of_nonneg_left (hM0_bd κ th hκ hth) houtScale_pos.le).trans
      (hmul_M0.trans (by norm_num))
  have hh_bd : ∀ κ : Fin 3 → EuclideanSpace ℝ (Fin 6), (∀ i, ‖κ i‖ ≤ Υ) →
      ‖stack3 fun i ↦ witnessF0 (κ i) - witnessF i (κ i)‖ ≤ DConst := by
    intro κ hκ
    have hi_le : ∀ i : Fin 3, ‖witnessF0 (κ i) - witnessF i (κ i)‖ ≤ 9 / 250 := fun i ↦
      (norm_witnessF_sub_witnessF0_le i (κ i)).trans
        ((mul_le_mul_of_nonneg_left ((hκ i).trans hΥ_le) (by norm_num)).trans (by norm_num))
    have hsq : ∀ i : Fin 3, ‖witnessF0 (κ i) - witnessF i (κ i)‖ ^ 2 ≤ (9 / 250 : ℝ) ^ 2 :=
      fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hi_le i) 2
    dsimp only [DConst]
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [norm_sq_stack3, Fin.sum_univ_three]
    nlinarith only [hsq 0, hsq 1, hsq 2]
  have hg_bd : ∀ (i : Fin 3) (qv : EuclideanSpace ℝ (Fin 3)),
      ‖qv‖ ≤ q0Bar + χ → ‖(g i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gBar := by
    intro i qv _
    dsimp only [g, gBar]
    exact opNorm_one_toEuclideanLin_le
  have hgInv_bd : ∀ (i : Fin 3) (qv : EuclideanSpace ℝ (Fin 3)),
      ‖qv‖ ≤ q0Bar + χ → ‖(gInv i qv).toEuclideanLin.toContinuousLinearMap‖ ≤ gInvBar := by
    intro i qv _
    dsimp only [gInv, gInvBar]
    exact opNorm_one_toEuclideanLin_le
  have hlam3_ge : (2 / 5 : ℝ) ≤ lam3 := by
    dsimp only [lam3, α1, α2, α3, α4, α5, α6, k1, k2, k3, k4, k5, k6, L, LPhi]
    rw [minDecayRate_def, alpha1Rate_def, alpha2Rate_def, alpha3Rate_def, alpha4Rate_def,
      alpha5Rate_def, alpha6Rate_def]
    have hL_val : (LNN : ℝ) = 1 / 100000 := rfl
    have hk1_abs : |(1 : ℝ) - (65 / 100 : ℝ) ^ 2| = 231 / 400 := by norm_num
    rw [hL_val, hk1_abs]
    have hH2 : lamHBar ^ 2 ≤ 42 ^ 2 := by nlinarith only [hlamHBar_nn, hlamHBar_le]
    have ha1 : (4 / 5 : ℝ) ≤
        2 * (65 / 100) - (65 / 100) * (231 / 400) / (1 + 231 / 400) -
          2 * (65 / 100) * lamHBar * (1 / 50000) -
          (1 / 100000) * 3 * (1 + 65 / 100) * (lamHBar + 1) * (2 * lamHBar + 1) := by
      nlinarith only [hlamHBar_nn, hlamHBar_le, hH2]
    have ha2 : (4 / 5 : ℝ) ≤
        12 * lamHMin - 12 -
          (1 / 100000) * 3 *
            (2 * 1 + 2 * (2 * lamHBar + 1) + (1 + 65 / 100) * (2 * lamHBar + 1) +
              (2 * lamHBar ^ 2 + lamHBar) + 4) -
          (1 / 50000) * (1 + lamHBar) - 2 * (65 / 100) -
          (231 / 400) * (1 + 231 / 400) / (65 / 100) := by
      nlinarith only [hlamHMin_ge, hlamHBar_nn, hlamHBar_le, hH2]
    have ha3 : (4 / 5 : ℝ) ≤
        1 * (2 - 1 / 50000 - 2 * (1 / 100000) * 3 * (lamHBar + 1)) := by
      nlinarith only [hlamHBar_nn, hlamHBar_le]
    have ha4 : (4 / 5 : ℝ) ≤
        15 - 12 -
          (1 / 100000) * 3 * (2 * 1 + 4 + (1 + 65 / 100) * (2 * lamHBar + 1) + 2) * lamHBar -
          (1 / 100000) * 3 * (2 * lamHBar ^ 2 + lamHBar) - 1 / 50000 - 2 * (1 / 100000) * 3 := by
      nlinarith only [hlamHBar_nn, hlamHBar_le, hH2]
    have ha5 : (4 / 5 : ℝ) ≤ 2 * 1 - 2 * (1 / 100000) * 3 * (lamHBar + 1) - 1 / 50000 := by
      nlinarith only [hlamHBar_nn, hlamHBar_le]
    have ha6 : (4 / 5 : ℝ) ≤
        2 * lamJMin - (1 / 50000) * (1 + (2 * (65 / 100) + 1) * lamHBar + 3) := by
      nlinarith only [hlamJMin, hlamHBar_nn, hlamHBar_le]
    have hmin_ge :
        (4 / 5 : ℝ) ≤ min (min (min _ _) (min _ _)) (min _ _) :=
      le_min (le_min (le_min ha1 ha2) (le_min ha3 ha4)) (le_min ha5 ha6)
    linarith only [hmin_ge]
  have hlam3_pos : 0 < lam3 := lt_of_lt_of_le (by norm_num) hlam3_ge
  have hdeltaBar_le : deltaBar ≤ 1 / 2 := by
    have hs2 : Real.sqrt (1 + 1) ≤ 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt (1 + 1) := Real.sqrt_nonneg _
    have hsq : (1 + Real.sqrt (1 + 1)) ^ 2 ≤ 9 := by nlinarith only [hs2, hs2_nn]
    have hle :
        (3 : ℝ) * ((1 / 50000 / 2) * (1 + Real.sqrt (1 + 1)) ^ 2 * (1 / 10) ^ 2 + 1 / 10) ≤
          (3 : ℝ) * ((1 / 50000 / 2) * 9 * (1 / 10) ^ 2 + 1 / 10) := by
      gcongr
    dsimp only [deltaBar, M, eps, θbar, εbar]
    linarith only [hle]
  have hδ_pos : 0 < δ := by
    dsimp only [δ, k2, k4, k6, L, q0Bar, q0DotBar, ωBar, θbar, DConst]
    rw [uubDisturbanceBound_def]
    have h1 : 0 ≤ (deltaBar + (3 : ℝ) * (1 / 100) + 2 * (LNN : ℝ) * 3 ^ 2 * (1 + 1)) ^ 2 /
        (lamHMin * 12) := by
      have hlamHMin_pos : 0 < lamHMin := lt_of_lt_of_le (by norm_num) hlamHMin_ge
      positivity
    have h2 : 0 ≤ (lamHBar * (1 / 5) +
        2 * (LNN : ℝ) * 3 ^ 2 * lamHBar * (1 + 1) +
        (3 : ℝ) * (1 / 100) * lamHBar) ^ 2 / (2 * 15) := by positivity
    have hlamJMax_pos : 0 < lamJMax :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hlamJMin)
        (minEigParamInteraction_le_maxEigParamInteraction G net.paramCount)
    have h3 : 0 < (2 : ℝ) * (3 * (1 / 10) ^ 2) * lamJMax := by positivity
    linarith only [h1, h2, h3]
  have hδ_le : δ ≤ 15 := by
    dsimp only [δ, k2, k4, k6, L, q0Bar, q0DotBar, ωBar, θbar, DConst]
    rw [uubDisturbanceBound_def]
    have hL_val : (LNN : ℝ) = 1 / 100000 := rfl
    rw [hL_val]
    have hterm1 :
        (deltaBar + 3 * (1 / 100) + 2 * (1 / 100000) * 3 ^ 2 * (1 + 1)) ^ 2 /
          (lamHMin * 12) ≤ 1 := by
      rw [div_le_one (by linarith only [hlamHMin_ge])]
      have hdelta_nn : 0 ≤ deltaBar := by
        dsimp only [deltaBar, M, eps, θbar, εbar]
        positivity
      nlinarith only [hdeltaBar_le, hdelta_nn, hlamHMin_ge]
    have hterm2 :
        (lamHBar * (1 / 5) + 2 * (1 / 100000) * 3 ^ 2 * lamHBar * (1 + 1) +
          3 * (1 / 100) * lamHBar) ^ 2 / (2 * 15) ≤ 6 := by
      rw [div_le_iff₀ (by norm_num)]
      have hH2 : lamHBar ^ 2 ≤ 42 ^ 2 := by nlinarith only [hlamHBar_nn, hlamHBar_le]
      nlinarith only [hlamHBar_nn, hlamHBar_le, hH2]
    have hterm3 : (2 : ℝ) * (3 * (1 / 10) ^ 2) * lamJMax ≤ 8 := by
      linarith only [hlamJMax_le]
    linarith only [hterm1, hterm2, hterm3]
  have hlam1_eq : lam1 = 1 / 2 := by dsimp only [lam1, lamInvMin]; norm_num
  have hlam2_eq : lam2 = 1 / 2 := by dsimp only [lam2, lamInvMax]; norm_num
  have hdiv_le : δ / lam3 ≤ 40 := by
    rw [div_le_iff₀ hlam3_pos]
    nlinarith only [hδ_le, hlam3_ge]
  have hfeas : FeasibleDomainBound lam1 lam2 lam3 δ χ := by
    rw [FeasibleDomainBound_def, hlam1_eq, hlam2_eq]
    have h1' : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    dsimp only [χ]
    rw [h1', one_mul, ← Real.sqrt_mul (div_nonneg hδ_pos.le hlam3_pos.le)]
    have hrad : (δ / lam3) * (1 + 1) ≤ 80 := by linarith only [hdiv_le]
    have hsqrt80 : Real.sqrt 80 < 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt hrad) hsqrt80
  have hη_zero : ∀ (i : Fin 3) (s : ℝ),
      relPosError G b C (q0 s) (fun j ↦ q j s) i = 0 := fun i s ↦ by
    simp [q, relPosError_def]
  have hu_zero : ∀ (i : Fin 3) (s : ℝ),
      (let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
       let ηtildes := ηs - ηhat i s
       let κs := pack6 ηs (ζhat i s)
       distributedController (gInv i (q i s))
         (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs (θhat i s))
         k1 k2 k3 ηs (ζhat i s) ηtildes (ρ i s)) = 0 := by
    intro i s
    change distributedController (gInv i (q i s))
        (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim
          (pack6 (relPosError G b C (q0 s) (fun j ↦ q j s) i) (ζhat i s)) (θhat i s))
        k1 k2 k3 (relPosError G b C (q0 s) (fun j ↦ q j s) i) (ζhat i s)
        (relPosError G b C (q0 s) (fun j ↦ q j s) i - ηhat i s) (ρ i s) = 0
    rw [hη_zero i s]
    dsimp only [ηhat, ζhat, ρ, θhat, gInv, net]
    rw [witnessNet_reparamEval_zero, distributedController_def]
    simp
  have hq0_cont : Continuous q0 :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_witnessQ0 t).continuousAt
  have hq_cont : ∀ i : Fin 3, Continuous (q i) := fun _ ↦ hq0_cont
  have hηhat_cont : ∀ i : Fin 3, Continuous (ηhat i) := fun _ ↦ continuous_const
  have hρ_cont : ∀ i : Fin 3, Continuous (ρ i) := fun _ ↦ continuous_const
  have htarg_bd : TargetBounded q0Bar q0DotBar q0 q0dot t0 := by
    refine ⟨by dsimp only [q0Bar]; norm_num, by dsimp only [q0DotBar]; norm_num, fun t _ ↦ ⟨?_, ?_⟩⟩
    · dsimp only [q0, q0Bar]; rw [norm_witnessQ0]
    · dsimp only [q0dot, q0DotBar]; rw [norm_witnessQ0Dot]; norm_num
  have hdist_bd : DisturbanceBounded ωBar ω t0 := by
    refine ⟨by dsimp only [ωBar]; norm_num, fun t _ ↦ ?_⟩
    dsimp only [ω, ωBar]
    exact (norm_witnessOmega_le t).trans (by norm_num)
  have hθhat_init : ∀ i : Fin 3, ‖θhat i t0‖ ≤ Real.sqrt (1 + eps) * θbar := fun i ↦ by
    dsimp only [θhat]
    rw [norm_zero]
    dsimp only [eps, θbar]
    positivity
  have htarg : ∀ t ≥ t0, TargetDynamics witnessF0 q0 q0dot t := fun t _ ↦
    ⟨hasDerivAt_witnessQ0 t, hasDerivAt_witnessQ0Dot t⟩
  have hserv : ∀ (i : Fin 3), ∀ t ≥ t0, ServicerDynamics (witnessF i) (g i) ω (q i) (qdot i)
      (fun s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s))
          (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs (θhat i s))
          k1 k2 k3 ηs (ζhat i s) ηtildes (ρ i s)) t := by
    intro i t _
    refine ⟨hasDerivAt_witnessQ0 t, ?_⟩
    beta_reduce
    rw [hu_zero i t]
    have h10 : (g i (q i t)).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero _
    rw [h10, add_zero, show q i t = witnessQ0 t from rfl, show qdot i t = witnessQ0Dot t from rfl,
      witnessF_add_witnessOmega_eq i t]
    exact hasDerivAt_witnessQ0Dot t
  have hobs : ∀ t ≥ t0, DistributedObserver G b C g k3 k4 k5 q
      (fun i s ↦ relPosError G b C (q0 s) (fun j ↦ q j s) i) ηhat ζhat ρ
      (fun i s ↦
        let ηs := relPosError G b C (q0 s) (fun j ↦ q j s) i
        let ηtildes := ηs - ηhat i s
        let κs := pack6 ηs (ζhat i s)
        distributedController (gInv i (q i s))
          (outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs (θhat i s))
          k1 k2 k3 ηs (ζhat i s) ηtildes (ρ i s)) t := by
    intro t _ i
    refine ⟨hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3)), ?_⟩
    beta_reduce
    simp_rw [hu_zero _ t]
    have hRHS :
        (∑ j ∈ G.neighborFinset i,
            ((g j (q j t)).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)) -
              (g i (q i t)).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)))) -
          b i • (((C i)ᵀ * C i).toEuclideanLin
            ((g i (q i t)).toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)))) -
          (k3 ^ 2 - 2) • (relPosError G b C (q0 t) (fun j ↦ q j t) i - ηhat i t) -
          (2 * k3 + k4 + k5) • ρ i t = 0 := by
      rw [hη_zero i t]
      simp [ηhat, ρ]
    rw [hRHS]
    exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))
  have hρ_int : ∀ (i : Fin 3) (s : ℝ),
      ρ i s = rhoFilterIntegralRHS k3 k4 k5
        (fun u ↦ relPosError G b C (q0 u) (fun j ↦ q j u) i - ηhat i u) (ρ i) t0 s := by
    intro i s
    ext a
    simp [rhoFilterIntegralRHS_apply, hη_zero i, ηhat, ρ]
  have hθhat : ∀ (i : Fin 3), ∀ t ≥ t0,
      let ηs := relPosError G b C (q0 t) (fun j ↦ q j t) i
      let κs := pack6 ηs (ζhat i t)
      let τi :=
        (fderiv ℝ (fun θ' ↦
            outScale • net.reparamEval witnessNet_inDim witnessNet_outDim κs θ')
            (θhat i t)).adjoint (ζhat i t + k1 • ηs) -
          k6 • (θhat i t - ∑ j ∈ G.neighborFinset i, (θhat j t - θhat i t))
      HasDerivAt (θhat i) (krsticProj (Γ i) θbar eps τi (θhat i t)) t := by
    intro i t _ ηs κs τi
    have hτ0 : τi = 0 := by
      dsimp only [τi, ηs, κs]
      rw [hη_zero i t]
      simp [ζhat, θhat]
    rw [hτ0, krsticProj_eq_self_of_norm_le (Γ i) (by dsimp only [θbar]; norm_num)
        (by dsimp only [eps]; norm_num) _ _ (by simp [θhat]; dsimp only [θbar]; norm_num), map_zero]
    exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin net.paramCount))
  have hq0dot_ne : q0dot t0 ≠ 0 := by
    intro h0
    have ha := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    dsimp only [t0, q0dot] at ha
    simp [witnessQ0Dot] at ha
  have hω_ne : ω t0 ≠ 0 := by
    intro h0
    have ha := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
    dsimp only [t0, ω] at ha
    simp [witnessOmega] at ha
  have hf0_ne : witnessF0 ≠ 0 := by
    intro h0
    have hv := congrArg
      (fun f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) ↦
        f (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) 0) h0
    simp only [witnessF0_apply, Pi.zero_apply, PiLp.zero_apply] at hv
    have hs0 : (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) (Fin.castAdd 3 0) = 1 := by simp
    rw [hs0] at hv
    norm_num at hv
  have hfi_ne_f0 : ∀ i : Fin 3, witnessF i ≠ witnessF0 := by
    intro i h0
    have hv := congrArg
      (fun f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) ↦
        f (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) 2) h0
    have hs0 : (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) 0 = 1 := by simp
    have hs2 : (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) 2 = 0 := by simp
    have he2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
    rw [witnessF_apply, hs0, hs2, he2] at hv
    linarith only [hv]
  have hfi_pw : ∀ i j : Fin 3, i ≠ j → witnessF i ≠ witnessF j := by
    intro i j hij heq
    have hv := congrArg
      (fun f : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 3) ↦
        f (EuclideanSpace.single (2 : Fin 6) (1 : ℝ)) 2) heq
    have hs0 : (EuclideanSpace.single (2 : Fin 6) (1 : ℝ)) 0 = 0 := by simp
    have hs2 : (EuclideanSpace.single (2 : Fin 6) (1 : ℝ)) 2 = 1 := by simp
    have he2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp
    rw [witnessF_apply, witnessF_apply, hs0, hs2, he2] at hv
    have hij' : ((i : ℝ) / 1000000 : ℝ) = (j : ℝ) / 1000000 := by linarith only [hv]
    have hcast : (i : ℝ) = (j : ℝ) := by linarith only [hij']
    exact hij (Fin.ext (Nat.cast_injective hcast))
  have hL_pos : (0 : ℝ) < L := by change (0 : ℝ) < 1 / 100000; norm_num
  have hlamInvMin : 0 < lamInvMin := by dsimp only [lamInvMin]; norm_num
  have hlamΓMin : 0 < lamΓMin := by dsimp only [lamΓMin]; norm_num
  have hθbar_pos : 0 < θbar := by dsimp only [θbar]; norm_num
  have hM_nn : 0 ≤ M := by dsimp only [M]; norm_num
  have hLPhi_nn : 0 ≤ LPhi := by dsimp only [LPhi]; norm_num
  have hgBar_nn : 0 ≤ gBar := by dsimp only [gBar]; norm_num
  have heps_pos : 0 < eps := by dsimp only [eps]; norm_num
  have hk1_pos : 0 < k1 := by dsimp only [k1]; norm_num
  have hk2_pos : 0 < k2 := by dsimp only [k2]; norm_num
  have hk3_nn : 0 ≤ k3 := by dsimp only [k3]; norm_num
  have hk4_pos : 0 < k4 := by dsimp only [k4]; norm_num
  have hk6_nn : 0 ≤ k6 := by dsimp only [k6]; norm_num
  refine ⟨outScale, θstar, ω, q0, q0dot, q, qdot, ηhat, ζhat, ρ, θhat, ?_⟩
  intro z
  have hz0_normSq : (z t0).normSq = 3 / 100 := by
    rw [ClosedLoopState.normSq_def]
    have he0 : (z t0).e = 0 := by
      ext ⟨i, a⟩
      simp [z, trackingError_def, q]
    have hr0 : (z t0).r = 0 := by
      ext ⟨i, a⟩
      simp [z, trackingError_def, q, qdot]
    have hηt0 : (z t0).ηtilde = 0 := by
      ext ⟨i, a⟩
      simp only [z, closedLoopStateOfTraj_ηtilde, stack3_apply, PiLp.zero_apply]
      rw [hη_zero i t0]
      simp [ηhat]
    have hrt0 : (z t0).rtilde = 0 := by
      ext ⟨i, a⟩
      simp only [z, closedLoopStateOfTraj_rtilde, stack3_apply, PiLp.zero_apply]
      have hηd0 : relPosError G b C (q0dot t0) (fun j ↦ qdot j t0) i = 0 := by
        simp [qdot, relPosError_def]
      rw [hηd0, hη_zero i t0]
      simp [ζhat, ηhat, ρ]
    have hρ0 : (z t0).ρ = 0 := by
      ext ⟨i, a⟩
      simp [z, ρ]
    have hθ0 : ∑ i : Fin 3, ‖(z t0).θtilde i‖ ^ 2 = 3 / 100 := by
      have hterm : ∀ i : Fin 3, ‖(z t0).θtilde i‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := fun i ↦ by
        simp [z, θhat, θstar]
      simp_rw [hterm]
      norm_num
    rw [he0, hr0, hηt0, hrt0, hρ0, hθ0]
    norm_num
  have hz0_norm : (z t0).norm = Real.sqrt (3 / 100) := by
    rw [ClosedLoopState.norm_def, hz0_normSq]
  have hz0_pos : 0 < (z t0).norm := by
    rw [hz0_norm]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hz0_stab : z t0 ∈ stabilizingSet lam1 lam2 lam3 δ χ := by
    rw [stabilizingSet_def, Set.mem_ofPred_eq, hlam1_eq, hlam2_eq, hz0_norm]
    have hden : (1 / 2 : ℝ) / (1 / 2 : ℝ) = 1 := by norm_num
    dsimp only [χ]
    rw [hden, one_mul]
    exact Real.sqrt_le_sqrt (by linarith only [hdiv_le])
  have hclosed := closedLoop_lbDNN_exponential_uub_stability G hG hb C htrack net
    witnessNet_inDim witnessNet_outDim hact_c2 houtScale_pos hΓ
    (lamInvMin := lamInvMin) (lamInvMax := lamInvMax) (lamΓMin := lamΓMin) (lamΓMax := lamΓMax)
    hlamInvMin hlamΓMin hlow_Γ hhigh_Γ hΓ_low hΓ_high
    witnessF0 witnessF g gInv hg_inv ω θstar
    (q0Bar := q0Bar) (q0DotBar := q0DotBar) (ωBar := ωBar) (θbar := θbar) (εbar := εbar)
    (M := M) (LPhi := LPhi) (PhiBar := PhiBar) (DConst := DConst)
    (gBar := gBar) (gInvBar := gInvBar) (eps := eps)
    (k1 := k1) (k2 := k2) (k3 := k3) (k4 := k4) (k5 := k5) (k6 := k6) (χ := χ) (t0 := t0)
    (LNN := LNN) hLip0 hLipi hθbar_pos hM_nn hLPhi_nn hgBar_nn
    heps_pos hk1_pos hk2_pos hk3_nn hk4_pos hk6_nn
    hθstar (q0 := q0) (q0dot := q0dot) (q := q) (qdot := qdot)
    (ηhat := ηhat) (ζhat := ζhat) (ρ := ρ) (θhat := θhat)
    hq0_cont hq_cont hηhat_cont hρ_cont htarg_bd hdist_bd hθhat_init
    hε_bd hPhi_bd hDΦ_bd hM_bd hh_bd hg_bd hgInv_bd htarg hserv hobs hρ_int hθhat
    hlam3_pos hfeas hz0_stab
  exact ⟨houtScale_pos, hL_pos, by dsimp only [DConst]; norm_num,
    by dsimp only [PhiBar]; norm_num, by dsimp only [LPhi]; norm_num,
    by dsimp only [M]; norm_num, by dsimp only [εbar]; norm_num,
    hk1_pos, hθstar_ne, hq0dot_ne, hω_ne, hf0_ne, hfi_ne_f0, hfi_pw, hz0_pos,
    hG, hb, htrack, hΓ, hθstar, hg_inv, hLip0, hLipi, hq0_cont, hq_cont, hηhat_cont, hρ_cont,
    htarg_bd, hdist_bd, hθhat_init, hε_bd, hPhi_bd, hDΦ_bd, hM_bd, hh_bd, hg_bd, hgInv_bd,
    htarg, hserv, hobs, hρ_int, hθhat, hlam3_pos, hfeas, hz0_stab,
    hclosed.1, hclosed.2.1, hclosed.2.2.1, hclosed.2.2.2.1, hclosed.2.2.2.2.1, hclosed.2.2.2.2.2⟩

end JointNonVacuity

end Papers.arxiv_2501_04160
