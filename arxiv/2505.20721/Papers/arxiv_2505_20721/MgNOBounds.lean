module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijun Ye, Chen-Song Zhang, Wansheng Wang,
   "Recurrent Neural Operators: Stable Long-Term PDE Prediction", arXiv:2505.20721 (v1),
   https://arxiv.org/abs/2505.20721v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Papers.arxiv_2505_20721.Architecture

/-!
# Boundedness of Multigrid Neural Operators and Universal Approximation

This module formalizes Proposition 1 and Lemma 1 from Appendix B of `arXiv:2505.20721v1`:

1. **Boundedness and Lipschitz continuity of Multigrid Neural Operators
   (`residualCorrection_bounded`, `multigridHierarchy_vCycle_bounded`,
   `deepNeuralOperator_lipschitz`, `mgno_bounded`)**:
   proves that residual correction iterations $\mathcal{I}_\kappa^{(a)}$, restriction operators
   $\mathcal{R}_a^b$, prolongation operators $\mathcal{P}_b^a$, and multi-level V-cycle operators
   $\mathcal{K}^l$ are bounded linear operators, and that composing $L + 1$ hidden layers with
   Lipschitz activations and affine biases yields a bounded, Lipschitz-continuous Multigrid Neural
   Operator $\mathcal{G}_\theta$ (Proposition 1).
2. **Universal approximation property (`PeriodicSobolevNeuralOperator`,
   `exists_neuralOperator_approx_compact`)**: constructs finite-band Fourier-encoded sigmoid neural
   operators on periodic Sobolev spaces $H^s_{\mathrm{per}}([0, 1]^2) \to
   H^r_{\mathrm{per}}([0, 1]^2)$ (`UnitAddTorus.PeriodicSobolev 2 1`) and proves that every
   continuous operator $\mathcal{O}^* : H^s_{\mathrm{per}}([0, 1]^2) \to
   H^r_{\mathrm{per}}([0, 1]^2)$ can be uniformly approximated within $\epsilon > 0$ on any
   compact set $\mathcal{C} \subset H^s_{\mathrm{per}}([0, 1]^2)$ (Lemma 1).

## Main declarations

- `Papers.arxiv_2505_20721.residualCorrectionStep_norm_sub_le`,
  `Papers.arxiv_2505_20721.residualCorrection_bounded`,
  `Papers.arxiv_2505_20721.mgnoRestrict_norm_le`,
  `Papers.arxiv_2505_20721.mgnoProlong_norm_le`,
  `Papers.arxiv_2505_20721.multigridHierarchy_vCycle_bounded`,
  `Papers.arxiv_2505_20721.deepNeuralOperator_lipschitz`,
  `Papers.arxiv_2505_20721.mgno_bounded`,
  `Papers.arxiv_2505_20721.MultigridHierarchy.toContinuousLinearMap`,
  `Papers.arxiv_2505_20721.channelVCycleCLM`,
  `Papers.arxiv_2505_20721.mkMultigridNeuralOperator`,
  `Papers.arxiv_2505_20721.mgno_vCycle_bounded`,
  `Papers.arxiv_2505_20721.concreteGridVcycleHierarchy`.
- `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator`,
  `Papers.arxiv_2505_20721.PeriodicSobolevNeuralOperator.eval`,
  `Papers.arxiv_2505_20721.exists_neuralOperator_approx_compact`.

## Source correspondence

From `RNO.tex` (`arXiv:2505.20721v1`):

- Appendix B, Proposition 1: `residualCorrectionStep_norm_sub_le`,
  `residualCorrection_bounded`, `mgnoRestrict_norm_le`, `mgnoProlong_norm_le`,
  `multigridHierarchy_vCycle_bounded`, `deepNeuralOperator_lipschitz`, `mgno_bounded`.
- Appendix B, Lemma 1: `PeriodicSobolevNeuralOperator`,
  `PeriodicSobolevNeuralOperator.eval`, `exists_neuralOperator_approx_compact`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_20721

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Metric Set UnitAddTorus

/-! ### 1. Boundedness of Multigrid V-Cycles and Multigrid Neural Operators (Proposition 1) -/

section MgNOBoundedness

/-- Difference bound for a single residual-correction smoothing step
`residualCorrectionStep A B f u = u + B (f - A u)` with continuous linear operators `A, B`. -/
lemma residualCorrectionStep_norm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : V →L[ℝ] V) (f₁ f₂ u₁ u₂ : V) :
    ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖ ≤
      (1 + ‖B‖ * ‖A‖) * ‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖ := by
  have hdecomp :
      residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂ =
        (u₁ - u₂) + B (f₁ - f₂) - B (A (u₁ - u₂)) := by
    simp only [residualCorrectionStep_apply, map_sub]
    abel
  calc ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖
      = ‖(u₁ - u₂) + B (f₁ - f₂) - B (A (u₁ - u₂))‖ := by rw [hdecomp]
    _ ≤ ‖(u₁ - u₂) + B (f₁ - f₂)‖ + ‖B (A (u₁ - u₂))‖ := norm_sub_le _ _
    _ ≤ (‖u₁ - u₂‖ + ‖B (f₁ - f₂)‖) + ‖B‖ * ‖A (u₁ - u₂)‖ :=
        add_le_add (norm_add_le _ _) (B.le_opNorm _)
    _ ≤ (‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖) + ‖B‖ * (‖A‖ * ‖u₁ - u₂‖) := by
        refine add_le_add (add_le_add le_rfl (B.le_opNorm _)) ?_
        exact mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg B)
    _ = (1 + ‖B‖ * ‖A‖) * ‖u₁ - u₂‖ + ‖B‖ * ‖f₁ - f₂‖ := by ring

/-- Multi-step residual correction `residualCorrection` with continuous linear operators
`As, Bs` is jointly Lipschitz in `(u, f)` and vanishes at `(0, 0)`. -/
theorem residualCorrection_bounded {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ (As Bs : List (V →L[ℝ] V)),
      ∃ (C_u C_f : ℝ), 0 ≤ C_u ∧ 0 ≤ C_f ∧
        (∀ f₁ f₂ u₁ u₂,
          ‖residualCorrection (As.map fun T ↦ (T : V → V))
              (Bs.map fun T ↦ (T : V → V)) f₁ u₁ -
            residualCorrection (As.map fun T ↦ (T : V → V))
              (Bs.map fun T ↦ (T : V → V)) f₂ u₂‖ ≤
            C_u * ‖u₁ - u₂‖ + C_f * ‖f₁ - f₂‖) ∧
        residualCorrection (As.map fun T ↦ (T : V → V))
          (Bs.map fun T ↦ (T : V → V)) 0 0 = 0
  | [], _ => ⟨1, 0, zero_le_one, le_rfl, fun _ _ u₁ u₂ ↦ by simp, rfl⟩
  | _ :: _, [] => ⟨1, 0, zero_le_one, le_rfl, fun _ _ u₁ u₂ ↦ by simp, rfl⟩
  | A :: As, B :: Bs => by
    obtain ⟨C_u', C_f', hCu', hCf', hrec, hzero⟩ := residualCorrection_bounded As Bs
    let α : ℝ := 1 + ‖B‖ * ‖A‖
    let β : ℝ := ‖B‖
    refine ⟨C_u' * α, C_u' * β + C_f', by positivity, by positivity, fun f₁ f₂ u₁ u₂ ↦ ?_, ?_⟩
    · change ‖residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₁ u₁ -
        residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) f₂ u₂‖ ≤
          C_u' * α * ‖u₁ - u₂‖ + (C_u' * β + C_f') * ‖f₁ - f₂‖
      rw [residualCorrection_cons, residualCorrection_cons]
      have h1 := hrec f₁ f₂ (residualCorrectionStep A B f₁ u₁) (residualCorrectionStep A B f₂ u₂)
      have h2 := residualCorrectionStep_norm_sub_le A B f₁ f₂ u₁ u₂
      have h3 : C_u' * ‖residualCorrectionStep A B f₁ u₁ - residualCorrectionStep A B f₂ u₂‖ ≤
          C_u' * (α * ‖u₁ - u₂‖ + β * ‖f₁ - f₂‖) :=
        mul_le_mul_of_nonneg_left h2 hCu'
      linarith [show C_u' * (α * ‖u₁ - u₂‖ + β * ‖f₁ - f₂‖) + C_f' * ‖f₁ - f₂‖ =
        C_u' * α * ‖u₁ - u₂‖ + (C_u' * β + C_f') * ‖f₁ - f₂‖ by ring]
    · change residualCorrection ((A : V → V) :: As.map fun T ↦ (T : V → V))
          ((B : V → V) :: Bs.map fun T ↦ (T : V → V)) 0 0 = 0
      simp only [residualCorrection_cons, residualCorrectionStep_apply, map_zero, sub_self,
        add_zero, hzero]

/-- Norm bound for the multigrid restriction operator
$\mathcal{R}_a^b(f^{(a)}, u^{(a)}) = (\mathcal{R}(f^{(a)} - \mathcal{A} u^{(a)}), 0)$. -/
theorem mgnoRestrict_norm_le {V_fine V_coarse : Type*}
    [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
    [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
    (A : V_fine →L[ℝ] V_fine) (R : V_fine →L[ℝ] V_coarse) (f u : V_fine) :
    ‖(mgnoRestrict A R f u).1‖ ≤ ‖R‖ * (‖f‖ + ‖A‖ * ‖u‖) := by
  rw [mgnoRestrict_fst]
  calc ‖R (f - A u)‖
      ≤ ‖R‖ * ‖f - A u‖ := R.le_opNorm _
    _ ≤ ‖R‖ * (‖f‖ + ‖A u‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg R)
    _ ≤ ‖R‖ * (‖f‖ + ‖A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (A.le_opNorm u)) (norm_nonneg R)

/-- Norm bound for the multigrid prolongation operator
$\mathcal{P}_b^a((f^{(a)}, u^{(a)}), u^{(b)}) = (f^{(a)}, u^{(a)} + \mathcal{P} u^{(b)})$. -/
theorem mgnoProlong_norm_le {V_fine V_coarse : Type*}
    [NormedAddCommGroup V_fine] [NormedSpace ℝ V_fine]
    [NormedAddCommGroup V_coarse] [NormedSpace ℝ V_coarse]
    (P : V_coarse →L[ℝ] V_fine) (f_fine u_fine : V_fine) (u_coarse : V_coarse) :
    ‖(mgnoProlong P f_fine u_fine u_coarse).2‖ ≤ ‖u_fine‖ + ‖P‖ * ‖u_coarse‖ := by
  rw [mgnoProlong_snd]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (P.le_opNorm u_coarse))

/-- Every `J`-level multigrid V-cycle operator `H.vCycleEval : V → V` is globally Lipschitz and
linearly bounded (`‖H.vCycleEval g‖ ≤ C_V * ‖g‖`). -/
theorem multigridHierarchy_vCycle_bounded :
    ∀ {J : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (H : MultigridHierarchy V J),
      ∃ C_V : ℝ, 0 ≤ C_V ∧
        (∀ g₁ g₂ : V, ‖H.vCycleEval g₁ - H.vCycleEval g₂‖ ≤ C_V * ‖g₁ - g₂‖) ∧
        (∀ g : V, ‖H.vCycleEval g‖ ≤ C_V * ‖g‖)
  | 0, V, _, _, MultigridHierarchy.coarsest level => by
    obtain ⟨_, C_f, _, hCf, hrec, hzero⟩ := residualCorrection_bounded level.preA level.preB
    refine ⟨C_f, hCf, fun g₁ g₂ ↦ ?_, fun g ↦ ?_⟩
    · rw [MultigridHierarchy.vCycleEval_coarsest, MultigridHierarchy.vCycleEval_coarsest]
      simpa using hrec g₁ g₂ 0 0
    · rw [MultigridHierarchy.vCycleEval_coarsest]
      have h1 := hrec g 0 0 0
      rw [hzero] at h1
      simpa using h1
  | J + 1, V_fine, _, _,
      MultigridHierarchy.refine fine restrictA restrictR prolongP coarse => by
    obtain ⟨_, C_pre, _, hCpre, hpre, hpre0⟩ := residualCorrection_bounded fine.preA fine.preB
    obtain ⟨C_u_post, C_f_post, hCu_post, hCf_post, hpost, hpost0⟩ :=
      residualCorrection_bounded fine.postA fine.postB
    obtain ⟨C_coarse, hC_coarse, hcoarse_lip, hcoarse0⟩ := multigridHierarchy_vCycle_bounded coarse
    let C_f_coarse : ℝ := ‖restrictR‖ * (1 + ‖restrictA‖ * C_pre)
    let C_prolong : ℝ := C_pre + ‖prolongP‖ * (C_coarse * C_f_coarse)
    let C_V : ℝ := C_u_post * C_prolong + C_f_post
    have hlip : ∀ g₁ g₂ : V_fine,
        ‖(MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval g₁ -
          (MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval g₂‖ ≤
            C_V * ‖g₁ - g₂‖ := by
      intro g₁ g₂
      rw [MultigridHierarchy.vCycleEval_refine, MultigridHierarchy.vCycleEval_refine]
      set u_pre₁ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
        (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₁ 0
      set u_pre₂ := residualCorrection (fine.preA.map fun T ↦ (T : V_fine → V_fine))
        (fine.preB.map fun T ↦ (T : V_fine → V_fine)) g₂ 0
      have h_upre : ‖u_pre₁ - u_pre₂‖ ≤ C_pre * ‖g₁ - g₂‖ := by
        simpa [u_pre₁, u_pre₂] using hpre g₁ g₂ 0 0
      set f_c₁ := (mgnoRestrict restrictA restrictR g₁ u_pre₁).1
      set f_c₂ := (mgnoRestrict restrictA restrictR g₂ u_pre₂).1
      have h_fc_eq : f_c₁ - f_c₂ =
          (mgnoRestrict restrictA restrictR (g₁ - g₂) (u_pre₁ - u_pre₂)).1 := by
        simp only [f_c₁, f_c₂, mgnoRestrict_fst, map_sub]
        abel_nf
      have h_fc : ‖f_c₁ - f_c₂‖ ≤ C_f_coarse * ‖g₁ - g₂‖ := by
        rw [h_fc_eq]
        have hr := mgnoRestrict_norm_le restrictA restrictR (g₁ - g₂) (u_pre₁ - u_pre₂)
        have hmul : ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * ‖u_pre₁ - u_pre₂‖) ≤
            ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * (C_pre * ‖g₁ - g₂‖)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left h_upre (norm_nonneg restrictA)))
            (norm_nonneg restrictR)
        linarith [show ‖restrictR‖ * (‖g₁ - g₂‖ + ‖restrictA‖ * (C_pre * ‖g₁ - g₂‖)) =
          C_f_coarse * ‖g₁ - g₂‖ by dsimp [C_f_coarse]; ring]
      set u_c₁ := coarse.vCycleEval f_c₁
      set u_c₂ := coarse.vCycleEval f_c₂
      have h_uc : ‖u_c₁ - u_c₂‖ ≤ C_coarse * C_f_coarse * ‖g₁ - g₂‖ := by
        calc ‖u_c₁ - u_c₂‖ ≤ C_coarse * ‖f_c₁ - f_c₂‖ := hcoarse_lip f_c₁ f_c₂
          _ ≤ C_coarse * (C_f_coarse * ‖g₁ - g₂‖) :=
              mul_le_mul_of_nonneg_left h_fc hC_coarse
          _ = C_coarse * C_f_coarse * ‖g₁ - g₂‖ := by ring
      set u_p₁ := (mgnoProlong prolongP g₁ u_pre₁ u_c₁).2
      set u_p₂ := (mgnoProlong prolongP g₂ u_pre₂ u_c₂).2
      have h_up_eq : u_p₁ - u_p₂ =
          (mgnoProlong prolongP (g₁ - g₂) (u_pre₁ - u_pre₂) (u_c₁ - u_c₂)).2 := by
        simp only [u_p₁, u_p₂, mgnoProlong_snd, map_sub]
        abel
      have h_up : ‖u_p₁ - u_p₂‖ ≤ C_prolong * ‖g₁ - g₂‖ := by
        rw [h_up_eq]
        have hp := mgnoProlong_norm_le prolongP (g₁ - g₂) (u_pre₁ - u_pre₂) (u_c₁ - u_c₂)
        have hmul : ‖u_pre₁ - u_pre₂‖ + ‖prolongP‖ * ‖u_c₁ - u_c₂‖ ≤
            C_pre * ‖g₁ - g₂‖ + ‖prolongP‖ * (C_coarse * C_f_coarse * ‖g₁ - g₂‖) :=
          add_le_add h_upre (mul_le_mul_of_nonneg_left h_uc (norm_nonneg prolongP))
        linarith [show C_pre * ‖g₁ - g₂‖ + ‖prolongP‖ * (C_coarse * C_f_coarse * ‖g₁ - g₂‖) =
          C_prolong * ‖g₁ - g₂‖ by dsimp [C_prolong]; ring]
      have hfinal := hpost g₁ g₂ u_p₁ u_p₂
      have hmul2 : C_u_post * ‖u_p₁ - u_p₂‖ ≤ C_u_post * (C_prolong * ‖g₁ - g₂‖) :=
        mul_le_mul_of_nonneg_left h_up hCu_post
      change ‖residualCorrection (fine.postA.map fun T ↦ (T : V_fine → V_fine))
          (fine.postB.map fun T ↦ (T : V_fine → V_fine)) g₁ u_p₁ -
        residualCorrection (fine.postA.map fun T ↦ (T : V_fine → V_fine))
          (fine.postB.map fun T ↦ (T : V_fine → V_fine)) g₂ u_p₂‖ ≤ C_V * ‖g₁ - g₂‖
      linarith [show C_u_post * (C_prolong * ‖g₁ - g₂‖) + C_f_post * ‖g₁ - g₂‖ =
        C_V * ‖g₁ - g₂‖ by dsimp [C_V]; ring]
    refine ⟨C_V, by positivity, hlip, fun g ↦ ?_⟩
    have h0 : (MultigridHierarchy.refine fine restrictA restrictR prolongP coarse).vCycleEval 0 =
        0 := by
      rw [MultigridHierarchy.vCycleEval_refine]
      have h_fc0 : (mgnoRestrict restrictA restrictR (0 : V_fine) 0).1 = 0 := by
        simp [mgnoRestrict_fst]
      have h_uc0 : coarse.vCycleEval 0 = 0 := by
        have h_le := hcoarse0 0
        rw [norm_zero, mul_zero] at h_le
        exact norm_le_zero_iff.mp h_le
      have h_up0 : (mgnoProlong prolongP (0 : V_fine) 0 0).2 = 0 := by
        simp [mgnoProlong_snd]
      simp only [hpre0, h_fc0, h_uc0, h_up0, hpost0]
    have h1 := hlip g 0
    simpa [h0] using h1

/-- **Proposition 1 (Boundedness and Lipschitz Continuity of Deep / Multigrid Neural Operators)**:
if the activation $\sigma : U \to U$ is $L_\sigma$-Lipschitz and the bias maps $b^l$ are Lipschitz
(e.g., via `affineBias`), then $\mathcal{G}_\theta$ is globally Lipschitz and bounded
(`‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`). -/
theorem deepNeuralOperator_lipschitz {F U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L n : ℕ} (G : DeepNeuralOperator F U L n)
    {L_act L_b0 : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0)
    (hact : ∀ x y : U, ‖G.activation x - G.activation y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : F, ‖G.firstBias f₁ - G.firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hbl : ∀ l : Fin L, ∃ L_bl : ℝ, 0 ≤ L_bl ∧
      ∀ g₁ g₂ : Fin n → U, ‖G.hiddenBias l g₁ - G.hiddenBias l g₂‖ ≤ L_bl * ‖g₁ - g₂‖) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ f₁ f₂ : F, ‖G.eval f₁ - G.eval f₂‖ ≤ C_G * ‖f₁ - f₂‖ := by
  have hchan : ∀ v₁ v₂ : Fin n → U, ‖G.channelAct v₁ - G.channelAct v₂‖ ≤ L_act * ‖v₁ - v₂‖ := by
    intro v₁ v₂
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hLact (norm_nonneg _))]
    intro i
    exact (hact (v₁ i) (v₂ i)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (v₁ - v₂) i) hLact)
  have hstate : ∀ (k : ℕ) (hk : k ≤ L),
      ∃ C_k : ℝ, 0 ≤ C_k ∧
        ∀ f₁ f₂ : F, ‖G.hiddenState f₁ k hk - G.hiddenState f₂ k hk‖ ≤ C_k * ‖f₁ - f₂‖ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L_act * (‖G.firstLinear‖ + L_b0), by positivity, fun f₁ f₂ ↦ ?_⟩
      simp only [DeepNeuralOperator.hiddenState_zero]
      have hlin : ‖(G.firstLinear f₁ + G.firstBias f₁) - (G.firstLinear f₂ + G.firstBias f₂)‖ ≤
          (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by
        have heq : (G.firstLinear f₁ + G.firstBias f₁) - (G.firstLinear f₂ + G.firstBias f₂) =
            G.firstLinear (f₁ - f₂) + (G.firstBias f₁ - G.firstBias f₂) := by
          rw [map_sub]; abel
        rw [heq]
        calc ‖G.firstLinear (f₁ - f₂) + (G.firstBias f₁ - G.firstBias f₂)‖
            ≤ ‖G.firstLinear (f₁ - f₂)‖ + ‖G.firstBias f₁ - G.firstBias f₂‖ := norm_add_le _ _
          _ ≤ ‖G.firstLinear‖ * ‖f₁ - f₂‖ + L_b0 * ‖f₁ - f₂‖ :=
              add_le_add (G.firstLinear.le_opNorm _) (hb0 f₁ f₂)
          _ = (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by ring
      calc ‖G.channelAct (G.firstLinear f₁ + G.firstBias f₁) -
              G.channelAct (G.firstLinear f₂ + G.firstBias f₂)‖
          ≤ L_act * ‖(G.firstLinear f₁ + G.firstBias f₁) -
              (G.firstLinear f₂ + G.firstBias f₂)‖ := hchan _ _
        _ ≤ L_act * ((‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖) :=
            mul_le_mul_of_nonneg_left hlin hLact
        _ = L_act * (‖G.firstLinear‖ + L_b0) * ‖f₁ - f₂‖ := by ring
    | succ k ih =>
      intro hk
      obtain ⟨C_k, hCk, hprev⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin L := ⟨k, Nat.lt_of_succ_le hk⟩
      obtain ⟨L_bl, hLbl, hb_idx⟩ := hbl idx
      refine ⟨L_act * (‖G.hiddenLinear idx‖ + L_bl) * C_k, by positivity, fun f₁ f₂ ↦ ?_⟩
      simp only [DeepNeuralOperator.hiddenState_succ]
      set p₁ := G.hiddenState f₁ k (Nat.le_of_succ_le hk)
      set p₂ := G.hiddenState f₂ k (Nat.le_of_succ_le hk)
      have hlin : ‖(G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
            (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖ ≤
          (‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖ := by
        have heq : (G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂) =
            G.hiddenLinear idx (p₁ - p₂) + (G.hiddenBias idx p₁ - G.hiddenBias idx p₂) := by
          rw [map_sub]; abel
        rw [heq]
        calc ‖G.hiddenLinear idx (p₁ - p₂) + (G.hiddenBias idx p₁ - G.hiddenBias idx p₂)‖
            ≤ ‖G.hiddenLinear idx (p₁ - p₂)‖ + ‖G.hiddenBias idx p₁ - G.hiddenBias idx p₂‖ :=
              norm_add_le _ _
          _ ≤ ‖G.hiddenLinear idx‖ * ‖p₁ - p₂‖ + L_bl * ‖p₁ - p₂‖ :=
              add_le_add ((G.hiddenLinear idx).le_opNorm _) (hb_idx p₁ p₂)
          _ = (‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖ := by ring
      calc ‖G.channelAct (G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              G.channelAct (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖
          ≤ L_act * ‖(G.hiddenLinear idx p₁ + G.hiddenBias idx p₁) -
              (G.hiddenLinear idx p₂ + G.hiddenBias idx p₂)‖ := hchan _ _
        _ ≤ L_act * ((‖G.hiddenLinear idx‖ + L_bl) * ‖p₁ - p₂‖) :=
            mul_le_mul_of_nonneg_left hlin hLact
        _ ≤ L_act * ((‖G.hiddenLinear idx‖ + L_bl) * (C_k * ‖f₁ - f₂‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hprev f₁ f₂) (by positivity)) hLact
        _ = L_act * (‖G.hiddenLinear idx‖ + L_bl) * C_k * ‖f₁ - f₂‖ := by ring
  obtain ⟨C_L, hCL, hL⟩ := hstate L le_rfl
  refine ⟨‖G.readout‖ * C_L, by positivity, fun f₁ f₂ ↦ ?_⟩
  simp only [DeepNeuralOperator.eval_def, ← map_sub]
  calc ‖G.readout (G.hiddenState f₁ L le_rfl - G.hiddenState f₂ L le_rfl)‖
      ≤ ‖G.readout‖ * ‖G.hiddenState f₁ L le_rfl - G.hiddenState f₂ L le_rfl‖ :=
        G.readout.le_opNorm _
    _ ≤ ‖G.readout‖ * (C_L * ‖f₁ - f₂‖) :=
        mul_le_mul_of_nonneg_left (hL f₁ f₂) (norm_nonneg G.readout)
    _ = ‖G.readout‖ * C_L * ‖f₁ - f₂‖ := by ring

/-- **Proposition 1 (Boundedness Corollary)**: any Lipschitz `DeepNeuralOperator` satisfies the
affine operator growth bound `‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`. -/
theorem mgno_bounded {F U : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {L n : ℕ} (G : DeepNeuralOperator F U L n)
    {L_act L_b0 : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0)
    (hact : ∀ x y : U, ‖G.activation x - G.activation y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : F, ‖G.firstBias f₁ - G.firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hbl : ∀ l : Fin L, ∃ L_bl : ℝ, 0 ≤ L_bl ∧
      ∀ g₁ g₂ : Fin n → U, ‖G.hiddenBias l g₁ - G.hiddenBias l g₂‖ ≤ L_bl * ‖g₁ - g₂‖) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧ ∀ f : F, ‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖ := by
  obtain ⟨C_G, hCG, hlip⟩ := deepNeuralOperator_lipschitz G hLact hLb0 hact hb0 hbl
  refine ⟨C_G, hCG, fun f ↦ ?_⟩
  have h1 : ‖G.eval f‖ ≤ ‖G.eval 0‖ + ‖G.eval f - G.eval 0‖ := norm_le_insert' _ _
  have h2 : ‖G.eval f - G.eval 0‖ ≤ C_G * ‖f‖ := by simpa using hlip f 0
  linarith

/-- Bundle a `J`-level multigrid V-cycle hierarchy `H : MultigridHierarchy V J` as a continuous
`ℝ`-linear operator `V →L[ℝ] V`. -/
noncomputable def MultigridHierarchy.toContinuousLinearMap {J : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (H : MultigridHierarchy V J) : V →L[ℝ] V :=
  let lin : V →ₗ[ℝ] V :=
    { toFun := H.vCycleEval
      map_add' := H.vCycleEval_add
      map_smul' := H.vCycleEval_smul }
  let C_V := Classical.choose (multigridHierarchy_vCycle_bounded H)
  lin.mkContinuous C_V (Classical.choose_spec (multigridHierarchy_vCycle_bounded H)).2.2

/-- Multi-channel multigrid V-cycle linear operator `(Fin n → V) →L[ℝ] (Fin n → V)` formed by
channelwise V-cycle hierarchies `H i j : MultigridHierarchy V J`. -/
noncomputable def channelVCycleCLM {J n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : Fin n → Fin n → MultigridHierarchy V J) :
    (Fin n → V) →L[ℝ] (Fin n → V) :=
  let lin : (Fin n → V) →ₗ[ℝ] (Fin n → V) :=
    { toFun := fun g i ↦ ∑ j : Fin n, (H i j).toContinuousLinearMap (g j)
      map_add' := fun g₁ g₂ ↦ by
        ext i; simp [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g ↦ by
        ext i; simp [Pi.smul_apply, map_smul, Finset.smul_sum] }
  let C_tot : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖
  lin.mkContinuous C_tot fun g ↦ by
    have hC0 : 0 ≤ C_tot :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC0 (norm_nonneg g))]
    intro i
    change ‖∑ j : Fin n, (H i j).toContinuousLinearMap (g j)‖ ≤ C_tot * ‖g‖
    have hrow : ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ ≤ C_tot :=
      Finset.single_le_sum (f := fun r ↦ ∑ j : Fin n, ‖(H r j).toContinuousLinearMap‖)
        (fun r _ ↦ Finset.sum_nonneg fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
    calc ‖∑ j : Fin n, (H i j).toContinuousLinearMap (g j)‖
        ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap (g j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ * ‖g j‖ :=
          Finset.sum_le_sum fun j _ ↦ (H i j).toContinuousLinearMap.le_opNorm (g j)
      _ ≤ ∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖ * ‖g‖ :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm g j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖(H i j).toContinuousLinearMap‖) * ‖g‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ C_tot * ‖g‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg g)

/-- Construct an `(L + 1)`-layer Multigrid Neural Operator (`DeepNeuralOperator V V L n`) from
first-layer and hidden-layer V-cycle hierarchies, affine bias parameters `(α, β)`, activation
`σ`, and readout `Q`. -/
noncomputable def mkMultigridNeuralOperator {J L n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (liftLinear : V →L[ℝ] (Fin n → V))
    (vcycles : Fin L → Fin n → Fin n → MultigridHierarchy V J)
    (firstBias : V → (Fin n → V))
    (alpha : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (beta : Fin L → (Fin n → V))
    (act : V → V)
    (readout : (Fin n → V) →L[ℝ] V) : DeepNeuralOperator V V L n where
  firstLinear := liftLinear
  hiddenLinear l := channelVCycleCLM (vcycles l)
  firstBias := firstBias
  hiddenBias l := affineBias (alpha l) (beta l)
  activation := act
  readout := readout

/-- **Proposition 1 (Direct MgNO V-Cycle Specialization)**: a Multigrid Neural Operator assembled
from V-cycle hierarchies `vcycles`, `affineBias` layers, and a Lipschitz activation `act` is
globally Lipschitz and bounded (`‖G.eval f‖ ≤ C_G * ‖f‖ + ‖G.eval 0‖`). -/
theorem mgno_vCycle_bounded {J L n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (liftLinear : V →L[ℝ] (Fin n → V))
    (vcycles : Fin L → Fin n → Fin n → MultigridHierarchy V J)
    (firstBias : V → (Fin n → V))
    (alpha : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (beta : Fin L → (Fin n → V))
    (act : V → V)
    (readout : (Fin n → V) →L[ℝ] V)
    {L_act L_b0 M_α : ℝ} (hLact : 0 ≤ L_act) (hLb0 : 0 ≤ L_b0) (hM0 : 0 ≤ M_α)
    (hact : ∀ x y : V, ‖act x - act y‖ ≤ L_act * ‖x - y‖)
    (hb0 : ∀ f₁ f₂ : V, ‖firstBias f₁ - firstBias f₂‖ ≤ L_b0 * ‖f₁ - f₂‖)
    (hα : ∀ l i j, |alpha l i j| ≤ M_α) :
    ∃ C_G : ℝ, 0 ≤ C_G ∧
      ∀ f : V,
        ‖(mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout).eval
            f‖ ≤
          C_G * ‖f‖ +
            ‖(mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout).eval
              0‖ := by
  refine mgno_bounded
    (mkMultigridNeuralOperator liftLinear vcycles firstBias alpha beta act readout)
    hLact hLb0 hact hb0 fun l ↦ ?_
  refine ⟨(n : ℝ) * M_α, by positivity, fun g₁ g₂ ↦ ?_⟩
  exact norm_affineBias_sub_le (alpha l) (beta l) (hα l) g₁ g₂

/-- Concrete 2-level 2D periodic grid V-cycle hierarchy (`Fin 4 × Fin 4 → ℝ` refined to
`Fin 2 × Fin 2 → ℝ`) built from `conv2DGridCLM`, `stridedRestrict2DCLM`, and
`transposedProlong2DCLM`, witnessing non-vacuity of `MultigridHierarchy`. -/
noncomputable def concreteGridVcycleHierarchy
    (K_fine B_fine R_grid P_grid : Fin 4 × Fin 4 → ℝ)
    (K_coarse B_coarse : Fin 2 × Fin 2 → ℝ) :
    MultigridHierarchy (Fin 4 × Fin 4 → ℝ) 1 :=
  MultigridHierarchy.refine
    { preA := [conv2DGridCLM K_fine]
      preB := [conv2DGridCLM B_fine]
      postA := [conv2DGridCLM K_fine]
      postB := [conv2DGridCLM B_fine] }
    (conv2DGridCLM K_fine)
    (stridedRestrict2DCLM (h := 2) (w := 2) R_grid)
    (transposedProlong2DCLM (h := 2) (w := 2) P_grid)
    (MultigridHierarchy.coarsest
      { preA := [conv2DGridCLM K_coarse]
        preB := [conv2DGridCLM B_coarse]
        postA := []
        postB := [] })

end MgNOBoundedness

/-! ### 2. Universal Approximation on Compact Sets of $H^s_{\mathrm{per}}([0, 1]^2)$ (Lemma 1) -/

section UniversalApproximation

lemma mem_symm2D_iff (S : Finset (Fin 2 → ℤ)) (k : Fin 2 → ℤ) :
    -k ∈ S ∪ S.image Neg.neg ↔ k ∈ S ∪ S.image Neg.neg := by
  simp only [Finset.mem_union, Finset.mem_image]
  refine ⟨fun h ↦ h.elim (fun hk ↦ .inr ⟨-k, hk, neg_neg k⟩)
      (fun ⟨_, hj, hjk⟩ ↦ .inl (neg_inj.1 hjk ▸ hj)),
    fun h ↦ h.elim (fun hk ↦ .inr ⟨k, hk, rfl⟩) ?_⟩
  rintro ⟨j, hj, hjk⟩; rw [← hjk, neg_neg]; exact .inl hj

private lemma euclid_norm_le_sum_abs {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) :
    ‖y‖ ≤ ∑ q : ι, |y.ofLp q| := by
  have hsq : ‖y‖ ^ 2 ≤ (∑ q : ι, |y.ofLp q|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.sum_sq_le_sq_sum_of_nonneg (fun q _ ↦ abs_nonneg (y.ofLp q))
  nlinarith [norm_nonneg y, Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) ↦ abs_nonneg (y.ofLp q)]

private lemma euclid_abs_ofLp_le_norm {ι : Type*} [Fintype ι] (y : EuclideanSpace ℝ ι) (q : ι) :
    |y.ofLp q| ≤ ‖y‖ := by
  have hsq : |y.ofLp q| ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun p : ι ↦ ‖y.ofLp p‖ ^ 2)
      (fun p _ ↦ sq_nonneg _) (Finset.mem_univ q)
    simpa [Real.norm_eq_abs] using hle
  nlinarith [abs_nonneg (y.ofLp q), norm_nonneg y]

/-- Finite-band Fourier encoder mapping $u \in H^s_{\mathrm{per}}([0, 1]^2)$ to its real cosine
and sine Fourier coefficients on the symmetric wavevector closure $T = S \cup (-S)$. -/
noncomputable def periodicFourierEncode (s : ℕ) (S : Finset (Fin 2 → ℤ)) :
    PeriodicSobolev 2 1 s →L[ℝ]
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ S ∪ S.image Neg.neg} × Bool) :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T := S ∪ S.image Neg.neg
  let lin : PeriodicSobolev 2 1 s →ₗ[ℝ]
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool) :=
    { toFun := fun u ↦ WithLp.toLp 2 fun q : {k : Fin 2 → ℤ // k ∈ T} × Bool ↦
        if q.2 then PeriodicSobolev.sinCoeffCLM q.1.1 u
        else PeriodicSobolev.cosCoeffCLM q.1.1 u
      map_add' := fun u v ↦ by
        ext q
        simp only [WithLp.ofLp_add, Pi.add_apply]
        by_cases hq : q.2
        · simp only [hq, ↓reduceIte, map_add]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_add]
      map_smul' := fun c u ↦ by
        ext q
        simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases hq : q.2
        · simp only [hq, ↓reduceIte, map_smul]
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_smul] }
  let C_enc : ℝ := ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool,
    if q.2 then ‖(PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
    else ‖(PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
  lin.mkContinuous C_enc fun u ↦ by
    refine (euclid_norm_le_sum_abs (lin u)).trans ?_
    have hsum : ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool, |(lin u).ofLp q| ≤
        ∑ q : {k : Fin 2 → ℤ // k ∈ T} × Bool,
          (if q.2 then ‖(PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖
           else ‖(PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1)‖) * ‖u‖ := by
      refine Finset.sum_le_sum fun q _ ↦ ?_
      by_cases hq : q.2
      · simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hq, ↓reduceIte]
        simpa [Real.norm_eq_abs] using
          (PeriodicSobolev.sinCoeffCLM (d := 2) (L := 1) (m := s) q.1.1).le_opNorm u
      · simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, hq, Bool.false_eq_true,
          ↓reduceIte]
        simpa [Real.norm_eq_abs] using
          (PeriodicSobolev.cosCoeffCLM (d := 2) (L := 1) (m := s) q.1.1).le_opNorm u
    simpa [C_enc, Finset.sum_mul] using hsum

/-- Finite-band Fourier decoder synthesizing a trigonometric polynomial in
$H^r_{\mathrm{per}}([0, 1]^2)$ from cosine/sine coefficients on $T = S \cup (-S)$ via even/odd
symmetrization. -/
noncomputable def periodicFourierDecode (r : ℕ) (S : Finset (Fin 2 → ℤ)) :
    EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ S ∪ S.image Neg.neg} × Bool) →L[ℝ]
      PeriodicSobolev 2 1 r :=
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T := S ∪ S.image Neg.neg
  let cOf (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) (k : Fin 2 → ℤ) : ℝ :=
    if hk : k ∈ T then
      (y.ofLp (⟨k, hk⟩, false) + y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, false)) / 2
    else 0
  let sOf (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) (k : Fin 2 → ℤ) : ℝ :=
    if hk : k ∈ T then
      (y.ofLp (⟨k, hk⟩, true) - y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, true)) / 2
    else 0
  let toSob (y : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool)) : PeriodicSobolev 2 1 r :=
    PeriodicSobolev.ofRealFourierCoeffs (cOf y) (sOf y)
      (fun k ↦ by
        by_cases hk : k ∈ T
        · have hnk : -k ∈ T := (mem_symm2D_iff S k).2 hk
          simp only [cOf, hk, hnk, ↓reduceDIte, neg_neg]
          ring
        · have hnk : -k ∉ T := mt (mem_symm2D_iff S k).1 hk
          simp [cOf, hk, hnk])
      (fun k ↦ by
        by_cases hk : k ∈ T
        · have hnk : -k ∈ T := (mem_symm2D_iff S k).2 hk
          simp only [sOf, hk, hnk, ↓reduceDIte, neg_neg]
          ring
        · have hnk : -k ∉ T := mt (mem_symm2D_iff S k).1 hk
          simp [sOf, hk, hnk])
      (summable_of_ne_finset_zero (s := T) fun k hk ↦ by simp [cOf, sOf, hk])
  let lin : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T} × Bool) →ₗ[ℝ] PeriodicSobolev 2 1 r :=
    { toFun := toSob
      map_add' := fun y₁ y₂ ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
        · rw [PeriodicSobolev.val_add, torusCosCoeff_add_periodic zero_lt_one]
          simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, cOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply]; ring
          · simp [hk]
        · rw [PeriodicSobolev.val_add, torusSinCoeff_add_periodic zero_lt_one]
          simp only [toSob, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, sOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply]; ring
          · simp [hk]
      map_smul' := fun a y ↦ by
        apply PeriodicSobolev.ext
        refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
        · rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic zero_lt_one, RingHom.id_apply]
          simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs, cOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
          · simp [hk]
        · rw [PeriodicSobolev.val_smul, torusSinCoeff_smul_periodic zero_lt_one, RingHom.id_apply]
          simp only [toSob, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, sOf]
          by_cases hk : k ∈ T
          · simp only [hk, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]; ring
          · simp [hk] }
  let W_max : ℝ := ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r
  lin.mkContinuous (Real.sqrt (2 * W_max)) fun y ↦ by
    have hsq : ‖toSob y‖ ^ 2 ≤ 2 * W_max * ‖y‖ ^ 2 := by
      rw [PeriodicSobolev.norm_sq_eq_tsum (d := 2) (L := 1) (m := r)]
      rw [tsum_eq_sum (s := T) fun k hk ↦ by
        simp [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, cOf, sOf, hk]]
      calc (1 : ℝ) ^ 2 * ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r *
              (torusCosCoeff (toSob y).val k ^ 2 + torusSinCoeff (toSob y).val k ^ 2)
          ≤ (1 : ℝ) ^ 2 * ∑ k ∈ T, (1 + periodicFreqSq 1 k) ^ r * (2 * ‖y‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (sq_nonneg _)
            simp only [toSob, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
              PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, cOf, sOf, hk, ↓reduceDIte]
            set c₁ : ℝ := y.ofLp (⟨k, hk⟩, false)
            set c₂ : ℝ := y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, false)
            set s₁ : ℝ := y.ofLp (⟨k, hk⟩, true)
            set s₂ : ℝ := y.ofLp (⟨-k, (mem_symm2D_iff S k).2 hk⟩, true)
            have hc1 : |c₁| ≤ ‖y‖ := euclid_abs_ofLp_le_norm y _
            have hc2 : |c₂| ≤ ‖y‖ := euclid_abs_ofLp_le_norm y _
            have hs1 : |s₁| ≤ ‖y‖ := euclid_abs_ofLp_le_norm y _
            have hs2 : |s₂| ≤ ‖y‖ := euclid_abs_ofLp_le_norm y _
            have hc_sq : ((c₁ + c₂) / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
              nlinarith [sq_abs c₁, sq_abs c₂, abs_nonneg c₁, abs_nonneg c₂,
                norm_nonneg y, sq_nonneg (c₁ - c₂)]
            have hs_sq : ((s₁ - s₂) / 2) ^ 2 ≤ ‖y‖ ^ 2 := by
              nlinarith [sq_abs s₁, sq_abs s₂, abs_nonneg s₁, abs_nonneg s₂,
                norm_nonneg y, sq_nonneg (s₁ + s₂)]
            have hw_nonneg : 0 ≤ (1 + periodicFreqSq 1 k) ^ r :=
              (one_add_periodicFreqSq_pow_pos 1 r k).le
            nlinarith
        _ = 2 * W_max * ‖y‖ ^ 2 := by
            rw [← Finset.sum_mul]
            dsimp [W_max]
            ring
    have hW_nonneg : 0 ≤ W_max := Finset.sum_nonneg fun k _ ↦
      (one_add_periodicFreqSq_pow_pos 1 r k).le
    have hW0 : 0 ≤ 2 * W_max := by linarith
    have hrhs_sq : (Real.sqrt (2 * W_max) * ‖y‖) ^ 2 = 2 * W_max * ‖y‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hW0]
    change ‖toSob y‖ ≤ Real.sqrt (2 * W_max) * ‖y‖
    by_contra! hlt
    have hha : 0 ≤ Real.sqrt (2 * W_max) * ‖y‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y)
    have hsq_lt : (Real.sqrt (2 * W_max) * ‖y‖) ^ 2 < ‖toSob y‖ ^ 2 :=
      pow_lt_pow_left₀ hlt hha two_ne_zero
    linarith

/-- Composition `periodicFourierDecode m S (periodicFourierEncode m S u)` equals `freqTrunc S u`. -/
theorem periodicFourierDecode_encode_eq_freqTrunc (m : ℕ) (S : Finset (Fin 2 → ℤ))
    (u : PeriodicSobolev 2 1 m) :
    periodicFourierDecode m S (periodicFourierEncode m S u) = PeriodicSobolev.freqTrunc S u := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic zero_lt_one (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [periodicFourierDecode, periodicFourierEncode, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Bool.false_eq_true, ↓reduceIte,
      PeriodicSobolev.cosCoeffCLM_apply, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusCosCoeff_freqTrunc]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp only [hk, ↓reduceDIte, ↓reduceIte, torusCosCoeff_neg]
      ring
    · simp [hk]
  · simp only [periodicFourierDecode, periodicFourierEncode, LinearMap.mkContinuous_apply,
      LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
      PeriodicSobolev.sinCoeffCLM_apply, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_freqTrunc]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp only [hk, ↓reduceDIte, ↓reduceIte, torusSinCoeff_neg]
      ring
    · simp [hk]

/-- Finite-band Fourier neural operator mapping $H^s_{\mathrm{per}}([0, 1]^2) \to
H^r_{\mathrm{per}}([0, 1]^2)$ via a finite-mode Fourier encoder, a sigmoid `NeuralNetwork.ANN`
on the spectral coefficients, and a finite-mode Fourier decoder. -/
structure PeriodicSobolevNeuralOperator (s r : ℕ) where
  /-- Input spectral wavevector set $S_{\mathrm{in}} \subset \mathbb{Z}^2$. -/
  inModes : Finset (Fin 2 → ℤ)
  /-- Output spectral wavevector set $S_{\mathrm{out}} \subset \mathbb{Z}^2$. -/
  outModes : Finset (Fin 2 → ℤ)
  /-- Finite-dimensional feedforward neural network acting on spectral coefficients. -/
  net : NeuralNetwork.ANN
  /-- Input dimension compatibility with encoded spectral coefficients. -/
  inDim_eq : net.inDim =
    Fintype.card ({k : Fin 2 → ℤ // k ∈ inModes ∪ inModes.image Neg.neg} × Bool)
  /-- Output dimension compatibility with decoded spectral coefficients. -/
  outDim_eq : net.outDim =
    Fintype.card ({k : Fin 2 → ℤ // k ∈ outModes ∪ outModes.image Neg.neg} × Bool)

namespace PeriodicSobolevNeuralOperator

/-- Forward evaluation of a `PeriodicSobolevNeuralOperator` from $H^s_{\mathrm{per}}([0, 1]^2)$
to $H^r_{\mathrm{per}}([0, 1]^2)$. -/
noncomputable def eval {s r : ℕ} (O : PeriodicSobolevNeuralOperator s r)
    (u : PeriodicSobolev 2 1 s) : PeriodicSobolev 2 1 r :=
  let eIn := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.inModes ∪ O.inModes.image Neg.neg} × Bool)
  let eOut :=
    Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool)
  let x : Fin O.net.inDim → ℝ := fun idx ↦
    (periodicFourierEncode s O.inModes u).ofLp (eIn.symm (idx.cast O.inDim_eq))
  let yVec : Fin O.net.outDim → ℝ := O.net.realizeAt Real.sigmoid rfl rfl x
  let y : EuclideanSpace ℝ
      ({k : Fin 2 → ℤ // k ∈ O.outModes ∪ O.outModes.image Neg.neg} × Bool) :=
    WithLp.toLp 2 fun q ↦ yVec ((eOut q).cast O.outDim_eq.symm)
  periodicFourierDecode r O.outModes y

end PeriodicSobolevNeuralOperator

private lemma norm_freqTrunc_sub_le (m : ℕ) (S : Finset (Fin 2 → ℤ))
    (v₁ v₂ : PeriodicSobolev 2 1 m) :
    ‖PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂‖ ≤ ‖v₁ - v₂‖ := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hsq : ‖PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂‖ ^ 2 ≤
      ‖v₁ - v₂‖ ^ 2 := by
    refine hasSum_le (fun k ↦ ?_) (PeriodicSobolev.hasSum_norm_sq _)
      (PeriodicSobolev.hasSum_norm_sq _)
    rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic zero_lt_one,
      torusSinCoeff_sub_periodic zero_lt_one, PeriodicSobolev.torusCosCoeff_freqTrunc,
      PeriodicSobolev.torusCosCoeff_freqTrunc, PeriodicSobolev.torusSinCoeff_freqTrunc,
      PeriodicSobolev.torusSinCoeff_freqTrunc]
    rw [PeriodicSobolev.val_sub, torusCosCoeff_sub_periodic zero_lt_one,
      torusSinCoeff_sub_periodic zero_lt_one]
    by_cases hk : k ∈ S ∪ S.image Neg.neg
    · simp [hk]
    · simp only [hk, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (one_add_periodicFreqSq_pow_pos 1 m k).le)
        (by positivity)
  nlinarith [norm_nonneg (PeriodicSobolev.freqTrunc S v₁ - PeriodicSobolev.freqTrunc S v₂),
    norm_nonneg (v₁ - v₂)]

private lemma exists_uniform_freqTrunc_on_compact {m : ℕ}
    {K : Set (PeriodicSobolev 2 1 m)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset (Fin 2 → ℤ), ∀ v ∈ K, ‖PeriodicSobolev.freqTrunc S v - v‖ < δ := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  · have hcov : K ⊆ ⋃ v ∈ K, Metric.ball v (δ / 3) := fun v hv ↦
      Set.mem_biUnion hv (Metric.mem_ball_self (by positivity))
    obtain ⟨F_set, _, hF_fin, hsub⟩ := hK.elim_finite_subcover_image
      (fun v _ ↦ Metric.isOpen_ball) hcov
    let F : Finset (PeriodicSobolev 2 1 m) := hF_fin.toFinset
    have hS_each : ∀ v ∈ F, ∃ Sv : Finset (Fin 2 → ℤ),
        ∀ S, Sv ⊆ S → ‖PeriodicSobolev.freqTrunc S v - v‖ < δ / 3 := by
      intro v _
      have ht :=
        Metric.tendsto_atTop.1 (PeriodicSobolev.tendsto_freqTrunc v) (δ / 3) (by positivity)
      simpa [dist_eq_norm] using ht
    choose Sv hSv using hS_each
    let S_all : Finset (Fin 2 → ℤ) := F.biUnion fun v ↦ if hv : v ∈ F then Sv v hv else ∅
    refine ⟨S_all, fun v hv ↦ ?_⟩
    obtain ⟨w, hwF_set, hvw⟩ := Set.mem_iUnion₂.1 (hsub hv)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hwF_set
    rw [Metric.mem_ball, dist_eq_norm] at hvw
    have hSv_sub : Sv w hwF ⊆ S_all := by
      intro k hk
      refine Finset.mem_biUnion.2 ⟨w, hwF, ?_⟩
      simpa [hwF] using hk
    have hw_trunc := hSv w hwF S_all hSv_sub
    have hlip := norm_freqTrunc_sub_le m S_all v w
    have htri : ‖PeriodicSobolev.freqTrunc S_all v - v‖ ≤
        ‖PeriodicSobolev.freqTrunc S_all v - PeriodicSobolev.freqTrunc S_all w‖ +
          ‖PeriodicSobolev.freqTrunc S_all w - w‖ + ‖w - v‖ := by
      have heq : PeriodicSobolev.freqTrunc S_all v - v =
          (PeriodicSobolev.freqTrunc S_all v - PeriodicSobolev.freqTrunc S_all w) +
            (PeriodicSobolev.freqTrunc S_all w - w) + (w - v) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_sub_rev w v] at htri
    linarith

private lemma exists_tube_radius_on_compact {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {C : Set X} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ C, ∀ v : X, dist v u < δ → dist (f v) (f u) < ε := by
  classical
  have hpoint : ∀ u ∈ C, ∃ r > 0, ∀ w : X, dist w u < 2 * r → dist (f w) (f u) < ε / 2 := by
    intro u _
    obtain ⟨δu, hδu, hcont⟩ := Metric.continuous_iff.1 hf u (ε / 2) (by positivity)
    refine ⟨δu / 2, by positivity, fun w hw ↦ hcont w (by linarith)⟩
  choose r hr_pos hr_bound using hpoint
  have hcov : C ⊆ ⋃ u ∈ C, Metric.ball u (if hu : u ∈ C then r u hu else 1) := by
    intro u hu
    refine Set.mem_biUnion hu ?_
    simp only [hu, ↓reduceDIte]
    exact Metric.mem_ball_self (hr_pos u hu)
  obtain ⟨F_set, hF_sub, hF_fin, hsub⟩ := hC.elim_finite_subcover_image
    (fun u _ ↦ Metric.isOpen_ball) hcov
  let F : Finset X := hF_fin.toFinset
  by_cases hF_empty : F = ∅
  · refine ⟨1, zero_lt_one, fun u hu _ _ ↦ ?_⟩
    obtain ⟨w, hw_set, _⟩ := Set.mem_iUnion₂.1 (hsub hu)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hw_set
    simp [hF_empty] at hwF
  · have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.2 hF_empty
    let δ : ℝ := F.inf' hF_ne fun u ↦
      if hu : u ∈ F then r u (hF_sub (hF_fin.mem_toFinset.1 hu)) else 1
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro u hu
      simp only [hu, ↓reduceDIte]
      exact hr_pos u (hF_sub (hF_fin.mem_toFinset.1 hu))
    refine ⟨δ, hδ, fun u hu v hvu ↦ ?_⟩
    obtain ⟨w, hw_set, huw⟩ := Set.mem_iUnion₂.1 (hsub hu)
    have hwF : w ∈ F := hF_fin.mem_toFinset.2 hw_set
    have hwC : w ∈ C := hF_sub (hF_fin.mem_toFinset.1 hwF)
    simp only [Metric.mem_ball, hwC, ↓reduceDIte] at huw
    have hδ_le : δ ≤ r w hwC := by
      have hle := Finset.inf'_le (f := fun z ↦
        if hz : z ∈ F then r z (hF_sub (hF_fin.mem_toFinset.1 hz)) else 1) hwF
      simpa [hwF] using hle
    have hvw : dist v w < 2 * r w hwC := by
      calc dist v w ≤ dist v u + dist u w := dist_triangle v u w
        _ < δ + r w hwC := add_lt_add hvu huw
        _ ≤ r w hwC + r w hwC := add_le_add_left hδ_le (r w hwC)
        _ = 2 * r w hwC := by ring
    calc dist (f v) (f u) ≤ dist (f v) (f w) + dist (f w) (f u) := dist_triangle _ _ _
      _ = dist (f v) (f w) + dist (f u) (f w) := by rw [dist_comm (f w) (f u)]
      _ < ε / 2 + ε / 2 :=
          add_lt_add (hr_bound w hwC v hvw) (hr_bound w hwC u (by linarith))
      _ = ε := add_halves ε

private lemma exists_multiOutput_sigmoid_ann {d_in d_out : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d_in))} (hK : IsCompact K)
    {g : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out)}
    (hg : ContinuousOn g K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (net : NeuralNetwork.ANN) (hin : net.inDim = d_in) (hout : net.outDim = d_out),
      ∀ x ∈ K, ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout x.ofLp) - g x‖ ≤ δ := by
  let δ_coord : ℝ := δ / Real.sqrt ((d_out : ℝ) + 1)
  have hδ_coord : 0 < δ_coord := by positivity
  have heach : ∀ i : Fin d_out,
      ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d_in) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x ∈ K,
          |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar
            Real.sigmoid rfl rfl x - (g x).ofLp i| < δ_coord := by
    intro i
    have hgi : ContinuousOn (fun x ↦ (g x).ofLp i) K :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hg
    exact NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK hgi hδ_coord
  choose N W₁ b₁ w₂ b₂ happrox using heach
  let idxType := Σ i : Fin d_out, Fin (N i)
  let N_tot := Fintype.card idxType
  let e : idxType ≃ Fin N_tot := Fintype.equivFin idxType
  let L_in : NeuralNetwork.AffineLayer d_in N_tot :=
    { weight := Matrix.of fun k j ↦ W₁ (e.symm k).1 (e.symm k).2 j
      bias := fun k ↦ b₁ (e.symm k).1 (e.symm k).2 }
  let L_out : NeuralNetwork.AffineLayer N_tot d_out :=
    { weight := Matrix.of fun i k ↦
        if h : (e.symm k).1 = i then w₂ i (h ▸ (e.symm k).2) else 0
      bias := fun i ↦ b₂ i }
  let net : NeuralNetwork.ANN :=
    { inDim := d_in
      outDim := d_out
      chain := NeuralNetwork.ANNChain.cons L_in (NeuralNetwork.ANNChain.single L_out) }
  refine ⟨net, rfl, rfl, fun x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin d_out,
      net.realizeAt Real.sigmoid rfl rfl x.ofLp i =
        (NeuralNetwork.ANN.singleHiddenLayer (W₁ i) (b₁ i) (w₂ i) (b₂ i)).realizeEuclidScalar
          Real.sigmoid rfl rfl x := by
    intro i
    simp only [net, NeuralNetwork.ANN.realizeAt_apply,
      NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
      NeuralNetwork.ANNChain.realize_single,
      NeuralNetwork.AffineLayer.eval_apply,
      NeuralNetwork.multidimAct_apply, L_in, L_out, Matrix.mulVec, dotProduct, Matrix.of_apply,
      NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayer]
    congr 1
    rw [← e.sum_comp]
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hp : e.symm (e ⟨i, r⟩) = ⟨i, r⟩ := e.symm_apply_apply ⟨i, r⟩
      generalize hq : e.symm (e ⟨i, r⟩) = q at hp ⊢
      subst hp
      simp
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hp : e.symm (e ⟨i', r⟩) = ⟨i', r⟩ := e.symm_apply_apply ⟨i', r⟩
      simp [hp, hi']
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsq : ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x‖ ^ 2 ≤ δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d_out,
            ‖(WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin d_out, δ_coord ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, hcoord i]
          exact pow_le_pow_left₀ (abs_nonneg _) (happrox i x hx).le 2
      _ = (d_out : ℝ) * δ_coord ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d_out : ℝ) + 1) * δ_coord ^ 2 := by
          refine mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = δ ^ 2 := by
          dsimp [δ_coord]
          rw [div_pow, Real.sq_sqrt (by positivity)]
          have hpos : (d_out : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hpos]
  nlinarith [norm_nonneg (WithLp.toLp 2 (net.realizeAt Real.sigmoid rfl rfl x.ofLp) - g x), hδ]

/-- **Lemma 1 (Universal Approximation Property on Compact Sets of
$H^s_{\mathrm{per}}([0, 1]^2)$)**:
for any Sobolev orders `s, r : ℕ`, any continuous operator
$\mathcal{O}^* : H^s_{\mathrm{per}}([0, 1]^2) \to H^r_{\mathrm{per}}([0, 1]^2)$, any compact set
$\mathcal{C} \subset H^s_{\mathrm{per}}([0, 1]^2)$, and any $\epsilon > 0$, there exists a
`PeriodicSobolevNeuralOperator` $\mathcal{O}$ such that
$\|\mathcal{O}(u) - \mathcal{O}^*(u)\|_{H^r} \le \epsilon$ for all $u \in \mathcal{C}$. -/
theorem exists_neuralOperator_approx_compact {s r : ℕ}
    (OStar : PeriodicSobolev 2 1 s → PeriodicSobolev 2 1 r)
    (hOCont : Continuous OStar)
    {C : Set (PeriodicSobolev 2 1 s)} (hC : IsCompact C)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ O : PeriodicSobolevNeuralOperator s r, ∀ u ∈ C, ‖O.eval u - OStar u‖ ≤ eps := by
  -- Step 1: Truncate output modes on compact image `OStar '' C` within `eps / 3`
  obtain ⟨S_out, hSout⟩ :=
    exists_uniform_freqTrunc_on_compact (hC.image hOCont) (by positivity : 0 < eps / 3)
  -- Step 2: Uniform continuity tube around compact `C` for `OStar` within `eps / 3`
  obtain ⟨δ_in, hδ_in, hδ_unif⟩ :=
    exists_tube_radius_on_compact hOCont hC (by positivity : 0 < eps / 3)
  obtain ⟨S_in, hSin⟩ := exists_uniform_freqTrunc_on_compact hC hδ_in
  -- Step 3: Approximate reduced finite-dimensional spectral map within `eps / 3`
  let T_in := S_in ∪ S_in.image Neg.neg
  let T_out := S_out ∪ S_out.image Neg.neg
  let d_in := Fintype.card ({k : Fin 2 → ℤ // k ∈ T_in} × Bool)
  let d_out := Fintype.card ({k : Fin 2 → ℤ // k ∈ T_out} × Bool)
  let eIn := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ T_in} × Bool)
  let eOut := Fintype.equivFin ({k : Fin 2 → ℤ // k ∈ T_out} × Bool)
  let encCLM := periodicFourierEncode s S_in
  let decInCLM := periodicFourierDecode s S_in
  let encOutCLM := periodicFourierEncode r S_out
  let decOutCLM := periodicFourierDecode r S_out
  let toFinIn : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_in} × Bool) →
      EuclideanSpace ℝ (Fin d_in) :=
    fun v ↦ WithLp.toLp 2 fun idx ↦ v.ofLp (eIn.symm idx)
  let fromFinIn : EuclideanSpace ℝ (Fin d_in) →
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_in} × Bool) :=
    fun x ↦ WithLp.toLp 2 fun q ↦ x.ofLp (eIn q)
  let toFinOut : EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_out} × Bool) →
      EuclideanSpace ℝ (Fin d_out) :=
    fun w ↦ WithLp.toLp 2 fun idx ↦ w.ofLp (eOut.symm idx)
  let fromFinOut : EuclideanSpace ℝ (Fin d_out) →
      EuclideanSpace ℝ ({k : Fin 2 → ℤ // k ∈ T_out} × Bool) :=
    fun y ↦ WithLp.toLp 2 fun q ↦ y.ofLp (eOut q)
  have htoFinIn_cont : Continuous toFinIn :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun idx ↦ (continuous_apply (eIn.symm idx)).comp (PiLp.continuous_ofLp 2 _))
  have hfromFinIn_cont : Continuous fromFinIn :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun q ↦ (continuous_apply (eIn q)).comp (PiLp.continuous_ofLp 2 _))
  have htoFinOut_cont : Continuous toFinOut :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun idx ↦ (continuous_apply (eOut.symm idx)).comp (PiLp.continuous_ofLp 2 _))
  let g : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out) :=
    fun x ↦ toFinOut (encOutCLM (OStar (decInCLM (fromFinIn x))))
  have hg_cont : Continuous g :=
    htoFinOut_cont.comp (encOutCLM.continuous.comp
      (hOCont.comp (decInCLM.continuous.comp hfromFinIn_cont)))
  let K_fin : Set (EuclideanSpace ℝ (Fin d_in)) := (fun u ↦ toFinIn (encCLM u)) '' C
  have hK_fin : IsCompact K_fin :=
    hC.image (htoFinIn_cont.comp encCLM.continuous)
  let C_dec := ‖decOutCLM‖ + 1
  have hCdec_pos : 0 < C_dec := by positivity
  obtain ⟨net, hin, hout, hnet_approx⟩ :=
    exists_multiOutput_sigmoid_ann hK_fin hg_cont.continuousOn
      (by positivity : 0 < (eps / 3) / C_dec)
  refine ⟨⟨S_in, S_out, net, hin, hout⟩, fun u hu ↦ ?_⟩
  -- Compare `O.eval u` with `freqTrunc S_out (OStar (freqTrunc S_in u))`
  have h_from_to_in : fromFinIn (toFinIn (encCLM u)) = encCLM u := by
    ext q; simp [fromFinIn, toFinIn]
  have h_dec_enc_in : decInCLM (encCLM u) = PeriodicSobolev.freqTrunc S_in u :=
    periodicFourierDecode_encode_eq_freqTrunc s S_in u
  have h_eval_eq :
      (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
        PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) =
      decOutCLM (fromFinOut
        (WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout (toFinIn (encCLM u)).ofLp) -
          g (toFinIn (encCLM u)))) := by
    have h1 : PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) =
        decOutCLM (fromFinOut (g (toFinIn (encCLM u)))) := by
      have hfrom_to_out : ∀ w, fromFinOut (toFinOut w) = w := fun w ↦ by
        ext q; simp [fromFinOut, toFinOut]
      rw [← periodicFourierDecode_encode_eq_freqTrunc r S_out]
      dsimp [g]
      rw [hfrom_to_out, h_from_to_in, h_dec_enc_in]
    rw [h1]
    have hmap_sub : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin d_out),
        decOutCLM (fromFinOut y₁) - decOutCLM (fromFinOut y₂) =
          decOutCLM (fromFinOut (y₁ - y₂)) := by
      intro y₁ y₂
      rw [← map_sub]
      congr 1
    rw [← hmap_sub]
    rfl
  have hfromOut_norm : ∀ z : EuclideanSpace ℝ (Fin d_out), ‖fromFinOut z‖ = ‖z‖ := by
    intro z
    have hsq : ‖fromFinOut z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [fromFinOut]
      exact eOut.sum_comp fun q ↦ ‖z.ofLp q‖ ^ 2
    nlinarith [norm_nonneg (fromFinOut z), norm_nonneg z]
  have hstep3 :
      ‖(⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
        PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u))‖ ≤
        eps / 3 := by
    rw [h_eval_eq]
    calc ‖decOutCLM (fromFinOut _)‖
        ≤ ‖decOutCLM‖ * ‖fromFinOut _‖ := decOutCLM.le_opNorm _
      _ = ‖decOutCLM‖ *
            ‖WithLp.toLp 2 (net.realizeAt Real.sigmoid hin hout (toFinIn (encCLM u)).ofLp) -
              g (toFinIn (encCLM u))‖ := by rw [hfromOut_norm]
      _ ≤ C_dec * ((eps / 3) / C_dec) :=
          mul_le_mul (by linarith) (hnet_approx _ ⟨u, hu, rfl⟩) (norm_nonneg _) hCdec_pos.le
      _ = eps / 3 := mul_div_cancel₀ _ hCdec_pos.ne'
  -- Step 2: `‖freqTrunc S_out (OStar (freqTrunc S_in u)) - freqTrunc S_out (OStar u)‖ ≤ eps/3`
  have hO_diff : ‖OStar (PeriodicSobolev.freqTrunc S_in u) - OStar u‖ < eps / 3 := by
    have hdist : dist (PeriodicSobolev.freqTrunc S_in u) u < δ_in := by
      rw [dist_eq_norm]
      exact hSin u hu
    simpa [dist_eq_norm] using hδ_unif u hu (PeriodicSobolev.freqTrunc S_in u) hdist
  have hstep2 :
      ‖PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) -
        PeriodicSobolev.freqTrunc S_out (OStar u)‖ ≤ eps / 3 :=
    (norm_freqTrunc_sub_le r S_out _ _).trans hO_diff.le
  -- Step 1 bound: `‖freqTrunc S_out (OStar u) - OStar u‖ ≤ eps / 3`
  have hstep1 : ‖PeriodicSobolev.freqTrunc S_out (OStar u) - OStar u‖ ≤ eps / 3 :=
    (hSout (OStar u) ⟨u, hu, rfl⟩).le
  -- Combine all three bounds via triangle inequality
  set t₁ := (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
    PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u))
  set t₂ := PeriodicSobolev.freqTrunc S_out (OStar (PeriodicSobolev.freqTrunc S_in u)) -
    PeriodicSobolev.freqTrunc S_out (OStar u)
  set t₃ := PeriodicSobolev.freqTrunc S_out (OStar u) - OStar u
  have htotal : (⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u -
      OStar u = (t₁ + t₂) + t₃ := by
    dsimp [t₁, t₂, t₃]
    abel
  calc ‖(⟨S_in, S_out, net, hin, hout⟩ : PeriodicSobolevNeuralOperator s r).eval u - OStar u‖
      = ‖(t₁ + t₂) + t₃‖ := by rw [htotal]
    _ ≤ ‖t₁ + t₂‖ + ‖t₃‖ := norm_add_le _ _
    _ ≤ (‖t₁‖ + ‖t₂‖) + ‖t₃‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (eps / 3 + eps / 3) + eps / 3 := add_le_add (add_le_add hstep3 hstep2) hstep1
    _ = eps := by ring

end UniversalApproximation

end Papers.arxiv_2505_20721
