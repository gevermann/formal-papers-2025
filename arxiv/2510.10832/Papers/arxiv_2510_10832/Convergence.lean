module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baptiste Rabecq, Thomas Lee, Andy Sun,
   "Dynamic Line Ratings in AC Optimal Power Flow: Transient Temperature, Decomposition, and
   Large-scale Evaluation", arXiv:2510.10832, https://arxiv.org/abs/2510.10832. Original paper
   copyright (c) 2025 Baptiste Rabecq, Thomas Lee, Andy Sun, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_10832.FlowHessianBounds
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.Basic
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.InnerComplexity
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.DualBounds
public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.OuterComplexity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis of Bi-Level ADMM (`arXiv:2510.10832`, Section V & Appendix B)

Formalization of the second half of Section V (`IEEE_convergence_proof.tex`) and Appendix B
(`IEEE_Appendix_convergence_proof.tex`) of Rabecq, Lee, and Sun (`arXiv:2510.10832`):

1. **Reduced `y`-space feasibility and Proposition 6 (`prop:sufficient_descent`)**: `DevTmpRedSet`,
   `DevRedFeasibleSet`, KKT normal-cone inclusion `neg_mem_devRedFeasibleSet_normalCone_of_kkt`,
   and quadratic descent `prop6_sufficient_descent`.
2. **Proposition 7 (`prop:inner_convergence`) and Proposition 8 (`prop:outer_convergence`)**:
   `prop7_inner_convergence` (`O(1/ε²)`, targeting `(14)`), `prop8_outer_convergence_projected`
   (`O(1/ε⁴)`), and `prop8_outer_convergence_bounded_duals` (`O(1/ε³)`).
3. **Joint non-vacuity witness**: `exists_nonvacuous_convergence_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2510_10832

/-! ### 4. Reduced `y`-Space Feasibility and Proposition 6 (`prop:sufficient_descent`) -/

section ReducedYAndProposition6

/-- Temperature-eliminated line feasible set
`\{ \iota \mid \forall t,\; \Phi^t(\iota) \le T^{\max} \}` (`IEEE_convergence_proof.tex:30-31`). -/
def DevTmpRedSet {M : ℕ} (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  {ι | ∀ t : Fin M, multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι ≤ Tmax}

@[simp] theorem mem_DevTmpRedSet_iff {M : ℕ} (K₄ K₁ r Δ : ℝ) (K₀' : ℕ → ℝ) (T₀ Tmax : ℝ)
    (ι : EuclideanSpace ℝ (Fin M)) :
    ι ∈ DevTmpRedSet K₄ K₁ r Δ K₀' T₀ Tmax ↔
      ∀ t : Fin M, multiStepFlow K₄ K₁ r Δ K₀' T₀ t ι ≤ Tmax := by rfl

/-- Line-level multi-step trajectory map `\Phi_l^t(\iota_l)` induced by `net` and constant
convective slope `K₁ l`. -/
abbrev lineMultiStepFlow {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ) (l : Line) (t : Fin M)
    (ι : EuclideanSpace ℝ (Fin M)) : ℝ :=
  multiStepFlow (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l))
    net.Δ (lineK₀Seq (net.lineParams l)) (net.T₀ l) t ι

/-- Line-level trapped input domain `ODE.quarticTrappedInputSet` induced by `net` and `K₁ l`. -/
abbrev lineTrappedInputSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ) (l : Line) :
    Set (EuclideanSpace ℝ (Fin M)) :=
  ODE.quarticTrappedInputSet (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l))
    net.Tmax (lineK₀Seq (net.lineParams l)) M

/-- Temperature-eliminated `y`-block constraint set `\mathrm{Dev}_{\mathrm{red}} =
\prod_l \mathrm{Tmp}^{\mathrm{red}}_l \times \prod_g \mathrm{Rmp}_g` on `EyRed Gen Line M`. -/
def DevRedFeasibleSet {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ) : Set (EyRed Gen Line M) :=
  WithLp.ofLp ⁻¹' ((WithLp.ofLp ⁻¹' Set.univ.pi fun l : Line ↦
    DevTmpRedSet (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l)) net.Δ
      (lineK₀Seq (net.lineParams l)) (net.T₀ l) net.Tmax) ×ˢ RmpFeasibleSetRed net)

theorem mem_DevRedFeasibleSet_iff {Bus Gen Branch Line : Type*} {M : ℕ}
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ) (y : EyRed Gen Line M) :
    y ∈ DevRedFeasibleSet net K₁ ↔
      (∀ (l : Line) (t : Fin M), lineMultiStepFlow net K₁ l t (y.fst l) ≤ net.Tmax) ∧
      (∀ g : Gen, y.snd g ∈ DevRmpSet net g) := by
  simp [DevRedFeasibleSet, mem_RmpFeasibleSetRed_iff]

/-- Limiting normal-cone inclusion for any KKT stationary point `y'` of the reduced
`\mathrm{Dev}_{\mathrm{red}}` block with positive forcing `y'.fst l ∈ quarticPosInputSet`. -/
theorem neg_mem_devRedFeasibleSet_normalCone_of_kkt
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hΔ : 0 ≤ net.Δ) (hT₀ : ∀ l : Line, 0 ≤ net.T₀ l)
    (y' g_y : EyRed Gen Line M) (lam : Line → Fin M → ℝ)
    (hy'_mem : y' ∈ DevRedFeasibleSet net K₁)
    (hy'_pos : ∀ l : Line, y'.fst l ∈ ODE.quarticPosInputSet
      (lineK₀Seq (net.lineParams l)) (lineR' (net.lineParams l)) M)
    (hlam_nonneg : ∀ (l : Line) (t : Fin M), 0 ≤ lam l t)
    (hlam_compl : ∀ (l : Line) (t : Fin M),
      lam l t * (net.Tmax - lineMultiStepFlow net K₁ l t (y'.fst l)) = 0)
    (hstat_fst : ∀ l : Line, g_y.fst l +
      ∑ t : Fin M, lam l t • gradient (lineMultiStepFlow net K₁ l t) (y'.fst l) = 0)
    (hvar_snd : ∀ r ∈ RmpFeasibleSetRed net, 0 ≤ ⟪g_y.snd, r - y'.snd⟫) :
    -g_y ∈ VariationalAnalysis.innerLimitingNormalCone (DevRedFeasibleSet net K₁) y' := by
  rw [DevRedFeasibleSet, VariationalAnalysis.mem_innerLimitingNormalCone_prodLp_iff]
  have hy'_split := (mem_DevRedFeasibleSet_iff net K₁ y').mp hy'_mem
  refine ⟨?_, ?_⟩
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_piLp_iff]
    intro l
    have hneg : (-g_y).fst l = ∑ t : Fin M,
        lam l t • gradient (lineMultiStepFlow net K₁ l t) (y'.fst l) := by
      have heq : g_y.fst l = -(∑ t : Fin M,
          lam l t • gradient (lineMultiStepFlow net K₁ l t) (y'.fst l)) :=
        eq_neg_of_add_eq_zero_left (hstat_fst l)
      change -(g_y.fst l) = _; rw [heq, neg_neg]
    rw [hneg]
    refine AugmentedLagrangian.neg_mem_innerLimitingNormalCone_of_ineq_kkt
      (fun t ↦ lineMultiStepFlow net K₁ l t) (fun _ ↦ net.Tmax) _ (lam l) (y'.fst l)
      (hy'_split.1 l) (hlam_nonneg l) (hlam_compl l) (fun t ↦ ?_)
    have hcd := ODE.contDiffAt_quarticTrajectoryAt (K₁ := K₁ l) t
      (lineK₄_pos (net.lineParams l)) hΔ (hT₀ l) fun j _ ↦ hy'_pos l j
    change HasGradientAt (fun z ↦ multiStepFlow (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ (lineK₀Seq (net.lineParams l)) (net.T₀ l) t z)
      (gradient (fun z ↦ multiStepFlow (lineK₄ (net.lineParams l)) (K₁ l)
        (lineR' (net.lineParams l)) net.Δ (lineK₀Seq (net.lineParams l)) (net.T₀ l) t z)
        (y'.fst l)) (y'.fst l)
    rw [multiStepFlow_def]
    exact (hcd.differentiableAt (by simp)).hasGradientAt
  · have hy'_R : y'.snd ∈ RmpFeasibleSetRed net :=
      (mem_RmpFeasibleSetRed_iff net y'.snd).mpr hy'_split.2
    refine VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone
      (RmpFeasibleSetRed net) y'.snd ?_
    rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (convex_rmpFeasibleSetRed net) hy'_R]
    intro r hr
    change ⟪(-g_y).snd, r - y'.snd⟫ ≤ 0
    have hsnd : (-g_y).snd = -(g_y.snd) := rfl
    rw [hsnd, inner_neg_left]; linarith [hvar_snd r hr]

/-- **Proposition 6 (`prop:sufficient_descent`)**: quadratic sufficient descent in the `y`-update
for the temperature-eliminated DLR-ACOPF Augmented Lagrangian when linewise KKT multipliers sum
to `≤ Λ`, `2 * C_Δ * Λ ≤ ρ` for a uniform sharp curvature bound `C_Δ ≥ sharpCDelta`, and both
`y'` and `z` lie in `ODE.quarticTrappedInputSet`. -/
theorem prop6_sufficient_descent
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    (w : HSpace Gen Line M) (θ ρ : ℝ) (x : ExSpace Bus Gen Line M) (u v : HSpace Gen Line M)
    (lam : Line → Fin M → ℝ) (C_Δ Λ : ℝ) (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ)
    (hρ : 2 * C_Δ * Λ ≤ ρ) (y' : EyRed Gen Line M)
    (hy'_trapped : ∀ l : Line, y'.fst l ∈ lineTrappedInputSet net K₁ l)
    (hlam_nonneg : ∀ (l : Line) (t : Fin M), 0 ≤ lam l t)
    (hlam_compl : ∀ (l : Line) (t : Fin M),
      lam l t * (net.Tmax - lineMultiStepFlow net K₁ l t (y'.fst l)) = 0)
    (hlam_sum : ∀ l : Line, ∑ t : Fin M, lam l t ≤ Λ)
    (hstat_fst : ∀ l : Line,
      (ContinuousLinearMap.adjoint selectBRed (v + ρ • (selectA x + selectBRed y' + u))).fst l +
        ∑ t : Fin M, lam l t • gradient (lineMultiStepFlow net K₁ l t) (y'.fst l) = 0)
    (hvar_snd : ∀ r ∈ RmpFeasibleSetRed net, 0 ≤ ⟪(ContinuousLinearMap.adjoint selectBRed
      (v + ρ • (selectA x + selectBRed y' + u))).snd, r - y'.snd⟫)
    {z : EyRed Gen Line M} (hz_mem : z ∈ DevRedFeasibleSet net K₁)
    (hz_trapped : ∀ l : Line, z.fst l ∈ lineTrappedInputSet net K₁ l) :
    AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed w θ ρ x z u v -
        AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed w θ ρ x y' u v ≥
      (ρ / 4) * ‖selectBRed z - selectBRed y'‖ ^ 2 := by
  rw [AugmentedLagrangian.threeBlockAugLag_sub_eq_inner_add_norm_sq, WithLp.prod_inner_apply]
  set g_y : EyRed Gen Line M :=
    ContinuousLinearMap.adjoint selectBRed (v + ρ • (selectA x + selectBRed y' + u))
  have hz_split := (mem_DevRedFeasibleSet_iff net K₁ z).mp hz_mem
  have hz_R : z.snd ∈ RmpFeasibleSetRed net :=
    (mem_RmpFeasibleSetRed_iff net z.snd).mpr hz_split.2
  have hsnd_ge : 0 ≤ ⟪g_y.snd, (z - y').snd⟫ := hvar_snd z.snd hz_R
  have hblock : ∀ l : Line,
      ⟪g_y.fst l, z.fst l - y'.fst l⟫ ≥ -(Λ * C_Δ / 2) * ‖z.fst l - y'.fst l‖ ^ 2 := by
    intro l
    have hbound := AugmentedLagrangian.inner_ge_neg_mul_norm_sub_sq_of_variationalKKT
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin M))) (lineTrappedInputSet net K₁ l)
      (fun t ↦ lineMultiStepFlow net K₁ l t) (fun _ ↦ net.Tmax)
      (fun t ↦ gradient (lineMultiStepFlow net K₁ l t) (y'.fst l))
      (lam l) C_Δ Λ hCΔ_nn (g_y.fst l) (y'.fst l) (hlam_nonneg l) (hlam_compl l) (hlam_sum l)
      (fun t q hq ↦ by
        have habs := ODE.abs_sub_sub_inner_quarticTrajectoryAt_trapped_le t
          (lineK₄_pos (net.lineParams l)) (hK₁ l) (lineR'_pos (net.lineParams l)).le
          hΔ (hT₀_nonneg l) (hT₀_le l) (hy'_trapped l) hq
        have hlow := (abs_le.mp habs).1
        have hsharp_le : ODE.quarticSharpUniformHessianBound (lineK₄ (net.lineParams l)) (K₁ l)
            (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ := by
          rw [← sharpCDelta_def]; exact hCΔ l
        have hsq_nn : 0 ≤ ‖q - y'.fst l‖ ^ 2 := sq_nonneg _
        have hmul :
            ODE.quarticSharpUniformHessianBound (lineK₄ (net.lineParams l)) (K₁ l)
                (lineR' (net.lineParams l)) net.Δ net.Tmax / 2 * ‖q - y'.fst l‖ ^ 2 ≤
              C_Δ / 2 * ‖q - y'.fst l‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsharp_le (by norm_num)) hsq_nn
        have hflow_eq : lineMultiStepFlow net K₁ l t = ODE.quarticTrajectoryAt
            (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l)) net.Δ
            (lineK₀Seq (net.lineParams l)) (net.T₀ l) t :=
          multiStepFlow_def (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l)) net.Δ
            (lineK₀Seq (net.lineParams l)) (net.T₀ l) t
        simp only [ContinuousLinearMap.id_apply]
        rw [hflow_eq]; linarith)
      (fun q _ ↦ by rw [hstat_fst l, inner_zero_left]) (hz_trapped l) (hz_split.1 l)
    simpa only [ContinuousLinearMap.id_apply] using hbound
  have hpi : ⟪g_y.fst, (z - y').fst⟫ = ∑ l : Line, ⟪g_y.fst l, z.fst l - y'.fst l⟫ := by
    rw [PiLp.inner_apply]; rfl
  have hsum_eq : ∑ l : Line, -(Λ * C_Δ / 2) * ‖z.fst l - y'.fst l‖ ^ 2 =
      -(Λ * C_Δ / 2) * ‖z.fst - y'.fst‖ ^ 2 := by
    rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]; rfl
  have hfst_ge : -(Λ * C_Δ / 2) * ‖z.fst - y'.fst‖ ^ 2 ≤ ⟪g_y.fst, (z - y').fst⟫ := by
    rw [← hsum_eq, hpi]; exact Finset.sum_le_sum fun l _ ↦ hblock l
  have hdom : ‖z.fst - y'.fst‖ ≤ ‖selectBRed z - selectBRed y'‖ := by
    have hsub : (z - y').fst = z.fst - y'.fst := rfl
    rw [← hsub, ← map_sub]; exact norm_fst_le_norm_selectBRed (z - y')
  have hsq : ‖z.fst - y'.fst‖ ^ 2 ≤ ‖selectBRed z - selectBRed y'‖ ^ 2 := by
    nlinarith [norm_nonneg (z.fst - y'.fst), norm_nonneg (selectBRed z - selectBRed y')]
  have hfst_B : -(Λ * C_Δ / 2) * ‖selectBRed z - selectBRed y'‖ ^ 2 ≤
      ⟪g_y.fst, (z - y').fst⟫ := by
    have hc : 0 ≤ Λ * C_Δ / 2 := by positivity
    nlinarith
  have hnorm_sq : 0 ≤ ‖selectBRed z - selectBRed y'‖ ^ 2 := sq_nonneg _
  change ⟪g_y.fst, (z - y').fst⟫ + ⟪g_y.snd, (z - y').snd⟫ +
      (ρ / 2) * ‖selectBRed z - selectBRed y'‖ ^ 2 ≥ (ρ / 4) * ‖selectBRed z - selectBRed y'‖ ^ 2
  nlinarith

end ReducedYAndProposition6

/-! ### 5. Proposition 7 (`prop:inner_convergence`) and Proposition 8 (`prop:outer_convergence`) -/

section InnerAndOuterConvergence

private lemma admm_step_y_normalCone_and_descent
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    {w : HSpace Gen Line M} {θ ρ C_Δ Λ : ℝ} (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ)
    (hρ_curv : 2 * C_Δ * Λ ≤ ρ) (x₀ x₁ : ExSpace Bus Gen Line M) (y₀ y₁ : EyRed Gen Line M)
    (u₀ v₀ : HSpace Gen Line M) (lam : Line → Fin M → ℝ)
    (hy₀_mem : y₀ ∈ DevRedFeasibleSet net K₁) (hy₁_mem : y₁ ∈ DevRedFeasibleSet net K₁)
    (hy₀_trapped : ∀ l : Line, y₀.fst l ∈ lineTrappedInputSet net K₁ l)
    (hy₁_trapped : ∀ l : Line, y₁.fst l ∈ lineTrappedInputSet net K₁ l)
    (hx_desc : AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        w θ ρ x₁ y₀ u₀ v₀ ≤
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        w θ ρ x₀ y₀ u₀ v₀)
    (hlam_nonneg : ∀ (l : Line) (t : Fin M), 0 ≤ lam l t)
    (hlam_compl : ∀ (l : Line) (t : Fin M),
      lam l t * (net.Tmax - lineMultiStepFlow net K₁ l t (y₁.fst l)) = 0)
    (hlam_sum : ∀ l : Line, ∑ t : Fin M, lam l t ≤ Λ)
    (hstat_fst : ∀ l : Line,
      (ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v₀ + ρ • (selectA x₁ + selectBRed y₁ + u₀))).fst l +
        ∑ t : Fin M, lam l t • gradient (lineMultiStepFlow net K₁ l t) (y₁.fst l) = 0)
    (hvar_snd : ∀ q ∈ RmpFeasibleSetRed net,
      0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v₀ + ρ • (selectA x₁ + selectBRed y₁ + u₀))).snd, q - y₁.snd⟫) :
    -(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v₀ + ρ • (selectA x₁ + selectBRed y₁ + u₀))) ∈
        VariationalAnalysis.innerLimitingNormalCone (DevRedFeasibleSet net K₁) y₁ ∧
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          w θ ρ x₀ y₀ u₀ v₀ -
        AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          w θ ρ x₁ y₁ u₀ v₀ ≥
        (ρ / 4) * ‖selectBRed y₁ - selectBRed y₀‖ ^ 2 := by
  refine ⟨neg_mem_devRedFeasibleSet_normalCone_of_kkt net K₁ hΔ hT₀_nonneg y₁ _ lam hy₁_mem
    (fun l ↦ ODE.quarticTrappedInputSet_subset_pos _ _ _ _ _ _ (hy₁_trapped l))
    hlam_nonneg hlam_compl hstat_fst hvar_snd, ?_⟩
  have hy_desc := prop6_sufficient_descent net K₁ hK₁ hΔ hT₀_nonneg hT₀_le w θ ρ x₁ u₀ v₀ lam
    C_Δ Λ hCΔ_nn hΛ hCΔ hρ_curv y₁ hy₁_trapped hlam_nonneg hlam_compl hlam_sum hstat_fst
    hvar_snd hy₀_mem hy₀_trapped
  rw [norm_sub_rev] at hy_desc; linarith

/-- **Proposition 7 (`prop:inner_convergence`)**: with `ρ = 2 θ ≥ 2 C_Δ Λ` and exact KKT
updates for `x` and `y` satisfying `hx_desc` and Proposition 6's `y`-descent, inner three-block
ADMM attains an `ε`-stationary point of the three-block slack subproblem `(14)` within
`R = ⌈C_in θ max(L₀ - L_min, 0) / ε²⌉ + 1` iterations (`O(1/ε²)`). Note:
`IEEE_convergence_proof.tex:86` cites `\eqref{eq:compact_original_separable_problem}` `(12)`
instead of `\eqref{eq:compact_augmented_lagrangian}` `(14)` (compare line 4). -/
theorem prop7_inner_convergence
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Branch]
    [Fintype Line] (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    {w : HSpace Gen Line M} {θ₀ θ ρ C_Δ Λ : ℝ}
    (hθ₀ : 0 < θ₀) (hθ_ge : θ₀ ≤ θ) (hρ : ρ = 2 * θ) (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ)
    (hρ_curv : 2 * C_Δ * Λ ≤ ρ)
    (x : ℕ → ExSpace Bus Gen Line M) (y : ℕ → EyRed Gen Line M)
    (u v : ℕ → HSpace Gen Line M) (gC : ℕ → ExSpace Bus Gen Line M)
    (lam : ℕ → Line → Fin M → ℝ) (hinv0 : w + θ • u 0 + v 0 = 0)
    (hx_mem : ∀ r, x (r + 1) ∈ ACFeasibleSet net) (hy0_mem : y 0 ∈ DevRedFeasibleSet net K₁)
    (hy_mem : ∀ r, y (r + 1) ∈ DevRedFeasibleSet net K₁)
    (hy_trapped : ∀ r (l : Line), (y r).fst l ∈ lineTrappedInputSet net K₁ l)
    (hgC : ∀ r, HasGradientAt (compactObj net) (gC (r + 1)) (x (r + 1)))
    (hopt_x : ∀ r, -(gC (r + 1) + ContinuousLinearMap.adjoint
        (selectA : ExSpace Bus Gen Line M →L[ℝ] _)
        (v r + ρ • (selectA (x (r + 1)) + selectBRed (y r) + u r))) ∈
      VariationalAnalysis.innerLimitingNormalCone (ACFeasibleSet net) (x (r + 1)))
    (hx_desc : ∀ r, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        w θ ρ (x (r + 1)) (y r) (u r) (v r) ≤
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        w θ ρ (x r) (y r) (u r) (v r))
    (hlam_nonneg : ∀ r (l : Line) (t : Fin M), 0 ≤ lam r l t)
    (hlam_compl : ∀ r (l : Line) (t : Fin M),
      lam r l t * (net.Tmax - lineMultiStepFlow net K₁ l t ((y (r + 1)).fst l)) = 0)
    (hlam_sum : ∀ r (l : Line), ∑ t : Fin M, lam r l t ≤ Λ)
    (hstat_fst : ∀ r (l : Line),
      (ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v r + ρ • (selectA (x (r + 1)) + selectBRed (y (r + 1)) + u r))).fst l +
        ∑ t : Fin M, lam r l t •
          gradient (lineMultiStepFlow net K₁ l t) ((y (r + 1)).fst l) = 0)
    (hvar_snd : ∀ r, ∀ q ∈ RmpFeasibleSetRed net,
      0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v r + ρ • (selectA (x (r + 1)) + selectBRed (y (r + 1)) + u r))).snd,
        q - (y (r + 1)).snd⟫)
    (hu_step : ∀ r, u (r + 1) = AugmentedLagrangian.uUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed w θ ρ (x (r + 1)) (y (r + 1)) (v r))
    (hv_step : ∀ r, v (r + 1) = AugmentedLagrangian.vUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed ρ (x (r + 1)) (y (r + 1))
      (u (r + 1)) (v r))
    {L_min ε : ℝ} (hε : 0 < ε)
    (hL_min : ∀ r, L_min ≤ AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
      w θ ρ (x r) (y r) (u r) (v r)) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max
      (‖(selectBRed : EyRed Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
      (2 * ‖(selectA : ExSpace Bus Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
    let L0 : ℝ := AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
      w θ ρ (x 0) (y 0) (u 0) (v 0)
    let R : ℕ := Nat.ceil (C_in * θ * max (L0 - L_min) 0 / ε ^ 2) + 1
    ∃ r < R, AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
      (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
      w θ ε (x (r + 1)) (y (r + 1)) (u (r + 1)) (v (r + 1)) := by
  have hy_all : ∀ r, y r ∈ DevRedFeasibleSet net K₁ := fun r ↦ by
    cases r with | zero => exact hy0_mem | succ r => exact hy_mem r
  have hpair : ∀ r, -(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v r + ρ • (selectA (x (r + 1)) + selectBRed (y (r + 1)) + u r))) ∈
        VariationalAnalysis.innerLimitingNormalCone (DevRedFeasibleSet net K₁) (y (r + 1)) ∧
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          w θ ρ (x r) (y r) (u r) (v r) -
        AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          w θ ρ (x (r + 1)) (y (r + 1)) (u r) (v r) ≥
        (ρ / 4) * ‖selectBRed (y (r + 1)) - selectBRed (y r)‖ ^ 2 := fun r ↦
    admm_step_y_normalCone_and_descent net K₁ hK₁ hΔ hT₀_nonneg hT₀_le hCΔ_nn hΛ hCΔ hρ_curv
      (x r) (x (r + 1)) (y r) (y (r + 1)) (u r) (v r) (lam r) (hy_all r) (hy_mem r)
      (hy_trapped r) (hy_trapped (r + 1)) (hx_desc r) (hlam_nonneg r) (hlam_compl r)
      (hlam_sum r) (hstat_fst r) (hvar_snd r)
  exact AugmentedLagrangian.exists_isThreeBlockAugLagEpsStationary_of_admm_linear
    (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
    hθ₀ hθ_ge hρ x y u v gC hinv0 hx_mem hy_mem hgC hopt_x (fun r ↦ (hpair r).1)
    hu_step hv_step (fun r ↦ (hpair r).2) hε hL_min

private lemma prop8_step_pairs
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Line]
    (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    {θ₀ γ C_Δ Λ : ℝ} (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ) (hρ_curv : 2 * C_Δ * Λ ≤ 2 * θ₀)
    (w : ℕ → HSpace Gen Line M) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → ExSpace Bus Gen Line M) (y_in : ℕ → ℕ → EyRed Gen Line M)
    (u_in v_in : ℕ → ℕ → HSpace Gen Line M) (lam_in : ℕ → ℕ → Line → Fin M → ℝ)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k) (hy_in0 : ∀ k, y_in k 0 ∈ DevRedFeasibleSet net K₁)
    (hy_mem : ∀ k r, y_in k (r + 1) ∈ DevRedFeasibleSet net K₁)
    (hy_trapped : ∀ k r (l : Line), (y_in k r).fst l ∈ lineTrappedInputSet net K₁ l)
    (hx_desc : ∀ k r, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k r) (u_in k r) (v_in k r) ≤
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r))
    (hlam_nonneg : ∀ k r (l : Line) (t : Fin M), 0 ≤ lam_in k r l t)
    (hlam_compl : ∀ k r (l : Line) (t : Fin M),
      lam_in k r l t * (net.Tmax - lineMultiStepFlow net K₁ l t ((y_in k (r + 1)).fst l)) = 0)
    (hlam_sum : ∀ k r (l : Line), ∑ t : Fin M, lam_in k r l t ≤ Λ)
    (hstat_fst : ∀ k r (l : Line),
      (ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).fst l +
        ∑ t : Fin M, lam_in k r l t •
          gradient (lineMultiStepFlow net K₁ l t) ((y_in k (r + 1)).fst l) = 0)
    (hvar_snd : ∀ k r, ∀ q ∈ RmpFeasibleSetRed net,
      0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).snd,
        q - (y_in k (r + 1)).snd⟫) :
    ∀ k r, -(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
          (v_in k r + (2 * θ k) •
            (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))) ∈
          VariationalAnalysis.innerLimitingNormalCone (DevRedFeasibleSet net K₁) (y_in k (r + 1)) ∧
        AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
            (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r) -
          AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
            (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k r) (v_in k r) ≥
          ((2 * θ k) / 4) * ‖selectBRed (y_in k (r + 1)) - selectBRed (y_in k r)‖ ^ 2 := by
  have hθ_ge : ∀ k, θ₀ ≤ θ k := fun k ↦ by
    rw [hθ_def k]; exact le_mul_of_one_le_right hθ₀.le (one_le_pow₀ hγ.le)
  exact fun k r ↦ admm_step_y_normalCone_and_descent net K₁ hK₁ hΔ hT₀_nonneg hT₀_le
    hCΔ_nn hΛ hCΔ (hρ_curv.trans (by linarith [hθ_ge k])) (x_in k r) (x_in k (r + 1))
    (y_in k r) (y_in k (r + 1)) (u_in k r) (v_in k r) (lam_in k r)
    (by cases r with | zero => exact hy_in0 k | succ r => exact hy_mem k r)
    (hy_mem k r) (hy_trapped k r) (hy_trapped k (r + 1)) (hx_desc k r)
    (hlam_nonneg k r) (hlam_compl k r) (hlam_sum k r) (hstat_fst k r) (hvar_snd k r)

/-- **Proposition 8 (`prop:outer_convergence`, safeguarded projected duals, `O(1/ε⁴)`)**:
total inner ADMM iteration bound `C_proj / ε⁴` to reach an `ε`-stationary point of the compact
separable DLR-ACOPF problem `(12)` when outer dual multipliers satisfy `‖w k‖ ≤ W`. -/
theorem prop8_outer_convergence_projected
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Branch]
    [Fintype Line] (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    {θ₀ γ ω W C_min L_upper ε C_Δ Λ : ℝ}
    (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ) (hρ_curv : 2 * C_Δ * Λ ≤ 2 * θ₀)
    (x_out : ℕ → ExSpace Bus Gen Line M) (y_out : ℕ → EyRed Gen Line M)
    (u_out v_out w : ℕ → HSpace Gen Line M) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → ExSpace Bus Gen Line M) (y_in : ℕ → ℕ → EyRed Gen Line M)
    (u_in v_in : ℕ → ℕ → HSpace Gen Line M) (gC_in : ℕ → ℕ → ExSpace Bus Gen Line M)
    (lam_in : ℕ → ℕ → Line → Fin M → ℝ) (r_stop : ℕ → ℕ) (hlevel0 : level 0 = 0)
    (hlevel_step : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k) (hw : ∀ k, ‖w k‖ ≤ W)
    (hC_min : ∀ z ∈ ACFeasibleSet net, C_min ≤ compactObj net z)
    (hinv0 : ∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0)
    (hx_in0 : ∀ k, x_in k 0 ∈ ACFeasibleSet net) (hy_in0 : ∀ k, y_in k 0 ∈ DevRedFeasibleSet net K₁)
    (hx_mem : ∀ k r, x_in k (r + 1) ∈ ACFeasibleSet net)
    (hy_mem : ∀ k r, y_in k (r + 1) ∈ DevRedFeasibleSet net K₁)
    (hy_trapped : ∀ k r (l : Line), (y_in k r).fst l ∈ lineTrappedInputSet net K₁ l)
    (hgC : ∀ k r, HasGradientAt (compactObj net) (gC_in k (r + 1)) (x_in k (r + 1)))
    (hopt_x : ∀ k r, -(gC_in k (r + 1) + ContinuousLinearMap.adjoint
        (selectA : ExSpace Bus Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) • (selectA (x_in k (r + 1)) + selectBRed (y_in k r) + u_in k r))) ∈
      VariationalAnalysis.innerLimitingNormalCone (ACFeasibleSet net) (x_in k (r + 1)))
    (hx_desc : ∀ k r, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k r) (u_in k r) (v_in k r) ≤
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r))
    (hlam_nonneg : ∀ k r (l : Line) (t : Fin M), 0 ≤ lam_in k r l t)
    (hlam_compl : ∀ k r (l : Line) (t : Fin M),
      lam_in k r l t * (net.Tmax - lineMultiStepFlow net K₁ l t ((y_in k (r + 1)).fst l)) = 0)
    (hlam_sum : ∀ k r (l : Line), ∑ t : Fin M, lam_in k r l t ≤ Λ)
    (hstat_fst : ∀ k r (l : Line),
      (ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).fst l +
        ∑ t : Fin M, lam_in k r l t •
          gradient (lineMultiStepFlow net K₁ l t) ((y_in k (r + 1)).fst l) = 0)
    (hvar_snd : ∀ k r, ∀ q ∈ RmpFeasibleSetRed net,
      0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).snd,
        q - (y_in k (r + 1)).snd⟫)
    (hu_step : ∀ k r, u_in k (r + 1) = AugmentedLagrangian.uUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed
      (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (v_in k r))
    (hv_step : ∀ k r, v_in k (r + 1) = AugmentedLagrangian.vUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed
      (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k r))
    (hL0 : ∀ k, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
      (w k) (θ k) (2 * θ k) (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper)
    (hout_eq : ∀ k, x_out (k + 1) = x_in k (r_stop k + 1) ∧ y_out (k + 1) = y_in k (r_stop k + 1) ∧
      u_out (k + 1) = u_in k (r_stop k + 1) ∧ v_out (k + 1) = v_in k (r_stop k + 1))
    (hstop_sat : ∀ k, AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
      (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
      (w k) (θ k) (ε / 2) (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1)))
    (hstop_min : ∀ k r, r < r_stop k →
      ¬ AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
        (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
        (w k) (θ k) (ε / 2) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1))) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max
      (‖(selectBRed : EyRed Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
      (2 * ‖(selectA : ExSpace Bus Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    let K_step : ℝ := 2 + 4 * C_in * θ₀ * max (L_upper - L_min) 0
    let C_u : ℝ := Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) + W / Real.sqrt θ₀
    let B_0 : ℝ := 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)
    let b : ℝ := 1 + Real.log γ / (2 * Real.log (1 / ω))
    let c : ℝ := Real.log γ / (2 * Real.log (1 / ω))
    let P_tot : ℝ := b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1
    let C_proj : ℝ := K_step * (B_0 + P_tot * max (4 * γ * C_u ^ 2 / θ₀) 1)
    ∃ K : ℕ, AugmentedLagrangian.IsTwoBlockEpsStationary (compactObj net) selectA selectBRed
        (ACFeasibleSet net) (DevRedFeasibleSet net K₁) ε
        (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) ∧
      (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)) ≤ C_proj / ε ^ 4 := by
  have hpair := prop8_step_pairs net K₁ hK₁ hΔ hT₀_nonneg hT₀_le hθ₀ hγ hCΔ_nn hΛ hCΔ hρ_curv
    w level θ x_in y_in u_in v_in lam_in hθ_def hy_in0 hy_mem hy_trapped hx_desc
    hlam_nonneg hlam_compl hlam_sum hstat_fst hvar_snd
  exact AugmentedLagrangian.biLevelAdmm_complexity_projected
    (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
    hθ₀ hγ hω_pos hω_lt hε_pos hε_le x_out y_out u_out v_out w level θ x_in y_in u_in v_in
    gC_in r_stop hlevel0 hlevel_step hθ_def hw hC_min hinv0 hx_in0 hx_mem hy_mem hgC hopt_x
    (fun k r ↦ (hpair k r).1) hu_step hv_step (fun k r ↦ (hpair k r).2)
    hL0 hout_eq hstop_sat hstop_min

/-- **Proposition 8 (`prop:outer_convergence`, bounded unprojected duals, `O(1/ε³)`)**:
total inner ADMM iteration bound `C_bd / ε³` to reach an `ε`-stationary point of the compact
separable DLR-ACOPF problem `(12)` when `‖w k + θ k • u_out (k + 1)‖ ≤ W`. -/
theorem prop8_outer_convergence_bounded_duals
    {Bus Gen Branch Line : Type*} {M : ℕ} [Fintype Bus] [Fintype Gen] [Fintype Branch]
    [Fintype Line] (net : ACOPFNetworkData Bus Gen Branch Line M) (K₁ : Line → ℝ)
    (hK₁ : ∀ l : Line, 0 < K₁ l) (hΔ : 0 ≤ net.Δ)
    (hT₀_nonneg : ∀ l : Line, 0 ≤ net.T₀ l) (hT₀_le : ∀ l : Line, net.T₀ l ≤ net.Tmax)
    {θ₀ γ ω W C_min L_upper ε C_Δ Λ : ℝ}
    (hθ₀ : 0 < θ₀) (hγ : 1 < γ) (hω_pos : 0 < ω) (hω_lt : ω < 1)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) (hCΔ_nn : 0 ≤ C_Δ) (hΛ : 0 ≤ Λ)
    (hCΔ : ∀ l : Line, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
      (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ) (hρ_curv : 2 * C_Δ * Λ ≤ 2 * θ₀)
    (x_out : ℕ → ExSpace Bus Gen Line M) (y_out : ℕ → EyRed Gen Line M)
    (u_out v_out w : ℕ → HSpace Gen Line M) (level : ℕ → ℕ) (θ : ℕ → ℝ)
    (x_in : ℕ → ℕ → ExSpace Bus Gen Line M) (y_in : ℕ → ℕ → EyRed Gen Line M)
    (u_in v_in : ℕ → ℕ → HSpace Gen Line M) (gC_in : ℕ → ℕ → ExSpace Bus Gen Line M)
    (lam_in : ℕ → ℕ → Line → Fin M → ℝ) (r_stop : ℕ → ℕ) (hlevel0 : level 0 = 0)
    (hlevel_step : ∀ k, level (k + 1) =
      if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1)
    (hθ_def : ∀ k, θ k = θ₀ * γ ^ level k)
    (hw : ∀ k, ‖w k‖ ≤ W) (hbounded : ∀ k, ‖w k + θ k • u_out (k + 1)‖ ≤ W)
    (hC_min : ∀ z ∈ ACFeasibleSet net, C_min ≤ compactObj net z)
    (hinv0 : ∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0)
    (hx_in0 : ∀ k, x_in k 0 ∈ ACFeasibleSet net) (hy_in0 : ∀ k, y_in k 0 ∈ DevRedFeasibleSet net K₁)
    (hx_mem : ∀ k r, x_in k (r + 1) ∈ ACFeasibleSet net)
    (hy_mem : ∀ k r, y_in k (r + 1) ∈ DevRedFeasibleSet net K₁)
    (hy_trapped : ∀ k r (l : Line), (y_in k r).fst l ∈ lineTrappedInputSet net K₁ l)
    (hgC : ∀ k r, HasGradientAt (compactObj net) (gC_in k (r + 1)) (x_in k (r + 1)))
    (hopt_x : ∀ k r, -(gC_in k (r + 1) + ContinuousLinearMap.adjoint
        (selectA : ExSpace Bus Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) • (selectA (x_in k (r + 1)) + selectBRed (y_in k r) + u_in k r))) ∈
      VariationalAnalysis.innerLimitingNormalCone (ACFeasibleSet net) (x_in k (r + 1)))
    (hx_desc : ∀ k r, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k r) (u_in k r) (v_in k r) ≤
      AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r))
    (hlam_nonneg : ∀ k r (l : Line) (t : Fin M), 0 ≤ lam_in k r l t)
    (hlam_compl : ∀ k r (l : Line) (t : Fin M),
      lam_in k r l t * (net.Tmax - lineMultiStepFlow net K₁ l t ((y_in k (r + 1)).fst l)) = 0)
    (hlam_sum : ∀ k r (l : Line), ∑ t : Fin M, lam_in k r l t ≤ Λ)
    (hstat_fst : ∀ k r (l : Line),
      (ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).fst l +
        ∑ t : Fin M, lam_in k r l t •
          gradient (lineMultiStepFlow net K₁ l t) ((y_in k (r + 1)).fst l) = 0)
    (hvar_snd : ∀ k r, ∀ q ∈ RmpFeasibleSetRed net,
      0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed Gen Line M →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).snd,
        q - (y_in k (r + 1)).snd⟫)
    (hu_step : ∀ k r, u_in k (r + 1) = AugmentedLagrangian.uUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed
      (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (v_in k r))
    (hv_step : ∀ k r, v_in k (r + 1) = AugmentedLagrangian.vUpdate
      (selectA : ExSpace Bus Gen Line M →L[ℝ] _) selectBRed
      (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k r))
    (hL0 : ∀ k, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
      (w k) (θ k) (2 * θ k) (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper)
    (hstop_sat : ∀ k, AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
      (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
      (w k) (θ k) (ε / 2) (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1)))
    (hstop_min : ∀ k r, r < r_stop k →
      ¬ AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
        (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
        (w k) (θ k) (ε / 2) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1))) :
    let C_in : ℝ := 1 / (2 * θ₀ ^ 2) + 8 * max
      (‖(selectBRed : EyRed Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
      (2 * ‖(selectA : ExSpace Bus Gen Line M →L[ℝ] HSpace Gen Line M)‖ ^ 2)
    let L_min : ℝ := C_min - W ^ 2 / (2 * θ₀)
    let K_step : ℝ := 2 + 4 * C_in * θ₀ * max (L_upper - L_min) 0
    let B_0 : ℝ := 1 + (Real.log (max (2 * ‖u_out 0‖) 1) + 1) / Real.log (1 / ω)
    let b : ℝ := 1 + Real.log γ / Real.log (1 / ω)
    let c : ℝ := Real.log γ / Real.log (1 / ω)
    let P_tot : ℝ := b / (γ - 1) + c * γ / (γ - 1) ^ 2 + 1
    let C_bd : ℝ := K_step * (B_0 + P_tot * max (4 * γ * W / θ₀) 1)
    ∃ K : ℕ, AugmentedLagrangian.IsTwoBlockEpsStationary (compactObj net) selectA selectBRed
        (ACFeasibleSet net) (DevRedFeasibleSet net K₁) ε
        (x_out (K + 1)) (y_out (K + 1)) (v_out (K + 1)) ∧
      (∑ k ∈ Finset.range (K + 1), (r_stop k + 1 : ℝ)) ≤ C_bd / ε ^ 3 := by
  have hpair := prop8_step_pairs net K₁ hK₁ hΔ hT₀_nonneg hT₀_le hθ₀ hγ hCΔ_nn hΛ hCΔ hρ_curv
    w level θ x_in y_in u_in v_in lam_in hθ_def hy_in0 hy_mem hy_trapped hx_desc
    hlam_nonneg hlam_compl hlam_sum hstat_fst hvar_snd
  exact AugmentedLagrangian.biLevelAdmm_complexity_bounded_duals
    (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
    hθ₀ hγ hω_pos hω_lt hε_pos hε_le x_out y_out u_out v_out w level θ x_in y_in u_in v_in
    gC_in r_stop hlevel0 hlevel_step hθ_def hw hbounded hC_min hinv0 hx_in0 hx_mem hy_mem hgC hopt_x
    (fun k r ↦ (hpair k r).1) hu_step hv_step (fun k r ↦ (hpair k r).2)
    hL0 hstop_sat hstop_min

end InnerAndOuterConvergence

/-! ### 6. Joint Non-Vacuity Witness -/

section NonVacuity

private noncomputable def constFin2 (c : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ c)

private noncomputable def constLine2 (c : ℝ) : TmpProdSpace (Fin 1) 2 :=
  WithLp.toLp 2 (fun _ ↦ constFin2 c)

private noncomputable def constGen2 (c : ℝ) : RmpProdSpace (Fin 1) 2 :=
  WithLp.toLp 2 (fun _ ↦ constFin2 c)

private noncomputable def convWitnessThermalParams : MultiPeriodLineThermalParams 2 where
  m := 1; c_p := 1; r := 1; D₀ := 1; eps := 1; sigma := 1 / Real.pi
  T_a := fun _ ↦ 1; q_s := fun _ ↦ 3; k_c := fun _ ↦ 5; k_c0 := fun _ ↦ 0
  hm := zero_lt_one; hc_p := zero_lt_one; hr := zero_lt_one
  hD₀ := zero_lt_one; heps := zero_lt_one; hsigma := one_div_pos.mpr Real.pi_pos

private noncomputable def convWitnessNet :
    ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2 where
  lineBranch := id; lineBranch_injective := Function.injective_id
  src := fun _ ↦ 0; dst := fun _ ↦ 1; genBus := fun _ ↦ 0
  G := fun _ ↦ -1; B := fun _ ↦ -1; G_bus := fun _ ↦ 1; B_bus := fun _ ↦ 1
  Gs := fun _ ↦ 0; Bs := fun _ ↦ 0
  P_D := ![fun _ ↦ 0, fun _ ↦ 2]; Q_D := ![fun _ ↦ 0, fun _ ↦ 0]
  Vmin := fun _ ↦ 1; Vmax := fun _ ↦ 3
  thetaMin := fun _ ↦ -(2 * Real.pi); thetaMax := fun _ ↦ 2 * Real.pi
  Pmin := fun _ ↦ 0; Pmax := fun _ ↦ 10; Qmin := fun _ ↦ -10; Qmax := fun _ ↦ 10
  P_rmp_neg := fun _ ↦ -1; P_rmp_pos := fun _ ↦ 1
  C_g := fun _ p ↦ (p - 3) ^ 2
  lineParams := fun _ ↦ convWitnessThermalParams; Δ := 1; T₀ := fun _ ↦ 2; Tmax := 2

private noncomputable def convWitnessXStar : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 :=
  WithLp.toLp 2
    (WithLp.toLp 2 (constLine2 2, constGen2 3),
     WithLp.toLp 2 (constGen2 (-1),
       WithLp.toLp 2 (WithLp.toLp 2 ![constFin2 2, constFin2 1],
         WithLp.toLp 2 (WithLp.toLp 2 ![constFin2 1, constFin2 1],
           WithLp.toLp 2 (constLine2 (-1), constLine2 (-1))))))

private noncomputable def convWitnessYStar : EyRed (Fin 1) (Fin 1) 2 :=
  WithLp.toLp 2 (constLine2 2, constGen2 3)

private noncomputable def convWitnessZPert : EyRed (Fin 1) (Fin 1) 2 :=
  WithLp.toLp 2 (constLine2 2, constGen2 2.5)

private lemma convWitness_xstar_mem : convWitnessXStar ∈ ACFeasibleSet convWitnessNet := by
  rw [mem_ACFeasibleSet_iff]
  intro t
  set xv := exSpaceToVars convWitnessXStar
  have hpG : ∀ g t, xv.pG g t = 3 := fun g t ↦ by
    obtain rfl : g = 0 := Fin.ext (by omega)
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_pG]; rfl
  have hqG : ∀ g t, xv.qG g t = -1 := fun g t ↦ by
    obtain rfl : g = 0 := Fin.ext (by omega)
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_qG]; rfl
  have he0 : ∀ t, xv.e 0 t = 2 := fun _ ↦ by
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_e]; rfl
  have he1 : ∀ t, xv.e 1 t = 1 := fun _ ↦ by
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_e]; rfl
  have hf : ∀ i t, xv.f i t = 1 := fun i t ↦ by
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_f]
    fin_cases i <;> rfl
  have hι : ∀ l t, xv.ι l t = 2 := fun l t ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_ι]; rfl
  have hIre : ∀ l t, xv.Ire l t = -1 := fun l t ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_Ire]; rfl
  have hIim : ∀ l t, xv.Iim l t = -1 := fun l t ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    rw [show xv = exSpaceToVars convWitnessXStar from rfl, exSpaceToVars_Iim]; rfl
  refine (isACFeasibleAt_iff convWitnessNet xv t).mpr
    ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun b ↦ ?_, fun g ↦ ?_, fun g ↦ ?_,
      fun l ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩
  · fin_cases i <;>
      simp [busRealNetGen_apply, ACOPFNetworkData.G_bar_apply, busNu_apply,
        busRealBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
        hpG, he0, he1, hf, convWitnessNet] <;> norm_num
  · fin_cases i <;>
      simp [busImagNetGen_apply, ACOPFNetworkData.B_bar_apply, busNu_apply,
        busImagBranchFlow_apply, branchCosPair_apply, branchSinPair_apply,
        hqG, he0, he1, hf, convWitnessNet] <;> norm_num
  · fin_cases i <;> simp [busNu_apply, he0, he1, hf, convWitnessNet] <;> norm_num
  · obtain rfl : b = 0 := Fin.ext (by omega)
    rw [busAngle_apply, busAngle_apply]
    change -(2 * Real.pi) ≤ Complex.arg ⟨xv.e 0 t, xv.f 0 t⟩ -
        Complex.arg ⟨xv.e 1 t, xv.f 1 t⟩ ∧
      Complex.arg ⟨xv.e 0 t, xv.f 0 t⟩ -
        Complex.arg ⟨xv.e 1 t, xv.f 1 t⟩ ≤ 2 * Real.pi
    have h0_lo := Complex.neg_pi_lt_arg ⟨xv.e 0 t, xv.f 0 t⟩
    have h0_hi := Complex.arg_le_pi ⟨xv.e 0 t, xv.f 0 t⟩
    have h1_lo := Complex.neg_pi_lt_arg ⟨xv.e 1 t, xv.f 1 t⟩
    have h1_hi := Complex.arg_le_pi ⟨xv.e 1 t, xv.f 1 t⟩
    exact ⟨by linarith, by linarith⟩
  · obtain rfl : g = 0 := Fin.ext (by omega)
    rw [hpG]; norm_num [convWitnessNet]
  · obtain rfl : g = 0 := Fin.ext (by omega)
    rw [hqG]; norm_num [convWitnessNet]
  · obtain rfl : l = 0 := Fin.ext (by omega)
    rw [hIre]
    change (-1 : ℝ) = (-1) * (xv.e 0 t - xv.e 1 t) - (-1) * (xv.f 0 t - xv.f 1 t)
    rw [he0, he1, hf, hf]; norm_num
  · obtain rfl : l = 0 := Fin.ext (by omega)
    rw [hIim]
    change (-1 : ℝ) = (-1) * (xv.f 0 t - xv.f 1 t) + (-1) * (xv.e 0 t - xv.e 1 t)
    rw [he0, he1, hf, hf]; norm_num
  · obtain rfl : l = 0 := Fin.ext (by omega)
    rw [hι, hIre, hIim]; norm_num

/-- Joint non-vacuity witness on a 2-bus, 1-generator, 1-line, 2-period DLR-ACOPF instance with
strictly positive physical parameters, nonzero selection operators, non-degenerate curvature and
LICQ on the temperature block, and explicit sequences simultaneously satisfying every hypothesis of
`prop6_sufficient_descent`, `prop7_inner_convergence`, `prop8_outer_convergence_projected`, and
`prop8_outer_convergence_bounded_duals` (plus a distinct perturbed iterate `z ≠ y'` demonstrating
strictly positive `y`-descent). -/
theorem exists_nonvacuous_convergence_witness :
    ∃ (net : ACOPFNetworkData (Fin 2) (Fin 1) (Fin 1) (Fin 1) 2)
      (K₁ : Fin 1 → ℝ) (θ₀ γ ω W C_min L_upper C_Δ Λ : ℝ)
      (x_out : ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2) (y_out : ℕ → EyRed (Fin 1) (Fin 1) 2)
      (u_out v_out w : ℕ → HSpace (Fin 1) (Fin 1) 2) (level : ℕ → ℕ) (θ : ℕ → ℝ)
      (x_in : ℕ → ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2)
      (y_in : ℕ → ℕ → EyRed (Fin 1) (Fin 1) 2)
      (u_in v_in : ℕ → ℕ → HSpace (Fin 1) (Fin 1) 2)
      (gC_in : ℕ → ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2)
      (lam_in : ℕ → ℕ → Fin 1 → Fin 2 → ℝ) (r_stop : ℕ → ℕ) (z : EyRed (Fin 1) (Fin 1) 2),
      (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] HSpace (Fin 1) (Fin 1) 2) ≠ 0 ∧
      (selectBRed : EyRed (Fin 1) (Fin 1) 2 →L[ℝ] HSpace (Fin 1) (Fin 1) 2) ≠ 0 ∧
      0 < net.Δ ∧
      (∀ l : Fin 1, 0 < lineR' (net.lineParams l) ∧ 0 < K₁ l ∧
        (∀ t : Fin 2, ((net.lineParams l).periodParams t).K₁ = K₁ l)) ∧
      (∀ l : Fin 1, 0 ≤ net.T₀ l ∧ net.T₀ l ≤ net.Tmax) ∧
      0 < C_Δ ∧ 0 < Λ ∧ 0 < W ∧ 0 < θ₀ ∧ 1 < γ ∧ 0 < ω ∧ ω < 1 ∧
      (∀ l : Fin 1, sharpCDelta (lineK₄ (net.lineParams l)) (K₁ l)
        (lineR' (net.lineParams l)) net.Δ net.Tmax ≤ C_Δ) ∧
      2 * C_Δ * Λ ≤ 2 * θ₀ ∧
      (∀ l : Fin 1,
        (tmpNonlinearProgram (fun _ ↦ (0 : ℝ))
          (lineK₄ (net.lineParams l)) (K₁ l) (lineR' (net.lineParams l))
          net.Δ (lineK₀Seq (net.lineParams l)) (net.T₀ l) net.Tmax).HasLICQ
          ((y_out 0).fst l)) ∧
      z ∈ DevRedFeasibleSet net K₁ ∧ (∀ l : Fin 1, z.fst l ∈ lineTrappedInputSet net K₁ l) ∧
      selectBRed z ≠ selectBRed (y_out 0) ∧ level 0 = 0 ∧
      (∀ k, level (k + 1) =
        if ‖u_out (k + 1)‖ ≤ ω * ‖u_out k‖ then level k else level k + 1) ∧
      (∀ k, θ k = θ₀ * γ ^ level k) ∧
      (∀ k, ‖w k‖ ≤ W) ∧ (∀ k, ‖w k + θ k • u_out (k + 1)‖ ≤ W) ∧
      (∀ x ∈ ACFeasibleSet net, C_min ≤ compactObj net x) ∧
      (∀ k, w k + θ k • u_in k 0 + v_in k 0 = 0) ∧
      (∀ k, x_in k 0 ∈ ACFeasibleSet net) ∧ (∀ k, y_in k 0 ∈ DevRedFeasibleSet net K₁) ∧
      (∀ k r, x_in k (r + 1) ∈ ACFeasibleSet net) ∧
      (∀ k r, y_in k (r + 1) ∈ DevRedFeasibleSet net K₁) ∧
      (∀ k r (l : Fin 1), (y_in k r).fst l ∈ lineTrappedInputSet net K₁ l) ∧
      (∀ k r, HasGradientAt (compactObj net) (gC_in k (r + 1)) (x_in k (r + 1))) ∧
      (∀ k r, -(gC_in k (r + 1) + ContinuousLinearMap.adjoint
          (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] _)
          (v_in k r + (2 * θ k) •
            (selectA (x_in k (r + 1)) + selectBRed (y_in k r) + u_in k r))) ∈
        VariationalAnalysis.innerLimitingNormalCone (ACFeasibleSet net) (x_in k (r + 1))) ∧
      (∀ k r, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k r) (u_in k r) (v_in k r) ≤
        AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
          (w k) (θ k) (2 * θ k) (x_in k r) (y_in k r) (u_in k r) (v_in k r)) ∧
      (∀ k r (l : Fin 1) (t : Fin 2), 0 ≤ lam_in k r l t) ∧
      (∀ k r (l : Fin 1) (t : Fin 2),
        lam_in k r l t * (net.Tmax - lineMultiStepFlow net K₁ l t ((y_in k (r + 1)).fst l)) = 0) ∧
      (∀ k r (l : Fin 1), ∑ t : Fin 2, lam_in k r l t ≤ Λ) ∧
      (∀ k r (l : Fin 1),
        (ContinuousLinearMap.adjoint (selectBRed : EyRed (Fin 1) (Fin 1) 2 →L[ℝ] _)
          (v_in k r + (2 * θ k) •
            (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).fst l +
          ∑ t : Fin 2, lam_in k r l t •
            gradient (lineMultiStepFlow net K₁ l t) ((y_in k (r + 1)).fst l) = 0) ∧
      (∀ k r, ∀ q ∈ RmpFeasibleSetRed net,
        0 ≤ ⟪(ContinuousLinearMap.adjoint (selectBRed : EyRed (Fin 1) (Fin 1) 2 →L[ℝ] _)
          (v_in k r + (2 * θ k) •
            (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r))).snd,
          q - (y_in k (r + 1)).snd⟫) ∧
      (∀ k r, u_in k (r + 1) = AugmentedLagrangian.uUpdate
        (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] _) selectBRed
        (w k) (θ k) (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (v_in k r)) ∧
      (∀ k r, v_in k (r + 1) = AugmentedLagrangian.vUpdate
        (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] _) selectBRed
        (2 * θ k) (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k r)) ∧
      (∀ k, AugmentedLagrangian.threeBlockAugLag (compactObj net) selectA selectBRed
        (w k) (θ k) (2 * θ k) (x_in k 0) (y_in k 0) (u_in k 0) (v_in k 0) ≤ L_upper) ∧
      (∀ k, x_out (k + 1) = x_in k (r_stop k + 1) ∧ y_out (k + 1) = y_in k (r_stop k + 1) ∧
        u_out (k + 1) = u_in k (r_stop k + 1) ∧ v_out (k + 1) = v_in k (r_stop k + 1)) ∧
      (∀ ε ∈ Set.Ioc (0 : ℝ) 1,
        (∀ k, AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
          (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
          (w k) (θ k) (ε / 2)
          (x_out (k + 1)) (y_out (k + 1)) (u_out (k + 1)) (v_out (k + 1))) ∧
        (∀ k r, r < r_stop k →
          ¬ AugmentedLagrangian.IsThreeBlockAugLagEpsStationary
            (compactObj net) selectA selectBRed (ACFeasibleSet net) (DevRedFeasibleSet net K₁)
            (w k) (θ k) (ε / 2)
            (x_in k (r + 1)) (y_in k (r + 1)) (u_in k (r + 1)) (v_in k (r + 1)))) ∧
      (selectA (x_out 0) + selectBRed (y_out 0) = 0 ∧
        selectA (x_out 0) ≠ 0 ∧ selectBRed (y_out 0) ≠ 0) := by
  let xstar := convWitnessXStar; let ystar := convWitnessYStar; let zpert := convWitnessZPert
  let K₁ : Fin 1 → ℝ := fun _ ↦ 5
  have hK₄_eq : lineK₄ convWitnessThermalParams = 1 := by
    rw [lineK₄_def]; dsimp [convWitnessThermalParams]; field_simp [Real.pi_ne_zero]
  have hr'_eq : lineR' convWitnessThermalParams = 1 := by
    rw [lineR'_def]; norm_num [convWitnessThermalParams]
  have hK₀'_eq : ∀ k : ℕ, k < 2 → lineK₀Seq convWitnessThermalParams k = 4 := fun k hk ↦ by
    rw [lineK₀Seq_def]
    simp only [dite_eq_left hk, MultiPeriodLineThermalParams.periodParams_K₀']
    have hpi : Real.pi * 1 * 1 * (1 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    dsimp [convWitnessThermalParams]; rw [one_pow, mul_one, hpi]; norm_num
  have hK₁_eq : ∀ (l : Fin 1) (t : Fin 2),
      ((convWitnessNet.lineParams l).periodParams t).K₁ = K₁ l := fun l t ↦ by
    obtain rfl : l = 0 := Fin.ext (by omega)
    rw [MultiPeriodLineThermalParams.periodParams_K₁]
    norm_num [convWitnessNet, convWitnessThermalParams, K₁]
  let C_Δ : ℝ := sharpCDelta 1 5 1 1 2
  let Λ : ℝ := 1; let θ₀ : ℝ := C_Δ + 1; let γ : ℝ := 2; let ω : ℝ := 1 / 2
  let W : ℝ := 1; let C_min : ℝ := 0; let L_upper : ℝ := 0
  have hCΔ_pos : 0 < C_Δ := by
    dsimp only [C_Δ]
    rw [sharpCDelta_def, ODE.quarticSharpUniformHessianBound_def, ODE.quarticSharpHessianBound_def]
    have hsub : 0 < 1 - Real.exp (-(5 : ℝ) * 1) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    positivity
  have hAC_mem : xstar ∈ ACFeasibleSet convWitnessNet := convWitness_xstar_mem
  have hy_trapped : ∀ l : Fin 1, ystar.fst l ∈ lineTrappedInputSet convWitnessNet K₁ l := by
    intro l t; obtain rfl : l = 0 := Fin.ext (by omega)
    dsimp [convWitnessNet, K₁]; rw [hK₄_eq, hr'_eq, hK₀'_eq t.1 t.isLt]
    have hy0 : ystar.fst 0 t = 2 := rfl
    rw [hy0]; norm_num
  have hz_trapped : ∀ l : Fin 1, zpert.fst l ∈ lineTrappedInputSet convWitnessNet K₁ l :=
    fun l t ↦ hy_trapped l t
  have hy_mem : ystar ∈ DevRedFeasibleSet convWitnessNet K₁ := by
    rw [mem_DevRedFeasibleSet_iff]
    refine ⟨fun l t ↦ ?_, fun g ↦ (mem_DevRmpSet_iff _ _ _).mpr fun t ht ↦ ?_⟩
    · dsimp only [lineMultiStepFlow]; rw [multiStepFlow_apply]
      exact (ODE.quarticTrajectoryAt_mem_Icc t (lineK₄_pos _) (by norm_num [convWitnessNet])
        (by norm_num [convWitnessNet]) (by norm_num [convWitnessNet]) (hy_trapped l)).2
    · fin_cases t
      · exact absurd ht (by decide)
      · norm_num [ystar, convWitnessYStar, constGen2, constFin2, convWitnessNet]
  have hz_mem : zpert ∈ DevRedFeasibleSet convWitnessNet K₁ := by
    rw [mem_DevRedFeasibleSet_iff]
    refine ⟨fun l t ↦ ?_, fun g ↦ (mem_DevRmpSet_iff _ _ _).mpr fun t ht ↦ ?_⟩
    · dsimp only [lineMultiStepFlow]; rw [multiStepFlow_apply]
      exact (ODE.quarticTrajectoryAt_mem_Icc t (lineK₄_pos _) (by norm_num [convWitnessNet])
        (by norm_num [convWitnessNet]) (by norm_num [convWitnessNet]) (hz_trapped l)).2
    · fin_cases t
      · exact absurd ht (by decide)
      · norm_num [zpert, convWitnessZPert, constGen2, constFin2, convWitnessNet]
  have hcons : selectA xstar + selectBRed ystar = 0 := by
    rw [selectA_apply, selectBRed_apply, neg_add_eq_zero]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
    · exact PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
  have hBy_ne : selectBRed ystar ≠ 0 := by
    intro h0
    have hcoord : ystar.fst 0 0 = 0 := by
      have h := congrFun (congrArg (fun p : HSpace (Fin 1) (Fin 1) 2 ↦ (p.fst 0).ofLp) h0) 0
      simpa [selectBRed_apply] using h
    have hy2 : ystar.fst 0 0 = 2 := rfl
    linarith
  have hAx_ne : selectA xstar ≠ 0 := fun h0 ↦
    hBy_ne (by have h1 := hcons; rwa [h0, zero_add] at h1)
  have hA_ne :
      (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] HSpace (Fin 1) (Fin 1) 2) ≠ 0 :=
    fun h0 ↦ hAx_ne (by rw [h0]; rfl)
  have hB_ne :
      (selectBRed : EyRed (Fin 1) (Fin 1) 2 →L[ℝ] HSpace (Fin 1) (Fin 1) 2) ≠ 0 :=
    fun h0 ↦ hBy_ne (by rw [h0]; rfl)
  have hz_ne_y : selectBRed zpert ≠ selectBRed ystar := by
    intro h0
    have h := congrFun (congrArg (fun p : HSpace (Fin 1) (Fin 1) 2 ↦ (p.snd 0).ofLp) h0) 0
    simp only [selectBRed_apply] at h
    have h1 : zpert.snd 0 0 = 2.5 := rfl; have h2 : ystar.snd 0 0 = 3 := rfl
    linarith
  have hgC : HasGradientAt (compactObj convWitnessNet) 0 xstar := by
    have h0 := hasGradientAt_compactObj convWitnessNet xstar (fun _ _ ↦ 0) fun g t ↦ by
      have hp3 : (xstar.fst.snd g) t = 3 := rfl
      rw [hp3]
      have hd := ((hasDerivAt_id (3 : ℝ)).sub_const 3).pow 2
      change HasDerivAt (fun p : ℝ ↦ (p - 3) ^ 2) _ 3 at hd
      have hfn : convWitnessNet.C_g g = fun p : ℝ ↦ (p - 3) ^ 2 := rfl
      rw [hfn]
      exact hd.congr_deriv (by norm_num)
    have hvec0 : (WithLp.toLp 2 (WithLp.toLp 2 ((0 : TmpProdSpace (Fin 1) 2),
        WithLp.toLp 2 (fun _ : Fin 1 ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ (0 : ℝ)))),
        (0 : ExAuxSpace (Fin 2) (Fin 1) (Fin 1) 2)) :
        ExSpace (Fin 2) (Fin 1) (Fin 1) 2) = 0 := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
      refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
      exact PiLp.ext fun _ ↦ PiLp.ext fun _ ↦ rfl
    rwa [hvec0] at h0
  have hobj_xstar : compactObj convWitnessNet xstar = 0 := by
    rw [compactObj_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have hx0 : (xstar.fst.snd 0) 0 = 3 := rfl; have hx1 : (xstar.fst.snd 0) 1 = 3 := rfl
    dsimp [convWitnessNet]
    rw [hx0, hx1]; norm_num
  let x_out : ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2 := fun _ ↦ xstar
  let y_out : ℕ → EyRed (Fin 1) (Fin 1) 2 := fun _ ↦ ystar
  let u_out : ℕ → HSpace (Fin 1) (Fin 1) 2 := fun _ ↦ 0
  let v_out : ℕ → HSpace (Fin 1) (Fin 1) 2 := fun _ ↦ 0
  let w : ℕ → HSpace (Fin 1) (Fin 1) 2 := fun _ ↦ 0
  let level : ℕ → ℕ := fun _ ↦ 0; let θ : ℕ → ℝ := fun k ↦ θ₀ * γ ^ level k
  let x_in : ℕ → ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2 := fun _ _ ↦ xstar
  let y_in : ℕ → ℕ → EyRed (Fin 1) (Fin 1) 2 := fun _ _ ↦ ystar
  let u_in : ℕ → ℕ → HSpace (Fin 1) (Fin 1) 2 := fun _ _ ↦ 0
  let v_in : ℕ → ℕ → HSpace (Fin 1) (Fin 1) 2 := fun _ _ ↦ 0
  let gC_in : ℕ → ℕ → ExSpace (Fin 2) (Fin 1) (Fin 1) 2 := fun _ _ ↦ 0
  let lam_in : ℕ → ℕ → Fin 1 → Fin 2 → ℝ := fun _ _ _ _ ↦ 0
  let r_stop : ℕ → ℕ := fun _ ↦ 0
  refine ⟨convWitnessNet, K₁, θ₀, γ, ω, W, C_min, L_upper, C_Δ, Λ,
    x_out, y_out, u_out, v_out, w, level, θ, x_in, y_in, u_in, v_in, gC_in, lam_in, r_stop,
    zpert, hA_ne, hB_ne, by norm_num [convWitnessNet],
    fun l ↦ ⟨lineR'_pos _, by norm_num [K₁], hK₁_eq l⟩,
    fun l ↦ ⟨by norm_num [convWitnessNet], by norm_num [convWitnessNet]⟩,
    hCΔ_pos, by norm_num [Λ], by norm_num [W], by linarith, by norm_num [γ],
    by norm_num [ω], by norm_num [ω], fun l ↦ ?_, by dsimp only [Λ, θ₀]; linarith,
    fun l ↦ tmpBlock_hasLICQ _ _ _ _ _ _ _ _ (lineR'_pos _) (by norm_num [convWitnessNet])
      (lineK₄_pos _) (by norm_num [convWitnessNet])
      (ODE.quarticTrappedInputSet_subset_pos _ _ _ _ _ _ (hy_trapped l)),
    hz_mem, hz_trapped, hz_ne_y, rfl, ?_, fun _ ↦ rfl,
    fun _ ↦ by norm_num [w, W], fun _ ↦ by simp [w, u_out, W],
    fun x _ ↦ ?_, fun _ ↦ by simp [w, u_in, v_in],
    fun _ ↦ hAC_mem, fun _ ↦ hy_mem, fun _ _ ↦ hAC_mem, fun _ _ ↦ hy_mem,
    fun _ _ l ↦ hy_trapped l, fun _ _ ↦ hgC, ?_, fun _ _ ↦ le_rfl,
    fun _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [lam_in], fun _ _ _ ↦ by norm_num [lam_in],
    ?_, ?_,
    fun _ _ ↦ by simp [u_in, x_in, y_in, v_in, w, hcons],
    fun _ _ ↦ by simp [v_in, x_in, y_in, u_in, hcons],
    ?_, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, ?_, ⟨hcons, hAx_ne, hBy_ne⟩⟩
  · obtain rfl : l = 0 := Fin.ext (by omega)
    dsimp [convWitnessNet, K₁, C_Δ]; rw [hK₄_eq, hr'_eq]
  · intro k; simp only [level, u_out, norm_zero, mul_zero, le_refl, ↓reduceIte]
  · rw [compactObj_apply]
    exact Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun g _ ↦ by
      dsimp [convWitnessNet]; positivity
  · intro k r
    have h0 : -(gC_in k (r + 1) + ContinuousLinearMap.adjoint
        (selectA : ExSpace (Fin 2) (Fin 1) (Fin 1) 2 →L[ℝ] _)
        (v_in k r + (2 * θ k) •
          (selectA (x_in k (r + 1)) + selectBRed (y_in k r) + u_in k r))) = 0 := by
      simp [gC_in, v_in, x_in, y_in, u_in, hcons]
    rw [h0]
    exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hAC_mem)
  · intro k r l; simp [v_in, x_in, y_in, u_in, hcons, lam_in]
  · intro k r q _
    have hvec : v_in k r + (2 * θ k) •
        (selectA (x_in k (r + 1)) + selectBRed (y_in k (r + 1)) + u_in k r) = 0 := by
      simp [v_in, x_in, y_in, u_in, hcons]
    rw [hvec, map_zero]; simp
  · intro k
    have hres : selectA (x_in k 0) + selectBRed (y_in k 0) + u_in k 0 = 0 := by
      simp [x_in, y_in, u_in, hcons]
    rw [AugmentedLagrangian.threeBlockAugLag_eq_add_of_eq _ _ _ _ _ _ hres]
    have hx : x_in k 0 = xstar := rfl
    have hu : u_in k 0 = 0 := rfl
    have hw0 : w k = 0 := rfl
    rw [hx, hu, hw0, hobj_xstar]
    norm_num [L_upper]
  · intro ε hε
    refine ⟨fun k ↦ ?_, fun k r hr ↦ absurd hr (Nat.not_lt_zero r)⟩
    rw [AugmentedLagrangian.isThreeBlockAugLagEpsStationary_iff_hasGradientAt hgC]
    refine ⟨hAC_mem, hy_mem, by simp [w, θ, u_out, v_out], 0, 0, 0,
      by simp [y_out, u_out, hcons], ?_, ?_,
      norm_zero.le.trans (half_pos hε.1).le, norm_zero.le.trans (half_pos hε.1).le,
      norm_zero.le.trans (half_pos hε.1).le⟩
    · simp only [v_out, map_zero, sub_zero]
      exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hy_mem)
    · simp only [v_out, map_zero, add_zero, sub_zero]
      exact VariationalAnalysis.innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
        (VariationalAnalysis.zero_mem_innerFrechetNormalCone_iff.mpr hAC_mem)

end NonVacuity

end Papers.arxiv_2510_10832

end
