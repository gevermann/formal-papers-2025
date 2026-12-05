module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Evren M. Turan, Stefano Moret, André Bardow, "ORACLE: A rigorous metric and method to explore all
near-optimal designs for energy systems", arXiv:2509.26452 (2025-11-19),
https://arxiv.org/abs/2509.26452. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2509_26452.FormulationDefs
public import Papers.arxiv_2509_26452.OuterApproxMGA

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Papers.arxiv_2509_26452.NearOptimalSpace

/-!
# Parametric Total-Cost Value Function and Second Outer-Approximation Cut

Formalization of Appendix B.4.2 (`subsec: double-cut-OA`, `\eqref{eq: total-cost-cut-prob}`,
`\eqref{eq: linear-value-approx}`, lines 599–624) of ORACLE:
1. Convexity of the epigraph of the parametric optimal cost function
   $v_f^*(z) = \inf \{c^\top x \mid S x = z,\; A x \le b,\; F x = d\}$ (`paramCostEReal`).
2. Weak and unconditional LP strong duality for $v_f^*(z_f^*)$, constructing dual multipliers
   $(\lambda_S^*, \lambda_A^*, \eta_F^*)$ with
   $c - S^\top \lambda_S^* + A^\top \lambda_A^* + F^\top \eta_F^* = 0$ and
   $\lambda_S^{*\top} z_f^* - \lambda_A^{*\top} b - \eta_F^{*\top} d = v_f^*(z_f^*)$.
3. Global affine under-estimation $\hat{v}_f^*(z) = v_f^*(z_f^*) + \lambda_S^{*\top}(z - z_f^*) \le
   v_f^*(z)$ and validity of the second outer-approximation cut
   $\lambda_S^{*\top}(z - z_f^*) \le v^*(1 + \varepsilon) - v_f^*(z_f^*)$ on
   $\mathcal{Z}_\varepsilon$.
4. Budget-only infeasibility theorem (lines 621–623): when every $z$ in a convex domain $U$ is
   LP-feasible once the budget constraint is omitted and $z_{\mathcal{O}}^* \in U \setminus
   \mathcal{Z}_\varepsilon$, any closest near-optimal point $z_f^*$ in $\mathrm{PiLp}\,p$
   ($1 \le p \le \infty$) saturates the budget $c^\top x_f^* = v^*(1 + \varepsilon)$ and is
   immediately optimal for the parametric cost LP at $z_f^*$, together with a concrete 2D
   benchmark witness.

## Main declarations

- **Parametric cost value function and duality**:
  `Papers.«arxiv-2509.26452».paramCostEReal_le_coe`,
  `Papers.«arxiv-2509.26452».convex_epigraph_paramCostEReal`,
  `Papers.«arxiv-2509.26452».paramCost_weak_duality`,
  `Papers.«arxiv-2509.26452».exists_paramCostDual_optimal`.
- **Global affine under-estimator and second OA cut**:
  `Papers.«arxiv-2509.26452».affineUnderEstimator_le_paramCostEReal`,
  `Papers.«arxiv-2509.26452».affineUnderEstimator_le_budget_of_mem_projectedNearOptimalSet`,
  `Papers.«arxiv-2509.26452».projectedNearOptimalSet_subset_outerApprox_appendCut_paramCost`.
- **Budget-only infeasibility cost-optimality transfer and benchmark witness**:
  `Papers.«arxiv-2509.26452».budget_only_infeasible_closest_is_paramCost_optimal`,
  `Papers.«arxiv-2509.26452».benchmarkEnergyLP_paramCost_cut_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26452`, 2025-11-19),
Appendix B.4.2 (`\label{subsec: double-cut-OA}`, lines 599–624):
- `\eqref{eq: total-cost-cut-prob}`: `paramCostEReal_le_coe`,
  `convex_epigraph_paramCostEReal`, `paramCost_weak_duality`, `exists_paramCostDual_optimal`.
- `\eqref{eq: linear-value-approx}`: `affineUnderEstimator_le_paramCostEReal`,
  `affineUnderEstimator_le_budget_of_mem_projectedNearOptimalSet`,
  `projectedNearOptimalSet_subset_outerApprox_appendCut_paramCost`.
- Lines 621–623 (budget-only infeasibility remark):
  `budget_only_infeasible_closest_is_paramCost_optimal`,
  `benchmarkEnergyLP_paramCost_cut_witness`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2509_26452

/-! ### 1. Parametric Optimal Cost Function and Epigraph Convexity -/

section ParametricCostConvexity

/-- Upper bound for `paramCostEReal`: any feasible `x` with `S *ᵥ x = z` satisfies
`paramCostEReal P S z ≤ (P.cost ⬝ᵥ x : EReal)`. -/
theorem paramCostEReal_le_coe {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {z : Fin n_z → ℝ} {x : Fin n_x → ℝ}
    (hSx : S *ᵥ x = z) (hx : P.IsFeasible x) :
    paramCostEReal P S z ≤ ((P.cost ⬝ᵥ x : ℝ) : EReal) := by
  rw [paramCostEReal_def]
  exact sInf_le ⟨x, ⟨hSx, hx⟩, rfl⟩

/-- **Convexity of the parametric cost value function (`Appendix B.4.2`)**: the epigraph
`{(z, r) : (Fin n_z → ℝ) × ℝ | paramCostEReal P S z ≤ (r : EReal)}` of `paramCostEReal P S` is
convex. -/
theorem convex_epigraph_paramCostEReal {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) :
    Convex ℝ {p : (Fin n_z → ℝ) × ℝ | paramCostEReal P S p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨z₁, r₁⟩ hr₁ ⟨z₂, r₂⟩ hr₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, paramCostEReal_def] at hr₁ hr₂ ⊢
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  rcases c with _ | _ | c
  · exact absurd hc not_lt_bot
  · exact le_top
  · change ((a • (z₁, r₁) + b • (z₂, r₂)).2 : EReal) < (c : EReal) at hc
    rw [EReal.coe_lt_coe_iff] at hc
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hc
    set δ : ℝ := (c - (a * r₁ + b * r₂)) / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      linarith
    have hr₁_lt : sInf ((fun x : Fin n_x → ℝ ↦ ((P.cost ⬝ᵥ x : ℝ) : EReal)) ''
        {x | S *ᵥ x = z₁ ∧ P.IsFeasible x}) < ((r₁ + δ : ℝ) : EReal) :=
      hr₁.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    have hr₂_lt : sInf ((fun x : Fin n_x → ℝ ↦ ((P.cost ⬝ᵥ x : ℝ) : EReal)) ''
        {x | S *ᵥ x = z₂ ∧ P.IsFeasible x}) < ((r₂ + δ : ℝ) : EReal) :=
      hr₂.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    obtain ⟨_, ⟨x₁, ⟨hSx₁, hx₁⟩, rfl⟩, hx₁_lt⟩ := sInf_lt_iff.mp hr₁_lt
    obtain ⟨_, ⟨x₂, ⟨hSx₂, hx₂⟩, rfl⟩, hx₂_lt⟩ := sInf_lt_iff.mp hr₂_lt
    rw [EReal.coe_lt_coe_iff] at hx₁_lt hx₂_lt
    let x : Fin n_x → ℝ := a • x₁ + b • x₂
    have hSx : S *ᵥ x = a • z₁ + b • z₂ := by
      dsimp [x]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hSx₁, hSx₂]
    have hx : P.IsFeasible x :=
      P.convex_feasibleSet hx₁ hx₂ ha hb hab
    have hcost_le : P.cost ⬝ᵥ x ≤ c := by
      have hcomb : P.cost ⬝ᵥ x = a * (P.cost ⬝ᵥ x₁) + b * (P.cost ⬝ᵥ x₂) := by
        dsimp [x]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have ha_mul : a * (P.cost ⬝ᵥ x₁) ≤ a * (r₁ + δ) :=
        mul_le_mul_of_nonneg_left hx₁_lt.le ha
      have hb_mul : b * (P.cost ⬝ᵥ x₂) ≤ b * (r₂ + δ) :=
        mul_le_mul_of_nonneg_left hx₂_lt.le hb
      have hδ_sum : a * δ + b * δ = δ := by
        calc
          a * δ + b * δ = (a + b) * δ := by ring
          _ = δ := by rw [hab, one_mul]
      have hδ_def : δ = (c - (a * r₁ + b * r₂)) / 2 := rfl
      linarith
    have hmem :
        ((P.cost ⬝ᵥ x : ℝ) : EReal) ∈
          (fun x : Fin n_x → ℝ ↦ ((P.cost ⬝ᵥ x : ℝ) : EReal)) ''
            {x | S *ᵥ x = (a • (z₁, r₁) + b • (z₂, r₂)).1 ∧ P.IsFeasible x} :=
      ⟨x, ⟨hSx, hx⟩, rfl⟩
    exact (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr hcost_le)

end ParametricCostConvexity

/-! ### 2. Weak & Strong Duality, Global Affine Under-Estimator, and Second OA Cut -/

section ParametricCostDualityAndCut

/-- **Weak duality for the parametric cost LP**: if `paramCostDualFeasible P S lamS lamA etaF`
holds ($\lambda_A \ge 0$ and $c - S^\top \lambda_S + A^\top \lambda_A + F^\top \eta_F = 0$), then
for every $z \in \mathbb{R}^{n_z}$,
$\lambda_S^\top z - \lambda_A^\top b - \eta_F^\top d \le v_f^*(z)$ in `EReal`. -/
theorem paramCost_weak_duality {n_x n_i n_e n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {lamS : Fin n_z → ℝ} {lamA : Fin n_i → ℝ}
    {etaF : Fin n_e → ℝ} (hdual : paramCostDualFeasible P S lamS lamA etaF)
    (z : Fin n_z → ℝ) :
    ((lamS ⬝ᵥ z - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs : ℝ) : EReal) ≤
      paramCostEReal P S z := by
  rw [paramCostEReal_def]
  refine le_sInf ?_
  rintro _ ⟨x, ⟨hSx, hx⟩, rfl⟩
  rw [EReal.coe_le_coe_iff]
  obtain ⟨hlamA, hstat⟩ := paramCostDualFeasible_iff.mp hdual
  obtain ⟨hineq, heq⟩ := (LinearProgram.isFeasible_iff P).mp hx
  have hcost_eq : P.cost = Sᵀ *ᵥ lamS - P.ineqMatᵀ *ᵥ lamA - P.eqMatᵀ *ᵥ etaF := by
    have h1 : P.cost - Sᵀ *ᵥ lamS + P.ineqMatᵀ *ᵥ lamA + P.eqMatᵀ *ᵥ etaF = 0 := hstat
    ext j
    have hj := congrFun h1 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
    linarith
  have hS_dot : (Sᵀ *ᵥ lamS) ⬝ᵥ x = lamS ⬝ᵥ (S *ᵥ x) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  have hA_dot : (P.ineqMatᵀ *ᵥ lamA) ⬝ᵥ x = lamA ⬝ᵥ (P.ineqMat *ᵥ x) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  have hF_dot : (P.eqMatᵀ *ᵥ etaF) ⬝ᵥ x = etaF ⬝ᵥ (P.eqMat *ᵥ x) := by
    rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]
  have hid :
      P.cost ⬝ᵥ x =
        (lamS ⬝ᵥ z - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs) +
          lamA ⬝ᵥ (P.ineqRhs - P.ineqMat *ᵥ x) := by
    rw [hcost_eq, sub_dotProduct, sub_dotProduct, dotProduct_sub, hS_dot, hA_dot, hF_dot, hSx, heq]
    ring
  have hslack_nonneg : 0 ≤ lamA ⬝ᵥ (P.ineqRhs - P.ineqMat *ᵥ x) := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hlamA i) (sub_nonneg.mpr (hineq i))
  linarith

private abbrev ParamCostRowIdx (n_i n_z n_e : ℕ) :=
  Fin n_i ⊕ ((Fin n_z ⊕ Fin n_z) ⊕ (Fin n_e ⊕ Fin n_e))

private def paramCostPrimalMatrix {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ) :
    Matrix (ParamCostRowIdx n_i n_z n_e) (Fin n_x) ℝ :=
  Matrix.fromRows (-P.ineqMat)
    (Matrix.fromRows (Matrix.fromRows (-S) S) (Matrix.fromRows (-P.eqMat) P.eqMat))

private def paramCostPrimalRhs {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (zF : Fin n_z → ℝ) :
    ParamCostRowIdx n_i n_z n_e → ℝ :=
  Sum.elim (-P.ineqRhs)
    (Sum.elim (Sum.elim (-zF) zF) (Sum.elim (-P.eqRhs) P.eqRhs))

private lemma paramCostPrimalFeasible_iff {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (zF : Fin n_z → ℝ) (x : Fin n_x → ℝ) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible (paramCostPrimalMatrix P S)
        (paramCostPrimalRhs P zF) x ↔
      S *ᵥ x = zF ∧ P.IsFeasible x := by
  rw [paramCostPrimalMatrix, paramCostPrimalRhs,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff,
    LinearProgram.isFeasible_iff]
  simp only [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff, Matrix.neg_mulVec,
    Pi.neg_apply, neg_le_neg_iff]
  constructor
  · rintro ⟨hineq, ⟨hS1, hS2⟩, ⟨hF1, hF2⟩⟩
    exact ⟨funext fun j ↦ le_antisymm (hS1 j) (hS2 j),
      ⟨hineq, funext fun i ↦ le_antisymm (hF1 i) (hF2 i)⟩⟩
  · rintro ⟨hSx, ⟨hineq, heq⟩⟩
    exact ⟨hineq, ⟨fun j ↦ (congrFun hSx j).le, fun j ↦ (congrFun hSx j).ge⟩,
      ⟨fun i ↦ (congrFun heq i).le, fun i ↦ (congrFun heq i).ge⟩⟩

/-- **Unconditional LP strong duality for the parametric cost subproblem (`Appendix B.4.2`)**:
whenever $x^*$ is optimal for $v_f^*(z_f^*)$ (i.e. $S x^* = z_f^*$, $P.\mathrm{IsFeasible}\,x^*$,
and $c^\top x^* \le c^\top x'$ for all feasible $x'$ with $S x' = z_f^*$), there exist dual
multipliers $(\lambda_S^*, \lambda_A^*, \eta_F^*)$ satisfying `paramCostDualFeasible` and
$\lambda_S^{*\top} z_f^* - \lambda_A^{*\top} b - \eta_F^{*\top} d = c^\top x^*$. -/
theorem exists_paramCostDual_optimal {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {zF : Fin n_z → ℝ} {xStar : Fin n_x → ℝ}
    (hSx : S *ᵥ xStar = zF) (hxStar : P.IsFeasible xStar)
    (hmin : ∀ x', S *ᵥ x' = zF → P.IsFeasible x' → P.cost ⬝ᵥ xStar ≤ P.cost ⬝ᵥ x') :
    ∃ (lamS : Fin n_z → ℝ) (lamA : Fin n_i → ℝ) (etaF : Fin n_e → ℝ),
      paramCostDualFeasible P S lamS lamA etaF ∧
      lamS ⬝ᵥ zF - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs = P.cost ⬝ᵥ xStar := by
  have hxOpt : LinearProgramming.IsUnrestrictedIneqPrimalOptimal (paramCostPrimalMatrix P S)
      (paramCostPrimalRhs P zF) P.cost xStar := by
    rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff]
    refine ⟨(paramCostPrimalFeasible_iff P S zF xStar).mpr ⟨hSx, hxStar⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨hSx', hx'⟩ := (paramCostPrimalFeasible_iff P S zF x').mp hx'
    exact hmin x' hSx' hx'
  obtain ⟨y, hyDual, hyEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualFeasible_of_isUnrestrictedIneqPrimalOptimal
      hxOpt
  let lamA : Fin n_i → ℝ := fun i ↦ y (.inl i)
  let lamSPos : Fin n_z → ℝ := fun j ↦ y (.inr (.inl (.inl j)))
  let lamSNeg : Fin n_z → ℝ := fun j ↦ y (.inr (.inl (.inr j)))
  let lamS : Fin n_z → ℝ := lamSNeg - lamSPos
  let etaFPos : Fin n_e → ℝ := fun i ↦ y (.inr (.inr (.inl i)))
  let etaFNeg : Fin n_e → ℝ := fun i ↦ y (.inr (.inr (.inr i)))
  let etaF : Fin n_e → ℝ := etaFPos - etaFNeg
  have hy_decomp : y = Sum.elim lamA
      (Sum.elim (Sum.elim lamSPos lamSNeg) (Sum.elim etaFPos etaFNeg)) := by
    ext r
    rcases r with i | (⟨j | j⟩ | ⟨i | i⟩) <;> rfl
  have hstat : P.cost - Sᵀ *ᵥ lamS + P.ineqMatᵀ *ᵥ lamA + P.eqMatᵀ *ᵥ etaF = 0 := by
    have htr := hyDual.transpose_mulVec_eq
    rw [hy_decomp, paramCostPrimalMatrix, LinearProgramming.fromRows_transpose_mulVec,
      LinearProgramming.fromRows_transpose_mulVec, LinearProgramming.fromRows_transpose_mulVec,
      LinearProgramming.fromRows_transpose_mulVec] at htr
    simp only [Matrix.transpose_neg, Matrix.neg_mulVec] at htr
    have hS_comb : -(Sᵀ *ᵥ lamSPos) + Sᵀ *ᵥ lamSNeg = Sᵀ *ᵥ lamS := by
      simp only [lamS, Matrix.mulVec_sub]
      abel
    have hF_comb : -(P.eqMatᵀ *ᵥ etaFPos) + P.eqMatᵀ *ᵥ etaFNeg = -(P.eqMatᵀ *ᵥ etaF) := by
      simp only [etaF, Matrix.mulVec_sub]
      abel
    rw [hS_comb, hF_comb] at htr
    ext j
    have hj := congrFun htr j
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
    linarith
  have hobj : lamS ⬝ᵥ zF - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs = P.cost ⬝ᵥ xStar := by
    simp only [paramCostPrimalRhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      at hyEq
    simp only [lamS, etaF, dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
      Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hyEq ⊢
    simp only [mul_comm _ (y _)] at hyEq ⊢
    linarith
  exact ⟨lamS, lamA, etaF, ⟨fun i ↦ hyDual.nonneg (.inl i), hstat⟩, hobj⟩

/-- **Global affine under-estimator of $v_f^*(z)$ (`\eqref{eq: linear-value-approx}`)**: if
`paramCostDualFeasible P S lamS lamA etaF` and
$\lambda_S^\top z_f^* - \lambda_A^\top b - \eta_F^\top d = v_f^*(z_f^*)$, then for EVERY
$z \in \mathbb{R}^{n_z}$,
$v_f^*(z_f^*) + \lambda_S^\top (z - z_f^*) \le v_f^*(z)$ in `EReal` (and in particular
$v_f^*(z_f^*) + \lambda_S^\top (z - z_f^*) \le c^\top x$ for every LP-feasible $x$ with
$S x = z$). -/
theorem affineUnderEstimator_le_paramCostEReal {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {zF lamS : Fin n_z → ℝ} {lamA : Fin n_i → ℝ} {etaF : Fin n_e → ℝ} {vfStar : ℝ}
    (hdual : paramCostDualFeasible P S lamS lamA etaF)
    (hstrong : lamS ⬝ᵥ zF - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs = vfStar)
    (z : Fin n_z → ℝ) :
    ((vfStar + lamS ⬝ᵥ (z - zF) : ℝ) : EReal) ≤ paramCostEReal P S z := by
  have heq : vfStar + lamS ⬝ᵥ (z - zF) = lamS ⬝ᵥ z - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs := by
    rw [← hstrong, dotProduct_sub]
    ring
  rw [heq]
  exact paramCost_weak_duality P S hdual z

/-- **Supporting hyperplane inequality for the second OA cut (`Appendix B.4.2`)**: every
projected near-optimal point $z \in \mathcal{Z}_\varepsilon$ satisfies
$v_f^*(z_f^*) + \lambda_S^\top (z - z_f^*) \le v^*(1 + \varepsilon)$. -/
theorem affineUnderEstimator_le_budget_of_mem_projectedNearOptimalSet {n_x n_i n_e n_z : ℕ}
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    {vStar ε : ℝ} {zF lamS : Fin n_z → ℝ} {lamA : Fin n_i → ℝ} {etaF : Fin n_e → ℝ}
    {vfStar : ℝ} (hdual : paramCostDualFeasible P S lamS lamA etaF)
    (hstrong : lamS ⬝ᵥ zF - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs = vfStar)
    {z : Fin n_z → ℝ} (hz : z ∈ P.projectedNearOptimalSet S vStar ε) :
    vfStar + lamS ⬝ᵥ (z - zF) ≤ vStar * (1 + ε) := by
  obtain ⟨x, hSx, hx⟩ := (LinearProgram.mem_projectedNearOptimalSet_iff P).mp hz
  obtain ⟨hfeas, hcost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hx
  have hle : ((vfStar + lamS ⬝ᵥ (z - zF) : ℝ) : EReal) ≤ ((P.cost ⬝ᵥ x : ℝ) : EReal) :=
    (affineUnderEstimator_le_paramCostEReal P S hdual hstrong z).trans
      (paramCostEReal_le_coe P S hSx hfeas)
  rw [EReal.coe_le_coe_iff] at hle
  exact hle.trans hcost

/-- **Validity of the second OA cut on `HalfspaceFamily`**: appending the linearized cost cut
$\lambda_S^\top (z - z_f^*) \le v^*(1 + \varepsilon) - v_f^*(z_f^*)$ (written as
$\lambda_S^\top (z - z_{\mathrm{anchor}}) \le 0$ whenever $\lambda_S^\top (z_{\mathrm{anchor}} -
z_f^*) = v^*(1 + \varepsilon) - v_f^*(z_f^*)$) preserves outer containment of
`P.projectedNearOptimalSet S vStar ε`. -/
theorem projectedNearOptimalSet_subset_outerApprox_appendCut_paramCost
    {n_x n_i n_e n_O n_z : ℕ} (P : LinearProgram n_x n_i n_e)
    (S : Matrix (Fin n_z) (Fin n_x) ℝ) {vStar ε : ℝ} {H : HalfspaceFamily n_O n_z}
    (hH : P.projectedNearOptimalSet S vStar ε ⊆ H.outerApprox)
    {zF zAnchor lamS : Fin n_z → ℝ} {lamA : Fin n_i → ℝ} {etaF : Fin n_e → ℝ} {vfStar : ℝ}
    (hdual : paramCostDualFeasible P S lamS lamA etaF)
    (hstrong : lamS ⬝ᵥ zF - lamA ⬝ᵥ P.ineqRhs - etaF ⬝ᵥ P.eqRhs = vfStar)
    (hanchor : vfStar + lamS ⬝ᵥ (zAnchor - zF) = vStar * (1 + ε)) :
    P.projectedNearOptimalSet S vStar ε ⊆ (H.appendCut lamS zAnchor).outerApprox := by
  rw [HalfspaceFamily.outerApprox_appendCut]
  refine Set.subset_inter hH fun z hz ↦ ?_
  have hle :=
    affineUnderEstimator_le_budget_of_mem_projectedNearOptimalSet P S hdual hstrong hz
  have hsub : z - zF = (z - zAnchor) + (zAnchor - zF) := by
    ext j
    simp
  rw [Set.mem_ofPred_eq]
  rw [hsub, dotProduct_add] at hle
  linarith

end ParametricCostDualityAndCut

/-! ### 3. Budget-Only Infeasibility Cost-Optimality Transfer and Benchmark Witness -/

section BudgetOnlyInfeasibility

/-- **Budget-only infeasibility cost-optimality transfer (`Appendix B.4.2`, lines 621–623)**:
suppose `U ⊆ Fin n_z → ℝ` is a set of exploratory vectors that are all LP-feasible when the
near-optimality budget constraint is omitted (`∀ z ∈ U, ∃ x, S *ᵥ x = z ∧ P.IsFeasible x`).
If `zO ∈ U` is outside `Z = P.projectedNearOptimalSet S vStar ε` and `zF ∈ Z` (realized by
`xF ∈ P.nearOptimalSet vStar ε` with `S *ᵥ xF = zF`) minimizes distance to `zO` in `PiLp p`
(`1 ≤ p ≤ ∞`), then:
1. `xF` saturates the near-optimality budget: `P.cost ⬝ᵥ xF = vStar * (1 + ε)`;
2. `xF` is already cost-optimal for the parametric cost LP at `zF`:
   `∀ x', S *ᵥ x' = zF → P.IsFeasible x' → P.cost ⬝ᵥ xF ≤ P.cost ⬝ᵥ x'`. -/
theorem budget_only_infeasible_closest_is_paramCost_optimal {n_x n_i n_e n_z : ℕ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (P : LinearProgram n_x n_i n_e) (S : Matrix (Fin n_z) (Fin n_x) ℝ)
    (vStar ε : ℝ) {U : Set (Fin n_z → ℝ)}
    (hU : ∀ z ∈ U, ∃ x, S *ᵥ x = z ∧ P.IsFeasible x)
    {zO zF : Fin n_z → ℝ} {xF : Fin n_x → ℝ}
    (hzO_U : zO ∈ U) (hzO_notZ : zO ∉ P.projectedNearOptimalSet S vStar ε)
    (hSxF : S *ᵥ xF = zF) (hxF : xF ∈ P.nearOptimalSet vStar ε)
    (hclosest : ∀ z ∈ P.projectedNearOptimalSet S vStar ε,
      dist (WithLp.toLp p zO) (WithLp.toLp p zF) ≤ dist (WithLp.toLp p zO) (WithLp.toLp p z)) :
    P.cost ⬝ᵥ xF = vStar * (1 + ε) ∧
      ∀ x', S *ᵥ x' = zF → P.IsFeasible x' → P.cost ⬝ᵥ xF ≤ P.cost ⬝ᵥ x' := by
  obtain ⟨xO, hSxO, hxO_feas⟩ := hU zO hzO_U
  have hcostO : vStar * (1 + ε) < P.cost ⬝ᵥ xO := by
    by_contra hnot
    exact hzO_notZ
      ((LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨xO, hSxO, hxO_feas, not_lt.mp hnot⟩)
  obtain ⟨hxF_feas, hxF_cost⟩ := (LinearProgram.mem_nearOptimalSet_iff P).mp hxF
  have hzF_mem : zF ∈ P.projectedNearOptimalSet S vStar ε :=
    (LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨xF, hSxF, hxF_feas, hxF_cost⟩
  have hne_z : zO ≠ zF := fun h ↦ hzO_notZ (h ▸ hzF_mem)
  have hdist_pos : 0 < dist (WithLp.toLp p zO) (WithLp.toLp p zF) :=
    dist_pos.mpr fun h ↦ hne_z (congrArg WithLp.ofLp h)
  have hsat : P.cost ⬝ᵥ xF = vStar * (1 + ε) := by
    apply le_antisymm hxF_cost
    by_contra hlt
    push Not at hlt
    let denom : ℝ := P.cost ⬝ᵥ xO - P.cost ⬝ᵥ xF
    have hdenom : 0 < denom := by
      dsimp [denom]
      linarith
    let θ : ℝ := min (1 / 2) ((vStar * (1 + ε) - P.cost ⬝ᵥ xF) / denom)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hdenom)
    have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let xθ : Fin n_x → ℝ := (1 - θ) • xF + θ • xO
    have hxθ_feas : P.IsFeasible xθ :=
      P.convex_feasibleSet hxF_feas hxO_feas (by linarith) hθ_pos.le (by ring)
    have hxθ_cost : P.cost ⬝ᵥ xθ ≤ vStar * (1 + ε) := by
      have hce : P.cost ⬝ᵥ xθ = P.cost ⬝ᵥ xF + θ * denom := by
        dsimp [xθ, denom]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      have hθ_le : θ ≤ (vStar * (1 + ε) - P.cost ⬝ᵥ xF) / denom := min_le_right _ _
      have hmul : θ * denom ≤ vStar * (1 + ε) - P.cost ⬝ᵥ xF := (le_div_iff₀ hdenom).mp hθ_le
      linarith
    let zθ : Fin n_z → ℝ := (1 - θ) • zF + θ • zO
    have hSxθ : S *ᵥ xθ = zθ := by
      dsimp [xθ, zθ]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hSxF, hSxO]
    have hzθ_mem : zθ ∈ P.projectedNearOptimalSet S vStar ε :=
      (LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨xθ, hSxθ, hxθ_feas, hxθ_cost⟩
    have hdiff_eq : WithLp.toLp p zO - WithLp.toLp p zθ =
        (1 - θ) • (WithLp.toLp p zO - WithLp.toLp p zF) := by
      dsimp [zθ]
      module
    have hdist_lt : dist (WithLp.toLp p zO) (WithLp.toLp p zθ) <
        dist (WithLp.toLp p zO) (WithLp.toLp p zF) := by
      rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
      nlinarith
    exact not_lt_of_ge (hclosest zθ hzθ_mem) hdist_lt
  refine ⟨hsat, fun x' hSx' hx' ↦ ?_⟩
  by_contra hlt'
  push Not at hlt'
  have hx'_near : x' ∈ P.nearOptimalSet vStar ε :=
    (LinearProgram.mem_nearOptimalSet_iff P).mpr ⟨hx', hlt'.le.trans_eq hsat⟩
  let denom : ℝ := P.cost ⬝ᵥ xO - P.cost ⬝ᵥ x'
  have hdenom : 0 < denom := by
    dsimp [denom]
    linarith
  let θ : ℝ := min (1 / 2) ((vStar * (1 + ε) - P.cost ⬝ᵥ x') / denom)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hdenom)
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let xθ : Fin n_x → ℝ := (1 - θ) • x' + θ • xO
  have hxθ_feas : P.IsFeasible xθ :=
    P.convex_feasibleSet hx' hxO_feas (by linarith) hθ_pos.le (by ring)
  have hxθ_cost : P.cost ⬝ᵥ xθ ≤ vStar * (1 + ε) := by
    have hce : P.cost ⬝ᵥ xθ = P.cost ⬝ᵥ x' + θ * denom := by
      dsimp [xθ, denom]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have hθ_le : θ ≤ (vStar * (1 + ε) - P.cost ⬝ᵥ x') / denom := min_le_right _ _
    have hmul : θ * denom ≤ vStar * (1 + ε) - P.cost ⬝ᵥ x' := (le_div_iff₀ hdenom).mp hθ_le
    linarith
  let zθ : Fin n_z → ℝ := (1 - θ) • zF + θ • zO
  have hSxθ : S *ᵥ xθ = zθ := by
    dsimp [xθ, zθ]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hSx', hSxO]
  have hzθ_mem : zθ ∈ P.projectedNearOptimalSet S vStar ε :=
    (LinearProgram.mem_projectedNearOptimalSet_iff P).mpr ⟨xθ, hSxθ, hxθ_feas, hxθ_cost⟩
  have hdiff_eq : WithLp.toLp p zO - WithLp.toLp p zθ =
      (1 - θ) • (WithLp.toLp p zO - WithLp.toLp p zF) := by
    dsimp [zθ]
    module
  have hdist_lt : dist (WithLp.toLp p zO) (WithLp.toLp p zθ) <
      dist (WithLp.toLp p zO) (WithLp.toLp p zF) := by
    rw [dist_eq_norm, hdiff_eq, norm_smul, Real.norm_of_nonneg (by linarith), ← dist_eq_norm]
    nlinarith
  exact not_lt_of_ge (hclosest zθ hzθ_mem) hdist_lt

/-- **Concrete 2D parametric cost-cut witness**: on `benchmarkEnergyLP` with `v* = 6`,
`ε = 1 / 2`, and budget `v*(1 + ε) = 9`, at `zF = ![3, 1]` (`xStar = ![3, 1, 0]` with cost `9`),
the dual multipliers `lamS = ![1, 2]`, `lamA = 0`, `etaF = ![-1]` certify
`paramCostDualFeasible`, strong duality `vf*(![3, 1]) = 9`, and the exact facet cut
`z₀ + 2 z₁ ≤ 5` cutting off `zO = ![3, 2]`. -/
theorem benchmarkEnergyLP_paramCost_cut_witness :
    let lamS : Fin 2 → ℝ := ![1, 2]
    let lamA : Fin 6 → ℝ := 0
    let etaF : Fin 1 → ℝ := ![-1]
    let zF : Fin 2 → ℝ := ![3, 1]
    let zO : Fin 2 → ℝ := ![3, 2]
    paramCostDualFeasible benchmarkEnergyLP benchmarkProj lamS lamA etaF ∧
      lamS ⬝ᵥ zF - lamA ⬝ᵥ benchmarkEnergyLP.ineqRhs - etaF ⬝ᵥ benchmarkEnergyLP.eqRhs = 9 ∧
      (∀ z ∈ benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2),
        9 + lamS ⬝ᵥ (z - zF) ≤ 9) ∧
      9 < 9 + lamS ⬝ᵥ (zO - zF) := by
  intro lamS lamA etaF zF zO
  have hdual : paramCostDualFeasible benchmarkEnergyLP benchmarkProj lamS lamA etaF := by
    rw [paramCostDualFeasible_iff]
    refine ⟨fun _ ↦ le_rfl, ?_⟩
    ext j
    fin_cases j <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, Matrix.transpose_apply,
        dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, Finset.univ_unique,
        Finset.sum_singleton, benchmarkEnergyLP_ineqMat, benchmarkEnergyLP_eqMat,
        benchmarkEnergyLP_cost, benchmarkProj_apply, lamS, lamA, etaF, Matrix.of_apply] <;>
      norm_num
  have hstrong :
      lamS ⬝ᵥ zF - lamA ⬝ᵥ benchmarkEnergyLP.ineqRhs - etaF ⬝ᵥ benchmarkEnergyLP.eqRhs = 9 := by
    simp only [dotProduct, Fin.sum_univ_six, Fin.sum_univ_two, Finset.univ_unique,
      Finset.sum_singleton, benchmarkEnergyLP_ineqRhs, benchmarkEnergyLP_eqRhs, lamS, lamA,
      etaF, zF]
    norm_num
  have hcut : ∀ z ∈ benchmarkEnergyLP.projectedNearOptimalSet benchmarkProj 6 (1 / 2),
      9 + lamS ⬝ᵥ (z - zF) ≤ 9 := by
    intro z hz
    have hle := affineUnderEstimator_le_budget_of_mem_projectedNearOptimalSet
      benchmarkEnergyLP benchmarkProj hdual hstrong hz
    linarith
  have hviol : 9 < 9 + lamS ⬝ᵥ (zO - zF) := by
    simp [lamS, zO, zF, dotProduct, Fin.sum_univ_two]
  exact ⟨hdual, hstrong, hcut, hviol⟩

end BudgetOnlyInfeasibility

end Papers.arxiv_2509_26452
