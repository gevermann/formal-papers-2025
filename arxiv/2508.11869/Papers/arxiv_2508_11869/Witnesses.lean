module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinxin Xiong, Xi Gao, Linxin Yang, Jiang
   Xue, Xiaodong Luo, Akang Wang, "Solving Quadratic Programs via Deep Unrolled Douglas-Rachford
   Splitting", arXiv:2508.11869v1, https://arxiv.org/abs/2508.11869. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11869.Convergence
public import Papers.arxiv_2508_11869.WolfeContraction
public import Papers.arxiv_2508_11869.Portfolio

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-Degenerate Joint Non-Vacuity Witnesses

Joint non-vacuity witnesses on intended-domain, non-degenerate instances for Xiong et al.,
*Solving Quadratic Programs via Deep Unrolled Douglas-Rachford Splitting* (`arXiv:2508.11869v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Conic QP and DR-GD Wolfe witness (`exists_nontrivial_conicQP_drgd_witness`,
   `exists_nontrivial_proposition1_conditional_witness`)**:
   explicit strictly convex conic QP with active inequality constraint ($n = m = 1$, $P = [1]$,
   $A = [1]$, $c = [-1]$, $b = [1/2]$, $c_1 = 1/4$, $c_2 = 9/10$, $\eta^k \equiv 1/10$) jointly
   satisfying $P \succ 0$, KKT optimality, global primal optimality, the monotone inclusion
   (`eq:inclusion`), the Wolfe conditions (`eq:line_search1`, `eq:line_search2`), Lemma 4's
   step-size bound $\eta^k \le 1 / L_{\mathrm{op}}^2$, convergence $u^k \to (x^*, y^*)$, summable
   shadow increments, summable resolvent errors, and conditional Proposition 1 & Algorithm 3
   convergence on non-stationary Algorithm 1 and Algorithm 2 trajectories.
2. **Lemma 4 common-fixed-point witness (`exists_nontrivial_lemma3_witness`)**:
   non-stationary trajectory ($n = 2$, $m = 1$, $P = \mathrm{diag}(3, 0)$, $A = 0$, $c = (-1, 0)$,
   $b = 0$, $\eta^k \equiv 1/16$) satisfying $\eta^k \le 1 / L_{\mathrm{op}}^2$ with common
   fixed point $w^* = (1/3, 0, 0)$ across all $k$, witnessing `lemma3_summable_step_norm_sq` and
   `lemma3_tendsto_step_zero`.
3. **Bounded QP and factor portfolio witness (`exists_nontrivial_boundedQP_portfolio_witness`)**:
   non-degenerate factor portfolio problem ($n = 2$, $k = 1$, $D = \mathrm{diag}(1, 2)$,
   $F = [1, -1]^\top$, $\mu = (7, 8)$, $\gamma = 1$) at $x^* = (1/2, 1/2)$, $y^* = 0$, jointly
   satisfying `IsPortfolioPrimalOpt`, `IsBoundedQPPrimalOpt`, and `IsConicQPPrimalOpt`.

## Main declarations

- `Papers.arxiv_2508_11869.exists_nontrivial_conicQP_drgd_witness`
- `Papers.arxiv_2508_11869.exists_nontrivial_proposition1_conditional_witness`
- `Papers.arxiv_2508_11869.exists_nontrivial_lemma3_witness`
- `Papers.arxiv_2508_11869.exists_nontrivial_boundedQP_portfolio_witness`

## Source correspondence

- `main.tex`, Sections 3–5 and Appendix A.
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

section Witnesses

private lemma posSemidef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x ↦ by
    simp [dotProduct, mul_self_nonneg]

private lemma toEuclideanLin_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (Matrix.toEuclideanLin M x) i = ∑ j, M i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma norm_sq_fin1_sum (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

private lemma norm_le_abs_add_fin1_sum (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ≤ |v (Sum.inl 0)| + |v (Sum.inr 0)| := by
  have hsq : ‖v‖ ^ 2 ≤ (|v (Sum.inl 0)| + |v (Sum.inr 0)|) ^ 2 := by
    rw [norm_sq_fin1_sum]
    nlinarith [sq_abs (v (Sum.inl 0)), sq_abs (v (Sum.inr 0)),
      abs_nonneg (v (Sum.inl 0)), abs_nonneg (v (Sum.inr 0))]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at habs

private lemma transposeIdAdd_apply_inl {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (i : Fin n) :
    (Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v) (Sum.inl i) =
      v (Sum.inl i) + ∑ j : Fin n, P j i * v (Sum.inl j) -
        ∑ r : Fin m, A r i * v (Sum.inr r) := by
  rw [toEuclideanLin_coord]
  simp only [Fintype.sum_sum_type, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply,
    kktMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
    ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma transposeIdAdd_apply_inr {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) (r : Fin m) :
    (Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v) (Sum.inr r) =
      ∑ j : Fin n, A r j * v (Sum.inl j) + v (Sum.inr r) := by
  rw [toEuclideanLin_coord]
  simp only [Fintype.sum_sum_type, Matrix.add_apply, Matrix.one_apply, Matrix.transpose_apply,
    kktMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
    ↓reduceIte, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, Finset.sum_const_zero, add_zero]
  exact add_comm _ _

private lemma fin1_leastSquaresGrad_inl (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (c b : EuclideanSpace ℝ (Fin 1)) (w uT : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (leastSquaresGrad P A c b w uT) (Sum.inl 0) =
      (1 + P 0 0) * (idAddKktLinOp P A uT (Sum.inl 0) - (w (Sum.inl 0) - c 0)) -
        A 0 0 * (idAddKktLinOp P A uT (Sum.inr 0) - (w (Sum.inr 0) - b 0)) := by
  rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    kktVec_apply_inl, kktVec_apply_inr]
  ring

private lemma fin1_leastSquaresGrad_inr (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (c b : EuclideanSpace ℝ (Fin 1)) (w uT : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (leastSquaresGrad P A c b w uT) (Sum.inr 0) =
      A 0 0 * (idAddKktLinOp P A uT (Sum.inl 0) - (w (Sum.inl 0) - c 0)) +
        (idAddKktLinOp P A uT (Sum.inr 0) - (w (Sum.inr 0) - b 0)) := by
  rw [leastSquaresGrad_apply, transposeIdAdd_apply_inr]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    kktVec_apply_inl, kktVec_apply_inr]

private lemma wolfe_witness1_ineq (a b : ℝ) :
    1 / 2 * (a ^ 2 + b ^ 2) -
        1 / 2 * ((1 / 2 * a + 1 / 10 * b) ^ 2 + (1 / 10 * a + 4 / 5 * b) ^ 2) ≥
      1 / 4 * (1 / 10) * ((2 * a - b) ^ 2 + (a + b) ^ 2) ∧
    (9 / 10 * a - 3 / 5 * b) * (2 * a - b) + (3 / 5 * a + 9 / 10 * b) * (a + b) ≤
      9 / 10 * ((2 * a - b) ^ 2 + (a + b) ^ 2) :=
  ⟨by nlinarith [sq_nonneg (4 * a - 2 * b)], by nlinarith [sq_nonneg (2 * a - b)]⟩

/-- Jointly verified non-degenerate conic QP witness ($n = 1, m = 1$, $P = [1] \succ 0$,
$c = [-1]$, $A = [1]$, $b = [1/2]$, $c_1 = 1/4$, $c_2 = 9/10$, $\eta^k \equiv 1/10$) with
active inequality constraint $x^* = 1/2, s^* = 0, y^* = 1/2$, jointly satisfying $P \succ 0$,
KKT, primal optimality, the monotone inclusion, Wolfe line search, Lemma 4's step-size bound,
iterate convergence $u^k \to (x^*, y^*)$, summable shadow increments, and summable resolvent
errors on non-stationary Algorithm 1 and Algorithm 2 trajectories. -/
theorem exists_nontrivial_conicQP_drgd_witness :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b xStar sStar yStar : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧ xStar ≠ 0 ∧ yStar ≠ 0 ∧
      (drSeq P A c b 1).w ≠ (drSeq P A c b 0).w ∧
      (drgdSeq P A c b η 1).w ≠ (drgdSeq P A c b η 0).w ∧
      IsConicQPKKT P c A b xStar sStar yStar ∧ IsConicQPPrimalOpt P c A b xStar sStar ∧
      -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
        Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      (∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k)) ∧
      Tendsto (fun k ↦ (drgdSeq P A c b η k).u) atTop (𝓝 (kktJoin xStar yStar)) ∧
      Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖) ∧
      Summable (fun k ↦ ‖drgdResolventError P A c b η k‖) := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let sStar : EuclideanSpace ℝ (Fin 1) := 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ))
  let c₁ : ℝ := 1 / 4
  let c₂ : ℝ := 9 / 10
  let η : ℕ → ℝ := fun _ ↦ 1 / 10
  have hP : P.PosSemidef := posSemidef_one_fin1
  have hP_posDef : P.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      simpa [P, dotProduct, mul_self_pos] using hx0
  have hx_ne : xStar ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    norm_num [xStar] at h1
  have hy_ne : yStar ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    norm_num [yStar] at h1
  have hkkt : IsConicQPKKT P c A b xStar sStar yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨?_, ?_, ProperCone.mem_nonnegOrthant_iff.mpr ?_,
      ProperCone.mem_nonnegOrthant_iff.mpr ?_, ?_⟩
    · ext j; fin_cases j; simp [A, b, xStar, sStar, Matrix.toEuclideanLin]
    · ext j; fin_cases j; simp [P, A, c, xStar, yStar, Matrix.toEuclideanLin]; norm_num
    · intro j; fin_cases j; simp [sStar]
    · intro j; fin_cases j; norm_num [yStar]
    · simp [sStar]
  have hopt : IsConicQPPrimalOpt P c A b xStar sStar := by
    obtain ⟨s', hs'_opt⟩ := (isConicQPPrimalOpt_iff_exists_kkt hP c A b xStar).mpr
      ⟨sStar, yStar, hkkt⟩
    have hs'_eq : s' = sStar :=
      (eq_sub_of_add_eq' hs'_opt.1.1).trans (eq_sub_of_add_eq' hkkt.1.1).symm
    rwa [hs'_eq] at hs'_opt
  have hinc : -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
      Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : b - Matrix.toEuclideanLin A xStar = sStar := by
      ext j; fin_cases j; simp [A, b, xStar, sStar, Matrix.toEuclideanLin]
    rwa [hs_eq]
  have hid_inl : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 0) = 2 * v (Sum.inl 0) + v (Sum.inr 0) := fun v ↦ by
    simp [P, A]; ring
  have hid_inr : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inr 0) = -(v (Sum.inl 0)) + v (Sum.inr 0) := fun v ↦ by
    simp [A]; ring
  have hgrad_inl : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inl 0) =
        2 * (idAddKktLinOp P A uT' (Sum.inl 0) - (w' (Sum.inl 0) + 1)) -
          (idAddKktLinOp P A uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1 / 2)) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inl]
    have hP0 : P 0 0 = 1 := rfl
    have hA0 : A 0 0 = 1 := rfl
    have hc0 : c 0 = -1 := rfl
    have hb0 : b 0 = 1 / 2 := rfl
    rw [hP0, hA0, hc0, hb0]; ring
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inr 0) =
        (idAddKktLinOp P A uT' (Sum.inl 0) - (w' (Sum.inl 0) + 1)) +
          (idAddKktLinOp P A uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1 / 2)) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inr]
    have hA0 : A 0 0 = 1 := rfl
    have hc0 : c 0 = -1 := rfl
    have hb0 : b 0 = 1 / 2 := rfl
    rw [hA0, hc0, hb0]; ring
  have hL_le : idAddKktLinOpNormBound P A ≤ 3 := by
    have hop : ‖(idAddKktLinOp P A).toContinuousLinearMap‖ ≤ 3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖idAddKktLinOp P A v‖ ^ 2 ≤ (3 * ‖v‖) ^ 2 := by
        rw [norm_sq_fin1_sum, hid_inl, hid_inr, mul_pow (3 : ℝ) ‖v‖, norm_sq_fin1_sum]
        nlinarith [sq_nonneg (v (Sum.inl 0) - v (Sum.inr 0))]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))] at habs
    exact max_le (by norm_num) hop
  have hη_bd : ∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2 := fun _ ↦ by
    have hL2_le : idAddKktLinOpNormBound P A ^ 2 ≤ 9 := by
      nlinarith [(pos_idAddKktLinOpNormBound P A).le]
    have hL2_pos : 0 < idAddKktLinOpNormBound P A ^ 2 :=
      sq_pos_of_pos (pos_idAddKktLinOpNormBound P A)
    exact ⟨by norm_num [η],
      le_trans (by norm_num [η]) ((one_div_le_one_div (by norm_num) hL2_pos).mpr hL2_le)⟩
  have hwolfe_all : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      SatisfiesWolfeConditions P A c b w' uT' c₁ c₂ (1 / 10) := by
    intro w' uT'
    set r₁ := idAddKktLinOp P A uT' (Sum.inl 0) - (w' (Sum.inl 0) + 1)
    set r₂ := idAddKktLinOp P A uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1 / 2)
    let g := leastSquaresGrad P A c b w' uT'
    let uTNext := uT' - (1 / 10 : ℝ) • g
    have hg_inl : g (Sum.inl 0) = 2 * r₁ - r₂ := hgrad_inl w' uT'
    have hg_inr : g (Sum.inr 0) = r₁ + r₂ := hgrad_inr w' uT'
    have hrn1 : idAddKktLinOp P A uTNext (Sum.inl 0) - (w' (Sum.inl 0) + 1) =
        1 / 2 * r₁ + 1 / 10 * r₂ := by
      simp only [uTNext, hid_inl, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg_inl, hg_inr]
      have : r₁ = 2 * uT' (Sum.inl 0) + uT' (Sum.inr 0) - (w' (Sum.inl 0) + 1) := by
        simpa [r₁] using congrArg (fun z ↦ z - (w' (Sum.inl 0) + 1)) (hid_inl uT')
      linarith
    have hrn2 : idAddKktLinOp P A uTNext (Sum.inr 0) - (w' (Sum.inr 0) - 1 / 2) =
        1 / 10 * r₁ + 4 / 5 * r₂ := by
      simp only [uTNext, hid_inr, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hg_inl, hg_inr]
      have : r₂ = -(uT' (Sum.inl 0)) + uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1 / 2) := by
        simpa [r₂] using congrArg (fun z ↦ z - (w' (Sum.inr 0) - 1 / 2)) (hid_inr uT')
      linarith
    have hgn_inl : leastSquaresGrad P A c b w' uTNext (Sum.inl 0) =
        9 / 10 * r₁ - 3 / 5 * r₂ := by rw [hgrad_inl, hrn1, hrn2]; ring
    have hgn_inr : leastSquaresGrad P A c b w' uTNext (Sum.inr 0) =
        3 / 5 * r₁ + 9 / 10 * r₂ := by rw [hgrad_inr, hrn1, hrn2]; ring
    have hf0 : leastSquaresObj P A c b w' uT' = 1 / 2 * (r₁ ^ 2 + r₂ ^ 2) := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum]; simp [r₁, r₂, c, b]
    have hf1 : leastSquaresObj P A c b w' uTNext =
        1 / 2 * ((1 / 2 * r₁ + 1 / 10 * r₂) ^ 2 + (1 / 10 * r₁ + 4 / 5 * r₂) ^ 2) := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum, ← hrn1, ← hrn2]; simp [c, b]
    have hgnorm : ‖g‖ ^ 2 = (2 * r₁ - r₂) ^ 2 + (r₁ + r₂) ^ 2 := by
      rw [norm_sq_fin1_sum, hg_inl, hg_inr]
    have hinner : ⟪leastSquaresGrad P A c b w' uTNext, g⟫_ℝ =
        (9 / 10 * r₁ - 3 / 5 * r₂) * (2 * r₁ - r₂) +
          (3 / 5 * r₁ + 9 / 10 * r₂) * (r₁ + r₂) := by
      simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.inner_apply, conj_trivial, hgn_inl, hgn_inr, hg_inl, hg_inr]
      ring
    rw [satisfiesWolfeConditions_iff]
    change leastSquaresObj P A c b w' uT' - leastSquaresObj P A c b w' uTNext ≥
        c₁ * (1 / 10) * ‖g‖ ^ 2 ∧
      ⟪leastSquaresGrad P A c b w' uTNext, g⟫_ℝ ≤ c₂ * ‖g‖ ^ 2
    rw [hf0, hf1, hgnorm, hinner]; exact wolfe_witness1_ineq r₁ r₂
  have hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k) :=
    fun k ↦ hwolfe_all (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde
  have h0uT : (drgdSeq P A c b η 0).uTilde = 0 := rfl
  have h0w : (drgdSeq P A c b η 0).w = 0 := rfl
  have hclosed : ∀ k : ℕ,
      (drgdSeq P A c b η k).uTilde (Sum.inl 0) =
          1 / 2 + 1 / 2 * (9 / 10 : ℝ) ^ k - (7 / 10 : ℝ) ^ k ∧
        (drgdSeq P A c b η k).uTilde (Sum.inr 0) = 1 / 2 - 1 / 2 * (9 / 10 : ℝ) ^ k ∧
        (drgdSeq P A c b η k).w = (drgdSeq P A c b η k).uTilde := by
    intro k
    induction k with
    | zero => refine ⟨by rw [h0uT]; norm_num, by rw [h0uT]; norm_num, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hxk, hyk, hwk⟩
      have hwx : (drgdSeq P A c b η k).w (Sum.inl 0) =
          1 / 2 + 1 / 2 * (9 / 10 : ℝ) ^ k - (7 / 10 : ℝ) ^ k := by rw [hwk, hxk]
      have hwy : (drgdSeq P A c b η k).w (Sum.inr 0) = 1 / 2 - 1 / 2 * (9 / 10 : ℝ) ^ k := by
        rw [hwk, hyk]
      have hgx : leastSquaresGrad P A c b (drgdSeq P A c b η k).w
          (drgdSeq P A c b η k).uTilde (Sum.inl 0) =
          1 / 2 * (9 / 10 : ℝ) ^ k - 3 * (7 / 10 : ℝ) ^ k := by
        rw [hgrad_inl, hid_inl, hid_inr, hxk, hyk, hwx, hwy]; ring
      have hgy : leastSquaresGrad P A c b (drgdSeq P A c b η k).w
          (drgdSeq P A c b η k).uTilde (Sum.inr 0) = -(1 / 2 * (9 / 10 : ℝ) ^ k) := by
        rw [hgrad_inr, hid_inl, hid_inr, hxk, hyk, hwx, hwy]; ring
      have hx_next : (drgdSeq P A c b η (k + 1)).uTilde (Sum.inl 0) =
          1 / 2 + 1 / 2 * (9 / 10 : ℝ) ^ (k + 1) - (7 / 10 : ℝ) ^ (k + 1) := by
        rw [drgdSeq_succ, drgdStep_apply]; dsimp only
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hxk, hgx, η]
        rw [pow_succ, pow_succ]; ring
      have hy_next : (drgdSeq P A c b η (k + 1)).uTilde (Sum.inr 0) =
          1 / 2 - 1 / 2 * (9 / 10 : ℝ) ^ (k + 1) := by
        rw [drgdSeq_succ, drgdStep_apply]; dsimp only
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hyk, hgy, η]
        rw [pow_succ]; ring
      have harg_nn : 0 ≤ 2 * (drgdSeq P A c b η (k + 1)).uTilde (Sum.inr 0) -
          (drgdSeq P A c b η k).w (Sum.inr 0) := by
        rw [hy_next, hwy, pow_succ]
        linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1)
          (n := k)]
      have hw_next : (drgdSeq P A c b η (k + 1)).w = (drgdSeq P A c b η (k + 1)).uTilde := by
        ext idx
        rcases idx with i | j
        · fin_cases i
          change (drgdSeq P A c b η k).w (Sum.inl 0) +
              (projKktCone (2 • (drgdSeq P A c b η (k + 1)).uTilde -
                (drgdSeq P A c b η k).w) (Sum.inl 0) -
                (drgdSeq P A c b η (k + 1)).uTilde (Sum.inl 0)) =
            (drgdSeq P A c b η (k + 1)).uTilde (Sum.inl 0)
          simp only [projKktCone_apply_inl, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul,
            Nat.cast_ofNat]; ring
        · fin_cases j
          change (drgdSeq P A c b η k).w (Sum.inr 0) +
              (projKktCone (2 • (drgdSeq P A c b η (k + 1)).uTilde -
                (drgdSeq P A c b η k).w) (Sum.inr 0) -
                (drgdSeq P A c b η (k + 1)).uTilde (Sum.inr 0)) =
            (drgdSeq P A c b η (k + 1)).uTilde (Sum.inr 0)
          simp only [projKktCone_apply_inr, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul,
            Nat.cast_ofNat]
          rw [max_eq_right harg_nn]; ring
      exact ⟨hx_next, hy_next, hw_next⟩
  have hdr_nonstat : (drSeq P A c b 1).w ≠ (drSeq P A c b 0).w := fun h ↦ by
    set v := invIdAddKktLinOp P A (-kktVec c b)
    have hinv := id_add_kktLinOp_invIdAddKktLinOp hP A (-kktVec c b)
    have hinv_inl := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inl 0)) hinv
    have hinv_inr := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inr 0)) hinv
    rw [hid_inl] at hinv_inl
    rw [hid_inr] at hinv_inr
    simp only [PiLp.neg_apply, kktVec_apply_inl, kktVec_apply_inr, c, b] at hinv_inl hinv_inr
    have hv_inl : v (Sum.inl 0) = 1 / 2 := by linarith
    have hval := congrArg (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ z (Sum.inl 0)) h
    rw [drSeq_succ, drStep_w, drSeq_zero, drInitState_w] at hval
    have h0sub : (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) - kktVec c b = -kktVec c b :=
      zero_sub _
    rw [zero_add, h0sub, sub_zero] at hval
    simp only [PiLp.sub_apply, projKktCone_apply_inl, PiLp.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, PiLp.zero_apply] at hval
    change 2 * v (Sum.inl 0) - v (Sum.inl 0) = 0 at hval
    linarith
  have hnonstat : (drgdSeq P A c b η 1).w ≠ (drgdSeq P A c b η 0).w := fun h ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) h
    rw [(hclosed 1).2.2, (hclosed 1).1, h0w] at hval; norm_num at hval
  have hu_tendsto :
      Tendsto (fun k ↦ (drgdSeq P A c b η k).u) atTop (𝓝 (kktJoin xStar yStar)) := by
    rw [← tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun k : ℕ ↦ (9 / 10 : ℝ) ^ k + (7 / 10 : ℝ) ^ k) atTop (𝓝 0) := by
      have hadd :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ))
          (by norm_num) (by norm_num)).add
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 10 : ℝ))
            (by norm_num) (by norm_num))
      rwa [add_zero] at hadd
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim
    rcases hclosed k with ⟨hxk, hyk, hwk⟩
    rcases hclosed (k + 1) with ⟨hxk1, hyk1, _⟩
    have huT_step : ∀ j, (drgdSeq P A c b η j).uTilde -
        η j • leastSquaresGrad P A c b (drgdSeq P A c b η j).w (drgdSeq P A c b η j).uTilde =
        (drgdSeq P A c b η (j + 1)).uTilde := fun j ↦ by
      rw [drgdSeq_succ, drgdStep_uTilde]
    have hu_inl : ((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inl 0) =
        2 / 5 * (9 / 10 : ℝ) ^ k - 2 / 5 * (7 / 10 : ℝ) ^ k := by
      rw [PiLp.sub_apply, drgdSeq_succ, drgdStep_u, huT_step, projKktCone_apply_inl,
        PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, hwk, hxk1, hxk,
        kktJoin_apply_inl]
      have hx0 : xStar 0 = 1 / 2 := rfl
      rw [hx0, pow_succ, pow_succ]; ring
    have harg_inr : 0 ≤ 2 * (drgdSeq P A c b η (k + 1)).uTilde (Sum.inr 0) -
        (drgdSeq P A c b η k).w (Sum.inr 0) := by
      rw [hwk, hyk1, hyk, pow_succ]
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num : (9 / 10 : ℝ) ≤ 1)
        (n := k)]
    have hu_inr : ((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inr 0) =
        -(2 / 5 * (9 / 10 : ℝ) ^ k) := by
      rw [PiLp.sub_apply, drgdSeq_succ, drgdStep_u, huT_step, projKktCone_apply_inr,
        PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
        max_eq_right harg_inr, hwk, hyk1, hyk, kktJoin_apply_inr]
      have hy0 : yStar 0 = 1 / 2 := rfl
      rw [hy0, pow_succ]; ring
    have hp9 : 0 ≤ (9 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have hp7 : 0 ≤ (7 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
    have h1 : |((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inl 0)| ≤
        2 / 5 * (9 / 10 : ℝ) ^ k + 2 / 5 * (7 / 10 : ℝ) ^ k := by
      rw [hu_inl]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inr 0)| =
        2 / 5 * (9 / 10 : ℝ) ^ k := by
      rw [hu_inr, abs_neg, abs_of_nonneg (by positivity)]
    calc ‖(drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar‖
        ≤ |((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inl 0)| +
          |((drgdSeq P A c b η (k + 1)).u - kktJoin xStar yStar) (Sum.inr 0)| :=
          norm_le_abs_add_fin1_sum _
      _ ≤ (9 / 10 : ℝ) ^ k + (7 / 10 : ℝ) ^ k := by linarith
  have hw_sum : Summable (fun k ↦
      ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖) := by
    have hgeom9 : Summable (fun k : ℕ ↦ (9 / 10 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hgeom7 : Summable (fun k : ℕ ↦ (7 / 10 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (hgeom7.add (hgeom9.mul_left 2))
    rcases hclosed k with ⟨hxk, hyk, hwk⟩
    rcases hclosed (k + 1) with ⟨hxk1, hyk1, hwk1⟩
    have hdx : |(drgdSeq P A c b η (k + 1)).w (Sum.inl 0) -
        (drgdSeq P A c b η k).w (Sum.inl 0)| ≤ (7 / 10 : ℝ) ^ k + (9 / 10 : ℝ) ^ k := by
      rw [hwk1, hwk, hxk1, hxk, pow_succ, pow_succ]
      have hrew : (1 / 2 + 1 / 2 * ((9 / 10 : ℝ) ^ k * (9 / 10)) -
            (7 / 10 : ℝ) ^ k * (7 / 10)) -
          (1 / 2 + 1 / 2 * (9 / 10 : ℝ) ^ k - (7 / 10 : ℝ) ^ k) =
          3 / 10 * (7 / 10 : ℝ) ^ k - 1 / 20 * (9 / 10 : ℝ) ^ k := by ring
      rw [hrew]
      have hp7 : 0 ≤ (7 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hp9 : 0 ≤ (9 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdy : |(drgdSeq P A c b η (k + 1)).w (Sum.inr 0) -
        (drgdSeq P A c b η k).w (Sum.inr 0)| ≤ (9 / 10 : ℝ) ^ k := by
      rw [hwk1, hwk, hyk1, hyk, pow_succ]
      have hrew : (1 / 2 - 1 / 2 * ((9 / 10 : ℝ) ^ k * (9 / 10))) -
          (1 / 2 - 1 / 2 * (9 / 10 : ℝ) ^ k) = 1 / 20 * (9 / 10 : ℝ) ^ k := by ring
      rw [hrew, abs_of_nonneg (by positivity)]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) k]
    calc ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖
        ≤ |(drgdSeq P A c b η (k + 1)).w (Sum.inl 0) -
            (drgdSeq P A c b η k).w (Sum.inl 0)| +
          |(drgdSeq P A c b η (k + 1)).w (Sum.inr 0) -
            (drgdSeq P A c b η k).w (Sum.inr 0)| := norm_le_abs_add_fin1_sum _
      _ ≤ (7 / 10 : ℝ) ^ k + 2 * (9 / 10 : ℝ) ^ k := by linarith
  have herr_sum : Summable (fun k ↦ ‖drgdResolventError P A c b η k‖) := by
    let rho := Real.sqrt (1 - 2 * c₁ * (1 - c₂) / idAddKktLinOpNormBound P A ^ 2)
    have h0 := wolfe_leastSquares_residual_contraction hP A c b
      (drgdSeq P A c b η 0).w (drgdSeq P A c b η 0).uTilde
      (by norm_num [c₁]) (by norm_num [c₁, c₂]) (by norm_num [c₂])
      (hη_bd 0).1 (hwolfe 0)
    have hcontract : ∀ k,
        ‖idAddKktLinOp P A (drgdSeq P A c b η (k + 1)).uTilde -
            ((drgdSeq P A c b η k).w - kktVec c b)‖ ≤
          rho * ‖idAddKktLinOp P A (drgdSeq P A c b η k).uTilde -
            ((drgdSeq P A c b η k).w - kktVec c b)‖ := fun k ↦
      (wolfe_leastSquares_residual_contraction hP A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde
        (by norm_num [c₁]) (by norm_num [c₁, c₂]) (by norm_num [c₂])
        (hη_bd k).1 (hwolfe k)).2.2
    exact summable_resolvent_error_of_summable_diff hP A c b h0.1 h0.2.1 hcontract hw_sum
  exact ⟨P, A, c, b, xStar, sStar, yStar, c₁, c₂, η, hP, hP_posDef, hx_ne, hy_ne, hdr_nonstat,
    hnonstat, hkkt, hopt, hinc, by norm_num [c₁], by norm_num [c₁], by norm_num [c₂],
    by norm_num [c₂], hη_bd, hwolfe, hu_tendsto, hw_sum, herr_sum⟩

/-- Non-vacuity witness for `proposition1_convergence_of_summable_diff` and
`drgdNet_zeroInit_convergence_of_summable_diff` on the strictly positive-definite conic QP from
`exists_nontrivial_conicQP_drgd_witness`. -/
theorem exists_nontrivial_proposition1_conditional_witness :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      0 < c₁ ∧ c₁ < c₂ ∧ c₂ < 1 ∧ (∀ k, 0 < η k) ∧
      (∃ u₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
        -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone 1 1) u₀) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k)) ∧
      Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖) ∧
      (drgdSeq P A c b η 1).w ≠ (drgdSeq P A c b η 0).w ∧
      (∃ uStar,
        -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone 1 1) uStar ∧
        Tendsto (fun k ↦ (drgdSeq P A c b η k).u) atTop (𝓝 uStar) ∧
        Tendsto (fun L ↦ colMatrixToVec
            ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
          atTop (𝓝 uStar)) := by
  obtain ⟨P, A, c, b, xStar, _, yStar, c₁, c₂, η, hP, hP_posDef, _, _, _, hnonstat,
    _, _, hinc, hc₁, hc₁h, hh2c₂, hc₂, hη_bd, hwolfe, _, hw_sum, _⟩ :=
    exists_nontrivial_conicQP_drgd_witness
  have hc₁₂ : c₁ < c₂ := lt_trans hc₁h hh2c₂
  have hη : ∀ k, 0 < η k := fun k ↦ (hη_bd k).1
  have hsol : ∃ u₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone 1 1) u₀ :=
    ⟨kktJoin xStar yStar, hinc⟩
  obtain ⟨uStar, hinc', _, _, hu, _, _⟩ :=
    proposition1_convergence_of_summable_diff hP A c b hc₁ hc₁₂ hc₂ hη hsol hwolfe hw_sum
  obtain ⟨uStarNet, _, _, _, huNet⟩ :=
    drgdNet_zeroInit_convergence_of_summable_diff hP A c b hc₁ hc₁₂ hc₂ hη hsol hwolfe hw_sum
  have huniq : uStarNet = uStar := tendsto_nhds_unique huNet (by
    have hemu : (fun L ↦ colMatrixToVec
        ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        fun L ↦ (drgdSeq P A c b η L).u := by
      ext L idx; exact congrArg (fun v ↦ v idx) (drgdNet_zeroInit_emulates_drgdSeq P A c b η L)
    simpa only [hemu] using hu)
  exact ⟨P, A, c, b, c₁, c₂, η, hP, hP_posDef, hc₁, hc₁₂, hc₂, hη, hsol, hwolfe, hw_sum,
    hnonstat, ⟨uStar, hinc', hu, huniq ▸ huNet⟩⟩

/-- Joint non-vacuity witness for Lemma 4 (`lem:conv_repl`, `lemma3_summable_step_norm_sq` and
`lemma3_tendsto_step_zero`) on a non-stationary trajectory: $n = 2$, $m = 1$,
$P = \mathrm{diag}(3, 0)$, $A = 0$, $c = (-1, 0)$, $b = 0$, $\eta^k \equiv 1/16 =
1/L_{\mathrm{op}}^2$, with $\tilde{u}^1(\mathrm{inl}\,0) = 1/4 \ne 0$ and common fixed point
$w^* = (1/3, 0, 0)$ across all $k \in \mathbb{N}$. -/
theorem exists_nontrivial_lemma3_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (c : EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin 1))
      (η : ℕ → ℝ) (wStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)),
      P.PosSemidef ∧ P ≠ 0 ∧ c ≠ 0 ∧ wStar ≠ 0 ∧
      (drgdSeq P A c b η 1).uTilde ≠ (drgdSeq P A c b η 0).uTilde ∧
      (drgdSeq P A c b η 1).w ≠ (drgdSeq P A c b η 0).w ∧
      (∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2) ∧
      (∀ k, drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar) ∧
      Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)
        atTop (𝓝 0) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, (0 : ℝ)]
  let A : Matrix (Fin 1) (Fin 2) ℝ := 0
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let η : ℕ → ℝ := fun _ ↦ 1 / 16
  let wStar : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim ![(1 / 3 : ℝ), 0] ![0])
  have hP : P.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    · simp only [P, dotProduct, Matrix.mulVec_diagonal, star_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (x 0)]
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [P] at h1
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [c] at h1
  have hwStar_ne : wStar ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (Sum.inl 0)) h0
    norm_num [wStar] at h1
  have hid_inl0 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 0) = 4 * v (Sum.inl 0) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inl, toEuclideanLin_coord,
      toEuclideanLin_coord, Fin.sum_univ_two]
    simp [P, A]; ring
  have hid_inl1 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 1) = v (Sum.inl 1) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inl, toEuclideanLin_coord,
      toEuclideanLin_coord, Fin.sum_univ_two]
    simp [P, A]
  have hid_inr0 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inr 0) = v (Sum.inr 0) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inr, toEuclideanLin_coord,
      Fin.sum_univ_two]
    simp [A]
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inl 1)) ^ 2 + (v (Sum.inr 0)) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  have hL_le : idAddKktLinOpNormBound P A ≤ 4 := by
    have hop : ‖(idAddKktLinOp P A).toContinuousLinearMap‖ ≤ 4 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖idAddKktLinOp P A v‖ ^ 2 ≤ (4 * ‖v‖) ^ 2 := by
        rw [hnorm_sq, hid_inl0, hid_inl1, hid_inr0, mul_pow (4 : ℝ) ‖v‖, hnorm_sq]
        nlinarith [sq_nonneg (v (Sum.inl 1)), sq_nonneg (v (Sum.inr 0))]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))] at habs
    exact max_le (by norm_num) hop
  have hη_bd : ∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2 := fun _ ↦ by
    have hL2_le : idAddKktLinOpNormBound P A ^ 2 ≤ 16 := by
      nlinarith [(pos_idAddKktLinOpNormBound P A).le]
    have hL2_pos : 0 < idAddKktLinOpNormBound P A ^ 2 :=
      sq_pos_of_pos (pos_idAddKktLinOpNormBound P A)
    exact ⟨by norm_num [η],
      le_trans (by norm_num [η]) ((one_div_le_one_div (by norm_num) hL2_pos).mpr hL2_le)⟩
  have hgrad_inl0 : ∀ w' uT' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inl 0) =
        4 * (4 * uT' (Sum.inl 0) - (w' (Sum.inl 0) + 1)) := fun w' uT' ↦ by
    rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl, Fin.sum_univ_two]
    have hP00 : P 0 0 = 3 := rfl
    have hP10 : P 1 0 = 0 := rfl
    have hc0 : c 0 = -1 := rfl
    simp only [PiLp.sub_apply, kktVec_apply_inl, A, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, hP00, hP10, hc0, add_zero, hid_inl0]
    ring
  have hgrad_inl1 : ∀ w' uT' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inl 1) = uT' (Sum.inl 1) - w' (Sum.inl 1) :=
    fun w' uT' ↦ by
      rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl, Fin.sum_univ_two]
      have hP01 : P 0 1 = 0 := rfl
      have hP11 : P 1 1 = 0 := rfl
      have hc1 : c 1 = 0 := rfl
      simp only [PiLp.sub_apply, kktVec_apply_inl, A, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, sub_zero, hP01, hP11, hc1, add_zero, hid_inl1]
  have hgrad_inr0 : ∀ w' uT' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inr 0) = uT' (Sum.inr 0) - w' (Sum.inr 0) :=
    fun w' uT' ↦ by rw [leastSquaresGrad_apply, transposeIdAdd_apply_inr]; simp [A, b]
  have hphi_inl0 : ∀ uT' w' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      drgdPhi P A c b (1 / 16) uT' w' (Sum.inl 0) = 1 / 4 * (w' (Sum.inl 0) + 1) :=
    fun uT' w' ↦ by
      rw [drgdPhi_apply]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl0]; ring
  have hphi_inl1 : ∀ uT' w' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      drgdPhi P A c b (1 / 16) uT' w' (Sum.inl 1) =
        15 / 16 * uT' (Sum.inl 1) + 1 / 16 * w' (Sum.inl 1) := fun uT' w' ↦ by
    rw [drgdPhi_apply]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl1]; ring
  have hphi_inr0 : ∀ uT' w' : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      drgdPhi P A c b (1 / 16) uT' w' (Sum.inr 0) =
        15 / 16 * uT' (Sum.inr 0) + 1 / 16 * w' (Sum.inr 0) := fun uT' w' ↦ by
    rw [drgdPhi_apply]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inr0]; ring
  have hzero_coords : ∀ k : ℕ,
      (drgdSeq P A c b η k).uTilde (Sum.inl 1) = 0 ∧
        (drgdSeq P A c b η k).w (Sum.inl 1) = 0 ∧
        (drgdSeq P A c b η k).uTilde (Sum.inr 0) = 0 ∧
        (drgdSeq P A c b η k).w (Sum.inr 0) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨h1, h2, h3, h4⟩
      rw [drgdSeq_succ, drgdStep_apply]; dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl1, h1, h2]
      · simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl1, h1, h2]
      · simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inr0, h3, h4]
      · simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inr0, h3, h4]
  have huT1_ne : (drgdSeq P A c b η 1).uTilde ≠ (drgdSeq P A c b η 0).uTilde := fun h ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (Sum.inl 0)) h
    rw [drgdSeq_succ, drgdStep_apply] at hval
    simp [PiLp.smul_apply, smul_eq_mul, hgrad_inl0, η] at hval
  have hw1_ne : (drgdSeq P A c b η 1).w ≠ (drgdSeq P A c b η 0).w := fun h ↦ by
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) ↦ v (Sum.inl 0)) h
    rw [drgdSeq_succ, drgdStep_apply] at hval
    simp only [drgdSeq_zero, drgdInitState_w, drgdInitState_uTilde, PiLp.add_apply,
      PiLp.zero_apply, projKktCone_apply_inl, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, hgrad_inl0, η] at hval
    norm_num at hval
  have hphi_wStar : ∀ k : ℕ,
      drgdPhi P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar := by
    intro k
    rcases hzero_coords k with ⟨h1, _, h3, _⟩
    ext idx
    rcases idx with i | j
    · fin_cases i
      · change drgdPhi P A c b (1 / 16) (drgdSeq P A c b η k).uTilde wStar (Sum.inl 0) =
            wStar (Sum.inl 0)
        rw [hphi_inl0]; norm_num [wStar]
      · change drgdPhi P A c b (1 / 16) (drgdSeq P A c b η k).uTilde wStar (Sum.inl 1) =
            wStar (Sum.inl 1)
        rw [hphi_inl1, h1]; norm_num [wStar]
    · fin_cases j
      change drgdPhi P A c b (1 / 16) (drgdSeq P A c b η k).uTilde wStar (Sum.inr 0) =
          wStar (Sum.inr 0)
      rw [hphi_inr0, h3]; norm_num [wStar]
  have hwStar : ∀ k : ℕ,
      drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar := by
    intro k
    rw [← lemma2_drgdStep_w_eq P A c b (η k) ⟨(drgdSeq P A c b η k).uTilde, 0, wStar⟩,
      drgdStep_w, ← drgdPhi_apply, hphi_wStar k]
    have hproj : projKktCone (2 • wStar - wStar) = wStar := by
      ext idx; rcases idx with i | j
      · fin_cases i <;> simp [two_smul]
      · fin_cases j; simp [two_smul, wStar]
    rw [hproj, sub_self, add_zero]
  have hsummable := lemma3_summable_step_norm_sq hP A c b (fun k ↦ (hη_bd k).1.le)
    (fun k ↦ (hη_bd k).2) wStar hwStar
  have htendsto := lemma3_tendsto_step_zero hP A c b (fun k ↦ (hη_bd k).1.le)
    (fun k ↦ (hη_bd k).2) wStar hwStar
  exact ⟨P, A, c, b, η, wStar, hP, hP_ne, hc_ne, hwStar_ne, huT1_ne, hw1_ne, hη_bd, hwStar,
    hsummable, htendsto⟩

/-- Non-degenerate factor portfolio optimization witness ($n = 2$, $k = 1$,
$D = \mathrm{diag}(1, 2)$, $F = [1, -1]^\top$, $\mu = (7, 8)$, $\gamma = 1$) at
$x^* = (1/2, 1/2)$, $y^* = 0$, verifying positive semidefiniteness of `portfolioHessian D`
and joint global optimality in portfolio, bounded QP (`eq:qp`), and conic QP (`eq:qcp`)
form. -/
theorem exists_nontrivial_boundedQP_portfolio_witness :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 1) ℝ)
      (μ : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (hγ : 0 < γ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (yStar : EuclideanSpace ℝ (Fin 1)),
      D ≠ 0 ∧ F ≠ 0 ∧ μ ≠ 0 ∧ xStar ≠ 0 ∧
      (portfolioHessian (k := 1) D).PosSemidef ∧
      IsPortfolioPrimalOpt D μ γ hγ F xStar yStar ∧
      IsBoundedQPPrimalOpt (portfolioHessian D) (portfolioLinearCost μ γ hγ)
        (portfolioEqMatrix F) portfolioEqRhs
        (0 : Matrix (Fin 0) (Fin (2 + 1)) ℝ) 0
        (portfolioLowerBound F) (portfolioUpperBound F) (portfolioJointVec xStar yStar) ∧
      ∃ s : EuclideanSpace ℝ (Fin (boundedQPConicDim (2 + 1) (1 + 1) 0)),
        IsConicQPPrimalOpt (portfolioHessian D) (portfolioLinearCost μ γ hγ)
          (boundedQPConicMatrix (portfolioEqMatrix F)
            (0 : Matrix (Fin 0) (Fin (2 + 1)) ℝ))
          (boundedQPConicRhs portfolioEqRhs (0 : EuclideanSpace ℝ (Fin 0))
            (portfolioLowerBound F) (portfolioUpperBound F))
          (portfolioJointVec xStar yStar) s := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (2 : ℝ)]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![(-1 : ℝ)]]
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7, (8 : ℝ)]
  let γ : ℝ := 1
  have hγ : 0 < γ := zero_lt_one
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, (1 / 2 : ℝ)]
  let yStar : EuclideanSpace ℝ (Fin 1) := 0
  have hD_ne : D ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [D] at h1
  have hF_ne : F ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 1) ℝ ↦ M 0 0) h0; norm_num [F] at h1
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [μ] at h1
  have hx_ne : xStar ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [xStar] at h1
  have hD_psd : (portfolioHessian (k := 1) D).PosSemidef :=
    posSemidef_portfolioHessian_diagonal 1 fun i ↦ by fin_cases i <;> norm_num
  have hF0 : F 0 0 = 1 := rfl
  have hF1 : F 1 0 = -1 := rfl
  have hxStar0 : xStar 0 = 1 / 2 := rfl
  have hxStar1 : xStar 1 = 1 / 2 := rfl
  have hyStar0 : yStar 0 = 0 := rfl
  have hfeas_star : IsPortfolioFeasible F xStar yStar := by
    refine ⟨?_, ?_, fun i ↦ by fin_cases i <;> norm_num [xStar]⟩
    · ext j; fin_cases j
      rw [toEuclideanLin_coord, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply]
      erw [hF0, hF1, hxStar0]; simp [yStar]
    · simp [Fin.sum_univ_two, xStar]; norm_num
  have hobj_eval : ∀ (x' : EuclideanSpace ℝ (Fin 2)) (y' : EuclideanSpace ℝ (Fin 1)),
      IsPortfolioFeasible F x' y' →
      portfolioObjective D μ γ hγ x' y' - portfolioObjective D μ γ hγ xStar yStar =
        7 * (x' 0 - 1 / 2) ^ 2 := by
    rintro x' y' ⟨hy', hsum', _⟩
    have hx1 : x' 1 = 1 - x' 0 := by
      have hs := hsum'; simp only [Fin.sum_univ_two] at hs; linarith
    have hy0 : y' 0 = 2 * x' 0 - 1 := by
      have hy0' := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hy'
      rw [toEuclideanLin_coord, Fin.sum_univ_two] at hy0'
      simp only [Matrix.transpose_apply] at hy0'
      erw [hF0, hF1, hx1] at hy0'; linarith
    have hD_eval : ∀ z : EuclideanSpace ℝ (Fin 2),
        ⟪z, Matrix.toEuclideanLin D z⟫_ℝ = z 0 ^ 2 + 2 * z 1 ^ 2 := fun z ↦ by
      have hD00 : D 0 0 = 1 := rfl
      have hD01 : D 0 1 = 0 := rfl
      have hD10 : D 1 0 = 0 := rfl
      have hD11 : D 1 1 = 2 := rfl
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
        Fin.sum_univ_two, hD00, hD01, hD10, hD11]
      ring
    have hμ_eval : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪μ, z⟫_ℝ = 7 * z 0 + 8 * z 1 := fun z ↦ by
      have hμ0 : μ 0 = 7 := rfl
      have hμ1 : μ 1 = 8 := rfl
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, hμ0, hμ1]
      ring
    have hy_eval : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪w, w⟫_ℝ = w 0 ^ 2 := fun w ↦ by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      ring
    rw [portfolioObjective_eq, portfolioObjective_eq, hD_eval x', hD_eval xStar,
      hμ_eval x', hμ_eval xStar, hy_eval y', hy_eval yStar, hx1, hy0, hxStar0, hxStar1, hyStar0]
    simp only [γ, inv_one, one_mul]; ring
  have hport_opt : IsPortfolioPrimalOpt D μ γ hγ F xStar yStar := by
    refine ⟨hfeas_star, fun x' y' hfeas' ↦ ?_⟩
    have hdiff := hobj_eval x' y' hfeas'
    nlinarith [sq_nonneg (x' 0 - 1 / 2)]
  have hbdd_opt := (isPortfolioPrimalOpt_iff_boundedQPPrimalOpt D μ hγ F xStar yStar).mp hport_opt
  have hconic_opt := (isPortfolioPrimalOpt_iff_isConicQPPrimalOpt D μ hγ F xStar yStar).mp hport_opt
  exact ⟨D, F, μ, γ, hγ, xStar, yStar, hD_ne, hF_ne, hμ_ne, hx_ne, hD_psd, hport_opt,
    hbdd_opt, hconic_opt⟩

end Witnesses

end Papers.arxiv_2508_11869

end
