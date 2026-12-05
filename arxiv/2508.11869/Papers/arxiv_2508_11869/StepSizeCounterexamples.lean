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

public import Papers.arxiv_2508_11869.WolfeContraction

/-!
# Case-2 Counterexamples for Appendix A Stepsize and Fixed-Point Claims

Compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
disproving the common-fixed-point assumption in Lemma 3 (`\label{lem:conv_repl}`, `main.tex:828`
& `977`) and the mutual compatibility of Wolfe curvature with Lemma 3's step-size upper bound
(`main.tex:872` & `978`) in Xiong et al., *Solving Quadratic Programs via Deep Unrolled
Douglas-Rachford Splitting* (`arXiv:2508.11869v1`):

1. **`exists_disjoint_fixedPoints_drgdStepOp`**: strictly convex conic QP ($n = m = 1$, $P = [1]$,
   $A = [0]$, $c = [1]$, $b = [0]$, $c_1 = 1/4$, $c_2 = 9/10$, $\eta^k \equiv 1/8$) satisfying KKT,
   all Wolfe conditions, and Lemma 3's step-size bound $\eta^k \le 1 / L_{\mathrm{op}}^2$, yet
   $\mathrm{Fix}(T_0) \cap \mathrm{Fix}(T_1) = \emptyset$.
2. **`exists_wolfe_incompatible_with_lemma3_stepsize_bound`**: strictly positive-definite conic QP
   ($n = 2, m = 1$, $P = \mathrm{diag}(1, 9)$, $A = [1, 0]$, $c = (-1, 0)$, $b = 0$, $c_1 = 1/8$,
   $c_2 = 3/4$) admitting a KKT & primal optimal solution, where $L_{\mathrm{op}} \ge 10$ forces
   $\eta \le 1 / L_{\mathrm{op}}^2 \le 1/100$ while the Wolfe curvature condition at $(0, 0)$ forces
   $\eta \ge 5/104 > 1/100$.
3. **`exists_counterexample_lemma3_without_stepsize_bound`**: strictly positive-definite conic QP
   ($n = m = 1$, $P = [1] \succ 0$, $A = [0]$, $c = [0]$, $b = [1]$) with $w^* = (0, 4) \in
   \bigcap_{k \in \mathbb{N}} \mathrm{Fix}(T_k)$ and $\eta^k > 0$ violating $\eta^k \le 1 /
   L_{\mathrm{op}}^2$, where $\|w^{2m+1} - w^{2m}\| \ge 4/4563$ for all $m \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2508_11869.exists_disjoint_fixedPoints_drgdStepOp`
- `Papers.arxiv_2508_11869.exists_wolfe_incompatible_with_lemma3_stepsize_bound`
- `Papers.arxiv_2508_11869.exists_counterexample_lemma3_without_stepsize_bound`

## Source correspondence

- `main.tex`, Appendix A (`\label{lem:conv_repl}`, line 822–836,
  828 & 872; proof of Proposition 1, lines 977–978).
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

section StepSizeCounterexamples

private lemma posSemidef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun x ↦ by
    simp [dotProduct, mul_self_nonneg]

private lemma toEuclideanLin_coord {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix κ ι ℝ) (x : EuclideanSpace ℝ ι) (i : κ) :
    (Matrix.toEuclideanLin M x) i = ∑ j, M i j * x j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

private lemma norm_sq_fin1_sum (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    ‖v‖ ^ 2 = (v (Sum.inl 0)) ^ 2 + (v (Sum.inr 0)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]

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

private lemma fin1_idAdd_inl (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    idAddKktLinOp P A v (Sum.inl 0) =
      (1 + P 0 0) * v (Sum.inl 0) + A 0 0 * v (Sum.inr 0) := by
  rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inl,
    toEuclideanLin_coord, toEuclideanLin_coord]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Matrix.transpose_apply, kktPrimal_apply, kktDual_apply]; ring

private lemma fin1_idAdd_inr (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    idAddKktLinOp P A v (Sum.inr 0) = -A 0 0 * v (Sum.inl 0) + v (Sum.inr 0) := by
  rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inr, toEuclideanLin_coord]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, kktPrimal_apply]; ring

private lemma fin1_leastSquaresGrad_inl (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (c b : EuclideanSpace ℝ (Fin 1)) (w uT : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (leastSquaresGrad P A c b w uT) (Sum.inl 0) =
      (1 + P 0 0) * (idAddKktLinOp P A uT (Sum.inl 0) - (w (Sum.inl 0) - c 0)) -
        A 0 0 * (idAddKktLinOp P A uT (Sum.inr 0) - (w (Sum.inr 0) - b 0)) := by
  rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    kktVec_apply_inl, kktVec_apply_inr]; ring

private lemma fin1_leastSquaresGrad_inr (P A : Matrix (Fin 1) (Fin 1) ℝ)
    (c b : EuclideanSpace ℝ (Fin 1)) (w uT : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    (leastSquaresGrad P A c b w uT) (Sum.inr 0) =
      A 0 0 * (idAddKktLinOp P A uT (Sum.inl 0) - (w (Sum.inl 0) - c 0)) +
        (idAddKktLinOp P A uT (Sum.inr 0) - (w (Sum.inr 0) - b 0)) := by
  rw [leastSquaresGrad_apply, transposeIdAdd_apply_inr]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
    kktVec_apply_inl, kktVec_apply_inr]

/-- Counterexample refuting the common-fixed-point assumption $\bigcap_{k \in \mathbb{N}}
\mathrm{Fix}(T_k) \ne \emptyset$ in `main.tex:828` & `977` **under all Wolfe conditions and
Lemma 3's step-size upper bound**: for $n = m = 1, P = [1], A = [0], c = [1], b = [0]$ with
$c_1 = 1/4, c_2 = 9/10, \eta^k \equiv 1/8 < 1/4 = 1/\|I+M\|^2$, KKT solutions exist and all
Wolfe conditions and Lemma 3's step-size bound hold for every $k$, yet
$\mathrm{Fix}(T_0) \cap \mathrm{Fix}(T_1) = \emptyset$. -/
theorem exists_disjoint_fixedPoints_drgdStepOp :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ u₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
        -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone 1 1) u₀) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      (∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k)) ∧
      ∀ w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
        drgdStepOp P A c b (η 0) (drgdSeq P A c b η 0).uTilde w = w →
        drgdStepOp P A c b (η 1) (drgdSeq P A c b η 1).uTilde w = w → False := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1; let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let c₁ : ℝ := 1 / 4; let c₂ : ℝ := 9 / 10; let η : ℕ → ℝ := fun _ ↦ 1 / 8
  have hP : P.PosSemidef := posSemidef_one_fin1
  have hP_pd : P.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      simpa [P, dotProduct, mul_self_pos] using hx0
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
  let yStar : EuclideanSpace ℝ (Fin 1) := 0
  have hkkt : IsConicQPKKT P c A b xStar 0 yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨by simp [A, b, xStar], ?_,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp [yStar],
      by simp [yStar]⟩
    ext j; fin_cases j; simp [P, A, c, xStar, yStar, Matrix.toEuclideanLin]
  have hinc : -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
      Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : b - Matrix.toEuclideanLin A xStar = 0 := by simp [A, b, xStar]
    rwa [hs_eq]
  have hid_inl : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 0) = 2 * v (Sum.inl 0) := fun v ↦ by
    rw [fin1_idAdd_inl]; have hP0 : P 0 0 = 1 := rfl; have hA0 : A 0 0 = 0 := rfl
    rw [hP0, hA0]; ring
  have hid_inr : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inr 0) = v (Sum.inr 0) := fun v ↦ by
    rw [fin1_idAdd_inr]; have hA0 : A 0 0 = 0 := rfl; rw [hA0]; ring
  have hL_le : idAddKktLinOpNormBound P A ≤ 2 := by
    have hop : ‖(idAddKktLinOp P A).toContinuousLinearMap‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖idAddKktLinOp P A v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
        rw [norm_sq_fin1_sum, hid_inl, hid_inr, mul_pow (2 : ℝ) ‖v‖, norm_sq_fin1_sum]
        nlinarith [sq_nonneg (v (Sum.inr 0))]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))] at habs
    exact max_le (by norm_num) hop
  have hη_bd : ∀ k, 0 < η k ∧ η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2 := fun k ↦ by
    have hL2_le : idAddKktLinOpNormBound P A ^ 2 ≤ 4 := by
      nlinarith [(pos_idAddKktLinOpNormBound P A).le]
    have hL2_pos : 0 < idAddKktLinOpNormBound P A ^ 2 :=
      sq_pos_of_pos (pos_idAddKktLinOpNormBound P A)
    exact ⟨by norm_num [η],
      le_trans (by norm_num [η]) ((one_div_le_one_div (by norm_num) hL2_pos).mpr hL2_le)⟩
  have hgrad_inl : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inl 0) =
        2 * (2 * uT' (Sum.inl 0) - (w' (Sum.inl 0) - 1)) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inl, hid_inl]
    have hP0 : P 0 0 = 1 := rfl; have hA0 : A 0 0 = 0 := rfl; have hc0 : c 0 = 1 := rfl
    rw [hP0, hA0, hc0]; ring
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inr 0) = uT' (Sum.inr 0) - w' (Sum.inr 0) :=
    fun w' uT' ↦ by
      rw [fin1_leastSquaresGrad_inr, hid_inr]
      have hA0 : A 0 0 = 0 := rfl; have hb0 : b 0 = 0 := rfl; rw [hA0, hb0]; ring
  have hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k) := by
    intro k
    set w' := (drgdSeq P A c b η k).w; set uT' := (drgdSeq P A c b η k).uTilde
    set r₁ := 2 * uT' (Sum.inl 0) - (w' (Sum.inl 0) - 1)
    set r₂ := uT' (Sum.inr 0) - w' (Sum.inr 0)
    let g := leastSquaresGrad P A c b w' uT'; let uTNext := uT' - (1 / 8 : ℝ) • g
    have hg0 : g (Sum.inl 0) = 2 * r₁ := hgrad_inl w' uT'
    have hg1 : g (Sum.inr 0) = r₂ := hgrad_inr w' uT'
    have hun0 : uTNext (Sum.inl 0) = uT' (Sum.inl 0) - 1 / 4 * r₁ := by
      simp [uTNext, hg0]; ring
    have hun1 : uTNext (Sum.inr 0) = uT' (Sum.inr 0) - 1 / 8 * r₂ := by simp [uTNext, hg1]
    have hgn0 : leastSquaresGrad P A c b w' uTNext (Sum.inl 0) = r₁ := by
      rw [hgrad_inl, hun0]; ring
    have hgn1 : leastSquaresGrad P A c b w' uTNext (Sum.inr 0) = 7 / 8 * r₂ := by
      rw [hgrad_inr, hun1]; ring
    have hc0 : kktVec c b (Sum.inl 0) = 1 := rfl
    have hb0 : kktVec c b (Sum.inr 0) = 0 := rfl
    have hf0 : leastSquaresObj P A c b w' uT' = 1 / 2 * (r₁ ^ 2 + r₂ ^ 2) := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.sub_apply, PiLp.sub_apply, hid_inl, hid_inr, hc0, hb0]
      have h1 : 2 * uT' (Sum.inl 0) - (w' (Sum.inl 0) - 1) = r₁ := rfl
      have h2 : uT' (Sum.inr 0) - (w' (Sum.inr 0) - 0) = r₂ := by dsimp only [r₂]; ring
      rw [h1, h2]
    have hf1 : leastSquaresObj P A c b w' uTNext =
        1 / 2 * ((1 / 2 * r₁) ^ 2 + (7 / 8 * r₂) ^ 2) := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.sub_apply, PiLp.sub_apply, hid_inl, hid_inr, hun0, hun1, hc0, hb0]
      have h1 : 2 * (uT' (Sum.inl 0) - 1 / 4 * r₁) - (w' (Sum.inl 0) - 1) = 1 / 2 * r₁ := by
        dsimp only [r₁]; ring
      have h2 : uT' (Sum.inr 0) - 1 / 8 * r₂ - (w' (Sum.inr 0) - 0) = 7 / 8 * r₂ := by
        dsimp only [r₂]; ring
      rw [h1, h2]
    have hgnorm : ‖g‖ ^ 2 = (2 * r₁) ^ 2 + r₂ ^ 2 := by rw [norm_sq_fin1_sum, hg0, hg1]
    have hinner : ⟪leastSquaresGrad P A c b w' uTNext, g⟫_ℝ =
        r₁ * (2 * r₁) + (7 / 8 * r₂) * r₂ := by
      simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.inner_apply, conj_trivial, hgn0, hgn1, hg0, hg1]; ring
    rw [satisfiesWolfeConditions_iff]
    change leastSquaresObj P A c b w' uT' - leastSquaresObj P A c b w' uTNext ≥
        c₁ * (1 / 8) * ‖g‖ ^ 2 ∧
      ⟪leastSquaresGrad P A c b w' uTNext, g⟫_ℝ ≤ c₂ * ‖g‖ ^ 2
    rw [hf0, hf1, hgnorm, hinner]
    exact ⟨by nlinarith [sq_nonneg r₁, sq_nonneg r₂], by nlinarith [sq_nonneg r₁, sq_nonneg r₂]⟩
  refine ⟨P, A, c, b, c₁, c₂, η, hP, hP_pd, ⟨kktJoin xStar yStar, hinc⟩,
    by norm_num [c₁], by norm_num [c₁], by norm_num [c₂], by norm_num [c₂], hη_bd, hwolfe, ?_⟩
  intro w hfix0 hfix1
  have hphi_eq : ∀ uT w', drgdStepOp P A c b (1 / 8) uT w' = w' →
      (drgdPhi P A c b (1 / 8) uT w') (Sum.inl 0) = w' (Sum.inl 0) := by
    intro uT w' hfix
    have h0 : (1 / 2 : ℝ) •
        (w' + MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone 1 1)) 1
          (2 • drgdPhi P A c b (1 / 8) uT w' - w')) = w' := by
      rwa [← drgdStepOp_apply P A c b (1 / 8) uT w']
    have h1 : MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone 1 1)) 1
        (2 • drgdPhi P A c b (1 / 8) uT w' - w') = w' := by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (2 : ℝ) • v - w') h0
      rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, add_sub_cancel_left]
        at h2
      simpa [two_smul] using h2
    have hproj : projKktCone (2 • drgdPhi P A c b (1 / 8) uT w' - w') =
        drgdPhi P A c b (1 / 8) uT w' := by
      rw [← nearestPointProj_kktCone,
        proj_eq_half_id_add_cayleyOp (nonempty_kktCone 1 1) (isClosed_kktCone 1 1)
          (convex_kktCone 1 1), h1]
      ext idx
      simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]; ring
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ v (Sum.inl 0)) hproj
    simp only [projKktCone_apply_inl, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul,
      Nat.cast_ofNat] at hc
    linarith
  have hc0 := hphi_eq (drgdSeq P A c b η 0).uTilde w hfix0
  have hc1 := hphi_eq (drgdSeq P A c b η 1).uTilde w hfix1
  have hu0 : (drgdSeq P A c b η 0).uTilde = 0 := rfl
  have hw0 : (drgdSeq P A c b η 0).w = 0 := rfl
  have hw0_eq : w (Sum.inl 0) = -1 / 3 := by
    rw [hu0, drgdPhi_apply, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
      hgrad_inl] at hc0
    simp only [PiLp.zero_apply] at hc0; linarith
  have hu1_inl : (drgdSeq P A c b η 1).uTilde (Sum.inl 0) = -1 / 4 := by
    rw [drgdSeq_succ, drgdStep_apply, hu0, hw0]; dsimp only
    simp [PiLp.smul_apply, smul_eq_mul, hgrad_inl]; norm_num
  rw [drgdPhi_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl, hu1_inl, hw0_eq]
    at hc1
  norm_num at hc1

/-- Mutual incompatibility between the Wolfe curvature condition (`eq:line_search2`) and
Lemma 3's step-size upper bound (`main.tex:872` & `978`) on a strictly positive-definite conic QP:
for $n = 2, m = 1, P = \mathrm{diag}(1, 9), A = [1, 0], c = (-1, 0), b = 0, c_1 = 1/8, c_2 = 3/4$,
$P \succ 0$ and KKT & primal optimal solutions exist ($x^* = 0, s^* = 0, y^* = 1$), yet
$L_{\mathrm{op}} \ge 10$ forces $\eta \le 1 / L_{\mathrm{op}}^2 \le 1/100$ while the Wolfe
curvature condition at $(0, 0)$ forces $\eta \ge 5/104 > 1/100$. -/
theorem exists_wolfe_incompatible_with_lemma3_stepsize_bound :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A : Matrix (Fin 1) (Fin 2) ℝ)
      (c : EuclideanSpace ℝ (Fin 2)) (b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ xStar sStar yStar,
        IsConicQPKKT P c A b xStar sStar yStar ∧
        IsConicQPPrimalOpt P c A b xStar sStar ∧
        -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
          Optimization.normalCone (kktCone 2 1) (kktJoin xStar yStar)) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      ∀ η : ℝ, 0 < η → SatisfiesWolfeConditions P A c b 0 0 c₁ c₂ η →
        η ≤ 1 / idAddKktLinOpNormBound P A ^ 2 → False := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), (9 : ℝ)]
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (-1 : ℝ) else 0)
  let b : EuclideanSpace ℝ (Fin 1) := 0; let c₁ : ℝ := 1 / 8; let c₂ : ℝ := 3 / 4
  have hP_pd : P.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [P])
    fun x hx ↦ by
      simp only [P, dotProduct, Matrix.mulVec_diagonal, star_trivial, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
      rcases h01 with h0 | h1
      · linarith [mul_self_pos.mpr h0, sq_nonneg (x 1)]
      · linarith [sq_nonneg (x 0), mul_self_pos.mpr h1]
  have hP : P.PosSemidef := hP_pd.posSemidef
  let xStar : EuclideanSpace ℝ (Fin 2) := 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hkkt : IsConicQPKKT P c A b xStar 0 yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨by simp [A, b, xStar], ?_,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num [yStar],
      by simp [yStar]⟩
    ext i
    simp only [PiLp.add_apply, PiLp.zero_apply, toEuclideanLin_coord,
      Matrix.transpose_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [P, A, c, xStar, yStar]
  have hopt : IsConicQPPrimalOpt P c A b xStar 0 :=
    Optimization.isConicQPPrimalOpt_of_isConicQPKKT hP hkkt
  have hinc : -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
      Optimization.normalCone (kktCone 2 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : b - Matrix.toEuclideanLin A xStar = 0 := by simp [A, b, xStar]
    rwa [hs_eq]
  have hid_inl0 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 0) = 2 * v (Sum.inl 0) + v (Sum.inr 0) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inl,
      toEuclideanLin_coord, toEuclideanLin_coord]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply, kktPrimal_apply, kktDual_apply]
    have hP00 : P 0 0 = 1 := rfl; have hP01 : P 0 1 = 0 := rfl; have hA00 : A 0 0 = 1 := rfl
    rw [hP00, hP01, hA00]; ring
  have hid_inl1 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 1) = 10 * v (Sum.inl 1) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inl,
      toEuclideanLin_coord, toEuclideanLin_coord]
    simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply, kktPrimal_apply, kktDual_apply]
    have hP10 : P 1 0 = 0 := rfl; have hP11 : P 1 1 = 9 := rfl; have hA01 : A 0 1 = 0 := rfl
    rw [hP10, hP11, hA01]; ring
  have hid_inr0 : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inr 0) = -v (Sum.inl 0) + v (Sum.inr 0) := fun v ↦ by
    rw [idAddKktLinOp_apply, PiLp.add_apply, kktLinOp_apply_inr, toEuclideanLin_coord]
    simp only [Fin.sum_univ_two, kktPrimal_apply]
    have hA00 : A 0 0 = 1 := rfl; have hA01 : A 0 1 = 0 := rfl; rw [hA00, hA01]; ring
  have hL_ge : 10 ≤ idAddKktLinOpNormBound P A := by
    let e₁ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) := EuclideanSpace.single (Sum.inl 1) 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.single]
    have him_e₁ : ‖idAddKktLinOp P A e₁‖ = 10 := by
      have hsq : ‖idAddKktLinOp P A e₁‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
        rw [hid_inl0, hid_inl1, hid_inr0]; simp [e₁]; norm_num
      have habs : |‖idAddKktLinOp P A e₁‖| = 10 := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 10), sq_abs, hsq]; norm_num
      rwa [abs_of_nonneg (norm_nonneg _)] at habs
    have hbd := norm_idAddKktLinOp_le P A e₁
    rw [him_e₁, he₁_norm, mul_one] at hbd; exact hbd
  refine ⟨P, A, c, b, c₁, c₂, hP, hP_pd, ⟨xStar, 0, yStar, hkkt, hopt, hinc⟩,
    by norm_num [c₁], by norm_num [c₁], by norm_num [c₂], by norm_num [c₂], ?_⟩
  intro η hη hwolfe hη_ub
  have h100 : η ≤ 1 / 100 := by
    have hL2 : (100 : ℝ) ≤ idAddKktLinOpNormBound P A ^ 2 := by nlinarith
    exact hη_ub.trans ((one_div_le_one_div (sq_pos_of_pos (pos_idAddKktLinOpNormBound P A))
      (by norm_num)).mpr hL2)
  have hgrad_eval : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      leastSquaresGrad P A c b 0 v (Sum.inl 0) =
        2 * (2 * v (Sum.inl 0) + v (Sum.inr 0) - 1) - (-v (Sum.inl 0) + v (Sum.inr 0)) ∧
      leastSquaresGrad P A c b 0 v (Sum.inl 1) = 10 * (10 * v (Sum.inl 1)) ∧
      leastSquaresGrad P A c b 0 v (Sum.inr 0) =
        (2 * v (Sum.inl 0) + v (Sum.inr 0) - 1) + (-v (Sum.inl 0) + v (Sum.inr 0)) := by
    intro v
    have hP00 : P 0 0 = 1 := rfl; have hP01 : P 0 1 = 0 := rfl
    have hP10 : P 1 0 = 0 := rfl; have hP11 : P 1 1 = 9 := rfl
    have hA00 : A 0 0 = 1 := rfl; have hA01 : A 0 1 = 0 := rfl
    have hc0 : c 0 = -1 := rfl; have hc1 : c 1 = 0 := rfl; have hb0 : b 0 = 0 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl]
      simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, kktVec_apply_inl, kktVec_apply_inr]
      rw [hid_inl0, hid_inl1, hid_inr0]; simp only [PiLp.zero_apply]
      rw [hP00, hP10, hA00, hc0, hc1, hb0]; ring
    · rw [leastSquaresGrad_apply, transposeIdAdd_apply_inl]
      simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        PiLp.sub_apply, kktVec_apply_inl, kktVec_apply_inr]
      rw [hid_inl0, hid_inl1, hid_inr0]; simp only [PiLp.zero_apply]
      rw [hP01, hP11, hA01, hc0, hc1, hb0]; ring
    · rw [leastSquaresGrad_apply, transposeIdAdd_apply_inr]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, kktVec_apply_inl, kktVec_apply_inr]
      rw [hid_inl0, hid_inl1, hid_inr0]; simp only [PiLp.zero_apply]
      rw [hA00, hA01, hc0, hc1, hb0]; ring
  have hg_inl0 : leastSquaresGrad P A c b 0 0 (Sum.inl 0) = -2 := by
    rw [(hgrad_eval 0).1]; simp only [PiLp.zero_apply]; norm_num
  have hg_inl1 : leastSquaresGrad P A c b 0 0 (Sum.inl 1) = 0 := by
    rw [(hgrad_eval 0).2.1]; simp only [PiLp.zero_apply]; norm_num
  have hg_inr0 : leastSquaresGrad P A c b 0 0 (Sum.inr 0) = -1 := by
    rw [(hgrad_eval 0).2.2]; simp only [PiLp.zero_apply]; norm_num
  have hgn_inl0 : leastSquaresGrad P A c b 0 (0 - η • leastSquaresGrad P A c b 0 0) (Sum.inl 0) =
      11 * η - 2 := by
    rw [(hgrad_eval _).1]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hg_inl0, hg_inr0]
    ring
  have hgn_inl1 : leastSquaresGrad P A c b 0 (0 - η • leastSquaresGrad P A c b 0 0) (Sum.inl 1) =
      0 := by
    rw [(hgrad_eval _).2.1]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hg_inl1]; ring
  have hgn_inr0 : leastSquaresGrad P A c b 0 (0 - η • leastSquaresGrad P A c b 0 0) (Sum.inr 0) =
      4 * η - 1 := by
    rw [(hgrad_eval _).2.2]
    simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, hg_inl0, hg_inr0]
    ring
  have hcurv := (satisfiesWolfeConditions_iff _ _ _ _ _ _ _ _ _).mp hwolfe |>.2
  have hinner : ⟪leastSquaresGrad P A c b 0 (0 - η • leastSquaresGrad P A c b 0 0),
      leastSquaresGrad P A c b 0 0⟫_ℝ = 5 - 26 * η := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply, conj_trivial,
      hgn_inl0, hgn_inl1, hgn_inr0, hg_inl0, hg_inl1, hg_inr0]; ring
  have hgnorm : ‖leastSquaresGrad P A c b 0 0‖ ^ 2 = 5 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs, hg_inl0, hg_inl1, hg_inr0]; norm_num
  rw [hinner, hgnorm] at hcurv
  dsimp only [c₂] at hcurv
  linarith

/-- Counterexample showing that Lemma 3 (`\label{lem:conv_repl}`, `main.tex:822-836`) fails
without its repaired step-size upper bound $\eta^k \le 1 / L_{\mathrm{op}}^2$ (omitted from the
statement box in `main.tex:822-836`): for $n = m = 1, P = [1] \succ 0, A = [0], c = [0],
b = [1]$ with $w^* = (0, 4)$ and $\eta^k = \frac{4 - \tilde{u}_y^k}{3 - \tilde{u}_y^k} > 0$,
KKT solutions exist ($x^* = 0, s^* = 1, y^* = 0$) and $w^* \in \bigcap_{k \in \mathbb{N}}
\mathrm{Fix}(T_k)$ is a common fixed point across all $k$, yet $\|w^{2m+1} - w^{2m}\| \ge
\frac{4}{4563}$ for all $m \in \mathbb{N}$. -/
theorem exists_counterexample_lemma3_without_stepsize_bound :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (η : ℕ → ℝ)
      (wStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ xStar sStar yStar,
        IsConicQPKKT P c A b xStar sStar yStar ∧
        IsConicQPPrimalOpt P c A b xStar sStar ∧
        -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
          Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar)) ∧
      (∀ k, 0 < η k) ∧
      (∀ k, drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar) ∧
      ¬ Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖ ^ 2) ∧
      ¬ Tendsto (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)
        atTop (𝓝 0) := by
  let P : Matrix (Fin 1) (Fin 1) ℝ := 1
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0
  let c : EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let wStar : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ : Fin 1 ↦ (4 : ℝ)))
  let stateSeq : ℕ → DRGDState 1 1 := Nat.rec (drgdInitState 1 1) fun _ st ↦
    drgdStep P A c b ((4 - st.uTilde (Sum.inr 0)) / (3 - st.uTilde (Sum.inr 0))) st
  let η : ℕ → ℝ := fun k ↦
    (4 - (stateSeq k).uTilde (Sum.inr 0)) / (3 - (stateSeq k).uTilde (Sum.inr 0))
  have hseq_eq : ∀ k : ℕ, drgdSeq P A c b η k = stateSeq k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [drgdSeq_succ, ih]
  have hP : P.PosSemidef := posSemidef_one_fin1
  have hP_pd : P.PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      simpa [P, dotProduct, mul_self_pos] using hx0
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  let yStar : EuclideanSpace ℝ (Fin 1) := 0
  have hkkt : IsConicQPKKT P c A b xStar b yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨?_, ?_,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num [b],
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp [yStar],
      by simp [yStar]⟩
    · ext j; fin_cases j; simp [A, b, xStar, Matrix.toEuclideanLin]
    · ext j; fin_cases j; simp [P, A, c, xStar, yStar, Matrix.toEuclideanLin]
  have hopt : IsConicQPPrimalOpt P c A b xStar b :=
    Optimization.isConicQPPrimalOpt_of_isConicQPKKT hP hkkt
  have hinc : -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
      Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : b - Matrix.toEuclideanLin A xStar = b := by
      ext j; fin_cases j; simp [A, b, xStar, Matrix.toEuclideanLin]
    rwa [hs_eq]
  have hid_inl : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inl 0) = 2 * v (Sum.inl 0) := fun v ↦ by
    rw [fin1_idAdd_inl]; have hP0 : P 0 0 = 1 := rfl; have hA0 : A 0 0 = 0 := rfl
    rw [hP0, hA0]; ring
  have hid_inr : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp P A v (Sum.inr 0) = v (Sum.inr 0) := fun v ↦ by
    rw [fin1_idAdd_inr]; have hA0 : A 0 0 = 0 := rfl; rw [hA0]; ring
  have hgrad_inl : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inl 0) =
        2 * (2 * uT' (Sum.inl 0) - w' (Sum.inl 0)) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inl, hid_inl]
    have hP0 : P 0 0 = 1 := rfl; have hA0 : A 0 0 = 0 := rfl; have hc0 : c 0 = 0 := rfl
    rw [hP0, hA0, hc0]; ring
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad P A c b w' uT') (Sum.inr 0) =
        uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inr, hid_inr]
    have hA0 : A 0 0 = 0 := rfl; have hb0 : b 0 = 1 := rfl; rw [hA0, hb0]; ring
  have hinv : ∀ m : ℕ,
      (stateSeq (2 * m)).uTilde (Sum.inl 0) = 0 ∧
      (stateSeq (2 * m)).w (Sum.inl 0) = 0 ∧
      (stateSeq (2 * m)).uTilde (Sum.inr 0) = (stateSeq (2 * m)).w (Sum.inr 0) ∧
      0 ≤ (stateSeq (2 * m)).w (Sum.inr 0) ∧
      (stateSeq (2 * m)).w (Sum.inr 0) ≤ 2 - 2 / 39 ∧
      (stateSeq (2 * m + 1)).uTilde (Sum.inl 0) = 0 ∧
      (stateSeq (2 * m + 1)).w (Sum.inl 0) = 0 ∧
      (stateSeq (2 * m + 1)).uTilde (Sum.inr 0) ≤ 0 ∧
      (stateSeq (2 * m + 1)).w (Sum.inr 0) =
        (4 - (stateSeq (2 * m)).w (Sum.inr 0)) / (3 - (stateSeq (2 * m)).w (Sum.inr 0)) := by
    have htwo : ∀ st : DRGDState 1 1,
        let x := st.w (Sum.inr 0)
        st.uTilde (Sum.inl 0) = 0 → st.w (Sum.inl 0) = 0 → st.uTilde (Sum.inr 0) = x →
        0 ≤ x → x ≤ 2 - 2 / 39 →
        let st₁ := drgdStep P A c b ((4 - st.uTilde (Sum.inr 0)) / (3 - st.uTilde (Sum.inr 0))) st
        let st₂ := drgdStep P A c b
          ((4 - st₁.uTilde (Sum.inr 0)) / (3 - st₁.uTilde (Sum.inr 0))) st₁
        st₁.uTilde (Sum.inl 0) = 0 ∧ st₁.w (Sum.inl 0) = 0 ∧ st₁.uTilde (Sum.inr 0) ≤ 0 ∧
        st₁.w (Sum.inr 0) = (4 - x) / (3 - x) ∧
        st₂.uTilde (Sum.inl 0) = 0 ∧ st₂.w (Sum.inl 0) = 0 ∧
        st₂.uTilde (Sum.inr 0) = st₂.w (Sum.inr 0) ∧
        0 ≤ st₂.w (Sum.inr 0) ∧ st₂.w (Sum.inr 0) ≤ 2 - 2 / 39 := by
      intro st x huTx hwx huTy hx0 hx2 st₁ st₂
      have hx_lt3 : x < 3 := by linarith
      have hx3_ne : 3 - x ≠ 0 := sub_ne_zero.mpr hx_lt3.ne'
      have h1_ux : st₁.uTilde (Sum.inl 0) = 0 := by
        simp [st₁, drgdStep_uTilde, hgrad_inl, huTx, hwx]
      have h1_wx : st₁.w (Sum.inl 0) = 0 := by
        simp [st₁, drgdStep_w, hgrad_inl, huTx, hwx]
      have h1_uy : st₁.uTilde (Sum.inr 0) = -((2 - x) ^ 2 / (3 - x)) := by
        simp only [st₁, drgdStep_uTilde, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hgrad_inr, huTy]
        rw [← neg_div]
        exact eq_div_of_mul_eq hx3_ne (by
          rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hx3_ne]; ring)
      have h1_uy_le : st₁.uTilde (Sum.inr 0) ≤ 0 := by
        rw [h1_uy, neg_nonpos]
        exact div_nonneg (sq_nonneg _) (by linarith)
      have h1_arg : 2 * st₁.uTilde (Sum.inr 0) - st.w (Sum.inr 0) ≤ 0 := by
        change 2 * st₁.uTilde (Sum.inr 0) - x ≤ 0
        linarith
      have h1_wy : st₁.w (Sum.inr 0) = (4 - x) / (3 - x) := by
        change st.w (Sum.inr 0) +
            (projKktCone (2 • st₁.uTilde - st.w) (Sum.inr 0) - st₁.uTilde (Sum.inr 0)) =
          (4 - x) / (3 - x)
        rw [projKktCone_apply_inr, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
          max_eq_left h1_arg, h1_uy]
        change x + (0 - -((2 - x) ^ 2 / (3 - x))) = (4 - x) / (3 - x)
        exact eq_div_of_mul_eq hx3_ne (by
          rw [add_mul, zero_sub, neg_neg, div_mul_cancel₀ _ hx3_ne]; ring)
      have hden2_pos : 0 < x ^ 2 - 7 * x + 13 := by
        nlinarith [sq_nonneg (x - 7 / 2)]
      have hden2_ne : x ^ 2 - 7 * x + 13 ≠ 0 := hden2_pos.ne'
      have h2_ux : st₂.uTilde (Sum.inl 0) = 0 := by
        simp [st₂, drgdStep_uTilde, hgrad_inl, h1_ux, h1_wx]
      have h2_wx : st₂.w (Sum.inl 0) = 0 := by
        simp [st₂, drgdStep_w, hgrad_inl, h1_ux, h1_wx]
      have h4uy : 4 - st₁.uTilde (Sum.inr 0) = (4 - x) ^ 2 / (3 - x) := by
        rw [h1_uy]
        exact eq_div_of_mul_eq hx3_ne (by
          rw [sub_mul, neg_mul, div_mul_cancel₀ _ hx3_ne]; ring)
      have h3uy : 3 - st₁.uTilde (Sum.inr 0) = (x ^ 2 - 7 * x + 13) / (3 - x) := by
        rw [h1_uy]
        exact eq_div_of_mul_eq hx3_ne (by
          rw [sub_mul, neg_mul, div_mul_cancel₀ _ hx3_ne]; ring)
      have hη1 : (4 - st₁.uTilde (Sum.inr 0)) / (3 - st₁.uTilde (Sum.inr 0)) =
          (4 - x) ^ 2 / (x ^ 2 - 7 * x + 13) := by
        rw [h4uy, h3uy, div_div_div_cancel_right₀ hx3_ne]
      have hres1 : st₁.uTilde (Sum.inr 0) - (st₁.w (Sum.inr 0) - 1) =
          -(x ^ 2 - 4 * x + 5) / (3 - x) := by
        rw [h1_uy, h1_wy]
        refine eq_div_of_mul_eq hx3_ne ?_
        calc (-((2 - x) ^ 2 / (3 - x)) - ((4 - x) / (3 - x) - 1)) * (3 - x)
            = -(((2 - x) ^ 2 / (3 - x)) * (3 - x)) -
              (((4 - x) / (3 - x)) * (3 - x) - (3 - x)) := by ring
          _ = -(2 - x) ^ 2 - ((4 - x) - (3 - x)) := by
            rw [div_mul_cancel₀ _ hx3_ne, div_mul_cancel₀ _ hx3_ne]
          _ = -(x ^ 2 - 4 * x + 5) := by ring
      have h2_uy : st₂.uTilde (Sum.inr 0) =
          (-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) / ((3 - x) * (x ^ 2 - 7 * x + 13)) := by
        have hstep_uy : st₂.uTilde (Sum.inr 0) =
            st₁.uTilde (Sum.inr 0) -
              ((4 - st₁.uTilde (Sum.inr 0)) / (3 - st₁.uTilde (Sum.inr 0))) *
                (st₁.uTilde (Sum.inr 0) - (st₁.w (Sum.inr 0) - 1)) := by
          simp only [st₂, drgdStep_uTilde, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inr]
        rw [hstep_uy, hη1, hres1, h1_uy]
        refine eq_div_of_mul_eq (mul_ne_zero hx3_ne hden2_ne) ?_
        calc (-((2 - x) ^ 2 / (3 - x)) -
              ((4 - x) ^ 2 / (x ^ 2 - 7 * x + 13)) * (-(x ^ 2 - 4 * x + 5) / (3 - x))) *
              ((3 - x) * (x ^ 2 - 7 * x + 13))
            = -(((2 - x) ^ 2 / (3 - x)) * (3 - x)) * (x ^ 2 - 7 * x + 13) +
              (((4 - x) ^ 2 / (x ^ 2 - 7 * x + 13)) * (x ^ 2 - 7 * x + 13)) *
                ((x ^ 2 - 4 * x + 5) / (3 - x) * (3 - x)) := by ring
          _ = -(2 - x) ^ 2 * (x ^ 2 - 7 * x + 13) +
              (4 - x) ^ 2 * (x ^ 2 - 4 * x + 5) := by
            rw [div_mul_cancel₀ _ hx3_ne, div_mul_cancel₀ _ hden2_ne, div_mul_cancel₀ _ hx3_ne]
          _ = -x ^ 3 + 8 * x ^ 2 - 24 * x + 28 := by ring
      have h2_arg_eq : 2 * st₂.uTilde (Sum.inr 0) - st₁.w (Sum.inr 0) =
          ((3 - x) * (1 - x) ^ 2 + 1) / ((3 - x) * (x ^ 2 - 7 * x + 13)) := by
        rw [h2_uy, h1_wy]
        refine eq_div_of_mul_eq (mul_ne_zero hx3_ne hden2_ne) ?_
        calc (2 * ((-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) / ((3 - x) * (x ^ 2 - 7 * x + 13))) -
              (4 - x) / (3 - x)) * ((3 - x) * (x ^ 2 - 7 * x + 13))
            = 2 * (((-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) /
                ((3 - x) * (x ^ 2 - 7 * x + 13))) * ((3 - x) * (x ^ 2 - 7 * x + 13))) -
              (((4 - x) / (3 - x)) * (3 - x)) * (x ^ 2 - 7 * x + 13) := by ring
          _ = 2 * (-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) - (4 - x) * (x ^ 2 - 7 * x + 13) := by
            rw [div_mul_cancel₀ _ (mul_ne_zero hx3_ne hden2_ne), div_mul_cancel₀ _ hx3_ne]
          _ = (3 - x) * (1 - x) ^ 2 + 1 := by ring
      have h2_arg_nn : 0 ≤ 2 * st₂.uTilde (Sum.inr 0) - st₁.w (Sum.inr 0) := by
        rw [h2_arg_eq]
        exact div_nonneg (by positivity) (mul_nonneg (by linarith) hden2_pos.le)
      have h2_wy : st₂.w (Sum.inr 0) = st₂.uTilde (Sum.inr 0) := by
        change st₁.w (Sum.inr 0) +
            (projKktCone (2 • st₂.uTilde - st₁.w) (Sum.inr 0) - st₂.uTilde (Sum.inr 0)) =
          st₂.uTilde (Sum.inr 0)
        rw [projKktCone_apply_inr, PiLp.sub_apply, PiLp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
          max_eq_right h2_arg_nn]
        ring
      have h2_uy_nn : 0 ≤ st₂.uTilde (Sum.inr 0) := by
        have h1_wy_pos : 0 < st₁.w (Sum.inr 0) := by
          rw [h1_wy]; exact div_pos (by linarith) (by linarith)
        linarith
      have h2_uy_le : st₂.uTilde (Sum.inr 0) ≤ 2 - 2 / 39 := by
        have hgap : (2 - 2 / 39 : ℝ) - st₂.uTilde (Sum.inr 0) =
            (39 * ((2 - x) * (4 - x) * (6 - x) + 2) -
              2 * ((3 - x) * (x ^ 2 - 7 * x + 13))) /
              (39 * ((3 - x) * (x ^ 2 - 7 * x + 13))) := by
          rw [h2_uy]
          refine eq_div_of_mul_eq (mul_ne_zero (by norm_num) (mul_ne_zero hx3_ne hden2_ne)) ?_
          calc ((2 - 2 / 39 : ℝ) -
                (-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) / ((3 - x) * (x ^ 2 - 7 * x + 13))) *
                (39 * ((3 - x) * (x ^ 2 - 7 * x + 13)))
              = 76 * ((3 - x) * (x ^ 2 - 7 * x + 13)) -
                39 * (((-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) /
                  ((3 - x) * (x ^ 2 - 7 * x + 13))) * ((3 - x) * (x ^ 2 - 7 * x + 13))) := by ring
            _ = 76 * ((3 - x) * (x ^ 2 - 7 * x + 13)) -
                39 * (-x ^ 3 + 8 * x ^ 2 - 24 * x + 28) := by
              rw [div_mul_cancel₀ _ (mul_ne_zero hx3_ne hden2_ne)]
            _ = 39 * ((2 - x) * (4 - x) * (6 - x) + 2) -
                2 * ((3 - x) * (x ^ 2 - 7 * x + 13)) := by ring
        have hnum : 0 ≤ 39 * ((2 - x) * (4 - x) * (6 - x) + 2) -
            2 * ((3 - x) * (x ^ 2 - 7 * x + 13)) := by
          have h1 : 0 ≤ (2 - x) * (4 - x) * (6 - x) :=
            mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have h2 : (3 - x) * (x ^ 2 - 7 * x + 13) ≤ 39 := by nlinarith [sq_nonneg x]
          linarith
        have hden : 0 < 39 * ((3 - x) * (x ^ 2 - 7 * x + 13)) := by positivity
        linarith [div_nonneg hnum hden.le]
      exact ⟨h1_ux, h1_wx, h1_uy_le, h1_wy, h2_ux, h2_wx, h2_wy.symm, h2_wy ▸ h2_uy_nn,
        h2_wy ▸ h2_uy_le⟩
    intro m
    induction m with
    | zero =>
      have h0 := htwo (drgdInitState 1 1) rfl rfl rfl (le_refl 0) (by norm_num)
      refine ⟨rfl, rfl, rfl, le_refl 0, by change (0 : ℝ) ≤ 2 - 2 / 39; norm_num, ?_⟩
      change (drgdStep P A c b
        ((4 - (drgdInitState 1 1).uTilde (Sum.inr 0)) /
          (3 - (drgdInitState 1 1).uTilde (Sum.inr 0))) (drgdInitState 1 1)).uTilde
          (Sum.inl 0) = 0 ∧ _
      exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1⟩
    | succ m ih =>
      rcases ih with ⟨hux, hwx, huy, hx0, hx2, _⟩
      have hstep1 := htwo (stateSeq (2 * m)) hux hwx huy hx0 hx2
      have hev_ux : (stateSeq (2 * (m + 1))).uTilde (Sum.inl 0) = 0 := by
        simpa [stateSeq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using hstep1.2.2.2.2.1
      have hev_wx : (stateSeq (2 * (m + 1))).w (Sum.inl 0) = 0 := by
        simpa [stateSeq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using hstep1.2.2.2.2.2.1
      have hev_uy : (stateSeq (2 * (m + 1))).uTilde (Sum.inr 0) =
          (stateSeq (2 * (m + 1))).w (Sum.inr 0) := by
        simpa [stateSeq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using hstep1.2.2.2.2.2.2.1
      have hev_x0 : 0 ≤ (stateSeq (2 * (m + 1))).w (Sum.inr 0) := by
        simpa [stateSeq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
          hstep1.2.2.2.2.2.2.2.1
      have hev_x2 : (stateSeq (2 * (m + 1))).w (Sum.inr 0) ≤ 2 - 2 / 39 := by
        simpa [stateSeq, show 2 * (m + 1) = (2 * m + 1) + 1 by omega] using
          hstep1.2.2.2.2.2.2.2.2
      have hstep2 := htwo (stateSeq (2 * (m + 1))) hev_ux hev_wx hev_uy hev_x0 hev_x2
      refine ⟨hev_ux, hev_wx, hev_uy, hev_x0, hev_x2, ?_⟩
      change (drgdStep P A c b
        ((4 - (stateSeq (2 * (m + 1))).uTilde (Sum.inr 0)) /
          (3 - (stateSeq (2 * (m + 1))).uTilde (Sum.inr 0)))
        (stateSeq (2 * (m + 1)))).uTilde (Sum.inl 0) = 0 ∧ _
      exact ⟨hstep2.1, hstep2.2.1, hstep2.2.2.1, hstep2.2.2.2.1⟩
  have h_uy_le2 : ∀ k : ℕ, (stateSeq k).uTilde (Sum.inr 0) ≤ 2 := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul]
      have huy := (hinv m).2.2.1
      have hx2 := (hinv m).2.2.2.2.1
      linarith
    · exact le_trans (hinv m).2.2.2.2.2.2.2.1 (by norm_num)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by
    dsimp only [η]
    have hk := h_uy_le2 k
    exact div_pos (by linarith) (by linarith)
  have hwStar : ∀ k : ℕ,
      drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar := by
    intro k
    rw [← lemma2_drgdStep_w_eq P A c b (η k) ⟨(drgdSeq P A c b η k).uTilde, 0, wStar⟩,
      drgdStep_w, ← drgdPhi_apply]
    have hphi : drgdPhi P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar := by
      have hk := h_uy_le2 k
      have h3ne : 3 - (stateSeq k).uTilde (Sum.inr 0) ≠ 0 := by linarith
      ext idx; rcases idx with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0
      · have hux : (drgdSeq P A c b η k).uTilde (Sum.inl 0) = 0 := by
          rw [hseq_eq]
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · rw [← two_mul]; exact (hinv m).1
          · exact (hinv m).2.2.2.2.2.1
        have hwx : wStar (Sum.inl 0) = 0 := rfl
        rw [drgdPhi_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl, hux, hwx]
        ring
      · have hwy : wStar (Sum.inr 0) = 4 := rfl
        rw [drgdPhi_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inr, hseq_eq, hwy]
        dsimp only [η]
        field_simp [h3ne]; ring
    rw [hphi]
    have hproj : projKktCone (2 • wStar - wStar) = wStar := by
      ext idx; rcases idx with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0
      · simp [two_smul]
      · simp [two_smul, wStar]
    rw [hproj, sub_self, add_zero]
  have hstep_norm : ∀ m : ℕ,
      (4 / 4563 : ℝ) ≤
        ‖(drgdSeq P A c b η (2 * m + 1)).w - (drgdSeq P A c b η (2 * m)).w‖ := fun m ↦ by
    rw [hseq_eq, hseq_eq]
    rcases hinv m with ⟨_, _, _, hx0, hx2, _, _, _, hwy⟩
    set x := (stateSeq (2 * m)).w (Sum.inr 0)
    have hdiff : (stateSeq (2 * m + 1)).w (Sum.inr 0) - x = (2 - x) ^ 2 / (3 - x) := by
      rw [hwy]; field_simp [show 3 - x ≠ 0 by linarith]; ring
    have hlb : (4 / 4563 : ℝ) ≤ (2 - x) ^ 2 / (3 - x) := by
      have hnum : (4 / 1521 : ℝ) ≤ (2 - x) ^ 2 := by nlinarith
      have hden : 0 < 3 - x := by linarith
      have hden_le : 3 - x ≤ 3 := by linarith
      calc (4 / 4563 : ℝ) = (4 / 1521 : ℝ) / 3 := by norm_num
        _ ≤ (2 - x) ^ 2 / 3 := div_le_div_of_nonneg_right hnum (by norm_num)
        _ ≤ (2 - x) ^ 2 / (3 - x) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden hden_le
    have habs : |((stateSeq (2 * m + 1)).w - (stateSeq (2 * m)).w) (Sum.inr 0)| ≤
        ‖(stateSeq (2 * m + 1)).w - (stateSeq (2 * m)).w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
        ((stateSeq (2 * m + 1)).w - (stateSeq (2 * m)).w) (Sum.inr 0)
    simp only [PiLp.sub_apply] at habs
    change |(stateSeq (2 * m + 1)).w (Sum.inr 0) - x| ≤ _ at habs
    rw [hdiff, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))] at habs
    exact hlb.trans habs
  have hsub : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
  have hnot_tendsto :
      ¬ Tendsto (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)
        atTop (𝓝 0) := fun hlim ↦ by
    linarith [ge_of_tendsto (hlim.comp hsub) (Eventually.of_forall hstep_norm)]
  have hnot_sum :
      ¬ Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖ ^ 2) :=
    fun hsum ↦ hnot_tendsto <| by
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsum.tendsto_atTop_zero.sqrt
  exact ⟨P, A, c, b, η, wStar, hP, hP_pd, ⟨xStar, b, yStar, hkkt, hopt, hinc⟩,
    hη_pos, hwStar, hnot_sum, hnot_tendsto⟩

end StepSizeCounterexamples

end Papers.arxiv_2508_11869

end
