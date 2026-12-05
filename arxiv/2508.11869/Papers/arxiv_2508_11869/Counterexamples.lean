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

public import Papers.arxiv_2508_11869.Network
public import Papers.arxiv_2508_11869.WolfeContraction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Case-2 Counterexamples for Proposition 1 and DR-GD Net Under Wolfe Line Search

Compiling counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
disproving the unconditioned Proposition 1 claim (`\label{prop:convergence}`, `main.tex:320-324`),
its zero-initialized DR-GD Net emulation, and the literal Algorithm 3 initialization
`drgdNetInit c b 1` (`alg:network`, `main.tex:335, 365-366`) in Xiong et al., *Solving Quadratic
Programs via Deep Unrolled Douglas-Rachford Splitting* (`arXiv:2508.11869v1`):

1. **`exists_counterexample_proposition1_wolfe`**: strictly positive-definite conic QP ($n = m = 1$,
   $P = [1] \succ 0$, $A = [0]$, $c = [0]$, $b = [1]$, $c_1 = 1/8$, $c_2 = 3/4$,
   $\eta^k \equiv 3/2$) admitting a KKT & primal optimal solution ($x^* = 0, s^* = 1, y^* = 0$),
   satisfying both weak Wolfe (`SatisfiesWolfeConditions`) and strong Wolfe
   (`Optimization.SatisfiesStrongWolfe`) at every iteration $k$, yet $\{u^k\}$, $\{kktDual(u^k)\}$
   diverge and $\sum_{k \in \mathbb{N}} \|w^{k+1} - w^k\| = +\infty$.
2. **`drgdNet_zeroInit_diverges_under_wolfe`**: zero-initialized $L$-layer DR-GD Net emulation
   `colMatrixToVec ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * 1)` diverges on the same
   strictly positive-definite Wolfe instance.
3. **`drgdNet_diverges_under_wolfe`**: literal Algorithm 3 initialization `drgdNetInit c b 1`
   ($\tilde{u}^0 = (0, 0)$, $u^0 = (0, 1)$, $w^0 = (0, 0)$) on the strictly positive-definite
   coupled conic QP ($n = m = 1$, $P = [1/10] \succ 0$, $A = [2]$, $c = [0]$, $b = [-1]$,
   $c_1 = 1/10$, $c_2 = 4/5$, $\eta^k \equiv 1/3$) admitting a KKT & primal optimal solution
   ($x^* = -1/2, s^* = 0, y^* = 1/40$), satisfying both weak and strong Wolfe globally at every
   step, yet `colMatrixToVec ((drgdNetEmulateRun P A c b η L).u * 1)` diverges as $L \to \infty$.

## Main declarations

- `Papers.arxiv_2508_11869.exists_counterexample_proposition1_wolfe`
- `Papers.arxiv_2508_11869.drgdNet_zeroInit_diverges_under_wolfe`
- `Papers.arxiv_2508_11869.drgdNet_diverges_under_wolfe`

## Source correspondence

- `main.tex`, Section 4 (`\label{prop:convergence}`, lines
  320–324; `alg:network`, lines 331–366) and Appendix A (lines 920–1018).
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

section Counterexamples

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

private lemma strongWolfe_leastSquares_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (w uTilde : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    {c₁ c₂ η : ℝ} (hη : 0 < η) :
    Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ leastSquaresObj P A c b w
          (uTilde - t • leastSquaresGrad P A c b w uTilde)) c₁ c₂ η ↔
      leastSquaresObj P A c b w uTilde -
          leastSquaresObj P A c b w (uTilde - η • leastSquaresGrad P A c b w uTilde) ≥
        c₁ * η * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 ∧
      |⟪leastSquaresGrad P A c b w (uTilde - η • leastSquaresGrad P A c b w uTilde),
          leastSquaresGrad P A c b w uTilde⟫_ℝ| ≤
        c₂ * ‖leastSquaresGrad P A c b w uTilde‖ ^ 2 := by
  let g := leastSquaresGrad P A c b w uTilde
  let φ : ℝ → ℝ := fun t ↦ leastSquaresObj P A c b w (uTilde - t • g)
  have hderiv :
      ∀ t : ℝ, HasDerivAt φ (-⟪leastSquaresGrad P A c b w (uTilde - t • g), g⟫_ℝ) t := by
    intro t
    have hline := (hasDerivAt_const t uTilde).sub ((hasDerivAt_id t).smul_const g)
    have hcomp :=
      (hasFDerivAt_leastSquaresObj P A c b w (uTilde - t • g)).comp_hasDerivAt t hline
    change HasDerivAt φ _ t
    exact hcomp.congr_deriv (by simp [innerSL_apply_apply, inner_neg_right])
  have h0 : HasDerivAt φ (-‖g‖ ^ 2) 0 := by
    simpa [g, real_inner_self_eq_norm_sq] using hderiv 0
  rw [Optimization.satisfiesStrongWolfe_iff_of_hasDerivAt h0 (hderiv η)]
  have hφ0 : φ 0 = leastSquaresObj P A c b w uTilde := by simp [φ]
  have hφη : φ η = leastSquaresObj P A c b w (uTilde - η • g) := rfl
  rw [hφ0, hφη, abs_neg, abs_neg, abs_of_nonneg (sq_nonneg ‖g‖)]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hη, by linarith, h2⟩⟩

private def cex1P : Matrix (Fin 1) (Fin 1) ℝ := 1
private def cex1A : Matrix (Fin 1) (Fin 1) ℝ := 0
private noncomputable def cex1c : EuclideanSpace ℝ (Fin 1) := 0
private noncomputable def cex1b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
private noncomputable def cex1Eta : ℕ → ℝ := fun _ ↦ 3 / 2

private lemma cex1_pair_seq (j : ℕ) :
    ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).uTilde (Sum.inr 0) =
        -1 / 2 - (-1 / 2 : ℝ) ^ (j + 2) ∧
     (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).u (Sum.inr 0) = 0 ∧
     (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w (Sum.inr 0) = 3 / 2) ∧
    ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).uTilde (Sum.inr 0) =
        1 - (-1 / 2 : ℝ) ^ (j + 3) ∧
     (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).u (Sum.inr 0) =
        1 / 2 + (-1 / 2 : ℝ) ^ (j + 2) ∧
     (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w (Sum.inr 0) =
        1 - (-1 / 2 : ℝ) ^ (j + 3)) := by
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad cex1P cex1A cex1c cex1b w' uT') (Sum.inr 0) =
        uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inr, fin1_idAdd_inr]
    have hA0 : cex1A 0 0 = 0 := rfl; have hb0 : cex1b 0 = 1 := rfl; rw [hA0, hb0]; ring
  have hstep_y : ∀ k : ℕ,
      let st := drgdSeq cex1P cex1A cex1c cex1b cex1Eta k
      let uTy' := st.uTilde (Sum.inr 0) - 3 / 2 * (st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) - 1))
      (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (k + 1)).uTilde (Sum.inr 0) = uTy' ∧
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (k + 1)).u (Sum.inr 0) =
          max 0 (2 * uTy' - st.w (Sum.inr 0)) ∧
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (k + 1)).w (Sum.inr 0) =
          st.w (Sum.inr 0) + (max 0 (2 * uTy' - st.w (Sum.inr 0)) - uTy') := fun k ↦ by
    rw [drgdSeq_succ, drgdStep_apply]; dsimp only; simp [hgrad_inr, cex1Eta]
  have habs_half : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ m| = (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0uT : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 0).uTilde = 0 := rfl
  have h0w : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 0).w = 0 := rfl
  induction j with
  | zero =>
    have h1 := hstep_y 0
    have hu1 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 1).uTilde (Sum.inr 0) = -3 / 2 := by
      rw [h1.1, h0uT, h0w]; norm_num
    have hw1 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 1).w (Sum.inr 0) = 3 / 2 := by
      rw [h1.2.2, h0uT, h0w]; norm_num
    have h2 := hstep_y 1
    have hu2 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 2).uTilde (Sum.inr 0) = 3 / 2 := by
      rw [h2.1, hu1, hw1]; norm_num
    have hw2 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 2).w (Sum.inr 0) = 3 / 2 := by
      rw [h2.2.2, hu1, hw1]; norm_num
    have h3 := hstep_y 2
    have hu3 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 3).uTilde (Sum.inr 0) = 0 := by
      rw [h3.1, hu2, hw2]; norm_num
    have hw3 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 3).w (Sum.inr 0) = 3 / 2 := by
      rw [h3.2.2, hu2, hw2]; norm_num
    have h4 := hstep_y 3
    have hu4 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 4).uTilde (Sum.inr 0) = 3 / 4 := by
      rw [h4.1, hu3, hw3]; norm_num
    have hw4 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 4).w (Sum.inr 0) = 3 / 4 := by
      rw [h4.2.2, hu3, hw3]; norm_num
    have h5 := hstep_y 4
    have hu5t : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 5).uTilde (Sum.inr 0) = -3 / 4 := by
      rw [h5.1, hu4, hw4]; norm_num
    have hw5 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta 5).w (Sum.inr 0) = 3 / 2 := by
      rw [h5.2.2, hu4, hw4]; norm_num
    have h6 := hstep_y 5
    refine ⟨⟨by rw [hu5t]; norm_num, by rw [h5.2.1, hu4, hw4]; norm_num, hw5⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [h6.1, hu5t, hw5]; norm_num
    · rw [h6.2.1, hu5t, hw5]; norm_num
    · rw [h6.2.2, hu5t, hw5]; norm_num
  | succ j ih =>
    rcases ih.2 with ⟨huT6, _, hw6⟩
    have hp_bd : |(-1 / 2 : ℝ) ^ (j + 3)| ≤ 1 / 8 := by
      rw [habs_half]
      calc (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 8 := by norm_num
    have hp_abs := abs_le.mp hp_bd
    have hodd := hstep_y (2 * j + 6); have heven := hstep_y (2 * j + 7)
    have huT7 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 5)).uTilde (Sum.inr 0) =
        -1 / 2 - (-1 / 2 : ℝ) ^ (j + 3) := by
      rw [show 2 * (j + 1) + 5 = (2 * j + 6) + 1 by omega, hodd.1, huT6, hw6]; ring
    have harg7 : 2 * ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).uTilde (Sum.inr 0) -
        3 / 2 * ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).uTilde (Sum.inr 0) -
          ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w (Sum.inr 0) - 1))) -
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w (Sum.inr 0) ≤ 0 := by
      rw [huT6, hw6]; linarith [hp_abs.1]
    have hu7 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 5)).u (Sum.inr 0) = 0 := by
      rw [show 2 * (j + 1) + 5 = (2 * j + 6) + 1 by omega, hodd.2.1, max_eq_left harg7]
    have hw7 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 5)).w (Sum.inr 0) =
        3 / 2 := by
      rw [show 2 * (j + 1) + 5 = (2 * j + 6) + 1 by omega, hodd.2.2, max_eq_left harg7, huT6, hw6]
      ring
    have huT8_val : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).uTilde (Sum.inr 0) =
        -1 / 2 - (-1 / 2 : ℝ) ^ (j + 3) := by
      simpa [show 2 * j + 7 = 2 * (j + 1) + 5 by omega] using huT7
    have hw7_val : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).w (Sum.inr 0) = 3 / 2 := by
      simpa [show 2 * j + 7 = 2 * (j + 1) + 5 by omega] using hw7
    have huT8 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 6)).uTilde (Sum.inr 0) =
        1 - (-1 / 2 : ℝ) ^ (j + 4) := by
      rw [show 2 * (j + 1) + 6 = (2 * j + 7) + 1 by omega, heven.1, huT8_val, hw7_val,
        show j + 4 = (j + 3) + 1 by omega, pow_succ]
      ring
    have harg8 : 0 ≤ 2 * ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).uTilde (Sum.inr 0) -
        3 / 2 * ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).uTilde (Sum.inr 0) -
          ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).w (Sum.inr 0) - 1))) -
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 7)).w (Sum.inr 0) := by
      rw [huT8_val, hw7_val]; linarith [hp_abs.1]
    have hu8 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 6)).u (Sum.inr 0) =
        1 / 2 + (-1 / 2 : ℝ) ^ (j + 3) := by
      rw [show 2 * (j + 1) + 6 = (2 * j + 7) + 1 by omega, heven.2.1, max_eq_right harg8,
        huT8_val, hw7_val]
      ring
    have hw8 : (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * (j + 1) + 6)).w (Sum.inr 0) =
        1 - (-1 / 2 : ℝ) ^ (j + 4) := by
      rw [show 2 * (j + 1) + 6 = (2 * j + 7) + 1 by omega, heven.2.2, max_eq_right harg8,
        huT8_val, hw7_val, show j + 4 = (j + 3) + 1 by omega, pow_succ]
      ring
    exact ⟨⟨huT7, hu7, hw7⟩, ⟨huT8, hu8, hw8⟩⟩

private lemma cex1_wolfe :
    let c₁ : ℝ := 1 / 8
    let c₂ : ℝ := 3 / 4
    (∀ k, SatisfiesWolfeConditions cex1P cex1A cex1c cex1b
      (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
      (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde c₁ c₂ (cex1Eta k)) ∧
    (∀ k, Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ leastSquaresObj cex1P cex1A cex1c cex1b
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
        ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde -
          t • leastSquaresGrad cex1P cex1A cex1c cex1b
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde)) c₁ c₂ (cex1Eta k)) := by
  intro c₁ c₂
  have hid_inl : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp cex1P cex1A v (Sum.inl 0) = 2 * v (Sum.inl 0) := fun v ↦ by
    rw [fin1_idAdd_inl]; have hP0 : cex1P 0 0 = 1 := rfl; have hA0 : cex1A 0 0 = 0 := rfl
    rw [hP0, hA0]; ring
  have hid_inr : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp cex1P cex1A v (Sum.inr 0) = v (Sum.inr 0) := fun v ↦ by
    rw [fin1_idAdd_inr]; have hA0 : cex1A 0 0 = 0 := rfl; rw [hA0]; ring
  have hgrad_inl : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad cex1P cex1A cex1c cex1b w' uT') (Sum.inl 0) =
        2 * (2 * uT' (Sum.inl 0) - w' (Sum.inl 0)) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inl, hid_inl]
    have hP0 : cex1P 0 0 = 1 := rfl; have hA0 : cex1A 0 0 = 0 := rfl
    have hc0 : cex1c 0 = 0 := rfl; rw [hP0, hA0, hc0]; ring
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad cex1P cex1A cex1c cex1b w' uT') (Sum.inr 0) =
        uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1) := fun w' uT' ↦ by
    rw [fin1_leastSquaresGrad_inr, hid_inr]
    have hA0 : cex1A 0 0 = 0 := rfl; have hb0 : cex1b 0 = 1 := rfl; rw [hA0, hb0]; ring
  have hzero_inl : ∀ k : ℕ,
      (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde (Sum.inl 0) = 0 ∧
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w (Sum.inl 0) = 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨huT, hw⟩
      rw [drgdSeq_succ, drgdStep_apply]; dsimp only
      exact ⟨by simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl, huT, hw],
        by simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad_inl, huT, hw]⟩
  have hstrong : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ leastSquaresObj cex1P cex1A cex1c cex1b
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
        ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde -
          t • leastSquaresGrad cex1P cex1A cex1c cex1b
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde)) c₁ c₂ (cex1Eta k) := by
    intro k
    have hux := (hzero_inl k).1; have hwx := (hzero_inl k).2
    set w' := (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
    set uT' := (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde
    set d := uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1)
    let g := leastSquaresGrad cex1P cex1A cex1c cex1b w' uT'
    let uTNext := uT' - (3 / 2 : ℝ) • g
    have hg0 : g (Sum.inl 0) = 0 := by rw [hgrad_inl, hux, hwx]; ring
    have hg1 : g (Sum.inr 0) = d := hgrad_inr w' uT'
    have hun0 : uTNext (Sum.inl 0) = 0 := by simp [uTNext, hux, hg0]
    have hun1 : uTNext (Sum.inr 0) = uT' (Sum.inr 0) - 3 / 2 * d := by simp [uTNext, hg1]
    have hgn0 : leastSquaresGrad cex1P cex1A cex1c cex1b w' uTNext (Sum.inl 0) = 0 := by
      rw [hgrad_inl, hun0, hwx]; ring
    have hgn1 : leastSquaresGrad cex1P cex1A cex1c cex1b w' uTNext (Sum.inr 0) =
        -(1 / 2 : ℝ) * d := by rw [hgrad_inr, hun1]; ring
    have hc0 : kktVec cex1c cex1b (Sum.inl 0) = 0 := rfl
    have hb0 : kktVec cex1c cex1b (Sum.inr 0) = 1 := rfl
    have hf0 : leastSquaresObj cex1P cex1A cex1c cex1b w' uT' = 1 / 2 * d ^ 2 := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.sub_apply, PiLp.sub_apply, hid_inl, hid_inr, hux, hwx, hc0, hb0]
      have hr : uT' (Sum.inr 0) - (w' (Sum.inr 0) - 1) = d := rfl
      rw [hr]; ring
    have hf1 : leastSquaresObj cex1P cex1A cex1c cex1b w' uTNext = 1 / 8 * d ^ 2 := by
      rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
        PiLp.sub_apply, PiLp.sub_apply, hid_inl, hid_inr, hun0, hwx, hun1, hc0, hb0]
      have hr : uT' (Sum.inr 0) - 3 / 2 * d - (w' (Sum.inr 0) - 1) = -(1 / 2) * d := by
        dsimp only [d]; ring
      rw [hr]; ring
    have hgnorm : ‖g‖ ^ 2 = d ^ 2 := by rw [norm_sq_fin1_sum, hg0, hg1]; ring
    have hinner : ⟪leastSquaresGrad cex1P cex1A cex1c cex1b w' uTNext, g⟫_ℝ =
        -(1 / 2 : ℝ) * d ^ 2 := by
      simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, RCLike.inner_apply, conj_trivial, hgn0, hgn1, hg0, hg1]; ring
    change Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ leastSquaresObj cex1P cex1A cex1c cex1b w'
        (uT' - t • leastSquaresGrad cex1P cex1A cex1c cex1b w' uT')) c₁ c₂ (3 / 2)
    rw [strongWolfe_leastSquares_iff cex1P cex1A cex1c cex1b w' uT' (by norm_num : (0 : ℝ) < 3 / 2)]
    change leastSquaresObj cex1P cex1A cex1c cex1b w' uT' -
        leastSquaresObj cex1P cex1A cex1c cex1b w' uTNext ≥ c₁ * (3 / 2) * ‖g‖ ^ 2 ∧
      |⟪leastSquaresGrad cex1P cex1A cex1c cex1b w' uTNext, g⟫_ℝ| ≤ c₂ * ‖g‖ ^ 2
    rw [hf0, hf1, hgnorm, hinner]
    refine ⟨by nlinarith [sq_nonneg d], ?_⟩
    rw [show -(1 / 2 : ℝ) * d ^ 2 = -(1 / 2 * d ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg d]
  refine ⟨fun k ↦ ?_, hstrong⟩
  rw [satisfiesWeakWolfe_leastSquares_iff cex1P cex1A cex1c cex1b _ _
    (by norm_num [cex1Eta] : 0 < cex1Eta k)]
  refine (hstrong k).satisfiesWeakWolfe ?_
  have hd : HasDerivAt
      (fun t : ℝ ↦ leastSquaresObj cex1P cex1A cex1c cex1b
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
        ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde -
          t • leastSquaresGrad cex1P cex1A cex1c cex1b
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde))
      (-‖leastSquaresGrad cex1P cex1A cex1c cex1b
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
        (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde‖ ^ 2) 0 := by
    have hline :=
      (hasDerivAt_const (0 : ℝ) (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde).sub
        ((hasDerivAt_id (0 : ℝ)).smul_const
          (leastSquaresGrad cex1P cex1A cex1c cex1b
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde))
    have hcomp := (hasFDerivAt_leastSquaresObj cex1P cex1A cex1c cex1b
      (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
      ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde -
        (0 : ℝ) • leastSquaresGrad cex1P cex1A cex1c cex1b
          (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w
          (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).uTilde)).comp_hasDerivAt 0 hline
    exact hcomp.congr_deriv (by simp [innerSL_apply_apply, inner_neg_right])
  rw [hd.deriv]; exact neg_nonpos.mpr (sq_nonneg _)

/-- Counterexample refuting Proposition 1 (`prop:convergence`, `main.tex:320-324`): for the
strictly positive-definite conic QP $n = m = 1, P = [1] \succ 0, A = [0], c = [0], b = [1]$ with
$c_1 = 1/8, c_2 = 3/4, \eta^k \equiv 3/2$, KKT and global primal optimal solutions exist
($x^* = 0, s^* = 1, y^* = 0$), both weak Wolfe (`SatisfiesWolfeConditions`) and strong Wolfe
(`Optimization.SatisfiesStrongWolfe`) hold at every iteration, yet `{u^k}`, `{kktDual u^k}`
diverge and $\sum_k \|w^{k+1} - w^k\| = +\infty$. -/
theorem exists_counterexample_proposition1_wolfe :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ xStar sStar yStar,
        IsConicQPKKT P c A b xStar sStar yStar ∧
        IsConicQPPrimalOpt P c A b xStar sStar ∧
        -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
          Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar)) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      (∀ k, 0 < η k) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k)) ∧
      (∀ k, Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ leastSquaresObj P A c b (drgdSeq P A c b η k).w
          ((drgdSeq P A c b η k).uTilde -
            t • leastSquaresGrad P A c b (drgdSeq P A c b η k).w
              (drgdSeq P A c b η k).uTilde))
        c₁ c₂ (η k)) ∧
      ¬ (∃ uStar, Tendsto (fun k ↦ (drgdSeq P A c b η k).u) atTop (𝓝 uStar)) ∧
      ¬ (∃ yStar', Tendsto (fun k ↦ kktDual (drgdSeq P A c b η k).u) atTop (𝓝 yStar')) ∧
      ¬ Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖) := by
  let c₁ : ℝ := 1 / 8; let c₂ : ℝ := 3 / 4
  have hP_pd : cex1P.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      have hdp : star x ⬝ᵥ (cex1P *ᵥ x) = (x 0) ^ 2 := by
        simp [cex1P, dotProduct, Matrix.mulVec]; ring
      rw [hdp]
      exact sq_pos_of_ne_zero hx0
  have hP : cex1P.PosSemidef := hP_pd.posSemidef
  let xStar : EuclideanSpace ℝ (Fin 1) := 0; let yStar : EuclideanSpace ℝ (Fin 1) := 0
  have hkkt : IsConicQPKKT cex1P cex1c cex1A cex1b xStar cex1b yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨by simp [cex1A, xStar], by simp [cex1P, cex1A, cex1c, xStar, yStar],
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num [cex1b],
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp [yStar], by simp [yStar]⟩
  have hopt : IsConicQPPrimalOpt cex1P cex1c cex1A cex1b xStar cex1b :=
    Optimization.isConicQPPrimalOpt_of_isConicQPKKT hP hkkt
  have hinc : -(kktLinOp cex1P cex1A (kktJoin xStar yStar) + kktVec cex1c cex1b) ∈
      Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : cex1b - Matrix.toEuclideanLin cex1A xStar = cex1b := by simp [cex1A, xStar]
    rwa [hs_eq]
  rcases cex1_wolfe with ⟨hwolfe, hstrong⟩
  have habs_half : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ m| = (1 / 2 : ℝ) ^ m := fun m ↦ by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsub5 : Tendsto (fun j : ℕ ↦ 2 * j + 5) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩
  have hsub6 : Tendsto (fun j : ℕ ↦ 2 * j + 6) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩
  have hdiv_dual :
      ¬ ∃ yStar', Tendsto (fun k ↦ kktDual (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).u)
        atTop (𝓝 yStar') := by
    rintro ⟨yStar', hlim⟩
    have hcoord :
        Tendsto (fun k ↦ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).u (Sum.inr 0))
          atTop (𝓝 (yStar' 0)) :=
      (PiLp.continuous_apply 2 _ (0 : Fin 1)).tendsto _ |>.comp hlim
    have hodd :
        Tendsto (fun j : ℕ ↦ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).u (Sum.inr 0))
          atTop (𝓝 (yStar' 0)) := hcoord.comp hsub5
    have hconst0 :
        (fun j : ℕ ↦ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).u (Sum.inr 0)) =
          fun _ ↦ (0 : ℝ) := funext fun j ↦ (cex1_pair_seq j).1.2.1
    have h0 : yStar' 0 = 0 :=
      tendsto_nhds_unique hodd (by rw [hconst0]; exact tendsto_const_nhds)
    have heven :
        Tendsto (fun j : ℕ ↦ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).u (Sum.inr 0))
          atTop (𝓝 (yStar' 0)) := hcoord.comp hsub6
    have hge : ∀ j : ℕ,
        1 / 4 ≤ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).u (Sum.inr 0) := fun j ↦ by
      rw [(cex1_pair_seq j).2.2.1]
      have hp_bd : |(-1 / 2 : ℝ) ^ (j + 2)| ≤ 1 / 4 := by
        rw [habs_half]
        calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      linarith [(abs_le.mp hp_bd).1]
    linarith [ge_of_tendsto heven (Eventually.of_forall hge)]
  have hdiv_u :
      ¬ ∃ uStar, Tendsto (fun k ↦ (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).u)
        atTop (𝓝 uStar) := by
    rintro ⟨uStar, hlim⟩
    let dualLin : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := kktDual, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact hdiv_dual ⟨kktDual uStar,
      dualLin.continuous_of_finiteDimensional.tendsto uStar |>.comp hlim⟩
  have hnot_sum :
      ¬ Summable (fun k ↦
        ‖(drgdSeq cex1P cex1A cex1c cex1b cex1Eta (k + 1)).w -
          (drgdSeq cex1P cex1A cex1c cex1b cex1Eta k).w‖) := by
    intro hsum
    have h0 : Tendsto (fun j : ℕ ↦
        ‖(drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w -
          (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w‖) atTop (𝓝 0) :=
      hsum.tendsto_atTop_zero.comp hsub5
    have hge : ∀ j : ℕ, 3 / 8 ≤
        ‖(drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w -
          (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w‖ := fun j ↦ by
      have habs :
          |((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w -
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w) (Sum.inr 0)| ≤
          ‖(drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w -
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le
          ((drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 6)).w -
            (drgdSeq cex1P cex1A cex1c cex1b cex1Eta (2 * j + 5)).w) (Sum.inr 0)
      simp only [PiLp.sub_apply] at habs
      rw [(cex1_pair_seq j).2.2.2, (cex1_pair_seq j).1.2.2] at habs
      have hp_bd : |(-1 / 2 : ℝ) ^ (j + 3)| ≤ 1 / 8 := by
        rw [habs_half]
        calc (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 8 := by norm_num
      have htri : 3 / 8 ≤ |1 - (-1 / 2 : ℝ) ^ (j + 3) - 3 / 2| := by
        have : 1 - (-1 / 2 : ℝ) ^ (j + 3) - 3 / 2 ≤ -(3 / 8) := by
          linarith [(abs_le.mp hp_bd).1]
        linarith [neg_le_abs (1 - (-1 / 2 : ℝ) ^ (j + 3) - 3 / 2)]
      exact htri.trans habs
    linarith [ge_of_tendsto h0 (Eventually.of_forall hge)]
  exact ⟨cex1P, cex1A, cex1c, cex1b, c₁, c₂, cex1Eta, hP, hP_pd,
    ⟨xStar, cex1b, yStar, hkkt, hopt, hinc⟩,
    by norm_num [c₁], by norm_num [c₁], by norm_num [c₂], by norm_num [c₂],
    fun _ ↦ by norm_num [cex1Eta], hwolfe, hstrong, hdiv_u, hdiv_dual, hnot_sum⟩

/-- Divergence of the zero-initialized $L$-layer DR-GD Net emulation (`alg:network`,
`main.tex:365-366`) on the same strictly positive-definite Wolfe instance as
`exists_counterexample_proposition1_wolfe`. -/
theorem drgdNet_zeroInit_diverges_under_wolfe :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ xStar sStar yStar,
        IsConicQPKKT P c A b xStar sStar yStar ∧
        IsConicQPPrimalOpt P c A b xStar sStar ∧
        -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
          Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar)) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      (∀ k, 0 < η k) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k)) ∧
      ¬ (∃ uStar, Tendsto
        (fun L ↦ colMatrixToVec
          ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        atTop (𝓝 uStar)) := by
  obtain ⟨P, A, c, b, c₁, c₂, η, hP, hP_pd, hkkt, hc1_pos, hc1_lt, hc2_gt, hc2_lt, hη_pos,
    hwolfe, _, hdiv_u, _, _⟩ := exists_counterexample_proposition1_wolfe
  refine ⟨P, A, c, b, c₁, c₂, η, hP, hP_pd, hkkt, hc1_pos, hc1_lt, hc2_gt, hc2_lt, hη_pos,
    hwolfe, ?_⟩
  have heq :
      (fun L ↦ colMatrixToVec
        ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      fun L ↦ (drgdSeq P A c b η L).u :=
    funext fun L ↦ drgdNet_zeroInit_emulates_drgdSeq P A c b η L
  rwa [heq]

private noncomputable def cex2P : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 10 : ℝ)]
private def cex2A : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
private noncomputable def cex2c : EuclideanSpace ℝ (Fin 1) := 0
private noncomputable def cex2b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
private noncomputable def cex2Eta : ℕ → ℝ := fun _ ↦ 1 / 3

private lemma cex2_global_strongWolfe (w uT : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ leastSquaresObj cex2P cex2A cex2c cex2b w
        (uT - t • leastSquaresGrad cex2P cex2A cex2c cex2b w uT)) (1 / 10) (4 / 5) (1 / 3) := by
  have hP0 : cex2P 0 0 = 1 / 10 := rfl
  have hA0 : cex2A 0 0 = 2 := rfl
  have hc0 : kktVec cex2c cex2b (Sum.inl 0) = 0 := rfl
  have hb0 : kktVec cex2c cex2b (Sum.inr 0) = -1 := rfl
  have hid_inl : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp cex2P cex2A v (Sum.inl 0) = 11 / 10 * v (Sum.inl 0) + 2 * v (Sum.inr 0) :=
    fun v ↦ by rw [fin1_idAdd_inl, hP0, hA0]; ring
  have hid_inr : ∀ v : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      idAddKktLinOp cex2P cex2A v (Sum.inr 0) = -2 * v (Sum.inl 0) + v (Sum.inr 0) :=
    fun v ↦ by rw [fin1_idAdd_inr, hA0]
  have hgrad_inl : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad cex2P cex2A cex2c cex2b w' uT') (Sum.inl 0) =
        11 / 10 * (idAddKktLinOp cex2P cex2A uT' (Sum.inl 0) - w' (Sum.inl 0)) -
          2 * (idAddKktLinOp cex2P cex2A uT' (Sum.inr 0) - (w' (Sum.inr 0) + 1)) :=
    fun w' uT' ↦ by
      rw [fin1_leastSquaresGrad_inl, hP0, hA0]
      have hcb : cex2c 0 = 0 := rfl; have hbb : cex2b 0 = -1 := rfl
      rw [hcb, hbb]; ring
  have hgrad_inr : ∀ w' uT' : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      (leastSquaresGrad cex2P cex2A cex2c cex2b w' uT') (Sum.inr 0) =
        2 * (idAddKktLinOp cex2P cex2A uT' (Sum.inl 0) - w' (Sum.inl 0)) +
          (idAddKktLinOp cex2P cex2A uT' (Sum.inr 0) - (w' (Sum.inr 0) + 1)) :=
    fun w' uT' ↦ by
      rw [fin1_leastSquaresGrad_inr, hA0]
      have hcb : cex2c 0 = 0 := rfl; have hbb : cex2b 0 = -1 := rfl
      rw [hcb, hbb]; ring
  set r₁ := idAddKktLinOp cex2P cex2A uT (Sum.inl 0) - w (Sum.inl 0)
  set r₂ := idAddKktLinOp cex2P cex2A uT (Sum.inr 0) - (w (Sum.inr 0) + 1)
  let g := leastSquaresGrad cex2P cex2A cex2c cex2b w uT
  let uTN := uT - (1 / 3 : ℝ) • g
  have hg0 : g (Sum.inl 0) = 11 / 10 * r₁ - 2 * r₂ := hgrad_inl w uT
  have hg1 : g (Sum.inr 0) = 2 * r₁ + r₂ := hgrad_inr w uT
  have hrn0 : idAddKktLinOp cex2P cex2A uTN (Sum.inl 0) - w (Sum.inl 0) =
      -221 / 300 * r₁ + 1 / 15 * r₂ := by
    have hs : uTN = uT - (1 / 3 : ℝ) • g := rfl
    rw [hs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hid_inl g, hg0, hg1]
    dsimp only [r₁]; ring
  have hrn1 : idAddKktLinOp cex2P cex2A uTN (Sum.inr 0) - (w (Sum.inr 0) + 1) =
      1 / 15 * r₁ - 2 / 3 * r₂ := by
    have hs : uTN = uT - (1 / 3 : ℝ) • g := rfl
    rw [hs, map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hid_inr g, hg0, hg1]
    dsimp only [r₂]; ring
  have hgn0 : leastSquaresGrad cex2P cex2A cex2c cex2b w uTN (Sum.inl 0) =
      11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂) := by
    rw [hgrad_inl, hrn0, hrn1]
  have hgn1 : leastSquaresGrad cex2P cex2A cex2c cex2b w uTN (Sum.inr 0) =
      2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂) := by
    rw [hgrad_inr, hrn0, hrn1]
  have hf0 : leastSquaresObj cex2P cex2A cex2c cex2b w uT = 1 / 2 * (r₁ ^ 2 + r₂ ^ 2) := by
    rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
      PiLp.sub_apply, PiLp.sub_apply, hc0, hb0]
    have h1 : idAddKktLinOp cex2P cex2A uT (Sum.inl 0) - (w (Sum.inl 0) - 0) = r₁ := by
      dsimp only [r₁]; ring
    have h2 : idAddKktLinOp cex2P cex2A uT (Sum.inr 0) - (w (Sum.inr 0) - -1) = r₂ := by
      dsimp only [r₂]; ring
    rw [h1, h2]
  have hf1 : leastSquaresObj cex2P cex2A cex2c cex2b w uTN =
      1 / 2 * ((-221 / 300 * r₁ + 1 / 15 * r₂) ^ 2 + (1 / 15 * r₁ - 2 / 3 * r₂) ^ 2) := by
    rw [leastSquaresObj_apply, norm_sq_fin1_sum, PiLp.sub_apply, PiLp.sub_apply,
      PiLp.sub_apply, PiLp.sub_apply, hc0, hb0]
    have h1 : idAddKktLinOp cex2P cex2A uTN (Sum.inl 0) - (w (Sum.inl 0) - 0) =
        -221 / 300 * r₁ + 1 / 15 * r₂ := by rw [← hrn0]; ring
    have h2 : idAddKktLinOp cex2P cex2A uTN (Sum.inr 0) - (w (Sum.inr 0) - -1) =
        1 / 15 * r₁ - 2 / 3 * r₂ := by rw [← hrn1]; ring
    rw [h1, h2]
  have hgnorm : ‖g‖ ^ 2 = (11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2 := by
    rw [norm_sq_fin1_sum, hg0, hg1]
  have hinner : ⟪leastSquaresGrad cex2P cex2A cex2c cex2b w uTN, g⟫_ℝ =
      (11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂)) *
        (11 / 10 * r₁ - 2 * r₂) +
      (2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂)) *
        (2 * r₁ + r₂) := by
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, RCLike.inner_apply, conj_trivial, hgn0, hgn1, hg0, hg1]
    ring
  rw [strongWolfe_leastSquares_iff cex2P cex2A cex2c cex2b w uT (by norm_num : (0 : ℝ) < 1 / 3)]
  change leastSquaresObj cex2P cex2A cex2c cex2b w uT -
      leastSquaresObj cex2P cex2A cex2c cex2b w uTN ≥ (1 / 10) * (1 / 3) * ‖g‖ ^ 2 ∧
    |⟪leastSquaresGrad cex2P cex2A cex2c cex2b w uTN, g⟫_ℝ| ≤ (4 / 5) * ‖g‖ ^ 2
  rw [hf0, hf1, hgnorm, hinner]
  have harm_id :
      (1 / 2 * (r₁ ^ 2 + r₂ ^ 2) -
        1 / 2 * ((-221 / 300 * r₁ + 1 / 15 * r₂) ^ 2 + (1 / 15 * r₁ - 2 / 3 * r₂) ^ 2)) -
        1 / 10 * (1 / 3) * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2) =
      49 / 450 * (r₂ + 481 / 980 * r₁) ^ 2 + 2601 / 98000 * r₁ ^ 2 := by ring
  have harm : 1 / 2 * (r₁ ^ 2 + r₂ ^ 2) -
      1 / 2 * ((-221 / 300 * r₁ + 1 / 15 * r₂) ^ 2 + (1 / 15 * r₁ - 2 / 3 * r₂) ^ 2) ≥
      1 / 10 * (1 / 3) * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2) := by
    have hpos :
        0 ≤ 49 / 450 * (r₂ + 481 / 980 * r₁) ^ 2 + 2601 / 98000 * r₁ ^ 2 := by positivity
    linarith
  have hcurv_hi_id :
      4 / 5 * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2) -
        ((11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂)) *
            (11 / 10 * r₁ - 2 * r₂) +
          (2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂)) *
            (2 * r₁ + r₂)) =
      551 / 75 * (r₂ - 961 / 11020 * r₁) ^ 2 + 4387887 / 551000 * r₁ ^ 2 := by ring
  have hcurv_hi :
      (11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (11 / 10 * r₁ - 2 * r₂) +
        (2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (2 * r₁ + r₂) ≤
      4 / 5 * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2) := by
    have hpos :
        0 ≤ 551 / 75 * (r₂ - 961 / 11020 * r₁) ^ 2 + 4387887 / 551000 * r₁ ^ 2 := by positivity
    linarith
  have hcurv_lo_id :
      ((11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (11 / 10 * r₁ - 2 * r₂) +
        (2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (2 * r₁ + r₂)) +
      4 / 5 * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2) =
      6 * (1 / 2 * (r₁ ^ 2 + r₂ ^ 2) -
        1 / 2 * ((-221 / 300 * r₁ + 1 / 15 * r₂) ^ 2 + (1 / 15 * r₁ - 2 / 3 * r₂) ^ 2) -
        1 / 10 * (1 / 3) * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2)) := by ring
  have hcurv_lo :
      -(4 / 5 * ((11 / 10 * r₁ - 2 * r₂) ^ 2 + (2 * r₁ + r₂) ^ 2)) ≤
      (11 / 10 * (-221 / 300 * r₁ + 1 / 15 * r₂) - 2 * (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (11 / 10 * r₁ - 2 * r₂) +
        (2 * (-221 / 300 * r₁ + 1 / 15 * r₂) + (1 / 15 * r₁ - 2 / 3 * r₂)) *
          (2 * r₁ + r₂) := by
    linarith [harm, hcurv_lo_id]
  exact ⟨harm, abs_le.mpr ⟨hcurv_lo, hcurv_hi⟩⟩

private lemma cex2_step_coords (st : DRGDState 1 1) :
    let gx := 11 / 10 * (11 / 10 * st.uTilde (Sum.inl 0) + 2 * st.uTilde (Sum.inr 0) -
        st.w (Sum.inl 0)) -
      2 * (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) + 1))
    let gy := 2 * (11 / 10 * st.uTilde (Sum.inl 0) + 2 * st.uTilde (Sum.inr 0) -
        st.w (Sum.inl 0)) +
      (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) + 1))
    let uTx := st.uTilde (Sum.inl 0) - 1 / 3 * gx
    let uTy := st.uTilde (Sum.inr 0) - 1 / 3 * gy
    let st' := drgdStep cex2P cex2A cex2c cex2b (1 / 3) st
    st'.uTilde (Sum.inl 0) = uTx ∧ st'.uTilde (Sum.inr 0) = uTy ∧
    st'.u (Sum.inl 0) = 2 * uTx - st.w (Sum.inl 0) ∧
    st'.u (Sum.inr 0) = max 0 (2 * uTy - st.w (Sum.inr 0)) ∧
    st'.w (Sum.inl 0) = uTx ∧
    st'.w (Sum.inr 0) = st.w (Sum.inr 0) + (max 0 (2 * uTy - st.w (Sum.inr 0)) - uTy) := by
  have hP0 : cex2P 0 0 = 1 / 10 := rfl; have hA0 : cex2A 0 0 = 2 := rfl
  have hc0 : cex2c 0 = 0 := rfl; have hb0 : cex2b 0 = -1 := rfl
  have hgx : (leastSquaresGrad cex2P cex2A cex2c cex2b st.w st.uTilde) (Sum.inl 0) =
      11 / 10 * (11 / 10 * st.uTilde (Sum.inl 0) + 2 * st.uTilde (Sum.inr 0) -
          st.w (Sum.inl 0)) -
        2 * (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) + 1)) := by
    rw [fin1_leastSquaresGrad_inl, fin1_idAdd_inl, fin1_idAdd_inr, hP0, hA0, hc0, hb0]; ring
  have hgy : (leastSquaresGrad cex2P cex2A cex2c cex2b st.w st.uTilde) (Sum.inr 0) =
      2 * (11 / 10 * st.uTilde (Sum.inl 0) + 2 * st.uTilde (Sum.inr 0) - st.w (Sum.inl 0)) +
        (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) + 1)) := by
    rw [fin1_leastSquaresGrad_inr, fin1_idAdd_inl, fin1_idAdd_inr, hP0, hA0, hc0, hb0]; ring
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [drgdStep_uTilde, drgdStep_u, drgdStep_w, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, projKktCone_apply_inl,
      projKktCone_apply_inr, hgx, hgy]
  ring

private lemma cex2_two_step (st : DRGDState 1 1)
    (huTw : st.uTilde = st.w)
    (heven : -86 / 177 + 6 / 5 * (st.w (Sum.inl 0) + 40 / 59) -
        5 / 3 * (st.w (Sum.inr 0) - 12 / 59) ≤ 0)
    (hodd : 0 ≤ 11 / 177 - 261 / 250 * (st.w (Sum.inl 0) + 40 / 59) -
        22 / 25 * (st.w (Sum.inr 0) - 12 / 59)) :
    let st₁ := drgdStep cex2P cex2A cex2c cex2b (1 / 3) st
    let st₂ := drgdStep cex2P cex2A cex2c cex2b (1 / 3) st₁
    let zx := st.w (Sum.inl 0) + 40 / 59
    let zy := st.w (Sum.inr 0) - 12 / 59
    st₁.u (Sum.inr 0) = 0 ∧
    st₂.uTilde = st₂.w ∧
    st₂.u (Sum.inr 0) = 11 / 177 - 261 / 250 * zx - 22 / 25 * zy ∧
    st₂.w (Sum.inl 0) + 40 / 59 = 4969 / 10000 * zx - 893 / 1500 * zy ∧
    st₂.w (Sum.inr 0) - 12 / 59 = -411 / 500 * zx + 17 / 75 * zy := by
  have hs1 := cex2_step_coords st
  have huTx : st.uTilde (Sum.inl 0) = st.w (Sum.inl 0) := congrArg (fun v ↦ v (Sum.inl 0)) huTw
  have huTy : st.uTilde (Sum.inr 0) = st.w (Sum.inr 0) := congrArg (fun v ↦ v (Sum.inr 0)) huTw
  have harg1 : 2 * st.uTilde (Sum.inr 0) - 2 / 3 * (2 * (11 / 10 * st.uTilde (Sum.inl 0) +
      2 * st.uTilde (Sum.inr 0) - st.w (Sum.inl 0)) +
      (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) - (st.w (Sum.inr 0) + 1))) -
      st.w (Sum.inr 0) ≤ 0 := by
    rw [huTx, huTy]; linarith
  have h1u : (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).u (Sum.inr 0) = 0 := by
    rw [hs1.2.2.2.1]; convert max_eq_left harg1 using 2; ring
  have hs2 := cex2_step_coords (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)
  have h1uT_x : (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).uTilde (Sum.inl 0) =
      st.w (Sum.inl 0) - 1 / 3 * (11 / 10 * (1 / 10 * st.w (Sum.inl 0) +
        2 * st.w (Sum.inr 0)) - 2 * (-2 * st.w (Sum.inl 0) - 1)) := by
    rw [hs1.1, huTx, huTy]; ring
  have h1uT_y : (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).uTilde (Sum.inr 0) =
      st.w (Sum.inr 0) - 1 / 3 * (2 * (1 / 10 * st.w (Sum.inl 0) +
        2 * st.w (Sum.inr 0)) + (-2 * st.w (Sum.inl 0) - 1)) := by
    rw [hs1.2.1, huTx, huTy]; ring
  have h1w_x : (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).w (Sum.inl 0) =
      (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).uTilde (Sum.inl 0) := by
    rw [hs1.2.2.2.2.1, hs1.1]
  have h1w_y : (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).w (Sum.inr 0) =
      st.w (Sum.inr 0) - (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).uTilde (Sum.inr 0) := by
    rw [hs1.2.2.2.2.2, hs1.2.1]
    have hm : max 0 (2 * (st.uTilde (Sum.inr 0) - 1 / 3 *
        (2 * (11 / 10 * st.uTilde (Sum.inl 0) + 2 * st.uTilde (Sum.inr 0) - st.w (Sum.inl 0)) +
          (-2 * st.uTilde (Sum.inl 0) + st.uTilde (Sum.inr 0) -
            (st.w (Sum.inr 0) + 1)))) - st.w (Sum.inr 0)) = 0 := by
      convert max_eq_left harg1 using 2; ring
    rw [hm, zero_sub]; ring
  have harg2_eq : 2 * (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
        (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).uTilde (Sum.inr 0) -
      (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).w (Sum.inr 0) =
      11 / 177 - 261 / 250 * (st.w (Sum.inl 0) + 40 / 59) -
        22 / 25 * (st.w (Sum.inr 0) - 12 / 59) := by
    rw [hs2.2.1, h1w_x, h1w_y, h1uT_x, h1uT_y]; ring
  have h2u_y : (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
      (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).u (Sum.inr 0) =
      11 / 177 - 261 / 250 * (st.w (Sum.inl 0) + 40 / 59) -
        22 / 25 * (st.w (Sum.inr 0) - 12 / 59) := by
    rw [hs2.2.2.2.1, ← hs2.2.1, harg2_eq, max_eq_right hodd]
  have h2uTw : (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
        (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).uTilde =
      (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
        (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).w := by
    ext idx; rcases idx with i | i <;> obtain rfl : i = 0 := Subsingleton.elim i 0
    · rw [hs2.2.2.2.2.1, hs2.1]
    · rw [hs2.2.2.2.2.2, ← hs2.2.1]
      have hm : max 0 (2 * (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
            (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).uTilde (Sum.inr 0) -
          (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).w (Sum.inr 0)) =
          2 * (drgdStep cex2P cex2A cex2c cex2b (1 / 3)
            (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st)).uTilde (Sum.inr 0) -
          (drgdStep cex2P cex2A cex2c cex2b (1 / 3) st).w (Sum.inr 0) :=
        max_eq_right (harg2_eq.symm ▸ hodd)
      rw [hm]; ring
  refine ⟨h1u, h2uTw, h2u_y, ?_, ?_⟩
  · rw [← h2uTw, hs2.1, h1w_x, h1w_y, h1uT_x, h1uT_y]; ring
  · rw [← h2uTw, hs2.2.1, h1w_x, h1w_y, h1uT_x, h1uT_y]; ring

private lemma cex2_init_k5 :
    let seq := drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b)
    (seq 5).uTilde = (seq 5).w ∧
    (seq 5).w (Sum.inl 0) = -998597059 / 1350000000 ∧
    (seq 5).w (Sum.inr 0) = 16290121 / 67500000 := by
  let seq := drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b)
  have hstep : ∀ k, seq (k + 1) = drgdStep cex2P cex2A cex2c cex2b (1 / 3) (seq k) :=
    fun k ↦ by simp [seq, cex2Eta]
  have h0uTx : (seq 0).uTilde (Sum.inl 0) = 0 := rfl
  have h0uTy : (seq 0).uTilde (Sum.inr 0) = 0 := rfl
  have h0wx : (seq 0).w (Sum.inl 0) = 0 := by
    change kktVec cex2c cex2b (Sum.inl 0) + projKktCone (-kktVec cex2c cex2b) (Sum.inl 0) = 0
    simp [cex2c]
  have h0wy : (seq 0).w (Sum.inr 0) = 0 := by
    change kktVec cex2c cex2b (Sum.inr 0) + projKktCone (-kktVec cex2c cex2b) (Sum.inr 0) = 0
    simp only [kktVec_apply_inr, projKktCone_apply_inr, PiLp.neg_apply, cex2b]
    norm_num
  have s1 := cex2_step_coords (seq 0)
  have h1ux : (seq 1).uTilde (Sum.inl 0) = -2 / 3 := by
    rw [hstep 0, s1.1, h0uTx, h0uTy, h0wx, h0wy]; norm_num
  have h1uy : (seq 1).uTilde (Sum.inr 0) = 1 / 3 := by
    rw [hstep 0, s1.2.1, h0uTx, h0uTy, h0wx, h0wy]; norm_num
  have h1wx : (seq 1).w (Sum.inl 0) = -2 / 3 := by
    rw [hstep 0, s1.2.2.2.2.1, ← s1.1, ← hstep 0, h1ux]
  have h1wy : (seq 1).w (Sum.inr 0) = 1 / 3 := by
    rw [hstep 0, s1.2.2.2.2.2, h0uTx, h0uTy, h0wx, h0wy]; norm_num
  have s2 := cex2_step_coords (seq 1)
  have h2ux : (seq 2).uTilde (Sum.inl 0) = -299 / 450 := by
    rw [hstep 1, s2.1, h1ux, h1uy, h1wx, h1wy]; norm_num
  have h2uy : (seq 2).uTilde (Sum.inr 0) = -8 / 45 := by
    rw [hstep 1, s2.2.1, h1ux, h1uy, h1wx, h1wy]; norm_num
  have h2wx : (seq 2).w (Sum.inl 0) = -299 / 450 := by
    rw [hstep 1, s2.2.2.2.2.1, ← s2.1, ← hstep 1, h2ux]
  have h2wy : (seq 2).w (Sum.inr 0) = 23 / 45 := by
    rw [hstep 1, s2.2.2.2.2.2, h1ux, h1uy, h1wx, h1wy]; norm_num
  have s3 := cex2_step_coords (seq 2)
  have h3ux : (seq 3).uTilde (Sum.inl 0) = -33737 / 45000 := by
    rw [hstep 2, s3.1, h2ux, h2uy, h2wx, h2wy]; norm_num
  have h3uy : (seq 3).uTilde (Sum.inr 0) = 503 / 2250 := by
    rw [hstep 2, s3.2.1, h2ux, h2uy, h2wx, h2wy]; norm_num
  have h3wx : (seq 3).w (Sum.inl 0) = -33737 / 45000 := by
    rw [hstep 2, s3.2.2.2.2.1, ← s3.1, ← hstep 2, h3ux]
  have h3wy : (seq 3).w (Sum.inr 0) = 647 / 2250 := by
    rw [hstep 2, s3.2.2.2.2.2, h2ux, h2uy, h2wx, h2wy]; norm_num
  have s4 := cex2_step_coords (seq 3)
  have h4ux : (seq 4).uTilde (Sum.inl 0) = -8044393 / 13500000 := by
    rw [hstep 3, s4.1, h3ux, h3uy, h3wx, h3wy]; norm_num
  have h4uy : (seq 4).uTilde (Sum.inr 0) = -114533 / 675000 := by
    rw [hstep 3, s4.2.1, h3ux, h3uy, h3wx, h3wy]; norm_num
  have h4wx : (seq 4).w (Sum.inl 0) = -8044393 / 13500000 := by
    rw [hstep 3, s4.2.2.2.2.1, ← s4.1, ← hstep 3, h4ux]
  have h4wy : (seq 4).w (Sum.inr 0) = 308633 / 675000 := by
    rw [hstep 3, s4.2.2.2.2.2, h3ux, h3uy, h3wx, h3wy]; norm_num
  have s5 := cex2_step_coords (seq 4)
  have h5ux : (seq 5).uTilde (Sum.inl 0) = -998597059 / 1350000000 := by
    rw [hstep 4, s5.1, h4ux, h4uy, h4wx, h4wy]; norm_num
  have h5uy : (seq 5).uTilde (Sum.inr 0) = 16290121 / 67500000 := by
    rw [hstep 4, s5.2.1, h4ux, h4uy, h4wx, h4wy]; norm_num
  have h5wx : (seq 5).w (Sum.inl 0) = -998597059 / 1350000000 := by
    rw [hstep 4, s5.2.2.2.2.1, ← s5.1, ← hstep 4, h5ux]
  have h5wy : (seq 5).w (Sum.inr 0) = 16290121 / 67500000 := by
    rw [hstep 4, s5.2.2.2.2.2, h4ux, h4uy, h4wx, h4wy]; norm_num
  refine ⟨?_, h5wx, h5wy⟩
  ext idx; rcases idx with i | i <;> fin_cases i
  · exact h5ux.trans h5wx.symm
  · exact h5uy.trans h5wy.symm

private lemma cex2_oscillation :
    let seq := drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b)
    ∀ m : ℕ, (seq (2 * m + 10)).u (Sum.inr 0) = 0 ∧
      11 / 177 ≤ (seq (2 * m + 11)).u (Sum.inr 0) := by
  intro seq
  have hstep : ∀ k, seq (k + 1) = drgdStep cex2P cex2A cex2c cex2b (1 / 3) (seq k) :=
    fun k ↦ by simp [seq, cex2Eta]
  rcases cex2_init_k5 with ⟨h5eq, h5x, h5y⟩
  have h5_even : -86 / 177 + 6 / 5 * ((seq 5).w (Sum.inl 0) + 40 / 59) -
      5 / 3 * ((seq 5).w (Sum.inr 0) - 12 / 59) ≤ 0 := by rw [h5x, h5y]; norm_num
  have h5_odd : 0 ≤ 11 / 177 - 261 / 250 * ((seq 5).w (Sum.inl 0) + 40 / 59) -
      22 / 25 * ((seq 5).w (Sum.inr 0) - 12 / 59) := by rw [h5x, h5y]; norm_num
  have h7 := cex2_two_step (seq 5) h5eq h5_even h5_odd
  have h7eq : (seq 7).uTilde = (seq 7).w := by rw [hstep 6, hstep 5]; exact h7.2.1
  have h7x : (seq 7).w (Sum.inl 0) + 40 / 59 =
      4969 / 10000 * (-998597059 / 1350000000 + 40 / 59) -
        893 / 1500 * (16290121 / 67500000 - 12 / 59) := by
    rw [hstep 6, hstep 5, h7.2.2.2.1, h5x, h5y]
  have h7y : (seq 7).w (Sum.inr 0) - 12 / 59 =
      -411 / 500 * (-998597059 / 1350000000 + 40 / 59) +
        17 / 75 * (16290121 / 67500000 - 12 / 59) := by
    rw [hstep 6, hstep 5, h7.2.2.2.2, h5x, h5y]
  have h7_even : -86 / 177 + 6 / 5 * ((seq 7).w (Sum.inl 0) + 40 / 59) -
      5 / 3 * ((seq 7).w (Sum.inr 0) - 12 / 59) ≤ 0 := by rw [h7x, h7y]; norm_num
  have h7_odd : 0 ≤ 11 / 177 - 261 / 250 * ((seq 7).w (Sum.inl 0) + 40 / 59) -
      22 / 25 * ((seq 7).w (Sum.inr 0) - 12 / 59) := by rw [h7x, h7y]; norm_num
  have h9 := cex2_two_step (seq 7) h7eq h7_even h7_odd
  have h9eq : (seq 9).uTilde = (seq 9).w := by rw [hstep 8, hstep 7]; exact h9.2.1
  have h9x : (seq 9).w (Sum.inl 0) + 40 / 59 =
      4969 / 10000 * ((seq 7).w (Sum.inl 0) + 40 / 59) -
        893 / 1500 * ((seq 7).w (Sum.inr 0) - 12 / 59) := by
    rw [hstep 8, hstep 7, h9.2.2.2.1]
  have h9y : (seq 9).w (Sum.inr 0) - 12 / 59 =
      -411 / 500 * ((seq 7).w (Sum.inl 0) + 40 / 59) +
        17 / 75 * ((seq 7).w (Sum.inr 0) - 12 / 59) := by
    rw [hstep 8, hstep 7, h9.2.2.2.2]
  have hcone9 : (seq 9).w (Sum.inl 0) + 40 / 59 ≤ 0 ∧
      -(4 / 5) * ((seq 9).w (Sum.inl 0) + 40 / 59) ≤ (seq 9).w (Sum.inr 0) - 12 / 59 ∧
      (seq 9).w (Sum.inr 0) - 12 / 59 ≤ -(11 / 10) * ((seq 9).w (Sum.inl 0) + 40 / 59) := by
    rw [h9x, h9y, h7x, h7y]; refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hinv : ∀ m : ℕ, (seq (2 * m + 9)).uTilde = (seq (2 * m + 9)).w ∧
      let zx := (seq (2 * m + 9)).w (Sum.inl 0) + 40 / 59
      let zy := (seq (2 * m + 9)).w (Sum.inr 0) - 12 / 59
      zx ≤ 0 ∧ -(4 / 5) * zx ≤ zy ∧ zy ≤ -(11 / 10) * zx := by
    intro m; induction m with
    | zero => exact ⟨h9eq, hcone9⟩
    | succ m ih =>
      rcases ih with ⟨heq, hzx, hlo, hhi⟩
      have heven : -86 / 177 + 6 / 5 * ((seq (2 * m + 9)).w (Sum.inl 0) + 40 / 59) -
          5 / 3 * ((seq (2 * m + 9)).w (Sum.inr 0) - 12 / 59) ≤ 0 := by linarith
      have hodd : 0 ≤ 11 / 177 - 261 / 250 * ((seq (2 * m + 9)).w (Sum.inl 0) + 40 / 59) -
          22 / 25 * ((seq (2 * m + 9)).w (Sum.inr 0) - 12 / 59) := by linarith
      have hm := cex2_two_step (seq (2 * m + 9)) heq heven hodd
      have hidx : 2 * (m + 1) + 9 = (2 * m + 9) + 1 + 1 := by omega
      rw [hidx, hstep, hstep]
      refine ⟨hm.2.1, ?_, ?_, ?_⟩ <;> simp only [hm.2.2.2.1, hm.2.2.2.2] <;> linarith
  intro m
  rcases hinv m with ⟨heq, hzx, hlo, hhi⟩
  have heven : -86 / 177 + 6 / 5 * ((seq (2 * m + 9)).w (Sum.inl 0) + 40 / 59) -
      5 / 3 * ((seq (2 * m + 9)).w (Sum.inr 0) - 12 / 59) ≤ 0 := by linarith
  have hodd : 0 ≤ 11 / 177 - 261 / 250 * ((seq (2 * m + 9)).w (Sum.inl 0) + 40 / 59) -
      22 / 25 * ((seq (2 * m + 9)).w (Sum.inr 0) - 12 / 59) := by linarith
  have hm := cex2_two_step (seq (2 * m + 9)) heq heven hodd
  have h10 : seq (2 * m + 10) = drgdStep cex2P cex2A cex2c cex2b (1 / 3) (seq (2 * m + 9)) :=
    hstep (2 * m + 9)
  have h11 : seq (2 * m + 11) = drgdStep cex2P cex2A cex2c cex2b (1 / 3) (seq (2 * m + 10)) :=
    hstep (2 * m + 10)
  refine ⟨by rw [h10]; exact hm.1, ?_⟩
  rw [h11, h10, hm.2.2.1]
  linarith

/-- Divergence of the literal Algorithm 3 initialization (`drgdNetInit c b 1`,
`main.tex:335, 365-366`) under both weak and strong Wolfe line-search conditions (`0 < c₁ < 1/2
< c₂ < 1`) on a strictly positive-definite coupled conic QP ($n = m = 1$, $P = [1/10] \succ 0$,
$A = [2]$, $c = [0]$, $b = [-1]$, $c_1 = 1/10$, $c_2 = 4/5$, $\eta^k \equiv 1/3$). -/
theorem drgdNet_diverges_under_wolfe :
    ∃ (P : Matrix (Fin 1) (Fin 1) ℝ) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (c b : EuclideanSpace ℝ (Fin 1)) (c₁ c₂ : ℝ) (η : ℕ → ℝ),
      P.PosSemidef ∧ P.PosDef ∧
      (∃ xStar sStar yStar,
        IsConicQPKKT P c A b xStar sStar yStar ∧
        IsConicQPPrimalOpt P c A b xStar sStar ∧
        -(kktLinOp P A (kktJoin xStar yStar) + kktVec c b) ∈
          Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar)) ∧
      0 < c₁ ∧ c₁ < 1 / 2 ∧ 1 / 2 < c₂ ∧ c₂ < 1 ∧
      (∀ k, 0 < η k) ∧
      (∀ k, SatisfiesWolfeConditions P A c b
        (drgdSeqFrom P A c b η (drgdNetInitState c b) k).w
        (drgdSeqFrom P A c b η (drgdNetInitState c b) k).uTilde c₁ c₂ (η k)) ∧
      (∀ k, Optimization.SatisfiesStrongWolfe
        (fun t : ℝ ↦ leastSquaresObj P A c b
          (drgdSeqFrom P A c b η (drgdNetInitState c b) k).w
          ((drgdSeqFrom P A c b η (drgdNetInitState c b) k).uTilde -
            t • leastSquaresGrad P A c b
              (drgdSeqFrom P A c b η (drgdNetInitState c b) k).w
              (drgdSeqFrom P A c b η (drgdNetInitState c b) k).uTilde))
        c₁ c₂ (η k)) ∧
      ¬ (∃ uStar, Tendsto
        (fun L ↦ colMatrixToVec
          ((drgdNetEmulateRun P A c b η L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        atTop (𝓝 uStar)) := by
  let c₁ : ℝ := 1 / 10; let c₂ : ℝ := 4 / 5
  have hP_pd : cex2P.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i; fin_cases j; rfl) fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      have hdp : star x ⬝ᵥ (cex2P *ᵥ x) = 1 / 10 * (x 0) ^ 2 := by
        simp [cex2P, dotProduct, Matrix.mulVec]; ring
      rw [hdp]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero hx0)
  have hP : cex2P.PosSemidef := hP_pd.posSemidef
  let xStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 / 2 : ℝ))
  let sStar : EuclideanSpace ℝ (Fin 1) := 0
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 40 : ℝ))
  have hkkt : IsConicQPKKT cex2P cex2c cex2A cex2b xStar sStar yStar := by
    rw [isConicQPKKT_iff, dualCone_nonnegOrthant]
    refine ⟨?_, ?_,
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; simp [sStar],
      ProperCone.mem_nonnegOrthant_iff.mpr fun j ↦ by fin_cases j; norm_num [yStar],
      by simp [sStar]⟩
    · ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [PiLp.add_apply, toEuclideanLin_coord, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      have hA0 : cex2A 0 0 = 2 := rfl; have hx0 : xStar 0 = -1 / 2 := rfl
      have hs0 : sStar 0 = 0 := rfl; have hb0 : cex2b 0 = -1 := rfl
      rw [hA0, hx0, hs0, hb0]; norm_num
    · ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [PiLp.add_apply, PiLp.zero_apply, toEuclideanLin_coord, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.transpose_apply]
      have hP0 : cex2P 0 0 = 1 / 10 := rfl; have hA0 : cex2A 0 0 = 2 := rfl
      have hx0 : xStar 0 = -1 / 2 := rfl; have hy0 : yStar 0 = 1 / 40 := rfl
      have hc0 : cex2c 0 = 0 := rfl
      rw [hP0, hA0, hx0, hy0, hc0]; norm_num
  have hopt : IsConicQPPrimalOpt cex2P cex2c cex2A cex2b xStar sStar :=
    Optimization.isConicQPPrimalOpt_of_isConicQPKKT hP hkkt
  have hinc : -(kktLinOp cex2P cex2A (kktJoin xStar yStar) + kktVec cex2c cex2b) ∈
      Optimization.normalCone (kktCone 1 1) (kktJoin xStar yStar) := by
    rw [mem_kktInclusion_iff_isConicQPKKT, kktPrimal_kktJoin, kktDual_kktJoin]
    have hs_eq : cex2b - Matrix.toEuclideanLin cex2A xStar = sStar := by
      ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [PiLp.sub_apply, toEuclideanLin_coord, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]
      have hA0 : cex2A 0 0 = 2 := rfl; have hx0 : xStar 0 = -1 / 2 := rfl
      have hs0 : sStar 0 = 0 := rfl; have hb0 : cex2b 0 = -1 := rfl
      rw [hA0, hx0, hs0, hb0]; norm_num
    rwa [hs_eq]
  have hstrong : ∀ k, Optimization.SatisfiesStrongWolfe
      (fun t : ℝ ↦ leastSquaresObj cex2P cex2A cex2c cex2b
        (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).w
        ((drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).uTilde -
          t • leastSquaresGrad cex2P cex2A cex2c cex2b
            (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).w
            (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
              (drgdNetInitState cex2c cex2b) k).uTilde)) c₁ c₂ (cex2Eta k) :=
    fun k ↦ cex2_global_strongWolfe _ _
  have hwolfe : ∀ k, SatisfiesWolfeConditions cex2P cex2A cex2c cex2b
      (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).w
      (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).uTilde
      c₁ c₂ (cex2Eta k) := by
    intro k
    rw [satisfiesWeakWolfe_leastSquares_iff cex2P cex2A cex2c cex2b _ _
      (by norm_num [cex2Eta] : 0 < cex2Eta k)]
    refine (hstrong k).satisfiesWeakWolfe ?_
    set w' := (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).w
    set uT' :=
      (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta (drgdNetInitState cex2c cex2b) k).uTilde
    set g := leastSquaresGrad cex2P cex2A cex2c cex2b w' uT'
    have hd : HasDerivAt
        (fun t : ℝ ↦ leastSquaresObj cex2P cex2A cex2c cex2b w' (uT' - t • g))
        (-‖g‖ ^ 2) 0 := by
      have hline := (hasDerivAt_const (0 : ℝ) uT').sub ((hasDerivAt_id (0 : ℝ)).smul_const g)
      have hcomp := (hasFDerivAt_leastSquaresObj cex2P cex2A cex2c cex2b w'
        (uT' - (0 : ℝ) • g)).comp_hasDerivAt 0 hline
      exact hcomp.congr_deriv (by simp [innerSL_apply_apply, inner_neg_right, g])
    rw [hd.deriv]; exact neg_nonpos.mpr (sq_nonneg _)
  have hdiv : ¬ ∃ uStar, Tendsto
      (fun L ↦ colMatrixToVec
        ((drgdNetEmulateRun cex2P cex2A cex2c cex2b cex2Eta L).u *
          (1 : Matrix (Fin 1) (Fin 1) ℝ))) atTop (𝓝 uStar) := by
    rintro ⟨uStar, hlim⟩
    have heq : (fun L ↦ colMatrixToVec
        ((drgdNetEmulateRun cex2P cex2A cex2c cex2b cex2Eta L).u *
          (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
        fun L ↦ (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
          (drgdNetInitState cex2c cex2b) L).u :=
      funext fun L ↦ drgdNet_emulates_drgdSeq cex2P cex2A cex2c cex2b cex2Eta L
    rw [heq] at hlim
    have hcoord : Tendsto (fun k ↦ (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
        (drgdNetInitState cex2c cex2b) k).u (Sum.inr 0)) atTop (𝓝 (uStar (Sum.inr 0))) :=
      (PiLp.continuous_apply 2 _ (Sum.inr 0)).tendsto _ |>.comp hlim
    have hsub10 : Tendsto (fun m : ℕ ↦ 2 * m + 10) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hsub11 : Tendsto (fun m : ℕ ↦ 2 * m + 11) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by omega⟩
    have hconst0 : (fun m : ℕ ↦ (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
        (drgdNetInitState cex2c cex2b) (2 * m + 10)).u (Sum.inr 0)) = fun _ ↦ (0 : ℝ) :=
      funext fun m ↦ (cex2_oscillation m).1
    have hcomp0 : Tendsto (fun m : ℕ ↦ (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
        (drgdNetInitState cex2c cex2b) (2 * m + 10)).u (Sum.inr 0))
        atTop (𝓝 (uStar (Sum.inr 0))) := hcoord.comp hsub10
    have hu0 : uStar (Sum.inr 0) = 0 :=
      tendsto_nhds_unique hcomp0 (by rw [hconst0]; exact tendsto_const_nhds)
    have hge : ∀ m : ℕ, 11 / 177 ≤ (drgdSeqFrom cex2P cex2A cex2c cex2b cex2Eta
        (drgdNetInitState cex2c cex2b) (2 * m + 11)).u (Sum.inr 0) :=
      fun m ↦ (cex2_oscillation m).2
    linarith [ge_of_tendsto (hcoord.comp hsub11) (Eventually.of_forall hge)]
  exact ⟨cex2P, cex2A, cex2c, cex2b, c₁, c₂, cex2Eta, hP, hP_pd,
    ⟨xStar, sStar, yStar, hkkt, hopt, hinc⟩,
    by norm_num [c₁], by norm_num [c₁], by norm_num [c₂], by norm_num [c₂],
    fun _ ↦ by norm_num [cex2Eta], hwolfe, hstrong, hdiv⟩

end Counterexamples

end Papers.arxiv_2508_11869

end
