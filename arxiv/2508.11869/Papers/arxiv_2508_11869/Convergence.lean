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
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence of Classical DR, Lemma 4, Corollary 5, and Conditional Proposition 1

Formalization of Section 3.2 (Algorithm 1 convergence and $\mathcal{O}(1/k)$ residual rate),
Appendix A Lemma 4 (`lem:conv_repl`), Appendix A Corollary 5 (`cor:5-2`, Combettes 2004
Corollary 5.2), and conditional convergence of Algorithm 2 (`alg:replaced`, Proposition 1,
`prop:convergence`) and Algorithm 3 (`alg:network`) under summable shadow increments in
Xiong et al., *Solving Quadratic Programs via Deep Unrolled Douglas-Rachford Splitting*
(`arXiv:2508.11869v1`), verified under standard Lean axioms:

1. **Lemma 4 (`lem:conv_repl`, `main.tex:822-885`)**: Lipschitz bound $L^k = \eta^k
   L_{\mathrm{op}}$ and strong monotonicity $m^k = \eta^k$ of $\Phi_k$, nonexpansiveness of
   $2\Phi_k - \mathrm{Id}$ under $0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$ (assumed in
   `main.tex:871-872`, with nonsymmetric eigenvalue notation repaired via
   $1 / L_{\mathrm{op}}^2$), firm nonexpansiveness of $T_k$,
   $\sum_{k \in \mathbb{N}} \|T_k(w^k) - w^k\|^2 < \infty$, and $\|w^{k+1} - w^k\| \to 0$.
   (Existing public identifiers retain the `lemma3_*` prefix for downstream stability.)
2. **Corollary 5 (`cor:5-2`, Combettes 2004 Corollary 5.2, `main.tex:887-901`)**: weak convergence
   of inexact Douglas–Rachford iterations with $\sum_k \nu_k (\|a_k\| + \|b_k\|) < \infty$.
   (Existing public identifier retains the `corollary1_*` prefix for downstream stability.)
3. **Classical DR convergence & $\mathcal{O}(1/k)$ rate (`alg:dr`, `main.tex:254-256`)**: PEP
   bound $\|w^{k+1} - w^k\|^2 \le \frac{k^k}{(k+1)^{k+1}} \|w^*\|^2$, $\mathcal{O}(1/k)$ rate,
   and strong convergence of $u^k$, $x^k$, and $y^k$ to a KKT and primal optimal solution.
4. **Conditional Proposition 1 & Algorithm 3 recovery (`prop:convergence`, `main.tex:320-324,
   365-366, 983-1022`)**: under Wolfe line search and the missing shadow-increment summability
   hypothesis $\sum_k \|w^{k+1} - w^k\| < +\infty$, both Algorithm 2 (`drgdSeq`, `drgdSeqFrom`)
   and its emulated $L$-layer DR-GD Net (`drgdNetEmulateRun`, `drgdNetForward`) converge to a
   KKT and primal optimal solution.

## Main declarations

- `drgdPhi_sub_drgdPhi`, `drgdPhi_lipschitz`, `inner_transposeIdAdd_self_ge`,
  `drgdPhi_stronglyMonotone`, `norm_two_smul_drgdPhi_sub_sq_le`,
  `two_smul_drgdPhi_sub_id_lipschitz`, `isFirmlyNonexpansive_drgdStepOp`,
  `norm_sub_fixedPoint_sq_le_of_isFirmlyNonexpansive`, `lemma3_summable_step_norm_sq`,
  `lemma3_tendsto_step_zero`, `corollary1_combettes_inexactDR`,
  `tendsto_of_tendsto_toWeakSpace_euclidean`, `drSeq_step_norm_sq_le_of_fixedPoint`,
  `drSeq_step_norm_sq_rate`, `drSeq_convergence`,
  `drgdSeqFrom_convergence_of_summable_diff`, `proposition1_convergence_of_summable_diff`,
  `drgdNet_convergence_of_summable_diff`, `drgdNet_zeroInit_convergence_of_summable_diff`.

## Formalization Notes

In `main.tex:855-872`, Lemma 4 (`lem:conv_repl`) uses $\lambda_{\max}(I+M)$ and
$\lambda_{\min}(I+M)$ although $I+M$ is nonsymmetric for $A \ne 0$, and assumes
$\eta^k < \lambda_{\min}(I+M) / \lambda_{\max}^2(I+M)$ in the proof while omitting that bound
from the statement (`main.tex:822-836`). We repair the constants to $L_{\mathrm{op}} =
\max(1, \|I+M\|)$ and $1$ ($\langle (I+M)^\top v, v \rangle \ge \|v\|^2$) and state
$0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$ explicitly in `lemma3_summable_step_norm_sq` and
`lemma3_tendsto_step_zero`.
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2508_11869

/-! ### Operator Bounds & Lemma 4 (`lem:conv_repl`, `main.tex:822-885`) -/

section Lemma3Convergence

/-- Difference formula $\Phi_k(w_1) - \Phi_k(w_2) = \eta^k (I + M)^\top (w_1 - w_2)$
(`main.tex:853`). -/
theorem drgdPhi_sub_drgdPhi {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (η : ℝ) (uTildePrev w₁ w₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    drgdPhi P A c b η uTildePrev w₁ - drgdPhi P A c b η uTildePrev w₂ =
      η • Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) (w₁ - w₂) := by
  rw [drgdPhi_eq_expanded, drgdPhi_eq_expanded]
  have hsub : (w₁ - kktVec c b) - (w₂ - kktVec c b) = w₁ - w₂ := sub_sub_sub_cancel_right _ _ _
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, hsub]

/-- Lipschitz continuity of $\Phi_k$ (`main.tex:855`):
$\|\Phi_k(w_1) - \Phi_k(w_2)\| \le \eta^k L_{\mathrm{op}} \|w_1 - w_2\|$ for $\eta^k \ge 0$. -/
theorem drgdPhi_lipschitz {n m : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη : 0 ≤ η) (uTildePrev w₁ w₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖drgdPhi P A c b η uTildePrev w₁ - drgdPhi P A c b η uTildePrev w₂‖ ≤
      η * idAddKktLinOpNormBound P A * ‖w₁ - w₂‖ := by
  rw [drgdPhi_sub_drgdPhi, norm_smul, Real.norm_of_nonneg hη, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_transposeIdAdd_le P A (w₁ - w₂)) hη

/-- Strong monotonicity of $(I + M)^\top$ with constant $1$:
$\langle (I + M)^\top v, v \rangle \ge \|v\|^2$ when $P \succeq 0$ (`main.tex:858` & `962`). -/
theorem inner_transposeIdAdd_self_ge {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖v‖ ^ 2 ≤ ⟪Matrix.toEuclideanLin (1 + (kktMatrix P A)ᵀ) v, v⟫_ℝ := by
  rw [inner_transposeIdAdd_left, idAddKktLinOp_apply, inner_add_right, real_inner_self_eq_norm_sq]
  linarith [inner_kktLinOp_nonneg hP A v]

/-- Strong monotonicity of $\Phi_k$ (`main.tex:858-860`):
$\langle \Phi_k(w_1) - \Phi_k(w_2), w_1 - w_2 \rangle \ge \eta^k \|w_1 - w_2\|^2$
for $\eta^k \ge 0$. -/
theorem drgdPhi_stronglyMonotone {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη : 0 ≤ η) (uTildePrev w₁ w₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    η * ‖w₁ - w₂‖ ^ 2 ≤
      ⟪drgdPhi P A c b η uTildePrev w₁ - drgdPhi P A c b η uTildePrev w₂, w₁ - w₂⟫_ℝ := by
  rw [drgdPhi_sub_drgdPhi, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (inner_transposeIdAdd_self_ge hP A (w₁ - w₂)) hη

/-- Quadratic expansion bound (`main.tex:861-868`):
$\|(2\Phi_k(w_1) - w_1) - (2\Phi_k(w_2) - w_2)\|^2 \le
(4(\eta^k L_{\mathrm{op}})^2 - 4\eta^k + 1) \|w_1 - w_2\|^2$. -/
theorem norm_two_smul_drgdPhi_sub_sq_le {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη : 0 ≤ η) (uTildePrev w₁ w₂ : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    ‖(2 • drgdPhi P A c b η uTildePrev w₁ - w₁) -
        (2 • drgdPhi P A c b η uTildePrev w₂ - w₂)‖ ^ 2 ≤
      (4 * (η * idAddKktLinOpNormBound P A) ^ 2 - 4 * η + 1) * ‖w₁ - w₂‖ ^ 2 := by
  set dPhi := drgdPhi P A c b η uTildePrev w₁ - drgdPhi P A c b η uTildePrev w₂
  set dw := w₁ - w₂
  have hrew : (2 • drgdPhi P A c b η uTildePrev w₁ - w₁) -
      (2 • drgdPhi P A c b η uTildePrev w₂ - w₂) = (2 : ℝ) • dPhi - dw := by
    dsimp only [dPhi, dw]
    module
  rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    real_inner_smul_left]
  have hlip : ‖dPhi‖ ≤ η * idAddKktLinOpNormBound P A * ‖dw‖ :=
    drgdPhi_lipschitz P A c b hη uTildePrev w₁ w₂
  have hmono : η * ‖dw‖ ^ 2 ≤ ⟪dPhi, dw⟫_ℝ :=
    drgdPhi_stronglyMonotone hP A c b hη uTildePrev w₁ w₂
  have hlip_sq : ‖dPhi‖ ^ 2 ≤ (η * idAddKktLinOpNormBound P A * ‖dw‖) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (mul_nonneg hη (pos_idAddKktLinOpNormBound P A).le)
        (norm_nonneg _))])
  nlinarith

/-- Nonexpansiveness of $2\Phi_k - \mathrm{Id}$ (`main.tex:869-873`): when
$0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$, $2\Phi_k - \mathrm{Id}$ is $1$-Lipschitz. -/
theorem two_smul_drgdPhi_sub_id_lipschitz {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη0 : 0 ≤ η) (hη_ub : η ≤ 1 / idAddKktLinOpNormBound P A ^ 2)
    (uTildePrev : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    LipschitzWith 1 (fun w ↦ 2 • drgdPhi P A c b η uTildePrev w - w) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro w₁ w₂
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hLpos : 0 < idAddKktLinOpNormBound P A ^ 2 :=
    sq_pos_of_pos (pos_idAddKktLinOpNormBound P A)
  have hcoeff : 4 * (η * idAddKktLinOpNormBound P A) ^ 2 - 4 * η + 1 ≤ 1 := by
    have h1 : η * idAddKktLinOpNormBound P A ^ 2 ≤ 1 := (le_div_iff₀ hLpos).mp hη_ub
    have h2 : (η * idAddKktLinOpNormBound P A) ^ 2 ≤ η := by
      calc (η * idAddKktLinOpNormBound P A) ^ 2
          = η * (η * idAddKktLinOpNormBound P A ^ 2) := by ring
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left h1 hη0
        _ = η := mul_one η
    linarith
  have hsq : ‖(2 • drgdPhi P A c b η uTildePrev w₁ - w₁) -
      (2 • drgdPhi P A c b η uTildePrev w₂ - w₂)‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    calc ‖(2 • drgdPhi P A c b η uTildePrev w₁ - w₁) -
            (2 • drgdPhi P A c b η uTildePrev w₂ - w₂)‖ ^ 2
        ≤ (4 * (η * idAddKktLinOpNormBound P A) ^ 2 - 4 * η + 1) * ‖w₁ - w₂‖ ^ 2 :=
          norm_two_smul_drgdPhi_sub_sq_le hP A c b hη0 uTildePrev w₁ w₂
      _ ≤ 1 * ‖w₁ - w₂‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = ‖w₁ - w₂‖ ^ 2 := one_mul _
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- Firm nonexpansiveness of $T_k = \frac{1}{2}(\mathrm{Id} + C_{N_{\mathcal{C}}}(2\Phi_k -
\mathrm{Id}))$ (`main.tex:875`) when $0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$. -/
theorem isFirmlyNonexpansive_drgdStepOp {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℝ} (hη0 : 0 ≤ η) (hη_ub : η ≤ 1 / idAddKktLinOpNormBound P A ^ 2)
    (uTildePrev : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    IsFirmlyNonexpansive (drgdStepOp P A c b η uTildePrev) := by
  have hCayley : LipschitzWith 1
      (MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone n m)) 1) :=
    MonotoneOperator.lipschitzWith_one_cayleyOp
      (MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_kktCone n m)
        (isClosed_kktCone n m) (convex_kktCone n m)) zero_lt_one
  have hcomp : LipschitzWith 1
      (fun w ↦ MonotoneOperator.cayleyOp (VariationalAnalysis.convexNormalCone (kktCone n m)) 1
        (2 • drgdPhi P A c b η uTildePrev w - w)) := by
    simpa [Function.comp_def] using
      hCayley.comp (two_smul_drgdPhi_sub_id_lipschitz hP A c b hη0 hη_ub uTildePrev)
  exact MonotoneOperator.isFirmlyNonexpansive_half_id_add_of_lipschitzWith_one hcomp

/-- Fejér descent inequality for a firmly nonexpansive step $w_{k+1} = T_k(w_k)$ at a common
fixed point $w^* \in \bigcap_k \mathrm{Fix}(T_k)$. -/
theorem norm_sub_fixedPoint_sq_le_of_isFirmlyNonexpansive {H : Type*}
    [NormedAddCommGroup H] {T : H → H}
    (hT : IsFirmlyNonexpansive T) {wStar : H} (hwStar : T wStar = wStar) (w : H) :
    ‖T w - wStar‖ ^ 2 + ‖T w - w‖ ^ 2 ≤ ‖w - wStar‖ ^ 2 := by
  have hfirm := hT.isStronglyQuasiNonexpansive_one w wStar hwStar
  rwa [one_mul, norm_sub_rev w (T w)] at hfirm

/-- **Lemma 4 (Part 1)** (`lem:conv_repl`, `main.tex:822-880`):
when $0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$ (`main.tex:871-872`) and there exists a common fixed
point $w^* \in \bigcap_{k \in \mathbb{N}} \mathrm{Fix}(T_k)$, the squared step residuals
are summable: $\sum_{k \in \mathbb{N}} \|T_k(w^k) - w^k\|^2 < +\infty$. -/
theorem lemma3_summable_step_norm_sq {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη_ub : ∀ k, η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2)
    (wStar : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (hwStar : ∀ k, drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar) :
    Summable (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖ ^ 2) := by
  let w : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun k ↦ (drgdSeq P A c b η k).w
  have hstep : ∀ k, w (k + 1) =
      drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde (w k) := by
    intro k
    have h2 := lemma2_drgdStep_eq_T_k P A c b (η k) (drgdSeq P A c b η k)
    dsimp only [w]
    rw [drgdSeq_succ, h2]
    abel
  have hdesc : ∀ k, ‖w (k + 1) - w k‖ ^ 2 ≤ ‖w k - wStar‖ ^ 2 - ‖w (k + 1) - wStar‖ ^ 2 := by
    intro k
    rw [hstep k]
    have hfirm := norm_sub_fixedPoint_sq_le_of_isFirmlyNonexpansive
      (isFirmlyNonexpansive_drgdStepOp hP A c b (hη0 k) (hη_ub k) (drgdSeq P A c b η k).uTilde)
      (hwStar k) (w k)
    linarith
  refine summable_of_sum_range_le (c := ‖w 0 - wStar‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
  calc ∑ k ∈ Finset.range N, ‖w (k + 1) - w k‖ ^ 2
      ≤ ∑ k ∈ Finset.range N, (‖w k - wStar‖ ^ 2 - ‖w (k + 1) - wStar‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hdesc k
    _ = ‖w 0 - wStar‖ ^ 2 - ‖w N - wStar‖ ^ 2 :=
        Finset.sum_range_sub' (fun k ↦ ‖w k - wStar‖ ^ 2) N
    _ ≤ ‖w 0 - wStar‖ ^ 2 := sub_le_self _ (sq_nonneg _)

/-- **Lemma 4 (Part 2)** (`lem:conv_repl`, `main.tex:834` & `883`):
$\|w^{k+1} - w^k\| \to 0$ as $k \to \infty$ when $0 \le \eta^k \le 1 / L_{\mathrm{op}}^2$
(`main.tex:871-872`) and a common fixed point exists. -/
theorem lemma3_tendsto_step_zero {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {η : ℕ → ℝ} (hη0 : ∀ k, 0 ≤ η k)
    (hη_ub : ∀ k, η k ≤ 1 / idAddKktLinOpNormBound P A ^ 2)
    (wStar : EuclideanSpace ℝ (Fin n ⊕ Fin m))
    (hwStar : ∀ k, drgdStepOp P A c b (η k) (drgdSeq P A c b η k).uTilde wStar = wStar) :
    Tendsto (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)
      atTop (𝓝 0) := by
  have hsq0 : Tendsto
      (fun k ↦ ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖ ^ 2)
      atTop (𝓝 0) :=
    (lemma3_summable_step_norm_sq hP A c b hη0 hη_ub wStar hwStar).tendsto_atTop_zero
  have hsqrt := hsq0.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

end Lemma3Convergence

/-! ### Corollary 5 (`cor:5-2`, Combettes 2004 Corollary 5.2, `main.tex:887-901`) -/

section Corollary1Combettes

/-- **Corollary 5** (`cor:5-2`, Corollary 5.2 of Combettes 2004, `main.tex:887-901`):
for maximal monotone operators $A, B$ on a Hilbert space $\mathcal{H}$ with
$0 \in (A + B)^{-1}(0)$ feasible, $\gamma > 0$, $\nu_k \in (0, 2)$ with
$\sum_{k \in \mathbb{N}} \nu_k(2 - \nu_k) = +\infty$, and
$\sum_{k \in \mathbb{N}} \nu_k (\|a_k\| + \|b_k\|) < +\infty$, the inexact Douglas–Rachford
sequence
$$x_{k+1} = x_k + \nu_k \left(R_{\gamma A}(2(R_{\gamma B}(x_k) + b_k) - x_k) + a_k -
(R_{\gamma B}(x_k) + b_k)\right)$$
converges weakly to a unique point $x \in \mathcal{H}$ with
$R_{\gamma B}(x) \in (A + B)^{-1}(0)$. -/
theorem corollary1_combettes_inexactDR {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hB : MonotoneOperator.IsMaximalMonotone B)
    (hzer : (MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B)).Nonempty)
    {γ : ℝ} (hγ : 0 < γ)
    {ν : ℕ → ℝ} (hν : ∀ k, ν k ∈ Set.Ioo (0 : ℝ) 2)
    (hdiv : ¬ Summable (fun k ↦ ν k * (2 - ν k)))
    {x a b : ℕ → H}
    (herr : Summable (fun k ↦ ν k * (‖a k‖ + ‖b k‖)))
    (hstep : ∀ k, x (k + 1) = x k + ν k •
      (MonotoneOperator.resolvent A γ
        ((2 : ℝ) • (MonotoneOperator.resolvent B γ (x k) + b k) - x k) + a k -
        (MonotoneOperator.resolvent B γ (x k) + b k))) :
    ∃! xStar : H,
      xStar ∈ Function.fixedPoints (MonotoneOperator.douglasRachfordOp A B γ) ∧
      MonotoneOperator.resolvent B γ xStar ∈
        MonotoneOperator.zeroSet (MonotoneOperator.opAdd A B) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  MonotoneOperator.existsUnique_tendsto_toWeakSpace_inexactDR
    hA hB hzer hγ (fun k ↦ (hν k).1.le) (fun k ↦ (hν k).2.le) hdiv herr hstep

end Corollary1Combettes

/-! ### Classical Douglas–Rachford Convergence & $\mathcal{O}(1/k)$ Rate (`alg:dr`) -/

section ClassicalDRConvergence

private lemma zeroSet_opAdd_kkt_nonempty {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m))
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀) :
    (MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (VariationalAnalysis.convexNormalCone (kktCone n m))
      (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
        (kktVec c b)))).Nonempty := by
  rcases hsol with ⟨u₀, hu₀⟩
  refine ⟨u₀, ?_⟩
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨-(kktLinOp P A u₀ + kktVec c b), ?_, kktLinOp P A u₀ + kktVec c b, ?_,
    neg_add_cancel _⟩
  · rwa [VariationalAnalysis.mem_convexNormalCone_iff, ← Optimization.mem_normalCone_iff]
  · rw [MonotoneOperator.mem_shiftValOp_iff]
    exact ⟨kktLinOp P A u₀, MonotoneOperator.mem_ofFun_iff.mpr rfl, rfl⟩

private lemma kktInclusion_of_mem_zeroSet_opAdd {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (c : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) {uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m)}
    (huStar_zer : uStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd
      (VariationalAnalysis.convexNormalCone (kktCone n m))
      (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
        (kktVec c b)))) :
    -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar := by
  rw [MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff] at huStar_zer
  rcases huStar_zer with ⟨v₁, hv₁, v₂, hv₂, hsum⟩
  rw [MonotoneOperator.mem_shiftValOp_iff] at hv₂
  rcases hv₂ with ⟨v₀, hv₀, hv₂_eq⟩
  rw [MonotoneOperator.mem_ofFun_iff] at hv₀
  have hv₁' : v₁ = -(kktLinOp P A uStar + kktVec c b) := by
    rw [← hv₂_eq, hv₀] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  rw [← hv₁', Optimization.mem_normalCone_iff, ← VariationalAnalysis.mem_convexNormalCone_iff]
  exact hv₁

private lemma conicQPPrimalOpt_of_kkt {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m)}
    (hkkt : IsConicQPKKT P c A b (kktPrimal uStar)
      (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar)) :
    IsConicQPPrimalOpt P c A b (kktPrimal uStar)
      (b - Matrix.toEuclideanLin A (kktPrimal uStar)) := by
  obtain ⟨s, hs_opt⟩ := (isConicQPPrimalOpt_iff_exists_kkt hP c A b (kktPrimal uStar)).mpr
    ⟨b - Matrix.toEuclideanLin A (kktPrimal uStar), kktDual uStar, hkkt⟩
  have hs_eq : s = b - Matrix.toEuclideanLin A (kktPrimal uStar) :=
    eq_sub_of_add_eq' hs_opt.1.1
  rwa [hs_eq] at hs_opt

private lemma drStep_fixedPoint_norm_proj_eq {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {wStar : EuclideanSpace ℝ (Fin n ⊕ Fin m)}
    (hwStar_fix : wStar ∈ Function.fixedPoints (MonotoneOperator.douglasRachfordOp
      (VariationalAnalysis.convexNormalCone (kktCone n m))
      (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u))
        (kktVec c b)) 1)) :
    projKktCone (2 • invIdAddKktLinOp P A (wStar - kktVec c b) - wStar) =
      invIdAddKktLinOp P A (wStar - kktVec c b) := by
  rw [Function.mem_fixedPoints_iff, MonotoneOperator.douglasRachfordOp_apply,
    resolvent_normalCone_kktCone, resolvent_kktAffineOp_eq_invIdAdd hP A c b] at hwStar_fix
  have h0 : (projKktCone ((2 : ℝ) • invIdAddKktLinOp P A (wStar - kktVec c b) - wStar) +
      wStar - invIdAddKktLinOp P A (wStar - kktVec c b)) - wStar = 0 :=
    sub_eq_zero.mpr hwStar_fix
  rw [add_sub_right_comm, add_sub_cancel_right, sub_eq_zero] at h0
  simpa [two_smul] using h0

private lemma kktOp_maximalMonotone {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (q : EuclideanSpace ℝ (Fin n ⊕ Fin m)) :
    MonotoneOperator.IsMaximalMonotone (VariationalAnalysis.convexNormalCone (kktCone n m)) ∧
      MonotoneOperator.IsMaximalMonotone
        (MonotoneOperator.shiftValOp (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) q) :=
  ⟨MonotoneOperator.isMaximalMonotone_convexNormalCone (nonempty_kktCone n m)
    (isClosed_kktCone n m) (convex_kktCone n m), isMaximalMonotone_kktAffineOp hP A q⟩

/-- In a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`, weak convergence
(`Tendsto (toWeakSpace ℝ E ∘ x) atTop (𝓝 (toWeakSpace ℝ E xStar))`) implies strong norm
convergence `Tendsto x atTop (𝓝 xStar)` (`main.tex:1020`). -/
theorem tendsto_of_tendsto_toWeakSpace_euclidean {ι : Type*}
    {x : ℕ → EuclideanSpace ℝ ι} {xStar : EuclideanSpace ℝ ι}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ ι) (x k))
      atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ ι) xStar))) :
    Tendsto x atTop (𝓝 xStar) := by
  have hcoord : ∀ i : ι, Tendsto (fun k ↦ x k i) atTop (𝓝 (xStar i)) := fun i ↦
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : ι ↦ ℝ) i)
  have hind : Topology.IsInducing (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := ⟨rfl⟩
  rw [hind.tendsto_nhds_iff, tendsto_pi_nhds]
  exact hcoord

/-- Sharp PEP bound for Algorithm 1 (`alg:dr`, `main.tex:256`) at any fixed point $w^*$ of
`drStep`:
$$\|w^{k+1} - w^k\|^2 \le \frac{k^k}{(k + 1)^{k+1}} \|w^*\|^2.$$ -/
theorem drSeq_step_norm_sq_le_of_fixedPoint {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {wStar : EuclideanSpace ℝ (Fin n ⊕ Fin m)}
    (hwStar : (drStep P A c b ⟨0, 0, wStar⟩).w = wStar) (k : ℕ) :
    ‖(drSeq P A c b (k + 1)).w - (drSeq P A c b k).w‖ ^ 2 ≤
      ((k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)) * ‖wStar‖ ^ 2 := by
  let Aop := VariationalAnalysis.convexNormalCone (kktCone n m)
  let Bop := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)
  obtain ⟨hA, hB⟩ := kktOp_maximalMonotone hP A (kktVec c b)
  have hdr_eq : ∀ w, MonotoneOperator.drOperator Aop Bop 1 1 w =
      MonotoneOperator.douglasRachfordOp Aop Bop 1 w := fun w ↦ by
    rw [MonotoneOperator.drOperator_eq_add_smul_sub, MonotoneOperator.douglasRachfordOp_apply,
      one_smul]
    abel
  have hfp : wStar ∈ Function.fixedPoints (MonotoneOperator.drOperator Aop Bop 1 1) := by
    rw [Function.mem_fixedPoints_iff, hdr_eq,
      ← drStep_w_eq_douglasRachfordOp hP A c b ⟨0, 0, wStar⟩]
    exact hwStar
  let wShift : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin m) := fun j ↦ (drSeq P A c b (j - 1)).w
  have hwShift : ∀ j, 1 ≤ j →
      wShift (j + 1) = MonotoneOperator.drOperator Aop Bop 1 1 (wShift j) := by
    intro j hj
    dsimp only [wShift]
    have hj_eq : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [hj_eq, drSeq_succ, drStep_w_eq_douglasRachfordOp hP, ← hdr_eq]
  have hpep := MonotoneOperator.norm_drOperator_one_sub_sq_le hA hB zero_lt_one hfp hwShift
    (N := k + 1) (Nat.succ_pos k)
  have hlhs : MonotoneOperator.drOperator Aop Bop 1 1 (wShift (k + 1)) - wShift (k + 1) =
      (drSeq P A c b (k + 1)).w - (drSeq P A c b k).w := by
    rw [← hwShift (k + 1) (Nat.succ_pos k)]
    simp [wShift]
  have hw0 : (drSeq P A c b 0).w = 0 := rfl
  have hw1 : wShift 1 - wStar = -wStar := by
    simp [wShift, hw0]
  rw [hlhs, hw1, norm_neg] at hpep
  simpa [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hpep

/-- $\mathcal{O}(1/k)$ squared residual rate for Algorithm 1 (`alg:dr`, `main.tex:256`):
when (`eq:inclusion`) has a solution, there exists $C \ge 0$ such that
$\|w^{k+1} - w^k\|^2 \le C / (k + 1)$ for all $k$, and $\|w^{k+1} - w^k\|^2 \to 0$. -/
theorem drSeq_step_norm_sq_rate {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ k : ℕ, ‖(drSeq P A c b (k + 1)).w - (drSeq P A c b k).w‖ ^ 2 ≤
        C / ((k : ℝ) + 1)) ∧
      Tendsto (fun k ↦ ‖(drSeq P A c b (k + 1)).w - (drSeq P A c b k).w‖ ^ 2)
        atTop (𝓝 0) := by
  let Aop := VariationalAnalysis.convexNormalCone (kktCone n m)
  let Bop := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)
  obtain ⟨hA, hB⟩ := kktOp_maximalMonotone hP A (kktVec c b)
  obtain ⟨z, hz⟩ := zeroSet_opAdd_kkt_nonempty P A c b hsol
  obtain ⟨wStar, hwStar_fp, _⟩ :=
    (MonotoneOperator.mem_zeroSet_opAdd_iff_exists_fixedPoint_drOperator
      hA hB zero_lt_one one_ne_zero).mp hz
  have hwStar : (drStep P A c b ⟨0, 0, wStar⟩).w = wStar := by
    rw [drStep_w_eq_douglasRachfordOp hP]
    rw [Function.mem_fixedPoints_iff, MonotoneOperator.drOperator_eq_add_smul_sub,
      one_smul] at hwStar_fp
    have hdoug : MonotoneOperator.douglasRachfordOp Aop Bop 1 wStar =
        wStar + (MonotoneOperator.resolvent Aop 1
          ((2 : ℝ) • MonotoneOperator.resolvent Bop 1 wStar - wStar) -
            MonotoneOperator.resolvent Bop 1 wStar) := by
      rw [MonotoneOperator.douglasRachfordOp_apply]; abel
    rw [← hdoug] at hwStar_fp
    exact hwStar_fp
  have hbound : ∀ k : ℕ,
      ‖(drSeq P A c b (k + 1)).w - (drSeq P A c b k).w‖ ^ 2 ≤ ‖wStar‖ ^ 2 / ((k : ℝ) + 1) := by
    intro k
    have hpep := drSeq_step_norm_sq_le_of_fixedPoint hP A c b hwStar k
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcoeff : (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := by
      have hfrac : (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) =
          ((k : ℝ) / ((k : ℝ) + 1)) ^ k * (1 / ((k : ℝ) + 1)) := by
        rw [pow_succ, div_pow, mul_one_div, div_div]
      have hpow_le : ((k : ℝ) / ((k : ℝ) + 1)) ^ k ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one hk1_pos).mpr (by linarith))
      calc (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)
          = ((k : ℝ) / ((k : ℝ) + 1)) ^ k * (1 / ((k : ℝ) + 1)) := hfrac
        _ ≤ 1 * (1 / ((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = 1 / ((k : ℝ) + 1) := one_mul _
    calc ‖(drSeq P A c b (k + 1)).w - (drSeq P A c b k).w‖ ^ 2
        ≤ ((k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1)) * ‖wStar‖ ^ 2 := hpep
      _ ≤ (1 / ((k : ℝ) + 1)) * ‖wStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = ‖wStar‖ ^ 2 / ((k : ℝ) + 1) := by ring
  have hlim0 : Tendsto (fun k : ℕ ↦ ‖wStar‖ ^ 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (‖wStar‖ ^ 2)).comp (tendsto_add_atTop_nat 1)).congr
      (fun k ↦ by simp [Nat.cast_add, Nat.cast_one])
  exact ⟨‖wStar‖ ^ 2, sq_nonneg _, hbound, squeeze_zero (fun _ ↦ sq_nonneg _) hbound hlim0⟩

/-- Convergence of classical Douglas–Rachford splitting (`alg:dr`, `main.tex:254-255`):
when $P \succeq 0$ and the monotone inclusion (`eq:inclusion`) has a solution, the iterates
$\{u^k\}$, $\{x^k\}$, and $\{y^k\}$ of Algorithm 1 converge to a primal-dual optimal solution
$u^* = (x^*, y^*)$ of (`eq:qcp`). -/
theorem drSeq_convergence {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀) :
    ∃ uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar ∧
      IsConicQPKKT P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) ∧
      IsConicQPPrimalOpt P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ (drSeq P A c b k).u) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ kktPrimal (drSeq P A c b k).u) atTop (𝓝 (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ kktDual (drSeq P A c b k).u) atTop (𝓝 (kktDual uStar)) := by
  let Aop := VariationalAnalysis.convexNormalCone (kktCone n m)
  let Bop := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)
  obtain ⟨hA, hB⟩ := kktOp_maximalMonotone hP A (kktVec c b)
  have hzer := zeroSet_opAdd_kkt_nonempty P A c b hsol
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (2 - 1)) := by
    norm_num
    rw [summable_const_iff]
    exact one_ne_zero
  have herr_sum : Summable (fun _ : ℕ ↦
      (1 : ℝ) * (‖(0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))‖ +
        ‖(0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))‖)) := by
    simp [summable_zero]
  have hstep : ∀ k, (drSeq P A c b (k + 1)).w =
      (drSeq P A c b k).w + (1 : ℝ) •
        (MonotoneOperator.resolvent Aop 1
          ((2 : ℝ) • (MonotoneOperator.resolvent Bop 1 (drSeq P A c b k).w + 0) -
            (drSeq P A c b k).w) + 0 -
          (MonotoneOperator.resolvent Bop 1 (drSeq P A c b k).w + 0)) := by
    intro k
    rw [drSeq_succ, drStep_w_eq_douglasRachfordOp hP, MonotoneOperator.douglasRachfordOp_apply,
      add_zero, one_smul]
    dsimp only [Aop, Bop]
    abel_nf
  obtain ⟨wStar, ⟨hwStar_fix, huStar_zer, hw_weak⟩, _⟩ :=
    corollary1_combettes_inexactDR (x := fun k ↦ (drSeq P A c b k).w)
      hA hB hzer zero_lt_one (fun _ ↦ ⟨zero_lt_one, one_lt_two⟩) hdiv herr_sum hstep
  have hw_strong : Tendsto (fun k ↦ (drSeq P A c b k).w) atTop (𝓝 wStar) :=
    tendsto_of_tendsto_toWeakSpace_euclidean hw_weak
  let uStar := MonotoneOperator.resolvent Bop 1 wStar
  have huStar_eq_inv : uStar = invIdAddKktLinOp P A (wStar - kktVec c b) :=
    resolvent_kktAffineOp_eq_invIdAdd hP A c b wStar
  have hinv_cont : Continuous (invIdAddKktLinOp P A) :=
    (invIdAddKktLinOp P A).continuous
  have huT_succ : Tendsto (fun k ↦ (drSeq P A c b (k + 1)).uTilde) atTop (𝓝 uStar) := by
    have heq : (fun k ↦ (drSeq P A c b (k + 1)).uTilde) =
        (fun k ↦ invIdAddKktLinOp P A ((drSeq P A c b k).w - kktVec c b)) := by
      ext k; rw [drSeq_succ]; rfl
    rw [heq, huStar_eq_inv]
    exact hinv_cont.tendsto _ |>.comp (hw_strong.sub tendsto_const_nhds)
  have huStar_proj : projKktCone (2 • uStar - wStar) = uStar := by
    rw [huStar_eq_inv]
    exact drStep_fixedPoint_norm_proj_eq hP A c b hwStar_fix
  have hu_succ : Tendsto (fun k ↦ (drSeq P A c b (k + 1)).u) atTop (𝓝 uStar) := by
    have heq : (fun k ↦ (drSeq P A c b (k + 1)).u) =
        (fun k ↦ projKktCone (2 • (drSeq P A c b (k + 1)).uTilde - (drSeq P A c b k).w)) := by
      ext k; rw [drSeq_succ]; rfl
    rw [heq, ← huStar_proj]
    exact (continuous_projKktCone n m).tendsto _ |>.comp
      ((tendsto_const_nhds.smul huT_succ).sub hw_strong)
  have hu_tendsto : Tendsto (fun k ↦ (drSeq P A c b k).u) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hu_succ
  have huStar_inc := kktInclusion_of_mem_zeroSet_opAdd P A c b huStar_zer
  have hkkt : IsConicQPKKT P c A b (kktPrimal uStar)
      (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) :=
    (mem_kktInclusion_iff_isConicQPKKT P c A b uStar).mp huStar_inc
  let primalLin : EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := kktPrimal, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let dualLin : EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := kktDual, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨uStar, huStar_inc, hkkt, conicQPPrimalOpt_of_kkt hP A c b hkkt, hu_tendsto,
    primalLin.continuous_of_finiteDimensional.tendsto uStar |>.comp hu_tendsto,
    dualLin.continuous_of_finiteDimensional.tendsto uStar |>.comp hu_tendsto⟩

end ClassicalDRConvergence

/-! ### Conditional Proposition 1 & Algorithm 3 Recovery
  (`prop:convergence`, `main.tex:320-324, 365-366, 983-1022`) -/

section ConditionalProposition1

/-- Conditional convergence of Algorithm 2 (`alg:replaced`) from an arbitrary initial state `st₀`
under the Wolfe line-search conditions (`eq:line_search1`, `eq:line_search2`) and summable shadow
increments $\sum_{k \in \mathbb{N}} \|w^{k+1} - w^k\| < +\infty$ (`main.tex:983-1022`).
As shown in `Counterexamples.lean`, this summability hypothesis cannot be deduced unconditionally
from the Wolfe conditions alone. -/
theorem drgdSeqFrom_convergence_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k) (st₀ : DRGDState n m)
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀)
    (hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeqFrom P A c b η st₀ k).w (drgdSeqFrom P A c b η st₀ k).uTilde c₁ c₂ (η k))
    (hw_sum : Summable (fun k ↦
      ‖(drgdSeqFrom P A c b η st₀ (k + 1)).w - (drgdSeqFrom P A c b η st₀ k).w‖)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar ∧
      IsConicQPKKT P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) ∧
      IsConicQPPrimalOpt P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ (drgdSeqFrom P A c b η st₀ k).u) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ kktPrimal (drgdSeqFrom P A c b η st₀ k).u)
        atTop (𝓝 (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ kktDual (drgdSeqFrom P A c b η st₀ k).u)
        atTop (𝓝 (kktDual uStar)) := by
  let rho := Real.sqrt (1 - 2 * c₁ * (1 - c₂) / idAddKktLinOpNormBound P A ^ 2)
  have hwolfe0 := wolfe_leastSquares_residual_contraction hP A c b
    (drgdSeqFrom P A c b η st₀ 0).w (drgdSeqFrom P A c b η st₀ 0).uTilde
    hc₁ hc₁₂ hc₂ (hη 0) (hwolfe 0)
  have hrho0 : 0 ≤ rho := hwolfe0.1
  have hrho1 : rho < 1 := hwolfe0.2.1
  have hcontract : ∀ k,
      ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
          ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b)‖ ≤
        rho * ‖idAddKktLinOp P A (drgdSeqFrom P A c b η st₀ k).uTilde -
          ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b)‖ := by
    intro k
    have hc := (wolfe_leastSquares_residual_contraction hP A c b
      (drgdSeqFrom P A c b η st₀ k).w (drgdSeqFrom P A c b η st₀ k).uTilde
      hc₁ hc₁₂ hc₂ (hη k) (hwolfe k)).2.2
    simpa [drgdSeqFrom_succ, drgdStep_uTilde] using hc
  have herr_norm : Summable (fun k ↦ ‖drgdResolventErrorFrom P A c b η st₀ k‖) :=
    summable_resolvent_errorFrom_of_summable_diff hP A c b st₀ hrho0 hrho1 hcontract hw_sum
  let Aop := VariationalAnalysis.convexNormalCone (kktCone n m)
  let Bop := MonotoneOperator.shiftValOp
    (MonotoneOperator.ofFun (fun u ↦ kktLinOp P A u)) (kktVec c b)
  obtain ⟨hA, hB⟩ := kktOp_maximalMonotone hP A (kktVec c b)
  have hzer := zeroSet_opAdd_kkt_nonempty P A c b hsol
  have hdiv : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ) * (2 - 1)) := by
    norm_num
    rw [summable_const_iff]
    exact one_ne_zero
  have herr_sum : Summable (fun k ↦
      (1 : ℝ) * (‖(0 : EuclideanSpace ℝ (Fin n ⊕ Fin m))‖ +
        ‖drgdResolventErrorFrom P A c b η st₀ k‖)) := by
    simpa only [norm_zero, zero_add, one_mul] using herr_norm
  have hstep : ∀ k, (drgdSeqFrom P A c b η st₀ (k + 1)).w =
      (drgdSeqFrom P A c b η st₀ k).w + (1 : ℝ) •
        (MonotoneOperator.resolvent Aop 1
          ((2 : ℝ) • (MonotoneOperator.resolvent Bop 1 (drgdSeqFrom P A c b η st₀ k).w +
            drgdResolventErrorFrom P A c b η st₀ k) -
            (drgdSeqFrom P A c b η st₀ k).w) + 0 -
          (MonotoneOperator.resolvent Bop 1 (drgdSeqFrom P A c b η st₀ k).w +
            drgdResolventErrorFrom P A c b η st₀ k)) :=
    fun k ↦ drgdSeqFrom_w_succ_eq_inexactDR hP A c b η st₀ k
  obtain ⟨wStar, ⟨hwStar_fix, huStar_zer, hw_weak⟩, _⟩ :=
    corollary1_combettes_inexactDR (x := fun k ↦ (drgdSeqFrom P A c b η st₀ k).w)
      hA hB hzer zero_lt_one (fun _ ↦ ⟨zero_lt_one, one_lt_two⟩) hdiv herr_sum hstep
  have hw_strong : Tendsto (fun k ↦ (drgdSeqFrom P A c b η st₀ k).w) atTop (𝓝 wStar) :=
    tendsto_of_tendsto_toWeakSpace_euclidean hw_weak
  let uStar := MonotoneOperator.resolvent Bop 1 wStar
  have huStar_eq_inv : uStar = invIdAddKktLinOp P A (wStar - kktVec c b) :=
    resolvent_kktAffineOp_eq_invIdAdd hP A c b wStar
  have herr_zero : Tendsto (fun k ↦ drgdResolventErrorFrom P A c b η st₀ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr herr_norm.tendsto_atTop_zero
  have huT_succ : Tendsto (fun k ↦ (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde)
      atTop (𝓝 uStar) := by
    have heq : (fun k ↦ (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde) =
        (fun k ↦ invIdAddKktLinOp P A ((drgdSeqFrom P A c b η st₀ k).w - kktVec c b) +
          drgdResolventErrorFrom P A c b η st₀ k) := by
      ext k; simp [drgdResolventErrorFrom_apply]
    rw [heq, huStar_eq_inv, ← add_zero (invIdAddKktLinOp P A (wStar - kktVec c b))]
    exact ((invIdAddKktLinOp P A).continuous.tendsto _ |>.comp
      (hw_strong.sub tendsto_const_nhds)).add herr_zero
  have huStar_proj : projKktCone (2 • uStar - wStar) = uStar := by
    rw [huStar_eq_inv]
    exact drStep_fixedPoint_norm_proj_eq hP A c b hwStar_fix
  have hu_succ : Tendsto (fun k ↦ (drgdSeqFrom P A c b η st₀ (k + 1)).u) atTop (𝓝 uStar) := by
    have heq : (fun k ↦ (drgdSeqFrom P A c b η st₀ (k + 1)).u) =
        (fun k ↦ projKktCone (2 • (drgdSeqFrom P A c b η st₀ (k + 1)).uTilde -
          (drgdSeqFrom P A c b η st₀ k).w)) := by
      ext k; simp [drgdSeqFrom_succ, drgdStep_u, drgdStep_uTilde]
    rw [heq, ← huStar_proj]
    exact (continuous_projKktCone n m).tendsto _ |>.comp
      ((tendsto_const_nhds.smul huT_succ).sub hw_strong)
  have hu_tendsto : Tendsto (fun k ↦ (drgdSeqFrom P A c b η st₀ k).u) atTop (𝓝 uStar) :=
    (tendsto_add_atTop_iff_nat 1).mp hu_succ
  have huStar_inc := kktInclusion_of_mem_zeroSet_opAdd P A c b huStar_zer
  have hkkt : IsConicQPKKT P c A b (kktPrimal uStar)
      (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) :=
    (mem_kktInclusion_iff_isConicQPKKT P c A b uStar).mp huStar_inc
  let primalLin : EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := kktPrimal, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let dualLin : EuclideanSpace ℝ (Fin n ⊕ Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := kktDual, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨uStar, huStar_inc, hkkt, conicQPPrimalOpt_of_kkt hP A c b hkkt, hu_tendsto,
    primalLin.continuous_of_finiteDimensional.tendsto uStar |>.comp hu_tendsto,
    dualLin.continuous_of_finiteDimensional.tendsto uStar |>.comp hu_tendsto⟩

/-- **Conditional Proposition 1** (`prop:convergence`, `main.tex:320-324, 983-1022`):
for Algorithm 2 (`alg:replaced`, initialized at $w^0 = \tilde{u}^0 = 0$) under the Wolfe
conditions (`eq:line_search1`, `eq:line_search2`), if a KKT/inclusion solution exists and
$\sum_{k \in \mathbb{N}} \|w^{k+1} - w^k\| < +\infty$, then $\{u^k\}$, $\{x^k\}$, and $\{y^k\}$
converge to a KKT and primal optimal solution $u^* = (x^*, y^*)$ of (`eq:inclusion`) and
(`eq:qcp`). -/
theorem proposition1_convergence_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀)
    (hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k))
    (hw_sum : Summable (fun k ↦
      ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar ∧
      IsConicQPKKT P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) ∧
      IsConicQPPrimalOpt P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ (drgdSeq P A c b η k).u) atTop (𝓝 uStar) ∧
      Tendsto (fun k ↦ kktPrimal (drgdSeq P A c b η k).u) atTop (𝓝 (kktPrimal uStar)) ∧
      Tendsto (fun k ↦ kktDual (drgdSeq P A c b η k).u) atTop (𝓝 (kktDual uStar)) :=
  drgdSeqFrom_convergence_of_summable_diff hP A c b hc₁ hc₁₂ hc₂ hη (drgdInitState n m)
    hsol hwolfe hw_sum

/-- Conditional solution recovery for the emulated $L$-layer Algorithm 3 (`alg:network`,
`main.tex:335, 365-366`) initialized at `drgdNetInit c b 1` under Wolfe line search and
summable shadow increments. -/
theorem drgdNet_convergence_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀)
    (hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeqFrom P A c b η (drgdNetInitState c b) k).w
      (drgdSeqFrom P A c b η (drgdNetInitState c b) k).uTilde c₁ c₂ (η k))
    (hw_sum : Summable (fun k ↦
      ‖(drgdSeqFrom P A c b η (drgdNetInitState c b) (k + 1)).w -
        (drgdSeqFrom P A c b η (drgdNetInitState c b) k).w‖)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar ∧
      IsConicQPKKT P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) ∧
      IsConicQPPrimalOpt P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) ∧
      Tendsto (fun L ↦ colMatrixToVec
          ((drgdNetEmulateRun P A c b η L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        atTop (𝓝 uStar) ∧
      Tendsto (fun L ↦ colMatrixToVec (drgdNetForward P A c b (drgdNetEmulationArch n m L η)))
        atTop (𝓝 uStar) := by
  obtain ⟨uStar, hinc, hkkt, hopt, hu, _, _⟩ :=
    drgdSeqFrom_convergence_of_summable_diff hP A c b hc₁ hc₁₂ hc₂ hη (drgdNetInitState c b)
      hsol hwolfe hw_sum
  have hemu : (fun L ↦ colMatrixToVec
      ((drgdNetEmulateRun P A c b η L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      fun L ↦ (drgdSeqFrom P A c b η (drgdNetInitState c b) L).u := by
    ext L idx; exact congrArg (fun v ↦ v idx) (drgdNet_emulates_drgdSeq P A c b η L)
  have hfwd : (fun L ↦ colMatrixToVec (drgdNetForward P A c b (drgdNetEmulationArch n m L η))) =
      fun L ↦ (drgdSeqFrom P A c b η (drgdNetInitState c b) L).u := by
    ext L idx
    rw [drgdNetForward_emulationArch_eq]
    exact congrArg (fun v ↦ v idx) (drgdNet_emulates_drgdSeq P A c b η L)
  exact ⟨uStar, hinc, hkkt, hopt, by simpa only [hemu] using hu, by simpa only [hfwd] using hu⟩

/-- Conditional solution recovery for zero-initialized $L$-layer DR-GD Net emulation
(`alg:network`, `main.tex:283, 365-366`) under Wolfe line search and summable shadow
increments. -/
theorem drgdNet_zeroInit_convergence_of_summable_diff {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (A : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    {η : ℕ → ℝ} (hη : ∀ k, 0 < η k)
    (hsol : ∃ u₀ : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A u₀ + kktVec c b) ∈ Optimization.normalCone (kktCone n m) u₀)
    (hwolfe : ∀ k, SatisfiesWolfeConditions P A c b
      (drgdSeq P A c b η k).w (drgdSeq P A c b η k).uTilde c₁ c₂ (η k))
    (hw_sum : Summable (fun k ↦
      ‖(drgdSeq P A c b η (k + 1)).w - (drgdSeq P A c b η k).w‖)) :
    ∃ uStar : EuclideanSpace ℝ (Fin n ⊕ Fin m),
      -(kktLinOp P A uStar + kktVec c b) ∈ Optimization.normalCone (kktCone n m) uStar ∧
      IsConicQPKKT P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) (kktDual uStar) ∧
      IsConicQPPrimalOpt P c A b (kktPrimal uStar)
        (b - Matrix.toEuclideanLin A (kktPrimal uStar)) ∧
      Tendsto (fun L ↦ colMatrixToVec
          ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        atTop (𝓝 uStar) := by
  obtain ⟨uStar, hinc, hkkt, hopt, hu, _, _⟩ :=
    proposition1_convergence_of_summable_diff hP A c b hc₁ hc₁₂ hc₂ hη hsol hwolfe hw_sum
  have hemu : (fun L ↦ colMatrixToVec
      ((drgdNetEmulateRunFrom P A c b η ⟨0, 0, 0⟩ L).u * (1 : Matrix (Fin 1) (Fin 1) ℝ))) =
      fun L ↦ (drgdSeq P A c b η L).u := by
    ext L idx; exact congrArg (fun v ↦ v idx) (drgdNet_zeroInit_emulates_drgdSeq P A c b η L)
  exact ⟨uStar, hinc, hkkt, hopt, by simpa only [hemu] using hu⟩

end ConditionalProposition1

end Papers.arxiv_2508_11869

end
