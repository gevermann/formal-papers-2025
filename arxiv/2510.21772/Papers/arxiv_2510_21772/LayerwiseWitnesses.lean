module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwoo Baek, "Chebyshev Moment
   Regularization (CMR): Condition-Number Control with Moment Shaping", arXiv:2510.21772 (v1),
   https://arxiv.org/abs/2510.21772. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Papers.arxiv_2510_21772.ChainAdjoints
public import Papers.arxiv_2510_21772.LayerwiseJacobian
public import Papers.arxiv_2510_21772.Method
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 4 Non-Vacuity Witness and Layerwise Clarification Counterexamples

This module isolates the Section 4 (`NeuralNetwork.ANNChain` layerwise conditioning and
backpropagation) non-vacuity witness and the Notes 1, 2, and 4 source clarification
counterexamples for `Papers.arxiv_2510_21772`:

1. **Non-vacuity witness (Section 4)**:
   - `annChain_layerwise_backprop_witness`: joint witness for Section 4 (`ANNChain.HasPosDims`,
     Proposition 5 `pinvL2CondNumber_annChainJacobian_hiddenAct_le` for
     `Matrix.pinvL2CondNumber`, exact `hasFDerivAt_annChain_realize`,
     `hasFDerivAt_preActTailLossFrom`, and Corollary 6 `norm_preActAdjointAt_hiddenAct_le`) on a
     heterogeneous 2-layer `ANNChain 2 4` ($\mathbb{R}^2 \to \mathbb{R}^3 \to \mathbb{R}^4$) with
     `Real.tanh` hidden activation and `sqErrorLoss`.
2. **Source clarification counterexamples** (`Papers/arxiv_2510_21772/README.md`,
   `## Formalization Notes`, Notes 1, 2, 4):
   - Note 1 (`counterexample_prop_layerwise_printed_le_fin_two`): printed $\le$ direction for
     $\sigma_{\min}(J(x))$ in Proposition 5 (`\label{prop:layerwise}`, `main.tex` line 181).
   - Note 2 (`counterexample_prop_layerwise_opNorm_lower_bound_fin_two`): spectral-norm
     lower bound $\mu_\ell \le \|D_\ell\|_2$ vs. coordinatewise lower bound $\mu_\ell \le |d_i|$
     (`main.tex` lines 172 and 202–213).
   - Note 4 (`counterexample_layerwise_order_fin_two`,
     `counterexample_cor_grad_preact_missing_D_ell_fin_two`): factor ordering $D_\ell W_\ell \ne
     W_\ell D_\ell$ (`main.tex` lines 155 vs. 159) and the missing $D_\ell$ factor in Corollary 6
     when interpreted as a preactivation gradient bound (`main.tex` lines 244–274).
-/

public section

namespace Papers.arxiv_2510_21772

open Matrix NeuralNetwork
open scoped Matrix

/-! ### Private Diagonal-Matrix and Heterogeneous-Fin Helpers -/

private theorem spectralNorm_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    (Matrix.diagonal ![a, b]).spectralNorm = a := by
  refine spectralNorm_diagonal_eq_of_mem ha (fun i ↦ ?_) ⟨0, by simp [abs_of_nonneg ha]⟩
  fin_cases i <;> simp [abs_of_nonneg, ha, hb, hba]

private theorem minSingularValue_diagonal_fin_two (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) : (Matrix.diagonal ![a, b]).minSingularValue = b := by
  refine minSingularValue_diagonal_eq_of_mem hb (fun i ↦ ?_) ⟨1, by simp [abs_of_nonneg hb]⟩
  fin_cases i <;> simp [abs_of_nonneg, ha, hb, hba]

private theorem spectralNorm_eq_one_of_heq_one {m₀ n₀ : ℕ} (hm : m₀ = 2) (hn : n₀ = 2)
    (A : Matrix (Fin m₀) (Fin n₀) ℝ) (hA : HEq A (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    A.spectralNorm = 1 := by
  subst hm; subst hn; rw [eq_of_heq hA, Matrix.spectralNorm_one]

private theorem castVec_heq {m n : ℕ} (h : m = n) (v : Fin n → ℝ) :
    HEq (castVec h v) v := by subst h; rfl

private theorem mulVec_heq {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ}
    {u : Fin n₁ → ℝ} {v : Fin n₂ → ℝ} (hA : HEq A B) (hu : HEq u v) :
    HEq (A *ᵥ u) (B *ᵥ v) := by subst hm; subst hn; subst hA; subst hu; rfl

private theorem transpose_heq {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {A : Matrix (Fin m₁) (Fin n₁) ℝ} {B : Matrix (Fin m₂) (Fin n₂) ℝ} (hA : HEq A B) :
    HEq Aᵀ Bᵀ := by subst hm; subst hn; subst hA; rfl

private theorem diag_one_mul_heq_one {m₀ n₀ : ℕ} (hm : m₀ = 2) (hn : n₀ = 2)
    (d : Fin m₀ → ℝ) (hd : ∀ i, d i = 1) (W : Matrix (Fin m₀) (Fin n₀) ℝ)
    (hW : HEq W (1 : Matrix (Fin 2) (Fin 2) ℝ)) :
    HEq (Matrix.diagonal d * W) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  subst hm; subst hn; rw [funext hd, eq_of_heq hW]; simp

private theorem mul_diag_one_heq_one {m₀ n₀ : ℕ} (hm : m₀ = 2) (hn : n₀ = 2)
    (W : Matrix (Fin m₀) (Fin n₀) ℝ) (hW : HEq W (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (d : Fin n₀ → ℝ) (hd : ∀ i, d i = 1) :
    HEq (W * Matrix.diagonal d) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  subst hm; subst hn; rw [funext hd, eq_of_heq hW]; simp

private theorem mulVec_diagonal_heq {m₀ : ℕ} (hm : m₀ = 2) (d : Fin m₀ → ℝ)
    (hd : ∀ i, d i = 2) (v : Fin m₀ → ℝ) (hv : HEq v (![1, 0] : Fin 2 → ℝ)) :
    HEq (Matrix.diagonal d *ᵥ v) (![2, 0] : Fin 2 → ℝ) := by
  subst hm; obtain rfl := eq_of_heq hv
  exact heq_of_eq (by ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal, hd])

private theorem norm_toLp_fin_two_eq {m₀ : ℕ} (hm : m₀ = 2) (v : Fin m₀ → ℝ)
    (a b : ℝ) (hv : HEq v (![a, b] : Fin 2 → ℝ)) :
    ‖WithLp.toLp 2 v‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  subst hm; obtain rfl := eq_of_heq hv; rw [PiLp.norm_eq_of_L2]; simp [Fin.sum_univ_two]

/-! ### Section 4 Non-Vacuity Witness -/

/-- **Non-Vacuity Witness (Section 4: Proposition 5 & Corollary 6)**: on a heterogeneous 2-layer
network `ANNChain 2 4` ($\mathbb{R}^2 \to \mathbb{R}^3 \to \mathbb{R}^4$) with full-column-rank
rectangular weight matrices, `Real.tanh` hidden activation, nonzero input `![1, 0]`, and
`sqErrorLoss`, `HasPosDims`, the multiplicative `Matrix.pinvL2CondNumber` bound of Proposition 5
(`pinvL2CondNumber_annChainJacobian_hiddenAct_le`), exact forward Fréchet differentiability,
exact preactivation loss differentiability, and the Corollary 6 backpropagated preactivation
gradient bound all hold jointly. -/
theorem annChain_layerwise_backprop_witness :
    let W0 : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1], ![0, 0]]
    let W1 : Matrix (Fin 4) (Fin 3) ℝ :=
      Matrix.of ![![3, 0, 0], ![0, 2, 0], ![0, 0, 1], ![0, 0, 0]]
    let c : ANNChain 2 4 :=
      ANNChain.cons (AffineLayer.mk W0 0) (ANNChain.single (AffineLayer.mk W1 0))
    let x : Fin 2 → ℝ := ![1, 0]
    let gL : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun a ↦ a - ![1, 0, 0, 0]
    c.HasPosDims ∧
      (∀ ℓ : Fin c.length, 0 < (c.layerAt ℓ.1).weight.minSingularValue) ∧
      (annChainJacobian c (hiddenAct c Real.tanh) x).pinvL2CondNumber ≤
        (∏ ℓ : Fin c.length, (c.layerAt ℓ.1).weight.pinvL2CondNumber) *
          ∏ ℓ : Fin c.length with ℓ.1 < c.length - 1, (1 / (1 / 81 : ℝ)) ∧
      HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 (c.realize Real.tanh u.ofLp))
        (LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin (annChainJacobian c (hiddenAct c Real.tanh) x)))
        (WithLp.toLp 2 x) ∧
      HasFDerivAt (preActTailLossFrom c (hiddenAct c Real.tanh) (sqErrorLoss ![1, 0, 0, 0]) 0)
        (dotCLM (preActAdjointAt c (hiddenAct c Real.tanh) gL x 0))
        (preActAt c (hiddenAct c Real.tanh) x 0) ∧
      ‖WithLp.toLp 2 (preActAdjointAt c (hiddenAct c Real.tanh) gL x 0)‖ ≤
        (∏ i ∈ Finset.Ico 0 (c.length - 1),
          1 * (c.layerAt (i + 1)).weight.minSingularValue *
            (c.layerAt (i + 1)).weight.pinvL2CondNumber) *
          ‖WithLp.toLp 2 (gL (c.realize Real.tanh x))‖ := by
  intro W0 W1 c x gL
  have hpos : c.HasPosDims := by rw [ANNChain.hasPosDims_cons, ANNChain.hasPosDims_single]; decide
  have hlen : c.length = 2 := by simp [c, ANNChain.length_cons, ANNChain.length_single]
  have hW0_ge : 1 ≤ W0.minSingularValue := by
    rw [le_minSingularValue_iff]; intro u
    rw [← sq_le_sq₀ (mul_nonneg zero_le_one (norm_nonneg u)) (norm_nonneg _), mul_pow, one_pow,
      one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.sum_univ_three,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, W0,
      Matrix.of_apply]
    norm_num; nlinarith [sq_nonneg (u.ofLp 0)]
  have hW1_ge : 1 ≤ W1.minSingularValue := by
    rw [le_minSingularValue_iff]; intro u
    rw [← sq_le_sq₀ (mul_nonneg zero_le_one (norm_nonneg u)) (norm_nonneg _), mul_pow, one_pow,
      one_mul, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, Fin.sum_univ_four,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, W1,
      Matrix.of_apply]
    norm_num; nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  have hW_pos : ∀ ℓ : Fin c.length, 0 < (c.layerAt ℓ.1).weight.minSingularValue := by
    intro ℓ
    rcases (by omega : ℓ.1 = 0 ∨ ℓ.1 = 1) with h0 | h1
    · rw [h0]; exact zero_lt_one.trans_le hW0_ge
    · rw [h1]; exact zero_lt_one.trans_le hW1_ge
  have hW_pos_tail : ∀ i < c.length - 1, 0 < (c.layerAt (i + 1)).weight.minSingularValue := by
    intro i hi; have hi0 : i = 0 := (by omega)
    subst hi0; exact zero_lt_one.trans_le hW1_ge
  have hdim1 : c.dimAt (0 + 1) = 3 := by
    simp only [c, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
  have hpre0_bounds : ∀ i : Fin (c.dimAt (0 + 1)),
      0 ≤ preActAt c (hiddenAct c Real.tanh) x 0 i ∧
        preActAt c (hiddenAct c Real.tanh) x 0 i ≤ 2 := by
    have haux : ∀ (m : ℕ) (hm : m = 3) (v : Fin m → ℝ),
        HEq v (({ weight := W0, bias := 0 } : AffineLayer 2 3).eval x) →
        ∀ i : Fin m, 0 ≤ v i ∧ v i ≤ 2 := by
      intro m hm v hv i; subst hm; obtain rfl := eq_of_heq hv
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W0, x]
    refine haux (c.dimAt (0 + 1)) hdim1 _ ?_
    rw [preActAt_def, postActAt_zero]; simp only [c, ANNChain.layerAt_cons_zero]; exact HEq.rfl
  have hderiv_bounds : ∀ i : Fin (c.dimAt (0 + 1)),
      (1 / 81 : ℝ) ≤ |deriv Real.tanh (preActAt c (hiddenAct c Real.tanh) x 0 i)| ∧
        |deriv Real.tanh (preActAt c (hiddenAct c Real.tanh) x 0 i)| ≤ 1 := by
    intro i; set z := preActAt c (hiddenAct c Real.tanh) x 0 i
    have hz2 : z ≤ 2 := (hpre0_bounds i).2
    have hcosh_ge : 1 ≤ Real.cosh z := Real.one_le_cosh z
    have hcosh_le : Real.cosh z ≤ 9 := by
      rw [Real.cosh_eq]
      have hhalf_inv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
        rw [← Real.exp_neg]
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hhalf : Real.exp (1 / 2) ≤ 2 := by
        have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf_inv
        simpa using h
      have hexp2 : Real.exp (2 : ℝ) ≤ 16 := by
        rw [show (2 : ℝ) = ((4 : ℕ) : ℝ) * (1 / 2) by norm_num, Real.exp_nat_mul]
        exact (pow_le_pow_left₀ (Real.exp_pos _).le hhalf 4).trans_eq (by norm_num)
      have hexp_pos : Real.exp z ≤ 16 := (Real.exp_le_exp.mpr hz2).trans hexp2
      have hexp_neg : Real.exp (-z) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [(hpre0_bounds i).1])
      linarith
    have hd_pos : 0 < 1 / Real.cosh z ^ 2 := by positivity
    rw [Real.deriv_tanh, abs_of_pos hd_pos]
    exact ⟨one_div_le_one_div_of_le (by positivity) (by nlinarith),
      (div_le_one (by positivity)).mpr (by nlinarith)⟩
  have hlow : ∀ ℓ : Fin c.length, ℓ.1 < c.length - 1 → ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      (1 / 81 : ℝ) ≤ |deriv Real.tanh (preActAt c (hiddenAct c Real.tanh) x ℓ.1 i)| := by
    rintro ⟨val, isLt⟩ hℓ i; dsimp at hℓ; have hv : val = 0 := (by omega)
    subst hv; exact (hderiv_bounds i).1
  have hhigh : ∀ ℓ : Fin c.length, ℓ.1 < c.length - 1 → ∀ i : Fin (c.dimAt (ℓ.1 + 1)),
      |deriv Real.tanh (preActAt c (hiddenAct c Real.tanh) x ℓ.1 i)| ≤ 1 := by
    rintro ⟨val, isLt⟩ hℓ i; dsimp at hℓ; have hv : val = 0 := (by omega)
    subst hv; exact (hderiv_bounds i).2
  have hcond := pinvL2CondNumber_annChainJacobian_hiddenAct_le c hpos Real.tanh x
    (fun _ ↦ 1 / 81) (fun _ ↦ 1) (fun _ _ ↦ by norm_num) hW_pos hlow hhigh
  have hfderiv := hasFDerivAt_annChain_realize c Real.tanh (WithLp.toLp 2 x)
    (fun _ _ _ ↦ (Real.hasDerivAt_tanh _).differentiableAt)
  have hdiff_all : ∀ k < c.length, ∀ i : Fin (c.dimAt (k + 1)),
      DifferentiableAt ℝ (hiddenAct c Real.tanh k)
        (preActAt c (hiddenAct c Real.tanh) x k i) := by
    intro k hk i
    by_cases hk_lt : k < c.length - 1
    · rw [hiddenAct_of_lt c Real.tanh hk_lt]; exact (Real.hasDerivAt_tanh _).differentiableAt
    · obtain rfl : k = c.length - 1 := by omega
      rw [hiddenAct_last]; exact differentiableAt_id
  have hpre_deriv := hasFDerivAt_preActTailLossFrom c (hiddenAct c Real.tanh)
    (sqErrorLoss ![1, 0, 0, 0]) gL x
    (hasFDerivAt_sqErrorLoss ![1, 0, 0, 0] (realizeLayerwise c (hiddenAct c Real.tanh) x))
    hdiff_all (by omega : 0 < c.length)
  have hcor := norm_preActAdjointAt_hiddenAct_le c hpos Real.tanh gL x (fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one)
    (fun i _ j ↦ by have hi0 : i = 0 := (by omega); subst hi0; exact (hderiv_bounds j).2)
    hW_pos_tail (Nat.zero_le _)
  exact ⟨hpos, hW_pos, hcond, hfderiv, hpre_deriv, hcor⟩

/-! ### Source Clarification Counterexamples (Notes 1, 2, 4) -/

/-- **Note 1 (`main.tex` line 181, `Papers/arxiv_2510_21772/README.md`)**: refutes the printed
$\le$ direction in Proposition 5 ($\sigma_{\min}(J(x)) \le \prod_{\ell=1}^L \mu_\ell
\sigma_{\min}(W_\ell)$). On $W = \mathrm{diag}(3, 2)$ and $D = \mathrm{diag}(2, 2)$ with
$\mu = 1, L = 2$, all standing hypotheses hold yet $\mu \sigma_{\min}(W) = 2 < 4 =
\sigma_{\min}(W D)$. -/
theorem counterexample_prop_layerwise_printed_le_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 2]
    let d : Fin 2 → ℝ := ![2, 2]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
    let μ : ℝ := 1
    let L : ℝ := 2
    0 < μ ∧ μ ≤ L ∧ 0 < W.minSingularValue ∧
      (∀ i, μ ≤ |d i| ∧ |d i| ≤ L) ∧
      μ ≤ D.minSingularValue ∧ D.spectralNorm ≤ L ∧
      μ * W.minSingularValue < (layerJacobian W d).minSingularValue := by
  intro W d D μ L
  have hW : W.minSingularValue = 2 :=
    minSingularValue_diagonal_fin_two 3 2 (by norm_num) (by norm_num) (by norm_num)
  have hD_min : D.minSingularValue = 2 :=
    minSingularValue_diagonal_fin_two 2 2 (by norm_num) (by norm_num) (by norm_num)
  have hD_max : D.spectralNorm = 2 :=
    spectralNorm_diagonal_fin_two 2 2 (by norm_num) (by norm_num) (by norm_num)
  have hWD : layerJacobian W d = Matrix.diagonal ![6, 4] := by
    rw [layerJacobian_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> norm_num [d]
  have hWD_min : (layerJacobian W d).minSingularValue = 4 := by
    rw [hWD]
    exact minSingularValue_diagonal_fin_two 6 4 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by rw [hW]; norm_num, fun i ↦ ?_,
    by rw [hD_min]; norm_num, by rw [hD_max], by rw [hW, hWD_min]; norm_num⟩
  fin_cases i <;> norm_num [d]

/-- **Note 2 (`main.tex` lines 172 and 202–213, `Papers/arxiv_2510_21772/README.md`)**: shows that
the printed spectral-norm lower bound $\mu_\ell \le \|D_\ell(x)\|_2 \le L_\ell$ is insufficient to
imply $\sigma_{\min}(W_\ell D_\ell(x)) \ge \mu_\ell \sigma_{\min}(W_\ell)$, which instead requires
the coordinatewise lower bound $\mu_\ell \le |\phi_\ell'(h_\ell^{(i)}(x))|$ (i.e.
$\mu_\ell \le \sigma_{\min}(D_\ell(x))$). Here $W = I_2$, $D = \mathrm{diag}(2, 0)$, $\mu = 1$,
$L = 2$ give $\mu \le \|D\|_2 = 2 \le L$ yet $\sigma_{\min}(W D) = 0 < 1 = \mu \sigma_{\min}(W)$. -/
theorem counterexample_prop_layerwise_opNorm_lower_bound_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let d : Fin 2 → ℝ := ![2, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
    let μ : ℝ := 1
    let L : ℝ := 2
    0 < μ ∧ μ ≤ L ∧ 0 < W.minSingularValue ∧
      μ ≤ D.spectralNorm ∧ D.spectralNorm ≤ L ∧
      (layerJacobian W d).minSingularValue < μ * W.minSingularValue := by
  intro W d D μ L
  have hW : W.minSingularValue = 1 := minSingularValue_one (n := Fin 2)
  have hD : D.spectralNorm = 2 :=
    spectralNorm_diagonal_fin_two 2 0 (by norm_num) (by norm_num) (by norm_num)
  have hWD : layerJacobian W d = D := by
    rw [layerJacobian_def, one_mul]
  have hWD_min : (layerJacobian W d).minSingularValue = 0 := by
    rw [hWD]
    exact minSingularValue_diagonal_fin_two 2 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num, by rw [hW]; norm_num, by rw [hD]; norm_num,
    by rw [hD], by rw [hW, hWD_min]; norm_num⟩

/-- **Note 4a (`main.tex` lines 155 vs. 159, `Papers/arxiv_2510_21772/README.md`)**: matrix-product
order $D_\ell(x) W_\ell \ne W_\ell D_\ell(x)$ even on square $2 \times 2$ layers. -/
theorem counterexample_layerwise_order_fin_two :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let d : Fin 2 → ℝ := ![2, 1]
    layerJacobian W d ≠ Matrix.diagonal d * W := by
  intro W d heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [layerJacobian_def, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two, W, d,
    Matrix.of_apply] at h01
  norm_num at h01

/-- **Note 4b (`main.tex` lines 244–274, Corollary 6 preactivation factor pairing,
`Papers/arxiv_2510_21772/README.md`)**: on a 2-layer network `ANNChain 2 2` with
$W_1 = W_2 = I_2$, $\phi_0(z) = 2 z$, $\phi_1 = \mathrm{id}$, $x = (1, 0)^{\mathsf{T}}$, and
terminal gradient $g_L \equiv (1, 0)^{\mathsf{T}}$, bounding the layer-0 preactivation gradient
$\partial\mathcal{L}/\partial h_1$ solely by the layer-1 Jacobian norm $\|D_2 W_2\|_2$ or
$\|W_2 D_2\|_2$ (omitting $D_1$) fails because
$\|\partial\mathcal{L}/\partial h_1\|_2 = 2 > 1 = \|J_1\|_2 \|\partial\mathcal{L}/\partial h_2\|_2$.
In contrast, `norm_preActAdjointAt_le_prod_spectralNorm` pairs $W_2$ with $D_1$ (`2 * 1 = 2`). -/
theorem counterexample_cor_grad_preact_missing_D_ell_fin_two :
    let c : ANNChain 2 2 :=
      ANNChain.cons (AffineLayer.mk (1 : Matrix (Fin 2) (Fin 2) ℝ) 0)
        (ANNChain.single (AffineLayer.mk (1 : Matrix (Fin 2) (Fin 2) ℝ) 0))
    let σ : ℕ → ℝ → ℝ := fun k ↦ if k = 0 then (fun z : ℝ ↦ 2 * z) else id
    let x : Fin 2 → ℝ := ![1, 0]
    let gL : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
    ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 0)‖ = 2 ∧
      (annChainLayerJacobian c σ x ⟨1, Nat.lt_succ_self 1⟩).spectralNorm *
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 1)‖ = 1 ∧
      (layerJacobian (c.layerAt 1).weight
        (fun i ↦ deriv (σ 1) (preActAt c σ x 1 i))).spectralNorm *
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 1)‖ = 1 ∧
      (annChainLayerJacobian c σ x ⟨1, Nat.lt_succ_self 1⟩).spectralNorm *
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 1)‖ <
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 0)‖ ∧
      (layerJacobian (c.layerAt 1).weight
        (fun i ↦ deriv (σ 1) (preActAt c σ x 1 i))).spectralNorm *
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 1)‖ <
        ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 0)‖ := by
  intro c σ x gL
  have hlen : c.length = 2 := by simp [c, ANNChain.length_cons, ANNChain.length_single]
  have hpre1 : preActAdjointAt c σ gL x 1 = ![1, 0] := by
    rw [preActAdjointAt_def]
    have h1_deriv : ∀ i : Fin (c.dimAt (1 + 1)), deriv (σ 1) (preActAt c σ x 1 i) = 1 :=
      fun i ↦ by simp [σ, deriv_id]
    have hadj : adjointAt c σ gL x 2 = (![1, 0] : Fin 2 → ℝ) := by
      have hlen_eq : HEq (adjointAt c σ gL x 2) (adjointAt c σ gL x c.length) := by rw [hlen]
      exact eq_of_heq
        (hlen_eq.trans ((heq_of_eq (adjointAt_length c σ gL x)).trans (castVec_heq _ _)))
    ext i; rw [hadamard_apply, h1_deriv, mul_one, hadj]
  have hm : c.dimAt (1 + 1) = 2 := by
    simp only [c, ANNChain.dimAt_cons_succ, ANNChain.dimAt_single_one]
  have hn : c.dimAt 1 = 2 := by simp only [c, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
  have hlayer1 : HEq (c.layerAt 1).weight (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [c, ANNChain.layerAt_cons_succ, ANNChain.layerAt_single_zero]; exact HEq.rfl
  have hpre0 : preActAdjointAt c σ gL x 0 = ![2, 0] := by
    have h0_lt : 0 + 1 < c.length := by omega
    rw [preActAdjointAt_lt c σ gL x h0_lt, layerJacobian_def]
    have h0_deriv : ∀ j : Fin (c.dimAt (0 + 1)), deriv (σ 0) (preActAt c σ x 0 j) = 2 := by
      intro j; have hfn : σ 0 = fun z : ℝ ↦ 2 * id z := rfl
      rw [hfn, deriv_const_mul _ differentiableAt_id, deriv_id, mul_one]
    have hmv : HEq ((c.layerAt (0 + 1)).weightᵀ *ᵥ preActAdjointAt c σ gL x 1)
        (![1, 0] : Fin 2 → ℝ) := by
      have htr : HEq (c.layerAt (0 + 1)).weightᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simpa [Matrix.transpose_one] using transpose_heq hm hn hlayer1
      simpa [Matrix.one_mulVec] using mulVec_heq hn hm htr (heq_of_eq hpre1)
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mulVec_mulVec]
    exact eq_of_heq (mulVec_diagonal_heq hn _ h0_deriv _ hmv)
  have hnorm0 : ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 0)‖ = 2 := by
    rw [norm_toLp_fin_two_eq hn _ 2 0 (heq_of_eq hpre0)]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm1 : ‖WithLp.toLp 2 (preActAdjointAt c σ gL x 1)‖ = 1 := by
    rw [norm_toLp_fin_two_eq hm _ 1 0 (heq_of_eq hpre1)]; norm_num
  have hspecJ1 : (annChainLayerJacobian c σ x ⟨1, Nat.lt_succ_self 1⟩).spectralNorm = 1 := by
    refine spectralNorm_eq_one_of_heq_one hm hn _ ?_
    rw [annChainLayerJacobian_def, layerJacobianChain_def]
    exact diag_one_mul_heq_one hm hn _ (fun i ↦ by simp [σ, deriv_id]) _ hlayer1
  have hspecR1 : (layerJacobian (c.layerAt 1).weight
      (fun i ↦ deriv (σ 1) (preActAt c σ x 1 i))).spectralNorm = 1 := by
    refine spectralNorm_eq_one_of_heq_one hm hn _ ?_; rw [layerJacobian_def]
    exact mul_diag_one_heq_one hm hn _ hlayer1 _ (fun i ↦ by simp [σ, deriv_id])
  exact ⟨hnorm0, by rw [hspecJ1, hnorm1, one_mul], by rw [hspecR1, hnorm1, one_mul],
    by rw [hspecJ1, hnorm1, hnorm0]; norm_num, by rw [hspecR1, hnorm1, hnorm0]; norm_num⟩

end Papers.arxiv_2510_21772

end
