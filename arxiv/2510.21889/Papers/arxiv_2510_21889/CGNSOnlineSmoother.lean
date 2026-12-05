module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Andreou, Nan Chen, "Bridging
   Prediction and Attribution: Identifying Forward and Backward Causal Influence Ranges Using
   Assimilative Causal Inference", arXiv:2510.21889 (v1), https://arxiv.org/abs/2510.21889v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.Ring

/-!
# CGNS Auxiliary Matrices and Online Forward-in-Time Discrete Smoother

Formalization of Appendix G (`sec:Tool_CGNS`, Eqs. (31a)–(31b) `eq:CGNS`) and Appendix G.1
(`sec:Online_Smoother`, Theorem 3 `thm:onlinesmoother`, Eqs. (32a)–(32b) `eq:onlinerecursive`,
and Eq. (33) `eq:updatematrix`): Conditional Gaussian Nonlinear System (CGNS) noise-feedback
Gramians and auxiliary matrices, the discrete-time forward-in-observation-time online smoother
recursion with constructive existence and uniqueness, and its exact algebraic equivalence with the
backward-in-natural-time Rauch–Tung–Striebel smoother recursion on every observation horizon.

## Main declarations

* `Papers.arxiv_2510_21889.CGNSCoeffs`, `Papers.arxiv_2510_21889.cgnsGramXX`,
  `Papers.arxiv_2510_21889.cgnsGramXY`, `Papers.arxiv_2510_21889.cgnsGramYY`,
  `Papers.arxiv_2510_21889.cgnsGx`, `Papers.arxiv_2510_21889.cgnsGy`,
  `Papers.arxiv_2510_21889.cgnsH`, `Papers.arxiv_2510_21889.cgnsK`,
  `Papers.arxiv_2510_21889.cgnsE`, `Papers.arxiv_2510_21889.cgnsF`: CGNS auxiliary matrices.
* `Papers.arxiv_2510_21889.onlineUpdateMatrix`,
  `Papers.arxiv_2510_21889.onlineMeanResidual`, `Papers.arxiv_2510_21889.onlineCovResidual`,
  `Papers.arxiv_2510_21889.IsOnlineSmootherStats`,
  `Papers.arxiv_2510_21889.mkOnlineSmootherMean`,
  `Papers.arxiv_2510_21889.mkOnlineSmootherCov`,
  `Papers.arxiv_2510_21889.mkOnlineSmoother_isOnlineSmootherStats`,
  `Papers.arxiv_2510_21889.isOnlineSmootherStats_unique`: discrete online smoother recursion,
  constructive existence, and uniqueness.
* `Papers.arxiv_2510_21889.IsBackwardRTSSmootherStats`,
  `Papers.arxiv_2510_21889.isOnlineSmootherStats_iff_isBackwardRTSSmootherStats`: exact
  equivalence between the online forward-in-observation-time smoother difference equations and the
  backward-in-natural-time Rauch–Tung–Striebel smoother pass.

## Source correspondence

* `main.tex` (`arXiv:2510.21889v1`):
  - Appendix G, Eqs. (31a)–(31b).
  - Appendix G.1, Theorem 3,
    Eqs. (32a)–(32b), and Eq. (33).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_21889

/-! ### 1. CGNS Coefficients, Gramians, and Online Smoother Matrices (`sec:Tool_CGNS`) -/

section CGNSCoefficients

/-- Discrete-time coefficients of a Conditional Gaussian Nonlinear System (CGNS) evaluated at a
time node $t_j$, with $k$-dimensional observed state $\mathbf{x}$ and $l$-dimensional latent
state $\mathbf{y}$ driven by independent Wiener components of dimensions $w_1, w_2$. -/
@[ext]
structure CGNSCoeffs (k l w₁ w₂ : Type*) where
  /-- Linear feedback matrix $\mathbf{\Lambda}^{\mathbf{x}, j} \in \mathbb{R}^{k \times l}$. -/
  lambdaX : Matrix k l ℝ
  /-- Drift forcing $\mathbf{f}^{\mathbf{x}, j} \in \mathbb{R}^k$. -/
  fx : k → ℝ
  /-- Diffusion matrix $\mathbf{\Sigma}_1^{\mathbf{x}, j} \in \mathbb{R}^{k \times w_1}$. -/
  sigmaX1 : Matrix k w₁ ℝ
  /-- Diffusion matrix $\mathbf{\Sigma}_2^{\mathbf{x}, j} \in \mathbb{R}^{k \times w_2}$. -/
  sigmaX2 : Matrix k w₂ ℝ
  /-- Linear feedback matrix $\mathbf{\Lambda}^{\mathbf{y}, j} \in \mathbb{R}^{l \times l}$. -/
  lambdaY : Matrix l l ℝ
  /-- Drift forcing $\mathbf{f}^{\mathbf{y}, j} \in \mathbb{R}^l$. -/
  fy : l → ℝ
  /-- Diffusion matrix $\mathbf{\Sigma}_1^{\mathbf{y}, j} \in \mathbb{R}^{l \times w_1}$. -/
  sigmaY1 : Matrix l w₁ ℝ
  /-- Diffusion matrix $\mathbf{\Sigma}_2^{\mathbf{y}, j} \in \mathbb{R}^{l \times w_2}$. -/
  sigmaY2 : Matrix l w₂ ℝ

section Gramians

variable {k l w₁ w₂ : Type*} [Fintype w₁] [Fintype w₂]

/-- Observed-observed noise Gramian
$(\mathbf{\Sigma}^{\mathbf{x}} \circ \mathbf{\Sigma}^{\mathbf{x}})^j :=
\mathbf{\Sigma}_1^{\mathbf{x}}(\mathbf{\Sigma}_1^{\mathbf{x}})^\mathtt{T} +
\mathbf{\Sigma}_2^{\mathbf{x}}(\mathbf{\Sigma}_2^{\mathbf{x}})^\mathtt{T}$. -/
def cgnsGramXX (c : CGNSCoeffs k l w₁ w₂) : Matrix k k ℝ :=
  c.sigmaX1 * c.sigmaX1ᵀ + c.sigmaX2 * c.sigmaX2ᵀ

/-- Cross-noise Gramian $(\mathbf{\Sigma}^{\mathbf{x}} \circ \mathbf{\Sigma}^{\mathbf{y}})^j$. -/
def cgnsGramXY (c : CGNSCoeffs k l w₁ w₂) : Matrix k l ℝ :=
  c.sigmaX1 * c.sigmaY1ᵀ + c.sigmaX2 * c.sigmaY2ᵀ

/-- Transposed cross-noise Gramian
$(\mathbf{\Sigma}^{\mathbf{y}} \circ \mathbf{\Sigma}^{\mathbf{x}})^j$. -/
def cgnsGramYX (c : CGNSCoeffs k l w₁ w₂) : Matrix l k ℝ :=
  c.sigmaY1 * c.sigmaX1ᵀ + c.sigmaY2 * c.sigmaX2ᵀ

/-- Latent-latent noise Gramian
$(\mathbf{\Sigma}^{\mathbf{y}} \circ \mathbf{\Sigma}^{\mathbf{y}})^j$. -/
def cgnsGramYY (c : CGNSCoeffs k l w₁ w₂) : Matrix l l ℝ :=
  c.sigmaY1 * c.sigmaY1ᵀ + c.sigmaY2 * c.sigmaY2ᵀ

/-- The transposed cross-noise Gramian equals `(cgnsGramXY c)ᵀ`. -/
theorem cgnsGramYX_eq_transpose_cgnsGramXY (c : CGNSCoeffs k l w₁ w₂) :
    cgnsGramYX c = (cgnsGramXY c)ᵀ := by
  simp [cgnsGramYX, cgnsGramXY, Matrix.transpose_add, Matrix.transpose_mul]

/-- The observed-observed noise Gramian `cgnsGramXX c` is symmetric. -/
theorem cgnsGramXX_isSymm (c : CGNSCoeffs k l w₁ w₂) : (cgnsGramXX c).IsSymm := by
  ext i j
  simp [cgnsGramXX, Matrix.mul_apply, mul_comm]

/-- The latent-latent noise Gramian `cgnsGramYY c` is symmetric. -/
theorem cgnsGramYY_isSymm (c : CGNSCoeffs k l w₁ w₂) : (cgnsGramYY c).IsSymm := by
  ext i j
  simp [cgnsGramYY, Matrix.mul_apply, mul_comm]

end Gramians

section AuxMatrices

variable {k l w₁ w₂ : Type*}

/-- Auxiliary matrix $\mathbf{G}^{\mathbf{x}, j} := \mathbf{\Lambda}^{\mathbf{x}, j} +
(\mathbf{\Sigma}^{\mathbf{x}} \circ \mathbf{\Sigma}^{\mathbf{y}})^j
(\mathbf{R}_{\mathrm{f}}^j)^{-1}$. -/
noncomputable def cgnsGx [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂]
    (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) : Matrix k l ℝ :=
  c.lambdaX + cgnsGramXY c * Rf⁻¹

/-- Auxiliary matrix $\mathbf{G}^{\mathbf{y}, j} := \mathbf{\Lambda}^{\mathbf{y}, j} +
(\mathbf{\Sigma}^{\mathbf{y}} \circ \mathbf{\Sigma}^{\mathbf{y}})^j
(\mathbf{R}_{\mathrm{f}}^j)^{-1}$. -/
noncomputable def cgnsGy [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂]
    (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) : Matrix l l ℝ :=
  c.lambdaY + cgnsGramYY c * Rf⁻¹

/-- Auxiliary matrix $\mathbf{H}^j := (\mathbf{R}_{\mathrm{f}}^j)^{-1}
(\mathbf{\Lambda}^{\mathbf{y}, j}\mathbf{R}_{\mathrm{f}}^j +
\mathbf{R}_{\mathrm{f}}^j (\mathbf{\Lambda}^{\mathbf{y}, j})^\mathtt{T} +
(\mathbf{\Sigma}^{\mathbf{y}} \circ \mathbf{\Sigma}^{\mathbf{y}})^j)$. -/
noncomputable def cgnsH [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂]
    (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) : Matrix l l ℝ :=
  Rf⁻¹ * (c.lambdaY * Rf + Rf * c.lambdaYᵀ + cgnsGramYY c)

/-- Auxiliary Kalman-type gain $\mathbf{K}^j :=
((\mathbf{\Sigma}^{\mathbf{x}} \circ \mathbf{\Sigma}^{\mathbf{x}})^j)^{-1}
\mathbf{G}^{\mathbf{x}, j}$. -/
noncomputable def cgnsK [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype w₁] [Fintype w₂] (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) : Matrix k l ℝ :=
  (cgnsGramXX c)⁻¹ * cgnsGx c Rf

/-- Online smoother propagation matrix $\mathbf{E}^j := \mathbf{I} +
[(\mathbf{\Sigma}^{\mathbf{y}} \circ \mathbf{\Sigma}^{\mathbf{x}})^j
((\mathbf{\Sigma}^{\mathbf{x}} \circ \mathbf{\Sigma}^{\mathbf{x}})^j)^{-1}
\mathbf{G}^{\mathbf{x}, j} - \mathbf{G}^{\mathbf{y}, j}]\Delta t$. -/
noncomputable def cgnsE [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype w₁] [Fintype w₂] (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) (dt : ℝ) :
    Matrix l l ℝ :=
  1 + dt • (cgnsGramYX c * (cgnsGramXX c)⁻¹ * cgnsGx c Rf - cgnsGy c Rf)

/-- Innovation gain matrix $\mathbf{F}^j \in \mathbb{R}^{l \times k}$ appearing in the one-step
mean residual $\mathbf{b}^{n-1}$ and covariance residual $\mathbf{P}_n^{n-1}$. -/
noncomputable def cgnsF [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype w₁] [Fintype w₂] (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ) (dt : ℝ) :
    Matrix l k ℝ :=
  let Gx := cgnsGx c Rf
  let H := cgnsH c Rf
  let K := cgnsK c Rf
  let GxxInv := (cgnsGramXX c)⁻¹
  let drift := Gxᵀ * K * Rf * Kᵀ - Rf⁻¹ * Hᵀ * Rf * Kᵀ + c.lambdaYᵀ * Kᵀ
  let corr := c.lambdaXᵀ * (GxxInv + dt • (K * Rf * Kᵀ));
  (-(Rf * (Kᵀ + dt • drift - corr)))

/-- Without cross-noise (`cgnsGramXY c = 0`), $\mathbf{G}^{\mathbf{x}, j}$ reduces to
$\mathbf{\Lambda}^{\mathbf{x}, j}$. -/
theorem cgnsGx_of_gramXY_eq_zero [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂]
    {c : CGNSCoeffs k l w₁ w₂} (h0 : cgnsGramXY c = 0) (Rf : Matrix l l ℝ) :
    cgnsGx c Rf = c.lambdaX := by
  simp [cgnsGx, h0]

/-- Without cross-noise (`cgnsGramXY c = 0`), $\mathbf{E}^j$ reduces to
$\mathbf{I} - \Delta t\,\mathbf{G}^{\mathbf{y}, j}$. -/
theorem cgnsE_of_gramXY_eq_zero [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
    [Fintype w₁] [Fintype w₂] {c : CGNSCoeffs k l w₁ w₂} (h0 : cgnsGramXY c = 0)
    (Rf : Matrix l l ℝ) (dt : ℝ) :
    cgnsE c Rf dt = 1 - dt • cgnsGy c Rf := by
  have hyx : cgnsGramYX c = 0 := by
    rw [cgnsGramYX_eq_transpose_cgnsGramXY, h0, Matrix.transpose_zero]
  simp [cgnsE, hyx, sub_eq_add_neg]

end AuxMatrices

end CGNSCoefficients

/-! ### 2. Online Smoother Recursion, Existence, Uniqueness, and RTS Equivalence
(Appendix G.1, Theorem 3 `thm:onlinesmoother`, Eqs. (32a)–(32b), Eq. (33)) -/

section OnlineSmoother

variable {k l w₁ w₂ : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
  [Fintype w₁] [Fintype w₂]

/-- Ordered left-to-right matrix product $\prod_{i=a}^{b-1} E(i) = E(a)E(a+1)\cdots E(b-1)$
(returning `1` when `b ≤ a`). -/
def orderedMatProd (E : ℕ → Matrix l l ℝ) (a b : ℕ) : Matrix l l ℝ :=
  if _h : a < b then E a * orderedMatProd E (a + 1) b else 1
termination_by b - a

/-- When `b ≤ a`, the empty ordered matrix product `orderedMatProd E a b` is the identity `1`. -/
theorem orderedMatProd_eq_one {E : ℕ → Matrix l l ℝ} {a b : ℕ} (h : b ≤ a) :
    orderedMatProd E a b = 1 := by
  rw [orderedMatProd, dite_eq_right (not_lt.mpr h)]

/-- Left peeling identity `orderedMatProd E a b = E a * orderedMatProd E (a + 1) b` for `a < b`. -/
theorem orderedMatProd_succ_left {E : ℕ → Matrix l l ℝ} {a b : ℕ} (h : a < b) :
    orderedMatProd E a b = E a * orderedMatProd E (a + 1) b := by
  conv_lhs => rw [orderedMatProd, dite_eq_left h]

/-- Right peeling identity `orderedMatProd E a (b + 1) = orderedMatProd E a b * E b` for `a ≤ b`.
-/
theorem orderedMatProd_succ_right (E : ℕ → Matrix l l ℝ) {a b : ℕ} (h : a ≤ b) :
    orderedMatProd E a (b + 1) = orderedMatProd E a b * E b := by
  rcases eq_or_lt_of_le h with rfl | hab
  · rw [orderedMatProd_succ_left (Nat.lt_succ_self a), orderedMatProd_eq_one le_rfl,
      orderedMatProd_eq_one le_rfl, mul_one, one_mul]
  · rw [orderedMatProd_succ_left (hab.trans (Nat.lt_succ_self b)),
      orderedMatProd_succ_left hab, orderedMatProd_succ_right E hab, Matrix.mul_assoc]
termination_by b - a

/-- Multiplicative splitting `orderedMatProd E a c = orderedMatProd E a b * orderedMatProd E b c`
for `a ≤ b ≤ c`. -/
theorem orderedMatProd_split (E : ℕ → Matrix l l ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    orderedMatProd E a c = orderedMatProd E a b * orderedMatProd E b c := by
  induction c, hbc using Nat.le_induction with
  | base => rw [orderedMatProd_eq_one le_rfl, mul_one]
  | succ c hbc ih =>
    rw [orderedMatProd_succ_right E (hab.trans hbc), orderedMatProd_succ_right E hbc, ih,
      Matrix.mul_assoc]

/-- Online update matrix $\mathbf{D}^{j, n-2} := \mathbf{E}^j \mathbf{E}^{j+1} \cdots
\mathbf{E}^{n-2}$ for `j ≤ n - 1` (with `onlineUpdateMatrix E (n - 1) n = 1`, matching
$\mathbf{D}^{n-1, n-2} = \mathbf{I}$). -/
def onlineUpdateMatrix (E : ℕ → Matrix l l ℝ) (j n : ℕ) : Matrix l l ℝ :=
  orderedMatProd E j (n - 1)

/-- At `j = n - 1`, `onlineUpdateMatrix E (n - 1) n = 1`. -/
theorem onlineUpdateMatrix_self (E : ℕ → Matrix l l ℝ) (n : ℕ) :
    onlineUpdateMatrix E (n - 1) n = 1 :=
  orderedMatProd_eq_one le_rfl

/-- At one lag `j = n - 2` (with `2 ≤ n`), `onlineUpdateMatrix E (n - 2) n = E (n - 2)`. -/
theorem onlineUpdateMatrix_pred (E : ℕ → Matrix l l ℝ) {n : ℕ} (hn : 2 ≤ n) :
    onlineUpdateMatrix E (n - 2) n = E (n - 2) := by
  have hlt : n - 2 < n - 1 := by omega
  rw [onlineUpdateMatrix, orderedMatProd_succ_left hlt,
    show n - 2 + 1 = n - 1 by omega, orderedMatProd_eq_one le_rfl, mul_one]

/-- Left recurrence `onlineUpdateMatrix E j n = E j * onlineUpdateMatrix E (j + 1) n` when
`j + 1 < n`. -/
theorem onlineUpdateMatrix_cons (E : ℕ → Matrix l l ℝ) {j n : ℕ} (h : j + 1 < n) :
    onlineUpdateMatrix E j n = E j * onlineUpdateMatrix E (j + 1) n :=
  orderedMatProd_succ_left (by omega)

/-- Right recurrence `onlineUpdateMatrix E j (n + 1) = onlineUpdateMatrix E j n * E (n - 1)` when
`1 ≤ n` and `j < n`. -/
theorem onlineUpdateMatrix_snoc (E : ℕ → Matrix l l ℝ) {j n : ℕ} (hn : 1 ≤ n) (hj : j < n) :
    onlineUpdateMatrix E j (n + 1) = onlineUpdateMatrix E j n * E (n - 1) := by
  rw [onlineUpdateMatrix, onlineUpdateMatrix, Nat.add_sub_cancel]
  simpa [Nat.sub_add_cancel hn] using
    orderedMatProd_succ_right E (a := j) (b := n - 1) (by omega)

/-- Auxiliary mean residual $\mathbf{b}^{n-1}$ at step `m = n - 1`:
$\boldsymbol{\mu}_{\mathrm{f}}^{n-1} - \mathbf{E}^{n-1}((\mathbf{I} +
\mathbf{\Lambda}^{\mathbf{y},n-1}\Delta t)\boldsymbol{\mu}_{\mathrm{f}}^{n-1} +
\mathbf{f}^{\mathbf{y},n-1}\Delta t) + \mathbf{F}^{n-1}(\mathbf{x}^n - \mathbf{x}^{n-1} -
(\mathbf{\Lambda}^{\mathbf{x},n-1}\boldsymbol{\mu}_{\mathrm{f}}^{n-1} +
\mathbf{f}^{\mathbf{x},n-1})\Delta t)$. -/
noncomputable def onlineMeanResidual (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ)
    (μf : l → ℝ) (x0 x1 : k → ℝ) (dt : ℝ) : l → ℝ :=
  let E := cgnsE c Rf dt
  let F := cgnsF c Rf dt
  μf - E *ᵥ ((1 + dt • c.lambdaY) *ᵥ μf + dt • c.fy) +
    F *ᵥ (x1 - x0 - dt • (c.lambdaX *ᵥ μf + c.fx))

/-- Auxiliary covariance residual $\mathbf{P}_n^{n-1}$ at step `m = n - 1`:
$\mathbf{R}_{\mathrm{f}}^{n-1} - \mathbf{E}^{n-1}(\mathbf{I} +
\mathbf{\Lambda}^{\mathbf{y},n-1}\Delta t)\mathbf{R}_{\mathrm{f}}^{n-1} -
\mathbf{F}^{n-1}\mathbf{\Lambda}^{\mathbf{x},n-1}\mathbf{R}_{\mathrm{f}}^{n-1}\Delta t$. -/
noncomputable def onlineCovResidual (c : CGNSCoeffs k l w₁ w₂) (Rf : Matrix l l ℝ)
    (dt : ℝ) : Matrix l l ℝ :=
  let E := cgnsE c Rf dt
  let F := cgnsF c Rf dt
  Rf - E * (1 + dt • c.lambdaY) * Rf - dt • (F * c.lambdaX * Rf)

end OnlineSmoother

section OnlineSmootherStats

/-- Online forward-in-observation-time discrete CGNS smoother recursion specifying endpoint
filter matching, one-step lag updates, and recursive difference equations across `j ≤ n - 2`. -/
structure IsOnlineSmootherStats (k l w₁ w₂ : Type*) [Fintype k] [DecidableEq k] [Fintype l]
    [DecidableEq l] [Fintype w₁] [Fintype w₂]
    (c : ℕ → CGNSCoeffs k l w₁ w₂) (μf : ℕ → l → ℝ) (Rf : ℕ → Matrix l l ℝ)
    (x : ℕ → k → ℝ) (dt : ℝ) (μs : ℕ → ℕ → l → ℝ) (Rs : ℕ → ℕ → Matrix l l ℝ) : Prop where
  /-- Smoother and filter posterior means coincide at the right endpoint `j = n`. -/
  right_mean : ∀ n, μs n n = μf n
  /-- Smoother and filter posterior covariances coincide at the right endpoint `j = n`. -/
  right_cov : ∀ n, Rs n n = Rf n
  /-- One-step lag smoother mean at `j = n - 1`. -/
  one_step_mean : ∀ n, 1 ≤ n →
    μs (n - 1) n = cgnsE (c (n - 1)) (Rf (n - 1)) dt *ᵥ μf n +
      onlineMeanResidual (c (n - 1)) (Rf (n - 1)) (μf (n - 1)) (x (n - 1)) (x n) dt
  /-- One-step lag smoother covariance at `j = n - 1`. -/
  one_step_cov : ∀ n, 1 ≤ n →
    Rs (n - 1) n = cgnsE (c (n - 1)) (Rf (n - 1)) dt * Rf n *
        (cgnsE (c (n - 1)) (Rf (n - 1)) dt)ᵀ +
      onlineCovResidual (c (n - 1)) (Rf (n - 1)) dt
  /-- Forward-in-observation-time recursive mean update for `j ≤ n - 2`. -/
  rec_mean : ∀ j n, 2 ≤ n → j ≤ n - 2 →
    μs j n = μs j (n - 1) +
      onlineUpdateMatrix (fun i ↦ cgnsE (c i) (Rf i) dt) j n *ᵥ (μs (n - 1) n - μf (n - 1))
  /-- Forward-in-observation-time recursive covariance update for `j ≤ n - 2`. -/
  rec_cov : ∀ j n, 2 ≤ n → j ≤ n - 2 →
    Rs j n = Rs j (n - 1) +
      onlineUpdateMatrix (fun i ↦ cgnsE (c i) (Rf i) dt) j n * (Rs (n - 1) n - Rf (n - 1)) *
        (onlineUpdateMatrix (fun i ↦ cgnsE (c i) (Rf i) dt) j n)ᵀ

/-- Backward-in-natural-time discrete CGNS Rauch–Tung–Striebel smoother recursion on each
observation horizon `n`. -/
structure IsBackwardRTSSmootherStats (k l w₁ w₂ : Type*) [Fintype k] [DecidableEq k]
    [Fintype l] [DecidableEq l] [Fintype w₁] [Fintype w₂]
    (c : ℕ → CGNSCoeffs k l w₁ w₂) (μf : ℕ → l → ℝ) (Rf : ℕ → Matrix l l ℝ)
    (x : ℕ → k → ℝ) (dt : ℝ) (μs : ℕ → ℕ → l → ℝ) (Rs : ℕ → ℕ → Matrix l l ℝ) : Prop where
  /-- Smoother and filter posterior means coincide at the right endpoint `j = n`. -/
  right_mean : ∀ n, μs n n = μf n
  /-- Smoother and filter posterior covariances coincide at the right endpoint `j = n`. -/
  right_cov : ∀ n, Rs n n = Rf n
  /-- Backward natural-time mean step from `j + 1` to `j` on observation horizon `n`. -/
  step_mean : ∀ j n, j < n →
    μs j n = cgnsE (c j) (Rf j) dt *ᵥ μs (j + 1) n +
      onlineMeanResidual (c j) (Rf j) (μf j) (x j) (x (j + 1)) dt
  /-- Backward natural-time covariance step from `j + 1` to `j` on observation horizon `n`. -/
  step_cov : ∀ j n, j < n →
    Rs j n = cgnsE (c j) (Rf j) dt * Rs (j + 1) n * (cgnsE (c j) (Rf j) dt)ᵀ +
      onlineCovResidual (c j) (Rf j) dt

end OnlineSmootherStats

section OnlineSmoother

variable {k l w₁ w₂ : Type*} [Fintype k] [DecidableEq k] [Fintype l] [DecidableEq l]
  [Fintype w₁] [Fintype w₂]

/-- Canonical constructive discrete smoother mean sequence satisfying `IsOnlineSmootherStats`. -/
noncomputable def mkOnlineSmootherMean (c : ℕ → CGNSCoeffs k l w₁ w₂) (μf : ℕ → l → ℝ)
    (Rf : ℕ → Matrix l l ℝ) (x : ℕ → k → ℝ) (dt : ℝ) (j : ℕ) : ℕ → l → ℝ
  | 0 => μf 0
  | n + 1 =>
    let E := fun i ↦ cgnsE (c i) (Rf i) dt
    let oneStep := E n *ᵥ μf (n + 1) +
      onlineMeanResidual (c n) (Rf n) (μf n) (x n) (x (n + 1)) dt
    if j = n + 1 then μf (n + 1)
    else if j = n then oneStep
    else if j < n then
      mkOnlineSmootherMean c μf Rf x dt j n +
        onlineUpdateMatrix E j (n + 1) *ᵥ (oneStep - μf n)
    else μf j

/-- Canonical constructive discrete smoother covariance sequence satisfying
`IsOnlineSmootherStats`. -/
noncomputable def mkOnlineSmootherCov (c : ℕ → CGNSCoeffs k l w₁ w₂)
    (Rf : ℕ → Matrix l l ℝ) (dt : ℝ) (j : ℕ) : ℕ → Matrix l l ℝ
  | 0 => Rf 0
  | n + 1 =>
    let E := fun i ↦ cgnsE (c i) (Rf i) dt
    let oneStep := E n * Rf (n + 1) * (E n)ᵀ + onlineCovResidual (c n) (Rf n) dt
    if j = n + 1 then Rf (n + 1)
    else if j = n then oneStep
    else if j < n then
      mkOnlineSmootherCov c Rf dt j n +
        onlineUpdateMatrix E j (n + 1) * (oneStep - Rf n) *
          (onlineUpdateMatrix E j (n + 1))ᵀ
    else Rf j

/-- Constructive existence of discrete online smoother statistics for arbitrary CGNS coefficient,
filter, and observation sequences. -/
theorem mkOnlineSmoother_isOnlineSmootherStats (c : ℕ → CGNSCoeffs k l w₁ w₂)
    (μf : ℕ → l → ℝ) (Rf : ℕ → Matrix l l ℝ) (x : ℕ → k → ℝ) (dt : ℝ) :
    IsOnlineSmootherStats k l w₁ w₂ c μf Rf x dt
      (mkOnlineSmootherMean c μf Rf x dt) (mkOnlineSmootherCov c Rf dt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp [mkOnlineSmootherMean]
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp [mkOnlineSmootherCov]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [mkOnlineSmootherMean]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [mkOnlineSmootherCov]
  · intro j n hn hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one] at hn hj ⊢
    have hj1 : j ≠ m + 1 := by omega
    have hj2 : j ≠ m := by omega
    have hj3 : j < m := by omega
    have hstep : mkOnlineSmootherMean c μf Rf x dt m (m + 1) =
        cgnsE (c m) (Rf m) dt *ᵥ μf (m + 1) +
          onlineMeanResidual (c m) (Rf m) (μf m) (x m) (x (m + 1)) dt := by
      simp [mkOnlineSmootherMean]
    simp only [Nat.add_sub_cancel]
    rw [mkOnlineSmootherMean, ite_eq_right hj1, ite_eq_right hj2, ite_eq_left hj3, hstep]
  · intro j n hn hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.succ_eq_add_one] at hn hj ⊢
    have hj1 : j ≠ m + 1 := by omega
    have hj2 : j ≠ m := by omega
    have hj3 : j < m := by omega
    have hstep : mkOnlineSmootherCov c Rf dt m (m + 1) =
        cgnsE (c m) (Rf m) dt * Rf (m + 1) * (cgnsE (c m) (Rf m) dt)ᵀ +
          onlineCovResidual (c m) (Rf m) dt := by
      simp [mkOnlineSmootherCov]
    simp only [Nat.add_sub_cancel]
    rw [mkOnlineSmootherCov, ite_eq_right hj1, ite_eq_right hj2, ite_eq_left hj3, hstep]

/-- Uniqueness of discrete online smoother statistics: any two solutions of `IsOnlineSmootherStats`
agree for all `j ≤ n`. -/
theorem isOnlineSmootherStats_unique {c : ℕ → CGNSCoeffs k l w₁ w₂} {μf : ℕ → l → ℝ}
    {Rf : ℕ → Matrix l l ℝ} {x : ℕ → k → ℝ} {dt : ℝ}
    {μs₁ μs₂ : ℕ → ℕ → l → ℝ} {Rs₁ Rs₂ : ℕ → ℕ → Matrix l l ℝ}
    (h₁ : IsOnlineSmootherStats k l w₁ w₂ c μf Rf x dt μs₁ Rs₁)
    (h₂ : IsOnlineSmootherStats k l w₁ w₂ c μf Rf x dt μs₂ Rs₂) :
    ∀ n j, j ≤ n → μs₁ j n = μs₂ j n ∧ Rs₁ j n = Rs₂ j n := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    exact ⟨(h₁.right_mean 0).trans (h₂.right_mean 0).symm,
      (h₁.right_cov 0).trans (h₂.right_cov 0).symm⟩
  | succ n ih =>
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hjn
    · exact ⟨(h₁.right_mean (n + 1)).trans (h₂.right_mean (n + 1)).symm,
        (h₁.right_cov (n + 1)).trans (h₂.right_cov (n + 1)).symm⟩
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjn) with rfl | hjn'
      · refine ⟨?_, ?_⟩
        · simpa using (h₁.one_step_mean (j + 1) (Nat.succ_pos j)).trans
            (h₂.one_step_mean (j + 1) (Nat.succ_pos j)).symm
        · simpa using (h₁.one_step_cov (j + 1) (Nat.succ_pos j)).trans
            (h₂.one_step_cov (j + 1) (Nat.succ_pos j)).symm
      · have hn2 : 2 ≤ n + 1 := by omega
        have hj2 : j ≤ n + 1 - 2 := by omega
        have hstep_m : μs₁ n (n + 1) = μs₂ n (n + 1) := by
          simpa using (h₁.one_step_mean (n + 1) (Nat.succ_pos n)).trans
            (h₂.one_step_mean (n + 1) (Nat.succ_pos n)).symm
        have hstep_r : Rs₁ n (n + 1) = Rs₂ n (n + 1) := by
          simpa using (h₁.one_step_cov (n + 1) (Nat.succ_pos n)).trans
            (h₂.one_step_cov (n + 1) (Nat.succ_pos n)).symm
        have hprev := ih j hjn'.le
        refine ⟨?_, ?_⟩
        · rw [h₁.rec_mean j (n + 1) hn2 hj2, h₂.rec_mean j (n + 1) hn2 hj2,
            Nat.add_sub_cancel, hprev.1, hstep_m]
        · rw [h₁.rec_cov j (n + 1) hn2 hj2, h₂.rec_cov j (n + 1) hn2 hj2,
            Nat.add_sub_cancel, hprev.2, hstep_r]

/-- Exact equivalence between the forward-in-observation-time online smoother recursion and the
backward-in-natural-time Rauch–Tung–Striebel smoother recursion on every observation horizon. -/
theorem isOnlineSmootherStats_iff_isBackwardRTSSmootherStats
    {c : ℕ → CGNSCoeffs k l w₁ w₂} {μf : ℕ → l → ℝ} {Rf : ℕ → Matrix l l ℝ}
    {x : ℕ → k → ℝ} {dt : ℝ} {μs : ℕ → ℕ → l → ℝ} {Rs : ℕ → ℕ → Matrix l l ℝ} :
    IsOnlineSmootherStats k l w₁ w₂ c μf Rf x dt μs Rs ↔
      IsBackwardRTSSmootherStats k l w₁ w₂ c μf Rf x dt μs Rs := by
  let E : ℕ → Matrix l l ℝ := fun i ↦ cgnsE (c i) (Rf i) dt
  constructor
  · intro h
    have hmean : ∀ n j, j < n →
        μs j n = E j *ᵥ μs (j + 1) n +
          onlineMeanResidual (c j) (Rf j) (μf j) (x j) (x (j + 1)) dt := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjn
        · simpa [E, h.right_mean (j + 1)] using h.one_step_mean (j + 1) (Nat.succ_pos j)
        · have hrec := h.rec_mean j (n + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at hrec
          have hprev := ih j hjn
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjn) with hjn1 | hjn1
          · obtain rfl : n = j + 1 := hjn1.symm
            have hD : onlineUpdateMatrix E j (j + 1 + 1) = E j :=
              onlineUpdateMatrix_pred E (n := j + 1 + 1) (by omega)
            rw [hrec, hprev, hD, h.right_mean (j + 1)]
            ext i
            simp [E, Matrix.mulVec_sub]
            ring
          · have hrec1 := h.rec_mean (j + 1) (n + 1) (by omega) (by omega)
            rw [Nat.add_sub_cancel] at hrec1
            have hD : onlineUpdateMatrix E j (n + 1) =
                E j * onlineUpdateMatrix E (j + 1) (n + 1) :=
              onlineUpdateMatrix_cons E (by omega)
            rw [hrec, hprev, hrec1, hD, Matrix.mulVec_add,
              Matrix.mulVec_mulVec, add_right_comm]
    have hcov : ∀ n j, j < n →
        Rs j n = E j * Rs (j + 1) n * (E j)ᵀ + onlineCovResidual (c j) (Rf j) dt := by
      intro n
      induction n with
      | zero => intro j hj; omega
      | succ n ih =>
        intro j hj
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjn
        · simpa [E, h.right_cov (j + 1)] using h.one_step_cov (j + 1) (Nat.succ_pos j)
        · have hrec := h.rec_cov j (n + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at hrec
          have hprev := ih j hjn
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjn) with hjn1 | hjn1
          · obtain rfl : n = j + 1 := hjn1.symm
            have hD : onlineUpdateMatrix E j (j + 1 + 1) = E j :=
              onlineUpdateMatrix_pred E (n := j + 1 + 1) (by omega)
            rw [hrec, hprev, hD, h.right_cov (j + 1)]
            ext a b
            simp [E, Matrix.sub_mul, Matrix.mul_sub]
            ring
          · have hrec1 := h.rec_cov (j + 1) (n + 1) (by omega) (by omega)
            rw [Nat.add_sub_cancel] at hrec1
            have hD : onlineUpdateMatrix E j (n + 1) =
                E j * onlineUpdateMatrix E (j + 1) (n + 1) :=
              onlineUpdateMatrix_cons E (by omega)
            rw [hrec, hprev, hrec1, hD, Matrix.transpose_mul,
              Matrix.mul_add, Matrix.add_mul, add_right_comm]
            simp only [Matrix.mul_assoc]; rfl
    exact ⟨h.right_mean, h.right_cov, fun j n hj ↦ hmean n j hj, fun j n hj ↦ hcov n j hj⟩
  · intro h
    have hdiff_m : ∀ n, 1 ≤ n → ∀ d j, d = n - 1 - j → j ≤ n - 1 →
        μs j n - μs j (n - 1) =
          onlineUpdateMatrix E j n *ᵥ (μs (n - 1) n - μf (n - 1)) := by
      intro n hn d
      induction d with
      | zero =>
        intro j hd hj
        obtain rfl : j = n - 1 := by omega
        rw [onlineUpdateMatrix_self, Matrix.one_mulVec, h.right_mean (n - 1)]
      | succ d ih =>
        intro j hd hj
        have hjlt : j + 1 < n := by omega
        have h1 := h.step_mean j n (by omega)
        have h2 := h.step_mean j (n - 1) (by omega)
        have hih := ih (j + 1) (by omega) (by omega)
        have hsub : μs j n - μs j (n - 1) = E j *ᵥ (μs (j + 1) n - μs (j + 1) (n - 1)) := by
          rw [h1, h2]
          ext i
          simp [E, Matrix.mulVec_sub]
        rw [hsub, hih, Matrix.mulVec_mulVec, ← onlineUpdateMatrix_cons E hjlt]
    have hdiff_r : ∀ n, 1 ≤ n → ∀ d j, d = n - 1 - j → j ≤ n - 1 →
        Rs j n - Rs j (n - 1) =
          onlineUpdateMatrix E j n * (Rs (n - 1) n - Rf (n - 1)) *
            (onlineUpdateMatrix E j n)ᵀ := by
      intro n hn d
      induction d with
      | zero =>
        intro j hd hj
        obtain rfl : j = n - 1 := by omega
        rw [onlineUpdateMatrix_self, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
          h.right_cov (n - 1)]
      | succ d ih =>
        intro j hd hj
        have hjlt : j + 1 < n := by omega
        have h1 := h.step_cov j n (by omega)
        have h2 := h.step_cov j (n - 1) (by omega)
        have hih := ih (j + 1) (by omega) (by omega)
        have hsub : Rs j n - Rs j (n - 1) =
            E j * (Rs (j + 1) n - Rs (j + 1) (n - 1)) * (E j)ᵀ := by
          rw [h1, h2]
          ext a b
          simp [E, Matrix.sub_mul, Matrix.mul_sub]
        rw [hsub, hih, onlineUpdateMatrix_cons E hjlt, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    refine ⟨h.right_mean, h.right_cov, ?_, ?_, ?_, ?_⟩
    · intro n hn
      have hs := h.step_mean (n - 1) n (by omega)
      rwa [Nat.sub_add_cancel hn, h.right_mean n] at hs
    · intro n hn
      have hs := h.step_cov (n - 1) n (by omega)
      rwa [Nat.sub_add_cancel hn, h.right_cov n] at hs
    · intro j n hn hj
      have hd := hdiff_m n (by omega) (n - 1 - j) j rfl (by omega)
      exact eq_add_of_sub_eq' hd
    · intro j n hn hj
      have hd := hdiff_r n (by omega) (n - 1 - j) j rfl (by omega)
      exact eq_add_of_sub_eq' hd

end OnlineSmoother

end Papers.arxiv_2510_21889
