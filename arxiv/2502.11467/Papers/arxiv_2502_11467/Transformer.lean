module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2502_11467.Defs

/-!
# ReLU Feed-Forward Neural Networks and Transformer Architectures

This module formalizes Section 2.1 (Definitions 1 and 2) and Section 4 error notation from
`arXiv:2502.11467v1` (*Approximation of Permutation Invariant Polynomials by Transformers:
Efficient Construction in Column-Size* by Naoki Takeshita and Masaaki Imaizumi), together with
explicit architecture invariants (`HasBoundedHiddenDim`, `HasAtMostOneAttnLayer`) and scalar
parameter counts (`paramCount`) enforcing $n$-independence and width-bounded hidden layers.

## Main declarations

- Activations and clamping: `relu`, `vecRelu`, `matRelu`, `clamp`, `abs_relu_sub_le`,
  `abs_clamp_sub_le`
- ReLU FNNs (Definition 1): `ReLUFNN`, `ReLUFNN.hiddenLayer`, `ReLUFNN.preActivation`,
  `ReLUFNN.eval`, `ReLUFNN.width`, `ReLUFNN.depth`
- Transformers (Definition 2): `colSoftmax`, `AttentionHead`, `AttentionLayer`,
  `AttentionLayer.id`, `AttentionLayer.colSum`, `FeedForwardLayer`, `FeedForwardLayer.id`,
  `TransformerBlock`, `TransformerNetwork`, `TransformerNetwork.comp`,
  `TransformerNetwork.eval`, `TransformerNetwork.evalCol`, `TransformerNetwork.evalPadded`
- Architecture invariants & parameter count:
  - `TransformerNetwork.IsSingleHead`, `TransformerNetwork.IsPureFF`
  - `TransformerNetwork.HasBoundedHiddenDim` (every block satisfies `ff.r ≤ d` and `attn.m ≤ d`)
  - `TransformerNetwork.HasAtMostOneAttnLayer` (at most one block has non-identity attention)
  - `TransformerNetwork.paramCount`, `TransformerNetwork.paramCount_le_of_hasBoundedHiddenDim`
- Section 4 signed error notation: `signedError`, `add_signedError`

## Source correspondence

- Section 2.1 (`\label{sec2}`), Definition 1 and Definition 2 (Figures 1 and 2 / `tfs.png`),
  lines 138–213 of `main.tex`.
- Section 3 (`\label{sec3}`), parameter-count independence of column size $n$, line 231 of
  `main.tex`.
- Section 4, signed approximation error $\mathcal{E}_{\mathcal{T}}(f(x))$, lines 285–293 of
  `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 2.1: ReLU Activation, Clamping, and ReLU FNNs (Definition 1) -/

/-- The scalar Rectified Linear Unit $\mathrm{ReLU}(x) = \max(0, x)$. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Coordinate-wise ReLU activation on vectors in $\mathbb{R}^d$. -/
def vecRelu {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun i ↦ relu (x i)

/-- Entry-wise ReLU activation on matrices in $\mathbb{R}^{d \times n}$. -/
def matRelu {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  fun i j ↦ relu (X i j)

theorem relu_def (x : ℝ) : relu x = max 0 x := by rfl

@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

@[simp]
theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

theorem le_relu (x : ℝ) : x ≤ relu x := le_max_right 0 x

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

@[simp]
theorem vecRelu_apply {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : vecRelu x i = relu (x i) := by rfl

@[simp]
theorem vecRelu_zero {d : ℕ} : vecRelu (0 : Fin d → ℝ) = 0 := by ext i; simp [vecRelu]

theorem vecRelu_nonneg {d : ℕ} (x : Fin d → ℝ) : VecNonneg (vecRelu x) :=
  (vecNonneg_def _).mpr (fun i ↦ relu_nonneg (x i))

theorem vecRelu_of_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : VecNonneg x) : vecRelu x = x := by
  ext i; exact relu_of_nonneg ((vecNonneg_def _).mp hx i)

@[simp]
theorem matRelu_apply {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin d) (j : Fin n) :
    matRelu X i j = relu (X i j) := by rfl

@[simp]
theorem matRelu_zero {d n : ℕ} : matRelu (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  ext i j; simp [matRelu]

@[simp]
theorem matrixCol_matRelu {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixCol (matRelu X) j = vecRelu (matrixCol X j) := by
  ext i; simp [matrixCol_apply, matRelu_apply, vecRelu_apply]

/-- Applying $\mathrm{ReLU}$ does not increase the distance to any non-negative target $b \ge 0$. -/
theorem abs_relu_sub_le {a b : ℝ} (hb : 0 ≤ b) : |relu a - b| ≤ |a - b| := by
  by_cases ha : 0 ≤ a
  · rw [relu_of_nonneg ha]
  · push Not at ha
    rw [relu_of_nonpos (le_of_lt ha), abs_sub_comm, abs_of_nonneg (by linarith),
      abs_of_neg (by linarith)]
    linarith

/-- Two-ReLU clamping function $\mathrm{clamp}_M(x) = \mathrm{ReLU}(x) - \mathrm{ReLU}(x - M)$
projecting $\mathbb{R}$ onto $[0, M]$ for $M \ge 0$. -/
def clamp (M x : ℝ) : ℝ := relu x - relu (x - M)

theorem clamp_def (M x : ℝ) : clamp M x = relu x - relu (x - M) := by rfl

theorem clamp_nonneg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : 0 ≤ clamp M x := by
  simp only [clamp, relu]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, max_eq_left (by linarith), sub_self]
  · rw [max_eq_right hx]
    rcases le_total (x - M) 0 with hxM | hxM
    · rw [max_eq_left hxM]; linarith
    · rw [max_eq_right hxM]; linarith

theorem clamp_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : clamp M x ≤ M := by
  simp only [clamp, relu]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, max_eq_left (by linarith), sub_self]; exact hM
  · rw [max_eq_right hx]
    rcases le_total (x - M) 0 with hxM | hxM
    · rw [max_eq_left hxM]; linarith
    · rw [max_eq_right hxM]; linarith

theorem clamp_of_mem_Icc {M x : ℝ} (hx₀ : 0 ≤ x) (hxM : x ≤ M) : clamp M x = x := by
  have hxM' : x - M ≤ 0 := by linarith
  rw [clamp, relu_of_nonneg hx₀, relu_of_nonpos hxM', sub_zero]

theorem abs_clamp_sub_le {M x y : ℝ} (hy₀ : 0 ≤ y) (hyM : y ≤ M) :
    |clamp M x - y| ≤ |x - y| := by
  simp only [clamp, relu]
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, max_eq_left (by linarith), sub_zero,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right hx]
    rcases le_total (x - M) 0 with hxM | hxM
    · rw [max_eq_left hxM, sub_zero]
    · rw [max_eq_right hxM]
      have h1 : x - (x - M) - y = M - y := by ring
      rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

/-- A ReLU feed-forward neural network (FNN) with input dimension $d_0$ and depth $L$. -/
structure ReLUFNN (d₀ L : ℕ) where
  /-- Layer dimensions $d_0, d_1, \dots, d_{L+1}$. -/
  dims : ℕ → ℕ
  /-- The input layer dimension is $d_0$. -/
  dims_zero : dims 0 = d₀
  /-- The output layer dimension is $d_{L+1} = 1$. -/
  dims_last : dims (L + 1) = 1
  /-- Weight matrices $\boldsymbol{W}_i \in \mathbb{R}^{d_{i+1} \times d_i}$. -/
  W : ∀ i : ℕ, Matrix (Fin (dims (i + 1))) (Fin (dims i)) ℝ
  /-- Bias vectors $\boldsymbol{b}_i \in \mathbb{R}^{d_{i+1}}$. -/
  b : ∀ i : ℕ, Fin (dims (i + 1)) → ℝ

/-- The $i$-th layer activation $\boldsymbol{x}_i \in \mathbb{R}^{d_i}$ of a ReLU FNN on input
$\boldsymbol{x}_0 \in \mathbb{R}^{d_0}$. -/
def ReLUFNN.hiddenLayer {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (x₀ : Fin d₀ → ℝ) :
    ∀ i : ℕ, Fin (nn.dims i) → ℝ
  | 0 => fun j ↦ x₀ (Fin.cast nn.dims_zero j)
  | i + 1 => vecRelu (Matrix.mulVec (nn.W i) (nn.hiddenLayer x₀ i) + nn.b i)

/-- The $i$-th pre-activation vector
$\boldsymbol{y}_i = \boldsymbol{W}_i \boldsymbol{x}_i + \boldsymbol{b}_i \in \mathbb{R}^{d_{i+1}}$
of a ReLU FNN. -/
def ReLUFNN.preActivation {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (x₀ : Fin d₀ → ℝ) (i : ℕ) :
    Fin (nn.dims (i + 1)) → ℝ :=
  Matrix.mulVec (nn.W i) (nn.hiddenLayer x₀ i) + nn.b i

/-- The output vector $\boldsymbol{y}_L \in \mathbb{R}^1$ of a ReLU FNN. -/
def ReLUFNN.evalVec {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (x₀ : Fin d₀ → ℝ) : Fin 1 → ℝ :=
  fun j ↦ nn.preActivation x₀ L (Fin.cast nn.dims_last.symm j)

/-- The scalar output $\mathrm{NN}(\boldsymbol{x}_0) \in \mathbb{R}$ of a ReLU FNN. -/
def ReLUFNN.eval {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (x₀ : Fin d₀ → ℝ) : ℝ :=
  nn.evalVec x₀ 0

/-- The width $N = \max(d_1, \dots, d_L)$ of a ReLU FNN. -/
def ReLUFNN.width {d₀ L : ℕ} (nn : ReLUFNN d₀ L) : ℕ :=
  (Finset.Icc 1 L).sup nn.dims

/-- The depth $L$ of a ReLU FNN. -/
def ReLUFNN.depth {d₀ L : ℕ} (_nn : ReLUFNN d₀ L) : ℕ := L

@[simp]
theorem ReLUFNN.hiddenLayer_zero {d₀ L : ℕ} (nn : ReLUFNN d₀ L)
    (x₀ : Fin d₀ → ℝ) (j : Fin (nn.dims 0)) :
    nn.hiddenLayer x₀ 0 j = x₀ (Fin.cast nn.dims_zero j) := by rfl

@[simp]
theorem ReLUFNN.hiddenLayer_succ {d₀ L : ℕ} (nn : ReLUFNN d₀ L)
    (x₀ : Fin d₀ → ℝ) (i : ℕ) :
    nn.hiddenLayer x₀ (i + 1) = vecRelu (nn.preActivation x₀ i) := by rfl

theorem ReLUFNN.preActivation_def {d₀ L : ℕ} (nn : ReLUFNN d₀ L)
    (x₀ : Fin d₀ → ℝ) (i : ℕ) :
    nn.preActivation x₀ i = Matrix.mulVec (nn.W i) (nn.hiddenLayer x₀ i) + nn.b i := by rfl

theorem ReLUFNN.eval_def {d₀ L : ℕ} (nn : ReLUFNN d₀ L) (x₀ : Fin d₀ → ℝ) :
    nn.eval x₀ = nn.preActivation x₀ L (Fin.cast nn.dims_last.symm 0) := by rfl

theorem ReLUFNN.width_def {d₀ L : ℕ} (nn : ReLUFNN d₀ L) :
    nn.width = (Finset.Icc 1 L).sup nn.dims := by rfl

@[simp]
theorem ReLUFNN.depth_def {d₀ L : ℕ} (nn : ReLUFNN d₀ L) : nn.depth = L := by rfl

@[simp]
theorem ReLUFNN.width_le_iff {d₀ L : ℕ} (nn : ReLUFNN d₀ L) {N : ℕ} :
    nn.width ≤ N ↔ ∀ i ∈ Finset.Icc 1 L, nn.dims i ≤ N :=
  Finset.sup_le_iff

/-- Every hidden layer $\boldsymbol{x}_i$ ($i \ge 1$) of a ReLU FNN is non-negative. -/
theorem ReLUFNN.hiddenLayer_nonneg {d₀ L : ℕ} (nn : ReLUFNN d₀ L)
    (x₀ : Fin d₀ → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    VecNonneg (nn.hiddenLayer x₀ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact vecRelu_nonneg (nn.preActivation x₀ k)

/-! ## Section 2.1: Transformer Architecture (Definition 2) -/

/-- Column-wise softmax operator
$\mathrm{softmax} : \mathbb{R}^{n \times n} \to \mathbb{R}^{n \times n}$
with $(j, i)$-entry $e^{-a_{j i}} / \sum_{l=1}^n e^{-a_{l i}}$. -/
def colSoftmax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j i ↦ Real.exp (-A j i) / ∑ l : Fin n, Real.exp (-A l i)

theorem colSoftmax_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) :
    colSoftmax A j i = Real.exp (-A j i) / ∑ l : Fin n, Real.exp (-A l i) := by rfl

@[simp]
theorem colSoftmax_zero {n : ℕ} (j i : Fin n) :
    colSoftmax (0 : Matrix (Fin n) (Fin n) ℝ) j i = 1 / (n : ℝ) := by
  simp [colSoftmax]

/-- A single attention head of width $d$ and internal projection dimension $m$. -/
structure AttentionHead (d m : ℕ) where
  /-- Output weight matrix $\boldsymbol{W}_O \in \mathbb{R}^{d \times m}$. -/
  WO : Matrix (Fin d) (Fin m) ℝ
  /-- Value weight matrix $\boldsymbol{W}_V \in \mathbb{R}^{m \times d}$. -/
  WV : Matrix (Fin m) (Fin d) ℝ
  /-- Key weight matrix $\boldsymbol{W}_K \in \mathbb{R}^{m \times d}$. -/
  WK : Matrix (Fin m) (Fin d) ℝ
  /-- Query weight matrix $\boldsymbol{W}_Q \in \mathbb{R}^{m \times d}$. -/
  WQ : Matrix (Fin m) (Fin d) ℝ

/-- Evaluation of a single attention head on $\boldsymbol{X} \in \mathbb{R}^{d \times n}$. -/
def AttentionHead.eval {d m n : ℕ} (head : AttentionHead d m)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  head.WO * head.WV * X * colSoftmax ((head.WK * X).transpose * (head.WQ * X))

theorem AttentionHead.eval_def {d m n : ℕ} (head : AttentionHead d m)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    head.eval X =
      head.WO * head.WV * X * colSoftmax ((head.WK * X).transpose * (head.WQ * X)) := by rfl

/-- Total scalar parameter count of an attention head:
$\boldsymbol{W}_O \in \mathbb{R}^{d \times m}$ and
$\boldsymbol{W}_V, \boldsymbol{W}_K, \boldsymbol{W}_Q \in \mathbb{R}^{m \times d}$. -/
def AttentionHead.paramCount {d m : ℕ} (_head : AttentionHead d m) : ℕ :=
  4 * d * m

theorem AttentionHead.paramCount_def {d m : ℕ} (head : AttentionHead d m) :
    head.paramCount = 4 * d * m := by rfl

/-- An attention layer of width $d$ with $h$ heads of internal dimension $m$. -/
structure AttentionLayer (d : ℕ) where
  /-- Internal key/query/value dimension $m$. -/
  m : ℕ
  /-- Number of attention heads $h$. -/
  h : ℕ
  /-- The $h$ attention heads. -/
  heads : Fin h → AttentionHead d m

/-- Evaluation of an attention layer with residual connection on
$\boldsymbol{X} \in \mathbb{R}^{d \times n}$. -/
def AttentionLayer.eval {d n : ℕ} (attn : AttentionLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  X + ∑ i : Fin attn.h, (attn.heads i).eval X

theorem AttentionLayer.eval_def {d n : ℕ} (attn : AttentionLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    attn.eval X = X + ∑ i : Fin attn.h, (attn.heads i).eval X := by rfl

/-- Total scalar parameter count of an attention layer of width $d$. -/
def AttentionLayer.paramCount {d : ℕ} (attn : AttentionLayer d) : ℕ :=
  attn.h * (4 * d * attn.m)

theorem AttentionLayer.paramCount_def {d : ℕ} (attn : AttentionLayer d) :
    attn.paramCount = attn.h * (4 * d * attn.m) := by rfl

/-- The identity attention layer of width $d$ (1 head with zero weight matrices and internal
dimension $\min(1, d) \le d$). -/
def AttentionLayer.id (d : ℕ) : AttentionLayer d where
  m := min 1 d
  h := 1
  heads := fun _ ↦ ⟨0, 0, 0, 0⟩

@[simp]
theorem AttentionLayer.id_h (d : ℕ) : (AttentionLayer.id d).h = 1 := by rfl

@[simp]
theorem AttentionLayer.id_m (d : ℕ) : (AttentionLayer.id d).m = min 1 d := by rfl

theorem AttentionLayer.id_m_le (d : ℕ) : (AttentionLayer.id d).m ≤ d :=
  Nat.min_le_right 1 d

@[simp]
theorem AttentionLayer.id_eval {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (AttentionLayer.id d).eval X = X := by
  rw [AttentionLayer.eval]
  have hzero : ∀ i : Fin (AttentionLayer.id d).h, ((AttentionLayer.id d).heads i).eval X = 0 := by
    intro i; rw [AttentionHead.eval]
    have hWO : ((AttentionLayer.id d).heads i).WO = 0 := rfl
    rw [hWO, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]
  rw [Finset.sum_eq_zero (fun i _ ↦ hzero i), add_zero]

/-- Single-head attention layer with $\boldsymbol{W}_O = \boldsymbol{I}_d$,
$\boldsymbol{W}_V = \mathrm{scale} \cdot \boldsymbol{I}_d$, and
$\boldsymbol{W}_K = \boldsymbol{W}_Q = \boldsymbol{O}_d$, which adds the scaled column average of
each row to every entry. -/
def AttentionLayer.colSum (d : ℕ) (scale : ℝ) : AttentionLayer d where
  m := d
  h := 1
  heads := fun _ ↦
    { WO := 1
      WV := scale • (1 : Matrix (Fin d) (Fin d) ℝ)
      WK := 0
      WQ := 0 }

@[simp]
theorem AttentionLayer.colSum_h (d : ℕ) (scale : ℝ) :
    (AttentionLayer.colSum d scale).h = 1 := by rfl

@[simp]
theorem AttentionLayer.colSum_m (d : ℕ) (scale : ℝ) :
    (AttentionLayer.colSum d scale).m = d := by rfl

/-- When $\mathrm{scale} = n + 1$, `AttentionLayer.colSum d (n + 1)` adds the row sum
$\sum_{l=1}^{n+1} Y_{i, l}$ to every entry $Y_{i, j}$ of
$\boldsymbol{Y} \in \mathbb{R}^{d \times (n + 1)}$. -/
theorem AttentionLayer.colSum_eval_apply {d n : ℕ}
    (Y : Matrix (Fin d) (Fin (n + 1)) ℝ) (i : Fin d) (j : Fin (n + 1)) :
    ((AttentionLayer.colSum d (n + 1 : ℝ)).eval Y) i j =
      Y i j + ∑ l : Fin (n + 1), Y i l := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  change (Y + ∑ _k : Fin 1,
    (1 : Matrix (Fin d) (Fin d) ℝ) * ((n + 1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) * Y *
      colSoftmax (((0 : Matrix (Fin d) (Fin d) ℝ) * Y).transpose *
        ((0 : Matrix (Fin d) (Fin d) ℝ) * Y))) i j =
    Y i j + ∑ l : Fin (n + 1), Y i l
  rw [Fin.sum_univ_one, Matrix.zero_mul, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    colSoftmax_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm ((n : ℝ) + 1),
    mul_assoc, mul_one_div_cancel hn, mul_one]

/-- Broadcast of a bias vector $\boldsymbol{b} \in \mathbb{R}^r$ across $n$ columns as the matrix
$\boldsymbol{b} \boldsymbol{1}_n^\top \in \mathbb{R}^{r \times n}$. -/
def biasMatrix {r n : ℕ} (b : Fin r → ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  fun i _ ↦ b i

@[simp]
theorem biasMatrix_apply {r n : ℕ} (b : Fin r → ℝ) (i : Fin r) (j : Fin n) :
    biasMatrix b i j = b i := by rfl

@[simp]
theorem biasMatrix_zero (r n : ℕ) :
    biasMatrix (0 : Fin r → ℝ) = (0 : Matrix (Fin r) (Fin n) ℝ) := by rfl

/-- A Transformer feed-forward layer of width $d$ and hidden dimension $r$. -/
structure FeedForwardLayer (d : ℕ) where
  /-- Hidden ReLU dimension $r$. -/
  r : ℕ
  /-- First weight matrix $\boldsymbol{W}_1 \in \mathbb{R}^{r \times d}$. -/
  W1 : Matrix (Fin r) (Fin d) ℝ
  /-- Second weight matrix $\boldsymbol{W}_2 \in \mathbb{R}^{d \times r}$. -/
  W2 : Matrix (Fin d) (Fin r) ℝ
  /-- First bias vector $\boldsymbol{b}_1 \in \mathbb{R}^r$. -/
  b1 : Fin r → ℝ
  /-- Second bias vector $\boldsymbol{b}_2 \in \mathbb{R}^d$. -/
  b2 : Fin d → ℝ

/-- Matrix evaluation of a feed-forward layer on $\boldsymbol{X} \in \mathbb{R}^{d \times n}$:
$\mathrm{FF}(\boldsymbol{X}) = \boldsymbol{X} + \boldsymbol{W}_2 \mathrm{ReLU}(\boldsymbol{W}_1
\boldsymbol{X} + \boldsymbol{b}_1 \boldsymbol{1}_n^\top) + \boldsymbol{b}_2 \boldsymbol{1}_n^\top$.
-/
def FeedForwardLayer.eval {d n : ℕ} (ff : FeedForwardLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  X + ff.W2 * matRelu (ff.W1 * X + biasMatrix ff.b1) + biasMatrix ff.b2

theorem FeedForwardLayer.eval_def {d n : ℕ} (ff : FeedForwardLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ff.eval X = X + ff.W2 * matRelu (ff.W1 * X + biasMatrix ff.b1) + biasMatrix ff.b2 := by rfl

/-- Column-wise evaluation of a feed-forward layer on a single column vector
$\boldsymbol{x} \in \mathbb{R}^d$. -/
def FeedForwardLayer.evalCol {d : ℕ} (ff : FeedForwardLayer d)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  x + Matrix.mulVec ff.W2 (vecRelu (Matrix.mulVec ff.W1 x + ff.b1)) + ff.b2

theorem FeedForwardLayer.evalCol_def {d : ℕ} (ff : FeedForwardLayer d)
    (x : Fin d → ℝ) :
    ff.evalCol x =
      x + Matrix.mulVec ff.W2 (vecRelu (Matrix.mulVec ff.W1 x + ff.b1)) + ff.b2 := by rfl

/-- Total scalar parameter count of a feed-forward layer of width $d$ and hidden dimension $r$:
$\boldsymbol{W}_1 \in \mathbb{R}^{r \times d}$, $\boldsymbol{W}_2 \in \mathbb{R}^{d \times r}$,
$\boldsymbol{b}_1 \in \mathbb{R}^r$, and $\boldsymbol{b}_2 \in \mathbb{R}^d$. -/
def FeedForwardLayer.paramCount {d : ℕ} (ff : FeedForwardLayer d) : ℕ :=
  2 * d * ff.r + ff.r + d

theorem FeedForwardLayer.paramCount_def {d : ℕ} (ff : FeedForwardLayer d) :
    ff.paramCount = 2 * d * ff.r + ff.r + d := by rfl

/-- The identity feed-forward layer of width $d$ (with zero weights and biases and hidden
dimension $\min(1, d) \le d$). -/
def FeedForwardLayer.id (d : ℕ) : FeedForwardLayer d where
  r := min 1 d
  W1 := 0
  W2 := 0
  b1 := 0
  b2 := 0

@[simp]
theorem FeedForwardLayer.id_r (d : ℕ) : (FeedForwardLayer.id d).r = min 1 d := by rfl

theorem FeedForwardLayer.id_r_le (d : ℕ) : (FeedForwardLayer.id d).r ≤ d :=
  Nat.min_le_right 1 d

@[simp]
theorem FeedForwardLayer.id_eval {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (FeedForwardLayer.id d).eval X = X := by
  rw [FeedForwardLayer.eval]
  have hW2 : (FeedForwardLayer.id d).W2 = 0 := rfl
  have hb2 : (FeedForwardLayer.id d).b2 = 0 := rfl
  rw [hW2, hb2, Matrix.zero_mul, biasMatrix_zero, add_zero, add_zero]

@[simp]
theorem FeedForwardLayer.id_evalCol {d : ℕ} (x : Fin d → ℝ) :
    (FeedForwardLayer.id d).evalCol x = x := by
  rw [FeedForwardLayer.evalCol]
  have hW2 : (FeedForwardLayer.id d).W2 = 0 := rfl
  have hb2 : (FeedForwardLayer.id d).b2 = 0 := rfl
  rw [hW2, hb2, Matrix.zero_mulVec, add_zero, add_zero]

/-- A feed-forward layer acts independently and identically on each column of its input matrix. -/
@[simp]
theorem matrixCol_feedForwardLayer_eval {d n : ℕ} (ff : FeedForwardLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixCol (ff.eval X) j = ff.evalCol (matrixCol X j) := by
  ext i
  simp [matrixCol_apply, FeedForwardLayer.eval, FeedForwardLayer.evalCol,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, vecRelu]

/-- A Transformer block $\mathrm{TB}(\boldsymbol{X}) = \mathrm{FF}(\mathrm{Attn}(\boldsymbol{X}))$
of width $d$. -/
structure TransformerBlock (d : ℕ) where
  /-- The attention sublayer. -/
  attn : AttentionLayer d
  /-- The feed-forward sublayer. -/
  ff : FeedForwardLayer d

/-- Evaluation of a Transformer block on $\boldsymbol{X} \in \mathbb{R}^{d \times n}$. -/
def TransformerBlock.eval {d n : ℕ} (tb : TransformerBlock d)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  tb.ff.eval (tb.attn.eval X)

theorem TransformerBlock.eval_def {d n : ℕ} (tb : TransformerBlock d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    tb.eval X = tb.ff.eval (tb.attn.eval X) := by rfl

/-- Total scalar parameter count of a Transformer block of width $d$. -/
def TransformerBlock.paramCount {d : ℕ} (tb : TransformerBlock d) : ℕ :=
  tb.attn.paramCount + tb.ff.paramCount

theorem TransformerBlock.paramCount_def {d : ℕ} (tb : TransformerBlock d) :
    tb.paramCount = tb.attn.paramCount + tb.ff.paramCount := by rfl

/-- A Transformer block with trivial (identity) attention sublayer and feed-forward layer `ff`. -/
def TransformerBlock.ofFF {d : ℕ} (ff : FeedForwardLayer d) : TransformerBlock d where
  attn := AttentionLayer.id d
  ff := ff

/-- A Transformer block with attention layer `attn` and trivial (identity) feed-forward sublayer. -/
def TransformerBlock.ofAttn {d : ℕ} (attn : AttentionLayer d) : TransformerBlock d where
  attn := attn
  ff := FeedForwardLayer.id d

@[simp]
theorem TransformerBlock.ofFF_attn {d : ℕ} (ff : FeedForwardLayer d) :
    (TransformerBlock.ofFF ff).attn = AttentionLayer.id d := by rfl

@[simp]
theorem TransformerBlock.ofFF_ff {d : ℕ} (ff : FeedForwardLayer d) :
    (TransformerBlock.ofFF ff).ff = ff := by rfl

@[simp]
theorem TransformerBlock.ofFF_eval {d n : ℕ} (ff : FeedForwardLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    (TransformerBlock.ofFF ff).eval X = ff.eval X := by
  simp [TransformerBlock.ofFF, TransformerBlock.eval]

@[simp]
theorem TransformerBlock.ofAttn_attn {d : ℕ} (attn : AttentionLayer d) :
    (TransformerBlock.ofAttn attn).attn = attn := by rfl

@[simp]
theorem TransformerBlock.ofAttn_ff {d : ℕ} (attn : AttentionLayer d) :
    (TransformerBlock.ofAttn attn).ff = FeedForwardLayer.id d := by rfl

@[simp]
theorem TransformerBlock.ofAttn_eval {d n : ℕ} (attn : AttentionLayer d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    (TransformerBlock.ofAttn attn).eval X = attn.eval X := by
  simp [TransformerBlock.ofAttn, TransformerBlock.eval]

/-- A Transformer network of width $d$, given by a sequence of Transformer blocks applied in
order. -/
structure TransformerNetwork (d : ℕ) where
  /-- The sequence of Transformer blocks from input to output. -/
  blocks : List (TransformerBlock d)

/-- The width $d$ of a Transformer network. -/
def TransformerNetwork.width {d : ℕ} (_tf : TransformerNetwork d) : ℕ := d

/-- The depth (number of Transformer blocks) of a Transformer network. -/
def TransformerNetwork.depth {d : ℕ} (tf : TransformerNetwork d) : ℕ :=
  tf.blocks.length

/-- Predicate stating that every attention layer in the Transformer network has a single attention
head ($h = 1$). -/
def TransformerNetwork.IsSingleHead {d : ℕ} (tf : TransformerNetwork d) : Prop :=
  ∀ tb ∈ tf.blocks, tb.attn.h = 1

/-- Predicate stating that every block in the Transformer network uses the identity attention layer,
so the network acts purely column-wise via its feed-forward sublayers. -/
def TransformerNetwork.IsPureFF {d : ℕ} (tf : TransformerNetwork d) : Prop :=
  ∀ tb ∈ tf.blocks, tb.attn = AttentionLayer.id d

/-- Predicate stating that every block in the Transformer network has feed-forward hidden dimension
$r \le d$ and attention projection dimension $m \le d$. This rules out smuggling hidden width into
the internal dimensions of individual layers. -/
def TransformerNetwork.HasBoundedHiddenDim {d : ℕ} (tf : TransformerNetwork d) : Prop :=
  ∀ tb ∈ tf.blocks, tb.ff.r ≤ d ∧ tb.attn.m ≤ d

/-- Predicate stating that at most one block in the Transformer network has a non-identity
attention sublayer. -/
def TransformerNetwork.HasAtMostOneAttnLayer {d : ℕ} (tf : TransformerNetwork d) : Prop :=
  ∃ i : ℕ, ∀ (j : ℕ) (hj : j < tf.blocks.length), j ≠ i →
    (tf.blocks[j]'hj).attn = AttentionLayer.id d

/-- Total scalar parameter count of a Transformer network of width $d$. -/
def TransformerNetwork.paramCount {d : ℕ} (tf : TransformerNetwork d) : ℕ :=
  (tf.blocks.map TransformerBlock.paramCount).sum

/-- Matrix evaluation of a Transformer network on $\boldsymbol{X} \in \mathbb{R}^{d \times n}$. -/
def TransformerNetwork.eval {d n : ℕ} (tf : TransformerNetwork d)
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  tf.blocks.foldl (fun Y tb ↦ tb.eval Y) X

/-- Column-wise evaluation of a pure-feed-forward Transformer network on a single column vector
$\boldsymbol{x} \in \mathbb{R}^d$. -/
def TransformerNetwork.evalCol {d : ℕ} (tf : TransformerNetwork d)
    (x : Fin d → ℝ) : Fin d → ℝ :=
  tf.blocks.foldl (fun y tb ↦ tb.ff.evalCol y) x

/-- Sequential composition of two Transformer networks of width $d$ (`tf₁` followed by `tf₂`). -/
def TransformerNetwork.comp {d : ℕ} (tf₁ tf₂ : TransformerNetwork d) :
    TransformerNetwork d where
  blocks := tf₁.blocks ++ tf₂.blocks

/-- Scalar evaluation of a width-$d$ Transformer network on an input matrix
$\boldsymbol{X} \in \mathbb{R}^{d_0 \times n}$ by zero-padding $\boldsymbol{X}$ to
$\mathbb{R}^{d \times (n + 1)}$ and reading the $(0, n + 1)$ entry of the output. -/
def TransformerNetwork.evalPadded {d d₀ n : ℕ} (tf : TransformerNetwork d)
    (X : Matrix (Fin d₀) (Fin n) ℝ) : ℝ :=
  if h : 0 < d then
    (tf.eval (padMatrix d X)) ⟨0, h⟩ (Fin.last n)
  else 0

theorem TransformerNetwork.width_def {d : ℕ} (tf : TransformerNetwork d) : tf.width = d := by rfl

theorem TransformerNetwork.depth_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.depth = tf.blocks.length := by rfl

theorem TransformerNetwork.isSingleHead_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.IsSingleHead ↔ ∀ tb ∈ tf.blocks, tb.attn.h = 1 := by rfl

theorem TransformerNetwork.isPureFF_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.IsPureFF ↔ ∀ tb ∈ tf.blocks, tb.attn = AttentionLayer.id d := by rfl

theorem TransformerNetwork.hasBoundedHiddenDim_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.HasBoundedHiddenDim ↔ ∀ tb ∈ tf.blocks, tb.ff.r ≤ d ∧ tb.attn.m ≤ d := by rfl

theorem TransformerNetwork.hasAtMostOneAttnLayer_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.HasAtMostOneAttnLayer ↔
      ∃ i : ℕ, ∀ (j : ℕ) (hj : j < tf.blocks.length), j ≠ i →
        (tf.blocks[j]'hj).attn = AttentionLayer.id d := by rfl

theorem TransformerNetwork.paramCount_def {d : ℕ} (tf : TransformerNetwork d) :
    tf.paramCount = (tf.blocks.map TransformerBlock.paramCount).sum := by rfl

theorem TransformerNetwork.eval_def {d n : ℕ} (tf : TransformerNetwork d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    tf.eval X = tf.blocks.foldl (fun Y tb ↦ tb.eval Y) X := by rfl

theorem TransformerNetwork.evalCol_def {d : ℕ} (tf : TransformerNetwork d) (x : Fin d → ℝ) :
    tf.evalCol x = tf.blocks.foldl (fun y tb ↦ tb.ff.evalCol y) x := by rfl

@[simp]
theorem TransformerNetwork.eval_nil {d n : ℕ} (X : Matrix (Fin d) (Fin n) ℝ) :
    (TransformerNetwork.mk ([] : List (TransformerBlock d))).eval X = X := by rfl

@[simp]
theorem TransformerNetwork.eval_cons {d n : ℕ} (tb : TransformerBlock d)
    (tbs : List (TransformerBlock d)) (X : Matrix (Fin d) (Fin n) ℝ) :
    (TransformerNetwork.mk (tb :: tbs)).eval X =
      (TransformerNetwork.mk tbs).eval (tb.eval X) := by rfl

@[simp]
theorem TransformerNetwork.evalCol_nil {d : ℕ} (x : Fin d → ℝ) :
    (TransformerNetwork.mk ([] : List (TransformerBlock d))).evalCol x = x := by rfl

@[simp]
theorem TransformerNetwork.evalCol_cons {d : ℕ} (tb : TransformerBlock d)
    (tbs : List (TransformerBlock d)) (x : Fin d → ℝ) :
    (TransformerNetwork.mk (tb :: tbs)).evalCol x =
      (TransformerNetwork.mk tbs).evalCol (tb.ff.evalCol x) := by rfl

@[simp]
theorem TransformerNetwork.comp_eval {d n : ℕ} (tf₁ tf₂ : TransformerNetwork d)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    (tf₁.comp tf₂).eval X = tf₂.eval (tf₁.eval X) := by
  simp [TransformerNetwork.comp, TransformerNetwork.eval, List.foldl_append]

@[simp]
theorem TransformerNetwork.comp_evalCol {d : ℕ} (tf₁ tf₂ : TransformerNetwork d) (x : Fin d → ℝ) :
    (tf₁.comp tf₂).evalCol x = tf₂.evalCol (tf₁.evalCol x) := by
  simp [TransformerNetwork.comp, TransformerNetwork.evalCol, List.foldl_append]

@[simp]
theorem TransformerNetwork.comp_depth {d : ℕ} (tf₁ tf₂ : TransformerNetwork d) :
    (tf₁.comp tf₂).depth = tf₁.depth + tf₂.depth := by
  simp [TransformerNetwork.comp, TransformerNetwork.depth]

@[simp]
theorem TransformerNetwork.comp_paramCount {d : ℕ} (tf₁ tf₂ : TransformerNetwork d) :
    (tf₁.comp tf₂).paramCount = tf₁.paramCount + tf₂.paramCount := by
  simp [TransformerNetwork.comp, TransformerNetwork.paramCount, List.map_append, List.sum_append]

theorem TransformerNetwork.IsSingleHead.comp {d : ℕ} {tf₁ tf₂ : TransformerNetwork d}
    (h₁ : tf₁.IsSingleHead) (h₂ : tf₂.IsSingleHead) : (tf₁.comp tf₂).IsSingleHead := by
  intro tb htb
  rw [TransformerNetwork.comp, List.mem_append] at htb
  rcases htb with htb | htb
  · exact h₁ tb htb
  · exact h₂ tb htb

theorem TransformerNetwork.IsPureFF.comp {d : ℕ} {tf₁ tf₂ : TransformerNetwork d}
    (h₁ : tf₁.IsPureFF) (h₂ : tf₂.IsPureFF) : (tf₁.comp tf₂).IsPureFF := by
  intro tb htb
  rw [TransformerNetwork.comp, List.mem_append] at htb
  rcases htb with htb | htb
  · exact h₁ tb htb
  · exact h₂ tb htb

theorem TransformerNetwork.HasBoundedHiddenDim.comp {d : ℕ} {tf₁ tf₂ : TransformerNetwork d}
    (h₁ : tf₁.HasBoundedHiddenDim) (h₂ : tf₂.HasBoundedHiddenDim) :
    (tf₁.comp tf₂).HasBoundedHiddenDim := by
  intro tb htb
  rw [TransformerNetwork.comp, List.mem_append] at htb
  rcases htb with htb | htb
  · exact h₁ tb htb
  · exact h₂ tb htb

theorem TransformerNetwork.IsPureFF.isSingleHead {d : ℕ} {tf : TransformerNetwork d}
    (h : tf.IsPureFF) : tf.IsSingleHead := by
  intro tb htb; rw [h tb htb]; rfl

theorem TransformerNetwork.IsPureFF.hasAtMostOneAttnLayer {d : ℕ} {tf : TransformerNetwork d}
    (h : tf.IsPureFF) : tf.HasAtMostOneAttnLayer :=
  ⟨tf.blocks.length, fun j hj _ ↦ h (tf.blocks[j]'hj) (List.getElem_mem hj)⟩

theorem TransformerNetwork.IsPureFF.comp_hasAtMostOneAttnLayer {d : ℕ}
    {tf₁ tf₂ : TransformerNetwork d} (h₁ : tf₁.IsPureFF) (h₂ : tf₂.HasAtMostOneAttnLayer) :
    (tf₁.comp tf₂).HasAtMostOneAttnLayer := by
  rcases h₂ with ⟨i, hi⟩
  refine ⟨tf₁.blocks.length + i, fun j hj hne ↦ ?_⟩
  simp only [TransformerNetwork.comp] at hj ⊢
  by_cases hlt : j < tf₁.blocks.length
  · rw [List.getElem_append_left hlt]
    exact h₁ (tf₁.blocks[j]'hlt) (List.getElem_mem hlt)
  · have hge : tf₁.blocks.length ≤ j := Nat.not_lt.mp hlt
    rw [List.getElem_append_right hge]
    have hj₂ : j - tf₁.blocks.length < tf₂.blocks.length := by
      rw [List.length_append] at hj; omega
    exact hi (j - tf₁.blocks.length) hj₂ (by omega)

theorem TransformerNetwork.HasAtMostOneAttnLayer.comp_isPureFF {d : ℕ}
    {tf₁ tf₂ : TransformerNetwork d} (h₁ : tf₁.HasAtMostOneAttnLayer) (h₂ : tf₂.IsPureFF) :
    (tf₁.comp tf₂).HasAtMostOneAttnLayer := by
  rcases h₁ with ⟨i, hi⟩
  refine ⟨i, fun j hj hne ↦ ?_⟩
  simp only [TransformerNetwork.comp] at hj ⊢
  by_cases hlt : j < tf₁.blocks.length
  · rw [List.getElem_append_left hlt]
    exact hi j hlt hne
  · have hge : tf₁.blocks.length ≤ j := Nat.not_lt.mp hlt
    rw [List.getElem_append_right hge]
    have hj₂ : j - tf₁.blocks.length < tf₂.blocks.length := by
      rw [List.length_append] at hj; omega
    exact h₂ (tf₂.blocks[j - tf₁.blocks.length]'hj₂) (List.getElem_mem hj₂)

/-- Every single-head Transformer network of width $d$ with bounded hidden dimensions ($r \le d$,
$m \le d$ in every block) has at most $\mathrm{depth} \cdot (6 d^2 + 2 d)$ scalar parameters,
independent of the input column size $n$. -/
theorem TransformerNetwork.paramCount_le_of_hasBoundedHiddenDim {d : ℕ}
    {tf : TransformerNetwork d} (hHead : tf.IsSingleHead) (hDim : tf.HasBoundedHiddenDim) :
    tf.paramCount ≤ tf.depth * (6 * d ^ 2 + 2 * d) := by
  obtain ⟨blocks⟩ := tf
  induction blocks with
  | nil => simp [TransformerNetwork.paramCount, TransformerNetwork.depth]
  | cons tb tbs ih =>
    have hHead_tb : tb.attn.h = 1 := hHead tb List.mem_cons_self
    have hDim_tb : tb.ff.r ≤ d ∧ tb.attn.m ≤ d := hDim tb List.mem_cons_self
    have hHead_tbs : (TransformerNetwork.mk tbs).IsSingleHead :=
      fun b hb ↦ hHead b (List.mem_cons_of_mem tb hb)
    have hDim_tbs : (TransformerNetwork.mk tbs).HasBoundedHiddenDim :=
      fun b hb ↦ hDim b (List.mem_cons_of_mem tb hb)
    have htb : tb.paramCount ≤ 6 * d ^ 2 + 2 * d := by
      rw [TransformerBlock.paramCount_def, AttentionLayer.paramCount_def,
        FeedForwardLayer.paramCount_def, hHead_tb, one_mul]
      have hm : 4 * d * tb.attn.m ≤ 4 * d * d :=
        Nat.mul_le_mul_left (4 * d) hDim_tb.2
      have hr : 2 * d * tb.ff.r ≤ 2 * d * d :=
        Nat.mul_le_mul_left (2 * d) hDim_tb.1
      have hr' : tb.ff.r ≤ d := hDim_tb.1
      have hsq : d ^ 2 = d * d := sq d
      nlinarith
    have iht := ih hHead_tbs hDim_tbs
    simp only [TransformerNetwork.paramCount, TransformerNetwork.depth, List.map_cons,
      List.sum_cons, List.length_cons] at iht ⊢
    nlinarith

/-- A pure-feed-forward Transformer network acts independently on each column of its input matrix
via `evalCol`. -/
theorem TransformerNetwork.matrixCol_eval_of_isPureFF {d n : ℕ} {tf : TransformerNetwork d}
    (h : tf.IsPureFF) (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin n) :
    matrixCol (tf.eval X) j = tf.evalCol (matrixCol X j) := by
  obtain ⟨blocks⟩ := tf
  induction blocks generalizing X with
  | nil => rfl
  | cons tb tbs ih =>
    have htb : tb.attn = AttentionLayer.id d := h tb List.mem_cons_self
    have htbs : (TransformerNetwork.mk tbs).IsPureFF :=
      fun b hb ↦ h b (List.mem_cons_of_mem tb hb)
    simp only [TransformerNetwork.eval_cons, TransformerNetwork.evalCol_cons]
    rw [ih (tb.eval X) htbs]
    have hcol : matrixCol (tb.eval X) j = tb.ff.evalCol (matrixCol X j) := by
      simp [TransformerBlock.eval, htb]
    rw [hcol]

theorem TransformerNetwork.evalPadded_eq {d d₀ n : ℕ} (tf : TransformerNetwork d)
    (X : Matrix (Fin d₀) (Fin n) ℝ) (hd : 0 < d) :
    tf.evalPadded X = (tf.eval (padMatrix d X)) ⟨0, hd⟩ (Fin.last n) := by
  simp [TransformerNetwork.evalPadded, hd]

/-! ## Section 4: Signed Approximation Error Notation -/

/-- The signed approximation error $\mathcal{E}_{\mathcal{T}}(f(x)) = \mathcal{T}(x) - f(x)$ of a
target function $f$ by an approximator $\mathcal{T}$ at input $x$. -/
def signedError {α : Type*} (T f : α → ℝ) (x : α) : ℝ := T x - f x

@[simp]
theorem signedError_apply {α : Type*} (T f : α → ℝ) (x : α) :
    signedError T f x = T x - f x := by rfl

theorem add_signedError {α : Type*} (T f : α → ℝ) (x : α) :
    f x + signedError T f x = T x := by simp [signedError]

end Papers.arxiv_2502_11467

end
