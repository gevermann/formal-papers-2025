module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama,
   "Kullback-Leibler Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second
   Law", arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2508_19894.LyapunovPotential

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.Kernel.Matrix.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Image Replication via Discrete Gaussian Convolution

Formalizes Section 2.1 (`\label{subsec:image}`) and Appendix B (`\label{app:sim-gaussian}`) of
Tatsuaki Tsuruyama (`arXiv:2508.19894v2`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.19894».gaussianKernel2D`,
  `Papers.«arxiv-2508.19894».summable_gaussianKernel2D`:
  the 2D discrete Gaussian kernel $G_\sigma(u,v) = \frac{1}{2\pi\sigma^2}
  \exp(-(u^2+v^2)/(2\sigma^2))$ (`\label{eq:gauss-kernel}`) and its summability on
  $\mathbb{Z}^2$.
* `Papers.«arxiv-2508.19894».imageConv`,
  `Papers.«arxiv-2508.19894».blockwiseImageConv`:
  global discrete Gaussian convolution $(I \ast G_\sigma)$ (`\label{eq:image-conv}`) and
  blockwise restricted convolution $(I \ast_j G_\sigma)$ (`\label{eq:blockwise-conv}`).
* `Papers.«arxiv-2508.19894».reflectCoord`,
  `Papers.«arxiv-2508.19894».reflectedGaussian1D`,
  `Papers.«arxiv-2508.19894».globalGaussianKernel`,
  `Papers.«arxiv-2508.19894».blockGaussianKernel`,
  `Papers.«arxiv-2508.19894».rectBlockGaussianKernel`:
  half-sample reflective boundary folding (`mode="reflect"` in Appendix B), 1D and 2D normalized
  reflected Gaussian Markov kernels in the ergodic (global) and non-ergodic (blockwise and
  independent rectangular-block) regimes, proved primitive with uniform stationary distributions
  (`invariant_uniformPixelMeasure`, `invariant_uniformBlockMeasure`,
  `invariant_uniformRectBlockMeasure`).
* `Papers.«arxiv-2508.19894».kldPotential_globalGaussian_eq`,
  `Papers.«arxiv-2508.19894».kldPotential_blockGaussian_eq`,
  `Papers.«arxiv-2508.19894».kldPotential_rectBlockGaussian_eq`,
  `Papers.«arxiv-2508.19894».kldPotential_globalGaussian_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_globalGaussian_trajectory_zero`,
  `Papers.«arxiv-2508.19894».kldPotential_blockGaussian_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_blockGaussian_trajectory_zero`,
  `Papers.«arxiv-2508.19894».kldPotential_rectBlockGaussian_trajectory_antitone`,
  `Papers.«arxiv-2508.19894».tendsto_kldPotential_rectBlockGaussian_trajectory_zero`:
  exact uniform-reference formulas for $V(p_n)$ in the ergodic and non-ergodic blockwise regimes,
  Lyapunov monotonicity, and convergence $V(p_n) \to 0$.
* `Papers.«arxiv-2508.19894».rectBlockTiling`,
  `Papers.«arxiv-2508.19894».fig1BlockTiling`,
  `Papers.«arxiv-2508.19894».pmfShannonEntropyBits`,
  `Papers.«arxiv-2508.19894».pmfCrossEntropyBits`,
  `Papers.«arxiv-2508.19894».discreteKLDivBits`,
  `Papers.«arxiv-2508.19894».pmfCrossEntropyBits_eq_add_discreteKLDivBits`:
  contiguous $B_x \times B_y$ rectangular block tiling ($4 \times 4$ of $64 \times 64$ blocks on
  $256 \times 256$), recorded metrics $H$, $H_\times$, $D_{\mathrm{KL}}$ in nats and bits, and
  the bit-valued cross-entropy decomposition $H(p, q) = H(p) + D_{\mathrm{KL}}(p \| q)$.

## Source correspondence

* `iopjournal-template.tex` (v2), Section 2.1 (`\label{subsec:image}`, `\label{eq:gauss-kernel}`,
  `\label{eq:image-conv}`, `\label{eq:image-update}`, `\label{eq:H-image}`,
  `\label{eq:Hcross-image}`, `\label{eq:KL-image}`, `\label{eq:V-image}`).
* `iopjournal-template.tex` (v2), Appendix B (`\label{app:sim-gaussian}`, `mode="reflect"` Gaussian
  smoothing, $B_x \times B_y$ rectangular tiling, bits conversion, ergodic vs. non-ergodic uniform
  potential formulas).
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped ENNReal NNReal BigOperators Topology

/-- Convert a real-valued row-stochastic matrix into an `ℝ≥0` row-stochastic matrix. -/
noncomputable def realRowStochasticToNNReal {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α) : Matrix.rowStochastic ℝ≥0 α :=
  ⟨Matrix.of fun i j ↦ Real.toNNReal (M i j), by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun _ _ ↦ bot_le, fun i ↦ ?_⟩
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Matrix.of_apply]
    have hnonneg : ∀ j : α, (Real.toNNReal (M i j) : ℝ) = M i j := fun j ↦
      Real.coe_toNNReal _ ((Matrix.mem_rowStochastic.mp hM).1 i j)
    simp_rw [hnonneg]
    exact Matrix.sum_row_of_mem_rowStochastic hM i⟩

/-- Entrywise `ℝ≥0` value of `realRowStochasticToNNReal M hM`. -/
@[simp]
lemma realRowStochasticToNNReal_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α) (i j : α) :
    (realRowStochasticToNNReal M hM).val i j = Real.toNNReal (M i j) := rfl

/-- Coercion to `ℝ` of `realRowStochasticToNNReal M hM` recovers `M`. -/
lemma realRowStochasticToNNReal_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (hM : M ∈ Matrix.rowStochastic ℝ α) (i j : α) :
    ((realRowStochasticToNNReal M hM).val i j : ℝ) = M i j := by
  simp only [realRowStochasticToNNReal, Matrix.of_apply]
  exact Real.coe_toNNReal _ ((Matrix.mem_rowStochastic.mp hM).1 i j)

private lemma toKernel_toMatrix_eq {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (κ : Kernel α α) [IsMarkovKernel κ] :
    Matrix.rowStochastic.toKernel ⟨κ.toMatrix, Kernel.toMatrix_mem_rowStochastic κ⟩ = κ := by
  have hsub : (⟨κ.toMatrix, Kernel.toMatrix_mem_rowStochastic κ⟩ : Matrix.rowStochastic ℝ≥0 α) =
      Kernel.rowStochasticEquiv.symm ⟨κ, inferInstance⟩ :=
    Subtype.ext (Kernel.rowStochasticEquiv_symm_apply ⟨κ, inferInstance⟩).symm
  rw [hsub, ← Kernel.rowStochasticEquiv_apply, Equiv.apply_symm_apply]

section DiscreteGaussianKernel

/-- Normalized 2D discrete Gaussian kernel on $\mathbb{Z}^2$:
$$G_\sigma(u,v) := \frac{1}{2\pi\sigma^2}\exp\!\left(-\frac{u^2+v^2}{2\sigma^2}\right).$$ -/
noncomputable def gaussianKernel2D (σ : ℝ) (u v : ℤ) : ℝ :=
  (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / (2 * σ ^ 2))

/-- Nonnegativity of $G_\sigma(u,v)$ for $\sigma > 0$. -/
lemma gaussianKernel2D_nonneg {σ : ℝ} (hσ : 0 < σ) (u v : ℤ) :
    0 ≤ gaussianKernel2D σ u v := by
  unfold gaussianKernel2D
  positivity

/-- Strict positivity of $G_\sigma(u,v)$ for $\sigma > 0$. -/
lemma gaussianKernel2D_pos {σ : ℝ} (hσ : 0 < σ) (u v : ℤ) :
    0 < gaussianKernel2D σ u v := by
  unfold gaussianKernel2D
  positivity

/-- Reflection symmetry $G_\sigma(-u,-v) = G_\sigma(u,v)$ of the 2D Gaussian kernel. -/
lemma gaussianKernel2D_symm (σ : ℝ) (u v : ℤ) :
    gaussianKernel2D σ (-u) (-v) = gaussianKernel2D σ u v := by
  unfold gaussianKernel2D
  push_cast
  ring_nf

private lemma summable_exp_neg_nat_sq_div {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ 2 / c) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-1 / c)) ^ n := by
    refine summable_geometric_of_lt_one (Real.exp_nonneg _) ?_
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by norm_num) hc
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun n ↦ ?_) hgeom
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      nlinarith
  have hdiv : -(n : ℝ) ^ 2 / c ≤ -(n : ℝ) / c :=
    div_le_div_of_nonneg_right (by linarith) hc.le
  calc -(n : ℝ) ^ 2 / c ≤ -(n : ℝ) / c := hdiv
    _ = (n : ℝ) * (-1 / c) := by ring

/-- 1D Gaussian weights $\exp(-u^2 / c)$ are summable over $\mathbb{Z}$ for $c > 0$. -/
theorem summable_exp_neg_int_sq_div {c : ℝ} (hc : 0 < c) :
    Summable fun u : ℤ ↦ Real.exp (-(u : ℝ) ^ 2 / c) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨summable_exp_neg_nat_sq_div hc, ?_⟩
  convert summable_exp_neg_nat_sq_div hc using 1
  ext n
  push_cast
  ring_nf

/-- Summability of the 2D discrete Gaussian kernel $G_\sigma(u,v)$ over $(u,v) \in \mathbb{Z}^2$
for any $\sigma > 0$. -/
theorem summable_gaussianKernel2D {σ : ℝ} (hσ : 0 < σ) :
    Summable fun p : ℤ × ℤ ↦ gaussianKernel2D σ p.1 p.2 := by
  have hc : 0 < 2 * σ ^ 2 := by positivity
  have h1 := summable_exp_neg_int_sq_div hc
  have hprod : Summable fun p : ℤ × ℤ ↦
      Real.exp (-(p.1 : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(p.2 : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    Summable.mul_of_nonneg h1 h1 (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ Real.exp_nonneg _)
  have hrew : (fun p : ℤ × ℤ ↦ gaussianKernel2D σ p.1 p.2) =
      fun p : ℤ × ℤ ↦ (1 / (2 * Real.pi * σ ^ 2)) *
        (Real.exp (-(p.1 : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(p.2 : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    ext ⟨u, v⟩
    unfold gaussianKernel2D
    rw [← Real.exp_add]
    congr 2
    ring
  rw [hrew]
  exact hprod.mul_left _

/-- Strict positivity of the total mass $\sum_{(u,v) \in \mathbb{Z}^2} G_\sigma(u,v)$ for
$\sigma > 0$. -/
theorem tsum_gaussianKernel2D_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∑' p : ℤ × ℤ, gaussianKernel2D σ p.1 p.2 :=
  (summable_gaussianKernel2D hσ).tsum_pos (fun p ↦ gaussianKernel2D_nonneg hσ p.1 p.2) (0, 0)
    (gaussianKernel2D_pos hσ 0 0)

/-- Global discrete Gaussian convolution on $\mathbb{Z}^2$:
$$(I \ast G_\sigma)(x,y) := \sum_{u,v \in \mathbb{Z}} I(x-u, y-v)\, G_\sigma(u,v).$$ -/
noncomputable def imageConv (I : ℤ × ℤ → ℝ) (σ : ℝ) (x y : ℤ) : ℝ :=
  ∑' p : ℤ × ℤ, I (x - p.1, y - p.2) * gaussianKernel2D σ p.1 p.2

/-- Blockwise discrete Gaussian convolution restricted to block $\mathcal{B}_j$:
$$(I \ast_j G_\sigma)(x,y) := \sum_{\substack{u,v \in \mathbb{Z}\\ (x-u,y-v) \in \mathcal{B}_j}}
I(x-u,y-v)\, G_\sigma(u,v).$$ -/
noncomputable def blockwiseImageConv {J : Type*} [DecidableEq J] (block : ℤ × ℤ → J)
    (I : ℤ × ℤ → ℝ) (σ : ℝ) (x y : ℤ) : ℝ :=
  ∑' p : ℤ × ℤ, if block (x - p.1, y - p.2) = block (x, y) then
    I (x - p.1, y - p.2) * gaussianKernel2D σ p.1 p.2
  else 0

/-- Summability of the global convolution series for bounded nonnegative images
$I : \mathbb{Z}^2 \to [0, 1]$. -/
theorem summable_imageConv {I : ℤ × ℤ → ℝ} (hI0 : ∀ z, 0 ≤ I z) (hI1 : ∀ z, I z ≤ 1)
    {σ : ℝ} (hσ : 0 < σ) (x y : ℤ) :
    Summable fun p : ℤ × ℤ ↦ I (x - p.1, y - p.2) * gaussianKernel2D σ p.1 p.2 := by
  refine Summable.of_nonneg_of_le
    (fun p ↦ mul_nonneg (hI0 _) (gaussianKernel2D_nonneg hσ p.1 p.2))
    (fun p ↦ ?_) (summable_gaussianKernel2D hσ)
  simpa using mul_le_mul_of_nonneg_right (hI1 (x - p.1, y - p.2))
    (gaussianKernel2D_nonneg hσ p.1 p.2)

/-- Summability of the blockwise restricted convolution series for bounded nonnegative images
$I : \mathbb{Z}^2 \to [0, 1]$. -/
theorem summable_blockwiseImageConv {J : Type*} [DecidableEq J] (block : ℤ × ℤ → J)
    {I : ℤ × ℤ → ℝ} (hI0 : ∀ z, 0 ≤ I z) (hI1 : ∀ z, I z ≤ 1) {σ : ℝ} (hσ : 0 < σ) (x y : ℤ) :
    Summable fun p : ℤ × ℤ ↦ if block (x - p.1, y - p.2) = block (x, y) then
      I (x - p.1, y - p.2) * gaussianKernel2D σ p.1 p.2 else 0 := by
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_)
    (summable_imageConv hI0 hI1 hσ x y)
  · split_ifs
    · exact mul_nonneg (hI0 _) (gaussianKernel2D_nonneg hσ p.1 p.2)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact mul_nonneg (hI0 _) (gaussianKernel2D_nonneg hσ p.1 p.2)

/-- Blockwise Gaussian convolution is bounded above by global Gaussian convolution for nonnegative
images $I : \mathbb{Z}^2 \to [0, 1]$. -/
theorem blockwiseImageConv_le_imageConv {J : Type*} [DecidableEq J] (block : ℤ × ℤ → J)
    {I : ℤ × ℤ → ℝ} (hI0 : ∀ z, 0 ≤ I z) (hI1 : ∀ z, I z ≤ 1) {σ : ℝ} (hσ : 0 < σ) (x y : ℤ) :
    blockwiseImageConv block I σ x y ≤ imageConv I σ x y := by
  refine (summable_blockwiseImageConv block hI0 hI1 hσ x y).tsum_le_tsum
    (fun p ↦ ?_) (summable_imageConv hI0 hI1 hσ x y)
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (hI0 _) (gaussianKernel2D_nonneg hσ p.1 p.2)

end DiscreteGaussianKernel

section FiniteGridGaussianChannels

/-- Finite $H \times W$ pixel grid (`Fin H × Fin W`). -/
abbrev PixelGrid (H W : ℕ) : Type := Fin H × Fin W

/-- Contiguous $B_x \times B_y$ rectangular block tiling of a $(B_x \cdot S_x) \times
(B_y \cdot S_y)$ pixel grid into rectangular blocks of size $S_x \times S_y$. -/
def rectBlockTiling (Bx By Sx Sy : ℕ)
    (x : PixelGrid (Bx * Sx) (By * Sy)) : Fin Bx × Fin By :=
  (⟨x.1.1 / Sx, Nat.div_lt_of_lt_mul (by linarith [x.1.2])⟩,
   ⟨x.2.1 / Sy, Nat.div_lt_of_lt_mul (by linarith [x.2.2])⟩)

/-- Local pixel coordinate inside its $S_x \times S_y$ rectangular block. -/
def rectLocalCoord (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    (x : PixelGrid (Bx * Sx) (By * Sy)) : PixelGrid Sx Sy :=
  (⟨x.1.1 % Sx, Nat.mod_lt _ (NeZero.pos Sx)⟩,
   ⟨x.2.1 % Sy, Nat.mod_lt _ (NeZero.pos Sy)⟩)

/-- Equivalence between `BlockState (rectBlockTiling Bx By Sx Sy) b` and the local $S_x \times S_y$
pixel grid `PixelGrid Sx Sy`. -/
def rectBlockStateEquiv (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] (b : Fin Bx × Fin By) :
    BlockState (rectBlockTiling Bx By Sx Sy) b ≃ PixelGrid Sx Sy where
  toFun u := rectLocalCoord Bx By Sx Sy u.1
  invFun p :=
    ⟨(⟨b.1.1 * Sx + p.1.1, by
        have hb : b.1.1 + 1 ≤ Bx := b.1.2
        have hp : p.1.1 < Sx := p.1.2
        nlinarith⟩,
      ⟨b.2.1 * Sy + p.2.1, by
        have hb : b.2.1 + 1 ≤ By := b.2.2
        have hp : p.2.1 < Sy := p.2.2
        nlinarith⟩), by
      have hSx : 0 < Sx := NeZero.pos Sx
      have hSy : 0 < Sy := NeZero.pos Sy
      ext <;> dsimp only [rectBlockTiling]
      · rw [mul_comm b.1.1 Sx, Nat.mul_add_div hSx, Nat.div_eq_of_lt p.1.2, add_zero]
      · rw [mul_comm b.2.1 Sy, Nat.mul_add_div hSy, Nat.div_eq_of_lt p.2.2, add_zero]⟩
  left_inv u := by
    rcases u with ⟨⟨i, j⟩, hu⟩
    have hi : i.1 / Sx = b.1.1 := congrArg (fun p : Fin Bx × Fin By ↦ p.1.1) hu
    have hj : j.1 / Sy = b.2.1 := congrArg (fun p : Fin Bx × Fin By ↦ p.2.1) hu
    ext <;> dsimp only [rectLocalCoord]
    · rw [← hi, mul_comm (i.1 / Sx) Sx, Nat.div_add_mod]
    · rw [← hj, mul_comm (j.1 / Sy) Sy, Nat.div_add_mod]
  right_inv p := by
    have hSx : 0 < Sx := NeZero.pos Sx
    have hSy : 0 < Sy := NeZero.pos Sy
    ext <;> dsimp only [rectLocalCoord]
    · rw [mul_comm b.1.1 Sx, Nat.mul_add_mod, Nat.mod_eq_of_lt p.1.2]
    · rw [mul_comm b.2.1 Sy, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Every block of `rectBlockTiling Bx By Sx Sy` is nonempty when $S_x, S_y > 0$. -/
theorem surjective_rectBlockTiling (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] :
    Function.Surjective (rectBlockTiling Bx By Sx Sy) := fun b ↦
  ⟨((rectBlockStateEquiv Bx By Sx Sy b).symm (0, 0)).1,
   ((rectBlockStateEquiv Bx By Sx Sy b).symm (0, 0)).2⟩

/-- The $4 \times 4$ contiguous rectangular tiling of a $256 \times 256$ pixel grid into
$64 \times 64$ blocks (`(i, j) ↦ (i / 64, j / 64)`). -/
def fig1BlockTiling (x : PixelGrid 256 256) : Fin 4 × Fin 4 :=
  (⟨x.1.1 / 64, by omega⟩, ⟨x.2.1 / 64, by omega⟩)

/-- Surjectivity of `fig1BlockTiling` onto all $16$ blocks of size $64 \times 64$. -/
theorem surjective_fig1BlockTiling : Function.Surjective fig1BlockTiling := by
  rintro ⟨bi, bj⟩
  refine ⟨(⟨bi.1 * 64, by omega⟩, ⟨bj.1 * 64, by omega⟩), ?_⟩
  ext <;> dsimp only [fig1BlockTiling] <;> omega

/-- Half-sample symmetric boundary reflection `mode="reflect"` folding $\mathbb{Z}$ onto `Fin L`
(`d c b a | a b c d | d c b a`, matching `scipy.ndimage.gaussian_filter(..., mode="reflect")`). -/
def reflectCoord (L : ℕ) [NeZero L] (k : ℤ) : Fin L :=
  let m : ℕ := (k % (2 * (L : ℤ))).toNat
  if hm : m < L then ⟨m, hm⟩
  else ⟨2 * L - 1 - m, by
    have hL : 0 < L := NeZero.pos L
    have h2L : (0 : ℤ) < 2 * (L : ℤ) := by omega
    have hmod_nn : 0 ≤ k % (2 * (L : ℤ)) := Int.emod_nonneg k (ne_of_gt h2L)
    have hmod_lt : k % (2 * (L : ℤ)) < 2 * (L : ℤ) := Int.emod_lt_of_pos k h2L
    have hm_lt : m < 2 * L := by
      dsimp only [m]
      omega
    omega⟩

/-- On in-bounds indices `x : Fin L`, `reflectCoord L x = x`. -/
@[simp]
lemma reflectCoord_coe {L : ℕ} [NeZero L] (x : Fin L) :
    reflectCoord L (x : ℤ) = x := by
  unfold reflectCoord
  have hx_lt2 : (x : ℤ) < 2 * (L : ℤ) := by omega
  have hmod : (x : ℤ) % (2 * (L : ℤ)) = (x : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg x.1) hx_lt2
  simp only [hmod, Int.toNat_natCast, x.2, ↓reduceDIte, Fin.eta]

private lemma reflectCoord_eq_of_emod_eq {L : ℕ} [NeZero L] {k₁ k₂ : ℤ}
    (h : k₁ % (2 * (L : ℤ)) = k₂ % (2 * (L : ℤ))) :
    reflectCoord L k₁ = reflectCoord L k₂ := by
  ext
  unfold reflectCoord
  dsimp only
  simp only [h]

/-- Half-sample reflection symmetry across $-1/2$: `reflectCoord L (-1 - k) = reflectCoord L k`. -/
lemma reflectCoord_neg_one_sub {L : ℕ} [NeZero L] (k : ℤ) :
    reflectCoord L (-1 - k) = reflectCoord L k := by
  have hL : 0 < L := NeZero.pos L
  have h2L : (0 : ℤ) < 2 * (L : ℤ) := by omega
  set r : ℤ := k % (2 * (L : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg k (ne_of_gt h2L)
  have hr_lt : r < 2 * (L : ℤ) := Int.emod_lt_of_pos k h2L
  have hmod' : (-1 - k) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - r := by
    have hdiv : 2 * (L : ℤ) * (k / (2 * (L : ℤ))) + r = k := Int.mul_ediv_add_emod k (2 * (L : ℤ))
    have hdvd : (2 * (L : ℤ)) ∣ ((-1 - k) - (2 * (L : ℤ) - 1 - r)) :=
      ⟨-(1 + k / (2 * (L : ℤ))), by linarith⟩
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd),
      Int.emod_eq_of_lt (by omega) (by omega)]
  ext
  unfold reflectCoord
  dsimp only
  split_ifs with h1 h2 <;> simp only <;> omega

/-- Reflection symmetry across the upper boundary $L - 1/2$:
`reflectCoord L (2 * L - 1 - k) = reflectCoord L k`. -/
lemma reflectCoord_two_mul_sub_one_sub {L : ℕ} [NeZero L] (k : ℤ) :
    reflectCoord L (2 * (L : ℤ) - 1 - k) = reflectCoord L k := by
  have hmod : (2 * (L : ℤ) - 1 - k) % (2 * (L : ℤ)) = (-1 - k) % (2 * (L : ℤ)) := by
    have hrew : 2 * (L : ℤ) - 1 - k = (-1 - k) + 1 * (2 * (L : ℤ)) := by ring
    rw [hrew, Int.add_mul_emod_self_right]
  exact (reflectCoord_eq_of_emod_eq hmod).trans (reflectCoord_neg_one_sub k)

private lemma tsum_finset_sum_real {α β : Type*} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ b ∈ s, Summable (f b)) :
    (∑' a : α, ∑ b ∈ s, f b a) = ∑ b ∈ s, ∑' a : α, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hbt ih =>
    have hb : Summable (f b) := hf b (Finset.mem_insert_self b t)
    have ht : ∀ c ∈ t, Summable (f c) := fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have hsum_t : Summable (fun a ↦ ∑ c ∈ t, f c a) := summable_sum ht
    simp_rw [Finset.sum_insert hbt]
    rw [hb.tsum_add hsum_t, ih ht]

/-- 1D unnormalized Gaussian weight $\exp(-u^2 / (2\sigma^2))$. -/
noncomputable def gaussWeight1D (σ : ℝ) (u : ℤ) : ℝ :=
  Real.exp (-(u : ℝ) ^ 2 / (2 * σ ^ 2))

/-- Strict positivity of `gaussWeight1D σ u`. -/
lemma gaussWeight1D_pos (σ : ℝ) (u : ℤ) : 0 < gaussWeight1D σ u := by
  unfold gaussWeight1D; positivity

/-- Even symmetry `gaussWeight1D σ (-u) = gaussWeight1D σ u`. -/
lemma gaussWeight1D_symm (σ : ℝ) (u : ℤ) : gaussWeight1D σ (-u) = gaussWeight1D σ u := by
  unfold gaussWeight1D; push_cast; ring_nf

/-- Summability of `gaussWeight1D σ` over $\mathbb{Z}$ for $\sigma > 0$. -/
lemma summable_gaussWeight1D {σ : ℝ} (hσ : 0 < σ) : Summable (gaussWeight1D σ) :=
  summable_exp_neg_int_sq_div (by positivity)

/-- Strict positivity of $\sum_{u \in \mathbb{Z}} \exp(-u^2/(2\sigma^2))$ for $\sigma > 0$. -/
lemma tsum_gaussWeight1D_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ∑' u : ℤ, gaussWeight1D σ u :=
  (summable_gaussWeight1D hσ).tsum_pos (fun u ↦ (gaussWeight1D_pos σ u).le) 0
    (gaussWeight1D_pos σ 0)

/-- Normalized 1D discrete Gaussian transition matrix on `Fin L` with `mode="reflect"` boundary
folding:
$$K_{L,\sigma}(x, y) := \frac{\sum_{u \in \mathbb{Z} : \mathrm{reflect}_L(x - u) = y}
  \exp(-u^2 / (2\sigma^2))}{\sum_{u \in \mathbb{Z}} \exp(-u^2 / (2\sigma^2))}.$$ -/
noncomputable def reflectedGaussian1D (L : ℕ) [NeZero L] (σ : ℝ) : Matrix (Fin L) (Fin L) ℝ :=
  fun x y ↦
    (∑' u : ℤ, if reflectCoord L ((x : ℤ) - u) = y then gaussWeight1D σ u else 0) /
      (∑' u : ℤ, gaussWeight1D σ u)

private lemma summable_reflectedGaussian1D_num (L : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 < σ)
    (x y : Fin L) :
    Summable fun u : ℤ ↦ if reflectCoord L ((x : ℤ) - u) = y then gaussWeight1D σ u else 0 := by
  refine Summable.of_nonneg_of_le (fun u ↦ ?_) (fun u ↦ ?_) (summable_gaussWeight1D hσ)
  · split_ifs <;> [exact (gaussWeight1D_pos σ u).le; exact le_rfl]
  · split_ifs <;> [exact le_rfl; exact (gaussWeight1D_pos σ u).le]

/-- Every entry of the 1D reflected Gaussian transition matrix is strictly positive for
$\sigma > 0$. -/
theorem reflectedGaussian1D_pos (L : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 < σ) (x y : Fin L) :
    0 < reflectedGaussian1D L σ x y := by
  unfold reflectedGaussian1D
  refine div_pos ?_ (tsum_gaussWeight1D_pos hσ)
  refine (summable_reflectedGaussian1D_num L hσ x y).tsum_pos
    (fun u ↦ by split_ifs <;> [exact (gaussWeight1D_pos σ u).le; exact le_rfl])
    ((x : ℤ) - (y : ℤ)) ?_
  have hr : reflectCoord L ((x : ℤ) - ((x : ℤ) - (y : ℤ))) = y := by
    have hsub : (x : ℤ) - ((x : ℤ) - (y : ℤ)) = (y : ℤ) := by ring
    rw [hsub, reflectCoord_coe]
  rw [ite_eq_left hr]
  exact gaussWeight1D_pos σ _

/-- Exact symmetry $K_{L,\sigma}(x,y) = K_{L,\sigma}(y,x)$ of the 1D `mode="reflect"` Gaussian
transition matrix for $\sigma > 0$. -/
theorem reflectedGaussian1D_symm (L : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 < σ) (x y : Fin L) :
    reflectedGaussian1D L σ x y = reflectedGaussian1D L σ y x := by
  unfold reflectedGaussian1D
  congr 1
  have hL : 0 < L := NeZero.pos L
  have h2L : (0 : ℤ) < 2 * (L : ℤ) := by omega
  have hsplit : ∀ (a b : Fin L) (u : ℤ),
      (if reflectCoord L ((a : ℤ) - u) = b then gaussWeight1D σ u else 0) =
      (if ((a : ℤ) - u) % (2 * (L : ℤ)) = (b : ℤ) then gaussWeight1D σ u else 0) +
      (if ((a : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (b : ℤ) then
        gaussWeight1D σ u else 0) := by
    intro a b u
    have hneq : ((b : ℤ)) ≠ 2 * (L : ℤ) - 1 - (b : ℤ) := by omega
    have hrefl : reflectCoord L ((a : ℤ) - u) = b ↔
        ((a : ℤ) - u) % (2 * (L : ℤ)) = (b : ℤ) ∨
        ((a : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (b : ℤ) := by
      unfold reflectCoord
      set r := ((a : ℤ) - u) % (2 * (L : ℤ))
      have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt h2L)
      have hr_lt : r < 2 * (L : ℤ) := Int.emod_lt_of_pos _ h2L
      dsimp only
      split_ifs with hm <;> simp only [Fin.ext_iff] <;> omega
    by_cases h1 : ((a : ℤ) - u) % (2 * (L : ℤ)) = (b : ℤ)
    · have hnot2 : ((a : ℤ) - u) % (2 * (L : ℤ)) ≠ 2 * (L : ℤ) - 1 - (b : ℤ) := h1 ▸ hneq
      rw [ite_eq_left (hrefl.mpr (Or.inl h1)), ite_eq_left h1, ite_eq_right hnot2, add_zero]
    · by_cases h2 : ((a : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (b : ℤ)
      · rw [ite_eq_left (hrefl.mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
      · have hnot : reflectCoord L ((a : ℤ) - u) ≠ b := fun h ↦ (hrefl.mp h).elim h1 h2
        rw [ite_eq_right hnot, ite_eq_right h1, ite_eq_right h2, add_zero]
  have hsum1 : ∀ (a b : Fin L),
      Summable fun u : ℤ ↦
        if ((a : ℤ) - u) % (2 * (L : ℤ)) = (b : ℤ) then gaussWeight1D σ u else 0 := fun a b ↦
    Summable.of_nonneg_of_le
      (fun u ↦ by split_ifs <;> [exact (gaussWeight1D_pos σ u).le; exact le_rfl])
      (fun u ↦ by split_ifs <;> [exact le_rfl; exact (gaussWeight1D_pos σ u).le])
      (summable_gaussWeight1D hσ)
  have hsum2 : ∀ (a b : Fin L),
      Summable fun u : ℤ ↦
        if ((a : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (b : ℤ) then
          gaussWeight1D σ u else 0 := fun a b ↦
    Summable.of_nonneg_of_le
      (fun u ↦ by split_ifs <;> [exact (gaussWeight1D_pos σ u).le; exact le_rfl])
      (fun u ↦ by split_ifs <;> [exact le_rfl; exact (gaussWeight1D_pos σ u).le])
      (summable_gaussWeight1D hσ)
  simp_rw [hsplit]
  rw [(hsum1 x y).tsum_add (hsum2 x y), (hsum1 y x).tsum_add (hsum2 y x)]
  congr 1
  · rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1
    ext u
    simp only [Equiv.neg_apply, gaussWeight1D_symm]
    have hiff : ((x : ℤ) - -u) % (2 * (L : ℤ)) = (y : ℤ) ↔
        ((y : ℤ) - u) % (2 * (L : ℤ)) = (x : ℤ) := by
      have hy : (y : ℤ) % (2 * (L : ℤ)) = (y : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg y.1) (by omega)
      have hx : (x : ℤ) % (2 * (L : ℤ)) = (x : ℤ) :=
        Int.emod_eq_of_lt (Int.natCast_nonneg x.1) (by omega)
      rw [← hy, ← hx, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by linarith⟩⟩
    by_cases h : ((y : ℤ) - u) % (2 * (L : ℤ)) = (x : ℤ)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  · congr 1
    ext u
    have hiff : ((x : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (y : ℤ) ↔
        ((y : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (x : ℤ) := by
      have hy : (2 * (L : ℤ) - 1 - (y : ℤ)) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (y : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      have hx : (2 * (L : ℤ) - 1 - (x : ℤ)) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (x : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by omega)
      rw [← hy, ← hx, Int.emod_eq_emod_iff_emod_sub_eq_zero,
        Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
        ← Int.dvd_iff_emod_eq_zero]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
    by_cases h : ((y : ℤ) - u) % (2 * (L : ℤ)) = 2 * (L : ℤ) - 1 - (x : ℤ)
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Each row of `reflectedGaussian1D L σ` sums to $1$ for $\sigma > 0$. -/
theorem reflectedGaussian1D_row_sum (L : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 < σ) (x : Fin L) :
    ∑ y : Fin L, reflectedGaussian1D L σ x y = 1 := by
  unfold reflectedGaussian1D
  rw [← Finset.sum_div,
    ← tsum_finset_sum_real Finset.univ _ (fun y _ ↦ summable_reflectedGaussian1D_num L hσ x y)]
  have hpart : ∀ u : ℤ,
      (∑ y : Fin L, if reflectCoord L ((x : ℤ) - u) = y then gaussWeight1D σ u else 0) =
      gaussWeight1D σ u := fun u ↦ by
    simp
  simp_rw [hpart]
  exact div_self (ne_of_gt (tsum_gaussWeight1D_pos hσ))

/-- The 1D `mode="reflect"` Gaussian matrix is row-stochastic for $\sigma > 0$. -/
theorem reflectedGaussian1D_mem_rowStochastic (L : ℕ) [NeZero L] {σ : ℝ} (hσ : 0 < σ) :
    reflectedGaussian1D L σ ∈ Matrix.rowStochastic ℝ (Fin L) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ (reflectedGaussian1D_pos L hσ x y).le, funext fun x ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
  exact reflectedGaussian1D_row_sum L hσ x

/-- Global (ergodic) 2D `mode="reflect"` Gaussian transition matrix on `PixelGrid H W`:
$$M_\sigma((i,j), (i',j')) = K_{H,\sigma}(i, i') \cdot K_{W,\sigma}(j, j').$$ -/
noncomputable def globalGaussianMatrix (H W : ℕ) [NeZero H] [NeZero W] (σ : ℝ) :
    Matrix (PixelGrid H W) (PixelGrid H W) ℝ :=
  fun x y ↦ reflectedGaussian1D H σ x.1 y.1 * reflectedGaussian1D W σ x.2 y.2

/-- Strict positivity of every entry of `globalGaussianMatrix H W σ` for $\sigma > 0$. -/
theorem globalGaussianMatrix_pos (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ} (hσ : 0 < σ)
    (x y : PixelGrid H W) :
    0 < globalGaussianMatrix H W σ x y :=
  mul_pos (reflectedGaussian1D_pos H hσ x.1 y.1) (reflectedGaussian1D_pos W hσ x.2 y.2)

/-- Exact symmetry `M x y = M y x` of `globalGaussianMatrix H W σ` for $\sigma > 0$. -/
theorem globalGaussianMatrix_symm (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ} (hσ : 0 < σ)
    (x y : PixelGrid H W) :
    globalGaussianMatrix H W σ x y = globalGaussianMatrix H W σ y x := by
  unfold globalGaussianMatrix
  rw [reflectedGaussian1D_symm H hσ x.1 y.1, reflectedGaussian1D_symm W hσ x.2 y.2]

/-- `globalGaussianMatrix H W σ` is row-stochastic for $\sigma > 0$. -/
theorem globalGaussianMatrix_mem_rowStochastic (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ}
    (hσ : 0 < σ) :
    globalGaussianMatrix H W σ ∈ Matrix.rowStochastic ℝ (PixelGrid H W) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ (globalGaussianMatrix_pos H W hσ x y).le, funext fun x ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, globalGaussianMatrix]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, reflectedGaussian1D_row_sum W hσ x.2, mul_one]
  exact reflectedGaussian1D_row_sum H hσ x.1

/-- Global (ergodic) `mode="reflect"` Gaussian Markov kernel on an $H \times W$ image grid. -/
noncomputable def globalGaussianKernel (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ} (hσ : 0 < σ) :
    Kernel (PixelGrid H W) (PixelGrid H W) :=
  Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (globalGaussianMatrix H W σ)
      (globalGaussianMatrix_mem_rowStochastic H W hσ))

/-- `globalGaussianKernel H W hσ` is a Markov kernel. -/
instance isMarkovKernel_globalGaussianKernel (H W : ℕ) [NeZero H] [NeZero W]
    {σ : ℝ} (hσ : 0 < σ) : IsMarkovKernel (globalGaussianKernel H W hσ) := by
  unfold globalGaussianKernel; infer_instance

/-- Uniform probability measure on an $H \times W$ image grid. -/
noncomputable def uniformPixelMeasure (H W : ℕ) [NeZero H] [NeZero W] :
    Measure (PixelGrid H W) :=
  (PMF.uniformFintype (PixelGrid H W)).toMeasure

/-- `uniformPixelMeasure H W` is a probability measure. -/
instance isProbabilityMeasure_uniformPixelMeasure (H W : ℕ) [NeZero H] [NeZero W] :
    IsProbabilityMeasure (uniformPixelMeasure H W) := by
  unfold uniformPixelMeasure; infer_instance

private lemma invariant_uniformFintype_of_symm_rowStochastic {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    {M : Matrix α α ℝ} (hM : M ∈ Matrix.rowStochastic ℝ α) (hsymm : ∀ x y, M x y = M y x) :
    (Matrix.rowStochastic.toKernel (realRowStochasticToNNReal M hM)).Invariant
      (PMF.uniformFintype α).toMeasure := by
  rw [Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  ext y
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply, realRowStochasticToNNReal_toReal]
  have hcard : (((Fintype.card α : ℝ≥0∞)⁻¹).toNNReal : ℝ) = (Fintype.card α : ℝ)⁻¹ := by
    simp
  simp_rw [hcard]
  have hrow1 : ∑ x : α, M y x = 1 := Matrix.sum_row_of_mem_rowStochastic hM y
  calc ∑ x : α, (Fintype.card α : ℝ)⁻¹ * M x y
      = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, M y x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hsymm x y]
    _ = (Fintype.card α : ℝ)⁻¹ := by rw [hrow1, mul_one]

/-- The uniform distribution on all pixels is invariant under `globalGaussianKernel H W hσ`. -/
theorem invariant_uniformPixelMeasure (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ} (hσ : 0 < σ) :
    (globalGaussianKernel H W hσ).Invariant (uniformPixelMeasure H W) :=
  invariant_uniformFintype_of_symm_rowStochastic
    (globalGaussianMatrix_mem_rowStochastic H W hσ) (globalGaussianMatrix_symm H W hσ)

/-- Non-ergodic blockwise reflected Gaussian transition matrix on a $(B_x \cdot S_x) \times
(B_y \cdot S_y)$ pixel grid tiled into $B_x \times B_y$ contiguous rectangular blocks of size
$S_x \times S_y$: applies the $S_x \times S_y$ `mode="reflect"` Gaussian filter independently
within each block and assigns zero mass across distinct blocks. -/
noncomputable def rectBlockGaussianMatrix (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] (σ : ℝ) :
    Matrix (PixelGrid (Bx * Sx) (By * Sy)) (PixelGrid (Bx * Sx) (By * Sy)) ℝ :=
  fun x y ↦
    if rectBlockTiling Bx By Sx Sy x = rectBlockTiling Bx By Sx Sy y then
      globalGaussianMatrix Sx Sy σ (rectLocalCoord Bx By Sx Sy x) (rectLocalCoord Bx By Sx Sy y)
    else 0

/-- Strict within-block positivity of `rectBlockGaussianMatrix`. -/
lemma rectBlockGaussianMatrix_pos_of_eq (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) {x y : PixelGrid (Bx * Sx) (By * Sy)}
    (hxy : rectBlockTiling Bx By Sx Sy x = rectBlockTiling Bx By Sx Sy y) :
    0 < rectBlockGaussianMatrix Bx By Sx Sy σ x y := by
  unfold rectBlockGaussianMatrix
  rw [ite_eq_left hxy]
  exact globalGaussianMatrix_pos Sx Sy hσ _ _

/-- Symmetry of `rectBlockGaussianMatrix`. -/
lemma rectBlockGaussianMatrix_symm (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) (x y : PixelGrid (Bx * Sx) (By * Sy)) :
    rectBlockGaussianMatrix Bx By Sx Sy σ x y = rectBlockGaussianMatrix Bx By Sx Sy σ y x := by
  unfold rectBlockGaussianMatrix
  by_cases hxy : rectBlockTiling Bx By Sx Sy x = rectBlockTiling Bx By Sx Sy y
  · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
    exact globalGaussianMatrix_symm Sx Sy hσ _ _
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- `rectBlockGaussianMatrix` is row-stochastic with exact sum $1$ inside each $S_x \times S_y$
block (zero artificial self-loop). -/
theorem rectBlockGaussianMatrix_mem_rowStochastic (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) :
    rectBlockGaussianMatrix Bx By Sx Sy σ ∈
      Matrix.rowStochastic ℝ (PixelGrid (Bx * Sx) (By * Sy)) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ ?_, funext fun x ↦ ?_⟩
  · by_cases hxy : rectBlockTiling Bx By Sx Sy x = rectBlockTiling Bx By Sx Sy y
    · exact (rectBlockGaussianMatrix_pos_of_eq Bx By Sx Sy hσ hxy).le
    · unfold rectBlockGaussianMatrix; rw [ite_eq_right hxy]
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, rectBlockGaussianMatrix]
    set b := rectBlockTiling Bx By Sx Sy x
    rw [← Fintype.sum_fiberwise (rectBlockTiling Bx By Sx Sy)]
    rw [Finset.sum_eq_single b]
    · have hcongr :
          ∑ u : BlockState (rectBlockTiling Bx By Sx Sy) b,
            (if b = rectBlockTiling Bx By Sx Sy u.1 then
              globalGaussianMatrix Sx Sy σ (rectLocalCoord Bx By Sx Sy x)
                (rectLocalCoord Bx By Sx Sy u.1)
            else 0) =
          ∑ u : BlockState (rectBlockTiling Bx By Sx Sy) b,
            globalGaussianMatrix Sx Sy σ (rectLocalCoord Bx By Sx Sy x)
              (rectBlockStateEquiv Bx By Sx Sy b u) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [ite_eq_left u.2.symm]
        rfl
      rw [hcongr, Equiv.sum_comp (rectBlockStateEquiv Bx By Sx Sy b)]
      exact Matrix.sum_row_of_mem_rowStochastic (globalGaussianMatrix_mem_rowStochastic Sx Sy hσ)
        (rectLocalCoord Bx By Sx Sy x)
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : b ≠ rectBlockTiling Bx By Sx Sy u.1 := fun h ↦ hb' (h.trans u.2).symm
      exact ite_eq_right hne
    · intro habs; exact absurd (Finset.mem_univ b) habs

/-- Independent rectangular-block `mode="reflect"` Gaussian Markov kernel on a
$(B_x \cdot S_x) \times (B_y \cdot S_y)$ image grid. -/
noncomputable def rectBlockGaussianKernel (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) :
    Kernel (PixelGrid (Bx * Sx) (By * Sy)) (PixelGrid (Bx * Sx) (By * Sy)) :=
  Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (rectBlockGaussianMatrix Bx By Sx Sy σ)
      (rectBlockGaussianMatrix_mem_rowStochastic Bx By Sx Sy hσ))

/-- `rectBlockGaussianKernel` is a Markov kernel. -/
instance isMarkovKernel_rectBlockGaussianKernel (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) :
    IsMarkovKernel (rectBlockGaussianKernel Bx By Sx Sy hσ) := by
  unfold rectBlockGaussianKernel; infer_instance

/-- Block-invariance of `rectBlockGaussianKernel` with respect to `rectBlockTiling`. -/
theorem isBlockInvariant_rectBlockGaussianKernel (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) :
    IsBlockInvariant (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ) := by
  rw [isBlockInvariant_iff_toMatrix_eq_zero]
  intro x y hxy
  dsimp only [rectBlockGaussianKernel]
  rw [Matrix.rowStochastic.toMatrix_toKernel]
  apply NNReal.coe_injective
  rw [realRowStochasticToNNReal_toReal, NNReal.coe_zero]
  unfold rectBlockGaussianMatrix
  exact ite_eq_right hxy

/-- General blockwise reflected Gaussian transition matrix for an arbitrary pixel partition
`block : PixelGrid H W → J`, keeping within-block `globalGaussianMatrix H W σ x y` transitions and
reflecting off-block mass $\sum_{z : \mathrm{block}(z) \neq \mathrm{block}(x)} M_\sigma(x, z)$
onto the diagonal so no mass crosses block boundaries. -/
noncomputable def blockGaussianMatrix {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [DecidableEq J]
    (block : PixelGrid H W → J) (σ : ℝ) :
    Matrix (PixelGrid H W) (PixelGrid H W) ℝ :=
  fun x y ↦
    if block x = block y then
      globalGaussianMatrix H W σ x y +
        if x = y then
          ∑ z ∈ Finset.univ.filter (fun z ↦ block z ≠ block x), globalGaussianMatrix H W σ x z
        else 0
    else 0

/-- Strict within-block positivity of `blockGaussianMatrix`. -/
lemma blockGaussianMatrix_pos_of_eq {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [DecidableEq J]
    (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) {x y : PixelGrid H W}
    (hxy : block x = block y) : 0 < blockGaussianMatrix block σ x y := by
  unfold blockGaussianMatrix
  rw [ite_eq_left hxy]
  have hpos := globalGaussianMatrix_pos H W hσ x y
  split_ifs
  · have hsum_nn : 0 ≤ ∑ z ∈ Finset.univ.filter (fun z ↦ block z ≠ block x),
        globalGaussianMatrix H W σ x z :=
      Finset.sum_nonneg fun z _ ↦ (globalGaussianMatrix_pos H W hσ x z).le
    linarith
  · linarith

/-- Exact symmetry of `blockGaussianMatrix` for $\sigma > 0$. -/
lemma blockGaussianMatrix_symm {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [DecidableEq J]
    (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) (x y : PixelGrid H W) :
    blockGaussianMatrix block σ x y = blockGaussianMatrix block σ y x := by
  unfold blockGaussianMatrix
  by_cases hxy : block x = block y
  · rw [ite_eq_left hxy, ite_eq_left hxy.symm]
    by_cases h : x = y
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), globalGaussianMatrix_symm H W hσ x y]
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy)]

/-- `blockGaussianMatrix block σ` is row-stochastic for $\sigma > 0$. -/
theorem blockGaussianMatrix_mem_rowStochastic {H W : ℕ} [NeZero H] [NeZero W] {J : Type*}
    [DecidableEq J] (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) :
    blockGaussianMatrix block σ ∈ Matrix.rowStochastic ℝ (PixelGrid H W) := by
  rw [Matrix.mem_rowStochastic]
  refine ⟨fun x y ↦ ?_, funext fun x ↦ ?_⟩
  · by_cases hxy : block x = block y
    · exact (blockGaussianMatrix_pos_of_eq block hσ hxy).le
    · unfold blockGaussianMatrix; rw [ite_eq_right hxy]
  · simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, blockGaussianMatrix]
    set same := Finset.univ.filter fun y : PixelGrid H W ↦ block y = block x
    set diff := Finset.univ.filter fun y : PixelGrid H W ↦ block y ≠ block x
    have hsplit :
        ∑ y : PixelGrid H W,
          (if block x = block y then
            globalGaussianMatrix H W σ x y +
              if x = y then ∑ z ∈ diff, globalGaussianMatrix H W σ x z else 0
          else 0) =
        ∑ y ∈ same,
          (globalGaussianMatrix H W σ x y +
            if x = y then ∑ z ∈ diff, globalGaussianMatrix H W σ x z else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ same)]
      · refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [ite_eq_left (Finset.mem_filter.mp hy).2.symm]
      · intro y _ hy
        have hne : block x ≠ block y := fun h ↦
          hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h.symm⟩)
        rw [ite_eq_right hne]
    rw [hsplit, Finset.sum_add_distrib]
    have hx_same : x ∈ same := Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
    have hdiag :
        (∑ y ∈ same, if x = y then ∑ z ∈ diff, globalGaussianMatrix H W σ x z else 0) =
        ∑ z ∈ diff, globalGaussianMatrix H W σ x z := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; exact ite_eq_right (Ne.symm hyx)
      · intro habs; exact absurd hx_same habs
    rw [hdiag]
    have hunion : same ∪ diff = Finset.univ := by
      ext y; simp [same, diff, em]
    have hdisj : Disjoint same diff := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.sum_union hdisj, hunion]
    exact Matrix.sum_row_of_mem_rowStochastic (globalGaussianMatrix_mem_rowStochastic H W hσ) x

/-- Blockwise (non-ergodic) reflected Gaussian Markov kernel for an arbitrary partition
`block : PixelGrid H W → J`. -/
noncomputable def blockGaussianKernel {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [DecidableEq J]
    (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) :
    Kernel (PixelGrid H W) (PixelGrid H W) :=
  Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (blockGaussianMatrix block σ)
      (blockGaussianMatrix_mem_rowStochastic block hσ))

/-- `blockGaussianKernel block hσ` is a Markov kernel. -/
instance isMarkovKernel_blockGaussianKernel {H W : ℕ} [NeZero H] [NeZero W] {J : Type*}
    [DecidableEq J] (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) :
    IsMarkovKernel (blockGaussianKernel block hσ) := by
  unfold blockGaussianKernel; infer_instance

/-- `blockGaussianKernel block hσ` is block-invariant with respect to `block`. -/
theorem isBlockInvariant_blockGaussianKernel {H W : ℕ} [NeZero H] [NeZero W] {J : Type*}
    [DecidableEq J] (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) :
    IsBlockInvariant block (blockGaussianKernel block hσ) := by
  rw [isBlockInvariant_iff_toMatrix_eq_zero]
  intro x y hxy
  dsimp only [blockGaussianKernel]
  rw [Matrix.rowStochastic.toMatrix_toKernel]
  apply NNReal.coe_injective
  rw [realRowStochasticToNNReal_toReal, NNReal.coe_zero]
  unfold blockGaussianMatrix
  exact ite_eq_right hxy

/-- Each within-block transition matrix of `blockGaussianKernel block hσ` is primitive. -/
theorem isPrimitive_blockGaussianMatrix {H W : ℕ} [NeZero H] [NeZero W] {J : Type*}
    [DecidableEq J] (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) (j : J) :
    ((blockKernel block (blockGaussianKernel block hσ) j).toMatrix.map NNReal.toReal).IsPrimitive :=
  by
  refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
  rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
  change 0 < (((Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (blockGaussianMatrix block σ)
      (blockGaussianMatrix_mem_rowStochastic block hσ))) u.1 {v.1}).toNNReal : ℝ)
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
    realRowStochasticToNNReal_toReal]
  exact blockGaussianMatrix_pos_of_eq block hσ (u.2.trans v.2.symm)

/-- Each within-block transition matrix of `rectBlockGaussianKernel` is primitive. -/
theorem isPrimitive_rectBlockGaussianMatrix (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) (b : Fin Bx × Fin By) :
    ((blockKernel (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ)
        b).toMatrix.map NNReal.toReal).IsPrimitive := by
  refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
  rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
  change 0 < (((Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (rectBlockGaussianMatrix Bx By Sx Sy σ)
      (rectBlockGaussianMatrix_mem_rowStochastic Bx By Sx Sy hσ))) u.1 {v.1}).toNNReal : ℝ)
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
    realRowStochasticToNNReal_toReal]
  exact rectBlockGaussianMatrix_pos_of_eq Bx By Sx Sy hσ (u.2.trans v.2.symm)

private lemma invariant_uniformBlock_of_symm_kernel {X J : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq J] [MeasurableSpace X] [MeasurableSingletonClass X] (block : X → J)
    {M : Matrix X X ℝ} (hM : M ∈ Matrix.rowStochastic ℝ X)
    (hsym : ∀ x y, M x y = M y x)
    (hblock : IsBlockInvariant block (Matrix.rowStochastic.toKernel
      (realRowStochasticToNNReal M hM)))
    (j : J) [Nonempty (BlockState block j)] :
    (blockKernel block (Matrix.rowStochastic.toKernel (realRowStochasticToNNReal M hM)) j).Invariant
      (PMF.uniformFintype (BlockState block j)).toMeasure := by
  let κ := Matrix.rowStochastic.toKernel (realRowStochasticToNNReal M hM)
  have := isMarkovKernel_blockKernel block κ hblock j
  rw [← toKernel_toMatrix_eq (blockKernel block κ j),
    Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  ext v
  simp only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformFintype_apply]
  have hentry : ∀ u w : BlockState block j,
      ((blockKernel block κ j).toMatrix u w : ℝ) = M u.1 w.1 := by
    intro u w
    rw [Kernel.toMatrix_apply, blockKernel_apply_singleton]
    dsimp only [κ]
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
      realRowStochasticToNNReal_toReal]
  have hrow1 : ∑ u : BlockState block j, ((blockKernel block κ j).toMatrix v u : ℝ) = 1 := by
    have h := congrArg NNReal.toReal (Matrix.sum_row_of_mem_rowStochastic
      (Kernel.toMatrix_mem_rowStochastic (blockKernel block κ j)) v)
    simpa [NNReal.coe_sum] using h
  have hcard : (((Fintype.card (BlockState block j) : ℝ≥0∞)⁻¹).toNNReal : ℝ) =
      (Fintype.card (BlockState block j) : ℝ)⁻¹ := by simp
  simp_rw [hcard]
  calc ∑ u : BlockState block j,
          (Fintype.card (BlockState block j) : ℝ)⁻¹ * ((blockKernel block κ j).toMatrix u v : ℝ)
      = (Fintype.card (BlockState block j) : ℝ)⁻¹ *
          ∑ u : BlockState block j, ((blockKernel block κ j).toMatrix v u : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [hentry u v, hentry v u, hsym u.1 v.1]
    _ = (Fintype.card (BlockState block j) : ℝ)⁻¹ := by rw [hrow1, mul_one]

/-- The blockwise uniform distribution on block $j$ is invariant under
`blockKernel block (blockGaussianKernel block hσ) j`. -/
theorem invariant_uniformBlockMeasure {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [DecidableEq J]
    (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ) (j : J) [Nonempty (BlockState block j)] :
    (blockKernel block (blockGaussianKernel block hσ) j).Invariant
      (PMF.uniformFintype (BlockState block j)).toMeasure :=
  invariant_uniformBlock_of_symm_kernel block (blockGaussianMatrix_mem_rowStochastic block hσ)
    (blockGaussianMatrix_symm block hσ) (isBlockInvariant_blockGaussianKernel block hσ) j

/-- The blockwise uniform distribution on rectangular block $b$ is invariant under
`blockKernel (rectBlockTiling ...) (rectBlockGaussianKernel ...) b`. -/
theorem invariant_uniformRectBlockMeasure (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ) (b : Fin Bx × Fin By)
    [Nonempty (BlockState (rectBlockTiling Bx By Sx Sy) b)] :
    (blockKernel (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ) b).Invariant
      (PMF.uniformFintype (BlockState (rectBlockTiling Bx By Sx Sy) b)).toMeasure :=
  invariant_uniformBlock_of_symm_kernel (rectBlockTiling Bx By Sx Sy)
    (rectBlockGaussianMatrix_mem_rowStochastic Bx By Sx Sy hσ)
    (rectBlockGaussianMatrix_symm Bx By Sx Sy hσ)
    (isBlockInvariant_rectBlockGaussianKernel Bx By Sx Sy hσ) b

private lemma isIrreducible_of_isPrimitive {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (h : M.IsPrimitive) : M.IsIrreducible :=
  h.isIrreducible

/-- Under global `mode="reflect"` Gaussian smoothing, the KLD potential reduces to
$V(p_n) = D_{\mathrm{KL}}(p_n \| u)$ where $u$ is the uniform distribution on all pixels. -/
theorem kldPotential_globalGaussian_eq (H W : ℕ) [NeZero H] [NeZero W] {σ : ℝ} (hσ : 0 < σ)
    (p₀ p : Measure (PixelGrid H W)) [IsProbabilityMeasure p₀] [IsProbabilityMeasure p] :
    kldPotential (fun _ : PixelGrid H W ↦ ()) (globalGaussianKernel H W hσ) p₀ p =
      klDiv p (uniformPixelMeasure H W) := by
  let blk : PixelGrid H W → Unit := fun _ ↦ ()
  change kldPotential blk (globalGaussianKernel H W hσ) p₀ p = _
  have hblock : IsBlockInvariant blk (globalGaussianKernel H W hσ) := by
    intro () x _
    rw [← prob_compl_eq_zero_iff (measurableSet_blockSet blk ())]
    have hcompl : (blockSet blk ())ᶜ = ∅ := by ext z; simp [mem_blockSet_iff, blk]
    rw [hcompl, measure_empty]
  have hsurj : Function.Surjective blk := fun () ↦ ⟨(0, 0), rfl⟩
  have hprim : ∀ j : Unit,
      ((blockKernel blk (globalGaussianKernel H W hσ) j).toMatrix.map
        NNReal.toReal).IsPrimitive := by
    intro ()
    refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
    rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
    change 0 < (((Matrix.rowStochastic.toKernel
      (realRowStochasticToNNReal (globalGaussianMatrix H W σ)
        (globalGaussianMatrix_mem_rowStochastic H W hσ)))
      u.1 {v.1}).toNNReal : ℝ)
    rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
      realRowStochasticToNNReal_toReal]
    exact globalGaussianMatrix_pos H W hσ u.1 v.1
  have hIrr : ∀ j : Unit,
      (blockKernel blk (globalGaussianKernel H W hσ) j).IsIrreducible Measure.count := fun j ↦ by
    have : Nonempty (BlockState blk j) := ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩
    have := isMarkovKernel_blockKernel blk (globalGaussianKernel H W hσ) hblock j
    rw [← toKernel_toMatrix_eq (blockKernel blk (globalGaussianKernel H W hσ) j)]
    exact isIrreducible_toKernel_of_matrix _ (isIrreducible_of_isPrimitive (hprim j))
  have huniq : ∀ j : Unit,
      @uniqueBlockInvariant (PixelGrid H W) Unit _ _ _ blk (globalGaussianKernel H W hσ) _
        hblock j ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩ (hIrr j) =
      (@PMF.uniformFintype (BlockState blk j) _
        ⟨⟨(hsurj j).choose, (hsurj j).choose_spec⟩⟩).toMeasure := by
    intro ()
    have : Nonempty (BlockState blk ()) := ⟨⟨(hsurj ()).choose, (hsurj ()).choose_spec⟩⟩
    have := hIrr ()
    have := isMarkovKernel_blockKernel blk (globalGaussianKernel H W hσ) hblock ()
    refine (eq_uniqueBlockInvariant blk (globalGaussianKernel H W hσ) hblock ()
      ⟨inferInstance, ?_⟩).symm
    exact invariant_uniformBlock_of_symm_kernel blk
      (globalGaussianMatrix_mem_rowStochastic H W hσ) (globalGaussianMatrix_symm H W hσ) hblock ()
  have huniv_blk : blockSet blk () = Set.univ := by ext z; simp [mem_blockSet_iff, blk]
  have hmass1 : blockMass blk p₀ () = 1 := by
    rw [blockMass_apply, huniv_blk, measure_univ]
  have hmass1_p : blockMass blk p () = 1 := by
    rw [blockMass_apply, huniv_blk, measure_univ]
  rw [kldPotential_eq_sum_of_primitive blk hsurj hblock hIrr (p₀ := p₀) (p := p)
      (fun () ↦ hmass1_p.trans hmass1.symm),
    Finset.univ_unique, Finset.sum_singleton, huniq (), hmass1, one_mul]
  have : Nonempty (BlockState blk default) := ⟨⟨(0, 0), rfl⟩⟩
  let e : BlockState blk default ≃ PixelGrid H W :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hmap1 : (condBlockMeasure blk p default).map e = p := by
    apply Measure.ext_iff_singleton.mpr; intro x
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
    have hpre : e ⁻¹' {x} = {⟨x, rfl⟩} := by ext z; simp [e, Subtype.ext_iff]
    rw [hpre, condBlockMeasure_apply_singleton blk p (hmass1_p ▸ one_ne_zero), hmass1_p, div_one]
  have hmap2 : ((PMF.uniformFintype (BlockState blk default)).toMeasure).map e =
      uniformPixelMeasure H W := by
    apply Measure.ext_iff_singleton.mpr; intro x
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton x)]
    have hpre : e ⁻¹' {x} = {⟨x, rfl⟩} := by ext z; simp [e, Subtype.ext_iff]
    rw [hpre]
    simp only [uniformPixelMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, Fintype.card_congr e]
  have : IsProbabilityMeasure (condBlockMeasure blk p default) :=
    isProbabilityMeasure_condBlockMeasure blk p (hmass1_p ▸ one_ne_zero)
  refine le_antisymm ?_ ?_
  · have h := klDiv_map_le p (uniformPixelMeasure H W) (measurable_of_countable e.symm)
    have hp1 : p.map e.symm = condBlockMeasure blk p default := by
      conv_lhs => rw [← hmap1]
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        Equiv.symm_comp_self, Measure.map_id]
    have hu1 : (uniformPixelMeasure H W).map e.symm =
        (PMF.uniformFintype (BlockState blk default)).toMeasure := by
      rw [← hmap2, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
        Equiv.symm_comp_self, Measure.map_id]
    rw [hp1, hu1] at h
    exact h
  · have h := klDiv_map_le (condBlockMeasure blk p default)
      (PMF.uniformFintype (BlockState blk default)).toMeasure (measurable_of_countable e)
    rwa [hmap1, hmap2] at h

/-- Under non-ergodic blockwise Gaussian smoothing, the KLD potential decomposes as
$V(p_n) = \sum_b w_b D_{\mathrm{KL}}(p_b \| u_b)$ where $u_b$ is the blockwise uniform pmf. -/
theorem kldPotential_blockGaussian_eq {H W : ℕ} [NeZero H] [NeZero W] {J : Type*} [Fintype J]
    [DecidableEq J] (block : PixelGrid H W → J) (hsurj : Function.Surjective block) {σ : ℝ}
    (hσ : 0 < σ) {p₀ p : Measure (PixelGrid H W)} [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p] (hw : ∀ b : J, blockMass block p b = blockMass block p₀ b) :
    kldPotential block (blockGaussianKernel block hσ) p₀ p =
      ∑ b : J, blockMass block p₀ b *
        klDiv (condBlockMeasure block p b)
          (@PMF.uniformFintype (BlockState block b) _
            ⟨⟨(hsurj b).choose, (hsurj b).choose_spec⟩⟩).toMeasure := by
  have hblock := isBlockInvariant_blockGaussianKernel block hσ
  have hprim : ∀ b : J,
      ((blockKernel block (blockGaussianKernel block hσ) b).toMatrix.map
        NNReal.toReal).IsPrimitive := fun b ↦ isPrimitive_blockGaussianMatrix block hσ b
  have hIrr : ∀ b : J,
      (blockKernel block (blockGaussianKernel block hσ) b).IsIrreducible Measure.count := fun b ↦ by
    have : Nonempty (BlockState block b) := ⟨⟨(hsurj b).choose, (hsurj b).choose_spec⟩⟩
    have := isMarkovKernel_blockKernel block (blockGaussianKernel block hσ) hblock b
    rw [← toKernel_toMatrix_eq (blockKernel block (blockGaussianKernel block hσ) b)]
    exact isIrreducible_toKernel_of_matrix _ (isIrreducible_of_isPrimitive (hprim b))
  rw [kldPotential_eq_sum_of_primitive block hsurj hblock hIrr hw]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have : Nonempty (BlockState block b) := ⟨⟨(hsurj b).choose, (hsurj b).choose_spec⟩⟩
  have := hIrr b
  congr 2
  exact (eq_uniqueBlockInvariant block (blockGaussianKernel block hσ) hblock b
    ⟨inferInstance, invariant_uniformBlockMeasure block hσ b⟩).symm

/-- Under independent rectangular-block `mode="reflect"` Gaussian smoothing, the KLD potential
decomposes as $V(p_n) = \sum_b w_b D_{\mathrm{KL}}(p_b \| u_b)$ where $u_b$ is the uniform pmf
on rectangular block $b$. -/
theorem kldPotential_rectBlockGaussian_eq (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy]
    {σ : ℝ} (hσ : 0 < σ)
    {p₀ p : Measure (PixelGrid (Bx * Sx) (By * Sy))} [IsProbabilityMeasure p₀]
    [IsProbabilityMeasure p]
    (hw : ∀ b : Fin Bx × Fin By,
      blockMass (rectBlockTiling Bx By Sx Sy) p b =
        blockMass (rectBlockTiling Bx By Sx Sy) p₀ b) :
    kldPotential (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ) p₀ p =
      ∑ b : Fin Bx × Fin By, blockMass (rectBlockTiling Bx By Sx Sy) p₀ b *
        klDiv (condBlockMeasure (rectBlockTiling Bx By Sx Sy) p b)
          (@PMF.uniformFintype (BlockState (rectBlockTiling Bx By Sx Sy) b) _
            ⟨⟨((surjective_rectBlockTiling Bx By Sx Sy b).choose),
              (surjective_rectBlockTiling Bx By Sx Sy b).choose_spec⟩⟩).toMeasure := by
  let blk := rectBlockTiling Bx By Sx Sy
  have hsurj := surjective_rectBlockTiling Bx By Sx Sy
  have hblock := isBlockInvariant_rectBlockGaussianKernel Bx By Sx Sy hσ
  have hprim : ∀ b : Fin Bx × Fin By,
      ((blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b).toMatrix.map
        NNReal.toReal).IsPrimitive := fun b ↦
    isPrimitive_rectBlockGaussianMatrix Bx By Sx Sy hσ b
  have hIrr : ∀ b : Fin Bx × Fin By,
      (blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b).IsIrreducible Measure.count :=
    fun b ↦ by
      have : Nonempty (BlockState blk b) := ⟨⟨(hsurj b).choose, (hsurj b).choose_spec⟩⟩
      have := isMarkovKernel_blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) hblock b
      rw [← toKernel_toMatrix_eq (blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b)]
      exact isIrreducible_toKernel_of_matrix _ (isIrreducible_of_isPrimitive (hprim b))
  rw [kldPotential_eq_sum_of_primitive blk hsurj hblock hIrr hw]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have : Nonempty (BlockState blk b) := ⟨⟨(hsurj b).choose, (hsurj b).choose_spec⟩⟩
  have := hIrr b
  congr 2
  exact (eq_uniqueBlockInvariant blk (rectBlockGaussianKernel Bx By Sx Sy hσ) hblock b
    ⟨inferInstance, invariant_uniformRectBlockMeasure Bx By Sx Sy hσ b⟩).symm

private lemma isBlockInvariant_unit_globalGaussianKernel (H W : ℕ) [NeZero H] [NeZero W]
    {σ : ℝ} (hσ : 0 < σ) :
    IsBlockInvariant (fun _ : PixelGrid H W ↦ ()) (globalGaussianKernel H W hσ) := by
  intro () x _
  rw [← prob_compl_eq_zero_iff (measurableSet_blockSet (fun _ : PixelGrid H W ↦ ()) ())]
  have hcompl : (blockSet (fun _ : PixelGrid H W ↦ ()) ())ᶜ = ∅ := by
    ext z; simp [mem_blockSet_iff]
  rw [hcompl, measure_empty]

private lemma isPrimitive_unit_globalGaussianMatrix (H W : ℕ) [NeZero H] [NeZero W]
    {σ : ℝ} (hσ : 0 < σ) (j : Unit) :
    ((blockKernel (fun _ : PixelGrid H W ↦ ()) (globalGaussianKernel H W hσ) j).toMatrix.map
      NNReal.toReal).IsPrimitive := by
  rcases j with ⟨⟩
  refine ⟨fun u v ↦ NNReal.coe_nonneg _, 1, one_pos, fun u v ↦ ?_⟩
  rw [pow_one, Matrix.map_apply, Kernel.toMatrix_apply, blockKernel_apply_singleton]
  change 0 < (((Matrix.rowStochastic.toKernel
    (realRowStochasticToNNReal (globalGaussianMatrix H W σ)
      (globalGaussianMatrix_mem_rowStochastic H W hσ)))
    u.1 {v.1}).toNNReal : ℝ)
  rw [Matrix.rowStochastic.toKernel_apply_singleton, ENNReal.toNNReal_coe,
    realRowStochasticToNNReal_toReal]
  exact globalGaussianMatrix_pos H W hσ u.1 v.1

/-- Monotonicity of $V(p_n)$ along trajectories of `globalGaussianKernel`. -/
theorem kldPotential_globalGaussian_trajectory_antitone (H W : ℕ) [NeZero H] [NeZero W]
    {σ : ℝ} (hσ : 0 < σ) (p₀ : Measure (PixelGrid H W)) [IsProbabilityMeasure p₀] :
    Antitone (fun n : ℕ ↦
      kldPotential (fun _ : PixelGrid H W ↦ ()) (globalGaussianKernel H W hσ) p₀
        (trajectory (globalGaussianKernel H W hσ) p₀ n)) :=
  kldPotential_trajectory_antitone (fun _ : PixelGrid H W ↦ ())
    (isBlockInvariant_unit_globalGaussianKernel H W hσ) p₀

/-- Asymptotic vanishing $V(p_n) \to 0$ for `globalGaussianKernel` on the single `Unit` block. -/
theorem tendsto_kldPotential_globalGaussian_trajectory_zero (H W : ℕ) [NeZero H] [NeZero W]
    {σ : ℝ} (hσ : 0 < σ) (p₀ : Measure (PixelGrid H W)) [IsProbabilityMeasure p₀] :
    Tendsto (fun n : ℕ ↦
      kldPotential (fun _ : PixelGrid H W ↦ ()) (globalGaussianKernel H W hσ) p₀
        (trajectory (globalGaussianKernel H W hσ) p₀ n)) atTop (𝓝 0) := by
  let blk : PixelGrid H W → Unit := fun _ ↦ ()
  have hsurj : Function.Surjective blk := fun () ↦ ⟨(0, 0), rfl⟩
  have hblock := isBlockInvariant_unit_globalGaussianKernel H W hσ
  have hprim := isPrimitive_unit_globalGaussianMatrix H W hσ
  have hIrrAp : ∀ j : Unit,
      (blockKernel blk (globalGaussianKernel H W hσ) j).IsIrreducible Measure.count ∧
      (blockKernel blk (globalGaussianKernel H W hσ) j).IsAperiodic := fun j ↦ by
    have := isMarkovKernel_blockKernel blk (globalGaussianKernel H W hσ) hblock j
    rw [← toKernel_toMatrix_eq (blockKernel blk (globalGaussianKernel H W hσ) j)]
    exact (isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel _).mp (hprim j)
  exact tendsto_kldPotential_trajectory_zero blk hsurj hblock
    (fun j ↦ (hIrrAp j).1) (fun j ↦ (hIrrAp j).2) p₀

/-- Monotonicity of $V(p_n)$ along trajectories of `blockGaussianKernel`. -/
theorem kldPotential_blockGaussian_trajectory_antitone {H W : ℕ} [NeZero H] [NeZero W]
    {J : Type*} [Fintype J] [DecidableEq J] (block : PixelGrid H W → J) {σ : ℝ} (hσ : 0 < σ)
    (p₀ : Measure (PixelGrid H W)) [IsProbabilityMeasure p₀] :
    Antitone (fun n : ℕ ↦
      kldPotential block (blockGaussianKernel block hσ) p₀
        (trajectory (blockGaussianKernel block hσ) p₀ n)) :=
  kldPotential_trajectory_antitone block (isBlockInvariant_blockGaussianKernel block hσ) p₀

/-- Asymptotic vanishing $V(p_n) \to 0$ for `blockGaussianKernel`. -/
theorem tendsto_kldPotential_blockGaussian_trajectory_zero {H W : ℕ} [NeZero H] [NeZero W]
    {J : Type*} [Fintype J] [DecidableEq J] (block : PixelGrid H W → J)
    (hsurj : Function.Surjective block) {σ : ℝ} (hσ : 0 < σ)
    (p₀ : Measure (PixelGrid H W)) [IsProbabilityMeasure p₀] :
    Tendsto (fun n : ℕ ↦
      kldPotential block (blockGaussianKernel block hσ) p₀
        (trajectory (blockGaussianKernel block hσ) p₀ n)) atTop (𝓝 0) := by
  have hblock := isBlockInvariant_blockGaussianKernel block hσ
  have hprim : ∀ b : J,
      ((blockKernel block (blockGaussianKernel block hσ) b).toMatrix.map
        NNReal.toReal).IsPrimitive := fun b ↦ isPrimitive_blockGaussianMatrix block hσ b
  have hIrrAp : ∀ b : J,
      (blockKernel block (blockGaussianKernel block hσ) b).IsIrreducible Measure.count ∧
      (blockKernel block (blockGaussianKernel block hσ) b).IsAperiodic := fun b ↦ by
    have := isMarkovKernel_blockKernel block (blockGaussianKernel block hσ) hblock b
    rw [← toKernel_toMatrix_eq (blockKernel block (blockGaussianKernel block hσ) b)]
    exact (isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel _).mp (hprim b)
  exact tendsto_kldPotential_trajectory_zero block hsurj hblock
    (fun b ↦ (hIrrAp b).1) (fun b ↦ (hIrrAp b).2) p₀

/-- Monotonicity of $V(p_n)$ along trajectories of `rectBlockGaussianKernel`. -/
theorem kldPotential_rectBlockGaussian_trajectory_antitone (Bx By Sx Sy : ℕ)
    [NeZero Sx] [NeZero Sy] {σ : ℝ} (hσ : 0 < σ)
    (p₀ : Measure (PixelGrid (Bx * Sx) (By * Sy))) [IsProbabilityMeasure p₀] :
    Antitone (fun n : ℕ ↦
      kldPotential (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ) p₀
        (trajectory (rectBlockGaussianKernel Bx By Sx Sy hσ) p₀ n)) :=
  kldPotential_trajectory_antitone (rectBlockTiling Bx By Sx Sy)
    (isBlockInvariant_rectBlockGaussianKernel Bx By Sx Sy hσ) p₀

/-- Asymptotic vanishing $V(p_n) \to 0$ for independent rectangular-block `mode="reflect"`
Gaussian smoothing `rectBlockGaussianKernel`. -/
theorem tendsto_kldPotential_rectBlockGaussian_trajectory_zero
    (Bx By Sx Sy : ℕ) [NeZero Sx] [NeZero Sy] {σ : ℝ} (hσ : 0 < σ)
    (p₀ : Measure (PixelGrid (Bx * Sx) (By * Sy))) [IsProbabilityMeasure p₀] :
    Tendsto (fun n : ℕ ↦
      kldPotential (rectBlockTiling Bx By Sx Sy) (rectBlockGaussianKernel Bx By Sx Sy hσ) p₀
        (trajectory (rectBlockGaussianKernel Bx By Sx Sy hσ) p₀ n)) atTop (𝓝 0) := by
  let blk := rectBlockTiling Bx By Sx Sy
  have hsurj := surjective_rectBlockTiling Bx By Sx Sy
  have hblock := isBlockInvariant_rectBlockGaussianKernel Bx By Sx Sy hσ
  have hprim : ∀ b : Fin Bx × Fin By,
      ((blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b).toMatrix.map
        NNReal.toReal).IsPrimitive := fun b ↦
    isPrimitive_rectBlockGaussianMatrix Bx By Sx Sy hσ b
  have hIrrAp : ∀ b : Fin Bx × Fin By,
      (blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b).IsIrreducible Measure.count ∧
      (blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b).IsAperiodic := fun b ↦ by
    have := isMarkovKernel_blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) hblock b
    rw [← toKernel_toMatrix_eq (blockKernel blk (rectBlockGaussianKernel Bx By Sx Sy hσ) b)]
    exact (isPrimitive_iff_isIrreducible_and_isAperiodic_toKernel _).mp (hprim b)
  exact tendsto_kldPotential_trajectory_zero blk hsurj hblock
    (fun b ↦ (hIrrAp b).1) (fun b ↦ (hIrrAp b).2) p₀

end FiniteGridGaussianChannels

section RecordedMetrics

/-- Convert nats to bits: $x / \ln 2$. -/
noncomputable def natsToBits (x : ℝ) : ℝ := x / Real.log 2

/-- Unfolding lemma for `natsToBits`. -/
lemma natsToBits_def (x : ℝ) : natsToBits x = x / Real.log 2 := rfl

/-- Convert bits to nats: $x \cdot \ln 2$. -/
noncomputable def bitsToNats (x : ℝ) : ℝ := x * Real.log 2

/-- Unfolding lemma for `bitsToNats`. -/
lemma bitsToNats_def (x : ℝ) : bitsToNats x = x * Real.log 2 := rfl

/-- Left inverse identity `natsToBits (bitsToNats x) = x`. -/
lemma natsToBits_bitsToNats (x : ℝ) : natsToBits (bitsToNats x) = x := by
  unfold natsToBits bitsToNats
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact mul_div_cancel_right₀ x hlog2

/-- Right inverse identity `bitsToNats (natsToBits x) = x`. -/
lemma bitsToNats_natsToBits (x : ℝ) : bitsToNats (natsToBits x) = x := by
  unfold natsToBits bitsToNats
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  exact div_mul_cancel₀ x hlog2

/-- Shannon entropy in bits: $H(p) / \ln 2$. -/
noncomputable def pmfShannonEntropyBits {α : Type*} [Fintype α] (p : PMF α) : ℝ :=
  natsToBits (pmfShannonEntropyReal p)

/-- Cross-entropy $H(p, q)$ in nats. -/
noncomputable def pmfCrossEntropyReal {α : Type*} (p q : PMF α) : ℝ :=
  (pmfCrossEntropy p q).toReal

/-- Cross-entropy $H(p, q)$ in bits. -/
noncomputable def pmfCrossEntropyBits {α : Type*} (p q : PMF α) : ℝ :=
  natsToBits (pmfCrossEntropyReal p q)

/-- Discrete KL divergence $D_{\mathrm{KL}}(p \| q)$ in bits. -/
noncomputable def discreteKLDivBits {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  natsToBits (discreteKLDiv (fun a ↦ (p a).toReal) (fun a ↦ (q a).toReal))

/-- Cross-entropy decomposition $H(p_n, q_n) = H(p_n) + D_{\mathrm{KL}}(p_n \| q_n)$ in `ℝ≥0∞`. -/
theorem pmfCrossEntropy_eq_add_ennreal {α : Type*} (p q : PMF α) :
    pmfCrossEntropy p q =
      pmfShannonEntropy p + @klDiv α ⊤ (@PMF.toMeasure α ⊤ p) (@PMF.toMeasure α ⊤ q) :=
  pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv_top p q

/-- Cross-entropy decomposition $H(p, q) = H(p) + D_{\mathrm{KL}}(p \| q)$ in bits when
$\mathrm{supp}(p) \subseteq \mathrm{supp}(q)$. -/
theorem pmfCrossEntropyBits_eq_add_discreteKLDivBits {α : Type*} [Fintype α]
    {p q : PMF α} (hsub : p.support ⊆ q.support) :
    pmfCrossEntropyBits p q = pmfShannonEntropyBits p + discreteKLDivBits p q := by
  unfold pmfCrossEntropyBits pmfCrossEntropyReal pmfShannonEntropyBits discreteKLDivBits natsToBits
  rw [← add_div]
  congr 1
  have hnn : 0 ≤ ∑ x : α, -(p x).toReal * Real.log (q x).toReal := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    by_cases hpx : p x = 0
    · simp [hpx]
    · have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
      have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
      have hq_le1 : (q x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ENNReal.toReal_nonneg)
        (Real.log_nonpos hq_pos.le hq_le1)
  rw [pmfCrossEntropy_fintype hsub, ENNReal.toReal_ofReal hnn,
    pmfShannonEntropyReal_def, discreteKLDiv_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hpx : p x = 0
  · simp [hpx]
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    have hqx : q x ≠ 0 := hsub ((p.mem_support_iff x).2 hpx)
    have hq_pos : 0 < (q x).toReal := ENNReal.toReal_pos hqx (q.apply_ne_top x)
    rw [Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne']
    ring

end RecordedMetrics

end Papers.arxiv_2508_19894
