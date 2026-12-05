module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Rossella Foglia, Francesco Sergio
   Pisani, Vittorio Colao, "Limited-Memory LRSGA: An Iterative Method for Computing Nash
   Equilibria in Competitive Optimization Problems", arXiv:2510.26983,
   https://arxiv.org/abs/2510.26983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BroydenTwoLoop
public import PaperLib.Optimization.GameTheory.SymplecticGradient
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limited-Memory LRSGA: Curvature Pairs, Unrolled Blocks, and Two-Loop Recursions

Formalization of Section 4 and the limited-memory operator-norm bounds of
Section 5 of Foglia, Pisani, and Colao,
*Limited-Memory LRSGA: An Iterative Method for Computing Nash Equilibria in Competitive Optimization
Problems* (`arXiv:2510.26983`), under standard Lean axioms.

## Main declarations

1. **Curvature pairs, scaling, and rank-one projectors**:
   - `Papers.arxiv_2510_26983.CurvaturePair`, `CurvaturePair.sw`, `CurvaturePair.scaling`,
     `CurvaturePair.projY`, `CurvaturePair.projX`, `mkCurvaturePair`: curvature tuple
     $(s_k^x, s_k^y, y_k^f, y_k^g)$, joint step $s_k^w = (s_k^x, s_k^y)$, inverse squared step
     norm $p_k = 1 / ((s_k^w)^{\top} s_k^w)$, and rank-one projectors
     $\widetilde{V}_k = I - p_k s_k^y (s_k^y)^{\top}$ and $V_k = I - p_k s_k^x (s_k^x)^{\top}$.
   - `CurvaturePair.isSymm_projY`, `CurvaturePair.isSymm_projX`, `CurvaturePair.scaling_nonneg`,
     `CurvaturePair.scaling_mul_sy_dot_le_one`, `CurvaturePair.scaling_mul_sx_dot_le_one`,
     `CurvaturePair.l2_opNorm_projY_le_one`, `CurvaturePair.l2_opNorm_projX_le_one`: symmetry,
     scaling bounds, and $\ell^2$ operator-norm non-expansiveness of $\widetilde{V}_k$ and $V_k$.
2. **Rank-one base initializations and limited-memory blocks**:
   - `lmBaseM`, `lmBaseN`, `lmBlockMWithBase`, `lmBlockNWithBase`, `lmBlockM`, `lmBlockN`:
     rank-one base initializations from the oldest pair in the active window
     (`\eqref{eq:inizializzaioni}`) and limited-memory mixed-block matrices $M_k^{(\ell)}$ and
     $N_k^{(\ell)}$ (`\eqref{eq:MKesattaNonfull}`, `\eqref{eq:NKesattaNonfull}`).
   - `lmBlockM_eq_sum`, `lmBlockN_eq_sum`, `transpose_lmBlockM_eq_sum`,
     `transpose_lmBlockN_eq_sum`: exact unrolled sum representations for $M_k^{(\ell)}$,
     $N_k^{(\ell)}$, $(M_k^{(\ell)})^{\top}$, and $(N_k^{(\ell)})^{\top}$.
   - `lmBlockMWithBase_sub_eq`, `l2_opNorm_lmBlockMWithBase_sub_le`, `hatBaseM`,
     `lmBlockM_append_sub_hatBaseM`, `l2_opNorm_lmBlockM_append_sub_hatBaseM_le` (and `N`
     counterparts): Remark 4.2 base-change telescoping identities and $\ell^2$ operator-norm
     error bounds.
   - `l2_opNorm_lmBlockM_le`, `l2_opNorm_lmBlockN_le`: linear-in-window-length $\ell^2$
     operator-norm bounds.
3. **Adapted direct and transpose two-loop recursions**:
   - `twoLoopDirectK`, `twoLoopTransposeK`, and the four exact matrix-vector equivalences
     `twoLoopDirectK_M_eq`, `twoLoopDirectK_N_eq`, `twoLoopTransposeK_M_eq`,
     `twoLoopTransposeK_N_eq`.
4. **Matrix-form vs. matrix-free LM-LRSGA update and EMA variant**:
   - `lmSkewMatrix` (`\eqref{eq:alpha-lm}`), `lmLrsgaMatrixStep` (`\eqref{eq:LM-iteration}`),
     `lmLrsgaTwoLoopStep`, `lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep`,
     `lmLrsgaMatrixStep_eq_twoLoopStep`, `transpose_lmSkewMatrix`, `l2_opNorm_lmSkewMatrix_eq`,
     `l2_opNorm_lmSkewMatrix_le`.
   - `emaStep`, `norm_emaStep_le`: exponential moving average update (`LM-LRSGAEma`) and norm
     preservation for $\beta \in [0, 1)$.

## Source correspondence

Anchored to `Chapters/limited_katherine.tex`:
* `\label{eq:inizializzaioni}`: `lmBaseM`, `lmBaseN`.
* `\label{eq:MKesattaNonfull}`, `\label{eq:NKesattaNonfull}`: `lmBlockM`, `lmBlockN`,
  `lmBlockM_eq_sum`, `lmBlockN_eq_sum`, `transpose_lmBlockM_eq_sum`, `transpose_lmBlockN_eq_sum`.
* `\label{alg:twoloop_direct}`, `\label{alg:twoloop_transpose}`: `twoLoopDirectK`,
  `twoLoopTransposeK`, `twoLoopDirectK_M_eq`, `twoLoopDirectK_N_eq`, `twoLoopTransposeK_M_eq`,
  `twoLoopTransposeK_N_eq`.
* `\label{eq:LM-iteration}`, `\label{eq:alpha-lm}`: `lmSkewMatrix`, `lmLrsgaMatrixStep`,
  `lmLrsgaTwoLoopStep`, `lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2510_26983

/-! ### Section 1: Curvature Pairs, Scaling $p_k$, and Rank-One Projectors -/

section CurvaturePairs

/-- Curvature pair `(s_k^x, s_k^y, y_k^f, y_k^g)` storing consecutive player step displacements and
regularized gradient displacements for two-player games on `Fin m × Fin n`. -/
@[ext]
structure CurvaturePair (m n : ℕ) where
  /-- First player step displacement `x_{k+1} - x_k`. -/
  sx : Fin m → ℝ
  /-- Second player step displacement `y_{k+1} - y_k`. -/
  sy : Fin n → ℝ
  /-- Regularized first-player gradient displacement `∂_x f_{k+1} - ∂_x f_k - ε_x s_k^x`. -/
  yf : Fin m → ℝ
  /-- Regularized second-player gradient displacement `∂_y g_{k+1} - ∂_y g_k - ε_y s_k^y`. -/
  yg : Fin n → ℝ

namespace CurvaturePair

variable {m n : ℕ}

/-- Joint step displacement `s_k^w = (s_k^x, s_k^y)` in `Fin (m + n) → ℝ`. -/
def sw (c : CurvaturePair m n) : Fin (m + n) → ℝ :=
  Fin.append c.sx c.sy

/-- Definitional unfolding of `CurvaturePair.sw`. -/
theorem sw_def (c : CurvaturePair m n) :
    c.sw = Fin.append c.sx c.sy :=
  rfl

@[simp, grind =]
theorem sw_castAdd (c : CurvaturePair m n) (i : Fin m) :
    c.sw (Fin.castAdd n i) = c.sx i := by
  simp [sw]

@[simp, grind =]
theorem sw_natAdd (c : CurvaturePair m n) (j : Fin n) :
    c.sw (Fin.natAdd m j) = c.sy j := by
  simp [sw]

/-- Euclidean norm-squared decomposition `s_k^w ⬝ᵥ s_k^w = s_k^x ⬝ᵥ s_k^x + s_k^y ⬝ᵥ s_k^y`. -/
theorem sw_dotProduct_sw (c : CurvaturePair m n) :
    c.sw ⬝ᵥ c.sw = c.sx ⬝ᵥ c.sx + c.sy ⬝ᵥ c.sy := by
  simp only [dotProduct, sw, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Inverse squared joint step norm `p_k = 1 / ((s_k^w)ᵀ s_k^w)`. -/
noncomputable def scaling (c : CurvaturePair m n) : ℝ :=
  1 / (c.sw ⬝ᵥ c.sw)

/-- Definitional unfolding of `CurvaturePair.scaling`. -/
theorem scaling_def (c : CurvaturePair m n) :
    c.scaling = 1 / (c.sw ⬝ᵥ c.sw) :=
  rfl

/-- Rank-one Broyden projector `\widetilde{V}_k = I - p_k s_k^y (s_k^y)ᵀ` on `Fin n`. -/
noncomputable def projY (c : CurvaturePair m n) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.broydenProjector c.scaling c.sy

/-- Definitional unfolding of `CurvaturePair.projY`. -/
theorem projY_def (c : CurvaturePair m n) :
    c.projY = Optimization.broydenProjector c.scaling c.sy :=
  rfl

/-- Rank-one Broyden projector `V_k = I - p_k s_k^x (s_k^x)ᵀ` on `Fin m`. -/
noncomputable def projX (c : CurvaturePair m n) : Matrix (Fin m) (Fin m) ℝ :=
  Optimization.broydenProjector c.scaling c.sx

/-- Definitional unfolding of `CurvaturePair.projX`. -/
theorem projX_def (c : CurvaturePair m n) :
    c.projX = Optimization.broydenProjector c.scaling c.sx :=
  rfl

/-- Symmetry of `\widetilde{V}_k`. -/
@[simp]
theorem isSymm_projY (c : CurvaturePair m n) : c.projY.IsSymm :=
  Optimization.isSymm_broydenProjector c.scaling c.sy

/-- Symmetry of `V_k`. -/
@[simp]
theorem isSymm_projX (c : CurvaturePair m n) : c.projX.IsSymm :=
  Optimization.isSymm_broydenProjector c.scaling c.sx

private lemma dotProduct_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Nonnegativity of the inverse squared joint step norm `p_k`. -/
theorem scaling_nonneg (c : CurvaturePair m n) : 0 ≤ c.scaling :=
  div_nonneg zero_le_one (dotProduct_self_nonneg c.sw)

/-- Boundedness `p_k * (s_k^y ⬝ᵥ s_k^y) ≤ 1` for the second-player projector weight. -/
theorem scaling_mul_sy_dot_le_one (c : CurvaturePair m n) :
    c.scaling * (c.sy ⬝ᵥ c.sy) ≤ 1 := by
  rw [scaling_def]
  by_cases h : c.sw ⬝ᵥ c.sw = 0
  · simp [h]
  · have hsy_le : c.sy ⬝ᵥ c.sy ≤ c.sw ⬝ᵥ c.sw := by
      rw [c.sw_dotProduct_sw]
      linarith [dotProduct_self_nonneg c.sx]
    have hmul : (1 / (c.sw ⬝ᵥ c.sw)) * (c.sy ⬝ᵥ c.sy) ≤
        (1 / (c.sw ⬝ᵥ c.sw)) * (c.sw ⬝ᵥ c.sw) :=
      mul_le_mul_of_nonneg_left hsy_le (div_nonneg zero_le_one (dotProduct_self_nonneg c.sw))
    rwa [one_div_mul_cancel h] at hmul

/-- Boundedness `p_k * (s_k^x ⬝ᵥ s_k^x) ≤ 1` for the first-player projector weight. -/
theorem scaling_mul_sx_dot_le_one (c : CurvaturePair m n) :
    c.scaling * (c.sx ⬝ᵥ c.sx) ≤ 1 := by
  rw [scaling_def]
  by_cases h : c.sw ⬝ᵥ c.sw = 0
  · simp [h]
  · have hsx_le : c.sx ⬝ᵥ c.sx ≤ c.sw ⬝ᵥ c.sw := by
      rw [c.sw_dotProduct_sw]
      linarith [dotProduct_self_nonneg c.sy]
    have hmul : (1 / (c.sw ⬝ᵥ c.sw)) * (c.sx ⬝ᵥ c.sx) ≤
        (1 / (c.sw ⬝ᵥ c.sw)) * (c.sw ⬝ᵥ c.sw) :=
      mul_le_mul_of_nonneg_left hsx_le (div_nonneg zero_le_one (dotProduct_self_nonneg c.sw))
    rwa [one_div_mul_cancel h] at hmul

section OpNorm

open scoped Matrix.Norms.L2Operator

/-- Non-expansiveness of `\widetilde{V}_k` in the `ℓ²` operator norm: `‖\widetilde{V}_k‖ ≤ 1`. -/
theorem l2_opNorm_projY_le_one (c : CurvaturePair m n) : ‖c.projY‖ ≤ 1 :=
  Optimization.l2_opNorm_broydenProjector_le_one c.scaling_nonneg c.scaling_mul_sy_dot_le_one

/-- Non-expansiveness of `V_k` in the `ℓ²` operator norm: `‖V_k‖ ≤ 1`. -/
theorem l2_opNorm_projX_le_one (c : CurvaturePair m n) : ‖c.projX‖ ≤ 1 :=
  Optimization.l2_opNorm_broydenProjector_le_one c.scaling_nonneg c.scaling_mul_sx_dot_le_one

end OpNorm

/-- Broyden update triple `(p_k, s_k^y, y_k^f)` associated with the `M_k` recursion. -/
noncomputable def toTripleM (c : CurvaturePair m n) : ℝ × (Fin n → ℝ) × (Fin m → ℝ) :=
  (c.scaling, c.sy, c.yf)

/-- Definitional unfolding of `CurvaturePair.toTripleM`. -/
theorem toTripleM_def (c : CurvaturePair m n) :
    c.toTripleM = (c.scaling, c.sy, c.yf) :=
  rfl

/-- Broyden update triple `(p_k, s_k^x, y_k^g)` associated with the `N_k` recursion. -/
noncomputable def toTripleN (c : CurvaturePair m n) : ℝ × (Fin m → ℝ) × (Fin n → ℝ) :=
  (c.scaling, c.sx, c.yg)

/-- Definitional unfolding of `CurvaturePair.toTripleN`. -/
theorem toTripleN_def (c : CurvaturePair m n) :
    c.toTripleN = (c.scaling, c.sx, c.yg) :=
  rfl

end CurvaturePair

/-- Construct a `CurvaturePair` from consecutive iterates `(x₀, y₀)`, `(x₁, y₁)`, player
gradients `(gx₀, gy₀)`, `(gx₁, gy₁)`, and regularization parameters `εx, εy : ℝ`. -/
def mkCurvaturePair {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) : CurvaturePair m n where
  sx := x₁ - x₀
  sy := y₁ - y₀
  yf := gx₁ - gx₀ - εx • (x₁ - x₀)
  yg := gy₁ - gy₀ - εy • (y₁ - y₀)

/-- Definitional unfolding of `mkCurvaturePair`. -/
theorem mkCurvaturePair_def {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) :
    mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁ =
      { sx := x₁ - x₀
        sy := y₁ - y₀
        yf := gx₁ - gx₀ - εx • (x₁ - x₀)
        yg := gy₁ - gy₀ - εy • (y₁ - y₀) } :=
  rfl

@[simp, grind =]
theorem mkCurvaturePair_sx {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) :
    (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sx = x₁ - x₀ :=
  rfl

@[simp, grind =]
theorem mkCurvaturePair_sy {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) :
    (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sy = y₁ - y₀ :=
  rfl

@[simp, grind =]
theorem mkCurvaturePair_yf {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) :
    (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).yf =
      gx₁ - gx₀ - εx • (x₁ - x₀) :=
  rfl

@[simp, grind =]
theorem mkCurvaturePair_yg {m n : ℕ} (εx εy : ℝ) (x₀ x₁ gx₀ gx₁ : Fin m → ℝ)
    (y₀ y₁ gy₀ gy₁ : Fin n → ℝ) :
    (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).yg =
      gy₁ - gy₀ - εy • (y₁ - y₀) :=
  rfl

end CurvaturePairs

/-! ### Section 2: Rank-One Base Initializations and Limited-Memory Blocks -/

section LimitedMemoryBlocks

variable {m n : ℕ}

/-- Rank-one base initialization `H_0^k = p_{k-ℓ} y_{k-ℓ}^f (s_{k-ℓ}^y)ᵀ` for `M_k^{(ℓ)}`,
using the oldest curvature pair in a newest-first history `pairs` (and `0` when `pairs = []`). -/
noncomputable def lmBaseM (pairs : List (CurvaturePair m n)) : Matrix (Fin m) (Fin n) ℝ :=
  match pairs with
  | [] => 0
  | hd :: tl =>
    let c₀ := (hd :: tl).getLast (List.cons_ne_nil hd tl)
    c₀.scaling • Matrix.vecMulVec c₀.yf c₀.sy

/-- Rank-one base initialization `H_0^k = p_{k-ℓ} y_{k-ℓ}^g (s_{k-ℓ}^x)ᵀ` for `N_k^{(ℓ)}`,
using the oldest curvature pair in a newest-first history `pairs` (and `0` when `pairs = []`). -/
noncomputable def lmBaseN (pairs : List (CurvaturePair m n)) : Matrix (Fin n) (Fin m) ℝ :=
  match pairs with
  | [] => 0
  | hd :: tl =>
    let c₀ := (hd :: tl).getLast (List.cons_ne_nil hd tl)
    c₀.scaling • Matrix.vecMulVec c₀.yg c₀.sx

@[simp]
theorem lmBaseM_nil : lmBaseM (m := m) (n := n) [] = 0 :=
  rfl

@[simp]
theorem lmBaseN_nil : lmBaseN (m := m) (n := n) [] = 0 :=
  rfl

@[simp]
theorem lmBaseM_singleton (c : CurvaturePair m n) :
    lmBaseM [c] = c.scaling • Matrix.vecMulVec c.yf c.sy :=
  rfl

@[simp]
theorem lmBaseN_singleton (c : CurvaturePair m n) :
    lmBaseN [c] = c.scaling • Matrix.vecMulVec c.yg c.sx :=
  rfl

@[simp]
theorem lmBaseM_cons_cons (c hd : CurvaturePair m n) (tl : List (CurvaturePair m n)) :
    lmBaseM (c :: hd :: tl) = lmBaseM (hd :: tl) :=
  rfl

@[simp]
theorem lmBaseN_cons_cons (c hd : CurvaturePair m n) (tl : List (CurvaturePair m n)) :
    lmBaseN (c :: hd :: tl) = lmBaseN (hd :: tl) :=
  rfl

/-- Explicit oldest-pair evaluation of `lmBaseM` on a nonempty history `pairs`. -/
theorem lmBaseM_eq_getLast {pairs : List (CurvaturePair m n)} (hne : pairs ≠ []) :
    lmBaseM pairs =
      (pairs.getLast hne).scaling •
        Matrix.vecMulVec (pairs.getLast hne).yf (pairs.getLast hne).sy := by
  cases pairs with
  | nil => exact absurd rfl hne
  | cons hd tl => rfl

/-- Explicit oldest-pair evaluation of `lmBaseN` on a nonempty history `pairs`. -/
theorem lmBaseN_eq_getLast {pairs : List (CurvaturePair m n)} (hne : pairs ≠ []) :
    lmBaseN pairs =
      (pairs.getLast hne).scaling •
        Matrix.vecMulVec (pairs.getLast hne).yg (pairs.getLast hne).sx := by
  cases pairs with
  | nil => exact absurd rfl hne
  | cons hd tl => rfl

/-- Limited-memory mixed-block matrix `M_k^{(ℓ)}` with an arbitrary initial matrix `H₀`. -/
noncomputable def lmBlockMWithBase (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) : Matrix (Fin m) (Fin n) ℝ :=
  Optimization.broydenMatrix H₀ (pairs.map CurvaturePair.toTripleM)

/-- Limited-memory mixed-block matrix `N_k^{(ℓ)}` with an arbitrary initial matrix `H₀`. -/
noncomputable def lmBlockNWithBase (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) : Matrix (Fin n) (Fin m) ℝ :=
  Optimization.broydenMatrix H₀ (pairs.map CurvaturePair.toTripleN)

/-- Definitional unfolding of `lmBlockMWithBase`. -/
theorem lmBlockMWithBase_def (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockMWithBase H₀ pairs =
      Optimization.broydenMatrix H₀ (pairs.map CurvaturePair.toTripleM) :=
  rfl

/-- Definitional unfolding of `lmBlockNWithBase`. -/
theorem lmBlockNWithBase_def (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockNWithBase H₀ pairs =
      Optimization.broydenMatrix H₀ (pairs.map CurvaturePair.toTripleN) :=
  rfl

@[simp]
theorem lmBlockMWithBase_nil (H₀ : Matrix (Fin m) (Fin n) ℝ) :
    lmBlockMWithBase H₀ [] = H₀ :=
  rfl

@[simp]
theorem lmBlockNWithBase_nil (H₀ : Matrix (Fin n) (Fin m) ℝ) :
    lmBlockNWithBase H₀ [] = H₀ :=
  rfl

@[simp]
theorem lmBlockMWithBase_cons (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (c : CurvaturePair m n) (tail : List (CurvaturePair m n)) :
    lmBlockMWithBase H₀ (c :: tail) =
      lmBlockMWithBase H₀ tail * c.projY + c.scaling • Matrix.vecMulVec c.yf c.sy :=
  rfl

@[simp]
theorem lmBlockNWithBase_cons (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (c : CurvaturePair m n) (tail : List (CurvaturePair m n)) :
    lmBlockNWithBase H₀ (c :: tail) =
      lmBlockNWithBase H₀ tail * c.projX + c.scaling • Matrix.vecMulVec c.yg c.sx :=
  rfl

/-- Limited-memory mixed-block approximation `M_k^{(ℓ)}` initialized at `lmBaseM pairs`. -/
noncomputable def lmBlockM (pairs : List (CurvaturePair m n)) : Matrix (Fin m) (Fin n) ℝ :=
  Optimization.broydenMatrix (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM)

/-- Limited-memory mixed-block approximation `N_k^{(ℓ)}` initialized at `lmBaseN pairs`. -/
noncomputable def lmBlockN (pairs : List (CurvaturePair m n)) : Matrix (Fin n) (Fin m) ℝ :=
  Optimization.broydenMatrix (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN)

/-- Definitional unfolding of `lmBlockM`. -/
theorem lmBlockM_def (pairs : List (CurvaturePair m n)) :
    lmBlockM pairs =
      Optimization.broydenMatrix (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM) :=
  rfl

/-- Definitional unfolding of `lmBlockN`. -/
theorem lmBlockN_def (pairs : List (CurvaturePair m n)) :
    lmBlockN pairs =
      Optimization.broydenMatrix (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN) :=
  rfl

/-- Equivalence between `lmBlockM pairs` and `lmBlockMWithBase (lmBaseM pairs) pairs`. -/
theorem lmBlockM_eq_withBase (pairs : List (CurvaturePair m n)) :
    lmBlockM pairs = lmBlockMWithBase (lmBaseM pairs) pairs :=
  rfl

/-- Equivalence between `lmBlockN pairs` and `lmBlockNWithBase (lmBaseN pairs) pairs`. -/
theorem lmBlockN_eq_withBase (pairs : List (CurvaturePair m n)) :
    lmBlockN pairs = lmBlockNWithBase (lmBaseN pairs) pairs :=
  rfl

@[simp]
theorem lmBlockM_nil : lmBlockM (m := m) (n := n) [] = 0 :=
  rfl

@[simp]
theorem lmBlockN_nil : lmBlockN (m := m) (n := n) [] = 0 :=
  rfl

/-- Explicit unrolled sum formula for `lmBlockMWithBase H₀ pairs` across the newest-first history
`pairs = [c_{k-1}, ..., c_{k-ℓ}]`. -/
theorem lmBlockMWithBase_eq_sum (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockMWithBase H₀ pairs =
      H₀ * ((pairs.reverse).map CurvaturePair.projY).prod +
        ∑ i : Fin pairs.length,
          ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).yf (pairs[i]).sy) *
            (((pairs.take i).reverse).map CurvaturePair.projY).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [lmBlockMWithBase_cons, ih, Matrix.add_mul, Matrix.sum_mul]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have hbase :
        H₀ * ((tail.reverse).map CurvaturePair.projY).prod * c.projY =
          H₀ * (((c :: tail).reverse).map CurvaturePair.projY).prod := by
      rw [Matrix.mul_assoc, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
    have hzero :
        ((c :: tail)[(0 : Fin (tail.length + 1))]).scaling •
            Matrix.vecMulVec ((c :: tail)[(0 : Fin (tail.length + 1))]).yf
              ((c :: tail)[(0 : Fin (tail.length + 1))]).sy *
            ((((c :: tail).take ((0 : Fin (tail.length + 1)) : ℕ)).reverse).map
              CurvaturePair.projY).prod =
          c.scaling • Matrix.vecMulVec c.yf c.sy := by
      simp
    have htail :
        ∀ i : Fin tail.length,
          ((c :: tail)[i.succ]).scaling •
              Matrix.vecMulVec ((c :: tail)[i.succ]).yf ((c :: tail)[i.succ]).sy *
              ((((c :: tail).take (i.succ : ℕ)).reverse).map CurvaturePair.projY).prod =
            ((tail[i]).scaling • Matrix.vecMulVec (tail[i]).yf (tail[i]).sy) *
              (((tail.take i).reverse).map CurvaturePair.projY).prod * c.projY := by
      intro i
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, Matrix.mul_assoc]
    rw [hbase, hzero]
    simp_rw [htail]
    abel

/-- Explicit unrolled sum formula for `lmBlockM pairs`. -/
theorem lmBlockM_eq_sum (pairs : List (CurvaturePair m n)) :
    lmBlockM pairs =
      lmBaseM pairs * ((pairs.reverse).map CurvaturePair.projY).prod +
        ∑ i : Fin pairs.length,
          ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).yf (pairs[i]).sy) *
            (((pairs.take i).reverse).map CurvaturePair.projY).prod :=
  lmBlockMWithBase_eq_sum (lmBaseM pairs) pairs

/-- Explicit unrolled sum formula for `lmBlockNWithBase H₀ pairs` across the newest-first history
`pairs = [c_{k-1}, ..., c_{k-ℓ}]`. -/
theorem lmBlockNWithBase_eq_sum (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockNWithBase H₀ pairs =
      H₀ * ((pairs.reverse).map CurvaturePair.projX).prod +
        ∑ i : Fin pairs.length,
          ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).yg (pairs[i]).sx) *
            (((pairs.take i).reverse).map CurvaturePair.projX).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [lmBlockNWithBase_cons, ih, Matrix.add_mul, Matrix.sum_mul]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    have hbase :
        H₀ * ((tail.reverse).map CurvaturePair.projX).prod * c.projX =
          H₀ * (((c :: tail).reverse).map CurvaturePair.projX).prod := by
      rw [Matrix.mul_assoc, List.reverse_cons, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
    have hzero :
        ((c :: tail)[(0 : Fin (tail.length + 1))]).scaling •
            Matrix.vecMulVec ((c :: tail)[(0 : Fin (tail.length + 1))]).yg
              ((c :: tail)[(0 : Fin (tail.length + 1))]).sx *
            ((((c :: tail).take ((0 : Fin (tail.length + 1)) : ℕ)).reverse).map
              CurvaturePair.projX).prod =
          c.scaling • Matrix.vecMulVec c.yg c.sx := by
      simp
    have htail :
        ∀ i : Fin tail.length,
          ((c :: tail)[i.succ]).scaling •
              Matrix.vecMulVec ((c :: tail)[i.succ]).yg ((c :: tail)[i.succ]).sx *
              ((((c :: tail).take (i.succ : ℕ)).reverse).map CurvaturePair.projX).prod =
            ((tail[i]).scaling • Matrix.vecMulVec (tail[i]).yg (tail[i]).sx) *
              (((tail.take i).reverse).map CurvaturePair.projX).prod * c.projX := by
      intro i
      simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, Matrix.mul_assoc]
    rw [hbase, hzero]
    simp_rw [htail]
    abel

/-- Explicit unrolled sum formula for `lmBlockN pairs`. -/
theorem lmBlockN_eq_sum (pairs : List (CurvaturePair m n)) :
    lmBlockN pairs =
      lmBaseN pairs * ((pairs.reverse).map CurvaturePair.projX).prod +
        ∑ i : Fin pairs.length,
          ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).yg (pairs[i]).sx) *
            (((pairs.take i).reverse).map CurvaturePair.projX).prod :=
  lmBlockNWithBase_eq_sum (lmBaseN pairs) pairs

private lemma transpose_reverse_map_projY_prod (pairs : List (CurvaturePair m n)) :
    (((pairs.reverse).map CurvaturePair.projY).prod)ᵀ =
      (pairs.map CurvaturePair.projY).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.transpose_mul, ih, (c.isSymm_projY).eq,
      List.map_cons, List.prod_cons]

private lemma transpose_reverse_map_projX_prod (pairs : List (CurvaturePair m n)) :
    (((pairs.reverse).map CurvaturePair.projX).prod)ᵀ =
      (pairs.map CurvaturePair.projX).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Matrix.transpose_mul, ih, (c.isSymm_projX).eq,
      List.map_cons, List.prod_cons]

/-- Explicit unrolled sum formula for the transpose `(lmBlockMWithBase H₀ pairs)ᵀ`. -/
theorem transpose_lmBlockMWithBase_eq_sum (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) :
    (lmBlockMWithBase H₀ pairs)ᵀ =
      (pairs.map CurvaturePair.projY).prod * H₀ᵀ +
        ∑ i : Fin pairs.length,
          ((pairs.take i).map CurvaturePair.projY).prod *
            ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).sy (pairs[i]).yf) := by
  rw [lmBlockMWithBase_eq_sum, Matrix.transpose_add, Matrix.transpose_mul,
    transpose_reverse_map_projY_prod, Matrix.transpose_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.transpose_mul, transpose_reverse_map_projY_prod, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

/-- Explicit unrolled sum formula for the transpose `(lmBlockM pairs)ᵀ`. -/
theorem transpose_lmBlockM_eq_sum (pairs : List (CurvaturePair m n)) :
    (lmBlockM pairs)ᵀ =
      (pairs.map CurvaturePair.projY).prod * (lmBaseM pairs)ᵀ +
        ∑ i : Fin pairs.length,
          ((pairs.take i).map CurvaturePair.projY).prod *
            ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).sy (pairs[i]).yf) :=
  transpose_lmBlockMWithBase_eq_sum (lmBaseM pairs) pairs

/-- Explicit unrolled sum formula for the transpose `(lmBlockNWithBase H₀ pairs)ᵀ`. -/
theorem transpose_lmBlockNWithBase_eq_sum (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) :
    (lmBlockNWithBase H₀ pairs)ᵀ =
      (pairs.map CurvaturePair.projX).prod * H₀ᵀ +
        ∑ i : Fin pairs.length,
          ((pairs.take i).map CurvaturePair.projX).prod *
            ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).sx (pairs[i]).yg) := by
  rw [lmBlockNWithBase_eq_sum, Matrix.transpose_add, Matrix.transpose_mul,
    transpose_reverse_map_projX_prod, Matrix.transpose_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Matrix.transpose_mul, transpose_reverse_map_projX_prod, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec]

/-- Explicit unrolled sum formula for the transpose `(lmBlockN pairs)ᵀ`. -/
theorem transpose_lmBlockN_eq_sum (pairs : List (CurvaturePair m n)) :
    (lmBlockN pairs)ᵀ =
      (pairs.map CurvaturePair.projX).prod * (lmBaseN pairs)ᵀ +
        ∑ i : Fin pairs.length,
          ((pairs.take i).map CurvaturePair.projX).prod *
            ((pairs[i]).scaling • Matrix.vecMulVec (pairs[i]).sx (pairs[i]).yg) :=
  transpose_lmBlockNWithBase_eq_sum (lmBaseN pairs) pairs

private lemma broydenProjectorProd_map_toTripleM_eq (pairs : List (CurvaturePair m n)) :
    Optimization.broydenProjectorProd (pairs.map CurvaturePair.toTripleM) =
      ((pairs.reverse).map CurvaturePair.projY).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [List.map_cons, Optimization.broydenProjectorProd_cons, ih, List.reverse_cons,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rfl

private lemma broydenProjectorProd_map_toTripleN_eq (pairs : List (CurvaturePair m n)) :
    Optimization.broydenProjectorProd (pairs.map CurvaturePair.toTripleN) =
      ((pairs.reverse).map CurvaturePair.projX).prod := by
  induction pairs with
  | nil => simp
  | cons c tail ih =>
    rw [List.map_cons, Optimization.broydenProjectorProd_cons, ih, List.reverse_cons,
      List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rfl

/-- Base-difference telescoping identity for `M_k^{(ℓ)}`: changing the initial matrix from
`M_prev` to `H₀` satisfies
`lmBlockMWithBase M_prev pairs - lmBlockMWithBase H₀ pairs =
(M_prev - H₀) * ((pairs.reverse).map CurvaturePair.projY).prod`. -/
theorem lmBlockMWithBase_sub_eq (M_prev H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockMWithBase M_prev pairs - lmBlockMWithBase H₀ pairs =
      (M_prev - H₀) * ((pairs.reverse).map CurvaturePair.projY).prod := by
  rw [lmBlockMWithBase_def, lmBlockMWithBase_def, Optimization.broydenMatrix_sub_eq,
    broydenProjectorProd_map_toTripleM_eq]

/-- Base-difference telescoping identity for `N_k^{(ℓ)}`: changing the initial matrix from
`N_prev` to `H₀` satisfies
`lmBlockNWithBase N_prev pairs - lmBlockNWithBase H₀ pairs =
(N_prev - H₀) * ((pairs.reverse).map CurvaturePair.projX).prod`. -/
theorem lmBlockNWithBase_sub_eq (N_prev H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) :
    lmBlockNWithBase N_prev pairs - lmBlockNWithBase H₀ pairs =
      (N_prev - H₀) * ((pairs.reverse).map CurvaturePair.projX).prod := by
  rw [lmBlockNWithBase_def, lmBlockNWithBase_def, Optimization.broydenMatrix_sub_eq,
    broydenProjectorProd_map_toTripleN_eq]

/-- Alternative rank-one base `\hat{H}_0^k = p_{k-ℓ-1} y_{k-ℓ-1}^f (s_{k-ℓ-1}^y)ᵀ` built from
the curvature pair `cPrev` immediately preceding the memory window. -/
noncomputable def hatBaseM (cPrev : CurvaturePair m n) : Matrix (Fin m) (Fin n) ℝ :=
  cPrev.scaling • Matrix.vecMulVec cPrev.yf cPrev.sy

/-- Alternative rank-one base `\hat{H}_0^k = p_{k-ℓ-1} y_{k-ℓ-1}^g (s_{k-ℓ-1}^x)ᵀ` built from
the curvature pair `cPrev` immediately preceding the memory window. -/
noncomputable def hatBaseN (cPrev : CurvaturePair m n) : Matrix (Fin n) (Fin m) ℝ :=
  cPrev.scaling • Matrix.vecMulVec cPrev.yg cPrev.sx

/-- Telescoping identity between the full update over `pairs ++ [cPrev]` starting from `M_prev`
and the truncated update over `pairs` initialized at `hatBaseM cPrev`:
`lmBlockMWithBase M_prev (pairs ++ [cPrev]) - lmBlockMWithBase (hatBaseM cPrev) pairs =
M_prev * (((pairs ++ [cPrev]).reverse).map CurvaturePair.projY).prod`. -/
theorem lmBlockM_append_sub_hatBaseM (M_prev : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) (cPrev : CurvaturePair m n) :
    lmBlockMWithBase M_prev (pairs ++ [cPrev]) - lmBlockMWithBase (hatBaseM cPrev) pairs =
      M_prev * (((pairs ++ [cPrev]).reverse).map CurvaturePair.projY).prod := by
  rw [lmBlockMWithBase_def, List.map_append, List.map_singleton,
    Optimization.broydenMatrix_append_singleton]
  have hsub :
      Optimization.broydenUpdate M_prev cPrev.toTripleM.1 cPrev.toTripleM.2.1
          cPrev.toTripleM.2.2 -
        hatBaseM cPrev = M_prev * cPrev.projY := by
    rw [Optimization.broydenUpdate_def, hatBaseM]
    change (M_prev * cPrev.projY + cPrev.scaling • Matrix.vecMulVec cPrev.yf cPrev.sy) -
      cPrev.scaling • Matrix.vecMulVec cPrev.yf cPrev.sy = M_prev * cPrev.projY
    exact add_sub_cancel_right _ _
  change lmBlockMWithBase (Optimization.broydenUpdate M_prev cPrev.toTripleM.1
      cPrev.toTripleM.2.1 cPrev.toTripleM.2.2) pairs -
    lmBlockMWithBase (hatBaseM cPrev) pairs = _
  rw [lmBlockMWithBase_sub_eq, hsub, Matrix.mul_assoc, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons]

/-- Telescoping identity between the full update over `pairs ++ [cPrev]` starting from `N_prev`
and the truncated update over `pairs` initialized at `hatBaseN cPrev`:
`lmBlockNWithBase N_prev (pairs ++ [cPrev]) - lmBlockNWithBase (hatBaseN cPrev) pairs =
N_prev * (((pairs ++ [cPrev]).reverse).map CurvaturePair.projX).prod`. -/
theorem lmBlockN_append_sub_hatBaseN (N_prev : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) (cPrev : CurvaturePair m n) :
    lmBlockNWithBase N_prev (pairs ++ [cPrev]) - lmBlockNWithBase (hatBaseN cPrev) pairs =
      N_prev * (((pairs ++ [cPrev]).reverse).map CurvaturePair.projX).prod := by
  rw [lmBlockNWithBase_def, List.map_append, List.map_singleton,
    Optimization.broydenMatrix_append_singleton]
  have hsub :
      Optimization.broydenUpdate N_prev cPrev.toTripleN.1 cPrev.toTripleN.2.1
          cPrev.toTripleN.2.2 -
        hatBaseN cPrev = N_prev * cPrev.projX := by
    rw [Optimization.broydenUpdate_def, hatBaseN]
    change (N_prev * cPrev.projX + cPrev.scaling • Matrix.vecMulVec cPrev.yg cPrev.sx) -
      cPrev.scaling • Matrix.vecMulVec cPrev.yg cPrev.sx = N_prev * cPrev.projX
    exact add_sub_cancel_right _ _
  change lmBlockNWithBase (Optimization.broydenUpdate N_prev cPrev.toTripleN.1
      cPrev.toTripleN.2.1 cPrev.toTripleN.2.2) pairs -
    lmBlockNWithBase (hatBaseN cPrev) pairs = _
  rw [lmBlockNWithBase_sub_eq, hsub, Matrix.mul_assoc, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons]

section OpNormBounds

open scoped Matrix.Norms.L2Operator

private lemma triplesM_cond (pairs : List (CurvaturePair m n)) :
    ∀ t ∈ pairs.map CurvaturePair.toTripleM, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
  exact ⟨c.scaling_nonneg, c.scaling_mul_sy_dot_le_one⟩

private lemma triplesN_cond (pairs : List (CurvaturePair m n)) :
    ∀ t ∈ pairs.map CurvaturePair.toTripleN, 0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 := by
  intro t ht
  rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
  exact ⟨c.scaling_nonneg, c.scaling_mul_sx_dot_le_one⟩

/-- Operator-norm error bound under base substitution for `M_k^{(ℓ)}`:
`‖lmBlockMWithBase M_prev pairs - lmBlockMWithBase H₀ pairs‖ ≤ ‖M_prev - H₀‖`. -/
theorem l2_opNorm_lmBlockMWithBase_sub_le (M_prev H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) :
    ‖lmBlockMWithBase M_prev pairs - lmBlockMWithBase H₀ pairs‖ ≤ ‖M_prev - H₀‖ :=
  Optimization.l2_opNorm_broydenMatrix_sub_le M_prev H₀ (triplesM_cond pairs)

/-- Operator-norm error bound under base substitution for `N_k^{(ℓ)}`:
`‖lmBlockNWithBase N_prev pairs - lmBlockNWithBase H₀ pairs‖ ≤ ‖N_prev - H₀‖`. -/
theorem l2_opNorm_lmBlockNWithBase_sub_le (N_prev H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) :
    ‖lmBlockNWithBase N_prev pairs - lmBlockNWithBase H₀ pairs‖ ≤ ‖N_prev - H₀‖ :=
  Optimization.l2_opNorm_broydenMatrix_sub_le N_prev H₀ (triplesN_cond pairs)

/-- Sharper operator-norm truncation bound for `M_k^{(ℓ)}` with preceding-pair base `hatBaseM`:
`‖lmBlockMWithBase M_prev (pairs ++ [cPrev]) - lmBlockMWithBase (hatBaseM cPrev) pairs‖ ≤
‖M_prev‖`. -/
theorem l2_opNorm_lmBlockM_append_sub_hatBaseM_le (M_prev : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) (cPrev : CurvaturePair m n) :
    ‖lmBlockMWithBase M_prev (pairs ++ [cPrev]) - lmBlockMWithBase (hatBaseM cPrev) pairs‖ ≤
      ‖M_prev‖ := by
  rw [lmBlockM_append_sub_hatBaseM, ← broydenProjectorProd_map_toTripleM_eq]
  calc
    ‖M_prev * Optimization.broydenProjectorProd ((pairs ++ [cPrev]).map CurvaturePair.toTripleM)‖
      ≤ ‖M_prev‖ *
          ‖Optimization.broydenProjectorProd ((pairs ++ [cPrev]).map CurvaturePair.toTripleM)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ ‖M_prev‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Optimization.l2_opNorm_broydenProjectorProd_le_one (triplesM_cond (pairs ++ [cPrev])))
          (norm_nonneg _)
    _ = ‖M_prev‖ := mul_one _

/-- Sharper operator-norm truncation bound for `N_k^{(ℓ)}` with preceding-pair base `hatBaseN`:
`‖lmBlockNWithBase N_prev (pairs ++ [cPrev]) - lmBlockNWithBase (hatBaseN cPrev) pairs‖ ≤
‖N_prev‖`. -/
theorem l2_opNorm_lmBlockN_append_sub_hatBaseN_le (N_prev : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) (cPrev : CurvaturePair m n) :
    ‖lmBlockNWithBase N_prev (pairs ++ [cPrev]) - lmBlockNWithBase (hatBaseN cPrev) pairs‖ ≤
      ‖N_prev‖ := by
  rw [lmBlockN_append_sub_hatBaseN, ← broydenProjectorProd_map_toTripleN_eq]
  calc
    ‖N_prev * Optimization.broydenProjectorProd ((pairs ++ [cPrev]).map CurvaturePair.toTripleN)‖
      ≤ ‖N_prev‖ *
          ‖Optimization.broydenProjectorProd ((pairs ++ [cPrev]).map CurvaturePair.toTripleN)‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ ‖N_prev‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (Optimization.l2_opNorm_broydenProjectorProd_le_one (triplesN_cond (pairs ++ [cPrev])))
          (norm_nonneg _)
    _ = ‖N_prev‖ := mul_one _

private lemma euclideanSpace_norm_sq_eq_dotProduct {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma norm_sy_le_norm_sw (c : CurvaturePair m n) :
    ‖WithLp.toLp 2 c.sy‖ ≤ ‖WithLp.toLp 2 c.sw‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct,
    c.sw_dotProduct_sw]
  linarith [CurvaturePair.dotProduct_self_nonneg c.sx]

private lemma norm_sx_le_norm_sw (c : CurvaturePair m n) :
    ‖WithLp.toLp 2 c.sx‖ ≤ ‖WithLp.toLp 2 c.sw‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [euclideanSpace_norm_sq_eq_dotProduct, euclideanSpace_norm_sq_eq_dotProduct,
    c.sw_dotProduct_sw]
  linarith [CurvaturePair.dotProduct_self_nonneg c.sy]

private lemma l2_opNorm_scaling_vecMulVec_le {d₁ d₂ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (c : CurvaturePair m n) (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ)
    (hu : ‖WithLp.toLp 2 u‖ ≤ C * ‖WithLp.toLp 2 c.sw‖)
    (hv : ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 c.sw‖) :
    ‖c.scaling • Matrix.vecMulVec u v‖ ≤ C := by
  by_cases hsw : c.sw = 0
  · have hscal : c.scaling = 0 := by simp [CurvaturePair.scaling, hsw]
    rw [hscal, zero_smul, norm_zero]
    exact hC
  · set w : EuclideanSpace ℝ (Fin (m + n)) := WithLp.toLp 2 c.sw
    have hw_ne : w ≠ 0 := fun h ↦ hsw (congrArg WithLp.ofLp h)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hsw_sq : c.sw ⬝ᵥ c.sw = ‖w‖ ^ 2 :=
      (euclideanSpace_norm_sq_eq_dotProduct w).symm
    rw [norm_smul, Real.norm_of_nonneg c.scaling_nonneg, Optimization.l2_opNorm_vecMulVec_eq,
      CurvaturePair.scaling_def, hsw_sq]
    calc
      (1 / ‖w‖ ^ 2) * (‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖)
        ≤ (1 / ‖w‖ ^ 2) * ((C * ‖w‖) * ‖w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hu hv (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)))
            (div_nonneg zero_le_one (sq_nonneg _))
      _ = C := by
          have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hw_pos.ne'
          field_simp [hw2_ne]

/-- Euclidean norm bound on `yf` for `mkCurvaturePair` under an `Lx`-Lipschitz gradient
difference bound relative to the joint step `sw`. -/
theorem norm_mkCurvaturePair_yf_le {εx εy Lx : ℝ}
    {x₀ x₁ gx₀ gx₁ : Fin m → ℝ} {y₀ y₁ gy₀ gy₁ : Fin n → ℝ}
    (hgrad : ‖WithLp.toLp 2 (gx₁ - gx₀)‖ ≤
      Lx * ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sw‖) :
    ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).yf‖ ≤
      (Lx + |εx|) *
        ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sw‖ := by
  set c := mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁
  have hdecomp : WithLp.toLp 2 c.yf = WithLp.toLp 2 (gx₁ - gx₀) - εx • WithLp.toLp 2 c.sx := rfl
  rw [hdecomp]
  calc
    ‖WithLp.toLp 2 (gx₁ - gx₀) - εx • WithLp.toLp 2 c.sx‖
      ≤ ‖WithLp.toLp 2 (gx₁ - gx₀)‖ + ‖εx • WithLp.toLp 2 c.sx‖ := norm_sub_le _ _
    _ = ‖WithLp.toLp 2 (gx₁ - gx₀)‖ + |εx| * ‖WithLp.toLp 2 c.sx‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Lx * ‖WithLp.toLp 2 c.sw‖ + |εx| * ‖WithLp.toLp 2 c.sw‖ :=
        add_le_add hgrad (mul_le_mul_of_nonneg_left (norm_sx_le_norm_sw c) (abs_nonneg εx))
    _ = (Lx + |εx|) * ‖WithLp.toLp 2 c.sw‖ := by ring

/-- Euclidean norm bound on `yg` for `mkCurvaturePair` under an `Ly`-Lipschitz gradient
difference bound relative to the joint step `sw`. -/
theorem norm_mkCurvaturePair_yg_le {εx εy Ly : ℝ}
    {x₀ x₁ gx₀ gx₁ : Fin m → ℝ} {y₀ y₁ gy₀ gy₁ : Fin n → ℝ}
    (hgrad : ‖WithLp.toLp 2 (gy₁ - gy₀)‖ ≤
      Ly * ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sw‖) :
    ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).yg‖ ≤
      (Ly + |εy|) *
        ‖WithLp.toLp 2 (mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁).sw‖ := by
  set c := mkCurvaturePair εx εy x₀ x₁ gx₀ gx₁ y₀ y₁ gy₀ gy₁
  have hdecomp : WithLp.toLp 2 c.yg = WithLp.toLp 2 (gy₁ - gy₀) - εy • WithLp.toLp 2 c.sy := rfl
  rw [hdecomp]
  calc
    ‖WithLp.toLp 2 (gy₁ - gy₀) - εy • WithLp.toLp 2 c.sy‖
      ≤ ‖WithLp.toLp 2 (gy₁ - gy₀)‖ + ‖εy • WithLp.toLp 2 c.sy‖ := norm_sub_le _ _
    _ = ‖WithLp.toLp 2 (gy₁ - gy₀)‖ + |εy| * ‖WithLp.toLp 2 c.sy‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ Ly * ‖WithLp.toLp 2 c.sw‖ + |εy| * ‖WithLp.toLp 2 c.sw‖ :=
        add_le_add hgrad (mul_le_mul_of_nonneg_left (norm_sy_le_norm_sw c) (abs_nonneg εy))
    _ = (Ly + |εy|) * ‖WithLp.toLp 2 c.sw‖ := by ring

/-- `ℓ²` operator-norm bound for a single rank-one term `p_k y_k^f (s_k^y)ᵀ`:
if `‖WithLp.toLp 2 c.yf‖ ≤ C * ‖WithLp.toLp 2 c.sw‖` with `0 ≤ C`, then
`‖c.scaling • Matrix.vecMulVec c.yf c.sy‖ ≤ C`. -/
theorem l2_opNorm_scaling_vecMulVec_yf_sy_le {C : ℝ} (hC : 0 ≤ C) (c : CurvaturePair m n)
    (hyf : ‖WithLp.toLp 2 c.yf‖ ≤ C * ‖WithLp.toLp 2 c.sw‖) :
    ‖c.scaling • Matrix.vecMulVec c.yf c.sy‖ ≤ C :=
  l2_opNorm_scaling_vecMulVec_le hC c c.yf c.sy hyf (norm_sy_le_norm_sw c)

/-- `ℓ²` operator-norm bound for a single rank-one term `p_k y_k^g (s_k^x)ᵀ`:
if `‖WithLp.toLp 2 c.yg‖ ≤ C * ‖WithLp.toLp 2 c.sw‖` with `0 ≤ C`, then
`‖c.scaling • Matrix.vecMulVec c.yg c.sx‖ ≤ C`. -/
theorem l2_opNorm_scaling_vecMulVec_yg_sx_le {C : ℝ} (hC : 0 ≤ C) (c : CurvaturePair m n)
    (hyg : ‖WithLp.toLp 2 c.yg‖ ≤ C * ‖WithLp.toLp 2 c.sw‖) :
    ‖c.scaling • Matrix.vecMulVec c.yg c.sx‖ ≤ C :=
  l2_opNorm_scaling_vecMulVec_le hC c c.yg c.sx hyg (norm_sx_le_norm_sw c)

/-- Uniform `ℓ²` operator-norm bound for `lmBlockM pairs`:
`‖lmBlockM pairs‖ ≤ (pairs.length + 1 : ℝ) * C` whenever `0 ≤ C` and every pair `c ∈ pairs`
satisfies `‖WithLp.toLp 2 c.yf‖ ≤ C * ‖WithLp.toLp 2 c.sw‖`. -/
theorem l2_opNorm_lmBlockM_le {C : ℝ} (hC : 0 ≤ C) (pairs : List (CurvaturePair m n))
    (hc : ∀ c ∈ pairs, ‖WithLp.toLp 2 c.yf‖ ≤ C * ‖WithLp.toLp 2 c.sw‖) :
    ‖lmBlockM pairs‖ ≤ (pairs.length + 1 : ℝ) * C := by
  have hbase : ‖lmBaseM pairs‖ ≤ C := by
    by_cases hne : pairs = []
    · subst hne
      simpa using hC
    · rw [lmBaseM_eq_getLast hne]
      exact l2_opNorm_scaling_vecMulVec_yf_sy_le hC (pairs.getLast hne)
        (hc _ (List.getLast_mem hne))
  have htriples :
      ∀ t ∈ pairs.map CurvaturePair.toTripleM,
        0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 ∧ ‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ ≤ C := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨c, hcmem, rfl⟩
    exact ⟨c.scaling_nonneg, c.scaling_mul_sy_dot_le_one,
      l2_opNorm_scaling_vecMulVec_yf_sy_le hC c (hc c hcmem)⟩
  have hle := Optimization.l2_opNorm_broydenMatrix_le hC hbase htriples
  simpa [lmBlockM_def] using hle

/-- Uniform `ℓ²` operator-norm bound for `lmBlockN pairs`:
`‖lmBlockN pairs‖ ≤ (pairs.length + 1 : ℝ) * C` whenever `0 ≤ C` and every pair `c ∈ pairs`
satisfies `‖WithLp.toLp 2 c.yg‖ ≤ C * ‖WithLp.toLp 2 c.sw‖`. -/
theorem l2_opNorm_lmBlockN_le {C : ℝ} (hC : 0 ≤ C) (pairs : List (CurvaturePair m n))
    (hc : ∀ c ∈ pairs, ‖WithLp.toLp 2 c.yg‖ ≤ C * ‖WithLp.toLp 2 c.sw‖) :
    ‖lmBlockN pairs‖ ≤ (pairs.length + 1 : ℝ) * C := by
  have hbase : ‖lmBaseN pairs‖ ≤ C := by
    by_cases hne : pairs = []
    · subst hne
      simpa using hC
    · rw [lmBaseN_eq_getLast hne]
      exact l2_opNorm_scaling_vecMulVec_yg_sx_le hC (pairs.getLast hne)
        (hc _ (List.getLast_mem hne))
  have htriples :
      ∀ t ∈ pairs.map CurvaturePair.toTripleN,
        0 ≤ t.1 ∧ t.1 * (t.2.1 ⬝ᵥ t.2.1) ≤ 1 ∧ ‖t.1 • Matrix.vecMulVec t.2.2 t.2.1‖ ≤ C := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨c, hcmem, rfl⟩
    exact ⟨c.scaling_nonneg, c.scaling_mul_sx_dot_le_one,
      l2_opNorm_scaling_vecMulVec_yg_sx_le hC c (hc c hcmem)⟩
  have hle := Optimization.l2_opNorm_broydenMatrix_le hC hbase htriples
  simpa [lmBlockN_def] using hle

end OpNormBounds

end LimitedMemoryBlocks

/-! ### Section 3: Adapted Direct and Transpose Two-Loop Recursions -/

section TwoLoopRecursions

/-- Adapted direct rectangular two-loop recursion computing `B *ᵥ q` from base matrix `H₀`,
newest-first history `triples`, and vector `q` via `Optimization.broydenDirectForwardSweep`. -/
noncomputable def twoLoopDirectK {ι κ : Type*} [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) : ι → ℝ :=
  Optimization.broydenDirectForwardSweep H₀ triples q

/-- Definitional unfolding of `twoLoopDirectK`. -/
theorem twoLoopDirectK_def {ι κ : Type*} [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    twoLoopDirectK H₀ triples q = Optimization.broydenDirectForwardSweep H₀ triples q :=
  rfl

/-- Adapted transpose rectangular two-loop recursion computing `Bᵀ *ᵥ q` from base matrix `H₀`,
newest-first history `triples`, and vector `q` via
`Optimization.broydenTransposeForwardSweep`. -/
noncomputable def twoLoopTransposeK {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) : κ → ℝ :=
  Optimization.broydenTransposeForwardSweep H₀ triples q

/-- Definitional unfolding of `twoLoopTransposeK`. -/
theorem twoLoopTransposeK_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    twoLoopTransposeK H₀ triples q = Optimization.broydenTransposeForwardSweep H₀ triples q :=
  rfl

/-- Equivalence between `twoLoopDirectK` and `Optimization.broydenTwoLoopDirect`. -/
theorem twoLoopDirectK_eq_broydenTwoLoopDirect {ι κ : Type*} [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : κ → ℝ) :
    twoLoopDirectK H₀ triples q = Optimization.broydenTwoLoopDirect H₀ triples q :=
  (Optimization.broydenTwoLoopDirect_eq_forwardSweep H₀ triples q).symm

/-- Equivalence between `twoLoopTransposeK` and `Optimization.broydenTwoLoopTranspose`. -/
theorem twoLoopTransposeK_eq_broydenTwoLoopTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (H₀ : Matrix ι κ ℝ) (triples : List (ℝ × (κ → ℝ) × (ι → ℝ))) (q : ι → ℝ) :
    twoLoopTransposeK H₀ triples q = Optimization.broydenTwoLoopTranspose H₀ triples q :=
  (Optimization.broydenTwoLoopTranspose_eq_forwardSweep H₀ triples q).symm

variable {m n : ℕ}

/-- Exact computation of `lmBlockMWithBase H₀ pairs *ᵥ q` via `twoLoopDirectK`. -/
theorem twoLoopDirectK_M_withBase_eq (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) (q : Fin n → ℝ) :
    twoLoopDirectK H₀ (pairs.map CurvaturePair.toTripleM) q =
      lmBlockMWithBase H₀ pairs *ᵥ q := by
  rw [twoLoopDirectK_eq_broydenTwoLoopDirect,
    Optimization.broydenTwoLoopDirect_eq_broydenMatrix_mulVec, lmBlockMWithBase_def]

/-- Exact computation of `lmBlockNWithBase H₀ pairs *ᵥ q` via `twoLoopDirectK`. -/
theorem twoLoopDirectK_N_withBase_eq (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) (q : Fin m → ℝ) :
    twoLoopDirectK H₀ (pairs.map CurvaturePair.toTripleN) q =
      lmBlockNWithBase H₀ pairs *ᵥ q := by
  rw [twoLoopDirectK_eq_broydenTwoLoopDirect,
    Optimization.broydenTwoLoopDirect_eq_broydenMatrix_mulVec, lmBlockNWithBase_def]

/-- Exact computation of `(lmBlockMWithBase H₀ pairs)ᵀ *ᵥ q` via `twoLoopTransposeK`. -/
theorem twoLoopTransposeK_M_withBase_eq (H₀ : Matrix (Fin m) (Fin n) ℝ)
    (pairs : List (CurvaturePair m n)) (q : Fin m → ℝ) :
    twoLoopTransposeK H₀ (pairs.map CurvaturePair.toTripleM) q =
      (lmBlockMWithBase H₀ pairs)ᵀ *ᵥ q := by
  rw [twoLoopTransposeK_eq_broydenTwoLoopTranspose,
    Optimization.broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec, lmBlockMWithBase_def]

/-- Exact computation of `(lmBlockNWithBase H₀ pairs)ᵀ *ᵥ q` via `twoLoopTransposeK`. -/
theorem twoLoopTransposeK_N_withBase_eq (H₀ : Matrix (Fin n) (Fin m) ℝ)
    (pairs : List (CurvaturePair m n)) (q : Fin n → ℝ) :
    twoLoopTransposeK H₀ (pairs.map CurvaturePair.toTripleN) q =
      (lmBlockNWithBase H₀ pairs)ᵀ *ᵥ q := by
  rw [twoLoopTransposeK_eq_broydenTwoLoopTranspose,
    Optimization.broydenTwoLoopTranspose_eq_transpose_broydenMatrix_mulVec, lmBlockNWithBase_def]

/-- Exact computation of `lmBlockM pairs *ᵥ q` (e.g., for `q = ∂_y g(w_k)`) via `twoLoopDirectK`. -/
theorem twoLoopDirectK_M_eq (pairs : List (CurvaturePair m n)) (q : Fin n → ℝ) :
    twoLoopDirectK (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM) q =
      lmBlockM pairs *ᵥ q :=
  twoLoopDirectK_M_withBase_eq (lmBaseM pairs) pairs q

/-- Exact computation of `lmBlockN pairs *ᵥ q` (e.g., for `q = ∂_x f(w_k)`) via `twoLoopDirectK`. -/
theorem twoLoopDirectK_N_eq (pairs : List (CurvaturePair m n)) (q : Fin m → ℝ) :
    twoLoopDirectK (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN) q =
      lmBlockN pairs *ᵥ q :=
  twoLoopDirectK_N_withBase_eq (lmBaseN pairs) pairs q

/-- Exact computation of `(lmBlockM pairs)ᵀ *ᵥ q` (e.g., for `q = ∂_x f(w_k)`) via
`twoLoopTransposeK`. -/
theorem twoLoopTransposeK_M_eq (pairs : List (CurvaturePair m n)) (q : Fin m → ℝ) :
    twoLoopTransposeK (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM) q =
      (lmBlockM pairs)ᵀ *ᵥ q :=
  twoLoopTransposeK_M_withBase_eq (lmBaseM pairs) pairs q

/-- Exact computation of `(lmBlockN pairs)ᵀ *ᵥ q` (e.g., for `q = ∂_y g(w_k)`) via
`twoLoopTransposeK`. -/
theorem twoLoopTransposeK_N_eq (pairs : List (CurvaturePair m n)) (q : Fin n → ℝ) :
    twoLoopTransposeK (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN) q =
      (lmBlockN pairs)ᵀ *ᵥ q :=
  twoLoopTransposeK_N_withBase_eq (lmBaseN pairs) pairs q

end TwoLoopRecursions

/-! ### Section 4: Matrix-Form vs. Matrix-Free LM-LRSGA Update and EMA Variant -/

section LMLRSGAStep

variable {m n : ℕ}

/-- Limited-memory antisymmetric Hessian approximation `\alpha_k^{(ℓ)}` on `Fin (m + n)` built
from `lmBlockM pairs` and `lmBlockN pairs`. -/
noncomputable def lmSkewMatrix (pairs : List (CurvaturePair m n)) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  GameTheory.blockSkewFin ((1 / 2 : ℝ) • (lmBlockM pairs - (lmBlockN pairs)ᵀ))

/-- Definitional unfolding of `lmSkewMatrix`. -/
theorem lmSkewMatrix_def (pairs : List (CurvaturePair m n)) :
    lmSkewMatrix pairs =
      GameTheory.blockSkewFin ((1 / 2 : ℝ) • (lmBlockM pairs - (lmBlockN pairs)ᵀ)) :=
  rfl

/-- Antisymmetry of `lmSkewMatrix pairs`: `(lmSkewMatrix pairs)ᵀ = -lmSkewMatrix pairs`. -/
theorem transpose_lmSkewMatrix (pairs : List (CurvaturePair m n)) :
    (lmSkewMatrix pairs)ᵀ = -lmSkewMatrix pairs :=
  GameTheory.transpose_blockSkewFin _

section SkewOpNorm

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_transpose_real {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix p q ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  have hconj : Aᵀ = Aᴴ := by
    ext i j
    simp
  rw [hconj, Matrix.l2_opNorm_conjTranspose]

/-- Exact `ℓ²` operator norm of `lmSkewMatrix pairs`:
`‖lmSkewMatrix pairs‖ = (1 / 2 : ℝ) * ‖lmBlockM pairs - (lmBlockN pairs)ᵀ‖`. -/
theorem l2_opNorm_lmSkewMatrix_eq (pairs : List (CurvaturePair m n)) :
    ‖lmSkewMatrix pairs‖ = (1 / 2 : ℝ) * ‖lmBlockM pairs - (lmBlockN pairs)ᵀ‖ := by
  rw [lmSkewMatrix_def, GameTheory.l2_opNorm_blockSkewFin, norm_smul,
    Real.norm_of_nonneg (by positivity)]

/-- `ℓ²` operator-norm upper bound for `lmSkewMatrix pairs`:
`‖lmSkewMatrix pairs‖ ≤ (1 / 2 : ℝ) * (‖lmBlockM pairs‖ + ‖lmBlockN pairs‖)`. -/
theorem l2_opNorm_lmSkewMatrix_le (pairs : List (CurvaturePair m n)) :
    ‖lmSkewMatrix pairs‖ ≤ (1 / 2 : ℝ) * (‖lmBlockM pairs‖ + ‖lmBlockN pairs‖) := by
  rw [l2_opNorm_lmSkewMatrix_eq]
  have htri : ‖lmBlockM pairs - (lmBlockN pairs)ᵀ‖ ≤
      ‖lmBlockM pairs‖ + ‖(lmBlockN pairs)ᵀ‖ :=
    norm_sub_le _ _
  rw [l2_opNorm_transpose_real] at htri
  linarith

end SkewOpNorm

/-- Matrix-form LM-LRSGA step `w_{k+1} = w_k - η (I - τ \alpha_k^{(ℓ)}) grad` on
`EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def lmLrsgaMatrixStep (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (w grad : EuclideanSpace ℝ (Fin (m + n))) : EuclideanSpace ℝ (Fin (m + n)) :=
  w - η • WithLp.toLp 2 ((1 - τ • lmSkewMatrix pairs) *ᵥ grad.ofLp)

/-- Definitional unfolding of `lmLrsgaMatrixStep`. -/
theorem lmLrsgaMatrixStep_def (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (w grad : EuclideanSpace ℝ (Fin (m + n))) :
    lmLrsgaMatrixStep pairs η τ w grad =
      w - η • WithLp.toLp 2 ((1 - τ • lmSkewMatrix pairs) *ᵥ grad.ofLp) :=
  rfl

/-- Matrix-free two-loop LM-LRSGA step computing `(x_{k+1}, y_{k+1})` solely from four calls to
`twoLoopDirectK` and `twoLoopTransposeK`, without forming `lmBlockM`, `lmBlockN`, or
`lmSkewMatrix`. -/
noncomputable def lmLrsgaTwoLoopStep (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (gradX : Fin m → ℝ) (gradY : Fin n → ℝ) :
    (Fin m → ℝ) × (Fin n → ℝ) :=
  let triplesM := pairs.map CurvaturePair.toTripleM
  let triplesN := pairs.map CurvaturePair.toTripleN
  let baseM := lmBaseM pairs
  let baseN := lmBaseN pairs
  let mGradY := twoLoopDirectK baseM triplesM gradY
  let nTGradY := twoLoopTransposeK baseN triplesN gradY
  let nGradX := twoLoopDirectK baseN triplesN gradX
  let mTGradX := twoLoopTransposeK baseM triplesM gradX
  (x - η • (gradX - (τ / 2) • (mGradY - nTGradY)),
   y - η • (gradY - (τ / 2) • (nGradX - mTGradX)))

/-- Definitional unfolding of `lmLrsgaTwoLoopStep`. -/
theorem lmLrsgaTwoLoopStep_def (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (gradX : Fin m → ℝ) (gradY : Fin n → ℝ) :
    lmLrsgaTwoLoopStep pairs η τ x y gradX gradY =
      let triplesM := pairs.map CurvaturePair.toTripleM
      let triplesN := pairs.map CurvaturePair.toTripleN
      let baseM := lmBaseM pairs
      let baseN := lmBaseN pairs
      let mGradY := twoLoopDirectK baseM triplesM gradY
      let nTGradY := twoLoopTransposeK baseN triplesN gradY
      let nGradX := twoLoopDirectK baseN triplesN gradX
      let mTGradX := twoLoopTransposeK baseM triplesM gradX
      (x - η • (gradX - (τ / 2) • (mGradY - nTGradY)),
       y - η • (gradY - (τ / 2) • (nGradX - mTGradX))) :=
  rfl

private lemma lmSkewMatrix_mulVec_castAdd (pairs : List (CurvaturePair m n))
    (gradX : Fin m → ℝ) (gradY : Fin n → ℝ) (i : Fin m) :
    (lmSkewMatrix pairs *ᵥ Fin.append gradX gradY) (Fin.castAdd n i) =
      (1 / 2 : ℝ) * ((lmBlockM pairs *ᵥ gradY) i - ((lmBlockN pairs)ᵀ *ᵥ gradY) i) := by
  set C : Matrix (Fin m) (Fin n) ℝ :=
    (1 / 2 : ℝ) • (lmBlockM pairs - (lmBlockN pairs)ᵀ)
  change (GameTheory.blockSkewFin C *ᵥ Fin.append gradX gradY) (Fin.castAdd n i) = _
  simp only [mulVec, dotProduct, Fin.sum_univ_add, GameTheory.blockSkewFin_castAdd_castAdd,
    GameTheory.blockSkewFin_castAdd_natAdd, Fin.append_left, Fin.append_right, zero_mul,
    Finset.sum_const_zero, zero_add]
  have hC : (C *ᵥ gradY) i =
      (1 / 2 : ℝ) * ((lmBlockM pairs *ᵥ gradY) i - ((lmBlockN pairs)ᵀ *ᵥ gradY) i) := by
    simp [C, Matrix.smul_mulVec, Matrix.sub_mulVec]
  simpa [mulVec, dotProduct] using hC

private lemma lmSkewMatrix_mulVec_natAdd (pairs : List (CurvaturePair m n))
    (gradX : Fin m → ℝ) (gradY : Fin n → ℝ) (j : Fin n) :
    (lmSkewMatrix pairs *ᵥ Fin.append gradX gradY) (Fin.natAdd m j) =
      (1 / 2 : ℝ) * ((lmBlockN pairs *ᵥ gradX) j - ((lmBlockM pairs)ᵀ *ᵥ gradX) j) := by
  set C : Matrix (Fin m) (Fin n) ℝ :=
    (1 / 2 : ℝ) • (lmBlockM pairs - (lmBlockN pairs)ᵀ)
  change (GameTheory.blockSkewFin C *ᵥ Fin.append gradX gradY) (Fin.natAdd m j) = _
  simp only [mulVec, dotProduct, Fin.sum_univ_add, GameTheory.blockSkewFin_natAdd_castAdd,
    GameTheory.blockSkewFin_natAdd_natAdd, Fin.append_left, Fin.append_right, zero_mul,
    Finset.sum_const_zero, add_zero]
  have hsum : (∑ k : Fin m, -C k j * gradX k) = (-Cᵀ *ᵥ gradX) j := by
    simp [mulVec, dotProduct]
  rw [hsum]
  have hnegCT : -Cᵀ = (1 / 2 : ℝ) • (lmBlockN pairs - (lmBlockM pairs)ᵀ) := by
    simp only [C, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
      ← smul_neg, neg_sub]
  rw [hnegCT, Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rfl

/-- Exact equivalence between the matrix-free two-loop step `lmLrsgaTwoLoopStep` and the
matrix-form LM-LRSGA iteration `lmLrsgaMatrixStep`. -/
theorem lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep
    (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (gradX : Fin m → ℝ) (gradY : Fin n → ℝ) :
    let step := lmLrsgaTwoLoopStep pairs η τ x y gradX gradY
    WithLp.toLp 2 (Fin.append step.1 step.2) =
      lmLrsgaMatrixStep pairs η τ
        (WithLp.toLp 2 (Fin.append x y)) (WithLp.toLp 2 (Fin.append gradX gradY)) := by
  intro step
  ext k
  rw [lmLrsgaMatrixStep_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [Fin.append_left, lmSkewMatrix_mulVec_castAdd]
    simp only [step, lmLrsgaTwoLoopStep_def, twoLoopDirectK_M_eq, twoLoopTransposeK_N_eq,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.append_right, lmSkewMatrix_mulVec_natAdd]
    simp only [step, lmLrsgaTwoLoopStep_def, twoLoopDirectK_N_eq, twoLoopTransposeK_M_eq,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

private lemma fin_append_castAdd_natAdd {d₁ d₂ : ℕ} (v : Fin (d₁ + d₂) → ℝ) :
    Fin.append (v ∘ Fin.castAdd d₂) (v ∘ Fin.natAdd d₁) = v := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp
  · simp

/-- Decomposition of `lmLrsgaMatrixStep pairs η τ w grad` on arbitrary `EuclideanSpace` vectors
`w` and `grad` into the matrix-free `lmLrsgaTwoLoopStep`. -/
theorem lmLrsgaMatrixStep_eq_twoLoopStep
    (pairs : List (CurvaturePair m n)) (η τ : ℝ)
    (w grad : EuclideanSpace ℝ (Fin (m + n))) :
    let step := lmLrsgaTwoLoopStep pairs η τ
      (w.ofLp ∘ Fin.castAdd n) (w.ofLp ∘ Fin.natAdd m)
      (grad.ofLp ∘ Fin.castAdd n) (grad.ofLp ∘ Fin.natAdd m)
    lmLrsgaMatrixStep pairs η τ w grad = WithLp.toLp 2 (Fin.append step.1 step.2) := by
  intro step
  have h := (lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep pairs η τ
    (w.ofLp ∘ Fin.castAdd n) (w.ofLp ∘ Fin.natAdd m)
    (grad.ofLp ∘ Fin.castAdd n) (grad.ofLp ∘ Fin.natAdd m)).symm
  have hw : WithLp.toLp 2 (Fin.append (w.ofLp ∘ Fin.castAdd n) (w.ofLp ∘ Fin.natAdd m)) = w := by
    ext k
    exact congrFun (fin_append_castAdd_natAdd w.ofLp) k
  have hgrad :
      WithLp.toLp 2 (Fin.append (grad.ofLp ∘ Fin.castAdd n) (grad.ofLp ∘ Fin.natAdd m)) =
        grad := by
    ext k
    exact congrFun (fin_append_castAdd_natAdd grad.ofLp) k
  rw [hw, hgrad] at h
  exact h

/-- Exponential moving average update `ȳ_k = β ȳ_{k-1} + (1 - β) y_k` used in `LM-LRSGAEma`. -/
def emaStep {d : ℕ} (β : ℝ) (yBarPrev yCurr : Fin d → ℝ) : Fin d → ℝ :=
  β • yBarPrev + (1 - β) • yCurr

/-- Definitional unfolding of `emaStep`. -/
theorem emaStep_def {d : ℕ} (β : ℝ) (yBarPrev yCurr : Fin d → ℝ) :
    emaStep β yBarPrev yCurr = β • yBarPrev + (1 - β) • yCurr :=
  rfl

@[simp, grind =]
theorem emaStep_apply {d : ℕ} (β : ℝ) (yBarPrev yCurr : Fin d → ℝ) (i : Fin d) :
    emaStep β yBarPrev yCurr i = β * yBarPrev i + (1 - β) * yCurr i :=
  rfl

/-- Convex-combination Euclidean norm bound for `emaStep`: when `β ∈ [0, 1)`,
`‖WithLp.toLp 2 yBarPrev‖ ≤ B`, and `‖WithLp.toLp 2 yCurr‖ ≤ B`, the updated EMA vector
satisfies `‖WithLp.toLp 2 (emaStep β yBarPrev yCurr)‖ ≤ B`. -/
theorem norm_emaStep_le {d : ℕ} {β B : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    {yBarPrev yCurr : Fin d → ℝ}
    (hPrev : ‖WithLp.toLp 2 yBarPrev‖ ≤ B)
    (hCurr : ‖WithLp.toLp 2 yCurr‖ ≤ B) :
    ‖WithLp.toLp 2 (emaStep β yBarPrev yCurr)‖ ≤ B := by
  have hdecomp :
      WithLp.toLp 2 (emaStep β yBarPrev yCurr) =
        β • WithLp.toLp 2 yBarPrev + (1 - β) • WithLp.toLp 2 yCurr := rfl
  have hβ_nonneg : 0 ≤ β := hβ.1
  have h1β_nonneg : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
  rw [hdecomp]
  calc
    ‖β • WithLp.toLp 2 yBarPrev + (1 - β) • WithLp.toLp 2 yCurr‖
      ≤ ‖β • WithLp.toLp 2 yBarPrev‖ + ‖(1 - β) • WithLp.toLp 2 yCurr‖ :=
        norm_add_le _ _
    _ = β * ‖WithLp.toLp 2 yBarPrev‖ + (1 - β) * ‖WithLp.toLp 2 yCurr‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ_nonneg, Real.norm_of_nonneg h1β_nonneg]
    _ ≤ β * B + (1 - β) * B :=
        add_le_add (mul_le_mul_of_nonneg_left hPrev hβ_nonneg)
          (mul_le_mul_of_nonneg_left hCurr h1β_nonneg)
    _ = B := by ring

end LMLRSGAStep

/-! ### Section 5: Concrete `Fin 2 × Fin 3` Witness -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- Concrete non-square `Fin 2 × Fin 3` two-step witness verifying projector non-expansiveness,
antisymmetry of `lmSkewMatrix`, exact agreement of all four adapted two-loop calls with the dense
blocks `lmBlockM` and `lmBlockN`, and exact agreement of `lmLrsgaTwoLoopStep` with
`lmLrsgaMatrixStep`. -/
theorem exists_finTwoThree_lmLrsga_witness :
    let c₁ : CurvaturePair 2 3 :=
      mkCurvaturePair (1 / 2) (1 / 4)
        ![0, 0] ![1, 0] ![1, 1] ![3, 2]
        ![0, 0, 0] ![0, 1, 0] ![0, 1, 1] ![1, 3, 2]
    let c₂ : CurvaturePair 2 3 :=
      mkCurvaturePair (1 / 2) (1 / 4)
        ![1, 0] ![1, 1] ![3, 2] ![4, 5]
        ![0, 1, 0] ![0, 1, 1] ![1, 3, 2] ![2, 4, 5]
    let pairs : List (CurvaturePair 2 3) := [c₂, c₁]
    let x : Fin 2 → ℝ := ![1, 1]
    let y : Fin 3 → ℝ := ![0, 1, 1]
    let gx : Fin 2 → ℝ := ![4, 5]
    let gy : Fin 3 → ℝ := ![2, 4, 5]
    (∀ c ∈ pairs, 0 ≤ c.scaling ∧ ‖c.projY‖ ≤ 1 ∧ ‖c.projX‖ ≤ 1) ∧
      (lmSkewMatrix pairs)ᵀ = -lmSkewMatrix pairs ∧
      twoLoopDirectK (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM) gy =
        lmBlockM pairs *ᵥ gy ∧
      twoLoopDirectK (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN) gx =
        lmBlockN pairs *ᵥ gx ∧
      twoLoopTransposeK (lmBaseM pairs) (pairs.map CurvaturePair.toTripleM) gx =
        (lmBlockM pairs)ᵀ *ᵥ gx ∧
      twoLoopTransposeK (lmBaseN pairs) (pairs.map CurvaturePair.toTripleN) gy =
        (lmBlockN pairs)ᵀ *ᵥ gy ∧
      WithLp.toLp 2 (Fin.append (lmLrsgaTwoLoopStep pairs (1 / 10) (1 / 5) x y gx gy).1
        (lmLrsgaTwoLoopStep pairs (1 / 10) (1 / 5) x y gx gy).2) =
        lmLrsgaMatrixStep pairs (1 / 10) (1 / 5)
          (WithLp.toLp 2 (Fin.append x y)) (WithLp.toLp 2 (Fin.append gx gy)) := by
  intro c₁ c₂ pairs x y gx gy
  refine ⟨fun c _ ↦ ⟨c.scaling_nonneg, c.l2_opNorm_projY_le_one, c.l2_opNorm_projX_le_one⟩,
    transpose_lmSkewMatrix pairs,
    twoLoopDirectK_M_eq pairs gy,
    twoLoopDirectK_N_eq pairs gx,
    twoLoopTransposeK_M_eq pairs gx,
    twoLoopTransposeK_N_eq pairs gy,
    lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep pairs (1 / 10) (1 / 5) x y gx gy⟩

end Witness

end Papers.arxiv_2510_26983
