module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Papers.arxiv_2512_13920.Defs
public import TauCeti.Analysis.Matrix.Sqrt
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Decentralized Minimax Strategies and Second-Order Reductions

Second-order dual-eliminated recursion for the unified **DAMA** framework, Kronecker-lifted mixing
operators, combination-matrix constructors for the five decentralized minimax strategies (ED/D²,
EXTRA, ATC-GT, semi-ATC-GT, and non-ATC-GT), node-level agent updates, and exact trajectory
equivalences with gradient-tracking recursions.

## Main declarations

* `damaTrajectory_x_sub_succ`, `damaTrajectory_y_sub_succ`, `damaTrajectory_x_succ_succ`,
  `damaTrajectory_y_succ_succ`, `damaTrajectory_x_one`, `damaTrajectory_y_one`: dual-eliminated
  increment identities, second-order updates, and initialization formulas for `damaTrajectory`.
* `augMixMat`, `posSemidef_one_sub_of_doublyStochastic`, `posSemidef_one_sub_augMixMat`,
  `sqrt_one_sub_augMixMat_sq`: Kronecker-lifted mixing matrix `W ⊗ₖ I_d`, positive semidefiniteness
  of `I - W` and `I - W ⊗ₖ I_d` for symmetric doubly stochastic `W`, and `CFC.sqrt` identities.
* `edMatrices`, `extraMatrices`, `atcGtMatrices`, `semiAtcGtMatrices`, `nonAtcGtMatrices`:
  combination-matrix constructors realizing ED/D², EXTRA, ATC-GT, semi-ATC-GT, and non-ATC-GT.
* `ed_damaTrajectory_x_succ_succ`, `ed_damaTrajectory_blockSlice_x_succ_succ`,
  `extra_damaTrajectory_x_succ_succ`, `extra_damaTrajectory_blockSlice_x_succ_succ` (and `y`
  counterparts): block-level and agent-level second-order minimax updates for ED/D² and EXTRA.
* `GradTrackingIterate`, `atcGtTrajectory`, `semiAtcGtTrajectory`, `semiAtcGtMixedTrajectory`,
  `nonAtcGtTrajectory`, `atcGtTrajectory_eq_damaTrajectory`,
  `semiAtcGtTrajectory_eq_damaTrajectory`, `semiAtcGtMixedTrajectory_eq_damaTrajectory`,
  `nonAtcGtTrajectory_eq_damaTrajectory`: gradient-tracking minimax recursions, second-order
  eliminations, and exact all-time trajectory equivalences with `damaTrajectory`.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 2.1 lines 642–758 and Appendix A.1 lines
  2317–2538): `\label{tab:matrix_choices}`,
  `\eqref{main:EDstrategy:step1}`–`\eqref{main:EXTRAstrategy:step2}`, and
  `\eqref{appendix:x_substract}`–`\eqref{appendix:non-ATC-GT-diffy}`.

## Formalization Notes

* Formalization notes on minor typographical conventions in `arXiv:2512.13920v1`: in
  `\eqref{main:EDstrategy:step1}`–`\eqref{main:EXTRAstrategy:step2}`, the summands inside
  `∑_{ℓ ∈ 𝒩_k} w_{kℓ} (⋯)` write agent index `k` in place of neighbor index `ℓ`, resolved by
  `\eqref{appendix:ED_case}`, `\eqref{appendix:EXTRA_case}`, and
  `\eqref{proof:ATC-GTx}`–`\eqref{proof:ATC-GTgy}`. In the unnumbered `𝒢_{y,i+1}` display lines of
  Appendix A.1 for semi-ATC-GT and non-ATC-GT, `ℳ_{x,i+1} - ℳ_{x,i}` appears in place of
  `ℳ_{y,i+1} - ℳ_{y,i}`, resolved by `\eqref{appendix:semi-ATC-GT-diffy}` and
  `\eqref{appendix:non-ATC-GT-diffy}`; for semi-ATC-GT, both `𝒢_0 = (ℳ_{x,0}, ℳ_{y,0})` (matching
  initial dual state `(μ_x ℳ_{x,0}, -μ_y ℳ_{y,0})`) and `𝒢_0 = (𝒲_x ℳ_{x,0}, 𝒲_y ℳ_{y,0})`
  (matching zero initial dual state) are proved equivalent to `damaTrajectory`.
-/

@[expose] public section

namespace Papers.arxiv_2512_13920

open scoped Matrix MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator Kronecker

noncomputable section

private lemma one_add_sub_one_sub {K d : ℕ} (A : BlockMat K d) :
    1 + A - (1 - A) = (2 : ℝ) • A := by rw [two_smul]; abel

private lemma one_add_sq_sub_one_sub_sq {K d : ℕ} (A : BlockMat K d) :
    1 + A ^ 2 - (1 - A) ^ 2 = (2 : ℝ) • A := by
  simp only [sq, sub_mul, mul_sub, mul_one, one_mul, two_smul]; abel

private lemma matAct_sq_eq_self_of_fixed {K d : ℕ} {A : BlockMat K d} {v : BlockVec K d}
    (hv : matAct A v = v) : matAct (A ^ 2) v = v := by rw [sq, matAct_mul, hv, hv]

private lemma two_step_seq_eq {α : Type*} {u v : ℕ → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (hstep : ∀ i : ℕ, u i = v i → u (i + 1) = v (i + 1) → u (i + 2) = v (i + 2)) :
    ∀ i : ℕ, u i = v i := by
  suffices hpair : ∀ i : ℕ, u i = v i ∧ u (i + 1) = v (i + 1) from fun i ↦ (hpair i).1
  intro i; induction i with
  | zero => exact ⟨h0, h1⟩
  | succ i ih => exact ⟨ih.2, hstep i ih.1 ih.2⟩

/-! ### 1. General Second-Order Dual-Eliminated Recursion -/

section SecondOrderRecursion

variable {K d₁ d₂ : ℕ}

/-- One-step primal `x` update along `damaTrajectory` (`\eqref{main:X_update}`). -/
theorem damaTrajectory_x_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).x =
      matAct M.matAx (matAct M.matCx (damaTrajectory M μx μy init Mx My i).x - μx • Mx i) -
        matAct M.matBx (damaTrajectory M μx μy init Mx My i).dx := by
  rw [damaTrajectory_succ, damaPrimalDualStep_x]

/-- One-step maximizer `y` update along `damaTrajectory` (`\eqref{main:Y_update}`). -/
theorem damaTrajectory_y_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).y =
      matAct M.matAy (matAct M.matCy (damaTrajectory M μx μy init Mx My i).y + μy • My i) -
        matAct M.matBy (damaTrajectory M μx μy init Mx My i).dy := by
  rw [damaTrajectory_succ, damaPrimalDualStep_y]

/-- First-step primal `x` iterate `𝒳_1 = 𝒜_x (𝒞_x 𝒳_0 - μ_x ℳ_{x,0})` when `𝒟_{x,0} = 0`. -/
theorem damaTrajectory_x_one (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdx : init.dx = 0) :
    (damaTrajectory M μx μy init Mx My 1).x =
      matAct M.matAx (matAct M.matCx init.x - μx • Mx 0) := by
  rw [damaTrajectory_x_succ, damaTrajectory_zero, hdx, matAct_zero_right, sub_zero]

/-- First-step maximizer `y` iterate `𝒴_1 = 𝒜_y (𝒞_y 𝒴_0 + μ_y ℳ_{y,0})` when `𝒟_{y,0} = 0`. -/
theorem damaTrajectory_y_one (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdy : init.dy = 0) :
    (damaTrajectory M μx μy init Mx My 1).y =
      matAct M.matAy (matAct M.matCy init.y + μy • My 0) := by
  rw [damaTrajectory_y_succ, damaTrajectory_zero, hdy, matAct_zero_right, sub_zero]

/-- Dual-eliminated primal `x` increment identity:
`𝒳_{i+2} - 𝒳_{i+1} = 𝒜_x 𝒞_x (𝒳_{i+1} - 𝒳_i) - μ_x 𝒜_x (ℳ_{x,i+1} - ℳ_{x,i}) - ℬ_x^2 𝒳_{i+1}`. -/
theorem damaTrajectory_x_sub_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 2)).x -
        (damaTrajectory M μx μy init Mx My (i + 1)).x =
      matAct (M.matAx * M.matCx)
          ((damaTrajectory M μx μy init Mx My (i + 1)).x -
            (damaTrajectory M μx μy init Mx My i).x) -
        μx • matAct M.matAx (Mx (i + 1) - Mx i) -
        matAct (M.matBx ^ 2) (damaTrajectory M μx μy init Mx My (i + 1)).x := by
  calc (damaTrajectory M μx μy init Mx My (i + 2)).x -
        (damaTrajectory M μx μy init Mx My (i + 1)).x
    _ = (matAct M.matAx
            (matAct M.matCx (damaTrajectory M μx μy init Mx My (i + 1)).x - μx • Mx (i + 1)) -
          matAct M.matBx ((damaTrajectory M μx μy init Mx My i).dx +
            matAct M.matBx (damaTrajectory M μx μy init Mx My (i + 1)).x)) -
        (matAct M.matAx (matAct M.matCx (damaTrajectory M μx μy init Mx My i).x - μx • Mx i) -
          matAct M.matBx (damaTrajectory M μx μy init Mx My i).dx) := by
      rw [damaTrajectory_x_succ M μx μy init Mx My (i + 1), damaTrajectory_dx_succ]
      exact congrArg _ (damaTrajectory_x_succ M μx μy init Mx My i)
    _ = _ := by simp only [sq, matAct_mul, matAct_sub, matAct_add, matAct_smul, smul_sub]; abel

/-- Dual-eliminated maximizer `y` increment identity:
`𝒴_{i+2} - 𝒴_{i+1} = 𝒜_y 𝒞_y (𝒴_{i+1} - 𝒴_i) + μ_y 𝒜_y (ℳ_{y,i+1} - ℳ_{y,i}) - ℬ_y^2 𝒴_{i+1}`. -/
theorem damaTrajectory_y_sub_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 2)).y -
        (damaTrajectory M μx μy init Mx My (i + 1)).y =
      matAct (M.matAy * M.matCy)
          ((damaTrajectory M μx μy init Mx My (i + 1)).y -
            (damaTrajectory M μx μy init Mx My i).y) +
        μy • matAct M.matAy (My (i + 1) - My i) -
        matAct (M.matBy ^ 2) (damaTrajectory M μx μy init Mx My (i + 1)).y := by
  calc (damaTrajectory M μx μy init Mx My (i + 2)).y -
        (damaTrajectory M μx μy init Mx My (i + 1)).y
    _ = (matAct M.matAy
            (matAct M.matCy (damaTrajectory M μx μy init Mx My (i + 1)).y + μy • My (i + 1)) -
          matAct M.matBy ((damaTrajectory M μx μy init Mx My i).dy +
            matAct M.matBy (damaTrajectory M μx μy init Mx My (i + 1)).y)) -
        (matAct M.matAy (matAct M.matCy (damaTrajectory M μx μy init Mx My i).y + μy • My i) -
          matAct M.matBy (damaTrajectory M μx μy init Mx My i).dy) := by
      rw [damaTrajectory_y_succ M μx μy init Mx My (i + 1), damaTrajectory_dy_succ]
      exact congrArg _ (damaTrajectory_y_succ M μx μy init Mx My i)
    _ = _ := by simp only [sq, matAct_mul, matAct_sub, matAct_add, matAct_smul, smul_sub]; abel

/-- Rearranged second-order primal `x` recursion (`\eqref{appendix:x_substract}`):
`𝒳_{i+2} = (I + 𝒜_x 𝒞_x - ℬ_x^2) 𝒳_{i+1} - 𝒜_x 𝒞_x 𝒳_i - μ_x 𝒜_x (ℳ_{x,i+1} - ℳ_{x,i})`. -/
theorem damaTrajectory_x_succ_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 2)).x =
      matAct (1 + M.matAx * M.matCx - M.matBx ^ 2)
          (damaTrajectory M μx μy init Mx My (i + 1)).x -
        matAct (M.matAx * M.matCx) (damaTrajectory M μx μy init Mx My i).x -
        μx • matAct M.matAx (Mx (i + 1) - Mx i) := by
  rw [eq_add_of_sub_eq (damaTrajectory_x_sub_succ M μx μy init Mx My i)]
  simp only [matAct_sub_left, matAct_add_left, matAct_one, matAct_sub]; abel

/-- Rearranged second-order maximizer `y` recursion (`\eqref{appendix:y_substract}`):
`𝒴_{i+2} = (I + 𝒜_y 𝒞_y - ℬ_y^2) 𝒴_{i+1} - 𝒜_y 𝒞_y 𝒴_i + μ_y 𝒜_y (ℳ_{y,i+1} - ℳ_{y,i})`. -/
theorem damaTrajectory_y_succ_succ (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 2)).y =
      matAct (1 + M.matAy * M.matCy - M.matBy ^ 2)
          (damaTrajectory M μx μy init Mx My (i + 1)).y -
        matAct (M.matAy * M.matCy) (damaTrajectory M μx μy init Mx My i).y +
        μy • matAct M.matAy (My (i + 1) - My i) := by
  rw [eq_add_of_sub_eq (damaTrajectory_y_sub_succ M μx μy init Mx My i)]
  simp only [matAct_sub_left, matAct_add_left, matAct_one, matAct_sub]; abel

end SecondOrderRecursion

/-! ### 2. Kronecker-Lifted Mixing Matrices & Strategy Constructors -/

section MixingAndConstructors

variable {K : ℕ}

/-- Network-augmented mixing matrix `W ⊗ₖ I_d ∈ ℝ^{K d × K d}` lifting a `K × K` agent mixing
matrix `W` to `d`-dimensional local coordinates. -/
def augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) : BlockMat K d :=
  W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)

theorem augMixMat_def (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    augMixMat W d = W ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

@[simp, grind =] theorem blockSlice_matAct_augMixMat {d : ℕ}
    (W : Matrix (Fin K) (Fin K) ℝ) (X : BlockVec K d) (k : Fin K) :
    blockSlice (matAct (augMixMat W d) X) k = ∑ l : Fin K, W k l • blockSlice X l :=
  blockSlice_matAct_kronecker_one W X k

@[simp] theorem augMixMat_one (K d : ℕ) : augMixMat (1 : Matrix (Fin K) (Fin K) ℝ) d = 1 :=
  Matrix.one_kronecker_one
@[simp] theorem augMixMat_zero (K d : ℕ) : augMixMat (0 : Matrix (Fin K) (Fin K) ℝ) d = 0 :=
  Matrix.zero_kronecker _
theorem augMixMat_add (W₁ W₂ : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    augMixMat (W₁ + W₂) d = augMixMat W₁ d + augMixMat W₂ d := Matrix.add_kronecker W₁ W₂ 1
theorem augMixMat_sub (W₁ W₂ : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    augMixMat (W₁ - W₂) d = augMixMat W₁ d - augMixMat W₂ d := by ext p q; simp [augMixMat, sub_mul]
theorem augMixMat_smul (c : ℝ) (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    augMixMat (c • W) d = c • augMixMat W d := Matrix.smul_kronecker c W 1
theorem augMixMat_mul (W₁ W₂ : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    augMixMat (W₁ * W₂) d = augMixMat W₁ d * augMixMat W₂ d := by
  rw [augMixMat, augMixMat, augMixMat, ← Matrix.mul_kronecker_mul, mul_one]

theorem augMixMat_pow (W : Matrix (Fin K) (Fin K) ℝ) (d n : ℕ) :
    augMixMat (W ^ n) d = augMixMat W d ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => rw [pow_succ, pow_succ, augMixMat_mul, ih]

@[simp] theorem augMixMat_transpose (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    (augMixMat W d)ᵀ = augMixMat Wᵀ d := by
  rw [augMixMat, augMixMat, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one]

/-- Kronecker decomposition `I_{K d} - W ⊗ₖ I_d = (I_K - W) ⊗ₖ I_d`. -/
theorem one_sub_augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    (1 : BlockMat K d) - augMixMat W d = (1 - W) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [← augMixMat_one K d, ← augMixMat_sub, augMixMat_def]

/-- Symmetry of `augMixMat W d` when `W` is symmetric. -/
theorem isSymm_augMixMat {W : Matrix (Fin K) (Fin K) ℝ} (hW : W.IsSymm) (d : ℕ) :
    (augMixMat W d).IsSymm := by rw [Matrix.IsSymm, augMixMat_transpose, hW.eq]

/-- Lifting a doubly stochastic `K × K` matrix `W` via `augMixMat W d` yields a doubly stochastic
block matrix. -/
theorem mem_doublyStochastic_augMixMat {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : W ∈ doublyStochastic ℝ (Fin K)) (d : ℕ) :
    augMixMat W d ∈ doublyStochastic ℝ (Fin K × Fin d) := by
  rw [mem_doublyStochastic]
  refine ⟨fun p q ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW)
    (by simp [Matrix.one_apply]; split_ifs <;> norm_num), ?_, ?_⟩
  · ext ⟨k, j⟩; simp [augMixMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
      sum_row_of_mem_doublyStochastic hW k]
  · ext ⟨l, j⟩; simp [augMixMat, Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
      sum_col_of_mem_doublyStochastic hW l]

/-- Every consensus block vector is fixed by `augMixMat W d` whenever `W` is doubly stochastic. -/
theorem matAct_augMixMat_eq_self_of_isInConsensus {d : ℕ}
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : W ∈ doublyStochastic ℝ (Fin K))
    {X : BlockVec K d} (hX : IsInConsensus X) : matAct (augMixMat W d) X = X := by
  apply blockVec_ext; intro k
  rw [blockSlice_matAct_augMixMat]
  have hslice : ∀ l : Fin K, blockSlice X l = blockSlice X k := fun l ↦ hX l k
  simp_rw [hslice, ← Finset.sum_smul, sum_row_of_mem_doublyStochastic hW k, one_smul]

/-- For every symmetric doubly stochastic matrix `W`, `I - W` is positive semidefinite because
`‖W‖₂ ≤ 1`. -/
theorem posSemidef_one_sub_of_doublyStochastic {W : Matrix (Fin K) (Fin K) ℝ}
    (hSymm : W.IsSymm) (hDS : W ∈ doublyStochastic ℝ (Fin K)) :
    ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef := by
  have hHerm : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_sub, Matrix.transpose_one, hSymm.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun x ↦ ?_⟩
  let X : LocalVec K := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ (((1 : Matrix (Fin K) (Fin K) ℝ) - W) *ᵥ x) =
      ‖X‖ ^ 2 - ⟪X, matAct W X⟫ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    have h1 : star x ⬝ᵥ x = ‖X‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
    have h2 : star x ⬝ᵥ (W *ᵥ x) = ⟪X, matAct W X⟫ := by
      simp only [X, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
        ofLp_matAct, mul_comm]
    rw [h1, h2]
  rw [hdot, sub_nonneg]
  have hnormW : ‖W‖ ≤ 1 := Matrix.l2_opNorm_le_one_of_mem_doublyStochastic hDS
  calc
    ⟪X, matAct W X⟫ ≤ ‖X‖ * ‖matAct W X‖ := real_inner_le_norm X (matAct W X)
    _ ≤ ‖X‖ * (‖W‖ * ‖X‖) := mul_le_mul_of_nonneg_left (norm_matAct_le W X) (norm_nonneg X)
    _ ≤ ‖X‖ * (1 * ‖X‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnormW (norm_nonneg X)) (norm_nonneg X)
    _ = ‖X‖ ^ 2 := by ring

/-- Positive semidefiniteness of `I - W` lifts via Kronecker product to `I - augMixMat W d`. -/
theorem posSemidef_one_sub_augMixMat {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (d : ℕ) :
    ((1 : BlockMat K d) - augMixMat W d).PosSemidef := by
  rw [one_sub_augMixMat]; exact hW.kronecker Matrix.PosSemidef.one

/-- Automatic positive semidefiniteness of `I - augMixMat W d` for symmetric doubly stochastic
`W`. -/
theorem posSemidef_one_sub_augMixMat_of_doublyStochastic {W : Matrix (Fin K) (Fin K) ℝ}
    (hSymm : W.IsSymm) (hDS : W ∈ doublyStochastic ℝ (Fin K)) (d : ℕ) :
    ((1 : BlockMat K d) - augMixMat W d).PosSemidef :=
  posSemidef_one_sub_augMixMat (posSemidef_one_sub_of_doublyStochastic hSymm hDS) d

/-- The continuous-functional-calculus square root `CFC.sqrt (1 - augMixMat W d)` is always
positive semidefinite. -/
theorem posSemidef_sqrt_one_sub_augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    (CFC.sqrt ((1 : BlockMat K d) - augMixMat W d)).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)

/-- The matrix square root `CFC.sqrt (1 - augMixMat W d)` is always symmetric over `ℝ`. -/
@[simp] theorem isSymm_sqrt_one_sub_augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (d : ℕ) :
    (CFC.sqrt ((1 : BlockMat K d) - augMixMat W d)).IsSymm := by
  rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_sqrt_one_sub_augMixMat W d).isHermitian.eq

/-- Product identity `(I - augMixMat W d)^{1/2} (I - augMixMat W d)^{1/2} = I - augMixMat W d`
whenever `I - W` is positive semidefinite. -/
theorem sqrt_one_sub_augMixMat_mul_self {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (d : ℕ) :
    CFC.sqrt ((1 : BlockMat K d) - augMixMat W d) *
        CFC.sqrt ((1 : BlockMat K d) - augMixMat W d) =
      (1 : BlockMat K d) - augMixMat W d :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_one_sub_augMixMat hW d).nonneg

/-- Square identity `((I - augMixMat W d)^{1/2})^2 = I - augMixMat W d` whenever `I - W` is
positive semidefinite. -/
theorem sqrt_one_sub_augMixMat_sq {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (d : ℕ) :
    CFC.sqrt ((1 : BlockMat K d) - augMixMat W d) ^ 2 = (1 : BlockMat K d) - augMixMat W d := by
  rw [sq, sqrt_one_sub_augMixMat_mul_self hW d]

/-- Combination matrices for Exact Diffusion (**ED / D²**). -/
def edMatrices (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) : CombinationMatrices K d₁ d₂ :=
  { matAx := augMixMat W d₁, matAy := augMixMat W d₂
    matBx := CFC.sqrt (1 - augMixMat W d₁), matBy := CFC.sqrt (1 - augMixMat W d₂)
    matCx := 1, matCy := 1 }

theorem edMatrices_def (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    edMatrices W d₁ d₂ =
      { matAx := augMixMat W d₁, matAy := augMixMat W d₂
        matBx := CFC.sqrt (1 - augMixMat W d₁), matBy := CFC.sqrt (1 - augMixMat W d₂)
        matCx := 1, matCy := 1 } := rfl
@[simp, grind =] theorem edMatrices_matAx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matAx = augMixMat W d₁ := rfl
@[simp, grind =] theorem edMatrices_matAy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matAy = augMixMat W d₂ := rfl
@[simp, grind =] theorem edMatrices_matBx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matBx = CFC.sqrt (1 - augMixMat W d₁) := rfl
@[simp, grind =] theorem edMatrices_matBy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matBy = CFC.sqrt (1 - augMixMat W d₂) := rfl
@[simp, grind =] theorem edMatrices_matCx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matCx = 1 := rfl
@[simp, grind =] theorem edMatrices_matCy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (edMatrices W d₁ d₂).matCy = 1 := rfl

/-- Combination matrices for **EXTRA**. -/
def extraMatrices (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) : CombinationMatrices K d₁ d₂ :=
  { matAx := 1, matAy := 1
    matBx := CFC.sqrt (1 - augMixMat W d₁), matBy := CFC.sqrt (1 - augMixMat W d₂)
    matCx := augMixMat W d₁, matCy := augMixMat W d₂ }

theorem extraMatrices_def (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    extraMatrices W d₁ d₂ =
      { matAx := 1, matAy := 1
        matBx := CFC.sqrt (1 - augMixMat W d₁), matBy := CFC.sqrt (1 - augMixMat W d₂)
        matCx := augMixMat W d₁, matCy := augMixMat W d₂ } := rfl
@[simp, grind =] theorem extraMatrices_matAx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matAx = 1 := rfl
@[simp, grind =] theorem extraMatrices_matAy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matAy = 1 := rfl
@[simp, grind =] theorem extraMatrices_matBx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matBx = CFC.sqrt (1 - augMixMat W d₁) := rfl
@[simp, grind =] theorem extraMatrices_matBy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matBy = CFC.sqrt (1 - augMixMat W d₂) := rfl
@[simp, grind =] theorem extraMatrices_matCx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matCx = augMixMat W d₁ := rfl
@[simp, grind =] theorem extraMatrices_matCy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (extraMatrices W d₁ d₂).matCy = augMixMat W d₂ := rfl

/-- Combination matrices for Adapt-Then-Combine Gradient Tracking (**ATC-GT**). -/
def atcGtMatrices (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) : CombinationMatrices K d₁ d₂ :=
  { matAx := augMixMat W d₁ ^ 2, matAy := augMixMat W d₂ ^ 2
    matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂, matCx := 1, matCy := 1 }

theorem atcGtMatrices_def (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    atcGtMatrices W d₁ d₂ =
      { matAx := augMixMat W d₁ ^ 2, matAy := augMixMat W d₂ ^ 2
        matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂, matCx := 1, matCy := 1 } := rfl
@[simp, grind =] theorem atcGtMatrices_matAx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matAx = augMixMat W d₁ ^ 2 := rfl
@[simp, grind =] theorem atcGtMatrices_matAy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matAy = augMixMat W d₂ ^ 2 := rfl
@[simp, grind =] theorem atcGtMatrices_matBx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matBx = 1 - augMixMat W d₁ := rfl
@[simp, grind =] theorem atcGtMatrices_matBy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matBy = 1 - augMixMat W d₂ := rfl
@[simp, grind =] theorem atcGtMatrices_matCx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matCx = 1 := rfl
@[simp, grind =] theorem atcGtMatrices_matCy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (atcGtMatrices W d₁ d₂).matCy = 1 := rfl

/-- Combination matrices for semi-Adapt-Then-Combine Gradient Tracking (**semi-ATC-GT**). -/
def semiAtcGtMatrices (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) : CombinationMatrices K d₁ d₂ :=
  { matAx := augMixMat W d₁, matAy := augMixMat W d₂
    matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂
    matCx := augMixMat W d₁, matCy := augMixMat W d₂ }

theorem semiAtcGtMatrices_def (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    semiAtcGtMatrices W d₁ d₂ =
      { matAx := augMixMat W d₁, matAy := augMixMat W d₂
        matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂
        matCx := augMixMat W d₁, matCy := augMixMat W d₂ } := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matAx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matAx = augMixMat W d₁ := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matAy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matAy = augMixMat W d₂ := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matBx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matBx = 1 - augMixMat W d₁ := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matBy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matBy = 1 - augMixMat W d₂ := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matCx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matCx = augMixMat W d₁ := rfl
@[simp, grind =] theorem semiAtcGtMatrices_matCy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (semiAtcGtMatrices W d₁ d₂).matCy = augMixMat W d₂ := rfl

/-- Combination matrices for non-Adapt-Then-Combine Gradient Tracking (**non-ATC-GT**). -/
def nonAtcGtMatrices (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) : CombinationMatrices K d₁ d₂ :=
  { matAx := 1, matAy := 1, matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂
    matCx := augMixMat W d₁ ^ 2, matCy := augMixMat W d₂ ^ 2 }

theorem nonAtcGtMatrices_def (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    nonAtcGtMatrices W d₁ d₂ =
      { matAx := 1, matAy := 1, matBx := 1 - augMixMat W d₁, matBy := 1 - augMixMat W d₂
        matCx := augMixMat W d₁ ^ 2, matCy := augMixMat W d₂ ^ 2 } := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matAx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matAx = 1 := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matAy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matAy = 1 := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matBx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matBx = 1 - augMixMat W d₁ := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matBy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matBy = 1 - augMixMat W d₂ := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matCx (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matCx = augMixMat W d₁ ^ 2 := rfl
@[simp, grind =] theorem nonAtcGtMatrices_matCy (W : Matrix (Fin K) (Fin K) ℝ) (d₁ d₂ : ℕ) :
    (nonAtcGtMatrices W d₁ d₂).matCy = augMixMat W d₂ ^ 2 := rfl

end MixingAndConstructors

/-! ### 3. Exact Diffusion (ED / D²) and EXTRA Realizations -/

section EdAndExtra

variable {K d₁ d₂ : ℕ}

/-- First-step primal `x` iterate `𝒳_1 = 𝒲_x (𝒳_0 - μ_x ℳ_{x,0})` for **ED / D²**
(`𝒟_{x,0} = 0`). -/
theorem ed_damaTrajectory_x_one (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdx : init.dx = 0) :
    (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My 1).x =
      matAct (augMixMat W d₁) (init.x - μx • Mx 0) := by
  rw [damaTrajectory_x_one _ _ _ _ _ _ hdx]; simp

/-- First-step maximizer `y` iterate `𝒴_1 = 𝒲_y (𝒴_0 + μ_y ℳ_{y,0})` for **ED / D²**
(`𝒟_{y,0} = 0`). -/
theorem ed_damaTrajectory_y_one (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdy : init.dy = 0) :
    (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My 1).y =
      matAct (augMixMat W d₂) (init.y + μy • My 0) := by
  rw [damaTrajectory_y_one _ _ _ _ _ _ hdy]; simp

/-- Block second-order primal `x` update for **ED / D²** (`\eqref{appendix:ED_case}`):
`𝒳_{i+2} = 𝒲_x (2 𝒳_{i+1} - 𝒳_i - μ_x (ℳ_{x,i+1} - ℳ_{x,i}))`. -/
theorem ed_damaTrajectory_x_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 2)).x =
      matAct (augMixMat W d₁)
        ((2 : ℝ) • (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 1)).x -
          (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My i).x -
          μx • (Mx (i + 1) - Mx i)) := by
  rw [damaTrajectory_x_succ_succ, edMatrices_matAx, edMatrices_matCx, edMatrices_matBx, mul_one,
    sqrt_one_sub_augMixMat_sq hW d₁, one_add_sub_one_sub]
  simp only [matAct_smul_left, matAct_sub, matAct_smul]

/-- Block second-order maximizer `y` update for **ED / D²** (`\eqref{appendix:ED_case}`):
`𝒴_{i+2} = 𝒲_y (2 𝒴_{i+1} - 𝒴_i + μ_y (ℳ_{y,i+1} - ℳ_{y,i}))`. -/
theorem ed_damaTrajectory_y_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 2)).y =
      matAct (augMixMat W d₂)
        ((2 : ℝ) • (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 1)).y -
          (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My i).y +
          μy • (My (i + 1) - My i)) := by
  rw [damaTrajectory_y_succ_succ, edMatrices_matAy, edMatrices_matCy, edMatrices_matBy, mul_one,
    sqrt_one_sub_augMixMat_sq hW d₂, one_add_sub_one_sub]
  simp only [matAct_smul_left, matAct_add, matAct_sub, matAct_smul]

/-- Node-level primal `x` update for **ED / D²** (`\eqref{main:EDstrategy:step1}`). -/
theorem ed_damaTrajectory_blockSlice_x_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) (k : Fin K) :
    blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 2)).x k =
      ∑ l : Fin K, W k l •
        ((2 : ℝ) • blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 1)).x l -
          blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My i).x l -
          μx • (blockSlice (Mx (i + 1)) l - blockSlice (Mx i) l)) := by
  rw [ed_damaTrajectory_x_succ_succ hW]
  simp only [blockSlice_matAct_augMixMat, blockSlice_sub, blockSlice_smul]

/-- Node-level maximizer `y` update for **ED / D²** (`\eqref{main:EDstrategy:step2}`). -/
theorem ed_damaTrajectory_blockSlice_y_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) (k : Fin K) :
    blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 2)).y k =
      ∑ l : Fin K, W k l •
        ((2 : ℝ) • blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My (i + 1)).y l -
          blockSlice (damaTrajectory (edMatrices W d₁ d₂) μx μy init Mx My i).y l +
          μy • (blockSlice (My (i + 1)) l - blockSlice (My i) l)) := by
  rw [ed_damaTrajectory_y_succ_succ hW]
  simp only [blockSlice_matAct_augMixMat, blockSlice_add, blockSlice_sub, blockSlice_smul]

/-- First-step primal `x` iterate `𝒳_1 = 𝒲_x 𝒳_0 - μ_x ℳ_{x,0}` for **EXTRA** (`𝒟_{x,0} = 0`). -/
theorem extra_damaTrajectory_x_one (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdx : init.dx = 0) :
    (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My 1).x =
      matAct (augMixMat W d₁) init.x - μx • Mx 0 := by
  rw [damaTrajectory_x_one _ _ _ _ _ _ hdx]; simp

/-- First-step maximizer `y` iterate `𝒴_1 = 𝒲_y 𝒴_0 + μ_y ℳ_{y,0}` for **EXTRA** (`𝒟_{y,0} = 0`). -/
theorem extra_damaTrajectory_y_one (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (hdy : init.dy = 0) :
    (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My 1).y =
      matAct (augMixMat W d₂) init.y + μy • My 0 := by
  rw [damaTrajectory_y_one _ _ _ _ _ _ hdy]; simp

/-- Block second-order primal `x` update for **EXTRA** (`\eqref{appendix:EXTRA_case}`):
`𝒳_{i+2} = 𝒲_x (2 𝒳_{i+1} - 𝒳_i) - μ_x (ℳ_{x,i+1} - ℳ_{x,i})`. -/
theorem extra_damaTrajectory_x_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 2)).x =
      matAct (augMixMat W d₁)
          ((2 : ℝ) • (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 1)).x -
            (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My i).x) -
        μx • (Mx (i + 1) - Mx i) := by
  rw [damaTrajectory_x_succ_succ, extraMatrices_matAx, extraMatrices_matCx, extraMatrices_matBx,
    one_mul, sqrt_one_sub_augMixMat_sq hW d₁, one_add_sub_one_sub]
  simp only [matAct_smul_left, matAct_sub, matAct_smul, matAct_one]

/-- Block second-order maximizer `y` update for **EXTRA** (`\eqref{appendix:EXTRA_case}`):
`𝒴_{i+2} = 𝒲_y (2 𝒴_{i+1} - 𝒴_i) + μ_y (ℳ_{y,i+1} - ℳ_{y,i})`. -/
theorem extra_damaTrajectory_y_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 2)).y =
      matAct (augMixMat W d₂)
          ((2 : ℝ) • (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 1)).y -
            (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My i).y) +
        μy • (My (i + 1) - My i) := by
  rw [damaTrajectory_y_succ_succ, extraMatrices_matAy, extraMatrices_matCy, extraMatrices_matBy,
    one_mul, sqrt_one_sub_augMixMat_sq hW d₂, one_add_sub_one_sub]
  simp only [matAct_smul_left, matAct_sub, matAct_smul, matAct_one]

/-- Node-level primal `x` update for **EXTRA** (`\eqref{main:EXTRAstrategy:step1}`). -/
theorem extra_damaTrajectory_blockSlice_x_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) (k : Fin K) :
    blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 2)).x k =
      (∑ l : Fin K, W k l •
        ((2 : ℝ) •
            blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 1)).x l -
          blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My i).x l)) -
        μx • (blockSlice (Mx (i + 1)) k - blockSlice (Mx i) k) := by
  rw [extra_damaTrajectory_x_succ_succ hW]
  simp only [blockSlice_sub, blockSlice_matAct_augMixMat, blockSlice_smul]

/-- Node-level maximizer `y` update for **EXTRA** (`\eqref{main:EXTRAstrategy:step2}`). -/
theorem extra_damaTrajectory_blockSlice_y_succ_succ {W : Matrix (Fin K) (Fin K) ℝ}
    (hW : ((1 : Matrix (Fin K) (Fin K) ℝ) - W).PosSemidef) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) (k : Fin K) :
    blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 2)).y k =
      (∑ l : Fin K, W k l •
        ((2 : ℝ) •
            blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My (i + 1)).y l -
          blockSlice (damaTrajectory (extraMatrices W d₁ d₂) μx μy init Mx My i).y l)) +
        μy • (blockSlice (My (i + 1)) k - blockSlice (My i) k) := by
  rw [extra_damaTrajectory_y_succ_succ hW]
  simp only [blockSlice_add, blockSlice_sub, blockSlice_matAct_augMixMat, blockSlice_smul]

end EdAndExtra

/-! ### 4. Gradient-Tracking Realizations (`ATC-GT`, `semi-ATC-GT`, `non-ATC-GT`) -/

/-- Network-augmented gradient-tracking iterate `(𝒳_i, 𝒴_i, 𝒢_{x,i}, 𝒢_{y,i})` storing stacked
primal-maximizer variables together with stacked gradient-tracking variables. -/
@[ext]
structure GradTrackingIterate (K d₁ d₂ : ℕ) where
  /-- Stacked primal minimization iterate `𝒳_i ∈ ℝ^{K d_1}`. -/
  x : BlockVec K d₁
  /-- Stacked primal maximization iterate `𝒴_i ∈ ℝ^{K d_2}`. -/
  y : BlockVec K d₂
  /-- Stacked primal (`x`) gradient-tracking iterate `𝒢_{x,i} ∈ ℝ^{K d_1}`. -/
  gx : BlockVec K d₁
  /-- Stacked maximizer (`y`) gradient-tracking iterate `𝒢_{y,i} ∈ ℝ^{K d_2}`. -/
  gy : BlockVec K d₂

section GradientTracking

variable {K d₁ d₂ : ℕ}

/-- One step of the **ATC-GT** minimax recursion
(`\eqref{proof:ATC-GTx}`–`\eqref{proof:ATC-GTgy}`). -/
def atcGtStep (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ) (s : GradTrackingIterate K d₁ d₂)
    (MxCurr MxNext : BlockVec K d₁) (MyCurr MyNext : BlockVec K d₂) :
    GradTrackingIterate K d₁ d₂ :=
  { x := matAct (augMixMat W d₁) (s.x - μx • s.gx)
    y := matAct (augMixMat W d₂) (s.y + μy • s.gy)
    gx := matAct (augMixMat W d₁) (s.gx + MxNext - MxCurr)
    gy := matAct (augMixMat W d₂) (s.gy + MyNext - MyCurr) }

@[simp, grind =] theorem atcGtStep_x (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (atcGtStep W μx μy s Mx0 Mx1 My0 My1).x = matAct (augMixMat W d₁) (s.x - μx • s.gx) := rfl
@[simp, grind =] theorem atcGtStep_y (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (atcGtStep W μx μy s Mx0 Mx1 My0 My1).y = matAct (augMixMat W d₂) (s.y + μy • s.gy) := rfl
@[simp, grind =] theorem atcGtStep_gx (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (atcGtStep W μx μy s Mx0 Mx1 My0 My1).gx = matAct (augMixMat W d₁) (s.gx + Mx1 - Mx0) := rfl
@[simp, grind =] theorem atcGtStep_gy (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (atcGtStep W μx μy s Mx0 Mx1 My0 My1).gy = matAct (augMixMat W d₂) (s.gy + My1 - My0) := rfl

/-- Full **ATC-GT** trajectory initialized with `𝒢_{x,0} = 𝒲_x ℳ_{x,0}` and
`𝒢_{y,0} = 𝒲_y ℳ_{y,0}` (`\eqref{proof:ATC-GTx}`–`\eqref{proof:ATC-GTgy}`). -/
def atcGtTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) : ℕ → GradTrackingIterate K d₁ d₂
  | 0 => { x := x₀, y := y₀, gx := matAct (augMixMat W d₁) (Mx 0),
           gy := matAct (augMixMat W d₂) (My 0) }
  | i + 1 => atcGtStep W μx μy (atcGtTrajectory W μx μy x₀ y₀ Mx My i)
      (Mx i) (Mx (i + 1)) (My i) (My (i + 1))

@[simp, grind =] theorem atcGtTrajectory_zero (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    atcGtTrajectory W μx μy x₀ y₀ Mx My 0 =
      { x := x₀, y := y₀, gx := matAct (augMixMat W d₁) (Mx 0),
        gy := matAct (augMixMat W d₂) (My 0) } := rfl
@[simp, grind =] theorem atcGtTrajectory_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) : atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1) =
      atcGtStep W μx μy (atcGtTrajectory W μx μy x₀ y₀ Mx My i)
        (Mx i) (Mx (i + 1)) (My i) (My (i + 1)) := rfl

/-- Node-level **ATC-GT** updates
(`\eqref{main:GTstrategy:step1}`–`\eqref{main:GTstrategy:step4}`). -/
theorem atcGtTrajectory_blockSlice_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) (k : Fin K) :
    blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).gx k =
        (∑ l : Fin K, W k l • (blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).gx l +
          blockSlice (Mx (i + 1)) l - blockSlice (Mx i) l)) ∧
      blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).gy k =
        (∑ l : Fin K, W k l • (blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).gy l +
          blockSlice (My (i + 1)) l - blockSlice (My i) l)) ∧
      blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x k =
        (∑ l : Fin K, W k l • (blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).x l -
          μx • blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).gx l)) ∧
      blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y k =
        (∑ l : Fin K, W k l • (blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).y l +
          μy • blockSlice (atcGtTrajectory W μx μy x₀ y₀ Mx My i).gy l)) := by
  rw [atcGtTrajectory_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [atcGtStep_gx, atcGtStep_gy, atcGtStep_x, atcGtStep_y, blockSlice_matAct_augMixMat,
      blockSlice_add, blockSlice_sub, blockSlice_smul]

private lemma atcGt_diff_step (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {s₀ s₁ s₂ : GradTrackingIterate K d₁ d₂} {Mx₀ Mx₁ : BlockVec K d₁} {My₀ My₁ : BlockVec K d₂}
    (h1 : s₁ = atcGtStep W μx μy s₀ Mx₀ Mx₁ My₀ My₁)
    (h2x : s₂.x = matAct (augMixMat W d₁) (s₁.x - μx • s₁.gx))
    (h2y : s₂.y = matAct (augMixMat W d₂) (s₁.y + μy • s₁.gy)) :
    s₂.x - matAct (augMixMat W d₁) s₁.x =
        matAct (augMixMat W d₁) s₁.x - matAct (augMixMat W d₁ ^ 2) s₀.x -
          μx • matAct (augMixMat W d₁ ^ 2) (Mx₁ - Mx₀) ∧
      s₂.y - matAct (augMixMat W d₂) s₁.y =
        matAct (augMixMat W d₂) s₁.y - matAct (augMixMat W d₂ ^ 2) s₀.y +
          μy • matAct (augMixMat W d₂ ^ 2) (My₁ - My₀) := by
  constructor
  · have hx1 : matAct (augMixMat W d₁) s₁.x =
        matAct (augMixMat W d₁ ^ 2) s₀.x - μx • matAct (augMixMat W d₁ ^ 2) s₀.gx := by
      rw [h1, atcGtStep_x, ← matAct_mul, ← sq, matAct_sub, matAct_smul]
    have hx2 : s₂.x = matAct (augMixMat W d₁) s₁.x - μx • matAct (augMixMat W d₁ ^ 2) s₀.gx -
        μx • matAct (augMixMat W d₁ ^ 2) (Mx₁ - Mx₀) := by
      rw [h2x, h1, atcGtStep_gx, sq]
      simp only [matAct_mul, matAct_sub, matAct_add, matAct_smul, smul_add, smul_sub]; abel
    rw [hx2]; nth_rw 2 [hx1]; abel
  · have hy1 : matAct (augMixMat W d₂) s₁.y =
        matAct (augMixMat W d₂ ^ 2) s₀.y + μy • matAct (augMixMat W d₂ ^ 2) s₀.gy := by
      rw [h1, atcGtStep_y, ← matAct_mul, ← sq, matAct_add, matAct_smul]
    have hy2 : s₂.y = matAct (augMixMat W d₂) s₁.y + μy • matAct (augMixMat W d₂ ^ 2) s₀.gy +
        μy • matAct (augMixMat W d₂ ^ 2) (My₁ - My₀) := by
      rw [h2y, h1, atcGtStep_gy, sq]
      simp only [matAct_mul, matAct_sub, matAct_add, matAct_smul, smul_add, smul_sub]; abel
    rw [hy2]; nth_rw 2 [hy1]; abel

/-- Difference identity for **ATC-GT** (`\eqref{appendix:ATC-GT-diffx}`). -/
theorem atcGtTrajectory_x_sub_augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).x -
        matAct (augMixMat W d₁) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x =
      matAct (augMixMat W d₁) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x -
        matAct (augMixMat W d₁ ^ 2) (atcGtTrajectory W μx μy x₀ y₀ Mx My i).x -
        μx • matAct (augMixMat W d₁ ^ 2) (Mx (i + 1) - Mx i) :=
  (atcGt_diff_step W μx μy rfl rfl rfl).1

/-- Difference identity for **ATC-GT** (`\eqref{appendix:ATC-GT-diffy}`). -/
theorem atcGtTrajectory_y_sub_augMixMat (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).y -
        matAct (augMixMat W d₂) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y =
      matAct (augMixMat W d₂) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y -
        matAct (augMixMat W d₂ ^ 2) (atcGtTrajectory W μx μy x₀ y₀ Mx My i).y +
        μy • matAct (augMixMat W d₂ ^ 2) (My (i + 1) - My i) :=
  (atcGt_diff_step W μx μy rfl rfl rfl).2

/-- Second-order primal `x` recursion for **ATC-GT**:
`𝒳_{i+2} = 2 𝒲_x 𝒳_{i+1} - 𝒲_x^2 𝒳_i - μ_x 𝒲_x^2 (ℳ_{x,i+1} - ℳ_{x,i})`. -/
theorem atcGtTrajectory_x_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).x =
      (2 : ℝ) • matAct (augMixMat W d₁) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x -
        matAct (augMixMat W d₁ ^ 2) (atcGtTrajectory W μx μy x₀ y₀ Mx My i).x -
        μx • matAct (augMixMat W d₁ ^ 2) (Mx (i + 1) - Mx i) := by
  rw [eq_add_of_sub_eq (atcGtTrajectory_x_sub_augMixMat W μx μy x₀ y₀ Mx My i), two_smul]; abel

/-- Second-order maximizer `y` recursion for **ATC-GT**:
`𝒴_{i+2} = 2 𝒲_y 𝒴_{i+1} - 𝒲_y^2 𝒴_i + μ_y 𝒲_y^2 (ℳ_{y,i+1} - ℳ_{y,i})`. -/
theorem atcGtTrajectory_y_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).y =
      (2 : ℝ) • matAct (augMixMat W d₂) (atcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y -
        matAct (augMixMat W d₂ ^ 2) (atcGtTrajectory W μx μy x₀ y₀ Mx My i).y +
        μy • matAct (augMixMat W d₂ ^ 2) (My (i + 1) - My i) := by
  rw [eq_add_of_sub_eq (atcGtTrajectory_y_sub_augMixMat W μx μy x₀ y₀ Mx My i), two_smul]; abel

/-- Exact all-time primal-maximizer trajectory equivalence between `atcGtTrajectory` and
`damaTrajectory (atcGtMatrices W d₁ d₂)` under `𝒲_x 𝒳_0 = 𝒳_0` and `𝒲_y 𝒴_0 = 𝒴_0`. -/
theorem atcGtTrajectory_eq_damaTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {x₀ : BlockVec K d₁} {y₀ : BlockVec K d₂}
    (hx₀ : matAct (augMixMat W d₁) x₀ = x₀) (hy₀ : matAct (augMixMat W d₂) y₀ = y₀)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    ((atcGtTrajectory W μx μy x₀ y₀ Mx My i).x, (atcGtTrajectory W μx μy x₀ y₀ Mx My i).y) =
      ((damaTrajectory (atcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).x,
        (damaTrajectory (atcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).y) := by
  have hx : ∀ n : ℕ, (atcGtTrajectory W μx μy x₀ y₀ Mx My n).x =
      (damaTrajectory (atcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).x := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [atcGtTrajectory_succ, atcGtStep_x, atcGtTrajectory_zero,
        damaTrajectory_x_one _ _ _ _ _ _ rfl]; simp [sq, matAct_mul, hx₀]
    · rw [atcGtTrajectory_x_succ_succ, damaTrajectory_x_succ_succ]
      simp only [atcGtMatrices_matAx, atcGtMatrices_matCx, atcGtMatrices_matBx, mul_one,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  have hy : ∀ n : ℕ, (atcGtTrajectory W μx μy x₀ y₀ Mx My n).y =
      (damaTrajectory (atcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).y := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [atcGtTrajectory_succ, atcGtStep_y, atcGtTrajectory_zero,
        damaTrajectory_y_one _ _ _ _ _ _ rfl]; simp [sq, matAct_mul, hy₀]
    · rw [atcGtTrajectory_y_succ_succ, damaTrajectory_y_succ_succ]
      simp only [atcGtMatrices_matAy, atcGtMatrices_matCy, atcGtMatrices_matBy, mul_one,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  exact Prod.ext (hx i) (hy i)

/-- One step of the **semi-ATC-GT** minimax recursion
(`\eqref{appendix:semi-ATC-GT-diffx}`–`\eqref{appendix:semi-ATC-GT-diffy}`). -/
def semiAtcGtStep (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ) (s : GradTrackingIterate K d₁ d₂)
    (MxCurr MxNext : BlockVec K d₁) (MyCurr MyNext : BlockVec K d₂) :
    GradTrackingIterate K d₁ d₂ :=
  { x := matAct (augMixMat W d₁) s.x - μx • s.gx
    y := matAct (augMixMat W d₂) s.y + μy • s.gy
    gx := matAct (augMixMat W d₁) (s.gx + MxNext - MxCurr)
    gy := matAct (augMixMat W d₂) (s.gy + MyNext - MyCurr) }

@[simp, grind =] theorem semiAtcGtStep_x (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (semiAtcGtStep W μx μy s Mx0 Mx1 My0 My1).x = matAct (augMixMat W d₁) s.x - μx • s.gx := rfl
@[simp, grind =] theorem semiAtcGtStep_y (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (semiAtcGtStep W μx μy s Mx0 Mx1 My0 My1).y = matAct (augMixMat W d₂) s.y + μy • s.gy := rfl
@[simp, grind =] theorem semiAtcGtStep_gx (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (semiAtcGtStep W μx μy s Mx0 Mx1 My0 My1).gx = matAct (augMixMat W d₁) (s.gx + Mx1 - Mx0) := rfl
@[simp, grind =] theorem semiAtcGtStep_gy (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (semiAtcGtStep W μx μy s Mx0 Mx1 My0 My1).gy = matAct (augMixMat W d₂) (s.gy + My1 - My0) := rfl

/-- **semi-ATC-GT** trajectory initialized with `𝒢_{x,0} = ℳ_{x,0}` and `𝒢_{y,0} = ℳ_{y,0}`. -/
def semiAtcGtTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) : ℕ → GradTrackingIterate K d₁ d₂
  | 0 => { x := x₀, y := y₀, gx := Mx 0, gy := My 0 }
  | i + 1 => semiAtcGtStep W μx μy (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i)
      (Mx i) (Mx (i + 1)) (My i) (My (i + 1))

@[simp, grind =] theorem semiAtcGtTrajectory_zero (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    semiAtcGtTrajectory W μx μy x₀ y₀ Mx My 0 = { x := x₀, y := y₀, gx := Mx 0, gy := My 0 } := rfl
@[simp, grind =] theorem semiAtcGtTrajectory_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) : semiAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1) =
      semiAtcGtStep W μx μy (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i)
        (Mx i) (Mx (i + 1)) (My i) (My (i + 1)) := rfl

/-- **semi-ATC-GT** trajectory with pre-mixed initialization `𝒢_{x,0} = 𝒲_x ℳ_{x,0}` and
`𝒢_{y,0} = 𝒲_y ℳ_{y,0}` realizing `𝒳_1 = 𝒲_x (𝒳_0 - μ_x ℳ_{x,0})`. -/
def semiAtcGtMixedTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) : ℕ → GradTrackingIterate K d₁ d₂
  | 0 => { x := x₀, y := y₀, gx := matAct (augMixMat W d₁) (Mx 0),
           gy := matAct (augMixMat W d₂) (My 0) }
  | i + 1 => semiAtcGtStep W μx μy (semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My i)
      (Mx i) (Mx (i + 1)) (My i) (My (i + 1))

@[simp, grind =] theorem semiAtcGtMixedTrajectory_zero (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My 0 =
      { x := x₀, y := y₀, gx := matAct (augMixMat W d₁) (Mx 0),
        gy := matAct (augMixMat W d₂) (My 0) } := rfl
@[simp, grind =] theorem semiAtcGtMixedTrajectory_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) : semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My (i + 1) =
      semiAtcGtStep W μx μy (semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My i)
        (Mx i) (Mx (i + 1)) (My i) (My (i + 1)) := rfl

private lemma semiAtcGt_second_order_step (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {s₀ s₁ s₂ : GradTrackingIterate K d₁ d₂} {Mx₀ Mx₁ : BlockVec K d₁} {My₀ My₁ : BlockVec K d₂}
    (h1 : s₁ = semiAtcGtStep W μx μy s₀ Mx₀ Mx₁ My₀ My₁)
    (h2x : s₂.x = matAct (augMixMat W d₁) s₁.x - μx • s₁.gx)
    (h2y : s₂.y = matAct (augMixMat W d₂) s₁.y + μy • s₁.gy) :
    s₂.x = (2 : ℝ) • matAct (augMixMat W d₁) s₁.x - matAct (augMixMat W d₁ ^ 2) s₀.x -
        μx • matAct (augMixMat W d₁) (Mx₁ - Mx₀) ∧
      s₂.y = (2 : ℝ) • matAct (augMixMat W d₂) s₁.y - matAct (augMixMat W d₂ ^ 2) s₀.y +
        μy • matAct (augMixMat W d₂) (My₁ - My₀) := by
  have hx1 : μx • s₀.gx = matAct (augMixMat W d₁) s₀.x - s₁.x := by rw [h1]; simp
  have hy1 : μy • s₀.gy = s₁.y - matAct (augMixMat W d₂) s₀.y := by rw [h1]; simp
  constructor
  · have hgx : μx • s₁.gx = matAct (augMixMat W d₁) (μx • s₀.gx) +
        μx • matAct (augMixMat W d₁) (Mx₁ - Mx₀) := by
      rw [h1, semiAtcGtStep_gx]
      simp only [matAct_add, matAct_sub, matAct_smul, smul_add, smul_sub]; abel
    rw [h2x, hgx, hx1, matAct_sub, ← matAct_mul, ← sq, two_smul]; abel
  · have hgy : μy • s₁.gy = matAct (augMixMat W d₂) (μy • s₀.gy) +
        μy • matAct (augMixMat W d₂) (My₁ - My₀) := by
      rw [h1, semiAtcGtStep_gy]
      simp only [matAct_add, matAct_sub, matAct_smul, smul_add, smul_sub]; abel
    rw [h2y, hgy, hy1, matAct_sub, ← matAct_mul, ← sq, two_smul]; abel

/-- Second-order primal `x` recursion for **semi-ATC-GT** (`\eqref{appendix:semi-ATC-GT-diffx}`). -/
theorem semiAtcGtTrajectory_x_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).x =
      (2 : ℝ) • matAct (augMixMat W d₁) (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x -
        matAct (augMixMat W d₁ ^ 2) (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i).x -
        μx • matAct (augMixMat W d₁) (Mx (i + 1) - Mx i) :=
  (semiAtcGt_second_order_step W μx μy rfl rfl rfl).1

/-- Second-order maximizer `y` recursion for **semi-ATC-GT**
(`\eqref{appendix:semi-ATC-GT-diffy}`). -/
theorem semiAtcGtTrajectory_y_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).y =
      (2 : ℝ) • matAct (augMixMat W d₂) (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y -
        matAct (augMixMat W d₂ ^ 2) (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i).y +
        μy • matAct (augMixMat W d₂) (My (i + 1) - My i) :=
  (semiAtcGt_second_order_step W μx μy rfl rfl rfl).2

/-- Exact all-time primal-maximizer trajectory equivalence between `semiAtcGtTrajectory` and
`damaTrajectory (semiAtcGtMatrices W d₁ d₂)` with initial dual state `(μ_x ℳ_{x,0}, -μ_y ℳ_{y,0})`
under `𝒲_x 𝒳_0 = 𝒳_0` and `𝒲_y 𝒴_0 = 𝒴_0`. -/
theorem semiAtcGtTrajectory_eq_damaTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {x₀ : BlockVec K d₁} {y₀ : BlockVec K d₂}
    (hx₀ : matAct (augMixMat W d₁) x₀ = x₀) (hy₀ : matAct (augMixMat W d₂) y₀ = y₀)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    ((semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i).x,
        (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My i).y) =
      ((damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy
          ⟨x₀, y₀, μx • Mx 0, -(μy • My 0)⟩ Mx My i).x,
        (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy
          ⟨x₀, y₀, μx • Mx 0, -(μy • My 0)⟩ Mx My i).y) := by
  have hx : ∀ n : ℕ, (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My n).x =
      (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy
        ⟨x₀, y₀, μx • Mx 0, -(μy • My 0)⟩ Mx My n).x := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [semiAtcGtTrajectory_succ, semiAtcGtStep_x, semiAtcGtTrajectory_zero,
        damaTrajectory_x_succ, damaTrajectory_zero]
      simp only [semiAtcGtMatrices_matAx, semiAtcGtMatrices_matCx, semiAtcGtMatrices_matBx,
        matAct_sub_left, matAct_one, matAct_sub, matAct_smul, smul_sub, hx₀]; abel
    · rw [semiAtcGtTrajectory_x_succ_succ, damaTrajectory_x_succ_succ]
      simp only [semiAtcGtMatrices_matAx, semiAtcGtMatrices_matCx, semiAtcGtMatrices_matBx, ← sq,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  have hy : ∀ n : ℕ, (semiAtcGtTrajectory W μx μy x₀ y₀ Mx My n).y =
      (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy
        ⟨x₀, y₀, μx • Mx 0, -(μy • My 0)⟩ Mx My n).y := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [semiAtcGtTrajectory_succ, semiAtcGtStep_y, semiAtcGtTrajectory_zero,
        damaTrajectory_y_succ, damaTrajectory_zero]
      simp only [semiAtcGtMatrices_matAy, semiAtcGtMatrices_matCy, semiAtcGtMatrices_matBy,
        matAct_sub_left, matAct_one, matAct_add, matAct_neg, matAct_smul, smul_sub, hy₀]; abel
    · rw [semiAtcGtTrajectory_y_succ_succ, damaTrajectory_y_succ_succ]
      simp only [semiAtcGtMatrices_matAy, semiAtcGtMatrices_matCy, semiAtcGtMatrices_matBy, ← sq,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  exact Prod.ext (hx i) (hy i)

/-- Exact all-time primal-maximizer trajectory equivalence between `semiAtcGtMixedTrajectory` and
`damaTrajectory (semiAtcGtMatrices W d₁ d₂)` with zero initial dual state `(0, 0)` under
`𝒲_x 𝒳_0 = 𝒳_0` and `𝒲_y 𝒴_0 = 𝒴_0`. -/
theorem semiAtcGtMixedTrajectory_eq_damaTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {x₀ : BlockVec K d₁} {y₀ : BlockVec K d₂}
    (hx₀ : matAct (augMixMat W d₁) x₀ = x₀) (hy₀ : matAct (augMixMat W d₂) y₀ = y₀)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    ((semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My i).x,
        (semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My i).y) =
      ((damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).x,
        (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).y) := by
  let gm := semiAtcGtMixedTrajectory W μx μy x₀ y₀ Mx My
  have hx : ∀ n : ℕ, (gm n).x =
      (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).x := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [damaTrajectory_x_one _ _ _ _ _ _ rfl]; dsimp [gm]; simp [hx₀]
    · have hstep := (semiAtcGt_second_order_step W μx μy
        (s₀ := gm j) (s₁ := gm (j + 1)) (s₂ := gm (j + 2)) rfl rfl rfl).1
      rw [hstep, damaTrajectory_x_succ_succ]
      simp only [semiAtcGtMatrices_matAx, semiAtcGtMatrices_matCx, semiAtcGtMatrices_matBx, ← sq,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  have hy : ∀ n : ℕ, (gm n).y =
      (damaTrajectory (semiAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).y := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [damaTrajectory_y_one _ _ _ _ _ _ rfl]; dsimp [gm]; simp [hy₀]
    · have hstep := (semiAtcGt_second_order_step W μx μy
        (s₀ := gm j) (s₁ := gm (j + 1)) (s₂ := gm (j + 2)) rfl rfl rfl).2
      rw [hstep, damaTrajectory_y_succ_succ]
      simp only [semiAtcGtMatrices_matAy, semiAtcGtMatrices_matCy, semiAtcGtMatrices_matBy, ← sq,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, hj0, hj1]
  exact Prod.ext (hx i) (hy i)

/-- One step of the **non-ATC-GT** minimax recursion
(`\eqref{appendix:non-ATC-GT-diffx}`–`\eqref{appendix:non-ATC-GT-diffy}`). -/
def nonAtcGtStep (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ) (s : GradTrackingIterate K d₁ d₂)
    (MxCurr MxNext : BlockVec K d₁) (MyCurr MyNext : BlockVec K d₂) :
    GradTrackingIterate K d₁ d₂ :=
  { x := matAct (augMixMat W d₁) s.x - μx • s.gx
    y := matAct (augMixMat W d₂) s.y + μy • s.gy
    gx := matAct (augMixMat W d₁) s.gx + MxNext - MxCurr
    gy := matAct (augMixMat W d₂) s.gy + MyNext - MyCurr }

@[simp, grind =] theorem nonAtcGtStep_x (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (nonAtcGtStep W μx μy s Mx0 Mx1 My0 My1).x = matAct (augMixMat W d₁) s.x - μx • s.gx := rfl
@[simp, grind =] theorem nonAtcGtStep_y (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (nonAtcGtStep W μx μy s Mx0 Mx1 My0 My1).y = matAct (augMixMat W d₂) s.y + μy • s.gy := rfl
@[simp, grind =] theorem nonAtcGtStep_gx (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (nonAtcGtStep W μx μy s Mx0 Mx1 My0 My1).gx = matAct (augMixMat W d₁) s.gx + Mx1 - Mx0 := rfl
@[simp, grind =] theorem nonAtcGtStep_gy (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (s : GradTrackingIterate K d₁ d₂) (Mx0 Mx1 : BlockVec K d₁) (My0 My1 : BlockVec K d₂) :
    (nonAtcGtStep W μx μy s Mx0 Mx1 My0 My1).gy = matAct (augMixMat W d₂) s.gy + My1 - My0 := rfl

/-- Full **non-ATC-GT** trajectory initialized with `𝒢_{x,0} = ℳ_{x,0}` and `𝒢_{y,0} = ℳ_{y,0}`. -/
def nonAtcGtTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) : ℕ → GradTrackingIterate K d₁ d₂
  | 0 => { x := x₀, y := y₀, gx := Mx 0, gy := My 0 }
  | i + 1 => nonAtcGtStep W μx μy (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i)
      (Mx i) (Mx (i + 1)) (My i) (My (i + 1))

@[simp, grind =] theorem nonAtcGtTrajectory_zero (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    nonAtcGtTrajectory W μx μy x₀ y₀ Mx My 0 = { x := x₀, y := y₀, gx := Mx 0, gy := My 0 } := rfl
@[simp, grind =] theorem nonAtcGtTrajectory_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) : nonAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1) =
      nonAtcGtStep W μx μy (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i)
        (Mx i) (Mx (i + 1)) (My i) (My (i + 1)) := rfl

private lemma nonAtcGt_second_order_step (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {s₀ s₁ s₂ : GradTrackingIterate K d₁ d₂} {Mx₀ Mx₁ : BlockVec K d₁} {My₀ My₁ : BlockVec K d₂}
    (h1 : s₁ = nonAtcGtStep W μx μy s₀ Mx₀ Mx₁ My₀ My₁)
    (h2x : s₂.x = matAct (augMixMat W d₁) s₁.x - μx • s₁.gx)
    (h2y : s₂.y = matAct (augMixMat W d₂) s₁.y + μy • s₁.gy) :
    s₂.x = (2 : ℝ) • matAct (augMixMat W d₁) s₁.x - matAct (augMixMat W d₁ ^ 2) s₀.x -
        μx • (Mx₁ - Mx₀) ∧
      s₂.y = (2 : ℝ) • matAct (augMixMat W d₂) s₁.y - matAct (augMixMat W d₂ ^ 2) s₀.y +
        μy • (My₁ - My₀) := by
  have hx1 : μx • s₀.gx = matAct (augMixMat W d₁) s₀.x - s₁.x := by rw [h1]; simp
  have hy1 : μy • s₀.gy = s₁.y - matAct (augMixMat W d₂) s₀.y := by rw [h1]; simp
  constructor
  · have hgx : μx • s₁.gx = matAct (augMixMat W d₁) (μx • s₀.gx) + μx • (Mx₁ - Mx₀) := by
      rw [h1, nonAtcGtStep_gx]; simp only [smul_sub, smul_add, matAct_smul]; abel
    rw [h2x, hgx, hx1, matAct_sub, ← matAct_mul, ← sq, two_smul]; abel
  · have hgy : μy • s₁.gy = matAct (augMixMat W d₂) (μy • s₀.gy) + μy • (My₁ - My₀) := by
      rw [h1, nonAtcGtStep_gy]; simp only [smul_sub, smul_add, matAct_smul]; abel
    rw [h2y, hgy, hy1, matAct_sub, ← matAct_mul, ← sq, two_smul]; abel

/-- Second-order primal `x` recursion for **non-ATC-GT** (`\eqref{appendix:non-ATC-GT-diffx}`). -/
theorem nonAtcGtTrajectory_x_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).x =
      (2 : ℝ) • matAct (augMixMat W d₁) (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).x -
        matAct (augMixMat W d₁ ^ 2) (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i).x -
        μx • (Mx (i + 1) - Mx i) :=
  (nonAtcGt_second_order_step W μx μy rfl rfl rfl).1

/-- Second-order maximizer `y` recursion for **non-ATC-GT**
(`\eqref{appendix:non-ATC-GT-diffy}`). -/
theorem nonAtcGtTrajectory_y_succ_succ (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    (x₀ : BlockVec K d₁) (y₀ : BlockVec K d₂) (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (i : ℕ) :
    (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 2)).y =
      (2 : ℝ) • matAct (augMixMat W d₂) (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My (i + 1)).y -
        matAct (augMixMat W d₂ ^ 2) (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i).y +
        μy • (My (i + 1) - My i) :=
  (nonAtcGt_second_order_step W μx μy rfl rfl rfl).2

/-- Exact all-time primal-maximizer trajectory equivalence between `nonAtcGtTrajectory` and
`damaTrajectory (nonAtcGtMatrices W d₁ d₂)` under `𝒲_x 𝒳_0 = 𝒳_0` and `𝒲_y 𝒴_0 = 𝒴_0`. -/
theorem nonAtcGtTrajectory_eq_damaTrajectory (W : Matrix (Fin K) (Fin K) ℝ) (μx μy : ℝ)
    {x₀ : BlockVec K d₁} {y₀ : BlockVec K d₂}
    (hx₀ : matAct (augMixMat W d₁) x₀ = x₀) (hy₀ : matAct (augMixMat W d₂) y₀ = y₀)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    ((nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i).x, (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My i).y) =
      ((damaTrajectory (nonAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).x,
        (damaTrajectory (nonAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My i).y) := by
  have hx : ∀ n : ℕ, (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My n).x =
      (damaTrajectory (nonAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).x := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [nonAtcGtTrajectory_succ, nonAtcGtStep_x, nonAtcGtTrajectory_zero,
        damaTrajectory_x_one _ _ _ _ _ _ rfl]; simp [matAct_sq_eq_self_of_fixed hx₀, hx₀]
    · rw [nonAtcGtTrajectory_x_succ_succ, damaTrajectory_x_succ_succ]
      simp only [nonAtcGtMatrices_matAx, nonAtcGtMatrices_matCx, nonAtcGtMatrices_matBx, one_mul,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, matAct_one, hj0, hj1]
  have hy : ∀ n : ℕ, (nonAtcGtTrajectory W μx μy x₀ y₀ Mx My n).y =
      (damaTrajectory (nonAtcGtMatrices W d₁ d₂) μx μy ⟨x₀, y₀, 0, 0⟩ Mx My n).y := by
    refine two_step_seq_eq rfl ?_ fun j hj0 hj1 ↦ ?_
    · rw [nonAtcGtTrajectory_succ, nonAtcGtStep_y, nonAtcGtTrajectory_zero,
        damaTrajectory_y_one _ _ _ _ _ _ rfl]; simp [matAct_sq_eq_self_of_fixed hy₀, hy₀]
    · rw [nonAtcGtTrajectory_y_succ_succ, damaTrajectory_y_succ_succ]
      simp only [nonAtcGtMatrices_matAy, nonAtcGtMatrices_matCy, nonAtcGtMatrices_matBy, one_mul,
        one_add_sq_sub_one_sub_sq, matAct_smul_left, matAct_one, hj0, hj1]
  exact Prod.ext (hx i) (hy i)

end GradientTracking

end

end Papers.arxiv_2512_13920
