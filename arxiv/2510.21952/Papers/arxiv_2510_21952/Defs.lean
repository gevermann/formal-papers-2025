module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RangeRestricted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Definitions for the Orbital Minimization Method (OMM)

This module defines the matrix and operator orbital minimization method (OMM) objectives, their
higher-order polynomial and Neumann-series formulations, joint and sequential nesting variants,
the Sanger surrogate and vector field, the low-rank approximation (LoRA) objective, and the
inverse-operator parameterization.

All declarations live in `namespace Papers.«arxiv-2510.21952»` and use an explicit `_def` and
entrywise `@[simp]` API boundary over `public section`.

## Main declarations

* `Papers.«arxiv-2510.21952».ommOneObj`: the first-order matrix OMM objective.
* `Papers.«arxiv-2510.21952».ommNeumannPoly`, `Papers.«arxiv-2510.21952».ommTildeObj`: the
  Neumann-series polynomial and original higher-order matrix OMM-$p$ objective.
* `Papers.«arxiv-2510.21952».ommObj`, `Papers.«arxiv-2510.21952».ommBinomialObj`: the
  reformulated trace-power and expanded polynomial forms of the matrix OMM-$p$ objective.
* `Papers.«arxiv-2510.21952».prefixCols_mul_transpose`,
  `Papers.«arxiv-2510.21952».prefixCols_succ_mul_transpose`,
  `Papers.«arxiv-2510.21952».ommJntObj`: outer-product identities for `Matrix.prefixCols` and
  jointly nested matrix OMM-$p$ objective.
* `Papers.«arxiv-2510.21952».rayleighTraceObj`, `Papers.«arxiv-2510.21952».sangerField`: the
  multicolumn Rayleigh quotient objective and Sanger update matrix field.
* `Papers.«arxiv-2510.21952».secondMoment`, `Papers.«arxiv-2510.21952».opOmmObj`,
  `Papers.«arxiv-2510.21952».opOmmOneObj`: inner-product second-moment (Gram) matrices and the
  operator OMM-$p$ objective on a real inner product space.
* `Papers.«arxiv-2510.21952».seqSecondMoment`, `Papers.«arxiv-2510.21952».opOmmSeqSurrogate`,
  `Papers.«arxiv-2510.21952».opOmmSangerSurrogate`: partially stop-gradient moment matrix and
  sequential / Sanger surrogate objectives.
* `Papers.«arxiv-2510.21952».jointNestingMask`, `Papers.«arxiv-2510.21952».opOmmJntObj`,
  `Papers.«arxiv-2510.21952».opOmmJntLiteralFormula`,
  `Papers.«arxiv-2510.21952».opOmmJntMaskObj`: jointly nested operator OMM-$1$ objective, the
  literal paper RHS formula, and the corrected matrix-mask formula.
* `Papers.«arxiv-2510.21952».opLoraObj`, `Papers.«arxiv-2510.21952».opOmmInvObj`,
  `Papers.«arxiv-2510.21952».opOmmInvPMapObj`: the low-rank approximation objective and the
  linear / unbounded `LinearPMap` inverse-operator OMM-$1$ objectives.

## Source correspondence

Formalizes the definitions in `neurips_2025.tex`
(`arXiv:2510.21952v1`) across Sections 2.1–2.3 (`eq:multicol_rayleigh`, `eq:omm`,
`eq:omm_original_form`, `eq:omm_higher_order`, `eq:omm_higher_order_function`,
`eq:omm_seq_surrogate`), Section 3.2.2, and Appendix B.1.

## Source notes

See `## Formalization Notes` in `Papers/arxiv-2510.21952/README.md` for the joint nesting
matrix-mask formula discrepancy modeled via `opOmmJntLiteralFormula` and `opOmmJntMaskObj`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset
open scoped InnerProductSpace

/-! ### 1. Matrix OMM Objectives and Nesting -/

section MatrixDefs

/-- The first-order matrix orbital minimization method (OMM-1) objective
`-\mathrm{tr}((2 I_k - V^T V) V^T A V)`. -/
def ommOneObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : ℝ :=
  -(((2 : ℝ) • (1 : Matrix κ κ ℝ) - Vᵀ * V) * (Vᵀ * A * V)).trace

/-- Definitional unfolding for `ommOneObj`. -/
theorem ommOneObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommOneObj A V = -(((2 : ℝ) • (1 : Matrix κ κ ℝ) - Vᵀ * V) * (Vᵀ * A * V)).trace :=
  (rfl)

/-- The truncated Neumann series matrix `Q_p(V) = \sum_{i=0}^{2p-1} (I_k - V^T V)^i` used in the
original higher-order OMM-`p` objective. -/
def ommNeumannPoly {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (V : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  ∑ i ∈ Finset.range (2 * p), ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i

/-- Definitional unfolding for `ommNeumannPoly`. -/
theorem ommNeumannPoly_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (V : Matrix ι κ ℝ) :
    ommNeumannPoly p V = ∑ i ∈ Finset.range (2 * p), ((1 : Matrix κ κ ℝ) - Vᵀ * V) ^ i :=
  (rfl)

/-- The original Neumann-series higher-order matrix OMM-`p` objective
`-\mathrm{tr}(Q_p(V) V^T A V)`. -/
def ommTildeObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : ℝ :=
  -(ommNeumannPoly p V * (Vᵀ * A * V)).trace

/-- Definitional unfolding for `ommTildeObj`. -/
theorem ommTildeObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommTildeObj p A V = -(ommNeumannPoly p V * (Vᵀ * A * V)).trace :=
  (rfl)

/-- The reformulated matrix OMM-`p` objective
`\mathrm{tr}((I_d - V V^T)^{2p} A) - \mathrm{tr}(A)`. -/
def ommObj {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : ℝ :=
  (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ (2 * p) * A).trace - A.trace

/-- Definitional unfolding for `ommObj`. -/
theorem ommObj_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommObj p A V = (((1 : Matrix ι ι ℝ) - V * Vᵀ) ^ (2 * p) * A).trace - A.trace :=
  (rfl)

/-- The expanded binomial polynomial form of the matrix OMM-`p` objective
`\mathrm{tr}((\sum_{j=1}^{2p} (-1)^j \binom{2p}{j} (V^T V)^{j-1}) V^T A V)`. -/
def ommBinomialObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : ℝ :=
  ((∑ j ∈ Finset.Icc 1 (2 * p),
    ((-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ)) • (Vᵀ * V) ^ (j - 1)) * (Vᵀ * A * V)).trace

/-- Definitional unfolding for `ommBinomialObj`. -/
theorem ommBinomialObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    ommBinomialObj p A V =
      ((∑ j ∈ Finset.Icc 1 (2 * p),
        ((-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ)) • (Vᵀ * V) ^ (j - 1)) *
        (Vᵀ * A * V)).trace :=
  (rfl)

/-- The multicolumn Rayleigh quotient trace `\mathrm{tr}(V^T A V)`. -/
def rayleighTraceObj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : ℝ :=
  (Vᵀ * A * V).trace

/-- Definitional unfolding for `rayleighTraceObj`. -/
theorem rayleighTraceObj_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    rayleighTraceObj A V = (Vᵀ * A * V).trace :=
  (rfl)

/-- The Sanger streaming PCA update matrix field `(I_d - V V^T) A V`. -/
def sangerField {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  ((1 : Matrix ι ι ℝ) - V * Vᵀ) * A * V

/-- Definitional unfolding for `sangerField`. -/
theorem sangerField_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    sangerField A V = ((1 : Matrix ι ι ℝ) - V * Vᵀ) * A * V :=
  (rfl)

end MatrixDefs

section PrefixMatrixDefs

/-- Product of `Matrix.prefixCols` with its transpose decomposes as the sum of column outer
products. -/
theorem prefixCols_mul_transpose {ι : Type*} {k : ℕ} (V : Matrix ι (Fin k) ℝ)
    (m : ℕ) (hm : m ≤ k) (r s : ι) :
    (V.prefixCols hm * (V.prefixCols hm)ᵀ) r s =
      ∑ j : Fin m, V r (Fin.castLE hm j) * V s (Fin.castLE hm j) := by
  simp [Matrix.mul_apply]

/-- Extending `Matrix.prefixCols` by one column adds the outer product of the new column. -/
theorem prefixCols_succ_mul_transpose {ι : Type*} {k : ℕ} (V : Matrix ι (Fin k) ℝ) (i : Fin k) :
    V.prefixCols i.2 * (V.prefixCols i.2)ᵀ =
      V.prefixCols i.2.le * (V.prefixCols i.2.le)ᵀ +
        Matrix.of fun r s ↦ V r i * V s i := by
  ext r s
  simp only [prefixCols_mul_transpose, Matrix.add_apply, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.castLE_castSucc, Fin.last]

/-- Jointly nested matrix OMM-`p` objective
`\sum_{i=1}^k \alpha_i \mathcal{L}_{\mathrm{omm}}^{(p)}(V_{1:i})`. -/
def ommJntObj {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (p : ℕ) (α : Fin k → ℝ) (A : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, α i * ommObj p A (V.prefixCols i.2)

/-- Definitional unfolding for `ommJntObj`. -/
theorem ommJntObj_def {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (p : ℕ) (α : Fin k → ℝ) (A : Matrix ι ι ℝ) (V : Matrix ι (Fin k) ℝ) :
    ommJntObj p α A V =
      ∑ i : Fin k, α i * ommObj p A (V.prefixCols i.2) :=
  (rfl)

end PrefixMatrixDefs

/-! ### 2. Operator OMM Objectives and Nesting Surrogates -/

section OperatorDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The second-moment (Gram) matrix `M[f, g]` with `(i, j)` entry `⟪f i, g j⟫_ℝ`. -/
def secondMoment {κ : Type*} (f g : κ → H) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ⟪f i, g j⟫_ℝ

/-- Definitional unfolding for `secondMoment`. -/
theorem secondMoment_def {κ : Type*} (f g : κ → H) :
    secondMoment f g = Matrix.of fun i j ↦ ⟪f i, g j⟫_ℝ :=
  (rfl)

@[simp]
theorem secondMoment_apply {κ : Type*} (f g : κ → H) (i j : κ) :
    secondMoment f g i j = ⟪f i, g j⟫_ℝ :=
  (rfl)

/-- Symmetry of the self second-moment matrix `M[f, f]`. -/
theorem secondMoment_self_transpose {κ : Type*} (f : κ → H) :
    (secondMoment f f)ᵀ = secondMoment f f := by
  ext i j
  simp [real_inner_comm]

/-- The general operator OMM-`p` objective
`\mathrm{tr}((\sum_{j=1}^{2p} (-1)^j \binom{2p}{j} M[f]^{j-1}) M[f, Tf])`. -/
def opOmmObj {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : H →ₗ[ℝ] H) (p : ℕ) (f : κ → H) : ℝ :=
  ((∑ j ∈ Finset.Icc 1 (2 * p),
    ((-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ)) • (secondMoment f f) ^ (j - 1)) *
    secondMoment f (T ∘ f)).trace

/-- Definitional unfolding for `opOmmObj`. -/
theorem opOmmObj_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (T : H →ₗ[ℝ] H) (p : ℕ) (f : κ → H) :
    opOmmObj T p f =
      ((∑ j ∈ Finset.Icc 1 (2 * p),
        ((-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ)) • (secondMoment f f) ^ (j - 1)) *
        secondMoment f (T ∘ f)).trace :=
  (rfl)

/-- The first-order operator OMM-1 objective
`-2 \mathrm{tr}(M[f, Tf]) + \mathrm{tr}(M[f] M[f, Tf])`. -/
def opOmmOneObj {κ : Type*} [Fintype κ] (T : H →ₗ[ℝ] H) (f : κ → H) : ℝ :=
  -2 * (secondMoment f (T ∘ f)).trace + (secondMoment f f * secondMoment f (T ∘ f)).trace

/-- Definitional unfolding for `opOmmOneObj`. -/
theorem opOmmOneObj_def {κ : Type*} [Fintype κ] (T : H →ₗ[ℝ] H) (f : κ → H) :
    opOmmOneObj T f =
      -2 * (secondMoment f (T ∘ f)).trace + (secondMoment f f * secondMoment f (T ∘ f)).trace :=
  (rfl)

/-- Partially stop-gradient second-moment matrix `M^{\mathrm{seq}}[f, g]`, distinguishing live
arguments `f, g` from frozen stop-gradient copies `fSg, gSg` (`f` active on `i ≥ j`, `g` active
on `i ≤ j`). -/
def seqSecondMoment {k : ℕ} (f fSg g gSg : Fin k → H) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ⟪f i, g j⟫_ℝ
    else if i < j then ⟪fSg i, g j⟫_ℝ
    else ⟪f i, gSg j⟫_ℝ

/-- Definitional unfolding for `seqSecondMoment`. -/
theorem seqSecondMoment_def {k : ℕ} (f fSg g gSg : Fin k → H) :
    seqSecondMoment f fSg g gSg =
      Matrix.of fun i j ↦
        if i = j then ⟪f i, g j⟫_ℝ
        else if i < j then ⟪fSg i, g j⟫_ℝ
        else ⟪f i, gSg j⟫_ℝ :=
  (rfl)

@[simp]
theorem seqSecondMoment_apply {k : ℕ} (f fSg g gSg : Fin k → H) (i j : Fin k) :
    seqSecondMoment f fSg g gSg i j =
      if i = j then ⟪f i, g j⟫_ℝ
      else if i < j then ⟪fSg i, g j⟫_ℝ
      else ⟪f i, gSg j⟫_ℝ :=
  (rfl)

/-- On the diagonal `fSg = f` and `gSg = g`, `seqSecondMoment` coincides with `secondMoment`. -/
@[simp]
theorem seqSecondMoment_self {k : ℕ} (f g : Fin k → H) :
    seqSecondMoment f f g g = secondMoment f g := by
  ext i j
  simp only [seqSecondMoment_apply, secondMoment_apply]
  split_ifs <;> rfl

/-- The sequential-nesting surrogate objective evaluated with live tuple `f` and stop-gradient
tuple `fSg`. -/
def opOmmSeqSurrogate {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) : ℝ :=
  -2 * (seqSecondMoment f fSg (T ∘ f) (T ∘ fSg)).trace +
    (seqSecondMoment f fSg f fSg * seqSecondMoment f fSg (T ∘ f) (T ∘ fSg)).trace

/-- Definitional unfolding for `opOmmSeqSurrogate`. -/
theorem opOmmSeqSurrogate_def {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) :
    opOmmSeqSurrogate T f fSg =
      -2 * (seqSecondMoment f fSg (T ∘ f) (T ∘ fSg)).trace +
        (seqSecondMoment f fSg f fSg * seqSecondMoment f fSg (T ∘ f) (T ∘ fSg)).trace :=
  (rfl)

/-- The Sanger-variant stop-gradient surrogate objective evaluated with live tuple `f` and
stop-gradient tuple `fSg`. -/
def opOmmSangerSurrogate {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) : ℝ :=
  -2 * (secondMoment f (T ∘ f)).trace +
    (seqSecondMoment f fSg f fSg * secondMoment fSg (T ∘ fSg)).trace

/-- Definitional unfolding for `opOmmSangerSurrogate`. -/
theorem opOmmSangerSurrogate_def {k : ℕ} (T : H →ₗ[ℝ] H) (f fSg : Fin k → H) :
    opOmmSangerSurrogate T f fSg =
      -2 * (secondMoment f (T ∘ f)).trace +
        (seqSecondMoment f fSg f fSg * secondMoment fSg (T ∘ fSg)).trace :=
  (rfl)

/-- The joint nesting mask matrix `P` with `P_{ij} = \sum_{l = \max(i, j)}^{k-1} \alpha_l`. -/
def jointNestingMask {k : ℕ} (α : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ∑ l : Fin k, if max i j ≤ l then α l else 0

/-- Definitional unfolding for `jointNestingMask`. -/
theorem jointNestingMask_def {k : ℕ} (α : Fin k → ℝ) :
    jointNestingMask α = Matrix.of fun i j ↦ ∑ l : Fin k, if max i j ≤ l then α l else 0 :=
  (rfl)

@[simp]
theorem jointNestingMask_apply {k : ℕ} (α : Fin k → ℝ) (i j : Fin k) :
    jointNestingMask α i j = ∑ l : Fin k, if max i j ≤ l then α l else 0 :=
  (rfl)

/-- Jointly nested operator OMM-1 objective
`\sum_{i=1}^k \alpha_i \mathcal{L}_{\mathrm{omm}}^{(1)}(f_{1:i})`. -/
def opOmmJntObj {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) : ℝ :=
  ∑ i : Fin k, α i * opOmmOneObj T (fun j : Fin (i.1 + 1) ↦ f (Fin.castLE i.2 j))

/-- Definitional unfolding for `opOmmJntObj`. -/
theorem opOmmJntObj_def {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntObj T α f =
      ∑ i : Fin k, α i * opOmmOneObj T (fun j : Fin (i.1 + 1) ↦ f (Fin.castLE i.2 j)) :=
  (rfl)

/-- Literal matrix-mask expression printed in the paper for jointly nested operator OMM-1:
`\mathrm{tr}(P \odot (-2 M[f, Tf] + M[f] M[f, Tf]))`. -/
def opOmmJntLiteralFormula {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) : ℝ :=
  (Matrix.of fun i j ↦
    jointNestingMask α i j *
      ((-2 : ℝ) • secondMoment f (T ∘ f) +
        secondMoment f f * secondMoment f (T ∘ f)) i j).trace

/-- Definitional unfolding for `opOmmJntLiteralFormula`. -/
theorem opOmmJntLiteralFormula_def {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntLiteralFormula T α f =
      (Matrix.of fun i j ↦
        jointNestingMask α i j *
          ((-2 : ℝ) • secondMoment f (T ∘ f) +
            secondMoment f f * secondMoment f (T ∘ f)) i j).trace :=
  (rfl)

/-- Corrected matrix-mask representation of the jointly nested operator OMM-1 objective:
`-2 \mathrm{tr}(P \odot M[f, Tf]) + \mathrm{tr}((P \odot M[f]) M[f, Tf])`. -/
def opOmmJntMaskObj {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) : ℝ :=
  -2 * (Matrix.of fun i j ↦ jointNestingMask α i j * secondMoment f (T ∘ f) i j).trace +
    ((Matrix.of fun i j ↦ jointNestingMask α i j * secondMoment f f i j) *
      secondMoment f (T ∘ f)).trace

/-- Definitional unfolding for `opOmmJntMaskObj`. -/
theorem opOmmJntMaskObj_def {k : ℕ} (T : H →ₗ[ℝ] H) (α : Fin k → ℝ) (f : Fin k → H) :
    opOmmJntMaskObj T α f =
      -2 * (Matrix.of fun i j ↦ jointNestingMask α i j * secondMoment f (T ∘ f) i j).trace +
        ((Matrix.of fun i j ↦ jointNestingMask α i j * secondMoment f f i j) *
          secondMoment f (T ∘ f)).trace :=
  (rfl)

/-- The low-rank approximation (LoRA) objective
`-2 \mathrm{tr}(M[f, Tf]) + \mathrm{tr}(M[f] M[f])`. -/
def opLoraObj {κ : Type*} [Fintype κ] (T : H →ₗ[ℝ] H) (f : κ → H) : ℝ :=
  -2 * (secondMoment f (T ∘ f)).trace + (secondMoment f f * secondMoment f f).trace

/-- Definitional unfolding for `opLoraObj`. -/
theorem opLoraObj_def {κ : Type*} [Fintype κ] (T : H →ₗ[ℝ] H) (f : κ → H) :
    opLoraObj T f =
      -2 * (secondMoment f (T ∘ f)).trace + (secondMoment f f * secondMoment f f).trace :=
  (rfl)

/-- The inverse-operator OMM-1 objective
`-2 \mathrm{tr}(M[Lg, g]) + \mathrm{tr}(M[Lg] M[Lg, g])` for an operator `L`. -/
def opOmmInvObj {κ : Type*} [Fintype κ] (L : H →ₗ[ℝ] H) (g : κ → H) : ℝ :=
  -2 * (secondMoment (L ∘ g) g).trace +
    (secondMoment (L ∘ g) (L ∘ g) * secondMoment (L ∘ g) g).trace

/-- Definitional unfolding for `opOmmInvObj`. -/
theorem opOmmInvObj_def {κ : Type*} [Fintype κ] (L : H →ₗ[ℝ] H) (g : κ → H) :
    opOmmInvObj L g =
      -2 * (secondMoment (L ∘ g) g).trace +
        (secondMoment (L ∘ g) (L ∘ g) * secondMoment (L ∘ g) g).trace :=
  (rfl)

/-- The inverse-operator OMM-1 objective for an (in general unbounded) operator
`L : H →ₗ.[ℝ] H` evaluated on domain vectors `g : κ → L.domain`:
`-2 \mathrm{tr}(M[Lg, g]) + \mathrm{tr}(M[Lg] M[Lg, g])`. -/
def opOmmInvPMapObj {κ : Type*} [Fintype κ] (L : H →ₗ.[ℝ] H) (g : κ → L.domain) : ℝ :=
  -2 * (secondMoment (fun i ↦ L (g i)) (fun i ↦ (g i : H))).trace +
    (secondMoment (fun i ↦ L (g i)) (fun i ↦ L (g i)) *
      secondMoment (fun i ↦ L (g i)) (fun i ↦ (g i : H))).trace

/-- Definitional unfolding for `opOmmInvPMapObj`. -/
theorem opOmmInvPMapObj_def {κ : Type*} [Fintype κ] (L : H →ₗ.[ℝ] H) (g : κ → L.domain) :
    opOmmInvPMapObj L g =
      -2 * (secondMoment (fun i ↦ L (g i)) (fun i ↦ (g i : H))).trace +
        (secondMoment (fun i ↦ L (g i)) (fun i ↦ L (g i)) *
          secondMoment (fun i ↦ L (g i)) (fun i ↦ (g i : H))).trace :=
  (rfl)

/-- For an everywhere-defined linear operator `L : H →ₗ[ℝ] H`, `opOmmInvPMapObj` agrees with
`opOmmInvObj`. -/
theorem opOmmInvPMapObj_toPMap_top {κ : Type*} [Fintype κ] (L : H →ₗ[ℝ] H) (g : κ → H) :
    opOmmInvPMapObj (L.toPMap ⊤) (fun i ↦ ⟨g i, trivial⟩) = opOmmInvObj L g :=
  (rfl)

end OperatorDefs

end Papers.arxiv_2510_21952
