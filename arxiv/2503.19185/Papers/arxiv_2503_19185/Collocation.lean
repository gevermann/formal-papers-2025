module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Elia De Falco, Enrico Schiassi,
   Francesco Calabrò, "Least Squares with Equality constraints Extreme Learning Machines for
   the resolution of PDEs", arXiv:2503.19185, https://arxiv.org/abs/2503.19185. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2503_19185.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# ELM Least-Squares Training, Smoothness, and Collocation Discretization

This module formalizes the Extreme Learning Machine (ELM) training problem and collocation
discretization of linear and nonlinear differential operators:

1. **ELM Least-Squares and Smoothness**: Moore–Penrose pseudoinverse
   optimality (`elmLeastSquares_isMin`), normal-equations and range-projection equivalences
   (`elmLeastSquares_tfae`), unique minimum-norm characterization
   (`elmLeastSquares_existsUnique_minNorm`), and `C^k` / `C^∞` regularity of `Real.tanh`-activated
   basis functions and network realizations (`ElmAnsatz.contDiff_basisFn_tanh`,
   `ElmAnsatz.contDiff_eval_tanh`).
2. **Collocation Discretization**: submodule-restricted linear operators
   (`IsLinearDiffOpOn`) and globally linear operators (`IsLinearDiffOp`), supporting the Dirichlet
   trace `fun u x ↦ u x`, coordinate partial derivatives `Curvilinear.partialDeriv i`, and the
   Euclidean Laplacian `Δ` on `contDiffSubmodule d k` (along with sharpness counterexamples
   `not_isLinearDiffOp_partialDeriv` and `not_isLinearDiffOp_laplacian` on non-differentiable
   functions), matrix-vector collocation identities (`collocInteriorMatrix_mulVec_eq`,
   `collocBoundaryMatrix_mulVec_eq`, `collocInterior_eq_iff`), and the Euclidean norm-squared
   formula for the nonlinear collocation residual (`norm_sq_nonlinearCollocResidual`).

## Main declarations

- `Papers.arxiv_2503_19185.elmLeastSquares_isMin`,
  `Papers.arxiv_2503_19185.elmLeastSquares_tfae`,
  `Papers.arxiv_2503_19185.elmLeastSquares_existsUnique_minNorm`,
  `Papers.arxiv_2503_19185.ElmAnsatz.contDiff_basisFn`,
  `Papers.arxiv_2503_19185.ElmAnsatz.contDiff_basisFn_tanh`,
  `Papers.arxiv_2503_19185.ElmAnsatz.contDiff_eval`,
  `Papers.arxiv_2503_19185.ElmAnsatz.contDiff_eval_tanh`.
- `Papers.arxiv_2503_19185.contDiffSubmodule`,
  `Papers.arxiv_2503_19185.IsLinearDiffOpOn`,
  `Papers.arxiv_2503_19185.IsLinearDiffOp`,
  `Papers.arxiv_2503_19185.isLinearDiffOp_id`,
  `Papers.arxiv_2503_19185.isLinearDiffOp_mul_left`,
  `Papers.arxiv_2503_19185.isLinearDiffOpOn_partialDeriv`,
  `Papers.arxiv_2503_19185.isLinearDiffOpOn_laplacian`,
  `Papers.arxiv_2503_19185.not_isLinearDiffOp_partialDeriv`,
  `Papers.arxiv_2503_19185.not_isLinearDiffOp_laplacian`,
  `Papers.arxiv_2503_19185.collocInteriorMatrix_mulVec_eq`,
  `Papers.arxiv_2503_19185.collocInteriorMatrix_mulVec_eq_tanh`,
  `Papers.arxiv_2503_19185.collocBoundaryMatrix_mulVec_eq`,
  `Papers.arxiv_2503_19185.collocInterior_eq_iff`,
  `Papers.arxiv_2503_19185.norm_sq_nonlinearCollocResidual`,
  `Papers.arxiv_2503_19185.nonlinearCollocResidual_eq_sub`.

## Source correspondence

- `teoria_condizioni_al_bordo.tex` (`\label{Sect:ELMs}`, `\eqref{eq:Hij}`–`\eqref{MP_solution}`):
  `elmLeastSquares_isMin`, `elmLeastSquares_tfae`, `elmLeastSquares_existsUnique_minNorm`,
  `ElmAnsatz.contDiff_basisFn_tanh`, `ElmAnsatz.contDiff_eval_tanh`.
- `teoria_condizioni_al_bordo.tex` (`\label{Sect:coll}`,
  `\eqref{eq:Pb1_collocation}`–`\eqref{eq:Pb1_discrete}`): `IsLinearDiffOpOn`,
  `IsLinearDiffOp`, `collocInteriorMatrix_mulVec_eq`, `collocBoundaryMatrix_mulVec_eq`,
  `collocInterior_eq_iff`, `norm_sq_nonlinearCollocResidual`.

## Formalization Notes

None.
-/

@[expose] public section

open Laplacian PaperLib
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Papers.arxiv_2503_19185

/-! ### 1. ELM Least-Squares Optimization and Smoothness -/

section ElmLeastSquares

variable {d N L : ℕ}

/-- The Moore–Penrose pseudoinverse weight vector `β* = H⁺ y` minimizes `‖H β - y‖₂` over all
output weight vectors `β ∈ ℝ^L`. -/
theorem elmLeastSquares_isMin (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    (elmHiddenMatrix elm pts).IsLeastSquaresSol y
      ((elmHiddenMatrix elm pts).pinv.toEuclideanLin y) :=
  Matrix.isLeastSquaresSol_pinv (elmHiddenMatrix elm pts) y

/-- Three-way equivalence (`List.TFAE`) for ELM least-squares weights: minimizing `‖H β - y‖₂`,
satisfying the normal equations `(Hᵀ H) β = Hᵀ y`, and matching the orthogonal projection
`H β = H H⁺ y`. -/
theorem elmLeastSquares_tfae (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin N))
    (beta : EuclideanSpace ℝ (Fin L)) :
    List.TFAE [(elmHiddenMatrix elm pts).IsLeastSquaresSol y beta,
      ((elmHiddenMatrix elm pts)ᵀ * elmHiddenMatrix elm pts).toEuclideanLin beta =
        (elmHiddenMatrix elm pts)ᵀ.toEuclideanLin y,
      (elmHiddenMatrix elm pts).toEuclideanLin beta =
        (elmHiddenMatrix elm pts * (elmHiddenMatrix elm pts).pinv).toEuclideanLin y] := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isLeastSquaresSol_tfae (elmHiddenMatrix elm pts) y beta

/-- Among all Euclidean least-squares minimizers of `‖H β - y‖₂`, `β* = H⁺ y` is the unique
minimizer of minimal Euclidean norm `‖β‖₂`. -/
theorem elmLeastSquares_existsUnique_minNorm (elm : ElmAnsatz d L)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin N)) :
    ∃! beta : EuclideanSpace ℝ (Fin L),
      (elmHiddenMatrix elm pts).IsLeastSquaresSol y beta ∧
        ∀ beta' : EuclideanSpace ℝ (Fin L),
          (elmHiddenMatrix elm pts).IsLeastSquaresSol y beta' → ‖beta‖ ≤ ‖beta'‖ :=
  Matrix.existsUnique_isLeastSquaresSol_norm_eq (elmHiddenMatrix elm pts) y

end ElmLeastSquares

namespace ElmAnsatz

variable {d L : ℕ}

/-- If `elm.activation` is `ContDiff ℝ k`, then every hidden-layer basis function `elm.basisFn j`
is `ContDiff ℝ k` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_basisFn (elm : ElmAnsatz d L) {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k elm.activation) (j : Fin L) :
    ContDiff ℝ k (elm.basisFn j) := by
  rw [elm.basisFn_def j]
  exact hact.comp ((innerSL ℝ (elm.inputWeight j)).contDiff.add contDiff_const)

/-- Whenever `elm.activation = Real.tanh`, every hidden-layer basis function `elm.basisFn j` is
`ContDiff ℝ k` for every regularity order `k : WithTop ℕ∞` (including `⊤`). -/
theorem contDiff_basisFn_tanh (elm : ElmAnsatz d L)
    (hact : elm.activation = Real.tanh) {k : WithTop ℕ∞} (j : Fin L) :
    ContDiff ℝ k (elm.basisFn j) :=
  elm.contDiff_basisFn (hact ▸ NeuralNetwork.contDiff_tanh) j

/-- If `elm.activation` is `ContDiff ℝ k`, then the ELM realization `elm.eval beta` is
`ContDiff ℝ k` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_eval (elm : ElmAnsatz d L) {k : WithTop ℕ∞}
    (hact : ContDiff ℝ k elm.activation) (beta : EuclideanSpace ℝ (Fin L)) :
    ContDiff ℝ k (elm.eval beta) := by
  rw [← elm.realizeEuclidScalar_toANN beta]
  exact (elm.toANN beta).contDiff_realizeEuclidScalar hact rfl rfl

/-- Whenever `elm.activation = Real.tanh`, the ELM realization `elm.eval beta` is `ContDiff ℝ k`
for every regularity order `k : WithTop ℕ∞` (including `⊤`). -/
theorem contDiff_eval_tanh (elm : ElmAnsatz d L)
    (hact : elm.activation = Real.tanh) {k : WithTop ℕ∞} (beta : EuclideanSpace ℝ (Fin L)) :
    ContDiff ℝ k (elm.eval beta) := by
  rw [← elm.realizeEuclidScalar_toANN beta, hact]
  exact (elm.toANN beta).contDiff_realizeEuclidScalar_tanh rfl rfl

end ElmAnsatz

/-! ### 2. Linear Differential Operators and Collocation Discretization -/

section LinearDiffOp

/-- Submodule of `ContDiff ℝ k` scalar functions on `EuclideanSpace ℝ (Fin d)`. -/
def contDiffSubmodule (d : ℕ) (k : WithTop ℕ∞) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | ContDiff ℝ k u}
  zero_mem' := contDiff_const
  add_mem' hu hv := hu.add hv
  smul_mem' _ _ hu := contDiff_const.mul hu

/-- Membership characterization for `contDiffSubmodule`. -/
@[simp, grind =]
theorem mem_contDiffSubmodule_iff {d : ℕ} {k : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} :
    u ∈ contDiffSubmodule d k ↔ ContDiff ℝ k u :=
  Iff.rfl

/-- Pointwise `ℝ`-linearity of an operator `L` on a submodule `S` of scalar functions
`EuclideanSpace ℝ (Fin d) → ℝ` (such as `⊤` for trace/multiplication operators or
`contDiffSubmodule d k` for differential operators). -/
def IsLinearDiffOpOn {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, ∀ x, L (u + v) x = L u x + L v x) ∧
    (∀ (c : ℝ), ∀ u ∈ S, ∀ x, L (c • u) x = c * L u x)

/-- Definitional unfolding of `IsLinearDiffOpOn`. -/
theorem isLinearDiffOpOn_def {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearDiffOpOn S L ↔
      (∀ u ∈ S, ∀ v ∈ S, ∀ x, L (u + v) x = L u x + L v x) ∧
        (∀ (c : ℝ), ∀ u ∈ S, ∀ x, L (c • u) x = c * L u x) :=
  Iff.rfl

/-- Simplification characterization of `IsLinearDiffOpOn`. -/
@[simp, grind =]
theorem isLinearDiffOpOn_iff {d : ℕ} (S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearDiffOpOn S L ↔
      (∀ u ∈ S, ∀ v ∈ S, ∀ x, L (u + v) x = L u x + L v x) ∧
        (∀ (c : ℝ), ∀ u ∈ S, ∀ x, L (c • u) x = c * L u x) :=
  Iff.rfl

/-- Global pointwise `ℝ`-linearity of an operator `L` acting on all scalar functions
`EuclideanSpace ℝ (Fin d) → ℝ`. -/
def IsLinearDiffOp {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ u v x, L (u + v) x = L u x + L v x) ∧ (∀ (c : ℝ) u x, L (c • u) x = c * L u x)

/-- Definitional unfolding of `IsLinearDiffOp`. -/
theorem isLinearDiffOp_def {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearDiffOp L ↔
      (∀ u v x, L (u + v) x = L u x + L v x) ∧ (∀ (c : ℝ) u x, L (c • u) x = c * L u x) :=
  Iff.rfl

/-- Simplification characterization of `IsLinearDiffOp`. -/
@[simp, grind =]
theorem isLinearDiffOp_iff {d : ℕ}
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearDiffOp L ↔
      (∀ u v x, L (u + v) x = L u x + L v x) ∧ (∀ (c : ℝ) u x, L (c • u) x = c * L u x) :=
  Iff.rfl

/-- A globally linear operator `IsLinearDiffOp L` satisfies `IsLinearDiffOpOn S L` for every
submodule `S`. -/
theorem IsLinearDiffOp.on {d : ℕ}
    {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsLinearDiffOp L) (S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)) :
    IsLinearDiffOpOn S L :=
  ⟨fun u _ v _ x ↦ hL.1 u v x, fun c u _ x ↦ hL.2 c u x⟩

namespace IsLinearDiffOpOn

variable {d : ℕ} {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
  {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Restrict an `S`-linear operator to a smaller submodule `T ≤ S`. -/
theorem mono {T : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)} (hTS : T ≤ S)
    (hL : IsLinearDiffOpOn S L) : IsLinearDiffOpOn T L :=
  ⟨fun u hu v hv x ↦ hL.1 u (hTS hu) v (hTS hv) x, fun c u hu x ↦ hL.2 c u (hTS hu) x⟩

/-- Additivity of an `S`-linear operator. -/
theorem map_add (hL : IsLinearDiffOpOn S L) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (x : EuclideanSpace ℝ (Fin d)) :
    L (u + v) x = L u x + L v x :=
  hL.1 u hu v hv x

/-- Scalar homogeneity of an `S`-linear operator. -/
theorem map_smul (hL : IsLinearDiffOpOn S L) (c : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ S) (x : EuclideanSpace ℝ (Fin d)) :
    L (c • u) x = c * L u x :=
  hL.2 c u hu x

/-- Zero preservation of an `S`-linear operator. -/
theorem map_zero (hL : IsLinearDiffOpOn S L) (x : EuclideanSpace ℝ (Fin d)) : L 0 x = 0 := by
  have h : (0 : EuclideanSpace ℝ (Fin d) → ℝ) = (0 : ℝ) • 0 := by simp
  rw [h, hL.map_smul 0 S.zero_mem x, zero_mul]

/-- Subtraction preservation of an `S`-linear operator. -/
theorem map_sub (hL : IsLinearDiffOpOn S L) {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : u ∈ S) (hv : v ∈ S) (x : EuclideanSpace ℝ (Fin d)) :
    L (u - v) x = L u x - L v x := by
  have hneg : L (-v) x = -L v x := by
    have h : -v = (-1 : ℝ) • v := by simp
    rw [h, hL.map_smul (-1) hv x, neg_one_mul]
  rw [sub_eq_add_neg, hL.map_add hu (S.neg_mem hv) x, hneg, ← sub_eq_add_neg]

/-- Finite linear combination preservation of an `S`-linear operator. -/
theorem map_sum_smul {ι : Type*} (hL : IsLinearDiffOpOn S L) (s : Finset ι)
    (c : ι → ℝ) {f : ι → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ j ∈ s, f j ∈ S) (x : EuclideanSpace ℝ (Fin d)) :
    L (fun y ↦ ∑ j ∈ s, c j * f j y) x = ∑ j ∈ s, c j * L (f j) x := by
  classical
  have hfun : ∀ t : Finset ι, (fun y ↦ ∑ j ∈ t, c j * f j y) = ∑ j ∈ t, c j • f j :=
    fun t ↦ by ext y; simp
  rw [hfun s]
  induction s using Finset.induction_on with
  | empty => simp [hL.map_zero x]
  | @insert a s ha ih =>
    have ha_mem : f a ∈ S := hf a (Finset.mem_insert_self a s)
    have hs_mem : ∀ j ∈ s, f j ∈ S := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_mem : (∑ j ∈ s, c j • f j) ∈ S :=
      S.sum_mem fun j hj ↦ S.smul_mem (c j) (hs_mem j hj)
    rw [Finset.sum_insert ha, hL.map_add (S.smul_mem (c a) ha_mem) hsum_mem x,
      hL.map_smul (c a) ha_mem x, ih hs_mem, Finset.sum_insert ha]

/-- Pointwise sum of two `S`-linear operators is `S`-linear. -/
theorem add {L₁ L₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsLinearDiffOpOn S L₁) (h₂ : IsLinearDiffOpOn S L₂) :
    IsLinearDiffOpOn S (fun u x ↦ L₁ u x + L₂ u x) :=
  ⟨fun u hu v hv x ↦ by dsimp only; rw [h₁.map_add hu hv, h₂.map_add hu hv]; ring,
   fun c u hu x ↦ by dsimp only; rw [h₁.map_smul c hu, h₂.map_smul c hu]; ring⟩

/-- Scalar multiple of an `S`-linear operator is `S`-linear. -/
theorem smul (a : ℝ) {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsLinearDiffOpOn S L) :
    IsLinearDiffOpOn S (fun u x ↦ a * L u x) :=
  ⟨fun u hu v hv x ↦ by dsimp only; rw [hL.map_add hu hv, mul_add],
   fun c u hu x ↦ by dsimp only; rw [hL.map_smul c hu]; ring⟩

/-- Pointwise difference of two `S`-linear operators is `S`-linear. -/
theorem sub {L₁ L₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsLinearDiffOpOn S L₁) (h₂ : IsLinearDiffOpOn S L₂) :
    IsLinearDiffOpOn S (fun u x ↦ L₁ u x - L₂ u x) :=
  ⟨fun u hu v hv x ↦ by dsimp only; rw [h₁.map_add hu hv, h₂.map_add hu hv]; ring,
   fun c u hu x ↦ by dsimp only; rw [h₁.map_smul c hu, h₂.map_smul c hu]; ring⟩

end IsLinearDiffOpOn

namespace IsLinearDiffOp

variable {d : ℕ} {L : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Additivity of a globally linear operator. -/
theorem map_add (hL : IsLinearDiffOp L) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : L (u + v) x = L u x + L v x :=
  hL.1 u v x

/-- Scalar homogeneity of a globally linear operator. -/
theorem map_smul (hL : IsLinearDiffOp L) (c : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : L (c • u) x = c * L u x :=
  hL.2 c u x

/-- Zero preservation of a globally linear operator. -/
theorem map_zero (hL : IsLinearDiffOp L) (x : EuclideanSpace ℝ (Fin d)) : L 0 x = 0 :=
  (hL.on ⊤).map_zero x

/-- Subtraction preservation of a globally linear operator. -/
theorem map_sub (hL : IsLinearDiffOp L) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : L (u - v) x = L u x - L v x :=
  (hL.on ⊤).map_sub trivial trivial x

/-- Finite linear combination preservation of a globally linear operator. -/
theorem map_sum_smul {ι : Type*} (hL : IsLinearDiffOp L) (s : Finset ι)
    (c : ι → ℝ) (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    L (fun y ↦ ∑ j ∈ s, c j * f j y) x = ∑ j ∈ s, c j * L (f j) x :=
  (hL.on ⊤).map_sum_smul s c (fun _ _ ↦ trivial) x

/-- Pointwise sum of two globally linear operators is globally linear. -/
theorem add {L₁ L₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsLinearDiffOp L₁) (h₂ : IsLinearDiffOp L₂) :
    IsLinearDiffOp (fun u x ↦ L₁ u x + L₂ u x) :=
  ⟨fun u v x ↦ by dsimp only; rw [h₁.map_add, h₂.map_add]; ring,
   fun c u x ↦ by dsimp only; rw [h₁.map_smul, h₂.map_smul]; ring⟩

/-- Scalar multiple of a globally linear operator is globally linear. -/
theorem smul (a : ℝ) (hL : IsLinearDiffOp L) : IsLinearDiffOp (fun u x ↦ a * L u x) :=
  ⟨fun u v x ↦ by dsimp only; rw [hL.map_add, mul_add],
   fun c u x ↦ by dsimp only; rw [hL.map_smul]; ring⟩

/-- Pointwise difference of two globally linear operators is globally linear. -/
theorem sub {L₁ L₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsLinearDiffOp L₁) (h₂ : IsLinearDiffOp L₂) :
    IsLinearDiffOp (fun u x ↦ L₁ u x - L₂ u x) :=
  ⟨fun u v x ↦ by dsimp only; rw [h₁.map_add, h₂.map_add]; ring,
   fun c u x ↦ by dsimp only; rw [h₁.map_smul, h₂.map_smul]; ring⟩

/-- Composition of two globally linear operators is globally linear. -/
theorem comp {L₁ L₂ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (h₁ : IsLinearDiffOp L₁) (h₂ : IsLinearDiffOp L₂) :
    IsLinearDiffOp (fun u ↦ L₁ (L₂ u)) :=
  ⟨fun u v x ↦ by
    dsimp only
    rw [show L₂ (u + v) = L₂ u + L₂ v from funext (h₂.map_add u v), h₁.map_add],
   fun c u x ↦ by
    dsimp only
    rw [show L₂ (c • u) = c • L₂ u from funext (h₂.map_smul c u), h₁.map_smul]⟩

end IsLinearDiffOp

/-- The Dirichlet trace (identity) operator `u ↦ u` is `IsLinearDiffOp`. -/
theorem isLinearDiffOp_id {d : ℕ} :
    IsLinearDiffOp (fun (u : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ u x) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Pointwise multiplication by a coefficient function `a` is `IsLinearDiffOp`. -/
theorem isLinearDiffOp_mul_left {d : ℕ} (a : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearDiffOp (fun (u : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ a x * u x) :=
  ⟨fun u v x ↦ mul_add (a x) (u x) (v x), fun c u x ↦ mul_left_comm (a x) c (u x)⟩

/-- Coordinate partial differentiation `Curvilinear.partialDeriv i` is `IsLinearDiffOpOn`
on `contDiffSubmodule d k` whenever `1 ≤ k`. -/
theorem isLinearDiffOpOn_partialDeriv {d : ℕ} (i : Fin d) {k : WithTop ℕ∞} (hk : 1 ≤ k) :
    IsLinearDiffOpOn (contDiffSubmodule d k) (Curvilinear.partialDeriv i) := by
  refine ⟨fun u hu v hv x ↦ ?_, fun c u _ x ↦ Curvilinear.partialDeriv_smul i c u x⟩
  exact Curvilinear.partialDeriv_add
    (((mem_contDiffSubmodule_iff.mp hu).of_le hk).differentiable one_ne_zero x)
    (((mem_contDiffSubmodule_iff.mp hv).of_le hk).differentiable one_ne_zero x) i

/-- The Euclidean Laplacian `Δ` is `IsLinearDiffOpOn` on `contDiffSubmodule d k` whenever
`2 ≤ k`. -/
theorem isLinearDiffOpOn_laplacian {d : ℕ} {k : WithTop ℕ∞} (hk : 2 ≤ k) :
    IsLinearDiffOpOn (contDiffSubmodule d k)
      (fun (u : EuclideanSpace ℝ (Fin d) → ℝ) x ↦ Δ u x) := by
  refine ⟨fun u hu v hv x ↦ ?_, fun c u hu x ↦ ?_⟩
  · exact (((mem_contDiffSubmodule_iff.mp hu).of_le hk).contDiffAt).laplacian_add
      (((mem_contDiffSubmodule_iff.mp hv).of_le hk).contDiffAt)
  · exact InnerProductSpace.laplacian_smul c
      (((mem_contDiffSubmodule_iff.mp hu).of_le hk).contDiffAt)

private noncomputable def coordProj (d : ℕ) (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private lemma not_differentiableAt_abs_proj_zero :
    ¬ DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) 0 := by
  intro hu
  let line : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hline : DifferentiableAt ℝ line (0 : ℝ) :=
    (differentiableAt_id : DifferentiableAt ℝ id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h0 : line 0 = 0 := zero_smul ℝ _
  have hcomp : DifferentiableAt ℝ
      ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) ∘ line) (0 : ℝ) :=
    DifferentiableAt.comp (0 : ℝ) (h0 ▸ hu) hline
  have hfun : ((fun x : EuclideanSpace ℝ (Fin 1) ↦ |x 0|) ∘ line) = abs := by
    ext t; simp [line]
  rw [hfun] at hcomp
  exact not_differentiableAt_abs_zero hcomp

private lemma not_differentiableAt_fderiv_of_pos_branch
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hg0 : ¬ DifferentiableAt ℝ g 0)
    (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (slope : ℝ → ℝ)
    (hslope : ∀ δ : ℝ, 0 < δ → 1 ≤ slope δ)
    (hagree : ∀ y : EuclideanSpace ℝ (Fin 1), 0 < y 0 → g y = φ y)
    (hderiv : ∀ δ : ℝ, 0 < δ →
      HasFDerivAt φ (slope δ • coordProj 1 0)
        ((δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) :
    ¬ DifferentiableAt ℝ (fderiv ℝ g) 0 := by
  intro hfd
  have hcont : ContinuousAt
      (fun x ↦ fderiv ℝ g x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) 0 :=
    hfd.continuousAt.clm_apply continuousAt_const
  have h0_val : fderiv ℝ g 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 0 := by
    rw [fderiv_zero_of_not_differentiableAt hg0, zero_apply]
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let x : EuclideanSpace ℝ (Fin 1) := (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hx0 : 0 < x 0 := by simp [x, hδ]
  have hx_dist : dist x 0 < δ := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    simp; linarith
  have hev : g =ᶠ[𝓝 x] φ := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0} :=
      isOpen_lt continuous_const (coordProj 1 0).continuous
    filter_upwards [hopen.mem_nhds hx0] with y hy using hagree y hy
  have hfd_x : fderiv ℝ g x (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = slope δ := by
    rw [hev.fderiv_eq, (hderiv δ hδ).fderiv]
    simp [coordProj]
  have hs1 : 1 ≤ slope δ := hslope δ hδ
  have hlt := hball hx_dist
  rw [hfd_x, h0_val, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hlt
  linarith

/-- Sharpness witness: on `EuclideanSpace ℝ (Fin 1)`, `Curvilinear.partialDeriv 0` is not
globally additive on non-differentiable functions (`u(x) = |x₀|`, `v(x) = x₀`), because Mathlib's
totalized `fderiv` vanishes at points of non-differentiability. -/
theorem not_isLinearDiffOp_partialDeriv :
    ¬ IsLinearDiffOp (Curvilinear.partialDeriv (0 : Fin 1)) := by
  rintro ⟨hadd, _⟩
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
  have hv_diff : DifferentiableAt ℝ v 0 := (coordProj 1 0).differentiableAt
  have hu_ndiff : ¬ DifferentiableAt ℝ u 0 := not_differentiableAt_abs_proj_zero
  have huv_ndiff : ¬ DifferentiableAt ℝ (u + v) 0 := by
    intro huv; exact hu_ndiff ((add_sub_cancel_right u v) ▸ huv.sub hv_diff)
  have h0 := hadd u v 0
  simp only [Curvilinear.partialDeriv_eq_fderiv, fderiv_zero_of_not_differentiableAt hu_ndiff,
    fderiv_zero_of_not_differentiableAt huv_ndiff, zero_apply, zero_add] at h0
  have hv1 : fderiv ℝ v 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    change fderiv ℝ (coordProj 1 0) 0 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1
    rw [ContinuousLinearMap.fderiv]; simp [coordProj]
  linarith

/-- Sharpness witness: on `EuclideanSpace ℝ (Fin 1)`, the Laplacian `Δ` is not globally additive on
non-smooth functions (`u(x) = |x₀|`, `v(x) = ‖x‖²`), justifying `IsLinearDiffOpOn` on
`contDiffSubmodule 1 2`. -/
theorem not_isLinearDiffOp_laplacian :
    ¬ IsLinearDiffOp (fun (u : EuclideanSpace ℝ (Fin 1) → ℝ) x ↦ Δ u x) := by
  rintro ⟨hadd, _⟩
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ |x 0|
  let v : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  have hv_eq : v = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 := by
    ext x; dsimp only [v]; rw [EuclideanSpace.real_norm_sq_eq]; simp
  have hv_diff : DifferentiableAt ℝ v 0 := by
    rw [hv_eq]; exact ((coordProj 1 0).contDiff.pow 2).differentiable two_ne_zero 0
  have hu_ndiff : ¬ DifferentiableAt ℝ u 0 := not_differentiableAt_abs_proj_zero
  have huv_ndiff : ¬ DifferentiableAt ℝ (u + v) 0 := by
    intro huv; exact hu_ndiff ((add_sub_cancel_right u v) ▸ huv.sub hv_diff)
  have hfd_u_ndiff : ¬ DifferentiableAt ℝ (fderiv ℝ u) 0 :=
    not_differentiableAt_fderiv_of_pos_branch hu_ndiff
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) (fun _ ↦ 1) (fun _ _ ↦ le_rfl)
      (fun y hy ↦ by simp only [u, abs_of_pos hy])
      (fun δ _ ↦ by
        refine (coordProj 1 0).hasFDerivAt.congr_fderiv
          (ContinuousLinearMap.ext fun z ↦ ?_)
        simp [coordProj])
  have hfd_uv_ndiff : ¬ DifferentiableAt ℝ (fderiv ℝ (u + v)) 0 :=
    not_differentiableAt_fderiv_of_pos_branch huv_ndiff
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 + (y 0) ^ 2) (fun δ ↦ 1 + δ)
      (fun δ hδ ↦ by linarith)
      (fun y hy ↦ by simp only [u, hv_eq, abs_of_pos hy, Pi.add_apply])
      (fun δ _ ↦ by
        have hp := (coordProj 1 0).hasFDerivAt
          (x := (δ / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        refine (hp.add (hp.pow 2)).congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
        simp [coordProj]; ring)
  have hΔ_eq_zero : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ,
      ¬ DifferentiableAt ℝ (fderiv ℝ g) 0 → Δ g 0 = 0 := fun g hg ↦ by
    change tensorIteratedFDerivTwo ℝ g 0 (InnerProductSpace.canonicalCovariantTensor _) = 0
    have hbil : bilinearIteratedFDerivTwo ℝ g 0 = 0 := by
      ext a b; simp [bilinearIteratedFDerivTwo, fderiv_zero_of_not_differentiableAt hg]
    have hzero : tensorIteratedFDerivTwo ℝ g 0 = 0 := by
      ext t; simp [tensorIteratedFDerivTwo, hbil]
    rw [hzero]; simp
  have hΔv : Δ v 0 = 2 := by
    have hsq := TauCeti.laplacian_norm_sq (0 : EuclideanSpace ℝ (Fin 1))
    rw [finrank_euclideanSpace_fin] at hsq
    simp [v]
  have h0 := hadd u v 0
  change Δ (u + v) 0 = Δ u 0 + Δ v 0 at h0
  rw [hΔ_eq_zero (u + v) hfd_uv_ndiff, hΔ_eq_zero u hfd_u_ndiff, hΔv] at h0
  norm_num at h0

end LinearDiffOp

section Collocation

variable {d N_I N_B L : ℕ}

/-- Matrix-vector representation of an `S`-linear operator `diffOp` applied to an ELM realization
at interior collocation points. -/
theorem collocInteriorMatrix_mulVec_eq_on {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOpOn S diffOp) (elm : ElmAnsatz d L)
    (hbasis : ∀ j : Fin L, elm.basisFn j ∈ S)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    diffOp (elm.eval beta) (ptsI i) =
      (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta i := by
  have heval : elm.eval beta = fun x ↦ ∑ j : Fin L, beta j * elm.basisFn j x :=
    funext (elm.eval_apply beta)
  rw [heval, hdiff.map_sum_smul Finset.univ beta (fun j _ ↦ hbasis j)]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, collocInteriorMatrix_apply, mul_comm]

/-- Matrix-vector representation of a pointwise linear operator `diffOp` applied to an ELM
realization at interior collocation points:
`diffOp (elm.eval beta) (ptsI i) = (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta i`.
-/
theorem collocInteriorMatrix_mulVec_eq
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    diffOp (elm.eval beta) (ptsI i) =
      (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta i :=
  collocInteriorMatrix_mulVec_eq_on (hdiff.on ⊤) elm (fun _ ↦ trivial) ptsI beta i

/-- Smooth-domain matrix-vector representation of `diffOp` on a `Real.tanh`-activated ELM
realization at interior collocation points (applicable directly to `Δ` and
`Curvilinear.partialDeriv i`). -/
theorem collocInteriorMatrix_mulVec_eq_tanh {k : WithTop ℕ∞}
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOpOn (contDiffSubmodule d k) diffOp) (elm : ElmAnsatz d L)
    (hact : elm.activation = Real.tanh)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    diffOp (elm.eval beta) (ptsI i) =
      (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta i :=
  collocInteriorMatrix_mulVec_eq_on hdiff elm
    (fun j ↦ mem_contDiffSubmodule_iff.mpr (elm.contDiff_basisFn_tanh hact j)) ptsI beta i

/-- Matrix-vector representation of an `S`-linear boundary operator `bcOp` applied to an ELM
realization at boundary collocation points. -/
theorem collocBoundaryMatrix_mulVec_eq_on {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : IsLinearDiffOpOn S bcOp) (elm : ElmAnsatz d L)
    (hbasis : ∀ j : Fin L, elm.basisFn j ∈ S)
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (k : Fin N_B) :
    bcOp (elm.eval beta) (ptsB k) =
      (collocBoundaryMatrix bcOp elm ptsB).toEuclideanLin beta k := by
  have heval : elm.eval beta = fun x ↦ ∑ j : Fin L, beta j * elm.basisFn j x :=
    funext (elm.eval_apply beta)
  rw [heval, hbc.map_sum_smul Finset.univ beta (fun j _ ↦ hbasis j)]
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, collocBoundaryMatrix_apply, mul_comm]

/-- Matrix-vector representation of a pointwise linear boundary operator `bcOp` applied to an ELM
realization at boundary collocation points:
`bcOp (elm.eval beta) (ptsB k) = (collocBoundaryMatrix bcOp elm ptsB).toEuclideanLin beta k`. -/
theorem collocBoundaryMatrix_mulVec_eq
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : IsLinearDiffOp bcOp) (elm : ElmAnsatz d L)
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (k : Fin N_B) :
    bcOp (elm.eval beta) (ptsB k) =
      (collocBoundaryMatrix bcOp elm ptsB).toEuclideanLin beta k :=
  collocBoundaryMatrix_mulVec_eq_on (hbc.on ⊤) elm (fun _ ↦ trivial) ptsB beta k

/-- Pointwise collocation exactness `∀ i, diffOp (elm.eval beta) (ptsI i) = fVec i` holds if and
only if `(collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta = fVec`. -/
theorem collocInterior_eq_iff
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (fVec : EuclideanSpace ℝ (Fin N_I))
    (beta : EuclideanSpace ℝ (Fin L)) :
    (∀ i : Fin N_I, diffOp (elm.eval beta) (ptsI i) = fVec i) ↔
      (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta = fVec := by
  rw [PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [collocInteriorMatrix_mulVec_eq hdiff elm ptsI beta i]

/-- Squared Euclidean norm of the nonlinear collocation residual vector:
`‖nonlinearCollocResidual diffOp f elm ptsI beta‖² =
  ∑ i, (diffOp (elm.eval beta) (ptsI i) - f (ptsI i))²`. -/
theorem norm_sq_nonlinearCollocResidual
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) :
    ‖nonlinearCollocResidual diffOp f elm ptsI beta‖ ^ 2 =
      ∑ i : Fin N_I, (diffOp (elm.eval beta) (ptsI i) - f (ptsI i)) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [nonlinearCollocResidual_apply]

/-- For a linear differential operator `diffOp`, `nonlinearCollocResidual diffOp f elm ptsI beta`
equals `(collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta - toLp 2 (f ∘ ptsI)`. -/
theorem nonlinearCollocResidual_eq_sub
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (f : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) :
    nonlinearCollocResidual diffOp f elm ptsI beta =
      (collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta -
        WithLp.toLp 2 (fun i ↦ f (ptsI i)) := by
  ext i
  simp [nonlinearCollocResidual_apply, collocInteriorMatrix_mulVec_eq hdiff elm ptsI beta i]

end Collocation

end Papers.arxiv_2503_19185
