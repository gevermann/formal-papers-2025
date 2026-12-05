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

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2503_19185.Collocation
public import Papers.arxiv_2503_19185.Defs
public import Papers.arxiv_2503_19185.LseElm

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Soft Boundary Imposition via PIELM and Asymptotic Weighting Limit

This module formalizes soft boundary-condition enforcement via Physics-Informed Extreme Learning
Machines (PIELM) and its asymptotic convergence as the boundary penalty weight `λ → ∞` to the
equality-constrained LSE-ELM solution:

1. **PIELM penalized loss and PINN bridge (`\label{Sect:boundary}`, Eq. (16))**: defines
   `pielmLoss lam A C f g beta = (1 / 2) ‖A β - f‖² + (λ / 2) ‖C β - g‖²`, the nonlinear
   penalized loss `pielmNonlinearLoss`, nonnegativity (`pielmLoss_nonneg`), and exact scaling
   bridges to `NeuralNetwork.pinnLoss` (`pielmLoss_eq_scaled_pinnLoss_on`,
   `pielmLoss_eq_scaled_pinnLoss`).
2. **Stacked least-squares and normal equations**: equates `pielmLoss`
   to the stacked system `[A; √λ C] β ≈ [f; √λ g]` (`pielmLoss_eq_fromRows`), derives the normal
   equations `(Aᵀ A + λ Cᵀ C) β = Aᵀ f + λ Cᵀ g` (`isMinOn_pielmLoss_iff_normal_eq`), and
   characterizes the unique minimum-norm solver `pielmSol`
   (`existsUnique_isMinOn_pielmLoss_norm_eq`).
3. **Asymptotic penalty limit (`λ → ∞`, `LSE.tex` line 6)**: proves via matrix square-root
   whitening `S = (Aᵀ A + Cᵀ C)^{1/2}` and Tikhonov regularization convergence that whenever
   `ker A ∩ ker C = {0}` and `C β = g` is consistent, `pielmSol lam A C f g → betaStar`
   (`tendsto_pielmSol_atTop`) and directly converges to `svd.solveConstrained A f g`
   (`tendsto_pielmSol_atTop_solveConstrained`).

## Main declarations

- `Papers.arxiv_2503_19185.pielmLoss`,
  `Papers.arxiv_2503_19185.pielmNonlinearLoss`,
  `Papers.arxiv_2503_19185.pielmLoss_nonneg`,
  `Papers.arxiv_2503_19185.pielmLoss_eq_scaled_pinnLoss_on`,
  `Papers.arxiv_2503_19185.pielmLoss_eq_scaled_pinnLoss`,
  `Papers.arxiv_2503_19185.pielmLoss_eq_fromRows`,
  `Papers.arxiv_2503_19185.isMinOn_pielmLoss_iff_normal_eq`,
  `Papers.arxiv_2503_19185.pielmSol`,
  `Papers.arxiv_2503_19185.isMinOn_pielmLoss_pielmSol`,
  `Papers.arxiv_2503_19185.pielmSol_normal_eq`,
  `Papers.arxiv_2503_19185.existsUnique_isMinOn_pielmLoss_norm_eq`,
  `Papers.arxiv_2503_19185.posDef_transpose_mul_add_iff_ker_inf_eq_bot`,
  `Papers.arxiv_2503_19185.tendsto_pielmSol_atTop`,
  `Papers.arxiv_2503_19185.tendsto_pielmSol_atTop_solveConstrained`.

## Source correspondence

- `teoria_condizioni_al_bordo.tex` (`\label{Sect:boundary}`, PIELM, Eqs. (15)–(17)):
  `pielmLoss`, `pielmNonlinearLoss`, `pielmLoss_eq_scaled_pinnLoss`, `pielmLoss_eq_fromRows`,
  `isMinOn_pielmLoss_iff_normal_eq`, `pielmSol`, `existsUnique_isMinOn_pielmLoss_norm_eq`.
- `LSE.tex` (`\label{Sect:Constrained}`, weighting method `λ → ∞` equivalence):
  `posDef_transpose_mul_add_iff_ker_inf_eq_bot`, `tendsto_pielmSol_atTop`,
  `tendsto_pielmSol_atTop_solveConstrained`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2503_19185

section Pielm

variable {d N_I N_B L : ℕ}

/-- Penalized Physics-Informed Extreme Learning Machine (PIELM) quadratic loss:
`L_PIELM(β) = (1 / 2) ‖A β - f‖₂² + (λ / 2) ‖C β - g‖₂²`. -/
noncomputable def pielmLoss (lam : ℝ)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (1 / 2) * ‖A.toEuclideanLin beta - f‖ ^ 2 + (lam / 2) * ‖C.toEuclideanLin beta - g‖ ^ 2

/-- Definitional unfolding of `pielmLoss`. -/
theorem pielmLoss_def (lam : ℝ)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    pielmLoss lam A C f g beta =
      (1 / 2) * ‖A.toEuclideanLin beta - f‖ ^ 2 + (lam / 2) * ‖C.toEuclideanLin beta - g‖ ^ 2 :=
  rfl

/-- Nonlinear penalized PIELM objective:
`L_PIELM^NL(β) = (1 / 2) ‖R(β)‖₂² + (λ / 2) ‖C β - g‖₂²`. -/
noncomputable def pielmNonlinearLoss (lam : ℝ)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin N_B) (Fin L) ℝ) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) : ℝ :=
  (1 / 2) * ‖nonlinearCollocResidual diffOp f elm ptsI beta‖ ^ 2 +
    (lam / 2) * ‖C.toEuclideanLin beta - g‖ ^ 2

/-- Definitional unfolding of `pielmNonlinearLoss`. -/
theorem pielmNonlinearLoss_def (lam : ℝ)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin N_B) (Fin L) ℝ) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    pielmNonlinearLoss lam diffOp f elm ptsI C g beta =
      (1 / 2) * ‖nonlinearCollocResidual diffOp f elm ptsI beta‖ ^ 2 +
        (lam / 2) * ‖C.toEuclideanLin beta - g‖ ^ 2 :=
  rfl

/-- Nonnegativity of `pielmLoss` whenever `0 ≤ lam`. -/
theorem pielmLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    0 ≤ pielmLoss lam A C f g beta := by
  rw [pielmLoss_def]
  positivity

/-- Nonnegativity of `pielmNonlinearLoss` whenever `0 ≤ lam`. -/
theorem pielmNonlinearLoss_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (elm : ElmAnsatz d L)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (C : Matrix (Fin N_B) (Fin L) ℝ) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    0 ≤ pielmNonlinearLoss lam diffOp f elm ptsI C g beta := by
  rw [pielmNonlinearLoss_def]
  positivity

/-- Bridge between `pielmLoss` and `NeuralNetwork.pinnLoss` on linear submodules `SI` and `SB`
(covering both globally linear trace operators and smooth differential operators on `tanh` ELMs).
-/
theorem pielmLoss_eq_scaled_pinnLoss_on
    {SI SB : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hI : 0 < N_I) (hB : 0 < N_B) (lam : ℝ)
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOpOn SI diffOp) (hbc : IsLinearDiffOpOn SB bcOp)
    (elm : ElmAnsatz d L)
    (hbasisI : ∀ j : Fin L, elm.basisFn j ∈ SI) (hbasisB : ∀ j : Fin L, elm.basisFn j ∈ SB)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) :
    pielmLoss lam (collocInteriorMatrix diffOp elm ptsI)
        (collocBoundaryMatrix bcOp elm ptsB)
        (WithLp.toLp 2 fun i ↦ f (ptsI i)) (WithLp.toLp 2 fun k ↦ g (ptsB k)) beta =
      NeuralNetwork.pinnLoss ((N_I : ℝ) / 2) (lam * (N_B : ℝ) / 2)
        diffOp f bcOp g ptsI ptsB (elm.eval beta) := by
  have hNI_ne : (N_I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hI.ne'
  have hNB_ne : (N_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hnormI : ‖(collocInteriorMatrix diffOp elm ptsI).toEuclideanLin beta -
      WithLp.toLp 2 (fun i ↦ f (ptsI i))‖ ^ 2 =
      ∑ i : Fin N_I, (diffOp (elm.eval beta) (ptsI i) - f (ptsI i)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [collocInteriorMatrix_mulVec_eq_on hdiff elm hbasisI ptsI beta i]
  have hnormB : ‖(collocBoundaryMatrix bcOp elm ptsB).toEuclideanLin beta -
      WithLp.toLp 2 (fun k ↦ g (ptsB k))‖ ^ 2 =
      ∑ k : Fin N_B, (bcOp (elm.eval beta) (ptsB k) - g (ptsB k)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [collocBoundaryMatrix_mulVec_eq_on hbc elm hbasisB ptsB beta k]
  rw [pielmLoss_def, hnormI, hnormB, NeuralNetwork.pinnLoss_def,
    NeuralNetwork.physicsLoss_def, NeuralNetwork.boundaryLoss_def]
  simp only [Fintype.card_fin, NeuralNetwork.physicsResidual_apply,
    Real.norm_eq_abs, sq_abs]
  field_simp

/-- **Bridge between `pielmLoss` and `NeuralNetwork.pinnLoss`**: for pointwise linear operators
`diffOp` and `bcOp` and nonempty interior/boundary collocation sets (`0 < N_I`, `0 < N_B`),
`pielmLoss lam (collocInteriorMatrix diffOp elm ptsI) (collocBoundaryMatrix bcOp elm ptsB)`
equals `NeuralNetwork.pinnLoss ((N_I : ℝ) / 2) (lam * (N_B : ℝ) / 2) diffOp f bcOp g ptsI ptsB`
evaluated at `elm.eval beta`. -/
theorem pielmLoss_eq_scaled_pinnLoss (hI : 0 < N_I) (hB : 0 < N_B) (lam : ℝ)
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (hbc : IsLinearDiffOp bcOp)
    (elm : ElmAnsatz d L) (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (ptsB : Fin N_B → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) :
    pielmLoss lam (collocInteriorMatrix diffOp elm ptsI)
        (collocBoundaryMatrix bcOp elm ptsB)
        (WithLp.toLp 2 fun i ↦ f (ptsI i)) (WithLp.toLp 2 fun k ↦ g (ptsB k)) beta =
      NeuralNetwork.pinnLoss ((N_I : ℝ) / 2) (lam * (N_B : ℝ) / 2)
        diffOp f bcOp g ptsI ptsB (elm.eval beta) :=
  pielmLoss_eq_scaled_pinnLoss_on hI hB lam (hdiff.on ⊤) (hbc.on ⊤) elm
    (fun _ ↦ trivial) (fun _ ↦ trivial) f g ptsI ptsB beta

/-- **Stacked least-squares representation of `pielmLoss`**: for `0 ≤ lam`,
`pielmLoss lam A C f g beta` equals
`(1 / 2) * ‖(Matrix.fromRows A (√lam • C)).toEuclideanLin beta - toLp 2 (Sum.elim f (√lam • g))‖²`.
-/
theorem pielmLoss_eq_fromRows {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    pielmLoss lam A C f g beta =
      (1 / 2) * ‖(Matrix.fromRows A (Real.sqrt lam • C)).toEuclideanLin beta -
        WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))‖ ^ 2 := by
  let M : Matrix (Fin N_I ⊕ Fin N_B) (Fin L) ℝ := Matrix.fromRows A (Real.sqrt lam • C)
  let rhs : EuclideanSpace ℝ (Fin N_I ⊕ Fin N_B) :=
    WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))
  have hM : ‖M.toEuclideanLin beta - rhs‖ ^ 2 =
      ∑ x : Fin N_I ⊕ Fin N_B, (M.toEuclideanLin beta x - rhs x) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hA : ‖A.toEuclideanLin beta - f‖ ^ 2 =
      ∑ i : Fin N_I, (A.toEuclideanLin beta i - f i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hC : ‖C.toEuclideanLin beta - g‖ ^ 2 =
      ∑ k : Fin N_B, (C.toEuclideanLin beta k - g k) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hnorm : ‖M.toEuclideanLin beta - rhs‖ ^ 2 =
      ‖A.toEuclideanLin beta - f‖ ^ 2 + lam * ‖C.toEuclideanLin beta - g‖ ^ 2 := by
    rw [hM, Fintype.sum_sum_type, hA, hC, Finset.mul_sum]
    have h1 : (∑ i : Fin N_I, (M.toEuclideanLin beta (Sum.inl i) - rhs (Sum.inl i)) ^ 2) =
        ∑ i : Fin N_I, (A.toEuclideanLin beta i - f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [M, rhs, Matrix.toLpLin_apply, Matrix.fromRows_mulVec]
    have h2 : (∑ k : Fin N_B, (M.toEuclideanLin beta (Sum.inr k) - rhs (Sum.inr k)) ^ 2) =
        ∑ k : Fin N_B, lam * (C.toEuclideanLin beta k - g k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : ((Real.sqrt lam • C) *ᵥ beta.ofLp) k = Real.sqrt lam * (C *ᵥ beta.ofLp) k := by
        simp [Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
      have hsub : ((Matrix.toEuclideanLin M) beta).ofLp (Sum.inr k) - rhs.ofLp (Sum.inr k) =
          Real.sqrt lam * (((Matrix.toEuclideanLin C) beta).ofLp k - g.ofLp k) := by
        simp only [M, rhs, Matrix.toLpLin_apply, Matrix.fromRows_mulVec,
          Sum.elim_inr, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, hmul]
        ring
      rw [hsub, mul_pow, Real.sq_sqrt hlam]
    rw [h1, h2]
  rw [pielmLoss_def]
  change _ = (1 / 2) * ‖M.toEuclideanLin beta - rhs‖ ^ 2
  rw [hnorm]
  ring

private lemma pielmLoss_le_iff_fromRows {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (b₁ b₂ : EuclideanSpace ℝ (Fin L)) :
    pielmLoss lam A C f g b₁ ≤ pielmLoss lam A C f g b₂ ↔
      ‖(Matrix.fromRows A (Real.sqrt lam • C)).toEuclideanLin b₁ -
        WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))‖ ≤
      ‖(Matrix.fromRows A (Real.sqrt lam • C)).toEuclideanLin b₂ -
        WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))‖ := by
  rw [pielmLoss_eq_fromRows hlam, pielmLoss_eq_fromRows hlam]
  have hmul : ∀ x y : ℝ, (1 / 2 : ℝ) * x ≤ (1 / 2 : ℝ) * y ↔ x ≤ y := fun x y ↦ by
    constructor <;> intro h <;> linarith
  rw [hmul, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

private lemma transpose_fromRows_mul_fromRows
    (B₁ : Matrix (Fin N_I) (Fin L) ℝ) (B₂ : Matrix (Fin N_B) (Fin L) ℝ) :
    (Matrix.fromRows B₁ B₂)ᵀ * Matrix.fromRows B₁ B₂ = B₁ᵀ * B₁ + B₂ᵀ * B₂ := by
  rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]

private lemma transpose_fromRows_toEuclideanLin
    (B₁ : Matrix (Fin N_I) (Fin L) ℝ) (B₂ : Matrix (Fin N_B) (Fin L) ℝ)
    (v₁ : Fin N_I → ℝ) (v₂ : Fin N_B → ℝ) :
    (Matrix.fromRows B₁ B₂)ᵀ.toEuclideanLin (WithLp.toLp 2 (Sum.elim v₁ v₂)) =
      B₁ᵀ.toEuclideanLin (WithLp.toLp 2 v₁) + B₂ᵀ.toEuclideanLin (WithLp.toLp 2 v₂) := by
  ext j
  simp only [Matrix.toLpLin_apply, Matrix.transpose_fromRows, Matrix.fromCols_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, PiLp.add_apply, Pi.add_apply]

/-- **Normal-equations characterization for PIELM**: for `0 ≤ lam`, `beta` minimizes
`pielmLoss lam A C f g` over `ℝ^L` if and only if
`(Aᵀ * A + lam • (Cᵀ * C)).toEuclideanLin beta = Aᵀ.toEuclideanLin f + lam • Cᵀ.toEuclideanLin g`.
-/
theorem isMinOn_pielmLoss_iff_normal_eq {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (beta : EuclideanSpace ℝ (Fin L)) :
    IsMinOn (pielmLoss lam A C f g) Set.univ beta ↔
      (Aᵀ * A + lam • (Cᵀ * C)).toEuclideanLin beta =
        Aᵀ.toEuclideanLin f + lam • Cᵀ.toEuclideanLin g := by
  simp only [isMinOn_univ_iff, pielmLoss_le_iff_fromRows hlam, ← Matrix.isLeastSquaresSol_iff,
    Matrix.isLeastSquaresSol_iff_normal_eq]
  let M : Matrix (Fin N_I ⊕ Fin N_B) (Fin L) ℝ := Matrix.fromRows A (Real.sqrt lam • C)
  let rhs : EuclideanSpace ℝ (Fin N_I ⊕ Fin N_B) :=
    WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))
  have hMM : Mᴴ * M = Aᵀ * A + lam • (Cᵀ * C) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [M]
    rw [transpose_fromRows_mul_fromRows]
    congr 1
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hlam]
  have hMrhs : Mᴴ.toEuclideanLin rhs = Aᵀ.toEuclideanLin f + lam • Cᵀ.toEuclideanLin g := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [M, rhs]
    rw [transpose_fromRows_toEuclideanLin]
    congr 1
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.smul_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
    have hterm : ∀ x : Fin N_B, (Real.sqrt lam * C x j) * (Real.sqrt lam * g.ofLp x) =
        lam * (C x j * g.ofLp x) := fun x ↦ by
      calc (Real.sqrt lam * C x j) * (Real.sqrt lam * g.ofLp x)
          = (Real.sqrt lam * Real.sqrt lam) * (C x j * g.ofLp x) := by ring
        _ = lam * (C x j * g.ofLp x) := by rw [Real.mul_self_sqrt hlam]
    simp_rw [hterm, ← Finset.mul_sum]
  change (Mᴴ * M).toEuclideanLin beta = Mᴴ.toEuclideanLin rhs ↔ _
  rw [hMM, hMrhs]

/-- Unique minimum-norm PIELM solver `β*(λ)` defined via the Moore–Penrose pseudoinverse of the
stacked penalized collocation system `[A; √λ C]`. -/
noncomputable def pielmSol (lam : ℝ)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    EuclideanSpace ℝ (Fin L) :=
  (Matrix.fromRows A (Real.sqrt lam • C)).pinv.toEuclideanLin
    (WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp)))

/-- Definitional unfolding of `pielmSol`. -/
theorem pielmSol_def (lam : ℝ)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    pielmSol lam A C f g =
      (Matrix.fromRows A (Real.sqrt lam • C)).pinv.toEuclideanLin
        (WithLp.toLp 2 (Sum.elim f.ofLp (Real.sqrt lam • g.ofLp))) :=
  rfl

/-- For `0 ≤ lam`, `pielmSol lam A C f g` is a global minimizer of `pielmLoss lam A C f g`. -/
theorem isMinOn_pielmLoss_pielmSol {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    IsMinOn (pielmLoss lam A C f g) Set.univ (pielmSol lam A C f g) := by
  simp only [isMinOn_univ_iff, pielmLoss_le_iff_fromRows hlam]
  exact Matrix.isLeastSquaresSol_pinv _ _

/-- For `0 ≤ lam`, `pielmSol lam A C f g` satisfies the PIELM normal equations. -/
theorem pielmSol_normal_eq {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    (Aᵀ * A + lam • (Cᵀ * C)).toEuclideanLin (pielmSol lam A C f g) =
      Aᵀ.toEuclideanLin f + lam • Cᵀ.toEuclideanLin g :=
  (isMinOn_pielmLoss_iff_normal_eq hlam A C f g (pielmSol lam A C f g)).mp
    (isMinOn_pielmLoss_pielmSol hlam A C f g)

/-- Unique minimum-norm characterization of `pielmSol lam A C f g` among all minimizers of
`pielmLoss lam A C f g` for `0 ≤ lam`. -/
theorem existsUnique_isMinOn_pielmLoss_norm_eq {lam : ℝ} (hlam : 0 ≤ lam)
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    ∃! beta : EuclideanSpace ℝ (Fin L),
      IsMinOn (pielmLoss lam A C f g) Set.univ beta ∧
        ∀ beta' : EuclideanSpace ℝ (Fin L),
          IsMinOn (pielmLoss lam A C f g) Set.univ beta' → ‖beta‖ ≤ ‖beta'‖ := by
  simp only [isMinOn_univ_iff, pielmLoss_le_iff_fromRows hlam, ← Matrix.isLeastSquaresSol_iff]
  exact Matrix.existsUnique_isLeastSquaresSol_norm_eq _ _

private lemma inner_transpose_mul_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (x : EuclideanSpace ℝ (Fin b)) :
    ⟪x, (Mᵀ * M).toEuclideanLin x⟫_ℝ = ‖M.toEuclideanLin x‖ ^ 2 := by
  have h := (Matrix.inner_toEuclideanLin_toEuclideanLin M 1 x).symm
  rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have h1 : (1 : Matrix (Fin a) (Fin a) ℝ).toEuclideanLin (M.toEuclideanLin x) =
      M.toEuclideanLin x := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  rw [h1, real_inner_self_eq_norm_sq] at h
  exact h

/-- Positive definiteness of `Aᵀ * A + Cᵀ * C` is equivalent to trivial kernel intersection
`ker A ⊓ ker C = ⊥`. -/
theorem posDef_transpose_mul_add_iff_ker_inf_eq_bot
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ) :
    (Aᵀ * A + Cᵀ * C).PosDef ↔
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥ := by
  have hherm : (Aᵀ * A + Cᵀ * C).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin L),
      star x.ofLp ⬝ᵥ ((Aᵀ * A + Cᵀ * C) *ᵥ x.ofLp) =
        ‖A.toEuclideanLin x‖ ^ 2 + ‖C.toEuclideanLin x‖ ^ 2 := fun x ↦ by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    change ⟪x, (Aᵀ * A + Cᵀ * C).toEuclideanLin x⟫_ℝ = _
    rw [map_add Matrix.toEuclideanLin, LinearMap.add_apply, inner_add_right,
      inner_transpose_mul_self A x, inner_transpose_mul_self C x]
  rw [Matrix.posDef_iff_dotProduct_mulVec, and_iff_right hherm]
  refine ⟨fun hpos ↦ ?_, fun hker x hx ↦ ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hp := hpos (x := x.ofLp) (fun h ↦ hx0 (WithLp.ofLp_injective (p := 2) h))
    rw [hinner x, hx.1, hx.2] at hp
    simp at hp
  · have hpos := hinner (WithLp.toLp 2 x)
    rw [WithLp.ofLp_toLp] at hpos
    rw [hpos]
    by_contra hle
    push Not at hle
    have ha : ‖A.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 ≤ 0 := by
      linarith [sq_nonneg ‖C.toEuclideanLin (WithLp.toLp 2 x)‖]
    have hc : ‖C.toEuclideanLin (WithLp.toLp 2 x)‖ ^ 2 ≤ 0 := by
      linarith [sq_nonneg ‖A.toEuclideanLin (WithLp.toLp 2 x)‖]
    have hAx : A.toEuclideanLin (WithLp.toLp 2 x) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg _)))
    have hCx : C.toEuclideanLin (WithLp.toLp 2 x) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _)))
    have hxinf :
        WithLp.toLp 2 x ∈ LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin :=
      ⟨hAx, hCx⟩
    rw [hker, Submodule.mem_bot] at hxinf
    exact hx (congrArg WithLp.ofLp hxinf)

private lemma cfcSqrt_props_of_posDef {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℝ) (hQ : Q.PosDef) :
    (CFC.sqrt Q)ᵀ = CFC.sqrt Q ∧ CFC.sqrt Q * CFC.sqrt Q = Q ∧ IsUnit (CFC.sqrt Q) := by
  have hQ_nn : 0 ≤ Q := hQ.posSemidef.nonneg
  have hS_nn : 0 ≤ CFC.sqrt Q := CFC.sqrt_nonneg Q
  refine ⟨?_, CFC.sqrt_mul_sqrt_self Q hQ_nn,
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hQ.isStrictlyPositive⟩
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef hS_nn).isHermitian.eq]

/-- **Asymptotic Penalty Limit (`λ → ∞`)**: whenever `(Aᵀ * A + Cᵀ * C).PosDef` (trivial kernel
intersection `ker A ∩ ker C = {0}`) and `betaStar` satisfies the KKT optimality conditions for the
equality-constrained least-squares problem `min_{C β = g} ‖A β - f‖₂`, namely
`C *ᵥ betaStar.ofLp = g.ofLp` and
`∃ mu : Fin N_B → ℝ, Aᵀ *ᵥ (A *ᵥ betaStar.ofLp - f.ofLp) = Cᵀ *ᵥ mu`,
the penalized PIELM solution `pielmSol lam A C f g` converges to `betaStar` as `lam → ∞`. -/
theorem tendsto_pielmSol_atTop
    (A : Matrix (Fin N_I) (Fin L) ℝ) (C : Matrix (Fin N_B) (Fin L) ℝ)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B))
    (betaStar : EuclideanSpace ℝ (Fin L))
    (hPD : (Aᵀ * A + Cᵀ * C).PosDef)
    (hC : C *ᵥ betaStar.ofLp = g.ofLp)
    (hstat : ∃ mu : Fin N_B → ℝ, Aᵀ *ᵥ (A *ᵥ betaStar.ofLp - f.ofLp) = Cᵀ *ᵥ mu) :
    Tendsto (fun lam : ℝ ↦ pielmSol lam A C f g) atTop (𝓝 betaStar) := by
  classical
  obtain ⟨mu, hmu⟩ := hstat
  let Smat : Matrix (Fin L) (Fin L) ℝ := CFC.sqrt (Aᵀ * A + Cᵀ * C)
  obtain ⟨hS_tr, hS_sq, hS_unit⟩ := cfcSqrt_props_of_posDef (Aᵀ * A + Cᵀ * C) hPD
  have hS_det : IsUnit Smat.det := (Matrix.isUnit_iff_isUnit_det Smat).mp hS_unit
  have hS_mul_inv : Smat * Smat⁻¹ = 1 := Matrix.mul_nonsing_inv Smat hS_det
  have hS_inv_mul : Smat⁻¹ * Smat = 1 := Matrix.nonsing_inv_mul Smat hS_det
  have hS_inv_tr : (Smat⁻¹)ᵀ = Smat⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_tr]
  let A_tilde : Matrix (Fin N_I) (Fin L) ℝ := A * Smat⁻¹
  let C_tilde : Matrix (Fin N_B) (Fin L) ℝ := C * Smat⁻¹
  have hAC_tilde : A_tildeᵀ * A_tilde + C_tildeᵀ * C_tilde = 1 := by
    calc A_tildeᵀ * A_tilde + C_tildeᵀ * C_tilde
        = (Smat⁻¹)ᵀ * Aᵀ * A * Smat⁻¹ + (Smat⁻¹)ᵀ * Cᵀ * C * Smat⁻¹ := by
            simp only [A_tilde, C_tilde, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Smat⁻¹ * (Aᵀ * A + Cᵀ * C) * Smat⁻¹ := by
            rw [hS_inv_tr]
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = Smat⁻¹ * (Smat * Smat) * Smat⁻¹ := by rw [hS_sq]
      _ = (Smat⁻¹ * Smat) * (Smat * Smat⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hS_inv_mul, hS_mul_inv, Matrix.mul_one]
  let uStar : Fin L → ℝ := Smat *ᵥ betaStar.ofLp
  have huStar_inv : Smat⁻¹ *ᵥ uStar = betaStar.ofLp := by
    rw [Matrix.mulVec_mulVec, hS_inv_mul, Matrix.one_mulVec]
  have hC_tilde_uStar : C_tilde *ᵥ uStar = g.ofLp := by
    dsimp only [C_tilde, uStar]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one, hC]
  have hstat_tilde : A_tildeᵀ *ᵥ f.ofLp + C_tildeᵀ *ᵥ g.ofLp = uStar - C_tildeᵀ *ᵥ mu := by
    have h1 : Smat⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ betaStar.ofLp - f.ofLp)) = Smat⁻¹ *ᵥ (Cᵀ *ᵥ mu) :=
      congrArg (Smat⁻¹ *ᵥ ·) hmu
    have hlhs : Smat⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ betaStar.ofLp - f.ofLp)) =
        uStar - C_tildeᵀ *ᵥ g.ofLp - A_tildeᵀ *ᵥ f.ofLp := by
      have hA1 : Smat⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ betaStar.ofLp - f.ofLp)) =
          (A_tildeᵀ * A_tilde) *ᵥ uStar - A_tildeᵀ *ᵥ f.ofLp := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_sub, ← huStar_inv]
        simp only [A_tilde, Matrix.transpose_mul, hS_inv_tr, Matrix.mulVec_mulVec,
          Matrix.mul_assoc]
      have hA2 : A_tildeᵀ * A_tilde = 1 - C_tildeᵀ * C_tilde := eq_sub_of_add_eq hAC_tilde
      rw [hA1, hA2, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        hC_tilde_uStar]
    have hrhs : Smat⁻¹ *ᵥ (Cᵀ *ᵥ mu) = C_tildeᵀ *ᵥ mu := by
      simp only [C_tilde, Matrix.transpose_mul, hS_inv_tr, Matrix.mulVec_mulVec]
    rw [hlhs, hrhs] at h1
    ext j
    have hj := congrFun h1 j
    simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢
    linarith
  have hev_diff : ∀ᶠ lam : ℝ in atTop,
      Smat.toEuclideanLin (pielmSol lam A C f g) - Smat.toEuclideanLin betaStar =
        (-((lam - 1)⁻¹)) • ((C_tilde.tikhonovMatrix (lam - 1)⁻¹).toEuclideanLin
          (WithLp.toLp 2 mu)) := by
    refine (eventually_gt_atTop (1 : ℝ)).mono fun lam hlam ↦ ?_
    have hlam1 : 0 < lam - 1 := sub_pos.mpr hlam
    have hlam0 : 0 ≤ lam := by linarith
    let δ : ℝ := (lam - 1)⁻¹
    have hδ : 0 < δ := inv_pos.mpr hlam1
    have hdl : δ * (lam - 1) = 1 := inv_mul_cancel₀ hlam1.ne'
    have hnorm : (Aᵀ * A + lam • (Cᵀ * C)) *ᵥ (pielmSol lam A C f g).ofLp =
        Aᵀ *ᵥ f.ofLp + lam • (Cᵀ *ᵥ g.ofLp) := by
      ext j
      have hj : ((Aᵀ * A + lam • (Cᵀ * C)).toEuclideanLin (pielmSol lam A C f g)) j =
          (Aᵀ.toEuclideanLin f + lam • Cᵀ.toEuclideanLin g) j := by
        rw [pielmSol_normal_eq hlam0 A C f g]
      simpa [Matrix.toLpLin_apply, Matrix.add_mulVec, Matrix.smul_mulVec] using hj
    let u_lam : Fin L → ℝ := Smat *ᵥ (pielmSol lam A C f g).ofLp
    have hu_lam_inv : Smat⁻¹ *ᵥ u_lam = (pielmSol lam A C f g).ofLp := by
      rw [Matrix.mulVec_mulVec, hS_inv_mul, Matrix.one_mulVec]
    have hmat_δ : δ • (Smat⁻¹ * (Aᵀ * A + lam • (Cᵀ * C)) * Smat⁻¹) =
        C_tildeᵀ * C_tilde + δ • 1 := by
      have h1 : Smat⁻¹ * (Aᵀ * A + lam • (Cᵀ * C)) * Smat⁻¹ =
          A_tildeᵀ * A_tilde + lam • (C_tildeᵀ * C_tilde) := by
        simp only [A_tilde, C_tilde, Matrix.transpose_mul, hS_inv_tr, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      have h2 : A_tildeᵀ * A_tilde = 1 - C_tildeᵀ * C_tilde := eq_sub_of_add_eq hAC_tilde
      rw [h1, h2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
        smul_eq_mul]
      calc δ * ((1 : Matrix (Fin L) (Fin L) ℝ) i j - (C_tildeᵀ * C_tilde) i j +
              lam * (C_tildeᵀ * C_tilde) i j)
          = (C_tildeᵀ * C_tilde) i j * (δ * (lam - 1)) +
              δ * (1 : Matrix (Fin L) (Fin L) ℝ) i j := by ring
        _ = (C_tildeᵀ * C_tilde) i j * 1 + δ * (1 : Matrix (Fin L) (Fin L) ℝ) i j := by rw [hdl]
        _ = (C_tildeᵀ * C_tilde) i j + δ * (1 : Matrix (Fin L) (Fin L) ℝ) i j := by ring
    have heq_u : (C_tildeᵀ * C_tilde + δ • 1) *ᵥ (u_lam - uStar) = (-δ) • (C_tildeᵀ *ᵥ mu) := by
      have hlhs_u : (C_tildeᵀ * C_tilde + δ • 1) *ᵥ u_lam =
          C_tildeᵀ *ᵥ g.ofLp + δ • (A_tildeᵀ *ᵥ f.ofLp + C_tildeᵀ *ᵥ g.ofLp) := by
        calc (C_tildeᵀ * C_tilde + δ • 1) *ᵥ u_lam
            = (δ • (Smat⁻¹ * (Aᵀ * A + lam • (Cᵀ * C)) * Smat⁻¹)) *ᵥ u_lam := by rw [hmat_δ]
          _ = δ • (Smat⁻¹ *ᵥ ((Aᵀ * A + lam • (Cᵀ * C)) *ᵥ (Smat⁻¹ *ᵥ u_lam))) := by
              simp only [Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = δ • (Smat⁻¹ *ᵥ (Aᵀ *ᵥ f.ofLp + lam • (Cᵀ *ᵥ g.ofLp))) := by
              rw [hu_lam_inv, hnorm]
          _ = δ • (A_tildeᵀ *ᵥ f.ofLp) + (δ * lam) • (C_tildeᵀ *ᵥ g.ofLp) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul]
              simp only [A_tilde, C_tilde, Matrix.transpose_mul, hS_inv_tr, Matrix.mulVec_mulVec]
          _ = C_tildeᵀ *ᵥ g.ofLp + δ • (A_tildeᵀ *ᵥ f.ofLp + C_tildeᵀ *ᵥ g.ofLp) := by
              ext j
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              calc δ * (A_tildeᵀ *ᵥ f.ofLp) j + δ * lam * (C_tildeᵀ *ᵥ g.ofLp) j
                  = (δ * (lam - 1)) * (C_tildeᵀ *ᵥ g.ofLp) j +
                      δ * ((A_tildeᵀ *ᵥ f.ofLp) j + (C_tildeᵀ *ᵥ g.ofLp) j) := by ring
                _ = (C_tildeᵀ *ᵥ g.ofLp) j +
                      δ * ((A_tildeᵀ *ᵥ f.ofLp) j + (C_tildeᵀ *ᵥ g.ofLp) j) := by rw [hdl, one_mul]
      have hrhs_u : (C_tildeᵀ * C_tilde + δ • 1) *ᵥ uStar =
          C_tildeᵀ *ᵥ g.ofLp + δ • uStar := by
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          hC_tilde_uStar]
      rw [Matrix.mulVec_sub, hlhs_u, hstat_tilde, hrhs_u]
      ext j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hpd_δ : (C_tildeᵀ * C_tilde + δ • 1).PosDef := by
      have h := Matrix.posDef_conjTranspose_mul_self_add_smul_one C_tilde hδ
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      exact h
    have hdet_δ : IsUnit (C_tildeᵀ * C_tilde + δ • 1).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpd_δ.isUnit
    have hdiff_vec : u_lam - uStar = (-δ) • (C_tilde.tikhonovMatrix δ *ᵥ mu) := by
      calc u_lam - uStar
          = ((C_tildeᵀ * C_tilde + δ • 1)⁻¹ * (C_tildeᵀ * C_tilde + δ • 1)) *ᵥ
              (u_lam - uStar) := by
              rw [Matrix.nonsing_inv_mul _ hdet_δ, Matrix.one_mulVec]
        _ = (C_tildeᵀ * C_tilde + δ • 1)⁻¹ *ᵥ ((C_tildeᵀ * C_tilde + δ • 1) *ᵥ (u_lam - uStar)) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = (-δ) • (((C_tildeᵀ * C_tilde + δ • 1)⁻¹ * C_tildeᵀ) *ᵥ mu) := by
            rw [heq_u, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        _ = (-δ) • (C_tilde.tikhonovMatrix δ *ᵥ mu) := by
            rw [Matrix.tikhonovMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial]
            simp only [RCLike.ofReal_real_eq_id, id_eq]
    ext j
    have hj := congrFun hdiff_vec j
    simpa [u_lam, uStar, δ, Matrix.toLpLin_apply] using hj
  have hsub1 : Tendsto (fun lam : ℝ ↦ lam - 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have hδ_lim : Tendsto (fun lam : ℝ ↦ (lam - 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp hsub1
  have htikh_lim : Tendsto (fun lam : ℝ ↦ C_tilde.tikhonovMatrix (lam - 1)⁻¹)
      atTop (𝓝 C_tilde.pinv) :=
    (Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero C_tilde).comp hδ_lim
  have heval_cont : Continuous
      (fun M : Matrix (Fin L) (Fin N_B) ℝ ↦ M.toEuclideanLin (WithLp.toLp 2 mu)) := by
    let lm : Matrix (Fin L) (Fin N_B) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin L) :=
      { toFun := fun M ↦ M.toEuclideanLin (WithLp.toLp 2 mu)
        map_add' := fun M₁ M₂ ↦ by ext j; simp [Matrix.toLpLin_apply]
        map_smul' := fun c M ↦ by ext j; simp [Matrix.toLpLin_apply] }
    exact lm.continuous_of_finiteDimensional
  have hvec_lim : Tendsto
      (fun lam : ℝ ↦ (C_tilde.tikhonovMatrix (lam - 1)⁻¹).toEuclideanLin (WithLp.toLp 2 mu))
      atTop (𝓝 (C_tilde.pinv.toEuclideanLin (WithLp.toLp 2 mu))) :=
    heval_cont.continuousAt.tendsto.comp htikh_lim
  have hneg_δ_lim : Tendsto (fun lam : ℝ ↦ -((lam - 1)⁻¹)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (lam - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_nhds_of_tendsto_nhdsWithin hδ_lim
    simpa using h0.neg
  have hsmul_lim : Tendsto
      (fun lam : ℝ ↦ (-((lam - 1)⁻¹)) •
        ((C_tilde.tikhonovMatrix (lam - 1)⁻¹).toEuclideanLin (WithLp.toLp 2 mu)))
      atTop (𝓝 0) := by
    simpa using hneg_δ_lim.smul hvec_lim
  have hSu_lim : Tendsto (fun lam : ℝ ↦ Smat.toEuclideanLin (pielmSol lam A C f g))
      atTop (𝓝 (Smat.toEuclideanLin betaStar)) := by
    have hsub_lim : Tendsto
        (fun lam : ℝ ↦ Smat.toEuclideanLin (pielmSol lam A C f g) - Smat.toEuclideanLin betaStar)
        atTop (𝓝 0) :=
      hsmul_lim.congr' (hev_diff.mono fun _ h ↦ h.symm)
    simpa using hsub_lim.add_const (Smat.toEuclideanLin betaStar)
  have hinv_apply : ∀ v : EuclideanSpace ℝ (Fin L),
      Smat⁻¹.toEuclideanLin (Smat.toEuclideanLin v) = v := fun v ↦ by
    ext j
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hS_inv_mul]
  have hfin : Tendsto
      (fun lam : ℝ ↦ Smat⁻¹.toEuclideanLin (Smat.toEuclideanLin (pielmSol lam A C f g)))
      atTop (𝓝 (Smat⁻¹.toEuclideanLin (Smat.toEuclideanLin betaStar))) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) Smat⁻¹).continuous.continuousAt.tendsto.comp hSu_lim
  simpa only [hinv_apply] using hfin

/-- **Direct convergence of PIELM to LSE-ELM (`λ → ∞`)**: whenever `C` has full row rank
(`Function.Surjective C.toEuclideanLin`) and `ker A ⊓ ker C = ⊥`, the penalized PIELM solver
`pielmSol lam A C f g` converges as `lam → ∞` to the closed-form equality-constrained LSE-ELM
solution `svd.solveConstrained A f g`. -/
theorem tendsto_pielmSol_atTop_solveConstrained
    {C : Matrix (Fin N_B) (Fin L) ℝ} (svd : MatrixSvd C)
    (A : Matrix (Fin N_I) (Fin L) ℝ)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker C.toEuclideanLin = ⊥)
    (hC : Function.Surjective C.toEuclideanLin)
    (f : EuclideanSpace ℝ (Fin N_I)) (g : EuclideanSpace ℝ (Fin N_B)) :
    Tendsto (fun lam : ℝ ↦ pielmSol lam A C f g) atTop (𝓝 (svd.solveConstrained A f g)) := by
  have hPD : (Aᵀ * A + Cᵀ * C).PosDef :=
    (posDef_transpose_mul_add_iff_ker_inf_eq_bot A C).mpr hker
  obtain ⟨_, lam, hkkt⟩ := svd.solveConstrained_kkt A f g hC
  rw [Matrix.fromBlocks_mulVec] at hkkt
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.one_mulVec,
    Matrix.zero_mulVec, add_zero] at hkkt
  have htop : (svd.solveConstrained A f g).ofLp + Cᵀ *ᵥ lam =
      (svd.solveConstrained A f g).ofLp +
        Aᵀ *ᵥ (f.ofLp - A *ᵥ (svd.solveConstrained A f g).ofLp) :=
    congrArg (fun v ↦ v ∘ Sum.inl) hkkt
  have hbot : C *ᵥ (svd.solveConstrained A f g).ofLp = g.ofLp :=
    congrArg (fun v ↦ v ∘ Sum.inr) hkkt
  have hstat : ∃ mu : Fin N_B → ℝ,
      Aᵀ *ᵥ (A *ᵥ (svd.solveConstrained A f g).ofLp - f.ofLp) = Cᵀ *ᵥ mu := by
    refine ⟨-lam, ?_⟩
    have hcancel : Cᵀ *ᵥ lam = Aᵀ *ᵥ (f.ofLp - A *ᵥ (svd.solveConstrained A f g).ofLp) :=
      add_left_cancel htop
    rw [Matrix.mulVec_neg, hcancel, ← Matrix.mulVec_neg, neg_sub]
  exact tendsto_pielmSol_atTop A C f g (svd.solveConstrained A f g) hPD hbot hstat

end Pielm

end Papers.arxiv_2503_19185
