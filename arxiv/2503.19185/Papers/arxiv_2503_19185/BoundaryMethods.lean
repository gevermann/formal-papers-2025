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

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2503_19185.Collocation
public import Papers.arxiv_2503_19185.Defs

/-!
# Hard Boundary Imposition via XTFC and 2D Coons' Patches

This module formalizes hard boundary-condition enforcement via the Extreme Theory of Functional
Connections (XTFC) and concrete 2D Coons' patch transfinite interpolation:

1. **Constrained XTFC ansatz (`XtfcAnsatz`)**: decomposes `ũ = u_I + u_B` with modified basis
   functions `σ̃_j = σ_j - M[σ_j]`, proving exact boundary satisfaction
   (`XtfcAnsatz.bc_eq_of_interp_on`, `XtfcAnsatz.bc_eq_of_interp`), linear interior collocation
   reduction (`XtfcAnsatz.interior_colloc_eq`), nonlinear residual representation
   (`XtfcAnsatz.nonlinearResidual`), and least-squares optimality
   (`XtfcAnsatz.isLeastSquaresSol_pinv`, `XtfcAnsatz.isMinOn_collocResidual_pinv`).
2. **Concrete 2D Coons' patch transfinite interpolator (`coonsPatch2D`)**: constructs the bilinear
   and edge transfinite interpolator on rectangles `[x₀, x_f] × [y₀, y_f]`, proving pointwise
   linearity (`isLinearDiffOp_coonsPatch2D`), `ContDiff ℝ k` regularity preservation
   (`contDiff_coonsPatch2D`), exact boundary reproduction (`coonsPatch2D_eq_on_boundary`), and
   the full 2D Poisson Dirichlet XTFC instantiation (`xtfcRectangleDirichlet`,
   `xtfcRectangleDirichlet_dirichlet_eq`, `xtfcRectangleDirichlet_poisson_isMinOn`).

## Main declarations

- `Papers.arxiv_2503_19185.XtfcAnsatz`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.modBasis`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.uI`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.eval`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.nonlinearResidual`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.bc_eq_of_interp`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.interior_colloc_eq`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.isLeastSquaresSol_pinv`,
  `Papers.arxiv_2503_19185.XtfcAnsatz.isMinOn_collocResidual_pinv`.
- `Papers.arxiv_2503_19185.coonsPatch2D`,
  `Papers.arxiv_2503_19185.isLinearDiffOp_coonsPatch2D`,
  `Papers.arxiv_2503_19185.contDiff_coonsPatch2D`,
  `Papers.arxiv_2503_19185.rectBoundary`,
  `Papers.arxiv_2503_19185.coonsPatch2D_eq_on_boundary`,
  `Papers.arxiv_2503_19185.xtfcRectangleDirichlet`,
  `Papers.arxiv_2503_19185.xtfcRectangleDirichlet_dirichlet_eq`,
  `Papers.arxiv_2503_19185.xtfcRectangleDirichlet_contDiff`,
  `Papers.arxiv_2503_19185.xtfcRectangleDirichlet_poisson_isMinOn`.

## Source correspondence

- `teoria_condizioni_al_bordo.tex` (`\label{Sect:boundary}`, XTFC and Coons' patches,
  Eqs. (11)–(15)): `XtfcAnsatz`, `XtfcAnsatz.modBasis`, `XtfcAnsatz.uI`, `XtfcAnsatz.eval`,
  `XtfcAnsatz.nonlinearResidual`, `XtfcAnsatz.bc_eq_of_interp`, `XtfcAnsatz.interior_colloc_eq`,
  `XtfcAnsatz.isLeastSquaresSol_pinv`, `coonsPatch2D`, `coonsPatch2D_eq_on_boundary`,
  `xtfcRectangleDirichlet`.

## Formalization Notes

None.
-/

@[expose] public section

open Laplacian
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2503_19185

/-! ### 1. Hard Boundary Imposition via XTFC -/

/-- Extreme Theory of Functional Connections (XTFC) constrained ansatz on `EuclideanSpace ℝ (Fin d)`
with `L`-neuron ELM basis `elm`, boundary-interpolating function `uB = M[g]`, and transfinite
interpolation operator `M` (`interp`). -/
@[ext]
structure XtfcAnsatz (d L : ℕ) where
  /-- Underlying single-hidden-layer ELM ansatz `σ₁, ..., σ_L`. -/
  elm : ElmAnsatz d L
  /-- Boundary-satisfying base function `u_B = M[g]`. -/
  uB : EuclideanSpace ℝ (Fin d) → ℝ
  /-- Transfinite interpolation operator `M` mapping functions to domain interpolants of their
  boundary values. -/
  interp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ

namespace XtfcAnsatz

variable {d N_I L : ℕ}

/-- Modified XTFC basis function `σ̃_j(x) = σ_j(x) - M[σ_j](x)` vanishing under `bcOp` on `Γ`. -/
noncomputable def modBasis (xtfc : XtfcAnsatz d L) (j : Fin L)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  xtfc.elm.basisFn j x - xtfc.interp (xtfc.elm.basisFn j) x

/-- Definitional unfolding of `XtfcAnsatz.modBasis`. -/
theorem modBasis_def (xtfc : XtfcAnsatz d L) (j : Fin L) :
    xtfc.modBasis j = fun x ↦ xtfc.elm.basisFn j x - xtfc.interp (xtfc.elm.basisFn j) x :=
  rfl

/-- Pointwise evaluation of `XtfcAnsatz.modBasis`. -/
@[simp, grind =]
theorem modBasis_apply (xtfc : XtfcAnsatz d L) (j : Fin L) (x : EuclideanSpace ℝ (Fin d)) :
    xtfc.modBasis j x = xtfc.elm.basisFn j x - xtfc.interp (xtfc.elm.basisFn j) x :=
  rfl

/-- Homogeneous-boundary free-parameter component `u_I(x) = ∑ j, β_j σ̃_j(x)` of an XTFC ansatz.
-/
noncomputable def uI (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin L, beta j * xtfc.modBasis j x

/-- Definitional unfolding of `XtfcAnsatz.uI`. -/
theorem uI_def (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    xtfc.uI beta = fun x ↦ ∑ j : Fin L, beta j * xtfc.modBasis j x :=
  rfl

/-- Pointwise evaluation of `XtfcAnsatz.uI`. -/
@[simp, grind =]
theorem uI_apply (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    xtfc.uI beta x = ∑ j : Fin L, beta j * xtfc.modBasis j x :=
  rfl

/-- Evaluation of `XtfcAnsatz.uI` at zero output weights. -/
theorem uI_zero (xtfc : XtfcAnsatz d L) (x : EuclideanSpace ℝ (Fin d)) : xtfc.uI 0 x = 0 := by
  simp [uI_apply]

/-- Additivity of `XtfcAnsatz.uI` in `beta`. -/
theorem uI_add (xtfc : XtfcAnsatz d L) (beta₁ beta₂ : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    xtfc.uI (beta₁ + beta₂) x = xtfc.uI beta₁ x + xtfc.uI beta₂ x := by
  simp [uI_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `XtfcAnsatz.uI` in `beta`. -/
theorem uI_smul (xtfc : XtfcAnsatz d L) (c : ℝ) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    xtfc.uI (c • beta) x = c * xtfc.uI beta x := by
  simp [uI_apply, Finset.mul_sum, mul_assoc]

/-- Full constrained XTFC realization `ũ(x) = u_I(x) + u_B(x)`. -/
noncomputable def eval (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  xtfc.uI beta x + xtfc.uB x

/-- Definitional unfolding of `XtfcAnsatz.eval`. -/
theorem eval_def (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    xtfc.eval beta = fun x ↦ xtfc.uI beta x + xtfc.uB x :=
  rfl

/-- Functional decomposition `xtfc.eval beta = xtfc.uI beta + xtfc.uB`. -/
theorem eval_eq_add (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L)) :
    xtfc.eval beta = xtfc.uI beta + xtfc.uB :=
  rfl

/-- Pointwise evaluation of `XtfcAnsatz.eval`. -/
@[simp, grind =]
theorem eval_apply (xtfc : XtfcAnsatz d L) (beta : EuclideanSpace ℝ (Fin L))
    (x : EuclideanSpace ℝ (Fin d)) :
    xtfc.eval beta x = xtfc.uI beta x + xtfc.uB x :=
  rfl

/-- Nonlinear XTFC interior collocation residual `R_i(β) = D[u_I(β) + u_B](x_i) - f(x_i)`. -/
noncomputable def nonlinearResidual (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin N_I) :=
  WithLp.toLp 2 fun i ↦ diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i)

/-- Definitional unfolding of `XtfcAnsatz.nonlinearResidual`. -/
theorem nonlinearResidual_def (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) :
    xtfc.nonlinearResidual diffOp f ptsI beta =
      WithLp.toLp 2 fun i ↦ diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i) :=
  rfl

/-- Coordinate evaluation of `XtfcAnsatz.nonlinearResidual`. -/
@[simp, grind =]
theorem nonlinearResidual_apply (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    xtfc.nonlinearResidual diffOp f ptsI beta i =
      diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i) :=
  rfl

private lemma uI_mem_submodule (xtfc : XtfcAnsatz d L)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hmod : ∀ j : Fin L, xtfc.modBasis j ∈ S) (beta : EuclideanSpace ℝ (Fin L)) :
    xtfc.uI beta ∈ S := by
  have hfun : xtfc.uI beta = ∑ j : Fin L, beta j • xtfc.modBasis j := by
    ext x; simp [uI_apply]
  rw [hfun]
  exact S.sum_mem fun j _ ↦ S.smul_mem (beta j) (hmod j)

/-- **Exact boundary satisfaction for XTFC** on any `bcOp`-linear submodule `S`. -/
theorem bc_eq_of_interp_on (xtfc : XtfcAnsatz d L)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : IsLinearDiffOpOn S bcOp)
    (huB_S : xtfc.uB ∈ S) (hbasis_S : ∀ j : Fin L, xtfc.elm.basisFn j ∈ S)
    (hinterp_S : ∀ j : Fin L, xtfc.interp (xtfc.elm.basisFn j) ∈ S)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (huB : ∀ x ∈ Γ, bcOp xtfc.uB x = g x)
    (hinterp : ∀ j : Fin L, ∀ x ∈ Γ,
      bcOp (xtfc.interp (xtfc.elm.basisFn j)) x = bcOp (xtfc.elm.basisFn j) x)
    (beta : EuclideanSpace ℝ (Fin L)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γ) :
    bcOp (xtfc.eval beta) x = g x := by
  have hmod_S : ∀ j : Fin L, xtfc.modBasis j ∈ S := fun j ↦
    S.sub_mem (hbasis_S j) (hinterp_S j)
  have hmod : ∀ j : Fin L, bcOp (xtfc.modBasis j) x = 0 := fun j ↦ by
    have hm : xtfc.modBasis j = xtfc.elm.basisFn j - xtfc.interp (xtfc.elm.basisFn j) := rfl
    rw [hm, hbc.map_sub (hbasis_S j) (hinterp_S j), hinterp j x hx, sub_self]
  have huI0 : bcOp (xtfc.uI beta) x = 0 := by
    rw [xtfc.uI_def beta, hbc.map_sum_smul Finset.univ beta (fun j _ ↦ hmod_S j)]
    simp [hmod]
  rw [xtfc.eval_eq_add beta, hbc.map_add (xtfc.uI_mem_submodule hmod_S beta) huB_S,
    huI0, zero_add, huB x hx]

/-- **Exact boundary satisfaction for XTFC**: if `bcOp` is pointwise linear, `bcOp uB x = g x`
on `Γ`, and `interp` reproduces the `bcOp`-boundary values of every basis function `elm.basisFn j`
on `Γ`, then `bcOp (xtfc.eval beta) x = g x` for ALL `beta ∈ ℝ^L` and ALL `x ∈ Γ`. -/
theorem bc_eq_of_interp (xtfc : XtfcAnsatz d L)
    {bcOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbc : IsLinearDiffOp bcOp) {Γ : Set (EuclideanSpace ℝ (Fin d))}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (huB : ∀ x ∈ Γ, bcOp xtfc.uB x = g x)
    (hinterp : ∀ j : Fin L, ∀ x ∈ Γ,
      bcOp (xtfc.interp (xtfc.elm.basisFn j)) x = bcOp (xtfc.elm.basisFn j) x)
    (beta : EuclideanSpace ℝ (Fin L)) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Γ) :
    bcOp (xtfc.eval beta) x = g x :=
  xtfc.bc_eq_of_interp_on (hbc.on ⊤) trivial (fun _ ↦ trivial) (fun _ ↦ trivial)
    huB hinterp beta hx

/-- Interior collocation matrix `A_xtfc` for XTFC with entries `(A_xtfc)_{i,j} = D[σ̃_j](x_i)`. -/
noncomputable def collocMatrix (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N_I) (Fin L) ℝ :=
  Matrix.of fun i j ↦ diffOp (xtfc.modBasis j) (ptsI i)

/-- Definitional unfolding of `XtfcAnsatz.collocMatrix`. -/
theorem collocMatrix_def (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    xtfc.collocMatrix diffOp ptsI = Matrix.of fun i j ↦ diffOp (xtfc.modBasis j) (ptsI i) :=
  rfl

/-- Entrywise evaluation of `XtfcAnsatz.collocMatrix`. -/
@[simp, grind =]
theorem collocMatrix_apply (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (i : Fin N_I) (j : Fin L) :
    xtfc.collocMatrix diffOp ptsI i j = diffOp (xtfc.modBasis j) (ptsI i) :=
  rfl

/-- Adjusted interior right-hand side vector `f_xtfc` for XTFC with entries
`(f_xtfc)_i = f(x_i) - D[u_B](x_i)`. -/
noncomputable def collocRhs (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin N_I) :=
  WithLp.toLp 2 fun i ↦ f (ptsI i) - diffOp xtfc.uB (ptsI i)

/-- Definitional unfolding of `XtfcAnsatz.collocRhs`. -/
theorem collocRhs_def (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    xtfc.collocRhs diffOp f ptsI =
      WithLp.toLp 2 fun i ↦ f (ptsI i) - diffOp xtfc.uB (ptsI i) :=
  rfl

/-- Coordinate evaluation of `XtfcAnsatz.collocRhs`. -/
@[simp, grind =]
theorem collocRhs_apply (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (i : Fin N_I) :
    xtfc.collocRhs diffOp f ptsI i = f (ptsI i) - diffOp xtfc.uB (ptsI i) :=
  rfl

/-- Linear interior collocation reduction for XTFC on any `diffOp`-linear submodule `S`. -/
theorem interior_colloc_eq_on (xtfc : XtfcAnsatz d L)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOpOn S diffOp)
    (huB_S : xtfc.uB ∈ S) (hbasis_S : ∀ j : Fin L, xtfc.elm.basisFn j ∈ S)
    (hinterp_S : ∀ j : Fin L, xtfc.interp (xtfc.elm.basisFn j) ∈ S)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d))
    (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i) =
      ((xtfc.collocMatrix diffOp ptsI).toEuclideanLin beta -
        xtfc.collocRhs diffOp f ptsI) i := by
  have hmod_S : ∀ j : Fin L, xtfc.modBasis j ∈ S := fun j ↦
    S.sub_mem (hbasis_S j) (hinterp_S j)
  rw [xtfc.eval_eq_add beta, hdiff.map_add (xtfc.uI_mem_submodule hmod_S beta) huB_S,
    xtfc.uI_def beta, hdiff.map_sum_smul Finset.univ beta (fun j _ ↦ hmod_S j)]
  have hsum : (∑ j : Fin L, beta j * diffOp (xtfc.modBasis j) (ptsI i)) =
      (xtfc.collocMatrix diffOp ptsI).toEuclideanLin beta i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, collocMatrix_apply, mul_comm]
  rw [hsum]
  simp only [PiLp.sub_apply, collocRhs_apply]
  ring

/-- **Linear interior collocation reduction for XTFC**:
`D[ũ](x_i) - f(x_i) = (A_xtfc β - f_xtfc)_i`. -/
theorem interior_colloc_eq (xtfc : XtfcAnsatz d L)
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) (beta : EuclideanSpace ℝ (Fin L)) (i : Fin N_I) :
    diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i) =
      ((xtfc.collocMatrix diffOp ptsI).toEuclideanLin beta -
        xtfc.collocRhs diffOp f ptsI) i :=
  xtfc.interior_colloc_eq_on (hdiff.on ⊤) trivial (fun _ ↦ trivial) (fun _ ↦ trivial)
    f ptsI beta i

/-- **Least-squares optimality of the XTFC pseudoinverse solution**: `β* = A_xtfc⁺ f_xtfc`
minimizes `‖A_xtfc β - f_xtfc‖₂` over all `β ∈ ℝ^L`. -/
theorem isLeastSquaresSol_pinv (xtfc : XtfcAnsatz d L)
    (diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    (xtfc.collocMatrix diffOp ptsI).IsLeastSquaresSol (xtfc.collocRhs diffOp f ptsI)
      ((xtfc.collocMatrix diffOp ptsI).pinv.toEuclideanLin (xtfc.collocRhs diffOp f ptsI)) :=
  Matrix.isLeastSquaresSol_pinv _ _

/-- Pointwise interior residual minimization for XTFC on any `diffOp`-linear submodule `S`. -/
theorem isMinOn_collocResidual_pinv_on (xtfc : XtfcAnsatz d L)
    {S : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ)}
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOpOn S diffOp)
    (huB_S : xtfc.uB ∈ S) (hbasis_S : ∀ j : Fin L, xtfc.elm.basisFn j ∈ S)
    (hinterp_S : ∀ j : Fin L, xtfc.interp (xtfc.elm.basisFn j) ∈ S)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun beta : EuclideanSpace ℝ (Fin L) ↦
        ∑ i : Fin N_I, (diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i)) ^ 2)
      Set.univ
      ((xtfc.collocMatrix diffOp ptsI).pinv.toEuclideanLin (xtfc.collocRhs diffOp f ptsI)) := by
  rw [isMinOn_univ_iff]
  intro beta
  have hnorm : ∀ b : EuclideanSpace ℝ (Fin L),
      (∑ i : Fin N_I, (diffOp (xtfc.eval b) (ptsI i) - f (ptsI i)) ^ 2) =
        ‖(xtfc.collocMatrix diffOp ptsI).toEuclideanLin b -
          xtfc.collocRhs diffOp f ptsI‖ ^ 2 := fun b ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [xtfc.interior_colloc_eq_on hdiff huB_S hbasis_S hinterp_S f ptsI b i]
  rw [hnorm, hnorm]
  exact pow_le_pow_left₀ (norm_nonneg _) (xtfc.isLeastSquaresSol_pinv diffOp f ptsI beta) 2

/-- Pointwise interior residual minimization for XTFC under `IsLinearDiffOp diffOp`. -/
theorem isMinOn_collocResidual_pinv (xtfc : XtfcAnsatz d L)
    {diffOp : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : IsLinearDiffOp diffOp) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (ptsI : Fin N_I → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun beta : EuclideanSpace ℝ (Fin L) ↦
        ∑ i : Fin N_I, (diffOp (xtfc.eval beta) (ptsI i) - f (ptsI i)) ^ 2)
      Set.univ
      ((xtfc.collocMatrix diffOp ptsI).pinv.toEuclideanLin (xtfc.collocRhs diffOp f ptsI)) :=
  xtfc.isMinOn_collocResidual_pinv_on (hdiff.on ⊤) trivial (fun _ ↦ trivial)
    (fun _ ↦ trivial) f ptsI

end XtfcAnsatz

/-! ### 2. Concrete 2D Coons' Patch Transfinite Interpolator Witness -/

section CoonsPatch

private noncomputable def coordProj2 (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Coons' patch bilinear + edge transfinite interpolation operator on the rectangle
`[x₀, x_f] × [y₀, y_f] ⊂ ℝ²`:
`M[h](x, y) = (1 - ξ) h(x₀, y) + ξ h(x_f, y) + (1 - η) h(x, y₀) + η h(x, y_f)`
`  - (1 - ξ)(1 - η) h(x₀, y₀) - ξ(1 - η) h(x_f, y₀) - (1 - ξ)η h(x₀, y_f) - ξη h(x_f, y_f)`,
where `ξ = (x - x₀) / (x_f - x₀)` and `η = (y - y₀) / (y_f - y₀)`. -/
noncomputable def coonsPatch2D (x₀ x_f y₀ y_f : ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let x := p 0
  let y := p 1
  let xi := (x - x₀) / (x_f - x₀)
  let eta := (y - y₀) / (y_f - y₀)
  (1 - xi) * h (WithLp.toLp 2 ![x₀, y]) + xi * h (WithLp.toLp 2 ![x_f, y]) +
    (1 - eta) * h (WithLp.toLp 2 ![x, y₀]) + eta * h (WithLp.toLp 2 ![x, y_f]) -
    (1 - xi) * (1 - eta) * h (WithLp.toLp 2 ![x₀, y₀]) -
    xi * (1 - eta) * h (WithLp.toLp 2 ![x_f, y₀]) -
    (1 - xi) * eta * h (WithLp.toLp 2 ![x₀, y_f]) -
    xi * eta * h (WithLp.toLp 2 ![x_f, y_f])

/-- Definitional unfolding of `coonsPatch2D`. -/
theorem coonsPatch2D_def (x₀ x_f y₀ y_f : ℝ) (h : EuclideanSpace ℝ (Fin 2) → ℝ) :
    coonsPatch2D x₀ x_f y₀ y_f h = fun p ↦
      let x := p 0
      let y := p 1
      let xi := (x - x₀) / (x_f - x₀)
      let eta := (y - y₀) / (y_f - y₀)
      (1 - xi) * h (WithLp.toLp 2 ![x₀, y]) + xi * h (WithLp.toLp 2 ![x_f, y]) +
        (1 - eta) * h (WithLp.toLp 2 ![x, y₀]) + eta * h (WithLp.toLp 2 ![x, y_f]) -
        (1 - xi) * (1 - eta) * h (WithLp.toLp 2 ![x₀, y₀]) -
        xi * (1 - eta) * h (WithLp.toLp 2 ![x_f, y₀]) -
        (1 - xi) * eta * h (WithLp.toLp 2 ![x₀, y_f]) -
        xi * eta * h (WithLp.toLp 2 ![x_f, y_f]) :=
  rfl

/-- Pointwise evaluation of `coonsPatch2D`. -/
@[simp, grind =]
theorem coonsPatch2D_apply (x₀ x_f y₀ y_f : ℝ)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    coonsPatch2D x₀ x_f y₀ y_f h p =
      let x := p 0
      let y := p 1
      let xi := (x - x₀) / (x_f - x₀)
      let eta := (y - y₀) / (y_f - y₀)
      (1 - xi) * h (WithLp.toLp 2 ![x₀, y]) + xi * h (WithLp.toLp 2 ![x_f, y]) +
        (1 - eta) * h (WithLp.toLp 2 ![x, y₀]) + eta * h (WithLp.toLp 2 ![x, y_f]) -
        (1 - xi) * (1 - eta) * h (WithLp.toLp 2 ![x₀, y₀]) -
        xi * (1 - eta) * h (WithLp.toLp 2 ![x_f, y₀]) -
        (1 - xi) * eta * h (WithLp.toLp 2 ![x₀, y_f]) -
        xi * eta * h (WithLp.toLp 2 ![x_f, y_f]) :=
  rfl

/-- `coonsPatch2D x₀ x_f y₀ y_f` is a pointwise linear operator (`IsLinearDiffOp`). -/
theorem isLinearDiffOp_coonsPatch2D (x₀ x_f y₀ y_f : ℝ) :
    IsLinearDiffOp (coonsPatch2D x₀ x_f y₀ y_f) := by
  refine ⟨fun u v p ↦ ?_, fun c u p ↦ ?_⟩
  · simp only [coonsPatch2D_apply, Pi.add_apply]; ring
  · simp only [coonsPatch2D_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma toLp_vec2_eq_smul_add_smul (a b : ℝ) :
    (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single (0 : Fin 2) 1 + b • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i
  fin_cases i <;> simp

private lemma toLp_vec2_self (p : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 ![p 0, p 1] = p := by
  ext i
  fin_cases i <;> rfl

/-- `coonsPatch2D x₀ x_f y₀ y_f` preserves `ContDiff ℝ k` regularity for every `k : WithTop ℕ∞`.
-/
theorem contDiff_coonsPatch2D (x₀ x_f y₀ y_f : ℝ) {k : WithTop ℕ∞}
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : ContDiff ℝ k h) :
    ContDiff ℝ k (coonsPatch2D x₀ x_f y₀ y_f h) := by
  have hp0 : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := (coordProj2 0).contDiff
  have hp1 : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := (coordProj2 1).contDiff
  have hxi : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0 - x₀) / (x_f - x₀)) :=
    (hp0.sub contDiff_const).div_const (x_f - x₀)
  have heta : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 1 - y₀) / (y_f - y₀)) :=
    (hp1.sub contDiff_const).div_const (y_f - y₀)
  have h1xi : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p 0 - x₀) / (x_f - x₀)) :=
    contDiff_const.sub hxi
  have h1eta : ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin 2) ↦ 1 - (p 1 - y₀) / (y_f - y₀)) :=
    contDiff_const.sub heta
  have h_edge : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ),
      ContDiff ℝ k f₁ → ContDiff ℝ k f₂ →
      ContDiff ℝ k (fun p ↦ h (WithLp.toLp 2 ![f₁ p, f₂ p])) := fun f₁ f₂ hf₁ hf₂ ↦ by
    have hfun_edge : (fun p ↦ h (WithLp.toLp 2 ![f₁ p, f₂ p])) =
        fun p ↦ h (f₁ p • EuclideanSpace.single (0 : Fin 2) 1 +
          f₂ p • EuclideanSpace.single (1 : Fin 2) 1) := by
      ext p; rw [toLp_vec2_eq_smul_add_smul]
    rw [hfun_edge]
    exact hh.comp ((hf₁.smul contDiff_const).add (hf₂.smul contDiff_const))
  have hp0y := h_edge (fun _ ↦ x₀) (fun p ↦ p 1) contDiff_const hp1
  have hp1y := h_edge (fun _ ↦ x_f) (fun p ↦ p 1) contDiff_const hp1
  have hpx0 := h_edge (fun p ↦ p 0) (fun _ ↦ y₀) hp0 contDiff_const
  have hpx1 := h_edge (fun p ↦ p 0) (fun _ ↦ y_f) hp0 contDiff_const
  have hfun : coonsPatch2D x₀ x_f y₀ y_f h = fun p ↦
      (1 - (p 0 - x₀) / (x_f - x₀)) * h (WithLp.toLp 2 ![x₀, p 1]) +
        ((p 0 - x₀) / (x_f - x₀)) * h (WithLp.toLp 2 ![x_f, p 1]) +
        (1 - (p 1 - y₀) / (y_f - y₀)) * h (WithLp.toLp 2 ![p 0, y₀]) +
        ((p 1 - y₀) / (y_f - y₀)) * h (WithLp.toLp 2 ![p 0, y_f]) -
        (1 - (p 0 - x₀) / (x_f - x₀)) * (1 - (p 1 - y₀) / (y_f - y₀)) *
          h (WithLp.toLp 2 ![x₀, y₀]) -
        ((p 0 - x₀) / (x_f - x₀)) * (1 - (p 1 - y₀) / (y_f - y₀)) *
          h (WithLp.toLp 2 ![x_f, y₀]) -
        (1 - (p 0 - x₀) / (x_f - x₀)) * ((p 1 - y₀) / (y_f - y₀)) *
          h (WithLp.toLp 2 ![x₀, y_f]) -
        ((p 0 - x₀) / (x_f - x₀)) * ((p 1 - y₀) / (y_f - y₀)) *
          h (WithLp.toLp 2 ![x_f, y_f]) := by
    ext p; exact coonsPatch2D_apply x₀ x_f y₀ y_f h p
  rw [hfun]
  exact (((((((h1xi.mul hp0y).add (hxi.mul hp1y)).add (h1eta.mul hpx0)).add
    (heta.mul hpx1)).sub ((h1xi.mul h1eta).mul contDiff_const)).sub
    ((hxi.mul h1eta).mul contDiff_const)).sub
    ((h1xi.mul heta).mul contDiff_const)).sub
    ((hxi.mul heta).mul contDiff_const)

/-- Boundary of the 2D axis-aligned rectangle `[x₀, x_f] × [y₀, y_f]`. -/
def rectBoundary (x₀ x_f y₀ y_f : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ((p 0 = x₀ ∨ p 0 = x_f) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y_f) ∨
       ((p 1 = y₀ ∨ p 1 = y_f) ∧ x₀ ≤ p 0 ∧ p 0 ≤ x_f)}

/-- Definitional unfolding of `rectBoundary`. -/
theorem rectBoundary_def (x₀ x_f y₀ y_f : ℝ) :
    rectBoundary x₀ x_f y₀ y_f =
      {p | ((p 0 = x₀ ∨ p 0 = x_f) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y_f) ∨
           ((p 1 = y₀ ∨ p 1 = y_f) ∧ x₀ ≤ p 0 ∧ p 0 ≤ x_f)} :=
  rfl

/-- Membership characterization for `rectBoundary`. -/
@[simp, grind =]
theorem mem_rectBoundary_iff (x₀ x_f y₀ y_f : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ rectBoundary x₀ x_f y₀ y_f ↔
      ((p 0 = x₀ ∨ p 0 = x_f) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y_f) ∨
      ((p 1 = y₀ ∨ p 1 = y_f) ∧ x₀ ≤ p 0 ∧ p 0 ≤ x_f) :=
  Iff.rfl

/-- **Exact boundary reproduction of 2D Coons' patch transfinite interpolation**:
whenever `x₀ < x_f` and `y₀ < y_f`, for EVERY function `h : EuclideanSpace ℝ (Fin 2) → ℝ` and
EVERY point `p` on the boundary of `[x₀, x_f] × [y₀, y_f]`,
`coonsPatch2D x₀ x_f y₀ y_f h p = h p`. -/
theorem coonsPatch2D_eq_on_boundary {x₀ x_f y₀ y_f : ℝ} (hx : x₀ < x_f) (hy : y₀ < y_f)
    (h : EuclideanSpace ℝ (Fin 2) → ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ((p 0 = x₀ ∨ p 0 = x_f) ∧ y₀ ≤ p 1 ∧ p 1 ≤ y_f) ∨
          ((p 1 = y₀ ∨ p 1 = y_f) ∧ x₀ ≤ p 0 ∧ p 0 ≤ x_f)) :
    coonsPatch2D x₀ x_f y₀ y_f h p = h p := by
  have hxne : x_f - x₀ ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hyne : y_f - y₀ ≠ 0 := sub_ne_zero.mpr hy.ne'
  rw [coonsPatch2D_apply]
  dsimp only
  conv_rhs => rw [← toLp_vec2_self p]
  rcases hp with ⟨hp0 | hp0, _, _⟩ | ⟨hp1 | hp1, _, _⟩
  · have hxi : (p 0 - x₀) / (x_f - x₀) = 0 := by simp [hp0]
    rw [hxi, hp0]; ring
  · have hxi : (p 0 - x₀) / (x_f - x₀) = 1 := by rw [hp0, div_self hxne]
    rw [hxi, hp0]; ring
  · have heta : (p 1 - y₀) / (y_f - y₀) = 0 := by simp [hp1]
    rw [heta, hp1]; ring
  · have heta : (p 1 - y₀) / (y_f - y₀) = 1 := by rw [hp1, div_self hyne]
    rw [heta, hp1]; ring

/-- Concrete 2D XTFC ansatz on the rectangle `[x₀, x_f] × [y₀, y_f]` using `Real.tanh` hidden-layer
activation and Coons' patch transfinite interpolation of Dirichlet boundary data `g`. -/
noncomputable def xtfcRectangleDirichlet {L : ℕ} (x₀ x_f y₀ y_f : ℝ)
    (inputWeight : Fin L → EuclideanSpace ℝ (Fin 2)) (bias : Fin L → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : XtfcAnsatz 2 L where
  elm := ⟨inputWeight, bias, Real.tanh⟩
  uB := coonsPatch2D x₀ x_f y₀ y_f g
  interp := coonsPatch2D x₀ x_f y₀ y_f

/-- Definitional unfolding of `xtfcRectangleDirichlet`. -/
theorem xtfcRectangleDirichlet_def {L : ℕ} (x₀ x_f y₀ y_f : ℝ)
    (inputWeight : Fin L → EuclideanSpace ℝ (Fin 2)) (bias : Fin L → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g =
      ⟨⟨inputWeight, bias, Real.tanh⟩,
        coonsPatch2D x₀ x_f y₀ y_f g, coonsPatch2D x₀ x_f y₀ y_f⟩ :=
  rfl

/-- **Exact Dirichlet boundary satisfaction on `[x₀, x_f] × [y₀, y_f]`**: for every `beta ∈ ℝ^L`
and every `p` on the rectangle boundary, `xtfcRectangleDirichlet` satisfies `ũ(p) = g(p)`
identically without boundary penalty terms. -/
theorem xtfcRectangleDirichlet_dirichlet_eq {L : ℕ} {x₀ x_f y₀ y_f : ℝ}
    (hx : x₀ < x_f) (hy : y₀ < y_f)
    (inputWeight : Fin L → EuclideanSpace ℝ (Fin 2)) (bias : Fin L → ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (beta : EuclideanSpace ℝ (Fin L))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ rectBoundary x₀ x_f y₀ y_f) :
    (xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g).eval beta p = g p := by
  let xtfc := xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g
  exact xtfc.bc_eq_of_interp (bcOp := fun u x ↦ u x) isLinearDiffOp_id
    (fun q hq ↦ coonsPatch2D_eq_on_boundary hx hy g ((mem_rectBoundary_iff _ _ _ _ q).mp hq))
    (fun j q hq ↦ coonsPatch2D_eq_on_boundary hx hy (xtfc.elm.basisFn j)
      ((mem_rectBoundary_iff _ _ _ _ q).mp hq))
    beta hp

/-- Regularity preservation for `xtfcRectangleDirichlet`: whenever `g` is `ContDiff ℝ k`, the
XTFC realization `(xtfcRectangleDirichlet ...).eval beta` is `ContDiff ℝ k` for every `beta`. -/
theorem xtfcRectangleDirichlet_contDiff {L : ℕ} (x₀ x_f y₀ y_f : ℝ)
    (inputWeight : Fin L → EuclideanSpace ℝ (Fin 2)) (bias : Fin L → ℝ)
    {k : WithTop ℕ∞} {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ k g)
    (beta : EuclideanSpace ℝ (Fin L)) :
    ContDiff ℝ k ((xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g).eval beta) := by
  let xtfc := xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g
  change ContDiff ℝ k (xtfc.eval beta)
  rw [xtfc.eval_def beta, xtfc.uI_def beta]
  refine (ContDiff.sum fun j _ ↦ contDiff_const.mul ?_).add (contDiff_coonsPatch2D x₀ x_f y₀ y_f hg)
  rw [xtfc.modBasis_def j]
  have hbj : ContDiff ℝ k (xtfc.elm.basisFn j) := xtfc.elm.contDiff_basisFn_tanh rfl j
  exact hbj.sub (contDiff_coonsPatch2D x₀ x_f y₀ y_f hbj)

/-- For the 2D Poisson Dirichlet problem `Δ u = f` in `(x₀, x_f) × (y₀, y_f)`, `u = g` on `∂Ω` with
`C²` boundary data `g`, the pseudoinverse weights of `xtfcRectangleDirichlet` minimize the discrete
interior Laplacian residual while satisfying the Dirichlet boundary condition identically. -/
theorem xtfcRectangleDirichlet_poisson_isMinOn {N_I L : ℕ}
    {x₀ x_f y₀ y_f : ℝ} (hx : x₀ < x_f) (hy : y₀ < y_f)
    (inputWeight : Fin L → EuclideanSpace ℝ (Fin 2)) (bias : Fin L → ℝ)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 2 g)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (ptsI : Fin N_I → EuclideanSpace ℝ (Fin 2)) :
    let xtfc := xtfcRectangleDirichlet x₀ x_f y₀ y_f inputWeight bias g
    let lapOp : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun u x ↦ Δ u x
    let betaStar := (xtfc.collocMatrix lapOp ptsI).pinv.toEuclideanLin
      (xtfc.collocRhs lapOp f ptsI)
    IsMinOn (fun beta : EuclideanSpace ℝ (Fin L) ↦
        ∑ i : Fin N_I, (Δ (xtfc.eval beta) (ptsI i) - f (ptsI i)) ^ 2) Set.univ betaStar ∧
      ∀ p ∈ rectBoundary x₀ x_f y₀ y_f, xtfc.eval betaStar p = g p := by
  intro xtfc lapOp betaStar
  refine ⟨xtfc.isMinOn_collocResidual_pinv_on (isLinearDiffOpOn_laplacian le_rfl)
    (mem_contDiffSubmodule_iff.mpr (contDiff_coonsPatch2D x₀ x_f y₀ y_f hg))
    (fun j ↦ mem_contDiffSubmodule_iff.mpr (xtfc.elm.contDiff_basisFn_tanh rfl j))
    (fun j ↦ mem_contDiffSubmodule_iff.mpr
      (contDiff_coonsPatch2D x₀ x_f y₀ y_f (xtfc.elm.contDiff_basisFn_tanh rfl j)))
    f ptsI, fun p hp ↦ xtfcRectangleDirichlet_dirichlet_eq hx hy inputWeight bias g betaStar hp⟩

end CoonsPatch

end Papers.arxiv_2503_19185
