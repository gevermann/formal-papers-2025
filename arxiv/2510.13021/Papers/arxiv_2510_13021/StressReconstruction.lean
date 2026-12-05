module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Marazzato, Shankar Venkataramani,
   "Computation of stresses in jammed packings modeled with Tresca friction", arXiv:2510.13021,
   https://arxiv.org/abs/2510.13021. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13021.CellTriangulation

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Local $\mathbb{RT}_0$ $H(\mathrm{div}; c)^2$ Space, Conformity, and Edge-Flux Coordinates

This module formalizes the continuum $H(\mathrm{div}; c)^2$ space, $\mathbb{RT}_0(\mathcal{M}_c)^2$
conforming finite-element space, distributional Gauss–Green conformity, and explicit edge-flux
basis equivalences on a convex polygonal cell $c \in \mathcal{M}$ from Section 3.1 of Frédéric
Marazzato and Shankar Venkataramani, *Computation of stresses in jammed packings modeled with
Tresca friction* (`arXiv:2510.13021`), in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2510_13021.HasWeakRowDivOnCell`,
  `Papers.arxiv_2510_13021.MemHDivCell`,
  `Papers.arxiv_2510_13021.hDivCellNormSq`,
  `Papers.arxiv_2510_13021.hDivCellNorm`,
  `Papers.arxiv_2510_13021.BrokenCellRT0`,
  `Papers.arxiv_2510_13021.evalCellRT0`,
  `Papers.arxiv_2510_13021.divCellRT0`,
  `Papers.arxiv_2510_13021.CellRT0Space`,
  `Papers.arxiv_2510_13021.hasWeakRowDivOnCell_of_mem_cellRT0Space`,
  `Papers.arxiv_2510_13021.CellRT0ZeroSpace`,
  `Papers.arxiv_2510_13021.cellRT0DirichletSet`.

## Source correspondence

* `arxiv.tex`, Section 3 (`\label{sec:reconstruction}`, lines
  523–546): $H(\mathrm{div}; c)^2$ norm and $\mathbb{RT}_0(\mathcal{M}_c)^2$ spaces
  $\mathfrak{V}$, $\mathfrak{V}_0$, and $\mathfrak{V}_D$.

## Formalization Notes

None in the definition of $H(\mathrm{div}; c)^2$ or the edge-flux parametrization of
$\mathbb{RT}_0(\mathcal{M}_c)^2$; see `README.md#formalization-notes` for Proposition 8.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_13021

open EuclideanGeometry FiniteElement MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 2. Continuum $H(\mathrm{div}; c)^2$ Space, $\mathbb{RT}_0(\mathcal{M}_c)^2$ Conformity, and
Edge-Flux Coordinates -/

section CellRT0Conformity

variable {n : ℕ}

/-- Distributional row-wise divergence relation $\mathrm{div}(\sigma) = d\sigma$ in $L^2(c)^2$ on a
polygonal cell `poly`: both `σ` and `dσ` belong to $L^2(c)$, and for every smooth compactly
supported test vector field `φ : 𝓓(int(c), ℝ²)`,
$\sum_{r} \int_c D\varphi_r(x)(\sigma_{r,\cdot}(x))
  = - \int_c \langle d\sigma(x), \varphi(x) \rangle$. -/
def HasWeakRowDivOnCell (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  MemLp σ 2 (volume.restrict (poly.hull ℝ)) ∧
    MemLp dσ 2 (volume.restrict (poly.hull ℝ)) ∧
    ∀ φ : 𝓓(⟨interior (poly.hull ℝ), isOpen_interior⟩, EuclideanSpace ℝ (Fin 2)),
      ∑ r : Fin 2, ∫ x in poly.hull ℝ,
        fderiv ℝ (fun y ↦ (φ y).ofLp r) x (WithLp.toLp 2 (fun col ↦ σ x r col)) =
      -∫ x in poly.hull ℝ, ⟪dσ x, φ x⟫_ℝ

/-- Definitional unfolding of `HasWeakRowDivOnCell`. -/
theorem hasWeakRowDivOnCell_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    HasWeakRowDivOnCell poly σ dσ ↔
      MemLp σ 2 (volume.restrict (poly.hull ℝ)) ∧
        MemLp dσ 2 (volume.restrict (poly.hull ℝ)) ∧
        ∀ φ : 𝓓(⟨interior (poly.hull ℝ), isOpen_interior⟩, EuclideanSpace ℝ (Fin 2)),
          ∑ r : Fin 2, ∫ x in poly.hull ℝ,
            fderiv ℝ (fun y ↦ (φ y).ofLp r) x (WithLp.toLp 2 (fun col ↦ σ x r col)) =
          -∫ x in poly.hull ℝ, ⟪dσ x, φ x⟫_ℝ := Iff.rfl

/-- Membership in the continuum cell stress space $H(\mathrm{div}; c)^2$: existence of a weak
row-wise divergence in $L^2(c)^2$. -/
def MemHDivCell (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ dσ, HasWeakRowDivOnCell poly σ dσ

/-- Definitional unfolding of `MemHDivCell`. -/
@[simp, grind =]
theorem memHDivCell_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ} :
    MemHDivCell poly σ ↔ ∃ dσ, HasWeakRowDivOnCell poly σ dσ := Iff.rfl

/-- Squared $H(\mathrm{div}; c)^2$ norm
$\|\sigma\|_{H(\mathrm{div}; c)}^2 = \int_c \|\sigma\|^2 + \int_c \|d\sigma\|^2$. -/
def hDivCellNormSq (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ x in poly.hull ℝ, ‖σ x‖ ^ 2) + (∫ x in poly.hull ℝ, ‖dσ x‖ ^ 2)

/-- Definitional unfolding of `hDivCellNormSq`. -/
theorem hDivCellNormSq_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    hDivCellNormSq poly σ dσ =
      (∫ x in poly.hull ℝ, ‖σ x‖ ^ 2) + (∫ x in poly.hull ℝ, ‖dσ x‖ ^ 2) := rfl

/-- Continuum $H(\mathrm{div}; c)^2$ norm:
$\sqrt{\|\sigma\|_{L^2(c)}^2 + \|d\sigma\|_{L^2(c)}^2}$. -/
def hDivCellNorm (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (hDivCellNormSq poly σ dσ)

/-- Definitional unfolding of `hDivCellNorm`. -/
theorem hDivCellNorm_def (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    hDivCellNorm poly σ dσ = Real.sqrt (hDivCellNormSq poly σ dσ) := rfl

/-- Nonnegativity of `hDivCellNormSq`. -/
theorem hDivCellNormSq_nonneg (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ hDivCellNormSq poly σ dσ :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Nonnegativity of `hDivCellNorm`. -/
theorem hDivCellNorm_nonneg (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ hDivCellNorm poly σ dσ := Real.sqrt_nonneg _

/-- Broken lowest-order matrix Raviart–Thomas space $\prod_{i \in \mathrm{Fin}\,n}
\mathbb{RT}_0(T_i)^2$ of dimension $6n$ on the fan triangulation $\mathcal{M}_c$. -/
abbrev BrokenCellRT0 (n : ℕ) : Type := Fin n → LocalMatrixRT0 2

private def brokenCellRT0BasisEquiv (n : ℕ) :
    BrokenCellRT0 n ≃ₗ[ℝ] (Fin n → (Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ))) where
  toFun τ i := ((τ i).constPart, (τ i).linearCoeff)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p i := ⟨(p i).1, (p i).2⟩
  left_inv τ := by ext i r c <;> rfl
  right_inv p := by ext i <;> rfl

/-- The broken cell $\mathbb{RT}_0$ space `BrokenCellRT0 n` is finite-dimensional over `ℝ`. -/
instance finiteDimensional_brokenCellRT0 (n : ℕ) :
    FiniteDimensional ℝ (BrokenCellRT0 n) :=
  Module.Finite.equiv (brokenCellRT0BasisEquiv n).symm

/-- Exact dimension formula `finrank ℝ (BrokenCellRT0 n) = 6 * n`. -/
theorem finrank_brokenCellRT0 (n : ℕ) :
    Module.finrank ℝ (BrokenCellRT0 n) = 6 * n := by
  rw [(brokenCellRT0BasisEquiv n).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_prod, Module.finrank_matrix, Fintype.card_fin, finrank_self, mul_one,
    Module.finrank_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

/-- Pointwise evaluation on $\mathbb{R}^2$ of a broken $\mathbb{RT}_0$ stress field `τ` on the fan
triangulation $\mathcal{M}_c$ (selecting the unique open triangle interior on the full-measure
union of open triangles, and zero on overlaps/complement). -/
def evalCellRT0 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : BrokenCellRT0 n) (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  by
    classical
    exact if hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior then
      (τ hx.choose).eval (simplexBarycenter (fanCellTriangle hpoly hxc hx.choose)) x
    else 0

/-- Piecewise constant row-wise divergence on $\mathbb{R}^2$ of a broken $\mathbb{RT}_0$ stress
field `τ` on $\mathcal{M}_c$. -/
def divCellRT0 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : BrokenCellRT0 n) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  by
    classical
    exact if hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior then
      WithLp.toLp 2 (τ hx.choose).rowDiv
    else 0

/-- Open interiors of distinct fan triangles in $\mathcal{M}_c$ are disjoint. -/
theorem disjoint_interior_fanCellTriangle {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (interior (fanCellTriangle hpoly hxc i).closedInterior)
      (interior (fanCellTriangle hpoly hxc j).closedInterior) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨x, hxi, hxj⟩ := nonempty_iff_ne_empty.mpr hne
  have hopen : IsOpen (interior (fanCellTriangle hpoly hxc i).closedInterior ∩
      interior (fanCellTriangle hpoly hxc j).closedInterior) :=
    isOpen_interior.inter isOpen_interior
  have hpos : 0 < volume (interior (fanCellTriangle hpoly hxc i).closedInterior ∩
      interior (fanCellTriangle hpoly hxc j).closedInterior) :=
    hopen.measure_pos volume ⟨x, hxi, hxj⟩
  have hzero : volume (interior (fanCellTriangle hpoly hxc i).closedInterior ∩
      interior (fanCellTriangle hpoly hxc j).closedInterior) = 0 :=
    measure_mono_null (inter_subset_inter interior_subset interior_subset)
      (volume_inter_fanCellTriangle_closedInterior_eq_zero hpoly hxc hij)
  exact hpos.ne' hzero

/-- Exact evaluation of `evalCellRT0` on `interior (fanCellTriangle hpoly hxc i).closedInterior`. -/
theorem evalCellRT0_of_mem_interior {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : BrokenCellRT0 n) {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    evalCellRT0 hpoly hxc τ x =
      (τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) x := by
  classical
  rw [evalCellRT0]
  split_ifs with hex
  · have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hne)
        hex.choose_spec hx
    rw [heq]
  · exact (hex ⟨i, hx⟩).elim

/-- Exact evaluation of `divCellRT0` on `interior (fanCellTriangle hpoly hxc i).closedInterior`. -/
theorem divCellRT0_of_mem_interior {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (τ : BrokenCellRT0 n) {i : Fin n} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior) :
    divCellRT0 hpoly hxc τ x = WithLp.toLp 2 (τ i).rowDiv := by
  classical
  rw [divCellRT0]
  split_ifs with hex
  · have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hne)
        hex.choose_spec hx
    rw [heq]
  · exact (hex ⟨i, hx⟩).elim

@[simp]
theorem evalCellRT0_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    evalCellRT0 hpoly hxc (0 : BrokenCellRT0 n) = 0 := by
  ext x r c
  classical
  simp only [evalCellRT0, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> simp

theorem evalCellRT0_add {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₁ τ₂ : BrokenCellRT0 n) :
    evalCellRT0 hpoly hxc (τ₁ + τ₂) = evalCellRT0 hpoly hxc τ₁ + evalCellRT0 hpoly hxc τ₂ := by
  ext x r c
  classical
  simp only [evalCellRT0, Pi.add_apply, Matrix.add_apply]
  split_ifs with hx
  · simp [LocalMatrixRT0.eval_apply, add_mul, add_add_add_comm]
  · simp

theorem evalCellRT0_sub {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₁ τ₂ : BrokenCellRT0 n) :
    evalCellRT0 hpoly hxc (τ₁ - τ₂) = evalCellRT0 hpoly hxc τ₁ - evalCellRT0 hpoly hxc τ₂ := by
  ext x r c
  classical
  simp only [evalCellRT0, Pi.sub_apply, Matrix.sub_apply]
  split_ifs with hx
  · simp [LocalMatrixRT0.eval_apply, sub_mul]; ring
  · simp

theorem evalCellRT0_smul {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (τ : BrokenCellRT0 n) :
    evalCellRT0 hpoly hxc (c • τ) = c • evalCellRT0 hpoly hxc τ := by
  ext x r col
  classical
  simp only [evalCellRT0, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hx
  · simp [LocalMatrixRT0.eval_apply, mul_add, mul_assoc]
  · simp

@[simp]
theorem divCellRT0_zero {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    divCellRT0 hpoly hxc (0 : BrokenCellRT0 n) = 0 := by
  ext x r
  classical
  simp only [divCellRT0, Pi.zero_apply, WithLp.ofLp_zero]
  split_ifs <;> simp

theorem divCellRT0_add {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₁ τ₂ : BrokenCellRT0 n) :
    divCellRT0 hpoly hxc (τ₁ + τ₂) = divCellRT0 hpoly hxc τ₁ + divCellRT0 hpoly hxc τ₂ := by
  ext x r
  classical
  simp only [divCellRT0, Pi.add_apply, WithLp.ofLp_add]
  split_ifs with hx
  · simp [mul_add]
  · simp

theorem divCellRT0_sub {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₁ τ₂ : BrokenCellRT0 n) :
    divCellRT0 hpoly hxc (τ₁ - τ₂) = divCellRT0 hpoly hxc τ₁ - divCellRT0 hpoly hxc τ₂ := by
  ext x r
  classical
  simp only [divCellRT0, Pi.sub_apply, WithLp.ofLp_sub]
  split_ifs with hx
  · simp [mul_sub]
  · simp

theorem divCellRT0_smul {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (c : ℝ) (τ : BrokenCellRT0 n) :
    divCellRT0 hpoly hxc (c • τ) = c • divCellRT0 hpoly hxc τ := by
  ext x r
  classical
  simp only [divCellRT0, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul]
  split_ifs with hx
  · simp [mul_left_comm]
  · simp

private lemma evalCellRT0_eq_sum_indicator {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    evalCellRT0 hpoly hxc τ =
      ∑ i : Fin n, (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
        (fun x ↦ (τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) x) := by
  ext x r c
  classical
  by_cases hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior
  · obtain ⟨i, hxi⟩ := hx
    rw [evalCellRT0_of_mem_interior hpoly hxc τ hxi, Finset.sum_apply]
    change _ = (∑ j : Fin n, (interior (fanCellTriangle hpoly hxc j).closedInterior).indicator
      (fun y ↦ (τ j).eval (simplexBarycenter (fanCellTriangle hpoly hxc j)) y) x) r c
    rw [Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hnot : x ∉ interior (fanCellTriangle hpoly hxc j).closedInterior := fun hxj ↦
            Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hji) hxj hxi
          exact indicator_of_notMem hnot _)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      indicator_of_mem hxi]
  · simp only [evalCellRT0, hx, ↓reduceDIte, Matrix.zero_apply]
    symm
    have hsum0 : (∑ i : Fin n, (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
        (fun y ↦ (τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) y) x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ interior (fanCellTriangle hpoly hxc i).closedInterior := fun hi ↦ hx ⟨i, hi⟩
      exact indicator_of_notMem hnot _
    rw [Finset.sum_apply, hsum0, Matrix.zero_apply]

private lemma divCellRT0_eq_sum_indicator {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    divCellRT0 hpoly hxc τ =
      ∑ i : Fin n, (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
        (fun _ ↦ WithLp.toLp 2 (τ i).rowDiv) := by
  ext x r
  classical
  by_cases hx : ∃ i : Fin n, x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior
  · obtain ⟨i, hxi⟩ := hx
    rw [divCellRT0_of_mem_interior hpoly hxc τ hxi, Finset.sum_apply,
      Finset.sum_eq_single i
        (fun j _ hji ↦ by
          have hnot : x ∉ interior (fanCellTriangle hpoly hxc j).closedInterior := fun hxj ↦
            Set.disjoint_left.mp (disjoint_interior_fanCellTriangle hpoly hxc hji) hxj hxi
          exact indicator_of_notMem hnot _)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      indicator_of_mem hxi]
  · simp only [divCellRT0, hx, ↓reduceDIte, WithLp.ofLp_zero, Pi.zero_apply]
    symm
    have hsum0 : (∑ i : Fin n, (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
        (fun _ ↦ WithLp.toLp 2 (τ i).rowDiv) x) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : x ∉ interior (fanCellTriangle hpoly hxc i).closedInterior := fun hi ↦ hx ⟨i, hi⟩
      exact indicator_of_notMem hnot _
    rw [Finset.sum_apply, hsum0, WithLp.ofLp_zero, Pi.zero_apply]

private lemma memLp_evalCellRT0 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    MemLp (evalCellRT0 hpoly hxc τ) 2 (volume.restrict (poly.hull ℝ)) := by
  have : Fact (volume (poly.hull ℝ) < ⊤) := ⟨poly.isCompact_hull.measure_lt_top⟩
  have hsum := memLp_finset_sum_aux (μ := volume.restrict (poly.hull ℝ)) (p := 2) Finset.univ
    (f := fun (i : Fin n) x ↦ (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
      (fun y ↦ (τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) y) x) fun i _ ↦ ?_
  · have heq : evalCellRT0 hpoly hxc τ = fun x ↦ ∑ i : Fin n,
        (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
          (fun y ↦ (τ i).eval (simplexBarycenter (fanCellTriangle hpoly hxc i)) y) x := by
      rw [evalCellRT0_eq_sum_indicator]; ext x r c; simp [Finset.sum_apply]
    rwa [heq]
  · let T := fanCellTriangle hpoly hxc i
    let f : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x ↦ (τ i).eval (simplexBarycenter T) x
    have hf_cont : Continuous f := by
      change Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Matrix.of fun r c ↦ (τ i).constPart r c +
          (τ i).linearCoeff r * (y.ofLp c - (simplexBarycenter T).ofLp c))
      refine continuous_pi fun r ↦ continuous_pi fun c ↦ ?_
      have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp c) :=
        (EuclideanSpace.proj (𝕜 := ℝ) c).continuous
      exact continuous_const.add (continuous_const.mul (hcoord.sub continuous_const))
    obtain ⟨M, hM⟩ :=
      (isCompact_closedInterior T).exists_bound_of_continuousOn hf_cont.continuousOn
    have hsm : StronglyMeasurable ((interior T.closedInterior).indicator f) := by
      have hf_sm : StronglyMeasurable f := by
        let Mfun : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
          fun r c x ↦ Matrix.single r c (f x r c)
        have h_sum : f = fun x ↦ ∑ r : Fin 2, ∑ c : Fin 2, Mfun r c x := by
          ext x r c
          simp only [Matrix.sum_apply, Mfun, Fin.sum_univ_two]
          fin_cases r <;> fin_cases c <;> simp
        have h_term : ∀ r c : Fin 2, StronglyMeasurable (Mfun r c) := fun r c ↦ by
          have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ f y r c) := by
            have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp c) :=
              (EuclideanSpace.proj (𝕜 := ℝ) c).continuous
            change Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
              (τ i).constPart r c +
                (τ i).linearCoeff r * (y.ofLp c - (simplexBarycenter T).ofLp c))
            exact continuous_const.add (continuous_const.mul (hcoord.sub continuous_const))
          let L : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.single r c t
          have hL : Continuous L := by
            refine continuous_pi fun r' ↦ continuous_pi fun c' ↦ ?_
            by_cases h : r' = r ∧ c' = c
            · have heq : (fun a ↦ L a r' c') = id := by
                ext a; simp [L, h.1.symm, h.2.symm]
              rw [heq]; exact continuous_id
            · have heq : (fun a ↦ L a r' c') = fun _ ↦ 0 := by
                ext a
                simp only [L, Matrix.single_apply]
                split_ifs with h1
                · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h
                · rfl
              rw [heq]; exact continuous_const
          exact hL.comp_stronglyMeasurable hc.stronglyMeasurable
        rw [h_sum]
        have h1 : ∀ r : Fin 2, StronglyMeasurable (fun x ↦ ∑ c : Fin 2, Mfun r c x) := fun r ↦ by
          have hs : (fun x ↦ ∑ c : Fin 2, Mfun r c x) = ∑ c : Fin 2, Mfun r c := by
            ext x; simp [Finset.sum_apply]
          rw [hs]
          exact Finset.stronglyMeasurable_sum Finset.univ fun c _ ↦ h_term r c
        have hs2 : (fun x ↦ ∑ r : Fin 2, ∑ c : Fin 2, Mfun r c x) =
            ∑ r : Fin 2, (fun x ↦ ∑ c : Fin 2, Mfun r c x) := by
          ext x; simp [Finset.sum_apply]
        rw [hs2]
        exact Finset.stronglyMeasurable_sum Finset.univ fun r _ ↦ h1 r
      exact hf_sm.indicator isOpen_interior.measurableSet
    refine MemLp.of_bound hsm.aestronglyMeasurable (max M 0)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ interior T.closedInterior
    · rw [indicator_of_mem hx]
      exact (hM x (interior_subset hx)).trans (le_max_left M 0)
    · rw [indicator_of_notMem hx, norm_zero]
      exact le_max_right M 0

private lemma memLp_divCellRT0 {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    MemLp (divCellRT0 hpoly hxc τ) 2 (volume.restrict (poly.hull ℝ)) := by
  have : Fact (volume (poly.hull ℝ) < ⊤) := ⟨poly.isCompact_hull.measure_lt_top⟩
  have hsum := memLp_finset_sum_aux (μ := volume.restrict (poly.hull ℝ)) (p := 2) Finset.univ
    (f := fun (i : Fin n) x ↦ (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
      (fun _ ↦ WithLp.toLp 2 (τ i).rowDiv) x) fun i _ ↦ ?_
  · have heq : divCellRT0 hpoly hxc τ = fun x ↦ ∑ i : Fin n,
        (interior (fanCellTriangle hpoly hxc i).closedInterior).indicator
          (fun _ ↦ WithLp.toLp 2 (τ i).rowDiv) x := by
      rw [divCellRT0_eq_sum_indicator]; ext x r; simp [Finset.sum_apply]
    rwa [heq]
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (τ i).rowDiv
    have hsm : StronglyMeasurable
        ((interior (fanCellTriangle hpoly hxc i).closedInterior).indicator fun _ ↦ v) :=
      stronglyMeasurable_const.indicator isOpen_interior.measurableSet
    refine MemLp.of_bound hsm.aestronglyMeasurable ‖v‖ (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ interior (fanCellTriangle hpoly hxc i).closedInterior
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

/-- The $H(\mathrm{div}; c)^2$-conforming subspace $\mathfrak{V} := \mathbb{RT}_0(\mathcal{M}_c)^2$
of `BrokenCellRT0 n`: normal traces match across every interior radial edge `[xc, poly k]`. -/
def CellRT0Space {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : Submodule ℝ (BrokenCellRT0 n) where
  carrier := {τ : BrokenCellRT0 n | ∀ i : Fin n,
    (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (midpoint ℝ xc (poly (finRotate n i)))
      (radialEdgeUnitNormal poly xc (finRotate n i)) =
    (τ (finRotate n i)).normalTrace
      (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i)))
      (midpoint ℝ xc (poly (finRotate n i)))
      (radialEdgeUnitNormal poly xc (finRotate n i))}
  add_mem' {τ₁ τ₂} h₁ h₂ i := by
    ext r
    have e1 := congrFun (h₁ i) r
    have e2 := congrFun (h₂ i) r
    simp only [Pi.add_apply, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.add_constPart,
      LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec] at e1 e2 ⊢
    linarith
  zero_mem' i := by
    ext r
    simp [LocalMatrixRT0.normalTrace_apply]
  smul_mem' c {τ} h i := by
    ext r
    have e := congrFun (h i) r
    simp only [Pi.smul_apply, LocalMatrixRT0.normalTrace_apply, LocalMatrixRT0.smul_constPart,
      LocalMatrixRT0.smul_linearCoeff, Matrix.smul_mulVec, smul_eq_mul] at e ⊢
    calc
      c * ((τ i).constPart.mulVec (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r) +
          (∑ x : Fin 2, ((midpoint ℝ xc (poly (finRotate n i))).ofLp x -
              (simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp x) *
            (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp x) *
            (c * (τ i).linearCoeff r)
        = c * (((τ i).constPart.mulVec (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r) +
            (∑ x : Fin 2, ((midpoint ℝ xc (poly (finRotate n i))).ofLp x -
                (simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp x) *
              (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp x) *
              (τ i).linearCoeff r) := by ring
      _ = c * (((τ (finRotate n i)).constPart.mulVec
              (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r) +
            (∑ x : Fin 2, ((midpoint ℝ xc (poly (finRotate n i))).ofLp x -
                (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i))).ofLp x) *
              (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp x) *
              (τ (finRotate n i)).linearCoeff r) := by rw [e]
      _ = c * ((τ (finRotate n i)).constPart.mulVec
              (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r) +
            (∑ x : Fin 2, ((midpoint ℝ xc (poly (finRotate n i))).ofLp x -
                (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i))).ofLp x) *
              (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp x) *
              (c * (τ (finRotate n i)).linearCoeff r) := by ring

/-- Membership characterization for `CellRT0Space`. -/
@[simp, grind =]
theorem mem_cellRT0Space_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    τ ∈ CellRT0Space hpoly hxc ↔ ∀ i : Fin n,
      (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) =
      (τ (finRotate n i)).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i)))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) := by
  rfl

/-- Homogeneous subspace $\mathfrak{V}_0 \subseteq \mathfrak{V}$ of fields in
$\mathbb{RT}_0(\mathcal{M}_c)^2$ with zero normal traction on all $n$ outer cell boundary edges. -/
def CellRT0ZeroSpace {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) : Submodule ℝ (BrokenCellRT0 n) where
  carrier := {τ : BrokenCellRT0 n | τ ∈ CellRT0Space hpoly hxc ∧ ∀ i : Fin n,
    (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = 0}
  add_mem' {τ₁ τ₂} h₁ h₂ := by
    refine ⟨(CellRT0Space hpoly hxc).add_mem h₁.1 h₂.1, fun i ↦ ?_⟩
    ext r
    have e1 := congrFun (h₁.2 i) r
    have e2 := congrFun (h₂.2 i) r
    simp only [Pi.zero_apply, LocalMatrixRT0.normalTrace_apply, Pi.add_apply,
      LocalMatrixRT0.add_constPart, LocalMatrixRT0.add_linearCoeff, Matrix.add_mulVec] at e1 e2 ⊢
    linarith
  zero_mem' := ⟨(CellRT0Space hpoly hxc).zero_mem, fun i ↦ by
    ext r; simp [LocalMatrixRT0.normalTrace_apply]⟩
  smul_mem' c {τ} h := by
    refine ⟨(CellRT0Space hpoly hxc).smul_mem c h.1, fun i ↦ ?_⟩
    ext r
    have e := congrFun (h.2 i) r
    simp only [Pi.zero_apply, LocalMatrixRT0.normalTrace_apply, Pi.smul_apply,
      LocalMatrixRT0.smul_constPart, LocalMatrixRT0.smul_linearCoeff, Matrix.smul_mulVec,
      smul_eq_mul] at e ⊢
    calc
      c * ((τ i).constPart.mulVec (cellSideOutwardNormal poly i).ofLp r) +
          (∑ x : Fin 2, ((cellSideMidpoint poly i).ofLp x -
              (simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp x) *
            (cellSideOutwardNormal poly i).ofLp x) *
            (c * (τ i).linearCoeff r)
        = c * (((τ i).constPart.mulVec (cellSideOutwardNormal poly i).ofLp r) +
            (∑ x : Fin 2, ((cellSideMidpoint poly i).ofLp x -
                (simplexBarycenter (fanCellTriangle hpoly hxc i)).ofLp x) *
              (cellSideOutwardNormal poly i).ofLp x) *
              (τ i).linearCoeff r) := by ring
      _ = c * 0 := by rw [e]
      _ = 0 := mul_zero c

/-- Membership characterization for `CellRT0ZeroSpace`. -/
@[simp, grind =]
theorem mem_cellRT0ZeroSpace_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ : BrokenCellRT0 n) :
    τ ∈ CellRT0ZeroSpace hpoly hxc ↔
      τ ∈ CellRT0Space hpoly hxc ∧ ∀ i : Fin n,
        (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
          (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = 0 := by
  rfl

/-- Inclusion `CellRT0ZeroSpace hpoly hxc ≤ CellRT0Space hpoly hxc`. -/
theorem cellRT0ZeroSpace_le_cellRT0Space {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) :
    CellRT0ZeroSpace hpoly hxc ≤ CellRT0Space hpoly hxc := fun _ h ↦ h.1

/-- Inhomogeneous Dirichlet traction affine subspace $\mathfrak{V}_D \subseteq \mathfrak{V}$
matching prescribed edge normal tractions `bdryData : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
def cellRT0DirichletSet {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (bdryData : Fin n → EuclideanSpace ℝ (Fin 2)) : Set (BrokenCellRT0 n) :=
  {τ ∈ CellRT0Space hpoly hxc | ∀ i : Fin n,
    (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
      (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = (bdryData i).ofLp}

/-- Membership characterization for `cellRT0DirichletSet`. -/
@[simp, grind =]
theorem mem_cellRT0DirichletSet_iff {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ))
    (bdryData : Fin n → EuclideanSpace ℝ (Fin 2)) (τ : BrokenCellRT0 n) :
    τ ∈ cellRT0DirichletSet hpoly hxc bdryData ↔
      τ ∈ CellRT0Space hpoly hxc ∧ ∀ i : Fin n,
        (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
          (cellSideMidpoint poly i) (cellSideOutwardNormal poly i) = (bdryData i).ofLp :=
  Iff.rfl

private lemma normalTrace_eq_on_simplexFace_one
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₀ : LocalMatrixRT0 2) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ simplexFace (fanCellTriangle hpoly hxc i) 1) :
    τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i)) x
        (radialEdgeUnitNormal poly xc (finRotate n i)) =
      τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) := by
  refine τ₀.normalTrace_eq_of_inner_sub_eq_zero _ _ _ _ ?_
  have hx_seg : x ∈ segment ℝ xc (poly (finRotate n i)) :=
    (simplexFace_one_eq_segment hpoly hxc i) ▸ hx
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx_seg
  have hmid : midpoint ℝ xc (poly (finRotate n i)) =
      (2⁻¹ : ℝ) • xc + (2⁻¹ : ℝ) • poly (finRotate n i) := by
    rw [midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]
  have hdiff : (a • xc + b • poly (finRotate n i)) - midpoint ℝ xc (poly (finRotate n i)) =
      (b - 2⁻¹) • (poly (finRotate n i) - xc) := by
    rw [hmid, show a = 1 - b by linarith]
    module
  rw [hdiff, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
    stdPlaneOrientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_apply_self,
    mul_zero, mul_zero]

private lemma normalTrace_eq_on_simplexFace_two
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) (τ₀ : LocalMatrixRT0 2) (i : Fin n)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ simplexFace (fanCellTriangle hpoly hxc i) 2) :
    τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i)) x
        (-radialEdgeUnitNormal poly xc i) =
      -τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) := by
  have hlin : ∀ z : EuclideanSpace ℝ (Fin 2),
      τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i)) z
          (-radialEdgeUnitNormal poly xc i) =
        -τ₀.normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i)) z
          (radialEdgeUnitNormal poly xc i) := fun z ↦ by
    ext r
    simp only [LocalMatrixRT0.normalTrace_apply, Pi.neg_apply, WithLp.ofLp_neg,
      Matrix.mulVec_neg, mul_neg, Finset.sum_neg_distrib, neg_add_rev]
    ring
  rw [hlin]
  congr 1
  refine τ₀.normalTrace_eq_of_inner_sub_eq_zero _ _ _ _ ?_
  have hx_seg : x ∈ segment ℝ xc (poly i) := (simplexFace_two_eq_segment hpoly hxc i) ▸ hx
  obtain ⟨a, b, -, -, hab, rfl⟩ := hx_seg
  have hmid : midpoint ℝ xc (poly i) = (2⁻¹ : ℝ) • xc + (2⁻¹ : ℝ) • poly i := by
    rw [midpoint_eq_smul_add, smul_add]; simp [invOf_eq_inv]
  have hdiff : (a • xc + b • poly i) - midpoint ℝ xc (poly i) =
      (b - 2⁻¹) • (poly i - xc) := by
    rw [hmid, show a = 1 - b by linarith]
    module
  rw [hdiff, real_inner_smul_left, radialEdgeUnitNormal_def, real_inner_smul_right, real_inner_comm,
    stdPlaneOrientation.inner_rightAngleRotation_left, stdPlaneOrientation.areaForm_apply_self,
    mul_zero, mul_zero]

/-- **$H(\mathrm{div}; c)^2$ Conformity of $\mathbb{RT}_0(\mathcal{M}_c)^2$**: every
normal-continuous field `τ ∈ CellRT0Space hpoly hxc` satisfies `HasWeakRowDivOnCell` with weak
row-wise divergence `divCellRT0 hpoly hxc τ`. -/
theorem hasWeakRowDivOnCell_of_mem_cellRT0Space
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) {τ : BrokenCellRT0 n}
    (hτ : τ ∈ CellRT0Space hpoly hxc) :
    HasWeakRowDivOnCell poly (evalCellRT0 hpoly hxc τ) (divCellRT0 hpoly hxc τ) := by
  have hτ' : ∀ i : Fin n,
      (τ i).normalTrace (simplexBarycenter (fanCellTriangle hpoly hxc i))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) =
      (τ (finRotate n i)).normalTrace
        (simplexBarycenter (fanCellTriangle hpoly hxc (finRotate n i)))
        (midpoint ℝ xc (poly (finRotate n i)))
        (radialEdgeUnitNormal poly xc (finRotate n i)) :=
    (mem_cellRT0Space_iff hpoly hxc τ).mp hτ
  refine ⟨memLp_evalCellRT0 hpoly hxc τ, memLp_divCellRT0 hpoly hxc τ, fun φ ↦ ?_⟩
  let T := fanCellTriangle hpoly hxc
  have hφ_cont : Continuous (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
    φ.continuous
  have hf_int_row : ∀ r : Fin 2, IntegrableOn (fun x ↦
      fderiv ℝ (fun y ↦ (φ y).ofLp r) x
        (WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)))
      (poly.hull ℝ) volume := fun r ↦ by
    have hcomp_c1 : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (φ y).ofLp r) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.of_le (by exact_mod_cast le_top)).comp
        (φ.contDiff.of_le (by exact_mod_cast le_top))
    have hfd_cont : Continuous (fun x ↦ fderiv ℝ (fun y ↦ (φ y).ofLp r) x) :=
      hcomp_c1.continuous_fderiv one_ne_zero
    let g := fun x ↦ fderiv ℝ (fun y ↦ (φ y).ofLp r) x
        (WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col))
    have hsm : StronglyMeasurable g := by
      have hvec_cont : ∀ i : Fin n, Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) y r col)) := fun i ↦ by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun col ↦ ?_)
        have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp col) :=
          (EuclideanSpace.proj (𝕜 := ℝ) col).continuous
        have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (τ i).constPart r col +
              (τ i).linearCoeff r * (y.ofLp col - (simplexBarycenter (T i)).ofLp col)) :=
          continuous_const.add (continuous_const.mul (hcoord.sub continuous_const))
        simpa only [LocalMatrixRT0.eval_apply] using hc
      have hvec_sm : StronglyMeasurable
          (fun x ↦ WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)) := by
        let f_ind : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i ↦
          (interior (T i).closedInterior).indicator
            (fun y ↦ WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) y r col))
        have hsum_sm : StronglyMeasurable (fun x ↦ ∑ i : Fin n, f_ind i x) := by
          have hfi : ∀ i : Fin n, StronglyMeasurable (f_ind i) := fun i ↦
            (hvec_cont i).stronglyMeasurable.indicator isOpen_interior.measurableSet
          have hsum_fn : (fun x ↦ ∑ i : Fin n, f_ind i x) = ∑ i : Fin n, f_ind i := by
            ext x; simp [Finset.sum_apply]
          rw [hsum_fn]
          exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hfi i
        have hfun : (fun x ↦ WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)) =
            fun x ↦ ∑ i : Fin n, f_ind i x := by
          ext x col
          rw [evalCellRT0_eq_sum_indicator]
          simp only [Finset.sum_apply, Matrix.sum_apply]
          have hind : ∀ i : Fin n, (f_ind i x).ofLp col =
              ((interior (T i).closedInterior).indicator
                (fun y ↦ (τ i).eval (simplexBarycenter (T i)) y) x) r col := fun i ↦ by
            by_cases hx : x ∈ interior (T i).closedInterior
            · simp [f_ind, Set.indicator_of_mem hx]
            · simp [f_ind, Set.indicator_of_notMem hx]
          have hsum_lp : (∑ i : Fin n, f_ind i x).ofLp col = ∑ i : Fin n, (f_ind i x).ofLp col := by
            rw [WithLp.ofLp_sum, Finset.sum_apply]
          rw [hsum_lp]
          exact Finset.sum_congr rfl fun i _ ↦ (hind i).symm
        rw [hfun]
        exact hsum_sm
      have heval_cont : Continuous (fun p :
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) × EuclideanSpace ℝ (Fin 2) ↦ p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact heval_cont.comp_stronglyMeasurable (hfd_cont.stronglyMeasurable.prodMk hvec_sm)
    obtain ⟨Mφ, hMφ⟩ :=
      poly.isCompact_hull.exists_bound_of_continuousOn hfd_cont.continuousOn
    have : Fact (volume (poly.hull ℝ) < ⊤) := ⟨poly.isCompact_hull.measure_lt_top⟩
    have hrow_lp : MemLp (fun x ↦ WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col))
        2 (volume.restrict (poly.hull ℝ)) := by
      let f_row : Matrix (Fin 2) (Fin 2) ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun M ↦ WithLp.toLp 2 (fun col ↦ M r col)
      have hf_cont : Continuous f_row :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
          (continuous_pi fun col ↦ (continuous_apply col).comp (continuous_apply r))
      have hf_le : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ‖f_row M‖ ≤ ‖M‖ * 2 := fun M ↦ by
        have hsq : ‖f_row M‖ ^ 2 ≤ (‖M‖ * 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ col : Fin 2, ‖(f_row M).ofLp col‖ ^ 2 ≤ ‖M‖ ^ 2 := fun col ↦ by
            have hle : |M r col| ≤ ‖M‖ := by
              simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm M r col
            simpa only [f_row, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) hle 2
          calc ∑ col : Fin 2, ‖(f_row M).ofLp col‖ ^ 2
              ≤ ∑ _col : Fin 2, ‖M‖ ^ 2 := Finset.sum_le_sum fun col _ ↦ hterm col
            _ = 2 * ‖M‖ ^ 2 := by simp
            _ ≤ (‖M‖ * 2) ^ 2 := by nlinarith [sq_nonneg ‖M‖]
        exact le_of_sq_le_sq hsq (by positivity)
      have hsm_row : AEStronglyMeasurable (fun x ↦ f_row (evalCellRT0 hpoly hxc τ x))
          (volume.restrict (poly.hull ℝ)) :=
        hf_cont.comp_aestronglyMeasurable (memLp_evalCellRT0 hpoly hxc τ).aestronglyMeasurable
      have hbound_lp : MemLp (fun x ↦ ‖evalCellRT0 hpoly hxc τ x‖ * 2) 2
          (volume.restrict (poly.hull ℝ)) :=
        (memLp_evalCellRT0 hpoly hxc τ).norm.mul_const 2
      exact hbound_lp.mono hsm_row (Filter.Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) zero_le_two)] using
          hf_le (evalCellRT0 hpoly hxc τ x))
    have hfd_lp : MemLp (fun x ↦ fderiv ℝ (fun y ↦ (φ y).ofLp r) x) 2
        (volume.restrict (poly.hull ℝ)) :=
      MemLp.of_bound hfd_cont.stronglyMeasurable.aestronglyMeasurable (max Mφ 0)
        (ae_restrict_of_forall_mem poly.isCompact_hull.isClosed.measurableSet fun x hx ↦
          (hMφ x hx).trans (le_max_left Mφ 0))
    have hmul_int : Integrable (fun x ↦ ‖fderiv ℝ (fun y ↦ (φ y).ofLp r) x‖ *
        ‖WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)‖)
        (volume.restrict (poly.hull ℝ)) :=
      (hfd_lp.norm.integrable_mul hrow_lp.norm)
    refine hmul_int.mono hsm.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have h1 : ‖g x‖ ≤ ‖fderiv ℝ (fun y ↦ (φ y).ofLp r) x‖ *
        ‖WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)‖ :=
      (ContinuousLinearMap.le_opNorm _ _)
    have hnn : 0 ≤ ‖fderiv ℝ (fun y ↦ (φ y).ofLp r) x‖ *
        ‖WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using h1
  have hdiv_int : IntegrableOn (fun x ↦ ⟪divCellRT0 hpoly hxc τ x, φ x⟫_ℝ)
      (poly.hull ℝ) volume := by
    have : Fact (volume (poly.hull ℝ) < ⊤) := ⟨poly.isCompact_hull.measure_lt_top⟩
    obtain ⟨Mφ, hMφ⟩ :=
      poly.isCompact_hull.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hφ_lp : MemLp (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (poly.hull ℝ)) :=
      MemLp.of_bound hφ_cont.stronglyMeasurable.aestronglyMeasurable (max Mφ 0)
        (ae_restrict_of_forall_mem poly.isCompact_hull.isClosed.measurableSet fun x hx ↦
          (hMφ x hx).trans (le_max_left Mφ 0))
    have hsm : AEStronglyMeasurable (fun x ↦ ⟪divCellRT0 hpoly hxc τ x, φ x⟫_ℝ)
        (volume.restrict (poly.hull ℝ)) :=
      (continuous_inner (𝕜 := ℝ)).comp_aestronglyMeasurable
        ((memLp_divCellRT0 hpoly hxc τ).aestronglyMeasurable.prodMk hφ_cont.aestronglyMeasurable)
    refine ((memLp_divCellRT0 hpoly hxc τ).norm.integrable_mul hφ_lp.norm).mono hsm
      (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnorm : ‖⟪divCellRT0 hpoly hxc τ x, φ x⟫_ℝ‖ ≤ ‖divCellRT0 hpoly hxc τ x‖ * ‖φ x‖ :=
      abs_real_inner_le_norm _ _
    have hnonneg : 0 ≤ ‖divCellRT0 hpoly hxc τ x‖ * ‖φ x‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hnorm
  have hcell_lhs : ∀ r : Fin 2,
      ∫ x in poly.hull ℝ, fderiv ℝ (fun y ↦ (φ y).ofLp r) x
          (WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col)) =
        ∑ i : Fin n, ∫ x in (T i).closedInterior,
          fderiv ℝ (fun y ↦ (φ y).ofLp r) x
            (WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col)) := fun r ↦ by
    rw [setIntegral_hull_eq_sum_fanCellTriangle hpoly hxc (hf_int_row r)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i)),
      ← setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i))]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    have hev : evalCellRT0 hpoly hxc τ x = (τ i).eval (simplexBarycenter (T i)) x :=
      evalCellRT0_of_mem_interior hpoly hxc τ hx
    rw [hev]
  have hcell_rhs :
      ∫ x in poly.hull ℝ, ⟪divCellRT0 hpoly hxc τ x, φ x⟫_ℝ =
        ∑ i : Fin n, ∫ x in (T i).closedInterior, ⟪WithLp.toLp 2 (τ i).rowDiv, φ x⟫_ℝ := by
    rw [setIntegral_hull_eq_sum_fanCellTriangle hpoly hxc hdiv_int]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i)),
      ← setIntegral_congr_set (ae_eq_volume_interior_closedInterior (T i))]
    refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
    rw [divCellRT0_of_mem_interior hpoly hxc τ hx]
  have hibp_tri : ∀ (i : Fin n) (r : Fin 2),
      (∫ x in (T i).closedInterior,
          fderiv ℝ (fun y ↦ (φ y).ofLp r) x
            (WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col))) +
        ∫ x in (T i).closedInterior, (τ i).rowDiv r * (φ x).ofLp r =
      ∫ x in simplexFace (T i) 1,
          (φ x).ofLp r *
            (τ i).normalTrace (simplexBarycenter (T i))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] -
        ∫ x in simplexFace (T i) 2,
          (φ x).ofLp r *
            (τ i).normalTrace (simplexBarycenter (T i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r ∂μHE[1] := fun i r ↦ by
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (φ y).ofLp r
    let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) y r col)
    let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ g y • w y
    have hg_c1 : ContDiff ℝ 1 g :=
      ((EuclideanSpace.proj (𝕜 := ℝ) r).contDiff.of_le (by exact_mod_cast le_top)).comp
        (φ.contDiff.of_le (by exact_mod_cast le_top))
    have hw_aff : w = fun y : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ((τ i).constPart r) : EuclideanSpace ℝ (Fin 2)) +
          (τ i).linearCoeff r • (y - simplexBarycenter (T i)) := by
      ext y col
      change (τ i).eval (simplexBarycenter (T i)) y r col =
        (τ i).constPart r col +
          (τ i).linearCoeff r * (y.ofLp col - (simplexBarycenter (T i)).ofLp col)
      rw [LocalMatrixRT0.eval_apply]
    have hw_c1 : ContDiff ℝ 1 w := by
      rw [hw_aff]
      refine (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ((τ i).constPart r) : EuclideanSpace ℝ (Fin 2)))).add ?_
      have hsub_c : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          y - simplexBarycenter (T i)) :=
        contDiff_id.sub contDiff_const
      exact (contDiff_const : ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦
        (τ i).linearCoeff r)).smul hsub_c
    have hΦ_c1 : ContDiff ℝ 1 Φ := hg_c1.smul hw_c1
    have hdiv_pt : ∀ x : EuclideanSpace ℝ (Fin 2),
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (fderiv ℝ Φ x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        fderiv ℝ g x (w x) + (τ i).rowDiv r * g x := fun x ↦ by
      let b := EuclideanSpace.basisFun (Fin 2) ℝ
      have hdg : HasFDerivAt g (fderiv ℝ g x) x := (hg_c1.differentiable one_ne_zero x).hasFDerivAt
      have hdw : HasFDerivAt w ((τ i).linearCoeff r •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
        rw [hw_aff]
        have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - simplexBarycenter (T i))
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
          (hasFDerivAt_id x).sub_const (simplexBarycenter (T i))
        have hsmul' : HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin 2) ↦
              ((τ i).linearCoeff r : ℝ) • (y - simplexBarycenter (T i)))
            (((τ i).linearCoeff r : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x :=
          hsub.const_smul ((τ i).linearCoeff r : ℝ)
        simpa only [HasFDerivAt.const_add] using hsmul'.const_add
          (WithLp.toLp 2 ((τ i).constPart r) : EuclideanSpace ℝ (Fin 2))
      have hdΦ : HasFDerivAt Φ
          (g x • ((τ i).linearCoeff r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) +
            (fderiv ℝ g x).smulRight (w x)) x := hdg.smul hdw
      rw [hdΦ.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
      have htr1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          ((g x • ((τ i).linearCoeff r •
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))).toLinearMap) =
          (τ i).rowDiv r * g x := by
        rw [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_smul,
          ContinuousLinearMap.coe_id, LinearMap.map_smul, LinearMap.map_smul, LinearMap.trace_id,
          finrank_euclideanSpace_fin, smul_eq_mul, smul_eq_mul, LocalMatrixRT0.rowDiv_apply]
        ring
      have htr2 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (((fderiv ℝ g x).smulRight (w x)).toLinearMap) = fderiv ℝ g x (w x) := by
        rw [LinearMap.trace_eq_sum_inner _ b]
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
          inner_smul_right]
        conv_rhs => rw [← b.sum_repr' (w x), map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [real_inner_comm (w x), map_smul, smul_eq_mul, mul_comm]
      rw [htr1, htr2, add_comm]
    have hgg := setIntegral_simplex_closedInterior_trace_fderiv (T i) hΦ_c1
    simp_rw [hdiv_pt] at hgg
    have h1_int : IntegrableOn (fun x ↦ fderiv ℝ g x (w x)) (T i).closedInterior volume :=
      ((hg_c1.continuous_fderiv one_ne_zero).clm_apply
        hw_c1.continuous).continuousOn.integrableOn_compact
        (isCompact_closedInterior (T i))
    have h2_int : IntegrableOn (fun x ↦ (τ i).rowDiv r * g x) (T i).closedInterior volume :=
      (continuous_const.mul hg_c1.continuous).continuousOn.integrableOn_compact
        (isCompact_closedInterior (T i))
    rw [integral_add h1_int h2_int] at hgg
    have hf0 : ∫ x in simplexFace (T i) 0,
        ⟪Φ x, simplexOutwardNormal (T i) 0⟫_ℝ ∂μHE[2 - 1] = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hx_bdry : x ∈ poly.boundary ℝ :=
        mem_iUnion.mpr ⟨i, mem_simplexFace_zero_subset_edgeSet hpoly hxc i hx⟩
      have hx_not_int : x ∉ interior (poly.hull ℝ) := by
        rw [← hpoly.frontier_hull_eq_boundary] at hx_bdry
        exact hx_bdry.2
      have hφ0 : φ x = 0 := φ.zero_on_compl hx_not_int
      have hg0 : g x = 0 := by simp [g, hφ0]
      simp [Φ, hg0]
    have hf1 : ∫ x in simplexFace (T i) 1,
          ⟪Φ x, simplexOutwardNormal (T i) 1⟫_ℝ ∂μHE[2 - 1] =
        ∫ x in simplexFace (T i) 1, (φ x).ofLp r *
          (τ i).normalTrace (simplexBarycenter (T i))
            (midpoint ℝ xc (poly (finRotate n i)))
            (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] := by
      refine setIntegral_congr_fun (measurableSet_simplexFace (T i) 1) fun x hx ↦ ?_
      rw [simplexOutwardNormal_fanCellTriangle_one hpoly hxc i]
      dsimp only [Φ, g, w]
      rw [real_inner_smul_left]
      congr 1
      have hmul : ⟪WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col),
          radialEdgeUnitNormal poly xc (finRotate n i)⟫_ℝ =
          ((τ i).eval (simplexBarycenter (T i)) x).mulVec
            (radialEdgeUnitNormal poly xc (finRotate n i)).ofLp r := by
        rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        simp [RCLike.inner_apply, mul_comm]
      rw [hmul, LocalMatrixRT0.eval_mulVec_eq_normalTrace,
        normalTrace_eq_on_simplexFace_one hpoly hxc (τ i) i hx]
    have hf2 : ∫ x in simplexFace (T i) 2,
          ⟪Φ x, simplexOutwardNormal (T i) 2⟫_ℝ ∂μHE[2 - 1] =
        -∫ x in simplexFace (T i) 2, (φ x).ofLp r *
          (τ i).normalTrace (simplexBarycenter (T i))
            (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r ∂μHE[1] := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_simplexFace (T i) 2) fun x hx ↦ ?_
      rw [simplexOutwardNormal_fanCellTriangle_two hpoly hxc i]
      dsimp only [Φ, g, w]
      rw [real_inner_smul_left]
      have hmul : ⟪WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col),
          -radialEdgeUnitNormal poly xc i⟫_ℝ =
          ((τ i).eval (simplexBarycenter (T i)) x).mulVec
            (-radialEdgeUnitNormal poly xc i).ofLp r := by
        rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        simp [RCLike.inner_apply, mul_comm]
      rw [hmul, LocalMatrixRT0.eval_mulVec_eq_normalTrace,
        normalTrace_eq_on_simplexFace_two hpoly hxc (τ i) i hx]
      simp only [Pi.neg_apply, T]
      ring
    rw [Fin.sum_univ_three, hf0, zero_add, hf1, hf2, ← sub_eq_add_neg] at hgg
    exact hgg
  have hsum_row : ∀ r : Fin 2,
      (∑ i : Fin n, ∫ x in (T i).closedInterior,
          fderiv ℝ (fun y ↦ (φ y).ofLp r) x
            (WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col))) +
        ∑ i : Fin n, ∫ x in (T i).closedInterior, (τ i).rowDiv r * (φ x).ofLp r = 0 := fun r ↦ by
    have htele : ∑ i : Fin n,
        (∫ x in simplexFace (T i) 1, (φ x).ofLp r *
          (τ i).normalTrace (simplexBarycenter (T i))
            (midpoint ℝ xc (poly (finRotate n i)))
            (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] -
          ∫ x in simplexFace (T i) 2, (φ x).ofLp r *
            (τ i).normalTrace (simplexBarycenter (T i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r ∂μHE[1]) = 0 := by
      rw [Finset.sum_sub_distrib]
      have hmatch : ∑ i : Fin n,
          ∫ x in simplexFace (T i) 1, (φ x).ofLp r *
            (τ i).normalTrace (simplexBarycenter (T i))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] =
          ∑ i : Fin n,
          ∫ x in simplexFace (T (finRotate n i)) 2, (φ x).ofLp r *
            (τ (finRotate n i)).normalTrace (simplexBarycenter (T (finRotate n i)))
              (midpoint ℝ xc (poly (finRotate n i)))
              (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [simplexFace_one_eq_two_rotate hpoly hxc i, congrFun (hτ' i) r]
      rw [hmatch, Equiv.sum_comp (finRotate n) (fun j ↦
        ∫ x in simplexFace (T j) 2, (φ x).ofLp r *
          (τ j).normalTrace (simplexBarycenter (T j))
            (midpoint ℝ xc (poly j)) (radialEdgeUnitNormal poly xc j) r ∂μHE[1]), sub_self]
    have hadd := Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
      (f := fun i ↦ ∫ x in (T i).closedInterior,
        fderiv ℝ (fun y ↦ (φ y).ofLp r) x
          (WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col)))
      (g := fun i ↦ ∫ x in (T i).closedInterior, (τ i).rowDiv r * (φ x).ofLp r)
    rw [← hadd]
    have hsum_ibp : ∑ i : Fin n, ((∫ x in (T i).closedInterior,
          fderiv ℝ (fun y ↦ (φ y).ofLp r) x
            (WithLp.toLp 2 (fun col ↦ (τ i).eval (simplexBarycenter (T i)) x r col))) +
        ∫ x in (T i).closedInterior, (τ i).rowDiv r * (φ x).ofLp r) =
      ∑ i : Fin n,
        (∫ x in simplexFace (T i) 1, (φ x).ofLp r *
          (τ i).normalTrace (simplexBarycenter (T i))
            (midpoint ℝ xc (poly (finRotate n i)))
            (radialEdgeUnitNormal poly xc (finRotate n i)) r ∂μHE[1] -
          ∫ x in simplexFace (T i) 2, (φ x).ofLp r *
            (τ i).normalTrace (simplexBarycenter (T i))
              (midpoint ℝ xc (poly i)) (radialEdgeUnitNormal poly xc i) r ∂μHE[1]) := by
      refine Finset.sum_congr rfl fun i _ ↦ hibp_tri i r
    exact hsum_ibp.trans htele
  have hsum_both :
      (∑ r : Fin 2, ∫ x in poly.hull ℝ, fderiv ℝ (fun y ↦ (φ y).ofLp r) x
        (WithLp.toLp 2 (fun col ↦ evalCellRT0 hpoly hxc τ x r col))) +
      ∫ x in poly.hull ℝ, ⟪divCellRT0 hpoly hxc τ x, φ x⟫_ℝ = 0 := by
    simp_rw [hcell_lhs]
    rw [hcell_rhs]
    have hinner_eq : ∑ i : Fin n, ∫ x in (T i).closedInterior,
          ⟪WithLp.toLp 2 (τ i).rowDiv, φ x⟫_ℝ =
        ∑ r : Fin 2, ∑ i : Fin n, ∫ x in (T i).closedInterior,
          (τ i).rowDiv r * (φ x).ofLp r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpt : ∀ x : EuclideanSpace ℝ (Fin 2),
          ⟪WithLp.toLp 2 (τ i).rowDiv, φ x⟫_ℝ = ∑ r : Fin 2, (τ i).rowDiv r * (φ x).ofLp r := by
        intro x
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [hpt]
      exact (integrable_and_integral_finset_sum Finset.univ fun r _ ↦
        (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp
          hφ_cont)).continuousOn.integrableOn_compact (isCompact_closedInterior (T i))).2
    rw [hinner_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ hsum_row r
  linarith

/-- Hence every `τ ∈ CellRT0Space hpoly hxc` belongs to $H(\mathrm{div}; c)^2$. -/
theorem memHDivCell_of_mem_cellRT0Space
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xc : EuclideanSpace ℝ (Fin 2)}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hxc : xc ∈ interior (poly.hull ℝ)) {τ : BrokenCellRT0 n}
    (hτ : τ ∈ CellRT0Space hpoly hxc) :
    MemHDivCell poly (evalCellRT0 hpoly hxc τ) :=
  ⟨divCellRT0 hpoly hxc τ, hasWeakRowDivOnCell_of_mem_cellRT0Space hpoly hxc hτ⟩

end CellRT0Conformity

end Papers.arxiv_2510_13021

end
