module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owen Melia, Daniel Fortunato, Jeremy
   Hoskins, Rebecca Willett, "Hardware Acceleration for HPS Algorithms in Two and Three
   Dimensions", arXiv:2503.17535, https://arxiv.org/abs/2503.17535v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevLobatto
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Composite Spectral Collocation Discretization for HPS Methods

Formalization under standard Lean axioms of the composite Chebyshev--Gauss--Lobatto (CGL) and
Gauss--Legendre panel discretizations, spectral differentiation operators, and one-dimensional
Lagrange panel interpolation matrices in two and three dimensions from Section 3.1 of Melia,
Fortunato, Hoskins, and Willett (`arXiv:2503.17535`):

* **Grids and decompositions**: `affineNode`, `cglGrid2D`, `cglGrid3D`, `IsBoundaryIdx2D`,
  `IsBoundaryIdx3D`, `intIdx2D`, `intIdx3D`, `card_interiorIdx2D` (`(p - 2)^2`),
  `card_boundaryIdx2D` (`4 * p - 4`), `card_interiorIdx3D` (`(p - 2)^3`),
  `card_boundaryIdx3D` (`p^3 - (p - 2)^3`).
* **Gauss--Legendre panel nodes**: `glNode`, `glNode_mem_Ioo`, `strictMono_glNode`, `PanelIdx2D`
  (`4 * q`), `PanelIdx3D` (`6 * q^2`).
* **Spectral differentiation**: `cglDiff1D` (degree-`≤ p - 1` polynomial exactness and zero
  row-sum), `diffX2D`, `diffY2D`, `laplacian2D`, `ellipticOp2D`, `diffX3D`, `diffY3D`, `diffZ3D`,
  `laplacian3D`, `ellipticOp3D`.
* **1D Lagrange panel interpolation**: `glToCgl1D`, `cglToGl1D`, polynomial reproduction
  (`glToCgl1D_mulVec_eval_poly`, `cglToGl1D_mulVec_eval_poly`), and constant preservation.

## Source correspondence

* `hps_algos.tex` (Section 3.1, `sec:discretization`): composite
  tensor-product CGL leaf grids, Gauss--Legendre boundary panels, and spectral differentiation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: Affine Interval Mapping, Tensor-Product CGL Grids, and Index Decompositions -/

/-- Equivalence between 2D tensor-product indices `Fin p × Fin p` and `Fin (p ^ 2)`. -/
def gridEquiv2D (p : ℕ) : Fin p × Fin p ≃ Fin (p ^ 2) :=
  finProdFinEquiv.trans (finCongr (sq p).symm)
theorem gridEquiv2D_def (p : ℕ) :
    gridEquiv2D p = finProdFinEquiv.trans (finCongr (sq p).symm) := rfl
@[simp, grind =] theorem gridEquiv2D_apply (p : ℕ) (ij : Fin p × Fin p) :
    gridEquiv2D p ij = (finProdFinEquiv.trans (finCongr (sq p).symm)) ij := rfl

/-- Equivalence between 3D tensor-product indices `(Fin p × Fin p) × Fin p` and `Fin (p ^ 3)`. -/
def gridEquiv3D (p : ℕ) : (Fin p × Fin p) × Fin p ≃ Fin (p ^ 3) :=
  ((finProdFinEquiv.prodCongr (Equiv.refl (Fin p))).trans finProdFinEquiv).trans
    (finCongr (by ring))
theorem gridEquiv3D_def (p : ℕ) :
    gridEquiv3D p = ((finProdFinEquiv.prodCongr (Equiv.refl (Fin p))).trans finProdFinEquiv).trans
      (finCongr (by ring)) := rfl
@[simp, grind =] theorem gridEquiv3D_apply (p : ℕ) (ijk : (Fin p × Fin p) × Fin p) :
    gridEquiv3D p ijk = (((finProdFinEquiv.prodCongr (Equiv.refl (Fin p))).trans
      finProdFinEquiv).trans (finCongr (by ring))) ijk := rfl

/-- Affine map sending reference coordinate `t ∈ [-1, 1]` to `[a, b]`. -/
noncomputable def affineNode (a b t : ℝ) : ℝ := (a + b) / 2 + (b - a) / 2 * t
theorem affineNode_def (a b : ℝ) :
    affineNode a b = fun t ↦ (a + b) / 2 + (b - a) / 2 * t := rfl
@[simp, grind =] theorem affineNode_apply (a b t : ℝ) :
    affineNode a b t = (a + b) / 2 + (b - a) / 2 * t := rfl

/-- At `t = -1`, `affineNode a b` evaluates to `a`. -/
theorem affineNode_neg_one (a b : ℝ) : affineNode a b (-1) = a := by simp; ring

/-- At `t = 1`, `affineNode a b` evaluates to `b`. -/
theorem affineNode_one (a b : ℝ) : affineNode a b 1 = b := by simp; ring

/-- For `a ≤ b` and `t ∈ [-1, 1]`, `affineNode a b t ∈ [a, b]`. -/
theorem affineNode_mem_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    affineNode a b t ∈ Set.Icc a b := by
  simp only [Set.mem_Icc, affineNode_apply] at ht ⊢
  have hba : 0 ≤ (b - a) / 2 := by linarith
  constructor <;> nlinarith

/-- For `a < b` and `t ∈ (-1, 1)`, `affineNode a b t ∈ (a, b)`. -/
theorem affineNode_mem_Ioo {a b t : ℝ} (hab : a < b) (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    affineNode a b t ∈ Set.Ioo a b := by
  simp only [Set.mem_Ioo, affineNode_apply] at ht ⊢
  have hba : 0 < (b - a) / 2 := by linarith
  constructor <;> nlinarith

/-- For `a < b`, `affineNode a b` is strictly increasing on `ℝ`. -/
theorem strictMono_affineNode {a b : ℝ} (hab : a < b) : StrictMono (affineNode a b) := by
  intro t₁ t₂ ht
  simp only [affineNode_apply]
  have hba : 0 < (b - a) / 2 := by linarith
  nlinarith

/-- Two-dimensional tensor-product CGL grid on `[x₀, x₁] × [y₀, y₁]` indexed by `Fin (p ^ 2)`. -/
noncomputable def cglGrid2D (p : ℕ) (x₀ x₁ y₀ y₁ : ℝ) : Fin (p ^ 2) → ℝ × ℝ := fun idx ↦
  (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).1),
    affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).2))
theorem cglGrid2D_def (p : ℕ) (x₀ x₁ y₀ y₁ : ℝ) : cglGrid2D p x₀ x₁ y₀ y₁ = fun idx ↦
    (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).1),
      affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).2)) := rfl
@[simp, grind =] theorem cglGrid2D_apply (p : ℕ) (x₀ x₁ y₀ y₁ : ℝ) (idx : Fin (p ^ 2)) :
    cglGrid2D p x₀ x₁ y₀ y₁ idx =
      (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).1),
        affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv2D p).symm idx).2)) := rfl

/-- Three-dimensional tensor-product CGL grid on `[x₀, x₁] × [y₀, y₁] × [z₀, z₁]`. -/
noncomputable def cglGrid3D (p : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) : Fin (p ^ 3) → ℝ × ℝ × ℝ :=
  fun idx ↦
    (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.1),
      affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.2),
      affineNode z₀ z₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).2))
theorem cglGrid3D_def (p : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) :
    cglGrid3D p x₀ x₁ y₀ y₁ z₀ z₁ = fun idx ↦
      (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.1),
        affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.2),
        affineNode z₀ z₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).2)) := rfl
@[simp, grind =] theorem cglGrid3D_apply (p : ℕ) (x₀ x₁ y₀ y₁ z₀ z₁ : ℝ) (idx : Fin (p ^ 3)) :
    cglGrid3D p x₀ x₁ y₀ y₁ z₀ z₁ idx =
      (affineNode x₀ x₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.1),
        affineNode y₀ y₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).1.2),
        affineNode z₀ z₁ (Polynomial.Chebyshev.cglNode p ((gridEquiv3D p).symm idx).2)) := rfl

/-- Predicate identifying boundary indices of the 2D `p × p` CGL grid. -/
def IsBoundaryIdx2D (p : ℕ) (idx : Fin (p ^ 2)) : Prop :=
  ((gridEquiv2D p).symm idx).1.val = 0 ∨ ((gridEquiv2D p).symm idx).1.val = p - 1 ∨
    ((gridEquiv2D p).symm idx).2.val = 0 ∨ ((gridEquiv2D p).symm idx).2.val = p - 1
theorem IsBoundaryIdx2D_def (p : ℕ) : IsBoundaryIdx2D p = fun idx ↦
    ((gridEquiv2D p).symm idx).1.val = 0 ∨ ((gridEquiv2D p).symm idx).1.val = p - 1 ∨
      ((gridEquiv2D p).symm idx).2.val = 0 ∨ ((gridEquiv2D p).symm idx).2.val = p - 1 := rfl
@[simp, grind =] theorem IsBoundaryIdx2D_iff (p : ℕ) (idx : Fin (p ^ 2)) : IsBoundaryIdx2D p idx ↔
    ((gridEquiv2D p).symm idx).1.val = 0 ∨ ((gridEquiv2D p).symm idx).1.val = p - 1 ∨
      ((gridEquiv2D p).symm idx).2.val = 0 ∨ ((gridEquiv2D p).symm idx).2.val = p - 1 := Iff.rfl

instance (p : ℕ) : DecidablePred (IsBoundaryIdx2D p) := fun idx ↦
  inferInstanceAs (Decidable
    (((gridEquiv2D p).symm idx).1.val = 0 ∨ ((gridEquiv2D p).symm idx).1.val = p - 1 ∨
      ((gridEquiv2D p).symm idx).2.val = 0 ∨ ((gridEquiv2D p).symm idx).2.val = p - 1))

/-- Predicate identifying boundary indices of the 3D `p × p × p` CGL grid. -/
def IsBoundaryIdx3D (p : ℕ) (idx : Fin (p ^ 3)) : Prop :=
  ((gridEquiv3D p).symm idx).1.1.val = 0 ∨ ((gridEquiv3D p).symm idx).1.1.val = p - 1 ∨
    ((gridEquiv3D p).symm idx).1.2.val = 0 ∨ ((gridEquiv3D p).symm idx).1.2.val = p - 1 ∨
    ((gridEquiv3D p).symm idx).2.val = 0 ∨ ((gridEquiv3D p).symm idx).2.val = p - 1
theorem IsBoundaryIdx3D_def (p : ℕ) : IsBoundaryIdx3D p = fun idx ↦
    ((gridEquiv3D p).symm idx).1.1.val = 0 ∨ ((gridEquiv3D p).symm idx).1.1.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).1.2.val = 0 ∨ ((gridEquiv3D p).symm idx).1.2.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).2.val = 0 ∨ ((gridEquiv3D p).symm idx).2.val = p - 1 := rfl
@[simp, grind =] theorem IsBoundaryIdx3D_iff (p : ℕ) (idx : Fin (p ^ 3)) : IsBoundaryIdx3D p idx ↔
    ((gridEquiv3D p).symm idx).1.1.val = 0 ∨ ((gridEquiv3D p).symm idx).1.1.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).1.2.val = 0 ∨ ((gridEquiv3D p).symm idx).1.2.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).2.val = 0 ∨ ((gridEquiv3D p).symm idx).2.val = p - 1 := Iff.rfl

instance (p : ℕ) : DecidablePred (IsBoundaryIdx3D p) := fun idx ↦
  inferInstanceAs (Decidable
    (((gridEquiv3D p).symm idx).1.1.val = 0 ∨ ((gridEquiv3D p).symm idx).1.1.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).1.2.val = 0 ∨ ((gridEquiv3D p).symm idx).1.2.val = p - 1 ∨
      ((gridEquiv3D p).symm idx).2.val = 0 ∨ ((gridEquiv3D p).symm idx).2.val = p - 1))

/-- Positivity of `(p - 2) ^ k` (`1 ≤ k`) implies `3 ≤ p`. -/
theorem three_le_of_fin_pow {p k : ℕ} (hk : 1 ≤ k) (idx : Fin ((p - 2) ^ k)) : 3 ≤ p := by
  have h : 0 < (p - 2) ^ k := lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  have hp2 : 0 < p - 2 := Nat.pos_of_ne_zero (by intro h0; simp [h0, Nat.ne_zero_of_lt hk] at h)
  omega

/-- Interior grid index map in 2D sending `Fin ((p - 2) ^ 2)` into `Fin (p ^ 2)`. -/
def intIdx2D (p : ℕ) (idx : Fin ((p - 2) ^ 2)) : Fin (p ^ 2) :=
  let _ := three_le_of_fin_pow (by omega) idx
  gridEquiv2D p (⟨((gridEquiv2D (p - 2)).symm idx).1.val + 1, by omega⟩,
    ⟨((gridEquiv2D (p - 2)).symm idx).2.val + 1, by omega⟩)
theorem intIdx2D_def (p : ℕ) : intIdx2D p = fun idx ↦
    let _ := three_le_of_fin_pow (by omega) idx
    gridEquiv2D p (⟨((gridEquiv2D (p - 2)).symm idx).1.val + 1, by omega⟩,
      ⟨((gridEquiv2D (p - 2)).symm idx).2.val + 1, by omega⟩) := rfl
@[simp, grind =] theorem intIdx2D_apply (p : ℕ) (idx : Fin ((p - 2) ^ 2)) : intIdx2D p idx =
    let _ := three_le_of_fin_pow (by omega) idx
    gridEquiv2D p (⟨((gridEquiv2D (p - 2)).symm idx).1.val + 1, by omega⟩,
      ⟨((gridEquiv2D (p - 2)).symm idx).2.val + 1, by omega⟩) := rfl

/-- Interior 2D CGL indices do not lie on the boundary. -/
theorem intIdx2D_not_isBoundary {p : ℕ} (idx : Fin ((p - 2) ^ 2)) :
    ¬ IsBoundaryIdx2D p (intIdx2D p idx) := by
  have := three_le_of_fin_pow (by omega) idx
  simp only [intIdx2D_apply, IsBoundaryIdx2D_iff, Equiv.symm_apply_apply]; omega

/-- Injectivity of the 2D interior grid index map. -/
theorem intIdx2D_injective (p : ℕ) : Function.Injective (intIdx2D p) := by
  intro i₁ i₂ hEq; have := three_le_of_fin_pow (by omega) i₁
  have h1 := congrArg (fun x ↦ ((gridEquiv2D p).symm x).1.val) hEq
  have h2 := congrArg (fun x ↦ ((gridEquiv2D p).symm x).2.val) hEq
  simp only [intIdx2D_apply, Equiv.symm_apply_apply] at h1 h2
  apply (gridEquiv2D (p - 2)).symm.injective; ext <;> omega

private def interiorEquiv2D {p : ℕ} (_hp : 2 ≤ p) :
    Fin ((p - 2) ^ 2) ≃ { idx : Fin (p ^ 2) // ¬ IsBoundaryIdx2D p idx } where
  toFun m := ⟨intIdx2D p m, intIdx2D_not_isBoundary m⟩
  invFun idx := gridEquiv2D (p - 2)
    (⟨((gridEquiv2D p).symm idx.1).1.val - 1,
        by have h := idx.2; simp only [IsBoundaryIdx2D_iff] at h; omega⟩,
     ⟨((gridEquiv2D p).symm idx.1).2.val - 1,
        by have h := idx.2; simp only [IsBoundaryIdx2D_iff] at h; omega⟩)
  left_inv m := by
    simp only [intIdx2D_apply, Equiv.symm_apply_apply, add_tsub_cancel_right,
      Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv idx := by
    ext; have h := idx.2; simp only [IsBoundaryIdx2D_iff] at h
    have h1 : ((gridEquiv2D p).symm idx.1).1.val - 1 + 1 =
        ((gridEquiv2D p).symm idx.1).1.val := by omega
    have h2 : ((gridEquiv2D p).symm idx.1).2.val - 1 + 1 =
        ((gridEquiv2D p).symm idx.1).2.val := by omega
    simp only [intIdx2D_apply, Equiv.symm_apply_apply, h1, h2, Fin.eta, Prod.mk.eta,
      Equiv.apply_symm_apply]

/-- Exact interior point count in 2D: for `2 ≤ p`, there are `(p - 2) ^ 2` interior CGL points. -/
theorem card_interiorIdx2D {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card { idx : Fin (p ^ 2) // ¬ IsBoundaryIdx2D p idx } = (p - 2) ^ 2 := by
  rw [← Fintype.card_congr (interiorEquiv2D hp), Fintype.card_fin]

/-- Exact boundary point count in 2D: for `2 ≤ p`, there are `4 * p - 4` boundary CGL points. -/
theorem card_boundaryIdx2D {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card { idx : Fin (p ^ 2) // IsBoundaryIdx2D p idx } = 4 * p - 4 := by
  have hcompl : Fintype.card { idx : Fin (p ^ 2) // ¬ IsBoundaryIdx2D p idx } =
      p ^ 2 - Fintype.card { idx : Fin (p ^ 2) // IsBoundaryIdx2D p idx } := by
    simpa using Fintype.card_subtype_compl (IsBoundaryIdx2D p)
  have hle1 : Fintype.card { idx : Fin (p ^ 2) // IsBoundaryIdx2D p idx } ≤ p ^ 2 := by
    simpa using Fintype.card_subtype_le (IsBoundaryIdx2D p)
  rw [card_interiorIdx2D hp] at hcompl
  have hle2 : (p - 2) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : 4 ≤ 4 * p := by omega
  have hsub : p ^ 2 - (p - 2) ^ 2 = 4 * p - 4 := by zify [hp, hle2, h4]; ring
  omega

/-- Interior grid index map in 3D sending `Fin ((p - 2) ^ 3)` into `Fin (p ^ 3)`. -/
def intIdx3D (p : ℕ) (idx : Fin ((p - 2) ^ 3)) : Fin (p ^ 3) :=
  let _ := three_le_of_fin_pow (by omega) idx
  gridEquiv3D p ((⟨((gridEquiv3D (p - 2)).symm idx).1.1.val + 1, by omega⟩,
    ⟨((gridEquiv3D (p - 2)).symm idx).1.2.val + 1, by omega⟩),
    ⟨((gridEquiv3D (p - 2)).symm idx).2.val + 1, by omega⟩)
theorem intIdx3D_def (p : ℕ) : intIdx3D p = fun idx ↦
    let _ := three_le_of_fin_pow (by omega) idx
    gridEquiv3D p ((⟨((gridEquiv3D (p - 2)).symm idx).1.1.val + 1, by omega⟩,
      ⟨((gridEquiv3D (p - 2)).symm idx).1.2.val + 1, by omega⟩),
      ⟨((gridEquiv3D (p - 2)).symm idx).2.val + 1, by omega⟩) := rfl
@[simp, grind =] theorem intIdx3D_apply (p : ℕ) (idx : Fin ((p - 2) ^ 3)) : intIdx3D p idx =
    let _ := three_le_of_fin_pow (by omega) idx
    gridEquiv3D p ((⟨((gridEquiv3D (p - 2)).symm idx).1.1.val + 1, by omega⟩,
      ⟨((gridEquiv3D (p - 2)).symm idx).1.2.val + 1, by omega⟩),
      ⟨((gridEquiv3D (p - 2)).symm idx).2.val + 1, by omega⟩) := rfl

/-- Interior 3D CGL indices do not lie on the boundary. -/
theorem intIdx3D_not_isBoundary (p : ℕ) (idx : Fin ((p - 2) ^ 3)) :
    ¬ IsBoundaryIdx3D p (intIdx3D p idx) := by
  have := three_le_of_fin_pow (by omega) idx
  simp only [intIdx3D_apply, IsBoundaryIdx3D_iff, Equiv.symm_apply_apply]; omega

/-- Injectivity of the 3D interior grid index map. -/
theorem intIdx3D_injective (p : ℕ) : Function.Injective (intIdx3D p) := by
  intro i₁ i₂ hEq; have := three_le_of_fin_pow (by omega) i₁
  have h1 := congrArg (fun x ↦ ((gridEquiv3D p).symm x).1.1.val) hEq
  have h2 := congrArg (fun x ↦ ((gridEquiv3D p).symm x).1.2.val) hEq
  have h3 := congrArg (fun x ↦ ((gridEquiv3D p).symm x).2.val) hEq
  simp only [intIdx3D_apply, Equiv.symm_apply_apply] at h1 h2 h3
  apply (gridEquiv3D (p - 2)).symm.injective; ext <;> omega

private def interiorEquiv3D {p : ℕ} (_hp : 2 ≤ p) :
    Fin ((p - 2) ^ 3) ≃ { idx : Fin (p ^ 3) // ¬ IsBoundaryIdx3D p idx } where
  toFun m := ⟨intIdx3D p m, intIdx3D_not_isBoundary p m⟩
  invFun idx := gridEquiv3D (p - 2)
    ((⟨((gridEquiv3D p).symm idx.1).1.1.val - 1,
        by have h := idx.2; simp only [IsBoundaryIdx3D_iff] at h; omega⟩,
      ⟨((gridEquiv3D p).symm idx.1).1.2.val - 1,
        by have h := idx.2; simp only [IsBoundaryIdx3D_iff] at h; omega⟩),
     ⟨((gridEquiv3D p).symm idx.1).2.val - 1,
        by have h := idx.2; simp only [IsBoundaryIdx3D_iff] at h; omega⟩)
  left_inv m := by
    simp only [intIdx3D_apply, Equiv.symm_apply_apply, add_tsub_cancel_right,
      Fin.eta, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv idx := by
    ext; have h := idx.2; simp only [IsBoundaryIdx3D_iff] at h
    have h1 : ((gridEquiv3D p).symm idx.1).1.1.val - 1 + 1 =
        ((gridEquiv3D p).symm idx.1).1.1.val := by omega
    have h2 : ((gridEquiv3D p).symm idx.1).1.2.val - 1 + 1 =
        ((gridEquiv3D p).symm idx.1).1.2.val := by omega
    have h3 : ((gridEquiv3D p).symm idx.1).2.val - 1 + 1 =
        ((gridEquiv3D p).symm idx.1).2.val := by omega
    simp only [intIdx3D_apply, Equiv.symm_apply_apply, h1, h2, h3, Fin.eta, Prod.mk.eta,
      Equiv.apply_symm_apply]

/-- Exact interior point count in 3D: for `2 ≤ p`, there are `(p - 2) ^ 3` interior CGL points. -/
theorem card_interiorIdx3D {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card { idx : Fin (p ^ 3) // ¬ IsBoundaryIdx3D p idx } = (p - 2) ^ 3 := by
  rw [← Fintype.card_congr (interiorEquiv3D hp), Fintype.card_fin]

/-- Exact boundary point count in 3D: for `2 ≤ p`, there are `p ^ 3 - (p - 2) ^ 3` boundary
CGL points. -/
theorem card_boundaryIdx3D {p : ℕ} (hp : 2 ≤ p) :
    Fintype.card { idx : Fin (p ^ 3) // IsBoundaryIdx3D p idx } = p ^ 3 - (p - 2) ^ 3 := by
  have hcompl : Fintype.card { idx : Fin (p ^ 3) // ¬ IsBoundaryIdx3D p idx } =
      p ^ 3 - Fintype.card { idx : Fin (p ^ 3) // IsBoundaryIdx3D p idx } := by
    simpa using Fintype.card_subtype_compl (IsBoundaryIdx3D p)
  have hle1 : Fintype.card { idx : Fin (p ^ 3) // IsBoundaryIdx3D p idx } ≤ p ^ 3 := by
    simpa using Fintype.card_subtype_le (IsBoundaryIdx3D p)
  rw [card_interiorIdx3D hp] at hcompl; omega

/-! ### Section 2: Gauss--Legendre Panel Nodes and Boundary Panel Index Sets -/

/-- The `k`-th `q`-point Gauss--Legendre panel node on `[-1, 1]`. -/
noncomputable def glNode (q : ℕ) (k : Fin q) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes (q - 1) ⟨k.val, by omega⟩ - 1
theorem glNode_def (q : ℕ) :
    glNode q = fun k ↦ 2 * Quadrature.gaussLegendreUnitNodes (q - 1) ⟨k.val, by omega⟩ - 1 := rfl
@[simp, grind =] theorem glNode_apply (q : ℕ) (k : Fin q) :
    glNode q k = 2 * Quadrature.gaussLegendreUnitNodes (q - 1) ⟨k.val, by omega⟩ - 1 := rfl

/-- Every Gauss--Legendre panel node lies strictly inside `(-1, 1)`. -/
theorem glNode_mem_Ioo (q : ℕ) (k : Fin q) : glNode q k ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hu := Quadrature.gaussLegendreUnitNodes_mem_Ioo (q - 1) ⟨k.val, by omega⟩
  simp only [Set.mem_Ioo, glNode_apply] at hu ⊢; constructor <;> linarith

/-- Every Gauss--Legendre panel node lies in `[-1, 1]`. -/
theorem glNode_mem_Icc (q : ℕ) (k : Fin q) : glNode q k ∈ Set.Icc (-1 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (glNode_mem_Ioo q k)

/-- The `q`-point Gauss--Legendre panel nodes on `[-1, 1]` are strictly increasing. -/
theorem strictMono_glNode (q : ℕ) : StrictMono (glNode q) := by
  intro i j hij
  have hu := Quadrature.strictMono_gaussLegendreUnitNodes (q - 1)
    (show (⟨i.val, by omega⟩ : Fin ((q - 1) + 1)) < ⟨j.val, by omega⟩ from hij)
  simp only [glNode_apply]; linarith

/-- The `q`-point Gauss--Legendre panel nodes on `[-1, 1]` are pairwise distinct. -/
theorem injective_glNode (q : ℕ) : Function.Injective (glNode q) :=
  (strictMono_glNode q).injective

/-- Two-dimensional boundary panel index type `(side, node)` across the 4 sides of a leaf. -/
abbrev PanelIdx2D (q : ℕ) : Type := Fin 4 × Fin q

/-- Total cardinality `4 * q` of the 2D boundary panel index set. -/
theorem card_panelIdx2D (q : ℕ) : Fintype.card (PanelIdx2D q) = 4 * q := by simp

/-- Equivalence between `Fin 4 × Fin k` and `Fin (4 * k)`. -/
def sidePanelEquiv2D (k : ℕ) : Fin 4 × Fin k ≃ Fin (4 * k) := finProdFinEquiv
theorem sidePanelEquiv2D_def (k : ℕ) : sidePanelEquiv2D k = finProdFinEquiv := rfl
@[simp, grind =] theorem sidePanelEquiv2D_apply (k : ℕ) (sk : Fin 4 × Fin k) :
    sidePanelEquiv2D k sk = finProdFinEquiv sk := rfl

/-- Three-dimensional boundary panel index type `(face, (u, v))` across the 6 faces of a
cubic leaf. -/
abbrev PanelIdx3D (q : ℕ) : Type := Fin 6 × (Fin q × Fin q)

/-- Total cardinality `6 * q ^ 2` of the 3D boundary panel index set. -/
theorem card_panelIdx3D (q : ℕ) : Fintype.card (PanelIdx3D q) = 6 * q ^ 2 := by simp [sq]

/-- Equivalence between `PanelIdx3D q` and `Fin (6 * q ^ 2)`. -/
def panelEquiv3D (q : ℕ) : PanelIdx3D q ≃ Fin (6 * q ^ 2) :=
  ((Equiv.refl (Fin 6)).prodCongr finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by ring)))
theorem panelEquiv3D_def (q : ℕ) :
    panelEquiv3D q = ((Equiv.refl (Fin 6)).prodCongr finProdFinEquiv).trans
      (finProdFinEquiv.trans (finCongr (by ring))) := rfl
@[simp, grind =] theorem panelEquiv3D_apply (q : ℕ) (fuv : PanelIdx3D q) :
    panelEquiv3D q fuv = (((Equiv.refl (Fin 6)).prodCongr finProdFinEquiv).trans
      (finProdFinEquiv.trans (finCongr (by ring)))) fuv := rfl

/-! ### Section 3: 1D, 2D, and 3D Spectral Differentiation Operators -/

/-- Injectivity of `Polynomial.Chebyshev.cglNode p` for `1 ≤ p`. -/
theorem injective_cglNode_of_one_le {p : ℕ} (hp : 1 ≤ p) :
    Function.Injective (Polynomial.Chebyshev.cglNode p) := by
  by_cases hp2 : 2 ≤ p
  · exact Polynomial.Chebyshev.injective_cglNode hp2
  · have hp1 : p = 1 := by omega
    subst hp1; exact Function.injective_of_subsingleton _

/-- One-dimensional `p × p` CGL spectral collocation differentiation matrix on `[-1, 1]`. -/
noncomputable def cglDiff1D (p : ℕ) : Matrix (Fin p) (Fin p) ℝ :=
  Lagrange.collocationDiffMatrix (Polynomial.Chebyshev.cglNode p) (Polynomial.Chebyshev.cglNode p)
theorem cglDiff1D_def (p : ℕ) : cglDiff1D p = Lagrange.collocationDiffMatrix
    (Polynomial.Chebyshev.cglNode p) (Polynomial.Chebyshev.cglNode p) := rfl
@[simp, grind =] theorem cglDiff1D_apply (p : ℕ) (i j : Fin p) : cglDiff1D p i j =
    Lagrange.collocationDiffMatrix (Polynomial.Chebyshev.cglNode p)
      (Polynomial.Chebyshev.cglNode p) i j := rfl

/-- Exact polynomial derivative reproduction for `cglDiff1D` on polynomials of degree `≤ p - 1`. -/
theorem cglDiff1D_mulVec_eval_poly {p : ℕ} (hp : 1 ≤ p) {poly : ℝ[X]}
    (hdeg : poly.natDegree ≤ p - 1) :
    cglDiff1D p *ᵥ (fun i ↦ poly.eval (Polynomial.Chebyshev.cglNode p i)) =
      fun j ↦ poly.derivative.eval (Polynomial.Chebyshev.cglNode p j) := by
  have hlt : poly.natDegree < p := by omega
  have hdeg' : poly.degree < p :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
  exact Lagrange.collocationDiffMatrix_mulVec_eval_poly (injective_cglNode_of_one_le hp) _ hdeg'

/-- Zero row-sum property of `cglDiff1D` for `1 ≤ p`. -/
theorem cglDiff1D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : cglDiff1D p *ᵥ (fun _ ↦ 1) = 0 :=
  Lagrange.collocationDiffMatrix_mulVec_one (injective_cglNode_of_one_le hp) _

private lemma reindex2D_kronecker_mulVec_one (p : ℕ) (A B : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.reindex (gridEquiv2D p) (gridEquiv2D p) (A ⊗ₖ B)) *ᵥ (fun _ ↦ 1) =
      fun idx ↦ (A *ᵥ (fun _ ↦ 1)) ((gridEquiv2D p).symm idx).1 *
        (B *ᵥ (fun _ ↦ 1)) ((gridEquiv2D p).symm idx).2 := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, mul_one]
  rw [← Equiv.sum_comp (gridEquiv2D p)]
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Two-dimensional partial differentiation matrix `∂_{x₁}` on the `p × p` CGL grid. -/
noncomputable def diffX2D (p : ℕ) : Matrix (Fin (p ^ 2)) (Fin (p ^ 2)) ℝ :=
  Matrix.reindex (gridEquiv2D p) (gridEquiv2D p) (cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
theorem diffX2D_def (p : ℕ) : diffX2D p = Matrix.reindex (gridEquiv2D p) (gridEquiv2D p)
    (cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := rfl
@[simp, grind =] theorem diffX2D_apply (p : ℕ) (r c : Fin (p ^ 2)) : diffX2D p r c =
    (Matrix.reindex (gridEquiv2D p) (gridEquiv2D p)
      (cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) r c := rfl

/-- Two-dimensional partial differentiation matrix `∂_{x₂}` on the `p × p` CGL grid. -/
noncomputable def diffY2D (p : ℕ) : Matrix (Fin (p ^ 2)) (Fin (p ^ 2)) ℝ :=
  Matrix.reindex (gridEquiv2D p) (gridEquiv2D p) ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p)
theorem diffY2D_def (p : ℕ) : diffY2D p = Matrix.reindex (gridEquiv2D p) (gridEquiv2D p)
    ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p) := rfl
@[simp, grind =] theorem diffY2D_apply (p : ℕ) (r c : Fin (p ^ 2)) : diffY2D p r c =
    (Matrix.reindex (gridEquiv2D p) (gridEquiv2D p)
      ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p)) r c := rfl

/-- Two-dimensional spectral Laplacian `Δ = ∂_{x₁}^2 + ∂_{x₂}^2` on the `p × p` CGL grid. -/
noncomputable def laplacian2D (p : ℕ) : Matrix (Fin (p ^ 2)) (Fin (p ^ 2)) ℝ :=
  diffX2D p * diffX2D p + diffY2D p * diffY2D p
theorem laplacian2D_def (p : ℕ) :
    laplacian2D p = diffX2D p * diffX2D p + diffY2D p * diffY2D p := rfl
@[simp, grind =] theorem laplacian2D_apply (p : ℕ) (r c : Fin (p ^ 2)) :
    laplacian2D p r c = (diffX2D p * diffX2D p + diffY2D p * diffY2D p) r c := rfl

/-- Two-dimensional variable-coefficient second-order elliptic collocation operator. -/
noncomputable def ellipticOp2D (p : ℕ) (a11 a12 a22 b1 b2 c0 : Fin (p ^ 2) → ℝ) :
    Matrix (Fin (p ^ 2)) (Fin (p ^ 2)) ℝ :=
  Matrix.diagonal a11 * (diffX2D p * diffX2D p) +
    Matrix.diagonal a12 * (diffX2D p * diffY2D p) +
    Matrix.diagonal a22 * (diffY2D p * diffY2D p) +
    Matrix.diagonal b1 * diffX2D p +
    Matrix.diagonal b2 * diffY2D p +
    Matrix.diagonal c0
theorem ellipticOp2D_def (p : ℕ) (a11 a12 a22 b1 b2 c0 : Fin (p ^ 2) → ℝ) :
    ellipticOp2D p a11 a12 a22 b1 b2 c0 =
      Matrix.diagonal a11 * (diffX2D p * diffX2D p) +
        Matrix.diagonal a12 * (diffX2D p * diffY2D p) +
        Matrix.diagonal a22 * (diffY2D p * diffY2D p) +
        Matrix.diagonal b1 * diffX2D p +
        Matrix.diagonal b2 * diffY2D p +
        Matrix.diagonal c0 := rfl
@[simp, grind =] theorem ellipticOp2D_apply (p : ℕ) (a11 a12 a22 b1 b2 c0 : Fin (p ^ 2) → ℝ)
    (r c : Fin (p ^ 2)) :
    ellipticOp2D p a11 a12 a22 b1 b2 c0 r c =
      (Matrix.diagonal a11 * (diffX2D p * diffX2D p) +
        Matrix.diagonal a12 * (diffX2D p * diffY2D p) +
        Matrix.diagonal a22 * (diffY2D p * diffY2D p) +
        Matrix.diagonal b1 * diffX2D p +
        Matrix.diagonal b2 * diffY2D p +
        Matrix.diagonal c0) r c := rfl

/-- Zero row-sum of `diffX2D` for `1 ≤ p`. -/
theorem diffX2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : diffX2D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffX2D_def, reindex2D_kronecker_mulVec_one, cglDiff1D_mulVec_one hp]; ext idx; simp

/-- Zero row-sum of `diffY2D` for `1 ≤ p`. -/
theorem diffY2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : diffY2D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffY2D_def, reindex2D_kronecker_mulVec_one, cglDiff1D_mulVec_one hp]; ext idx; simp

/-- Zero row-sum of `laplacian2D` for `1 ≤ p`. -/
theorem laplacian2D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : laplacian2D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [laplacian2D_def, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    diffX2D_mulVec_one hp, diffY2D_mulVec_one hp, Matrix.mulVec_zero]; simp

private lemma reindex3D_kronecker_mulVec_one (p : ℕ) (A B C : Matrix (Fin p) (Fin p) ℝ) :
    (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p) ((A ⊗ₖ B) ⊗ₖ C)) *ᵥ (fun _ ↦ 1) =
      fun idx ↦ (A *ᵥ (fun _ ↦ 1)) ((gridEquiv3D p).symm idx).1.1 *
        (B *ᵥ (fun _ ↦ 1)) ((gridEquiv3D p).symm idx).1.2 *
        (C *ᵥ (fun _ ↦ 1)) ((gridEquiv3D p).symm idx).2 := by
  ext idx
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, mul_one]
  rw [← Equiv.sum_comp (gridEquiv3D p)]
  simp only [Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  simp_rw [show ∀ i j k a b c : Fin p,
      (A i a * B j b) * C k c = A i a * (B j b * C k c) from fun _ _ _ _ _ _ ↦ by ring]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Three-dimensional partial differentiation matrix `∂_{x₁}` on the `p × p × p` CGL grid. -/
noncomputable def diffX3D (p : ℕ) : Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    ((cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
theorem diffX3D_def (p : ℕ) : diffX3D p = Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    ((cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := rfl
@[simp, grind =] theorem diffX3D_apply (p : ℕ) (r c : Fin (p ^ 3)) :
    diffX3D p r c =
      (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
        ((cglDiff1D p ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ))) r c := rfl

/-- Three-dimensional partial differentiation matrix `∂_{x₂}` on the `p × p × p` CGL grid. -/
noncomputable def diffY3D (p : ℕ) : Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
theorem diffY3D_def (p : ℕ) : diffY3D p = Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) := rfl
@[simp, grind =] theorem diffY3D_apply (p : ℕ) (r c : Fin (p ^ 3)) :
    diffY3D p r c =
      (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
        (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ cglDiff1D p) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ))) r c := rfl

/-- Three-dimensional partial differentiation matrix `∂_{x₃}` on the `p × p × p` CGL grid. -/
noncomputable def diffZ3D (p : ℕ) : Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ cglDiff1D p)
theorem diffZ3D_def (p : ℕ) : diffZ3D p = Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
    (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ cglDiff1D p) := rfl
@[simp, grind =] theorem diffZ3D_apply (p : ℕ) (r c : Fin (p ^ 3)) :
    diffZ3D p r c =
      (Matrix.reindex (gridEquiv3D p) (gridEquiv3D p)
        (((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) ⊗ₖ
          cglDiff1D p)) r c := rfl

/-- Three-dimensional spectral Laplacian `Δ = ∂_{x₁}^2 + ∂_{x₂}^2 + ∂_{x₃}^2` on the
`p × p × p` CGL grid. -/
noncomputable def laplacian3D (p : ℕ) : Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  diffX3D p * diffX3D p + diffY3D p * diffY3D p + diffZ3D p * diffZ3D p
theorem laplacian3D_def (p : ℕ) :
    laplacian3D p = diffX3D p * diffX3D p + diffY3D p * diffY3D p + diffZ3D p * diffZ3D p := rfl
@[simp, grind =] theorem laplacian3D_apply (p : ℕ) (r c : Fin (p ^ 3)) :
    laplacian3D p r c =
      (diffX3D p * diffX3D p + diffY3D p * diffY3D p + diffZ3D p * diffZ3D p) r c := rfl

/-- Three-dimensional variable-coefficient second-order elliptic collocation operator. -/
noncomputable def ellipticOp3D (p : ℕ) (a11 a22 a33 b1 b2 b3 c0 : Fin (p ^ 3) → ℝ) :
    Matrix (Fin (p ^ 3)) (Fin (p ^ 3)) ℝ :=
  Matrix.diagonal a11 * (diffX3D p * diffX3D p) +
    Matrix.diagonal a22 * (diffY3D p * diffY3D p) +
    Matrix.diagonal a33 * (diffZ3D p * diffZ3D p) +
    Matrix.diagonal b1 * diffX3D p +
    Matrix.diagonal b2 * diffY3D p +
    Matrix.diagonal b3 * diffZ3D p +
    Matrix.diagonal c0
theorem ellipticOp3D_def (p : ℕ) (a11 a22 a33 b1 b2 b3 c0 : Fin (p ^ 3) → ℝ) :
    ellipticOp3D p a11 a22 a33 b1 b2 b3 c0 =
      Matrix.diagonal a11 * (diffX3D p * diffX3D p) +
        Matrix.diagonal a22 * (diffY3D p * diffY3D p) +
        Matrix.diagonal a33 * (diffZ3D p * diffZ3D p) +
        Matrix.diagonal b1 * diffX3D p +
        Matrix.diagonal b2 * diffY3D p +
        Matrix.diagonal b3 * diffZ3D p +
        Matrix.diagonal c0 := rfl
@[simp, grind =] theorem ellipticOp3D_apply (p : ℕ) (a11 a22 a33 b1 b2 b3 c0 : Fin (p ^ 3) → ℝ)
    (r c : Fin (p ^ 3)) :
    ellipticOp3D p a11 a22 a33 b1 b2 b3 c0 r c =
      (Matrix.diagonal a11 * (diffX3D p * diffX3D p) +
        Matrix.diagonal a22 * (diffY3D p * diffY3D p) +
        Matrix.diagonal a33 * (diffZ3D p * diffZ3D p) +
        Matrix.diagonal b1 * diffX3D p +
        Matrix.diagonal b2 * diffY3D p +
        Matrix.diagonal b3 * diffZ3D p +
        Matrix.diagonal c0) r c := rfl

/-- Zero row-sum of `diffX3D` for `1 ≤ p`. -/
theorem diffX3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : diffX3D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffX3D_def, reindex3D_kronecker_mulVec_one, cglDiff1D_mulVec_one hp]; ext idx; simp

/-- Zero row-sum of `diffY3D` for `1 ≤ p`. -/
theorem diffY3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : diffY3D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffY3D_def, reindex3D_kronecker_mulVec_one, cglDiff1D_mulVec_one hp]; ext idx; simp

/-- Zero row-sum of `diffZ3D` for `1 ≤ p`. -/
theorem diffZ3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : diffZ3D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [diffZ3D_def, reindex3D_kronecker_mulVec_one, cglDiff1D_mulVec_one hp]; ext idx; simp

/-- Zero row-sum of `laplacian3D` for `1 ≤ p`. -/
theorem laplacian3D_mulVec_one {p : ℕ} (hp : 1 ≤ p) : laplacian3D p *ᵥ (fun _ ↦ 1) = 0 := by
  rw [laplacian3D_def, Matrix.add_mulVec, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    diffX3D_mulVec_one hp, diffY3D_mulVec_one hp, diffZ3D_mulVec_one hp, Matrix.mulVec_zero]; simp

/-! ### Section 4: 1D Lagrange Panel Interpolation Matrices -/

/-- One-dimensional Lagrange interpolation matrix from `q` Gauss--Legendre nodes to `p` CGL
nodes on `[-1, 1]`. -/
noncomputable def glToCgl1D (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (glNode q) j).eval (Polynomial.Chebyshev.cglNode p i)
theorem glToCgl1D_def (p q : ℕ) : glToCgl1D p q = Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (glNode q) j).eval (Polynomial.Chebyshev.cglNode p i) := rfl
@[simp, grind =] theorem glToCgl1D_apply (p q : ℕ) (i : Fin p) (j : Fin q) : glToCgl1D p q i j =
    (Lagrange.basis Finset.univ (glNode q) j).eval (Polynomial.Chebyshev.cglNode p i) := rfl

/-- One-dimensional Lagrange interpolation matrix from `p` CGL nodes to `q` Gauss--Legendre
nodes on `[-1, 1]`. -/
noncomputable def cglToGl1D (p q : ℕ) : Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval (glNode q i)
theorem cglToGl1D_def (p q : ℕ) : cglToGl1D p q = Matrix.of fun i j ↦
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval (glNode q i) := rfl
@[simp, grind =] theorem cglToGl1D_apply (p q : ℕ) (i : Fin q) (j : Fin p) : cglToGl1D p q i j =
    (Lagrange.basis Finset.univ (Polynomial.Chebyshev.cglNode p) j).eval (glNode q i) := rfl

/-- Exact polynomial reproduction for `glToCgl1D` on polynomials of degree `< q` (`1 ≤ q`). -/
theorem glToCgl1D_mulVec_eval_poly (p : ℕ) {q : ℕ} (hq : 1 ≤ q) {poly : ℝ[X]}
    (hdeg : poly.natDegree < q) :
    glToCgl1D p q *ᵥ (fun j ↦ poly.eval (glNode q j)) =
      fun i ↦ poly.eval (Polynomial.Chebyshev.cglNode p i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq; ext i
  have hrec := Lagrange.nodalReconstruct_eval_poly (injective_glNode (m + 1))
    (by omega : poly.natDegree ≤ m) (Polynomial.Chebyshev.cglNode p i)
  simpa [Matrix.mulVec, dotProduct, glToCgl1D_apply, Lagrange.nodalReconstruct_apply,
    smul_eq_mul, mul_comm] using hrec

/-- Constant row-sum `1` for `glToCgl1D` when `1 ≤ q`. -/
theorem glToCgl1D_mulVec_one (p : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    glToCgl1D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  simpa using glToCgl1D_mulVec_eval_poly p hq (poly := 1)
    (by rw [Polynomial.natDegree_one]; omega)

/-- Exact polynomial reproduction for `cglToGl1D` on polynomials of degree `< p` (`1 ≤ p`). -/
theorem cglToGl1D_mulVec_eval_poly {p : ℕ} (hp : 1 ≤ p) (q : ℕ) {poly : ℝ[X]}
    (hdeg : poly.natDegree < p) :
    cglToGl1D p q *ᵥ (fun j ↦ poly.eval (Polynomial.Chebyshev.cglNode p j)) =
      fun i ↦ poly.eval (glNode q i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp; ext i
  have hrec := Lagrange.nodalReconstruct_eval_poly (injective_cglNode_of_one_le (Nat.succ_pos m))
    (by omega : poly.natDegree ≤ m) (glNode q i)
  simpa [Matrix.mulVec, dotProduct, cglToGl1D_apply, Lagrange.nodalReconstruct_apply,
    smul_eq_mul, mul_comm] using hrec

/-- Constant row-sum `1` for `cglToGl1D` when `1 ≤ p`. -/
theorem cglToGl1D_mulVec_one {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    cglToGl1D p q *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  simpa using cglToGl1D_mulVec_eval_poly hp q (poly := 1)
    (by rw [Polynomial.natDegree_one]; omega)

end Papers.arxiv_2503_17535
