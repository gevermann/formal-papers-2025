module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Chan Zhao, "Classification of
   three-dimensional Nijenhuis Leibniz algebras", arXiv:2507.12692 (v1),
   https://arxiv.org/abs/2507.12692v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Algebra.NonAssociative.Leibniz.Nijenhuis
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Three-Dimensional Real Leibniz Algebras and Nijenhuis Operators

This module defines the thirteen families of three-dimensional real left Leibniz algebras
classified by Ayupov, Omirov, and Rakhimov and studied in Ma and Zhao (`arXiv:2507.12692v1`),
equips each of them with canonical `LeftLeibnizRing` and `LeftLeibnizAlgebra ℝ` instances,
characterizes Nijenhuis operators via `LeftLeibnizAlgebra.IsNijenhuisOp`, establishes the
one-to-one matrix/parameter correspondence on the basis `{e, f, g}`, and records the Nijenhuis
Leibniz bialgebra compatibility conditions, `S`-admissibility condition, classical Leibniz
Yang–Baxter equation, co-Nijenhuis operator identity, and triangular cobracket from Section 3.

## Main declarations

- `Papers.arxiv_2507_12692.Leibniz3D`, `Papers.arxiv_2507_12692.Alg1` ..
  `Papers.arxiv_2507_12692.Alg13`: the thirteen three-dimensional real left Leibniz algebras on
  basis `{e, f, g}`.
- `Papers.arxiv_2507_12692.IsNijenhuisOp`, `Papers.arxiv_2507_12692.isNijenhuisOp_iff`:
  transparent recalls of `LeftLeibnizAlgebra.IsNijenhuisOp` and its bracket characterization.
- `Papers.arxiv_2507_12692.NParams`, `Papers.arxiv_2507_12692.NParams.opEquivParams`,
  `Papers.arxiv_2507_12692.NParams.opEquivMatrix`: coordinate parameterization of linear
  endomorphisms on `{e, f, g}` and `3 × 3` matrix correspondence.
- `Papers.arxiv_2507_12692.IsNijenhuisLeibnizBialgebraCompat`,
  `Papers.arxiv_2507_12692.IsCoNijenhuisOp`, `Papers.arxiv_2507_12692.IsSAdmissible`,
  `Papers.arxiv_2507_12692.IsCLYBeSolution`, `Papers.arxiv_2507_12692.triangularCobracket`,
  `Papers.arxiv_2507_12692.alg5_triangular_section3_witness`:
  Nijenhuis Leibniz bialgebra compatibility equations, co-Nijenhuis condition, `S`-admissibility,
  classical Leibniz Yang–Baxter equation, triangular cobracket, and unconditional non-degenerate
  witness from Section 3.

## Source correspondence

- `NijOperatorsOn3-DLeibAlgs.tex`, Section 1 (lines 212–225):
  `LeftLeibnizRing`, `LeftLeibnizAlgebra`, `IsNijenhuisOp`, `isNijenhuisOp_iff`.
- `NijOperatorsOn3-DLeibAlgs.tex`, Section 2 (lines 229–248) and
  multiplication tables in `\label{thm:3nb1}`–`\label{thm:3nb13}`: `Leibniz3D`, `Alg1`..`Alg13`,
  `NParams`, `NParams.opEquivParams`, `NParams.opEquivMatrix`, `Leibniz3D.span_basisVec`,
  `Leibniz3D.isNijenhuisOp_iff_basis`.
- `NijOperatorsOn3-DLeibAlgs.tex`, Section 3, `\label{de:yy}`
  (lines 2440–2473): `IsNijenhuisLeibnizBialgebraCompat`, `IsCoNijenhuisOp`, `IsSAdmissible`,
  `clybe12_23`, `clybe13_23`, `clybe12_13`, `clybe13_12`, `IsCLYBeSolution`,
  `triangularCobracket`, `alg5_triangular_section3_witness`.

## Formalization notes

None in the definitions and multiplication tables formalized here; see
`Papers/arxiv_2507_12692/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2507_12692/Errata.lean` for three statement discrepancies in Theorems 2.1, 2.2, and
2.9.
-/

@[expose] public section

namespace Papers.arxiv_2507_12692

open scoped TensorProduct

/-! ### Nijenhuis operators on left Leibniz algebras -/

/-- A linear endomorphism `N : L →ₗ[R] L` of a left Leibniz `R`-algebra `L` is a *Nijenhuis
operator* if its Nijenhuis torsion with respect to the Leibniz bracket vanishes. -/
abbrev IsNijenhuisOp {R L : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (N : L →ₗ[R] L) : Prop :=
  LeftLeibnizAlgebra.IsNijenhuisOp R L N

/-- Characterization of `IsNijenhuisOp N` by the defining operator identity
`⁅N x, N y⁆ + N (N ⁅x, y⁆) = N ⁅N x, y⁆ + N ⁅x, N y⁆`. -/
theorem isNijenhuisOp_iff {R L : Type*} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
    (N : L →ₗ[R] L) :
    IsNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ + N (N ⁅x, y⁆) = N ⁅N x, y⁆ + N ⁅x, N y⁆ :=
  LeftLeibnizAlgebra.isNijenhuisOp_iff R L N

/-! ### The thirteen three-dimensional real left Leibniz algebras -/

/-- Underlying vector space `ℝ³` carrying the `idx`-th (`idx : Fin 13`) three-dimensional real
left Leibniz algebra with scalar parameter `α : ℝ`. -/
def Leibniz3D (_idx : Fin 13) (_α : ℝ) : Type := Fin 3 → ℝ

namespace Leibniz3D

section VectorSpace

variable {idx : Fin 13} {α : ℝ}

instance instAddCommGroup : AddCommGroup (Leibniz3D idx α) :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℝ))

instance instModule : Module ℝ (Leibniz3D idx α) :=
  inferInstanceAs (Module ℝ (Fin 3 → ℝ))

/-- Canonical `ℝ`-linear equivalence between `Fin 3 → ℝ` and `Leibniz3D idx α`. -/
def ofVec (idx : Fin 13) (α : ℝ) : (Fin 3 → ℝ) ≃ₗ[ℝ] Leibniz3D idx α :=
  LinearEquiv.refl ℝ (Fin 3 → ℝ)

/-- Extensionality for elements of `Leibniz3D idx α` by coordinates. -/
@[ext] theorem ext {x y : Leibniz3D idx α} (h : ∀ i : Fin 3, (ofVec idx α).symm x i =
    (ofVec idx α).symm y i) : x = y :=
  funext h

/-- First standard basis vector `e` of `Leibniz3D idx α`. -/
def e : Leibniz3D idx α := ofVec idx α (Pi.single 0 1)

/-- Second standard basis vector `f` of `Leibniz3D idx α`. -/
def f : Leibniz3D idx α := ofVec idx α (Pi.single 1 1)

/-- Third standard basis vector `g` of `Leibniz3D idx α`. -/
def g : Leibniz3D idx α := ofVec idx α (Pi.single 2 1)

/-- Standard basis family `(e, f, g)` indexed by `Fin 3`. -/
def basisVec : Fin 3 → Leibniz3D idx α
  | 0 => e
  | 1 => f
  | 2 => g

@[simp] theorem basisVec_zero : (basisVec 0 : Leibniz3D idx α) = e := rfl
@[simp] theorem basisVec_one : (basisVec 1 : Leibniz3D idx α) = f := rfl
@[simp] theorem basisVec_two : (basisVec 2 : Leibniz3D idx α) = g := rfl

@[simp] theorem symm_e (i : Fin 3) :
    (ofVec idx α).symm (e : Leibniz3D idx α) i = if i = 0 then 1 else 0 := by
  simp [e, Pi.single_apply]

@[simp] theorem symm_f (i : Fin 3) :
    (ofVec idx α).symm (f : Leibniz3D idx α) i = if i = 1 then 1 else 0 := by
  simp [f, Pi.single_apply]

@[simp] theorem symm_g (i : Fin 3) :
    (ofVec idx α).symm (g : Leibniz3D idx α) i = if i = 2 then 1 else 0 := by
  simp [g, Pi.single_apply]

/-- Decomposition of any element `x : Leibniz3D idx α` in the basis `{e, f, g}`. -/
theorem eq_smul_basis (x : Leibniz3D idx α) :
    x = (ofVec idx α).symm x 0 • (e : Leibniz3D idx α) +
      (ofVec idx α).symm x 1 • (f : Leibniz3D idx α) +
      (ofVec idx α).symm x 2 • (g : Leibniz3D idx α) := by
  apply ext; intro i
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    symm_e, symm_f, symm_g]
  fin_cases i <;> simp

/-- Coordinatewise bracket formulas for the thirteen three-dimensional real Leibniz algebras. -/
def rawBracket (idx : Fin 13) (α : ℝ) (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match idx with
  | 0 => ![u 1 * v 1 - 2 * u 2 * v 0, u 1 * v 2 - u 2 * v 1, 0]
  | 1 => ![u 2 * v 0 + u 2 * v 2, u 2 * v 0, 0]
  | 2 => ![α * u 2 * v 0, u 1 * v 2 - u 2 * v 1, 0]
  | 3 => ![u 2 * v 2, u 1 * v 2 - u 2 * v 1, 0]
  | 4 => ![u 1 * v 1 + u 2 * v 2, 0, 0]
  | 5 => ![u 1 * v 1 - u 2 * v 2, 0, 0]
  | 6 => ![u 1 * v 1 + u 2 * v 1 + α * u 2 * v 2, 0, 0]
  | 7 => ![u 2 * v 1, 0, 0]
  | 8 => ![u 2 * v 1, u 2 * v 0, 0]
  | 9 => ![-u 2 * v 1, u 2 * v 0, 0]
  | 10 => ![α * u 2 * v 1, u 2 * v 0 + u 2 * v 1, 0]
  | 11 => ![u 2 * v 2, u 2 * v 0, 0]
  | 12 => ![u 2 * v 0, u 2 * v 1, 0]

instance instBracket : Bracket (Leibniz3D idx α) (Leibniz3D idx α) where
  bracket x y := ofVec idx α (rawBracket idx α ((ofVec idx α).symm x) ((ofVec idx α).symm y))

/-- Coordinate formula for the bracket on `Leibniz3D idx α`. -/
theorem bracket_def (x y : Leibniz3D idx α) :
    ⁅x, y⁆ = ofVec idx α (rawBracket idx α ((ofVec idx α).symm x) ((ofVec idx α).symm y)) := rfl

/-- Left additivity of `rawBracket`. -/
theorem rawBracket_add_left (idx : Fin 13) (α : ℝ) (u₁ u₂ v : Fin 3 → ℝ) :
    rawBracket idx α (u₁ + u₂) v = rawBracket idx α u₁ v + rawBracket idx α u₂ v := by
  ext i
  fin_cases idx <;> fin_cases i <;> simp [rawBracket] <;> ring

/-- Right additivity of `rawBracket`. -/
theorem rawBracket_add_right (idx : Fin 13) (α : ℝ) (u v₁ v₂ : Fin 3 → ℝ) :
    rawBracket idx α u (v₁ + v₂) = rawBracket idx α u v₁ + rawBracket idx α u v₂ := by
  ext i
  fin_cases idx <;> fin_cases i <;> simp [rawBracket] <;> ring

/-- Left scalar compatibility of `rawBracket`. -/
theorem rawBracket_smul_left (idx : Fin 13) (α r : ℝ) (u v : Fin 3 → ℝ) :
    rawBracket idx α (r • u) v = r • rawBracket idx α u v := by
  ext i
  fin_cases idx <;> fin_cases i <;> simp [rawBracket] <;> ring

/-- Right scalar compatibility of `rawBracket`. -/
theorem rawBracket_smul_right (idx : Fin 13) (α r : ℝ) (u v : Fin 3 → ℝ) :
    rawBracket idx α u (r • v) = r • rawBracket idx α u v := by
  ext i
  fin_cases idx <;> fin_cases i <;> simp [rawBracket] <;> ring

/-- Left Leibniz identity for `rawBracket`. -/
theorem rawBracket_leibniz (idx : Fin 13) (α : ℝ) (u v w : Fin 3 → ℝ) :
    rawBracket idx α u (rawBracket idx α v w) =
      rawBracket idx α (rawBracket idx α u v) w + rawBracket idx α v (rawBracket idx α u w) := by
  ext i
  fin_cases idx <;> fin_cases i <;> simp [rawBracket] <;> ring

/-- Every `Leibniz3D idx α` is a left Leibniz ring. -/
instance instLeftLeibnizRing : LeftLeibnizRing (Leibniz3D idx α) where
  add_lie x y z := (ofVec idx α).symm.injective <| by
    simp only [bracket_def, LinearEquiv.symm_apply_apply, map_add]
    exact rawBracket_add_left idx α _ _ _
  lie_add x y z := (ofVec idx α).symm.injective <| by
    simp only [bracket_def, LinearEquiv.symm_apply_apply, map_add]
    exact rawBracket_add_right idx α _ _ _
  leibniz_lie x y z := (ofVec idx α).symm.injective <| by
    simp only [bracket_def, LinearEquiv.symm_apply_apply, map_add]
    exact rawBracket_leibniz idx α _ _ _

/-- Every `Leibniz3D idx α` is a left Leibniz algebra over `ℝ`. -/
instance instLeftLeibnizAlgebra : LeftLeibnizAlgebra ℝ (Leibniz3D idx α) where
  smul_lie r x y := (ofVec idx α).symm.injective <| by
    simp [bracket_def, rawBracket_smul_left]
  lie_smul r x y := (ofVec idx α).symm.injective <| by
    simp [bracket_def, rawBracket_smul_right]

/-- The standard basis vectors `{e, f, g}` span `Leibniz3D idx α`. -/
theorem span_basisVec :
    Submodule.span ℝ (Set.range (basisVec : Fin 3 → Leibniz3D idx α)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [eq_smul_basis x]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- Reduction of `IsNijenhuisOp N` on `Leibniz3D idx α` to the nine basis pairs `(i, j)`. -/
theorem isNijenhuisOp_iff_basis (N : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) :
    IsNijenhuisOp N ↔
      ∀ i j : Fin 3,
        ⁅N (basisVec i : Leibniz3D idx α), N (basisVec j)⁆ +
          N (N ⁅(basisVec i : Leibniz3D idx α), basisVec j⁆) =
          N ⁅(N (basisVec i : Leibniz3D idx α)), basisVec j⁆ +
            N ⁅(basisVec i : Leibniz3D idx α), N (basisVec j)⁆ :=
  LeftLeibnizAlgebra.isNijenhuisOp_iff_spanning basisVec span_basisVec N

end VectorSpace

end Leibniz3D

/-! ### Named abbreviations for the thirteen three-dimensional Leibniz algebras -/

/-- Type 1 three-dimensional Leibniz algebra (`[f,f]=e, [f,g]=f, [g,e]=-2e, [g,f]=-f`). -/
abbrev Alg1 : Type := Leibniz3D 0 0

/-- Type 2 three-dimensional Leibniz algebra (`[g,e]=e+f, [g,g]=e`). -/
abbrev Alg2 : Type := Leibniz3D 1 0

/-- Type 3 three-dimensional Leibniz algebra (`[f,g]=f, [g,e]=α e, [g,f]=-f`). -/
abbrev Alg3 (α : ℝ) : Type := Leibniz3D 2 α

/-- Type 4 three-dimensional Leibniz algebra (`[f,g]=f, [g,f]=-f, [g,g]=e`). -/
abbrev Alg4 : Type := Leibniz3D 3 0

/-- Type 5 three-dimensional Leibniz algebra (`[f,f]=e, [g,g]=e`). -/
abbrev Alg5 : Type := Leibniz3D 4 0

/-- Type 6 three-dimensional Leibniz algebra (`[f,f]=e, [g,g]=-e`). -/
abbrev Alg6 : Type := Leibniz3D 5 0

/-- Type 7 three-dimensional Leibniz algebra (`[f,f]=e, [g,f]=e, [g,g]=α e`). -/
abbrev Alg7 (α : ℝ) : Type := Leibniz3D 6 α

/-- Type 8 three-dimensional Leibniz algebra (`[g,f]=e`). -/
abbrev Alg8 : Type := Leibniz3D 7 0

/-- Type 9 three-dimensional Leibniz algebra (`[g,e]=f, [g,f]=e`). -/
abbrev Alg9 : Type := Leibniz3D 8 0

/-- Type 10 three-dimensional Leibniz algebra (`[g,e]=f, [g,f]=-e`). -/
abbrev Alg10 : Type := Leibniz3D 9 0

/-- Type 11 three-dimensional Leibniz algebra (`[g,e]=f, [g,f]=α e + f`). -/
abbrev Alg11 (α : ℝ) : Type := Leibniz3D 10 α

/-- Type 12 three-dimensional Leibniz algebra (`[g,e]=f, [g,g]=e`). -/
abbrev Alg12 : Type := Leibniz3D 11 0

/-- Type 13 three-dimensional Leibniz algebra (`[g,e]=e, [g,f]=f`). -/
abbrev Alg13 : Type := Leibniz3D 12 0

/-! ### Parameterization of linear endomorphisms on `{e, f, g}` -/

/-- Nine scalar parameters `(k₁, k₂, k₃, ℓ₁, ℓ₂, ℓ₃, p₁, p₂, p₃)` representing a linear
endomorphism `N` of a three-dimensional Leibniz algebra on the basis `{e, f, g}`:
`N e = k₁ e + k₂ f + k₃ g`, `N f = ℓ₁ e + ℓ₂ f + ℓ₃ g`, `N g = p₁ e + p₂ f + p₃ g`. -/
@[ext]
structure NParams where
  /-- Coefficient of `e` in `N e`. -/
  k₁ : ℝ
  /-- Coefficient of `f` in `N e`. -/
  k₂ : ℝ
  /-- Coefficient of `g` in `N e`. -/
  k₃ : ℝ
  /-- Coefficient of `e` in `N f`. -/
  ℓ₁ : ℝ
  /-- Coefficient of `f` in `N f`. -/
  ℓ₂ : ℝ
  /-- Coefficient of `g` in `N f`. -/
  ℓ₃ : ℝ
  /-- Coefficient of `e` in `N g`. -/
  p₁ : ℝ
  /-- Coefficient of `f` in `N g`. -/
  p₂ : ℝ
  /-- Coefficient of `g` in `N g`. -/
  p₃ : ℝ

namespace NParams

/-- Equivalence between `NParams` and `Fin 9 → ℝ`. -/
def equivFun : NParams ≃ (Fin 9 → ℝ) where
  toFun a := ![a.k₁, a.k₂, a.k₃, a.ℓ₁, a.ℓ₂, a.ℓ₃, a.p₁, a.p₂, a.p₃]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8⟩
  left_inv a := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

instance instAddCommGroup : AddCommGroup NParams := equivFun.addCommGroup

/-- Additive equivalence between `NParams` and `Fin 9 → ℝ`. -/
def addEquivFun : NParams ≃+ (Fin 9 → ℝ) where
  toEquiv := equivFun
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl

instance instModule : Module ℝ NParams := AddEquiv.module ℝ addEquivFun

@[simp] theorem k₁_add (a b : NParams) : (a + b).k₁ = a.k₁ + b.k₁ := rfl
@[simp] theorem k₂_add (a b : NParams) : (a + b).k₂ = a.k₂ + b.k₂ := rfl
@[simp] theorem k₃_add (a b : NParams) : (a + b).k₃ = a.k₃ + b.k₃ := rfl
@[simp] theorem ℓ₁_add (a b : NParams) : (a + b).ℓ₁ = a.ℓ₁ + b.ℓ₁ := rfl
@[simp] theorem ℓ₂_add (a b : NParams) : (a + b).ℓ₂ = a.ℓ₂ + b.ℓ₂ := rfl
@[simp] theorem ℓ₃_add (a b : NParams) : (a + b).ℓ₃ = a.ℓ₃ + b.ℓ₃ := rfl
@[simp] theorem p₁_add (a b : NParams) : (a + b).p₁ = a.p₁ + b.p₁ := rfl
@[simp] theorem p₂_add (a b : NParams) : (a + b).p₂ = a.p₂ + b.p₂ := rfl
@[simp] theorem p₃_add (a b : NParams) : (a + b).p₃ = a.p₃ + b.p₃ := rfl

@[simp] theorem k₁_smul (r : ℝ) (a : NParams) : (r • a).k₁ = r * a.k₁ := rfl
@[simp] theorem k₂_smul (r : ℝ) (a : NParams) : (r • a).k₂ = r * a.k₂ := rfl
@[simp] theorem k₃_smul (r : ℝ) (a : NParams) : (r • a).k₃ = r * a.k₃ := rfl
@[simp] theorem ℓ₁_smul (r : ℝ) (a : NParams) : (r • a).ℓ₁ = r * a.ℓ₁ := rfl
@[simp] theorem ℓ₂_smul (r : ℝ) (a : NParams) : (r • a).ℓ₂ = r * a.ℓ₂ := rfl
@[simp] theorem ℓ₃_smul (r : ℝ) (a : NParams) : (r • a).ℓ₃ = r * a.ℓ₃ := rfl
@[simp] theorem p₁_smul (r : ℝ) (a : NParams) : (r • a).p₁ = r * a.p₁ := rfl
@[simp] theorem p₂_smul (r : ℝ) (a : NParams) : (r • a).p₂ = r * a.p₂ := rfl
@[simp] theorem p₃_smul (r : ℝ) (a : NParams) : (r • a).p₃ = r * a.p₃ := rfl

/-- Convert `NParams` to the corresponding `3 × 3` matrix from Section 2. -/
def toMatrix (P : NParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![P.k₁, P.k₂, P.k₃], ![P.ℓ₁, P.ℓ₂, P.ℓ₃], ![P.p₁, P.p₂, P.p₃]]

/-- Convert a `3 × 3` matrix back to `NParams`. -/
def ofMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) : NParams :=
  ⟨M 0 0, M 0 1, M 0 2, M 1 0, M 1 1, M 1 2, M 2 0, M 2 1, M 2 2⟩

/-- `ℝ`-linear equivalence between `NParams` and `Matrix (Fin 3) (Fin 3) ℝ`. -/
def equivMatrix : NParams ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv P := by ext <;> rfl
  right_inv M := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  map_smul' r a := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Construct the `ℝ`-linear endomorphism of `Leibniz3D idx α` determined by `P : NParams`. -/
def toEnd (idx : Fin 13) (α : ℝ) (P : NParams) : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α where
  toFun x :=
    let u := (Leibniz3D.ofVec idx α).symm x
    Leibniz3D.ofVec idx α ![
      P.k₁ * u 0 + P.ℓ₁ * u 1 + P.p₁ * u 2,
      P.k₂ * u 0 + P.ℓ₂ * u 1 + P.p₂ * u 2,
      P.k₃ * u 0 + P.ℓ₃ * u 1 + P.p₃ * u 2]
  map_add' x y := Leibniz3D.ext fun i ↦ by
    fin_cases i <;> simp <;> ring
  map_smul' r x := Leibniz3D.ext fun i ↦ by
    fin_cases i <;> simp <;> ring

/-- Extract the nine basis parameters of `N : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α`. -/
def ofEnd {idx : Fin 13} {α : ℝ} (N : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) : NParams where
  k₁ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.e) 0
  k₂ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.e) 1
  k₃ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.e) 2
  ℓ₁ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.f) 0
  ℓ₂ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.f) 1
  ℓ₃ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.f) 2
  p₁ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.g) 0
  p₂ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.g) 1
  p₃ := (Leibniz3D.ofVec idx α).symm (N Leibniz3D.g) 2

@[simp] theorem toEnd_e (idx : Fin 13) (α : ℝ) (P : NParams) :
    toEnd idx α P Leibniz3D.e =
      P.k₁ • Leibniz3D.e + P.k₂ • Leibniz3D.f + P.k₃ • Leibniz3D.g :=
  Leibniz3D.ext fun i ↦ by
    fin_cases i <;> simp [toEnd]

@[simp] theorem toEnd_f (idx : Fin 13) (α : ℝ) (P : NParams) :
    toEnd idx α P Leibniz3D.f =
      P.ℓ₁ • Leibniz3D.e + P.ℓ₂ • Leibniz3D.f + P.ℓ₃ • Leibniz3D.g :=
  Leibniz3D.ext fun i ↦ by
    fin_cases i <;> simp [toEnd]

@[simp] theorem toEnd_g (idx : Fin 13) (α : ℝ) (P : NParams) :
    toEnd idx α P Leibniz3D.g =
      P.p₁ • Leibniz3D.e + P.p₂ • Leibniz3D.f + P.p₃ • Leibniz3D.g :=
  Leibniz3D.ext fun i ↦ by
    fin_cases i <;> simp [toEnd]

@[simp] theorem ofEnd_toEnd (idx : Fin 13) (α : ℝ) (P : NParams) :
    ofEnd (toEnd idx α P) = P := by
  ext <;> simp [ofEnd]

@[simp] theorem toEnd_ofEnd {idx : Fin 13} {α : ℝ}
    (N : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) :
    toEnd idx α (ofEnd N) = N := by
  ext x i
  have hx := Leibniz3D.eq_smul_basis x
  conv_rhs => rw [hx]
  simp only [map_add, map_smul, toEnd, ofEnd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

/-- One-to-one `ℝ`-linear correspondence between linear endomorphisms of `Leibniz3D idx α` and
parameter tuples `NParams` on `{e, f, g}`. -/
def opEquivParams (idx : Fin 13) (α : ℝ) :
    (Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) ≃ₗ[ℝ] NParams where
  toFun := ofEnd
  invFun := toEnd idx α
  left_inv := toEnd_ofEnd
  right_inv := ofEnd_toEnd idx α
  map_add' M N := by ext <;> simp [ofEnd]
  map_smul' r N := by ext <;> simp [ofEnd]

/-- One-to-one `ℝ`-linear correspondence between linear endomorphisms of `Leibniz3D idx α` and
`3 × 3` matrices over `ℝ` (Section 2). -/
def opEquivMatrix (idx : Fin 13) (α : ℝ) :
    (Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) ≃ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  (opEquivParams idx α).trans equivMatrix

/-- Coordinate characterization of `IsNijenhuisOp (toEnd idx α P)` across the nine basis pairs
and three coordinates. -/
theorem isNijenhuisOp_toEnd_iff_coord (idx : Fin 13) (α : ℝ) (P : NParams) :
    IsNijenhuisOp (toEnd idx α P) ↔
      ∀ i j m : Fin 3,
        (Leibniz3D.ofVec idx α).symm
          (⁅toEnd idx α P (Leibniz3D.basisVec i : Leibniz3D idx α),
              toEnd idx α P (Leibniz3D.basisVec j)⁆ +
            toEnd idx α P (toEnd idx α P
              ⁅(Leibniz3D.basisVec i : Leibniz3D idx α), Leibniz3D.basisVec j⁆)) m =
        (Leibniz3D.ofVec idx α).symm
          (toEnd idx α P
              ⁅toEnd idx α P (Leibniz3D.basisVec i : Leibniz3D idx α), Leibniz3D.basisVec j⁆ +
            toEnd idx α P
              ⁅(Leibniz3D.basisVec i : Leibniz3D idx α),
                toEnd idx α P (Leibniz3D.basisVec j)⁆) m := by
  rw [Leibniz3D.isNijenhuisOp_iff_basis]
  exact ⟨fun h i j m ↦ congrArg (fun x ↦ (Leibniz3D.ofVec idx α).symm x m) (h i j),
    fun h i j ↦ Leibniz3D.ext (h i j)⟩

/-- Coordinate characterization of `IsNijenhuisOp N` in terms of `P = ofEnd N`. -/
theorem isNijenhuisOp_iff_coord {idx : Fin 13} {α : ℝ}
    (N : Leibniz3D idx α →ₗ[ℝ] Leibniz3D idx α) :
    IsNijenhuisOp N ↔
      ∀ i j m : Fin 3,
        (Leibniz3D.ofVec idx α).symm
          (⁅toEnd idx α (ofEnd N) (Leibniz3D.basisVec i : Leibniz3D idx α),
              toEnd idx α (ofEnd N) (Leibniz3D.basisVec j)⁆ +
            toEnd idx α (ofEnd N) (toEnd idx α (ofEnd N)
              ⁅(Leibniz3D.basisVec i : Leibniz3D idx α), Leibniz3D.basisVec j⁆)) m =
        (Leibniz3D.ofVec idx α).symm
          (toEnd idx α (ofEnd N)
              ⁅toEnd idx α (ofEnd N) (Leibniz3D.basisVec i : Leibniz3D idx α),
                Leibniz3D.basisVec j⁆ +
            toEnd idx α (ofEnd N)
              ⁅(Leibniz3D.basisVec i : Leibniz3D idx α),
                toEnd idx α (ofEnd N) (Leibniz3D.basisVec j)⁆) m := by
  conv_lhs => rw [← toEnd_ofEnd N]
  exact isNijenhuisOp_toEnd_iff_coord idx α (ofEnd N)

end NParams

/-! ### Section 3: Nijenhuis Leibniz bialgebras and `S`-admissible cLYBe -/

/-- Compatibility conditions from Definition 3.1 of `arXiv:2507.12692v1` for a
Nijenhuis Leibniz algebra `(L, [,], N)` and linear maps `δ : L →ₗ[ℝ] L ⊗[ℝ] L` and
`S : L →ₗ[ℝ] L`.

This structure formalizes condition (2) (`IsNijenhuisOp N`) and the four explicit compatibility
equations (4) from
`\label{de:yy}`, while the Leibniz bialgebra condition (1) and Nijenhuis Leibniz coalgebra
condition (3) are cited from the external manuscript `[MSZ]` in `arXiv:2507.12692v1`. -/
structure IsNijenhuisLeibnizBialgebraCompat {L : Type*} [LeftLeibnizRing L]
    [LeftLeibnizAlgebra ℝ L] (δ : L →ₗ[ℝ] L ⊗[ℝ] L) (N S : L →ₗ[ℝ] L) : Prop where
  /-- Condition (2) of `\label{de:yy}`: `N` is a Nijenhuis operator on `(L, [,])`. -/
  isNijenhuis_left : IsNijenhuisOp N
  /-- Equation `\label{eq:c1}`: `S([N x, y]) + [x, S² y] = [N x, S y] + S([x, S y])`. -/
  compat_bracket_right :
    ∀ x y : L, S ⁅N x, y⁆ + ⁅x, S (S y)⁆ = ⁅N x, S y⁆ + S ⁅x, S y⁆
  /-- Equation `\label{eq:c2}`: `S([x, N y]) + [S² x, y] = [S x, N y] + S([S x, y])`. -/
  compat_bracket_left :
    ∀ x y : L, S ⁅x, N y⁆ + ⁅S (S x), y⁆ = ⁅S x, N y⁆ + S ⁅S x, y⁆
  /-- Equation `\label{eq:j1}`:
  `(S ⊗ id) ∘ δ ∘ N + (id ⊗ N²) ∘ δ = (S ⊗ N) ∘ δ + (id ⊗ N) ∘ δ ∘ N`. -/
  compat_cobracket_right :
    (TensorProduct.map S LinearMap.id).comp (δ.comp N) +
      (TensorProduct.map LinearMap.id (N.comp N)).comp δ =
    (TensorProduct.map S N).comp δ +
      (TensorProduct.map LinearMap.id N).comp (δ.comp N)
  /-- Equation `\label{eq:j2}`:
  `(id ⊗ S) ∘ δ ∘ N + (N² ⊗ id) ∘ δ = (N ⊗ S) ∘ δ + (N ⊗ id) ∘ δ ∘ N`. -/
  compat_cobracket_left :
    (TensorProduct.map LinearMap.id S).comp (δ.comp N) +
      (TensorProduct.map (N.comp N) LinearMap.id).comp δ =
    (TensorProduct.map N S).comp δ +
      (TensorProduct.map N LinearMap.id).comp (δ.comp N)

/-- `S`-admissibility condition on `r ∈ L ⊗[ℝ] L` from Definition 3.1. -/
def IsSAdmissible {L : Type*} [AddCommGroup L] [Module ℝ L]
    (N S : L →ₗ[ℝ] L) (r : L ⊗[ℝ] L) : Prop :=
  TensorProduct.map N LinearMap.id r = TensorProduct.map LinearMap.id S r ∧
    TensorProduct.map S LinearMap.id r = TensorProduct.map LinearMap.id N r

/-- The triangular cobracket `δ_r(x) = -r¹ ⊗ [r², x] + [r², x] ⊗ r¹ + [x, r²] ⊗ r¹` associated
to `r ∈ L ⊗[ℝ] L` in Definition 3.1. -/
def triangularCobracket {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r : L ⊗[ℝ] L) : L →ₗ[ℝ] L ⊗[ℝ] L :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ
      (fun r₁ r₂ : L ↦
        { toFun := fun x ↦ -(r₁ ⊗ₜ[ℝ] ⁅r₂, x⁆) + ⁅r₂, x⁆ ⊗ₜ[ℝ] r₁ + ⁅x, r₂⁆ ⊗ₜ[ℝ] r₁
          map_add' := fun x y ↦ by
            simp only [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie,
              TensorProduct.tmul_add, TensorProduct.add_tmul, neg_add]
            abel
          map_smul' := fun c x ↦ by
            simp only [LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.smul_lie,
              TensorProduct.tmul_smul, TensorProduct.smul_tmul, RingHom.id_apply,
              smul_neg, smul_add] })
      (fun r₁ r₁' r₂ ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TensorProduct.add_tmul, TensorProduct.tmul_add, neg_add]
        abel)
      (fun c r₁ r₂ ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_neg, smul_add])
      (fun r₁ r₂ r₂' ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
          TensorProduct.tmul_add, TensorProduct.add_tmul, neg_add]
        abel)
      (fun c r₁ r₂ ↦ by
        ext x
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul, smul_neg, smul_add]))
    r

/-- Evaluation of `triangularCobracket` on a pure tensor `r₁ ⊗ₜ[ℝ] r₂`. -/
@[simp] theorem triangularCobracket_tmul {L : Type*} [LeftLeibnizRing L]
    [LeftLeibnizAlgebra ℝ L] (r₁ r₂ x : L) :
    triangularCobracket (r₁ ⊗ₜ[ℝ] r₂) x =
      -(r₁ ⊗ₜ[ℝ] ⁅r₂, x⁆) + ⁅r₂, x⁆ ⊗ₜ[ℝ] r₁ + ⁅x, r₂⁆ ⊗ₜ[ℝ] r₁ :=
  rfl

/-- Co-Nijenhuis operator condition on a cobracket `δ : L →ₗ[ℝ] L ⊗[ℝ] L` and linear map
`S : L →ₗ[ℝ] L` (dual to `IsNijenhuisOp`, appearing in condition (3) of `\label{de:yy}`). -/
def IsCoNijenhuisOp {L : Type*} [AddCommGroup L] [Module ℝ L]
    (δ : L →ₗ[ℝ] L ⊗[ℝ] L) (S : L →ₗ[ℝ] L) : Prop :=
  (TensorProduct.map S S).comp δ + δ.comp (S.comp S) =
    (TensorProduct.map S LinearMap.id).comp (δ.comp S) +
      (TensorProduct.map LinearMap.id S).comp (δ.comp S)

/-- Bilinear lifting helper for four-fold tensor contractions in `IsCLYBeSolution`. -/
def liftFourTensor {L M : Type*} [AddCommGroup L] [Module ℝ L]
    [AddCommGroup M] [Module ℝ M] (F : L →ₗ[ℝ] L →ₗ[ℝ] L →ₗ[ℝ] L →ₗ[ℝ] M) :
    L ⊗[ℝ] L →ₗ[ℝ] L ⊗[ℝ] L →ₗ[ℝ] M :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun r₁ r₂ ↦ TensorProduct.lift (F r₁ r₂))
      (fun r₁ r₁' r₂ ↦ TensorProduct.ext' fun s₁ s₂ ↦ by simp)
      (fun c r₁ r₂ ↦ TensorProduct.ext' fun s₁ s₂ ↦ by simp)
      (fun r₁ r₂ r₂' ↦ TensorProduct.ext' fun s₁ s₂ ↦ by simp)
      (fun c r₁ r₂ ↦ TensorProduct.ext' fun s₁ s₂ ↦ by simp))

/-- The insertion `r₁₂ s₂₃ = r¹ ⊗ [r², s¹] ⊗ s²` in the classical Leibniz Yang–Baxter equation
(`\label{eq:c171}` in `\label{de:yy}`). -/
def clybe12_23 {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L] :
    L ⊗[ℝ] L →ₗ[ℝ] L ⊗[ℝ] L →ₗ[ℝ] (L ⊗[ℝ] L ⊗[ℝ] L) :=
  liftFourTensor
    (LinearMap.mk₂ ℝ
      (fun r₁ r₂ : L ↦
        LinearMap.mk₂ ℝ (fun s₁ s₂ : L ↦ (r₁ ⊗ₜ[ℝ] ⁅r₂, s₁⁆) ⊗ₜ[ℝ] s₂)
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizRing.lie_add, TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizAlgebra.lie_smul, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul]))
      (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by
        ext; simp [LeftLeibnizRing.add_lie, TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by
        ext
        simp [LeftLeibnizAlgebra.smul_lie, TensorProduct.tmul_smul, TensorProduct.smul_tmul]))

/-- The insertion `r₁₃ s₂₃ = r¹ ⊗ s¹ ⊗ [r², s²]` in the classical Leibniz Yang–Baxter equation
(`\label{eq:c171}` in `\label{de:yy}`). -/
def clybe13_23 {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L] :
    L ⊗[ℝ] L →ₗ[ℝ] L ⊗[ℝ] L →ₗ[ℝ] (L ⊗[ℝ] L ⊗[ℝ] L) :=
  liftFourTensor
    (LinearMap.mk₂ ℝ
      (fun r₁ r₂ : L ↦
        LinearMap.mk₂ ℝ (fun s₁ s₂ : L ↦ (r₁ ⊗ₜ[ℝ] s₁) ⊗ₜ[ℝ] ⁅r₂, s₂⁆)
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul])
          (fun _ _ _ ↦ by simp only [LeftLeibnizRing.lie_add, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp only [LeftLeibnizAlgebra.lie_smul, TensorProduct.tmul_smul]))
      (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by ext; simp [LeftLeibnizRing.add_lie, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by ext; simp [LeftLeibnizAlgebra.smul_lie, TensorProduct.tmul_smul]))

/-- The insertion `r₁₂ s₁₃ = [r¹, s¹] ⊗ r² ⊗ s²` in the classical Leibniz Yang–Baxter equation
(`\label{eq:c171}` in `\label{de:yy}`). -/
def clybe12_13 {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L] :
    L ⊗[ℝ] L →ₗ[ℝ] L ⊗[ℝ] L →ₗ[ℝ] (L ⊗[ℝ] L ⊗[ℝ] L) :=
  liftFourTensor
    (LinearMap.mk₂ ℝ
      (fun r₁ r₂ : L ↦
        LinearMap.mk₂ ℝ (fun s₁ s₂ : L ↦ (⁅r₁, s₁⁆ ⊗ₜ[ℝ] r₂) ⊗ₜ[ℝ] s₂)
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizRing.lie_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizAlgebra.lie_smul, TensorProduct.smul_tmul,
              TensorProduct.tmul_smul])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul]))
      (fun _ _ _ ↦ by ext; simp [LeftLeibnizRing.add_lie, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by
        ext; simp [LeftLeibnizAlgebra.smul_lie, TensorProduct.smul_tmul, TensorProduct.tmul_smul])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul]))

/-- The insertion `r₁₃ s₁₂ = [r¹, s¹] ⊗ s² ⊗ r²` in the classical Leibniz Yang–Baxter equation
(`\label{eq:c171}` in `\label{de:yy}`). -/
def clybe13_12 {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L] :
    L ⊗[ℝ] L →ₗ[ℝ] L ⊗[ℝ] L →ₗ[ℝ] (L ⊗[ℝ] L ⊗[ℝ] L) :=
  liftFourTensor
    (LinearMap.mk₂ ℝ
      (fun r₁ r₂ : L ↦
        LinearMap.mk₂ ℝ (fun s₁ s₂ : L ↦ (⁅r₁, s₁⁆ ⊗ₜ[ℝ] s₂) ⊗ₜ[ℝ] r₂)
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizRing.lie_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by
            simp only [LeftLeibnizAlgebra.lie_smul, TensorProduct.smul_tmul,
              TensorProduct.tmul_smul])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul]))
      (fun _ _ _ ↦ by ext; simp [LeftLeibnizRing.add_lie, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by
        ext; simp [LeftLeibnizAlgebra.smul_lie, TensorProduct.smul_tmul, TensorProduct.tmul_smul])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.tmul_add])
      (fun _ _ _ ↦ by ext; simp [TensorProduct.tmul_smul]))

@[simp] theorem clybe12_23_tmul {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r₁ r₂ s₁ s₂ : L) :
    clybe12_23 (r₁ ⊗ₜ[ℝ] r₂) (s₁ ⊗ₜ[ℝ] s₂) = (r₁ ⊗ₜ[ℝ] ⁅r₂, s₁⁆) ⊗ₜ[ℝ] s₂ := rfl

@[simp] theorem clybe13_23_tmul {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r₁ r₂ s₁ s₂ : L) :
    clybe13_23 (r₁ ⊗ₜ[ℝ] r₂) (s₁ ⊗ₜ[ℝ] s₂) = (r₁ ⊗ₜ[ℝ] s₁) ⊗ₜ[ℝ] ⁅r₂, s₂⁆ := rfl

@[simp] theorem clybe12_13_tmul {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r₁ r₂ s₁ s₂ : L) :
    clybe12_13 (r₁ ⊗ₜ[ℝ] r₂) (s₁ ⊗ₜ[ℝ] s₂) = (⁅r₁, s₁⁆ ⊗ₜ[ℝ] r₂) ⊗ₜ[ℝ] s₂ := rfl

@[simp] theorem clybe13_12_tmul {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r₁ r₂ s₁ s₂ : L) :
    clybe13_12 (r₁ ⊗ₜ[ℝ] r₂) (s₁ ⊗ₜ[ℝ] s₂) = (⁅r₁, s₁⁆ ⊗ₜ[ℝ] s₂) ⊗ₜ[ℝ] r₂ := rfl

/-- The classical Leibniz Yang–Baxter equation (`\label{eq:c171}` in `\label{de:yy}`):
`r₁₂ r₂₃ + r₁₃ r₂₃ = r₁₂^τ r₁₃ + r₁₃ r₁₂^τ`. -/
def IsCLYBeSolution {L : Type*} [LeftLeibnizRing L] [LeftLeibnizAlgebra ℝ L]
    (r : L ⊗[ℝ] L) : Prop :=
  clybe12_23 r r + clybe13_23 r r =
    clybe12_13 (TensorProduct.comm ℝ L L r) r + clybe13_12 r (TensorProduct.comm ℝ L L r)

private theorem alg5_lin_ext {M : Type*} [AddCommGroup M] [Module ℝ M]
    {φ ψ : Alg5 →ₗ[ℝ] M}
    (h : ∀ i : Fin 3, φ (Leibniz3D.basisVec i) = ψ (Leibniz3D.basisVec i)) :
    φ = ψ := by
  ext x
  rw [Leibniz3D.eq_smul_basis x]
  simp only [map_add, map_smul]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Leibniz3D.basisVec_zero, Leibniz3D.basisVec_one, Leibniz3D.basisVec_two]
    at h0 h1 h2
  rw [h0, h1, h2]

/-- Concrete unconditional non-degenerate witness on `Alg5` satisfying all Section 3 conditions
simultaneously: `N` and `S` are non-zero, non-scalar, and distinct
(`N ≠ S`), `r = e ⊗ f + f ⊗ e ≠ 0` is symmetric (`r^τ = r`) with nonzero triangular cobracket
`δ_r ≠ 0`, `IsSAdmissible N S r`, `IsCLYBeSolution r` (with nonzero both sides),
`IsCoNijenhuisOp (triangularCobracket r) S`, and
`IsNijenhuisLeibnizBialgebraCompat (triangularCobracket r) N S`. -/
theorem alg5_triangular_section3_witness :
    ∃ (N S : Alg5 →ₗ[ℝ] Alg5) (r : Alg5 ⊗[ℝ] Alg5),
      N ≠ 0 ∧ S ≠ 0 ∧ N ≠ S ∧
      (∀ c : ℝ, N ≠ c • LinearMap.id) ∧ (∀ c : ℝ, S ≠ c • LinearMap.id) ∧
      r ≠ 0 ∧ triangularCobracket r ≠ 0 ∧ TensorProduct.comm ℝ Alg5 Alg5 r = r ∧
      IsSAdmissible N S r ∧ IsCLYBeSolution r ∧
      IsCoNijenhuisOp (triangularCobracket r) S ∧
      IsNijenhuisLeibnizBialgebraCompat (triangularCobracket r) N S := by
  let N : Alg5 →ₗ[ℝ] Alg5 := NParams.toEnd 4 0 ⟨2, 0, 0, 0, 2, 0, 1, 0, 2⟩
  let S : Alg5 →ₗ[ℝ] Alg5 := NParams.toEnd 4 0 ⟨2, 0, 0, 0, 2, 0, 2, 0, 2⟩
  let r : Alg5 ⊗[ℝ] Alg5 :=
    (Leibniz3D.e : Alg5) ⊗ₜ[ℝ] (Leibniz3D.f : Alg5) +
      (Leibniz3D.f : Alg5) ⊗ₜ[ℝ] (Leibniz3D.e : Alg5)
  have hNe : N Leibniz3D.e = (2 : ℝ) • Leibniz3D.e := by simp [N, NParams.toEnd_e]
  have hNf : N Leibniz3D.f = (2 : ℝ) • Leibniz3D.f := by simp [N, NParams.toEnd_f]
  have hNg : N Leibniz3D.g = Leibniz3D.e + (2 : ℝ) • Leibniz3D.g := by
    simp [N, NParams.toEnd_g]
  have hSe : S Leibniz3D.e = (2 : ℝ) • Leibniz3D.e := by simp [S, NParams.toEnd_e]
  have hSf : S Leibniz3D.f = (2 : ℝ) • Leibniz3D.f := by simp [S, NParams.toEnd_f]
  have hSg : S Leibniz3D.g = (2 : ℝ) • Leibniz3D.e + (2 : ℝ) • Leibniz3D.g := by
    simp [S, NParams.toEnd_g]
  have hee : ⁅(Leibniz3D.e : Alg5), (Leibniz3D.e : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hef : ⁅(Leibniz3D.e : Alg5), (Leibniz3D.f : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have heg : ⁅(Leibniz3D.e : Alg5), (Leibniz3D.g : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hfe : ⁅(Leibniz3D.f : Alg5), (Leibniz3D.e : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hff : ⁅(Leibniz3D.f : Alg5), (Leibniz3D.f : Alg5)⁆ = Leibniz3D.e := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hfg : ⁅(Leibniz3D.f : Alg5), (Leibniz3D.g : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hge : ⁅(Leibniz3D.g : Alg5), (Leibniz3D.e : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  have hgf : ⁅(Leibniz3D.g : Alg5), (Leibniz3D.f : Alg5)⁆ = 0 := by
    ext m; fin_cases m <;> simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket]
  let coord (k : Fin 3) : Alg5 →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (Leibniz3D.ofVec 4 0).symm x k
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hr_ne : r ≠ 0 := by
    intro h0
    let eval01 : Alg5 ⊗[ℝ] Alg5 →ₗ[ℝ] ℝ :=
      (LinearMap.mul' ℝ ℝ).comp (TensorProduct.map (coord 0) (coord 1))
    have hv := congrArg eval01 h0
    simp [eval01, coord, r] at hv
  have hδe : triangularCobracket r Leibniz3D.e = 0 := by
    simp only [triangularCobracket, r, map_add, LinearMap.add_apply]
    change triangularCobracket (Leibniz3D.e ⊗ₜ[ℝ] Leibniz3D.f) Leibniz3D.e +
        triangularCobracket (Leibniz3D.f ⊗ₜ[ℝ] Leibniz3D.e) Leibniz3D.e = 0
    simp [hee, hfe, hef]
  have hδf : triangularCobracket r Leibniz3D.f =
      (Leibniz3D.e : Alg5) ⊗ₜ[ℝ] (Leibniz3D.e : Alg5) := by
    simp only [triangularCobracket, r, map_add, LinearMap.add_apply]
    change triangularCobracket (Leibniz3D.e ⊗ₜ[ℝ] Leibniz3D.f) Leibniz3D.f +
        triangularCobracket (Leibniz3D.f ⊗ₜ[ℝ] Leibniz3D.e) Leibniz3D.f = _
    simp [hff, hef, hfe]
  have hδg : triangularCobracket r Leibniz3D.g = 0 := by
    simp only [triangularCobracket, r, map_add, LinearMap.add_apply]
    change triangularCobracket (Leibniz3D.e ⊗ₜ[ℝ] Leibniz3D.f) Leibniz3D.g +
        triangularCobracket (Leibniz3D.f ⊗ₜ[ℝ] Leibniz3D.e) Leibniz3D.g = 0
    simp [hfg, hgf, heg, hge]
  have hδ_ne : triangularCobracket r ≠ 0 := by
    intro h0
    have hδf0 : (Leibniz3D.e : Alg5) ⊗ₜ[ℝ] (Leibniz3D.e : Alg5) = 0 := by
      rw [← hδf]; exact LinearMap.congr_fun h0 Leibniz3D.f
    let eval00 : Alg5 ⊗[ℝ] Alg5 →ₗ[ℝ] ℝ :=
      (LinearMap.mul' ℝ ℝ).comp (TensorProduct.map (coord 0) (coord 0))
    have hv := congrArg eval00 hδf0
    simp [eval00, coord] at hv
  have hr_sym : TensorProduct.comm ℝ Alg5 Alg5 r = r := by
    simp [r, map_add, TensorProduct.comm_tmul, add_comm]
  refine ⟨N, S, r, ?_, ?_, ?_, ?_, ?_, hr_ne, hδ_ne, hr_sym, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hv := congrArg (fun T : Alg5 →ₗ[ℝ] Alg5 ↦ coord 0 (T Leibniz3D.e)) h0
    simp [coord, hNe] at hv
  · intro h0
    have hv := congrArg (fun T : Alg5 →ₗ[ℝ] Alg5 ↦ coord 0 (T Leibniz3D.e)) h0
    simp [coord, hSe] at hv
  · intro hNS
    have hv := congrArg (fun T : Alg5 →ₗ[ℝ] Alg5 ↦ coord 0 (T Leibniz3D.g)) hNS
    simp [coord, hNg, hSg] at hv
  · intro c hc
    have hv := congrArg (fun T : Alg5 →ₗ[ℝ] Alg5 ↦ coord 0 (T Leibniz3D.g)) hc
    simp [coord, hNg] at hv
  · intro c hc
    have hv := congrArg (fun T : Alg5 →ₗ[ℝ] Alg5 ↦ coord 0 (T Leibniz3D.g)) hc
    simp [coord, hSg] at hv
  · refine ⟨?_, ?_⟩
    · simp only [r, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        hNe, hNf, hSe, hSf, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    · simp only [r, map_add, TensorProduct.map_tmul, LinearMap.id_apply,
        hNe, hNf, hSe, hSf, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
  · rw [IsCLYBeSolution, hr_sym]
    simp only [r, map_add, LinearMap.add_apply, clybe12_23_tmul, clybe13_23_tmul,
      clybe12_13_tmul, clybe13_12_tmul, hee, hef, hfe, hff,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero, zero_add]
  · rw [IsCoNijenhuisOp]
    apply alg5_lin_ext
    intro i
    fin_cases i
    · simp [hSe, hδe]
    · simp [hSf, hδf, hSe, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    · simp [hSg, hSe, hδe, hδg]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [NParams.isNijenhuisOp_toEnd_iff_coord]
      intro i j m
      fin_cases i <;> fin_cases j <;> fin_cases m <;>
        simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket, NParams.toEnd]
    · intro x y
      ext m
      fin_cases m <;>
        simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket, N, S, NParams.toEnd]; ring
    · intro x y
      ext m
      fin_cases m <;>
        simp [Leibniz3D.bracket_def, Leibniz3D.rawBracket, N, S, NParams.toEnd]; ring
    · apply alg5_lin_ext
      intro i
      fin_cases i
      · simp [hNe, hδe]
      · simp [hNf, hδf, hSe, hNe, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      · simp [hNg, hδe, hδg]
    · apply alg5_lin_ext
      intro i
      fin_cases i
      · simp [hNe, hδe]
      · simp [hNf, hδf, hSe, hNe, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      · simp [hNg, hδe, hδg]

end Papers.arxiv_2507_12692
