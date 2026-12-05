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

public import Papers.arxiv_2503_17535.HierarchicalMerge

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Impedance-to-Impedance Quadtree Merge Stage for HPS Methods

Formalization under standard Lean axioms of the 2D impedance-to-impedance (ItI) 4-to-1 quadtree
merge stage from Appendix B.2 of Melia, Fortunato, Hoskins, and Willett (`arXiv:2503.17535`):

* **Appendix B.2 (2D ItI 4-to-1 quadtree merge)**: `MergeItIIntIdx2D` (`Fin 8 × Fin nSide`),
  block partition equivalence `mergeItIIntEquiv2D`, child data restriction `iti2DChildG`,
  assembled merge blocks `iti2DMergeHExt`, `iti2DMergeA`, `iti2DMergeB`, `iti2DMergeHInt`,
  `iti2DMergeC`, `iti2DMergeD`, `iti2DMergeD12`, `iti2DMergeD21`, outgoing-incoming impedance
  interface equivalence `iti2DMerge_constraints_iff`, and Schur-complement merge equivalence
  `iti2DMerge_iff_schurOutputs`.
* **Block `2 × 2` Schur-complement inversion of `D` (`eq:ItI_D`–`eq:ItI_D_inv`)**:
  `iti2DSchurW`, `iti2DMergeDBlockInv`, `iti2DMergeDInvFormula`,
  `isUnit_iti2DMergeD_iff_isUnit_schurW`, and `iti2DMergeD_inv_eq_formula`.
* **Concrete `p = 3, q = 1, η = 1` 2D Poisson ItI non-vacuity witness**:
  `poisson2D_three_itiLocalB_isUnit`, `poisson2DLeafItI_eq`,
  `poisson2D_three_iti2DSchurW_isUnit`, and `poisson2D_three_iti2DMergeD_isUnit`.
* **Source erratum verification (`appendix_2D_ItI.tex`, displayed equation (34))**:
  `iti2DLiteralEq34RHS` and `iti2D_literal_eq34_expansion_ne`.

## Source correspondence

* `appendix_2D_ItI.tex` (Appendix B.2, `eq:2D_ItI_merge_1`–
  `eq:ItI_D_inv`).

## Formalization Notes

* In Appendix B.2 (`appendix_2D_ItI.tex`), the illustrative
  expansion of `0 = u^{(b)}_5 + g^{(a)}_5` in displayed equation (34) contains a typographical
  copy-paste slip: it duplicates `T^{(a)}_{5,5} g^{(a)}_5` and mixes in `T^{(a)}_{5,8} g^{(a)}_8`,
  `T^{(a)}_{5,1} g^{(a)}_1`, and `h^{(a)}_5` in place of `T^{(b)}_{5,2} g^{(b)}_2` and `h^{(b)}_5`,
  whereas the matrix system `C g_ext + D g_int = -h_int` in the immediately following display uses
  the exact expansion of `u^{(b)}_5 + g^{(a)}_5`. Here `iti2DMergeC`, `iti2DMergeD`, and
  `iti2DMergeHInt` formalize the exact matrix system, while `iti2DLiteralEq34RHS` and
  `iti2D_literal_eq34_expansion_ne` prove that the literal displayed expansion differs from Row 0
  of `C g_ext + D g_int + h_int` on the `p = 3, q = 1, η = 1` 2D Poisson leaf witness.
-/

@[expose] public section

namespace Papers.arxiv_2503_17535

open scoped Matrix Polynomial Kronecker

/-! ### Section 1: 2D ItI Interior Index Type and Block Equivalence -/

/-- Interior interface index type `Fin 8 × Fin nSide` for 2D ItI quadtree merges in exact paper
ordering `[g_5^(a), g_8^(a), g_6^(c), g_7^(c), g_5^(b), g_6^(b), g_7^(d), g_8^(d)]`. -/
abbrev MergeItIIntIdx2D (nSide : ℕ) : Type := Fin 8 × Fin nSide

/-- Block partition equivalence splitting `MergeItIIntIdx2D nSide` into rows/cols `0..3`
(`0..3`: `[g_5^(a), g_8^(a), g_6^(c), g_7^(c)]`, `4..7`: `[g_5^(b), g_6^(b), g_7^(d), g_8^(d)]`).
-/
def mergeItIIntEquiv2D (nSide : ℕ) :
    MergeItIIntIdx2D nSide ≃ (Fin 4 × Fin nSide) ⊕ (Fin 4 × Fin nSide) where
  toFun ik :=
    if h : ik.1.val < 4 then Sum.inl (⟨ik.1.val, h⟩, ik.2)
    else Sum.inr (⟨ik.1.val - 4, by omega⟩, ik.2)
  invFun x := match x with
    | Sum.inl jk => (⟨jk.1.val, by omega⟩, jk.2)
    | Sum.inr jk => (⟨jk.1.val + 4, by omega⟩, jk.2)
  left_inv ik := by
    rcases ik with ⟨i, k⟩
    by_cases h : i.val < 4
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl
  right_inv x := by
    rcases x with ⟨j, k⟩ | ⟨j, k⟩
    · have hj : j.val < 4 := j.isLt; simp only [hj, ↓reduceDIte]
    · have hj : ¬ j.val + 4 < 4 := by omega
      simp only [hj, ↓reduceDIte]
      exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)

theorem mergeItIIntEquiv2D_def (nSide : ℕ) :
    ⇑(mergeItIIntEquiv2D nSide) = fun ik ↦
      if h : ik.1.val < 4 then Sum.inl (⟨ik.1.val, h⟩, ik.2)
      else Sum.inr (⟨ik.1.val - 4, by omega⟩, ik.2) := rfl

@[simp, grind =] theorem mergeItIIntEquiv2D_apply (nSide : ℕ) (ik : MergeItIIntIdx2D nSide) :
    mergeItIIntEquiv2D nSide ik =
      if h : ik.1.val < 4 then Sum.inl (⟨ik.1.val, h⟩, ik.2)
      else Sum.inr (⟨ik.1.val - 4, by omega⟩, ik.2) := rfl

@[simp, grind =] theorem mergeItIIntEquiv2D_symm_apply (nSide : ℕ)
    (x : (Fin 4 × Fin nSide) ⊕ (Fin 4 × Fin nSide)) :
    (mergeItIIntEquiv2D nSide).symm x = match x with
      | Sum.inl jk => (⟨jk.1.val, by omega⟩, jk.2)
      | Sum.inr jk => (⟨jk.1.val + 4, by omega⟩, jk.2) := rfl

/-- Index in `Fin 8` for child `c`'s first interior interface (`0↦0, 1↦4, 2↦2, 3↦6`). -/
def itiChildFstSec2D (c : Fin 4) : Fin 8 :=
  match c.val with | 0 => 0 | 1 => 4 | 2 => 2 | _ => 6
theorem itiChildFstSec2D_def (c : Fin 4) :
    itiChildFstSec2D c = match c.val with | 0 => 0 | 1 => 4 | 2 => 2 | _ => 6 := rfl
@[simp, grind =] theorem itiChildFstSec2D_apply (c : Fin 4) :
    itiChildFstSec2D c = match c.val with | 0 => 0 | 1 => 4 | 2 => 2 | _ => 6 := rfl

/-- Index in `Fin 8` for child `c`'s second interior interface (`0↦1, 1↦5, 2↦3, 3↦7`). -/
def itiChildSndSec2D (c : Fin 4) : Fin 8 :=
  match c.val with | 0 => 1 | 1 => 5 | 2 => 3 | _ => 7
theorem itiChildSndSec2D_def (c : Fin 4) :
    itiChildSndSec2D c = match c.val with | 0 => 1 | 1 => 5 | 2 => 3 | _ => 7 := rfl
@[simp, grind =] theorem itiChildSndSec2D_apply (c : Fin 4) :
    itiChildSndSec2D c = match c.val with | 0 => 1 | 1 => 5 | 2 => 3 | _ => 7 := rfl

/-- Restriction of `(gExt, gInt)` to child `c : Fin 4`'s incoming impedance data `g^{(c)}`. -/
def iti2DChildG {𝕜 : Type*} {nSide : ℕ} (gExt : MergeExtIdx2D nSide → 𝕜)
    (gInt : MergeItIIntIdx2D nSide → 𝕜) (c : Fin 4) : PanelIdx2D nSide → 𝕜 :=
  Sum.elim (fun j ↦ gExt (c, j))
    (Sum.elim (fun k ↦ gInt (itiChildFstSec2D c, k)) (fun k ↦ gInt (itiChildSndSec2D c, k))) ∘
    (childBdryEquiv2D nSide c).symm
theorem iti2DChildG_def {𝕜 : Type*} {nSide : ℕ} (gExt : MergeExtIdx2D nSide → 𝕜)
    (gInt : MergeItIIntIdx2D nSide → 𝕜) (c : Fin 4) :
    iti2DChildG gExt gInt c =
      Sum.elim (fun j ↦ gExt (c, j))
        (Sum.elim (fun k ↦ gInt (itiChildFstSec2D c, k))
          (fun k ↦ gInt (itiChildSndSec2D c, k))) ∘
        (childBdryEquiv2D nSide c).symm := rfl
@[simp, grind =] theorem iti2DChildG_apply {𝕜 : Type*} {nSide : ℕ}
    (gExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜) (c : Fin 4)
    (p : PanelIdx2D nSide) :
    iti2DChildG gExt gInt c p =
      Sum.elim (fun j ↦ gExt (c, j))
        (Sum.elim (fun k ↦ gInt (itiChildFstSec2D c, k))
          (fun k ↦ gInt (itiChildSndSec2D c, k)))
        ((childBdryEquiv2D nSide c).symm p) := rfl

/-! ### Section 2: Assembled 2D ItI Merge Blocks and Constraint Equivalence -/

/-- Exterior outgoing particular vector `h^{(child)}_{ext}`
(`[h^(a)_1, h^(b)_2, h^(c)_3, h^(d)_4]`). -/
def iti2DMergeHExt {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    MergeExtIdx2D nSide → 𝕜 := dtn2DMergeHExt h
theorem iti2DMergeHExt_def {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    iti2DMergeHExt h = dtn2DMergeHExt h := rfl
@[simp, grind =] theorem iti2DMergeHExt_apply {𝕜 : Type*} {nSide : ℕ}
    (h : Fin 4 → PanelIdx2D nSide → 𝕜) (cj : MergeExtIdx2D nSide) :
    iti2DMergeHExt h cj = dtn2DMergeHExt h cj := rfl

/-- Interior outgoing particular vector `h^{(child)}_{int}` in order
`[h^(b)_5, h^(d)_8, h^(b)_6, h^(d)_7, h^(a)_5, h^(c)_6, h^(c)_7, h^(a)_8]`. -/
def iti2DMergeHInt {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    MergeItIIntIdx2D nSide → 𝕜 := fun ik ↦ match ik.1.val with
  | 0 => h 1 (childIntFstIdx2D nSide 1 ik.2)
  | 1 => h 3 (childIntSndIdx2D nSide 3 ik.2)
  | 2 => h 1 (childIntSndIdx2D nSide 1 ik.2)
  | 3 => h 3 (childIntFstIdx2D nSide 3 ik.2)
  | 4 => h 0 (childIntFstIdx2D nSide 0 ik.2)
  | 5 => h 2 (childIntFstIdx2D nSide 2 ik.2)
  | 6 => h 2 (childIntSndIdx2D nSide 2 ik.2)
  | _ => h 0 (childIntSndIdx2D nSide 0 ik.2)
theorem iti2DMergeHInt_def {𝕜 : Type*} {nSide : ℕ} (h : Fin 4 → PanelIdx2D nSide → 𝕜) :
    iti2DMergeHInt h = fun ik ↦ match ik.1.val with
      | 0 => h 1 (childIntFstIdx2D nSide 1 ik.2)
      | 1 => h 3 (childIntSndIdx2D nSide 3 ik.2)
      | 2 => h 1 (childIntSndIdx2D nSide 1 ik.2)
      | 3 => h 3 (childIntFstIdx2D nSide 3 ik.2)
      | 4 => h 0 (childIntFstIdx2D nSide 0 ik.2)
      | 5 => h 2 (childIntFstIdx2D nSide 2 ik.2)
      | 6 => h 2 (childIntSndIdx2D nSide 2 ik.2)
      | _ => h 0 (childIntSndIdx2D nSide 0 ik.2) := rfl
@[simp, grind =] theorem iti2DMergeHInt_apply {𝕜 : Type*} {nSide : ℕ}
    (h : Fin 4 → PanelIdx2D nSide → 𝕜) (ik : MergeItIIntIdx2D nSide) :
    iti2DMergeHInt h ik = match ik.1.val with
      | 0 => h 1 (childIntFstIdx2D nSide 1 ik.2)
      | 1 => h 3 (childIntSndIdx2D nSide 3 ik.2)
      | 2 => h 1 (childIntSndIdx2D nSide 1 ik.2)
      | 3 => h 3 (childIntFstIdx2D nSide 3 ik.2)
      | 4 => h 0 (childIntFstIdx2D nSide 0 ik.2)
      | 5 => h 2 (childIntFstIdx2D nSide 2 ik.2)
      | 6 => h 2 (childIntSndIdx2D nSide 2 ik.2)
      | _ => h 0 (childIntSndIdx2D nSide 0 ik.2) := rfl

section ItI2DMerge

variable {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}

/-- Block-diagonal exterior-to-exterior matrix `A` (`diag(T^(a)_{1,1}, ..., T^(d)_{4,4})`). -/
def iti2DMergeA (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeExtIdx2D nSide) (MergeExtIdx2D nSide) 𝕜 := dtn2DMergeA T
theorem iti2DMergeA_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeA T = dtn2DMergeA T := rfl
@[simp, grind =] theorem iti2DMergeA_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : MergeExtIdx2D nSide) : iti2DMergeA T r c = dtn2DMergeA T r c := rfl

/-- Interior-to-exterior ItI coupling matrix `B` (`appendix_2D_ItI.tex`, `eq:2D_ItI_merge_1`). -/
def iti2DMergeB (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeExtIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦ match r.1.val, c.1.val with
    | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
    | 0, 1 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | 1, 4 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 1, 5 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
    | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 2, 3 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
    | 3, 6 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 3, 7 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
    | _, _ => 0
theorem iti2DMergeB_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeB T = Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 1 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 4 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 5 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 3 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 6 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 7 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem iti2DMergeB_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r : MergeExtIdx2D nSide) (c : MergeItIIntIdx2D nSide) :
    iti2DMergeB T r c = match r.1.val, c.1.val with
      | 0, 0 => T 0 (childExtIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 1 => T 0 (childExtIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 4 => T 1 (childExtIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 1, 5 => T 1 (childExtIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 2, 2 => T 2 (childExtIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 3 => T 2 (childExtIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 6 => T 3 (childExtIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 7 => T 3 (childExtIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl

/-- Exterior-to-interior ItI coupling matrix `C` (`appendix_2D_ItI.tex`, `eq:2D_ItI_merge_2`). -/
def iti2DMergeC (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeItIIntIdx2D nSide) (MergeExtIdx2D nSide) 𝕜 :=
  Matrix.of fun r c ↦ match r.1.val, c.1.val with
    | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
    | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
    | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
    | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
    | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
    | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
    | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
    | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
    | _, _ => 0
theorem iti2DMergeC_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeC T = Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem iti2DMergeC_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r : MergeItIIntIdx2D nSide) (c : MergeExtIdx2D nSide) :
    iti2DMergeC T r c = match r.1.val, c.1.val with
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childExtIdx2D nSide 1 c.2)
      | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childExtIdx2D nSide 3 c.2)
      | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childExtIdx2D nSide 2 c.2)
      | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childExtIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl

/-- Upper-right `4 nSide × 4 nSide` off-diagonal block `D_{12}` of `eq:ItI_D` coupling
`[g_5^(b), g_6^(b), g_7^(d), g_8^(d)]` into rows `[u_5^(b), u_8^(d), u_6^(b), u_7^(d)]`. -/
def iti2DMergeD12 (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (Fin 4 × Fin nSide) (Fin 4 × Fin nSide) 𝕜 :=
  Matrix.of fun r c ↦ match r.1.val, c.1.val with
    | 0, 0 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
    | 1, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
    | 2, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
    | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
    | 3, 2 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
    | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
    | _, _ => 0
theorem iti2DMergeD12_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeD12 T = Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 0 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 1, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 2, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 3, 2 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem iti2DMergeD12_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : Fin 4 × Fin nSide) :
    iti2DMergeD12 T r c = match r.1.val, c.1.val with
      | 0, 0 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 0, 1 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 1, 2 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 1, 3 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 2, 0 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 2, 1 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 3, 2 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 3 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | _, _ => 0 := rfl

/-- Lower-left `4 nSide × 4 nSide` off-diagonal block `D_{21}` of `eq:ItI_D` coupling
`[g_5^(a), g_8^(a), g_6^(c), g_7^(c)]` into rows `[u_5^(a), u_6^(c), u_7^(c), u_8^(a)]`. -/
def iti2DMergeD21 (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (Fin 4 × Fin nSide) (Fin 4 × Fin nSide) 𝕜 :=
  Matrix.of fun r c ↦ match r.1.val, c.1.val with
    | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
    | 0, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 1, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
    | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
    | 2, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
    | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
    | 3, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
    | _, _ => 0
theorem iti2DMergeD21_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeD21 T = Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 1, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 3, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl
@[simp, grind =] theorem iti2DMergeD21_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : Fin 4 × Fin nSide) :
    iti2DMergeD21 T r c = match r.1.val, c.1.val with
      | 0, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 0, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 1, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 1, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 2, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 2, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 3, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 3, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | _, _ => 0 := rfl

/-- Interior-to-interior ItI interface matrix `D = I + [[0, D_{12}], [D_{21}, 0]]` (`eq:ItI_D`). -/
def iti2DMergeD (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeItIIntIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜 :=
  (1 : Matrix (MergeItIIntIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜) +
    Matrix.of fun r c ↦ match r.1.val, c.1.val with
      | 0, 4 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 0, 5 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 1, 6 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 1, 7 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 2, 4 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
      | 2, 5 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
      | 3, 6 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
      | 3, 7 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
      | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 4, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 5, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
      | 6, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
      | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
      | 7, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
      | _, _ => 0
theorem iti2DMergeD_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeD T = (1 : Matrix (MergeItIIntIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜) +
      Matrix.of fun r c ↦ match r.1.val, c.1.val with
        | 0, 4 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
        | 0, 5 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
        | 1, 6 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
        | 1, 7 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
        | 2, 4 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
        | 2, 5 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
        | 3, 6 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
        | 3, 7 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
        | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
        | 4, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
        | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
        | 5, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
        | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
        | 6, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
        | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
        | 7, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
        | _, _ => 0 := rfl
@[simp, grind =] theorem iti2DMergeD_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : MergeItIIntIdx2D nSide) :
    iti2DMergeD T r c =
      (1 : Matrix (MergeItIIntIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜) r c +
        match r.1.val, c.1.val with
        | 0, 4 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
        | 0, 5 => T 1 (childIntFstIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
        | 1, 6 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
        | 1, 7 => T 3 (childIntSndIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
        | 2, 4 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntFstIdx2D nSide 1 c.2)
        | 2, 5 => T 1 (childIntSndIdx2D nSide 1 r.2) (childIntSndIdx2D nSide 1 c.2)
        | 3, 6 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntFstIdx2D nSide 3 c.2)
        | 3, 7 => T 3 (childIntFstIdx2D nSide 3 r.2) (childIntSndIdx2D nSide 3 c.2)
        | 4, 0 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
        | 4, 1 => T 0 (childIntFstIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
        | 5, 2 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
        | 5, 3 => T 2 (childIntFstIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
        | 6, 2 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntFstIdx2D nSide 2 c.2)
        | 6, 3 => T 2 (childIntSndIdx2D nSide 2 r.2) (childIntSndIdx2D nSide 2 c.2)
        | 7, 0 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntFstIdx2D nSide 0 c.2)
        | 7, 1 => T 0 (childIntSndIdx2D nSide 0 r.2) (childIntSndIdx2D nSide 0 c.2)
        | _, _ => 0 := rfl

/-- Exact block `2 × 2` decomposition of `iti2DMergeD` (`eq:ItI_D`). -/
theorem iti2DMergeD_eq_reindex_fromBlocks
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeD T =
      Matrix.reindex (mergeItIIntEquiv2D nSide).symm (mergeItIIntEquiv2D nSide).symm
        (Matrix.fromBlocks 1 (iti2DMergeD12 T) (iti2DMergeD21 T) 1) := by
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    iti2DMergeD_apply, mergeItIIntEquiv2D_apply]
  fin_cases r1 <;> fin_cases c1 <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, iti2DMergeD12_apply, iti2DMergeD21_apply]

private lemma childItI_mulVec_decomp
    (T : Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (c : Fin 4) (gE : Fin (2 * nSide) → 𝕜) (g1 g2 : Fin nSide → 𝕜)
    (r : PanelIdx2D nSide) :
    (T *ᵥ (Sum.elim gE (Sum.elim g1 g2) ∘ (childBdryEquiv2D nSide c).symm)) r =
      (∑ j : Fin (2 * nSide), T r (childExtIdx2D nSide c j) * gE j) +
        (∑ k : Fin nSide, T r (childIntFstIdx2D nSide c k) * g1 k) +
        (∑ k : Fin nSide, T r (childIntSndIdx2D nSide c k) * g2 k) := by
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [← Equiv.sum_comp (childBdryEquiv2D nSide c)]
  simp_rw [(childBdryEquiv2D nSide c).symm_apply_apply]
  simp only [childBdryEquiv2D_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]

private lemma iti2DMergeD_mulVec
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (gInt : MergeItIIntIdx2D nSide → 𝕜) (s : Fin 8) (k : Fin nSide) :
    (iti2DMergeD T *ᵥ gInt) (s, k) = gInt (s, k) + match s.val with
      | 0 => (∑ l, T 1 (childIntFstIdx2D nSide 1 k) (childIntFstIdx2D nSide 1 l) * gInt (4, l)) +
          ∑ l, T 1 (childIntFstIdx2D nSide 1 k) (childIntSndIdx2D nSide 1 l) * gInt (5, l)
      | 1 => (∑ l, T 3 (childIntSndIdx2D nSide 3 k) (childIntFstIdx2D nSide 3 l) * gInt (6, l)) +
          ∑ l, T 3 (childIntSndIdx2D nSide 3 k) (childIntSndIdx2D nSide 3 l) * gInt (7, l)
      | 2 => (∑ l, T 1 (childIntSndIdx2D nSide 1 k) (childIntFstIdx2D nSide 1 l) * gInt (4, l)) +
          ∑ l, T 1 (childIntSndIdx2D nSide 1 k) (childIntSndIdx2D nSide 1 l) * gInt (5, l)
      | 3 => (∑ l, T 3 (childIntFstIdx2D nSide 3 k) (childIntFstIdx2D nSide 3 l) * gInt (6, l)) +
          ∑ l, T 3 (childIntFstIdx2D nSide 3 k) (childIntSndIdx2D nSide 3 l) * gInt (7, l)
      | 4 => (∑ l, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) * gInt (0, l)) +
          ∑ l, T 0 (childIntFstIdx2D nSide 0 k) (childIntSndIdx2D nSide 0 l) * gInt (1, l)
      | 5 => (∑ l, T 2 (childIntFstIdx2D nSide 2 k) (childIntFstIdx2D nSide 2 l) * gInt (2, l)) +
          ∑ l, T 2 (childIntFstIdx2D nSide 2 k) (childIntSndIdx2D nSide 2 l) * gInt (3, l)
      | 6 => (∑ l, T 2 (childIntSndIdx2D nSide 2 k) (childIntFstIdx2D nSide 2 l) * gInt (2, l)) +
          ∑ l, T 2 (childIntSndIdx2D nSide 2 k) (childIntSndIdx2D nSide 2 l) * gInt (3, l)
      | _ => (∑ l, T 0 (childIntSndIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) * gInt (0, l)) +
          ∑ l, T 0 (childIntSndIdx2D nSide 0 k) (childIntSndIdx2D nSide 0 l) * gInt (1, l) := by
  rw [iti2DMergeD_def, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases s <;> simp [Fin.sum_univ_eight, zero_mul]

private lemma iti2DMergeC_mulVec
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (gExt : MergeExtIdx2D nSide → 𝕜) (s : Fin 8) (k : Fin nSide) :
    (iti2DMergeC T *ᵥ gExt) (s, k) = match s.val with
      | 0 => ∑ j, T 1 (childIntFstIdx2D nSide 1 k) (childExtIdx2D nSide 1 j) * gExt (1, j)
      | 1 => ∑ j, T 3 (childIntSndIdx2D nSide 3 k) (childExtIdx2D nSide 3 j) * gExt (3, j)
      | 2 => ∑ j, T 1 (childIntSndIdx2D nSide 1 k) (childExtIdx2D nSide 1 j) * gExt (1, j)
      | 3 => ∑ j, T 3 (childIntFstIdx2D nSide 3 k) (childExtIdx2D nSide 3 j) * gExt (3, j)
      | 4 => ∑ j, T 0 (childIntFstIdx2D nSide 0 k) (childExtIdx2D nSide 0 j) * gExt (0, j)
      | 5 => ∑ j, T 2 (childIntFstIdx2D nSide 2 k) (childExtIdx2D nSide 2 j) * gExt (2, j)
      | 6 => ∑ j, T 2 (childIntSndIdx2D nSide 2 k) (childExtIdx2D nSide 2 j) * gExt (2, j)
      | _ => ∑ j, T 0 (childIntSndIdx2D nSide 0 k) (childExtIdx2D nSide 0 j) * gExt (0, j) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  fin_cases s <;> simp [Fin.sum_univ_four, iti2DMergeC_apply]

/-- **2D ItI Interface Continuity & Impedance Balance Equivalence (`eq:2D_ItI_merge_1`–
`eq:2D_ItI_merge_2`)**:
Given child ItI relations `u c = T c *ᵥ iti2DChildG gExt gInt c + h c`, exterior outgoing
impedance matching `uExt (c, j) = u c (childExtIdx2D nSide c j)` and the eight directional
interface impedance equations `u_{other} + g_{int} = 0` hold if and only if
`A *ᵥ gExt + B *ᵥ gInt = uExt - hExt ∧ C *ᵥ gExt + D *ᵥ gInt = -hInt`. -/
theorem iti2DMerge_constraints_iff
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (h u : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt uExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜)
    (hchild : ∀ c : Fin 4, u c = T c *ᵥ iti2DChildG gExt gInt c + h c) :
    ((∀ (c : Fin 4) (j : Fin (2 * nSide)), uExt (c, j) = u c (childExtIdx2D nSide c j)) ∧
      (∀ k : Fin nSide, u 1 (childIntFstIdx2D nSide 1 k) + gInt (0, k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntSndIdx2D nSide 3 k) + gInt (1, k) = 0) ∧
      (∀ k : Fin nSide, u 1 (childIntSndIdx2D nSide 1 k) + gInt (2, k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntFstIdx2D nSide 3 k) + gInt (3, k) = 0) ∧
      (∀ k : Fin nSide, u 0 (childIntFstIdx2D nSide 0 k) + gInt (4, k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntFstIdx2D nSide 2 k) + gInt (5, k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntSndIdx2D nSide 2 k) + gInt (6, k) = 0) ∧
      (∀ k : Fin nSide, u 0 (childIntSndIdx2D nSide 0 k) + gInt (7, k) = 0)) ↔
    (iti2DMergeA T *ᵥ gExt + iti2DMergeB T *ᵥ gInt = uExt - iti2DMergeHExt h ∧
      iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt = -iti2DMergeHInt h) := by
  have hf4 : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
  have hf8 : ∀ y : Fin 8, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 7 := by
    decide
  have hExtExpand : ∀ (c : Fin 4) (j : Fin (2 * nSide)),
      (iti2DMergeA T *ᵥ gExt + iti2DMergeB T *ᵥ gInt) (c, j) + iti2DMergeHExt h (c, j) =
        u c (childExtIdx2D nSide c j) := fun c j ↦ by
    change (iti2DMergeA T *ᵥ gExt) (c, j) + (iti2DMergeB T *ᵥ gInt) (c, j) +
      iti2DMergeHExt h (c, j) = _
    rw [hchild, Pi.add_apply, iti2DChildG_def, childItI_mulVec_decomp]
    have hv3 : (3 : Fin 4).val = 3 := rfl
    have hv3' : (3 : Fin 8).val = 3 := rfl
    have hv4 : (4 : Fin 8).val = 4 := rfl
    have hv5 : (5 : Fin 8).val = 5 := rfl
    have hv6 : (6 : Fin 8).val = 6 := rfl
    have hv7 : (7 : Fin 8).val = 7 := rfl
    rcases hf4 c with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
          Fin.sum_univ_eight, iti2DMergeA_apply, dtn2DMergeA_apply, iti2DMergeB_apply,
          iti2DMergeHExt_apply, dtn2DMergeHExt_apply, itiChildFstSec2D_apply,
          itiChildSndSec2D_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hv3',
          hv4, hv5, hv6, hv7, ↓reduceIte, Fin.reduceEq, zero_mul, Finset.sum_const_zero]
        ring
  have hIntRow : ∀ (s : Fin 8) (k : Fin nSide),
      (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (s, k) + iti2DMergeHInt h (s, k) =
        (match s.val with
          | 0 => u 1 (childIntFstIdx2D nSide 1 k)
          | 1 => u 3 (childIntSndIdx2D nSide 3 k)
          | 2 => u 1 (childIntSndIdx2D nSide 1 k)
          | 3 => u 3 (childIntFstIdx2D nSide 3 k)
          | 4 => u 0 (childIntFstIdx2D nSide 0 k)
          | 5 => u 2 (childIntFstIdx2D nSide 2 k)
          | 6 => u 2 (childIntSndIdx2D nSide 2 k)
          | _ => u 0 (childIntSndIdx2D nSide 0 k)) + gInt (s, k) := fun s k ↦ by
    change (iti2DMergeC T *ᵥ gExt) (s, k) + (iti2DMergeD T *ᵥ gInt) (s, k) +
      iti2DMergeHInt h (s, k) = _
    rw [iti2DMergeC_mulVec, iti2DMergeD_mulVec]
    fin_cases s <;>
      · simp only [iti2DMergeHInt_apply, Fin.isValue]
        rw [hchild, Pi.add_apply, iti2DChildG_def, childItI_mulVec_decomp]
        simp only [itiChildFstSec2D_apply, itiChildSndSec2D_apply, Fin.isValue, Fin.val_zero,
          Fin.val_one, Fin.val_two]
        ring
  have hI0 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (0, k) +
      iti2DMergeHInt h (0, k) = u 1 (childIntFstIdx2D nSide 1 k) + gInt (0, k) := hIntRow 0
  have hI1 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (1, k) +
      iti2DMergeHInt h (1, k) = u 3 (childIntSndIdx2D nSide 3 k) + gInt (1, k) := hIntRow 1
  have hI2 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (2, k) +
      iti2DMergeHInt h (2, k) = u 1 (childIntSndIdx2D nSide 1 k) + gInt (2, k) := hIntRow 2
  have hI3 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (3, k) +
      iti2DMergeHInt h (3, k) = u 3 (childIntFstIdx2D nSide 3 k) + gInt (3, k) := hIntRow 3
  have hI4 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (4, k) +
      iti2DMergeHInt h (4, k) = u 0 (childIntFstIdx2D nSide 0 k) + gInt (4, k) := hIntRow 4
  have hI5 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (5, k) +
      iti2DMergeHInt h (5, k) = u 2 (childIntFstIdx2D nSide 2 k) + gInt (5, k) := hIntRow 5
  have hI6 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (6, k) +
      iti2DMergeHInt h (6, k) = u 2 (childIntSndIdx2D nSide 2 k) + gInt (6, k) := hIntRow 6
  have hI7 : ∀ k, (iti2DMergeC T *ᵥ gExt + iti2DMergeD T *ᵥ gInt) (7, k) +
      iti2DMergeHInt h (7, k) = u 0 (childIntSndIdx2D nSide 0 k) + gInt (7, k) := hIntRow 7
  constructor
  · rintro ⟨huE, h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨?_, ?_⟩
    · ext ⟨c, j⟩
      have he := hExtExpand c j
      rw [← huE c j] at he
      simp only [Pi.sub_apply]; linear_combination he
    · ext ⟨s, k⟩
      simp only [Pi.neg_apply]
      rcases hf8 s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hi := hI0 k; rw [h0 k] at hi; linear_combination hi
      · have hi := hI1 k; rw [h1 k] at hi; linear_combination hi
      · have hi := hI2 k; rw [h2 k] at hi; linear_combination hi
      · have hi := hI3 k; rw [h3 k] at hi; linear_combination hi
      · have hi := hI4 k; rw [h4 k] at hi; linear_combination hi
      · have hi := hI5 k; rw [h5 k] at hi; linear_combination hi
      · have hi := hI6 k; rw [h6 k] at hi; linear_combination hi
      · have hi := hI7 k; rw [h7 k] at hi; linear_combination hi
  · rintro ⟨hSysE, hSysI⟩
    refine ⟨fun c j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
    · have he := hExtExpand c j; have hs := congrFun hSysE (c, j)
      simp only [Pi.sub_apply] at hs; linear_combination he - hs
    · have hi := hI0 k; have hs := congrFun hSysI (0, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI1 k; have hs := congrFun hSysI (1, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI2 k; have hs := congrFun hSysI (2, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI3 k; have hs := congrFun hSysI (3, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI4 k; have hs := congrFun hSysI (4, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI5 k; have hs := congrFun hSysI (5, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI6 k; have hs := congrFun hSysI (6, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi
    · have hi := hI7 k; have hs := congrFun hSysI (7, k)
      simp only [Pi.neg_apply] at hs; linear_combination hs - hi

/-- **2D ItI Schur-Complement Merge Theorem (`eq:2D_ItI_merge_1`–`eq:2D_ItI_merge_2` +
`eq:merge_outputs_1`–`eq:merge_outputs_2`)**:
When `IsUnit (iti2DMergeD T)`, exterior outgoing impedance matching and the eight directional
interface impedance equations are equivalent to the merged parent ItI relation and interior
propagation formula. -/
theorem iti2DMerge_iff_schurOutputs
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (hD : IsUnit (iti2DMergeD T))
    (h u : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt uExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜)
    (hchild : ∀ c : Fin 4, u c = T c *ᵥ iti2DChildG gExt gInt c + h c) :
    ((∀ (c : Fin 4) (j : Fin (2 * nSide)), uExt (c, j) = u c (childExtIdx2D nSide c j)) ∧
      (∀ k : Fin nSide, u 1 (childIntFstIdx2D nSide 1 k) + gInt (0, k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntSndIdx2D nSide 3 k) + gInt (1, k) = 0) ∧
      (∀ k : Fin nSide, u 1 (childIntSndIdx2D nSide 1 k) + gInt (2, k) = 0) ∧
      (∀ k : Fin nSide, u 3 (childIntFstIdx2D nSide 3 k) + gInt (3, k) = 0) ∧
      (∀ k : Fin nSide, u 0 (childIntFstIdx2D nSide 0 k) + gInt (4, k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntFstIdx2D nSide 2 k) + gInt (5, k) = 0) ∧
      (∀ k : Fin nSide, u 2 (childIntSndIdx2D nSide 2 k) + gInt (6, k) = 0) ∧
      (∀ k : Fin nSide, u 0 (childIntSndIdx2D nSide 0 k) + gInt (7, k) = 0)) ↔
    (uExt = mergeT (iti2DMergeA T) (iti2DMergeB T) (iti2DMergeC T) (iti2DMergeD T) *ᵥ gExt +
        mergeH (iti2DMergeB T) (iti2DMergeD T) (iti2DMergeHExt h) (iti2DMergeHInt h) ∧
      gInt = mergeS (iti2DMergeC T) (iti2DMergeD T) *ᵥ gExt +
        mergeGTilde (iti2DMergeD T) (iti2DMergeHInt h)) :=
  (iti2DMerge_constraints_iff T h u gExt uExt gInt hchild).trans
    (mergeSystem_iff_schurOutputs (iti2DMergeA T) (iti2DMergeB T) (iti2DMergeC T) (iti2DMergeD T)
      hD (iti2DMergeHExt h) (iti2DMergeHInt h) gExt uExt gInt)

/-! ### Section 3: Block `2 × 2` Schur-Complement Inverse of `D` (`eq:ItI_D_inv`) -/

/-- Schur complement `W = I - D_{12} D_{21}` of the lower-right identity block in `iti2DMergeD`
(`appendix_2D_ItI.tex`, line 140). -/
def iti2DSchurW (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (Fin 4 × Fin nSide) (Fin 4 × Fin nSide) 𝕜 :=
  1 - iti2DMergeD12 T * iti2DMergeD21 T
theorem iti2DSchurW_def (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DSchurW T = 1 - iti2DMergeD12 T * iti2DMergeD21 T := rfl
@[simp, grind =] theorem iti2DSchurW_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) (r c : Fin 4 × Fin nSide) :
    iti2DSchurW T r c = (1 - iti2DMergeD12 T * iti2DMergeD21 T) r c := rfl

/-- Block `2 × 2` Schur-complement inverse formula (`eq:ItI_D_inv`):
`[[W⁻¹, -W⁻¹ D_{12}], [-D_{21} W⁻¹, I + D_{21} W⁻¹ D_{12}]]`. -/
noncomputable def iti2DMergeDBlockInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W D12 D21 : Matrix ι ι 𝕜) : Matrix (ι ⊕ ι) (ι ⊕ ι) 𝕜 :=
  Matrix.fromBlocks W⁻¹ (-(W⁻¹ * D12)) (-(D21 * W⁻¹)) (1 + D21 * W⁻¹ * D12)
theorem iti2DMergeDBlockInv_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W D12 D21 : Matrix ι ι 𝕜) :
    iti2DMergeDBlockInv W D12 D21 =
      Matrix.fromBlocks W⁻¹ (-(W⁻¹ * D12)) (-(D21 * W⁻¹)) (1 + D21 * W⁻¹ * D12) := rfl
@[simp, grind =] theorem iti2DMergeDBlockInv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W D12 D21 : Matrix ι ι 𝕜) (r c : ι ⊕ ι) :
    iti2DMergeDBlockInv W D12 D21 r c =
      Matrix.fromBlocks W⁻¹ (-(W⁻¹ * D12)) (-(D21 * W⁻¹)) (1 + D21 * W⁻¹ * D12) r c := rfl

/-- Reindexed Schur-complement inverse formula for `iti2DMergeD T` on `MergeItIIntIdx2D nSide`. -/
noncomputable def iti2DMergeDInvFormula
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    Matrix (MergeItIIntIdx2D nSide) (MergeItIIntIdx2D nSide) 𝕜 :=
  Matrix.reindex (mergeItIIntEquiv2D nSide).symm (mergeItIIntEquiv2D nSide).symm
    (iti2DMergeDBlockInv (iti2DSchurW T) (iti2DMergeD12 T) (iti2DMergeD21 T))
theorem iti2DMergeDInvFormula_def
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    iti2DMergeDInvFormula T =
      Matrix.reindex (mergeItIIntEquiv2D nSide).symm (mergeItIIntEquiv2D nSide).symm
        (iti2DMergeDBlockInv (iti2DSchurW T) (iti2DMergeD12 T) (iti2DMergeD21 T)) := rfl
@[simp, grind =] theorem iti2DMergeDInvFormula_apply
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (r c : MergeItIIntIdx2D nSide) :
    iti2DMergeDInvFormula T r c =
      iti2DMergeDBlockInv (iti2DSchurW T) (iti2DMergeD12 T) (iti2DMergeD21 T)
        (mergeItIIntEquiv2D nSide r) (mergeItIIntEquiv2D nSide c) := rfl

/-- General invertibility equivalence for `[[I, D_{12}], [D_{21}, I]]` via `W = I - D_{12} D_{21}`.
-/
theorem isUnit_block_antiDiag_iff_isUnit_schurW {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D12 D21 : Matrix ι ι 𝕜) :
    IsUnit (Matrix.fromBlocks (1 : Matrix ι ι 𝕜) D12 D21 1) ↔ IsUnit (1 - D12 * D21) := by
  let _ : Invertible (1 : Matrix ι ι 𝕜) := invertibleOne
  simpa only [invOf_one, mul_one] using
    (Matrix.isUnit_fromBlocks_iff_of_invertible₂₂ (A := (1 : Matrix ι ι 𝕜)) (B := D12)
      (C := D21) (D := (1 : Matrix ι ι 𝕜)))

/-- Right and left inverse identities for `[[I, D_{12}], [D_{21}, I]]` and
`iti2DMergeDBlockInv (1 - D12 * D21) D12 D21` (`eq:ItI_D_inv`). -/
theorem block_antiDiag_mul_schurInv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D12 D21 : Matrix ι ι 𝕜) (hW : IsUnit (1 - D12 * D21)) :
    Matrix.fromBlocks (1 : Matrix ι ι 𝕜) D12 D21 1 *
        iti2DMergeDBlockInv (1 - D12 * D21) D12 D21 = 1 ∧
      iti2DMergeDBlockInv (1 - D12 * D21) D12 D21 *
        Matrix.fromBlocks (1 : Matrix ι ι 𝕜) D12 D21 1 = 1 := by
  set W : Matrix ι ι 𝕜 := 1 - D12 * D21
  have hW_det : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have hmulR : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W hW_det
  have hmulL : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW_det
  have hW_eq : D12 * D21 * W⁻¹ = W⁻¹ - 1 := by
    have h : (1 - W) * W⁻¹ = W⁻¹ - 1 := by rw [sub_mul, one_mul, hmulR]
    simpa [W, sub_sub_cancel] using h
  have hW_eqL : W⁻¹ * D12 * D21 = W⁻¹ - 1 := by
    have h : W⁻¹ * (1 - W) = W⁻¹ - 1 := by rw [mul_sub, mul_one, hmulL]
    simpa [W, sub_sub_cancel, Matrix.mul_assoc] using h
  have hR12 : -(W⁻¹ * D12) + (D12 + D12 * (D21 * W⁻¹ * D12)) = 0 := by
    rw [← Matrix.mul_assoc D12 (D21 * W⁻¹) D12, ← Matrix.mul_assoc D12 D21 W⁻¹,
      hW_eq, sub_mul, one_mul]
    abel
  have hL21 : -(D21 * W⁻¹) + (D21 + D21 * W⁻¹ * D12 * D21) = 0 := by
    rw [Matrix.mul_assoc D21 W⁻¹ D12, Matrix.mul_assoc D21 (W⁻¹ * D12) D21, hW_eqL,
      mul_sub, mul_one]
    abel
  constructor
  · rw [iti2DMergeDBlockInv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [one_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hW_eq]; abel
    · simpa only [one_mul, Matrix.mul_neg, mul_add, mul_one] using hR12
    · rw [one_mul, add_neg_cancel]
    · rw [Matrix.mul_neg, one_mul, Matrix.mul_assoc D21 W⁻¹ D12]; abel
  · rw [iti2DMergeDBlockInv_def, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [mul_one, Matrix.neg_mul, hW_eqL]; abel
    · rw [Matrix.neg_mul, mul_one, add_neg_cancel]
    · simpa only [Matrix.neg_mul, add_mul, one_mul, mul_one] using hL21
    · rw [Matrix.neg_mul, mul_one, Matrix.mul_assoc D21 W⁻¹ D12]; abel

/-- Invertibility equivalence for `iti2DMergeD`:
`IsUnit (iti2DMergeD T) ↔ IsUnit (iti2DSchurW T)`. -/
theorem isUnit_iti2DMergeD_iff_isUnit_schurW
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜) :
    IsUnit (iti2DMergeD T) ↔ IsUnit (iti2DSchurW T) := by
  rw [iti2DMergeD_eq_reindex_fromBlocks, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self,
    ← Matrix.isUnit_iff_isUnit_det, isUnit_block_antiDiag_iff_isUnit_schurW, iti2DSchurW_def]

/-- Right inverse identity `iti2DMergeD T * iti2DMergeDInvFormula T = 1` when `iti2DSchurW T` is a
unit (`eq:ItI_D_inv`). -/
theorem iti2DMergeD_mul_invFormula
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (hW : IsUnit (iti2DSchurW T)) :
    iti2DMergeD T * iti2DMergeDInvFormula T = 1 := by
  have hmul := (block_antiDiag_mul_schurInv (iti2DMergeD12 T) (iti2DMergeD21 T)
    (by simpa [iti2DSchurW_def] using hW)).1
  rw [iti2DMergeD_eq_reindex_fromBlocks, iti2DMergeDInvFormula_def, iti2DSchurW_def,
    Matrix.reindex_apply, Matrix.reindex_apply]
  change (Matrix.fromBlocks 1 (iti2DMergeD12 T) (iti2DMergeD21 T) 1).submatrix
      (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide) *
    (iti2DMergeDBlockInv (1 - iti2DMergeD12 T * iti2DMergeD21 T) (iti2DMergeD12 T)
      (iti2DMergeD21 T)).submatrix (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide) = 1
  rw [Matrix.submatrix_mul_equiv _ _ (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide)
    (mergeItIIntEquiv2D nSide), hmul, Matrix.submatrix_one_equiv]

/-- Left inverse identity `iti2DMergeDInvFormula T * iti2DMergeD T = 1` when `iti2DSchurW T` is a
unit (`eq:ItI_D_inv`). -/
theorem iti2DMergeD_invFormula_mul
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (hW : IsUnit (iti2DSchurW T)) :
    iti2DMergeDInvFormula T * iti2DMergeD T = 1 := by
  have hmul := (block_antiDiag_mul_schurInv (iti2DMergeD12 T) (iti2DMergeD21 T)
    (by simpa [iti2DSchurW_def] using hW)).2
  rw [iti2DMergeD_eq_reindex_fromBlocks, iti2DMergeDInvFormula_def, iti2DSchurW_def,
    Matrix.reindex_apply, Matrix.reindex_apply]
  change (iti2DMergeDBlockInv (1 - iti2DMergeD12 T * iti2DMergeD21 T) (iti2DMergeD12 T)
      (iti2DMergeD21 T)).submatrix (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide) *
    (Matrix.fromBlocks 1 (iti2DMergeD12 T) (iti2DMergeD21 T) 1).submatrix
      (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide) = 1
  rw [Matrix.submatrix_mul_equiv _ _ (mergeItIIntEquiv2D nSide) (mergeItIIntEquiv2D nSide)
    (mergeItIIntEquiv2D nSide), hmul, Matrix.submatrix_one_equiv]

/-- Exact block Schur-complement inverse theorem (`eq:ItI_D_inv`):
when `IsUnit (iti2DSchurW T)`, `(iti2DMergeD T)⁻¹ = iti2DMergeDInvFormula T`. -/
theorem iti2DMergeD_inv_eq_formula
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (hW : IsUnit (iti2DSchurW T)) :
    (iti2DMergeD T)⁻¹ = iti2DMergeDInvFormula T :=
  Matrix.inv_eq_right_inv (iti2DMergeD_mul_invFormula T hW)

end ItI2DMerge

/-! ### Section 4: Concrete `p = 3, q = 1, η = 1` 2D Poisson ItI Witness and Eq. (34) Erratum -/

private lemma cglDiff1D_three_all :
    cglDiff1D 3 0 0 = -3 / 2 ∧ cglDiff1D 3 0 1 = 2 ∧ cglDiff1D 3 0 2 = -1 / 2 ∧
    cglDiff1D 3 1 0 = -1 / 2 ∧ cglDiff1D 3 1 1 = 0 ∧ cglDiff1D 3 1 2 = 1 / 2 ∧
    cglDiff1D 3 2 0 = 1 / 2 ∧ cglDiff1D 3 2 1 = -2 ∧ cglDiff1D 3 2 2 = 3 / 2 := by
  have hcgl := Polynomial.Chebyshev.cglNode_three_eq.1
  have h0 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := 1) (by simp)
  have h1 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X) (by simp)
  have h2 := cglDiff1D_mulVec_eval_poly (p := 3) (by omega) (poly := Polynomial.X ^ 2) (by simp)
  have hsimp : ∀ r : Fin 3,
      cglDiff1D 3 r 0 * 1 + cglDiff1D 3 r 1 * 1 + cglDiff1D 3 r 2 * 1 = 0 ∧
      cglDiff1D 3 r 0 * (-1) + cglDiff1D 3 r 1 * 0 + cglDiff1D 3 r 2 * 1 = 1 ∧
      cglDiff1D 3 r 0 * (-1) ^ 2 + cglDiff1D 3 r 1 * 0 ^ 2 + cglDiff1D 3 r 2 * 1 ^ 2 =
        2 * (![-1, 0, 1] : Fin 3 → ℝ) r := fun r ↦ by
    have e0 := congrFun h0 r; have e1 := congrFun h1 r; have e2 := congrFun h2 r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at e0 e1 e2
    rw [hcgl] at e0 e1 e2
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Polynomial.eval_one, Polynomial.derivative_one, Polynomial.eval_zero, Polynomial.eval_X,
      Polynomial.derivative_X, Polynomial.eval_pow, Polynomial.derivative_X_pow, Nat.cast_ofNat,
      Polynomial.eval_mul, Polynomial.eval_C, Nat.reduceSub, pow_one] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  obtain ⟨h00, h10, h20⟩ := hsimp 0
  obtain ⟨h01, h11, h21⟩ := hsimp 1
  obtain ⟨h02, h12, h22⟩ := hsimp 2
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one] at h20 h21 h22
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private lemma cglToGl1D_three_one :
    cglToGl1D 3 1 0 0 = 0 ∧ cglToGl1D 3 1 0 1 = 1 ∧ cglToGl1D 3 1 0 2 = 0 := by
  have hgl : glNode 1 0 = Polynomial.Chebyshev.cglNode 3 1 := by
    rw [glNode_apply, Polynomial.Chebyshev.cglNode_three_eq.1]
    change 2 * Quadrature.gaussLegendreUnitNodes 0 0 - 1 = ![-1, 0, 1] 1
    rw [Quadrature.gaussLegendreUnitNodes_zero_zero]; norm_num
  have hinj : Set.InjOn (Polynomial.Chebyshev.cglNode 3) ↑(Finset.univ : Finset (Fin 3)) :=
    (injective_cglNode_of_one_le (p := 3) (by omega)).injOn
  simp only [cglToGl1D_apply, hgl]
  refine ⟨Lagrange.eval_basis_of_ne (by decide : (0 : Fin 3) ≠ 1) (Finset.mem_univ (1 : Fin 3)),
    Lagrange.eval_basis_self hinj (Finset.mem_univ (1 : Fin 3)),
    Lagrange.eval_basis_of_ne (by decide : (2 : Fin 3) ≠ 1) (Finset.mem_univ (1 : Fin 3))⟩

private lemma glToCgl1D_three_one (i : Fin 3) : glToCgl1D 3 1 i 0 = 1 := by
  have h := congrFun (glToCgl1D_mulVec_one 3 (q := 1) (by omega)) i
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  simpa only [Matrix.mulVec, dotProduct, mul_one, huniv, Finset.sum_singleton] using h

private lemma incomingImpedanceMat2D_three_one_mulVec (u : Fin (3 ^ 2) → ℂ) :
    let G := incomingImpedanceMat2D 3 1
    (G *ᵥ u) 0 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (0, 0)) -
        2 * u (gridEquiv2D 3 (0, 1)) + 1 / 2 * u (gridEquiv2D 3 (0, 2)) ∧
    (G *ᵥ u) 1 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (1, 0)) -
        2 * u (gridEquiv2D 3 (1, 1)) + 1 / 2 * u (gridEquiv2D 3 (1, 2)) ∧
    (G *ᵥ u) 2 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (2, 0)) -
        2 * u (gridEquiv2D 3 (1, 0)) + 1 / 2 * u (gridEquiv2D 3 (0, 0)) ∧
    (G *ᵥ u) 3 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (2, 1)) -
        2 * u (gridEquiv2D 3 (1, 1)) + 1 / 2 * u (gridEquiv2D 3 (0, 1)) ∧
    (G *ᵥ u) 4 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (2, 2)) -
        2 * u (gridEquiv2D 3 (2, 1)) + 1 / 2 * u (gridEquiv2D 3 (2, 0)) ∧
    (G *ᵥ u) 5 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (1, 2)) -
        2 * u (gridEquiv2D 3 (1, 1)) + 1 / 2 * u (gridEquiv2D 3 (1, 0)) ∧
    (G *ᵥ u) 6 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (0, 2)) -
        2 * u (gridEquiv2D 3 (1, 2)) + 1 / 2 * u (gridEquiv2D 3 (2, 2)) ∧
    (G *ᵥ u) 7 = (3 / 2 + Complex.I) * u (gridEquiv2D 3 (0, 1)) -
        2 * u (gridEquiv2D 3 (1, 1)) + 1 / 2 * u (gridEquiv2D 3 (2, 1)) := by
  obtain ⟨hd00, hd01, hd02, _, _, _, hd20, hd21, hd22⟩ := cglDiff1D_three_all
  have h1ne : ∀ (a b : Fin 3), a ≠ b → (1 : Matrix (Fin 3) (Fin 3) ℝ) a b = 0 :=
    fun _ _ h ↦ Matrix.one_apply_ne h
  have hsp : sideToFullRow2D 3 0 = sidePanelEquiv2D 3 (0, 0) ∧
      sideToFullRow2D 3 1 = sidePanelEquiv2D 3 (0, 1) ∧
      sideToFullRow2D 3 2 = sidePanelEquiv2D 3 (1, 0) ∧
      sideToFullRow2D 3 3 = sidePanelEquiv2D 3 (1, 1) ∧
      sideToFullRow2D 3 4 = sidePanelEquiv2D 3 (2, 0) ∧
      sideToFullRow2D 3 5 = sidePanelEquiv2D 3 (2, 1) ∧
      sideToFullRow2D 3 6 = sidePanelEquiv2D 3 (3, 0) ∧
      sideToFullRow2D 3 7 = sidePanelEquiv2D 3 (3, 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have hb : bdryIdx2D 3 0 = gridEquiv2D 3 (0, 0) ∧ bdryIdx2D 3 1 = gridEquiv2D 3 (1, 0) ∧
      bdryIdx2D 3 2 = gridEquiv2D 3 (2, 0) ∧ bdryIdx2D 3 3 = gridEquiv2D 3 (2, 1) ∧
      bdryIdx2D 3 4 = gridEquiv2D 3 (2, 2) ∧ bdryIdx2D 3 5 = gridEquiv2D 3 (1, 2) ∧
      bdryIdx2D 3 6 = gridEquiv2D 3 (0, 2) ∧ bdryIdx2D 3 7 = gridEquiv2D 3 (0, 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  have hrev1 : (1 : Fin 3).rev = 1 := by decide
  have hrev0 : (0 : Fin 3).rev = 2 := by decide
  have hf2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3)];
     simp only [incomingImpedanceMat2D_apply, normalMatNoCorners2D_apply, normalMat2D_apply,
       hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1,
       hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1,
       hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, Equiv.symm_apply_apply,
       sideNormal2D_apply, sideGridIdx2D_apply, diffX2D_apply, diffY2D_apply,
       Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
       Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, hrev0, hrev1,
       Nat.reduceSub, hf2, Matrix.one_apply_eq, h1ne 0 1 (by decide), h1ne 0 2 (by decide),
       h1ne 1 0 (by decide), h1ne 1 2 (by decide), h1ne 2 0 (by decide), h1ne 2 1 (by decide),
       hd00, hd01, hd02, hd20, hd21, hd22];
     norm_num; ring)

private lemma laplacian2D_three_complex_mulVec (u : Fin (3 ^ 2) → ℂ) :
    ((laplacian2D 3).map Complex.ofReal *ᵥ u) (intIdx2D 3 0) =
      u (gridEquiv2D 3 (1, 0)) + u (gridEquiv2D 3 (2, 1)) +
        u (gridEquiv2D 3 (1, 2)) + u (gridEquiv2D 3 (0, 1)) -
        4 * u (gridEquiv2D 3 (1, 1)) := by
  obtain ⟨hd00, hd01, hd02, hd10, hd11, hd12, hd20, hd21, hd22⟩ := cglDiff1D_three_all
  have hint0 : intIdx2D 3 0 = gridEquiv2D 3 (1, 1) := by simp [intIdx2D_apply]
  have hdcgl : ∀ a b : Fin 3, cglDiff1D 3 a b =
      (!![(-3 / 2 : ℝ), 2, -1 / 2; -1 / 2, 0, 1 / 2; 1 / 2, -2, 3 / 2] :
        Matrix (Fin 3) (Fin 3) ℝ) a b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> assumption
  have hlap11 : ∀ i j : Fin 3,
      laplacian2D 3 (gridEquiv2D 3 (1, 1)) (gridEquiv2D 3 (i, j)) =
        if i = 1 ∧ j = 1 then (-4 : ℝ) else if i = 1 ∨ j = 1 then 1 else 0 := fun i j ↦ by
    rw [laplacian2D_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp (gridEquiv2D 3), ← Equiv.sum_comp (gridEquiv2D 3)]
    simp only [diffX2D_apply, diffY2D_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_three, Fin.isValue, hdcgl]
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (gridEquiv2D 3), hint0]
  simp only [Matrix.map_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, hlap11,
    Fin.reduceEq, and_self, and_false, false_and, or_self, or_true, true_or, ↓reduceIte,
    Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

private lemma isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h : ∀ v, M *ᵥ v = 0 → v = 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv (h v hMv)

/-- Invertibility of the `p = 3, η = 1` 2D Poisson ItI bordering matrix `B` over `ℂ`. -/
theorem poisson2D_three_itiLocalB_isUnit :
    IsUnit ((itiLocalB (splitEquiv2D (p := 3) (by omega))
      (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)).submatrix id
      (splitEquiv2D (p := 3) (by omega))) := by
  set e := splitEquiv2D (p := 3) (by omega)
  apply isUnit_of_mulVec_eq_zero
  intro v hv
  set u : Fin (3 ^ 2) → ℂ := v ∘ e.symm
  have huv : itiLocalB e (incomingImpedanceMat2D 3 1)
      ((laplacian2D 3).map Complex.ofReal) *ᵥ u = 0 := by
    ext r; have hr := congrFun hv r
    change (∑ i, (itiLocalB e (incomingImpedanceMat2D 3 1)
      ((laplacian2D 3).map Complex.ofReal)).submatrix id e r i * v i) = 0 at hr
    rw [← Equiv.sum_comp e.symm] at hr
    simpa [u, Matrix.mulVec, dotProduct] using hr
  have hg : ∀ k : Fin (4 * 3 - 4), (incomingImpedanceMat2D 3 1 *ᵥ u) k = 0 := fun k ↦ by
    have hk := congrFun huv (Sum.inl k)
    simp only [Matrix.mulVec, dotProduct, itiLocalB_apply, Pi.zero_apply] at hk
    exact hk
  have hL : ((laplacian2D 3).map Complex.ofReal *ᵥ u) (intIdx2D 3 0) = 0 := by
    have h0 := congrFun huv (Sum.inr 0)
    simp only [Matrix.mulVec, dotProduct, itiLocalB_apply, Pi.zero_apply, e] at h0
    exact h0
  rw [laplacian2D_three_complex_mulVec] at hL
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := incomingImpedanceMat2D_three_one_mulVec u
  rw [hg 0] at e0; rw [hg 1] at e1; rw [hg 2] at e2; rw [hg 3] at e3
  rw [hg 4] at e4; rw [hg 5] at e5; rw [hg 6] at e6; rw [hg 7] at e7
  have hu11 : u (gridEquiv2D 3 (1, 1)) = 0 := by
    have hm : (4 * Complex.I) * u (gridEquiv2D 3 (1, 1)) = 0 := by
      linear_combination -(e1 + e3 + e5 + e7) - (2 + Complex.I) * hL
    exact (mul_eq_zero.mp hm).resolve_left (by norm_num [Complex.ext_iff])
  have h2I : (2 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
  have hs10 : u (gridEquiv2D 3 (1, 0)) + u (gridEquiv2D 3 (1, 2)) = 0 :=
    (mul_eq_zero.mp (by linear_combination -e1 - e5 + 4 * hu11 :
      (2 + Complex.I) * (u (gridEquiv2D 3 (1, 0)) + u (gridEquiv2D 3 (1, 2))) = 0)).resolve_left h2I
  have hd10 : u (gridEquiv2D 3 (1, 0)) - u (gridEquiv2D 3 (1, 2)) = 0 :=
    (mul_eq_zero.mp (by linear_combination -e1 + e5 :
      (1 + Complex.I) * (u (gridEquiv2D 3 (1, 0)) - u (gridEquiv2D 3 (1, 2))) = 0)).resolve_left h1I
  have hu10 : u (gridEquiv2D 3 (1, 0)) = 0 := by linear_combination (hs10 + hd10) / 2
  have hu12 : u (gridEquiv2D 3 (1, 2)) = 0 := by linear_combination (hs10 - hd10) / 2
  have hs21 : u (gridEquiv2D 3 (2, 1)) + u (gridEquiv2D 3 (0, 1)) = 0 :=
    (mul_eq_zero.mp (by linear_combination -e3 - e7 + 4 * hu11 :
      (2 + Complex.I) * (u (gridEquiv2D 3 (2, 1)) + u (gridEquiv2D 3 (0, 1))) = 0)).resolve_left h2I
  have hd21 : u (gridEquiv2D 3 (2, 1)) - u (gridEquiv2D 3 (0, 1)) = 0 :=
    (mul_eq_zero.mp (by linear_combination -e3 + e7 :
      (1 + Complex.I) * (u (gridEquiv2D 3 (2, 1)) - u (gridEquiv2D 3 (0, 1))) = 0)).resolve_left h1I
  have hu21 : u (gridEquiv2D 3 (2, 1)) = 0 := by linear_combination (hs21 + hd21) / 2
  have hu01 : u (gridEquiv2D 3 (0, 1)) = 0 := by linear_combination (hs21 - hd21) / 2
  have hu00 : u (gridEquiv2D 3 (0, 0)) = 0 := by
    set a : ℂ := 3 / 2 + Complex.I
    have hm : (a ^ 4 - (1 / 2 : ℂ) ^ 4) * u (gridEquiv2D 3 (0, 0)) = 0 := by
      linear_combination -(a ^ 3 * e0) + (1 / 2) * a ^ 2 * e6 - (1 / 4) * a * e4 +
        (1 / 8) * e2 + 2 * a ^ 3 * hu01 - a ^ 2 * hu12 + (1 / 2) * a * hu21 - (1 / 4) * hu10
    have ha4 : a ^ 4 - (1 / 2 : ℂ) ^ 4 ≠ 0 := by
      simp only [a]
      intro hz
      have hre := congrArg Complex.re hz
      norm_num [pow_succ, Complex.mul_re, Complex.mul_im] at hre
    exact (mul_eq_zero.mp hm).resolve_left ha4
  have ha : (3 / 2 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
  have hu20 : u (gridEquiv2D 3 (2, 0)) = 0 := (mul_eq_zero.mp (by
    linear_combination -e2 + 2 * hu10 - (1 / 2) * hu00 :
      (3 / 2 + Complex.I) * u (gridEquiv2D 3 (2, 0)) = 0)).resolve_left ha
  have hu22 : u (gridEquiv2D 3 (2, 2)) = 0 := (mul_eq_zero.mp (by
    linear_combination -e4 + 2 * hu21 - (1 / 2) * hu20 :
      (3 / 2 + Complex.I) * u (gridEquiv2D 3 (2, 2)) = 0)).resolve_left ha
  have hu02 : u (gridEquiv2D 3 (0, 2)) = 0 := (mul_eq_zero.mp (by
    linear_combination -e6 + 2 * hu12 - (1 / 2) * hu22 :
      (3 / 2 + Complex.I) * u (gridEquiv2D 3 (0, 2)) = 0)).resolve_left ha
  have hu_zero : u = 0 := by
    ext x
    rcases hxy : (gridEquiv2D 3).symm x with ⟨i, j⟩
    have hx : x = gridEquiv2D 3 (i, j) := (Equiv.symm_apply_eq (gridEquiv2D 3)).mp hxy
    subst hx; fin_cases i <;> fin_cases j <;> simp only [Pi.zero_apply] <;> assumption
  ext x; simpa [u] using congrFun hu_zero (e x)

/-- Leaf-level `p = 3, q = 1, η = 1` 2D Poisson ItI matrix on `[-1, 1]^2` indexed by
`PanelIdx2D 1`. -/
noncomputable def poisson2DLeafItI : Matrix (PanelIdx2D 1) (PanelIdx2D 1) ℂ :=
  (itiLocalT (splitEquiv2D (p := 3) (by omega)) (incomingImpedanceMat2D 3 1)
    ((laplacian2D 3).map Complex.ofReal) ((itiInterpP2D 3 1).map Complex.ofReal)
    ((itiInterpQ2D 3 1).map Complex.ofReal) (outgoingImpedanceMat2D 3 1)).submatrix
    (sidePanelEquiv2D 1) (sidePanelEquiv2D 1)
theorem poisson2DLeafItI_def :
    poisson2DLeafItI =
      (itiLocalT (splitEquiv2D (p := 3) (by omega)) (incomingImpedanceMat2D 3 1)
        ((laplacian2D 3).map Complex.ofReal) ((itiInterpP2D 3 1).map Complex.ofReal)
        ((itiInterpQ2D 3 1).map Complex.ofReal) (outgoingImpedanceMat2D 3 1)).submatrix
        (sidePanelEquiv2D 1) (sidePanelEquiv2D 1) := rfl
@[simp, grind =] theorem poisson2DLeafItI_apply (r c : PanelIdx2D 1) :
    poisson2DLeafItI r c =
      itiLocalT (splitEquiv2D (p := 3) (by omega)) (incomingImpedanceMat2D 3 1)
        ((laplacian2D 3).map Complex.ofReal) ((itiInterpP2D 3 1).map Complex.ofReal)
        ((itiInterpQ2D 3 1).map Complex.ofReal) (outgoingImpedanceMat2D 3 1)
        (sidePanelEquiv2D 1 r) (sidePanelEquiv2D 1 c) := rfl

private lemma solve_pair_2I (x y a b : ℂ)
    (hs : (2 + Complex.I) * (x + y) = a) (hd : (1 + Complex.I) * (x - y) = b) :
    x = ((2 - Complex.I) / 10) * a + ((1 - Complex.I) / 4) * b ∧
      y = ((2 - Complex.I) / 10) * a - ((1 - Complex.I) / 4) * b := by
  have h2I : (2 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
  have h2inv : (2 + Complex.I : ℂ)⁻¹ = (2 - Complex.I) / 5 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -Complex.I_sq / 5
  have h1inv : (1 + Complex.I : ℂ)⁻¹ = (1 - Complex.I) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -Complex.I_sq / 2
  have hs' : x + y = (2 - Complex.I) / 5 * a := by
    have := congrArg ((2 + Complex.I)⁻¹ * ·) hs
    rwa [← mul_assoc, inv_mul_cancel₀ h2I, one_mul, h2inv] at this
  have hd' : x - y = (1 - Complex.I) / 2 * b := by
    have := congrArg ((1 + Complex.I)⁻¹ * ·) hd
    rwa [← mul_assoc, inv_mul_cancel₀ h1I, one_mul, h1inv] at this
  exact ⟨by linear_combination (hs' + hd') / 2, by linear_combination (hs' - hd') / 2⟩

/-- Explicit symmetric circulant `4 × 4` evaluation of the `p = 3, q = 1, η = 1` 2D Poisson leaf
ItI matrix `poisson2DLeafItI` over `ℂ`: diagonal `(-1 - 7i)/10`, adjacent `(-2 + i)/5`,
opposite `(-1 + 3i)/10`. -/
theorem poisson2DLeafItI_eq :
    ∀ r c : PanelIdx2D 1,
      poisson2DLeafItI r c =
        (!![((-1 - 7 * Complex.I) / 10 : ℂ), (-2 + Complex.I) / 5,
            (-1 + 3 * Complex.I) / 10, (-2 + Complex.I) / 5;
            (-2 + Complex.I) / 5, (-1 - 7 * Complex.I) / 10,
            (-2 + Complex.I) / 5, (-1 + 3 * Complex.I) / 10;
            (-1 + 3 * Complex.I) / 10, (-2 + Complex.I) / 5,
            (-1 - 7 * Complex.I) / 10, (-2 + Complex.I) / 5;
            (-2 + Complex.I) / 5, (-1 + 3 * Complex.I) / 10,
            (-2 + Complex.I) / 5, (-1 - 7 * Complex.I) / 10] : Matrix (Fin 4) (Fin 4) ℂ)
          r.1 c.1 := by
  obtain ⟨hq0, hq1, hq2⟩ := cglToGl1D_three_one
  set e := splitEquiv2D (p := 3) (by omega)
  have hsp : ∀ s : Fin 4, sidePanelEquiv2D 1 (s, 0) = ⟨s.val, by omega⟩ := fun s ↦ by
    fin_cases s <;> decide
  have hsp_symm : ∀ s : Fin (4 * 1), (sidePanelEquiv2D 1).symm s = (⟨s.val, s.isLt⟩, 0) :=
    fun s ↦ (sidePanelEquiv2D 1).injective (by rw [Equiv.apply_symm_apply, hsp])
  have huniv4 : (Finset.univ : Finset (Fin (4 * 1))) = {0, 1, 2, 3} := by decide
  have hmk4 : ∀ (s : Fin (4 * 1)) (t : Fin 4),
      ((⟨s.val, s.isLt⟩ : Fin 4) = t) ↔ (s.val = t.val) := fun _ _ ↦ Fin.ext_iff
  have hf41 : ∀ r : Fin (4 * 1), r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by decide
  have hmulVec : ∀ g : Fin (4 * 1) → ℂ,
      itiLocalT e (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)
        ((itiInterpP2D 3 1).map Complex.ofReal) ((itiInterpQ2D 3 1).map Complex.ofReal)
        (outgoingImpedanceMat2D 3 1) *ᵥ g =
        ![(-1 - 7 * Complex.I) / 10 * g 0 + (-2 + Complex.I) / 5 * g 1 +
            (-1 + 3 * Complex.I) / 10 * g 2 + (-2 + Complex.I) / 5 * g 3,
          (-2 + Complex.I) / 5 * g 0 + (-1 - 7 * Complex.I) / 10 * g 1 +
            (-2 + Complex.I) / 5 * g 2 + (-1 + 3 * Complex.I) / 10 * g 3,
          (-1 + 3 * Complex.I) / 10 * g 0 + (-2 + Complex.I) / 5 * g 1 +
            (-1 - 7 * Complex.I) / 10 * g 2 + (-2 + Complex.I) / 5 * g 3,
          (-2 + Complex.I) / 5 * g 0 + (-1 + 3 * Complex.I) / 10 * g 1 +
            (-2 + Complex.I) / 5 * g 2 + (-1 - 7 * Complex.I) / 10 * g 3] := by
    intro g
    set u := itiLocalY e (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)
      ((itiInterpP2D 3 1).map Complex.ofReal) *ᵥ g
    have hv0 : itiLocalV e (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)
        (0 : Fin ((3 - 2) ^ 2) → ℂ) = 0 := by simp only [itiLocalV_def, Matrix.mulVec_zero]
    have hsys := itiLocalSolve_system_eq e (incomingImpedanceMat2D 3 1)
      ((laplacian2D 3).map Complex.ofReal) poisson2D_three_itiLocalB_isUnit
      ((itiInterpP2D 3 1).map Complex.ofReal) ((itiInterpQ2D 3 1).map Complex.ofReal)
      (outgoingImpedanceMat2D 3 1) g 0
    rw [hv0, add_zero] at hsys
    have hB := hsys.1
    have hP : ∀ (s : Fin 4),
        ((itiInterpP2D 3 1).map Complex.ofReal *ᵥ g) ⟨2 * s.val + 1, by omega⟩ =
          g ⟨s.val, s.isLt⟩ := fun s ↦ by
      have hbs : bdrySplit2D (p := 3) ⟨2 * s.val + 1, by omega⟩ = (s, 1) := by
        fin_cases s <;> decide
      rw [Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply, itiInterpP2D_apply, huniv4, hbs, hsp_symm,
        glToCgl1D_three_one, hmk4, Fin.isValue]
      fin_cases s <;> simp [Finset.sum_insert, Finset.sum_singleton]
    have hgAt : ∀ (idx : Fin (4 * 3 - 4)),
        (incomingImpedanceMat2D 3 1 *ᵥ u) idx =
          ((itiInterpP2D 3 1).map Complex.ofReal *ᵥ g) idx := fun idx ↦ by
      have hi := congrFun hB (Sum.inl idx)
      simp only [Matrix.mulVec, dotProduct, itiLocalB_apply, Sum.elim_inl] at hi
      exact hi
    have hg1 : (incomingImpedanceMat2D 3 1 *ᵥ u) 1 = g 0 := (hgAt 1).trans (hP 0)
    have hg3 : (incomingImpedanceMat2D 3 1 *ᵥ u) 3 = g 1 := (hgAt 3).trans (hP 1)
    have hg5 : (incomingImpedanceMat2D 3 1 *ᵥ u) 5 = g 2 := (hgAt 5).trans (hP 2)
    have hg7 : (incomingImpedanceMat2D 3 1 *ᵥ u) 7 = g 3 := (hgAt 7).trans (hP 3)
    have hL : ((laplacian2D 3).map Complex.ofReal *ᵥ u) (intIdx2D 3 0) = 0 := by
      have h0 := congrFun hB (Sum.inr 0)
      simp only [Matrix.mulVec, dotProduct, itiLocalB_apply, Sum.elim_inr, e] at h0
      exact h0
    rw [laplacian2D_three_complex_mulVec] at hL
    obtain ⟨_, e1, _, e3, _, e5, _, e7⟩ := incomingImpedanceMat2D_three_one_mulVec u
    rw [hg1] at e1; rw [hg3] at e3; rw [hg5] at e5; rw [hg7] at e7
    have hu11 : u (gridEquiv2D 3 (1, 1)) = -(Complex.I / 4) * (g 0 + g 1 + g 2 + g 3) := by
      have hm : (4 * Complex.I) * u (gridEquiv2D 3 (1, 1)) = g 0 + g 1 + g 2 + g 3 := by
        linear_combination -e1 - e3 - e5 - e7 - (2 + Complex.I) * hL
      have h4I : (4 * Complex.I : ℂ) ≠ 0 := by norm_num [Complex.ext_iff]
      have hinv : (4 * Complex.I : ℂ)⁻¹ = -(Complex.I / 4) := by
        apply inv_eq_of_mul_eq_one_right; linear_combination -Complex.I_sq
      calc u (gridEquiv2D 3 (1, 1))
          = (4 * Complex.I)⁻¹ * (4 * Complex.I * u (gridEquiv2D 3 (1, 1))) := by
              rw [← mul_assoc, inv_mul_cancel₀ h4I, one_mul]
        _ = (-(Complex.I / 4)) * (g 0 + g 1 + g 2 + g 3) := by rw [hm, hinv]
    obtain ⟨hm0, hm2⟩ := solve_pair_2I (u (gridEquiv2D 3 (1, 0))) (u (gridEquiv2D 3 (1, 2)))
      (g 0 + g 2 - Complex.I * (g 0 + g 1 + g 2 + g 3)) (g 0 - g 2)
      (by linear_combination -e1 - e5 + 4 * hu11) (by linear_combination -e1 + e5)
    obtain ⟨hm1, hm3⟩ := solve_pair_2I (u (gridEquiv2D 3 (2, 1))) (u (gridEquiv2D 3 (0, 1)))
      (g 1 + g 3 - Complex.I * (g 0 + g 1 + g 2 + g 3)) (g 1 - g 3)
      (by linear_combination -e3 - e7 + 4 * hu11) (by linear_combination -e3 + e7)
    have hQ : ∀ r : Fin (4 * 1),
        (((itiInterpQ2D 3 1).map Complex.ofReal) *ᵥ (outgoingImpedanceMat2D 3 1 *ᵥ u)) r =
          (outgoingImpedanceMat2D 3 1 *ᵥ u) (sidePanelEquiv2D 3 (⟨r.val, r.isLt⟩, 1)) := fun r ↦ by
      rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (sidePanelEquiv2D 3)]
      simp only [Matrix.map_apply, itiInterpQ2D_apply, Equiv.symm_apply_apply, hsp_symm,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.isValue, hq0, hq1, hq2,
        apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one, ite_self, ite_mul,
        zero_mul, one_mul, add_zero, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hdiff : ∀ idx : Fin (4 * 3 - 4),
        (outgoingImpedanceMat2D 3 1 *ᵥ u) (sideToFullRow2D 3 idx) =
          (incomingImpedanceMat2D 3 1 *ᵥ u) idx -
            2 * Complex.I * u (bdryIdx2D 3 idx) := fun idx ↦ by
      have hd := incoming_sub_outgoing_mulVec 3 1 u idx
      simp only [Complex.ofReal_one, mul_one] at hd; linear_combination -hd
    have hs0 : sideToFullRow2D 3 1 = sidePanelEquiv2D 3 (0, 1) ∧
        sideToFullRow2D 3 3 = sidePanelEquiv2D 3 (1, 1) ∧
        sideToFullRow2D 3 5 = sidePanelEquiv2D 3 (2, 1) ∧
        sideToFullRow2D 3 7 = sidePanelEquiv2D 3 (3, 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have hb0 : bdryIdx2D 3 1 = gridEquiv2D 3 (1, 0) ∧
        bdryIdx2D 3 3 = gridEquiv2D 3 (2, 1) ∧
        bdryIdx2D 3 5 = gridEquiv2D 3 (1, 2) ∧
        bdryIdx2D 3 7 = gridEquiv2D 3 (0, 1) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
    have hOut0 : itiLocalT e (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)
        ((itiInterpP2D 3 1).map Complex.ofReal) ((itiInterpQ2D 3 1).map Complex.ofReal)
        (outgoingImpedanceMat2D 3 1) *ᵥ g =
        (itiInterpQ2D 3 1).map Complex.ofReal *ᵥ (outgoingImpedanceMat2D 3 1 *ᵥ u) := by
      rw [itiLocalT_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hOut0]
    ext r
    rcases hf41 r with rfl | rfl | rfl | rfl
    · rw [hQ 0]; change (outgoingImpedanceMat2D 3 1 *ᵥ u) (sidePanelEquiv2D 3 (0, 1)) = _
      rw [← hs0.1, hdiff 1, hb0.1, hg1, hm0]
      norm_num [Complex.ext_iff]; constructor <;> ring
    · rw [hQ 1]; change (outgoingImpedanceMat2D 3 1 *ᵥ u) (sidePanelEquiv2D 3 (1, 1)) = _
      rw [← hs0.2.1, hdiff 3, hb0.2.1, hg3, hm1]
      norm_num [Complex.ext_iff]; constructor <;> ring
    · rw [hQ 2]; change (outgoingImpedanceMat2D 3 1 *ᵥ u) (sidePanelEquiv2D 3 (2, 1)) = _
      rw [← hs0.2.2.1, hdiff 5, hb0.2.2.1, hg5, hm2]
      norm_num [Complex.ext_iff]; constructor <;> ring
    · rw [hQ 3]; change (outgoingImpedanceMat2D 3 1 *ᵥ u) (sidePanelEquiv2D 3 (3, 1)) = _
      rw [← hs0.2.2.2, hdiff 7, hb0.2.2.2, hg7, hm3]
      norm_num [Complex.ext_iff]; constructor <;> ring
  intro ⟨r, k⟩ ⟨c, l⟩
  have hk : k = 0 := Subsingleton.elim k 0
  have hl : l = 0 := Subsingleton.elim l 0
  subst hk hl
  rw [poisson2DLeafItI_apply, hsp r, hsp c]
  have hcol := congrFun (hmulVec (Pi.single ⟨c.val, by omega⟩ 1)) ⟨r.val, by omega⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
  change itiLocalT e (incomingImpedanceMat2D 3 1) ((laplacian2D 3).map Complex.ofReal)
    ((itiInterpP2D 3 1).map Complex.ofReal) ((itiInterpQ2D 3 1).map Complex.ofReal)
    (outgoingImpedanceMat2D 3 1) ⟨r.val, by omega⟩ ⟨c.val, by omega⟩ = _
  rw [hcol]
  fin_cases r <;> fin_cases c <;> simp

/-- **Non-Vacuity of `iti2DSchurW` on `p = 3, q = 1, η = 1` 2D Poisson**:
For four identical `poisson2DLeafItI` children, the Schur complement
`iti2DSchurW (fun _ ↦ poisson2DLeafItI)` is invertible (`IsUnit`). -/
theorem poisson2D_three_iti2DSchurW_isUnit :
    IsUnit (iti2DSchurW (fun _ : Fin 4 ↦ poisson2DLeafItI)) := by
  set T : Fin 4 → Matrix (PanelIdx2D 1) (PanelIdx2D 1) ℂ := fun _ ↦ poisson2DLeafItI
  set t0 : ℂ := (-1 - 7 * Complex.I) / 10
  set t1 : ℂ := (-2 + Complex.I) / 5
  have hf4 : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hleaf : ∀ a b : Fin 4, poisson2DLeafItI (a, 0) (b, 0) =
      (!![t0, t1, (-1 + 3 * Complex.I) / 10, t1;
          t1, t0, t1, (-1 + 3 * Complex.I) / 10;
          (-1 + 3 * Complex.I) / 10, t1, t0, t1;
          t1, (-1 + 3 * Complex.I) / 10, t1, t0] : Matrix (Fin 4) (Fin 4) ℂ) a b := fun a b ↦ by
    rw [poisson2DLeafItI_eq]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have hrev0 : Fin.rev (0 : Fin 1) = 0 := rfl
  have hD12 : ∀ r c : Fin 4 × Fin 1,
      iti2DMergeD12 T r c =
        (!![t0, t1, 0, 0; 0, 0, t1, t0; t1, t0, 0, 0; 0, 0, t0, t1] :
          Matrix (Fin 4) (Fin 4) ℂ) r.1 c.1 := fun ⟨r, k⟩ ⟨c, l⟩ ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl
    rcases hf4 r with rfl | rfl | rfl | rfl <;> rcases hf4 c with rfl | rfl | rfl | rfl <;>
      · simp only [iti2DMergeD12_apply, childIntFstIdx2D_apply, childIntSndIdx2D_apply, T,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hrev0]
        try rw [hleaf]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have hD21 : ∀ r c : Fin 4 × Fin 1,
      iti2DMergeD21 T r c =
        (!![t0, t1, 0, 0; 0, 0, t0, t1; 0, 0, t1, t0; t1, t0, 0, 0] :
          Matrix (Fin 4) (Fin 4) ℂ) r.1 c.1 := fun ⟨r, k⟩ ⟨c, l⟩ ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl
    rcases hf4 r with rfl | rfl | rfl | rfl <;> rcases hf4 c with rfl | rfl | rfl | rfl <;>
      · simp only [iti2DMergeD21_apply, childIntFstIdx2D_apply, childIntSndIdx2D_apply, T,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hrev0]
        try rw [hleaf]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  set a : ℂ := 1 - t0 ^ 2
  set b : ℂ := -(t0 * t1)
  set c : ℂ := -(t1 ^ 2)
  have hW : ∀ r s : Fin 4 × Fin 1,
      iti2DSchurW T r s =
        (!![a, b, b, c; b, a, c, b; b, c, a, b; c, b, b, a] :
          Matrix (Fin 4) (Fin 4) ℂ) r.1 s.1 := fun ⟨r, k⟩ ⟨s, l⟩ ↦ by
    have hk : k = 0 := Subsingleton.elim k 0
    have hl : l = 0 := Subsingleton.elim l 0
    subst hk hl
    rw [iti2DSchurW_apply, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one, Fin.sum_univ_four, hD12, hD21, Matrix.one_apply,
      Prod.mk.injEq, and_true, Fin.isValue]
    rcases hf4 r with rfl | rfl | rfl | rfl <;> rcases hf4 s with rfl | rfl | rfl | rfl <;>
      · simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          Fin.reduceEq, ↓reduceIte, a, b, c]
        ring
  apply isUnit_of_mulVec_eq_zero
  intro v hv
  set x0 := v (0, 0); set x1 := v (1, 0); set x2 := v (2, 0); set x3 := v (3, 0)
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4,
      (!![a, b, b, c; b, a, c, b; b, c, a, b; c, b, b, a] : Matrix (Fin 4) (Fin 4) ℂ) i j *
        v (j, 0) = 0 := fun i ↦ by
    have hi := congrFun hv (i, 0)
    change ∑ p : Fin 4 × Fin 1, iti2DSchurW T (i, 0) p * v p = 0 at hi
    rw [Fintype.sum_prod_type] at hi
    simp_rw [Fin.sum_univ_one, hW] at hi
    exact hi
  have e0 : a * x0 + b * x1 + b * x2 + c * x3 = 0 := by
    simpa [Fin.sum_univ_four, x0, x1, x2, x3, add_assoc] using hrow 0
  have e1 : b * x0 + a * x1 + c * x2 + b * x3 = 0 := by
    simpa [Fin.sum_univ_four, x0, x1, x2, x3, add_assoc] using hrow 1
  have e2 : b * x0 + c * x1 + a * x2 + b * x3 = 0 := by
    simpa [Fin.sum_univ_four, x0, x1, x2, x3, add_assoc] using hrow 2
  have e3 : c * x0 + b * x1 + b * x2 + a * x3 = 0 := by
    simpa [Fin.sum_univ_four, x0, x1, x2, x3, add_assoc] using hrow 3
  have hneRe : ∀ z : ℂ, z.re ≠ 0 → z ≠ 0 := fun _ h hz ↦ h (by rw [hz]; rfl)
  have hac : a - c ≠ 0 := hneRe _ (by
    simp only [a, c, t0, t1]; norm_num [pow_two, Complex.mul_re, Complex.mul_im])
  have habc1 : a + 2 * b + c ≠ 0 := hneRe _ (by
    simp only [a, b, c, t0, t1]; norm_num [pow_two, Complex.mul_re, Complex.mul_im])
  have habc2 : a - 2 * b + c ≠ 0 := hneRe _ (by
    simp only [a, b, c, t0, t1]; norm_num [pow_two, Complex.mul_re, Complex.mul_im])
  have h03 : x0 - x3 = 0 := (mul_eq_zero.mp (by
    linear_combination e0 - e3 : (a - c) * (x0 - x3) = 0)).resolve_left hac
  have h12 : x1 - x2 = 0 := (mul_eq_zero.mp (by
    linear_combination e1 - e2 : (a - c) * (x1 - x2) = 0)).resolve_left hac
  have hs1 : x0 + x1 + x2 + x3 = 0 := (mul_eq_zero.mp (by
    linear_combination e0 + e1 + e2 + e3 : (a + 2 * b + c) * (x0 + x1 + x2 + x3) = 0)).resolve_left
      habc1
  have hs2 : x0 - x1 - x2 + x3 = 0 := (mul_eq_zero.mp (by
    linear_combination e0 - e1 - e2 + e3 : (a - 2 * b + c) * (x0 - x1 - x2 + x3) = 0)).resolve_left
      habc2
  ext ⟨i, k⟩
  have hk : k = 0 := Subsingleton.elim k 0
  subst hk
  fin_cases i <;> simp only [Pi.zero_apply]
  · change x0 = 0; linear_combination (hs1 + hs2 + 2 * h03) / 4
  · change x1 = 0; linear_combination (hs1 - hs2 + 2 * h12) / 4
  · change x2 = 0; linear_combination (hs1 - hs2 - 2 * h12) / 4
  · change x3 = 0; linear_combination (hs1 + hs2 - 2 * h03) / 4

/-- **End-to-End 2D Leaf Poisson ItI Quadtree Merge Non-Vacuity Theorem**:
On four `p = 3, q = 1, η = 1` 2D Poisson leaf ItI matrices (`poisson2DLeafItI`), the Schur
complement `iti2DSchurW` is invertible, the `8 × 8` interior interface matrix `iti2DMergeD` is
invertible (`IsUnit`), and `(iti2DMergeD _)⁻¹ = iti2DMergeDInvFormula _`. -/
theorem poisson2D_three_iti2DMergeD_isUnit :
    IsUnit (iti2DSchurW (fun _ : Fin 4 ↦ poisson2DLeafItI)) ∧
      IsUnit (iti2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafItI)) ∧
      (iti2DMergeD (fun _ : Fin 4 ↦ poisson2DLeafItI))⁻¹ =
        iti2DMergeDInvFormula (fun _ : Fin 4 ↦ poisson2DLeafItI) :=
  ⟨poisson2D_three_iti2DSchurW_isUnit,
    (isUnit_iti2DMergeD_iff_isUnit_schurW _).mpr poisson2D_three_iti2DSchurW_isUnit,
    iti2DMergeD_inv_eq_formula _ poisson2D_three_iti2DSchurW_isUnit⟩

/-- Literal displayed RHS of equation (34) (`appendix_2D_ItI.tex`, line 89):
`g^(a)_5 + T^(a)_{5,5} g^(a)_5 + T^(a)_{5,8} g^(a)_8 + T^(b)_{5,5} g^(b)_5 +
T^(b)_{5,6} g^(b)_6 + T^(a)_{5,5} g^(a)_5 + T^(a)_{5,1} g^(a)_1 + h^(a)_5`. -/
def iti2DLiteralEq34RHS {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (h : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜)
    (k : Fin nSide) : 𝕜 :=
  gInt (0, k) +
    (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) * gInt (0, l)) +
    (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntSndIdx2D nSide 0 l) * gInt (1, l)) +
    (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntFstIdx2D nSide 1 l) * gInt (4, l)) +
    (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntSndIdx2D nSide 1 l) * gInt (5, l)) +
    (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) * gInt (0, l)) +
    (∑ j : Fin (2 * nSide), T 0 (childIntFstIdx2D nSide 0 k) (childExtIdx2D nSide 0 j) *
      gExt (0, j)) +
    h 0 (childIntFstIdx2D nSide 0 k)
theorem iti2DLiteralEq34RHS_def {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (h : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜) :
    iti2DLiteralEq34RHS T h gExt gInt = fun k ↦
      gInt (0, k) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) *
          gInt (0, l)) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntSndIdx2D nSide 0 l) *
          gInt (1, l)) +
        (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntFstIdx2D nSide 1 l) *
          gInt (4, l)) +
        (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntSndIdx2D nSide 1 l) *
          gInt (5, l)) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) *
          gInt (0, l)) +
        (∑ j : Fin (2 * nSide), T 0 (childIntFstIdx2D nSide 0 k) (childExtIdx2D nSide 0 j) *
          gExt (0, j)) +
        h 0 (childIntFstIdx2D nSide 0 k) := rfl
@[simp, grind =] theorem iti2DLiteralEq34RHS_apply {𝕜 : Type*} [CommRing 𝕜] {nSide : ℕ}
    (T : Fin 4 → Matrix (PanelIdx2D nSide) (PanelIdx2D nSide) 𝕜)
    (h : Fin 4 → PanelIdx2D nSide → 𝕜)
    (gExt : MergeExtIdx2D nSide → 𝕜) (gInt : MergeItIIntIdx2D nSide → 𝕜)
    (k : Fin nSide) :
    iti2DLiteralEq34RHS T h gExt gInt k =
      gInt (0, k) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) *
          gInt (0, l)) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntSndIdx2D nSide 0 l) *
          gInt (1, l)) +
        (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntFstIdx2D nSide 1 l) *
          gInt (4, l)) +
        (∑ l : Fin nSide, T 1 (childIntFstIdx2D nSide 1 k) (childIntSndIdx2D nSide 1 l) *
          gInt (5, l)) +
        (∑ l : Fin nSide, T 0 (childIntFstIdx2D nSide 0 k) (childIntFstIdx2D nSide 0 l) *
          gInt (0, l)) +
        (∑ j : Fin (2 * nSide), T 0 (childIntFstIdx2D nSide 0 k) (childExtIdx2D nSide 0 j) *
          gExt (0, j)) +
        h 0 (childIntFstIdx2D nSide 0 k) := rfl

/-- **Refutation of the Literal Eq. (34) Expansion (`appendix_2D_ItI.tex`, line 89)**:
On the `p = 3, q = 1, η = 1` 2D Poisson leaf ItI operator `poisson2DLeafItI`, the literal
displayed expansion `iti2DLiteralEq34RHS` evaluates to `(4 - 7 * I) / 5` on
`gExt = 0, h = 0, gInt = fun ik ↦ if ik.1 = 0 then 1 else 0`, whereas Row 0 of
`C g_ext + D g_int + h_int` (`u^{(b)}_5 + g^{(a)}_5`) evaluates to `1 ≠ (4 - 7 * I) / 5`. -/
theorem iti2D_literal_eq34_expansion_ne :
    let T : Fin 4 → Matrix (PanelIdx2D 1) (PanelIdx2D 1) ℂ := fun _ ↦ poisson2DLeafItI
    let gInt : MergeItIIntIdx2D 1 → ℂ := fun ik ↦ if ik.1 = 0 then 1 else 0
    iti2DLiteralEq34RHS T 0 0 gInt 0 = (4 - 7 * Complex.I) / 5 ∧
      (iti2DMergeC T *ᵥ (0 : MergeExtIdx2D 1 → ℂ) + iti2DMergeD T *ᵥ gInt +
        iti2DMergeHInt (0 : Fin 4 → PanelIdx2D 1 → ℂ)) (0, 0) = 1 ∧
      iti2DLiteralEq34RHS T 0 0 gInt ≠
        fun k ↦ (iti2DMergeC T *ᵥ (0 : MergeExtIdx2D 1 → ℂ) + iti2DMergeD T *ᵥ gInt +
          iti2DMergeHInt (0 : Fin 4 → PanelIdx2D 1 → ℂ)) (0, k) := by
  intro T gInt
  have hT0 : T 0 (1, 0) (1, 0) = (-1 - 7 * Complex.I) / 10 := by
    simp only [T, poisson2DLeafItI_eq, Fin.isValue]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have hlit : iti2DLiteralEq34RHS T 0 0 gInt 0 = (4 - 7 * Complex.I) / 5 := by
    simp only [iti2DLiteralEq34RHS_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.zero_apply, mul_zero, add_zero, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, childIntFstIdx2D_apply, childIntSndIdx2D_apply, Fin.val_zero, gInt, hT0]
    ring
  have hrow0 :
      (iti2DMergeC T *ᵥ (0 : MergeExtIdx2D 1 → ℂ) + iti2DMergeD T *ᵥ gInt +
        iti2DMergeHInt (0 : Fin 4 → PanelIdx2D 1 → ℂ)) (0, 0) = 1 := by
    simp only [Matrix.mulVec_zero, zero_add, Pi.add_apply, iti2DMergeHInt_apply, Pi.zero_apply,
      iti2DMergeD_mulVec, Fin.isValue, Fin.val_zero, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, gInt]
  refine ⟨hlit, hrow0, ?_⟩
  intro hEq
  have h0 := congrFun hEq 0
  rw [hlit, hrow0] at h0
  exact (by norm_num [Complex.ext_iff] : ((4 - 7 * Complex.I) / 5 : ℂ) ≠ 1) h0

end Papers.arxiv_2503_17535
