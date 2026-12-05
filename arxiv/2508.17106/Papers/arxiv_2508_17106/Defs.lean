/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Liu, Juan J. Manfredi, Xiaodan Zhou,
   "Superposition Property in Disjoint Variables for the Infinity Laplace Equation",
   arXiv:2508.17106, https://arxiv.org/abs/2508.17106. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ParabolicViscosity.Semijet
public import PaperLib.Analysis.Viscosity.Semijet
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Viscosity Solutions, Ellipticity, and Semijet Equivalences

Core definitions and semijet equivalence lemmas for Qing Liu, Juan J. Manfredi, and Xiaodan Zhou,
*Superposition Property in Disjoint Variables for the Infinity Laplace Equation*
(`arXiv:2508.17106v2`, updated 2025-09-16):

1. Degenerate ellipticity (`\eqref{ellip}`): `IsEllipticOpOn` and `IsEllipticOp`, bridged to
   `TauCeti.PDE.IsDegenerateElliptic`, together with negation duality.
2. Viscosity subsolutions, supersolutions, and solutions:
   `IsViscositySubsolutionOn`, `IsViscositySupersolutionOn`, `IsViscositySolutionOn`, together
   with `ContDiffAt` touching, `TauCeti.PDE.upperSemijet`/`lowerSemijet`,
   `TauCeti.PDE.closedUpperSemijet`/`closedLowerSemijet`, negation duality, open restriction, and
   classical $C^2$ consistency.
3. Matrix-to-operator semijet bridges (`mem_ellipticSuperjet_iff_mem_upperSemijet` and
   `mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet`) linking
   `TauCeti.PDE.ellipticSuperjetClosure` to `TauCeti.PDE.closedUpperSemijet`.

## Main declarations

* `Papers.arxiv_2508_17106.IsEllipticOpOn`, `Papers.arxiv_2508_17106.IsEllipticOp`,
  `Papers.arxiv_2508_17106.isEllipticOp_iff_tauCeti`.
* `Papers.arxiv_2508_17106.IsViscositySubsolutionOn`,
  `Papers.arxiv_2508_17106.IsViscositySupersolutionOn`,
  `Papers.arxiv_2508_17106.IsViscositySolutionOn`.
* `Papers.arxiv_2508_17106.tfae_isViscositySubsolutionOn`,
  `Papers.arxiv_2508_17106.isViscositySubsolutionOn_iff_closedUpperSemijet`,
  `Papers.arxiv_2508_17106.isViscositySupersolutionOn_iff_closedLowerSemijet`.
* `Papers.arxiv_2508_17106.mem_ellipticSuperjet_iff_mem_upperSemijet`,
  `Papers.arxiv_2508_17106.mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet`.

## Source correspondence

* `2509010Revision.tex`:
  - Eq. `\eqref{ellip}` (line 157): `IsEllipticOp`, `IsEllipticOpOn`.
  - Definition 1 (`\label{def-vis}`, lines 198--210) and semijet equivalences
    (`\label{def-vis}`--`\label{TOS}`, lines 198--281; Lemma `\label{TOS}` lines 265--281):
    `IsViscositySubsolutionOn`, `IsViscositySupersolutionOn`, `IsViscositySolutionOn`,
    `isViscositySubsolutionOn_iff_closedUpperSemijet`,
    `isViscositySupersolutionOn_iff_closedLowerSemijet`,
    `mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet`.

## Formalization Notes

Editorial typo in Definition 1 (`2509010Revision.tex`, line 200: `"(resp., local minimum)"`
inside the subsolution sentence) is ignored; supersolutions are defined properly in lines
204--207.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_17106

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient RealInnerProductSpace

/-! ### Section 1: Degenerate Ellipticity and Viscosity Solutions -/

section Ellipticity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Degenerate ellipticity of an operator `L x ξ X` on a subset `S` of symmetric endomorphisms:
`L x ξ X ≤ L x ξ Y` whenever `Y ≤ X` in the Loewner order (`\eqref{ellip}`). -/
def IsEllipticOpOn (S : Set (E →L[ℝ] E)) (L : E → E → (E →L[ℝ] E) → ℝ) : Prop :=
  ∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
    (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y

/-- Definitional unfolding of `IsEllipticOpOn`. -/
theorem isEllipticOpOn_def (S : Set (E →L[ℝ] E)) (L : E → E → (E →L[ℝ] E) → ℝ) :
    IsEllipticOpOn S L =
      (∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
        (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y) := by
  rw [IsEllipticOpOn]

@[simp, grind =]
theorem isEllipticOpOn_iff {S : Set (E →L[ℝ] E)} {L : E → E → (E →L[ℝ] E) → ℝ} :
    IsEllipticOpOn S L ↔
      ∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric → X ∈ S → Y ∈ S →
        (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y := by
  rw [isEllipticOpOn_def]

/-- Global degenerate ellipticity of `L x ξ X` on all symmetric operators (`\eqref{ellip}`). -/
def IsEllipticOp (L : E → E → (E →L[ℝ] E) → ℝ) : Prop :=
  ∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
    (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y

/-- Definitional unfolding of `IsEllipticOp`. -/
theorem isEllipticOp_def (L : E → E → (E →L[ℝ] E) → ℝ) :
    IsEllipticOp L =
      (∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
        (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y) := by
  rw [IsEllipticOp]

@[simp, grind =]
theorem isEllipticOp_iff {L : E → E → (E →L[ℝ] E) → ℝ} :
    IsEllipticOp L ↔
      ∀ x ξ (X Y : E →L[ℝ] E), X.IsSymmetric → Y.IsSymmetric →
        (∀ v : E, ⟪Y v, v⟫_ℝ ≤ ⟪X v, v⟫_ℝ) → L x ξ X ≤ L x ξ Y := by
  rw [isEllipticOp_def]

/-- Equivalence between `IsEllipticOp` and `IsEllipticOpOn Set.univ`. -/
theorem isEllipticOp_iff_isEllipticOpOn_univ {L : E → E → (E →L[ℝ] E) → ℝ} :
    IsEllipticOp L ↔ IsEllipticOpOn Set.univ L := by
  simp [isEllipticOp_iff, isEllipticOpOn_iff]

/-- Equivalence between `IsEllipticOp` and `TauCeti.PDE.IsDegenerateElliptic`. -/
theorem isEllipticOp_iff_tauCeti {L : E → E → (E →L[ℝ] E) → ℝ} :
    IsEllipticOp L ↔ TauCeti.PDE.IsDegenerateElliptic (fun x _ p X ↦ L x p X) := by
  rw [isEllipticOp_iff, TauCeti.PDE.isDegenerateElliptic_iff]
  exact ⟨fun h x _ p X Y hX hY hXY ↦ h x p Y X hY hX hXY,
    fun h x p X Y hX hY hYX ↦ h x 0 p Y X hY hX hYX⟩

private lemma isSymmetric_neg_clm {X : E →L[ℝ] E} (hX : X.IsSymmetric) : (-X).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.toLinearMap_neg, LinearMap.neg_apply, inner_neg_left,
    inner_neg_right, hX v w]

/-- Negation duality preserves degenerate ellipticity. -/
theorem IsEllipticOp.neg_dual {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOp L) :
    IsEllipticOp (fun x p X ↦ -L x (-p) (-X)) := by
  rw [isEllipticOp_iff] at hL ⊢
  intro x ξ X Y hX hY hYX
  have hXY : ∀ v : E, ⟪(-X) v, v⟫_ℝ ≤ ⟪(-Y) v, v⟫_ℝ := fun v ↦ by
    simpa only [neg_apply, inner_neg_left, neg_le_neg_iff] using hYX v
  exact neg_le_neg (hL x (-ξ) (-Y) (-X) (isSymmetric_neg_clm hY) (isSymmetric_neg_clm hX) hXY)

end Ellipticity

section ViscosityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Viscosity subsolution of `L(x, ∇u, ∇²u) = 0` on `Ω` (Definition 1):
`u` is upper semicontinuous on `Ω` and whenever `φ ∈ C²(Ω)` is such that `u - φ` attains a
local maximum on `Ω` at `x₀ ∈ Ω`, we have `L x₀ (∇ φ x₀) (hessianOperator φ x₀) ≤ 0`. -/
def IsViscositySubsolutionOn (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
      L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0

/-- Definitional unfolding of `IsViscositySubsolutionOn`. -/
theorem isViscositySubsolutionOn_def (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsViscositySubsolutionOn Ω L u =
      (UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0) := by
  rw [IsViscositySubsolutionOn]

@[simp, grind =]
theorem isViscositySubsolutionOn_iff {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsViscositySubsolutionOn Ω L u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  rw [isViscositySubsolutionOn_def]

/-- Viscosity supersolution of `L(x, ∇u, ∇²u) = 0` on `Ω` (Definition 1):
`u` is lower semicontinuous on `Ω` and whenever `φ ∈ C²(Ω)` is such that `u - φ` attains a
local minimum on `Ω` at `x₀ ∈ Ω`, we have `0 ≤ L x₀ (∇ φ x₀) (hessianOperator φ x₀)`. -/
def IsViscositySupersolutionOn (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  LowerSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
      0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)

/-- Definitional unfolding of `IsViscositySupersolutionOn`. -/
theorem isViscositySupersolutionOn_def (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsViscositySupersolutionOn Ω L u =
      (LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
          0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)) := by
  rw [IsViscositySupersolutionOn]

@[simp, grind =]
theorem isViscositySupersolutionOn_iff {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsViscositySupersolutionOn Ω L u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀ →
          0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  rw [isViscositySupersolutionOn_def]

/-- Viscosity solution of `L(x, ∇u, ∇²u) = 0` on `Ω` (Definition 1):
both a viscosity subsolution and a viscosity supersolution (hence continuous on `Ω`). -/
def IsViscositySolutionOn (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  IsViscositySubsolutionOn Ω L u ∧ IsViscositySupersolutionOn Ω L u

/-- Definitional unfolding of `IsViscositySolutionOn`. -/
theorem isViscositySolutionOn_def (Ω : Set E) (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsViscositySolutionOn Ω L u =
      (IsViscositySubsolutionOn Ω L u ∧ IsViscositySupersolutionOn Ω L u) := by
  rw [IsViscositySolutionOn]

@[simp, grind =]
theorem isViscositySolutionOn_iff {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsViscositySolutionOn Ω L u ↔
      IsViscositySubsolutionOn Ω L u ∧ IsViscositySupersolutionOn Ω L u := by
  rw [isViscositySolutionOn_def]

/-- Every viscosity solution on `Ω` is continuous on `Ω`. -/
theorem IsViscositySolutionOn.continuousOn {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ}
    (hu : IsViscositySolutionOn Ω L u) : ContinuousOn u Ω :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr ⟨hu.2.1, hu.1.1⟩

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma upperSemicontinuousOn_neg_iff {Ω : Set E} {u : E → ℝ} :
    UpperSemicontinuousOn (-u) Ω ↔ LowerSemicontinuousOn u Ω := by
  simp only [UpperSemicontinuousOn, LowerSemicontinuousOn]
  constructor
  · intro h x hx y hy
    have hy' : (-u) x < -y := by simp only [Pi.neg_apply]; linarith
    exact (h x hx (-y) hy').mono fun z hz ↦ by simp only [Pi.neg_apply] at hz; linarith
  · intro h x hx y hy
    have hy' : -y < u x := by simp only [Pi.neg_apply] at hy; linarith
    exact (h x hx (-y) hy').mono fun z hz ↦ by simp only [Pi.neg_apply]; linarith

private lemma gradient_neg_eq (φ : E → ℝ) (x : E) :
    ∇ (-φ) x = -∇ φ x := by
  simp only [gradient, fderiv_neg, map_neg]

private lemma hessianOperator_neg_eq (φ : E → ℝ) (x : E) :
    TauCeti.hessianOperator (-φ) x = -TauCeti.hessianOperator φ x := by
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
    show ∇ (-φ) = -∇ φ from funext fun _ ↦ gradient_neg_eq φ _, fderiv_neg]

/-- Negation duality between viscosity supersolutions of `L` and viscosity subsolutions of
`(x, p, X) ↦ -L x (-p) (-X)`. -/
theorem isViscositySupersolutionOn_iff_neg {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ}
    {u : E → ℝ} :
    IsViscositySupersolutionOn Ω L u ↔
      IsViscositySubsolutionOn Ω (fun x p X ↦ -L x (-p) (-X)) (-u) := by
  rw [isViscositySupersolutionOn_iff, isViscositySubsolutionOn_iff, upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ hmax ↦ ?_, fun h x₀ hx₀ φ hφ hmin ↦ ?_⟩
  · have hmin : IsLocalMinOn (fun x ↦ u x - (-φ x)) Ω x₀ := by
      have heq : (fun x ↦ u x - (-φ x)) = fun x ↦ -((-u) x - φ x) := by ext x; simp; ring
      rw [heq]
      exact hmax.neg
    have h0 := h x₀ hx₀ (-φ) hφ.neg hmin
    rw [gradient_neg_eq, hessianOperator_neg_eq] at h0
    exact neg_nonpos.mpr h0
  · have hmax : IsLocalMaxOn (fun x ↦ (-u) x - (-φ x)) Ω x₀ := by
      have heq : (fun x ↦ (-u) x - (-φ x)) = fun x ↦ -(u x - φ x) := by ext x; simp; ring
      rw [heq]
      exact hmin.neg
    have h0 := h x₀ hx₀ (-φ) hφ.neg hmax
    rw [gradient_neg_eq, hessianOperator_neg_eq] at h0
    simpa only [neg_neg, neg_nonpos] using h0

end ViscosityDefs

/-! ### Section 2: Equivalences with Touching Functions and Semijets -/

section SemijetEquivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Five-way equivalence for viscosity subsolutions on an open set `Ω` when `L` is continuous on
`Ω × Set.univ × {X | X.IsSymmetric}`: (1) `C²(Ω)` local maximum (`IsViscositySubsolutionOn`),
(2) `ContDiffAt` touching from above, (3) `ContDiff ℝ ⊤` strict touching from above,
(4) `TauCeti.PDE.upperSemijet`, and (5) `TauCeti.PDE.closedUpperSemijet`. -/
theorem tfae_isViscositySubsolutionOn {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    List.TFAE
      [ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0,
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0,
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ ⊤ φ → TauCeti.PDE.StrictTouchesFromAboveOn Ω u φ x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0,
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ →
          L x₀ p X ≤ 0,
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀ →
          L x₀ p X ≤ 0 ] := by
  tfae_have 1 → 3 := fun h x₀ hx₀ φ hφ ht ↦ by
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at ht
    have hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ :=
      ht.2.2.mono fun y hy ↦ by
        rcases eq_or_ne y x₀ with rfl | hne
        · exact le_rfl
        · linarith [ht.2.1, hy hne]
    exact h x₀ hx₀ φ (hφ.of_le (by simp)).contDiffOn hmax
  tfae_have 3 → 4 := fun h x₀ hx₀ p X hq ↦ by
    have hX : X.IsSymmetric := (TauCeti.PDE.mem_upperSemijet_iff.mp hq).2.1
    have hseq : ∀ n : ℕ, L x₀ p (X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E) ≤ 0 :=
      fun n ↦ by
        obtain ⟨hcd, hst, hgrad, hhess⟩ :=
          TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
            (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
        have hres := h x₀ hx₀ _ hcd hst
        rwa [hgrad, hhess] at hres
    have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim_X : Tendsto (fun n : ℕ ↦ X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E)
        atTop (𝓝 X) := by
      simpa using tendsto_const_nhds.add (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
    have hlim_q : Tendsto
        (fun n : ℕ ↦ (x₀, p, X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E))
        atTop (𝓝[Ω ×ˢ Set.univ ×ˢ {T : E →L[ℝ] E | T.IsSymmetric}] (x₀, p, X)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun n ↦ ?_)
      · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_X)
      · refine ⟨hx₀, trivial, fun v w ↦ ?_⟩
        simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
          LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right]
        have hXv : ⟪X v, w⟫_ℝ = ⟪v, X w⟫_ℝ := hX v w
        rw [hXv]
    exact le_of_tendsto ((hL.continuousWithinAt ⟨hx₀, trivial, hX⟩).tendsto.comp hlim_q)
      (.of_forall hseq)
  tfae_have 4 → 5 := fun h x₀ hx₀ p X hq ↦ by
    rw [TauCeti.PDE.mem_closedUpperSemijet_iff] at hq
    rcases hq with ⟨_, hX, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
    have hlim_q : Tendsto (fun k : ℕ ↦ (xs k, ps k, Xs k)) atTop
        (𝓝[Ω ×ˢ Set.univ ×ˢ {T : E →L[ℝ] E | T.IsSymmetric}] (x₀, p, X)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (.of_forall fun k ↦ ?_)
      · exact hxs.prodMk_nhds (hps.prodMk_nhds hXs)
      · have hk := TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)
        exact ⟨hk.1, trivial, hk.2.1⟩
    exact le_of_tendsto ((hL.continuousWithinAt ⟨hx₀, trivial, hX⟩).tendsto.comp hlim_q)
      (.of_forall fun k ↦
        h (xs k) (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1 (ps k) (Xs k) (hmem k))
  tfae_have 5 → 2 := fun h x₀ hx₀ φ hφ ht ↦
    h x₀ hx₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀)
      (TauCeti.PDE.upperSemijet_subset_closedUpperSemijet Ω u x₀
        (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hφ ht))
  tfae_have 2 → 1 := fun h x₀ hx₀ φ hφ hmax ↦ by
    have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
    set c : ℝ := u x₀ - φ x₀
    set ψ : E → ℝ := fun y ↦ φ y + c
    have hψ_at : ContDiffAt ℝ 2 ψ x₀ := hφ_at.add contDiffAt_const
    have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
      TauCeti.PDE.touchesFromAboveOn_iff.mpr
        ⟨hx₀, by simp [ψ, c], Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ, c]; linarith⟩
    have hgrad : ∇ ψ x₀ = ∇ φ x₀ := by
      simp only [ψ, gradient, fderiv_add_const]
    have hhess : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
      rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
        show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]
    have hres := h x₀ hx₀ ψ hψ_at htouch
    rwa [hgrad, hhess] at hres
  tfae_finish

/-- Closed upper-semijet characterization of `IsViscositySubsolutionOn` on an open set `Ω` for
operators continuous on `Ω × Set.univ × {X | X.IsSymmetric}`. -/
theorem isViscositySubsolutionOn_iff_closedUpperSemijet {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySubsolutionOn Ω L u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀ →
          L x₀ p X ≤ 0 := by
  rw [isViscositySubsolutionOn_iff]
  exact and_congr_right fun _ ↦ (tfae_isViscositySubsolutionOn hΩ hL).out 1 5

/-- Upper-semijet characterization of `IsViscositySubsolutionOn` on an open set `Ω`. -/
theorem isViscositySubsolutionOn_iff_upperSemijet {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySubsolutionOn Ω L u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ →
          L x₀ p X ≤ 0 := by
  rw [isViscositySubsolutionOn_iff]
  exact and_congr_right fun _ ↦ (tfae_isViscositySubsolutionOn hΩ hL).out 1 4

/-- `TouchesFromAboveOn` characterization of `IsViscositySubsolutionOn` on an open set `Ω`. -/
theorem isViscositySubsolutionOn_iff_touchesFromAboveOn {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySubsolutionOn Ω L u ↔
      UpperSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromAboveOn Ω u φ x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  rw [isViscositySubsolutionOn_iff]
  exact and_congr_right fun _ ↦ (tfae_isViscositySubsolutionOn hΩ hL).out 1 2

omit [CompleteSpace E] in
private lemma continuousOn_neg_symm {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric})) :
    ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ -L q.1 (-q.2.1) (-q.2.2))
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) := by
  refine (hL.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).neg.prodMk
    (continuous_snd.comp continuous_snd).neg)).continuousOn fun q hq ↦ ?_).neg
  exact ⟨hq.1, trivial, isSymmetric_neg_clm hq.2.2⟩

/-- `TouchesFromBelowOn` characterization of `IsViscositySupersolutionOn` on an open set `Ω`. -/
theorem isViscositySupersolutionOn_iff_touchesFromBelowOn {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySupersolutionOn Ω L u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 2 φ x₀ → TauCeti.PDE.TouchesFromBelowOn Ω u φ x₀ →
          0 ≤ L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) := by
  rw [isViscositySupersolutionOn_iff_neg,
    isViscositySubsolutionOn_iff_touchesFromAboveOn hΩ (continuousOn_neg_symm hL),
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ φ hφ ht ↦ ?_, fun h x₀ hx₀ φ hφ ht ↦ ?_⟩
  · have h0 := h x₀ hx₀ (-φ) hφ.neg (TauCeti.PDE.touchesFromBelowOn_iff_neg.mp ht)
    rw [gradient_neg_eq, hessianOperator_neg_eq] at h0
    simpa only [neg_neg, neg_nonpos] using h0
  · have h0 := h x₀ hx₀ (-φ) hφ.neg
      (TauCeti.PDE.touchesFromBelowOn_iff_neg.mpr (by simpa only [neg_neg] using ht))
    rw [gradient_neg_eq, hessianOperator_neg_eq] at h0
    exact neg_nonpos.mpr h0

/-- Lower-semijet characterization of `IsViscositySupersolutionOn` on an open set `Ω`. -/
theorem isViscositySupersolutionOn_iff_lowerSemijet {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySupersolutionOn Ω L u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.lowerSemijet Ω u x₀ →
          0 ≤ L x₀ p X := by
  rw [isViscositySupersolutionOn_iff_neg,
    isViscositySubsolutionOn_iff_upperSemijet hΩ (continuousOn_neg_symm hL),
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ p X hmem ↦ ?_, fun h x₀ hx₀ p X hmem ↦ ?_⟩
  · simpa only [neg_neg, neg_nonpos] using
      h x₀ hx₀ (-p) (-X) (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mp hmem)
  · exact neg_nonpos.mpr <| h x₀ hx₀ (-p) (-X)
      (TauCeti.PDE.mem_lowerSemijet_iff_neg_mem_upperSemijet.mpr
        (by simpa only [neg_neg] using hmem))

/-- Closed lower-semijet characterization of `IsViscositySupersolutionOn` on an open set `Ω`. -/
theorem isViscositySupersolutionOn_iff_closedLowerSemijet {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} :
    IsViscositySupersolutionOn Ω L u ↔
      LowerSemicontinuousOn u Ω ∧
        ∀ x₀ ∈ Ω, ∀ (p : E) (X : E →L[ℝ] E), (p, X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x₀ →
          0 ≤ L x₀ p X := by
  rw [isViscositySupersolutionOn_iff_neg,
    isViscositySubsolutionOn_iff_closedUpperSemijet hΩ (continuousOn_neg_symm hL),
    upperSemicontinuousOn_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x₀ hx₀ p X hmem ↦ ?_, fun h x₀ hx₀ p X hmem ↦ ?_⟩
  · have hmem' : (-p, -X) ∈ TauCeti.PDE.closedUpperSemijet Ω (-u) x₀ :=
      TauCeti.PDE.mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet.mp hmem
    simpa only [neg_neg, neg_nonpos] using h x₀ hx₀ (-p) (-X) hmem'
  · have hmem' : (-p, -X) ∈ TauCeti.PDE.closedLowerSemijet Ω u x₀ := by
      have h' := TauCeti.PDE.mem_closedUpperSemijet_iff_neg_mem_closedLowerSemijet.mp hmem
      rwa [neg_neg] at h'
    simpa only [neg_nonpos] using h x₀ hx₀ (-p) (-X) hmem'

/-- Restriction of a viscosity subsolution to an open subset when `L` is continuous on `Ω`. -/
theorem IsViscositySubsolutionOn.mono_open {Ω U : Set E} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hsub : U ⊆ Ω) {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}))
    {u : E → ℝ} (hu : IsViscositySubsolutionOn Ω L u) :
    IsViscositySubsolutionOn U L u := by
  have hu' := (isViscositySubsolutionOn_iff_touchesFromAboveOn hΩ hL).mp hu
  have hLU : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (U ×ˢ Set.univ ×ˢ {X : E →L[ℝ] E | X.IsSymmetric}) :=
    hL.mono (Set.prod_mono hsub Set.Subset.rfl)
  refine (isViscositySubsolutionOn_iff_touchesFromAboveOn hU hLU).mpr
    ⟨hu'.1.mono hsub, fun x₀ hx₀ φ hφ ht ↦ ?_⟩
  rw [TauCeti.PDE.touchesFromAboveOn_iff, hU.nhdsWithin_eq hx₀] at ht
  exact hu'.2 x₀ (hsub hx₀) φ hφ
    (TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hsub hx₀, ht.2.1, ht.2.2.filter_mono nhdsWithin_le_nhds⟩)

/-- Classical $C^2$ consistency for viscosity subsolutions of globally degenerate-elliptic
operators on an open set `Ω`. -/
theorem isViscositySubsolutionOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOp L) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hle : ∀ x ∈ Ω, L x (∇ u x) (TauCeti.hessianOperator u x) ≤ 0) :
    IsViscositySubsolutionOn Ω L u := by
  refine isViscositySubsolutionOn_iff.mpr
    ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  have hu_at : ContDiffAt ℝ 2 u x₀ := hu.contDiffAt (hΩ.mem_nhds hx₀)
  have hφ_at : ContDiffAt ℝ 2 φ x₀ := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  set c : ℝ := u x₀ - φ x₀
  set ψ : E → ℝ := fun y ↦ φ y + c
  have hψ_at : ContDiffAt ℝ 2 ψ x₀ := hφ_at.add contDiffAt_const
  have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr
      ⟨hx₀, by simp [ψ, c], Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ, c]; linarith⟩
  obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    hu_at (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn hψ_at htouch)
  have hgrad' : ∇ ψ x₀ = ∇ φ x₀ := by simp only [ψ, gradient, fderiv_add_const]
  have hhess' : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]
  rw [hgrad'] at hgrad
  rw [hhess'] at hhess
  have hle_op := isEllipticOp_iff.mp hL x₀ (∇ φ x₀)
    (TauCeti.hessianOperator φ x₀) (TauCeti.hessianOperator u x₀)
    hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
    hu_at.isSelfAdjoint_hessianOperator.isSymmetric hhess
  exact hle_op.trans (hgrad ▸ hle x₀ hx₀)

/-- Classical $C^2$ consistency for viscosity supersolutions of globally degenerate-elliptic
operators on an open set `Ω`. -/
theorem isViscositySupersolutionOn_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω)
    {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOp L) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hge : ∀ x ∈ Ω, 0 ≤ L x (∇ u x) (TauCeti.hessianOperator u x)) :
    IsViscositySupersolutionOn Ω L u := by
  rw [isViscositySupersolutionOn_iff_neg]
  refine isViscositySubsolutionOn_of_contDiffOn hΩ hL.neg_dual hu.neg fun x hx ↦ ?_
  rw [gradient_neg_eq, hessianOperator_neg_eq]
  simpa only [neg_neg, neg_nonpos] using hge x hx

end SemijetEquivalences

/-! ### Section 3: Bridging Matrix Semijets and Hilbert-Space Semijets -/

section MatrixSemijetBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isSymm_iff_isSymmetric_toEuclideanCLM (X : Matrix ι ι ℝ) :
    X.IsSymm ↔ (Matrix.toEuclideanCLM (𝕜 := ℝ) X).IsSymmetric := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff]
  constructor <;> intro h v w
  · simpa only [← Matrix.toEuclideanCLM_apply, ContinuousLinearMap.coe_coe] using h v w
  · simpa only [ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_apply] using h v w

/-- Bridge between matrix elliptic superjets (`TauCeti.PDE.ellipticSuperjet`) and operator upper
semijets (`TauCeti.PDE.upperSemijet`) at points `x₀ ∈ Ω`. -/
theorem mem_ellipticSuperjet_iff_mem_upperSemijet {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω)
    {X : Matrix ι ι ℝ} :
    (p, X) ∈ TauCeti.PDE.ellipticSuperjet Ω u x₀ ↔
      (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.upperSemijet Ω u x₀ := by
  rw [TauCeti.PDE.mem_ellipticSuperjet_iff, TauCeti.PDE.mem_upperSemijet_iff]
  simp only [hx₀, true_and, isSymm_iff_isSymmetric_toEuclideanCLM, Filter.Eventually,
    Metric.mem_nhdsWithin_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ ?_
  have hquad : ∀ y : EuclideanSpace ℝ ι,
      ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) X y, y⟫_ℝ = y.ofLp ⬝ᵥ X.mulVec y.ofLp := fun y ↦ by
    rw [real_inner_comm]
    exact Matrix.inner_toEuclideanCLM X y y
  constructor
  · rintro ⟨δ, hδ, hle⟩
    refine ⟨δ, hδ, fun x ⟨hdx, hx⟩ ↦ ?_⟩
    have h1 := hle x hx (by simpa only [Metric.mem_ball, dist_eq_norm] using hdx)
    simp only [Set.mem_ofPred_eq]
    rwa [hquad (x - x₀)]
  · rintro ⟨δ, hδ, hle⟩
    refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
    have h1 := hle ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hdx, hx⟩
    simp only [Set.mem_ofPred_eq] at h1
    rwa [hquad (x - x₀)] at h1

/-- Bridge between matrix elliptic superjet closures (`TauCeti.PDE.ellipticSuperjetClosure`) and
operator closed upper semijets (`TauCeti.PDE.closedUpperSemijet`) at points `x₀ ∈ Ω`. -/
theorem mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet
    {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ Ω) {X : Matrix ι ι ℝ} :
    (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure Ω u x₀ ↔
      (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀ := by
  rw [TauCeti.PDE.mem_ellipticSuperjetClosure_iff, TauCeti.PDE.mem_closedUpperSemijet_iff]
  simp only [hx₀, true_and, isSymm_iff_isSymmetric_toEuclideanCLM]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨xs, pSeq, XSeq, hxs_mem, hjet, hxs, hu, hp, hX⟩
    refine ⟨xs, pSeq, fun k ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (XSeq k),
      fun k ↦ (mem_ellipticSuperjet_iff_mem_upperSemijet (hxs_mem k)).mp (hjet k),
      hxs, hu, hp, (Matrix.continuous_toEuclideanCLM.tendsto X).comp hX⟩
  · rintro ⟨xs, pSeq, Xs, hjet, hxs, hu, hp, hX⟩
    refine ⟨xs, pSeq, fun k ↦ (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (Xs k),
      fun k ↦ (TauCeti.PDE.mem_upperSemijet_iff.mp (hjet k)).1, fun k ↦ ?_, hxs, hu, hp, ?_⟩
    · have hmemk := (TauCeti.PDE.mem_upperSemijet_iff.mp (hjet k)).1
      rw [mem_ellipticSuperjet_iff_mem_upperSemijet hmemk]
      simpa only [StarAlgEquiv.apply_symm_apply] using hjet k
    · simpa only [Function.comp_def, StarAlgEquiv.symm_apply_apply] using
        (Matrix.continuous_toEuclideanCLM_symm.tendsto _).comp hX

/-- Forward bridge from `TauCeti.PDE.ellipticSuperjetClosure` to
`TauCeti.PDE.closedUpperSemijet` at `x₀ ∈ Ω`. -/
theorem mem_closedUpperSemijet_of_mem_ellipticSuperjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ Ω) {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ TauCeti.PDE.ellipticSuperjetClosure Ω u x₀) :
    (p, Matrix.toEuclideanCLM (𝕜 := ℝ) X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀ :=
  (mem_ellipticSuperjetClosure_iff_mem_closedUpperSemijet hx₀).mp h

end MatrixSemijetBridge

/-! ### Section 4: Domain-Restricted Viscosity Subsolutions -/

section DomainViscosity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Domain-restricted viscosity subsolution of `L(x, ∇u, ∇²u) = 0` on `Ω`, testing only
`C²(Ω)` functions whose Hessian at `x₀` lies in `S`. -/
def IsDomainViscositySubsolutionOn (S : Set (E →L[ℝ] E)) (Ω : Set E)
    (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) : Prop :=
  UpperSemicontinuousOn u Ω ∧
    ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω → TauCeti.hessianOperator φ x₀ ∈ S →
      IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
        L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0

/-- Definitional unfolding of `IsDomainViscositySubsolutionOn`. -/
theorem isDomainViscositySubsolutionOn_def (S : Set (E →L[ℝ] E)) (Ω : Set E)
    (L : E → E → (E →L[ℝ] E) → ℝ) (u : E → ℝ) :
    IsDomainViscositySubsolutionOn S Ω L u =
      (UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
        TauCeti.hessianOperator φ x₀ ∈ S → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0) := by
  rw [IsDomainViscositySubsolutionOn]

@[simp, grind =]
theorem isDomainViscositySubsolutionOn_iff {S : Set (E →L[ℝ] E)} {Ω : Set E}
    {L : E → E → (E →L[ℝ] E) → ℝ} {u : E → ℝ} :
    IsDomainViscositySubsolutionOn S Ω L u ↔
      UpperSemicontinuousOn u Ω ∧ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, ContDiffOn ℝ 2 φ Ω →
        TauCeti.hessianOperator φ x₀ ∈ S → IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀ →
          L x₀ (∇ φ x₀) (TauCeti.hessianOperator φ x₀) ≤ 0 := by
  rw [isDomainViscositySubsolutionOn_def]

/-- Equivalence between `IsDomainViscositySubsolutionOn Set.univ` and `IsViscositySubsolutionOn`. -/
theorem isDomainViscositySubsolutionOn_univ_iff {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ}
    {u : E → ℝ} :
    IsDomainViscositySubsolutionOn Set.univ Ω L u ↔ IsViscositySubsolutionOn Ω L u := by
  simp [isDomainViscositySubsolutionOn_iff, isViscositySubsolutionOn_iff]

/-- Classical $C^2$ consistency for domain-restricted viscosity subsolutions on an open set `Ω`. -/
theorem isDomainViscositySubsolutionOn_of_contDiffOn {S : Set (E →L[ℝ] E)} {Ω : Set E}
    (hΩ : IsOpen Ω) {L : E → E → (E →L[ℝ] E) → ℝ} (hL : IsEllipticOpOn S L) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hu_S : ∀ x ∈ Ω, TauCeti.hessianOperator u x ∈ S)
    (hle : ∀ x ∈ Ω, L x (∇ u x) (TauCeti.hessianOperator u x) ≤ 0) :
    IsDomainViscositySubsolutionOn S Ω L u := by
  refine isDomainViscositySubsolutionOn_iff.mpr
    ⟨hu.continuousOn.upperSemicontinuousOn, fun x₀ hx₀ φ hφ hφ_S hmax ↦ ?_⟩
  have hu_at := hu.contDiffAt (hΩ.mem_nhds hx₀)
  have hφ_at := hφ.contDiffAt (hΩ.mem_nhds hx₀)
  set ψ : E → ℝ := fun y ↦ φ y + (u x₀ - φ x₀)
  have htouch : TauCeti.PDE.TouchesFromAboveOn Ω u ψ x₀ :=
    TauCeti.PDE.touchesFromAboveOn_iff.mpr ⟨hx₀, by simp [ψ],
      Filter.Eventually.mono hmax fun y hy ↦ by dsimp only [ψ]; linarith⟩
  obtain ⟨hgrad, hhess⟩ := TauCeti.PDE.eq_gradient_and_le_hessianOperator_of_mem_upperSemijet hΩ
    hu_at (TauCeti.PDE.mem_upperSemijet_of_touchesFromAboveOn (hφ_at.add contDiffAt_const) htouch)
  have hgrad' : ∇ ψ x₀ = ∇ φ x₀ := by simp only [ψ, gradient, fderiv_add_const]
  have hhess' : TauCeti.hessianOperator ψ x₀ = TauCeti.hessianOperator φ x₀ := by
    rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient,
      show ∇ ψ = ∇ φ from funext fun _ ↦ by simp only [ψ, gradient, fderiv_add_const]]
  rw [hgrad'] at hgrad; rw [hhess'] at hhess
  exact (isEllipticOpOn_iff.mp hL x₀ (∇ φ x₀) _ _ hφ_at.isSelfAdjoint_hessianOperator.isSymmetric
    hu_at.isSelfAdjoint_hessianOperator.isSymmetric hφ_S (hu_S x₀ hx₀) hhess).trans
    (hgrad ▸ hle x₀ hx₀)

/-- Upper-semijet bound for domain-restricted viscosity subsolutions on `Ω`. -/
theorem mem_upperSemijet_le_of_isDomainViscositySubsolutionOn {S : Set (E →L[ℝ] E)}
    (hS_up : ∀ X Y : E →L[ℝ] E, X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ ({X : E →L[ℝ] E | X.IsSymmetric} ∩ S)))
    {u : E → ℝ} (hu : IsDomainViscositySubsolutionOn S Ω L u) {x₀ p : E} (hx₀ : x₀ ∈ Ω)
    {X : E →L[ℝ] E} (hq : (p, X) ∈ TauCeti.PDE.upperSemijet Ω u x₀) (hX_S : X ∈ S) :
    L x₀ p X ≤ 0 := by
  have hX : X.IsSymmetric := (TauCeti.PDE.mem_upperSemijet_iff.mp hq).2.1
  set Xn : ℕ → E →L[ℝ] E := fun n ↦ X + ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
  have hXn_symm : ∀ n : ℕ, (Xn n).IsSymmetric := fun n v w ↦ by
    simp only [Xn, ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.id_apply, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    exact congrArg (· + ((n : ℝ) + 1)⁻¹ * ⟪v, w⟫_ℝ) (hX v w : ⟪X v, w⟫_ℝ = ⟪v, X w⟫_ℝ)
  have hXn_S : ∀ n : ℕ, Xn n ∈ S := fun n ↦ hS_up X (Xn n) hX (hXn_symm n) hX_S fun v ↦ by
    simp only [Xn, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
      real_inner_smul_left]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) real_inner_self_nonneg)
  have hseq : ∀ n : ℕ, L x₀ p (Xn n) ≤ 0 := fun n ↦ by
    obtain ⟨hcd, hst, hgrad, hhess⟩ :=
      TauCeti.PDE.strictTouchesFromAboveOn_quadratic_of_mem_upperSemijet hq
        (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)
    rw [TauCeti.PDE.strictTouchesFromAboveOn_iff] at hst
    have hres := hu.2 x₀ hx₀ _ (hcd.of_le (by simp)).contDiffOn (by rw [hhess]; exact hXn_S n)
      (hst.2.2.mono fun y hy ↦ (eq_or_ne y x₀).elim (fun h ↦ h ▸ le_rfl)
        fun hne ↦ by linarith [hst.2.1, hy hne])
    rwa [hgrad, hhess] at hres
  have hlim_δ : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_X : Tendsto Xn atTop (𝓝 X) := by
    simpa [Xn] using tendsto_const_nhds.add (hlim_δ.smul_const (ContinuousLinearMap.id ℝ E))
  exact le_of_tendsto ((hL.continuousWithinAt ⟨hx₀, trivial, hX, hX_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_X))
      (.of_forall fun n ↦ ⟨hx₀, trivial, hXn_symm n, hXn_S n⟩))) (.of_forall hseq)

/-- Closed upper-semijet bound for domain-restricted viscosity subsolutions on `Ω`. -/
theorem mem_closedUpperSemijet_le_of_isDomainViscositySubsolutionOn {S : Set (E →L[ℝ] E)}
    (hS_open : IsOpen S)
    (hS_up : ∀ X Y : E →L[ℝ] E, X.IsSymmetric → Y.IsSymmetric → X ∈ S →
      (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) → Y ∈ S)
    {Ω : Set E} {L : E → E → (E →L[ℝ] E) → ℝ}
    (hL : ContinuousOn (fun q : E × E × (E →L[ℝ] E) ↦ L q.1 q.2.1 q.2.2)
      (Ω ×ˢ Set.univ ×ˢ ({X : E →L[ℝ] E | X.IsSymmetric} ∩ S)))
    {u : E → ℝ} (hu : IsDomainViscositySubsolutionOn S Ω L u) {x₀ p : E} (hx₀ : x₀ ∈ Ω)
    {X : E →L[ℝ] E} (hq : (p, X) ∈ TauCeti.PDE.closedUpperSemijet Ω u x₀) (hX_S : X ∈ S) :
    L x₀ p X ≤ 0 := by
  rcases TauCeti.PDE.mem_closedUpperSemijet_iff.mp hq with
    ⟨_, hX, xs, ps, Xs, hmem, hxs, _, hps, hXs⟩
  have hev_S : ∀ᶠ k in atTop, Xs k ∈ S := hXs.eventually (hS_open.mem_nhds hX_S)
  exact le_of_tendsto ((hL.continuousWithinAt ⟨hx₀, trivial, hX, hX_S⟩).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hxs.prodMk_nhds (hps.prodMk_nhds hXs)) (hev_S.mono fun k hkS ↦
        let hk := TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)
        ⟨hk.1, trivial, hk.2.1, hkS⟩)))
    (hev_S.mono fun k hkS ↦ mem_upperSemijet_le_of_isDomainViscositySubsolutionOn hS_up hL hu
      (TauCeti.PDE.mem_upperSemijet_iff.mp (hmem k)).1 (hmem k) hkS)

end DomainViscosity

end Papers.arxiv_2508_17106

end
