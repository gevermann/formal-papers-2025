module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar, "Jordan Decomposition for
   WBV-functions in Ordered Normed Spaces", arXiv:2504.07588, https://arxiv.org/abs/2504.07588.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Tactic.TFAE

/-!
# Ordered Vector Spaces, Vector Lattices, and Absolutely Ordered Spaces

This module formalizes Section 2 (Preliminaries) of Amit Kumar,
*Jordan Decomposition for WBV-functions in Ordered Normed Spaces* (`arXiv:2504.07588`).

## Main declarations
- `ConeLe`, `IsProperCone`, `IsGeneratingCone`, `ConeOrderInterval`, `IsConeOrderUnit`,
  `IsArchimedeanCone`, `IsOrderUnitSpace`, `IsOrderedNormedSpace`, `IsAMSpace`: basic notions
  for cones in real vector spaces and ordered normed spaces.
- `AbsolutelyOrderedSpace`: Karn's non-commutative vector lattice model
  $(\mathbb{X}, \mathbb{X}^+, |\cdot|)$ and its canonical instance on any real vector lattice
  (`AbsolutelyOrderedSpace.ofVectorLattice`).
- `AbsolutelyOrderedSpace.isProperCone`: positivity cone of an absolutely ordered space is proper.
- `AbsolutelyOrderedSpace.tfae_isLUB_aosSup`: four-way equivalence characterizing when an
  absolutely ordered space is a vector lattice.
- `AbsolutelyOrderedSpace.Orthogonal`, `aosPosPart`, `aosNegPart`, `InfOrthogonal`,
  `AbsInfOrthogonal`, and uniqueness of the orthogonal decomposition.
- `sup_eq_half_add_add_abs_sub`, `inf_eq_half_add_sub_abs_sub`, `abs_sub_eq_sup_sub_inf`,
  `abs_abs_sub_abs_le_abs_add`, `abs_posPart_sub_posPart_le_abs`, `abs_negPart_sub_negPart_le_abs`,
  `abs_add_sup_abs_sub_eq_abs_add_abs`, `abs_add_inf_abs_sub_eq_abs_abs_sub_abs`: vector lattice
  identities and Birkhoff inequalities.
- `AbsoluteOrderUnitSpace` and `AbsoluteOrderUnitSpace.IsOrderProjection`.

## Source correspondence
- `main.tex`, Section 2 (`\label{30}`, Definitions 2.1, 2.4, 2.6, Remark 2.2, Theorems 2.3, 2.5).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2504_07588

section ConeOrder

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The order relation `x ≤ y` induced by a pointed cone `C` via `y - x ∈ C`. -/
def ConeLe (C : PointedCone ℝ X) (x y : X) : Prop :=
  y - x ∈ C

@[simp]
theorem coneLe_iff {C : PointedCone ℝ X} {x y : X} : ConeLe C x y ↔ y - x ∈ C :=
  Iff.rfl

theorem coneLe_zero_iff {C : PointedCone ℝ X} {x : X} : ConeLe C 0 x ↔ x ∈ C := by
  simp [ConeLe]

theorem coneLe_refl (C : PointedCone ℝ X) (x : X) : ConeLe C x x := by
  rw [coneLe_iff, sub_self]
  exact C.zero_mem

theorem coneLe_trans {C : PointedCone ℝ X} {x y z : X}
    (hxy : ConeLe C x y) (hyz : ConeLe C y z) : ConeLe C x z := by
  have h : (z - y) + (y - x) ∈ C := C.add_mem hyz hxy
  simpa [ConeLe, sub_add_sub_cancel] using h

theorem coneLe_add_left {C : PointedCone ℝ X} {x y : X} (hxy : ConeLe C x y) (z : X) :
    ConeLe C (x + z) (y + z) := by
  simpa [ConeLe, add_sub_add_right_eq_sub] using hxy

theorem coneLe_add {C : PointedCone ℝ X} {x₁ y₁ x₂ y₂ : X}
    (h₁ : ConeLe C x₁ y₁) (h₂ : ConeLe C x₂ y₂) : ConeLe C (x₁ + x₂) (y₁ + y₂) := by
  have h : (y₁ - x₁) + (y₂ - x₂) ∈ C := C.add_mem h₁ h₂
  have heq : (y₁ + y₂) - (x₁ + x₂) = (y₁ - x₁) + (y₂ - x₂) := by abel
  rw [← heq] at h
  exact h

theorem coneLe_smul_of_nonneg {C : PointedCone ℝ X} {x y : X}
    (hxy : ConeLe C x y) {α : ℝ} (hα : 0 ≤ α) : ConeLe C (α • x) (α • y) := by
  have h : α • (y - x) ∈ C := C.smul_mem hα hxy
  rw [smul_sub] at h
  exact h

/-- A cone `C` is proper if `C ∩ (-C) = {0}`, equivalently `(C : ConvexCone ℝ X).Salient`. -/
def IsProperCone (C : PointedCone ℝ X) : Prop :=
  (C : ConvexCone ℝ X).Salient

theorem isProperCone_iff {C : PointedCone ℝ X} :
    IsProperCone C ↔ ∀ x : X, x ∈ C → -x ∈ C → x = 0 := by
  rw [IsProperCone, PointedCone.salient_iff_inter_neg_eq_singleton, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h x hx hnx ↦ h.2 x ⟨hx, by simpa using hnx⟩, fun h ↦ ⟨⟨C.zero_mem, by simp⟩, ?_⟩⟩
  rintro x ⟨hx, hnx⟩
  exact h x hx (by simpa using hnx)

theorem IsProperCone.antisymm {C : PointedCone ℝ X} (hC : IsProperCone C) {x y : X}
    (hxy : ConeLe C x y) (hyx : ConeLe C y x) : x = y := by
  have h0 : y - x = 0 := (isProperCone_iff.mp hC) (y - x) hxy (by simpa using hyx)
  exact (sub_eq_zero.mp h0).symm

/-- A cone `C` is generating if every element of `X` is a difference of two elements of `C`. -/
def IsGeneratingCone (C : PointedCone ℝ X) : Prop :=
  ∀ x : X, ∃ p ∈ C, ∃ q ∈ C, x = p - q

/-- The order interval `[x, y]` determined by a cone `C`. -/
def ConeOrderInterval (C : PointedCone ℝ X) (x y : X) : Set X :=
  {z : X | ConeLe C x z ∧ ConeLe C z y}

/-- `e ∈ C` is an order unit for `(X, C)` if for every `x : X` there exists `ε > 0` with
`ε • e ± x ∈ C`. -/
def IsConeOrderUnit (C : PointedCone ℝ X) (e : X) : Prop :=
  e ∈ C ∧ ∀ x : X, ∃ ε : ℝ, 0 < ε ∧ ε • e + x ∈ C ∧ ε • e - x ∈ C

/-- A cone `C` is Archimedean if `ε • y + x ∈ C` for all `ε > 0` and some `y ∈ C` implies
`x ∈ C`. -/
def IsArchimedeanCone (C : PointedCone ℝ X) : Prop :=
  ∀ x : X, ∀ y ∈ C, (∀ ε : ℝ, 0 < ε → ε • y + x ∈ C) → x ∈ C

/-- The order-unit norm candidate determined by an order unit `e` in `(X, C)`. -/
noncomputable def orderUnitNormVal (C : PointedCone ℝ X) (e x : X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ε • e + x ∈ C ∧ ε • e - x ∈ C}

/-- `(X, C, e)` is an order unit space if `C` is proper and Archimedean, `e` is an order unit,
and the given norm coincides with the order-unit norm determined by `e`. -/
def IsOrderUnitSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : PointedCone ℝ Y) (e : Y) : Prop :=
  IsProperCone C ∧ IsArchimedeanCone C ∧ IsConeOrderUnit C e ∧
    ∀ x : Y, ‖x‖ = orderUnitNormVal C e x

/-- An ordered normed space `(X, C, ‖·‖)` is a normed space equipped with a proper cone `C`. -/
def IsOrderedNormedSpace {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : PointedCone ℝ Y) : Prop :=
  IsProperCone C

theorem isOrderedNormedSpace_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (C : PointedCone ℝ Y) : IsOrderedNormedSpace C ↔ IsProperCone C :=
  Iff.rfl

/-- A Banach vector lattice `X` is an AM-space if `‖x ⊔ y‖ = max ‖x‖ ‖y‖` whenever
`0 ≤ x`, `0 ≤ y`, and `x ⊓ y = 0`. -/
def IsAMSpace (Y : Type*) [NormedAddCommGroup Y] [Lattice Y] : Prop :=
  CompleteSpace Y ∧ ∀ x y : Y, 0 ≤ x → 0 ≤ y → x ⊓ y = 0 → ‖x ⊔ y‖ = max ‖x‖ ‖y‖

end ConeOrder

section AbsolutelyOrdered

/-- Karn's absolutely ordered space $(\mathbb{X}, \mathbb{X}^+, |\cdot|)$
(`arXiv:2504.07588`, Definition 2.1 / `\label{30}`). -/
structure AbsolutelyOrderedSpace (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- The positive cone $\mathbb{X}^+$. -/
  cone : PointedCone ℝ X
  /-- The abstract absolute value map $|\cdot| : \mathbb{X} \to \mathbb{X}$. -/
  abs : X → X
  /-- Values of $|\cdot|$ lie in $\mathbb{X}^+$. -/
  abs_mem_cone : ∀ x : X, abs x ∈ cone
  /-- Condition (a): $|x| = x$ for $x \in \mathbb{X}^+$. -/
  abs_of_mem_cone : ∀ x : X, x ∈ cone → abs x = x
  /-- Condition (b+): $|x| + x \in \mathbb{X}^+$. -/
  abs_add_mem_cone : ∀ x : X, abs x + x ∈ cone
  /-- Condition (b-): $|x| - x \in \mathbb{X}^+$. -/
  abs_sub_mem_cone : ∀ x : X, abs x - x ∈ cone
  /-- Condition (c): $|\alpha \cdot x| = |\alpha| \cdot |x|$. -/
  abs_smul : ∀ (α : ℝ) (x : X), abs (α • x) = |α| • abs x
  /-- Condition (d): if $|x - y| = x + y$ and $0 \le z \le y$, then $|x - z| = x + z$. -/
  orth_mono : ∀ x y z : X,
    abs (x - y) = x + y → z ∈ cone → ConeLe cone z y → abs (x - z) = x + z
  /-- Condition (e): if $|x - y| = x + y$ and $|x - z| = x + z$, then
  $|x - |y \pm z|| = x + |y \pm z|$. -/
  orth_add_sub : ∀ x y z : X,
    abs (x - y) = x + y → abs (x - z) = x + z →
      abs (x - abs (y + z)) = x + abs (y + z) ∧ abs (x - abs (y - z)) = x + abs (y - z)

namespace AbsolutelyOrderedSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X] (A : AbsolutelyOrderedSpace X)

@[simp]
theorem abs_zero : A.abs 0 = 0 :=
  A.abs_of_mem_cone 0 A.cone.zero_mem

@[simp]
theorem abs_neg (x : X) : A.abs (-x) = A.abs x := by
  have h := A.abs_smul (-1 : ℝ) x
  simpa using h

@[simp]
theorem abs_abs (x : X) : A.abs (A.abs x) = A.abs x :=
  A.abs_of_mem_cone (A.abs x) (A.abs_mem_cone x)

/-- Remark 2.2: if `±x ∈ X⁺`, then `x = 0`. -/
theorem eq_zero_of_mem_of_neg_mem {x : X} (hx : x ∈ A.cone) (hnx : -x ∈ A.cone) : x = 0 := by
  have h1 : x = -x := by
    calc
      x = A.abs x := (A.abs_of_mem_cone x hx).symm
      _ = A.abs (-x) := (A.abs_neg x).symm
      _ = -x := A.abs_of_mem_cone (-x) hnx
  have h2 : (2 : ℝ) • x = 0 := by
    rw [two_smul]
    calc
      x + x = x + (-x) := by nth_rw 2 [h1]
      _ = 0 := add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Remark 2.2: the cone of an absolutely ordered space is proper. -/
theorem isProperCone : IsProperCone A.cone :=
  isProperCone_iff.mpr fun _ hx hnx ↦ A.eq_zero_of_mem_of_neg_mem hx hnx

theorem mem_cone_of_abs_eq_self {x : X} (hx : A.abs x = x) : x ∈ A.cone :=
  hx ▸ A.abs_mem_cone x

theorem abs_eq_self_iff {x : X} : A.abs x = x ↔ x ∈ A.cone :=
  ⟨A.mem_cone_of_abs_eq_self, A.abs_of_mem_cone x⟩

/-- Definition 2.4(a): orthogonality `x ⊥ y` in an absolutely ordered space, defined via
`| |x| - |y| | = |x| + |y|`. -/
def Orthogonal (x y : X) : Prop :=
  A.abs (A.abs x - A.abs y) = A.abs x + A.abs y

theorem orthogonal_iff {x y : X} :
    A.Orthogonal x y ↔ A.abs (A.abs x - A.abs y) = A.abs x + A.abs y :=
  Iff.rfl

theorem orthogonal_iff_of_mem_cone {x y : X} (hx : x ∈ A.cone) (hy : y ∈ A.cone) :
    A.Orthogonal x y ↔ A.abs (x - y) = x + y := by
  simp [Orthogonal, A.abs_of_mem_cone x hx, A.abs_of_mem_cone y hy]

theorem orthogonal_refl_zero (x : X) : A.Orthogonal 0 x := by
  simp [Orthogonal]

theorem orthogonal_zero_right (x : X) : A.Orthogonal x 0 := by
  simp [Orthogonal]

theorem orthogonal_symm {x y : X} (h : A.Orthogonal x y) : A.Orthogonal y x := by
  unfold Orthogonal at h ⊢
  rw [← A.abs_neg (A.abs y - A.abs x), neg_sub, h, add_comm]

theorem orthogonal_neg_left {x y : X} (h : A.Orthogonal x y) : A.Orthogonal (-x) y := by
  simpa [Orthogonal] using h

theorem orthogonal_neg_right {x y : X} (h : A.Orthogonal x y) : A.Orthogonal x (-y) := by
  simpa [Orthogonal] using h

/-- Positive part $x^+ := \frac{1}{2}(|x| + x)$ in an absolutely ordered space. -/
noncomputable def aosPosPart (x : X) : X :=
  (1 / 2 : ℝ) • (A.abs x + x)

/-- Negative part $x^- := \frac{1}{2}(|x| - x)$ in an absolutely ordered space. -/
noncomputable def aosNegPart (x : X) : X :=
  (1 / 2 : ℝ) • (A.abs x - x)

theorem aosPosPart_mem_cone (x : X) : A.aosPosPart x ∈ A.cone :=
  A.cone.smul_mem (by norm_num) (A.abs_add_mem_cone x)

theorem aosNegPart_mem_cone (x : X) : A.aosNegPart x ∈ A.cone :=
  A.cone.smul_mem (by norm_num) (A.abs_sub_mem_cone x)

theorem aosPosPart_sub_aosNegPart (x : X) : A.aosPosPart x - A.aosNegPart x = x := by
  simp only [aosPosPart, aosNegPart, ← smul_sub]
  have h : (A.abs x + x) - (A.abs x - x) = (2 : ℝ) • x := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem aosPosPart_add_aosNegPart (x : X) : A.aosPosPart x + A.aosNegPart x = A.abs x := by
  simp only [aosPosPart, aosNegPart, ← smul_add]
  have h : (A.abs x + x) + (A.abs x - x) = (2 : ℝ) • A.abs x := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

theorem orthogonal_aosPosPart_aosNegPart (x : X) :
    A.Orthogonal (A.aosPosPart x) (A.aosNegPart x) := by
  rw [A.orthogonal_iff_of_mem_cone (A.aosPosPart_mem_cone x) (A.aosNegPart_mem_cone x),
    A.aosPosPart_sub_aosNegPart x, A.aosPosPart_add_aosNegPart x]

/-- Uniqueness of the orthogonal decomposition $x = x_1 - x_2$ with $x_1, x_2 \in \mathbb{X}^+$
and $x_1 \perp x_2$ (Definition 2.4(a)). -/
theorem eq_aosPosPart_and_eq_aosNegPart_of_orthogonal {x x₁ x₂ : X}
    (hx₁ : x₁ ∈ A.cone) (hx₂ : x₂ ∈ A.cone)
    (hsub : x = x₁ - x₂) (horth : A.Orthogonal x₁ x₂) :
    x₁ = A.aosPosPart x ∧ x₂ = A.aosNegPart x := by
  have habs : A.abs x = x₁ + x₂ := by
    rw [hsub, ← (A.orthogonal_iff_of_mem_cone hx₁ hx₂).mp horth]
  constructor
  · simp only [aosPosPart]
    rw [habs, hsub]
    have h : (x₁ + x₂) + (x₁ - x₂) = (2 : ℝ) • x₁ := by
      rw [two_smul]
      abel
    rw [h, smul_smul]
    norm_num
  · simp only [aosNegPart]
    rw [habs, hsub]
    have h : (x₁ + x₂) - (x₁ - x₂) = (2 : ℝ) • x₂ := by
      rw [two_smul]
      abel
    rw [h, smul_smul]
    norm_num

/-- The join candidate $x \vee y := \frac{1}{2}(x + y + |x - y|)$ in Theorem 2.3. -/
noncomputable def aosSup (x y : X) : X :=
  (1 / 2 : ℝ) • (x + y + A.abs (x - y))

/-- Least upper bound of a pair `{x, y}` with respect to the cone order `ConeLe A.cone`. -/
def IsConePairSup (x y s : X) : Prop :=
  ConeLe A.cone x s ∧ ConeLe A.cone y s ∧
    ∀ z : X, ConeLe A.cone x z → ConeLe A.cone y z → ConeLe A.cone s z

private theorem coneLe_aosSup_left (x y : X) : ConeLe A.cone x (A.aosSup x y) := by
  have h : A.aosSup x y - x = (1 / 2 : ℝ) • (A.abs (x - y) - (x - y)) := by
    simp only [aosSup]
    have h1 : x = (1 / 2 : ℝ) • ((2 : ℝ) • x) := by
      rw [smul_smul]
      norm_num
    conv_lhs => rhs; rw [h1]
    rw [← smul_sub, two_smul]
    congr 1
    abel
  rw [ConeLe, h]
  exact A.cone.smul_mem (by norm_num) (A.abs_sub_mem_cone (x - y))

private theorem coneLe_aosSup_right (x y : X) : ConeLe A.cone y (A.aosSup x y) := by
  have h : A.aosSup x y - y = (1 / 2 : ℝ) • (A.abs (x - y) + (x - y)) := by
    simp only [aosSup]
    have h1 : y = (1 / 2 : ℝ) • ((2 : ℝ) • y) := by
      rw [smul_smul]
      norm_num
    conv_lhs => rhs; rw [h1]
    rw [← smul_sub, two_smul]
    congr 1
    abel
  rw [ConeLe, h]
  exact A.cone.smul_mem (by norm_num) (A.abs_add_mem_cone (x - y))

private theorem aosSup_self_neg (x : X) : A.aosSup x (-x) = A.abs x := by
  simp only [aosSup]
  have h1 : x + -x = 0 := add_neg_cancel x
  have h2 : x - -x = (2 : ℝ) • x := by
    rw [two_smul]
    abel
  rw [h1, zero_add, h2, A.abs_smul]
  norm_num
  rw [smul_smul]
  norm_num

private theorem aosSup_eq_right_of_coneLe {x y : X} (h : ConeLe A.cone x y) :
    A.aosSup x y = y := by
  simp only [aosSup]
  have habs : A.abs (x - y) = y - x := by
    rw [← A.abs_neg (x - y), neg_sub]
    exact A.abs_of_mem_cone (y - x) h
  rw [habs]
  have hy : x + y + (y - x) = (2 : ℝ) • y := by
    rw [two_smul]
    abel
  rw [hy, smul_smul]
  norm_num

/-- Theorem 2.3: characterization of vector lattices among absolutely ordered
spaces via `aosSup`, associativity, order-convexity of `|·|`, and the triangle inequality. -/
theorem tfae_isLUB_aosSup :
    List.TFAE
      [ ∀ x y : X, A.IsConePairSup x y (A.aosSup x y),
        ∀ x y z : X, A.aosSup (A.aosSup x y) z = A.aosSup x (A.aosSup y z),
        ∀ x z : X, ConeLe A.cone x z → ConeLe A.cone (-x) z → ConeLe A.cone (A.abs x) z,
        ∀ x y : X, ConeLe A.cone (A.abs (x + y)) (A.abs x + A.abs y) ] := by
  tfae_have 1 → 2 := by
    intro hsup x y z
    have h1 := hsup x y
    have h2 := hsup (A.aosSup x y) z
    have h3 := hsup y z
    have h4 := hsup x (A.aosSup y z)
    have hLR : ConeLe A.cone (A.aosSup (A.aosSup x y) z) (A.aosSup x (A.aosSup y z)) :=
      h2.2.2 _
        (h1.2.2 _ h4.1 (coneLe_trans h3.1 h4.2.1))
        (coneLe_trans h3.2.1 h4.2.1)
    have hRL : ConeLe A.cone (A.aosSup x (A.aosSup y z)) (A.aosSup (A.aosSup x y) z) :=
      h4.2.2 _
        (coneLe_trans h1.1 h2.1)
        (h3.2.2 _ (coneLe_trans h1.2.1 h2.1) h2.2.1)
    exact A.isProperCone.antisymm hLR hRL
  tfae_have 2 → 3 := by
    intro hassoc x z hxz hnxz
    have h1 : A.aosSup x (-x) = A.abs x := A.aosSup_self_neg x
    have h2 : A.aosSup (-x) z = z := A.aosSup_eq_right_of_coneLe hnxz
    have h3 : A.aosSup x z = z := A.aosSup_eq_right_of_coneLe hxz
    have heq : A.aosSup (A.abs x) z = z := by
      calc
        A.aosSup (A.abs x) z = A.aosSup (A.aosSup x (-x)) z := by rw [h1]
        _ = A.aosSup x (A.aosSup (-x) z) := hassoc x (-x) z
        _ = A.aosSup x z := by rw [h2]
        _ = z := h3
    simp only [aosSup] at heq
    have h2z : (2 : ℝ) • ((1 / 2 : ℝ) • (A.abs x + z + A.abs (A.abs x - z))) = (2 : ℝ) • z :=
      congrArg ((2 : ℝ) • ·) heq
    rw [smul_smul] at h2z
    norm_num at h2z
    have hdiff : z - A.abs x = A.abs (A.abs x - z) := by
      have hsub : (A.abs x + z + A.abs (A.abs x - z)) - (A.abs x + z) =
          (2 : ℝ) • z - (A.abs x + z) := by rw [h2z]
      have hL : (A.abs x + z + A.abs (A.abs x - z)) - (A.abs x + z) = A.abs (A.abs x - z) := by
        abel
      have hR : (2 : ℝ) • z - (A.abs x + z) = z - A.abs x := by
        rw [two_smul]
        abel
      rw [hL, hR] at hsub
      exact hsub.symm
    rw [ConeLe, hdiff]
    exact A.abs_mem_cone (A.abs x - z)
  tfae_have 3 → 4 := by
    intro hconv x y
    have hx1 : ConeLe A.cone x (A.abs x) := A.abs_sub_mem_cone x
    have hx2 : ConeLe A.cone (-x) (A.abs x) := by
      simpa [ConeLe, sub_neg_eq_add] using A.abs_add_mem_cone x
    have hy1 : ConeLe A.cone y (A.abs y) := A.abs_sub_mem_cone y
    have hy2 : ConeLe A.cone (-y) (A.abs y) := by
      simpa [ConeLe, sub_neg_eq_add] using A.abs_add_mem_cone y
    have hsum1 : ConeLe A.cone (x + y) (A.abs x + A.abs y) := coneLe_add hx1 hy1
    have hsum2 : ConeLe A.cone (-(x + y)) (A.abs x + A.abs y) := by
      rw [neg_add]
      exact coneLe_add hx2 hy2
    exact hconv (x + y) (A.abs x + A.abs y) hsum1 hsum2
  tfae_have 4 → 1 := by
    intro htri x y
    refine ⟨A.coneLe_aosSup_left x y, A.coneLe_aosSup_right x y, fun z hxz hyz ↦ ?_⟩
    have hu : z - x ∈ A.cone := hxz
    have hv : z - y ∈ A.cone := hyz
    have hxy : x - y = (z - y) + (-(z - x)) := by abel
    have hbound : ConeLe A.cone (A.abs (x - y)) ((z - y) + (z - x)) := by
      rw [hxy]
      have h := htri (z - y) (-(z - x))
      rwa [A.abs_neg, A.abs_of_mem_cone (z - y) hv, A.abs_of_mem_cone (z - x) hu] at h
    have hsub : z - A.aosSup x y = (1 / 2 : ℝ) • (((z - y) + (z - x)) - A.abs (x - y)) := by
      simp only [aosSup]
      have hz : z = (1 / 2 : ℝ) • ((2 : ℝ) • z) := by
        rw [smul_smul]
        norm_num
      conv_lhs => lhs; rw [hz]
      rw [← smul_sub, two_smul]
      congr 1
      abel
    rw [ConeLe, hsub]
    exact A.cone.smul_mem (by norm_num) hbound
  tfae_finish

/-- Definition 2.4(b): $\infty$-orthogonality $x \perp_\infty y$ in a normed space. -/
def InfOrthogonal {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x y : Y) : Prop :=
  ∀ α β : ℝ, ‖α • x + β • y‖ = max ‖α • x‖ ‖β • y‖

/-- Definition 2.4(c): absolute $\infty$-orthogonality $x \perp_\infty^a y$ in an absolutely
ordered normed space. -/
def AbsInfOrthogonal {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (B : AbsolutelyOrderedSpace Y) (x y : Y) : Prop :=
  ∀ x₁ y₁ : Y, x₁ ∈ B.cone → ConeLe B.cone x₁ x →
    y₁ ∈ B.cone → ConeLe B.cone y₁ y → InfOrthogonal x₁ y₁

end AbsolutelyOrderedSpace

/-- Definition 2.6 ([K18, Definition 3.8]): an absolute order unit space
$(\mathbb{X}, \mathbb{X}^+, |\cdot|, e)$ is an absolutely ordered space equipped with an order
unit norm determined by $e$ such that $\mathbb{X}^+$ is norm-closed and $\perp = \perp_\infty^a$
on $\mathbb{X}^+$. -/
structure AbsoluteOrderUnitSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] extends
    AbsolutelyOrderedSpace X where
  /-- The distinguished order unit $e$. -/
  unit : X
  /-- $(\mathbb{X}, \mathbb{X}^+, e)$ is an order unit space. -/
  isOrderUnitSpace : IsOrderUnitSpace cone unit
  /-- $\mathbb{X}^+$ is norm-closed. -/
  isClosed_cone : IsClosed (cone : Set X)
  /-- On $\mathbb{X}^+$, algebraic orthogonality $\perp$ agrees with $\perp_\infty^a$. -/
  orthogonal_iff_absInfOrthogonal :
    ∀ x ∈ cone, ∀ y ∈ cone,
      toAbsolutelyOrderedSpace.Orthogonal x y ↔
        AbsolutelyOrderedSpace.AbsInfOrthogonal toAbsolutelyOrderedSpace x y

/-- An order projection in an absolute order unit space (`arXiv:2504.07588`, Corollary 3.9 /
[K18, Definition 5.2]): $p \in \mathbb{X}^+$ with $\|p\| \le 1$ and $p \perp (e - p)$. -/
def AbsoluteOrderUnitSpace.IsOrderProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : AbsoluteOrderUnitSpace X) (p : X) : Prop :=
  p ∈ A.cone ∧ ‖p‖ ≤ 1 ∧ A.toAbsolutelyOrderedSpace.Orthogonal p (A.unit - p)

theorem AbsoluteOrderUnitSpace.isOrderProjection_iff {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (A : AbsoluteOrderUnitSpace X) (p : X) :
    A.IsOrderProjection p ↔
      p ∈ A.cone ∧ ‖p‖ ≤ 1 ∧ A.toAbsolutelyOrderedSpace.Orthogonal p (A.unit - p) :=
  Iff.rfl

end AbsolutelyOrdered

section VectorLattice

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]

omit [IsOrderedAddMonoid X] in
private theorem vl_abs_eq_sup_neg (x : X) : |x| = x ⊔ -x :=
  rfl

omit [IsOrderedAddMonoid X] in
private theorem vl_abs_neg (x : X) : |-x| = |x| := by
  change -x ⊔ -(-x) = x ⊔ -x
  rw [neg_neg, sup_comm]

private theorem vl_abs_add_le (x y : X) : |x + y| ≤ |x| + |y| := by
  rw [vl_abs_eq_sup_neg]
  refine sup_le (add_le_add (le_abs_self x) (le_abs_self y)) ?_
  rw [neg_add]
  exact add_le_add (neg_le_abs x) (neg_le_abs y)

private theorem vl_abs_sub_le (x y : X) : |x - y| ≤ |x| + |y| := by
  rw [sub_eq_add_neg, ← vl_abs_neg y]
  exact vl_abs_add_le x (-y)

/-- Theorem 2.5(3): `|x - y| = x ⊔ y - x ⊓ y` in a vector lattice. -/
theorem abs_sub_eq_sup_sub_inf (x y : X) : |x - y| = x ⊔ y - x ⊓ y := by
  rw [← vl_abs_neg (x - y), neg_sub, sup_sub_inf_eq_abs_sub]

/-- Theorem 2.5(4) (`\label{13}`, plus): `| |x| - |y| | ≤ |x + y|`. -/
theorem abs_abs_sub_abs_le_abs_add (x y : X) : |(|x| - |y|)| ≤ |x + y| := by
  rw [vl_abs_eq_sup_neg]
  refine sup_le ?_ ?_
  · have h1 : |x| ≤ |x + y| + |y| := by
      have hx : (x + y) + (-y) = x := add_neg_cancel_right x y
      calc
        |x| = |(x + y) + (-y)| := by rw [hx]
        _ ≤ |x + y| + |-y| := vl_abs_add_le (x + y) (-y)
        _ = |x + y| + |y| := by rw [vl_abs_neg]
    exact sub_le_iff_le_add.mpr h1
  · have h2 : |y| ≤ |x + y| + |x| := by
      have hy : (x + y) + (-x) = y := by abel
      calc
        |y| = |(x + y) + (-x)| := by rw [hy]
        _ ≤ |x + y| + |-x| := vl_abs_add_le (x + y) (-x)
        _ = |x + y| + |x| := by rw [vl_abs_neg]
    have hneg : -(|x| - |y|) = |y| - |x| := neg_sub _ _
    rw [hneg]
    exact sub_le_iff_le_add.mpr h2

/-- Theorem 2.5(4) (`\label{13}`, minus): `| |x| - |y| | ≤ |x - y|`. -/
theorem abs_abs_sub_abs_le_abs_sub (x y : X) : |(|x| - |y|)| ≤ |x - y| := by
  have h := abs_abs_sub_abs_le_abs_add x (-y)
  have hneg : |-y| = |y| := vl_abs_neg y
  rwa [hneg, ← sub_eq_add_neg] at h

/-- Theorem 2.5(5) (`\label{13}`, join): `|x ⊔ z - y ⊔ z| ≤ |x - y|` (Birkhoff's inequality). -/
theorem abs_sup_sub_sup_le_abs (x y z : X) : |x ⊔ z - y ⊔ z| ≤ |x - y| :=
  _root_.abs_sup_sub_sup_le_abs x y z

/-- Theorem 2.5(5) (`\label{13}`, meet): `|x ⊓ z - y ⊓ z| ≤ |x - y|` (Birkhoff's inequality). -/
theorem abs_inf_sub_inf_le_abs (x y z : X) : |x ⊓ z - y ⊓ z| ≤ |x - y| :=
  _root_.abs_inf_sub_inf_le_abs x y z

/-- Theorem 2.5(6) (`\label{13}`, positive part): `|x⁺ - y⁺| ≤ |x - y|`. -/
theorem abs_posPart_sub_posPart_le_abs (x y : X) : |x⁺ - y⁺| ≤ |x - y| :=
  _root_.abs_sup_sub_sup_le_abs x y 0

/-- Theorem 2.5(6) (`\label{13}`, negative part): `|x⁻ - y⁻| ≤ |x - y|`. -/
theorem abs_negPart_sub_negPart_le_abs (x y : X) : |x⁻ - y⁻| ≤ |x - y| := by
  have h := _root_.abs_sup_sub_sup_le_abs (-x) (-y) 0
  have hneg : |-x - -y| = |x - y| := by
    rw [← vl_abs_neg (-x - -y)]
    congr 1
    abel
  simpa only [negPart_def, hneg] using h

/-- Theorem 2.5(7): `|x + y| ⊔ |x - y| = |x| + |y|`. -/
theorem abs_add_sup_abs_sub_eq_abs_add_abs (x y : X) : |x + y| ⊔ |x - y| = |x| + |y| := by
  apply le_antisymm
  · exact sup_le (vl_abs_add_le x y) (vl_abs_sub_le x y)
  · have h1 : x + y ≤ |x + y| ⊔ |x - y| := le_trans (le_abs_self _) le_sup_left
    have h2 : x - y ≤ |x + y| ⊔ |x - y| := le_trans (le_abs_self _) le_sup_right
    have h3 : -x + y ≤ |x + y| ⊔ |x - y| := by
      have : -x + y = -(x - y) := by abel
      rw [this]
      exact le_trans (neg_le_abs _) le_sup_right
    have h4 : -x - y ≤ |x + y| ⊔ |x - y| := by
      have : -x - y = -(x + y) := by abel
      rw [this]
      exact le_trans (neg_le_abs _) le_sup_left
    have hx_le : ∀ u ∈ ({x, -x} : Set X), ∀ v ∈ ({y, -y} : Set X),
        u + v ≤ |x + y| ⊔ |x - y| := by
      intro u hu v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact h1
      · simpa [sub_eq_add_neg] using h2
      · simpa [neg_add_eq_sub, add_comm] using h3
      · simpa [sub_eq_add_neg] using h4
    have hxu : ∀ u ∈ ({x, -x} : Set X), u + |y| ≤ |x + y| ⊔ |x - y| := by
      intro u hu
      rw [vl_abs_eq_sup_neg y, add_sup]
      exact sup_le (hx_le u hu y (by simp)) (hx_le u hu (-y) (by simp))
    rw [vl_abs_eq_sup_neg x, sup_add]
    exact sup_le (hxu x (by simp)) (hxu (-x) (by simp))

/-- Theorem 2.5(8): `|x + y| ⊓ |x - y| = | |x| - |y| |`. -/
theorem abs_add_inf_abs_sub_eq_abs_abs_sub_abs (x y : X) :
    |x + y| ⊓ |x - y| = |(|x| - |y|)| := by
  have hsum : |x + y| ⊓ |x - y| + |x + y| ⊔ |x - y| = |x + y| + |x - y| :=
    inf_add_sup |x + y| |x - y|
  rw [abs_add_sup_abs_sub_eq_abs_add_abs] at hsum
  have hbound : |(|x| - |y|)| ≤ |x + y| ⊓ |x - y| :=
    le_inf (abs_abs_sub_abs_le_abs_add x y) (abs_abs_sub_abs_le_abs_sub x y)
  apply le_antisymm _ hbound
  have hadd_le : |x + y| ⊓ |x - y| + (|x| + |y|) ≤ |(|x| - |y|)| + (|x| + |y|) := by
    rw [hsum]
    have hlat : |(|x| - |y|)| + (|x| + |y|) = |x| ⊔ |y| + |x| ⊔ |y| := by
      rw [abs_sub_eq_sup_sub_inf, ← inf_add_sup |x| |y|]
      abel
    rw [hlat]
    have hs1 : (x + y) + (x - y) ≤ |x| ⊔ |y| + |x| ⊔ |y| := by
      have : (x + y) + (x - y) = x + x := by abel
      rw [this]
      exact add_le_add (le_trans (le_abs_self x) le_sup_left) (le_trans (le_abs_self x) le_sup_left)
    have hs2 : (x + y) + -(x - y) ≤ |x| ⊔ |y| + |x| ⊔ |y| := by
      have : (x + y) + -(x - y) = y + y := by abel
      rw [this]
      exact add_le_add
        (le_trans (le_abs_self y) le_sup_right) (le_trans (le_abs_self y) le_sup_right)
    have hs3 : -(x + y) + (x - y) ≤ |x| ⊔ |y| + |x| ⊔ |y| := by
      have : -(x + y) + (x - y) = -y + -y := by abel
      rw [this]
      exact add_le_add
        (le_trans (neg_le_abs y) le_sup_right) (le_trans (neg_le_abs y) le_sup_right)
    have hs4 : -(x + y) + -(x - y) ≤ |x| ⊔ |y| + |x| ⊔ |y| := by
      have : -(x + y) + -(x - y) = -x + -x := by abel
      rw [this]
      exact add_le_add
        (le_trans (neg_le_abs x) le_sup_left) (le_trans (neg_le_abs x) le_sup_left)
    have hL : ∀ u ∈ ({x + y, -(x + y)} : Set X),
        u + |x - y| ≤ |x| ⊔ |y| + |x| ⊔ |y| := by
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rw [vl_abs_eq_sup_neg (x - y), add_sup]
      rcases hu with rfl | rfl
      · exact sup_le hs1 hs2
      · exact sup_le hs3 hs4
    rw [vl_abs_eq_sup_neg (x + y), sup_add]
    exact sup_le (hL (x + y) (by simp)) (hL (-(x + y)) (by simp))
  exact (add_le_add_iff_right (|x| + |y|)).mp hadd_le

private theorem abs_sub_eq_add_iff_inf_eq_zero {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| = x + y ↔ x ⊓ y = 0 := by
  rw [abs_sub_eq_sup_sub_inf]
  have hxy : x + y = x ⊓ y + x ⊔ y := (inf_add_sup x y).symm
  rw [hxy]
  constructor
  · intro h
    have hsub : (x ⊔ y - x ⊓ y) + x ⊓ y = (x ⊓ y + x ⊔ y) + x ⊓ y := by rw [h]
    have hL : (x ⊔ y - x ⊓ y) + x ⊓ y = x ⊔ y := sub_add_cancel _ _
    rw [hL] at hsub
    have h0 : x ⊓ y + x ⊓ y = 0 := by
      have hdiff : (x ⊓ y + x ⊔ y) + x ⊓ y - x ⊔ y = x ⊔ y - x ⊔ y := by rw [← hsub]
      have hL' : (x ⊓ y + x ⊔ y) + x ⊓ y - x ⊔ y = x ⊓ y + x ⊓ y := by abel
      rwa [hL', sub_self] at hdiff
    have hle0 : x ⊓ y ≤ 0 := by
      have : x ⊓ y ≤ x ⊓ y + x ⊓ y := le_add_of_nonneg_right (le_inf hx hy)
      rwa [h0] at this
    exact le_antisymm hle0 (le_inf hx hy)
  · intro h0
    rw [h0, sub_zero, zero_add]

section RealModule

variable [Module ℝ X] [IsOrderedModule ℝ X]

omit [IsOrderedAddMonoid X] in
private theorem nonneg_of_two_smul_nonneg {x : X} (h : 0 ≤ (2 : ℝ) • x) : 0 ≤ x := by
  have h1 := smul_le_smul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  rw [smul_zero, smul_smul] at h1
  norm_num at h1
  exact h1

/-- Scalar homogeneity of lattice absolute value `|α • x| = |α| • |x|`. -/
theorem abs_smul_eq_abs_smul_abs (α : ℝ) (x : X) : |α • x| = |α| • |x| := by
  rcases le_total 0 α with hα | hα
  · rw [abs_of_nonneg hα, vl_abs_eq_sup_neg (α • x), vl_abs_eq_sup_neg x, ← smul_neg]
    exact le_antisymm
      (sup_le (smul_le_smul_of_nonneg_left le_sup_left hα)
        (smul_le_smul_of_nonneg_left le_sup_right hα))
      (by
        rcases eq_or_lt_of_le hα with rfl | hpos
        · simp
        · have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr hα
          have h1 : x ≤ α⁻¹ • (α • x ⊔ α • (-x)) := by
            conv_lhs => rw [← inv_smul_smul₀ hpos.ne' x]
            exact smul_le_smul_of_nonneg_left le_sup_left hinv
          have h2 : -x ≤ α⁻¹ • (α • x ⊔ α • (-x)) := by
            conv_lhs => rw [← inv_smul_smul₀ hpos.ne' (-x)]
            exact smul_le_smul_of_nonneg_left le_sup_right hinv
          have h3 : x ⊔ -x ≤ α⁻¹ • (α • x ⊔ α • (-x)) := sup_le h1 h2
          have h4 := smul_le_smul_of_nonneg_left h3 hα
          rwa [smul_inv_smul₀ hpos.ne'] at h4)
  · have hneg : 0 ≤ -α := neg_nonneg.mpr hα
    rw [abs_of_nonpos hα]
    have heq : α • x = (-α) • (-x) := by rw [neg_smul, smul_neg, neg_neg]
    rw [heq]
    rcases eq_or_lt_of_le hneg with h0 | hpos
    · have ha0 : α = 0 := neg_eq_zero.mp h0.symm
      simp [ha0]
    · have hinv : 0 ≤ (-α)⁻¹ := inv_nonneg.mpr hneg
      rw [vl_abs_eq_sup_neg ((-α) • (-x)), vl_abs_eq_sup_neg x, ← smul_neg, neg_neg]
      exact le_antisymm
        (sup_le (smul_le_smul_of_nonneg_left le_sup_right hneg)
          (smul_le_smul_of_nonneg_left le_sup_left hneg))
        (by
          have h1 : -x ≤ (-α)⁻¹ • ((-α) • (-x) ⊔ (-α) • x) := by
            conv_lhs => rw [← inv_smul_smul₀ hpos.ne' (-x)]
            exact smul_le_smul_of_nonneg_left le_sup_left hinv
          have h2 : x ≤ (-α)⁻¹ • ((-α) • (-x) ⊔ (-α) • x) := by
            conv_lhs => rw [← inv_smul_smul₀ hpos.ne' x]
            exact smul_le_smul_of_nonneg_left le_sup_right hinv
          have h3 : x ⊔ -x ≤ (-α)⁻¹ • ((-α) • (-x) ⊔ (-α) • x) := sup_le h2 h1
          have h4 := smul_le_smul_of_nonneg_left h3 hneg
          rwa [smul_inv_smul₀ hpos.ne'] at h4)

omit [IsOrderedModule ℝ X] in
/-- Theorem 2.5(1): `x ⊔ y = (1 / 2) • (x + y + |x - y|)` in a vector lattice. -/
theorem sup_eq_half_add_add_abs_sub (x y : X) :
    x ⊔ y = (1 / 2 : ℝ) • (x + y + |x - y|) := by
  rw [abs_sub_eq_sup_sub_inf]
  have h1 : x + y + (x ⊔ y - x ⊓ y) = (x ⊓ y + x ⊔ y) + x ⊔ y - x ⊓ y := by
    rw [inf_add_sup]
    abel
  have h2 : (x ⊓ y + x ⊔ y) + x ⊔ y - x ⊓ y = (2 : ℝ) • (x ⊔ y) := by
    rw [two_smul]
    abel
  rw [h1, h2, smul_smul]
  norm_num

omit [IsOrderedModule ℝ X] in
/-- Theorem 2.5(2): `x ⊓ y = (1 / 2) • (x + y - |x - y|)` in a vector lattice. -/
theorem inf_eq_half_add_sub_abs_sub (x y : X) :
    x ⊓ y = (1 / 2 : ℝ) • (x + y - |x - y|) := by
  rw [abs_sub_eq_sup_sub_inf]
  have h1 : x + y - (x ⊔ y - x ⊓ y) = (x ⊓ y + x ⊔ y) - (x ⊔ y - x ⊓ y) := by
    rw [inf_add_sup]
  have h2 : (x ⊓ y + x ⊔ y) - (x ⊔ y - x ⊓ y) = (2 : ℝ) • (x ⊓ y) := by
    rw [two_smul]
    abel
  rw [h1, h2, smul_smul]
  norm_num

/-- Every real vector lattice is canonically an absolutely ordered space with positive cone
`PointedCone.positive ℝ X` and lattice absolute value `|x|`. -/
@[expose] def AbsolutelyOrderedSpace.ofVectorLattice : AbsolutelyOrderedSpace X where
  cone := PointedCone.positive ℝ X
  abs x := |x|
  abs_mem_cone x := abs_nonneg x
  abs_of_mem_cone _ hx := abs_of_nonneg hx
  abs_add_mem_cone x := by
    rw [PointedCone.mem_positive]
    have h : -x ≤ |x| := neg_le_abs x
    have h2 : (-x) + x ≤ |x| + x := add_le_add_left h x
    rwa [neg_add_cancel] at h2
  abs_sub_mem_cone x := by
    rw [PointedCone.mem_positive]
    exact sub_nonneg.mpr (le_abs_self x)
  abs_smul := abs_smul_eq_abs_smul_abs
  orth_mono x y z hxy hz hzy := by
    have hz0 : 0 ≤ z := hz
    have hy0 : 0 ≤ y := le_trans hz0 (sub_nonneg.mp hzy)
    have hx0 : 0 ≤ x := by
      have hneg : -(x - y) ≤ x + y := hxy ▸ neg_le_abs (x - y)
      have hsum : 0 ≤ (x + y) - (-(x - y)) := sub_nonneg.mpr hneg
      have heq : (x + y) - (-(x - y)) = (2 : ℝ) • x := by
        rw [two_smul]
        abel
      rw [heq] at hsum
      exact nonneg_of_two_smul_nonneg hsum
    have hinf_y : x ⊓ y = 0 := (abs_sub_eq_add_iff_inf_eq_zero hx0 hy0).mp hxy
    have hinf_z : x ⊓ z = 0 :=
      le_antisymm (le_trans (inf_le_inf_left x (sub_nonneg.mp hzy)) (le_of_eq hinf_y))
        (le_inf hx0 hz0)
    exact (abs_sub_eq_add_iff_inf_eq_zero hx0 hz0).mpr hinf_z
  orth_add_sub x y z hxy hxz := by
    have hx0 : 0 ≤ x := by
      have hneg : -(x - y) ≤ x + y := hxy ▸ neg_le_abs (x - y)
      have hsum : 0 ≤ (x + y) - (-(x - y)) := sub_nonneg.mpr hneg
      have heq : (x + y) - (-(x - y)) = (2 : ℝ) • x := by
        rw [two_smul]
        abel
      rw [heq] at hsum
      exact nonneg_of_two_smul_nonneg hsum
    have hinf_y : x ⊓ |y| = 0 := by
      have hy0 : 0 ≤ y := by
        have h2y : 0 ≤ (2 : ℝ) • y := by
          have : (2 : ℝ) • y = (x + y) - (x - y) := by
            rw [two_smul]
            abel
          rw [this, ← hxy]
          exact sub_nonneg.mpr (le_abs_self (x - y))
        exact nonneg_of_two_smul_nonneg h2y
      rw [abs_of_nonneg hy0]
      exact (abs_sub_eq_add_iff_inf_eq_zero hx0 hy0).mp hxy
    have hinf_z : x ⊓ |z| = 0 := by
      have hz0 : 0 ≤ z := by
        have h2z : 0 ≤ (2 : ℝ) • z := by
          have : (2 : ℝ) • z = (x + z) - (x - z) := by
            rw [two_smul]
            abel
          rw [this, ← hxz]
          exact sub_nonneg.mpr (le_abs_self (x - z))
        exact nonneg_of_two_smul_nonneg h2z
      rw [abs_of_nonneg hz0]
      exact (abs_sub_eq_add_iff_inf_eq_zero hx0 hz0).mp hxz
    have hsum_inf : x ⊓ (|y| + |z|) = 0 := by
      apply le_antisymm _ (le_inf hx0 (add_nonneg (abs_nonneg y) (abs_nonneg z)))
      have h1 : x ⊓ (|y| + |z|) ≤ x ⊓ |y| + x ⊓ |z| := by
        have ha : x ⊓ (|y| + |z|) - x ⊓ |y| ≤ |z| := by
          have hle1 : x ⊓ (|y| + |z|) ≤ (x + |z|) ⊓ (|y| + |z|) :=
            inf_le_inf_right (|y| + |z|) (le_add_of_nonneg_right (abs_nonneg z))
          rw [← inf_add x |y| |z|] at hle1
          exact sub_le_iff_le_add'.mpr hle1
        have hx' : x ⊓ (|y| + |z|) - x ⊓ |y| ≤ x :=
          le_trans (sub_le_self _ (le_inf hx0 (abs_nonneg y))) inf_le_left
        have hle : x ⊓ (|y| + |z|) - x ⊓ |y| ≤ x ⊓ |z| := le_inf hx' ha
        exact sub_le_iff_le_add'.mp hle
      rw [hinf_y, hinf_z, add_zero] at h1
      exact h1
    constructor
    · refine (abs_sub_eq_add_iff_inf_eq_zero hx0 (abs_nonneg (y + z))).mpr ?_
      exact le_antisymm
        (le_trans (inf_le_inf_left x (vl_abs_add_le y z)) (le_of_eq hsum_inf))
        (le_inf hx0 (abs_nonneg (y + z)))
    · refine (abs_sub_eq_add_iff_inf_eq_zero hx0 (abs_nonneg (y - z))).mpr ?_
      exact le_antisymm
        (le_trans (inf_le_inf_left x (vl_abs_sub_le y z)) (le_of_eq hsum_inf))
        (le_inf hx0 (abs_nonneg (y - z)))

@[simp]
theorem AbsolutelyOrderedSpace.ofVectorLattice_cone :
    (AbsolutelyOrderedSpace.ofVectorLattice (X := X)).cone = PointedCone.positive ℝ X :=
  rfl

@[simp]
theorem AbsolutelyOrderedSpace.ofVectorLattice_abs (x : X) :
    (AbsolutelyOrderedSpace.ofVectorLattice (X := X)).abs x = |x| :=
  rfl

end RealModule

end VectorLattice

end Papers.arxiv_2504_07588

end
