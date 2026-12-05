module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Fadaee, Hoger Ghahramani, Ayyoub
   Majidi, "Characterization of Lie centralizable mappings on B(X)", arXiv:2502.01213,
   https://arxiv.org/abs/2502.01213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01213.Defs
public import Papers.arxiv_2502_01213.PeirceTools

import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Characterization of Lie Centralizable Mappings at Non-Dense-Range Operators

This module formalizes the rank-one Peirce analysis and main characterization theorem for additive
mappings `φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)` that are Lie centralizable at a bounded linear operator
`W : X →L[ℂ] X` whose range is not dense in a complex Banach space `X`, together with the
zero-product and non-trivial idempotent corollaries from Behrooz Fadaee, Hoger Ghahramani, and
Ayyoub Majidi, *Characterization of Lie centralizable mappings on $\mathcal{B}(\mathcal{X})$*
(`arXiv:2502.01213`), under standard Lean axioms.

When `closure (Set.range W) ≠ Set.univ` and `dim_ℂ X ≥ 2`, Hahn–Banach separation yields a vector
`x₀ : X` and functional `f₀ : StrongDual ℂ X` with `f₀ x₀ = 1` and `f₀.smulRight x₀ * W = 0`.
Setting `P₁ = f₀.smulRight x₀` and `P₂ = 1 - P₁`, we establish the eight Peirce-corner claims on
`X →L[ℂ] X`, deduce the decomposition `φ A = c • A + μ A` with `μ` valued in scalar multiples
of `1`, and conclude both the zero-product and non-trivial idempotent characterizations.

## Main declarations

* `Papers.arxiv_2502_01213.claim_u22_commute_map_u11`: elements of `U₂₂` commute with `φ A₁₁`
  for `A₁₁ ∈ U₁₁`, and the off-diagonal corners of `φ A₁₁` vanish.
* `Papers.arxiv_2502_01213.claim_u11_commute_map_u22`: elements of `U₁₁` commute with `φ A₂₂`
  for `A₂₂ ∈ U₂₂`, and the off-diagonal corners of `φ A₂₂` vanish.
* `Papers.arxiv_2502_01213.claim_map_u12_eq`,
  `Papers.arxiv_2502_01213.claim_map_u12_mem`,
  `Papers.arxiv_2502_01213.claim_map_u12_corners`: explicit formula for `φ A₁₂` in terms of
  `φ P₂` and invariance of the `(1, 2)` corner under `φ`.
* `Papers.arxiv_2502_01213.claim_map_u21_corner`: vanishing of `P₁ * φ A₂₁ * P₂` for
  `A₂₁ ∈ U₂₁`.
* `Papers.arxiv_2502_01213.claim_exists_central_u11`,
  `Papers.arxiv_2502_01213.claim_exists_central_u22`,
  `Papers.arxiv_2502_01213.claim_exists_central_u21`: additive central corrections `h₁`, `h₂`,
  `h₃` preserving the `(1, 1)`, `(2, 2)`, and `(2, 1)` Peirce corners.
* `Papers.arxiv_2502_01213.claim_exists_scalar_sub_central`: existence of `c : ℂ` and additive
  `μ` valued in `Submodule.span ℂ {(1 : X →L[ℂ] X)}` satisfying `φ A - μ A = c • A`.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_iff_of_closure_range_ne_univ`: characterization
  of additive mappings Lie centralizable at any operator with non-dense range.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_zero_iff`: zero-product specialization.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_of_isNontrivialIdempotent_iff`: non-trivial
  idempotent specialization.

## Source correspondence

* Theorem `\label{image}` (`main.tex`, lines 90–96, and Section 2, lines 115–127 and 434–445):
  `isLieCentralizableAt_iff_of_closure_range_ne_univ`.
* Claim `\label{l21}` and equations `\label{eq1}`, `\label{eq2}` (`main.tex`, lines 129–153):
  `claim_u22_commute_map_u11`.
* Claim `\label{l22}` and equations `\label{G5}`, `\label{G7}`
  (`main.tex`, lines 155–186): `claim_u11_commute_map_u22`.
* Claim `\label{l23}` and equations `\label{G10}`, `\label{G12b}`
  (`main.tex`, lines 188–215): `claim_map_u12_eq`, `claim_map_u12_mem`, `claim_map_u12_corners`.
* Claim `\label{l24}` (`main.tex`, lines 217–243): `claim_map_u21_corner`.
* Claim `\label{l25}` (`main.tex`, lines 245–261): `claim_exists_central_u11`.
* Claim `\label{l26}` (`main.tex`, lines 263–278): `claim_exists_central_u22`.
* Claim `\label{l27}` and equations `\label{G16}`, `\label{G16b}` (`main.tex`, lines 280–329):
  `claim_exists_central_u21`.
* Claim `\label{l28}` and equation `\label{G16bb}` (`main.tex`, lines 331–432):
  `claim_exists_scalar_sub_central`.
* Corollary `\label{zero}` (`main.tex`, lines 449–458): `isLieCentralizableAt_zero_iff`.
* Corollary `\label{idempotent}` (`main.tex`, lines 460–469):
  `isLieCentralizableAt_of_isNontrivialIdempotent_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01213

/-! ### Private Peirce-algebra and Lie-difference helpers -/

section Helpers

private lemma lie_add_right {U : Type*} [Ring U] (a b c : U) :
    ⁅a, b + c⁆ = ⁅a, b⁆ + ⁅a, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private lemma lie_add_left {U : Type*} [Ring U] (a b c : U) :
    ⁅a + b, c⁆ = ⁅a, c⁆ + ⁅b, c⁆ := by
  simp only [Ring.lie_def, add_mul, mul_add]
  abel

private lemma lie_sub_left {U : Type*} [Ring U] (a b c : U) :
    ⁅a - b, c⁆ = ⁅a, c⁆ - ⁅b, c⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

private lemma lie_sub_right {U : Type*} [Ring U] (a b c : U) :
    ⁅a, b - c⁆ = ⁅a, b⁆ - ⁅a, c⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

private lemma map_lie_eq_lie_left_diff {U : Type*} [Ring U] {W : U} {φ : U →+ U}
    (hφ : IsLieCentralizableAt W φ) {a b c : U} (habc : a * (b + c) = W) (hab : a * b = W) :
    φ ⁅a, c⁆ = ⁅φ a, c⁆ := by
  have h1 := hφ.map_lie_left habc
  have h2 := hφ.map_lie_left hab
  rw [lie_add_right, map_add, h2, lie_add_right] at h1
  exact add_left_cancel h1

private lemma map_lie_eq_lie_right_diff {U : Type*} [Ring U] {W : U} {φ : U →+ U}
    (hφ : IsLieCentralizableAt W φ) {a b c : U} (habc : a * (b + c) = W) (hab : a * b = W) :
    φ ⁅a, c⁆ = ⁅a, φ c⁆ := by
  have h1 := hφ.map_lie_right habc
  have h2 := hφ.map_lie_right hab
  rw [lie_add_right, map_add, h2, map_add, lie_add_right] at h1
  exact add_left_cancel h1

private lemma one_sub_mul_eq_self_of_mul_eq_zero {U : Type*} [Ring U] {P W : U}
    (hPW : P * W = 0) :
    (1 - P) * W = W := by
  rw [sub_mul, one_mul, hPW, sub_zero]

private lemma u21_mul_W_eq_zero {U : Type*} [Ring U] [Algebra ℂ U] {P₁ W A₂₁ : U}
    (hP₁ : IsIdempotentElem P₁) (hPW : P₁ * W = 0)
    (hA₂₁ : A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁) :
    A₂₁ * W = 0 := by
  rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁, mul_assoc, hPW, mul_zero]

private lemma mul_one_sub_eq_zero_of_mem_right {U : Type*} [Ring U] [Algebra ℂ U] {e P₁ a : U}
    (hP₁ : IsIdempotentElem P₁) (ha : a ∈ TauCeti.cornerSubmodule ℂ e P₁) :
    a * (1 - P₁) = 0 :=
  mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ ha (self_mem_cornerSubmodule hP₁.one_sub)

private lemma one_sub_mul_eq_zero_of_mem_left {U : Type*} [Ring U] [Algebra ℂ U] {P₁ g a : U}
    (hP₁ : IsIdempotentElem P₁) (ha : a ∈ TauCeti.cornerSubmodule ℂ P₁ g) :
    (1 - P₁) * a = 0 :=
  mul_eq_zero_of_mem_cornerSubmodule_one_sub_right hP₁ (self_mem_cornerSubmodule hP₁.one_sub) ha

private lemma mul_idem_eq_zero_of_mem_right {U : Type*} [Ring U] [Algebra ℂ U] {e P₁ a : U}
    (hP₁ : IsIdempotentElem P₁) (ha : a ∈ TauCeti.cornerSubmodule ℂ e (1 - P₁)) :
    a * P₁ = 0 :=
  mul_eq_zero_of_mem_cornerSubmodule_one_sub_right hP₁ ha (self_mem_cornerSubmodule hP₁)

private lemma idem_mul_eq_zero_of_mem_left {U : Type*} [Ring U] [Algebra ℂ U] {P₁ g a : U}
    (hP₁ : IsIdempotentElem P₁) (ha : a ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) g) :
    P₁ * a = 0 :=
  mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ (self_mem_cornerSubmodule hP₁) ha

private lemma lie_eq_of_sub_mem_span_one_left {U : Type*} [Ring U] [Algebra ℂ U] {x y b : U}
    (hxy : x - y ∈ Submodule.span ℂ {(1 : U)}) :
    ⁅y, b⁆ = ⁅x, b⁆ := by
  have h : ⁅x - y, b⁆ = 0 := lie_mem_span_singleton_one_left hxy b
  rw [lie_sub_left, sub_eq_zero] at h
  exact h.symm

private lemma lie_eq_of_sub_mem_span_one_right {U : Type*} [Ring U] [Algebra ℂ U] {a x y : U}
    (hxy : x - y ∈ Submodule.span ℂ {(1 : U)}) :
    ⁅a, y⁆ = ⁅a, x⁆ := by
  have h : ⁅a, x - y⁆ = 0 := lie_mem_span_singleton_one_right a hxy
  rw [lie_sub_right, sub_eq_zero] at h
  exact h.symm

private def mkSpanOneHom {A U : Type*} [AddZeroClass A] [Ring U] [Algebra ℂ U]
    (f : A →+ ℂ) : A →+ Submodule.span ℂ {(1 : U)} where
  toFun a := ⟨f a • (1 : U), Submodule.mem_span_singleton.mpr ⟨f a, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    simp only [map_zero, zero_smul, ZeroMemClass.coe_zero]
  map_add' a b := by
    apply Subtype.ext
    simp only [map_add, add_smul, Submodule.coe_add]

private lemma coe_mkSpanOneHom {A U : Type*} [AddZeroClass A] [Ring U] [Algebra ℂ U]
    (f : A →+ ℂ) (a : A) :
    (mkSpanOneHom (U := U) f a : U) = f a • (1 : U) :=
  rfl

private lemma lie_u22_sub_u21_add_idem {U : Type*} [Ring U] [Algebra ℂ U] {P₁ X Y Z : U}
    (hP₁ : IsIdempotentElem P₁)
    (hX : X ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) (1 - P₁))
    (hY : Y ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁)
    (hZ : Z ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁) :
    ⁅X - Y, Z + P₁⁆ = X * Z - Y := by
  have hXP₁ : X * P₁ = 0 := mul_idem_eq_zero_of_mem_right hP₁ hX
  have hYZ : Y * Z = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hY hZ
  have hYP₁ : Y * P₁ = Y := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hY
  have hZX : Z * X = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hZ hX
  have hZY : Z * Y = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hZ hY
  have hP₁X : P₁ * X = 0 := idem_mul_eq_zero_of_mem_left hP₁ hX
  have hP₁Y : P₁ * Y = 0 := idem_mul_eq_zero_of_mem_left hP₁ hY
  rw [Ring.lie_def, sub_mul X Y, mul_add X Z P₁, mul_add Y Z P₁, add_mul Z P₁, mul_sub Z X Y,
    mul_sub P₁ X Y, hXP₁, hYZ, hYP₁, hZX, hZY, hP₁X, hP₁Y]
  abel

private lemma lie_one_sub_add_u21_u11_add_u21 {U : Type*} [Ring U] [Algebra ℂ U] {P₁ A₂₁ X Y : U}
    (hP₁ : IsIdempotentElem P₁)
    (hA₂₁ : A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁)
    (hX : X ∈ TauCeti.cornerSubmodule ℂ P₁ P₁)
    (hY : Y ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) P₁) :
    ⁅(1 - P₁) + A₂₁, X + Y⁆ = Y + A₂₁ * X := by
  have hP₂X : (1 - P₁) * X = 0 := one_sub_mul_eq_zero_of_mem_left hP₁ hX
  have hP₂Y : (1 - P₁) * Y = Y := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁.one_sub hY
  have hA₂₁Y : A₂₁ * Y = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hA₂₁ hY
  have hXP₂ : X * (1 - P₁) = 0 := mul_one_sub_eq_zero_of_mem_right hP₁ hX
  have hXA₂₁ : X * A₂₁ = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hX hA₂₁
  have hYP₂ : Y * (1 - P₁) = 0 := mul_one_sub_eq_zero_of_mem_right hP₁ hY
  have hYA₂₁ : Y * A₂₁ = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hY hA₂₁
  rw [Ring.lie_def, add_mul (1 - P₁) A₂₁, mul_add (1 - P₁) X Y, mul_add A₂₁ X Y, add_mul X Y,
    mul_add X (1 - P₁) A₂₁, mul_add Y (1 - P₁) A₂₁, hP₂X, hP₂Y, hA₂₁Y, hXP₂, hXA₂₁, hYP₂, hYA₂₁]
  abel

end Helpers

/-! ### Peirce-corner claims on `X →L[ℂ] X` -/

section PeirceClaims

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Elements of the `(2, 2)` Peirce corner commute with `φ A₁₁` for every `A₁₁` in the `(1, 1)`
corner, and the off-diagonal `(1, 2)` and `(2, 1)` corners of `φ A₁₁` vanish. -/
theorem claim_u22_commute_map_u11
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₁₁ A₂₂ : X →L[ℂ] X}
    (hA₁₁ : A₁₁ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀))
    (hA₂₂ : A₂₂ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀)) :
    A₂₂ * φ A₁₁ = φ A₁₁ * A₂₂ ∧
      f₀.smulRight x₀ * φ A₁₁ * (1 - f₀.smulRight x₀) = 0 ∧
        (1 - f₀.smulRight x₀) * φ A₁₁ * f₀.smulRight x₀ = 0 := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  have hcomm_unit : ∀ u : X →L[ℂ] X, IsCornerUnit P₂ u → u * φ A₁₁ = φ A₁₁ * u := by
    intro u hu
    rcases isCornerUnit_iff.mp hu with ⟨hu_mem, v, -, huv, -⟩
    have huvW : u * (v * W) = W := by
      rw [← mul_assoc, huv, hP₂W]
    have huA₁₁ : u * A₁₁ = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_right hP₁ hu_mem hA₁₁
    have hA₁₁u : A₁₁ * u = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hA₁₁ hu_mem
    have hsumW : u * (v * W + A₁₁) = W := by
      rw [mul_add, huvW, huA₁₁, add_zero]
    have hlie : φ ⁅u, A₁₁⁆ = ⁅u, φ A₁₁⁆ := map_lie_eq_lie_right_diff hφ hsumW huvW
    have huA₁₁_lie : ⁅u, A₁₁⁆ = 0 := by
      rw [Ring.lie_def, huA₁₁, hA₁₁u, sub_zero]
    rw [huA₁₁_lie, map_zero, Ring.lie_def, eq_comm, sub_eq_zero] at hlie
    exact hlie
  have hcomm : ∀ B₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂, B₂₂ * φ A₁₁ = φ A₁₁ * B₂₂ := by
    intro B₂₂ hB₂₂
    obtain ⟨u, v, hu, hv, rfl⟩ := exists_isCornerUnit_add_isCornerUnit hP₁ hB₂₂
    rw [add_mul, mul_add, hcomm_unit u hu, hcomm_unit v hv]
  have hP₂_comm : Commute P₁ (φ A₁₁) := by
    have h := hcomm P₂ (self_mem_cornerSubmodule hP₁.one_sub)
    have hsub : (1 - P₁) * φ A₁₁ = φ A₁₁ * (1 - P₁) := h
    rw [sub_mul, one_mul, mul_sub, mul_one] at hsub
    exact sub_right_inj.mp hsub
  exact ⟨hcomm A₂₂ hA₂₂, mul_mul_one_sub_eq_zero_of_commute hP₁ hP₂_comm,
    one_sub_mul_mul_eq_zero_of_commute hP₁ hP₂_comm⟩

/-- Elements of the `(1, 1)` Peirce corner commute with `φ A₂₂` for every `A₂₂` in the `(2, 2)`
corner, and the off-diagonal `(1, 2)` and `(2, 1)` corners of `φ A₂₂` vanish. -/
theorem claim_u11_commute_map_u22
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₁₁ A₂₂ : X →L[ℂ] X}
    (hA₁₁ : A₁₁ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀))
    (hA₂₂ : A₂₂ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀)) :
    A₁₁ * φ A₂₂ = φ A₂₂ * A₁₁ ∧
      f₀.smulRight x₀ * φ A₂₂ * (1 - f₀.smulRight x₀) = 0 ∧
        (1 - f₀.smulRight x₀) * φ A₂₂ * f₀.smulRight x₀ = 0 := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  have hcomm_unit : ∀ u : X →L[ℂ] X, IsCornerUnit P₂ u → ⁅φ u, P₁⁆ = 0 := by
    intro u hu
    rcases isCornerUnit_iff.mp hu with ⟨hu_mem, v, -, huv, -⟩
    have huvW : u * (v * W) = W := by
      rw [← mul_assoc, huv, hP₂W]
    have huP₁ : u * P₁ = 0 := mul_idem_eq_zero_of_mem_right hP₁ hu_mem
    have hP₁u : P₁ * u = 0 := idem_mul_eq_zero_of_mem_left hP₁ hu_mem
    have hsumW : u * (v * W + P₁) = W := by
      rw [mul_add, huvW, huP₁, add_zero]
    have hlie : φ ⁅u, P₁⁆ = ⁅φ u, P₁⁆ := map_lie_eq_lie_left_diff hφ hsumW huvW
    have huP₁_lie : ⁅u, P₁⁆ = 0 := by
      rw [Ring.lie_def, huP₁, hP₁u, sub_zero]
    rw [huP₁_lie, map_zero] at hlie
    exact hlie.symm
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_isCornerUnit_add_isCornerUnit hP₁ hA₂₂
  have hlie_P₁ : ⁅φ (u + v), P₁⁆ = 0 := by
    rw [map_add, lie_add_left, hcomm_unit u hu, hcomm_unit v hv, add_zero]
  have hcomm_P₁ : Commute P₁ (φ (u + v)) := by
    rw [Ring.lie_def, sub_eq_zero] at hlie_P₁
    exact hlie_P₁.symm
  have hcomm_A₁₁ : A₁₁ * φ (u + v) = φ (u + v) * A₁₁ := by
    rw [eq_smul_smulRight_of_mem_u11 hf₀ hA₁₁, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← hcomm_P₁.eq]
  exact ⟨hcomm_A₁₁, mul_mul_one_sub_eq_zero_of_commute hP₁ hcomm_P₁,
    one_sub_mul_mul_eq_zero_of_commute hP₁ hcomm_P₁⟩

/-- Explicit formula expressing `φ A₁₂` in terms of `φ (1 - f₀.smulRight x₀)` for every `A₁₂`
in the `(1, 2)` Peirce corner. -/
theorem claim_map_u12_eq
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₁₂ : X →L[ℂ] X}
    (hA₁₂ : A₁₂ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀)) :
    φ A₁₂ =
      A₁₂ * φ (1 - f₀.smulRight x₀) * (1 - f₀.smulRight x₀) -
        f₀.smulRight x₀ * φ (1 - f₀.smulRight x₀) * A₁₂ := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  have hP₂A₁₂ : P₂ * A₁₂ = 0 := one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₂
  have hA₁₂P₂ : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
  have hP₁A₁₂ : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
  have hsumW : P₂ * (W + A₁₂) = W := by
    rw [mul_add, hP₂W, hP₂A₁₂, add_zero]
  have hlie : φ ⁅P₂, A₁₂⁆ = ⁅φ P₂, A₁₂⁆ := map_lie_eq_lie_left_diff hφ hsumW hP₂W
  have hP₂A₁₂_lie : ⁅P₂, A₁₂⁆ = -A₁₂ := by
    rw [Ring.lie_def, hP₂A₁₂, hA₁₂P₂, zero_sub]
  rw [hP₂A₁₂_lie, map_neg, neg_eq_iff_eq_neg, Ring.lie_def, neg_sub] at hlie
  have hcorners := claim_u11_commute_map_u22 hf₀ hPW hφ (self_mem_cornerSubmodule hP₁)
    (self_mem_cornerSubmodule hP₂)
  have h21 : P₂ * φ P₂ * P₁ = 0 := hcorners.2.2
  have hsplit_left : A₁₂ * φ P₂ = A₁₂ * φ P₂ * P₂ := by
    calc
      A₁₂ * φ P₂ = (A₁₂ * P₂) * φ P₂ * (P₁ + P₂) := by
        rw [hA₁₂P₂, add_sub_cancel, mul_one]
      _ = A₁₂ * (P₂ * φ P₂ * P₁) + A₁₂ * (P₂ * φ P₂ * P₂) := by
        simp only [mul_add, mul_assoc]
      _ = A₁₂ * φ P₂ * P₂ := by
        rw [h21, mul_zero, zero_add, ← mul_assoc A₁₂ (P₂ * φ P₂) P₂, ← mul_assoc A₁₂ P₂, hA₁₂P₂]
  have hsplit_right : φ P₂ * A₁₂ = P₁ * φ P₂ * A₁₂ := by
    calc
      φ P₂ * A₁₂ = (P₁ + P₂) * φ P₂ * (P₁ * A₁₂) := by
        rw [add_sub_cancel, one_mul, hP₁A₁₂]
      _ = (P₁ * φ P₂ * P₁) * A₁₂ + (P₂ * φ P₂ * P₁) * A₁₂ := by
        simp only [add_mul, mul_assoc]
      _ = P₁ * φ P₂ * A₁₂ := by rw [h21, zero_mul, add_zero, mul_assoc, hP₁A₁₂]
  exact hlie.trans (by rw [← hsplit_left, ← hsplit_right])

/-- The `(1, 2)` Peirce corner is invariant under `φ`. -/
theorem claim_map_u12_mem
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₁₂ : X →L[ℂ] X}
    (hA₁₂ : A₁₂ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀)) :
    φ A₁₂ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀) := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  rw [claim_map_u12_eq hf₀ hPW hφ hA₁₂]
  refine Submodule.sub_mem _ ?_ ?_
  · rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂, mul_assoc P₁ A₁₂]
    exact TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₂ (A₁₂ * φ P₂)
  · rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂, ← mul_assoc]
    exact TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₂ (φ P₂ * A₁₂)

/-- For every `A₁₂` in the `(1, 2)` Peirce corner, the `(1, 1)`, `(2, 1)`, and `(2, 2)` Peirce
components of `φ A₁₂` vanish. -/
theorem claim_map_u12_corners
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₁₂ : X →L[ℂ] X}
    (hA₁₂ : A₁₂ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀)) :
    f₀.smulRight x₀ * φ A₁₂ * f₀.smulRight x₀ = 0 ∧
      (1 - f₀.smulRight x₀) * φ A₁₂ * f₀.smulRight x₀ = 0 ∧
        (1 - f₀.smulRight x₀) * φ A₁₂ * (1 - f₀.smulRight x₀) = 0 := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hmem := claim_map_u12_mem hf₀ hPW hφ hA₁₂
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, mul_idem_eq_zero_of_mem_right hP₁ hmem, mul_zero]
  · rw [one_sub_mul_eq_zero_of_mem_left hP₁ hmem, zero_mul]
  · rw [one_sub_mul_eq_zero_of_mem_left hP₁ hmem, zero_mul]

/-- For every `A₂₁` in the `(2, 1)` Peirce corner, the `(1, 2)` component `P₁ * φ A₂₁ * P₂`
vanishes. -/
theorem claim_map_u21_corner
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ)
    {A₂₁ : X →L[ℂ] X}
    (hA₂₁ : A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀)) :
    f₀.smulRight x₀ * φ A₂₁ * (1 - f₀.smulRight x₀) = 0 := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  have hA₂₁P₁ : A₂₁ * P₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁
  have hP₂A₂₁ : P₂ * A₂₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁.one_sub hA₂₁
  have hP₁A₂₁ : P₁ * A₂₁ = 0 := idem_mul_eq_zero_of_mem_left hP₁ hA₂₁
  have hA₂₁P₂ : A₂₁ * P₂ = 0 := mul_one_sub_eq_zero_of_mem_right hP₁ hA₂₁
  have hA₂₁W : A₂₁ * W = 0 := u21_mul_W_eq_zero hP₁ hPW hA₂₁
  have hA₂₁sq : A₂₁ * A₂₁ = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hA₂₁ hA₂₁
  have hprodW : (A₂₁ + P₂) * W = W := by
    rw [add_mul, hA₂₁W, hP₂W, zero_add]
  have hsumW : (A₂₁ + P₂) * (W + (P₁ - A₂₁)) = W := by
    rw [mul_add, hprodW, add_mul, mul_sub _ P₁ A₂₁, mul_sub _ P₁ A₂₁, hA₂₁P₁, hA₂₁sq,
      hP₁.one_sub_mul_self, hP₂A₂₁]
    abel
  have hlie := map_lie_eq_lie_left_diff hφ hsumW hprodW
  have hzero_lie : ⁅A₂₁ + P₂, P₁ - A₂₁⁆ = 0 := by
    rw [Ring.lie_def, add_mul A₂₁ P₂, mul_sub A₂₁ P₁ A₂₁, mul_sub P₂ P₁ A₂₁,
      sub_mul P₁ A₂₁, mul_add P₁ A₂₁ P₂, mul_add A₂₁ A₂₁ P₂,
      hA₂₁P₁, hA₂₁sq, hP₁.one_sub_mul_self, hP₂A₂₁, hP₁A₂₁, hP₁.mul_one_sub_self, hA₂₁P₂]
    abel
  rw [hzero_lie, map_zero] at hlie
  have hcomp : P₁ * ⁅φ (A₂₁ + P₂), P₁ - A₂₁⁆ * P₂ = 0 := by
    rw [← hlie, mul_zero, zero_mul]
  have hleft_edge : (P₁ - A₂₁) * P₂ = 0 := by
    rw [sub_mul P₁ A₂₁ P₂, hP₁.mul_one_sub_self, hA₂₁P₂, sub_zero]
  have hright_edge : P₁ * (P₁ - A₂₁) = P₁ := by
    rw [mul_sub P₁ P₁ A₂₁, hP₁.eq, hP₁A₂₁, sub_zero]
  have h1 : P₁ * (φ (A₂₁ + P₂) * (P₁ - A₂₁)) * P₂ = 0 := by
    rw [mul_assoc P₁, mul_assoc (φ _), hleft_edge, mul_zero, mul_zero]
  have h2 : P₁ * ((P₁ - A₂₁) * φ (A₂₁ + P₂)) * P₂ = P₁ * φ (A₂₁ + P₂) * P₂ := by
    rw [← mul_assoc P₁, hright_edge]
  rw [Ring.lie_def, mul_sub P₁, sub_mul _ _ P₂, h1, h2, zero_sub, neg_eq_zero, map_add, mul_add,
    add_mul] at hcomp
  have hP₂_12 := (claim_u11_commute_map_u22 hf₀ hPW hφ (self_mem_cornerSubmodule hP₁)
    (self_mem_cornerSubmodule hP₁.one_sub)).2.1
  rw [hP₂_12, add_zero] at hcomp
  exact hcomp

/-- There exists an additive map `h₁ : U₁₁ →+ ℂ • 1` such that `φ A₁₁ - h₁ A₁₁ ∈ U₁₁` for every
`A₁₁ ∈ U₁₁`. -/
theorem claim_exists_central_u11
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0) (hP₂ : 1 - f₀.smulRight x₀ ≠ 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ) :
    ∃ h₁ : TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀) →+
        Submodule.span ℂ {(1 : X →L[ℂ] X)},
      ∀ A₁₁ : TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀),
        φ A₁₁.1 - (h₁ A₁₁ : X →L[ℂ] X) ∈
          TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀) := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂_idem : IsIdempotentElem P₂ := hP₁.one_sub
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : X, P₂ w₀ ≠ 0 := by
    by_contra! hall
    exact hP₂ (ContinuousLinearMap.ext hall)
  let y₀ : X := P₂ w₀
  have hP₂y₀ : P₂ y₀ = y₀ := by
    change (P₂ * P₂) w₀ = P₂ w₀
    rw [hP₂_idem.eq]
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw₀
  let lam₁ : TauCeti.cornerSubmodule ℂ P₁ P₁ →+ ℂ :=
    { toFun := fun A₁₁ ↦ g ((P₂ * φ A₁₁.1 * P₂) y₀)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [Submodule.coe_add, map_add, mul_add, add_mul, add_apply, map_add] }
  refine ⟨mkSpanOneHom (U := X →L[ℂ] X) lam₁, fun A₁₁ ↦ ?_⟩
  have hC_mem : P₂ * φ A₁₁.1 * P₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
    TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ (φ A₁₁.1)
  have hC_comm : ∀ A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂,
      A₂₂ * (P₂ * φ A₁₁.1 * P₂) = (P₂ * φ A₁₁.1 * P₂) * A₂₂ := by
    intro A₂₂ hA₂₂
    have hA₂₂P₂ : A₂₂ * P₂ = A₂₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂_idem hA₂₂
    have hP₂A₂₂ : P₂ * A₂₂ = A₂₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂_idem hA₂₂
    have hcomm := (claim_u22_commute_map_u11 hf₀ hPW hφ A₁₁.2 hA₂₂).1
    calc
      A₂₂ * (P₂ * φ A₁₁.1 * P₂) = (A₂₂ * P₂) * φ A₁₁.1 * P₂ := by simp only [mul_assoc]
      _ = A₂₂ * φ A₁₁.1 * P₂ := by rw [hA₂₂P₂]
      _ = P₂ * (A₂₂ * φ A₁₁.1) * P₂ := by rw [← mul_assoc P₂ A₂₂, hP₂A₂₂]
      _ = P₂ * (φ A₁₁.1 * A₂₂) * P₂ := by rw [hcomm]
      _ = P₂ * (φ A₁₁.1 * (P₂ * A₂₂)) * P₂ := by rw [hP₂A₂₂]
      _ = (P₂ * φ A₁₁.1 * P₂) * (A₂₂ * P₂) := by simp only [mul_assoc]
      _ = (P₂ * φ A₁₁.1 * P₂) * A₂₂ := by rw [hA₂₂P₂]
  obtain ⟨z, hz⟩ := exists_eq_smul_of_mem_u22_commute hf₀ hP₂ hC_mem hC_comm
  have hz_eq : lam₁ A₁₁ = z := by
    change g ((P₂ * φ A₁₁.1 * P₂) y₀) = z
    rw [hz, smul_apply, hP₂y₀, map_smul, hg, smul_eq_mul, mul_one]
  have hcorner := claim_u22_commute_map_u11 hf₀ hPW hφ A₁₁.2 (self_mem_cornerSubmodule hP₂_idem)
  have hdiff : φ A₁₁.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₁ A₁₁ : X →L[ℂ] X) =
      P₁ * (φ A₁₁.1 - lam₁ A₁₁ • (1 : X →L[ℂ] X)) * P₁ := by
    calc
      φ A₁₁.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₁ A₁₁ : X →L[ℂ] X) =
          P₁ * φ A₁₁.1 * P₁ + P₁ * φ A₁₁.1 * P₂ + P₂ * φ A₁₁.1 * P₁ + P₂ * φ A₁₁.1 * P₂ -
            lam₁ A₁₁ • (1 : X →L[ℂ] X) := by
        rw [coe_mkSpanOneHom]
        conv_lhs => rw [peirce_four_sum P₁ (φ A₁₁.1)]
      _ = P₁ * φ A₁₁.1 * P₁ + lam₁ A₁₁ • P₂ - lam₁ A₁₁ • (P₁ + P₂) := by
        rw [hcorner.2.1, hcorner.2.2, hz, hz_eq, add_zero, add_zero, add_sub_cancel]
      _ = P₁ * (φ A₁₁.1 - lam₁ A₁₁ • (1 : X →L[ℂ] X)) * P₁ := by
        rw [smul_add, mul_sub P₁, sub_mul _ _ P₁, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, hP₁.eq]
        abel
  rw [hdiff]
  exact TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₁ _

/-- There exists an additive map `h₂ : U₂₂ →+ ℂ • 1` such that `φ A₂₂ - h₂ A₂₂ ∈ U₂₂` for every
`A₂₂ ∈ U₂₂`. -/
theorem claim_exists_central_u22
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ) :
    ∃ h₂ : TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀) →+
        Submodule.span ℂ {(1 : X →L[ℂ] X)},
      ∀ A₂₂ : TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀),
        φ A₂₂.1 - (h₂ A₂₂ : X →L[ℂ] X) ∈
          TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀) := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  let lam₂ : TauCeti.cornerSubmodule ℂ P₂ P₂ →+ ℂ :=
    { toFun := fun A₂₂ ↦ f₀ (φ A₂₂.1 x₀)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [Submodule.coe_add, map_add, add_apply, map_add] }
  refine ⟨mkSpanOneHom (U := X →L[ℂ] X) lam₂, fun A₂₂ ↦ ?_⟩
  have hcorner := claim_u11_commute_map_u22 hf₀ hPW hφ (self_mem_cornerSubmodule hP₁) A₂₂.2
  have hP₁_term : P₁ * φ A₂₂.1 * P₁ = lam₂ A₂₂ • P₁ := smulRight_mul_mul_smulRight (φ A₂₂.1)
  have hdiff : φ A₂₂.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₂ A₂₂ : X →L[ℂ] X) =
      P₂ * (φ A₂₂.1 - lam₂ A₂₂ • (1 : X →L[ℂ] X)) * P₂ := by
    calc
      φ A₂₂.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₂ A₂₂ : X →L[ℂ] X) =
          P₁ * φ A₂₂.1 * P₁ + P₁ * φ A₂₂.1 * P₂ + P₂ * φ A₂₂.1 * P₁ + P₂ * φ A₂₂.1 * P₂ -
            lam₂ A₂₂ • (1 : X →L[ℂ] X) := by
        rw [coe_mkSpanOneHom]
        conv_lhs => rw [peirce_four_sum P₁ (φ A₂₂.1)]
      _ = lam₂ A₂₂ • P₁ + P₂ * φ A₂₂.1 * P₂ - lam₂ A₂₂ • (P₁ + P₂) := by
        rw [hP₁_term, hcorner.2.1, hcorner.2.2, add_zero, add_zero, add_sub_cancel]
      _ = P₂ * (φ A₂₂.1 - lam₂ A₂₂ • (1 : X →L[ℂ] X)) * P₂ := by
        rw [smul_add, mul_sub P₂, sub_mul _ _ P₂, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          mul_one, hP₂.eq]
        abel
  rw [hdiff]
  exact TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ _

/-- There exists an additive map `h₃ : U₂₁ →+ ℂ • 1` such that `φ A₂₁ - h₃ A₂₁ ∈ U₂₁` for every
`A₂₁ ∈ U₂₁`. -/
theorem claim_exists_central_u21
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ) :
    ∃ h₃ : TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀) →+
        Submodule.span ℂ {(1 : X →L[ℂ] X)},
      ∀ A₂₁ : TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀),
        φ A₂₁.1 - (h₃ A₂₁ : X →L[ℂ] X) ∈
          TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀) := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  let lam₃ : TauCeti.cornerSubmodule ℂ P₂ P₁ →+ ℂ :=
    { toFun := fun A₂₁ ↦ f₀ (φ A₂₁.1 x₀)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [Submodule.coe_add, map_add, add_apply, map_add] }
  refine ⟨mkSpanOneHom (U := X →L[ℂ] X) lam₃, fun A₂₁ ↦ ?_⟩
  have hA₂₁P₁ : A₂₁.1 * P₁ = A₂₁.1 := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ A₂₁.2
  have hP₂A₂₁ : P₂ * A₂₁.1 = A₂₁.1 := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂ A₂₁.2
  have hP₁A₂₁ : P₁ * A₂₁.1 = 0 := idem_mul_eq_zero_of_mem_left hP₁ A₂₁.2
  have hA₂₁W : A₂₁.1 * W = 0 := u21_mul_W_eq_zero hP₁ hPW A₂₁.2
  have hA₂₁sq : A₂₁.1 * A₂₁.1 = 0 :=
    mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ A₂₁.2 A₂₁.2
  have hprodW : (P₂ + A₂₁.1) * W = W := by
    rw [add_mul, hP₂W, hA₂₁W, add_zero]
  have hG16b : ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂,
      P₁ * φ A₂₁.1 * A₁₂ = A₁₂ * φ A₂₁.1 * P₂ := by
    intro A₁₂ hA₁₂
    have hP₁A₁₂ : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
    have hA₁₂P₂ : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
    have hP₂A₁₂ : P₂ * A₁₂ = 0 := one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₂
    have h21_12 : A₂₁.1 * A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
      mul_mem_cornerSubmodule hP₂ hP₂ A₂₁.2 hA₁₂
    have h21_12_21 : A₂₁.1 * A₁₂ * A₂₁.1 ∈ TauCeti.cornerSubmodule ℂ P₂ P₁ :=
      mul_mem_cornerSubmodule hP₂ hP₁ h21_12 A₂₁.2
    have h12_21 : A₁₂ * A₂₁.1 ∈ TauCeti.cornerSubmodule ℂ P₁ P₁ :=
      mul_mem_cornerSubmodule hP₁ hP₁ hA₁₂ A₂₁.2
    have hsumW : (P₂ + A₂₁.1) * (W + (-A₂₁.1 * A₁₂ + A₁₂)) = W := by
      rw [mul_add, hprodW, add_mul P₂ A₂₁.1, mul_add P₂, mul_add A₂₁.1, neg_mul, mul_neg, mul_neg,
        ← mul_assoc P₂ A₂₁.1, hP₂A₂₁, hP₂A₁₂, ← mul_assoc A₂₁.1 A₂₁.1, hA₂₁sq, zero_mul, neg_zero]
      abel
    have hlie := map_lie_eq_lie_left_diff hφ hsumW hprodW
    have hlie_lhs : ⁅P₂ + A₂₁.1, -A₂₁.1 * A₁₂ + A₁₂⁆ =
        A₂₁.1 * A₁₂ + A₂₁.1 * A₁₂ * A₂₁.1 - A₁₂ - A₁₂ * A₂₁.1 := by
      rw [Ring.lie_def, add_mul P₂ A₂₁.1, mul_add P₂, mul_add A₂₁.1, neg_mul, mul_neg, mul_neg,
        ← mul_assoc P₂ A₂₁.1, hP₂A₂₁, hP₂A₁₂, ← mul_assoc A₂₁.1 A₂₁.1, hA₂₁sq, zero_mul, neg_zero,
        zero_add, add_zero, add_mul (-(A₂₁.1 * A₁₂)) A₁₂, mul_add _ P₂ A₂₁.1,
        mul_add A₁₂ P₂ A₂₁.1, neg_mul, neg_mul, mul_assoc _ _ P₂, mul_assoc _ _ A₂₁.1, hA₁₂P₂]
      abel
    rw [hlie_lhs, map_sub, map_sub, map_add] at hlie
    have hcomp := congrArg (fun T ↦ P₁ * T * P₂) hlie
    have hlhs_comp : P₁ * (φ (A₂₁.1 * A₁₂) + φ (A₂₁.1 * A₁₂ * A₂₁.1) - φ A₁₂ -
        φ (A₁₂ * A₂₁.1)) * P₂ = -φ A₁₂ := by
      have h1 : P₁ * φ (A₂₁.1 * A₁₂) * P₂ = 0 :=
        (claim_u11_commute_map_u22 hf₀ hPW hφ (self_mem_cornerSubmodule hP₁) h21_12).2.1
      have h2 : P₁ * φ (A₂₁.1 * A₁₂ * A₂₁.1) * P₂ = 0 :=
        claim_map_u21_corner hf₀ hPW hφ h21_12_21
      have h3 : P₁ * φ A₁₂ * P₂ = φ A₁₂ :=
        (TauCeti.mem_cornerSubmodule_iff ℂ hP₁ hP₂).mp (claim_map_u12_mem hf₀ hPW hφ hA₁₂)
      have h4 : P₁ * φ (A₁₂ * A₂₁.1) * P₂ = 0 :=
        (claim_u22_commute_map_u11 hf₀ hPW hφ h12_21 (self_mem_cornerSubmodule hP₂)).2.1
      rw [mul_sub P₁, mul_sub P₁, mul_add P₁, sub_mul _ _ P₂, sub_mul _ _ P₂, add_mul _ _ P₂,
        h1, h2, h3, h4]
      abel
    have hrhs_comp : P₁ * ⁅φ (P₂ + A₂₁.1), -A₂₁.1 * A₁₂ + A₁₂⁆ * P₂ =
        (P₁ * φ P₂ * A₁₂ - A₁₂ * φ P₂ * P₂) + (P₁ * φ A₂₁.1 * A₁₂ - A₁₂ * φ A₂₁.1 * P₂) := by
      let y : X →L[ℂ] X := -A₂₁.1 * A₁₂ + A₁₂
      have hleft_y : P₁ * y = A₁₂ := by
        simp only [y, mul_add, neg_mul, mul_neg, ← mul_assoc, hP₁A₂₁, zero_mul, neg_zero,
          zero_add, hP₁A₁₂]
      have hright_y : y * P₂ = -A₂₁.1 * A₁₂ + A₁₂ := by
        simp only [y, add_mul, neg_mul, TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ h21_12,
          hA₁₂P₂]
      have hP₂_21 : P₁ * φ P₂ * A₂₁.1 = 0 := by
        have h := (claim_u11_commute_map_u22 hf₀ hPW hφ (self_mem_cornerSubmodule hP₁)
          (self_mem_cornerSubmodule hP₂)).2.1
        calc
          P₁ * φ P₂ * A₂₁.1 = P₁ * φ P₂ * (P₂ * A₂₁.1) := by rw [hP₂A₂₁]
          _ = (P₁ * φ P₂ * P₂) * A₂₁.1 := by rw [← mul_assoc (P₁ * φ P₂) P₂ A₂₁.1]
          _ = 0 := by rw [h, zero_mul]
      have hA₂₁_21 : P₁ * φ A₂₁.1 * A₂₁.1 = 0 := by
        have h := claim_map_u21_corner hf₀ hPW hφ A₂₁.2
        calc
          P₁ * φ A₂₁.1 * A₂₁.1 = P₁ * φ A₂₁.1 * (P₂ * A₂₁.1) := by rw [hP₂A₂₁]
          _ = (P₁ * φ A₂₁.1 * P₂) * A₂₁.1 := by rw [← mul_assoc (P₁ * φ A₂₁.1) P₂ A₂₁.1]
          _ = 0 := by rw [h, zero_mul]
      calc
        P₁ * ⁅φ (P₂ + A₂₁.1), y⁆ * P₂ =
            P₁ * (φ (P₂ + A₂₁.1) * y - y * φ (P₂ + A₂₁.1)) * P₂ := by
          rw [Ring.lie_def]
        _ = P₁ * φ (P₂ + A₂₁.1) * (y * P₂) - (P₁ * y) * φ (P₂ + A₂₁.1) * P₂ := by
          rw [mul_sub P₁, sub_mul _ _ P₂]
          simp only [mul_assoc]
        _ = (P₁ * φ P₂ * (-A₂₁.1 * A₁₂ + A₁₂) + P₁ * φ A₂₁.1 * (-A₂₁.1 * A₁₂ + A₁₂)) -
            (A₁₂ * φ P₂ * P₂ + A₁₂ * φ A₂₁.1 * P₂) := by
          rw [hright_y, hleft_y, map_add, mul_add P₁, add_mul _ _ (-A₂₁.1 * A₁₂ + A₁₂),
            mul_add A₁₂, add_mul _ _ P₂]
        _ = (P₁ * φ P₂ * A₁₂ - A₁₂ * φ P₂ * P₂) +
            (P₁ * φ A₂₁.1 * A₁₂ - A₁₂ * φ A₂₁.1 * P₂) := by
          rw [mul_add, mul_add, neg_mul, mul_neg, mul_neg, ← mul_assoc (P₁ * φ P₂) A₂₁.1,
            ← mul_assoc (P₁ * φ A₂₁.1) A₂₁.1, hP₂_21, hA₂₁_21, zero_mul, neg_zero, zero_add]
          abel
    rw [hlhs_comp, hrhs_comp, claim_map_u12_eq hf₀ hPW hφ hA₁₂] at hcomp
    have hcancel : 0 = P₁ * φ A₂₁.1 * A₁₂ - A₁₂ * φ A₂₁.1 * P₂ := by
      have h := congrArg (· + (A₁₂ * φ P₂ * P₂ - P₁ * φ P₂ * A₁₂)) hcomp
      rw [neg_add_cancel] at h
      calc
        0 = P₁ * φ P₂ * A₁₂ - A₁₂ * φ P₂ * P₂ + (P₁ * φ A₂₁.1 * A₁₂ - A₁₂ * φ A₂₁.1 * P₂) +
            (A₁₂ * φ P₂ * P₂ - P₁ * φ P₂ * A₁₂) := h
        _ = P₁ * φ A₂₁.1 * A₁₂ - A₁₂ * φ A₂₁.1 * P₂ := by abel
    exact (sub_eq_zero.mp hcancel.symm)
  have hP₂φP₂ : P₂ * φ A₂₁.1 * P₂ = lam₃ A₂₁ • P₂ := by
    have hdiff_mem : lam₃ A₂₁ • P₂ - P₂ * φ A₂₁.1 * P₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
      Submodule.sub_mem _ (Submodule.smul_mem _ (lam₃ A₂₁) (self_mem_cornerSubmodule hP₂))
        (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ (φ A₂₁.1))
    have hann : ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂,
        A₁₂ * (lam₃ A₂₁ • P₂ - P₂ * φ A₂₁.1 * P₂) = 0 := by
      intro A₁₂ hA₁₂
      have hP₁A₁₂ : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
      have hA₁₂P₂ : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hA₁₂
      have hP₁_11 : P₁ * φ A₂₁.1 * P₁ = lam₃ A₂₁ • P₁ := smulRight_mul_mul_smulRight (φ A₂₁.1)
      have hleft : lam₃ A₂₁ • A₁₂ = A₁₂ * φ A₂₁.1 * P₂ := by
        calc
          lam₃ A₂₁ • A₁₂ = (lam₃ A₂₁ • P₁) * A₁₂ := by rw [Algebra.smul_mul_assoc, hP₁A₁₂]
          _ = P₁ * φ A₂₁.1 * (P₁ * A₁₂) := by rw [← hP₁_11, mul_assoc]
          _ = P₁ * φ A₂₁.1 * A₁₂ := by rw [hP₁A₁₂]
          _ = A₁₂ * φ A₂₁.1 * P₂ := hG16b A₁₂ hA₁₂
      rw [mul_sub A₁₂, Algebra.mul_smul_comm, hA₁₂P₂, ← mul_assoc A₁₂ (P₂ * φ A₂₁.1) P₂,
        ← mul_assoc A₁₂ P₂, hA₁₂P₂, ← hleft, sub_self]
    have hzero := eq_zero_of_mem_u22_forall_u12_mul_eq_zero hf₀ hdiff_mem hann
    exact (sub_eq_zero.mp hzero).symm
  have h12_zero : P₁ * φ A₂₁.1 * P₂ = 0 := claim_map_u21_corner hf₀ hPW hφ A₂₁.2
  have hP₁_term : P₁ * φ A₂₁.1 * P₁ = lam₃ A₂₁ • P₁ := smulRight_mul_mul_smulRight (φ A₂₁.1)
  have hdiff : φ A₂₁.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₃ A₂₁ : X →L[ℂ] X) =
      P₂ * φ A₂₁.1 * P₁ := by
    calc
      φ A₂₁.1 - (mkSpanOneHom (U := X →L[ℂ] X) lam₃ A₂₁ : X →L[ℂ] X) =
          P₁ * φ A₂₁.1 * P₁ + P₁ * φ A₂₁.1 * P₂ + P₂ * φ A₂₁.1 * P₁ + P₂ * φ A₂₁.1 * P₂ -
            lam₃ A₂₁ • (1 : X →L[ℂ] X) := by
        rw [coe_mkSpanOneHom]
        conv_lhs => rw [peirce_four_sum P₁ (φ A₂₁.1)]
      _ = lam₃ A₂₁ • P₁ + P₂ * φ A₂₁.1 * P₁ + lam₃ A₂₁ • P₂ - lam₃ A₂₁ • (P₁ + P₂) := by
        rw [hP₁_term, h12_zero, hP₂φP₂, add_zero, add_sub_cancel]
      _ = P₂ * φ A₂₁.1 * P₁ := by
        rw [smul_add]
        abel
  rw [hdiff]
  exact TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₁ (φ A₂₁.1)

/-- Under the rank-one Peirce hypotheses (`P₁ * W = 0`, `P₂ ≠ 0`), there exist `c : ℂ` and an
additive map `μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}` such that
`φ A - μ A = c • A` for all `A : X →L[ℂ] X`. -/
theorem claim_exists_scalar_sub_central
    {W : X →L[ℂ] X} {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hPW : f₀.smulRight x₀ * W = 0) (hP₂ : 1 - f₀.smulRight x₀ ≠ 0)
    {φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)} (hφ : IsLieCentralizableAt W φ) :
    ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
      ∀ A : X →L[ℂ] X, φ A - (μ A : X →L[ℂ] X) = c • A := by
  let P₁ : X →L[ℂ] X := f₀.smulRight x₀
  let P₂ : X →L[ℂ] X := 1 - P₁
  have hP₁ : IsIdempotentElem P₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂_idem : IsIdempotentElem P₂ := hP₁.one_sub
  have hP₂W : P₂ * W = W := one_sub_mul_eq_self_of_mul_eq_zero hPW
  obtain ⟨h₁, hh₁⟩ := claim_exists_central_u11 hf₀ hPW hP₂ hφ
  obtain ⟨h₂, hh₂⟩ := claim_exists_central_u22 hf₀ hPW hφ
  obtain ⟨h₃, hh₃⟩ := claim_exists_central_u21 hf₀ hPW hφ
  let c₁₁ : (X →L[ℂ] X) →+ TauCeti.cornerSubmodule ℂ P₁ P₁ :=
    { toFun := fun A ↦ ⟨P₁ * A * P₁, TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₁ A⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add, add_mul]) }
  let c₂₁ : (X →L[ℂ] X) →+ TauCeti.cornerSubmodule ℂ P₂ P₁ :=
    { toFun := fun A ↦ ⟨P₂ * A * P₁, TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₁ A⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add, add_mul]) }
  let c₂₂ : (X →L[ℂ] X) →+ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
    { toFun := fun A ↦ ⟨P₂ * A * P₂, TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ A⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b ↦ Subtype.ext (by simp [mul_add, add_mul]) }
  let μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
    (h₁.comp c₁₁ + h₃.comp c₂₁) + h₂.comp c₂₂
  let ψ : (X →L[ℂ] X) →+ (X →L[ℂ] X) :=
    { toFun := fun A ↦ φ A - (μ A : X →L[ℂ] X)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        simp only [map_add, Submodule.coe_add]
        abel }
  have hψ_def : ∀ A : X →L[ℂ] X, ψ A = φ A - (μ A : X →L[ℂ] X) := fun _ ↦ rfl
  have hφ_sub_ψ : ∀ A : X →L[ℂ] X, φ A - ψ A ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
    intro A
    rw [hψ_def, sub_sub_cancel]
    exact (μ A).2
  have hψ_11 : ∀ A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₁ P₁,
      ψ A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₁ P₁ := by
    intro A₁₁ hA₁₁
    have hc₁₁ : c₁₁ A₁₁ = ⟨A₁₁, hA₁₁⟩ :=
      Subtype.ext ((TauCeti.mem_cornerSubmodule_iff ℂ hP₁ hP₁).mp hA₁₁)
    have hc₂₁ : c₂₁ A₁₁ = 0 := Subtype.ext (by
      change P₂ * A₁₁ * P₁ = 0
      rw [one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₁, zero_mul])
    have hc₂₂ : c₂₂ A₁₁ = 0 := Subtype.ext (by
      change P₂ * A₁₁ * P₂ = 0
      rw [one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₁, zero_mul])
    have hμ_eq : μ A₁₁ = h₁ ⟨A₁₁, hA₁₁⟩ := by simp [μ, hc₁₁, hc₂₁, hc₂₂]
    rw [hψ_def, hμ_eq]
    exact hh₁ ⟨A₁₁, hA₁₁⟩
  have hψ_21 : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁,
      ψ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁ := by
    intro A₂₁ hA₂₁
    have hc₁₁ : c₁₁ A₂₁ = 0 := Subtype.ext (by
      change P₁ * A₂₁ * P₁ = 0
      rw [idem_mul_eq_zero_of_mem_left hP₁ hA₂₁, zero_mul])
    have hc₂₁ : c₂₁ A₂₁ = ⟨A₂₁, hA₂₁⟩ :=
      Subtype.ext ((TauCeti.mem_cornerSubmodule_iff ℂ hP₂_idem hP₁).mp hA₂₁)
    have hc₂₂ : c₂₂ A₂₁ = 0 := Subtype.ext (by
      change P₂ * A₂₁ * P₂ = 0
      rw [mul_assoc, mul_one_sub_eq_zero_of_mem_right hP₁ hA₂₁, mul_zero])
    have hμ_eq : μ A₂₁ = h₃ ⟨A₂₁, hA₂₁⟩ := by simp [μ, hc₁₁, hc₂₁, hc₂₂]
    rw [hψ_def, hμ_eq]
    exact hh₃ ⟨A₂₁, hA₂₁⟩
  have hψ_22 : ∀ A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂,
      ψ A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ := by
    intro A₂₂ hA₂₂
    have hc₁₁ : c₁₁ A₂₂ = 0 := Subtype.ext (by
      change P₁ * A₂₂ * P₁ = 0
      rw [idem_mul_eq_zero_of_mem_left hP₁ hA₂₂, zero_mul])
    have hc₂₁ : c₂₁ A₂₂ = 0 := Subtype.ext (by
      change P₂ * A₂₂ * P₁ = 0
      rw [mul_assoc, mul_idem_eq_zero_of_mem_right hP₁ hA₂₂, mul_zero])
    have hc₂₂ : c₂₂ A₂₂ = ⟨A₂₂, hA₂₂⟩ :=
      Subtype.ext ((TauCeti.mem_cornerSubmodule_iff ℂ hP₂_idem hP₂_idem).mp hA₂₂)
    have hμ_eq : μ A₂₂ = h₂ ⟨A₂₂, hA₂₂⟩ := by simp [μ, hc₁₁, hc₂₁, hc₂₂]
    rw [hψ_def, hμ_eq]
    exact hh₂ ⟨A₂₂, hA₂₂⟩
  have hψ_12 : ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂, ψ A₁₂ = φ A₁₂ := by
    intro A₁₂ hA₁₂
    have hc₁₁ : c₁₁ A₁₂ = 0 := Subtype.ext (by
      change P₁ * A₁₂ * P₁ = 0
      rw [mul_assoc, mul_idem_eq_zero_of_mem_right hP₁ hA₁₂, mul_zero])
    have hc₂₁ : c₂₁ A₁₂ = 0 := Subtype.ext (by
      change P₂ * A₁₂ * P₁ = 0
      rw [one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₂, zero_mul])
    have hc₂₂ : c₂₂ A₁₂ = 0 := Subtype.ext (by
      change P₂ * A₁₂ * P₂ = 0
      rw [one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₂, zero_mul])
    have hμ_eq : μ A₁₂ = 0 := by simp [μ, hc₁₁, hc₂₁, hc₂₂]
    rw [hψ_def, hμ_eq, ZeroMemClass.coe_zero, sub_zero]
  have hψP₁_mem := hψ_11 P₁ (self_mem_cornerSubmodule hP₁)
  have hψP₂_mem := hψ_22 P₂ (self_mem_cornerSubmodule hP₂_idem)
  have hG16bb : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁,
      ψ A₂₁ = ψ P₂ * A₂₁ ∧ ψ A₂₁ = A₂₁ * ψ P₁ := by
    intro A₂₁ hA₂₁
    have hA₂₁P₁ : A₂₁ * P₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁
    have hP₂A₂₁ : P₂ * A₂₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂_idem hA₂₁
    have hA₂₁W : A₂₁ * W = 0 := u21_mul_W_eq_zero hP₁ hPW hA₂₁
    have hA₂₁sq : A₂₁ * A₂₁ = 0 := mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hA₂₁ hA₂₁
    have hprodW : (P₂ - A₂₁) * W = W := by rw [sub_mul P₂ A₂₁ W, hP₂W, hA₂₁W, sub_zero]
    have hsumW : (P₂ - A₂₁) * (W + (A₂₁ + P₁)) = W := by
      rw [mul_add, hprodW, sub_mul P₂ A₂₁, mul_add P₂, mul_add A₂₁, hP₂A₂₁, hP₁.one_sub_mul_self,
        hA₂₁sq, hA₂₁P₁]
      abel
    have hzero_lie : ⁅P₂ - A₂₁, A₂₁ + P₁⁆ = 0 := by
      rw [lie_u22_sub_u21_add_idem hP₁ (self_mem_cornerSubmodule hP₂_idem) hA₂₁ hA₂₁, hP₂A₂₁,
        sub_self]
    have hlie_l : ⁅ψ P₂ - ψ A₂₁, A₂₁ + P₁⁆ = 0 := by
      have h := map_lie_eq_lie_left_diff hφ hsumW hprodW
      rw [hzero_lie, map_zero, ← lie_eq_of_sub_mem_span_one_left (hφ_sub_ψ _), map_sub] at h
      exact h.symm
    have hlie_r : ⁅P₂ + (-A₂₁), ψ P₁ + ψ A₂₁⁆ = 0 := by
      have h := map_lie_eq_lie_right_diff hφ hsumW hprodW
      rw [hzero_lie, map_zero, ← lie_eq_of_sub_mem_span_one_right (hφ_sub_ψ _), map_add] at h
      have h' : ⁅P₂ - A₂₁, ψ P₁ + ψ A₂₁⁆ = 0 := by
        simpa only [add_comm (ψ P₁) (ψ A₂₁)] using h.symm
      simpa only [sub_eq_add_neg] using h'
    have hψA₂₁_mem := hψ_21 A₂₁ hA₂₁
    have hl : ψ A₂₁ = ψ P₂ * A₂₁ := by
      rw [lie_u22_sub_u21_add_idem hP₁ hψP₂_mem hψA₂₁_mem hA₂₁] at hlie_l
      exact (sub_eq_zero.mp hlie_l).symm
    have hr : ψ A₂₁ = A₂₁ * ψ P₁ := by
      rw [lie_one_sub_add_u21_u11_add_u21 hP₁ (Submodule.neg_mem _ hA₂₁) hψP₁_mem hψA₂₁_mem,
        neg_mul, ← sub_eq_add_neg] at hlie_r
      exact sub_eq_zero.mp hlie_r
    exact ⟨hl, hr⟩
  let c : ℂ := f₀ (ψ P₁ x₀)
  have hψP₁ : ψ P₁ = c • P₁ := eq_smul_smulRight_of_mem_u11 hf₀ hψP₁_mem
  have hψP₂ : ψ P₂ = c • P₂ := by
    have hdiff_mem : ψ P₂ - c • P₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
      Submodule.sub_mem _ hψP₂_mem (Submodule.smul_mem _ c (self_mem_cornerSubmodule hP₂_idem))
    have hann : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁, (ψ P₂ - c • P₂) * A₂₁ = 0 := by
      intro A₂₁ hA₂₁
      have hA₂₁P₁ : A₂₁ * P₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁
      have hP₂A₂₁ : P₂ * A₂₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂_idem hA₂₁
      have h16 := hG16bb A₂₁ hA₂₁
      have heq : ψ P₂ * A₂₁ = c • A₂₁ := by
        rw [← h16.1, h16.2, hψP₁, Algebra.mul_smul_comm, hA₂₁P₁]
      rw [sub_mul _ _ A₂₁, heq, Algebra.smul_mul_assoc, hP₂A₂₁, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mem_u22_forall_mul_u21_eq_zero hf₀ hdiff_mem hann)
  have hψ_21_eq : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁, ψ A₂₁ = c • A₂₁ := by
    intro A₂₁ hA₂₁
    have hA₂₁P₁ : A₂₁ * P₁ = A₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hA₂₁
    rw [(hG16bb A₂₁ hA₂₁).2, hψP₁, Algebra.mul_smul_comm, hA₂₁P₁]
  have hψ_12_eq : ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ P₁ P₂, ψ A₁₂ = c • A₁₂ := by
    intro A₁₂ hA₁₂
    have hP₁A₁₂ : P₁ * A₁₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hA₁₂
    have hA₁₂P₂ : A₁₂ * P₂ = A₁₂ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂_idem hA₁₂
    have hP₁ψP₂ : P₁ * ψ P₂ = 0 := idem_mul_eq_zero_of_mem_left hP₁ hψP₂_mem
    have hP₁μP₂ : P₁ * φ P₂ * A₁₂ = A₁₂ * (μ P₂ : X →L[ℂ] X) * P₂ := by
      have hmem := hφ_sub_ψ P₂
      rcases Submodule.mem_span_singleton.mp hmem with ⟨z, hz⟩
      have hφP₂ : φ P₂ = ψ P₂ + z • (1 : X →L[ℂ] X) := by
        rw [hz]
        abel
      have hμP₂ : (μ P₂ : X →L[ℂ] X) = z • (1 : X →L[ℂ] X) := by
        rw [hz, hψ_def, sub_sub_cancel]
      rw [hφP₂, hμP₂, mul_add P₁, add_mul _ _ A₁₂, hP₁ψP₂, zero_mul, zero_add,
        Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, hP₁A₁₂, Algebra.mul_smul_comm,
        mul_one, Algebra.smul_mul_assoc, hA₁₂P₂]
    calc
      ψ A₁₂ = φ A₁₂ := hψ_12 A₁₂ hA₁₂
      _ = A₁₂ * φ P₂ * P₂ - P₁ * φ P₂ * A₁₂ := claim_map_u12_eq hf₀ hPW hφ hA₁₂
      _ = A₁₂ * (φ P₂ - (μ P₂ : X →L[ℂ] X)) * P₂ := by
        rw [hP₁μP₂, mul_sub A₁₂, sub_mul _ _ P₂]
      _ = A₁₂ * ψ P₂ * P₂ := by rw [← hψ_def P₂]
      _ = c • A₁₂ := by
        rw [hψP₂, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hA₁₂P₂, hA₁₂P₂]
  have hψ_22_unit : ∀ u : X →L[ℂ] X, IsCornerUnit P₂ u →
      ∀ B₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁, ψ (u * B₂₁) = ψ u * B₂₁ := by
    intro u hu B₂₁ hB₂₁
    rcases isCornerUnit_iff.mp hu with ⟨hu_mem, v, hv_mem, huv, -⟩
    have huB₂₁_mem : u * B₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁ :=
      mul_mem_cornerSubmodule hP₂_idem hP₁ hu_mem hB₂₁
    have hB₂₁P₁ : B₂₁ * P₁ = B₂₁ := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ hB₂₁
    have huP₁ : u * P₁ = 0 := mul_idem_eq_zero_of_mem_right hP₁ hu_mem
    have huB₂₁_P₁ : u * B₂₁ * P₁ = u * B₂₁ := by rw [mul_assoc, hB₂₁P₁]
    have huB₂₁_B₂₁ : u * B₂₁ * B₂₁ = 0 :=
      mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ huB₂₁_mem hB₂₁
    have huvW : u * (v * W) = W := by rw [← mul_assoc, huv, hP₂W]
    have huB₂₁_vW : u * B₂₁ * (v * W) = 0 := by
      have hv_P₁ : P₁ * (v * W) = 0 := by
        rw [← mul_assoc, idem_mul_eq_zero_of_mem_left hP₁ hv_mem, zero_mul]
      rw [← huB₂₁_P₁, mul_assoc (u * B₂₁) P₁, hv_P₁, mul_zero]
    have hprodW : (u - u * B₂₁) * (v * W) = W := by
      rw [sub_mul u, huvW, huB₂₁_vW, sub_zero]
    have hsumW : (u - u * B₂₁) * (v * W + (B₂₁ + P₁)) = W := by
      rw [mul_add, hprodW, sub_mul u, mul_add u, mul_add (u * B₂₁), huP₁, huB₂₁_B₂₁, huB₂₁_P₁]
      abel
    have hzero_lie : ⁅u - u * B₂₁, B₂₁ + P₁⁆ = 0 := by
      rw [lie_u22_sub_u21_add_idem hP₁ hu_mem huB₂₁_mem hB₂₁, sub_self]
    have hlie := map_lie_eq_lie_left_diff hφ hsumW hprodW
    rw [hzero_lie, map_zero, ← lie_eq_of_sub_mem_span_one_left (hφ_sub_ψ _), map_sub,
      lie_u22_sub_u21_add_idem hP₁ (hψ_22 u hu_mem) (hψ_21 _ huB₂₁_mem) hB₂₁] at hlie
    exact (sub_eq_zero.mp hlie.symm).symm
  have hψ_22_eq : ∀ A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂, ψ A₂₂ = c • A₂₂ := by
    intro A₂₂ hA₂₂
    have hdiff_mem : ψ A₂₂ - c • A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
      Submodule.sub_mem _ (hψ_22 A₂₂ hA₂₂) (Submodule.smul_mem _ c hA₂₂)
    have hann : ∀ B₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁, (ψ A₂₂ - c • A₂₂) * B₂₁ = 0 := by
      intro B₂₁ hB₂₁
      obtain ⟨u, v, hu, hv, rfl⟩ := exists_isCornerUnit_add_isCornerUnit hP₁ hA₂₂
      have hmul_ψ : ψ ((u + v) * B₂₁) = ψ (u + v) * B₂₁ := by
        rw [add_mul, map_add, hψ_22_unit u hu B₂₁ hB₂₁, hψ_22_unit v hv B₂₁ hB₂₁, map_add, add_mul]
      have hprod_mem : (u + v) * B₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁ :=
        mul_mem_cornerSubmodule hP₂_idem hP₁ hA₂₂ hB₂₁
      rw [sub_mul _ _ B₂₁, ← hmul_ψ, hψ_21_eq _ hprod_mem, Algebra.smul_mul_assoc, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mem_u22_forall_mul_u21_eq_zero hf₀ hdiff_mem hann)
  have hψ_11_eq : ∀ A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₁ P₁, ψ A₁₁ = c • A₁₁ := by
    intro A₁₁ hA₁₁
    have hdiff_mem : ψ A₁₁ - c • A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₁ P₁ :=
      Submodule.sub_mem _ (hψ_11 A₁₁ hA₁₁) (Submodule.smul_mem _ c hA₁₁)
    have hann : ∀ B₂₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁, B₂₁ * (ψ A₁₁ - c • A₁₁) = 0 := by
      intro B₂₁ hB₂₁
      have hB₂₁A₁₁_mem : B₂₁ * A₁₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₁ :=
        mul_mem_cornerSubmodule hP₂_idem hP₁ hB₂₁ hA₁₁
      have hP₂A₁₁ : P₂ * A₁₁ = 0 := one_sub_mul_eq_zero_of_mem_left hP₁ hA₁₁
      have hP₂_B₂₁A₁₁ : P₂ * (B₂₁ * A₁₁) = B₂₁ * A₁₁ :=
        TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂_idem hB₂₁A₁₁_mem
      have hB₂₁_B₂₁A₁₁ : B₂₁ * (B₂₁ * A₁₁) = 0 :=
        mul_eq_zero_of_mem_cornerSubmodule_one_sub_left hP₁ hB₂₁ hB₂₁A₁₁_mem
      have hB₂₁W : B₂₁ * W = 0 := u21_mul_W_eq_zero hP₁ hPW hB₂₁
      have hprodW : (P₂ + B₂₁) * W = W := by rw [add_mul, hP₂W, hB₂₁W, add_zero]
      have hsumW : (P₂ + B₂₁) * (W + (A₁₁ - B₂₁ * A₁₁)) = W := by
        rw [mul_add, hprodW, add_mul P₂ B₂₁, mul_sub P₂, mul_sub B₂₁, hP₂A₁₁, hP₂_B₂₁A₁₁,
          hB₂₁_B₂₁A₁₁]
        abel
      have hzero_lie : ⁅P₂ + B₂₁, A₁₁ - B₂₁ * A₁₁⁆ = 0 := by
        have h := lie_one_sub_add_u21_u11_add_u21 hP₁ hB₂₁ hA₁₁ (Submodule.neg_mem _ hB₂₁A₁₁_mem)
        rw [← sub_eq_add_neg, neg_add_cancel] at h
        exact h
      have hlie := map_lie_eq_lie_right_diff hφ hsumW hprodW
      rw [hzero_lie, map_zero, ← lie_eq_of_sub_mem_span_one_right (hφ_sub_ψ _), map_sub,
        sub_eq_add_neg] at hlie
      change 0 = ⁅(1 - P₁) + B₂₁, ψ A₁₁ + -ψ (B₂₁ * A₁₁)⁆ at hlie
      rw [lie_one_sub_add_u21_u11_add_u21 hP₁ hB₂₁ (hψ_11 A₁₁ hA₁₁)
        (Submodule.neg_mem _ (hψ_21 _ hB₂₁A₁₁_mem)), neg_add_eq_sub] at hlie
      have hmul_ψ : ψ (B₂₁ * A₁₁) = B₂₁ * ψ A₁₁ := (sub_eq_zero.mp hlie.symm).symm
      rw [mul_sub B₂₁, ← hmul_ψ, hψ_21_eq _ hB₂₁A₁₁_mem, Algebra.mul_smul_comm, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_mem_u11_forall_u21_mul_eq_zero hf₀ hP₂ hdiff_mem hann)
  refine ⟨c, μ, fun A ↦ ?_⟩
  rw [← hψ_def A]
  conv_lhs => rw [peirce_four_sum P₁ A]
  rw [map_add, map_add, map_add,
    hψ_11_eq _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₁ A),
    hψ_12_eq _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₁ P₂ A),
    hψ_21_eq _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₁ A),
    hψ_22_eq _ (TauCeti.mul_mul_mem_cornerSubmodule ℂ P₂ P₂ A)]
  rw [← smul_add, ← smul_add, ← smul_add, ← peirce_four_sum P₁ A]

end PeirceClaims

/-! ### Main characterization theorem and corollaries -/

section MainResults

/-- Characterization of additive Lie centralizable mappings at a bounded linear operator `W` with
non-dense range on a complex Banach space `X`: `φ` satisfies condition `(L_W)` if and only if
`φ A = c • A + μ A` for a scalar `c : ℂ` and an additive map `μ` valued in `ℂ • 1` that
vanishes on commutators `⁅A, B⁆` whenever `A * B = W`. -/
theorem isLieCentralizableAt_iff_of_closure_range_ne_univ
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {W : X →L[ℂ] X} (hW : closure (Set.range W) ≠ Set.univ)
    (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt W φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = W → μ ⁅A, B⁆ = 0 := by
  constructor
  · intro hφ
    obtain ⟨x₀, f₀, -, hf₀, hPW⟩ := exists_dual_smulRight_mul_eq_zero_of_closure_range_ne_univ hW
    by_cases hP₂ : 1 - f₀.smulRight x₀ = 0
    · let μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)} :=
        { toFun := fun A ↦ ⟨φ A, Submodule.mem_span_singleton.mpr
            ⟨f₀ (φ A x₀), (eq_smul_one_of_one_sub_smulRight_eq_zero hP₂ (φ A)).symm⟩⟩
          map_zero' := Subtype.ext (map_zero φ)
          map_add' := fun a b ↦ Subtype.ext (map_add φ a b) }
      have hφ_eq : ∀ A : X →L[ℂ] X, φ A = (0 : ℂ) • A + (μ A : X →L[ℂ] X) := fun A ↦ by
        simp [μ]
      refine ⟨0, μ, hφ_eq, fun A B hab ↦ ?_⟩
      exact central_apply_lie_eq_zero_of_isLieCentralizableAt hφ 0 μ hφ_eq hab
    · obtain ⟨c, μ, hψ⟩ := claim_exists_scalar_sub_central hf₀ hPW hP₂ hφ
      have hφ_eq : ∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X) := fun A ↦ by
        rw [← hψ A]
        abel
      refine ⟨c, μ, hφ_eq, fun A B hab ↦ ?_⟩
      exact central_apply_lie_eq_zero_of_isLieCentralizableAt hφ c μ hφ_eq hab
  · rintro ⟨c, μ, hφ_eq, hμ⟩
    exact isLieCentralizableAt_of_eq_smul_add_central c μ hφ_eq hμ

/-- Characterization of additive Lie centralizable mappings at `0` on the bounded operator algebra
`X →L[ℂ] X` of a complex Banach space `X`. -/
theorem isLieCentralizableAt_zero_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt (0 : X →L[ℂ] X) φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = 0 → μ ⁅A, B⁆ = 0 := by
  by_cases hX : Nontrivial X
  · have hzero_ne_one : (0 : X →L[ℂ] X) ≠ 1 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      intro h
      have hx' := DFunLike.congr_fun h x
      exact hx hx'.symm
    exact isLieCentralizableAt_iff_of_closure_range_ne_univ
      (closure_range_ne_univ_of_isIdempotentElem_ne_one IsIdempotentElem.zero hzero_ne_one) φ
  · rw [not_nontrivial_iff_subsingleton] at hX
    constructor
    · intro _
      refine ⟨0, 0, fun A ↦ ?_, fun _ _ _ ↦ rfl⟩
      ext x
      exact Subsingleton.elim _ _
    · rintro ⟨c, μ, hφ_eq, hμ⟩
      exact isLieCentralizableAt_of_eq_smul_add_central c μ hφ_eq hμ

/-- Characterization of additive Lie centralizable mappings at a non-trivial idempotent operator `P`
on the bounded operator algebra `X →L[ℂ] X` of a complex Banach space `X`. -/
theorem isLieCentralizableAt_of_isNontrivialIdempotent_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {P : X →L[ℂ] X} (hP : IsNontrivialIdempotent P)
    (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt P φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = P → μ ⁅A, B⁆ = 0 := by
  rcases isNontrivialIdempotent_iff.mp hP with ⟨hP_idem, -, hP_ne_one⟩
  exact isLieCentralizableAt_iff_of_closure_range_ne_univ
    (closure_range_ne_univ_of_isIdempotentElem_ne_one hP_idem hP_ne_one) φ

end MainResults

end Papers.arxiv_2502_01213

end
