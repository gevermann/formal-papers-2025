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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Rank-One Peirce Decomposition and Operator Primality Tools

This module develops the functional-analytic and algebraic infrastructure for the rank-one Peirce
decomposition of the bounded operator algebra `X →L[ℂ] X` on a complex normed space `X`, proved in
standard Lean axioms.

Given a bounded linear operator `W : X →L[ℂ] X` whose range is not dense in `X`, Hahn–Banach
separation on the quotient by the closure of `Set.range W` produces a nonzero vector `x₀ : X` and
continuous linear functional `f₀ : StrongDual ℂ X` with `f₀ x₀ = 1` such that the rank-one
idempotent `P₁ = f₀.smulRight x₀` annihilates `W` on the left (`P₁ * W = 0`). Writing
`P₂ = 1 - P₁`, we establish:

1. Complementary idempotent algebra, four-corner Peirce decomposition, and corner multiplication
   and orthogonality properties on `TauCeti.cornerSubmodule ℂ`.
2. Rank-one corner structure `U₁₁ = ℂ • P₁` and the dimension-at-most-one dichotomy distinguishing
   `X →L[ℂ] X = ℂ • 1` from `P₂ ≠ 0`.
3. Corner units `IsCornerUnit` in `U₂₂ = P₂ U P₂`, Neumann-series invertibility of
   `(n : ℂ) • P₂ - a` for `‖a‖ < n` in a complete normed algebra, and decomposition of every
   element of `U₂₂` as a sum of two corner units.
4. Triviality of the center of `U₂₂` (`Z(U₂₂) = ℂ • P₂`), triviality of the center of
   `X →L[ℂ] X`, and corner primality/annihilation lemmas on `X →L[ℂ] X`.

## Main declarations

* `Papers.arxiv_2502_01213.exists_dual_smulRight_mul_eq_zero_of_closure_range_ne_univ`:
  Hahn–Banach construction of `x₀ ≠ 0` and `f₀ : StrongDual ℂ X` with `f₀ x₀ = 1` and
  `f₀.smulRight x₀ * W = 0` when `closure (Set.range W) ≠ Set.univ`.
* `Papers.arxiv_2502_01213.closure_range_ne_univ_of_isIdempotentElem_ne_one`: every idempotent
  bounded operator `P ≠ 1` has non-dense range.
* `Papers.arxiv_2502_01213.vec_ne_zero_of_dual_apply_eq_one`,
  `Papers.arxiv_2502_01213.smulRight_ne_zero_of_apply_eq_one`,
  `Papers.arxiv_2502_01213.isIdempotentElem_smulRight_of_apply_eq_one`,
  `Papers.arxiv_2502_01213.isIdempotentElem_one_sub_smulRight_of_apply_eq_one`: basic properties
  of the rank-one idempotent `P₁ = f₀.smulRight x₀` and its complement `P₂ = 1 - P₁`.
* `Papers.arxiv_2502_01213.peirce_four_sum`,
  `Papers.arxiv_2502_01213.self_mem_cornerSubmodule`,
  `Papers.arxiv_2502_01213.mul_mem_cornerSubmodule`,
  `Papers.arxiv_2502_01213.mul_eq_zero_of_mem_cornerSubmodule_one_sub_left`,
  `Papers.arxiv_2502_01213.mul_eq_zero_of_mem_cornerSubmodule_one_sub_right`,
  `Papers.arxiv_2502_01213.mul_mul_one_sub_eq_zero_of_commute`,
  `Papers.arxiv_2502_01213.one_sub_mul_mul_eq_zero_of_commute`: Peirce four-corner decomposition
  and corner multiplication/orthogonality lemmas.
* `Papers.arxiv_2502_01213.smul_right_inj_of_ne_zero`,
  `Papers.arxiv_2502_01213.smulRight_mul_mul_smulRight`,
  `Papers.arxiv_2502_01213.eq_smul_smulRight_of_mem_u11`,
  `Papers.arxiv_2502_01213.eq_smul_one_of_one_sub_smulRight_eq_zero`,
  `Papers.arxiv_2502_01213.forall_mem_span_one_or_exists_dual_smulRight_ne`: one-dimensionality of
  `U₁₁` and the low-dimensional dichotomy on `X →L[ℂ] X`.
* `Papers.arxiv_2502_01213.IsCornerUnit`,
  `Papers.arxiv_2502_01213.isCornerUnit_def`,
  `Papers.arxiv_2502_01213.isCornerUnit_iff`,
  `Papers.arxiv_2502_01213.IsCornerUnit.mem`,
  `Papers.arxiv_2502_01213.isCornerUnit_self`,
  `Papers.arxiv_2502_01213.IsCornerUnit.neg`,
  `Papers.arxiv_2502_01213.IsCornerUnit.smul_of_ne_zero`,
  `Papers.arxiv_2502_01213.isCornerUnit_natCast_smul_sub_of_norm_lt`,
  `Papers.arxiv_2502_01213.exists_isCornerUnit_add_isCornerUnit`: invertibility in `U₂₂` and
  sum-of-two-units decomposition.
* `Papers.arxiv_2502_01213.exists_eq_smul_of_mem_u22_commute`,
  `Papers.arxiv_2502_01213.eq_zero_of_mem_u22_forall_u12_mul_eq_zero`,
  `Papers.arxiv_2502_01213.eq_zero_of_mem_u22_forall_mul_u21_eq_zero`,
  `Papers.arxiv_2502_01213.eq_zero_of_mem_u11_forall_u21_mul_eq_zero`,
  `Papers.arxiv_2502_01213.center_continuousLinearMap_eq_bot`: center of `U₂₂`, corner
  annihilation/primality lemmas, and center of `X →L[ℂ] X`.

## Source correspondence

* Section 2 Peirce setup (`main.tex:116–126`):
  `forall_mem_span_one_or_exists_dual_smulRight_ne`,
  `exists_dual_smulRight_mul_eq_zero_of_closure_range_ne_univ`,
  `peirce_four_sum`, `eq_smul_smulRight_of_mem_u11`.
* Section 2 corner invertibility (`main.tex:137, 147, 179, 408`):
  `IsCornerUnit`, `isCornerUnit_natCast_smul_sub_of_norm_lt`,
  `exists_isCornerUnit_add_isCornerUnit`.
* `\label{l25}` (`main.tex:250–261`): `exists_eq_smul_of_mem_u22_commute`.
* `\label{l27}` (`main.tex:314–320`): `eq_zero_of_mem_u22_forall_u12_mul_eq_zero`.
* `\label{l28}` (`main.tex:374–380, 408–414, 427–430`):
  `eq_zero_of_mem_u22_forall_mul_u21_eq_zero`, `eq_zero_of_mem_u11_forall_u21_mul_eq_zero`.
* `\label{idempotent}` (`main.tex:467–469`): `closure_range_ne_univ_of_isIdempotentElem_ne_one`.
* Section 3 center of `B(X)` (`main.tex:496`): `center_continuousLinearMap_eq_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01213

/-! ### Hahn–Banach separation for non-dense operator ranges -/

section HahnBanach

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If a bounded linear operator `W` on a complex normed space `X` does not have dense range, then
there exist a nonzero vector `x₀ : X` and a continuous linear functional `f₀ : StrongDual ℂ X`
such that `f₀ x₀ = 1` and the rank-one operator `f₀.smulRight x₀` satisfies
`f₀.smulRight x₀ * W = 0`. -/
theorem exists_dual_smulRight_mul_eq_zero_of_closure_range_ne_univ {W : X →L[ℂ] X}
    (hW : closure (Set.range W) ≠ Set.univ) :
    ∃ (x₀ : X) (f₀ : StrongDual ℂ X), x₀ ≠ 0 ∧ f₀ x₀ = 1 ∧ f₀.smulRight x₀ * W = 0 := by
  let M : Submodule ℂ X := (LinearMap.range (W : X →ₗ[ℂ] X)).topologicalClosure
  have hM_coe : (M : Set X) = closure (Set.range W) := by
    rw [Submodule.topologicalClosure_coe, LinearMap.coe_range]
    rfl
  have hM_closed : IsClosed (M : Set X) := hM_coe ▸ isClosed_closure
  obtain ⟨x₀, hx₀_cl⟩ : ∃ x₀ : X, x₀ ∉ closure (Set.range W) := by
    by_contra! hall
    exact hW (Set.eq_univ_of_forall hall)
  have hx₀M : x₀ ∉ M := fun h ↦ hx₀_cl (hM_coe ▸ h)
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx₀M (h ▸ M.zero_mem)
  have hq_ne : M.mkQL x₀ ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
    exact hx₀M
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hq_ne
  refine ⟨x₀, g.comp M.mkQL, hx₀_ne, hg, ?_⟩
  ext x
  have hWx : W x ∈ M := Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  have hqWx : M.mkQL (W x) = 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hWx
  simp [hqWx]

/-- Any idempotent bounded linear operator `P ≠ 1` on a complex normed space `X` has non-dense
range. -/
theorem closure_range_ne_univ_of_isIdempotentElem_ne_one {P : X →L[ℂ] X}
    (hP : IsIdempotentElem P) (hP1 : P ≠ 1) :
    closure (Set.range P) ≠ Set.univ := by
  intro hcl
  apply hP1
  have hsub : closure (Set.range P) ⊆ {x : X | P x = x} := by
    refine closure_minimal ?_ (isClosed_eq P.continuous continuous_id)
    rintro _ ⟨y, rfl⟩
    change (P * P) y = P y
    rw [hP.eq]
  ext x
  exact hsub (hcl ▸ Set.mem_univ x)

end HahnBanach

/-! ### Complementary idempotents and four-corner Peirce algebra -/

section PeirceAlgebra

/-- Every element `a` of a unital ring decomposes as the sum of its four Peirce components with
respect to `P₁` and `1 - P₁`. -/
theorem peirce_four_sum {U : Type*} [Ring U] (P₁ a : U) :
    a = P₁ * a * P₁ + P₁ * a * (1 - P₁) + (1 - P₁) * a * P₁ + (1 - P₁) * a * (1 - P₁) := by
  have h₁ : P₁ * a * P₁ + P₁ * a * (1 - P₁) = P₁ * a := by
    rw [← mul_add, add_sub_cancel, mul_one]
  have h₂ : (1 - P₁) * a * P₁ + (1 - P₁) * a * (1 - P₁) = (1 - P₁) * a := by
    rw [← mul_add, add_sub_cancel, mul_one]
  rw [add_assoc (P₁ * a * P₁ + P₁ * a * (1 - P₁)), h₁, h₂, ← add_mul, add_sub_cancel, one_mul]

section AlgebraCorner

variable {U : Type*} [Ring U] [Algebra ℂ U]

/-- An idempotent `e` belongs to its own Peirce corner `e U e`. -/
theorem self_mem_cornerSubmodule {e : U} (he : IsIdempotentElem e) :
    e ∈ TauCeti.cornerSubmodule ℂ e e :=
  (TauCeti.mem_cornerSubmodule_iff ℂ he he).mpr (by rw [he.eq, he.eq])

/-- For idempotents `e` and `g`, multiplication maps `e U f × f U g` into `e U g`. -/
theorem mul_mem_cornerSubmodule {e f g a b : U}
    (he : IsIdempotentElem e) (hg : IsIdempotentElem g)
    (ha : a ∈ TauCeti.cornerSubmodule ℂ e f)
    (hb : b ∈ TauCeti.cornerSubmodule ℂ f g) :
    a * b ∈ TauCeti.cornerSubmodule ℂ e g := by
  rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule he ha,
    ← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hg hb]
  simpa only [mul_assoc] using TauCeti.mul_mul_mem_cornerSubmodule ℂ e g (a * b)

/-- The product of an element of `e U P₁` and an element of `(1 - P₁) U g` vanishes when `P₁` is
idempotent. -/
theorem mul_eq_zero_of_mem_cornerSubmodule_one_sub_left {P₁ e g a b : U}
    (hP₁ : IsIdempotentElem P₁)
    (ha : a ∈ TauCeti.cornerSubmodule ℂ e P₁)
    (hb : b ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) g) :
    a * b = 0 := by
  rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁ ha,
    ← TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁.one_sub hb,
    mul_assoc a P₁, ← mul_assoc P₁ (1 - P₁) b, hP₁.mul_one_sub_self, zero_mul, mul_zero]

/-- The product of an element of `e U (1 - P₁)` and an element of `P₁ U g` vanishes when `P₁` is
idempotent. -/
theorem mul_eq_zero_of_mem_cornerSubmodule_one_sub_right {P₁ e g a b : U}
    (hP₁ : IsIdempotentElem P₁)
    (ha : a ∈ TauCeti.cornerSubmodule ℂ e (1 - P₁))
    (hb : b ∈ TauCeti.cornerSubmodule ℂ P₁ g) :
    a * b = 0 := by
  rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₁.one_sub ha,
    ← TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₁ hb,
    mul_assoc a (1 - P₁), ← mul_assoc (1 - P₁) P₁ b, hP₁.one_sub_mul_self, zero_mul, mul_zero]

end AlgebraCorner

/-- If `P₁` is idempotent and commutes with `x`, then the `(1, 2)`-Peirce component
`P₁ * x * (1 - P₁)` vanishes. -/
theorem mul_mul_one_sub_eq_zero_of_commute {U : Type*} [Ring U] {P₁ x : U}
    (hP₁ : IsIdempotentElem P₁) (h : Commute P₁ x) :
    P₁ * x * (1 - P₁) = 0 := by
  rw [h.eq, mul_assoc, hP₁.mul_one_sub_self, mul_zero]

/-- If `P₁` is idempotent and commutes with `x`, then the `(2, 1)`-Peirce component
`(1 - P₁) * x * P₁` vanishes. -/
theorem one_sub_mul_mul_eq_zero_of_commute {U : Type*} [Ring U] {P₁ x : U}
    (hP₁ : IsIdempotentElem P₁) (h : Commute P₁ x) :
    (1 - P₁) * x * P₁ = 0 := by
  rw [mul_assoc, ← h.eq, ← mul_assoc, hP₁.one_sub_mul_self, zero_mul]

end PeirceAlgebra

/-! ### Rank-one idempotent `P₁ = f₀.smulRight x₀` and low-dimensional dichotomy -/

section RankOnePeirce

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `f₀ x₀ = 1` for `f₀ : StrongDual ℂ X`, then `x₀ ≠ 0`. -/
theorem vec_ne_zero_of_dual_apply_eq_one {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1) :
    x₀ ≠ 0 := by
  rintro rfl
  simp at hf₀

/-- If `f₀ x₀ = 1`, then the rank-one operator `f₀.smulRight x₀` is nonzero. -/
theorem smulRight_ne_zero_of_apply_eq_one {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1) :
    f₀.smulRight x₀ ≠ 0 := by
  intro h
  have hx₀ := DFunLike.congr_fun h x₀
  simp [hf₀, vec_ne_zero_of_dual_apply_eq_one hf₀] at hx₀

/-- If `f₀ x₀ = 1`, then the rank-one operator `f₀.smulRight x₀` is idempotent. -/
theorem isIdempotentElem_smulRight_of_apply_eq_one {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) :
    IsIdempotentElem (f₀.smulRight x₀) := by
  rw [IsIdempotentElem]
  ext x
  simp [hf₀]

/-- If `f₀ x₀ = 1`, then the complementary projection `1 - f₀.smulRight x₀` is idempotent. -/
theorem isIdempotentElem_one_sub_smulRight_of_apply_eq_one {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) :
    IsIdempotentElem (1 - f₀.smulRight x₀) :=
  (isIdempotentElem_smulRight_of_apply_eq_one hf₀).one_sub

/-- Scalar multiples of a nonzero bounded operator on a complex normed space have unique scalar
coefficients. -/
theorem smul_right_inj_of_ne_zero {T : X →L[ℂ] X} (hT : T ≠ 0) {c₁ c₂ : ℂ} :
    c₁ • T = c₂ • T ↔ c₁ = c₂ :=
  (smul_left_injective ℂ hT).eq_iff

/-- Compressing any bounded operator `A` on both sides by `f₀.smulRight x₀` yields the scalar
multiple `f₀ (A x₀) • f₀.smulRight x₀`. -/
theorem smulRight_mul_mul_smulRight {x₀ : X} {f₀ : StrongDual ℂ X} (A : X →L[ℂ] X) :
    f₀.smulRight x₀ * A * f₀.smulRight x₀ = f₀ (A x₀) • f₀.smulRight x₀ := by
  ext x
  simp [smul_comm (f₀ x)]

/-- When `f₀ x₀ = 1`, every operator `A₁₁` in the `(1, 1)`-Peirce corner of `f₀.smulRight x₀` is
equal to `f₀ (A₁₁ x₀) • f₀.smulRight x₀`. -/
theorem eq_smul_smulRight_of_mem_u11 {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    {A₁₁ : X →L[ℂ] X}
    (hA : A₁₁ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀)) :
    A₁₁ = f₀ (A₁₁ x₀) • f₀.smulRight x₀ := by
  have hP₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  conv_lhs => rw [← (TauCeti.mem_cornerSubmodule_iff ℂ hP₁ hP₁).mp hA]
  exact smulRight_mul_mul_smulRight A₁₁

/-- If the complementary projection `1 - f₀.smulRight x₀` vanishes, then every bounded operator
`A : X →L[ℂ] X` is the scalar multiple `f₀ (A x₀) • 1`. -/
theorem eq_smul_one_of_one_sub_smulRight_eq_zero {x₀ : X} {f₀ : StrongDual ℂ X}
    (hP₂ : 1 - f₀.smulRight x₀ = 0) (A : X →L[ℂ] X) :
    A = f₀ (A x₀) • (1 : X →L[ℂ] X) := by
  have hP₁ : f₀.smulRight x₀ = 1 := (sub_eq_zero.mp hP₂).symm
  have hvec : ∀ y : X, f₀ y • x₀ = y := fun y ↦ DFunLike.congr_fun hP₁ y
  ext x
  calc
    A x = A (f₀ x • x₀) := by rw [hvec x]
    _ = f₀ x • A x₀ := map_smul A (f₀ x) x₀
    _ = f₀ x • (f₀ (A x₀) • x₀) := by rw [hvec (A x₀)]
    _ = f₀ (A x₀) • (f₀ x • x₀) := smul_comm (f₀ x) (f₀ (A x₀)) x₀
    _ = (f₀ (A x₀) • (1 : X →L[ℂ] X)) x := by simp [hvec x]

/-- Dichotomy for `X →L[ℂ] X` on any complex normed space `X`: either every bounded operator is a
scalar multiple of `1` (when `dim_ℂ X ≤ 1`), or there exist `x₀ : X` and `f₀ : StrongDual ℂ X`
with `f₀ x₀ = 1` and nontrivial complementary idempotent `1 - f₀.smulRight x₀ ≠ 0`. -/
theorem forall_mem_span_one_or_exists_dual_smulRight_ne :
    (∀ A : X →L[ℂ] X, A ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)}) ∨
      ∃ (x₀ : X) (f₀ : StrongDual ℂ X), f₀ x₀ = 1 ∧ 1 - f₀.smulRight x₀ ≠ 0 := by
  by_cases hX : Nontrivial X
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
    obtain ⟨f₀, hf₀⟩ := SeparatingDual.exists_eq_one (R := ℂ) hx₀
    by_cases hP₂ : 1 - f₀.smulRight x₀ = 0
    · refine Or.inl fun A ↦ Submodule.mem_span_singleton.mpr ?_
      exact ⟨f₀ (A x₀), (eq_smul_one_of_one_sub_smulRight_eq_zero hP₂ A).symm⟩
    · exact Or.inr ⟨x₀, f₀, hf₀, hP₂⟩
  · rw [not_nontrivial_iff_subsingleton] at hX
    refine Or.inl fun A ↦ ?_
    have hA : A = 0 := by
      ext x
      exact Subsingleton.elim _ _
    rw [hA]
    exact Submodule.zero_mem _

end RankOnePeirce

/-! ### Corner invertibility and unit decomposition in `U₂₂` -/

section CornerUnits

section Ring

variable {U : Type*} [Ring U] [Algebra ℂ U]

/-- An element `a` of a `ℂ`-algebra `U` is a corner unit in `e U e` if `a` belongs to the corner
submodule `e U e` and admits a two-sided inverse `b` in `e U e` satisfying `a * b = e` and
`b * a = e`. -/
def IsCornerUnit (e a : U) : Prop :=
  a ∈ TauCeti.cornerSubmodule ℂ e e ∧
    ∃ b ∈ TauCeti.cornerSubmodule ℂ e e, a * b = e ∧ b * a = e

/-- Definitional unfolding equation for `IsCornerUnit`. -/
theorem isCornerUnit_def (e a : U) :
    IsCornerUnit e a =
      (a ∈ TauCeti.cornerSubmodule ℂ e e ∧
        ∃ b ∈ TauCeti.cornerSubmodule ℂ e e, a * b = e ∧ b * a = e) :=
  (rfl)

@[simp, grind =]
theorem isCornerUnit_iff {e a : U} :
    IsCornerUnit e a ↔
      a ∈ TauCeti.cornerSubmodule ℂ e e ∧
        ∃ b ∈ TauCeti.cornerSubmodule ℂ e e, a * b = e ∧ b * a = e :=
  (Iff.rfl)

/-- Every corner unit in `e U e` belongs to `e U e`. -/
theorem IsCornerUnit.mem {e a : U} (ha : IsCornerUnit e a) :
    a ∈ TauCeti.cornerSubmodule ℂ e e :=
  ha.1

/-- An idempotent `e` is the identity corner unit of `e U e`. -/
theorem isCornerUnit_self {e : U} (he : IsIdempotentElem e) : IsCornerUnit e e :=
  ⟨self_mem_cornerSubmodule he, e, self_mem_cornerSubmodule he, he.eq, he.eq⟩

/-- Negation preserves corner units in `e U e`. -/
theorem IsCornerUnit.neg {e a : U} (ha : IsCornerUnit e a) : IsCornerUnit e (-a) := by
  rcases ha with ⟨ha_mem, b, hb_mem, hab, hba⟩
  exact ⟨Submodule.neg_mem _ ha_mem, -b, Submodule.neg_mem _ hb_mem,
    by rw [neg_mul_neg, hab], by rw [neg_mul_neg, hba]⟩

/-- Scaling by a nonzero complex number preserves corner units in `e U e`. -/
theorem IsCornerUnit.smul_of_ne_zero {e a : U} (ha : IsCornerUnit e a) {c : ℂ} (hc : c ≠ 0) :
    IsCornerUnit e (c • a) := by
  rcases ha with ⟨ha_mem, b, hb_mem, hab, hba⟩
  refine ⟨Submodule.smul_mem _ c ha_mem, c⁻¹ • b, Submodule.smul_mem _ c⁻¹ hb_mem, ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, hab]
  · rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, hba]

end Ring

section BanachCorner

variable {U : Type*} [NormedRing U] [NormedAlgebra ℂ U] [CompleteSpace U]

/-- In a complete complex normed algebra `U` with idempotent `P₁`, for any `a` in the `(2, 2)`
corner `(1 - P₁) U (1 - P₁)` and any `n : ℕ` with `‖a‖ < n`, the element
`(n : ℂ) • (1 - P₁) - a` is a corner unit in `(1 - P₁) U (1 - P₁)`. -/
theorem isCornerUnit_natCast_smul_sub_of_norm_lt {P₁ : U} (hP₁ : IsIdempotentElem P₁) {a : U}
    (ha : a ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) (1 - P₁)) {n : ℕ} (hn : ‖a‖ < (n : ℝ)) :
    IsCornerUnit (1 - P₁) ((n : ℂ) • (1 - P₁) - a) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := (norm_nonneg a).trans_lt hn
  have hnR0 : (n : ℝ) ≠ 0 := hnpos.ne'
  have hnC0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnR0
  let P₂ : U := 1 - P₁
  have hP₂ : IsIdempotentElem P₂ := hP₁.one_sub
  let z : U := (n : ℂ)⁻¹ • a
  have hz_norm : ‖z‖ < 1 := by
    calc
      ‖z‖ ≤ ‖(n : ℂ)⁻¹‖ * ‖a‖ := norm_smul_le (n : ℂ)⁻¹ a
      _ = (n : ℝ)⁻¹ * ‖a‖ := by rw [norm_inv, Complex.norm_natCast]
      _ < (n : ℝ)⁻¹ * (n : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hnR0
  have hz_mem : z ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ := Submodule.smul_mem _ (n : ℂ)⁻¹ ha
  have hP₁z : P₁ * z = 0 := by
    rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂ hz_mem, ← mul_assoc,
      hP₁.mul_one_sub_self, zero_mul]
  have hzP₁ : z * P₁ = 0 := by
    rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂ hz_mem, mul_assoc,
      hP₁.one_sub_mul_self, mul_zero]
  let u : Uˣ := Units.oneSub z hz_norm
  let w : U := ↑u⁻¹
  have huw : (1 - z) * w = 1 := u.val_inv
  have hwu : w * (1 - z) = 1 := u.inv_val
  have hP₁_one_sub_z : P₁ * (1 - z) = P₁ := by rw [mul_sub, mul_one, hP₁z, sub_zero]
  have hone_sub_z_P₁ : (1 - z) * P₁ = P₁ := by rw [sub_mul, one_mul, hzP₁, sub_zero]
  have hP₁w : P₁ * w = P₁ := by
    calc
      P₁ * w = P₁ * (1 - z) * w := by rw [hP₁_one_sub_z]
      _ = P₁ * ((1 - z) * w) := mul_assoc P₁ (1 - z) w
      _ = P₁ := by rw [huw, mul_one]
  have hwP₁ : w * P₁ = P₁ := by
    calc
      w * P₁ = w * ((1 - z) * P₁) := by rw [hone_sub_z_P₁]
      _ = w * (1 - z) * P₁ := (mul_assoc w (1 - z) P₁).symm
      _ = P₁ := by rw [hwu, one_mul]
  have hv_mem : w - P₁ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ := by
    rw [TauCeti.mem_cornerSubmodule_iff ℂ hP₂ hP₂]
    have hleft : P₂ * (w - P₁) = w - P₁ := by
      dsimp only [P₂]
      rw [sub_mul, one_mul, mul_sub, hP₁w, hP₁.eq, sub_self, sub_zero]
    rw [hleft, mul_sub, mul_one, sub_mul, hwP₁, hP₁.eq, sub_self, sub_zero]
  have hP₂z_eq : P₂ - z = 1 - z - P₁ := sub_right_comm 1 P₁ z
  have hmul₁ : (P₂ - z) * (w - P₁) = P₂ := by
    rw [hP₂z_eq, sub_mul, mul_sub, mul_sub, huw, hone_sub_z_P₁, hP₁w, hP₁.eq, sub_self, sub_zero]
  have hmul₂ : (w - P₁) * (P₂ - z) = P₂ := by
    rw [hP₂z_eq, mul_sub, sub_mul, sub_mul, hwu, hP₁_one_sub_z, hwP₁, hP₁.eq, sub_self, sub_zero]
  have hscale : (n : ℂ) • (P₂ - z) = (n : ℂ) • P₂ - a := by
    rw [smul_sub, smul_inv_smul₀ hnC0]
  have hmem_lhs : (n : ℂ) • P₂ - a ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
    Submodule.sub_mem _ (Submodule.smul_mem _ (n : ℂ) (self_mem_cornerSubmodule hP₂)) ha
  refine ⟨hmem_lhs, (n : ℂ)⁻¹ • (w - P₁), Submodule.smul_mem _ (n : ℂ)⁻¹ hv_mem, ?_, ?_⟩
  · rw [← hscale, smul_mul_smul_comm, mul_inv_cancel₀ hnC0, one_smul, hmul₁]
  · rw [← hscale, smul_mul_smul_comm, inv_mul_cancel₀ hnC0, one_smul, hmul₂]

/-- Every element `a` in the `(2, 2)` Peirce corner `(1 - P₁) U (1 - P₁)` of a complete complex
normed algebra `U` decomposes as a sum `a = u + v` of two corner units in
`(1 - P₁) U (1 - P₁)`. -/
theorem exists_isCornerUnit_add_isCornerUnit {P₁ : U} (hP₁ : IsIdempotentElem P₁) {a : U}
    (ha : a ∈ TauCeti.cornerSubmodule ℂ (1 - P₁) (1 - P₁)) :
    ∃ u v : U, IsCornerUnit (1 - P₁) u ∧ IsCornerUnit (1 - P₁) v ∧ a = u + v := by
  let n : ℕ := Nat.floor ‖a‖ + 1
  have hn : ‖a‖ < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one ‖a‖
  have hnC0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast ((norm_nonneg a).trans_lt hn).ne'
  have hu : IsCornerUnit (1 - P₁) ((n : ℂ) • (1 - P₁)) :=
    (isCornerUnit_self hP₁.one_sub).smul_of_ne_zero hnC0
  have hv : IsCornerUnit (1 - P₁) (-((n : ℂ) • (1 - P₁) - a)) :=
    (isCornerUnit_natCast_smul_sub_of_norm_lt hP₁ ha hn).neg
  exact ⟨(n : ℂ) • (1 - P₁), -((n : ℂ) • (1 - P₁) - a), hu, hv, by abel⟩

end BanachCorner

end CornerUnits

/-! ### Center of `U₂₂`, corner primality, and center of `X →L[ℂ] X` -/

section OperatorPrimality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Rank-one helper: for `f₀ x₀ = 1` and `g : StrongDual ℂ X`, the rank-one operator
`(g.comp (1 - f₀.smulRight x₀)).smulRight x₀` lies in the `(1, 2)`-Peirce corner. -/
private lemma comp_one_sub_smulRight_mem_u12 {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (g : StrongDual ℂ X) :
    (g.comp (1 - f₀.smulRight x₀)).smulRight x₀ ∈
      TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀) := by
  have hP₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  rw [TauCeti.mem_cornerSubmodule_iff ℂ hP₁ hP₂]
  ext v
  simp [hf₀]

/-- Rank-one helper: for `f₀ x₀ = 1` and `x : X`, the rank-one operator
`f₀.smulRight ((1 - f₀.smulRight x₀) x)` lies in the `(2, 1)`-Peirce corner. -/
private lemma smulRight_one_sub_apply_mem_u21 {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (x : X) :
    f₀.smulRight ((1 - f₀.smulRight x₀) x) ∈
      TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀) := by
  have hP₁ := isIdempotentElem_smulRight_of_apply_eq_one hf₀
  have hP₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  rw [TauCeti.mem_cornerSubmodule_iff ℂ hP₂ hP₁]
  ext v
  simp [hf₀]

/-- Rank-one helper: for `f₀ x₀ = 1`, `g : StrongDual ℂ X`, and `x : X`, the rank-one operator
`(g.comp (1 - f₀.smulRight x₀)).smulRight ((1 - f₀.smulRight x₀) x)` lies in the `(2, 2)`-Peirce
corner. -/
private lemma comp_one_sub_smulRight_one_sub_apply_mem_u22 {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) (g : StrongDual ℂ X) (x : X) :
    (g.comp (1 - f₀.smulRight x₀)).smulRight ((1 - f₀.smulRight x₀) x) ∈
      TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀) := by
  have hP₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  rw [TauCeti.mem_cornerSubmodule_iff ℂ hP₂ hP₂]
  ext v
  simp [hf₀]

/-- The center of the `(2, 2)` Peirce corner `U₂₂` on `X →L[ℂ] X` consists of scalar multiples of
its identity `1 - f₀.smulRight x₀` whenever `f₀ x₀ = 1` and `1 - f₀.smulRight x₀ ≠ 0`. -/
theorem exists_eq_smul_of_mem_u22_commute {x₀ : X} {f₀ : StrongDual ℂ X} (hf₀ : f₀ x₀ = 1)
    (hP₂ : 1 - f₀.smulRight x₀ ≠ 0) {C : X →L[ℂ] X}
    (hC : C ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀))
    (hcomm : ∀ A₂₂ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀),
      A₂₂ * C = C * A₂₂) :
    ∃ z : ℂ, C = z • (1 - f₀.smulRight x₀) := by
  let P₂ : X →L[ℂ] X := 1 - f₀.smulRight x₀
  have hP₂_idem : IsIdempotentElem P₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  have hCP₂ : C * P₂ = C := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂_idem hC
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : X, P₂ w₀ ≠ 0 := by
    by_contra! hall
    exact hP₂ (ContinuousLinearMap.ext hall)
  let y₀ : X := P₂ w₀
  have hP₂y₀ : P₂ y₀ = y₀ := by
    change (P₂ * P₂) w₀ = P₂ w₀
    rw [hP₂_idem.eq]
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw₀
  let g' : StrongDual ℂ X := g.comp P₂
  have hg'y₀ : g' y₀ = 1 := by
    change g (P₂ y₀) = 1
    rw [hP₂y₀]
    exact hg
  refine ⟨g' (C y₀), ?_⟩
  ext x
  let A₂₂ : X →L[ℂ] X := g'.smulRight (P₂ x)
  have hA₂₂ : A₂₂ ∈ TauCeti.cornerSubmodule ℂ P₂ P₂ :=
    comp_one_sub_smulRight_one_sub_apply_mem_u22 hf₀ g x
  have heval := DFunLike.congr_fun (hcomm A₂₂ hA₂₂) y₀
  have hlhs : (A₂₂ * C) y₀ = (g' (C y₀) • P₂) x := by
    simp [A₂₂]
  have hrhs : (C * A₂₂) y₀ = C x := by
    calc
      (C * A₂₂) y₀ = C (g' y₀ • P₂ x) := rfl
      _ = C (P₂ x) := by rw [hg'y₀, one_smul]
      _ = (C * P₂) x := rfl
      _ = C x := by rw [hCP₂]
  exact hrhs.symm.trans (heval.symm.trans hlhs)

/-- Left annihilation by the `(1, 2)` Peirce corner on `X →L[ℂ] X`: if `f₀ x₀ = 1`, `T` belongs to
the `(2, 2)` corner, and `A₁₂ * T = 0` for all `A₁₂` in the `(1, 2)` corner, then `T = 0`. -/
theorem eq_zero_of_mem_u22_forall_u12_mul_eq_zero {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) {T : X →L[ℂ] X}
    (hT : T ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀))
    (hann : ∀ A₁₂ ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (1 - f₀.smulRight x₀),
      A₁₂ * T = 0) :
    T = 0 := by
  let P₂ : X →L[ℂ] X := 1 - f₀.smulRight x₀
  have hP₂_idem : IsIdempotentElem P₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  have hP₂T : P₂ * T = T := TauCeti.mul_eq_self_of_mem_cornerSubmodule hP₂_idem hT
  ext x
  by_contra hTx
  change T x ≠ 0 at hTx
  obtain ⟨g, hg⟩ := SeparatingDual.exists_eq_one (R := ℂ) hTx
  let A₁₂ : X →L[ℂ] X := (g.comp P₂).smulRight x₀
  have hA₁₂ := comp_one_sub_smulRight_mem_u12 hf₀ g
  have hzero := DFunLike.congr_fun (hann A₁₂ hA₁₂) x
  have hP₂Tx : P₂ (T x) = T x := DFunLike.congr_fun hP₂T x
  simp [A₁₂, hP₂Tx, hg, vec_ne_zero_of_dual_apply_eq_one hf₀] at hzero

/-- Right annihilation by the `(2, 1)` Peirce corner on `X →L[ℂ] X`: if `f₀ x₀ = 1`, `T` belongs to
the `(2, 2)` corner, and `T * A₂₁ = 0` for all `A₂₁` in the `(2, 1)` corner, then `T = 0`. -/
theorem eq_zero_of_mem_u22_forall_mul_u21_eq_zero {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) {T : X →L[ℂ] X}
    (hT : T ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (1 - f₀.smulRight x₀))
    (hann : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀),
      T * A₂₁ = 0) :
    T = 0 := by
  let P₂ : X →L[ℂ] X := 1 - f₀.smulRight x₀
  have hP₂_idem : IsIdempotentElem P₂ := isIdempotentElem_one_sub_smulRight_of_apply_eq_one hf₀
  have hTP₂ : T * P₂ = T := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hP₂_idem hT
  ext x
  let A₂₁ : X →L[ℂ] X := f₀.smulRight (P₂ x)
  have hA₂₁ := smulRight_one_sub_apply_mem_u21 hf₀ x
  have hzero := DFunLike.congr_fun (hann A₂₁ hA₂₁) x₀
  have hTP₂x : T (P₂ x) = T x := DFunLike.congr_fun hTP₂ x
  simpa [A₂₁, hf₀, hTP₂x] using hzero

/-- Left annihilation of the `(1, 1)` Peirce corner by the `(2, 1)` corner on `X →L[ℂ] X`: if
`f₀ x₀ = 1`, `1 - f₀.smulRight x₀ ≠ 0`, `T` belongs to the `(1, 1)` corner, and `A₂₁ * T = 0` for
all `A₂₁` in the `(2, 1)` corner, then `T = 0`. -/
theorem eq_zero_of_mem_u11_forall_u21_mul_eq_zero {x₀ : X} {f₀ : StrongDual ℂ X}
    (hf₀ : f₀ x₀ = 1) (hP₂ : 1 - f₀.smulRight x₀ ≠ 0) {T : X →L[ℂ] X}
    (hT : T ∈ TauCeti.cornerSubmodule ℂ (f₀.smulRight x₀) (f₀.smulRight x₀))
    (hann : ∀ A₂₁ ∈ TauCeti.cornerSubmodule ℂ (1 - f₀.smulRight x₀) (f₀.smulRight x₀),
      A₂₁ * T = 0) :
    T = 0 := by
  have hT_eq := eq_smul_smulRight_of_mem_u11 hf₀ hT
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : X, (1 - f₀.smulRight x₀) w₀ ≠ 0 := by
    by_contra! hall
    exact hP₂ (ContinuousLinearMap.ext hall)
  let A₂₁ : X →L[ℂ] X := f₀.smulRight ((1 - f₀.smulRight x₀) w₀)
  have hA₂₁ := smulRight_one_sub_apply_mem_u21 hf₀ w₀
  have heval : (A₂₁ * T) x₀ = f₀ (T x₀) • (1 - f₀.smulRight x₀) w₀ := by
    rw [hT_eq]
    simp [A₂₁, hf₀]
  rw [hann A₂₁ hA₂₁, zero_apply, eq_comm, smul_eq_zero] at heval
  rcases heval with hc | hw₀'
  · rw [hT_eq, hc, zero_smul]
  · exact absurd hw₀' hw₀

/-- The center of the bounded operator algebra `X →L[ℂ] X` on any complex normed space `X`
coincides with the scalar multiples of the identity operator `1`. -/
theorem center_continuousLinearMap_eq_bot (C : X →L[ℂ] X) :
    C ∈ Subalgebra.center ℂ (X →L[ℂ] X) ↔ C ∈ Submodule.span ℂ {(1 : X →L[ℂ] X)} := by
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot, Set.mem_range, Submodule.mem_span_singleton]
  simp only [Algebra.algebraMap_eq_smul_one]

end OperatorPrimality

end Papers.arxiv_2502_01213

end
