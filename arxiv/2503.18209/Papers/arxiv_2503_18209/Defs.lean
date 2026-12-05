module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Khan and Choonkil Park,
   "Hyers-Ulam stability of homomorphisms and *-homomorphisms on Hilbert C*-modules",
   arXiv:2503.18209, https://arxiv.org/abs/2503.18209v1. Original paper copyright (c) 2025
   the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Imprimitivity
public import PaperLib.Topology.EMetricSpace.DiazMargolis
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Left Hilbert C*-Modules, Homomorphisms, and *-Homomorphisms

This module formalizes the Section 1 preliminaries, examples, morphism definitions, and concrete
operator-algebraic instantiations of Sajjad Khan and Choonkil Park, *Hyers-Ulam stability of
homomorphisms and $\ast$-homomorphisms on Hilbert $C^*$-modules* (`arXiv:2503.18209v1`).

In Mathlib's `CStarModule A Ξ`, the inner product `inner A x y` is conjugate-linear in `x` and
`A`-linear in `y`; passing to `CStarAlgebra.leftInner A x y = inner A y x` yields a left
`A`-valued inner product satisfying all four left pre-Hilbert `A`-module axioms of Section 1:
complex linearity in the first argument, left `A`-linearity `⟨a • x, y⟩ = a * ⟨x, y⟩`, conjugate
symmetry `⟨x, y⟩* = ⟨y, x⟩`, and positive definiteness `0 ≤ ⟨x, x⟩` with `⟨x, x⟩ = 0 ↔ x = 0`,
inducing the norm `‖x‖ = √‖⟨x, x⟩‖`.

We establish the left-inner-product norm formulas, joint continuity of the left `A`-action
`a • x` and trilinear expressions `⟨x, y⟩ • z` and `⟨x, y⟩* • z` (reusing
`CStarAlgebra.norm_leftInner_le` and `CStarAlgebra.continuous_leftInner` from
`PaperLib.Analysis.CStarAlgebra.Imprimitivity`), the complex Hilbert space and self-module
examples, unbundled and bundled Hilbert `C*`-module homomorphisms (`CStarModule.IsHom`,
`CStarModule.Hom`) and `*-homomorphisms` (`CStarModule.IsStarHom`, `CStarModule.StarHom`),
automatic `*-preservation` on genuine Hilbert `C*`-modules via conjugate symmetry
(`CStarModule.isStarHom_iff_isHom`), concrete instantiations from non-unital `*-algebra`
homomorphisms, non-commutative matrix `C*`-algebras `M₂(ℂ) → M₂(ℂ) × M₂(ℂ)`, and complex
linear isometries, and a negative benchmark distinguishing `CStarModule.IsHom` from plain
`ℂ`-linearity. The Diaz–Margolis fixed-point alternative is re-exported via
`ContractingWith.diaz_margolis_alternative`.

## Main declarations

- `Papers.arxiv_2503_18209.CStarModule.neg_op_smul`,
  `Papers.arxiv_2503_18209.CStarModule.op_smul_neg`,
  `Papers.arxiv_2503_18209.CStarModule.sub_op_smul`,
  `Papers.arxiv_2503_18209.CStarModule.op_smul_sub`,
  `Papers.arxiv_2503_18209.CStarModule.leftInner_smul_complex_smul`,
  `Papers.arxiv_2503_18209.CStarModule.star_leftInner_smul_complex_smul`: negation, subtraction,
  and complex scalar homogeneity for the `A`-action and trilinear inner-product actions.
- `Papers.arxiv_2503_18209.CStarModule.norm_eq_sqrt_norm_leftInner_self`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sq_eq_norm_leftInner_self`: norm identities for
  `CStarAlgebra.leftInner`.
- `Papers.arxiv_2503_18209.CStarModule.continuous_op_smul`,
  `Papers.arxiv_2503_18209.CStarModule.continuous_leftInner_smul`,
  `Papers.arxiv_2503_18209.CStarModule.continuous_star_leftInner_smul`: joint continuity of the
  scalar action and trilinear inner-product actions.
- `Papers.arxiv_2503_18209.CStarModule.leftInner_complex_eq`,
  `Papers.arxiv_2503_18209.CStarModule.leftInner_self_eq`: complex Hilbert space and self-module
  formulas for `CStarAlgebra.leftInner`.
- `Papers.arxiv_2503_18209.CStarModule.IsHom`, `Papers.arxiv_2503_18209.CStarModule.Hom`:
  unbundled predicate and bundled morphism for Hilbert `C*`-module homomorphisms preserving
  `⟨x, y⟩ • z`.
- `Papers.arxiv_2503_18209.CStarModule.IsStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.StarHom`,
  `Papers.arxiv_2503_18209.CStarModule.IsHom.isStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.isStarHom_iff_isHom`,
  `Papers.arxiv_2503_18209.CStarModule.Hom.toStarHom`: unbundled predicate and bundled morphism
  for Hilbert `C*`-module `*-homomorphisms`, plus equivalence with `IsHom` on genuine Hilbert
  `C*`-modules.
- `Papers.arxiv_2503_18209.CStarModule.ofNonUnitalStarAlgHom`,
  `Papers.arxiv_2503_18209.CStarModule.starHomOfNonUnitalStarAlgHom`,
  `Papers.arxiv_2503_18209.CStarModule.inlProdStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.inlMatrixTwoStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.inlMatrixTwoStarHom_one_ne_zero`,
  `Papers.arxiv_2503_18209.CStarModule.exists_mul_ne_mul_cstarMatrix_fin_two`,
  `Papers.arxiv_2503_18209.CStarModule.not_isMulCommutative_cstarMatrix_fin_two`,
  `Papers.arxiv_2503_18209.CStarModule.ofLinearIsometry`,
  `Papers.arxiv_2503_18209.CStarModule.starHomOfLinearIsometry`,
  `Papers.arxiv_2503_18209.CStarModule.isLinearMap_two_smul_id_complex`,
  `Papers.arxiv_2503_18209.CStarModule.not_isHom_two_smul_id_complex`: concrete non-commutative
  and Hilbert-space instantiations and negative benchmark.

## Source correspondence

- Source file: `main.tex` (Section 1, lines 113–165).
- Left Hilbert `C*`-module axioms (i)–(iv), induced norm, Cauchy–Schwarz, and continuity:
  `CStarAlgebra.leftInner`, `CStarAlgebra.norm_leftInner_le`, `CStarAlgebra.continuous_leftInner`,
  `Papers.arxiv_2503_18209.CStarModule.norm_eq_sqrt_norm_leftInner_self`,
  `Papers.arxiv_2503_18209.CStarModule.norm_sq_eq_norm_leftInner_self`,
  `Papers.arxiv_2503_18209.CStarModule.continuous_op_smul`,
  `Papers.arxiv_2503_18209.CStarModule.continuous_leftInner_smul`,
  `Papers.arxiv_2503_18209.CStarModule.continuous_star_leftInner_smul`.
- Section 1 examples (complex Hilbert spaces over `ℂ` and `C*`-algebras over themselves):
  `Papers.arxiv_2503_18209.CStarModule.leftInner_complex_eq`,
  `Papers.arxiv_2503_18209.CStarModule.leftInner_self_eq`.
- `\label{1.1}`: `Papers.arxiv_2503_18209.CStarModule.IsHom`,
  `Papers.arxiv_2503_18209.CStarModule.Hom`,
  `Papers.arxiv_2503_18209.CStarModule.ofNonUnitalStarAlgHom`,
  `Papers.arxiv_2503_18209.CStarModule.ofLinearIsometry`,
  `Papers.arxiv_2503_18209.CStarModule.not_isHom_two_smul_id_complex`.
- `\label{1.2}`: `Papers.arxiv_2503_18209.CStarModule.IsStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.StarHom`,
  `Papers.arxiv_2503_18209.CStarModule.IsHom.isStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.isStarHom_iff_isHom`,
  `Papers.arxiv_2503_18209.CStarModule.Hom.toStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.starHomOfNonUnitalStarAlgHom`,
  `Papers.arxiv_2503_18209.CStarModule.inlProdStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.inlMatrixTwoStarHom`,
  `Papers.arxiv_2503_18209.CStarModule.starHomOfLinearIsometry`.
- `\label{FPA}`: `ContractingWith.diaz_margolis_alternative` (re-exported from
  `PaperLib.Topology.EMetricSpace.DiazMargolis`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2503_18209

namespace CStarModule

/-! ### Left Hilbert `C*`-module algebra, norm, Cauchy–Schwarz, and joint continuity -/

section OpSMulSub
variable {A Ξ : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]

include A in
/-- Negation in the scalar slot of the `A`-action on a `CStarModule A Ξ`. -/
@[scoped simp, scoped grind =]
lemma neg_op_smul (a : A) (x : Ξ) : (-a) • x = -(a • x) :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← _root_.CStarModule.add_op_smul, neg_add_cancel, _root_.CStarModule.zero_op_smul]

include A in
/-- Negation in the vector slot of the `A`-action on a `CStarModule A Ξ`. -/
@[scoped simp, scoped grind =]
lemma op_smul_neg (a : A) (x : Ξ) : a • (-x) = -(a • x) :=
  eq_neg_of_add_eq_zero_left <| by
    rw [← _root_.CStarModule.op_smul_add, neg_add_cancel, _root_.CStarModule.op_smul_zero]

include A in
/-- Subtraction in the scalar slot of the `A`-action on a `CStarModule A Ξ`. -/
lemma sub_op_smul (a b : A) (x : Ξ) : (a - b) • x = a • x - b • x := by
  rw [sub_eq_add_neg, _root_.CStarModule.add_op_smul, neg_op_smul, sub_eq_add_neg]

include A in
/-- Subtraction in the vector slot of the `A`-action on a `CStarModule A Ξ`. -/
lemma op_smul_sub (a : A) (x y : Ξ) : a • (x - y) = a • x - a • y := by
  rw [sub_eq_add_neg, _root_.CStarModule.op_smul_add, op_smul_neg, sub_eq_add_neg]

end OpSMulSub

section ComplexScaling
variable {A Ξ : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [StarModule ℂ A] [PartialOrder A] [Norm A]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]

/-- Complex scalar homogeneity of the trilinear left inner product action `⟨x, y⟩ • z`. -/
lemma leftInner_smul_complex_smul (c₁ c₂ c₃ : ℂ) (x y z : Ξ) :
    CStarAlgebra.leftInner A (c₁ • x) (c₂ • y) • (c₃ • z) =
      (c₁ * star c₂ * c₃) • (CStarAlgebra.leftInner A x y • z) := by
  rw [CStarAlgebra.leftInner_smul_left_complex, CStarAlgebra.leftInner_smul_right_complex,
    smul_smul, _root_.CStarModule.op_smul_comm_complex, _root_.CStarModule.complex_smul_op_smul,
    smul_smul, mul_comm c₃, mul_assoc]

/-- Complex scalar homogeneity of the conjugate left inner product action `⟨x, y⟩* • z`. -/
lemma star_leftInner_smul_complex_smul (c₁ c₂ c₃ : ℂ) (x y z : Ξ) :
    star (CStarAlgebra.leftInner A (c₁ • x) (c₂ • y)) • (c₃ • z) =
      (star c₁ * c₂ * c₃) • (star (CStarAlgebra.leftInner A x y) • z) := by
  rw [CStarAlgebra.star_leftInner, CStarAlgebra.star_leftInner,
    leftInner_smul_complex_smul c₂ c₁ c₃ y x z]
  congr 1
  ring

end ComplexScaling

section LeftInnerNorm
variable {A Ξ : Type*} [NonUnitalSemiring A] [StarRing A] [Module ℂ A] [PartialOrder A] [Norm A]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]

/-- In a Hilbert `C*`-module `Ξ` over `A`, the norm equals `√‖⟨x, x⟩‖` for the left inner product
`CStarAlgebra.leftInner A x x`. -/
lemma norm_eq_sqrt_norm_leftInner_self (x : Ξ) :
    ‖x‖ = √‖CStarAlgebra.leftInner A x x‖ := by
  rw [CStarAlgebra.leftInner_def]
  exact _root_.CStarModule.norm_eq_sqrt_norm_inner_self x

end LeftInnerNorm

section LeftInnerNormSq
variable {A Ξ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]

/-- Squared-norm identity `‖x‖ ^ 2 = ‖⟨x, x⟩‖` for the left `A`-valued inner product on a Hilbert
`C*`-module. -/
lemma norm_sq_eq_norm_leftInner_self (x : Ξ) :
    ‖x‖ ^ 2 = ‖CStarAlgebra.leftInner A x x‖ := by
  rw [CStarAlgebra.leftInner_def]
  exact _root_.CStarModule.norm_sq_eq A

end LeftInnerNormSq

section LeftInnerContinuity
variable {A Ξ : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup Ξ] [NormedSpace ℂ Ξ] [SMul A Ξ] [CStarModule A Ξ]

/-- Joint continuity of the scalar action `(a, x) ↦ a • x` of a `C*`-algebra `A` on a Hilbert
`C*`-module `Ξ`. -/
@[scoped continuity, scoped fun_prop]
lemma continuous_op_smul : Continuous (fun p : A × Ξ ↦ p.1 • p.2) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hdecomp (p : A × Ξ) :
      p.1 • p.2 - p₀.1 • p₀.2 =
        (p.1 - p₀.1) • (p.2 - p₀.2) + (p.1 - p₀.1) • p₀.2 + p₀.1 • (p.2 - p₀.2) := by
    rw [sub_op_smul, op_smul_sub, op_smul_sub, sub_op_smul]
    abel
  have hbound (p : A × Ξ) :
      ‖p.1 • p.2 - p₀.1 • p₀.2‖ ≤
        ‖p.1 - p₀.1‖ * ‖p.2 - p₀.2‖ + ‖p.1 - p₀.1‖ * ‖p₀.2‖ + ‖p₀.1‖ * ‖p.2 - p₀.2‖ := by
    rw [hdecomp p]
    refine norm_add₃_le.trans ?_
    gcongr <;> exact _root_.CStarModule.norm_op_smul_le _ _
  have hzero :
      Tendsto (fun p : A × Ξ ↦
        ‖p.1 - p₀.1‖ * ‖p.2 - p₀.2‖ + ‖p.1 - p₀.1‖ * ‖p₀.2‖ + ‖p₀.1‖ * ‖p.2 - p₀.2‖)
        (𝓝 p₀) (𝓝 0) := by
    have h₁ : Tendsto (fun p : A × Ξ ↦ ‖p.1 - p₀.1‖) (𝓝 p₀) (𝓝 0) := by
      simpa using
        ((continuous_fst.sub (continuous_const (y := p₀.1))).norm.continuousAt (x := p₀)).tendsto
    have h₂ : Tendsto (fun p : A × Ξ ↦ ‖p.2 - p₀.2‖) (𝓝 p₀) (𝓝 0) := by
      simpa using
        ((continuous_snd.sub (continuous_const (y := p₀.2))).norm.continuousAt (x := p₀)).tendsto
    simpa using ((h₁.mul h₂).add (h₁.mul_const ‖p₀.2‖)).add (tendsto_const_nhds.mul h₂)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero

/-- Joint continuity of `(x, y, z) ↦ ⟨x, y⟩ • z` on a Hilbert `C*`-module. -/
@[scoped continuity, scoped fun_prop]
lemma continuous_leftInner_smul :
    Continuous (fun p : Ξ × Ξ × Ξ ↦ CStarAlgebra.leftInner A p.1 p.2.1 • p.2.2) := by
  have hpair : Continuous (fun p : Ξ × Ξ × Ξ ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  exact continuous_op_smul.comp
    (((CStarAlgebra.continuous_leftInner (B := A) (E := Ξ)).comp hpair).prodMk
      (continuous_snd.comp continuous_snd))

/-- Joint continuity of `(x, y, z) ↦ ⟨x, y⟩* • z` on a Hilbert `C*`-module. -/
@[scoped continuity, scoped fun_prop]
lemma continuous_star_leftInner_smul :
    Continuous (fun p : Ξ × Ξ × Ξ ↦ star (CStarAlgebra.leftInner A p.1 p.2.1) • p.2.2) := by
  have hpair : Continuous (fun p : Ξ × Ξ × Ξ ↦ (p.2.1, p.1)) :=
    (continuous_fst.comp continuous_snd).prodMk continuous_fst
  simp_rw [CStarAlgebra.star_leftInner]
  exact continuous_op_smul.comp
    (((CStarAlgebra.continuous_leftInner (B := A) (E := Ξ)).comp hpair).prodMk
      (continuous_snd.comp continuous_snd))

end LeftInnerContinuity

/-! ### Complex Hilbert space and self-module examples -/

section Examples

/-- Every complex inner product space `E` is a left Hilbert `ℂ`-module via
`WithCStarModule.instCStarModuleComplex`, with left inner product `⟨x, y⟩ = ⟪y, x⟫_ℂ` linear in
`x` and conjugate-linear in `y`. -/
lemma leftInner_complex_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (x y : E) :
    CStarAlgebra.leftInner ℂ x y = inner ℂ y x :=
  CStarAlgebra.leftInner_def ℂ x y

/-- Every `C*`-algebra `A` is a left Hilbert `A`-module over itself with left inner product
`⟨x, y⟩ = x * star y`. -/
lemma leftInner_self_eq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (x y : A) : CStarAlgebra.leftInner A x y = x * star y := by
  rw [CStarAlgebra.leftInner_def, WithCStarModule.inner_def]

end Examples

/-! ### Hilbert `C*`-module homomorphisms (`IsHom` and `Hom`) -/

/-- Unbundled predicate stating that a map `H : Ξ → F` is a Hilbert `C*`-module homomorphism: `H`
is `ℂ`-linear and satisfies `H (⟨x, y⟩ • z) = ⟨H x, H y⟩ • H z` for all `x, y, z : Ξ`. -/
def IsHom (A B : Type*) {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] (H : Ξ → F) : Prop :=
  IsLinearMap ℂ H ∧
    ∀ x y z : Ξ,
      H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z

/-- Definitional equation for `CStarModule.IsHom`. -/
lemma isHom_def (A B : Type*) {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] (H : Ξ → F) :
    IsHom A B H =
      (IsLinearMap ℂ H ∧
        ∀ x y z : Ξ,
          H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z) :=
  rfl

@[simp, grind =]
lemma isHom_iff {A B Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] {H : Ξ → F} :
    IsHom A B H ↔
      IsLinearMap ℂ H ∧
        ∀ x y z : Ξ,
          H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z :=
  Iff.rfl

namespace IsHom
section Basic
variable {A B Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
  [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] {H : Ξ → F}

/-- A map satisfying `CStarModule.IsHom` is `ℂ`-linear. -/
lemma isLinearMap (hH : IsHom A B H) : IsLinearMap ℂ H := hH.1

/-- A map satisfying `CStarModule.IsHom` preserves the trilinear left inner product action
`⟨x, y⟩ • z`. -/
lemma map_leftInner_smul (hH : IsHom A B H) (x y z : Ξ) :
    H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z :=
  hH.2 x y z

/-- A map satisfying `CStarModule.IsHom` preserves addition. -/
lemma map_add (hH : IsHom A B H) (x y : Ξ) : H (x + y) = H x + H y := hH.1.map_add x y

/-- A map satisfying `CStarModule.IsHom` preserves complex scalar multiplication. -/
lemma map_smul (hH : IsHom A B H) (c : ℂ) (x : Ξ) : H (c • x) = c • H x := hH.1.map_smul c x

/-- A map satisfying `CStarModule.IsHom` maps `0` to `0`. -/
lemma map_zero (hH : IsHom A B H) : H 0 = 0 := hH.1.map_zero

end Basic
end IsHom

/-- Bundled Hilbert `C*`-module homomorphism between complex modules equipped with inner products
and scalar actions over `A` and `B`, consisting of a `ℂ`-linear map `Ξ →ₗ[ℂ] F` preserving
`⟨x, y⟩ • z`. -/
structure Hom (A B Ξ F : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] extends Ξ →ₗ[ℂ] F where
  /-- Preservation of the left inner product action `⟨x, y⟩ • z`. -/
  map_leftInner_smul' : ∀ x y z : Ξ,
    toFun (CStarAlgebra.leftInner A x y • z) =
      CStarAlgebra.leftInner B (toFun x) (toFun y) • toFun z

namespace Hom

section Basic
variable {A B C Ξ F G : Type*}
  [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
  [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F]
  [AddCommGroup G] [Module ℂ G] [Inner C G] [SMul C G]

/-- Pointwise function coercion on `CStarModule.Hom A B Ξ F`. -/
instance instFunLike : FunLike (Hom A B Ξ F) Ξ F where
  coe H := H.toLinearMap
  coe_injective H₁ H₂ h := by
    cases H₁; cases H₂; congr
    exact DFunLike.coe_injective h

/-- `CStarModule.Hom A B Ξ F` is a class of `ℂ`-linear maps. -/
instance instLinearMapClass : LinearMapClass (Hom A B Ξ F) ℂ Ξ F where
  map_add H := H.map_add'
  map_smulₛₗ H := H.map_smul'

@[ext]
lemma ext {H₁ H₂ : Hom A B Ξ F} (h : ∀ x, H₁ x = H₂ x) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

@[simp]
lemma coe_toLinearMap (H : Hom A B Ξ F) : ⇑H.toLinearMap = ⇑H := rfl

@[simp]
lemma toFun_eq_coe (H : Hom A B Ξ F) : H.toFun = ⇑H := rfl

@[simp, grind =]
lemma mk_apply (L : Ξ →ₗ[ℂ] F)
    (hL : ∀ x y z : Ξ, L (CStarAlgebra.leftInner A x y • z) =
      CStarAlgebra.leftInner B (L x) (L y) • L z)
    (x : Ξ) : (⟨L, hL⟩ : Hom A B Ξ F) x = L x := rfl

/-- Every bundled `H : CStarModule.Hom A B Ξ F` preserves `⟨x, y⟩ • z`. -/
@[simp, grind =]
lemma map_leftInner_smul (H : Hom A B Ξ F) (x y z : Ξ) :
    H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z :=
  H.map_leftInner_smul' x y z

/-- The underlying function of a bundled `CStarModule.Hom` is `ℂ`-linear. -/
@[simp]
lemma isLinearMap_coe (H : Hom A B Ξ F) : IsLinearMap ℂ (H : Ξ → F) :=
  ⟨H.map_add', H.map_smul'⟩

/-- The underlying function of a bundled `CStarModule.Hom` satisfies `CStarModule.IsHom`. -/
lemma isHom_coe (H : Hom A B Ξ F) : IsHom A B (H : Ξ → F) :=
  ⟨H.isLinearMap_coe, H.map_leftInner_smul⟩

/-- Bundle a map `H : Ξ → F` satisfying `CStarModule.IsHom A B H` into `CStarModule.Hom A B Ξ F`. -/
def ofIsHom (H : Ξ → F) (hH : IsHom A B H) : Hom A B Ξ F where
  toFun := H
  map_add' := hH.1.map_add
  map_smul' := hH.1.map_smul
  map_leftInner_smul' := hH.2

/-- Definitional equation for `CStarModule.Hom.ofIsHom`. -/
lemma ofIsHom_def (H : Ξ → F) (hH : IsHom A B H) :
    ofIsHom H hH = ⟨⟨⟨H, hH.1.map_add⟩, hH.1.map_smul⟩, hH.2⟩ := rfl

@[simp, grind =]
lemma ofIsHom_apply (H : Ξ → F) (hH : IsHom A B H) (x : Ξ) :
    ofIsHom H hH x = H x := rfl

/-- Composition of bundled Hilbert `C*`-module homomorphisms. -/
def comp (K : Hom B C F G) (H : Hom A B Ξ F) : Hom A C Ξ G where
  toLinearMap := K.toLinearMap.comp H.toLinearMap
  map_leftInner_smul' x y z := by
    change K (H (CStarAlgebra.leftInner A x y • z)) =
      CStarAlgebra.leftInner C (K (H x)) (K (H y)) • K (H z)
    rw [H.map_leftInner_smul, K.map_leftInner_smul]

/-- Definitional equation for `CStarModule.Hom.comp`. -/
lemma comp_def (K : Hom B C F G) (H : Hom A B Ξ F) :
    K.comp H = ⟨K.toLinearMap.comp H.toLinearMap, (K.comp H).map_leftInner_smul'⟩ := rfl

@[simp, grind =]
lemma comp_apply (K : Hom B C F G) (H : Hom A B Ξ F) (x : Ξ) :
    K.comp H x = K (H x) := rfl

end Basic

section Id
variable (A Ξ : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]

/-- Identity Hilbert `C*`-module homomorphism on `Ξ`. -/
def id : Hom A A Ξ Ξ where
  toLinearMap := LinearMap.id
  map_leftInner_smul' _ _ _ := rfl

/-- Definitional equation for `CStarModule.Hom.id`. -/
lemma id_def : id A Ξ = ⟨LinearMap.id, fun _ _ _ ↦ rfl⟩ := rfl

variable {A Ξ} in
@[simp, grind =]
lemma id_apply (x : Ξ) : id A Ξ x = x := rfl

end Id

section Zero
variable (A B Ξ F : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B] [Norm B]
  [AddCommGroup F] [Module ℂ F] [SMul B F] [Norm F] [CStarModule B F]

/-- The zero Hilbert `C*`-module homomorphism `Ξ → F` into a Hilbert `C*`-module `F`. -/
def zero : Hom A B Ξ F where
  toLinearMap := 0
  map_leftInner_smul' _ _ _ := by
    change (0 : F) = CStarAlgebra.leftInner B (0 : F) 0 • (0 : F)
    rw [(CStarAlgebra.leftInner_self_eq_zero_iff (0 : F)).mpr rfl,
      _root_.CStarModule.zero_op_smul]

/-- Definitional equation for `CStarModule.Hom.zero`. -/
lemma zero_def :
    zero A B Ξ F = ⟨0, (zero A B Ξ F).map_leftInner_smul'⟩ := rfl

variable {A B Ξ F} in
@[simp, grind =]
lemma zero_apply (x : Ξ) : zero A B Ξ F x = 0 := rfl

end Zero

end Hom

/-! ### Hilbert `C*`-module `*-homomorphisms` (`IsStarHom` and `StarHom`) -/

/-- Unbundled predicate stating that `H : Ξ → F` is a Hilbert `C*`-module `*-homomorphism`: `H` is
a Hilbert `C*`-module homomorphism satisfying `H (⟨x, y⟩* • z) = ⟨H x, H y⟩* • H z` for all
`x, y, z : Ξ`. -/
def IsStarHom (A B : Type*) {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [Star A] [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B] (H : Ξ → F) : Prop :=
  IsHom A B H ∧
    ∀ x y z : Ξ,
      H (star (CStarAlgebra.leftInner A x y) • z) =
        star (CStarAlgebra.leftInner B (H x) (H y)) • H z

/-- Definitional equation for `CStarModule.IsStarHom`. -/
lemma isStarHom_def (A B : Type*) {Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ]
    [SMul A Ξ] [Star A] [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
    (H : Ξ → F) :
    IsStarHom A B H =
      (IsHom A B H ∧
        ∀ x y z : Ξ,
          H (star (CStarAlgebra.leftInner A x y) • z) =
            star (CStarAlgebra.leftInner B (H x) (H y)) • H z) :=
  rfl

@[simp, grind =]
lemma isStarHom_iff {A B Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [Star A] [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B] {H : Ξ → F} :
    IsStarHom A B H ↔
      IsHom A B H ∧
        ∀ x y z : Ξ,
          H (star (CStarAlgebra.leftInner A x y) • z) =
            star (CStarAlgebra.leftInner B (H x) (H y)) • H z :=
  Iff.rfl

namespace IsStarHom
section Basic
variable {A B Ξ F : Type*} [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
  [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B] {H : Ξ → F}

/-- Every Hilbert `C*`-module `*-homomorphism` is a Hilbert `C*`-module homomorphism. -/
lemma isHom (hH : IsStarHom A B H) : IsHom A B H := hH.1

/-- Every Hilbert `C*`-module `*-homomorphism` is `ℂ`-linear. -/
lemma isLinearMap (hH : IsStarHom A B H) : IsLinearMap ℂ H := hH.1.isLinearMap

/-- A map satisfying `CStarModule.IsStarHom` preserves `⟨x, y⟩ • z`. -/
lemma map_leftInner_smul (hH : IsStarHom A B H) (x y z : Ξ) :
    H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z :=
  hH.1.map_leftInner_smul x y z

/-- A map satisfying `CStarModule.IsStarHom` preserves `⟨x, y⟩* • z`. -/
lemma map_star_leftInner_smul (hH : IsStarHom A B H) (x y z : Ξ) :
    H (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B (H x) (H y)) • H z :=
  hH.2 x y z

end Basic
end IsStarHom

/-- Bundled Hilbert `C*`-module `*-homomorphism` between complex modules equipped with inner
products and scalar actions over `*-equipped` types `A` and `B`, extending `CStarModule.Hom A B Ξ F`
with preservation of `⟨x, y⟩* • z`. -/
structure StarHom (A B Ξ F : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ]
    [Star A] [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
    extends Hom A B Ξ F where
  /-- Preservation of the adjoint left inner product action `⟨x, y⟩* • z`. -/
  map_star_leftInner_smul' : ∀ x y z : Ξ,
    toFun (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B (toFun x) (toFun y)) • toFun z

namespace StarHom

section Basic
variable {A B C Ξ F G : Type*}
  [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
  [AddCommGroup F] [Module ℂ F] [Inner B F] [SMul B F] [Star B]
  [AddCommGroup G] [Module ℂ G] [Inner C G] [SMul C G] [Star C]

/-- Pointwise function coercion on `CStarModule.StarHom A B Ξ F`. -/
instance instFunLike : FunLike (StarHom A B Ξ F) Ξ F where
  coe H := H.toHom
  coe_injective H₁ H₂ h := by
    cases H₁; cases H₂; congr
    exact DFunLike.coe_injective h

/-- `CStarModule.StarHom A B Ξ F` is a class of `ℂ`-linear maps. -/
instance instLinearMapClass : LinearMapClass (StarHom A B Ξ F) ℂ Ξ F where
  map_add H := map_add H.toHom
  map_smulₛₗ H := map_smul H.toHom

@[ext]
lemma ext {H₁ H₂ : StarHom A B Ξ F} (h : ∀ x, H₁ x = H₂ x) : H₁ = H₂ :=
  DFunLike.ext H₁ H₂ h

@[simp]
lemma coe_toHom (H : StarHom A B Ξ F) : ⇑H.toHom = ⇑H := rfl

@[simp]
lemma coe_toLinearMap (H : StarHom A B Ξ F) : ⇑H.toLinearMap = ⇑H := rfl

@[simp, grind =]
lemma mk_apply (H : Hom A B Ξ F)
    (hH : ∀ x y z : Ξ, H (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B (H x) (H y)) • H z)
    (x : Ξ) : (⟨H, hH⟩ : StarHom A B Ξ F) x = H x := rfl

/-- Every bundled `H : CStarModule.StarHom A B Ξ F` preserves `⟨x, y⟩ • z`. -/
@[simp, grind =]
lemma map_leftInner_smul (H : StarHom A B Ξ F) (x y z : Ξ) :
    H (CStarAlgebra.leftInner A x y • z) = CStarAlgebra.leftInner B (H x) (H y) • H z :=
  H.map_leftInner_smul' x y z

/-- Every bundled `H : CStarModule.StarHom A B Ξ F` preserves `⟨x, y⟩* • z`. -/
@[simp, grind =]
lemma map_star_leftInner_smul (H : StarHom A B Ξ F) (x y z : Ξ) :
    H (star (CStarAlgebra.leftInner A x y) • z) =
      star (CStarAlgebra.leftInner B (H x) (H y)) • H z :=
  H.map_star_leftInner_smul' x y z

/-- The underlying function of a bundled `CStarModule.StarHom` is `ℂ`-linear. -/
@[simp]
lemma isLinearMap_coe (H : StarHom A B Ξ F) : IsLinearMap ℂ (H : Ξ → F) :=
  H.toHom.isLinearMap_coe

/-- The underlying function of a bundled `CStarModule.StarHom` satisfies `CStarModule.IsHom`. -/
lemma isHom_coe (H : StarHom A B Ξ F) : IsHom A B (H : Ξ → F) :=
  H.toHom.isHom_coe

/-- The underlying function of a bundled `CStarModule.StarHom` satisfies `CStarModule.IsStarHom`. -/
lemma isStarHom_coe (H : StarHom A B Ξ F) : IsStarHom A B (H : Ξ → F) :=
  ⟨H.isHom_coe, H.map_star_leftInner_smul⟩

/-- Bundle a map `H : Ξ → F` satisfying `CStarModule.IsStarHom A B H` into
`CStarModule.StarHom A B Ξ F`. -/
def ofIsStarHom (H : Ξ → F) (hH : IsStarHom A B H) : StarHom A B Ξ F where
  toHom := Hom.ofIsHom H hH.1
  map_star_leftInner_smul' := hH.2

/-- Definitional equation for `CStarModule.StarHom.ofIsStarHom`. -/
lemma ofIsStarHom_def (H : Ξ → F) (hH : IsStarHom A B H) :
    ofIsStarHom H hH = ⟨Hom.ofIsHom H hH.1, hH.2⟩ := rfl

@[simp, grind =]
lemma ofIsStarHom_apply (H : Ξ → F) (hH : IsStarHom A B H) (x : Ξ) :
    ofIsStarHom H hH x = H x := rfl

/-- Composition of bundled Hilbert `C*`-module `*-homomorphisms`. -/
def comp (K : StarHom B C F G) (H : StarHom A B Ξ F) : StarHom A C Ξ G where
  toHom := Hom.comp K.toHom H.toHom
  map_star_leftInner_smul' x y z := by
    change K (H (star (CStarAlgebra.leftInner A x y) • z)) =
      star (CStarAlgebra.leftInner C (K (H x)) (K (H y))) • K (H z)
    rw [H.map_star_leftInner_smul, K.map_star_leftInner_smul]

/-- Definitional equation for `CStarModule.StarHom.comp`. -/
lemma comp_def (K : StarHom B C F G) (H : StarHom A B Ξ F) :
    K.comp H = ⟨Hom.comp K.toHom H.toHom, (K.comp H).map_star_leftInner_smul'⟩ := rfl

@[simp, grind =]
lemma comp_apply (K : StarHom B C F G) (H : StarHom A B Ξ F) (x : Ξ) :
    K.comp H x = K (H x) := rfl

end Basic

section Id
variable (A Ξ : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]

/-- Identity Hilbert `C*`-module `*-homomorphism` on `Ξ`. -/
def id : StarHom A A Ξ Ξ where
  toHom := Hom.id A Ξ
  map_star_leftInner_smul' _ _ _ := rfl

/-- Definitional equation for `CStarModule.StarHom.id`. -/
lemma id_def : id A Ξ = ⟨Hom.id A Ξ, fun _ _ _ ↦ rfl⟩ := rfl

variable {A Ξ} in
@[simp, grind =]
lemma id_apply (x : Ξ) : id A Ξ x = x := rfl

end Id

section Zero
variable (A B Ξ F : Type*) [AddCommGroup Ξ] [Module ℂ Ξ] [Inner A Ξ] [SMul A Ξ] [Star A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B] [Norm B]
  [AddCommGroup F] [Module ℂ F] [SMul B F] [Norm F] [CStarModule B F]

/-- The zero Hilbert `C*`-module `*-homomorphism` `Ξ → F` into a Hilbert `C*`-module `F`. -/
def zero : StarHom A B Ξ F where
  toHom := Hom.zero A B Ξ F
  map_star_leftInner_smul' _ _ _ := by
    change (0 : F) = star (CStarAlgebra.leftInner B (0 : F) 0) • (0 : F)
    rw [(CStarAlgebra.leftInner_self_eq_zero_iff (0 : F)).mpr rfl, star_zero,
      _root_.CStarModule.zero_op_smul]

/-- Definitional equation for `CStarModule.StarHom.zero`. -/
lemma zero_def :
    zero A B Ξ F = ⟨Hom.zero A B Ξ F, (zero A B Ξ F).map_star_leftInner_smul'⟩ := rfl

variable {A B Ξ F} in
@[simp, grind =]
lemma zero_apply (x : Ξ) : zero A B Ξ F x = 0 := rfl

end Zero

end StarHom

/-! ### Automatic `*-preservation` on genuine Hilbert `C*`-modules -/

section AutomaticStarHom
variable {A B Ξ F : Type*}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [PartialOrder A] [Norm A]
  [AddCommGroup Ξ] [Module ℂ Ξ] [SMul A Ξ] [Norm Ξ] [CStarModule A Ξ]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [PartialOrder B] [Norm B]
  [AddCommGroup F] [Module ℂ F] [SMul B F] [Norm F] [CStarModule B F]

/-- On genuine Hilbert `C*`-modules, conjugate symmetry `⟨x, y⟩* = ⟨y, x⟩` promotes every Hilbert
`C*`-module homomorphism (`CStarModule.IsHom`) to a Hilbert `C*`-module `*-homomorphism`
(`CStarModule.IsStarHom`). -/
lemma IsHom.isStarHom {H : Ξ → F} (hH : IsHom A B H) : IsStarHom A B H := by
  refine ⟨hH, fun x y z ↦ ?_⟩
  rw [CStarAlgebra.star_leftInner, CStarAlgebra.star_leftInner]
  exact hH.map_leftInner_smul y x z

/-- Equivalence of `CStarModule.IsStarHom` and `CStarModule.IsHom` on genuine Hilbert `C*`-modules.
-/
lemma isStarHom_iff_isHom {H : Ξ → F} : IsStarHom A B H ↔ IsHom A B H :=
  ⟨fun h ↦ h.isHom, fun h ↦ h.isStarHom⟩

/-- Upgrade a bundled Hilbert `C*`-module homomorphism `CStarModule.Hom A B Ξ F` between genuine
Hilbert `C*`-modules to a bundled `*-homomorphism` `CStarModule.StarHom A B Ξ F`. -/
def Hom.toStarHom (H : Hom A B Ξ F) : StarHom A B Ξ F where
  toHom := H
  map_star_leftInner_smul' := H.isHom_coe.isStarHom.map_star_leftInner_smul

/-- Definitional equation for `CStarModule.Hom.toStarHom`. -/
lemma Hom.toStarHom_def (H : Hom A B Ξ F) :
    H.toStarHom = ⟨H, H.isHom_coe.isStarHom.map_star_leftInner_smul⟩ := rfl

@[simp, grind =]
lemma Hom.toStarHom_apply (H : Hom A B Ξ F) (x : Ξ) : H.toStarHom x = H x := rfl

end AutomaticStarHom

/-! ### Concrete instantiations and negative benchmark -/

section SelfModule
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every non-unital `*-algebra` homomorphism `Φ : A →⋆ₙₐ[ℂ] B` between `C*`-algebras induces a
Hilbert `C*`-module homomorphism `A → B` between their left self-modules. -/
def ofNonUnitalStarAlgHom (Φ : A →⋆ₙₐ[ℂ] B) : Hom A B A B where
  toLinearMap :=
    { toFun := Φ
      map_add' := map_add Φ
      map_smul' := map_smul Φ }
  map_leftInner_smul' x y z := by
    simp only [leftInner_self_eq, smul_eq_mul, map_mul, map_star]

/-- Definitional equation for `CStarModule.ofNonUnitalStarAlgHom`. -/
lemma ofNonUnitalStarAlgHom_def (Φ : A →⋆ₙₐ[ℂ] B) :
    ofNonUnitalStarAlgHom Φ =
      ⟨⟨⟨Φ, map_add Φ⟩, map_smul Φ⟩, (ofNonUnitalStarAlgHom Φ).map_leftInner_smul'⟩ := rfl

@[simp, grind =]
lemma ofNonUnitalStarAlgHom_apply (Φ : A →⋆ₙₐ[ℂ] B) (x : A) :
    ofNonUnitalStarAlgHom Φ x = Φ x := rfl

/-- Every non-unital `*-algebra` homomorphism `Φ : A →⋆ₙₐ[ℂ] B` between `C*`-algebras induces a
Hilbert `C*`-module `*-homomorphism` `A → B` between their left self-modules. -/
def starHomOfNonUnitalStarAlgHom (Φ : A →⋆ₙₐ[ℂ] B) : StarHom A B A B :=
  (ofNonUnitalStarAlgHom Φ).toStarHom

/-- Definitional equation for `CStarModule.starHomOfNonUnitalStarAlgHom`. -/
lemma starHomOfNonUnitalStarAlgHom_def (Φ : A →⋆ₙₐ[ℂ] B) :
    starHomOfNonUnitalStarAlgHom Φ = (ofNonUnitalStarAlgHom Φ).toStarHom := rfl

@[simp, grind =]
lemma starHomOfNonUnitalStarAlgHom_apply (Φ : A →⋆ₙₐ[ℂ] B) (x : A) :
    starHomOfNonUnitalStarAlgHom Φ x = Φ x := rfl

end SelfModule

section ProdAndMatrix

/-- Left-factor inclusion `x ↦ (x, 0)` as a Hilbert `C*`-module `*-homomorphism` from the
self-module `A` into the direct-sum `C*`-algebra self-module `A × B` over distinct coefficient
`C*`-algebras `A` and `A × B`. -/
noncomputable def inlProdStarHom (A B : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    StarHom A (A × B) A (A × B) :=
  starHomOfNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl ℂ A B)

/-- Definitional equation for `CStarModule.inlProdStarHom`. -/
lemma inlProdStarHom_def (A B : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] :
    inlProdStarHom A B = starHomOfNonUnitalStarAlgHom (NonUnitalStarAlgHom.inl ℂ A B) := rfl

@[simp, grind =]
lemma inlProdStarHom_apply {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : A) :
    inlProdStarHom A B x = (x, 0) := rfl

/-- Non-degenerate Hilbert `C*`-module `*-homomorphism` `M ↦ (M, 0)` from the non-commutative
`2 × 2` matrix `C*`-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ` into its direct square. -/
noncomputable def inlMatrixTwoStarHom :
    StarHom (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ × CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  inlProdStarHom (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ)

/-- Definitional equation for `CStarModule.inlMatrixTwoStarHom`. -/
lemma inlMatrixTwoStarHom_def :
    inlMatrixTwoStarHom =
      inlProdStarHom (CStarMatrix (Fin 2) (Fin 2) ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ) := rfl

@[simp, grind =]
lemma inlMatrixTwoStarHom_apply (M : CStarMatrix (Fin 2) (Fin 2) ℂ) :
    inlMatrixTwoStarHom M = (M, 0) := rfl

/-- `CStarModule.inlMatrixTwoStarHom` is non-zero, sending the identity matrix `1` to `(1, 0) ≠ 0`.
-/
theorem inlMatrixTwoStarHom_one_ne_zero : inlMatrixTwoStarHom 1 ≠ 0 := by
  intro h
  have h1 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) = 0 := congrArg Prod.fst h
  have h00 : (1 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 = (0 : CStarMatrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congrFun (congrFun h1 0) 0
  simp at h00

/-- Concrete non-commuting matrix units `E₀₁` and `E₁₀` in the `C*`-algebra
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem exists_mul_ne_mul_cstarMatrix_fin_two :
    ∃ M N : CStarMatrix (Fin 2) (Fin 2) ℂ, M * N ≠ N * M := by
  let M : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))
  let N : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ))
  refine ⟨M, N, fun h ↦ ?_⟩
  have h00 : (M * N) 0 0 = (N * M) 0 0 := congrFun (congrFun h 0) 0
  simp [M, N, CStarMatrix.mul_apply, Fin.sum_univ_two] at h00

/-- Multiplication on `CStarMatrix (Fin 2) (Fin 2) ℂ` is not commutative. -/
theorem not_isMulCommutative_cstarMatrix_fin_two :
    ¬ IsMulCommutative (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨⟨hcomm⟩⟩
  obtain ⟨M, N, hne⟩ := exists_mul_ne_mul_cstarMatrix_fin_two
  exact hne (hcomm M N)

end ProdAndMatrix

section ComplexHilbertSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Every `ℂ`-linear isometry `U : E →ₗᵢ[ℂ] F` between complex inner product spaces defines a
bundled Hilbert `ℂ`-module homomorphism `CStarModule.Hom ℂ ℂ E F`. -/
def ofLinearIsometry (U : E →ₗᵢ[ℂ] F) : Hom ℂ ℂ E F where
  toLinearMap := U.toLinearMap
  map_leftInner_smul' x y z := by
    change U (CStarAlgebra.leftInner ℂ x y • z) = CStarAlgebra.leftInner ℂ (U x) (U y) • U z
    rw [U.map_smul, leftInner_complex_eq, leftInner_complex_eq, U.inner_map_map]

/-- Definitional equation for `CStarModule.ofLinearIsometry`. -/
lemma ofLinearIsometry_def (U : E →ₗᵢ[ℂ] F) :
    ofLinearIsometry U = ⟨U.toLinearMap, (ofLinearIsometry U).map_leftInner_smul'⟩ := rfl

@[simp, grind =]
lemma ofLinearIsometry_apply (U : E →ₗᵢ[ℂ] F) (x : E) :
    ofLinearIsometry U x = U x := rfl

/-- Every `ℂ`-linear isometry `U : E →ₗᵢ[ℂ] F` between complex inner product spaces defines a
bundled Hilbert `ℂ`-module `*-homomorphism` `CStarModule.StarHom ℂ ℂ E F`. -/
noncomputable def starHomOfLinearIsometry (U : E →ₗᵢ[ℂ] F) : StarHom ℂ ℂ E F :=
  (ofLinearIsometry U).toStarHom

/-- Definitional equation for `CStarModule.starHomOfLinearIsometry`. -/
lemma starHomOfLinearIsometry_def (U : E →ₗᵢ[ℂ] F) :
    starHomOfLinearIsometry U = (ofLinearIsometry U).toStarHom := rfl

@[simp, grind =]
lemma starHomOfLinearIsometry_apply (U : E →ₗᵢ[ℂ] F) (x : E) :
    starHomOfLinearIsometry U x = U x := rfl

end ComplexHilbertSpace

section NegativeBenchmark

/-- Doubling `z ↦ (2 : ℂ) • z` on `ℂ` is `ℂ`-linear. -/
theorem isLinearMap_two_smul_id_complex :
    IsLinearMap ℂ (fun z : ℂ ↦ (2 : ℂ) • z) where
  map_add x y := smul_add (2 : ℂ) x y
  map_smul c x := smul_comm (2 : ℂ) c x

/-- Doubling `z ↦ (2 : ℂ) • z` on `ℂ` is not a Hilbert `C*`-module homomorphism, since
`H (⟨1, 1⟩ • 1) = 2` whereas `⟨H 1, H 1⟩ • H 1 = 8`. -/
theorem not_isHom_two_smul_id_complex :
    ¬ IsHom ℂ ℂ (fun z : ℂ ↦ (2 : ℂ) • z) := by
  intro h
  have h111 := h.map_leftInner_smul 1 1 1
  simp only [leftInner_self_eq, star_one, mul_one, smul_eq_mul] at h111
  norm_num [Complex.ext_iff] at h111

end NegativeBenchmark

end CStarModule

end Papers.arxiv_2503_18209
