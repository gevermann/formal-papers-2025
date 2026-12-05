/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Jordan homomorphisms of
   triangular algebras over noncommutative algebras", arXiv:2509.17090 (v1),
   https://arxiv.org/abs/2509.17090. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17090.RootVanishing

import Mathlib.Tactic.NoncommRing

/-!
# Isomorphism for `U^0(T_n(R))` (`arXiv:2509.17090v1`, Section 2)

Formalization of Proposition 1 from Section 2 of `arXiv:2509.17090v1` (Oksana
Bezushchak, *Jordan homomorphisms of triangular algebras over noncommutative algebras*): the
canonical `Φ`-algebra homomorphism
`\pi^0 : U^0(T_n(R)) \to S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` is a ring and
`Φ`-linear isomorphism, without any additive torsion restriction.

## Main declarations

* `Papers.arxiv_2509_17090.symmDiagTriZeroIncl`, `Papers.arxiv_2509_17090.piZero`,
  `Papers.arxiv_2509_17090.piZero_surjective`: inclusion
  `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle \hookrightarrow`
  `S\langle A \oplus A^{\mathrm{op}}\rangle`, restriction `\pi^0`, and surjectivity of `\pi^0`.
* `Papers.arxiv_2509_17090.uStrictSubmodule`,
  `Papers.arxiv_2509_17090.uZeroSubalgebra_toSubmodule_eq_diag_sup_strict`,
  `Papers.arxiv_2509_17090.diagIdem_mul_mem_uStrictSubmodule_mul_diagIdem_eq_zero`: the ideal-like
  submodule `U_+` of words involving strictly upper-triangular generators and Peirce vanishing
  `u(e_p) w u(e_p) = 0`.
* `Papers.arxiv_2509_17090.piZero_injective`, `Papers.arxiv_2509_17090.piZero_bijective`,
  `Papers.arxiv_2509_17090.piZeroSymm`, `Papers.arxiv_2509_17090.piZeroRingEquiv`,
  `piZeroLinearEquiv`: injectivity and bijectivity of `\pi^0` and the induced inverse and
  bundled equivalences.
* `Papers.arxiv_2509_17090.universalEnvelopeProp_fin_two_matrix_int_witness`: intended-domain
  noncommutative witness over `ℤ` and `Matrix (Fin 2) (Fin 2) ℤ`.

## Source correspondence

* `Jordan_hom_triangular_alg.tex` (Section 2, lines 247–253 and
  376–417):
  * `\label{P1}`: `Papers.arxiv_2509_17090.symmDiagTriZeroIncl`,
    `Papers.arxiv_2509_17090.piZero`, `Papers.arxiv_2509_17090.piZero_surjective`,
    `Papers.arxiv_2509_17090.uStrictSubmodule`,
    `Papers.arxiv_2509_17090.diagIdem_mul_mem_uStrictSubmodule_mul_diagIdem_eq_zero`,
    `Papers.arxiv_2509_17090.piZero_injective`, `Papers.arxiv_2509_17090.piZero_bijective`,
    `Papers.arxiv_2509_17090.piZeroRingEquiv`, `Papers.arxiv_2509_17090.piZeroLinearEquiv`.

## Formalization Notes

None for Proposition 1. See `README.md#formalization-notes` for
`Φ`-linearity of Jordan homomorphisms in Section 1.
-/

@[expose] public section

namespace Papers.arxiv_2509_17090

open Matrix UniversalSpecialEnvelope
open scoped UniversalSpecialEnvelope

/-! ### 1. Restriction `\pi^0` and surjectivity -/

section Prop1

section PiZeroConstruction
variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- Embedding of elements of `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle` into
`S\langle A \oplus A^{\mathrm{op}}\rangle`. -/
theorem symmDiagTriZeroIncl_mem
    (p : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ)
    (hp : p ∈ symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    ((p.1 : upperTriangularSubalgebra Φ n R),
      MulOpposite.op ((MulOpposite.unop p.2 : triZeroSubalgebra Φ n R) :
        upperTriangularSubalgebra Φ n R)) ∈
      symmetricDiagSubalgebra Φ (upperTriangularSubalgebra Φ n R) := by
  rw [mem_symmetricDiagSubalgebra_iff] at hp
  induction hp using Algebra.adjoin_induction with
  | mem _ hy => rcases hy with ⟨a, rfl⟩; exact symmDiagPair_mem_symmetricDiagSubalgebra Φ a.1
  | algebraMap r =>
    have hr : ((algebraMap Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) r).1.1,
        MulOpposite.op (MulOpposite.unop
          (algebraMap Φ (triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ) r).2).1) =
        algebraMap Φ (upperTriangularSubalgebra Φ n R ×
          (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ) r := by ext <;> simp
    rw [hr]; exact Subalgebra.algebraMap_mem _ r
  | add _ _ _ _ ih1 ih2 => exact add_mem ih1 ih2
  | mul _ _ _ _ ih1 ih2 => change (_ * _, MulOpposite.op (_ * _)) ∈ _; exact mul_mem ih1 ih2

/-- Canonical embedding `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle →ₐ[Φ]
S\langle A \oplus A^{\mathrm{op}}\rangle`. -/
def symmDiagTriZeroIncl :
    symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₐ[Φ]
      symmetricDiagSubalgebra Φ (upperTriangularSubalgebra Φ n R) where
  toFun x := ⟨(x.1.1.1, MulOpposite.op (MulOpposite.unop x.1.2).1),
    symmDiagTriZeroIncl_mem Φ n R x.1 x.2⟩
  map_one' := Subtype.ext (by ext <;> rfl)
  map_mul' _ _ := Subtype.ext (by ext <;> rfl)
  map_zero' := Subtype.ext (by ext <;> rfl)
  map_add' _ _ := Subtype.ext (by ext <;> rfl)
  commutes' r := Subtype.ext (by ext <;> simp)

/-- Explicit definition of `Papers.arxiv_2509_17090.symmDiagTriZeroIncl`. -/
theorem symmDiagTriZeroIncl_def (x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    (symmDiagTriZeroIncl Φ n R x :
      upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ) =
      ((x : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).1.1,
        MulOpposite.op (MulOpposite.unop
          (x : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).2).1) := rfl

@[simp, grind =]
theorem coe_symmDiagTriZeroIncl_apply (x : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    (symmDiagTriZeroIncl Φ n R x :
      upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ) =
      ((x : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).1.1,
        MulOpposite.op (MulOpposite.unop
          (x : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).2).1) := rfl

@[simp, grind =]
theorem symmDiagTriZeroIncl_symmDiagMap (a : triZeroSubalgebra Φ n R) :
    symmDiagTriZeroIncl Φ n R (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) =
      symmDiagMap Φ (upperTriangularSubalgebra Φ n R) a.1 :=
  Subtype.ext (by ext <;> simp)

variable {Φ n R}

/-- `Papers.arxiv_2509_17090.symmDiagTriZeroIncl` is injective. -/
theorem symmDiagTriZeroIncl_injective : Function.Injective (symmDiagTriZeroIncl Φ n R) := by
  intro x y hxy
  have hcoe := congrArg (fun z : symmetricDiagSubalgebra Φ (upperTriangularSubalgebra Φ n R) ↦
    (z : upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ)) hxy
  rw [coe_symmDiagTriZeroIncl_apply, coe_symmDiagTriZeroIncl_apply] at hcoe
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg
    (fun p : upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ ↦ p.1) hcoe))
    (MulOpposite.unop_injective (Subtype.ext (congrArg
      (fun p : upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ ↦
        MulOpposite.unop p.2) hcoe))))

/-- For every `x ∈ U^0(A)`, `\pi(x)` lies in the image of
`Papers.arxiv_2509_17090.symmDiagTriZeroIncl`. -/
theorem pi_mem_range_symmDiagTriZeroIncl
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    ∃ y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R),
      symmDiagTriZeroIncl Φ n R y = pi Φ (upperTriangularSubalgebra Φ n R) x := by
  rw [mem_uZeroSubalgebra_iff] at hx
  induction hx using NonUnitalAlgebra.adjoin_induction with
  | mem _ ha =>
    rcases ha with ⟨a, ha, rfl⟩
    exact ⟨symmDiagMap Φ (triZeroSubalgebra Φ n R) ⟨a, ha⟩, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨y₁, hy₁⟩; rcases ih2 with ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, by rw [map_add, map_add, hy₁, hy₂]⟩
  | zero => exact ⟨0, by simp⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨y₁, hy₁⟩; rcases ih2 with ⟨y₂, hy₂⟩
    exact ⟨y₁ * y₂, by rw [map_mul, map_mul, hy₁, hy₂]⟩
  | smul r _ _ ih =>
    rcases ih with ⟨y, hy⟩; exact ⟨r • y, by rw [map_smul, map_smul, hy]⟩

/-- The first coordinate of `\pi(x)` lies in `T_n^0(R)` for every `x ∈ U^0(A)`. -/
theorem pi_fst_mem_triZeroSubalgebra
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    (pi Φ (upperTriangularSubalgebra Φ n R) x :
      upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ).1 ∈
        triZeroSubalgebra Φ n R := by
  rcases pi_mem_range_symmDiagTriZeroIncl hx with ⟨y, hy⟩
  rw [← hy, coe_symmDiagTriZeroIncl_apply]
  exact (y : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).1.2

/-- The opposite coordinate of `\pi(x)` lies in `T_n^0(R)` for every `x ∈ U^0(A)`. -/
theorem pi_unop_snd_mem_triZeroSubalgebra
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    MulOpposite.unop (pi Φ (upperTriangularSubalgebra Φ n R) x :
      upperTriangularSubalgebra Φ n R × (upperTriangularSubalgebra Φ n R)ᵐᵒᵖ).2 ∈
        triZeroSubalgebra Φ n R := by
  rcases pi_mem_range_symmDiagTriZeroIncl hx with ⟨y, hy⟩
  rw [← hy, coe_symmDiagTriZeroIncl_apply]
  exact (MulOpposite.unop (y : triZeroSubalgebra Φ n R × (triZeroSubalgebra Φ n R)ᵐᵒᵖ).2).2

variable (Φ n R)

/-- Restriction `\pi^0 : U^0(A) →ₙₐ[Φ] S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle` of `\pi`.
-/
noncomputable def piZero :
    uZeroSubalgebra Φ n R →ₙₐ[Φ] symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) where
  toFun x := Classical.choose (pi_mem_range_symmDiagTriZeroIncl x.2)
  map_smul' r x := symmDiagTriZeroIncl_injective <| by
    have h1 := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl (r • x).2)
    have h2 := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl x.2)
    change symmDiagTriZeroIncl Φ n R _ = symmDiagTriZeroIncl Φ n R _
    rw [h1, map_smul, h2, SetLike.val_smul, map_smul, MonoidHom.id_apply]
  map_zero' := symmDiagTriZeroIncl_injective <| by
    have h0 := Classical.choose_spec
      (pi_mem_range_symmDiagTriZeroIncl (0 : uZeroSubalgebra Φ n R).2)
    change symmDiagTriZeroIncl Φ n R _ = symmDiagTriZeroIncl Φ n R 0
    rw [h0, map_zero, ZeroMemClass.coe_zero, map_zero]
  map_add' x y := symmDiagTriZeroIncl_injective <| by
    have hxy := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl (x + y).2)
    have hx := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl x.2)
    have hy := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl y.2)
    change symmDiagTriZeroIncl Φ n R _ = symmDiagTriZeroIncl Φ n R (_ + _)
    rw [hxy, map_add, hx, hy, AddMemClass.coe_add, map_add]
  map_mul' x y := symmDiagTriZeroIncl_injective <| by
    have hxy := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl (x * y).2)
    have hx := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl x.2)
    have hy := Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl y.2)
    change symmDiagTriZeroIncl Φ n R _ = symmDiagTriZeroIncl Φ n R (_ * _)
    rw [hxy, map_mul, hx, hy, MulMemClass.coe_mul, map_mul]

/-- Explicit definition of `Papers.arxiv_2509_17090.piZero`. -/
theorem piZero_def (x : uZeroSubalgebra Φ n R) :
    piZero Φ n R x = Classical.choose (pi_mem_range_symmDiagTriZeroIncl x.2) := rfl

@[simp, grind =]
theorem symmDiagTriZeroIncl_piZero (x : uZeroSubalgebra Φ n R) :
    symmDiagTriZeroIncl Φ n R (piZero Φ n R x) = pi Φ (upperTriangularSubalgebra Φ n R) x.1 :=
  Classical.choose_spec (pi_mem_range_symmDiagTriZeroIncl x.2)

@[simp, grind =]
theorem piZero_u (a : triZeroSubalgebra Φ n R) :
    piZero Φ n R ⟨u Φ (upperTriangularSubalgebra Φ n R) a.1, u_mem_uZeroSubalgebra a.2⟩ =
      symmDiagMap Φ (triZeroSubalgebra Φ n R) a :=
  symmDiagTriZeroIncl_injective (by simp)

/-- `\pi^0` is surjective onto `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle`. -/
theorem piZero_surjective : Function.Surjective (piZero Φ n R) := by
  intro y
  have hy : y ∈ NonUnitalAlgebra.adjoin Φ
      (Set.range (symmDiagMap Φ (triZeroSubalgebra Φ n R))) := by
    rw [nonUnitalAdjoin_range_symmDiagMap]; trivial
  induction hy using NonUnitalAlgebra.adjoin_induction with
  | mem _ ha =>
    rcases ha with ⟨a, rfl⟩
    exact ⟨⟨u Φ _ a.1, u_mem_uZeroSubalgebra a.2⟩, piZero_u Φ n R a⟩
  | add _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨x₁, hx₁⟩; rcases ih2 with ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
  | zero => exact ⟨0, map_zero _⟩
  | mul _ _ _ _ ih1 ih2 =>
    rcases ih1 with ⟨x₁, hx₁⟩; rcases ih2 with ⟨x₂, hx₂⟩
    exact ⟨x₁ * x₂, by rw [map_mul, hx₁, hx₂]⟩
  | smul r _ _ ih =>
    rcases ih with ⟨x, hx⟩
    exact ⟨r • x, by rw [NonUnitalAlgHom.map_smul, MonoidHom.id_apply, hx]⟩

end PiZeroConstruction

/-! ### 2. The strict submodule `U_+`, injectivity of `\pi^0`, and `\label{P1}` -/

section StrictSubmoduleAndKernel
variable (Φ n R : Type*) [CommRing Φ] [Fintype n] [LinearOrder n] [Ring R] [Algebra Φ R]

/-- The `Φ`-submodule `U_+` of `U(T_n(R))` spanned by length-`1`, `2`, and `3` products of
`TriZeroGen` images containing at least one strictly upper-triangular generator. -/
def uStrictSubmodule :
    Submodule Φ (UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)) :=
  Submodule.span Φ
    {x | (∃ g₁ : TriZeroGen n R, g₁.IsStrict ∧
          x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1) ∨
      (∃ g₁ g₂ : TriZeroGen n R, (g₁.IsStrict ∨ g₂.IsStrict) ∧
        x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1 *
          u Φ (upperTriangularSubalgebra Φ n R) (g₂.val Φ).1) ∨
      (∃ g₁ g₂ g₃ : TriZeroGen n R, (g₁.IsStrict ∨ g₂.IsStrict ∨ g₃.IsStrict) ∧
        x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1 *
          u Φ (upperTriangularSubalgebra Φ n R) (g₂.val Φ).1 *
          u Φ (upperTriangularSubalgebra Φ n R) (g₃.val Φ).1)}

/-- Explicit definition of `Papers.arxiv_2509_17090.uStrictSubmodule`. -/
theorem uStrictSubmodule_def :
    uStrictSubmodule Φ n R = Submodule.span Φ
      {x | (∃ g₁ : TriZeroGen n R, g₁.IsStrict ∧
            x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1) ∨
        (∃ g₁ g₂ : TriZeroGen n R, (g₁.IsStrict ∨ g₂.IsStrict) ∧
          x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1 *
            u Φ (upperTriangularSubalgebra Φ n R) (g₂.val Φ).1) ∨
        (∃ g₁ g₂ g₃ : TriZeroGen n R, (g₁.IsStrict ∨ g₂.IsStrict ∨ g₃.IsStrict) ∧
          x = u Φ (upperTriangularSubalgebra Φ n R) (g₁.val Φ).1 *
            u Φ (upperTriangularSubalgebra Φ n R) (g₂.val Φ).1 *
            u Φ (upperTriangularSubalgebra Φ n R) (g₃.val Φ).1)} := rfl

variable {Φ n R}

/-- `U_+ ≤ U^0(A)` as `Φ`-submodules of `U(T_n(R))`. -/
theorem uStrictSubmodule_le_uZeroSubalgebra :
    uStrictSubmodule Φ n R ≤ (uZeroSubalgebra Φ n R).toSubmodule := by
  rw [uStrictSubmodule_def, Submodule.span_le]
  rintro x (⟨g₁, _, rfl⟩ | ⟨g₁, g₂, _, rfl⟩ | ⟨g₁, g₂, g₃, _, rfl⟩)
  · exact u_mem_uZeroSubalgebra (g₁.val Φ).2
  · exact (uZeroSubalgebra Φ n R).mul_mem (u_mem_uZeroSubalgebra (g₁.val Φ).2)
      (u_mem_uZeroSubalgebra (g₂.val Φ).2)
  · exact (uZeroSubalgebra Φ n R).mul_mem ((uZeroSubalgebra Φ n R).mul_mem
      (u_mem_uZeroSubalgebra (g₁.val Φ).2) (u_mem_uZeroSubalgebra (g₂.val Φ).2))
      (u_mem_uZeroSubalgebra (g₃.val Φ).2)

private lemma triple_gen_mem_diag_sup_strict (g₁ g₂ g₃ : TriZeroGen n R) :
    u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1 ∈
      Submodule.span Φ (Set.range (fun i : n ↦
        u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i))) ⊔ uStrictSubmodule Φ n R := by
  by_cases hs : g₁.IsStrict ∨ g₂.IsStrict ∨ g₃.IsStrict
  · refine Submodule.mem_sup_right ?_
    rw [uStrictSubmodule_def]; exact Submodule.subset_span (Or.inr (Or.inr ⟨g₁, g₂, g₃, hs, rfl⟩))
  · cases g₁ with
    | strict => exact absurd (Or.inl trivial) hs
    | diag i₁ =>
      cases g₂ with
      | strict => exact absurd (Or.inr (Or.inl trivial)) hs
      | diag i₂ =>
        cases g₃ with
        | strict => exact absurd (Or.inr (Or.inr trivial)) hs
        | diag i₃ =>
          simp only [TriZeroGen.val_diag]
          by_cases h12 : i₁ = i₂
          · subst h12; rw [u_diagIdem_mul_self]
            by_cases h13 : i₁ = i₃
            · subst h13; rw [u_diagIdem_mul_self]
              exact Submodule.mem_sup_left (Submodule.subset_span ⟨i₁, rfl⟩)
            · rw [u_diagIdem_mul_of_ne h13]; exact Submodule.zero_mem _
          · rw [u_diagIdem_mul_of_ne h12, zero_mul]; exact Submodule.zero_mem _

/-- Decomposition `U^0(A) = \mathrm{span}_\Phi\{u(e_i)\} \sqcup U_+`. -/
theorem uZeroSubalgebra_toSubmodule_eq_diag_sup_strict :
    (uZeroSubalgebra Φ n R).toSubmodule =
      Submodule.span Φ (Set.range (fun i : n ↦
        u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i))) ⊔ uStrictSubmodule Φ n R := by
  refine le_antisymm ?_ (sup_le ?_ uStrictSubmodule_le_uZeroSubalgebra)
  · rw [uZeroSubalgebra_toSubmodule_eq_tripleSpan, uTriZeroTripleSubmodule_def, Submodule.span_le]
    rintro _ ⟨a, b, c, rfl⟩
    exact triple_u_mem_of_gen triple_gen_mem_diag_sup_strict a b c
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact u_mem_uZeroSubalgebra (diagIdem_mem_triZeroSubalgebra i)

/-- Every element of `U^0(A)` decomposes as a `Φ`-linear combination of `{u(e_i)}` plus an
element of `U_+`. -/
theorem uZeroSubalgebra_eq_diag_add_strict
    {x : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hx : x ∈ uZeroSubalgebra Φ n R) :
    ∃ c : n → Φ, ∃ w ∈ uStrictSubmodule Φ n R,
      x = (∑ i : n, c i • u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i)) + w := by
  have hx' : x ∈ Submodule.span Φ (Set.range (fun i : n ↦
      u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R i))) ⊔ uStrictSubmodule Φ n R := by
    rw [← uZeroSubalgebra_toSubmodule_eq_diag_sup_strict]; exact hx
  rcases Submodule.mem_sup.mp hx' with ⟨y, hy, w, hw, rfl⟩
  rcases (Submodule.mem_span_range_iff_exists_fun Φ).mp hy with ⟨c, rfl⟩
  exact ⟨c, w, hw, rfl⟩
private lemma u_triSingle_eq_diagIdem_peirce {i j : n} (hij : i < j) (r : R) :
    u Φ _ (triSingle Φ hij.le r) =
      u Φ _ (diagIdem Φ R i) * u Φ _ (triSingle Φ hij.le r) * u Φ _ (diagIdem Φ R j) +
      u Φ _ (diagIdem Φ R j) * u Φ _ (triSingle Φ hij.le r) * u Φ _ (diagIdem Φ R i) := by
  rw [← u_mul_add_mul, diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_same,
    diagIdem_mul_triSingle_of_ne hij.ne.symm hij.le, zero_mul, add_zero]

private lemma diagIdem_mul_strict_one_mul_diagIdem {i j : n} (hij : i < j) (r : R) (p : n) :
    u Φ _ (diagIdem Φ R p) * u Φ _ (triSingle Φ hij.le r) * u Φ _ (diagIdem Φ R p) = 0 := by
  rw [u_mul_mul_self]
  by_cases hpi : p = i
  · subst hpi; rw [diagIdem_mul_triSingle_same, triSingle_mul_diagIdem_of_ne hij.le hij.ne.symm,
      map_zero]
  · rw [diagIdem_mul_triSingle_of_ne hpi hij.le, zero_mul, map_zero]

private lemma diag_peirce2_zero {l₁ r₁ l₂ r₂ p : n}
    (x₁ x₂ : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R))
    (h : ¬(p = l₁ ∧ r₁ = l₂ ∧ r₂ = p)) :
    u Φ _ (diagIdem Φ R p) * ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
      (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂))) *
      u Φ _ (diagIdem Φ R p) = 0 := by
  by_cases hA : p = l₁
  · by_cases hB : r₁ = l₂
    · by_cases hC : r₂ = p
      · exact absurd ⟨hA, hB, hC⟩ h
      · have hmul : u Φ _ (diagIdem Φ R p) *
            ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
            (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂))) *
            u Φ _ (diagIdem Φ R p) =
            u Φ _ (diagIdem Φ R p) * (u Φ _ (diagIdem Φ R l₁) * x₁ *
              u Φ _ (diagIdem Φ R r₁)) * (u Φ _ (diagIdem Φ R l₂) * x₂) *
              (u Φ _ (diagIdem Φ R r₂) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
        rw [hmul, u_diagIdem_mul_of_ne hC, mul_zero]
    · have hmul : u Φ _ (diagIdem Φ R p) *
          ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
          (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂))) *
          u Φ _ (diagIdem Φ R p) =
          (u Φ _ (diagIdem Φ R p) * u Φ _ (diagIdem Φ R l₁) * x₁) *
            (u Φ _ (diagIdem Φ R r₁) * u Φ _ (diagIdem Φ R l₂)) *
            (x₂ * u Φ _ (diagIdem Φ R r₂) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
      rw [hmul, u_diagIdem_mul_of_ne hB, mul_zero, zero_mul]
  · have hmul : u Φ _ (diagIdem Φ R p) *
        ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
        (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂))) *
        u Φ _ (diagIdem Φ R p) =
        (u Φ _ (diagIdem Φ R p) * u Φ _ (diagIdem Φ R l₁)) *
          (x₁ * u Φ _ (diagIdem Φ R r₁) * (u Φ _ (diagIdem Φ R l₂) * x₂ *
            u Φ _ (diagIdem Φ R r₂)) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
    rw [hmul, u_diagIdem_mul_of_ne hA, zero_mul]

private lemma diag_peirce3_zero {l₁ r₁ l₂ r₂ l₃ r₃ p : n}
    (x₁ x₂ x₃ : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R))
    (h : ¬(p = l₁ ∧ r₁ = l₂ ∧ r₂ = l₃ ∧ r₃ = p)) :
    u Φ _ (diagIdem Φ R p) * ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
      (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂)) *
      (u Φ _ (diagIdem Φ R l₃) * x₃ * u Φ _ (diagIdem Φ R r₃))) *
      u Φ _ (diagIdem Φ R p) = 0 := by
  by_cases hA : p = l₁
  · by_cases hB : r₁ = l₂
    · by_cases hC : r₂ = l₃
      · by_cases hD : r₃ = p
        · exact absurd ⟨hA, hB, hC, hD⟩ h
        · have hmul : u Φ _ (diagIdem Φ R p) *
              ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
              (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂)) *
              (u Φ _ (diagIdem Φ R l₃) * x₃ * u Φ _ (diagIdem Φ R r₃))) *
              u Φ _ (diagIdem Φ R p) =
              u Φ _ (diagIdem Φ R p) * (u Φ _ (diagIdem Φ R l₁) * x₁ *
                u Φ _ (diagIdem Φ R r₁)) * (u Φ _ (diagIdem Φ R l₂) * x₂ *
                u Φ _ (diagIdem Φ R r₂)) * (u Φ _ (diagIdem Φ R l₃) * x₃) *
                (u Φ _ (diagIdem Φ R r₃) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
          rw [hmul, u_diagIdem_mul_of_ne hD, mul_zero]
      · have hmul : u Φ _ (diagIdem Φ R p) *
            ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
            (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂)) *
            (u Φ _ (diagIdem Φ R l₃) * x₃ * u Φ _ (diagIdem Φ R r₃))) *
            u Φ _ (diagIdem Φ R p) =
            (u Φ _ (diagIdem Φ R p) * (u Φ _ (diagIdem Φ R l₁) * x₁ *
              u Φ _ (diagIdem Φ R r₁)) * u Φ _ (diagIdem Φ R l₂) * x₂) *
              (u Φ _ (diagIdem Φ R r₂) * u Φ _ (diagIdem Φ R l₃)) *
              (x₃ * u Φ _ (diagIdem Φ R r₃) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
        rw [hmul, u_diagIdem_mul_of_ne hC, mul_zero, zero_mul]
    · have hmul : u Φ _ (diagIdem Φ R p) *
          ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
          (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂)) *
          (u Φ _ (diagIdem Φ R l₃) * x₃ * u Φ _ (diagIdem Φ R r₃))) *
          u Φ _ (diagIdem Φ R p) =
          (u Φ _ (diagIdem Φ R p) * u Φ _ (diagIdem Φ R l₁) * x₁) *
            (u Φ _ (diagIdem Φ R r₁) * u Φ _ (diagIdem Φ R l₂)) *
            (x₂ * u Φ _ (diagIdem Φ R r₂) * (u Φ _ (diagIdem Φ R l₃) * x₃ *
              u Φ _ (diagIdem Φ R r₃)) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
      rw [hmul, u_diagIdem_mul_of_ne hB, mul_zero, zero_mul]
  · have hmul : u Φ _ (diagIdem Φ R p) *
        ((u Φ _ (diagIdem Φ R l₁) * x₁ * u Φ _ (diagIdem Φ R r₁)) *
        (u Φ _ (diagIdem Φ R l₂) * x₂ * u Φ _ (diagIdem Φ R r₂)) *
        (u Φ _ (diagIdem Φ R l₃) * x₃ * u Φ _ (diagIdem Φ R r₃))) *
        u Φ _ (diagIdem Φ R p) =
        (u Φ _ (diagIdem Φ R p) * u Φ _ (diagIdem Φ R l₁)) *
          (x₁ * u Φ _ (diagIdem Φ R r₁) * (u Φ _ (diagIdem Φ R l₂) * x₂ *
            u Φ _ (diagIdem Φ R r₂)) * (u Φ _ (diagIdem Φ R l₃) * x₃ *
            u Φ _ (diagIdem Φ R r₃)) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
    rw [hmul, u_diagIdem_mul_of_ne hA, zero_mul]

omit [Fintype n] in
private lemma strict_pair_peirce_impossible {i j k l p l₁ r₁ l₂ r₂ : n}
    (hij : i < j) (hkl : k < l) (hne : ¬(i = k ∧ j = l))
    (hlr₁ : (l₁ = i ∧ r₁ = j) ∨ (l₁ = j ∧ r₁ = i))
    (hlr₂ : (l₂ = k ∧ r₂ = l) ∨ (l₂ = l ∧ r₂ = k)) :
    ¬(p = l₁ ∧ r₁ = l₂ ∧ r₂ = p) := by
  rintro ⟨hp, hrl, hC⟩
  rcases hlr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hlr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lt_irrefl _ (hij.trans (lt_of_eq_of_lt hrl (lt_of_lt_of_eq hkl (hC.trans hp))))
  · exact hne ⟨(hC.trans hp).symm, hrl⟩
  · exact hne ⟨hrl, (hC.trans hp).symm⟩
  · exact lt_irrefl _ (hkl.trans (lt_of_eq_of_lt hrl.symm
      (lt_of_lt_of_eq hij (hp.symm.trans hC.symm))))

private lemma diagIdem_mul_strict_two_mul_diagIdem (g₁ g₂ : TriZeroGen n R)
    (hs : g₁.IsStrict ∨ g₂.IsStrict) (p : n) :
    u Φ _ (diagIdem Φ R p) * (u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1) *
      u Φ _ (diagIdem Φ R p) = 0 := by
  cases g₁ with
  | diag k =>
    cases g₂ with
    | diag l => rcases hs with h | h <;> exact absurd h (by simp)
    | strict hkl r =>
      simp only [TriZeroGen.val_diag, TriZeroGen.val_strict]; rw [← mul_assoc]
      by_cases hpk : p = k
      · subst hpk; rw [u_diagIdem_mul_self]; exact diagIdem_mul_strict_one_mul_diagIdem hkl r p
      · rw [u_diagIdem_mul_of_ne hpk, zero_mul, zero_mul]
  | @strict i j hij r₁ =>
    cases g₂ with
    | diag k =>
      simp only [TriZeroGen.val_strict, TriZeroGen.val_diag]
      have heq : u Φ _ (diagIdem Φ R p) *
          (u Φ _ (triSingle Φ hij.le r₁) * u Φ _ (diagIdem Φ R k)) *
          u Φ _ (diagIdem Φ R p) =
          u Φ _ (diagIdem Φ R p) * u Φ _ (triSingle Φ hij.le r₁) *
            (u Φ _ (diagIdem Φ R k) * u Φ _ (diagIdem Φ R p)) := by noncomm_ring
      rw [heq]
      by_cases hkp : k = p
      · subst hkp; rw [u_diagIdem_mul_self]
        exact diagIdem_mul_strict_one_mul_diagIdem hij r₁ k
      · rw [u_diagIdem_mul_of_ne hkp, mul_zero]
    | @strict k l hkl r₂ =>
      simp only [TriZeroGen.val_strict]
      by_cases heq : i = k ∧ j = l
      · rcases heq with ⟨rfl, rfl⟩
        rw [u_rootPiece_mul_self_eq_zero hij r₁ r₂, mul_zero, zero_mul]
      · rw [u_triSingle_eq_diagIdem_peirce hij r₁, u_triSingle_eq_diagIdem_peirce hkl r₂]
        simp only [mul_add, add_mul]
        rw [diag_peirce2_zero _ _ (strict_pair_peirce_impossible hij hkl heq
            (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)),
          diag_peirce2_zero _ _ (strict_pair_peirce_impossible hij hkl heq
            (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)),
          diag_peirce2_zero _ _ (strict_pair_peirce_impossible hij hkl heq
            (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)),
          diag_peirce2_zero _ _ (strict_pair_peirce_impossible hij hkl heq
            (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩))]
        simp only [add_zero]

omit [Fintype n] in
private lemma strict_triangle_peirce_impossible {i₁ j₁ i₂ j₂ i₃ j₃ : n}
    (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (h₃ : i₃ < j₃)
    (h12 : j₁ = i₂ ∨ j₂ = i₁) (h23 : j₂ = i₃ ∨ j₃ = i₂) (p : n) {l₁ r₁ l₂ r₂ l₃ r₃ : n}
    (hlr₁ : (l₁ = i₁ ∧ r₁ = j₁) ∨ (l₁ = j₁ ∧ r₁ = i₁))
    (hlr₂ : (l₂ = i₂ ∧ r₂ = j₂) ∨ (l₂ = j₂ ∧ r₂ = i₂))
    (hlr₃ : (l₃ = i₃ ∧ r₃ = j₃) ∨ (l₃ = j₃ ∧ r₃ = i₃)) :
    ¬(p = l₁ ∧ r₁ = l₂ ∧ r₂ = l₃ ∧ r₃ = p) := by
  rintro ⟨hp, h12', h23', hC⟩
  have h31 : r₃ = l₁ := hC.trans hp
  rcases hlr₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hlr₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hlr₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lt_irrefl _ (h₁.trans (lt_of_eq_of_lt h12' (h₂.trans (lt_of_eq_of_lt h23'
        (lt_of_lt_of_eq h₃ h31)))))
    · rcases h23 with h23 | h23
      · exact h₃.ne (h23.symm.trans h23')
      · exact h₂.ne (h23'.trans h23).symm
  · rcases h12 with h12 | h12
    · exact h₂.ne (h12.symm.trans h12')
    · exact h₁.ne (h12'.trans h12).symm
  · rcases h12 with h12 | h12
    · exact h₁.ne (h12'.trans h12.symm)
    · exact h₂.ne (h12'.symm.trans h12.symm)
  · rcases hlr₃ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases h12 with h12 | h12
      · exact lt_irrefl _ (lt_of_eq_of_lt h12 (h₂.trans (lt_of_eq_of_lt h12'.symm h₁)))
      · rcases h23 with h23 | h23
        · exact lt_irrefl _ (lt_of_lt_of_eq h₂ (h23.trans h23'.symm))
        · exact lt_irrefl _ (lt_of_lt_of_eq h₃ (h23.trans h23'))
    · exact lt_irrefl _ (h₁.trans (lt_of_eq_of_lt h31.symm (h₃.trans (lt_of_eq_of_lt h23'.symm
        (lt_of_lt_of_eq h₂ h12'.symm)))))

private lemma diag_strict_diag_strict_zero {i₁ j₁ i₃ j₃ : n} (h₁ : i₁ < j₁) (h₃ : i₃ < j₃)
    (r₁ r₃ : R) (k p : n) :
    u Φ _ (diagIdem Φ R p) * (u Φ _ (triSingle Φ h₁.le r₁) * u Φ _ (diagIdem Φ R k) *
      u Φ _ (triSingle Φ h₃.le r₃)) * u Φ _ (diagIdem Φ R p) = 0 := by
  let A := upperTriangularSubalgebra Φ n R
  have hswap : u Φ A (triSingle Φ h₁.le r₁) * u Φ A (diagIdem Φ R k) =
      u Φ A (triSingle Φ h₁.le r₁ * diagIdem Φ R k + diagIdem Φ R k * triSingle Φ h₁.le r₁) -
        u Φ A (diagIdem Φ R k) * u Φ A (triSingle Φ h₁.le r₁) :=
    eq_sub_of_add_eq (u_jordanMul _ _).symm
  have heq : u Φ A (diagIdem Φ R p) *
      (u Φ A (triSingle Φ h₁.le r₁) * u Φ A (diagIdem Φ R k) * u Φ A (triSingle Φ h₃.le r₃)) *
      u Φ A (diagIdem Φ R p) =
      u Φ A (diagIdem Φ R p) * (u Φ A (triSingle Φ h₁.le r₁ * diagIdem Φ R k +
        diagIdem Φ R k * triSingle Φ h₁.le r₁) * u Φ A (triSingle Φ h₃.le r₃)) *
        u Φ A (diagIdem Φ R p) -
      (u Φ A (diagIdem Φ R p) * u Φ A (diagIdem Φ R k)) *
        (u Φ A (triSingle Φ h₁.le r₁) * u Φ A (triSingle Φ h₃.le r₃)) *
        u Φ A (diagIdem Φ R p) := by rw [hswap]; noncomm_ring
  rw [heq]
  have ht1 : u Φ A (diagIdem Φ R p) * (u Φ A (triSingle Φ h₁.le r₁ * diagIdem Φ R k +
      diagIdem Φ R k * triSingle Φ h₁.le r₁) * u Φ A (triSingle Φ h₃.le r₃)) *
      u Φ A (diagIdem Φ R p) = 0 := by
    by_cases hkj : k = j₁
    · subst hkj; rw [triSingle_mul_diagIdem_same, diagIdem_mul_triSingle_of_ne h₁.ne.symm h₁.le,
        add_zero]
      exact diagIdem_mul_strict_two_mul_diagIdem (.strict h₁ r₁) (.strict h₃ r₃) (Or.inl trivial) p
    · rw [triSingle_mul_diagIdem_of_ne h₁.le (Ne.symm hkj), zero_add]
      by_cases hki : k = i₁
      · subst hki; rw [diagIdem_mul_triSingle_same]
        exact diagIdem_mul_strict_two_mul_diagIdem
          (.strict h₁ r₁) (.strict h₃ r₃) (Or.inl trivial) p
      · rw [diagIdem_mul_triSingle_of_ne hki h₁.le, map_zero, zero_mul, mul_zero, zero_mul]
  have ht2 : (u Φ A (diagIdem Φ R p) * u Φ A (diagIdem Φ R k)) *
      (u Φ A (triSingle Φ h₁.le r₁) * u Φ A (triSingle Φ h₃.le r₃)) *
      u Φ A (diagIdem Φ R p) = 0 := by
    by_cases hpk : p = k
    · subst hpk; rw [u_diagIdem_mul_self]
      exact diagIdem_mul_strict_two_mul_diagIdem (.strict h₁ r₁) (.strict h₃ r₃) (Or.inl trivial) p
    · rw [u_diagIdem_mul_of_ne hpk, zero_mul, zero_mul]
  rw [ht1, ht2, sub_zero]

private lemma diagIdem_mul_strict_three_mul_diagIdem (g₁ g₂ g₃ : TriZeroGen n R)
    (hs : g₁.IsStrict ∨ g₂.IsStrict ∨ g₃.IsStrict) (p : n) :
    u Φ _ (diagIdem Φ R p) * (u Φ _ (g₁.val Φ).1 * u Φ _ (g₂.val Φ).1 * u Φ _ (g₃.val Φ).1) *
      u Φ _ (diagIdem Φ R p) = 0 := by
  let A := upperTriangularSubalgebra Φ n R
  cases g₁ with
  | diag k =>
    have hs23 : g₂.IsStrict ∨ g₃.IsStrict := hs.resolve_left (by simp)
    simp only [TriZeroGen.val_diag]
    have heq : u Φ A (diagIdem Φ R p) * (u Φ A (diagIdem Φ R k) * u Φ A (g₂.val Φ).1 *
        u Φ A (g₃.val Φ).1) * u Φ A (diagIdem Φ R p) =
        (u Φ A (diagIdem Φ R p) * u Φ A (diagIdem Φ R k)) *
          (u Φ A (g₂.val Φ).1 * u Φ A (g₃.val Φ).1) * u Φ A (diagIdem Φ R p) := by noncomm_ring
    rw [heq]
    by_cases hpk : p = k
    · subst hpk; rw [u_diagIdem_mul_self]; exact diagIdem_mul_strict_two_mul_diagIdem g₂ g₃ hs23 p
    · rw [u_diagIdem_mul_of_ne hpk, zero_mul, zero_mul]
  | @strict i₁ j₁ h₁ r₁ =>
    cases g₃ with
    | diag k =>
      simp only [TriZeroGen.val_diag]
      have heq : u Φ A (diagIdem Φ R p) * (u Φ A ((TriZeroGen.strict h₁ r₁).val Φ).1 *
          u Φ A (g₂.val Φ).1 * u Φ A (diagIdem Φ R k)) * u Φ A (diagIdem Φ R p) =
          u Φ A (diagIdem Φ R p) * (u Φ A ((TriZeroGen.strict h₁ r₁).val Φ).1 *
            u Φ A (g₂.val Φ).1) * (u Φ A (diagIdem Φ R k) * u Φ A (diagIdem Φ R p)) := by
        noncomm_ring
      rw [heq]
      by_cases hkp : k = p
      · subst hkp; rw [u_diagIdem_mul_self]
        exact diagIdem_mul_strict_two_mul_diagIdem (.strict h₁ r₁) g₂ (Or.inl trivial) k
      · rw [u_diagIdem_mul_of_ne hkp, mul_zero]
    | @strict i₃ j₃ h₃ r₃ =>
      cases g₂ with
      | diag k =>
        simp only [TriZeroGen.val_strict, TriZeroGen.val_diag]
        exact diag_strict_diag_strict_zero h₁ h₃ r₁ r₃ k p
      | @strict i₂ j₂ h₂ r₂ =>
        simp only [TriZeroGen.val_strict]
        by_cases h12 : rootWeight i₁ j₁ + rootWeight i₂ j₂ ∈
            positiveRoots n ∪ ({0} : Set (n → ℤ))
        · by_cases h23 : rootWeight i₂ j₂ + rootWeight i₃ j₃ ∈
              positiveRoots n ∪ ({0} : Set (n → ℤ))
          · rw [add_mem_positiveRoots_union_zero_iff h₁ h₂] at h12
            rw [add_mem_positiveRoots_union_zero_iff h₂ h₃] at h23
            rw [u_triSingle_eq_diagIdem_peirce h₁ r₁, u_triSingle_eq_diagIdem_peirce h₂ r₂,
              u_triSingle_eq_diagIdem_peirce h₃ r₃]
            simp only [mul_add, add_mul]
            have hzero : ∀ (l₁ r₁ l₂ r₂ l₃ r₃ : n)
                (x₁ x₂ x₃ : UniversalSpecialEnvelope Φ A),
                ((l₁ = i₁ ∧ r₁ = j₁) ∨ (l₁ = j₁ ∧ r₁ = i₁)) →
                ((l₂ = i₂ ∧ r₂ = j₂) ∨ (l₂ = j₂ ∧ r₂ = i₂)) →
                ((l₃ = i₃ ∧ r₃ = j₃) ∨ (l₃ = j₃ ∧ r₃ = i₃)) →
                u Φ A (diagIdem Φ R p) *
                  ((u Φ A (diagIdem Φ R l₁) * x₁ * u Φ A (diagIdem Φ R r₁)) *
                  (u Φ A (diagIdem Φ R l₂) * x₂ * u Φ A (diagIdem Φ R r₂)) *
                  (u Φ A (diagIdem Φ R l₃) * x₃ * u Φ A (diagIdem Φ R r₃))) *
                  u Φ A (diagIdem Φ R p) = 0 :=
              fun _ _ _ _ _ _ x₁ x₂ x₃ hlr₁ hlr₂ hlr₃ ↦
                diag_peirce3_zero x₁ x₂ x₃
                  (strict_triangle_peirce_impossible h₁ h₂ h₃ h12 h23 p hlr₁ hlr₂ hlr₃)
            rw [hzero i₁ j₁ i₂ j₂ i₃ j₃ _ _ _
                (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              hzero j₁ i₁ i₂ j₂ i₃ j₃ _ _ _
                (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              hzero i₁ j₁ j₂ i₂ i₃ j₃ _ _ _
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              hzero j₁ i₁ j₂ i₂ i₃ j₃ _ _ _
                (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩),
              hzero i₁ j₁ i₂ j₂ j₃ i₃ _ _ _
                (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩),
              hzero j₁ i₁ i₂ j₂ j₃ i₃ _ _ _
                (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩),
              hzero i₁ j₁ j₂ i₂ j₃ i₃ _ _ _
                (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩),
              hzero j₁ i₁ j₂ i₂ j₃ i₃ _ _ _
                (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)]
            simp only [add_zero]
          · have hz23 := u_rootPiece_mul_u_rootPiece_eq_zero (Φ := Φ) (n := n) (R := R)
              ⟨i₂, j₂, h₂, rfl⟩ ⟨i₃, j₃, h₃, rfl⟩ h23
              (peircePiece_le_rootPiece i₂ j₂ (triSingle_mem_peircePiece h₂.le r₂))
              (peircePiece_le_rootPiece i₃ j₃ (triSingle_mem_peircePiece h₃.le r₃))
            rw [mul_assoc (u Φ A (triSingle Φ h₁.le r₁)), hz23, mul_zero, mul_zero, zero_mul]
        · have hz12 := u_rootPiece_mul_u_rootPiece_eq_zero (Φ := Φ) (n := n) (R := R)
            ⟨i₁, j₁, h₁, rfl⟩ ⟨i₂, j₂, h₂, rfl⟩ h12
            (peircePiece_le_rootPiece i₁ j₁ (triSingle_mem_peircePiece h₁.le r₁))
            (peircePiece_le_rootPiece i₂ j₂ (triSingle_mem_peircePiece h₂.le r₂))
          rw [hz12, zero_mul, mul_zero, zero_mul]

/-- Every element `w ∈ U_+` satisfies `u(e_p) w u(e_p) = 0` for all `p : n`. -/
theorem diagIdem_mul_mem_uStrictSubmodule_mul_diagIdem_eq_zero
    {w : UniversalSpecialEnvelope Φ (upperTriangularSubalgebra Φ n R)}
    (hw : w ∈ uStrictSubmodule Φ n R) (p : n) :
    u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R p) * w *
      u Φ (upperTriangularSubalgebra Φ n R) (diagIdem Φ R p) = 0 := by
  rw [uStrictSubmodule_def] at hw
  induction hw using Submodule.span_induction with
  | mem _ hy =>
    rcases hy with ⟨g₁, hs, rfl⟩ | ⟨g₁, g₂, hs, rfl⟩ | ⟨g₁, g₂, g₃, hs, rfl⟩
    · cases g₁ with
      | diag _ => exact absurd hs (by simp)
      | strict hij r => exact diagIdem_mul_strict_one_mul_diagIdem hij r p
    · exact diagIdem_mul_strict_two_mul_diagIdem g₁ g₂ hs p
    · exact diagIdem_mul_strict_three_mul_diagIdem g₁ g₂ g₃ hs p
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [mul_add, add_mul, ih1, ih2, add_zero]
  | smul r _ _ ih => rw [mul_smul_comm, smul_mul_assoc, ih, smul_zero]

private lemma star_eq_neg_of_piZero_eq_zero {z : uZeroSubalgebra Φ n R}
    (hz : piZero Φ n R z = 0) : star z.1 = -z.1 := by
  let A := upperTriangularSubalgebra Φ n R
  obtain ⟨a, _, ha⟩ := add_star_mem_u_triZero_of_mem_uZeroSubalgebra z.2
  have hpi : pi Φ A z.1 = 0 := by rw [← symmDiagTriZeroIncl_piZero, hz, map_zero]
  have hstar_pi : pi Φ A (star z.1) = 0 := by
    apply Subtype.ext; rw [pi_star, hpi, ZeroMemClass.coe_zero, map_zero]
  have ha0 : a = 0 := symmDiagMap_injective (Φ := Φ) (A := A) <| by
    rw [← pi_u, ← ha, map_add, hpi, hstar_pi, add_zero, map_zero]
  rw [ha0, map_zero] at ha; exact eq_neg_of_add_eq_zero_right ha

/-- Injectivity of `\pi^0 : U^0(T_n(R)) →ₙₐ[Φ]
S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
theorem piZero_injective : Function.Injective (piZero Φ n R) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let A := upperTriangularSubalgebra Φ n R
  have hpi : pi Φ A x.1 = 0 := by rw [← symmDiagTriZeroIncl_piZero, hx, map_zero]
  have hstar : star x.1 = -x.1 := star_eq_neg_of_piZero_eq_zero hx
  have hcomm : ∀ p : n, x.1 * u Φ A (diagIdem Φ R p) = u Φ A (diagIdem Φ R p) * x.1 := fun p ↦ by
    let ep : uZeroSubalgebra Φ n R :=
      ⟨u Φ A (diagIdem Φ R p), u_mem_uZeroSubalgebra (diagIdem_mem_triZeroSubalgebra p)⟩
    have hstar_xp := star_eq_neg_of_piZero_eq_zero (by rw [map_mul, hx, zero_mul] :
      piZero Φ n R (x * ep) = 0)
    change star (x.1 * u Φ A (diagIdem Φ R p)) = -(x.1 * u Φ A (diagIdem Φ R p)) at hstar_xp
    rw [star_mul, star_u, hstar, mul_neg] at hstar_xp
    exact (neg_inj.mp hstar_xp).symm
  obtain ⟨c, w, hw, hdecomp⟩ := uZeroSubalgebra_eq_diag_add_strict x.2
  have hx_mul_ep : ∀ p : n, x.1 * u Φ A (diagIdem Φ R p) = c p • u Φ A (diagIdem Φ R p) := by
    intro p
    have hepp := u_diagIdem_mul_self (Φ := Φ) (R := R) p
    calc x.1 * u Φ A (diagIdem Φ R p)
        = x.1 * (u Φ A (diagIdem Φ R p) * u Φ A (diagIdem Φ R p)) := by rw [hepp]
      _ = u Φ A (diagIdem Φ R p) * x.1 * u Φ A (diagIdem Φ R p) := by rw [← mul_assoc, hcomm p]
      _ = u Φ A (diagIdem Φ R p) * (∑ i : n, c i • u Φ A (diagIdem Φ R i)) *
            u Φ A (diagIdem Φ R p) := by
          rw [hdecomp, mul_add, add_mul,
            diagIdem_mul_mem_uStrictSubmodule_mul_diagIdem_eq_zero hw p, add_zero]
      _ = ∑ i : n, c i • (u Φ A (diagIdem Φ R p) * u Φ A (diagIdem Φ R i) *
            u Φ A (diagIdem Φ R p)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul_comm, smul_mul_assoc]
      _ = c p • u Φ A (diagIdem Φ R p) := by
          rw [Finset.sum_eq_single p]
          · rw [hepp, hepp]
          · intro i _ hip; rw [u_diagIdem_mul_of_ne hip.symm, zero_mul, smul_zero]
          · intro hp; exact absurd (Finset.mem_univ p) hp
  have hx_eq_u : x.1 = u Φ A (∑ p : n, c p • diagIdem Φ R p) := by
    calc x.1 = x.1 * u Φ A 1 := (mul_u_one_mem_uZero x.2).symm
      _ = x.1 * u Φ A (∑ p : n, diagIdem Φ R p) := by rw [sum_diagIdem_eq_one]
      _ = ∑ p : n, x.1 * u Φ A (diagIdem Φ R p) := by rw [map_sum, Finset.mul_sum]
      _ = ∑ p : n, c p • u Φ A (diagIdem Φ R p) := Finset.sum_congr rfl fun p _ ↦ hx_mul_ep p
      _ = u Φ A (∑ p : n, c p • diagIdem Φ R p) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ (map_smul (u Φ A) (c p) (diagIdem Φ R p)).symm
  have hsum0 : ∑ p : n, c p • diagIdem Φ R p = 0 :=
    symmDiagMap_injective (Φ := Φ) (A := A) (by rw [← pi_u, ← hx_eq_u, hpi, map_zero])
  exact Subtype.ext (by rw [hx_eq_u, hsum0, map_zero, ZeroMemClass.coe_zero])

/-- Bijectivity of `\pi^0 : U^0(T_n(R)) →ₙₐ[Φ]
S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`. -/
theorem piZero_bijective : Function.Bijective (piZero Φ n R) :=
  ⟨piZero_injective, piZero_surjective Φ n R⟩

variable (Φ n R)

/-- Inverse `NonUnitalAlgHom` of `\pi^0`, sending `S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle`
onto `U^0(A)`. -/
noncomputable def piZeroSymm :
    symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) →ₙₐ[Φ] uZeroSubalgebra Φ n R where
  toFun := Function.surjInv (piZero_surjective Φ n R)
  map_smul' r y := piZero_injective <| by
    have hsurj := piZero_surjective Φ n R
    have hr := Function.surjInv_eq hsurj (r • y)
    have hy := Function.surjInv_eq hsurj y
    exact hr.trans ((congrArg (r • ·) hy.symm).trans
      (map_smul (piZero Φ n R) r (Function.surjInv hsurj y)).symm)
  map_zero' := piZero_injective <|
    (Function.surjInv_eq (piZero_surjective Φ n R) 0).trans (map_zero (piZero Φ n R)).symm
  map_add' y₁ y₂ := piZero_injective <| by
    have hsurj := piZero_surjective Φ n R
    have h12 := Function.surjInv_eq hsurj (y₁ + y₂)
    have h1 := Function.surjInv_eq hsurj y₁
    have h2 := Function.surjInv_eq hsurj y₂
    exact h12.trans ((congrArg₂ (· + ·) h1.symm h2.symm).trans
      (map_add (piZero Φ n R) (Function.surjInv hsurj y₁) (Function.surjInv hsurj y₂)).symm)
  map_mul' y₁ y₂ := piZero_injective <| by
    have hsurj := piZero_surjective Φ n R
    have h12 := Function.surjInv_eq hsurj (y₁ * y₂)
    have h1 := Function.surjInv_eq hsurj y₁
    have h2 := Function.surjInv_eq hsurj y₂
    exact h12.trans ((congrArg₂ (· * ·) h1.symm h2.symm).trans
      (map_mul (piZero Φ n R) (Function.surjInv hsurj y₁) (Function.surjInv hsurj y₂)).symm)

/-- Explicit definition of `Papers.arxiv_2509_17090.piZeroSymm`. -/
theorem piZeroSymm_def (y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    piZeroSymm Φ n R y = Function.surjInv (piZero_surjective Φ n R) y := rfl

variable {Φ n R}

@[simp, grind =]
theorem piZero_piZeroSymm (y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    piZero Φ n R (piZeroSymm Φ n R y) = y :=
  Function.surjInv_eq (piZero_surjective Φ n R) y

@[simp, grind =]
theorem piZeroSymm_piZero (x : uZeroSubalgebra Φ n R) :
    piZeroSymm Φ n R (piZero Φ n R x) = x :=
  piZero_injective (piZero_piZeroSymm (piZero Φ n R x))

@[simp, grind =]
theorem piZeroSymm_symmDiagMap (a : triZeroSubalgebra Φ n R) :
    piZeroSymm Φ n R (symmDiagMap Φ (triZeroSubalgebra Φ n R) a) =
      ⟨u Φ (upperTriangularSubalgebra Φ n R) a.1, u_mem_uZeroSubalgebra a.2⟩ :=
  piZero_injective (by rw [piZero_piZeroSymm, piZero_u])

variable (Φ n R)

/-- Ring equivalence `U^0(T_n(R)) ≃+* S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle`
induced by `\pi^0`. -/
noncomputable def piZeroRingEquiv :
    uZeroSubalgebra Φ n R ≃+* symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) where
  toFun := piZero Φ n R
  invFun := piZeroSymm Φ n R
  left_inv := piZeroSymm_piZero
  right_inv := piZero_piZeroSymm
  map_mul' := map_mul (piZero Φ n R)
  map_add' := map_add (piZero Φ n R)

/-- Explicit coercion of `Papers.arxiv_2509_17090.piZeroRingEquiv` to
`Papers.arxiv_2509_17090.piZero`. -/
theorem piZeroRingEquiv_def :
    (piZeroRingEquiv Φ n R :
      uZeroSubalgebra Φ n R → symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) =
      piZero Φ n R := rfl

@[simp, grind =]
theorem piZeroRingEquiv_apply (x : uZeroSubalgebra Φ n R) :
    piZeroRingEquiv Φ n R x = piZero Φ n R x := rfl

@[simp, grind =]
theorem piZeroRingEquiv_symm_apply (y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    (piZeroRingEquiv Φ n R).symm y = piZeroSymm Φ n R y := rfl

/-- `Φ`-linear equivalence
`U^0(T_n(R)) ≃ₗ[Φ] S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle` induced by `\pi^0`.
-/
noncomputable def piZeroLinearEquiv :
    uZeroSubalgebra Φ n R ≃ₗ[Φ] symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R) where
  toFun := piZero Φ n R
  invFun := piZeroSymm Φ n R
  left_inv := piZeroSymm_piZero
  right_inv := piZero_piZeroSymm
  map_add' := map_add (piZero Φ n R)
  map_smul' := map_smul (piZero Φ n R)

/-- Explicit coercion of `Papers.arxiv_2509_17090.piZeroLinearEquiv` to
`Papers.arxiv_2509_17090.piZero`. -/
theorem piZeroLinearEquiv_def :
    (piZeroLinearEquiv Φ n R :
      uZeroSubalgebra Φ n R → symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) =
      piZero Φ n R := rfl

@[simp, grind =]
theorem piZeroLinearEquiv_apply (x : uZeroSubalgebra Φ n R) :
    piZeroLinearEquiv Φ n R x = piZero Φ n R x := rfl

@[simp, grind =]
theorem piZeroLinearEquiv_symm_apply (y : symmetricDiagSubalgebra Φ (triZeroSubalgebra Φ n R)) :
    (piZeroLinearEquiv Φ n R).symm y = piZeroSymm Φ n R y := rfl

end StrictSubmoduleAndKernel

end Prop1

/-! ### 3. Intended-domain noncommutative witness -/

section Witnesses

/-- Noncommutative witness for `U^0(T_n(R))`: over `Φ = ℤ`, `n = Fin 2`, and
`R = Matrix (Fin 2) (Fin 2) ℤ`, `u(e_{01}(1))^2 = 0`, `\pi^0` is bijective, and `U^0(T_2(R))` is
ring-equivalent to `S\langle T_2^0(R) \oplus (T_2^0(R))^{\mathrm{op}}\rangle`. -/
theorem universalEnvelopeProp_fin_two_matrix_int_witness :
    let R := Matrix (Fin 2) (Fin 2) ℤ
    let A := upperTriangularSubalgebra ℤ (Fin 2) R
    (u ℤ A (triSingle ℤ (by decide : (0 : Fin 2) ≤ 1) (1 : R)) *
        u ℤ A (triSingle ℤ (by decide : (0 : Fin 2) ≤ 1) (1 : R)) = 0) ∧
      Function.Bijective (piZero ℤ (Fin 2) R) ∧
      Nonempty (uZeroSubalgebra ℤ (Fin 2) R ≃+*
        symmetricDiagSubalgebra ℤ (triZeroSubalgebra ℤ (Fin 2) R)) := by
  intro R A
  refine ⟨?_, piZero_bijective (Φ := ℤ) (n := Fin 2) (R := R), ⟨piZeroRingEquiv ℤ (Fin 2) R⟩⟩
  have hlt : (0 : Fin 2) < 1 := by decide
  have hnot : rootWeight (0 : Fin 2) 1 + rootWeight (0 : Fin 2) 1 ∉
      positiveRoots (Fin 2) ∪ ({0} : Set (Fin 2 → ℤ)) := by
    rw [add_mem_positiveRoots_union_zero_iff hlt hlt]
    decide
  exact u_rootPiece_mul_u_rootPiece_eq_zero ⟨0, 1, hlt, rfl⟩ ⟨0, 1, hlt, rfl⟩ hnot
    (peircePiece_le_rootPiece 0 1 (triSingle_mem_peircePiece hlt.le (1 : R)))
    (peircePiece_le_rootPiece 0 1 (triSingle_mem_peircePiece hlt.le (1 : R)))

end Witnesses

end Papers.arxiv_2509_17090
