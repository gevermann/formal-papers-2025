module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianwen Zhu, Guilai Liu, Qinxiu Sun,
   "Extending structures for pre-Poisson algebras and pre-Poisson bialgebras", arXiv:2504.15092
   (v1), https://arxiv.org/abs/2504.15092, DOI: https://doi.org/10.1080/00927872.2025.2557367.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15092.ExtendingClassification
public import Mathlib.Data.Rat.Defs

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Crossed Products, Non-Abelian Extensions, and Second Cohomology

This module formalizes Section 3.1 of Zhu, Liu, and Sun (`arXiv:2504.15092v1`) under standard Lean
axioms, covering crossed systems and crossed products `A ♯ V` of pre-Poisson algebras, realization
of ideal extensions as crossed products (Proposition `\label{62}`), the ideal-extension
classification `GH^2(V, A) ≃ ExtdIdeal'(E, A)` (Theorem `\label{100}`), non-abelian extensions and
sections (Theorem `\label{Es}`), non-abelian second cohomology `H^2_{nab}(V, A)` and the disjoint
union decomposition `GH^2(V, A) ≃ Σ P_V, H^2_{nab}(V, A)` (Theorem `\label{101}`), and the explicit
matrix/operator classification of `GH^2(k_0, k_0^n)` (Example 3.7).

## Main declarations

- `PrePoissonCrossedDatum`, `IsPrePoissonCrossedSystem`, `crossedProduct_ideal_left`,
  `crossedDatumOfIdeal`, `exists_crossedProduct_iso_of_ideal`: crossed systems, Eqs. `\label{sm1}`–
  `\label{sm2}`, and Proposition `\label{62}`.
- `GCS`, `GH2`, `ExtdIdeal'`, `gh2EquivExtdIdeal'`, `counterexample_extdIdeal'_ssubset_extd'`:
  Theorem `\label{100}` and counterexample showing the necessity of the ideal hypothesis.
- `IsAbelianPrePoisson`, `NonAbelianExtension`, `IsCohomNonAbelianExt`, `crossedNonAbelianExt`,
  `nonAbelianExt_cohom_crossed`: non-abelian extensions and Theorem `\label{Es}`.
- `LocalCrossedDatum`, `Z2nab`, `IsCohomLocalCrossed`, `H2nab`, `h2nabEquivNonAbelianExtQuot`,
  `gh2EquivSigmaH2nab`: local crossed systems and Theorem `\label{101}`.
- `AbelianSixTuple`, `z2nabZeroEquivAbelianSixTuple`, `h2nabZeroEquivAbelianSixTupleQuot`,
  `counterexample_literal_example37`: Example 3.7 (`k_0^n ♯ k_0`) and counterexample to the
  printed operator/matrix relations.

## Source correspondence

- `zls.tex`, Section 3.1 (lines 807–1046):
  - Crossed systems and crossed products `\label{sm1}`–`\label{sm2}` (lines 809–831):
    `PrePoissonCrossedDatum`, `IsPrePoissonCrossedSystem`, `crossedProduct_ideal_left`.
  - Proposition `\label{62}` (lines 833–855): `crossedDatumOfIdeal`,
    `isPrePoissonCrossedSystem_crossedDatumOfIdeal`, `exists_crossedProduct_iso_of_ideal`.
  - Theorem `\label{100}` (lines 864–870): `GCS`, `GH2`, `ExtdIdeal'`, `gh2EquivExtdIdeal'`.
  - Non-abelian extensions, diagrams `\label{E1}`–`\label{E2}`, Theorem `\label{Es}`
    (lines 874–947): `NonAbelianExtension`, `IsCohomNonAbelianExt`, `crossedNonAbelianExt`,
    `nonAbelianExt_cohom_crossed`.
  - Local crossed systems, `Z^2_{nab}(V, A)`, `H^2_{nab}(V, A)`, Theorem `\label{101}`
    (lines 952–986): `LocalCrossedDatum`, `Z2nab`, `IsCohomLocalCrossed`, `H2nab`,
    `h2nabEquivNonAbelianExtQuot`, `gh2EquivSigmaH2nab`.
  - Example 3.7 (lines 991–1046): `AbelianSixTuple`, `z2nabZeroEquivAbelianSixTuple`,
    `h2nabZeroEquivAbelianSixTupleQuot`, `counterexample_literal_example37`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15092

open LinearMap Submodule

/-! ### 1. Crossed Systems, Crossed Products, and Proposition `\label{62}` -/

section CrossedSystems

variable (k A V : Type*) [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A crossed datum `(l₂, r₂, f, *_2, ρ₂, μ₂, g, ∘_2)` of `(A, *_1, ∘_1)` through `V`
(`l₁ = r₁ = ρ₁ = μ₁ = 0`, `zls.tex`, lines 809–824). -/
structure PrePoissonCrossedDatum where
  /-- Left Zinbiel action of `V` on `A`. -/
  l₂ : V →ₗ[k] Module.End k A
  /-- Right Zinbiel action of `V` on `A`. -/
  r₂ : V →ₗ[k] Module.End k A
  /-- Zinbiel bilinear cocycle `f : V × V → A`. -/
  f : V →ₗ[k] V →ₗ[k] A
  /-- Zinbiel bilinear multiplication `*_2 : V × V → V`. -/
  mul₂ : V →ₗ[k] V →ₗ[k] V
  /-- Left pre-Lie action of `V` on `A`. -/
  ρ₂ : V →ₗ[k] Module.End k A
  /-- Right pre-Lie action of `V` on `A`. -/
  μ₂ : V →ₗ[k] Module.End k A
  /-- Pre-Lie bilinear cocycle `g : V × V → A`. -/
  g : V →ₗ[k] V →ₗ[k] A
  /-- Pre-Lie bilinear multiplication `∘_2 : V × V → V`. -/
  preLie₂ : V →ₗ[k] V →ₗ[k] V

variable {k A V}

@[ext] theorem PrePoissonCrossedDatum.ext {C₁ C₂ : PrePoissonCrossedDatum k A V}
    (hl₂ : C₁.l₂ = C₂.l₂) (hr₂ : C₁.r₂ = C₂.r₂) (hf : C₁.f = C₂.f) (hm : C₁.mul₂ = C₂.mul₂)
    (hρ₂ : C₁.ρ₂ = C₂.ρ₂) (hμ₂ : C₁.μ₂ = C₂.μ₂) (hg : C₁.g = C₂.g) (hp : C₁.preLie₂ = C₂.preLie₂) :
    C₁ = C₂ := by
  rcases C₁ with ⟨_, _, _, _, _, _, _, _⟩
  rcases C₂ with ⟨_, _, _, _, _, _, _, _⟩
  subst hl₂; subst hr₂; subst hf; subst hm; subst hρ₂; subst hμ₂; subst hg; subst hp; rfl

/-- Embedding of a crossed datum as a `PrePoissonExtendingDatum` with trivial `A`-actions on `V`. -/
def PrePoissonCrossedDatum.toExtendingDatum (C : PrePoissonCrossedDatum k A V) :
    PrePoissonExtendingDatum k A V where
  l₁ := 0
  r₁ := 0
  l₂ := C.l₂
  r₂ := C.r₂
  f := C.f
  mul₂ := C.mul₂
  ρ₁ := 0
  μ₁ := 0
  ρ₂ := C.ρ₂
  μ₂ := C.μ₂
  g := C.g
  preLie₂ := C.preLie₂

@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_l₁ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.l₁ = 0 := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_r₁ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.r₁ = 0 := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_l₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.l₂ = C.l₂ := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_r₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.r₂ = C.r₂ := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_f (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.f = C.f := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_mul₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.mul₂ = C.mul₂ := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_ρ₁ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.ρ₁ = 0 := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_μ₁ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.μ₁ = 0 := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_ρ₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.ρ₂ = C.ρ₂ := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_μ₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.μ₂ = C.μ₂ := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_g (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.g = C.g := rfl
@[simp] theorem PrePoissonCrossedDatum.toExtendingDatum_preLie₂ (C : PrePoissonCrossedDatum k A V) :
    C.toExtendingDatum.preLie₂ = C.preLie₂ := rfl

/-- Predicate stating that `C` is a crossed system of `P` through `V`. -/
def IsPrePoissonCrossedSystem (P : PrePoissonAlgebra k A)
    (C : PrePoissonCrossedDatum k A V) : Prop :=
  IsPrePoissonExtendingStruct P C.toExtendingDatum

/-- The crossed product pre-Poisson algebra `A ♯ V` associated to a crossed system `hC`. -/
def IsPrePoissonCrossedSystem.crossedProduct {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) :
    PrePoissonAlgebra k (A × V) :=
  hC.prePoissonAlgebra

theorem IsPrePoissonCrossedSystem.crossedProduct_mul_apply {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) (p q : A × V) :
    hC.crossedProduct.mul p q =
      (P.mul p.1 q.1 + C.l₂ p.2 q.1 + C.r₂ q.2 p.1 + C.f p.2 q.2, C.mul₂ p.2 q.2) := by
  change hC.prePoissonAlgebra.mul p q = _
  rw [hC.prePoissonAlgebra_mul]
  simp [PrePoissonAlgebra.mul_def]

theorem IsPrePoissonCrossedSystem.crossedProduct_preLie_apply {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) (p q : A × V) :
    hC.crossedProduct.preLie p q =
      (P.preLie p.1 q.1 + C.ρ₂ p.2 q.1 + C.μ₂ q.2 p.1 + C.g p.2 q.2, C.preLie₂ p.2 q.2) := by
  change hC.prePoissonAlgebra.preLie p q = _
  rw [hC.prePoissonAlgebra_preLie]
  simp

/-- Induced quotient pre-Poisson algebra `(V, *_2, ∘_2)` of a crossed system `hC`. -/
def IsPrePoissonCrossedSystem.quotientPrePoisson {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) :
    PrePoissonAlgebra k V where
  zinbiel := zinbielAlgebraOfMul C.mul₂ fun x y z ↦ by
    have hza12 := (isPrePoissonExtendingStruct_iff.mp hC).1.2.2.2.2.2.2.2.2.2.2.2 x y z
    simp only [PrePoissonCrossedDatum.toExtendingDatum_l₁,
      PrePoissonCrossedDatum.toExtendingDatum_r₁, PrePoissonCrossedDatum.toExtendingDatum_mul₂,
      PrePoissonExtendingDatum.toZinbiel_l₁, PrePoissonExtendingDatum.toZinbiel_r₁,
      PrePoissonExtendingDatum.toZinbiel_mul₂, LinearMap.zero_apply, add_zero] at hza12
    rw [hza12, add_comm]
  preLie := C.preLie₂
  preLie_leftSymm' x y z := by
    simp only [mulAssociator_apply]
    have hpra9 := (isPrePoissonExtendingStruct_iff.mp hC).2.1.2.2.2.2.2.2.2.2 x y z
    simpa only [PrePoissonCrossedDatum.toExtendingDatum_ρ₁,
      PrePoissonCrossedDatum.toExtendingDatum_μ₁, PrePoissonCrossedDatum.toExtendingDatum_preLie₂,
      PrePoissonExtendingDatum.toPreLie_ρ₁, PrePoissonExtendingDatum.toPreLie_μ₁,
      PrePoissonExtendingDatum.toPreLie_preLie₂, LinearMap.zero_apply, add_zero, sub_zero]
      using hpra9
  comm_zinbiel' x y z := by
    rw [zinbielMul_zinbielAlgebraOfMul, commBracket_apply]
    have ha55 := (isPrePoissonExtendingStruct_iff.mp hC).2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2 x y z
    simpa only [PrePoissonCrossedDatum.toExtendingDatum_l₁,
      PrePoissonCrossedDatum.toExtendingDatum_r₁, PrePoissonCrossedDatum.toExtendingDatum_mul₂,
      PrePoissonCrossedDatum.toExtendingDatum_μ₁, PrePoissonCrossedDatum.toExtendingDatum_preLie₂,
      LinearMap.zero_apply, add_zero, sub_zero] using ha55
  total_preLie' x y z := by
    rw [zinbielMul_zinbielAlgebraOfMul, zinbiel_totalMul_eq_add_flip,
      zinbielMul_zinbielAlgebraOfMul]
    have ha65 := (isPrePoissonExtendingStruct_iff.mp hC).2.2.2.2.2.2.2.2.2.2.2.2 x y z
    simpa only [PrePoissonCrossedDatum.toExtendingDatum_r₁,
      PrePoissonCrossedDatum.toExtendingDatum_mul₂, PrePoissonCrossedDatum.toExtendingDatum_ρ₁,
      PrePoissonCrossedDatum.toExtendingDatum_preLie₂, LinearMap.zero_apply, add_zero] using ha65

@[simp] theorem IsPrePoissonCrossedSystem.quotientPrePoisson_mul {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) :
    hC.quotientPrePoisson.mul = C.mul₂ := by
  apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; rfl

@[simp] theorem IsPrePoissonCrossedSystem.quotientPrePoisson_preLie {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) :
    hC.quotientPrePoisson.preLie = C.preLie₂ := rfl

/-- `A × {0}` (`LinearMap.range (LinearMap.inl k A V)`) is a pre-Poisson ideal of `A ♯ V`
(`zls.tex`, lines 828–829). -/
theorem crossedProduct_ideal_left {P : PrePoissonAlgebra k A}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P C) :
    IsPrePoissonIdeal (LinearMap.range (LinearMap.inl k A V)) hC.crossedProduct := by
  rintro _ ⟨a, rfl⟩ ⟨b, y⟩
  refine ⟨⟨P.mul a b + C.r₂ y a, ?_⟩, ⟨P.mul b a + C.l₂ y a, ?_⟩,
    ⟨P.preLie a b + C.μ₂ y a, ?_⟩, ⟨P.preLie b a + C.ρ₂ y a, ?_⟩⟩
  · ext <;> simp [hC.crossedProduct_mul_apply]
  · ext <;> simp [hC.crossedProduct_mul_apply]
  · ext <;> simp [hC.crossedProduct_preLie_apply]
  · ext <;> simp [hC.crossedProduct_preLie_apply]

end CrossedSystems

section IdealRealization

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- Crossed datum extracted from a pre-Poisson algebra `(E, P_E)` along `hAV : IsCompl A V`. -/
noncomputable def crossedDatumOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    (P_E : PrePoissonAlgebra k E) : PrePoissonCrossedDatum k A V where
  l₂ := (extendingDatumOfCompl hAV P_E).l₂
  r₂ := (extendingDatumOfCompl hAV P_E).r₂
  f := (extendingDatumOfCompl hAV P_E).f
  mul₂ := (extendingDatumOfCompl hAV P_E).mul₂
  ρ₂ := (extendingDatumOfCompl hAV P_E).ρ₂
  μ₂ := (extendingDatumOfCompl hAV P_E).μ₂
  g := (extendingDatumOfCompl hAV P_E).g
  preLie₂ := (extendingDatumOfCompl hAV P_E).preLie₂

theorem crossedDatumOfCompl_toExtendingDatum_eq {A V : Submodule k E} (hAV : IsCompl A V)
    {P_E : PrePoissonAlgebra k E} (hideal : IsPrePoissonIdeal A P_E) :
    (crossedDatumOfCompl hAV P_E).toExtendingDatum = extendingDatumOfCompl hAV P_E := by
  have hq : ∀ u ∈ A, V.projectionOnto A hAV.symm u = 0 :=
    fun u hu ↦ V.projectionOnto_apply_of_mem_right hAV.symm hu
  apply PrePoissonExtendingDatum.ext
  · apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    exact (hq _ (hideal a a.2 x).1).symm
  · apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    exact (hq _ (hideal a a.2 x).2.1).symm
  · rfl
  · rfl
  · rfl
  · rfl
  · apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    exact (hq _ (hideal a a.2 x).2.2.1).symm
  · apply LinearMap.ext; intro a; apply LinearMap.ext; intro x
    exact (hq _ (hideal a a.2 x).2.2.2).symm
  · rfl
  · rfl
  · rfl
  · rfl

/-- If `A` is a pre-Poisson ideal of `P_E` extending `(A, P_A)`, then `crossedDatumOfCompl hAV P_E`
is a crossed system of `P_A` through `V`. -/
theorem isPrePoissonCrossedSystem_crossedDatumOfCompl {A V : Submodule k E} (hAV : IsCompl A V)
    {P_A : PrePoissonAlgebra k A} {P_E : PrePoissonAlgebra k E}
    (hsub : IsPrePoissonSubalgebraOn A P_A P_E) (hideal : IsPrePoissonIdeal A P_E) :
    IsPrePoissonCrossedSystem P_A (crossedDatumOfCompl hAV P_E) := by
  unfold IsPrePoissonCrossedSystem
  rw [crossedDatumOfCompl_toExtendingDatum_eq hAV hideal]
  exact isPrePoissonExtendingStruct_extendingDatumOfCompl hAV hsub

/-- Proposition `\label{62}` (`zls.tex`, lines 833–855): Any pre-Poisson algebra structure on `E`
containing `(A, P_A)` as a pre-Poisson ideal is isomorphic to a crossed product `A ♯ V` via an
isomorphism stabilizing `A` and co-stabilizing `V`. -/
theorem exists_crossedProduct_iso_of_ideal (A : Submodule k E) (P_A : PrePoissonAlgebra k A)
    (P_E : PrePoissonAlgebra k E) (hsub : IsPrePoissonSubalgebraOn A P_A P_E)
    (hideal : IsPrePoissonIdeal A P_E) :
    ∃ (V : Submodule k E) (hAV : IsCompl A V) (C : PrePoissonCrossedDatum k A V)
      (hC : IsPrePoissonCrossedSystem P_A C) (φ : PrePoissonIso hC.crossedProduct P_E),
      (∀ a : A, φ (a, 0) = (a : E)) ∧
      (∀ x : V, φ (0, x) = (x : E)) ∧
      (∀ (a : A) (x : V), V.projectionOnto A hAV.symm (φ (a, x)) = x) := by
  obtain ⟨V, hAV⟩ := Submodule.exists_isCompl A
  have hC := isPrePoissonCrossedSystem_crossedDatumOfCompl hAV hsub hideal
  have hEq : hC.crossedProduct =
      (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV hsub).prePoissonAlgebra := by
    apply PrePoissonAlgebra.ext
    · apply ZinbielAlgebra.ext; intro u v
      change zinbielUnifiedMul P_A.zinbiel
          (crossedDatumOfCompl hAV P_E).toExtendingDatum.toZinbiel v u =
        zinbielUnifiedMul P_A.zinbiel (extendingDatumOfCompl hAV P_E).toZinbiel v u
      rw [crossedDatumOfCompl_toExtendingDatum_eq hAV hideal]
    · change preLieUnifiedMul P_A.preLie
          (crossedDatumOfCompl hAV P_E).toExtendingDatum.toPreLie =
        preLieUnifiedMul P_A.preLie (extendingDatumOfCompl hAV P_E).toPreLie
      rw [crossedDatumOfCompl_toExtendingDatum_eq hAV hideal]
  let φ₀ := realizationIsoOfCompl hAV hsub
  let φ : PrePoissonIso hC.crossedProduct P_E :=
    { toLinearEquiv := φ₀.toLinearEquiv
      map_mul' := fun x y ↦ by rw [hEq]; exact φ₀.map_mul x y
      map_preLie' := fun x y ↦ by rw [hEq]; exact φ₀.map_preLie x y }
  refine ⟨V, hAV, crossedDatumOfCompl hAV P_E, hC, φ,
    fun a ↦ by change φ₀ (a, 0) = a; simp [φ₀],
    fun x ↦ by change φ₀ (0, x) = x; simp [φ₀],
    fun a x ↦ ?_⟩
  change V.projectionOnto A hAV.symm (φ₀ (a, x)) = x
  rw [realizationIsoOfCompl_apply, map_add, V.projectionOnto_apply_right hAV.symm, zero_add,
    V.projectionOnto_apply_left hAV.symm]

end IdealRealization

/-! ### 2. Classification of Crossed Products (`GH^2(V, A)` and Theorem `\label{100}`) -/

section GlobalCrossedCohomology

variable {k A V E : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E]

variable (V) in
/-- Set `GCS(A, V)` of all crossed systems of `P` through `V`. -/
def GCS (P : PrePoissonAlgebra k A) : Type _ :=
  { C : PrePoissonCrossedDatum k A V // IsPrePoissonCrossedSystem P C }

/-- Cohomologous equivalence `C₁ ≈ C₂` on `GCS(A, V)`. -/
def IsCohomCrossedSystem {P : PrePoissonAlgebra k A} (C₁ C₂ : GCS V P) : Prop :=
  IsCohomExtendingStruct ⟨C₁.1.toExtendingDatum, C₁.2⟩ ⟨C₂.1.toExtendingDatum, C₂.2⟩

variable (V) in
/-- Equivalence relation `Setoid` on `GCS V P`. -/
def gh2Setoid (P : PrePoissonAlgebra k A) : Setoid (GCS V P) :=
  Setoid.comap (fun C : GCS V P ↦ (⟨C.1.toExtendingDatum, C.2⟩ : PrePoissonExtendingStructure V P))
    (h2Setoid V P)

variable (V) in
/-- Classifying quotient `GH^2(V, A) = GCS(A, V) / ≈`. -/
def GH2 (P : PrePoissonAlgebra k A) : Type _ :=
  Quotient (gh2Setoid V P)

/-- Pre-Poisson algebra structures on `E` containing `(A, P_A)` as a pre-Poisson ideal. -/
def PrePoissonIdealExt (A : Submodule k E) (P_A : PrePoissonAlgebra k A) : Type _ :=
  { P_E : PrePoissonAlgebra k E // IsPrePoissonSubalgebraOn A P_A P_E ∧ IsPrePoissonIdeal A P_E }

/-- `Setoid` of cohomologous ideal extensions on `E`. -/
def extdIdeal'Setoid {A V : Submodule k E} (hAV : IsCompl A V) (P_A : PrePoissonAlgebra k A) :
    Setoid (PrePoissonIdealExt A P_A) :=
  Setoid.comap (fun P ↦ (⟨P.1, P.2.1⟩ : PrePoissonSubalgExt A P_A)) (extd'Setoid hAV P_A)

/-- Classifying set of cohomologous pre-Poisson structures on `E` containing `(A, P_A)` as an
ideal. -/
def ExtdIdeal' {A V : Submodule k E} (hAV : IsCompl A V) (P_A : PrePoissonAlgebra k A) : Type _ :=
  Quotient (extdIdeal'Setoid hAV P_A)

/-- Theorem `\label{100}` (`zls.tex`, lines 864–870): `Θ : GH^2(V, A) ≃ ExtdIdeal'(E, A)` is a
bijection for any complement `V` of `A` in `E`. -/
noncomputable def gh2EquivExtdIdeal' {A V : Submodule k E} (hAV : IsCompl A V)
    (P_A : PrePoissonAlgebra k A) :
    GH2 V P_A ≃ ExtdIdeal' hAV P_A := by
  let e := prodEquivOfIsCompl A V hAV
  have hideal_map : ∀ C : GCS V P_A,
      IsPrePoissonIdeal A (unifiedSubalgExt hAV C.2).1 := by
    intro C u hu w
    have husym : e.symm u = (⟨u, hu⟩, 0) :=
      e.injective (by rw [e.apply_symm_apply]; simp [e])
    have hmem : ∀ p : A × V, p.2 = 0 → e p ∈ A := fun p hp ↦ by
      have hp' : p = (p.1, 0) := Prod.ext rfl hp
      rw [hp']
      simp [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change e (C.2.prePoissonAlgebra.mul (e.symm u) (e.symm w)) ∈ A
      have heu : e.symm u = (⟨u, hu⟩, 0) := husym
      rw [heu]
      apply hmem
      rw [C.2.prePoissonAlgebra_mul]
      simp
    · change e (C.2.prePoissonAlgebra.mul (e.symm w) (e.symm u)) ∈ A
      have heu : e.symm u = (⟨u, hu⟩, 0) := husym
      rw [heu]
      apply hmem
      rw [C.2.prePoissonAlgebra_mul]
      simp
    · change e (C.2.prePoissonAlgebra.preLie (e.symm u) (e.symm w)) ∈ A
      have heu : e.symm u = (⟨u, hu⟩, 0) := husym
      rw [heu]
      apply hmem
      rw [C.2.prePoissonAlgebra_preLie]
      simp
    · change e (C.2.prePoissonAlgebra.preLie (e.symm w) (e.symm u)) ∈ A
      have heu : e.symm u = (⟨u, hu⟩, 0) := husym
      rw [heu]
      apply hmem
      rw [C.2.prePoissonAlgebra_preLie]
      simp
  refine Equiv.ofBijective
    (Quotient.lift (fun C : GCS V P_A ↦
        Quotient.mk (extdIdeal'Setoid hAV P_A)
          ⟨(unifiedSubalgExt hAV C.2).1, (unifiedSubalgExt hAV C.2).2, hideal_map C⟩)
      fun C₁ C₂ hC ↦ Quotient.sound <| by
        exact Quotient.exact (s := extd'Setoid hAV P_A)
          (congrArg (h2EquivExtd' hAV P_A) (Quotient.sound (s := h2Setoid V P_A) hC)))
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun C₁ C₂ h ↦ ?_) hq
    have hex := Quotient.exact (s := extdIdeal'Setoid hAV P_A) h
    have h2eq : (h2EquivExtd' hAV P_A)
          (Quotient.mk (h2Setoid V P_A) ⟨C₁.1.toExtendingDatum, C₁.2⟩) =
        (h2EquivExtd' hAV P_A)
          (Quotient.mk (h2Setoid V P_A) ⟨C₂.1.toExtendingDatum, C₂.2⟩) :=
      Quotient.sound (s := extd'Setoid hAV P_A) hex
    have hinj := (h2EquivExtd' hAV P_A).injective h2eq
    exact Quotient.sound (s := gh2Setoid V P_A) (Quotient.exact (s := h2Setoid V P_A) hinj)
  · intro q
    refine Quotient.inductionOn q fun P_E ↦ ?_
    have hC := isPrePoissonCrossedSystem_crossedDatumOfCompl hAV P_E.2.1 P_E.2.2
    refine ⟨Quotient.mk (gh2Setoid V P_A) ⟨crossedDatumOfCompl hAV P_E.1, hC⟩, ?_⟩
    apply Quotient.sound
    change IsCohomPrePoissonExt hAV (unifiedSubalgExt hAV hC) ⟨P_E.1, P_E.2.1⟩
    have hEq : unifiedSubalgExt hAV hC = ⟨P_E.1, P_E.2.1⟩ := by
      have hdat : (crossedDatumOfCompl hAV P_E.1).toExtendingDatum =
          extendingDatumOfCompl hAV P_E.1 :=
        crossedDatumOfCompl_toExtendingDatum_eq hAV P_E.2.2
      have hsubEq : unifiedSubalgExt hAV hC =
          unifiedSubalgExt hAV (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2.1) := by
        apply Subtype.ext
        change hC.prePoissonAlgebra.mapEquiv e =
          (isPrePoissonExtendingStruct_extendingDatumOfCompl hAV P_E.2.1).prePoissonAlgebra.mapEquiv
            e
        congr 1
        apply PrePoissonAlgebra.ext
        · apply ZinbielAlgebra.ext; intro u v
          change zinbielUnifiedMul P_A.zinbiel
              (crossedDatumOfCompl hAV P_E.1).toExtendingDatum.toZinbiel v u =
            zinbielUnifiedMul P_A.zinbiel (extendingDatumOfCompl hAV P_E.1).toZinbiel v u
          rw [hdat]
        · change preLieUnifiedMul P_A.preLie
              (crossedDatumOfCompl hAV P_E.1).toExtendingDatum.toPreLie =
            preLieUnifiedMul P_A.preLie (extendingDatumOfCompl hAV P_E.1).toPreLie
          rw [hdat]
      exact hsubEq.trans (unifiedSubalgExt_extendingDatumOfCompl hAV ⟨P_E.1, P_E.2.1⟩)
    rw [hEq]
    exact (extd'Setoid hAV P_A).iseqv.refl _

/-- Counterexample showing that if `A` is only a subalgebra of `E` and not an ideal, there exists a
pre-Poisson algebra structure on `E = k × k` containing `A = k × {0}` as a subalgebra that is not
equivalent to any crossed product `A ♯ V`. -/
theorem counterexample_extdIdeal'_ssubset_extd' :
    let A : Submodule k (k × k) := LinearMap.range (LinearMap.inl k k k)
    ∃ P_E : PrePoissonAlgebra k (k × k),
      IsPrePoissonSubalgebraOn A (0 : PrePoissonAlgebra k A) P_E ∧
      ¬ IsPrePoissonIdeal A P_E := by
  intro A
  let pMul : (k × k) →ₗ[k] (k × k) →ₗ[k] (k × k) :=
    LinearMap.mk₂ k (fun x y : k × k ↦ (0, x.1 * y.2))
      (fun x₁ x₂ y ↦ by ext <;> simp [add_mul])
      (fun c x y ↦ by ext <;> simp [mul_assoc])
      (fun x y₁ y₂ ↦ by ext <;> simp [mul_add])
      (fun c x y ↦ by ext <;> simp [mul_left_comm])
  let P_E : PrePoissonAlgebra k (k × k) :=
    { zinbiel := 0
      preLie := pMul
      preLie_leftSymm' := fun x y z ↦ by
        ext <;> simp [mulAssociator_apply, pMul]; ring
      comm_zinbiel' := fun _ _ _ ↦ by simp [zinbielMul_apply]
      total_preLie' := fun _ _ _ ↦ by simp [pMul] }
  refine ⟨P_E, ⟨fun _ _ ↦ rfl, ?_⟩, fun hideal ↦ ?_⟩
  · rintro ⟨_, ⟨a₁, rfl⟩⟩ ⟨_, ⟨a₂, rfl⟩⟩
    ext <;> simp [P_E, pMul]
  · have hmem : ((1 : k), (0 : k)) ∈ A := ⟨1, rfl⟩
    obtain ⟨_, _, ⟨c, hc⟩, _⟩ := hideal (1, 0) hmem (0, 1)
    have hbad := congrArg Prod.snd hc
    simp [P_E, pMul] at hbad

end GlobalCrossedCohomology

/-! ### 3. Non-Abelian Extensions, Sections, and `H^2_{nab}(V, A)` -/

section NonAbelianExtensions

variable {k A V E F : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]

/-- A pre-Poisson algebra `(B, *, ∘)` is abelian if both `* = 0` and `∘ = 0`. -/
def IsAbelianPrePoisson {B : Type*} [AddCommGroup B] [Module k B]
    (P : PrePoissonAlgebra k B) : Prop :=
  P.mul = 0 ∧ P.preLie = 0

/-- A non-abelian extension `0 → A →^i M →^p V → 0` of `P_V` by `P_A` (`zls.tex`, lines 874–882 and
903–910). -/
structure NonAbelianExtension (P_V : PrePoissonAlgebra k V) (P_A : PrePoissonAlgebra k A)
    (M : Type*) [AddCommGroup M] [Module k M] where
  /-- Pre-Poisson algebra structure on the middle space `M`. -/
  alg : PrePoissonAlgebra k M
  /-- Injective pre-Poisson homomorphism `i : A → M`. -/
  inl : PrePoissonHom P_A alg
  /-- Surjective pre-Poisson homomorphism `p : M → V`. -/
  proj : PrePoissonHom alg P_V
  /-- Injectivity of `i`. -/
  inl_injective : Function.Injective inl
  /-- Surjectivity of `p`. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at `M`: `ker p = range i`. -/
  exact : ∀ e : M, proj e = 0 ↔ e ∈ Set.range inl

/-- An abelian extension is a `NonAbelianExtension` whose kernel `P_A` is abelian. -/
def NonAbelianExtension.IsAbelian {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (_ext : NonAbelianExtension P_V P_A E) : Prop :=
  IsAbelianPrePoisson P_A

/-- A linear map `s : V →ₗ[k] E` is a section of `ext` if `p ∘ s = id_V`. -/
def NonAbelianExtension.IsSection {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) : Prop :=
  ∀ x : V, ext.proj (s x) = x

/-- Cohomologous equivalence of two non-abelian extensions of `P_V` by `P_A` (diagram `\label{E1}`,
`zls.tex`, lines 884–891). -/
def IsCohomNonAbelianExt {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext₁ : NonAbelianExtension P_V P_A E) (ext₂ : NonAbelianExtension P_V P_A F) : Prop :=
  ∃ φ : PrePoissonIso ext₁.alg ext₂.alg,
    (∀ a : A, φ (ext₁.inl a) = ext₂.inl a) ∧
    (∀ e : E, ext₂.proj (φ e) = ext₁.proj e)

/-- Canonical crossed extension `0 → A → A ♯ V → V → 0` (`\label{E2}`, `zls.tex`, lines 893–898)
associated to a crossed system `hC` inducing `P_V` on `V`. -/
def crossedNonAbelianExt {P_A : PrePoissonAlgebra k A} {P_V : PrePoissonAlgebra k V}
    {C : PrePoissonCrossedDatum k A V} (hC : IsPrePoissonCrossedSystem P_A C)
    (hmul : C.mul₂ = P_V.mul) (hpl : C.preLie₂ = P_V.preLie) :
    NonAbelianExtension P_V P_A (A × V) where
  alg := hC.crossedProduct
  inl :=
    { toLinearMap := LinearMap.inl k A V
      map_mul' := fun a b ↦ by
        ext <;> simp [hC.crossedProduct_mul_apply]
      map_preLie' := fun a b ↦ by
        ext <;> simp [hC.crossedProduct_preLie_apply] }
  proj :=
    { toLinearMap := LinearMap.snd k A V
      map_mul' := fun p q ↦ by
        simp [hC.crossedProduct_mul_apply, hmul]
      map_preLie' := fun p q ↦ by
        simp [hC.crossedProduct_preLie_apply, hpl] }
  inl_injective _ _ h := congrArg Prod.fst h
  proj_surjective x := ⟨(0, x), rfl⟩
  exact p := ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, by rintro ⟨a, rfl⟩; rfl⟩

/-- Preimage in `A` of `e - s (p e) ∈ range i` for a section `s` of a non-abelian extension. -/
noncomputable def sectionKerProjFun {P_V : PrePoissonAlgebra k V}
    {P_A : PrePoissonAlgebra k A} (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E)
    (hs : ext.IsSection s) (e : E) : A :=
  Classical.choose ((ext.exact (e - s (ext.proj e))).mp (by
    rw [map_sub, hs (ext.proj e), sub_self]))

theorem inl_sectionKerProjFun {P_V : PrePoissonAlgebra k V}
    {P_A : PrePoissonAlgebra k A} (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E)
    (hs : ext.IsSection s) (e : E) :
    ext.inl (sectionKerProjFun ext s hs e) = e - s (ext.proj e) :=
  Classical.choose_spec ((ext.exact (e - s (ext.proj e))).mp (by
    rw [map_sub, hs (ext.proj e), sub_self]))

/-- Inverse map `A` component for a section `s` of a non-abelian extension: for every `e : E`,
`e - s (p e) ∈ range i`, yielding a unique preimage in `A`. -/
noncomputable def sectionKerProj {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) (hs : ext.IsSection s) : E →ₗ[k] A where
  toFun := sectionKerProjFun ext s hs
  map_add' e₁ e₂ := by
    apply ext.inl_injective
    rw [map_add, inl_sectionKerProjFun, inl_sectionKerProjFun, inl_sectionKerProjFun,
      map_add, map_add]
    abel
  map_smul' c e := by
    apply ext.inl_injective
    simp only [RingHom.id_apply, map_smul, inl_sectionKerProjFun, smul_sub]

theorem inl_sectionKerProj {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) (hs : ext.IsSection s) (e : E) :
    ext.inl (sectionKerProj ext s hs e) = e - s (ext.proj e) :=
  inl_sectionKerProjFun ext s hs e

@[simp] theorem sectionKerProj_inl {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) (hs : ext.IsSection s) (a : A) :
    sectionKerProj ext s hs (ext.inl a) = a := by
  apply ext.inl_injective
  rw [inl_sectionKerProj, (ext.exact (ext.inl a)).mpr ⟨a, rfl⟩, map_zero, sub_zero]

@[simp] theorem sectionKerProj_section {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) (hs : ext.IsSection s) (x : V) :
    sectionKerProj ext s hs (s x) = 0 := by
  apply ext.inl_injective
  rw [inl_sectionKerProj, hs x, sub_self, map_zero]

/-- Theorem `\label{Es}` (`zls.tex`, lines 903–947): Every non-abelian extension of `P_V` by `P_A`
equipped with a section `s` is cohomologous to a crossed extension `0 → A → A ♯ V → V → 0`. -/
theorem nonAbelianExt_cohom_crossed {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (ext : NonAbelianExtension P_V P_A E) (s : V →ₗ[k] E) (hs : ext.IsSection s) :
    ∃ (C : PrePoissonCrossedDatum k A V) (hC : IsPrePoissonCrossedSystem P_A C)
      (hmul : C.mul₂ = P_V.mul) (hpl : C.preLie₂ = P_V.preLie),
      IsCohomNonAbelianExt (crossedNonAbelianExt hC hmul hpl) ext := by
  let q := sectionKerProj ext s hs
  let ev : (A × V) ≃ₗ[k] E :=
    { toFun := fun p ↦ ext.inl p.1 + s p.2
      map_add' := fun p₁ p₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun c p ↦ by simp [smul_add]
      invFun := fun e ↦ (q e, ext.proj e)
      left_inv := fun ⟨a, x⟩ ↦ by
        apply Prod.ext
        · dsimp only; rw [map_add, sectionKerProj_inl, sectionKerProj_section, add_zero]
        · dsimp only; rw [map_add, (ext.exact (ext.inl a)).mpr ⟨a, rfl⟩, zero_add, hs x]
      right_inv := fun e ↦ by
        dsimp only
        rw [inl_sectionKerProj, sub_add_cancel] }
  let C : PrePoissonCrossedDatum k A V :=
    { l₂ := LinearMap.mk₂ k (fun x a ↦ q (ext.alg.mul (s x) (ext.inl a)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      r₂ := LinearMap.mk₂ k (fun x a ↦ q (ext.alg.mul (ext.inl a) (s x)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      f := LinearMap.mk₂ k (fun x y ↦ q (ext.alg.mul (s x) (s y) - s (P_V.mul x y)))
        (fun x₁ x₂ y ↦ by simp [sub_add_sub_comm])
        (fun c x y ↦ by simp [smul_sub])
        (fun x y₁ y₂ ↦ by simp [sub_add_sub_comm])
        (fun c x y ↦ by simp [smul_sub])
      mul₂ := P_V.mul
      ρ₂ := LinearMap.mk₂ k (fun x a ↦ q (ext.alg.preLie (s x) (ext.inl a)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      μ₂ := LinearMap.mk₂ k (fun x a ↦ q (ext.alg.preLie (ext.inl a) (s x)))
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      g := LinearMap.mk₂ k (fun x y ↦ q (ext.alg.preLie (s x) (s y) - s (P_V.preLie x y)))
        (fun x₁ x₂ y ↦ by simp [sub_add_sub_comm])
        (fun c x y ↦ by simp [smul_sub])
        (fun x y₁ y₂ ↦ by simp [sub_add_sub_comm])
        (fun c x y ↦ by simp [smul_sub])
      preLie₂ := P_V.preLie }
  let Q := ext.alg.comapEquiv ev
  have hmulQ : zinbielUnifiedMul P_A.zinbiel C.toExtendingDatum.toZinbiel = Q.mul := by
    have hl₂ : ∀ x b, C.l₂ x b = q (ext.alg.mul (s x) (ext.inl b)) := fun _ _ ↦ rfl
    have hr₂ : ∀ y a, C.r₂ y a = q (ext.alg.mul (ext.inl a) (s y)) := fun _ _ ↦ rfl
    have hf : ∀ x y, C.f x y = q (ext.alg.mul (s x) (s y) - s (P_V.mul x y)) := fun _ _ ↦ rfl
    apply LinearMap.ext; rintro ⟨a, x⟩; apply LinearMap.ext; rintro ⟨b, y⟩; apply Prod.ext
    · change P_A.mul a b + C.l₂ x b + C.r₂ y a + C.f x y =
        q (ext.alg.mul (ext.inl a + s x) (ext.inl b + s y))
      have hsub0 : q (s (P_V.mul x y)) = 0 := sectionKerProj_section ext s hs _
      have hinl : q (ext.inl (P_A.mul a b)) = P_A.mul a b := sectionKerProj_inl ext s hs _
      simp only [hl₂, hr₂, hf, map_sub, hsub0, sub_zero, map_add, LinearMap.add_apply,
        ← ext.inl.map_mul, hinl]
      abel
    · simp only [zinbielUnifiedMul_apply, PrePoissonCrossedDatum.toExtendingDatum_l₁,
        PrePoissonCrossedDatum.toExtendingDatum_r₁, PrePoissonCrossedDatum.toExtendingDatum_mul₂,
        PrePoissonExtendingDatum.toZinbiel_l₁, PrePoissonExtendingDatum.toZinbiel_r₁,
        PrePoissonExtendingDatum.toZinbiel_mul₂, LinearMap.zero_apply, add_zero, C, Q,
        PrePoissonAlgebra.mul_apply, PrePoissonAlgebra.comapEquiv_mul_apply]
      change P_V.mul x y = ext.proj (ext.alg.mul (ext.inl a + s x) (ext.inl b + s y))
      rw [ext.proj.map_mul, map_add ext.proj, map_add ext.proj,
        (ext.exact (ext.inl a)).mpr ⟨a, rfl⟩, (ext.exact (ext.inl b)).mpr ⟨b, rfl⟩,
        zero_add, zero_add, hs x, hs y]
  have hplQ : preLieUnifiedMul P_A.preLie C.toExtendingDatum.toPreLie = Q.preLie := by
    have hρ₂ : ∀ x b, C.ρ₂ x b = q (ext.alg.preLie (s x) (ext.inl b)) := fun _ _ ↦ rfl
    have hμ₂ : ∀ y a, C.μ₂ y a = q (ext.alg.preLie (ext.inl a) (s y)) := fun _ _ ↦ rfl
    have hg : ∀ x y, C.g x y = q (ext.alg.preLie (s x) (s y) - s (P_V.preLie x y)) :=
      fun _ _ ↦ rfl
    apply LinearMap.ext; rintro ⟨a, x⟩; apply LinearMap.ext; rintro ⟨b, y⟩; apply Prod.ext
    · change P_A.preLie a b + C.ρ₂ x b + C.μ₂ y a + C.g x y =
        q (ext.alg.preLie (ext.inl a + s x) (ext.inl b + s y))
      have hsub0 : q (s (P_V.preLie x y)) = 0 := sectionKerProj_section ext s hs _
      have hinl : q (ext.inl (P_A.preLie a b)) = P_A.preLie a b := sectionKerProj_inl ext s hs _
      simp only [hρ₂, hμ₂, hg, map_sub, hsub0, sub_zero, map_add, LinearMap.add_apply,
        ← ext.inl.map_preLie, hinl]
      abel
    · simp only [preLieUnifiedMul_apply, PrePoissonCrossedDatum.toExtendingDatum_ρ₁,
        PrePoissonCrossedDatum.toExtendingDatum_μ₁, PrePoissonCrossedDatum.toExtendingDatum_preLie₂,
        PrePoissonExtendingDatum.toPreLie_ρ₁, PrePoissonExtendingDatum.toPreLie_μ₁,
        PrePoissonExtendingDatum.toPreLie_preLie₂, LinearMap.zero_apply, add_zero, C, Q,
        PrePoissonAlgebra.comapEquiv_preLie_apply]
      change P_V.preLie x y = ext.proj (ext.alg.preLie (ext.inl a + s x) (ext.inl b + s y))
      rw [ext.proj.map_preLie, map_add ext.proj, map_add ext.proj,
        (ext.exact (ext.inl a)).mpr ⟨a, rfl⟩, (ext.exact (ext.inl b)).mpr ⟨b, rfl⟩,
        zero_add, zero_add, hs x, hs y]
  have hC : IsPrePoissonCrossedSystem P_A C := by
    refine ⟨fun u v w ↦ ?_, ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
    · rw [hmulQ]; exact zinbiel_mul_assoc_law Q.zinbiel u v w
    · rw [isPreLieExtendingStruct_iff_leftSymm, hplQ]; exact Q.preLie_leftSymm
    · rw [hmulQ, hplQ]; exact Q.comm_zinbiel u v w
    · rw [hmulQ, hplQ]; have ht := Q.total_preLie u v w; rw [Q.star_apply] at ht; exact ht
  have hQeq : hC.crossedProduct = Q := by
    apply PrePoissonAlgebra.ext
    · apply ZinbielAlgebra.ext; intro u v
      change zinbielUnifiedMul P_A.zinbiel C.toExtendingDatum.toZinbiel v u = Q.mul v u
      rw [hmulQ]
    · exact hplQ
  let φ₀ := ext.alg.isoComapEquiv ev
  let φ : PrePoissonIso hC.crossedProduct ext.alg :=
    { toLinearEquiv := ev
      map_mul' := fun u v ↦ by rw [hQeq]; exact φ₀.map_mul u v
      map_preLie' := fun u v ↦ by rw [hQeq]; exact φ₀.map_preLie u v }
  refine ⟨C, hC, rfl, rfl, φ, fun a ↦ ?_, fun ⟨a, x⟩ ↦ ?_⟩
  · change ext.inl a + s 0 = ext.inl a
    simp
  · change ext.proj (ext.inl a + s x) = x
    rw [map_add, (ext.exact (ext.inl a)).mpr ⟨a, rfl⟩, zero_add, hs x]

end NonAbelianExtensions

/-! ### 4. Local Crossed Systems (`Z^2_{nab}`), `H^2_{nab}`, and Theorem `\label{101}` -/

section LocalCrossedAndTheorem101

variable (k A V : Type*) [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V]

/-- A local crossed datum (non-abelian 2-cochain) `(l₂, r₂, f, ρ₂, μ₂, g)` of `V` in `A`
(`zls.tex`, lines 952–958). -/
structure LocalCrossedDatum where
  /-- Left Zinbiel action of `V` on `A`. -/
  l₂ : V →ₗ[k] Module.End k A
  /-- Right Zinbiel action of `V` on `A`. -/
  r₂ : V →ₗ[k] Module.End k A
  /-- Zinbiel bilinear 2-cocycle `f : V × V → A`. -/
  f : V →ₗ[k] V →ₗ[k] A
  /-- Left pre-Lie action of `V` on `A`. -/
  ρ₂ : V →ₗ[k] Module.End k A
  /-- Right pre-Lie action of `V` on `A`. -/
  μ₂ : V →ₗ[k] Module.End k A
  /-- Pre-Lie bilinear 2-cocycle `g : V × V → A`. -/
  g : V →ₗ[k] V →ₗ[k] A

variable {k A V}

@[ext] theorem LocalCrossedDatum.ext {L₁ L₂ : LocalCrossedDatum k A V}
    (hl₂ : L₁.l₂ = L₂.l₂) (hr₂ : L₁.r₂ = L₂.r₂) (hf : L₁.f = L₂.f)
    (hρ₂ : L₁.ρ₂ = L₂.ρ₂) (hμ₂ : L₁.μ₂ = L₂.μ₂) (hg : L₁.g = L₂.g) : L₁ = L₂ := by
  rcases L₁ with ⟨_, _, _, _, _, _⟩
  rcases L₂ with ⟨_, _, _, _, _, _⟩
  subst hl₂; subst hr₂; subst hf; subst hρ₂; subst hμ₂; subst hg; rfl

/-- Attach a fixed pre-Poisson algebra `P_V` on `V` to a `LocalCrossedDatum` to form a
`PrePoissonCrossedDatum`. -/
def LocalCrossedDatum.toCrossedDatum (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : PrePoissonCrossedDatum k A V where
  l₂ := L.l₂
  r₂ := L.r₂
  f := L.f
  mul₂ := P_V.mul
  ρ₂ := L.ρ₂
  μ₂ := L.μ₂
  g := L.g
  preLie₂ := P_V.preLie

@[simp] theorem LocalCrossedDatum.toCrossedDatum_l₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).l₂ = L.l₂ := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_r₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).r₂ = L.r₂ := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_f (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).f = L.f := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_mul₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).mul₂ = P_V.mul := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_ρ₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).ρ₂ = L.ρ₂ := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_μ₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).μ₂ = L.μ₂ := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_g (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).g = L.g := rfl
@[simp] theorem LocalCrossedDatum.toCrossedDatum_preLie₂ (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : (L.toCrossedDatum P_V).preLie₂ = P_V.preLie := rfl

/-- Predicate stating that `L` is a local crossed system (non-abelian 2-cocycle) of `P_V` by
`P_A`. -/
def IsLocalCrossedSystem (P_A : PrePoissonAlgebra k A) (P_V : PrePoissonAlgebra k V)
    (L : LocalCrossedDatum k A V) : Prop :=
  IsPrePoissonCrossedSystem P_A (L.toCrossedDatum P_V)

/-- Set `Z^2_{nab}(V, A)` of all local crossed systems of `P_V` by `P_A`. -/
def Z2nab (P_V : PrePoissonAlgebra k V) (P_A : PrePoissonAlgebra k A) : Type _ :=
  { L : LocalCrossedDatum k A V // IsLocalCrossedSystem P_A P_V L }

/-- Cohomologous equivalence `L₁ ≈ L₂` of local crossed systems via `ζ : V →ₗ[k] A` satisfying
Eqs. `\label{91}`–`\label{92}`, `\label{94}`, `\label{96}`–`\label{97}`, `\label{99}`
(`zls.tex`, lines 959–964). -/
def IsCohomLocalCrossed {P_V : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (L₁ L₂ : Z2nab P_V P_A) : Prop :=
  ∃ ζ : V →ₗ[k] A,
    (∀ (a : A) (x : V), 0 = P_A.mul a (ζ x) - L₁.1.r₂ x a + L₂.1.r₂ x a) ∧
    (∀ (a : A) (x : V), 0 = P_A.mul (ζ x) a - L₁.1.l₂ x a + L₂.1.l₂ x a) ∧
    (∀ x y : V, ζ (P_V.mul x y) =
      P_A.mul (ζ x) (ζ y) + L₂.1.l₂ x (ζ y) + L₂.1.r₂ y (ζ x) + L₂.1.f x y - L₁.1.f x y) ∧
    (∀ (a : A) (x : V), 0 = P_A.preLie a (ζ x) - L₁.1.μ₂ x a + L₂.1.μ₂ x a) ∧
    (∀ (a : A) (x : V), 0 = P_A.preLie (ζ x) a - L₁.1.ρ₂ x a + L₂.1.ρ₂ x a) ∧
    (∀ x y : V, ζ (P_V.preLie x y) =
      P_A.preLie (ζ x) (ζ y) + L₂.1.ρ₂ x (ζ y) + L₂.1.μ₂ y (ζ x) + L₂.1.g x y - L₁.1.g x y)

/-- Forget the quotient algebra operations on `V` from a `PrePoissonCrossedDatum`. -/
def PrePoissonCrossedDatum.toLocalCrossedDatum (C : PrePoissonCrossedDatum k A V) :
    LocalCrossedDatum k A V where
  l₂ := C.l₂
  r₂ := C.r₂
  f := C.f
  ρ₂ := C.ρ₂
  μ₂ := C.μ₂
  g := C.g

theorem isCohomLocalCrossed_iff_cohomCrossed {P_V : PrePoissonAlgebra k V}
    {P_A : PrePoissonAlgebra k A} (L₁ L₂ : Z2nab P_V P_A) :
    IsCohomLocalCrossed L₁ L₂ ↔
      IsCohomCrossedSystem ⟨L₁.1.toCrossedDatum P_V, L₁.2⟩ ⟨L₂.1.toCrossedDatum P_V, L₂.2⟩ := by
  refine exists_congr fun ζ ↦ ?_
  dsimp only
  rw [isExtendingMorphismPair_def]
  simp

/-- Equivalence relation `Setoid` on `Z^2_{nab}(V, A)`. -/
def h2nabSetoid (P_V : PrePoissonAlgebra k V) (P_A : PrePoissonAlgebra k A) :
    Setoid (Z2nab P_V P_A) where
  r := IsCohomLocalCrossed
  iseqv :=
    { refl := fun L ↦ (isCohomLocalCrossed_iff_cohomCrossed L L).mpr
        ((gh2Setoid V P_A).iseqv.refl _)
      symm := fun {L₁ L₂} h ↦ (isCohomLocalCrossed_iff_cohomCrossed L₂ L₁).mpr
        ((gh2Setoid V P_A).iseqv.symm ((isCohomLocalCrossed_iff_cohomCrossed L₁ L₂).mp h))
      trans := fun {L₁ L₂ L₃} h₁ h₂ ↦ (isCohomLocalCrossed_iff_cohomCrossed L₁ L₃).mpr
        ((gh2Setoid V P_A).iseqv.trans
          ((isCohomLocalCrossed_iff_cohomCrossed L₁ L₂).mp h₁)
          ((isCohomLocalCrossed_iff_cohomCrossed L₂ L₃).mp h₂)) }

/-- Non-abelian second cohomology `H^2_{nab}(V, A) = Z^2_{nab}(V, A) / ≈`. -/
def H2nab (P_V : PrePoissonAlgebra k V) (P_A : PrePoissonAlgebra k A) : Type _ :=
  Quotient (h2nabSetoid P_V P_A)

/-- `Setoid` of cohomologous non-abelian extensions of `P_V` by `P_A` on carrier `A × V`. -/
def nonAbelianExtSetoid (P_V : PrePoissonAlgebra k V) (P_A : PrePoissonAlgebra k A) :
    Setoid (NonAbelianExtension P_V P_A (A × V)) where
  r := IsCohomNonAbelianExt
  iseqv :=
    { refl := fun ext ↦ ⟨PrePoissonIso.refl ext.alg, fun _ ↦ rfl, fun _ ↦ rfl⟩
      symm := fun {e₁ e₂} ⟨φ, hi, hp⟩ ↦
        ⟨φ.symm,
         fun a ↦ by apply φ.bijective.1; rw [φ.apply_symm_apply, hi a],
         fun x ↦ by have hx := hp (φ.symm x); rw [φ.apply_symm_apply] at hx; exact hx.symm⟩
      trans := fun {e₁ e₂ e₃} ⟨φ₁, hi₁, hp₁⟩ ⟨φ₂, hi₂, hp₂⟩ ↦
        ⟨φ₁.trans φ₂,
         fun a ↦ by change φ₂ (φ₁ _) = _; rw [hi₁ a, hi₂ a],
         fun x ↦ by change e₃.proj (φ₂ (φ₁ x)) = e₁.proj x; rw [hp₂ (φ₁ x), hp₁ x]⟩ }

/-- Theorem `\label{101}`(a) (`zls.tex`, lines 978–981): `Φ : H^2_{nab}(V, A) → Ext(V, A)` sending
`[L]` to `[A ♯_L V]` is a bijection onto cohomologous equivalence classes of non-abelian extensions
of `P_V` by `P_A` on `A × V`. -/
noncomputable def h2nabEquivNonAbelianExtQuot (P_V : PrePoissonAlgebra k V)
    (P_A : PrePoissonAlgebra k A) :
    H2nab P_V P_A ≃ Quotient (nonAbelianExtSetoid P_V P_A) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun L : Z2nab P_V P_A ↦
        Quotient.mk (nonAbelianExtSetoid P_V P_A)
          (crossedNonAbelianExt L.2 rfl rfl))
      fun L₁ L₂ hL ↦ Quotient.sound <| by
        obtain ⟨ζ, hp⟩ := (isCohomLocalCrossed_iff_cohomCrossed L₁ L₂).mp hL
        let ψ := PrePoissonIso.ofBijectiveHom
          (unifiedMorphismOfPair L₁.2 L₂.2 hp)
          ((bijective_unifiedMorphismOfPair_iff L₁.2 L₂.2 hp).mpr Function.bijective_id)
        exact ⟨ψ, fun a ↦ by change (a + ζ 0, LinearMap.id 0) = (a, 0); simp,
          fun ⟨a, x⟩ ↦ rfl⟩)
    ⟨?_, ?_⟩
  · intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun L₁ L₂ h ↦ ?_) hq
    obtain ⟨φ, hi, hp⟩ := Quotient.exact (s := nonAbelianExtSetoid P_V P_A) h
    apply Quotient.sound
    change IsCohomLocalCrossed L₁ L₂
    rw [isCohomLocalCrossed_iff_cohomCrossed]
    have hfix : ∀ a : A, φ.toPrePoissonHom (a, 0) = (a, 0) := fun a ↦ hi a
    have hpair : IsExtendingMorphismPair P_A (L₁.1.toCrossedDatum P_V).toExtendingDatum
        (L₂.1.toCrossedDatum P_V).toExtendingDatum
        ((LinearMap.fst k A V).comp (φ.toPrePoissonHom.toLinearMap.comp (LinearMap.inr k A V)))
        ((LinearMap.snd k A V).comp (φ.toPrePoissonHom.toLinearMap.comp (LinearMap.inr k A V))) :=
      (extendingMorphismEquiv L₁.2 L₂.2 ⟨φ.toPrePoissonHom, hfix⟩).2
    have hη : (LinearMap.snd k A V).comp
        (φ.toPrePoissonHom.toLinearMap.comp (LinearMap.inr k A V)) = LinearMap.id := by
      ext x
      exact hp (0, x)
    rw [hη] at hpair
    exact ⟨_, hpair⟩
  · intro q
    refine Quotient.inductionOn q fun ext ↦ ?_
    have hsurj : LinearMap.range ext.proj.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr ext.proj_surjective
    obtain ⟨s, hs_comp⟩ := ext.proj.toLinearMap.exists_rightInverse_of_surjective hsurj
    have hs : ext.IsSection s := fun x ↦ LinearMap.congr_fun hs_comp x
    obtain ⟨C, hC, hmul, hpl, hcohom⟩ := nonAbelianExt_cohom_crossed ext s hs
    let L₀ := C.toLocalCrossedDatum
    have hCEq : L₀.toCrossedDatum P_V = C := by
      ext <;> simp [L₀, PrePoissonCrossedDatum.toLocalCrossedDatum, hmul, hpl]
    have hL₀ : IsLocalCrossedSystem P_A P_V L₀ := by
      unfold IsLocalCrossedSystem
      rwa [hCEq]
    refine ⟨Quotient.mk (h2nabSetoid P_V P_A) ⟨L₀, hL₀⟩, ?_⟩
    apply Quotient.sound
    obtain ⟨φ, hi, hp⟩ := hcohom
    have hAlg : hL₀.crossedProduct = hC.crossedProduct := by
      apply PrePoissonAlgebra.ext
      · apply ZinbielAlgebra.ext; intro u v
        change zinbielUnifiedMul P_A.zinbiel (L₀.toCrossedDatum P_V).toExtendingDatum.toZinbiel v u
          = zinbielUnifiedMul P_A.zinbiel C.toExtendingDatum.toZinbiel v u
        rw [hCEq]
      · change preLieUnifiedMul P_A.preLie (L₀.toCrossedDatum P_V).toExtendingDatum.toPreLie =
            preLieUnifiedMul P_A.preLie C.toExtendingDatum.toPreLie
        rw [hCEq]
    refine ⟨{ toLinearEquiv := φ.toLinearEquiv
              map_mul' := fun x y ↦ by
                change φ (hL₀.crossedProduct.mul x y) = ext.alg.mul (φ x) (φ y)
                rw [hAlg]; exact φ.map_mul x y
              map_preLie' := fun x y ↦ by
                change φ (hL₀.crossedProduct.preLie x y) = ext.alg.preLie (φ x) (φ y)
                rw [hAlg]; exact φ.map_preLie x y },
      hi, hp⟩

/-- Helper equality in `Σ P_V : PrePoissonAlgebra k V, H2nab P_V P_A` when `P₁ = P₂`. -/
theorem sigma_h2nab_mk_eq {P₁ P₂ : PrePoissonAlgebra k V} {P_A : PrePoissonAlgebra k A}
    (hP : P₁ = P₂) (L₁ : Z2nab P₁ P_A) (L₂ : Z2nab P₂ P_A)
    (hco : IsCohomCrossedSystem ⟨L₁.1.toCrossedDatum P₁, L₁.2⟩ ⟨L₂.1.toCrossedDatum P₁, by
      subst hP; exact L₂.2⟩) :
    (⟨P₁, Quotient.mk (h2nabSetoid P₁ P_A) L₁⟩ : Σ P_V, H2nab P_V P_A) =
      ⟨P₂, Quotient.mk (h2nabSetoid P₂ P_A) L₂⟩ := by
  subst hP
  congr 1
  exact Quotient.sound ((isCohomLocalCrossed_iff_cohomCrossed L₁ L₂).mpr hco)

/-- Theorem `\label{101}`(b) (`zls.tex`, lines 982–985): Disjoint union decomposition
`GH^2(V, A) ≃ Σ P_V : PrePoissonAlgebra k V, H^2_{nab}(V, A)`. -/
def gh2EquivSigmaH2nab (P_A : PrePoissonAlgebra k A) :
    GH2 V P_A ≃ Σ P_V : PrePoissonAlgebra k V, H2nab P_V P_A where
  toFun := Quotient.lift
    (fun C : GCS V P_A ↦
      ⟨C.2.quotientPrePoisson,
       Quotient.mk (h2nabSetoid C.2.quotientPrePoisson P_A)
         ⟨C.1.toLocalCrossedDatum, by
            unfold IsLocalCrossedSystem
            have hCEq : C.1.toLocalCrossedDatum.toCrossedDatum C.2.quotientPrePoisson = C.1 := by
              ext <;> simp [PrePoissonCrossedDatum.toLocalCrossedDatum]
            rw [hCEq]; exact C.2⟩⟩)
    fun C₁ C₂ h ↦ by
      obtain ⟨ζ, hp⟩ := h
      have hmul : C₁.1.mul₂ = C₂.1.mul₂ := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        simpa using hp.2.2.2.1 x y
      have hpl : C₁.1.preLie₂ = C₂.1.preLie₂ := by
        apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
        simpa using hp.2.2.2.2.2.2.2.2.1 x y
      have hPV : C₁.2.quotientPrePoisson = C₂.2.quotientPrePoisson := by
        apply PrePoissonAlgebra.ext
        · apply ZinbielAlgebra.ext; intro x y
          change C₁.1.mul₂ y x = C₂.1.mul₂ y x; rw [hmul]
        · exact hpl
      apply sigma_h2nab_mk_eq hPV
      have hCEq₁ : C₁.1.toLocalCrossedDatum.toCrossedDatum C₁.2.quotientPrePoisson = C₁.1 := by
        ext <;> simp [PrePoissonCrossedDatum.toLocalCrossedDatum]
      have hCEq₂ : C₂.1.toLocalCrossedDatum.toCrossedDatum C₁.2.quotientPrePoisson = C₂.1 := by
        ext <;> simp [PrePoissonCrossedDatum.toLocalCrossedDatum, ← hmul, ← hpl]
      refine ⟨ζ, ?_⟩
      simpa only [hCEq₁, hCEq₂] using hp
  invFun p :=
    Quotient.liftOn p.2
      (fun L : Z2nab p.1 P_A ↦ Quotient.mk (gh2Setoid V P_A) ⟨L.1.toCrossedDatum p.1, L.2⟩)
      fun L₁ L₂ hL ↦ Quotient.sound ((isCohomLocalCrossed_iff_cohomCrossed L₁ L₂).mp hL)
  left_inv q := Quotient.inductionOn q fun C ↦ by
    apply Quotient.sound
    have hisCohom : ∀ {Ω₁ Ω₂ : PrePoissonExtendingDatum k A V}
        (h₁ : IsPrePoissonExtendingStruct P_A Ω₁) (h₂ : IsPrePoissonExtendingStruct P_A Ω₂),
        Ω₁ = Ω₂ → IsCohomExtendingStruct ⟨Ω₁, h₁⟩ ⟨Ω₂, h₂⟩ := by
      rintro _ _ _ _ rfl
      exact (h2Setoid V P_A).iseqv.refl _
    apply hisCohom _ C.2
    exact congrArg PrePoissonCrossedDatum.toExtendingDatum
      (PrePoissonCrossedDatum.ext rfl rfl rfl C.2.quotientPrePoisson_mul rfl rfl rfl rfl)
  right_inv := by
    rintro ⟨P_V, q⟩
    refine Quotient.inductionOn q fun L ↦ ?_
    have hPV : L.2.quotientPrePoisson = P_V := by
      apply PrePoissonAlgebra.ext
      · apply ZinbielAlgebra.ext; intro x y; rfl
      · rfl
    apply sigma_h2nab_mk_eq hPV
    exact (gh2Setoid V P_A).iseqv.refl _

end LocalCrossedAndTheorem101

/-! ### 5. Explicit Classification of `GH^2(k_0, k_0^n)` (Example 3.7) -/

section Example37

variable (k : Type*) [Field k] (n : ℕ)

/-- Sharp operator/vector six-tuple `(α, β, θ₀, γ, lmb, υ₀)` parameterizing local crossed systems
`Z^2_{nab}(k_0, k_0^n)` of the 1-dimensional abelian pre-Poisson algebra `k_0` through the
`n`-dimensional abelian pre-Poisson algebra `k_0^n` (Example 3.7, `zls.tex`, lines 991–1046). -/
structure AbelianSixTuple where
  /-- Left pre-Lie operator `α = ρ₂(1) ∈ End_k(k^n)`. -/
  α : Module.End k (Fin n → k)
  /-- Right pre-Lie operator `β = μ₂(1) ∈ End_k(k^n)`. -/
  β : Module.End k (Fin n → k)
  /-- Pre-Lie cocycle vector `θ₀ = g(1, 1) ∈ k^n`. -/
  θ₀ : Fin n → k
  /-- Left Zinbiel operator `γ = l₂(1) ∈ End_k(k^n)`. -/
  γ : Module.End k (Fin n → k)
  /-- Right Zinbiel operator `lmb = r₂(1) ∈ End_k(k^n)`. -/
  lmb : Module.End k (Fin n → k)
  /-- Zinbiel cocycle vector `υ₀ = f(1, 1) ∈ k^n`. -/
  υ₀ : Fin n → k
  /-- Eq. `\label{za8}`: `lmb ∘ γ + lmb^2 = 0`. -/
  lmb_comp_gamma_add_sq : lmb * γ + lmb * lmb = 0
  /-- Eq. `\label{za9}`: `γ ∘ lmb = lmb ∘ γ + lmb^2`. -/
  gamma_comp_lmb : γ * lmb = lmb * γ + lmb * lmb
  /-- Eq. `\label{za10}`: `γ^2 = 0`. -/
  gamma_sq : γ * γ = 0
  /-- Eq. `\label{za11}`: `γ(υ₀) = 2 lmb(υ₀)`. -/
  gamma_upsilon : γ υ₀ = lmb υ₀ + lmb υ₀
  /-- Eq. `\label{pra7}`: `β ∘ α = α ∘ β + β^2`. -/
  beta_comp_alpha : β * α = α * β + β * β
  /-- Eq. `\label{a51}`: `lmb ∘ α = γ ∘ β + lmb ∘ β`. -/
  lmb_comp_alpha : lmb * α = γ * β + lmb * β
  /-- Eq. `\label{a52}`: `lmb ∘ α - lmb ∘ β = α ∘ lmb`. -/
  lmb_alpha_sub_beta : lmb * α - lmb * β = α * lmb
  /-- Eq. `\label{a53}`: `α ∘ γ = γ ∘ α`. -/
  alpha_comm_gamma : α * γ = γ * α
  /-- Eq. `\label{a54}`: `α(υ₀) = γ(θ₀)`. -/
  alpha_upsilon : α υ₀ = γ θ₀
  /-- Eq. `\label{a62}`: `β ∘ lmb + β ∘ γ = γ ∘ β`. -/
  beta_lmb_add_gamma : β * lmb + β * γ = γ * β
  /-- Eq. `\label{a63}`: `2 (γ ∘ α) = 0`. -/
  two_gamma_alpha : γ * α + γ * α = 0
  /-- Eq. `\label{a64}`: `2 β(υ₀) = 2 γ(θ₀)`. -/
  two_beta_upsilon : β υ₀ + β υ₀ = γ θ₀ + γ θ₀

variable {k n}

@[ext] theorem AbelianSixTuple.ext {T₁ T₂ : AbelianSixTuple k n}
    (hα : T₁.α = T₂.α) (hβ : T₁.β = T₂.β) (hθ : T₁.θ₀ = T₂.θ₀)
    (hγ : T₁.γ = T₂.γ) (hlmb : T₁.lmb = T₂.lmb) (hυ : T₁.υ₀ = T₂.υ₀) : T₁ = T₂ := by
  rcases T₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  rcases T₂ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  subst hα; subst hβ; subst hθ; subst hγ; subst hlmb; subst hυ; rfl

/-- Over every field `k`, Eqs. `\label{za8}` and `\label{za9}` together force `γ ∘ lmb = 0`. -/
theorem AbelianSixTuple.gamma_comp_lmb_eq_zero (T : AbelianSixTuple k n) :
    T.γ * T.lmb = 0 :=
  T.gamma_comp_lmb.trans T.lmb_comp_gamma_add_sq

/-- When `(2 : k) ≠ 0`, `AbelianSixTuple` satisfies `α ∘ γ = γ ∘ α = 0` and
`α(υ₀) = β(υ₀) = γ(θ₀)`. -/
theorem AbelianSixTuple.char_ne_two_relations (T : AbelianSixTuple k n) (h2 : (2 : k) ≠ 0) :
    T.γ * T.α = 0 ∧ T.α * T.γ = 0 ∧ T.β T.υ₀ = T.γ T.θ₀ := by
  have hγα : T.γ * T.α = 0 := by
    have hsmul : (2 : k) • (T.γ * T.α) = 0 := by
      rw [two_smul, T.two_gamma_alpha]
    exact (smul_eq_zero.mp hsmul).resolve_left h2
  have hβυ : T.β T.υ₀ = T.γ T.θ₀ := by
    have hsmul : (2 : k) • (T.β T.υ₀ - T.γ T.θ₀) = 0 := by
      calc (2 : k) • (T.β T.υ₀ - T.γ T.θ₀)
          = (T.β T.υ₀ + T.β T.υ₀) - (T.γ T.θ₀ + T.γ T.θ₀) := by rw [two_smul]; abel
        _ = 0 := sub_eq_zero.mpr T.two_beta_upsilon
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left h2)
  exact ⟨hγα, T.alpha_comm_gamma.trans hγα, hβυ⟩

/-- Linear map `k →ₗ[k] Module.End k (Fin n → k)` sending `x ↦ x • u`. -/
def smulEndMap (u : Module.End k (Fin n → k)) : k →ₗ[k] Module.End k (Fin n → k) where
  toFun x := x • u
  map_add' x y := add_smul x y u
  map_smul' c x := by simp [mul_smul]

/-- Bilinear map `k →ₗ[k] k →ₗ[k] (Fin n → k)` sending `(x, y) ↦ (x * y) • v`. -/
def mulSmulVecMap (v : Fin n → k) : k →ₗ[k] k →ₗ[k] (Fin n → k) :=
  LinearMap.mk₂ k (fun x y ↦ (x * y) • v)
    (fun x₁ x₂ y ↦ by rw [add_mul, add_smul])
    (fun c x y ↦ by simp [mul_assoc, mul_smul])
    (fun x y₁ y₂ ↦ by rw [mul_add, add_smul])
    (fun c x y ↦ by simp [mul_left_comm, mul_smul])

/-- Local crossed datum `(ρ₂, μ₂, g, l₂, r₂, f)` associated to an `AbelianSixTuple`
(`zls.tex`, lines 1034–1037, with `x, y ∈ k` and `a ∈ k^n`). -/
def AbelianSixTuple.toLocalCrossedDatum (T : AbelianSixTuple k n) :
    LocalCrossedDatum k (Fin n → k) k where
  l₂ := smulEndMap T.γ
  r₂ := smulEndMap T.lmb
  f := mulSmulVecMap T.υ₀
  ρ₂ := smulEndMap T.α
  μ₂ := smulEndMap T.β
  g := mulSmulVecMap T.θ₀

theorem AbelianSixTuple.isLocalCrossedSystem (T : AbelianSixTuple k n) :
    IsLocalCrossedSystem (0 : PrePoissonAlgebra k (Fin n → k)) (0 : PrePoissonAlgebra k k)
      T.toLocalCrossedDatum := by
  have heval : ∀ {p q : Module.End k (Fin n → k)}, p = q → ∀ a, p a = q a :=
    fun h a ↦ DFunLike.congr_fun h a
  have hmul : ∀ u v : (Fin n → k) × k,
      zinbielUnifiedMul (0 : PrePoissonAlgebra k (Fin n → k)).zinbiel
        ((T.toLocalCrossedDatum.toCrossedDatum 0).toExtendingDatum.toZinbiel) u v =
      (u.2 • T.γ v.1 + v.2 • T.lmb u.1 + (u.2 * v.2) • T.υ₀, 0) :=
    fun _ _ ↦ by apply Prod.ext <;> simp [AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
      mulSmulVecMap, zinbielMul_apply]
  have hpl : ∀ u v : (Fin n → k) × k,
      preLieUnifiedMul (0 : PrePoissonAlgebra k (Fin n → k)).preLie
        ((T.toLocalCrossedDatum.toCrossedDatum 0).toExtendingDatum.toPreLie) u v =
      (u.2 • T.α v.1 + v.2 • T.β u.1 + (u.2 * v.2) • T.θ₀, 0) :=
    fun _ _ ↦ by apply Prod.ext <;> simp [AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
      mulSmulVecMap]
  refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_, ?_,
    fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_, fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ ↦ ?_⟩
  · simp only [hmul, Prod.mk_add_mk, add_zero, zero_smul, zero_mul, add_zero, zero_add]
    refine Prod.ext ?_ rfl
    simp only [map_add, map_smul, smul_add, mul_zero, zero_smul, add_zero, smul_smul]
    have h1 := congrArg ((x * y) • ·) (heval T.gamma_sq c)
    have h2 := congrArg ((x * z) • ·) (heval T.gamma_comp_lmb b)
    have h3 := congrArg ((y * z) • ·) (heval T.lmb_comp_gamma_add_sq a)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply, smul_add,
      smul_zero] at h1 h2 h3
    have hxyz : x * (y * z) = z * (x * y) := by ring
    have hyxz : z * (y * x) = z * (x * y) := by ring
    simp only [mul_comm z x, mul_comm z y]
    rw [h1, h2, hxyz, hyxz, T.gamma_upsilon, smul_add]
    have h3' : (y * z) • T.lmb (T.γ a) + (y * z) • T.lmb (T.lmb a) = 0 := h3
    calc 0 + ((x * z) • T.lmb (T.γ b) + (x * z) • T.lmb (T.lmb b)) +
          ((z * (x * y)) • T.lmb T.υ₀ + (z * (x * y)) • T.lmb T.υ₀)
        = (0 + ((x * z) • T.lmb (T.γ b) + (x * z) • T.lmb (T.lmb b)) +
            ((z * (x * y)) • T.lmb T.υ₀ + (z * (x * y)) • T.lmb T.υ₀)) +
            ((y * z) • T.lmb (T.γ a) + (y * z) • T.lmb (T.lmb a)) := by rw [h3', add_zero]
      _ = _ := by abel
  · rw [isPreLieExtendingStruct_iff_leftSymm]
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
    simp only [mulAssociator_apply, hpl, Prod.mk_sub_mk, sub_self, zero_smul, zero_mul, mul_zero,
      add_zero, zero_add]
    refine Prod.ext ?_ rfl
    simp only [map_add, map_smul, smul_add, smul_smul, mul_comm z x, mul_comm z y]
    have ha := congrArg ((y * z) • ·) (heval T.beta_comp_alpha a)
    have hb := congrArg ((x * z) • ·) (heval T.beta_comp_alpha b)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, smul_add] at ha hb
    have hxy : x * y = y * x := mul_comm x y
    have h2 : x * (y * z) = y * (x * z) := by ring
    rw [ha, hb, hxy, h2]
    abel
  · simp only [commBracket_apply, hpl, hmul, Prod.mk_sub_mk, sub_self, zero_smul, zero_mul,
      mul_zero, add_zero, zero_add]
    refine Prod.ext ?_ rfl
    simp only [map_sub, map_add, map_smul, smul_sub, smul_add, smul_smul,
      mul_comm z x, mul_comm z y]
    have ha1 := congrArg ((y * z) • ·) (heval T.lmb_comp_alpha a)
    have hb1 := congrArg ((x * z) • ·) (heval T.lmb_alpha_sub_beta b)
    have hc1 := congrArg ((x * y) • ·) (heval T.alpha_comm_gamma c)
    simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, smul_add,
      smul_sub] at ha1 hb1 hc1
    have hxy : x * y = y * x := mul_comm x y
    have hxyz : x * (y * z) = y * (x * z) := by ring
    have ha1' : (y * z) • T.lmb (T.β a) - (y * z) • T.lmb (T.α a) = -((y * z) • T.γ (T.β a)) := by
      rw [ha1]; abel
    calc (x * z) • T.lmb (T.α b) + (y * z) • T.lmb (T.β a) + (z * (x * y)) • T.lmb T.θ₀ -
          ((y * z) • T.lmb (T.α a) + (x * z) • T.lmb (T.β b) + (z * (y * x)) • T.lmb T.θ₀)
        = ((x * z) • T.lmb (T.α b) - (x * z) • T.lmb (T.β b)) +
          ((y * z) • T.lmb (T.β a) - (y * z) • T.lmb (T.α a)) := by rw [← hxy]; abel
      _ = (x * z) • T.α (T.lmb b) + -((y * z) • T.γ (T.β a)) +
          ((x * y) • T.γ (T.α c) - (x * y) • T.γ (T.α c)) +
          ((y * (x * z)) • T.γ T.θ₀ - (y * (x * z)) • T.γ T.θ₀) := by
            rw [hb1, ha1', sub_self, sub_self, add_zero, add_zero]
      _ = (x * y) • T.α (T.γ c) + (x * z) • T.α (T.lmb b) + (x * (y * z)) • T.α T.υ₀ -
          ((y * x) • T.γ (T.α c) + (y * z) • T.γ (T.β a) + (y * (x * z)) • T.γ T.θ₀) := by
            rw [hc1, ← hxy, hxyz, T.alpha_upsilon]; abel
  · simp only [hmul, hpl, Prod.mk_add_mk, add_zero, zero_smul, zero_mul, mul_zero, zero_add]
    refine Prod.ext ?_ rfl
    simp only [map_add, map_smul, smul_add, smul_smul, mul_comm z x, mul_comm z y]
    have ha := congrArg ((y * z) • ·) (heval T.beta_lmb_add_gamma a)
    have hb := congrArg ((x * z) • ·) (heval T.beta_lmb_add_gamma b)
    have hc := congrArg ((x * y) • ·) (heval T.two_gamma_alpha c)
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply, smul_add,
      smul_zero] at ha hb hc
    have hyx : y * x = x * y := mul_comm y x
    have h1 : z * (x * y) = x * (y * z) := by ring
    have h2 : y * (x * z) = x * (y * z) := by ring
    have hβυ : (x * (y * z)) • T.β T.υ₀ + (x * (y * z)) • T.β T.υ₀ =
        (x * (y * z)) • T.γ T.θ₀ + (x * (y * z)) • T.γ T.θ₀ := by
      rw [← smul_add, T.two_beta_upsilon, smul_add]
    calc (x * z) • T.β (T.γ b) + (y * z) • T.β (T.lmb a) + (z * (x * y)) • T.β T.υ₀ +
          ((y * z) • T.β (T.γ a) + (x * z) • T.β (T.lmb b) + (z * (y * x)) • T.β T.υ₀)
        = ((y * z) • T.β (T.lmb a) + (y * z) • T.β (T.γ a)) +
          ((x * z) • T.β (T.lmb b) + (x * z) • T.β (T.γ b)) +
          ((x * (y * z)) • T.β T.υ₀ + (x * (y * z)) • T.β T.υ₀) + 0 := by
            rw [hyx, h1]; abel
      _ = (y * z) • T.γ (T.β a) + (x * z) • T.γ (T.β b) +
          ((x * (y * z)) • T.γ T.θ₀ + (x * (y * z)) • T.γ T.θ₀) +
          ((x * y) • T.γ (T.α c) + (x * y) • T.γ (T.α c)) := by rw [ha, hb, hβυ, hc]
      _ = (x * y) • T.γ (T.α c) + (x * z) • T.γ (T.β b) + (x * (y * z)) • T.γ T.θ₀ +
          ((y * x) • T.γ (T.α c) + (y * z) • T.γ (T.β a) + (y * (x * z)) • T.γ T.θ₀) := by
            rw [hyx, h2]; abel

/-- Bijection `Z^2_{nab}(k_0, k_0^n) ≃ AbelianSixTuple k n` (Example 3.7, `zls.tex`, line 1031). -/
def z2nabZeroEquivAbelianSixTuple :
    Z2nab (0 : PrePoissonAlgebra k k) (0 : PrePoissonAlgebra k (Fin n → k)) ≃
      AbelianSixTuple k n where
  toFun L :=
    have hm : ∀ u v : (Fin n → k) × k,
        zinbielUnifiedMul (0 : PrePoissonAlgebra k (Fin n → k)).zinbiel
          ((L.1.toCrossedDatum (0 : PrePoissonAlgebra k k)).toExtendingDatum.toZinbiel) u v =
        (L.1.l₂ u.2 v.1 + L.1.r₂ v.2 u.1 + L.1.f u.2 v.2, 0) :=
      fun _ _ ↦ by apply Prod.ext <;> simp [zinbielMul_apply]
    have hp : ∀ u v : (Fin n → k) × k,
        preLieUnifiedMul (0 : PrePoissonAlgebra k (Fin n → k)).preLie
          ((L.1.toCrossedDatum (0 : PrePoissonAlgebra k k)).toExtendingDatum.toPreLie) u v =
        (L.1.ρ₂ u.2 v.1 + L.1.μ₂ v.2 u.1 + L.1.g u.2 v.2, 0) :=
      fun _ _ ↦ by apply Prod.ext <;> simp
    have hls := isPreLieExtendingStruct_iff_leftSymm.mp L.2.2.1
    { α := L.1.ρ₂ 1
      β := L.1.μ₂ 1
      θ₀ := L.1.g 1 1
      γ := L.1.l₂ 1
      lmb := L.1.r₂ 1
      υ₀ := L.1.f 1 1
      lmb_comp_gamma_add_sq := by
        apply LinearMap.ext; intro a; have hr := congrArg Prod.fst (L.2.1 (a, 0) (0, 1) (0, 1))
        simp only [hm, Prod.mk_add_mk, map_zero, LinearMap.zero_apply, zero_add, add_zero] at hr
        simpa [mul_apply_eq_comp, add_comm] using hr.symm
      gamma_comp_lmb := by
        apply LinearMap.ext; intro a; have hr := congrArg Prod.fst (L.2.1 (0, 1) (a, 0) (0, 1))
        simpa [hm, mul_apply_eq_comp, add_comm] using hr
      gamma_sq := by
        apply LinearMap.ext; intro a; have hr := congrArg Prod.fst (L.2.1 (0, 1) (0, 1) (a, 0))
        simpa [hm, mul_apply_eq_comp] using hr
      gamma_upsilon := by
        have hr := congrArg Prod.fst (L.2.1 (0, 1) (0, 1) (0, 1))
        simpa [hm] using hr
      beta_comp_alpha := by
        apply LinearMap.ext; intro a; have hr := congrArg Prod.fst (hls (a, 0) (0, 1) (0, 1))
        simp only [mulAssociator_apply, hp, Prod.mk_sub_mk, map_zero, LinearMap.zero_apply,
          add_zero, zero_add, sub_zero] at hr
        simp only [LinearMap.add_apply, mul_apply_eq_comp]
        calc L.1.μ₂ 1 (L.1.ρ₂ 1 a)
            = (L.1.μ₂ 1 (L.1.ρ₂ 1 a) - L.1.ρ₂ 1 (L.1.μ₂ 1 a)) + L.1.ρ₂ 1 (L.1.μ₂ 1 a) := by abel
          _ = L.1.μ₂ 1 (L.1.μ₂ 1 a) + L.1.ρ₂ 1 (L.1.μ₂ 1 a) := by rw [← hr]
          _ = L.1.ρ₂ 1 (L.1.μ₂ 1 a) + L.1.μ₂ 1 (L.1.μ₂ 1 a) := add_comm _ _
      lmb_comp_alpha := by
        apply LinearMap.ext; intro a
        have hr := congrArg Prod.fst (L.2.2.2.1 (a, 0) (0, 1) (0, 1))
        simp only [commBracket_apply, hp, hm, Prod.mk_sub_mk, map_zero, LinearMap.zero_apply,
          map_sub, neg_zero, add_zero, zero_add, zero_sub] at hr
        have hr' : L.1.r₂ 1 (L.1.μ₂ 1 a) - L.1.r₂ 1 (L.1.ρ₂ 1 a) = -L.1.l₂ 1 (L.1.μ₂ 1 a) := hr
        simp only [LinearMap.add_apply, mul_apply_eq_comp]
        calc L.1.r₂ 1 (L.1.ρ₂ 1 a)
            = L.1.r₂ 1 (L.1.μ₂ 1 a) - (L.1.r₂ 1 (L.1.μ₂ 1 a) - L.1.r₂ 1 (L.1.ρ₂ 1 a)) := by abel
          _ = L.1.r₂ 1 (L.1.μ₂ 1 a) - (-L.1.l₂ 1 (L.1.μ₂ 1 a)) := by rw [hr']
          _ = L.1.l₂ 1 (L.1.μ₂ 1 a) + L.1.r₂ 1 (L.1.μ₂ 1 a) := by abel
      lmb_alpha_sub_beta := by
        apply LinearMap.ext; intro a
        have hr := congrArg Prod.fst (L.2.2.2.1 (0, 1) (a, 0) (0, 1))
        simpa [commBracket_apply, hp, hm, mul_apply_eq_comp] using hr
      alpha_comm_gamma := by
        apply LinearMap.ext; intro a
        have hr := congrArg Prod.fst (L.2.2.2.1 (0, 1) (0, 1) (a, 0))
        simp only [commBracket_apply, hp, hm, Prod.mk_sub_mk, sub_self, map_zero,
          LinearMap.zero_apply, add_zero, zero_add] at hr
        exact sub_eq_zero.mp hr.symm
      alpha_upsilon := by
        have hr := congrArg Prod.fst (L.2.2.2.1 (0, 1) (0, 1) (0, 1))
        simp only [commBracket_apply, hp, hm, Prod.mk_sub_mk, sub_self, map_zero,
          LinearMap.zero_apply, add_zero, zero_add, Prod.fst_zero] at hr
        exact sub_eq_zero.mp hr.symm
      beta_lmb_add_gamma := by
        apply LinearMap.ext; intro a
        have hr := congrArg Prod.fst (L.2.2.2.2 (a, 0) (0, 1) (0, 1))
        simpa [hp, hm, mul_apply_eq_comp] using hr
      two_gamma_alpha := by
        apply LinearMap.ext; intro a
        have hr := congrArg Prod.fst (L.2.2.2.2 (0, 1) (0, 1) (a, 0))
        simpa [hp, hm, mul_apply_eq_comp] using hr.symm
      two_beta_upsilon := by
        have hr := congrArg Prod.fst (L.2.2.2.2 (0, 1) (0, 1) (0, 1))
        simpa [hp, hm] using hr }
  invFun T := ⟨T.toLocalCrossedDatum, T.isLocalCrossedSystem⟩
  left_inv L := by
    apply Subtype.ext
    have h1 : ∀ (φ : k →ₗ[k] Module.End k (Fin n → k)) (x : k), x • φ 1 = φ x := fun φ x ↦ by
      rw [← φ.map_smul, smul_eq_mul, mul_one]
    have h2 : ∀ (ψ : k →ₗ[k] k →ₗ[k] (Fin n → k)) (x y : k), (x * y) • ψ 1 1 = ψ x y :=
      fun ψ x y ↦ by
        rw [mul_smul, ← (ψ 1).map_smul, smul_eq_mul, mul_one, ← LinearMap.smul_apply,
          ← ψ.map_smul, smul_eq_mul, mul_one]
    apply LocalCrossedDatum.ext
    · apply LinearMap.ext; intro x; exact h1 L.1.l₂ x
    · apply LinearMap.ext; intro x; exact h1 L.1.r₂ x
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact h2 L.1.f x y
    · apply LinearMap.ext; intro x; exact h1 L.1.ρ₂ x
    · apply LinearMap.ext; intro x; exact h1 L.1.μ₂ x
    · apply LinearMap.ext; intro x; apply LinearMap.ext; intro y; exact h2 L.1.g x y
  right_inv T := by
    apply AbelianSixTuple.ext <;> simp [AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
      mulSmulVecMap]

/-- Cohomologous relation `≈` on `AbelianSixTuple k n` (Example 3.7, `zls.tex`, lines 1013–1016). -/
def IsCohomAbelianSixTuple (T₁ T₂ : AbelianSixTuple k n) : Prop :=
  T₁.α = T₂.α ∧ T₁.β = T₂.β ∧ T₁.γ = T₂.γ ∧ T₁.lmb = T₂.lmb ∧
  ∃ w : Fin n → k, T₁.θ₀ - T₂.θ₀ = (T₁.α + T₁.β) w ∧ T₁.υ₀ - T₂.υ₀ = (T₁.γ + T₁.lmb) w

theorem isCohomLocalCrossed_iff_cohomAbelianSixTuple (T₁ T₂ : AbelianSixTuple k n) :
    IsCohomLocalCrossed (z2nabZeroEquivAbelianSixTuple.symm T₁)
        (z2nabZeroEquivAbelianSixTuple.symm T₂) ↔
      IsCohomAbelianSixTuple T₁ T₂ := by
  have hsymm : ∀ T : AbelianSixTuple k n,
      (z2nabZeroEquivAbelianSixTuple.symm T).1 = T.toLocalCrossedDatum := fun _ ↦ rfl
  have h0_mul_n : ∀ u v : Fin n → k, (0 : PrePoissonAlgebra k (Fin n → k)).mul u v = 0 :=
    fun _ _ ↦ rfl
  have h0_mul_1 : ∀ x y : k, (0 : PrePoissonAlgebra k k).mul x y = 0 := fun _ _ ↦ rfl
  have h0_pl_n : ∀ u v : Fin n → k, (0 : PrePoissonAlgebra k (Fin n → k)).preLie u v = 0 :=
    fun _ _ ↦ rfl
  have h0_pl_1 : ∀ x y : k, (0 : PrePoissonAlgebra k k).preLie x y = 0 := fun _ _ ↦ rfl
  constructor
  · rintro ⟨ζ, hr₂, hl₂, hf, hμ₂, hρ₂, hg⟩
    have hα : T₁.α = T₂.α := by
      apply LinearMap.ext; intro a; ext i
      have h := congrFun (hρ₂ a 1) i
      simp only [hsymm, h0_pl_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, LinearMap.coe_mk,
        AddHom.coe_mk, one_smul, zero_sub, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h
      exact neg_add_eq_zero.mp h.symm
    have hβ : T₁.β = T₂.β := by
      apply LinearMap.ext; intro a; ext i
      have h := congrFun (hμ₂ a 1) i
      simp only [hsymm, h0_pl_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, LinearMap.coe_mk,
        AddHom.coe_mk, one_smul, zero_sub, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h
      exact neg_add_eq_zero.mp h.symm
    have hγ : T₁.γ = T₂.γ := by
      apply LinearMap.ext; intro a; ext i
      have h := congrFun (hl₂ a 1) i
      simp only [hsymm, h0_mul_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, LinearMap.coe_mk,
        AddHom.coe_mk, one_smul, zero_sub, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h
      exact neg_add_eq_zero.mp h.symm
    have hlmb : T₁.lmb = T₂.lmb := by
      apply LinearMap.ext; intro a; ext i
      have h := congrFun (hr₂ a 1) i
      simp only [hsymm, h0_mul_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, LinearMap.coe_mk,
        AddHom.coe_mk, one_smul, zero_sub, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] at h
      exact neg_add_eq_zero.mp h.symm
    refine ⟨hα, hβ, hγ, hlmb, ζ 1, ?_, ?_⟩
    · have hg1 := hg 1 1
      simp only [hsymm, h0_pl_n, h0_pl_1, AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
        mulSmulVecMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, map_zero, zero_add,
        one_smul, mul_one] at hg1
      rw [hα, hβ, LinearMap.add_apply]
      calc T₁.θ₀ - T₂.θ₀
          = -(T₂.α (ζ 1) + T₂.β (ζ 1) + T₂.θ₀ - T₁.θ₀) + (T₂.α (ζ 1) + T₂.β (ζ 1)) := by abel
        _ = -0 + (T₂.α (ζ 1) + T₂.β (ζ 1)) := by rw [← hg1]
        _ = T₂.α (ζ 1) + T₂.β (ζ 1) := by simp
    · have hf1 := hf 1 1
      simp only [hsymm, h0_mul_n, h0_mul_1, AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
        mulSmulVecMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply, map_zero, zero_add,
        one_smul, mul_one] at hf1
      rw [hγ, hlmb, LinearMap.add_apply]
      calc T₁.υ₀ - T₂.υ₀
          = -(T₂.γ (ζ 1) + T₂.lmb (ζ 1) + T₂.υ₀ - T₁.υ₀) + (T₂.γ (ζ 1) + T₂.lmb (ζ 1)) := by abel
        _ = -0 + (T₂.γ (ζ 1) + T₂.lmb (ζ 1)) := by rw [← hf1]
        _ = T₂.γ (ζ 1) + T₂.lmb (ζ 1) := by simp
  · rintro ⟨hα, hβ, hγ, hlmb, w, hθ, hυ⟩
    refine ⟨LinearMap.id.smulRight w, fun a x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_,
      fun a x ↦ ?_, fun a x ↦ ?_, fun x y ↦ ?_⟩
    · simp [hsymm, h0_mul_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, hlmb]
    · simp [hsymm, h0_mul_n, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, hγ]
    · simp only [hsymm, h0_mul_n, h0_mul_1, AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
        mulSmulVecMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, zero_smul, smul_zero,
        map_smul, zero_add, ← mul_smul]
      have hυ' : T₂.γ w + T₂.lmb w + T₂.υ₀ - T₁.υ₀ = 0 := by
        rw [← hγ, ← hlmb, ← LinearMap.add_apply, ← hυ]; abel
      calc (0 : Fin n → k) = (x * y) • (0 : Fin n → k) := (smul_zero _).symm
        _ = (x * y) • (T₂.γ w + T₂.lmb w + T₂.υ₀ - T₁.υ₀) := by rw [← hυ']
        _ = (y * x) • T₂.γ w + (x * y) • T₂.lmb w + (x * y) • T₂.υ₀ - (x * y) • T₁.υ₀ := by
              rw [mul_comm y x, smul_sub, smul_add, smul_add]
    · simp [hsymm, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, hβ]
    · simp [hsymm, AbelianSixTuple.toLocalCrossedDatum, smulEndMap, hα]
    · simp only [hsymm, h0_pl_n, h0_pl_1, AbelianSixTuple.toLocalCrossedDatum, smulEndMap,
        mulSmulVecMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mk₂_apply,
        LinearMap.smulRight_apply, LinearMap.id_apply, LinearMap.smul_apply, zero_smul, smul_zero,
        map_smul, zero_add, ← mul_smul]
      have hθ' : T₂.α w + T₂.β w + T₂.θ₀ - T₁.θ₀ = 0 := by
        rw [← hα, ← hβ, ← LinearMap.add_apply, ← hθ]; abel
      calc (0 : Fin n → k) = (x * y) • (0 : Fin n → k) := (smul_zero _).symm
        _ = (x * y) • (T₂.α w + T₂.β w + T₂.θ₀ - T₁.θ₀) := by rw [← hθ']
        _ = (y * x) • T₂.α w + (x * y) • T₂.β w + (x * y) • T₂.θ₀ - (x * y) • T₁.θ₀ := by
              rw [mul_comm y x, smul_sub, smul_add, smul_add]

variable (k n) in
/-- Equivalence relation `Setoid` on `AbelianSixTuple k n` induced by `IsCohomAbelianSixTuple`. -/
def abelianSixTupleSetoid : Setoid (AbelianSixTuple k n) where
  r := IsCohomAbelianSixTuple
  iseqv :=
    { refl := fun T ↦ (isCohomLocalCrossed_iff_cohomAbelianSixTuple T T).mp
        ((h2nabSetoid 0 0).iseqv.refl _)
      symm := fun {T₁ T₂} h ↦ (isCohomLocalCrossed_iff_cohomAbelianSixTuple T₂ T₁).mp
        ((h2nabSetoid 0 0).iseqv.symm
          ((isCohomLocalCrossed_iff_cohomAbelianSixTuple T₁ T₂).mpr h))
      trans := fun {T₁ T₂ T₃} h₁ h₂ ↦ (isCohomLocalCrossed_iff_cohomAbelianSixTuple T₁ T₃).mp
        ((h2nabSetoid 0 0).iseqv.trans
          ((isCohomLocalCrossed_iff_cohomAbelianSixTuple T₁ T₂).mpr h₁)
          ((isCohomLocalCrossed_iff_cohomAbelianSixTuple T₂ T₃).mpr h₂)) }

variable (k n) in
/-- Explicit classification `H^2_{nab}(k_0, k_0^n) ≃ C(n) / ≈` (Example 3.7, `zls.tex`,
lines 1018 and 1045, where `GH^2(k_0, k_0^n)` denotes `H^2_{nab}(k_0, k_0^n)` with fixed abelian
quotient structure `k_0`). -/
def h2nabZeroEquivAbelianSixTupleQuot :
    H2nab (0 : PrePoissonAlgebra k k) (0 : PrePoissonAlgebra k (Fin n → k)) ≃
      Quotient (abelianSixTupleSetoid k n) where
  toFun := Quotient.lift
    (fun L ↦ Quotient.mk (abelianSixTupleSetoid k n) (z2nabZeroEquivAbelianSixTuple L))
    fun L₁ L₂ h ↦ Quotient.sound <| by
      apply (isCohomLocalCrossed_iff_cohomAbelianSixTuple _ _).mp
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact h
  invFun := Quotient.lift
    (fun T ↦ Quotient.mk (h2nabSetoid 0 0) (z2nabZeroEquivAbelianSixTuple.symm T))
    fun T₁ T₂ h ↦ Quotient.sound ((isCohomLocalCrossed_iff_cohomAbelianSixTuple T₁ T₂).mpr h)
  left_inv q := Quotient.inductionOn q fun L ↦ by
    change Quotient.mk (h2nabSetoid 0 0)
      (z2nabZeroEquivAbelianSixTuple.symm (z2nabZeroEquivAbelianSixTuple L)) =
        Quotient.mk (h2nabSetoid 0 0) L
    rw [Equiv.symm_apply_apply]
  right_inv q := Quotient.inductionOn q fun T ↦ by
    change Quotient.mk (abelianSixTupleSetoid k n)
      (z2nabZeroEquivAbelianSixTuple (z2nabZeroEquivAbelianSixTuple.symm T)) =
        Quotient.mk (abelianSixTupleSetoid k n) T
    rw [Equiv.apply_symm_apply]

/-- Counterexample to the literal printed operator equations in Example 3.7 (`zls.tex`,
lines 1007–1008 and 1027–1029), where Eq. `\label{za8}` (`lmb ∘ γ + lmb^2 = 0`) was omitted: over
`ℚ` with `n = 3`, there exist linear maps `A = 0, B = 0, C, D` and vectors `θ₀ = 0, υ₀ = 0`
satisfying all printed equations (`AB = BA + B^2`, `DC = CD + D^2`, `C^2 = 0`, `AC = CA = 0`,
`BC = CB + DB = BD - AD = -DA`, `A υ₀ = B υ₀ = C θ₀`, `C υ₀ = 2 D υ₀`) whose induced 6-cochain
fails to be a local crossed system (`ℚ_0^3 ♯ ℚ_0` violates Zinbiel associativity). -/
theorem counterexample_literal_example37 :
    ∃ (A B C D : Module.End ℚ (Fin 3 → ℚ)) (θ₀ υ₀ : Fin 3 → ℚ),
      A * B = B * A + B * B ∧
      D * C = C * D + D * D ∧
      C * C = 0 ∧
      A * C = 0 ∧ C * A = 0 ∧
      B * C = C * B + D * B ∧ B * C = B * D - A * D ∧ B * C = -(D * A) ∧
      A υ₀ = B υ₀ ∧ B υ₀ = C θ₀ ∧ C υ₀ = 2 • D υ₀ ∧
      ¬ IsLocalCrossedSystem (0 : PrePoissonAlgebra ℚ (Fin 3 → ℚ)) (0 : PrePoissonAlgebra ℚ ℚ)
          { l₂ := smulEndMap C, r₂ := smulEndMap D, f := mulSmulVecMap υ₀,
            ρ₂ := smulEndMap A, μ₂ := smulEndMap B, g := mulSmulVecMap θ₀ } := by
  let C : Module.End ℚ (Fin 3 → ℚ) :=
    { toFun := fun v ↦ ![0, v 2, 0]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let D : Module.End ℚ (Fin 3 → ℚ) :=
    { toFun := fun v ↦ ![-v 1, v 2, 0]
      map_add' := fun u w ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  refine ⟨0, 0, C, D, 0, 0, by simp, ?_, ?_, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, fun hloc ↦ ?_⟩
  · ext v i; fin_cases i <;> simp [C, D]
  · ext v i; fin_cases i <;> simp [C]
  · have hza8 := (isPrePoissonExtendingStruct_iff.mp hloc).1.2.2.2.2.2.2.2.1 ![0, 0, 1] 1 1
    have hbad := congrFun hza8 0
    have hval : ((smulEndMap D 1) ((smulEndMap C 1) ![0, 0, 1]) +
        (smulEndMap D 1) ((smulEndMap D 1) ![0, 0, 1])) 0 = (-2 : ℚ) := by
      simp [C, D, smulEndMap]
      ring
    have hzero : ((smulEndMap D 1) ((smulEndMap C 1) ![0, 0, 1]) +
        (smulEndMap D 1) ((smulEndMap D 1) ![0, 0, 1])) 0 = 0 := by
      simpa [smulEndMap, mulSmulVecMap, zinbielMul_apply] using hbad.symm
    exact absurd (hzero.symm.trans hval) (by decide)

end Example37

end Papers.arxiv_2504_15092
