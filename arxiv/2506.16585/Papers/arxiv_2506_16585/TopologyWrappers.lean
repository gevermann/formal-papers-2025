module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585,
https://arxiv.org/abs/2506.16585. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2506_16585.Preliminaries

/-!
# Indiscrete and Discrete Hom Equivalences and Strictness Counterexamples

This module formalizes the universal Hom equivalences and functorial lifts for the indiscrete and
discrete topological group wrappers `WithIndiscrete` and `WithDiscrete` (Section 3, Corollaries 3.3
and 3.7 setup), together with the two counterexamples on `WithDiscrete ℝ` and Euclidean `ℝ`
demonstrating that strictness is essential for Hom-exactness of short sequences of continuous group
homomorphisms.

## Main declarations

* `Papers.arxiv_2506_16585.homWithIndiscreteEquiv`,
  `Papers.arxiv_2506_16585.addHomWithIndiscreteEquiv`: canonical bijections
  `(D →* G) ≃ (D →ₜ* WithIndiscrete G)` and `(D →+ G) ≃ (D →ₜ+ WithIndiscrete G)`.
* `Papers.arxiv_2506_16585.withDiscreteHomEquiv`,
  `Papers.arxiv_2506_16585.withDiscreteAddHomEquiv`: canonical bijections
  `(G →* D) ≃ (WithDiscrete G →ₜ* D)` and `(G →+ D) ≃ (WithDiscrete G →ₜ+ D)`.
* `Papers.arxiv_2506_16585.withIndiscreteMap`,
  `Papers.arxiv_2506_16585.withIndiscreteAddMap`,
  `Papers.arxiv_2506_16585.withDiscreteMap`,
  `Papers.arxiv_2506_16585.withDiscreteAddMap`: functorial lifts of homomorphisms to indiscrete
  and discrete wrappers, automatic strictness (`isStrictMap_withIndiscreteMap`,
  `isStrictMap_withDiscreteMap`), and diagram-exactness equivalences
  (`isDiagramExact_postcomp_withIndiscreteMap_iff`,
  `isDiagramExact_precomp_withDiscreteMap_iff`).
* `Papers.arxiv_2506_16585.counterexample1_strict_essential`,
  `Papers.arxiv_2506_16585.counterexample2_strict_essential`: counterexamples on `WithDiscrete ℝ`
  and `ℝ` showing strictness of `u` and `v` cannot be omitted in Theorems 3.1 and 3.4.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

/-! ### Universal Hom equivalences and functorial lifts -/

section WrapperHoms

variable {A B C D G : Type*}

/-- Every monoid homomorphism `D →* G` from a topological monoid `D` corresponds bijectively to a
continuous monoid homomorphism `D →ₜ* WithIndiscrete G`. -/
@[expose, to_additive addHomWithIndiscreteEquiv /-- Every additive monoid homomorphism `D →+ G`
from a topological additive monoid `D` corresponds bijectively to a continuous additive monoid
homomorphism `D →ₜ+ WithIndiscrete G`. -/]
def homWithIndiscreteEquiv [Monoid D] [TopologicalSpace D] [Monoid G] :
    (D →* G) ≃ (D →ₜ* WithIndiscrete G) where
  toFun φ :=
    { toFun := fun d ↦ WithIndiscrete.of (φ d)
      map_one' := WithIndiscrete.ext φ.map_one
      map_mul' := fun x y ↦ WithIndiscrete.ext (φ.map_mul x y)
      continuous_toFun := continuous_of_indiscreteTopology }
  invFun ψ :=
    { toFun := fun d ↦ (ψ d).val
      map_one' := congrArg WithIndiscrete.val ψ.map_one
      map_mul' := fun x y ↦ congrArg WithIndiscrete.val (ψ.map_mul x y) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[to_additive (attr := simp, grind =) addHomWithIndiscreteEquiv_apply]
lemma homWithIndiscreteEquiv_apply [Monoid D] [TopologicalSpace D] [Monoid G]
    (φ : D →* G) (d : D) :
    homWithIndiscreteEquiv φ d = WithIndiscrete.of (φ d) := rfl

@[to_additive (attr := simp, grind =) addHomWithIndiscreteEquiv_symm_apply]
lemma homWithIndiscreteEquiv_symm_apply [Monoid D] [TopologicalSpace D] [Monoid G]
    (ψ : D →ₜ* WithIndiscrete G) (d : D) :
    homWithIndiscreteEquiv.symm ψ d = (ψ d).val := rfl

@[to_additive (attr := simp) addHomWithIndiscreteEquiv_zero]
lemma homWithIndiscreteEquiv_one [Monoid D] [TopologicalSpace D] [Monoid G] :
    homWithIndiscreteEquiv (1 : D →* G) = (1 : D →ₜ* WithIndiscrete G) := by
  ext d
  rfl

/-- Every monoid homomorphism `G →* D` into a topological monoid `D` corresponds bijectively to a
continuous monoid homomorphism `WithDiscrete G →ₜ* D`. -/
@[expose, to_additive withDiscreteAddHomEquiv /-- Every additive monoid homomorphism `G →+ D`
into a topological additive monoid `D` corresponds bijectively to a continuous additive monoid
homomorphism `WithDiscrete G →ₜ+ D`. -/]
def withDiscreteHomEquiv {G D : Type*} [Monoid G] [Monoid D] [TopologicalSpace D] :
    (G →* D) ≃ (WithDiscrete G →ₜ* D) where
  toFun φ :=
    { toFun := fun x ↦ φ x.val
      map_one' := φ.map_one
      map_mul' := fun x y ↦ φ.map_mul x.val y.val
      continuous_toFun := continuous_of_discreteTopology }
  invFun ψ :=
    { toFun := fun x ↦ ψ (WithDiscrete.of x)
      map_one' := ψ.map_one
      map_mul' := fun x y ↦ ψ.map_mul (WithDiscrete.of x) (WithDiscrete.of y) }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[to_additive (attr := simp, grind =) withDiscreteAddHomEquiv_apply]
lemma withDiscreteHomEquiv_apply {G D : Type*} [Monoid G] [Monoid D] [TopologicalSpace D]
    (φ : G →* D) (x : WithDiscrete G) :
    withDiscreteHomEquiv φ x = φ x.val := rfl

@[to_additive (attr := simp, grind =) withDiscreteAddHomEquiv_symm_apply]
lemma withDiscreteHomEquiv_symm_apply {G D : Type*} [Monoid G] [Monoid D] [TopologicalSpace D]
    (ψ : WithDiscrete G →ₜ* D) (x : G) :
    withDiscreteHomEquiv.symm ψ x = ψ (WithDiscrete.of x) := rfl

@[to_additive (attr := simp) withDiscreteAddHomEquiv_zero]
lemma withDiscreteHomEquiv_one {G D : Type*} [Monoid G] [Monoid D] [TopologicalSpace D] :
    withDiscreteHomEquiv (1 : G →* D) = (1 : WithDiscrete G →ₜ* D) := by
  ext x
  rfl

/-- Lift a monoid homomorphism `u : A →* B` to a continuous homomorphism
`WithIndiscrete A →ₜ* WithIndiscrete B`. -/
@[expose, to_additive withIndiscreteAddMap /-- Lift an additive monoid homomorphism `u : A →+ B`
to a continuous additive homomorphism `WithIndiscrete A →ₜ+ WithIndiscrete B`. -/]
def withIndiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    WithIndiscrete A →ₜ* WithIndiscrete B where
  toFun x := WithIndiscrete.of (u x.val)
  map_one' := WithIndiscrete.ext u.map_one
  map_mul' x y := WithIndiscrete.ext (u.map_mul x.val y.val)
  continuous_toFun := continuous_of_indiscreteTopology

@[to_additive (attr := simp, grind =) withIndiscreteAddMap_apply]
lemma withIndiscreteMap_apply [Monoid A] [Monoid B] (u : A →* B) (x : WithIndiscrete A) :
    withIndiscreteMap u x = WithIndiscrete.of (u x.val) := rfl

@[to_additive (attr := simp) withIndiscreteAddMap_id]
lemma withIndiscreteMap_id [Monoid A] :
    withIndiscreteMap (MonoidHom.id A) = ContinuousMonoidHom.id (WithIndiscrete A) := by
  ext x
  rfl

@[to_additive (attr := simp) withIndiscreteAddMap_comp]
lemma withIndiscreteMap_comp [Monoid A] [Monoid B] [Monoid C] (v : B →* C) (u : A →* B) :
    withIndiscreteMap (v.comp u) = (withIndiscreteMap v).comp (withIndiscreteMap u) := by
  ext x
  rfl

@[to_additive postcomp_withIndiscreteAddMap_addHomWithIndiscreteEquiv]
lemma postcomp_withIndiscreteMap_homWithIndiscreteEquiv
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] (u : A →* B) (φ : D →* A) :
    ContinuousMulHom.postcomp D (withIndiscreteMap u) (homWithIndiscreteEquiv φ) =
      homWithIndiscreteEquiv (AbstractMulHom.postcomp D u φ) := by
  ext d
  rfl

@[to_additive (attr := simp) comp_withIndiscreteAddMap_addHomWithIndiscreteEquiv]
lemma comp_withIndiscreteMap_homWithIndiscreteEquiv
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] (u : A →* B) (φ : D →* A) :
    (withIndiscreteMap u).comp (homWithIndiscreteEquiv φ) =
      homWithIndiscreteEquiv (u.comp φ) := by
  ext d
  rfl

@[to_additive (attr := simp) injective_withIndiscreteAddMap]
lemma injective_withIndiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    Function.Injective (withIndiscreteMap u) ↔ Function.Injective u := by
  refine ⟨fun h x y hxy ↦ ?_,
    fun h x y hxy ↦ WithIndiscrete.ext (h (congrArg WithIndiscrete.val hxy))⟩
  exact congrArg WithIndiscrete.val (h (WithIndiscrete.ext hxy))

@[to_additive (attr := simp) surjective_withIndiscreteAddMap]
lemma surjective_withIndiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    Function.Surjective (withIndiscreteMap u) ↔ Function.Surjective u := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (WithIndiscrete.of y)
    exact ⟨x.val, congrArg WithIndiscrete.val hx⟩
  · obtain ⟨x, hx⟩ := h y.val
    exact ⟨WithIndiscrete.of x, WithIndiscrete.ext hx⟩

@[to_additive (attr := simp) exact_withIndiscreteAddMap]
lemma mulExact_withIndiscreteMap [Monoid A] [Monoid B] [Monoid C] (u : A →* B) (v : B →* C) :
    Function.MulExact (withIndiscreteMap u) (withIndiscreteMap v) ↔ Function.MulExact u v := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · rw [show v y = 1 ↔ withIndiscreteMap v (WithIndiscrete.of y) = 1 from
        WithIndiscrete.ext_iff.symm, h (WithIndiscrete.of y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, congrArg WithIndiscrete.val hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨WithIndiscrete.of x, rfl⟩
  · rw [show withIndiscreteMap v y = 1 ↔ v y.val = 1 from WithIndiscrete.ext_iff, h y.val]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨WithIndiscrete.of x, WithIndiscrete.ext hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, congrArg WithIndiscrete.val hx⟩

/-- Every lifted homomorphism `withIndiscreteMap u : WithIndiscrete A →ₜ* WithIndiscrete B` is a
strict map. -/
@[to_additive (attr := simp) isStrictMap_withIndiscreteAddMap
  /-- Every lifted additive homomorphism
  `withIndiscreteAddMap u : WithIndiscrete A →ₜ+ WithIndiscrete B` is a strict map. -/]
theorem isStrictMap_withIndiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    IsStrictMap (withIndiscreteMap u) := by
  rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization, isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun V ↦ ⟨fun hV ↦ ?_,
    fun hV ↦ hV.preimage (withIndiscreteMap u).continuous.rangeFactorization⟩,
    Set.rangeFactorization_surjective⟩
  rcases (IndiscreteTopology.isOpen_iff _).mp hV with h_empty | h_univ
  · have hV_empty : V = ∅ := by
      rw [← Set.rangeFactorization_surjective.image_preimage V, h_empty, Set.image_empty]
    exact hV_empty ▸ isOpen_empty
  · have hV_univ : V = Set.univ := by
      rw [← Set.rangeFactorization_surjective.image_preimage V, h_univ,
        Set.image_univ, Set.rangeFactorization_surjective.range_eq]
    exact hV_univ ▸ isOpen_univ

/-- Lift a monoid homomorphism `u : A →* B` to a continuous homomorphism
`WithDiscrete A →ₜ* WithDiscrete B`. -/
@[expose, to_additive withDiscreteAddMap /-- Lift an additive monoid homomorphism `u : A →+ B` to
a continuous additive homomorphism `WithDiscrete A →ₜ+ WithDiscrete B`. -/]
def withDiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    WithDiscrete A →ₜ* WithDiscrete B where
  toFun x := WithDiscrete.of (u x.val)
  map_one' := WithDiscrete.ext u.map_one
  map_mul' x y := WithDiscrete.ext (u.map_mul x.val y.val)
  continuous_toFun := continuous_of_discreteTopology

@[to_additive (attr := simp, grind =) withDiscreteAddMap_apply]
lemma withDiscreteMap_apply [Monoid A] [Monoid B] (u : A →* B) (x : WithDiscrete A) :
    withDiscreteMap u x = WithDiscrete.of (u x.val) := rfl

@[to_additive (attr := simp) withDiscreteAddMap_id]
lemma withDiscreteMap_id [Monoid A] :
    withDiscreteMap (MonoidHom.id A) = ContinuousMonoidHom.id (WithDiscrete A) := by
  ext x
  rfl

@[to_additive (attr := simp) withDiscreteAddMap_comp]
lemma withDiscreteMap_comp [Monoid A] [Monoid B] [Monoid C] (v : B →* C) (u : A →* B) :
    withDiscreteMap (v.comp u) = (withDiscreteMap v).comp (withDiscreteMap u) := by
  ext x
  rfl

@[to_additive precomp_withDiscreteAddMap_withDiscreteAddHomEquiv]
lemma precomp_withDiscreteMap_withDiscreteHomEquiv
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] (u : A →* B) (ψ : B →* D) :
    ContinuousMulHom.precomp D (withDiscreteMap u) (withDiscreteHomEquiv ψ) =
      withDiscreteHomEquiv (AbstractMulHom.precomp D u ψ) := by
  ext x
  rfl

@[to_additive (attr := simp) comp_withDiscreteAddMap_withDiscreteAddHomEquiv]
lemma comp_withDiscreteMap_withDiscreteHomEquiv
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] (u : A →* B) (ψ : B →* D) :
    (withDiscreteHomEquiv ψ).comp (withDiscreteMap u) =
      withDiscreteHomEquiv (ψ.comp u) := by
  ext x
  rfl

@[to_additive (attr := simp) injective_withDiscreteAddMap]
lemma injective_withDiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    Function.Injective (withDiscreteMap u) ↔ Function.Injective u := by
  refine ⟨fun h x y hxy ↦ ?_,
    fun h x y hxy ↦ WithDiscrete.ext (h (congrArg WithDiscrete.val hxy))⟩
  exact congrArg WithDiscrete.val (h (WithDiscrete.ext hxy))

@[to_additive (attr := simp) surjective_withDiscreteAddMap]
lemma surjective_withDiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    Function.Surjective (withDiscreteMap u) ↔ Function.Surjective u := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h (WithDiscrete.of y)
    exact ⟨x.val, congrArg WithDiscrete.val hx⟩
  · obtain ⟨x, hx⟩ := h y.val
    exact ⟨WithDiscrete.of x, WithDiscrete.ext hx⟩

@[to_additive (attr := simp) exact_withDiscreteAddMap]
lemma mulExact_withDiscreteMap [Monoid A] [Monoid B] [Monoid C] (u : A →* B) (v : B →* C) :
    Function.MulExact (withDiscreteMap u) (withDiscreteMap v) ↔ Function.MulExact u v := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · rw [show v y = 1 ↔ withDiscreteMap v (WithDiscrete.of y) = 1 from
        WithDiscrete.ext_iff.symm, h (WithDiscrete.of y)]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, congrArg WithDiscrete.val hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨WithDiscrete.of x, rfl⟩
  · rw [show withDiscreteMap v y = 1 ↔ v y.val = 1 from WithDiscrete.ext_iff, h y.val]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨WithDiscrete.of x, WithDiscrete.ext hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.val, congrArg WithDiscrete.val hx⟩

@[to_additive (attr := simp) normal_range_withDiscreteAddMap]
lemma normal_range_withDiscreteMap [Group A] [Group B] (u : A →* B) :
    ((withDiscreteMap u : WithDiscrete A →* WithDiscrete B)).range.Normal ↔ u.range.Normal := by
  constructor
  · intro hN
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hn
    obtain ⟨z, hz⟩ := hN.conj_mem (withDiscreteMap u (WithDiscrete.of x))
      ⟨WithDiscrete.of x, rfl⟩ (WithDiscrete.of g)
    exact ⟨z.val, congrArg WithDiscrete.val hz⟩
  · intro hN
    refine ⟨fun n hn g ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hn
    obtain ⟨z, hz⟩ := hN.conj_mem (u x.val) ⟨x.val, rfl⟩ g.val
    exact ⟨WithDiscrete.of z, WithDiscrete.ext hz⟩

/-- Every lifted homomorphism `withDiscreteMap u : WithDiscrete A →ₜ* WithDiscrete B` is a strict
map. -/
@[to_additive (attr := simp) isStrictMap_withDiscreteAddMap
  /-- Every lifted additive homomorphism
  `withDiscreteAddMap u : WithDiscrete A →ₜ+ WithDiscrete B` is a strict map. -/]
theorem isStrictMap_withDiscreteMap [Monoid A] [Monoid B] (u : A →* B) :
    IsStrictMap (withDiscreteMap u) := by
  rw [Topology.isStrictMap_iff_isQuotientMap_rangeFactorization, isQuotientMap_iff]
  exact ⟨.of_isOpen_preimage_iff_isOpen fun V ↦ ⟨fun _ ↦ isOpen_discrete V,
    fun hV ↦ hV.preimage (withDiscreteMap u).continuous.rangeFactorization⟩,
    Set.rangeFactorization_surjective⟩

/-- Exactness of the covariant continuous-Hom diagram into indiscrete wrappers `WithIndiscrete`
is equivalent to exactness of the abstract monoid-Hom diagram. -/
@[to_additive isDiagramExact_postcomp_withIndiscreteAddMap_iff
  /-- Exactness of the covariant continuous-Hom diagram into indiscrete wrappers `WithIndiscrete`
  is equivalent to exactness of the abstract additive-Hom diagram. -/]
theorem isDiagramExact_postcomp_withIndiscreteMap_iff
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] [Monoid C]
    (u : A →* B) (v : B →* C) :
    IsDiagramExact
      (ContinuousMulHom.postcomp D (withIndiscreteMap u))
      (ContinuousMulHom.postcomp D (withIndiscreteMap v)) (fun _ ↦ 1) ↔
      IsDiagramExact (AbstractMulHom.postcomp D u) (AbstractMulHom.postcomp D v) (fun _ ↦ 1) :=
  IsDiagramExact.iff_of_equiv homWithIndiscreteEquiv homWithIndiscreteEquiv
    homWithIndiscreteEquiv (postcomp_withIndiscreteMap_homWithIndiscreteEquiv u)
    (postcomp_withIndiscreteMap_homWithIndiscreteEquiv v)
    (fun _ ↦ homWithIndiscreteEquiv_one.symm)

/-- Exactness of the contravariant continuous-Hom diagram from discrete wrappers `WithDiscrete`
is equivalent to exactness of the abstract monoid-Hom diagram. -/
@[to_additive isDiagramExact_precomp_withDiscreteAddMap_iff
  /-- Exactness of the contravariant continuous-Hom diagram from discrete wrappers `WithDiscrete`
  is equivalent to exactness of the abstract additive-Hom diagram. -/]
theorem isDiagramExact_precomp_withDiscreteMap_iff
    [Monoid D] [TopologicalSpace D] [Monoid A] [Monoid B] [Monoid C]
    (u : A →* B) (v : B →* C) :
    IsDiagramExact
      (ContinuousMulHom.precomp D (withDiscreteMap v))
      (ContinuousMulHom.precomp D (withDiscreteMap u)) (fun _ ↦ 1) ↔
      IsDiagramExact (AbstractMulHom.precomp D v) (AbstractMulHom.precomp D u) (fun _ ↦ 1) :=
  IsDiagramExact.iff_of_equiv withDiscreteHomEquiv withDiscreteHomEquiv
    withDiscreteHomEquiv (precomp_withDiscreteMap_withDiscreteHomEquiv v)
    (precomp_withDiscreteMap_withDiscreteHomEquiv u)
    (fun _ ↦ withDiscreteHomEquiv_one.symm)

end WrapperHoms

/-! ### Counterexamples showing strictness is essential -/

section Counterexamples

private lemma not_continuous_withDiscrete_of_real :
    ¬ Continuous (WithDiscrete.of : ℝ → WithDiscrete ℝ) := by
  intro hc
  have hopen : IsOpen ((WithDiscrete.of : ℝ → WithDiscrete ℝ) ⁻¹' {WithDiscrete.of 0}) :=
    (isOpen_discrete _).preimage hc
  have hpre : (WithDiscrete.of : ℝ → WithDiscrete ℝ) ⁻¹' {WithDiscrete.of 0} = ({0} : Set ℝ) := by
    ext x
    simp [WithDiscrete.ext_iff]
  rw [hpre, Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hzero : ε / 2 = 0 := Set.mem_singleton_iff.mp (hball hmem)
  linarith

private lemma not_isStrictMap_valAddHom_real :
    ¬ IsStrictMap (WithDiscrete.valAddHom ℝ) := by
  intro hstrict
  have hbij : Function.Bijective (WithDiscrete.valAddHom ℝ) :=
    ⟨WithDiscrete.val_injective, fun y ↦ ⟨WithDiscrete.of y, rfl⟩⟩
  have hhomeo : IsHomeomorph (WithDiscrete.valAddHom ℝ) :=
    Topology.isHomeomorph_iff_isStrictMap_bijective.mpr ⟨hstrict, hbij⟩
  let e := hhomeo.homeomorph
  have hsymm : (e.symm : ℝ → WithDiscrete ℝ) = WithDiscrete.of := by
    ext y
    exact e.apply_symm_apply y
  exact not_continuous_withDiscrete_of_real (hsymm ▸ e.symm.continuous)

/-- On `A = WithDiscrete ℝ` and `B = ℝ` with `u : WithDiscrete ℝ →ₜ+ ℝ` given by `u x = x.val`
and `v = 0 : ℝ →ₜ+ ℝ`, the map `u` is not strict, the sequence `0 → A →[u] B →[v] B` is exact, yet
neither the group homomorphism sequence `(B →ₜ+ A) →[u*] (B →ₜ+ B) →[v*] (B →ₜ+ B)` nor the set
diagram `(B →ₜ+ A) →[u*] (B →ₜ+ B) ⇉[v*, 0] (B →ₜ+ B)` is exact. -/
theorem counterexample1_strict_essential :
    let u : WithDiscrete ℝ →ₜ+ ℝ := WithDiscrete.valAddHom ℝ
    let v : ℝ →ₜ+ ℝ := 0
    ¬ IsStrictMap u ∧
      (Function.Injective u ∧ Function.Exact u v) ∧
      ¬ Function.Exact (ContinuousAddHom.postcompAddHom ℝ u)
        (ContinuousAddHom.postcompAddHom ℝ v) ∧
      ¬ IsDiagramExact (ContinuousAddHom.postcomp ℝ u)
        (ContinuousAddHom.postcomp ℝ v) (fun _ ↦ 0) := by
  dsimp only
  have hnot_exact :
      ¬ Function.Exact (ContinuousAddHom.postcompAddHom ℝ (WithDiscrete.valAddHom ℝ))
        (ContinuousAddHom.postcompAddHom ℝ (0 : ℝ →ₜ+ ℝ)) := by
    intro hex
    obtain ⟨φ, hφ⟩ := (hex (ContinuousAddMonoidHom.id ℝ)).mp (by ext x; rfl)
    have hφ_eq : (φ : ℝ → WithDiscrete ℝ) = WithDiscrete.of := by
      ext x
      exact DFunLike.congr_fun hφ x
    exact not_continuous_withDiscrete_of_real (hφ_eq ▸ φ.continuous)
  refine ⟨not_isStrictMap_valAddHom_real, ⟨WithDiscrete.val_injective, ?_⟩, hnot_exact, ?_⟩
  · intro y
    simp only [ContinuousAddMonoidHom.zero_toFun, true_iff, Set.mem_range]
    exact ⟨WithDiscrete.of y, rfl⟩
  · rw [ContinuousAddHom.isDiagramExact_postcomp_iff_exact]
    exact fun h ↦ hnot_exact h.2

/-- On `A = WithDiscrete ℝ` and `B = ℝ` with `u = 0 : WithDiscrete ℝ →ₜ+ WithDiscrete ℝ` and
`v : WithDiscrete ℝ →ₜ+ ℝ` given by `v x = x.val`, the map `v` is not strict, the sequence
`A →[u] A →[v] B → 0` is exact, yet neither the group homomorphism sequence
`(B →ₜ+ A) →[v_*] (A →ₜ+ A) →[u_*] (A →ₜ+ A)` nor the set diagram
`(B →ₜ+ A) →[v_*] (A →ₜ+ A) ⇉[u_*, 0] (A →ₜ+ A)` is exact. -/
theorem counterexample2_strict_essential :
    let u : WithDiscrete ℝ →ₜ+ WithDiscrete ℝ := 0
    let v : WithDiscrete ℝ →ₜ+ ℝ := WithDiscrete.valAddHom ℝ
    ¬ IsStrictMap v ∧
      (Function.Exact u v ∧ Function.Surjective v) ∧
      ¬ Function.Exact (ContinuousAddHom.precompAddHom (WithDiscrete ℝ) v)
        (ContinuousAddHom.precompAddHom (WithDiscrete ℝ) u) ∧
      ¬ IsDiagramExact (ContinuousAddHom.precomp (WithDiscrete ℝ) v)
        (ContinuousAddHom.precomp (WithDiscrete ℝ) u) (fun _ ↦ 0) := by
  dsimp only
  have hnot_exact :
      ¬ Function.Exact
        (ContinuousAddHom.precompAddHom (WithDiscrete ℝ) (WithDiscrete.valAddHom ℝ))
        (ContinuousAddHom.precompAddHom (WithDiscrete ℝ)
          (0 : WithDiscrete ℝ →ₜ+ WithDiscrete ℝ)) := by
    intro hex
    obtain ⟨ψ, hψ⟩ := (hex (ContinuousAddMonoidHom.id (WithDiscrete ℝ))).mp (by ext x; simp)
    have hψ_eq : (ψ : ℝ → WithDiscrete ℝ) = WithDiscrete.of := by
      ext x
      exact congrArg WithDiscrete.val (DFunLike.congr_fun hψ (WithDiscrete.of x))
    exact not_continuous_withDiscrete_of_real (hψ_eq ▸ ψ.continuous)
  refine ⟨not_isStrictMap_valAddHom_real, ⟨?_, fun y ↦ ⟨WithDiscrete.of y, rfl⟩⟩, hnot_exact, ?_⟩
  · intro x
    simp [WithDiscrete.ext_iff, WithDiscrete.valAddHom_apply]
  · rw [ContinuousAddHom.isDiagramExact_precomp_iff_exact]
    exact fun h ↦ hnot_exact h.2

end Counterexamples

end Papers.arxiv_2506_16585
