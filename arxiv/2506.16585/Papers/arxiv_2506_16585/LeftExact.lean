module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585v1,
https://arxiv.org/abs/2506.16585v1. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Topology.Algebra.Group.OpenMapping
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2506_16585.TopologyWrappers

/-!
# Left-Exactness for Diagrams of Topological and Abstract Group Homomorphisms

This module formalizes the left-exactness theorems and corollaries for covariant `Hom` functors
in topological and abstract groups, together with non-degenerate Polish and non-abelian witnesses.

## Main declarations

* `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_of_isStrictMap`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_of_isStrictMap`:
  arbitrary-universe forward direction showing that an injective strict continuous homomorphism with
  exact pair `(u, v)` induces an exact postcomposition diagram on `D →ₜ* -` (respectively
  `D →ₜ+ -`).
* `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff'`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_iff'`: full
  characterization of strictness and exactness of `1 → A →[u] B →[v] C` via exactness of
  covariant continuous-Hom diagrams.
* `Papers.arxiv_2506_16585.ContinuousMulHom.isMulExact_postcompHom_iff`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isExact_postcompAddHom_iff`: specialization to
  commutative topological groups identifying exactness of Hom diagrams with exactness of induced
  Hom group homomorphisms.
* `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_of_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_of_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_iff_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff_isClosed_range'`,
  `Papers.arxiv_2506_16585.ContinuousAddHom.isDiagramExact_postcomp_iff_isClosed_range'`:
  Banach open-mapping closed-range criteria for covariant Hom-exactness from separable completely
  metrizable groups into completely metrizable groups.
* `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_of_mulExact`,
  `Papers.arxiv_2506_16585.AbstractAddHom.isDiagramExact_postcomp_of_exact`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.AbstractAddHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_iff'`,
  `Papers.arxiv_2506_16585.AbstractAddHom.isDiagramExact_postcomp_iff'`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isMulExact_postcompHom_iff`,
  `Papers.arxiv_2506_16585.AbstractAddHom.isExact_postcompAddHom_iff`: left exactness of
  abstract group `Hom_a` deduced via indiscrete topological group wrappers.
* `Papers.arxiv_2506_16585.real_inr_fst_leftExact_witness`,
  `Papers.arxiv_2506_16585.alternatingGroup_perm_sign_leftExact_witness`: joint non-degenerate
  witnesses on `0 → ℝ →[inr] ℝ × ℝ →[fst] ℝ` and
  `1 → alternatingGroup (Fin 3) →[subtype] Equiv.Perm (Fin 3) →[sign] ℤˣ`.

## Source correspondence

Formalizes the Section 3 left-exactness results of `arXiv:2506.16585v1` (submitted 2025-06-19,
updated 2025-06-23, `Article-Dinamerico.tex`):
* Section 3, Theorem 3.1 (lines 307–395):
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_of_isStrictMap`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff'`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isMulExact_postcompHom_iff`.
* Section 3, Corollary 3.2 (lines 397–424):
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_of_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff_isClosed_range`,
  `Papers.arxiv_2506_16585.ContinuousMulHom.isDiagramExact_postcomp_iff_isClosed_range'`.
* Section 3, Corollary 3.3 (lines 429–488):
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_of_mulExact`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_iff`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isDiagramExact_postcomp_iff'`,
  `Papers.arxiv_2506_16585.AbstractMulHom.isMulExact_postcompHom_iff`.
* Intended-domain witnesses:
  `Papers.arxiv_2506_16585.real_inr_fst_leftExact_witness`,
  `Papers.arxiv_2506_16585.alternatingGroup_perm_sign_leftExact_witness`.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

universe u v w

namespace ContinuousMulHom

section Forward

variable {A : Type*} {B : Type*} {C : Type*}
  [Monoid A] [TopologicalSpace A]
  [Monoid B] [TopologicalSpace B]
  [Monoid C] [TopologicalSpace C]

/-- For topological spaces `A`, `B`, `C` equipped with monoid structures, if `u : A →ₜ* B` is
strict and injective and `Function.MulExact u v`, then for every topological space `D` equipped
with a monoid structure, the covariant diagram `(D →ₜ* A) →[u*] (D →ₜ* B) ⇉[v*, 1] (D →ₜ* C)`
is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_of_isStrictMap
  /-- For topological spaces `A`, `B`, `C` equipped with additive monoid structures, if
  `u : A →ₜ+ B` is strict and injective and `Function.Exact u v`, then for every topological space
  `D` equipped with an additive monoid structure, the covariant diagram
  `(D →ₜ+ A) →[u*] (D →ₜ+ B) ⇉[v*, 0] (D →ₜ+ C)` is exact. -/]
theorem isDiagramExact_postcomp_of_isStrictMap
    (u : A →ₜ* B) (v : B →ₜ* C)
    (hu_strict : IsStrictMap u) (hu_inj : Function.Injective u)
    (huv : Function.MulExact u v)
    (D : Type*) [Monoid D] [TopologicalSpace D] :
    IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  have hemb : IsEmbedding u :=
    isEmbedding_iff_isStrictMap_injective.mpr ⟨hu_strict, hu_inj⟩
  rw [isDiagramExact_iff_mem_range]
  refine ⟨fun φ₁ φ₂ hφ ↦ ContinuousMonoidHom.ext fun d ↦ hu_inj (DFunLike.congr_fun hφ d), ?_⟩
  intro ψ
  constructor
  · rintro ⟨φ, rfl⟩
    ext d
    simp only [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMonoidHom.coe_one, Pi.one_apply]
    exact (huv (u (φ d))).mpr ⟨φ d, rfl⟩
  · intro hψ
    have hmem : ∀ d : D, ∃ a : A, u a = ψ d := fun d ↦
      (huv (ψ d)).mp (by simpa only [postcomp_apply, ContinuousMonoidHom.coe_comp,
        Function.comp_apply, ContinuousMonoidHom.coe_one, Pi.one_apply] using
        DFunLike.congr_fun hψ d)
    choose f hf using hmem
    have hf_cont : Continuous f := by
      rw [hemb.continuous_iff]
      have huf : (u ∘ f) = ψ := funext hf
      rw [huf]
      exact ψ.continuous
    refine ⟨{ toFun := f
              map_one' := hu_inj (by rw [hf, map_one, map_one])
              map_mul' := fun x y ↦ hu_inj (by rw [hf, map_mul, map_mul, hf, hf])
              continuous_toFun := hf_cont }, ?_⟩
    ext d
    simp only [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply]
    exact hf d

end Forward

section Equiv

@[to_additive ContinuousAddHom.isTopologicalGroup_ulift]
private lemma isTopologicalGroup_ulift {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : IsTopologicalGroup (ULift G) :=
  ⟨⟩

@[to_additive ContinuousAddHom.uliftDownHom]
private def uliftDownHom {G : Type*} [Monoid G] [TopologicalSpace G] : ULift G →ₜ* G where
  toFun := ULift.down
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_uliftDown

@[to_additive ContinuousAddHom.uliftUpHom]
private def uliftUpHom {G : Type*} [Monoid G] [TopologicalSpace G] : G →ₜ* ULift G where
  toFun := ULift.up
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_uliftUp

@[to_additive ContinuousAddHom.uliftPrecompEquiv]
private def uliftPrecompEquiv (G : Type*) {D : Type*} [Monoid G] [TopologicalSpace G]
    [Monoid D] [TopologicalSpace D] :
    (D →ₜ* G) ≃ (ULift D →ₜ* G) where
  toFun φ := φ.comp uliftDownHom
  invFun ψ := ψ.comp uliftUpHom
  left_inv _ := by ext d; rfl
  right_inv _ := by ext ⟨d⟩; rfl

@[to_additive ContinuousAddHom.isDiagramExact_postcomp_ulift_iff]
private lemma isDiagramExact_postcomp_ulift_iff
    {A B C D : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C]
    [Monoid D] [TopologicalSpace D]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    IsDiagramExact (postcomp (ULift D) u) (postcomp (ULift D) v) (fun _ ↦ 1) ↔
      IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) :=
  IsDiagramExact.iff_of_equiv
    (uliftPrecompEquiv A) (uliftPrecompEquiv B) (uliftPrecompEquiv C)
    (fun φ ↦ by ext ⟨d⟩; simp [postcomp_apply, uliftPrecompEquiv, uliftDownHom])
    (fun ψ ↦ by ext ⟨d⟩; simp [postcomp_apply, uliftPrecompEquiv, uliftDownHom])
    (fun _ ↦ by ext ⟨d⟩; rfl)

@[to_additive ContinuousAddHom.exactness_of_forall_postcomp]
private theorem exactness_of_forall_postcomp
    {A : Type*} {B : Type*} {C : Type*}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (hkerU : IsDiagramExact (postcomp u.toMonoidHom.ker u)
      (postcomp u.toMonoidHom.ker v) (fun _ ↦ 1))
    (hA : IsDiagramExact (postcomp A u) (postcomp A v) (fun _ ↦ 1))
    (hkerV : IsDiagramExact (postcomp v.toMonoidHom.ker u)
      (postcomp v.toMonoidHom.ker v) (fun _ ↦ 1))
    (hrngU : IsDiagramExact (postcomp u.toMonoidHom.range u)
      (postcomp u.toMonoidHom.range v) (fun _ ↦ 1)) :
    IsStrictMap u ∧ Function.Injective u ∧ Function.MulExact u v := by
  have hu_inj : Function.Injective u := by
    let φ : u.toMonoidHom.ker →ₜ* A :=
      ⟨u.toMonoidHom.ker.subtype, continuous_subtype_val⟩
    have hφ1 : postcomp u.toMonoidHom.ker u φ = postcomp u.toMonoidHom.ker u 1 := by
      ext x
      rw [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply, postcomp_apply,
        ContinuousMonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.coe_one,
        Pi.one_apply, map_one]
      exact u.toMonoidHom.mem_ker.mp x.2
    have hφ : φ = 1 := hkerU.injective hφ1
    refine (injective_iff_map_eq_one u.toMonoidHom).mpr fun x hx ↦ ?_
    exact DFunLike.congr_fun hφ ⟨x, u.toMonoidHom.mem_ker.mp hx⟩
  have hvu : ∀ x : A, v (u x) = 1 := by
    have h1 : postcomp A v (postcomp A u (ContinuousMonoidHom.id A)) = 1 :=
      hA.apply_eq (ContinuousMonoidHom.id A)
    intro x
    simpa only [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
      ContinuousMonoidHom.coe_id, _root_.id_eq, ContinuousMonoidHom.coe_one, Pi.one_apply] using
      DFunLike.congr_fun h1 x
  have huv : Function.MulExact u v := by
    let ψ : v.toMonoidHom.ker →ₜ* B :=
      ⟨v.toMonoidHom.ker.subtype, continuous_subtype_val⟩
    have hψ1 : postcomp v.toMonoidHom.ker v ψ = 1 := by
      ext y
      rw [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
        ContinuousMonoidHom.coe_one, Pi.one_apply]
      exact v.toMonoidHom.mem_ker.mp y.2
    obtain ⟨φ, hφ⟩ := hkerV.mem_range_iff.mpr hψ1
    intro y
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ hvu x⟩
    refine ⟨φ ⟨y, v.toMonoidHom.mem_ker.mpr hy⟩, ?_⟩
    have hpt := DFunLike.congr_fun hφ ⟨y, v.toMonoidHom.mem_ker.mpr hy⟩
    rw [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply] at hpt
    exact hpt
  have hu_strict : IsStrictMap u := by
    let ψ : u.toMonoidHom.range →ₜ* B :=
      ⟨u.toMonoidHom.range.subtype, continuous_subtype_val⟩
    have hψ1 : postcomp u.toMonoidHom.range v ψ = 1 := by
      ext ⟨y, x, hx⟩
      rw [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply,
        ContinuousMonoidHom.coe_one, Pi.one_apply]
      change v y = 1
      rw [← hx]
      exact hvu x
    obtain ⟨φ, hφ⟩ := hrngU.mem_range_iff.mpr hψ1
    have hφ_eq : ∀ x : A, φ (u.toMonoidHom.rangeRestrict x) = x := by
      intro x
      refine hu_inj ?_
      have hpt := DFunLike.congr_fun hφ (u.toMonoidHom.rangeRestrict x)
      rw [postcomp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply] at hpt
      exact hpt
    let e : A ≃ₜ u.toMonoidHom.range :=
      { toFun := u.toMonoidHom.rangeRestrict
        invFun := φ
        left_inv := hφ_eq
        right_inv := fun ⟨y, x, hx⟩ ↦ Subtype.ext <| by
          change u (φ ⟨y, x, hx⟩) = y
          have hxy : u.toMonoidHom.rangeRestrict x = ⟨y, x, hx⟩ := Subtype.ext hx
          rw [← hxy, hφ_eq x]
          exact hx
        continuous_toFun := u.continuous.subtype_mk _
        continuous_invFun := φ.continuous }
    exact (isStrictMap_iff_isOpenMap_rangeRestrict u).mpr e.isOpenMap
  exact ⟨hu_strict, hu_inj, huv⟩

/-- For topological groups `A` and `B` and a topological space `C` equipped with a group structure,
given `u : A →ₜ* B` and `v : B →ₜ* C`, `u` is strict, `u` is injective, and `Function.MulExact u v`
if and only if the covariant diagram `(D →ₜ* A) →[u*] (D →ₜ* B) ⇉[v*, 1] (D →ₜ* C)` is exact for
every topological group `D` in the same universe. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_iff
  /-- For additive topological groups `A` and `B` and a topological space `C` equipped with an
  additive group structure, given `u : A →ₜ+ B` and `v : B →ₜ+ C`, `u` is strict, `u` is
  injective, and `Function.Exact u v` if and only if the covariant diagram
  `(D →ₜ+ A) →[u*] (D →ₜ+ B) ⇉[v*, 0] (D →ₜ+ C)` is exact for every additive topological group `D`
  in the same universe. -/]
theorem isDiagramExact_postcomp_iff
    {A B C : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap u ∧ Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  refine ⟨fun ⟨hs, hi, he⟩ D _ _ _ ↦ isDiagramExact_postcomp_of_isStrictMap u v hs hi he D, ?_⟩
  intro h
  exact exactness_of_forall_postcomp u v
    (h u.toMonoidHom.ker) (h A) (h v.toMonoidHom.ker) (h u.toMonoidHom.range)

/-- Arbitrary-universe variant of `ContinuousMulHom.isDiagramExact_postcomp_iff` quantifying
over topological groups `D : Type (max u v)`. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_iff'
  /-- Arbitrary-universe variant of `ContinuousAddHom.isDiagramExact_postcomp_iff` quantifying
  over additive topological groups `D : Type (max u v)`. -/]
theorem isDiagramExact_postcomp_iff'
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap u ∧ Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type (max u v)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  refine ⟨fun ⟨hs, hi, he⟩ D _ _ _ ↦ isDiagramExact_postcomp_of_isStrictMap u v hs hi he D, ?_⟩
  intro h
  refine exactness_of_forall_postcomp u v ?_ ?_ ?_ ?_
  · exact (isDiagramExact_postcomp_ulift_iff u v).mp
      (@h (ULift.{v, u} u.toMonoidHom.ker) _ _ isTopologicalGroup_ulift)
  · exact (isDiagramExact_postcomp_ulift_iff u v).mp
      (@h (ULift.{v, u} A) _ _ isTopologicalGroup_ulift)
  · exact (isDiagramExact_postcomp_ulift_iff u v).mp
      (@h (ULift.{u, v} v.toMonoidHom.ker) _ _ isTopologicalGroup_ulift)
  · exact (isDiagramExact_postcomp_ulift_iff u v).mp
      (@h (ULift.{u, v} u.toMonoidHom.range) _ _ isTopologicalGroup_ulift)

/-- For commutative topological groups `A`, `B`, `C`, `u` is strict, `u` is injective, and
`Function.MulExact u v` if and only if the induced sequence of group homomorphisms
`1 → (D →ₜ* A) →[u*] (D →ₜ* B) →[v*] (D →ₜ* C)` is exact at `(D →ₜ* A)` and `(D →ₜ* B)` for
every topological group `D` in the same universe. -/
@[to_additive ContinuousAddHom.isExact_postcompAddHom_iff
  /-- For commutative additive topological groups `A`, `B`, `C`, `u` is strict, `u` is injective,
  and `Function.Exact u v` if and only if the induced sequence of additive group homomorphisms
  `0 → (D →ₜ+ A) →[u*] (D →ₜ+ B) →[v*] (D →ₜ+ C)` is exact at `(D →ₜ+ A)` and `(D →ₜ+ B)` for
  every additive topological group `D` in the same universe. -/]
theorem isMulExact_postcompHom_iff
    {A B C : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap u ∧ Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        Function.Injective (postcompHom D u) ∧
          Function.MulExact (postcompHom D u) (postcompHom D v) := by
  simp_rw [← isDiagramExact_postcomp_iff_mulExact]
  exact isDiagramExact_postcomp_iff u v

end Equiv

section ClosedRange

/-- Arbitrary-universe forward direction of the closed-range left-exactness criterion: if `A` is a
separable completely metrizable topological group, `B` is a completely metrizable topological group,
`C` is a topological space equipped with a monoid structure, `u : A →ₜ* B` has closed range and is
injective, and `Function.MulExact u v`, then `(D →ₜ* A) →[u*] (D →ₜ* B) ⇉[v*, 1] (D →ₜ* C)` is
exact for every topological space `D` equipped with a monoid structure. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_of_isClosed_range
  /-- Arbitrary-universe forward direction of the closed-range left-exactness criterion: if `A`
  is a separable completely metrizable additive topological group, `B` is a completely metrizable
  additive topological group, `C` is a topological space equipped with an additive monoid
  structure, `u : A →ₜ+ B` has closed range and is injective, and `Function.Exact u v`, then
  `(D →ₜ+ A) →[u*] (D →ₜ+ B) ⇉[v*, 0] (D →ₜ+ C)` is exact for every topological space `D` equipped
  with an additive monoid structure. -/]
theorem isDiagramExact_postcomp_of_isClosed_range
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Monoid C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (hclosed : IsClosed (u.toMonoidHom.range : Set B))
    (hu_inj : Function.Injective u) (huv : Function.MulExact u v)
    (D : Type*) [Monoid D] [TopologicalSpace D] :
    IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) :=
  isDiagramExact_postcomp_of_isStrictMap u v
    (u.isStrictMap_of_isClosed_range_of_separable hclosed) hu_inj huv D

/-- For a separable completely metrizable topological group `A`, a completely metrizable topological
group `B`, and a topological space `C` equipped with a group structure, `u : A →ₜ* B` has closed
range, `u` is injective, and `Function.MulExact u v` if and only if
`(D →ₜ* A) →[u*] (D →ₜ* B) ⇉[v*, 1] (D →ₜ* C)` is exact for every topological group `D` in the same
universe. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_iff_isClosed_range
  /-- For a separable completely metrizable additive topological group `A`, a completely
  metrizable additive topological group `B`, and a topological space `C` equipped with an additive
  group structure, `u : A →ₜ+ B` has closed range, `u` is injective, and `Function.Exact u v` if
  and only if `(D →ₜ+ A) →[u*] (D →ₜ+ B) ⇉[v*, 0] (D →ₜ+ C)` is exact for every additive
  topological group `D` in the same universe. -/]
theorem isDiagramExact_postcomp_iff_isClosed_range
    {A B C : Type u}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsClosed (u.toMonoidHom.range : Set B) ∧ Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  rw [← isDiagramExact_postcomp_iff u v]
  exact ⟨fun ⟨hc, hi, he⟩ ↦ ⟨(u.isStrictMap_iff_isClosed_range hi).mpr hc, hi, he⟩,
    fun ⟨hs, hi, he⟩ ↦ ⟨(u.isStrictMap_iff_isClosed_range hi).mp hs, hi, he⟩⟩

/-- Arbitrary-universe variant of `ContinuousMulHom.isDiagramExact_postcomp_iff_isClosed_range`
quantifying over topological groups `D : Type (max u v)`. -/
@[to_additive ContinuousAddHom.isDiagramExact_postcomp_iff_isClosed_range'
  /-- Arbitrary-universe variant of
  `ContinuousAddHom.isDiagramExact_postcomp_iff_isClosed_range` quantifying over additive
  topological groups `D : Type (max u v)`. -/]
theorem isDiagramExact_postcomp_iff_isClosed_range'
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace.SeparableSpace A] [TopologicalSpace.IsCompletelyMetrizableSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsClosed (u.toMonoidHom.range : Set B) ∧ Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type (max u v)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  rw [← isDiagramExact_postcomp_iff' u v]
  exact ⟨fun ⟨hc, hi, he⟩ ↦ ⟨(u.isStrictMap_iff_isClosed_range hi).mpr hc, hi, he⟩,
    fun ⟨hs, hi, he⟩ ↦ ⟨(u.isStrictMap_iff_isClosed_range hi).mp hs, hi, he⟩⟩

end ClosedRange

end ContinuousMulHom

namespace AbstractMulHom

@[to_additive AbstractAddHom.withIndiscretePrecompEquiv]
private def withIndiscretePrecompEquiv (G : Type*) {D : Type*} [MulOneClass G] [Monoid D] :
    (D →* G) ≃ (WithIndiscrete D →* G) where
  toFun φ := φ.comp (WithIndiscrete.mulEquiv D).toMonoidHom
  invFun ψ := ψ.comp (WithIndiscrete.mulEquiv D).symm.toMonoidHom
  left_inv _ := by
    ext d
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      WithIndiscrete.mulEquiv_symm_apply, WithIndiscrete.mulEquiv_apply]
  right_inv _ := by
    ext x
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      WithIndiscrete.mulEquiv_apply, WithIndiscrete.mulEquiv_symm_apply]

/-- Arbitrary-universe forward direction of left-exactness for abstract monoid homomorphisms:
if `u : A →* B` is injective and `Function.MulExact u v`, then for every monoid `D`, the
covariant postcomposition diagram `(D →* A) →[u*] (D →* B) ⇉[v*, 1] (D →* C)` is exact. -/
@[to_additive AbstractAddHom.isDiagramExact_postcomp_of_exact
  /-- Arbitrary-universe forward direction of left-exactness for abstract additive monoid
  homomorphisms: if `u : A →+ B` is injective and `Function.Exact u v`, then for every additive
  monoid `D`, the covariant postcomposition diagram `(D →+ A) →[u*] (D →+ B) ⇉[v*, 0] (D →+ C)`
  is exact. -/]
theorem isDiagramExact_postcomp_of_mulExact
    {A : Type*} {B : Type*} {C : Type*}
    [Monoid A] [Monoid B] [Monoid C]
    (u : A →* B) (v : B →* C)
    (hu_inj : Function.Injective u) (huv : Function.MulExact u v)
    (D : Type*) [Monoid D] :
    IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  have htop : IsDiagramExact
      (ContinuousMulHom.postcomp (WithIndiscrete D) (withIndiscreteMap u))
      (ContinuousMulHom.postcomp (WithIndiscrete D) (withIndiscreteMap v)) (fun _ ↦ 1) :=
    ContinuousMulHom.isDiagramExact_postcomp_of_isStrictMap
      (withIndiscreteMap u) (withIndiscreteMap v)
      (isStrictMap_withIndiscreteMap u)
      ((injective_withIndiscreteMap u).mpr hu_inj)
      ((mulExact_withIndiscreteMap u v).mpr huv)
      (WithIndiscrete D)
  have hwi : IsDiagramExact
      (postcomp (WithIndiscrete D) u)
      (postcomp (WithIndiscrete D) v) (fun _ ↦ 1) :=
    (isDiagramExact_postcomp_withIndiscreteMap_iff u v).mp htop
  refine (IsDiagramExact.iff_of_equiv
    (withIndiscretePrecompEquiv A) (withIndiscretePrecompEquiv B) (withIndiscretePrecompEquiv C)
    (fun φ ↦ by
      ext x
      simp only [postcomp_apply, MonoidHom.coe_comp, Function.comp_apply,
        withIndiscretePrecompEquiv, Equiv.coe_fn_mk])
    (fun ψ ↦ by
      ext x
      simp only [postcomp_apply, MonoidHom.coe_comp, Function.comp_apply,
        withIndiscretePrecompEquiv, Equiv.coe_fn_mk])
    (fun _ ↦ by
      ext x
      rfl)).mp hwi

/-- For abstract groups `A`, `B`, `C` in the same universe and homomorphisms `u : A →* B` and
`v : B →* C`, `u` is injective and `Function.MulExact u v` if and only if the covariant diagram
`(D →* A) →[u*] (D →* B) ⇉[v*, 1] (D →* C)` is exact for every group `D` in that universe. -/
@[to_additive AbstractAddHom.isDiagramExact_postcomp_iff
  /-- For abstract additive groups `A`, `B`, `C` in the same universe and homomorphisms
  `u : A →+ B` and `v : B →+ C`, `u` is injective and `Function.Exact u v` if and only if the
  covariant diagram `(D →+ A) →[u*] (D →+ B) ⇉[v*, 0] (D →+ C)` is exact for every additive group
  `D` in that universe. -/]
theorem isDiagramExact_postcomp_iff
    {A B C : Type u} [Group A] [Group B] [Group C]
    (u : A →* B) (v : B →* C) :
    (Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type u) [Group D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  refine ⟨fun ⟨hi, he⟩ D _ ↦ isDiagramExact_postcomp_of_mulExact u v hi he D, ?_⟩
  intro h
  have htop : ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
      IsDiagramExact
        (ContinuousMulHom.postcomp D (withIndiscreteMap u))
        (ContinuousMulHom.postcomp D (withIndiscreteMap v)) (fun _ ↦ 1) :=
    fun D _ _ _ ↦ (isDiagramExact_postcomp_withIndiscreteMap_iff u v).mpr (h D)
  have hres := (ContinuousMulHom.isDiagramExact_postcomp_iff
    (withIndiscreteMap u) (withIndiscreteMap v)).mpr htop
  exact ⟨(injective_withIndiscreteMap u).mp hres.2.1,
    (mulExact_withIndiscreteMap u v).mp hres.2.2⟩

/-- Arbitrary-universe variant of `AbstractMulHom.isDiagramExact_postcomp_iff` quantifying over
groups `D : Type (max u v)`. -/
@[to_additive AbstractAddHom.isDiagramExact_postcomp_iff'
  /-- Arbitrary-universe variant of `AbstractAddHom.isDiagramExact_postcomp_iff` quantifying over
  additive groups `D : Type (max u v)`. -/]
theorem isDiagramExact_postcomp_iff'
    {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C]
    (u : A →* B) (v : B →* C) :
    (Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type (max u v)) [Group D],
        IsDiagramExact (postcomp D u) (postcomp D v) (fun _ ↦ 1) := by
  refine ⟨fun ⟨hi, he⟩ D _ ↦ isDiagramExact_postcomp_of_mulExact u v hi he D, ?_⟩
  intro h
  have htop : ∀ (D : Type (max u v)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
      IsDiagramExact
        (ContinuousMulHom.postcomp D (withIndiscreteMap u))
        (ContinuousMulHom.postcomp D (withIndiscreteMap v)) (fun _ ↦ 1) :=
    fun D _ _ _ ↦ (isDiagramExact_postcomp_withIndiscreteMap_iff u v).mpr (h D)
  have hres := (ContinuousMulHom.isDiagramExact_postcomp_iff'
    (withIndiscreteMap u) (withIndiscreteMap v)).mpr htop
  exact ⟨(injective_withIndiscreteMap u).mp hres.2.1,
    (mulExact_withIndiscreteMap u v).mp hres.2.2⟩

/-- Commutative specialization of abstract group left-exactness: for commutative groups `A`, `B`,
`C` in the same universe, `u` is injective and `Function.MulExact u v` if and only if the induced
sequence of group homomorphisms `1 → (D →* A) →[u*] (D →* B) →[v*] (D →* C)` is exact at
`(D →* A)` and `(D →* B)` for every group `D` in that universe. -/
@[to_additive AbstractAddHom.isExact_postcompAddHom_iff
  /-- Commutative specialization of abstract additive group left-exactness: for commutative
  additive groups `A`, `B`, `C` in the same universe, `u` is injective and `Function.Exact u v` if
  and only if the induced sequence of additive group homomorphisms
  `0 → (D →+ A) →[u*] (D →+ B) →[v*] (D →+ C)` is exact at `(D →+ A)` and `(D →+ B)` for every
  additive group `D` in that universe. -/]
theorem isMulExact_postcompHom_iff
    {A B C : Type u} [CommGroup A] [CommGroup B] [CommGroup C]
    (u : A →* B) (v : B →* C) :
    (Function.Injective u ∧ Function.MulExact u v) ↔
      ∀ (D : Type u) [Group D],
        Function.Injective (postcompHom D u) ∧
          Function.MulExact (postcompHom D u) (postcompHom D v) := by
  simp_rw [← isDiagramExact_postcomp_iff_mulExact]
  exact isDiagramExact_postcomp_iff u v

end AbstractMulHom

/-! ### Non-degenerate intended-domain witnesses -/

/-- Joint non-degenerate Polish witness on `0 → ℝ →[inr] ℝ × ℝ →[fst] ℝ`, verifying closed range,
strictness, injectivity, exactness, and covariant Hom-exactness across arbitrary additive
topological groups `D`. -/
theorem real_inr_fst_leftExact_witness :
    let u : ℝ →ₜ+ ℝ × ℝ := ContinuousAddMonoidHom.inr ℝ ℝ
    let v : ℝ × ℝ →ₜ+ ℝ := ContinuousAddMonoidHom.fst ℝ ℝ
    IsStrictMap u ∧
      IsClosed (u.toAddMonoidHom.range : Set (ℝ × ℝ)) ∧
      Function.Injective u ∧
      Function.Exact u v ∧
      ∀ (D : Type*) [AddGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D],
        IsDiagramExact (ContinuousAddHom.postcomp D u)
            (ContinuousAddHom.postcomp D v) (fun _ ↦ 0) ∧
          Function.Injective (ContinuousAddHom.postcompAddHom D u) ∧
          Function.Exact (ContinuousAddHom.postcompAddHom D u)
            (ContinuousAddHom.postcompAddHom D v) := by
  dsimp only
  let u : ℝ →ₜ+ ℝ × ℝ := ContinuousAddMonoidHom.inr ℝ ℝ
  let v : ℝ × ℝ →ₜ+ ℝ := ContinuousAddMonoidHom.fst ℝ ℝ
  have hinr : ∀ y : ℝ, u y = (0, y) := fun _ ↦ rfl
  have hfst : ∀ p : ℝ × ℝ, v p = p.1 := fun _ ↦ rfl
  have hrange : (u.toAddMonoidHom.range : Set (ℝ × ℝ)) = Prod.fst ⁻¹' {(0 : ℝ)} := by
    ext ⟨x, y⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_range,
      ContinuousAddMonoidHom.coe_toAddMonoidHom, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨z, hz⟩ ↦ (Prod.mk.inj hz).1.symm, fun hx ↦ ⟨y, Prod.ext hx.symm rfl⟩⟩
  have hclosed : IsClosed (u.toAddMonoidHom.range : Set (ℝ × ℝ)) := by
    rw [hrange]
    exact isClosed_singleton.preimage continuous_fst
  have hu_inj : Function.Injective u := fun _ _ hy ↦ (Prod.mk.inj hy).2
  have huv : Function.Exact u v := by
    rintro ⟨x, y⟩
    simp only [hfst, Set.mem_range, hinr]
    exact ⟨fun hx ↦ ⟨y, Prod.ext hx.symm rfl⟩, fun ⟨_, hz⟩ ↦ (Prod.mk.inj hz).1.symm⟩
  have hu_strict : IsStrictMap u := u.isStrictMap_of_isClosed_range_of_separable hclosed
  refine ⟨hu_strict, hclosed, hu_inj, huv, fun D _ _ _ ↦ ?_⟩
  have hdiag : IsDiagramExact (ContinuousAddHom.postcomp D u)
      (ContinuousAddHom.postcomp D v) (fun _ ↦ 0) :=
    ContinuousAddHom.isDiagramExact_postcomp_of_isClosed_range u v hclosed hu_inj huv D
  exact ⟨hdiag, (ContinuousAddHom.isDiagramExact_postcomp_iff_exact D u v).mp hdiag⟩

/-- Joint non-abelian witness on `1 → alternatingGroup (Fin 3) →[subtype] Equiv.Perm (Fin 3)
→[sign] ℤˣ` and its discrete topological group lift, verifying non-commutativity, abstract
group Hom-exactness, strictness, closed range, and continuous Hom-exactness across arbitrary
groups and topological groups `D`. -/
theorem alternatingGroup_perm_sign_leftExact_witness :
    let u₀ : alternatingGroup (Fin 3) →* Equiv.Perm (Fin 3) := (alternatingGroup (Fin 3)).subtype
    let v₀ : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
    let u : WithDiscrete (alternatingGroup (Fin 3)) →ₜ* WithDiscrete (Equiv.Perm (Fin 3)) :=
      withDiscreteMap u₀
    let v : WithDiscrete (Equiv.Perm (Fin 3)) →ₜ* WithDiscrete ℤˣ := withDiscreteMap v₀
    (∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
      Function.Injective u₀ ∧
      Function.MulExact u₀ v₀ ∧
      (∀ (D : Type*) [Group D],
        IsDiagramExact (AbstractMulHom.postcomp D u₀)
          (AbstractMulHom.postcomp D v₀) (fun _ ↦ 1)) ∧
      IsStrictMap u ∧
      IsClosed (u.toMonoidHom.range : Set (WithDiscrete (Equiv.Perm (Fin 3)))) ∧
      Function.Injective u ∧
      Function.MulExact u v ∧
      ∀ (D : Type*) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (ContinuousMulHom.postcomp D u)
          (ContinuousMulHom.postcomp D v) (fun _ ↦ 1) := by
  dsimp only
  let u₀ : alternatingGroup (Fin 3) →* Equiv.Perm (Fin 3) := (alternatingGroup (Fin 3)).subtype
  let v₀ : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
  let u : WithDiscrete (alternatingGroup (Fin 3)) →ₜ* WithDiscrete (Equiv.Perm (Fin 3)) :=
    withDiscreteMap u₀
  let v : WithDiscrete (Equiv.Perm (Fin 3)) →ₜ* WithDiscrete ℤˣ := withDiscreteMap v₀
  have hnonab : ∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hu₀_inj : Function.Injective u₀ := Subtype.coe_injective
  have hu₀v₀ : Function.MulExact u₀ v₀ := by
    intro σ
    rw [← Equiv.Perm.mem_alternatingGroup]
    simp only [Set.mem_range, u₀, Subgroup.coe_subtype, Subtype.exists, exists_prop,
      exists_eq_right]
  have hu_strict : IsStrictMap u := isStrictMap_withDiscreteMap u₀
  have hclosed : IsClosed (u.toMonoidHom.range : Set (WithDiscrete (Equiv.Perm (Fin 3)))) :=
    isClosed_discrete _
  have hu_inj : Function.Injective u := (injective_withDiscreteMap u₀).mpr hu₀_inj
  have huv : Function.MulExact u v := (mulExact_withDiscreteMap u₀ v₀).mpr hu₀v₀
  let instFin : Finite (WithDiscrete (alternatingGroup (Fin 3))) :=
    (WithDiscrete.mulEquiv (alternatingGroup (Fin 3))).toEquiv.finite_iff.mpr inferInstance
  refine ⟨hnonab, hu₀_inj, hu₀v₀,
    fun D _ ↦ AbstractMulHom.isDiagramExact_postcomp_of_mulExact u₀ v₀ hu₀_inj hu₀v₀ D,
    hu_strict, hclosed, hu_inj, huv, fun D _ _ _ ↦ ?_⟩
  exact ContinuousMulHom.isDiagramExact_postcomp_of_isClosed_range u v hclosed hu_inj huv D

end Papers.arxiv_2506_16585
