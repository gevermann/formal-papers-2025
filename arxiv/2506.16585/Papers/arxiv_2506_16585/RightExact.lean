module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dinamérico P. Pombo Jr., "On exact diagrams and strict morphisms", arXiv:2506.16585,
https://arxiv.org/abs/2506.16585. Original paper copyright (c) 2025 Dinamérico P. Pombo Jr.,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Topology.Algebra.Group.OpenMapping
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2506_16585.TopologyWrappers

/-!
# Right-Exactness of Hom-Functors and Strict Morphisms

This module formalizes the right-exactness characterization for continuous group homomorphisms and
its Polish-group and abstract-group specializations.

## Main declarations

All declarations below reside in `Papers.arxiv_2506_16585`:

* `ContinuousMulHom.isDiagramExact_precomp_of_isStrictMap`,
  `ContinuousMulHom.isDiagramExact_precomp_iff`,
  `ContinuousMulHom.isDiagramExact_precomp_iff'`,
  `ContinuousMulHom.isMulExact_precompHom_iff` (and additive counterparts in
  `ContinuousAddHom`): right-exactness characterization for topological groups and commutative
  specialization (Theorem 3.4).
* `ContinuousMulHom.isDiagramExact_precomp_of_separable_completelyMetrizable`,
  `ContinuousMulHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable`,
  `ContinuousMulHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable'` (and additive
  counterparts in `ContinuousAddHom`): Polish-group specialization via Banach's open mapping
  theorem (Corollary 3.6).
* `AbstractMulHom.isDiagramExact_precomp_of_mulExact`,
  `AbstractMulHom.isDiagramExact_precomp_iff`,
  `AbstractMulHom.isDiagramExact_precomp_iff'`,
  `AbstractMulHom.isMulExact_precompHom_iff` (and additive counterparts in `AbstractAddHom`):
  abstract group specialization via `WithDiscrete` (Corollary 3.7).
* `Papers.arxiv_2506_16585.rightExact_realProd_witness` and
  `Papers.arxiv_2506_16585.rightExact_alternatingPerm_witness`: non-degenerate intended-domain
  witnesses on `ℝ →[inl] ℝ × ℝ →[snd] ℝ` and
  `alternatingGroup (Fin 3) → Perm (Fin 3) →[sign] ℤˣ`.

## Source correspondence

Formalizes Section 3 right-exactness results of `arXiv:2506.16585` (2025-06-19,
`Article-Dinamerico.tex`) inside `Papers.arxiv_2506_16585`:
* `\label{Theorem3.4}`, lines 508–599: `ContinuousMulHom.isDiagramExact_precomp_of_isStrictMap`,
  `ContinuousMulHom.isDiagramExact_precomp_iff`, `ContinuousMulHom.isDiagramExact_precomp_iff'`,
  `ContinuousMulHom.isMulExact_precompHom_iff` (and additive counterparts).
* `\label{Corollary3.6}`, lines 630–657:
  `ContinuousMulHom.isDiagramExact_precomp_of_separable_completelyMetrizable`,
  `ContinuousMulHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable`,
  `ContinuousMulHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable'` (and additive
  counterparts).
* `\label{Corollary3.7}`, lines 659–722: `AbstractMulHom.isDiagramExact_precomp_of_mulExact`,
  `AbstractMulHom.isDiagramExact_precomp_iff`, `AbstractMulHom.isDiagramExact_precomp_iff'`,
  `AbstractMulHom.isMulExact_precompHom_iff` (and additive counterparts).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_16585

open Topology

/-! ### Private universe-lifting and equivalence-transport helpers -/

section Helpers

@[to_additive]
private lemma isTopologicalGroup_ulift (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : IsTopologicalGroup (ULift G) where

@[to_additive]
private def continuousMulEquivULift (D : Type*) [Mul D] [TopologicalSpace D] :
    ULift D ≃ₜ* D where
  __ := MulEquiv.ulift
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

namespace ContinuousMulHom

@[to_additive ContinuousAddHom.congrRight]
private def congrRight {A D₁ D₂ : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid D₁] [TopologicalSpace D₁] [Monoid D₂] [TopologicalSpace D₂]
    (e : D₁ ≃ₜ* D₂) : (A →ₜ* D₁) ≃ (A →ₜ* D₂) where
  toFun φ := ContinuousMonoidHom.comp e φ
  invFun ψ := ContinuousMonoidHom.comp e.symm ψ
  left_inv φ := by ext a; simp
  right_inv ψ := by ext a; simp

@[to_additive ContinuousAddHom.isDiagramExact_precomp_of_ulift]
private lemma isDiagramExact_precomp_of_ulift
    {A B C D : Type*} [Monoid A] [TopologicalSpace A]
    [Monoid B] [TopologicalSpace B] [Monoid C] [TopologicalSpace C]
    [Monoid D] [TopologicalSpace D]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (h : IsDiagramExact (precomp (ULift D) v)
      (precomp (ULift D) u) (fun _ ↦ 1)) :
    IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) := by
  let e : ULift D ≃ₜ* D := continuousMulEquivULift D
  refine (IsDiagramExact.iff_of_equiv
    (congrRight e) (congrRight e) (congrRight e) ?_ ?_ ?_).mpr h
  · intro φ; ext b; rfl
  · intro ψ; ext a; rfl
  · intro ψ; ext a; rfl

end ContinuousMulHom

namespace AbstractMulHom

@[to_additive AbstractAddHom.congrRight]
private def congrRight {A D₁ D₂ : Type*} [MulOneClass A] [MulOneClass D₁] [MulOneClass D₂]
    (e : D₁ ≃* D₂) : (A →* D₁) ≃ (A →* D₂) where
  toFun φ := e.toMonoidHom.comp φ
  invFun ψ := e.symm.toMonoidHom.comp ψ
  left_inv φ := by ext a; simp
  right_inv ψ := by ext a; simp

@[to_additive AbstractAddHom.isDiagramExact_precomp_of_addEquiv]
private lemma isDiagramExact_precomp_of_mulEquiv
    {A B C D₁ D₂ : Type*} [MulOneClass A] [MulOneClass B] [MulOneClass C]
    [MulOneClass D₁] [MulOneClass D₂] (e : D₁ ≃* D₂) (u : A →* B) (v : B →* C)
    (h : IsDiagramExact (precomp D₁ v) (precomp D₁ u) (fun _ ↦ 1)) :
    IsDiagramExact (precomp D₂ v) (precomp D₂ u) (fun _ ↦ 1) := by
  refine (IsDiagramExact.iff_of_equiv
    (congrRight e) (congrRight e) (congrRight e) ?_ ?_ ?_).mpr h
  · intro φ; ext b; rfl
  · intro ψ; ext a; rfl
  · intro ψ; ext a; exact (map_one e).symm

end AbstractMulHom

end Helpers

/-! ### Right-exactness theorem and Polish-group specialization -/

namespace ContinuousMulHom

universe u v w t

section Theorem34

/-- Forward direction of the right-exactness characterization for topological groups: if
`v : B →ₜ* C` is a strict surjection and `A →[u] B →[v] C` is exact, then `u.toMonoidHom.range`
and `v.toMonoidHom.range` are normal subgroups and for every topological group `D` the contravariant
diagram `(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_of_isStrictMap
  /-- Forward direction of the right-exactness characterization for topological additive groups:
  if `v : B →ₜ+ C` is a strict surjection and `A →[u] B →[v] C` is exact, then
  `u.toAddMonoidHom.range` and `v.toAddMonoidHom.range` are normal additive subgroups and for every
  topological additive group `D` the contravariant diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` is exact. -/]
theorem isDiagramExact_precomp_of_isStrictMap
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (hv_strict : IsStrictMap v) (huv : Function.MulExact u v) (hv_surj : Function.Surjective v) :
    u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
      ∀ (D : Type t) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) := by
  have hu_norm : u.toMonoidHom.range.Normal := by
    rw [← huv.monoidHom_ker_eq]
    infer_instance
  have hv_norm : v.toMonoidHom.range.Normal := by
    rw [MonoidHom.range_eq_top.mpr hv_surj]
    exact Subgroup.normal_top
  refine ⟨hu_norm, hv_norm, fun D _ _ _ ↦ ?_⟩
  rw [isDiagramExact_iff_mem_range]
  refine ⟨fun ψ₁ ψ₂ hψ ↦ ?_, fun w ↦ ⟨?_, fun hw ↦ ?_⟩⟩
  · ext c
    obtain ⟨b, rfl⟩ := hv_surj c
    exact DFunLike.congr_fun hψ b
  · rintro ⟨ψ, rfl⟩
    ext a
    simp [huv.apply_apply_eq_one a]
  · have hker : v.toMonoidHom.ker ≤ w.toMonoidHom.ker := by
      intro b hb
      rw [MonoidHom.mem_ker] at hb ⊢
      obtain ⟨a, rfl⟩ := (huv b).mp hb
      exact DFunLike.congr_fun hw a
    let e : B ⧸ v.toMonoidHom.ker ≃* C :=
      QuotientGroup.quotientKerEquivOfSurjective v.toMonoidHom hv_surj
    let w' : C →* D :=
      (QuotientGroup.lift v.toMonoidHom.ker w.toMonoidHom hker).comp e.symm.toMonoidHom
    have hw'_comp : ∀ b : B, w' (v b) = w b := fun b ↦ by
      have he : e (QuotientGroup.mk b) = v b := QuotientGroup.kerLift_mk v.toMonoidHom b
      have hsymm : e.symm (v b) = QuotientGroup.mk b := by rw [← he, e.symm_apply_apply]
      change QuotientGroup.lift v.toMonoidHom.ker w.toMonoidHom hker (e.symm (v b)) = w b
      rw [hsymm]
      rfl
    have hv_quot : IsQuotientMap v :=
      Topology.isQuotientMap_iff_isStrictMap_surjective.mpr ⟨hv_strict, hv_surj⟩
    have hw'_cont : Continuous w' :=
      hv_quot.continuous_iff.mpr (by simpa [Function.comp_def, hw'_comp] using w.continuous)
    refine ⟨⟨w', hw'_cont⟩, ?_⟩
    ext b
    exact hw'_comp b

@[to_additive ContinuousAddHom.isStrictMap_exact_surjective_of_isDiagramExact_precomp]
private lemma isStrictMap_mulExact_surjective_of_isDiagramExact_precomp
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B]
    [Group C] [TopologicalSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (hu_norm : u.toMonoidHom.range.Normal)
    (hv_norm : v.toMonoidHom.range.Normal)
    (hCquot :
      have : v.toMonoidHom.range.Normal := hv_norm
      IsDiagramExact (precomp (C ⧸ v.toMonoidHom.range) v)
        (precomp (C ⧸ v.toMonoidHom.range) u) (fun _ ↦ 1))
    (hC : IsDiagramExact (precomp C v) (precomp C u) (fun _ ↦ 1))
    (hBquot :
      have : u.toMonoidHom.range.Normal := hu_norm
      IsDiagramExact (precomp (B ⧸ u.toMonoidHom.range) v)
        (precomp (B ⧸ u.toMonoidHom.range) u) (fun _ ↦ 1)) :
    IsStrictMap v ∧ Function.MulExact u v ∧ Function.Surjective v := by
  have hv_surj : Function.Surjective v := by
    have : v.toMonoidHom.range.Normal := hv_norm
    let π : C →ₜ* C ⧸ v.toMonoidHom.range :=
      ⟨QuotientGroup.mk' v.toMonoidHom.range, QuotientGroup.continuous_mk⟩
    have hπ : precomp (C ⧸ v.toMonoidHom.range) v π = precomp (C ⧸ v.toMonoidHom.range) v 1 := by
      ext b
      change (v b : C ⧸ v.toMonoidHom.range) = 1
      exact (QuotientGroup.eq_one_iff (v b)).mpr ⟨b, rfl⟩
    have hπ_one : π = 1 := hCquot.injective hπ
    intro c
    have hc : (c : C ⧸ v.toMonoidHom.range) = 1 := DFunLike.congr_fun hπ_one c
    exact (QuotientGroup.eq_one_iff c).mp hc
  have huv_comp : ∀ a : A, v (u a) = 1 := fun a ↦ by
    have h := hC.apply_eq (ContinuousMonoidHom.id C)
    exact DFunLike.congr_fun h a
  have : u.toMonoidHom.range.Normal := hu_norm
  let ξ : B →ₜ* B ⧸ u.toMonoidHom.range :=
    ⟨QuotientGroup.mk' u.toMonoidHom.range, QuotientGroup.continuous_mk⟩
  have hξ_ker : precomp (B ⧸ u.toMonoidHom.range) u ξ = 1 := by
    ext a
    change (u a : B ⧸ u.toMonoidHom.range) = 1
    exact (QuotientGroup.eq_one_iff (u a)).mpr ⟨a, rfl⟩
  obtain ⟨ψ, hψ⟩ := hBquot.mem_range_iff.mpr hξ_ker
  have hψv : ∀ b : B, ψ (v b) = ξ b := fun b ↦ DFunLike.congr_fun hψ b
  have huv : Function.MulExact u v := by
    intro b
    refine ⟨fun hb ↦ ?_, ?_⟩
    · have hξb : ξ b = 1 := by rw [← hψv b, hb, map_one]
      exact (QuotientGroup.eq_one_iff b).mp hξb
    · rintro ⟨a, rfl⟩
      exact huv_comp a
  have hv_strict : IsStrictMap v := by
    let e₁ : B ⧸ v.toMonoidHom.ker ≃* C :=
      QuotientGroup.quotientKerEquivOfSurjective v.toMonoidHom hv_surj
    let e₂ : B ⧸ v.toMonoidHom.ker ≃* B ⧸ u.toMonoidHom.range :=
      QuotientGroup.quotientMulEquivOfEq huv.monoidHom_ker_eq
    have he₁_comp : (e₁ : B ⧸ v.toMonoidHom.ker → C) ∘ QuotientGroup.mk = v := by
      ext b
      exact QuotientGroup.kerLift_mk v.toMonoidHom b
    have he₁_cont : Continuous (e₁ : B ⧸ v.toMonoidHom.ker → C) :=
      (QuotientGroup.isQuotientMap_mk v.toMonoidHom.ker).continuous_iff.mpr
        (by rw [he₁_comp]; exact v.continuous)
    have he₂_symm_cont :
        Continuous (e₂.symm : B ⧸ u.toMonoidHom.range → B ⧸ v.toMonoidHom.ker) := by
      have h_eq : (fun b : B ↦ e₂.symm (QuotientGroup.mk b)) = QuotientGroup.mk := by
        ext b
        dsimp only [e₂]
        rw [← QuotientGroup.quotientMulEquivOfEq_mk huv.monoidHom_ker_eq b, e₂.symm_apply_apply]
      exact (QuotientGroup.isQuotientMap_mk u.toMonoidHom.range).continuous_iff.mpr
        (by rw [show (e₂.symm : B ⧸ u.toMonoidHom.range → B ⧸ v.toMonoidHom.ker) ∘
              QuotientGroup.mk = QuotientGroup.mk from h_eq]
            exact QuotientGroup.continuous_mk)
    have hinv_eq : (e₁.symm : C → B ⧸ v.toMonoidHom.ker) = e₂.symm ∘ ψ := by
      ext c
      obtain ⟨b, rfl⟩ := hv_surj c
      have he₁_mk : e₁ (QuotientGroup.mk b) = v b := QuotientGroup.kerLift_mk v.toMonoidHom b
      have hleft : e₁.symm (v b) = QuotientGroup.mk b := by rw [← he₁_mk, e₁.symm_apply_apply]
      have hright : e₂.symm (ψ (v b)) = QuotientGroup.mk b := by
        rw [hψv b]
        change e₂.symm (QuotientGroup.mk b) = QuotientGroup.mk b
        rw [← QuotientGroup.quotientMulEquivOfEq_mk huv.monoidHom_ker_eq b, e₂.symm_apply_apply]
      exact hleft.trans hright.symm
    have he₁_symm_cont : Continuous (e₁.symm : C → B ⧸ v.toMonoidHom.ker) := by
      rw [hinv_eq]
      exact he₂_symm_cont.comp ψ.continuous
    let h_homeo : B ⧸ v.toMonoidHom.ker ≃ₜ C :=
      { toEquiv := e₁.toEquiv
        continuous_toFun := he₁_cont
        continuous_invFun := he₁_symm_cont }
    have he₁_strict : IsStrictMap (e₁ : B ⧸ v.toMonoidHom.ker → C) :=
      h_homeo.isHomeomorph.isStrictMap
    rw [← he₁_comp]
    exact (QuotientGroup.isQuotientMap_mk v.toMonoidHom.ker).isStrictMap_iff.mp he₁_strict
  exact ⟨hv_strict, huv, hv_surj⟩

/-- Right-exactness characterization for topological groups in arbitrary universes: `v : B →ₜ* C`
is a strict surjection with `Function.MulExact u v` if and only if `u.toMonoidHom.range` and
`v.toMonoidHom.range` are normal subgroups and for every topological group `D : Type (max v w)` the
contravariant Hom diagram `(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_iff'
  /-- Right-exactness characterization for topological additive groups in arbitrary universes:
  `v : B →ₜ+ C` is a strict surjection with `Function.Exact u v` if and only if
  `u.toAddMonoidHom.range` and `v.toAddMonoidHom.range` are normal additive subgroups and for every
  topological additive group `D : Type (max v w)` the contravariant Hom diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff'
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap v ∧ Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
        ∀ (D : Type (max v w)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) := by
  refine ⟨fun ⟨hv, huv, hsurj⟩ ↦ isDiagramExact_precomp_of_isStrictMap u v hv huv hsurj, ?_⟩
  rintro ⟨hu_norm, hv_norm, hdiag⟩
  have hCquot :
      have : v.toMonoidHom.range.Normal := hv_norm
      IsDiagramExact (precomp (C ⧸ v.toMonoidHom.range) v)
        (precomp (C ⧸ v.toMonoidHom.range) u) (fun _ ↦ 1) := by
    have : v.toMonoidHom.range.Normal := hv_norm
    have : IsTopologicalGroup (ULift.{v} (C ⧸ v.toMonoidHom.range)) :=
      isTopologicalGroup_ulift (C ⧸ v.toMonoidHom.range)
    exact isDiagramExact_precomp_of_ulift u v (hdiag (ULift.{v} (C ⧸ v.toMonoidHom.range)))
  have hC : IsDiagramExact (precomp C v) (precomp C u) (fun _ ↦ 1) := by
    have : IsTopologicalGroup (ULift.{v} C) := isTopologicalGroup_ulift C
    exact isDiagramExact_precomp_of_ulift u v (hdiag (ULift.{v} C))
  have hBquot :
      have : u.toMonoidHom.range.Normal := hu_norm
      IsDiagramExact (precomp (B ⧸ u.toMonoidHom.range) v)
        (precomp (B ⧸ u.toMonoidHom.range) u) (fun _ ↦ 1) := by
    have : u.toMonoidHom.range.Normal := hu_norm
    have : IsTopologicalGroup (ULift.{w} (B ⧸ u.toMonoidHom.range)) :=
      isTopologicalGroup_ulift (B ⧸ u.toMonoidHom.range)
    exact isDiagramExact_precomp_of_ulift u v (hdiag (ULift.{w} (B ⧸ u.toMonoidHom.range)))
  exact isStrictMap_mulExact_surjective_of_isDiagramExact_precomp u v hu_norm hv_norm
    hCquot hC hBquot

/-- Right-exactness characterization for topological groups in a common universe: `v : B →ₜ* C` is
a strict surjection with `Function.MulExact u v` if and only if `u.toMonoidHom.range` and
`v.toMonoidHom.range` are normal subgroups and for every topological group `D : Type u` the
contravariant Hom diagram `(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_iff
  /-- Right-exactness characterization for topological additive groups in a common universe:
  `v : B →ₜ+ C` is a strict surjection with `Function.Exact u v` if and only if
  `u.toAddMonoidHom.range` and `v.toAddMonoidHom.range` are normal additive subgroups and for every
  topological additive group `D : Type u` the contravariant Hom diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff
    {A B C : Type u} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap v ∧ Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
        ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) :=
  isDiagramExact_precomp_iff'.{u, u, u} u v

/-- Commutative specialization of the right-exactness characterization: for `A` a group with a
topology and `B`, `C` commutative topological groups, `v : B →ₜ* C` is a strict surjection with
`Function.MulExact u v` if and only if for every commutative topological group `D : Type u`, the
induced sequence `(C →ₜ* D) →[v_*] (B →ₜ* D) →[u_*] (A →ₜ* D)` of group homomorphisms is exact
with `v_*` injective. -/
@[to_additive ContinuousAddHom.isExact_precompAddHom_iff
  /-- Commutative specialization of the right-exactness characterization for additive groups:
  for `A` an additive group with a topology and `B`, `C` commutative topological additive groups,
  `v : B →ₜ+ C` is a strict surjection with `Function.Exact u v` if and only if for every
  commutative topological additive group `D : Type u`, the induced sequence
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) →[u_*] (A →ₜ+ D)` of additive group homomorphisms is exact with `v_*`
  injective. -/]
theorem isMulExact_precompHom_iff
    {A B C : Type u} [Group A] [TopologicalSpace A]
    [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CommGroup C] [TopologicalSpace C] [IsTopologicalGroup C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (IsStrictMap v ∧ Function.MulExact u v ∧ Function.Surjective v) ↔
      ∀ (D : Type u) [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D],
        Function.Injective (precompHom D v) ∧
          Function.MulExact (precompHom D v) (precompHom D u) := by
  constructor
  · rintro ⟨hv, huv, hsurj⟩ D _ _ _
    have hdiag := (isDiagramExact_precomp_of_isStrictMap u v hv huv hsurj).2.2 D
    exact (isDiagramExact_precomp_iff_mulExact D u v).mp hdiag
  · intro hdiag
    have hu_norm : u.toMonoidHom.range.Normal := inferInstance
    have hv_norm : v.toMonoidHom.range.Normal := inferInstance
    have hCquot : IsDiagramExact (precomp (C ⧸ v.toMonoidHom.range) v)
        (precomp (C ⧸ v.toMonoidHom.range) u) (fun _ ↦ 1) :=
      (isDiagramExact_precomp_iff_mulExact (C ⧸ v.toMonoidHom.range) u v).mpr
        (hdiag (C ⧸ v.toMonoidHom.range))
    have hC : IsDiagramExact (precomp C v) (precomp C u) (fun _ ↦ 1) :=
      (isDiagramExact_precomp_iff_mulExact C u v).mpr (hdiag C)
    have hBquot : IsDiagramExact (precomp (B ⧸ u.toMonoidHom.range) v)
        (precomp (B ⧸ u.toMonoidHom.range) u) (fun _ ↦ 1) :=
      (isDiagramExact_precomp_iff_mulExact (B ⧸ u.toMonoidHom.range) u v).mpr
        (hdiag (B ⧸ u.toMonoidHom.range))
    exact isStrictMap_mulExact_surjective_of_isDiagramExact_precomp u v hu_norm hv_norm
      hCquot hC hBquot

end Theorem34

section Corollary36

/-- Forward direction of the Polish-group right-exactness theorem: if `B` is separable completely
metrizable, `C` is completely metrizable, `A →[u] B →[v] C` is exact, and `v` is surjective, then
`u.toMonoidHom.range` and `v.toMonoidHom.range` are normal subgroups and every contravariant Hom
diagram `(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_of_separable_completelyMetrizable
  /-- Forward direction of the additive Polish-group right-exactness theorem: if `B` is separable
  completely metrizable, `C` is completely metrizable, `A →[u] B →[v] C` is exact, and `v` is
  surjective, then `u.toAddMonoidHom.range` and `v.toAddMonoidHom.range` are normal additive
  subgroups and every contravariant Hom diagram `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)`
  is exact. -/]
theorem isDiagramExact_precomp_of_separable_completelyMetrizable
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.SeparableSpace B] [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [TopologicalSpace.IsCompletelyMetrizableSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C)
    (huv : Function.MulExact u v) (hv_surj : Function.Surjective v) :
    u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
      ∀ (D : Type t) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) :=
  isDiagramExact_precomp_of_isStrictMap u v
    (v.isStrictMap_of_surjective_of_separable hv_surj) huv hv_surj

/-- Arbitrary-universe Polish-group specialization of the right-exactness characterization: if `B`
is separable completely metrizable and `C` is completely metrizable, then `A →[u] B →[v] C → 1` is
exact if and only if `u.toMonoidHom.range` and `v.toMonoidHom.range` are normal subgroups and for
every topological group `D : Type (max v w)` the contravariant Hom diagram
`(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable'
  /-- Arbitrary-universe additive Polish-group specialization of the right-exactness
  characterization: if `B` is separable completely metrizable and `C` is completely metrizable,
  then `A →[u] B →[v] C → 0` is exact if and only if `u.toAddMonoidHom.range` and
  `v.toAddMonoidHom.range` are normal additive subgroups and for every topological additive group
  `D : Type (max v w)` the contravariant Hom diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff_of_separable_completelyMetrizable'
    {A : Type u} {B : Type v} {C : Type w}
    [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.SeparableSpace B] [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [TopologicalSpace.IsCompletelyMetrizableSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
        ∀ (D : Type (max v w)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) := by
  constructor
  · rintro ⟨huv, hv_surj⟩
    exact isDiagramExact_precomp_of_separable_completelyMetrizable u v huv hv_surj
  · intro h
    have h' := (isDiagramExact_precomp_iff' u v).mpr h
    exact ⟨h'.2.1, h'.2.2⟩

/-- Polish-group specialization of the right-exactness characterization: if `B` is separable
completely metrizable and `C` is completely metrizable, then `A →[u] B →[v] C → 1` is exact if and
only if `u.toMonoidHom.range` and `v.toMonoidHom.range` are normal subgroups and for every
topological group `D : Type u` the contravariant Hom diagram
`(C →ₜ* D) →[v_*] (B →ₜ* D) ⇉[u_*, 1] (A →ₜ* D)` is exact. -/
@[to_additive ContinuousAddHom.isDiagramExact_precomp_iff_of_separable_completelyMetrizable
  /-- Additive Polish-group specialization of the right-exactness characterization: if `B` is
  separable completely metrizable and `C` is completely metrizable, then `A →[u] B →[v] C → 0` is
  exact if and only if `u.toAddMonoidHom.range` and `v.toAddMonoidHom.range` are normal additive
  subgroups and for every topological additive group `D : Type u` the contravariant Hom diagram
  `(C →ₜ+ D) →[v_*] (B →ₜ+ D) ⇉[u_*, 0] (A →ₜ+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff_of_separable_completelyMetrizable
    {A B C : Type u} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [TopologicalSpace.SeparableSpace B] [TopologicalSpace.IsCompletelyMetrizableSpace B]
    [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
    [TopologicalSpace.IsCompletelyMetrizableSpace C]
    (u : A →ₜ* B) (v : B →ₜ* C) :
    (Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.toMonoidHom.range.Normal ∧ v.toMonoidHom.range.Normal ∧
        ∀ (D : Type u) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) :=
  isDiagramExact_precomp_iff_of_separable_completelyMetrizable'.{u, u, u} u v

end Corollary36

end ContinuousMulHom

/-! ### Abstract group right-exactness via discrete topology -/

namespace AbstractMulHom

universe u v w t

/-- Forward direction of the abstract group right-exactness theorem: if `A →[u] B →[v] C → 1` is
exact, then `u.range` and `v.range` are normal subgroups and for every group `D` the contravariant
diagram `(C →* D) →[v_*] (B →* D) ⇉[u_*, 1] (A →* D)` is exact. -/
@[to_additive AbstractAddHom.isDiagramExact_precomp_of_exact
  /-- Forward direction of the abstract additive group right-exactness theorem: if
  `A →[u] B →[v] C → 0` is exact, then `u.range` and `v.range` are normal additive subgroups and
  for every additive group `D` the contravariant diagram
  `(C →+ D) →[v_*] (B →+ D) ⇉[u_*, 0] (A →+ D)` is exact. -/]
theorem isDiagramExact_precomp_of_mulExact
    {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C]
    (u : A →* B) (v : B →* C)
    (huv : Function.MulExact u v) (hv_surj : Function.Surjective v) :
    u.range.Normal ∧ v.range.Normal ∧
      ∀ (D : Type t) [Group D],
        IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1) := by
  have hres := ContinuousMulHom.isDiagramExact_precomp_of_isStrictMap.{u, v, w, t}
    (withDiscreteMap u) (withDiscreteMap v) (isStrictMap_withDiscreteMap v)
    ((mulExact_withDiscreteMap u v).mpr huv) ((surjective_withDiscreteMap v).mpr hv_surj)
  refine ⟨(normal_range_withDiscreteMap u).mp hres.1, (normal_range_withDiscreteMap v).mp hres.2.1,
    fun D _ ↦ ?_⟩
  have hdisc : IsDiagramExact (precomp (WithDiscrete D) v)
      (precomp (WithDiscrete D) u) (fun _ ↦ 1) :=
    (isDiagramExact_precomp_withDiscreteMap_iff u v).mp (hres.2.2 (WithDiscrete D))
  exact isDiagramExact_precomp_of_mulEquiv (WithDiscrete.mulEquiv D) u v hdisc

/-- Arbitrary-universe abstract group specialization of the right-exactness characterization: for
groups `A : Type u`, `B : Type v`, `C : Type w` and homomorphisms `u : A →* B`, `v : B →* C`,
the sequence `A →[u] B →[v] C → 1` is exact if and only if `u.range` and `v.range` are normal
subgroups and for every group `D : Type (max v w)` the contravariant diagram
`(C →* D) →[v_*] (B →* D) ⇉[u_*, 1] (A →* D)` is exact. -/
@[to_additive AbstractAddHom.isDiagramExact_precomp_iff'
  /-- Arbitrary-universe abstract additive group specialization of the right-exactness
  characterization: for additive groups `A : Type u`, `B : Type v`, `C : Type w` and homomorphisms
  `u : A →+ B`, `v : B →+ C`, the sequence `A →[u] B →[v] C → 0` is exact if and only if `u.range`
  and `v.range` are normal additive subgroups and for every additive group `D : Type (max v w)` the
  contravariant diagram `(C →+ D) →[v_*] (B →+ D) ⇉[u_*, 0] (A →+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff'
    {A : Type u} {B : Type v} {C : Type w} [Group A] [Group B] [Group C]
    (u : A →* B) (v : B →* C) :
    (Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.range.Normal ∧ v.range.Normal ∧
        ∀ (D : Type (max v w)) [Group D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) := by
  constructor
  · rintro ⟨huv, hv_surj⟩
    exact isDiagramExact_precomp_of_mulExact u v huv hv_surj
  · rintro ⟨hu_norm, hv_norm, hdiag⟩
    have hcont_diag :
        (withDiscreteMap u : WithDiscrete A →* WithDiscrete B).range.Normal ∧
          (withDiscreteMap v : WithDiscrete B →* WithDiscrete C).range.Normal ∧
          ∀ (D : Type (max v w)) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
            IsDiagramExact
              (ContinuousMulHom.precomp D (withDiscreteMap v))
              (ContinuousMulHom.precomp D (withDiscreteMap u)) (fun _ ↦ 1) := by
      refine ⟨(normal_range_withDiscreteMap u).mpr hu_norm,
        (normal_range_withDiscreteMap v).mpr hv_norm, fun D _ _ _ ↦ ?_⟩
      exact (isDiagramExact_precomp_withDiscreteMap_iff u v).mpr (hdiag D)
    have htop :=
      (ContinuousMulHom.isDiagramExact_precomp_iff'
        (withDiscreteMap u) (withDiscreteMap v)).mpr hcont_diag
    exact ⟨(mulExact_withDiscreteMap u v).mp htop.2.1,
      (surjective_withDiscreteMap v).mp htop.2.2⟩

/-- Abstract group specialization of the right-exactness characterization: for groups `A`, `B`, `C`
and homomorphisms `u : A →* B`, `v : B →* C`, the sequence `A →[u] B →[v] C → 1` is exact if and
only if `u.range` and `v.range` are normal subgroups and for every group `D : Type u` the
contravariant diagram `(C →* D) →[v_*] (B →* D) ⇉[u_*, 1] (A →* D)` is exact. -/
@[to_additive AbstractAddHom.isDiagramExact_precomp_iff
  /-- Abstract additive group specialization of the right-exactness characterization: for additive
  groups `A`, `B`, `C` and homomorphisms `u : A →+ B`, `v : B →+ C`, the sequence
  `A →[u] B →[v] C → 0` is exact if and only if `u.range` and `v.range` are normal additive
  subgroups and for every additive group `D : Type u` the contravariant diagram
  `(C →+ D) →[v_*] (B →+ D) ⇉[u_*, 0] (A →+ D)` is exact. -/]
theorem isDiagramExact_precomp_iff
    {A B C : Type u} [Group A] [Group B] [Group C]
    (u : A →* B) (v : B →* C) :
    (Function.MulExact u v ∧ Function.Surjective v) ↔
      (u.range.Normal ∧ v.range.Normal ∧
        ∀ (D : Type u) [Group D],
          IsDiagramExact (precomp D v) (precomp D u) (fun _ ↦ 1)) :=
  isDiagramExact_precomp_iff'.{u, u, u} u v

/-- Commutative specialization of abstract group right-exactness: for a group `A` and commutative
groups `B`, `C` in the same universe, `A →[u] B →[v] C → 1` is exact if and only if for every
commutative group `D : Type u`, the induced sequence
`1 → (C →* D) →[v_*] (B →* D) →[u_*] (A →* D)` of group homomorphisms is exact with `v_*`
injective. -/
@[to_additive AbstractAddHom.isExact_precompAddHom_iff
  /-- Commutative specialization of abstract additive group right-exactness: for an additive group
  `A` and commutative additive groups `B`, `C` in the same universe, `A →[u] B →[v] C → 0` is
  exact if and only if for every commutative additive group `D : Type u`, the induced sequence
  `0 → (C →+ D) →[v_*] (B →+ D) →[u_*] (A →+ D)` of additive group homomorphisms is exact with
  `v_*` injective. -/]
theorem isMulExact_precompHom_iff
    {A B C : Type u} [Group A] [CommGroup B] [CommGroup C]
    (u : A →* B) (v : B →* C) :
    (Function.MulExact u v ∧ Function.Surjective v) ↔
      ∀ (D : Type u) [CommGroup D],
        Function.Injective (precompHom D v) ∧
          Function.MulExact (precompHom D v) (precompHom D u) := by
  constructor
  · rintro ⟨huv, hv_surj⟩ D _
    exact (isDiagramExact_precomp_iff_mulExact D u v).mp
      ((isDiagramExact_precomp_of_mulExact u v huv hv_surj).2.2 D)
  · intro hdiag
    have htop : ∀ (D : Type u) [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D],
        Function.Injective (ContinuousMulHom.precompHom D (withDiscreteMap v)) ∧
          Function.MulExact (ContinuousMulHom.precompHom D (withDiscreteMap v))
            (ContinuousMulHom.precompHom D (withDiscreteMap u)) := by
      intro D _ _ _
      rw [← ContinuousMulHom.isDiagramExact_precomp_iff_mulExact,
        isDiagramExact_precomp_withDiscreteMap_iff,
        AbstractMulHom.isDiagramExact_precomp_iff_mulExact]
      exact hdiag D
    have hres := (ContinuousMulHom.isMulExact_precompHom_iff
      (withDiscreteMap u) (withDiscreteMap v)).mpr htop
    exact ⟨(mulExact_withDiscreteMap u v).mp hres.2.1,
      (surjective_withDiscreteMap v).mp hres.2.2⟩

end AbstractMulHom

/-! ### Non-degenerate intended-domain witnesses -/

/-- Intended-domain Polish additive witness: on `ℝ →[inl] ℝ × ℝ →[snd] ℝ`, `snd` is a strict
surjection, the sequence is exact, and both the set-diagram and additive-Hom exactness conclusions
hold across all topological (resp. commutative topological) additive groups `D`. -/
theorem rightExact_realProd_witness :
    let u : ℝ →ₜ+ ℝ × ℝ := ContinuousAddMonoidHom.inl ℝ ℝ
    let v : ℝ × ℝ →ₜ+ ℝ := ContinuousAddMonoidHom.snd ℝ ℝ
    IsStrictMap v ∧ Function.Exact u v ∧ Function.Surjective v ∧
      (u.toAddMonoidHom.range).Normal ∧ (v.toAddMonoidHom.range).Normal ∧
      (∀ (D : Type*) [AddGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D],
        IsDiagramExact (ContinuousAddHom.precomp D v)
          (ContinuousAddHom.precomp D u) (fun _ ↦ 0)) ∧
      (∀ (D : Type*) [AddCommGroup D] [TopologicalSpace D] [IsTopologicalAddGroup D],
        Function.Injective (ContinuousAddHom.precompAddHom D v) ∧
          Function.Exact (ContinuousAddHom.precompAddHom D v)
            (ContinuousAddHom.precompAddHom D u)) := by
  dsimp only
  set u : ℝ →ₜ+ ℝ × ℝ := ContinuousAddMonoidHom.inl ℝ ℝ
  set v : ℝ × ℝ →ₜ+ ℝ := ContinuousAddMonoidHom.snd ℝ ℝ
  have huv : Function.Exact u v := by
    rintro ⟨x, y⟩
    refine ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, ?_⟩
    rintro ⟨z, hz⟩
    have h2 : (0 : ℝ) = y := congrArg Prod.snd hz
    exact h2.symm
  have hv_surj : Function.Surjective v := Prod.snd_surjective
  have hv_strict : IsStrictMap v := v.isStrictMap_of_surjective_of_separable hv_surj
  have hpol :=
    ContinuousAddHom.isDiagramExact_precomp_of_separable_completelyMetrizable u v huv hv_surj
  refine ⟨hv_strict, huv, hv_surj, hpol.1, hpol.2.1, hpol.2.2, fun D _ _ _ ↦ ?_⟩
  exact (ContinuousAddHom.isDiagramExact_precomp_iff_exact D u v).mp
    ((ContinuousAddHom.isDiagramExact_precomp_of_separable_completelyMetrizable
      u v huv hv_surj).2.2 D)

/-- Intended-domain non-abelian witness: on `alternatingGroup (Fin 3) →[subtype] Perm (Fin 3)
→[sign] ℤˣ`, the ambient group `Perm (Fin 3)` is non-abelian, the sequence is exact and `sign` is
surjective, and with the discrete topology `WithDiscrete` all conclusions of the topological,
Polish, and abstract right-exactness theorems hold jointly. -/
theorem rightExact_alternatingPerm_witness :
    let u₀ : alternatingGroup (Fin 3) →* Equiv.Perm (Fin 3) := (alternatingGroup (Fin 3)).subtype
    let v₀ : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
    let u : WithDiscrete (alternatingGroup (Fin 3)) →ₜ* WithDiscrete (Equiv.Perm (Fin 3)) :=
      withDiscreteMap u₀
    let v : WithDiscrete (Equiv.Perm (Fin 3)) →ₜ* WithDiscrete ℤˣ := withDiscreteMap v₀
    (∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x) ∧
      IsStrictMap v ∧ Function.MulExact u v ∧ Function.Surjective v ∧
      u₀.range.Normal ∧ v₀.range.Normal ∧
      (∀ (D : Type*) [Group D],
        IsDiagramExact (AbstractMulHom.precomp D v₀)
          (AbstractMulHom.precomp D u₀) (fun _ ↦ 1)) ∧
      (∀ (D : Type*) [Group D] [TopologicalSpace D] [IsTopologicalGroup D],
        IsDiagramExact (ContinuousMulHom.precomp D v)
          (ContinuousMulHom.precomp D u) (fun _ ↦ 1)) := by
  dsimp only
  set u₀ : alternatingGroup (Fin 3) →* Equiv.Perm (Fin 3) := (alternatingGroup (Fin 3)).subtype
  set v₀ : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
  set u : WithDiscrete (alternatingGroup (Fin 3)) →ₜ* WithDiscrete (Equiv.Perm (Fin 3)) :=
    withDiscreteMap u₀
  set v : WithDiscrete (Equiv.Perm (Fin 3)) →ₜ* WithDiscrete ℤˣ := withDiscreteMap v₀
  have hnonab : ∃ x y : Equiv.Perm (Fin 3), x * y ≠ y * x :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have huv₀ : Function.MulExact u₀ v₀ := fun σ ↦ by
    change Equiv.Perm.sign σ = 1 ↔ σ ∈ Set.range (alternatingGroup (Fin 3)).subtype
    rw [← Equiv.Perm.mem_alternatingGroup]
    simp
  have hv₀_surj : Function.Surjective v₀ := Equiv.Perm.sign_surjective (Fin 3)
  have habs := AbstractMulHom.isDiagramExact_precomp_of_mulExact u₀ v₀ huv₀ hv₀_surj
  have : Countable (WithDiscrete (Equiv.Perm (Fin 3))) := WithDiscrete.val_injective.countable
  have : TopologicalSpace.SeparableSpace (WithDiscrete (Equiv.Perm (Fin 3))) :=
    TopologicalSpace.Countable.to_separableSpace
  have huv : Function.MulExact u v := (mulExact_withDiscreteMap u₀ v₀).mpr huv₀
  have hv_surj : Function.Surjective v := (surjective_withDiscreteMap v₀).mpr hv₀_surj
  have hpol :=
    ContinuousMulHom.isDiagramExact_precomp_of_separable_completelyMetrizable u v huv hv_surj
  refine ⟨hnonab, isStrictMap_withDiscreteMap v₀, huv, hv_surj,
    habs.1, habs.2.1, habs.2.2, hpol.2.2⟩

end Papers.arxiv_2506_16585
