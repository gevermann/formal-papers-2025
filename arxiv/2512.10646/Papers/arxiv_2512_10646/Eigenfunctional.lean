module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Monod, "Eigenfunctionals for
   positive operators", arXiv:2512.10646, https://arxiv.org/abs/2512.10646v5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10646.CountableEigenfunctional

/-!
# Eigenfunctional Theorems for Positive Operators and Commutative Monoids

This module completes the projective-limit reduction from arbitrary commutative monoids and
semigroups of positive linear maps to countable subsemigroups (`\label{thm:multi-KR-bis}`,
Theorem C) and establishes Monod's joint eigenfunctional theorem for non-singular ordered vector
spaces (`\label{thm:multi-KR}`, Theorem B) and single-operator eigenfunctional theorem
(`\label{thm:KR}`, Theorem A).

## Main declarations

All declarations live in `Papers.arxiv_2512_10646`:

* `nonempty_eigenfunctionalSet`: nonemptiness of `eigenfunctionalSet` for an arbitrary commutative
  subsemigroup `S ≤ Module.End ℝ V` of positive linear maps admitting a positive functional on
  `Submodule.span ℝ (semigroupOrbit S v)` bounded on `S v` and nonzero on `v`.
* `eigenfunctional_commutative_semigroup_of_bddAbove` and
  `eigenfunctional_commutative_monoid_of_bddAbove`: Theorem C,
  producing a positive linear functional `J` on the orbit ideal with `J(v) = 1` and a
  multiplicative homomorphism `t : S → [0, 1]` satisfying `J(T u) = t(T) * J(u)`.
* `eigenfunctional_commutative_monoid`, `eigenfunctional_commutative_semigroup`, and
  `eigenfunctional_commutative_semigroup_of_bddAbove_semigroupOrbit`: Theorem B, joint
  eigenfunctionals for commutative monoids and semigroups of
  positive linear maps with order-bounded orbits on non-singular ordered vector spaces.
* `eigenfunctional_positive_operator`: Theorem A, eigenfunctional existence on
  `orbitIdeal T v` with eigenvalue `0 ≤ t ≤ 1` for any positive linear operator `T` and any `0 < v`
  with order-bounded forward orbit.

## Source correspondence

* `eigenform_final.tex` (`arXiv:2512.10646v5`):
  * Section 1, Theorem A (`\label{thm:KR}`, lines 215–223): `eigenfunctional_positive_operator`.
  * Section 1, Theorem B (`\label{thm:multi-KR}`, lines 245–252, 276):
    `eigenfunctional_commutative_monoid`, `eigenfunctional_commutative_semigroup`,
    `eigenfunctional_commutative_semigroup_of_bddAbove_semigroupOrbit`.
  * Section 1 & Section 2, Theorem C (`\label{thm:multi-KR-bis}`, lines 265–274, 474–492):
    `nonempty_eigenfunctionalSet`, `eigenfunctional_commutative_monoid_of_bddAbove`,
    `eigenfunctional_commutative_semigroup_of_bddAbove`.
-/

@[expose] public section

namespace Papers.arxiv_2512_10646

open Filter Set
open scoped Topology

section GeneralSemigroup

variable {V : Type*} [AddCommGroup V] [PartialOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
  [PosSMulMono ℝ V]

private lemma countable_subsemigroup_closure {M : Type*} [Monoid M] {A : Set M} (hA : A.Countable) :
    (Subsemigroup.closure A : Set M).Countable := by
  refine (countable_submonoid_closure hA).mono fun x hx ↦ ?_
  exact Subsemigroup.closure_induction (fun a ha ↦ Submonoid.subset_closure ha)
    (fun a b _ _ ha hb ↦ (Submonoid.closure A).mul_mem ha hb) hx

omit [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
private lemma semigroupOrbitIdeal_mono {S₁ S₂ : Subsemigroup (Module.End ℝ V)}
    (hle : S₁ ≤ S₂) (v : V) :
    semigroupOrbitIdeal S₁ v ≤ semigroupOrbitIdeal S₂ v := by
  refine orderIdeal_mono ?_
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨T, adjoinOne_mono hle hT, rfl⟩

private noncomputable def restrictEigenfunctional {S₁ S₂ : Subsemigroup (Module.End ℝ V)}
    (hle : S₁ ≤ S₂) (v : V)
    (J : WeakAlgDual (semigroupOrbitIdeal S₂ v)) :
    WeakAlgDual (semigroupOrbitIdeal S₁ v) :=
  WeakAlgDual.dualMap (Submodule.inclusion (semigroupOrbitIdeal_mono hle v)) J

omit [IsOrderedAddMonoid V] [PosSMulMono ℝ V] in
private lemma restrictEigenfunctional_apply {S₁ S₂ : Subsemigroup (Module.End ℝ V)}
    (hle : S₁ ≤ S₂) (v : V)
    (J : WeakAlgDual (semigroupOrbitIdeal S₂ v)) (u : semigroupOrbitIdeal S₁ v) :
    restrictEigenfunctional hle v J u =
      J (Submodule.inclusion (semigroupOrbitIdeal_mono hle v) u) :=
  rfl

private lemma restrictEigenfunctional_mem {S₁ S₂ : Subsemigroup (Module.End ℝ V)}
    {hpos₂ : ∀ T ∈ S₂, Monotone T} (hle : S₁ ≤ S₂) {v : V} {hv : 0 ≤ v}
    {J : WeakAlgDual (semigroupOrbitIdeal S₂ v)} (hJ : J ∈ eigenfunctionalSet hpos₂ hv) :
    restrictEigenfunctional hle v J ∈
      eigenfunctionalSet (fun T hT ↦ hpos₂ T (hle hT)) hv := by
  refine ⟨fun u hu ↦ hJ.1 _ hu, hJ.2.1, fun T ↦ hJ.2.2.1 ⟨T.1, hle T.2⟩, fun T u ↦ ?_⟩
  have hres : Submodule.inclusion (semigroupOrbitIdeal_mono hle v)
      (restrictSemigroupOrbitIdeal (fun T' hT' ↦ hpos₂ T' (hle hT')) hv
        (mem_adjoinOne_of_mem T.2) u) =
      restrictSemigroupOrbitIdeal hpos₂ hv (mem_adjoinOne_of_mem (hle T.2))
        (Submodule.inclusion (semigroupOrbitIdeal_mono hle v) u) := by
    ext
    rfl
  dsimp only [restrictEigenfunctional_apply]
  rw [hres]
  exact hJ.2.2.2 ⟨T.1, hle T.2⟩ _

/-- **General commutative semigroup case of Theorem C**: for any
commutative subsemigroup `S ≤ Module.End ℝ V` of positive linear maps and `0 ≤ v`, if there exists
a positive linear functional on `Submodule.span ℝ (semigroupOrbit S v)` bounded on `S v` and
nonzero on `v`, then `eigenfunctionalSet` is nonempty. -/
theorem nonempty_eigenfunctionalSet {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v)
    (hzeta : ∃ (ζ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ ⟨T.1 v, Submodule.subset_span ⟨T.1, Or.inr T.2, rfl⟩⟩| ≤ M) :
    (eigenfunctionalSet hpos hv).Nonempty := by
  classical
  obtain ⟨ζ, M, hζv, hζM⟩ := hzeta
  let 𝒮 : Type _ :=
    {S₀ : Subsemigroup (Module.End ℝ V) // S₀ ≤ S ∧ (S₀ : Set (Module.End ℝ V)).Countable}
  have hS₀_nonempty : ∀ S₀ : 𝒮,
      (eigenfunctionalSet (fun T hT ↦ hpos T (S₀.2.1 hT)) hv).Nonempty := by
    intro S₀
    have hspan_le : Submodule.span ℝ (semigroupOrbit S₀.1 v) ≤
        Submodule.span ℝ (semigroupOrbit S v) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨T, hT, rfl⟩
      exact ⟨T, adjoinOne_mono S₀.2.1 hT, rfl⟩
    let incl := Submodule.inclusion hspan_le
    let ζ₀ : Submodule.span ℝ (semigroupOrbit S₀.1 v) →ₚ[ℝ] ℝ :=
      { toLinearMap := ζ.toLinearMap.comp incl
        monotone' := fun _ _ h ↦ ζ.monotone' h }
    refine nonempty_eigenfunctionalSet_of_countable
      (fun T hT ↦ hpos T (S₀.2.1 hT))
      (fun T₁ h₁ T₂ h₂ ↦ hcomm T₁ (S₀.2.1 h₁) T₂ (S₀.2.1 h₂))
      S₀.2.2 hv ⟨ζ₀, M, hζv, fun T ↦ hζM ⟨T.1, S₀.2.1 T.2⟩⟩
  let ProdSpace := Π S₀ : 𝒮, WeakAlgDual (semigroupOrbitIdeal S₀.1 v)
  let E_prod : Set ProdSpace :=
    Set.univ.pi fun S₀ : 𝒮 ↦ eigenfunctionalSet (fun T hT ↦ hpos T (S₀.2.1 hT)) hv
  have hE_compact : IsCompact E_prod :=
    isCompact_univ_pi fun S₀ ↦ isCompact_eigenfunctionalSet (fun T hT ↦ hpos T (S₀.2.1 hT)) hv
  let Edge := Σ (S₀ S₁ : 𝒮), PLift (S₀.1 ≤ S₁.1)
  let compat (e : Edge) : Set ProdSpace :=
    {x ∈ E_prod | ∀ u : semigroupOrbitIdeal e.1.1 v,
      x e.2.1 (Submodule.inclusion (semigroupOrbitIdeal_mono e.2.2.down v) u) = x e.1 u}
  have hcompat_closed : ∀ e : Edge, IsClosed (compat e) := by
    intro e
    have heq : compat e = E_prod ∩
        ⋂ u : semigroupOrbitIdeal e.1.1 v,
          {x : ProdSpace |
            x e.2.1 (Submodule.inclusion (semigroupOrbitIdeal_mono e.2.2.down v) u) = x e.1 u} := by
      ext x
      simp [compat]
    rw [heq]
    refine hE_compact.isClosed.inter (isClosed_iInter fun u ↦ isClosed_eq ?_ ?_)
    · exact (WeakAlgDual.eval_continuous _).comp (continuous_apply e.2.1)
    · exact (WeakAlgDual.eval_continuous u).comp (continuous_apply e.1)
  let finiteBox (F : Finset Edge) : Set ProdSpace :=
    E_prod ∩ ⋂ e ∈ F, compat e
  have hfiniteBox_compact : ∀ F : Finset Edge, IsCompact (finiteBox F) := fun F ↦
    hE_compact.of_isClosed_subset
      (hE_compact.isClosed.inter
        (isClosed_biInter fun e _ ↦ hcompat_closed e))
      inter_subset_left
  have hfiniteBox_closed : ∀ F : Finset Edge, IsClosed (finiteBox F) := fun F ↦
    (hfiniteBox_compact F).isClosed
  have hfiniteBox_nonempty : ∀ F : Finset Edge, (finiteBox F).Nonempty := by
    intro F
    let U_gen : Set (Module.End ℝ V) :=
      ⋃ e ∈ F, (e.2.1.1 : Set (Module.End ℝ V))
    have hU_sub : U_gen ⊆ (S : Set (Module.End ℝ V)) := by
      rintro T ⟨_, ⟨e, rfl⟩, _, ⟨heF, rfl⟩, hTe⟩
      exact e.2.1.2.1 hTe
    have hU_count : U_gen.Countable :=
      F.countable_toSet.biUnion fun e _ ↦ e.2.1.2.2
    let S_top : Subsemigroup (Module.End ℝ V) := Subsemigroup.closure U_gen
    have hStop_le : S_top ≤ S := Subsemigroup.closure_le.mpr hU_sub
    have hStop_count : (S_top : Set (Module.End ℝ V)).Countable :=
      countable_subsemigroup_closure hU_count
    let K_top : 𝒮 := ⟨S_top, hStop_le, hStop_count⟩
    obtain ⟨J_top, hJ_top⟩ := hS₀_nonempty K_top
    choose J_def hJ_def using hS₀_nonempty
    let x : ProdSpace := fun K ↦
      if hK : K.1 ≤ S_top then
        restrictEigenfunctional hK v J_top
      else
        J_def K
    have hx_E : x ∈ E_prod := by
      intro K _
      dsimp only [x]
      split_ifs with hK
      · exact restrictEigenfunctional_mem (hpos₂ := fun T hT ↦ hpos T (hStop_le hT)) hK hJ_top
      · exact hJ_def K
    refine ⟨x, hx_E, ?_⟩
    rw [mem_iInter₂]
    intro e heF
    have he2_le : e.2.1.1 ≤ S_top := by
      intro T hT
      exact Subsemigroup.subset_closure (mem_biUnion heF hT)
    have he1_le : e.1.1 ≤ S_top := e.2.2.down.trans he2_le
    refine ⟨hx_E, fun u ↦ ?_⟩
    dsimp only [x]
    split_ifs
    rfl
  have hfiniteBox_dir : Directed (· ⊇ ·) finiteBox := by
    intro F₁ F₂
    refine ⟨F₁ ∪ F₂, ?_, ?_⟩
    · rintro x ⟨hxE, hx⟩
      refine ⟨hxE, mem_iInter₂.mpr fun e he ↦ mem_iInter₂.mp hx e (Finset.mem_union_left _ he)⟩
    · rintro x ⟨hxE, hx⟩
      refine ⟨hxE, mem_iInter₂.mpr fun e he ↦ mem_iInter₂.mp hx e (Finset.mem_union_right _ he)⟩
  obtain ⟨x, hx_all⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      finiteBox hfiniteBox_dir hfiniteBox_nonempty hfiniteBox_compact hfiniteBox_closed
  have hx_E : x ∈ E_prod := (mem_iInter.mp hx_all ∅).1
  have hx_compat : ∀ (S₀ S₁ : 𝒮) (hle : S₀.1 ≤ S₁.1) (u : semigroupOrbitIdeal S₀.1 v),
      x S₁ (Submodule.inclusion (semigroupOrbitIdeal_mono hle v) u) = x S₀ u := by
    intro S₀ S₁ hle u
    let e : Edge := ⟨S₀, S₁, PLift.up hle⟩
    have hmem := mem_iInter₂.mp (mem_iInter.mp hx_all {e}).2 e (Finset.mem_singleton_self e)
    exact hmem.2 u
  let F_orb : 𝒮 → Set V := fun S₀ ↦ semigroupOrbit S₀.1 v
  have hF_dir : Directed (· ⊆ ·) F_orb := by
    intro S₁ S₂
    let S₃_raw :=
      Subsemigroup.closure ((S₁.1 : Set (Module.End ℝ V)) ∪ (S₂.1 : Set (Module.End ℝ V)))
    have hS₃_le : S₃_raw ≤ S :=
      Subsemigroup.closure_le.mpr (union_subset S₁.2.1 S₂.2.1)
    have hS₃_count : (S₃_raw : Set (Module.End ℝ V)).Countable :=
      countable_subsemigroup_closure (S₁.2.2.union S₂.2.2)
    let S₃ : 𝒮 := ⟨S₃_raw, hS₃_le, hS₃_count⟩
    have h13 : S₁.1 ≤ S₃.1 := fun _ h ↦ Subsemigroup.subset_closure (Or.inl h)
    have h23 : S₂.1 ≤ S₃.1 := fun _ h ↦ Subsemigroup.subset_closure (Or.inr h)
    refine ⟨S₃, ?_, ?_⟩
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨T, adjoinOne_mono h13 hT, rfl⟩
    · rintro _ ⟨T, hT, rfl⟩
      exact ⟨T, adjoinOne_mono h23 hT, rfl⟩
  have hF_nonneg : ∀ (S₀ : 𝒮), ∀ a ∈ F_orb S₀, 0 ≤ a :=
    fun S₀ _ h ↦
      monoidOrbit_nonneg (fun T hT ↦ adjoinOne_monotone hpos (adjoinOne_mono S₀.2.1 hT)) hv h
  have horb_union : semigroupOrbit S v = ⋃ S₀ : 𝒮, F_orb S₀ := by
    ext w
    constructor
    · rintro ⟨T, rfl | hTS, rfl⟩
      · let S₀ : 𝒮 := ⟨⊥, bot_le, by simp⟩
        exact mem_iUnion.mpr ⟨S₀, ⟨1, Or.inl rfl, rfl⟩⟩
      · let S₀ : 𝒮 :=
          ⟨Subsemigroup.closure {T}, Subsemigroup.closure_le.mpr (singleton_subset_iff.mpr hTS),
            countable_subsemigroup_closure (countable_singleton T)⟩
        exact mem_iUnion.mpr ⟨S₀, ⟨T, Or.inr (Subsemigroup.subset_closure rfl), rfl⟩⟩
    · rintro ⟨_, ⟨S₀, rfl⟩, ⟨T, hT, rfl⟩⟩
      exact ⟨T, adjoinOne_mono S₀.2.1 hT, rfl⟩
  have hS_bot : Nonempty 𝒮 := ⟨⟨⊥, bot_le, by simp⟩⟩
  have hex_cover : ∀ u : semigroupOrbitIdeal S v,
      ∃ S₀ : 𝒮, (u : V) ∈ semigroupOrbitIdeal S₀.1 v := by
    intro u
    have hu : (u : V) ∈ orderIdeal (⋃ S₀ : 𝒮, F_orb S₀) := by
      rw [← horb_union]
      exact u.2
    exact (mem_orderIdeal_iUnion_of_directed hF_dir hF_nonneg).mp hu
  choose cover hcover using hex_cover
  have hcover_indep : ∀ (u : semigroupOrbitIdeal S v) (S₀ : 𝒮)
      (hu₀ : (u : V) ∈ semigroupOrbitIdeal S₀.1 v),
      x S₀ ⟨u.1, hu₀⟩ = x (cover u) ⟨u.1, hcover u⟩ := by
    intro u S₀ hu₀
    let S₃_raw := Subsemigroup.closure
      ((S₀.1 : Set (Module.End ℝ V)) ∪ ((cover u).1 : Set (Module.End ℝ V)))
    have hS₃_le : S₃_raw ≤ S :=
      Subsemigroup.closure_le.mpr (union_subset S₀.2.1 (cover u).2.1)
    have hS₃_count : (S₃_raw : Set (Module.End ℝ V)).Countable :=
      countable_subsemigroup_closure (S₀.2.2.union (cover u).2.2)
    let S₃ : 𝒮 := ⟨S₃_raw, hS₃_le, hS₃_count⟩
    have h03 : S₀.1 ≤ S₃.1 := fun _ h ↦ Subsemigroup.subset_closure (Or.inl h)
    have hc3 : (cover u).1 ≤ S₃.1 := fun _ h ↦ Subsemigroup.subset_closure (Or.inr h)
    have h1 := hx_compat S₀ S₃ h03 ⟨u.1, hu₀⟩
    have h2 := hx_compat (cover u) S₃ hc3 ⟨u.1, hcover u⟩
    exact h1.symm.trans h2
  let J_lin : Module.Dual ℝ (semigroupOrbitIdeal S v) :=
    { toFun := fun u ↦ x (cover u) ⟨u.1, hcover u⟩
      map_add' := fun u w ↦ by
        let S₃_raw := Subsemigroup.closure
          (((cover u).1 : Set (Module.End ℝ V)) ∪ ((cover w).1 : Set (Module.End ℝ V)))
        have hS₃_le : S₃_raw ≤ S :=
          Subsemigroup.closure_le.mpr (union_subset (cover u).2.1 (cover w).2.1)
        have hS₃_count : (S₃_raw : Set (Module.End ℝ V)).Countable :=
          countable_subsemigroup_closure ((cover u).2.2.union (cover w).2.2)
        let S₃ : 𝒮 := ⟨S₃_raw, hS₃_le, hS₃_count⟩
        have hu3 : (u : V) ∈ semigroupOrbitIdeal S₃.1 v :=
          semigroupOrbitIdeal_mono (fun _ h ↦ Subsemigroup.subset_closure (Or.inl h)) v (hcover u)
        have hw3 : (w : V) ∈ semigroupOrbitIdeal S₃.1 v :=
          semigroupOrbitIdeal_mono (fun _ h ↦ Subsemigroup.subset_closure (Or.inr h)) v (hcover w)
        have huw3 : ((u + w : semigroupOrbitIdeal S v) : V) ∈ semigroupOrbitIdeal S₃.1 v :=
          (semigroupOrbitIdeal S₃.1 v).add_mem hu3 hw3
        rw [← hcover_indep (u + w) S₃ huw3, ← hcover_indep u S₃ hu3, ← hcover_indep w S₃ hw3]
        exact map_add (x S₃) ⟨u.1, hu3⟩ ⟨w.1, hw3⟩
      map_smul' := fun c u ↦ by
        have hcu : ((c • u : semigroupOrbitIdeal S v) : V) ∈ semigroupOrbitIdeal (cover u).1 v :=
          (semigroupOrbitIdeal (cover u).1 v).smul_mem c (hcover u)
        rw [← hcover_indep (c • u) (cover u) hcu]
        exact map_smul (x (cover u)) c ⟨u.1, hcover u⟩ }
  let J : WeakAlgDual (semigroupOrbitIdeal S v) := WeakAlgDual.ofDual J_lin
  refine ⟨J, fun u hu ↦ (hx_E (cover u) trivial).1 _ hu, ?_, fun T ↦ ?_, fun T u ↦ ?_⟩
  · let v₀ : semigroupOrbitIdeal S v := ⟨v, mem_semigroupOrbitIdeal_self S v⟩
    change x (cover v₀) ⟨v, hcover v₀⟩ = 1
    exact (hx_E (cover v₀) trivial).2.1
  · let S_T : 𝒮 :=
      ⟨Subsemigroup.closure {T.1}, Subsemigroup.closure_le.mpr (singleton_subset_iff.mpr T.2),
        countable_subsemigroup_closure (countable_singleton T.1)⟩
    have hT_ST : T.1 ∈ S_T.1 := Subsemigroup.subset_closure rfl
    let Tv : semigroupOrbitIdeal S v := ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩
    have hTv_ST : (Tv : V) ∈ semigroupOrbitIdeal S_T.1 v :=
      mem_orderIdeal_of_mem ⟨T.1, Or.inr hT_ST, rfl⟩
    change x (cover Tv) ⟨Tv.1, hcover Tv⟩ ≤ 1
    rw [← hcover_indep Tv S_T hTv_ST]
    exact (hx_E S_T trivial).2.2.1 ⟨T.1, hT_ST⟩
  · let S₃_raw := Subsemigroup.closure
      (insert T.1 ((cover u).1 : Set (Module.End ℝ V)))
    have hS₃_le : S₃_raw ≤ S :=
      Subsemigroup.closure_le.mpr (insert_subset T.2 (cover u).2.1)
    have hS₃_count : (S₃_raw : Set (Module.End ℝ V)).Countable :=
      countable_subsemigroup_closure ((cover u).2.2.insert T.1)
    let S₃ : 𝒮 := ⟨S₃_raw, hS₃_le, hS₃_count⟩
    have hT_S₃ : T.1 ∈ S₃.1 := Subsemigroup.subset_closure (mem_insert _ _)
    have hu_S₃ : (u : V) ∈ semigroupOrbitIdeal S₃.1 v :=
      semigroupOrbitIdeal_mono
        (fun _ h ↦ Subsemigroup.subset_closure (mem_insert_of_mem _ h)) v (hcover u)
    let Tv : semigroupOrbitIdeal S v := ⟨T.1 v, mem_orderIdeal_of_mem ⟨T.1, Or.inr T.2, rfl⟩⟩
    have hTv_S₃ : (Tv : V) ∈ semigroupOrbitIdeal S₃.1 v :=
      mem_orderIdeal_of_mem ⟨T.1, Or.inr hT_S₃, rfl⟩
    let Tu := restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) u
    have hTu_S₃ : (Tu : V) ∈ semigroupOrbitIdeal S₃.1 v :=
      mapsTo_monoidOrbitIdeal (fun T' hT' ↦ adjoinOne_monotone hpos (adjoinOne_mono hS₃_le hT'))
        hv (mem_adjoinOne_of_mem hT_S₃) hu_S₃
    change x (cover Tu) ⟨Tu.1, hcover Tu⟩ =
      x (cover Tv) ⟨Tv.1, hcover Tv⟩ * x (cover u) ⟨u.1, hcover u⟩
    rw [← hcover_indep Tu S₃ hTu_S₃, ← hcover_indep Tv S₃ hTv_S₃, ← hcover_indep u S₃ hu_S₃]
    exact (hx_E S₃ trivial).2.2.2 ⟨T.1, hT_S₃⟩ ⟨u.1, hu_S₃⟩

/-- **Theorem C** of Monod (`arXiv:2512.10646v5`): if
`S ≤ Module.End ℝ V` is a commutative semigroup of positive linear maps on an ordered vector space
`V`, `0 ≤ v`, and there exists a positive linear functional on
`Submodule.span ℝ (semigroupOrbit S v)` bounded on `S v` and nonzero on `v`, then there exist a
positive linear functional `J` on `semigroupOrbitIdeal S v` and a semigroup homomorphism
`t : S → [0, 1]` such that `J(T u) = t(T) * J(u)` for all `T ∈ S` and
`u ∈ semigroupOrbitIdeal S v`, and `J(v) = 1`. -/
theorem eigenfunctional_commutative_semigroup_of_bddAbove {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v)
    (hzeta : ∃ (ζ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self (adjoinOne S) v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ ⟨T.1 v, Submodule.subset_span ⟨T.1, Or.inr T.2, rfl⟩⟩| ≤ M) :
    ∃ (J : semigroupOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S → ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ T₁ T₂ : S, t (T₁ * T₂) = t T₁ * t T₂) ∧
      (∀ (T : S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal hpos hv (mem_adjoinOne_of_mem T.2) u) = t T * J u) ∧
      J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 := by
  obtain ⟨J₀, hJ₀⟩ := nonempty_eigenfunctionalSet hpos hcomm hv hzeta
  refine ⟨WeakAlgDual.positiveConeEquiv ⟨J₀, hJ₀.1⟩, eigenvalueOf J₀,
    fun T ↦ ⟨eigenvalueOf_nonneg hJ₀ T, eigenvalueOf_le_one hJ₀ T⟩,
    fun T₁ T₂ ↦ eigenvalueOf_mul hJ₀ T₁ T₂,
    fun T u ↦ hJ₀.2.2.2 T u, hJ₀.2.1⟩

/-- **Theorem C** of Monod (`arXiv:2512.10646v5`): if
`S ≤ Module.End ℝ V` is a commutative monoid of positive linear maps on an ordered vector space
`V`, `0 ≤ v`, and there exists a positive linear functional on
`Submodule.span ℝ (monoidOrbit S v)` bounded on `S v` and nonzero on `v`, then there exist a
positive linear functional `J` on `monoidOrbitIdeal S v` and a monoid homomorphism
`t : S →* ℝ` taking values in `[0, 1]` such that `J(T u) = t(T) * J(u)` for all `T ∈ S` and
`u ∈ monoidOrbitIdeal S v`, and `J(v) = 1`. -/
theorem eigenfunctional_commutative_monoid_of_bddAbove {S : Submonoid (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 ≤ v)
    (hzeta : ∃ (ζ : Submodule.span ℝ (monoidOrbit S v) →ₚ[ℝ] ℝ) (M : ℝ),
      ζ ⟨v, Submodule.subset_span (mem_monoidOrbit_self S v)⟩ ≠ 0 ∧
      ∀ T : S, |ζ ⟨T.1 v, Submodule.subset_span (mem_monoidOrbit_of_mem T.2)⟩| ≤ M) :
    ∃ (J : monoidOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S →* ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ (T : S) (u : monoidOrbitIdeal S v),
        J (restrictMonoidOrbitIdeal hpos hv T.2 u) = t T * J u) ∧
      J ⟨v, mem_monoidOrbitIdeal_self S v⟩ = 1 := by
  obtain ⟨ζ, M, hζv, hζM⟩ := hzeta
  have hpos_s : ∀ T ∈ S.toSubsemigroup, Monotone T := fun T hT ↦ hpos T hT
  have hcomm_s : ∀ T₁ ∈ S.toSubsemigroup, ∀ T₂ ∈ S.toSubsemigroup, T₁ * T₂ = T₂ * T₁ :=
    fun T₁ h₁ T₂ h₂ ↦ hcomm T₁ h₁ T₂ h₂
  let iso_span : Submodule.span ℝ (semigroupOrbit S.toSubsemigroup v) ≃ₗ[ℝ]
      Submodule.span ℝ (monoidOrbit S v) :=
    LinearEquiv.ofEq _ _ (congrArg (Submodule.span ℝ) (semigroupOrbit_toSubsemigroup S v))
  let ζ' : Submodule.span ℝ (semigroupOrbit S.toSubsemigroup v) →ₚ[ℝ] ℝ :=
    { toLinearMap := ζ.toLinearMap.comp iso_span.toLinearMap
      monotone' := fun _ _ h ↦ ζ.monotone' h }
  obtain ⟨J₀, t₀, ht₀_bounds, ht₀_mul, ht₀_eig, hJ₀v⟩ :=
    eigenfunctional_commutative_semigroup_of_bddAbove hpos_s hcomm_s hv
      ⟨ζ', M, hζv, fun T ↦ hζM ⟨T.1, T.2⟩⟩
  let iso_ideal : monoidOrbitIdeal S v ≃ₗ[ℝ] semigroupOrbitIdeal S.toSubsemigroup v :=
    LinearEquiv.ofEq _ _ (semigroupOrbitIdeal_toSubsemigroup S v).symm
  let J : monoidOrbitIdeal S v →ₚ[ℝ] ℝ :=
    { toLinearMap := J₀.toLinearMap.comp iso_ideal.toLinearMap
      monotone' := fun _ _ h ↦ J₀.monotone' h }
  let toSemi (T : S) : S.toSubsemigroup := ⟨T.1, T.2⟩
  let t : S →* ℝ :=
    { toFun := fun T ↦ t₀ (toSemi T)
      map_one' := by
        let v₀ : semigroupOrbitIdeal S.toSubsemigroup v :=
          ⟨v, mem_semigroupOrbitIdeal_self S.toSubsemigroup v⟩
        have h1 : restrictSemigroupOrbitIdeal hpos_s hv
            (mem_adjoinOne_of_mem (toSemi 1).2) v₀ = v₀ := by
          ext
          change (1 : Module.End ℝ V) v = v
          simp
        have heig := ht₀_eig (toSemi 1) v₀
        rw [h1, hJ₀v, mul_one] at heig
        exact heig.symm
      map_mul' := fun T₁ T₂ ↦ ht₀_mul (toSemi T₁) (toSemi T₂) }
  refine ⟨J, t, fun T ↦ ht₀_bounds (toSemi T), fun T u ↦ ?_, hJ₀v⟩
  have hres : iso_ideal (restrictMonoidOrbitIdeal hpos hv T.2 u) =
      restrictSemigroupOrbitIdeal hpos_s hv (mem_adjoinOne_of_mem T.2) (iso_ideal u) := by
    ext
    rfl
  change J₀ (iso_ideal (restrictMonoidOrbitIdeal hpos hv T.2 u)) = t₀ (toSemi T) * J₀ (iso_ideal u)
  rw [hres]
  exact ht₀_eig (toSemi T) (iso_ideal u)

/-- **Theorem B** of Monod (`arXiv:2512.10646v5`): if `V` is a
non-singular ordered vector space, `S ≤ Module.End ℝ V` is a commutative monoid of positive linear
maps, and `0 < v` has order-bounded `S`-orbit `monoidOrbit S v`, then there exist a positive linear
functional `J` on `monoidOrbitIdeal S v` and a monoid homomorphism `t : S →* ℝ` taking values in
`[0, 1]` such that `J(T u) = t(T) * J(u)` for all `T ∈ S` and `u ∈ monoidOrbitIdeal S v`, and
`J(v) = 1`. -/
theorem eigenfunctional_commutative_monoid [Order.IsNonsingular ℝ V]
    {S : Submonoid (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 < v) (hbdd : BddAbove (monoidOrbit S v)) :
    ∃ (J : monoidOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S →* ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ (T : S) (u : monoidOrbitIdeal S v),
        J (restrictMonoidOrbitIdeal hpos hv.le T.2 u) = t T * J u) ∧
      J ⟨v, mem_monoidOrbitIdeal_self S v⟩ = 1 := by
  obtain ⟨φ, hφv⟩ := Order.exists_positiveLinearMap_ne_zero (R := ℝ) hv
  obtain ⟨w, hw⟩ := hbdd
  let incl := (Submodule.span ℝ (monoidOrbit S v)).subtype
  let ζ : Submodule.span ℝ (monoidOrbit S v) →ₚ[ℝ] ℝ :=
    { toLinearMap := φ.toLinearMap.comp incl
      monotone' := fun _ _ h ↦ φ.monotone' h }
  refine eigenfunctional_commutative_monoid_of_bddAbove hpos hcomm hv.le
    ⟨ζ, φ w, hφv, fun T ↦ ?_⟩
  have hT_nonneg : 0 ≤ φ (T.1 v) :=
    φ.map_nonneg (by simpa only [map_zero] using hpos T.1 T.2 hv.le)
  change |φ (T.1 v)| ≤ φ w
  rw [abs_of_nonneg hT_nonneg]
  exact φ.monotone' (hw ⟨T.1, T.2, rfl⟩)

/-- **Theorem B** of Monod (`arXiv:2512.10646v5`), subsemigroup form: if
`V` is a non-singular ordered vector space, `S ≤ Module.End ℝ V` is a commutative semigroup of
positive linear maps, and `0 < v` has order-bounded `S`-orbit `{T v | T ∈ S}`, then there exist a
positive linear functional `J` on `semigroupOrbitIdeal S v` and a semigroup homomorphism
`t : S → [0, 1]` such that `J(T u) = t(T) * J(u)` for all `T ∈ S` and
`u ∈ semigroupOrbitIdeal S v`, and `J(v) = 1`. -/
theorem eigenfunctional_commutative_semigroup [Order.IsNonsingular ℝ V]
    {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 < v)
    (hbdd : BddAbove ((fun T : Module.End ℝ V ↦ T v) '' (S : Set (Module.End ℝ V)))) :
    ∃ (J : semigroupOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S → ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ T₁ T₂ : S, t (T₁ * T₂) = t T₁ * t T₂) ∧
      (∀ (T : S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal hpos hv.le (mem_adjoinOne_of_mem T.2) u) = t T * J u) ∧
      J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 := by
  obtain ⟨φ, hφv⟩ := Order.exists_positiveLinearMap_ne_zero (R := ℝ) hv
  obtain ⟨w, hw⟩ := hbdd
  let incl := (Submodule.span ℝ (semigroupOrbit S v)).subtype
  let ζ : Submodule.span ℝ (semigroupOrbit S v) →ₚ[ℝ] ℝ :=
    { toLinearMap := φ.toLinearMap.comp incl
      monotone' := fun _ _ h ↦ φ.monotone' h }
  refine eigenfunctional_commutative_semigroup_of_bddAbove hpos hcomm hv.le
    ⟨ζ, φ w, hφv, fun T ↦ ?_⟩
  have hT_nonneg : 0 ≤ φ (T.1 v) :=
    φ.map_nonneg (by simpa only [map_zero] using hpos T.1 T.2 hv.le)
  change |φ (T.1 v)| ≤ φ w
  rw [abs_of_nonneg hT_nonneg]
  exact φ.monotone' (hw ⟨T.1, T.2, rfl⟩)

/-- Variant of **Theorem B** with order-boundedness stated on the
unitalized `S`-orbit `semigroupOrbit S v`. -/
theorem eigenfunctional_commutative_semigroup_of_bddAbove_semigroupOrbit
    [Order.IsNonsingular ℝ V] {S : Subsemigroup (Module.End ℝ V)}
    (hpos : ∀ T ∈ S, Monotone T) (hcomm : ∀ T₁ ∈ S, ∀ T₂ ∈ S, T₁ * T₂ = T₂ * T₁)
    {v : V} (hv : 0 < v) (hbdd : BddAbove (semigroupOrbit S v)) :
    ∃ (J : semigroupOrbitIdeal S v →ₚ[ℝ] ℝ) (t : S → ℝ),
      (∀ T : S, 0 ≤ t T ∧ t T ≤ 1) ∧
      (∀ T₁ T₂ : S, t (T₁ * T₂) = t T₁ * t T₂) ∧
      (∀ (T : S) (u : semigroupOrbitIdeal S v),
        J (restrictSemigroupOrbitIdeal hpos hv.le (mem_adjoinOne_of_mem T.2) u) = t T * J u) ∧
      J ⟨v, mem_semigroupOrbitIdeal_self S v⟩ = 1 := by
  refine eigenfunctional_commutative_semigroup hpos hcomm hv (hbdd.mono ?_)
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨T, Or.inr hT, rfl⟩

/-- **Theorem A** of Monod (`arXiv:2512.10646v5`): if `V` is a non-singular
ordered vector space, `T : V →ₚ[ℝ] V` is a positive linear map, and `0 < v` has order-bounded
forward orbit `{Tⁿ v | n ∈ ℕ}`, then there exist a positive linear functional `J` on the orbit
ideal `orbitIdeal T v` and a scalar `0 ≤ t ≤ 1` such that `J(T u) = t * J(u)` for all
`u ∈ orbitIdeal T v` and `J(v) = 1`. -/
theorem eigenfunctional_positive_operator [Order.IsNonsingular ℝ V]
    (T : V →ₚ[ℝ] V) {v : V} (hv : 0 < v) (hbdd : BddAbove (orbit T v)) :
    ∃ (J : orbitIdeal T v →ₚ[ℝ] ℝ) (t : ℝ),
      0 ≤ t ∧ t ≤ 1 ∧
      (∀ u : orbitIdeal T v, J (restrictOrbitIdeal T hv.le u) = t * J u) ∧
      J ⟨v, mem_orbitIdeal_self T v⟩ = 1 := by
  let S := powersSubmonoid T
  have hS_pos : ∀ A ∈ S, Monotone A := fun _ hA ↦ powersSubmonoid_monotone T hA
  have hS_comm : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A :=
    fun _ hA _ hB ↦ powersSubmonoid_comm T hA hB
  have hbdd_S : BddAbove (monoidOrbit S v) := by
    rw [monoidOrbit_powersSubmonoid_eq_orbit]
    exact hbdd
  obtain ⟨J₀, t₀, ht₀_bounds, ht₀_eig, hJ₀v⟩ :=
    eigenfunctional_commutative_monoid hS_pos hS_comm hv hbdd_S
  let iso : orbitIdeal T v ≃ₗ[ℝ] monoidOrbitIdeal S v :=
    LinearEquiv.ofEq _ _ (monoidOrbitIdeal_powersSubmonoid_eq_orbitIdeal T v).symm
  let J : orbitIdeal T v →ₚ[ℝ] ℝ :=
    { toLinearMap := J₀.toLinearMap.comp iso.toLinearMap
      monotone' := fun _ _ h ↦ J₀.monotone' h }
  let T_mem : S := ⟨T.toLinearMap, ⟨1, pow_one _⟩⟩
  refine ⟨J, t₀ T_mem, (ht₀_bounds T_mem).1, (ht₀_bounds T_mem).2, fun u ↦ ?_, hJ₀v⟩
  have hres : iso (restrictOrbitIdeal T hv.le u) =
      restrictMonoidOrbitIdeal hS_pos hv.le T_mem.2 (iso u) := by
    ext
    rfl
  change J₀ (iso (restrictOrbitIdeal T hv.le u)) = t₀ T_mem * J₀ (iso u)
  rw [hres]
  exact ht₀_eig T_mem (iso u)

end GeneralSemigroup

end Papers.arxiv_2512_10646
