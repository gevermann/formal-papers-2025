module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_2508_14788.CosetReps
public import Papers.arxiv_2508_14788.MultilinearSpaces
public import Papers.arxiv_2508_14788.Tableaux

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.RepresentationTheory.Intertwining

/-!
# Polytabloids, Classical Garnir Relations, and Schur and Weyl Endofunctors

Formalization of polytabloids, classical Garnir relations, the kernel identification
`GR^μ(V) = ker e`, the semistandard polytabloid basis, and the Schur and Weyl endofunctors
`∇^μ` and `Δ^μ` over an arbitrary commutative ring `R`, proved under standard Lean axioms.

## Main declarations

* `polytabloid`, `polytabloidMap_colTabloid`, `polytabloid_placeAct_of_mem_CPP`,
  `polytabloid_eq_zero_of_col_eq`: polytabloids in `SymPowerSpace R μ V` and their
  antisymmetry under column-preserving permutations.
* `polytabSubmodule`, `polytabSubmodule_eq_span_polytabloid`, `polytabSubrep`,
  `polytabloidSurj`: the basis-independent polytabloid subrepresentation and surjective
  intertwining map `e : ⋀^{μ'} V ↠ polytab^μ(V)`.
* `garnirRel`, `garnirRelation`, `garnirSubmodule`, `polytabloidMap_garnirRelation_eq_zero`,
  `garnirSubmodule_eq_ker_polytabloidMap`, `polytabloidBasis`, `garnirSubrep`,
  `extQuotGarnirEquivPolytab`: classical Garnir relations, straightening to semistandard
  tableaux, the identity `GR^μ(V) = ker e`, the semistandard polytabloid basis, and the
  isomorphism `⋀^{μ'} V / GR^μ(V) ≅ polytab^μ(V)`.
* `schurEndofunctor`, `schurEndofunctorMap`, `schur_shortExact`, `weylEndofunctor`,
  `weylEndofunctorMap`: the Schur and Weyl endofunctors on `G`-representations, their
  functoriality on intertwining maps, and the short exact sequence
  `0 → GR^μ(V) → ⋀^{μ'} V → polytab^μ(V) → 0`.

## Source correspondence

Formalizes Definition 1.1 (Schur and Weyl endofunctors) and Section 3 (Definitions 3.1 and
3.2, the identity `GR^λ(V) = ker e`, and the short exact sequence) of `arXiv:2508.14788`.
-/

public section

namespace Papers.arxiv_2508_14788

open Finset Equiv YoungDiagram Representation

/-! ### Polytabloids and `polytab^μ(V)` -/

section Polytabloids

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- The polytabloid `e_t` in `SymPowerSpace R μ V` associated with a tableau `t`. -/
noncomputable def polytabloid (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    SymPowerSpace R μ V :=
  ∑ σ : CPP μ, (Perm.sign (σ : Perm (Cell μ)) : ℤ) • rowTabloid b (placeAct t σ.1)

/-- Definitional equation for `polytabloid`. -/
theorem polytabloid_def (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    polytabloid b t =
      ∑ σ : CPP μ, (Perm.sign (σ : Perm (Cell μ)) : ℤ) • rowTabloid b (placeAct t σ.1) := by
  rfl

/-- The polytabloid map `e` sends each column tabloid `[t]` to the polytabloid `e_t`. -/
theorem polytabloidMap_colTabloid (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) :
    polytabloidMap R μ V (colTabloid b t) = polytabloid b t := by
  rw [colTabloid_def, tableauTensor_def, polytabloidMap_toExtPower_tprod, polytabloid_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [rowTabloid_def, tableauTensor_def]
  simp_rw [placeAct_apply]

/-- Polytabloids transform by `Perm.sign σ` under column-preserving place permutations. -/
theorem polytabloid_placeAct_of_mem_CPP (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {σ : Perm (Cell μ)} (hσ : σ ∈ CPP μ) :
    polytabloid b (placeAct t σ) = (Perm.sign σ : ℤ) • polytabloid b t := by
  rw [← polytabloidMap_colTabloid, colTabloid_placeAct_of_mem_CPP b t hσ, map_zsmul,
    polytabloidMap_colTabloid]

/-- A tableau with a repeated entry in a column has zero polytabloid. -/
theorem polytabloid_eq_zero_of_col_eq (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {c₁ c₂ : Cell μ} (hne : c₁ ≠ c₂) (hcol : c₁.1.2 = c₂.1.2)
    (ht : t c₁ = t c₂) :
    polytabloid b t = 0 := by
  rw [← polytabloidMap_colTabloid, colTabloid_eq_zero_of_col_eq b t hne hcol ht, map_zero]

/-- A tableau without distinct column entries has zero polytabloid. -/
theorem polytabloid_eq_zero_of_not_hasDistinctCols (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) (h : ¬ HasDistinctCols t) :
    polytabloid b t = 0 := by
  rw [← polytabloidMap_colTabloid, colTabloid_eq_zero_of_not_hasDistinctCols b t h, map_zero]

end Polytabloids

/-- The basis-independent polytabloid submodule `polytab^μ(V) ⊆ SymPowerSpace R μ V`. -/
noncomputable def polytabSubmodule (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*)
    [AddCommGroup V] [Module R V] : Submodule R (SymPowerSpace R μ V) :=
  LinearMap.range (polytabloidMap R μ V)

/-- Definitional equation for `polytabSubmodule`. -/
theorem polytabSubmodule_def (R : Type) [CommRing R] (μ : YoungDiagram) (V : Type*)
    [AddCommGroup V] [Module R V] :
    polytabSubmodule R μ V = LinearMap.range (polytabloidMap R μ V) := by
  rfl

section PolytabSubmoduleAPI

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- Membership criterion for `polytabSubmodule`. -/
@[simp] theorem mem_polytabSubmodule {μ : YoungDiagram} {x : SymPowerSpace R μ V} :
    x ∈ polytabSubmodule R μ V ↔ ∃ y : ExtPowerSpace R μ V, polytabloidMap R μ V y = x :=
  Iff.rfl

/-- Every polytabloid lies in `polytabSubmodule R μ V`. -/
theorem polytabloid_mem_polytabSubmodule (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) :
    polytabloid b t ∈ polytabSubmodule R μ V :=
  ⟨colTabloid b t, polytabloidMap_colTabloid b t⟩

/-- For any basis `b` of `V`, `polytabSubmodule R μ V` equals the `R`-span of the polytabloids
`polytabloid b t`. -/
theorem polytabSubmodule_eq_span_polytabloid (b : Module.Basis ι R V) (μ : YoungDiagram) :
    polytabSubmodule R μ V = Submodule.span R (Set.range (polytabloid b (μ := μ))) := by
  have hcomp : LinearMap.range ((polytabloidMap R μ V).comp (toExtPower R μ V)) =
      polytabSubmodule R μ V := by
    rw [polytabSubmodule_def, LinearMap.range_comp,
      LinearMap.range_eq_top.mpr (toExtPower_surjective R μ V), Submodule.map_top]
  rw [← hcomp, ← Submodule.map_top, ← (tableauTensorBasis b μ).span_eq, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, LinearMap.comp_apply, tableauTensorBasis_apply,
    ← colTabloid_def, polytabloidMap_colTabloid]

end PolytabSubmoduleAPI

section PolytabRep

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The polytabloid subrepresentation `polytab^μ(V)` of `symPowerRep ρ μ`. -/
@[expose] noncomputable def polytabSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    Subrepresentation (symPowerRep ρ μ) where
  toSubmodule := polytabSubmodule R μ V
  apply_mem_toSubmodule g := by
    rintro _ ⟨y, rfl⟩
    refine ⟨extPowerRep ρ μ g y, ?_⟩
    have h := LinearMap.congr_fun ((polytabloidMapIntertwining ρ μ).isIntertwining' g) y
    simpa only [LinearMap.comp_apply, polytabloidMapIntertwining_toLinearMap] using h

/-- Underlying submodule of `polytabSubrep`. -/
@[simp] theorem toSubmodule_polytabSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    (polytabSubrep ρ μ).toSubmodule = polytabSubmodule R μ V := by
  rfl

/-- Membership criterion for `polytabSubrep`. -/
@[simp] theorem mem_polytabSubrep (ρ : Representation R G V) (μ : YoungDiagram)
    {x : SymPowerSpace R μ V} :
    x ∈ polytabSubrep ρ μ ↔ x ∈ polytabSubmodule R μ V := by
  rfl

/-- `polytabSubrep ρ μ` coincides with the range of `polytabloidMapIntertwining ρ μ`. -/
theorem polytabSubrep_eq_range (ρ : Representation R G V) (μ : YoungDiagram) :
    polytabSubrep ρ μ = (polytabloidMapIntertwining ρ μ).range :=
  Subrepresentation.ext (by
    rw [toSubmodule_polytabSubrep, polytabSubmodule_def, IntertwiningMap.range_toSubmodule,
      polytabloidMapIntertwining_toLinearMap])

/-- The surjective intertwining map `e : ⋀^{μ'} V ↠ polytab^μ(V)`. -/
noncomputable def polytabloidSurj (ρ : Representation R G V) (μ : YoungDiagram) :
    (extPowerRep ρ μ).IntertwiningMap (polytabSubrep ρ μ).toRepresentation where
  toLinearMap := (polytabloidMap R μ V).codRestrict (polytabSubrep ρ μ).toSubmodule fun x ↦ ⟨x, rfl⟩
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change polytabloidMap R μ V (extPowerRep ρ μ g x) =
      symPowerRep ρ μ g (polytabloidMap R μ V x)
    have h := LinearMap.congr_fun ((polytabloidMapIntertwining ρ μ).isIntertwining' g) x
    simpa only [LinearMap.comp_apply, polytabloidMapIntertwining_toLinearMap] using h

/-- Coercion of `polytabloidSurj ρ μ x` to `SymPowerSpace R μ V`. -/
@[simp] theorem coe_polytabloidSurj (ρ : Representation R G V) (μ : YoungDiagram)
    (x : ExtPowerSpace R μ V) :
    ((polytabloidSurj ρ μ x : (polytabSubrep ρ μ).toSubmodule) : SymPowerSpace R μ V) =
      polytabloidMap R μ V x := by
  rfl

/-- `polytabloidSurj ρ μ` is surjective. -/
theorem polytabloidSurj_surjective (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Surjective (polytabloidSurj ρ μ) := fun ⟨_, x, hx⟩ ↦
  ⟨x, Subtype.ext ((coe_polytabloidSurj ρ μ x).trans hx)⟩

/-- Action of `polytabloidSurj` on a column tabloid. -/
theorem polytabloidSurj_colTabloid {ι : Type*} (ρ : Representation R G V)
    (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι) :
    ((polytabloidSurj ρ μ (colTabloid b t) : (polytabSubrep ρ μ).toSubmodule) :
      SymPowerSpace R μ V) = polytabloid b t := by
  rw [coe_polytabloidSurj, polytabloidMap_colTabloid]

/-- The kernel of `polytabloidSurj ρ μ` has underlying submodule `ker (polytabloidMap R μ V)`. -/
theorem ker_polytabloidSurj (ρ : Representation R G V) (μ : YoungDiagram) :
    (polytabloidSurj ρ μ).ker.toSubmodule = LinearMap.ker (polytabloidMap R μ V) := by
  ext x
  simp only [IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker, IntertwiningMap.toLinearMap_apply,
    Subtype.ext_iff, ZeroMemClass.coe_zero, coe_polytabloidSurj]

end PolytabRep

/-! ### Classical Garnir relations and `GR^μ(V) = ker e` -/

section GarnirHelpers

private theorem sign_mul_sign_zsmul {α M : Type*} [Fintype α] [DecidableEq α] [AddCommGroup M]
    (σ : Perm α) (x : M) :
    (Perm.sign σ : ℤ) • ((Perm.sign σ : ℤ) • x) = x := by
  rw [smul_smul]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

private theorem sum_subgroup_eq_sum_rightTransversal {Γ M : Type*} [Group Γ] [AddCommMonoid M]
    {I H : Subgroup Γ} (hIH : I ≤ H) {T : Finset Γ}
    (hT : IsRightTransversalIn I H (T : Set Γ)) [Fintype I] [Fintype H] (f : Γ → M) :
    ∑ x : H, f x = ∑ i : I, ∑ t ∈ T, f (i * t) := by
  let φ : I × T → H := fun p ↦ ⟨p.1.1 * p.2.1, H.mul_mem (hIH p.1.2) (hT.subset p.2.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i₁, hi₁⟩, ⟨t₁, ht₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨t₂, ht₂⟩⟩ heq
      have hmul : i₁ * t₁ = i₂ * t₂ := congrArg Subtype.val heq
      have htI : t₁ * t₂⁻¹ ∈ I := by
        have h : t₁ * t₂⁻¹ = i₁⁻¹ * i₂ := by
          have h0 := congrArg (fun z ↦ i₁⁻¹ * z * t₂⁻¹) hmul
          simpa [mul_assoc] using h0
        rw [h]
        exact I.mul_mem (I.inv_mem hi₁) hi₂
      have ht : t₁ = t₂ := hT.eq_of_mul_inv_mem ht₁ ht₂ htI
      subst ht
      have hi : i₁ = i₂ := mul_right_cancel hmul
      subst hi
      rfl
    · intro x
      obtain ⟨t, ⟨ht, hmem⟩, _⟩ := hT.existsUnique x.2
      refine ⟨(⟨x.1 * t⁻¹, hmem⟩, ⟨t, ht⟩), Subtype.ext ?_⟩
      simp [φ]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hbij) (fun p ↦ f (φ p)) (fun x ↦ f x)
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort T (fun t ↦ f (i.1 * t))

private theorem sum_sign_smul_eq_zero_of_swap {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommGroup M] (H : Subgroup (Perm α)) [Fintype H] (f : H → M)
    {ω : Perm α} (hω : ω ∈ H) (hsign : Perm.sign ω = -1)
    (hf : ∀ π : H, f (π * ⟨ω, hω⟩) = f π) :
    ∑ π : H, (Perm.sign π.1 : ℤ) • f π = 0 := by
  classical
  let Hpos : Finset H := Finset.univ.filter fun π : H ↦ Perm.sign π.1 = 1
  let Hneg : Finset H := Finset.univ.filter fun π : H ↦ ¬ Perm.sign π.1 = 1
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun π : H ↦ Perm.sign π.1 = 1) (f := fun π : H ↦ (Perm.sign π.1 : ℤ) • f π)).symm
  rw [hsplit]
  have hpos : ∑ π ∈ Hpos, (Perm.sign π.1 : ℤ) • f π = ∑ π ∈ Hpos, f π :=
    Finset.sum_congr rfl fun π hπ ↦ by
      have h1 : Perm.sign π.1 = 1 := (Finset.mem_filter.mp hπ).2
      simp [h1]
  have hneg : ∑ π ∈ Hneg, (Perm.sign π.1 : ℤ) • f π = ∑ π ∈ Hpos, -(f π) := by
    refine (Finset.sum_bij (fun π _ ↦ π * ⟨ω, hω⟩) ?_ ?_ ?_ ?_).symm
    · intro π hπ
      have h1 : Perm.sign π.1 = 1 := (Finset.mem_filter.mp hπ).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Perm.sign (π.1 * ω) ≠ 1
      rw [map_mul, h1, hsign, one_mul]
      decide
    · intro π₁ _ π₂ _ heq
      exact mul_right_cancel heq
    · intro τ hτ
      have hne : Perm.sign τ.1 ≠ 1 := (Finset.mem_filter.mp hτ).2
      have hτsign : Perm.sign τ.1 = -1 := (Int.units_eq_one_or (Perm.sign τ.1)).resolve_left hne
      refine ⟨τ * ⟨ω⁻¹, H.inv_mem hω⟩, ?_, by simp [mul_assoc]⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change Perm.sign (τ.1 * ω⁻¹) = 1
      rw [map_mul, map_inv, hτsign, hsign]
      decide
    · intro π hπ
      have h1 : Perm.sign π.1 = 1 := (Finset.mem_filter.mp hπ).2
      have h2 : Perm.sign (π * ⟨ω, hω⟩).1 = -1 := by
        change Perm.sign (π.1 * ω) = -1
        rw [map_mul, h1, hsign, one_mul]
      rw [h2, hf π]
      simp
  rw [hpos, hneg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ ↦ add_neg_cancel _

private theorem exists_rowLt_min_ssyt {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]
    {T : Finset (SSYT μ ι)} (hT : T.Nonempty) :
    ∃ s₀ ∈ T, ∀ s ∈ T, s ≠ s₀ → RowLt s₀.1 s.1 := by
  classical
  induction T using Finset.induction with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨m, hmS, hmin⟩ := ih hS
      rcases rowLt_trichotomy a.1 m.1 with hlt | heq | hgt
      · refine ⟨a, Finset.mem_insert_self a S, fun s hs hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact absurd rfl hne
        · by_cases hsm : s = m
          · exact hsm ▸ hlt
          · exact rowLt_trans hlt (hmin s hsS hsm)
      · exact absurd
          (Subtype.ext (eq_of_rowEquiv_of_isRowSemistandard
            (isSemistandard_iff.mp a.2).1 (isSemistandard_iff.mp m.2).1 heq))
          (fun h ↦ ha (h ▸ hmS))
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun s hs hne ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hsS
        · exact hgt
        · exact hmin s hsS hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨a, Finset.mem_singleton_self a, fun s hs hne ↦ absurd (Finset.mem_singleton.mp hs) hne⟩

private theorem colMultiset_count_eq_card_filter {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    (t : Tableau μ ι) (j : ℕ) (m : ι) :
    (colMultiset t j).count m = ((colBoxes μ j).filter fun c ↦ t c = m).card := by
  rw [colMultiset_def, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

private theorem card_filter_placeAct_sub {μ : YoungDiagram} {ι : Type*} [DecidableEq ι]
    (t : Tableau μ ι) {A B : Finset (Cell μ)} (hAB : Disjoint A B)
    {j : ℕ} (hA : A ⊆ colBoxes μ j) (hB : Disjoint (colBoxes μ j) B)
    {τ : Perm (Cell μ)} (hτ : τ ∈ supportPermSubgroup (A ∪ B)) (m : ι) :
    ((colBoxes μ j).filter fun c ↦ placeAct t τ c = m).card +
        ((A.filter fun d ↦ τ⁻¹ d ∈ B).filter fun d ↦ t d = m).card =
      ((colBoxes μ j).filter fun c ↦ t c = m).card +
        ((B.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m).card := by
  classical
  have hcol_split : ∀ f : Cell μ → ι,
      ((colBoxes μ j).filter fun c ↦ f c = m).card =
        ((colBoxes μ j \ A).filter fun c ↦ f c = m).card +
          (A.filter fun c ↦ f c = m).card := by
    intro f
    have hd : Disjoint ((colBoxes μ j \ A).filter fun c ↦ f c = m)
        (A.filter fun c ↦ f c = m) :=
      Finset.disjoint_left.mpr fun _ hx hy ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (Finset.mem_filter.mp hy).1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hc, hfm⟩
      by_cases hcA : c ∈ A
      · exact Or.inr ⟨hcA, hfm⟩
      · exact Or.inl ⟨⟨hc, hcA⟩, hfm⟩
    · rintro (⟨⟨hc, _⟩, hfm⟩ | ⟨hcA, hfm⟩)
      · exact ⟨hc, hfm⟩
      · exact ⟨hA hcA, hfm⟩
  rw [hcol_split (placeAct t τ), hcol_split t]
  have hout : ((colBoxes μ j \ A).filter fun c ↦ placeAct t τ c = m) =
      ((colBoxes μ j \ A).filter fun c ↦ t c = m) := by
    refine Finset.filter_congr fun c hc ↦ ?_
    have hc_not_AB : c ∉ A ∪ B := by
      rw [Finset.mem_union, not_or]
      exact ⟨(Finset.mem_sdiff.mp hc).2,
        Finset.disjoint_left.mp hB (Finset.mem_sdiff.mp hc).1⟩
    rw [placeAct_apply, mem_supportPermSubgroup.mp hτ c hc_not_AB]
  rw [hout]
  have himg_eq : (A.filter fun c ↦ placeAct t τ c = m).card =
      ((A.image τ).filter fun d ↦ t d = m).card := by
    rw [← Finset.card_image_of_injective _ τ.injective]
    congr 1
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, placeAct_apply]
    constructor
    · rintro ⟨c, ⟨hcA, htc⟩, rfl⟩
      exact ⟨⟨c, hcA, rfl⟩, htc⟩
    · rintro ⟨⟨c, hcA, rfl⟩, htc⟩
      exact ⟨c, ⟨hcA, htc⟩, rfl⟩
  rw [himg_eq]
  have hτinv : τ⁻¹ ∈ supportPermSubgroup (A ∪ B) := (supportPermSubgroup (A ∪ B)).inv_mem hτ
  have hA_part : (A.filter fun d ↦ t d = m).card =
      ((A.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m).card +
        ((A.filter fun d ↦ τ⁻¹ d ∈ B).filter fun d ↦ t d = m).card := by
    have hd : Disjoint ((A.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m)
        ((A.filter fun d ↦ τ⁻¹ d ∈ B).filter fun d ↦ t d = m) :=
      Finset.disjoint_left.mpr fun d h₁ h₂ ↦
        Finset.disjoint_left.mp hAB (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hdA, htd⟩
      rcases Finset.mem_union.mp
          (supportPermSubgroup_apply_mem hτinv (Finset.mem_union_left B hdA)) with h | h
      · exact Or.inl ⟨⟨hdA, h⟩, htd⟩
      · exact Or.inr ⟨⟨hdA, h⟩, htd⟩
    · rintro (⟨⟨hdA, _⟩, htd⟩ | ⟨⟨hdA, _⟩, htd⟩) <;> exact ⟨hdA, htd⟩
  have hImg_part : ((A.image τ).filter fun d ↦ t d = m).card =
      ((A.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m).card +
        ((B.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m).card := by
    have hd : Disjoint ((A.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m)
        ((B.filter fun d ↦ τ⁻¹ d ∈ A).filter fun d ↦ t d = m) :=
      Finset.disjoint_left.mpr fun d h₁ h₂ ↦
        Finset.disjoint_left.mp hAB (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).1
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨c, hcA, rfl⟩, htc⟩
      have hcinv : τ⁻¹ (τ c) ∈ A := by simpa using hcA
      rcases Finset.mem_union.mp
          (supportPermSubgroup_apply_mem hτ (Finset.mem_union_left B hcA)) with h | h
      · exact Or.inl ⟨⟨h, hcinv⟩, htc⟩
      · exact Or.inr ⟨⟨h, hcinv⟩, htc⟩
    · rintro (⟨⟨_, hinv⟩, htd⟩ | ⟨⟨_, hinv⟩, htd⟩)
      · exact ⟨⟨τ⁻¹ d, hinv, by simp⟩, htd⟩
      · exact ⟨⟨τ⁻¹ d, hinv, by simp⟩, htd⟩
  rw [hA_part, hImg_part]
  omega

private theorem colLt_placeAct_of_snake {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]
    (t : Tableau μ ι) {j j' : ℕ} (hjj' : j < j')
    {A B : Finset (Cell μ)} (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j')
    (hlt : ∀ a ∈ A, ∀ b ∈ B, t b < t a)
    {τ : Perm (Cell μ)} (hτ : τ ∈ supportPermSubgroup (A ∪ B))
    (hnot : τ ∉ prodSupportSubgroup A B) :
    ColLt (placeAct t τ) t := by
  classical
  have hAB : Disjoint A B := (colBoxes_disjoint hjj'.ne).mono hA hB
  have hτinv : τ⁻¹ ∈ supportPermSubgroup (A ∪ B) := (supportPermSubgroup (A ∪ B)).inv_mem hτ
  let Aout : Finset (Cell μ) := A.filter fun d ↦ τ⁻¹ d ∈ B
  let Bin : Finset (Cell μ) := B.filter fun d ↦ τ⁻¹ d ∈ A
  have hAout_ne : Aout.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hA_inv : ∀ d ∈ A, τ⁻¹ d ∈ A := fun d hd ↦ by
      rcases Finset.mem_union.mp
          (supportPermSubgroup_apply_mem hτinv (Finset.mem_union_left B hd)) with h | h
      · exact h
      · have hd_mem : d ∈ Aout := Finset.mem_filter.mpr ⟨hd, h⟩
        rw [hemp] at hd_mem
        exact absurd hd_mem (Finset.notMem_empty d)
    have hAimg : A.image (τ⁻¹ : Perm (Cell μ)) = A := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr hA_inv)
      (by rw [Finset.card_image_of_injective _ (τ⁻¹ : Perm (Cell μ)).injective])
    have hA_maps : ∀ a ∈ A, τ a ∈ A := fun a ha ↦ by
      rw [← hAimg, Finset.mem_image] at ha
      obtain ⟨d, hd, hda⟩ := ha
      have hτa : τ a = d := by rw [← hda]; simp
      exact hτa ▸ hd
    have hB_maps : ∀ b ∈ B, τ b ∈ B := fun b hb ↦ by
      rcases Finset.mem_union.mp
          (supportPermSubgroup_apply_mem hτ (Finset.mem_union_right A hb)) with h | h
      · have hτinv_in : τ⁻¹ (τ b) ∈ A := hA_inv (τ b) h
        have hbA : b ∈ A := by simpa using hτinv_in
        exact absurd hbA (Finset.disjoint_right.mp hAB hb)
      · exact h
    exact hnot ((mem_prodSupportSubgroup_iff_mapsTo hAB).mpr
      ⟨hA_maps, hB_maps, mem_supportPermSubgroup.mp hτ⟩)
  let m : ι := (Aout.image t).max' (hAout_ne.image t)
  have hm_mem : m ∈ Aout.image t := Finset.max'_mem _ _
  have hBin_zero : ∀ m' : ι, m ≤ m' → (Bin.filter fun d ↦ t d = m').card = 0 := by
    intro m' hm'
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb htb
    obtain ⟨a, ha, hta⟩ := Finset.mem_image.mp hm_mem
    have hlt_ba : t b < t a := hlt a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    exact absurd (hta ▸ htb ▸ hlt_ba) (not_lt_of_ge hm')
  have hAout_zero : ∀ m' : ι, m < m' → (Aout.filter fun d ↦ t d = m').card = 0 := by
    intro m' hm'
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hta
    have hle : t a ≤ m := Finset.le_max' _ (t a) (Finset.mem_image_of_mem t ha)
    exact absurd (hta ▸ hm') (not_lt_of_ge hle)
  have hAout_pos : 0 < (Aout.filter fun d ↦ t d = m).card := by
    obtain ⟨a, ha, hta⟩ := Finset.mem_image.mp hm_mem
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hta⟩⟩
  have hcol_j : ∀ m' : ι,
      (colMultiset (placeAct t τ) j).count m' + (Aout.filter fun d ↦ t d = m').card =
        (colMultiset t j).count m' + (Bin.filter fun d ↦ t d = m').card := fun m' ↦ by
    rw [colMultiset_count_eq_card_filter, colMultiset_count_eq_card_filter]
    exact card_filter_placeAct_sub t hAB hA ((colBoxes_disjoint hjj'.ne).mono_right hB) hτ m'
  have hcol_j' : ∀ m' : ι,
      (colMultiset (placeAct t τ) j').count m' + (Bin.filter fun d ↦ t d = m').card =
        (colMultiset t j').count m' + (Aout.filter fun d ↦ t d = m').card := fun m' ↦ by
    rw [colMultiset_count_eq_card_filter, colMultiset_count_eq_card_filter]
    have hτ' : τ ∈ supportPermSubgroup (B ∪ A) := by rwa [Finset.union_comm]
    exact card_filter_placeAct_sub t hAB.symm hB ((colBoxes_disjoint hjj'.ne.symm).mono_right hA)
      hτ' m'
  have hcol_other : ∀ k : ℕ, k ≠ j → k ≠ j' → colMultiset (placeAct t τ) k = colMultiset t k := by
    intro k hkj hkj'
    rw [colMultiset_def, colMultiset_def]
    refine Multiset.map_congr rfl fun c hc ↦ ?_
    have hc_not_AB : c ∉ A ∪ B := by
      rw [Finset.mem_union, not_or]
      exact ⟨fun hcA ↦ hkj ((mem_colBoxes.mp hc).symm.trans (mem_colBoxes.mp (hA hcA))),
        fun hcB ↦ hkj' ((mem_colBoxes.mp hc).symm.trans (mem_colBoxes.mp (hB hcB)))⟩
    rw [placeAct_apply, mem_supportPermSubgroup.mp hτ c hc_not_AB]
  rw [colLt_iff]
  refine ⟨m, j, ?_, ?_, ?_⟩
  · intro m' hm' k
    by_cases hkj : k = j
    · subst hkj
      have h1 := hcol_j m'
      rw [hAout_zero m' hm', hBin_zero m' (le_of_lt hm')] at h1
      omega
    · by_cases hkj' : k = j'
      · subst hkj'
        have h1 := hcol_j' m'
        rw [hAout_zero m' hm', hBin_zero m' (le_of_lt hm')] at h1
        omega
      · rw [hcol_other k hkj hkj']
  · intro k hkj
    rw [hcol_other k (ne_of_lt hkj) (ne_of_lt (lt_trans hkj hjj'))]
  · have h1 := hcol_j m
    rw [hBin_zero m le_rfl] at h1
    omega

private theorem exists_adjacent_row_descent {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]
    {t : Tableau μ ι} (hnot : ¬ IsRowSemistandard t) :
    ∃ (i j : ℕ) (h1 : (i, j) ∈ μ) (h2 : (i, j + 1) ∈ μ),
      t ⟨(i, j + 1), h2⟩ < t ⟨(i, j), h1⟩ := by
  rw [isRowSemistandard_iff] at hnot
  push Not at hnot
  obtain ⟨c₁, c₂, hrow, hle, hlt⟩ := hnot
  have hcol_lt : c₁.1.2 < c₂.1.2 := lt_of_le_of_ne hle fun heq ↦ by
    have hc : c₁ = c₂ := Subtype.ext (Prod.ext hrow heq)
    exact lt_irrefl _ (hc ▸ hlt)
  by_contra hall
  push Not at hall
  have hmono : ∀ d : ℕ, c₁.1.2 + d ≤ c₂.1.2 →
      ∃ h : (c₁.1.1, c₁.1.2 + d) ∈ μ, t c₁ ≤ t ⟨(c₁.1.1, c₁.1.2 + d), h⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨by simp, le_of_eq (congrArg t (Subtype.ext (Prod.ext rfl (by simp))))⟩
    | succ d ih =>
      intro hd
      obtain ⟨hprev, hle_prev⟩ := ih (Nat.le_of_succ_le hd)
      have hnext : (c₁.1.1, c₁.1.2 + (d + 1)) ∈ μ :=
        μ.up_left_mem (le_of_eq hrow) hd c₂.2
      exact ⟨hnext, le_trans hle_prev (hall c₁.1.1 (c₁.1.2 + d) hprev hnext)⟩
  obtain ⟨hfinal, hle_final⟩ := hmono (c₂.1.2 - c₁.1.2) (by omega)
  have hceq : (⟨(c₁.1.1, c₁.1.2 + (c₂.1.2 - c₁.1.2)), hfinal⟩ : Cell μ) = c₂ :=
    Subtype.ext (Prod.ext hrow (Nat.add_sub_of_le hle))
  exact absurd (hceq ▸ hle_final) (not_le_of_gt hlt)

private theorem exists_snake_garnir_sets {μ : YoungDiagram} {ι : Type*} [LinearOrder ι]
    {t : Tableau μ ι} (ht_col : IsColStandard t) (hnot : ¬ IsRowSemistandard t) :
    ∃ (j : ℕ) (A B : Finset (Cell μ)),
      j + 1 < μ.rowLen 0 ∧ A ⊆ colBoxes μ j ∧ B ⊆ colBoxes μ (j + 1) ∧
      μ.colLen j < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, t b < t a := by
  classical
  obtain ⟨i, j, h1, h2, hdesc⟩ := exists_adjacent_row_descent hnot
  let A : Finset (Cell μ) := (colBoxes μ j).filter fun c ↦ i ≤ c.1.1
  let B : Finset (Cell μ) := (colBoxes μ (j + 1)).filter fun c ↦ c.1.1 ≤ i
  have hj1 : j + 1 < μ.rowLen 0 :=
    lt_of_lt_of_le (mem_iff_lt_rowLen.mp h2) (μ.rowLen_anti 0 i (Nat.zero_le i))
  have hi_col1 : i < μ.colLen (j + 1) := mem_iff_lt_colLen.mp h2
  have hi_col0 : i < μ.colLen j := mem_iff_lt_colLen.mp h1
  have hA_compl : ((colBoxes μ j).filter fun c ↦ ¬ i ≤ c.1.1).card = i := by
    let f : Fin i ↪ Cell μ :=
      ⟨fun r ↦ ⟨(r.1, j), mem_iff_lt_colLen.mpr (lt_trans r.2 hi_col0)⟩,
        fun _ _ h ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).1⟩
    have hmap : ((colBoxes μ j).filter fun c ↦ ¬ i ≤ c.1.1) = Finset.univ.map f := by
      ext ⟨⟨r, c⟩, hrc⟩
      simp only [Finset.mem_filter, mem_colBoxes, not_le, Finset.mem_map, Finset.mem_univ,
        true_and, f]
      refine ⟨fun ⟨hc, hr⟩ ↦ ⟨⟨r, hr⟩, Subtype.ext (Prod.ext rfl hc.symm)⟩, fun ⟨r', hr'⟩ ↦ ?_⟩
      have hpair : r'.1 = r ∧ j = c := Prod.mk.inj (Subtype.ext_iff.mp hr')
      exact ⟨hpair.2.symm, hpair.1 ▸ r'.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hA_card : A.card + i = μ.colLen j := by
    have hsum := Finset.card_filter_add_card_filter_not (s := colBoxes μ j) (fun c ↦ i ≤ c.1.1)
    rw [hA_compl, card_colBoxes] at hsum
    exact hsum
  have hB_card : B.card = i + 1 := by
    let g : Fin (i + 1) ↪ Cell μ :=
      ⟨fun r ↦ ⟨(r.1, j + 1), mem_iff_lt_colLen.mpr (lt_of_le_of_lt (Nat.lt_succ_iff.mp r.2)
          hi_col1)⟩,
        fun _ _ h ↦ Fin.ext (Prod.mk.inj (Subtype.ext_iff.mp h)).1⟩
    have hmap : B = Finset.univ.map g := by
      ext ⟨⟨r, c⟩, hrc⟩
      simp only [B, Finset.mem_filter, mem_colBoxes, Finset.mem_map, Finset.mem_univ, true_and, g]
      refine ⟨fun ⟨hc, hr⟩ ↦ ⟨⟨r, Nat.lt_succ_of_le hr⟩, Subtype.ext (Prod.ext rfl hc.symm)⟩,
        fun ⟨r', hr'⟩ ↦ ?_⟩
      have hpair : r'.1 = r ∧ j + 1 = c := Prod.mk.inj (Subtype.ext_iff.mp hr')
      exact ⟨hpair.2.symm, hpair.1 ▸ Nat.lt_succ_iff.mp r'.2⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨j, A, B, hj1, Finset.filter_subset _ _, Finset.filter_subset _ _, by omega, ?_⟩
  intro a ha b hb
  have ha_col : a.1.2 = j := mem_colBoxes.mp (Finset.mem_filter.mp ha).1
  have ha_row : i ≤ a.1.1 := (Finset.mem_filter.mp ha).2
  have hb_col : b.1.2 = j + 1 := mem_colBoxes.mp (Finset.mem_filter.mp hb).1
  have hb_row : b.1.1 ≤ i := (Finset.mem_filter.mp hb).2
  have hta : t ⟨(i, j), h1⟩ ≤ t a := by
    rcases eq_or_lt_of_le ha_row with heq | hlt
    · exact le_of_eq (congrArg t (Subtype.ext (Prod.ext heq ha_col.symm)))
    · exact le_of_lt (isColStandard_iff.mp ht_col ⟨(i, j), h1⟩ a ha_col.symm hlt)
  have htb : t b ≤ t ⟨(i, j + 1), h2⟩ := by
    rcases eq_or_lt_of_le hb_row with heq | hlt
    · exact le_of_eq (congrArg t (Subtype.ext (Prod.ext heq hb_col)))
    · exact le_of_lt (isColStandard_iff.mp ht_col b ⟨(i, j + 1), h2⟩ hb_col hlt)
  exact lt_of_le_of_lt htb (lt_of_lt_of_le hdesc hta)

end GarnirHelpers

section GarnirRelations

variable {R : Type} [CommRing R] {V ι : Type*} [AddCommGroup V] [Module R V]

/-- The Garnir sum associated with a tableau `t` and a finite permutation set `S`. -/
noncomputable def garnirRel (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (S : Finset (Perm (Cell μ))) : ExtPowerSpace R μ V :=
  ∑ τ ∈ S, (Perm.sign τ : ℤ) • colTabloid b (placeAct t τ)

/-- Definitional equation for `garnirRel`. -/
theorem garnirRel_def (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (S : Finset (Perm (Cell μ))) :
    garnirRel b t S = ∑ τ ∈ S, (Perm.sign τ : ℤ) • colTabloid b (placeAct t τ) := by
  rfl

/-- For subsets `A, B` of distinct columns, `garnirRel b t S` is independent of the choice of
finite left transversal `S` of `prodSupportSubgroup A B` in `supportPermSubgroup (A ∪ B)`. -/
theorem garnirRel_eq_of_isLeftTransversalIn (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {j j' : ℕ} (hj : j ≠ j') {A B : Finset (Cell μ)}
    (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j')
    {S₁ S₂ : Finset (Perm (Cell μ))}
    (hS₁ : IsLeftTransversalIn (prodSupportSubgroup A B) (supportPermSubgroup (A ∪ B))
      (S₁ : Set _))
    (hS₂ : IsLeftTransversalIn (prodSupportSubgroup A B) (supportPermSubgroup (A ∪ B))
      (S₂ : Set _)) :
    garnirRel b t S₁ = garnirRel b t S₂ := by
  refine sum_leftTransversal_eq_of_right_inv hS₁ hS₂ fun τ _ σ hσ ↦ ?_
  have hσ_cpp : σ ∈ CPP μ := prodSupportSubgroup_le_CPP hj hA hB hσ
  rw [← placeAct_mul, colTabloid_placeAct_of_mem_CPP b (placeAct t τ) hσ_cpp, map_mul,
    Units.val_mul, mul_smul, sign_mul_sign_zsmul]

/-- The canonical Garnir relation `R_{(t, A, B)}` in `ExtPowerSpace R μ V`. -/
noncomputable def garnirRelation (b : Module.Basis ι R V) {μ : YoungDiagram} (t : Tableau μ ι)
    (A B : Finset (Cell μ)) : ExtPowerSpace R μ V :=
  garnirRel b t
    (isLeftTransversalIn_finset (prodSupportSubgroup A B) (supportPermSubgroup (A ∪ B))).choose

/-- `garnirRelation b t A B` equals `∑ τ ∈ S, sign(τ) • [t · τ]` for any finite left transversal
`S` of `prodSupportSubgroup A B` in `supportPermSubgroup (A ∪ B)`. -/
theorem garnirRelation_eq_sum_leftTransversal (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {j j' : ℕ} (hj : j ≠ j') {A B : Finset (Cell μ)}
    (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j')
    {S : Finset (Perm (Cell μ))}
    (hS : IsLeftTransversalIn (prodSupportSubgroup A B) (supportPermSubgroup (A ∪ B))
      (S : Set _)) :
    garnirRelation b t A B = ∑ τ ∈ S, (Perm.sign τ : ℤ) • colTabloid b (placeAct t τ) :=
  garnirRel_eq_of_isLeftTransversalIn b t hj hA hB
    (isLeftTransversalIn_finset (prodSupportSubgroup A B) (supportPermSubgroup (A ∪ B))).choose_spec
    hS

/-- The `R`-submodule `GR^μ(V) ⊆ ExtPowerSpace R μ V` spanned by the Garnir relations. -/
noncomputable def garnirSubmodule (b : Module.Basis ι R V) (μ : YoungDiagram) :
    Submodule R (ExtPowerSpace R μ V) :=
  Submodule.span R
    { x | ∃ (t : Tableau μ ι) (j j' : ℕ) (A B : Finset (Cell μ)),
      j < j' ∧ j' < μ.rowLen 0 ∧ A ⊆ colBoxes μ j ∧ B ⊆ colBoxes μ j' ∧
      μ.colLen j < A.card + B.card ∧ x = garnirRelation b t A B }

/-- Definitional equation for `garnirSubmodule`. -/
theorem garnirSubmodule_def (b : Module.Basis ι R V) (μ : YoungDiagram) :
    garnirSubmodule b μ = Submodule.span R
      { x | ∃ (t : Tableau μ ι) (j j' : ℕ) (A B : Finset (Cell μ)),
        j < j' ∧ j' < μ.rowLen 0 ∧ A ⊆ colBoxes μ j ∧ B ⊆ colBoxes μ j' ∧
        μ.colLen j < A.card + B.card ∧ x = garnirRelation b t A B } := by
  rfl

/-- Every valid Garnir relation lies in `garnirSubmodule b μ`. -/
theorem garnirRelation_mem_garnirSubmodule (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {j j' : ℕ} (hjj' : j < j') (hj' : j' < μ.rowLen 0)
    {A B : Finset (Cell μ)} (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j')
    (hcard : μ.colLen j < A.card + B.card) :
    garnirRelation b t A B ∈ garnirSubmodule b μ :=
  Submodule.subset_span ⟨t, j, j', A, B, hjj', hj', hA, hB, hcard, rfl⟩

/-- Every Garnir relation lies in the kernel of `polytabloidMap R μ V`, over any commutative
ring `R`. -/
theorem polytabloidMap_garnirRelation_eq_zero (b : Module.Basis ι R V) {μ : YoungDiagram}
    (t : Tableau μ ι) {j j' : ℕ} (hjj' : j < j') {A B : Finset (Cell μ)}
    (hA : A ⊆ colBoxes μ j) (hB : B ⊆ colBoxes μ j')
    (hcard : μ.colLen j < A.card + B.card) :
    polytabloidMap R μ V (garnirRelation b t A B) = 0 := by
  classical
  let P : Subgroup (Perm (Cell μ)) := prodSupportSubgroup A B
  let H : Subgroup (Perm (Cell μ)) := supportPermSubgroup (A ∪ B)
  have hPH : P ≤ H := prodSupportSubgroup_le_union A B
  have hPCPP : P ≤ CPP μ := prodSupportSubgroup_le_CPP hjj'.ne hA hB
  obtain ⟨S, hS⟩ := isLeftTransversalIn_finset P H
  obtain ⟨T, hT⟩ := isRightTransversalIn_finset P (CPP μ)
  rw [garnirRelation_eq_sum_leftTransversal b t hjj'.ne hA hB hS, map_sum]
  have hterm : ∀ τ ∈ S,
      polytabloidMap R μ V ((Perm.sign τ : ℤ) • colTabloid b (placeAct t τ)) =
        ∑ σ : CPP μ, (Perm.sign (τ * σ.1) : ℤ) • rowTabloid b (placeAct t (τ * σ.1)) := by
    intro τ _
    rw [map_zsmul, polytabloidMap_colTabloid, polytabloid_def, ← Int.cast_smul_eq_zsmul R,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Int.cast_smul_eq_zsmul R, smul_smul, ← Units.val_mul, ← map_mul, placeAct_mul]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∀ τ ∈ S,
      ∑ σ : CPP μ, (Perm.sign (τ * σ.1) : ℤ) • rowTabloid b (placeAct t (τ * σ.1)) =
        ∑ p : P, ∑ ρ ∈ T,
          (Perm.sign (τ * (p.1 * ρ)) : ℤ) • rowTabloid b (placeAct t (τ * (p.1 * ρ))) :=
    fun τ _ ↦ sum_subgroup_eq_sum_rightTransversal hPCPP hT
      (fun σ ↦ (Perm.sign (τ * σ) : ℤ) • rowTabloid b (placeAct t (τ * σ)))
  rw [Finset.sum_congr rfl hsplit]
  have hswap_sum : ∑ τ ∈ S, ∑ p : P, ∑ ρ ∈ T,
        (Perm.sign (τ * (p.1 * ρ)) : ℤ) • rowTabloid b (placeAct t (τ * (p.1 * ρ))) =
      ∑ ρ ∈ T, ∑ τ ∈ S, ∑ p : P,
        (Perm.sign ((τ * p.1) * ρ) : ℤ) • rowTabloid b (placeAct t ((τ * p.1) * ρ)) := by
    conv_lhs => arg 2; ext τ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun τ _ ↦
      Finset.sum_congr rfl fun p _ ↦ by rw [mul_assoc]
  rw [hswap_sum]
  refine Finset.sum_eq_zero fun ρ hρT ↦ ?_
  have hρ : ρ ∈ CPP μ := hT.subset hρT
  rw [← sum_subgroup_eq_sum_leftTransversal hPH hS
    (fun π ↦ (Perm.sign (π * ρ) : ℤ) • rowTabloid b (placeAct t (π * ρ)))]
  have hAB : Disjoint A B := (colBoxes_disjoint hjj'.ne).mono hA hB
  have hmaps : ∀ c ∈ A ∪ B, (ρ⁻¹ c).1.1 ∈ Finset.range (μ.colLen j) := by
    intro c hc
    rw [Finset.mem_range]
    have hρinv : ρ⁻¹ ∈ CPP μ := (CPP μ).inv_mem hρ
    rcases Finset.mem_union.mp hc with hcA | hcB
    · have hcol : (ρ⁻¹ c).1.2 = j := (mem_CPP.mp hρinv c).trans (mem_colBoxes.mp (hA hcA))
      exact hcol ▸ mem_iff_lt_colLen.mp (ρ⁻¹ c).2
    · have hcol : (ρ⁻¹ c).1.2 = j' := (mem_CPP.mp hρinv c).trans (mem_colBoxes.mp (hB hcB))
      exact lt_of_lt_of_le (hcol ▸ mem_iff_lt_colLen.mp (ρ⁻¹ c).2)
        (μ.colLen_anti j j' (le_of_lt hjj'))
  have hlt_card : (Finset.range (μ.colLen j)).card < (A ∪ B).card := by
    rw [Finset.card_range, Finset.card_union_of_disjoint hAB]
    exact hcard
  obtain ⟨x, hx, y, hy, hxy, hrow⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps
  let ω : Perm (Cell μ) := Equiv.swap x y
  have hωH : ω ∈ H := mem_supportPermSubgroup.mpr fun c hc ↦
    Equiv.swap_apply_of_ne_of_ne (fun hcx ↦ hc (hcx ▸ hx)) (fun hcy ↦ hc (hcy ▸ hy))
  have hωsign : Perm.sign ω = -1 := Perm.sign_swap hxy
  have hconj_rpp : ρ⁻¹ * ω * ρ ∈ RPP μ := by
    rw [mem_RPP]
    intro c
    have hcalc : (ρ⁻¹ * ω * ρ) c = Equiv.swap (ρ⁻¹ x) (ρ⁻¹ y) c := by
      change ρ⁻¹ (Equiv.swap x y (ρ c)) = Equiv.swap (ρ⁻¹ x) (ρ⁻¹ y) c
      by_cases h1 : c = ρ⁻¹ x
      · subst h1; simp
      · by_cases h2 : c = ρ⁻¹ y
        · subst h2; simp
        · have h1' : ρ c ≠ x := fun h ↦ h1 (by rw [← h]; simp)
          have h2' : ρ c ≠ y := fun h ↦ h2 (by rw [← h]; simp)
          rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp
    rw [hcalc]
    by_cases h1 : c = ρ⁻¹ x
    · subst h1; rw [Equiv.swap_apply_left]; exact hrow.symm
    · by_cases h2 : c = ρ⁻¹ y
      · subst h2; rw [Equiv.swap_apply_right]; exact hrow
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hfactor : ∑ π : H, (Perm.sign (π.1 * ρ) : ℤ) • rowTabloid b (placeAct t (π.1 * ρ)) =
      (Perm.sign ρ : ℤ) •
        ∑ π : H, (Perm.sign π.1 : ℤ) • rowTabloid b (placeAct t (π.1 * ρ)) := by
    rw [← Int.cast_smul_eq_zsmul R, Finset.smul_sum]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Int.cast_smul_eq_zsmul R, smul_smul, map_mul, Units.val_mul, mul_comm]
  rw [hfactor]
  suffices hzero : ∑ π : H, (Perm.sign π.1 : ℤ) • rowTabloid b (placeAct t (π.1 * ρ)) = 0 by
    rw [hzero, zsmul_zero]
  refine sum_sign_smul_eq_zero_of_swap H (fun π ↦ rowTabloid b (placeAct t (π.1 * ρ))) hωH
    hωsign fun π ↦ ?_
  have hmul : (π * ⟨ω, hωH⟩).1 * ρ = (π.1 * ρ) * (ρ⁻¹ * ω * ρ) := by
    change π.1 * ω * ρ = (π.1 * ρ) * (ρ⁻¹ * ω * ρ)
    group
  rw [hmul, ← placeAct_mul, rowTabloid_placeAct_of_mem_RPP b (placeAct t (π.1 * ρ)) hconj_rpp]

/-- Every Garnir relation submodule is contained in the kernel of `polytabloidMap`. -/
theorem garnirSubmodule_le_ker_polytabloidMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    garnirSubmodule b μ ≤ LinearMap.ker (polytabloidMap R μ V) := by
  rw [garnirSubmodule_def, Submodule.span_le]
  rintro x ⟨t, j, j', A, B, hjj', _, hA, hB, hcard, rfl⟩
  exact polytabloidMap_garnirRelation_eq_zero b t hjj' hA hB hcard

/-- The coordinate of `polytabloid b t.1` at `rowSort t.1` in `rowTabloidBasis b μ` is `1`. -/
theorem rowTabloidBasis_repr_polytabloid_self [LinearOrder ι] (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : CSYT μ ι) :
    (rowTabloidBasis b μ).repr (polytabloid b t.1) (rowSort t.1) = 1 := by
  rw [polytabloid_def, map_sum, Finset.sum_apply']
  have hterm : ∀ σ : CPP μ,
      (rowTabloidBasis b μ).repr ((Perm.sign σ.1 : ℤ) • rowTabloid b (placeAct t.1 σ.1))
        (rowSort t.1) =
        (Perm.sign σ.1 : ℤ) •
          Finsupp.single (rowSort (placeAct t.1 σ.1)) (1 : R) (rowSort t.1) := by
    intro σ
    rw [map_zsmul, Finsupp.smul_apply, rowTabloid_eq_rowTabloidBasis_rowSort,
      Module.Basis.repr_self]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (1 : CPP μ)]
  · simp
  · intro σ _ hne
    have hneq : rowSort (placeAct t.1 σ.1) ≠ rowSort t.1 := fun heq ↦ by
      have hrow : RowEquiv t.1 (placeAct t.1 σ.1) :=
        rowEquiv_trans (rowEquiv_rowSort t.1)
          (heq ▸ rowEquiv_symm (rowEquiv_rowSort (placeAct t.1 σ.1)))
      exact hne (Subtype.ext ((rowEquiv_placeAct_iff_eq_one t.2 σ.2).mp hrow))
    rw [Finsupp.single_eq_of_ne hneq.symm, zsmul_zero]
  · intro h
    exact absurd (Finset.mem_univ 1) h

/-- For a column standard tableau `t` and a row semistandard tableau `u` strictly below `t`
in `RowLt`, the `u`-coordinate of `polytabloid b t.1` in `rowTabloidBasis b μ` vanishes. -/
theorem rowTabloidBasis_repr_polytabloid_of_rowLt [LinearOrder ι] (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : CSYT μ ι) {u : RSSYT μ ι} (hu : RowLt u.1 t.1) :
    (rowTabloidBasis b μ).repr (polytabloid b t.1) u = 0 := by
  rw [polytabloid_def, map_sum, Finset.sum_apply']
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  rw [map_zsmul, Finsupp.smul_apply, rowTabloid_eq_rowTabloidBasis_rowSort,
    Module.Basis.repr_self]
  have hneq : rowSort (placeAct t.1 σ.1) ≠ u := fun heq ↦ by
    have hrow : RowEquiv (placeAct t.1 σ.1) u.1 := heq ▸ rowEquiv_rowSort (placeAct t.1 σ.1)
    rcases rowLe_iff.mp (rowLe_placeAct_of_isColStandard t.2 σ.2) with hlt | hteq
    · exact rowLt_asymm hu ((rowLt_congr (rowEquiv_refl t.1) hrow).mp hlt)
    · exact rowLt_irrefl t.1 ((rowLt_congr (rowEquiv_trans hteq hrow) (rowEquiv_refl t.1)).mpr hu)
  rw [Finsupp.single_eq_of_ne hneq.symm, zsmul_zero]

/-- The semistandard polytabloids `{ polytabloid b s.1 | s : SSYT μ ι }` are `R`-linearly
independent in `SymPowerSpace R μ V`. -/
theorem linearIndependent_polytabloid_ssyt [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    LinearIndependent R (fun s : SSYT μ ι ↦ polytabloid b s.1) := by
  classical
  rw [linearIndependent_iff']
  intro S c hsum
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁S, hs₁ne⟩ := hnot
  let T : Finset (SSYT μ ι) := S.filter fun s ↦ c s ≠ 0
  have hT : T.Nonempty := ⟨s₁, Finset.mem_filter.mpr ⟨hs₁S, hs₁ne⟩⟩
  obtain ⟨s₀, hs₀T, hmin⟩ := exists_rowLt_min_ssyt hT
  have hs₀S : s₀ ∈ S := (Finset.mem_filter.mp hs₀T).1
  have hs₀ne : c s₀ ≠ 0 := (Finset.mem_filter.mp hs₀T).2
  have hcoord := congrArg (fun x ↦ (rowTabloidBasis b μ).repr x (rowSort s₀.1)) hsum
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, map_sum, Finset.sum_apply'] at hcoord
  have heval : ∑ s ∈ S,
        (rowTabloidBasis b μ).repr (c s • polytabloid b s.1) (rowSort s₀.1) = c s₀ := by
    rw [Finset.sum_eq_single s₀]
    · rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        rowTabloidBasis_repr_polytabloid_self b ⟨s₀.1, (isSemistandard_iff.mp s₀.2).2⟩, mul_one]
    · intro s hsS hne
      rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hcs : c s = 0
      · rw [hcs, zero_mul]
      · have hsT : s ∈ T := Finset.mem_filter.mpr ⟨hsS, hcs⟩
        have hlt : RowLt (rowSort s₀.1).1 s.1 :=
          (rowLt_congr (rowEquiv_rowSort s₀.1) (rowEquiv_refl s.1)).mp (hmin s hsT hne)
        rw [rowTabloidBasis_repr_polytabloid_of_rowLt b ⟨s.1, (isSemistandard_iff.mp s.2).2⟩ hlt,
          mul_zero]
    · intro h
      exact absurd hs₀S h
  rw [heval] at hcoord
  exact hs₀ne hcoord

/-- Straightening modulo Garnir relations: every column tabloid `colTabloid b t` lies in the
sum of the span of semistandard column tabloids and `garnirSubmodule b μ`. -/
theorem colTabloid_mem_span_ssyt_sup_garnir [LinearOrder ι] (b : Module.Basis ι R V)
    {μ : YoungDiagram} (t : Tableau μ ι) :
    colTabloid b t ∈
      Submodule.span R (Set.range fun s : SSYT μ ι ↦ colTabloid b s.1) ⊔
        garnirSubmodule b μ := by
  classical
  let M : Submodule R (ExtPowerSpace R μ V) :=
    Submodule.span R (Set.range fun s : SSYT μ ι ↦ colTabloid b s.1) ⊔ garnirSubmodule b μ
  let entries : Finset ι := Finset.univ.image t
  let X : Type _ := { u : Tableau μ ι // ∀ c : Cell μ, u c ∈ entries }
  have hXfin : Finite X := by
    refine Finite.of_injective (fun u : X ↦ fun c : Cell μ ↦ (⟨u.1 c, u.2 c⟩ : entries)) ?_
    intro u₁ u₂ heq
    exact Subtype.ext (funext fun c ↦ congrArg Subtype.val (congrFun heq c))
  have hwf : WellFounded (fun u v : X ↦ ColLt u.1 v.1) := by
    have : IsTrans X (fun u v : X ↦ ColLt u.1 v.1) := ⟨fun _ _ _ ↦ colLt_trans⟩
    have : Std.Irrefl (fun u v : X ↦ ColLt u.1 v.1) := ⟨fun u ↦ colLt_irrefl u.1⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  have hmain : ∀ u : X, colTabloid b u.1 ∈ M := by
    intro u
    refine hwf.induction (C := fun u : X ↦ colTabloid b u.1 ∈ M) u fun u ih ↦ ?_
    by_cases hdist : HasDistinctCols u.1
    · let u' : CSYT μ ι := colSort u.1 hdist
      have hu'_mem : ∀ c : Cell μ, u'.1 c ∈ entries := fun c ↦ by
        rw [colSort_eq_placeAct_colSortPerm u.1 hdist, placeAct_apply]
        exact u.2 _
      rw [colTabloid_eq_sign_smul_colSort b u.1 hdist, ← Int.cast_smul_eq_zsmul R]
      refine Submodule.smul_mem M _ ?_
      by_cases hrow : IsRowSemistandard u'.1
      · exact Submodule.mem_sup_left
          (Submodule.subset_span ⟨⟨u'.1, isSemistandard_iff.mpr ⟨hrow, u'.2⟩⟩, rfl⟩)
      · obtain ⟨j, A, B, hj1, hA, hB, hcard, hlt⟩ := exists_snake_garnir_sets u'.2 hrow
        let P : Subgroup (Perm (Cell μ)) := prodSupportSubgroup A B
        let H : Subgroup (Perm (Cell μ)) := supportPermSubgroup (A ∪ B)
        obtain ⟨S, hS⟩ := isLeftTransversalIn_finset P H
        obtain ⟨τ₀, ⟨hτ₀S, hτ₀P⟩, _⟩ := hS.existsUnique (one_mem H)
        have hτ₀_in_P : τ₀ ∈ P := by
          have h : τ₀⁻¹ ∈ P := by simpa using hτ₀P
          simpa using P.inv_mem h
        have hgar_mem : garnirRelation b u'.1 A B ∈ M :=
          Submodule.mem_sup_right
            (garnirRelation_mem_garnirSubmodule b u'.1 (Nat.lt_succ_self j) hj1 hA hB hcard)
        have hgar_eq : garnirRelation b u'.1 A B =
            colTabloid b u'.1 +
              ∑ τ ∈ S.erase τ₀, (Perm.sign τ : ℤ) • colTabloid b (placeAct u'.1 τ) := by
          rw [garnirRelation_eq_sum_leftTransversal b u'.1 (Nat.ne_of_lt (Nat.lt_succ_self j))
            hA hB hS, ← Finset.add_sum_erase _ _ hτ₀S]
          congr 1
          have hτ₀_cpp : τ₀ ∈ CPP μ :=
            prodSupportSubgroup_le_CPP (Nat.ne_of_lt (Nat.lt_succ_self j)) hA hB hτ₀_in_P
          rw [colTabloid_placeAct_of_mem_CPP b u'.1 hτ₀_cpp, sign_mul_sign_zsmul]
        have hrest_mem :
            ∑ τ ∈ S.erase τ₀, (Perm.sign τ : ℤ) • colTabloid b (placeAct u'.1 τ) ∈ M := by
          refine Submodule.sum_mem M fun τ hτ ↦ ?_
          rw [← Int.cast_smul_eq_zsmul R]
          refine Submodule.smul_mem M _ ?_
          have hτS : τ ∈ S := Finset.mem_of_mem_erase hτ
          have hτne : τ ≠ τ₀ := Finset.ne_of_mem_erase hτ
          have hτnotP : τ ∉ P := fun hτP ↦
            hτne (hS.eq_of_inv_mul_mem hτS hτ₀S (P.mul_mem (P.inv_mem hτP) hτ₀_in_P))
          have hcol_lt' : ColLt (placeAct u'.1 τ) u'.1 :=
            colLt_placeAct_of_snake u'.1 (Nat.lt_succ_self j) hA hB hlt (hS.subset hτS) hτnotP
          have hcol_lt : ColLt (placeAct u'.1 τ) u.1 :=
            (colLt_congr (colEquiv_refl _) (colEquiv_symm (colEquiv_colSort u.1 hdist))).mp hcol_lt'
          exact ih ⟨placeAct u'.1 τ, fun c ↦ by rw [placeAct_apply]; exact hu'_mem (τ c)⟩ hcol_lt
        have heq : colTabloid b u'.1 =
            garnirRelation b u'.1 A B -
              ∑ τ ∈ S.erase τ₀, (Perm.sign τ : ℤ) • colTabloid b (placeAct u'.1 τ) :=
          eq_sub_of_add_eq hgar_eq.symm
        rw [heq]
        exact Submodule.sub_mem M hgar_mem hrest_mem
    · rw [colTabloid_eq_zero_of_not_hasDistinctCols b u.1 hdist]
      exact Submodule.zero_mem M
  exact hmain ⟨t, fun c ↦ Finset.mem_image_of_mem t (Finset.mem_univ c)⟩

private theorem span_ssyt_sup_garnir_eq_top [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    Submodule.span R (Set.range fun s : SSYT μ ι ↦ colTabloid b s.1) ⊔
      garnirSubmodule b μ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, rfl⟩ := toExtPower_surjective R μ V x
  have hz : z ∈ Submodule.span R (Set.range (tableauTensorBasis b μ)) := by
    rw [(tableauTensorBasis b μ).span_eq]; trivial
  have hx : toExtPower R μ V z ∈
      Submodule.map (toExtPower R μ V)
        (Submodule.span R (Set.range (tableauTensorBasis b μ))) :=
    Submodule.mem_map_of_mem hz
  rw [Submodule.map_span, ← Set.range_comp] at hx
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨t, rfl⟩
  simpa [Function.comp_apply, tableauTensorBasis_apply, ← colTabloid_def] using
    colTabloid_mem_span_ssyt_sup_garnir b t

private theorem garnirSubmodule_eq_ker_polytabloidMap_of_linearOrder [LinearOrder ι]
    (b : Module.Basis ι R V) (μ : YoungDiagram) :
    garnirSubmodule b μ = LinearMap.ker (polytabloidMap R μ V) := by
  refine le_antisymm (garnirSubmodule_le_ker_polytabloidMap b μ) fun x hx ↦ ?_
  have hmem : x ∈ Submodule.span R (Set.range fun s : SSYT μ ι ↦ colTabloid b s.1) ⊔
      garnirSubmodule b μ := by
    rw [span_ssyt_sup_garnir_eq_top b μ]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
  have hz_ker : polytabloidMap R μ V z = 0 := garnirSubmodule_le_ker_polytabloidMap b μ hz
  have hy_ker : polytabloidMap R μ V y = 0 := by
    have hxz : polytabloidMap R μ V (y + z) = 0 := hx
    rwa [map_add, hz_ker, add_zero] at hxz
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have hlin : (c.sum fun s r ↦ r • polytabloid b s.1) = 0 := by
    rw [← hy_ker, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, polytabloidMap_colTabloid]
  have hc0 : c = 0 :=
    (linearIndependent_iff.mp (linearIndependent_polytabloid_ssyt b μ)) c
      (by simpa [Finsupp.linearCombination_apply] using hlin)
  simpa [hc0] using hz

/-- The Garnir relation submodule `GR^μ(V)` equals `ker (polytabloidMap R μ V)` for every
basis `b` of `V` (in particular, `garnirSubmodule b μ` is independent of the choice of basis). -/
theorem garnirSubmodule_eq_ker_polytabloidMap (b : Module.Basis ι R V) (μ : YoungDiagram) :
    garnirSubmodule b μ = LinearMap.ker (polytabloidMap R μ V) := by
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  exact garnirSubmodule_eq_ker_polytabloidMap_of_linearOrder b μ

private theorem polytabloid_basis_data [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) :
    LinearIndependent R
      (fun s : SSYT μ ι ↦
        (⟨polytabloid b s.1, polytabloid_mem_polytabSubmodule b s.1⟩ : polytabSubmodule R μ V)) ∧
      ⊤ ≤ Submodule.span R
        (Set.range fun s : SSYT μ ι ↦
          (⟨polytabloid b s.1, polytabloid_mem_polytabSubmodule b s.1⟩ :
            polytabSubmodule R μ V)) := by
  refine ⟨?_, ?_⟩
  · exact LinearIndependent.of_comp (polytabSubmodule R μ V).subtype
      (linearIndependent_polytabloid_ssyt b μ)
  · intro w _
    obtain ⟨x, hx⟩ := w.2
    have hmem : x ∈ Submodule.span R (Set.range fun s : SSYT μ ι ↦ colTabloid b s.1) ⊔
        garnirSubmodule b μ := by
      rw [span_ssyt_sup_garnir_eq_top b μ]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    have hz_ker : polytabloidMap R μ V z = 0 := garnirSubmodule_le_ker_polytabloidMap b μ hz
    have hw_eq : w = c.sum fun s r ↦
        r • (⟨polytabloid b s.1, polytabloid_mem_polytabSubmodule b s.1⟩ :
          polytabSubmodule R μ V) := by
      apply Subtype.ext
      rw [← hx, map_add, hz_ker, add_zero, Finsupp.sum, map_sum, Finsupp.sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_smul, polytabloidMap_colTabloid]
      rfl
    rw [hw_eq]
    exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩

/-- The semistandard polytabloid `R`-basis of `polytabSubmodule R μ V`. -/
noncomputable def polytabloidBasis [LinearOrder ι] (b : Module.Basis ι R V) (μ : YoungDiagram) :
    Module.Basis (SSYT μ ι) R (polytabSubmodule R μ V) :=
  Module.Basis.mk (polytabloid_basis_data b μ).1 (polytabloid_basis_data b μ).2

/-- Evaluation of `polytabloidBasis` on a semistandard tableau, coerced to
`SymPowerSpace R μ V`. -/
@[simp] theorem coe_polytabloidBasis_apply [LinearOrder ι] (b : Module.Basis ι R V)
    (μ : YoungDiagram) (s : SSYT μ ι) :
    ((polytabloidBasis b μ s : polytabSubmodule R μ V) : SymPowerSpace R μ V) =
      polytabloid b s.1 := by
  rw [polytabloidBasis, Module.Basis.mk_apply]

end GarnirRelations

section GarnirRep

variable {R : Type} [CommRing R] {G V : Type*} [Group G] [AddCommGroup V] [Module R V]

/-- The basis-independent Garnir subrepresentation `GR^μ(V) = ker e` of `extPowerRep ρ μ`. -/
@[expose] noncomputable def garnirSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    Subrepresentation (extPowerRep ρ μ) where
  toSubmodule := LinearMap.ker (polytabloidMap R μ V)
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    have h := LinearMap.congr_fun ((polytabloidMapIntertwining ρ μ).isIntertwining' g) v
    simp only [LinearMap.comp_apply, polytabloidMapIntertwining_toLinearMap, hv, map_zero] at h
    exact h

/-- Underlying submodule of `garnirSubrep`. -/
@[simp] theorem toSubmodule_garnirSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    (garnirSubrep ρ μ).toSubmodule = LinearMap.ker (polytabloidMap R μ V) := by
  rfl

/-- Membership criterion for `garnirSubrep`. -/
@[simp] theorem mem_garnirSubrep (ρ : Representation R G V) (μ : YoungDiagram)
    {x : ExtPowerSpace R μ V} :
    x ∈ garnirSubrep ρ μ ↔ polytabloidMap R μ V x = 0 :=
  Iff.rfl

/-- `garnirSubrep ρ μ` coincides with the kernel of `polytabloidMapIntertwining ρ μ`. -/
theorem garnirSubrep_eq_ker (ρ : Representation R G V) (μ : YoungDiagram) :
    garnirSubrep ρ μ = (polytabloidMapIntertwining ρ μ).ker :=
  Subrepresentation.ext (by
    rw [toSubmodule_garnirSubrep, IntertwiningMap.ker_toSubmodule,
      polytabloidMapIntertwining_toLinearMap])

/-- `garnirSubrep ρ μ` coincides with the kernel of `polytabloidSurj ρ μ`. -/
theorem ker_polytabloidSurj_eq_garnirSubrep (ρ : Representation R G V) (μ : YoungDiagram) :
    (polytabloidSurj ρ μ).ker = garnirSubrep ρ μ :=
  Subrepresentation.ext (ker_polytabloidSurj ρ μ)

/-- For any basis `b` of `V`, the underlying submodule of `garnirSubrep ρ μ` equals the
Garnir relation submodule `garnirSubmodule b μ`. -/
theorem toSubmodule_garnirSubrep_eq_garnirSubmodule {ι : Type*} (ρ : Representation R G V)
    (b : Module.Basis ι R V) (μ : YoungDiagram) :
    (garnirSubrep ρ μ).toSubmodule = garnirSubmodule b μ :=
  (garnirSubmodule_eq_ker_polytabloidMap b μ).symm

/-- The canonical isomorphism `⋀^{μ'} V / GR^μ(V) ≅ polytab^μ(V)` of `G`-representations. -/
noncomputable def extQuotGarnirEquivPolytab (ρ : Representation R G V) (μ : YoungDiagram) :
    (Subrepresentation.quotient (garnirSubrep ρ μ)).Equiv
      (polytabSubrep ρ μ).toRepresentation :=
  Representation.Equiv.mk (polytabloidMap R μ V).quotKerEquivRange fun g ↦
    LinearMap.ext fun q ↦ Quotient.inductionOn' q fun x ↦ Subtype.ext <| by
      change polytabloidMap R μ V (extPowerRep ρ μ g x) =
        symPowerRep ρ μ g (polytabloidMap R μ V x)
      have h := LinearMap.congr_fun ((polytabloidMapIntertwining ρ μ).isIntertwining' g) x
      simpa only [LinearMap.comp_apply, polytabloidMapIntertwining_toLinearMap] using h

/-- Action of `extQuotGarnirEquivPolytab` on a quotient coset. -/
@[simp] theorem extQuotGarnirEquivPolytab_mk (ρ : Representation R G V) (μ : YoungDiagram)
    (x : ExtPowerSpace R μ V) :
    extQuotGarnirEquivPolytab ρ μ (Submodule.Quotient.mk x) = polytabloidSurj ρ μ x :=
  Subtype.ext (coe_polytabloidSurj ρ μ x).symm

/-- Coerced action of `extQuotGarnirEquivPolytab` on a quotient coset. -/
theorem coe_extQuotGarnirEquivPolytab_mk (ρ : Representation R G V) (μ : YoungDiagram)
    (x : ExtPowerSpace R μ V) :
    ((extQuotGarnirEquivPolytab ρ μ (Submodule.Quotient.mk x) :
      (polytabSubrep ρ μ).toSubmodule) : SymPowerSpace R μ V) = polytabloidMap R μ V x := by
  rfl

end GarnirRep

/-! ### Schur and Weyl endofunctors -/

section Endofunctors

variable {R : Type} [CommRing R] {G V W U : Type*} [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

/-- The Schur endofunctor `∇^μ(ρ)` realized on the polytabloid subrepresentation
`polytab^μ(V)`. -/
noncomputable def schurEndofunctor (ρ : Representation R G V) (μ : YoungDiagram) :
    Representation R G (polytabSubrep ρ μ).toSubmodule :=
  (polytabSubrep ρ μ).toRepresentation

/-- Definitional equation for `schurEndofunctor`. -/
theorem schurEndofunctor_def (ρ : Representation R G V) (μ : YoungDiagram) :
    schurEndofunctor ρ μ = (polytabSubrep ρ μ).toRepresentation := by
  rfl

/-- Coerced group action of `schurEndofunctor`. -/
@[simp] theorem schurEndofunctor_apply_coe (ρ : Representation R G V) (μ : YoungDiagram)
    (g : G) (x : (polytabSubrep ρ μ).toSubmodule) :
    ((schurEndofunctor ρ μ g x : (polytabSubrep ρ μ).toSubmodule) : SymPowerSpace R μ V) =
      symPowerRep ρ μ g x.1 := by
  rfl

private noncomputable def symPowerMapLinear (f : V →ₗ[R] W) (μ : YoungDiagram) :
    SymPowerSpace R μ V →ₗ[R] SymPowerSpace R μ W :=
  PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦ SymmetricPower.map (ι := Fin (μ.rowLen i)) f

private theorem symPowerMapLinear_mapsTo_polytab (f : V →ₗ[R] W) (μ : YoungDiagram) :
    ∀ x ∈ polytabSubmodule R μ V, symPowerMapLinear f μ x ∈ polytabSubmodule R μ W := by
  rintro _ ⟨y, rfl⟩
  refine ⟨PiTensorProduct.map
      (fun j : Fin (μ.rowLen 0) ↦ exteriorPower.map (μ.colLen j) f) y, ?_⟩
  exact LinearMap.congr_fun (polytabloidMap_natural R μ V f) y

/-- Functorial action of `schurEndofunctor` on intertwining maps. -/
noncomputable def schurEndofunctorMap {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (μ : YoungDiagram) :
    (schurEndofunctor ρ μ).IntertwiningMap (schurEndofunctor σ μ) where
  toLinearMap := (symPowerMapLinear f.toLinearMap μ).restrict
    (symPowerMapLinear_mapsTo_polytab f.toLinearMap μ)
  isIntertwining' g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change symPowerMapLinear f.toLinearMap μ (symPowerRep ρ μ g x.1) =
      symPowerRep σ μ g (symPowerMapLinear f.toLinearMap μ x.1)
    have hcomp :
        (symPowerMapLinear f.toLinearMap μ).comp (symPowerRep ρ μ g) =
          (symPowerRep σ μ g).comp (symPowerMapLinear f.toLinearMap μ) := by
      simp only [symPowerMapLinear, symPowerRep_apply, ← PiTensorProduct.map_comp]
      congr 1
      funext i
      rw [← SymmetricPower.map_comp, ← SymmetricPower.map_comp, f.isIntertwining' g]
    exact LinearMap.congr_fun hcomp x.1

/-- Coerced action of `schurEndofunctorMap`. -/
@[simp] theorem schurEndofunctorMap_apply_coe {ρ : Representation R G V}
    {σ : Representation R G W} (f : ρ.IntertwiningMap σ) (μ : YoungDiagram)
    (x : (polytabSubrep ρ μ).toSubmodule) :
    ((schurEndofunctorMap f μ x : (polytabSubrep σ μ).toSubmodule) : SymPowerSpace R μ W) =
      PiTensorProduct.map
        (fun i : Fin (μ.colLen 0) ↦ SymmetricPower.map (ι := Fin (μ.rowLen i)) f.toLinearMap)
        x.1 := by
  rfl

/-- `schurEndofunctorMap` preserves identity intertwining maps. -/
theorem schurEndofunctorMap_id (ρ : Representation R G V) (μ : YoungDiagram) :
    schurEndofunctorMap (IntertwiningMap.id ρ) μ =
      IntertwiningMap.id (schurEndofunctor ρ μ) := by
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  rw [IntertwiningMap.toLinearMap_apply, schurEndofunctorMap_apply_coe,
    IntertwiningMap.toLinearMap_apply, IntertwiningMap.id_apply]
  have hid :
      (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
        SymmetricPower.map (ι := Fin (μ.rowLen i)) (IntertwiningMap.id ρ).toLinearMap) =
        LinearMap.id := by
    simp only [IntertwiningMap.toLinearMap_id, SymmetricPower.map_id, PiTensorProduct.map_id]
  exact LinearMap.congr_fun hid x.1

/-- `schurEndofunctorMap` preserves composition of intertwining maps. -/
theorem schurEndofunctorMap_comp {ρ : Representation R G V} {σ : Representation R G W}
    {τ : Representation R G U} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ)
    (μ : YoungDiagram) :
    schurEndofunctorMap (g.comp f) μ =
      (schurEndofunctorMap g μ).comp (schurEndofunctorMap f μ) := by
  refine IntertwiningMap.ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  simp only [IntertwiningMap.toLinearMap_apply, schurEndofunctorMap_apply_coe,
    IntertwiningMap.comp_toLinearMap, LinearMap.comp_apply]
  have hcomp :
      (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
        SymmetricPower.map (ι := Fin (μ.rowLen i)) (g.toLinearMap.comp f.toLinearMap)) =
        (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
          SymmetricPower.map (ι := Fin (μ.rowLen i)) g.toLinearMap).comp
          (PiTensorProduct.map fun i : Fin (μ.colLen 0) ↦
            SymmetricPower.map (ι := Fin (μ.rowLen i)) f.toLinearMap) := by
    rw [← PiTensorProduct.map_comp]
    congr 1
    funext i
    exact SymmetricPower.map_comp f.toLinearMap g.toLinearMap
  exact LinearMap.congr_fun hcomp x.1

/-- Naturality of `polytabloidSurj` with respect to intertwining maps. -/
theorem schurEndofunctorMap_polytabloidSurj {ρ : Representation R G V}
    {σ : Representation R G W} (f : ρ.IntertwiningMap σ) (μ : YoungDiagram)
    (x : ExtPowerSpace R μ V) :
    schurEndofunctorMap f μ (polytabloidSurj ρ μ x) =
      polytabloidSurj σ μ
        (PiTensorProduct.map
          (fun j : Fin (μ.rowLen 0) ↦ exteriorPower.map (μ.colLen j) f.toLinearMap) x) := by
  apply Subtype.ext
  rw [schurEndofunctorMap_apply_coe, coe_polytabloidSurj, coe_polytabloidSurj]
  exact (LinearMap.congr_fun (polytabloidMap_natural R μ V f.toLinearMap) x).symm

/-- The short exact sequence `0 → GR^μ(V) → ⋀^{μ'} V → polytab^μ(V) → 0`. -/
theorem schur_shortExact (ρ : Representation R G V) (μ : YoungDiagram) :
    Function.Injective (garnirSubrep ρ μ).toSubmodule.subtype ∧
      Function.Exact (garnirSubrep ρ μ).toSubmodule.subtype
        (polytabloidSurj ρ μ).toLinearMap ∧
      Function.Surjective (polytabloidSurj ρ μ) := by
  refine ⟨Submodule.subtype_injective _, fun y ↦ ?_, polytabloidSurj_surjective ρ μ⟩
  simp only [IntertwiningMap.toLinearMap_apply, Subtype.ext_iff, ZeroMemClass.coe_zero,
    coe_polytabloidSurj, Set.mem_range, Submodule.coe_subtype, Subtype.exists]
  exact ⟨fun hy ↦ ⟨y, hy, rfl⟩, fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx⟩

/-- Contravariant dual of an intertwining map. -/
def dualIntertwiningMap {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) : σ.dual.IntertwiningMap ρ.dual where
  toLinearMap := f.toLinearMap.dualMap
  isIntertwining' g := LinearMap.ext fun φ ↦ LinearMap.ext fun v ↦
    congrArg φ (f.isIntertwining (ρ := ρ) (σ := σ) g⁻¹ v).symm

/-- Evaluation of `dualIntertwiningMap`. -/
@[simp] theorem dualIntertwiningMap_apply {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (φ : Module.Dual R W) (v : V) :
    dualIntertwiningMap f φ v = φ (f v) := by
  rfl

/-- `dualIntertwiningMap` preserves identity intertwining maps. -/
theorem dualIntertwiningMap_id (ρ : Representation R G V) :
    dualIntertwiningMap (IntertwiningMap.id ρ) = IntertwiningMap.id ρ.dual := by
  ext φ v
  rfl

/-- `dualIntertwiningMap` reverses composition of intertwining maps. -/
theorem dualIntertwiningMap_comp {ρ : Representation R G V} {σ : Representation R G W}
    {τ : Representation R G U} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ) :
    dualIntertwiningMap (g.comp f) =
      (dualIntertwiningMap f).comp (dualIntertwiningMap g) := by
  ext φ v
  rfl

/-- The Weyl endofunctor `Δ^μ(ρ) = (∇^μ(ρ^∨))^∨`. -/
noncomputable def weylEndofunctor (ρ : Representation R G V) (μ : YoungDiagram) :
    Representation R G (Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule) :=
  (schurEndofunctor ρ.dual μ).dual

/-- Definitional equation for `weylEndofunctor`. -/
theorem weylEndofunctor_def (ρ : Representation R G V) (μ : YoungDiagram) :
    weylEndofunctor ρ μ = (schurEndofunctor ρ.dual μ).dual := by
  rfl

/-- Group action of `weylEndofunctor` evaluated on a linear functional and a polytabloid. -/
@[simp] theorem weylEndofunctor_apply (ρ : Representation R G V) (μ : YoungDiagram)
    (g : G) (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule)
    (x : (polytabSubrep ρ.dual μ).toSubmodule) :
    weylEndofunctor ρ μ g φ x = φ (schurEndofunctor ρ.dual μ g⁻¹ x) := by
  rfl

/-- Covariant functorial action of `weylEndofunctor` on intertwining maps. -/
noncomputable def weylEndofunctorMap {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (μ : YoungDiagram) :
    (weylEndofunctor ρ μ).IntertwiningMap (weylEndofunctor σ μ) where
  toLinearMap := (schurEndofunctorMap (dualIntertwiningMap f) μ).toLinearMap.dualMap
  isIntertwining' g := LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
    change φ (schurEndofunctor ρ.dual μ g⁻¹
        (schurEndofunctorMap (dualIntertwiningMap f) μ x)) =
      φ (schurEndofunctorMap (dualIntertwiningMap f) μ (schurEndofunctor σ.dual μ g⁻¹ x))
    have h := LinearMap.congr_fun
      ((schurEndofunctorMap (dualIntertwiningMap f) μ).isIntertwining' g⁻¹) x
    exact (congrArg φ h).symm

/-- Evaluation of `weylEndofunctorMap`. -/
@[simp] theorem weylEndofunctorMap_apply {ρ : Representation R G V} {σ : Representation R G W}
    (f : ρ.IntertwiningMap σ) (μ : YoungDiagram)
    (φ : Module.Dual R (polytabSubrep ρ.dual μ).toSubmodule)
    (x : (polytabSubrep σ.dual μ).toSubmodule) :
    weylEndofunctorMap f μ φ x = φ (schurEndofunctorMap (dualIntertwiningMap f) μ x) := by
  rfl

/-- `weylEndofunctorMap` preserves identity intertwining maps. -/
theorem weylEndofunctorMap_id (ρ : Representation R G V) (μ : YoungDiagram) :
    weylEndofunctorMap (IntertwiningMap.id ρ) μ =
      IntertwiningMap.id (weylEndofunctor ρ μ) := by
  refine IntertwiningMap.ext (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_)
  change φ (schurEndofunctorMap (dualIntertwiningMap (IntertwiningMap.id ρ)) μ x) = φ x
  rw [dualIntertwiningMap_id, schurEndofunctorMap_id, IntertwiningMap.id_apply]

/-- `weylEndofunctorMap` preserves composition of intertwining maps. -/
theorem weylEndofunctorMap_comp {ρ : Representation R G V} {σ : Representation R G W}
    {τ : Representation R G U} (g : σ.IntertwiningMap τ) (f : ρ.IntertwiningMap σ)
    (μ : YoungDiagram) :
    weylEndofunctorMap (g.comp f) μ =
      (weylEndofunctorMap g μ).comp (weylEndofunctorMap f μ) := by
  refine IntertwiningMap.ext (LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_)
  change φ (schurEndofunctorMap (dualIntertwiningMap (g.comp f)) μ x) =
    φ (schurEndofunctorMap (dualIntertwiningMap f) μ
      (schurEndofunctorMap (dualIntertwiningMap g) μ x))
  rw [dualIntertwiningMap_comp, schurEndofunctorMap_comp, IntertwiningMap.comp_apply]

end Endofunctors

end Papers.arxiv_2508_14788
