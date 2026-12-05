module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyu Zhou, Qingguo Li, "Some Consistent
   Power Constructions", arXiv:2503.06036, https://arxiv.org/abs/2503.06036. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.DirSupClosed
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.UnitInterval

import Mathlib.Order.Bounds.Image
import Mathlib.Order.ScottContinuity.Prod

/-!
# Domain Theory Preliminaries

Domain-theoretic foundations for Zhou and Li, *Some Consistent Power Constructions*
(`arXiv:2503.06036`), covering Section 2.1 (`main.tex:85-145`) together with the domain-theoretic
background results used in Sections 4 and 5: the one-step property of domains (`main.tex:508-516`),
extension of monotone maps from a basis (`main.tex:518-522`), and consistency transfer to bases and
abstract bases (`main.tex:529-534`).

## Main definitions

- `Papers.arxiv_2503_06036.IsDcpo`: directed-complete partial orders (without requiring a least
  element).
- `Papers.arxiv_2503_06036.dSup`: least upper bound of a nonempty directed subset in a dcpo.
- `Papers.arxiv_2503_06036.WayBelow`: the way-below relation `y ≪ x` on a preorder.
- `Papers.arxiv_2503_06036.IsContinuousPoset`, `Papers.arxiv_2503_06036.IsDomain`,
  `Papers.arxiv_2503_06036.IsBasis`: continuous posets, domains, and bases.
- `Papers.arxiv_2503_06036.AbstractBasis`, `Papers.arxiv_2503_06036.RoundIdeal`: abstract bases
  and round ideal completions `RId(B, ≺)`.
- `Papers.arxiv_2503_06036.HasOneStepProperty`: one-step Scott closure property.
- `Papers.arxiv_2503_06036.basisExtend`: greatest Scott-continuous extension from a basis.

## Main results

- `Papers.arxiv_2503_06036.isBasis_of_directed_subsets`,
  `Papers.arxiv_2503_06036.isBasis_cofinal_directed_isLUB`,
  `Papers.arxiv_2503_06036.isBasis_directed_isLUB_cofinal`,
  `Papers.arxiv_2503_06036.isBasis_iUnion_cofinal`,
  `Papers.arxiv_2503_06036.isContinuousPoset_iff_exists_basis`: Remarks (i)–(v)
  (`main.tex:100-110`).
- `Papers.arxiv_2503_06036.instIsDomainRoundIdeal`,
  `Papers.arxiv_2503_06036.isLUB_principalRoundIdeals`,
  `Papers.arxiv_2503_06036.roundIdeal_wayBelow_iff`,
  `Papers.arxiv_2503_06036.principalRoundIdeal_wayBelow`: Proposition `AbsBasisPPT`
  (`main.tex:134-145`).
- `Papers.arxiv_2503_06036.IsDomain.hasOneStepProperty`: every domain has the one-step property
  (`main.tex:513-516`).
- `Papers.arxiv_2503_06036.basisExtend_scottContinuous`,
  `Papers.arxiv_2503_06036.basisExtend_le`,
  `Papers.arxiv_2503_06036.basisExtend_greatest`: Lemma `ExtMapFromBas` (`main.tex:518-522`).
- `Papers.arxiv_2503_06036.consistent_transfer_to_basis`,
  `Papers.arxiv_2503_06036.consistent_transfer_to_abstractBasis`: Remark `ConstCondTransToBasis`
  (`main.tex:529-534`).
-/

public section

namespace Papers.arxiv_2503_06036

open Set

section Dcpo

/-- A directed-complete partial order (dcpo): a partial order in which every nonempty directed
subset has a least upper bound (`main.tex:94`). -/
class IsDcpo (α : Type*) [PartialOrder α] : Prop where
  /-- Every nonempty directed subset admits a least upper bound. -/
  directed_has_lub : ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → ∃ a : α, IsLUB d a

/-- The least upper bound of a nonempty directed subset in a dcpo. -/
noncomputable def dSup {α : Type*} [PartialOrder α] [IsDcpo α] (d : Set α) (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) : α :=
  (IsDcpo.directed_has_lub hne hdir).choose

/-- `dSup d hne hdir` is indeed the least upper bound of `d`. -/
theorem isLUB_dSup {α : Type*} [PartialOrder α] [IsDcpo α] {d : Set α} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) : IsLUB d (dSup d hne hdir) :=
  (IsDcpo.directed_has_lub hne hdir).choose_spec

/-- Every element of a nonempty directed set lies below its `dSup`. -/
theorem le_dSup {α : Type*} [PartialOrder α] [IsDcpo α] {d : Set α} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) {x : α} (hx : x ∈ d) : x ≤ dSup d hne hdir :=
  (isLUB_dSup hne hdir).1 hx

/-- `dSup d hne hdir` lies below any upper bound of `d`. -/
theorem dSup_le {α : Type*} [PartialOrder α] [IsDcpo α] {d : Set α} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) {a : α} (ha : ∀ x ∈ d, x ≤ a) : dSup d hne hdir ≤ a :=
  (isLUB_dSup hne hdir).2 ha

/-- Any least upper bound of a nonempty directed set equals `dSup`. -/
theorem dSup_eq_of_isLUB {α : Type*} [PartialOrder α] [IsDcpo α] {d : Set α} (hne : d.Nonempty)
    (hdir : DirectedOn (· ≤ ·) d) {a : α} (ha : IsLUB d a) : dSup d hne hdir = a :=
  (isLUB_dSup hne hdir).unique ha

/-- `dSup` is independent of the nonempty/directed proofs. -/
theorem dSup_congr {α : Type*} [PartialOrder α] [IsDcpo α] {d₁ d₂ : Set α} (h : d₁ = d₂)
    (hne₁ : d₁.Nonempty) (hdir₁ : DirectedOn (· ≤ ·) d₁)
    (hne₂ : d₂.Nonempty) (hdir₂ : DirectedOn (· ≤ ·) d₂) :
    dSup d₁ hne₁ hdir₁ = dSup d₂ hne₂ hdir₂ := by
  subst h
  rfl

/-- Two nonempty directed sets where one is cofinal in the other have the same `dSup`. -/
theorem dSup_eq_of_cofinal {α : Type*} [PartialOrder α] [IsDcpo α] {d₁ d₂ : Set α}
    (hsub : d₁ ⊆ d₂) (hcof : IsCofinalFor d₂ d₁)
    (hne₁ : d₁.Nonempty) (hdir₁ : DirectedOn (· ≤ ·) d₁)
    (hne₂ : d₂.Nonempty) (hdir₂ : DirectedOn (· ≤ ·) d₂) :
    dSup d₁ hne₁ hdir₁ = dSup d₂ hne₂ hdir₂ :=
  dSup_eq_of_isLUB hne₁ hdir₁ ((isLUB_dSup hne₂ hdir₂).of_isCofinalFor hsub hcof)

/-- If every element of `d₁` lies below some element of `d₂`, then `dSup d₁ ≤ dSup d₂`. -/
theorem dSup_le_dSup_of_forall_exists_le {α : Type*} [PartialOrder α] [IsDcpo α] {d₁ d₂ : Set α}
    (hne₁ : d₁.Nonempty) (hdir₁ : DirectedOn (· ≤ ·) d₁)
    (hne₂ : d₂.Nonempty) (hdir₂ : DirectedOn (· ≤ ·) d₂)
    (h : ∀ x ∈ d₁, ∃ y ∈ d₂, x ≤ y) :
    dSup d₁ hne₁ hdir₁ ≤ dSup d₂ hne₂ hdir₂ := by
  refine dSup_le hne₁ hdir₁ fun x hx ↦ ?_
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact hxy.trans (le_dSup hne₂ hdir₂ hy)

/-- Monotonicity of `dSup` with respect to set inclusion. -/
theorem dSup_mono {α : Type*} [PartialOrder α] [IsDcpo α] {d₁ d₂ : Set α}
    (hne₁ : d₁.Nonempty) (hdir₁ : DirectedOn (· ≤ ·) d₁)
    (hne₂ : d₂.Nonempty) (hdir₂ : DirectedOn (· ≤ ·) d₂)
    (hsub : d₁ ⊆ d₂) :
    dSup d₁ hne₁ hdir₁ ≤ dSup d₂ hne₂ hdir₂ :=
  dSup_le_dSup_of_forall_exists_le hne₁ hdir₁ hne₂ hdir₂ fun x hx ↦ ⟨x, hsub hx, le_rfl⟩

/-- A Scott-continuous map between dcpos commutes with `dSup`. -/
theorem ScottContinuous.map_dSup {α β : Type*} [PartialOrder α] [IsDcpo α]
    [PartialOrder β] [IsDcpo β] {f : α → β}
    (hf : ScottContinuous f) {d : Set α} (hne : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) :
    f (dSup d hne hdir) =
      dSup (f '' d) (hne.image f) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ hf.monotone h)) :=
  (dSup_eq_of_isLUB _ _ (hf hne hdir (isLUB_dSup hne hdir))).symm

/-- Every `CompleteLattice` is a dcpo. -/
instance (priority := 100) instIsDcpoOfCompleteLattice {α : Type*} [CompleteLattice α] :
    IsDcpo α where
  directed_has_lub _ _ _ := ⟨_, isLUB_sSup _⟩

/-- The product of two dcpos is a dcpo with coordinatewise directed suprema. -/
instance instIsDcpoProd {α β : Type*} [PartialOrder α] [IsDcpo α] [PartialOrder β] [IsDcpo β] :
    IsDcpo (α × β) where
  directed_has_lub d hne hdir := by
    obtain ⟨a, ha⟩ := IsDcpo.directed_has_lub (hne.image Prod.fst) hdir.fst
    obtain ⟨b, hb⟩ := IsDcpo.directed_has_lub (hne.image Prod.snd) hdir.snd
    exact ⟨(a, b), isLUB_prod.mpr ⟨ha, hb⟩⟩

/-- Any dependent product of dcpos is a dcpo with pointwise directed suprema. -/
instance instIsDcpoPi {ι : Type*} {α : ι → Type*} [∀ i, PartialOrder (α i)]
    [∀ i, IsDcpo (α i)] : IsDcpo (∀ i, α i) where
  directed_has_lub d hne hdir := by
    have hcoord : ∀ i, ∃ a : α i, IsLUB ((fun f : ∀ j, α j ↦ f i) '' d) a := fun i ↦
      IsDcpo.directed_has_lub (hne.image _) (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h i))
    exact ⟨fun i ↦ (hcoord i).choose, isLUB_pi.mpr fun i ↦ (hcoord i).choose_spec⟩

/-- The unit interval `Set.Icc (0 : ℝ) 1` (`unitInterval`) is a dcpo. -/
instance instIsDcpoUnitInterval : IsDcpo unitInterval where
  directed_has_lub d hne _ := by
    have hbdd : BddAbove (Subtype.val '' d) := ⟨1, by rintro _ ⟨x, _, rfl⟩; exact x.2.2⟩
    have hne' : (Subtype.val '' d).Nonempty := hne.image Subtype.val
    have hlub : IsLUB (Subtype.val '' d) (sSup (Subtype.val '' d)) := isLUB_csSup hne' hbdd
    obtain ⟨x₀, hx₀⟩ := hne
    have hmem : sSup (Subtype.val '' d) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨x₀.2.1.trans (hlub.1 ⟨x₀, hx₀, rfl⟩), hlub.2 (by rintro _ ⟨x, _, rfl⟩; exact x.2.2)⟩
    refine ⟨⟨sSup (Subtype.val '' d), hmem⟩, ?_, ?_⟩
    · intro x hx
      exact hlub.1 ⟨x, hx, rfl⟩
    · intro y hy
      exact hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)

/-- The unit type `PUnit` is a dcpo. -/
instance instIsDcpoPUnit : IsDcpo PUnit where
  directed_has_lub _ _ _ := ⟨PUnit.unit, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Any type with the discrete partial order (`≤` is `=`) is a dcpo. -/
theorem isDcpo_of_discrete {α : Type*} [PartialOrder α]
    (hdisc : ∀ x y : α, x ≤ y → x = y) : IsDcpo α where
  directed_has_lub d hne hdir := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, fun y hy ↦ ?_, fun z hz ↦ hz hx⟩
    obtain ⟨w, _, hxw, hyw⟩ := hdir x hx y hy
    rw [hdisc x w hxw, ← hdisc y w hyw]

/-- A `DirSupClosed` subset of a dcpo (a subdcpo) is itself a dcpo under the induced order. -/
theorem isDcpo_subtype_of_dirSupClosed {α : Type*} [PartialOrder α] [IsDcpo α] {S : Set α}
    (hS : DirSupClosed S) : IsDcpo S where
  directed_has_lub d hne hdir := by
    have hne' : (Subtype.val '' d).Nonempty := hne.image Subtype.val
    have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' d) :=
      directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
    obtain ⟨a, ha⟩ := IsDcpo.directed_has_lub hne' hdir'
    have haS : a ∈ S := hS (by rintro _ ⟨x, _, rfl⟩; exact x.2) hne' hdir' ha
    refine ⟨⟨a, haS⟩, fun x hx ↦ ha.1 ⟨x, hx, rfl⟩, fun y hy ↦ ha.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hy hx

/-- The inclusion of a subdcpo is Scott continuous. -/
theorem scottContinuous_subtype_val_of_dirSupClosed {α : Type*} [PartialOrder α] [IsDcpo α]
    {S : Set α} (hS : DirSupClosed S) : ScottContinuous (Subtype.val : S → α) := by
  intro d hne hdir a ha
  have hne' : (Subtype.val '' d).Nonempty := hne.image Subtype.val
  have hdir' : DirectedOn (· ≤ ·) (Subtype.val '' d) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
  obtain ⟨b, hb⟩ := IsDcpo.directed_has_lub hne' hdir'
  have hbS : b ∈ S := hS (by rintro _ ⟨x, _, rfl⟩; exact x.2) hne' hdir' hb
  have hb_lub : IsLUB d (⟨b, hbS⟩ : S) :=
    ⟨fun x hx ↦ hb.1 ⟨x, hx, rfl⟩, fun y hy ↦ hb.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy hx)⟩
  have hba : (⟨b, hbS⟩ : S) = a := hb_lub.unique ha
  simpa [← hba] using hb

/-- Co-restriction of a Scott-continuous map into a subset with the induced order is Scott
continuous. -/
theorem scottContinuous_codRestrict_of_dirSupClosed {α β : Type*} [Preorder α] [PartialOrder β]
    {S : Set β} {f : α → β} (hf : ScottContinuous f) (hmem : ∀ x, f x ∈ S) :
    ScottContinuous (fun x ↦ (⟨f x, hmem x⟩ : S)) := by
  intro d hne hdir a ha
  have hlub := hf hne hdir ha
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    exact hlub.1 ⟨x, hx, rfl⟩
  · refine hlub.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hy ⟨x, hx, rfl⟩

/-- The set `𝒟_s(B)` of directed suprema of nonempty directed subsets of `B` (`main.tex:300`). -/
@[expose] def dirSupImage {α : Type*} [Preorder α] (B : Set α) : Set α :=
  { a | ∃ d : Set α, d ⊆ B ∧ d.Nonempty ∧ DirectedOn (· ≤ ·) d ∧ IsLUB d a }

/-- Every subset is contained in its directed-supremum image `𝒟_s(B)`. -/
theorem subset_dirSupImage {α : Type*} [PartialOrder α] (B : Set α) : B ⊆ dirSupImage B :=
  fun x hx ↦ ⟨{x}, singleton_subset_iff.mpr hx, singleton_nonempty x, directedOn_singleton x,
    isLUB_singleton⟩

/-- `dirSupImage` is monotone with respect to set inclusion. -/
theorem dirSupImage_mono {α : Type*} [Preorder α] {A B : Set α} (h : A ⊆ B) :
    dirSupImage A ⊆ dirSupImage B := by
  rintro a ⟨d, hd, hne, hdir, hlub⟩
  exact ⟨d, hd.trans h, hne, hdir, hlub⟩

/-- A `DirSupClosed` set equals its own `dirSupImage`. -/
theorem dirSupImage_eq_self_of_dirSupClosed {α : Type*} [PartialOrder α] {S : Set α}
    (hS : DirSupClosed S) : dirSupImage S = S :=
  Subset.antisymm (fun _ ⟨_, hd, hne, hdir, hlub⟩ ↦ hS hd hne hdir hlub) (subset_dirSupImage S)

/-- `S` is `DirSupClosed` if and only if `dirSupImage S ⊆ S`. -/
theorem dirSupClosed_iff_dirSupImage_subset {α : Type*} [Preorder α] {S : Set α} :
    DirSupClosed S ↔ dirSupImage S ⊆ S :=
  ⟨fun h _ ⟨_, hd, hne, hdir, hlub⟩ ↦ h hd hne hdir hlub,
   fun h d hd hne hdir _ hlub ↦ h ⟨d, hd, hne, hdir, hlub⟩⟩

/-- Scott closedness predicate: a lower set closed under directed suprema (`main.tex:121`). -/
@[expose] def IsScottClosed {α : Type*} [Preorder α] (S : Set α) : Prop :=
  IsLowerSet S ∧ DirSupClosed S

/-- `IsScottClosed` agrees with topological closedness in `Topology.WithScott α`. -/
theorem isScottClosed_iff_isClosed_withScott {α : Type*} [Preorder α] {S : Set α} :
    IsScottClosed S ↔ IsClosed (Topology.WithScott.ofScott ⁻¹' S) := by
  exact (Topology.IsScott.isClosed_iff_isLowerSet_and_dirSupClosed
    (α := Topology.WithScott α) (s := Topology.WithScott.ofScott ⁻¹' S)).symm

/-- The Scott closure of a subset `S`, defined as the intersection of all Scott-closed supersets
(`main.tex:510`). -/
def scottClosure {α : Type*} [Preorder α] (S : Set α) : Set α :=
  ⋂₀ { C : Set α | IsScottClosed C ∧ S ⊆ C }

/-- `scottClosure S` is Scott closed. -/
theorem isScottClosed_scottClosure {α : Type*} [Preorder α] (S : Set α) :
    IsScottClosed (scottClosure S) :=
  ⟨isLowerSet_sInter fun _ h ↦ h.1.1, DirSupClosed.sInter fun _ h ↦ h.1.2⟩

/-- `S` is contained in its Scott closure. -/
theorem subset_scottClosure {α : Type*} [Preorder α] (S : Set α) : S ⊆ scottClosure S :=
  subset_sInter fun _ h ↦ h.2

/-- `scottClosure S` is the least Scott-closed superset of `S`. -/
theorem scottClosure_minimal {α : Type*} [Preorder α] {S C : Set α}
    (hSC : S ⊆ C) (hC : IsScottClosed C) : scottClosure S ⊆ C :=
  sInter_subset_of_mem ⟨hC, hSC⟩

/-- `scottClosure S` agrees with topological `closure` in `Topology.WithScott α`. -/
theorem scottClosure_eq_closure_withScott {α : Type*} [Preorder α] (S : Set α) :
    Topology.WithScott.ofScott ⁻¹' scottClosure S = closure (Topology.WithScott.ofScott ⁻¹' S) := by
  refine Subset.antisymm ?_ ?_
  · have hcl : IsScottClosed
        (Topology.WithScott.toScott ⁻¹' closure (Topology.WithScott.ofScott ⁻¹' S)) :=
      isScottClosed_iff_isClosed_withScott.mpr isClosed_closure
    exact scottClosure_minimal (fun x hx ↦ subset_closure hx) hcl
  · exact closure_minimal (subset_scottClosure S)
      (isScottClosed_iff_isClosed_withScott.mp (isScottClosed_scottClosure S))

end Dcpo

section WayBelow

/-- The way-below relation `y ≪ x` in a preorder (`main.tex:95`): whenever `x ≤ ⊔ D` for a nonempty
directed set `D` with supremum `s`, there is `d ∈ D` with `y ≤ d`. -/
@[expose] def WayBelow {α : Type*} [Preorder α] (y x : α) : Prop :=
  ∀ ⦃d : Set α⦄ ⦃s : α⦄, d.Nonempty → DirectedOn (· ≤ ·) d → IsLUB d s → x ≤ s → ∃ z ∈ d, y ≤ z

/-- The set `↡ x = { y | y ≪ x }` of elements way-below `x` (`main.tex:96`). -/
@[expose] def wayBelowSet {α : Type*} [Preorder α] (x : α) : Set α :=
  { y | WayBelow y x }

/-- The set `↟ x = { y | x ≪ y }` of elements way-above `x`. -/
def wayAboveSet {α : Type*} [Preorder α] (x : α) : Set α :=
  { y | WayBelow x y }

/-- If `y ≪ x`, then `y ≤ x`. -/
theorem WayBelow.le {α : Type*} [PartialOrder α] {y x : α} (h : WayBelow y x) : y ≤ x := by
  obtain ⟨z, hz, hyz⟩ := h (singleton_nonempty x) (directedOn_singleton x) isLUB_singleton le_rfl
  rw [mem_singleton_iff] at hz
  rwa [← hz]

/-- `y ≤ z` and `z ≪ x` imply `y ≪ x`. -/
theorem WayBelow.le_trans {α : Type*} [Preorder α] {y z x : α}
    (hyz : y ≤ z) (hzx : WayBelow z x) : WayBelow y x := by
  intro d s hne hdir hds hxs
  obtain ⟨w, hw, hzw⟩ := hzx hne hdir hds hxs
  exact ⟨w, hw, hyz.trans hzw⟩

/-- `y ≪ z` and `z ≤ x` imply `y ≪ x`. -/
theorem WayBelow.trans_le {α : Type*} [Preorder α] {y z x : α}
    (hyz : WayBelow y z) (hzx : z ≤ x) : WayBelow y x :=
  fun _ _ hne hdir hds hxs ↦ hyz hne hdir hds (hzx.trans hxs)

/-- The way-below relation is transitive. -/
theorem WayBelow.trans {α : Type*} [PartialOrder α] {y z x : α}
    (hyz : WayBelow y z) (hzx : WayBelow z x) : WayBelow y x :=
  hyz.trans_le hzx.le

/-- Any least element is way-below every element. -/
theorem wayBelow_of_isBot {α : Type*} [Preorder α] {b x : α} (hb : ∀ a, b ≤ a) :
    WayBelow b x :=
  fun _ _ ⟨z, hz⟩ _ _ _ ↦ ⟨z, hz, hb z⟩

/-- `wayBelowSet x` is a lower set. -/
theorem isLowerSet_wayBelowSet {α : Type*} [Preorder α] (x : α) :
    IsLowerSet (wayBelowSet x) :=
  fun _ _ hle hx ↦ hx.le_trans hle

/-- `wayAboveSet x` is an upper set. -/
theorem isUpperSet_wayAboveSet {α : Type*} [Preorder α] (x : α) :
    IsUpperSet (wayAboveSet x) :=
  fun _ _ hle hx ↦ hx.trans_le hle

/-- Way-below characterization in a product preorder (`main.tex:453`). -/
theorem wayBelow_prod_iff {α β : Type*} [PartialOrder α] [PartialOrder β]
    {a₁ a₂ : α} {b₁ b₂ : β} :
    WayBelow (a₁, b₁) (a₂, b₂) ↔ WayBelow a₁ a₂ ∧ WayBelow b₁ b₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro d s hne hdir hds ha₂s
      let d' : Set (α × β) := (fun a ↦ (a, b₂)) '' d
      have hne' : d'.Nonempty := hne.image _
      have hdir' : DirectedOn (· ≤ ·) d' :=
        directedOn_image.mpr (hdir.mono fun _ _ hle ↦ ⟨hle, le_rfl⟩)
      have hlub' : IsLUB d' (s, b₂) := by
        refine isLUB_prod.mpr ⟨?_, ?_⟩
        · have : Prod.fst '' d' = d := by ext x; simp [d']
          rwa [this]
        · have : Prod.snd '' d' = {b₂} := by
            ext y
            simp only [d', mem_image, exists_exists_and_eq_and, mem_singleton_iff]
            exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hne.some, hne.some_mem, h.symm⟩⟩
          rw [this]
          exact isLUB_singleton
      obtain ⟨⟨a, _⟩, ⟨a', ha', heq⟩, hle⟩ := h hne' hdir' hlub' ⟨ha₂s, le_rfl⟩
      rw [Prod.mk.injEq] at heq
      exact ⟨a', ha', heq.1 ▸ hle.1⟩
    · intro d s hne hdir hds hb₂s
      let d' : Set (α × β) := (fun b ↦ (a₂, b)) '' d
      have hne' : d'.Nonempty := hne.image _
      have hdir' : DirectedOn (· ≤ ·) d' :=
        directedOn_image.mpr (hdir.mono fun _ _ hle ↦ ⟨le_rfl, hle⟩)
      have hlub' : IsLUB d' (a₂, s) := by
        refine isLUB_prod.mpr ⟨?_, ?_⟩
        · have : Prod.fst '' d' = {a₂} := by
            ext x
            simp only [d', mem_image, exists_exists_and_eq_and, mem_singleton_iff]
            exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨hne.some, hne.some_mem, h.symm⟩⟩
          rw [this]
          exact isLUB_singleton
        · have : Prod.snd '' d' = d := by ext y; simp [d']
          rwa [this]
      obtain ⟨⟨_, b⟩, ⟨b', hb', heq⟩, hle⟩ := h hne' hdir' hlub' ⟨le_rfl, hb₂s⟩
      rw [Prod.mk.injEq] at heq
      exact ⟨b', hb', heq.2 ▸ hle.2⟩
  · rintro ⟨ha, hb⟩ d ⟨sa, sb⟩ hne hdir hds ⟨ha₂, hb₂⟩
    have hlub := isLUB_prod.mp hds
    obtain ⟨a, ⟨p₁, hp₁, rfl⟩, ha₁⟩ := ha (hne.image Prod.fst) hdir.fst hlub.1 ha₂
    obtain ⟨b, ⟨p₂, hp₂, rfl⟩, hb₁⟩ := hb (hne.image Prod.snd) hdir.snd hlub.2 hb₂
    obtain ⟨p, hp, hp₁p, hp₂p⟩ := hdir p₁ hp₁ p₂ hp₂
    exact ⟨p, hp, ha₁.trans hp₁p.1, hb₁.trans hp₂p.2⟩

/-- A continuous poset: for every `x`, `↡ x` is nonempty, directed, and has `x` as least upper
bound (`main.tex:97`). -/
class IsContinuousPoset (α : Type*) [PartialOrder α] : Prop where
  /-- `↡ x` is nonempty for every `x`. -/
  wayBelow_nonempty : ∀ x : α, (wayBelowSet x).Nonempty
  /-- `↡ x` is directed for every `x`. -/
  wayBelow_directed : ∀ x : α, DirectedOn (· ≤ ·) (wayBelowSet x)
  /-- `x` is the least upper bound of `↡ x`. -/
  wayBelow_isLUB : ∀ x : α, IsLUB (wayBelowSet x) x

/-- A domain is a continuous dcpo (`main.tex:98`). -/
class IsDomain (α : Type*) [PartialOrder α] : Prop extends IsDcpo α, IsContinuousPoset α

/-- A subset `B` is a basis of a poset `P` iff for every `x`, `↡ x ∩ B` is nonempty, directed,
and has `x` as least upper bound (`main.tex:99`). -/
def IsBasis {α : Type*} [PartialOrder α] (B : Set α) : Prop :=
  ∀ x : α, (wayBelowSet x ∩ B).Nonempty ∧
    DirectedOn (· ≤ ·) (wayBelowSet x ∩ B) ∧ IsLUB (wayBelowSet x ∩ B) x

/-- Remark (i) (`main.tex:104`): if for every `x`, there is a nonempty directed subset
`S x ⊆ ↡ x ∩ B` with supremum `x`, then `B` is a basis. -/
theorem isBasis_of_directed_subsets {α : Type*} [PartialOrder α] {B : Set α}
    (S : α → Set α)
    (hsub : ∀ x, S x ⊆ wayBelowSet x ∩ B)
    (hne : ∀ x, (S x).Nonempty)
    (hdir : ∀ x, DirectedOn (· ≤ ·) (S x))
    (hlub : ∀ x, IsLUB (S x) x) :
    IsBasis B := by
  intro x
  refine ⟨(hne x).mono (hsub x), ?_, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨s₁, hs₁, has₁⟩ := ha.1 (hne x) (hdir x) (hlub x) le_rfl
    obtain ⟨s₂, hs₂, hbs₂⟩ := hb.1 (hne x) (hdir x) (hlub x) le_rfl
    obtain ⟨s, hs, hs₁s, hs₂s⟩ := hdir x s₁ hs₁ s₂ hs₂
    exact ⟨s, hsub x hs, has₁.trans hs₁s, hbs₂.trans hs₂s⟩
  · intro y hy
    exact hy.1.le
  · intro u hu
    exact (hlub x).2 fun s hs ↦ hu (hsub x hs)

/-- Remark (ii) (`main.tex:105`): if `B` is a basis, every cofinal subset of `↡ x ∩ B` is nonempty,
directed, and has `x` as supremum. -/
theorem isBasis_cofinal_directed_isLUB {α : Type*} [PartialOrder α] {B : Set α}
    (hB : IsBasis B) {x : α} {C : Set α}
    (hsub : C ⊆ wayBelowSet x ∩ B) (hcof : IsCofinalFor (wayBelowSet x ∩ B) C) :
    C.Nonempty ∧ DirectedOn (· ≤ ·) C ∧ IsLUB C x := by
  obtain ⟨hne, hdir, hlub⟩ := hB x
  exact ⟨hcof.nonempty hne, hdir.of_isCofinalFor hsub hcof, hlub.of_isCofinalFor hsub hcof⟩

/-- Remark (iii) (`main.tex:106`): every nonempty directed set with supremum `x` is cofinal in
`↡ x ∩ B`. -/
theorem isBasis_directed_isLUB_cofinal {α : Type*} [PartialOrder α] {B : Set α}
    {x : α} {S : Set α} (hne : S.Nonempty) (hdir : DirectedOn (· ≤ ·) S)
    (hlub : IsLUB S x) :
    IsCofinalFor (wayBelowSet x ∩ B) S := by
  intro b hb
  exact hb.1 hne hdir hlub le_rfl

/-- Remark (iv) (`main.tex:107`): if `B` is a basis, `D` is a nonempty directed set with supremum
`s`, and each `S d` is cofinal in `↡ d ∩ B`, then `⋃ d ∈ D, S d` is cofinal in `↡ s ∩ B`. -/
theorem isBasis_iUnion_cofinal {α : Type*} [PartialOrder α] {B : Set α}
    (hB : IsBasis B) {D : Set α} {s : α} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hDs : IsLUB D s) (S : α → Set α)
    (hsub : ∀ d ∈ D, S d ⊆ wayBelowSet d ∩ B)
    (hcof : ∀ d ∈ D, IsCofinalFor (wayBelowSet d ∩ B) (S d)) :
    (⋃ d ∈ D, S d) ⊆ wayBelowSet s ∩ B ∧
      IsCofinalFor (wayBelowSet s ∩ B) (⋃ d ∈ D, S d) := by
  let U : Set α := ⋃ d ∈ D, S d
  have hUsub : U ⊆ wayBelowSet s ∩ B := by
    rintro x hx
    simp only [U, mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    have hmem := hsub d hd hxd
    exact ⟨hmem.1.trans_le (hDs.1 hd), hmem.2⟩
  have hUne : U.Nonempty := by
    obtain ⟨d, hd⟩ := hne
    obtain ⟨⟨x, hx⟩, _, _⟩ := isBasis_cofinal_directed_isLUB hB (hsub d hd) (hcof d hd)
    exact ⟨x, mem_biUnion hd hx⟩
  have hUdir : DirectedOn (· ≤ ·) U := by
    intro x hx y hy
    simp only [U, mem_iUnion] at hx hy
    obtain ⟨d₁, hd₁, hxd₁⟩ := hx
    obtain ⟨d₂, hd₂, hyd₂⟩ := hy
    obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
    have hx₃ : x ∈ wayBelowSet d₃ ∩ B :=
      ⟨(hsub d₁ hd₁ hxd₁).1.trans_le hd₁₃, (hsub d₁ hd₁ hxd₁).2⟩
    have hy₃ : y ∈ wayBelowSet d₃ ∩ B :=
      ⟨(hsub d₂ hd₂ hyd₂).1.trans_le hd₂₃, (hsub d₂ hd₂ hyd₂).2⟩
    obtain ⟨z, hz, hxz, hyz⟩ := (hB d₃).2.1 x hx₃ y hy₃
    obtain ⟨w, hw, hzw⟩ := hcof d₃ hd₃ hz
    exact ⟨w, mem_biUnion hd₃ hw, hxz.trans hzw, hyz.trans hzw⟩
  have hUlub : IsLUB U s := by
    refine ⟨fun x hx ↦ (hUsub hx).1.le, fun u hu ↦ hDs.2 fun d hd ↦ ?_⟩
    obtain ⟨_, _, hdlub⟩ := isBasis_cofinal_directed_isLUB hB (hsub d hd) (hcof d hd)
    exact hdlub.2 fun x hx ↦ hu (mem_biUnion hd hx)
  exact ⟨hUsub, isBasis_directed_isLUB_cofinal hUne hUdir hUlub⟩

/-- Remark (v) (`main.tex:108`): a poset is continuous iff it has a basis. -/
theorem isContinuousPoset_iff_exists_basis {α : Type*} [PartialOrder α] :
    IsContinuousPoset α ↔ ∃ B : Set α, IsBasis B := by
  constructor
  · intro h
    refine ⟨univ, fun x ↦ ?_⟩
    simpa [inter_univ] using ⟨h.wayBelow_nonempty x, h.wayBelow_directed x, h.wayBelow_isLUB x⟩
  · rintro ⟨B, hB⟩
    have hU : IsBasis (univ : Set α) :=
      isBasis_of_directed_subsets (fun x ↦ wayBelowSet x ∩ B)
        (fun x y hy ↦ ⟨hy.1, trivial⟩)
        (fun x ↦ (hB x).1)
        (fun x ↦ (hB x).2.1)
        (fun x ↦ (hB x).2.2)
    exact {
      wayBelow_nonempty := fun x ↦ by simpa [inter_univ] using (hU x).1
      wayBelow_directed := fun x ↦ by simpa [inter_univ] using (hU x).2.1
      wayBelow_isLUB := fun x ↦ by simpa [inter_univ] using (hU x).2.2
    }

/-- Interpolation property in a continuous poset: `y ≪ x` implies `∃ z, y ≪ z ∧ z ≪ x`. -/
theorem IsContinuousPoset.interpolation {α : Type*} [PartialOrder α] [IsContinuousPoset α]
    {y x : α} (hyx : WayBelow y x) : ∃ z : α, WayBelow y z ∧ WayBelow z x := by
  let D : Set α := ⋃ w ∈ wayBelowSet x, wayBelowSet w
  have hDne : D.Nonempty := by
    obtain ⟨w, hw⟩ := IsContinuousPoset.wayBelow_nonempty x
    obtain ⟨v, hv⟩ := IsContinuousPoset.wayBelow_nonempty w
    exact ⟨v, mem_biUnion hw hv⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    intro v₁ hv₁ v₂ hv₂
    simp only [D, mem_iUnion] at hv₁ hv₂
    obtain ⟨w₁, hw₁, hv₁w⟩ := hv₁
    obtain ⟨w₂, hw₂, hv₂w⟩ := hv₂
    obtain ⟨w₃, hw₃, hw₁₃, hw₂₃⟩ := IsContinuousPoset.wayBelow_directed x w₁ hw₁ w₂ hw₂
    have hv₁' : v₁ ∈ wayBelowSet w₃ := WayBelow.trans_le hv₁w hw₁₃
    have hv₂' : v₂ ∈ wayBelowSet w₃ := WayBelow.trans_le hv₂w hw₂₃
    obtain ⟨v₃, hv₃, hv₁₃, hv₂₃⟩ := IsContinuousPoset.wayBelow_directed w₃ v₁ hv₁' v₂ hv₂'
    exact ⟨v₃, mem_biUnion hw₃ hv₃, hv₁₃, hv₂₃⟩
  have hDlub : IsLUB D x := by
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [D, mem_iUnion] at hv
      obtain ⟨w, hw, hvw⟩ := hv
      exact hvw.le.trans hw.le
    · intro u hu
      exact (IsContinuousPoset.wayBelow_isLUB x).2 fun w hw ↦
        (IsContinuousPoset.wayBelow_isLUB w).2 fun v hv ↦ hu (mem_biUnion hw hv)
  obtain ⟨v, hv, hyv⟩ := hyx hDne hDdir hDlub le_rfl
  simp only [D, mem_iUnion] at hv
  obtain ⟨w, hw, hvw⟩ := hv
  exact ⟨w, hvw.le_trans hyv, hw⟩

/-- Finite interpolation in a continuous poset: for any finite `F ⊆ ↡ z`, there exists `y` with
`∀ x ∈ F, x ≪ y` and `y ≪ z`. -/
theorem IsContinuousPoset.finite_interpolation {α : Type*} [PartialOrder α] [IsContinuousPoset α]
    {F : Finset α} {z : α} (hF : ∀ x ∈ F, WayBelow x z) :
    ∃ y : α, (∀ x ∈ F, WayBelow x y) ∧ WayBelow y z := by
  classical
  have hbound : ∃ u ∈ wayBelowSet z, ∀ x ∈ F, x ≤ u := by
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨u, hu⟩ := IsContinuousPoset.wayBelow_nonempty z
      exact ⟨u, hu, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨u, hu, hus⟩ := ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx)
      have ha : a ∈ wayBelowSet z := hF a (Finset.mem_insert_self a s)
      obtain ⟨w, hw, haw, huw⟩ := IsContinuousPoset.wayBelow_directed z a ha u hu
      refine ⟨w, hw, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact haw
      · exact (hus x hxs).trans huw
  obtain ⟨u, hu, hFu⟩ := hbound
  obtain ⟨y, huy, hyz⟩ := IsContinuousPoset.interpolation hu
  exact ⟨y, fun x hx ↦ huy.le_trans (hFu x hx), hyz⟩

/-- In a continuous poset, `↟ x = { y | x ≪ y }` is Scott open. -/
theorem isOpen_wayAboveSet_withScott {α : Type*} [PartialOrder α] [IsContinuousPoset α] (x : α) :
    IsOpen (Topology.WithScott.ofScott ⁻¹' wayAboveSet x) := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)]
  refine ⟨isUpperSet_wayAboveSet x, ?_⟩
  intro d _ hne hdir a hda hxa
  obtain ⟨z, hxz, hza⟩ := IsContinuousPoset.interpolation hxa
  obtain ⟨b, hbd, hzb⟩ := hza hne hdir hda le_rfl
  exact ⟨b, hbd, hxz.trans_le hzb⟩

/-- In a continuous poset, every Scott open set `U` is the union of `↟ x` for `x ∈ U`. -/
theorem scottOpen_eq_biUnion_wayAbove {α : Type*} [PartialOrder α] [IsContinuousPoset α]
    {U : Set α} (hU : IsOpen (Topology.WithScott.ofScott ⁻¹' U)) :
    U = ⋃ x ∈ U, wayAboveSet x := by
  have hU' := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hU'.2 trivial (IsContinuousPoset.wayBelow_nonempty y)
      (IsContinuousPoset.wayBelow_directed y) (IsContinuousPoset.wayBelow_isLUB y) hy
    exact mem_biUnion hxy hx
  · intro hy
    simp only [mem_iUnion] at hy
    obtain ⟨x, hxU, hxy⟩ := hy
    exact hU'.1 hxy.le hxU

/-- The product of two continuous posets is a continuous poset. -/
instance instIsContinuousPosetProd {α β : Type*} [PartialOrder α] [IsContinuousPoset α]
    [PartialOrder β] [IsContinuousPoset β] : IsContinuousPoset (α × β) where
  wayBelow_nonempty := fun ⟨a, b⟩ ↦ by
    obtain ⟨a', ha'⟩ := IsContinuousPoset.wayBelow_nonempty a
    obtain ⟨b', hb'⟩ := IsContinuousPoset.wayBelow_nonempty b
    exact ⟨(a', b'), wayBelow_prod_iff.mpr ⟨ha', hb'⟩⟩
  wayBelow_directed := fun ⟨a, b⟩ ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ↦ by
    rw [wayBelowSet, mem_ofPred_eq, wayBelow_prod_iff] at h₁ h₂
    obtain ⟨a₃, ha₃, ha₁₃, ha₂₃⟩ := IsContinuousPoset.wayBelow_directed a a₁ h₁.1 a₂ h₂.1
    obtain ⟨b₃, hb₃, hb₁₃, hb₂₃⟩ := IsContinuousPoset.wayBelow_directed b b₁ h₁.2 b₂ h₂.2
    exact ⟨(a₃, b₃), wayBelow_prod_iff.mpr ⟨ha₃, hb₃⟩, ⟨ha₁₃, hb₁₃⟩, ⟨ha₂₃, hb₂₃⟩⟩
  wayBelow_isLUB := fun ⟨a, b⟩ ↦ by
    refine ⟨fun ⟨a', b'⟩ h ↦ ?_, fun ⟨u, v⟩ huv ↦ ?_⟩
    · rw [wayBelowSet, mem_ofPred_eq, wayBelow_prod_iff] at h
      exact ⟨h.1.le, h.2.le⟩
    · obtain ⟨a₀, ha₀⟩ := IsContinuousPoset.wayBelow_nonempty a
      obtain ⟨b₀, hb₀⟩ := IsContinuousPoset.wayBelow_nonempty b
      refine ⟨(IsContinuousPoset.wayBelow_isLUB a).2 fun a' ha' ↦ ?_,
        (IsContinuousPoset.wayBelow_isLUB b).2 fun b' hb' ↦ ?_⟩
      · exact (huv (wayBelow_prod_iff.mpr ⟨ha', hb₀⟩)).1
      · exact (huv (wayBelow_prod_iff.mpr ⟨ha₀, hb'⟩)).2

/-- Every discrete poset is a domain. -/
theorem isDomain_of_discrete {α : Type*} [PartialOrder α]
    (hdisc : ∀ x y : α, x ≤ y → x = y) : IsDomain α := by
  have hdcpo : IsDcpo α := isDcpo_of_discrete hdisc
  have hwb : ∀ x : α, wayBelowSet x = {x} := fun x ↦ by
    ext y
    constructor
    · intro hy
      exact hdisc y x hy.le
    · intro hy d s ⟨z, hz⟩ _ hds hxs
      rw [mem_singleton_iff] at hy
      subst hy
      refine ⟨z, hz, ?_⟩
      have hzs := hdisc z s (hds.1 hz)
      have hxs' := hdisc y s hxs
      rw [hxs', ← hzs]
  exact {
    toIsDcpo := hdcpo
    wayBelow_nonempty := fun x ↦ by rw [hwb x]; exact singleton_nonempty x
    wayBelow_directed := fun x ↦ by rw [hwb x]; exact directedOn_singleton x
    wayBelow_isLUB := fun x ↦ by rw [hwb x]; exact isLUB_singleton
  }

/-- Every Scott-closed subset of a domain is a domain under the induced order (`main.tex:545`). -/
theorem isDomain_subtype_of_isScottClosed {α : Type*} [PartialOrder α] [IsDomain α] {S : Set α}
    (hS : IsScottClosed S) : IsDomain S := by
  have hdcpo : IsDcpo S := isDcpo_subtype_of_dirSupClosed hS.2
  have hwb_sub : ∀ (x : S) (y : α), WayBelow y x.1 → y ∈ S :=
    fun x y hyx ↦ hS.1 hyx.le x.2
  have hwb_mem : ∀ (x : S) (y : S), WayBelow y.1 x.1 → WayBelow y x := by
    intro x y hyx d s hne hdir hds hxs
    have hlub_val := scottContinuous_subtype_val_of_dirSupClosed hS.2 hne hdir hds
    obtain ⟨_, ⟨z, hz, rfl⟩, hyz⟩ := hyx (hne.image Subtype.val)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) hlub_val hxs
    exact ⟨z, hz, hyz⟩
  refine { toIsDcpo := hdcpo, toIsContinuousPoset := ⟨?_, ?_, ?_⟩ }
  · intro x
    obtain ⟨y, hy⟩ := IsContinuousPoset.wayBelow_nonempty x.1
    exact ⟨⟨y, hwb_sub x y hy⟩, hwb_mem x ⟨y, hwb_sub x y hy⟩ hy⟩
  · intro x y₁ hy₁ y₂ hy₂
    let f : { y // WayBelow y x.1 } → S := fun y ↦ ⟨y.1, hwb_sub x y.1 y.2⟩
    have hlub_x : IsLUB (f '' univ) x := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨y, _, rfl⟩
        exact y.2.le
      · intro u hu
        exact (IsContinuousPoset.wayBelow_isLUB x.1).2 fun y hy ↦ hu ⟨⟨y, hy⟩, trivial, rfl⟩
    have hdir_sub : DirectedOn (· ≤ ·) (f '' univ) := by
      rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩
      obtain ⟨c, hc, hac, hbc⟩ := IsContinuousPoset.wayBelow_directed x.1 a.1 a.2 b.1 b.2
      exact ⟨f ⟨c, hc⟩, ⟨⟨c, hc⟩, trivial, rfl⟩, hac, hbc⟩
    have hne' : (f '' univ).Nonempty := by
      obtain ⟨y, hy⟩ := IsContinuousPoset.wayBelow_nonempty x.1
      exact ⟨f ⟨y, hy⟩, ⟨⟨y, hy⟩, trivial, rfl⟩⟩
    obtain ⟨_, ⟨a, _, rfl⟩, hy₁a⟩ := hy₁ hne' hdir_sub hlub_x le_rfl
    obtain ⟨_, ⟨b, _, rfl⟩, hy₂b⟩ := hy₂ hne' hdir_sub hlub_x le_rfl
    obtain ⟨c, hc, hac, hbc⟩ := IsContinuousPoset.wayBelow_directed x.1 a.1 a.2 b.1 b.2
    exact ⟨⟨c, hwb_sub x c hc⟩, hwb_mem x ⟨c, hwb_sub x c hc⟩ hc,
      hy₁a.trans hac, hy₂b.trans hbc⟩
  · intro x
    refine ⟨fun y hy ↦ hy.le, fun u hu ↦ (IsContinuousPoset.wayBelow_isLUB x.1).2 fun y hy ↦ ?_⟩
    exact hu (hwb_mem x ⟨y, hwb_sub x y hy⟩ hy)

end WayBelow

section AbstractBasis

/-- An abstract basis `(B, ≺)`: a transitive binary relation with the finite interpolation
property (`main.tex:125-130`). -/
structure AbstractBasis (B : Type*) where
  /-- The approximating relation `≺`. -/
  rel : B → B → Prop
  /-- Transitivity of `≺`. -/
  trans : ∀ ⦃x y z : B⦄, rel x y → rel y z → rel x z
  /-- Finite interpolation: for every finite `F` with `∀ x ∈ F, x ≺ z`, there exists `y` with
  `∀ x ∈ F, x ≺ y` and `y ≺ z`. -/
  interp : ∀ (F : Finset B) (z : B),
    (∀ x ∈ F, rel x z) → ∃ y : B, (∀ x ∈ F, rel x y) ∧ rel y z

/-- A subset `R ⊆ B` is a round ideal of an abstract basis `(B, ≺)` iff it is a `≺`-lower set,
nonempty, and `≺`-directed (`main.tex:131`). -/
@[expose] def IsRoundIdeal {B : Type*} (A : AbstractBasis B) (R : Set B) : Prop :=
  (∀ ⦃x y : B⦄, A.rel y x → x ∈ R → y ∈ R) ∧
    R.Nonempty ∧
    ∀ ⦃x y : B⦄, x ∈ R → y ∈ R → ∃ z ∈ R, A.rel x z ∧ A.rel y z

/-- The round ideal completion `RId(B, ≺)` of an abstract basis, ordered by inclusion
(`main.tex:132`). -/
@[ext]
structure RoundIdeal {B : Type*} (A : AbstractBasis B) where
  /-- Underlying set of basis elements. -/
  carrier : Set B
  /-- Proof that `carrier` is a round ideal. -/
  isRoundIdeal : IsRoundIdeal A carrier

instance {B : Type*} {A : AbstractBasis B} : SetLike (RoundIdeal A) B where
  coe R := R.carrier
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

instance {B : Type*} {A : AbstractBasis B} : PartialOrder (RoundIdeal A) :=
  PartialOrder.lift (fun R : RoundIdeal A ↦ (R : Set B)) SetLike.coe_injective

/-- Inclusion order on `RoundIdeal A`. -/
theorem roundIdeal_le_iff {B : Type*} {A : AbstractBasis B} {R₁ R₂ : RoundIdeal A} :
    R₁ ≤ R₂ ↔ (R₁ : Set B) ⊆ (R₂ : Set B) :=
  Iff.rfl

/-- Proposition `AbsBasisPPT` (ii) (`main.tex:140`): for each `x ∈ B`, `↓_≺ x = { y | y ≺ x }`
is a round ideal. -/
@[expose] def principalRoundIdeal {B : Type*} (A : AbstractBasis B) (x : B) : RoundIdeal A where
  carrier := { y | A.rel y x }
  isRoundIdeal := by
    refine ⟨fun a b hba hax ↦ A.trans hba hax, ?_, ?_⟩
    · obtain ⟨y, _, hyx⟩ := A.interp ∅ x (by simp)
      exact ⟨y, hyx⟩
    · intro a b ha hb
      classical
      obtain ⟨z, hz, hzx⟩ := A.interp {a, b} x fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact ha
        · rw [Finset.mem_singleton.mp hw]; exact hb
      exact ⟨z, hzx, hz a (Finset.mem_insert_self a {b}),
        hz b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

/-- Membership characterization for `principalRoundIdeal`. -/
@[simp]
theorem mem_principalRoundIdeal {B : Type*} {A : AbstractBasis B} {x y : B} :
    y ∈ principalRoundIdeal A x ↔ A.rel y x :=
  Iff.rfl

/-- `x ≺ y` implies `↓_≺ x ⊆ ↓_≺ y`. -/
theorem principalRoundIdeal_mono {B : Type*} {A : AbstractBasis B} {x y : B} (h : A.rel x y) :
    principalRoundIdeal A x ≤ principalRoundIdeal A y :=
  fun _ hzx ↦ A.trans hzx h

/-- The union of a nonempty directed family of round ideals is a round ideal, giving `IsDcpo`. -/
instance instIsDcpoRoundIdeal {B : Type*} {A : AbstractBasis B} : IsDcpo (RoundIdeal A) where
  directed_has_lub D hne hdir := by
    let U : Set B := ⋃ R ∈ D, (R : Set B)
    have hU : IsRoundIdeal A U := by
      refine ⟨?_, ?_, ?_⟩
      · intro x y hyx hx
        simp only [U, mem_iUnion] at hx ⊢
        obtain ⟨R, hRD, hxR⟩ := hx
        exact ⟨R, hRD, R.isRoundIdeal.1 hyx hxR⟩
      · obtain ⟨R, hRD⟩ := hne
        obtain ⟨x, hx⟩ := R.isRoundIdeal.2.1
        exact ⟨x, mem_biUnion hRD hx⟩
      · intro x y hx hy
        simp only [U, mem_iUnion] at hx hy
        obtain ⟨R₁, hR₁, hxR₁⟩ := hx
        obtain ⟨R₂, hR₂, hyR₂⟩ := hy
        obtain ⟨R₃, hR₃, h₁₃, h₂₃⟩ := hdir R₁ hR₁ R₂ hR₂
        obtain ⟨z, hz, hxz, hyz⟩ := R₃.isRoundIdeal.2.2 (h₁₃ hxR₁) (h₂₃ hyR₂)
        exact ⟨z, mem_biUnion hR₃ hz, hxz, hyz⟩
    refine ⟨⟨U, hU⟩, fun R hR x hx ↦ mem_biUnion hR hx, fun S hS x hx ↦ ?_⟩
    rcases mem_iUnion₂.mp hx with ⟨R, hR, hxR⟩
    exact (roundIdeal_le_iff.mp (hS hR)) hxR

/-- Directed suprema in `RoundIdeal A` are set unions. -/
theorem mem_dSup_roundIdeal_iff {B : Type*} {A : AbstractBasis B}
    {D : Set (RoundIdeal A)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) {x : B} :
    x ∈ dSup D hne hdir ↔ ∃ R ∈ D, x ∈ R := by
  let U : Set B := ⋃ R ∈ D, (R : Set B)
  have hU : IsRoundIdeal A U := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b hba ha
      simp only [U, mem_iUnion] at ha ⊢
      obtain ⟨R, hRD, haR⟩ := ha
      exact ⟨R, hRD, R.isRoundIdeal.1 hba haR⟩
    · obtain ⟨R, hRD⟩ := hne
      obtain ⟨a, ha⟩ := R.isRoundIdeal.2.1
      exact ⟨a, mem_biUnion hRD ha⟩
    · intro a b ha hb
      simp only [U, mem_iUnion] at ha hb
      obtain ⟨R₁, hR₁, ha₁⟩ := ha
      obtain ⟨R₂, hR₂, hb₂⟩ := hb
      obtain ⟨R₃, hR₃, h₁₃, h₂₃⟩ := hdir R₁ hR₁ R₂ hR₂
      obtain ⟨z, hz, haz, hbz⟩ := R₃.isRoundIdeal.2.2 (h₁₃ ha₁) (h₂₃ hb₂)
      exact ⟨z, mem_biUnion hR₃ hz, haz, hbz⟩
  have hlub : IsLUB D (⟨U, hU⟩ : RoundIdeal A) :=
    ⟨fun R hR a ha ↦ mem_biUnion hR ha, fun S hS a ha ↦ by
      rcases mem_iUnion₂.mp ha with ⟨R, hR, haR⟩
      exact (roundIdeal_le_iff.mp (hS hR)) haR⟩
  rw [dSup_eq_of_isLUB hne hdir hlub]
  exact ⟨fun h ↦ by rcases mem_iUnion₂.mp h with ⟨R, hR, hx⟩; exact ⟨R, hR, hx⟩,
    fun ⟨R, hR, hx⟩ ↦ mem_biUnion hR hx⟩

/-- Proposition `AbsBasisPPT` (iii) (`main.tex:141`): each round ideal `R` is the directed supremum
of `{ ↓_≺ x | x ∈ R }`. -/
theorem isLUB_principalRoundIdeals {B : Type*} {A : AbstractBasis B} (R : RoundIdeal A) :
    (principalRoundIdeal A '' (R : Set B)).Nonempty ∧
      DirectedOn (· ≤ ·) (principalRoundIdeal A '' (R : Set B)) ∧
      IsLUB (principalRoundIdeal A '' (R : Set B)) R := by
  refine ⟨R.isRoundIdeal.2.1.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hxz, hyz⟩ := R.isRoundIdeal.2.2 hx hy
    exact ⟨principalRoundIdeal A z, ⟨z, hz, rfl⟩,
      principalRoundIdeal_mono hxz, principalRoundIdeal_mono hyz⟩
  · rintro _ ⟨x, hx, rfl⟩ y hy
    exact R.isRoundIdeal.1 hy hx
  · intro S hS x hx
    obtain ⟨z, hz, hxz, _⟩ := R.isRoundIdeal.2.2 hx hx
    exact hS ⟨z, hz, rfl⟩ hxz

/-- Proposition `AbsBasisPPT` (iv) (`main.tex:142`): `R₁ ≪ R₂` in `RId(B, ≺)` iff there is
`x ∈ R₂` such that `R₁ ⊆ ↓_≺ x`. -/
theorem roundIdeal_wayBelow_iff {B : Type*} {A : AbstractBasis B} {R₁ R₂ : RoundIdeal A} :
    WayBelow R₁ R₂ ↔ ∃ x ∈ R₂, R₁ ≤ principalRoundIdeal A x := by
  constructor
  · intro h
    obtain ⟨hne, hdir, hlub⟩ := isLUB_principalRoundIdeals R₂
    obtain ⟨_, ⟨x, hx, rfl⟩, hle⟩ := h hne hdir hlub le_rfl
    exact ⟨x, hx, hle⟩
  · rintro ⟨x, hx, hle⟩ D S hne hdir hDS hR₂S
    have hS : S = dSup D hne hdir := (dSup_eq_of_isLUB hne hdir hDS).symm
    have hxS : x ∈ dSup D hne hdir := hS ▸ hR₂S hx
    rw [mem_dSup_roundIdeal_iff] at hxS
    obtain ⟨R, hRD, hxR⟩ := hxS
    refine ⟨R, hRD, fun y hy ↦ R.isRoundIdeal.1 (hle hy) hxR⟩

/-- Proposition `AbsBasisPPT` (v) (`main.tex:143`): `↓_≺ x ≪ R` for each `x ∈ R`. -/
theorem principalRoundIdeal_wayBelow {B : Type*} {A : AbstractBasis B} {R : RoundIdeal A}
    {x : B} (hx : x ∈ R) : WayBelow (principalRoundIdeal A x) R :=
  roundIdeal_wayBelow_iff.mpr ⟨x, hx, le_rfl⟩

/-- Proposition `AbsBasisPPT` (i) (`main.tex:139`): `RId(B, ≺)` has basis `{ ↓_≺ x | x ∈ B }`. -/
theorem isBasis_principalRoundIdeals {B : Type*} (A : AbstractBasis B) :
    IsBasis (range (principalRoundIdeal A)) := by
  refine isBasis_of_directed_subsets (fun R ↦ principalRoundIdeal A '' (R : Set B)) ?_ ?_ ?_ ?_
  · rintro R _ ⟨x, hx, rfl⟩
    exact ⟨principalRoundIdeal_wayBelow hx, mem_range_self x⟩
  · exact fun R ↦ (isLUB_principalRoundIdeals R).1
  · exact fun R ↦ (isLUB_principalRoundIdeals R).2.1
  · exact fun R ↦ (isLUB_principalRoundIdeals R).2.2

/-- Proposition `AbsBasisPPT` (i) (`main.tex:139`): `RoundIdeal A` is a domain. -/
instance instIsDomainRoundIdeal {B : Type*} {A : AbstractBasis B} : IsDomain (RoundIdeal A) where
  toIsDcpo := inferInstance
  toIsContinuousPoset :=
    isContinuousPoset_iff_exists_basis.mpr ⟨_, isBasis_principalRoundIdeals A⟩

end AbstractBasis

section OneStepAndBasisExtension

/-- The one-step property of a poset (`main.tex:508-511`, Zou 2018): for every subset `S`,
its Scott closure equals `𝒟_s(↓ S)`. -/
@[expose] def HasOneStepProperty (α : Type*) [PartialOrder α] : Prop :=
  ∀ S : Set α, scottClosure S = dirSupImage (lowerClosure S : Set α)

/-- Every domain has the one-step property (`main.tex:513-516`, Zou 2018). -/
theorem IsDomain.hasOneStepProperty (α : Type*) [PartialOrder α] [IsDomain α] :
    HasOneStepProperty α := by
  intro S
  refine Subset.antisymm ?_ ?_
  · refine scottClosure_minimal ?_ ⟨?_, ?_⟩
    · exact (subset_lowerClosure (s := S)).trans (subset_dirSupImage _)
    · intro x y hxy hx
      rcases hx with ⟨D, hDS, hDne, hDdir, hDlub⟩
      have hwb_sub : wayBelowSet y ⊆ (lowerClosure S : Set α) := by
        intro w hw
        obtain ⟨d, hd, hwd⟩ := hw hDne hDdir hDlub hxy
        exact (lowerClosure S).lower hwd (hDS hd)
      exact ⟨wayBelowSet y, hwb_sub, IsContinuousPoset.wayBelow_nonempty y,
        IsContinuousPoset.wayBelow_directed y, IsContinuousPoset.wayBelow_isLUB y⟩
    · intro E hEC hEne hEdir z hElub
      have hwb_sub : wayBelowSet z ⊆ (lowerClosure S : Set α) := by
        intro w hw
        obtain ⟨w', hww', hw'z⟩ := IsContinuousPoset.interpolation hw
        obtain ⟨e, he, hw'e⟩ := hw'z hEne hEdir hElub le_rfl
        obtain ⟨D, hDS, hDne, hDdir, hDlub⟩ := hEC he
        obtain ⟨d, hd, hwd⟩ := hww' hDne hDdir hDlub hw'e
        exact (lowerClosure S).lower hwd (hDS hd)
      exact ⟨wayBelowSet z, hwb_sub, IsContinuousPoset.wayBelow_nonempty z,
        IsContinuousPoset.wayBelow_directed z, IsContinuousPoset.wayBelow_isLUB z⟩
  · rintro a ⟨D, hDS, hDne, hDdir, hDlub⟩
    have hcl := isScottClosed_scottClosure S
    refine hcl.2 (hDS.trans ?_) hDne hDdir hDlub
    rintro x ⟨s, hs, hxs⟩
    exact hcl.1 hxs (subset_scottClosure S hs)

/-- Given a poset `L`, a basis `B` of `L`, and an order-preserving map `f : B → M` into a dcpo
`M`, the extension `τ(f)(x) = ⊔ f(↡ x ∩ B)` (`main.tex:518-522`, Goubault-Larrecq 2013). -/
noncomputable def basisExtend {L M : Type*} [PartialOrder L] [PartialOrder M]
    [IsDcpo M] {B : Set L} (hB : IsBasis B) (f : B → M) (hf : Monotone f) (x : L) : M :=
  dSup (f '' { b : B | b.1 ∈ wayBelowSet x })
    (by
      obtain ⟨y, hyx, hyB⟩ := (hB x).1
      exact ⟨f ⟨y, hyB⟩, ⟨⟨y, hyB⟩, hyx, rfl⟩⟩)
    (by
      refine directedOn_image.mpr ?_
      intro a ha b hb
      obtain ⟨c, ⟨hcx, hcB⟩, hac, hbc⟩ := (hB x).2.1 a.1 ⟨ha, a.2⟩ b.1 ⟨hb, b.2⟩
      exact ⟨⟨c, hcB⟩, hcx, hf hac, hf hbc⟩)

/-- `basisExtend` computes the `dSup` of `f` on any cofinal subset of `↡ x ∩ B`. -/
theorem basisExtend_eq_dSup_of_cofinal {L M : Type*} [PartialOrder L]
    [PartialOrder M] [IsDcpo M] {B : Set L} (hB : IsBasis B) {f : B → M} (hf : Monotone f)
    {x : L} {C : Set B}
    (hCsub : ∀ b ∈ C, b.1 ∈ wayBelowSet x)
    (hCcof : ∀ b : B, b.1 ∈ wayBelowSet x → ∃ c ∈ C, b ≤ c)
    (hCne : C.Nonempty) (hCdir : DirectedOn (· ≤ ·) C) :
    basisExtend hB f hf x =
      dSup (f '' C) (hCne.image f) (directedOn_image.mpr (hCdir.mono fun _ _ h ↦ hf h)) := by
  refine (dSup_eq_of_cofinal ?_ ?_ _ _ _ _).symm
  · exact image_mono hCsub
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hbc⟩ := hCcof b hb
    exact ⟨f c, ⟨c, hc, rfl⟩, hf hbc⟩

/-- Lemma `ExtMapFromBas` (`main.tex:518-522`, part 1): `τ(f)` is Scott continuous. -/
theorem basisExtend_scottContinuous {L M : Type*} [PartialOrder L] [PartialOrder M]
    [IsDcpo M] {B : Set L} (hB : IsBasis B) {f : B → M} (hf : Monotone f) :
    ScottContinuous (basisExtend hB f hf) := by
  intro D hDne hDdir s hDs
  have hmono : Monotone (basisExtend hB f hf) := by
    intro x y hxy
    refine dSup_mono _ _ _ _ (image_mono fun b hb ↦ WayBelow.trans_le hb hxy)
  refine ⟨fun m hm ↦ ?_, fun u hu ↦ ?_⟩
  · rcases hm with ⟨d, hd, rfl⟩
    exact hmono (hDs.1 hd)
  · refine dSup_le _ _ ?_
    rintro _ ⟨b, hb, rfl⟩
    have hcof := isBasis_iUnion_cofinal hB hDne hDdir hDs
      (fun d ↦ wayBelowSet d ∩ B) (fun _ _ ↦ Subset.rfl) (fun _ _ x hx ↦ ⟨x, hx, le_rfl⟩)
    obtain ⟨y, hyU, hby⟩ := hcof.2 ⟨hb, b.2⟩
    simp only [mem_iUnion] at hyU
    obtain ⟨d, hd, hyd, hyB⟩ := hyU
    have hfb : f b ≤ f ⟨y, hyB⟩ := hf hby
    have hfd : f ⟨y, hyB⟩ ≤ basisExtend hB f hf d :=
      le_dSup _ _ ⟨⟨y, hyB⟩, hyd, rfl⟩
    exact (hfb.trans hfd).trans (hu ⟨d, hd, rfl⟩)

/-- Lemma `ExtMapFromBas` (`main.tex:518-522`, part 2): `τ(f)(b) ≤ f(b)` for all `b ∈ B`. -/
theorem basisExtend_le {L M : Type*} [PartialOrder L] [PartialOrder M] [IsDcpo M]
    {B : Set L} (hB : IsBasis B) {f : B → M} (hf : Monotone f) (b : B) :
    basisExtend hB f hf b.1 ≤ f b := by
  refine dSup_le _ _ ?_
  rintro _ ⟨c, hc, rfl⟩
  exact hf hc.le

/-- Lemma `ExtMapFromBas` (`main.tex:518-522`, part 3): `τ(f)` is the greatest Scott-continuous
map `g : L → M` with `g(b) ≤ f(b)` for all `b ∈ B`. -/
theorem basisExtend_greatest {L M : Type*} [PartialOrder L] [PartialOrder M]
    [IsDcpo M] {B : Set L} (hB : IsBasis B) {f : B → M} (hf : Monotone f) {g : L → M}
    (hg : ScottContinuous g) (hgb : ∀ b : B, g b.1 ≤ f b) (x : L) :
    g x ≤ basisExtend hB f hf x := by
  obtain ⟨hne, hdir, hlub⟩ := hB x
  have hglub := hg hne hdir hlub
  refine hglub.2 ?_
  rintro _ ⟨y, ⟨hyx, hyB⟩, rfl⟩
  exact (hgb ⟨y, hyB⟩).trans (le_dSup _ _ ⟨⟨y, hyB⟩, hyx, rfl⟩)

/-- Remark `ConstCondTransToBasis` (part 1, `main.tex:529-531`): consistency transfers to a basis
`B` of a domain `D`. -/
theorem consistent_transfer_to_basis {D : Type*} [PartialOrder D] {B : Set D}
    (hB : IsBasis B) {x y z : D} (hxz : x ≤ z) (hyz : y ≤ z)
    {bx by_ : D} (hbx : bx ∈ wayBelowSet x ∩ B) (hby : by_ ∈ wayBelowSet y ∩ B) :
    ∃ bz ∈ wayBelowSet z ∩ B, bx ≤ bz ∧ by_ ≤ bz :=
  (hB z).2.1 bx ⟨hbx.1.trans_le hxz, hbx.2⟩ by_ ⟨hby.1.trans_le hyz, hby.2⟩

/-- Remark `ConstCondTransToBasis` (part 2, `main.tex:533`): consistency transfers from round
ideals to the abstract basis. -/
theorem consistent_transfer_to_abstractBasis {B : Type*} {A : AbstractBasis B}
    {R₁ R₂ R₃ : RoundIdeal A} (h₁₃ : R₁ ≤ R₃) (h₂₃ : R₂ ≤ R₃)
    {x y : B} (hx : x ∈ R₁) (hy : y ∈ R₂) :
    ∃ z ∈ R₃, A.rel x z ∧ A.rel y z :=
  R₃.isRoundIdeal.2.2 (h₁₃ hx) (h₂₃ hy)

end OneStepAndBasisExtension

end Papers.arxiv_2503_06036
