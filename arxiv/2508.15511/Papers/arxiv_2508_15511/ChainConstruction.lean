module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.Lattice
public import Papers.arxiv_2508_15511.ConvexGeometry
public import Papers.arxiv_2508_15511.ModelTheory

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Order.WithBot
import Mathlib.Tactic.FinCases

/-!
# Chain Construction, Example 5.1, Direct Limit, and Section 5 Errata Counterexamples

Formalizes Section 5 (`\label{chapter_4}`, lines 252–346) of Adam Mata, *"Infinite convex
geometries with lower semi-modularity and join semi-distributivity"* (`arXiv:2508.15511`), inside
`namespace Papers.arxiv_2508_15511` using standard Lean axioms.

## Main declarations

- `appendTopLinearOrder`, `prependBotLinearOrder`, `prependBotRevLinearOrder`, `extChains`,
  `extUnreversedChains`, `extReversedChains`, `image_some_ssubset_extChains`: one-step `Option X`
  chain extensions and strict closed-set inclusion.
- `extUnreversedLatticeHom`, `extUnreversedEmbedding`: repaired lattice embedding for the
  unreversed one-step extension.
- `fin3ThreeChains`, `reversedExt_not_latticeHom`, `fin2TwoChains`, `convexDim_fin2TwoChains`,
  `convexDim_extUnreversedChains_fin2`, `convexDim_extReversedChains_fin2`: Section 5 errata
  counterexamples.
- `card_le_convexDim_of_infIrred_antichain`: general `InfIrred` antichain lower bound on
  `convexDim`.
- `exampleChainRank`, `exampleChainOrders`, `exampleChainFamily`, `exampleG1`, `exampleG2`,
  `exampleG3`, `mem_exampleG1_iff`, `mem_exampleG2_iff`, `mem_exampleG3_iff`,
  `convexDim_exampleG1`, `convexDim_exampleG2`, `convexDim_exampleG3`,
  `convexDim_exampleChainFamily_succ`, `unbounded_convexDim_exampleChainFamily`: Example 5.1
  and exact convex dimensions.
- `exampleChainEmb`, `exampleChainDirectLimit`, `exampleChainDirectLimitOf`,
  `exampleChainSubstructure`, `iSup_exampleChainSubstructure`, `exampleChainUnionDirectLimitEquiv`:
  direct limit and Remark 5.3 isomorphism with the union of substructures.

## Source correspondence

In `Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`
(`arXiv:2508.15511`), Section 5 (lines 252–346):
- Lines 267–284: `extChains`, `extUnreversedChains`, `extUnreversedEmbedding`,
  `image_some_ssubset_extChains`.
- Lines 292–324 (Example 5.1): `exampleChainOrders`, `exampleChainFamily`, `exampleG1`,
  `exampleG2`, `exampleG3`, `mem_exampleG1_iff`, `mem_exampleG2_iff`, `mem_exampleG3_iff`,
  `convexDim_exampleChainFamily_succ`, `unbounded_convexDim_exampleChainFamily`.
- Lines 326–346 (Def. 5.2 & Remark 5.3): `exampleChainEmb`, `exampleChainDirectLimit`,
  `exampleChainSubstructure`, `exampleChainUnionDirectLimitEquiv`.

## Formalization Notes

- **Section 5, reversed chain 1 (lines 274, 281)**: under `extReversedChains fin3ThreeChains 0`,
  `Option.some '' ·` fails to preserve joins (`reversedExt_not_latticeHom`); using
  `extUnreversedChains` yields `extUnreversedEmbedding`.
- **Section 5, convex dimension increment (lines 280, 302–321)**: `fin2TwoChains` and both
  one-step extensions have `convexDim = 2` (`convexDim_extUnreversedChains_fin2`,
  `convexDim_extReversedChains_fin2`); in Example 5.1, `convexDim exampleG2 = 2` and
  `convexDim exampleG3 = 3` (`convexDim_exampleChainFamily_succ`).
-/

public section
namespace Papers.arxiv_2508_15511
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. One-Step Chain Extensions on `Option X` -/

section OneStepExtension
variable {X : Type*}

section SingleOrder
variable (l : LinearOrder X)

/-- Linear order on `Option X` extending `l` with `none` strictly above every `some x`. -/
@[instance_reducible] def appendTopLinearOrder : LinearOrder (Option X) :=
  let _ := l; LinearOrder.lift' (Option.elim · (⊤ : WithTop X) WithTop.some)
    (by rintro (_ | x) (_ | y) h <;> simp_all)
theorem appendTopLinearOrder_def : appendTopLinearOrder l = let _ := l; LinearOrder.lift'
    (Option.elim · (⊤ : WithTop X) WithTop.some) (by rintro (_ | x) (_ | y) h <;> simp_all) :=
  by rfl
@[simp] theorem appendTopLinearOrder_le_none (a : Option X) :
    (appendTopLinearOrder l).le a none := let _ := l; le_top (α := WithTop X)
@[simp, grind =] theorem appendTopLinearOrder_none_le_iff (a : Option X) :
    (appendTopLinearOrder l).le none a ↔ a = none := by
  let _ := l; cases a with | none => simp | some _ => change (⊤ : WithTop X) ≤ _ ↔ _; simp
@[simp, grind =] theorem appendTopLinearOrder_le_some_some (x y : X) :
    (appendTopLinearOrder l).le (some x) (some y) ↔ l.le x y := let _ := l; WithTop.coe_le_coe
@[simp, grind =] theorem appendTopLinearOrder_lt_some_some (x y : X) :
    (appendTopLinearOrder l).lt (some x) (some y) ↔ l.lt x y := let _ := l; WithTop.coe_lt_coe
@[simp] theorem appendTopLinearOrder_some_lt_none (x : X) :
    (appendTopLinearOrder l).lt (some x) none := let _ := l; WithTop.coe_lt_top x
theorem appendTopLinearOrder_le_iff (a b : Option X) : (appendTopLinearOrder l).le a b ↔
    match a, b with | _, none => True | none, some _ => False | some x, some y => l.le x y := by
  cases a <;> cases b <;> simp

/-- Linear order on `Option X` extending `l` with `none` strictly below every `some x`. -/
@[instance_reducible] def prependBotLinearOrder : LinearOrder (Option X) :=
  let _ := l; LinearOrder.lift' (Option.elim · (⊥ : WithBot X) WithBot.some)
    (by rintro (_ | x) (_ | y) h <;> simp_all)
theorem prependBotLinearOrder_def : prependBotLinearOrder l = let _ := l; LinearOrder.lift'
    (Option.elim · (⊥ : WithBot X) WithBot.some) (by rintro (_ | x) (_ | y) h <;> simp_all) :=
  by rfl
@[simp] theorem prependBotLinearOrder_none_le (a : Option X) :
    (prependBotLinearOrder l).le none a := let _ := l; bot_le (α := WithBot X)
@[simp, grind =] theorem prependBotLinearOrder_le_none_iff (a : Option X) :
    (prependBotLinearOrder l).le a none ↔ a = none := by
  let _ := l; cases a with | none => simp | some _ => change (_ : WithBot X) ≤ ⊥ ↔ _; simp
@[simp, grind =] theorem prependBotLinearOrder_le_some_some (x y : X) :
    (prependBotLinearOrder l).le (some x) (some y) ↔ l.le x y := let _ := l; WithBot.coe_le_coe
@[simp, grind =] theorem prependBotLinearOrder_lt_some_some (x y : X) :
    (prependBotLinearOrder l).lt (some x) (some y) ↔ l.lt x y := let _ := l; WithBot.coe_lt_coe
@[simp] theorem prependBotLinearOrder_none_lt_some (x : X) :
    (prependBotLinearOrder l).lt none (some x) := let _ := l; WithBot.bot_lt_coe x
theorem prependBotLinearOrder_le_iff (a b : Option X) : (prependBotLinearOrder l).le a b ↔
    match a, b with | none, _ => True | some _, none => False | some x, some y => l.le x y := by
  cases a <;> cases b <;> simp

/-- Linear order on `Option X` with `none` bottom and `l` reversed on `some`. -/
@[instance_reducible] def prependBotRevLinearOrder : LinearOrder (Option X) :=
  let _ := l; LinearOrder.lift'
    (Option.elim · (⊥ : WithBot Xᵒᵈ) (WithBot.some ∘ OrderDual.toDual))
    (by rintro (_ | x) (_ | y) h <;> simp_all)
theorem prependBotRevLinearOrder_def : prependBotRevLinearOrder l = let _ := l; LinearOrder.lift'
    (Option.elim · (⊥ : WithBot Xᵒᵈ) (WithBot.some ∘ OrderDual.toDual))
    (by rintro (_ | x) (_ | y) h <;> simp_all) := by rfl
@[simp] theorem prependBotRevLinearOrder_none_le (a : Option X) :
    (prependBotRevLinearOrder l).le none a := let _ := l; bot_le (α := WithBot Xᵒᵈ)
@[simp, grind =] theorem prependBotRevLinearOrder_le_none_iff (a : Option X) :
    (prependBotRevLinearOrder l).le a none ↔ a = none := by
  let _ := l; cases a with | none => simp | some _ => change (_ : WithBot Xᵒᵈ) ≤ ⊥ ↔ _; simp
@[simp, grind =] theorem prependBotRevLinearOrder_le_some_some (x y : X) :
    (prependBotRevLinearOrder l).le (some x) (some y) ↔ l.le y x :=
  let _ := l; WithBot.coe_le_coe.trans OrderDual.toDual_le_toDual
@[simp, grind =] theorem prependBotRevLinearOrder_lt_some_some (x y : X) :
    (prependBotRevLinearOrder l).lt (some x) (some y) ↔ l.lt y x :=
  let _ := l; WithBot.coe_lt_coe.trans OrderDual.toDual_lt_toDual
@[simp] theorem prependBotRevLinearOrder_none_lt_some (x : X) :
    (prependBotRevLinearOrder l).lt none (some x) :=
  let _ := l; WithBot.bot_lt_coe (OrderDual.toDual x)
theorem prependBotRevLinearOrder_le_iff (a b : Option X) : (prependBotRevLinearOrder l).le a b ↔
    match a, b with | none, _ => True | some _, none => False | some x, some y => l.le y x := by
  cases a <;> cases b <;> simp

/-- Downset characterization for `appendTopLinearOrder l`. -/
theorem mem_chainDownsets_appendTopLinearOrder_iff (S : Set (Option X)) :
    S ∈ chainDownsets (appendTopLinearOrder l) ↔
      (none ∈ S → S = Set.univ) ∧ Option.some ⁻¹' S ∈ chainDownsets l := by
  refine ⟨fun hS ↦ ⟨fun hn ↦ Set.eq_univ_iff_forall.mpr fun a ↦
    hS (appendTopLinearOrder_le_none l a) hn, fun a b hba ha ↦
    hS ((appendTopLinearOrder_le_some_some l b a).mpr hba) ha⟩, fun ⟨hu, hp⟩ a b hba ha ↦ ?_⟩
  rcases a with _ | x; · exact hu ha ▸ Set.mem_univ b
  rcases b with _ | y; · simp_all
  exact hp ((appendTopLinearOrder_le_some_some l y x).mp hba) ha
/-- Every downset `S ∈ chainDownsets l` pushes forward via `Option.some` to a downset of
`appendTopLinearOrder l`. -/
theorem image_some_mem_chainDownsets_appendTop {S : Set X} (hS : S ∈ chainDownsets l) :
    Option.some '' S ∈ chainDownsets (appendTopLinearOrder l) :=
  (mem_chainDownsets_appendTopLinearOrder_iff l _).mpr
    ⟨fun h ↦ by simp at h, by rwa [Set.preimage_image_eq _ (Option.some_injective X)]⟩
private lemma mem_chainDownsets_bot_aux (l' : LinearOrder (Option X)) (r : X → X → Prop)
    (hb : ∀ a, l'.le none a) (hn : ∀ a, l'.le a none ↔ a = none)
    (hs : ∀ x y, l'.le (some x) (some y) ↔ r x y) (S : Set (Option X)) :
    S ∈ chainDownsets l' ↔ (S.Nonempty → none ∈ S) ∧
      ∀ ⦃a b : X⦄, r b a → a ∈ Option.some ⁻¹' S → b ∈ Option.some ⁻¹' S := by
  refine ⟨fun hS ↦ ⟨fun ⟨a, ha⟩ ↦ hS (hb a) ha, fun a b hba ha ↦ hS ((hs b a).mpr hba) ha⟩,
    fun ⟨hB, hp⟩ a b hba ha ↦ ?_⟩
  rcases b with _ | y; · exact hB ⟨a, ha⟩
  rcases a with _ | x; · simp only [hn] at hba; cases hba
  exact hp ((hs y x).mp hba) ha
/-- Downset characterization for `prependBotLinearOrder l`. -/
theorem mem_chainDownsets_prependBotLinearOrder_iff (S : Set (Option X)) :
    S ∈ chainDownsets (prependBotLinearOrder l) ↔
      (S.Nonempty → none ∈ S) ∧ Option.some ⁻¹' S ∈ chainDownsets l :=
  mem_chainDownsets_bot_aux _ _ (prependBotLinearOrder_none_le l)
    (prependBotLinearOrder_le_none_iff l) (prependBotLinearOrder_le_some_some l) S
/-- Downset characterization for `prependBotRevLinearOrder l`. -/
theorem mem_chainDownsets_prependBotRevLinearOrder_iff (S : Set (Option X)) :
    S ∈ chainDownsets (prependBotRevLinearOrder l) ↔ (S.Nonempty → none ∈ S) ∧
      ∀ ⦃a b : X⦄, l.le a b → a ∈ Option.some ⁻¹' S → b ∈ Option.some ⁻¹' S :=
  mem_chainDownsets_bot_aux _ (fun x y ↦ l.le y x) (prependBotRevLinearOrder_none_le l)
    (prependBotRevLinearOrder_le_none_iff l) (prependBotRevLinearOrder_le_some_some l) S
end SingleOrder

section ExtChains
variable {k : ℕ} (L : Fin k → LinearOrder X)

/-- One-step chain extension placing `none` at the top of each `L i` and appending `lNew`. -/
@[instance_reducible] def extChains (lNew : LinearOrder (Option X)) :
    Fin (k + 1) → LinearOrder (Option X) := Fin.snoc (fun i ↦ appendTopLinearOrder (L i)) lNew
theorem extChains_def (lNew : LinearOrder (Option X)) :
    extChains L lNew = Fin.snoc (fun i ↦ appendTopLinearOrder (L i)) lNew := by rfl
@[simp, grind =] theorem extChains_castSucc (lNew : LinearOrder (Option X)) (i : Fin k) :
    extChains L lNew i.castSucc = appendTopLinearOrder (L i) := Fin.snoc_castSucc _ _ _
@[simp, grind =] theorem extChains_last (lNew : LinearOrder (Option X)) :
    extChains L lNew (Fin.last k) = lNew := Fin.snoc_last _ _
/-- Repaired unreversed one-step extension appending `prependBotLinearOrder (L i₀)`. -/
@[instance_reducible] def extUnreversedChains (i₀ : Fin k) :
    Fin (k + 1) → LinearOrder (Option X) := extChains L (prependBotLinearOrder (L i₀))
theorem extUnreversedChains_def (i₀ : Fin k) :
    extUnreversedChains L i₀ = extChains L (prependBotLinearOrder (L i₀)) := by rfl
@[simp, grind =] theorem extUnreversedChains_castSucc (i₀ i : Fin k) :
    extUnreversedChains L i₀ i.castSucc = appendTopLinearOrder (L i) := extChains_castSucc L _ i
@[simp, grind =] theorem extUnreversedChains_last (i₀ : Fin k) :
    extUnreversedChains L i₀ (Fin.last k) = prependBotLinearOrder (L i₀) := extChains_last L _
/-- Literal reversed one-step extension appending `prependBotRevLinearOrder (L i₀)`. -/
@[instance_reducible] def extReversedChains (i₀ : Fin k) :
    Fin (k + 1) → LinearOrder (Option X) := extChains L (prependBotRevLinearOrder (L i₀))
theorem extReversedChains_def (i₀ : Fin k) :
    extReversedChains L i₀ = extChains L (prependBotRevLinearOrder (L i₀)) := by rfl
@[simp, grind =] theorem extReversedChains_castSucc (i₀ i : Fin k) :
    extReversedChains L i₀ i.castSucc = appendTopLinearOrder (L i) := extChains_castSucc L _ i
@[simp, grind =] theorem extReversedChains_last (i₀ : Fin k) :
    extReversedChains L i₀ (Fin.last k) = prependBotRevLinearOrder (L i₀) := extChains_last L _

private lemma image_mem_chainsGeneratedFamily {X₀ Y₀ : Type*} {ι ι' : Sort*}
    {L₁ : ι → LinearOrder X₀} {L₂ : ι' → LinearOrder Y₀} [Nonempty ι] {f : X₀ → Y₀}
    (hf : Function.Injective f)
    (hfL : ∀ i {S}, S ∈ chainDownsets (L₁ i) → f '' S ∈ chainsGeneratedFamily L₂)
    {A : Set X₀} (hA : A ∈ chainsGeneratedFamily L₁) : f '' A ∈ chainsGeneratedFamily L₂ := by
  obtain ⟨B, hB, rfl⟩ := hA; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hB' := Set.insert_subset (Set.mem_iUnion.mpr ⟨i₀, univ_mem_chainDownsets _⟩) hB
  rw [show f '' ⋂₀ B = ⋂₀ ((f '' ·) '' insert Set.univ B) by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩ _ ⟨S, hS, rfl⟩
      exact ⟨x, hS.elim (· ▸ trivial) (Set.mem_sInter.mp hx _), rfl⟩
    · intro hy; obtain ⟨x, _, rfl⟩ := hy _ ⟨Set.univ, Set.mem_insert _ _, rfl⟩
      exact ⟨x, fun S hS ↦
        let ⟨z, hz, he⟩ := hy _ ⟨S, Set.mem_insert_of_mem _ hS, rfl⟩; hf he ▸ hz, rfl⟩]
  exact sInter_mem_chainsGeneratedFamily L₂ fun _ ⟨S, hS, hE⟩ ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp (hB' hS); hE ▸ hfL i hi

private lemma preimage_mem_chainsGeneratedFamily {X₀ Y₀ : Type*} {ι ι' : Sort*}
    {L₁ : ι → LinearOrder X₀} {L₂ : ι' → LinearOrder Y₀} {f : X₀ → Y₀}
    (hfL : ∀ j {S}, S ∈ chainDownsets (L₂ j) → f ⁻¹' S ∈ chainsGeneratedFamily L₁)
    {V : Set Y₀} (hV : V ∈ chainsGeneratedFamily L₂) (hSub : V ⊆ Set.range f) :
    ∃ A ∈ chainsGeneratedFamily L₁, f '' A = V := by
  obtain ⟨B, hB, rfl⟩ := hV; refine ⟨f ⁻¹' ⋂₀ B, ?_, Set.image_preimage_eq_iff.mpr hSub⟩
  rw [show f ⁻¹' ⋂₀ B = ⋂₀ ((f ⁻¹' ·) '' B) by ext x; simp]
  exact sInter_mem_chainsGeneratedFamily L₁ fun _ ⟨S, hSB, hE⟩ ↦
    let ⟨j, hj⟩ := Set.mem_iUnion.mp (hB hSB); hE ▸ hfL j hj

/-- Whenever `[NeZero k]`, `Option.some '' A` is closed in `extChains L lNew`. -/
theorem image_some_mem_extChains [NeZero k] (lNew : LinearOrder (Option X))
    {A : Set X} (hA : A ∈ chainsGeneratedFamily L) :
    Option.some '' A ∈ chainsGeneratedFamily (extChains L lNew) :=
  let _ : Nonempty (Fin k) := ⟨0⟩
  image_mem_chainsGeneratedFamily (Option.some_injective X) (fun i _ hS ↦
    chainDownsets_subset_chainsGeneratedFamily _ i.castSucc
      (extChains_castSucc L lNew i ▸ image_some_mem_chainDownsets_appendTop (L i) hS)) hA
/-- Whenever `none` is bottom in `lNew`, `{none}` is closed in `extChains L lNew`. -/
theorem singleton_none_mem_extChains {lNew : LinearOrder (Option X)}
    (hbot : ∀ x : X, lNew.le none (some x)) :
    ({none} : Set (Option X)) ∈ chainsGeneratedFamily (extChains L lNew) := by
  refine chainDownsets_subset_chainsGeneratedFamily (extChains L lNew) (Fin.last k) ?_
  rw [extChains_last]
  intro _ b hba ha
  rw [Set.mem_singleton_iff] at ha ⊢
  subst ha
  rcases b with _ | x
  · rfl
  · let _ := lNew; exact absurd (le_antisymm (hbot x) hba) (by simp)
/-- Strict inclusion `(Option.some '' ·) '' chainsGeneratedFamily L ⊂
chainsGeneratedFamily (extChains L lNew)` whenever `[NeZero k]` and `none` is bottom in `lNew`. -/
theorem image_some_ssubset_extChains [NeZero k] {lNew : LinearOrder (Option X)}
    (hbot : ∀ x : X, lNew.le none (some x)) :
    (Option.some '' ·) '' chainsGeneratedFamily L ⊂ chainsGeneratedFamily (extChains L lNew) := by
  refine Set.ssubset_iff_subset_ne.mpr
    ⟨fun _ ⟨A, hA, hEq⟩ ↦ hEq ▸ image_some_mem_extChains _ _ hA, fun hEq ↦ ?_⟩
  obtain ⟨_, -, hAeq⟩ : ({none} : Set (Option X)) ∈ _ := hEq ▸ singleton_none_mem_extChains L hbot
  exact absurd (hAeq.symm ▸ Set.mem_singleton none) (by simp)
/-- Upper bound `convexDim (chainsGeneratedFamily (extChains L lNew)) ≤ k + 1`. -/
theorem convexDim_extChains_le (lNew : LinearOrder (Option X)) :
    convexDim (chainsGeneratedFamily (extChains L lNew)) ≤ k + 1 :=
  convexDim_le_of_eq_chainsGeneratedFamily (extChains L lNew) rfl
end ExtChains
end OneStepExtension

/-! ### 2. Repaired Lattice Embedding for `extUnreversedChains` -/

section UnreversedEmbedding
variable {X : Type*}

private lemma closedSet_sup_image_eq {α β : Type*} {C₁ : Set (Set α)} {C₂ : Set (Set β)}
    [IsGroundedClosureSystem C₁] [IsGroundedClosureSystem C₂] {f : α → β}
    (hf : Function.Injective f) (hImg : ∀ {A : Set α}, A ∈ C₁ → f '' A ∈ C₂)
    (hR : Set.range f ∈ C₂) (hP : ∀ {V : Set β}, V ∈ C₂ → V ⊆ Set.range f → ∃ A ∈ C₁, f '' A = V)
    (A B : ClosedSet C₁) :
    ((⟨f '' A, hImg A.coe_mem⟩ ⊔ ⟨f '' B, hImg B.coe_mem⟩ : ClosedSet C₂) : Set β) =
      f '' ((A ⊔ B : ClosedSet C₁) : Set α) := by
  let iA : ClosedSet C₂ := ⟨f '' A, hImg A.coe_mem⟩
  let iB : ClosedSet C₂ := ⟨f '' B, hImg B.coe_mem⟩
  obtain ⟨D, hD, hDeq⟩ := hP (iA ⊔ iB).coe_mem <| sup_le (a := iA) (b := iB)
    (c := (⟨Set.range f, hR⟩ : ClosedSet C₂)) (Set.image_subset_range f _)
    (Set.image_subset_range f _)
  have hm (X₀ : ClosedSet C₁)
      (h : (⟨f '' (X₀ : Set α), hImg X₀.coe_mem⟩ : ClosedSet C₂) ≤ iA ⊔ iB) : (X₀ : Set α) ⊆ D :=
    fun _ hx ↦ let ⟨_, hyD, hyx⟩ := hDeq ▸ ClosedSet.le_iff_subset.mp h ⟨_, hx, rfl⟩; hf hyx ▸ hyD
  exact Set.Subset.antisymm (sup_le (a := iA) (b := iB)
      (c := (⟨f '' (A ⊔ B : ClosedSet C₁), hImg (A ⊔ B).coe_mem⟩ : ClosedSet C₂))
      (Set.image_mono (le_sup_left : A ≤ A ⊔ B)) (Set.image_mono (le_sup_right : B ≤ A ⊔ B)))
    (hDeq ▸ Set.image_mono (sup_le (a := A) (b := B)
      (c := (⟨D, hD⟩ : ClosedSet C₁)) (hm A le_sup_left) (hm B le_sup_right)))

/-- Any closed set of `extUnreversedChains` in `Set.range Option.some` is `Option.some '' A`. -/
theorem mem_extUnreversedChains_subset_range_iff {k : ℕ} (L : Fin k → LinearOrder X)
    (i₀ : Fin k) {V : Set (Option X)} (hV : V ⊆ Set.range Option.some) :
    V ∈ chainsGeneratedFamily (extUnreversedChains L i₀) ↔
      ∃ A ∈ chainsGeneratedFamily L, Option.some '' A = V := by
  have _ : NeZero k := ⟨Nat.ne_of_gt i₀.pos⟩
  refine ⟨fun hVmem ↦ preimage_mem_chainsGeneratedFamily (fun j _ hj ↦ ?_) hVmem hV,
    fun ⟨A, hA, hEq⟩ ↦ hEq ▸ image_some_mem_extChains L _ hA⟩
  induction j using Fin.lastCases with
  | last => rw [extUnreversedChains_last, mem_chainDownsets_prependBotLinearOrder_iff] at hj
            exact chainDownsets_subset_chainsGeneratedFamily L i₀ hj.2
  | cast i => rw [extUnreversedChains_castSucc, mem_chainDownsets_appendTopLinearOrder_iff] at hj
              exact chainDownsets_subset_chainsGeneratedFamily L i hj.2

/-- Canonical `LatticeHom` embedding `ClosedSet (chainsGeneratedFamily L)` into
`ClosedSet (chainsGeneratedFamily (extUnreversedChains L i₀))` via `A ↦ Option.some '' A`. -/
def extUnreversedLatticeHom {k : ℕ} [NeZero k] (L : Fin k → LinearOrder X) (i₀ : Fin k) :
    LatticeHom (ClosedSet (chainsGeneratedFamily L))
      (ClosedSet (chainsGeneratedFamily (extUnreversedChains L i₀))) where
  toFun A := ⟨Option.some '' (A : Set X), image_some_mem_extChains L _ A.coe_mem⟩
  map_sup' A B := ClosedSet.ext <| (closedSet_sup_image_eq (Option.some_injective X)
    (image_some_mem_extChains L _)
    (Set.image_univ ▸ image_some_mem_extChains L _ (univ_mem_chainsGeneratedFamily L))
    (fun hV hSub ↦ (mem_extUnreversedChains_subset_range_iff L i₀ hSub).mp hV) A B).symm
  map_inf' _ _ := ClosedSet.ext (Set.image_inter (Option.some_injective X))
@[simp, grind =] theorem extUnreversedLatticeHom_apply {k : ℕ} [NeZero k]
    (L : Fin k → LinearOrder X) (i₀ : Fin k) (A : ClosedSet (chainsGeneratedFamily L)) :
    (extUnreversedLatticeHom L i₀ A : Set (Option X)) = Option.some '' (A : Set X) := by rfl
/-- `extUnreversedLatticeHom` is injective. -/
theorem extUnreversedLatticeHom_injective {k : ℕ} [NeZero k] (L : Fin k → LinearOrder X)
    (i₀ : Fin k) : Function.Injective (extUnreversedLatticeHom L i₀) := fun _ _ h ↦
  ClosedSet.ext (Set.image_injective.mpr (Option.some_injective X) (congrArg SetLike.coe h))

/-- Repaired first-order `Language.lattice`-embedding for `extUnreversedChains`. -/
def extUnreversedEmbedding {k : ℕ} [NeZero k] (L : Fin k → LinearOrder X) (i₀ : Fin k) :
    ClosedSet (chainsGeneratedFamily L) ↪[Language.lattice]
      ClosedSet (chainsGeneratedFamily (extUnreversedChains L i₀)) :=
  (Language.latticeEmbeddingEquiv _ _).symm
    ⟨extUnreversedLatticeHom L i₀, extUnreversedLatticeHom_injective L i₀⟩
@[simp, grind =] theorem extUnreversedEmbedding_apply {k : ℕ} [NeZero k]
    (L : Fin k → LinearOrder X) (i₀ : Fin k) (A : ClosedSet (chainsGeneratedFamily L)) :
    (extUnreversedEmbedding L i₀ A : Set (Option X)) = Option.some '' (A : Set X) := by rfl
/-- `extUnreversedEmbedding` sends `⊤` strictly below `⊤` unconditionally. -/
theorem extUnreversedEmbedding_top_lt_top {k : ℕ} [NeZero k] (L : Fin k → LinearOrder X)
    (i₀ : Fin k) : extUnreversedEmbedding L i₀ ⊤ < ⊤ := lt_top_iff_ne_top.mpr fun h ↦ by
  have hn : (none : Option X) ∈ (extUnreversedEmbedding L i₀ ⊤ : Set _) := h ▸ Set.mem_univ _
  simp at hn
end UnreversedEmbedding

/-! ### 3. Section 5 Errata Counterexamples -/

section Section5Errata

private lemma two_le_convexDim_of_singleton_mem {X : Type*} {C : Set (Set X)} {a b : X}
    (hab : a ≠ b) (ha : {a} ∈ C) (hb : {b} ∈ C) :
    ∀ {k : ℕ} (L : Fin k → LinearOrder X), C = chainsGeneratedFamily L → 2 ≤ k := by
  intro k L hL; by_contra! hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rw [hL, chainsGeneratedFamily_of_isEmpty, Set.mem_singleton_iff] at ha
    exact hab (ha.symm ▸ Set.mem_univ b : b ∈ ({a} : Set X)).symm
  · have step : ∀ {u v : X}, u ≠ v → {u} ∈ chainsGeneratedFamily L → (L 0).lt u v := by
      intro u v huv ⟨B, hB, hEq⟩
      have hv : v ∉ ⋂₀ B := fun h ↦ huv (Set.mem_singleton_iff.mp (hEq ▸ h)).symm
      rw [Set.mem_sInter] at hv; push Not at hv; obtain ⟨S, hSB, hvS⟩ := hv
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB); rcases Fin.eq_zero i with rfl; let _ := L 0
      by_contra hnot; exact hvS (hi (le_of_not_gt hnot) ((hEq ▸ Set.mem_singleton u) S hSB))
    let _ := L 0; exact lt_asymm (step hab (hL ▸ ha)) (step hab.symm (hL ▸ hb))

private lemma chainsGeneratedFamily_subset_of_chainDownsets_subset {X : Type*} {ι₁ ι₂ : Sort*}
    {L₁ : ι₁ → LinearOrder X} {L₂ : ι₂ → LinearOrder X}
    (h : ∀ i, chainDownsets (L₁ i) ⊆ chainsGeneratedFamily L₂) :
    chainsGeneratedFamily L₁ ⊆ chainsGeneratedFamily L₂ := fun _ ⟨_, hB, hEq⟩ ↦
  hEq ▸ sInter_mem_chainsGeneratedFamily L₂ fun _ hSB ↦
    let ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB); h i hi

/-- Three chains on `Fin 3` (`0 < 1 < 2`, `1 < 0 < 2`, `2 < 0 < 1`). -/
@[instance_reducible] def fin3ThreeChains (i : Fin 3) : LinearOrder (Fin 3) :=
  LinearOrder.lift' (![ ![ (0 : ℕ), 1, 2 ], ![1, 0, 2], ![1, 2, 0] ] i)
    (by intro x y h; fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all)
theorem fin3ThreeChains_def (i : Fin 3) : fin3ThreeChains i =
    LinearOrder.lift' (![ ![ (0 : ℕ), 1, 2 ], ![1, 0, 2], ![1, 2, 0] ] i)
      (by intro x y h; fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all) := by rfl
private lemma fin3ThreeChains_le_iff (i x y : Fin 3) : (fin3ThreeChains i).le x y ↔
    ![ ![ (0 : ℕ), 1, 2 ], ![1, 0, 2], ![1, 2, 0] ] i x ≤
      ![ ![ (0 : ℕ), 1, 2 ], ![1, 0, 2], ![1, 2, 0] ] i y := Iff.rfl

/-- Under `extReversedChains fin3ThreeChains 0`, `{1}` and `{2}` have join `{0, 1, 2}` in the
original geometry, yet `Option.some '' {1, 2}` is closed in the reversed extension, so
`Option.some '' ·` is not a `LatticeHom`. -/
theorem reversedExt_not_latticeHom :
    ∃ (h1 : ({1} : Set (Fin 3)) ∈ chainsGeneratedFamily fin3ThreeChains)
      (h2 : ({2} : Set (Fin 3)) ∈ chainsGeneratedFamily fin3ThreeChains),
      Option.some '' ({1, 2} : Set (Fin 3)) ∈
        chainsGeneratedFamily (extReversedChains fin3ThreeChains 0) ∧
      (⟨{1}, h1⟩ ⊔ ⟨{2}, h2⟩ : ClosedSet (chainsGeneratedFamily fin3ThreeChains)) = ⊤ ∧
      ((⟨Option.some '' {1}, extReversedChains_def fin3ThreeChains 0 ▸
          image_some_mem_extChains fin3ThreeChains _ h1⟩ ⊔
        ⟨Option.some '' {2}, extReversedChains_def fin3ThreeChains 0 ▸
          image_some_mem_extChains fin3ThreeChains _ h2⟩ :
        ClosedSet (chainsGeneratedFamily (extReversedChains fin3ThreeChains 0))) :
        Set (Option (Fin 3))) = Option.some '' {1, 2} ∧
      ¬ ∃ f : LatticeHom (ClosedSet (chainsGeneratedFamily fin3ThreeChains))
          (ClosedSet (chainsGeneratedFamily (extReversedChains fin3ThreeChains 0))),
          ∀ A, (f A : Set (Option (Fin 3))) = Option.some '' (A : Set (Fin 3)) := by
  have h1 : ({1} : Set (Fin 3)) ∈ chainsGeneratedFamily fin3ThreeChains :=
    chainDownsets_subset_chainsGeneratedFamily _ 1 fun _ b hba ha ↦ by
      rw [Set.mem_singleton_iff] at ha ⊢; subst ha
      rw [fin3ThreeChains_le_iff] at hba; fin_cases b <;> simp_all
  have h2 : ({2} : Set (Fin 3)) ∈ chainsGeneratedFamily fin3ThreeChains :=
    chainDownsets_subset_chainsGeneratedFamily _ 2 fun _ b hba ha ↦ by
      rw [Set.mem_singleton_iff] at ha ⊢; subst ha
      rw [fin3ThreeChains_le_iff] at hba; fin_cases b <;> simp_all
  have h12 : Option.some '' ({1, 2} : Set (Fin 3)) ∈
      chainsGeneratedFamily (extReversedChains fin3ThreeChains 0) := by
    rw [show Option.some '' ({1, 2} : Set (Fin 3)) =
        ({none, some 1, some 2} : Set (Option (Fin 3))) ∩ Set.range Option.some by
      ext x; rcases x with _ | v
      · simp
      · fin_cases v <;> simp]
    refine (isSetConvexGeometry_chainsGeneratedFamily _).inter_mem
      (chainDownsets_subset_chainsGeneratedFamily _ (Fin.last 3) ?_)
      (extReversedChains_def fin3ThreeChains 0 ▸ Set.image_univ ▸
        image_some_mem_extChains fin3ThreeChains _ (univ_mem_chainsGeneratedFamily _))
    rw [extReversedChains_last, mem_chainDownsets_prependBotRevLinearOrder_iff]
    exact ⟨fun _ ↦ by simp, fun a b hab ha ↦ by
      rw [fin3ThreeChains_le_iff] at hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  let s1 : ClosedSet (chainsGeneratedFamily fin3ThreeChains) := ⟨{1}, h1⟩
  let s2 : ClosedSet (chainsGeneratedFamily fin3ThreeChains) := ⟨{2}, h2⟩
  have hSup1 : s1 ⊔ s2 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    change x ∈ ((s1 ⊔ s2 : ClosedSet _) : Set (Fin 3))
    fin_cases x
    · obtain ⟨B, hB, hBeq⟩ := (s1 ⊔ s2).coe_mem; rw [hBeq]; intro S hSB
      obtain ⟨i, hS⟩ := Set.mem_iUnion.mp (hB hSB)
      have h1m : (1 : Fin 3) ∈ ⋂₀ B := by
        rw [← hBeq]; exact (le_sup_left : s1 ≤ s1 ⊔ s2) (by simp [s1])
      have h2m : (2 : Fin 3) ∈ ⋂₀ B := by
        rw [← hBeq]; exact (le_sup_right : s2 ≤ s1 ⊔ s2) (by simp [s2])
      fin_cases i <;> first
        | exact hS ((fin3ThreeChains_le_iff _ 0 _).mpr (by decide)) (h1m S hSB)
        | exact hS ((fin3ThreeChains_le_iff _ 0 _).mpr (by decide)) (h2m S hSB)
    · exact (le_sup_left : s1 ≤ s1 ⊔ s2) (by simp [s1])
    · exact (le_sup_right : s2 ≤ s1 ⊔ s2) (by simp [s2])
  let t1 : ClosedSet (chainsGeneratedFamily (extReversedChains fin3ThreeChains 0)) :=
    ⟨Option.some '' {1},
      extReversedChains_def fin3ThreeChains 0 ▸ image_some_mem_extChains _ _ h1⟩
  let t2 : ClosedSet (chainsGeneratedFamily (extReversedChains fin3ThreeChains 0)) :=
    ⟨Option.some '' {2},
      extReversedChains_def fin3ThreeChains 0 ▸ image_some_mem_extChains _ _ h2⟩
  have hSup2 : ((t1 ⊔ t2 : ClosedSet _) : Set (Option (Fin 3))) = Option.some '' {1, 2} :=
    Set.Subset.antisymm (sup_le (a := t1) (b := t2) (c := ⟨Option.some '' {1, 2}, h12⟩)
      (Set.image_mono (by simp)) (Set.image_mono (by simp))) fun _ ⟨_, hv, hEq⟩ ↦
      hEq ▸ hv.elim (· ▸ (le_sup_left : t1 ≤ t1 ⊔ t2) ⟨1, rfl, rfl⟩)
        (· ▸ (le_sup_right : t2 ≤ t1 ⊔ t2) ⟨2, rfl, rfl⟩)
  refine ⟨h1, h2, h12, hSup1, hSup2, fun ⟨f, hf⟩ ↦ ?_⟩
  have hmap : ((f s1 ⊔ f s2 : ClosedSet _) : Set (Option (Fin 3))) = (f ⊤ : Set _) :=
    congrArg SetLike.coe (by rw [← map_sup, hSup1])
  rw [show f s1 = t1 from ClosedSet.ext (hf s1), show f s2 = t2 from ClosedSet.ext (hf s2),
    hSup2, hf ⊤, ClosedSet.coe_top] at hmap
  have h0 : some (0 : Fin 3) ∈ Option.some '' ({1, 2} : Set (Fin 3)) :=
    hmap ▸ ⟨0, Set.mem_univ 0, rfl⟩
  simp at h0

/-- Canonical pair of chains `(0 < 1)` and `(1 < 0)` on `Fin 2`. -/
@[instance_reducible] def fin2TwoChains (i : Fin 2) : LinearOrder (Fin 2) :=
  LinearOrder.lift' (fun x : Fin 2 ↦ if i = 0 then x.val else 1 - x.val)
    (by intro x y h; fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all)
theorem fin2TwoChains_def (i : Fin 2) :
    fin2TwoChains i = LinearOrder.lift' (fun x : Fin 2 ↦ if i = 0 then x.val else 1 - x.val)
      (by intro x y h; fin_cases i <;> fin_cases x <;> fin_cases y <;> simp_all) := by rfl
private lemma fin2TwoChains_le_iff (i x y : Fin 2) : (fin2TwoChains i).le x y ↔
    (if i = 0 then x.val else 1 - x.val) ≤ (if i = 0 then y.val else 1 - y.val) := Iff.rfl

/-- Every subset of `Fin 2` is closed under `fin2TwoChains`. -/
theorem chainsGeneratedFamily_fin2TwoChains : chainsGeneratedFamily fin2TwoChains = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun S ↦ by
    have hd (i x : Fin 2) (h : ∀ b, (fin2TwoChains i).le b x → b = x) :
        ({x} : Set (Fin 2)) ∈ chainsGeneratedFamily fin2TwoChains :=
      chainDownsets_subset_chainsGeneratedFamily fin2TwoChains i fun _ b hba ha ↦ by
        subst ha; exact h b hba
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · convert univ_mem_chainsGeneratedFamily fin2TwoChains; ext x; fin_cases x <;> simp [*]
    · convert hd 0 0 (fun b h ↦ by rw [fin2TwoChains_le_iff] at h; fin_cases b <;> simp_all)
      ext x; fin_cases x <;> simp [*]
    · convert hd 1 1 (fun b h ↦ by rw [fin2TwoChains_le_iff] at h; fin_cases b <;> simp_all)
      ext x; fin_cases x <;> simp [*]
    · convert (isSetConvexGeometry_chainsGeneratedFamily fin2TwoChains).empty_mem
      ext x; fin_cases x <;> simp [*]

/-- `chainsGeneratedFamily fin2TwoChains` has convex dimension `2`. -/
theorem convexDim_fin2TwoChains : convexDim (chainsGeneratedFamily fin2TwoChains) = 2 := by
  refine le_antisymm (convexDim_le_of_eq_chainsGeneratedFamily fin2TwoChains rfl) ?_
  obtain ⟨L, hL⟩ :=
    (isSetConvexGeometry_chainsGeneratedFamily fin2TwoChains).exists_chains_of_convexDim
  exact two_le_convexDim_of_singleton_mem (by decide : (0 : Fin 2) ≠ 1)
    (chainsGeneratedFamily_fin2TwoChains.symm ▸ Set.mem_univ {0})
    (chainsGeneratedFamily_fin2TwoChains.symm ▸ Set.mem_univ {1}) L hL

private lemma fin2_ext_convexDim_eq_two (lNew : LinearOrder (Option (Fin 2)))
    (j₀ j₁ jDrop : Fin 3) (hIdx : ∀ j : Fin 3, j = j₀ ∨ j = j₁ ∨ j = jDrop)
    (l₀ lDrop : LinearOrder (Fin 2))
    (hj₀ : extChains fin2TwoChains lNew j₀ = appendTopLinearOrder l₀)
    (hjDrop : extChains fin2TwoChains lNew jDrop = appendTopLinearOrder lDrop)
    (x₀ x₁ : Fin 2) (hne : x₀ ≠ x₁) (hle : lDrop.le x₀ x₁)
    (hBot : ({none, some x₀} : Set (Option (Fin 2))) ∈
      chainDownsets (extChains fin2TwoChains lNew j₁)) :
    convexDim (chainsGeneratedFamily (extChains fin2TwoChains lNew)) = 2 := by
  let L := extChains fin2TwoChains lNew
  let L' : Fin 2 → LinearOrder (Option (Fin 2)) := ![L j₀, L j₁]
  have hRange : Set.range (Option.some : Fin 2 → Option (Fin 2)) ∈ chainsGeneratedFamily L' :=
    chainDownsets_subset_chainsGeneratedFamily L' 0 <| by
      change _ ∈ chainDownsets (L j₀)
      rw [show L j₀ = appendTopLinearOrder l₀ from hj₀,
        mem_chainDownsets_appendTopLinearOrder_iff]
      exact ⟨fun h ↦ by simp at h, by rw [Set.preimage_range]; exact univ_mem_chainDownsets _⟩
  have hdisj : ∀ a b c : Fin 2, a ≠ b → c = a ∨ c = b := by decide
  have hSub1 : chainsGeneratedFamily L ⊆ chainsGeneratedFamily L' :=
    chainsGeneratedFamily_subset_of_chainDownsets_subset fun j ↦ by
      rcases hIdx j with rfl | rfl | rfl
      · exact chainDownsets_subset_chainsGeneratedFamily L' 0
      · exact chainDownsets_subset_chainsGeneratedFamily L' 1
      · rw [show L j = appendTopLinearOrder lDrop from hjDrop]; intro S hS
        by_cases hn : (none : Option (Fin 2)) ∈ S
        · exact ((mem_chainDownsets_appendTopLinearOrder_iff _ _).mp hS).1 hn ▸
            univ_mem_chainsGeneratedFamily L'
        · by_cases h1 : some x₁ ∈ S
          · have h0 := hS ((appendTopLinearOrder_le_some_some _ x₀ x₁).mpr hle) h1
            convert hRange; ext x; refine x.casesOn (by simp [hn]) fun v ↦ ?_
            rcases hdisj x₀ x₁ v hne with rfl | rfl <;> simp [h0, h1]
          · by_cases h0 : some x₀ ∈ S
            · convert (isSetConvexGeometry_chainsGeneratedFamily L').inter_mem hRange
                (chainDownsets_subset_chainsGeneratedFamily L' 1 hBot)
              ext x; refine x.casesOn (by simp [hn]) fun v ↦ ?_
              rcases hdisj x₀ x₁ v hne with rfl | rfl <;> simp [h0, h1, hne.symm]
            · convert (isSetConvexGeometry_chainsGeneratedFamily L').empty_mem
              ext x; refine x.casesOn (by simp [hn]) fun v ↦ ?_
              rcases hdisj x₀ x₁ v hne with rfl | rfl <;> simp [h0, h1]
  refine le_antisymm (convexDim_le_of_eq_chainsGeneratedFamily L' (Set.Subset.antisymm hSub1
    (chainsGeneratedFamily_subset_of_chainDownsets_subset fun i ↦ by
      fin_cases i <;> exact chainDownsets_subset_chainsGeneratedFamily L _))) ?_
  obtain ⟨L'', hL''⟩ := (isSetConvexGeometry_chainsGeneratedFamily L).exists_chains_of_convexDim
  exact two_le_convexDim_of_singleton_mem (by simp : some (0 : Fin 2) ≠ some 1)
    (Set.image_singleton ▸ image_some_mem_extChains fin2TwoChains lNew
      (chainsGeneratedFamily_fin2TwoChains.symm ▸ Set.mem_univ {0}))
    (Set.image_singleton ▸ image_some_mem_extChains fin2TwoChains lNew
      (chainsGeneratedFamily_fin2TwoChains.symm ▸ Set.mem_univ {1})) L'' hL''

/-- On `fin2TwoChains`, `extUnreversedChains` still has `convexDim = 2` (not `3`). -/
theorem convexDim_extUnreversedChains_fin2 :
    convexDim (chainsGeneratedFamily (extUnreversedChains fin2TwoChains 0)) = 2 := by
  rw [extUnreversedChains_def]
  refine fin2_ext_convexDim_eq_two _ 1 2 0 (fun j ↦ by fin_cases j <;> simp)
    (fin2TwoChains 1) (fin2TwoChains 0) (extChains_castSucc _ _ 1) (extChains_castSucc _ _ 0)
    0 1 (by decide) ((fin2TwoChains_le_iff 0 0 1).mpr (by decide)) ?_
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, extChains_last,
    mem_chainDownsets_prependBotLinearOrder_iff]
  exact ⟨fun _ ↦ by simp, fun a b hba ha ↦ by
    rw [fin2TwoChains_le_iff] at hba; fin_cases a <;> fin_cases b <;> simp_all⟩

/-- On `fin2TwoChains`, `extReversedChains` also has `convexDim = 2` (not `3`). -/
theorem convexDim_extReversedChains_fin2 :
    convexDim (chainsGeneratedFamily (extReversedChains fin2TwoChains 0)) = 2 := by
  rw [extReversedChains_def]
  refine fin2_ext_convexDim_eq_two _ 0 2 1 (fun j ↦ by fin_cases j <;> simp)
    (fin2TwoChains 0) (fin2TwoChains 1) (extChains_castSucc _ _ 0) (extChains_castSucc _ _ 1)
    1 0 (by decide) ((fin2TwoChains_le_iff 1 1 0).mpr (by decide)) ?_
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, extChains_last,
    mem_chainDownsets_prependBotRevLinearOrder_iff]
  exact ⟨fun _ ↦ by simp, fun a b hab ha ↦ by
    rw [fin2TwoChains_le_iff] at hab; fin_cases a <;> fin_cases b <;> simp_all⟩
end Section5Errata

/-! ### 4. General `InfIrred` Antichain Lower Bound for `convexDim` -/

section ConvexDimLowerBound

private lemma chainDownsets_total {X : Type*} (l : LinearOrder X) {S T : Set X}
    (hS : S ∈ chainDownsets l) (hT : T ∈ chainDownsets l) : S ⊆ T ∨ T ⊆ S := by
  by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
  obtain ⟨⟨_, hxS, hxT⟩, ⟨_, hyT, hyS⟩⟩ := hnot
  rcases l.le_total _ _ with hxy | hyx
  exacts [hxT (hT hxy hyT), hyS (hS hyx hxS)]

private lemma infIrred_exists_mem_of_finset_inf {α : Type*} [Lattice α] [OrderTop α] {a : α}
    (ha : InfIrred a) (s : Finset α) (hs : s.inf id = a) : ∃ d ∈ s, d = a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty] at hs; exact absurd hs.symm ha.ne_top
  | @insert d s' _ ih =>
    rw [Finset.inf_insert, id_eq] at hs; rcases ha.2 hs with rfl | hsinf
    · exact ⟨d, Finset.mem_insert_self d s', rfl⟩
    · obtain ⟨e, he, hea⟩ := ih hsinf; exact ⟨e, Finset.mem_insert_of_mem he, hea⟩

/-- Every meet-irreducible closed set of a finite chain-generated geometry is a chain downset. -/
theorem infIrred_mem_chainDownsets_of_chainsGeneratedFamily {X : Type*} [Finite X] {k : ℕ}
    [NeZero k] (L : Fin k → LinearOrder X) {A : ClosedSet (chainsGeneratedFamily L)}
    (hA : InfIrred A) : ∃ i : Fin k, (A : Set X) ∈ chainDownsets (L i) := by
  classical
  have _ : Fintype X := Fintype.ofFinite X; obtain ⟨B, hB, hAeq⟩ := A.coe_mem
  let S₀ : Finset (ClosedSet (chainsGeneratedFamily L)) :=
    Finset.univ.filter fun D ↦ (D : Set X) ∈ B
  have hcoe (s : Finset (ClosedSet (chainsGeneratedFamily L))) :
      ((s.inf id : ClosedSet (chainsGeneratedFamily L)) : Set X) = ⋂ d ∈ s, (d : Set X) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert d s' _ ih =>
      simp only [Finset.inf_insert, id_eq, ClosedSet.coe_inf, ih]; ext x; simp
  have hS₀ : S₀.inf id = A := ClosedSet.ext <| by
    change ((S₀.inf id : ClosedSet (chainsGeneratedFamily L)) : Set X) = (A : Set X)
    rw [hcoe, hAeq]; ext x
    simp only [Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, S₀, Set.mem_sInter]
    exact ⟨fun hx S hSB ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB)
      hx ⟨S, chainDownsets_subset_chainsGeneratedFamily L i hi⟩ hSB, fun hx D hDB ↦ hx _ hDB⟩
  obtain ⟨D, hDS₀, hDA⟩ := infIrred_exists_mem_of_finset_inf hA S₀ hS₀
  exact Set.mem_iUnion.mp (hB (hDA ▸ (Finset.mem_filter.mp hDS₀).2))

/-- **Antichain lower bound for `convexDim`**: an antichain of `InfIrred` closed sets has
cardinality at most `convexDim C`. -/
theorem card_le_convexDim_of_infIrred_antichain {X : Type*} [Finite X] [Nonempty X]
    {C : Set (Set X)} [IsGroundedClosureSystem C] (hC : IsSetConvexGeometry C)
    (S : Finset (ClosedSet C)) (hirr : ∀ A ∈ S, InfIrred A)
    (hant : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ (A ≤ B)) : S.card ≤ convexDim C := by
  classical
  obtain ⟨L, hL⟩ := hC.exists_chains_of_convexDim
  have _ : NeZero (convexDim C) := hC.neZero_convexDim
  let e : ClosedSet C ≃o ClosedSet (chainsGeneratedFamily L) :=
    { toFun := fun A ↦ ⟨A.1, hL ▸ A.2⟩, invFun := fun A ↦ ⟨A.1, (congrArg (A.1 ∈ ·) hL).mpr A.2⟩
      left_inv := fun _ ↦ ClosedSet.ext rfl, right_inv := fun _ ↦ ClosedSet.ext rfl
      map_rel_iff' := Iff.rfl }
  have hIrrE : ∀ A : ClosedSet C, InfIrred A → InfIrred (e A) := fun A hA ↦
    ⟨fun hmax ↦ hA.not_isMax fun _ hy ↦ e.le_iff_le.mp (hmax (e.le_iff_le.mpr hy)), fun b c h ↦ by
      have h' : e.symm b ⊓ e.symm c = A := e.injective (by simp [h])
      rcases hA.2 h' with rfl | rfl <;> simp⟩
  let idx : S → Fin (convexDim C) := fun A ↦
    (infIrred_mem_chainDownsets_of_chainsGeneratedFamily L (hIrrE A.1 (hirr A.1 A.2))).choose
  have hInj : Function.Injective idx := fun A B hAB ↦ by
    have hSpec : ∀ T : S, (T.1 : Set X) ∈ chainDownsets (L (idx T)) := fun T ↦
      (infIrred_mem_chainDownsets_of_chainsGeneratedFamily L
        (hIrrE T.1 (hirr T.1 T.2))).choose_spec
    rcases chainDownsets_total (L (idx B)) (hAB ▸ hSpec A) (hSpec B) with hle | hge
    · by_contra hne; exact hant A.1 A.2 B.1 B.2 (fun h ↦ hne (Subtype.ext h)) hle
    · by_contra hne; exact hant B.1 B.2 A.1 A.2 (fun h ↦ hne (Subtype.ext h).symm) hge
  simpa using Fintype.card_le_of_injective idx hInj
end ConvexDimLowerBound

/-! ### 5. Example 5.1, Exact Closed Sets, Exact Convex Dimensions, and Direct Limit -/

section Example51

/-- Rank function defining the `n + 2` chains on `Fin (n + 3)`. -/
def exampleChainRank (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 3)) : ℕ :=
  if i.val = 0 then x.val
  else if i.val = 1 then (if x.val = 0 then 1 else if x.val = 1 then 0 else x.val)
  else if x.val = i.val + 1 then 0 else x.val + 1
theorem exampleChainRank_def (n : ℕ) (i : Fin (n + 2)) (x : Fin (n + 3)) :
    exampleChainRank n i x = if i.val = 0 then x.val
      else if i.val = 1 then (if x.val = 0 then 1 else if x.val = 1 then 0 else x.val)
      else if x.val = i.val + 1 then 0 else x.val + 1 := by rfl
/-- Injectivity of `exampleChainRank n i`. -/
theorem exampleChainRank_injective (n : ℕ) (i : Fin (n + 2)) :
    Function.Injective (exampleChainRank n i) := fun _ _ hxy ↦ by
  simp only [exampleChainRank] at hxy; split_ifs at hxy <;> exact Fin.ext (by omega)
/-- The `n + 2` generating linear orders on `Fin (n + 3)` induced by `exampleChainRank n`. -/
@[instance_reducible] def exampleChainOrders (n : ℕ) : Fin (n + 2) → LinearOrder (Fin (n + 3)) :=
  fun i ↦ LinearOrder.lift' (exampleChainRank n i) (exampleChainRank_injective n i)
theorem exampleChainOrders_def (n : ℕ) (i : Fin (n + 2)) : exampleChainOrders n i =
    LinearOrder.lift' (exampleChainRank n i) (exampleChainRank_injective n i) := by rfl
theorem exampleChainOrders_le_iff (n : ℕ) (i : Fin (n + 2)) (x y : Fin (n + 3)) :
    (exampleChainOrders n i).le x y ↔ exampleChainRank n i x ≤ exampleChainRank n i y := Iff.rfl
theorem exampleChainOrders_lt_iff (n : ℕ) (i : Fin (n + 2)) (x y : Fin (n + 3)) :
    (exampleChainOrders n i).lt x y ↔ exampleChainRank n i x < exampleChainRank n i y := Iff.rfl
/-- The `n`-th convex geometry family $\mathcal{G}_{n+1}$ generated by `exampleChainOrders n`
on `Fin (n + 3)`. -/
def exampleChainFamily (n : ℕ) : Set (Set (Fin (n + 3))) :=
  chainsGeneratedFamily (exampleChainOrders n)
theorem exampleChainFamily_def (n : ℕ) :
    exampleChainFamily n = chainsGeneratedFamily (exampleChainOrders n) := by rfl
/-- Every `exampleChainFamily n` is a convex geometry of sets on `Fin (n + 3)`. -/
theorem isSetConvexGeometry_exampleChainFamily (n : ℕ) :
    IsSetConvexGeometry (exampleChainFamily n) :=
  exampleChainFamily_def n ▸ isSetConvexGeometry_chainsGeneratedFamily _
/-- Canonical `IsGroundedClosureSystem` instance for `exampleChainFamily n`. -/
instance instIsGroundedClosureSystemExampleChainFamily (n : ℕ) :
    IsGroundedClosureSystem (exampleChainFamily n) :=
  (isSetConvexGeometry_exampleChainFamily n).isGroundedClosureSystem
/-- The first convex geometry $\mathcal{G}_1$ (`exampleChainFamily 0`) on `Fin 3`. -/
abbrev exampleG1 : Set (Set (Fin 3)) := exampleChainFamily 0
/-- The second convex geometry $\mathcal{G}_2$ (`exampleChainFamily 1`) on `Fin 4`. -/
abbrev exampleG2 : Set (Set (Fin 4)) := exampleChainFamily 1
/-- The third convex geometry $\mathcal{G}_3$ (`exampleChainFamily 2`) on `Fin 5`. -/
abbrev exampleG3 : Set (Set (Fin 5)) := exampleChainFamily 2

private lemma mem_exampleChainFamily_iff_mem_finset (n : ℕ) (F : Finset (Finset (Fin (n + 3))))
    (hemp : ∅ ∈ F) (huniv : Finset.univ ∈ F) (hinter : ∀ S ∈ F, ∀ T ∈ F, S ∩ T ∈ F)
    (hdown : ∀ (i : Fin (n + 2)) (a : Fin (n + 3)), Finset.univ.filter
      (fun b : Fin (n + 3) ↦ decide (exampleChainRank n i b ≤ exampleChainRank n i a)) ∈ F)
    (hmem : ∀ S ∈ F, S = ∅ ∨ S = Finset.univ ∨ ∃ (i : Fin (n + 2)) (a : Fin (n + 3)),
      S = Finset.univ.filter (fun b : Fin (n + 3) ↦
        decide (exampleChainRank n i b ≤ exampleChainRank n i a)))
    (A : Set (Fin (n + 3))) :
    A ∈ exampleChainFamily n ↔ A ∈ F.map ⟨SetLike.coe, Finset.coe_injective⟩ := by
  classical
  rw [Finset.mem_map]; simp only [Function.Embedding.coeFn_mk]; constructor
  · intro hA
    have hCS : PaperLib.Set.IsClosureSystem {U : Set (Fin (n + 3)) | ∃ S ∈ F, (S : Set _) = U} :=
      PaperLib.Set.isClosureSystem_of_finite ⟨Finset.univ, huniv, Finset.coe_univ⟩
        fun _ _ ⟨S, hS, hSE⟩ ⟨T, hT, hTE⟩ ↦
          ⟨S ∩ T, hinter S hS T hT, hSE ▸ hTE ▸ Finset.coe_inter S T⟩
    rw [exampleChainFamily_def] at hA; obtain ⟨B, hB, rfl⟩ := hA
    refine hCS.sInter_mem fun U hUB ↦ ?_; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hUB)
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · exact ⟨∅, hemp, Finset.coe_empty⟩
    obtain ⟨a, haU, hmax⟩ := (Finset.univ.filter (· ∈ U)).exists_max_image
      (exampleChainRank n i) ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
    refine ⟨_, hdown i a, Set.ext fun b ↦ ?_⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact ⟨fun h ↦ hi ((exampleChainOrders_le_iff n i b a).mpr h) (Finset.mem_filter.mp haU).2,
      fun hb ↦ hmax b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩
  · rintro ⟨S, hSF, rfl⟩; rcases hmem S hSF with rfl | rfl | ⟨i, a, rfl⟩
    · simpa using (isSetConvexGeometry_exampleChainFamily n).empty_mem
    · simpa using (isSetConvexGeometry_exampleChainFamily n).univ_mem
    · refine exampleChainFamily_def n ▸ chainDownsets_subset_chainsGeneratedFamily _ i
        fun _ v hvu hu ↦ ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ v, decide_eq_true
        (((exampleChainOrders_le_iff n i v _).mp hvu).trans (of_decide_eq_true hu.2))⟩

/-- Exact closed-set enumeration for $\mathcal{G}_1$: `{∅, {0}, {1}, {0, 1}, Set.univ}`. -/
theorem mem_exampleG1_iff {A : Set (Fin 3)} :
    A ∈ exampleG1 ↔ A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} ∨ A = Set.univ := by
  let F : Finset (Finset (Fin 3)) := {∅, {0}, {1}, {0, 1}, Finset.univ}
  rw [mem_exampleChainFamily_iff_mem_finset 0 F
    (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [F]
/-- Exact closed-set enumeration for $\mathcal{G}_2$. -/
theorem mem_exampleG2_iff {A : Set (Fin 4)} :
    A ∈ exampleG2 ↔ A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {3} ∨ A = {0, 1} ∨ A = {0, 3} ∨
      A = {0, 1, 2} ∨ A = {0, 1, 3} ∨ A = Set.univ := by
  let F : Finset (Finset (Fin 4)) :=
    {∅, {0}, {1}, {3}, {0, 1}, {0, 3}, {0, 1, 2}, {0, 1, 3}, Finset.univ}
  rw [mem_exampleChainFamily_iff_mem_finset 1 F
    (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [F]
/-- Exact closed-set enumeration for $\mathcal{G}_3$: 14 closed sets on `Fin 5`. -/
theorem mem_exampleG3_iff {A : Set (Fin 5)} :
    A ∈ exampleG3 ↔ A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {3} ∨ A = {4} ∨ A = {0, 1} ∨
      A = {0, 3} ∨ A = {0, 4} ∨ A = {0, 1, 2} ∨ A = {0, 1, 3} ∨ A = {0, 1, 4} ∨
      A = {0, 1, 2, 3} ∨ A = {0, 1, 2, 4} ∨ A = Set.univ := by
  let F : Finset (Finset (Fin 5)) :=
    {∅, {0}, {1}, {3}, {4}, {0, 1}, {0, 3}, {0, 4}, {0, 1, 2}, {0, 1, 3}, {0, 1, 4},
      {0, 1, 2, 3}, {0, 1, 2, 4}, Finset.univ}
  rw [mem_exampleChainFamily_iff_mem_finset 2 F
    (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [F]
/-- $\mathcal{G}_1$ has exact convex dimension `2`. -/
theorem convexDim_exampleG1 : convexDim exampleG1 = 2 := by
  refine le_antisymm (convexDim_le_of_eq_chainsGeneratedFamily
    (exampleChainOrders 0) (exampleChainFamily_def 0)) ?_
  obtain ⟨L, hL⟩ := (isSetConvexGeometry_exampleChainFamily 0).exists_chains_of_convexDim
  exact two_le_convexDim_of_singleton_mem (by decide : (0 : Fin 3) ≠ 1)
    (mem_exampleG1_iff.mpr (Or.inr (Or.inl rfl)))
    (mem_exampleG1_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))) L hL

private lemma zero_mem_of_singleton_ssubset_exampleChainFamily (n : ℕ) {p : Fin (n + 3)}
    {A : Set (Fin (n + 3))} (hA : A ∈ exampleChainFamily n) (hpA : p ∈ A) (hne : A ≠ {p}) :
    (0 : Fin (n + 3)) ∈ A := by
  obtain ⟨y, hyA, hyp⟩ : ∃ y ∈ A, y ≠ p := by
    by_contra! h; exact hne (Set.Subset.antisymm h (Set.singleton_subset_iff.mpr hpA))
  rw [exampleChainFamily_def] at hA; obtain ⟨B, hB, rfl⟩ := hA
  intro S hSB; obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB)
  have hr0 : exampleChainRank n i 0 ≤ 1 := by simp only [exampleChainRank]; split_ifs <;> simp
  rcases (by by_contra! h; exact hyp (exampleChainRank_injective n i (by omega)) :
      1 ≤ exampleChainRank n i p ∨ 1 ≤ exampleChainRank n i y) with hrp | hry
  · exact hi ((exampleChainOrders_le_iff n i 0 p).mpr (hr0.trans hrp))
      (Set.mem_sInter.mp hpA _ hSB)
  · exact hi ((exampleChainOrders_le_iff n i 0 y).mpr (hr0.trans hry))
      (Set.mem_sInter.mp hyA _ hSB)

private lemma singleton_rank_zero_mem (n : ℕ) (i : Fin (n + 2)) (p : Fin (n + 3))
    (hp : exampleChainRank n i p = 0) : ({p} : Set (Fin (n + 3))) ∈ exampleChainFamily n :=
  exampleChainFamily_def n ▸ chainDownsets_subset_chainsGeneratedFamily _ i fun _ b hba ha ↦ by
    subst ha; rw [exampleChainOrders_le_iff, hp] at hba
    exact exampleChainRank_injective n i (hp ▸ Nat.le_zero.mp hba)

private lemma singleton_zero_mem_drop0 (n : ℕ) : ({0} : Set (Fin (n + 4))) ∈
    chainsGeneratedFamily (fun j : Fin (n + 2) ↦ exampleChainOrders (n + 1) j.succ) := by
  let L' : Fin (n + 2) → LinearOrder (Fin (n + 4)) := fun j ↦ exampleChainOrders (n + 1) j.succ
  have hEq : ({0} : Set (Fin (n + 4))) = {z | (L' 0).le z 0} ∩ {z | (L' 1).le z 0} := by
    ext z; refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · rw [Set.mem_singleton_iff] at h; subst h; exact ⟨(L' 0).le_refl 0, (L' 1).le_refl 0⟩
    · rcases z with ⟨zv, hzv⟩
      change exampleChainRank (n + 1) (0 : Fin (n + 2)).succ ⟨zv, hzv⟩ ≤
        exampleChainRank (n + 1) (0 : Fin (n + 2)).succ 0 at h1
      change exampleChainRank (n + 1) (1 : Fin (n + 2)).succ ⟨zv, hzv⟩ ≤
        exampleChainRank (n + 1) (1 : Fin (n + 2)).succ 0 at h2
      have h0v : (0 : Fin (n + 4)).val = 0 := rfl
      have h1v : ((0 : Fin (n + 2)).succ).val = 1 := rfl
      have h2v : ((1 : Fin (n + 2)).succ).val = 2 := by
        change (1 : Fin (n + 2)).val + 1 = 2; simp
      simp only [exampleChainRank, h0v, h1v, h2v, Nat.one_ne_zero, ↓reduceIte,
        OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h1 h2
      split_ifs at h1 h2 <;> exact Fin.ext (by dsimp only; rw [h0v]; omega)
  exact hEq ▸ (isSetConvexGeometry_chainsGeneratedFamily L').inter_mem
    (chainDownsets_subset_chainsGeneratedFamily L' 0 (iic_mem_chainDownsets (L' 0) 0))
    (chainDownsets_subset_chainsGeneratedFamily L' 1 (iic_mem_chainDownsets (L' 1) 0))

/-- Exact convex dimension of $\mathcal{G}_{n+2}$: `convexDim (exampleChainFamily (n + 1)) =
n + 2` for every `n : ℕ`. -/
theorem convexDim_exampleChainFamily_succ (n : ℕ) :
    convexDim (exampleChainFamily (n + 1)) = n + 2 := by
  let L' : Fin (n + 2) → LinearOrder (Fin (n + 4)) := fun j ↦ exampleChainOrders (n + 1) j.succ
  have hLe : convexDim (exampleChainFamily (n + 1)) ≤ n + 2 := by
    have hSub1 : exampleChainFamily (n + 1) ⊆ chainsGeneratedFamily L' := by
      rw [exampleChainFamily_def]
      refine chainsGeneratedFamily_subset_of_chainDownsets_subset fun i ↦
        Fin.cases (fun S hS ↦ ?_) (fun j ↦ chainDownsets_subset_chainsGeneratedFamily L' j) i
      by_cases hEmpty : S = ∅
      · exact hEmpty ▸ (isSetConvexGeometry_chainsGeneratedFamily L').empty_mem
      by_cases hZero : S = {0}; · exact hZero ▸ singleton_zero_mem_drop0 n
      obtain ⟨m, hmS, hm0⟩ : ∃ m ∈ S, m ≠ (0 : Fin (n + 4)) := by
        by_contra! hall; obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
        exact hZero (Set.Subset.antisymm hall (Set.singleton_subset_iff.mpr (hall m hm ▸ hm)))
      have h0S := hS ((exampleChainOrders_le_iff (n + 1) 0 0 m).mpr (Nat.zero_le _)) hmS
      have h1S : (1 : Fin (n + 4)) ∈ S := hS ((exampleChainOrders_le_iff (n + 1) 0 1 m).mpr
        (by have : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h); simp [exampleChainRank]; omega)) hmS
      refine chainDownsets_subset_chainsGeneratedFamily L' 0 fun a b hba ha ↦ ?_
      by_cases hb0 : b.val = 0; · exact (Fin.ext hb0 : b = 0) ▸ h0S
      by_cases hb1 : b.val = 1; · exact (Fin.ext (hb1.trans (Fin.val_one _).symm) : b = 1) ▸ h1S
      change (exampleChainOrders (n + 1) (0 : Fin (n + 2)).succ).le b a at hba
      rw [Fin.succ_zero_eq_one, exampleChainOrders_le_iff] at hba
      simp only [exampleChainRank, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, hb0, hb1] at hba
      refine hS ((exampleChainOrders_le_iff (n + 1) 0 b a).mpr ?_) ha
      simp only [exampleChainRank, Fin.val_zero, ↓reduceIte]; split_ifs at hba <;> omega
    exact convexDim_le_of_eq_chainsGeneratedFamily L' (Set.Subset.antisymm hSub1 (by
      rw [exampleChainFamily_def]; exact chainsGeneratedFamily_subset_of_chainDownsets_subset
        fun j ↦ chainDownsets_subset_chainsGeneratedFamily (exampleChainOrders (n + 1)) j.succ))
  have hGe : n + 2 ≤ convexDim (exampleChainFamily (n + 1)) := by
    classical
    let pts : Fin (n + 2) → Fin (n + 4) := fun j ↦ if j.val = 0 then 1 else ⟨j.val + 2, by omega⟩
    have h1v : (1 : Fin (n + 4)).val = 1 := Fin.val_one _
    have hptsInj : Function.Injective pts := fun a b hab ↦ by
      have h := congrArg Fin.val hab; dsimp [pts] at h
      split_ifs at h <;> simp only [h1v] at h <;> exact Fin.ext (by omega)
    have hptsNe0 : ∀ j, pts j ≠ 0 := fun j h ↦ by
      have := congrArg Fin.val h; dsimp [pts] at this; split_ifs at this; simp at this
    let elem : Fin (n + 2) → ClosedSet (exampleChainFamily (n + 1)) := fun j ↦ ⟨{pts j}, by
      dsimp [pts]; split_ifs with hj
      · exact singleton_rank_zero_mem (n + 1) 1 1 (by simp [exampleChainRank])
      · exact singleton_rank_zero_mem (n + 1) ⟨j.val + 1, by omega⟩ ⟨j.val + 2, by omega⟩
          (by simp [exampleChainRank, hj])⟩
    let S := Finset.univ.image elem
    have hIrr : ∀ A ∈ S, InfIrred A := fun A hAS ↦ by
      rcases Finset.mem_image.mp hAS with ⟨j, -, rfl⟩
      refine ⟨fun hmax ↦ hptsNe0 j
        (Set.mem_singleton_iff.mp (hmax le_top (Set.mem_univ (0 : Fin (n + 4))))).symm,
        fun U V hUV ↦ by
          by_contra! hne
          have h0 : (0 : Fin (n + 4)) ∈ (elem j : Set (Fin (n + 4))) := by
            rw [← hUV]; exact ⟨
              zero_mem_of_singleton_ssubset_exampleChainFamily (n + 1) U.coe_mem
                ((hUV ▸ inf_le_left : elem j ≤ U) rfl) (fun h ↦ hne.1 (ClosedSet.ext h)),
              zero_mem_of_singleton_ssubset_exampleChainFamily (n + 1) V.coe_mem
                ((hUV ▸ inf_le_right : elem j ≤ V) rfl) (fun h ↦ hne.2 (ClosedSet.ext h))⟩
          exact hptsNe0 j (Set.mem_singleton_iff.mp h0).symm⟩
    have hAnt : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ (A ≤ B) := fun A hAS B hBS hAB hle ↦ by
      rcases Finset.mem_image.mp hAS with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp hBS with ⟨j, -, rfl⟩
      exact hAB (congrArg elem (hptsInj (Set.mem_singleton_iff.mp (hle rfl))))
    have helemInj : Function.Injective elem := fun _ _ h ↦
      hptsInj (Set.singleton_eq_singleton_iff.mp (congrArg SetLike.coe h))
    exact (by rw [Finset.card_image_of_injective Finset.univ helemInj, Finset.card_fin] :
      S.card = n + 2) ▸ card_le_convexDim_of_infIrred_antichain
      (isSetConvexGeometry_exampleChainFamily (n + 1)) S hIrr hAnt
  exact le_antisymm hLe hGe

/-- $\mathcal{G}_2$ (`exampleG2`) has exact convex dimension `2`. -/
theorem convexDim_exampleG2 : convexDim exampleG2 = 2 := convexDim_exampleChainFamily_succ 0
/-- $\mathcal{G}_3$ (`exampleG3`) has exact convex dimension `3`. -/
theorem convexDim_exampleG3 : convexDim exampleG3 = 3 := convexDim_exampleChainFamily_succ 1
/-- `convexDim` grows unboundedly along `exampleChainFamily`. -/
theorem unbounded_convexDim_exampleChainFamily (N : ℕ) :
    ∃ n : ℕ, N ≤ convexDim (exampleChainFamily n) :=
  ⟨N + 1, by rw [convexDim_exampleChainFamily_succ]; omega⟩

/-! #### Direct System and Direct Limit of Example 5.1 -/

private lemma castLE_image_mem_exampleChainFamily {i j : ℕ} (hij : i ≤ j)
    {A : Set (Fin (i + 3))} (hA : A ∈ exampleChainFamily i) :
    Fin.castLE (by omega) '' A ∈ exampleChainFamily j := by
  rw [exampleChainFamily_def] at hA ⊢
  refine image_mem_chainsGeneratedFamily (Fin.castLE_injective _) (fun k S hk ↦
    chainDownsets_subset_chainsGeneratedFamily _ ⟨k.val, by omega⟩
      fun _ v huv ⟨y, hyS, hyv⟩ ↦ by
        subst hyv; have hvu := (exampleChainOrders_le_iff _ _ _ _).mp huv
        have hlt : v.val < i + 3 := by
          have := y.isLt; have := k.isLt
          simp only [exampleChainRank, Fin.val_castLE] at hvu; split_ifs at hvu <;> omega
        exact ⟨⟨v.val, hlt⟩, hk ((exampleChainOrders_le_iff i k ⟨v.val, hlt⟩ y).mpr (by
          simp only [exampleChainRank, Fin.val_castLE] at hvu ⊢
          split_ifs at hvu ⊢ <;> omega)) hyS, rfl⟩) hA

private lemma castLE_preimage_mem_exampleChainFamily {i j : ℕ} (hij : i ≤ j)
    {V : Set (Fin (j + 3))} (hV : V ∈ exampleChainFamily j)
    (hSub : V ⊆ Set.range (Fin.castLE (by omega : i + 3 ≤ j + 3))) :
    ∃ A ∈ exampleChainFamily i, Fin.castLE (by omega) '' A = V := by
  rw [exampleChainFamily_def] at hV ⊢
  refine preimage_mem_chainsGeneratedFamily (fun k _ hk ↦ ?_) hV hSub
  by_cases hki : k.val < i + 2
  · refine chainDownsets_subset_chainsGeneratedFamily _ ⟨k.val, hki⟩ fun a b hba ha ↦ hk ?_ ha
    have hab := (exampleChainOrders_le_iff i ⟨k.val, hki⟩ b a).mp hba
    rw [exampleChainOrders_le_iff]; simpa only [exampleChainRank, Fin.val_castLE] using hab
  · refine chainDownsets_subset_chainsGeneratedFamily _ 0 fun a b hba ha ↦ hk ?_ ha
    have hab := (exampleChainOrders_le_iff i 0 b a).mp hba; have := a.isLt; have := b.isLt
    rw [exampleChainOrders_le_iff]
    simp only [exampleChainRank, Fin.val_castLE, Fin.val_zero] at hab ⊢
    split_ifs at hab ⊢ <;> omega

/-- Transition `Language.lattice`-embedding for `exampleChainFamily`. -/
def exampleChainEmb (i j : ℕ) (hij : i ≤ j) :
    ClosedSet (exampleChainFamily i) ↪[Language.lattice] ClosedSet (exampleChainFamily j) :=
  (Language.latticeEmbeddingEquiv _ _).symm
    ⟨{ toFun := fun A ↦ ⟨Fin.castLE (by omega) '' (A : Set (Fin (i + 3))),
        castLE_image_mem_exampleChainFamily hij A.coe_mem⟩
       map_sup' := fun A B ↦ ClosedSet.ext <| (closedSet_sup_image_eq (Fin.castLE_injective _)
         (castLE_image_mem_exampleChainFamily hij)
         (Set.image_univ ▸ castLE_image_mem_exampleChainFamily hij
           (isSetConvexGeometry_exampleChainFamily i).univ_mem)
         (fun hV hSub ↦ castLE_preimage_mem_exampleChainFamily hij hV hSub) A B).symm
       map_inf' := fun _ _ ↦ ClosedSet.ext (Set.image_inter (Fin.castLE_injective _)) },
      fun _ _ h ↦ ClosedSet.ext <|
        Set.image_injective.mpr (Fin.castLE_injective _) (congrArg SetLike.coe h)⟩
@[simp, grind =] theorem exampleChainEmb_apply (i j : ℕ) (hij : i ≤ j)
    (A : ClosedSet (exampleChainFamily i)) :
    (exampleChainEmb i j hij A : Set (Fin (j + 3))) =
      Fin.castLE (by omega) '' (A : Set (Fin (i + 3))) := by rfl
/-- `DirectedSystem` instance for `exampleChainEmb`. -/
instance instDirectedSystemExampleChainEmb :
    DirectedSystem (fun i ↦ ClosedSet (exampleChainFamily i))
      (fun i j hij ↦ exampleChainEmb i j hij) where
  map_self _ _ := SetLike.coe_injective (by simp [Fin.castLE_refl])
  map_map _ _ _ _ _ _ := SetLike.coe_injective
    (by simp only [exampleChainEmb_apply, Set.image_image, Fin.castLE_castLE])

/-- Direct limit $\mathcal{G} = \varinjlim \mathcal{G}_i$ of `exampleChainFamily` along
`exampleChainEmb`. -/
abbrev exampleChainDirectLimit : Type :=
  Language.DirectLimit (fun i ↦ ClosedSet (exampleChainFamily i)) exampleChainEmb
theorem exampleChainDirectLimit_def : exampleChainDirectLimit =
    Language.DirectLimit (fun i ↦ ClosedSet (exampleChainFamily i)) exampleChainEmb := by rfl
/-- `exampleChainDirectLimit` models `Theory.lattice`. -/
theorem exampleChainDirectLimit_models_lattice : exampleChainDirectLimit ⊨ Theory.lattice :=
  model_directLimit_of_isUniversal exampleChainEmb Theory.lattice
/-- Canonical embedding of `ClosedSet (exampleChainFamily i)` into `exampleChainDirectLimit`. -/
noncomputable def exampleChainDirectLimitOf (i : ℕ) :
    ClosedSet (exampleChainFamily i) ↪[Language.lattice] exampleChainDirectLimit :=
  Language.DirectLimit.of Language.lattice ℕ (fun k ↦ ClosedSet (exampleChainFamily k))
    exampleChainEmb i
@[simp, grind =] theorem exampleChainDirectLimitOf_apply (i : ℕ)
    (A : ClosedSet (exampleChainFamily i)) :
    exampleChainDirectLimitOf i A = Language.DirectLimit.of Language.lattice ℕ
      (fun k ↦ ClosedSet (exampleChainFamily k)) exampleChainEmb i A := by rfl
/-- Monotone `ℕ`-chain of substructures inside `exampleChainDirectLimit`. -/
noncomputable def exampleChainSubstructure :
    ℕ →o Language.lattice.Substructure exampleChainDirectLimit where
  toFun i := (exampleChainDirectLimitOf i).toHom.range
  monotone' i j hij := fun _ ⟨A, hA⟩ ↦ ⟨exampleChainEmb i j hij A, by
    change exampleChainDirectLimitOf j (exampleChainEmb i j hij A) = _
    rw [exampleChainDirectLimitOf_apply, Language.DirectLimit.of_f, ← hA]; rfl⟩
@[simp, grind =] theorem mem_exampleChainSubstructure_iff (i : ℕ)
    (z : exampleChainDirectLimit) : z ∈ exampleChainSubstructure i ↔
      ∃ A : ClosedSet (exampleChainFamily i), exampleChainDirectLimitOf i A = z := Iff.rfl

/-- For `i < j`, `exampleChainEmb i j hij.le ⊤ < ⊤`. -/
theorem exampleChainEmb_top_lt_top {i j : ℕ} (hij : i < j) :
    exampleChainEmb i j hij.le ⊤ < ⊤ :=
  lt_top_iff_ne_top.mpr fun hEq ↦ by
    obtain ⟨a, -, ha⟩ : Fin.last (j + 2) ∈ (exampleChainEmb i j hij.le ⊤ : Set (Fin (j + 3))) :=
      hEq ▸ ClosedSet.coe_top (C := exampleChainFamily j) ▸ Set.mem_univ _
    have h := congrArg Fin.val ha; simp only [Fin.val_castLE, Fin.val_last] at h; omega

private lemma top_not_mem_substructure_of_lt {i j : ℕ} (hij : i < j) :
    exampleChainDirectLimitOf j ⊤ ∉ exampleChainSubstructure i := fun hmem ↦ by
  obtain ⟨A, hA⟩ := (mem_exampleChainSubstructure_iff i _).mp hmem
  have hTop : exampleChainEmb i j hij.le A = ⊤ := (exampleChainDirectLimitOf j).injective
    ((Language.DirectLimit.of_f :
      exampleChainDirectLimitOf j (exampleChainEmb i j hij.le A) = _).trans hA)
  exact not_le_of_gt (exampleChainEmb_top_lt_top hij)
    (hTop ▸ ClosedSet.le_iff_subset.mpr (Set.image_mono (Set.subset_univ _)))

/-- For every `i < j`, `exampleChainSubstructure i < exampleChainSubstructure j` strictly. -/
theorem exampleChainDirectLimit_of_lt_strict {i j : ℕ} (hij : i < j) :
    exampleChainSubstructure i < exampleChainSubstructure j :=
  lt_of_le_of_ne (exampleChainSubstructure.monotone hij.le) fun hEq ↦
    top_not_mem_substructure_of_lt hij (hEq ▸ (mem_exampleChainSubstructure_iff j _).mpr ⟨⊤, rfl⟩)
/-- `exampleChainDirectLimit` is infinite. -/
theorem infinite_exampleChainDirectLimit : Infinite exampleChainDirectLimit :=
  Infinite.of_injective (fun i ↦ exampleChainDirectLimitOf i ⊤) fun i j hij ↦ by
    dsimp only at hij; by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact top_not_mem_substructure_of_lt h
        (hij ▸ (mem_exampleChainSubstructure_iff i _).mpr ⟨⊤, rfl⟩)
    · exact top_not_mem_substructure_of_lt h
        (hij.symm ▸ (mem_exampleChainSubstructure_iff j _).mpr ⟨⊤, rfl⟩)
/-- The union of `exampleChainSubstructure` equals `⊤`. -/
theorem iSup_exampleChainSubstructure : ⨆ i, exampleChainSubstructure i = ⊤ := by
  rw [show (⨆ i, exampleChainSubstructure i) = ⨆ i, (Language.DirectLimit.of Language.lattice ℕ
    (fun k ↦ ClosedSet (exampleChainFamily k)) exampleChainEmb i).toHom.range from
      iSup_congr fun _ ↦ rfl]
  exact Language.DirectLimit.iSup_range_of_eq_top
/-- Canonical isomorphism between the direct limit of `exampleChainSubstructure` and
`⨆ i, exampleChainSubstructure i` via `chainDirectLimitEquiv`. -/
noncomputable def exampleChainUnionEquiv :
    Language.DirectLimit (fun i ↦ exampleChainSubstructure i)
        (fun _ _ h ↦ Substructure.inclusion (exampleChainSubstructure.monotone h)) ≃[
      Language.lattice]
      (⨆ i, exampleChainSubstructure i :
        Language.lattice.Substructure exampleChainDirectLimit) :=
  chainDirectLimitEquiv exampleChainSubstructure
theorem exampleChainUnionEquiv_def :
    exampleChainUnionEquiv = chainDirectLimitEquiv exampleChainSubstructure := by rfl
/-- Canonical isomorphism between the direct limit of `exampleChainSubstructure` and
`exampleChainDirectLimit`. -/
noncomputable def exampleChainUnionDirectLimitEquiv :
    Language.DirectLimit (fun i ↦ exampleChainSubstructure i)
        (fun _ _ h ↦ Substructure.inclusion (exampleChainSubstructure.monotone h)) ≃[
      Language.lattice] exampleChainDirectLimit where
  toFun z := (exampleChainUnionEquiv z).1
  invFun x := exampleChainUnionEquiv.symm ⟨x, iSup_exampleChainSubstructure.symm ▸ trivial⟩
  left_inv _ := by simp
  right_inv _ := by simp
  map_fun' {_} F x := congrArg Subtype.val (exampleChainUnionEquiv.map_fun F x)
  map_rel' {_} R _ := nomatch R
@[simp, grind =] theorem exampleChainUnionDirectLimitEquiv_apply
    (z : Language.DirectLimit (fun i ↦ exampleChainSubstructure i)
      (fun _ _ h ↦ Substructure.inclusion (exampleChainSubstructure.monotone h))) :
    exampleChainUnionDirectLimitEquiv z = (exampleChainUnionEquiv z).1 := by rfl

end Example51
end Papers.arxiv_2508_15511
