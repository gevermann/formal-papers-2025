module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import Mathlib.Basic.ENNReal.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Preliminaries, Matching Models, and Dulmage–Mendelsohn Properties

Core definitions and foundational lemmas for Koustav De, *"On Robust Popular Matchings with
Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties"* (`arXiv:2510.25209`),
covering Section 3 (`sec:Prelim`), Section 3.1 (Dulmage–Mendelsohn decomposition), and the
three bipartite matching-under-preferences models of Sections 4–8.

## Main definitions

- `Papers.arxiv_2510_25209.partnerA`, `partnerB`: matching partner maps on bipartite
  matchings `Cslib.Algorithms.Lean.MaxFlow.IsMatching`.
- `Papers.arxiv_2510_25209.dmEvenL`, `dmOddR`, `dmEvenR`, `dmOddL`, `dmUnreachL`,
  `dmUnreachR`: the Dulmage–Mendelsohn partition of a bipartite graph (`main.tex:181-184`),
  built on `Cslib.Algorithms.Lean.MaxFlow.altLeft` and `altRight`.
- `Papers.arxiv_2510_25209.OneSidedInstance`: the one-sided preference model (Section 4),
  where applicants in `A` strictly rank neighbors in `B` and jobs in `B` abstain from voting.
- `Papers.arxiv_2510_25209.TwoSidedOneTieInstance`: the two-sided model with one-sided ties
  (Sections 5–7), where applicants in `A` strictly rank neighbors and each job in `B` places
  all its neighbors in a single tie (preferring matched over unmatched).
- `Papers.arxiv_2510_25209.TwoSidedWeakInstance`: bipartite graphs with weak preferences
  (ties allowed) on both sides (Section 8), including `Blocks`, `IsStable`, `HasTieBound`,
  `unpopularityRatio` (`λ(M, N)`), and `unpopularityFactor` (`u(M)`).

## Main results

- `Papers.arxiv_2510_25209.dulmageMendelsohn_properties`: all three parts (i)–(iii) of the
  Dulmage–Mendelsohn decomposition lemma (`main.tex:189-198`).
- `Papers.arxiv_2510_25209.exists_matching_saturating_both`: the Mendelsohn–Dulmage
  simultaneous-saturation lemma for bipartite matchings.
- `Papers.arxiv_2510_25209.TwoSidedWeakInstance.isPopular_iff_unpopularityFactor_eq_one`:
  a matching `M` is popular iff its unpopularity factor equals `1` (`main.tex:174`).
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Finset

/-! ### 1. Matching Partner API and Simultaneous Saturation -/

section MatchingAPI

variable {A B : Type*}

/-- The partner of `a ∈ A` in a bipartite matching `M`, returning `some b` if `(a, b) ∈ M`
and `none` if `a` is unmatched. -/
noncomputable def partnerA (M : Finset (A × B)) (a : A) : Option B := by
  classical exact if h : ∃ b, (a, b) ∈ M then some h.choose else none

/-- The partner of `b ∈ B` in a bipartite matching `M`, returning `some a` if `(a, b) ∈ M`
and `none` if `b` is unmatched. -/
noncomputable def partnerB (M : Finset (A × B)) (b : B) : Option A := by
  classical exact if h : ∃ a, (a, b) ∈ M then some h.choose else none

/-- If `partnerA M a = some b`, then `(a, b) ∈ M`. -/
theorem mem_of_partnerA_eq_some {M : Finset (A × B)} {a : A} {b : B}
    (h : partnerA M a = some b) : (a, b) ∈ M := by
  classical
  unfold partnerA at h
  split_ifs at h with hex
  obtain rfl : hex.choose = b := Option.some.inj h
  exact hex.choose_spec

/-- If `partnerB M b = some a`, then `(a, b) ∈ M`. -/
theorem mem_of_partnerB_eq_some {M : Finset (A × B)} {a : A} {b : B}
    (h : partnerB M b = some a) : (a, b) ∈ M := by
  classical
  unfold partnerB at h
  split_ifs at h with hex
  obtain rfl : hex.choose = a := Option.some.inj h
  exact hex.choose_spec

/-- For a matching `M`, `partnerA M a = some b` iff `(a, b) ∈ M`. -/
theorem partnerA_eq_some_iff {G : A × B → Bool} {M : Finset (A × B)} (hM : IsMatching G M)
    {a : A} {b : B} : partnerA M a = some b ↔ (a, b) ∈ M := by
  refine ⟨mem_of_partnerA_eq_some, fun hab => ?_⟩
  classical
  have hex : ∃ b', (a, b') ∈ M := ⟨b, hab⟩
  unfold partnerA
  rw [dite_eq_left hex]
  exact congrArg some (hM.2.1 a hex.choose b hex.choose_spec hab)

/-- For a matching `M`, `partnerB M b = some a` iff `(a, b) ∈ M`. -/
theorem partnerB_eq_some_iff {G : A × B → Bool} {M : Finset (A × B)} (hM : IsMatching G M)
    {a : A} {b : B} : partnerB M b = some a ↔ (a, b) ∈ M := by
  refine ⟨mem_of_partnerB_eq_some, fun hab => ?_⟩
  classical
  have hex : ∃ a', (a', b) ∈ M := ⟨a, hab⟩
  unfold partnerB
  rw [dite_eq_left hex]
  exact congrArg some (hM.2.2 hex.choose a b hex.choose_spec hab)

/-- `partnerA M a = none` iff `a` has no incident edge in `M`. -/
theorem partnerA_eq_none_iff {M : Finset (A × B)} {a : A} :
    partnerA M a = none ↔ ∀ b, (a, b) ∉ M := by
  classical
  unfold partnerA
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]
    exact hex
  · simp only [true_iff]
    intro b hab
    exact hex ⟨b, hab⟩

/-- `partnerB M b = none` iff `b` has no incident edge in `M`. -/
theorem partnerB_eq_none_iff {M : Finset (A × B)} {b : B} :
    partnerB M b = none ↔ ∀ a, (a, b) ∉ M := by
  classical
  unfold partnerB
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]
    exact hex
  · simp only [true_iff]
    intro a hab
    exact hex ⟨a, hab⟩

/-- `partnerA M a = none` iff `a ∉ matchedLeft M`. -/
theorem partnerA_eq_none_iff_notMem_matchedLeft [DecidableEq A]
    {M : Finset (A × B)} {a : A} : partnerA M a = none ↔ a ∉ matchedLeft M := by
  classical
  rw [partnerA_eq_none_iff, mem_matchedLeft]
  simp

/-- `partnerB M b = none` iff `b ∉ matchedRight M`. -/
theorem partnerB_eq_none_iff_notMem_matchedRight [DecidableEq B]
    {M : Finset (A × B)} {b : B} : partnerB M b = none ↔ b ∉ matchedRight M := by
  classical
  rw [partnerB_eq_none_iff, mem_matchedRight]
  simp

/-- In a matching `M`, `partnerA M a = some b` iff `partnerB M b = some a`. -/
theorem partnerA_eq_some_iff_partnerB_eq_some {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMatching G M) {a : A} {b : B} :
    partnerA M a = some b ↔ partnerB M b = some a := by
  rw [partnerA_eq_some_iff hM, partnerB_eq_some_iff hM]

/-- In a matching `M`, `partnerA M` is injective on matched left vertices. -/
theorem partnerA_inj_of_some {G : A × B → Bool} {M : Finset (A × B)} (hM : IsMatching G M)
    {a₁ a₂ : A} {b : B} (h₁ : partnerA M a₁ = some b) (h₂ : partnerA M a₂ = some b) :
    a₁ = a₂ :=
  hM.2.2 a₁ a₂ b (mem_of_partnerA_eq_some h₁) (mem_of_partnerA_eq_some h₂)

/-- Removing edges incident to `a` or `b` and inserting `(a, b)` yields a valid matching. -/
theorem isMatching_replaceEdge [DecidableEq A] [DecidableEq B] {G : A × B → Bool}
    {M : Finset (A × B)} (hM : IsMatching G M) {a : A} {b : B} (hab : G (a, b) = true) :
    IsMatching G (insert (a, b) (M.filter fun e => e.1 ≠ a ∧ e.2 ≠ b)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hab
    · exact hM.1 e (Finset.mem_filter.mp he').1
  · intro u v₁ v₂ h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).2
    · exfalso; exact (Finset.mem_filter.mp h2).2.1 (Prod.mk.inj h1).1
    · exfalso; exact (Finset.mem_filter.mp h1).2.1 (Prod.mk.inj h2).1
    · exact hM.2.1 u v₁ v₂ (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  · intro u₁ u₂ v h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
    · exact (Prod.mk.inj (h1.trans h2.symm)).1
    · exfalso; exact (Finset.mem_filter.mp h2).2.2 (Prod.mk.inj h1).2
    · exfalso; exact (Finset.mem_filter.mp h1).2.2 (Prod.mk.inj h2).2
    · exact hM.2.2 u₁ u₂ v (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1

/-- A matching `M` saturates a left subset `S` and a right subset `T`. -/
def SaturatesBoth [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) (S : Finset A)
    (T : Finset B) : Prop :=
  S ⊆ matchedLeft M ∧ T ⊆ matchedRight M

/-- Semantic characterization of `SaturatesBoth`. -/
theorem saturatesBoth_iff [DecidableEq A] [DecidableEq B] {M : Finset (A × B)}
    {S : Finset A} {T : Finset B} :
    SaturatesBoth M S T ↔ S ⊆ matchedLeft M ∧ T ⊆ matchedRight M := Iff.rfl

/-- Every nonempty finite set achieves a minimum under a `ℕ`-valued rank function. -/
theorem finset_exists_min_image {α : Type*} (s : Finset α) (f : α → ℕ) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x t hxt ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨y, hy, hmin⟩ := ih ht
      by_cases hxy : f x ≤ f y
      · refine ⟨x, Finset.mem_insert_self x t, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact le_rfl
        · exact hxy.trans (hmin b hbt)
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun b hb => ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · omega
        · exact hmin b hbt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨x, Finset.mem_singleton_self x, fun b hb => by
        rw [Finset.mem_singleton.mp hb]⟩

private lemma mendelsohn_dulmage_step [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {MA MB : Finset (A × B)} (hMA : IsMatching G MA) (hMB : IsMatching G MB)
    {S : Finset A} {T : Finset B} (hSA : S ⊆ matchedLeft MA) (hTB : T ⊆ matchedRight MB)
    {a₀ : A} (ha₀S : a₀ ∈ S) (ha₀B : a₀ ∉ matchedLeft MB) :
    ∃ M' : Finset (A × B), IsMatching G M' ∧ T ⊆ matchedRight M' ∧
      (S ∩ matchedLeft MB) ⊆ matchedLeft M' ∧ a₀ ∈ matchedLeft M' := by
  suffices h : ∀ (fuel : ℕ) (a : A) (M : Finset (A × B)),
      IsMatching G M →
      a ∈ matchedLeft MA →
      a ∉ matchedLeft M →
      (M \ MA).card ≤ fuel →
      ∃ M' : Finset (A × B), IsMatching G M' ∧
        matchedRight M ⊆ matchedRight M' ∧
        (matchedLeft M ∩ matchedLeft MA) ⊆ matchedLeft M' ∧
        a ∈ matchedLeft M' by
    obtain ⟨M', hM', hR, hL, ha₀'⟩ := h (MB \ MA).card a₀ MB hMB (hSA ha₀S) ha₀B le_rfl
    exact ⟨M', hM', hTB.trans hR,
      fun x hx => hL (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
        hSA (Finset.mem_inter.mp hx).1⟩), ha₀'⟩
  intro fuel
  induction fuel with
  | zero =>
    intro a M hM haA haM hcard
    have hempty : M \ MA = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    obtain ⟨b, hab⟩ := mem_matchedLeft.mp haA
    have hbM : b ∉ matchedRight M := by
      intro hb
      obtain ⟨a', ha'b⟩ := mem_matchedRight.mp hb
      have ha'bA : (a', b) ∈ MA := by
        by_contra hnot
        have hmem : (a', b) ∈ M \ MA := Finset.mem_sdiff.mpr ⟨ha'b, hnot⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty _ hmem
      have haeq : a' = a := hMA.2.2 a' a b ha'bA hab
      exact haM (mem_matchedLeft.mpr ⟨b, haeq ▸ ha'b⟩)
    refine ⟨insert (a, b) M, ?_, ?_, ?_, mem_matchedLeft.mpr ⟨b, Finset.mem_insert_self _ _⟩⟩
    · refine ⟨fun e he => (Finset.mem_insert.mp he).elim (fun h => h ▸ hMA.1 _ hab) (hM.1 e),
        fun u v₁ v₂ h₁ h₂ => ?_, fun u₁ u₂ v h₁ h₂ => ?_⟩
      · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
        · exact (Prod.mk.inj (h1.trans h2.symm)).2
        · exact absurd (mem_matchedLeft.mpr ⟨v₂, (Prod.mk.inj h1).1 ▸ h2⟩) haM
        · exact absurd (mem_matchedLeft.mpr ⟨v₁, (Prod.mk.inj h2).1 ▸ h1⟩) haM
        · exact hM.2.1 u v₁ v₂ h1 h2
      · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;> rcases Finset.mem_insert.mp h₂ with h2 | h2
        · exact (Prod.mk.inj (h1.trans h2.symm)).1
        · exact absurd (mem_matchedRight.mpr ⟨u₂, (Prod.mk.inj h1).2 ▸ h2⟩) hbM
        · exact absurd (mem_matchedRight.mpr ⟨u₁, (Prod.mk.inj h2).2 ▸ h1⟩) hbM
        · exact hM.2.2 u₁ u₂ v h1 h2
    · intro y hy
      obtain ⟨x, hxy⟩ := mem_matchedRight.mp hy
      exact mem_matchedRight.mpr ⟨x, Finset.mem_insert_of_mem hxy⟩
    · intro x hx
      obtain ⟨y, hxy⟩ := mem_matchedLeft.mp (Finset.mem_inter.mp hx).1
      exact mem_matchedLeft.mpr ⟨y, Finset.mem_insert_of_mem hxy⟩
  | succ fuel ih =>
    intro a M hM haA haM hcard
    obtain ⟨b, hab⟩ := mem_matchedLeft.mp haA
    by_cases hbM : b ∈ matchedRight M
    · obtain ⟨a', ha'b⟩ := mem_matchedRight.mp hbM
      have ha'ne : a' ≠ a := fun h => haM (mem_matchedLeft.mpr ⟨b, h ▸ ha'b⟩)
      have ha'b_notA : (a', b) ∉ MA := fun h => ha'ne (hMA.2.2 a' a b h hab)
      let M₁ := insert (a, b) (M.erase (a', b))
      have hM₁ : IsMatching G M₁ := by
        refine ⟨fun e he => ?_, fun u v₁ v₂ h₁ h₂ => ?_, fun u₁ u₂ v h₁ h₂ => ?_⟩
        · rcases Finset.mem_insert.mp he with rfl | he'
          · exact hMA.1 _ hab
          · exact hM.1 _ (Finset.mem_of_mem_erase he')
        · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj (h1.trans h2.symm)).2
          · exact absurd (mem_matchedLeft.mpr ⟨v₂, (Prod.mk.inj h1).1 ▸
              Finset.mem_of_mem_erase h2⟩) haM
          · exact absurd (mem_matchedLeft.mpr ⟨v₁, (Prod.mk.inj h2).1 ▸
              Finset.mem_of_mem_erase h1⟩) haM
          · exact hM.2.1 u v₁ v₂ (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj (h1.trans h2.symm)).1
          · exfalso
            have hv : v = b := (Prod.mk.inj h1).2
            have hu : u₂ = a' := hM.2.2 u₂ a' b (hv ▸ Finset.mem_of_mem_erase h2) ha'b
            exact (Finset.mem_erase.mp h2).1 (Prod.ext hu hv)
          · exfalso
            have hv : v = b := (Prod.mk.inj h2).2
            have hu : u₁ = a' := hM.2.2 u₁ a' b (hv ▸ Finset.mem_of_mem_erase h1) ha'b
            exact (Finset.mem_erase.mp h1).1 (Prod.ext hu hv)
          · exact hM.2.2 u₁ u₂ v (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
      have hR₁ : matchedRight M ⊆ matchedRight M₁ := by
        intro y hy
        by_cases hyb : y = b
        · exact mem_matchedRight.mpr ⟨a, hyb ▸ Finset.mem_insert_self _ _⟩
        · obtain ⟨x, hxy⟩ := mem_matchedRight.mp hy
          exact mem_matchedRight.mpr ⟨x, Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun h => hyb (Prod.mk.inj h).2, hxy⟩)⟩
      have ha'M₁ : a' ∉ matchedLeft M₁ := by
        intro hmem
        obtain ⟨y, hy⟩ := mem_matchedLeft.mp hmem
        rcases Finset.mem_insert.mp hy with h1 | h1
        · exact ha'ne (Prod.mk.inj h1).1
        · have hyb : y = b := hM.2.1 a' y b (Finset.mem_of_mem_erase h1) ha'b
          exact (Finset.mem_erase.mp h1).1 (Prod.ext rfl hyb)
      have hL₁ : ∀ x ∈ matchedLeft M, x ≠ a' → x ∈ matchedLeft M₁ := by
        intro x hx hne
        obtain ⟨y, hxy⟩ := mem_matchedLeft.mp hx
        exact mem_matchedLeft.mpr ⟨y, Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun h => hne (Prod.mk.inj h).1, hxy⟩)⟩
      have haM₁ : a ∈ matchedLeft M₁ := mem_matchedLeft.mpr ⟨b, Finset.mem_insert_self _ _⟩
      by_cases ha'A : a' ∈ matchedLeft MA
      · have hsdiff : M₁ \ MA = (M \ MA).erase (a', b) := by
          ext e
          simp only [M₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hne, heM⟩, heA⟩
            · exact absurd hab heA
            · exact ⟨hne, heM, heA⟩
          · rintro ⟨hne, heM, heA⟩
            exact ⟨Or.inr ⟨hne, heM⟩, heA⟩
        have hcard₁ : (M₁ \ MA).card ≤ fuel := by
          rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨ha'b, ha'b_notA⟩)]
          have hpos : 0 < (M \ MA).card :=
            Finset.card_pos.mpr ⟨(a', b), Finset.mem_sdiff.mpr ⟨ha'b, ha'b_notA⟩⟩
          omega
        obtain ⟨M', hM', hR', hL', ha''⟩ := ih a' M₁ hM₁ ha'A ha'M₁ hcard₁
        refine ⟨M', hM', hR₁.trans hR', fun x hx => ?_, ?_⟩
        · rcases Finset.mem_inter.mp hx with ⟨hxM, hxA⟩
          by_cases hxa' : x = a'
          · exact hxa' ▸ ha''
          · exact hL' (Finset.mem_inter.mpr ⟨hL₁ x hxM hxa', hxA⟩)
        · exact hL' (Finset.mem_inter.mpr ⟨haM₁, haA⟩)
      · refine ⟨M₁, hM₁, hR₁, fun x hx => ?_, haM₁⟩
        rcases Finset.mem_inter.mp hx with ⟨hxM, hxA⟩
        have hne : x ≠ a' := fun h => ha'A (h ▸ hxA)
        exact hL₁ x hxM hne
    · refine ⟨insert (a, b) M, ?_, ?_, ?_, mem_matchedLeft.mpr ⟨b, Finset.mem_insert_self _ _⟩⟩
      · refine ⟨fun e he => (Finset.mem_insert.mp he).elim (fun h => h ▸ hMA.1 _ hab) (hM.1 e),
          fun u v₁ v₂ h₁ h₂ => ?_, fun u₁ u₂ v h₁ h₂ => ?_⟩
        · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj (h1.trans h2.symm)).2
          · exact absurd (mem_matchedLeft.mpr ⟨v₂, (Prod.mk.inj h1).1 ▸ h2⟩) haM
          · exact absurd (mem_matchedLeft.mpr ⟨v₁, (Prod.mk.inj h2).1 ▸ h1⟩) haM
          · exact hM.2.1 u v₁ v₂ h1 h2
        · rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
            rcases Finset.mem_insert.mp h₂ with h2 | h2
          · exact (Prod.mk.inj (h1.trans h2.symm)).1
          · exact absurd (mem_matchedRight.mpr ⟨u₂, (Prod.mk.inj h1).2 ▸ h2⟩) hbM
          · exact absurd (mem_matchedRight.mpr ⟨u₁, (Prod.mk.inj h2).2 ▸ h1⟩) hbM
          · exact hM.2.2 u₁ u₂ v h1 h2
      · intro y hy
        obtain ⟨x, hxy⟩ := mem_matchedRight.mp hy
        exact mem_matchedRight.mpr ⟨x, Finset.mem_insert_of_mem hxy⟩
      · intro x hx
        obtain ⟨y, hxy⟩ := mem_matchedLeft.mp (Finset.mem_inter.mp hx).1
        exact mem_matchedLeft.mpr ⟨y, Finset.mem_insert_of_mem hxy⟩

/-- **Mendelsohn–Dulmage simultaneous saturation theorem**: in a bipartite graph `G`, if some
matching `MA` saturates `S ⊆ A` and some matching `MB` saturates `T ⊆ B`, then there exists
a matching `M` saturating both `S` and `T`. -/
theorem exists_matching_saturating_both [DecidableEq A] [DecidableEq B]
    {G : A × B → Bool} {S : Finset A} {T : Finset B}
    (hA : ∃ MA, IsMatching G MA ∧ S ⊆ matchedLeft MA)
    (hB : ∃ MB, IsMatching G MB ∧ T ⊆ matchedRight MB) :
    ∃ M, IsMatching G M ∧ SaturatesBoth M S T := by
  obtain ⟨MA, hMA, hSA⟩ := hA
  obtain ⟨MB, hMB, hTB⟩ := hB
  suffices h : ∀ k (M : Finset (A × B)), IsMatching G M → T ⊆ matchedRight M →
      (S \ matchedLeft M).card = k → ∃ M', IsMatching G M' ∧ SaturatesBoth M' S T from
    h (S \ matchedLeft MB).card MB hMB hTB rfl
  intro k
  refine Nat.strongRecOn k fun k ih M hM hT hcard => ?_
  by_cases h0 : k = 0
  · exact ⟨M, hM, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (hcard.trans h0)), hT⟩
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.pos_of_ne_zero h0)
    rw [Finset.mem_sdiff] at ha₀
    obtain ⟨M', hM', hT', hKeep, ha₀'⟩ :=
      mendelsohn_dulmage_step hMA hM hSA hT ha₀.1 ha₀.2
    have hssub : S \ matchedLeft M' ⊂ S \ matchedLeft M := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => ?_, fun heq => ?_⟩
      · rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hx.1, fun hxM => hx.2 (hKeep (Finset.mem_inter.mpr ⟨hx.1, hxM⟩))⟩
      · exact (Finset.mem_sdiff.mp (heq ▸ Finset.mem_sdiff.mpr ha₀)).2 ha₀'
    exact ih _ (hcard ▸ Finset.card_lt_card hssub) M' hM' hT' rfl

end MatchingAPI

/-! ### 2. Section 3.1: Dulmage–Mendelsohn Decomposition (`main.tex:181-198`) -/

section DulmageMendelsohn

variable {A B : Type*}

/-- Swap the two sides of a bipartite graph `G : A × B → Bool`. -/
def flipBip (G : A × B → Bool) : B × A → Bool := fun e => G (e.2, e.1)

/-- Evaluation of `flipBip`. -/
theorem flipBip_apply (G : A × B → Bool) (b : B) (a : A) : flipBip G (b, a) = G (a, b) := by rfl

@[simp] theorem flipBip_flipBip (G : A × B → Bool) : flipBip (flipBip G) = G := by
  funext ⟨a, b⟩; rfl

/-- Swap the endpoints of every edge in a bipartite matching `M`. -/
def flipMatching [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) : Finset (B × A) :=
  M.image Prod.swap

theorem mem_flipMatching [DecidableEq A] [DecidableEq B] {M : Finset (A × B)} {a : A} {b : B} :
    (b, a) ∈ flipMatching M ↔ (a, b) ∈ M := by
  simp [flipMatching]

@[simp] theorem flipMatching_flipMatching [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) :
    flipMatching (flipMatching M) = M := by
  ext ⟨a, b⟩; simp [mem_flipMatching]

theorem isMatching_flipMatching [DecidableEq A] [DecidableEq B] {G : A × B → Bool}
    {M : Finset (A × B)} (hM : IsMatching G M) : IsMatching (flipBip G) (flipMatching M) := by
  refine ⟨fun e he => ?_, fun v u₁ u₂ h₁ h₂ => ?_, fun v₁ v₂ u h₁ h₂ => ?_⟩
  · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he
    exact hM.1 (a, b) hab
  · exact hM.2.2 u₁ u₂ v (mem_flipMatching.mp h₁) (mem_flipMatching.mp h₂)
  · exact hM.2.1 u v₁ v₂ (mem_flipMatching.mp h₁) (mem_flipMatching.mp h₂)

theorem card_flipMatching [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) :
    (flipMatching M).card = M.card :=
  Finset.card_image_of_injective M Prod.swap_injective

theorem matchedLeft_flipMatching [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) :
    matchedLeft (flipMatching M) = matchedRight M := by
  ext b; simp [mem_matchedLeft, mem_matchedRight, mem_flipMatching]

theorem matchedRight_flipMatching [DecidableEq A] [DecidableEq B] (M : Finset (A × B)) :
    matchedRight (flipMatching M) = matchedLeft M := by
  ext a; simp [mem_matchedLeft, mem_matchedRight, mem_flipMatching]

theorem isMaxMatching_flipMatching [DecidableEq A] [DecidableEq B] {G : A × B → Bool}
    {M : Finset (A × B)} (hM : IsMaxMatching G M) :
    IsMaxMatching (flipBip G) (flipMatching M) := by
  refine ⟨isMatching_flipMatching hM.1, fun N hN => ?_⟩
  have hN' : IsMatching G (flipMatching N) := by
    have h := isMatching_flipMatching hN
    rwa [flipBip_flipBip] at h
  rw [card_flipMatching, ← card_flipMatching N]
  exact hM.2 _ hN'

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Even vertices on the left side `A` relative to `M` (`main.tex:181-184`): reachable by an
even-length alternating path from an unmatched vertex in `A`. -/
def dmEvenL (G : A × B → Bool) (M : Finset (A × B)) : Finset A :=
  altLeft G M (Fintype.card A)

/-- Odd vertices on the right side `B` relative to `M` (`main.tex:181-184`): reachable by an
odd-length alternating path from an unmatched vertex in `A`. -/
def dmOddR (G : A × B → Bool) (M : Finset (A × B)) : Finset B :=
  altRight G M (Fintype.card A)

/-- Even vertices on the right side `B` relative to `M` (`main.tex:181-184`): reachable by an
even-length alternating path from an unmatched vertex in `B`. -/
def dmEvenR (G : A × B → Bool) (M : Finset (A × B)) : Finset B :=
  altLeft (flipBip G) (flipMatching M) (Fintype.card B)

/-- Odd vertices on the left side `A` relative to `M` (`main.tex:181-184`): reachable by an
odd-length alternating path from an unmatched vertex in `B`. -/
def dmOddL (G : A × B → Bool) (M : Finset (A × B)) : Finset A :=
  altRight (flipBip G) (flipMatching M) (Fintype.card B)

/-- Unreachable vertices on the left side `A` (`main.tex:183`). -/
def dmUnreachL (G : A × B → Bool) (M : Finset (A × B)) : Finset A :=
  Finset.univ \ (dmEvenL G M ∪ dmOddL G M)

/-- Unreachable vertices on the right side `B` (`main.tex:183`). -/
def dmUnreachR (G : A × B → Bool) (M : Finset (A × B)) : Finset B :=
  Finset.univ \ (dmEvenR G M ∪ dmOddR G M)

/-- `dmEvenL G M` equals `altLeft G M (Fintype.card A)`. -/
theorem dmEvenL_eq_altLeft (G : A × B → Bool) (M : Finset (A × B)) :
    dmEvenL G M = altLeft G M (Fintype.card A) := by rfl

/-- `dmEvenR G M` equals `altLeft (flipBip G) (flipMatching M) (Fintype.card B)`. -/
theorem dmEvenR_eq_altLeft (G : A × B → Bool) (M : Finset (A × B)) :
    dmEvenR G M = altLeft (flipBip G) (flipMatching M) (Fintype.card B) := by rfl

/-- Every left vertex lies in `dmEvenL`, `dmOddL`, or `dmUnreachL`. -/
theorem dmPartitionL (G : A × B → Bool) (M : Finset (A × B)) (a : A) :
    a ∈ dmEvenL G M ∨ a ∈ dmOddL G M ∨ a ∈ dmUnreachL G M := by
  by_cases h1 : a ∈ dmEvenL G M
  · exact Or.inl h1
  · by_cases h2 : a ∈ dmOddL G M
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ a, fun hu => (Finset.mem_union.mp hu).elim h1 h2⟩))

/-- Every right vertex lies in `dmEvenR`, `dmOddR`, or `dmUnreachR`. -/
theorem dmPartitionR (G : A × B → Bool) (M : Finset (A × B)) (b : B) :
    b ∈ dmEvenR G M ∨ b ∈ dmOddR G M ∨ b ∈ dmUnreachR G M := by
  by_cases h1 : b ∈ dmEvenR G M
  · exact Or.inl h1
  · by_cases h2 : b ∈ dmOddR G M
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ b, fun hu => (Finset.mem_union.mp hu).elim h1 h2⟩))

private lemma altLeft_stabilizes (G : A × B → Bool) (M : Finset (A × B)) :
    altLeft G M (Fintype.card A + 1) = altLeft G M (Fintype.card A) := by
  have hex : ∃ j ≤ Fintype.card A, altLeft G M (j + 1) = altLeft G M j := by
    by_contra hnone
    push Not at hnone
    have hcard : ∀ j ≤ Fintype.card A + 1, j ≤ (altLeft G M j).card := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have hsub : altLeft G M j ⊆ altLeft G M (j + 1) := altLeft_mono (Nat.le_succ j)
        have hssub : altLeft G M j ⊂ altLeft G M (j + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, (hnone j (by omega)).symm⟩
        have hlt := Finset.card_lt_card hssub
        have hprev := ih (by omega)
        omega
    have hbig := hcard (Fintype.card A + 1) le_rfl
    have hle : (altLeft G M (Fintype.card A + 1)).card ≤ Fintype.card A := Finset.card_le_univ _
    omega
  obtain ⟨j, hj, hstab⟩ := hex
  have hall : ∀ k, altLeft G M (j + k) = altLeft G M j := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc]
      ext u
      simp only [mem_altLeft_succ, mem_altRight, ih]
      have h' := Finset.ext_iff.mp hstab u
      simp only [mem_altLeft_succ, mem_altRight] at h'
      exact h'
  have h1 := hall (Fintype.card A + 1 - j)
  have h2 := hall (Fintype.card A - j)
  rw [Nat.add_sub_cancel' (by omega)] at h1
  rw [Nat.add_sub_cancel' hj] at h2
  exact h1.trans h2.symm

/-- Every alternating layer `altLeft G M k` is contained in `altLeft G M (Fintype.card A)`. -/
theorem altLeft_subset_card (G : A × B → Bool) (M : Finset (A × B)) (k : ℕ) :
    altLeft G M k ⊆ altLeft G M (Fintype.card A) := by
  by_cases hle : k ≤ Fintype.card A
  · exact altLeft_mono hle
  · suffices h : ∀ d, altLeft G M (Fintype.card A + d) = altLeft G M (Fintype.card A) by
      have hk : k = Fintype.card A + (k - Fintype.card A) := by omega
      rw [hk, h]
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc]
      ext u
      simp only [mem_altLeft_succ, mem_altRight, ih]
      have h' := Finset.ext_iff.mp (altLeft_stabilizes G M) u
      simp only [mem_altLeft_succ, mem_altRight] at h'
      exact h'

private lemma altRight_subset_matchedRight_of_isMaxMatching {G : A × B → Bool}
    {M : Finset (A × B)} (hM : IsMaxMatching G M) (j : ℕ) :
    altRight G M j ⊆ matchedRight M := by
  have hno := noShortAug_of_forall_not_isAugmentingPath hM.1
    ((isMaxMatching_iff_forall_not_isAugmentingPath.mp hM).2) (j + 1)
  exact hno j (Nat.lt_succ_self j)

/-- For a maximum matching `M`, `dmEvenL G M` and `dmOddL G M` are disjoint. -/
theorem disjoint_dmEvenL_dmOddL {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) : Disjoint (dmEvenL G M) (dmOddL G M) := by
  rw [Finset.disjoint_left]
  intro a haE haO
  -- `dmEvenL` vs `dmOddL`: every `b ∈ altLeft (flip) j` cannot reach `dmEvenL`!
  suffices h : ∀ j, ∀ b ∈ altLeft (flipBip G) (flipMatching M) j,
      b ∉ dmOddR G M by
    obtain ⟨b, hb, hba⟩ := mem_altRight.mp haO
    exact h _ b hb (mem_altRight.mpr ⟨a, haE, hba⟩)
  intro j
  induction j with
  | zero =>
    intro b hb hbOdd
    have hbFree : b ∉ matchedRight M := by
      simpa [mem_altLeft_zero, matchedLeft_flipMatching] using hb
    exact hbFree (altRight_subset_matchedRight_of_isMaxMatching hM _ hbOdd)
  | succ j ih =>
    intro b hb hbOdd
    rcases mem_altLeft_succ.mp hb with hb' | ⟨a', ha'b, ha'⟩
    · exact ih b hb' hbOdd
    · have ha'bM : (a', b) ∈ M := mem_flipMatching.mp ha'b
      have ha'E : a' ∈ dmEvenL G M := by
        have hstep : a' ∈ altLeft G M (Fintype.card A + 1) :=
          mem_altLeft_succ_of_mem ha'bM hbOdd
        rwa [altLeft_stabilizes] at hstep
      obtain ⟨b', hb', hba'⟩ := mem_altRight.mp ha'
      exact ih b' hb' (mem_altRight.mpr ⟨a', ha'E, hba'⟩)

/-- For a maximum matching `M`, `dmEvenR G M` and `dmOddR G M` are disjoint. -/
theorem disjoint_dmEvenR_dmOddR {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) : Disjoint (dmEvenR G M) (dmOddR G M) := by
  have hflip := disjoint_dmEvenL_dmOddL (isMaxMatching_flipMatching hM)
  simpa only [dmEvenR, dmOddR, dmEvenL, dmOddL, flipBip_flipBip, flipMatching_flipMatching] using
    hflip

/-- In a maximum matching `M`, the `M`-partner of any `b ∈ dmOddR G M` lies in `dmEvenL G M`. -/
theorem mem_dmEvenL_of_mem_dmOddR {G : A × B → Bool} {M : Finset (A × B)}
    {a : A} {b : B} (hab : (a, b) ∈ M) (hb : b ∈ dmOddR G M) : a ∈ dmEvenL G M := by
  have h : a ∈ altLeft G M (Fintype.card A + 1) := mem_altLeft_succ_of_mem hab hb
  rwa [altLeft_stabilizes] at h

/-- In a maximum matching `M`, the `M`-partner of any `a ∈ dmOddL G M` lies in `dmEvenR G M`. -/
theorem mem_dmEvenR_of_mem_dmOddL {G : A × B → Bool} {M : Finset (A × B)}
    {a : A} {b : B} (hab : (a, b) ∈ M) (ha : a ∈ dmOddL G M) : b ∈ dmEvenR G M :=
  mem_dmEvenL_of_mem_dmOddR (mem_flipMatching.mpr hab) ha

/-- Every vertex of `dmOddR G M` is matched in `M`. -/
theorem dmOddR_subset_matchedRight {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) : dmOddR G M ⊆ matchedRight M :=
  altRight_subset_matchedRight_of_isMaxMatching hM _

/-- Every vertex of `dmOddL G M` is matched in `M`. -/
theorem dmOddL_subset_matchedLeft {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) : dmOddL G M ⊆ matchedLeft M := by
  have h := dmOddR_subset_matchedRight (isMaxMatching_flipMatching hM)
  simpa [dmOddL, dmOddR, matchedRight_flipMatching] using h

private lemma dmEvenL_subset_of_isMaxMatching {G : A × B → Bool} {M M' : Finset (A × B)}
    (hM : IsMaxMatching G M) (hM' : IsMaxMatching G M') :
    dmEvenL G M' ⊆ dmEvenL G M := by
  have hstab := altLeft_stabilizes G M
  have hRsub := dmOddR_subset_matchedRight hM
  have hcov : IsVertexCover G (layerCover G M (Fintype.card A)) := isVertexCover_layerCover _
  have hsize : (layerCover G M (Fintype.card A)).size = M.card :=
    size_layerCover_of_stable hM.1 hstab hRsub
  have hcardeq : M'.card = M.card := le_antisymm (hM.2 _ hM'.1) (hM'.2 _ hM.1)
  -- By tight cover counting, every edge of `M'` hits `layerCover` exactly once and covers it all.
  let C := layerCover G M (Fintype.card A)
  have hsizeC : C.left.card + C.right.card = M.card := hsize
  let M1 := M'.filter fun e => e.1 ∈ C.left
  let M2 := M'.filter fun e => e.2 ∈ C.right
  have hcovM' : M' ⊆ M1 ∪ M2 := by
    intro e he
    rcases hcov e.1 e.2 (hM'.1.1 e he) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h2⟩)
  have hM1le : M1.card ≤ C.left.card := by
    have : M1.image Prod.fst ⊆ C.left := by
      intro u hu; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
      exact (Finset.mem_filter.mp he).2
    calc M1.card = (M1.image Prod.fst).card :=
          (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ (heq : e₁.1 = e₂.1) =>
            Prod.ext heq (hM'.1.2.1 _ _ _ (Finset.mem_filter.mp h₁).1
              (heq ▸ (Finset.mem_filter.mp h₂).1))).symm
      _ ≤ C.left.card := Finset.card_le_card this
  have hM2le : M2.card ≤ C.right.card := by
    have : M2.image Prod.snd ⊆ C.right := by
      intro v hv; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp he).2
    calc M2.card = (M2.image Prod.snd).card :=
          (Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ (heq : e₁.2 = e₂.2) =>
            Prod.ext (hM'.1.2.2 _ _ _ (Finset.mem_filter.mp h₁).1
              (heq ▸ (Finset.mem_filter.mp h₂).1)) heq).symm
      _ ≤ C.right.card := Finset.card_le_card this
  have hLsub : (Finset.univ \ dmEvenL G M) ⊆ matchedLeft M' := by
    have hsum : M'.card ≤ M1.card + M2.card :=
      (Finset.card_le_card hcovM').trans (Finset.card_union_le M1 M2)
    have hM1eq : M1.card = C.left.card := by omega
    have himgEq : M1.image Prod.fst = C.left := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
        exact (Finset.mem_filter.mp he).2
      · rw [Finset.card_image_of_injOn (fun e₁ h₁ e₂ h₂ (heq : e₁.1 = e₂.1) =>
          Prod.ext heq (hM'.1.2.1 _ _ _ (Finset.mem_filter.mp h₁).1
            (heq ▸ (Finset.mem_filter.mp h₂).1))), hM1eq]
    intro u hu
    have huimg : u ∈ M1.image Prod.fst := himgEq.symm ▸ hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp huimg
    exact mem_matchedLeft.mpr ⟨e.2, (Finset.mem_filter.mp he).1⟩
  have hNoBoth : ∀ a b, (a, b) ∈ M' → b ∈ dmOddR G M → a ∈ dmEvenL G M := by
    intro a b hab hb
    by_contra haNotE
    have hinter : (a, b) ∈ M1 ∩ M2 := Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨hab, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, haNotE⟩⟩,
       Finset.mem_filter.mpr ⟨hab, hb⟩⟩
    have hpos : 0 < (M1 ∩ M2).card := Finset.card_pos.mpr ⟨(a, b), hinter⟩
    have hunion := Finset.card_union_add_card_inter M1 M2
    have hM'le : M'.card ≤ (M1 ∪ M2).card := Finset.card_le_card hcovM'
    omega
  -- Now prove `altLeft G M' j ⊆ dmEvenL G M` by induction on `j`.
  suffices h : ∀ j, altLeft G M' j ⊆ dmEvenL G M from h (Fintype.card A)
  intro j
  induction j with
  | zero =>
    intro a ha
    have hfree : a ∉ matchedLeft M' := mem_altLeft_zero.mp ha
    by_contra hnot
    exact hfree (hLsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩))
  | succ j ih =>
    intro a ha
    rcases mem_altLeft_succ.mp ha with ha' | ⟨b, hab, hb⟩
    · exact ih ha'
    · obtain ⟨a', ha', ha'b⟩ := mem_altRight.mp hb
      have hbOdd : b ∈ dmOddR G M := mem_altRight.mpr ⟨a', ih ha', ha'b⟩
      exact hNoBoth a b hab hbOdd

/-- **Properties of the Dulmage–Mendelsohn Decomposition** (`main.tex:189-198`, Lemma in §3.1).
For any maximum matching `M` of a finite bipartite graph `G : A × B → Bool`:
(i) The even, odd, and unreachable sets are pairwise disjoint on each side, and independent
    of the choice of maximum matching `M`.
(ii) Every maximum matching `M` saturates `O ∪ U`, satisfies `2 * |M| = 2 * |O| + |U|` (i.e.
    `|M| = |O| + |U|/2`), matches every vertex of `O` with a vertex of `E`, and matches every
    vertex of `U` with a vertex of `U`.
(iii) `G` has no edge in `E × (E ∪ U)` (in either direction between `A` and `B`). -/
theorem dulmageMendelsohn_properties {G : A × B → Bool} {M : Finset (A × B)}
    (hM : IsMaxMatching G M) :
    -- (i) Disjointness and matching-independence
    (Disjoint (dmEvenL G M) (dmOddL G M) ∧ Disjoint (dmEvenR G M) (dmOddR G M) ∧
      Disjoint (dmEvenL G M) (dmUnreachL G M) ∧ Disjoint (dmOddL G M) (dmUnreachL G M) ∧
      Disjoint (dmEvenR G M) (dmUnreachR G M) ∧ Disjoint (dmOddR G M) (dmUnreachR G M)) ∧
    (∀ M', IsMaxMatching G M' →
      dmEvenL G M = dmEvenL G M' ∧ dmOddR G M = dmOddR G M' ∧
      dmEvenR G M = dmEvenR G M' ∧ dmOddL G M = dmOddL G M' ∧
      dmUnreachL G M = dmUnreachL G M' ∧ dmUnreachR G M = dmUnreachR G M') ∧
    -- (ii) Saturation of O ∪ U, size identity 2|M| = 2|O| + |U|, and O ↔ E, U ↔ U matching edges
    ((dmOddL G M ∪ dmUnreachL G M) ⊆ matchedLeft M ∧
      (dmOddR G M ∪ dmUnreachR G M) ⊆ matchedRight M ∧
      2 * M.card = 2 * ((dmOddL G M).card + (dmOddR G M).card) +
        ((dmUnreachL G M).card + (dmUnreachR G M).card) ∧
      (∀ a b, (a, b) ∈ M → a ∈ dmOddL G M → b ∈ dmEvenR G M) ∧
      (∀ a b, (a, b) ∈ M → b ∈ dmOddR G M → a ∈ dmEvenL G M) ∧
      (∀ a b, (a, b) ∈ M → (a ∈ dmUnreachL G M ↔ b ∈ dmUnreachR G M))) ∧
    -- (iii) No edge in E × (E ∪ U)
    ((∀ a b, a ∈ dmEvenL G M → (b ∈ dmEvenR G M ∨ b ∈ dmUnreachR G M) → G (a, b) = false) ∧
      (∀ a b, b ∈ dmEvenR G M → (a ∈ dmEvenL G M ∨ a ∈ dmUnreachL G M) → G (a, b) = false)) := by
  have hDE_L := disjoint_dmEvenL_dmOddL hM
  have hDE_R := disjoint_dmEvenR_dmOddR hM
  have hUL_sat : dmUnreachL G M ⊆ matchedLeft M := by
    intro a ha
    by_contra hfree
    have hE : a ∈ dmEvenL G M := altLeft_mono (Nat.zero_le _) (mem_altLeft_zero.mpr hfree)
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left _ hE)
  have hUR_sat : dmUnreachR G M ⊆ matchedRight M := by
    intro b hb
    by_contra hfree
    have hE : b ∈ dmEvenR G M := altLeft_mono (Nat.zero_le _)
      (by simpa [mem_altLeft_zero, matchedLeft_flipMatching] using hfree)
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ hE)
  have hU_iff : ∀ a b, (a, b) ∈ M → (a ∈ dmUnreachL G M ↔ b ∈ dmUnreachR G M) := by
    intro a b hab
    simp only [dmUnreachL, dmUnreachR, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_union, not_or]
    constructor
    · rintro ⟨haE, haO⟩
      refine ⟨fun hbE => haO (mem_altRight.mpr ⟨b, hbE, hM.1.1 (a, b) hab⟩),
        fun hbO => haE (mem_dmEvenL_of_mem_dmOddR hab hbO)⟩
    · rintro ⟨hbE, hbO⟩
      refine ⟨fun haE => hbO (mem_altRight.mpr ⟨a, haE, hM.1.1 (a, b) hab⟩),
        fun haO => hbE (mem_dmEvenR_of_mem_dmOddL hab haO)⟩
  refine ⟨⟨hDE_L, hDE_R, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, hU_iff⟩, ⟨?_, ?_⟩⟩
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  · exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
  · intro M' hM'
    have hEL : dmEvenL G M = dmEvenL G M' := Finset.Subset.antisymm
      (dmEvenL_subset_of_isMaxMatching hM' hM) (dmEvenL_subset_of_isMaxMatching hM hM')
    have hOR : dmOddR G M = dmOddR G M' := by
      simp only [dmOddR, altRight]
      rw [show altLeft G M _ = altLeft G M' _ from hEL]
    have hER : dmEvenR G M = dmEvenR G M' := Finset.Subset.antisymm
      (dmEvenL_subset_of_isMaxMatching
        (isMaxMatching_flipMatching hM') (isMaxMatching_flipMatching hM))
      (dmEvenL_subset_of_isMaxMatching
        (isMaxMatching_flipMatching hM) (isMaxMatching_flipMatching hM'))
    have hOL : dmOddL G M = dmOddL G M' := by
      simp only [dmOddL, altRight]
      rw [show altLeft (flipBip G) (flipMatching M) _ =
          altLeft (flipBip G) (flipMatching M') _ from hER]
    refine ⟨hEL, hOR, hER, hOL, by simp [dmUnreachL, hEL, hOL], by simp [dmUnreachR, hER, hOR]⟩
  · exact Finset.union_subset (dmOddL_subset_matchedLeft hM) hUL_sat
  · exact Finset.union_subset (dmOddR_subset_matchedRight hM) hUR_sat
  · -- Prove `2 * |M| = 2 * (|O_L| + |O_R|) + (|U_L| + |U_R|)`.
    have hcov1 : (layerCover G M (Fintype.card A)).size = M.card :=
      size_layerCover_of_stable hM.1 (altLeft_stabilizes G M) (dmOddR_subset_matchedRight hM)
    have hcov2 : (layerCover (flipBip G) (flipMatching M) (Fintype.card B)).size = M.card := by
      have h := size_layerCover_of_stable (isMatching_flipMatching hM.1)
        (altLeft_stabilizes (flipBip G) (flipMatching M))
        (dmOddR_subset_matchedRight (isMaxMatching_flipMatching hM))
      rwa [card_flipMatching] at h
    have hpartL : Finset.univ \ dmEvenL G M = dmOddL G M ∪ dmUnreachL G M := by
      ext a
      simp only [dmUnreachL, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases haE : a ∈ dmEvenL G M
      · have haO : a ∉ dmOddL G M := Finset.disjoint_left.mp hDE_L haE
        simp [haE, haO]
      · simp [haE, em]
    have hpartR : Finset.univ \ dmEvenR G M = dmOddR G M ∪ dmUnreachR G M := by
      ext b
      simp only [dmUnreachR, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hbE : b ∈ dmEvenR G M
      · have hbO : b ∉ dmOddR G M := Finset.disjoint_left.mp hDE_R hbE
        simp [hbE, hbO]
      · simp [hbE, em]
    have hdL : Disjoint (dmOddL G M) (dmUnreachL G M) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
    have hdR : Disjoint (dmOddR G M) (dmUnreachR G M) :=
      Finset.disjoint_left.mpr fun _ h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
    simp only [VertexCover.size, layerCover] at hcov1 hcov2
    change (Finset.univ \ dmEvenL G M).card + (dmOddR G M).card = M.card at hcov1
    change (Finset.univ \ dmEvenR G M).card + (dmOddL G M).card = M.card at hcov2
    rw [hpartL, Finset.card_union_of_disjoint hdL] at hcov1
    rw [hpartR, Finset.card_union_of_disjoint hdR] at hcov2
    omega
  · intro a b hab ha; exact mem_dmEvenR_of_mem_dmOddL hab ha
  · intro a b hab hb; exact mem_dmEvenL_of_mem_dmOddR hab hb
  · intro a b haE hb
    cases hG : G (a, b)
    · rfl
    · exfalso
      have hbO : b ∈ dmOddR G M := mem_altRight.mpr ⟨a, haE, hG⟩
      rcases hb with hbE | hbU
      · exact Finset.disjoint_left.mp hDE_R hbE hbO
      · exact (Finset.mem_sdiff.mp hbU).2 (Finset.mem_union_right _ hbO)
  · intro a b hbE ha
    cases hG : G (a, b)
    · rfl
    · exfalso
      have haO : a ∈ dmOddL G M := mem_altRight.mpr ⟨b, hbE, hG⟩
      rcases ha with haE | haU
      · exact Finset.disjoint_left.mp hDE_L haE haO
      · exact (Finset.mem_sdiff.mp haU).2 (Finset.mem_union_right _ haO)

end DulmageMendelsohn

/-! ### 3. Section 4: One-Sided Preference Model -/

/-- An instance of the one-sided preference model (`main.tex:203`): a bipartite graph on
applicants `A` and jobs `B` where each applicant `a ∈ A` strictly ranks its neighbors
(smaller `rankA` is more preferred) and jobs in `B` abstain from voting. -/
@[ext] structure OneSidedInstance (A B : Type*) where
  /-- Adjacency indicator of the underlying bipartite graph `G = (A ∪ B, E)`. -/
  adj : A × B → Bool
  /-- Preference rank of job `b` for applicant `a` (smaller is more preferred). -/
  rankA : A → B → ℕ
  /-- Strictness of each applicant's preference order over its neighbors. -/
  strictA : ∀ a b₁ b₂, adj (a, b₁) = true → adj (a, b₂) = true →
    rankA a b₁ = rankA a b₂ → b₁ = b₂

namespace OneSidedInstance

variable {A B : Type*} (I : OneSidedInstance A B)

/-- Applicant `a` strictly prefers job `b₁` over job `b₂` in instance `I`. -/
def PrefersA (a : A) (b₁ b₂ : B) : Prop :=
  I.adj (a, b₁) = true ∧ I.adj (a, b₂) = true ∧ I.rankA a b₁ < I.rankA a b₂

/-- The vote of applicant `a` between matchings `M` and `N` in instance `I` (`main.tex:206-213`):
`1` if `a` prefers `M` to `N`, `-1` if `a` prefers `N` to `M`, and `0` otherwise. -/
noncomputable def voteA (M N : Finset (A × B)) (a : A) : ℤ :=
  match partnerA M a, partnerA N a with
  | some b₁, some b₂ =>
    if I.rankA a b₁ < I.rankA a b₂ then 1
    else if I.rankA a b₂ < I.rankA a b₁ then -1
    else 0
  | some _, none => 1
  | none, some _ => -1
  | none, none => 0

/-- Evaluation of `OneSidedInstance.voteA` when `a` is matched in both `M` and `N`. -/
theorem voteA_some_some {M N : Finset (A × B)} {a : A} {b₁ b₂ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = some b₂) :
    I.voteA M N a =
      if I.rankA a b₁ < I.rankA a b₂ then 1
      else if I.rankA a b₂ < I.rankA a b₁ then -1
      else 0 := by
  simp [voteA, h1, h2]

/-- Evaluation of `OneSidedInstance.voteA` when `a` is matched in `M` and unmatched in `N`. -/
theorem voteA_some_none {M N : Finset (A × B)} {a : A} {b₁ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = none) : I.voteA M N a = 1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `OneSidedInstance.voteA` when `a` is unmatched in `M` and matched in `N`. -/
theorem voteA_none_some {M N : Finset (A × B)} {a : A} {b₂ : B}
    (h1 : partnerA M a = none) (h2 : partnerA N a = some b₂) : I.voteA M N a = -1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `OneSidedInstance.voteA` when `a` is unmatched in both `M` and `N`. -/
theorem voteA_none_none {M N : Finset (A × B)} {a : A}
    (h1 : partnerA M a = none) (h2 : partnerA N a = none) : I.voteA M N a = 0 := by
  simp [voteA, h1, h2]

/-- Every vote is at most `1`. -/
theorem voteA_le_one (M N : Finset (A × B)) (a : A) : I.voteA M N a ≤ 1 := by
  unfold voteA
  cases partnerA M a <;> cases partnerA N a <;> simp
  split_ifs <;> omega

/-- Equal partners yield vote `0`. -/
theorem voteA_eq_zero_of_partnerA_eq {M N : Finset (A × B)} {a : A}
    (h : partnerA M a = partnerA N a) : I.voteA M N a = 0 := by
  unfold voteA; rw [h]; cases partnerA N a <;> simp

/-- Antisymmetry of `voteA`: `I.voteA M N a = - I.voteA N M a`. -/
theorem voteA_swap (M N : Finset (A × B)) (a : A) :
    I.voteA M N a = - I.voteA N M a := by
  unfold voteA
  cases partnerA M a <;> cases partnerA N a <;> simp only [neg_zero, neg_neg]
  rename_i b₁ b₂
  rcases lt_trichotomy (I.rankA a b₁) (I.rankA a b₂) with h | h | h
  · simp [h, lt_asymm h]
  · simp [h]
  · simp [h, lt_asymm h]

/-- The popularity margin `Δ^I(M, N) = ∑_{a ∈ A} vote^I_a(M, N)` (`main.tex:218-221`). -/
noncomputable def popMargin [Fintype A] (M N : Finset (A × B)) : ℤ :=
  ∑ a : A, I.voteA M N a

/-- Expansion of `OneSidedInstance.popMargin` as a sum over applicants. -/
theorem popMargin_eq_sum [Fintype A] (M N : Finset (A × B)) :
    I.popMargin M N = ∑ a : A, I.voteA M N a := by rfl

/-- The number `φ^I(M, N)` of applicants preferring `M` to `N` (`main.tex:152`). -/
noncomputable def phi [Fintype A] (M N : Finset (A × B)) : ℕ := by
  classical exact (Finset.univ.filter fun a : A => I.voteA M N a = 1).card

/-- Characterization of `OneSidedInstance.phi` via cardinality of filtered voters. -/
theorem phi_eq_card_filter [Fintype A] (M N : Finset (A × B))
    [DecidablePred fun a : A => I.voteA M N a = 1] :
    I.phi M N = (Finset.univ.filter fun a : A => I.voteA M N a = 1).card := by
  classical
  unfold phi
  congr 1
  ext a; simp

/-- `Δ^I(M, N) = φ^I(M, N) - φ^I(N, M)`. -/
theorem popMargin_eq_phi_sub [Fintype A] (M N : Finset (A × B)) :
    I.popMargin M N = (I.phi M N : ℤ) - (I.phi N M : ℤ) := by
  classical
  have hterm : ∀ a : A, I.voteA M N a =
      (if I.voteA M N a = 1 then (1 : ℤ) else 0) -
      (if I.voteA N M a = 1 then (1 : ℤ) else 0) := by
    intro a
    unfold voteA
    cases partnerA M a with
    | none => cases partnerA N a <;> simp
    | some b₁ =>
      cases partnerA N a with
      | none => simp
      | some b₂ =>
        rcases lt_trichotomy (I.rankA a b₁) (I.rankA a b₂) with h | h | h
        · simp [h, lt_asymm h]
        · simp [h]
        · simp [h, lt_asymm h]
  calc I.popMargin M N
      = ∑ a : A, ((if I.voteA M N a = 1 then (1 : ℤ) else 0) -
          (if I.voteA N M a = 1 then (1 : ℤ) else 0)) :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = (I.phi M N : ℤ) - (I.phi N M : ℤ) := by
        simp only [phi, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, mul_one, mul_zero, add_zero]

/-- A matching `M` is popular in one-sided instance `I` (`main.tex:153-156, 222-225`). -/
def IsPopular [Fintype A] (M : Finset (A × B)) : Prop :=
  IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → 0 ≤ I.popMargin M N

/-- Characterization of `OneSidedInstance.IsPopular`. -/
theorem isPopular_iff [Fintype A] {M : Finset (A × B)} :
    I.IsPopular M ↔
      IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → 0 ≤ I.popMargin M N := Iff.rfl

/-- Popularity expressed directly via `φ^I(N, M) ≤ φ^I(M, N)`. -/
theorem isPopular_iff_phi [Fintype A] {M : Finset (A × B)} :
    I.IsPopular M ↔
      IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → I.phi N M ≤ I.phi M N := by
  simp only [IsPopular, popMargin_eq_phi_sub, sub_nonneg, Int.ofNat_le]

/-- Two one-sided instances `(I, I')` differ only in the preference order of applicant `a₁`
while sharing the same underlying bipartite graph (`main.tex:241`). -/
def PerturbedAt (a₁ : A) (I I' : OneSidedInstance A B) : Prop :=
  I.adj = I'.adj ∧ ∀ a, a ≠ a₁ → I.rankA a = I'.rankA a

/-- Characterization of `OneSidedInstance.PerturbedAt`. -/
theorem perturbedAt_iff {a₁ : A} {I I' : OneSidedInstance A B} :
    PerturbedAt a₁ I I' ↔ I.adj = I'.adj ∧ ∀ a, a ≠ a₁ → I.rankA a = I'.rankA a := Iff.rfl

/-- A matching `M` is robust popular for `(I, I')` iff it is popular in both (`main.tex:226`). -/
def IsRobustPopular [Fintype A] (I I' : OneSidedInstance A B) (M : Finset (A × B)) : Prop :=
  I.IsPopular M ∧ I'.IsPopular M

/-- Characterization of `OneSidedInstance.IsRobustPopular`. -/
theorem isRobustPopular_iff [Fintype A] {I I' : OneSidedInstance A B} {M : Finset (A × B)} :
    IsRobustPopular I I' M ↔ I.IsPopular M ∧ I'.IsPopular M := Iff.rfl

end OneSidedInstance

/-! ### 4. Sections 5–7: Two-Sided Model with One-Sided Ties -/

/-- An instance of the two-sided model with one-sided ties (`main.tex:308`): each applicant
`a ∈ A` strictly ranks its neighbors in `B`, and each job `b ∈ B` puts all of its neighbors
into a single tie (abstaining when both matchings saturate or leave it unsaturated, and
otherwise preferring the matching that saturates it). -/
@[ext] structure TwoSidedOneTieInstance (A B : Type*) where
  /-- Adjacency indicator of the underlying bipartite graph `G = (A ∪ B, E)`. -/
  adj : A × B → Bool
  /-- Preference rank of job `b` for applicant `a` (smaller is more preferred). -/
  rankA : A → B → ℕ
  /-- Strictness of each applicant's preference order over its neighbors. -/
  strictA : ∀ a b₁ b₂, adj (a, b₁) = true → adj (a, b₂) = true →
    rankA a b₁ = rankA a b₂ → b₁ = b₂

namespace TwoSidedOneTieInstance

variable {A B : Type*} (I : TwoSidedOneTieInstance A B)

/-- Applicant `a` strictly prefers `b₁` over `b₂` in instance `I`. -/
def PrefersA (a : A) (b₁ b₂ : B) : Prop :=
  I.adj (a, b₁) = true ∧ I.adj (a, b₂) = true ∧ I.rankA a b₁ < I.rankA a b₂

/-- The vote of applicant `a ∈ A` between matchings `M` and `N`. -/
noncomputable def voteA (M N : Finset (A × B)) (a : A) : ℤ :=
  match partnerA M a, partnerA N a with
  | some b₁, some b₂ =>
    if I.rankA a b₁ < I.rankA a b₂ then 1
    else if I.rankA a b₂ < I.rankA a b₁ then -1
    else 0
  | some _, none => 1
  | none, some _ => -1
  | none, none => 0

/-- The vote of job `b ∈ B` between matchings `M` and `N` under a single large tie
(`main.tex:308, 313`): `1` if matched in `M` and unmatched in `N`, `-1` if unmatched in `M`
and matched in `N`, and `0` otherwise. -/
noncomputable def voteB (M N : Finset (A × B)) (b : B) : ℤ :=
  match partnerB M b, partnerB N b with
  | some _, none => 1
  | none, some _ => -1
  | _, _ => 0

/-- Antisymmetry of `voteA`. -/
theorem voteA_swap (M N : Finset (A × B)) (a : A) :
    I.voteA M N a = - I.voteA N M a := by
  unfold voteA
  cases partnerA M a <;> cases partnerA N a <;> simp only [neg_zero, neg_neg]
  rename_i b₁ b₂
  rcases lt_trichotomy (I.rankA a b₁) (I.rankA a b₂) with h | h | h
  · simp [h, lt_asymm h]
  · simp [h]
  · simp [h, lt_asymm h]

/-- Antisymmetry of `voteB`. -/
theorem voteB_swap (M N : Finset (A × B)) (b : B) :
    voteB M N b = - voteB N M b := by
  unfold voteB
  cases partnerB M b <;> cases partnerB N b <;> simp

/-- The popularity margin `Δ^I(M, N)` in the two-sided model with one-sided ties. -/
noncomputable def popMargin [Fintype A] [Fintype B] (M N : Finset (A × B)) : ℤ :=
  (∑ a : A, I.voteA M N a) + (∑ b : B, voteB M N b)

/-- Antisymmetry of `popMargin`. -/
theorem popMargin_swap [Fintype A] [Fintype B] (M N : Finset (A × B)) :
    I.popMargin M N = - I.popMargin N M := by
  simp only [popMargin, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => I.voteA_swap M N a
  · exact Finset.sum_congr rfl fun b _ => voteB_swap M N b

/-- The number `φ^I(M, N)` of vertices preferring `M` to `N`. -/
noncomputable def phi [Fintype A] [Fintype B] (M N : Finset (A × B)) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : A => I.voteA M N a = 1).card +
    (Finset.univ.filter fun b : B => voteB M N b = 1).card

/-- `Δ^I(M, N) = φ^I(M, N) - φ^I(N, M)`. -/
theorem popMargin_eq_phi_sub [Fintype A] [Fintype B] (M N : Finset (A × B)) :
    I.popMargin M N = (I.phi M N : ℤ) - (I.phi N M : ℤ) := by
  classical
  have hA : ∀ a : A, I.voteA M N a =
      (if I.voteA M N a = 1 then (1 : ℤ) else 0) -
      (if I.voteA N M a = 1 then (1 : ℤ) else 0) := by
    intro a
    unfold voteA
    cases partnerA M a with
    | none => cases partnerA N a <;> simp
    | some b₁ =>
      cases partnerA N a with
      | none => simp
      | some b₂ =>
        rcases lt_trichotomy (I.rankA a b₁) (I.rankA a b₂) with h | h | h
        · simp [h, lt_asymm h]
        · simp [h]
        · simp [h, lt_asymm h]
  have hB : ∀ b : B, voteB M N b =
      (if voteB M N b = 1 then (1 : ℤ) else 0) -
      (if voteB N M b = 1 then (1 : ℤ) else 0) := by
    intro b
    unfold voteB
    cases partnerB M b <;> cases partnerB N b <;> simp
  simp only [popMargin, phi, Nat.cast_add]
  have sA : ∑ a : A, I.voteA M N a =
      ((Finset.univ.filter fun a : A => I.voteA M N a = 1).card : ℤ) -
      ((Finset.univ.filter fun a : A => I.voteA N M a = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl fun a _ => hA a]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
  have sB : ∑ b : B, voteB M N b =
      ((Finset.univ.filter fun b : B => voteB M N b = 1).card : ℤ) -
      ((Finset.univ.filter fun b : B => voteB N M b = 1).card : ℤ) := by
    rw [Finset.sum_congr rfl fun b _ => hB b]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
      nsmul_eq_mul, mul_one, mul_zero, add_zero]
  omega

/-- A matching `M` is popular in `I` (`main.tex:153-156, 222-225, 308`). -/
def IsPopular [Fintype A] [Fintype B] (M : Finset (A × B)) : Prop :=
  IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → 0 ≤ I.popMargin M N

/-- Popularity via `φ^I(N, M) ≤ φ^I(M, N)`. -/
theorem isPopular_iff_phi [Fintype A] [Fintype B] {M : Finset (A × B)} :
    I.IsPopular M ↔
      IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → I.phi N M ≤ I.phi M N := by
  simp only [IsPopular, popMargin_eq_phi_sub, sub_nonneg, Int.ofNat_le]

/-- Two instances of the two-sided one-tie model differ only in the preference order of `a`
while sharing the same underlying graph (`main.tex:433`). -/
def PerturbedAt (a : A) (I I' : TwoSidedOneTieInstance A B) : Prop :=
  I.adj = I'.adj ∧ ∀ x, x ≠ a → I.rankA x = I'.rankA x

/-- A matching `M` is robust popular for `(I, I')` iff it is popular in both. -/
def IsRobustPopular [Fintype A] [Fintype B] (I I' : TwoSidedOneTieInstance A B)
    (M : Finset (A × B)) : Prop :=
  I.IsPopular M ∧ I'.IsPopular M

/-- Evaluation of `TwoSidedOneTieInstance.voteA` when matched in both matchings. -/
theorem voteA_some_some {M N : Finset (A × B)} {a : A} {b₁ b₂ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = some b₂) :
    I.voteA M N a =
      if I.rankA a b₁ < I.rankA a b₂ then 1
      else if I.rankA a b₂ < I.rankA a b₁ then -1
      else 0 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteA` when matched in `M` and unmatched in `N`. -/
theorem voteA_some_none {M N : Finset (A × B)} {a : A} {b₁ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = none) : I.voteA M N a = 1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteA` when unmatched in `M` and matched in `N`. -/
theorem voteA_none_some {M N : Finset (A × B)} {a : A} {b₂ : B}
    (h1 : partnerA M a = none) (h2 : partnerA N a = some b₂) : I.voteA M N a = -1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteA` when unmatched in both. -/
theorem voteA_none_none {M N : Finset (A × B)} {a : A}
    (h1 : partnerA M a = none) (h2 : partnerA N a = none) : I.voteA M N a = 0 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteB` when matched in both. -/
theorem voteB_some_some {M N : Finset (A × B)} {b : B} {a₁ a₂ : A}
    (h1 : partnerB M b = some a₁) (h2 : partnerB N b = some a₂) : voteB M N b = 0 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteB` when matched in `M` and unmatched in `N`. -/
theorem voteB_some_none {M N : Finset (A × B)} {b : B} {a₁ : A}
    (h1 : partnerB M b = some a₁) (h2 : partnerB N b = none) : voteB M N b = 1 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteB` when unmatched in `M` and matched in `N`. -/
theorem voteB_none_some {M N : Finset (A × B)} {b : B} {a₂ : A}
    (h1 : partnerB M b = none) (h2 : partnerB N b = some a₂) : voteB M N b = -1 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedOneTieInstance.voteB` when unmatched in both. -/
theorem voteB_none_none {M N : Finset (A × B)} {b : B}
    (h1 : partnerB M b = none) (h2 : partnerB N b = none) : voteB M N b = 0 := by
  simp [voteB, h1, h2]

/-- Expansion of `TwoSidedOneTieInstance.popMargin`. -/
theorem popMargin_eq_sum [Fintype A] [Fintype B] (M N : Finset (A × B)) :
    I.popMargin M N = (∑ a : A, I.voteA M N a) + (∑ b : B, voteB M N b) := by rfl

/-- Characterization of `TwoSidedOneTieInstance.IsPopular`. -/
theorem isPopular_iff [Fintype A] [Fintype B] {M : Finset (A × B)} :
    I.IsPopular M ↔
      IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → 0 ≤ I.popMargin M N := Iff.rfl

/-- Characterization of `TwoSidedOneTieInstance.PerturbedAt`. -/
theorem perturbedAt_iff {a : A} {I I' : TwoSidedOneTieInstance A B} :
    PerturbedAt a I I' ↔ I.adj = I'.adj ∧ ∀ x, x ≠ a → I.rankA x = I'.rankA x := Iff.rfl

/-- Characterization of `TwoSidedOneTieInstance.IsRobustPopular`. -/
theorem isRobustPopular_iff [Fintype A] [Fintype B] {I I' : TwoSidedOneTieInstance A B}
    {M : Finset (A × B)} :
    IsRobustPopular I I' M ↔ I.IsPopular M ∧ I'.IsPopular M := Iff.rfl

end TwoSidedOneTieInstance

/-! ### 5. Section 3 & Section 8: Two-Sided Weak Preferences, Stability, and Unpopularity Factor -/

/-- A bipartite matching instance with weak preferences (ties allowed) on both sides
(`main.tex:143, 544-546`). Smaller rank means strictly preferred; equal rank means tied. -/
@[ext] structure TwoSidedWeakInstance (A B : Type*) where
  /-- Adjacency indicator of `G = (A ∪ B, E)`. -/
  adj : A × B → Bool
  /-- Weak preference rank of job `b` for agent `a` (smaller is better). -/
  rankA : A → B → ℕ
  /-- Weak preference rank of agent `a` for job `b` (smaller is better). -/
  rankB : B → A → ℕ

namespace TwoSidedWeakInstance

variable {A B : Type*} (I : TwoSidedWeakInstance A B)

/-- Every tie class of every vertex on both sides has length at most `k` (`main.tex:546, 554`). -/
def HasTieBound [Fintype A] [Fintype B] (k : ℕ) : Prop :=
  (∀ a : A, ∀ r : ℕ, (Finset.univ.filter fun b : B =>
    I.adj (a, b) = true ∧ I.rankA a b = r).card ≤ k) ∧
  (∀ b : B, ∀ r : ℕ, (Finset.univ.filter fun a : A =>
    I.adj (a, b) = true ∧ I.rankB b a = r).card ≤ k)

/-- An edge `(a, b) ∈ E \ M` blocks `M` iff both `a` and `b` strictly prefer each other to
their current assignments in `M` (unmatched being least preferred; `main.tex:143-147`). -/
def Blocks (M : Finset (A × B)) (a : A) (b : B) : Prop :=
  I.adj (a, b) = true ∧ (a, b) ∉ M ∧
    (∀ b', (a, b') ∈ M → I.rankA a b < I.rankA a b') ∧
    (∀ a', (a', b) ∈ M → I.rankB b a < I.rankB b a')

/-- A matching `M` is stable iff no edge blocks it
(`main.tex:144-147`, Definition `def:Mat-Stable`). -/
def IsStable (M : Finset (A × B)) : Prop :=
  IsMatching I.adj M ∧ ∀ a b, ¬ I.Blocks M a b

/-- Vote of agent `a ∈ A` between matchings `M` and `N` under weak preferences. -/
noncomputable def voteA (M N : Finset (A × B)) (a : A) : ℤ :=
  match partnerA M a, partnerA N a with
  | some b₁, some b₂ =>
    if I.rankA a b₁ < I.rankA a b₂ then 1
    else if I.rankA a b₂ < I.rankA a b₁ then -1
    else 0
  | some _, none => 1
  | none, some _ => -1
  | none, none => 0

/-- Vote of job `b ∈ B` between matchings `M` and `N` under weak preferences. -/
noncomputable def voteB (M N : Finset (A × B)) (b : B) : ℤ :=
  match partnerB M b, partnerB N b with
  | some a₁, some a₂ =>
    if I.rankB b a₁ < I.rankB b a₂ then 1
    else if I.rankB b a₂ < I.rankB b a₁ then -1
    else 0
  | some _, none => 1
  | none, some _ => -1
  | none, none => 0

/-- Number `φ(M, N)` of vertices in `A ∪ B` strictly preferring `M` to `N` (`main.tex:152`). -/
noncomputable def phi [Fintype A] [Fintype B] (M N : Finset (A × B)) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : A => I.voteA M N a = 1).card +
    (Finset.univ.filter fun b : B => I.voteB M N b = 1).card

/-- `φ(M, M) = 0`. -/
@[simp] theorem phi_self [Fintype A] [Fintype B] (M : Finset (A × B)) : I.phi M M = 0 := by
  classical
  have hA : ∀ a : A, I.voteA M M a ≠ 1 := by
    intro a; unfold voteA; cases partnerA M a <;> simp
  have hB : ∀ b : B, I.voteB M M b ≠ 1 := by
    intro b; unfold voteB; cases partnerB M b <;> simp
  simp [phi, Finset.filter_eq_empty_iff.mpr (fun a _ => hA a),
    Finset.filter_eq_empty_iff.mpr (fun b _ => hB b)]

/-- Popularity in the two-sided weak preference model (`main.tex:153-156`). -/
def IsPopular [Fintype A] [Fintype B] (M : Finset (A × B)) : Prop :=
  IsMatching I.adj M ∧ ∀ N : Finset (A × B), IsMatching I.adj N → I.phi N M ≤ I.phi M N

/-- The pairwise unpopularity ratio `λ(M, N) ∈ ℝ≥0∞` (`main.tex:166-172`):
`φ(N, M) / φ(M, N)` if `φ(M, N) > 0`; `1` if `φ(M, N) = φ(N, M) = 0`; `∞` otherwise. -/
noncomputable def unpopularityRatio [Fintype A] [Fintype B]
    (M N : Finset (A × B)) : ENNReal :=
  if 0 < I.phi M N then
    (I.phi N M : ENNReal) / (I.phi M N : ENNReal)
  else if I.phi N M = 0 then 1
  else ⊤

/-- `λ(M, M) = 1`. -/
@[simp] theorem unpopularityRatio_self [Fintype A] [Fintype B] (M : Finset (A × B)) :
    I.unpopularityRatio M M = 1 := by
  simp [unpopularityRatio]

/-- The unpopularity factor `u(M) = sup_N λ(M, N) ∈ ℝ≥0∞` over all valid matchings `N`
(`main.tex:173-174`). -/
noncomputable def unpopularityFactor [Fintype A] [Fintype B] (M : Finset (A × B)) : ENNReal :=
  ⨆ (N : {N : Finset (A × B) // IsMatching I.adj N}), I.unpopularityRatio M N.1

/-- `λ(M, N) ≤ u(M)` for every valid matching `N`. -/
theorem unpopularityRatio_le_unpopularityFactor [Fintype A] [Fintype B]
    {M N : Finset (A × B)} (hN : IsMatching I.adj N) :
    I.unpopularityRatio M N ≤ I.unpopularityFactor M :=
  le_iSup (fun P : {P : Finset (A × B) // IsMatching I.adj P} => I.unpopularityRatio M P.1) ⟨N, hN⟩

/-- For any matching `M`, `1 ≤ u(M)`. -/
theorem one_le_unpopularityFactor [Fintype A] [Fintype B] {M : Finset (A × B)}
    (hM : IsMatching I.adj M) : 1 ≤ I.unpopularityFactor M := by
  simpa using I.unpopularityRatio_le_unpopularityFactor (M := M) hM

/-- For a finite natural bound `k ≥ 1`, `λ(M, N) ≤ k` iff `φ(N, M) ≤ k * φ(M, N)`. -/
theorem unpopularityRatio_le_nat_iff [Fintype A] [Fintype B]
    {M N : Finset (A × B)} {k : ℕ} (hk : 1 ≤ k) :
    I.unpopularityRatio M N ≤ (k : ENNReal) ↔ I.phi N M ≤ k * I.phi M N := by
  unfold unpopularityRatio
  by_cases hpos : 0 < I.phi M N
  · rw [ite_eq_left hpos]
    have hne0 : (I.phi M N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    have hnetop : (I.phi M N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_le_iff hne0 hnetop, ← Nat.cast_mul, Nat.cast_le]
  · rw [ite_eq_right hpos]
    have hzero : I.phi M N = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hzero, Nat.mul_zero, Nat.le_zero]
    by_cases hN0 : I.phi N M = 0
    · simp only [hN0, ↓reduceIte, iff_true]
      exact_mod_cast hk
    · simp only [hN0, ↓reduceIte, top_le_iff, ENNReal.natCast_ne_top]

/-- A valid matching `M` is popular iff `u(M) = 1` (`main.tex:174`). -/
theorem isPopular_iff_unpopularityFactor_eq_one [Fintype A] [Fintype B]
    {M : Finset (A × B)} (hM : IsMatching I.adj M) :
    I.IsPopular M ↔ I.unpopularityFactor M = 1 := by
  constructor
  · intro ⟨_, hpop⟩
    refine le_antisymm ?_ (I.one_le_unpopularityFactor hM)
    refine iSup_le fun ⟨N, hN⟩ => ?_
    have hle : I.phi N M ≤ 1 * I.phi M N := by simpa using hpop N hN
    simpa using (I.unpopularityRatio_le_nat_iff (M := M) (N := N) (k := 1) le_rfl).mpr hle
  · intro hu
    refine ⟨hM, fun N hN => ?_⟩
    have hle : I.unpopularityRatio M N ≤ (1 : ℕ) := by
      simpa [hu] using I.unpopularityRatio_le_unpopularityFactor (M := M) hN
    simpa using (I.unpopularityRatio_le_nat_iff (k := 1) le_rfl).mp hle

/-- Characterization of `TwoSidedWeakInstance.HasTieBound`. -/
theorem hasTieBound_iff [Fintype A] [Fintype B] {k : ℕ} :
    I.HasTieBound k ↔
      (∀ a : A, ∀ r : ℕ, (Finset.univ.filter fun b : B =>
        I.adj (a, b) = true ∧ I.rankA a b = r).card ≤ k) ∧
      (∀ b : B, ∀ r : ℕ, (Finset.univ.filter fun a : A =>
        I.adj (a, b) = true ∧ I.rankB b a = r).card ≤ k) := Iff.rfl

/-- Characterization of `TwoSidedWeakInstance.Blocks`. -/
theorem blocks_iff {M : Finset (A × B)} {a : A} {b : B} :
    I.Blocks M a b ↔
      I.adj (a, b) = true ∧ (a, b) ∉ M ∧
        (∀ b', (a, b') ∈ M → I.rankA a b < I.rankA a b') ∧
        (∀ a', (a', b) ∈ M → I.rankB b a < I.rankB b a') := Iff.rfl

/-- Characterization of `TwoSidedWeakInstance.IsStable`. -/
theorem isStable_iff {M : Finset (A × B)} :
    I.IsStable M ↔ IsMatching I.adj M ∧ ∀ a b, ¬ I.Blocks M a b := Iff.rfl

/-- Evaluation of `TwoSidedWeakInstance.voteA` when matched in both. -/
theorem voteA_some_some {M N : Finset (A × B)} {a : A} {b₁ b₂ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = some b₂) :
    I.voteA M N a =
      if I.rankA a b₁ < I.rankA a b₂ then 1
      else if I.rankA a b₂ < I.rankA a b₁ then -1
      else 0 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteA` when matched in `M` and unmatched in `N`. -/
theorem voteA_some_none {M N : Finset (A × B)} {a : A} {b₁ : B}
    (h1 : partnerA M a = some b₁) (h2 : partnerA N a = none) : I.voteA M N a = 1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteA` when unmatched in `M` and matched in `N`. -/
theorem voteA_none_some {M N : Finset (A × B)} {a : A} {b₂ : B}
    (h1 : partnerA M a = none) (h2 : partnerA N a = some b₂) : I.voteA M N a = -1 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteA` when unmatched in both. -/
theorem voteA_none_none {M N : Finset (A × B)} {a : A}
    (h1 : partnerA M a = none) (h2 : partnerA N a = none) : I.voteA M N a = 0 := by
  simp [voteA, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteB` when matched in both. -/
theorem voteB_some_some {M N : Finset (A × B)} {b : B} {a₁ a₂ : A}
    (h1 : partnerB M b = some a₁) (h2 : partnerB N b = some a₂) :
    I.voteB M N b =
      if I.rankB b a₁ < I.rankB b a₂ then 1
      else if I.rankB b a₂ < I.rankB b a₁ then -1
      else 0 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteB` when matched in `M` and unmatched in `N`. -/
theorem voteB_some_none {M N : Finset (A × B)} {b : B} {a₁ : A}
    (h1 : partnerB M b = some a₁) (h2 : partnerB N b = none) : I.voteB M N b = 1 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteB` when unmatched in `M` and matched in `N`. -/
theorem voteB_none_some {M N : Finset (A × B)} {b : B} {a₂ : A}
    (h1 : partnerB M b = none) (h2 : partnerB N b = some a₂) : I.voteB M N b = -1 := by
  simp [voteB, h1, h2]

/-- Evaluation of `TwoSidedWeakInstance.voteB` when unmatched in both. -/
theorem voteB_none_none {M N : Finset (A × B)} {b : B}
    (h1 : partnerB M b = none) (h2 : partnerB N b = none) : I.voteB M N b = 0 := by
  simp [voteB, h1, h2]

/-- Expansion of `TwoSidedWeakInstance.phi`. -/
theorem phi_eq_card_filter [Fintype A] [Fintype B] (M N : Finset (A × B))
    [DecidablePred fun a : A => I.voteA M N a = 1]
    [DecidablePred fun b : B => I.voteB M N b = 1] :
    I.phi M N = (Finset.univ.filter fun a : A => I.voteA M N a = 1).card +
      (Finset.univ.filter fun b : B => I.voteB M N b = 1).card := by
  classical
  unfold phi
  congr 1
  · congr 1; ext a; simp
  · congr 1; ext b; simp

/-- When `φ(M, N) = 0` and `φ(N, M) > 0`, the unpopularity ratio `λ(M, N)` is `∞`. -/
theorem unpopularityRatio_eq_top_of_phi_zero_pos [Fintype A] [Fintype B]
    {M N : Finset (A × B)} (h0 : I.phi M N = 0) (hpos : 0 < I.phi N M) :
    I.unpopularityRatio M N = ⊤ := by
  unfold unpopularityRatio
  rw [h0]
  simp [Nat.ne_of_gt hpos]

/-- Antisymmetry of `TwoSidedWeakInstance.voteA`. -/
theorem voteA_swap (M N : Finset (A × B)) (a : A) :
    I.voteA M N a = -I.voteA N M a := by
  unfold voteA
  cases hM : partnerA M a <;> cases hN : partnerA N a
  · simp only [neg_zero]
  · simp only [Int.reduceNeg]
  · simp only [neg_neg]
  · rename_i b₁ b₂
    dsimp only
    split_ifs <;> omega

/-- Antisymmetry of `TwoSidedWeakInstance.voteB`. -/
theorem voteB_swap (M N : Finset (A × B)) (b : B) :
    I.voteB M N b = -I.voteB N M b := by
  unfold voteB
  cases hM : partnerB M b <;> cases hN : partnerB N b
  · simp only [neg_zero]
  · simp only [Int.reduceNeg]
  · simp only [neg_neg]
  · rename_i a₁ a₂
    dsimp only
    split_ifs <;> omega

/-- Evaluation of `unpopularityRatio` when `φ(M, N) > 0`. -/
theorem unpopularityRatio_of_pos [Fintype A] [Fintype B]
    {M N : Finset (A × B)} (hpos : 0 < I.phi M N) :
    I.unpopularityRatio M N = (I.phi N M : ENNReal) / (I.phi M N : ENNReal) := by
  unfold unpopularityRatio
  rw [ite_eq_left hpos]

/-- Upper bound characterization of `TwoSidedWeakInstance.unpopularityFactor`. -/
theorem unpopularityFactor_le_iff [Fintype A] [Fintype B]
    {M : Finset (A × B)} {c : ENNReal} :
    I.unpopularityFactor M ≤ c ↔ ∀ N, IsMatching I.adj N → I.unpopularityRatio M N ≤ c := by
  unfold unpopularityFactor
  simp [iSup_le_iff]

end TwoSidedWeakInstance

end Papers.arxiv_2510_25209
