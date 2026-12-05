module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Ankang Sun, Zunyu Wang, Yu Zhou,
   "Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness",
   arXiv:2510.04425, https://arxiv.org/abs/2510.04425. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04425.CoveringOrdinalBase

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 3, Propositions 1–2, and Lemma 4 for `4 / 3`-OMMS Bin Packing

This module formalizes the algorithmic core of Section 5 (`sec::chore`) of Bo Li, Ankang Sun,
Zunyu Wang, and Yu Zhou, *Bin Packing and Covering: Pushing the Frontier on the Maximin Share
Fairness* (`arXiv:2510.04425`): Algorithm 3 (`alg:bin-packing-4/3`) on IDO instances together with
Propositions 1–2 and Lemma 4 (completeness). Lemma 5 and Theorem 3 are proved in
`Papers.arxiv_2510_04425.PackingOrdinal`.

## Main definitions

* `heavySet`: `H_i = L_i ∪ M_i = {e | s_i(e) > 1 / 3}` for agent `i`.
* `choreCol`: column `j` of the `n`-arrangement (`{e | e.val % n = j.val}`).
* `PackingRoundOut`, `packingOrdinalRounds`, `roundOfAgent`, `packingOrdinalAlloc`:
  Algorithm 3 (`alg:bin-packing-4/3`, `main.tex:822-844`).

## Main results

* `prop_last_small_bound`: Proposition 1 (`prop:ak-add1`, `main.tex:849-855`).
* `prop_earlier_bundle_gt`: Proposition 2 (`prop:ak-add2`, `main.tex:857-859`).
* `packingOrdinalAlloc_isComplete`: Lemma 4 (`lem::ak-add1`, `main.tex:863-873`).
* `bundle_heavy_subset_choreCol`: every heavy item in agent `i`'s bundle lies in her assigned
  column of the `n`-arrangement.
* `exists_small_witness_of_inter_nonempty`: whenever agent `i`'s bundle contains a small item, its
  last added item is small and obeys Proposition 1.
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Heavy Items and Column `n`-Arrangement -/

section HeavyAndColumns

variable {n m : ℕ}

/-- Heavy (large or medium) items `H_i = L_i ∪ M_i = {e ∈ M | s_i(e) > 1 / 3}` for agent `i`
(`main.tex:876`). -/
noncomputable def heavySet (I : FairAllocationInstance n m) (i : Fin n) : Finset (Fin m) :=
  largeSet I i ∪ mediumSet I i

theorem mem_heavySet (I : FairAllocationInstance n m) (i : Fin n) (e : Fin m) :
    e ∈ heavySet I i ↔ (1 / 3 : ℝ) < I.size i e := by
  simp only [heavySet, Finset.mem_union, mem_largeSet, mem_mediumSet]
  constructor
  · rintro (h | ⟨h, _⟩) <;> linarith
  · intro h
    by_cases h2 : (1 / 2 : ℝ) < I.size i e
    · exact Or.inl h2
    · exact Or.inr ⟨h, not_lt.1 h2⟩

theorem disjoint_heavy_small (I : FairAllocationInstance n m) (i : Fin n) :
    Disjoint (heavySet I i) (smallSet I i) :=
  disjoint_largeUnionMedium_small I i

theorem heavy_union_small (I : FairAllocationInstance n m) (i : Fin n) :
    heavySet I i ∪ smallSet I i = Finset.univ :=
  largeUnionMedium_union_small I i

/-- Column `j` of the `n`-arrangement (`{e : Fin m | e.val % n = j.val}`, `main.tex:814`). -/
def choreCol {n m : ℕ} (_hn : 0 < n) (j : Fin n) : Finset (Fin m) :=
  AdditiveValuation.rrTurns n m j

theorem mem_choreCol {hn : 0 < n} {j : Fin n} {e : Fin m} :
    e ∈ choreCol hn j ↔ e.val % n = j.val := by
  simp [choreCol, AdditiveValuation.rrTurns]

theorem pairwiseDisjoint_choreCol (hn : 0 < n) :
    Pairwise fun j₁ j₂ : Fin n => Disjoint (choreCol (m := m) hn j₁) (choreCol hn j₂) := by
  intro j₁ j₂ hne
  refine Finset.disjoint_left.2 fun e h1 h2 => ?_
  exact hne (Fin.ext ((mem_choreCol.1 h1).symm.trans (mem_choreCol.1 h2)))

end HeavyAndColumns

/-! ### Algorithm 3 (`alg:bin-packing-4/3`, `main.tex:822-844`) -/

section Algorithm3

variable {n m : ℕ}

/-- Output record of a single round of Algorithm 3 (`alg:bin-packing-4/3`). -/
structure PackingRoundOut (n m : ℕ) where
  /-- Selected agent `a_k` who leaves at the end of this round. -/
  agent : Fin n
  /-- Bundle `B_j` assigned to `agent`. -/
  bundle : Finset (Fin m)
  /-- Remaining unallocated items `R` after the round. -/
  remItems : Finset (Fin m)
  /-- Remaining active agents `N \ {a_k}` after the round. -/
  remAgents : Finset (Fin n)
  /-- Last item added to `bundle`, if any. -/
  lastItem : Option (Fin m)
  /-- Whether Phase 2 (bag filling) added at least one item in this round. -/
  usedPhase2 : Bool

/-- Phase 1 (bag initialization, lines 4–7 of Algorithm 3): starting from step `step` along column
`j`, adds `e_{j + step * n}` while it lies in `R` and is heavy for some agent in `Nrem`. -/
private noncomputable def phase1Loop (I : FairAllocationInstance n m) (hn : 0 < n) (j : Fin n)
    (Nrem : Finset (Fin n)) :
    ℕ → ℕ → Finset (Fin m) → Finset (Fin m) → Option (Fin n) → Option (Fin m) →
      Finset (Fin m) × Finset (Fin m) × Option (Fin n) × Option (Fin m)
  | 0, _, B, R, sel, last => (B, R, sel, last)
  | fuel + 1, k, B, R, sel, last => by
    classical
    exact
      if hlt : j.val + k * n < m then
        let e : Fin m := ⟨j.val + k * n, hlt⟩
        if hcond : e ∈ R ∧ ∃ i ∈ Nrem, e ∈ heavySet I i then
          phase1Loop I hn j Nrem fuel (k + 1) (insert e B) (R.erase e)
            (some hcond.2.choose) (some e)
        else
          (B, R, sel, last)
      else
        (B, R, sel, last)

/-- Phase 2 (bag filling, lines 8–11 of Algorithm 3): while some agent `i ∈ Nrem` satisfies
`s_i(B) ≤ (1 / n) * s_i(M)` and has an unallocated small item in `R`, selects `i` and adds the
largest-index item `R.max'` into `B`. -/
private noncomputable def phase2Loop (I : FairAllocationInstance n m) (hn : 0 < n)
    (Nrem : Finset (Fin n)) :
    ℕ → Finset (Fin m) → Finset (Fin m) → Option (Fin n) → Option (Fin m) → Bool →
      Finset (Fin m) × Finset (Fin m) × Option (Fin n) × Option (Fin m) × Bool
  | 0, B, R, sel, last, p2 => (B, R, sel, last, p2)
  | fuel + 1, B, R, sel, last, p2 => by
    classical
    exact
      if hcond : ∃ i ∈ Nrem,
          I.bundleSize i B ≤ (1 / (n : ℝ)) * I.bundleSize i Finset.univ ∧
          (R ∩ smallSet I i).Nonempty then
        have hRne : R.Nonempty := by
          obtain ⟨_, _, _, ⟨e, he⟩⟩ := hcond
          exact ⟨e, (Finset.mem_inter.1 he).1⟩
        let e := R.max' hRne
        phase2Loop I hn Nrem fuel (insert e B) (R.erase e) (some hcond.choose) (some e) true
      else
        (B, R, sel, last, p2)

/-- Complete execution of Algorithm 3 (`alg:bin-packing-4/3`) for `r` rounds (`0 ≤ r ≤ n`),
returning the sequence of round records together with remaining items and agents. -/
private noncomputable def runRounds (I : FairAllocationInstance n m) (hn : 0 < n) :
    (r : ℕ) → r ≤ n →
      (Fin r → PackingRoundOut n m) × Finset (Fin m) × Finset (Fin n)
  | 0, _ => (Fin.elim0, Finset.univ, Finset.univ)
  | r + 1, hr => by
    classical
    let prev := runRounds I hn r (Nat.le_of_succ_le hr)
    let R₀ := prev.2.1
    let N₀ := prev.2.2
    let j : Fin n := ⟨r, hr⟩
    let p1 := phase1Loop I hn j N₀ (m + 1) 0 ∅ R₀ none none
    let p2 := phase2Loop I hn N₀ (R₀.card + 1) p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 false
    let ag : Fin n :=
      match p2.2.2.1 with
      | some a => a
      | none =>
        if hN : N₀.Nonempty then N₀.min' hN else ⟨0, hn⟩
    let out : PackingRoundOut n m := {
      agent := ag
      bundle := p2.1
      remItems := p2.2.1
      remAgents := N₀.erase ag
      lastItem := p2.2.2.2.1
      usedPhase2 := p2.2.2.2.2
    }
    exact (Fin.snoc prev.1 out, out.remItems, out.remAgents)

/-- Column-prefix invariant for `R`: within every column `c ≥ r`, `R ∩ choreCol hn c` is downward
closed (an initial segment of column `c`). -/
private def ColPrefixInv (hn : 0 < n) (r : ℕ) (R : Finset (Fin m)) : Prop :=
  ∀ c : Fin n, r ≤ c.val → ∀ e₁ e₂ : Fin m,
    e₁ ∈ choreCol hn c → e₂ ∈ choreCol hn c → e₁ < e₂ → e₂ ∈ R → e₁ ∈ R

/-- Heavy-cleared invariant: every earlier column `c < r` has no remaining item in `R` that is heavy
for any remaining agent `a ∈ Nrem`. -/
private def HeavyClearedInv (I : FairAllocationInstance n m) (hn : 0 < n) (r : ℕ)
    (R : Finset (Fin m)) (Nrem : Finset (Fin n)) : Prop :=
  ∀ c : Fin n, c.val < r → ∀ a ∈ Nrem, ∀ e ∈ R, e ∈ choreCol hn c → e ∉ heavySet I a

/-- Exact specification of `phase1Loop` when `R` satisfies column-prefix at `j` and `I.IsIDO`. -/
private theorem phase1Loop_spec (I : FairAllocationInstance n m) (hn : 0 < n) (hido : I.IsIDO)
    (j : Fin n) (Nrem : Finset (Fin n)) (R₀ : Finset (Fin m))
    (hpref : ∀ e₁ e₂ : Fin m, e₁ ∈ choreCol hn j → e₂ ∈ choreCol hn j →
      e₁ < e₂ → e₂ ∈ R₀ → e₁ ∈ R₀) :
    let res := phase1Loop I hn j Nrem (m + 1) 0 ∅ R₀ none none
    res.1 ⊆ R₀ ∧
    res.1 ⊆ choreCol hn j ∧
    res.2.1 = R₀ \ res.1 ∧
    (∀ a ∈ Nrem, ∀ e ∈ res.2.1, e ∈ choreCol hn j → e ∉ heavySet I a) ∧
    (∀ a, res.2.2.1 = some a → a ∈ Nrem ∧ ∀ e ∈ res.1, e ∈ heavySet I a) ∧
    (res.1 = ∅ ↔ res.2.2.1 = none) ∧
    (res.2.2.2 = none ↔ res.1 = ∅) ∧
    (∀ e, res.2.2.2 = some e → e ∈ res.1) := by
  classical
  -- Induct on `fuel` starting from step `k`, tracking steps `0..k-1` in `B` and `R = R₀ \ B`.
  have hgen : ∀ (fuel k : ℕ) (B R : Finset (Fin m)) (sel : Option (Fin n)) (last : Option (Fin m)),
      m - k < fuel →
      B ⊆ R₀ →
      B ⊆ choreCol hn j →
      (∀ e ∈ B, e.val < j.val + k * n) →
      (∀ t < k, ∀ h : j.val + t * n < m, (⟨j.val + t * n, h⟩ : Fin m) ∈ B) →
      R = R₀ \ B →
      (∀ a, sel = some a → a ∈ Nrem ∧ ∀ e ∈ B, e ∈ heavySet I a) →
      (B = ∅ ↔ sel = none) →
      (last = none ↔ B = ∅) →
      (∀ e, last = some e → e ∈ B) →
      let res := phase1Loop I hn j Nrem fuel k B R sel last
      res.1 ⊆ R₀ ∧
      res.1 ⊆ choreCol hn j ∧
      res.2.1 = R₀ \ res.1 ∧
      (∀ a ∈ Nrem, ∀ e ∈ res.2.1, e ∈ choreCol hn j → e ∉ heavySet I a) ∧
      (∀ a, res.2.2.1 = some a → a ∈ Nrem ∧ ∀ e ∈ res.1, e ∈ heavySet I a) ∧
      (res.1 = ∅ ↔ res.2.2.1 = none) ∧
      (res.2.2.2 = none ↔ res.1 = ∅) ∧
      (∀ e, res.2.2.2 = some e → e ∈ res.1) := by
    intro fuel
    induction fuel with
    | zero => intro k _ _ _ _ hfuel; omega
    | succ fuel ih =>
      intro k B R sel last hfuel hBR₀ hBcol hBlt hBpref hReq hsel hBsel hlastN hlastM
      simp only [phase1Loop]
      split_ifs with hlt hcond
      · let e : Fin m := ⟨j.val + k * n, hlt⟩
        have heR₀ : e ∈ R₀ := (Finset.mem_sdiff.1 (hReq ▸ hcond.1)).1
        have henotB : e ∉ B := (Finset.mem_sdiff.1 (hReq ▸ hcond.1)).2
        have heCol : e ∈ choreCol hn j := by
          rw [mem_choreCol]
          change (j.val + k * n) % n = j.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have ha_mem : hcond.2.choose ∈ Nrem := hcond.2.choose_spec.1
        have he_heavy : e ∈ heavySet I hcond.2.choose := hcond.2.choose_spec.2
        have hklt : k < m := by nlinarith
        refine ih (k + 1) (insert e B) (R.erase e) (some hcond.2.choose) (some e) (by omega)
          (Finset.insert_subset_iff.2 ⟨heR₀, hBR₀⟩)
          (Finset.insert_subset_iff.2 ⟨heCol, hBcol⟩)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hxB
          · change j.val + k * n < j.val + (k + 1) * n
            have := hn; nlinarith
          · have := hBlt x hxB; nlinarith
        · intro t ht htm
          rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt' | rfl
          · exact Finset.mem_insert_of_mem (hBpref t hlt' htm)
          · exact Finset.mem_insert_self _ _
        · rw [hReq]
          ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
          tauto
        · intro a ha
          have haEq : hcond.2.choose = a := Option.some.inj ha
          subst haEq
          refine ⟨ha_mem, fun x hx => ?_⟩
          rcases Finset.mem_insert.1 hx with rfl | hxB
          · exact he_heavy
          · have hxlt : x ≤ e := le_of_lt (hBlt x hxB)
            exact (mem_heavySet I _ x).2 (lt_of_lt_of_le ((mem_heavySet I _ e).1 he_heavy)
              (hido _ hxlt))
        · simp
        · simp
        · intro x hx; rw [← Option.some.inj hx]; exact Finset.mem_insert_self _ _
      · refine ⟨hBR₀, hBcol, hReq, ?_, hsel, hBsel, hlastN, hlastM⟩
        intro a haN x hxR hxCol hxH
        have hxR₀ : x ∈ R₀ := (Finset.mem_sdiff.1 (hReq ▸ hxR)).1
        have hxnotB : x ∉ B := (Finset.mem_sdiff.1 (hReq ▸ hxR)).2
        have hmod : x.val % n = j.val := mem_choreCol.1 hxCol
        have hdiv := Nat.div_add_mod x.val n
        have hcomm : (x.val / n) * n = n * (x.val / n) := Nat.mul_comm _ _
        have hk_le : k ≤ x.val / n := by
          by_contra hlt_div
          have hmemB := hBpref (x.val / n) (Nat.lt_of_not_ge hlt_div) (by omega)
          have hxEq : (⟨j.val + x.val / n * n, by omega⟩ : Fin m) = x :=
            Fin.ext (by dsimp; omega)
          exact hxnotB (hxEq ▸ hmemB)
        let e : Fin m := ⟨j.val + k * n, hlt⟩
        have he_le : e ≤ x := by
          change j.val + k * n ≤ x.val
          have : k * n ≤ x.val / n * n := Nat.mul_le_mul_right n hk_le
          omega
        have heCol : e ∈ choreCol hn j := by
          rw [mem_choreCol]
          change (j.val + k * n) % n = j.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
        have heR₀ : e ∈ R₀ := by
          rcases eq_or_lt_of_le he_le with rfl | hlt_ex
          · exact hxR₀
          · exact hpref e x heCol hxCol hlt_ex hxR₀
        have henotB : e ∉ B := fun hmem => by
          have := hBlt e hmem; exact lt_irrefl _ this
        have heR : e ∈ R := hReq ▸ Finset.mem_sdiff.2 ⟨heR₀, henotB⟩
        have heH : e ∈ heavySet I a :=
          (mem_heavySet I a e).2 (lt_of_lt_of_le ((mem_heavySet I a x).1 hxH) (hido a he_le))
        exact hcond ⟨heR, a, haN, heH⟩
      · refine ⟨hBR₀, hBcol, hReq, ?_, hsel, hBsel, hlastN, hlastM⟩
        intro a _ x hxR hxCol _
        have hxnotB : x ∉ B := (Finset.mem_sdiff.1 (hReq ▸ hxR)).2
        have hmod : x.val % n = j.val := mem_choreCol.1 hxCol
        have hdiv := Nat.div_add_mod x.val n
        have hcomm : (x.val / n) * n = n * (x.val / n) := Nat.mul_comm _ _
        have hlt_k : x.val / n < k := by
          by_contra hge
          have h1 : k * n ≤ x.val / n * n := Nat.mul_le_mul_right n (not_lt.1 hge)
          have h2 := x.isLt
          omega
        have hmemB := hBpref (x.val / n) hlt_k (by omega)
        have hxEq : (⟨j.val + x.val / n * n, by omega⟩ : Fin m) = x :=
          Fin.ext (by dsimp; omega)
        exact hxnotB (hxEq ▸ hmemB)
  exact hgen (m + 1) 0 ∅ R₀ none none (by omega) (Finset.empty_subset _) (Finset.empty_subset _)
    (fun _ h => (Finset.notMem_empty _ h).elim) (fun _ h => (Nat.not_lt_zero _ h).elim)
    (by simp) (fun _ h => by simp at h) (by simp) (by simp) (fun _ h => by simp at h)

/-- Exact specification of `phase2Loop` on an IDO instance. -/
private theorem phase2Loop_spec (I : FairAllocationInstance n m) (hn : 0 < n) (hido : I.IsIDO)
    (Nrem : Finset (Fin n)) (fuel₀ : ℕ) (B₁ R₁ : Finset (Fin m)) (hfuel₀ : R₁.card < fuel₀)
    (sel₁ : Option (Fin n)) (last₁ : Option (Fin m)) (hdisj₁ : Disjoint B₁ R₁)
    (hsel₁ : ∀ a, sel₁ = some a → a ∈ Nrem)
    (hlast₁ : ∀ e, last₁ = some e → e ∈ B₁) :
    let res := phase2Loop I hn Nrem fuel₀ B₁ R₁ sel₁ last₁ false
    B₁ ⊆ res.1 ∧
    res.1 ⊆ B₁ ∪ R₁ ∧
    res.2.1 = R₁ \ (res.1 \ B₁) ∧
    (∀ e₁ e₂ : Fin m, e₁ < e₂ → e₂ ∈ res.2.1 → e₁ ∈ R₁ → e₁ ∈ res.2.1) ∧
    (∀ a ∈ Nrem, (res.2.1 ∩ smallSet I a).Nonempty →
      (1 / (n : ℝ)) * I.bundleSize a Finset.univ < I.bundleSize a res.1) ∧
    (∀ a, res.2.2.1 = some a → a ∈ Nrem) ∧
    (res.2.2.2.2 = false → res.1 = B₁ ∧ res.2.1 = R₁ ∧ res.2.2.1 = sel₁ ∧
      res.2.2.2.1 = last₁) ∧
    (res.2.2.2.2 = true → ∃ a eStar,
      res.2.2.1 = some a ∧ res.2.2.2.1 = some eStar ∧ a ∈ Nrem ∧ eStar ∈ res.1 ∧
      eStar ∈ smallSet I a ∧
      (∀ e ∈ res.1 \ B₁, e ∈ smallSet I a) ∧
      I.bundleSize a (res.1 \ {eStar}) ≤ (1 / (n : ℝ)) * I.bundleSize a Finset.univ) := by
  classical
  have hgen : ∀ (fuel : ℕ) (B R : Finset (Fin m)) (sel : Option (Fin n)) (last : Option (Fin m))
      (p2 : Bool),
      R.card < fuel →
      B₁ ⊆ B →
      B ⊆ B₁ ∪ R₁ →
      R = R₁ \ (B \ B₁) →
      (∀ e₁ e₂ : Fin m, e₁ < e₂ → e₂ ∈ R → e₁ ∈ R₁ → e₁ ∈ R) →
      (∀ e ∈ B \ B₁, ∀ x ∈ R, x < e) →
      (∀ a, sel = some a → a ∈ Nrem) →
      (p2 = false → B = B₁ ∧ R = R₁ ∧ sel = sel₁ ∧ last = last₁) →
      (p2 = true → ∃ a eStar,
        sel = some a ∧ last = some eStar ∧ a ∈ Nrem ∧ eStar ∈ B ∧
        eStar ∈ smallSet I a ∧
        (∀ e ∈ B \ B₁, eStar ≤ e) ∧
        I.bundleSize a (B \ {eStar}) ≤ (1 / (n : ℝ)) * I.bundleSize a Finset.univ) →
      let res := phase2Loop I hn Nrem fuel B R sel last p2
      B₁ ⊆ res.1 ∧
      res.1 ⊆ B₁ ∪ R₁ ∧
      res.2.1 = R₁ \ (res.1 \ B₁) ∧
      (∀ e₁ e₂ : Fin m, e₁ < e₂ → e₂ ∈ res.2.1 → e₁ ∈ R₁ → e₁ ∈ res.2.1) ∧
      (∀ a ∈ Nrem, (res.2.1 ∩ smallSet I a).Nonempty →
        (1 / (n : ℝ)) * I.bundleSize a Finset.univ < I.bundleSize a res.1) ∧
      (∀ a, res.2.2.1 = some a → a ∈ Nrem) ∧
      (res.2.2.2.2 = false → res.1 = B₁ ∧ res.2.1 = R₁ ∧ res.2.2.1 = sel₁ ∧
        res.2.2.2.1 = last₁) ∧
      (res.2.2.2.2 = true → ∃ a eStar,
        res.2.2.1 = some a ∧ res.2.2.2.1 = some eStar ∧ a ∈ Nrem ∧ eStar ∈ res.1 ∧
        eStar ∈ smallSet I a ∧
        (∀ e ∈ res.1 \ B₁, e ∈ smallSet I a) ∧
        I.bundleSize a (res.1 \ {eStar}) ≤ (1 / (n : ℝ)) * I.bundleSize a Finset.univ) := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ hfuel; omega
    | succ fuel ih =>
      intro B R sel last p2 hfuel hB₁sub hBsub hReq hRdown hBalt hsel hp2F hp2T
      simp only [phase2Loop]
      split_ifs with hcond
      · have hRne : R.Nonempty := by
          obtain ⟨_, _, _, ⟨e, he⟩⟩ := hcond
          exact ⟨e, (Finset.mem_inter.1 he).1⟩
        let e := R.max' hRne
        have heR : e ∈ R := Finset.max'_mem R hRne
        have heR₁ : e ∈ R₁ := (Finset.mem_sdiff.1 (hReq ▸ heR)).1
        have henotB : e ∉ B := fun heB => by
          have henotB₁ : e ∉ B₁ := fun h => Finset.disjoint_left.1 hdisj₁ h heR₁
          exact (Finset.mem_sdiff.1 (hReq ▸ heR)).2 (Finset.mem_sdiff.2 ⟨heB, henotB₁⟩)
        let a := hcond.choose
        have haN : a ∈ Nrem := hcond.choose_spec.1
        have haSize : I.bundleSize a B ≤ (1 / (n : ℝ)) * I.bundleSize a Finset.univ :=
          hcond.choose_spec.2.1
        have heSmall : e ∈ smallSet I a := by
          obtain ⟨e', he'⟩ := hcond.choose_spec.2.2
          have hle : e' ≤ e := Finset.le_max' R e' (Finset.mem_inter.1 he').1
          exact (mem_smallSet I a e).2
            ((hido a hle).trans ((mem_smallSet I a e').1 (Finset.mem_inter.1 he').2))
        have hRcard : (R.erase e).card < fuel := by
          have hpos : 0 < R.card := Finset.card_pos.2 hRne
          rw [Finset.card_erase_of_mem heR]; omega
        refine ih (insert e B) (R.erase e) (some a) (some e) true hRcard
          (hB₁sub.trans (Finset.subset_insert _ _))
          (Finset.insert_subset_iff.2 ⟨Finset.mem_union_right _ heR₁, hBsub⟩)
          ?_ ?_ ?_ ?_ (by simp) ?_
        · rw [hReq]
          ext x
          simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert]
          have henotB₁ : e ∉ B₁ := fun h => Finset.disjoint_left.1 hdisj₁ h heR₁
          constructor
          · rintro ⟨hne, hxR₁, hnot⟩
            exact ⟨hxR₁, fun h => hnot ⟨h.1.resolve_left hne, h.2⟩⟩
          · rintro ⟨hxR₁, hnot⟩
            refine ⟨fun hEq => hnot ⟨Or.inl hEq, hEq ▸ henotB₁⟩, hxR₁, fun h =>
              hnot ⟨Or.inr h.1, h.2⟩⟩
        · intro x₁ x₂ hlt hx₂ hx₁R₁
          obtain ⟨hx₂ne, hx₂R⟩ := Finset.mem_erase.1 hx₂
          have hx₁R : x₁ ∈ R := hRdown x₁ x₂ hlt hx₂R hx₁R₁
          have hx₁ne : x₁ ≠ e := fun hEq => by
            have hle : x₂ ≤ e := Finset.le_max' R x₂ hx₂R
            rw [← hEq] at hle
            exact not_lt_of_ge hle hlt
          exact Finset.mem_erase.2 ⟨hx₁ne, hx₁R⟩
        · intro y hy x hx
          obtain ⟨hxne, hxR⟩ := Finset.mem_erase.1 hx
          rcases Finset.mem_insert.1 (Finset.mem_sdiff.1 hy).1 with rfl | hyB
          · exact lt_of_le_of_ne (Finset.le_max' R x hxR) hxne
          · exact hBalt y (Finset.mem_sdiff.2 ⟨hyB, (Finset.mem_sdiff.1 hy).2⟩) x hxR
        · intro x hx; rw [← Option.some.inj hx]; exact haN
        · intro _
          refine ⟨a, e, rfl, rfl, haN, Finset.mem_insert_self _ _, heSmall, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.1 (Finset.mem_sdiff.1 hy).1 with rfl | hyB
            · exact le_rfl
            · exact le_of_lt (hBalt y (Finset.mem_sdiff.2 ⟨hyB, (Finset.mem_sdiff.1 hy).2⟩) e heR)
          · have hEq : insert e B \ {e} = B := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | hxB, hne⟩
                · exact (hne rfl).elim
                · exact hxB
              · intro hxB; exact ⟨Or.inr hxB, fun hEq => henotB (hEq ▸ hxB)⟩
            rw [hEq]; exact haSize
      · refine ⟨hB₁sub, hBsub, hReq, hRdown, ?_, hsel, hp2F, ?_⟩
        · intro a haN hSm
          by_contra hle
          exact hcond ⟨a, haN, not_lt.1 hle, hSm⟩
        · intro hp2
          obtain ⟨a, eStar, hselEq, hlastEq, haN, heStarB, heStarSm, hmin, hbd⟩ := hp2T hp2
          refine ⟨a, eStar, hselEq, hlastEq, haN, heStarB, heStarSm, ?_, hbd⟩
          intro y hy
          exact (mem_smallSet I a y).2
            ((hido a (hmin y hy)).trans ((mem_smallSet I a eStar).1 heStarSm))
  have _ := hlast₁
  exact hgen fuel₀ B₁ R₁ sel₁ last₁ false hfuel₀ Finset.Subset.rfl
    Finset.subset_union_left (by simp) (fun _ _ _ _ h => h)
    (fun _ h => by simp at h) hsel₁ (fun _ => ⟨rfl, rfl, rfl, rfl⟩) (by simp)

/-- Master inductive invariant of Algorithm 3 (`runRounds`) through `r ≤ n` rounds on an IDO
instance. -/
private theorem runRounds_inv (I : FairAllocationInstance n m) (hn : 0 < n) (hido : I.IsIDO)
    (r : ℕ) (hr : r ≤ n) :
    let st := runRounds I hn r hr
    let out := st.1
    let R := st.2.1
    let Nrem := st.2.2
    -- 1. Selected agents are distinct, outside `Nrem`, and together with `Nrem` partition `Fin n`.
    Function.Injective (fun t : Fin r => (out t).agent) ∧
    (∀ t : Fin r, (out t).agent ∉ Nrem) ∧
    (∀ a : Fin n, a ∈ Nrem ∨ ∃ t : Fin r, (out t).agent = a) ∧
    Nrem.card = n - r ∧
    -- 2. Bundles and `R` are pairwise disjoint and partition `Finset.univ`.
    Pairwise (fun t₁ t₂ : Fin r => Disjoint (out t₁).bundle (out t₂).bundle) ∧
    (∀ t : Fin r, Disjoint (out t).bundle R) ∧
    (∀ e : Fin m, e ∈ R ∨ ∃ t : Fin r, e ∈ (out t).bundle) ∧
    -- 3. Structural invariants `ColPrefixInv` and `HeavyClearedInv`.
    ColPrefixInv hn r R ∧
    HeavyClearedInv I hn r R Nrem ∧
    -- 4. Round-by-round properties for Propositions 1–2 and Lemma 5.
    (∀ t : Fin r, (out t).bundle ∩ heavySet I (out t).agent ⊆
      choreCol hn ⟨t.val, lt_of_lt_of_le t.isLt hr⟩) ∧
    (∀ t : Fin r, ∀ eStar, (out t).lastItem = some eStar → eStar ∈ smallSet I (out t).agent →
      eStar ∈ (out t).bundle ∧
      I.bundleSize (out t).agent ((out t).bundle \ {eStar}) ≤
        (1 / (n : ℝ)) * I.bundleSize (out t).agent Finset.univ) ∧
    (∀ t : Fin r, ((out t).bundle ∩ smallSet I (out t).agent).Nonempty →
      ∃ eStar ∈ (out t).bundle ∩ smallSet I (out t).agent,
        (out t).lastItem = some eStar ∧
        I.bundleSize (out t).agent ((out t).bundle \ {eStar}) ≤
          (1 / (n : ℝ)) * I.bundleSize (out t).agent Finset.univ) ∧
    (∀ t : Fin r, ∀ a : Fin n,
      (a ∈ Nrem ∨ ∃ t' : Fin r, t < t' ∧ (out t').agent = a) →
      ((out t).remItems ∩ smallSet I a).Nonempty →
      (1 / (n : ℝ)) * I.bundleSize a Finset.univ < I.bundleSize a (out t).bundle) ∧
    (∀ t : Fin r, R ⊆ (out t).remItems) := by
  classical
  induction r with
  | zero =>
    refine ⟨fun t => t.elim0, fun t => t.elim0, fun a => Or.inl (Finset.mem_univ a),
      by simp [runRounds], fun t => t.elim0, fun t => t.elim0, fun e => Or.inl (Finset.mem_univ e),
      fun _ _ _ _ _ _ _ _ => Finset.mem_univ _,
      fun c hc => (Nat.not_lt_zero _ hc).elim,
      fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  | succ r ih =>
    obtain ⟨hinj, hnotN, hcovN, hNcard, hdisjB, hdisjR, hcovE, hpref, hheavy,
      hHcol, hprop1a, hprop1b, hprop2, hRsub⟩ := ih (Nat.le_of_succ_le hr)
    let prev := runRounds I hn r (Nat.le_of_succ_le hr)
    let out0 := prev.1
    let R₀ := prev.2.1
    let N₀ := prev.2.2
    let j : Fin n := ⟨r, hr⟩
    have hN₀ne : N₀.Nonempty := Finset.card_pos.1 (by
      change (runRounds I hn r (Nat.le_of_succ_le hr)).2.2.card > 0; omega)
    let p1 := phase1Loop I hn j N₀ (m + 1) 0 ∅ R₀ none none
    obtain ⟨hp1_R₀, hp1_col, hp1_rem, hp1_clr, hp1_sel, hp1_empty, hp1_lastN, hp1_lastM⟩ :=
      phase1Loop_spec I hn hido j N₀ R₀ (hpref j le_rfl)
    have hdisj_p1 : Disjoint p1.1 p1.2.1 := by
      rw [hp1_rem]; exact Finset.disjoint_sdiff
    have hcard_p1 : p1.2.1.card < R₀.card + 1 := by
      have : p1.2.1.card ≤ R₀.card := by rw [hp1_rem]; exact Finset.card_le_card Finset.sdiff_subset
      omega
    let p2 := phase2Loop I hn N₀ (R₀.card + 1) p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 false
    obtain ⟨hp2_B1, hp2_sub, hp2_rem, hp2_down, hp2_gt, hp2_sel, hp2_F, hp2_T⟩ :=
      phase2Loop_spec I hn hido N₀ (R₀.card + 1) p1.1 p1.2.1 hcard_p1 p1.2.2.1 p1.2.2.2 hdisj_p1
        (fun a h => (hp1_sel a h).1) hp1_lastM
    let ag : Fin n :=
      match p2.2.2.1 with
      | some a => a
      | none => if hN : N₀.Nonempty then N₀.min' hN else ⟨0, hn⟩
    have hag_inN₀ : ag ∈ N₀ := by
      dsimp only [ag]
      cases hs : p2.2.2.1 with
      | some a => exact hp2_sel a hs
      | none => rw [dite_eq_left hN₀ne]; exact Finset.min'_mem N₀ hN₀ne
    let outCur : PackingRoundOut n m := {
      agent := ag
      bundle := p2.1
      remItems := p2.2.1
      remAgents := N₀.erase ag
      lastItem := p2.2.2.2.1
      usedPhase2 := p2.2.2.2.2
    }
    have hBcur_R₀ : outCur.bundle ⊆ R₀ := by
      refine hp2_sub.trans (Finset.union_subset hp1_R₀ ?_)
      rw [hp1_rem]; exact Finset.sdiff_subset
    have hRcur_eq : outCur.remItems = R₀ \ outCur.bundle := by
      have hmem1 : ∀ x, x ∈ p1.2.1 ↔ x ∈ R₀ ∧ x ∉ p1.1 := fun x => by
        rw [hp1_rem]; exact Finset.mem_sdiff
      change p2.2.1 = R₀ \ p2.1
      rw [hp2_rem]
      ext e
      simp only [Finset.mem_sdiff, hmem1]
      constructor
      · rintro ⟨⟨heR₀, henot1⟩, hnot2⟩
        exact ⟨heR₀, fun he2 => hnot2 ⟨he2, henot1⟩⟩
      · rintro ⟨heR₀, henot2⟩
        exact ⟨⟨heR₀, fun he1 => henot2 (hp2_B1 he1)⟩, fun h => henot2 h.1⟩
    have hRcur_sub_R₀ : outCur.remItems ⊆ R₀ := by rw [hRcur_eq]; exact Finset.sdiff_subset
    have hRcur_disj_Bcur : Disjoint outCur.bundle outCur.remItems := by
      rw [hRcur_eq]; exact Finset.disjoint_sdiff
    -- Show `outCur.bundle ∩ heavySet I ag ⊆ choreCol hn j`.
    have hHcol_cur : outCur.bundle ∩ heavySet I ag ⊆ choreCol hn j := by
      cases hp2b : p2.2.2.2.2 with
      | false =>
        obtain ⟨hB1, _, _, _⟩ := hp2_F hp2b
        intro e he
        exact hp1_col (hB1 ▸ (Finset.mem_inter.1 he).1)
      | true =>
        obtain ⟨a, _, hselEq, _, _, _, _, hSm_diff, _⟩ := hp2_T hp2b
        have hagEq : ag = a := by dsimp [ag]; rw [hselEq]
        intro e he
        obtain ⟨heB, heH⟩ := Finset.mem_inter.1 he
        by_cases he1 : e ∈ p1.1
        · exact hp1_col he1
        · have heSm : e ∈ smallSet I ag := hagEq ▸ hSm_diff e (Finset.mem_sdiff.2 ⟨heB, he1⟩)
          exact (Finset.disjoint_left.1 (disjoint_heavy_small I ag) heH heSm).elim
    -- Show Proposition 1 (both forms) for `outCur`.
    have hprop1a_cur : ∀ eStar, outCur.lastItem = some eStar → eStar ∈ smallSet I ag →
        eStar ∈ outCur.bundle ∧
        I.bundleSize ag (outCur.bundle \ {eStar}) ≤
          (1 / (n : ℝ)) * I.bundleSize ag Finset.univ := by
      intro eStar hlast heSm
      cases hp2b : p2.2.2.2.2 with
      | false =>
        obtain ⟨hB1, _, hsel1, hlast1⟩ := hp2_F hp2b
        have hlast_p1 : p1.2.2.2 = some eStar := hlast1.symm.trans hlast
        have hp1_ne : p1.1 ≠ ∅ := fun hemp => by
          have := hp1_lastN.2 hemp; rw [hlast_p1] at this; simp at this
        have hsel_ne : p1.2.2.1 ≠ none := fun hnone => hp1_ne (hp1_empty.2 hnone)
        cases hsel_p1 : p1.2.2.1 with
        | none => exact (hsel_ne hsel_p1).elim
        | some a =>
          have hagEq : ag = a := by dsimp [ag]; rw [hsel1, hsel_p1]
          have heH : eStar ∈ heavySet I ag :=
            hagEq ▸ (hp1_sel a hsel_p1).2 eStar (hp1_lastM eStar hlast_p1)
          exact (Finset.disjoint_left.1 (disjoint_heavy_small I ag) heH heSm).elim
      | true =>
        obtain ⟨a, eStar', hselEq, hlastEq, _, heStarB, _, _, hbd⟩ := hp2_T hp2b
        have hagEq : ag = a := by dsimp [ag]; rw [hselEq]
        have heEq : eStar = eStar' := Option.some.inj (hlast.symm.trans hlastEq)
        rw [hagEq, heEq]
        exact ⟨heStarB, hbd⟩
    have hprop1b_cur : (outCur.bundle ∩ smallSet I ag).Nonempty →
        ∃ eStar ∈ outCur.bundle ∩ smallSet I ag,
          outCur.lastItem = some eStar ∧
          I.bundleSize ag (outCur.bundle \ {eStar}) ≤
            (1 / (n : ℝ)) * I.bundleSize ag Finset.univ := by
      intro ⟨e0, he0⟩
      cases hp2b : p2.2.2.2.2 with
      | false =>
        obtain ⟨hB1, _, hsel1, _⟩ := hp2_F hp2b
        have he0_p1 : e0 ∈ p1.1 := hB1 ▸ (Finset.mem_inter.1 he0).1
        have hp1_ne : p1.1 ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨e0, he0_p1⟩
        cases hsel_p1 : p1.2.2.1 with
        | none => exact (hp1_ne (hp1_empty.2 hsel_p1)).elim
        | some a =>
          have hagEq : ag = a := by dsimp [ag]; rw [hsel1, hsel_p1]
          have heH : e0 ∈ heavySet I ag := hagEq ▸ (hp1_sel a hsel_p1).2 e0 he0_p1
          exact (Finset.disjoint_left.1 (disjoint_heavy_small I ag) heH
            (Finset.mem_inter.1 he0).2).elim
      | true =>
        obtain ⟨a, eStar, hselEq, hlastEq, _, heStarB, heStarSm, _, hbd⟩ := hp2_T hp2b
        have hagEq : ag = a := by dsimp [ag]; rw [hselEq]
        rw [hagEq]
        exact ⟨eStar, Finset.mem_inter.2 ⟨heStarB, heStarSm⟩, hlastEq, hbd⟩
    -- Now assemble all 14 inductive invariants for `r + 1`!
    let out1 : Fin (r + 1) → PackingRoundOut n m :=
      Fin.snoc (α := fun _ => PackingRoundOut n m) out0 outCur
    change (
      Function.Injective (fun t : Fin (r + 1) => (out1 t).agent) ∧
      (∀ t : Fin (r + 1), (out1 t).agent ∉ outCur.remAgents) ∧
      (∀ a : Fin n, a ∈ outCur.remAgents ∨ ∃ t : Fin (r + 1), (out1 t).agent = a) ∧
      outCur.remAgents.card = n - (r + 1) ∧
      Pairwise (fun t₁ t₂ : Fin (r + 1) => Disjoint (out1 t₁).bundle (out1 t₂).bundle) ∧
      (∀ t : Fin (r + 1), Disjoint (out1 t).bundle outCur.remItems) ∧
      (∀ e : Fin m, e ∈ outCur.remItems ∨ ∃ t : Fin (r + 1), e ∈ (out1 t).bundle) ∧
      ColPrefixInv hn (r + 1) outCur.remItems ∧
      HeavyClearedInv I hn (r + 1) outCur.remItems outCur.remAgents ∧
      (∀ t : Fin (r + 1), (out1 t).bundle ∩ heavySet I (out1 t).agent ⊆
        choreCol hn ⟨t.val, lt_of_lt_of_le t.isLt hr⟩) ∧
      (∀ t : Fin (r + 1), ∀ eStar, (out1 t).lastItem = some eStar →
        eStar ∈ smallSet I (out1 t).agent →
        eStar ∈ (out1 t).bundle ∧
        I.bundleSize (out1 t).agent ((out1 t).bundle \ {eStar}) ≤
          (1 / (n : ℝ)) * I.bundleSize (out1 t).agent Finset.univ) ∧
      (∀ t : Fin (r + 1),
        ((out1 t).bundle ∩ smallSet I (out1 t).agent).Nonempty →
        ∃ eStar ∈ (out1 t).bundle ∩ smallSet I (out1 t).agent,
          (out1 t).lastItem = some eStar ∧
          I.bundleSize (out1 t).agent ((out1 t).bundle \ {eStar}) ≤
            (1 / (n : ℝ)) * I.bundleSize (out1 t).agent Finset.univ) ∧
      (∀ t : Fin (r + 1), ∀ a : Fin n,
        (a ∈ outCur.remAgents ∨ ∃ t' : Fin (r + 1), t < t' ∧ (out1 t').agent = a) →
        ((out1 t).remItems ∩ smallSet I a).Nonempty →
        (1 / (n : ℝ)) * I.bundleSize a Finset.univ < I.bundleSize a (out1 t).bundle) ∧
      (∀ t : Fin (r + 1), outCur.remItems ⊆ (out1 t).remItems))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
        intro hEq
      · rfl
      · dsimp only [out1] at hEq
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact (hnotN b' (hEq ▸ hag_inN₀)).elim
      · dsimp only [out1] at hEq
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hEq
        exact (hnotN a' (hEq.symm ▸ hag_inN₀)).elim
      · dsimp only [out1] at hEq
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hEq
        exact congrArg Fin.castSucc (hinj hEq)
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp [out1, outCur]
      · dsimp only [out1]; rw [Fin.snoc_castSucc]
        exact fun h => hnotN t' (Finset.mem_of_mem_erase h)
    · intro a
      rcases hcovN a with haN | ⟨t', ht'⟩
      · by_cases hEq : a = ag
        · exact Or.inr ⟨Fin.last r, by simp [out1, outCur, hEq]⟩
        · exact Or.inl (Finset.mem_erase.2 ⟨hEq, haN⟩)
      · exact Or.inr ⟨t'.castSucc, by simpa [out1] using ht'⟩
    · change (N₀.erase ag).card = n - (r + 1)
      rw [Finset.card_erase_of_mem hag_inN₀, hNcard]; omega
    · intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;>
        intro hab
      · exact (hab rfl).elim
      · dsimp only [out1]; rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisjR b').symm.mono_left hBcur_R₀
      · dsimp only [out1]; rw [Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisjR a').mono_right hBcur_R₀
      · dsimp only [out1]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hdisjB fun hEq => hab (congrArg Fin.castSucc hEq)
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simpa [out1] using hRcur_disj_Bcur
      · dsimp only [out1]; rw [Fin.snoc_castSucc]
        exact (hdisjR t').mono_right hRcur_sub_R₀
    · intro e
      rcases hcovE e with heR | ⟨t', ht'⟩
      · by_cases heB : e ∈ outCur.bundle
        · exact Or.inr ⟨Fin.last r, by simpa [out1] using heB⟩
        · exact Or.inl (hRcur_eq ▸ Finset.mem_sdiff.2 ⟨heR, heB⟩)
      · exact Or.inr ⟨t'.castSucc, by simpa [out1] using ht'⟩
    · intro c hc e₁ e₂ hc₁ hc₂ hlt he₂
      have he₂p1 : e₂ ∈ p1.2.1 := by
        change e₂ ∈ p2.2.1 at he₂
        rw [hp2_rem] at he₂
        exact (Finset.mem_sdiff.1 he₂).1
      have he₂R₀ : e₂ ∈ R₀ := (Finset.mem_sdiff.1 (hp1_rem ▸ he₂p1)).1
      have he₁R₀ : e₁ ∈ R₀ := hpref c (by omega) e₁ e₂ hc₁ hc₂ hlt he₂R₀
      have hne_cj : c ≠ j := fun hEq => by
        have := congrArg Fin.val hEq; dsimp [j] at this; omega
      have he₁p1 : e₁ ∈ p1.2.1 := by
        rw [hp1_rem]
        refine Finset.mem_sdiff.2 ⟨he₁R₀, fun he₁B => ?_⟩
        exact Finset.disjoint_left.1 (pairwiseDisjoint_choreCol hn hne_cj) hc₁ (hp1_col he₁B)
      exact hp2_down e₁ e₂ hlt he₂ he₁p1
    · intro c hc a haN' e heR heCol
      have haN₀ : a ∈ N₀ := Finset.mem_of_mem_erase haN'
      have heR₀ : e ∈ R₀ := hRcur_sub_R₀ heR
      have hep1 : e ∈ p1.2.1 := by
        change e ∈ p2.2.1 at heR
        rw [hp2_rem] at heR
        exact (Finset.mem_sdiff.1 heR).1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hlt | hEq
      · exact hheavy c hlt a haN₀ e heR₀ heCol
      · have hcj : c = j := Fin.ext hEq
        exact hp1_clr a haN₀ e hep1 (hcj ▸ heCol)
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simpa [out1, j] using hHcol_cur
      · simpa [out1] using hHcol t'
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simpa [out1, outCur] using hprop1a_cur
      · simpa [out1] using hprop1a t'
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simpa [out1, outCur] using hprop1b_cur
      · simpa [out1] using hprop1b t'
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · intro a ha hSm
        dsimp only [out1] at hSm ⊢
        rw [Fin.snoc_last] at hSm ⊢
        have haN₀ : a ∈ N₀ := by
          rcases ha with haRem | ⟨t', hlt, _⟩
          · exact Finset.mem_of_mem_erase haRem
          · exact (not_lt_of_ge (Fin.le_last t') hlt).elim
        exact hp2_gt a haN₀ hSm
      · intro a ha hSm
        dsimp only [out1] at hSm ⊢
        rw [Fin.snoc_castSucc] at hSm ⊢
        have ha_prev : a ∈ N₀ ∨ ∃ t'' : Fin r, t' < t'' ∧ (out0 t'').agent = a := by
          rcases ha with haRem | ⟨t'', hlt, ht''⟩
          · exact Or.inl (Finset.mem_of_mem_erase haRem)
          · refine Fin.lastCases ?_ (fun t₂ => ?_) t'' hlt ht''
            · intro _ hEq
              dsimp only [out1] at hEq
              rw [Fin.snoc_last] at hEq
              exact Or.inl (hEq ▸ hag_inN₀)
            · intro hlt' hEq
              dsimp only [out1] at hEq
              rw [Fin.snoc_castSucc] at hEq
              exact Or.inr ⟨t₂, hlt', hEq⟩
        exact hprop2 t' a ha_prev hSm
    · intro t
      refine Fin.lastCases ?_ (fun t' => ?_) t
      · simp [out1]
      · dsimp only [out1]; rw [Fin.snoc_castSucc]
        exact hRcur_sub_R₀.trans (hRsub t')

/-- Round records `Fin n → PackingRoundOut n m` produced by Algorithm 3 (`alg:bin-packing-4/3`). -/
noncomputable def packingOrdinalRounds (I : FairAllocationInstance n m) (hn : 0 < n) :
    Fin n → PackingRoundOut n m :=
  (runRounds I hn n le_rfl).1

/-- Bijection `agent ↦ round index` in Algorithm 3 on an IDO instance. -/
noncomputable def roundOfAgent (I : FairAllocationInstance n m) (hn : 0 < n)
    (hido : I.IsIDO) : Fin n ≃ Fin n :=
  let hinj := (runRounds_inv I hn hido n le_rfl).1
  (Equiv.ofBijective (fun t : Fin n => (packingOrdinalRounds I hn t).agent)
    (Finite.injective_iff_bijective.1 hinj)).symm

theorem roundOfAgent_spec (I : FairAllocationInstance n m) (hn : 0 < n) (hido : I.IsIDO)
    (a : Fin n) : (packingOrdinalRounds I hn (roundOfAgent I hn hido a)).agent = a := by
  dsimp only [roundOfAgent]
  exact Equiv.ofBijective_apply_symm_apply
    (fun t : Fin n => (packingOrdinalRounds I hn t).agent) _ a

/-- Bundle allocation returned by Algorithm 3 (`alg:bin-packing-4/3`) on an IDO instance. -/
noncomputable def packingOrdinalAlloc (I : FairAllocationInstance n m) (hn : 0 < n)
    (hido : I.IsIDO) : BundleAllocation n m where
  bundle a := (packingOrdinalRounds I hn (roundOfAgent I hn hido a)).bundle
  pairwiseDisjoint a b hab := by
    have hdisj := (runRounds_inv I hn hido n le_rfl).2.2.2.2.1
    exact hdisj fun hEq => hab ((roundOfAgent I hn hido).injective hEq)

/-! ### Propositions 1–2 and Lemmas 4–5 -/

/-- **Proposition 1** (`prop:ak-add1`, `main.tex:849-855`): if the last item `e*` added to agent
`a`'s bundle in Algorithm 3 is small for `a`, then `s_a(A_a \ {e*}) ≤ (1 / n) * s_a(M)`. -/
theorem prop_last_small_bound {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (a : Fin n) (eStar : Fin m)
    (hlast : (packingOrdinalRounds I hn (roundOfAgent I hn hido a)).lastItem = some eStar)
    (hsmall : eStar ∈ smallSet I a) :
    I.bundleSize a ((packingOrdinalAlloc I hn hido).bundle a \ {eStar}) ≤
      (1 / (n : ℝ)) * I.bundleSize a Finset.univ := by
  have hinv := (runRounds_inv I hn hido n le_rfl).2.2.2.2.2.2.2.2.2.2.1
    (roundOfAgent I hn hido a) eStar hlast
  have hag : ((runRounds I hn n le_rfl).1 (roundOfAgent I hn hido a)).agent = a :=
    roundOfAgent_spec I hn hido a
  rw [hag] at hinv
  exact (hinv hsmall).2

/-- **Proposition 2** (`prop:ak-add2`, `main.tex:857-859`): if agent `a_j` receives her bundle in an
earlier round than `a_i` and after `a_j`'s round there remains an unallocated small item for `a_i`,
then `s_{a_i}(A_{a_j}) > (1 / n) * s_{a_i}(M)`. -/
theorem prop_earlier_bundle_gt {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (a_i a_j : Fin n)
    (hearlier : roundOfAgent I hn hido a_j < roundOfAgent I hn hido a_i)
    (hremSmall :
      ((packingOrdinalRounds I hn (roundOfAgent I hn hido a_j)).remItems ∩
        smallSet I a_i).Nonempty) :
    (1 / (n : ℝ)) * I.bundleSize a_i Finset.univ <
      I.bundleSize a_i ((packingOrdinalAlloc I hn hido).bundle a_j) := by
  have hinv := (runRounds_inv I hn hido n le_rfl).2.2.2.2.2.2.2.2.2.2.2.2.1
    (roundOfAgent I hn hido a_j) a_i
    (Or.inr ⟨roundOfAgent I hn hido a_i, hearlier, roundOfAgent_spec I hn hido a_i⟩) hremSmall
  exact hinv

/-- **Lemma 4** (`lem::ak-add1`, `main.tex:863-873`): Algorithm 3 allocates all items at
termination (`IsComplete`). -/
theorem packingOrdinalAlloc_isComplete {I : FairAllocationInstance n m} (hn : 0 < n)
    (hido : I.IsIDO) : (packingOrdinalAlloc I hn hido).IsComplete := by
  classical
  -- Show the remaining item set `R_n` after round `n - 1` is empty!
  have hRn_empty : (runRounds I hn n le_rfl).2.1 = ∅ := by
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    let prev := runRounds I hn (n - 1) (by omega)
    let out0 := prev.1
    let R₀ := prev.2.1
    let N₀ := prev.2.2
    obtain ⟨_, _, _, hNcard, hdisjB, hdisjR, hcovE, hpref, hheavy, _, _, _, hprop2, hRsub⟩ :=
      runRounds_inv I hn hido (n - 1) (by omega)
    have hN₀card : N₀.card = 1 := by
      change (runRounds I hn (n - 1) (by omega)).2.2.card = 1
      rw [hNcard]; omega
    obtain ⟨aLast, hN₀eq⟩ := Finset.card_eq_one.1 hN₀card
    have haLast_mem : aLast ∈ N₀ := by rw [hN₀eq]; simp
    let jLast : Fin n := ⟨n - 1, by omega⟩
    let p1 := phase1Loop I hn jLast N₀ (m + 1) 0 ∅ R₀ none none
    obtain ⟨hp1_R₀, hp1_col, hp1_rem, hp1_clr, hp1_sel, _, _, hp1_lastM⟩ :=
      phase1Loop_spec I hn hido jLast N₀ R₀ (hpref jLast le_rfl)
    have hdisj_p1 : Disjoint p1.1 p1.2.1 := by rw [hp1_rem]; exact Finset.disjoint_sdiff
    have hcard_p1 : p1.2.1.card < R₀.card + 1 := by
      have : p1.2.1.card ≤ R₀.card := by rw [hp1_rem]; exact Finset.card_le_card Finset.sdiff_subset
      omega
    let p2 := phase2Loop I hn N₀ (R₀.card + 1) p1.1 p1.2.1 p1.2.2.1 p1.2.2.2 false
    obtain ⟨_, hp2_sub, hp2_rem, _, hp2_gt, _, _, _⟩ :=
      phase2Loop_spec I hn hido N₀ (R₀.card + 1) p1.1 p1.2.1 hcard_p1 p1.2.2.1 p1.2.2.2 hdisj_p1
        (fun a h => (hp1_sel a h).1) hp1_lastM
    have hRn_eq : (runRounds I hn n le_rfl).2.1 = p2.2.1 := by
      have hcongr : ∀ {r₁ r₂ : ℕ} (h₁ : r₁ ≤ n) (h₂ : r₂ ≤ n), r₁ = r₂ →
          (runRounds I hn r₁ h₁).2.1 = (runRounds I hn r₂ h₂).2.1 := by
        intro r₁ r₂ h₁ h₂ hEq; subst hEq; rfl
      exact (hcongr le_rfl (by omega) hn_eq.symm)
    rw [hRn_eq]
    -- Every item in `p1.2.1` (and hence `p2.2.1`) MUST be small for `aLast`!
    have hp1_rem_small : ∀ e ∈ p1.2.1, e ∈ smallSet I aLast := by
      intro e he
      have heR₀ : e ∈ R₀ := (Finset.mem_sdiff.1 (hp1_rem ▸ he)).1
      let c : Fin n := ⟨e.val % n, Nat.mod_lt e.val hn⟩
      have heCol : e ∈ choreCol hn c := by rw [mem_choreCol]
      have hnotH : e ∉ heavySet I aLast := by
        by_cases hlt : c.val < n - 1
        · exact hheavy c hlt aLast haLast_mem e heR₀ heCol
        · have hcj : c = jLast := Fin.ext (by have := c.isLt; dsimp [jLast]; omega)
          exact hp1_clr aLast haLast_mem e he (hcj ▸ heCol)
      have hmemU : e ∈ heavySet I aLast ∪ smallSet I aLast := by
        rw [heavy_union_small]; exact Finset.mem_univ e
      exact (Finset.mem_union.1 hmemU).resolve_left hnotH
    by_contra hne
    have hp2_ne : p2.2.1.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    obtain ⟨e₀, he₀⟩ := hp2_ne
    have he₀_p1 : e₀ ∈ p1.2.1 := (Finset.mem_sdiff.1 (hp2_rem ▸ he₀)).1
    have he₀_R₀ : e₀ ∈ R₀ := (Finset.mem_sdiff.1 (hp1_rem ▸ he₀_p1)).1
    have he₀_Sm : e₀ ∈ smallSet I aLast := hp1_rem_small e₀ he₀_p1
    -- Since `e₀ ∈ R₀ ∩ smallSet I aLast`, by `hRsub` + `hprop2`, every earlier bundle `out0 t`
    -- has size `> (1 / n) * s(univ)` for `aLast`!
    have hgt_all : ∀ t : Fin (n - 1),
        (1 / (n : ℝ)) * I.bundleSize aLast Finset.univ < I.bundleSize aLast (out0 t).bundle := by
      intro t
      exact hprop2 t aLast (Or.inl haLast_mem)
        ⟨e₀, Finset.mem_inter.2 ⟨hRsub t he₀_R₀, he₀_Sm⟩⟩
    -- Partition `Finset.univ` into `R₀` and `⋃ t, (out0 t).bundle`.
    have hR₀_size : I.bundleSize aLast R₀ ≤ (1 / (n : ℝ)) * I.bundleSize aLast Finset.univ := by
      have hunion : R₀ ∪ Finset.univ.biUnion (fun t : Fin (n - 1) => (out0 t).bundle) =
        Finset.univ := by
        ext e; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        exact hcovE e
      have hdisj_U : Disjoint R₀ (Finset.univ.biUnion (fun t : Fin (n -
        1) => (out0 t).bundle)) := by
        refine Finset.disjoint_right.2 fun e he => ?_
        obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 he
        exact Finset.disjoint_left.1 (hdisjR t) ht
      have hsplit : I.bundleSize aLast R₀ +
          ∑ t : Fin (n - 1), I.bundleSize aLast (out0 t).bundle =
          I.bundleSize aLast Finset.univ := by
        rw [← I.bundleSize_biUnion_of_pairwiseDisjoint aLast Finset.univ _
              (fun a _ b _ hab => hdisjB hab),
            ← I.bundleSize_union_of_disjoint aLast hdisj_U, hunion]
      have hsum_ge : ((n - 1 : ℕ) : ℝ) * ((1 / (n : ℝ)) * I.bundleSize aLast Finset.univ) ≤
          ∑ t : Fin (n - 1), I.bundleSize aLast (out0 t).bundle := by
        calc ((n - 1 : ℕ) : ℝ) * ((1 / (n : ℝ)) * I.bundleSize aLast Finset.univ)
            = ∑ _t : Fin (n - 1), ((1 / (n : ℝ)) * I.bundleSize aLast Finset.univ) := by simp
          _ ≤ ∑ t : Fin (n - 1), I.bundleSize aLast (out0 t).bundle :=
              Finset.sum_le_sum fun t _ => (hgt_all t).le
      have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hn)
      have halg : ((n : ℝ) - 1) * ((1 / (n : ℝ)) * I.bundleSize aLast Finset.univ) +
          (1 / (n : ℝ)) * I.bundleSize aLast Finset.univ = I.bundleSize aLast Finset.univ := by
        field_simp; ring
      rw [hcast_n] at hsum_ge
      linarith
    -- On the other hand, `p2.1` and `p2.2.1` are disjoint subsets of `R₀`, and `e₀ ∈ p2.2.1` has
    -- strictly positive size, so `s(p2.1) < s(R₀) ≤ (1 / n) * s(univ)`, contradicting `hp2_gt`!
    have hp2_lt : I.bundleSize aLast p2.1 < (1 / (n : ℝ)) * I.bundleSize aLast Finset.univ := by
      have hp2_sub_R₀ : p2.1 ⊆ R₀ := hp2_sub.trans (Finset.union_subset hp1_R₀
        (by rw [hp1_rem]; exact Finset.sdiff_subset))
      have he₀_not : e₀ ∉ p2.1 := fun h => by
        rw [hp2_rem] at he₀
        exact (Finset.mem_sdiff.1 he₀).2 (Finset.mem_sdiff.2 ⟨h,
          (Finset.mem_sdiff.1 (hp1_rem ▸ he₀_p1)).2⟩)
      have hsub_ins : insert e₀ p2.1 ⊆ R₀ := Finset.insert_subset_iff.2 ⟨he₀_R₀, hp2_sub_R₀⟩
      have hle_ins : I.bundleSize aLast (insert e₀ p2.1) ≤ I.bundleSize aLast R₀ :=
        I.bundleSize_mono aLast hsub_ins
      rw [I.bundleSize_eq_sum, Finset.sum_insert he₀_not] at hle_ins
      have hpos := I.size_pos aLast e₀
      change I.size aLast e₀ + I.bundleSize aLast p2.1 ≤ I.bundleSize aLast R₀ at hle_ins
      linarith
    have hp2_gt_last := hp2_gt aLast haLast_mem ⟨e₀, Finset.mem_inter.2 ⟨he₀, he₀_Sm⟩⟩
    linarith
  intro e
  rcases (runRounds_inv I hn hido n le_rfl).2.2.2.2.2.2.1 e with heR | ⟨t, ht⟩
  · rw [hRn_empty] at heR; exact (Finset.notMem_empty e heR).elim
  · refine ⟨(packingOrdinalRounds I hn t).agent, ?_⟩
    change e ∈ (packingOrdinalRounds I hn (roundOfAgent I hn hido
      (packingOrdinalRounds I hn t).agent)).bundle
    have htEq : roundOfAgent I hn hido (packingOrdinalRounds I hn t).agent = t := by
      unfold roundOfAgent
      exact Equiv.symm_apply_apply _ t
    rw [htEq]
    exact ht

/-- Every heavy item in agent `i`'s Algorithm 3 bundle lies in her assigned column `roundOfAgent i`.
-/
theorem bundle_heavy_subset_choreCol {I : FairAllocationInstance n m} (hn : 0 < n) (hido : I.IsIDO)
    (i : Fin n) :
    (packingOrdinalAlloc I hn hido).bundle i ∩ heavySet I i ⊆
      choreCol hn (roundOfAgent I hn hido i) := by
  have h1 := (runRounds_inv I hn hido n le_rfl).2.2.2.2.2.2.2.2.2.1 (roundOfAgent I hn hido i)
  have hag : ((runRounds I hn n le_rfl).1 (roundOfAgent I hn hido i)).agent = i :=
    roundOfAgent_spec I hn hido i
  rw [hag] at h1
  exact h1

/-- If agent `i`'s Algorithm 3 bundle contains any small item for `i`, then the last item `eStar`
added to her bundle is small for `i` and satisfies `s_i(A_i \ {eStar}) ≤ (1 / n) * s_i(M)`. -/
theorem exists_small_witness_of_inter_nonempty {I : FairAllocationInstance n m} (hn : 0 < n)
    (hido : I.IsIDO) (i : Fin n)
    (hne : ((packingOrdinalAlloc I hn hido).bundle i ∩ smallSet I i).Nonempty) :
    ∃ eStar ∈ (packingOrdinalAlloc I hn hido).bundle i ∩ smallSet I i,
      (packingOrdinalRounds I hn (roundOfAgent I hn hido i)).lastItem = some eStar ∧
      I.bundleSize i ((packingOrdinalAlloc I hn hido).bundle i \ {eStar}) ≤
        (1 / (n : ℝ)) * I.bundleSize i Finset.univ := by
  have h1 := (runRounds_inv I hn hido n le_rfl).2.2.2.2.2.2.2.2.2.2.2.1
    (roundOfAgent I hn hido i)
  have hag : ((runRounds I hn n le_rfl).1 (roundOfAgent I hn hido i)).agent = i :=
    roundOfAgent_spec I hn hido i
  rw [hag] at h1
  exact h1 hne

end Algorithm3

end Papers.arxiv_2510_04425
