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

public import Papers.arxiv_2510_04425.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cardinal Approximation for the Bin Covering Model (`2/3`-CMMS)

This module formalizes Section 3 (`sec:cover:cardinal`) of Bo Li, Ankang Sun, Zunyu Wang, and Yu
Zhou, *Bin Packing and Covering: Pushing the Frontier on the Maximin Share Fairness*
(`arXiv:2510.04425`).

## Main definitions

* `snakeCol`, `snakePos`, `snakeColSet`: the snake `n`-arrangement (`main.tex:357`).
* `HasExactOneMMSPartition`: exact-1 bin covering MMS partition assumption (`main.tex:324-327`).
* `largeMediumSet`: the set `F ∪ H = {e | 1/3 < s_i(e)}` of large and medium items for agent `i`.

## Main results

* `exists_nonempty_envyFree_matching`: existence of a nonempty agent-envy-free matching via
  Mathlib's Hall's Marriage Theorem (Aigner-Horev & Segal-Halevi 2022, `main.tex:350`).
* `first_round_parts_exists`: Lemma 2 (`lem::cardinal-goods-l-1`), round-1 partition of items in
  the snake `n`-arrangement.
* `subsequent_round_parts_exists`: Lemma 3 (`lem::cardinal-goods-l-2`), subsequent-round partition
  maintaining the envy-free matching invariant.
* `exists_two_thirds_coveringCMMS`: Theorem 1 (`thm:cover:cardinal`), every bin covering instance
  admits a `(2 / 3)`-CMMS allocation.
-/

public section

namespace Papers.arxiv_2510_04425

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Nonempty Envy-Free Matching via Hall's Marriage Theorem -/

/-- **Envy-free matching existence** (Aigner-Horev & Segal-Halevi 2022, `main.tex:350`):
in a balanced bipartite graph `(U, V)` with `|U| = |V|` where some distinguished vertex `u₀ ∈ U` is
adjacent to all of `V`, there exists a nonempty matching `(A, μ)` (`A ⊆ U`, `A.Nonempty`) such
that no unmatched vertex `u ∈ U \ A` is adjacent to any matched vertex `μ a` (`a ∈ A`). -/
theorem exists_nonempty_envyFree_matching {α β : Type*} [DecidableEq α]
    {U : Finset α} {V : Finset β} (adj : α → Finset β)
    (hsub : ∀ u ∈ U, adj u ⊆ V) (hcard : U.card = V.card)
    (hu0 : ∃ u₀ ∈ U, V ⊆ adj u₀) :
    ∃ (A : Finset α) (μ : α → β),
      A ⊆ U ∧ A.Nonempty ∧ Set.InjOn μ A ∧
      (∀ a ∈ A, μ a ∈ adj a) ∧
      (∀ u ∈ U \ A, ∀ a ∈ A, μ a ∉ adj u) := by
  classical
  have hU_ne : U.Nonempty := by
    obtain ⟨u₀, hu₀, _⟩ := hu0
    exact ⟨u₀, hu₀⟩
  by_cases hHall : ∀ S ⊆ U, S.card ≤ (S.biUnion adj).card
  · have hHallSub : ∀ s : Finset U, s.card ≤ (s.biUnion fun u : U => adj u.1).card := by
      intro s
      let S : Finset α := s.map ⟨Subtype.val, Subtype.val_injective⟩
      have hSsub : S ⊆ U := by
        intro x hx
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.1 hx
        exact u.2
      have hbi : s.biUnion (fun u : U => adj u.1) = S.biUnion adj := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_map, Function.Embedding.coeFn_mk, S]
        constructor
        · rintro ⟨u, hus, hy⟩
          exact ⟨u.1, ⟨u, hus, rfl⟩, hy⟩
        · rintro ⟨x, ⟨u, hus, rfl⟩, hy⟩
          exact ⟨u, hus, hy⟩
      rw [hbi, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
      exact hHall S hSsub
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun u : U => adj u.1)).1 hHallSub
    obtain ⟨v₀⟩ := (show Nonempty β from by
      have hVne : V.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hU_ne)
      exact ⟨hVne.choose⟩)
    let μ : α → β := fun a => if ha : a ∈ U then f ⟨a, ha⟩ else v₀
    refine ⟨U, μ, Finset.Subset.rfl, hU_ne, ?_, ?_, ?_⟩
    · intro a ha b hb hEq
      dsimp only [μ] at hEq
      rw [dite_eq_left (Finset.mem_coe.1 ha), dite_eq_left (Finset.mem_coe.1 hb)] at hEq
      exact congrArg Subtype.val (hfinj hEq)
    · intro a ha
      simpa only [μ, dite_eq_left ha] using hfmem ⟨a, ha⟩
    · intro u hu
      simp at hu
  · push Not at hHall
    obtain ⟨S₀, hS₀sub, hS₀lt⟩ := hHall
    let defic : Finset α → ℤ := fun S => (S.card : ℤ) - ((S.biUnion adj).card : ℤ)
    have hpow_ne : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset U⟩
    obtain ⟨Sstar, hSstar_pow, hSstar_max⟩ := Finset.exists_max_image U.powerset defic hpow_ne
    have hSstar_sub : Sstar ⊆ U := Finset.mem_powerset.1 hSstar_pow
    have hdef_pos : 0 < defic Sstar := by
      have h0 : 0 < defic S₀ := by
        dsimp [defic]
        omega
      exact lt_of_lt_of_le h0 (hSstar_max S₀ (Finset.mem_powerset.2 hS₀sub))
    have hdef_U : defic U = 0 := by
      have hUbi : U.biUnion adj = V := by
        apply Finset.Subset.antisymm
        · exact Finset.biUnion_subset.2 fun u hu => hsub u hu
        · obtain ⟨u₀, hu₀, hVu₀⟩ := hu0
          exact hVu₀.trans (Finset.subset_biUnion_of_mem adj hu₀)
      dsimp [defic]
      rw [hUbi, hcard, sub_self]
    have hSstar_ne_U : Sstar ≠ U := by
      intro hEq
      rw [hEq, hdef_U] at hdef_pos
      exact lt_irrefl 0 hdef_pos
    let A : Finset α := U \ Sstar
    have hA_sub : A ⊆ U := Finset.sdiff_subset
    have hA_ne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hSstar_ne_U (Finset.Subset.antisymm hSstar_sub hemp)
    let NS : Finset β := Sstar.biUnion adj
    let adj' : A → Finset β := fun a => adj a.1 \ NS
    have hHallA : ∀ t : Finset A, t.card ≤ (t.biUnion adj').card := by
      intro t
      let T : Finset α := t.map ⟨Subtype.val, Subtype.val_injective⟩
      have hTsubA : T ⊆ A := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hx
        exact a.2
      have hdisjST : Disjoint Sstar T :=
        Finset.disjoint_left.2 fun x hxS hxT => (Finset.mem_sdiff.1 (hTsubA hxT)).2 hxS
      have hSTsub : Sstar ∪ T ⊆ U := Finset.union_subset hSstar_sub (hTsubA.trans hA_sub)
      have hbi_eq : (Sstar ∪ T).biUnion adj = NS ∪ t.biUnion adj' := by
        ext y
        simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map,
          Function.Embedding.coeFn_mk, NS, adj', T]
        constructor
        · rintro ⟨x, hxS | ⟨a, hat, rfl⟩, hy⟩
          · exact Or.inl ⟨x, hxS, hy⟩
          · by_cases hyNS : ∃ w ∈ Sstar, y ∈ adj w
            · exact Or.inl hyNS
            · exact Or.inr ⟨a, hat, hy, hyNS⟩
        · rintro (⟨x, hxS, hy⟩ | ⟨a, hat, hy, _⟩)
          · exact ⟨x, Or.inl hxS, hy⟩
          · exact ⟨a.1, Or.inr ⟨a, hat, rfl⟩, hy⟩
      have hdisjNS : Disjoint NS (t.biUnion adj') := by
        refine Finset.disjoint_left.2 fun y hyNS hyt => ?_
        obtain ⟨a, _, hy'⟩ := Finset.mem_biUnion.1 hyt
        exact (Finset.mem_sdiff.1 hy').2 hyNS
      have hmax := hSstar_max (Sstar ∪ T) (Finset.mem_powerset.2 hSTsub)
      dsimp only [defic] at hmax
      rw [Finset.card_union_of_disjoint hdisjST, hbi_eq,
        Finset.card_union_of_disjoint hdisjNS] at hmax
      have hTcard : T.card = t.card := Finset.card_map _
      rw [hTcard] at hmax
      change (((Sstar.card + t.card : ℕ) : ℤ) - ((NS.card + (t.biUnion adj').card : ℕ) : ℤ)) ≤
        (Sstar.card : ℤ) - (NS.card : ℤ) at hmax
      omega
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' adj').1 hHallA
    obtain ⟨v₀⟩ := (show Nonempty β from by
      obtain ⟨a, ha⟩ := hA_ne
      exact ⟨f ⟨a, ha⟩⟩)
    let μ : α → β := fun a => if ha : a ∈ A then f ⟨a, ha⟩ else v₀
    refine ⟨A, μ, hA_sub, hA_ne, ?_, ?_, ?_⟩
    · intro a ha b hb hEq
      dsimp only [μ] at hEq
      rw [dite_eq_left (Finset.mem_coe.1 ha), dite_eq_left (Finset.mem_coe.1 hb)] at hEq
      exact congrArg Subtype.val (hfinj hEq)
    · intro a ha
      have hmem := hfmem ⟨a, ha⟩
      simpa only [μ, dite_eq_left ha, adj'] using (Finset.mem_sdiff.1 hmem).1
    · intro u hu a ha hmem_u
      have huS : u ∈ Sstar := by
        obtain ⟨huU, huNotA⟩ := Finset.mem_sdiff.1 hu
        by_contra huNotS
        exact huNotA (Finset.mem_sdiff.2 ⟨huU, huNotS⟩)
      have hnotNS : μ a ∉ NS := by
        have hmem := hfmem ⟨a, ha⟩
        simpa only [μ, dite_eq_left ha, adj'] using (Finset.mem_sdiff.1 hmem).2
      exact hnotNS (Finset.mem_biUnion.2 ⟨u, huS, hmem_u⟩)

/-! ### Snake `n`-Arrangement -/

section SnakeArrangement

/-- Column index in `[0, n)` of 0-indexed position `t` in the snake `n`-arrangement
(`main.tex:357`): even rows go left-to-right `0, …, n - 1`, odd rows go right-to-left
`n - 1, …, 0`. -/
def snakeCol {n : ℕ} (hn : 0 < n) (t : ℕ) : Fin n :=
  if (t / n) % 2 = 0 then
    ⟨t % n, Nat.mod_lt t hn⟩
  else
    ⟨n - 1 - t % n, by have := Nat.mod_lt t hn; omega⟩

/-- The `k`-th 0-indexed position (for `k = 0, 1, …`) placed in column `j` of the snake
`n`-arrangement. -/
def snakePos (n : ℕ) (j : Fin n) (k : ℕ) : ℕ :=
  if k % 2 = 0 then n * k + j.val else n * k + (n - 1 - j.val)

theorem snakePos_strictMono {n : ℕ} (j : Fin n) : StrictMono (snakePos n j) := by
  intro a b hab
  unfold snakePos
  have hj := j.isLt
  have hmul : n * a + n ≤ n * b := by
    have h1 : a + 1 ≤ b := hab
    nlinarith
  split_ifs <;> omega

theorem snakePos_ge_mul {n : ℕ} (j : Fin n) (k : ℕ) : n * k ≤ snakePos n j k := by
  unfold snakePos
  split_ifs <;> omega

theorem snakeCol_snakePos {n : ℕ} (hn : 0 < n) (j : Fin n) (k : ℕ) :
    snakeCol hn (snakePos n j k) = j := by
  have hj := j.isLt
  by_cases hk : k % 2 = 0
  · have hpos : snakePos n j k = n * k + j.val := ite_eq_left hk
    have hdiv : (n * k + j.val) / n = k := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
    have hmod : (n * k + j.val) % n = j.val := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hpos, snakeCol, hdiv, ite_eq_left hk]
    exact Fin.ext hmod
  · have hpos : snakePos n j k = n * k + (n - 1 - j.val) := ite_eq_right hk
    have hj' : n - 1 - j.val < n := by omega
    have hdiv : (n * k + (n - 1 - j.val)) / n = k := by
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hj', add_zero]
    have hmod : (n * k + (n - 1 - j.val)) % n = n - 1 - j.val := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hj']
    rw [hpos, snakeCol, hdiv, ite_eq_right hk]
    exact Fin.ext (by dsimp; rw [hmod]; omega)

theorem snakePos_div_eq_self {n : ℕ} (hn : 0 < n) {t : ℕ} {j : Fin n} (h : snakeCol hn t = j) :
    snakePos n j (t / n) = t := by
  unfold snakeCol at h
  unfold snakePos
  have hmod_lt := Nat.mod_lt t hn
  have hdm := Nat.div_add_mod t n
  split_ifs at h with hr
  · rw [ite_eq_left hr]
    have hv : t % n = j.val := congrArg Fin.val h
    omega
  · rw [ite_eq_right hr]
    have hv : n - 1 - t % n = j.val := congrArg Fin.val h
    omega

/-- Key mirror-sum symmetry of the snake `n`-arrangement: whenever `a + b` is odd, the sum of
positions `snakePos n j a + snakePos n j b` equals `n * (a + b + 1) - 1`, independent of `j`. -/
theorem snakePos_add_of_odd {n : ℕ} (j : Fin n) {a b : ℕ} (hodd : (a + b) % 2 = 1) :
    snakePos n j a + snakePos n j b = n * (a + b + 1) - 1 := by
  unfold snakePos
  have hj := j.isLt
  have hj_sum : j.val + (n - 1 - j.val) + 1 = n := by omega
  split_ifs with ha hb
  · omega
  · have hadd : n * a + j.val + (n * b + (n - 1 - j.val)) + 1 = n * (a + b + 1) := by
      linarith [mul_add n a b, mul_add n (a + b) 1]
    omega
  · have hadd : n * a + (n - 1 - j.val) + (n * b + j.val) + 1 = n * (a + b + 1) := by
      linarith [mul_add n a b, mul_add n (a + b) 1]
    omega
  · omega

/-- The set of items in `Fin m` assigned to column `j` of the snake `n`-arrangement. -/
def snakeColSet {n m : ℕ} (hn : 0 < n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.filter fun e : Fin m => snakeCol hn e.val = j

theorem pairwise_disjoint_snakeColSet {n m : ℕ} (hn : 0 < n) :
    Pairwise fun j₁ j₂ : Fin n => Disjoint (snakeColSet (m := m) hn j₁) (snakeColSet hn j₂) := by
  intro j₁ j₂ hne
  refine Finset.disjoint_left.2 fun e h1 h2 => hne ?_
  have e1 := (Finset.mem_filter.1 h1).2
  have e2 := (Finset.mem_filter.1 h2).2
  exact e1.symm.trans e2

theorem biUnion_snakeColSet {n m : ℕ} (hn : 0 < n) :
    Finset.univ.biUnion (snakeColSet (m := m) hn) = Finset.univ := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, snakeColSet,
    Finset.mem_filter]
  exact ⟨snakeCol hn e.val, rfl⟩

end SnakeArrangement

/-! ### Exact-1 MMS Partitions, Large/Medium Sets, and Greedy Small-Item Filling -/

/-- Exact-1 MMS partition assumption (`main.tex:324-327`): every agent `i` has `κ_i > 0` and admits
a partition of all items `M` into `n * κ_i` bins each of exact total size `1`. -/
def HasExactOneMMSPartition {n m : ℕ} (I : FairAllocationInstance n m) (hn : 0 < n) : Prop :=
  ∀ i : Fin n, 0 < I.coverMMS hn i ∧
    ∃ B : Fin (n * I.coverMMS hn i) → Finset (Fin m),
      Finset.univ.biUnion B = Finset.univ ∧
      Pairwise (fun a b => Disjoint (B a) (B b)) ∧
      ∀ r, I.bundleSize i (B r) = 1

/-- The set `F ∪ H = {e ∈ M | 1/3 < s_i(e)}` of large and medium items for agent `i`. -/
noncomputable def largeMediumSet {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun e => (1 / 3 : ℝ) < I.size i e

theorem mem_largeMediumSet {n m : ℕ} (I : FairAllocationInstance n m) (i : Fin n) (e : Fin m) :
    e ∈ largeMediumSet I i ↔ (1 / 3 : ℝ) < I.size i e := by
  classical
  simp [largeMediumSet]

theorem size_le_one_third_of_notMem_largeMediumSet {n m : ℕ} (I : FairAllocationInstance n m)
    (i : Fin n) {e : Fin m} (he : e ∉ largeMediumSet I i) :
    I.size i e ≤ 1 / 3 := by
  rw [mem_largeMediumSet] at he
  linarith

/-- On an IDO instance, `largeMediumSet I i` is a prefix `{e | e.val < q}` of `Fin m`. -/
theorem largeMediumSet_eq_prefix_of_ido {n m : ℕ} {I : FairAllocationInstance n m}
    (hido : I.IsIDO) (i : Fin n) :
    largeMediumSet I i = Finset.univ.filter fun e : Fin m => e.val < (largeMediumSet I i).card := by
  classical
  let q := (largeMediumSet I i).card
  have hdown : ∀ a b : Fin m, a ≤ b → b ∈ largeMediumSet I i → a ∈ largeMediumSet I i := by
    intro a b hab hb
    rw [mem_largeMediumSet] at hb ⊢
    exact lt_of_lt_of_le hb (hido i hab)
  have hsub : largeMediumSet I i ⊆ Finset.univ.filter fun e : Fin m => e.val < q := by
    intro e he
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    have hle : q ≤ e.val := Nat.le_of_not_lt hge
    have hpre : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val) ⊆ largeMediumSet I i := by
      intro t ht
      exact hdown t e (Finset.mem_filter.1 ht).2 he
    have hcard := Finset.card_le_card hpre
    have hcard_pre : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val).card = e.val + 1 := by
      have hbij : (Finset.univ.filter fun t : Fin m => t.val ≤ e.val).card =
          (Finset.range (e.val + 1)).card := by
        refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 ht).2)
        · intro a _ b _ h; exact Fin.ext h
        · intro x hx
          have hxe : x ≤ e.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
          exact ⟨⟨x, lt_of_le_of_lt hxe e.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxe⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard_pre] at hcard
    omega
  have hcard_eq : (Finset.univ.filter fun e : Fin m => e.val < q).card = q := by
    have hqm : q ≤ m := by
      calc q = (largeMediumSet I i).card := rfl
        _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = m := Finset.card_fin m
    have hbij : (Finset.univ.filter fun e : Fin m => e.val < q).card = (Finset.range q).card := by
      refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2
      · intro a _ b _ h; exact Fin.ext h
      · intro x hx
        have hxq : x < q := Finset.mem_range.1 hx
        exact ⟨⟨x, lt_of_lt_of_le hxq hqm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxq⟩, rfl⟩
    rw [hbij, Finset.card_range]
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq])

theorem largeMediumSet_subset_of_card_le {n m : ℕ} {I : FairAllocationInstance n m}
    (hido : I.IsIDO) {i j : Fin n} (hle : (largeMediumSet I i).card ≤ (largeMediumSet I j).card) :
    largeMediumSet I i ⊆ largeMediumSet I j := by
  rw [largeMediumSet_eq_prefix_of_ido hido i, largeMediumSet_eq_prefix_of_ido hido j]
  intro e he
  have hlt := (Finset.mem_filter.1 he).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_lt_of_le hlt hle⟩

/-- **Greedy small-item filling lemma**: given `k` pairwise disjoint initial bins `B` each of total
size `≤ 1` and a disjoint pool `S` of small items (each of size `≤ 1/3`) such that the total size
of `(⋃ B) ∪ S` is at least `k`, we can greedily add items from `S` to the bins `B` so that every
bin reaches total size in `[2/3, 1]`. -/
theorem greedy_fill_small {m k : ℕ} {s : Fin m → ℝ}
    (B : Fin k → Finset (Fin m)) (hdisjB : Pairwise fun a b => Disjoint (B a) (B b))
    (hB_le : ∀ j, ∑ e ∈ B j, s e ≤ 1)
    (S : Finset (Fin m)) (hdisjS : ∀ j, Disjoint (B j) S)
    (hS_small : ∀ e ∈ S, s e ≤ 1 / 3)
    (htotal : (k : ℝ) ≤ (∑ j : Fin k, ∑ e ∈ B j, s e) + ∑ e ∈ S, s e) :
    ∃ B' : Fin k → Finset (Fin m),
      (∀ j, B j ⊆ B' j) ∧
      (∀ j, B' j ⊆ B j ∪ S) ∧
      Pairwise (fun a b => Disjoint (B' a) (B' b)) ∧
      (∀ j, (2 / 3 : ℝ) ≤ ∑ e ∈ B' j, s e) ∧
      (∀ j, ∑ e ∈ B' j, s e ≤ 1) := by
  classical
  have hrec : ∀ N (S : Finset (Fin m)), S.card = N →
      ∀ (B : Fin k → Finset (Fin m)),
        Pairwise (fun a b => Disjoint (B a) (B b)) →
        (∀ j, ∑ e ∈ B j, s e ≤ 1) →
        (∀ j, Disjoint (B j) S) →
        (∀ e ∈ S, s e ≤ 1 / 3) →
        (k : ℝ) ≤ (∑ j : Fin k, ∑ e ∈ B j, s e) + ∑ e ∈ S, s e →
        ∃ B' : Fin k → Finset (Fin m),
          (∀ j, B j ⊆ B' j) ∧
          (∀ j, B' j ⊆ B j ∪ S) ∧
          Pairwise (fun a b => Disjoint (B' a) (B' b)) ∧
          (∀ j, (2 / 3 : ℝ) ≤ ∑ e ∈ B' j, s e) ∧
          (∀ j, ∑ e ∈ B' j, s e ≤ 1) := by
    intro N
    induction N with
    | zero =>
      intro S hScard B hdisjB hB_le _ _ htotal
      have hSempty : S = ∅ := Finset.card_eq_zero.1 hScard
      rw [hSempty, Finset.sum_empty, add_zero] at htotal
      refine ⟨B, fun _ => Finset.Subset.rfl, fun _ => Finset.subset_union_left, hdisjB, ?_, hB_le⟩
      intro j
      by_contra hlt
      push Not at hlt
      have hsum_lt : ∑ r : Fin k, ∑ e ∈ B r, s e < (k : ℝ) := by
        calc ∑ r : Fin k, ∑ e ∈ B r, s e
            < ∑ _r : Fin k, (1 : ℝ) :=
              Finset.sum_lt_sum (fun r _ => hB_le r) ⟨j, Finset.mem_univ j, by linarith⟩
          _ = (k : ℝ) := by simp
      linarith
    | succ N ih =>
      intro S hScard B hdisjB hB_le hdisjS hS_small htotal
      by_cases hall : ∀ j : Fin k, (2 / 3 : ℝ) ≤ ∑ e ∈ B j, s e
      · exact ⟨B, fun _ => Finset.Subset.rfl, fun _ => Finset.subset_union_left,
          hdisjB, hall, hB_le⟩
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨e₀, he₀⟩ := hSne
        let S' : Finset (Fin m) := S.erase e₀
        let B₁ : Fin k → Finset (Fin m) := fun j => if j = j₀ then insert e₀ (B j) else B j
        have he₀_notB : ∀ j, e₀ ∉ B j := fun j hj => Finset.disjoint_left.1 (hdisjS j) hj he₀
        have hdisjB₁ : Pairwise fun a b => Disjoint (B₁ a) (B₁ b) := by
          intro a b hab
          simp only [B₁]
          split_ifs with ha hb
          · exact absurd (ha.trans hb.symm) hab
          · exact Finset.disjoint_insert_left.2 ⟨he₀_notB b, hdisjB hab⟩
          · exact Finset.disjoint_insert_right.2 ⟨he₀_notB a, hdisjB hab⟩
          · exact hdisjB hab
        have hB₁_le : ∀ j, ∑ e ∈ B₁ j, s e ≤ 1 := by
          intro j
          simp only [B₁]
          split_ifs with hj
          · rw [Finset.sum_insert (he₀_notB j)]
            have hsm := hS_small e₀ he₀
            subst hj
            linarith
          · exact hB_le j
        have hdisjS' : ∀ j, Disjoint (B₁ j) S' := by
          intro j
          simp only [B₁, S']
          split_ifs
          · exact Finset.disjoint_insert_left.2
              ⟨Finset.notMem_erase e₀ S, (hdisjS j).mono_right (Finset.erase_subset e₀ S)⟩
          · exact (hdisjS j).mono_right (Finset.erase_subset e₀ S)
        have htotal₁ : (k : ℝ) ≤ (∑ j : Fin k, ∑ e ∈ B₁ j, s e) + ∑ e ∈ S', s e := by
          have hBsum : ∑ j : Fin k, ∑ e ∈ B₁ j, s e =
              (∑ j : Fin k, ∑ e ∈ B j, s e) + s e₀ := by
            have hdiff : ∀ j : Fin k, ∑ e ∈ B₁ j, s e =
                (∑ e ∈ B j, s e) + if j₀ = j then s e₀ else 0 := by
              intro j
              simp only [B₁]
              by_cases hj : j = j₀
              · rw [ite_eq_left hj, ite_eq_left hj.symm, Finset.sum_insert (he₀_notB j), add_comm]
              · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), add_zero]
            simp_rw [hdiff]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j₀)]
          have hSsum : ∑ e ∈ S', s e + s e₀ = ∑ e ∈ S, s e := by
            rw [add_comm]
            exact Finset.add_sum_erase S s he₀
          linarith
        have hS'card : S'.card = N := by
          rw [Finset.card_erase_of_mem he₀, hScard]
          omega
        obtain ⟨B', hsub₁, hsub₂, hdisj', hge', hle'⟩ :=
          ih S' hS'card B₁ hdisjB₁ hB₁_le hdisjS'
            (fun e he => hS_small e (Finset.mem_of_mem_erase he)) htotal₁
        refine ⟨B', ?_, ?_, hdisj', hge', hle'⟩
        · intro j
          have hBj : B j ⊆ B₁ j := by
            simp only [B₁]
            split_ifs
            · exact Finset.subset_insert _ _
            · exact Finset.Subset.rfl
          exact hBj.trans (hsub₁ j)
        · intro j
          have hB₁S' : B₁ j ∪ S' ⊆ B j ∪ S := by
            intro x hx
            rcases Finset.mem_union.1 hx with hx1 | hx2
            · simp only [B₁] at hx1
              split_ifs at hx1
              · rcases Finset.mem_insert.1 hx1 with rfl | hxb
                · exact Finset.mem_union_right _ he₀
                · exact Finset.mem_union_left _ hxb
              · exact Finset.mem_union_left _ hx1
            · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hx2)
          exact (hsub₂ j).trans hB₁S'
  exact hrec S.card S rfl B hdisjB hB_le hdisjS hS_small htotal

/-! ### Unified Column Packing Lemma & Lemmas 2–3 -/

/-- **Unified column packing core of Lemma 2**: on an exact-1 IDO instance, for any agent `i` and
any column `j` of the snake `n`-arrangement, all large and medium items of agent `i` in column `j`
can be packed into `κ_i` bins of capacity `1`. -/
theorem canPack_largeMedium_snakeCol {n m : ℕ} {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) (hex : HasExactOneMMSPartition I hn)
    (i : Fin n) (j : Fin n) :
    CanPack 1 (I.size i) (largeMediumSet I i ∩ snakeColSet hn j) (I.coverMMS hn i) := by
  classical
  let κ := I.coverMMS hn i
  obtain ⟨_, B, hBunion, hBdisj, hBval⟩ := hex i
  let q := (largeMediumSet I i).card
  have hqm : q ≤ m := by
    calc q = (largeMediumSet I i).card := rfl
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
  have hprefix := largeMediumSet_eq_prefix_of_ido hido i
  let w : Fin q → ℝ := fun x => I.size i ⟨x.val, lt_of_lt_of_le x.isLt hqm⟩
  have hw_anti : Antitone w := fun a b hab => hido i hab
  have hw_gt : ∀ x : Fin q, (1 / 3 : ℝ) < w x := by
    intro x
    have hmem : (⟨x.val, lt_of_lt_of_le x.isLt hqm⟩ : Fin m) ∈ largeMediumSet I i := by
      rw [hprefix]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x.isLt⟩
    exact (mem_largeMediumSet I i _).1 hmem
  -- Restrict the exact-1 partition `B` to the prefix `Fin q` (large and medium items).
  let Bq : Fin (n * κ) → Finset (Fin q) := fun r =>
    Finset.univ.filter fun x : Fin q => (⟨x.val, lt_of_lt_of_le x.isLt hqm⟩ : Fin m) ∈ B r
  have hpack_q : ∃ Bq' : Fin (n * κ) → Finset (Fin q),
      (∀ x : Fin q, ∃ r, x ∈ Bq' r) ∧ Pairwise (fun a b => Disjoint (Bq' a) (Bq' b)) ∧
      ∀ r, ∑ x ∈ Bq' r, w x ≤ 1 := by
    refine ⟨Bq, ?_, ?_, ?_⟩
    · intro x
      have hmem : (⟨x.val, lt_of_lt_of_le x.isLt hqm⟩ : Fin m) ∈ Finset.univ.biUnion B := by
        rw [hBunion]; exact Finset.mem_univ _
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hmem
      exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, hr⟩⟩
    · intro a b hab
      refine Finset.disjoint_left.2 fun x hxa hxb =>
        Finset.disjoint_left.1 (hBdisj hab) (Finset.mem_filter.1 hxa).2 (Finset.mem_filter.1 hxb).2
    · intro r
      let emb : Fin q ↪ Fin m := ⟨fun x => ⟨x.val, lt_of_lt_of_le x.isLt hqm⟩,
        fun a b h => Fin.ext (congrArg (Fin.val (n := m)) h)⟩
      have hsub : (Bq r).map emb ⊆ B r := by
        intro e he
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 he
        exact (Finset.mem_filter.1 hx).2
      calc ∑ x ∈ Bq r, w x
          = ∑ e ∈ (Bq r).map emb, I.size i e := (Finset.sum_map (Bq r) emb (I.size i)).symm
        _ ≤ ∑ e ∈ B r, I.size i e :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => I.size_nonneg i e
        _ = 1 := hBval r
  obtain ⟨f, p, hfp, hfp_le, σ, hpair⟩ :=
    exists_prefix_singleton_suffix_paired hw_anti hw_gt hpack_q
  -- Mirror-pairing directly on the snake column indices `0, 1, …, 2 * κ - 1`:
  -- every `e ∈ largeMediumSet I i ∩ snakeColSet hn j` has `e.val = snakePos n j (e.val / n)`.
  -- Partition `0, …, 2 * κ - 1` into `κ` mirror bins `M r`:
  --   * if `snakePos n j r < f`, singleton `{snakePos n j r}` (an item of `F_j`);
  --   * otherwise, `{snakePos n j r, snakePos n j (2 * κ - 1 - r)}` intersected with `[f, q)`.
  have hfj_le_k : ∀ k : ℕ, snakePos n j k < f → k < κ := by
    intro k hk
    have h1 : n * k ≤ snakePos n j k := snakePos_ge_mul j k
    have h2 : f ≤ n * κ := by omega
    have h3 : n * k < n * κ := lt_of_le_of_lt h1 (lt_of_lt_of_le hk h2)
    exact Nat.lt_of_mul_lt_mul_left h3
  have hmir_bound : ∀ k : ℕ, snakePos n j k < q → k < 2 * κ := by
    intro k hk
    have h1 : n * k ≤ snakePos n j k := snakePos_ge_mul j k
    have h2 : q ≤ n * (2 * κ) := by nlinarith
    have h3 : n * k < n * (2 * κ) := lt_of_le_of_lt h1 (lt_of_lt_of_le hk h2)
    exact Nat.lt_of_mul_lt_mul_left h3
  -- Crucial mirror separation: if `snakePos n j a < f` and `a + b + 1 = 2 * κ`, then `q ≤ pos b`.
  have hsep : ∀ a b : ℕ, snakePos n j a < f → a + b + 1 = 2 * κ → q ≤ snakePos n j b := by
    intro a b ha hab
    have hodd : (a + b) % 2 = 1 := by omega
    have hsum := snakePos_add_of_odd j hodd
    have hsum' : snakePos n j a + snakePos n j b = n * (2 * κ) - 1 := by
      rw [hsum, hab]
    have h2fp : 2 * f + 2 * p ≤ n * (2 * κ) := by nlinarith
    have hq_le : q + f ≤ n * (2 * κ) := by omega
    have hpos : 1 ≤ n * (2 * κ) := by
      have hκ : 0 < κ := (hex i).1
      nlinarith
    omega
  let S : Finset (Fin m) := largeMediumSet I i ∩ snakeColSet hn j
  let binOf : Fin κ → Finset (Fin m) := fun r =>
    S.filter fun e => e.val / n = r.val ∨ e.val / n = 2 * κ - 1 - r.val
  refine ⟨binOf, ?_, fun r => Finset.filter_subset _ S, ?_, ?_⟩
  · intro e he
    have heLM : e.val < q := by
      have := (Finset.mem_inter.1 he).1
      rw [hprefix] at this
      exact (Finset.mem_filter.1 this).2
    have heCol : snakeCol hn e.val = j := (Finset.mem_filter.1 (Finset.mem_inter.1 he).2).2
    have hpos_eq : snakePos n j (e.val / n) = e.val := snakePos_div_eq_self hn heCol
    have hk_lt : e.val / n < 2 * κ := hmir_bound (e.val / n) (by rw [hpos_eq]; exact heLM)
    by_cases hlt : e.val / n < κ
    · exact ⟨⟨e.val / n, hlt⟩, Finset.mem_filter.2 ⟨he, Or.inl rfl⟩⟩
    · refine ⟨⟨2 * κ - 1 - e.val / n, by omega⟩, Finset.mem_filter.2 ⟨he, Or.inr ?_⟩⟩
      dsimp; omega
  · intro a b hab
    refine Finset.disjoint_left.2 fun e ha hb => ?_
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    rcases ha' with ha1 | ha2 <;> rcases hb' with hb1 | hb2
    · exact hab (Fin.ext (ha1.symm.trans hb1))
    · omega
    · omega
    · exact hab (Fin.ext (by omega))
  · intro r
    -- Every `e ∈ binOf r` lies at `snakePos n j r.val` or `snakePos n j (2 * κ - 1 - r.val)`.
    have hmem_pos : ∀ e ∈ binOf r,
        e.val = snakePos n j r.val ∨ e.val = snakePos n j (2 * κ - 1 - r.val) := by
      intro e he
      have hS := (Finset.mem_filter.1 he).1
      have hdiv := (Finset.mem_filter.1 he).2
      have hcol : snakeCol hn e.val = j := (Finset.mem_filter.1 (Finset.mem_inter.1 hS).2).2
      have hpos := snakePos_div_eq_self hn hcol
      rcases hdiv with h1 | h2
      · left; rw [← h1, hpos]
      · right; rw [← h2, hpos]
    have hcard_le : (binOf r).card ≤ 2 := by
      have hsub : (binOf r).image Fin.val ⊆
          {snakePos n j r.val, snakePos n j (2 * κ - 1 - r.val)} := by
        intro v hv
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hv
        rcases hmem_pos e he with h1 | h2
        · exact Finset.mem_insert.2 (Or.inl h1)
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 h2)
      calc (binOf r).card
          = ((binOf r).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ({snakePos n j r.val, snakePos n j (2 * κ - 1 - r.val)} : Finset ℕ).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    by_cases hcard2 : (binOf r).card = 2
    · obtain ⟨e₁, e₂, hne, hEq⟩ := Finset.card_eq_two.1 hcard2
      rw [hEq, Finset.sum_pair hne]
      have he₁ : e₁ ∈ binOf r := by rw [hEq]; simp
      have he₂ : e₂ ∈ binOf r := by rw [hEq]; simp
      have h12 : (e₁.val = snakePos n j r.val ∧ e₂.val = snakePos n j (2 * κ - 1 - r.val)) ∨
          (e₂.val = snakePos n j r.val ∧ e₁.val = snakePos n j (2 * κ - 1 - r.val)) := by
        rcases hmem_pos e₁ he₁ with h1a | h1b <;> rcases hmem_pos e₂ he₂ with h2a | h2b
        · exact absurd (Fin.ext (h1a.trans h2a.symm)) hne
        · exact Or.inl ⟨h1a, h2b⟩
        · exact Or.inr ⟨h2a, h1b⟩
        · exact absurd (Fin.ext (h1b.trans h2b.symm)) hne
      have hpair_le : ∀ a b : Fin m, a ∈ binOf r → b ∈ binOf r →
          a.val = snakePos n j r.val → b.val = snakePos n j (2 * κ - 1 - r.val) →
          I.size i a + I.size i b ≤ 1 := by
        intro a b ha hb hva hvb
        have haq : a.val < q := by
          have := (Finset.mem_inter.1 (Finset.mem_filter.1 ha).1).1
          rw [hprefix] at this
          exact (Finset.mem_filter.1 this).2
        have hbq : b.val < q := by
          have := (Finset.mem_inter.1 (Finset.mem_filter.1 hb).1).1
          rw [hprefix] at this
          exact (Finset.mem_filter.1 this).2
        have hfa : f ≤ a.val := by
          by_contra hlt
          have hq_le := hsep r.val (2 * κ - 1 - r.val) (hva ▸ Nat.lt_of_not_ge hlt) (by omega)
          omega
        have hfb : f ≤ b.val := by
          have hlt_ab : snakePos n j r.val < snakePos n j (2 * κ - 1 - r.val) :=
            snakePos_strictMono j (by omega)
          omega
        have hsum_ab : a.val + b.val = n * (2 * κ) - 1 := by
          rw [hva, hvb]
          have hodd : (r.val + (2 * κ - 1 - r.val)) % 2 = 1 := by omega
          have hs := snakePos_add_of_odd j hodd
          rw [show r.val + (2 * κ - 1 - r.val) + 1 = 2 * κ by omega] at hs
          exact hs
        let ra : Fin (2 * p) := ⟨a.val - f, by omega⟩
        let rb : Fin (2 * p) := ⟨b.val - f, by omega⟩
        have hsum_r : 2 * p ≤ ra.val + rb.val + 1 := by
          have h2fp : 2 * f + 2 * p ≤ n * (2 * κ) := by nlinarith
          have hpos : 1 ≤ n * (2 * κ) := by
            have hκ : 0 < κ := (hex i).1
            nlinarith
          dsimp [ra, rb]
          omega
        let wh : Fin (2 * p) → ℝ := fun x => w ⟨f + x.val, by omega⟩
        have hwh_anti : Antitone wh := fun x y hxy =>
          hw_anti (by change f + x.val ≤ f + y.val; omega)
        have hobs := paired_antitone_sum_le_one hwh_anti hpair hsum_r
        have hwa : wh ra = I.size i a := by
          dsimp [wh, w, ra]
          congr 1; apply Fin.ext; dsimp; omega
        have hwb : wh rb = I.size i b := by
          dsimp [wh, w, rb]
          congr 1; apply Fin.ext; dsimp; omega
        linarith
      rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpair_le e₁ e₂ he₁ he₂ h1 h2
      · rw [add_comm]; exact hpair_le e₂ e₁ he₂ he₁ h1 h2
    · by_cases hcard0 : (binOf r).card = 0
      · rw [Finset.card_eq_zero.1 hcard0, Finset.sum_empty]
        norm_num
      · obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.1 (by omega : (binOf r).card = 1)
        rw [he₀, Finset.sum_singleton]
        exact I.size_le_one i e₀

/-- **Lemma 3** (`lem::cardinal-goods-l-2`, `main.tex:503-506`): given a subset of remaining columns
`Crem ⊆ Finset.univ` and already-allocated pairwise disjoint bundles
`B : {c // c ∉ Crem} → Finset (Fin m)` satisfying the Algorithm 1 invariants for the selected agent
`a_i` (each allocated `B c` contains `a_i`'s large/medium items in column `c`, all other items of
`B c` are small for `a_i`, and `a_i` cannot cover `κ_i` bins of size `≥ 2/3` from `B c`), agent
`a_i` can construct `|Crem|` pairwise disjoint parts `P : Crem → Finset (Fin m)` from the remaining
items `R = univ \ ⋃ B`, such that each `P c` contains `LM_i ∩ col c`, all remaining items of `P c`
are small for `a_i`, and `CanCover (2/3) (I.size i) (P c) (I.coverMMS hn i)`. -/
theorem subsequent_round_parts_exists {n m : ℕ} {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) (hex : HasExactOneMMSPartition I hn)
    (i : Fin n) (Crem : Finset (Fin n))
    (B : {c : Fin n // c ∉ Crem} → Finset (Fin m))
    (hBdisj : Pairwise fun c₁ c₂ => Disjoint (B c₁) (B c₂))
    (hBcontains : ∀ c, largeMediumSet I i ∩ snakeColSet hn c.1 ⊆ B c)
    (hBsmall : ∀ c, ∀ e ∈ B c, e ∉ largeMediumSet I i ∩ snakeColSet hn c.1 →
      e ∉ largeMediumSet I i)
    (hBunsat : ∀ c, ¬ CanCover (2 / 3) (I.size i) (B c) (I.coverMMS hn i)) :
    ∃ P : {c : Fin n // c ∈ Crem} → Finset (Fin m),
      (∀ c, P c ⊆ Finset.univ \ Finset.univ.biUnion B) ∧
      Pairwise (fun c₁ c₂ => Disjoint (P c₁) (P c₂)) ∧
      (∀ c, largeMediumSet I i ∩ snakeColSet hn c.1 ⊆ P c) ∧
      (∀ c, ∀ e ∈ P c, e ∉ largeMediumSet I i ∩ snakeColSet hn c.1 → e ∉ largeMediumSet I i) ∧
      (∀ c, CanCover (2 / 3) (I.size i) (P c) (I.coverMMS hn i)) := by
  classical
  let κ := I.coverMMS hn i
  have hκ_pos : 0 < κ := (hex i).1
  let alloc : Finset (Fin m) := Finset.univ.biUnion B
  let R : Finset (Fin m) := Finset.univ \ alloc
  -- Step 1: Every previously allocated bundle `B c` satisfies `s_i(B c) < κ`.
  have hB_lt : ∀ c : {c : Fin n // c ∉ Crem}, I.bundleSize i (B c) < (κ : ℝ) := by
    intro c
    by_contra hge
    push Not at hge
    have hpk := canPack_largeMedium_snakeCol hn hido hex i c.1
    rcases hpk with ⟨U, hUcov, hUsub, hUdisj, hUval⟩
    let S_c : Finset (Fin m) := B c \ (largeMediumSet I i ∩ snakeColSet hn c.1)
    have hdisjSc : ∀ j : Fin κ, Disjoint (U j) S_c := fun j =>
      Finset.disjoint_left.2 fun e heU heS => (Finset.mem_sdiff.1 heS).2 (hUsub j heU)
    have hUunion : Finset.univ.biUnion U = largeMediumSet I i ∩ snakeColSet hn c.1 := by
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨j, hj⟩ => hUsub j hj, hUcov e⟩
    have hsum_eq : (∑ j : Fin κ, ∑ e ∈ U j, I.size i e) + ∑ e ∈ S_c, I.size i e =
        I.bundleSize i (B c) := by
      rw [← Finset.sum_biUnion (fun a _ b _ hab => hUdisj hab), hUunion]
      have hdisj : Disjoint (largeMediumSet I i ∩ snakeColSet hn c.1) S_c :=
        Finset.disjoint_sdiff
      rw [← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (hBcontains c)]
      rfl
    have hSc_small : ∀ e ∈ S_c, I.size i e ≤ 1 / 3 := fun e he =>
      size_le_one_third_of_notMem_largeMediumSet I i
        (hBsmall c e (Finset.mem_sdiff.1 he).1 (Finset.mem_sdiff.1 he).2)
    obtain ⟨U', _, hU'sub, hU'disj, hU'ge, _⟩ :=
      greedy_fill_small U hUdisj hUval S_c hdisjSc hSc_small (by linarith)
    apply hBunsat c
    refine ⟨U', fun j => (hU'sub j).trans (Finset.union_subset ((hUsub j).trans (hBcontains c))
      Finset.sdiff_subset), hU'disj, hU'ge⟩
  -- Step 2: Total size of `M` equals `n * κ`, so `s_i(R) ≥ |Crem| * κ`.
  have hM_size : I.bundleSize i Finset.univ = (n : ℝ) * (κ : ℝ) := by
    obtain ⟨_, Mbins, hMunion, hMdisj, hMval⟩ := hex i
    rw [← hMunion, I.bundleSize_biUnion_of_pairwiseDisjoint i Finset.univ Mbins
      (fun a _ b _ hab => hMdisj hab)]
    simp only [hMval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
    rfl
  have hR_ge : (Crem.card : ℝ) * (κ : ℝ) ≤ I.bundleSize i R := by
    have halloc_sum : I.bundleSize i alloc = ∑ c : {c : Fin n // c ∉ Crem}, I.bundleSize i (B c) :=
      I.bundleSize_biUnion_of_pairwiseDisjoint i Finset.univ B (fun a _ b _ hab => hBdisj hab)
    have hcard_compl : Fintype.card {c : Fin n // c ∉ Crem} = n - Crem.card := by
      have hEq : (Finset.univ.filter fun c : Fin n => c ∉ Crem) = Finset.univ \ Crem := by
        ext c; simp
      rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_fin]
    have halloc_le : I.bundleSize i alloc ≤ ((n - Crem.card : ℕ) : ℝ) * (κ : ℝ) := by
      rw [halloc_sum]
      calc ∑ c : {c : Fin n // c ∉ Crem}, I.bundleSize i (B c)
          ≤ ∑ _c : {c : Fin n // c ∉ Crem}, (κ : ℝ) :=
            Finset.sum_le_sum fun c _ => (hB_lt c).le
        _ = (Fintype.card {c : Fin n // c ∉ Crem} : ℝ) * (κ : ℝ) := by simp
        _ = ((n - Crem.card : ℕ) : ℝ) * (κ : ℝ) := by rw [hcard_compl]
    have hCrem_le : Crem.card ≤ n := by
      calc Crem.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_fin n
    have hsplit : I.bundleSize i alloc + I.bundleSize i R = I.bundleSize i Finset.univ := by
      rw [← I.bundleSize_union_of_disjoint i Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hcast : ((n - Crem.card : ℕ) : ℝ) + (Crem.card : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hCrem_le
    nlinarith
  -- Step 3: All large/medium items in remaining columns `c ∈ Crem` are still in `R`!
  have hLM_in_R : ∀ c : {c : Fin n // c ∈ Crem}, largeMediumSet I i ∩ snakeColSet hn c.1 ⊆ R := by
    intro c e he
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun halloc => ?_⟩
    obtain ⟨c', _, heB⟩ := Finset.mem_biUnion.1 halloc
    have hne : c'.1 ≠ c.1 := fun hEq => c'.2 (hEq ▸ c.2)
    have hnotCol : e ∉ largeMediumSet I i ∩ snakeColSet hn c'.1 := fun h =>
      Finset.disjoint_left.1 (pairwise_disjoint_snakeColSet hn hne)
        (Finset.mem_inter.1 h).2 (Finset.mem_inter.1 he).2
    exact hBsmall c' e heB hnotCol (Finset.mem_inter.1 he).1
  -- Step 4: Pack `LM_i ∩ col c` for each `c ∈ Crem` into `κ` unit bins, combine into
  -- `|Crem| * κ` bins, and apply `greedy_fill_small` with the remaining small items `S_rem`.
  let eC : {c : Fin n // c ∈ Crem} ≃ Fin Crem.card := Fintype.equivFinOfCardEq (by simp)
  have hcol_pack : ∀ c : {c : Fin n // c ∈ Crem},
      CanPack 1 (I.size i) (largeMediumSet I i ∩ snakeColSet hn c.1) κ :=
    fun c => canPack_largeMedium_snakeCol hn hido hex i c.1
  let Ucol : ∀ c : {c : Fin n // c ∈ Crem}, Fin κ → Finset (Fin m) :=
    fun c => (hcol_pack c).choose
  have hUcol_spec : ∀ c : {c : Fin n // c ∈ Crem},
      (∀ e ∈ largeMediumSet I i ∩ snakeColSet hn c.1, ∃ j, e ∈ Ucol c j) ∧
      (∀ j, Ucol c j ⊆ largeMediumSet I i ∩ snakeColSet hn c.1) ∧
      Pairwise (fun a b => Disjoint (Ucol c a) (Ucol c b)) ∧
      ∀ j, ∑ e ∈ Ucol c j, I.size i e ≤ 1 :=
    fun c => (hcol_pack c).choose_spec
  let idxEquiv : Fin (Crem.card * κ) ≃ {c : Fin n // c ∈ Crem} × Fin κ :=
    (finProdFinEquiv.symm).trans (Equiv.prodCongr eC.symm (Equiv.refl _))
  let Uall : Fin (Crem.card * κ) → Finset (Fin m) := fun t => Ucol (idxEquiv t).1 (idxEquiv t).2
  have hUall_disj : Pairwise fun t₁ t₂ => Disjoint (Uall t₁) (Uall t₂) := by
    intro t₁ t₂ hne
    by_cases hc : (idxEquiv t₁).1 = (idxEquiv t₂).1
    · have hj : (idxEquiv t₁).2 ≠ (idxEquiv t₂).2 := fun hEq =>
        hne (idxEquiv.injective (Prod.ext hc hEq))
      simpa [Uall, hc] using (hUcol_spec (idxEquiv t₂).1).2.2.1 hj
    · have hcval : (idxEquiv t₁).1.1 ≠ (idxEquiv t₂).1.1 := fun h => hc (Subtype.ext h)
      exact (pairwise_disjoint_snakeColSet hn hcval).mono
        (((hUcol_spec _).2.1 _).trans Finset.inter_subset_right)
        (((hUcol_spec _).2.1 _).trans Finset.inter_subset_right)
  have hUall_le : ∀ t, ∑ e ∈ Uall t, I.size i e ≤ 1 := fun t => (hUcol_spec _).2.2.2 _
  have hUall_union : Finset.univ.biUnion Uall = R ∩ largeMediumSet I i := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · rintro ⟨t, ht⟩
      have hmem := (hUcol_spec (idxEquiv t).1).2.1 (idxEquiv t).2 ht
      exact ⟨hLM_in_R (idxEquiv t).1 hmem, (Finset.mem_inter.1 hmem).1⟩
    · rintro ⟨heR, heLM⟩
      let c0 := snakeCol hn e.val
      have hc0_rem : c0 ∈ Crem := by
        by_contra hnot
        have heIn : e ∈ largeMediumSet I i ∩ snakeColSet hn c0 :=
          Finset.mem_inter.2 ⟨heLM, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
        have heAlloc : e ∈ alloc :=
          Finset.mem_biUnion.2 ⟨⟨c0, hnot⟩, Finset.mem_univ _, hBcontains ⟨c0, hnot⟩ heIn⟩
        exact (Finset.mem_sdiff.1 heR).2 heAlloc
      have heIn : e ∈ largeMediumSet I i ∩ snakeColSet hn c0 :=
        Finset.mem_inter.2 ⟨heLM, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
      obtain ⟨j, hj⟩ := (hUcol_spec ⟨c0, hc0_rem⟩).1 e heIn
      exact ⟨idxEquiv.symm (⟨c0, hc0_rem⟩, j), by simpa [Uall] using hj⟩
  let Srem : Finset (Fin m) := R \ largeMediumSet I i
  have hdisjSrem : ∀ t, Disjoint (Uall t) Srem := fun t =>
    Finset.disjoint_left.2 fun e het heS =>
      (Finset.mem_sdiff.1 heS).2 ((Finset.mem_inter.1 ((hUcol_spec _).2.1 _ het)).1)
  have hSrem_small : ∀ e ∈ Srem, I.size i e ≤ 1 / 3 := fun e he =>
    size_le_one_third_of_notMem_largeMediumSet I i (Finset.mem_sdiff.1 he).2
  have htotal_rem : ((Crem.card * κ : ℕ) : ℝ) ≤
      (∑ t : Fin (Crem.card * κ), ∑ e ∈ Uall t, I.size i e) + ∑ e ∈ Srem, I.size i e := by
    rw [← Finset.sum_biUnion (fun a _ b _ hab => hUall_disj hab), hUall_union]
    have hdisj : Disjoint (R ∩ largeMediumSet I i) Srem :=
      Finset.disjoint_left.2 fun e h1 h2 =>
        (Finset.mem_sdiff.1 h2).2 (Finset.mem_inter.1 h1).2
    have hunion : (R ∩ largeMediumSet I i) ∪ Srem = R := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Srem]
      tauto
    rw [← Finset.sum_union hdisj, hunion, ← FairAllocationInstance.bundleSize_eq_sum]
    simpa [Nat.cast_mul] using hR_ge
  obtain ⟨Uall', hsub1, hsub2, hdisj', hge', _⟩ :=
    greedy_fill_small Uall hUall_disj hUall_le Srem hdisjSrem hSrem_small htotal_rem
  let P : {c : Fin n // c ∈ Crem} → Finset (Fin m) := fun c =>
    Finset.univ.biUnion fun j : Fin κ => Uall' (idxEquiv.symm (c, j))
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro c e he
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he
    rcases Finset.mem_union.1 (hsub2 _ hj) with h1 | h2
    · exact hLM_in_R c ((hUcol_spec c).2.1 j (by simpa [Uall] using h1))
    · exact (Finset.mem_sdiff.1 h2).1
  · intro c₁ c₂ hne
    refine Finset.disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨j₁, _, hj₁⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.1 h2
    have htne : idxEquiv.symm (c₁, j₁) ≠ idxEquiv.symm (c₂, j₂) := fun hEq =>
      hne (congrArg Prod.fst (idxEquiv.symm.injective hEq))
    exact Finset.disjoint_left.1 (hdisj' htne) hj₁ hj₂
  · intro c e he
    obtain ⟨j, hj⟩ := (hUcol_spec c).1 e he
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hsub1 _ (by simpa [Uall] using hj)⟩
  · intro c e he hnot
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 he
    rcases Finset.mem_union.1 (hsub2 _ hj) with h1 | h2
    · exact absurd ((hUcol_spec c).2.1 j (by simpa [Uall] using h1)) hnot
    · exact (Finset.mem_sdiff.1 h2).2
  · intro c
    refine ⟨fun j => Uall' (idxEquiv.symm (c, j)), ?_, ?_, fun j => hge' _⟩
    · intro j e he
      exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, he⟩
    · intro a b hab
      exact hdisj' fun hEq => hab (congrArg Prod.snd (idxEquiv.symm.injective hEq))

/-- **Lemma 2** (`lem::cardinal-goods-l-1`, `main.tex:389-391`): at the first round of Algorithm 1,
every agent `i` can construct `n` pairwise disjoint parts `P 0, …, P (n - 1)` following Line 4
such that each part covers `κ_i` bins of total size at least `2 / 3`. -/
theorem first_round_parts_exists {n m : ℕ} {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) (hex : HasExactOneMMSPartition I hn) (i : Fin n) :
    ∃ P : Fin n → Finset (Fin m),
      Pairwise (fun j₁ j₂ => Disjoint (P j₁) (P j₂)) ∧
      (∀ j, largeMediumSet I i ∩ snakeColSet hn j ⊆ P j) ∧
      (∀ j, CanCover (2 / 3) (I.size i) (P j) (I.coverMMS hn i)) := by
  let emptyB : {c : Fin n // c ∉ (Finset.univ : Finset (Fin n))} → Finset (Fin m) :=
    fun c => (c.2 (Finset.mem_univ c.1)).elim
  obtain ⟨P, _, hPdisj, hPcont, _, hPcov⟩ :=
    subsequent_round_parts_exists hn hido hex i Finset.univ emptyB
      (fun c => (c.2 (Finset.mem_univ c.1)).elim)
      (fun c => (c.2 (Finset.mem_univ c.1)).elim)
      (fun c => (c.2 (Finset.mem_univ c.1)).elim)
      (fun c => (c.2 (Finset.mem_univ c.1)).elim)
  refine ⟨fun j => P ⟨j, Finset.mem_univ j⟩, ?_, fun j => hPcont ⟨j, Finset.mem_univ j⟩,
    fun j => hPcov ⟨j, Finset.mem_univ j⟩⟩
  intro a b hab
  exact hPdisj fun hEq => hab (congrArg Subtype.val hEq)

/-! ### Algorithm 1 Loop & Theorem 1 (`thm:cover:cardinal`) -/

/-- **Algorithm 1 core theorem** (`alg:2/3-cardinal-goods`, `main.tex:362-384`): on an IDO instance
with exact-1 MMS partitions, the iterative snake-column + envy-free matching algorithm produces a
complete `(2 / 3)`-CMMS allocation. -/
theorem exists_two_thirds_coveringCMMS_of_ido_exactOne {n m : ℕ} {I : FairAllocationInstance n m}
    (hn : 0 < n) (hido : I.IsIDO) (hex : HasExactOneMMSPartition I hn) :
    ∃ A : BundleAllocation n m, I.IsCoveringCMMS hn (2 / 3) A := by
  classical
  -- Strong induction on the number of remaining agents `k = Nrem.card`:
  -- Given remaining agents `Nrem`, remaining columns `Crem` with `Nrem.card = Crem.card`,
  -- and already matched agents `Nremᶜ` paired with columns `Cremᶜ` via bundles `B` satisfying
  -- Algorithm 1's invariants for all `a ∈ Nrem`, we extend to a partial allocation satisfying
  -- `CanCover (2/3)` for EVERY agent `i : Fin n`.
  have hloop : ∀ (k : ℕ) (Nrem Crem : Finset (Fin n)),
      Nrem.card = k → Nrem.card = Crem.card →
      ∀ (B : {c : Fin n // c ∉ Crem} → Finset (Fin m))
        (matchCol : {a : Fin n // a ∉ Nrem} ≃ {c : Fin n // c ∉ Crem}),
        Pairwise (fun c₁ c₂ => Disjoint (B c₁) (B c₂)) →
        (∀ a : {a : Fin n // a ∉ Nrem},
          CanCover (2 / 3) (I.size a.1) (B (matchCol a)) (I.coverMMS hn a.1)) →
        (∀ a ∈ Nrem, ∀ c, largeMediumSet I a ∩ snakeColSet hn c.1 ⊆ B c) →
        (∀ a ∈ Nrem, ∀ c, ∀ e ∈ B c,
          e ∉ largeMediumSet I a ∩ snakeColSet hn c.1 → e ∉ largeMediumSet I a) →
        (∀ a ∈ Nrem, ∀ c, ¬ CanCover (2 / 3) (I.size a) (B c) (I.coverMMS hn a)) →
        ∃ A : BundleAllocation n m,
          ∀ i : Fin n, CanCover (2 / 3) (I.size i) (A.bundle i) (I.coverMMS hn i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Nrem Crem hk hcard B matchCol hBdisj hBsat hBcont hBsmall hBunsat
      by_cases hNempty : Nrem = ∅
      · -- All agents are matched!
        have hnotN : ∀ i : Fin n, i ∉ Nrem := fun i => by simp [hNempty]
        refine ⟨{
          bundle := fun i => B (matchCol ⟨i, hnotN i⟩)
          pairwiseDisjoint := fun a b hab =>
            hBdisj (fun hEq => hab (congrArg Subtype.val (matchCol.injective hEq)))
        }, fun i => hBsat ⟨i, hnotN i⟩⟩
      · have hNne : Nrem.Nonempty := Finset.nonempty_iff_ne_empty.2 hNempty
        -- Line 3: Select `i₀ ∈ Nrem` maximizing `(largeMediumSet I a).card`.
        obtain ⟨i₀, hi₀N, hi₀max⟩ :=
          Finset.exists_max_image Nrem (fun a => (largeMediumSet I a).card) hNne
        -- Line 4: Agent `i₀` creates `|Crem|` parts via Lemma 3.
        obtain ⟨P, hPsubR, hPdisj, hPcont, hPsmall, hPcov⟩ :=
          subsequent_round_parts_exists hn hido hex i₀ Crem B hBdisj
            (hBcont i₀ hi₀N) (hBsmall i₀ hi₀N) (hBunsat i₀ hi₀N)
        -- Line 5: Build bipartite satisfaction graph `(Nrem, Crem)` and take a nonempty
        -- envy-free matching `(M_agents, μ)`.
        let adj : Fin n → Finset (Fin n) := fun a =>
          Crem.filter fun c =>
            ∃ hc : c ∈ Crem, CanCover (2 / 3) (I.size a) (P ⟨c, hc⟩) (I.coverMMS hn a)
        have hadj_sub : ∀ a ∈ Nrem, adj a ⊆ Crem := fun _ _ => Finset.filter_subset _ _
        have hi₀_all : Crem ⊆ adj i₀ := fun c hc =>
          Finset.mem_filter.2 ⟨hc, hc, hPcov ⟨c, hc⟩⟩
        obtain ⟨MA, μ, hMAsub, hMAne, hμinj, hμadj, hμef⟩ :=
          exists_nonempty_envyFree_matching adj hadj_sub hcard ⟨i₀, hi₀N, hi₀_all⟩
        let MC : Finset (Fin n) := MA.image μ
        have hMCsub : MC ⊆ Crem := by
          intro c hc
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
          exact hadj_sub a (hMAsub ha) (hμadj a ha)
        -- Line 6: Remove matched agents `MA` and matched columns `MC`.
        let Nrem' : Finset (Fin n) := Nrem \ MA
        let Crem' : Finset (Fin n) := Crem \ MC
        have hcard_lt : Nrem'.card < k := by
          rw [← hk, Finset.card_sdiff_of_subset hMAsub]
          have hpos : 0 < MA.card := Finset.card_pos.2 hMAne
          have hle : MA.card ≤ Nrem.card := Finset.card_le_card hMAsub
          omega
        have hcard_eq' : Nrem'.card = Crem'.card := by
          rw [Finset.card_sdiff_of_subset hMAsub, Finset.card_sdiff_of_subset hMCsub,
            Finset.card_image_of_injOn hμinj, hcard]
        -- Combine old bundles `B` (for `c ∉ Crem`) and newly matched parts `P` (for `c ∈ MC`).
        let B' : {c : Fin n // c ∉ Crem'} → Finset (Fin m) := fun c =>
          if hc : c.1 ∈ Crem then P ⟨c.1, hc⟩ else B ⟨c.1, hc⟩
        have hB'disj : Pairwise fun c₁ c₂ => Disjoint (B' c₁) (B' c₂) := by
          intro c₁ c₂ hne
          dsimp only [B']
          by_cases h1 : c₁.1 ∈ Crem <;> by_cases h2 : c₂.1 ∈ Crem
          · rw [dite_eq_left h1, dite_eq_left h2]
            exact hPdisj fun hEq => hne (Subtype.ext (congrArg (Subtype.val (p := (· ∈ Crem))) hEq))
          · rw [dite_eq_left h1, dite_eq_right h2]
            exact Finset.disjoint_left.2 fun e he1 he2 =>
              (Finset.mem_sdiff.1 (hPsubR ⟨c₁.1, h1⟩ he1)).2
                (Finset.mem_biUnion.2 ⟨⟨c₂.1, h2⟩, Finset.mem_univ _, he2⟩)
          · rw [dite_eq_right h1, dite_eq_left h2]
            exact Finset.disjoint_left.2 fun e he1 he2 =>
              (Finset.mem_sdiff.1 (hPsubR ⟨c₂.1, h2⟩ he2)).2
                (Finset.mem_biUnion.2 ⟨⟨c₁.1, h1⟩, Finset.mem_univ _, he1⟩)
          · rw [dite_eq_right h1, dite_eq_right h2]
            exact hBdisj fun hEq =>
              hne (Subtype.ext (congrArg (Subtype.val (p := (· ∉ Crem))) hEq))
        -- Extend the bijection `matchCol` to `Nrem'ᶜ ≃ Crem'ᶜ`.
        have hμ_mem_Crem' : ∀ a : Fin n, a ∈ MA → μ a ∉ Crem' := fun a ha hmem =>
          (Finset.mem_sdiff.1 hmem).2 (Finset.mem_image_of_mem μ ha)
        let fMap : {a : Fin n // a ∉ Nrem'} → {c : Fin n // c ∉ Crem'} := fun a =>
          if ha : a.1 ∈ Nrem then
            have haMA : a.1 ∈ MA := by
              by_contra hnot; exact a.2 (Finset.mem_sdiff.2 ⟨ha, hnot⟩)
            ⟨μ a.1, hμ_mem_Crem' a.1 haMA⟩
          else
            ⟨(matchCol ⟨a.1, ha⟩).1, fun hmem => (matchCol ⟨a.1, ha⟩).2 (Finset.mem_sdiff.1 hmem).1⟩
        have hfMap_inj : Function.Injective fMap := by
          intro a₁ a₂ hEq
          dsimp only [fMap] at hEq
          by_cases h1 : a₁.1 ∈ Nrem <;> by_cases h2 : a₂.1 ∈ Nrem
          · rw [dite_eq_left h1, dite_eq_left h2] at hEq
            have ha₁ : a₁.1 ∈ MA := by by_contra h; exact a₁.2 (Finset.mem_sdiff.2 ⟨h1, h⟩)
            have ha₂ : a₂.1 ∈ MA := by by_contra h; exact a₂.2 (Finset.mem_sdiff.2 ⟨h2, h⟩)
            exact Subtype.ext (hμinj ha₁ ha₂ (congrArg (Subtype.val (p := (· ∉ Crem'))) hEq))
          · rw [dite_eq_left h1, dite_eq_right h2] at hEq
            have ha₁ : a₁.1 ∈ MA := by by_contra h; exact a₁.2 (Finset.mem_sdiff.2 ⟨h1, h⟩)
            have hC : μ a₁.1 ∈ Crem := hMCsub (Finset.mem_image_of_mem μ ha₁)
            have hnotC := (matchCol ⟨a₂.1, h2⟩).2
            have hv : μ a₁.1 = (matchCol ⟨a₂.1, h2⟩).1 :=
              congrArg (Subtype.val (p := (· ∉ Crem'))) hEq
            exact absurd (hv ▸ hC) hnotC
          · rw [dite_eq_right h1, dite_eq_left h2] at hEq
            have ha₂ : a₂.1 ∈ MA := by by_contra h; exact a₂.2 (Finset.mem_sdiff.2 ⟨h2, h⟩)
            have hC : μ a₂.1 ∈ Crem := hMCsub (Finset.mem_image_of_mem μ ha₂)
            have hnotC := (matchCol ⟨a₁.1, h1⟩).2
            have hv : (matchCol ⟨a₁.1, h1⟩).1 = μ a₂.1 :=
              congrArg (Subtype.val (p := (· ∉ Crem'))) hEq
            exact absurd (hv.symm ▸ hC) hnotC
          · rw [dite_eq_right h1, dite_eq_right h2] at hEq
            have hv : (matchCol ⟨a₁.1, h1⟩).1 = (matchCol ⟨a₂.1, h2⟩).1 :=
              congrArg (Subtype.val (p := (· ∉ Crem'))) hEq
            have hm := matchCol.injective (Subtype.ext hv)
            exact Subtype.ext (congrArg (Subtype.val (p := (· ∉ Nrem))) hm)
        have hcard_dom : Fintype.card {a : Fin n // a ∉ Nrem'} =
            Fintype.card {c : Fin n // c ∉ Crem'} := by
          have h1 : Fintype.card {a : Fin n // a ∉ Nrem'} = n - Nrem'.card := by
            have hEq : (Finset.univ.filter fun a : Fin n => a ∉ Nrem') = Finset.univ \ Nrem' := by
              ext a; simp
            rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_fin]
          have h2 : Fintype.card {c : Fin n // c ∉ Crem'} = n - Crem'.card := by
            have hEq : (Finset.univ.filter fun c : Fin n => c ∉ Crem') = Finset.univ \ Crem' := by
              ext c; simp
            rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_fin]
          rw [h1, h2, hcard_eq']
        let matchCol' : {a : Fin n // a ∉ Nrem'} ≃ {c : Fin n // c ∉ Crem'} :=
          Equiv.ofBijective fMap
            ((Fintype.bijective_iff_injective_and_card fMap).2 ⟨hfMap_inj, hcard_dom⟩)
        -- Verify the 4 invariants for the recursive call!
        refine ih Nrem'.card hcard_lt Nrem' Crem' rfl hcard_eq' B' matchCol' hB'disj ?_ ?_ ?_ ?_
        · intro a
          change CanCover (2 / 3) (I.size a.1) (B' (fMap a)) (I.coverMMS hn a.1)
          dsimp only [fMap, B']
          by_cases ha : a.1 ∈ Nrem
          · rw [dite_eq_left ha]
            have haMA : a.1 ∈ MA := by by_contra h; exact a.2 (Finset.mem_sdiff.2 ⟨ha, h⟩)
            have hC : μ a.1 ∈ Crem := hMCsub (Finset.mem_image_of_mem μ haMA)
            rw [dite_eq_left hC]
            obtain ⟨_, hcov⟩ := (Finset.mem_filter.1 (hμadj a.1 haMA)).2
            exact hcov
          · rw [dite_eq_right ha]
            have hnotC : (matchCol ⟨a.1, ha⟩).1 ∉ Crem := (matchCol ⟨a.1, ha⟩).2
            rw [dite_eq_right hnotC]
            exact hBsat ⟨a.1, ha⟩
        · intro a haN' c
          have haN : a ∈ Nrem := (Finset.mem_sdiff.1 haN').1
          have hLMsub : largeMediumSet I a ⊆ largeMediumSet I i₀ :=
            largeMediumSet_subset_of_card_le hido (hi₀max a haN)
          dsimp only [B']
          by_cases hC : c.1 ∈ Crem
          · rw [dite_eq_left hC]
            exact (Finset.inter_subset_inter_right hLMsub).trans (hPcont ⟨c.1, hC⟩)
          · rw [dite_eq_right hC]
            exact hBcont a haN ⟨c.1, hC⟩
        · intro a haN' c e heB' hnot
          have haN : a ∈ Nrem := (Finset.mem_sdiff.1 haN').1
          have hLMsub : largeMediumSet I a ⊆ largeMediumSet I i₀ :=
            largeMediumSet_subset_of_card_le hido (hi₀max a haN)
          simp only [B'] at heB'
          split_ifs at heB' with hC
          · by_cases heCol : e ∈ snakeColSet hn c.1
            · intro heLM
              exact hnot (Finset.mem_inter.2 ⟨heLM, heCol⟩)
            · intro heLM
              have hnotP : e ∉ largeMediumSet I i₀ ∩ snakeColSet hn c.1 := fun h =>
                heCol (Finset.mem_inter.1 h).2
              exact hPsmall ⟨c.1, hC⟩ e heB' hnotP (hLMsub heLM)
          · exact hBsmall a haN ⟨c.1, hC⟩ e heB' hnot
        · intro a haN' c
          have haN : a ∈ Nrem := (Finset.mem_sdiff.1 haN').1
          simp only [B']
          split_ifs with hC
          · have hcMC : c.1 ∈ MC := by
              by_contra hnot; exact c.2 (Finset.mem_sdiff.2 ⟨hC, hnot⟩)
            obtain ⟨a', ha'MA, hμa'⟩ := Finset.mem_image.1 hcMC
            have hnotAdj : μ a' ∉ adj a := hμef a haN' a' ha'MA
            intro hcov
            apply hnotAdj
            rw [hμa']
            exact Finset.mem_filter.2 ⟨hC, hC, hcov⟩
          · exact hBunsat a haN ⟨c.1, hC⟩
  -- Launch Algorithm 1 from `Nrem = univ`, `Crem = univ`.
  let emptyB : {c : Fin n // c ∉ (Finset.univ : Finset (Fin n))} → Finset (Fin m) :=
    fun c => (c.2 (Finset.mem_univ c.1)).elim
  let emptyMatch : {a : Fin n // a ∉ (Finset.univ : Finset (Fin n))} ≃
      {c : Fin n // c ∉ (Finset.univ : Finset (Fin n))} := Equiv.refl _
  obtain ⟨A, hA⟩ := hloop n Finset.univ Finset.univ (Finset.card_fin n) rfl emptyB emptyMatch
    (fun c => (c.2 (Finset.mem_univ c.1)).elim)
    (fun a => (a.2 (Finset.mem_univ a.1)).elim)
    (fun _ _ c => (c.2 (Finset.mem_univ c.1)).elim)
    (fun _ _ c => (c.2 (Finset.mem_univ c.1)).elim)
    (fun _ _ c => (c.2 (Finset.mem_univ c.1)).elim)
  -- Assign any leftover unallocated items to agent `⟨0, hn⟩` to make `A` complete.
  let rem : Finset (Fin m) := Finset.univ \ A.allocatedGoods
  let i0 : Fin n := ⟨0, hn⟩
  let Acomp : BundleAllocation n m := {
    bundle := fun i => if i = i0 then A.bundle i ∪ rem else A.bundle i
    pairwiseDisjoint := fun a b hab => by
      have hdisj_rem : ∀ j, Disjoint (A.bundle j) rem := fun j =>
        Finset.disjoint_left.2 fun e he hrem =>
          (Finset.mem_sdiff.1 hrem).2 (BundleAllocation.mem_allocatedGoods.2 ⟨j, he⟩)
      dsimp only
      split_ifs with ha hb
      · exact absurd (ha.trans hb.symm) hab
      · exact Finset.disjoint_union_left.2 ⟨A.pairwiseDisjoint hab, (hdisj_rem b).symm⟩
      · exact Finset.disjoint_union_right.2 ⟨A.pairwiseDisjoint hab, hdisj_rem a⟩
      · exact A.pairwiseDisjoint hab
  }
  refine ⟨Acomp, ?_, fun i => ?_⟩
  · intro g
    by_cases hg : g ∈ A.allocatedGoods
    · obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
      refine ⟨i, ?_⟩
      dsimp [Acomp]
      split_ifs
      · exact Finset.mem_union_left _ hi
      · exact hi
    · exact ⟨i0, by simp [Acomp, rem, hg]⟩
  · dsimp [Acomp]
    split_ifs
    · exact (hA i).mono_set Finset.subset_union_left
    · exact hA i

/-- Rescaling reduction (`main.tex:324-327`): if every agent has `κ_i > 0`, we can rescale item
sizes `s'_i(e) = s_i(e) / s_i(X_r) ≤ s_i(e)` on each agent's MMS partition so that every bin has
exact size `1`, preserving `κ_i` and dominating all original sizes. -/
theorem exists_exactOne_rescaling {n m : ℕ} (I : FairAllocationInstance n m) (hn : 0 < n)
    (hpos : ∀ i : Fin n, 0 < I.coverMMS hn i) :
    ∃ I' : FairAllocationInstance n m,
      (∀ i e, I'.size i e ≤ I.size i e) ∧
      (∀ i, I'.coverMMS hn i = I.coverMMS hn i) ∧
      HasExactOneMMSPartition I' hn := by
  classical
  -- For each agent `i`, assemble `n * κ_i` bins partitioning `Finset.univ` with `s_i(X r) ≥ 1`.
  have hpart : ∀ i : Fin n, ∃ X : Fin (n * I.coverMMS hn i) → Finset (Fin m),
      Finset.univ.biUnion X = Finset.univ ∧
      Pairwise (fun a b => Disjoint (X a) (X b)) ∧
      ∀ r, 1 ≤ I.bundleSize i (X r) := by
    intro i
    obtain ⟨A, hAcomp, hAval⟩ := I.exists_coverMMS_partition hn i
    have hbundle_part : ∀ j : Fin n, ∃ B : Fin (I.coverMMS hn i) → Finset (Fin m),
        Finset.univ.biUnion B = A.bundle j ∧
        Pairwise (fun a b => Disjoint (B a) (B b)) ∧
        ∀ t, 1 ≤ ∑ e ∈ B t, I.size i e := fun j =>
      (canCover_iff_partition (I.size_nonneg i) (hpos i)).1 ((I.le_coverVal_iff i _ _).1 (hAval j))
    let Bj : ∀ j : Fin n, Fin (I.coverMMS hn i) → Finset (Fin m) := fun j => (hbundle_part j).choose
    have hBj : ∀ j, Finset.univ.biUnion (Bj j) = A.bundle j ∧
        Pairwise (fun a b => Disjoint (Bj j a) (Bj j b)) ∧
        ∀ t, 1 ≤ ∑ e ∈ Bj j t, I.size i e := fun j => (hbundle_part j).choose_spec
    let X : Fin (n * I.coverMMS hn i) → Finset (Fin m) :=
      fun r => Bj (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2
    refine ⟨X, ?_, ?_, fun r => (hBj _).2.2 _⟩
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, X]
      obtain ⟨j, hj⟩ := hAcomp e
      rw [← (hBj j).1] at hj
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.1 hj
      exact ⟨finProdFinEquiv (j, t), by simpa using ht⟩
    · intro a b hab
      by_cases hj : (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1
      · have ht : (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := fun h =>
          hab (finProdFinEquiv.symm.injective (Prod.ext hj h))
        dsimp only [X]
        rw [hj]
        exact (hBj (finProdFinEquiv.symm b).1).2.1 ht
      · have hsubA : ∀ r, X r ⊆ A.bundle (finProdFinEquiv.symm r).1 := fun r e he => by
          rw [← (hBj _).1]
          exact Finset.mem_biUnion.2 ⟨(finProdFinEquiv.symm r).2, Finset.mem_univ _, he⟩
        exact (A.pairwiseDisjoint hj).mono (hsubA a) (hsubA b)
  let Xof : ∀ i : Fin n, Fin (n * I.coverMMS hn i) → Finset (Fin m) := fun i => (hpart i).choose
  have hXof : ∀ i, Finset.univ.biUnion (Xof i) = Finset.univ ∧
      Pairwise (fun a b => Disjoint (Xof i a) (Xof i b)) ∧
      ∀ r, 1 ≤ I.bundleSize i (Xof i r) := fun i => (hpart i).choose_spec
  have hbin_of : ∀ (i : Fin n) (e : Fin m), ∃ r, e ∈ Xof i r := fun i e => by
    have hmem : e ∈ Finset.univ.biUnion (Xof i) := by rw [(hXof i).1]; exact Finset.mem_univ e
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hmem
    exact ⟨r, hr⟩
  let binOf : Fin n → Fin m → ℕ := fun i e => (hbin_of i e).choose.val
  let binFin : ∀ (i : Fin n), Fin m → Fin (n * I.coverMMS hn i) := fun i e => (hbin_of i e).choose
  have hbinFin_mem : ∀ i e, e ∈ Xof i (binFin i e) := fun i e => (hbin_of i e).choose_spec
  have hbinFin_eq : ∀ i r e, e ∈ Xof i r → binFin i e = r := by
    intro i r e he
    by_contra hne
    exact Finset.disjoint_left.1 ((hXof i).2.1 hne) (hbinFin_mem i e) he
  let I' : FairAllocationInstance n m := {
    size := fun i e => I.size i e / I.bundleSize i (Xof i (binFin i e))
    size_pos := fun i e => div_pos (I.size_pos i e) (lt_of_lt_of_le zero_lt_one ((hXof i).2.2 _))
    size_le_one := fun i e => by
      have hge1 : 1 ≤ I.bundleSize i (Xof i (binFin i e)) := (hXof i).2.2 _
      have hle1 : I.size i e ≤ 1 := I.size_le_one i e
      exact (div_le_one (lt_of_lt_of_le zero_lt_one hge1)).2 (hle1.trans hge1)
  }
  have hle_orig : ∀ i e, I'.size i e ≤ I.size i e := fun i e =>
    div_le_self (I.size_nonneg i e) ((hXof i).2.2 _)
  have hbin_exact : ∀ i r, I'.bundleSize i (Xof i r) = 1 := by
    intro i r
    have hpos_r : 0 < I.bundleSize i (Xof i r) := lt_of_lt_of_le zero_lt_one ((hXof i).2.2 r)
    calc I'.bundleSize i (Xof i r)
        = ∑ e ∈ Xof i r, I.size i e / I.bundleSize i (Xof i (binFin i e)) := rfl
      _ = ∑ e ∈ Xof i r, I.size i e / I.bundleSize i (Xof i r) :=
          Finset.sum_congr rfl fun e he => by rw [hbinFin_eq i r e he]
      _ = (∑ e ∈ Xof i r, I.size i e) / I.bundleSize i (Xof i r) := (Finset.sum_div _ _ _).symm
      _ = 1 := div_self (ne_of_gt hpos_r)
  have hmms_eq : ∀ i, I'.coverMMS hn i = I.coverMMS hn i := by
    intro i
    apply le_antisymm
    · obtain ⟨A, hAcomp, hAval⟩ := I'.exists_coverMMS_partition hn i
      refine I.le_coverMMS_of_partition hn i hAcomp fun j => ?_
      have hcov : CanCover 1 (I'.size i) (A.bundle j) (I'.coverMMS hn i) :=
        (I'.le_coverVal_iff i _ _).1 (hAval j)
      exact (I.le_coverVal_iff i _ _).2 (hcov.mono_size fun e _ => hle_orig i e)
    · -- Group the `n * κ_i` bins `Xof i` into `n` bundles of `κ_i` bins each.
      let A : BundleAllocation n m := {
        bundle := fun j => Finset.univ.biUnion fun t : Fin (I.coverMMS hn i) =>
          Xof i (finProdFinEquiv (j, t))
        pairwiseDisjoint := fun a b hab => by
          refine Finset.disjoint_left.2 fun e ha hb => ?_
          obtain ⟨ta, _, hta⟩ := Finset.mem_biUnion.1 ha
          obtain ⟨tb, _, htb⟩ := Finset.mem_biUnion.1 hb
          have hne : finProdFinEquiv (a, ta) ≠ finProdFinEquiv (b, tb) := fun h =>
            hab (congrArg Prod.fst (finProdFinEquiv.injective h))
          exact Finset.disjoint_left.1 ((hXof i).2.1 hne) hta htb
      }
      have hAcomp : A.IsComplete := fun e => by
        obtain ⟨r, hr⟩ := hbin_of i e
        refine ⟨(finProdFinEquiv.symm r).1, Finset.mem_biUnion.2
          ⟨(finProdFinEquiv.symm r).2, Finset.mem_univ _, ?_⟩⟩
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
        exact hr
      refine I'.le_coverMMS_of_partition hn i hAcomp fun j => (I'.le_coverVal_iff i _ _).2 ?_
      refine ⟨fun t => Xof i (finProdFinEquiv (j, t)), ?_, ?_, fun t => (hbin_exact i _).ge⟩
      · intro t e he
        exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ t, he⟩
      · intro a b hab
        exact (hXof i).2.1 fun h => hab (congrArg Prod.snd (finProdFinEquiv.injective h))
  refine ⟨I', hle_orig, hmms_eq, fun i => ?_⟩
  rw [hmms_eq i]
  exact ⟨hpos i, Xof i, (hXof i).1, (hXof i).2.1, hbin_exact i⟩

/-- **Theorem 1** (`thm:cover:cardinal`, `main.tex:319-322`): for any bin covering instance with
`n > 0` agents, a `(2 / 3)`-CMMS allocation exists. -/
theorem exists_two_thirds_coveringCMMS {n m : ℕ} (I : FairAllocationInstance n m) (hn : 0 < n) :
    ∃ A : BundleAllocation n m, I.IsCoveringCMMS hn (2 / 3) A := by
  classical
  let posAgents : Finset (Fin n) := Finset.univ.filter fun i => 0 < I.coverMMS hn i
  by_cases hposEmpty : posAgents = ∅
  · -- Every agent has `coverMMS = 0`, so any complete allocation is trivially `(2 / 3)`-CMMS.
    let A := BundleAllocation.ofAssignment (m := m) (fun _ => ⟨0, hn⟩)
    refine ⟨A, BundleAllocation.isComplete_ofAssignment _, fun i => ?_⟩
    have hzero : I.coverMMS hn i = 0 := by
      by_contra hne
      have hmem : i ∈ posAgents := Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩
      rw [hposEmpty] at hmem
      exact Finset.notMem_empty i hmem
    rw [hzero]
    exact canCover_zero _ _ _
  · -- Restrict to the nonempty subset `posAgents` of agents with `κ_i > 0`.
    have hposNe : posAgents.Nonempty := Finset.nonempty_iff_ne_empty.2 hposEmpty
    let n' := posAgents.card
    have hn' : 0 < n' := Finset.card_pos.2 hposNe
    let ePos : Fin n' ≃ {i : Fin n // i ∈ posAgents} :=
      (Fintype.equivFinOfCardEq (by simp [n'])).symm
    let Isub : FairAllocationInstance n' m := {
      size := fun i' e => I.size (ePos i').1 e
      size_pos := fun i' e => I.size_pos (ePos i').1 e
      size_le_one := fun i' e => I.size_le_one (ePos i').1 e
    }
    -- Having fewer agents `n' ≤ n` only increases (or preserves) each agent's `coverMMS`.
    have hmms_ge : ∀ i' : Fin n', I.coverMMS hn (ePos i').1 ≤ Isub.coverMMS hn' i' := by
      intro i'
      obtain ⟨X, hXcomp, hXval⟩ := I.exists_coverMMS_partition hn (ePos i').1
      let X' : BundleAllocation n' m := {
        bundle := fun j' =>
          if j' = ⟨0, hn'⟩ then
            X.bundle (ePos j').1 ∪
              (Finset.univ.filter fun j : Fin n => j ∉ posAgents).biUnion X.bundle
          else
            X.bundle (ePos j').1
        pairwiseDisjoint := fun a b hab => by
          have hdisj_extra : ∀ j' : Fin n',
              Disjoint (X.bundle (ePos j').1)
                ((Finset.univ.filter fun j : Fin n => j ∉ posAgents).biUnion X.bundle) := by
            intro j'
            refine Finset.disjoint_left.2 fun e h1 h2 => ?_
            obtain ⟨j, hj, hej⟩ := Finset.mem_biUnion.1 h2
            have hjnot : j ∉ posAgents := (Finset.mem_filter.1 hj).2
            have hne : (ePos j').1 ≠ j := fun hEq => hjnot (hEq ▸ (ePos j').2)
            exact Finset.disjoint_left.1 (X.pairwiseDisjoint hne) h1 hej
          have hne_val : (ePos a).1 ≠ (ePos b).1 := fun h => hab (ePos.injective (Subtype.ext h))
          dsimp only
          split_ifs with ha hb
          · exact absurd (ha.trans hb.symm) hab
          · exact Finset.disjoint_union_left.2 ⟨X.pairwiseDisjoint hne_val, (hdisj_extra b).symm⟩
          · exact Finset.disjoint_union_right.2 ⟨X.pairwiseDisjoint hne_val, hdisj_extra a⟩
          · exact X.pairwiseDisjoint hne_val
      }
      have hX'comp : X'.IsComplete := fun g => by
        obtain ⟨j, hj⟩ := hXcomp g
        by_cases hjpos : j ∈ posAgents
        · refine ⟨ePos.symm ⟨j, hjpos⟩, ?_⟩
          dsimp [X']
          split_ifs
          · exact Finset.mem_union_left _ (by simpa using hj)
          · simpa using hj
        · refine ⟨⟨0, hn'⟩, ?_⟩
          dsimp [X']
          exact Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hjpos⟩, hj⟩)
      refine Isub.le_coverMMS_of_partition hn' i' hX'comp fun j' => ?_
      have hval_sub :
          I.coverVal (ePos i').1 (X.bundle (ePos j').1) ≤ Isub.coverVal i' (X'.bundle j') := by
        rw [Isub.le_coverVal_iff]
        have hcov := I.canCover_coverVal (ePos i').1 (X.bundle (ePos j').1)
        refine hcov.mono_set ?_
        dsimp [X']
        split_ifs
        · exact Finset.subset_union_left
        · exact Finset.Subset.rfl
      exact (hXval (ePos j').1).trans hval_sub
    have hIsub_pos : ∀ i' : Fin n', 0 < Isub.coverMMS hn' i' := fun i' =>
      lt_of_lt_of_le (Finset.mem_filter.1 (ePos i').2).2 (hmms_ge i')
    -- Rescale `Isub` to exact-1 bins, reduce to IDO via Lemma 1, and apply Algorithm 1!
    obtain ⟨Ires, hres_le, hres_mms, hres_ex⟩ := exists_exactOne_rescaling Isub hn' hIsub_pos
    have hido_ex : HasExactOneMMSPartition (idoInstance Ires) hn' := by
      intro i'
      rw [coverMMS_idoInstance Ires hn' i']
      obtain ⟨hκpos, B, hBunion, hBdisj, hBval⟩ := hres_ex i'
      let π := (idoPerm Ires i').symm
      refine ⟨hκpos, fun r => (B r).map π.toEmbedding, ?_, ?_, ?_⟩
      · ext e
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
          Equiv.coe_toEmbedding, iff_true]
        have hmem : idoPerm Ires i' e ∈ Finset.univ.biUnion B := by
          rw [hBunion]; exact Finset.mem_univ _
        obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.1 hmem
        exact ⟨r, idoPerm Ires i' e, hr, by simp [π]⟩
      · intro a b hab
        refine Finset.disjoint_left.2 fun x hxa hxb => ?_
        obtain ⟨ea, hea, rfl⟩ := Finset.mem_map.1 hxa
        obtain ⟨eb, heb, hEq⟩ := Finset.mem_map.1 hxb
        have heab : eb = ea := π.injective hEq
        exact Finset.disjoint_left.1 (hBdisj hab) hea (heab ▸ heb)
      · intro r
        rw [FairAllocationInstance.bundleSize_eq_sum, Finset.sum_map]
        have hEq : ∑ x ∈ B r, (idoInstance Ires).size i' (π.toEmbedding x) =
            ∑ x ∈ B r, Ires.size i' x :=
          Finset.sum_congr rfl fun x _ => by
            simp [idoInstance_size, π]
        rw [hEq]
        exact hBval r
    have hido_cmms : ∃ A', (idoInstance Ires).IsCoveringCMMS hn' (2 / 3) A' :=
      exists_two_thirds_coveringCMMS_of_ido_exactOne hn' (isIDO_idoInstance Ires) hido_ex
    obtain ⟨Ares, hAres_comp, hAres_fair⟩ := exists_coveringCMMS_of_ido Ires hn' hido_cmms
    -- Embed `Ares` back into all `n` agents (agents outside `posAgents` receive `∅`).
    let A : BundleAllocation n m := {
      bundle := fun i => if hi : i ∈ posAgents then Ares.bundle (ePos.symm ⟨i, hi⟩) else ∅
      pairwiseDisjoint := fun a b hab => by
        dsimp only
        split_ifs with ha hb
        · exact Ares.pairwiseDisjoint fun hEq =>
            hab (congrArg Subtype.val (ePos.symm.injective hEq))
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
    }
    refine ⟨A, ?_, fun i => ?_⟩
    · intro g
      obtain ⟨i', hi'⟩ := hAres_comp g
      refine ⟨(ePos i').1, ?_⟩
      dsimp [A]
      rw [ite_eq_left (ePos i').2]
      simpa using hi'
    · by_cases hi : i ∈ posAgents
      · dsimp [A]
        rw [dite_eq_left hi]
        let i' := ePos.symm ⟨i, hi⟩
        have hcov1 : CanCover (2 / 3) (Ires.size i') (Ares.bundle i') (Isub.coverMMS hn' i') := by
          rw [← hres_mms i']; exact hAres_fair i'
        have hcov2 : CanCover (2 / 3) (Isub.size i') (Ares.bundle i') (Isub.coverMMS hn' i') :=
          hcov1.mono_size fun e _ => hres_le i' e
        have hEq_i : (ePos i').1 = i := by simp [i']
        have hle_k : I.coverMMS hn i ≤ Isub.coverMMS hn' i' := hEq_i ▸ hmms_ge i'
        have hEq_size : Isub.size i' = I.size i := by
          funext e; dsimp [Isub]; rw [hEq_i]
        rw [← hEq_size]
        exact hcov2.mono_k hle_k
      · have hzero : I.coverMMS hn i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne⟩)
        rw [hzero]
        exact canCover_zero _ _ _

end Papers.arxiv_2510_04425
