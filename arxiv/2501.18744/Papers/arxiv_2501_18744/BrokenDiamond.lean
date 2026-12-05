module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18744.PowerSeriesProduct
public import PaperLib.Combinatorics.Enumerative.WeightedPartition

import TauCeti.RingTheory.PowerSeries.CoeffProd
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Poset Carriers and Generating Series for $k$-Broken Diamond Partitions

This module defines Andrews and Paule's (*Acta Arith.* 126 (2007), 281–294) poset partition
carriers for $k$-elongated partition diamonds and $k$-broken diamond partitions, constructs their
`Fintype` instances and generating series, and proves their infinite-product $q$-factorization
$\sum_{n=0}^{\infty} r_k(n) q^n = \prod_{n=1}^{\infty} (1 - q^n)^{-a_n}$ under standard Lean axioms
via a telescoping $(u, z)$ step-excess coordinate bijection.

## Main declarations

- `RightElongatedDiamond`, `LeftBrokenDiamond`, `BrokenDiamondPartition`,
  `BrokenDiamondPartition.equivSigma`: poset carriers, `Fintype` instances, and weight splitting.
- `brokenDiamondCount`, `brokenDiamondSeries`, `brokenDiamondExponent`: cardinality $r_k(n)$,
  ordinary generating series, and $q$-product exponent sequence $a_n$.
- `brokenDiamondCount_eq_weightedPartitionCount`, `brokenDiamondSeries_eq_weightedPartitionSeries`,
  `brokenDiamondSeries_eq_qProdSeries`: Andrews--Paule infinite-product generating series theorem.
- `exists_three_brokenDiamondPartition_one_one`: enumeration of `BrokenDiamondPartition 1 1`.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron, *"On the $q$-factorization of
power series"* (`arXiv:2501.18744v2`), `PowerSeriesFactorizations-Revision-2.tex`, Section 3,
Example 3.6 (lines 225–236), citing G. E. Andrews and P. Paule, *Acta Arith.* 126 (2007), 281–294.

## Formalization Notes

None in the Andrews--Paule generating function (lines 229–235); see `PropOneApplications` for the
omitted factor in the displayed partition-sum formula (lines 239–243).
-/

public section

namespace Papers.arxiv_2501_18744

open PowerSeries
open scoped BigOperators Finset PowerSeries

/-! ### Section 1: $k$-elongated and $k$-broken diamond poset partition carriers -/

section Carriers

/-- Total part sum across all levels of an unbroken `k`-elongated diamond half-chain. -/
@[expose] noncomputable def elongatedChainWeight (k : ℕ) (top bot : ℕ →₀ ℕ) : ℕ :=
  ∑ l ∈ top.support ∪ bot.support, if l % (k + 1) = 0 then top l else top l + bot l

/-- Definition lemma for `elongatedChainWeight`. -/
theorem elongatedChainWeight_def (k : ℕ) (top bot : ℕ →₀ ℕ) :
    elongatedChainWeight k top bot =
      ∑ l ∈ top.support ∪ bot.support, if l % (k + 1) = 0 then top l else top l + bot l := rfl

/-- Total part sum across all levels of an apex-deleted broken left `k`-elongated half-chain. -/
@[expose] noncomputable def brokenChainWeight (k : ℕ) (top bot : ℕ →₀ ℕ) : ℕ :=
  ∑ l ∈ top.support ∪ bot.support, if (l + 1) % (k + 1) = 0 then top l else top l + bot l

/-- Definition lemma for `brokenChainWeight`. -/
theorem brokenChainWeight_def (k : ℕ) (top bot : ℕ →₀ ℕ) :
    brokenChainWeight k top bot =
      ∑ l ∈ top.support ∪ bot.support, if (l + 1) % (k + 1) = 0 then top l else top l + bot l := rfl

/-- Unbroken right `k`-elongated partition diamond half-chain of weight `n` (Andrews--Paule,
*Acta Arith.* 126 (2007), 281–294). -/
@[ext]
structure RightElongatedDiamond (k n : ℕ) where
  /-- Upper vertex part assignment along levels `l : ℕ`. -/
  top : ℕ →₀ ℕ
  /-- Lower vertex part assignment along levels `l : ℕ`. -/
  bot : ℕ →₀ ℕ
  /-- Link levels `l ≡ 0 (mod k + 1)` carry a single shared vertex. -/
  link_eq : ∀ l, l % (k + 1) = 0 → top l = bot l
  /-- Complete bipartite order constraint between consecutive levels `l` and `l + 1`. -/
  level_mono : ∀ l, max (top (l + 1)) (bot (l + 1)) ≤ min (top l) (bot l)
  /-- Total sum of parts across all vertices of the half-chain equals `n`. -/
  weight_eq : elongatedChainWeight k top bot = n

/-- Broken left `k`-elongated partition diamond half-chain of weight `n` with initial apex link
deleted (Andrews--Paule, *Acta Arith.* 126 (2007), 281–294). -/
@[ext]
structure LeftBrokenDiamond (k n : ℕ) where
  /-- Upper vertex part assignment along levels `l : ℕ` after the deleted apex link. -/
  top : ℕ →₀ ℕ
  /-- Lower vertex part assignment along levels `l : ℕ` after the deleted apex link. -/
  bot : ℕ →₀ ℕ
  /-- Link levels `(l + 1) ≡ 0 (mod k + 1)` carry a single shared vertex. -/
  link_eq : ∀ l, (l + 1) % (k + 1) = 0 → top l = bot l
  /-- Complete bipartite order constraint between consecutive levels `l` and `l + 1`. -/
  level_mono : ∀ l, max (top (l + 1)) (bot (l + 1)) ≤ min (top l) (bot l)
  /-- Total sum of parts across all vertices of the broken half-chain equals `n`. -/
  weight_eq : brokenChainWeight k top bot = n

/-- A `k`-broken diamond partition of `n` (Andrews--Paule, *Acta Arith.* 126 (2007), 281–294),
combining an unbroken right `k`-elongated diamond half-chain and an apex-deleted left `k`-broken
diamond half-chain of total vertex sum `n`. -/
@[ext]
structure BrokenDiamondPartition (k n : ℕ) where
  /-- Upper vertex parts along the unbroken right half-chain. -/
  rightTop : ℕ →₀ ℕ
  /-- Lower vertex parts along the unbroken right half-chain. -/
  rightBot : ℕ →₀ ℕ
  /-- Upper vertex parts along the apex-deleted broken left half-chain. -/
  leftTop : ℕ →₀ ℕ
  /-- Lower vertex parts along the apex-deleted broken left half-chain. -/
  leftBot : ℕ →₀ ℕ
  /-- Link levels `l ≡ 0 (mod k + 1)` on the right half-chain carry a single vertex. -/
  right_link_eq : ∀ l, l % (k + 1) = 0 → rightTop l = rightBot l
  /-- Directed diamond order between consecutive levels on the right half-chain. -/
  right_level_mono : ∀ l, max (rightTop (l + 1)) (rightBot (l + 1)) ≤ min (rightTop l) (rightBot l)
  /-- Link levels `(l + 1) ≡ 0 (mod k + 1)` on the broken left half-chain carry a single vertex. -/
  left_link_eq : ∀ l, (l + 1) % (k + 1) = 0 → leftTop l = leftBot l
  /-- Directed diamond order between consecutive levels on the broken left half-chain. -/
  left_level_mono : ∀ l, max (leftTop (l + 1)) (leftBot (l + 1)) ≤ min (leftTop l) (leftBot l)
  /-- Combined vertex part sum across both half-chains equals `n`. -/
  weight_eq : elongatedChainWeight k rightTop rightBot + brokenChainWeight k leftTop leftBot = n

/-- Decidable equality for `RightElongatedDiamond k n`. -/
noncomputable instance instDecidableEqRightElongatedDiamond (k n : ℕ) :
    DecidableEq (RightElongatedDiamond k n) := fun a b ↦
  decidable_of_iff (a.top = b.top ∧ a.bot = b.bot)
    ⟨fun ⟨h1, h2⟩ ↦ RightElongatedDiamond.ext h1 h2, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

/-- Decidable equality for `LeftBrokenDiamond k n`. -/
noncomputable instance instDecidableEqLeftBrokenDiamond (k n : ℕ) :
    DecidableEq (LeftBrokenDiamond k n) := fun a b ↦
  decidable_of_iff (a.top = b.top ∧ a.bot = b.bot)
    ⟨fun ⟨h1, h2⟩ ↦ LeftBrokenDiamond.ext h1 h2, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

/-- Decidable equality for `BrokenDiamondPartition k n`. -/
noncomputable instance instDecidableEqBrokenDiamondPartition (k n : ℕ) :
    DecidableEq (BrokenDiamondPartition k n) := fun a b ↦
  decidable_of_iff
    (a.rightTop = b.rightTop ∧ a.rightBot = b.rightBot ∧
      a.leftTop = b.leftTop ∧ a.leftBot = b.leftBot)
    ⟨fun ⟨h1, h2, h3, h4⟩ ↦ BrokenDiamondPartition.ext h1 h2 h3 h4,
      fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h, congrArg _ h⟩⟩

/-- Canonical decomposition of a `k`-broken diamond partition of `n` by right-chain weight. -/
noncomputable def BrokenDiamondPartition.equivSigma (k n : ℕ) :
    BrokenDiamondPartition k n ≃
      Σ m : Fin (n + 1), RightElongatedDiamond k m.1 × LeftBrokenDiamond k (n - m.1) where
  toFun p :=
    ⟨⟨elongatedChainWeight k p.rightTop p.rightBot, by have := p.weight_eq; omega⟩,
      ⟨p.rightTop, p.rightBot, p.right_link_eq, p.right_level_mono, rfl⟩,
      ⟨p.leftTop, p.leftBot, p.left_link_eq, p.left_level_mono,
        by dsimp; have := p.weight_eq; omega⟩⟩
  invFun q :=
    ⟨q.2.1.top, q.2.1.bot, q.2.2.top, q.2.2.bot, q.2.1.link_eq, q.2.1.level_mono,
      q.2.2.link_eq, q.2.2.level_mono,
      by have := q.1.isLt; have := q.2.1.weight_eq; have := q.2.2.weight_eq; omega⟩
  left_inv p := by ext <;> rfl
  right_inv q := by rcases q with ⟨⟨m, hm⟩, ⟨rt, rb, rl, rm, hrw⟩, l⟩; dsimp at hrw; subst hrw; rfl

end Carriers

/-! ### Section 2: General link-alternating chains, finiteness, and generating series -/

section LinkChainsAndSeries

private def isLinkR (k l : ℕ) : Bool := decide (l % (k + 1) = 0)
private def isLinkL (k l : ℕ) : Bool := decide ((l + 1) % (k + 1) = 0)
private def linkLevelWeight (isLink : ℕ → Bool) (l t b : ℕ) : ℕ := if isLink l then t else t + b
private noncomputable def linkChainWeight (isLink : ℕ → Bool) (top bot : ℕ →₀ ℕ) : ℕ :=
  ∑ l ∈ top.support ∪ bot.support, linkLevelWeight isLink l (top l) (bot l)

private lemma linkChainWeight_eq_sum_of_subset (isLink : ℕ → Bool) {top bot : ℕ →₀ ℕ}
    {s : Finset ℕ} (hs : top.support ∪ bot.support ⊆ s) :
    linkChainWeight isLink top bot = ∑ l ∈ s, linkLevelWeight isLink l (top l) (bot l) := by
  refine Finset.sum_subset hs fun l _ hnot ↦ ?_
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff, not_or, not_not,
    not_not] at hnot; simp [linkLevelWeight, hnot.1, hnot.2]

@[ext]
private structure LinkChain (isLink : ℕ → Bool) (n : ℕ) where
  top : ℕ →₀ ℕ
  bot : ℕ →₀ ℕ
  link_eq : ∀ l, isLink l = true → top l = bot l
  level_mono : ∀ l, max (top (l + 1)) (bot (l + 1)) ≤ min (top l) (bot l)
  weight_eq : linkChainWeight isLink top bot = n

private def rightEquivLinkChain (k n : ℕ) :
    RightElongatedDiamond k n ≃ LinkChain (isLinkR k) n where
  toFun c := ⟨c.top, c.bot, fun l hl ↦ c.link_eq l (of_decide_eq_true hl), c.level_mono,
    (Finset.sum_congr rfl fun _ _ ↦ by simp [linkLevelWeight, isLinkR]).trans c.weight_eq⟩
  invFun c := ⟨c.top, c.bot, fun l hl ↦ c.link_eq l (decide_eq_true hl), c.level_mono,
    (Finset.sum_congr rfl fun _ _ ↦ by simp [linkLevelWeight, isLinkR]).trans c.weight_eq⟩
  left_inv c := by ext <;> rfl
  right_inv c := by ext <;> rfl
private def leftEquivLinkChain (k n : ℕ) :
    LeftBrokenDiamond k n ≃ LinkChain (isLinkL k) n where
  toFun c := ⟨c.top, c.bot, fun l hl ↦ c.link_eq l (of_decide_eq_true hl), c.level_mono,
    (Finset.sum_congr rfl fun _ _ ↦ by simp [linkLevelWeight, isLinkL]).trans c.weight_eq⟩
  invFun c := ⟨c.top, c.bot, fun l hl ↦ c.link_eq l (decide_eq_true hl), c.level_mono,
    (Finset.sum_congr rfl fun _ _ ↦ by simp [linkLevelWeight, isLinkL]).trans c.weight_eq⟩
  left_inv c := by ext <;> rfl
  right_inv c := by ext <;> rfl

private lemma max_le_min_of_lt {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n)
    {i l : ℕ} (hil : i < l) : max (c.top l) (c.bot l) ≤ min (c.top i) (c.bot i) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hil) with rfl | hlt
    · exact c.level_mono i
    · exact (c.level_mono l).trans (min_le_max.trans (ih hlt))
private lemma max_le_linkLevelWeight {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n)
    (l : ℕ) : max (c.top l) (c.bot l) ≤ linkLevelWeight isLink l (c.top l) (c.bot l) := by
  cases h : isLink l <;> simp [linkLevelWeight, h]
  have := c.link_eq l h; omega

private lemma add_max_le_of_pos {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n) {l : ℕ}
    (hpos : 0 < max (c.top l) (c.bot l)) : l + max (c.top l) (c.bot l) ≤ n := by
  have hsub : Finset.range (l + 1) ⊆ c.top.support ∪ c.bot.support := fun i hi ↦ by
    rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) with rfl | hlt
    · omega
    · have := max_le_min_of_lt c hlt; omega
  have hsum_le := (Finset.sum_le_sum_of_subset hsub).trans_eq c.weight_eq
  rw [Finset.sum_range_succ] at hsum_le
  have hprev : l ≤ ∑ i ∈ Finset.range l, linkLevelWeight isLink i (c.top i) (c.bot i) := by
    simpa using Finset.card_nsmul_le_sum (Finset.range l) _ 1 fun i hi ↦
      (Nat.succ_le_of_lt (hpos.trans_le
        ((max_le_min_of_lt c (Finset.mem_range.mp hi)).trans min_le_max))).trans
        (max_le_linkLevelWeight c i)
  have hlast := max_le_linkLevelWeight c l; omega
private lemma support_subset_range {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n) :
    c.top.support ∪ c.bot.support ⊆ Finset.range n := fun l hl ↦ by
  rw [Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff] at hl
  have := add_max_le_of_pos c (by omega : 0 < max (c.top l) (c.bot l))
  exact Finset.mem_range.mpr (by omega)
private lemma top_bot_eq_zero_of_le {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n)
    {l : ℕ} (hl : n ≤ l) : c.top l = 0 ∧ c.bot l = 0 :=
  ⟨by_contra fun h ↦ by
      have := Finset.mem_range.mp
        (support_subset_range c (Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))); omega,
   by_contra fun h ↦ by
      have := Finset.mem_range.mp
        (support_subset_range c (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr h))); omega⟩
private lemma max_le_weight {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n) (l : ℕ) :
    c.top l ≤ n ∧ c.bot l ≤ n := by
  rcases Nat.eq_zero_or_pos (max (c.top l) (c.bot l)) with _ | hpos; · omega
  · have := add_max_le_of_pos c hpos; omega
private noncomputable instance instFintypeLinkChain (isLink : ℕ → Bool) (n : ℕ) :
    Fintype (LinkChain isLink n) := by
  classical
  refine Fintype.ofInjective
    (fun (c : LinkChain isLink n) (i : Fin n) ↦
      ((⟨c.top i.1, Nat.lt_succ_of_le (max_le_weight c i.1).1⟩ : Fin (n + 1)),
       (⟨c.bot i.1, Nat.lt_succ_of_le (max_le_weight c i.1).2⟩ : Fin (n + 1)))) fun c₁ c₂ h ↦ ?_
  ext l <;> rcases lt_or_ge l n with hlt | hge
  · exact congrArg (fun p ↦ p.1.1) (congrFun h ⟨l, hlt⟩)
  · rw [(top_bot_eq_zero_of_le c₁ hge).1, (top_bot_eq_zero_of_le c₂ hge).1]
  · exact congrArg (fun p ↦ p.2.1) (congrFun h ⟨l, hlt⟩)
  · rw [(top_bot_eq_zero_of_le c₁ hge).2, (top_bot_eq_zero_of_le c₂ hge).2]

/-- Every `RightElongatedDiamond k n` carrier is finite. -/
instance instFiniteRightElongatedDiamond (k n : ℕ) : Finite (RightElongatedDiamond k n) :=
  Finite.of_equiv (LinkChain (isLinkR k) n) (rightEquivLinkChain k n).symm
/-- Every `LeftBrokenDiamond k n` carrier is finite. -/
instance instFiniteLeftBrokenDiamond (k n : ℕ) : Finite (LeftBrokenDiamond k n) :=
  Finite.of_equiv (LinkChain (isLinkL k) n) (leftEquivLinkChain k n).symm
/-- Finiteness of unbroken right `k`-elongated partition diamond half-chains of weight `n`. -/
noncomputable instance instFintypeRightElongatedDiamond (k n : ℕ) :
    Fintype (RightElongatedDiamond k n) := Fintype.ofFinite _
/-- Finiteness of apex-deleted broken left `k`-elongated diamond half-chains of weight `n`. -/
noncomputable instance instFintypeLeftBrokenDiamond (k n : ℕ) :
    Fintype (LeftBrokenDiamond k n) := Fintype.ofFinite _
/-- Finiteness of `k`-broken diamond partitions of `n`. -/
noncomputable instance instFintypeBrokenDiamondPartition (k n : ℕ) :
    Fintype (BrokenDiamondPartition k n) :=
  Fintype.ofEquiv _ (BrokenDiamondPartition.equivSigma k n).symm

private lemma linkChain_zero_top_bot {isLink : ℕ → Bool} (c : LinkChain isLink 0) :
    c.top = 0 ∧ c.bot = 0 :=
  ⟨Finsupp.ext fun l ↦ (top_bot_eq_zero_of_le c l.zero_le).1,
   Finsupp.ext fun l ↦ (top_bot_eq_zero_of_le c l.zero_le).2⟩

/-- At weight `0`, `BrokenDiamondPartition k 0` is a subsingleton. -/
instance instSubsingletonBrokenDiamondPartitionZero (k : ℕ) :
    Subsingleton (BrokenDiamondPartition k 0) := ⟨fun p q ↦ by
  have hpR := linkChain_zero_top_bot (rightEquivLinkChain k 0
    ⟨p.rightTop, p.rightBot, p.right_link_eq, p.right_level_mono, by have := p.weight_eq; omega⟩)
  have hqR := linkChain_zero_top_bot (rightEquivLinkChain k 0
    ⟨q.rightTop, q.rightBot, q.right_link_eq, q.right_level_mono, by have := q.weight_eq; omega⟩)
  have hpL := linkChain_zero_top_bot (leftEquivLinkChain k 0
    ⟨p.leftTop, p.leftBot, p.left_link_eq, p.left_level_mono, by have := p.weight_eq; omega⟩)
  have hqL := linkChain_zero_top_bot (leftEquivLinkChain k 0
    ⟨q.leftTop, q.leftBot, q.left_link_eq, q.left_level_mono, by have := q.weight_eq; omega⟩)
  exact BrokenDiamondPartition.ext (hpR.1.trans hqR.1.symm) (hpR.2.trans hqR.2.symm)
    (hpL.1.trans hqL.1.symm) (hpL.2.trans hqL.2.symm)⟩

/-- Unique empty `k`-broken diamond partition of `0`. -/
noncomputable instance instUniqueBrokenDiamondPartitionZero (k : ℕ) :
    Unique (BrokenDiamondPartition k 0) where
  default := ⟨0, 0, 0, 0, fun _ _ ↦ rfl, fun _ ↦ by simp, fun _ _ ↦ rfl, fun _ ↦ by simp,
    by simp [elongatedChainWeight_def, brokenChainWeight_def]⟩
  uniq _ := Subsingleton.elim _ _

/-- Number $r_k(n)$ of `k`-broken diamond partitions of `n`. -/
@[expose] noncomputable def brokenDiamondCount (k n : ℕ) : ℕ :=
  Fintype.card (BrokenDiamondPartition k n)
/-- Definition lemma for `brokenDiamondCount`. -/
theorem brokenDiamondCount_def (k n : ℕ) :
    brokenDiamondCount k n = Fintype.card (BrokenDiamondPartition k n) := rfl
/-- At `n = 0`, there is a unique empty `k`-broken diamond partition: $r_k(0) = 1$. -/
@[simp, grind =] theorem brokenDiamondCount_zero (k : ℕ) : brokenDiamondCount k 0 = 1 := by
  rw [brokenDiamondCount_def, Fintype.card_unique]

/-- Ordinary generating series $\sum_{n=0}^{\infty} r_k(n)\, X^n$ over any semiring `R`. -/
@[expose] noncomputable def brokenDiamondSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  mk fun n ↦ (brokenDiamondCount k n : R)
/-- Definition lemma for `brokenDiamondSeries`. -/
theorem brokenDiamondSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    brokenDiamondSeries R k = mk fun n ↦ (brokenDiamondCount k n : R) := rfl
/-- Coefficient of $X^n$ in `brokenDiamondSeries R k` is `(brokenDiamondCount k n : R)`. -/
@[simp, grind =] theorem coeff_brokenDiamondSeries (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (brokenDiamondSeries R k) = (brokenDiamondCount k n : R) := coeff_mk n _
/-- Constant coefficient of `brokenDiamondSeries R k` is `1`. -/
@[simp, grind =] theorem constantCoeff_brokenDiamondSeries (R : Type*) [Semiring R] (k : ℕ) :
    constantCoeff (brokenDiamondSeries R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_brokenDiamondSeries, brokenDiamondCount_zero,
    Nat.cast_one]
/-- Base change along a semiring homomorphism preserves `brokenDiamondSeries`. -/
@[simp] theorem map_brokenDiamondSeries {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (k : ℕ) :
    map φ (brokenDiamondSeries R k) = brokenDiamondSeries S k := by ext n; simp

/-- Exponent sequence $a_n$ in the Andrews--Paule infinite-product $q$-factorization. -/
@[expose] def brokenDiamondExponent (k n : ℕ) : ℕ :=
  if Even n ∨ n % (4 * k + 2) = 2 * k + 1 then 2 else 3
/-- Unapplied definition lemma for `brokenDiamondExponent`. -/
theorem brokenDiamondExponent_def (k : ℕ) :
    brokenDiamondExponent k =
      fun n ↦ if Even n ∨ n % (4 * k + 2) = 2 * k + 1 then 2 else 3 := rfl
/-- Evaluation of `brokenDiamondExponent`. -/
@[simp, grind =] theorem brokenDiamondExponent_apply (k n : ℕ) :
    brokenDiamondExponent k n = if Even n ∨ n % (4 * k + 2) = 2 * k + 1 then 2 else 3 := rfl

end LinkChainsAndSeries

/-! ### Section 3: Telescoping $(u, z)$ step-excess coordinate bijection -/

section TelescopingBijection

private def prefixVertices (isLink : ℕ → Bool) (l : ℕ) : ℕ :=
  ∑ j ∈ Finset.range l, if isLink j then 1 else 2
private lemma prefixVertices_succ (isLink : ℕ → Bool) (l : ℕ) :
    prefixVertices isLink (l + 1) = prefixVertices isLink l + if isLink l then 1 else 2 :=
  Finset.sum_range_succ _ l
private lemma prefixVertices_succ_pos (isLink : ℕ → Bool) (l : ℕ) :
    0 < prefixVertices isLink (l + 1) := by rw [prefixVertices_succ]; cases isLink l <;> simp
private lemma le_prefixVertices (isLink : ℕ → Bool) (l : ℕ) : l ≤ prefixVertices isLink l := by
  induction l with
  | zero => simp [prefixVertices]
  | succ l ih =>
    rw [prefixVertices_succ]; cases isLink l <;> [simp only [Bool.false_eq_true, ↓reduceIte];
      simp only [↓reduceIte]] <;> omega
private lemma prefixVertices_strictMono (isLink : ℕ → Bool) :
    StrictMono (prefixVertices isLink) :=
  strictMono_nat_of_lt_succ fun l ↦ by
    rw [prefixVertices_succ]; cases isLink l <;> [simp only [Bool.false_eq_true, ↓reduceIte];
      simp only [↓reduceIte]] <;> omega

@[ext]
private structure StepConfig (isLink : ℕ → Bool) (n : ℕ) where
  u : Fin n → ℕ
  z : Fin n → ℤ
  z_link : ∀ i : Fin n, isLink i.1 = true → z i = 0
  weight_eq : ∑ i : Fin n,
    (prefixVertices isLink (i.1 + 1) * u i + (prefixVertices isLink i.1 + 1) * (z i).natAbs) = n

private def uExt {n : ℕ} (u : Fin n → ℕ) (l : ℕ) : ℕ := if hl : l < n then u ⟨l, hl⟩ else 0
private def zExt {n : ℕ} (z : Fin n → ℤ) (l : ℕ) : ℤ := if hl : l < n then z ⟨l, hl⟩ else 0
private def tailMax {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if l ≤ j then uExt u j + (zExt z j).natAbs else 0
private lemma tailMax_eq_zero_of_le {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) {l : ℕ}
    (hl : n ≤ l) : tailMax u z l = 0 :=
  Finset.sum_eq_zero fun j hj ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hj; omega)
private lemma tailMax_step {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) :
    tailMax u z l = uExt u l + (zExt z l).natAbs + tailMax u z (l + 1) := by
  rcases lt_or_ge l n with hlt | hge
  · rw [tailMax, tailMax, Finset.sum_congr rfl fun j _ ↦ show
        (if l ≤ j then uExt u j + (zExt z j).natAbs else 0) =
          (if j = l then uExt u j + (zExt z j).natAbs else 0) +
            (if l + 1 ≤ j then uExt u j + (zExt z j).natAbs else 0) by split_ifs <;> omega,
      Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range n) l]
    simp [Finset.mem_range.mpr hlt]
  · rw [tailMax_eq_zero_of_le u z hge, tailMax_eq_zero_of_le u z (by omega : n ≤ l + 1)]
    simp [uExt, zExt, show ¬ l < n by omega]

private def buildTop {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) : ℕ :=
  tailMax u z (l + 1) + uExt u l + (zExt z l).toNat
private def buildBot {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) : ℕ :=
  tailMax u z (l + 1) + uExt u l + (-zExt z l).toNat
private lemma build_eq_zero_of_le {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) {l : ℕ}
    (hl : n ≤ l) : buildTop u z l = 0 ∧ buildBot u z l = 0 := by
  simp [buildTop, buildBot, tailMax_eq_zero_of_le u z (by omega : n ≤ l + 1), uExt, zExt,
    show ¬ l < n by omega]
private noncomputable def buildTopFinsupp {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range n) (buildTop u z) fun _ hl ↦
    Finset.mem_range.mpr (by by_contra h; exact hl (build_eq_zero_of_le u z (by omega)).1)
private noncomputable def buildBotFinsupp {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.range n) (buildBot u z) fun _ hl ↦
    Finset.mem_range.mpr (by by_contra h; exact hl (build_eq_zero_of_le u z (by omega)).2)
private lemma min_build {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) :
    min (buildTop u z l) (buildBot u z l) = tailMax u z (l + 1) + uExt u l := by
  simp only [buildTop, buildBot]; omega
private lemma max_build {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) :
    max (buildTop u z l) (buildBot u z l) = tailMax u z l := by
  rw [tailMax_step u z l]; simp only [buildTop, buildBot]; omega
private lemma sub_build {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ) (l : ℕ) :
    (buildTop u z l : ℤ) - (buildBot u z l : ℤ) = zExt z l := by
  simp only [buildTop, buildBot]; omega

private lemma abel_sum_tail (w A B : ℕ → ℕ) (N : ℕ) :
    ∑ l ∈ Finset.range N, (w l * (∑ j ∈ Finset.range N, if l + 1 ≤ j then A j else 0) + B l) =
      ∑ j ∈ Finset.range N, ((∑ l ∈ Finset.range j, w l) * A j + B j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_lhs => rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hj; omega),
      mul_zero, zero_add]
    have hsplit : ∑ l ∈ Finset.range N,
        (w l * (∑ j ∈ Finset.range (N + 1), if l + 1 ≤ j then A j else 0) + B l) =
        ∑ l ∈ Finset.range N,
          (w l * (∑ j ∈ Finset.range N, if l + 1 ≤ j then A j else 0) + B l) +
          (∑ l ∈ Finset.range N, w l) * A N := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.sum_range_succ,
        ite_eq_left_iff.mpr fun h ↦ absurd (by have := Finset.mem_range.mp hl; omega) h]; ring
    rw [hsplit, ih, add_assoc]
private lemma sum_build_levelWeight (isLink : ℕ → Bool) {n : ℕ} (u : Fin n → ℕ) (z : Fin n → ℤ)
    (hz : ∀ i : Fin n, isLink i.1 = true → z i = 0) :
    ∑ l ∈ Finset.range n, linkLevelWeight isLink l (buildTop u z l) (buildBot u z l) =
      ∑ i : Fin n, (prefixVertices isLink (i.1 + 1) * u i +
        (prefixVertices isLink i.1 + 1) * (z i).natAbs) := by
  have hterm : ∀ l ∈ Finset.range n,
      linkLevelWeight isLink l (buildTop u z l) (buildBot u z l) =
        (if isLink l then 1 else 2) * tailMax u z (l + 1) +
          ((if isLink l then 1 else 2) * uExt u l + (zExt z l).natAbs) := fun l hl ↦ by
    have hlt := Finset.mem_range.mp hl; simp only [linkLevelWeight, buildTop, buildBot]
    cases hlink : isLink l
    · simp; omega
    · simp only [↓reduceIte]; rw [show zExt z l = 0 by simp [zExt, hlt, hz ⟨l, hlt⟩ hlink]]; omega
  rw [Finset.sum_congr rfl hterm]; simp only [tailMax]
  rw [abel_sum_tail (fun l ↦ if isLink l then 1 else 2) (fun j ↦ uExt u j + (zExt z j).natAbs)
      (fun l ↦ (if isLink l then 1 else 2) * uExt u l + (zExt z l).natAbs) n,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [uExt, zExt, i.isLt, ↓reduceDIte, Fin.eta]
  rw [← prefixVertices, prefixVertices_succ]; ring
private lemma chain_build_eq {isLink : ℕ → Bool} {n : ℕ} (c : LinkChain isLink n) :
    let u : Fin n → ℕ := fun i ↦
      min (c.top i.1) (c.bot i.1) - max (c.top (i.1 + 1)) (c.bot (i.1 + 1))
    let z : Fin n → ℤ := fun i ↦ (c.top i.1 : ℤ) - (c.bot i.1 : ℤ)
    ∀ l, buildTop u z l = c.top l ∧ buildBot u z l = c.bot l := by
  intro u z
  have htail : ∀ d, tailMax u z (n - d) = max (c.top (n - d)) (c.bot (n - d)) := fun d ↦ by
    induction d with
    | zero =>
      simp [tailMax_eq_zero_of_le u z le_rfl, (top_bot_eq_zero_of_le c le_rfl).1,
        (top_bot_eq_zero_of_le c le_rfl).2]
    | succ d ih =>
      rcases le_or_gt (d + 1) n with hd | hgt
      · have hsub : n - (d + 1) + 1 = n - d := by omega
        have hlt : n - (d + 1) < n := by omega
        rw [tailMax_step u z (n - (d + 1)), hsub, ih]
        simp only [uExt, zExt, hlt, ↓reduceDIte, u, z, hsub]
        have hmono := c.level_mono (n - (d + 1)); rw [hsub] at hmono; omega
      · rwa [show n - (d + 1) = 0 by omega, ← show n - d = 0 by omega]
  intro l; rcases lt_or_ge l n with hlt | hge
  · have hmax1 : tailMax u z (l + 1) = max (c.top (l + 1)) (c.bot (l + 1)) := by
      simpa [show n - (n - (l + 1)) = l + 1 by omega] using htail (n - (l + 1))
    have hmono := c.level_mono l
    simp only [buildTop, buildBot, hmax1, uExt, zExt, hlt, ↓reduceDIte, u, z]; omega
  · rw [(build_eq_zero_of_le u z hge).1, (build_eq_zero_of_le u z hge).2,
      (top_bot_eq_zero_of_le c hge).1, (top_bot_eq_zero_of_le c hge).2]; exact ⟨rfl, rfl⟩
private noncomputable def linkChainEquivStepConfig (isLink : ℕ → Bool) (n : ℕ) :
    LinkChain isLink n ≃ StepConfig isLink n where
  toFun c :=
    { u := fun i ↦ min (c.top i.1) (c.bot i.1) - max (c.top (i.1 + 1)) (c.bot (i.1 + 1))
      z := fun i ↦ (c.top i.1 : ℤ) - (c.bot i.1 : ℤ)
      z_link := fun i hi ↦ by simp [c.link_eq i.1 hi]
      weight_eq := by
        have hbuild := chain_build_eq c
        rw [← sum_build_levelWeight isLink _ _ (fun i hi ↦ by simp [c.link_eq i.1 hi])]
        exact (Finset.sum_congr rfl fun l _ ↦ by rw [(hbuild l).1, (hbuild l).2]).trans
          ((linkChainWeight_eq_sum_of_subset isLink (support_subset_range c)).symm.trans
            c.weight_eq) }
  invFun s :=
    { top := buildTopFinsupp s.u s.z, bot := buildBotFinsupp s.u s.z
      link_eq := fun l hl ↦ by
        simp only [buildTopFinsupp, buildBotFinsupp, Finsupp.onFinset_apply, buildTop, buildBot]
        rcases lt_or_ge l n with hlt | _
        · simp [zExt, hlt, s.z_link ⟨l, hlt⟩ hl]
        · simp [zExt, show ¬ l < n by omega]
      level_mono := fun l ↦ by
        simp only [buildTopFinsupp, buildBotFinsupp, Finsupp.onFinset_apply, max_build, min_build]
        omega
      weight_eq := by
        have hsub : (buildTopFinsupp s.u s.z).support ∪ (buildBotFinsupp s.u s.z).support ⊆
            Finset.range n :=
          Finset.union_subset Finsupp.support_onFinset_subset Finsupp.support_onFinset_subset
        rw [linkChainWeight_eq_sum_of_subset isLink hsub]
        simp only [buildTopFinsupp, buildBotFinsupp, Finsupp.onFinset_apply]
        rw [sum_build_levelWeight isLink s.u s.z s.z_link, s.weight_eq] }
  left_inv c := by have h := chain_build_eq c; ext l; exacts [(h l).1, (h l).2]
  right_inv s := by
    ext i
    · simp only [buildTopFinsupp, buildBotFinsupp, Finsupp.onFinset_apply, min_build, max_build,
        uExt, i.isLt, ↓reduceDIte, Fin.eta]; omega
    · simp only [buildTopFinsupp, buildBotFinsupp, Finsupp.onFinset_apply, sub_build, zExt,
        i.isLt, ↓reduceDIte, Fin.eta]

private def stepWeight (isLink : ℕ → Bool) (n : ℕ) : Fin n ⊕ Fin n → ℕ+
  | Sum.inl i => ⟨prefixVertices isLink (i.1 + 1), prefixVertices_succ_pos isLink i.1⟩
  | Sum.inr i => ⟨prefixVertices isLink i.1 + 1, Nat.succ_pos _⟩
private noncomputable def stepSeries (isLink : ℕ → Bool) (n : ℕ) : Fin n ⊕ Fin n → ℤ⟦X⟧
  | Sum.inl _ => mk 1
  | Sum.inr i => if isLink i.1 then 1 else (1 + X) * mk 1
private def stepFiberFinset (isLink : ℕ → Bool) {n : ℕ} : Fin n ⊕ Fin n → ℕ → Finset ℤ
  | Sum.inl _, d => {(d : ℤ)}
  | Sum.inr i, d => if d = 0 then {0} else if isLink i.1 then ∅ else {(d : ℤ), -(d : ℤ)}
private lemma mem_stepFiberFinset_inr (isLink : ℕ → Bool) {n : ℕ} (i : Fin n) (d : ℕ) (z : ℤ) :
    z ∈ stepFiberFinset isLink (Sum.inr i) d ↔ (isLink i.1 = true → z = 0) ∧ z.natAbs = d := by
  rcases d with _ | k <;> cases hl : isLink i.1
  · simp [stepFiberFinset]
  · simp [stepFiberFinset]
  · simp only [stepFiberFinset, hl, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, false_imp_iff, true_and, Int.natAbs_eq_iff]
  · simp only [stepFiberFinset, hl, Nat.add_one_ne_zero, ↓reduceIte, Finset.notMem_empty,
      true_imp_iff, false_iff, not_and]; rintro rfl; simp
private lemma card_stepFiberFinset_eq_coeff (isLink : ℕ → Bool) {n : ℕ}
    (c : Fin n ⊕ Fin n) (d : ℕ) :
    (#(stepFiberFinset isLink c d) : ℤ) = coeff d (stepSeries isLink n c) := by
  cases c with
  | inl _ => simp [stepFiberFinset, stepSeries]
  | inr i =>
    rcases d with _ | k <;> cases hl : isLink i.1
    · simp [stepFiberFinset, stepSeries, hl]
    · simp [stepFiberFinset, stepSeries, hl]
    · have hcard : #(stepFiberFinset isLink (Sum.inr i) (k + 1)) = 2 := by
        simp only [stepFiberFinset, hl, Nat.add_one_ne_zero, Bool.false_eq_true, ↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      rw [hcard]; simp [stepSeries, hl, add_mul]
    · simp [stepFiberFinset, stepSeries, hl]
private noncomputable def stepConfigEquivWeightedSigma (isLink : ℕ → Bool) (n : ℕ) :
    StepConfig isLink n ≃
      Σ l : Finset.univ.weightedFinsuppAntidiag (stepWeight isLink n) n,
        ∀ c : Fin n ⊕ Fin n, ↥(stepFiberFinset isLink c (l.1 c)) where
  toFun s :=
    ⟨⟨Finsupp.equivFunOnFinite.symm (Sum.elim s.u (fun i ↦ (s.z i).natAbs)), by
        rw [Finset.mem_weightedFinsuppAntidiag, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        exact ⟨Finset.subset_univ _, s.weight_eq⟩⟩, fun c ↦ match c with
      | Sum.inl i => ⟨(s.u i : ℤ), Finset.mem_singleton_self _⟩
      | Sum.inr i => ⟨s.z i, (mem_stepFiberFinset_inr isLink i _ _).mpr ⟨s.z_link i, rfl⟩⟩⟩
  invFun p :=
    { u := fun i ↦ (p.2 (Sum.inl i)).1.toNat, z := fun i ↦ (p.2 (Sum.inr i)).1
      z_link := fun i hi ↦ ((mem_stepFiberFinset_inr isLink i _ _).mp (p.2 (Sum.inr i)).2).1 hi
      weight_eq := by
        have hmem := (Finset.mem_weightedFinsuppAntidiag.mp p.1.2).2
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at hmem
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hmem
        have hu : (p.2 (Sum.inl i)).1.toNat = p.1.1 (Sum.inl i) := by
          rw [Finset.mem_singleton.mp (p.2 (Sum.inl i)).2, Int.toNat_natCast]
        rw [hu, ((mem_stepFiberFinset_inr isLink i _ _).mp (p.2 (Sum.inr i)).2).2]; rfl }
  left_inv s := by ext i <;> simp
  right_inv p := by
    rcases p with ⟨⟨l, hl⟩, f⟩
    have hl_eq : Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i ↦ (f (Sum.inl i)).1.toNat) (fun i ↦ ((f (Sum.inr i)).1).natAbs)) = l := by
      ext c; cases c with
      | inl i => simp [Finset.mem_singleton.mp (f (Sum.inl i)).2]
      | inr i => exact ((mem_stepFiberFinset_inr isLink i _ _).mp (f (Sum.inr i)).2).2
    suffices ∀ l' (hl' : l' ∈ Finset.univ.weightedFinsuppAntidiag (stepWeight isLink n) n)
        (heq : l' = l) (hf : ∀ c, ↥(stepFiberFinset isLink c (l' c)))
        (hz : ∀ i, (hf (Sum.inr i)).1 = (f (Sum.inr i)).1),
        (⟨⟨l', hl'⟩, hf⟩ : Σ l : Finset.univ.weightedFinsuppAntidiag (stepWeight isLink n) n,
          ∀ c : Fin n ⊕ Fin n, ↥(stepFiberFinset isLink c (l.1 c))) = ⟨⟨l, hl⟩, f⟩ from
      this _ _ hl_eq _ (fun _ ↦ rfl)
    rintro _ _ rfl hf hz; refine Sigma.ext rfl (heq_of_eq (funext fun c ↦ ?_))
    cases c with
    | inl i =>
      exact Subtype.ext ((Finset.mem_singleton.mp (hf (Sum.inl i)).2).trans
        (Finset.mem_singleton.mp (f (Sum.inl i)).2).symm)
    | inr i => exact Subtype.ext (hz i)
private noncomputable def slotFactor (b : Bool) : ℤ⟦X⟧ := if b then (1 + X) * mk 1 else mk 1
private lemma constantCoeff_slotFactor (b : Bool) : constantCoeff (slotFactor b) = 1 := by
  cases b <;> simp [slotFactor]
private def hasZAt (isLink : ℕ → Bool) (m : ℕ) : Prop :=
  ∃ l, isLink l = false ∧ prefixVertices isLink l = m
private lemma prod_step_eq_prod_prefix (isLink : ℕ → Bool) [DecidablePred (hasZAt isLink)]
    (L : ℕ) :
    (∏ l ∈ Finset.range L,
      (expand (prefixVertices isLink (l + 1)) (prefixVertices_succ_pos isLink l).ne' (mk 1 : ℤ⟦X⟧) *
        if isLink l then 1
        else expand (prefixVertices isLink l + 1) (Nat.succ_ne_zero _) ((1 + X) * mk 1))) =
      ∏ m ∈ Finset.range (prefixVertices isLink L),
        expand (m + 1) m.succ_ne_zero (slotFactor (decide (hasZAt isLink m))) := by
  induction L with
  | zero => simp [prefixVertices]
  | succ L ih =>
    rw [Finset.prod_range_succ, ih]; cases hl : isLink L
    · have hp : prefixVertices isLink (L + 1) = prefixVertices isLink L + 2 := by
        rw [prefixVertices_succ, hl]; rfl
      have hz0 : decide (hasZAt isLink (prefixVertices isLink L)) = true :=
        decide_eq_true ⟨L, hl, rfl⟩
      have hz1 : decide (hasZAt isLink (prefixVertices isLink L + 1)) = false :=
        decide_eq_false fun ⟨l, _, hpl⟩ ↦ by
          rcases le_or_gt l L with hle | hgt
          · have := (prefixVertices_strictMono isLink).monotone hle; omega
          · have := (prefixVertices_strictMono isLink).monotone (show L + 1 ≤ l from hgt); omega
      simp only [Bool.false_eq_true, ↓reduceIte, hp, Finset.prod_range_succ, hz0, hz1, slotFactor]
      ring
    · have hp : prefixVertices isLink (L + 1) = prefixVertices isLink L + 1 := by
        rw [prefixVertices_succ, hl]; rfl
      have hz0 : decide (hasZAt isLink (prefixVertices isLink L)) = false :=
        decide_eq_false fun ⟨l, hlf, hpl⟩ ↦ by
          have := (prefixVertices_strictMono isLink).injective hpl; subst this; simp [hl] at hlf
      simp only [↓reduceIte, mul_one, hp, Finset.prod_range_succ, hz0, slotFactor,
        Bool.false_eq_true]
private lemma coeff_prod_slotFactor_range (isLink : ℕ → Bool) [DecidablePred (hasZAt isLink)]
    {n M : ℕ} (hM : n ≤ M) :
    coeff n (∏ m ∈ Finset.range M,
      expand (m + 1) m.succ_ne_zero (slotFactor (decide (hasZAt isLink m)))) =
    coeff n (∏ m ∈ Finset.range n,
      expand (m + 1) m.succ_ne_zero (slotFactor (decide (hasZAt isLink m)))) := by
  refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hM)
    fun m hm ↦ ?_
  have hnot := Finset.mem_range.not.mp (Finset.mem_sdiff.mp hm).2
  have hdvd := PowerSeries.X_pow_dvd_expand_sub_C_constantCoeff (m + 1) m.succ_ne_zero
    (slotFactor (decide (hasZAt isLink m)))
  rw [constantCoeff_slotFactor, map_one] at hdvd
  exact (pow_dvd_pow (X : ℤ⟦X⟧) (by omega : n + 1 ≤ m + 1)).trans hdvd
private lemma card_linkChain_eq_coeff_prod (isLink : ℕ → Bool) [DecidablePred (hasZAt isLink)]
    {n N : ℕ} (hn : n ≤ N) :
    (Fintype.card (LinkChain isLink n) : ℤ) =
      coeff n (∏ m ∈ Finset.range N,
        expand (m + 1) m.succ_ne_zero (slotFactor (decide (hasZAt isLink m)))) := by
  rw [Fintype.card_congr ((linkChainEquivStepConfig isLink n).trans
      (stepConfigEquivWeightedSigma isLink n)), Fintype.card_sigma, Nat.cast_sum]
  let S := Finset.univ.weightedFinsuppAntidiag (stepWeight isLink n) n
  have hfib : (∑ l : S,
      (Fintype.card (∀ c : Fin n ⊕ Fin n, ↥(stepFiberFinset isLink c (l.1 c))) : ℤ)) =
      coeff n (∏ c : Fin n ⊕ Fin n,
        expand (stepWeight isLink n c) (stepWeight isLink n c).ne_zero
          (stepSeries isLink n c)) := by
    rw [PowerSeries.coeff_prod_expand Finset.univ (stepWeight isLink n) (stepSeries isLink n) n,
      ← Finset.sum_coe_sort S]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun c _ ↦ by rw [Fintype.card_coe, card_stepFiberFinset_eq_coeff]
  have hprod_sum : (∏ c : Fin n ⊕ Fin n,
      expand (stepWeight isLink n c) (stepWeight isLink n c).ne_zero (stepSeries isLink n c)) =
      ∏ m ∈ Finset.range (prefixVertices isLink n),
        expand (m + 1) m.succ_ne_zero (slotFactor (decide (hasZAt isLink m))) := by
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    change (∏ l : Fin n,
        expand (prefixVertices isLink (l.1 + 1)) (prefixVertices_succ_pos isLink l.1).ne'
            (mk 1 : ℤ⟦X⟧) *
          expand (prefixVertices isLink l.1 + 1) (Nat.succ_ne_zero _)
            (if isLink l.1 then (1 : ℤ⟦X⟧) else (1 + X) * mk 1)) = _
    rw [Fin.prod_univ_eq_prod_range (fun l ↦
        expand (prefixVertices isLink (l + 1)) (prefixVertices_succ_pos isLink l).ne'
            (mk 1 : ℤ⟦X⟧) *
          expand (prefixVertices isLink l + 1) (Nat.succ_ne_zero _)
            (if isLink l then (1 : ℤ⟦X⟧) else (1 + X) * mk 1)), ← prod_step_eq_prod_prefix isLink n]
    exact Finset.prod_congr rfl fun l _ ↦ by cases isLink l <;> simp
  change (∑ l : S, _) = _; rw [hfib, hprod_sum,
    coeff_prod_slotFactor_range isLink (le_prefixVertices isLink n),
    ← coeff_prod_slotFactor_range isLink hn]
end TelescopingBijection

/-! ### Section 4: Residue-class slot union and Andrews--Paule generating series -/

section AndrewsPauleProof

private lemma prefixVertices_isLinkR_block (k q : ℕ) :
    prefixVertices (isLinkR k) (q * (k + 1)) = q * (2 * k + 1) := by
  induction q with
  | zero => simp [prefixVertices]
  | succ q ih =>
    rw [Nat.succ_mul, prefixVertices, Finset.sum_range_add, ← prefixVertices, ih]
    have hper : ∀ x ∈ Finset.range (k + 1),
        (if isLinkR k (q * (k + 1) + x) then 1 else 2) = if x = 0 then 1 else 2 := fun x hx ↦ by
      simp only [isLinkR, Nat.add_comm (q * (k + 1)), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]; split_ifs <;> simp_all
    rw [Finset.sum_congr rfl hper, Finset.sum_range_succ']; simp [Finset.sum_const]; ring
private lemma prefixVertices_isLinkR_add (k q : ℕ) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    prefixVertices (isLinkR k) (q * (k + 1) + r) + 1 = q * (2 * k + 1) + 2 * r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr1
  induction d with
  | zero => rw [zero_add, prefixVertices_succ, prefixVertices_isLinkR_block]; simp [isLinkR]
  | succ d ih =>
    rw [show q * (k + 1) + (d + 1 + 1) = (q * (k + 1) + (d + 1)) + 1 by ring, prefixVertices_succ]
    have hlink : isLinkR k (q * (k + 1) + (d + 1)) = false := by
      simp only [isLinkR, decide_eq_false_iff_not, Nat.add_comm (q * (k + 1)),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : d + 1 < k + 1)]; omega
    have ih' := ih (Nat.succ_pos d) (by omega : d + 1 ≤ k)
    rw [hlink]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
private lemma prefixVertices_isLinkL (k l : ℕ) :
    prefixVertices (isLinkL k) l + 1 = prefixVertices (isLinkR k) (l + 1) := by
  induction l with
  | zero => simp [prefixVertices, isLinkR]
  | succ l ih =>
    rw [prefixVertices_succ (isLinkL k) l, prefixVertices_succ (isLinkR k) (l + 1)]
    change prefixVertices (isLinkL k) l + (if isLinkR k (l + 1) then 1 else 2) + 1 = _; omega
private lemma hasZAt_isLinkR_iff (k m : ℕ) :
    hasZAt (isLinkR k) m ↔ (m + 1) % (2 * k + 1) ≠ 0 ∧ Even ((m + 1) % (2 * k + 1)) := by
  rw [hasZAt]; constructor
  · rintro ⟨l, hl, rfl⟩
    simp only [isLinkR, decide_eq_false_iff_not] at hl
    have hrem_lt : l % (k + 1) < k + 1 := Nat.mod_lt l (by omega)
    have hp := prefixVertices_isLinkR_add k (l / (k + 1)) (by omega : 1 ≤ l % (k + 1)) (by omega)
    rw [Nat.div_add_mod' l (k + 1), Nat.mul_comm (l / (k + 1))] at hp
    rw [hp, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * (l % (k + 1)) < 2 * k + 1)]
    exact ⟨by omega, even_two_mul _⟩
  · rintro ⟨_, r, hr⟩
    have hr_lt : r + r < 2 * k + 1 := hr ▸ Nat.mod_lt (m + 1) (by omega)
    let q := (m + 1) / (2 * k + 1)
    refine ⟨q * (k + 1) + r, ?_, ?_⟩
    · simp only [isLinkR, decide_eq_false_iff_not, Nat.add_comm (q * (k + 1)),
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : r < k + 1)]; omega
    · have hp := prefixVertices_isLinkR_add k q (by omega : 1 ≤ r) (by omega : r ≤ k)
      have hdm := Nat.div_add_mod' (m + 1) (2 * k + 1); rw [hr] at hdm
      change q * (2 * k + 1) + (r + r) = m + 1 at hdm; omega
private lemma hasZAt_isLinkL_eq (k m : ℕ) : hasZAt (isLinkL k) m ↔ hasZAt (isLinkR k) (m + 1) := by
  simp only [hasZAt]; constructor
  · rintro ⟨l, hl, rfl⟩; exact ⟨l + 1, hl, (prefixVertices_isLinkL k l).symm⟩
  · rintro ⟨_ | l, hl, hp⟩; · simp [isLinkR] at hl
    · exact ⟨l, hl, by have := prefixVertices_isLinkL k l; omega⟩
private lemma slotFactor_mul_R_L (k m : ℕ)
    [DecidablePred (hasZAt (isLinkR k))] [DecidablePred (hasZAt (isLinkL k))] :
    slotFactor (decide (hasZAt (isLinkR k) m)) * slotFactor (decide (hasZAt (isLinkL k) m)) =
      if (2 * k + 1) ∣ (m + 1) then mk 1 * mk 1 else (1 + X) * mk 1 * mk 1 := by
  have hL_iff : hasZAt (isLinkL k) m ↔ Odd ((m + 1) % (2 * k + 1)) := by
    rw [hasZAt_isLinkL_eq, hasZAt_isLinkR_iff]
    have hlt := Nat.mod_lt (m + 1) (by omega : 0 < 2 * k + 1)
    have hdm := (Nat.div_add_mod (m + 1) (2 * k + 1)).symm
    by_cases heq : (m + 1) % (2 * k + 1) + 1 = 2 * k + 1
    · rw [show m + 1 + 1 = (2 * k + 1) * ((m + 1) / (2 * k + 1) + 1) by nlinarith,
        Nat.mul_mod_right]; exact ⟨fun ⟨hne, _⟩ ↦ absurd rfl hne, fun ⟨r, hr⟩ ↦ by omega⟩
    · rw [show m + 1 + 1 = ((m + 1) % (2 * k + 1) + 1) + (2 * k + 1) * ((m + 1) / (2 * k + 1)) by
          nlinarith, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega), Nat.even_add_one,
        Nat.not_even_iff_odd]; exact ⟨fun ⟨_, ho⟩ ↦ ho, fun ho ↦ ⟨by omega, ho⟩⟩
  by_cases hdvd : (2 * k + 1) ∣ (m + 1)
  · have hmod := Nat.mod_eq_zero_of_dvd hdvd
    have hR : ¬ hasZAt (isLinkR k) m := by rw [hasZAt_isLinkR_iff]; simp [hmod]
    have hL : ¬ hasZAt (isLinkL k) m := by rw [hL_iff]; simp [hmod]
    simp [hdvd, hR, hL, slotFactor]
  · have hmod : (m + 1) % (2 * k + 1) ≠ 0 := fun h0 ↦ hdvd (Nat.dvd_of_mod_eq_zero h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdvd]
    rcases Nat.even_or_odd ((m + 1) % (2 * k + 1)) with hev | hodd
    · simp [(hasZAt_isLinkR_iff k m).mpr ⟨hmod, hev⟩,
        hL_iff.not.mpr (Nat.not_odd_iff_even.mpr hev), slotFactor]
    · simp only [(hasZAt_isLinkR_iff k m).not.mpr fun ⟨_, hev⟩ ↦
          Nat.not_even_iff_odd.mpr hodd hev, hL_iff.mpr hodd, decide_false, decide_true,
        slotFactor, Bool.false_eq_true, ↓reduceIte]; ring

private noncomputable def uInvPow (m e : ℕ) : ℤ⟦X⟧ :=
  (((oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ e : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
private lemma one_sub_mul_uInv (m : ℕ) :
    (1 - X ^ (m + 1) : ℤ⟦X⟧) * (((oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) =
      1 := by
  rw [← PowerSeries.val_oneSubXPowUnit (R := ℤ) (m + 1) m.succ_ne_zero, ← Units.val_mul,
    mul_inv_cancel, Units.val_one]
private lemma expand_slot_pair (m : ℕ) {b : Prop} [Decidable b] :
    expand (m + 1) m.succ_ne_zero (if b then mk 1 * mk 1 else (1 + X) * mk 1 * mk 1 : ℤ⟦X⟧) =
      uInvPow m (if b then 2 else 3) * if b then 1 else 1 - X ^ (2 * (m + 1)) := by
  let u : ℤ⟦X⟧ := (((oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  split_ifs with hb
  · rw [uInvPow, mul_one, map_mul, ← PowerSeries.val_inv_oneSubXPowUnit (R := ℤ) (m + 1),
      Units.val_pow_eq_pow_val, sq]
  · rw [uInvPow, map_mul, map_mul, map_add, map_one, expand_X,
      ← PowerSeries.val_inv_oneSubXPowUnit (R := ℤ) (m + 1), Units.val_pow_eq_pow_val,
      mul_comm 2 (m + 1), pow_mul]
    calc (1 + X ^ (m + 1)) * u * u = u ^ 2 * (((1 - X ^ (m + 1)) * u) * (1 + X ^ (m + 1))) := by
          rw [show (1 - X ^ (m + 1)) * u = 1 from one_sub_mul_uInv m, one_mul]; ring
      _ = u ^ 3 * (1 - (X ^ (m + 1)) ^ 2) := by ring
private lemma uInvPow_three_mul_one_sub (m : ℕ) :
    uInvPow m 3 * (1 - X ^ (m + 1)) = uInvPow m 2 := by
  let u : ℤ⟦X⟧ := (((oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
  simp only [uInvPow, Units.val_pow_eq_pow_val]
  calc u ^ 3 * (1 - X ^ (m + 1)) = u ^ 2 * ((1 - X ^ (m + 1)) * u) := by ring
    _ = u ^ 2 := by rw [show (1 - X ^ (m + 1)) * u = 1 from one_sub_mul_uInv m, mul_one]
private lemma dvd_odd_iff_mod_four_k_add_two (k s : ℕ) (hodd : ¬ Even s) :
    (2 * k + 1) ∣ s ↔ s % (4 * k + 2) = 2 * k + 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq_odd : Odd q := by
      by_contra hnq; exact hodd (even_iff_two_dvd.mpr
        (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnq)) _))
    obtain ⟨j, rfl⟩ := hq_odd
    rw [show (2 * k + 1) * (2 * j + 1) = (4 * k + 2) * j + (2 * k + 1) by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 4 * k + 2)]
  · intro hmod; have hdm := Nat.div_add_mod s (4 * k + 2); rw [hmod] at hdm
    exact ⟨2 * (s / (4 * k + 2)) + 1, by nlinarith⟩

/-- Combinatorial Andrews--Paule identity: for every $k, n \in \mathbb{N}$, the cardinality
$r_k(n)$ of `BrokenDiamondPartition k n` equals the sequence-weighted colored partition count
`Combinatorics.weightedPartitionCount (brokenDiamondExponent k) n`. -/
theorem brokenDiamondCount_eq_weightedPartitionCount (k n : ℕ) :
    brokenDiamondCount k n = Combinatorics.weightedPartitionCount (brokenDiamondExponent k) n := by
  classical
  apply Nat.cast_injective (R := ℤ)
  have hconv : (brokenDiamondCount k n : ℤ) =
      coeff n (∏ m ∈ Finset.range n,
        expand (m + 1) m.succ_ne_zero
          (slotFactor (decide (hasZAt (isLinkR k) m)) *
            slotFactor (decide (hasZAt (isLinkL k) m)))) := by
    simp_rw [map_mul, Finset.prod_mul_distrib]
    rw [brokenDiamondCount_def, Fintype.card_congr (BrokenDiamondPartition.equivSigma k n),
      Fintype.card_sigma, Nat.cast_sum, coeff_mul,
      Fin.sum_univ_eq_sum_range (fun i ↦
        (Fintype.card (RightElongatedDiamond k i × LeftBrokenDiamond k (n - i)) : ℤ))]
    refine Finset.sum_nbij' (fun i ↦ (i, n - i)) Prod.fst ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_antidiagonal]; omega
    · intro ij hij; rw [Finset.mem_antidiagonal] at hij; rw [Finset.mem_range]; omega
    · intro _ _; rfl
    · intro ij hij; rw [Finset.mem_antidiagonal] at hij; exact Prod.ext rfl (by dsimp; omega)
    · intro i hi; rw [Finset.mem_range] at hi
      rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_congr (rightEquivLinkChain k i),
        Fintype.card_congr (leftEquivLinkChain k (n - i)),
        card_linkChain_eq_coeff_prod (isLinkR k) (by omega : i ≤ n),
        card_linkChain_eq_coeff_prod (isLinkL k) (by omega : n - i ≤ n)]
  simp_rw [slotFactor_mul_R_L, expand_slot_pair, Finset.prod_mul_distrib] at hconv; rw [hconv]
  let A : ℤ⟦X⟧ := ∏ m ∈ Finset.range n, uInvPow m (if (2 * k + 1) ∣ (m + 1) then 2 else 3)
  let Sbig := (Finset.range n).filter (fun m ↦ ¬ (2 * k + 1) ∣ (m + 1))
  let Ssmall := (Finset.range n).filter (fun m ↦ ¬ (2 * k + 1) ∣ (m + 1) ∧ 2 * (m + 1) ≤ n)
  have hprod_if : (∏ m ∈ Finset.range n,
      if (2 * k + 1) ∣ (m + 1) then (1 : ℤ⟦X⟧) else 1 - X ^ (2 * (m + 1))) =
      ∏ m ∈ Sbig, (1 - X ^ (2 * (m + 1)) : ℤ⟦X⟧) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
      (fun m ↦ ¬ (2 * k + 1) ∣ (m + 1)),
      Finset.prod_eq_one fun m hm ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (not_not.mp (Finset.mem_filter.mp hm).2) h, mul_one]
    exact Finset.prod_congr rfl fun m hm ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hm).2
  change coeff n (A * _) = _; rw [hprod_if]
  have hsub : Ssmall ⊆ Sbig := fun m hm ↦ by
    dsimp only [Sbig, Ssmall] at hm ⊢; rw [Finset.mem_filter] at hm ⊢; exact ⟨hm.1, hm.2.1⟩
  have htrunc : coeff n (A * ∏ m ∈ Sbig, (1 - X ^ (2 * (m + 1)) : ℤ⟦X⟧)) =
      coeff n (A * ∏ m ∈ Ssmall, (1 - X ^ (2 * (m + 1)) : ℤ⟦X⟧)) := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ij hij ↦ congrArg (coeff ij.1 A * ·) ?_
    refine PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one hsub fun m hm ↦ ?_
    have hm_sd := Finset.mem_sdiff.mp hm; have hm1 := Finset.mem_filter.mp hm_sd.1
    have hgt : ¬ 2 * (m + 1) ≤ n := fun hle ↦ hm_sd.2 (Finset.mem_filter.mpr ⟨hm1.1, hm1.2, hle⟩)
    rw [show (1 - X ^ (2 * (m + 1)) : ℤ⟦X⟧) - 1 = -(X ^ (2 * (m + 1))) by ring, dvd_neg]
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by have := Finset.mem_antidiagonal.mp hij; omega)
  rw [htrunc]
  have hbij_even : (∏ m ∈ Ssmall, (1 - X ^ (2 * (m + 1)) : ℤ⟦X⟧)) =
      ∏ e ∈ Finset.range n,
        if Even (e + 1) ∧ ¬ (2 * k + 1) ∣ (e + 1) then (1 - X ^ (e + 1) : ℤ⟦X⟧) else 1 := by
    rw [← Finset.prod_filter (fun e ↦ Even (e + 1) ∧ ¬ (2 * k + 1) ∣ (e + 1))]
    have hcop : Nat.Coprime (2 * k + 1) 2 := Nat.coprime_two_right.mpr (odd_two_mul_add_one k)
    refine Finset.prod_nbij' (fun m ↦ 2 * m + 1) (fun e ↦ (e - 1) / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm; dsimp only [Ssmall] at hm; rw [Finset.mem_filter, Finset.mem_range] at hm ⊢
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
      exact ⟨by omega, even_two_mul _, fun hd ↦ hm.2.1 (hcop.dvd_of_dvd_mul_left hd)⟩
    · intro e he; dsimp only [Ssmall]; rw [Finset.mem_filter, Finset.mem_range] at he ⊢
      obtain ⟨s, hs⟩ := he.2.1; have h2 : (e - 1) / 2 + 1 = s := by omega
      refine ⟨by omega, fun hd ↦ he.2.2 ?_, by omega⟩
      rw [hs, ← two_mul, ← h2]; exact dvd_mul_of_dvd_right hd 2
    · intro m _; omega
    · intro e he; rw [Finset.mem_filter] at he; obtain ⟨s, _⟩ := he.2.1; omega
    · intro m _; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
  rw [hbij_even]
  have hmerge : A * (∏ e ∈ Finset.range n,
      if Even (e + 1) ∧ ¬ (2 * k + 1) ∣ (e + 1) then (1 - X ^ (e + 1) : ℤ⟦X⟧) else 1) =
      ∏ m ∈ Finset.range n, uInvPow m (brokenDiamondExponent k (m + 1)) := by
    dsimp only [A]; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [brokenDiamondExponent_apply]
    by_cases hev : Even (m + 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hev) h]
      by_cases hdvd : (2 * k + 1) ∣ (m + 1)
      · simp [hev, hdvd]
      · simp only [hev, hdvd, not_false_eq_true, and_self, ↓reduceIte]
        exact uInvPow_three_mul_one_sub m
    · simp only [hev, false_and, ↓reduceIte, mul_one, false_or,
        dvd_odd_iff_mod_four_k_add_two k (m + 1) hev]
  rw [hmerge]; dsimp only [uInvPow]
  rw [← PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ)
    (brokenDiamondExponent k) le_rfl, PowerSeries.coeff_weightedPartitionSeries]

/-- Generating-series equivalence over any semiring `R`: `brokenDiamondSeries R k` coincides with
`PowerSeries.weightedPartitionSeries R (brokenDiamondExponent k)`. -/
theorem brokenDiamondSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    brokenDiamondSeries R k = PowerSeries.weightedPartitionSeries R (brokenDiamondExponent k) := by
  ext n; simp [brokenDiamondCount_eq_weightedPartitionCount]

/-- Andrews--Paule infinite-product theorem: over any field `K` of characteristic zero, the
generating series $\sum_{n=0}^{\infty} r_k(n)\, X^n$ of `k`-broken diamond partitions equals
$\prod_{n=1}^{\infty} (1 - X^n)^{-a_n}$ with $a_n = \mathrm{brokenDiamondExponent}\; k\; n$. -/
theorem brokenDiamondSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    brokenDiamondSeries K k = qProdSeries (fun n ↦ (brokenDiamondExponent k n : K)) := by
  rw [brokenDiamondSeries_eq_weightedPartitionSeries K k,
    PowerSeries.weightedPartitionSeries_eq_plethysticExp, qProdSeries_def, qLogSeries_def]

/-- For $k = 1$ and $n = 1$, there are $r_1(1) = 3$ broken diamond partitions of $1$. -/
@[simp] theorem brokenDiamondCount_one_one : brokenDiamondCount 1 1 = 3 := by
  rw [brokenDiamondCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_one]
  decide

/-- For $k = 1$ and $n = 2$, there are $r_1(2) = 8$ broken diamond partitions of $2$. -/
@[simp] theorem brokenDiamondCount_one_two : brokenDiamondCount 1 2 = 8 := by
  rw [brokenDiamondCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_two]
  decide

/-- Explicit enumeration of `BrokenDiamondPartition 1 1` into its three distinct poset
configurations. -/
theorem exists_three_brokenDiamondPartition_one_one :
    ∃ p₁ p₂ p₃ : BrokenDiamondPartition 1 1,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
        (Finset.univ : Finset (BrokenDiamondPartition 1 1)) = {p₁, p₂, p₃} := by
  let p₁ : BrokenDiamondPartition 1 1 :=
    ⟨Finsupp.single 0 1, Finsupp.single 0 1, 0, 0, fun _ _ ↦ rfl, fun _ ↦ by simp,
      fun _ _ ↦ rfl, fun _ ↦ by simp, by simp [elongatedChainWeight_def, brokenChainWeight_def]⟩
  let p₂ : BrokenDiamondPartition 1 1 :=
    ⟨0, 0, Finsupp.single 0 1, 0, fun _ _ ↦ rfl, fun _ ↦ by simp,
      fun l hl ↦ Finsupp.single_eq_of_ne (fun h : l = 0 ↦ by subst h; norm_num at hl),
      fun _ ↦ by simp, by simp [elongatedChainWeight_def, brokenChainWeight_def]⟩
  let p₃ : BrokenDiamondPartition 1 1 :=
    ⟨0, 0, 0, Finsupp.single 0 1, fun _ _ ↦ rfl, fun _ ↦ by simp,
      fun l hl ↦ (Finsupp.single_eq_of_ne (fun h : l = 0 ↦ by subst h; norm_num at hl)).symm,
      fun _ ↦ by simp, by simp [elongatedChainWeight_def, brokenChainWeight_def]⟩
  have h12 : p₁ ≠ p₂ := fun h ↦ by simpa [p₁, p₂] using congrArg (·.rightTop 0) h
  have h13 : p₁ ≠ p₃ := fun h ↦ by simpa [p₁, p₃] using congrArg (·.rightTop 0) h
  have h23 : p₂ ≠ p₃ := fun h ↦ by simpa [p₂, p₃] using congrArg (·.leftTop 0) h
  refine ⟨p₁, p₂, p₃, h12, h13, h23, (Finset.eq_univ_of_card _ ?_).symm⟩
  rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton,
    ← brokenDiamondCount_def, brokenDiamondCount_one_one]
end AndrewsPauleProof
end Papers.arxiv_2501_18744
