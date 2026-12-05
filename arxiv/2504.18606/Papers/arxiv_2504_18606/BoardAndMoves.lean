module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryohei Miyadera, Hikaru Manabe,
   Unchon Lee, "A Variant of Game of Sliding Coins", arXiv:2504.18606 (v1),
   https://arxiv.org/abs/2504.18606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ImpartialGame.Grundy
public import PaperLib.Combinatorics.ImpartialGame.ChocolateBar

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Nat.Bitwise

/-!
# Board Models, Coordinate Isomorphism, and Two-Direction Sum for Sliding Coins

This module formalizes the physical board models, unified coordinate representation, explicit
digraph isomorphisms, four-coin two-direction disjunctive sum, and combinatorial game theory
bridges for the sliding-and-pushing coins game of Miyadera, Manabe, and Lee (`arXiv:2504.18606v1`):

1. **Induced subdigraph Grundy invariance and base-2 Nim-sum identity**:
   - `Papers.arxiv_2504_18606.Induce.grundy_eq`: on any forward-closed vertex subset `S` of a
     well-founded out-locally finite game digraph `G`, the Grundy value in `G.induce S` agrees
     with that in `G`.
   - `Papers.arxiv_2504_18606.nat_xor_eq_sum_mod_two_pow`: bitwise exclusive-or of binary
     expansions `∑ i ∈ Finset.range (n + 1), x i * 2 ^ i` and
     `∑ i ∈ Finset.range (n + 1), y i * 2 ^ i` with digits `x i, y i < 2` equals
     `∑ i ∈ Finset.range (n + 1), ((x i + y i) % 2) * 2 ^ i`.
2. **Physical left-strap sliding coins game**:
   - `Papers.arxiv_2504_18606.slidingCoinBoardSet` (`{S : Finset ℕ | S.card ≤ 2}`) and
     `Papers.arxiv_2504_18606.slidingCoinBoardDigraph` on `Finset ℕ`, encoding all legal
     single-coin and two-coin leftward slides, pushing moves, and over-the-edge removals while
     forbidding jumping the right coin over the left coin
     (`Papers.arxiv_2504_18606.slidingCoinBoardDigraph_not_adj_jump`,
     `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_adj_swap_iff`);
   - forward-closure, reverse-move well-foundedness, out-local finiteness, sink characterization
     (`∅`), and the fact that every nonempty board is an N-position.
3. **Unified coordinate model and explicit digraph isomorphism**:
   - `Papers.arxiv_2504_18606.slidingCoinValidSet` (`{p : ℕ × ℕ | p = (0, 0) ∨ p.1 < p.2}`) and
     `Papers.arxiv_2504_18606.slidingCoinCoordDigraph` on `ℕ × ℕ`, where `0` encodes a coin pushed
     off the board and `k + 1` encodes board square `k`;
   - computable conversions `Papers.arxiv_2504_18606.slidingCoinBoardToCoord` and
     `Papers.arxiv_2504_18606.slidingCoinCoordToBoard`, assembling into the computable isomorphism
     `Papers.arxiv_2504_18606.slidingCoinBoardValidIsoCoord`, with Grundy transfer
     `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_coord`.
4. **Right-directed strap and four-coin two-direction disjunctive sum**:
   - `Papers.arxiv_2504_18606.rightSlidingCoinBoardSet`
     (`{S : Finset ℤ | S.card ≤ 2 ∧ ∀ z ∈ S, z ≤ 0}`) and
     `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph` on `Finset ℤ`, together with the mirror
     isomorphism `Papers.arxiv_2504_18606.rightSlidingCoinBoardValidIsoLeft` via
     `z ↦ (-z).natAbs`;
   - `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph` as the disjunctive sum
     (`Digraph.cartSum`) of the induced left-strap and right-strap game digraphs, with
     well-foundedness, out-local finiteness, Grundy XOR formula
     `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_xor`, P-position equality
     criterion `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff`, and
     concrete non-terminal P-position witnesses.

## Main declarations

- `Papers.arxiv_2504_18606.Induce.grundy_eq`, `Papers.arxiv_2504_18606.nat_xor_eq_sum_mod_two_pow`
- `Papers.arxiv_2504_18606.slidingCoinBoardSet`, `Papers.arxiv_2504_18606.slidingCoinBoardDigraph`,
  `Papers.arxiv_2504_18606.slidingCoinBoardSet_mem_of_adj`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_wellFounded_flip`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isOutLocallyFinite`,
  `Papers.arxiv_2504_18606.slidingCoinBoardSet_isSink_iff_empty`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_not_adj_jump`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isNPosition_of_nonempty`
- `Papers.arxiv_2504_18606.slidingCoinValidSet`, `Papers.arxiv_2504_18606.slidingCoinCoordDigraph`,
  `Papers.arxiv_2504_18606.slidingCoinValidSet_mem_of_adj`,
  `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_wellFounded_flip`,
  `Papers.arxiv_2504_18606.slidingCoinCoordDigraph_isOutLocallyFinite`,
  `Papers.arxiv_2504_18606.slidingCoinValidSet_isSink_iff`
- `Papers.arxiv_2504_18606.slidingCoinBoardToCoord`,
  `Papers.arxiv_2504_18606.slidingCoinCoordToBoard`,
  `Papers.arxiv_2504_18606.slidingCoinBoardValidIsoCoord`,
  `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_coord`
- `Papers.arxiv_2504_18606.rightSlidingCoinBoardSet`,
  `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph`,
  `Papers.arxiv_2504_18606.rightSlidingCoinBoardValidIsoLeft`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_wellFounded_flip`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isOutLocallyFinite`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_xor`,
  `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff`

## Source correspondence

- `variantofslide.tex`:
  - `\label{definitionofstrap}` (`\label{twocoin1}`, `\label{twocoin2}`, `\label{twocoin3}`,
    `\label{twocoin4}`, `\label{twocoin5a}`, `\label{twocoin5}`):
    `Papers.arxiv_2504_18606.slidingCoinBoardSet`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph`,
    `Papers.arxiv_2504_18606.slidingCoinBoardSet_mem_of_adj`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_wellFounded_flip`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isOutLocallyFinite`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isSink_empty`,
    `Papers.arxiv_2504_18606.slidingCoinBoardSet_isSink_iff_empty`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_not_adj_jump`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_adj_swap_iff`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_isNPosition_of_nonempty`,
    `Papers.arxiv_2504_18606.slidingCoinValidSet`,
    `Papers.arxiv_2504_18606.slidingCoinCoordDigraph`,
    `Papers.arxiv_2504_18606.slidingCoinBoardToCoord`,
    `Papers.arxiv_2504_18606.slidingCoinCoordToBoard`,
    `Papers.arxiv_2504_18606.slidingCoinBoardValidIsoCoord`,
    `Papers.arxiv_2504_18606.slidingCoinBoardDigraph_grundy_eq_coord`.
  - `\label{definitionofstrap2}` (`\label{twodirectiongame}`):
    `Papers.arxiv_2504_18606.rightSlidingCoinBoardSet`,
    `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph`,
    `Papers.arxiv_2504_18606.rightSlidingCoinToLeft`,
    `Papers.arxiv_2504_18606.leftSlidingCoinToRight`,
    `Papers.arxiv_2504_18606.rightSlidingCoinBoardValidIsoLeft`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_wellFounded_flip`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isOutLocallyFinite`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_grundy_eq_xor`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_isPPosition_iff`,
    `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph_nonvacuity_witness`.
  - `\label{definitionfonimsum11}`: `Papers.arxiv_2504_18606.nat_xor_eq_sum_mod_two_pow`
    (connecting binary digit addition modulo `2` with `Nat.xor`).
  - `\label{NPpositions}`: `Digraph.IsPPosition` and `Digraph.IsNPosition` (from
    `PaperLib.Combinatorics.ImpartialGame.Remoteness`), together with
    `Digraph.Induce.isPPosition_iff` and `Digraph.Induce.isNPosition_iff` (from
    `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`).
  - `\label{sumofgames}`: `Digraph.cartSum` (from
    `PaperLib.Combinatorics.ImpartialGame.Grundy`).
  - `\label{defofmove}`: `Digraph.outNeighborSet` (from `TauCeti.Combinatorics.Digraph.Basic`).
  - `\label{defofmexgrundy}`: `Finset.mex`, `Nat.mex`, and `Digraph.grundy` (from
    `PaperLib.Combinatorics.ImpartialGame.Grundy`), together with
    `Papers.arxiv_2504_18606.Induce.grundy_eq`.
  - `\label{theoremofsumg}`: `Digraph.grundy_eq_zero_iff_isPPosition`, `Digraph.grundy_cartSum`,
    and `Digraph.isPPosition_cartSum_iff` (from `PaperLib.Combinatorics.ImpartialGame.Grundy`).
-/

@[expose] public section

open Function Relation Set

namespace Papers.arxiv_2504_18606

open Digraph

/-! ### 1. Combinatorial game theory bridges and base-2 Nim-sum identity -/

section GameBridges

/-- On a forward-closed vertex subset `S` (`s ∈ S → G.Adj s t → t ∈ S`) of a well-founded
out-locally finite game digraph `G`, the Grundy value of any vertex `x : S` in `G.induce S` equals
the Grundy value of `x.1` in `G`. -/
theorem Induce.grundy_eq {V : Type*} {G : Digraph V} (hwf : WellFounded (flip G.Adj))
    (hfin : G.IsOutLocallyFinite) {S : Set V}
    (hS : ∀ ⦃s t : V⦄, s ∈ S → G.Adj s t → t ∈ S)
    (hwfS : WellFounded (flip (G.induce S).Adj))
    (hfinS : (G.induce S).IsOutLocallyFinite) (x : S) :
    (G.induce S).grundy hwfS hfinS x = G.grundy hwf hfin x.1 := by
  induction x using hwfS.induction with
  | h x ih =>
    refine grundy_eq_iff.mpr ⟨fun y hxy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [ih y hxy]
      exact grundy_ne_of_adj (induce_adj.mp hxy)
    · obtain ⟨t, hxt, ht⟩ := exists_adj_grundy_eq hb
      have htS : t ∈ S := hS x.2 hxt
      exact ⟨⟨t, htS⟩, induce_adj.mpr hxt, (ih ⟨t, htS⟩ (induce_adj.mpr hxt)).trans ht⟩

private lemma sum_two_pow_lt (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2) :
    ∑ i ∈ Finset.range m, f i * 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range m, f i * 2 ^ i < 2 ^ m :=
      ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hfm : f m ≤ 1 := Nat.lt_succ_iff.mp (hf m (Nat.lt_succ_self m))
    have hmul : f m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hfm
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    omega

private lemma div_two_pow_mod_two_sum (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2) (k : ℕ) :
    ((∑ i ∈ Finset.range m, f i * 2 ^ i) / 2 ^ k) % 2 = if k < m then f k else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S := ∑ i ∈ Finset.range m, f i * 2 ^ i
    have hSlt : S < 2 ^ m := sum_two_pow_lt m f fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)
    have hfm : f m < 2 := hf m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ]
    change ((S + f m * 2 ^ m) / 2 ^ k) % 2 = if k < m + 1 then f k else 0
    rcases lt_trichotomy k m with hkm | rfl | hmk
    · have hpow : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hkm.le]
      have heven : (f m * 2 ^ (m - k)) % 2 = 0 := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hkm)
        rw [hd, Nat.pow_succ, ← Nat.mul_assoc]
        exact Nat.mul_mod_left _ 2
      have hdiv : (S + f m * 2 ^ m) / 2 ^ k = S / 2 ^ k + f m * 2 ^ (m - k) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (f m) (2 ^ k), Nat.mul_assoc]
        exact Nat.add_mul_div_left S (f m * 2 ^ (m - k)) (Nat.two_pow_pos k)
      rw [hdiv, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod,
        ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)), ite_eq_left hkm,
        ite_eq_left (Nat.lt_succ_of_lt hkm)]
    · have hdiv : (S + f k * 2 ^ k) / 2 ^ k = f k := by
        rw [Nat.mul_comm (f k) (2 ^ k), Nat.add_mul_div_left S (f k) (Nat.two_pow_pos k),
          Nat.div_eq_of_lt hSlt, Nat.zero_add]
      rw [hdiv, ite_eq_left (Nat.lt_succ_self k), Nat.mod_eq_of_lt hfm]
    · have htot : S + f m * 2 ^ m < 2 ^ k := by
        have h1 : S + f m * 2 ^ m < 2 ^ (m + 1) := by
          simpa only [Finset.sum_range_succ] using sum_two_pow_lt (m + 1) f hf
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hmk)
      rw [Nat.div_eq_of_lt htot, Nat.zero_mod, ite_eq_right (by omega)]

private lemma testBit_sum_two_pow (m : ℕ) (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2) (k : ℕ) :
    (∑ i ∈ Finset.range m, f i * 2 ^ i).testBit k = decide (k < m ∧ f k = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  set q := (∑ i ∈ Finset.range m, f i * 2 ^ i) / 2 ^ k
  have h1 : (1 &&& q) = q % 2 := (Nat.and_comm 1 q).trans (Nat.and_one_is_mod q)
  refine Bool.eq_iff_iff.mpr ?_
  rw [bne_iff_ne, decide_eq_true_eq, h1, div_two_pow_mod_two_sum m f hf k]
  by_cases hkm : k < m
  · have hfk : f k < 2 := hf k hkm
    rw [ite_eq_left hkm]
    omega
  · rw [ite_eq_right hkm]
    simp [hkm]

/-- **Base-2 Nim-Sum Identity.** For binary digit sequences `x, y : ℕ → ℕ` with `x i < 2` and
`y i < 2` for all `i ≤ n`, the bitwise exclusive-or of `∑ i ∈ Finset.range (n + 1), x i * 2 ^ i`
and `∑ i ∈ Finset.range (n + 1), y i * 2 ^ i` equals the binary expansion whose `i`-th digit is
`(x i + y i) % 2`. -/
theorem nat_xor_eq_sum_mod_two_pow (n : ℕ) (x y : ℕ → ℕ)
    (hx : ∀ i ≤ n, x i < 2) (hy : ∀ i ≤ n, y i < 2) :
    (∑ i ∈ Finset.range (n + 1), x i * 2 ^ i) ^^^
        (∑ i ∈ Finset.range (n + 1), y i * 2 ^ i) =
      ∑ i ∈ Finset.range (n + 1), ((x i + y i) % 2) * 2 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor,
    testBit_sum_two_pow (n + 1) x (fun i hi ↦ hx i (Nat.lt_succ_iff.mp hi)) k,
    testBit_sum_two_pow (n + 1) y (fun i hi ↦ hy i (Nat.lt_succ_iff.mp hi)) k,
    testBit_sum_two_pow (n + 1) (fun i ↦ (x i + y i) % 2) (fun i _ ↦ Nat.mod_lt _ (by omega)) k]
  by_cases hk : k < n + 1
  · have hxk : x k < 2 := hx k (Nat.lt_succ_iff.mp hk)
    have hyk : y k < 2 := hy k (Nat.lt_succ_iff.mp hk)
    rcases (by omega : x k = 0 ∨ x k = 1) with h | h <;>
      rcases (by omega : y k = 0 ∨ y k = 1) with g | g <;>
      simp [hk, h, g]
  · simp [hk]

end GameBridges

/-! ### 2. Physical left-strap sliding coins game -/

section LeftStrapBoard

/-- The set of valid board configurations on the left-directed semi-infinite linear strap: finite
sets `S : Finset ℕ` of at most two occupied square indices (`S.card ≤ 2`), where squares are
numbered `0, 1, 2, …` and coins pushed past square `0` leave the board. -/
def slidingCoinBoardSet : Set (Finset ℕ) := {S : Finset ℕ | S.card ≤ 2}
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinBoardSet`. -/
lemma slidingCoinBoardSet_def : slidingCoinBoardSet = {S : Finset ℕ | S.card ≤ 2} := rfl
@[simp, grind =] theorem mem_slidingCoinBoardSet_iff {S : Finset ℕ} :
    S ∈ slidingCoinBoardSet ↔ S.card ≤ 2 := .rfl
/-- Every pair `{u, v}` of squares belongs to `slidingCoinBoardSet`. -/
theorem pair_mem_slidingCoinBoardSet (u v : ℕ) : {u, v} ∈ slidingCoinBoardSet :=
  mem_slidingCoinBoardSet_iff.mpr Finset.card_le_two

private lemma eq_empty_or_singleton_or_pair_of_mem_slidingCoinBoardSet {S : Finset ℕ}
    (hS : S ∈ slidingCoinBoardSet) :
    S = ∅ ∨ (∃ v : ℕ, S = {v}) ∨ (∃ u v : ℕ, u < v ∧ S = {u, v}) := by
  have hcard : S.card ≤ 2 := mem_slidingCoinBoardSet_iff.mp hS
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with hc0 | hc1 | hc2
  · exact .inl (Finset.card_eq_zero.mp hc0)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1; exact .inr (.inl ⟨v, rfl⟩)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact .inr (.inr ⟨x, y, hlt, rfl⟩)
    · exact .inr (.inr ⟨y, x, hgt, Finset.pair_comm x y⟩)

/-- Game digraph on `Finset ℕ` for the left-directed sliding-and-pushing coins game:
- from a single coin `{v}`, a player either pushes the coin off the left edge (`∅`) or moves it
  leftward on the board to `{v'}` (`v' < v`);
- from two coins `{u, v}` with `u < v`, a player moves the left coin leftward on the board to
  `{u', v}` (`u' < u`), moves the right coin leftward without passing `u` to `{u, v'}`
  (`u < v' < v`), slides the right coin leftward pushing the left coin so both stop on adjacent
  squares `{u', u' + 1}` (`u' < u`), pushes one coin off the left edge leaving `{v}` or `{0}`, or
  pushes both coins off the left edge leaving `∅`. -/
def slidingCoinBoardDigraph : Digraph (Finset ℕ) where
  Adj S S' :=
    (∃ v : ℕ, S = {v} ∧ (S' = ∅ ∨ ∃ v' < v, S' = {v'})) ∨
      (∃ u v : ℕ, u < v ∧ S = {u, v} ∧
        ((∃ u' < u, S' = {u', v}) ∨ (∃ v', u < v' ∧ v' < v ∧ S' = {u, v'}) ∨
          (∃ u' < u, S' = {u', u' + 1}) ∨ S' = {v} ∨ S' = {0} ∨ S' = ∅))
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinBoardDigraph`. -/
lemma slidingCoinBoardDigraph_def :
    slidingCoinBoardDigraph =
      ⟨fun S S' ↦
        (∃ v : ℕ, S = {v} ∧ (S' = ∅ ∨ ∃ v' < v, S' = {v'})) ∨
          (∃ u v : ℕ, u < v ∧ S = {u, v} ∧
            ((∃ u' < u, S' = {u', v}) ∨ (∃ v', u < v' ∧ v' < v ∧ S' = {u, v'}) ∨
              (∃ u' < u, S' = {u', u' + 1}) ∨ S' = {v} ∨ S' = {0} ∨ S' = ∅))⟩ := rfl
@[simp, grind =] theorem slidingCoinBoardDigraph_adj_iff {S S' : Finset ℕ} :
    slidingCoinBoardDigraph.Adj S S' ↔
      (∃ v : ℕ, S = {v} ∧ (S' = ∅ ∨ ∃ v' < v, S' = {v'})) ∨
        (∃ u v : ℕ, u < v ∧ S = {u, v} ∧
          ((∃ u' < u, S' = {u', v}) ∨ (∃ v', u < v' ∧ v' < v ∧ S' = {u, v'}) ∨
            (∃ u' < u, S' = {u', u' + 1}) ∨ S' = {v} ∨ S' = {0} ∨ S' = ∅)) := .rfl

/-- Every target of a legal move in `slidingCoinBoardDigraph` belongs to `slidingCoinBoardSet`. -/
theorem slidingCoinBoardSet_mem_of_adj {S S' : Finset ℕ}
    (hadj : slidingCoinBoardDigraph.Adj S S') : S' ∈ slidingCoinBoardSet := by
  rw [mem_slidingCoinBoardSet_iff]
  rcases hadj with ⟨v, _, rfl | ⟨v', _, rfl⟩⟩ |
    ⟨u, v, _, _, ⟨u', _, rfl⟩ | ⟨v', _, _, rfl⟩ | ⟨u', _, rfl⟩ | rfl | rfl | rfl⟩ <;>
    first | simp | exact Finset.card_le_two

private lemma sum_succ_lt_of_slidingCoinBoardDigraph_adj {S S' : Finset ℕ}
    (hadj : slidingCoinBoardDigraph.Adj S S') :
    (∑ k ∈ S', (k + 1)) < ∑ k ∈ S, (k + 1) := by
  rcases hadj with ⟨v, rfl, rfl | ⟨v', hv', rfl⟩⟩ |
    ⟨u, v, huv, rfl,
      ⟨u', hu', rfl⟩ | ⟨v', huv', hv'v, rfl⟩ | ⟨u', hu', rfl⟩ | rfl | rfl | rfl⟩
  · simp
  · simp [hv']
  · rw [Finset.sum_pair (by omega), Finset.sum_pair huv.ne]; omega
  · rw [Finset.sum_pair huv'.ne, Finset.sum_pair huv.ne]; omega
  · rw [Finset.sum_pair (by omega), Finset.sum_pair huv.ne]; omega
  · rw [Finset.sum_singleton, Finset.sum_pair huv.ne]; omega
  · rw [Finset.sum_singleton, Finset.sum_pair huv.ne]; omega
  · rw [Finset.sum_empty, Finset.sum_pair huv.ne]; omega

/-- `slidingCoinBoardDigraph` has well-founded reverse adjacency since every legal move strictly
decreases the board potential `∑ k ∈ S, (k + 1)`. -/
theorem slidingCoinBoardDigraph_wellFounded_flip :
    WellFounded (flip slidingCoinBoardDigraph.Adj) :=
  wellFounded_flip_of_measure (f := fun S : Finset ℕ ↦ ∑ k ∈ S, (k + 1)) fun hadj ↦
    sum_succ_lt_of_slidingCoinBoardDigraph_adj hadj

/-- `slidingCoinBoardDigraph` is out-locally finite since every option of `S` is a subset of
`Finset.range (∑ k ∈ S, (k + 1))`. -/
theorem slidingCoinBoardDigraph_isOutLocallyFinite :
    slidingCoinBoardDigraph.IsOutLocallyFinite := by
  intro S
  refine (Finset.range (∑ k ∈ S, (k + 1))).powerset.finite_toSet.subset ?_
  intro S' hadj
  have hlt := sum_succ_lt_of_slidingCoinBoardDigraph_adj hadj
  simp only [Finset.mem_coe, Finset.mem_powerset, Finset.subset_iff, Finset.mem_range]
  intro k hk
  have hle := Finset.single_le_sum (fun x _ ↦ Nat.zero_le (x + 1)) hk
  omega

/-- The empty board `∅` (with both coins removed over the left edge) is a sink of
`slidingCoinBoardDigraph`. -/
theorem slidingCoinBoardDigraph_isSink_empty : slidingCoinBoardDigraph.IsSink ∅ := by
  intro S' hadj
  rcases hadj with ⟨v, h, -⟩ | ⟨u, _, _, h, -⟩
  · exact Finset.notMem_empty v (h ▸ Finset.mem_singleton_self v)
  · exact Finset.notMem_empty u (h ▸ Finset.mem_insert_self u _)

/-- Every nonempty board `S ∈ slidingCoinBoardSet` can move directly to `∅` in one turn by pushing
the remaining coin or coins off the left edge. -/
theorem slidingCoinBoardDigraph_adj_empty_of_nonempty {S : Finset ℕ}
    (hS : S ∈ slidingCoinBoardSet) (hne : S.Nonempty) :
    slidingCoinBoardDigraph.Adj S ∅ := by
  rcases eq_empty_or_singleton_or_pair_of_mem_slidingCoinBoardSet hS with
    rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · exact (Finset.not_nonempty_empty hne).elim
  · exact .inl ⟨v, rfl, .inl rfl⟩
  · exact .inr ⟨u, v, huv, rfl, .inr (.inr (.inr (.inr (.inr rfl))))⟩

/-- Among valid boards `S ∈ slidingCoinBoardSet`, `S` is a sink of `slidingCoinBoardDigraph` if and
only if `S = ∅`. -/
theorem slidingCoinBoardSet_isSink_iff_empty {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinBoardDigraph.IsSink S ↔ S = ∅ := by
  refine ⟨fun hsink ↦ ?_, fun h ↦ h ▸ slidingCoinBoardDigraph_isSink_empty⟩
  by_contra hne
  exact hsink ∅
    (slidingCoinBoardDigraph_adj_empty_of_nonempty hS (Finset.nonempty_iff_ne_empty.mpr hne))

private lemma pair_eq_pair_of_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : ({a, b} : Finset ℕ) = {c, d}) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Finset ℕ) := heq ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset ℕ) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  omega

/-- For `v' < u < v`, moving from `{u, v}` to `{v', u}` is legal in `slidingCoinBoardDigraph` if
and only if `v' + 1 = u` (achieved by sliding the right coin to `u` while pushing the left coin to
`u - 1 = v'`, never by jumping over `u`). -/
theorem slidingCoinBoardDigraph_adj_swap_iff {v' u v : ℕ} (hv' : v' < u) (huv : u < v) :
    slidingCoinBoardDigraph.Adj {u, v} {v', u} ↔ v' + 1 = u := by
  constructor
  · intro hadj
    have hc2 : ({v', u} : Finset ℕ).card = 2 := Finset.card_pair hv'.ne
    rcases hadj with ⟨w, hw, -⟩ | ⟨u₀, v₀, hu₀v₀, heq₀, hcases⟩
    · have hc1 : ({u, v} : Finset ℕ).card = 1 := by rw [hw, Finset.card_singleton]
      have hc2' : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair huv.ne
      omega
    · obtain ⟨rfl, rfl⟩ := pair_eq_pair_of_lt huv hu₀v₀ heq₀
      rcases hcases with ⟨u', hu', h1⟩ | ⟨v'', huv'', hv''v, h2⟩ | ⟨u', hu', h3⟩ | h4 | h5 | h6
      · obtain ⟨_, hvu⟩ := pair_eq_pair_of_lt hv' (lt_trans hu' huv) h1
        omega
      · obtain ⟨hvu, _⟩ := pair_eq_pair_of_lt hv' huv'' h2
        omega
      · obtain ⟨rfl, rfl⟩ := pair_eq_pair_of_lt hv' (Nat.lt_succ_self u') h3
        rfl
      · rw [h4, Finset.card_singleton] at hc2; omega
      · rw [h5, Finset.card_singleton] at hc2; omega
      · rw [h6, Finset.card_empty] at hc2; omega
  · intro heq
    subst heq
    exact .inr ⟨v' + 1, v, huv, rfl, .inr (.inr (.inl ⟨v', Nat.lt_succ_self v', rfl⟩))⟩

/-- Jumping the right coin strictly past the left coin without pushing (`{u, v} → {v', u}` with
`v' + 1 < u < v`) is forbidden in `slidingCoinBoardDigraph`. -/
theorem slidingCoinBoardDigraph_not_adj_jump {v' u v : ℕ} (hv' : v' + 1 < u) (huv : u < v) :
    ¬ slidingCoinBoardDigraph.Adj {u, v} {v', u} := by
  rw [slidingCoinBoardDigraph_adj_swap_iff (by omega) huv]
  omega

/-- Every nonempty valid board `S ∈ slidingCoinBoardSet` is an N-position in
`slidingCoinBoardDigraph` (via the one-move push to the terminal empty board `∅`). -/
theorem slidingCoinBoardDigraph_isNPosition_of_nonempty {S : Finset ℕ}
    (hS : S ∈ slidingCoinBoardSet) (hne : S.Nonempty) :
    slidingCoinBoardDigraph.IsNPosition slidingCoinBoardDigraph_wellFounded_flip S :=
  isNPosition_iff.mpr ⟨∅, slidingCoinBoardDigraph_adj_empty_of_nonempty hS hne,
    isPPosition_of_isSink slidingCoinBoardDigraph_isSink_empty⟩

end LeftStrapBoard

/-! ### 3. Coordinate model and explicit digraph isomorphism -/

section CoordinateModel

/-- The valid coordinate set `{p : ℕ × ℕ | p = (0, 0) ∨ p.1 < p.2}`, where `(0, 0)` represents the
empty board, `(0, v + 1)` represents a single coin at square `v`, and `(u + 1, v + 1)` (`u < v`)
represents two coins at squares `u < v`. -/
def slidingCoinValidSet : Set (ℕ × ℕ) := {p : ℕ × ℕ | p = (0, 0) ∨ p.1 < p.2}
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinValidSet`. -/
lemma slidingCoinValidSet_def : slidingCoinValidSet = {p : ℕ × ℕ | p = (0, 0) ∨ p.1 < p.2} := rfl
@[simp, grind =] theorem mem_slidingCoinValidSet_iff {p : ℕ × ℕ} :
    p ∈ slidingCoinValidSet ↔ p = (0, 0) ∨ p.1 < p.2 := .rfl

private lemma eq_zero_or_zero_succ_or_succ_succ_of_mem_slidingCoinValidSet {p : ℕ × ℕ}
    (hp : p ∈ slidingCoinValidSet) :
    p = (0, 0) ∨ (∃ v : ℕ, p = (0, v + 1)) ∨ (∃ u v : ℕ, u < v ∧ p = (u + 1, v + 1)) := by
  rcases p with ⟨a, b⟩
  rcases mem_slidingCoinValidSet_iff.mp hp with heq | hab
  · exact .inl heq
  · rcases a with _ | u
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      exact .inr (.inl ⟨v, rfl⟩)
    · obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
      exact .inr (.inr ⟨u, v, by omega, rfl⟩)

/-- Unified coordinate game digraph on `ℕ × ℕ` for the sliding-and-pushing coins game: from `p`
with `p.1 < p.2`, a player moves to `(0, 0)`, lowers `p.1` to `q.1 < p.1` keeping `q.2 = p.2`,
lowers `p.2` to `q.2` with `p.1 < q.2 < p.2` keeping `q.1 = p.1`, or pushes both coordinates to
adjacent values `(q.1, q.1 + 1)` with `q.1 < p.1`. -/
def slidingCoinCoordDigraph : Digraph (ℕ × ℕ) where
  Adj p q :=
    p.1 < p.2 ∧ (q = (0, 0) ∨ (q.1 < p.1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 ∧ p.1 < q.2 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ q.2 = q.1 + 1))
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinCoordDigraph`. -/
lemma slidingCoinCoordDigraph_def :
    slidingCoinCoordDigraph =
      ⟨fun p q ↦ p.1 < p.2 ∧ (q = (0, 0) ∨ (q.1 < p.1 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ p.1 < q.2 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ q.2 = q.1 + 1))⟩ := rfl
@[simp, grind =] theorem slidingCoinCoordDigraph_adj_iff {p q : ℕ × ℕ} :
    slidingCoinCoordDigraph.Adj p q ↔
      p.1 < p.2 ∧ (q = (0, 0) ∨ (q.1 < p.1 ∧ q.2 = p.2) ∨
        (q.1 = p.1 ∧ p.1 < q.2 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ q.2 = q.1 + 1)) := .rfl

/-- Every target of a legal move in `slidingCoinCoordDigraph` belongs to `slidingCoinValidSet`. -/
theorem slidingCoinValidSet_mem_of_adj {p q : ℕ × ℕ}
    (hadj : slidingCoinCoordDigraph.Adj p q) : q ∈ slidingCoinValidSet := by
  rw [mem_slidingCoinValidSet_iff]
  rcases hadj with ⟨hp, rfl | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨_, h2⟩⟩
  · exact .inl rfl
  · exact .inr (by omega)
  · exact .inr (by omega)
  · exact .inr (by omega)

/-- `slidingCoinCoordDigraph` has well-founded reverse adjacency since every legal move strictly
decreases `p.1 + p.2`. -/
theorem slidingCoinCoordDigraph_wellFounded_flip :
    WellFounded (flip slidingCoinCoordDigraph.Adj) := by
  refine wellFounded_flip_of_measure (f := fun p : ℕ × ℕ ↦ p.1 + p.2) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ ⟨hab, heq | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; dsimp only at hab ⊢; omega
  · dsimp only at hab h1 h2 ⊢; omega
  · dsimp only at hab h1 h2 h3 ⊢; omega
  · dsimp only at hab h1 h2 ⊢; omega

/-- `slidingCoinCoordDigraph` is out-locally finite since every option of `p` lies in
`Finset.Iic p.1 ×ˢ Finset.Iic p.2`. -/
theorem slidingCoinCoordDigraph_isOutLocallyFinite :
    slidingCoinCoordDigraph.IsOutLocallyFinite := by
  rintro ⟨a, b⟩
  refine (Finset.Iic a ×ˢ Finset.Iic b).finite_toSet.subset ?_
  rintro ⟨c, d⟩ ⟨hab, heq | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; simp
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]; dsimp only at h1 h2; omega
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]; dsimp only at h1 h3; omega
  · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]; dsimp only at hab h1 h2; omega

/-- `(0, 0)` is a terminal sink of `slidingCoinCoordDigraph`. -/
theorem slidingCoinCoordDigraph_isSink_zero : slidingCoinCoordDigraph.IsSink (0, 0) :=
  fun _ h ↦ Nat.lt_irrefl 0 h.1

/-- On `slidingCoinValidSet`, a coordinate pair `p` is a sink of `slidingCoinCoordDigraph` if and
only if `p = (0, 0)`. -/
theorem slidingCoinValidSet_isSink_iff {p : ℕ × ℕ} (hp : p ∈ slidingCoinValidSet) :
    slidingCoinCoordDigraph.IsSink p ↔ p = (0, 0) := by
  refine ⟨fun hsink ↦ ?_, fun h ↦ h ▸ slidingCoinCoordDigraph_isSink_zero⟩
  rcases mem_slidingCoinValidSet_iff.mp hp with rfl | hlt
  · rfl
  · exact (hsink (0, 0) ⟨hlt, .inl rfl⟩).elim

/-- Every coordinate pair `p` with `p.1 < p.2` is an N-position of `slidingCoinCoordDigraph` (via
the direct move to `(0, 0)`). -/
theorem slidingCoinCoordDigraph_isNPosition_of_lt {p : ℕ × ℕ} (hp : p.1 < p.2) :
    slidingCoinCoordDigraph.IsNPosition slidingCoinCoordDigraph_wellFounded_flip p :=
  isNPosition_iff.mpr ⟨(0, 0), ⟨hp, .inl rfl⟩,
    isPPosition_of_isSink slidingCoinCoordDigraph_isSink_zero⟩

/-- Computable coordinate encoding of a left-strap board `S : Finset ℕ`: `∅` maps to `(0, 0)`, a
singleton `{v}` maps to `(0, v + 1)`, and any larger set maps to `(S.min' + 1, S.max' + 1)`. -/
def slidingCoinBoardToCoord (S : Finset ℕ) : ℕ × ℕ :=
  if h0 : S = ∅ then (0, 0)
  else if S.card = 1 then (0, S.max' (Finset.nonempty_iff_ne_empty.mpr h0) + 1)
  else (S.min' (Finset.nonempty_iff_ne_empty.mpr h0) + 1,
    S.max' (Finset.nonempty_iff_ne_empty.mpr h0) + 1)
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinBoardToCoord`. -/
lemma slidingCoinBoardToCoord_def (S : Finset ℕ) :
    slidingCoinBoardToCoord S =
      if h0 : S = ∅ then (0, 0)
      else if S.card = 1 then (0, S.max' (Finset.nonempty_iff_ne_empty.mpr h0) + 1)
      else (S.min' (Finset.nonempty_iff_ne_empty.mpr h0) + 1,
        S.max' (Finset.nonempty_iff_ne_empty.mpr h0) + 1) := rfl
@[simp, grind =] theorem slidingCoinBoardToCoord_empty : slidingCoinBoardToCoord ∅ = (0, 0) := rfl
@[simp, grind =] theorem slidingCoinBoardToCoord_singleton (v : ℕ) :
    slidingCoinBoardToCoord {v} = (0, v + 1) := by simp [slidingCoinBoardToCoord_def]
@[simp, grind =] theorem slidingCoinBoardToCoord_pair_of_lt {u v : ℕ} (huv : u < v) :
    slidingCoinBoardToCoord {u, v} = (u + 1, v + 1) := by
  have hne : ({u, v} : Finset ℕ) ≠ ∅ := by simp
  have hc2 : ({u, v} : Finset ℕ).card = 2 := Finset.card_pair huv.ne
  have hmin : ({u, v} : Finset ℕ).min' (Finset.nonempty_iff_ne_empty.mpr hne) = u := by
    refine le_antisymm (Finset.min'_le _ u (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  have hmax : ({u, v} : Finset ℕ).max' (Finset.nonempty_iff_ne_empty.mpr hne) = v := by
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ v (by simp))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; omega
  rw [slidingCoinBoardToCoord_def, dite_eq_right hne, ite_eq_right (by omega), hmin, hmax]

/-- Computable board decoding of a coordinate pair `p : ℕ × ℕ`: `(0, 0)` maps to `∅`, `(0, b)` with
`b ≠ 0` maps to `{b - 1}`, and `(a, b)` with `a ≠ 0` maps to `{a - 1, b - 1}`. -/
def slidingCoinCoordToBoard (p : ℕ × ℕ) : Finset ℕ :=
  if p.1 = 0 then if p.2 = 0 then ∅ else {p.2 - 1} else {p.1 - 1, p.2 - 1}
/-- Definitional unfolding of `Papers.arxiv_2504_18606.slidingCoinCoordToBoard`. -/
lemma slidingCoinCoordToBoard_def (p : ℕ × ℕ) :
    slidingCoinCoordToBoard p =
      if p.1 = 0 then if p.2 = 0 then ∅ else {p.2 - 1} else {p.1 - 1, p.2 - 1} := rfl
@[simp, grind =] theorem slidingCoinCoordToBoard_zero : slidingCoinCoordToBoard (0, 0) = ∅ := rfl
@[simp, grind =] theorem slidingCoinCoordToBoard_zero_succ (v : ℕ) :
    slidingCoinCoordToBoard (0, v + 1) = {v} := rfl
@[simp, grind =] theorem slidingCoinCoordToBoard_succ_succ (u v : ℕ) :
    slidingCoinCoordToBoard (u + 1, v + 1) = {u, v} := rfl

/-- `slidingCoinBoardToCoord` maps every valid board in `slidingCoinBoardSet` into
`slidingCoinValidSet`. -/
theorem slidingCoinBoardToCoord_mem_validSet {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinBoardToCoord S ∈ slidingCoinValidSet := by
  rcases eq_empty_or_singleton_or_pair_of_mem_slidingCoinBoardSet hS with
    rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simp
  · simp
  · simp [huv]

/-- `slidingCoinCoordToBoard` always produces a board in `slidingCoinBoardSet`. -/
theorem slidingCoinCoordToBoard_mem_boardSet (p : ℕ × ℕ) :
    slidingCoinCoordToBoard p ∈ slidingCoinBoardSet := by
  rw [slidingCoinCoordToBoard_def, mem_slidingCoinBoardSet_iff]
  split_ifs <;> first | simp | exact Finset.card_le_two

/-- Left-inverse law on `slidingCoinBoardSet`: decoding `slidingCoinBoardToCoord S` recovers `S`. -/
theorem slidingCoinCoordToBoard_toCoord {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinCoordToBoard (slidingCoinBoardToCoord S) = S := by
  rcases eq_empty_or_singleton_or_pair_of_mem_slidingCoinBoardSet hS with
    rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simp
  · simp
  · simp [huv]

/-- Right-inverse law on `slidingCoinValidSet`: encoding `slidingCoinCoordToBoard p` recovers `p`.
-/
theorem slidingCoinBoardToCoord_toBoard {p : ℕ × ℕ} (hp : p ∈ slidingCoinValidSet) :
    slidingCoinBoardToCoord (slidingCoinCoordToBoard p) = p := by
  rcases eq_zero_or_zero_succ_or_succ_succ_of_mem_slidingCoinValidSet hp with
    rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
  · simp
  · simp
  · simp [huv]

private lemma slidingCoinCoordDigraph_adj_toCoord_iff {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ∈ slidingCoinBoardSet) (hS₂ : S₂ ∈ slidingCoinBoardSet) :
    slidingCoinCoordDigraph.Adj (slidingCoinBoardToCoord S₁) (slidingCoinBoardToCoord S₂) ↔
      slidingCoinBoardDigraph.Adj S₁ S₂ := by
  constructor
  · intro hadj
    have hrec : S₂ = slidingCoinCoordToBoard (slidingCoinBoardToCoord S₂) :=
      (slidingCoinCoordToBoard_toCoord hS₂).symm
    set q := slidingCoinBoardToCoord S₂
    rcases eq_empty_or_singleton_or_pair_of_mem_slidingCoinBoardSet hS₁ with
      rfl | ⟨v, rfl⟩ | ⟨u, v, huv, rfl⟩
    · rw [slidingCoinBoardToCoord_empty] at hadj
      exact (Nat.lt_irrefl 0 hadj.1).elim
    · rw [slidingCoinBoardToCoord_singleton, slidingCoinCoordDigraph_adj_iff] at hadj
      rcases hadj with ⟨_, heq | ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, _⟩⟩
      · rw [hrec, heq, slidingCoinCoordToBoard_zero]
        exact .inl ⟨v, rfl, .inl rfl⟩
      · exact (Nat.not_lt_zero _ h1).elim
      · rcases q with ⟨c, d⟩
        dsimp only at h1 h2 h3; subst h1
        obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [hrec, slidingCoinCoordToBoard_zero_succ]
        exact .inl ⟨v, rfl, .inr ⟨v', by omega, rfl⟩⟩
      · exact (Nat.not_lt_zero _ h1).elim
    · rw [slidingCoinBoardToCoord_pair_of_lt huv, slidingCoinCoordDigraph_adj_iff] at hadj
      rcases q with ⟨c, d⟩
      rcases hadj with ⟨_, heq | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        rw [hrec, slidingCoinCoordToBoard_zero]
        exact .inr ⟨u, v, huv, rfl, .inr (.inr (.inr (.inr (.inr rfl))))⟩
      · dsimp only at h1 h2; subst h2
        rcases c with _ | u'
        · rw [hrec, slidingCoinCoordToBoard_zero_succ]
          exact .inr ⟨u, v, huv, rfl, .inr (.inr (.inr (.inl rfl)))⟩
        · rw [hrec, slidingCoinCoordToBoard_succ_succ]
          exact .inr ⟨u, v, huv, rfl, .inl ⟨u', by omega, rfl⟩⟩
      · dsimp only at h1 h2 h3; subst h1
        obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
        rw [hrec, slidingCoinCoordToBoard_succ_succ]
        exact .inr ⟨u, v, huv, rfl, .inr (.inl ⟨v', by omega, by omega, rfl⟩)⟩
      · dsimp only at h1 h2; subst h2
        rcases c with _ | u'
        · rw [hrec, slidingCoinCoordToBoard_zero_succ]
          exact .inr ⟨u, v, huv, rfl, .inr (.inr (.inr (.inr (.inl rfl))))⟩
        · rw [hrec, slidingCoinCoordToBoard_succ_succ]
          exact .inr ⟨u, v, huv, rfl, .inr (.inr (.inl ⟨u', by omega, rfl⟩))⟩
  · intro hadj
    rcases hadj with ⟨v, rfl, rfl | ⟨v', hv', rfl⟩⟩ |
      ⟨u, v, huv, rfl,
        ⟨u', hu', rfl⟩ | ⟨v', huv', hv'v, rfl⟩ | ⟨u', hu', rfl⟩ | rfl | rfl | rfl⟩
    · simp
    · simp [hv']
    · rw [slidingCoinBoardToCoord_pair_of_lt huv,
        slidingCoinBoardToCoord_pair_of_lt (lt_trans hu' huv), slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inl ⟨by omega, rfl⟩)⟩
    · rw [slidingCoinBoardToCoord_pair_of_lt huv, slidingCoinBoardToCoord_pair_of_lt huv',
        slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inr (.inl ⟨rfl, by omega, by omega⟩))⟩
    · rw [slidingCoinBoardToCoord_pair_of_lt huv,
        slidingCoinBoardToCoord_pair_of_lt (Nat.lt_succ_self u'), slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inr (.inr ⟨by omega, rfl⟩))⟩
    · rw [slidingCoinBoardToCoord_pair_of_lt huv, slidingCoinBoardToCoord_singleton,
        slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inl ⟨by omega, rfl⟩)⟩
    · rw [slidingCoinBoardToCoord_pair_of_lt huv, slidingCoinBoardToCoord_singleton,
        slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inr (.inr (.inr ⟨by omega, rfl⟩))⟩
    · rw [slidingCoinBoardToCoord_pair_of_lt huv, slidingCoinBoardToCoord_empty,
        slidingCoinCoordDigraph_adj_iff]
      exact ⟨by omega, .inl rfl⟩

/-- Explicit computable digraph isomorphism between the valid left-strap board game
`slidingCoinBoardDigraph.induce slidingCoinBoardSet` and the valid coordinate game
`slidingCoinCoordDigraph.induce slidingCoinValidSet`. -/
def slidingCoinBoardValidIsoCoord :
    (slidingCoinBoardDigraph.induce slidingCoinBoardSet).Iso
      (slidingCoinCoordDigraph.induce slidingCoinValidSet) where
  toFun S := ⟨slidingCoinBoardToCoord S.1, slidingCoinBoardToCoord_mem_validSet S.2⟩
  invFun p := ⟨slidingCoinCoordToBoard p.1, slidingCoinCoordToBoard_mem_boardSet p.1⟩
  left_inv S := Subtype.ext (slidingCoinCoordToBoard_toCoord S.2)
  right_inv p := Subtype.ext (slidingCoinBoardToCoord_toBoard p.2)
  map_rel_iff' := by
    intro S₁ S₂
    simp only [Equiv.coe_fn_mk, induce_adj]
    exact slidingCoinCoordDigraph_adj_toCoord_iff S₁.2 S₂.2

@[simp, grind =]
theorem slidingCoinBoardValidIsoCoord_apply (S : slidingCoinBoardSet) :
    slidingCoinBoardValidIsoCoord S =
      ⟨slidingCoinBoardToCoord S.1, slidingCoinBoardToCoord_mem_validSet S.2⟩ := rfl

@[simp, grind =]
theorem slidingCoinBoardValidIsoCoord_symm_apply (p : slidingCoinValidSet) :
    slidingCoinBoardValidIsoCoord.symm p =
      ⟨slidingCoinCoordToBoard p.1, slidingCoinCoordToBoard_mem_boardSet p.1⟩ := rfl

/-- On `slidingCoinBoardSet`, the Grundy value in `slidingCoinBoardDigraph.induce` equals the
coordinate Grundy value of `slidingCoinBoardToCoord x.1` in `slidingCoinCoordDigraph`. -/
theorem slidingCoinBoardSet_induce_grundy_eq_coord
    {hwfB : WellFounded (flip (slidingCoinBoardDigraph.induce slidingCoinBoardSet).Adj)}
    {hfinB : (slidingCoinBoardDigraph.induce slidingCoinBoardSet).IsOutLocallyFinite}
    (x : slidingCoinBoardSet) :
    (slidingCoinBoardDigraph.induce slidingCoinBoardSet).grundy hwfB hfinB x =
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite (slidingCoinBoardToCoord x.1) := by
  let hwfC := Digraph.Induce.wellFounded_flip slidingCoinCoordDigraph_wellFounded_flip
    slidingCoinValidSet
  let hfinC := slidingCoinCoordDigraph_isOutLocallyFinite.induce slidingCoinValidSet
  rw [← slidingCoinBoardValidIsoCoord.grundy_eq hwfB hfinB hwfC hfinC x,
    Induce.grundy_eq slidingCoinCoordDigraph_wellFounded_flip
      slidingCoinCoordDigraph_isOutLocallyFinite
      (fun {_ _} _ hadj ↦ slidingCoinValidSet_mem_of_adj hadj) hwfC hfinC]
  rfl

/-- For every valid board `S ∈ slidingCoinBoardSet`, its Grundy value in `slidingCoinBoardDigraph`
equals the Grundy value of `slidingCoinBoardToCoord S` in `slidingCoinCoordDigraph`. -/
theorem slidingCoinBoardDigraph_grundy_eq_coord {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    slidingCoinBoardDigraph.grundy slidingCoinBoardDigraph_wellFounded_flip
        slidingCoinBoardDigraph_isOutLocallyFinite S =
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite (slidingCoinBoardToCoord S) := by
  let hwfB := Digraph.Induce.wellFounded_flip slidingCoinBoardDigraph_wellFounded_flip
    slidingCoinBoardSet
  let hfinB := slidingCoinBoardDigraph_isOutLocallyFinite.induce slidingCoinBoardSet
  rw [← Induce.grundy_eq slidingCoinBoardDigraph_wellFounded_flip
      slidingCoinBoardDigraph_isOutLocallyFinite
      (fun {_ _} _ hadj ↦ slidingCoinBoardSet_mem_of_adj hadj) hwfB hfinB ⟨S, hS⟩,
    slidingCoinBoardSet_induce_grundy_eq_coord ⟨S, hS⟩]

end CoordinateModel

/-! ### 4. Right-directed strap and four-coin two-direction game -/

section RightStrapAndTwoDirection

/-- The set of valid board configurations on the right-directed semi-infinite linear strap: finite
sets `S : Finset ℤ` of at most two nonpositive square indices (`S.card ≤ 2` and `∀ z ∈ S, z ≤ 0`),
where squares are `…, -2, -1, 0` and coins pushed rightward past `0` leave the board. -/
def rightSlidingCoinBoardSet : Set (Finset ℤ) := {S : Finset ℤ | S.card ≤ 2 ∧ ∀ z ∈ S, z ≤ 0}
/-- Definitional unfolding of `Papers.arxiv_2504_18606.rightSlidingCoinBoardSet`. -/
lemma rightSlidingCoinBoardSet_def :
    rightSlidingCoinBoardSet = {S : Finset ℤ | S.card ≤ 2 ∧ ∀ z ∈ S, z ≤ 0} := rfl
@[simp, grind =] theorem mem_rightSlidingCoinBoardSet_iff {S : Finset ℤ} :
    S ∈ rightSlidingCoinBoardSet ↔ S.card ≤ 2 ∧ ∀ z ∈ S, z ≤ 0 := .rfl

/-- Game digraph on `Finset ℤ` for the right-directed sliding-and-pushing coins game on nonpositive
squares `…, -2, -1, 0`:
- from `{z}` (`z ≤ 0`), move rightward to `∅` (over the right edge) or `{z'}` (`z < z' ≤ 0`);
- from `{z₁, z₂}` (`z₁ < z₂ ≤ 0`), move `z₂` rightward on the board to `{z₁, z₂'}`
  (`z₂ < z₂' ≤ 0`), move `z₁` rightward without passing `z₂` to `{z₁', z₂}` (`z₁ < z₁' < z₂`),
  slide `z₁` rightward pushing `z₂` so both stop on adjacent squares `{z₂' - 1, z₂'}`
  (`z₂ < z₂' ≤ 0`), push one coin off the right edge leaving `{z₁}` or `{0}`, or push both coins
  off the right edge leaving `∅`. -/
def rightSlidingCoinBoardDigraph : Digraph (Finset ℤ) where
  Adj S S' :=
    (∃ z : ℤ, z ≤ 0 ∧ S = {z} ∧ (S' = ∅ ∨ ∃ z' : ℤ, z < z' ∧ z' ≤ 0 ∧ S' = {z'})) ∨
      (∃ z₁ z₂ : ℤ, z₁ < z₂ ∧ z₂ ≤ 0 ∧ S = {z₁, z₂} ∧
        ((∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₁, z₂'}) ∨
          (∃ z₁' : ℤ, z₁ < z₁' ∧ z₁' < z₂ ∧ S' = {z₁', z₂}) ∨
          (∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₂' - 1, z₂'}) ∨
          S' = {z₁} ∨ S' = {0} ∨ S' = ∅))
/-- Definitional unfolding of `Papers.arxiv_2504_18606.rightSlidingCoinBoardDigraph`. -/
lemma rightSlidingCoinBoardDigraph_def :
    rightSlidingCoinBoardDigraph =
      ⟨fun S S' ↦
        (∃ z : ℤ, z ≤ 0 ∧ S = {z} ∧ (S' = ∅ ∨ ∃ z' : ℤ, z < z' ∧ z' ≤ 0 ∧ S' = {z'})) ∨
          (∃ z₁ z₂ : ℤ, z₁ < z₂ ∧ z₂ ≤ 0 ∧ S = {z₁, z₂} ∧
            ((∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₁, z₂'}) ∨
              (∃ z₁' : ℤ, z₁ < z₁' ∧ z₁' < z₂ ∧ S' = {z₁', z₂}) ∨
              (∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₂' - 1, z₂'}) ∨
              S' = {z₁} ∨ S' = {0} ∨ S' = ∅))⟩ := rfl
@[simp, grind =] theorem rightSlidingCoinBoardDigraph_adj_iff {S S' : Finset ℤ} :
    rightSlidingCoinBoardDigraph.Adj S S' ↔
      (∃ z : ℤ, z ≤ 0 ∧ S = {z} ∧ (S' = ∅ ∨ ∃ z' : ℤ, z < z' ∧ z' ≤ 0 ∧ S' = {z'})) ∨
        (∃ z₁ z₂ : ℤ, z₁ < z₂ ∧ z₂ ≤ 0 ∧ S = {z₁, z₂} ∧
          ((∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₁, z₂'}) ∨
            (∃ z₁' : ℤ, z₁ < z₁' ∧ z₁' < z₂ ∧ S' = {z₁', z₂}) ∨
            (∃ z₂' : ℤ, z₂ < z₂' ∧ z₂' ≤ 0 ∧ S' = {z₂' - 1, z₂'}) ∨
            S' = {z₁} ∨ S' = {0} ∨ S' = ∅)) := .rfl

/-- Every target of a legal move in `rightSlidingCoinBoardDigraph` belongs to
`rightSlidingCoinBoardSet`. -/
theorem rightSlidingCoinBoardSet_mem_of_adj {S S' : Finset ℤ}
    (hadj : rightSlidingCoinBoardDigraph.Adj S S') : S' ∈ rightSlidingCoinBoardSet := by
  rw [mem_rightSlidingCoinBoardSet_iff]
  rcases hadj with ⟨z, hz, _, rfl | ⟨z', _, hz', rfl⟩⟩ |
    ⟨z₁, z₂, hz₁₂, hz₂, _,
      ⟨z₂', _, hz₂', rfl⟩ | ⟨z₁', _, hz₁', rfl⟩ | ⟨z₂', _, hz₂', rfl⟩ | rfl | rfl | rfl⟩
  · simp
  · simp [hz']
  · refine ⟨Finset.card_le_two, fun w hw ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; omega
  · refine ⟨Finset.card_le_two, fun w hw ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; omega
  · refine ⟨Finset.card_le_two, fun w hw ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw; omega
  · exact ⟨by simp, fun w hw ↦ by simp only [Finset.mem_singleton] at hw; omega⟩
  · simp
  · simp

/-- Computable mirror map sending a right-strap board `S : Finset ℤ` to the left-strap board
`S.image (fun z ↦ (-z).natAbs) : Finset ℕ`. -/
def rightSlidingCoinToLeft (S : Finset ℤ) : Finset ℕ := S.image fun z ↦ (-z).natAbs
/-- Definitional unfolding of `Papers.arxiv_2504_18606.rightSlidingCoinToLeft`. -/
lemma rightSlidingCoinToLeft_def (S : Finset ℤ) :
    rightSlidingCoinToLeft S = S.image fun z ↦ (-z).natAbs := rfl
@[simp, grind =] theorem rightSlidingCoinToLeft_empty : rightSlidingCoinToLeft ∅ = ∅ := rfl
@[simp, grind =] theorem rightSlidingCoinToLeft_singleton (z : ℤ) :
    rightSlidingCoinToLeft {z} = {(-z).natAbs} := by simp [rightSlidingCoinToLeft_def]
@[simp, grind =] theorem rightSlidingCoinToLeft_pair (z₁ z₂ : ℤ) :
    rightSlidingCoinToLeft {z₁, z₂} = {(-z₁).natAbs, (-z₂).natAbs} := by
  ext k; simp [rightSlidingCoinToLeft_def]

/-- Computable mirror map sending a left-strap board `S : Finset ℕ` to the right-strap board
`S.image (fun k : ℕ ↦ -(k : ℤ)) : Finset ℤ`. -/
def leftSlidingCoinToRight (S : Finset ℕ) : Finset ℤ := S.image fun k : ℕ ↦ -(k : ℤ)
/-- Definitional unfolding of `Papers.arxiv_2504_18606.leftSlidingCoinToRight`. -/
lemma leftSlidingCoinToRight_def (S : Finset ℕ) :
    leftSlidingCoinToRight S = S.image fun k : ℕ ↦ -(k : ℤ) := rfl
@[simp, grind =] theorem leftSlidingCoinToRight_empty : leftSlidingCoinToRight ∅ = ∅ :=
  Finset.image_empty _
@[simp, grind =] theorem leftSlidingCoinToRight_singleton (k : ℕ) :
    leftSlidingCoinToRight {k} = {-(k : ℤ)} := by simp [leftSlidingCoinToRight_def]
@[simp, grind =] theorem leftSlidingCoinToRight_pair (u v : ℕ) :
    leftSlidingCoinToRight {u, v} = {-(u : ℤ), -(v : ℤ)} := by
  ext z; simp [leftSlidingCoinToRight_def]

/-- `rightSlidingCoinToLeft` maps every valid right-strap board into `slidingCoinBoardSet`. -/
theorem rightSlidingCoinToLeft_mem_boardSet {S : Finset ℤ} (hS : S ∈ rightSlidingCoinBoardSet) :
    rightSlidingCoinToLeft S ∈ slidingCoinBoardSet :=
  mem_slidingCoinBoardSet_iff.mpr (le_trans Finset.card_image_le hS.1)

/-- `leftSlidingCoinToRight` maps every valid left-strap board into `rightSlidingCoinBoardSet`. -/
theorem leftSlidingCoinToRight_mem_boardSet {S : Finset ℕ} (hS : S ∈ slidingCoinBoardSet) :
    leftSlidingCoinToRight S ∈ rightSlidingCoinBoardSet := by
  rw [mem_rightSlidingCoinBoardSet_iff]
  refine ⟨le_trans Finset.card_image_le (mem_slidingCoinBoardSet_iff.mp hS), fun z hz ↦ ?_⟩
  rw [leftSlidingCoinToRight_def, Finset.mem_image] at hz
  obtain ⟨k, _, rfl⟩ := hz
  omega

/-- Left-inverse law on `rightSlidingCoinBoardSet`: mirroring to `Finset ℕ` and back recovers `S`.
-/
theorem leftSlidingCoinToRight_toLeft {S : Finset ℤ} (hS : S ∈ rightSlidingCoinBoardSet) :
    leftSlidingCoinToRight (rightSlidingCoinToLeft S) = S := by
  ext z
  simp only [leftSlidingCoinToRight_def, rightSlidingCoinToLeft_def, Finset.mem_image]
  refine ⟨?_, fun hz ↦ ⟨(-z).natAbs, ⟨z, hz, rfl⟩, by have := hS.2 z hz; omega⟩⟩
  rintro ⟨k, ⟨w, hw, rfl⟩, rfl⟩
  have hw0 : w ≤ 0 := hS.2 w hw
  have heq : -(((-w).natAbs : ℕ) : ℤ) = w := by omega
  rwa [heq]

/-- Right-inverse law on `Finset ℕ`: mirroring to `Finset ℤ` and back recovers `S`. -/
@[simp, grind =]
theorem rightSlidingCoinToLeft_toRight (S : Finset ℕ) :
    rightSlidingCoinToLeft (leftSlidingCoinToRight S) = S := by
  ext k
  simp only [rightSlidingCoinToLeft_def, leftSlidingCoinToRight_def, Finset.mem_image]
  refine ⟨?_, fun hk ↦ ⟨-(k : ℤ), ⟨k, hk, rfl⟩, by simp⟩⟩
  rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
  simpa using hm

private lemma slidingCoinBoardDigraph_adj_rightToLeft_of_adj {S S' : Finset ℤ}
    (hadj : rightSlidingCoinBoardDigraph.Adj S S') :
    slidingCoinBoardDigraph.Adj (rightSlidingCoinToLeft S) (rightSlidingCoinToLeft S') := by
  rcases hadj with ⟨z, hz, rfl, rfl | ⟨z', hzz', hz', rfl⟩⟩ |
    ⟨z₁, z₂, hz₁₂, hz₂, rfl,
      ⟨z₂', hzz₂', hz₂', rfl⟩ | ⟨z₁', hz₁z₁', hz₁'z₂, rfl⟩ |
        ⟨z₂', hzz₂', hz₂', rfl⟩ | rfl | rfl | rfl⟩
  · simp only [rightSlidingCoinToLeft_singleton, rightSlidingCoinToLeft_empty]
    exact .inl ⟨(-z).natAbs, rfl, .inl rfl⟩
  · simp only [rightSlidingCoinToLeft_singleton]
    exact .inl ⟨(-z).natAbs, rfl, .inr ⟨(-z').natAbs, by omega, rfl⟩⟩
  · simp only [rightSlidingCoinToLeft_pair, Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    exact .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl,
      .inl ⟨(-z₂').natAbs, by omega, Finset.pair_comm _ _⟩⟩
  · simp only [rightSlidingCoinToLeft_pair, Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    exact .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl,
      .inr (.inl ⟨(-z₁').natAbs, by omega, by omega, Finset.pair_comm _ _⟩)⟩
  · simp only [rightSlidingCoinToLeft_pair, Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    refine .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl,
      .inr (.inr (.inl ⟨(-z₂').natAbs, by omega, ?_⟩))⟩
    have hsucc : (-(z₂' - 1)).natAbs = (-z₂').natAbs + 1 := by omega
    rw [hsucc, Finset.pair_comm]
  · simp only [rightSlidingCoinToLeft_pair, rightSlidingCoinToLeft_singleton,
      Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    exact .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl, .inr (.inr (.inr (.inl rfl)))⟩
  · simp only [rightSlidingCoinToLeft_pair, rightSlidingCoinToLeft_singleton,
      Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    exact .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl,
      .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · simp only [rightSlidingCoinToLeft_pair, rightSlidingCoinToLeft_empty,
      Finset.pair_comm ((-z₁).natAbs) ((-z₂).natAbs)]
    exact .inr ⟨(-z₂).natAbs, (-z₁).natAbs, by omega, rfl,
      .inr (.inr (.inr (.inr (.inr rfl))))⟩

private lemma rightSlidingCoinBoardDigraph_adj_leftToRight_of_adj {T T' : Finset ℕ}
    (hadj : slidingCoinBoardDigraph.Adj T T') :
    rightSlidingCoinBoardDigraph.Adj (leftSlidingCoinToRight T) (leftSlidingCoinToRight T') := by
  rcases hadj with ⟨v, rfl, rfl | ⟨v', hv', rfl⟩⟩ |
    ⟨u, v, huv, rfl,
      ⟨u', hu', rfl⟩ | ⟨v', huv', hv'v, rfl⟩ | ⟨u', hu', rfl⟩ | rfl | rfl | rfl⟩
  · simp only [leftSlidingCoinToRight_singleton, leftSlidingCoinToRight_empty]
    exact .inl ⟨-(v : ℤ), by omega, rfl, .inl rfl⟩
  · simp only [leftSlidingCoinToRight_singleton]
    exact .inl ⟨-(v : ℤ), by omega, rfl, .inr ⟨-(v' : ℤ), by omega, by omega, rfl⟩⟩
  · simp only [leftSlidingCoinToRight_pair, Finset.pair_comm (-(u : ℤ)) (-(v : ℤ))]
    exact .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl,
      .inl ⟨-(u' : ℤ), by omega, by omega, Finset.pair_comm _ _⟩⟩
  · simp only [leftSlidingCoinToRight_pair, Finset.pair_comm (-(u : ℤ)) (-(v : ℤ))]
    exact .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl,
      .inr (.inl ⟨-(v' : ℤ), by omega, by omega, Finset.pair_comm _ _⟩)⟩
  · simp only [leftSlidingCoinToRight_pair, Finset.pair_comm (-(u : ℤ)) (-(v : ℤ))]
    refine .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl,
      .inr (.inr (.inl ⟨-(u' : ℤ), by omega, by omega, ?_⟩))⟩
    have hsub : -((u' + 1 : ℕ) : ℤ) = -(u' : ℤ) - 1 := by omega
    rw [hsub, Finset.pair_comm]
  · simp only [leftSlidingCoinToRight_pair, leftSlidingCoinToRight_singleton,
      Finset.pair_comm (-(u : ℤ)) (-(v : ℤ))]
    exact .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl, .inr (.inr (.inr (.inl rfl)))⟩
  · simp only [leftSlidingCoinToRight_pair, leftSlidingCoinToRight_singleton,
      Finset.pair_comm (-(u : ℤ)) (-(v : ℤ)), Nat.cast_zero, neg_zero]
    exact .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl,
      .inr (.inr (.inr (.inr (.inl rfl))))⟩
  · simp only [leftSlidingCoinToRight_pair, leftSlidingCoinToRight_empty,
      Finset.pair_comm (-(u : ℤ)) (-(v : ℤ))]
    exact .inr ⟨-(v : ℤ), -(u : ℤ), by omega, by omega, rfl,
      .inr (.inr (.inr (.inr (.inr rfl))))⟩

/-- `rightSlidingCoinBoardDigraph` has well-founded reverse adjacency (transported along
`rightSlidingCoinToLeft` from `slidingCoinBoardDigraph_wellFounded_flip`). -/
theorem rightSlidingCoinBoardDigraph_wellFounded_flip :
    WellFounded (flip rightSlidingCoinBoardDigraph.Adj) :=
  Subrelation.wf (r := InvImage (flip slidingCoinBoardDigraph.Adj) rightSlidingCoinToLeft)
    (fun {_ _} hadj ↦ slidingCoinBoardDigraph_adj_rightToLeft_of_adj hadj)
    (InvImage.wf rightSlidingCoinToLeft slidingCoinBoardDigraph_wellFounded_flip)

/-- `rightSlidingCoinBoardDigraph` is out-locally finite since every option of `S` equals
`leftSlidingCoinToRight T'` for an option `T'` of `rightSlidingCoinToLeft S`. -/
theorem rightSlidingCoinBoardDigraph_isOutLocallyFinite :
    rightSlidingCoinBoardDigraph.IsOutLocallyFinite := by
  intro S
  refine ((slidingCoinBoardDigraph_isOutLocallyFinite (rightSlidingCoinToLeft S)).image
      leftSlidingCoinToRight).subset ?_
  intro S' hadj
  exact ⟨rightSlidingCoinToLeft S', slidingCoinBoardDigraph_adj_rightToLeft_of_adj hadj,
    leftSlidingCoinToRight_toLeft (rightSlidingCoinBoardSet_mem_of_adj hadj)⟩

/-- The empty board `∅` is a terminal sink of `rightSlidingCoinBoardDigraph`. -/
theorem rightSlidingCoinBoardDigraph_isSink_empty : rightSlidingCoinBoardDigraph.IsSink ∅ := by
  intro S' hadj
  exact slidingCoinBoardDigraph_isSink_empty (rightSlidingCoinToLeft S')
    (slidingCoinBoardDigraph_adj_rightToLeft_of_adj hadj)

/-- Among valid right-strap boards `S ∈ rightSlidingCoinBoardSet`, `S` is a sink of
`rightSlidingCoinBoardDigraph` if and only if `S = ∅`. -/
theorem rightSlidingCoinBoardSet_isSink_iff_empty {S : Finset ℤ}
    (hS : S ∈ rightSlidingCoinBoardSet) :
    rightSlidingCoinBoardDigraph.IsSink S ↔ S = ∅ := by
  refine ⟨fun hsink ↦ ?_, fun h ↦ h ▸ rightSlidingCoinBoardDigraph_isSink_empty⟩
  by_contra hne
  have hneL : (rightSlidingCoinToLeft S).Nonempty := by
    rw [rightSlidingCoinToLeft_def]
    exact (Finset.nonempty_iff_ne_empty.mpr hne).image _
  have hadjL := slidingCoinBoardDigraph_adj_empty_of_nonempty
    (rightSlidingCoinToLeft_mem_boardSet hS) hneL
  have hadjR := rightSlidingCoinBoardDigraph_adj_leftToRight_of_adj hadjL
  rw [leftSlidingCoinToRight_toLeft hS, leftSlidingCoinToRight_empty] at hadjR
  exact hsink ∅ hadjR

/-- Explicit computable mirror digraph isomorphism between the right-directed strap game
`rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet` and the left-directed strap game
`slidingCoinBoardDigraph.induce slidingCoinBoardSet`. -/
def rightSlidingCoinBoardValidIsoLeft :
    (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet).Iso
      (slidingCoinBoardDigraph.induce slidingCoinBoardSet) where
  toFun S := ⟨rightSlidingCoinToLeft S.1, rightSlidingCoinToLeft_mem_boardSet S.2⟩
  invFun T := ⟨leftSlidingCoinToRight T.1, leftSlidingCoinToRight_mem_boardSet T.2⟩
  left_inv S := Subtype.ext (leftSlidingCoinToRight_toLeft S.2)
  right_inv T := Subtype.ext (rightSlidingCoinToLeft_toRight T.1)
  map_rel_iff' := by
    intro S₁ S₂
    simp only [Equiv.coe_fn_mk, induce_adj]
    refine ⟨fun hadj ↦ ?_, slidingCoinBoardDigraph_adj_rightToLeft_of_adj⟩
    have hadjR := rightSlidingCoinBoardDigraph_adj_leftToRight_of_adj hadj
    rwa [leftSlidingCoinToRight_toLeft S₁.2, leftSlidingCoinToRight_toLeft S₂.2] at hadjR

@[simp, grind =]
theorem rightSlidingCoinBoardValidIsoLeft_apply (S : rightSlidingCoinBoardSet) :
    rightSlidingCoinBoardValidIsoLeft S =
      ⟨rightSlidingCoinToLeft S.1, rightSlidingCoinToLeft_mem_boardSet S.2⟩ := rfl

@[simp, grind =]
theorem rightSlidingCoinBoardValidIsoLeft_symm_apply (T : slidingCoinBoardSet) :
    rightSlidingCoinBoardValidIsoLeft.symm T =
      ⟨leftSlidingCoinToRight T.1, leftSlidingCoinToRight_mem_boardSet T.2⟩ := rfl

/-- On `rightSlidingCoinBoardSet`, the Grundy value in `rightSlidingCoinBoardDigraph.induce` equals
the coordinate Grundy value of `slidingCoinBoardToCoord (rightSlidingCoinToLeft y.1)`. -/
theorem rightSlidingCoinBoardSet_induce_grundy_eq_coord
    {hwfR : WellFounded (flip (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet).Adj)}
    {hfinR : (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet).IsOutLocallyFinite}
    (y : rightSlidingCoinBoardSet) :
    (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet).grundy hwfR hfinR y =
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite
        (slidingCoinBoardToCoord (rightSlidingCoinToLeft y.1)) := by
  let hwfB := Digraph.Induce.wellFounded_flip slidingCoinBoardDigraph_wellFounded_flip
    slidingCoinBoardSet
  let hfinB := slidingCoinBoardDigraph_isOutLocallyFinite.induce slidingCoinBoardSet
  rw [← rightSlidingCoinBoardValidIsoLeft.grundy_eq hwfR hfinR hwfB hfinB y,
    slidingCoinBoardSet_induce_grundy_eq_coord]
  rfl

/-- For every valid right-strap board `S ∈ rightSlidingCoinBoardSet`, its Grundy value in
`rightSlidingCoinBoardDigraph` equals the Grundy value of
`slidingCoinBoardToCoord (rightSlidingCoinToLeft S)` in `slidingCoinCoordDigraph`. -/
theorem rightSlidingCoinBoardDigraph_grundy_eq_coord {S : Finset ℤ}
    (hS : S ∈ rightSlidingCoinBoardSet) :
    rightSlidingCoinBoardDigraph.grundy rightSlidingCoinBoardDigraph_wellFounded_flip
        rightSlidingCoinBoardDigraph_isOutLocallyFinite S =
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
        slidingCoinCoordDigraph_isOutLocallyFinite
        (slidingCoinBoardToCoord (rightSlidingCoinToLeft S)) := by
  let hwfR := Digraph.Induce.wellFounded_flip rightSlidingCoinBoardDigraph_wellFounded_flip
    rightSlidingCoinBoardSet
  let hfinR := rightSlidingCoinBoardDigraph_isOutLocallyFinite.induce rightSlidingCoinBoardSet
  rw [← Induce.grundy_eq rightSlidingCoinBoardDigraph_wellFounded_flip
      rightSlidingCoinBoardDigraph_isOutLocallyFinite
      (fun {_ _} _ hadj ↦ rightSlidingCoinBoardSet_mem_of_adj hadj) hwfR hfinR ⟨S, hS⟩,
    rightSlidingCoinBoardSet_induce_grundy_eq_coord ⟨S, hS⟩]

/-- The four-coin two-direction sliding coins game digraph, defined as the disjunctive sum
(`Digraph.cartSum`) of the left-directed strap game on `slidingCoinBoardSet` and the right-directed
strap game on `rightSlidingCoinBoardSet`. -/
def twoDirectionSlidingCoinDigraph :
    Digraph (slidingCoinBoardSet × rightSlidingCoinBoardSet) :=
  (slidingCoinBoardDigraph.induce slidingCoinBoardSet).cartSum
    (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet)

/-- Definitional unfolding of `Papers.arxiv_2504_18606.twoDirectionSlidingCoinDigraph`. -/
lemma twoDirectionSlidingCoinDigraph_def :
    twoDirectionSlidingCoinDigraph =
      (slidingCoinBoardDigraph.induce slidingCoinBoardSet).cartSum
        (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet) := rfl

@[simp, grind =]
theorem twoDirectionSlidingCoinDigraph_adj_iff
    {p q : slidingCoinBoardSet × rightSlidingCoinBoardSet} :
    twoDirectionSlidingCoinDigraph.Adj p q ↔
      (slidingCoinBoardDigraph.Adj p.1.1 q.1.1 ∧ p.2 = q.2) ∨
        (p.1 = q.1 ∧ rightSlidingCoinBoardDigraph.Adj p.2.1 q.2.1) := by
  simp only [twoDirectionSlidingCoinDigraph_def, cartSum_adj_iff, induce_adj]

/-- `twoDirectionSlidingCoinDigraph` has well-founded reverse adjacency. -/
theorem twoDirectionSlidingCoinDigraph_wellFounded_flip :
    WellFounded (flip twoDirectionSlidingCoinDigraph.Adj) :=
  cartSum_wellFounded_flip
    (Digraph.Induce.wellFounded_flip slidingCoinBoardDigraph_wellFounded_flip slidingCoinBoardSet)
    (Digraph.Induce.wellFounded_flip rightSlidingCoinBoardDigraph_wellFounded_flip
      rightSlidingCoinBoardSet)

/-- `twoDirectionSlidingCoinDigraph` is out-locally finite. -/
theorem twoDirectionSlidingCoinDigraph_isOutLocallyFinite :
    twoDirectionSlidingCoinDigraph.IsOutLocallyFinite :=
  (slidingCoinBoardDigraph_isOutLocallyFinite.induce slidingCoinBoardSet).cartSum
    (rightSlidingCoinBoardDigraph_isOutLocallyFinite.induce rightSlidingCoinBoardSet)

/-- **Two-Direction Grundy Formula.** For any board pair
`p : slidingCoinBoardSet × rightSlidingCoinBoardSet`, the Grundy value of `p` in
`twoDirectionSlidingCoinDigraph` is the bitwise exclusive-or of the coordinate Grundy values of the
left-strap board `p.1.1` and the mirrored right-strap board `rightSlidingCoinToLeft p.2.1`. -/
theorem twoDirectionSlidingCoinDigraph_grundy_eq_xor
    (p : slidingCoinBoardSet × rightSlidingCoinBoardSet) :
    twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
        twoDirectionSlidingCoinDigraph_isOutLocallyFinite p =
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
          slidingCoinCoordDigraph_isOutLocallyFinite (slidingCoinBoardToCoord p.1.1) ^^^
        slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
          slidingCoinCoordDigraph_isOutLocallyFinite
          (slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1)) := by
  let hwfL := Digraph.Induce.wellFounded_flip slidingCoinBoardDigraph_wellFounded_flip
    slidingCoinBoardSet
  let hfinL := slidingCoinBoardDigraph_isOutLocallyFinite.induce slidingCoinBoardSet
  let hwfR := Digraph.Induce.wellFounded_flip rightSlidingCoinBoardDigraph_wellFounded_flip
    rightSlidingCoinBoardSet
  let hfinR := rightSlidingCoinBoardDigraph_isOutLocallyFinite.induce rightSlidingCoinBoardSet
  let hwfGH := cartSum_wellFounded_flip hwfL hwfR
  let hfinGH := hfinL.cartSum hfinR
  rcases p with ⟨x, y⟩
  have heq :
      twoDirectionSlidingCoinDigraph.grundy twoDirectionSlidingCoinDigraph_wellFounded_flip
          twoDirectionSlidingCoinDigraph_isOutLocallyFinite (x, y) =
        ((slidingCoinBoardDigraph.induce slidingCoinBoardSet).cartSum
          (rightSlidingCoinBoardDigraph.induce rightSlidingCoinBoardSet)).grundy
          hwfGH hfinGH (x, y) := rfl
  rw [heq, grundy_cartSum (hwfG := hwfL) (hfinG := hfinL) (hwfH := hwfR) (hfinH := hfinR) x y,
    slidingCoinBoardSet_induce_grundy_eq_coord x,
    rightSlidingCoinBoardSet_induce_grundy_eq_coord y]

/-- **Two-Direction P-Position Criterion.** A board pair
`p : slidingCoinBoardSet × rightSlidingCoinBoardSet` is a P-position of
`twoDirectionSlidingCoinDigraph` if and only if the left-strap board `p.1.1` and the mirrored
right-strap board `rightSlidingCoinToLeft p.2.1` have equal coordinate Grundy values. -/
theorem twoDirectionSlidingCoinDigraph_isPPosition_iff
    (p : slidingCoinBoardSet × rightSlidingCoinBoardSet) :
    twoDirectionSlidingCoinDigraph.IsPPosition twoDirectionSlidingCoinDigraph_wellFounded_flip p ↔
      slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
          slidingCoinCoordDigraph_isOutLocallyFinite (slidingCoinBoardToCoord p.1.1) =
        slidingCoinCoordDigraph.grundy slidingCoinCoordDigraph_wellFounded_flip
          slidingCoinCoordDigraph_isOutLocallyFinite
          (slidingCoinBoardToCoord (rightSlidingCoinToLeft p.2.1)) := by
  rw [← grundy_eq_zero_iff_isPPosition (hfin := twoDirectionSlidingCoinDigraph_isOutLocallyFinite),
    twoDirectionSlidingCoinDigraph_grundy_eq_xor p, Nat.xor_eq_zero_iff]

/-- Concrete four-coin non-vacuity witness: whereas `{0, 2}` alone is an N-position on the left
strap, pairing `{0, 2}` on the left strap with `{-2, 0}` on the right strap yields a non-terminal
four-coin P-position of `twoDirectionSlidingCoinDigraph`. -/
theorem twoDirectionSlidingCoinDigraph_nonvacuity_witness :
    let x : slidingCoinBoardSet := ⟨{0, 2}, pair_mem_slidingCoinBoardSet 0 2⟩
    let y : rightSlidingCoinBoardSet :=
      ⟨{-2, 0}, by
        rw [mem_rightSlidingCoinBoardSet_iff]
        refine ⟨Finset.card_le_two, fun z hz ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; omega⟩
    slidingCoinBoardDigraph.IsNPosition slidingCoinBoardDigraph_wellFounded_flip x.1 ∧
      ¬ twoDirectionSlidingCoinDigraph.IsSink (x, y) ∧
      twoDirectionSlidingCoinDigraph.IsPPosition
        twoDirectionSlidingCoinDigraph_wellFounded_flip (x, y) := by
  intro x y
  refine ⟨slidingCoinBoardDigraph_isNPosition_of_nonempty x.2 (by simp [x]), ?_, ?_⟩
  · intro hsink
    have hadj : twoDirectionSlidingCoinDigraph.Adj (x, y) (⟨∅, by simp⟩, y) := by
      rw [twoDirectionSlidingCoinDigraph_adj_iff]
      exact .inl ⟨slidingCoinBoardDigraph_adj_empty_of_nonempty x.2 (by simp [x]), rfl⟩
    exact hsink _ hadj
  · rw [twoDirectionSlidingCoinDigraph_isPPosition_iff]
    have hmirror : rightSlidingCoinToLeft y.1 = x.1 := by
      change rightSlidingCoinToLeft {-2, 0} = {0, 2}
      rw [rightSlidingCoinToLeft_pair]
      decide
    rw [hmirror]

end RightStrapAndTwoDirection

end Papers.arxiv_2504_18606
