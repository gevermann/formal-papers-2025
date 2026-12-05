module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Count
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.SplitBy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# IMO 2022 Problem 1

Formalization of Problem 1 (proposed by France) and its solution from Béla Bajnok,
*Report on the 63rd Annual International Mathematical Olympiad* (`arXiv:2509.19303v1`,
`IMO2022toMathMag.tex`).

Given `n > 0` aluminum (`A`) and `n` bronze (`B`) coins arranged in a row and a fixed integer
`1 ≤ k ≤ 2 * n`, each step identifies the longest contiguous chain of identical coins containing
the `k`-th coin from the left (1-indexed) and moves all coins in that chain to the left end of
the row. We prove under standard Lean axioms that every initial row eventually reaches a state
whose leftmost `n` coins are all of the same type if and only if `n ≤ k ≤ (3 * n + 1) / 2`
(equivalently, `n ≤ k ≤ ⌈3n / 2⌉₊`), and we verify the worked example `AABBBABA` for `n = 4`,
`k = 4`.

## Main declarations

- `Papers.arxiv_2509_19303.Coin`: the two coin types (`aluminum` and `bronze`).
- `Papers.arxiv_2509_19303.IsCoinRow`: predicate asserting a row has `n` aluminum and `n` bronze
  coins.
- `Papers.arxiv_2509_19303.coinStep`: one step of moving the maximal monochromatic chain
  containing the `k`-th coin to the left end.
- `Papers.arxiv_2509_19303.LeftmostSameType`: predicate asserting the leftmost `n` coins have
  the same type.
- `Papers.arxiv_2509_19303.three_mul_add_one_div_two_eq_ceil`: identity
  `(3 * n + 1) / 2 = ⌈3n / 2⌉₊`.
- `Papers.arxiv_2509_19303.workedExample`: verification of the trajectory starting from
  `AABBBABA` with `n = 4` and `k = 4`.
- `Papers.arxiv_2509_19303.imo2022_p1` and `Papers.arxiv_2509_19303.imo2022_p1_ceil`:
  characterization `n ≤ k ∧ k ≤ (3 * n + 1) / 2` (and its ceiling form).

## Source correspondence

- Béla Bajnok, *Report on the 63rd Annual International Mathematical Olympiad*,
  `arXiv:2509.19303v1`, `IMO2022toMathMag.tex`, Problem 1 (statement, worked example, and
  block-reduction proof).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19303

/-- The two types of coins issued by the Bank of Oslo: aluminum (`A`) and bronze (`B`). -/
inductive Coin : Type
  | aluminum : Coin
  | bronze : Coin
  deriving DecidableEq, Repr

private def Coin.flip : Coin → Coin
  | .aluminum => .bronze
  | .bronze => .aluminum

@[simp]
private theorem coin_flip_aluminum : Coin.flip .aluminum = .bronze := rfl

@[simp]
private theorem coin_flip_bronze : Coin.flip .bronze = .aluminum := rfl

private theorem coin_flip_ne (c : Coin) : c.flip ≠ c := by
  cases c <;> decide

@[simp]
private theorem count_replicate_aluminum_bronze (n : ℕ) :
    (List.replicate n Coin.bronze).count Coin.aluminum = 0 := by
  rw [List.count_replicate]
  rfl

@[simp]
private theorem count_replicate_bronze_aluminum (n : ℕ) :
    (List.replicate n Coin.aluminum).count Coin.bronze = 0 := by
  rw [List.count_replicate]
  rfl

private theorem coin_eq_of_ne_of_ne {c₁ c₂ c₃ : Coin} (h12 : c₁ ≠ c₂) (h23 : c₂ ≠ c₃) :
    c₁ = c₃ := by
  cases c₁ <;> cases c₂ <;> cases c₃ <;> simp_all

private theorem exists_head?_of_ne_nil {α : Type*} {l : List α} (hl : l ≠ []) :
    ∃ a : α, l.head? = some a := by
  cases l with
  | nil => contradiction
  | cons a _ => exact ⟨a, rfl⟩

/-- A row `w` of coins is a valid configuration for parameter `n` when it contains `n` aluminum
coins and `n` bronze coins. -/
@[expose]
def IsCoinRow (n : ℕ) (w : List Coin) : Prop :=
  w.count Coin.aluminum = n ∧ w.count Coin.bronze = n

/-- Definitional unfolding lemma for `IsCoinRow`. -/
theorem IsCoinRow_def (n : ℕ) (w : List Coin) :
    IsCoinRow n w ↔ w.count Coin.aluminum = n ∧ w.count Coin.bronze = n :=
  Iff.rfl

@[simp]
theorem isCoinRow_iff (n : ℕ) (w : List Coin) :
    IsCoinRow n w ↔ w.count Coin.aluminum = n ∧ w.count Coin.bronze = n :=
  Iff.rfl

private theorem count_add_count_flip (w : List Coin) (c : Coin) :
    w.count c + w.count c.flip = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases x <;> cases c <;> simp at ih ⊢ <;> omega

private theorem isCoinRow_length {n : ℕ} {w : List Coin} (hw : IsCoinRow n w) :
    w.length = 2 * n := by
  have h := count_add_count_flip w Coin.aluminum
  rw [isCoinRow_iff] at hw
  simp only [coin_flip_aluminum] at h
  omega

private theorem isCoinRow_count {n : ℕ} {w : List Coin} (hw : IsCoinRow n w) (c : Coin) :
    w.count c = n := by
  rw [isCoinRow_iff] at hw
  cases c <;> [exact hw.1; exact hw.2]

/-- The leftmost `n` coins of `w` are all of the same type. -/
@[expose]
def LeftmostSameType (n : ℕ) (w : List Coin) : Prop :=
  ∃ c : Coin, w.take n = List.replicate n c

/-- Definitional unfolding lemma for `LeftmostSameType`. -/
theorem LeftmostSameType_def (n : ℕ) (w : List Coin) :
    LeftmostSameType n w ↔ ∃ c : Coin, w.take n = List.replicate n c :=
  Iff.rfl

@[simp]
theorem leftmostSameType_iff (n : ℕ) (w : List Coin) :
    LeftmostSameType n w ↔
      w.take n = List.replicate n Coin.aluminum ∨
        w.take n = List.replicate n Coin.bronze := by
  constructor
  · rintro ⟨c, hc⟩
    cases c <;> [exact Or.inl hc; exact Or.inr hc]
  · rintro (h | h) <;> [exact ⟨Coin.aluminum, h⟩; exact ⟨Coin.bronze, h⟩]

private theorem not_leftmostSameType_of_counts {n : ℕ} {w : List Coin}
    (hA : 0 < (w.take n).count Coin.aluminum) (hB : 0 < (w.take n).count Coin.bronze) :
    ¬ LeftmostSameType n w := by
  rw [leftmostSameType_iff]
  rintro (h | h)
  · rw [h] at hB; simp at hB
  · rw [h] at hA; simp at hA

/-- Perform one step of Marianne's operation: when `1 ≤ k ≤ w.length`, find the longest
contiguous chain of identical coins containing the `k`-th coin from the left (1-indexed) and
move all coins in that chain to the left end of the row; otherwise leave `w` unchanged. -/
@[expose]
def coinStep (k : ℕ) (w : List Coin) : List Coin :=
  if h : 1 ≤ k ∧ k ≤ w.length then
    let c := w[k - 1]
    let pre := (w.take (k - 1)).reverse
    let post := w.drop k
    ((pre.takeWhile (· == c)).reverse ++ c :: post.takeWhile (· == c)) ++
      (pre.dropWhile (· == c)).reverse ++ post.dropWhile (· == c)
  else
    w

/-- Definitional unfolding lemma for `coinStep`. -/
theorem coinStep_def (k : ℕ) (w : List Coin) :
    coinStep k w =
      if h : 1 ≤ k ∧ k ≤ w.length then
        let c := w[k - 1]
        let pre := (w.take (k - 1)).reverse
        let post := w.drop k
        ((pre.takeWhile (· == c)).reverse ++ c :: post.takeWhile (· == c)) ++
          (pre.dropWhile (· == c)).reverse ++ post.dropWhile (· == c)
      else
        w :=
  rfl

@[simp]
theorem coinStep_zero (w : List Coin) : coinStep 0 w = w := by
  rw [coinStep_def]; simp

@[simp]
theorem coinStep_nil (k : ℕ) : coinStep k [] = [] := by
  cases k <;> simp [coinStep_def]

@[simp]
theorem coinStep_of_length_lt {k : ℕ} {w : List Coin} (h : w.length < k) :
    coinStep k w = w := by
  rw [coinStep_def]
  split_ifs with hk
  · omega
  · rfl

private def extractBlock (k : ℕ) : List (List Coin) → List Coin × List (List Coin)
  | [] => ([], [])
  | [b] => (b, [])
  | b :: bs =>
    if k ≤ b.length then (b, bs)
    else
      let res := extractBlock (k - b.length) bs
      (res.1, b :: res.2)

private theorem extractBlock_perm (k : ℕ) (bs : List (List Coin)) (hbs : bs ≠ []) :
    let res := extractBlock k bs
    (res.1 :: res.2).Perm bs := by
  induction bs generalizing k with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => simp [extractBlock]
    | cons b' bs' =>
      simp only [extractBlock]
      split_ifs
      · exact List.Perm.refl _
      · exact (List.Perm.swap _ _ _).trans
          (List.Perm.cons b (ih (k - b.length) (List.cons_ne_nil b' bs')))

private theorem extractBlock_append (k : ℕ) (pre : List (List Coin)) (b : List Coin)
    (post : List (List Coin)) (hk1 : pre.flatten.length < k)
    (hk2 : k ≤ pre.flatten.length + b.length) :
    extractBlock k (pre ++ b :: post) = (b, pre ++ post) := by
  induction pre generalizing k with
  | nil =>
    simp only [List.nil_append, List.flatten_nil, List.length_nil, zero_add] at hk1 hk2 ⊢
    cases post with
    | nil => rfl
    | cons p ps => simp [extractBlock, hk2]
  | cons x xs ih =>
    simp only [List.cons_append, List.flatten_cons, List.length_append] at hk1 hk2 ⊢
    have hnot : ¬ (k ≤ x.length) := by omega
    have ih' := ih (k - x.length) (by omega) (by omega)
    simp [extractBlock, hnot, ih']

private theorem extractBlock_spec (L : List (List Coin)) (k : ℕ)
    (hL : [] ∉ L) (hk1 : 1 ≤ k) (hk2 : k ≤ L.flatten.length) :
    ∃ pre b post, L = pre ++ [b] ++ post ∧
      extractBlock k L = (b, pre ++ post) ∧
      pre.flatten.length < k ∧ k ≤ pre.flatten.length + b.length := by
  induction L generalizing k with
  | nil => simp only [List.flatten_nil, List.length_nil] at hk2; omega
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hk2
      exact ⟨[], x, [], rfl, rfl, (by simp; omega), (by simp; omega)⟩
    | cons y ys =>
      simp only [extractBlock]
      split_ifs with hkx
      · exact ⟨[], x, y :: ys, rfl, rfl, (by simp; omega), (by simp; omega)⟩
      · have hxs_nil : [] ∉ y :: ys := fun h => hL (by simp [h])
        have hk_sub_hi : k - x.length ≤ (y :: ys).flatten.length := by
          simp only [List.flatten_cons, List.length_append] at hk2 ⊢; omega
        obtain ⟨pre', b', post', hxs_eq, hext, hlt', hle'⟩ :=
          ih (k - x.length) hxs_nil (by omega) hk_sub_hi
        refine ⟨x :: pre', b', post', by simp [hxs_eq], by simp [hext], ?_, ?_⟩ <;>
          simp only [List.flatten_cons, List.length_append] <;> omega

private theorem head?_dropWhile_eq_false {α : Type*} (p : α → Bool) (l : List α) :
    ∀ x ∈ (l.dropWhile p).head?, p x = false := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.dropWhile_cons]
    cases h : p a
    · simp [h]
    · simp only [↓reduceIte]; exact ih

private theorem eq_of_mem_takeWhile {l : List Coin} {c x : Coin}
    (hx : x ∈ l.takeWhile (· == c)) : x = c := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with rfl | hx
      · simpa using h
      · exact ih hx
    · simp at hx

private theorem length_dropWhile_le {α : Type*} (p : α → Bool) (l : List α) :
    (l.dropWhile p).length ≤ l.length := by
  have h := congrArg List.length
    (List.takeWhile_append_dropWhile : l.takeWhile p ++ l.dropWhile p = l)
  simp only [List.length_append] at h
  omega

private theorem isChain_beq_of_forall_eq {l : List Coin} {c : Coin} (h : ∀ x ∈ l, x = c) :
    l.IsChain (· == ·) := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    rw [List.isChain_cons]
    refine ⟨fun b hb => ?_, ih fun x hx => h x (List.mem_cons_of_mem a hx)⟩
    have ha : a = c := h a List.mem_cons_self
    have hb' : b = c := h b (List.mem_cons_of_mem a (List.mem_of_mem_head? hb))
    subst ha hb'
    simp

private theorem coinStep_eq_of_chain {k : ℕ} {w pre chain post : List Coin} {c : Coin}
    (hw : w = pre ++ chain ++ post)
    (hk_lo : pre.length < k) (hk_hi : k ≤ pre.length + chain.length)
    (hchain : ∀ x ∈ chain, x = c)
    (hpre : ∀ x ∈ pre.getLast?, x ≠ c)
    (hpost : ∀ x ∈ post.head?, x ≠ c) :
    coinStep k w = chain ++ pre ++ post := by
  have h1k : 1 ≤ k := by omega
  have hkw : k ≤ w.length := by rw [hw]; simp only [List.length_append]; omega
  rw [coinStep_def]
  split_ifs with hk
  · have hc₀ : w[k - 1] = c := by
      have hidx : pre.length ≤ k - 1 := by omega
      have hget : w[k - 1] = (chain ++ post)[k - 1 - pre.length]'(by
          rw [hw, List.append_assoc, List.length_append] at hkw
          simp only [List.length_append]; omega) := by
        simp only [hw, List.append_assoc]; exact List.getElem_append_right hidx
      have hlt : k - 1 - pre.length < chain.length := by omega
      have hget2 : (chain ++ post)[k - 1 - pre.length]'(by
          simp only [List.length_append]; omega) = chain[k - 1 - pre.length] :=
        List.getElem_append_left hlt
      rw [hget, hget2]
      exact hchain _ (List.getElem_mem hlt)
    dsimp only
    rw [hc₀]
    set pre₀ := (w.take (k - 1)).reverse
    set post₀ := w.drop k
    have hpre_take : w.take (k - 1) = pre ++ chain.take (k - 1 - pre.length) := by
      rw [hw, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        List.take_append]
      have h0 : k - 1 - pre.length - chain.length = 0 := by omega
      rw [h0, List.take_zero, List.append_nil]
    have hchain_take : ∀ x ∈ chain.take (k - 1 - pre.length), x = c := fun x hx =>
      hchain x (List.mem_of_mem_take hx)
    have hpre_drop_eq : pre₀.dropWhile (· == c) = pre.reverse := by
      have hrev : pre₀ = (chain.take (k - 1 - pre.length)).reverse ++ pre.reverse := by
        simp only [pre₀, hpre_take, List.reverse_append]
      rw [hrev, List.dropWhile_append_of_pos (fun x hx => by
        simp only [List.mem_reverse] at hx; simp [hchain_take x hx])]
      cases hpr : pre.reverse with
      | nil => simp
      | cons a l =>
        rw [List.dropWhile_cons]
        have ha : a ≠ c := by
          apply hpre
          have hgl : pre.getLast? = pre.reverse.head? := by rw [← List.head?_reverse]
          rw [hgl, hpr]; simp
        simp [ha]
    have hpre_take_eq : (pre₀.takeWhile (· == c)).reverse = chain.take (k - 1 - pre.length) := by
      have h1 : pre₀.takeWhile (· == c) ++ pre₀.dropWhile (· == c) = pre₀ :=
        List.takeWhile_append_dropWhile
      have h2 : pre₀ = (chain.take (k - 1 - pre.length)).reverse ++ pre.reverse := by
        simp only [pre₀, hpre_take, List.reverse_append]
      have h1' : pre₀.takeWhile (· == c) ++ pre.reverse =
          (chain.take (k - 1 - pre.length)).reverse ++ pre.reverse := by
        calc pre₀.takeWhile (· == c) ++ pre.reverse
            = pre₀.takeWhile (· == c) ++ pre₀.dropWhile (· == c) := by rw [hpre_drop_eq]
          _ = pre₀ := h1
          _ = (chain.take (k - 1 - pre.length)).reverse ++ pre.reverse := h2
      have h3 := List.append_inj_left' h1' rfl
      rw [h3, List.reverse_reverse]
    have hpost_eq : post₀ = chain.drop (k - pre.length) ++ post := by
      simp only [post₀, hw, List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_append]
      have h0 : k - pre.length - chain.length = 0 := by omega
      rw [h0, List.drop_zero]
    have hchain_drop : ∀ x ∈ chain.drop (k - pre.length), x = c := fun x hx =>
      hchain x (List.mem_of_mem_drop hx)
    have hpost_drop_eq : post₀.dropWhile (· == c) = post := by
      rw [hpost_eq, List.dropWhile_append_of_pos (fun x hx => by simp [hchain_drop x hx])]
      cases hp : post with
      | nil => simp
      | cons a l =>
        rw [List.dropWhile_cons]
        have ha : a ≠ c := hpost a (by simp [hp])
        simp [ha]
    have hpost_take_eq : post₀.takeWhile (· == c) = chain.drop (k - pre.length) := by
      have h1 : post₀.takeWhile (· == c) ++ post₀.dropWhile (· == c) = post₀ :=
        List.takeWhile_append_dropWhile
      have h1' : post₀.takeWhile (· == c) ++ post = chain.drop (k - pre.length) ++ post := by
        calc post₀.takeWhile (· == c) ++ post
            = post₀.takeWhile (· == c) ++ post₀.dropWhile (· == c) := by rw [hpost_drop_eq]
          _ = post₀ := h1
          _ = chain.drop (k - pre.length) ++ post := hpost_eq
      exact List.append_inj_left' h1' rfl
    have hchain_split :
        chain.take (k - 1 - pre.length) ++ c :: chain.drop (k - pre.length) = chain := by
      have hk_sub : k - 1 - pre.length < chain.length := by omega
      have hk_succ : k - 1 - pre.length + 1 = k - pre.length := by omega
      have hdrop : chain.drop (k - 1 - pre.length) =
          chain[k - 1 - pre.length] :: chain.drop (k - pre.length) := by
        rw [← hk_succ]; exact List.drop_eq_getElem_cons hk_sub
      have hget : chain[k - 1 - pre.length] = c := hchain _ (List.getElem_mem hk_sub)
      rw [hget] at hdrop
      rw [← hdrop]
      exact List.take_append_drop (k - 1 - pre.length) chain
    rw [hpre_take_eq, hpost_take_eq, hpre_drop_eq, hpost_drop_eq, List.reverse_reverse,
      hchain_split, List.append_assoc]
  · exact False.elim (hk ⟨h1k, hkw⟩)

private theorem coinStep_eq_extractBlock (k : ℕ) (w : List Coin) :
    coinStep k w =
      if 1 ≤ k ∧ k ≤ w.length then
        let res := extractBlock k (w.splitBy (· == ·))
        res.1 ++ res.2.flatten
      else
        w := by
  split_ifs with hk
  · obtain ⟨h1k, hkw⟩ := hk
    set c := w[k - 1]
    set pre := (w.take (k - 1)).reverse
    set post := w.drop k
    set front := (pre.dropWhile (· == c)).reverse
    set chain := (pre.takeWhile (· == c)).reverse ++ c :: post.takeWhile (· == c)
    set back := post.dropWhile (· == c)
    have hw : w = front ++ chain ++ back := by
      have htake_drop : w.take (k - 1) ++ w.drop (k - 1) = w := List.take_append_drop (k - 1) w
      have hdrop_cons : w.drop (k - 1) = c :: post := by
        have hsucc : k - 1 + 1 = k := by omega
        simpa [c, post, hsucc] using List.drop_eq_getElem_cons (by omega : k - 1 < w.length)
      have hpre_rev : w.take (k - 1) = front ++ (pre.takeWhile (· == c)).reverse := by
        have h1 : pre.takeWhile (· == c) ++ pre.dropWhile (· == c) = pre :=
          List.takeWhile_append_dropWhile
        have h2 := congrArg List.reverse h1
        simp only [List.reverse_append, pre, List.reverse_reverse] at h2
        exact h2.symm
      have hpost_split : post = post.takeWhile (· == c) ++ back :=
        (List.takeWhile_append_dropWhile : post.takeWhile (· == c) ++ back = post).symm
      rw [← htake_drop, hdrop_cons, hpre_rev, hpost_split]
      simp [chain, List.append_assoc]
    have hpre_len : front.length ≤ k - 1 := by
      have h1 : front.length ≤ pre.length := by
        simp only [front, List.length_reverse]; exact length_dropWhile_le (· == c) pre
      have h2 : pre.length = k - 1 := by
        simp [pre, List.length_take, Nat.min_eq_left (by omega : k - 1 ≤ w.length)]
      omega
    have hk_lo : front.length < k := by omega
    have hk_hi : k ≤ front.length + chain.length := by
      have h1 : front.length + (pre.takeWhile (· == c)).reverse.length = k - 1 := by
        have htd := congrArg List.length
          (List.takeWhile_append_dropWhile : pre.takeWhile (· == c) ++ pre.dropWhile (· == c) = pre)
        simp only [List.length_append] at htd
        have h2 : pre.length = k - 1 := by
          simp [pre, List.length_take, Nat.min_eq_left (by omega : k - 1 ≤ w.length)]
        simp only [front, List.length_reverse]
        omega
      simp only [chain, List.length_append, List.length_cons]
      omega
    have hchain : ∀ x ∈ chain, x = c := by
      intro x hx
      simp only [chain, List.mem_append, List.mem_reverse, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact eq_of_mem_takeWhile hx
      · rfl
      · exact eq_of_mem_takeWhile hx
    have hpre : ∀ x ∈ front.getLast?, x ≠ c := by
      intro x hx
      have hx' : x ∈ (pre.dropWhile (· == c)).head? := by
        simpa [front, List.getLast?_reverse] using hx
      simpa using head?_dropWhile_eq_false (· == c) pre x hx'
    have hpost : ∀ x ∈ back.head?, x ≠ c := fun x hx => by
      simpa using head?_dropWhile_eq_false (· == c) post x hx
    have hstep := coinStep_eq_of_chain hw hk_lo hk_hi hchain hpre hpost
    have hchain_ne : chain ≠ [] := by
      intro hnil; rw [hnil, List.length_nil] at hk_hi; omega
    have hsplit1 : (front ++ chain ++ back).splitBy (· == ·) =
        (front ++ chain).splitBy (· == ·) ++ back.splitBy (· == ·) := by
      rw [List.splitBy_append]
      intro x hx y hy
      rw [List.getLast?_append_of_ne_nil _ hchain_ne] at hx
      have hx' : x = c := hchain x (List.mem_of_mem_getLast? hx)
      have hy' := hpost y hy
      subst hx'; simp [hy'.symm]
    have hsplit2 : (front ++ chain).splitBy (· == ·) =
        front.splitBy (· == ·) ++ chain.splitBy (· == ·) := by
      rw [List.splitBy_append]
      intro x hx y hy
      have hx' := hpre x hx
      have hy' : y = c := hchain y (List.mem_of_mem_head? hy)
      subst hy'; simp [hx']
    have hsplit : w.splitBy (· == ·) =
        front.splitBy (· == ·) ++ [chain] ++ back.splitBy (· == ·) := by
      rw [hw, hsplit1, hsplit2,
        List.splitBy_of_isChain hchain_ne (isChain_beq_of_forall_eq hchain)]
    have hext : extractBlock k (w.splitBy (· == ·)) =
        (chain, front.splitBy (· == ·) ++ back.splitBy (· == ·)) := by
      rw [hsplit, List.append_assoc, List.singleton_append]
      exact extractBlock_append k (front.splitBy (· == ·)) chain (back.splitBy (· == ·))
        (by rw [List.flatten_splitBy]; exact hk_lo)
        (by rw [List.flatten_splitBy]; exact hk_hi)
    rw [hext, hstep]
    dsimp only
    rw [List.flatten_append, List.flatten_splitBy, List.flatten_splitBy, List.append_assoc]
  · rw [coinStep_def]
    split_ifs
    rfl

private theorem coinStep_perm (k : ℕ) (w : List Coin) : (coinStep k w).Perm w := by
  rw [coinStep_eq_extractBlock]
  split_ifs with hk
  · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hbs : w.splitBy (· == ·) ≠ [] := List.splitBy_ne_nil.2 hw
    simpa [List.flatten_splitBy] using (extractBlock_perm k (w.splitBy (· == ·)) hbs).flatten
  · exact List.Perm.refl _

@[simp]
theorem length_coinStep (k : ℕ) (w : List Coin) : (coinStep k w).length = w.length :=
  (coinStep_perm k w).length_eq

@[simp]
theorem count_coinStep (k : ℕ) (w : List Coin) (c : Coin) :
    (coinStep k w).count c = w.count c :=
  (coinStep_perm k w).count_eq c

theorem isCoinRow_coinStep {n k : ℕ} {w : List Coin} :
    IsCoinRow n (coinStep k w) ↔ IsCoinRow n w := by
  simp [isCoinRow_iff]

private theorem isCoinRow_iterate {n k : ℕ} {w : List Coin} (hw : IsCoinRow n w) (t : ℕ) :
    IsCoinRow n ((coinStep k)^[t] w) := by
  induction t generalizing w with
  | zero => exact hw
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih (isCoinRow_coinStep.2 hw)

private def coalesce : List (List Coin) → List (List Coin)
  | [] => []
  | [b] => [b]
  | b₁ :: b₂ :: bs =>
    if b₁.head? = b₂.head? ∧ b₁.head?.isSome then
      coalesce ((b₁ ++ b₂) :: bs)
    else
      b₁ :: coalesce (b₂ :: bs)
termination_by bs => bs.length

private theorem coalesce_length_le : ∀ bs : List (List Coin), (coalesce bs).length ≤ bs.length
  | [] => by simp [coalesce]
  | [b] => by simp [coalesce]
  | b₁ :: b₂ :: bs => by
    rw [coalesce]
    split_ifs
    · have := coalesce_length_le ((b₁ ++ b₂) :: bs)
      simp only [List.length_cons] at this ⊢; omega
    · have := coalesce_length_le (b₂ :: bs)
      simp only [List.length_cons] at this ⊢; omega
termination_by bs => bs.length

private theorem coalesce_merge_pair_length_le {b₁ b₂ : List Coin} {c : Coin}
    (h1 : b₁.head? = some c) (h2 : b₂.head? = some c)
    (pre post : List (List Coin)) :
    (coalesce (pre ++ b₁ :: b₂ :: post)).length ≤ pre.length + 1 + post.length := by
  induction pre with
  | nil =>
    simp only [List.nil_append, List.length_nil, zero_add]
    rw [coalesce]
    split_ifs
    · have hle := coalesce_length_le ((b₁ ++ b₂) :: post)
      simp only [List.length_cons] at hle
      omega
    · simp_all
  | cons p pre' ih =>
    simp only [List.cons_append, List.length_cons]
    rcases htail : pre' ++ b₁ :: b₂ :: post with _ | ⟨t₁, ts⟩
    · have hne : pre' ++ b₁ :: b₂ :: post ≠ [] := by simp
      contradiction
    · rw [coalesce]
      split_ifs
      · have hle := coalesce_length_le ((p ++ t₁) :: ts)
        have hlen : (t₁ :: ts).length = pre'.length + 2 + post.length := by
          rw [← htail]; simp; omega
        simp only [List.length_cons] at hle hlen ⊢; omega
      · simp only [List.length_cons]; rw [← htail]; omega

private theorem mem_eq_of_isChain_beq {b : List Coin} {c : Coin}
    (hc : b.IsChain (· == ·)) (hh : b.head? = some c) : ∀ x ∈ b, x = c := by
  induction b generalizing c with
  | nil => simp at hh
  | cons a l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    rw [List.isChain_cons] at hc
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · rfl
    · cases l with
      | nil => cases hx
      | cons y ys =>
        have hay : (a == y) = true := hc.1 y (by simp)
        have hy : a = y := by simpa using hay
        subst hy
        exact ih hc.2 rfl x hx

private theorem coalesce_flatten : ∀ bs : List (List Coin), (coalesce bs).flatten = bs.flatten
  | [] => by simp [coalesce]
  | [b] => by simp [coalesce]
  | b₁ :: b₂ :: bs => by
    rw [coalesce]
    split_ifs
    · rw [coalesce_flatten ((b₁ ++ b₂) :: bs)]; simp [List.append_assoc]
    · simp [coalesce_flatten (b₂ :: bs)]
termination_by bs => bs.length

private theorem nil_notMem_coalesce :
    ∀ {bs : List (List Coin)}, [] ∉ bs → [] ∉ coalesce bs
  | [], h => by rw [coalesce]; exact h
  | [b], h => by
    intro hmem
    rw [coalesce, List.mem_singleton] at hmem
    subst hmem
    exact h (by simp)
  | b₁ :: b₂ :: bs, h => by
    have hb₁ : b₁ ≠ [] := fun hnil => h (by simp [hnil])
    have hrest : [] ∉ b₂ :: bs := fun hmem => h (by simp [hmem])
    rw [coalesce]
    split_ifs
    · apply nil_notMem_coalesce
      intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with happ | hmem
      · exact hb₁ (List.append_eq_nil_iff.1 happ.symm).1
      · exact h (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem))
    · simp [hb₁, nil_notMem_coalesce hrest]
termination_by bs => bs.length

private theorem coalesce_head_head? :
    ∀ {bs : List (List Coin)} {b : List Coin},
      bs.head? = some b → ∃ b', (coalesce bs).head? = some b' ∧ b'.head? = b.head?
  | [], _, h => by simp at h
  | [x], b, h => by
    obtain rfl : x = b := Option.some.inj h
    exact ⟨x, by simp [coalesce]⟩
  | b₁ :: b₂ :: bs, b, h => by
    obtain rfl : b₁ = b := Option.some.inj h
    rw [coalesce]
    split_ifs with hcond
    · obtain ⟨b', hb', hbh⟩ := coalesce_head_head? (bs := (b₁ ++ b₂) :: bs) rfl
      refine ⟨b', hb', ?_⟩
      rw [hbh]
      cases b₁ with
      | nil => simp at hcond
      | cons x xs => simp
    · exact ⟨b₁, by simp⟩
termination_by bs => bs.length

private theorem isChain_of_mem_coalesce (bs : List (List Coin)) :
    [] ∉ bs → (∀ b ∈ bs, b.IsChain (· == ·)) → ∀ b ∈ coalesce bs, b.IsChain (· == ·) := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | _ m ih =>
    intro hnil hc b hb
    rcases bs with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
    · simp [coalesce] at hb
    · simp only [coalesce, List.mem_singleton] at hb; subst hb; exact hc b (by simp)
    · have hb₁_ne : b₁ ≠ [] := fun h => hnil (by simp [h])
      have hb₂_ne : b₂ ≠ [] := fun h => hnil (by simp [h])
      obtain ⟨c₁, h1⟩ := exists_head?_of_ne_nil hb₁_ne
      obtain ⟨c₂, h2⟩ := exists_head?_of_ne_nil hb₂_ne
      rw [coalesce] at hb
      split_ifs at hb with hcond
      · have hceq : c₁ = c₂ := Option.some.inj (h1.symm.trans (hcond.1.trans h2))
        subst hceq
        refine ih ((b₁ ++ b₂) :: bs).length (by simp [← hlen]) ((b₁ ++ b₂) :: bs) rfl ?_ ?_ b hb
        · intro hmem
          rcases List.mem_cons.1 hmem with happ | hmem
          · exact hb₁_ne (List.append_eq_nil_iff.1 happ.symm).1
          · exact hnil (by simp [hmem])
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · apply isChain_beq_of_forall_eq (c := c₁)
            intro z hz
            rcases List.mem_append.1 hz with hz | hz
            · exact mem_eq_of_isChain_beq (hc b₁ (by simp)) h1 z hz
            · exact mem_eq_of_isChain_beq (hc b₂ (by simp)) h2 z hz
          · exact hc x (by simp [hx])
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hc b (by simp)
        · exact ih (b₂ :: bs).length (by simp [← hlen]) (b₂ :: bs) rfl
            (fun h => hnil (by simp [h])) (fun x hx => hc x (by simp [hx])) b hb

private theorem isChain_adjacent_coalesce (bs : List (List Coin)) :
    [] ∉ bs → (∀ b ∈ bs, b.IsChain (· == ·)) →
      (coalesce bs).IsChain fun a b => ∃ ha hb, (a.getLast ha == b.head hb) = false := by
  induction hlen : bs.length using Nat.strong_induction_on generalizing bs with
  | _ m ih =>
    intro hnil hc
    rcases bs with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
    · simp [coalesce]
    · simp [coalesce]
    · have hb₁_ne : b₁ ≠ [] := fun h => hnil (by simp [h])
      have hb₂_ne : b₂ ≠ [] := fun h => hnil (by simp [h])
      obtain ⟨c₁, h1⟩ := exists_head?_of_ne_nil hb₁_ne
      obtain ⟨c₂, h2⟩ := exists_head?_of_ne_nil hb₂_ne
      rw [coalesce]
      split_ifs with hcond
      · have hceq : c₁ = c₂ := Option.some.inj (h1.symm.trans (hcond.1.trans h2))
        subst hceq
        refine ih ((b₁ ++ b₂) :: bs).length (by simp [← hlen]) ((b₁ ++ b₂) :: bs) rfl ?_ ?_
        · intro hmem
          rcases List.mem_cons.1 hmem with happ | hmem
          · exact hb₁_ne (List.append_eq_nil_iff.1 happ.symm).1
          · exact hnil (by simp [hmem])
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · apply isChain_beq_of_forall_eq (c := c₁)
            intro z hz
            rcases List.mem_append.1 hz with hz | hz
            · exact mem_eq_of_isChain_beq (hc b₁ (by simp)) h1 z hz
            · exact mem_eq_of_isChain_beq (hc b₂ (by simp)) h2 z hz
          · exact hc x (by simp [hx])
      · have hne12 : c₁ ≠ c₂ := fun hceq =>
          hcond ⟨h1.trans (by rw [hceq, h2]), by simp [h1]⟩
        rw [List.isChain_cons]
        refine ⟨?_, ih (b₂ :: bs).length (by simp [← hlen]) (b₂ :: bs) rfl
          (fun h => hnil (by simp [h])) (fun x hx => hc x (by simp [hx]))⟩
        intro y hy
        obtain ⟨y', hy', hyh⟩ := coalesce_head_head? (bs := b₂ :: bs) rfl
        rw [hy] at hy'
        obtain rfl : y = y' := Option.some.inj hy'
        have hy_ne : y ≠ [] := by
          intro hnil_y; rw [hnil_y, List.head?_nil, h2] at hyh; cases hyh
        refine ⟨hb₁_ne, hy_ne, ?_⟩
        have hlast1 : b₁.getLast hb₁_ne = c₁ :=
          mem_eq_of_isChain_beq (hc b₁ (by simp)) h1 _ (List.getLast_mem hb₁_ne)
        have hheady : y.head hy_ne = c₂ := by
          have hmem : y.head hy_ne ∈ y.head? := List.head_mem_head? hy_ne
          rw [hyh, h2] at hmem; simpa using hmem.symm
        rw [hlast1, hheady]
        simp [hne12]

private theorem splitBy_flatten_eq_coalesce {bs : List (List Coin)}
    (hnil : [] ∉ bs) (hc : ∀ b ∈ bs, b.IsChain (· == ·)) :
    (bs.flatten).splitBy (· == ·) = coalesce bs := by
  rw [List.splitBy_eq_iff]
  exact ⟨(coalesce_flatten bs).symm, nil_notMem_coalesce hnil,
    isChain_of_mem_coalesce bs hnil hc, isChain_adjacent_coalesce bs hnil hc⟩

private theorem coalesce_cons_of_length_eq {b₁ : List Coin} {rest : List (List Coin)}
    (hcoal : coalesce rest = rest)
    (hlen : (coalesce (b₁ :: rest)).length = (b₁ :: rest).length) :
    coalesce (b₁ :: rest) = b₁ :: rest := by
  cases rest with
  | nil => simp [coalesce]
  | cons b₂ rs =>
    rw [coalesce] at hlen ⊢
    split_ifs at hlen ⊢
    · have hle := coalesce_length_le ((b₁ ++ b₂) :: rs)
      simp only [List.length_cons] at hle hlen
      omega
    · rw [hcoal]

private def numBlocks (w : List Coin) : ℕ :=
  (w.splitBy (· == ·)).length

private theorem two_le_numBlocks {n : ℕ} {w : List Coin} (hn : 0 < n) (hw : IsCoinRow n w) :
    2 ≤ numBlocks w := by
  rw [numBlocks]
  have hwlen : w.length = 2 * n := isCoinRow_length hw
  have hwne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hbsne : w.splitBy (· == ·) ≠ [] := List.splitBy_ne_nil.2 hwne
  rcases h1 : w.splitBy (· == ·) with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
  · contradiction
  · have hflat : w = b₁ := by
      have := List.flatten_splitBy (· == ·) w; rw [h1] at this; simpa using this.symm
    have hb₁_mem : b₁ ∈ w.splitBy (· == ·) := by rw [h1]; simp
    obtain ⟨c, hc⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₁_mem)
    have hall : ∀ x ∈ w, x = c := by
      rw [hflat]; exact mem_eq_of_isChain_beq (List.isChain_of_mem_splitBy hb₁_mem) hc
    have hflip : w.count c.flip = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      have heq := hall c.flip hmem
      cases c <;> simp at heq
    have hcnt := isCoinRow_count hw c.flip
    omega
  · simp

private theorem leftmostSameType_of_numBlocks_eq_two {n : ℕ} {w : List Coin}
    (hw : IsCoinRow n w) (h2 : numBlocks w = 2) :
    LeftmostSameType n w := by
  rw [numBlocks] at h2
  rcases h1 : w.splitBy (· == ·) with _ | ⟨b₁, _ | ⟨b₂, _ | bs⟩⟩
  · simp [h1] at h2
  · simp [h1] at h2
  · have hflat : w = b₁ ++ b₂ := by
      have := List.flatten_splitBy (· == ·) w; rw [h1] at this; simpa using this.symm
    have hb₁_mem : b₁ ∈ w.splitBy (· == ·) := by rw [h1]; simp
    have hb₂_mem : b₂ ∈ w.splitBy (· == ·) := by rw [h1]; simp
    have hb₁_chain : b₁.IsChain (· == ·) := List.isChain_of_mem_splitBy hb₁_mem
    have hb₂_chain : b₂.IsChain (· == ·) := List.isChain_of_mem_splitBy hb₂_mem
    obtain ⟨c₁, hc₁⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₁_mem)
    obtain ⟨c₂, hc₂⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₂_mem)
    have hadj := List.isChain_getLast_head_splitBy (· == ·) w
    rw [h1, List.isChain_cons] at hadj
    obtain ⟨ha, hb, hneq⟩ := hadj.1 b₂ (by simp)
    have hlast1 : b₁.getLast ha = c₁ :=
      mem_eq_of_isChain_beq hb₁_chain hc₁ _ (List.getLast_mem ha)
    have hhead2 : b₂.head hb = c₂ := by
      have hmem : b₂.head hb ∈ b₂.head? := List.head_mem_head? hb
      rw [hc₂] at hmem; simpa using hmem.symm
    rw [hlast1, hhead2] at hneq
    have hc12 : c₁ ≠ c₂ := by simpa using hneq
    have hb₁_rep : b₁ = List.replicate b₁.length c₁ :=
      List.eq_replicate_iff.2 ⟨rfl, mem_eq_of_isChain_beq hb₁_chain hc₁⟩
    have hb₂_rep : b₂ = List.replicate b₂.length c₂ :=
      List.eq_replicate_iff.2 ⟨rfl, mem_eq_of_isChain_beq hb₂_chain hc₂⟩
    have hb₁_len : b₁.length = n := by
      have hcnt : w.count c₁ = n := isCoinRow_count hw c₁
      have hzero : (List.replicate b₂.length c₂).count c₁ = 0 := by
        rw [List.count_replicate]; simp [hc12.symm]
      rw [hflat, List.count_append, hb₁_rep, hb₂_rep, hzero, List.count_replicate] at hcnt
      simpa using hcnt
    rw [LeftmostSameType_def]
    refine ⟨c₁, ?_⟩
    rw [hflat, List.take_append_of_le_length (by omega), hb₁_rep, hb₁_len, List.take_replicate,
      Nat.min_self]
  · simp [h1] at h2

private theorem numBlocks_coinStep_le (k : ℕ) (w : List Coin) :
    numBlocks (coinStep k w) ≤ numBlocks w := by
  rw [numBlocks, numBlocks, coinStep_eq_extractBlock]
  split_ifs with hk
  · have hw : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hbs : w.splitBy (· == ·) ≠ [] := List.splitBy_ne_nil.2 hw
    have hperm := extractBlock_perm k (w.splitBy (· == ·)) hbs
    set res := extractBlock k (w.splitBy (· == ·))
    have hnil : [] ∉ res.1 :: res.2 := fun hmem =>
      List.nil_notMem_splitBy (· == ·) w (hperm.mem_iff.1 hmem)
    have hchain : ∀ b ∈ res.1 :: res.2, b.IsChain (· == ·) := fun b hb =>
      List.isChain_of_mem_splitBy (hperm.mem_iff.1 hb)
    have hflat_eq : res.1 ++ res.2.flatten = (res.1 :: res.2).flatten := rfl
    rw [hflat_eq, splitBy_flatten_eq_coalesce hnil hchain]
    exact (coalesce_length_le (res.1 :: res.2)).trans_eq hperm.length_eq
  · exact le_rfl

private theorem same_coin_skip_one {w : List Coin} {xs ys : List (List Coin)}
    {b₁ b₂ b₃ : List Coin} (hbs : w.splitBy (· == ·) = xs ++ [b₁, b₂, b₃] ++ ys) :
    ∃ c : Coin, b₁.head? = some c ∧ b₃.head? = some c := by
  have hb₁_mem : b₁ ∈ w.splitBy (· == ·) := by rw [hbs]; simp
  have hb₂_mem : b₂ ∈ w.splitBy (· == ·) := by rw [hbs]; simp
  have hb₃_mem : b₃ ∈ w.splitBy (· == ·) := by rw [hbs]; simp
  obtain ⟨c₁, h1⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₁_mem)
  obtain ⟨c₂, h2⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₂_mem)
  obtain ⟨c₃, h3⟩ := exists_head?_of_ne_nil (List.ne_nil_of_mem_splitBy hb₃_mem)
  have hadj := List.isChain_getLast_head_splitBy (· == ·) w
  rw [hbs, List.append_assoc, List.isChain_append] at hadj
  have hchain123 : ([b₁, b₂, b₃] ++ ys).IsChain
      (fun a b => ∃ ha hb, (a.getLast ha == b.head hb) = false) := hadj.2.1
  simp only [List.cons_append, List.isChain_cons] at hchain123
  obtain ⟨ha1, hb2, h12⟩ := hchain123.1 b₂ (by simp)
  obtain ⟨ha2, hb3, h23⟩ := hchain123.2.1 b₃ (by simp)
  have hlast1 : b₁.getLast ha1 = c₁ :=
    mem_eq_of_isChain_beq (List.isChain_of_mem_splitBy hb₁_mem) h1 _ (List.getLast_mem ha1)
  have hhead2 : b₂.head hb2 = c₂ := by
    have hmem : b₂.head hb2 ∈ b₂.head? := List.head_mem_head? hb2
    rw [h2] at hmem; simpa using hmem.symm
  have hlast2 : b₂.getLast ha2 = c₂ :=
    mem_eq_of_isChain_beq (List.isChain_of_mem_splitBy hb₂_mem) h2 _ (List.getLast_mem ha2)
  have hhead3 : b₃.head hb3 = c₃ := by
    have hmem : b₃.head hb3 ∈ b₃.head? := List.head_mem_head? hb3
    rw [h3] at hmem; simpa using hmem.symm
  rw [hlast1, hhead2] at h12
  rw [hlast2, hhead3] at h23
  have hc13 : c₁ = c₃ := coin_eq_of_ne_of_ne (by simpa using h12) (by simpa using h23)
  subst hc13
  exact ⟨c₁, h1, h3⟩

private theorem sum_length_skip_one_le {n : ℕ} {w : List Coin} (hw : IsCoinRow n w)
    {xs ys : List (List Coin)} {b₁ b₂ b₃ : List Coin}
    (hbs : w.splitBy (· == ·) = xs ++ [b₁, b₂, b₃] ++ ys) :
    b₁.length + b₃.length ≤ n := by
  obtain ⟨c, h1, h3⟩ := same_coin_skip_one hbs
  have hb₁_mem : b₁ ∈ w.splitBy (· == ·) := by rw [hbs]; simp
  have hb₃_mem : b₃ ∈ w.splitBy (· == ·) := by rw [hbs]; simp
  have hb₁_rep : b₁ = List.replicate b₁.length c :=
    List.eq_replicate_iff.2 ⟨rfl, mem_eq_of_isChain_beq (List.isChain_of_mem_splitBy hb₁_mem) h1⟩
  have hb₃_rep : b₃ = List.replicate b₃.length c :=
    List.eq_replicate_iff.2 ⟨rfl, mem_eq_of_isChain_beq (List.isChain_of_mem_splitBy hb₃_mem) h3⟩
  have hflat : w = xs.flatten ++ b₁ ++ b₂ ++ b₃ ++ ys.flatten := by
    have := List.flatten_splitBy (· == ·) w; rw [hbs] at this
    simpa [List.append_assoc] using this.symm
  have hcnt : w.count c = n := isCoinRow_count hw c
  rw [hflat] at hcnt
  simp only [List.count_append] at hcnt
  rw [hb₁_rep, hb₃_rep, List.count_replicate, List.count_replicate] at hcnt
  simp at hcnt
  omega

private theorem step_post_nil_of_numBlocks_eq {n k : ℕ} {w : List Coin}
    (hw : IsCoinRow n w) (hk1 : n ≤ k) (hk2 : k ≤ 2 * n)
    (h3 : 3 ≤ numBlocks w) (heq : numBlocks (coinStep k w) = numBlocks w) :
    ∃ pre b, w.splitBy (· == ·) = pre ++ [b] ∧ pre ≠ [] ∧ pre.flatten.length < k := by
  have hwlen : w.length = 2 * n := isCoinRow_length hw
  have hn_pos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, mul_zero, List.length_eq_zero_iff] at hwlen
    rw [hwlen, numBlocks, List.splitBy_nil, List.length_nil] at h3
    omega
  have h1k : 1 ≤ k := by omega
  have hkw : k ≤ w.length := by omega
  set bs := w.splitBy (· == ·)
  have hnil : [] ∉ bs := List.nil_notMem_splitBy (· == ·) w
  have hflat_len : bs.flatten.length = w.length := by rw [List.flatten_splitBy]
  obtain ⟨pre, b, post, hbs, _, hpre_lt, hle_b⟩ :=
    extractBlock_spec bs k hnil h1k (by omega)
  have hpre_ne : pre ≠ [] := by
    intro hpre_nil
    rw [hpre_nil, List.nil_append, List.singleton_append] at hbs
    have hpost_len : 2 ≤ post.length := by
      have hlen_bs : bs.length = 1 + post.length := by rw [hbs]; simp; omega
      have hnb : numBlocks w = bs.length := rfl
      omega
    rcases post with _ | ⟨b₂, _ | ⟨b₃, rest⟩⟩
    · simp at hpost_len
    · simp at hpost_len
    · have hbs' : w.splitBy (· == ·) = [] ++ [b, b₂, b₃] ++ rest := by simpa [bs] using hbs
      have hsum := sum_length_skip_one_le hw hbs'
      have hb₃_mem : b₃ ∈ w.splitBy (· == ·) := by rw [hbs']; simp
      have hb₃_pos : 0 < b₃.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem_splitBy hb₃_mem)
      rw [hpre_nil, List.flatten_nil, List.length_nil, zero_add] at hle_b
      omega
  have hpost_nil : post = [] := by
    by_contra hpost_ne
    rcases List.eq_nil_or_concat pre with rfl | ⟨pre', x, hpre_eq⟩
    · exact hpre_ne rfl
    rw [List.concat_eq_append] at hpre_eq
    obtain ⟨y, post', hpost_eq⟩ := List.exists_cons_of_ne_nil hpost_ne
    have hbs' : w.splitBy (· == ·) = pre' ++ [x, b, y] ++ post' := by
      rw [hpre_eq, hpost_eq] at hbs; simpa [bs, List.append_assoc] using hbs
    obtain ⟨c, hx_head, hy_head⟩ := same_coin_skip_one hbs'
    have hstep_eq : coinStep k w = ((b :: pre') ++ (x :: y :: post')).flatten := by
      rw [coinStep_eq_extractBlock]
      split_ifs with hk
      · have hext : extractBlock k (w.splitBy (· == ·)) = (b, pre ++ post) := by
          change extractBlock k bs = (b, pre ++ post)
          rw [hbs, List.append_assoc, List.singleton_append]
          exact extractBlock_append k pre b post hpre_lt hle_b
        rw [hext, hpre_eq, hpost_eq]
        simp [List.append_assoc]
      · exact False.elim (hk ⟨h1k, hkw⟩)
    have hlist_nil : [] ∉ (b :: pre') ++ (x :: y :: post') := by
      intro hmem; apply hnil; rw [hbs, hpre_eq, hpost_eq]
      simp only [List.mem_append, List.mem_cons] at hmem ⊢; tauto
    have hlist_chain : ∀ z ∈ (b :: pre') ++ (x :: y :: post'), z.IsChain (· == ·) := by
      intro z hz; apply List.isChain_of_mem_splitBy (l := w); change z ∈ bs
      rw [hbs, hpre_eq, hpost_eq]
      simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto
    have hnum_lt : numBlocks (coinStep k w) < numBlocks w := by
      rw [numBlocks, hstep_eq, splitBy_flatten_eq_coalesce hlist_nil hlist_chain]
      have hle := coalesce_merge_pair_length_le hx_head hy_head (b :: pre') post'
      have hbs_len : numBlocks w = pre'.length + 3 + post'.length := by
        rw [numBlocks]; change bs.length = _; rw [hbs, hpre_eq, hpost_eq]; simp; omega
      simp only [List.length_cons] at hle; omega
    omega
  rw [hpost_nil, List.append_nil] at hbs
  exact ⟨pre, b, hbs, hpre_ne, hpre_lt⟩

private theorem three_blocks_coinStep_lt {n k : ℕ} {w : List Coin}
    (hw : IsCoinRow n w) (hk1 : n ≤ k) (hk2 : k ≤ 2 * n)
    (h3 : numBlocks w = 3) : numBlocks (coinStep k w) < 3 := by
  by_contra hnot
  have hle : numBlocks (coinStep k w) ≤ numBlocks w := numBlocks_coinStep_le k w
  have heq : numBlocks (coinStep k w) = numBlocks w := by omega
  obtain ⟨pre, b, hbs, _, hpre_lt⟩ := step_post_nil_of_numBlocks_eq hw hk1 hk2 (by omega) heq
  have hpre_len : pre.length = 2 := by
    have : (w.splitBy (· == ·)).length = 3 := h3
    rw [hbs] at this; simp at this; omega
  rcases pre with _ | ⟨a₁, _ | ⟨a₂, _ | rest⟩⟩
  · simp at hpre_len
  · simp at hpre_len
  · have hbs' : w.splitBy (· == ·) = [] ++ [a₁, a₂, b] ++ [] := by simpa using hbs
    obtain ⟨c, ha₁_head, hb_head⟩ := same_coin_skip_one hbs'
    have h1k : 1 ≤ k := by omega
    have hkw : k ≤ w.length := by rw [isCoinRow_length hw]; exact hk2
    have hstep_eq : coinStep k w = ([b, a₁, a₂]).flatten := by
      rw [coinStep_eq_extractBlock]
      split_ifs with hk
      · have hle_b : k ≤ [a₁, a₂].flatten.length + b.length := by
          have hflat : ([a₁, a₂] ++ [b]).flatten.length = w.length := by
            rw [← hbs, List.flatten_splitBy]
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.length_append] at hflat ⊢
          omega
        have hext : extractBlock k (w.splitBy (· == ·)) = (b, [a₁, a₂]) := by
          rw [hbs]; simpa using extractBlock_append k [a₁, a₂] b [] hpre_lt hle_b
        rw [hext]; simp
      · exact False.elim (hk ⟨h1k, hkw⟩)
    have hnil : [] ∉ [b, a₁, a₂] := by
      intro hmem; apply List.nil_notMem_splitBy (· == ·) w; rw [hbs]
      simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto
    have hchain : ∀ z ∈ [b, a₁, a₂], z.IsChain (· == ·) := by
      intro z hz; apply List.isChain_of_mem_splitBy (l := w); rw [hbs]
      simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto
    have hnum_le : numBlocks (coinStep k w) ≤ 2 := by
      rw [numBlocks, hstep_eq, splitBy_flatten_eq_coalesce hnil hchain]
      simpa using coalesce_merge_pair_length_le hb_head ha₁_head [] [a₂]
    omega
  · simp at hpre_len

private theorem step_rightmost_of_numBlocks_eq {n k : ℕ} {w : List Coin}
    (hw : IsCoinRow n w) (hk1 : n ≤ k) (hk2 : k ≤ 2 * n)
    (h4 : 4 ≤ numBlocks w) (heq : numBlocks (coinStep k w) = numBlocks w)
    (front : List (List Coin)) (last : List Coin)
    (hbs_eq : w.splitBy (· == ·) = front ++ [last]) :
    (coinStep k w).splitBy (· == ·) = last :: front ∧ 2 * n + 1 ≤ k + last.length := by
  obtain ⟨pre, b, hbs, _, hpre_lt⟩ := step_post_nil_of_numBlocks_eq hw hk1 hk2 (by omega) heq
  rw [hbs_eq] at hbs
  obtain ⟨hfront_eq, hlast_eq⟩ := List.append_inj' hbs rfl
  simp only [List.singleton_inj] at hlast_eq
  subst hfront_eq hlast_eq
  have hwlen : w.length = 2 * n := isCoinRow_length hw
  have hflat : front.flatten.length + last.length = 2 * n := by
    have h := congrArg List.length (List.flatten_splitBy (· == ·) w)
    rw [hbs_eq, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append, hwlen] at h
    exact h
  have h1k : 1 ≤ k := by omega
  have hkw : k ≤ w.length := by omega
  have hstep_eq : coinStep k w = (last :: front).flatten := by
    rw [coinStep_eq_extractBlock]
    split_ifs with hk
    · have hext : extractBlock k (w.splitBy (· == ·)) = (last, front) := by
        rw [hbs_eq]; simpa using extractBlock_append k front last [] hpre_lt (by omega)
      rw [hext]; simp
    · exact False.elim (hk ⟨h1k, hkw⟩)
  have hnil : [] ∉ last :: front := by
    intro hmem; apply List.nil_notMem_splitBy (· == ·) w; rw [hbs_eq]
    simp only [List.mem_cons, List.mem_append] at hmem ⊢; tauto
  have hchain : ∀ z ∈ last :: front, z.IsChain (· == ·) := by
    intro z hz; apply List.isChain_of_mem_splitBy (l := w); rw [hbs_eq]
    simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto
  have hfront_nil : [] ∉ front := fun h => hnil (List.mem_cons_of_mem last h)
  have hfront_chain : ∀ z ∈ front, z.IsChain (· == ·) := fun z hz =>
    hchain z (List.mem_cons_of_mem last hz)
  have hfront_adj : front.IsChain fun x y => ∃ ha hb, (x.getLast ha == y.head hb) = false := by
    have hadj := List.isChain_getLast_head_splitBy (· == ·) w
    rw [hbs_eq, List.isChain_append] at hadj; exact hadj.1
  have hcoal_front : coalesce front = front := by
    rw [← splitBy_flatten_eq_coalesce hfront_nil hfront_chain]
    exact List.splitBy_flatten hfront_nil hfront_chain hfront_adj
  have hsplit_step : (coinStep k w).splitBy (· == ·) = coalesce (last :: front) := by
    rw [hstep_eq, splitBy_flatten_eq_coalesce hnil hchain]
  have hlen_coal : (coalesce (last :: front)).length = (last :: front).length := by
    rw [← hsplit_step]; change numBlocks (coinStep k w) = (last :: front).length
    rw [heq, numBlocks, hbs_eq]; simp
  refine ⟨?_, by omega⟩
  rw [hsplit_step]
  exact coalesce_cons_of_length_eq hcoal_front hlen_coal

private theorem three_steps_numBlocks_lt {n k : ℕ} {w : List Coin}
    (hw : IsCoinRow n w) (hk1 : n ≤ k) (hk2 : k ≤ (3 * n + 1) / 2)
    (h3 : 3 ≤ numBlocks w) :
    numBlocks ((coinStep k)^[3] w) < numBlocks w := by
  have hk2' : k ≤ 2 * n := by omega
  have hw₁ : IsCoinRow n (coinStep k w) := isCoinRow_coinStep.2 hw
  have hw₂ : IsCoinRow n (coinStep k (coinStep k w)) := isCoinRow_coinStep.2 hw₁
  have hle₁ : numBlocks (coinStep k w) ≤ numBlocks w := numBlocks_coinStep_le k w
  have hle₂ : numBlocks (coinStep k (coinStep k w)) ≤ numBlocks (coinStep k w) :=
    numBlocks_coinStep_le k (coinStep k w)
  have hle₃ : numBlocks (coinStep k (coinStep k (coinStep k w))) ≤
      numBlocks (coinStep k (coinStep k w)) :=
    numBlocks_coinStep_le k (coinStep k (coinStep k w))
  by_contra hnot
  change ¬ numBlocks (coinStep k (coinStep k (coinStep k w))) < numBlocks w at hnot
  have heq₁ : numBlocks (coinStep k w) = numBlocks w := by omega
  have heq₂ : numBlocks (coinStep k (coinStep k w)) = numBlocks (coinStep k w) := by omega
  have heq₃ : numBlocks (coinStep k (coinStep k (coinStep k w))) =
      numBlocks (coinStep k (coinStep k w)) := by omega
  have hne3 : numBlocks w ≠ 3 := fun h3' => by
    have hlt := three_blocks_coinStep_lt hw hk1 hk2' h3'; omega
  have h4 : 4 ≤ numBlocks w := by omega
  have hrev_len : 4 ≤ (w.splitBy (· == ·)).reverse.length := by
    rw [List.length_reverse]; exact h4
  rcases hrev : (w.splitBy (· == ·)).reverse with
      _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rf⟩⟩⟩
  · simp [hrev] at hrev_len
  · simp [hrev] at hrev_len
  · simp [hrev] at hrev_len
  · have hbs0 : w.splitBy (· == ·) = rf.reverse ++ [b₃, b₂, b₁] := by
      have hrev2 := congrArg List.reverse hrev; simpa using hrev2
    have hbs0' : w.splitBy (· == ·) = (rf.reverse ++ [b₃, b₂]) ++ [b₁] := by
      simpa [List.append_assoc] using hbs0
    obtain ⟨hbs1, hk_b1⟩ :=
      step_rightmost_of_numBlocks_eq hw hk1 hk2' h4 heq₁ (rf.reverse ++ [b₃, b₂]) b₁ hbs0'
    have hbs1' : (coinStep k w).splitBy (· == ·) = (b₁ :: rf.reverse ++ [b₃]) ++ [b₂] := by
      simpa [List.append_assoc] using hbs1
    obtain ⟨hbs2, _⟩ :=
      step_rightmost_of_numBlocks_eq hw₁ hk1 hk2' (by omega) heq₂
        (b₁ :: rf.reverse ++ [b₃]) b₂ hbs1'
    have hbs2' : (coinStep k (coinStep k w)).splitBy (· == ·) =
        (b₂ :: b₁ :: rf.reverse) ++ [b₃] := by
      simpa [List.append_assoc] using hbs2
    obtain ⟨_, hk_b3⟩ :=
      step_rightmost_of_numBlocks_eq hw₂ hk1 hk2' (by omega) heq₃
        (b₂ :: b₁ :: rf.reverse) b₃ hbs2'
    have hbs0'' : w.splitBy (· == ·) = rf.reverse ++ [b₃, b₂, b₁] ++ [] := by simpa using hbs0
    have hsum := sum_length_skip_one_le hw hbs0''
    omega

private theorem exists_leftmostSameType_of_bounds {n k : ℕ} (hn : 0 < n)
    (hk1 : n ≤ k) (hk2 : k ≤ (3 * n + 1) / 2)
    (w : List Coin) (hw : IsCoinRow n w) :
    ∃ t : ℕ, LeftmostSameType n ((coinStep k)^[t] w) := by
  have hstrong : ∀ m : ℕ, ∀ u : List Coin, IsCoinRow n u → numBlocks u ≤ m →
      ∃ t : ℕ, LeftmostSameType n ((coinStep k)^[t] u) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro u hu hm
      have hge2 : 2 ≤ numBlocks u := two_le_numBlocks hn hu
      by_cases hle2 : numBlocks u ≤ 2
      · have heq2 : numBlocks u = 2 := by omega
        exact ⟨0, leftmostSameType_of_numBlocks_eq_two hu heq2⟩
      · have hlt : numBlocks ((coinStep k)^[3] u) < numBlocks u :=
          three_steps_numBlocks_lt hu hk1 hk2 (by omega)
        have hlt_m : numBlocks ((coinStep k)^[3] u) < m := by omega
        obtain ⟨t, ht⟩ := ih (numBlocks ((coinStep k)^[3] u)) hlt_m ((coinStep k)^[3] u)
          (isCoinRow_iterate hu 3) le_rfl
        exact ⟨t + 3, by rw [Function.iterate_add_apply]; exact ht⟩
  exact hstrong (numBlocks w) w hw le_rfl

private def cycleWord (a b : ℕ) : Fin 4 → List Coin
  | 0 => List.replicate a Coin.aluminum ++ List.replicate a Coin.bronze ++
      List.replicate b Coin.aluminum ++ List.replicate b Coin.bronze
  | 1 => List.replicate b Coin.bronze ++ List.replicate a Coin.aluminum ++
      List.replicate a Coin.bronze ++ List.replicate b Coin.aluminum
  | 2 => List.replicate b Coin.aluminum ++ List.replicate b Coin.bronze ++
      List.replicate a Coin.aluminum ++ List.replicate a Coin.bronze
  | 3 => List.replicate a Coin.bronze ++ List.replicate b Coin.aluminum ++
      List.replicate b Coin.bronze ++ List.replicate a Coin.aluminum

private theorem cycleWord_isCoinRow (a b : ℕ) (i : Fin 4) :
    IsCoinRow (a + b) (cycleWord a b i) := by
  fin_cases i <;> simp [cycleWord] <;> omega

private theorem coinStep_cycle_helper {k : ℕ} {p₁ p₂ : List Coin} {r m : ℕ} {c : Coin}
    (hr : 1 ≤ r) (hk1 : (p₁ ++ p₂ ++ List.replicate r c.flip).length < k)
    (hk2 : k ≤ (p₁ ++ p₂ ++ List.replicate r c.flip).length + m) :
    coinStep k (p₁ ++ p₂ ++ List.replicate r c.flip ++ List.replicate m c) =
      List.replicate m c ++ p₁ ++ p₂ ++ List.replicate r c.flip := by
  have hlast : List.replicate r c.flip =
      List.replicate (r - 1) c.flip ++ [c.flip] := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, List.replicate_succ']
  have h := coinStep_eq_of_chain
    (w := p₁ ++ p₂ ++ List.replicate r c.flip ++ List.replicate m c)
    (pre := p₁ ++ p₂ ++ List.replicate r c.flip)
    (chain := List.replicate m c)
    (post := [])
    (c := c)
    (by simp)
    hk1
    (by simpa using hk2)
    (fun x hx => List.eq_of_mem_replicate hx)
    (fun x hx => by
      rw [hlast] at hx
      rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hx
      have hx' : c.flip = x := Option.some.inj hx
      subst hx'
      exact coin_flip_ne c)
    (fun x hx => by simp at hx)
  simpa [List.append_assoc] using h

private theorem cycleWord_step {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a)
    (hk_lo : 2 * a + b < k) (hk_hi : k ≤ 2 * (a + b)) (i : Fin 4) :
    coinStep k (cycleWord a b i) = cycleWord a b (i + 1) := by
  fin_cases i
  · change coinStep k (cycleWord a b 0) = cycleWord a b 1
    exact coinStep_cycle_helper (k := k)
      (p₁ := List.replicate a Coin.aluminum) (p₂ := List.replicate a Coin.bronze)
      (r := b) (m := b) (c := Coin.bronze) hb (by simp; omega) (by simp; omega)
  · change coinStep k (cycleWord a b 1) = cycleWord a b 2
    exact coinStep_cycle_helper (k := k)
      (p₁ := List.replicate b Coin.bronze) (p₂ := List.replicate a Coin.aluminum)
      (r := a) (m := b) (c := Coin.aluminum) ha (by simp; omega) (by simp; omega)
  · change coinStep k (cycleWord a b 2) = cycleWord a b 3
    exact coinStep_cycle_helper (k := k)
      (p₁ := List.replicate b Coin.aluminum) (p₂ := List.replicate b Coin.bronze)
      (r := a) (m := a) (c := Coin.bronze) ha (by simp; omega) (by simp; omega)
  · change coinStep k (cycleWord a b 3) = cycleWord a b 0
    exact coinStep_cycle_helper (k := k)
      (p₁ := List.replicate a Coin.bronze) (p₂ := List.replicate b Coin.aluminum)
      (r := b) (m := a) (c := Coin.aluminum) hb (by simp; omega) (by simp; omega)

private theorem cycleWord_counts {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) (i : Fin 4) :
    0 < ((cycleWord a b i).take (a + b)).count Coin.aluminum ∧
      0 < ((cycleWord a b i).take (a + b)).count Coin.bronze := by
  fin_cases i
  · change 0 < ((cycleWord a b 0).take (a + b)).count Coin.aluminum ∧
      0 < ((cycleWord a b 0).take (a + b)).count Coin.bronze
    have hrep : List.replicate a Coin.bronze =
        List.replicate b Coin.bronze ++ List.replicate (a - b) Coin.bronze := by
      rw [← List.replicate_add]; congr 1; omega
    have htake : (cycleWord a b 0).take (a + b) =
        List.replicate a Coin.aluminum ++ List.replicate b Coin.bronze := by
      dsimp only [cycleWord]; rw [hrep]
      rw [List.take_append_of_le_length (by simp),
        List.take_append_of_le_length (by simp),
        ← List.append_assoc,
        List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    rw [htake]
    simp only [List.count_append, List.count_replicate_self, count_replicate_aluminum_bronze,
      add_zero, count_replicate_bronze_aluminum, zero_add]
    exact ⟨ha, hb⟩
  · change 0 < ((cycleWord a b 1).take (a + b)).count Coin.aluminum ∧
      0 < ((cycleWord a b 1).take (a + b)).count Coin.bronze
    have htake : (cycleWord a b 1).take (a + b) =
        List.replicate b Coin.bronze ++ List.replicate a Coin.aluminum := by
      dsimp only [cycleWord]
      rw [List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
      exact List.take_of_length_le (by simp; omega)
    rw [htake]
    simp only [List.count_append, count_replicate_aluminum_bronze, List.count_replicate_self,
      zero_add, count_replicate_bronze_aluminum, add_zero]
    exact ⟨ha, hb⟩
  · change 0 < ((cycleWord a b 2).take (a + b)).count Coin.aluminum ∧
      0 < ((cycleWord a b 2).take (a + b)).count Coin.bronze
    have hrep : List.replicate a Coin.aluminum =
        List.replicate (a - b) Coin.aluminum ++ List.replicate b Coin.aluminum := by
      rw [← List.replicate_add]; congr 1; omega
    have htake : (cycleWord a b 2).take (a + b) =
        List.replicate b Coin.aluminum ++ List.replicate b Coin.bronze ++
          List.replicate (a - b) Coin.aluminum := by
      dsimp only [cycleWord]; rw [hrep]
      rw [List.take_append_of_le_length (by simp; omega),
        ← List.append_assoc,
        List.take_append_of_le_length (by simp; omega)]
      exact List.take_of_length_le (by simp; omega)
    rw [htake]; simp; omega
  · change 0 < ((cycleWord a b 3).take (a + b)).count Coin.aluminum ∧
      0 < ((cycleWord a b 3).take (a + b)).count Coin.bronze
    have htake : (cycleWord a b 3).take (a + b) =
        List.replicate a Coin.bronze ++ List.replicate b Coin.aluminum := by
      dsimp only [cycleWord]
      rw [List.take_append_of_le_length (by simp),
        List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    rw [htake]
    simp only [List.count_append, count_replicate_aluminum_bronze, List.count_replicate_self,
      zero_add, count_replicate_bronze_aluminum, add_zero]
    exact ⟨hb, ha⟩

private theorem cycleWord_not_leftmostSameType {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hba : b ≤ a) (i : Fin 4) :
    ¬ LeftmostSameType (a + b) (cycleWord a b i) := by
  obtain ⟨hA, hB⟩ := cycleWord_counts ha hb hba i
  exact not_leftmostSameType_of_counts hA hB

private theorem bounds_of_forall_exists {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n)
    (hall : ∀ w : List Coin, IsCoinRow n w → ∃ t : ℕ, LeftmostSameType n ((coinStep k)^[t] w)) :
    n ≤ k ∧ k ≤ (3 * n + 1) / 2 := by
  constructor
  · by_contra hlt
    have hkn : k < n := by omega
    have hn2 : 2 ≤ n := by omega
    let w₀ : List Coin :=
      List.replicate (n - 1) Coin.aluminum ++ List.replicate n Coin.bronze ++ [Coin.aluminum]
    have hw₀ : IsCoinRow n w₀ := by
      simp only [w₀, isCoinRow_iff, List.count_append, List.count_replicate, List.count_cons,
        List.count_nil]
      constructor
      · simp; omega
      · simp
    have hrep : List.replicate n Coin.bronze =
        Coin.bronze :: List.replicate (n - 1) Coin.bronze := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, List.replicate_succ]
    have hstep : coinStep k w₀ = w₀ := by
      have h := coinStep_eq_of_chain
        (k := k)
        (w := w₀)
        (pre := [])
        (chain := List.replicate (n - 1) Coin.aluminum)
        (post := List.replicate n Coin.bronze ++ [Coin.aluminum])
        (c := Coin.aluminum)
        (by simp [w₀])
        (by simp; omega)
        (by simp; omega)
        (fun x hx => List.eq_of_mem_replicate hx)
        (fun x hx => by simp at hx)
        (fun x hx => by
          rw [hrep] at hx
          simp only [List.cons_append, List.head?_cons, Option.mem_def] at hx
          have hx' : Coin.bronze = x := Option.some.inj hx
          subst hx'
          decide)
      simpa [w₀] using h
    have hiter : ∀ t : ℕ, (coinStep k)^[t] w₀ = w₀ := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hstep]
    have htake : w₀.take n = List.replicate (n - 1) Coin.aluminum ++ [Coin.bronze] := by
      simp only [w₀, List.append_assoc, hrep]
      rw [List.take_append, List.take_of_length_le (by simp)]
      have hsub : n - (List.replicate (n - 1) Coin.aluminum).length = 1 := by simp; omega
      rw [hsub, List.cons_append, List.take_succ_cons, List.take_zero]
    have hnot : ¬ LeftmostSameType n w₀ := by
      apply not_leftmostSameType_of_counts
      · rw [htake]; simp; omega
      · rw [htake]; simp
    obtain ⟨t, ht⟩ := hall w₀ hw₀
    rw [hiter t] at ht
    exact hnot ht
  · by_contra hlt
    have hgt : (3 * n + 1) / 2 < k := by omega
    have hn2 : 2 ≤ n := by omega
    set a := (n + 1) / 2
    set b := n / 2
    have hab : a + b = n := by omega
    have ha : 1 ≤ a := by omega
    have hb : 1 ≤ b := by omega
    have hba : b ≤ a := by omega
    have hk_lo : 2 * a + b < k := by omega
    have hk_hi : k ≤ 2 * (a + b) := by omega
    have hw₀ : IsCoinRow n (cycleWord a b 0) := by
      rw [← hab]
      exact cycleWord_isCoinRow a b 0
    have hiter : ∀ t : ℕ,
        (coinStep k)^[t] (cycleWord a b 0) =
          cycleWord a b ⟨t % 4, Nat.mod_lt t (by decide)⟩ := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih, cycleWord_step ha hb hba hk_lo hk_hi]
        congr 1
        ext
        rw [Fin.add_def]
        dsimp
        omega
    obtain ⟨t, ht⟩ := hall (cycleWord a b 0) hw₀
    rw [hiter t, ← hab] at ht
    exact cycleWord_not_leftmostSameType ha hb hba ⟨t % 4, Nat.mod_lt t (by decide)⟩ ht

/-- For every natural number `n`, `(3 * n + 1) / 2 = ⌈3n / 2⌉₊`. -/
theorem three_mul_add_one_div_two_eq_ceil (n : ℕ) :
    (3 * n + 1) / 2 = Nat.ceil ((3 * (n : ℝ)) / 2) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hdiv : (3 * (m + m) + 1) / 2 = 3 * m := by omega
    have hreal : (3 * ((m + m : ℕ) : ℝ)) / 2 = ((3 * m : ℕ) : ℝ) := by push_cast; ring
    rw [hdiv, hreal, Nat.ceil_natCast]
  · have hdiv : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
    rw [hdiv]
    apply le_antisymm
    · have hlt : ((3 * m + 1 : ℕ) : ℝ) < (3 * ((2 * m + 1 : ℕ) : ℝ)) / 2 := by
        push_cast; linarith
      have hceil : 3 * m + 1 < Nat.ceil ((3 * ((2 * m + 1 : ℕ) : ℝ)) / 2) := Nat.lt_ceil.2 hlt
      omega
    · rw [Nat.ceil_le]; push_cast; linarith

/-- Worked example for `n = 4` and `k = 4` starting from `AABBBABA`: the process visits
`BBBAAABA`, `AAABBBBA`, and reaches the fixed point `BBBBAAAA` at step `3`. -/
theorem workedExample :
    let A := Coin.aluminum
    let B := Coin.bronze
    let w₀ : List Coin := [A, A, B, B, B, A, B, A]
    let w₁ : List Coin := [B, B, B, A, A, A, B, A]
    let w₂ : List Coin := [A, A, A, B, B, B, B, A]
    let w₃ : List Coin := [B, B, B, B, A, A, A, A]
    IsCoinRow 4 w₀ ∧
      coinStep 4 w₀ = w₁ ∧
      coinStep 4 w₁ = w₂ ∧
      coinStep 4 w₂ = w₃ ∧
      coinStep 4 w₃ = w₃ ∧
      ¬ LeftmostSameType 4 w₀ ∧
      ¬ LeftmostSameType 4 w₁ ∧
      ¬ LeftmostSameType 4 w₂ ∧
      LeftmostSameType 4 w₃ ∧
      (∀ t : ℕ, 3 ≤ t → (coinStep 4)^[t] w₀ = w₃) := by
  dsimp only
  set A := Coin.aluminum
  set B := Coin.bronze
  have hrow : IsCoinRow 4 [A, A, B, B, B, A, B, A] := by rw [isCoinRow_iff]; decide
  have h1 : coinStep 4 [A, A, B, B, B, A, B, A] = [B, B, B, A, A, A, B, A] := by decide
  have h2 : coinStep 4 [B, B, B, A, A, A, B, A] = [A, A, A, B, B, B, B, A] := by decide
  have h3 : coinStep 4 [A, A, A, B, B, B, B, A] = [B, B, B, B, A, A, A, A] := by decide
  have h4 : coinStep 4 [B, B, B, B, A, A, A, A] = [B, B, B, B, A, A, A, A] := by decide
  have hn0 : ¬ LeftmostSameType 4 [A, A, B, B, B, A, B, A] := by rw [leftmostSameType_iff]; decide
  have hn1 : ¬ LeftmostSameType 4 [B, B, B, A, A, A, B, A] := by rw [leftmostSameType_iff]; decide
  have hn2 : ¬ LeftmostSameType 4 [A, A, A, B, B, B, B, A] := by rw [leftmostSameType_iff]; decide
  have hy3 : LeftmostSameType 4 [B, B, B, B, A, A, A, A] := by rw [leftmostSameType_iff]; decide
  refine ⟨hrow, h1, h2, h3, h4, hn0, hn1, hn2, hy3, ?_⟩
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 3 := ⟨t - 3, by omega⟩
  clear ht
  rw [Function.iterate_add_apply]
  have hstep3 : (coinStep 4)^[3] [A, A, B, B, B, A, B, A] = [B, B, B, B, A, A, A, A] := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3]
  rw [hstep3]
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, h4]

/-- **IMO 2022 Problem 1.** Given `n > 0` aluminum and `n` bronze coins in a row and
`1 ≤ k ≤ 2 * n`, every initial ordering eventually reaches a row whose leftmost `n` coins are all
of the same type if and only if `n ≤ k ≤ (3 * n + 1) / 2`. -/
theorem imo2022_p1 (n k : ℕ) (hn : 0 < n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    (∀ w : List Coin, IsCoinRow n w →
      ∃ t : ℕ, LeftmostSameType n ((coinStep k)^[t] w)) ↔
    n ≤ k ∧ k ≤ (3 * n + 1) / 2 :=
  ⟨bounds_of_forall_exists hn hk1 hk2,
    fun ⟨hk_lo, hk_hi⟩ => exists_leftmostSameType_of_bounds hn hk_lo hk_hi⟩

/-- Ceiling formulation of **IMO 2022 Problem 1**: every initial ordering of `n` aluminum and `n`
bronze coins eventually has its leftmost `n` coins of the same type if and only if
`n ≤ k ≤ ⌈3n / 2⌉₊`. -/
theorem imo2022_p1_ceil (n k : ℕ) (hn : 0 < n) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    (∀ w : List Coin, IsCoinRow n w →
      ∃ t : ℕ, LeftmostSameType n ((coinStep k)^[t] w)) ↔
    n ≤ k ∧ k ≤ Nat.ceil ((3 * (n : ℝ)) / 2) := by
  rw [← three_mul_add_one_div_two_eq_ceil]
  exact imo2022_p1 n k hn hk1 hk2

end Papers.arxiv_2509_19303
