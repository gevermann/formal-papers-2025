module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.PolyMaxFlow

/-!
# Picard–Queyranne Flow Network for Densest Cut Subgraphs (`arxiv-2503.15723`)

Constructs the Picard–Queyranne $s–t$ max-flow / maximal min-cut network `(pqN, pqA, pqSrc,
pqDst, pqCap)` for finding the maximum-density augmentation `Wopt` above a current vertex
mask `U`, together with its exact combinatorial optimality and inclusion-maximality
(`pqOptW_spec`, `optW_mem_support`).

## Main declarations

- `Papers.«arxiv-2503.15723».pqN`, `pqA`, `pqEdgeValid`, `pqSrc`, `pqDst`, `pqCap`
- `Papers.«arxiv-2503.15723».pqOptW`, `pqOptW_spec`
- `Papers.«arxiv-2503.15723».adjH`, `induceMask`, `optW_mem_support`

## Source correspondence

- `non-sparse_iz.tex:194` (`lem:onion-universality`(c)), `appendix_iz.tex:134-181`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open Computability SimpleGraph

section PicardQueyranne

/-- Number of vertices `2 + n + n * n` in the Picard–Queyranne flow network. -/
def pqN (n : ℕ) : ℕ := 2 + n + n * n
lemma pqN_def (n : ℕ) : pqN n = 2 + n + n * n := rfl

/-- Number of arcs `3 * n * n + n` in the Picard–Queyranne flow network. -/
def pqA (n : ℕ) : ℕ := 3 * n * n + n
lemma pqA_def (n : ℕ) : pqA n = 3 * n * n + n := rfl

/-- Valid cut-edge predicate on flattened index `k < n * n` outside the mask `U`. -/
def pqEdgeValid (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (k : ℕ) : Bool :=
  decide (k < n * n) && decide (k / n < k % n) && adj (k / n) (k % n) &&
    !(U (k / n) && U (k % n))
lemma pqEdgeValid_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (k : ℕ) :
    pqEdgeValid n adj U k = (decide (k < n * n) && decide (k / n < k % n) &&
      adj (k / n) (k % n) && !(U (k / n) && U (k % n))) := rfl

/-- Source vertex of arc `e < pqA n`. -/
def pqSrc (n e : ℕ) : ℕ :=
  if e < n * n then 0
  else if e < 2 * (n * n) then 2 + n + (e - n * n)
  else if e < 3 * (n * n) then 2 + n + (e - 2 * (n * n))
  else 2 + (e - 3 * (n * n))
lemma pqSrc_def (n e : ℕ) :
    pqSrc n e = (if e < n * n then 0
      else if e < 2 * (n * n) then 2 + n + (e - n * n)
      else if e < 3 * (n * n) then 2 + n + (e - 2 * (n * n))
      else 2 + (e - 3 * (n * n))) := rfl

/-- Target vertex of arc `e < pqA n`. -/
def pqDst (n e : ℕ) : ℕ :=
  if e < n * n then 2 + n + e
  else if e < 2 * (n * n) then 2 + (e - n * n) / n
  else if e < 3 * (n * n) then 2 + (e - 2 * (n * n)) % n
  else 1
lemma pqDst_def (n e : ℕ) :
    pqDst n e = (if e < n * n then 2 + n + e
      else if e < 2 * (n * n) then 2 + (e - n * n) / n
      else if e < 3 * (n * n) then 2 + (e - 2 * (n * n)) % n
      else 1) := rfl

/-- Capacity of arc `e < pqA n` parameterized by integer density ratio `a / b`. -/
def pqCap (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (a b e : ℕ) : ℕ :=
  if e < n * n then if pqEdgeValid n adj U e then b else 0
  else if e < 2 * (n * n) then
    if pqEdgeValid n adj U (e - n * n) && !(U ((e - n * n) / n)) then b + 1 else 0
  else if e < 3 * (n * n) then
    if pqEdgeValid n adj U (e - 2 * (n * n)) && !(U ((e - 2 * (n * n)) % n)) then b + 1 else 0
  else if !(U (e - 3 * (n * n))) then a else 0
lemma pqCap_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (a b e : ℕ) :
    pqCap n adj U a b e = (if e < n * n then if pqEdgeValid n adj U e then b else 0
      else if e < 2 * (n * n) then
        if pqEdgeValid n adj U (e - n * n) && !(U ((e - n * n) / n)) then b + 1 else 0
      else if e < 3 * (n * n) then
        if pqEdgeValid n adj U (e - 2 * (n * n)) && !(U ((e - 2 * (n * n)) % n)) then b + 1 else 0
      else if !(U (e - 3 * (n * n))) then a else 0) := rfl

lemma pqSrc_lt (n : ℕ) {e : ℕ} (he : e < pqA n) : pqSrc n e < pqN n := by
  dsimp only [pqSrc, pqA, pqN] at *
  have hmul : 3 * n * n = 3 * (n * n) := mul_assoc 3 n n
  split_ifs <;> omega

lemma pqDst_lt (n : ℕ) {e : ℕ} (he : e < pqA n) : pqDst n e < pqN n := by
  dsimp only [pqDst, pqA, pqN] at *
  have hmul : 3 * n * n = 3 * (n * n) := mul_assoc 3 n n
  split_ifs with h1 h2 h3
  · omega
  · have hn : 0 < n := by
      by_contra h0; have hn0 : n = 0 := by omega
      subst hn0; omega
    have := Nat.div_lt_of_lt_mul (show e - n * n < n * n by omega)
    omega
  · have hn : 0 < n := by
      by_contra h0; have hn0 : n = 0 := by omega
      subst hn0; omega
    have := Nat.mod_lt (e - 2 * (n * n)) hn
    omega
  · omega

lemma pqCap_le {n : ℕ} {adj : ℕ → ℕ → Bool} {U : ℕ → Bool} {a b : ℕ}
    (ha : a ≤ n * n) (hb : b ≤ n) {e : ℕ} : pqCap n adj U a b e ≤ n * n + 1 := by
  have := Nat.le_mul_self n
  dsimp only [pqCap]; split_ifs <;> omega

lemma pqCutCap0_le {n : ℕ} {adj : ℕ → ℕ → Bool} {U : ℕ → Bool} {a b : ℕ}
    (hb : b ≤ n) :
    cutCap (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) (fun v ↦ decide (v = 0)) ≤
      n * n * n := by
  rw [cutCap_def]
  have hle : ∑ e ∈ Finset.range (pqA n),
      (if decide (pqSrc n e = 0) && !decide (pqDst n e = 0) then pqCap n adj U a b e else 0) ≤
      ∑ e ∈ Finset.range (pqA n), if e < n * n then n else 0 := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases he : e < n * n
    · simp only [he, ↓reduceIte, pqCap]; split_ifs <;> omega
    · have hsrc0 : pqSrc n e ≠ 0 := by dsimp only [pqSrc]; split_ifs <;> omega
      simp [he, hsrc0]
  have hsum : (∑ e ∈ Finset.range (pqA n), if e < n * n then n else 0) = n * n * n := by
    rw [pqA, show 3 * n * n + n = n * n + (2 * n * n + n) by ring, Finset.sum_range_add]
    have hs1 : (∑ e ∈ Finset.range (n * n), if e < n * n then n else 0) = n * n * n := by
      rw [Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr
        (fun h ↦ absurd (Finset.mem_range.mp he) h)]
      simp [mul_assoc]
    have hs2 : (∑ e ∈ Finset.range (2 * n * n + n),
        if n * n + e < n * n then n else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hs1, hs2, add_zero]
  exact hle.trans_eq hsum

/-- Number of edges outside `U` with both endpoints in `U ∪ W`. -/
def pqEdgeIn (n : ℕ) (adj : ℕ → ℕ → Bool) (U W : ℕ → Bool) : ℕ :=
  ((List.range (n * n)).filter fun k ↦
    pqEdgeValid n adj U k && (U (k / n) || W (k / n)) && (U (k % n) || W (k % n))).length
lemma pqEdgeIn_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U W : ℕ → Bool) :
    pqEdgeIn n adj U W = ((List.range (n * n)).filter fun k ↦
      pqEdgeValid n adj U k && (U (k / n) || W (k / n)) &&
        (U (k % n) || W (k % n))).length := rfl

/-- Total number of valid edges outside `U`. -/
def pqEdgeTotal (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) : ℕ :=
  ((List.range (n * n)).filter fun k ↦ pqEdgeValid n adj U k).length
lemma pqEdgeTotal_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) :
    pqEdgeTotal n adj U = ((List.range (n * n)).filter fun k ↦ pqEdgeValid n adj U k).length :=
  rfl

/-- Number of new vertices `v < n` in `W \ U`. -/
def pqMaskCard (n : ℕ) (U W : ℕ → Bool) : ℕ :=
  ((List.range n).filter fun v ↦ !(U v) && W v).length
lemma pqMaskCard_def (n : ℕ) (U W : ℕ → Bool) :
    pqMaskCard n U W = ((List.range n).filter fun v ↦ !(U v) && W v).length := rfl

lemma pqEdgeIn_le_pqEdgeTotal (n : ℕ) (adj : ℕ → ℕ → Bool) (U W : ℕ → Bool) :
    pqEdgeIn n adj U W ≤ pqEdgeTotal n adj U := by
  rw [pqEdgeIn, pqEdgeTotal, length_filter_range_eq_card, length_filter_range_eq_card]
  exact Finset.card_le_card fun k hk ↦ by
    simp only [Finset.mem_filter, Bool.and_eq_true] at hk ⊢
    exact ⟨hk.1, hk.2.1.1⟩

private def pqCanonCut (n : ℕ) (U W : ℕ → Bool) (x : ℕ) : Bool :=
  if x = 0 then true
  else if x = 1 then false
  else if x < 2 + n then !(U (x - 2)) && W (x - 2)
  else if x < 2 + n + n * n then
    let k := x - (2 + n)
    (U (k / n) || W (k / n)) && (U (k % n) || W (k % n))
  else false

private lemma pqCutCap_blocks (n : ℕ) (g : ℕ → ℕ) :
    ∑ e ∈ Finset.range (pqA n), g e =
      (∑ k ∈ Finset.range (n * n), (g k + g (n * n + k) + g (2 * (n * n) + k))) +
        ∑ v ∈ Finset.range n, g (3 * (n * n) + v) := by
  have h1 : ∑ e ∈ Finset.range (pqA n), g e =
      ∑ e ∈ Finset.range (((n * n + n * n) + n * n) + n), g e := by
    congr 2; dsimp only [pqA]; ring
  rw [h1, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    (Finset.sum_congr rfl fun v _ ↦ ?_)
  · rw [show n * n + n * n + k = 2 * (n * n) + k by ring]
  · rw [show (n * n + n * n + n * n) + v = 3 * (n * n) + v by ring]

private lemma pqEdgeBlock_ineq (b : ℕ) (ev x ui uj si sj : Bool) :
    (if ev && !((ui || (!(ui) && si)) && (uj || (!(uj) && sj))) then b else 0) ≤
      (if ev && !x then b else 0) +
      (if ev && !ui && x && !si then b + 1 else 0) +
      (if ev && !uj && x && !sj then b + 1 else 0) := by
  cases ev <;> cases x <;> cases ui <;> cases uj <;> cases si <;> cases sj <;> dsimp <;> omega

private lemma pqCutCap_sum_eq (n : ℕ) (adj : ℕ → ℕ → Bool) (U W : ℕ → Bool) (a b : ℕ) :
    (∑ k ∈ Finset.range (n * n),
      if pqEdgeValid n adj U k &&
          !((U (k / n) || W (k / n)) && (U (k % n) || W (k % n))) then b else 0) +
      (∑ v ∈ Finset.range n, if !(U v) && W v then a else 0) =
      b * (pqEdgeTotal n adj U - pqEdgeIn n adj U W) + a * pqMaskCard n U W := by
  rw [sum_ite_const_eq_mul_filter, sum_ite_const_eq_mul_filter, ← pqMaskCard]
  congr 1; congr 1
  rw [length_filter_range_eq_card, pqEdgeTotal, pqEdgeIn,
    length_filter_range_eq_card, length_filter_range_eq_card]
  have hsub : ((Finset.range (n * n)).filter fun k ↦
      (pqEdgeValid n adj U k && (U (k / n) || W (k / n)) && (U (k % n) || W (k % n))) = true) ⊆
      (Finset.range (n * n)).filter (fun k ↦ pqEdgeValid n adj U k = true) := by
    intro k hk; simp only [Finset.mem_filter, Bool.and_eq_true] at hk ⊢; exact ⟨hk.1, hk.2.1.1⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range]
  cases pqEdgeValid n adj U k <;> cases U (k / n) <;> cases W (k / n) <;>
    cases U (k % n) <;> cases W (k % n) <;> simp

private lemma pqCutCap_lower (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (a b : ℕ)
    {S : ℕ → Bool} (hS0 : S 0 = true) (hS1 : S 1 = false) :
    let W := fun v ↦ !(U v) && S (2 + v)
    b * (pqEdgeTotal n adj U - pqEdgeIn n adj U W) + a * pqMaskCard n U W ≤
      cutCap (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) S := by
  intro W
  rw [← pqCutCap_sum_eq n adj U W a b, cutCap_def, pqCutCap_blocks]
  refine Nat.add_le_add (Finset.sum_le_sum fun k hk ↦ ?_) (Finset.sum_le_sum fun v hv ↦ ?_)
  · rw [Finset.mem_range] at hk
    have hs1 : pqSrc n k = 0 := by dsimp only [pqSrc]; split_ifs; omega
    have hd1 : pqDst n k = 2 + n + k := by dsimp only [pqDst]; split_ifs; omega
    have hc1 : pqCap n adj U a b k = if pqEdgeValid n adj U k then b else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hs2 : pqSrc n (n * n + k) = 2 + n + k := by
      dsimp only [pqSrc]; split_ifs <;> [omega; simp; omega; omega]
    have hd2 : pqDst n (n * n + k) = 2 + k / n := by
      dsimp only [pqDst]; split_ifs <;> [omega; simp; omega; omega]
    have hc2 : pqCap n adj U a b (n * n + k) =
        if pqEdgeValid n adj U k && !(U (k / n)) then b + 1 else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        Nat.add_sub_cancel_left]
    have hs3 : pqSrc n (2 * (n * n) + k) = 2 + n + k := by
      dsimp only [pqSrc]; split_ifs <;> [omega; omega; simp; omega]
    have hd3 : pqDst n (2 * (n * n) + k) = 2 + k % n := by
      dsimp only [pqDst]; split_ifs <;> [omega; omega; simp; omega]
    have hc3 : pqCap n adj U a b (2 * (n * n) + k) =
        if pqEdgeValid n adj U k && !(U (k % n)) then b + 1 else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]
    rw [hs1, hd1, hc1, hs2, hd2, hc2, hs3, hd3, hc3]
    have h1 : (if S 0 && !S (2 + n + k) then if pqEdgeValid n adj U k then b else 0 else 0) =
        if pqEdgeValid n adj U k && !S (2 + n + k) then b else 0 := by
      simp only [hS0, Bool.true_and]; cases pqEdgeValid n adj U k <;> cases S (2 + n + k) <;> simp
    have h2 : (if S (2 + n + k) && !S (2 + k / n) then
          if pqEdgeValid n adj U k && !(U (k / n)) then b + 1 else 0 else 0) =
        if pqEdgeValid n adj U k && !(U (k / n)) && S (2 + n + k) && !S (2 + k / n)
          then b + 1 else 0 := by
      cases pqEdgeValid n adj U k <;> cases U (k / n) <;>
        cases S (2 + n + k) <;> cases S (2 + k / n) <;> simp
    have h3 : (if S (2 + n + k) && !S (2 + k % n) then
          if pqEdgeValid n adj U k && !(U (k % n)) then b + 1 else 0 else 0) =
        if pqEdgeValid n adj U k && !(U (k % n)) && S (2 + n + k) && !S (2 + k % n)
          then b + 1 else 0 := by
      cases pqEdgeValid n adj U k <;> cases U (k % n) <;>
        cases S (2 + n + k) <;> cases S (2 + k % n) <;> simp
    rw [h1, h2, h3]
    exact pqEdgeBlock_ineq b (pqEdgeValid n adj U k) (S (2 + n + k))
      (U (k / n)) (U (k % n)) (S (2 + k / n)) (S (2 + k % n))
  · rw [Finset.mem_range] at hv
    have hn2 : 1 ≤ n * n := by nlinarith
    have hs4 : pqSrc n (3 * (n * n) + v) = 2 + v := by
      dsimp only [pqSrc]; split_ifs <;> [omega; omega; omega; simp]
    have hd4 : pqDst n (3 * (n * n) + v) = 1 := by dsimp only [pqDst]; split_ifs <;> omega
    have hc4 : pqCap n adj U a b (3 * (n * n) + v) = if !(U v) then a else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]
    rw [hs4, hd4, hc4, hS1, Bool.not_false, Bool.and_true]
    change (if !(U v) && (!(U v) && S (2 + v)) then a else 0) ≤
      if S (2 + v) = true then if (!U v) = true then a else 0 else 0
    cases U v <;> cases S (2 + v) <;> simp

private lemma pqCutCap_canonCut (n : ℕ) (adj : ℕ → ℕ → Bool) (U W : ℕ → Bool) (a b : ℕ) :
    cutCap (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) (pqCanonCut n U W) =
      b * (pqEdgeTotal n adj U - pqEdgeIn n adj U W) + a * pqMaskCard n U W := by
  rw [← pqCutCap_sum_eq n adj U W a b, cutCap_def, pqCutCap_blocks]
  have hn0 : ∀ k, k < n * n → 0 < n := fun k hk ↦ by
    by_contra h0; have hn0' : n = 0 := by omega
    subst hn0'; omega
  have hC0 : pqCanonCut n U W 0 = true := rfl
  have hC1 : pqCanonCut n U W 1 = false := rfl
  have hCv : ∀ v < n, pqCanonCut n U W (2 + v) = (!(U v) && W v) := fun v hv ↦ by
    dsimp only [pqCanonCut]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_left_iff.mpr (fun h ↦ by omega)]
    simp
  have hCk : ∀ k < n * n, pqCanonCut n U W (2 + n + k) =
      ((U (k / n) || W (k / n)) && (U (k % n) || W (k % n))) := fun k hk ↦ by
    dsimp only [pqCanonCut]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
      ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega)]
    simp
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hlt1 := Nat.div_lt_of_lt_mul hk
    have hlt2 := Nat.mod_lt k (hn0 k hk)
    have hs1 : pqSrc n k = 0 := by dsimp only [pqSrc]; split_ifs; omega
    have hd1 : pqDst n k = 2 + n + k := by dsimp only [pqDst]; split_ifs; omega
    have hc1 : pqCap n adj U a b k = if pqEdgeValid n adj U k then b else 0 := by
      dsimp only [pqCap]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have hs2 : pqSrc n (n * n + k) = 2 + n + k := by
      dsimp only [pqSrc]; split_ifs with h1 h2
      · omega
      · simp
      · omega
      · omega
    have hd2 : pqDst n (n * n + k) = 2 + k / n := by
      dsimp only [pqDst]; split_ifs with h1 h2
      · omega
      · simp
      · omega
      · omega
    have hc2 : pqCap n adj U a b (n * n + k) =
        if pqEdgeValid n adj U k && !(U (k / n)) then b + 1 else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        Nat.add_sub_cancel_left]
    have hs3 : pqSrc n (2 * (n * n) + k) = 2 + n + k := by
      dsimp only [pqSrc]; split_ifs with h1 h2 h3
      · omega
      · omega
      · simp
      · omega
    have hd3 : pqDst n (2 * (n * n) + k) = 2 + k % n := by
      dsimp only [pqDst]; split_ifs with h1 h2 h3
      · omega
      · omega
      · simp
      · omega
    have hc3 : pqCap n adj U a b (2 * (n * n) + k) =
        if pqEdgeValid n adj U k && !(U (k % n)) then b + 1 else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]
    rw [hs1, hd1, hc1, hs2, hd2, hc2, hs3, hd3, hc3]
    simp only [hC0, hCk k hk, hCv _ hlt1, hCv _ hlt2, Bool.true_and]
    cases pqEdgeValid n adj U k <;> cases U (k / n) <;> cases U (k % n) <;>
      cases W (k / n) <;> cases W (k % n) <;> simp
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_range] at hv
    have hs4 : pqSrc n (3 * (n * n) + v) = 2 + v := by
      dsimp only [pqSrc]; split_ifs with h1 h2 h3
      · omega
      · omega
      · omega
      · simp
    have hd4 : pqDst n (3 * (n * n) + v) = 1 := by dsimp only [pqDst]; split_ifs <;> omega
    have hc4 : pqCap n adj U a b (3 * (n * n) + v) = if !(U v) then a else 0 := by
      dsimp only [pqCap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel_left]
    rw [hs4, hd4, hc4, hCv v hv, hC1, Bool.not_false, Bool.and_true]
    cases U v <;> cases W v <;> simp

/-- Inclusion-maximal vertex augmentation `Wopt` maximizing `b * pqEdgeIn - a * pqMaskCard`. -/
def pqOptW (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (a b : ℕ) (v : ℕ) : Bool :=
  let f := maxFlowRun (pqN n) (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) (n * n * n + 1)
  decide (v < n) && !(U v) &&
    maxMinCut (pqN n) (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) f (2 + v)
lemma pqOptW_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (a b : ℕ) (v : ℕ) :
    pqOptW n adj U a b v = (decide (v < n) && !(U v) &&
      maxMinCut (pqN n) (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b)
        (maxFlowRun (pqN n) (pqA n) (pqSrc n) (pqDst n) (pqCap n adj U a b) (n * n * n + 1))
        (2 + v)) := rfl

lemma pqOptW_spec {n : ℕ} (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) {a b : ℕ} (hb : b ≤ n) :
    let Wopt := pqOptW n adj U a b
    (∀ v, Wopt v = true → v < n ∧ U v = false) ∧
    (∀ W : ℕ → Bool,
      b * pqEdgeIn n adj U W + a * pqMaskCard n U Wopt ≤
        b * pqEdgeIn n adj U Wopt + a * pqMaskCard n U W) ∧
    (∀ W : ℕ → Bool,
      b * pqEdgeIn n adj U Wopt + a * pqMaskCard n U W ≤
        b * pqEdgeIn n adj U W + a * pqMaskCard n U Wopt →
      ∀ v < n, U v = false → W v = true → Wopt v = true) := by
  intro Wopt
  let N := pqN n; let A := pqA n; let src := pqSrc n; let dst := pqDst n
  let cap := pqCap n adj U a b
  have hN : 2 ≤ N := by dsimp only [N, pqN]; omega
  set f := maxFlowRun N A src dst cap (n * n * n + 1)
  set Sopt := maxMinCut N A src dst cap f
  obtain ⟨hf, hno⟩ := maxFlowRun_spec (N := N) (A := A) (src := src) (dst := dst) (cap := cap)
    hN (fun _ he ↦ pqSrc_lt n he) (fun _ he ↦ pqDst_lt n he) (n * n * n) (pqCutCap0_le hb)
  obtain ⟨hS0, hS1, hmin, hmax⟩ := maxMinCut_spec (N := N) (A := A) (src := src) (dst := dst)
    (cap := cap) hN (fun _ he ↦ pqSrc_lt n he) (fun _ he ↦ pqDst_lt n he) hf hno
  have hWopt_sub : ∀ v, Wopt v = true → v < n ∧ U v = false := fun v hv ↦ by
    simp only [Wopt, pqOptW, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hv
    exact hv.1
  have hW_eq : ∀ v < n, (!(U v) && Sopt (2 + v)) = Wopt v := fun v hv ↦ by
    dsimp only [Wopt, pqOptW]; simp [hv, Sopt, f, N, A, src, dst, cap]
  have hcard_eq : pqMaskCard n U (fun v ↦ !(U v) && Sopt (2 + v)) = pqMaskCard n U Wopt := by
    dsimp only [pqMaskCard]; congr 1; refine List.filter_congr fun v hv ↦ ?_
    rw [List.mem_range] at hv; rw [hW_eq v hv]
  have hedge_eq : pqEdgeIn n adj U (fun v ↦ !(U v) && Sopt (2 + v)) = pqEdgeIn n adj U Wopt := by
    dsimp only [pqEdgeIn]; congr 1; refine List.filter_congr fun k hk ↦ ?_
    rw [List.mem_range] at hk
    by_cases hk0 : pqEdgeValid n adj U k = true
    · have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
      rw [hW_eq _ (Nat.div_lt_of_lt_mul hk), hW_eq _ (Nat.mod_lt k hn0)]
    · have hkF : pqEdgeValid n adj U k = false := Bool.eq_false_of_not_eq_true hk0
      simp [hkF]
  have hlow := pqCutCap_lower n adj U a b (S := Sopt) hS0 hS1
  dsimp only at hlow; rw [hcard_eq, hedge_eq] at hlow
  refine ⟨hWopt_sub, fun W ↦ ?_, fun W hle v hv hUv hWv ↦ ?_⟩
  · have hup := hmin (pqCanonCut n U W) rfl rfl
    rw [pqCutCap_canonCut] at hup
    have h1 := pqEdgeIn_le_pqEdgeTotal n adj U Wopt
    have h2 := pqEdgeIn_le_pqEdgeTotal n adj U W
    have htot := hlow.trans hup
    zify [h1, h2] at htot ⊢; linarith
  · have h1 := pqEdgeIn_le_pqEdgeTotal n adj U Wopt
    have h2 := pqEdgeIn_le_pqEdgeTotal n adj U W
    have hcut_le : cutCap A src dst cap (pqCanonCut n U W) ≤ cutCap A src dst cap Sopt := by
      rw [pqCutCap_canonCut]
      suffices b * (pqEdgeTotal n adj U - pqEdgeIn n adj U W) + a * pqMaskCard n U W ≤
          b * (pqEdgeTotal n adj U - pqEdgeIn n adj U Wopt) + a * pqMaskCard n U Wopt from
        this.trans hlow
      zify [h1, h2] at hle ⊢; linarith
    have hCv : pqCanonCut n U W (2 + v) = true := by
      dsimp only [pqCanonCut]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ by omega)]
      simp [hUv, hWv]
    have hSopt_v := hmax (pqCanonCut n U W) rfl rfl hcut_le (2 + v) (by dsimp only [N, pqN]; omega)
      hCv
    simp only [Wopt, pqOptW, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    exact ⟨⟨hv, hUv⟩, hSopt_v⟩

/-- Boolean adjacency oracle on `ℕ × ℕ` induced by `H : SimpleGraph (Fin n)`. -/
noncomputable def adjH (n : ℕ) (H : SimpleGraph (Fin n)) (i j : ℕ) : Bool :=
  by classical exact if h : i < n ∧ j < n then decide (H.Adj ⟨i, h.1⟩ ⟨j, h.2⟩) else false

lemma adjH_def (n : ℕ) (H : SimpleGraph (Fin n)) (i j : ℕ) :
    adjH n H i j =
      (by classical exact if h : i < n ∧ j < n then decide (H.Adj ⟨i, h.1⟩ ⟨j, h.2⟩) else false) :=
  rfl

/-- Subgraph of `H` induced by a vertex indicator mask `U : ℕ → Bool`. -/
def induceMask (n : ℕ) (H : SimpleGraph (Fin n)) (U : ℕ → Bool) : SimpleGraph (Fin n) where
  Adj u v := H.Adj u v ∧ U u.1 = true ∧ U v.1 = true
  symm := ⟨fun _ _ ⟨hadj, hu, hv⟩ ↦ ⟨hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hadj, _⟩ ↦ H.loopless.irrefl _ hadj⟩

@[simp]
lemma induceMask_adj (n : ℕ) (H : SimpleGraph (Fin n)) (U : ℕ → Bool) (u v : Fin n) :
    (induceMask n H U).Adj u v ↔ H.Adj u v ∧ U u.1 = true ∧ U v.1 = true := Iff.rfl

lemma induceMask_le (n : ℕ) (H : SimpleGraph (Fin n)) (U : ℕ → Bool) :
    induceMask n H U ≤ H := fun _ _ h ↦ h.1

lemma induceMask_le_union (n : ℕ) (H : SimpleGraph (Fin n)) (U W : ℕ → Bool) :
    induceMask n H U ≤ induceMask n H (fun v ↦ U v || W v) :=
  fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h, by simp [hu], by simp [hv]⟩

lemma edgeSet_ncard_induceMask_sdiff (n : ℕ) (H : SimpleGraph (Fin n)) (U W : ℕ → Bool) :
    (induceMask n H (fun v ↦ U v || W v) \ induceMask n H U).edgeSet.ncard =
      pqEdgeIn n (adjH n H) U W := by
  classical
  let T := induceMask n H U
  let J := induceMask n H (fun v ↦ U v || W v)
  rw [← card_graphEdgeFinset, pqEdgeIn, length_filter_range_eq_card]
  refine (Finset.card_bij
    (fun k hk ↦ ⟨s(⟨k / n, Nat.div_lt_of_lt_mul (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩,
      ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero fun h0 ↦ by
        have hk' := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; simp [h0] at hk')⟩), by
      simp only [Finset.mem_filter, Finset.mem_range, pqEdgeValid, Bool.and_eq_true,
        decide_eq_true_eq] at hk
      simp [Sym2.mk_isDiag_iff, Fin.ext_iff]; omega⟩)
    ?_ ?_ ?_).symm
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, pqEdgeValid, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at hk
    rcases hk with ⟨hk, ⟨⟨⟨⟨_, hlt⟩, hadj⟩, hnot⟩, hu1⟩, hu2⟩
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
    have h1 : k / n < n := Nat.div_lt_of_lt_mul hk
    have h2 : k % n < n := Nat.mod_lt k hn
    have hadj' : H.Adj ⟨k / n, h1⟩ ⟨k % n, h2⟩ := by simpa [adjH, h1, h2] using hadj
    rw [mem_graphEdgeFinset_iff, SimpleGraph.mem_edgeSet]
    exact ⟨⟨hadj', hu1, hu2⟩, fun h ↦ by
      have h2' := h.2; simp [h2'.1, h2'.2] at hnot⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, pqEdgeValid, Bool.and_eq_true, decide_eq_true_eq] at hk₁ hk₂
    have hs := congrArg Subtype.val heq
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha : k₁ / n = k₂ / n := congrArg Fin.val h1
      have hb : k₁ % n = k₂ % n := congrArg Fin.val h2
      rw [← Nat.div_add_mod k₁ n, ← Nat.div_add_mod k₂ n, ha, hb]
    · have ha : k₁ / n = k₂ % n := congrArg Fin.val h1
      have hb : k₁ % n = k₂ / n := congrArg Fin.val h2
      omega
  · rintro ⟨e, he⟩ hmem
    rw [mem_graphEdgeFinset_iff] at hmem
    induction e using Sym2.ind with | _ u v =>
    change s(u, v) ∈ (J \ T).edgeSet at hmem
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj] at hmem
    have hne : u.1 ≠ v.1 := fun heq ↦ he (by simp [Fin.ext heq])
    have hadj : H.Adj u v ∧ (U u.1 || W u.1) = true ∧ (U v.1 || W v.1) = true ∧
        ¬ (U u.1 = true ∧ U v.1 = true) := by
      rcases hmem with ⟨⟨h, hu, hv⟩, hnot⟩
      exact ⟨h, hu, hv, fun ⟨h1, h2⟩ ↦ hnot ⟨h, h1, h2⟩⟩
    rcases lt_or_gt_of_ne hne with huv | hvu
    · refine ⟨u.1 * n + v.1, ?_, Subtype.ext ?_⟩
      · have hlt : u.1 * n + v.1 < n * n := by
          calc u.1 * n + v.1 < u.1 * n + n := by omega
            _ = (u.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n u.2
        have hd : (u.1 * n + v.1) / n = u.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt v.2, zero_add]
        have hm : (u.1 * n + v.1) % n = v.1 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
        have hadj_b : adjH n H u.1 v.1 = true := by simpa [adjH, u.2, v.2] using hadj.1
        have hnot_b : (U u.1 && U v.1) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hadj.2.2.2 (Bool.and_eq_true_iff.mp h)
        simp only [Finset.mem_filter, Finset.mem_range, pqEdgeValid, Bool.and_eq_true,
          decide_eq_true_eq, hd, hm, hlt, huv, hadj_b, hnot_b, hadj.2.1, hadj.2.2.1, and_self,
          Bool.not_false]
      · simp only [Sym2.eq_iff]; left
        exact ⟨Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt v.2, zero_add]),
          Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2])⟩
    · refine ⟨v.1 * n + u.1, ?_, Subtype.ext ?_⟩
      · have hlt : v.1 * n + u.1 < n * n := by
          calc v.1 * n + u.1 < v.1 * n + n := by omega
            _ = (v.1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n v.2
        have hd : (v.1 * n + u.1) / n = v.1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt u.2, zero_add]
        have hm : (v.1 * n + u.1) % n = u.1 := by
          rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
        have hadj_b : adjH n H v.1 u.1 = true := by simpa [adjH, v.2, u.2] using hadj.1.symm
        have hnot_b : (U v.1 && U u.1) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hadj.2.2.2 (Bool.and_eq_true_iff.mp h).symm
        simp only [Finset.mem_filter, Finset.mem_range, pqEdgeValid, Bool.and_eq_true,
          decide_eq_true_eq, hd, hm, hlt, hvu, hadj_b, hnot_b, hadj.2.1, hadj.2.2.1, and_self,
          Bool.not_false]
      · simp only [Sym2.eq_iff]; right
        exact ⟨Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ (by omega),
            Nat.div_eq_of_lt u.2, zero_add]),
          Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2])⟩

lemma pqMaskCard_eq_ncard {n : ℕ} (U W : ℕ → Bool) (hdisj : ∀ v < n, W v = true → U v = false) :
    pqMaskCard n U W = ({v : Fin n | W v.1 = true} : Set (Fin n)).ncard := by
  rw [pqMaskCard, length_filter_range_eq_card, ← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun v _ ↦ v.1) ?_ (fun _ _ _ _ h ↦ by ext; exact h) ?_).symm
  · intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
      Bool.not_eq_true']
    exact ⟨v.2, hdisj v.1 v.2 hv, hv⟩
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
      Bool.not_eq_true'] at hk
    exact ⟨⟨k, hk.1⟩, hk.2.2, rfl⟩

lemma edgeSet_ncard_le_sq {n : ℕ} (H : SimpleGraph (Fin n)) : H.edgeSet.ncard ≤ n * n := by
  have h := edgeSet_ncard_induceMask_sdiff n H (fun _ ↦ false) (fun _ ↦ true)
  have heq : induceMask n H (fun _ ↦ false) = ⊥ := by ext; simp [induceMask]
  have heq2 : induceMask n H (fun _ ↦ false || true) = H := by ext; simp [induceMask]
  rw [heq, heq2, sdiff_bot] at h
  rw [h, pqEdgeIn]
  exact (List.length_filter_le _ _).trans (by simp)

lemma optW_mem_support {n : ℕ} (H : SimpleGraph (Fin n)) (U : ℕ → Bool)
    {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n) :
    let Wopt := pqOptW n (adjH n H) U a b
    let J := induceMask n H (fun v ↦ U v || Wopt v)
    ∀ v : Fin n, Wopt v.1 = true → v ∈ J.support := by
  intro Wopt J v hv
  by_contra hnot
  let W' : ℕ → Bool := fun x ↦ Wopt x && decide (x ≠ v.1)
  have hedge : pqEdgeIn n (adjH n H) U W' = pqEdgeIn n (adjH n H) U Wopt := by
    rw [← edgeSet_ncard_induceMask_sdiff, ← edgeSet_ncard_induceMask_sdiff]
    congr 3; ext x y
    dsimp only [induceMask]
    simp only [Bool.or_eq_true, W', Bool.and_eq_true, decide_eq_true_eq, ne_eq]
    constructor
    · rintro ⟨h, hx, hy⟩; exact ⟨h, hx.imp id And.left, hy.imp id And.left⟩
    · rintro ⟨h, hx, hy⟩
      have hne_x : x ≠ v := fun hxv ↦ hnot ⟨y, by
        rw [← hxv]; exact ⟨h, by simpa [Bool.or_eq_true] using hx,
          by simpa [Bool.or_eq_true] using hy⟩⟩
      have hne_y : y ≠ v := fun hyv ↦ hnot ⟨x, by
        rw [← hyv]; exact ⟨h.symm, by simpa [Bool.or_eq_true] using hy,
          by simpa [Bool.or_eq_true] using hx⟩⟩
      exact ⟨h, hx.imp id (fun h1 ↦ ⟨h1, Fin.val_ne_of_ne hne_x⟩),
        hy.imp id (fun h1 ↦ ⟨h1, Fin.val_ne_of_ne hne_y⟩)⟩
  have hsub := (pqOptW_spec (adjH n H) U (a := a) hb).1
  have hcard : pqMaskCard n U W' + 1 = pqMaskCard n U Wopt := by
    rw [pqMaskCard_eq_ncard U W' (fun x _ hW ↦ hsub x (Bool.and_eq_true_iff.mp hW).1 |>.2),
      pqMaskCard_eq_ncard U Wopt (fun x _ hW ↦ (hsub x hW).2)]
    have hset : ({x : Fin n | Wopt x.1 = true} : Set (Fin n)) =
        insert v {x : Fin n | W' x.1 = true} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, W', Bool.and_eq_true,
        decide_eq_true_eq, ne_eq]
      by_cases hxv : x = v
      · subst hxv; simp [hv]
      · simp [hxv, Fin.val_ne_of_ne]
    rw [hset, Set.ncard_insert_of_notMem (by simp [W']) (Set.toFinite _)]
  have hopt := (pqOptW_spec (adjH n H) U (a := a) hb).2.1 W'
  rw [hedge, ← hcard] at hopt
  nlinarith

end PicardQueyranne

end Papers.arxiv_2503_15723
