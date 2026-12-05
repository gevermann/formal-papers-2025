module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, Fabrizio Caragiulo,
   "Modulated phases in Ising systems with long-range antiferromagnetic and short-range
   ferromagnetic interactions", arXiv:2503.16230 (v1), https://arxiv.org/abs/2503.16230. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16230.PeriodicBlocks
public import Papers.arxiv_2503_16230.Decoupling

/-!
# Modulated Block-Array Decomposition and Segment Coordinate Evaluation

This module formalizes the combinatorial decomposition of any even-length block array with bounded
non-optimal block sum into alternating defects and sufficiently long `hStar`-periodic runs, the
corresponding spin-state representation up to translation, and segment-offset coordinate evaluation
for `modulatedBlocks`.

## Main declarations

* `stateOfBlocks_rotate`: exact relation between `stateOfBlocks` before and after cyclic rotation
  of an even-length block array.
* `exists_modulatedBlocks_decomposition`: cyclic block-array decomposition into `≤ K₀ + 1` defects
  with total defect site count `≤ (1 + hStar) * K₀ + K₀ * M₀ * hStar` and periodic runs of length
  `≥ M₀`.
* `exists_state_modulatedBlocks_representation`: spin-state representation in `modulatedBlocks`
  normal form with `s = false`, preserving total energy.
* `segmentOffset`, `segmentOffset_add_le_sum`, `stateOfBlocks_modulatedBlocks_periodic_segment`:
  cumulative site offsets and periodic-segment spin formula for `modulatedBlocks`.

## Source correspondence

* Compiled lines 345–354 and 647–652 of `BraCar.tex`
  (`arXiv:2503.16230v1`): Definition 3.2 (decomposition into defects and maximal consecutive
  `hStar`-runs) and Theorem 3.8 (merging short `hStar`-runs into adjacent defects).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_16230

/-! ### Cyclic rotation of `stateOfBlocks` -/

private theorem list_getElem_append_comm {α : Type*} (L₁ L₂ : List α) (i : ℕ)
    (hi : i < (L₂ ++ L₁).length) :
    (L₂ ++ L₁)[i] =
      (L₁ ++ L₂)[(i + L₁.length) % (L₁ ++ L₂).length]'(Nat.mod_lt _ (by
        simp only [List.length_append] at hi ⊢; omega)) := by
  have hlen : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
  have hlen2 : (L₂ ++ L₁).length = L₂.length + L₁.length := List.length_append
  by_cases hlt : i < L₂.length
  · have hmod : (i + L₁.length) % (L₁ ++ L₂).length = L₁.length + i := by
      rw [hlen, Nat.mod_eq_of_lt (by omega)]; ring
    rw [List.getElem_append_left hlt,
      List.getElem_append_right (by omega : L₁.length ≤ (i + L₁.length) % (L₁ ++ L₂).length)]
    congr 1; omega
  · have hge : L₂.length ≤ i := by omega
    have hmod : (i + L₁.length) % (L₁ ++ L₂).length = i - L₂.length := by
      have hadd : i + L₁.length = (L₁ ++ L₂).length + (i - L₂.length) := by rw [hlen]; omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by rw [hlen2] at hi; omega)]
    rw [List.getElem_append_right hge]
    have hlt1 : (i + L₁.length) % (L₁ ++ L₂).length < L₁.length := by
      rw [hmod]; rw [hlen2] at hi; omega
    rw [List.getElem_append_left hlt1]
    congr 1; exact hmod.symm

private theorem list_map_xor_false (L : List Bool) : L.map (Bool.xor false) = L := by
  induction L with
  | nil => rfl
  | cons a t ih => cases a <;> simp [ih]

/-- Coordinate formula for `stateOfBlocks` after cyclically rotating an even-length block array
by `k` blocks. -/
theorem stateOfBlocks_rotate {h : List ℕ} (hev : Even h.length) (hpos : 0 < h.sum) (k : ℕ)
    (i : ZMod h.sum) :
    stateOfBlocks (h.drop k ++ h.take k) (ZMod.cast i) =
      Bool.xor (decide (Odd (h.take k).length))
        (stateOfBlocks h (i + ((h.take k).sum : ZMod h.sum))) := by
  have hsum : (h.drop k ++ h.take k).sum = h.sum := by
    rw [List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop]
  have : NeZero h.sum := ⟨hpos.ne'⟩
  have hpos' : 0 < (h.drop k ++ h.take k).sum := by omega
  have : NeZero (h.drop k ++ h.take k).sum := ⟨hpos'.ne'⟩
  let d := (h.take k).sum
  let b := decide (Odd (h.take k).length)
  have hcast_eq : (ZMod.cast i : ZMod (h.drop k ++ h.take k).sum) =
      ((i.val : ℕ) : ZMod (h.drop k ++ h.take k).sum) := ZMod.cast_eq_val i
  rw [hcast_eq, stateOfBlocks_apply, stateOfBlocks_apply]
  have hvL : ((i.val : ZMod (h.drop k ++ h.take k).sum)).val = i.val :=
    ZMod.val_natCast_of_lt (by rw [hsum]; exact ZMod.val_lt i)
  have hmod : (i + ((h.take k).sum : ZMod h.sum)).val = (i.val + d) % h.sum := by
    have : i + ((h.take k).sum : ZMod h.sum) = ((i.val + d : ℕ) : ZMod h.sum) := by
      dsimp only [d]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [this, ZMod.val_natCast]
  simp_rw [hvL, hmod]
  have hsplit_len : (h.take k).length + (h.drop k).length = h.length := by
    rw [← List.length_append, List.take_append_drop]
  have hev_iff : Even (h.take k).length ↔ Even (h.drop k).length := by
    obtain ⟨a, ha⟩ := hev
    rcases Nat.even_or_odd (h.take k).length with ht | ht <;>
      rcases Nat.even_or_odd (h.drop k).length with hd | hd
    · exact iff_of_true ht hd
    · exfalso; obtain ⟨c, hc⟩ := ht; obtain ⟨e, he⟩ := hd; omega
    · exfalso; obtain ⟨c, hc⟩ := ht; obtain ⟨e, he⟩ := hd; omega
    · exact iff_of_false (Nat.not_even_iff_odd.mpr ht) (Nat.not_even_iff_odd.mpr hd)
  have hb_not : (!b) = decide (Even (h.take k).length) := by
    rcases Nat.even_or_odd (h.take k).length with ht | ht
    · have hnot : ¬ Odd (h.take k).length := Nat.not_odd_iff_even.mpr ht
      simp only [b, decide_eq_false hnot, decide_eq_true ht, Bool.not_false]
    · have hnot : ¬ Even (h.take k).length := Nat.not_even_iff_odd.mpr ht
      simp only [b, decide_eq_true ht, decide_eq_false hnot, Bool.not_true]
  let L₁ := blocksBools true (h.take k)
  let L₂ := blocksBools (!b) (h.drop k)
  have hL₁_len : L₁.length = d := blocksBools_length true (h.take k)
  have hblocks_h : blocksBools true h = L₁ ++ L₂ := by
    conv_lhs => rw [← List.take_append_drop k h, blocksBools_append]
    simp [L₁, L₂, hb_not]
  have hblocks_rot : blocksBools true (h.drop k ++ h.take k) =
      (L₂ ++ L₁).map (Bool.xor b) := by
    rw [blocksBools_append]
    rcases Nat.even_or_odd (h.take k).length with ht | ht
    · have hd : Even (h.drop k).length := hev_iff.mp ht
      have hbF : b = false := decide_eq_false (Nat.not_odd_iff_even.mpr ht)
      rw [ite_eq_left_iff.mpr fun h' ↦ False.elim (h' hd)]
      simp only [L₁, L₂, hbF, Bool.not_false, List.map_append, list_map_xor_false]
    · have hnot : ¬ Even (h.take k).length := Nat.not_even_iff_odd.mpr ht
      have hd : ¬ Even (h.drop k).length := mt hev_iff.mpr hnot
      have hbT : b = true := decide_eq_true ht
      rw [ite_eq_right_iff.mpr fun h' ↦ False.elim (hd h')]
      simp only [L₁, L₂, hbT, Bool.not_true, blocksBools_not, List.map_append, List.map_map]
      have hcomp : (Bool.xor true ∘ (! ·)) = id := by funext x; cases x <;> rfl
      have hxor : Bool.xor true = (! ·) := by funext x; cases x <;> rfl
      rw [hcomp, List.map_id, hxor]
      congr 1
      exact blocksBools_not true (h.take k)
  have hlen_app : (L₁ ++ L₂).length = h.sum := by rw [← hblocks_h, blocksBools_length]
  have hi1 : i.val < (blocksBools true (h.drop k ++ h.take k)).length := by
    rw [blocksBools_length, hsum]; exact ZMod.val_lt i
  have hi2 : i.val < (L₂ ++ L₁).length := by
    rw [List.length_append, Nat.add_comm, ← List.length_append, hlen_app]; exact ZMod.val_lt i
  have hi2_map : i.val < ((L₂ ++ L₁).map (Bool.xor b)).length := by simpa using hi2
  have hL : (blocksBools true (h.drop k ++ h.take k))[i.val]'hi1 =
      Bool.xor b ((L₂ ++ L₁)[i.val]'hi2) := by
    have hopt : (blocksBools true (h.drop k ++ h.take k))[i.val]? =
        ((L₂ ++ L₁).map (Bool.xor b))[i.val]? := by rw [hblocks_rot]
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2_map] at hopt
    exact (Option.some.inj hopt).trans (List.getElem_map ..)
  have hiR1 : (i.val + d) % h.sum < (blocksBools true h).length := by
    rw [blocksBools_length]; exact Nat.mod_lt _ hpos
  have hiR2 : (i.val + L₁.length) % (L₁ ++ L₂).length < (L₁ ++ L₂).length :=
    Nat.mod_lt _ (by omega)
  have hR : (blocksBools true h)[(i.val + d) % h.sum]'hiR1 =
      (L₁ ++ L₂)[(i.val + L₁.length) % (L₁ ++ L₂).length]'hiR2 := by
    have hopt : (blocksBools true h)[(i.val + d) % h.sum]? =
        (L₁ ++ L₂)[(i.val + L₁.length) % (L₁ ++ L₂).length]? := by
      rw [hblocks_h, hL₁_len, hlen_app]
    rw [List.getElem?_eq_getElem hiR1, List.getElem?_eq_getElem hiR2] at hopt
    exact Option.some.inj hopt
  rw [hL, hR, list_getElem_append_comm L₁ L₂ i.val hi2]

/-! ### Pair-wise block-array decomposition -/

private def toPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: toPairs rest
  | _ => []

private def fromPairs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b) :: rest => a :: b :: fromPairs rest

private theorem even_drop_two {xs : List ℕ} {a b : ℕ} (hev : Even (a :: b :: xs).length) :
    Even xs.length := by
  simp only [List.length_cons] at hev; obtain ⟨k, hk⟩ := hev; exact ⟨k - 1, by omega⟩

private theorem fromPairs_toPairs : ∀ (h : List ℕ), Even h.length → fromPairs (toPairs h) = h
  | [], _ => rfl
  | [_], hev => by simp at hev
  | a :: b :: rest, hev => by
    simp only [toPairs, fromPairs, fromPairs_toPairs rest (even_drop_two hev)]

private theorem toPairs_length : ∀ (h : List ℕ), Even h.length → 2 * (toPairs h).length = h.length
  | [], _ => rfl
  | [_], hev => by simp at hev
  | a :: b :: rest, hev => by
    have ih := toPairs_length rest (even_drop_two hev)
    simp only [toPairs, List.length_cons]; omega

private theorem fromPairs_append (p₁ p₂ : List (ℕ × ℕ)) :
    fromPairs (p₁ ++ p₂) = fromPairs p₁ ++ fromPairs p₂ := by
  induction p₁ with
  | nil => rfl
  | cons p rest ih => simp [fromPairs, ih]

private theorem fromPairs_length (ps : List (ℕ × ℕ)) : (fromPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [fromPairs, ih]; ring

private theorem fromPairs_mem_pos {ps : List (ℕ × ℕ)} (hpos : ∀ b ∈ fromPairs ps, 0 < b)
    {p : ℕ × ℕ} (hp : p ∈ ps) : 0 < p.1 ∧ 0 < p.2 := by
  induction ps with
  | nil => simp at hp
  | cons x rest ih =>
    simp only [fromPairs, List.mem_cons] at hpos hp
    rcases hp with rfl | hp
    · exact ⟨hpos p.1 (Or.inl rfl), hpos p.2 (Or.inr (Or.inl rfl))⟩
    · exact ih (fun b hb ↦ hpos b (Or.inr (Or.inr hb))) hp

private theorem fromPairs_sum (ps : List (ℕ × ℕ)) :
    (fromPairs ps).sum = (ps.map fun p ↦ p.1 + p.2).sum := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [fromPairs, ih, Nat.add_assoc]

private theorem fromPairs_replicate (hStar n : ℕ) :
    fromPairs (List.replicate n (hStar, hStar)) = List.replicate (2 * n) hStar := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, fromPairs, ih, show 2 * (n + 1) = 1 + 1 + 2 * n by ring,
      List.replicate_add, List.replicate_add]; rfl

private theorem fromPairs_rotate {h : List ℕ} (hev : Even h.length) {r : ℕ}
    (hr : r ≤ (toPairs h).length) :
    fromPairs ((toPairs h).drop r ++ (toPairs h).take r) = h.drop (2 * r) ++ h.take (2 * r) := by
  have hlen : 2 * (toPairs h).length = h.length := toPairs_length h hev
  have hconcat : fromPairs ((toPairs h).take r) ++ fromPairs ((toPairs h).drop r) = h := by
    rw [← fromPairs_append, List.take_append_drop, fromPairs_toPairs h hev]
  have htake_len : (fromPairs ((toPairs h).take r)).length = (h.take (2 * r)).length := by
    rw [fromPairs_length, List.length_take, List.length_take, min_eq_left hr,
      min_eq_left (by omega : 2 * r ≤ h.length)]
  have heq : fromPairs ((toPairs h).take r) ++ fromPairs ((toPairs h).drop r) =
      h.take (2 * r) ++ h.drop (2 * r) := by
    rw [hconcat, List.take_append_drop]
  obtain ⟨htake, hdrop⟩ := List.append_inj heq htake_len
  rw [fromPairs_append, htake, hdrop]

private def pairNonopt (hStar : ℕ) (p : ℕ × ℕ) : ℕ :=
  (if p.1 = hStar then 0 else p.1) + (if p.2 = hStar then 0 else p.2)

private theorem sum_pairNonopt_toPairs (hStar : ℕ) :
    ∀ (h : List ℕ), Even h.length → ((toPairs h).map (pairNonopt hStar)).sum =
      (h.filter (· ≠ hStar)).sum
  | [], _ => rfl
  | [_], hev => by simp at hev
  | a :: b :: rest, hev => by
    have ih := sum_pairNonopt_toPairs hStar rest (even_drop_two hev)
    simp only [toPairs, List.map_cons, List.sum_cons, pairNonopt, ih]
    by_cases ha : a = hStar <;> by_cases hb : b = hStar <;>
      simp [ha, hb, Nat.add_assoc]

private theorem bad_pair_bounds (hStar : ℕ) {p : ℕ × ℕ} (hp1 : 0 < p.1) (hp2 : 0 < p.2)
    (hbad : p ≠ (hStar, hStar)) :
    1 ≤ pairNonopt hStar p ∧ p.1 + p.2 ≤ (1 + hStar) * pairNonopt hStar p := by
  by_cases h1 : p.1 = hStar <;> by_cases h2 : p.2 = hStar
  · exact False.elim (hbad (Prod.ext h1 h2))
  · simp only [pairNonopt, h1, ↓reduceIte, h2, zero_add]; exact ⟨hp2, by nlinarith⟩
  · simp only [pairNonopt, h1, ↓reduceIte, h2, add_zero]; exact ⟨hp1, by nlinarith⟩
  · simp only [pairNonopt, h1, ↓reduceIte, h2]; exact ⟨by omega, by nlinarith⟩

private theorem list_sum_map_le_sum_map {α : Type*} (L : List α) (f g : α → ℕ)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

private theorem list_sum_map_filter_le {α : Type*} (L : List α) (q : α → Bool) (f : α → ℕ) :
    ((L.filter q).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hq : q x = true
    · simp only [hq, ↓reduceIte, List.map_cons, List.sum_cons]; omega
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]; omega

private theorem list_filter_flatten_segments_fst {α : Type*}
    (L : List (List α × List α)) (q : α → Bool)
    (h1 : ∀ s ∈ L, ∀ p ∈ s.1, q p = true) (h2 : ∀ s ∈ L, ∀ p ∈ s.2, q p = false) :
    ((L.map fun s ↦ s.1 ++ s.2).flatten.filter q) = (L.map Prod.fst).flatten := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    have hs1 := h1 s (List.mem_cons_self ..)
    have hs2 := h2 s (List.mem_cons_self ..)
    simp only [List.map_cons, List.flatten_cons, List.filter_append,
      ih (fun t ht ↦ h1 t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ h2 t (List.mem_cons_of_mem _ ht))]
    rw [List.filter_eq_self.mpr hs1, List.filter_eq_nil_iff.mpr (fun p hp ↦ by simp [hs2 p hp]),
      List.append_nil]

private theorem list_filter_flatten_segments_snd {α : Type*}
    (L : List (List α × List α)) (q : α → Bool)
    (h1 : ∀ s ∈ L, ∀ p ∈ s.1, q p = false) (h2 : ∀ s ∈ L, ∀ p ∈ s.2, q p = true) :
    ((L.map fun s ↦ s.1 ++ s.2).flatten.filter q) = (L.map Prod.snd).flatten := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    have hs1 := h1 s (List.mem_cons_self ..)
    have hs2 := h2 s (List.mem_cons_self ..)
    simp only [List.map_cons, List.flatten_cons, List.filter_append,
      ih (fun t ht ↦ h1 t (List.mem_cons_of_mem _ ht))
        (fun t ht ↦ h2 t (List.mem_cons_of_mem _ ht))]
    rw [List.filter_eq_nil_iff.mpr (fun p hp ↦ by simp [hs1 p hp]), List.filter_eq_self.mpr hs2,
      List.nil_append]

private theorem list_rotate_eq_of_lt {α : Type*} (L : List α) {a : ℕ} (ha : a < L.length)
    {b : ℕ} (hb : b ≤ L.length) :
    let L' := L.drop a ++ L.take a
    L'.drop b ++ L'.take b = L.drop ((a + b) % L.length) ++ L.take ((a + b) % L.length) := by
  intro L'
  have hpos : 0 < L.length := lt_of_le_of_lt (Nat.zero_le a) ha
  have hL'_len : L'.length = L.length := by
    simp only [L', List.length_append, List.length_drop, List.length_take]; omega
  have hrot_len : ∀ (M : List α) (k : ℕ), k ≤ M.length → (M.drop k ++ M.take k).length = M.length :=
    fun M k hk ↦ by simp only [List.length_append, List.length_drop, List.length_take]; omega
  have hrot_get : ∀ (M : List α) (k : ℕ) (hk : k ≤ M.length) (i : ℕ) (hi : i < M.length),
      (M.drop k ++ M.take k)[i]'(by rw [hrot_len M k hk]; exact hi) =
        M[(i + k) % M.length]'(Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le i) hi)) := by
    intro M k hk i hi
    by_cases hlt : i < M.length - k
    · rw [List.getElem_append_left (by simp only [List.length_drop]; exact hlt), List.getElem_drop]
      congr 1; rw [Nat.add_comm k i, Nat.mod_eq_of_lt (by omega)]
    · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
      simp only [List.length_drop]; congr 1
      have hadd : i + k = M.length + (i - (M.length - k)) := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [hrot_len L' b (hL'_len.symm ▸ hb), hL'_len,
      hrot_len L ((a + b) % L.length) (Nat.mod_lt _ hpos).le]
  · have hiL : i < L.length := by rwa [hrot_len L' b (hL'_len.symm ▸ hb), hL'_len] at hi1
    rw [hrot_get L' b (hL'_len.symm ▸ hb) i (hL'_len.symm ▸ hiL),
      hrot_get L ((a + b) % L.length) (Nat.mod_lt _ hpos).le i hiL]
    have hmod_lt : (i + b) % L.length < L.length := Nat.mod_lt _ hpos
    have heq_idx : (i + b) % L'.length = (i + b) % L.length := by rw [hL'_len]
    simp_rw [heq_idx]
    change (L.drop a ++ L.take a)[(i + b) % L.length]'(by
      rw [hrot_len L a ha.le]; exact hmod_lt) = _
    rw [hrot_get L a ha.le ((i + b) % L.length) hmod_lt]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_comm i ((a + b) % L.length), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; ring

private def firstBadIdx (hStar : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => if p = (hStar, hStar) then firstBadIdx hStar rest + 1 else 0

private theorem firstBadIdx_lt (hStar : ℕ) (ps : List (ℕ × ℕ))
    (hex : ∃ p ∈ ps, p ≠ (hStar, hStar)) : firstBadIdx hStar ps < ps.length := by
  induction ps with
  | nil => obtain ⟨p, hp, _⟩ := hex; simp at hp
  | cons p rest ih =>
    simp only [firstBadIdx, List.length_cons]
    split_ifs with hp
    · obtain ⟨q, hq, hne⟩ := hex
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hne hp).elim
      · exact Nat.succ_lt_succ (ih ⟨q, hq, hne⟩)
    · exact Nat.zero_lt_succ _

private theorem drop_firstBadIdx_head (hStar : ℕ) (ps : List (ℕ × ℕ))
    (hex : ∃ p ∈ ps, p ≠ (hStar, hStar)) :
    ∀ p, (ps.drop (firstBadIdx hStar ps)).head? = some p → p ≠ (hStar, hStar) := by
  induction ps with
  | nil => obtain ⟨p, hp, _⟩ := hex; simp at hp
  | cons x rest ih =>
    simp only [firstBadIdx]
    split_ifs with hx
    · obtain ⟨q, hq, hne⟩ := hex
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hne hx).elim
      · rw [List.drop_succ_cons]; exact ih ⟨q, hq, hne⟩
    · simp only [List.drop_zero, List.head?_cons, Option.some.injEq]
      intro p hp; subst hp; exact hx

private def takeBad (hStar : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | p :: rest =>
    if p = (hStar, hStar) then ([], p :: rest)
    else let res := takeBad hStar rest; (p :: res.1, res.2)

private def takeGood (hStar : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | p :: rest =>
    if p = (hStar, hStar) then let res := takeGood hStar rest; (p :: res.1, res.2)
    else ([], p :: rest)

private theorem takeBad_append (hStar : ℕ) (L : List (ℕ × ℕ)) :
    (takeBad hStar L).1 ++ (takeBad hStar L).2 = L := by
  induction L with
  | nil => rfl
  | cons p rest ih => simp only [takeBad]; split_ifs <;> simp [ih]

private theorem takeBad_mem (hStar : ℕ) (L : List (ℕ × ℕ)) :
    ∀ p ∈ (takeBad hStar L).1, p ≠ (hStar, hStar) := by
  induction L with
  | nil => simp [takeBad]
  | cons p rest ih =>
    simp only [takeBad]
    split_ifs with h
    · simp
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h
      · exact ih q hq

private theorem takeGood_append (hStar : ℕ) (L : List (ℕ × ℕ)) :
    (takeGood hStar L).1 ++ (takeGood hStar L).2 = L := by
  induction L with
  | nil => rfl
  | cons p rest ih => simp only [takeGood]; split_ifs <;> simp [ih]

private theorem takeGood_mem (hStar : ℕ) (L : List (ℕ × ℕ)) :
    ∀ p ∈ (takeGood hStar L).1, p = (hStar, hStar) := by
  induction L with
  | nil => simp [takeGood]
  | cons p rest ih =>
    simp only [takeGood]
    split_ifs with h
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h
      · exact ih q hq
    · simp

private theorem takeGood_snd_head (hStar : ℕ) (L : List (ℕ × ℕ)) :
    ∀ q, (takeGood hStar L).2.head? = some q → q ≠ (hStar, hStar) := by
  induction L with
  | nil => simp [takeGood]
  | cons p rest ih =>
    simp only [takeGood]
    split_ifs with hp
    · exact ih
    · simp only [List.head?_cons, Option.some.injEq]; intro q hq; subst hq; exact hp

private def splitSegments (hStar : ℕ) (L : List (ℕ × ℕ)) :
    List (List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  match L with
  | [] => []
  | p :: rest =>
    if p = (hStar, hStar) then []
    else
      let bg := takeBad hStar (p :: rest)
      let gs := takeGood hStar bg.2
      (bg.1, gs.1) :: splitSegments hStar gs.2
termination_by L.length
decreasing_by
  have h1 := congrArg List.length (takeBad_append hStar (p :: rest))
  have h2 := congrArg List.length (takeGood_append hStar (takeBad hStar (p :: rest)).2)
  have hpos : 1 ≤ (takeBad hStar (p :: rest)).1.length := by simp [takeBad, *]
  simp only [List.length_append] at h1 h2
  omega

private theorem splitSegments_props (hStar : ℕ) (n : ℕ) :
    ∀ (L : List (ℕ × ℕ)), L.length = n →
      (∀ p, L.head? = some p → p ≠ (hStar, hStar)) →
      let segs := splitSegments hStar L
      (segs.map fun s ↦ s.1 ++ s.2).flatten = L ∧
      ∀ s ∈ segs, 1 ≤ s.1.length ∧ (∀ p ∈ s.1, p ≠ (hStar, hStar)) ∧
        (∀ p ∈ s.2, p = (hStar, hStar)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hn hhead
    cases L with
    | nil => simp [splitSegments]
    | cons p rest =>
      have hp : p ≠ (hStar, hStar) := hhead p rfl
      have hsplit : splitSegments hStar (p :: rest) =
          (let bg := takeBad hStar (p :: rest)
           let gs := takeGood hStar bg.2
           (bg.1, gs.1) :: splitSegments hStar gs.2) := by rw [splitSegments]; simp [hp]
      let bg := takeBad hStar (p :: rest)
      let gs := takeGood hStar bg.2
      have hlen_bg : bg.1.length + bg.2.length = (p :: rest).length := by
        simpa [bg] using congrArg List.length (takeBad_append hStar (p :: rest))
      have hlen_gs : gs.1.length + gs.2.length = bg.2.length := by
        simpa [gs] using congrArg List.length (takeGood_append hStar bg.2)
      have hpos_bg : 1 ≤ bg.1.length := by simp [bg, takeBad, hp]
      have hlt : gs.2.length < n := by rw [← hn]; omega
      obtain ⟨ih_flat, ih_mem⟩ :=
        ih gs.2.length hlt gs.2 rfl (takeGood_snd_head hStar bg.2)
      dsimp only; rw [hsplit]
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        rw [ih_flat]; change bg.1 ++ (gs.1 ++ gs.2) = p :: rest
        rw [takeGood_append, takeBad_append]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact ⟨hpos_bg, takeBad_mem hStar (p :: rest), takeGood_mem hStar bg.2⟩
        · exact ih_mem s hs

private def mergeSegs (q₀ : ℕ) :
    List (ℕ × ℕ) → List (List (ℕ × ℕ) × List (ℕ × ℕ)) → List (List (ℕ × ℕ) × ℕ)
  | _, [] => []
  | acc, (B, G) :: rest =>
    if q₀ ≤ G.length then (acc ++ B, 2 * G.length) :: mergeSegs q₀ [] rest
    else mergeSegs q₀ (acc ++ B ++ G) rest

private theorem mergeSegs_cons (q₀ : ℕ) (acc : List (ℕ × ℕ)) (B G : List (ℕ × ℕ))
    (rest : List (List (ℕ × ℕ) × List (ℕ × ℕ))) :
    mergeSegs q₀ acc ((B, G) :: rest) =
      if q₀ ≤ G.length then (acc ++ B, 2 * G.length) :: mergeSegs q₀ [] rest
      else mergeSegs q₀ (acc ++ B ++ G) rest := rfl

private theorem mergeSegs_nil (q₀ : ℕ) (acc : List (ℕ × ℕ)) :
    mergeSegs q₀ acc [] = [] := rfl

private theorem mergeSegs_props (hStar q₀ : ℕ) (segs : List (List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hne : segs ≠ []) (hlast : q₀ ≤ (segs.getLast hne).2.length)
    (hgood : ∀ s ∈ segs, ∀ p ∈ s.2, p = (hStar, hStar)) :
    ∀ acc : List (ℕ × ℕ),
      let res := mergeSegs q₀ acc segs
      1 ≤ res.length ∧ res.length ≤ segs.length ∧
      (∀ item ∈ res, 2 * q₀ ≤ item.2 ∧ Even item.2) ∧
      (res.map fun item ↦ (fromPairs item.1).sum).sum ≤
        (fromPairs acc).sum + (segs.map fun s ↦ (fromPairs s.1).sum).sum +
        (segs.length - 1) * (2 * q₀ * hStar) ∧
      (res.map fun item ↦ fromPairs item.1 ++ List.replicate item.2 hStar).flatten =
        fromPairs (acc ++ (segs.map fun s ↦ s.1 ++ s.2).flatten) ∧
      (∀ item ∈ res, ∀ p ∈ item.1, p ∈ acc ∨ ∃ s ∈ segs, p ∈ s.1 ∨ p ∈ s.2) := by
  induction segs with
  | nil => exact (hne rfl).elim
  | cons s rest ih =>
    intro acc; rcases s with ⟨B, G⟩
    have hG_rep : G = List.replicate G.length (hStar, hStar) :=
      List.eq_replicate_iff.mpr ⟨rfl, hgood (B, G) (List.mem_cons_self ..)⟩
    have hG_from : fromPairs G = List.replicate (2 * G.length) hStar := by
      rw [hG_rep, fromPairs_replicate, List.length_replicate]
    cases rest with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      dsimp only
      rw [mergeSegs_cons, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlast)), mergeSegs_nil]
      refine ⟨by simp, by simp, fun item hi ↦ ?_, ?_, ?_, fun item hi p hp ↦ ?_⟩
      · simp only [List.mem_singleton] at hi; subst hi; exact ⟨by omega, even_two_mul _⟩
      · simp [fromPairs_append]
      · simp [fromPairs_append, List.append_assoc, hG_from]
      · simp only [List.mem_singleton] at hi; subst hi
        rcases List.mem_append.mp hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr ⟨(B, G), List.mem_cons_self .., Or.inl hp⟩
    | cons s₂ rest' =>
      have hne' : s₂ :: rest' ≠ [] := by simp
      have hlast' : q₀ ≤ ((s₂ :: rest').getLast hne').2.length := by
        simpa [List.getLast_cons hne'] using hlast
      have hgood' : ∀ s ∈ s₂ :: rest', ∀ p ∈ s.2, p = (hStar, hStar) :=
        fun s hs ↦ hgood s (List.mem_cons_of_mem _ hs)
      by_cases hG_big : q₀ ≤ G.length
      · obtain ⟨ih_l1, ih_l2, ih_per, ih_sum, ih_flat, ih_mem⟩ := ih hne' hlast' hgood' []
        dsimp only at ih_l1 ih_l2 ih_per ih_sum ih_flat ih_mem ⊢
        rw [mergeSegs_cons, ite_eq_left_iff.mpr fun h ↦ False.elim (h hG_big)]
        refine ⟨by simp, by simp only [List.length_cons] at ih_l2 ⊢; omega, fun item hi ↦ ?_,
          ?_, ?_, fun item hi p hp ↦ ?_⟩
        · rcases List.mem_cons.mp hi with rfl | hi
          · exact ⟨by omega, even_two_mul _⟩
          · exact ih_per item hi
        · simp only [List.map_cons, List.sum_cons, fromPairs_append, List.sum_append,
            fromPairs, List.sum_nil, zero_add, List.length_cons] at ih_sum ⊢
          have hmul : (rest'.length + 1 - 1) * (2 * q₀ * hStar) ≤
              (rest'.length + 1 + 1 - 1) * (2 * q₀ * hStar) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        · simp only [List.map_cons, List.flatten_cons, fromPairs_append, List.append_assoc,
            List.nil_append, ← hG_from] at ih_flat ⊢
          rw [ih_flat]
        · rcases List.mem_cons.mp hi with rfl | hi
          · rcases List.mem_append.mp hp with hp | hp
            · exact Or.inl hp
            · exact Or.inr ⟨(B, G), List.mem_cons_self .., Or.inl hp⟩
          · rcases ih_mem item hi p hp with hp | ⟨s, hs, hps⟩
            · simp at hp
            · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hps⟩
      · obtain ⟨ih_l1, ih_l2, ih_per, ih_sum, ih_flat, ih_mem⟩ :=
          ih hne' hlast' hgood' (acc ++ B ++ G)
        dsimp only at ih_l1 ih_l2 ih_per ih_sum ih_flat ih_mem ⊢
        rw [mergeSegs_cons, ite_eq_right_iff.mpr fun h ↦ False.elim (hG_big h)]
        refine ⟨ih_l1, ih_l2.trans (by simp), ih_per, ?_, ?_, fun item hi p hp ↦ ?_⟩
        · have hGsum : (fromPairs G).sum ≤ 2 * q₀ * hStar := by
            rw [hG_from, List.sum_replicate, smul_eq_mul]
            exact Nat.mul_le_mul_right hStar (by omega)
          simp only [fromPairs_append, List.sum_append, List.map_cons, List.sum_cons,
            List.length_cons] at ih_sum ⊢
          have hmul : 2 * q₀ * hStar + (rest'.length + 1 - 1) * (2 * q₀ * hStar) =
              (rest'.length + 1 + 1 - 1) * (2 * q₀ * hStar) := by
            rw [show rest'.length + 1 + 1 - 1 = (rest'.length + 1 - 1) + 1 by omega,
              Nat.add_mul, Nat.one_mul, Nat.add_comm]
          omega
        · rw [ih_flat]; simp only [List.map_cons, List.flatten_cons, List.append_assoc]
        · rcases ih_mem item hi p hp with hp | ⟨s, hs, hps⟩
          · simp only [List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · exact Or.inl hp
            · exact Or.inr ⟨(B, G), List.mem_cons_self .., Or.inl hp⟩
            · exact Or.inr ⟨(B, G), List.mem_cons_self .., Or.inr hp⟩
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hps⟩

private theorem sum_fromPairs_fst (L : List (List (ℕ × ℕ) × List (ℕ × ℕ))) :
    (L.map fun s ↦ (fromPairs s.1).sum).sum =
      ((L.map Prod.fst).flatten.map fun p ↦ p.1 + p.2).sum := by
  induction L with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append, List.sum_append]
    rw [fromPairs_sum, ih]

/-- Decomposition of an even-length block list with bounded non-optimal block sum into alternating
defects and `hStar`-periodic runs of at least `M₀` blocks after an even cyclic rotation. -/
theorem exists_modulatedBlocks_decomposition {hStar K₀ M₀ : ℕ} (hhStar : 0 < hStar)
    (hM₀_even : Even M₀) (hM₀_ge : 2 ≤ M₀) {h : List ℕ} (hev : Even h.length)
    (hpos : ∀ b ∈ h, 0 < b) (hnonopt : (h.filter (· ≠ hStar)).sum ≤ K₀)
    (hbig : (1 + hStar) * K₀ + K₀ * M₀ * hStar < h.sum)
    (hM₀_sum : M₀ * hStar ≤ h.sum) :
    ∃ (k : ℕ) (defects : List (List ℕ)) (periodicCounts : List ℕ),
      k < h.length ∧ Even k ∧
      defects.length = periodicCounts.length ∧ 1 ≤ defects.length ∧
      defects.length ≤ K₀ + 1 ∧
      (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ M ∈ periodicCounts, Even M ∧ M₀ ≤ M) ∧
      (defects.map List.sum).sum ≤ (1 + hStar) * K₀ + K₀ * M₀ * hStar ∧
      h.drop k ++ h.take k = modulatedBlocks hStar defects periodicCounts := by
  let ps := toPairs h
  have hps_from : fromPairs ps = h := fromPairs_toPairs h hev
  have hps_len : 2 * ps.length = h.length := toPairs_length h hev
  have hps_pos : ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2 :=
    fun p hp ↦ fromPairs_mem_pos (by rwa [hps_from]) hp
  by_cases hex_bad : ∃ p ∈ ps, p ≠ (hStar, hStar)
  · have hps_ne_pos : 0 < ps.length := by
      obtain ⟨p₀, hp₀, _⟩ := hex_bad; exact List.length_pos_of_ne_nil (List.ne_nil_of_mem hp₀)
    have hnonopt_ps : (ps.map (pairNonopt hStar)).sum ≤ K₀ := by
      simpa [ps, sum_pairNonopt_toPairs hStar h hev] using hnonopt
    have hbad_count_le : (ps.filter (· ≠ (hStar, hStar))).length ≤ K₀ := by
      have h1 : (ps.filter (· ≠ (hStar, hStar))).length ≤
          ((ps.filter (· ≠ (hStar, hStar))).map (pairNonopt hStar)).sum := by
        rw [show (ps.filter (· ≠ (hStar, hStar))).length =
            ((ps.filter (· ≠ (hStar, hStar))).map (fun _ ↦ 1)).sum by simp]
        refine list_sum_map_le_sum_map _ _ _ fun p hp ↦ ?_
        rw [List.mem_filter] at hp
        exact (bad_pair_bounds hStar (hps_pos p hp.1).1 (hps_pos p hp.1).2
          (by simpa using hp.2)).1
      exact h1.trans ((list_sum_map_filter_le ps _ (pairNonopt hStar)).trans hnonopt_ps)
    have hbad_sum_le : ((ps.filter (· ≠ (hStar, hStar))).map (fun p ↦ p.1 + p.2)).sum ≤
        (1 + hStar) * K₀ := by
      have h1 : ((ps.filter (· ≠ (hStar, hStar))).map (fun p ↦ p.1 + p.2)).sum ≤
          (1 + hStar) * ((ps.filter (· ≠ (hStar, hStar))).map (pairNonopt hStar)).sum := by
        rw [← List.sum_map_mul_left]
        refine list_sum_map_le_sum_map _ _ _ fun p hp ↦ ?_
        rw [List.mem_filter] at hp
        exact (bad_pair_bounds hStar (hps_pos p hp.1).1 (hps_pos p hp.1).2
          (by simpa using hp.2)).2
      exact h1.trans (Nat.mul_le_mul_left _
        ((list_sum_map_filter_le ps _ (pairNonopt hStar)).trans hnonopt_ps))
    let r₁ := firstBadIdx hStar ps
    have hr₁ : r₁ < ps.length := firstBadIdx_lt hStar ps hex_bad
    let ps' := ps.drop r₁ ++ ps.take r₁
    have hps'_len : ps'.length = ps.length := by
      simp only [ps', List.length_append, List.length_drop, List.length_take]; omega
    have hps'_head : ∀ p, ps'.head? = some p → p ≠ (hStar, hStar) := fun p hp ↦ by
      have hdne : ps.drop r₁ ≠ [] := fun h0 ↦ by
        have := congrArg List.length h0
        simp only [List.length_drop, List.length_nil] at this; omega
      have hhead : ps'.head? = (ps.drop r₁).head? := by
        cases hdrop : ps.drop r₁ with
        | nil => exact (hdne hdrop).elim
        | cons x xs => simp [ps', hdrop]
      rw [hhead] at hp; exact drop_firstBadIdx_head hStar ps hex_bad p hp
    let segs := splitSegments hStar ps'
    obtain ⟨hsegs_flat, hsegs_mem⟩ := splitSegments_props hStar ps'.length ps' rfl hps'_head
    have hsegs_flat' : (segs.map fun s ↦ s.1 ++ s.2).flatten = ps' := hsegs_flat
    have hsegs_ne : segs ≠ [] := fun h0 ↦ by
      have hlen0 : (segs.map fun s ↦ s.1 ++ s.2).flatten.length = 0 := by rw [h0]; simp
      rw [hsegs_flat'] at hlen0; omega
    have hsegs_filt_bad : ps'.filter (· ≠ (hStar, hStar)) = (segs.map Prod.fst).flatten := by
      conv_lhs => rw [← hsegs_flat']
      exact list_filter_flatten_segments_fst segs _
        (fun s hs p hp ↦ by simpa using (hsegs_mem s hs).2.1 p hp)
        (fun s hs p hp ↦ by simpa using (hsegs_mem s hs).2.2 p hp)
    have hsegs_filt_good : ps'.filter (· == (hStar, hStar)) = (segs.map Prod.snd).flatten := by
      conv_lhs => rw [← hsegs_flat']
      exact list_filter_flatten_segments_snd segs _
        (fun s hs p hp ↦ by simpa using (hsegs_mem s hs).2.1 p hp)
        (fun s hs p hp ↦ by simpa using (hsegs_mem s hs).2.2 p hp)
    have hperm_ps' : ps'.Perm ps := List.perm_append_comm.trans (by rw [List.take_append_drop])
    have hsum_segs_bad :
        (segs.map fun s ↦ s.1.length).sum = (ps.filter (· ≠ (hStar, hStar))).length := by
      have h1 := congrArg List.length hsegs_filt_bad
      rw [List.length_flatten, List.map_map] at h1
      exact h1.symm.trans (hperm_ps'.filter _).length_eq
    have hsum_segs_good :
        (segs.map fun s ↦ s.2.length).sum = (ps.filter (· == (hStar, hStar))).length := by
      have h1 := congrArg List.length hsegs_filt_good
      rw [List.length_flatten, List.map_map] at h1
      exact h1.symm.trans (hperm_ps'.filter _).length_eq
    have hsegs_len_le : segs.length ≤ K₀ := by
      have h1 : segs.length ≤ (segs.map fun s ↦ s.1.length).sum := by
        rw [show segs.length = (segs.map (fun _ ↦ 1)).sum by simp]
        exact list_sum_map_le_sum_map segs _ _ fun s hs ↦ (hsegs_mem s hs).1
      omega
    have hps_sum_split : (ps.map fun p ↦ p.1 + p.2).sum =
        ((ps.filter (· ≠ (hStar, hStar))).map (fun p ↦ p.1 + p.2)).sum +
        (ps.filter (· == (hStar, hStar))).length * (2 * hStar) := by
      have hgen : ∀ L : List (ℕ × ℕ), (L.map fun p ↦ p.1 + p.2).sum =
          ((L.filter (· ≠ (hStar, hStar))).map (fun p ↦ p.1 + p.2)).sum +
          (L.filter (· == (hStar, hStar))).length * (2 * hStar) := fun L ↦ by
        induction L with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases hx : x = (hStar, hStar)
          · subst hx; simp [ih]; ring
          · simp [hx, ih]; ring
      exact hgen ps
    obtain ⟨q₀, hq₀⟩ := hM₀_even
    have hM₀_q₀ : M₀ = 2 * q₀ := by omega
    have hgood_big : K₀ * q₀ < (ps.filter (· == (hStar, hStar))).length := by
      have hsum_eq : h.sum = (ps.map fun p ↦ p.1 + p.2).sum := by rw [← hps_from, fromPairs_sum]
      rw [hsum_eq, hps_sum_split] at hbig
      have hmul_lt : K₀ * q₀ * (2 * hStar) <
          (ps.filter (· == (hStar, hStar))).length * (2 * hStar) := by
        have heq : K₀ * M₀ * hStar = K₀ * q₀ * (2 * hStar) := by rw [hM₀_q₀]; ring
        omega
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hex_seg_big : ∃ (i : ℕ) (hi : i < segs.length), q₀ ≤ (segs[i]'hi).2.length := by
      by_contra hall
      push Not at hall
      have hle : (segs.map fun s ↦ s.2.length).sum ≤ segs.length * q₀ := by
        rw [show segs.length * q₀ = (segs.map (fun _ ↦ q₀)).sum by simp]
        exact list_sum_map_le_sum_map segs _ _ fun s hs ↦ by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
          exact (hall i hi).le
      have hle2 : segs.length * q₀ ≤ K₀ * q₀ := Nat.mul_le_mul_right q₀ hsegs_len_le
      omega
    obtain ⟨idx, hidx, hseg_big⟩ := hex_seg_big
    let segs_rot := segs.drop (idx + 1) ++ segs.take (idx + 1)
    have hsegs_rot_len_eq : segs_rot.length = segs.length := by
      simp only [segs_rot, List.length_append, List.length_drop, List.length_take]; omega
    have hsegs_rot_ne : segs_rot ≠ [] := by
      intro h0; have := congrArg List.length h0; simp only [List.length_nil] at this; omega
    have hsegs_rot_last : q₀ ≤ (segs_rot.getLast hsegs_rot_ne).2.length := by
      have htake_ne : segs.take (idx + 1) ≠ [] := fun h0 ↦ by
        have := congrArg List.length h0
        simp only [List.length_take, List.length_nil] at this; omega
      rw [List.getLast_append_of_ne_nil _ htake_ne, List.getLast_eq_getElem]
      have hlen_t : (segs.take (idx + 1)).length = idx + 1 := List.length_take_of_le hidx
      have hidx_t : (segs.take (idx + 1)).length - 1 < (segs.take (idx + 1)).length := by omega
      have heq_t : (segs.take (idx + 1))[(segs.take (idx + 1)).length - 1]'hidx_t =
          segs[idx]'hidx := by rw [List.getElem_take]; congr 1; omega
      rw [heq_t]; exact hseg_big
    have hsegs_rot_mem : ∀ s ∈ segs_rot, s ∈ segs := fun s hs ↦ by
      rcases List.mem_append.mp hs with h1 | h2
      · exact List.mem_of_mem_drop h1
      · exact List.mem_of_mem_take h2
    have hsegs_rot_len : segs_rot.length ≤ K₀ := by omega
    let res := mergeSegs q₀ [] segs_rot
    obtain ⟨hres_l1, hres_l2, hres_per, hres_sum, hres_flat, hres_mem⟩ :=
      mergeSegs_props hStar q₀ segs_rot hsegs_rot_ne hsegs_rot_last
        (fun s hs ↦ (hsegs_mem s (hsegs_rot_mem s hs)).2.2) []
    let defects := res.map fun item ↦ fromPairs item.1
    let periodicCounts := res.map Prod.snd
    let r₂ := ((segs.take (idx + 1)).map fun s ↦ s.1 ++ s.2).flatten.length
    have hr₂_le : r₂ ≤ ps'.length := by
      dsimp only [r₂]
      rw [← hsegs_flat']
      conv_rhs => rw [← List.take_append_drop (idx + 1) segs]
      rw [List.map_append, List.flatten_append, List.length_append]
      exact Nat.le_add_right _ _
    have hps''_eq : (segs_rot.map fun s ↦ s.1 ++ s.2).flatten = ps'.drop r₂ ++ ps'.take r₂ := by
      have hsplit : ps' = ((segs.take (idx + 1)).map fun s ↦ s.1 ++ s.2).flatten ++
          ((segs.drop (idx + 1)).map fun s ↦ s.1 ++ s.2).flatten := by
        conv_lhs => rw [← hsegs_flat', ← List.take_append_drop (idx + 1) segs]
        rw [List.map_append, List.flatten_append]
      have hdrop_eq : ps'.drop r₂ = ((segs.drop (idx + 1)).map fun s ↦ s.1 ++ s.2).flatten := by
        conv_lhs => rw [hsplit]; exact List.drop_left' rfl
      have htake_eq : ps'.take r₂ = ((segs.take (idx + 1)).map fun s ↦ s.1 ++ s.2).flatten := by
        conv_lhs => rw [hsplit]; exact List.take_left' rfl
      rw [hdrop_eq, htake_eq]; simp [segs_rot, List.map_append, List.flatten_append]
    let r_tot := (r₁ + r₂) % ps.length
    have hr_tot_lt : r_tot < ps.length := Nat.mod_lt _ hps_ne_pos
    have hrot_ps :
        (segs_rot.map fun s ↦ s.1 ++ s.2).flatten = ps.drop r_tot ++ ps.take r_tot := by
      rw [hps''_eq]; exact list_rotate_eq_of_lt ps hr₁ (hps'_len ▸ hr₂_le)
    have hmod_eq : h.drop (2 * r_tot) ++ h.take (2 * r_tot) =
        modulatedBlocks hStar defects periodicCounts := by
      rw [← fromPairs_rotate hev hr_tot_lt.le, ← hrot_ps]
      have hfl : fromPairs ([] ++ (segs_rot.map fun s ↦ s.1 ++ s.2).flatten) =
          (res.map fun item ↦ fromPairs item.1 ++ List.replicate item.2 hStar).flatten :=
        hres_flat.symm
      rw [modulatedBlocks_def]
      simpa [defects, periodicCounts, List.zipWith_map_left, List.zipWith_map_right] using hfl
    have hbad_segs_rot : (segs_rot.map fun s ↦ (fromPairs s.1).sum).sum ≤ (1 + hStar) * K₀ := by
      have hperm_segs : segs_rot.Perm segs :=
        List.perm_append_comm.trans (by rw [List.take_append_drop])
      rw [(hperm_segs.map _).sum_eq, sum_fromPairs_fst, ← hsegs_filt_bad,
        ((hperm_ps'.filter _).map _).sum_eq]
      exact hbad_sum_le
    refine ⟨2 * r_tot, defects, periodicCounts, by omega, even_two_mul _, by simp [defects,
      periodicCounts], by simp only [defects, List.length_map]; exact hres_l1,
      by simp only [defects, List.length_map]
         exact (hres_l2.trans hsegs_rot_len).trans (by omega),
      ?_, ?_, ?_, hmod_eq⟩
    · intro D hD
      simp only [defects, List.mem_map] at hD
      obtain ⟨item, hitem, rfl⟩ := hD
      refine ⟨by rw [fromPairs_length]; exact even_two_mul _, fun b hb ↦ ?_⟩
      have hpair_pos : ∀ p ∈ item.1, 0 < p.1 ∧ 0 < p.2 := fun p hp ↦ by
        rcases hres_mem item hitem p hp with hnil | ⟨s, hs, hps⟩
        · simp at hnil
        · have hmem_ps' : p ∈ ps' := by
            rw [← hsegs_flat']
            exact List.mem_flatten.mpr ⟨s.1 ++ s.2, List.mem_map.mpr ⟨s, hsegs_rot_mem s hs, rfl⟩,
              List.mem_append.mpr hps⟩
          exact hps_pos p (hperm_ps'.mem_iff.mp hmem_ps')
      have hmem_from : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, 0 < p.1 ∧ 0 < p.2) →
          ∀ x ∈ fromPairs L, 0 < x := fun L hL x hx ↦ by
        induction L with
        | nil => simp [fromPairs] at hx
        | cons y ys ih =>
          simp only [fromPairs, List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact (hL y (List.mem_cons_self ..)).1
          · exact (hL y (List.mem_cons_self ..)).2
          · exact ih (fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)) hx
      exact hmem_from item.1 hpair_pos b hb
    · intro M hM
      simp only [periodicCounts, List.mem_map] at hM
      obtain ⟨item, hitem, rfl⟩ := hM
      exact ⟨(hres_per item hitem).2, by rw [hM₀_q₀]; exact (hres_per item hitem).1⟩
    · have hsum_def : (defects.map List.sum).sum =
          (res.map fun item ↦ (fromPairs item.1).sum).sum := by
        simp [defects, Function.comp_def]
      rw [hsum_def]
      have hres_sum' : (res.map fun item ↦ (fromPairs item.1).sum).sum ≤
          (segs_rot.map fun s ↦ (fromPairs s.1).sum).sum +
            (segs_rot.length - 1) * (2 * q₀ * hStar) := by
        simpa [fromPairs] using hres_sum
      have hmul : (segs_rot.length - 1) * (2 * q₀ * hStar) ≤ K₀ * M₀ * hStar := by
        rw [hM₀_q₀]
        calc (segs_rot.length - 1) * (2 * q₀ * hStar)
            ≤ K₀ * (2 * q₀ * hStar) := Nat.mul_le_mul_right _ (by omega)
          _ = K₀ * (2 * q₀) * hStar := by ring
      omega
  · push Not at hex_bad
    have hps_rep : ps = List.replicate ps.length (hStar, hStar) :=
      List.eq_replicate_iff.mpr ⟨rfl, hex_bad⟩
    have hh_rep : h = List.replicate h.length hStar := by
      rw [← hps_from, hps_rep, fromPairs_replicate, List.length_replicate, hps_len]
    have hsum_h : h.sum = h.length * hStar := by
      conv_lhs => rw [hh_rep, List.sum_replicate, smul_eq_mul]
    have hM₀_le : M₀ ≤ h.length := by
      rw [hsum_h] at hM₀_sum
      exact Nat.le_of_mul_le_mul_right hM₀_sum hhStar
    have hh_pos : 0 < h.length := by omega
    refine ⟨0, [[]], [h.length], hh_pos, ⟨0, rfl⟩, rfl, le_rfl, by simp, ?_, ?_, ?_, ?_⟩
    · intro D hD
      simp only [List.mem_singleton] at hD; subst hD
      exact ⟨⟨0, rfl⟩, fun b hb ↦ by simp at hb⟩
    · intro M hM
      simp only [List.mem_singleton] at hM; subst hM
      exact ⟨hev, hM₀_le⟩
    · simp
    · rw [hh_rep, modulatedBlocks_singleton, List.nil_append, List.drop_zero, List.take_zero,
        List.append_nil, List.length_replicate]

/-- Specialization of `exists_modulatedBlocks_decomposition` for `M₀ = 2` (no `M₀ * hStar ≤ h.sum`
hypothesis needed, since `0 < h.sum` and `Even h.length` already ensure `2 ≤ h.length`). -/
theorem exists_modulatedBlocks_decomposition_two {hStar K₀ : ℕ} (hhStar : 0 < hStar)
    {h : List ℕ} (hev : Even h.length) (hpos : ∀ b ∈ h, 0 < b)
    (hnonopt : (h.filter (· ≠ hStar)).sum ≤ K₀)
    (hbig : (1 + hStar) * K₀ + K₀ * 2 * hStar < h.sum) :
    ∃ (k : ℕ) (defects : List (List ℕ)) (periodicCounts : List ℕ),
      k < h.length ∧ Even k ∧
      defects.length = periodicCounts.length ∧ 1 ≤ defects.length ∧
      defects.length ≤ K₀ + 1 ∧
      (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ M ∈ periodicCounts, Even M ∧ 2 ≤ M) ∧
      (defects.map List.sum).sum ≤ (1 + hStar) * K₀ + K₀ * 2 * hStar ∧
      h.drop k ++ h.take k = modulatedBlocks hStar defects periodicCounts := by
  have hsum_pos : 0 < h.sum := by omega
  have hne : h ≠ [] := by intro h0; subst h0; simp at hsum_pos
  have h2_len : 2 ≤ h.length := by
    obtain ⟨m, hm⟩ := hev; have hlen_pos : 0 < h.length := List.length_pos_of_ne_nil hne; omega
  have h2_sum : 2 * hStar ≤ h.sum := by
    by_cases hK₀ : K₀ = 0
    · subst hK₀
      have hfilt : h.filter (· ≠ hStar) = [] := by
        by_contra hne_f
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_f
        have hle_sum : x ≤ (h.filter (· ≠ hStar)).sum := List.le_sum_of_mem hx
        have hx_pos : 0 < x := hpos x (List.mem_of_mem_filter hx)
        omega
      have hall : ∀ b ∈ h, b = hStar := fun b hb ↦ by
        by_contra hne_b
        have hmem : b ∈ h.filter (· ≠ hStar) := List.mem_filter.mpr ⟨hb, by simpa using hne_b⟩
        rw [hfilt] at hmem; simp at hmem
      have hrep : h = List.replicate h.length hStar := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      conv_rhs => rw [hrep, List.sum_replicate, smul_eq_mul]
      exact Nat.mul_le_mul_right hStar h2_len
    · have : 1 ≤ K₀ := Nat.pos_of_ne_zero hK₀
      have : 2 * hStar ≤ K₀ * 2 * hStar := by nlinarith
      omega
  exact exists_modulatedBlocks_decomposition hhStar ⟨1, rfl⟩ le_rfl hev hpos hnonopt hbig h2_sum

/-! ### Spin-state normal-form representation -/

private theorem zmod_cast_add_nat {m n : ℕ} (h : m = n) (i : ZMod m) (d : ℕ) :
    (ZMod.cast (i + (d : ZMod m)) : ZMod n) = (ZMod.cast i : ZMod n) + (d : ZMod n) := by
  subst h; simp

private theorem stateOfBlocks_eq_of_eq {L₁ L₂ : List ℕ} (h : L₁ = L₂) (n : ℕ) :
    stateOfBlocks L₁ (n : ZMod L₁.sum) = stateOfBlocks L₂ (n : ZMod L₂.sum) := by
  subst h; rfl

private theorem stateOfBlocks_cast_of_eq_sum {L₁ L₂ : List ℕ} (hL : L₁ = L₂)
    {N M : ℕ} (hN : N = M) (h1 : L₁.sum = N) (i : ZMod N) :
    stateOfBlocks L₁ (ZMod.cast i) =
      stateOfBlocks L₂ (ZMod.cast (ZMod.cast i : ZMod M)) := by
  subst hL; subst hN; subst h1; simp

private theorem bool_xor_true (b : Bool) : Bool.xor true b = !b := by cases b <;> rfl

private theorem bool_xor_false (b : Bool) : Bool.xor false b = b := by cases b <;> rfl

/-- Spin-state corollary of `exists_modulatedBlocks_decomposition`: any spin state
`σ : ZMod N → Bool` represented up to translation and optional spin flip by an even-length block
array `h` with bounded non-optimal sum can be re-centered by a translation `τ` (eliminating `s₀`)
into a `modulatedBlocks` normal form `B` with `s = false`, preserving total energy. -/
theorem exists_state_modulatedBlocks_representation {N hStar K₀ M₀ : ℕ} (hN : 0 < N)
    (hhStar : 0 < hStar) (hM₀_even : Even M₀) (hM₀_ge : 2 ≤ M₀)
    (σ : ZMod N → Bool) (τ₀ : ZMod N) (s₀ : Bool) {h : List ℕ}
    (hev : Even h.length) (h2 : 2 ≤ h.length) (hpos : ∀ b ∈ h, 0 < b) (hsum : h.sum = N)
    (hrep : ∀ i : ZMod N, σ (i + τ₀) = Bool.xor s₀ (stateOfBlocks h (ZMod.cast i)))
    (hnonopt : (h.filter (· ≠ hStar)).sum ≤ K₀)
    (hbig : (1 + hStar) * K₀ + K₀ * M₀ * hStar < N)
    (hM₀_sum : M₀ * hStar ≤ N) :
    ∃ (τ : ZMod N) (defects : List (List ℕ)) (periodicCounts : List ℕ),
      defects.length = periodicCounts.length ∧ 1 ≤ defects.length ∧
      defects.length ≤ K₀ + 1 ∧
      (∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b) ∧
      (∀ M ∈ periodicCounts, Even M ∧ M₀ ≤ M) ∧
      (defects.map List.sum).sum ≤ (1 + hStar) * K₀ + K₀ * M₀ * hStar ∧
      (modulatedBlocks hStar defects periodicCounts).sum = N ∧
      (∀ i : ZMod N,
        σ (i + τ) = stateOfBlocks (modulatedBlocks hStar defects periodicCounts) (ZMod.cast i)) ∧
      ∀ p J : ℝ, energy N p J σ =
        energy (modulatedBlocks hStar defects periodicCounts).sum p J
          (stateOfBlocks (modulatedBlocks hStar defects periodicCounts)) := by
  have hnorm : ∃ (τ₁ : ZMod N) (h₀ : List ℕ),
      Even h₀.length ∧ 2 ≤ h₀.length ∧ (∀ b ∈ h₀, 0 < b) ∧ h₀.sum = N ∧
      (h₀.filter (· ≠ hStar)).sum ≤ K₀ ∧
      ∀ i : ZMod N, σ (i + τ₁) = stateOfBlocks h₀ (ZMod.cast i) := by
    cases hs₀ : s₀
    · refine ⟨τ₀, h, hev, h2, hpos, hsum, hnonopt, fun i ↦ ?_⟩
      simpa [hs₀] using hrep i
    · let h₁ := h.drop 1 ++ h.take 1
      let d₁ := (h.take 1).sum
      have htake1_len : (h.take 1).length = 1 := List.length_take_of_le (by omega)
      have hsum₁ : h₁.sum = N := by
        have hrot_sum : (h.drop 1 ++ h.take 1).sum = h.sum := by
          rw [List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop]
        exact hrot_sum.trans hsum
      have hlen₁ : h₁.length = h.length := by
        simp only [h₁, List.length_append, List.length_drop, List.length_take]; omega
      have hperm₁ : h₁.Perm h := List.perm_append_comm.trans (by rw [List.take_append_drop])
      refine ⟨(d₁ : ZMod N) + τ₀, h₁, hlen₁ ▸ hev, hlen₁ ▸ h2,
        fun b hb ↦ hpos b (hperm₁.mem_iff.mp hb), hsum₁, ?_, fun i ↦ ?_⟩
      · have hfp : (h₁.filter (· ≠ hStar)).Perm (h.filter (· ≠ hStar)) := hperm₁.filter _
        rw [hfp.sum_eq]; exact hnonopt
      · have hrot := stateOfBlocks_rotate hev (by omega : 0 < h.sum) 1 (ZMod.cast i)
        have hodd : decide (Odd (h.take 1).length) = true := by rw [htake1_len]; decide
        rw [hodd, bool_xor_true] at hrot
        have hcast_d : (ZMod.cast (i + (d₁ : ZMod N)) : ZMod h.sum) =
            (ZMod.cast i : ZMod h.sum) + (d₁ : ZMod h.sum) :=
          zmod_cast_add_nat hsum.symm i d₁
        have hstate_eq : stateOfBlocks h₁ (ZMod.cast i) =
            !(stateOfBlocks h (ZMod.cast (i + (d₁ : ZMod N)))) := by
          have h1 := stateOfBlocks_cast_of_eq_sum (L₁ := h₁) (L₂ := h.drop 1 ++ h.take 1) rfl
            hsum.symm hsum₁ i
          rw [h1, hrot, ← hcast_d]
        rw [← add_assoc, hrep (i + (d₁ : ZMod N)), hs₀, bool_xor_true, hstate_eq]
  obtain ⟨τ₁, h₀, hev₀, h2₀, hpos₀, hsum₀, hnonopt₀, hrep₀⟩ := hnorm
  obtain ⟨k, defects, periodicCounts, hk_lt, hk_ev, hlen, hlen1, hlenK, hD, hM, hdef_sum, hmod⟩ :=
    exists_modulatedBlocks_decomposition hhStar hM₀_even hM₀_ge hev₀ hpos₀ hnonopt₀
      (hsum₀ ▸ hbig) (hsum₀ ▸ hM₀_sum)
  let B := modulatedBlocks hStar defects periodicCounts
  have hB_sum : B.sum = N := by
    have hsum_rot : (h₀.drop k ++ h₀.take k).sum = h₀.sum := by
      rw [List.sum_append, Nat.add_comm, ← List.sum_append, List.take_append_drop]
    calc B.sum = (h₀.drop k ++ h₀.take k).sum := congrArg List.sum hmod.symm
      _ = h₀.sum := hsum_rot
      _ = N := hsum₀
  let d₂ := (h₀.take k).sum
  let τ := (d₂ : ZMod N) + τ₁
  have hstate_B : ∀ i : ZMod N, σ (i + τ) = stateOfBlocks B (ZMod.cast i) := fun i ↦ by
    have hrot := stateOfBlocks_rotate hev₀ (by omega : 0 < h₀.sum) k (ZMod.cast i)
    have htakek_len : (h₀.take k).length = k := List.length_take_of_le hk_lt.le
    have hev_dec : decide (Odd (h₀.take k).length) = false := by
      rw [htakek_len]; exact decide_eq_false (Nat.not_odd_iff_even.mpr hk_ev)
    rw [hev_dec, bool_xor_false] at hrot
    have hcast_d : (ZMod.cast (i + (d₂ : ZMod N)) : ZMod h₀.sum) =
        (ZMod.cast i : ZMod h₀.sum) + (d₂ : ZMod h₀.sum) :=
      zmod_cast_add_nat hsum₀.symm i d₂
    have hrot' : stateOfBlocks B (ZMod.cast i) =
        stateOfBlocks h₀ (ZMod.cast (i + (d₂ : ZMod N))) := by
      have hs := stateOfBlocks_cast_of_eq_sum hmod.symm hsum₀.symm hB_sum i
      rw [hs, hrot, ← hcast_d]
    rw [hrot', ← hrep₀ (i + (d₂ : ZMod N))]
    simp only [τ, add_assoc]
  refine ⟨τ, defects, periodicCounts, hlen, hlen1, hlenK, hD, hM, hdef_sum, hB_sum, hstate_B,
    fun p J ↦ ?_⟩
  rw [← energy_translate N p J σ τ]
  have hfun : (fun i : ZMod N ↦ σ (i + τ)) =
      fun i : ZMod N ↦ stateOfBlocks B (ZMod.cast i) := funext hstate_B
  rw [hfun, energy_cast_eq hB_sum.symm]

/-! ### Segment offsets and periodic-segment spin evaluation -/

/-- Cumulative site offset of the `idx`-th `(D_idx, P_idx)` segment in `modulatedBlocks`. -/
def segmentOffset (hStar : ℕ) : List (List ℕ) → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | _, [], _ => 0
  | _ :: _, _ :: _, 0 => 0
  | D :: ds, M :: ms, idx + 1 => D.sum + M * hStar + segmentOffset hStar ds ms idx

/-- Base simplification for `segmentOffset` with empty defect list. -/
@[simp] theorem segmentOffset_nil_left (hStar : ℕ) (periodicCounts : List ℕ) (idx : ℕ) :
    segmentOffset hStar [] periodicCounts idx = 0 := by rfl

/-- Base simplification for `segmentOffset` with empty periodic-count list. -/
@[simp] theorem segmentOffset_nil_right (hStar : ℕ) (defects : List (List ℕ)) (idx : ℕ) :
    segmentOffset hStar defects [] idx = 0 := by cases defects <;> rfl

/-- Zero-index simplification for `segmentOffset`. -/
@[simp] theorem segmentOffset_zero (hStar : ℕ) (defects : List (List ℕ))
    (periodicCounts : List ℕ) :
    segmentOffset hStar defects periodicCounts 0 = 0 := by
  cases defects <;> cases periodicCounts <;> rfl

/-- Step unfolding for `segmentOffset` on non-empty defect and periodic-count lists. -/
@[simp] theorem segmentOffset_succ (hStar : ℕ) (D : List ℕ) (ds : List (List ℕ)) (M : ℕ)
    (ms : List ℕ) (idx : ℕ) :
    segmentOffset hStar (D :: ds) (M :: ms) (idx + 1) =
      D.sum + M * hStar + segmentOffset hStar ds ms idx := by rfl

/-- Unfolding of `segmentOffset hStar defects periodicCounts idx` as the total site count of the
first `idx` segments of `modulatedBlocks`. -/
theorem segmentOffset_eq_take_sum (hStar : ℕ) {defects : List (List ℕ)}
    {periodicCounts : List ℕ} (hlen : defects.length = periodicCounts.length) :
    ∀ idx : ℕ, idx ≤ defects.length →
      segmentOffset hStar defects periodicCounts idx =
        (modulatedBlocks hStar (defects.take idx) (periodicCounts.take idx)).sum := by
  induction defects generalizing periodicCounts with
  | nil =>
    cases periodicCounts with
    | nil =>
      intro idx hidx
      cases idx with
      | zero => simp
      | succ _ => simp at hidx
    | cons _ _ => simp at hlen
  | cons D ds ih =>
    cases periodicCounts with
    | nil => simp at hlen
    | cons M ms =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro idx hidx
      cases idx with
      | zero => simp
      | succ k =>
        simp only [segmentOffset_succ, List.take_succ_cons, modulatedBlocks_cons,
          List.sum_append, List.sum_replicate, smul_eq_mul]
        rw [ih hlen k (by simp only [List.length_cons] at hidx; omega)]

/-- Bound showing `segmentOffset idx + D_idx.sum + M_idx * hStar` does not exceed the total site
count of `modulatedBlocks`. -/
theorem segmentOffset_add_le_sum (hStar : ℕ) {defects : List (List ℕ)}
    {periodicCounts : List ℕ} (hlen : defects.length = periodicCounts.length)
    {idx : ℕ} (hidx : idx < defects.length) :
    segmentOffset hStar defects periodicCounts idx + (defects[idx]'hidx).sum +
      periodicCounts[idx]'(hlen ▸ hidx) * hStar ≤
        (modulatedBlocks hStar defects periodicCounts).sum := by
  induction idx generalizing defects periodicCounts with
  | zero =>
    cases defects with
    | nil => simp at hidx
    | cons D ds =>
      cases periodicCounts with
      | nil => simp at hlen
      | cons M ms =>
        simp only [segmentOffset_zero, zero_add, List.getElem_cons_zero, modulatedBlocks_cons,
          List.sum_append, List.sum_replicate, smul_eq_mul]
        omega
  | succ k ih =>
    cases defects with
    | nil => simp at hidx
    | cons D ds =>
      cases periodicCounts with
      | nil => simp at hlen
      | cons M ms =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hidx' : k < ds.length := by simp only [List.length_cons] at hidx; omega
        have hrec := ih hlen hidx'
        simp only [segmentOffset_succ, List.getElem_cons_succ, modulatedBlocks_cons,
          List.sum_append, List.sum_replicate, smul_eq_mul]
        omega

/-- Exact coordinate evaluation of `stateOfBlocks (modulatedBlocks hStar defects periodicCounts)` on
the periodic run of the `idx`-th segment. -/
theorem stateOfBlocks_modulatedBlocks_periodic_segment {hStar : ℕ} (hhStar : 0 < hStar)
    {defects : List (List ℕ)} {periodicCounts : List ℕ}
    (hlen : defects.length = periodicCounts.length)
    (hD : ∀ D ∈ defects, Even D.length ∧ ∀ b ∈ D, 0 < b)
    (hM : ∀ M ∈ periodicCounts, Even M ∧ 0 < M)
    {idx : ℕ} (hidx : idx < defects.length)
    {t : ℕ} (ht : t < periodicCounts[idx]'(hlen ▸ hidx) * hStar) :
    let B := modulatedBlocks hStar defects periodicCounts
    let pos := segmentOffset hStar defects periodicCounts idx + (defects[idx]'hidx).sum + t
    stateOfBlocks B (pos : ZMod B.sum) = decide (t % (2 * hStar) < hStar) := by
  dsimp only
  let D := defects[idx]'hidx
  let M := periodicCounts[idx]'(hlen ▸ hidx)
  let pre := modulatedBlocks hStar (defects.take idx) (periodicCounts.take idx)
  let P := List.replicate M hStar
  let suf := modulatedBlocks hStar (defects.drop (idx + 1)) (periodicCounts.drop (idx + 1))
  have hdef_split : defects = defects.take idx ++ [D] ++ defects.drop (idx + 1) := by
    have ht1 : defects.take (idx + 1) = defects.take idx ++ [D] :=
      List.take_add_one.trans (by simp [D, hidx])
    rw [← ht1, List.take_append_drop]
  have hper_split :
      periodicCounts = periodicCounts.take idx ++ [M] ++ periodicCounts.drop (idx + 1) := by
    have hidx' : idx < periodicCounts.length := hlen ▸ hidx
    have ht1 : periodicCounts.take (idx + 1) = periodicCounts.take idx ++ [M] :=
      List.take_add_one.trans (by simp [M, hidx'])
    rw [← ht1, List.take_append_drop]
  have hlen_take : (defects.take idx).length = (periodicCounts.take idx).length := by
    simp [List.length_take, hlen]
  have hB_eq : modulatedBlocks hStar defects periodicCounts = (pre ++ D) ++ (P ++ suf) := by
    conv_lhs => rw [hdef_split, hper_split]
    rw [modulatedBlocks_append hStar (by simp [hlen_take]),
      modulatedBlocks_append hStar hlen_take, modulatedBlocks_singleton]
    simp [pre, D, P, suf, List.append_assoc]
  have hev_pre : Even pre.length := modulatedBlocks_even_length hStar
    (fun D' hD' ↦ (hD D' (List.mem_of_mem_take hD')).1)
    (fun M' hM' ↦ (hM M' (List.mem_of_mem_take hM')).1)
  have hev_D : Even D.length := (hD D (List.getElem_mem hidx)).1
  have hev_preD : Even (pre ++ D).length := by rw [List.length_append]; exact hev_pre.add hev_D
  obtain ⟨hM_ev, hM_pos⟩ := hM M (List.getElem_mem (hlen ▸ hidx))
  have hM_ge2 : 2 ≤ M := by obtain ⟨m, hm⟩ := hM_ev; omega
  have hP_sum : P.sum = M * hStar := by simp [P]
  have ht_M : t < M * hStar := ht
  have ht_Psuf : t < (P ++ suf).sum := by rw [List.sum_append, hP_sum]; omega
  have hpos_eq : segmentOffset hStar defects periodicCounts idx + D.sum + t =
      (pre ++ D).sum + t := by
    rw [segmentOffset_eq_take_sum hStar hlen idx hidx.le, List.sum_append]
  rw [stateOfBlocks_eq_of_eq hB_eq, hpos_eq, stateOfBlocks_append_right_even hev_preD t ht_Psuf,
    stateOfBlocks_append_left t (by rw [hP_sum]; exact ht_M)]
  exact stateOfBlocks_replicate_eq hhStar hM_ev hM_ge2 ⟨t, ht_M⟩

end Papers.arxiv_2503_16230

end
