module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, Walaa Yasin, "On some Classes
   of Reversible 2-head Automata", arXiv:2507.15317, https://arxiv.org/abs/2507.15317, DOI:
   https://doi.org/10.4204/EPTCS.422.7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15317.OneLimited

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 2): Separation of `2rev1LIN` and `2revLIN` via `L_{wcb^n}`

This module completes Section 3 of Benedek Nagy and Walaa Yasin, "On some Classes of Reversible
2-head Automata" (`arXiv:2507.15317`):

* **Lemma 3** (`\label{lem:wcbn}`, `main.tex:341–343`): The language
  `L_{wcb^n} = { w c b^n | w ∈ {a, b}^*, |w|_b = n }` is not accepted by any R1-2H automaton.
* **Theorem 7** (`main.tex:346–354`): Proper inclusion `2rev1LIN ⊂ 2revLIN` via the 2-state R-2H
  automaton accepting `L_{wcb^n}`.
-/

public section

namespace Papers.arxiv_2507_15317

open TwoHeadAutomaton

section LemmaWcbn

variable {V : Type*}

private lemma append_singleton_eq_append_singleton_of_notMem {c : V} {w₁ w₂ z₁ z₂ : List V}
    (h1 : c ∉ w₁) (h2 : c ∉ w₂) (heq : w₁ ++ [c] ++ z₁ = w₂ ++ [c] ++ z₂) :
    w₁ = w₂ ∧ z₁ = z₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq, true_and] at heq
      exact ⟨rfl, heq⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h2 (by simp [heq.1]))
  | cons x xs ih =>
    cases w₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (h1 (by simp [heq.1]))
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      have hxs : c ∉ xs := fun hm ↦ h1 (List.mem_cons_of_mem x hm)
      have hys : c ∉ ys := fun hm ↦ h2 (List.mem_cons_of_mem y hm)
      rcases ih hxs hys heq.2 with ⟨rfl, rfl⟩
      exact ⟨by rw [heq.1], rfl⟩

private lemma exists_eq_of_step_int (g : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ t < n, g (t + 1) = g t ∨ g (t + 1) = g t + 1 ∨ g (t + 1) = g t - 1) :
    (∀ d : ℤ, g 0 ≤ d → d ≤ g n → ∃ t ≤ n, g t = d) ∧
    (∀ d : ℤ, g n ≤ d → d ≤ g 0 → ∃ t ≤ n, g t = d) := by
  induction n with
  | zero =>
    refine ⟨fun d h1 h2 ↦ ⟨0, le_rfl, by omega⟩, fun d h1 h2 ↦ ⟨0, le_rfl, by omega⟩⟩
  | succ m ih =>
    rcases ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)) with ⟨ih1, ih2⟩
    have hm := hstep m (Nat.lt_succ_self m)
    constructor
    · intro d h0 hd
      by_cases hdm : d ≤ g m
      · rcases ih1 d h0 hdm with ⟨t, htm, ht⟩
        exact ⟨t, Nat.le_succ_of_le htm, ht⟩
      · exact ⟨m + 1, le_rfl, by omega⟩
    · intro d hd h0
      by_cases hdm : g m ≤ d
      · rcases ih2 d hdm h0 with ⟨t, htm, ht⟩
        exact ⟨t, Nat.le_succ_of_le htm, ht⟩
      · exact ⟨m + 1, le_rfl, by omega⟩

private lemma exists_eq_of_step_nat (g : ℕ → ℕ) (n : ℕ)
    (hstep : ∀ t < n, g (t + 1) = g t ∨ g (t + 1) = g t + 1) :
    ∀ d : ℕ, g 0 ≤ d → d ≤ g n → ∃ t ≤ n, g t = d := by
  induction n with
  | zero => intro d h1 h2; exact ⟨0, le_rfl, by omega⟩
  | succ m ih =>
    have hm := hstep m (Nat.lt_succ_self m)
    intro d h0 hd
    by_cases hdm : d ≤ g m
    · rcases ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)) d h0 hdm with ⟨t, htm, ht⟩
      exact ⟨t, Nat.le_succ_of_le htm, ht⟩
    · exact ⟨m + 1, le_rfl, by omega⟩

private lemma exists_contiguous_true (P : ℕ → Bool) (K : ℕ) :
    ∀ (B L R : ℕ), L ≤ R →
      ((Finset.Ico L R).filter (fun t ↦ P t = false)).card ≤ B →
      (B + 1) * K + B ≤ R - L →
      ∃ p, L ≤ p ∧ p + K ≤ R ∧ ∀ t, p ≤ t → t < p + K → P t = true := by
  intro B
  induction B with
  | zero =>
    intro L R hLR hcard hlen
    refine ⟨L, le_rfl, by omega, fun t ht1 ht2 ↦ ?_⟩
    by_contra hnt
    have hf : P t = false := Bool.eq_false_iff.mpr hnt
    have hmem : t ∈ (Finset.Ico L R).filter (fun s ↦ P s = false) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, by omega⟩, hf⟩
    have hpos : 0 < ((Finset.Ico L R).filter (fun s ↦ P s = false)).card :=
      Finset.card_pos.mpr ⟨t, hmem⟩
    omega
  | succ b ih =>
    intro L R hLR hcard hlen
    have hmul : (b + 1 + 1) * K = (b + 1) * K + K := by ring
    by_cases hall : ∀ t, L ≤ t → t < L + K → P t = true
    · exact ⟨L, le_rfl, by omega, hall⟩
    · push Not at hall
      rcases hall with ⟨q, hq1, hq2, hqf_ne⟩
      have hqf : P q = false := Bool.eq_false_iff.mpr hqf_ne
      have hsub : (Finset.Ico (q + 1) R).filter (fun s ↦ P s = false) ⊆
          ((Finset.Ico L R).filter (fun s ↦ P s = false)).erase q := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsI, hsf⟩
        rcases Finset.mem_Ico.mp hsI with ⟨hs1, hs2⟩
        exact Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs2⟩, hsf⟩⟩
      have hqmem : q ∈ (Finset.Ico L R).filter (fun s ↦ P s = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq1, by omega⟩, hqf⟩
      have hcard' : ((Finset.Ico (q + 1) R).filter (fun s ↦ P s = false)).card ≤ b := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hqmem] at h1
        omega
      have hlen' : (b + 1) * K + b ≤ R - (q + 1) := by omega
      rcases ih (q + 1) R (by omega) hcard' hlen' with ⟨p, hp1, hp2, hpt⟩
      exact ⟨p, by omega, hp2, hpt⟩

/-- Word `(a^M b)^n` built from `n` blocks of `M` copies of `a` followed by one `b`. -/
private def abBlocks (a b : V) (M : ℕ) : ℕ → List V
  | 0 => []
  | n + 1 => List.replicate M a ++ [b] ++ abBlocks a b M n

private lemma abBlocks_length (a b : V) (M n : ℕ) :
    (abBlocks a b M n).length = n * (M + 1) := by
  induction n with
  | zero => simp [abBlocks]
  | succ k ih =>
    simp only [abBlocks, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, ih]
    ring

private lemma abBlocks_mem {a b : V} {M n : ℕ} {x : V} (hx : x ∈ abBlocks a b M n) :
    x = a ∨ x = b := by
  induction n with
  | zero => cases hx
  | succ k ih =>
    simp only [abBlocks, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with (⟨_, rfl⟩ | rfl) | hrec
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ih hrec

private lemma abBlocks_letterCount_b {a b : V} (hab : a ≠ b) (M n : ℕ) :
    letterCount b (abBlocks a b M n) = n := by
  induction n with
  | zero => simp [abBlocks]
  | succ k ih =>
    simp [abBlocks, letterCount_replicate_ne hab, ih]

private lemma abBlocks_drop_prefix (a b : V) (M : ℕ) :
    ∀ (n j : ℕ), j < n →
      (abBlocks a b M n).drop (j * (M + 1)) =
        List.replicate M a ++ [b] ++ abBlocks a b M (n - j - 1) := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    cases j with
    | zero => simp [abBlocks]
    | succ j' =>
      have hmul : (j' + 1) * (M + 1) = (M + 1) + j' * (M + 1) := by ring
      rw [hmul, abBlocks, List.drop_append]
      have hlen : (List.replicate M a ++ [b]).length = M + 1 := by simp
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hlen, Nat.add_sub_cancel_left]
      simpa [Nat.succ_sub_succ_eq_sub] using ih j' (by omega)

private lemma abBlocks_getElem_a {a b : V} {M n j r : ℕ} (hj : j < n) (hr : r < M) :
    ∃ rest : List V,
      (abBlocks a b M n).drop (j * (M + 1) + r) = a :: rest := by
  have h1 := abBlocks_drop_prefix a b M n j hj
  rw [← List.drop_drop, h1]
  have hdrop : (List.replicate M a ++ [b] ++ abBlocks a b M (n - j - 1)).drop r =
      List.replicate (M - r) a ++ ([b] ++ abBlocks a b M (n - j - 1)) := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
  rw [hdrop]
  have hpos : M - r = (M - r - 1) + 1 := by omega
  rw [hpos, List.replicate_succ]
  exact ⟨List.replicate (M - r - 1) a ++ ([b] ++ abBlocks a b M (n - j - 1)), rfl⟩

private lemma abBlocks_getElem_b {a b : V} {M n j : ℕ} (hj : j < n) :
    ∃ rest : List V,
      (abBlocks a b M n).drop (j * (M + 1) + M) = b :: rest := by
  have h1 := abBlocks_drop_prefix a b M n j hj
  rw [← List.drop_drop, h1]
  rw [List.append_assoc, List.drop_append_of_le_length (by simp), List.drop_replicate]
  simp

private lemma abBlocks_take_letterCount_b_le {a b : V} (hab : a ≠ b) (M n l : ℕ) :
    letterCount b ((abBlocks a b M n).take l) * (M + 1) ≤ l + M := by
  induction n generalizing l with
  | zero => simp [abBlocks]
  | succ k ih =>
    by_cases hl : l ≤ M
    · have htake : (abBlocks a b M (k + 1)).take l = List.replicate l a := by
        rw [abBlocks, List.append_assoc, List.take_append_of_le_length (by simp; omega),
          List.take_replicate, Nat.min_eq_left hl]
      rw [htake, letterCount_replicate_ne hab]
      simp
    · have hge : M + 1 ≤ l := by omega
      have htake : (abBlocks a b M (k + 1)).take l =
          List.replicate M a ++ [b] ++ (abBlocks a b M k).take (l - (M + 1)) := by
        rw [abBlocks, List.take_append]
        have hlen : (List.replicate M a ++ [b]).length = M + 1 := by simp
        rw [List.take_of_length_le (by omega), hlen]
      rw [htake, letterCount_append, letterCount_append, letterCount_replicate_ne hab]
      simp only [letterCount_cons_self, letterCount_nil, zero_add]
      have ih' := ih (l - (M + 1))
      have hmul : (1 + letterCount b ((abBlocks a b M k).take (l - (M + 1)))) * (M + 1) =
          (M + 1) + letterCount b ((abBlocks a b M k).take (l - (M + 1))) * (M + 1) := by ring
      omega

/-- **Lemma 3** (`\label{lem:wcbn}`, `main.tex:341–343`):
The language `L_{wcb^n} = { w c b^n | w ∈ {a, b}^*, |w|_b = n }` is not accepted by any
1-limited reversible 2-head finite automaton (`R1-2H`). -/
theorem langWcbn_not_mem_twoRev1LIN {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    langWcbn a b c ∉ twoRev1LIN V := by
  classical
  rw [mem_twoRev1LIN_iff]
  rintro ⟨Q, _, A, h1rev, hacc⟩
  have : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  have hk_pos : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨A.start⟩
  let M := (2 * k + 1) * (k + 1) + 2 * k + 1
  let S := 3 * k + 3
  let W := abBlocks a b M S
  let X := W ++ [c] ++ List.replicate S b
  -- `X ∈ L_{wcb^n} = A.accepts`.
  have hX_mem : X ∈ A.accepts := by
    rw [hacc, mem_langWcbn_iff]
    exact ⟨W, fun y hy ↦ abBlocks_mem hy, by simp [X, W, abBlocks_letterCount_b hab]⟩
  rcases mem_accepts_iff.mp hX_mem with ⟨qf, hqf, hreach⟩
  rcases hreach.lift_config [] [] with ⟨u_end, v_end, hcreach⟩
  rcases configReaches_exists_path hcreach with ⟨r, f, hf0, hfr, hsteps⟩
  have hf0_fin : f ⟨0, Nat.zero_lt_succ r⟩ = ⟨[], A.start, X, []⟩ := hf0
  have hinput : ∀ i : Fin (r + 1),
      (f i).leftRead ++ (f i).unread ++ (f i).rightRead = X := by
    intro i
    have hcr := configReaches_of_path hsteps (Nat.zero_le i.val) (Nat.le_of_lt_succ i.isLt)
    simpa [hf0] using hcr.input_eq
  -- Every step in a 1-limited automaton reads exactly 1 symbol (left or right).
  have hstep_1lim : ∀ (t : ℕ) (ht : t < r),
      (∃ x : V,
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).state ∈ A.step (f ⟨t, Nat.lt_succ_of_lt ht⟩).state
          (some x) none ∧
        (f ⟨t, Nat.lt_succ_of_lt ht⟩).unread = x :: (f ⟨t + 1, Nat.succ_lt_succ ht⟩).unread ∧
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).leftRead =
          (f ⟨t, Nat.lt_succ_of_lt ht⟩).leftRead ++ [x] ∧
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).rightRead = (f ⟨t, Nat.lt_succ_of_lt ht⟩).rightRead) ∨
      (∃ y : V,
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).state ∈ A.step (f ⟨t, Nat.lt_succ_of_lt ht⟩).state
          none (some y) ∧
        (f ⟨t, Nat.lt_succ_of_lt ht⟩).unread = (f ⟨t + 1, Nat.succ_lt_succ ht⟩).unread ++ [y] ∧
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).leftRead = (f ⟨t, Nat.lt_succ_of_lt ht⟩).leftRead ∧
        (f ⟨t + 1, Nat.succ_lt_succ ht⟩).rightRead =
          y :: (f ⟨t, Nat.lt_succ_of_lt ht⟩).rightRead) := by
    intro t ht
    have hcs : A.ConfigStep (f ⟨t, Nat.lt_succ_of_lt ht⟩) (f ⟨t + 1, Nat.succ_lt_succ ht⟩) :=
      hsteps ⟨t, ht⟩
    rcases configStep_iff.mp hcs with ⟨o₁, o₂, hm, hu, hl, hr⟩
    rcases h1rev.isOneLimited.left_or_right hm with ⟨x, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
    · exact Or.inl ⟨x, hm, by simpa using hu, by simpa using hl, by simpa using hr⟩
    · exact Or.inr ⟨y, hm, by simpa using hu, by simpa using hl, by simpa using hr⟩
  -- Define the `BeforeC` region: neither head has crossed the unique `c`.
  let BeforeC : ℕ → Prop := fun i ↦
    ∃ hi : i ≤ r,
      (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ≤ W.length ∧
      (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length ≤ S
  have hBeforeC_mono : ∀ {i j : ℕ}, i ≤ j → BeforeC j → BeforeC i := by
    intro i j hij ⟨hjr, hjl, hjr'⟩
    have hir : i ≤ r := hij.trans hjr
    have hcr := configReaches_of_path hsteps hij hjr
    rcases hcr.exists_read_parts with ⟨p, s, hl, hr, _, _⟩
    have hll := congrArg List.length hl
    have hrl := congrArg List.length hr
    simp only [List.length_append] at hll hrl
    exact ⟨hir, by omega, by omega⟩
  -- Explicit decomposition of `leftRead`, `rightRead`, `unread` in the `BeforeC` region.
  have hdecomp : ∀ (i : ℕ) (hi : i ≤ r),
      (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ≤ W.length →
      (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length ≤ S →
      (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead =
        W.take (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ∧
      (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead =
        List.replicate (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length b ∧
      (f ⟨i, Nat.lt_succ_of_le hi⟩).unread =
        W.drop (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ++ [c] ++
        List.replicate (S - (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length) b := by
    intro i hi hwl hsl
    set ci := f ⟨i, Nat.lt_succ_of_le hi⟩
    have hin : ci.leftRead ++ ci.unread ++ ci.rightRead = W ++ [c] ++ List.replicate S b :=
      hinput ⟨i, Nat.lt_succ_of_le hi⟩
    have hL : ci.leftRead = W.take ci.leftRead.length := by
      have h1 := congrArg (List.take ci.leftRead.length) hin
      rw [List.append_assoc, List.take_left, List.append_assoc,
        List.take_append_of_le_length hwl] at h1
      exact h1
    have hR : ci.rightRead = List.replicate ci.rightRead.length b := by
      have hrev := congrArg List.reverse hin
      simp only [List.reverse_append, List.reverse_replicate] at hrev
      have h1 := congrArg (List.take ci.rightRead.length) hrev
      have hlen_rev : ci.rightRead.reverse.length = ci.rightRead.length := List.length_reverse
      rw [← hlen_rev, List.take_left, hlen_rev,
        List.take_append_of_le_length (by simp only [List.length_replicate]; exact hsl),
        List.take_replicate, Nat.min_eq_left hsl] at h1
      have h2 := congrArg List.reverse h1
      simpa using h2
    have hU : ci.unread = W.drop ci.leftRead.length ++ [c] ++
        List.replicate (S - ci.rightRead.length) b := by
      have hW_split : W = W.take ci.leftRead.length ++ W.drop ci.leftRead.length :=
        (List.take_append_drop _ _).symm
      have hS_split : List.replicate S b =
          List.replicate (S - ci.rightRead.length) b ++ List.replicate ci.rightRead.length b := by
        rw [← List.replicate_add]
        congr 1
        omega
      have hin' : ci.leftRead ++ ci.unread ++ ci.rightRead =
          ci.leftRead ++ (W.drop ci.leftRead.length ++ [c] ++
            List.replicate (S - ci.rightRead.length) b) ++ ci.rightRead := by
        rw [hin]
        conv_lhs => rw [hW_split, hS_split]
        rw [← hL, ← hR]
        simp [List.append_assoc]
      have h1 := List.append_cancel_right hin'
      exact List.append_cancel_left h1
    exact ⟨hL, hR, hU⟩
  -- Balance potential `β i = |leftRead|_b - |rightRead|`.
  let β : ℕ → ℤ := fun i ↦
    if hi : i ≤ r then
      (letterCount b (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead : ℤ) -
      ((f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length : ℤ)
    else 0
  have hβ_val : ∀ (i : ℕ) (hi : i ≤ r),
      β i = (letterCount b (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead : ℤ) -
        ((f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length : ℤ) := by
    intro i hi
    simp only [β, hi, ↓reduceDIte]
  have hβ_zero : β 0 = 0 := by
    rw [hβ_val 0 (Nat.zero_le r), hf0_fin]
    simp
  -- Claim 1: Two `BeforeC` configurations in the same state must have the same balance `β`.
  have hβ_eq_of_state_eq : ∀ {i j : ℕ} (hi : i ≤ r) (hj : j ≤ r),
      BeforeC i → BeforeC j →
      (f ⟨i, Nat.lt_succ_of_le hi⟩).state = (f ⟨j, Nat.lt_succ_of_le hj⟩).state →
      β i = β j := by
    intro i j hi hj ⟨_, hil, hir⟩ ⟨_, hjl, hjr⟩ hst
    rcases hdecomp i hi hil hir with ⟨hLi, hRi, _⟩
    rcases hdecomp j hj hjl hjr with ⟨hLj, _, hUj⟩
    have hcr_pre := configReaches_of_path hsteps (Nat.zero_le i) hi
    rcases hcr_pre.exists_read_parts with ⟨p, s, hl, hr, _, hframe⟩
    rw [hf0_fin] at hl hr hframe
    dsimp only at hl hr hframe
    rw [List.nil_append] at hl
    rw [List.append_nil] at hr
    have hcr_suf := configReaches_of_path hsteps hj le_rfl
    have hsuf_reach : A.Reaches ((f ⟨j, Nat.lt_succ_of_le hj⟩).state,
        (f ⟨j, Nat.lt_succ_of_le hj⟩).unread) (qf, []) := by
      have htr := hcr_suf.toReaches
      simpa [hfr] using htr
    have hpre_reach : A.Reaches (A.start, p ++ (f ⟨j, Nat.lt_succ_of_le hj⟩).unread ++ s)
        ((f ⟨j, Nat.lt_succ_of_le hj⟩).state, (f ⟨j, Nat.lt_succ_of_le hj⟩).unread) := by
      simpa [hst] using hframe (f ⟨j, Nat.lt_succ_of_le hj⟩).unread
    have hcomb : A.Reaches (A.start, p ++ (f ⟨j, Nat.lt_succ_of_le hj⟩).unread ++ s) (qf, []) :=
      hpre_reach.trans hsuf_reach
    have hacc_comb : p ++ (f ⟨j, Nat.lt_succ_of_le hj⟩).unread ++ s ∈ langWcbn a b c := by
      rw [← hacc]
      exact mem_accepts_iff.mpr ⟨qf, hqf, hcomb⟩
    rcases mem_langWcbn_iff.mp hacc_comb with ⟨w', hw'_ab, hw'_eq⟩
    have hcomb_eq : p ++ (f ⟨j, Nat.lt_succ_of_le hj⟩).unread ++ s =
        (W.take (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ++
          W.drop (f ⟨j, Nat.lt_succ_of_le hj⟩).leftRead.length) ++ [c] ++
        List.replicate (S - (f ⟨j, Nat.lt_succ_of_le hj⟩).rightRead.length +
          (f ⟨i, Nat.lt_succ_of_le hi⟩).rightRead.length) b := by
      rw [← hl, ← hr, hLi, hRi, hUj, List.replicate_add]
      simp [List.append_assoc]
    have hnotc_lhs : c ∉ W.take (f ⟨i, Nat.lt_succ_of_le hi⟩).leftRead.length ++
        W.drop (f ⟨j, Nat.lt_succ_of_le hj⟩).leftRead.length := by
      intro hmem
      have hmW : c ∈ W := by
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
      rcases abBlocks_mem hmW with hca | hcb
      · exact hac hca.symm
      · exact hbc hcb.symm
    have hnotc_w' : c ∉ w' := by
      intro hm
      rcases hw'_ab c hm with hca | hcb
      · exact hac hca.symm
      · exact hbc hcb.symm
    rcases append_singleton_eq_append_singleton_of_notMem hnotc_lhs hnotc_w'
      (hcomb_eq.symm.trans hw'_eq) with ⟨hw'_eq', hrep_eq⟩
    have hlen_rep := congrArg List.length hrep_eq
    simp only [List.length_replicate] at hlen_rep
    rw [← hw'_eq', letterCount_append] at hlen_rep
    have hW_split : letterCount b (W.take (f ⟨j, Nat.lt_succ_of_le hj⟩).leftRead.length) +
        letterCount b (W.drop (f ⟨j, Nat.lt_succ_of_le hj⟩).leftRead.length) = S := by
      rw [← letterCount_append, List.take_append_drop]
      exact abBlocks_letterCount_b hab M S
    rw [hβ_val i hi, hβ_val j hj, hLi, hLj]
    omega
  -- How `β` changes at each step inside `BeforeC`.
  have hβ_step : ∀ (t : ℕ) (ht : t < r), BeforeC (t + 1) →
      β (t + 1) = β t ∨ β (t + 1) = β t + 1 ∨ β (t + 1) = β t - 1 := by
    intro t ht _
    have ht_le : t ≤ r := Nat.le_of_lt ht
    have ht1_le : t + 1 ≤ r := ht
    rw [hβ_val (t + 1) ht1_le, hβ_val t ht_le]
    rcases hstep_1lim t ht with ⟨x, _, _, hl, hr⟩ | ⟨y, _, _, hl, hr⟩
    · rw [hl, hr, letterCount_append]
      by_cases hxb : x = b
      · subst hxb
        simp only [letterCount_cons_self, letterCount_nil, zero_add]
        exact Or.inr (Or.inl (by omega))
      · rw [letterCount_cons_ne hxb, letterCount_nil]
        exact Or.inl (by omega)
    · rw [hl, hr]
      simp only [List.length_cons]
      exact Or.inr (Or.inr (by omega))
  -- Boundedness of `β`: `-(k - 1) ≤ β i ≤ k - 1` throughout `BeforeC`.
  have hβ_bound : ∀ i : ℕ, BeforeC i → -(k : ℤ) < β i ∧ β i < (k : ℤ) := by
    intro i hbci
    have hstep_all : ∀ t < i, β (t + 1) = β t ∨ β (t + 1) = β t + 1 ∨ β (t + 1) = β t - 1 := by
      intro t ht
      have hbc_t1 : BeforeC (t + 1) := hBeforeC_mono ht hbci
      rcases hbc_t1 with ⟨ht1r, _, _⟩
      exact hβ_step t (by omega) (hBeforeC_mono ht hbci)
    rcases exists_eq_of_step_int β i hstep_all with ⟨hivt_up, hivt_dn⟩
    constructor
    · by_contra hle
      push Not at hle
      have hex : ∀ d : Fin (k + 1), ∃ t ≤ i, β t = -(d.val : ℤ) := fun d ↦
        hivt_dn (-(d.val : ℤ)) (by omega) (by rw [hβ_zero]; omega)
      choose idx hidx_le hidx_eq using hex
      let g : Fin (k + 1) → Q := fun d ↦
        (f ⟨idx d, Nat.lt_succ_of_le ((hidx_le d).trans hbci.1)⟩).state
      have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by simp [k]
      rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨d₁, d₂, hne, hgeq⟩
      have hβeq := hβ_eq_of_state_eq ((hidx_le d₁).trans hbci.1) ((hidx_le d₂).trans hbci.1)
        (hBeforeC_mono (hidx_le d₁) hbci) (hBeforeC_mono (hidx_le d₂) hbci) hgeq
      rw [hidx_eq d₁, hidx_eq d₂] at hβeq
      exact hne (Fin.ext (by omega))
    · by_contra hge
      push Not at hge
      have hex : ∀ d : Fin (k + 1), ∃ t ≤ i, β t = (d.val : ℤ) := fun d ↦
        hivt_up (d.val : ℤ) (by rw [hβ_zero]; omega) (by omega)
      choose idx hidx_le hidx_eq using hex
      let g : Fin (k + 1) → Q := fun d ↦
        (f ⟨idx d, Nat.lt_succ_of_le ((hidx_le d).trans hbci.1)⟩).state
      have hcard : Fintype.card Q < Fintype.card (Fin (k + 1)) := by simp [k]
      rcases Fintype.exists_ne_map_eq_of_card_lt g hcard with ⟨d₁, d₂, hne, hgeq⟩
      have hβeq := hβ_eq_of_state_eq ((hidx_le d₁).trans hbci.1) ((hidx_le d₂).trans hbci.1)
        (hBeforeC_mono (hidx_le d₁) hbci) (hBeforeC_mono (hidx_le d₂) hbci) hgeq
      rw [hidx_eq d₁, hidx_eq d₂] at hβeq
      exact hne (Fin.ext (by omega))
  -- Find the last index `iStar` inside `BeforeC`.
  have hnot_bc_r : ¬ BeforeC r := by
    rintro ⟨_, hrl, hrr⟩
    have hin := congrArg List.length (hinput ⟨r, Nat.lt_succ_self r⟩)
    have hnil : (f ⟨r, Nat.lt_succ_self r⟩).unread = [] := by rw [hfr]
    rw [hnil] at hin
    simp only [X, List.length_append, List.length_nil, List.length_cons,
      List.length_replicate, add_zero] at hin
    omega
  have hex_not_bc : ∃ t, ¬ BeforeC t := ⟨r, hnot_bc_r⟩
  let tC := Nat.find hex_not_bc
  have htC_not : ¬ BeforeC tC := Nat.find_spec hex_not_bc
  have htC_le : tC ≤ r := Nat.find_min' hex_not_bc hnot_bc_r
  have hbc0 : BeforeC 0 := ⟨Nat.zero_le r, by rw [hf0_fin]; simp, by rw [hf0_fin]; simp⟩
  have htC_pos : 1 ≤ tC := by
    by_contra h0
    have : tC = 0 := by omega
    rw [this] at htC_not
    exact htC_not hbc0
  let iStar := tC - 1
  have hiStar_lt : iStar < r := by omega
  have hiStar_bc : BeforeC iStar := by
    by_contra h
    exact Nat.find_min hex_not_bc (show iStar < tC by omega) h
  -- At `iStar`, head 1 has already read at least `(2 * k + 1) * (M + 1)` symbols.
  have hleft_iStar_ge : (2 * k + 1) * (M + 1) ≤
      (f ⟨iStar, Nat.lt_succ_of_le (Nat.le_of_lt hiStar_lt)⟩).leftRead.length := by
    have hst_iStar : (f ⟨iStar, Nat.lt_succ_of_le (Nat.le_of_lt hiStar_lt)⟩).leftRead.length =
        W.length ∨
        (f ⟨iStar, Nat.lt_succ_of_le (Nat.le_of_lt hiStar_lt)⟩).rightRead.length = S := by
      by_contra hboth
      push Not at hboth
      rcases hiStar_bc with ⟨_, h1l, h1r⟩
      have htC_eq : iStar + 1 = tC := by omega
      apply htC_not
      refine ⟨htC_le, ?_, ?_⟩
      · rcases hstep_1lim iStar hiStar_lt with ⟨x, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
        · have hlen := congrArg List.length hl
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen
          have hfin : (⟨tC, Nat.lt_succ_of_le htC_le⟩ : Fin (r + 1)) =
              ⟨iStar + 1, Nat.succ_lt_succ hiStar_lt⟩ := by ext; exact htC_eq.symm
          rw [hfin, hlen]; omega
        · have hlen := congrArg List.length hl
          have hfin : (⟨tC, Nat.lt_succ_of_le htC_le⟩ : Fin (r + 1)) =
              ⟨iStar + 1, Nat.succ_lt_succ hiStar_lt⟩ := by ext; exact htC_eq.symm
          rw [hfin, hlen]; omega
      · rcases hstep_1lim iStar hiStar_lt with ⟨x, _, _, _, hr⟩ | ⟨y, _, _, _, hr⟩
        · have hlen := congrArg List.length hr
          have hfin : (⟨tC, Nat.lt_succ_of_le htC_le⟩ : Fin (r + 1)) =
              ⟨iStar + 1, Nat.succ_lt_succ hiStar_lt⟩ := by ext; exact htC_eq.symm
          rw [hfin, hlen]; omega
        · have hlen := congrArg List.length hr
          simp only [List.length_cons] at hlen
          have hfin : (⟨tC, Nat.lt_succ_of_le htC_le⟩ : Fin (r + 1)) =
              ⟨iStar + 1, Nat.succ_lt_succ hiStar_lt⟩ := by ext; exact htC_eq.symm
          rw [hfin, hlen]; omega
    rcases hst_iStar with hwl | hsr
    · rw [hwl, abBlocks_length]
      have : 2 * k + 1 ≤ S := by omega
      exact Nat.mul_le_mul_right (M + 1) this
    · have hbd := (hβ_bound iStar hiStar_bc).1
      rw [hβ_val iStar (Nat.le_of_lt hiStar_lt), hsr] at hbd
      rcases hdecomp iStar (Nat.le_of_lt hiStar_lt) hiStar_bc.2.1 hiStar_bc.2.2 with ⟨hLi, _, _⟩
      set lStar := (f ⟨iStar, Nat.lt_succ_of_le (Nat.le_of_lt hiStar_lt)⟩).leftRead.length
      have hcnt : 2 * k + 2 ≤ letterCount b (W.take lStar) := by
        rw [← hLi]
        omega
      have hmul : letterCount b (W.take lStar) * (M + 1) ≤ lStar + M :=
        abBlocks_take_letterCount_b_le hab M S lStar
      have hmul2 : (2 * k + 2) * (M + 1) ≤ letterCount b (W.take lStar) * (M + 1) :=
        Nat.mul_le_mul_right (M + 1) hcnt
      have hexp : (2 * k + 2) * (M + 1) = (2 * k + 1) * (M + 1) + (M + 1) := by ring
      omega
  -- Monotonicity of `leftLen t = (f t).leftRead.length` on `[0, iStar]`.
  let leftLen : ℕ → ℕ := fun t ↦
    if ht : t ≤ r then (f ⟨t, Nat.lt_succ_of_le ht⟩).leftRead.length else 0
  have hleftLen_val : ∀ (t : ℕ) (ht : t ≤ r),
      leftLen t = (f ⟨t, Nat.lt_succ_of_le ht⟩).leftRead.length := by
    intro t ht
    simp only [leftLen, ht, ↓reduceDIte]
  have hleftLen_step : ∀ t < iStar,
      leftLen (t + 1) = leftLen t ∨ leftLen (t + 1) = leftLen t + 1 := by
    intro t ht
    rw [hleftLen_val (t + 1) (by omega), hleftLen_val t (by omega)]
    rcases hstep_1lim t (by omega) with ⟨x, _, _, hl, _⟩ | ⟨y, _, _, hl, _⟩
    · rw [hl]; simp
    · rw [hl]; exact Or.inl rfl
  have hleftLen_mono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ iStar → leftLen t₁ ≤ leftLen t₂ := by
    intro t₁ t₂ h12 h2
    induction t₂ with
    | zero =>
      have ht₁ : t₁ = 0 := by omega
      rw [ht₁]
    | succ m ih =>
      by_cases h : t₁ ≤ m
      · have hstep := hleftLen_step m (by omega)
        have ihm := ih h (by omega)
        omega
      · have ht₁ : t₁ = m + 1 := by omega
        rw [ht₁]
  have hex_at : ∀ p ≤ (2 * k + 1) * (M + 1), ∃ t ≤ iStar, leftLen t = p := by
    intro p hp
    apply exists_eq_of_step_nat leftLen iStar hleftLen_step p
    · rw [hleftLen_val 0 (Nat.zero_le r), hf0_fin]; simp
    · rw [hleftLen_val iStar (Nat.le_of_lt hiStar_lt)]; exact hp.trans hleft_iStar_ge
  let firstAt : ∀ p, p ≤ (2 * k + 1) * (M + 1) → ℕ := fun p hp ↦
    Nat.find (hex_at p hp)
  have hfirstAt_le : ∀ p (hp : p ≤ (2 * k + 1) * (M + 1)), firstAt p hp ≤ iStar := fun p hp ↦
    (Nat.find_spec (hex_at p hp)).1
  have hfirstAt_eq : ∀ p (hp : p ≤ (2 * k + 1) * (M + 1)), leftLen (firstAt p hp) = p :=
    fun p hp ↦ (Nat.find_spec (hex_at p hp)).2
  have hfirstAt_lt : ∀ p (hp : p ≤ (2 * k + 1) * (M + 1)) (t : ℕ),
      t < firstAt p hp → leftLen t < p := by
    intro p hp t ht
    have hlt_i : t ≤ iStar := (Nat.le_of_lt ht).trans (hfirstAt_le p hp)
    have hle : leftLen t ≤ p := by
      rw [← hfirstAt_eq p hp]
      exact hleftLen_mono (Nat.le_of_lt ht) (hfirstAt_le p hp)
    have hne : leftLen t ≠ p := fun heq ↦ Nat.find_min (hex_at p hp) ht ⟨hlt_i, heq⟩
    omega
  have hfirstAt_mono : ∀ p₁ p₂ (hp₁ : p₁ ≤ (2 * k + 1) * (M + 1))
      (hp₂ : p₂ ≤ (2 * k + 1) * (M + 1)), p₁ ≤ p₂ → firstAt p₁ hp₁ ≤ firstAt p₂ hp₂ := by
    intro p₁ p₂ hp₁ hp₂ hle
    by_contra hgt
    have hlt := hfirstAt_lt p₁ hp₁ (firstAt p₂ hp₂) (by omega)
    rw [hfirstAt_eq p₂ hp₂] at hlt
    omega
  -- Key block property: each block `j < 2 * k + 1` enters and stays trapped in an `(a, λ)`-cycle.
  have hpStart_le : ∀ j < 2 * k + 1, j * (M + 1) ≤ (2 * k + 1) * (M + 1) := fun j hj ↦
    Nat.mul_le_mul_right (M + 1) (Nat.le_of_lt hj)
  have hpEnd_le : ∀ j < 2 * k + 1, j * (M + 1) + M ≤ (2 * k + 1) * (M + 1) := by
    intro j hj
    have h1 : (j + 1) * (M + 1) ≤ (2 * k + 1) * (M + 1) := Nat.mul_le_mul_right (M + 1) hj
    have h2 : (j + 1) * (M + 1) = j * (M + 1) + M + 1 := by ring
    omega
  have hblock : ∀ j : ℕ, (hj : j < 2 * k + 1) →
      let tS := firstAt (j * (M + 1)) (hpStart_le j hj)
      let tE := firstAt (j * (M + 1) + M) (hpEnd_le j hj)
      ∃ C : Set Q,
        (∀ q ∈ C, ∃ q' ∈ C, q' ∈ A.step q (some a) none) ∧
        (∀ q ∈ C, ∃ p ∈ C, q ∈ A.step p (some a) none) ∧
        (∀ q ∈ C, ∃ (s : ℕ) (hs : s ≤ r), tS ≤ s ∧ s ≤ tE ∧
          (f ⟨s, Nat.lt_succ_of_le hs⟩).state = q ∧ β s = β tE) ∧
        (f ⟨tE, Nat.lt_succ_of_le
          ((hfirstAt_le _ (hpEnd_le j hj)).trans (Nat.le_of_lt hiStar_lt))⟩).state ∈ C ∧
        (∀ (hpNext : (j + 1) * (M + 1) ≤ (2 * k + 1) * (M + 1)),
          firstAt ((j + 1) * (M + 1)) hpNext = tE + 1 ∧
          β (tE + 1) = β tE + 1) := by
    intro j hj
    dsimp only
    set pStart := j * (M + 1)
    set pEnd := j * (M + 1) + M
    have hpS := hpStart_le j hj
    have hpE := hpEnd_le j hj
    set tS := firstAt pStart hpS
    set tE := firstAt pEnd hpE
    have htS_le_tE : tS ≤ tE := hfirstAt_mono pStart pEnd hpS hpE (by omega)
    have htE_le_iStar : tE ≤ iStar := hfirstAt_le pEnd hpE
    have hstep_in_block : ∀ (t : ℕ) (_ : tS ≤ t) (_ : t < tE),
        (leftLen (t + 1) = leftLen t + 1 ∧ β (t + 1) = β t ∧
          (f ⟨t + 1, by omega⟩).state ∈ A.step (f ⟨t, by omega⟩).state (some a) none) ∨
        (leftLen (t + 1) = leftLen t ∧ β (t + 1) = β t - 1 ∧
          (f ⟨t + 1, by omega⟩).state ∈ A.step (f ⟨t, by omega⟩).state none (some b)) := by
      intro t ht1 ht2
      have htl_ge : pStart ≤ leftLen t := by
        rw [← hfirstAt_eq pStart hpS]
        exact hleftLen_mono ht1 (by omega)
      have htl_lt : leftLen t < pEnd := hfirstAt_lt pEnd hpE t ht2
      have hbc_t : BeforeC t := hBeforeC_mono (by omega) hiStar_bc
      have hbc_t1 : BeforeC (t + 1) := hBeforeC_mono (by omega) hiStar_bc
      rcases hdecomp t (by omega) hbc_t.2.1 hbc_t.2.2 with ⟨_, _, hUt⟩
      rcases hdecomp (t + 1) (by omega) hbc_t1.2.1 hbc_t1.2.2 with ⟨_, hRt1, _⟩
      have hll_eq : (f ⟨t, by omega⟩).leftRead.length = pStart + (leftLen t - pStart) := by
        rw [← hleftLen_val t (by omega)]; omega
      rcases abBlocks_getElem_a (a := a) (b := b) (M := M) (n := S) (j := j)
        (r := leftLen t - pStart) (by omega) (by omega) with ⟨rest, hdrop⟩
      rw [← hll_eq] at hdrop
      rcases hstep_1lim t (by omega) with ⟨x, hm, hu, hl, hr⟩ | ⟨y, hm, hu, hl, hr⟩
      · left
        have hxa : x = a := by
          rw [hUt, hdrop] at hu
          simp only [List.cons_append, List.cons.injEq] at hu
          exact hu.1.symm
        subst hxa
        refine ⟨?_, ?_, hm⟩
        · rw [hleftLen_val (t + 1) (by omega), hleftLen_val t (by omega), hl]; simp
        · rw [hβ_val (t + 1) (by omega), hβ_val t (by omega), hl, hr, letterCount_append,
            letterCount_cons_ne hab, letterCount_nil]
          omega
      · right
        have hyb : y = b := by
          have hy_mem : y ∈ List.replicate (f ⟨t + 1, by omega⟩).rightRead.length b := by
            rw [← hRt1, hr]; simp
          exact List.eq_of_mem_replicate hy_mem
        subst hyb
        refine ⟨?_, ?_, hm⟩
        · rw [hleftLen_val (t + 1) (by omega), hleftLen_val t (by omega), hl]
        · rw [hβ_val (t + 1) (by omega), hβ_val t (by omega), hl, hr]
          simp only [List.length_cons]
          omega
    let isLeft : ℕ → Bool := fun t ↦ decide (leftLen (t + 1) = leftLen t + 1)
    have hcount_right : ∀ u : ℕ, tS ≤ u → u ≤ tE →
        ((Finset.Ico tS u).filter (fun t ↦ isLeft t = false)).card =
          (β tS - β u).toNat ∧
        leftLen u - leftLen tS + ((Finset.Ico tS u).filter (fun t ↦ isLeft t = false)).card =
          u - tS ∧
        β u ≤ β tS := by
      intro u hu1 hu2
      induction u with
      | zero =>
        have h0 : tS = 0 := by omega
        rw [h0]
        simp
      | succ m ih =>
        by_cases hm : tS ≤ m
        · rcases ih hm (by omega) with ⟨ihc, ihl, ihb⟩
          have hIco : Finset.Ico tS (m + 1) = insert m (Finset.Ico tS m) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hm_not : m ∉ Finset.Ico tS m := by simp
          rw [hIco, Finset.filter_insert]
          rcases hstep_in_block m hm (by omega) with ⟨hl, hb, _⟩ | ⟨hl, hb, _⟩
          · have htr : isLeft m = true := by simp [isLeft, hl]
            simp only [htr, Bool.true_eq_false, ↓reduceIte, hb]
            have hmono := hleftLen_mono hm (by omega)
            refine ⟨ihc, by omega, by omega⟩
          · have hfl : isLeft m = false := by simp [isLeft, hl]
            simp only [hfl, ↓reduceIte, Finset.card_insert_of_notMem
              (fun h ↦ hm_not (Finset.mem_filter.mp h).1), hb]
            have hmono := hleftLen_mono hm (by omega)
            refine ⟨by omega, by omega, by omega⟩
        · have heq : m + 1 = tS := by omega
          rw [heq]
          simp
    rcases hcount_right tE htS_le_tE le_rfl with ⟨hcr_eq, hcl_eq, _⟩
    have hβS_bd := hβ_bound tS (hBeforeC_mono (by omega) hiStar_bc)
    have hβE_bd := hβ_bound tE (hBeforeC_mono htE_le_iStar hiStar_bc)
    have hfalse_le : ((Finset.Ico tS tE).filter (fun t ↦ isLeft t = false)).card ≤ 2 * k := by
      rw [hcr_eq]
      omega
    have hlen_ge : (2 * k + 1) * (k + 1) + 2 * k ≤ tE - tS := by
      rw [hfirstAt_eq pEnd hpE, hfirstAt_eq pStart hpS] at hcl_eq
      omega
    rcases exists_contiguous_true isLeft (k + 1) (2 * k) tS tE htS_le_tE hfalse_le hlen_ge with
      ⟨p, hp1, hp2, hpt⟩
    let stMap : Fin (k + 1) → Q := fun x ↦ (f ⟨p + x.val, by omega⟩).state
    have hcardQ : Fintype.card Q < Fintype.card (Fin (k + 1)) := by simp [k]
    rcases Fintype.exists_ne_map_eq_of_card_lt stMap hcardQ with ⟨x₁, x₂, hne, hst_eq⟩
    have hex_uv : ∃ (u v : ℕ) (_ : p ≤ u) (_ : u < v) (_ : v ≤ p + k),
        (f ⟨u, by omega⟩).state = (f ⟨v, by omega⟩).state := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ⟨p + x₁.val, p + x₂.val, by omega, by omega, by omega, hst_eq⟩
      · exact ⟨p + x₂.val, p + x₁.val, by omega, by omega, by omega, hst_eq.symm⟩
    rcases hex_uv with ⟨u, v, hpu, huv, hvp, huv_st⟩
    have hp_step_a : ∀ (t : ℕ) (_ : p ≤ t) (_ : t < p + (k + 1)),
        (f ⟨t + 1, by omega⟩).state ∈ A.step (f ⟨t, by omega⟩).state (some a) none ∧
        β (t + 1) = β t := by
      intro t ht1 ht2
      have hisL := hpt t ht1 ht2
      have hinc : leftLen (t + 1) = leftLen t + 1 := of_decide_eq_true hisL
      rcases hstep_in_block t (by omega) (by omega) with ⟨_, hb, hm⟩ | ⟨hl, _, _⟩
      · exact ⟨hm, hb⟩
      · omega
    let C : Set Q := { q | ∃ s : ℕ, u ≤ s ∧ s < v ∧
      ∃ hs : s ≤ r, (f ⟨s, Nat.lt_succ_of_le hs⟩).state = q }
    have hC_out : ∀ q ∈ C, ∃ q' ∈ C, q' ∈ A.step q (some a) none := by
      rintro q ⟨s, hsu, hsv, hs, rfl⟩
      have hma := (hp_step_a s (by omega) (by omega)).1
      by_cases hsv1 : s + 1 < v
      · exact ⟨(f ⟨s + 1, by omega⟩).state, ⟨s + 1, by omega, hsv1, by omega, rfl⟩, hma⟩
      · have hseq : s + 1 = v := by omega
        refine ⟨(f ⟨u, by omega⟩).state, ⟨u, le_rfl, huv, by omega, rfl⟩, ?_⟩
        have hfin : (⟨s + 1, by omega⟩ : Fin (r + 1)) = ⟨v, by omega⟩ := by ext; exact hseq
        rw [hfin, ← huv_st] at hma
        exact hma
    have hC_in : ∀ q ∈ C, ∃ q₀ ∈ C, q ∈ A.step q₀ (some a) none := by
      rintro q ⟨s, hsu, hsv, hs, rfl⟩
      by_cases hsu0 : u < s
      · have hma := (hp_step_a (s - 1) (by omega) (by omega)).1
        have hfin : (⟨s - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨s, Nat.lt_succ_of_le hs⟩ := by
          ext; dsimp; omega
        rw [hfin] at hma
        exact ⟨(f ⟨s - 1, by omega⟩).state, ⟨s - 1, by omega, by omega, by omega, rfl⟩, hma⟩
      · have hs_eq : s = u := by omega
        have hma := (hp_step_a (v - 1) (by omega) (by omega)).1
        have hfin : (⟨v - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨v, by omega⟩ := by
          ext; dsimp; omega
        rw [hfin, ← huv_st] at hma
        have hfin2 : (⟨u, by omega⟩ : Fin (r + 1)) = ⟨s, Nat.lt_succ_of_le hs⟩ := by
          ext; exact hs_eq.symm
        rw [hfin2] at hma
        exact ⟨(f ⟨v - 1, by omega⟩).state, ⟨v - 1, by omega, by omega, by omega, rfl⟩, hma⟩
    have htrap : ∀ (t : ℕ) (_ : u ≤ t) (_ : t ≤ tE),
        (f ⟨t, by omega⟩).state ∈ C ∧ β t = β u := by
      intro t ht1 ht2
      induction t with
      | zero =>
        have hu0 : u = 0 := by omega
        subst hu0
        exact ⟨⟨0, le_rfl, huv, by omega, rfl⟩, rfl⟩
      | succ m ih =>
        by_cases hmu : u ≤ m
        · rcases ih hmu (by omega) with ⟨hmC, hmβ⟩
          rcases hC_out _ hmC with ⟨q', hq'C, hq'step⟩
          rcases hstep_in_block m (by omega) (by omega) with ⟨_, hb, hma⟩ | ⟨_, _, hmb⟩
          · have hq_eq : (f ⟨m + 1, by omega⟩).state = q' :=
              ((isDeterministic_iff A).mp h1rev.isReversible.isDeterministic).2.1
                (f ⟨m, by omega⟩).state (some a) none (Or.inl (Option.some_ne_none _)) hma hq'step
            exact ⟨hq_eq ▸ hq'C, hb.trans hmβ⟩
          · exfalso
            have hcond := ((isDeterministic_iff A).mp h1rev.isReversible.isDeterministic).2.2.1
            exact (hcond (f ⟨m, by omega⟩).state a none (some b) ⟨q', hq'step⟩ ⟨_, hmb⟩
              (Or.inr (Option.some_ne_none _))).2 rfl
        · have hm_eq : m + 1 = u := by omega
          have hfin : (⟨m + 1, by omega⟩ : Fin (r + 1)) = ⟨u, by omega⟩ := by ext; exact hm_eq
          rw [hfin, hm_eq]
          exact ⟨⟨u, le_rfl, huv, by omega, rfl⟩, rfl⟩
    rcases htrap tE (by omega) le_rfl with ⟨htE_C, htE_β⟩
    have hstep_out : ∀ (hpNext : (j + 1) * (M + 1) ≤ (2 * k + 1) * (M + 1)),
        firstAt ((j + 1) * (M + 1)) hpNext = tE + 1 ∧ β (tE + 1) = β tE + 1 := by
      intro hpNext
      have htE_lt_iStar : tE < iStar := by
        have hle := hfirstAt_le ((j + 1) * (M + 1)) hpNext
        have hne_tE : tE < firstAt ((j + 1) * (M + 1)) hpNext := by
          by_contra hge
          have hmono := hleftLen_mono (show firstAt ((j + 1) * (M + 1)) hpNext ≤ tE by omega)
            htE_le_iStar
          rw [hfirstAt_eq ((j + 1) * (M + 1)) hpNext, hfirstAt_eq pEnd hpE] at hmono
          have hexp : (j + 1) * (M + 1) = j * (M + 1) + M + 1 := by ring
          omega
        omega
      rcases hC_out _ htE_C with ⟨q', _, hq'step⟩
      have hbc_E : BeforeC tE := hBeforeC_mono htE_le_iStar hiStar_bc
      rcases hdecomp tE (by omega) hbc_E.2.1 hbc_E.2.2 with ⟨_, _, hUE⟩
      have hlen_E : (f ⟨tE, by omega⟩).leftRead.length = j * (M + 1) + M := by
        rw [← hleftLen_val tE (by omega)]
        exact hfirstAt_eq pEnd hpE
      rcases abBlocks_getElem_b (a := a) (b := b) (M := M) (n := S) (j := j) (by omega) with
        ⟨rest, hdrop⟩
      rw [← hlen_E] at hdrop
      rcases hstep_1lim tE (by omega) with ⟨x, hm, hu, hl, hr⟩ | ⟨y, hm, _, _, _⟩
      · have hxb : x = b := by
          rw [hUE, hdrop] at hu
          simp only [List.cons_append, List.cons.injEq] at hu
          exact hu.1.symm
        subst hxb
        have hlen_E1 : leftLen (tE + 1) = (j + 1) * (M + 1) := by
          rw [hleftLen_val (tE + 1) (by omega), hl, List.length_append, List.length_cons,
            List.length_nil, hlen_E]
          ring
        have hfirst_eq : firstAt ((j + 1) * (M + 1)) hpNext = tE + 1 := by
          apply le_antisymm
          · exact Nat.find_min' (hex_at ((j + 1) * (M + 1)) hpNext) ⟨htE_lt_iStar, hlen_E1⟩
          · by_contra hlt
            have hle := hleftLen_mono (show firstAt ((j + 1) * (M + 1)) hpNext ≤ tE by omega)
              htE_le_iStar
            rw [hfirstAt_eq ((j + 1) * (M + 1)) hpNext, hfirstAt_eq pEnd hpE] at hle
            have hexp : (j + 1) * (M + 1) = j * (M + 1) + M + 1 := by ring
            omega
        have hβ_E1 : β (tE + 1) = β tE + 1 := by
          rw [hβ_val (tE + 1) (by omega), hβ_val tE (by omega), hl, hr, letterCount_append]
          simp only [letterCount_cons_self, letterCount_nil, zero_add]
          omega
        exact ⟨hfirst_eq, hβ_E1⟩
      · exfalso
        have hcond := ((isDeterministic_iff A).mp h1rev.isReversible.isDeterministic).2.2.1
        exact (hcond (f ⟨tE, by omega⟩).state a none (some y) ⟨q', hq'step⟩ ⟨_, hm⟩
          (Or.inr (Option.some_ne_none _))).2 rfl
    refine ⟨C, hC_out, hC_in, ?_, htE_C, hstep_out⟩
    rintro q ⟨s, hsu, hsv, hs, rfl⟩
    exact ⟨s, hs, by omega, by change s ≤ tE; omega, rfl,
      (htrap s hsu (by omega)).2.trans htE_β.symm⟩
  -- Define `d j = β (tEnd j)` for `j < 2 * k + 1` and find `j < 2 * k` with `d (j + 1) ≤ d j`.
  let d : ∀ j, j < 2 * k + 1 → ℤ := fun j hj ↦ β (firstAt (j * (M + 1) + M) (hpEnd_le j hj))
  have hex_drop : ∃ (j : ℕ) (hj : j < 2 * k),
      d (j + 1) (by omega) ≤ d j (by omega) := by
    by_contra hall
    push Not at hall
    have hgrow : ∀ j (hj : j ≤ 2 * k), d 0 (by omega) + (j : ℤ) ≤ d j (by omega) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hstep := hall m (by omega)
        omega
    have htop := hgrow (2 * k) le_rfl
    have hbd0 := hβ_bound (firstAt (0 * (M + 1) + M) (hpEnd_le 0 (by omega)))
      (hBeforeC_mono (hfirstAt_le (0 * (M + 1) + M) (hpEnd_le 0 (by omega))) hiStar_bc)
    have hbd2k := hβ_bound (firstAt (2 * k * (M + 1) + M) (hpEnd_le (2 * k) (by omega)))
      (hBeforeC_mono (hfirstAt_le (2 * k * (M + 1) + M) (hpEnd_le (2 * k) (by omega))) hiStar_bc)
    dsimp only [d] at htop
    omega
  rcases hex_drop with ⟨j, hj, hdrop⟩
  rcases hblock j (by omega) with ⟨_, _, _, _, _, hstep_j⟩
  rcases hblock (j + 1) (by omega) with ⟨C', _, hC'_in, hC'_β, htE'_C', _⟩
  have hpS' : (j + 1) * (M + 1) ≤ (2 * k + 1) * (M + 1) :=
    Nat.mul_le_mul_right (M + 1) (by omega)
  rcases hstep_j hpS' with ⟨htS'_eq, hβ_tS'⟩
  set tS' := firstAt ((j + 1) * (M + 1)) hpS'
  set tE' := firstAt ((j + 1) * (M + 1) + M) (hpEnd_le (j + 1) (by omega))
  have htS'_le_tE' : tS' ≤ tE' :=
    hfirstAt_mono ((j + 1) * (M + 1)) ((j + 1) * (M + 1) + M) hpS' (hpEnd_le (j + 1) (by omega))
      (by omega)
  have htE'_le_iStar : tE' ≤ iStar :=
    hfirstAt_le ((j + 1) * (M + 1) + M) (hpEnd_le (j + 1) (by omega))
  have hnot_in_C' : (f ⟨tS', by omega⟩).state ∉ C' := by
    intro hmem
    rcases hC'_β _ hmem with ⟨s, hs, _, hsE, hst_s, hβ_s⟩
    have hβeq := hβ_eq_of_state_eq (show tS' ≤ r by omega) hs
      (hBeforeC_mono (by omega) hiStar_bc) (hBeforeC_mono (by omega) hiStar_bc) hst_s.symm
    rw [htS'_eq, hβ_tS', hβ_s] at hβeq
    have hβ_tE'_eq : β tE' = d (j + 1) (by omega) := rfl
    have hβ_tE_eq : β (firstAt (j * (M + 1) + M) (hpEnd_le j (by omega))) =
        d j (by omega) := rfl
    rw [hβ_tE'_eq, hβ_tE_eq] at hβeq
    omega
  let Qpred : ℕ → Prop := fun s ↦ ∃ (h1 : tS' ≤ s) (h2 : s ≤ tE'),
    (f ⟨s, by omega⟩).state ∈ C'
  have hexQ : ∃ s, Qpred s := ⟨tE', htS'_le_tE', le_rfl, htE'_C'⟩
  let sStar := Nat.find hexQ
  rcases Nat.find_spec hexQ with ⟨hs1, hs2, hsC'⟩
  have hs_gt : tS' < sStar := by
    by_contra hle
    have heq : sStar = tS' := by omega
    have hfin : (⟨sStar, by omega⟩ : Fin (r + 1)) = ⟨tS', by omega⟩ := by ext; exact heq
    rw [hfin] at hsC'
    exact hnot_in_C' hsC'
  have hprev_not_C' : (f ⟨sStar - 1, by omega⟩).state ∉ C' := by
    intro hmem
    exact Nat.find_min hexQ (show sStar - 1 < sStar by omega) ⟨by omega, by omega, hmem⟩
  rcases hC'_in _ hsC' with ⟨zPrev, hzPrevC', hzPrev_step⟩
  have hz_ne : (f ⟨sStar - 1, by omega⟩).state ≠ zPrev := fun heq ↦
    hprev_not_C' (heq ▸ hzPrevC')
  have htl_ge : (j + 1) * (M + 1) ≤ leftLen (sStar - 1) := by
    rw [← hfirstAt_eq ((j + 1) * (M + 1)) hpS']
    exact hleftLen_mono (by omega) (by omega)
  have htl_lt : leftLen (sStar - 1) < (j + 1) * (M + 1) + M :=
    hfirstAt_lt ((j + 1) * (M + 1) + M) (hpEnd_le (j + 1) (by omega)) (sStar - 1) (by omega)
  have hbc_prev : BeforeC (sStar - 1) := hBeforeC_mono (by omega) hiStar_bc
  rcases hdecomp (sStar - 1) (by omega) hbc_prev.2.1 hbc_prev.2.2 with ⟨_, _, hUprev⟩
  have hll_prev : (f ⟨sStar - 1, by omega⟩).leftRead.length =
      (j + 1) * (M + 1) + (leftLen (sStar - 1) - (j + 1) * (M + 1)) := by
    rw [← hleftLen_val (sStar - 1) (by omega)]; omega
  rcases abBlocks_getElem_a (a := a) (b := b) (M := M) (n := S) (j := j + 1)
    (r := leftLen (sStar - 1) - (j + 1) * (M + 1)) (by omega) (by omega) with ⟨rest, hdrop_a⟩
  rw [← hll_prev] at hdrop_a
  have hfin_s : (⟨sStar - 1 + 1, by omega⟩ : Fin (r + 1)) = ⟨sStar, by omega⟩ := by
    ext; dsimp; omega
  rcases hstep_1lim (sStar - 1) (by omega) with ⟨x, hm, hu, _, _⟩ | ⟨y, hm, _, _, _⟩
  · rw [hfin_s] at hm hu
    have hxa : x = a := by
      rw [hUprev, hdrop_a] at hu
      simp only [List.cons_append, List.cons.injEq] at hu
      exact hu.1.symm
    subst x
    have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
      h1rev.isReversible.isBackwardDeterministic
      (f ⟨sStar - 1, by omega⟩).state zPrev (f ⟨sStar, by omega⟩).state
      (some a) none (some a) none hm hzPrev_step (fun h ↦ hz_ne (Prod.mk.inj h).1)
    exact not_labelsDisjoint_self (some a) none hdisj
  · rw [hfin_s] at hm
    have hdisj := (isBackwardDeterministic_iff_labelsDisjoint A).mp
      h1rev.isReversible.isBackwardDeterministic
      zPrev (f ⟨sStar - 1, by omega⟩).state (f ⟨sStar, by omega⟩).state
      (some a) none none (some y) hzPrev_step hm (by simp)
    rcases labelsDisjoint_iff.mp hdisj with ⟨_, _, _, hy, _⟩ | ⟨_, _, hx, _, _⟩
    · cases hy
    · cases hx

/-- Every language in `2rev1LIN` is in `2revLIN`. -/
theorem twoRev1LIN_subset_twoRevLIN : twoRev1LIN V ⊆ twoRevLIN V := by
  intro L hL
  rcases mem_twoRev1LIN_iff.mp hL with ⟨Q, hfin, A, h1rev, rfl⟩
  exact mem_twoRevLIN_iff.mpr ⟨Q, hfin, A, h1rev.isReversible, rfl⟩

/-- `L_{wcb^n}` is accepted by the 2-state R-2H automaton from `main.tex:351`:
`δ(q₀, (b, b)) = {q₀}`, `δ(q₀, (a, λ)) = {q₀}`, `δ(q₀, (c, λ)) = {q_f}`, `F = {q_f}`. -/
theorem langWcbn_mem_twoRevLIN {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    langWcbn a b c ∈ twoRevLIN V := by
  classical
  let A : TwoHeadAutomaton V Bool :=
    { start := false
      step := fun q o₁ o₂ ↦
        if q = false ∧ o₁ = some b ∧ o₂ = some b then {false}
        else if q = false ∧ o₁ = some a ∧ o₂ = none then {false}
        else if q = false ∧ o₁ = some c ∧ o₂ = none then {true}
        else ∅
      accept := {true} }
  have hmem_step : ∀ q o₁ o₂ q', q' ∈ A.step q o₁ o₂ →
      (q = false ∧ o₁ = some b ∧ o₂ = some b ∧ q' = false) ∨
      (q = false ∧ o₁ = some a ∧ o₂ = none ∧ q' = false) ∨
      (q = false ∧ o₁ = some c ∧ o₂ = none ∧ q' = true) := by
    intro q o₁ o₂ q' h
    simp only [A] at h
    split_ifs at h with h1 h2 h3
    · exact Or.inl ⟨h1.1, h1.2.1, h1.2.2, h⟩
    · exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2, h⟩)
    · exact Or.inr (Or.inr ⟨h3.1, h3.2.1, h3.2.2, h⟩)
    · exact False.elim h
  have hdet : A.IsDeterministic := by
    rw [isDeterministic_iff_labelsDisjoint, isLambdaFree_iff]
    refine ⟨fun q ↦ by simp [A], fun q q₁ q₂ x₁ y₁ x₂ y₂ h₁ h₂ hne ↦ ?_⟩
    rcases hmem_step q x₁ y₁ q₁ h₁ with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hmem_step false x₂ y₂ q₂ h₂ with
        ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
    · exact False.elim (hne rfl)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨b, a, rfl, rfl, hab.symm⟩)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨b, c, rfl, rfl, hbc⟩)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, b, rfl, rfl, hab⟩)
    · exact False.elim (hne rfl)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, c, rfl, rfl, hac⟩)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨c, b, rfl, rfl, hbc.symm⟩)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨c, a, rfl, rfl, hac.symm⟩)
    · exact False.elim (hne rfl)
  have hbwd : A.IsBackwardDeterministic := by
    rw [isBackwardDeterministic_iff_labelsDisjoint]
    intro q₁ q₁' q₂ x₁ y₁ x₂ y₂ h₁ h₂ hne
    rcases hmem_step q₁ x₁ y₁ q₂ h₁ with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hmem_step q₁' x₂ y₂ _ h₂ with
        ⟨rfl, rfl, rfl, h0⟩ | ⟨rfl, rfl, rfl, h0⟩ | ⟨rfl, rfl, rfl, h0⟩
    · exact False.elim (hne rfl)
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨b, a, rfl, rfl, hab.symm⟩)
    · cases h0
    · exact labelsDisjoint_iff.mpr (Or.inl ⟨a, b, rfl, rfl, hab⟩)
    · exact False.elim (hne rfl)
    · cases h0
    · cases h0
    · cases h0
    · exact False.elim (hne rfl)
  rw [mem_twoRevLIN_iff]
  refine ⟨Bool, inferInstance, A, isReversible_iff.mpr ⟨hdet, hbwd⟩, ?_⟩
  ext x
  rw [mem_accepts_iff, mem_langWcbn_iff]
  constructor
  · rintro ⟨qf, hqf, hreach⟩
    have hqft : qf = true := hqf
    subst hqft
    have haux : ∀ q x, A.Reaches (q, x) (true, []) →
        (q = false → ∃ w : List V, (∀ y ∈ w, y = a ∨ y = b) ∧
          x = w ++ [c] ++ List.replicate (letterCount b w) b) ∧
        (q = true → x = []) := by
      intro q x hr
      generalize hc₁ : (q, x) = c₁ at hr
      induction hr using Relation.ReflTransGen.head_induction_on generalizing q x with
      | refl =>
        rcases Prod.mk.inj hc₁ with ⟨rfl, rfl⟩
        exact ⟨fun h ↦ Bool.false_ne_true h.symm |>.elim, fun _ ↦ rfl⟩
      | @head u v hstep _ ih =>
        cases hc₁
        rcases ih (q := v.1) (x := v.2) rfl with ⟨ihf, iht⟩
        rcases step_iff.mp hstep with ⟨o₁, o₂, hm, hx⟩
        dsimp only at hm hx
        rcases hmem_step q o₁ o₂ v.1 hm with
          ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩ | ⟨rfl, rfl, rfl, hv⟩
        · rcases ihf hv with ⟨w, hwab, hveq⟩
          refine ⟨fun _ ↦ ⟨b :: w, fun y hy ↦ ?_, ?_⟩,
            fun h ↦ Bool.false_ne_true h |>.elim⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Or.inr rfl
            · exact hwab y hy'
          · rw [hx, hveq]
            simp [letterCount_cons_self, List.replicate_succ', List.append_assoc]
        · rcases ihf hv with ⟨w, hwab, hveq⟩
          refine ⟨fun _ ↦ ⟨a :: w, fun y hy ↦ ?_, ?_⟩,
            fun h ↦ Bool.false_ne_true h |>.elim⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact Or.inl rfl
            · exact hwab y hy'
          · rw [hx, hveq]
            simp [letterCount_cons_ne hab, List.append_assoc]
        · have hv2 : v.2 = [] := iht hv
          refine ⟨fun _ ↦ ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), ?_⟩,
            fun h ↦ Bool.false_ne_true h |>.elim⟩
          simp [hx, hv2]
    exact (haux false x hreach).1 rfl
  · rintro ⟨w, hwab, rfl⟩
    refine ⟨true, rfl, ?_⟩
    induction w with
    | nil =>
      exact Relation.ReflTransGen.single
        (step_iff.mpr ⟨some c, none, by simp [A, hac.symm, hbc.symm], by simp⟩)
    | cons y ys ih =>
      have hys_ab : ∀ z ∈ ys, z = a ∨ z = b := fun z hz ↦ hwab z (List.mem_cons_of_mem y hz)
      have ih' := ih hys_ab
      rcases hwab y List.mem_cons_self with hy | hy
      · subst y
        have hs : A.Step (false, (a :: ys) ++ [c] ++ List.replicate (letterCount b (a :: ys)) b)
            (false, ys ++ [c] ++ List.replicate (letterCount b ys) b) := by
          refine step_iff.mpr ⟨some a, none, by simp [A, hab], ?_⟩
          simp [letterCount_cons_ne hab]
        exact Relation.ReflTransGen.head hs ih'
      · subst y
        have hs : A.Step (false, (b :: ys) ++ [c] ++ List.replicate (letterCount b (b :: ys)) b)
            (false, ys ++ [c] ++ List.replicate (letterCount b ys) b) := by
          refine step_iff.mpr ⟨some b, some b, by simp [A], ?_⟩
          simp [letterCount_cons_self, List.replicate_succ', List.append_assoc]
        exact Relation.ReflTransGen.head hs ih'

/-- **Theorem 7** (`main.tex:346–354`):
The class `2rev1LIN` is a proper subclass of `2revLIN` over any alphabet containing at least
three distinct symbols. -/
theorem twoRev1LIN_ssubset_twoRevLIN (h3 : ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    twoRev1LIN V ⊂ twoRevLIN V := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨twoRev1LIN_subset_twoRevLIN, fun heq ↦ ?_⟩
  rcases h3 with ⟨a, b, c, hab, hac, hbc⟩
  have hmem : langWcbn a b c ∈ twoRev1LIN V := heq ▸ langWcbn_mem_twoRevLIN hab hac hbc
  exact langWcbn_not_mem_twoRev1LIN hab hac hbc hmem

end LemmaWcbn

end Papers.arxiv_2507_15317
