module

public import Papers.arxiv_2512_17071.Gadgets

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Kun, László Márton Tóth,
   "Graphings with few circulations", arXiv:2512.17071, https://arxiv.org/abs/2512.17071.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Odd-Cycle Blowup Gadgets

Formalizes the odd-cycle blowup gadget `oddCycleBlowup` (`(C_{2L+1} × [d]) \ {((0, 0), (1, 0))}`)
from Kun–Tóth (`arXiv:2512.17071`), including vertex degrees (`2d - 1` at `(0, 0)` and `(1, 0)`,
`2d` elsewhere), walk homomorphisms `oddCycleBlowupHomOfWalk`, explicit odd cycles
`oddCycleBlowupCycle`, balanced orientations `oddCycleBlowupBalancedOrient`, and `d`-label
Schreier decorations `oddCycleBlowupSchreierFlow`. Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

private lemma sum_eq_of_unique_pos_neg {V : Type*} [Fintype V]
    (f : V → ℝ) (hf : ∀ y, f y ∈ ({-1, 0, 1} : Set ℝ))
    (y₁ y₂ : V) (hy₁ : f y₁ = 1 ∧ ∀ y, f y = 1 → y = y₁)
    (hy₂ : f y₂ = -1 ∧ ∀ y, f y = -1 → y = y₂) :
    ∑ y : V, f y = 0 := by
  classical
  have hne : y₁ ≠ y₂ := fun h ↦ by linarith [hy₁.1, hy₂.1, congrArg f h]
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ y₁),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ y₂⟩)]
  have hz : ∑ y ∈ (Finset.univ.erase y₁).erase y₂, f y = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hm := hf y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with h | h | h
      · exact absurd (hy₂.2 y h) (Finset.ne_of_mem_erase hy)
      · exact h
      · exact absurd (hy₁.2 y h) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy))
  rw [hy₁.1, hy₂.1, hz]; ring

private lemma sum_eq_of_unique_val {V : Type*} [Fintype V]
    (f : V → ℝ) (hf : ∀ y, f y ∈ ({-1, 0, 1} : Set ℝ)) (v : ℝ)
    (y₀ : V) (hy₀ : f y₀ = v) (huniq : ∀ y, f y = v → y = y₀) (hno : ∀ y, f y ≠ -v) :
    ∑ y : V, f y = v := by
  have hv : v = 1 ∨ v = -1 := by
    have hm := hf y₀; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · exact Or.inr (hy₀.symm.trans h)
    · exfalso; exact hno y₀ (by linarith)
    · exact Or.inl (hy₀.symm.trans h)
  rw [Finset.sum_eq_single y₀]
  · exact hy₀
  · intro y _ hy
    have hm := hf y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h
    · rcases hv with rfl | rfl
      · exact absurd h (hno y)
      · exact absurd (huniq y h) hy
    · exact h
    · rcases hv with rfl | rfl
      · exact absurd (huniq y h) hy
      · exact absurd (by linarith : f y = -(-1)) (hno y)
  · intro h; exact absurd (Finset.mem_univ y₀) h

private lemma flow_sum_zero_of_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → V → ℝ) (hf : ∀ x y, f x y ∈ ({-1, 0, 1} : Set ℝ))
    (hz : ∀ {x y}, ¬G.Adj x y → f x y = 0) {x : V}
    (h1 : ∃! y, G.Adj x y ∧ f x y = 1) (h2 : ∃! y, G.Adj x y ∧ f x y = -1) :
    ∑ y : V, f x y = 0 := by
  obtain ⟨y₁, ⟨_, hy₁⟩, hu₁⟩ := h1; obtain ⟨y₂, ⟨_, hy₂⟩, hu₂⟩ := h2
  exact sum_eq_of_unique_pos_neg _ (hf x) y₁ y₂
    ⟨hy₁, fun y hy ↦ hu₁ y ⟨by_contra fun hn ↦ by linarith [hz hn], hy⟩⟩
    ⟨hy₂, fun y hy ↦ hu₂ y ⟨by_contra fun hn ↦ by linarith [hz hn], hy⟩⟩

private lemma flow_sum_val_of_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    (f : V → V → ℝ) (hf : ∀ x y, f x y ∈ ({-1, 0, 1} : Set ℝ))
    (hz : ∀ {x y}, ¬G.Adj x y → f x y = 0) {x : V} {v : ℝ} (hv : v ≠ 0)
    (h1 : ∃! y, G.Adj x y ∧ f x y = v) (hno : ∀ y, f x y ≠ -v) :
    ∑ y : V, f x y = v := by
  obtain ⟨y₀, ⟨_, hy₀⟩, hu⟩ := h1
  exact sum_eq_of_unique_val _ (hf x) v y₀ hy₀
    (fun y hy ↦ hu y ⟨by_contra fun hn ↦ hv (hy.symm.trans (hz hn)), hy⟩) hno

section OddCycleBlowup

private lemma fin_one_val_eq {n : ℕ} [NeZero n] (hn : 1 < n) : ((1 : Fin n) : ℕ) = 1 := by
  change 1 % n = 1; exact Nat.mod_eq_of_lt hn

/-- Odd-cycle blowup gadget `C_{2L+1} × [d]` with the single edge `((0, 0), (1, 0))` removed. -/
def oddCycleBlowup (d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L) :
    SimpleGraph (Fin (2 * L + 1) × Fin d) where
  Adj x y :=
    (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) ∧
      s(x, y) ≠ s((0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩))
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨h1, _⟩ ↦ by
    have : NeZero (2 * L + 1) := ⟨by omega⟩
    have h10 : (1 : Fin (2 * L + 1)) = 0 :=
      h1.elim (fun h ↦ add_left_cancel (a := x.1) (by rw [add_zero]; exact h.symm))
        (fun h ↦ add_left_cancel (a := x.1) (by rw [add_zero]; exact h.symm))
    have hv := congrArg Fin.val h10; rw [fin_one_val_eq (by omega), Fin.val_zero] at hv; omega⟩

instance instDecidableRelOddCycleBlowup {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    DecidableRel (oddCycleBlowup d L hd hL).Adj :=
  fun x y ↦ decidable_of_iff
    ((y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) ∧ s(x, y) ≠ s((0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)))
    (by simp only [oddCycleBlowup])

lemma oddCycleBlowup_adj_iff {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (x y : Fin (2 * L + 1) × Fin d) :
    (oddCycleBlowup d L hd hL).Adj x y ↔
      (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) ∧
        s(x, y) ≠ s((0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)) := by rfl

private lemma fin_sub_one_ne_add_one {L : ℕ} (hL : 1 ≤ L) (t : Fin (2 * L + 1)) :
    t - 1 ≠ t + 1 := fun h ↦ by
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  have hv := congrArg Fin.val h
  rw [Fin.val_sub, Fin.val_add, fin_one_val_eq (by omega)] at hv
  have hlt := t.isLt
  have hmod1 : (2 * L + 1 - 1 + t.1) % (2 * L + 1) = if t.1 = 0 then 2 * L else t.1 - 1 := by
    split_ifs with ht0
    · rw [ht0, add_zero]; exact Nat.mod_eq_of_lt (by omega)
    · rw [show 2 * L + 1 - 1 + t.1 = (t.1 - 1) + (2 * L + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (t.1 + 1) % (2 * L + 1) = if t.1 = 2 * L then 0 else t.1 + 1 := by
    split_ifs with htop
    · rw [htop, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2] at hv; split_ifs at hv <;> omega

private lemma oddCycleBlowup_neighborFinset {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (x : Fin (2 * L + 1) × Fin d) :
    (oddCycleBlowup d L hd hL).neighborFinset x =
      let full := ({x.1 - 1, x.1 + 1} : Finset (Fin (2 * L + 1))) ×ˢ Finset.univ
      if x = (0, ⟨0, by omega⟩) then full.erase (1, ⟨0, by omega⟩)
      else if x = (1, ⟨0, by omega⟩) then full.erase (0, ⟨0, by omega⟩)
      else full := by
  classical
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  have h01 : ((0 : Fin (2 * L + 1)) ≠ 1) := fun h ↦ by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, fin_one_val_eq (by omega)] at hv; omega
  ext y; simp only [SimpleGraph.mem_neighborFinset, oddCycleBlowup_adj_iff]
  have hfull : (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1) ↔
      y ∈ ({x.1 - 1, x.1 + 1} : Finset (Fin (2 * L + 1))) ×ˢ (Finset.univ : Finset (Fin d)) := by
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ,
      and_true]
    exact ⟨fun h ↦ h.elim Or.inr (fun h' ↦ Or.inl (eq_sub_of_add_eq h'.symm)),
      fun h ↦ h.elim (fun h' ↦ Or.inr (eq_add_of_sub_eq h'.symm)) Or.inl⟩
  split_ifs with hx0 hx1
  · subst hx0; simp only [Finset.mem_erase, ← hfull]
    have hne : s(((0, ⟨0, by omega⟩) : Fin (2 * L + 1) × Fin d), y) ≠
        s((0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)) ↔ y ≠ (1, ⟨0, by omega⟩) := by
      rw [ne_eq, ne_eq, Sym2.eq_iff]
      exact ⟨fun h hy ↦ h (Or.inl ⟨rfl, hy⟩), fun hy h ↦ h.elim (fun ⟨_, h2⟩ ↦ hy h2)
        (fun ⟨h1, _⟩ ↦ h01 (congrArg Prod.fst h1))⟩
    rw [hne, and_comm]
  · subst hx1; simp only [Finset.mem_erase, ← hfull]
    have hne : s(((1, ⟨0, by omega⟩) : Fin (2 * L + 1) × Fin d), y) ≠
        s((0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)) ↔ y ≠ (0, ⟨0, by omega⟩) := by
      rw [ne_eq, ne_eq, Sym2.eq_iff]
      exact ⟨fun h hy ↦ h (Or.inr ⟨rfl, hy⟩), fun hy h ↦ h.elim
        (fun ⟨h1, _⟩ ↦ h01 (congrArg Prod.fst h1).symm) (fun ⟨_, h2⟩ ↦ hy h2)⟩
    rw [hne, and_comm]
  · rw [← hfull, ne_eq, Sym2.eq_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ h'.elim (fun h1 ↦ hx0 h1.1) (fun h1 ↦ hx1 h1.1)⟩⟩

theorem oddCycleBlowup_degree_zero_zero {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowup d L hd hL).degree (0, ⟨0, by omega⟩) = 2 * d - 1 := by
  rw [SimpleGraph.degree, oddCycleBlowup_neighborFinset, ite_eq_left rfl]
  have hmem : ((1, ⟨0, by omega⟩) : Fin (2 * L + 1) × Fin d) ∈
      ({(0 : Fin (2 * L + 1)) - 1, 0 + 1} : Finset (Fin (2 * L + 1))) ×ˢ Finset.univ := by
    simp
  rw [Finset.card_erase_of_mem hmem, Finset.card_product,
    Finset.card_pair (fin_sub_one_ne_add_one hL 0), Finset.card_univ, Fintype.card_fin]

theorem oddCycleBlowup_degree_one_zero {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowup d L hd hL).degree (1, ⟨0, by omega⟩) = 2 * d - 1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  have hne : ((1, ⟨0, by omega⟩) : Fin (2 * L + 1) × Fin d) ≠ (0, ⟨0, by omega⟩) := fun h ↦ by
    have hv := congrArg (fun p : Fin (2 * L + 1) × Fin d ↦ p.1.val) h
    dsimp only at hv; rw [fin_one_val_eq (by omega), Fin.val_zero] at hv; omega
  rw [SimpleGraph.degree, oddCycleBlowup_neighborFinset, ite_eq_right hne, ite_eq_left rfl]
  have hmem : ((0, ⟨0, by omega⟩) : Fin (2 * L + 1) × Fin d) ∈
      ({(1 : Fin (2 * L + 1)) - 1, 1 + 1} : Finset (Fin (2 * L + 1))) ×ˢ Finset.univ := by
    simp
  rw [Finset.card_erase_of_mem hmem, Finset.card_product,
    Finset.card_pair (fin_sub_one_ne_add_one hL 1), Finset.card_univ, Fintype.card_fin]

theorem oddCycleBlowup_degree_of_ne {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {x : Fin (2 * L + 1) × Fin d}
    (hx0 : x ≠ (0, ⟨0, by omega⟩)) (hx1 : x ≠ (1, ⟨0, by omega⟩)) :
    (oddCycleBlowup d L hd hL).degree x = 2 * d := by
  rw [SimpleGraph.degree, oddCycleBlowup_neighborFinset, ite_eq_right hx0, ite_eq_right hx1,
    Finset.card_product, Finset.card_pair (fin_sub_one_ne_add_one hL x.1),
    Finset.card_univ, Fintype.card_fin]

/-- Explicit graph homomorphism `(t, j) ↦ w.getVert t.1` from `oddCycleBlowup d L hd hL` into any
graph `H` realizing a closed walk `w` of length `2 * L + 1` (in particular any odd cycle). -/
def oddCycleBlowupHomOfWalk {V : Type*} {H : SimpleGraph V} {d L : ℕ}
    (hd : 2 ≤ d) (hL : 1 ≤ L) {a : V} (w : H.Walk a a) (hw : w.length = 2 * L + 1) :
    oddCycleBlowup d L hd hL →g H where
  toFun x := w.getVert x.1.1
  map_rel' := by
    have : NeZero (2 * L + 1) := ⟨by omega⟩
    have hadj1 : ∀ t₁ t₂ : Fin (2 * L + 1), t₂ = t₁ + 1 →
        H.Adj (w.getVert t₁.1) (w.getVert t₂.1) := fun t₁ t₂ ht ↦ by
      have hv := congrArg Fin.val ht
      rw [Fin.val_add, fin_one_val_eq (by omega)] at hv
      by_cases htop : t₁.1 = 2 * L
      · have ht2 : t₂.1 = 0 := by rw [htop, Nat.mod_self] at hv; exact hv
        have hadj := w.adj_getVert_succ (by omega : 2 * L < w.length)
        rw [← hw, w.getVert_length] at hadj; rwa [htop, ht2, w.getVert_zero]
      · have ht2 : t₂.1 = t₁.1 + 1 := by rw [Nat.mod_eq_of_lt (by omega)] at hv; exact hv
        rw [ht2]; exact w.adj_getVert_succ (by omega)
    intro x y hxy; rw [oddCycleBlowup_adj_iff] at hxy
    exact hxy.1.elim (hadj1 x.1 y.1) (fun h ↦ (hadj1 y.1 x.1 h).symm)

@[simp] lemma oddCycleBlowupHomOfWalk_apply {V : Type*} {H : SimpleGraph V} {d L : ℕ}
    (hd : 2 ≤ d) (hL : 1 ≤ L) {a : V} (w : H.Walk a a) (hw : w.length = 2 * L + 1)
    (x : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupHomOfWalk hd hL w hw x = w.getVert x.1.1 := by rfl

private def cycVert (L : ℕ) : ℕ → Fin (2 * L + 1)
  | 0 => 0
  | k + 1 => ⟨2 * L - k, by omega⟩

private lemma cycVert_succ {L : ℕ} (hL : 1 ≤ L) (k : ℕ) (hk : k + 1 ≤ 2 * L) :
    cycVert L k = cycVert L (k + 1) + 1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  apply Fin.ext; rw [Fin.val_add, fin_one_val_eq (by omega)]
  cases k with
  | zero => simp [cycVert]
  | succ k => simp only [cycVert]; rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma cycVert_inj {L a b : ℕ} (ha : a ≤ 2 * L) (hb : b ≤ 2 * L)
    (h : cycVert L a = cycVert L b) : a = b := by
  have hv := congrArg Fin.val h
  cases a <;> cases b <;> simp only [cycVert, Fin.val_zero] at hv <;> omega

private def oddCycleBlowupWalkAux {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    ∀ k : ℕ, k ≤ 2 * L →
      (oddCycleBlowup d L hd hL).Walk (cycVert L k, ⟨1, by omega⟩) (0, ⟨1, by omega⟩)
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, hk =>
    have hadj : (oddCycleBlowup d L hd hL).Adj
        (cycVert L (k + 1), ⟨1, by omega⟩) (cycVert L k, ⟨1, by omega⟩) := by
      rw [oddCycleBlowup_adj_iff]; refine ⟨Or.inl (cycVert_succ hL k hk), ?_⟩
      simp only [ne_eq, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨⟨_, h⟩, _⟩ | ⟨_, ⟨_, h⟩⟩) <;> omega
    SimpleGraph.Walk.cons hadj (oddCycleBlowupWalkAux hd hL k (by omega))

/-- Explicit cycle of length `2 * L + 1` in `oddCycleBlowup d L hd hL` traversing
`(0, 1) → (1, 1) → ... → (2L, 1) → (0, 1)`. -/
def oddCycleBlowupCycle {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowup d L hd hL).Walk (0, ⟨1, by omega⟩) (0, ⟨1, by omega⟩) :=
  have hadj0 : (oddCycleBlowup d L hd hL).Adj
      (0, ⟨1, by omega⟩) (cycVert L (2 * L), ⟨1, by omega⟩) := by
    have : NeZero (2 * L + 1) := ⟨by omega⟩
    rw [oddCycleBlowup_adj_iff]; refine ⟨Or.inl (Fin.ext ?_), ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, 2 * L = k + 1 := ⟨2 * L - 1, by omega⟩
      have hcv : (cycVert L (2 * L)).1 = 1 := by
        rw [congrArg (fun n ↦ (cycVert L n).1) hk]; dsimp only [cycVert]; omega
      dsimp only; rw [Fin.val_add, Fin.val_zero, zero_add, fin_one_val_eq (by omega), hcv]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp only [ne_eq, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff]
      rintro (⟨⟨_, h⟩, _⟩ | ⟨_, ⟨_, h⟩⟩) <;> omega
  SimpleGraph.Walk.cons hadj0 (oddCycleBlowupWalkAux hd hL (2 * L) le_rfl)

private lemma length_oddCycleBlowupWalkAux {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (k : ℕ) (hk : k ≤ 2 * L) : (oddCycleBlowupWalkAux hd hL k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [oddCycleBlowupWalkAux, SimpleGraph.Walk.length_cons, ih (by omega)]

private lemma getVert_oddCycleBlowupWalkAux {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (k : ℕ) (hk : k ≤ 2 * L) (i : ℕ) (hi : i ≤ k) :
    (oddCycleBlowupWalkAux hd hL k hk).getVert i = (cycVert L (k - i), ⟨1, by omega⟩) := by
  induction k generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [oddCycleBlowupWalkAux, SimpleGraph.Walk.getVert_cons_succ,
        ih (by omega) i (by omega), Nat.succ_sub_succ]

theorem oddCycleBlowupCycle_length {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowupCycle hd hL).length = 2 * L + 1 := by
  rw [oddCycleBlowupCycle, SimpleGraph.Walk.length_cons, length_oddCycleBlowupWalkAux]

theorem isCycle_oddCycleBlowupCycle {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowupCycle hd hL).IsCycle := by
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by rw [oddCycleBlowupCycle_length]; omega⟩
  rw [← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
  intro i hi j hj hij
  have hnil : ¬(oddCycleBlowupCycle hd hL).Nil := by
    rw [← SimpleGraph.Walk.length_eq_zero_iff, oddCycleBlowupCycle_length]; omega
  have hlen : (oddCycleBlowupCycle hd hL).tail.length = 2 * L := by
    have h1 := SimpleGraph.Walk.length_tail_add_one hnil
    rw [oddCycleBlowupCycle_length] at h1; omega
  simp only [Set.mem_ofPred_eq, hlen] at hi hj
  rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail, oddCycleBlowupCycle,
    SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ] at hij
  rw [getVert_oddCycleBlowupWalkAux hd hL (2 * L) le_rfl i hi,
    getVert_oddCycleBlowupWalkAux hd hL (2 * L) le_rfl j hj] at hij
  have hsub := cycVert_inj (by omega) (by omega) (congrArg Prod.fst hij)
  omega

/-- Balanced orientation on `oddCycleBlowup d L hd hL`: edges from `t` to `t + 1` carry `+1`,
leaving net sum `-1` at `(0, 0)`, `+1` at `(1, 0)`, and `0` elsewhere. -/
def oddCycleBlowupBalancedOrient (d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L)
    (x y : Fin (2 * L + 1) × Fin d) : ℝ :=
  if (oddCycleBlowup d L hd hL).Adj x y then (if y.1 = x.1 + 1 then 1 else -1) else 0

private lemma oddCycleBlowup_fin_disj {L : ℕ} (hL : 1 ≤ L) (t₁ t₂ : Fin (2 * L + 1)) :
    ¬(t₂ = t₁ + 1 ∧ t₁ = t₂ + 1) := fun ⟨h1, h2⟩ ↦ by
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  have hsum : t₁ + 1 + 1 = t₁ := by rw [← h1, ← h2]
  have hv := congrArg Fin.val hsum
  rw [Fin.val_add, Fin.val_add, fin_one_val_eq (by omega), Nat.mod_add_mod] at hv
  have hlt := t₁.isLt
  by_cases h : t₁.1 + 2 < 2 * L + 1
  · rw [Nat.mod_eq_of_lt h] at hv; omega
  · rw [show t₁.1 + 1 + 1 = (t₁.1 + 1 + 1 - (2 * L + 1)) + (2 * L + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma oddCycleBlowupBalancedOrient_antisymm {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (x y : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupBalancedOrient d L hd hL y x = -oddCycleBlowupBalancedOrient d L hd hL x y := by
  dsimp only [oddCycleBlowupBalancedOrient]
  by_cases h : (oddCycleBlowup d L hd hL).Adj x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases ((oddCycleBlowup_adj_iff hd hL x y).mp h).1 with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (fun h2 ↦ oddCycleBlowup_fin_disj hL x.1 y.1 ⟨h1, h2⟩)]
    · rw [ite_eq_right (fun h2 ↦ oddCycleBlowup_fin_disj hL x.1 y.1 ⟨h2, h1⟩), ite_eq_left h1]
      ring
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), neg_zero]

lemma oddCycleBlowupBalancedOrient_eq_zero_of_not_adj {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {x y : Fin (2 * L + 1) × Fin d} (hnot : ¬(oddCycleBlowup d L hd hL).Adj x y) :
    oddCycleBlowupBalancedOrient d L hd hL x y = 0 := by
  simp [oddCycleBlowupBalancedOrient, hnot]

lemma oddCycleBlowupBalancedOrient_mem_pm_one {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {x y : Fin (2 * L + 1) × Fin d} (hadj : (oddCycleBlowup d L hd hL).Adj x y) :
    oddCycleBlowupBalancedOrient d L hd hL x y ∈ ({1, -1} : Set ℝ) := by
  dsimp only [oddCycleBlowupBalancedOrient]; rw [ite_eq_left hadj]; split_ifs <;> simp

/-- `d`-label Schreier decoration on `oddCycleBlowup d L hd hL`: every edge `t → t + 1` between
`(t, j₁)` and `(t + 1, j₂)` carries label `Equiv.swap 0 c₀ (j₁ + j₂)` directed `t → t + 1`, so
`(0, 0)` lacks `c₀`-OUT and `(1, 0)` lacks `c₀`-IN. -/
def oddCycleBlowupSchreierFlow (d L : ℕ) (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) : ℝ :=
  if (oddCycleBlowup d L hd hL).Adj x y then
    if y.1 = x.1 + 1 then
      if Equiv.swap ⟨0, by omega⟩ c₀ (x.2 + y.2) = c then 1 else 0
    else
      if Equiv.swap ⟨0, by omega⟩ c₀ (y.2 + x.2) = c then -1 else 0
  else 0

lemma oddCycleBlowupSchreierFlow_antisymm {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupSchreierFlow d L hd hL c₀ c y x =
      -oddCycleBlowupSchreierFlow d L hd hL c₀ c x y := by
  dsimp only [oddCycleBlowupSchreierFlow]
  by_cases h : (oddCycleBlowup d L hd hL).Adj x y
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rcases ((oddCycleBlowup_adj_iff hd hL x y).mp h).1 with h1 | h1
    · rw [ite_eq_left h1, ite_eq_right (fun h2 ↦ oddCycleBlowup_fin_disj hL x.1 y.1 ⟨h1, h2⟩)]
      split_ifs <;> ring
    · rw [ite_eq_right (fun h2 ↦ oddCycleBlowup_fin_disj hL x.1 y.1 ⟨h2, h1⟩), ite_eq_left h1]
      split_ifs <;> ring
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.symm), neg_zero]

lemma oddCycleBlowupSchreierFlow_eq_zero_of_not_adj {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) {x y : Fin (2 * L + 1) × Fin d}
    (hnot : ¬(oddCycleBlowup d L hd hL).Adj x y) :
    oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = 0 := by
  simp [oddCycleBlowupSchreierFlow, hnot]

lemma oddCycleBlowupSchreierFlow_mem_neg_one_zero_one {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupSchreierFlow d L hd hL c₀ c x y ∈ ({-1, 0, 1} : Set ℝ) := by
  dsimp only [oddCycleBlowupSchreierFlow]; split_ifs <;> simp

lemma oddCycleBlowupSchreierFlow_existsUnique_ne_zero {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ : Fin d) {x y : Fin (2 * L + 1) × Fin d} (hadj : (oddCycleBlowup d L hd hL).Adj x y) :
    ∃! c : Fin d, oddCycleBlowupSchreierFlow d L hd hL c₀ c x y ≠ 0 := by
  dsimp only [oddCycleBlowupSchreierFlow]; simp_rw [ite_eq_left hadj]
  by_cases h1 : y.1 = x.1 + 1
  · simp_rw [ite_eq_left h1]
    refine ⟨Equiv.swap ⟨0, by omega⟩ c₀ (x.2 + y.2), by simp, fun c' hc' ↦ ?_⟩
    dsimp only at hc'
    by_cases heq : Equiv.swap ⟨0, by omega⟩ c₀ (x.2 + y.2) = c'
    · exact heq.symm
    · rw [ite_eq_right heq] at hc'; exact absurd rfl hc'
  · simp_rw [ite_eq_right h1]
    refine ⟨Equiv.swap ⟨0, by omega⟩ c₀ (y.2 + x.2), by simp, fun c' hc' ↦ ?_⟩
    dsimp only at hc'
    by_cases heq : Equiv.swap ⟨0, by omega⟩ c₀ (y.2 + x.2) = c'
    · exact heq.symm
    · rw [ite_eq_right heq] at hc'; exact absurd rfl hc'

theorem oddCycleBlowupSchreierFlow_sum_eq_balancedOrient {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ : Fin d) (x y : Fin (2 * L + 1) × Fin d) :
    ∑ c : Fin d, oddCycleBlowupSchreierFlow d L hd hL c₀ c x y =
      oddCycleBlowupBalancedOrient d L hd hL x y := by
  dsimp only [oddCycleBlowupSchreierFlow, oddCycleBlowupBalancedOrient]
  by_cases h : (oddCycleBlowup d L hd hL).Adj x y
  · simp_rw [ite_eq_left h]; split_ifs <;> simp
  · simp [h]

private lemma oddCycleBlowup_dir_iff {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) (s : Bool) :
    ((oddCycleBlowup d L hd hL).Adj x y ∧
      oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = if s then 1 else -1) ↔
      (oddCycleBlowup d L hd hL).Adj x y ∧ (if s then y.1 = x.1 + 1 else x.1 = y.1 + 1) ∧
      y.2 = Equiv.swap ⟨0, by omega⟩ c₀ c - x.2 := by
  have : NeZero d := ⟨by omega⟩
  constructor
  · rintro ⟨hadj, h⟩
    dsimp only [oddCycleBlowupSchreierFlow] at h; rw [ite_eq_left hadj] at h
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    · by_cases h1 : y.1 = x.1 + 1
      · rw [ite_eq_left h1] at h; split_ifs at h <;> norm_num at h
      · rw [ite_eq_right h1] at h
        by_cases heq : Equiv.swap ⟨0, by omega⟩ c₀ (y.2 + x.2) = c
        · have hxy := ((oddCycleBlowup_adj_iff hd hL x y).mp hadj).1.resolve_left h1
          have hsum : y.2 + x.2 = Equiv.swap ⟨0, by omega⟩ c₀ c := by
            simpa using congrArg (Equiv.swap ⟨0, by omega⟩ c₀) heq
          exact ⟨hadj, hxy, eq_sub_of_add_eq hsum⟩
        · rw [ite_eq_right heq] at h; norm_num at h
    · by_cases h1 : y.1 = x.1 + 1
      · rw [ite_eq_left h1] at h
        by_cases heq : Equiv.swap ⟨0, by omega⟩ c₀ (x.2 + y.2) = c
        · have hsum : x.2 + y.2 = Equiv.swap ⟨0, by omega⟩ c₀ c := by
            simpa using congrArg (Equiv.swap ⟨0, by omega⟩ c₀) heq
          exact ⟨hadj, h1, eq_sub_of_add_eq' hsum⟩
        · rw [ite_eq_right heq] at h; norm_num at h
      · rw [ite_eq_right h1] at h; split_ifs at h <;> norm_num at h
  · rintro ⟨hadj, h1, h2⟩; refine ⟨hadj, ?_⟩
    dsimp only [oddCycleBlowupSchreierFlow]; rw [ite_eq_left hadj]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    · have hne : ¬(y.1 = x.1 + 1) := fun h2' ↦ oddCycleBlowup_fin_disj hL x.1 y.1 ⟨h2', h1⟩
      rw [ite_eq_right hne, ite_eq_left (by rw [eq_sub_iff_add_eq.mp h2]; simp)]
    · rw [ite_eq_left h1, ite_eq_left (by rw [eq_sub_iff_add_eq'.mp h2]; simp)]

private lemma oddCycleBlowup_dir_true_iff {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) :
    ((oddCycleBlowup d L hd hL).Adj x y ∧
      oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = 1) ↔
      (oddCycleBlowup d L hd hL).Adj x y ∧ y.1 = x.1 + 1 ∧
      y.2 = Equiv.swap ⟨0, by omega⟩ c₀ c - x.2 := by
  simpa using oddCycleBlowup_dir_iff hd hL c₀ c x y true

private lemma oddCycleBlowup_dir_false_iff {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) (x y : Fin (2 * L + 1) × Fin d) :
    ((oddCycleBlowup d L hd hL).Adj x y ∧
      oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = -1) ↔
      (oddCycleBlowup d L hd hL).Adj x y ∧ x.1 = y.1 + 1 ∧
      y.2 = Equiv.swap ⟨0, by omega⟩ c₀ c - x.2 := by
  simpa using oddCycleBlowup_dir_iff hd hL c₀ c x y false

theorem oddCycleBlowupSchreierFlow_out_unique {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) {x : Fin (2 * L + 1) × Fin d}
    (hx : x = (0, ⟨0, by omega⟩) → c ≠ c₀) :
    ∃! y : Fin (2 * L + 1) × Fin d, (oddCycleBlowup d L hd hL).Adj x y ∧
      oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = 1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩; have : NeZero d := ⟨by omega⟩
  simp_rw [oddCycleBlowup_dir_true_iff hd hL c₀ c]
  let y₀ : Fin (2 * L + 1) × Fin d := (x.1 + 1, Equiv.swap ⟨0, by omega⟩ c₀ c - x.2)
  have hadj : (oddCycleBlowup d L hd hL).Adj x y₀ := by
    rw [oddCycleBlowup_adj_iff]; refine ⟨Or.inl rfl, ?_⟩
    simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    refine ⟨fun hx0 hy0 ↦ hx hx0 ?_, fun hx1 hy0 ↦ ?_⟩
    · have hv : Equiv.swap ⟨0, by omega⟩ c₀ c - x.2 = 0 := congrArg Prod.snd hy0
      rw [show x.2 = 0 from congrArg Prod.snd hx0, sub_zero] at hv
      exact (Equiv.swap ⟨0, by omega⟩ c₀).injective (hv.trans (by simp))
    · have h2 : (1 : Fin (2 * L + 1)) + 1 = 0 :=
        (congrArg (· + 1) (congrArg Prod.fst hx1)).symm.trans (congrArg Prod.fst hy0)
      have hv := congrArg Fin.val h2
      rw [Fin.val_add, fin_one_val_eq (by omega), Fin.val_zero,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  exact ⟨y₀, ⟨hadj, rfl, rfl⟩, fun y ⟨_, h1, h2⟩ ↦ Prod.ext h1 h2⟩

theorem oddCycleBlowupSchreierFlow_in_unique {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) {x : Fin (2 * L + 1) × Fin d}
    (hx : x = (1, ⟨0, by omega⟩) → c ≠ c₀) :
    ∃! y : Fin (2 * L + 1) × Fin d, (oddCycleBlowup d L hd hL).Adj x y ∧
      oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = -1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩; have : NeZero d := ⟨by omega⟩
  simp_rw [oddCycleBlowup_dir_false_iff hd hL c₀ c]
  let y₀ : Fin (2 * L + 1) × Fin d := (x.1 - 1, Equiv.swap ⟨0, by omega⟩ c₀ c - x.2)
  have hadj : (oddCycleBlowup d L hd hL).Adj x y₀ := by
    rw [oddCycleBlowup_adj_iff]; refine ⟨Or.inr (by dsimp [y₀]; rw [sub_add_cancel]), ?_⟩
    simp only [ne_eq, Sym2.eq_iff, not_or, not_and]
    refine ⟨fun hx0 hy1 ↦ ?_, fun hx1 hy0 ↦ hx hx1 ?_⟩
    · have h3 : (0 : Fin (2 * L + 1)) = 1 + 1 :=
        (congrArg Prod.fst hx0).symm.trans (eq_add_of_sub_eq (congrArg Prod.fst hy1))
      have hv := congrArg Fin.val h3
      rw [Fin.val_zero, Fin.val_add, fin_one_val_eq (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hv : Equiv.swap ⟨0, by omega⟩ c₀ c - x.2 = 0 := congrArg Prod.snd hy0
      rw [show x.2 = 0 from congrArg Prod.snd hx1, sub_zero] at hv
      exact (Equiv.swap ⟨0, by omega⟩ c₀).injective (hv.trans (by simp))
  exact ⟨y₀, ⟨hadj, by dsimp [y₀]; rw [sub_add_cancel], rfl⟩, fun y ⟨_, h1, h2⟩ ↦
    Prod.ext (eq_sub_of_add_eq h1.symm) h2⟩

theorem oddCycleBlowupSchreierFlow_zero_zero_out_ne_one {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ : Fin d) (y : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupSchreierFlow d L hd hL c₀ c₀ (0, ⟨0, by omega⟩) y ≠ 1 := by
  have : NeZero d := ⟨by omega⟩; intro h
  have hadj : (oddCycleBlowup d L hd hL).Adj (0, ⟨0, by omega⟩) y := by_contra fun hn ↦ by
    linarith [oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL c₀ c₀ hn]
  obtain ⟨hadj, h1, h2⟩ :=
    (oddCycleBlowup_dir_iff hd hL c₀ c₀ (0, ⟨0, by omega⟩) y true).mp ⟨hadj, h⟩
  have hy : y = (1, ⟨0, by omega⟩) := Prod.ext (by simpa using h1) (by simpa using h2)
  rw [hy, oddCycleBlowup_adj_iff] at hadj; exact hadj.2 rfl

theorem oddCycleBlowupSchreierFlow_one_zero_in_ne_neg_one {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ : Fin d) (y : Fin (2 * L + 1) × Fin d) :
    oddCycleBlowupSchreierFlow d L hd hL c₀ c₀ (1, ⟨0, by omega⟩) y ≠ -1 := by
  have : NeZero d := ⟨by omega⟩; intro h
  have hadj : (oddCycleBlowup d L hd hL).Adj (1, ⟨0, by omega⟩) y := by_contra fun hn ↦ by
    linarith [oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL c₀ c₀ hn]
  obtain ⟨hadj, h1, h2⟩ :=
    (oddCycleBlowup_dir_iff hd hL c₀ c₀ (1, ⟨0, by omega⟩) y false).mp ⟨hadj, h⟩
  have hy : y = (0, ⟨0, by omega⟩) :=
    Prod.ext (by dsimp at h1; rw [eq_sub_of_add_eq h1.symm, sub_self]) (by simpa using h2)
  rw [hy, oddCycleBlowup_adj_iff] at hadj; exact hadj.2 Sym2.eq_swap

private lemma oddCycleBlowupSchreierFlow_sum_of_ne {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    (c₀ c : Fin d) {x : Fin (2 * L + 1) × Fin d}
    (hx0 : x = (0, ⟨0, by omega⟩) → c ≠ c₀)
    (hx1 : x = (1, ⟨0, by omega⟩) → c ≠ c₀) :
    ∑ y : Fin (2 * L + 1) × Fin d, oddCycleBlowupSchreierFlow d L hd hL c₀ c x y = 0 :=
  flow_sum_zero_of_unique (oddCycleBlowupSchreierFlow d L hd hL c₀ c)
    (oddCycleBlowupSchreierFlow_mem_neg_one_zero_one hd hL c₀ c)
    (oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL c₀ c)
    (oddCycleBlowupSchreierFlow_out_unique hd hL c₀ c hx0)
    (oddCycleBlowupSchreierFlow_in_unique hd hL c₀ c hx1)

theorem oddCycleBlowupBalancedOrient_sum_of_ne {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L)
    {x : Fin (2 * L + 1) × Fin d}
    (hx0 : x ≠ (0, ⟨0, by omega⟩)) (hx1 : x ≠ (1, ⟨0, by omega⟩)) :
    ∑ y : Fin (2 * L + 1) × Fin d, oddCycleBlowupBalancedOrient d L hd hL x y = 0 := by
  let c₀ : Fin d := ⟨0, by omega⟩
  simp_rw [← oddCycleBlowupSchreierFlow_sum_eq_balancedOrient hd hL c₀]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun c _ ↦
    oddCycleBlowupSchreierFlow_sum_of_ne hd hL c₀ c (fun h ↦ absurd h hx0) (fun h ↦ absurd h hx1)

theorem oddCycleBlowupBalancedOrient_sum_zero_zero {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    ∑ y : Fin (2 * L + 1) × Fin d,
      oddCycleBlowupBalancedOrient d L hd hL (0, ⟨0, by omega⟩) y = -1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩; let c₀ : Fin d := ⟨0, by omega⟩
  simp_rw [← oddCycleBlowupSchreierFlow_sum_eq_balancedOrient hd hL c₀]
  rw [Finset.sum_comm, Finset.sum_eq_single c₀]
  · refine flow_sum_val_of_unique (oddCycleBlowupSchreierFlow d L hd hL c₀ c₀)
      (oddCycleBlowupSchreierFlow_mem_neg_one_zero_one hd hL c₀ c₀)
      (oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL c₀ c₀) (by norm_num)
      (oddCycleBlowupSchreierFlow_in_unique hd hL c₀ c₀ (x := (0, ⟨0, by omega⟩)) fun h ↦ by
        have hv := congrArg (fun p : Fin (2 * L + 1) × Fin d ↦ p.1.val) h
        dsimp at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega)
      (by simpa using oddCycleBlowupSchreierFlow_zero_zero_out_ne_one hd hL c₀)
  · intro c _ hc; exact oddCycleBlowupSchreierFlow_sum_of_ne hd hL c₀ c (fun _ ↦ hc) (fun _ ↦ hc)
  · intro h; exact absurd (Finset.mem_univ c₀) h

theorem oddCycleBlowupBalancedOrient_sum_one_zero {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    ∑ y : Fin (2 * L + 1) × Fin d,
      oddCycleBlowupBalancedOrient d L hd hL (1, ⟨0, by omega⟩) y = 1 := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩; let c₀ : Fin d := ⟨0, by omega⟩
  simp_rw [← oddCycleBlowupSchreierFlow_sum_eq_balancedOrient hd hL c₀]
  rw [Finset.sum_comm, Finset.sum_eq_single c₀]
  · refine flow_sum_val_of_unique (oddCycleBlowupSchreierFlow d L hd hL c₀ c₀)
      (oddCycleBlowupSchreierFlow_mem_neg_one_zero_one hd hL c₀ c₀)
      (oddCycleBlowupSchreierFlow_eq_zero_of_not_adj hd hL c₀ c₀) one_ne_zero
      (oddCycleBlowupSchreierFlow_out_unique hd hL c₀ c₀ (x := (1, ⟨0, by omega⟩)) fun h ↦ by
        have hv := congrArg (fun p : Fin (2 * L + 1) × Fin d ↦ p.1.val) h
        dsimp at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega)
      (oddCycleBlowupSchreierFlow_one_zero_in_ne_neg_one hd hL c₀)
  · intro c _ hc; exact oddCycleBlowupSchreierFlow_sum_of_ne hd hL c₀ c (fun _ ↦ hc) (fun _ ↦ hc)
  · intro h; exact absurd (Finset.mem_univ c₀) h

/-- `oddCycleBlowup d L hd hL` is connected for all `2 ≤ d` and `1 ≤ L`. -/
theorem oddCycleBlowup_connected {d L : ℕ} (hd : 2 ≤ d) (hL : 1 ≤ L) :
    (oddCycleBlowup d L hd hL).Connected := by
  have : NeZero (2 * L + 1) := ⟨by omega⟩
  let j1 : Fin d := ⟨1, by omega⟩
  have : Nonempty (Fin (2 * L + 1) × Fin d) := ⟨(0, j1)⟩
  have hj10 : j1 ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hcyc : ∀ k : ℕ, (hk : k ≤ 2 * L) →
      (oddCycleBlowup d L hd hL).Reachable (cycVert L k, j1) (0, j1) :=
    fun k hk ↦ ⟨oddCycleBlowupWalkAux hd hL k hk⟩
  have hfin : ∀ t : Fin (2 * L + 1),
      (oddCycleBlowup d L hd hL).Reachable (t, j1) (0, j1) := fun t ↦ by
    by_cases ht0 : t.1 = 0
    · rw [show t = 0 from Fin.ext ht0]
    · have hk : 2 * L + 1 - t.1 ≤ 2 * L := by omega
      have ht_eq : t = cycVert L (2 * L + 1 - t.1) := by
        obtain ⟨k, hk'⟩ : ∃ k, 2 * L + 1 - t.1 = k + 1 := ⟨2 * L - t.1, by omega⟩
        rw [hk']; exact Fin.ext (by dsimp [cycVert]; omega)
      rw [ht_eq]; exact hcyc _ hk
  have hto : ∀ x : Fin (2 * L + 1) × Fin d,
      (oddCycleBlowup d L hd hL).Reachable x (0, j1) := fun x ↦ by
    have hadj : (oddCycleBlowup d L hd hL).Adj x (x.1 + 1, j1) := by
      rw [oddCycleBlowup_adj_iff]
      refine ⟨Or.inl rfl, ?_⟩
      simp only [ne_eq, Sym2.eq_iff]
      rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact hj10 (congrArg Prod.snd h)
    exact hadj.reachable.trans (hfin (x.1 + 1))
  exact ⟨fun x y ↦ (hto x).trans (hto y).symm⟩

end OddCycleBlowup

end Papers.arxiv_2512_17071
