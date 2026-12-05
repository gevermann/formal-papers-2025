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
# Balanced Orientation Gadgets

Formalizes the balanced orientation `gadBalancedOrient` on `gadGraph (2 * d) m hm` from Kun–Tóth
Section 3.3.2 (`\label{subsec:balanced_orientation}`, `arXiv:2512.17071`), showing antisymmetry,
support on edges, `±1` edge values, and net outflow `+1` at `gadLeft`, `-1` at `gadRight`, and `0`
at all internal layer vertices. Proven under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_17071

private lemma depthLift_antisymm {α : Type*} (dep : α → ℕ) (f : α → α → ℝ) (x y : α) :
    (if dep x = dep y + 1 then f y x else if dep y = dep x + 1 then -f x y else 0) =
    -(if dep y = dep x + 1 then f x y else if dep x = dep y + 1 then -f y x else 0) := by
  split_ifs <;> first | omega | ring

section BalancedOrientation

private lemma sum_gadVert_real {d m : ℕ} (g : GadVert d m → ℝ) :
    ∑ y : GadVert d m, g y = g (gadLeft d m) + g (gadRight d m) +
      ∑ l : Fin (2 * m), ∑ j : Fin (d - 1), g (gadLayer l j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  simp only [gadLeft_def, gadRight_def, gadLayer_def, add_assoc]

private def gadBalancedOrientFwd (d m : ℕ) (x y : GadVert (2 * d) m) : ℝ :=
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inr (l, j)) =>
      if l.1 = 0 then (if j.1 < d then 1 else -1) else 0
  | Sum.inr (Sum.inr (l, j)), Sum.inr (Sum.inl ()) =>
      if l.1 = 2 * m - 1 then (if j.1 < d then 1 else -1) else 0
  | Sum.inr (Sum.inr (l₁, j₁)), Sum.inr (Sum.inr (l₂, j₂)) =>
      if l₂.1 = l₁.1 + 1 then
        if Even l₁.1 then (if (j₁.1 < d ↔ j₂.1 < d) then 1 else -1)
        else if j₁ = j₂ then (if j₁.1 < d then 1 else -1) else 0
      else 0
  | _, _ => 0

/-- Balanced orientation on `gadGraph (2 * d) m hm`: `+1` (left-to-right) on matching edges with
`j < d` and `K_{2d-1, 2d-1}` edges matching `< d` parity, `-1` on remaining edges, and `0` off
edges. -/
def gadBalancedOrient (d m : ℕ) (x y : GadVert (2 * d) m) : ℝ :=
  if gadDepth y = gadDepth x + 1 then gadBalancedOrientFwd d m x y
  else if gadDepth x = gadDepth y + 1 then -gadBalancedOrientFwd d m y x
  else 0

lemma gadBalancedOrient_antisymm (d m : ℕ) (x y : GadVert (2 * d) m) :
    gadBalancedOrient d m y x = -gadBalancedOrient d m x y :=
  depthLift_antisymm gadDepth (gadBalancedOrientFwd d m) x y

lemma gadBalancedOrient_eq_zero_of_not_adj {d m : ℕ} (hm : 1 ≤ m)
    {x y : GadVert (2 * d) m} (hnot : ¬(gadGraph (2 * d) m hm).Adj x y) :
    gadBalancedOrient d m x y = 0 := by
  have hfwd : ∀ a b : GadVert (2 * d) m,
      ¬(gadGraph (2 * d) m hm).Adj a b → gadBalancedOrientFwd d m a b = 0 := by
    intro a b hab
    induction a using gadVert_cases <;> induction b using gadVert_cases <;>
      first
      | (rw [gadLeft_def, gadRight_def]; rfl) | (rw [gadLeft_def]; rfl)
      | (rw [gadRight_def]; rfl) | (rw [gadLayer_def, gadLeft_def]; rfl)
      | (rw [gadRight_def, gadLayer_def]; done)
      | (rename_i l j; rw [gadGraph_adj_left_layer] at hab
         rw [gadLeft_def, gadLayer_def]; exact ite_eq_right hab)
      | (rename_i l j; rw [gadGraph_adj_layer_right] at hab
         rw [gadLayer_def, gadRight_def]; exact ite_eq_right hab)
      | (rename_i l₁ j₁ l₂ j₂; rw [gadGraph_adj_layer_layer] at hab
         rw [gadLayer_def, gadLayer_def]; dsimp only [gadBalancedOrientFwd]
         by_cases hl : l₂.1 = l₁.1 + 1
         · by_cases he : Even l₁.1
           · exact absurd (Or.inl ⟨he, hl⟩) hab
           · by_cases hj : j₁ = j₂
             · exact absurd (Or.inr (Or.inr (Or.inl ⟨Nat.not_even_iff_odd.mp he, hl, hj⟩))) hab
             · rw [ite_eq_left hl, ite_eq_right he, ite_eq_right hj]
         · exact ite_eq_right hl)
  dsimp only [gadBalancedOrient]; split_ifs
  · exact hfwd x y hnot
  · rw [hfwd y x fun h ↦ hnot h.symm, neg_zero]
  · rfl

lemma gadBalancedOrient_mem_pm_one {d m : ℕ} (hm : 1 ≤ m)
    {x y : GadVert (2 * d) m} (hadj : (gadGraph (2 * d) m hm).Adj x y) :
    gadBalancedOrient d m x y ∈ ({1, -1} : Set ℝ) := by
  have hfwd : ∀ a b : GadVert (2 * d) m, (gadGraph (2 * d) m hm).Adj a b →
      gadDepth b = gadDepth a + 1 → gadBalancedOrientFwd d m a b ∈ ({1, -1} : Set ℝ) := by
    intro a b hab hdep
    induction a using gadVert_cases <;> induction b using gadVert_cases <;>
      first
      | (simp only [gadDepth_left, gadDepth_right, gadDepth_layer] at hdep; omega)
      | (rw [gadGraph_adj_left_layer] at hab; rw [gadLeft_def, gadLayer_def]
         dsimp only [gadBalancedOrientFwd]; rw [ite_eq_left hab]; split_ifs <;> simp)
      | (rw [gadGraph_adj_layer_right] at hab; rw [gadLayer_def, gadRight_def]
         dsimp only [gadBalancedOrientFwd]; rw [ite_eq_left hab]; split_ifs <;> simp)
      | (rename_i l₁ j₁ l₂ j₂; simp only [gadDepth_layer] at hdep
         rw [gadGraph_adj_layer_layer] at hab; rw [gadLayer_def, gadLayer_def]
         dsimp only [gadBalancedOrientFwd]; rw [ite_eq_left (by omega : l₂.1 = l₁.1 + 1)]
         by_cases he : Even l₁.1
         · rw [ite_eq_left he]; split_ifs <;> simp
         · rw [ite_eq_right he]
           rcases hab with ⟨he', _⟩ | ⟨_, h⟩ | ⟨_, _, hj⟩ | ⟨_, h, _⟩
           · exact absurd he' he
           · omega
           · rw [ite_eq_left hj]; split_ifs <;> simp
           · omega)
  dsimp only [gadBalancedOrient]
  rcases gadDepth_eq_of_adj hm hadj with h | h
  · rw [ite_eq_left h]; exact hfwd x y hadj h
  · rw [ite_eq_right (by omega), ite_eq_left h]
    have hmem := hfwd y x hadj.symm h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h1 | h1 <;> simp [h1]

@[simp] lemma gadBalancedOrient_left_layer (d m : ℕ) (l : Fin (2 * m))
    (j : Fin (2 * d - 1)) :
    gadBalancedOrient d m (gadLeft (2 * d) m) (gadLayer l j) =
      if l.1 = 0 then (if j.1 < d then 1 else -1) else 0 := by
  dsimp only [gadBalancedOrient]; rw [gadDepth_left, gadDepth_layer, gadLeft_def, gadLayer_def]
  dsimp only [gadBalancedOrientFwd]
  by_cases hl : l.1 = 0
  · simp [hl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hl]

@[simp] lemma gadBalancedOrient_layer_right (d m : ℕ) (l : Fin (2 * m))
    (j : Fin (2 * d - 1)) :
    gadBalancedOrient d m (gadLayer l j) (gadRight (2 * d) m) =
      if l.1 = 2 * m - 1 then (if j.1 < d then 1 else -1) else 0 := by
  have := l.isLt
  dsimp only [gadBalancedOrient]; rw [gadDepth_layer, gadDepth_right, gadLayer_def, gadRight_def]
  dsimp only [gadBalancedOrientFwd]
  by_cases hl : l.1 = 2 * m - 1
  · rw [ite_eq_left (by omega), ite_eq_left hl]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hl]

lemma gadBalancedOrient_layer_layer (d m : ℕ) (l₁ l₂ : Fin (2 * m))
    (j₁ j₂ : Fin (2 * d - 1)) :
    gadBalancedOrient d m (gadLayer l₁ j₁) (gadLayer l₂ j₂) =
      if l₂.1 = l₁.1 + 1 then
        if Even l₁.1 then (if (j₁.1 < d ↔ j₂.1 < d) then 1 else -1)
        else if j₁ = j₂ then (if j₁.1 < d then 1 else -1) else 0
      else if l₁.1 = l₂.1 + 1 then
        if Even l₂.1 then (if (j₂.1 < d ↔ j₁.1 < d) then -1 else 1)
        else if j₂ = j₁ then (if j₂.1 < d then -1 else 1) else 0
      else 0 := by
  dsimp only [gadBalancedOrient]; rw [gadDepth_layer, gadDepth_layer, gadLayer_def, gadLayer_def]
  dsimp only [gadBalancedOrientFwd]
  split_ifs <;> first | omega | rfl | ring

private lemma sum_fin_lt_split {d : ℕ} (hd : 1 ≤ d) (a b : ℝ) :
    ∑ j : Fin (2 * d - 1), (if j.1 < d then a else b) =
      (d : ℝ) * a + ((d - 1 : ℕ) : ℝ) * b := by
  have hlen : d + (d - 1) = 2 * d - 1 := by omega
  rw [← Fin.sum_congr' (fun j : Fin (2 * d - 1) ↦ if j.1 < d then a else b) hlen,
    Fin.sum_univ_add]
  simp

private lemma sum_fin_parity_match {d : ℕ} (hd : 2 ≤ d) (p : Prop) [Decidable p] :
    ∑ j' : Fin (2 * d - 1), (if (p ↔ j'.1 < d) then (1 : ℝ) else -1) =
      if p then 1 else -1 := by
  have hd1 : 1 ≤ d := by omega
  by_cases hp : p
  · rw [ite_eq_left hp]
    have h : ∀ j' : Fin (2 * d - 1),
        (if (p ↔ j'.1 < d) then (1 : ℝ) else -1) = if j'.1 < d then 1 else -1 :=
      fun j' ↦ by simp [hp]
    simp_rw [h]
    rw [sum_fin_lt_split hd1, Nat.cast_sub hd1, Nat.cast_one]
    ring
  · rw [ite_eq_right hp]
    have h : ∀ j' : Fin (2 * d - 1),
        (if (p ↔ j'.1 < d) then (1 : ℝ) else -1) = if j'.1 < d then -1 else 1 :=
      fun j' ↦ by by_cases hj : j'.1 < d <;> simp [hp, hj]
    simp_rw [h]
    rw [sum_fin_lt_split hd1, Nat.cast_sub hd1, Nat.cast_one]
    ring

theorem gadBalancedOrient_left_sum {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∑ y : GadVert (2 * d) m, gadBalancedOrient d m (gadLeft (2 * d) m) y = 1 := by
  rw [sum_gadVert_real]
  have hLL : gadBalancedOrient d m (gadLeft (2 * d) m) (gadLeft (2 * d) m) = 0 := by
    have := gadBalancedOrient_antisymm d m (gadLeft (2 * d) m) (gadLeft (2 * d) m); linarith
  have hLR : gadBalancedOrient d m (gadLeft (2 * d) m) (gadRight (2 * d) m) = 0 :=
    gadBalancedOrient_eq_zero_of_not_adj hm (gadGraph_adj_left_right hm)
  simp_rw [hLL, hLR, gadBalancedOrient_left_layer, zero_add]
  have hinner : ∀ l : Fin (2 * m),
      (∑ j : Fin (2 * d - 1), if l.1 = 0 then (if j.1 < d then (1 : ℝ) else -1) else 0) =
        if l = ⟨0, by omega⟩ then 1 else 0 := fun l ↦ by
    by_cases hl : l.1 = 0
    · rw [ite_eq_left (Fin.ext hl)]; simp_rw [ite_eq_left hl]
      have hd1 : 1 ≤ d := by omega
      rw [sum_fin_lt_split hd1, Nat.cast_sub hd1, Nat.cast_one]; ring
    · rw [ite_eq_right (fun h ↦ hl (congrArg Fin.val h))]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right hl
  simp [hinner]

theorem gadBalancedOrient_right_sum {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ∑ y : GadVert (2 * d) m, gadBalancedOrient d m (gadRight (2 * d) m) y = -1 := by
  rw [sum_gadVert_real]
  have hRL : gadBalancedOrient d m (gadRight (2 * d) m) (gadLeft (2 * d) m) = 0 :=
    gadBalancedOrient_eq_zero_of_not_adj hm (gadGraph_adj_right_left hm)
  have hRR : gadBalancedOrient d m (gadRight (2 * d) m) (gadRight (2 * d) m) = 0 := by
    have := gadBalancedOrient_antisymm d m (gadRight (2 * d) m) (gadRight (2 * d) m); linarith
  simp_rw [hRL, hRR, gadBalancedOrient_antisymm (d := d) (m := m) _ (gadRight (2 * d) m),
    gadBalancedOrient_layer_right, zero_add]
  have hinner : ∀ l : Fin (2 * m),
      (∑ j : Fin (2 * d - 1),
        -(if l.1 = 2 * m - 1 then (if j.1 < d then (1 : ℝ) else -1) else 0)) =
        if l = ⟨2 * m - 1, by omega⟩ then -1 else 0 := fun l ↦ by
    by_cases hl : l.1 = 2 * m - 1
    · rw [ite_eq_left (Fin.ext hl)]; simp_rw [ite_eq_left hl, Finset.sum_neg_distrib]
      have hd1 : 1 ≤ d := by omega
      rw [sum_fin_lt_split hd1, Nat.cast_sub hd1, Nat.cast_one]; ring
    · rw [ite_eq_right (fun h ↦ hl (congrArg Fin.val h))]
      exact Finset.sum_eq_zero fun _ _ ↦ by rw [ite_eq_right hl, neg_zero]
  simp [hinner]

theorem gadBalancedOrient_layer_sum {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (l : Fin (2 * m)) (j : Fin (2 * d - 1)) :
    ∑ y : GadVert (2 * d) m, gadBalancedOrient d m (gadLayer l j) y = 0 := by
  rw [sum_gadVert_real]
  have hL : gadBalancedOrient d m (gadLayer l j) (gadLeft (2 * d) m) =
      if l.1 = 0 then (if j.1 < d then -1 else 1) else 0 := by
    rw [gadBalancedOrient_antisymm, gadBalancedOrient_left_layer]; split_ifs <;> ring
  have hR := gadBalancedOrient_layer_right d m l j
  let sgn : ℝ := if j.1 < d then 1 else -1
  have hfwd_sum : ∀ l' : Fin (2 * m),
      ∑ j' : Fin (2 * d - 1), gadBalancedOrient d m (gadLayer l j) (gadLayer l' j') =
        (if l'.1 = l.1 + 1 then sgn else 0) + (if l.1 = l'.1 + 1 then -sgn else 0) := by
    intro l'; simp_rw [gadBalancedOrient_layer_layer]
    by_cases hn : l'.1 = l.1 + 1
    · rw [ite_eq_left hn, ite_eq_right (by omega : l.1 ≠ l'.1 + 1), add_zero]
      rcases Nat.even_or_odd l.1 with he | ho
      · simp_rw [ite_eq_left hn, ite_eq_left he]; exact sum_fin_parity_match hd (j.1 < d)
      · simp_rw [ite_eq_left hn, ite_eq_right (Nat.not_even_iff_odd.mpr ho),
          Finset.sum_ite_eq Finset.univ j, Finset.mem_univ, ite_true]; rfl
    · by_cases hp : l.1 = l'.1 + 1
      · rw [ite_eq_right hn, ite_eq_left hp, zero_add]
        rcases Nat.even_or_odd l'.1 with he | ho
        · simp_rw [ite_eq_right hn, ite_eq_left hp, ite_eq_left he]
          have heq : ∀ j' : Fin (2 * d - 1),
              (if (j'.1 < d ↔ j.1 < d) then (-1 : ℝ) else 1) =
                -(if (j.1 < d ↔ j'.1 < d) then 1 else -1) := fun j' ↦ by
            by_cases h1 : j.1 < d <;> by_cases h2 : j'.1 < d <;> simp [h1, h2]
          simp_rw [heq, Finset.sum_neg_distrib, sum_fin_parity_match hd (j.1 < d)]
          rfl
        · simp_rw [ite_eq_right hn, ite_eq_left hp, ite_eq_right (Nat.not_even_iff_odd.mpr ho),
            Finset.sum_ite_eq' Finset.univ j, Finset.mem_univ, ite_true]
          dsimp [sgn]; split_ifs <;> ring
      · simp [hn, hp]
  simp_rw [hL, hR, hfwd_sum, Finset.sum_add_distrib]
  have h1 : (∑ l' : Fin (2 * m), if l'.1 = l.1 + 1 then sgn else 0) =
      if l.1 = 2 * m - 1 then 0 else sgn := by
    by_cases htop : l.1 = 2 * m - 1
    · rw [ite_eq_left htop]; exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right (by omega)
    · rw [ite_eq_right htop]
      have heq : ∀ l' : Fin (2 * m), l'.1 = l.1 + 1 ↔ l' = ⟨l.1 + 1, by omega⟩ :=
        fun l' ↦ by rw [Fin.ext_iff]
      simp [heq]
  have h2 : (∑ l' : Fin (2 * m), if l.1 = l'.1 + 1 then -sgn else 0) =
      if l.1 = 0 then 0 else -sgn := by
    by_cases h0 : l.1 = 0
    · rw [ite_eq_left h0]; exact Finset.sum_eq_zero fun l' _ ↦ ite_eq_right (by omega)
    · rw [ite_eq_right h0]
      have heq : ∀ l' : Fin (2 * m), l.1 = l'.1 + 1 ↔ l' = ⟨l.1 - 1, by omega⟩ := fun l' ↦ by
        rw [Fin.ext_iff]; dsimp; omega
      simp [heq]
  rw [h1, h2]; dsimp only [sgn]
  by_cases h0 : l.1 = 0 <;> by_cases htop : l.1 = 2 * m - 1 <;>
    first | omega | (simp [h0, htop]; split_ifs <;> ring) | simp [h0, htop]

end BalancedOrientation

end Papers.arxiv_2512_17071
