module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Čertík, Andreas Emil Feldmann,
   Jaroslav Nešetřil, Paweł Rzążewski, "On Computational Aspects of Ordered Matching Problems",
   arXiv:2511.23093, https://arxiv.org/abs/2511.23093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Papers.arxiv_2511_23093.PermutationPatternDefs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Permutation Pattern Matching: Forward Direction and Counting Bounds

Proves the forward direction (satisfiable 3-SAT formula implies pattern match) and the wall/strip
index and y-value counting bounds for the 2D Grid-Lock reduction.

## Main results

* `GridLock.permContains_of_satisfiable`: forward soundness of `threeSATToPermPattern`.
* `GridLock.card_patternYs_y_le`, `GridLock.card_textYs_y_lt`,
  `GridLock.card_patternYs_y_ge`, `GridLock.card_textYs_y_ge`: wall-counting bounds used by
  the Grid-Lock Lemma.
-/

public section

namespace Papers.arxiv_2511_23093

open Cslib.Complexity Cslib.Logic.PL

namespace GridLock

/-! #### Forward direction: satisfiable `3-SAT` formula implies pattern match -/

/-- Value-level embedding sending each `y ∈ patternYs V C` into `textYs φ vars V C` given a
variable truth assignment `b : ℕ → Bool` and clause literal choices `m : ℕ → ℕ`. -/
@[expose]
def mapVal (V C : ℕ) (b : ℕ → Bool) (m : ℕ → ℕ) (y : ℕ) : ℕ :=
  let s := y / stride V C
  let r := y % stride V C
  if r < wallSize V C then y
  else
    let off := r - wallSize V C
    if s < V + C + 2 then y
    else if s < 2 * V + C + 2 then
      let i := s - (V + C + 2)
      stripBase V C s + (if b i then 2 else 0) + off
    else if s < 2 * V + 2 * C + 2 then
      let j := s - (2 * V + C + 2)
      if off = 0 then stripBase V C s + m j * (2 * V + 2)
      else if off = 2 * V + 1 then stripBase V C s + m j * (2 * V + 2) + 2 * V + 1
      else
        let i := (off - 1) / 2
        stripBase V C s + m j * (2 * V + 2) + 2 * i + (if b i then 2 else 1)
    else y

/-- Helper `mapVal_wall` for the 2D Grid-Lock reduction. -/
theorem mapVal_wall {V C t k : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ} (hk : k < wallSize V C) :
    mapVal V C b m (t * stride V C + k) = t * stride V C + k := by
  have hlt : k < stride V C := lt_trans hk (wallSize_lt_stride V C)
  have hmod : (t * stride V C + k) % stride V C = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  simp [mapVal, hmod, hk]

/-- Helper `mapVal_var` for the 2D Grid-Lock reduction. -/
theorem mapVal_var {V C i r : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ}
    (hi : i < V) (hr : r < 2) :
    mapVal V C b m (stripBase V C (V + C + 2 + i) + r) =
      stripBase V C (V + C + 2 + i) + (if b i then 2 else 0) + r := by
  have hoff : r < stripCap V := by rw [stripCap_eq]; omega
  obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := V + C + 2 + i) hoff
  unfold mapVal
  rw [hd, hmod]
  have h1 : ¬(wallSize V C + r < wallSize V C) := by omega
  have h2 : ¬(V + C + 2 + i < V + C + 2) := by omega
  have h3 : V + C + 2 + i < 2 * V + C + 2 := by omega
  simp only [h1, ↓reduceIte, h2, h3, Nat.add_sub_cancel_left]

/-- Helper `mapVal_inc` for the 2D Grid-Lock reduction. -/
theorem mapVal_inc {V C i j : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ}
    (hi : i < V) (hj : j < C) :
    mapVal V C b m (stripBase V C (2 * V + C + 2 + j) + 2 * i + 1) =
      stripBase V C (2 * V + C + 2 + j) + m j * (2 * V + 2) + 2 * i + (if b i then 2 else 1) := by
  have hoff : 2 * i + 1 < stripCap V := by rw [stripCap_eq]; omega
  have hrew : stripBase V C (2 * V + C + 2 + j) + 2 * i + 1 =
      stripBase V C (2 * V + C + 2 + j) + (2 * i + 1) := by omega
  obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff
  unfold mapVal
  rw [hrew, hd, hmod]
  have h1 : ¬(wallSize V C + (2 * i + 1) < wallSize V C) := by omega
  have h2 : ¬(2 * V + C + 2 + j < V + C + 2) := by omega
  have h3 : ¬(2 * V + C + 2 + j < 2 * V + C + 2) := by omega
  have h4 : 2 * V + C + 2 + j < 2 * V + 2 * C + 2 := by omega
  have h5 : ¬(2 * i + 1 = 0) := by omega
  have h6 : ¬(2 * i + 1 = 2 * V + 1) := by omega
  have h7 : (2 * i + 1 - 1) / 2 = i := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left, h5, h6, h7]

/-- Helper `mapVal_clause_hi` for the 2D Grid-Lock reduction. -/
theorem mapVal_clause_hi {V C j : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ} (hj : j < C) :
    mapVal V C b m (stripBase V C (2 * V + C + 2 + j) + 2 * V + 1) =
      stripBase V C (2 * V + C + 2 + j) + m j * (2 * V + 2) + 2 * V + 1 := by
  have hoff : 2 * V + 1 < stripCap V := by rw [stripCap_eq]; omega
  have hrew : stripBase V C (2 * V + C + 2 + j) + 2 * V + 1 =
      stripBase V C (2 * V + C + 2 + j) + (2 * V + 1) := by omega
  obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (C := C) (s := 2 * V + C + 2 + j) hoff
  unfold mapVal
  rw [hrew, hd, hmod]
  have h1 : ¬(wallSize V C + (2 * V + 1) < wallSize V C) := by omega
  have h2 : ¬(2 * V + C + 2 + j < V + C + 2) := by omega
  have h3 : ¬(2 * V + C + 2 + j < 2 * V + C + 2) := by omega
  have h4 : 2 * V + C + 2 + j < 2 * V + 2 * C + 2 := by omega
  have h5 : ¬(2 * V + 1 = 0) := by omega
  simp only [h1, ↓reduceIte, h2, h3, h4, Nat.add_sub_cancel_left, h5]

/-- Helper `mapVal_clause_lo` for the 2D Grid-Lock reduction. -/
theorem mapVal_clause_lo {V C j : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ} (hj : j < C) :
    mapVal V C b m (stripBase V C (2 * V + C + 2 + j)) =
      stripBase V C (2 * V + C + 2 + j) + m j * (2 * V + 2) := by
  have hoff : 0 < stripCap V := by rw [stripCap_eq]; omega
  obtain ⟨hd, hmod⟩ := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j) hoff
  have hd' : stripBase V C (2 * V + C + 2 + j) / stride V C = 2 * V + C + 2 + j := by
    simpa using hd
  have hmod' : stripBase V C (2 * V + C + 2 + j) % stride V C = wallSize V C := by
    simpa using hmod
  unfold mapVal
  rw [hd', hmod']
  have h2 : ¬(2 * V + C + 2 + j < V + C + 2) := by omega
  have h3 : ¬(2 * V + C + 2 + j < 2 * V + C + 2) := by omega
  have h4 : 2 * V + C + 2 + j < 2 * V + 2 * C + 2 := by omega
  simp [h2, h3, h4]

/-- Helper `mapVal_strictMono` for the 2D Grid-Lock reduction. -/
theorem mapVal_strictMono {V C : ℕ} {b : ℕ → Bool} {m : ℕ → ℕ}
    (hm : ∀ j < C, m j < 3) {y₁ y₂ : ℕ}
    (hy₁ : y₁ ∈ patternYs V C) (hy₂ : y₂ ∈ patternYs V C) (hlt : y₁ < y₂) :
    mapVal V C b m y₁ < mapVal V C b m y₂ := by
  -- Every element of `patternYs V C` satisfies: `mapVal` preserves `(y / stride)` and is
  -- strictly monotone within each `y / stride` bucket!
  have hbucket : ∀ y ∈ patternYs V C,
      mapVal V C b m y / stride V C = y / stride V C ∧
      ((y % stride V C < wallSize V C ∧ mapVal V C b m y = y) ∨
       (wallSize V C ≤ y % stride V C ∧ wallSize V C ≤ mapVal V C b m y % stride V C)) := by
    intro y hy
    simp only [patternYs_eq_append, List.mem_append, List.mem_flatMap, List.mem_range] at hy
    rcases hy with ⟨t, ht, hmem⟩ | hw
    · rcases hmem with hw | hs
      · obtain ⟨k, hk, rfl⟩ := mem_wallYs_iff.mp hw
        rw [mapVal_wall hk]
        exact ⟨rfl, Or.inl ⟨(mem_wallYs_div_mod hw).2, rfl⟩⟩
      · rw [patternStripYs_eq_ite] at hs
        split_ifs at hs with h1 h2
        · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hs
          rcases hs with (rfl | ⟨j, hj, rfl⟩) | rfl
          · rw [mapVal_var h1 (by omega)]
            have ha := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
              (off := 1) (by rw [stripCap_eq]; omega)
            have hb := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
              (off := (if b t then 2 else 0) + 1) (by split_ifs <;> rw [stripCap_eq] <;> omega)
            have hrew : stripBase V C (V + C + 2 + t) + (if b t then 2 else 0) + 1 =
                stripBase V C (V + C + 2 + t) + ((if b t then 2 else 0) + 1) := by omega
            rw [hrew, ha.1, ha.2, hb.1, hb.2]
            exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
          · rw [mapVal_inc h1 hj]
            have hm2 : m j * (2 * V + 2) ≤ 2 * (2 * V + 2) :=
              Nat.mul_le_mul_right _ (by have := hm j hj; omega)
            have ha := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j)
              (off := 2 * t + 1) (by rw [stripCap_eq]; omega)
            have hb := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + j)
              (off := m j * (2 * V + 2) + 2 * t + (if b t then 2 else 1))
              (by split_ifs <;> rw [stripCap_eq] <;> omega)
            have hrew1 : stripBase V C (2 * V + C + 2 + j) + 2 * t + 1 =
                stripBase V C (2 * V + C + 2 + j) + (2 * t + 1) := by omega
            have hrew2 : stripBase V C (2 * V + C + 2 + j) + m j * (2 * V + 2) + 2 * t +
                (if b t then 2 else 1) =
                stripBase V C (2 * V + C + 2 + j) +
                  (m j * (2 * V + 2) + 2 * t + (if b t then 2 else 1)) := by omega
            rw [hrew1, hrew2, ha.1, ha.2, hb.1, hb.2]
            exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
          · have hmv := mapVal_var (V := V) (C := C) (b := b) (m := m) h1 (r := 0) (by omega)
            simp only [Nat.add_zero] at hmv
            rw [hmv]
            have ha := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
              (off := 0) (by rw [stripCap_eq]; omega)
            have hb := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
              (off := if b t then 2 else 0) (by split_ifs <;> rw [stripCap_eq] <;> omega)
            rw [show stripBase V C (V + C + 2 + t) = stripBase V C (V + C + 2 + t) + 0 by omega,
              ha.1, ha.2, show stripBase V C (V + C + 2 + t) + 0 + (if b t then 2 else 0) =
                stripBase V C (V + C + 2 + t) + (if b t then 2 else 0) by omega, hb.1, hb.2]
            exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          have hj : t - V < C := by omega
          have hm2 : m (t - V) * (2 * V + 2) ≤ 2 * (2 * V + 2) :=
            Nat.mul_le_mul_right _ (by have := hm (t - V) hj; omega)
          rcases hs with rfl | rfl
          · rw [mapVal_clause_hi hj]
            have ha := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + (t - V))
              (off := 2 * V + 1) (by rw [stripCap_eq]; omega)
            have hb := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + (t - V))
              (off := m (t - V) * (2 * V + 2) + 2 * V + 1) (by rw [stripCap_eq]; omega)
            have hrew1 : stripBase V C (2 * V + C + 2 + (t - V)) + 2 * V + 1 =
                stripBase V C (2 * V + C + 2 + (t - V)) + (2 * V + 1) := by omega
            have hrew2 : stripBase V C (2 * V + C + 2 + (t - V)) + m (t - V) * (2 * V + 2) +
                2 * V + 1 = stripBase V C (2 * V + C + 2 + (t - V)) +
                  (m (t - V) * (2 * V + 2) + 2 * V + 1) := by omega
            rw [hrew1, hrew2, ha.1, ha.2, hb.1, hb.2]
            exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
          · rw [mapVal_clause_lo hj]
            have ha := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + (t - V))
              (off := 0) (by rw [stripCap_eq]; omega)
            have hb := stripBase_add_div_mod (V := V) (C := C) (s := 2 * V + C + 2 + (t - V))
              (off := m (t - V) * (2 * V + 2)) (by rw [stripCap_eq]; omega)
            have hrew1 : stripBase V C (2 * V + C + 2 + (t - V)) =
                stripBase V C (2 * V + C + 2 + (t - V)) + 0 := by omega
            rw [hrew1, ha.1, ha.2, show stripBase V C (2 * V + C + 2 + (t - V)) + 0 +
                m (t - V) * (2 * V + 2) = stripBase V C (2 * V + C + 2 + (t - V)) +
                m (t - V) * (2 * V + 2) by omega, hb.1, hb.2]
            exact ⟨rfl, Or.inr ⟨by omega, by omega⟩⟩
        · simp at hs
    · obtain ⟨k, hk, rfl⟩ := mem_wallYs_iff.mp hw
      rw [mapVal_wall hk]
      exact ⟨rfl, Or.inl ⟨(mem_wallYs_div_mod hw).2, rfl⟩⟩
  have hb₁ := hbucket y₁ hy₁
  have hb₂ := hbucket y₂ hy₂
  have hdiv_le : y₁ / stride V C ≤ y₂ / stride V C := Nat.div_le_div_right (le_of_lt hlt)
  rcases lt_or_eq_of_le hdiv_le with hdlt | hdeq
  · have hpos := stride_pos V C
    have h1 := Nat.div_add_mod (mapVal V C b m y₁) (stride V C)
    have h2 := Nat.div_add_mod (mapVal V C b m y₂) (stride V C)
    have hm1 := Nat.mod_lt (mapVal V C b m y₁) hpos
    rw [hb₁.1] at h1; rw [hb₂.1] at h2
    have hmul : stride V C * (y₁ / stride V C + 1) ≤ stride V C * (y₂ / stride V C) :=
      Nat.mul_le_mul_left _ hdlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  · -- Same `y / stride` bucket! Compare `y % stride`.
    have hmod_lt : y₁ % stride V C < y₂ % stride V C := by
      have h1 := Nat.div_add_mod y₁ (stride V C)
      have h2 := Nat.div_add_mod y₂ (stride V C)
      rw [hdeq] at h1; omega
    rcases hb₁.2 with ⟨hw1, heq1⟩ | ⟨hnw1, _⟩
    · rcases hb₂.2 with ⟨hw2, heq2⟩ | ⟨hnw2, hnw2'⟩
      · rw [heq1, heq2]; exact hlt
      · rw [heq1]
        have h1 := Nat.div_add_mod y₁ (stride V C)
        have h2 := Nat.div_add_mod (mapVal V C b m y₂) (stride V C)
        rw [hb₂.1, ← hdeq] at h2; omega
    · rcases hb₂.2 with ⟨hw2, _⟩ | ⟨hnw2, _⟩
      · omega
      · -- Both are non-wall points in the SAME `y`-strip `s = y₁ / stride = y₂ / stride`!
        have hmod_le_val : ∀ y ∈ patternYs V C, wallSize V C ≤ y % stride V C →
            (V + C + 2 ≤ y / stride V C ∧ y / stride V C < 2 * V + C + 2 ∧
              y % stride V C - wallSize V C < 2) ∨
            (2 * V + C + 2 ≤ y / stride V C ∧ y / stride V C < 2 * V + 2 * C + 2 ∧
              (y % stride V C - wallSize V C = 0 ∨
               y % stride V C - wallSize V C = 2 * V + 1 ∨
               ∃ i < V, y % stride V C - wallSize V C = 2 * i + 1)) := by
          intro y hy hnw
          simp only [patternYs_eq_append, List.mem_append, List.mem_flatMap, List.mem_range] at hy
          rcases hy with ⟨t, ht, hw | hs⟩ | hw
          · have := (mem_wallYs_div_mod hw).2; omega
          · rw [patternStripYs_eq_ite] at hs
            split_ifs at hs with h1 h2
            · simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at hs
              rcases hs with (rfl | ⟨j, hj, rfl⟩) | rfl
              · obtain ⟨hd, hmo⟩ := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
                  (off := 1) (by rw [stripCap_eq]; omega)
                rw [hd, hmo]; left; exact ⟨by omega, by omega, by omega⟩
              · have hoff : 2 * t + 1 < stripCap V := by rw [stripCap_eq]; omega
                have hrew : stripBase V C (2 * V + C + 2 + j) + 2 * t + 1 =
                    stripBase V C (2 * V + C + 2 + j) + (2 * t + 1) := by omega
                obtain ⟨hd, hmo⟩ := stripBase_add_div_mod (V := V) (C := C)
                  (s := 2 * V + C + 2 + j) hoff
                rw [hrew, hd, hmo]; right
                exact ⟨by omega, by omega, Or.inr (Or.inr ⟨t, h1, by omega⟩)⟩
              · obtain ⟨hd, hmo⟩ := stripBase_add_div_mod (V := V) (C := C) (s := V + C + 2 + t)
                  (off := 0) (by rw [stripCap_eq]; omega)
                rw [show stripBase V C (V + C + 2 + t) = stripBase V C (V + C + 2 + t) + 0 by omega,
                  hd, hmo]; left; exact ⟨by omega, by omega, by omega⟩
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              · obtain ⟨hd, hmo⟩ := stripBase_add_div_mod (V := V) (C := C)
                  (s := 2 * V + C + 2 + (t - V)) (off := 2 * V + 1) (by rw [stripCap_eq]; omega)
                have hrew : stripBase V C (2 * V + C + 2 + (t - V)) + 2 * V + 1 =
                    stripBase V C (2 * V + C + 2 + (t - V)) + (2 * V + 1) := by omega
                rw [hrew, hd, hmo]; right; exact ⟨by omega, by omega, Or.inr (Or.inl (by omega))⟩
              · obtain ⟨hd, hmo⟩ := stripBase_add_div_mod (V := V) (C := C)
                  (s := 2 * V + C + 2 + (t - V)) (off := 0) (by rw [stripCap_eq]; omega)
                rw [show stripBase V C (2 * V + C + 2 + (t - V)) =
                    stripBase V C (2 * V + C + 2 + (t - V)) + 0 by omega, hd, hmo]
                right; exact ⟨by omega, by omega, Or.inl (by omega)⟩
            · simp at hs
          · have := (mem_wallYs_div_mod hw).2; omega
        rcases hmod_le_val y₁ hy₁ hnw1 with ⟨hs1, hs2, ho1⟩ | ⟨hs1, hs2, ho1⟩ <;>
          rcases hmod_le_val y₂ hy₂ hnw2 with ⟨hs1', hs2', ho2⟩ | ⟨hs1', hs2', ho2⟩
        · have hnot1 : ¬(y₁ % stride V C < wallSize V C) := by omega
          have hnot2 : ¬(y₂ % stride V C < wallSize V C) := by omega
          have hnot3 : ¬(y₁ / stride V C < V + C + 2) := by omega
          unfold mapVal
          simp only [hnot1, hnot2, ↓reduceIte, ← hdeq, hnot3, hs2]
          omega
        · omega
        · omega
        · have hnot1 : ¬(y₁ % stride V C < wallSize V C) := by omega
          have hnot2 : ¬(y₂ % stride V C < wallSize V C) := by omega
          have hnot3 : ¬(y₁ / stride V C < V + C + 2) := by omega
          have hnot4 : ¬(y₁ / stride V C < 2 * V + C + 2) := by omega
          unfold mapVal
          simp only [hnot1, hnot2, ↓reduceIte, ← hdeq, hnot3, hnot4, hs2]
          -- Compare the offsets inside clause strip `j = s - (2*V + C + 2)`.
          rcases ho1 with h1 | h1 | ⟨i₁, hi₁, h1⟩ <;>
            rcases ho2 with h2 | h2 | ⟨i₂, hi₂, h2⟩
          · omega
          · simp only [h1, h2, ↓reduceIte, show ¬(2 * V + 1 = 0) by omega]
            omega
          · have hne1 : ¬(2 * i₂ + 1 = 0) := by omega
            have hne2 : ¬(2 * i₂ + 1 = 2 * V + 1) := by omega
            simp only [h1, h2, ↓reduceIte, hne1, hne2]
            split_ifs <;> omega
          · omega
          · omega
          · omega
          · omega
          · have hne1 : ¬(2 * i₁ + 1 = 0) := by omega
            have hne2 : ¬(2 * i₁ + 1 = 2 * V + 1) := by omega
            simp only [h1, h2, ↓reduceIte, hne1, hne2, show ¬(2 * V + 1 = 0) by omega]
            have hdiv1 : (2 * i₁ + 1 - 1) / 2 = i₁ := by omega
            rw [hdiv1]
            split_ifs <;> omega
          · have hne1 : ¬(2 * i₁ + 1 = 0) := by omega
            have hne2 : ¬(2 * i₁ + 1 = 2 * V + 1) := by omega
            have hne3 : ¬(2 * i₂ + 1 = 0) := by omega
            have hne4 : ¬(2 * i₂ + 1 = 2 * V + 1) := by omega
            simp only [h1, h2, ↓reduceIte, hne1, hne2, hne3, hne4]
            have hdiv1 : (2 * i₁ + 1 - 1) / 2 = i₁ := by omega
            have hdiv2 : (2 * i₂ + 1 - 1) / 2 = i₂ := by omega
            rw [hdiv1, hdiv2]
            have hi_lt : i₁ < i₂ := by omega
            split_ifs <;> omega

/-- Helper `sublist_map_patternStripYs` for the 2D Grid-Lock reduction. -/
theorem sublist_map_patternStripYs {φ : CNF ℕ} {vars : List ℕ} {V C t : ℕ}
    {b : ℕ → Bool} {m : ℕ → ℕ} (hm : ∀ j < C, m j < 3)
    (hallow : ∀ i < V, ∀ j < C, clauseAllowed φ vars i j (m j) (b i) = true) :
    List.Sublist ((patternStripYs V C t).map (mapVal V C b m)) (textStripYs φ vars V C t) := by
  rw [patternStripYs_eq_ite, textStripYs_eq_ite]
  split_ifs with h1 h2
  · have hmid : ∀ (bb : Bool), b t = bb →
        List.Sublist (((List.range C).map fun j =>
            stripBase V C (2 * V + C + 2 + j) + 2 * t + 1).map (mapVal V C b m))
        ((List.range C).flatMap fun j =>
          [0, 1, 2].flatMap fun mv =>
            if clauseAllowed φ vars t j mv bb then
              [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t +
                (if bb then 2 else 1)]
            else []) := by
      intro bb hbb
      subst hbb
      rw [List.map_map]
      have hsub : ∀ l : List ℕ, (∀ j ∈ l, j < C) →
          List.Sublist (l.map ((mapVal V C b m) ∘ fun j =>
            stripBase V C (2 * V + C + 2 + j) + 2 * t + 1))
          (l.flatMap fun j =>
            [0, 1, 2].flatMap fun mv =>
              if clauseAllowed φ vars t j mv (b t) then
                [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t +
                  (if b t then 2 else 1)]
              else []) := by
        intro l hl
        induction l with
        | nil => simp
        | cons j l ih =>
          have hj : j < C := hl j (List.mem_cons_self ..)
          have htail := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.flatMap_cons, Function.comp_def, mapVal_inc h1 hj]
          have hmj := hm j hj
          have hal := hallow t h1 j hj
          have hone : List.Sublist [stripBase V C (2 * V + C + 2 + j) + m j * (2 * V + 2) +
              2 * t + (if b t then 2 else 1)]
              ([0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars t j mv (b t) then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t +
                    (if b t then 2 else 1)]
                else []) := by
            have hcases : m j = 0 ∨ m j = 1 ∨ m j = 2 := by omega
            rcases hcases with h0 | h0 | h0 <;> rw [h0] at hal ⊢ <;>
              simp [List.flatMap_cons, List.flatMap_nil, hal]
          exact hone.append htail
      exact hsub (List.range C) (fun j hj => List.mem_range.mp hj)
    have hmv0 : mapVal V C b m (stripBase V C (V + C + 2 + t)) =
        stripBase V C (V + C + 2 + t) + (if b t then 2 else 0) := by
      simpa using mapVal_var (V := V) (C := C) (b := b) (m := m) h1 (r := 0) (by omega)
    simp only [List.map_append, List.map_cons, List.map_nil, mapVal_var h1 (r := 1) (by omega),
      hmv0]
    cases hbt : b t
    · -- `b t = false`
      have hmF := hmid false hbt
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hmF ⊢
      have h1' : List.Sublist ([stripBase V C (V + C + 2 + t) + 1] ++
          (((List.range C).map fun j =>
            stripBase V C (2 * V + C + 2 + j) + 2 * t + 1).map (mapVal V C b m)) ++
          [stripBase V C (V + C + 2 + t)])
          ([stripBase V C (V + C + 2 + t) + 1] ++
            ((List.range C).flatMap fun j =>
              [0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars t j mv false then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t + 1]
                else []) ++
            [stripBase V C (V + C + 2 + t)]) :=
        ((List.Sublist.refl _).append hmF).append (List.Sublist.refl _)
      exact h1'.trans ((List.sublist_append_left _ _).trans
        ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))
    · -- `b t = true`
      have hmT := hmid true hbt
      simp only [↓reduceIte] at hmT ⊢
      have hadd3 : stripBase V C (V + C + 2 + t) + 2 + 1 = stripBase V C (V + C + 2 + t) + 3 := by
        omega
      rw [hadd3]
      have h1' : List.Sublist ([stripBase V C (V + C + 2 + t) + 3] ++
          (((List.range C).map fun j =>
            stripBase V C (2 * V + C + 2 + j) + 2 * t + 1).map (mapVal V C b m)) ++
          [stripBase V C (V + C + 2 + t) + 2])
          ([stripBase V C (V + C + 2 + t) + 3] ++
            ((List.range C).flatMap fun j =>
              [0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars t j mv true then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t + 2]
                else []) ++
            [stripBase V C (V + C + 2 + t) + 2]) :=
        ((List.Sublist.refl _).append hmT).append (List.Sublist.refl _)
      have h2' : List.Sublist ([stripBase V C (V + C + 2 + t) + 3] ++
          ((List.range C).flatMap fun j =>
            [0, 1, 2].flatMap fun mv =>
              if clauseAllowed φ vars t j mv true then
                [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t + 2]
              else []) ++
          [stripBase V C (V + C + 2 + t) + 2])
          (([stripBase V C (V + C + 2 + t) + 1] ++
            ((List.range C).flatMap fun j =>
              [0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars t j mv false then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t + 1]
                else []) ++
            [stripBase V C (V + C + 2 + t)]) ++
           ([stripBase V C (V + C + 2 + t) + 3] ++
            ((List.range C).flatMap fun j =>
              [0, 1, 2].flatMap fun mv =>
                if clauseAllowed φ vars t j mv true then
                  [stripBase V C (2 * V + C + 2 + j) + mv * (2 * V + 2) + 2 * t + 2]
                else []) ++
            [stripBase V C (V + C + 2 + t) + 2])) :=
        List.sublist_append_right _ _
      simpa only [List.append_assoc] using h1'.trans h2'
  · have hj : t - V < C := by omega
    have hmj := hm (t - V) hj
    simp only [List.map_cons, List.map_nil, mapVal_clause_hi hj, mapVal_clause_lo hj]
    have hcases : m (t - V) = 0 ∨ m (t - V) = 1 ∨ m (t - V) = 2 := by omega
    rcases hcases with h0 | h0 | h0 <;> rw [h0]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_mul]
      exact List.sublist_append_left _ _
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.one_mul]
      exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  · simp

/-- Helper `sublist_map_patternYs` for the 2D Grid-Lock reduction. -/
theorem sublist_map_patternYs {φ : CNF ℕ} {vars : List ℕ} {V C : ℕ}
    {b : ℕ → Bool} {m : ℕ → ℕ} (hm : ∀ j < C, m j < 3)
    (hallow : ∀ i < V, ∀ j < C, clauseAllowed φ vars i j (m j) (b i) = true) :
    List.Sublist ((patternYs V C).map (mapVal V C b m)) (textYs φ vars V C) := by
  have hwall : ∀ t, (wallYs V C t).map (mapVal V C b m) = wallYs V C t := by
    intro t
    rw [wallYs_eq_map]
    rw [List.map_map]
    apply List.map_congr_left
    intro k hk
    exact mapVal_wall (List.mem_range.mp hk)
  rw [patternYs_eq_append, textYs_eq_append]
  rw [List.map_append, hwall]
  refine List.Sublist.append ?_ (List.Sublist.refl _)
  rw [List.map_flatMap]
  have hrew : (fun t => (wallYs V C t ++ patternStripYs V C t).map (mapVal V C b m)) =
      (fun t => wallYs V C t ++ (patternStripYs V C t).map (mapVal V C b m)) := by
    funext t; rw [List.map_append, hwall]
  rw [hrew]
  -- Prove sublist of `flatMap` over `List.range K` by induction on any list!
  have hfm : ∀ l : List ℕ,
      List.Sublist (l.flatMap fun t => wallYs V C t ++ (patternStripYs V C t).map (mapVal V C b m))
        (l.flatMap fun t => wallYs V C t ++ textStripYs φ vars V C t) := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      simp only [List.flatMap_cons]
      exact ((List.Sublist.refl _).append (sublist_map_patternStripYs hm hallow)).append ih
  exact hfm _

/-- Convert a `List.Sublist` witness into a `StrictMono` index embedding
`Fin l₁.length → Fin l₂.length`. -/
theorem exists_strictMono_of_sublist {α : Type*} {l₁ l₂ : List α} (h : List.Sublist l₁ l₂) :
    ∃ f : Fin l₁.length → Fin l₂.length, StrictMono f ∧ ∀ i : Fin l₁.length, l₂[f i] = l₁[i] := by
  induction h with
  | slnil =>
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | @cons l₁ l₂ a _ ih =>
    obtain ⟨f, hf, hval⟩ := ih
    refine ⟨fun i => (f i).succ, fun i j hij => Fin.succ_lt_succ_iff.mpr (hf hij), fun i => ?_⟩
    simpa using hval i
  | @cons_cons l₁ l₂ a _ ih =>
    obtain ⟨f, hf, hval⟩ := ih
    refine ⟨fun i => Fin.cases ⟨0, Nat.succ_pos _⟩ (fun j => (f j).succ) i, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd hij (lt_irrefl _)
        · intro k _; exact Fin.succ_pos _
      · intro k₁
        refine Fin.cases ?_ ?_ j
        · intro hij; exact absurd hij (not_lt_of_ge (Fin.zero_le _))
        · intro k₂ hij; exact Fin.succ_lt_succ_iff.mpr (hf (Fin.succ_lt_succ_iff.mp hij))
    · intro i
      refine Fin.cases rfl (fun j => ?_) i
      simpa using hval j

/-- Helper `permContains_of_satisfiable` for the 2D Grid-Lock reduction. -/
theorem permContains_of_satisfiable {φ : CNF ℕ}
    (h3 : ∀ c ∈ φ, c.length ≤ 3) (hne : ∀ c ∈ φ, c ≠ [])
    (hsat : φ.Satisfiable) :
    PermContains (rankList (patternYs (distinctVars φ).length φ.length))
      (rankList (textYs φ (distinctVars φ) (distinctVars φ).length φ.length)) := by
  obtain ⟨σ, hσ⟩ := hsat
  set vars := distinctVars φ
  set V := vars.length
  set C := φ.length
  let b : ℕ → Bool := fun i => σ (vars.getD i 0)
  have hclause : ∀ j < C, ∃ m < 3, (litAt (φ.getD j []) m).eval σ = true := by
    intro j hj
    have hc_mem : φ[j] ∈ φ := List.getElem_mem hj
    have hceval : φ[j].eval σ = true := by
      simp only [CNF.eval, List.all_eq_true] at hσ
      exact hσ φ[j] hc_mem
    obtain ⟨l, hl_mem, hl_eval⟩ := by
      simpa only [Clause.eval, List.any_eq_true] using hceval
    obtain ⟨m, hm, rfl⟩ :=
      (mem_clause_iff_exists_litAt (hne φ[j] hc_mem) (h3 φ[j] hc_mem) l).mp hl_mem
    refine ⟨m, hm, ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    exact hl_eval
  classical
  let m : ℕ → ℕ := fun j => if h : j < C then (hclause j h).choose else 0
  have hm : ∀ j < C, m j < 3 := fun j hj => by
    simp only [m, hj, ↓reduceDIte]; exact (hclause j hj).choose_spec.1
  have hallow : ∀ i < V, ∀ j < C, clauseAllowed φ vars i j (m j) (b i) = true := by
    intro i hi j hj
    have hmeval : (litAt (φ.getD j []) (m j)).eval σ = true := by
      simp only [m, hj, ↓reduceDIte]; exact (hclause j hj).choose_spec.2
    rw [clauseAllowed_eq_not]
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases hidx : vars.idxOf (litAt (φ.getD j []) (m j)).1 = i
    · right
      have hvar_eq : vars.getD i 0 = (litAt (φ.getD j []) (m j)).1 := by
        rw [← hidx, List.getD_eq_getElem _ _ (by omega : vars.idxOf _ < vars.length),
          List.getElem_idxOf]
      intro hcontra
      change (litAt (φ.getD j []) (m j)).2 = !(σ (vars.getD i 0)) at hcontra
      rw [hvar_eq] at hcontra
      simp only [Literal.eval, beq_iff_eq] at hmeval
      rw [hmeval] at hcontra
      cases (litAt (φ.getD j []) (m j)).2 <;> simp at hcontra
    · exact Or.inl hidx
  have hsub := sublist_map_patternYs hm hallow
  obtain ⟨f, hf_mono, hf_val⟩ := exists_strictMono_of_sublist hsub
  have hP_len : (rankList (patternYs V C)).length = (patternYs V C).length := length_rankList _
  have hP_len' : (rankList (patternYs V C)).length =
      ((patternYs V C).map (mapVal V C b m)).length := by
    rw [hP_len, List.length_map]
  have hT_len : (rankList (textYs φ vars V C)).length = (textYs φ vars V C).length :=
    length_rankList _
  refine ⟨fun i => (f (i.cast hP_len')).cast hT_len.symm, fun i j hij => hf_mono hij, fun i j => ?_⟩
  have h1 := rankList_lt_iff (ys := patternYs V C) (i := i.cast hP_len) (j := j.cast hP_len)
  have h2 := rankList_lt_iff (ys := textYs φ vars V C) (i := f (i.cast hP_len'))
    (j := f (j.cast hP_len'))
  change (rankList (patternYs V C))[(i.cast hP_len).val] <
      (rankList (patternYs V C))[(j.cast hP_len).val] ↔
    (rankList (textYs φ vars V C))[(f (i.cast hP_len')).val] <
      (rankList (textYs φ vars V C))[(f (j.cast hP_len')).val]
  simp only [Fin.getElem_fin] at hf_val
  rw [h1, h2, hf_val (i.cast hP_len'), hf_val (j.cast hP_len')]
  simp only [Fin.val_cast, List.getElem_map]
  have hi_lt : i.val < (patternYs V C).length := by omega
  have hj_lt : j.val < (patternYs V C).length := by omega
  constructor
  · exact mapVal_strictMono hm (List.getElem_mem _) (List.getElem_mem _)
  · intro hlt
    rcases lt_trichotomy (patternYs V C)[i.val] (patternYs V C)[j.val] with h | heq | h
    · exact h
    · rw [heq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (mapVal_strictMono hm (List.getElem_mem _) (List.getElem_mem _) h)
        (not_lt_of_gt hlt)

/-! #### Reverse direction: pattern match implies satisfiable `3-SAT` formula -/

/-- Index where `wallYs V C t` begins in `patternYs V C`. -/
@[expose]
def wStartP (V C t : ℕ) : ℕ :=
  ((List.range t).map fun r => (wallYs V C r ++ patternStripYs V C r).length).sum

/-- Index where `wallYs V C t` begins in `textYs φ vars V C`. -/
@[expose]
def wStartT (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) : ℕ :=
  ((List.range t).map fun r => (wallYs V C r ++ textStripYs φ vars V C r).length).sum

/-- Explicit sum formula for `wStartT`. -/
theorem wStartT_eq_sum (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    wStartT φ vars V C t =
      ((List.range t).map fun r => (wallYs V C r ++ textStripYs φ vars V C r).length).sum := rfl

/-- Helper `wStartP_succ` for the 2D Grid-Lock reduction. -/
theorem wStartP_succ (V C t : ℕ) :
    wStartP V C (t + 1) = wStartP V C t + wallSize V C + (patternStripYs V C t).length := by
  simp [wStartP, List.range_succ, List.length_append, length_wallYs, Nat.add_assoc]

/-- Helper `wStartT_succ` for the 2D Grid-Lock reduction. -/
theorem wStartT_succ (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    wStartT φ vars V C (t + 1) =
      wStartT φ vars V C t + wallSize V C + (textStripYs φ vars V C t).length := by
  simp [wStartT, List.range_succ, List.length_append, length_wallYs, Nat.add_assoc]

/-- Helper `length_patternYs` for the 2D Grid-Lock reduction. -/
theorem length_patternYs (V C : ℕ) :
    (patternYs V C).length = wStartP V C (2 * V + 2 * C + 2) + wallSize V C := by
  simp [patternYs_eq_append, wStartP, List.length_flatMap, length_wallYs]

/-- Helper `length_textYs` for the 2D Grid-Lock reduction. -/
theorem length_textYs (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ) :
    (textYs φ vars V C).length = wStartT φ vars V C (2 * V + 2 * C + 2) + wallSize V C := by
  simp [textYs_eq_append, wStartT, List.length_flatMap, length_wallYs]

/-- Helper `wStartP_ge` for the 2D Grid-Lock reduction. -/
theorem wStartP_ge (V C t : ℕ) : t * wallSize V C ≤ wStartP V C t := by
  induction t with
  | zero => simp [wStartP]
  | succ t ih => rw [wStartP_succ, Nat.succ_mul]; omega

/-- Helper `wStartT_ge` for the 2D Grid-Lock reduction. -/
theorem wStartT_ge (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    t * wallSize V C ≤ wStartT φ vars V C t := by
  induction t with
  | zero => simp [wStartT]
  | succ t ih => rw [wStartT_succ, Nat.succ_mul]; omega

/-- Helper `wStartP_mono` for the 2D Grid-Lock reduction. -/
theorem wStartP_mono {V C a b : ℕ} (hab : a ≤ b) : wStartP V C a ≤ wStartP V C b := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartP_succ]; omega)

private theorem getElem_of_list_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i] = l₂[i]'(h ▸ hi) := by
  subst h; rfl

/-- Helper `wStartT_le` for the 2D Grid-Lock reduction. -/
theorem wStartT_le (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) (ht : t ≤ 2 * V + 2 * C + 2) :
    wStartT φ vars V C t < (t + 1) * wallSize V C := by
  have hsum := sum_length_textStripYs_lt φ vars V C
  have hsplit : wStartT φ vars V C t = t * wallSize V C +
      ((List.range t).map fun r => (textStripYs φ vars V C r).length).sum := by
    clear ht
    induction t with
    | zero => simp [wStartT]
    | succ t ih =>
      rw [wStartT_succ, ih, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Nat.succ_mul]
      omega
  have hle : ((List.range t).map fun r => (textStripYs φ vars V C r).length).sum ≤
      ((List.range (2 * V + 2 * C + 2)).map fun r => (textStripYs φ vars V C r).length).sum := by
    have hdecomp : 2 * V + 2 * C + 2 = t + (2 * V + 2 * C + 2 - t) := by omega
    rw [hdecomp, List.range_add, List.map_append, List.sum_append]
    omega
  rw [hsplit, Nat.succ_mul]
  omega

/-- Helper `length_patternYs_sub_wStartP_ge` for the 2D Grid-Lock reduction. -/
theorem length_patternYs_sub_wStartP_ge (V C t : ℕ) (ht : t ≤ 2 * V + 2 * C + 2) :
    (2 * V + 2 * C + 2 + 1 - t) * wallSize V C ≤ (patternYs V C).length - wStartP V C t := by
  have hdiff : ∀ a b : ℕ, a ≤ b →
      (b - a) * wallSize V C ≤ wStartP V C b - wStartP V C a := by
    intro a b hab
    induction b with
    | zero => simp [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have ih' := ih (Nat.le_of_lt_succ hlt)
        have hle_ab : wStartP V C a ≤ wStartP V C b := wStartP_mono (Nat.le_of_lt_succ hlt)
        have hstep := wStartP_succ V C b
        have hsub : b + 1 - a = (b - a) + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.one_mul]
        omega
  have hK := hdiff t (2 * V + 2 * C + 2) ht
  have hle_tK : wStartP V C t ≤ wStartP V C (2 * V + 2 * C + 2) := wStartP_mono ht
  have hlen := length_patternYs V C
  have hmul : (2 * V + 2 * C + 2 + 1 - t) * wallSize V C =
      (2 * V + 2 * C + 2 - t) * wallSize V C + wallSize V C := by
    have : 2 * V + 2 * C + 2 + 1 - t = (2 * V + 2 * C + 2 - t) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  omega

/-- Helper `length_textYs_sub_wEndT_lt` for the 2D Grid-Lock reduction. -/
theorem length_textYs_sub_wEndT_lt (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ)
    (ht : t ≤ 2 * V + 2 * C + 2) :
    (textYs φ vars V C).length - (wStartT φ vars V C t + wallSize V C) <
      (2 * V + 2 * C + 2 + 1 - t) * wallSize V C := by
  have hsum := sum_length_textStripYs_lt φ vars V C
  have hsplit : ∀ k, wStartT φ vars V C k = k * wallSize V C +
      ((List.range k).map fun r => (textStripYs φ vars V C r).length).sum := by
    intro k
    induction k with
    | zero => simp [wStartT]
    | succ k ih =>
      rw [wStartT_succ, ih, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, Nat.succ_mul]
      omega
  have hlen := length_textYs φ vars V C
  rw [hsplit (2 * V + 2 * C + 2)] at hlen
  have hgt := wStartT_ge φ vars V C t
  have hsub : (2 * V + 2 * C + 2 + 1 - t) * wallSize V C =
      (2 * V + 2 * C + 2 - t) * wallSize V C + wallSize V C := by
    have : 2 * V + 2 * C + 2 + 1 - t = (2 * V + 2 * C + 2 - t) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have hmul : (2 * V + 2 * C + 2 - t) * wallSize V C + t * wallSize V C =
      (2 * V + 2 * C + 2) * wallSize V C := by
    rw [← Nat.add_mul, Nat.sub_add_cancel ht]
  omega

/-- Exact element lookup in `patternYs V C` for wall `t` (`t ≤ K`). -/
theorem getElem_patternYs_wall {V C t k : ℕ} (ht : t ≤ 2 * V + 2 * C + 2)
    (hk : k < wallSize V C) :
    (patternYs V C)[wStartP V C t + k]'(by
      have hlen := length_patternYs V C
      have hmono : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := by
        intro a b hab
        induction b with
        | zero => simp [Nat.le_zero.mp hab]
        | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartP_succ]; omega)
      have := hmono t (2 * V + 2 * C + 2) ht
      omega) = t * stride V C + k := by
  -- Decompose `List.range K` at `t`!
  let K := 2 * V + 2 * C + 2
  rcases eq_or_lt_of_le ht with rfl | hlt
  · have hpref : (((List.range K).flatMap fun r => wallYs V C r ++ patternStripYs V C r)).length =
        wStartP V C K := by simp [wStartP, List.length_flatMap]
    have hlist : patternYs V C =
        ((List.range K).flatMap fun r => wallYs V C r ++ patternStripYs V C r) ++ wallYs V C K :=
      rfl
    dsimp only [K] at hpref hlist ⊢
    rw [getElem_of_list_eq hlist, List.getElem_append_right (by rw [hpref]; omega)]
    have hsub : wStartP V C (2 * V + 2 * C + 2) + k -
        ((List.range (2 * V + 2 * C + 2)).flatMap fun r =>
          wallYs V C r ++ patternStripYs V C r).length = k := by
      rw [hpref]; omega
    simp only [hsub]
    simp only [wallYs_eq_map, List.getElem_map, List.getElem_range]
  · have hsplit : List.range K =
        List.range t ++ [t] ++ (List.range (K - t - 1)).map (t + 1 + ·) := by
      have h1 : K = t + 1 + (K - t - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ]
    have hpref : (((List.range t).flatMap fun r => wallYs V C r ++ patternStripYs V C r)).length =
        wStartP V C t := by simp [wStartP, List.length_flatMap]
    have hlist : patternYs V C =
        ((List.range t).flatMap fun r => wallYs V C r ++ patternStripYs V C r) ++
          (wallYs V C t ++
            (patternStripYs V C t ++
              (((List.range (K - t - 1)).map (t + 1 + ·)).flatMap
                  (fun r => wallYs V C r ++ patternStripYs V C r) ++
                wallYs V C K))) := by
      simp only [patternYs_eq_append, K, hsplit, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
    rw [getElem_of_list_eq hlist,
      List.getElem_append_right (by rw [hpref]; omega),
      List.getElem_append_left (by rw [hpref, length_wallYs]; omega)]
    have hsub : wStartP V C t + k -
        ((List.range t).flatMap fun r => wallYs V C r ++ patternStripYs V C r).length = k := by
      rw [hpref]; omega
    simp only [hsub]
    simp only [wallYs_eq_map, List.getElem_map, List.getElem_range]

/-- Exact element lookup in `patternYs V C` for strip `t` (`t < K`). -/
theorem getElem_patternYs_strip {V C t k : ℕ} (ht : t < 2 * V + 2 * C + 2)
    (hk : k < (patternStripYs V C t).length) :
    (patternYs V C)[wStartP V C t + wallSize V C + k]'(by
      have h1 := wStartP_succ V C t
      have h2 := wStartP_mono (V := V) (C := C) (by omega : t + 1 ≤ 2 * V + 2 * C + 2)
      have hlen := length_patternYs V C
      omega) = (patternStripYs V C t)[k] := by
  let K := 2 * V + 2 * C + 2
  have hsplit : List.range K =
      List.range t ++ [t] ++ (List.range (K - t - 1)).map (t + 1 + ·) := by
    have h1 : K = t + 1 + (K - t - 1) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
  have hpref : (((List.range t).flatMap fun r => wallYs V C r ++ patternStripYs V C r)).length =
      wStartP V C t := by simp [wStartP, List.length_flatMap]
  have hwall_len : (wallYs V C t).length = wallSize V C := length_wallYs V C t
  have hlist : patternYs V C =
      ((List.range t).flatMap fun r => wallYs V C r ++ patternStripYs V C r) ++
        ((wallYs V C t ++ patternStripYs V C t) ++
          (((List.range (K - t - 1)).map (t + 1 + ·)).flatMap
              (fun r => wallYs V C r ++ patternStripYs V C r) ++
            wallYs V C K)) := by
    simp only [patternYs_eq_append, K, hsplit, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
  rw [getElem_of_list_eq hlist,
    List.getElem_append_right (by rw [hpref]; omega),
    List.getElem_append_left (by rw [hpref, List.length_append, hwall_len]; omega),
    List.getElem_append_right (by rw [hpref, hwall_len]; omega)]
  congr 1; omega

/-- Locate any index `k` of `textYs` as either in wall `t` or in `textStripYs` `t`. -/
theorem classify_textYs_index (φ : CNF ℕ) (vars : List ℕ) (V C : ℕ)
    (k : Fin (textYs φ vars V C).length) :
    (∃ t ≤ 2 * V + 2 * C + 2,
      wStartT φ vars V C t ≤ k.val ∧ k.val < wStartT φ vars V C t + wallSize V C ∧
      (textYs φ vars V C)[k] ∈ wallYs V C t) ∨
    (∃ t < 2 * V + 2 * C + 2,
      wStartT φ vars V C t + wallSize V C ≤ k.val ∧ k.val < wStartT φ vars V C (t + 1) ∧
      (textYs φ vars V C)[k] ∈ textStripYs φ vars V C t) := by
  let K := 2 * V + 2 * C + 2
  -- Prove by checking whether `k.val < wStartT ... K`!
  by_cases hK : wStartT φ vars V C K ≤ k.val
  · left
    have hlenT := length_textYs φ vars V C
    refine ⟨K, le_rfl, hK, by dsimp only [K]; omega, ?_⟩
    have hpref :
        (((List.range K).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r)).length =
        wStartT φ vars V C K := by simp [wStartT, List.length_flatMap]
    have hlist : textYs φ vars V C =
        ((List.range K).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
          wallYs V C K := rfl
    change (textYs φ vars V C)[k.val] ∈ wallYs V C K
    rw [getElem_of_list_eq hlist, List.getElem_append_right (by rw [hpref]; omega)]
    exact List.getElem_mem _
  · have hltK : k.val < wStartT φ vars V C K := Nat.lt_of_not_ge hK
    have hex : ∀ m ≤ K, k.val < wStartT φ vars V C m →
        ∃ t < m, wStartT φ vars V C t ≤ k.val ∧ k.val < wStartT φ vars V C (t + 1) := by
      intro m
      induction m with
      | zero => intro _ h; simp [wStartT] at h
      | succ m ih =>
        intro hm hlt
        by_cases hprev : k.val < wStartT φ vars V C m
        · obtain ⟨t, ht, h1, h2⟩ := ih (by omega) hprev
          exact ⟨t, by omega, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, Nat.le_of_not_lt hprev, hlt⟩
    obtain ⟨t, ht, hlo, hhi⟩ := hex K le_rfl hltK
    have hsplit : List.range K =
        List.range t ++ [t] ++ (List.range (K - t - 1)).map (t + 1 + ·) := by
      have h1 : K = t + 1 + (K - t - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ]
    have hpref :
        (((List.range t).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r)).length =
        wStartT φ vars V C t := by simp [wStartT, List.length_flatMap]
    have hwall_len := length_wallYs V C t
    have hsucc := wStartT_succ φ vars V C t
    have hlist : textYs φ vars V C =
        ((List.range t).flatMap fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
          ((wallYs V C t ++ textStripYs φ vars V C t) ++
            (((List.range (K - t - 1)).map (t + 1 + ·)).flatMap
                (fun r => wallYs V C r ++ textStripYs φ vars V C r) ++
              wallYs V C K)) := by
      simp only [textYs_eq_append, K, hsplit, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
    by_cases hmid : k.val < wStartT φ vars V C t + wallSize V C
    · left
      refine ⟨t, le_of_lt ht, hlo, hmid, ?_⟩
      change (textYs φ vars V C)[k.val] ∈ wallYs V C t
      rw [getElem_of_list_eq hlist,
        List.getElem_append_right (by rw [hpref]; omega),
        List.getElem_append_left (by rw [hpref, List.length_append, hwall_len]; omega),
        List.getElem_append_left (by rw [hpref, hwall_len]; omega)]
      exact List.getElem_mem _
    · right
      refine ⟨t, ht, Nat.le_of_not_lt hmid, hhi, ?_⟩
      change (textYs φ vars V C)[k.val] ∈ textStripYs φ vars V C t
      rw [getElem_of_list_eq hlist,
        List.getElem_append_right (by rw [hpref]; omega),
        List.getElem_append_left (by rw [hpref, List.length_append, hwall_len]; omega),
        List.getElem_append_right (by rw [hpref, hwall_len]; omega)]
      exact List.getElem_mem _

/-- Exact element lookup in `textYs` inside strip `t`. -/
theorem mem_textStripYs_of_index {φ : CNF ℕ} {vars : List ℕ} {V C t : ℕ}
    (ht : t < 2 * V + 2 * C + 2) {k : Fin (textYs φ vars V C).length}
    (hlo : wStartT φ vars V C t + wallSize V C ≤ k.val) (hhi : k.val < wStartT φ vars V C (t + 1)) :
    (textYs φ vars V C)[k] ∈ textStripYs φ vars V C t := by
  rcases classify_textYs_index φ vars V C k with ⟨t', ht', ha, hb, hmem⟩ | ⟨t', ht', ha, hb, hmem⟩
  · exfalso
    have hmono : ∀ a b, a ≤ b → wStartT φ vars V C a ≤ wStartT φ vars V C b := by
      intro a b hab
      induction b with
      | zero => simp [Nat.le_zero.mp hab]
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartT_succ]; omega)
    rcases (show t' ≤ t ∨ t + 1 ≤ t' by omega) with h1 | h1
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · omega
      · have := hmono (t' + 1) t (by omega); have := wStartT_succ φ vars V C t'; omega
    · have := hmono (t + 1) t' h1; omega
  · have hmono : ∀ a b, a ≤ b → wStartT φ vars V C a ≤ wStartT φ vars V C b := by
      intro a b hab
      induction b with
      | zero => simp [Nat.le_zero.mp hab]
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartT_succ]; omega)
    have heq : t' = t := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono (t' + 1) t (by omega); omega
      · have := hmono (t + 1) t' (by omega); omega
    exact heq ▸ hmem

/-- `y`-count lower bound for `patternYs`: at least `(t + 1) * B` elements are `≤ t * M + B - 1`. -/
theorem card_patternYs_y_le (V C t : ℕ) (ht : t ≤ 2 * V + 2 * C + 2) :
    (t + 1) * wallSize V C ≤
      (Finset.univ.filter fun i : Fin (patternYs V C).length =>
        (patternYs V C)[i] ≤ t * stride V C + (wallSize V C - 1)).card := by
  -- Every `(r, k)` with `r ≤ t` and `k < B` lands in this finset via `wStartP V C r + k`!
  let emb : Fin (t + 1) × Fin (wallSize V C) → Fin (patternYs V C).length := fun p =>
    ⟨wStartP V C p.1.val + p.2.val, by
      have hmono : ∀ a b, a ≤ b → wStartP V C a ≤ wStartP V C b := by
        intro a b hab
        induction b with
        | zero => simp [Nat.le_zero.mp hab]
        | succ b ih =>
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact le_trans (ih (Nat.le_of_lt_succ hlt)) (by rw [wStartP_succ]; omega)
      have := hmono p.1.val (2 * V + 2 * C + 2) (by omega)
      have := length_patternYs V C
      omega⟩
  have hinj : Function.Injective emb := by
    intro p q hpq
    have hval := Fin.val_eq_of_eq hpq
    dsimp only [emb] at hval
    have hr : p.1 = q.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := wStartP_mono (V := V) (C := C) (by omega : p.1.val + 1 ≤ q.1.val)
        have := wStartP_succ V C p.1.val; omega
      · have := wStartP_mono (V := V) (C := C) (by omega : q.1.val + 1 ≤ p.1.val)
        have := wStartP_succ V C q.1.val; omega
    have hk : p.2 = q.2 := Fin.ext (by rw [hr] at hval; omega)
    exact Prod.ext hr hk
  have hsub : Finset.univ.image emb ⊆
      Finset.univ.filter fun i : Fin (patternYs V C).length =>
        (patternYs V C)[i] ≤ t * stride V C + (wallSize V C - 1) := by
    intro x hx
    obtain ⟨⟨r, k⟩, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [emb]
    simp only [Fin.getElem_fin]
    rw [getElem_patternYs_wall (by omega) k.isLt]
    have h1 : r.val * stride V C ≤ t * stride V C := Nat.mul_le_mul_right _ (by omega)
    have hpos := wallSize_pos V C
    omega
  calc (t + 1) * wallSize V C
      = (Finset.univ : Finset (Fin (t + 1) × Fin (wallSize V C))).card := by simp
    _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- `y`-count upper bound for `textYs`: fewer than `(t + 1) * B` elements are `< t * M`. -/
theorem card_textYs_y_lt (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ) :
    (Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
      (textYs φ vars V C)[k] < t * stride V C).card < (t + 1) * wallSize V C := by
  set S := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    (textYs φ vars V C)[k] < t * stride V C
  -- Partition `S` into wall elements (must have wall index `< t`, hence `k.val < wStartT t`? Even
  -- simpler: `k` in wall `r < t` or `k` in some non-wall strip!).
  let W := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    (textYs φ vars V C)[k] % stride V C < wallSize V C ∧ (textYs φ vars V C)[k] < t * stride V C
  let NW := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    wallSize V C ≤ (textYs φ vars V C)[k] % stride V C
  have hS_sub : S ⊆ W ∪ NW := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : (textYs φ vars V C)[k] % stride V C < wallSize V C
    · exact Or.inl ⟨Finset.mem_univ _, h, hk.2⟩
    · exact Or.inr ⟨Finset.mem_univ _, Nat.le_of_not_lt h⟩
  have hW_card : W.card ≤ t * wallSize V C := by
    -- Inject `W` into `Fin t × Fin (wallSize V C)` via `(y / stride, y % stride)`!
    let f : Fin (textYs φ vars V C).length → ℕ × ℕ := fun k =>
      ((textYs φ vars V C)[k] / stride V C, (textYs φ vars V C)[k] % stride V C)
    have hfinj : Set.InjOn f W := by
      intro k₁ _ k₂ _ heq
      have h1 := Nat.div_add_mod (textYs φ vars V C)[k₁] (stride V C)
      have h2 := Nat.div_add_mod (textYs φ vars V C)[k₂] (stride V C)
      have hv : (textYs φ vars V C)[k₁] = (textYs φ vars V C)[k₂] := by
        have ha := congrArg Prod.fst heq
        have hb := congrArg Prod.snd heq
        dsimp [f] at ha hb
        simp only [Fin.getElem_fin] at h1 h2 ⊢
        rw [ha, hb] at h1; omega
      exact Fin.ext ((nodup_textYs φ vars V C).getElem_inj_iff.mp hv)
    have himg : W.image f ⊆ (Finset.range t) ×ˢ (Finset.range (wallSize V C)) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨?_, hk.2.1⟩
      exact (Nat.div_lt_iff_lt_mul (stride_pos V C)).mpr (by simpa [Nat.mul_comm] using hk.2.2)
    calc W.card = (W.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ ((Finset.range t) ×ˢ (Finset.range (wallSize V C))).card := Finset.card_le_card himg
      _ = t * wallSize V C := by simp
  have hNW_card : NW.card < wallSize V C := by
    -- Every `k ∈ NW` lies in some `textStripYs φ vars V C r` (`r < K`), so `NW.card ≤
    -- sum_length_textStripYs_lt`.
    let T := textYs φ vars V C
    have hNW_le : NW.card ≤ (T.filter fun y => decide (wallSize V C ≤ y % stride V C)).length := by
      have hcard_eq : NW.card =
          (T.filter fun y => decide (wallSize V C ≤ y % stride V C)).length := by
        have hmap : T = (List.finRange T.length).map (fun k : Fin T.length => T[k]) := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp
        conv_rhs => rw [hmap, List.filter_map, List.length_map]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext k; simp [NW, T]
      omega
    have hfilt_le : (T.filter fun y => decide (wallSize V C ≤ y % stride V C)).length ≤
        ((List.range (2 * V + 2 * C + 2)).map fun r => (textStripYs φ vars V C r).length).sum := by
      -- Only non-wall elements satisfy `wallSize ≤ y % stride`.
      have hwall_zero : ∀ r, (wallYs V C r).filter (fun y => decide (wallSize V C ≤
        y % stride V C)) = [] := by
        intro r
        rw [List.filter_eq_nil_iff]
        intro y hy
        have := (mem_wallYs_div_mod hy).2; simp; omega
      simp only [T, textYs_eq_append, List.filter_append, hwall_zero, List.append_nil,
        List.filter_flatMap,
        List.length_flatMap]
      apply list_sum_map_le
      intro r _
      simpa [hwall_zero] using List.length_filter_le _ (textStripYs φ vars V C r)
    exact lt_of_le_of_lt (le_trans hNW_le hfilt_le) (sum_length_textStripYs_lt φ vars V C)
  calc S.card ≤ (W ∪ NW).card := Finset.card_le_card hS_sub
    _ ≤ W.card + NW.card := Finset.card_union_le _ _
    _ < t * wallSize V C + wallSize V C := by omega
    _ = (t + 1) * wallSize V C := by ring

/-- Symmetric `y`-count lower bound for `patternYs`: at least `(K + 1 - t) * B` elements are
`≥ t * M`. -/
theorem card_patternYs_y_ge (V C t : ℕ) (ht : t ≤ 2 * V + 2 * C + 2) :
    (2 * V + 2 * C + 2 + 1 - t) * wallSize V C ≤
      (Finset.univ.filter fun i : Fin (patternYs V C).length =>
        t * stride V C ≤ (patternYs V C)[i]).card := by
  let K := 2 * V + 2 * C + 2
  let emb : Fin (K + 1 - t) × Fin (wallSize V C) → Fin (patternYs V C).length := fun p =>
    ⟨wStartP V C (t + p.1.val) + p.2.val, by
      have := wStartP_mono (V := V) (C := C) (by omega : t + p.1.val ≤ K)
      have := length_patternYs V C
      dsimp only [K] at *; omega⟩
  have hinj : Function.Injective emb := by
    intro p q hpq
    have hval := Fin.val_eq_of_eq hpq
    dsimp only [emb] at hval
    have hr : p.1 = q.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := wStartP_mono (V := V) (C := C) (by omega : t + p.1.val + 1 ≤ t + q.1.val)
        have := wStartP_succ V C (t + p.1.val); omega
      · have := wStartP_mono (V := V) (C := C) (by omega : t + q.1.val + 1 ≤ t + p.1.val)
        have := wStartP_succ V C (t + q.1.val); omega
    have hk : p.2 = q.2 := Fin.ext (by rw [hr] at hval; omega)
    exact Prod.ext hr hk
  have hsub : Finset.univ.image emb ⊆
      Finset.univ.filter fun i : Fin (patternYs V C).length =>
        t * stride V C ≤ (patternYs V C)[i] := by
    intro x hx
    obtain ⟨⟨r, k⟩, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [emb]
    simp only [Fin.getElem_fin]
    rw [getElem_patternYs_wall (by omega) k.isLt]
    have : t * stride V C ≤ (t + r.val) * stride V C := Nat.mul_le_mul_right _ (by omega)
    omega
  calc (K + 1 - t) * wallSize V C
      = (Finset.univ : Finset (Fin (K + 1 - t) × Fin (wallSize V C))).card := by simp
    _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Symmetric `y`-count upper bound for `textYs`: fewer than `(K + 1 - t) * B` elements are
`≥ t * M + B`. -/
theorem card_textYs_y_ge (φ : CNF ℕ) (vars : List ℕ) (V C t : ℕ)
    (ht : t ≤ 2 * V + 2 * C + 2) :
    (Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
      t * stride V C + wallSize V C ≤ (textYs φ vars V C)[k]).card <
        (2 * V + 2 * C + 2 + 1 - t) * wallSize V C := by
  let K := 2 * V + 2 * C + 2
  set S := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    t * stride V C + wallSize V C ≤ (textYs φ vars V C)[k]
  let W := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    (textYs φ vars V C)[k] % stride V C < wallSize V C ∧
      t * stride V C + wallSize V C ≤ (textYs φ vars V C)[k]
  let NW := Finset.univ.filter fun k : Fin (textYs φ vars V C).length =>
    wallSize V C ≤ (textYs φ vars V C)[k] % stride V C
  have hS_sub : S ⊆ W ∪ NW := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : (textYs φ vars V C)[k] % stride V C < wallSize V C
    · exact Or.inl ⟨Finset.mem_univ _, h, hk.2⟩
    · exact Or.inr ⟨Finset.mem_univ _, Nat.le_of_not_lt h⟩
  have hW_card : W.card ≤ (K - t) * wallSize V C := by
    let f : Fin (textYs φ vars V C).length → ℕ × ℕ := fun k =>
      ((textYs φ vars V C)[k] / stride V C - (t + 1), (textYs φ vars V C)[k] % stride V C)
    have hdiv_bounds : ∀ k ∈ W,
        t + 1 ≤ (textYs φ vars V C)[k] / stride V C ∧
        (textYs φ vars V C)[k] / stride V C ≤ K := by
      intro k hk
      rw [Finset.mem_filter] at hk
      refine ⟨?_, ?_⟩
      · have h1 := Nat.div_add_mod (textYs φ vars V C)[k] (stride V C)
        by_contra hlt
        have hle : (textYs φ vars V C)[k] / stride V C ≤ t := by omega
        have hmul := Nat.mul_le_mul_left (stride V C) hle
        rw [Nat.mul_comm (stride V C) t] at hmul
        omega
      · rcases classify_textYs_index φ vars V C k with ⟨r, hr, _, _, hw⟩ | ⟨r, hr, _, _, hs⟩
        · rw [(mem_wallYs_div_mod hw).1]; exact hr
        · have := (mem_textStripYs_div_mod hs).1; omega
    have hfinj : Set.InjOn f W := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hb₁ := hdiv_bounds k₁ hk₁
      have hb₂ := hdiv_bounds k₂ hk₂
      have ha := congrArg Prod.fst heq
      have hb := congrArg Prod.snd heq
      dsimp [f] at ha hb
      simp only [Fin.getElem_fin] at hb₁ hb₂
      have hd : (textYs φ vars V C)[k₁.val] / stride V C =
          (textYs φ vars V C)[k₂.val] / stride V C := by
        omega
      have h1 := Nat.div_add_mod (textYs φ vars V C)[k₁.val] (stride V C)
      have h2 := Nat.div_add_mod (textYs φ vars V C)[k₂.val] (stride V C)
      have hv : (textYs φ vars V C)[k₁] = (textYs φ vars V C)[k₂] := by
        simp only [Fin.getElem_fin]
        rw [hd, hb] at h1; omega
      exact Fin.ext ((nodup_textYs φ vars V C).getElem_inj_iff.mp hv)
    have himg : W.image f ⊆ (Finset.range (K - t)) ×ˢ (Finset.range (wallSize V C)) := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      have hb := hdiv_bounds k hk
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      dsimp only [f]
      exact ⟨by omega, hk.2.1⟩
    calc W.card = (W.image f).card := (Finset.card_image_of_injOn hfinj).symm
      _ ≤ ((Finset.range (K - t)) ×ˢ (Finset.range (wallSize V C))).card :=
        Finset.card_le_card himg
      _ = (K - t) * wallSize V C := by simp
  have hNW_card : NW.card < wallSize V C := by
    -- Same bound as in `card_textYs_y_lt`.
    let T := textYs φ vars V C
    have hcard_eq : NW.card =
        (T.filter fun y => decide (wallSize V C ≤ y % stride V C)).length := by
      have hmap : T = (List.finRange T.length).map (fun k : Fin T.length => T[k]) := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp
      conv_rhs => rw [hmap, List.filter_map, List.length_map]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
      congr 1; ext k; simp [NW, T]
    have hfilt_le : (T.filter fun y => decide (wallSize V C ≤ y % stride V C)).length ≤
        ((List.range K).map fun r => (textStripYs φ vars V C r).length).sum := by
      have hwall_zero : ∀ r, (wallYs V C r).filter
          (fun y => decide (wallSize V C ≤ y % stride V C)) = [] := by
        intro r; rw [List.filter_eq_nil_iff]; intro y hy
        have := (mem_wallYs_div_mod hy).2; simp; omega
      simp only [T, textYs_eq_append, List.filter_append, hwall_zero, List.append_nil,
        List.filter_flatMap,
        List.length_flatMap]
      apply list_sum_map_le
      intro r _
      simpa [hwall_zero] using List.length_filter_le _ (textStripYs φ vars V C r)
    rw [hcard_eq]
    exact lt_of_le_of_lt hfilt_le (sum_length_textStripYs_lt φ vars V C)
  have hmul : (K + 1 - t) * wallSize V C = (K - t) * wallSize V C + wallSize V C := by
    have : K + 1 - t = (K - t) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  calc S.card ≤ (W ∪ NW).card := Finset.card_le_card hS_sub
    _ ≤ W.card + NW.card := Finset.card_union_le _ _
    _ < (K - t) * wallSize V C + wallSize V C := by omega
    _ = (K + 1 - t) * wallSize V C := hmul.symm

end GridLock

end Papers.arxiv_2511_23093
