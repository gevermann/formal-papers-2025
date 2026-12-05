module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302, https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proper-Path Operations and Forward Special-Arc Extensions

Core path-concatenation operations, monotonicity in `δ`, and forward special-arc extensions used in
the proof of Lemma 4.5 of *Ore-type condition for antidirected Hamilton
cycles in oriented graphs* (`arXiv:2511.11302`).

## Main declarations

- `Papers.arxiv_2511_11302.isDProperPath_reverse_swapAC`
- `Papers.arxiv_2511_11302.joinOddPaths_isDProperPath`
- `Papers.arxiv_2511_11302.exists_good_choice_of_deg_ge`
- `Papers.arxiv_2511_11302.mkPath1_isDProperPath`
- `Papers.arxiv_2511_11302.mkPath3_isDProperPath`
- `Papers.arxiv_2511_11302.joinOddEndGoodPaths`
- `Papers.arxiv_2511_11302.extend_forward_specialArc`
- `Papers.arxiv_2511_11302.IsDProperPath.mono_delta`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4: path-joining lemmas,
    monotonicity in `δ`, and forward special-arc extension.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2511_11302

section ProperPathsCore

lemma isDProperPath_reverse_swapAC {V : Type*} [Fintype V] {D : Digraph V}
    {δ : ℝ} {A B C D_part : Finset V} {k : ℕ} (hk_odd : Odd k)
    {P : Fin (k + 1) → V}
    (hP : IsDProperPath D.reverse δ C B A D_part k P) :
    IsDProperPath D δ A B C D_part k (fun i ↦ P i.rev) where
  injective := hP.injective.comp Fin.rev_injective
  one_le_k := hP.one_le_k
  order_le_ten := hP.order_le_ten
  step_adj i := by
    rcases hk_odd with ⟨m, rfl⟩
    let j : Fin (2 * m + 1) := ⟨2 * m - i.val, by omega⟩
    have hj_cast : j.castSucc = i.succ.rev := by ext; simp [j, Fin.rev]
    have hj_succ : j.succ = i.castSucc.rev := by ext; simp [j, Fin.rev]; omega
    have hstep := hP.step_adj j
    rw [hj_cast, hj_succ] at hstep
    by_cases hi : Even i.val
    · have hj_even : Even j.val := by
        rcases hi with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; dsimp [j]; omega
      simp only [hi, ↓reduceIte, hj_even] at hstep ⊢
      exact hstep
    · have hj_odd : ¬ Even j.val := by
        intro hev; apply hi
        rcases hev with ⟨r, hr⟩
        refine ⟨m - r, ?_⟩; dsimp [j] at hr; omega
      simp only [hi, ↓reduceIte, hj_odd] at hstep ⊢
      exact hstep
  last_forward := by
    have hk1 : 1 < k + 1 := by have := hP.one_le_k; omega
    have h0 := hP.step_adj ⟨0, by have := hP.one_le_k; omega⟩
    simp only [Even.zero, ↓reduceIte] at h0
    have hs : (⟨0, by have := hP.one_le_k; omega⟩ : Fin k).succ = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt hk1])
    rw [hs] at h0
    have hrev0 : (Fin.last k).rev = (0 : Fin (k + 1)) := Fin.rev_last k
    have hrev1 : (⟨k - 1, by omega⟩ : Fin (k + 1)).rev = (1 : Fin (k + 1)) := by
      ext; simp [Fin.rev, Nat.mod_eq_of_lt hk1]; omega
    rw [hrev0, hrev1]
    simpa [Digraph.reverse_adj] using h0
  start_good := by
    simpa [Fin.rev_zero] using hP.end_good
  end_good := by
    simpa [Fin.rev_last] using hP.start_good

lemma joinOddPaths_isDProperPath {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {δ : ℝ} {A B C D_part : Finset V}
    {k₁ k₂ : ℕ} (hk₁_odd : Odd k₁) (hk₂_odd : Odd k₂) (hlen : k₁ + k₂ + 2 ≤ 10)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁ : IsDProperPath D δ A B C D_part k₁ P₁)
    (hP₂ : IsDProperPath D δ A B C D_part k₂ P₂)
    (hadj_seam : D.Adj (P₂ 0) (P₁ (Fin.last k₁)))
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂)) :
    let k := k₁ + k₂ + 1
    let P : Fin (k + 1) → V := fun i ↦
      if h : i.val ≤ k₁ then P₁ ⟨i.val, Nat.lt_succ_of_le h⟩
      else P₂ ⟨i.val - (k₁ + 1), by omega⟩
    IsDProperPath D δ A B C D_part k P ∧
      univ.image P = univ.image P₁ ∪ univ.image P₂ := by
  intro k P
  have himg : univ.image P = univ.image P₁ ∪ univ.image P₂ := by
    ext x
    simp only [P, mem_image, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with h
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [Nat.le_of_lt_succ j.isLt]
      · refine ⟨⟨k₁ + 1 + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (k₁ + 1 + j.val ≤ k₁) := by omega
        simp [hnot]
  refine ⟨?_, himg⟩
  refine
    { injective := fun i j hij ↦ by
        dsimp [P] at hij
        split_ifs at hij with hi hj hj
        · have h1 := congrArg Fin.val (hP₁.injective hij)
          dsimp at h1
          exact Fin.ext h1
        · exfalso
          exact disjoint_left.mp hdisj
            (mem_image_of_mem P₁ (mem_univ _)) (hij ▸ mem_image_of_mem P₂ (mem_univ _))
        · exfalso
          exact disjoint_left.mp hdisj
            (hij ▸ mem_image_of_mem P₁ (mem_univ _)) (mem_image_of_mem P₂ (mem_univ _))
        · have h1 := congrArg Fin.val (hP₂.injective hij)
          dsimp at h1
          exact Fin.ext (by omega)
      one_le_k := by dsimp [k]; omega
      order_le_ten := by dsimp [k]; omega
      step_adj := fun i ↦ by
        by_cases hlt : i.val < k₁
        · have h1 : i.val ≤ k₁ := hlt.le
          have h2 : i.val + 1 ≤ k₁ := hlt
          have hstep := hP₁.step_adj ⟨i.val, hlt⟩
          by_cases hev : Even i.val <;>
            · simp only [hev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              exact hstep
        · by_cases heq : i.val = k₁
          · have hodd : ¬ Even i.val := by rw [heq]; exact Nat.not_even_iff_odd.mpr hk₁_odd
            have h1 : i.val ≤ k₁ := le_of_eq heq
            have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
            simp only [hodd, ↓reduceIte]
            simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
            have hidx1 : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
              ext; simp [heq]
            have hidx2 : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := by
              ext; simp [heq]
            rw [hidx1, hidx2]; exact hadj_seam
          · have hgt : k₁ + 1 ≤ i.val := by omega
            have h1 : ¬ (i.val ≤ k₁) := by omega
            have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
            let j : Fin k₂ := ⟨i.val - (k₁ + 1), by dsimp [k] at *; omega⟩
            have hpar : Even i.val ↔ Even j.val := by
              rcases hk₁_odd with ⟨m, rfl⟩
              dsimp [j]; constructor
              · rintro ⟨r, hr⟩; refine ⟨r - (m + 1), ?_⟩; omega
              · rintro ⟨r, hr⟩; refine ⟨r + (m + 1), ?_⟩; omega
            have hc1 : (⟨i.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := Fin.ext rfl
            have hc2 : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ :=
              Fin.ext (by dsimp [j]; omega)
            have hstep := hP₂.step_adj j
            by_cases hev : Even i.val
            · have hj_ev : Even j.val := hpar.mp hev
              simp only [hev, hj_ev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
            · have hj_odd : ¬ Even j.val := fun h ↦ hev (hpar.mpr h)
              simp only [hev, hj_odd, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
      last_forward := by
        have h1 : ¬ (k - 1 ≤ k₁) := by dsimp [k]; have := hk₂_odd.pos; omega
        have h2 : ¬ (k ≤ k₁) := by dsimp [k]; omega
        simp only [P, h1, h2, Fin.val_last, ↓reduceDIte]
        have hidx1 : (⟨k - 1 - (k₁ + 1), by omega⟩ :
            Fin (k₂ + 1)) = ⟨k₂ - 1, by have := hP₂.one_le_k; omega⟩ := by
          ext; dsimp [k]; omega
        have hidx2 : (⟨k - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; simp [k]
        rw [hidx1, hidx2]; exact hP₂.last_forward
      start_good := by
        have h1 : (0 : ℕ) ≤ k₁ := Nat.zero_le k₁
        simp only [P, h1, Fin.val_zero, ↓reduceDIte]
        exact hP₁.start_good
      end_good := by
        have h1 : ¬ (k ≤ k₁) := by dsimp [k]; omega
        simp only [P, h1, Fin.val_last, ↓reduceDIte]
        have hidx : (⟨k - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; simp [k]
        rw [hidx]; exact hP₂.end_good }

lemma exists_good_choice_of_deg_ge {V : Type*}
    {S Bad Forb : Finset V} {bound : ℝ}
    (hS : bound ≤ (#S : ℝ)) (hsmall : (#Bad : ℝ) + (#Forb : ℝ) < bound) :
    ∃ x ∈ S, x ∉ Bad ∧ x ∉ Forb := by
  classical
  have hne : (S \ (Bad ∪ Forb)).Nonempty := by
    rw [← card_pos]
    have h1 : #S ≤ #(S \ (Bad ∪ Forb)) + #Bad + #Forb := by
      have ha := card_sdiff_add_card_inter S (Bad ∪ Forb)
      have hb : #(S ∩ (Bad ∪ Forb)) ≤ #Bad + #Forb :=
        (card_le_card inter_subset_right).trans (card_union_le Bad Forb)
      omega
    have h1r : (#S : ℝ) ≤ (#(S \ (Bad ∪ Forb)) : ℝ) + (#Bad : ℝ) + (#Forb : ℝ) := by
      exact_mod_cast h1
    exact Nat.cast_pos (α := ℝ).mp (by linarith)
  obtain ⟨x, hx⟩ := hne
  rw [mem_sdiff, mem_union, not_or] at hx
  exact ⟨x, hx.1, hx.2.1, hx.2.2⟩

lemma mkPath1_isDProperPath {V : Type*} [Fintype V] {D : Digraph V}
    {δ : ℝ} {A B C D_part : Finset V} {x y : V}
    (hxy : D.Adj x y) (hne : x ≠ y)
    (hx : x ∈ D_part ∧ IsGoodVertex D δ A B C D_part x)
    (hy : y ∈ D_part ∧ IsGoodVertex D δ A B C D_part y) :
    IsDProperPath D δ A B C D_part 1 ![x, y] where
  injective i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all
  one_le_k := le_rfl
  order_le_ten := by decide
  step_adj i := by
    fin_cases i; simpa using hxy
  last_forward := by simpa using hxy
  start_good := by simpa using hx
  end_good := by simpa using hy

lemma mkPath3_isDProperPath {V : Type*} [Fintype V] {D : Digraph V}
    {δ : ℝ} {A B C D_part : Finset V} {v₀ v₁ v₂ v₃ : V}
    (h01 : D.Adj v₀ v₁) (h21 : D.Adj v₂ v₁) (h23 : D.Adj v₂ v₃)
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h13 : v₁ ≠ v₃)
    (hD : D.IsOriented)
    (hv₀ : v₀ ∈ D_part ∧ IsGoodVertex D δ A B C D_part v₀)
    (hv₃ : v₃ ∈ D_part ∧ IsGoodVertex D δ A B C D_part v₃) :
    IsDProperPath D δ A B C D_part 3 ![v₀, v₁, v₂, v₃] where
  injective i j hij := by
    have h01_ne : v₀ ≠ v₁ := fun h ↦ hD.isLoopless v₀ (h ▸ h01)
    have h12_ne : v₁ ≠ v₂ := fun h ↦ hD.isLoopless v₁ (h ▸ h21)
    have h23_ne : v₂ ≠ v₃ := fun h ↦ hD.isLoopless v₂ (h ▸ h23)
    fin_cases i <;> fin_cases j <;> simp_all
  one_le_k := by decide
  order_le_ten := by decide
  step_adj i := by
    fin_cases i
    · simpa using h01
    · simpa using h21
    · simpa using h23
  last_forward := by simpa using h23
  start_good := by simpa using hv₀
  end_good := by simpa using hv₃

lemma joinOddEndGoodPaths {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {δ : ℝ} {A B C D_part : Finset V} {u v : V}
    {k₁ k₂ : ℕ} (hk₁_odd : Odd k₁) (hk₂_odd : Odd k₂) (hlen : k₁ + k₂ + 2 ≤ 10)
    {P₁ : Fin (k₁ + 1) → V} {P₂ : Fin (k₂ + 1) → V}
    (hP₁_inj : Function.Injective P₁)
    (hP₁_step : ∀ i : Fin k₁,
      if Even i.val then D.Adj (P₁ i.castSucc) (P₁ i.succ)
      else D.Adj (P₁ i.succ) (P₁ i.castSucc))
    (hP₁_start : P₁ 0 ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P₁ 0))
    (hP₁_end : P₁ (Fin.last k₁) = v)
    (hP₂_inj : Function.Injective P₂)
    (hP₂_step : ∀ i : Fin k₂,
      if Even i.val then D.Adj (P₂ i.castSucc) (P₂ i.succ)
      else D.Adj (P₂ i.succ) (P₂ i.castSucc))
    (hP₂_last : D.Adj (P₂ ⟨k₂ - 1, by omega⟩) (P₂ (Fin.last k₂)))
    (hP₂_start : P₂ 0 = u)
    (hP₂_end : P₂ (Fin.last k₂) ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P₂ (Fin.last k₂)))
    (huv : D.Adj u v)
    (hdisj : Disjoint (univ.image P₁) (univ.image P₂)) :
    let k := k₁ + k₂ + 1
    let P : Fin (k + 1) → V := fun i ↦
      if h : i.val ≤ k₁ then P₁ ⟨i.val, Nat.lt_succ_of_le h⟩
      else P₂ ⟨i.val - (k₁ + 1), by omega⟩
    Odd k ∧ IsDProperPath D δ A B C D_part k P ∧
      P 0 = P₁ 0 ∧ P (Fin.last k) = P₂ (Fin.last k₂) ∧
      univ.image P = univ.image P₁ ∪ univ.image P₂ := by
  intro k P
  have hk_odd : Odd k := by
    rcases hk₁_odd with ⟨a, rfl⟩; rcases hk₂_odd with ⟨b, rfl⟩
    exact ⟨a + b + 1, by dsimp [k]; omega⟩
  have himg : univ.image P = univ.image P₁ ∪ univ.image P₂ := by
    ext x
    simp only [P, mem_image, mem_univ, true_and, mem_union]
    constructor
    · rintro ⟨i, rfl⟩
      split_ifs with h
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        simp [Nat.le_of_lt_succ j.isLt]
      · refine ⟨⟨k₁ + 1 + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (k₁ + 1 + j.val ≤ k₁) := by omega
        simp [hnot]
  have hP0 : P 0 = P₁ 0 := by
    have h1 : (0 : ℕ) ≤ k₁ := Nat.zero_le k₁
    simp only [P, h1, Fin.val_zero, ↓reduceDIte]
    rfl
  have hPlast : P (Fin.last k) = P₂ (Fin.last k₂) := by
    have h1 : ¬ (k ≤ k₁) := by dsimp [k]; omega
    simp only [P, h1, Fin.val_last, ↓reduceDIte]
    have hidx : (⟨k - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
      ext; simp [k]
    rw [hidx]
  refine ⟨hk_odd, ?_, hP0, hPlast, himg⟩
  refine
    { injective := fun i j hij ↦ by
        dsimp [P] at hij
        split_ifs at hij with hi hj hj
        · have h1 := congrArg Fin.val (hP₁_inj hij)
          dsimp at h1
          exact Fin.ext h1
        · exfalso
          exact disjoint_left.mp hdisj
            (mem_image_of_mem P₁ (mem_univ _)) (hij ▸ mem_image_of_mem P₂ (mem_univ _))
        · exfalso
          exact disjoint_left.mp hdisj
            (hij ▸ mem_image_of_mem P₁ (mem_univ _)) (mem_image_of_mem P₂ (mem_univ _))
        · have h1 := congrArg Fin.val (hP₂_inj hij)
          dsimp at h1
          exact Fin.ext (by omega)
      one_le_k := by dsimp [k]; omega
      order_le_ten := by dsimp [k]; omega
      step_adj := fun i ↦ by
        by_cases hlt : i.val < k₁
        · have h1 : i.val ≤ k₁ := hlt.le
          have h2 : i.val + 1 ≤ k₁ := hlt
          have hstep := hP₁_step ⟨i.val, hlt⟩
          by_cases hev : Even i.val <;>
            · simp only [hev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              exact hstep
        · by_cases heq : i.val = k₁
          · have hodd : ¬ Even i.val := by rw [heq]; exact Nat.not_even_iff_odd.mpr hk₁_odd
            have h1 : i.val ≤ k₁ := le_of_eq heq
            have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
            simp only [hodd, ↓reduceIte]
            simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
            have hidx1 : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
              ext; simp [heq]
            have hidx2 : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := by
              ext; simp [heq]
            rw [hidx1, hidx2, hP₁_end, hP₂_start]; exact huv
          · have hgt : k₁ + 1 ≤ i.val := by omega
            have h1 : ¬ (i.val ≤ k₁) := by omega
            have h2 : ¬ (i.val + 1 ≤ k₁) := by omega
            let j : Fin k₂ := ⟨i.val - (k₁ + 1), by dsimp [k] at *; omega⟩
            have hpar : Even i.val ↔ Even j.val := by
              rcases hk₁_odd with ⟨m, rfl⟩
              dsimp [j]; constructor
              · rintro ⟨r, hr⟩; refine ⟨r - (m + 1), ?_⟩; omega
              · rintro ⟨r, hr⟩; refine ⟨r + (m + 1), ?_⟩; omega
            have hc1 : (⟨i.val - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := Fin.ext rfl
            have hc2 : (⟨i.val + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ :=
              Fin.ext (by dsimp [j]; omega)
            have hstep := hP₂_step j
            by_cases hev : Even i.val
            · have hj_ev : Even j.val := hpar.mp hev
              simp only [hev, hj_ev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
            · have hj_odd : ¬ Even j.val := fun h ↦ hev (hpar.mpr h)
              simp only [hev, hj_odd, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
      last_forward := by
        have h1 : ¬ (k - 1 ≤ k₁) := by dsimp [k]; have := hk₂_odd.pos; omega
        have h2 : ¬ (k ≤ k₁) := by dsimp [k]; omega
        simp only [P, h1, h2, Fin.val_last, ↓reduceDIte]
        have hidx1 : (⟨k - 1 - (k₁ + 1), by omega⟩ :
            Fin (k₂ + 1)) = ⟨k₂ - 1, by have := hk₂_odd.pos; omega⟩ := by
          ext; dsimp [k]; omega
        have hidx2 : (⟨k - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
          ext; simp [k]
        rw [hidx1, hidx2]; exact hP₂_last
      start_good := hP0 ▸ hP₁_start
      end_good := hPlast ▸ hP₂_end }

private lemma injective_vec2 {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, absurd hij hab, absurd hij.symm hab, rfl]

private lemma injective_vec4 {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective ![a, b, c, d] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, absurd hij hab, absurd hij hac, absurd hij had,
    absurd hij.symm hab, rfl, absurd hij hbc, absurd hij hbd,
    absurd hij.symm hac, absurd hij.symm hbc, rfl, absurd hij hcd,
    absurd hij.symm had, absurd hij.symm hbd, absurd hij.symm hcd, rfl]

lemma extend_forward_specialArc {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {δ : ℝ} (hδ_4M : δ ≤ 1 / 4000000)
    (hn : 100000 ≤ Fintype.card V)
    {A B C D_part : Finset V}
    (hC_lb : (Fintype.card V : ℝ) / 5 ≤ (#C : ℝ))
    (hD_lb : (Fintype.card V : ℝ) / 5 ≤ (#D_part : ℝ))
    {Bad : Finset V} (hBad_spec : ∀ v : V, v ∉ Bad → IsGoodVertex D δ A B C D_part v)
    (hBad_card : (#Bad : ℝ) ≤ δ * (Fintype.card V : ℝ))
    {u v : V} (huv : D.Adj u v)
    (hu_out : (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D u (C ∪ D_part) : ℝ))
    (hv_in : (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D v (A ∪ D_part) : ℝ))
    {W : Finset V} (hW : #W ≤ 20) (huW : u ∉ W) (hvW : v ∉ W) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Odd k ∧ IsDProperPath D δ A B C D_part k P ∧
      P 0 ∉ Bad ∧ P (Fin.last k) ∉ Bad ∧ Disjoint (univ.image P) W := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  rw [hn_eq] at hC_lb hD_lb hBad_card hu_out hv_in
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hn_big : (100000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hδ_small : δ ≤ 1 / 1000 := hδ_4M.trans (by norm_num)
  have hδn_le : δ * n ≤ n / 1000 := by
    have : δ * n ≤ (1 / 1000) * n := mul_le_mul_of_nonneg_right hδ_small hn_pos.le
    linarith only [this]
  have hδn_4M : δ * n ≤ n / 4000000 := by
    have : δ * n ≤ (1 / 4000000) * n := mul_le_mul_of_nonneg_right hδ_4M hn_pos.le
    linarith only [this]
  have huv_ne : u ≠ v := fun h ↦ hD.isLoopless u (h ▸ huv)
  -- Step 1: Build right path `P_right` of odd length `k₂ ∈ {1, 3}` from `u` to `δ`-good `∈ D_part`
  let W₀ : Finset V := W ∪ {u, v}
  have hW₀_card : (#W₀ : ℝ) ≤ 22 := by
    have h1 : #W₀ ≤ #W + #({u, v} : Finset V) := card_union_le _ _
    have h2 : #({u, v} : Finset V) ≤ 2 := card_insert_le u {v}
    have h3 : #W₀ ≤ 22 := by omega
    exact_mod_cast h3
  obtain ⟨u₁, hu₁_mem, hu₁_good_not, hu₁_not_W₀⟩ :=
    exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₀) hu_out
      (by linarith only [hBad_card, hW₀_card, hδn_le, hn_big])
  obtain ⟨hu₁_CD, hu_u₁⟩ := mem_outNeighborsIn_iff.mp hu₁_mem
  have hu₁_good : IsGoodVertex D δ A B C D_part u₁ := hBad_spec u₁ hu₁_good_not
  have hu₁_ne_u : u₁ ≠ u := fun h ↦ hu₁_not_W₀ (mem_union_right _ (by simp [h]))
  have hu₁_ne_v : u₁ ≠ v := fun h ↦ hu₁_not_W₀ (mem_union_right _ (by simp [h]))
  obtain ⟨k₂, P₂, hk₂_odd, hk₂_le3, hP₂_inj, hP₂_step, hP₂_last, hP₂_start,
      hP₂_end, hP₂_end_notBad, hP₂_disj⟩ :
      ∃ (k₂ : ℕ) (P₂ : Fin (k₂ + 1) → V),
        Odd k₂ ∧ k₂ ≤ 3 ∧ Function.Injective P₂ ∧
        (∀ i : Fin k₂,
          if Even i.val then D.Adj (P₂ i.castSucc) (P₂ i.succ)
          else D.Adj (P₂ i.succ) (P₂ i.castSucc)) ∧
        D.Adj (P₂ ⟨k₂ - 1, by omega⟩) (P₂ (Fin.last k₂)) ∧
        P₂ 0 = u ∧
        (P₂ (Fin.last k₂) ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P₂ (Fin.last k₂))) ∧
        P₂ (Fin.last k₂) ∉ Bad ∧
        Disjoint (univ.image P₂) (W ∪ {v}) := by
    by_cases hu₁D : u₁ ∈ D_part
    · refine ⟨1, ![u, u₁], odd_one, by omega, injective_vec2 hu₁_ne_u.symm, ?_, ?_, rfl,
        ⟨hu₁D, hu₁_good⟩, hu₁_good_not, ?_⟩
      · intro i; fin_cases i; simpa using hu_u₁
      · simpa using hu_u₁
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        have hu₁W : u₁ ∉ W := fun h ↦ hu₁_not_W₀ (mem_union_left _ h)
        simp only [mem_union, mem_singleton] at hx2
        fin_cases i <;> rcases hx2 with h | h <;> simp_all
    · have hu₁C : u₁ ∈ C := by
        rcases mem_union.mp hu₁_CD with h | h
        · exact h
        · exact (hu₁D h).elim
      obtain ⟨_, _, hu₁_props, _⟩ := hu₁_good
      obtain ⟨_, hu₁_inC, _, _⟩ := hu₁_props hu₁C
      let W₁ : Finset V := W₀ ∪ {u₁}
      have hW₁_card : (#W₁ : ℝ) ≤ 23 := by
        have h1 : #W₁ ≤ #W₀ + #({u₁} : Finset V) := card_union_le _ _
        have h2 : (#W₀ : ℝ) + 1 ≤ 23 := by linarith only [hW₀_card]
        have h1r : (#W₁ : ℝ) ≤ (#W₀ : ℝ) + 1 := by
          have : #W₁ ≤ #W₀ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨u₂, hu₂_mem, hu₂_good_not, hu₂_not_W₁⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₁) hu₁_inC
          (by rw [hn_eq] at hu₁_inC
              linarith only [hu₁_inC, hC_lb, hBad_card, hW₁_card, hδn_le, hn_big])
      obtain ⟨hu₂C, hu₂_u₁⟩ := mem_inNeighborsIn_iff.mp hu₂_mem
      have hu₂_good : IsGoodVertex D δ A B C D_part u₂ := hBad_spec u₂ hu₂_good_not
      obtain ⟨_, _, hu₂_props, _⟩ := hu₂_good
      obtain ⟨_, _, hu₂_outD, _⟩ := hu₂_props hu₂C
      let W₂ : Finset V := W₁ ∪ {u₂}
      have hW₂_card : (#W₂ : ℝ) ≤ 24 := by
        have h1 : #W₂ ≤ #W₁ + #({u₂} : Finset V) := card_union_le _ _
        have h2 : (#W₁ : ℝ) + 1 ≤ 24 := by linarith only [hW₁_card]
        have h1r : (#W₂ : ℝ) ≤ (#W₁ : ℝ) + 1 := by
          have : #W₂ ≤ #W₁ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨u₃, hu₃_mem, hu₃_good_not, hu₃_not_W₂⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₂) hu₂_outD
          (by rw [hn_eq] at hu₂_outD
              linarith only [hu₂_outD, hD_lb, hBad_card, hW₂_card, hδn_le, hn_big])
      obtain ⟨hu₃D, hu₂_u₃⟩ := mem_outNeighborsIn_iff.mp hu₃_mem
      have hu₃_good : IsGoodVertex D δ A B C D_part u₃ := hBad_spec u₃ hu₃_good_not
      have hu₂_ne_u : u₂ ≠ u :=
        fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hu₂_ne_v : u₂ ≠ v :=
        fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hu₂_ne_u₁ : u₂ ≠ u₁ := fun h ↦ hu₂_not_W₁ (mem_union_right _ (by simp [h]))
      have hu₃_ne_u : u₃ ≠ u :=
        fun h ↦ hu₃_not_W₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
      have hu₃_ne_v : u₃ ≠ v :=
        fun h ↦ hu₃_not_W₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
      have hu₃_ne_u₁ : u₃ ≠ u₁ :=
        fun h ↦ hu₃_not_W₂ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hu₃_ne_u₂ : u₃ ≠ u₂ := fun h ↦ hu₃_not_W₂ (mem_union_right _ (by simp [h]))
      refine ⟨3, ![u, u₁, u₂, u₃], ⟨1, rfl⟩, le_rfl,
        injective_vec4 hu₁_ne_u.symm hu₂_ne_u.symm hu₃_ne_u.symm hu₂_ne_u₁.symm hu₃_ne_u₁.symm
          hu₃_ne_u₂.symm, ?_, ?_, rfl, ⟨hu₃D, hu₃_good⟩, hu₃_good_not, ?_⟩
      · intro i
        fin_cases i
        · simpa using hu_u₁
        · simpa using hu₂_u₁
        · simpa using hu₂_u₃
      · simpa using hu₂_u₃
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        have hu₁W : u₁ ∉ W := fun h ↦ hu₁_not_W₀ (mem_union_left _ h)
        have hu₂W : u₂ ∉ W := fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_left _ h))
        have hu₃W : u₃ ∉ W :=
          fun h ↦ hu₃_not_W₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
        simp only [mem_union, mem_singleton] at hx2
        fin_cases i
        · rcases hx2 with h | h <;> [exact huW h; exact huv_ne h]
        · rcases hx2 with h | h <;> [exact hu₁W h; exact hu₁_ne_v h]
        · rcases hx2 with h | h <;> [exact hu₂W h; exact hu₂_ne_v h]
        · rcases hx2 with h | h <;> [exact hu₃W h; exact hu₃_ne_v h]
  -- Step 2: Build left path `P_left` of odd length `k₁ ∈ {1, 3}` from `δ`-good `∈ D_part` to `v`
  let W_r : Finset V := W ∪ univ.image P₂ ∪ {v}
  have hP₂_img_card : #(univ.image P₂) ≤ 4 := by
    calc #(univ.image P₂) ≤ #(univ : Finset (Fin (k₂ + 1))) := card_image_le
      _ = k₂ + 1 := card_fin _
      _ ≤ 4 := by omega
  have hWr_card : (#W_r : ℝ) ≤ 25 := by
    have h1 : #W_r ≤ #W + #(univ.image P₂) + #({v} : Finset V) :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h2 : #W_r ≤ 25 := by simp at h1; omega
    exact_mod_cast h2
  have hv_split : n / 150 ≤ (inDegreeIn D v D_part : ℝ) + (inDegreeIn D v A : ℝ) := by
    have hsub : inNeighborsIn D v (A ∪ D_part) ⊆
        inNeighborsIn D v D_part ∪ inNeighborsIn D v A := by
      intro w hw
      rw [mem_inNeighborsIn_iff, mem_union] at hw
      rw [mem_union, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff]
      tauto
    have h1 : inDegreeIn D v (A ∪ D_part) ≤ inDegreeIn D v D_part + inDegreeIn D v A :=
      (card_le_card hsub).trans (card_union_le _ _)
    have h1r : (inDegreeIn D v (A ∪ D_part) : ℝ) ≤
        (inDegreeIn D v D_part : ℝ) + (inDegreeIn D v A : ℝ) := by exact_mod_cast h1
    linarith only [hv_in, h1r]
  obtain ⟨k₁, P₁, hk₁_odd, hk₁_le3, hP₁_inj, hP₁_step, hP₁_start, hP₁_start_notBad,
      hP₁_end, hP₁_disj⟩ :
      ∃ (k₁ : ℕ) (P₁ : Fin (k₁ + 1) → V),
        Odd k₁ ∧ k₁ ≤ 3 ∧ Function.Injective P₁ ∧
        (∀ i : Fin k₁,
          if Even i.val then D.Adj (P₁ i.castSucc) (P₁ i.succ)
          else D.Adj (P₁ i.succ) (P₁ i.castSucc)) ∧
        (P₁ 0 ∈ D_part ∧ IsGoodVertex D δ A B C D_part (P₁ 0)) ∧
        P₁ 0 ∉ Bad ∧
        P₁ (Fin.last k₁) = v ∧
        Disjoint (univ.image P₁) (W ∪ univ.image P₂) := by
    by_cases hvD : n / 300 ≤ (inDegreeIn D v D_part : ℝ)
    · obtain ⟨v₁, hv₁_mem, hv₁_good_not, hv₁_not_Wr⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_r) hvD
          (by linarith only [hvD, hBad_card, hWr_card, hδn_le, hn_big])
      obtain ⟨hv₁D, hv₁_v⟩ := mem_inNeighborsIn_iff.mp hv₁_mem
      have hv₁_good : IsGoodVertex D δ A B C D_part v₁ := hBad_spec v₁ hv₁_good_not
      have hv₁_ne_v : v₁ ≠ v := fun h ↦ hv₁_not_Wr (mem_union_right _ (by simp [h]))
      have hv_not_WP₂ : v ∉ W ∪ univ.image P₂ := by
        rw [mem_union, not_or]
        refine ⟨hvW, fun hv_img ↦ ?_⟩
        exact disjoint_left.mp hP₂_disj hv_img (mem_union_right _ (mem_singleton_self v))
      refine ⟨1, ![v₁, v], odd_one, by omega, injective_vec2 hv₁_ne_v, ?_,
        ⟨hv₁D, hv₁_good⟩, hv₁_good_not, rfl, ?_⟩
      · intro i; fin_cases i; simpa using hv₁_v
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        have hv₁_not_WP₂ : v₁ ∉ W ∪ univ.image P₂ := fun h ↦ hv₁_not_Wr (mem_union_left _ h)
        fin_cases i
        · exact hv₁_not_WP₂ hx2
        · exact hv_not_WP₂ hx2
    · push Not at hvD
      have hvA : n / 300 ≤ (inDegreeIn D v A : ℝ) := by linarith only [hv_split, hvD]
      obtain ⟨v₁, hv₁_mem, hv₁_good_not, hv₁_not_Wr⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_r) hvA
          (by linarith only [hvA, hBad_card, hWr_card, hδn_le, hn_big])
      obtain ⟨hv₁A, hv₁_v⟩ := mem_inNeighborsIn_iff.mp hv₁_mem
      have hv₁_good : IsGoodVertex D δ A B C D_part v₁ := hBad_spec v₁ hv₁_good_not
      have hA_lb : n / 300 ≤ (#A : ℝ) := by
        have h1 : (inDegreeIn D v A : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr (inDegreeIn_le_card D v A)
        linarith only [hvA, h1]
      obtain ⟨hv₁_props, _, _, _⟩ := hv₁_good
      obtain ⟨hv₁_outA, _, _, _⟩ := hv₁_props hv₁A
      let W_r₁ : Finset V := W_r ∪ {v₁}
      have hWr₁_card : (#W_r₁ : ℝ) ≤ 26 := by
        have h1 : #W_r₁ ≤ #W_r + #({v₁} : Finset V) := card_union_le _ _
        have h2 : (#W_r : ℝ) + 1 ≤ 26 := by linarith only [hWr_card]
        have h1r : (#W_r₁ : ℝ) ≤ (#W_r : ℝ) + 1 := by
          have : #W_r₁ ≤ #W_r + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₂, hv₂_mem, hv₂_good_not, hv₂_not_Wr₁⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_r₁) hv₁_outA
          (by rw [hn_eq]
              linarith only [hv₁_outA, hA_lb, hBad_card, hWr₁_card, hδn_4M, hn_big])
      obtain ⟨hv₂A, hv₁_v₂⟩ := mem_outNeighborsIn_iff.mp hv₂_mem
      have hv₂_good : IsGoodVertex D δ A B C D_part v₂ := hBad_spec v₂ hv₂_good_not
      obtain ⟨hv₂_props, _, _, _⟩ := hv₂_good
      obtain ⟨_, _, _, hv₂_inD⟩ := hv₂_props hv₂A
      let W_r₂ : Finset V := W_r₁ ∪ {v₂}
      have hWr₂_card : (#W_r₂ : ℝ) ≤ 27 := by
        have h1 : #W_r₂ ≤ #W_r₁ + #({v₂} : Finset V) := card_union_le _ _
        have h2 : (#W_r₁ : ℝ) + 1 ≤ 27 := by linarith only [hWr₁_card]
        have h1r : (#W_r₂ : ℝ) ≤ (#W_r₁ : ℝ) + 1 := by
          have : #W_r₂ ≤ #W_r₁ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₃, hv₃_mem, hv₃_good_not, hv₃_not_Wr₂⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_r₂) hv₂_inD
          (by rw [hn_eq]
              linarith only [hv₂_inD, hD_lb, hBad_card, hWr₂_card, hδn_le, hn_big])
      obtain ⟨hv₃D, hv₃_v₂⟩ := mem_inNeighborsIn_iff.mp hv₃_mem
      have hv₃_good : IsGoodVertex D δ A B C D_part v₃ := hBad_spec v₃ hv₃_good_not
      have hv₁_ne_v : v₁ ≠ v := fun h ↦ hv₁_not_Wr (mem_union_right _ (by simp [h]))
      have hv₂_ne_v : v₂ ≠ v :=
        fun h ↦ hv₂_not_Wr₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hv₂_not_Wr₁ (mem_union_right _ (by simp [h]))
      have hv₃_ne_v : v₃ ≠ v :=
        fun h ↦ hv₃_not_Wr₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
      have hv₃_ne_v₁ : v₃ ≠ v₁ :=
        fun h ↦ hv₃_not_Wr₂ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₃_ne_v₂ : v₃ ≠ v₂ := fun h ↦ hv₃_not_Wr₂ (mem_union_right _ (by simp [h]))
      have hv_not_WP₂ : v ∉ W ∪ univ.image P₂ := by
        rw [mem_union, not_or]
        refine ⟨hvW, fun hv_img ↦ ?_⟩
        exact disjoint_left.mp hP₂_disj hv_img (mem_union_right _ (mem_singleton_self v))
      have hv₁_not_WP₂ : v₁ ∉ W ∪ univ.image P₂ := fun h ↦ hv₁_not_Wr (mem_union_left _ h)
      have hv₂_not_WP₂ : v₂ ∉ W ∪ univ.image P₂ :=
        fun h ↦ hv₂_not_Wr₁ (mem_union_left _ (mem_union_left _ h))
      have hv₃_not_WP₂ : v₃ ∉ W ∪ univ.image P₂ :=
        fun h ↦ hv₃_not_Wr₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      refine ⟨3, ![v₃, v₂, v₁, v], ⟨1, rfl⟩, le_rfl,
        injective_vec4 hv₃_ne_v₂ hv₃_ne_v₁ hv₃_ne_v hv₂_ne_v₁ hv₂_ne_v hv₁_ne_v,
        ?_, ⟨hv₃D, hv₃_good⟩, hv₃_good_not, rfl, ?_⟩
      · intro i
        fin_cases i
        · simpa using hv₃_v₂
        · simpa using hv₁_v₂
        · simpa using hv₁_v
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        fin_cases i
        · exact hv₃_not_WP₂ hx2
        · exact hv₂_not_WP₂ hx2
        · exact hv₁_not_WP₂ hx2
        · exact hv_not_WP₂ hx2
  -- Step 3: Concatenate `P₁` and `P₂` across `u → v`
  obtain ⟨hk_odd, hP_prop, hP0, hPlast, himg⟩ :=
    joinOddEndGoodPaths hk₁_odd hk₂_odd (by omega) hP₁_inj hP₁_step hP₁_start hP₁_end
      hP₂_inj hP₂_step hP₂_last hP₂_start hP₂_end huv
      (disjoint_of_subset_right subset_union_right hP₁_disj)
  let P : Fin (k₁ + k₂ + 1 + 1) → V := fun i ↦
    if h : i.val ≤ k₁ then P₁ ⟨i.val, Nat.lt_succ_of_le h⟩
    else P₂ ⟨i.val - (k₁ + 1), by omega⟩
  refine ⟨k₁ + k₂ + 1, P, hk_odd, hP_prop, ?_, ?_, ?_⟩
  · have h0 : P 0 = P₁ 0 := hP0
    rwa [h0]
  · have hlast : P (Fin.last (k₁ + k₂ + 1)) = P₂ (Fin.last k₂) := hPlast
    rwa [hlast]
  · rw [show univ.image P = univ.image P₁ ∪ univ.image P₂ from himg, disjoint_union_left]
    exact ⟨disjoint_of_subset_right subset_union_left hP₁_disj,
      disjoint_of_subset_right subset_union_left hP₂_disj⟩

lemma isGoodVertex_mono_delta {V : Type*} [Fintype V] {D : Digraph V} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) {A B C D_part : Finset V} {v : V}
    (hv : IsGoodVertex D δ₁ A B C D_part v) :
    IsGoodVertex D δ₂ A B C D_part v := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hδn : δ₁ * n ≤ δ₂ * n := mul_le_mul_of_nonneg_right hδ hn
  obtain ⟨hA, hB, hC, hD⟩ := hv
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun hc ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hA ha
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := hB hb
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC hc
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hD hd
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Monotonicity of `IsDProperPath` in the goodness tolerance `δ`. -/
theorem IsDProperPath.mono_delta {V : Type*} [Fintype V] {D : Digraph V} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) {A B C D_part : Finset V} {k : ℕ} {P : Fin (k + 1) → V}
    (hP : IsDProperPath D δ₁ A B C D_part k P) :
    IsDProperPath D δ₂ A B C D_part k P where
  injective := hP.injective
  one_le_k := hP.one_le_k
  order_le_ten := hP.order_le_ten
  step_adj := hP.step_adj
  last_forward := hP.last_forward
  start_good := ⟨hP.start_good.1, isGoodVertex_mono_delta hδ hP.start_good.2⟩
  end_good := ⟨hP.end_good.1, isGoodVertex_mono_delta hδ hP.end_good.2⟩


end ProperPathsCore

end Papers.arxiv_2511_11302
