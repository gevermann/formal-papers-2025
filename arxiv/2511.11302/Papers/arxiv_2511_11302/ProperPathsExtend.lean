module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junqing Cai, Guanghui Wang, Yun Wang,
   Zhiwei Zhang, "Ore-type condition for antidirected Hamilton cycles in oriented graphs",
   arXiv:2511.11302 (v2), https://arxiv.org/abs/2511.11302. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11302.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2511_11302.Prep
import Papers.arxiv_2511_11302.ProperPathsCore

/-!
# Bad-Vertex Reassignment and Backward Special-Arc Extensions

Acceptability-based bad-vertex reassignment, backward special-arc extensions, and the symmetric
extension context used in Lemma 4.5 of *Ore-type condition for
antidirected Hamilton cycles in oriented graphs* (`arXiv:2511.11302`).

## Main declarations

- `Papers.arxiv_2511_11302.exists_reassign_tag`
- `Papers.arxiv_2511_11302.extend_backward_specialArc`
- `Papers.arxiv_2511_11302.ReassignedPartition`

## Source correspondence

- `arXiv:2511.11302`
  `Ore-type_condition_for_antidirected_Hamilton_cycles_in_oriented_graphs.tex`:
  - Section 4: bad-vertex reassignment and
    backward special-arc extension.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2511_11302

section ProperPathsExtend

private lemma injective_vec3 {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, absurd hij hab, absurd hij hac,
    absurd hij.symm hab, rfl, absurd hij hbc,
    absurd hij.symm hac, absurd hij.symm hbc, rfl]

private lemma injective_vec5 {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    Function.Injective ![a, b, c, d, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij
  exacts [rfl, absurd hij hab, absurd hij hac, absurd hij had, absurd hij hae,
    absurd hij.symm hab, rfl, absurd hij hbc, absurd hij hbd, absurd hij hbe,
    absurd hij.symm hac, absurd hij.symm hbc, rfl, absurd hij hcd, absurd hij hce,
    absurd hij.symm had, absurd hij.symm hbd, absurd hij.symm hcd, rfl, absurd hij hde,
    absurd hij.symm hae, absurd hij.symm hbe, absurd hij.symm hce, absurd hij.symm hde, rfl]

lemma exists_reassign_tag {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented)
    (hn : 100000 ≤ Fintype.card V)
    (hore : (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ))
    {A₀ B₀ C₀ D₀ : Finset V} (hP₀ : IsPartition4 A₀ B₀ C₀ D₀) (v : V) :
    (IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v) ∨
    (IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v) ∨
    (IsAcceptable D (B₀ ∪ C₀) (C₀ ∪ D₀) v) ∨
    (IsAcceptable D (B₀ ∪ C₀) (A₀ ∪ B₀) v) := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_big : (100000 : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hsemideg : n / 6 ≤ (D.minSemidegree : ℝ) := by
    have h1 := minSemidegree_ge_of_oreSum (γ := 1 / 6) hD (by linarith only [hore])
    linarith only [h1]
  have hout_ge : n / 6 ≤ (D.outDegree v : ℝ) :=
    hsemideg.trans (Nat.cast_le.mpr (D.minSemidegree_le_outDegree v))
  have hin_ge : n / 6 ≤ (D.inDegree v : ℝ) :=
    hsemideg.trans (Nat.cast_le.mpr (D.minSemidegree_le_inDegree v))
  have hin_split : (D.inDegree v : ℝ) =
      (inDegreeIn D v (A₀ ∪ D₀) : ℝ) + (inDegreeIn D v (B₀ ∪ C₀) : ℝ) := by
    have huniv : (A₀ ∪ D₀) ∪ (B₀ ∪ C₀) = univ := by
      rw [← hP₀.union_eq]; ext x; simp only [mem_union]; tauto
    have hdisj : Disjoint (A₀ ∪ D₀) (B₀ ∪ C₀) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP₀.disj_AB, hP₀.disj_AC⟩,
        disjoint_union_right.mpr ⟨hP₀.disj_BD.symm, hP₀.disj_CD.symm⟩⟩
    have h1 : D.inDegree v = inDegreeIn D v (A₀ ∪ D₀) + inDegreeIn D v (B₀ ∪ C₀) := by
      rw [← inDegreeIn_univ, ← huniv, inDegreeIn_union_of_disjoint D v hdisj]
    exact_mod_cast h1
  have hout_split : (D.outDegree v : ℝ) =
      (outDegreeIn D v (A₀ ∪ B₀) : ℝ) + (outDegreeIn D v (C₀ ∪ D₀) : ℝ) := by
    have huniv : (A₀ ∪ B₀) ∪ (C₀ ∪ D₀) = univ := by
      rw [← hP₀.union_eq]; ext x; simp only [mem_union]; tauto
    have hdisj : Disjoint (A₀ ∪ B₀) (C₀ ∪ D₀) :=
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hP₀.disj_AC, hP₀.disj_AD⟩,
        disjoint_union_right.mpr ⟨hP₀.disj_BC, hP₀.disj_BD⟩⟩
    have h1 : D.outDegree v = outDegreeIn D v (A₀ ∪ B₀) + outDegreeIn D v (C₀ ∪ D₀) := by
      rw [← outDegreeIn_univ, ← huniv, outDegreeIn_union_of_disjoint D v hdisj]
    exact_mod_cast h1
  by_cases hin1 : n / 100 ≤ (inDegreeIn D v (A₀ ∪ D₀) : ℝ)
  · by_cases hout1 : n / 100 ≤ (outDegreeIn D v (A₀ ∪ B₀) : ℝ)
    · exact Or.inl ⟨hin1, hout1⟩
    · exact Or.inr (Or.inl ⟨hin1, by linarith only [hout_ge, hout_split, hout1, hn_big]⟩)
  · have hin2 : n / 100 ≤ (inDegreeIn D v (B₀ ∪ C₀) : ℝ) := by
      linarith only [hin_ge, hin_split, hin1, hn_big]
    by_cases hout2 : n / 100 ≤ (outDegreeIn D v (C₀ ∪ D₀) : ℝ)
    · exact Or.inr (Or.inr (Or.inl ⟨hin2, hout2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hin2, by linarith only [hout_ge, hout_split, hout2, hn_big]⟩))

lemma joinEvenEndGoodPaths {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {δ : ℝ} {A B C D_part : Finset V} {u v : V}
    {m₁ m₂ : ℕ} (hm₁_even : Even m₁) (hm₂_even : Even m₂) (hm₂_pos : 2 ≤ m₂)
    (hlen : m₁ + m₂ + 2 ≤ 10)
    {L : Fin (m₁ + 1) → V} {R : Fin (m₂ + 1) → V}
    (hL_inj : Function.Injective L)
    (hL_step : ∀ i : Fin m₁,
      if Even i.val then D.Adj (L i.castSucc) (L i.succ)
      else D.Adj (L i.succ) (L i.castSucc))
    (hL_start : L 0 ∈ D_part ∧ IsGoodVertex D δ A B C D_part (L 0))
    (hL_end : L (Fin.last m₁) = u)
    (hR_inj : Function.Injective R)
    (hR_step : ∀ j : Fin m₂,
      if Even j.val then D.Adj (R j.succ) (R j.castSucc)
      else D.Adj (R j.castSucc) (R j.succ))
    (hR_start : R 0 = v)
    (hR_end : R (Fin.last m₂) ∈ D_part ∧ IsGoodVertex D δ A B C D_part (R (Fin.last m₂)))
    (huv : D.Adj u v)
    (hdisj : Disjoint (univ.image L) (univ.image R)) :
    let k := m₁ + m₂ + 1
    let P : Fin (k + 1) → V := fun i ↦
      if h : i.val ≤ m₁ then L ⟨i.val, Nat.lt_succ_of_le h⟩
      else R ⟨i.val - (m₁ + 1), by omega⟩
    Odd k ∧ IsDProperPath D δ A B C D_part k P ∧
      P 0 = L 0 ∧ P (Fin.last k) = R (Fin.last m₂) ∧
      univ.image P = univ.image L ∪ univ.image R := by
  intro k P
  have hk_odd : Odd k := by
    rcases hm₁_even with ⟨a, rfl⟩; rcases hm₂_even with ⟨b, rfl⟩
    exact ⟨a + b, by dsimp [k]; omega⟩
  have himg : univ.image P = univ.image L ∪ univ.image R := by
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
      · refine ⟨⟨m₁ + 1 + j.val, by omega⟩, ?_⟩
        have hnot : ¬ (m₁ + 1 + j.val ≤ m₁) := by omega
        simp [hnot]
  have hP0 : P 0 = L 0 := by
    have h1 : (0 : ℕ) ≤ m₁ := Nat.zero_le m₁
    simp only [P, h1, Fin.val_zero, ↓reduceDIte]
    rfl
  have hPlast : P (Fin.last k) = R (Fin.last m₂) := by
    have h1 : ¬ (k ≤ m₁) := by dsimp [k]; omega
    simp only [P, h1, Fin.val_last, ↓reduceDIte]
    have hidx : (⟨k - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by
      ext; simp [k]
    rw [hidx]
  refine ⟨hk_odd, ?_, hP0, hPlast, himg⟩
  refine
    { injective := fun i j hij ↦ by
        dsimp [P] at hij
        split_ifs at hij with hi hj hj
        · have h1 := congrArg Fin.val (hL_inj hij)
          dsimp at h1
          exact Fin.ext h1
        · exfalso
          exact disjoint_left.mp hdisj
            (mem_image_of_mem L (mem_univ _)) (hij ▸ mem_image_of_mem R (mem_univ _))
        · exfalso
          exact disjoint_left.mp hdisj
            (hij ▸ mem_image_of_mem L (mem_univ _)) (mem_image_of_mem R (mem_univ _))
        · have h1 := congrArg Fin.val (hR_inj hij)
          dsimp at h1
          exact Fin.ext (by omega)
      one_le_k := by dsimp [k]; omega
      order_le_ten := by dsimp [k]; omega
      step_adj := fun i ↦ by
        by_cases hlt : i.val < m₁
        · have h1 : i.val ≤ m₁ := hlt.le
          have h2 : i.val + 1 ≤ m₁ := hlt
          have hstep := hL_step ⟨i.val, hlt⟩
          by_cases hev : Even i.val <;>
            · simp only [hev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              exact hstep
        · by_cases heq : i.val = m₁
          · have hev : Even i.val := by rw [heq]; exact hm₁_even
            have h1 : i.val ≤ m₁ := le_of_eq heq
            have h2 : ¬ (i.val + 1 ≤ m₁) := by omega
            simp only [hev, ↓reduceIte]
            simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
            have hidx1 : (⟨i.val, Nat.lt_succ_of_le h1⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
              ext; simp [heq]
            have hidx2 : (⟨i.val + 1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = 0 := by
              ext; simp [heq]
            rw [hidx1, hidx2, hL_end, hR_start]; exact huv
          · have hgt : m₁ + 1 ≤ i.val := by omega
            have h1 : ¬ (i.val ≤ m₁) := by omega
            have h2 : ¬ (i.val + 1 ≤ m₁) := by omega
            let j : Fin m₂ := ⟨i.val - (m₁ + 1), by dsimp [k] at *; omega⟩
            have hpar : Even i.val ↔ ¬ Even j.val := by
              rcases hm₁_even with ⟨a, rfl⟩
              dsimp [j]; constructor
              · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
              · intro hodd
                rcases Nat.not_even_iff_odd.mp hodd with ⟨s, hs⟩
                refine ⟨a + s + 1, ?_⟩; omega
            have hc1 : (⟨i.val - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = j.castSucc := Fin.ext rfl
            have hc2 : (⟨i.val + 1 - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = j.succ :=
              Fin.ext (by dsimp [j]; omega)
            have hstep := hR_step j
            by_cases hev : Even i.val
            · have hj_odd : ¬ Even j.val := hpar.mp hev
              simp only [hev, hj_odd, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
            · have hj_ev : Even j.val := not_not.mp (fun h ↦ hev (hpar.mpr h))
              simp only [hev, hj_ev, ↓reduceIte] at hstep ⊢
              simp only [P, h1, h2, Fin.val_castSucc, Fin.val_succ, ↓reduceDIte]
              rw [hc1, hc2]; exact hstep
      last_forward := by
        have h1 : ¬ (k - 1 ≤ m₁) := by dsimp [k]; omega
        have h2 : ¬ (k ≤ m₁) := by dsimp [k]; omega
        simp only [P, h1, h2, Fin.val_last, ↓reduceDIte]
        let j : Fin m₂ := ⟨m₂ - 1, by omega⟩
        have hj_odd : ¬ Even j.val := by
          rcases hm₂_even with ⟨b, rfl⟩
          intro ⟨s, hs⟩; dsimp [j] at hs; omega
        have hstep := hR_step j
        simp only [hj_odd, ↓reduceIte] at hstep
        have hidx1 : (⟨k - 1 - (m₁ + 1), by omega⟩ :
            Fin (m₂ + 1)) = j.castSucc := by
          ext; dsimp [k, j]; omega
        have hidx2 : (⟨k - (m₁ + 1), by omega⟩ : Fin (m₂ + 1)) = j.succ := by
          ext; simp [k, j]; omega
        rw [hidx1, hidx2]; exact hstep
      start_good := hP0 ▸ hL_start
      end_good := hPlast ▸ hR_end }

lemma extend_backward_specialArc {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsOriented) {δ : ℝ} (hδ_4M : δ ≤ 1 / 4000000)
    (hn : 100000 ≤ Fintype.card V)
    {A B C D_part : Finset V}
    (hC_lb : (Fintype.card V : ℝ) / 5 ≤ (#C : ℝ))
    (hD_lb : (Fintype.card V : ℝ) / 5 ≤ (#D_part : ℝ))
    (hu₁_inAD : ∀ u₁ ∈ B, (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D u₁ (A ∪ D_part) : ℝ))
    {Bad : Finset V} (hBad_spec : ∀ v : V, v ∉ Bad → IsGoodVertex D δ A B C D_part v)
    (hBad_card : (#Bad : ℝ) ≤ δ * (Fintype.card V : ℝ))
    {u v : V} (huv : D.Adj u v)
    (hu_out : (Fintype.card V : ℝ) / 150 ≤ (outDegreeIn D u (A ∪ B) : ℝ))
    (hv_in : (Fintype.card V : ℝ) / 150 ≤ (inDegreeIn D v (B ∪ C) : ℝ))
    {W : Finset V} (hW : #W ≤ 20) (huW : u ∉ W) (hvW : v ∉ W) :
    ∃ (k : ℕ) (P : Fin (k + 1) → V),
      Odd k ∧ IsDProperPath D δ A B C D_part k P ∧
      P 0 ∉ Bad ∧ P (Fin.last k) ∉ Bad ∧ Disjoint (univ.image P) W := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_eq : (Fintype.card V : ℝ) = n := rfl
  rw [hn_eq] at hC_lb hD_lb hBad_card hu_out hv_in hu₁_inAD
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
  -- Step 1: Build left path `L` of even length `m₁ ∈ {2, 4}` from `δ`-good `∈ D_part` to `u`
  let W₀ : Finset V := W ∪ {u, v}
  have hW₀_card : (#W₀ : ℝ) ≤ 22 := by
    have h1 : #W₀ ≤ #W + #({u, v} : Finset V) := card_union_le _ _
    have h2 : #({u, v} : Finset V) ≤ 2 := card_insert_le u {v}
    have h3 : #W₀ ≤ 22 := by omega
    exact_mod_cast h3
  obtain ⟨u₁, hu₁_mem, hu₁_good_not, hu₁_not_W₀⟩ :=
    exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₀) hu_out
      (by linarith only [hBad_card, hW₀_card, hδn_le, hn_big])
  obtain ⟨hu₁_AB, hu_u₁⟩ := mem_outNeighborsIn_iff.mp hu₁_mem
  have hu₁_good : IsGoodVertex D δ A B C D_part u₁ := hBad_spec u₁ hu₁_good_not
  have hu₁_ne_u : u₁ ≠ u := fun h ↦ hu₁_not_W₀ (mem_union_right _ (by simp [h]))
  have hu₁_ne_v : u₁ ≠ v := fun h ↦ hu₁_not_W₀ (mem_union_right _ (by simp [h]))
  obtain ⟨m₁, L, hm₁_even, hm₁_le4, hL_inj, hL_step, hL_start, hL_start_notBad,
      hL_end, hL_disj⟩ :
      ∃ (m₁ : ℕ) (L : Fin (m₁ + 1) → V),
        Even m₁ ∧ m₁ ≤ 4 ∧ Function.Injective L ∧
        (∀ i : Fin m₁,
          if Even i.val then D.Adj (L i.castSucc) (L i.succ)
          else D.Adj (L i.succ) (L i.castSucc)) ∧
        (L 0 ∈ D_part ∧ IsGoodVertex D δ A B C D_part (L 0)) ∧
        L 0 ∉ Bad ∧
        L (Fin.last m₁) = u ∧
        Disjoint (univ.image L) (W ∪ {v}) := by
    by_cases hu₁A : u₁ ∈ A
    · obtain ⟨hu₁_props, _, _, _⟩ := hu₁_good
      obtain ⟨_, _, _, hu₁_inD⟩ := hu₁_props hu₁A
      let W₁ : Finset V := W₀ ∪ {u₁}
      have hW₁_card : (#W₁ : ℝ) ≤ 23 := by
        have h1 : #W₁ ≤ #W₀ + #({u₁} : Finset V) := card_union_le _ _
        have h2 : (#W₀ : ℝ) + 1 ≤ 23 := by linarith only [hW₀_card]
        have h1r : (#W₁ : ℝ) ≤ (#W₀ : ℝ) + 1 := by
          have : #W₁ ≤ #W₀ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨u₂, hu₂_mem, hu₂_good_not, hu₂_not_W₁⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₁) hu₁_inD
          (by rw [hn_eq]
              linarith only [hD_lb, hBad_card, hW₁_card, hδn_le, hn_big])
      obtain ⟨hu₂D, hu₂_u₁⟩ := mem_inNeighborsIn_iff.mp hu₂_mem
      have hu₂_good : IsGoodVertex D δ A B C D_part u₂ := hBad_spec u₂ hu₂_good_not
      have hu₂_ne_u : u₂ ≠ u :=
        fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hu₂_ne_v : u₂ ≠ v :=
        fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hu₂_ne_u₁ : u₂ ≠ u₁ := fun h ↦ hu₂_not_W₁ (mem_union_right _ (by simp [h]))
      refine ⟨2, ![u₂, u₁, u], even_two, by omega,
        injective_vec3 hu₂_ne_u₁ hu₂_ne_u hu₁_ne_u, ?_, ⟨hu₂D, hu₂_good⟩,
        hu₂_good_not, rfl, ?_⟩
      · intro i
        fin_cases i
        · simpa using hu₂_u₁
        · simpa using hu_u₁
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        have hu₁W : u₁ ∉ W := fun h ↦ hu₁_not_W₀ (mem_union_left _ h)
        have hu₂W : u₂ ∉ W := fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_left _ h))
        simp only [mem_union, mem_singleton] at hx2
        fin_cases i
        · rcases hx2 with h | h <;> [exact hu₂W h; exact hu₂_ne_v h]
        · rcases hx2 with h | h <;> [exact hu₁W h; exact hu₁_ne_v h]
        · rcases hx2 with h | h <;> [exact huW h; exact huv_ne h]
    · have hu₁B : u₁ ∈ B := by
        rcases mem_union.mp hu₁_AB with h | h
        · exact (hu₁A h).elim
        · exact h
      have hu₁_in_AD := hu₁_inAD u₁ hu₁B
      have hu₁_split : n / 150 ≤ (inDegreeIn D u₁ D_part : ℝ) + (inDegreeIn D u₁ A : ℝ) := by
        have hsub : inNeighborsIn D u₁ (A ∪ D_part) ⊆
            inNeighborsIn D u₁ D_part ∪ inNeighborsIn D u₁ A := by
          intro w hw
          rw [mem_inNeighborsIn_iff, mem_union] at hw
          rw [mem_union, mem_inNeighborsIn_iff, mem_inNeighborsIn_iff]
          tauto
        have h1 : inDegreeIn D u₁ (A ∪ D_part) ≤ inDegreeIn D u₁ D_part + inDegreeIn D u₁ A :=
          (card_le_card hsub).trans (card_union_le _ _)
        have h1r : (inDegreeIn D u₁ (A ∪ D_part) : ℝ) ≤
            (inDegreeIn D u₁ D_part : ℝ) + (inDegreeIn D u₁ A : ℝ) := by exact_mod_cast h1
        linarith only [hu₁_in_AD, h1r]
      let W₁ : Finset V := W₀ ∪ {u₁}
      have hW₁_card : (#W₁ : ℝ) ≤ 23 := by
        have h1 : #W₁ ≤ #W₀ + #({u₁} : Finset V) := card_union_le _ _
        have h2 : (#W₀ : ℝ) + 1 ≤ 23 := by linarith only [hW₀_card]
        have h1r : (#W₁ : ℝ) ≤ (#W₀ : ℝ) + 1 := by
          have : #W₁ ≤ #W₀ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      by_cases hu₁D : n / 300 ≤ (inDegreeIn D u₁ D_part : ℝ)
      · obtain ⟨u₂, hu₂_mem, hu₂_good_not, hu₂_not_W₁⟩ :=
          exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₁) hu₁D
            (by linarith only [hBad_card, hW₁_card, hδn_le, hn_big])
        obtain ⟨hu₂D, hu₂_u₁⟩ := mem_inNeighborsIn_iff.mp hu₂_mem
        have hu₂_good : IsGoodVertex D δ A B C D_part u₂ := hBad_spec u₂ hu₂_good_not
        have hu₂_ne_u : u₂ ≠ u :=
          fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
        have hu₂_ne_v : u₂ ≠ v :=
          fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
        have hu₂_ne_u₁ : u₂ ≠ u₁ := fun h ↦ hu₂_not_W₁ (mem_union_right _ (by simp [h]))
        refine ⟨2, ![u₂, u₁, u], even_two, by omega,
          injective_vec3 hu₂_ne_u₁ hu₂_ne_u hu₁_ne_u, ?_, ⟨hu₂D, hu₂_good⟩,
          hu₂_good_not, rfl, ?_⟩
        · intro i
          fin_cases i
          · simpa using hu₂_u₁
          · simpa using hu_u₁
        · rw [disjoint_left]; intro x hx1 hx2
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
          have hu₁W : u₁ ∉ W := fun h ↦ hu₁_not_W₀ (mem_union_left _ h)
          have hu₂W : u₂ ∉ W := fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_left _ h))
          simp only [mem_union, mem_singleton] at hx2
          fin_cases i
          · rcases hx2 with h | h <;> [exact hu₂W h; exact hu₂_ne_v h]
          · rcases hx2 with h | h <;> [exact hu₁W h; exact hu₁_ne_v h]
          · rcases hx2 with h | h <;> [exact huW h; exact huv_ne h]
      · push Not at hu₁D
        have hu₁A_deg : n / 300 ≤ (inDegreeIn D u₁ A : ℝ) := by linarith only [hu₁_split, hu₁D]
        have hA_lb : n / 300 ≤ (#A : ℝ) := by
          have h1 : (inDegreeIn D u₁ A : ℝ) ≤ (#A : ℝ) :=
            Nat.cast_le.mpr (inDegreeIn_le_card D u₁ A)
          linarith only [hu₁A_deg, h1]
        obtain ⟨u₂, hu₂_mem, hu₂_good_not, hu₂_not_W₁⟩ :=
          exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₁) hu₁A_deg
            (by linarith only [hBad_card, hW₁_card, hδn_le, hn_big])
        obtain ⟨hu₂A, hu₂_u₁⟩ := mem_inNeighborsIn_iff.mp hu₂_mem
        have hu₂_good : IsGoodVertex D δ A B C D_part u₂ := hBad_spec u₂ hu₂_good_not
        obtain ⟨hu₂_props, _, _, _⟩ := hu₂_good
        obtain ⟨hu₂_outA, _, _, _⟩ := hu₂_props hu₂A
        let W₂ : Finset V := W₁ ∪ {u₂}
        have hW₂_card : (#W₂ : ℝ) ≤ 24 := by
          have h1 : #W₂ ≤ #W₁ + #({u₂} : Finset V) := card_union_le _ _
          have h2 : (#W₁ : ℝ) + 1 ≤ 24 := by linarith only [hW₁_card]
          have h1r : (#W₂ : ℝ) ≤ (#W₁ : ℝ) + 1 := by
            have : #W₂ ≤ #W₁ + 1 := by simpa using h1
            exact_mod_cast this
          linarith only [h1r, h2]
        obtain ⟨u₃, hu₃_mem, hu₃_good_not, hu₃_not_W₂⟩ :=
          exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₂) hu₂_outA
            (by rw [hn_eq]
                linarith only [hu₂_outA, hA_lb, hBad_card, hW₂_card, hδn_4M, hn_big])
        obtain ⟨hu₃A, hu₂_u₃⟩ := mem_outNeighborsIn_iff.mp hu₃_mem
        have hu₃_good : IsGoodVertex D δ A B C D_part u₃ := hBad_spec u₃ hu₃_good_not
        obtain ⟨hu₃_props, _, _, _⟩ := hu₃_good
        obtain ⟨_, _, _, hu₃_inD⟩ := hu₃_props hu₃A
        let W₃ : Finset V := W₂ ∪ {u₃}
        have hW₃_card : (#W₃ : ℝ) ≤ 25 := by
          have h1 : #W₃ ≤ #W₂ + #({u₃} : Finset V) := card_union_le _ _
          have h2 : (#W₂ : ℝ) + 1 ≤ 25 := by linarith only [hW₂_card]
          have h1r : (#W₃ : ℝ) ≤ (#W₂ : ℝ) + 1 := by
            have : #W₃ ≤ #W₂ + 1 := by simpa using h1
            exact_mod_cast this
          linarith only [h1r, h2]
        obtain ⟨u₄, hu₄_mem, hu₄_good_not, hu₄_not_W₃⟩ :=
          exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W₃) hu₃_inD
            (by rw [hn_eq]
                linarith only [hD_lb, hBad_card, hW₃_card, hδn_le, hn_big])
        obtain ⟨hu₄D, hu₄_u₃⟩ := mem_inNeighborsIn_iff.mp hu₄_mem
        have hu₄_good : IsGoodVertex D δ A B C D_part u₄ := hBad_spec u₄ hu₄_good_not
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
        have hu₄_ne_u : u₄ ≠ u := fun h ↦ hu₄_not_W₃ (mem_union_left _
          (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h])))))
        have hu₄_ne_v : u₄ ≠ v := fun h ↦ hu₄_not_W₃ (mem_union_left _
          (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h])))))
        have hu₄_ne_u₁ : u₄ ≠ u₁ :=
          fun h ↦ hu₄_not_W₃ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
        have hu₄_ne_u₂ : u₄ ≠ u₂ :=
          fun h ↦ hu₄_not_W₃ (mem_union_left _ (mem_union_right _ (by simp [h])))
        have hu₄_ne_u₃ : u₄ ≠ u₃ := fun h ↦ hu₄_not_W₃ (mem_union_right _ (by simp [h]))
        refine ⟨4, ![u₄, u₃, u₂, u₁, u], ⟨2, rfl⟩, le_rfl,
          injective_vec5 hu₄_ne_u₃ hu₄_ne_u₂ hu₄_ne_u₁ hu₄_ne_u
            hu₃_ne_u₂ hu₃_ne_u₁ hu₃_ne_u hu₂_ne_u₁ hu₂_ne_u hu₁_ne_u,
          ?_, ⟨hu₄D, hu₄_good⟩, hu₄_good_not, rfl, ?_⟩
        · intro i
          fin_cases i
          · simpa using hu₄_u₃
          · simpa using hu₂_u₃
          · simpa using hu₂_u₁
          · simpa [show ¬ Even 3 by decide] using hu_u₁
        · rw [disjoint_left]; intro x hx1 hx2
          obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
          have hu₁W : u₁ ∉ W := fun h ↦ hu₁_not_W₀ (mem_union_left _ h)
          have hu₂W : u₂ ∉ W := fun h ↦ hu₂_not_W₁ (mem_union_left _ (mem_union_left _ h))
          have hu₃W : u₃ ∉ W :=
            fun h ↦ hu₃_not_W₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
          have hu₄W : u₄ ∉ W := fun h ↦
            hu₄_not_W₃ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
          simp only [mem_union, mem_singleton] at hx2
          fin_cases i
          · rcases hx2 with h | h <;> [exact hu₄W h; exact hu₄_ne_v h]
          · rcases hx2 with h | h <;> [exact hu₃W h; exact hu₃_ne_v h]
          · rcases hx2 with h | h <;> [exact hu₂W h; exact hu₂_ne_v h]
          · rcases hx2 with h | h <;> [exact hu₁W h; exact hu₁_ne_v h]
          · rcases hx2 with h | h <;> [exact huW h; exact huv_ne h]
  -- Step 2: Build right path `R` of even length `m₂ ∈ {2, 4}` from `v` to `δ`-good `∈ D_part`
  let W_l : Finset V := W ∪ univ.image L ∪ {v}
  have hL_img_card : #(univ.image L) ≤ 5 := by
    calc #(univ.image L) ≤ #(univ : Finset (Fin (m₁ + 1))) := card_image_le
      _ = m₁ + 1 := card_fin _
      _ ≤ 5 := by omega
  have hWl_card : (#W_l : ℝ) ≤ 26 := by
    have h1 : #W_l ≤ #W + #(univ.image L) + #({v} : Finset V) :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h2 : #W_l ≤ 26 := by simp at h1; omega
    exact_mod_cast h2
  obtain ⟨v₁, hv₁_mem, hv₁_good_not, hv₁_not_Wl⟩ :=
    exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_l) hv_in
      (by linarith only [hBad_card, hWl_card, hδn_le, hn_big])
  obtain ⟨hv₁_BC, hv₁_v⟩ := mem_inNeighborsIn_iff.mp hv₁_mem
  have hv₁_good : IsGoodVertex D δ A B C D_part v₁ := hBad_spec v₁ hv₁_good_not
  have hv₁_ne_v : v₁ ≠ v := fun h ↦ hv₁_not_Wl (mem_union_right _ (by simp [h]))
  have hv_not_WL : v ∉ W ∪ univ.image L := by
    rw [mem_union, not_or]
    refine ⟨hvW, fun hv_img ↦ ?_⟩
    exact disjoint_left.mp hL_disj hv_img (mem_union_right _ (mem_singleton_self v))
  obtain ⟨m₂, R, hm₂_even, hm₂_pos, hm₂_le4, hR_inj, hR_step, hR_start,
      hR_end, hR_end_notBad, hR_disj⟩ :
      ∃ (m₂ : ℕ) (R : Fin (m₂ + 1) → V),
        Even m₂ ∧ 2 ≤ m₂ ∧ m₂ ≤ 4 ∧ Function.Injective R ∧
        (∀ j : Fin m₂,
          if Even j.val then D.Adj (R j.succ) (R j.castSucc)
          else D.Adj (R j.castSucc) (R j.succ)) ∧
        R 0 = v ∧
        (R (Fin.last m₂) ∈ D_part ∧ IsGoodVertex D δ A B C D_part (R (Fin.last m₂))) ∧
        R (Fin.last m₂) ∉ Bad ∧
        Disjoint (univ.image R) (W ∪ univ.image L) := by
    by_cases hv₁C : v₁ ∈ C
    · obtain ⟨_, _, hv₁_props, _⟩ := hv₁_good
      obtain ⟨_, _, hv₁_outD, _⟩ := hv₁_props hv₁C
      let W_l₁ : Finset V := W_l ∪ {v₁}
      have hWl₁_card : (#W_l₁ : ℝ) ≤ 27 := by
        have h1 : #W_l₁ ≤ #W_l + #({v₁} : Finset V) := card_union_le _ _
        have h2 : (#W_l : ℝ) + 1 ≤ 27 := by linarith only [hWl_card]
        have h1r : (#W_l₁ : ℝ) ≤ (#W_l : ℝ) + 1 := by
          have : #W_l₁ ≤ #W_l + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₂, hv₂_mem, hv₂_good_not, hv₂_not_Wl₁⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_l₁) hv₁_outD
          (by rw [hn_eq]
              linarith only [hD_lb, hBad_card, hWl₁_card, hδn_le, hn_big])
      obtain ⟨hv₂D, hv₁_v₂⟩ := mem_outNeighborsIn_iff.mp hv₂_mem
      have hv₂_good : IsGoodVertex D δ A B C D_part v₂ := hBad_spec v₂ hv₂_good_not
      have hv₂_ne_v : v₂ ≠ v :=
        fun h ↦ hv₂_not_Wl₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hv₂_not_Wl₁ (mem_union_right _ (by simp [h]))
      have hv₁_not_WL : v₁ ∉ W ∪ univ.image L := fun h ↦ hv₁_not_Wl (mem_union_left _ h)
      have hv₂_not_WL : v₂ ∉ W ∪ univ.image L :=
        fun h ↦ hv₂_not_Wl₁ (mem_union_left _ (mem_union_left _ h))
      refine ⟨2, ![v, v₁, v₂], even_two, le_rfl, by omega,
        injective_vec3 hv₁_ne_v.symm hv₂_ne_v.symm hv₂_ne_v₁.symm,
        ?_, rfl, ⟨hv₂D, hv₂_good⟩, hv₂_good_not, ?_⟩
      · intro j
        fin_cases j
        · simpa using hv₁_v
        · simpa using hv₁_v₂
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        fin_cases i
        · exact hv_not_WL hx2
        · exact hv₁_not_WL hx2
        · exact hv₂_not_WL hx2
    · have hv₁B : v₁ ∈ B := by
        rcases mem_union.mp hv₁_BC with h | h
        · exact h
        · exact (hv₁C h).elim
      obtain ⟨_, hv₁_props, _, _⟩ := hv₁_good
      obtain ⟨hv₁_outC, _⟩ := hv₁_props hv₁B
      let W_l₁ : Finset V := W_l ∪ {v₁}
      have hWl₁_card : (#W_l₁ : ℝ) ≤ 27 := by
        have h1 : #W_l₁ ≤ #W_l + #({v₁} : Finset V) := card_union_le _ _
        have h2 : (#W_l : ℝ) + 1 ≤ 27 := by linarith only [hWl_card]
        have h1r : (#W_l₁ : ℝ) ≤ (#W_l : ℝ) + 1 := by
          have : #W_l₁ ≤ #W_l + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₂, hv₂_mem, hv₂_good_not, hv₂_not_Wl₁⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_l₁) hv₁_outC
          (by rw [hn_eq]
              linarith only [hC_lb, hBad_card, hWl₁_card, hδn_le, hn_big])
      obtain ⟨hv₂C, hv₁_v₂⟩ := mem_outNeighborsIn_iff.mp hv₂_mem
      have hv₂_good : IsGoodVertex D δ A B C D_part v₂ := hBad_spec v₂ hv₂_good_not
      obtain ⟨_, _, hv₂_props, _⟩ := hv₂_good
      obtain ⟨_, hv₂_inC, _, _⟩ := hv₂_props hv₂C
      let W_l₂ : Finset V := W_l₁ ∪ {v₂}
      have hWl₂_card : (#W_l₂ : ℝ) ≤ 28 := by
        have h1 : #W_l₂ ≤ #W_l₁ + #({v₂} : Finset V) := card_union_le _ _
        have h2 : (#W_l₁ : ℝ) + 1 ≤ 28 := by linarith only [hWl₁_card]
        have h1r : (#W_l₂ : ℝ) ≤ (#W_l₁ : ℝ) + 1 := by
          have : #W_l₂ ≤ #W_l₁ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₃, hv₃_mem, hv₃_good_not, hv₃_not_Wl₂⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_l₂) hv₂_inC
          (by rw [hn_eq]
              linarith only [hC_lb, hBad_card, hWl₂_card, hδn_le, hn_big])
      obtain ⟨hv₃C, hv₃_v₂⟩ := mem_inNeighborsIn_iff.mp hv₃_mem
      have hv₃_good : IsGoodVertex D δ A B C D_part v₃ := hBad_spec v₃ hv₃_good_not
      obtain ⟨_, _, hv₃_props, _⟩ := hv₃_good
      obtain ⟨_, _, hv₃_outD, _⟩ := hv₃_props hv₃C
      let W_l₃ : Finset V := W_l₂ ∪ {v₃}
      have hWl₃_card : (#W_l₃ : ℝ) ≤ 29 := by
        have h1 : #W_l₃ ≤ #W_l₂ + #({v₃} : Finset V) := card_union_le _ _
        have h2 : (#W_l₂ : ℝ) + 1 ≤ 29 := by linarith only [hWl₂_card]
        have h1r : (#W_l₃ : ℝ) ≤ (#W_l₂ : ℝ) + 1 := by
          have : #W_l₃ ≤ #W_l₂ + 1 := by simpa using h1
          exact_mod_cast this
        linarith only [h1r, h2]
      obtain ⟨v₄, hv₄_mem, hv₄_good_not, hv₄_not_Wl₃⟩ :=
        exists_good_choice_of_deg_ge (Bad := Bad) (Forb := W_l₃) hv₃_outD
          (by rw [hn_eq]
              linarith only [hD_lb, hBad_card, hWl₃_card, hδn_le, hn_big])
      obtain ⟨hv₄D, hv₃_v₄⟩ := mem_outNeighborsIn_iff.mp hv₄_mem
      have hv₄_good : IsGoodVertex D δ A B C D_part v₄ := hBad_spec v₄ hv₄_good_not
      have hv₂_ne_v : v₂ ≠ v :=
        fun h ↦ hv₂_not_Wl₁ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₂_ne_v₁ : v₂ ≠ v₁ := fun h ↦ hv₂_not_Wl₁ (mem_union_right _ (by simp [h]))
      have hv₃_ne_v : v₃ ≠ v :=
        fun h ↦ hv₃_not_Wl₂ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
      have hv₃_ne_v₁ : v₃ ≠ v₁ :=
        fun h ↦ hv₃_not_Wl₂ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₃_ne_v₂ : v₃ ≠ v₂ := fun h ↦ hv₃_not_Wl₂ (mem_union_right _ (by simp [h]))
      have hv₄_ne_v : v₄ ≠ v := fun h ↦ hv₄_not_Wl₃ (mem_union_left _
        (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h])))))
      have hv₄_ne_v₁ : v₄ ≠ v₁ :=
        fun h ↦ hv₄_not_Wl₃ (mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [h]))))
      have hv₄_ne_v₂ : v₄ ≠ v₂ :=
        fun h ↦ hv₄_not_Wl₃ (mem_union_left _ (mem_union_right _ (by simp [h])))
      have hv₄_ne_v₃ : v₄ ≠ v₃ := fun h ↦ hv₄_not_Wl₃ (mem_union_right _ (by simp [h]))
      have hv₁_not_WL : v₁ ∉ W ∪ univ.image L := fun h ↦ hv₁_not_Wl (mem_union_left _ h)
      have hv₂_not_WL : v₂ ∉ W ∪ univ.image L :=
        fun h ↦ hv₂_not_Wl₁ (mem_union_left _ (mem_union_left _ h))
      have hv₃_not_WL : v₃ ∉ W ∪ univ.image L :=
        fun h ↦ hv₃_not_Wl₂ (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
      have hv₄_not_WL : v₄ ∉ W ∪ univ.image L := fun h ↦
        hv₄_not_Wl₃ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
      refine ⟨4, ![v, v₁, v₂, v₃, v₄], ⟨2, rfl⟩, by omega, le_rfl,
        injective_vec5 hv₁_ne_v.symm hv₂_ne_v.symm hv₃_ne_v.symm hv₄_ne_v.symm
          hv₂_ne_v₁.symm hv₃_ne_v₁.symm hv₄_ne_v₁.symm
          hv₃_ne_v₂.symm hv₄_ne_v₂.symm hv₄_ne_v₃.symm,
        ?_, rfl, ⟨hv₄D, hv₄_good⟩, hv₄_good_not, ?_⟩
      · intro j
        fin_cases j
        · simpa using hv₁_v
        · simpa using hv₁_v₂
        · simpa using hv₃_v₂
        · simpa [show ¬ Even 3 by decide] using hv₃_v₄
      · rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx1
        fin_cases i
        · exact hv_not_WL hx2
        · exact hv₁_not_WL hx2
        · exact hv₂_not_WL hx2
        · exact hv₃_not_WL hx2
        · exact hv₄_not_WL hx2
  -- Step 3: Concatenate `L` and `R` across `u → v`
  obtain ⟨hk_odd, hP_prop, hP0, hPlast, himg⟩ :=
    joinEvenEndGoodPaths hm₁_even hm₂_even hm₂_pos (by omega) hL_inj hL_step hL_start hL_end
      hR_inj hR_step hR_start hR_end huv
      (disjoint_of_subset_right subset_union_right hR_disj).symm
  let P : Fin (m₁ + m₂ + 1 + 1) → V := fun i ↦
    if h : i.val ≤ m₁ then L ⟨i.val, Nat.lt_succ_of_le h⟩
    else R ⟨i.val - (m₁ + 1), by omega⟩
  refine ⟨m₁ + m₂ + 1, P, hk_odd, hP_prop, ?_, ?_, ?_⟩
  · have h0 : P 0 = L 0 := hP0
    rwa [h0]
  · have hlast : P (Fin.last (m₁ + m₂ + 1)) = R (Fin.last m₂) := hPlast
    rwa [hlast]
  · rw [show univ.image P = univ.image L ∪ univ.image R from himg, disjoint_union_left]
    exact ⟨disjoint_of_subset_right subset_union_left hL_disj,
      disjoint_of_subset_right subset_union_left hR_disj⟩

/-- Partition obtained by reassigning all `δ₀`-bad vertices into `(A₁, B₁, C₁, D₁)` via
acceptability criteria while preserving `(A₀, B₀, C₀, D₀)` bounds. -/
structure ReassignedPartition {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K ε δ₀ δ₁ : ℝ)
    (A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V) : Prop where
  hK : 0 ≤ K
  hε0 : 0 < ε
  hδ₀_pos : 0 < δ₀
  hδ₁_pos : 0 < δ₁
  hδ₀_le_δ₁ : δ₀ ≤ δ₁
  hδ₁_le_1000 : δ₁ ≤ 1 / 1000
  hδ₁_le_4M : δ₁ ≤ 1 / 4000000
  h3δ₀_le_δ₁ : 3 * δ₀ ≤ δ₁
  hsq_le_δ₁ : ε ^ 2 + 2 * δ₀ ≤ (δ₁ / 2) ^ 2
  hKε : K * ε ≤ 1 / 100
  hD : D.IsOriented
  hn_100k : 100000 ≤ Fintype.card V
  hore : (3 * (Fintype.card V : ℝ) + 2) / 4 ≤ (oreSum D : ℝ)
  hP₀ : IsPartition4 A₀ B₀ C₀ D₀
  hAC₀_bounds :
    |((#A₀ : ℝ) + (#C₀ : ℝ)) - (Fintype.card V : ℝ) / 2| ≤ K * ε * (Fintype.card V : ℝ)
  hB₀_bounds :
    |(#B₀ : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  hD₀_bounds :
    |(#D₀ : ℝ) - (Fintype.card V : ℝ) / 4| ≤ K * ε * (Fintype.card V : ℝ)
  harc₀ :
    (D.arcCountBetween (A₀ ∪ D₀) (C₀ ∪ D₀) : ℝ) ≤ ε ^ 2 * (Fintype.card V : ℝ) ^ 2
  hBad₀_eq : ∀ v : V, v ∈ Bad₀ ↔ IsBadVertex D δ₀ A₀ B₀ C₀ D₀ v
  hBad₀_card : (#Bad₀ : ℝ) ≤ δ₀ * (Fintype.card V : ℝ)
  hP₁ : IsPartition4 A₁ B₁ C₁ D₁
  hgood_mem : ∀ v : V, v ∉ Bad₀ →
    (v ∈ A₁ ↔ v ∈ A₀) ∧ (v ∈ B₁ ↔ v ∈ B₀) ∧ (v ∈ C₁ ↔ v ∈ C₀) ∧ (v ∈ D₁ ↔ v ∈ D₀)
  hacc_A₁ : ∀ v ∈ Bad₀, v ∈ A₁ → IsAcceptable D (A₀ ∪ D₀) (A₀ ∪ B₀) v
  hacc_B₁ : ∀ v ∈ Bad₀, v ∈ B₁ → IsAcceptable D (A₀ ∪ D₀) (C₀ ∪ D₀) v
  hacc_C₁ : ∀ v ∈ Bad₀, v ∈ C₁ → IsAcceptable D (B₀ ∪ C₀) (C₀ ∪ D₀) v
  hacc_D₁ : ∀ v ∈ Bad₀, v ∈ D₁ → IsAcceptable D (B₀ ∪ C₀) (A₀ ∪ B₀) v

lemma ReassignedPartition.reverse_swapAC {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {K ε δ₀ δ₁ : ℝ}
    {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀ : Finset V}
    (ctx : ReassignedPartition D K ε δ₀ δ₁ A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ Bad₀) :
    ReassignedPartition D.reverse K ε δ₀ δ₁ C₀ B₀ A₀ D₀ C₁ B₁ A₁ D₁ Bad₀ where
  hK := ctx.hK
  hε0 := ctx.hε0
  hδ₀_pos := ctx.hδ₀_pos
  hδ₁_pos := ctx.hδ₁_pos
  hδ₀_le_δ₁ := ctx.hδ₀_le_δ₁
  hδ₁_le_1000 := ctx.hδ₁_le_1000
  hδ₁_le_4M := ctx.hδ₁_le_4M
  h3δ₀_le_δ₁ := ctx.h3δ₀_le_δ₁
  hsq_le_δ₁ := ctx.hsq_le_δ₁
  hKε := ctx.hKε
  hD := fun _ _ huv hvu ↦ ctx.hD hvu huv
  hn_100k := ctx.hn_100k
  hore := by simpa using ctx.hore
  hP₀ := ctx.hP₀.swapAC
  hAC₀_bounds := by simpa [add_comm] using ctx.hAC₀_bounds
  hB₀_bounds := ctx.hB₀_bounds
  hD₀_bounds := ctx.hD₀_bounds
  harc₀ := by rw [D.arcCountBetween_reverse]; exact ctx.harc₀
  hBad₀_eq := fun v ↦ (ctx.hBad₀_eq v).trans (isBadVertex_reverse_swapAC D δ₀ A₀ B₀ C₀ D₀ v).symm
  hBad₀_card := ctx.hBad₀_card
  hP₁ := ctx.hP₁.swapAC
  hgood_mem := fun v hv ↦ by
    obtain ⟨hA, hB, hC, hD_mem⟩ := ctx.hgood_mem v hv
    exact ⟨hC, hB, hA, hD_mem⟩
  hacc_A₁ := fun v hv hvC₁ ↦ by
    obtain ⟨h1, h2⟩ := ctx.hacc_C₁ v hv hvC₁
    refine ⟨?_, ?_⟩
    · simpa [union_comm] using h2
    · simpa [union_comm] using h1
  hacc_B₁ := fun v hv hvB₁ ↦ by
    obtain ⟨h1, h2⟩ := ctx.hacc_B₁ v hv hvB₁
    exact ⟨by simpa using h2, by simpa using h1⟩
  hacc_C₁ := fun v hv hvA₁ ↦ by
    obtain ⟨h1, h2⟩ := ctx.hacc_A₁ v hv hvA₁
    refine ⟨?_, ?_⟩
    · simpa [union_comm] using h2
    · simpa [union_comm] using h1
  hacc_D₁ := fun v hv hvD₁ ↦ by
    obtain ⟨h1, h2⟩ := ctx.hacc_D₁ v hv hvD₁
    refine ⟨?_, ?_⟩
    · simpa [union_comm] using h2
    · simpa [union_comm] using h1


end ProperPathsExtend

end Papers.arxiv_2511_11302
