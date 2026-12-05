module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.EPGMoves
public import Papers.arxiv_2507_04015.TIPG

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unbalanced Explicit Point Games (EPGs) via Markov–Lukács and the Catalyst Trick

Combines `exists_tipg` (`TIPG.lean`), `ebm_decompose_case12` (`MarkovLukacs.lean`), and the
interlacing move builders (`EPGMoves.lean`) to prove `exists_epg` for all `z ∈ (0, 1)` and `ε > 0`.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators
open Polynomial

/-! ### Stage Helpers (Catalyst Distribution, Repeated TIPG, Waste Collection, Final Merge) -/

/-- Repeats a list `L` `K` times. -/
private def repeatList {α : Type*} (L : List α) : ℕ → List α
  | 0 => []
  | K + 1 => L ++ repeatList L K

/-- Raises weight `w` from `(src, line)` (horizontal) or `(line, src)` (vertical) to each `tgt`
in `L` (`tgt ≠ src`, `T src < T tgt`). -/
private lemma fanout_raises_valid_and_apply {M : ℕ} {T : Fin M → ℝ}
    (isHoriz : Bool) (line src : Fin M) {w : ℝ} (hw : 0 ≤ w)
    (L : List (Fin M)) (hnd : L.Nodup) (hlt : ∀ r ∈ L, T src < T r)
    (μ0 : Fin M → Fin M → ℝ) (hμ0 : ∀ i j, 0 ≤ μ0 i j)
    (hge : (L.length : ℝ) * w ≤ if isHoriz then μ0 src line else μ0 line src) :
    ValidEPGSteps T μ0 (L.map (fun tgt => ⟨isHoriz, line, raiseMove T src tgt w⟩)) ∧
    applySteps T μ0 (L.map (fun tgt => ⟨isHoriz, line, raiseMove T src tgt w⟩)) =
      fun i j => μ0 i j +
        if isHoriz then
          if j = line then
            (if i ∈ L then w else 0) - (if i = src then (L.length : ℝ) * w else 0)
          else 0
        else
          if i = line then
            (if j ∈ L then w else 0) - (if j = src then (L.length : ℝ) * w else 0)
          else 0 := by
  induction L generalizing μ0 with
  | nil =>
    refine ⟨trivial, ?_⟩
    ext i j; cases isHoriz <;> simp [applySteps_nil]
  | cons tgt rest ih =>
    have ⟨htgt_not, hrest_nd⟩ := List.nodup_cons.mp hnd
    have hsrc_lt : T src < T tgt := hlt tgt (List.mem_cons_self ..)
    have htgt_ne : tgt ≠ src := fun h => by rw [h] at hsrc_lt; exact lt_irrefl _ hsrc_lt
    let s0 : EPGStep M := ⟨isHoriz, line, raiseMove T src tgt w⟩
    let μ1 : Fin M → Fin M → ℝ := fun i j => μ0 i j + stepDelta T s0 i j
    have hδ0 : ∀ i j, stepDelta T s0 i j =
        if isHoriz then
          if j = line then (if tgt = i then w else 0) - (if src = i then w else 0) else 0
        else
          if i = line then (if tgt = j then w else 0) - (if src = j then w else 0) else 0 := by
      intro i j; rw [stepDelta_eq]; dsimp only [s0]
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · by_cases hi : i = line <;> simp [hi, raiseMove_delta hsrc_lt hw]
      · by_cases hj : j = line <;> simp [hj, raiseMove_delta hsrc_lt hw]
    have hμ1_nn : ∀ i j, 0 ≤ μ1 i j := by
      intro i j; dsimp only [μ1]; rw [hδ0 i j]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hge
      have hrest_nn : 0 ≤ (rest.length : ℝ) * w := mul_nonneg (Nat.cast_nonneg _) hw
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hge ⊢
      · by_cases hi : i = line
        · subst hi
          by_cases h1 : tgt = j <;> by_cases h2 : src = j
          · exact (htgt_ne (h1.trans h2.symm)).elim
          · simp [h1, h2]; linarith [hμ0 i j]
          · subst h2; simp [h1]; linarith
          · simp [h1, h2, hμ0 i j]
        · simp [hi, hμ0 i j]
      · by_cases hj : j = line
        · subst hj
          by_cases h1 : tgt = i <;> by_cases h2 : src = i
          · exact (htgt_ne (h1.trans h2.symm)).elim
          · simp [h1, h2]; linarith [hμ0 i j]
          · subst h2; simp [h1]; linarith
          · simp [h1, h2, hμ0 i j]
        · simp [hj, hμ0 i j]
    have hge' : (rest.length : ℝ) * w ≤ if isHoriz then μ1 src line else μ1 line src := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hge
      dsimp only [μ1]
      cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte] at hge ⊢ <;>
        rw [hδ0] <;> simp [htgt_ne] <;> linarith
    obtain ⟨hvr, har⟩ := ih hrest_nd (fun r hr => hlt r (List.mem_cons_of_mem _ hr)) μ1 hμ1_nn hge'
    refine ⟨⟨raiseMove_valid hsrc_lt w, hμ1_nn, hvr⟩, ?_⟩
    simp only [List.map_cons, applySteps_cons]
    change applySteps T μ1 _ = _
    rw [har]
    ext i j; dsimp only [μ1]; rw [hδ0 i j]
    simp only [List.mem_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    cases isHoriz <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · by_cases hi : i = line
      · subst hi; simp only [ite_true]
        by_cases hjs : j = src
        · rw [hjs]
          have hnot : src ∉ rest := fun h => lt_irrefl _ (hlt src (List.mem_cons_of_mem _ h))
          simp [htgt_ne, htgt_ne.symm, hnot]; ring
        · have hns' : src ≠ j := Ne.symm hjs
          by_cases hjt : j = tgt
          · rw [hjt]; simp [htgt_ne, htgt_ne.symm, htgt_not]
          · have hnt' : tgt ≠ j := Ne.symm hjt
            simp [hjs, hns', hjt, hnt']
      · simp [hi]
    · by_cases hj : j = line
      · subst hj; simp only [ite_true]
        by_cases his : i = src
        · rw [his]
          have hnot : src ∉ rest := fun h => lt_irrefl _ (hlt src (List.mem_cons_of_mem _ h))
          simp [htgt_ne, htgt_ne.symm, hnot]; ring
        · have hns' : src ≠ i := Ne.symm his
          by_cases hit : i = tgt
          · rw [hit]; simp [htgt_ne, htgt_ne.symm, htgt_not]
          · have hnt' : tgt ≠ i := Ne.symm hit
            simp [his, hns', hit, hnt']
      · simp [hj]

/-- Stage 2b helper: distribute `η / Ngrid` vertically in each column of `Cs` from `iδ` to `T`. -/
private lemma dist_vert_cols {k : ℕ} {T : Fin (2 * k) → ℝ} (iδ : Fin (2 * k))
    (hiδ_min : ∀ r : Fin (2 * k), r ≠ iδ → T iδ < T r)
    {ηcell : ℝ} (hηc : 0 < ηcell)
    (nonMin : List (Fin (2 * k))) (hnd_m : nonMin.Nodup)
    (hmem_m : ∀ r, r ∈ nonMin ↔ r ≠ iδ) (hlen_m : nonMin.length = 2 * k - 1)
    (hk1 : 1 ≤ 2 * k)
    (Cs : List (Fin (2 * k))) (hnd_c : Cs.Nodup)
    (μ0 : Fin (2 * k) → Fin (2 * k) → ℝ) (hμ0 : ∀ i j, 0 ≤ μ0 i j)
    (hge : ∀ x ∈ Cs, ((2 * k : ℕ) : ℝ) * ηcell ≤ μ0 x iδ) :
    let distCol : Fin (2 * k) → List (EPGStep (2 * k)) := fun x =>
      nonMin.map (fun tgt => ⟨false, x, raiseMove T iδ tgt ηcell⟩)
    ValidEPGSteps T μ0 (Cs.flatMap distCol) ∧
    applySteps T μ0 (Cs.flatMap distCol) =
      fun i j => μ0 i j + if i ∈ Cs then
        if j = iδ then ηcell - ((2 * k : ℕ) : ℝ) * ηcell else ηcell
      else 0 := by
  intro distCol
  have hcast : (nonMin.length : ℝ) * ηcell = ((2 * k : ℕ) : ℝ) * ηcell - ηcell := by
    rw [hlen_m, Nat.cast_sub hk1, Nat.cast_one]; ring
  induction Cs generalizing μ0 with
  | nil => refine ⟨trivial, ?_⟩; ext i j; simp [applySteps_nil]
  | cons x rest ih =>
    have ⟨hx_not, hrest_nd⟩ := List.nodup_cons.mp hnd_c
    have hge_x : (nonMin.length : ℝ) * ηcell ≤ μ0 x iδ := by
      linarith [hge x (List.mem_cons_self ..), hcast]
    obtain ⟨hv1, ha1⟩ := fanout_raises_valid_and_apply false x iδ hηc.le nonMin hnd_m
      (fun r hr => hiδ_min r ((hmem_m r).mp hr)) μ0 hμ0 hge_x
    let μ1 := applySteps T μ0 (distCol x)
    have hμ1_eq : μ1 = fun i j => μ0 i j + if i = x then
        if j = iδ then ηcell - ((2 * k : ℕ) : ℝ) * ηcell else ηcell else 0 := by
      dsimp only [μ1, distCol]; rw [ha1]; ext i j
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hi : i = x
      · rw [hi]
        by_cases hj : j = iδ
        · rw [hj]
          have hnot : iδ ∉ nonMin := fun h => (hmem_m iδ).mp h rfl
          simp only [ite_true, hnot, ite_false, zero_sub, hcast]; ring
        · have hmem : j ∈ nonMin := (hmem_m j).mpr hj
          simp [hj, hmem]
      · simp [hi]
    have hμ1_nn : ∀ i j, 0 ≤ μ1 i j := by
      intro i j; rw [hμ1_eq]
      by_cases hi : i = x
      · rw [hi]
        by_cases hj : j = iδ
        · rw [hj]; simp only [ite_true]; linarith [hge x (List.mem_cons_self ..)]
        · simp only [ite_true, hj, ite_false]; linarith [hμ0 x j]
      · simp [hi, hμ0 i j]
    have hμ1_ge : ∀ x' ∈ rest, ((2 * k : ℕ) : ℝ) * ηcell ≤ μ1 x' iδ := by
      intro x' hx'
      have hne : x' ≠ x := fun h => hx_not (h ▸ hx')
      rw [hμ1_eq]; simp only [hne, ite_false, add_zero]
      exact hge x' (List.mem_cons_of_mem _ hx')
    obtain ⟨hvr, har⟩ := ih hrest_nd μ1 hμ1_nn hμ1_ge
    rw [List.flatMap_cons]
    refine ⟨validEPGSteps_append hv1 hvr, ?_⟩
    rw [applySteps_append]
    change applySteps T μ1 (rest.flatMap distCol) = _
    rw [har, hμ1_eq]
    ext i j; simp only [List.mem_cons]
    by_cases hi : i = x
    · subst hi; simp [hx_not]
    · simp [hi]

/-- Stage 4a helper: collect row waste `waste x y` horizontally into `(iM, y)` across rows `Rs`. -/
private lemma collect_waste_rows {k : ℕ} {T : Fin (2 * k) → ℝ} (iM : Fin (2 * k))
    (hiM_max : ∀ r : Fin (2 * k), r ≠ iM → T r < T iM)
    (waste : Fin (2 * k) → Fin (2 * k) → ℝ) (hwaste_nn : ∀ i j, 0 ≤ waste i j)
    (nonMax : List (Fin (2 * k))) (hnd_m : nonMax.Nodup)
    (hmem_m : ∀ r, r ∈ nonMax ↔ r ≠ iM)
    (Rs : List (Fin (2 * k))) (hnd_r : Rs.Nodup)
    (μ0 : Fin (2 * k) → Fin (2 * k) → ℝ) (hμ0 : ∀ i j, 0 ≤ μ0 i j)
    (hge : ∀ y ∈ Rs, ∀ x : Fin (2 * k), waste x y ≤ μ0 x y) :
    let collectRow : Fin (2 * k) → List (EPGStep (2 * k)) := fun y =>
      batchRaises T true y iM (fun x => waste x y) nonMax
    ValidEPGSteps T μ0 (Rs.flatMap collectRow) ∧
    applySteps T μ0 (Rs.flatMap collectRow) =
      fun i j => μ0 i j + if j ∈ Rs then
        if i = iM then (nonMax.map (fun x => waste x j)).sum else -waste i j
      else 0 := by
  intro collectRow
  induction Rs generalizing μ0 with
  | nil => refine ⟨trivial, ?_⟩; ext i j; simp [applySteps_nil]
  | cons y rest ih =>
    have ⟨hy_not, hrest_nd⟩ := List.nodup_cons.mp hnd_r
    obtain ⟨hv1, ha1⟩ := batchRaises_valid_and_apply true y iM (fun x => waste x y)
      (fun x => hwaste_nn x y) nonMax hnd_m (fun r hr => hiM_max r ((hmem_m r).mp hr))
      μ0 hμ0 (fun r _ => hge y (List.mem_cons_self ..) r)
    let μ1 := applySteps T μ0 (collectRow y)
    have hμ1_eq : μ1 = fun i j => μ0 i j + if j = y then
        if i = iM then (nonMax.map (fun x => waste x y)).sum else -waste i y else 0 := by
      dsimp only [μ1, collectRow]; rw [ha1]; ext i j
      simp only [↓reduceIte]
      by_cases hj : j = y
      · rw [hj]
        by_cases hi : i = iM
        · rw [hi]
          have hnot : iM ∉ nonMax := fun h => (hmem_m iM).mp h rfl
          simp [hnot]
        · have hmem : i ∈ nonMax := (hmem_m i).mpr hi
          simp [hi, hmem]
      · simp [hj]
    have hμ1_nn : ∀ i j, 0 ≤ μ1 i j := by
      intro i j; rw [hμ1_eq]
      by_cases hj : j = y
      · rw [hj]; simp only [ite_true]
        by_cases hi : i = iM
        · rw [hi]; simp only [ite_true]
          have hsum_nn : 0 ≤ (nonMax.map (fun x => waste x y)).sum :=
            List.sum_nonneg (by
              intro v hv; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; exact hwaste_nn x y)
          linarith [hμ0 iM y]
        · simp only [hi, ite_false]; linarith [hge y (List.mem_cons_self ..) i]
      · simp [hj, hμ0 i j]
    have hμ1_ge : ∀ y' ∈ rest, ∀ x : Fin (2 * k), waste x y' ≤ μ1 x y' := by
      intro y' hy' x
      have hne : y' ≠ y := fun h => hy_not (h ▸ hy')
      rw [hμ1_eq]; simp [hne, hge y' (List.mem_cons_of_mem _ hy') x]
    obtain ⟨hvr, har⟩ := ih hrest_nd μ1 hμ1_nn hμ1_ge
    rw [List.flatMap_cons]
    refine ⟨validEPGSteps_append hv1 hvr, ?_⟩
    rw [applySteps_append]
    change applySteps T μ1 (rest.flatMap collectRow) = _
    rw [har, hμ1_eq]
    ext i j; simp only [List.mem_cons]
    by_cases hj : j = y
    · subst hj; simp [hy_not]
    · simp [hj]

/-- Stage 5 helper: 4-step `O(√σ)` merge taking `(1 - σ) δ_{(ix0, iy0)} + σ δ_{(iM, iM)}` to
`δ_{(ix1, iy1)}`. -/
private lemma final_four_step_merge {M : ℕ} {T : Fin M → ℝ}
    {ix0 ix1 iy0 iy1 iM : Fin M}
    (hx01 : T ix0 < T ix1) (hx1M : T ix1 < T iM)
    (hy01 : T iy0 < T iy1) (hy1M : T iy1 < T iM)
    {σ u : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hmean_x : ((1 - σ) * u + σ) * T ix1 = (1 - σ) * u * T ix0 + σ * T iM)
    (hmean_y : T iy1 = (1 - σ) * (1 - u) * T iy0 + ((1 - σ) * u + σ) * T iM) :
    let μ_two : Fin M → Fin M → ℝ := fun i j =>
      (1 - σ) * pointDist ix0 iy0 i j + σ * pointDist iM iM i j
    ∃ steps : List (EPGStep M),
      ValidEPGSteps T μ_two steps ∧
      applySteps T μ_two steps = pointDist ix1 iy1 := by
  intro μ_two
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ1
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have hden : 0 < (1 - σ) * u + σ := by positivity
  have hy0M : T iy0 < T iM := lt_trans hy01 hy1M
  have hix0_ne_iM : ix0 ≠ iM := fun h => by rw [h] at hx01; linarith
  have hix0_ne_ix1 : ix0 ≠ ix1 := fun h => by rw [h] at hx01; exact lt_irrefl _ hx01
  have hix1_ne_iM : ix1 ≠ iM := fun h => by rw [h] at hx1M; exact lt_irrefl _ hx1M
  have hiy0_ne_iM : iy0 ≠ iM := fun h => by rw [h] at hy0M; exact lt_irrefl _ hy0M
  have hiy0_ne_iy1 : iy0 ≠ iy1 := fun h => by rw [h] at hy01; exact lt_irrefl _ hy01
  have hiy1_ne_iM : iy1 ≠ iM := fun h => by rw [h] at hy1M; exact lt_irrefl _ hy1M
  let m1 : EPGStep M := ⟨false, ix0, raiseMove T iy0 iM ((1 - σ) * u)⟩
  let m2 : EPGStep M := ⟨true, iM, mergeMove T ix0 ix1 iM ((1 - σ) * u + σ)⟩
  let m3 : EPGStep M := ⟨true, iy0, raiseMove T ix0 ix1 ((1 - σ) * (1 - u))⟩
  let m4 : EPGStep M :=
    ⟨false, ix1, mergeMove T iy0 iy1 iM ((1 - σ) * (1 - u) + ((1 - σ) * u + σ))⟩
  let μ1 : Fin M → Fin M → ℝ := fun i j =>
    (if i = ix0 ∧ j = iy0 then (1 - σ) * (1 - u) else 0) +
    (if i = ix0 ∧ j = iM then (1 - σ) * u else 0) +
    (if i = iM ∧ j = iM then σ else 0)
  let μ2 : Fin M → Fin M → ℝ := fun i j =>
    (if i = ix0 ∧ j = iy0 then (1 - σ) * (1 - u) else 0) +
    (if i = ix1 ∧ j = iM then (1 - σ) * u + σ else 0)
  let μ3 : Fin M → Fin M → ℝ := fun i j =>
    (if i = ix1 ∧ j = iy0 then (1 - σ) * (1 - u) else 0) +
    (if i = ix1 ∧ j = iM then (1 - σ) * u + σ else 0)
  have hm1_eq : (fun i j => μ_two i j + stepDelta T m1 i j) = μ1 := by
    ext i j; rw [stepDelta_eq]; dsimp only [m1, μ_two, μ1, pointDist_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = ix0
    · rw [hi, raiseMove_delta hy0M (mul_nonneg h1mσ.le hu0.le) j]
      simp only [ite_true, true_and, hix0_ne_iM, false_and, ite_false, mul_zero, add_zero]
      by_cases h1 : j = iM <;> by_cases h2 : j = iy0
      · exact (hiy0_ne_iM (h2.symm.trans h1)).elim
      · rw [h1]; simp [hiy0_ne_iM, hiy0_ne_iM.symm]
      · rw [h2]; simp [hiy0_ne_iM, hiy0_ne_iM.symm]; ring
      · have h1' : iM ≠ j := Ne.symm h1
        have h2' : iy0 ≠ j := Ne.symm h2
        simp [h1, h2, h1', h2']
    · simp [hi]
  have hm2_eq : (fun i j => μ1 i j + stepDelta T m2 i j) = μ2 := by
    ext i j; rw [stepDelta_eq]; dsimp only [m2, μ1, μ2]
    simp only [↓reduceIte]
    by_cases hj : j = iM
    · rw [hj, mergeMove_delta hx01 hx1M (mul_nonneg h1mσ.le hu0.le) hσ0.le hmean_x i]
      simp only [ite_true, and_true, hiy0_ne_iM.symm, and_false, ite_false, zero_add]
      by_cases h1 : i = ix1
      · rw [h1]; simp [hix0_ne_ix1, hix0_ne_ix1.symm, hix1_ne_iM, hix1_ne_iM.symm]
      · by_cases h2 : i = ix0
        · rw [h2]; simp [hix0_ne_ix1, hix0_ne_ix1.symm, hix0_ne_iM, hix0_ne_iM.symm]
        · by_cases h3 : i = iM
          · rw [h3]; simp [hix1_ne_iM, hix1_ne_iM.symm, hix0_ne_iM, hix0_ne_iM.symm]
          · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    · simp [hj]
  have hm3_eq : (fun i j => μ2 i j + stepDelta T m3 i j) = μ3 := by
    ext i j; rw [stepDelta_eq]; dsimp only [m3, μ2, μ3]
    simp only [↓reduceIte]
    by_cases hj : j = iy0
    · rw [hj, raiseMove_delta hx01 (mul_nonneg h1mσ.le h1mu.le) i]
      simp only [ite_true, and_true, hiy0_ne_iM, and_false, ite_false, add_zero]
      by_cases h1 : i = ix1
      · rw [h1]; simp [hix0_ne_ix1, hix0_ne_ix1.symm]
      · by_cases h2 : i = ix0
        · rw [h2]; simp [hix0_ne_ix1, hix0_ne_ix1.symm]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    · simp [hj]
  have hm4_eq : (fun i j => μ3 i j + stepDelta T m4 i j) = pointDist ix1 iy1 := by
    ext i j; rw [stepDelta_eq]; dsimp only [m4, μ3, pointDist_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have htot1 : (1 - σ) * (1 - u) + ((1 - σ) * u + σ) = 1 := by ring
    have hmean_y' : ((1 - σ) * (1 - u) + ((1 - σ) * u + σ)) * T iy1 =
        (1 - σ) * (1 - u) * T iy0 + ((1 - σ) * u + σ) * T iM := by
      rw [htot1, one_mul]; exact hmean_y
    by_cases hi : i = ix1
    · rw [hi, mergeMove_delta hy01 hy1M (mul_nonneg h1mσ.le h1mu.le) hden.le hmean_y' j]
      simp only [ite_true, true_and, htot1]
      by_cases h1 : j = iy1
      · rw [h1]; simp [hiy0_ne_iy1, hiy0_ne_iy1.symm, hiy1_ne_iM, hiy1_ne_iM.symm]
      · by_cases h2 : j = iy0
        · rw [h2]; simp [hiy0_ne_iy1, hiy0_ne_iy1.symm, hiy0_ne_iM, hiy0_ne_iM.symm]
        · by_cases h3 : j = iM
          · rw [h3]; simp [hiy1_ne_iM, hiy1_ne_iM.symm, hiy0_ne_iM, hiy0_ne_iM.symm]
          · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    · simp [hi]
  refine ⟨[m1, m2, m3, m4], ?_, ?_⟩
  · refine ⟨raiseMove_valid hy0M _, ?_, ?_⟩
    · intro i j; rw [congr_fun (congr_fun hm1_eq i) j]; dsimp only [μ1]
      have h1 : 0 ≤ if i = ix0 ∧ j = iy0 then (1 - σ) * (1 - u) else 0 := by
        split_ifs <;> [exact mul_nonneg h1mσ.le h1mu.le; exact le_rfl]
      have h2 : 0 ≤ if i = ix0 ∧ j = iM then (1 - σ) * u else 0 := by
        split_ifs <;> [exact mul_nonneg h1mσ.le hu0.le; exact le_rfl]
      have h3 : 0 ≤ if i = iM ∧ j = iM then σ else 0 := by
        split_ifs <;> [exact hσ0.le; exact le_rfl]
      linarith
    · rw [hm1_eq]
      refine ⟨mergeMove_valid hx01 hx1M _, ?_, ?_⟩
      · intro i j; rw [congr_fun (congr_fun hm2_eq i) j]; dsimp only [μ2]
        have h1 : 0 ≤ if i = ix0 ∧ j = iy0 then (1 - σ) * (1 - u) else 0 := by
          split_ifs <;> [exact mul_nonneg h1mσ.le h1mu.le; exact le_rfl]
        have h2 : 0 ≤ if i = ix1 ∧ j = iM then (1 - σ) * u + σ else 0 := by
          split_ifs <;> [exact hden.le; exact le_rfl]
        linarith
      · rw [hm2_eq]
        refine ⟨raiseMove_valid hx01 _, ?_, ?_⟩
        · intro i j; rw [congr_fun (congr_fun hm3_eq i) j]; dsimp only [μ3]
          have h1 : 0 ≤ if i = ix1 ∧ j = iy0 then (1 - σ) * (1 - u) else 0 := by
            split_ifs <;> [exact mul_nonneg h1mσ.le h1mu.le; exact le_rfl]
          have h2 : 0 ≤ if i = ix1 ∧ j = iM then (1 - σ) * u + σ else 0 := by
            split_ifs <;> [exact hden.le; exact le_rfl]
          linarith
        · rw [hm3_eq]
          refine ⟨mergeMove_valid hy01 hy1M _, ?_, trivial⟩
          intro i j; rw [congr_fun (congr_fun hm4_eq i) j]; dsimp only [pointDist_apply]
          split_ifs <;> norm_num
  · rw [applySteps_cons, hm1_eq, applySteps_cons, hm2_eq, applySteps_cons, hm3_eq,
      applySteps_cons, hm4_eq, applySteps_nil]

/-- Stage 3 helper: runs `K` scaled iterations of a Markov–Lukács decomposed TIPG `(Hext, Vext)`
with catalyst floor `ηcell`. -/
private lemma tipg_repeat_iters {k : ℕ} (hk2 : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT_mono : StrictMono T) (hT_pos : ∀ r, 0 < T r)
    {z σ ηcell : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hσ1 : σ < 1)
    (hηcell : 0 < ηcell)
    {iδ i1 ix0 iy0 : Fin (2 * k)}
    (waste : Fin (2 * k) → Fin (2 * k) → ℝ) (hwaste_ge : ∀ i j, ηcell ≤ waste i j)
    (Hext Vext : Fin (2 * k) → Fin (2 * k) → ℝ)
    (AH BH AV BV : Fin (2 * k) → Polynomial ℝ)
    (hAH_deg : ∀ ln, (AH ln).natDegree ≤ k - 1) (hBH_deg : ∀ ln, (BH ln).natDegree ≤ k - 2)
    (hAV_deg : ∀ ln, (AV ln).natDegree ≤ k - 1) (hBV_deg : ∀ ln, (BV ln).natDegree ≤ k - 2)
    (hH_dec : ∀ y x, Hext y x =
      -(((AH y).eval (-T x)) ^ 2 / gridDenom T x) + T x * ((BH y).eval (-T x)) ^ 2 / gridDenom T x)
    (hV_dec : ∀ x y, Vext x y =
      -(((AV x).eval (-T y)) ^ 2 / gridDenom T y) + T y * ((BV x).eval (-T y)) ^ 2 / gridDenom T y)
    (hHV_ext : ∀ x y, Hext y x + Vext x y = pointDist ix0 iy0 x y - initDist z iδ i1 x y) :
    ∃ steps : List (EPGStep (2 * k)),
      ValidEPGSteps T (fun i j => (1 - σ) * initDist z iδ i1 i j + waste i j) steps ∧
      applySteps T (fun i j => (1 - σ) * initDist z iδ i1 i j + waste i j) steps =
        fun i j => (1 - σ) * pointDist ix0 iy0 i j + waste i j := by
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ1
  have h1mz : 0 < 1 - z := sub_pos.mpr hz1
  let cellCost : Fin (2 * k) × Fin (2 * k) → ℝ := fun p =>
    |((AH p.2).eval (-T p.1)) ^ 2 / gridDenom T p.1| +
    |T p.1 * ((BH p.2).eval (-T p.1)) ^ 2 / gridDenom T p.1| +
    |((AV p.1).eval (-T p.2)) ^ 2 / gridDenom T p.2| +
    |T p.2 * ((BV p.1).eval (-T p.2)) ^ 2 / gridDenom T p.2| +
    |Hext p.2 p.1|
  let Pmax : ℝ := 1 + ∑ p : Fin (2 * k) × Fin (2 * k), cellCost p
  have hcc_nn : ∀ p, 0 ≤ cellCost p := fun p => by dsimp only [cellCost]; positivity
  have hcc_le : ∀ i j, cellCost (i, j) ≤ Pmax := fun i j => by
    have hle := Finset.single_le_sum (fun p _ => hcc_nn p) (Finset.mem_univ (i, j))
    dsimp only [Pmax]; linarith
  obtain ⟨K0, hK0⟩ := exists_nat_gt (4 * (1 - σ) * Pmax / ηcell)
  let K : ℕ := K0 + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by dsimp only [K]; positivity
  let sc : ℝ := (1 - σ) / (K : ℝ)
  have hsc_pos : 0 < sc := div_pos h1mσ hK_pos
  have hsc_bd : sc * Pmax ≤ ηcell / 4 := by
    have h1 : 4 * (1 - σ) * Pmax / ηcell < (K : ℝ) := by dsimp only [K]; push_cast; linarith
    have h2 : 4 * (1 - σ) * Pmax < (K : ℝ) * ηcell := (div_lt_iff₀ hηcell).mp h1
    dsimp only [sc]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  let μ_t : ℕ → Fin (2 * k) → Fin (2 * k) → ℝ := fun t i j =>
    (1 - σ) * ((1 - (t : ℝ) / (K : ℝ)) * initDist z iδ i1 i j +
      ((t : ℝ) / (K : ℝ)) * pointDist ix0 iy0 i j) + waste i j
  let oneIter : List (EPGStep (2 * k)) :=
    scaledEBMLayer true sc AH BH (List.finRange (2 * k)) ++
    scaledEBMLayer false sc AV BV (List.finRange (2 * k))
  have hμ_ge : ∀ t ≤ K, ∀ i j, ηcell ≤ μ_t t i j := by
    intro t ht i j
    dsimp only [μ_t, initDist_apply, pointDist_apply]
    have ht1 : (t : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast ht)
    have ht0 : 0 ≤ (t : ℝ) / (K : ℝ) := div_nonneg (Nat.cast_nonneg t) hK_pos.le
    have h1 : 0 ≤ (1 - σ) * ((1 - (t : ℝ) / (K : ℝ)) *
        ((if i = iδ ∧ j = i1 then 1 - z else 0) + (if i = i1 ∧ j = iδ then z else 0)) +
        (t : ℝ) / (K : ℝ) * (if i = ix0 ∧ j = iy0 then 1 else 0)) := by
      refine mul_nonneg h1mσ.le (add_nonneg (mul_nonneg (by linarith) (add_nonneg ?_ ?_))
        (mul_nonneg ht0 ?_)) <;> split_ifs <;> linarith
    linarith [hwaste_ge i j]
  have hOne : ∀ t < K,
      ValidEPGSteps T (μ_t t) oneIter ∧ applySteps T (μ_t t) oneIter = μ_t (t + 1) := by
    intro t ht
    have hμt_nn : ∀ i j, 0 ≤ μ_t t i j := fun i j => le_trans hηcell.le (hμ_ge t ht.le i j)
    have hbufH : ∀ ln ∈ List.finRange (2 * k), ∀ r : Fin (2 * k),
        sc * |((AH ln).eval (-T r)) ^ 2 / gridDenom T r| +
          sc * |T r * ((BH ln).eval (-T r)) ^ 2 / gridDenom T r| ≤ μ_t t r ln := by
      intro ln _ r
      have h1 : |((AH ln).eval (-T r)) ^ 2 / gridDenom T r| +
          |T r * ((BH ln).eval (-T r)) ^ 2 / gridDenom T r| ≤ cellCost (r, ln) := by
        dsimp only [cellCost]
        linarith [abs_nonneg (((AV r).eval (-T ln)) ^ 2 / gridDenom T ln),
          abs_nonneg (T ln * ((BV r).eval (-T ln)) ^ 2 / gridDenom T ln), abs_nonneg (Hext ln r)]
      have h3 : sc * (|((AH ln).eval (-T r)) ^ 2 / gridDenom T r| +
          |T r * ((BH ln).eval (-T r)) ^ 2 / gridDenom T r|) ≤ sc * Pmax :=
        mul_le_mul_of_nonneg_left (le_trans h1 (hcc_le r ln)) hsc_pos.le
      linarith [hμ_ge t ht.le r ln, hsc_bd, hηcell]
    obtain ⟨hvH, haH⟩ := scaledEBMLayer_valid_and_apply hk2 hT_mono hT_pos true hsc_pos.le
      AH BH hAH_deg hBH_deg Hext (fun ln r => by rw [hH_dec ln r, neg_div])
      (List.finRange (2 * k)) (List.nodup_finRange _) (μ_t t) hμt_nn hbufH
    let μ_mid := applySteps T (μ_t t) (scaledEBMLayer true sc AH BH (List.finRange (2 * k)))
    have hmid_ge : ∀ i j, ηcell / 2 ≤ μ_mid i j := by
      intro i j; dsimp only [μ_mid]; rw [haH]; simp only [List.mem_finRange, ite_true]
      have h1 : |Hext j i| ≤ cellCost (i, j) := by
        dsimp only [cellCost]
        linarith [abs_nonneg (((AH j).eval (-T i)) ^ 2 / gridDenom T i),
          abs_nonneg (T i * ((BH j).eval (-T i)) ^ 2 / gridDenom T i),
          abs_nonneg (((AV i).eval (-T j)) ^ 2 / gridDenom T j),
          abs_nonneg (T j * ((BV i).eval (-T j)) ^ 2 / gridDenom T j)]
      have h2 : sc * |Hext j i| ≤ sc * Pmax :=
        mul_le_mul_of_nonneg_left (le_trans h1 (hcc_le i j)) hsc_pos.le
      have h3 : sc * -|Hext j i| ≤ sc * Hext j i :=
        mul_le_mul_of_nonneg_left (neg_abs_le _) hsc_pos.le
      have h4 : sc * -|Hext j i| = -(sc * |Hext j i|) := by ring
      linarith [hμ_ge t ht.le i j, hsc_bd]
    have hmid_nn : ∀ i j, 0 ≤ μ_mid i j := fun i j => by linarith [hmid_ge i j, hηcell]
    have hbufV : ∀ ln ∈ List.finRange (2 * k), ∀ r : Fin (2 * k),
        sc * |((AV ln).eval (-T r)) ^ 2 / gridDenom T r| +
          sc * |T r * ((BV ln).eval (-T r)) ^ 2 / gridDenom T r| ≤ μ_mid ln r := by
      intro ln _ r
      have h1 : |((AV ln).eval (-T r)) ^ 2 / gridDenom T r| +
          |T r * ((BV ln).eval (-T r)) ^ 2 / gridDenom T r| ≤ cellCost (ln, r) := by
        dsimp only [cellCost]
        linarith [abs_nonneg (((AH r).eval (-T ln)) ^ 2 / gridDenom T ln),
          abs_nonneg (T ln * ((BH r).eval (-T ln)) ^ 2 / gridDenom T ln), abs_nonneg (Hext r ln)]
      have h3 : sc * (|((AV ln).eval (-T r)) ^ 2 / gridDenom T r| +
          |T r * ((BV ln).eval (-T r)) ^ 2 / gridDenom T r|) ≤ sc * Pmax :=
        mul_le_mul_of_nonneg_left (le_trans h1 (hcc_le ln r)) hsc_pos.le
      linarith [hmid_ge ln r, hsc_bd, hηcell]
    obtain ⟨hvV, haV⟩ := scaledEBMLayer_valid_and_apply hk2 hT_mono hT_pos false hsc_pos.le
      AV BV hAV_deg hBV_deg Vext (fun ln r => by rw [hV_dec ln r, neg_div])
      (List.finRange (2 * k)) (List.nodup_finRange _) μ_mid hmid_nn hbufV
    refine ⟨validEPGSteps_append hvH hvV, ?_⟩
    dsimp only [oneIter]; rw [applySteps_append]
    change applySteps T μ_mid _ = _
    rw [haV]; ext i j; dsimp only [μ_mid]; rw [haH]; simp only [List.mem_finRange, ite_true]
    have hstep' : (1 - σ) * Hext j i + (1 - σ) * Vext i j =
        (1 - σ) * (pointDist ix0 iy0 i j - initDist z iδ i1 i j) := by
      rw [← mul_add, hHV_ext i j]
    dsimp only [μ_t, sc]
    push_cast
    have hKne : (K : ℝ) ≠ 0 := hK_pos.ne'
    field_simp [hKne]
    linarith [hstep']
  have hIter : ∀ m ≤ K, ValidEPGSteps T (μ_t (K - m)) (repeatList oneIter m) ∧
      applySteps T (μ_t (K - m)) (repeatList oneIter m) = μ_t K := by
    intro m
    induction m with
    | zero => intro _; exact ⟨trivial, by simp [repeatList, applySteps_nil]⟩
    | succ m ih =>
      intro hm
      have hlt : K - (m + 1) < K := by omega
      have hsucc : K - (m + 1) + 1 = K - m := by omega
      obtain ⟨hv1, ha1⟩ := hOne (K - (m + 1)) hlt
      obtain ⟨hv2, ha2⟩ := ih (by omega)
      rw [hsucc] at ha1
      refine ⟨validEPGSteps_append hv1 (ha1.symm ▸ hv2), ?_⟩
      dsimp only [repeatList]; rw [applySteps_append, ha1, ha2]
  obtain ⟨hv, ha⟩ := hIter K le_rfl
  simp only [Nat.sub_self] at hv ha
  have h0_eq : μ_t 0 = fun i j => (1 - σ) * initDist z iδ i1 i j + waste i j := by
    ext i j; dsimp only [μ_t]; simp
  have hK_eq : μ_t K = fun i j => (1 - σ) * pointDist ix0 iy0 i j + waste i j := by
    ext i j; dsimp only [μ_t]; rw [div_self hK_pos.ne']; ring
  rw [h0_eq] at hv ha
  rw [hK_eq] at ha
  exact ⟨repeatList oneIter K, hv, ha⟩

/-- Runs Stages 1–5 on an already-constructed positive strictly monotone grid `T : Fin (2 * k) → ℝ`
containing shifted `G`, catalyst points `iδ, i1, i2, iM`, and target points `ix0, iy0, ix1, iy1`. -/
private lemma epg_on_grid {k : ℕ} (hk2 : 2 ≤ k) {T : Fin (2 * k) → ℝ}
    (hT_mono : StrictMono T) (hT_pos : ∀ r, 0 < T r)
    {z ε δ0 σ u : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hδ0_pos : 0 < δ0)
    (hσ_pos : 0 < σ) (hσ_lt1 : σ < 1) (hu_pos : 0 < u) (hu_lt1 : u < 1)
    {G : Finset ℝ} (h0G : 0 ∈ G) (h1G : 1 ∈ G)
    (hαG : z + ε / 4 ∈ G) (hβG : 1 - z + ε / 4 ∈ G)
    (hG_in_T : ∀ x ∈ G, ∃ r : Fin (2 * k), T r = x + δ0)
    {H V : ℝ → ℝ → ℝ}
    (hH_ebm : ∀ y ∈ G, IsEBM G (fun x => H x y))
    (hV_ebm : ∀ x ∈ G, IsEBM G (fun y => V x y))
    (hHV_sum : ∀ x ∈ G, ∀ y ∈ G, H x y + V x y =
      ((if x = z + ε / 4 ∧ y = 1 - z + ε / 4 then 1 else 0) -
        if x = 0 ∧ y = 1 then 1 - z else 0) -
        if x = 1 ∧ y = 0 then z else 0)
    {iδ i1 i2 ix0 iy0 ix1 iy1 iM : Fin (2 * k)}
    (hiδ : T iδ = δ0) (hi1 : T i1 = 1 + δ0)
    (hix0 : T ix0 = z + ε / 4 + δ0) (hiy0 : T iy0 = 1 - z + ε / 4 + δ0)
    (hTiδ_lt_i1 : T iδ < T i1) (hTi1_lt_i2 : T i1 < T i2)
    (hiδ_min : ∀ r : Fin (2 * k), r ≠ iδ → T iδ < T r)
    (hiM_max : ∀ r : Fin (2 * k), r ≠ iM → T r < T iM)
    (hx01 : T ix0 < T ix1) (hx1M : T ix1 < T iM)
    (hy01 : T iy0 < T iy1) (hy1M : T iy1 < T iM)
    (hmean_x : ((1 - σ) * u + σ) * T ix1 = (1 - σ) * u * T ix0 + σ * T iM)
    (hmean_y : T iy1 = (1 - σ) * (1 - u) * T iy0 + ((1 - σ) * u + σ) * T iM) :
    ∃ steps : List (EPGStep (2 * k)),
      ValidEPGSteps T (initDist z iδ i1) steps ∧
      applySteps T (initDist z iδ i1) steps = pointDist ix1 iy1 := by
  classical
  have h1mz : 0 < 1 - z := sub_pos.mpr hz1
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hσ_lt1
  let Hext : Fin (2 * k) → Fin (2 * k) → ℝ := fun y x =>
    if T x - δ0 ∈ G ∧ T y - δ0 ∈ G then H (T x - δ0) (T y - δ0) else 0
  let Vext : Fin (2 * k) → Fin (2 * k) → ℝ := fun x y =>
    if T x - δ0 ∈ G ∧ T y - δ0 ∈ G then V (T x - δ0) (T y - δ0) else 0
  have hsum_G_to_T : ∀ g : ℝ → ℝ,
      ∑ r : Fin (2 * k), (if T r - δ0 ∈ G then g (T r - δ0) else 0) = ∑ x ∈ G, g x := by
    intro g
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ => T r - δ0) (fun r hr => (Finset.mem_filter.mp hr).2)
      (fun a _ b _ hab => hT_mono.injective (by linarith)) ?_ (fun _ _ => rfl)
    intro x hx
    obtain ⟨r, hr⟩ := hG_in_T x hx
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hr]; simpa using hx⟩, ?_⟩
    rw [hr]; ring
  have hH_decomp_ex : ∀ y : Fin (2 * k), ∃ A B : Polynomial ℝ,
      A.natDegree ≤ k - 1 ∧ B.natDegree ≤ k - 2 ∧
      ∀ x : Fin (2 * k), Hext y x =
        -((A.eval (-T x)) ^ 2 / gridDenom T x) +
          T x * ((B.eval (-T x)) ^ 2) / gridDenom T x := by
    intro y
    refine ebm_decompose_case12 hk2 hT_mono (hT_pos _) ?_ ?_
    · by_cases hy : T y - δ0 ∈ G
      · have hcon : ∑ x : Fin (2 * k), Hext y x =
            ∑ x : Fin (2 * k), (if T x - δ0 ∈ G then H (T x - δ0) (T y - δ0) else 0) :=
          Finset.sum_congr rfl (fun x _ => by simp [Hext, hy])
        rw [hcon, hsum_G_to_T (fun w => H w (T y - δ0))]
        exact (hH_ebm (T y - δ0) hy).1
      · exact Finset.sum_eq_zero (fun x _ => by simp [Hext, hy])
    · intro lam hlam
      by_cases hy : T y - δ0 ∈ G
      · have hcon : ∑ x : Fin (2 * k), Hext y x / (T x + lam) =
            ∑ x : Fin (2 * k), (if T x - δ0 ∈ G then
              H (T x - δ0) (T y - δ0) / ((T x - δ0) + (δ0 + lam)) else 0) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          by_cases hx : T x - δ0 ∈ G
          · simp only [Hext, hx, hy, and_self, ite_true]; congr 1; ring
          · simp only [Hext, hx, hy, false_and, ite_false, zero_div]
        rw [hcon, hsum_G_to_T (fun w => H w (T y - δ0) / (w + (δ0 + lam)))]
        exact (hH_ebm (T y - δ0) hy).2 (δ0 + lam) (add_pos hδ0_pos hlam)
      · have h0 : ∑ x : Fin (2 * k), Hext y x / (T x + lam) = 0 :=
          Finset.sum_eq_zero (fun x _ => by simp [Hext, hy])
        linarith
  have hV_decomp_ex : ∀ x : Fin (2 * k), ∃ A B : Polynomial ℝ,
      A.natDegree ≤ k - 1 ∧ B.natDegree ≤ k - 2 ∧
      ∀ y : Fin (2 * k), Vext x y =
        -((A.eval (-T y)) ^ 2 / gridDenom T y) +
          T y * ((B.eval (-T y)) ^ 2) / gridDenom T y := by
    intro x
    refine ebm_decompose_case12 hk2 hT_mono (hT_pos _) ?_ ?_
    · by_cases hx : T x - δ0 ∈ G
      · have hcon : ∑ y : Fin (2 * k), Vext x y =
            ∑ y : Fin (2 * k), (if T y - δ0 ∈ G then V (T x - δ0) (T y - δ0) else 0) :=
          Finset.sum_congr rfl (fun y _ => by simp [Vext, hx])
        rw [hcon, hsum_G_to_T (fun v => V (T x - δ0) v)]
        exact (hV_ebm (T x - δ0) hx).1
      · exact Finset.sum_eq_zero (fun y _ => by simp [Vext, hx])
    · intro lam hlam
      by_cases hx : T x - δ0 ∈ G
      · have hcon : ∑ y : Fin (2 * k), Vext x y / (T y + lam) =
            ∑ y : Fin (2 * k), (if T y - δ0 ∈ G then
              V (T x - δ0) (T y - δ0) / ((T y - δ0) + (δ0 + lam)) else 0) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : T y - δ0 ∈ G
          · simp only [Vext, hx, hy, and_self, ite_true]; congr 1; ring
          · simp only [Vext, hx, hy, and_false, ite_false, zero_div]
        rw [hcon, hsum_G_to_T (fun v => V (T x - δ0) v / (v + (δ0 + lam)))]
        exact (hV_ebm (T x - δ0) hx).2 (δ0 + lam) (add_pos hδ0_pos hlam)
      · have h0 : ∑ y : Fin (2 * k), Vext x y / (T y + lam) = 0 :=
          Finset.sum_eq_zero (fun y _ => by simp [Vext, hx])
        linarith
  choose AH BH hAH_deg hBH_deg hH_dec using hH_decomp_ex
  choose AV BV hAV_deg hBV_deg hV_dec using hV_decomp_ex
  have hHV_ext : ∀ x y : Fin (2 * k),
      Hext y x + Vext x y = pointDist ix0 iy0 x y - initDist z iδ i1 x y := by
    intro x y
    by_cases hmem : T x - δ0 ∈ G ∧ T y - δ0 ∈ G
    · simp only [Hext, Vext, hmem, and_self, ite_true]
      rw [hHV_sum (T x - δ0) hmem.1 (T y - δ0) hmem.2]
      have hx0_iff : T x - δ0 = z + ε / 4 ↔ x = ix0 :=
        ⟨fun h => hT_mono.injective (by rw [hix0]; linarith), by rintro rfl; rw [hix0]; ring⟩
      have hy0_iff : T y - δ0 = 1 - z + ε / 4 ↔ y = iy0 :=
        ⟨fun h => hT_mono.injective (by rw [hiy0]; linarith), by rintro rfl; rw [hiy0]; ring⟩
      have hxδ_iff : T x - δ0 = 0 ↔ x = iδ :=
        ⟨fun h => hT_mono.injective (by rw [hiδ]; linarith), by rintro rfl; rw [hiδ]; ring⟩
      have hy1_iff : T y - δ0 = 1 ↔ y = i1 :=
        ⟨fun h => hT_mono.injective (by rw [hi1]; linarith), by rintro rfl; rw [hi1]; ring⟩
      have hx1_iff : T x - δ0 = 1 ↔ x = i1 :=
        ⟨fun h => hT_mono.injective (by rw [hi1]; linarith), by rintro rfl; rw [hi1]; ring⟩
      have hyδ_iff : T y - δ0 = 0 ↔ y = iδ :=
        ⟨fun h => hT_mono.injective (by rw [hiδ]; linarith), by rintro rfl; rw [hiδ]; ring⟩
      simp only [hx0_iff, hy0_iff, hxδ_iff, hy1_iff, hx1_iff, hyδ_iff, pointDist_apply,
        initDist_apply]
      ring
    · simp only [Hext, Vext, hmem, ite_false, add_zero]
      have h1 : ¬(x = ix0 ∧ y = iy0) := by
        rintro ⟨rfl, rfl⟩
        exact hmem ⟨by rw [hix0]; simpa using hαG, by rw [hiy0]; simpa using hβG⟩
      have h2 : ¬(x = iδ ∧ y = i1) := by
        rintro ⟨rfl, rfl⟩
        exact hmem ⟨by rw [hiδ]; simpa using h0G, by rw [hi1]; simpa using h1G⟩
      have h3 : ¬(x = i1 ∧ y = iδ) := by
        rintro ⟨rfl, rfl⟩
        exact hmem ⟨by rw [hi1]; simpa using h1G, by rw [hiδ]; simpa using h0G⟩
      simp [pointDist_apply, initDist_apply, h1, h2, h3]
  -- Stage 1: Catalyst creation via 3-point Möbius split
  let wSplit : ℝ := σ * (1 - z)
  have hwSplit_pos : 0 < wSplit := mul_pos hσ_pos h1mz
  let pMob : ℝ := T iδ * (T i2 - T i1) / (T i1 * (T i2 - T iδ))
  have hpMob_pos : 0 < pMob := div_pos (mul_pos (hT_pos iδ) (sub_pos.mpr hTi1_lt_i2))
    (mul_pos (hT_pos i1) (sub_pos.mpr (lt_trans hTiδ_lt_i1 hTi1_lt_i2)))
  have hpMob_lt1 : pMob < 1 := by
    dsimp only [pMob]
    rw [div_lt_one (mul_pos (hT_pos i1) (sub_pos.mpr (lt_trans hTiδ_lt_i1 hTi1_lt_i2)))]
    nlinarith [hT_pos iδ, hTiδ_lt_i1, hTi1_lt_i2]
  let η : ℝ := pMob * wSplit
  have hη_pos : 0 < η := mul_pos hpMob_pos hwSplit_pos
  let Ngrid : ℝ := (2 * k : ℕ)
  have hNgrid_pos : 0 < Ngrid := by dsimp only [Ngrid]; positivity
  let ηcell : ℝ := η / (Ngrid * Ngrid)
  have hηcell_pos : 0 < ηcell := div_pos hη_pos (mul_pos hNgrid_pos hNgrid_pos)
  have hN_ηcell : Ngrid * ηcell = η / Ngrid := by
    dsimp only [ηcell]; field_simp [hNgrid_pos.ne']
  have hiδ_ne_i1 : iδ ≠ i1 := fun h => by rw [h] at hTiδ_lt_i1; exact lt_irrefl _ hTiδ_lt_i1
  have hiδ_ne_i2 : iδ ≠ i2 := fun h => by rw [h] at hTiδ_lt_i1; linarith
  have hi1_ne_i2 : i1 ≠ i2 := fun h => by rw [h] at hTi1_lt_i2; exact lt_irrefl _ hTi1_lt_i2
  let sCat : EPGStep (2 * k) := ⟨false, iδ, mobiusSplitMove T iδ i1 i2 wSplit⟩
  let μ_cat : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j =>
    (1 - σ) * initDist z iδ i1 i j + (if i = iδ ∧ j = iδ then η else 0) +
      (if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0) +
      (if i = i1 ∧ j = iδ then σ * z else 0)
  have hStage1_eq : (fun i j => initDist z iδ i1 i j + stepDelta T sCat i j) = μ_cat := by
    ext i j; rw [stepDelta_eq]; dsimp only [sCat, μ_cat, initDist_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = iδ
    · rw [hi, mobiusSplitMove_delta (hT_pos iδ) hTiδ_lt_i1 hTi1_lt_i2 hwSplit_pos.le j]
      simp only [ite_true, true_and, hiδ_ne_i1, false_and, ite_false, add_zero]
      dsimp only [η, pMob, wSplit]
      by_cases h1 : j = iδ
      · rw [h1]; simp [hiδ_ne_i1, hiδ_ne_i1.symm, hiδ_ne_i2, hiδ_ne_i2.symm]
      · by_cases h2 : j = i2
        · rw [h2]; simp [hiδ_ne_i2, hiδ_ne_i2.symm, hi1_ne_i2, hi1_ne_i2.symm]
        · by_cases h3 : j = i1
          · rw [h3]; simp [hiδ_ne_i1, hiδ_ne_i1.symm, hi1_ne_i2, hi1_ne_i2.symm]; ring
          · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3]
    · simp only [hi, ite_false, add_zero, false_and]
      by_cases hi1' : i = i1 <;> by_cases hjδ : j = iδ <;> simp [hi1', hjδ]
      ring
  have hμ_cat_nn : ∀ i j, 0 ≤ μ_cat i j := by
    intro i j; dsimp only [μ_cat, initDist_apply]
    have h1 : 0 ≤ (1 - σ) * ((if i = iδ ∧ j = i1 then 1 - z else 0) +
        (if i = i1 ∧ j = iδ then z else 0)) := by
      refine mul_nonneg h1mσ.le (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
    have h2 : 0 ≤ if i = iδ ∧ j = iδ then η else 0 := by split_ifs <;> linarith
    have h3 : 0 ≤ if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0 := by
      split_ifs <;> [exact mul_nonneg (by linarith) hwSplit_pos.le; exact le_rfl]
    have h4 : 0 ≤ if i = i1 ∧ j = iδ then σ * z else 0 := by
      split_ifs <;> [exact mul_nonneg hσ_pos.le hz0.le; exact le_rfl]
    linarith
  have hStage1_val : ValidEPGSteps T (initDist z iδ i1) [sCat] :=
    ⟨mobiusSplitMove_valid (hT_pos iδ) hTiδ_lt_i1 hTi1_lt_i2 wSplit,
      fun i j => by rw [congr_fun (congr_fun hStage1_eq i) j]; exact hμ_cat_nn i j, trivial⟩
  have hStage1_app : applySteps T (initDist z iδ i1) [sCat] = μ_cat := by
    rw [applySteps_cons, hStage1_eq, applySteps_nil]
  -- Stage 2: Distribute `η` uniformly across `T × T`
  let nonMin : List (Fin (2 * k)) := (List.finRange (2 * k)).filter (fun r => r != iδ)
  have hnonMin_nd : nonMin.Nodup := (List.nodup_finRange (2 * k)).filter _
  have hnonMin_mem : ∀ r : Fin (2 * k), r ∈ nonMin ↔ r ≠ iδ := by
    intro r; simp [nonMin, List.mem_finRange]
  have hnonMin_len : nonMin.length = 2 * k - 1 := by
    have htoF : nonMin.toFinset = (Finset.univ : Finset (Fin (2 * k))).erase iδ := by
      ext r; simp [List.mem_toFinset, hnonMin_mem]
    rw [← List.toFinset_card_of_nodup hnonMin_nd, htoF,
      Finset.card_erase_of_mem (Finset.mem_univ iδ), Finset.card_univ, Fintype.card_fin]
  have hlen_η : (nonMin.length : ℝ) * (η / Ngrid) = η - η / Ngrid := by
    rw [hnonMin_len, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_one]
    change (Ngrid - 1) * (η / Ngrid) = η - η / Ngrid
    field_simp [hNgrid_pos.ne']
  let distHoriz : List (EPGStep (2 * k)) :=
    nonMin.map (fun tgt => ⟨true, iδ, raiseMove T iδ tgt (η / Ngrid)⟩)
  obtain ⟨hStage2a_val, hStage2a_app⟩ := fanout_raises_valid_and_apply true iδ iδ
    (div_nonneg hη_pos.le hNgrid_pos.le) nonMin hnonMin_nd
    (fun r hr => hiδ_min r ((hnonMin_mem r).mp hr)) μ_cat hμ_cat_nn (by
      rw [hlen_η]
      dsimp only [μ_cat, initDist_apply]
      simp only [hiδ_ne_i1, hiδ_ne_i2, and_false, false_and, ite_false, ite_true, and_self,
        add_zero, mul_zero, zero_add]
      linarith [div_pos hη_pos hNgrid_pos])
  let μ_distH : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j =>
    (1 - σ) * initDist z iδ i1 i j + (if j = iδ then η / Ngrid else 0) +
      (if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0) +
      (if i = i1 ∧ j = iδ then σ * z else 0)
  have hStage2a_eq : applySteps T μ_cat distHoriz = μ_distH := by
    dsimp only [distHoriz]; rw [hStage2a_app]
    ext i j; dsimp only [μ_cat, μ_distH]; simp only [↓reduceIte, hlen_η]
    by_cases hj : j = iδ
    · rw [hj]
      by_cases hi : i = iδ
      · rw [hi]
        have hnot : iδ ∉ nonMin := fun h => (hnonMin_mem iδ).mp h rfl
        simp [hnot]; ring
      · have hmem : i ∈ nonMin := (hnonMin_mem i).mpr hi
        simp [hi, hmem]; ring
    · simp [hj]
  have hμ_distH_nn : ∀ i j, 0 ≤ μ_distH i j := by
    intro i j; dsimp only [μ_distH, initDist_apply]
    have h1 : 0 ≤ (1 - σ) * ((if i = iδ ∧ j = i1 then 1 - z else 0) +
        (if i = i1 ∧ j = iδ then z else 0)) := by
      refine mul_nonneg h1mσ.le (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
    have h2 : 0 ≤ if j = iδ then η / Ngrid else 0 := by
      split_ifs <;> [exact div_nonneg hη_pos.le hNgrid_pos.le; exact le_rfl]
    have h3 : 0 ≤ if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0 := by
      split_ifs <;> [exact mul_nonneg (by linarith) hwSplit_pos.le; exact le_rfl]
    have h4 : 0 ≤ if i = i1 ∧ j = iδ then σ * z else 0 := by
      split_ifs <;> [exact mul_nonneg hσ_pos.le hz0.le; exact le_rfl]
    linarith
  let distVert : List (EPGStep (2 * k)) := (List.finRange (2 * k)).flatMap
    (fun x => nonMin.map (fun tgt => ⟨false, x, raiseMove T iδ tgt ηcell⟩))
  obtain ⟨hStage2b_val, hStage2b_app⟩ := dist_vert_cols iδ hiδ_min hηcell_pos nonMin hnonMin_nd
    hnonMin_mem hnonMin_len (by omega) (List.finRange (2 * k)) (List.nodup_finRange _) μ_distH
    hμ_distH_nn (fun x _ => by
      change Ngrid * ηcell ≤ μ_distH x iδ
      rw [hN_ηcell]; dsimp only [μ_distH, initDist_apply]; simp only [ite_true, and_true]
      have h1 : 0 ≤ (1 - σ) * ((if x = iδ ∧ iδ = i1 then 1 - z else 0) +
          (if x = i1 then z else 0)) := by
        refine mul_nonneg h1mσ.le (add_nonneg ?_ ?_) <;> split_ifs <;> linarith
      have h3 : 0 ≤ if x = iδ ∧ iδ = i2 then (1 - pMob) * wSplit else 0 := by
        split_ifs <;> [exact mul_nonneg (by linarith) hwSplit_pos.le; exact le_rfl]
      have h4 : 0 ≤ if x = i1 then σ * z else 0 := by
        split_ifs <;> [exact mul_nonneg hσ_pos.le hz0.le; exact le_rfl]
      linarith)
  let waste : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j =>
    ηcell + (if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0) +
      (if i = i1 ∧ j = iδ then σ * z else 0)
  have hwaste_ge : ∀ i j, ηcell ≤ waste i j := by
    intro i j; dsimp only [waste]
    have h2 : 0 ≤ if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0 := by
      split_ifs <;> [exact mul_nonneg (by linarith) hwSplit_pos.le; exact le_rfl]
    have h3 : 0 ≤ if i = i1 ∧ j = iδ then σ * z else 0 := by
      split_ifs <;> [exact mul_nonneg hσ_pos.le hz0.le; exact le_rfl]
    linarith
  have hwaste_nn : ∀ i j, 0 ≤ waste i j := fun i j => le_trans hηcell_pos.le (hwaste_ge i j)
  have hStage2b_eq : applySteps T μ_distH distVert =
      fun i j => (1 - σ) * initDist z iδ i1 i j + waste i j := by
    dsimp only [distVert]; rw [hStage2b_app]
    ext i j; dsimp only [μ_distH, waste]; simp only [List.mem_finRange, ite_true]
    have hEq : ((2 * k : ℕ) : ℝ) * ηcell = η / Ngrid := hN_ηcell
    rw [hEq]
    by_cases hj : j = iδ <;> simp [hj] <;> ring
  -- Stage 3: `K` scaled TIPG iterations
  obtain ⟨iterSteps, hStage3_val, hStage3_app⟩ := tipg_repeat_iters hk2 hT_mono hT_pos
    hz0 hz1 hσ_lt1 hηcell_pos waste hwaste_ge Hext Vext AH BH AV BV
    hAH_deg hBH_deg hAV_deg hBV_deg hH_dec hV_dec hHV_ext
  -- Stage 4: Collect all `σ` waste to `(iM, iM)`
  have hwaste_sum : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k), waste i j = σ := by
    dsimp only [waste]; simp_rw [Finset.sum_add_distrib]
    have hs1 : ∑ _i : Fin (2 * k), ∑ _j : Fin (2 * k), ηcell = η := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [ηcell, Ngrid]; field_simp [hNgrid_pos.ne']
    have hs2 : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
        (if i = iδ ∧ j = i2 then (1 - pMob) * wSplit else 0) = (1 - pMob) * wSplit := by
      rw [Finset.sum_eq_single iδ]
      · simp [Finset.sum_ite_eq']
      · intro i _ hi; exact Finset.sum_eq_zero (fun j _ => by simp [hi])
      · intro h; exact (h (Finset.mem_univ iδ)).elim
    have hs3 : ∑ i : Fin (2 * k), ∑ j : Fin (2 * k),
        (if i = i1 ∧ j = iδ then σ * z else 0) = σ * z := by
      rw [Finset.sum_eq_single i1]
      · simp [Finset.sum_ite_eq']
      · intro i _ hi; exact Finset.sum_eq_zero (fun j _ => by simp [hi])
      · intro h; exact (h (Finset.mem_univ i1)).elim
    rw [hs1, hs2, hs3]; dsimp only [η, wSplit]; ring
  let nonMax : List (Fin (2 * k)) := (List.finRange (2 * k)).filter (fun r => r != iM)
  have hnonMax_nd : nonMax.Nodup := (List.nodup_finRange (2 * k)).filter _
  have hnonMax_mem : ∀ r : Fin (2 * k), r ∈ nonMax ↔ r ≠ iM := by
    intro r; simp [nonMax, List.mem_finRange]
  have hsum_nonMax : ∀ g : Fin (2 * k) → ℝ,
      (nonMax.map g).sum + g iM = ∑ r : Fin (2 * k), g r := by
    intro g
    have htoF : nonMax.toFinset = (Finset.univ : Finset (Fin (2 * k))).erase iM := by
      ext r; simp [List.mem_toFinset, hnonMax_mem]
    rw [← List.sum_toFinset _ hnonMax_nd, htoF, add_comm,
      Finset.add_sum_erase _ _ (Finset.mem_univ iM)]
  let μ_K : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j => (1 - σ) * pointDist ix0 iy0 i j + waste i j
  have hμK_nn : ∀ i j, 0 ≤ μ_K i j := fun i j => by
    dsimp only [μ_K, pointDist_apply]
    have h1 : 0 ≤ (1 - σ) * (if i = ix0 ∧ j = iy0 then (1 : ℝ) else 0) := by split_ifs <;> linarith
    linarith [hwaste_nn i j]
  let collectHoriz : List (EPGStep (2 * k)) := (List.finRange (2 * k)).flatMap
    (fun y => batchRaises T true y iM (fun x => waste x y) nonMax)
  obtain ⟨hStage4a_val, hStage4a_app⟩ := collect_waste_rows iM hiM_max waste hwaste_nn nonMax
    hnonMax_nd hnonMax_mem (List.finRange (2 * k)) (List.nodup_finRange _) μ_K hμK_nn (by
      intro y _ x; dsimp only [μ_K, pointDist_apply]
      have : 0 ≤ (1 - σ) * (if x = ix0 ∧ y = iy0 then (1 : ℝ) else 0) := by split_ifs <;> linarith
      linarith)
  let rowWaste : Fin (2 * k) → ℝ := fun y => ∑ x : Fin (2 * k), waste x y
  let μ_colM : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j =>
    (1 - σ) * pointDist ix0 iy0 i j + if i = iM then rowWaste j else 0
  have hStage4a_eq : applySteps T μ_K collectHoriz = μ_colM := by
    dsimp only [collectHoriz]; rw [hStage4a_app]
    ext i j; dsimp only [μ_K, μ_colM, rowWaste]; simp only [List.mem_finRange, ite_true]
    by_cases hi : i = iM
    · rw [hi]; simp only [ite_true]; linarith [hsum_nonMax (fun x => waste x j)]
    · simp only [hi, ite_false]; ring
  have hμ_colM_nn : ∀ i j, 0 ≤ μ_colM i j := fun i j => by
    dsimp only [μ_colM, pointDist_apply, rowWaste]
    have h1 : 0 ≤ (1 - σ) * (if i = ix0 ∧ j = iy0 then (1 : ℝ) else 0) := by split_ifs <;> linarith
    have h2 : 0 ≤ if i = iM then ∑ x : Fin (2 * k), waste x j else 0 := by
      split_ifs <;> [exact Finset.sum_nonneg (fun x _ => hwaste_nn x j); exact le_rfl]
    linarith
  let collectVert : List (EPGStep (2 * k)) := batchRaises T false iM iM rowWaste nonMax
  obtain ⟨hStage4b_val, hStage4b_app⟩ := batchRaises_valid_and_apply false iM iM rowWaste
    (fun y => Finset.sum_nonneg (fun x _ => hwaste_nn x y)) nonMax hnonMax_nd
    (fun r hr => hiM_max r ((hnonMax_mem r).mp hr)) μ_colM hμ_colM_nn (fun r _ => by
      dsimp only [μ_colM, pointDist_apply]; simp only [Bool.false_eq_true, ↓reduceIte]
      have : 0 ≤ (1 - σ) * (if iM = ix0 ∧ r = iy0 then (1 : ℝ) else 0) := by split_ifs <;> linarith
      linarith)
  let μ_two : Fin (2 * k) → Fin (2 * k) → ℝ := fun i j =>
    (1 - σ) * pointDist ix0 iy0 i j + σ * pointDist iM iM i j
  have hStage4b_eq : applySteps T μ_colM collectVert = μ_two := by
    dsimp only [collectVert]; rw [hStage4b_app]
    ext i j; dsimp only [μ_colM, μ_two, pointDist_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i = iM
    · rw [hi]; simp only [ite_true, true_and]
      by_cases hj : j = iM
      · rw [hj]
        have hnot : iM ∉ nonMax := fun h => (hnonMax_mem iM).mp h rfl
        simp only [ite_true, hnot, ite_false, sub_zero]
        have htot : (nonMax.map rowWaste).sum + rowWaste iM = σ := by
          rw [hsum_nonMax rowWaste]; dsimp only [rowWaste]; rw [Finset.sum_comm]; exact hwaste_sum
        linarith
      · have hmem : j ∈ nonMax := (hnonMax_mem j).mpr hj
        simp [hj, hmem]
    · simp [hi]
  -- Stage 5: 4-step `O(√σ)` final merge
  obtain ⟨mergeSteps, hStage5_val, hStage5_app⟩ := final_four_step_merge
    hx01 hx1M hy01 hy1M hσ_pos hσ_lt1 hu_pos hu_lt1 hmean_x hmean_y
  let allSteps : List (EPGStep (2 * k)) :=
    [sCat] ++ distHoriz ++ distVert ++ iterSteps ++ collectHoriz ++ collectVert ++ mergeSteps
  refine ⟨allSteps, ?_, ?_⟩
  · dsimp only [allSteps]
    refine validEPGSteps_append ?_ ?_
    · refine validEPGSteps_append ?_ ?_
      · refine validEPGSteps_append ?_ ?_
        · refine validEPGSteps_append ?_ ?_
          · refine validEPGSteps_append ?_ ?_
            · refine validEPGSteps_append hStage1_val ?_
              rwa [hStage1_app]
            · rw [applySteps_append, hStage1_app, hStage2a_eq]; exact hStage2b_val
          · rw [applySteps_append, applySteps_append, hStage1_app, hStage2a_eq, hStage2b_eq]
            exact hStage3_val
        · rw [applySteps_append, applySteps_append, applySteps_append, hStage1_app, hStage2a_eq,
            hStage2b_eq, hStage3_app]
          exact hStage4a_val
      · rw [applySteps_append, applySteps_append, applySteps_append, applySteps_append, hStage1_app,
          hStage2a_eq, hStage2b_eq, hStage3_app, hStage4a_eq]
        exact hStage4b_val
    · rw [applySteps_append, applySteps_append, applySteps_append, applySteps_append,
        applySteps_append, hStage1_app, hStage2a_eq, hStage2b_eq, hStage3_app, hStage4a_eq,
        hStage4b_eq]
      exact hStage5_val
  · dsimp only [allSteps]
    rw [applySteps_append, applySteps_append, applySteps_append, applySteps_append,
      applySteps_append, applySteps_append, hStage1_app, hStage2a_eq, hStage2b_eq, hStage3_app,
      hStage4a_eq, hStage4b_eq, hStage5_app]

/-- Constructs the even-cardinality positive finite set `Sall : Finset ℝ` and parameters
`(δ0, σ, u, x0, y0, x1, y1, Mtop)` containing shifted `G`, catalyst points, and merge points. -/
private lemma build_epg_params {z ε : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hε : 0 < ε)
    {G : Finset ℝ} (hG_nn : ∀ x ∈ G, 0 ≤ x) (h0G : 0 ∈ G) (h1G : 1 ∈ G)
    (hαG : z + ε / 4 ∈ G) (hβG : 1 - z + ε / 4 ∈ G) :
    ∃ (δ0 σ u x0 y0 x1 y1 Mtop : ℝ) (Sall : Finset ℝ) (k : ℕ),
      2 ≤ k ∧ Sall.card = 2 * k ∧
      0 < δ0 ∧ δ0 ≤ ε / 4 ∧ 0 < σ ∧ σ < 1 ∧ 0 < u ∧ u < 1 ∧
      x0 = z + ε / 4 + δ0 ∧ y0 = 1 - z + ε / 4 + δ0 ∧
      x1 ≤ z + ε / 2 ∧ y1 ≤ 1 - z + ε / 2 ∧
      δ0 < 1 + δ0 ∧ 1 + δ0 < 2 ∧
      x0 < x1 ∧ x1 < Mtop ∧ y0 < y1 ∧ y1 < Mtop ∧
      ((1 - σ) * u + σ) * x1 = (1 - σ) * u * x0 + σ * Mtop ∧
      y1 = (1 - σ) * (1 - u) * y0 + ((1 - σ) * u + σ) * Mtop ∧
      (∀ x ∈ G, x + δ0 ∈ Sall) ∧
      δ0 ∈ Sall ∧ (1 + δ0) ∈ Sall ∧ (2 : ℝ) ∈ Sall ∧
      x0 ∈ Sall ∧ y0 ∈ Sall ∧ x1 ∈ Sall ∧ y1 ∈ Sall ∧ Mtop ∈ Sall ∧
      (∀ v ∈ Sall, δ0 ≤ v) ∧ (∀ v ∈ Sall, v ≤ Mtop) := by
  classical
  let δ0 : ℝ := min (ε / 8) (1 / 8)
  have hδ0_pos : 0 < δ0 := lt_min (by positivity) (by norm_num)
  have hδ0_eps : δ0 ≤ ε / 8 := min_le_left _ _
  have hδ0_eighth : δ0 ≤ 1 / 8 := min_le_right _ _
  let x0 : ℝ := z + ε / 4 + δ0
  let y0 : ℝ := 1 - z + ε / 4 + δ0
  have hx0_pos : 0 < x0 := by dsimp only [x0]; linarith
  have hy0_pos : 0 < y0 := by dsimp only [y0]; linarith
  let Gshift : Finset ℝ := G.image (fun x => x + δ0)
  have hGshift_ne : Gshift.Nonempty := ⟨δ0, Finset.mem_image.mpr ⟨0, h0G, by ring⟩⟩
  let Mtop : ℝ := max (Gshift.max' hGshift_ne) 2 + 1
  have hMtop_gt2 : 2 < Mtop := by
    dsimp only [Mtop]; linarith [le_max_right (Gshift.max' hGshift_ne) 2]
  have hMtop_gtG : ∀ x ∈ Gshift, x < Mtop := fun x hx => by
    have h1 := Finset.le_max' Gshift x hx
    dsimp only [Mtop]; linarith [le_max_left (Gshift.max' hGshift_ne) 2]
  have hx0_in_Gs : x0 ∈ Gshift := Finset.mem_image.mpr ⟨z + ε / 4, hαG, rfl⟩
  have hy0_in_Gs : y0 ∈ Gshift := Finset.mem_image.mpr ⟨1 - z + ε / 4, hβG, rfl⟩
  have hδ0_in_Gs : δ0 ∈ Gshift := Finset.mem_image.mpr ⟨0, h0G, by ring⟩
  have h1δ_in_Gs : 1 + δ0 ∈ Gshift := Finset.mem_image.mpr ⟨1, h1G, rfl⟩
  have hx0_lt_M : x0 < Mtop := hMtop_gtG x0 hx0_in_Gs
  have hy0_lt_M : y0 < Mtop := hMtop_gtG y0 hy0_in_Gs
  have hMtop_pos : 0 < Mtop := by linarith
  let u : ℝ := min (1 / 4) (ε / (32 * Mtop))
  have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
  have hu_le4 : u ≤ 1 / 4 := min_le_left _ _
  have hu_eps : u ≤ ε / (32 * Mtop) := min_le_right _ _
  let σ : ℝ := u ^ 2
  have hσ_pos : 0 < σ := sq_pos_of_pos hu_pos
  have hσ_le_u : σ ≤ u := by dsimp only [σ]; nlinarith
  have hσ_le16 : σ ≤ 1 / 16 := by dsimp only [σ]; nlinarith
  have h1mσ : 0 < 1 - σ := by linarith
  have h1mu : 0 < 1 - u := by linarith
  let x1 : ℝ := ((1 - σ) * u * x0 + σ * Mtop) / ((1 - σ) * u + σ)
  let y1 : ℝ := (1 - σ) * (1 - u) * y0 + ((1 - σ) * u + σ) * Mtop
  have hden_x1 : 0 < (1 - σ) * u + σ := by positivity
  have hx0_lt_x1 : x0 < x1 := by dsimp only [x1]; rw [lt_div_iff₀ hden_x1]; nlinarith
  have hx1_lt_M : x1 < Mtop := by
    dsimp only [x1]; rw [div_lt_iff₀ hden_x1]
    have hpos : 0 < (1 - σ) * u := mul_pos h1mσ hu_pos
    nlinarith
  have hy0_lt_y1 : y0 < y1 := by dsimp only [y1]; nlinarith
  have hy1_lt_M : y1 < Mtop := by
    dsimp only [y1]
    have hpos : 0 < (1 - σ) * (1 - u) := mul_pos h1mσ h1mu
    nlinarith
  have huM : u * Mtop ≤ ε / 32 := by
    have := (le_div_iff₀ (show 0 < 32 * Mtop by positivity)).mp hu_eps; linarith
  have hx1_le : x1 ≤ z + ε / 2 := by
    have hgap : x1 - x0 = σ * (Mtop - x0) / ((1 - σ) * u + σ) := by
      dsimp only [x1]; field_simp [hden_x1.ne']; ring
    have hstep1 : σ * (Mtop - x0) / ((1 - σ) * u + σ) ≤ σ * Mtop / ((1 - σ) * u) :=
      le_trans (div_le_div_of_nonneg_right (by nlinarith) hden_x1.le)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
    have hstep2 : σ * Mtop / ((1 - σ) * u) = u * Mtop / (1 - σ) := by
      dsimp only [σ]; field_simp [hu_pos.ne', h1mσ.ne']
    have hstep4 : u * Mtop / (1 - σ) ≤ ε / 8 := by rw [div_le_iff₀ h1mσ]; nlinarith
    dsimp only [x0] at hgap ⊢; linarith
  have hy1_le : y1 ≤ 1 - z + ε / 2 := by
    have hgap : y1 - y0 = ((1 - σ) * u + σ) * (Mtop - y0) := by dsimp only [y1]; ring
    have h1 : (1 - σ) * u + σ ≤ 2 * u := by nlinarith
    have h3 : ((1 - σ) * u + σ) * (Mtop - y0) ≤ 2 * u * Mtop := by nlinarith
    dsimp only [y0] at hgap h3 ⊢; linarith
  let Sraw : Finset ℝ := Gshift ∪ {2, Mtop, x1, y1}
  have hSraw_ge4 : 4 ≤ Sraw.card := by
    have hsub : ({δ0, 1 + δ0, 2, Mtop} : Finset ℝ) ⊆ Sraw := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Finset.mem_union_left _ hδ0_in_Gs
      · exact Finset.mem_union_left _ h1δ_in_Gs
      · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hcard4 : ({δ0, 1 + δ0, 2, Mtop} : Finset ℝ).card = 4 := by
      have h1 : δ0 ≠ 1 + δ0 := by linarith
      have h2 : δ0 ≠ 2 := by linarith
      have h3 : δ0 ≠ Mtop := by linarith
      have h4 : 1 + δ0 ≠ 2 := by linarith
      have h5 : 1 + δ0 ≠ Mtop := by linarith
      have h6 : 2 ≠ Mtop := hMtop_gt2.ne
      simp [h1, h2, h3, h4, h5, h6]
    rw [← hcard4]; exact Finset.card_le_card hsub
  let subMax : ℝ := max (max (Gshift.max' hGshift_ne) 2) (max x1 y1)
  have hsubMax_lt : subMax < Mtop :=
    max_lt (max_lt (hMtop_gtG _ (Finset.max'_mem _ _)) hMtop_gt2) (max_lt hx1_lt_M hy1_lt_M)
  let padPt : ℝ := (subMax + Mtop) / 2
  have hpad_gt : subMax < padPt := by dsimp only [padPt]; linarith
  have hpad_lt : padPt < Mtop := by dsimp only [padPt]; linarith
  let Sall : Finset ℝ := if Sraw.card % 2 = 0 then Sraw else insert padPt Sraw
  have hpad_not : padPt ∉ Sraw := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · have := le_trans (Finset.le_max' Gshift _ h1)
        (le_trans (le_max_left _ _) (le_max_left _ _) : Gshift.max' hGshift_ne ≤ subMax)
      linarith
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h | h | h | h
      · have : (2 : ℝ) ≤ subMax := le_trans (le_max_right _ _) (le_max_left _ _); linarith
      · linarith
      · have : x1 ≤ subMax := le_trans (le_max_left _ _) (le_max_right _ _); linarith
      · have : y1 ≤ subMax := le_trans (le_max_right _ _) (le_max_right _ _); linarith
  have hSall_even : Sall.card % 2 = 0 := by
    dsimp only [Sall]; split_ifs with hev
    · exact hev
    · rw [Finset.card_insert_of_notMem hpad_not]; omega
  let k : ℕ := Sall.card / 2
  have hk_card : Sall.card = 2 * k := by dsimp only [k]; omega
  have hk2 : 2 ≤ k := by
    have hge : 4 ≤ Sall.card := by
      dsimp only [Sall]; split_ifs
      · exact hSraw_ge4
      · rw [Finset.card_insert_of_notMem hpad_not]; omega
    omega
  have hSraw_sub : Sraw ⊆ Sall := by
    dsimp only [Sall]; split_ifs
    · exact Finset.Subset.refl _
    · exact Finset.subset_insert _ _
  have hSall_ge_δ0 : ∀ v ∈ Sall, δ0 ≤ v := by
    intro v hv
    have hraw : ∀ w ∈ Sraw, δ0 ≤ w := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1; linarith [hG_nn x hx]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl
        · linarith
        · linarith
        · have : δ0 ≤ x0 := by dsimp only [x0]; linarith
          linarith
        · have : δ0 ≤ y0 := by dsimp only [y0]; linarith
          linarith
    dsimp only [Sall] at hv; split_ifs at hv
    · exact hraw v hv
    · rcases Finset.mem_insert.mp hv with rfl | h2
      · have : (2 : ℝ) ≤ subMax := le_trans (le_max_right _ _) (le_max_left _ _); linarith
      · exact hraw v h2
  have hSall_le_Mtop : ∀ v ∈ Sall, v ≤ Mtop := by
    intro v hv
    have hraw : ∀ w ∈ Sraw, w ≤ Mtop := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact (hMtop_gtG w h1).le
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl | rfl <;> linarith
    dsimp only [Sall] at hv; split_ifs at hv
    · exact hraw v hv
    · rcases Finset.mem_insert.mp hv with rfl | h2
      · exact hpad_lt.le
      · exact hraw v h2
  have hx1_mean : ((1 - σ) * u + σ) * x1 = (1 - σ) * u * x0 + σ * Mtop := by
    dsimp only [x1]; exact mul_div_cancel₀ _ hden_x1.ne'
  have hδ0_eps4 : δ0 ≤ ε / 4 := by linarith only [hδ0_eps, hε]
  have hδ_lt_1δ : δ0 < 1 + δ0 := by linarith only []
  have h1δ_lt_2 : 1 + δ0 < 2 := by linarith only [hδ0_eighth]
  have hσ_lt1 : σ < 1 := lt_of_le_of_lt hσ_le16 (by norm_num)
  have hu_lt1 : u < 1 := lt_of_le_of_lt hu_le4 (by norm_num)
  exact ⟨δ0, σ, u, x0, y0, x1, y1, Mtop, Sall, k, hk2, hk_card,
    hδ0_pos, hδ0_eps4, hσ_pos, hσ_lt1, hu_pos, hu_lt1,
    rfl, rfl, hx1_le, hy1_le, hδ_lt_1δ, h1δ_lt_2,
    hx0_lt_x1, hx1_lt_M, hy0_lt_y1, hy1_lt_M, hx1_mean, rfl,
    fun x hx => hSraw_sub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)),
    hSraw_sub (Finset.mem_union_left _ hδ0_in_Gs),
    hSraw_sub (Finset.mem_union_left _ h1δ_in_Gs),
    hSraw_sub (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
    hSraw_sub (Finset.mem_union_left _ hx0_in_Gs),
    hSraw_sub (Finset.mem_union_left _ hy0_in_Gs),
    hSraw_sub (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))),
    hSraw_sub (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))),
    hSraw_sub (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
    hSall_ge_δ0, hSall_le_Mtop⟩

/-- Constructs the even-cardinality positive strictly monotone grid `T : Fin (2 * k) → ℝ` and
parameters `(δ0, σ, u)` containing shifted `G`, catalyst points, and final merge points. -/
private lemma build_epg_grid {z ε : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hε : 0 < ε)
    {G : Finset ℝ} (hG_nn : ∀ x ∈ G, 0 ≤ x) (h0G : 0 ∈ G) (h1G : 1 ∈ G)
    (hαG : z + ε / 4 ∈ G) (hβG : 1 - z + ε / 4 ∈ G) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (T : Fin (2 * k) → ℝ),
      StrictMono T ∧ (∀ r, 0 < T r) ∧
      ∃ (δ0 σ u : ℝ), 0 < δ0 ∧ δ0 ≤ ε / 4 ∧ 0 < σ ∧ σ < 1 ∧ 0 < u ∧ u < 1 ∧
      (∀ x ∈ G, ∃ r : Fin (2 * k), T r = x + δ0) ∧
      ∃ (iδ i1 i2 ix0 iy0 ix1 iy1 iM : Fin (2 * k)),
        T iδ = δ0 ∧ T i1 = 1 + δ0 ∧
        T ix0 = z + ε / 4 + δ0 ∧ T iy0 = 1 - z + ε / 4 + δ0 ∧
        T ix1 ≤ z + ε / 2 ∧ T iy1 ≤ 1 - z + ε / 2 ∧
        T iδ < T i1 ∧ T i1 < T i2 ∧
        (∀ r : Fin (2 * k), r ≠ iδ → T iδ < T r) ∧
        (∀ r : Fin (2 * k), r ≠ iM → T r < T iM) ∧
        T ix0 < T ix1 ∧ T ix1 < T iM ∧ T iy0 < T iy1 ∧ T iy1 < T iM ∧
        ((1 - σ) * u + σ) * T ix1 = (1 - σ) * u * T ix0 + σ * T iM ∧
        T iy1 = (1 - σ) * (1 - u) * T iy0 + ((1 - σ) * u + σ) * T iM := by
  obtain ⟨δ0, σ, u, x0, y0, x1, y1, Mtop, Sall, k, hk2, hk_card,
    hδ0_pos, hδ0_eps, hσ_pos, hσ_lt1, hu_pos, hu_lt1, hx0_eq, hy0_eq,
    hx1_le, hy1_le, hδ_lt_1δ, h1δ_lt_2, hx0_lt_x1, hx1_lt_M, hy0_lt_y1, hy1_lt_M,
    hx1_mean, hy1_mean, hG_in_S, hδ0_in, h1δ_in, h2_in, hx0_in, hy0_in, hx1_in, hy1_in,
    hM_in, hS_ge, hS_le⟩ :=
    build_epg_params hz0 hz1 hε hG_nn h0G h1G hαG hβG
  let emb := Sall.orderEmbOfFin hk_card
  let T : Fin (2 * k) → ℝ := fun r => emb r
  have hT_mono : StrictMono T := emb.strictMono
  have hT_mem : ∀ r, T r ∈ Sall := fun r => Finset.orderEmbOfFin_mem Sall hk_card r
  have hT_pos : ∀ r, 0 < T r := fun r => lt_of_lt_of_le hδ0_pos (hS_ge _ (hT_mem r))
  have hT_surj : ∀ v ∈ Sall, ∃ r : Fin (2 * k), T r = v := fun v hv => by
    have hrange := Finset.range_orderEmbOfFin Sall hk_card
    exact (by rw [hrange]; exact hv : v ∈ Set.range emb)
  obtain ⟨iδ, hiδ⟩ := hT_surj δ0 hδ0_in
  obtain ⟨i1, hi1⟩ := hT_surj (1 + δ0) h1δ_in
  obtain ⟨i2, hi2⟩ := hT_surj 2 h2_in
  obtain ⟨ix0, hix0⟩ := hT_surj x0 hx0_in
  obtain ⟨iy0, hiy0⟩ := hT_surj y0 hy0_in
  obtain ⟨ix1, hix1⟩ := hT_surj x1 hx1_in
  obtain ⟨iy1, hiy1⟩ := hT_surj y1 hy1_in
  obtain ⟨iM, hiM⟩ := hT_surj Mtop hM_in
  refine ⟨k, hk2, T, hT_mono, hT_pos, δ0, σ, u, hδ0_pos, hδ0_eps, hσ_pos, hσ_lt1,
    hu_pos, hu_lt1, fun x hx => hT_surj (x + δ0) (hG_in_S x hx),
    iδ, i1, i2, ix0, iy0, ix1, iy1, iM, hiδ, hi1,
    hix0.trans hx0_eq, hiy0.trans hy0_eq,
    by rw [hix1]; exact hx1_le, by rw [hiy1]; exact hy1_le,
    by rw [hiδ, hi1]; exact hδ_lt_1δ, by rw [hi1, hi2]; exact h1δ_lt_2,
    fun r hr => by
      rw [hiδ]
      exact lt_of_le_of_ne (hS_ge _ (hT_mem r))
        (fun h => hr (hT_mono.injective (by rw [hiδ, h]))),
    fun r hr => by
      rw [hiM]
      exact lt_of_le_of_ne (hS_le _ (hT_mem r))
        (fun h => hr (hT_mono.injective (by rw [hiM, h]))),
    by rw [hix0, hix1]; exact hx0_lt_x1, by rw [hix1, hiM]; exact hx1_lt_M,
    by rw [hiy0, hiy1]; exact hy0_lt_y1, by rw [hiy1, hiM]; exact hy1_lt_M,
    by rw [hix1, hix0, hiM]; exact hx1_mean,
    by rw [hiy1, hiy0, hiM]; exact hy1_mean⟩

/-! ### Main Theorem: Unbalanced EPG Existence (`exists_epg`) -/

public section

/-- **Unbalanced Explicit Point Game (EPG) Existence**: for every bias `z ∈ (0, 1)` and tolerance
`ε > 0`, there exist `k ≥ 2`, a strictly increasing positive grid `T : Fin (2 * k) → ℝ`, grid
indices `iδ, i1, ix, iy : Fin (2 * k)` with `T iδ ≤ ε / 4`, `T i1 = 1 + T iδ`,
`T ix ≤ z + ε / 2`, `T iy ≤ 1 - z + ε / 2`, and a finite list of valid interlacing EPG steps
transforming `initDist z iδ i1` into `pointDist ix iy` with all intermediate distributions
nonnegative. -/
theorem exists_epg {z ε : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hε : 0 < ε) :
    ∃ (k : ℕ) (_ : 2 ≤ k) (T : Fin (2 * k) → ℝ),
      StrictMono T ∧ (∀ r, 0 < T r) ∧
      ∃ (iδ i1 ix iy : Fin (2 * k)),
        T iδ ≤ ε / 4 ∧ T i1 = 1 + T iδ ∧ T ix ≤ z + ε / 2 ∧ T iy ≤ 1 - z + ε / 2 ∧
        ∃ steps : List (EPGStep (2 * k)),
          ValidEPGSteps T (initDist z iδ i1) steps ∧
          applySteps T (initDist z iδ i1) steps = pointDist ix iy := by
  obtain ⟨G, hG_nn, h0G, h1G, hαG, hβG, H, V, hH_ebm, hV_ebm, hHV_sum⟩ :=
    exists_tipg hz0 hz1 (show 0 < ε / 4 by positivity)
  obtain ⟨k, hk2, T, hT_mono, hT_pos, δ0, σ, u, hδ0_pos, hδ0_eps, hσ_pos, hσ_lt1, hu_pos, hu_lt1,
    hG_in_T, iδ, i1, i2, ix0, iy0, ix1, iy1, iM, hiδ, hi1, hix0, hiy0, hix1_le, hiy1_le,
    hTiδ_lt_i1, hTi1_lt_i2, hiδ_min, hiM_max, hx01, hx1M, hy01, hy1M, hmean_x, hmean_y⟩ :=
    build_epg_grid hz0 hz1 hε hG_nn h0G h1G hαG hβG
  obtain ⟨allSteps, hval, happ⟩ := epg_on_grid hk2 hT_mono hT_pos hz0 hz1 hδ0_pos hσ_pos hσ_lt1
    hu_pos hu_lt1 h0G h1G hαG hβG hG_in_T hH_ebm hV_ebm hHV_sum hiδ hi1 hix0 hiy0 hTiδ_lt_i1
    hTi1_lt_i2 hiδ_min hiM_max hx01 hx1M hy01 hy1M hmean_x hmean_y
  exact ⟨k, hk2, T, hT_mono, hT_pos, iδ, i1, ix1, iy1,
    by rw [hiδ]; exact hδ0_eps, by rw [hi1, hiδ], hix1_le, hiy1_le, allSteps, hval, happ⟩

end

end Papers.arxiv_2507_04015
