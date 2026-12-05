module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.MonotoneShiftEdge
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Monotone Cycle Connectivity (`hom1_cyclic_of_all_shiftExtend`)

This helper module proves the full cyclicity theorem for `Hom_1(C, D)` when `m > n ≥ 3`,
`D` is strongly non-contractible, and `σ^i(D) y_i ≤* C` holds for all `i : ZMod n`, via the
backward-greedy selection chain (`greedy_backward_chain`) and forward comparison with `shiftUpEdge`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

private lemma transGen_of_reflTransGen_of_transGen {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.ReflTransGen R a b) (h2 : Relation.TransGen R b c) :
    Relation.TransGen R a c := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl => exact h2
  | head had _ ih => exact .head had ih

private lemma transGen_of_transGen_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b c : α}
    (h1 : Relation.TransGen R a b) (h2 : Relation.ReflTransGen R b c) :
    Relation.TransGen R a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hbc ih => exact .tail ih hbc

private lemma reflTransGen_mono {α : Type*} {R R' : α → α → Prop}
    (himp : ∀ a b, R a b → R' a b) {a b : α} (h : Relation.ReflTransGen R a b) :
    Relation.ReflTransGen R' a b := by
  induction h with
  | refl => exact .refl
  | @tail _ c _ hbc ih => exact .tail ih (himp _ c hbc)

private lemma phiMax_congr {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym) {i j : ZMod n} (hij : i = j)
    (hi : Nonempty (SelectionSubword x y 1 i)) (hj : Nonempty (SelectionSubword x y 1 j)) :
    phiMax hm hn x y i hi = phiMax hm hn x y j hj := by
  subst hij; rfl

/-! ### Backward-Greedy Selection Chain and Full `Hom_1(C, D)` Cyclicity -/

private def IsGreedySuffix {m n : ℕ}
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (k : ZMod n) (β : SelectionSubword x y 1 k) : Prop :=
  ∀ t : ℕ, (ht1 : t + 1 < 1 * n) → ∀ u : Fin m,
    β.1 ⟨t, by omega⟩ < u → u < β.1 ⟨t + 1, ht1⟩ →
    ¬ (y (k + (t : ZMod n))).leStar (x (u.val : ZMod m))

private lemma isGreedySuffix_selMax {m n : ℕ}
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (r : ZMod n) (hne : Nonempty (SelectionSubword x y 1 r)) :
    IsGreedySuffix x y r (selMax hne) := by
  intro t ht1 u hu1 hu2 hmatch
  let α := selMax hne
  let f : Fin (1 * n) → Fin m := fun s ↦ if s = ⟨t, by omega⟩ then u else α.1 s
  have hsm : StrictMono f := by
    intro a b hab
    simp only [f]
    split_ifs with ha hb hb
    · rw [ha, hb] at hab; exact absurd rfl (ne_of_lt hab)
    · rw [ha] at hab
      have hlt_t1 : ⟨t + 1, ht1⟩ ≤ b := Fin.le_def.mpr (by change t + 1 ≤ b.val; exact hab)
      exact lt_of_lt_of_le hu2 (α.1.strictMono.monotone hlt_t1)
    · rw [hb] at hab
      exact lt_trans (α.1.strictMono hab) hu1
    · exact α.1.strictMono hab
  let γ : SelectionSubword x y 1 r :=
    ⟨OrderEmbedding.ofStrictMono f hsm, fun s ↦ by
      change (repeatStr 1 (shiftStr r y) s).leStar (x ((f s).val : ZMod m))
      simp only [f]
      split_ifs with hs
      · rw [hs, repeatStr_apply, shiftStr_apply]; exact hmatch
      · exact α.2 s⟩
  have hle := le_selMax hne γ ⟨t, by omega⟩
  have hγt : γ.1 ⟨t, by omega⟩ = u := by simp [γ, f]
  rw [hγt] at hle
  exact not_lt_of_ge hle hu1

private lemma greedy_backward_chain {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (r : ZMod n) (β₀ : SelectionSubword x y 1 r)
    (hg₀ : IsGreedySuffix x y r β₀) :
    ∃ (k : ZMod n) (β : SelectionSubword x y 1 k),
      IsGreedySuffix x y k β ∧
      (∀ c : Fin m, c < β.1 ⟨0, by omega⟩ → ¬ (y (k - 1)).leStar (x (c.val : ZMod m))) ∧
      Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
        (homOfSelection hm hn (le_refl 1) k β)
        (homOfSelection hm hn (le_refl 1) r β₀) := by
  have hrec : ∀ N : ℕ, ∀ (k : ZMod n) (β : SelectionSubword x y 1 k),
      (β.1 ⟨0, by omega⟩).val ≤ N →
      IsGreedySuffix x y k β →
      ∃ (k' : ZMod n) (β' : SelectionSubword x y 1 k'),
        IsGreedySuffix x y k' β' ∧
        (∀ c : Fin m, c < β'.1 ⟨0, by omega⟩ → ¬ (y (k' - 1)).leStar (x (c.val : ZMod m))) ∧
        Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
          (homOfSelection hm hn (le_refl 1) k' β')
          (homOfSelection hm hn (le_refl 1) k β) := by
    intro N
    induction N with
    | zero =>
      intro k β hle hg
      refine ⟨k, β, hg, fun c hc _ ↦ ?_, .refl⟩
      have hc' : c.val < (β.1 ⟨0, by omega⟩).val := hc
      omega
    | succ N ih =>
      intro k β hle hg
      classical
      let S : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦
        c < β.1 ⟨0, by omega⟩ ∧ (y (k - 1)).leStar (x (c.val : ZMod m))
      by_cases hS : S.Nonempty
      · let c := S.max' hS
        have hc_mem := Finset.mem_filter.mp (S.max'_mem hS)
        have hc_lt : c < β.1 ⟨0, by omega⟩ := hc_mem.2.1
        have hc_match : (y (k - 1)).leStar (x (c.val : ZMod m)) := hc_mem.2.2
        let f' : Fin (1 * n) → Fin m := fun s ↦
          if hs : s.val = 0 then c else β.1 ⟨s.val - 1, by omega⟩
        have hf'_sm : StrictMono f' := by
          intro a b hab
          have hab' : a.val < b.val := hab
          simp only [f']
          split_ifs with ha hb hb
          · omega
          · rcases Nat.eq_or_lt_of_le (by omega : 0 ≤ b.val - 1) with hb0 | hb0
            · have hbe : (⟨b.val - 1, by omega⟩ : Fin (1 * n)) = ⟨0, by omega⟩ :=
                Fin.ext hb0.symm
              rw [hbe]; exact hc_lt
            · exact lt_trans hc_lt (β.1.strictMono (Fin.lt_def.mpr hb0))
          · omega
          · exact β.1.strictMono (Fin.lt_def.mpr (by change a.val - 1 < b.val - 1; omega))
        let β' : SelectionSubword x y 1 (k - 1) :=
          ⟨OrderEmbedding.ofStrictMono f' hf'_sm, fun s ↦ by
            change (repeatStr 1 (shiftStr (k - 1) y) s).leStar (x ((f' s).val : ZMod m))
            rw [repeatStr_apply, shiftStr_apply]
            simp only [f']
            split_ifs with hs
            · rw [hs, Nat.cast_zero, add_zero]; exact hc_match
            · have hβs := β.2 ⟨s.val - 1, by omega⟩
              rw [repeatStr_apply, shiftStr_apply] at hβs
              convert hβs using 2
              have h1 : s.val = 1 + (s.val - 1) := by omega
              conv_lhs => rw [h1]
              push_cast; ring⟩
        have hg' : IsGreedySuffix x y (k - 1) β' := by
          intro t ht1 u hu1 hu2 hmatch
          change f' ⟨t, by omega⟩ < u at hu1
          change u < f' ⟨t + 1, ht1⟩ at hu2
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · simp only [f', ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
              Nat.add_sub_cancel] at hu1 hu2
            rw [Nat.cast_zero, add_zero] at hmatch
            have hmem : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2, hmatch⟩
            exact not_lt_of_ge (S.le_max' u hmem) hu1
          · have htf : t ≠ 0 := by omega
            have ht1f : t + 1 ≠ 0 := by omega
            simp only [f', htf, ht1f, ↓reduceDIte, Nat.add_sub_cancel] at hu1 hu2
            have hu2' : u < β.1 ⟨(t - 1) + 1, by omega⟩ := by
              convert hu2 using 2; ext; dsimp; omega
            have hmatch' : (y (k + ((t - 1 : ℕ) : ZMod n))).leStar (x (u.val : ZMod m)) := by
              convert hmatch using 2
              have h1 : t = 1 + (t - 1) := by omega
              conv_rhs => rw [h1]
              push_cast; ring
            exact hg (t - 1) (by omega) u hu1 hu2' hmatch'
        have hb_lt : (β.1 ⟨1 * n - 1, by omega⟩).val < m := (β.1 ⟨1 * n - 1, by omega⟩).isLt
        have hb_gt : (β'.1 ⟨1 * n - 1, by omega⟩).val < (β.1 ⟨1 * n - 1, by omega⟩).val := by
          change (f' ⟨1 * n - 1, by omega⟩).val < _
          have hne0 : 1 * n - 1 ≠ 0 := by omega
          simp only [f', hne0, ↓reduceDIte]
          exact Fin.lt_def.mp (β.1.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
        have hb_match : (y (k - 1)).leStar (x ((β.1 ⟨1 * n - 1, by omega⟩).val : ZMod m)) := by
          have hβl := β.2 ⟨1 * n - 1, by omega⟩
          rw [repeatStr_apply, shiftStr_apply] at hβl
          convert hβl using 2
          dsimp only
          have h1n : ((1 * n - 1 : ℕ) : ZMod n) + 1 = ((1 * n : ℕ) : ZMod n) := by
            have h1 : (1 * n - 1) + 1 = 1 * n := by omega
            calc ((1 * n - 1 : ℕ) : ZMod n) + 1 = ((1 * n - 1 + 1 : ℕ) : ZMod n) := by
                  push_cast; ring
              _ = ((1 * n : ℕ) : ZMod n) := by rw [h1]
          have h0 : ((1 * n : ℕ) : ZMod n) = 0 := by simp
          apply add_right_cancel (b := (1 : ZMod n))
          calc k - 1 + 1 = k := sub_add_cancel k 1
            _ = k + ((1 * n : ℕ) : ZMod n) := by rw [h0, add_zero]
            _ = k + ((1 * n - 1 : ℕ) : ZMod n) + 1 := by rw [← h1n, add_assoc]
        obtain ⟨α', hα'_eq, hup⟩ := shiftUpEdge hm hn (k - 1) β'
          (β.1 ⟨1 * n - 1, by omega⟩).val hb_lt hb_gt hb_match
        have hα'_hom : homOfSelection hm hn (le_refl 1) ((k - 1) + 1) α' =
            homOfSelection hm hn (le_refl 1) k β := by
          have ht_eq : ∀ t : Fin (1 * n), (α'.1 t).val = (β.1 t).val := by
            intro t
            rw [hα'_eq t]
            split_ifs with ht
            · change (f' ⟨t.val + 1, ht⟩).val = _
              simp only [f', show t.val + 1 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel]
            · have ht_last : t = ⟨1 * n - 1, by omega⟩ :=
                Fin.ext (by have := t.isLt; dsimp; omega)
              rw [ht_last]
          ext u
          simp only [homOfSelection_apply, sub_add_cancel]
          have hfilt : (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val) =
              Finset.univ.filter fun t : Fin (1 * n) ↦ (β.1 t).val < u.val := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht_eq t]
          rw [hfilt]
        rw [hα'_hom] at hup
        have hstep_edge : (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
            (homOfSelection hm hn (le_refl 1) (k - 1) β')
            (homOfSelection hm hn (le_refl 1) k β) :=
          ⟨homOfSelection_homWind hm hn (le_refl 1) (k - 1) β',
           homOfSelection_homWind hm hn (le_refl 1) k β, hup.1⟩
        have hc_le : (β'.1 ⟨0, by omega⟩).val ≤ N := by
          change c.val ≤ N
          have hlt' : c.val < (β.1 ⟨0, by omega⟩).val := hc_lt
          omega
        obtain ⟨k', β'', hg'', hW'', hreach⟩ := ih (k - 1) β' hc_le hg'
        exact ⟨k', β'', hg'', hW'', Relation.ReflTransGen.trans hreach (.single hstep_edge)⟩
      · refine ⟨k, β, hg, fun c hc hmatch ↦ hS ⟨c, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hc, hmatch⟩⟩, .refl⟩
  exact hrec (β₀.1 ⟨0, by omega⟩).val r β₀ le_rfl hg₀

private lemma phiMax_walk_shift {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hne : ∀ i : ZMod n, Nonempty (SelectionSubword x y 1 i))
    (hall : ∀ i : ZMod n, SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)))
    (i k : ZMod n) :
    Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      (phiMax hm hn x y i (hne i)) (phiMax hm hn x y k (hne k)) := by
  have hstep : ∀ j : ZMod n,
      Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
        (phiMax hm hn x y j (hne j)) (phiMax hm hn x y (j + 1) (hne (j + 1))) := by
    intro j
    obtain ⟨ψ', hup, hinc', hw', hz'⟩ := (fact_3_6_mon_red_easy hm hn x y j (hne j)).mpr (hall j)
    have hconn := (fact_3_5_mon_fiber_connected hm hn x y (j + 1) (hne (j + 1)) ψ' hinc' hw' hz').2
    have h1 : (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
        (phiMax hm hn x y j (hne j)) ψ' :=
      ⟨homOfSelection_homWind hm hn (le_refl 1) j (selMin (hne j)), hw', hup.1⟩
    exact Relation.ReflTransGen.head h1
      (reflTransGen_mono (fun _ _ huv ↦ ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩) hconn)
  have hnat : ∀ d : ℕ,
      Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
        (phiMax hm hn x y i (hne i))
        (phiMax hm hn x y (i + (d : ZMod n)) (hne (i + (d : ZMod n)))) := by
    intro d
    induction d with
    | zero =>
      rw [phiMax_congr hm hn x y (by simp : i + ((0 : ℕ) : ZMod n) = i) _ (hne i)]
    | succ d ih =>
      have hcast : i + ((d + 1 : ℕ) : ZMod n) = (i + (d : ZMod n)) + 1 := by push_cast; ring
      have hs := hstep (i + (d : ZMod n))
      rw [phiMax_congr hm hn x y hcast (hne _) (hne _)]
      exact Relation.ReflTransGen.trans ih hs
  have hd := hnat (k - i).val
  have heq : i + ((k - i).val : ZMod n) = k := by rw [ZMod.natCast_zmod_val]; ring
  rwa [phiMax_congr hm hn x y heq (hne _) (hne k)] at hd

/-- Full Section 3 cyclicity engine: for `m > n ≥ 3` and strongly non-contractible `D`, if
`σ^i(D) y_i ≤* C` holds for EVERY `i : ZMod n`, then `Hom_1(C, D)` is a single cyclic
component (`IsCyclicSubgraph`). -/
theorem hom1_cyclic_of_all_shiftExtend {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (_hlt : n < m)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (hall : ∀ i : ZMod n,
      SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m))) :
    IsCyclicSubgraph {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y) | homWind φ = 1} := by
  have hne : ∀ j : ZMod n, Nonempty (SelectionSubword x y 1 j) := by
    intro j
    obtain ⟨γ, hγ⟩ := hall j
    refine ⟨⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * n) ↦ γ ⟨t.val, by omega⟩)
      (fun a b hab ↦ γ.strictMono (Fin.lt_def.mpr hab)), fun t ↦ ?_⟩⟩
    have ht := hγ ⟨t.val, by omega⟩
    rw [repeatStrPlusOne_apply] at ht
    change (repeatStr 1 (shiftStr j y) t).leStar _
    rwa [repeatStr_apply, shiftStr_apply]
  intro φ hφ ψ hψ
  have hφ_pos := homIncrease_pos_of_homWind_one hn hφ
  let φ_push := monotonePushUp hn φ hφ_pos
  have hφ_up := reflTransGen_wind1_of_up hn hnc (monotonePushUp_reachable hm hn φ hφ_pos) hφ
  let i := φ_push 0
  have hφ_inc := monotonePushUp_isIncreasingHom hn φ hφ_pos
  have hφ_w : homWind φ_push = 1 := (monotonePushUp_homWind hn φ hφ_pos).trans hφ
  have hφ_max : Relation.ReflTransGen
      (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      φ_push (phiMax hm hn x y i (hne i)) :=
    reflTransGen_mono (fun _ _ huv ↦ ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩)
      (fact_3_5_mon_fiber_connected hm hn x y i (hne i) φ_push hφ_inc hφ_w rfl).2
  obtain ⟨ψ₀, hψ₀_inc, hψ₀_w, hψ₀_ψ⟩ := monotonePushDown hm hn hnc ψ hψ
  let r := ψ₀ 0
  have hmin_ψ₀ : Relation.ReflTransGen
      (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      (phiMin hm hn x y r (hne r)) ψ₀ :=
    reflTransGen_mono (fun _ _ huv ↦ ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩)
      (fact_3_5_mon_fiber_connected hm hn x y r (hne r) ψ₀ hψ₀_inc hψ₀_w rfl).1
  obtain ⟨k, β, hg, hW, hβ_min⟩ :=
    greedy_backward_chain hm hn x y r (selMax (hne r)) (isGreedySuffix_selMax x y r (hne r))
  have hmax_walk := phiMax_walk_shift hm hn x y hne hall i (k - 1)
  obtain ⟨γ, hγ⟩ := hall (k - 1)
  let α0 : SelectionSubword x y 1 (k - 1) :=
    ⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * n) ↦ γ ⟨t.val, by omega⟩)
      (fun a b hab ↦ γ.strictMono (Fin.lt_def.mpr hab)), fun t ↦ by
      have ht := hγ ⟨t.val, by omega⟩
      rw [repeatStrPlusOne_apply] at ht
      change (repeatStr 1 (shiftStr (k - 1) y) t).leStar _
      rwa [repeatStr_apply, shiftStr_apply]⟩
  let αM := selMin (hne (k - 1))
  let b := (γ ⟨1 * n, by omega⟩).val
  have hb_lt : b < m := (γ ⟨1 * n, by omega⟩).isLt
  have hb_gt : (αM.1 ⟨1 * n - 1, by omega⟩).val < b := by
    have hle1 : (αM.1 ⟨1 * n - 1, by omega⟩).val ≤ (α0.1 ⟨1 * n - 1, by omega⟩).val :=
      selMin_le (hne (k - 1)) α0 ⟨1 * n - 1, by omega⟩
    have hlt1 : (γ ⟨1 * n - 1, by omega⟩).val < (γ ⟨1 * n, by omega⟩).val :=
      Fin.lt_def.mp (γ.strictMono (Fin.lt_def.mpr (by change 1 * n - 1 < 1 * n; omega)))
    change (αM.1 ⟨1 * n - 1, by omega⟩).val ≤ (γ ⟨1 * n - 1, by omega⟩).val at hle1
    omega
  have hb_match : (y (k - 1)).leStar (x (b : ZMod m)) := by
    have ht := hγ ⟨1 * n, by omega⟩
    rw [repeatStrPlusOne_apply] at ht
    have hzero : ((1 * n : ℕ) : ZMod n) = 0 := by simp
    rwa [hzero, add_zero] at ht
  obtain ⟨α', hα'_eq, hup_step⟩ := shiftUpEdge hm hn (k - 1) αM b hb_lt hb_gt hb_match
  let α'' : SelectionSubword x y 1 k :=
    ⟨α'.1, fun t ↦ by
      have ht := α'.2 t
      rw [repeatStr_apply, shiftStr_apply] at ht ⊢
      have heq : k - 1 + 1 + (t.val : ZMod n) = k + (t.val : ZMod n) := by ring
      rwa [heq] at ht⟩
  have hα''_hom : homOfSelection hm hn (le_refl 1) k α'' =
      homOfSelection hm hn (le_refl 1) ((k - 1) + 1) α' := by
    ext u
    change k + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card : ZMod n) =
      (k - 1 + 1) +
        ((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card : ZMod n)
    congr 1
    exact (sub_add_cancel k 1).symm
  have hup_step' : (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      (phiMax hm hn x y (k - 1) (hne (k - 1))) (homOfSelection hm hn (le_refl 1) k α'') := by
    rw [hα''_hom]
    exact ⟨homOfSelection_homWind hm hn (le_refl 1) (k - 1) αM,
      homOfSelection_homWind hm hn (le_refl 1) ((k - 1) + 1) α', hup_step.1⟩
  have hind_le : ∀ t : ℕ, (ht : t < 1 * n - 1) → β.1 ⟨t, by omega⟩ < αM.1 ⟨t + 1, by omega⟩ := by
    intro t ht
    induction t with
    | zero =>
      have hnot_lt : ¬ αM.1 ⟨0, by omega⟩ < β.1 ⟨0, by omega⟩ := by
        intro hlt_c
        have hmatch0 := αM.2 ⟨0, by omega⟩
        rw [repeatStr_apply, shiftStr_apply, Nat.cast_zero, add_zero] at hmatch0
        exact hW (αM.1 ⟨0, by omega⟩) hlt_c hmatch0
      have hle0 : β.1 ⟨0, by omega⟩ ≤ αM.1 ⟨0, by omega⟩ := le_of_not_gt hnot_lt
      exact lt_of_le_of_lt hle0 (αM.1.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    | succ t ih =>
      have hlt_prev := ih (by omega)
      have hmatch_t1 := αM.2 ⟨t + 1, by omega⟩
      rw [repeatStr_apply, shiftStr_apply] at hmatch_t1
      have hidx : k - 1 + ((⟨t + 1, by omega⟩ : Fin (1 * n)).val : ZMod n) = k + (t : ZMod n) := by
        dsimp only [Fin.val_mk]; push_cast; ring
      rw [hidx] at hmatch_t1
      have hnot_lt : ¬ αM.1 ⟨t + 1, by omega⟩ < β.1 ⟨t + 1, by omega⟩ := by
        intro hlt_u
        exact hg t (by omega) (αM.1 ⟨t + 1, by omega⟩) hlt_prev hlt_u hmatch_t1
      have hle_t1 : β.1 ⟨t + 1, by omega⟩ ≤ αM.1 ⟨t + 1, by omega⟩ := le_of_not_gt hnot_lt
      exact lt_of_le_of_lt hle_t1 (αM.1.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hβ_le_α'' : ∀ t : Fin (1 * n), β.1 t ≤ α''.1 t := by
    intro t
    change β.1 t ≤ α'.1 t
    rw [hα'_eq t]
    split_ifs with ht
    · exact le_of_lt (hind_le t.val (by omega))
    · have ht_eq : t.val = 1 * n - 1 := by have := t.isLt; omega
      have hlast_le : (β.1 ⟨1 * n - 1, by omega⟩).val ≤ (αM.1 ⟨1 * n - 1, by omega⟩).val := by
        have hprev := hind_le (1 * n - 2) (by omega)
        have hmatch_last := αM.2 ⟨1 * n - 1, by omega⟩
        rw [repeatStr_apply, shiftStr_apply] at hmatch_last
        have hidx : k - 1 + ((⟨1 * n - 1, by omega⟩ : Fin (1 * n)).val : ZMod n) =
            k + ((1 * n - 2 : ℕ) : ZMod n) := by
          dsimp only [Fin.val_mk]
          have h1 : 1 * n - 1 = 1 + (1 * n - 2) := by omega
          rw [h1]; push_cast; ring
        rw [hidx] at hmatch_last
        have hnot_lt : ¬ αM.1 ⟨1 * n - 1, by omega⟩ < β.1 ⟨1 * n - 1, by omega⟩ := by
          intro hlt_u
          have hprev' : β.1 ⟨1 * n - 2, by omega⟩ < αM.1 ⟨1 * n - 1, by omega⟩ := by
            convert hprev using 2; ext; dsimp; omega
          have hlt_u' : αM.1 ⟨1 * n - 1, by omega⟩ < β.1 ⟨(1 * n - 2) + 1, by omega⟩ := by
            convert hlt_u using 2; ext; dsimp; omega
          exact hg (1 * n - 2) (by omega) (αM.1 ⟨1 * n - 1, by omega⟩) hprev' hlt_u' hmatch_last
        exact le_of_not_gt hnot_lt
      have hβt_eq : β.1 t = β.1 ⟨1 * n - 1, by omega⟩ := by congr 1; exact Fin.ext ht_eq
      change (β.1 t).val ≤ b
      rw [hβt_eq]
      omega
  have hα''_β : Relation.ReflTransGen
      (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      (homOfSelection hm hn (le_refl 1) k α'') (homOfSelection hm hn (le_refl 1) k β) :=
    reflTransGen_mono (fun _ _ huv ↦ ⟨huv.2.2.2.1, huv.2.2.2.2.1, huv.1.1⟩)
      (mon_fiber_path_of_le hm hn (le_refl 1) k β α'' hβ_le_α'')
  have hφ_to_k1 := Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hφ_up hφ_max) hmax_walk
  have h_mid : Relation.TransGen
      (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      φ (homOfSelection hm hn (le_refl 1) k α'') :=
    transGen_of_reflTransGen_of_transGen hφ_to_k1 (.single hup_step')
  have hα''_to_ψ : Relation.ReflTransGen
      (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b)
      (homOfSelection hm hn (le_refl 1) k α'') ψ :=
    Relation.ReflTransGen.trans hα''_β
      (Relation.ReflTransGen.trans hβ_min (Relation.ReflTransGen.trans hmin_ψ₀ hψ₀_ψ))
  exact transGen_of_transGen_of_reflTransGen h_mid hα''_to_ψ

end Papers.arxiv_2501_01599
