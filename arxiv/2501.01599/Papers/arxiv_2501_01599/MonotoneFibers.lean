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

public import Papers.arxiv_2501_01599.Defs
public import Papers.arxiv_2501_01599.Tools
public import Papers.arxiv_2501_01599.MonotoneFibersReach
public import Papers.arxiv_2501_01599.MonotoneFibersEdge

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Monotone Fiber Theory (`Fact 3.1`, `Fact 3.5`, `Fact 3.6`, `Proposition 3.7`)

This module exports the complete Section 3 monotone fiber toolkit of `arXiv:2501.01599` from
`MonotoneFibersBase`, `MonotoneFibersOrder`, `MonotoneFibersRedEasy`, `MonotoneFibersLift`,
`MonotoneFibersReach`, and `MonotoneFibersEdge`, and proves:
- `inMonPlus` (`Mon_1^+(C, D; i)`) partition and lift API,
- `no_up_edge_from_phiMax`: when `m > n` and `σ^i(D) y_i ≰* C`, `Φ_i^M` has no up edges at all,
- `prop_3_7_mon_reduction` (`\label{MonReduction}`, `main.tex:582-615`): for `m > n` and strongly
  non-contractible `D`, there is an up edge out of `Mon_1^+(C, D; i)` (and from `Mon_1(C, D; i)`
  to `Mon_1(C, D; i + 1)`) if and only if `σ^i(D) y_i ≤* C`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Partition `Mon_1^+(C, D; i)` and Lift-Count Comparison Helpers -/

/-- Membership in `Mon_1^+(C, D; i)`: `φ` has wind `1` and its canonical monotone push-up
maps `0` to `i`. -/
def inMonPlus {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (i : ZMod n) (φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) : Prop :=
  ∃ hinc : 0 < homIncrease φ, homWind φ = 1 ∧ monotonePushUp hn φ hinc 0 = i

theorem homIncrease_pos_of_homWind_one {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hw : homWind φ = 1) :
    0 < homIncrease φ := by
  have hmul := homIncrease_eq_homWind_mul hn φ
  rw [hw, one_mul] at hmul
  omega

theorem inMonPlus_of_mon {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} (i : ZMod n)
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (hw : homWind φ = 1) (hz : φ 0 = i) :
    inMonPlus hn i φ := by
  have hpos := homIncrease_pos_of_homWind_one hn hw
  refine ⟨hpos, hw, ?_⟩
  rw [monotonePushUp_eq_self_of_isIncreasingHom hn φ hpos hinc, hz]

theorem inMonPlus_unique {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {i j : ZMod n}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hi : inMonPlus hn i φ) (hj : inMonPlus hn j φ) : i = j := by
  rcases hi with ⟨h1, _, e1⟩
  rcases hj with ⟨h2, _, e2⟩
  exact e1.symm.trans e2

theorem inMonPlus_nonempty_selection {m n : ℕ} [NeZero m] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} (i : ZMod n)
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hmem : inMonPlus hn i φ) :
    Nonempty (SelectionSubword x y 1 i) := by
  rcases hmem with ⟨hpos, hw, hz⟩
  have hinc' := monotonePushUp_isIncreasingHom hn φ hpos
  have hw' : homWind (monotonePushUp hn φ hpos) = 1 :=
    (monotonePushUp_homWind hn φ hpos).trans hw
  exact ⟨selectionOfHom hm hn (le_refl 1) i (monotonePushUp hn φ hpos) hinc' hw' hz⟩

private lemma homLiftInt_homOfSelection {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m)
    (hn : 3 ≤ n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} {w : ℕ}
    (hw : 1 ≤ w) (i : ZMod n) (α : SelectionSubword x y w i) (k : ℕ) (hk : k ≤ m) :
    homLiftInt (homOfSelection hm hn hw i α) (k : ℤ) =
      ((Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k).card : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < m := by omega
    have ih' := ih (by omega)
    have hsucc := homLiftInt_succ (homOfSelection hm hn hw i α) (k : ℤ)
    have h1 : ((k : ℤ) : ZMod m) = (k : ZMod m) := by simp
    have h2 : (((k : ℤ) + 1 : ℤ) : ZMod m) = (k : ZMod m) + 1 := by push_cast; ring
    rw [h1, h2] at hsucc
    have hstep := homOfSelection_step_val hm hn hw i α ⟨k, hk_lt⟩
    dsimp only at hstep
    have hnat : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hnat]
    by_cases hex : ∃ t : Fin (w * n), α.1 t = ⟨k, hk_lt⟩
    · obtain ⟨t₀, ht₀⟩ := hex
      have hcard : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k + 1).card =
          (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k).card + 1 := by
        have heq : (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k + 1) =
            insert t₀ (Finset.univ.filter fun t : Fin (w * n) ↦ (α.1 t).val < k) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro ht
            rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
            · exact .inr h
            · exact .inl (α.1.injective (Fin.ext (h.trans (congrArg Fin.val ht₀).symm)))
          · rintro (rfl | h)
            · rw [ht₀]; exact Nat.lt_succ_self k
            · omega
        have hnot : t₀ ∉ Finset.univ.filter (fun t : Fin (w * n) ↦ (α.1 t).val < k) := by
          simp [ht₀]
        rw [heq, Finset.card_insert_of_notMem hnot]
      rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd ⟨t₀, ht₀⟩ hn')] at hstep
      rw [hcard, Nat.cast_add, Nat.cast_one]
      omega
    · have hnot : ∀ t : Fin (w * n), (α.1 t).val ≠ k := fun t ht ↦ hex ⟨t, Fin.ext ht⟩
      have hcard := filter_lt_succ_of_not_mem α.1 k hnot
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hex)] at hstep
      rw [hcard]
      omega

private lemma card_filter_lt_ge_of_le {N m : ℕ} (α : Fin N ↪o Fin m) (t : Fin N) :
    t.val + 1 ≤ (Finset.univ.filter fun s : Fin N ↦ (α s).val < (α t).val + 1).card := by
  let S : Finset (Fin N) := Finset.univ.filter fun s : Fin N ↦ s ≤ t
  have hsub : S ⊆ Finset.univ.filter fun s : Fin N ↦ (α s).val < (α t).val + 1 := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rcases eq_or_lt_of_le hs with rfl | hlt
    · omega
    · exact Nat.lt_trans (Fin.lt_def.mp (α.strictMono hlt)) (Nat.lt_succ_self _)
  have hcard : S.card = t.val + 1 := by
    have heq : S = (Finset.range (t.val + 1)).attach.image fun k ↦ ⟨k.1, by
        have hk := Finset.mem_range.mp k.2; omega⟩ := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hs
        exact ⟨s.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hs), Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
      ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_filter_lt_le_of_le {N m : ℕ} (α : Fin N ↪o Fin m) (t : Fin N)
    {k : ℕ} (hk : k ≤ (α t).val) :
    (Finset.univ.filter fun s : Fin N ↦ (α s).val < k).card ≤ t.val := by
  let S : Finset (Fin N) := Finset.univ.filter fun s : Fin N ↦ s < t
  have hsub : (Finset.univ.filter fun s : Fin N ↦ (α s).val < k) ⊆ S := by
    intro s hs
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact α.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
  have hcard : S.card = t.val := by
    have heq : S = (Finset.range t.val).attach.image fun k ↦ ⟨k.1, by
        have hk' := Finset.mem_range.mp k.2; omega⟩ := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists]
      constructor
      · intro hs; exact ⟨s.val, Finset.mem_range.mpr hs, Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ by
      ext; exact congrArg Fin.val h), Finset.card_attach, Finset.card_range]
  exact (Finset.card_le_card hsub).trans (le_of_eq hcard)

private lemma subword_plusOne_of_monotone_upEdge {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hlt : n < m)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (i : ZMod n) (αM : SelectionSubword x y 1 i)
    {ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom ψ) (hw : homWind ψ = 1) (hz : ψ 0 = i + 1)
    (hup : IsUpEdge (homOfSelection hm hn (le_refl 1) i αM) ψ) :
    SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)) := by
  classical
  let Φ := homOfSelection hm hn (le_refl 1) i αM
  let α' := selectionOfHom hm hn (le_refl 1) (i + 1) ψ hinc hw hz
  have hψ_eq : homOfSelection hm hn (le_refl 1) (i + 1) α' = ψ :=
    homOfSelection_selectionOfHom hm hn (le_refl 1) (i + 1) ψ hinc hw hz
  have hs0 : (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) = 1 := by
    have hΦ0 : Φ 0 = i := homOfSelection_zero hm hn (le_refl 1) i αM
    rw [hz, hΦ0]
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hlift_bd : ∀ k : ℕ, k ≤ m →
      (Finset.univ.filter fun s : Fin (1 * n) ↦ (αM.1 s).val < k).card ≤
        (Finset.univ.filter fun s : Fin (1 * n) ↦ (α'.1 s).val < k).card + 1 ∧
      (Finset.univ.filter fun s : Fin (1 * n) ↦ (α'.1 s).val < k).card ≤
        (Finset.univ.filter fun s : Fin (1 * n) ↦ (αM.1 s).val < k).card := by
    intro k hk
    have h1 := homLiftInt_of_isUpEdge hn hnc hup (k : ℤ)
    rw [hs0] at h1
    have hLΦ := homLiftInt_homOfSelection hm hn (le_refl 1) i αM k hk
    have hLψ : homLiftInt ψ (k : ℤ) =
        ((Finset.univ.filter fun s : Fin (1 * n) ↦ (α'.1 s).val < k).card : ℤ) := by
      rw [← hψ_eq]
      exact homLiftInt_homOfSelection hm hn (le_refl 1) (i + 1) α' k hk
    change homLiftInt ψ (k : ℤ) + 1 = homLiftInt Φ (k : ℤ) + _ at h1
    rw [hLΦ, hLψ] at h1
    split_ifs at h1 <;> omega
  have hαM_le_α' : ∀ t : Fin (1 * n), αM.1 t ≤ α'.1 t := by
    intro t
    by_contra hgt
    have hlt_t : (α'.1 t).val < (αM.1 t).val := Fin.lt_def.mpr (lt_of_not_ge hgt)
    have hk_le : (α'.1 t).val + 1 ≤ m := (α'.1 t).isLt
    have hge_t := card_filter_lt_ge_of_le α'.1 t
    have hle_t := card_filter_lt_le_of_le αM.1 t (by omega : (α'.1 t).val + 1 ≤ (αM.1 t).val)
    have hbd := (hlift_bd ((α'.1 t).val + 1) hk_le).2
    omega
  have hα'_le_next : ∀ t : Fin (1 * n), (ht : t.val + 1 < 1 * n) →
      (α'.1 t).val ≤ (αM.1 ⟨t.val + 1, ht⟩).val := by
    intro t ht
    by_contra hgt
    have hk_le : (αM.1 ⟨t.val + 1, ht⟩).val + 1 ≤ m := (αM.1 ⟨t.val + 1, ht⟩).isLt
    have hge_t := card_filter_lt_ge_of_le αM.1 ⟨t.val + 1, ht⟩
    have hle_t := card_filter_lt_le_of_le α'.1 t
      (by omega : (αM.1 ⟨t.val + 1, ht⟩).val + 1 ≤ (α'.1 t).val)
    have hbd := (hlift_bd ((αM.1 ⟨t.val + 1, ht⟩).val + 1) hk_le).1
    change t.val + 1 + 1 ≤ _ at hge_t
    omega
  by_cases hstrict : ∃ t₀ : Fin (1 * n), (αM.1 t₀).val < (α'.1 t₀).val
  · obtain ⟨t₀, ht₀⟩ := hstrict
    let g : Fin (1 * n + 1) → Fin m := fun s ↦
      if hs : s.val ≤ t₀.val then αM.1 ⟨s.val, by omega⟩
      else α'.1 ⟨s.val - 1, by have := s.isLt; omega⟩
    have hg_sm : StrictMono g := by
      intro a b hab
      have hab' : a.val < b.val := hab
      simp only [g]
      split_ifs with ha hb hb
      · exact αM.1.strictMono (Fin.lt_def.mpr hab')
      · by_cases ha_eq : a.val = t₀.val
        · have heq : (⟨a.val, by omega⟩ : Fin (1 * n)) = t₀ := Fin.ext ha_eq
          rw [heq]
          rcases eq_or_lt_of_le (by omega : t₀.val ≤ b.val - 1) with hbt | hbt
          · have heqb : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin (1 * n)) = t₀ :=
              Fin.ext hbt.symm
            rw [heqb]; exact Fin.lt_def.mpr ht₀
          · refine lt_trans (Fin.lt_def.mpr ht₀) (α'.1.strictMono (Fin.lt_def.mpr ?_))
            exact hbt
        · have hlt1 : (⟨a.val, by omega⟩ : Fin (1 * n)) < t₀ :=
            Fin.lt_def.mpr (by change a.val < t₀.val; omega)
          have hlt2 := Fin.lt_def.mp (αM.1.strictMono hlt1)
          have hle_b : (α'.1 t₀).val ≤
              (α'.1 ⟨b.val - 1, by have := b.isLt; omega⟩).val := by
            rcases eq_or_lt_of_le (by omega : t₀.val ≤ b.val - 1) with hbt | hbt
            · have heqb : (⟨b.val - 1, by have := b.isLt; omega⟩ : Fin (1 * n)) = t₀ :=
                Fin.ext hbt.symm
              rw [heqb]
            · exact le_of_lt (Fin.lt_def.mp (α'.1.strictMono (Fin.lt_def.mpr hbt)))
          exact Fin.lt_def.mpr (by omega)
      · omega
      · exact α'.1.strictMono (Fin.lt_def.mpr (by change a.val - 1 < b.val - 1; omega))
    refine ⟨OrderEmbedding.ofStrictMono g hg_sm, fun s ↦ ?_⟩
    change (repeatStrPlusOne 1 y i s).leStar (x ((g s).val : ZMod m))
    rw [repeatStrPlusOne_apply]
    simp only [g]
    split_ifs with hs
    · have hα := αM.2 ⟨s.val, by omega⟩
      rwa [repeatStr_apply, shiftStr_apply] at hα
    · have hα' := α'.2 ⟨s.val - 1, by have := s.isLt; omega⟩
      rw [repeatStr_apply, shiftStr_apply] at hα'
      convert hα' using 2
      have hcast : ((s.val : ℕ) : ZMod n) = 1 + ((s.val - 1 : ℕ) : ZMod n) := by
        have h1 : s.val = 1 + (s.val - 1) := by omega
        conv_lhs => rw [h1]
        push_cast; ring
      rw [hcast, add_assoc]
  · push Not at hstrict
    have hα_fun : α'.1 = αM.1 :=
      RelEmbedding.ext fun t ↦ Fin.ext (le_antisymm (hstrict t) (hαM_le_α' t))
    have hψ_succ : ∀ u : ZMod m, ψ u = Φ u + 1 := by
      intro u
      rw [← hψ_eq, homOfSelection_apply, homOfSelection_apply, hα_fun]
      ring
    have hy_sym : ∀ j : ZMod n, y j = .sym := by
      intro j
      let t : Fin (1 * n) := ⟨(j - i).val, by rw [one_mul]; exact ZMod.val_lt _⟩
      let k : ZMod m := ((αM.1 t).val : ZMod m)
      have hk_val : k.val = (αM.1 t).val := by
        simp [k, ZMod.val_natCast, Nat.mod_eq_of_lt (αM.1 t).isLt]
      have hΦk : Φ k = j := by
        simp only [Φ, homOfSelection_apply]
        rw [hk_val, filter_lt_card_eq_of_eq αM.1 t]
        simp [t]
      have hΦk1 : Φ (k + 1) = Φ k + 1 := by
        have hs := homOfSelection_step_val hm hn (le_refl 1) i αM (αM.1 t)
        have hex : ∃ s : Fin (1 * n), αM.1 s = αM.1 t := ⟨t, rfl⟩
        rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd hex hn')] at hs
        have hk_cast : ((αM.1 t).val : ZMod m) = k := rfl
        rw [hk_cast] at hs
        exact succ_of_cycleStepSign_eq_one hn Φ k hs
      rcases hup.1.2 with hadj | hadj
      · have hD_loop : (reflexiveCycle n y).Adj j (j + 1) := by
          have := hadj (reflexiveCycle_isReflexive m x k)
          rwa [hψ_succ k, hΦk] at this
        have hno_fwd : ¬ (reflexiveCycle m x).Adj k (k + 1) := by
          intro hc
          have hD1 := Φ.map_rel hc
          have hD2 := hadj hc
          rw [hΦk1, hΦk] at hD1
          rw [hψ_succ (k + 1), hΦk1, hΦk, add_assoc, show (1 : ZMod n) + 1 = 2 by ring] at hD2
          exact strongNC_no_jump2_fwd hn y hnc j hD1 hD2
        have hcbwd : (reflexiveCycle m x).Adj (k + 1) k :=
          (reflexiveCycle_adj_succ_or_pred m x k).resolve_left hno_fwd
        have hD_bwd : (reflexiveCycle n y).Adj (j + 1) j := by
          have := Φ.map_rel hcbwd
          rwa [hΦk1, hΦk] at this
        exact reflexiveCycle_adj_sym_of_both hn y j hD_loop hD_bwd
      · have hD_loop : (reflexiveCycle n y).Adj (j + 1) j := by
          have := hadj (reflexiveCycle_isReflexive m x k)
          rwa [hψ_succ k, hΦk] at this
        have hno_bwd : ¬ (reflexiveCycle m x).Adj (k + 1) k := by
          intro hc
          have hD1 := Φ.map_rel hc
          have hD2 := hadj hc
          rw [hΦk1, hΦk] at hD1
          rw [hψ_succ (k + 1), hΦk1, hΦk, add_assoc, show (1 : ZMod n) + 1 = 2 by ring] at hD2
          exact strongNC_no_jump2_bwd hn y hnc j hD1 hD2
        have hcfwd : (reflexiveCycle m x).Adj k (k + 1) :=
          (reflexiveCycle_adj_succ_or_pred m x k).resolve_right hno_bwd
        have hD_fwd : (reflexiveCycle n y).Adj j (j + 1) := by
          have := Φ.map_rel hcfwd
          rwa [hΦk1, hΦk] at this
        exact reflexiveCycle_adj_sym_of_both hn y j hD_fwd hD_loop
    refine ⟨OrderEmbedding.ofStrictMono (Fin.castLE (by omega)) (fun _ _ h ↦ h), fun s ↦ ?_⟩
    change (repeatStrPlusOne 1 y i s).leStar (x ((Fin.castLE (by omega) s).val : ZMod m))
    rw [repeatStrPlusOne_apply, hy_sym]
    exact OrientationSym.sym_leStar _

/-! ### `no_up_edge_from_phiMax` and Proposition 3.7 -/

/-- When `m > n` and `σ^i(D) y_i ≰* C`, the maximal element `Φ_i^M` of `Mon_1(C, D; i)` has
no up edges at all in `homGraph`. -/
theorem no_up_edge_from_phiMax {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hlt : n < m)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (i : ZMod n) (hne : Nonempty (SelectionSubword x y 1 i))
    (hnot : ¬ SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m))) :
    ¬ ∃ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsUpEdge (phiMax hm hn x y i hne) ψ := by
  rintro ⟨ψ, hup⟩
  let αM := selMin hne
  let Φ := phiMax hm hn x y i hne
  have hΦ_inc : IsIncreasingHom Φ := homOfSelection_isIncreasingHom hm hn (le_refl 1) i αM
  have hΦ_w : homWind Φ = 1 := homOfSelection_homWind hm hn (le_refl 1) i αM
  have hΦ_pos : 0 < homIncrease Φ := homIncrease_pos_of_homWind_one hn hΦ_w
  have hΦ_idem : monotonePushUp hn Φ hΦ_pos = Φ :=
    monotonePushUp_eq_self_of_isIncreasingHom hn Φ hΦ_pos hΦ_inc
  obtain ⟨hψ_pos, _, hup_push⟩ := monotonePushUp_of_isUpEdge hn hnc hup hΦ_pos
  rw [hΦ_idem] at hup_push
  let ψp := monotonePushUp hn ψ hψ_pos
  have hne_push : ψp ≠ Φ := by
    have hex : ∃ u : ZMod m, ψ u = Φ u + 1 := by
      by_contra hnone
      push Not at hnone
      apply hup.1.1
      ext u
      exact ((hup.2 u).resolve_right (hnone u)).symm
    obtain ⟨u, hu⟩ := hex
    intro heq
    have hL_diff := homLiftInt_of_isUpEdge hn hnc hup (u.val : ℤ)
    have hif1 : (if ψ ((u.val : ℤ) : ZMod m) = Φ ((u.val : ℤ) : ZMod m) + 1 then (1 : ℤ) else 0) =
        1 := by
      rw [show ((u.val : ℤ) : ZMod m) = u by simp, hu]
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    change homLiftInt ψ (u.val : ℤ) + (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) =
      homLiftInt Φ (u.val : ℤ) +
      (if ψ ((u.val : ℤ) : ZMod m) = Φ ((u.val : ℤ) : ZMod m) + 1 then (1 : ℤ) else 0) at hL_diff
    rw [hif1] at hL_diff
    have hle_ψ := le_pushUpLiftInt_of_le ψ hψ_pos (le_rfl : (u.val : ℤ) ≤ (u.val : ℤ))
    have hL_Φ : homLiftInt Φ (u.val : ℤ) = pushUpLiftInt Φ (u.val : ℤ) := by
      have hmono : ∀ a b : ℤ, a ≤ b → homLiftInt Φ a ≤ homLiftInt Φ b := by
        intro a b hab
        obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + (d : ℤ) := ⟨(b - a).toNat, by
          have := Int.toNat_of_nonneg (by omega : 0 ≤ b - a); omega⟩
        subst hd
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := homLiftInt_succ Φ (a + (d : ℤ))
          have hnonneg : 0 ≤ cycleStepSign (Φ ((a + (d : ℤ) : ℤ) : ZMod m))
              (Φ (((a + (d : ℤ)) + 1 : ℤ) : ZMod m)) := by
            have hcast : (((a + (d : ℤ) : ℤ) : ZMod m) + 1) =
                (((a + (d : ℤ) + 1 : ℤ) : ZMod m)) := by push_cast; ring
            rw [← hcast]
            rcases hΦ_inc.1 ((a + (d : ℤ) : ℤ) : ZMod m) with h1 | h0 <;> omega
          have hadd1 : a + ((d + 1 : ℕ) : ℤ) = (a + (d : ℤ)) + 1 := by push_cast; ring
          have ih' := ih (by omega)
          rw [hadd1]; omega
      apply le_antisymm (le_pushUpLiftInt_of_le Φ hΦ_pos le_rfl)
      obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt Φ (u.val : ℤ)
      rw [hEq]; exact hmono _ _ (by omega)
    have hψu : ψp u = Φ u + 1 := by
      have hu' : ((u.val : ℤ) : ZMod m) = u := by simp
      have h1 : ψp u = ψ 0 + (pushUpLiftInt ψ (u.val : ℤ) : ZMod n) := by
        simpa [hu'] using monotonePushUp_apply_int hn ψ hψ_pos (u.val : ℤ)
      have h2 : Φ u = Φ 0 + (pushUpLiftInt Φ (u.val : ℤ) : ZMod n) := by
        conv_lhs => rw [← hΦ_idem]
        simpa [hu'] using monotonePushUp_apply_int hn Φ hΦ_pos (u.val : ℤ)
      have hs0_ge : pushUpLiftInt Φ (u.val : ℤ) + 1 ≤
          pushUpLiftInt ψ (u.val : ℤ) + (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) := by
        by_cases h0 : ψ 0 = Φ 0 + 1 <;> simp only [h0, ↓reduceIte] at hL_diff ⊢ <;> omega
      have hle_max : ∀ k : ℤ, pushUpLiftInt ψ k + (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) ≤
          pushUpLiftInt Φ k + 1 := by
        intro k
        obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt ψ k
        have h1' := homLiftInt_of_isUpEdge hn hnc hup (k - (t : ℤ))
        have hle' := le_pushUpLiftInt_of_le Φ hΦ_pos (by omega : k - (t : ℤ) ≤ k)
        change _ = homLiftInt ψ _ at hEq
        change homLiftInt ψ (k - (t : ℤ)) + (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) =
          homLiftInt Φ (k - (t : ℤ)) + _ at h1'
        by_cases h0 : ψ 0 = Φ 0 + 1
        · simp only [h0, ↓reduceIte] at h1' ⊢
          split_ifs at h1' <;> omega
        · simp only [h0, ↓reduceIte] at h1' ⊢
          split_ifs at h1' <;> omega
      have hEq_lift :
          pushUpLiftInt ψ (u.val : ℤ) + (if ψ 0 = Φ 0 + 1 then (1 : ℤ) else 0) =
            pushUpLiftInt Φ (u.val : ℤ) + 1 :=
        le_antisymm (hle_max (u.val : ℤ)) hs0_ge
      rw [h1, h2]
      by_cases h0 : ψ 0 = Φ 0 + 1
      · rw [ite_eq_left_iff.mpr (fun hn' ↦ absurd h0 hn')] at hEq_lift
        rw [h0, show pushUpLiftInt ψ (u.val : ℤ) = pushUpLiftInt Φ (u.val : ℤ) by omega]
        ring
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h0)] at hEq_lift
        have hψ0 : ψ 0 = Φ 0 := (hup.2 0).resolve_right h0
        rw [hψ0, show pushUpLiftInt ψ (u.val : ℤ) = pushUpLiftInt Φ (u.val : ℤ) + 1 by omega]
        push_cast; ring
    have hcontra := congrArg (fun f : (reflexiveCycle m x).Hom (reflexiveCycle n y) ↦ f u) heq
    rw [hψu] at hcontra
    exact absurd hcontra.symm (zmod_ne_add_one (by omega) (Φ u))
  have hup_Φψ : IsUpEdge Φ ψp := hup_push.resolve_left (Ne.symm hne_push)
  have hψp_inc : IsIncreasingHom ψp := monotonePushUp_isIncreasingHom hn ψ hψ_pos
  have hψp_w : homWind ψp = 1 := by
    rw [monotonePushUp_homWind hn ψ hψ_pos, homWind_def]
    have hΦ_w' : homIncrease Φ / (n : ℤ) = 1 := hΦ_w
    rcases hup.1.2 with hadj | hadj
    · rw [homIncrease_eq_of_adj hn hnc hadj]; exact hΦ_w'
    · rw [← homIncrease_eq_of_adj hn hnc hadj]; exact hΦ_w'
  rcases hup_Φψ.2 0 with h0 | h0
  · have hΦ0 : Φ 0 = i := homOfSelection_zero hm hn (le_refl 1) i αM
    let β := selectionOfHom hm hn (le_refl 1) i ψp hψp_inc hψp_w (h0.trans hΦ0)
    have hβ_eq : homOfSelection hm hn (le_refl 1) i β = ψp :=
      homOfSelection_selectionOfHom hm hn (le_refl 1) i ψp hψp_inc hψp_w (h0.trans hΦ0)
    have hs0_zero : (if ψp 0 = Φ 0 + 1 then (1 : ℤ) else 0) = 0 := by
      rw [h0]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (zmod_ne_add_one (by omega) (Φ 0))
    have hEq_k : ∀ k : ℕ, k ≤ m → homLiftInt ψp (k : ℤ) = homLiftInt Φ (k : ℤ) := by
      intro k hk
      have h1 := homLiftInt_of_isUpEdge hn hnc hup_Φψ (k : ℤ)
      rw [hs0_zero] at h1
      have hle_lift : (Finset.univ.filter fun s : Fin (1 * n) ↦ (β.1 s).val < k).card ≤
          (Finset.univ.filter fun s : Fin (1 * n) ↦ (αM.1 s).val < k).card := by
        refine Finset.card_le_card fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hle_s : (αM.1 s).val ≤ (β.1 s).val := selMin_le hne β s
        omega
      have hLΦ : homLiftInt Φ (k : ℤ) =
          ((Finset.univ.filter fun s : Fin (1 * n) ↦ (αM.1 s).val < k).card : ℤ) :=
        homLiftInt_homOfSelection hm hn (le_refl 1) i αM k hk
      have hLψ : homLiftInt ψp (k : ℤ) =
          ((Finset.univ.filter fun s : Fin (1 * n) ↦ (β.1 s).val < k).card : ℤ) := by
        rw [← hβ_eq]; exact homLiftInt_homOfSelection hm hn (le_refl 1) i β k hk
      split_ifs at h1 <;> omega
    have hψ_eq_Φ : ψp = Φ := by
      ext u
      have hu : u = ((u.val : ℤ) : ZMod m) := by simp
      rw [hu, homLiftInt_cast_zmod hn ψp (u.val : ℤ), homLiftInt_cast_zmod hn Φ (u.val : ℤ)]
      rw [h0, hEq_k u.val (le_of_lt (ZMod.val_lt u))]
    exact hne_push hψ_eq_Φ
  · have hΦ0 : Φ 0 = i := homOfSelection_zero hm hn (le_refl 1) i αM
    rw [hΦ0] at h0
    exact hnot (subword_plusOne_of_monotone_upEdge hm hn hlt hnc i αM hψp_inc hψp_w h0 hup_Φψ)

/-- **Proposition 3.7 (`\label{MonReduction}`, `main.tex:582-615`)**: For `m > n ≥ 3` and strongly
non-contractible `D`:
1. There is an up edge out of `Mon_1^+(C, D; i)` if and only if `σ^i(D) y_i ≤* C`.
2. Consequently, there is an up edge from `Mon_1(C, D; i)` to `Mon_1(C, D; j)` (`j ≠ i`,
   or specifically `j = i + 1`) if and only if `σ^i(D) y_i ≤* C`. -/
theorem prop_3_7_mon_reduction {m n : ℕ} [NeZero m] [NeZero n]
    (hm : 3 ≤ m) (hn : 3 ≤ n) (hlt : n < m)
    (x : ZMod m → OrientationSym) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (i : ZMod n) :
    ((∃ φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      inMonPlus hn i φ ∧ ¬ inMonPlus hn i ψ ∧ IsUpEdge φ ψ) ↔
      SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m))) ∧
    ((∃ φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsIncreasingHom φ ∧ homWind φ = 1 ∧ φ 0 = i ∧
      IsIncreasingHom ψ ∧ homWind ψ = 1 ∧ ψ 0 = i + 1 ∧ IsUpEdge φ ψ) ↔
      SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m))) := by
  have h_bwd : SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)) →
      ∃ φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
        IsIncreasingHom φ ∧ homWind φ = 1 ∧ φ 0 = i ∧
        IsIncreasingHom ψ ∧ homWind ψ = 1 ∧ ψ 0 = i + 1 ∧ IsUpEdge φ ψ := by
    intro hsub
    have hne : Nonempty (SelectionSubword x y 1 i) := by
      rcases hsub with ⟨β, hβ⟩
      refine ⟨⟨OrderEmbedding.ofStrictMono (fun t : Fin (1 * n) ↦ β ⟨t.val, by omega⟩)
        (fun a b hab ↦ β.strictMono (Fin.lt_def.mpr hab)), fun t ↦ ?_⟩⟩
      have hbt := hβ ⟨t.val, by omega⟩
      rw [repeatStrPlusOne_apply] at hbt
      change (repeatStr 1 (shiftStr i y) t).leStar _
      rwa [repeatStr_apply, shiftStr_apply]
    obtain ⟨ψ, hup1, hinc', hw', hz'⟩ := (fact_3_6_mon_red_easy hm hn x y i hne).mpr hsub
    exact ⟨phiMax hm hn x y i hne, ψ,
      homOfSelection_isIncreasingHom hm hn (le_refl 1) i (selMin hne),
      homOfSelection_homWind hm hn (le_refl 1) i (selMin hne),
      homOfSelection_zero hm hn (le_refl 1) i (selMin hne),
      hinc', hw', hz', hup1.1⟩
  have h_fwd_plus : (∃ φ ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      inMonPlus hn i φ ∧ ¬ inMonPlus hn i ψ ∧ IsUpEdge φ ψ) →
      SubwordStar (repeatStrPlusOne 1 y i) (fun k : Fin m ↦ x (k.val : ZMod m)) := by
    rintro ⟨φ, ψ, ⟨hincφ, hwφ, hzφ⟩, hnmemψ, hup⟩
    obtain ⟨hincψ, hstep_u, hpush⟩ := monotonePushUp_of_isUpEdge hn hnc hup hincφ
    have hwψ : homWind ψ = 1 := by
      rw [homWind_def]; rw [homWind_def] at hwφ
      rcases hup.1.2 with hadj | hadj
      · rwa [homIncrease_eq_of_adj hn hnc hadj]
      · rwa [← homIncrease_eq_of_adj hn hnc hadj]
    have hnot_eq : monotonePushUp hn φ hincφ ≠ monotonePushUp hn ψ hincψ := by
      intro heq
      apply hnmemψ
      refine ⟨hincψ, hwψ, ?_⟩
      rw [← heq, hzφ]
    have hup_push : IsUpEdge (monotonePushUp hn φ hincφ) (monotonePushUp hn ψ hincψ) :=
      hpush.resolve_left hnot_eq
    have hψ_push_0 : monotonePushUp hn ψ hincψ 0 = i + 1 := by
      rcases hstep_u 0 with h0 | h0
      · exact absurd ⟨hincψ, hwψ, h0.trans hzφ⟩ hnmemψ
      · rwa [hzφ] at h0
    have hΦ_inc : IsIncreasingHom (monotonePushUp hn φ hincφ) :=
      monotonePushUp_isIncreasingHom hn φ hincφ
    have hΦ_w : homWind (monotonePushUp hn φ hincφ) = 1 :=
      (monotonePushUp_homWind hn φ hincφ).trans hwφ
    have hψ_inc : IsIncreasingHom (monotonePushUp hn ψ hincψ) :=
      monotonePushUp_isIncreasingHom hn ψ hincψ
    have hψ_w : homWind (monotonePushUp hn ψ hincψ) = 1 :=
      (monotonePushUp_homWind hn ψ hincψ).trans hwψ
    let αφ := selectionOfHom hm hn (le_refl 1) i (monotonePushUp hn φ hincφ) hΦ_inc hΦ_w hzφ
    have hαφ_eq : homOfSelection hm hn (le_refl 1) i αφ = monotonePushUp hn φ hincφ :=
      homOfSelection_selectionOfHom hm hn (le_refl 1) i (monotonePushUp hn φ hincφ) hΦ_inc hΦ_w hzφ
    rw [← hαφ_eq] at hup_push
    exact subword_plusOne_of_monotone_upEdge hm hn hlt hnc i αφ hψ_inc hψ_w hψ_push_0 hup_push
  constructor
  · constructor
    · exact h_fwd_plus
    · intro hsub
      obtain ⟨φ, ψ, hincφ, hwφ, hzφ, hincψ, hwψ, hzψ, hup⟩ := h_bwd hsub
      refine ⟨φ, ψ, inMonPlus_of_mon hn i hincφ hwφ hzφ, ?_, hup⟩
      intro hmem
      have heq := inMonPlus_unique hn hmem (inMonPlus_of_mon hn (i + 1) hincψ hwψ hzψ)
      exact zmod_ne_add_one (by omega) i heq
  · constructor
    · rintro ⟨φ, ψ, hincφ, hwφ, hzφ, hincψ, hwψ, hzψ, hup⟩
      refine h_fwd_plus ⟨φ, ψ, inMonPlus_of_mon hn i hincφ hwφ hzφ, ?_, hup⟩
      intro hmem
      have heq := inMonPlus_unique hn hmem (inMonPlus_of_mon hn (i + 1) hincψ hwψ hzψ)
      exact zmod_ne_add_one (by omega) i heq
    · exact h_bwd

end Papers.arxiv_2501_01599
