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

public import Papers.arxiv_2501_01599.ToolsRefinement
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

import Mathlib.Tactic.IntervalCases

/-!
# Section 2 Lemma 2.6 Part (1) and Refutation of Literal Part (2)

This submodule proves `exists_stationary_of_homWind_one_of_lt`, `lemma_2_6_refine_of_all_inc`,
`lemma_2_6_refine_part1`, `lemma_2_6_refine_literal_part2_refuted`, and
`lemma_2_6_refine_literal_part2_refuted_oriented`, plus shared helpers for `ToolsRefinePart2`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-- Helper: Any increasing homomorphism `φ` with `m > n ≥ 3` and `homWind φ = 1` has at least one
stationary edge `φ (i + 1) = φ i`. -/
theorem exists_stationary_of_homWind_one_of_lt {m n : ℕ} [NeZero m]
    (hn : 3 ≤ n) (hlt : n < m)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (hw : homWind φ = 1) :
    ∃ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = 0 := by
  by_contra hnone
  push Not at hnone
  have hall1 : ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) = 1 := by
    intro i
    rcases hinc.1 i with h | h
    · exact h
    · exact absurd h (hnone i)
  have hsum_m : homIncrease φ = (m : ℤ) := by
    rw [homIncrease_def]
    calc ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1))
        = ∑ _i : ZMod m, (1 : ℤ) := Finset.sum_congr rfl fun i _ ↦ hall1 i
      _ = (m : ℤ) := by simp
  have hdvd : (n : ℤ) ∣ homIncrease φ := by
    have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
      have hcast_sum : (homIncrease φ : ZMod n) =
          ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
        rw [homIncrease_def, Int.cast_sum]
      have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
          ∑ i : ZMod m, (φ (i + 1) - φ i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ k).symm
      have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
      rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod
  rcases hdvd with ⟨q, hq⟩
  have hq1 : q = 1 := by
    have : homWind φ = q := by rw [homWind_def, hq]; exact Int.mul_ediv_cancel_left q (by omega)
    rw [hw] at this; exact this.symm
  rw [hq1, mul_one] at hq
  omega

theorem neqSet_up_step {U : Type*} {C : Digraph U} {n : ℕ} {y : ZMod n → OrientationSym}
    {φ φ' : C.Hom (reflexiveCycle n y)} (hup : IsUpEdge φ φ') (u : neqSet φ φ') :
    φ' u.1 = φ u.1 + 1 := by
  rcases hup.2 u.1 with h | h
  · exact absurd h.symm u.2
  · exact h

theorem increasing_edge_step {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) (i : ZMod m) :
    φ (i + 1) = φ i ∨ φ (i + 1) = φ i + 1 := by
  rcases hinc.1 i with h | h
  · exact .inr (succ_of_cycleStepSign_eq_one hn φ i h)
  · exact .inl (eq_of_cycleStepSign_eq_zero hn φ i h)

theorem adj_of_cycle_pred {m : ℕ} {x : ZMod m → OrientationSym} {u v : ZMod m}
    (h : (reflexiveCycle m x).Adj u v) (hne : u ≠ v) :
    v = u + 1 ∨ u = v + 1 := by
  rcases reflexiveCycle_step_cases x (.inl h) with h0 | h1 | h2
  · exact absurd h0.symm hne
  · exact .inl h1
  · exact .inr h2

theorem inc_edge_fwd_step_props {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ')
    (i : ZMod m) (hinc : φ (i + 1) = φ i + 1)
    (hi : i ∈ neqSet φ φ') (hi1 : i + 1 ∈ neqSet φ φ')
    (hupi : φ' i = φ i + 1) (hupi1 : φ' (i + 1) = φ (i + 1) + 1) :
    x i = .bwd ∧ y (φ (i + 1)) = .sym ∧
    ¬ (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ φ').Adj ⟨i, hi⟩ ⟨i + 1, hi1⟩ := by
  have hno_fwd : ¬ (reflexiveCycle m x).Adj i (i + 1) := by
    intro hci
    have hstep : (reflexiveCycle n y).Adj (φ i) (φ' (i + 1)) := hadj hci
    rw [hupi1, hinc, add_assoc] at hstep
    have heq11 : (1 : ZMod n) + 1 = 2 := by ring
    rw [heq11] at hstep
    rcases reflexiveCycle_step_cases y (.inl hstep) with h0 | h1 | h2
    · exact absurd h0.symm (zmod_ne_add_two (by omega) (φ i))
    · have heq : φ i = φ i + 1 := add_right_cancel (by
        calc φ i + 1 = φ i + 2 := h1.symm
          _ = (φ i + 1) + 1 := by ring)
      exact absurd heq (zmod_ne_add_one (by omega) (φ i))
    · have h30 : ((3 : ℕ) : ZMod n) = 0 := by
        have : φ i + ((3 : ℕ) : ZMod n) = φ i + 0 := by
          calc φ i + ((3 : ℕ) : ZMod n) = (φ i + 2) + 1 := by ring
            _ = φ i := h2.symm
            _ = φ i + 0 := by ring
        exact add_left_cancel this
      have hv := congrArg ZMod.val h30
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
  have hx_bwd : x i = .bwd := by
    cases hxi : x i with
    | fwd =>
      exact absurd ((reflexiveCycle_adj_succ_iff hm x i).mpr (by rw [hxi]; decide)) hno_fwd
    | bwd => rfl
    | sym =>
      exact absurd ((reflexiveCycle_adj_succ_iff hm x i).mpr (by rw [hxi]; decide)) hno_fwd
  have hcbwd : (reflexiveCycle m x).Adj (i + 1) i :=
    (reflexiveCycle_adj_pred_iff hm x i).mpr (by rw [hx_bwd]; decide)
  have hD1 : (reflexiveCycle n y).Adj (φ (i + 1)) (φ (i + 1) + 1) := by
    have := hadj (reflexiveCycle_isReflexive m x (i + 1))
    rwa [hupi1] at this
  have hD2 : (reflexiveCycle n y).Adj (φ (i + 1) + 1) (φ (i + 1)) := by
    have hstep := φ'.map_rel hcbwd
    rw [hupi1, hupi, ← hinc] at hstep
    exact hstep
  have hy_sym : y (φ (i + 1)) = .sym :=
    reflexiveCycle_adj_sym_of_both (by omega) y (φ (i + 1)) hD1 hD2
  exact ⟨hx_bwd, hy_sym, fun hA ↦ hno_fwd hA.1⟩

theorem inc_edge_bwd_step_props {m n : ℕ} (hm : 3 ≤ m) (hn : 4 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ)
    (i : ZMod m) (hinc : φ (i + 1) = φ i + 1)
    (hi : i ∈ neqSet φ' φ) (hi1 : i + 1 ∈ neqSet φ' φ)
    (hupi : φ' i = φ i + 1) (hupi1 : φ' (i + 1) = φ (i + 1) + 1) :
    x i = .fwd ∧ y (φ i) = .sym ∧
    ¬ (auxDigraphMZ (reflexiveCycle m x) (reflexiveCycle n y) φ' φ).Adj ⟨i + 1, hi1⟩ ⟨i, hi⟩ := by
  have hno_bwd : ¬ (reflexiveCycle m x).Adj (i + 1) i := by
    intro hci
    have hstep : (reflexiveCycle n y).Adj (φ' (i + 1)) (φ i) := hadj hci
    rw [hupi1, hinc, add_assoc] at hstep
    have heq11 : (1 : ZMod n) + 1 = 2 := by ring
    rw [heq11] at hstep
    rcases reflexiveCycle_step_cases y (.inl hstep) with h0 | h1 | h2
    · exact absurd h0 (zmod_ne_add_two (by omega) (φ i))
    · have h30 : ((3 : ℕ) : ZMod n) = 0 := by
        have : φ i + ((3 : ℕ) : ZMod n) = φ i + 0 := by
          calc φ i + ((3 : ℕ) : ZMod n) = (φ i + 2) + 1 := by ring
            _ = φ i := h1.symm
            _ = φ i + 0 := by ring
        exact add_left_cancel this
      have hv := congrArg ZMod.val h30
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
      omega
    · have heq : φ i = φ i + 1 := add_right_cancel (by
        calc φ i + 1 = φ i + 2 := h2.symm
          _ = (φ i + 1) + 1 := by ring)
      exact absurd heq (zmod_ne_add_one (by omega) (φ i))
  have hx_fwd : x i = .fwd := by
    cases hxi : x i with
    | fwd => rfl
    | bwd =>
      exact absurd ((reflexiveCycle_adj_pred_iff hm x i).mpr (by rw [hxi]; decide)) hno_bwd
    | sym =>
      exact absurd ((reflexiveCycle_adj_pred_iff hm x i).mpr (by rw [hxi]; decide)) hno_bwd
  have hcfwd : (reflexiveCycle m x).Adj i (i + 1) :=
    (reflexiveCycle_adj_succ_iff hm x i).mpr (by rw [hx_fwd]; decide)
  have hD1 : (reflexiveCycle n y).Adj (φ i) (φ i + 1) := by
    have := φ.map_rel hcfwd
    rwa [hinc] at this
  have hD2 : (reflexiveCycle n y).Adj (φ i + 1) (φ i) := by
    have := hadj (reflexiveCycle_isReflexive m x i)
    rwa [hupi] at this
  have hy_sym : y (φ i) = .sym :=
    reflexiveCycle_adj_sym_of_both (by omega) y (φ i) hD1 hD2
  exact ⟨hx_fwd, hy_sym, fun hA ↦ hno_bwd hA.1⟩

private lemma increasing_all_inc_of_eq {m n : ℕ} [NeZero m]
    (hn : 3 ≤ n) (heq : m = n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    {φ : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ) :
    ∀ i : ZMod m, φ (i + 1) = φ i + 1 := by
  have hdvd : (n : ℤ) ∣ homIncrease φ := by
    have hsum_zmod : (homIncrease φ : ZMod n) = 0 := by
      have hcast_sum : (homIncrease φ : ZMod n) =
          ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) := by
        rw [homIncrease_def, Int.cast_sum]
      have hterm : ∑ i : ZMod m, (cycleStepSign (φ i) (φ (i + 1)) : ZMod n) =
          ∑ i : ZMod m, (φ (i + 1) - φ i) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact eq_sub_of_add_eq' (cycleStepSign_hom_step hn φ k).symm
      have hshift : ∑ k : ZMod m, φ (k + 1) = ∑ k : ZMod m, φ k :=
        Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) φ
      rw [hcast_sum, hterm, Finset.sum_sub_distrib, hshift, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (homIncrease φ) n).mp hsum_zmod
  have hnonneg : ∀ i : ZMod m, 0 ≤ cycleStepSign (φ i) (φ (i + 1)) := by
    intro i; rcases hinc.1 i with h | h <;> omega
  have hle1 : ∀ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) ≤ 1 := by
    intro i; rcases hinc.1 i with h | h <;> omega
  obtain ⟨i₀, hi₀⟩ := hinc.2
  have hpos : 0 < homIncrease φ := by
    have h1 := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i₀)
    change cycleStepSign (φ i₀) (φ (i₀ + 1)) ≤ homIncrease φ at h1
    omega
  have hle_m : homIncrease φ ≤ (m : ℤ) := by
    calc homIncrease φ = ∑ i : ZMod m, cycleStepSign (φ i) (φ (i + 1)) := rfl
      _ ≤ ∑ _i : ZMod m, (1 : ℤ) := Finset.sum_le_sum fun i _ ↦ hle1 i
      _ = (m : ℤ) := by simp
  have hinc_eq_n : homIncrease φ = (n : ℤ) := by
    rcases hdvd with ⟨q, hq⟩
    have hq_pos : 1 ≤ q := by nlinarith
    have hq_le : q ≤ 1 := by nlinarith
    have : q = 1 := by omega
    rw [hq, this, mul_one]
  intro i
  by_contra hne
  have h0 : cycleStepSign (φ i) (φ (i + 1)) = 0 := by
    rcases hinc.1 i with h | h
    · exact absurd (succ_of_cycleStepSign_eq_one hn φ i h) hne
    · exact h
  have herase := Finset.add_sum_erase Finset.univ
    (fun k ↦ cycleStepSign (φ k) (φ (k + 1))) (Finset.mem_univ i)
  have hrest : ∑ k ∈ Finset.univ.erase i, cycleStepSign (φ k) (φ (k + 1)) ≤
      ((Finset.univ.erase i).card : ℤ) := by
    calc ∑ k ∈ Finset.univ.erase i, cycleStepSign (φ k) (φ (k + 1))
        ≤ ∑ _k ∈ Finset.univ.erase i, (1 : ℤ) :=
          Finset.sum_le_sum fun k _ ↦ hle1 k
      _ = ((Finset.univ.erase i).card : ℤ) := by simp
  have hcard : (Finset.univ.erase i : Finset (ZMod m)).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, ZMod.card]
  have hsum_lt : homIncrease φ < (m : ℤ) := by
    rw [homIncrease_def, ← herase, h0, zero_add]
    have hm_pos : 1 ≤ m := by omega
    omega
  omega

/-- General non-refinable up-edge classification whenever an increasing homomorphism
`φ : reflexiveCycle m x → reflexiveCycle n y` has no stationary edges
(`∀ i, φ (i + 1) = φ i + 1`) and `D` is non-contractible (`3 ≤ n`): impossible for `n = 3`
(directed `3`-cycles), and for `4 ≤ n` forces `D` symmetric, `T = neqSet φ φ' = Set.univ`, and `C`
directed (`∀ i, x i = .bwd` if `φ → φ'`, `∀ i, x i = .fwd` if `φ' → φ`). -/
theorem lemma_2_6_refine_of_all_inc {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hall_inc : ∀ i : ZMod m, φ (i + 1) = φ i + 1)
    (hup : IsUpEdge φ φ') :
    (∀ j : ZMod n, y j = .sym) ∧
    neqSet φ φ' = Set.univ ∧
    ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' → ∀ i : ZMod m, x i = .bwd) ∧
    ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ → ∀ i : ZMod m, x i = .fwd) := by
  classical
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · exfalso
    have hdir := zmod3_directed_of_isNonContractibleCycle y hnc
    have hex : ∃ u₀ : ZMod m, φ' u₀ = φ u₀ + 1 := by
      have hne : ∃ u₀ : ZMod m, φ u₀ ≠ φ' u₀ := by
        by_contra hall
        push Not at hall
        exact hup.1.1 (DFunLike.ext _ _ hall)
      obtain ⟨u₀, hu₀⟩ := hne
      exact ⟨u₀, (hup.2 u₀).resolve_left hu₀.symm⟩
    obtain ⟨u₀, hu₀⟩ := hex
    rcases hdir with hf | hb
    · have hC_fwd : ∀ i : ZMod m, (reflexiveCycle m x).Adj i (i + 1) := by
        intro i
        have hno_bwd : ¬ (reflexiveCycle m x).Adj (i + 1) i := by
          intro hcb
          have hD := φ.map_rel hcb
          rw [hall_inc i] at hD
          exact ((reflexiveCycle_adj_pred_iff (by decide) y (φ i)).mp hD) (hf (φ i))
        exact (reflexiveCycle_adj_succ_or_pred m x i).resolve_right hno_bwd
      rcases hup.1.2 with hadj | hadj
      · have hC : (reflexiveCycle m x).Adj (u₀ - 1) u₀ := by
          simpa [sub_add_cancel] using hC_fwd (u₀ - 1)
        have hD := hadj hC
        have hphi : φ' u₀ = φ (u₀ - 1) - 1 := by
          have h1 : φ u₀ = φ (u₀ - 1) + 1 := by simpa [sub_add_cancel] using hall_inc (u₀ - 1)
          rw [hu₀, h1, add_assoc]
          have h2eq : (1 : ZMod 3) + 1 = -1 := by decide
          rw [h2eq, ← sub_eq_add_neg]
        rw [hphi] at hD
        have hD' : (reflexiveCycle 3 y).Adj ((φ (u₀ - 1) - 1) + 1) (φ (u₀ - 1) - 1) := by
          simpa [sub_add_cancel] using hD
        exact ((reflexiveCycle_adj_pred_iff (by decide) y (φ (u₀ - 1) - 1)).mp hD') (hf _)
      · have hD := hadj (reflexiveCycle_isReflexive m x u₀)
        rw [hu₀] at hD
        exact ((reflexiveCycle_adj_pred_iff (by decide) y (φ u₀)).mp hD) (hf _)
    · have hC_bwd : ∀ i : ZMod m, (reflexiveCycle m x).Adj (i + 1) i := by
        intro i
        have hno_fwd : ¬ (reflexiveCycle m x).Adj i (i + 1) := by
          intro hcf
          have hD := φ.map_rel hcf
          rw [hall_inc i] at hD
          exact ((reflexiveCycle_adj_succ_iff (by decide) y (φ i)).mp hD) (hb (φ i))
        exact (reflexiveCycle_adj_succ_or_pred m x i).resolve_left hno_fwd
      rcases hup.1.2 with hadj | hadj
      · have hD := hadj (reflexiveCycle_isReflexive m x u₀)
        rw [hu₀] at hD
        exact ((reflexiveCycle_adj_succ_iff (by decide) y (φ u₀)).mp hD) (hb _)
      · have hC : (reflexiveCycle m x).Adj u₀ (u₀ - 1) := by
          simpa [sub_add_cancel] using hC_bwd (u₀ - 1)
        have hD := hadj hC
        have hphi : φ' u₀ = φ (u₀ - 1) - 1 := by
          have h1 : φ u₀ = φ (u₀ - 1) + 1 := by simpa [sub_add_cancel] using hall_inc (u₀ - 1)
          rw [hu₀, h1, add_assoc]
          have h2eq : (1 : ZMod 3) + 1 = -1 := by decide
          rw [h2eq, ← sub_eq_add_neg]
        rw [hphi] at hD
        have hD' : (reflexiveCycle 3 y).Adj (φ (u₀ - 1) - 1) ((φ (u₀ - 1) - 1) + 1) := by
          simpa [sub_add_cancel] using hD
        exact ((reflexiveCycle_adj_succ_iff (by decide) y (φ (u₀ - 1) - 1)).mp hD') (hb _)
  · have hne : φ ≠ φ' := hup.1.1
    have hneq_ne : (neqSet φ φ').Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      apply hne
      ext u
      by_contra hu
      have : u ∈ neqSet φ φ' := hu
      rw [h] at this
      exact this
    have hT_univ : neqSet φ φ' = Set.univ := by
      by_contra hnu
      have hex_adj : ∃ i : ZMod m, i ∈ neqSet φ φ' ∧ (i - 1) ∉ neqSet φ φ' := by
        obtain ⟨a, ha⟩ := hneq_ne
        have hex_out : ∃ b : ZMod m, b ∉ neqSet φ φ' := by
          by_contra hall
          push Not at hall
          apply hnu
          ext z; simp [hall z]
        obtain ⟨b, hb⟩ := hex_out
        have hreach : ∃ k : ℕ, (b + (k : ZMod m)) ∈ neqSet φ φ' := by
          refine ⟨(a - b).val, ?_⟩
          rw [ZMod.natCast_zmod_val]; simpa using ha
        let k := Nat.find hreach
        have hk_in : (b + (k : ZMod m)) ∈ neqSet φ φ' := Nat.find_spec hreach
        have hk_pos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          rw [this, Nat.cast_zero, add_zero] at hk_in
          exact hb hk_in
        have hk_prev : (b + ((k - 1 : ℕ) : ZMod m)) ∉ neqSet φ φ' :=
          Nat.find_min hreach (by omega)
        refine ⟨b + (k : ZMod m), hk_in, ?_⟩
        have hsub : b + (k : ZMod m) - 1 = b + ((k - 1 : ℕ) : ZMod m) := by
          have hk1 : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk1]
          push_cast; ring
        rwa [hsub]
      obtain ⟨i, hi, him1⟩ := hex_adj
      have him1_eq : φ' (i - 1) = φ (i - 1) := by
        by_contra hne'
        exact him1 (Ne.symm hne')
      have hupi : φ' i = φ i + 1 := neqSet_up_step hup ⟨i, hi⟩
      have hφ_im1 : φ i = φ (i - 1) + 1 := by
        have := hall_inc (i - 1)
        rwa [sub_add_cancel] at this
      have hadj_C : (reflexiveCycle m x).Adj (i - 1) i ∨ (reflexiveCycle m x).Adj i (i - 1) := by
        have := reflexiveCycle_adj_succ_or_pred m x (i - 1)
        rwa [sub_add_cancel] at this
      have hstep_D : (reflexiveCycle n y).Adj (φ' (i - 1)) (φ' i) ∨
          (reflexiveCycle n y).Adj (φ' i) (φ' (i - 1)) :=
        hadj_C.elim (fun h ↦ .inl (φ'.map_rel h)) (fun h ↦ .inr (φ'.map_rel h))
      rw [him1_eq, hupi, hφ_im1, add_assoc] at hstep_D
      have h11 : (1 : ZMod n) + 1 = 2 := by ring
      rw [h11] at hstep_D
      rcases reflexiveCycle_step_cases y hstep_D with h0 | h1 | h2
      · exact absurd h0.symm (zmod_ne_add_two (by omega) (φ (i - 1)))
      · have heq1 : φ (i - 1) = φ (i - 1) + 1 := add_right_cancel (by
          calc φ (i - 1) + 1 = φ (i - 1) + 2 := h1.symm
            _ = (φ (i - 1) + 1) + 1 := by ring)
        exact absurd heq1 (zmod_ne_add_one (by omega) (φ (i - 1)))
      · have h30 : ((3 : ℕ) : ZMod n) = 0 := by
          have : φ (i - 1) + ((3 : ℕ) : ZMod n) = φ (i - 1) + 0 := by
            calc φ (i - 1) + ((3 : ℕ) : ZMod n) = (φ (i - 1) + 2) + 1 := by ring
              _ = φ (i - 1) := h2.symm
              _ = φ (i - 1) + 0 := by ring
          exact add_left_cancel this
        have hv := congrArg ZMod.val h30
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
        omega
    have hall_neq : ∀ i : ZMod m, i ∈ neqSet φ φ' := fun i ↦ hT_univ ▸ Set.mem_univ i
    have hall_up : ∀ i : ZMod m, φ' i = φ i + 1 :=
      fun i ↦ neqSet_up_step hup ⟨i, hall_neq i⟩
    have hsurj : Function.Surjective φ := by
      have hshift : ∀ k : ℕ, φ (k : ZMod m) = φ 0 + (k : ZMod n) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          push_cast; rw [hall_inc _, ih]; ring
      intro d
      let k := (d - φ 0).val
      refine ⟨(k : ZMod m), ?_⟩
      rw [hshift k, ZMod.natCast_zmod_val, add_sub_cancel]
    have hfwd : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' →
        (∀ j : ZMod n, y j = .sym) ∧ (∀ i : ZMod m, x i = .bwd) := by
      intro hadj
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨i, hi_eq⟩ := hsurj j
        have hi_inc : φ ((i - 1) + 1) = φ (i - 1) + 1 := hall_inc (i - 1)
        have hp := inc_edge_fwd_step_props hm hn4 hadj (i - 1) hi_inc
          (hall_neq (i - 1)) (hall_neq (i - 1 + 1)) (hall_up (i - 1)) (hall_up (i - 1 + 1))
        have hi1 : i - 1 + 1 = i := sub_add_cancel i 1
        have := hp.2.1
        rwa [hi1, hi_eq] at this
      · have hp := inc_edge_fwd_step_props hm hn4 hadj i (hall_inc i)
          (hall_neq i) (hall_neq (i + 1)) (hall_up i) (hall_up (i + 1))
        exact hp.1
    have hbwd : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ →
        (∀ j : ZMod n, y j = .sym) ∧ (∀ i : ZMod m, x i = .fwd) := by
      intro hadj
      have hall_neq' : ∀ i : ZMod m, i ∈ neqSet φ' φ := fun i ↦ (hall_neq i).symm
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨i, hi_eq⟩ := hsurj j
        have hp := inc_edge_bwd_step_props hm hn4 hadj i (hall_inc i)
          (hall_neq' i) (hall_neq' (i + 1)) (hall_up i) (hall_up (i + 1))
        have := hp.2.1
        rwa [hi_eq] at this
      · have hp := inc_edge_bwd_step_props hm hn4 hadj i (hall_inc i)
          (hall_neq' i) (hall_neq' (i + 1)) (hall_up i) (hall_up (i + 1))
        exact hp.1
    refine ⟨?_, hT_univ, fun h ↦ (hfwd h).2, fun h ↦ (hbwd h).2⟩
    rcases hup.1.2 with h1 | h2
    · exact (hfwd h1).1
    · exact (hbwd h2).1

/-- **Lemma 2.6 Part (1) (`\label{lem:refine}`, `main.tex:443-444`)**: For `m = n ≥ 3` and any
non-contractible `D`, if `φ` is increasing and `φ ~ φ'` is a non-refinable up edge of
`homGraph C D` (vacuous for directed `3`-cycles `n = 3`), then `y` is symmetric
(`∀ j, y j = .sym`), `neqSet φ φ' = Set.univ`, and `x` is directed
(`∀ i, x i = .bwd` if `φ → φ'`, `∀ i, x i = .fwd` if `φ' → φ`). -/
theorem lemma_2_6_refine_part1 {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    (heq : m = n) {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : IsNonContractibleCycle (reflexiveCycle n y))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hinc : IsIncreasingHom φ)
    (hup : IsUpEdge φ φ')
    (_hnonref : IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ φ' ∨
                IsNonRefinableEdge (reflexiveCycle m x) (reflexiveCycle n y) φ' φ) :
    (∀ j : ZMod n, y j = .sym) ∧
    neqSet φ φ' = Set.univ ∧
    ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' → ∀ i : ZMod m, x i = .bwd) ∧
    ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ → ∀ i : ZMod m, x i = .fwd) :=
  lemma_2_6_refine_of_all_inc hm hn hnc (increasing_all_inc_of_eq hn heq hinc) hup

/-- Explicit counterexample refuting the literal statement of `Lemma 2.6(2)` (`\label{lem:refine}`,
`main.tex:445`): for `C = reflexiveCycle 6 +++++*` (`m = 6`), `D = reflexiveCycle 4 ++++` (`n = 4`),
`φ = (0,1,2,3,0,0)` (`homWind φ = 1`, `IsIncreasingHom φ`), and `φ' = (1,1,2,3,0,1)`, the edge
`φ → φ'` is a non-refinable up edge (`neqSet φ φ' = {0, 5}`), contradicting `|T| = 1`. -/
theorem lemma_2_6_refine_literal_part2_refuted :
    ∃ (x : ZMod 6 → OrientationSym) (y : ZMod 4 → OrientationSym)
      (φ φ' : (reflexiveCycle 6 x).Hom (reflexiveCycle 4 y)),
      4 < 6 ∧
      IsNonContractibleCycle (reflexiveCycle 4 y) ∧
      IsIncreasingHom φ ∧
      homWind φ = 1 ∧
      IsUpEdge φ φ' ∧
      IsNonRefinableEdge (reflexiveCycle 6 x) (reflexiveCycle 4 y) φ φ' ∧
      (Finset.univ.filter fun u : ZMod 6 ↦ φ u ≠ φ' u).card = 2 := by
  let x : ZMod 6 → OrientationSym := fun i ↦
    if i = 5 then .sym else .fwd
  let y : ZMod 4 → OrientationSym := fun _ ↦ .fwd
  let f : ZMod 6 → ZMod 4 := fun i ↦
    match i.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 0
  let f' : ZMod 6 → ZMod 4 := fun i ↦
    match i.val with
    | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 0 | _ => 1
  have hf_hom : ∀ ⦃u v : ZMod 6⦄, (reflexiveCycle 6 x).Adj u v →
      (reflexiveCycle 4 y).Adj (f u) (f v) := by
    intro u v huv; revert u v huv; decide
  have hf'_hom : ∀ ⦃u v : ZMod 6⦄, (reflexiveCycle 6 x).Adj u v →
      (reflexiveCycle 4 y).Adj (f' u) (f' v) := by
    intro u v huv; revert u v huv; decide
  let φ : (reflexiveCycle 6 x).Hom (reflexiveCycle 4 y) := ⟨f, @hf_hom⟩
  let φ' : (reflexiveCycle 6 x).Hom (reflexiveCycle 4 y) := ⟨f', @hf'_hom⟩
  have hnc : IsNonContractibleCycle (reflexiveCycle 4 y) := by
    refine ⟨⟨reflexiveCycle_isReflexive 4 y, by decide, ⟨?_⟩⟩, .inl (by decide)⟩
    let e : ZMod 4 ≃ Fin 4 := (@ZMod.finEquiv 4 ⟨by decide⟩).symm.toEquiv
    refine ⟨e, fun {a b} ↦ ?_⟩
    change (SimpleGraph.cycleGraph 4).Adj (e a) (e b) ↔
      a ≠ b ∧ ((reflexiveCycle 4 y).Adj a b ∨ (reflexiveCycle 4 y).Adj b a)
    rw [reflexiveCycle_adj, reflexiveCycle_adj]
    obtain ⟨u, rfl⟩ := e.symm.surjective a
    obtain ⟨v, rfl⟩ := e.symm.surjective b
    simp only [Equiv.apply_symm_apply]
    have h1 : ∀ z : Fin 4, (e.symm z + 1 : ZMod 4) = e.symm (z + 1) := by decide
    rw [h1 u, h1 v]
    have hinj : ∀ a b : Fin 4, e.symm a = e.symm b ↔ a = b := fun a b ↦ e.symm.injective.eq_iff
    rw [hinj u v, hinj v u, hinj v (u + 1), hinj u (v + 1)]
    revert u v; decide
  have hadj : (homGraph (reflexiveCycle 6 x) (reflexiveCycle 4 y)).Adj φ φ' := by
    intro u v huv; change (reflexiveCycle 4 y).Adj (f u) (f' v); revert u v huv; decide
  have hne : φ ≠ φ' := by
    intro heq
    have h0 : f 0 = f' 0 := congrArg (fun g ↦ g 0) heq
    revert h0; decide
  have hstep : ∀ u : ZMod 6, φ' u = φ u ∨ φ' u = φ u + 1 := by
    intro u; change f' u = f u ∨ f' u = f u + 1; revert u; decide
  have hinc : IsIncreasingHom φ := by
    refine ⟨fun i ↦ ?_, 0, ?_⟩
    · change cycleStepSign (f i) (f (i + 1)) = 1 ∨ cycleStepSign (f i) (f (i + 1)) = 0
      revert i; decide
    · change cycleStepSign (f 0) (f (0 + 1)) = 1; decide
  have hw : homWind φ = 1 := by
    change (∑ i : ZMod 6, cycleStepSign (f i) (f (i + 1))) / (4 : ℤ) = 1
    decide
  have hnonref : IsNonRefinableEdge (reflexiveCycle 6 x) (reflexiveCycle 4 y) φ φ' := by
    refine (lemma_2_4_mz_repaired hadj).mpr ?_
    intro u v
    have hneq_cases : ∀ w : ZMod 6, f w ≠ f' w → w = 0 ∨ w = 5 := by
      intro w hw; revert w hw; decide
    have h0_mem : 0 ∈ neqSet φ φ' := by change f 0 ≠ f' 0; decide
    have h5_mem : 5 ∈ neqSet φ φ' := by change f 5 ≠ f' 5; decide
    have h05 : (auxDigraphMZ (reflexiveCycle 6 x) (reflexiveCycle 4 y) φ φ').Adj
        ⟨0, h0_mem⟩ ⟨5, h5_mem⟩ := by
      refine ⟨?_, ?_⟩
      · change (reflexiveCycle 6 x).Adj 0 5; decide
      · change ¬ (reflexiveCycle 4 y).Adj (f' 0) (f 5); decide
    have h50 : (auxDigraphMZ (reflexiveCycle 6 x) (reflexiveCycle 4 y) φ φ').Adj
        ⟨5, h5_mem⟩ ⟨0, h0_mem⟩ := by
      refine ⟨?_, ?_⟩
      · change (reflexiveCycle 6 x).Adj 5 0; decide
      · change ¬ (reflexiveCycle 4 y).Adj (f' 5) (f 0); decide
    rcases hneq_cases u.1 u.2 with hu | hu <;> rcases hneq_cases v.1 v.2 with hv | hv
    · have : u = v := Subtype.ext (hu.trans hv.symm)
      rw [this]
    · have hu' : u = ⟨0, h0_mem⟩ := Subtype.ext hu
      have hv' : v = ⟨5, h5_mem⟩ := Subtype.ext hv
      rw [hu', hv']
      exact Relation.ReflTransGen.single h05
    · have hu' : u = ⟨5, h5_mem⟩ := Subtype.ext hu
      have hv' : v = ⟨0, h0_mem⟩ := Subtype.ext hv
      rw [hu', hv']
      exact Relation.ReflTransGen.single h50
    · have : u = v := Subtype.ext (hu.trans hv.symm)
      rw [this]
  have hcard2 : (Finset.univ.filter fun u : ZMod 6 ↦ φ u ≠ φ' u).card = 2 := by
    change (Finset.univ.filter fun u : ZMod 6 ↦ f u ≠ f' u).card = 2
    decide
  exact ⟨x, y, φ, φ', by decide, hnc, hinc, hw, ⟨⟨hne, .inl hadj⟩, hstep⟩, hnonref, hcard2⟩

/-- Explicit oriented-`C` counterexample (`m = 8 > n = 4`, `w = 2`) refuting literal `Lemma 2.6(2)`
(`main.tex:445`): for `C = reflexiveCycle 8 --------` (`∀ i, x i ≠ .sym`),
`D = reflexiveCycle 4 ****`, `φ(i) = i mod 4` (`homWind φ = 2`), and `φ'(i) = φ(i) + 1`, the edge
`φ → φ'` is a non-refinable up edge with `|neqSet φ φ'| = 8 ≠ 1` and `φ` non-constant on
`neqSet φ φ'`. -/
theorem lemma_2_6_refine_literal_part2_refuted_oriented :
    ∃ (x : ZMod 8 → OrientationSym) (y : ZMod 4 → OrientationSym)
      (φ φ' : (reflexiveCycle 8 x).Hom (reflexiveCycle 4 y)),
      4 < 8 ∧
      IsNonContractibleCycle (reflexiveCycle 4 y) ∧
      (∀ i : ZMod 8, x i ≠ .sym) ∧
      IsIncreasingHom φ ∧
      homWind φ = 2 ∧
      IsUpEdge φ φ' ∧
      IsNonRefinableEdge (reflexiveCycle 8 x) (reflexiveCycle 4 y) φ φ' ∧
      (Finset.univ.filter fun u : ZMod 8 ↦ φ u ≠ φ' u).card = 8 ∧
      (∃ u v : ZMod 8, u ∈ neqSet φ φ' ∧ v ∈ neqSet φ φ' ∧ φ u ≠ φ v) := by
  let x : ZMod 8 → OrientationSym := fun _ ↦ .bwd
  let y : ZMod 4 → OrientationSym := fun _ ↦ .sym
  let f : ZMod 8 → ZMod 4 := fun i ↦ (i.val : ZMod 4)
  let f' : ZMod 8 → ZMod 4 := fun i ↦ (i.val : ZMod 4) + 1
  have hf_hom : ∀ ⦃u v : ZMod 8⦄, (reflexiveCycle 8 x).Adj u v →
      (reflexiveCycle 4 y).Adj (f u) (f v) := by
    intro u v huv; revert u v huv; decide
  have hf'_hom : ∀ ⦃u v : ZMod 8⦄, (reflexiveCycle 8 x).Adj u v →
      (reflexiveCycle 4 y).Adj (f' u) (f' v) := by
    intro u v huv; revert u v huv; decide
  let φ : (reflexiveCycle 8 x).Hom (reflexiveCycle 4 y) := ⟨f, @hf_hom⟩
  let φ' : (reflexiveCycle 8 x).Hom (reflexiveCycle 4 y) := ⟨f', @hf'_hom⟩
  have hnc : IsNonContractibleCycle (reflexiveCycle 4 y) := by
    refine ⟨⟨reflexiveCycle_isReflexive 4 y, by decide, ⟨?_⟩⟩, .inl (by decide)⟩
    let e : ZMod 4 ≃ Fin 4 := (@ZMod.finEquiv 4 ⟨by decide⟩).symm.toEquiv
    refine ⟨e, fun {a b} ↦ ?_⟩
    change (SimpleGraph.cycleGraph 4).Adj (e a) (e b) ↔
      a ≠ b ∧ ((reflexiveCycle 4 y).Adj a b ∨ (reflexiveCycle 4 y).Adj b a)
    rw [reflexiveCycle_adj, reflexiveCycle_adj]
    obtain ⟨u, rfl⟩ := e.symm.surjective a
    obtain ⟨v, rfl⟩ := e.symm.surjective b
    simp only [Equiv.apply_symm_apply]
    have h1 : ∀ z : Fin 4, (e.symm z + 1 : ZMod 4) = e.symm (z + 1) := by decide
    rw [h1 u, h1 v]
    have hinj : ∀ a b : Fin 4, e.symm a = e.symm b ↔ a = b := fun a b ↦ e.symm.injective.eq_iff
    rw [hinj u v, hinj v u, hinj v (u + 1), hinj u (v + 1)]
    revert u v; decide
  have hadj : (homGraph (reflexiveCycle 8 x) (reflexiveCycle 4 y)).Adj φ φ' := by
    intro u v huv; change (reflexiveCycle 4 y).Adj (f u) (f' v); revert u v huv; decide
  have hne : φ ≠ φ' := by
    intro heq
    have h0 : f 0 = f' 0 := congrArg (fun g ↦ g 0) heq
    revert h0; decide
  have hstep : ∀ u : ZMod 8, φ' u = φ u ∨ φ' u = φ u + 1 := by
    intro u; change f' u = f u ∨ f' u = f u + 1; revert u; decide
  have hinc : IsIncreasingHom φ := by
    refine ⟨fun i ↦ ?_, 0, ?_⟩
    · change cycleStepSign (f i) (f (i + 1)) = 1 ∨ cycleStepSign (f i) (f (i + 1)) = 0
      revert i; decide
    · change cycleStepSign (f 0) (f (0 + 1)) = 1; decide
  have hw : homWind φ = 2 := by
    change (∑ i : ZMod 8, cycleStepSign (f i) (f (i + 1))) / (4 : ℤ) = 2
    decide
  have hmem : ∀ i : ZMod 8, i ∈ neqSet φ φ' := fun i ↦ by
    change f i ≠ f' i; revert i; decide
  have hnonref : IsNonRefinableEdge (reflexiveCycle 8 x) (reflexiveCycle 4 y) φ φ' := by
    refine (lemma_2_4_mz_repaired hadj).mpr ?_
    have hstep_aux : ∀ i : ZMod 8,
        (auxDigraphMZ (reflexiveCycle 8 x) (reflexiveCycle 4 y) φ φ').Adj
          ⟨i + 1, hmem (i + 1)⟩ ⟨i, hmem i⟩ := by
      intro i
      refine ⟨?_, ?_⟩
      · change (reflexiveCycle 8 x).Adj (i + 1) i; revert i; decide
      · change ¬ (reflexiveCycle 4 y).Adj (f' (i + 1)) (f i); revert i; decide
    have hwalk : ∀ (d : ℕ) (w : ZMod 8),
        Relation.ReflTransGen
          (auxDigraphMZ (reflexiveCycle 8 x) (reflexiveCycle 4 y) φ φ').Adj
          ⟨w + (d : ZMod 8), hmem _⟩ ⟨w, hmem w⟩ := by
      intro d
      induction d with
      | zero =>
        intro w
        simp only [Nat.cast_zero, add_zero]
        exact Relation.ReflTransGen.refl
      | succ d ih =>
        intro w
        have h1 : w + ((d + 1 : ℕ) : ZMod 8) = (w + (d : ZMod 8)) + 1 := by push_cast; ring
        have hs := hstep_aux (w + (d : ZMod 8))
        have hhead : Relation.ReflTransGen
            (auxDigraphMZ (reflexiveCycle 8 x) (reflexiveCycle 4 y) φ φ').Adj
            ⟨w + ((d + 1 : ℕ) : ZMod 8), hmem _⟩ ⟨w + (d : ZMod 8), hmem _⟩ := by
          refine Relation.ReflTransGen.single ?_
          convert hs using 2
        exact Relation.ReflTransGen.trans hhead (ih w)
    intro u v
    have huv := hwalk (u.1 - v.1).val v.1
    have hadd : v.1 + ((u.1 - v.1).val : ZMod 8) = u.1 := by
      rw [ZMod.natCast_zmod_val]; ring
    convert huv using 1
    exact Subtype.ext hadd.symm
  have hcard8 : (Finset.univ.filter fun u : ZMod 8 ↦ φ u ≠ φ' u).card = 8 := by
    change (Finset.univ.filter fun u : ZMod 8 ↦ f u ≠ f' u).card = 8
    decide
  refine ⟨x, y, φ, φ', by decide, hnc, ?_, hinc, hw, ⟨⟨hne, .inl hadj⟩, hstep⟩, hnonref,
    hcard8, 0, 1, hmem 0, hmem 1, ?_⟩
  · intro i; decide
  · change f 0 ≠ f 1; decide

end Papers.arxiv_2501_01599
