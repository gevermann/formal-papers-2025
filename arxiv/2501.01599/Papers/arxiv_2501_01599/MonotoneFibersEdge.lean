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

public import Papers.arxiv_2501_01599.MonotoneFibersLift
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Edge Wind Invariance and Up-Edge Projection

This helper module for `MonotoneFibers.lean` proves:
- `cycleStepSign_edge_diff`, `homIncrease_eq_of_adj`, and `homWind_eq_of_adj`: single-edge
  wind invariance for strongly non-contractible `D`,
- `homLiftInt_of_isUpEdge` and `monotonePushUp_of_isUpEdge`: every up edge `φ ~ φ'` projects
  via `monotonePushUp` to equality or an up edge `φ⁺ ~ φ'⁺`,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-! ### Strong Non-Contractibility Geometry Helpers -/

private lemma exists_add_mul_eq_nat_edge (m : ℕ) [NeZero m] (k : ℤ) :
    ∃ q r : ℕ, k + (q : ℤ) * (m : ℤ) = (r : ℤ) := by
  have hm1 : 1 ≤ m := NeZero.pos m
  refine ⟨k.natAbs, (k + (k.natAbs : ℤ) * (m : ℤ)).toNat, ?_⟩
  have hge : 0 ≤ k + (k.natAbs : ℤ) * (m : ℤ) := by
    cases k with
    | ofNat n => dsimp [Int.natAbs]; nlinarith
    | negSucc n =>
      have : (Int.negSucc n).natAbs = n + 1 := rfl
      rw [this]
      nlinarith [show (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) from rfl]
  exact (Int.toNat_of_nonneg hge).symm

private lemma zmod_cast_eq_of_add_mul_edge {m : ℕ} (k : ℤ) (q r : ℕ)
    (h : k + (q : ℤ) * (m : ℤ) = (r : ℤ)) : (k : ZMod m) = (r : ZMod m) := by
  have hcast := congrArg (Int.cast : ℤ → ZMod m) h
  push_cast at hcast
  simpa using hcast

private lemma zmod_val_intCast_eq {m : ℕ} [NeZero m] (a : ZMod m) :
    ((a.val : ℤ) : ZMod m) = a := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zmod_ne_add_three {n : ℕ} (hn : 4 ≤ n) (d : ZMod n) : d ≠ d + 3 := by
  intro h
  have h3 : ((3 : ℕ) : ZMod n) = 0 := add_left_cancel (by
    calc d + ((3 : ℕ) : ZMod n) = d + 3 := by norm_num
      _ = d := h.symm
      _ = d + 0 := by ring)
  have hv := congrArg ZMod.val h3
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv; omega

private lemma not_adj_add_two_either_of_four {n : ℕ} (hn : 4 ≤ n) (y : ZMod n → OrientationSym)
    (d : ZMod n)
    (h : (reflexiveCycle n y).Adj d (d + 2) ∨ (reflexiveCycle n y).Adj (d + 2) d) : False := by
  rcases reflexiveCycle_step_cases y h with he | he | he
  · exact zmod_ne_add_two (by omega) d he.symm
  · exact zmod_ne_add_one (by omega) (d + 1) (by
      calc d + 1 = d + 2 := he.symm
        _ = (d + 1) + 1 := by ring)
  · exact zmod_ne_add_three hn d (by
      calc d = (d + 2) + 1 := he
        _ = d + 3 := by ring)

theorem not_adj_add_two_of_four {n : ℕ} (hn : 4 ≤ n) (y : ZMod n → OrientationSym)
    (d : ZMod n) : ¬ (reflexiveCycle n y).Adj d (d + 2) :=
  fun h ↦ not_adj_add_two_either_of_four hn y d (.inl h)

private lemma zmod3_add_two_eq_sub_one (u : ZMod 3) : u + 2 = u - 1 := by
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  calc u + 2 = (u - 1) + ((3 : ℕ) : ZMod 3) := by push_cast; ring
    _ = u - 1 := by rw [h3, add_zero]

theorem not_both_adj_succ_pred_of_dir3 (y : ZMod 3 → OrientationSym)
    (hdir : (∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd)) {u v : ZMod 3}
    (h1 : (reflexiveCycle 3 y).Adj u (u + 1)) (h2 : (reflexiveCycle 3 y).Adj v (v + 2)) :
    False := by
  have h2' : (reflexiveCycle 3 y).Adj ((v - 1) + 1) (v - 1) := by
    rw [show (v - 1) + 1 = v by ring]; rwa [zmod3_add_two_eq_sub_one] at h2
  have hy1 := (reflexiveCycle_adj_succ_iff (by decide) y u).mp h1
  have hy2 := (reflexiveCycle_adj_pred_iff (by decide) y (v - 1)).mp h2'
  rcases hdir with hf | hb
  · exact hy2 (hf (v - 1))
  · exact hy1 (hb u)

theorem strongNC_no_jump2_fwd {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (d : ZMod n) (h1 : (reflexiveCycle n y).Adj d (d + 1))
    (h2 : (reflexiveCycle n y).Adj d (d + 2)) : False := by
  rcases hnc with hn4 | ⟨hn3, hdir⟩
  · exact not_adj_add_two_of_four hn4 y d h2
  · subst hn3; exact not_both_adj_succ_pred_of_dir3 y hdir h1 h2

theorem strongNC_no_jump2_bwd {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (d : ZMod n) (h1 : (reflexiveCycle n y).Adj (d + 1) d)
    (h2 : (reflexiveCycle n y).Adj (d + 2) d) : False := by
  rcases hnc with hn4 | ⟨hn3, hdir⟩
  · exact not_adj_add_two_either_of_four hn4 y d (.inr h2)
  · subst hn3
    have h1' : (reflexiveCycle 3 y).Adj (d + 1) ((d + 1) + 2) := by
      have heq : d = (d + 1) + 2 :=
        (calc d = d + 1 - 1 := by ring
          _ = (d + 1) + 2 := (zmod3_add_two_eq_sub_one (d + 1)).symm)
      rwa [← heq]
    have h2' : (reflexiveCycle 3 y).Adj (d + 2) ((d + 2) + 1) := by
      have heq : d = (d + 2) + 1 :=
        (calc d = (d - 1) + 1 := by ring
          _ = (d + 2) + 1 := by rw [zmod3_add_two_eq_sub_one])
      rwa [← heq]
    exact not_both_adj_succ_pred_of_dir3 y hdir h2' h1'

/-! ### Discrete Curl Identity and Edge Wind Invariance (`Fact 1.3`) -/

private lemma step_of_adj {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym) {u v : ZMod n}
    (huv : (reflexiveCycle n y).Adj u v) :
    (cycleStepSign u v = 0 ∨ cycleStepSign u v = 1 ∨ cycleStepSign u v = -1) ∧
    v = u + (cycleStepSign u v : ZMod n) := by
  rcases reflexiveCycle_step_cases y (.inl huv) with h0 | h1 | h2
  · exact ⟨.inl (by rw [h0, cycleStepSign_self hn]), by rw [h0, cycleStepSign_self hn]; simp⟩
  · exact ⟨.inr (.inl (by rw [h1, cycleStepSign_succ])),
      by rw [h1, cycleStepSign_succ]; push_cast; rfl⟩
  · exact ⟨.inr (.inr (by rw [h2, cycleStepSign_pred hn])), by
      rw [h2, cycleStepSign_pred hn]; push_cast; ring⟩

private lemma cycleStepSign_neg {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {u v : ZMod n} (huv : (reflexiveCycle n y).Adj u v) :
    cycleStepSign v u = - cycleStepSign u v := by
  rcases reflexiveCycle_step_cases y (.inl huv) with h0 | h1 | h2
  · rw [h0, cycleStepSign_self hn, neg_zero]
  · rw [h1, cycleStepSign_pred hn, cycleStepSign_succ]
  · rw [h2, cycleStepSign_succ, cycleStepSign_pred hn]; norm_num

private lemma int_eq_zero_of_abs_le_three_four {n : ℕ} (hn4 : 4 ≤ n) (d : ℤ)
    (hd1 : -3 ≤ d) (hd2 : d ≤ 3) (hdz : (d : ZMod n) = 0) : d = 0 := by
  have hdvd : (n : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d n).mp hdz
  rcases hdvd with ⟨q, hq⟩
  have hn4' : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn4
  have : q = 0 := by nlinarith
  nlinarith

private lemma int_cases_of_abs_le_three_three (d : ℤ) (hd1 : -3 ≤ d) (hd2 : d ≤ 3)
    (hdz : (d : ZMod 3) = 0) : d = 0 ∨ d = 3 ∨ d = -3 := by
  have hdvd : (3 : ℤ) ∣ d := (ZMod.intCast_zmod_eq_zero_iff_dvd d 3).mp hdz
  rcases hdvd with ⟨q, rfl⟩
  have : q = 0 ∨ q = 1 ∨ q = -1 := by omega
  rcases this with rfl | rfl | rfl <;> omega

private lemma adj_succ_of_step_eq_one {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    {u v : ZMod n} (huv : (reflexiveCycle n y).Adj u v) (hs : cycleStepSign u v = 1) :
    (reflexiveCycle n y).Adj u (u + 1) := by
  have h := (step_of_adj hn y huv).2
  rw [hs, Int.cast_one] at h
  rwa [← h]

private lemma adj_add_two_of_step_eq_neg_one (y : ZMod 3 → OrientationSym)
    {u v : ZMod 3} (huv : (reflexiveCycle 3 y).Adj u v) (hs : cycleStepSign u v = -1) :
    (reflexiveCycle 3 y).Adj u (u + 2) := by
  have h := (step_of_adj (by decide) y huv).2
  rw [hs, Int.cast_neg, Int.cast_one] at h
  have h2 : u + (-1 : ZMod 3) = u + 2 := by
    calc u + (-1 : ZMod 3) = u - 1 := by ring
      _ = u + 2 := (zmod3_add_two_eq_sub_one u).symm
  rw [h2] at h
  rwa [← h]

private lemma curl_triangle_zero {n : ℕ} (hn : 3 ≤ n) (y : ZMod n → OrientationSym)
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {u v w : ZMod n} (huv : (reflexiveCycle n y).Adj u v)
    (hvw : (reflexiveCycle n y).Adj v w) (huw : (reflexiveCycle n y).Adj u w) :
    cycleStepSign u w = cycleStepSign u v + cycleStepSign v w := by
  obtain ⟨huv_m, huv_e⟩ := step_of_adj hn y huv
  obtain ⟨hvw_m, hvw_e⟩ := step_of_adj hn y hvw
  obtain ⟨huw_m, huw_e⟩ := step_of_adj hn y huw
  have hmod : ((cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) : ℤ) : ZMod n) =
      0 := by
    have h2 : w = u + ((cycleStepSign u v + cycleStepSign v w : ℤ) : ZMod n) := by
      calc w = v + (cycleStepSign v w : ZMod n) := hvw_e
        _ = (u + (cycleStepSign u v : ZMod n)) + (cycleStepSign v w : ZMod n) :=
            congrArg (· + (cycleStepSign v w : ZMod n)) huv_e
        _ = u + ((cycleStepSign u v + cycleStepSign v w : ℤ) : ZMod n) := by push_cast; ring
    have h3 := add_left_cancel (huw_e.symm.trans h2)
    rw [Int.cast_sub, Int.cast_add, sub_eq_zero]
    push_cast at h3
    exact h3
  have hbd : -3 ≤ cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) ∧
      cycleStepSign u w - (cycleStepSign u v + cycleStepSign v w) ≤ 3 := by
    rcases huw_m with h | h | h <;> rcases huv_m with h1 | h1 | h1 <;>
      rcases hvw_m with h2 | h2 | h2 <;> omega
  rcases hnc with hn4 | ⟨hn3, hdir⟩
  · have := int_eq_zero_of_abs_le_three_four hn4 _ hbd.1 hbd.2 hmod
    omega
  · subst hn3
    rcases int_cases_of_abs_le_three_three _ hbd.1 hbd.2 hmod with h0 | hpos | hneg
    · omega
    · exfalso
      have h1 : cycleStepSign u w = 1 := by
        rcases huw_m with h | h | h <;> rcases huv_m with h1 | h1 | h1 <;>
          rcases hvw_m with h2 | h2 | h2 <;> omega
      have h2 : cycleStepSign u v = -1 := by
        rcases huw_m with h | h | h <;> rcases huv_m with h1 | h1 | h1 <;>
          rcases hvw_m with h2 | h2 | h2 <;> omega
      exact not_both_adj_succ_pred_of_dir3 y hdir
        (adj_succ_of_step_eq_one (by decide) y huw h1)
        (adj_add_two_of_step_eq_neg_one y huv h2)
    · exfalso
      have h1 : cycleStepSign u v = 1 := by
        rcases huw_m with h | h | h <;> rcases huv_m with h1 | h1 | h1 <;>
          rcases hvw_m with h2 | h2 | h2 <;> omega
      have h2 : cycleStepSign u w = -1 := by
        rcases huw_m with h | h | h <;> rcases huv_m with h1 | h1 | h1 <;>
          rcases hvw_m with h2 | h2 | h2 <;> omega
      exact not_both_adj_succ_pred_of_dir3 y hdir
        (adj_succ_of_step_eq_one (by decide) y huv h1)
        (adj_add_two_of_step_eq_neg_one y huw h2)

/-- Along any arc `φ → φ'` in `homGraph` (for strongly non-contractible `D`), the edge step
change satisfies the exact discrete curl identity `s' - s = b - a` over `ℤ`. -/
theorem cycleStepSign_edge_diff {m n : ℕ} (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ') (i : ZMod m) :
    cycleStepSign (φ' i) (φ' (i + 1)) - cycleStepSign (φ i) (φ (i + 1)) =
      cycleStepSign (φ (i + 1)) (φ' (i + 1)) - cycleStepSign (φ i) (φ' i) := by
  have ha_adj := hadj (reflexiveCycle_isReflexive m x i)
  have hb_adj := hadj (reflexiveCycle_isReflexive m x (i + 1))
  rcases reflexiveCycle_adj_succ_or_pred m x i with hc | hc
  · have h1 := curl_triangle_zero hn y hnc (φ.map_rel hc) hb_adj (hadj hc)
    have h2 := curl_triangle_zero hn y hnc ha_adj (φ'.map_rel hc) (hadj hc)
    omega
  · have h1 := curl_triangle_zero hn y hnc (φ.map_rel hc) ha_adj (hadj hc)
    have h2 := curl_triangle_zero hn y hnc hb_adj (φ'.map_rel hc) (hadj hc)
    have hn1 := cycleStepSign_neg hn y (φ.map_rel hc)
    have hn2 := cycleStepSign_neg hn y (φ'.map_rel hc)
    omega

theorem homIncrease_eq_of_adj {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ') :
    homIncrease φ' = homIncrease φ := by
  have hsub : homIncrease φ' - homIncrease φ = 0 := by
    rw [homIncrease_def, homIncrease_def, ← Finset.sum_sub_distrib]
    calc ∑ i : ZMod m, (cycleStepSign (φ' i) (φ' (i + 1)) - cycleStepSign (φ i) (φ (i + 1)))
        = ∑ i : ZMod m, (cycleStepSign (φ (i + 1)) (φ' (i + 1)) - cycleStepSign (φ i) (φ' i)) :=
            Finset.sum_congr rfl fun i _ ↦ cycleStepSign_edge_diff hn hnc hadj i
      _ = (∑ i : ZMod m, cycleStepSign (φ (i + 1)) (φ' (i + 1))) -
          (∑ i : ZMod m, cycleStepSign (φ i) (φ' i)) := by rw [Finset.sum_sub_distrib]
      _ = 0 := by
          have hs : (∑ i : ZMod m, cycleStepSign (φ (i + 1)) (φ' (i + 1))) =
              ∑ i : ZMod m, cycleStepSign (φ i) (φ' i) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod m)) fun i ↦ cycleStepSign (φ i) (φ' i)
          rw [hs, sub_self]
  omega

theorem homWind_eq_of_adj {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hadj : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ') :
    homWind φ' = homWind φ := by
  rw [homWind_def, homWind_def, homIncrease_eq_of_adj hn hnc hadj]

theorem homLiftInt_of_isUpEdge {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hup : IsUpEdge φ φ') (k : ℤ) :
    homLiftInt φ' k + (if φ' 0 = φ 0 + 1 then (1 : ℤ) else 0) =
      homLiftInt φ k + (if φ' (k : ZMod m) = φ (k : ZMod m) + 1 then (1 : ℤ) else 0) := by
  have hstep_sign : ∀ u : ZMod m,
      cycleStepSign (φ u) (φ' u) = if φ' u = φ u + 1 then (1 : ℤ) else 0 := by
    intro u
    rcases hup.2 u with h | h
    · rw [h, cycleStepSign_self hn]
      exact (ite_eq_right_iff.mpr fun hp ↦ absurd hp (zmod_ne_add_one (by omega) (φ u))).symm
    · simp [h, cycleStepSign_succ]
  have hdiff_nat : ∀ t : ℕ, homLiftNat φ' t + cycleStepSign (φ 0) (φ' 0) =
      homLiftNat φ t + cycleStepSign (φ (t : ZMod m)) (φ' (t : ZMod m)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [homLiftNat_succ, homLiftNat_succ]
      have hcd : cycleStepSign (φ' (t : ZMod m)) (φ' ((t + 1 : ℕ) : ZMod m)) -
          cycleStepSign (φ (t : ZMod m)) (φ ((t + 1 : ℕ) : ZMod m)) =
          cycleStepSign (φ ((t + 1 : ℕ) : ZMod m)) (φ' ((t + 1 : ℕ) : ZMod m)) -
          cycleStepSign (φ (t : ZMod m)) (φ' (t : ZMod m)) := by
        have hcast : ((t + 1 : ℕ) : ZMod m) = (t : ZMod m) + 1 := by push_cast; ring
        rw [hcast]
        rcases hup.1.2 with hadj | hadj
        · exact cycleStepSign_edge_diff hn hnc hadj (t : ZMod m)
        · have := cycleStepSign_edge_diff hn hnc hadj (t : ZMod m)
          have h1 : ∀ u, cycleStepSign (φ' u) (φ u) = - cycleStepSign (φ u) (φ' u) := by
            intro u
            rcases hup.2 u with h | h
            · simp [h, cycleStepSign_self hn]
            · rw [h, cycleStepSign_succ, cycleStepSign_pred hn]
          rw [h1, h1] at this
          omega
      omega
  obtain ⟨q, r, hqr⟩ := exists_add_mul_eq_nat_edge m k
  have hinc_eq : homIncrease φ' = homIncrease φ := by
    rcases hup.1.2 with hadj | hadj
    · exact homIncrease_eq_of_adj hn hnc hadj
    · exact (homIncrease_eq_of_adj hn hnc hadj).symm
  have hL : homLiftInt φ k = homLiftNat φ r - (q : ℤ) * homIncrease φ := by
    have := homLiftInt_add_mul_m φ k q; rw [hqr, homLiftInt_natCast] at this; omega
  have hL' : homLiftInt φ' k = homLiftNat φ' r - (q : ℤ) * homIncrease φ' := by
    have := homLiftInt_add_mul_m φ' k q; rw [hqr, homLiftInt_natCast] at this; omega
  have hk_mod : (k : ZMod m) = (r : ZMod m) := zmod_cast_eq_of_add_mul_edge k q r hqr
  rw [hL, hL', hinc_eq, ← hstep_sign 0, hk_mod, ← hstep_sign (r : ZMod m)]
  have := hdiff_nat r
  omega

/-! ### Up-Edge Projection onto `Mon_w(C, D)` via `monotonePushUp` -/

/-- For any up edge `φ ~ φ'` with `0 < homIncrease φ`, the canonical monotone push-ups
satisfy `φ⁺ = φ'⁺` or `IsUpEdge φ⁺ φ'⁺`. -/
theorem monotonePushUp_of_isUpEdge {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {φ φ' : (reflexiveCycle m x).Hom (reflexiveCycle n y)} (hup : IsUpEdge φ φ')
    (hinc : 0 < homIncrease φ) :
    ∃ hinc' : 0 < homIncrease φ',
      (∀ u : ZMod m, monotonePushUp hn φ' hinc' u = monotonePushUp hn φ hinc u ∨
        monotonePushUp hn φ' hinc' u = monotonePushUp hn φ hinc u + 1) ∧
      (monotonePushUp hn φ hinc = monotonePushUp hn φ' hinc' ∨
        IsUpEdge (monotonePushUp hn φ hinc) (monotonePushUp hn φ' hinc')) := by
  have hinc_eq : homIncrease φ' = homIncrease φ := by
    rcases hup.1.2 with hadj | hadj
    · exact homIncrease_eq_of_adj hn hnc hadj
    · exact (homIncrease_eq_of_adj hn hnc hadj).symm
  have hinc' : 0 < homIncrease φ' := by omega
  refine ⟨hinc', ?_⟩
  let s0 : ℤ := if φ' 0 = φ 0 + 1 then 1 else 0
  have hs0_def : (if φ' 0 = φ 0 + 1 then (1 : ℤ) else 0) = s0 := rfl
  have hpush_bd : ∀ k : ℤ, pushUpLiftInt φ k ≤ pushUpLiftInt φ' k + s0 ∧
      pushUpLiftInt φ' k + s0 ≤ pushUpLiftInt φ k + 1 := by
    intro k; constructor
    · obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt φ k
      have h1 := homLiftInt_of_isUpEdge hn hnc hup (k - (t : ℤ))
      rw [hs0_def] at h1
      have hle' := le_pushUpLiftInt_of_le φ' hinc' (by omega : k - (t : ℤ) ≤ k)
      rw [hEq]; split_ifs at h1 <;> omega
    · obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt φ' k
      have h1 := homLiftInt_of_isUpEdge hn hnc hup (k - (t : ℤ))
      rw [hs0_def] at h1
      have hle := le_pushUpLiftInt_of_le φ hinc (by omega : k - (t : ℤ) ≤ k)
      rw [hEq]; split_ifs at h1 <;> omega
  have hφ0_s : φ' 0 = φ 0 + (s0 : ZMod n) := by
    simp only [s0]; split_ifs with h
    · simpa using h
    · simp [(hup.2 0).resolve_right h]
  let Φ := monotonePushUp hn φ hinc
  let Φ' := monotonePushUp hn φ' hinc'
  have hp_eq : ∀ k j : ℤ, pushUpLiftInt φ k = pushUpLiftInt φ j →
      Φ (k : ZMod m) = Φ (j : ZMod m) := by
    intro k j h
    rw [monotonePushUp_apply_int hn φ hinc, monotonePushUp_apply_int hn φ hinc, h]
  have hq_eq : ∀ k j : ℤ, pushUpLiftInt φ' k + s0 = pushUpLiftInt φ' j + s0 →
      Φ' (k : ZMod m) = Φ' (j : ZMod m) := by
    intro k j h
    have hp' : pushUpLiftInt φ' k = pushUpLiftInt φ' j := by omega
    rw [monotonePushUp_apply_int hn φ' hinc', monotonePushUp_apply_int hn φ' hinc', hp']
  have hqp_eq : ∀ k j : ℤ, pushUpLiftInt φ' k + s0 = pushUpLiftInt φ j →
      Φ' (k : ZMod m) = Φ (j : ZMod m) := by
    intro k j h
    have hp' : pushUpLiftInt φ' k = pushUpLiftInt φ j - s0 := by omega
    rw [monotonePushUp_apply_int hn φ' hinc', monotonePushUp_apply_int hn φ hinc, hφ0_s, hp']
    push_cast; ring
  have hqp_succ : ∀ k j : ℤ, pushUpLiftInt φ' k + s0 = pushUpLiftInt φ j + 1 →
      Φ' (k : ZMod m) = Φ (j : ZMod m) + 1 := by
    intro k j h
    have hp' : pushUpLiftInt φ' k = pushUpLiftInt φ j + 1 - s0 := by omega
    rw [monotonePushUp_apply_int hn φ' hinc', monotonePushUp_apply_int hn φ hinc, hφ0_s, hp']
    push_cast; ring
  have hstep_val : ∀ k : ℤ, Φ' (k : ZMod m) = Φ (k : ZMod m) ∨
      Φ' (k : ZMod m) = Φ (k : ZMod m) + 1 := by
    intro k; have hb := hpush_bd k
    rcases le_or_gt (pushUpLiftInt φ' k + s0) (pushUpLiftInt φ k) with hle | hlt
    · exact .inl (hqp_eq k k (le_antisymm hle hb.1))
    · exact .inr (hqp_succ k k (by omega))
  have hstep_u : ∀ u : ZMod m, Φ' u = Φ u ∨ Φ' u = Φ u + 1 := fun u ↦ by
    have hu : ((u.val : ℤ) : ZMod m) = u := zmod_val_intCast_eq u
    simpa [hu] using hstep_val (u.val : ℤ)
  refine ⟨hstep_u, ?_⟩
  by_cases heq : Φ = Φ'
  · exact .inl heq
  · refine .inr ⟨⟨heq, ?_⟩, hstep_u⟩
    have h_move_edge : ∀ k : ℤ, pushUpLiftInt φ' k + s0 = pushUpLiftInt φ k + 1 →
        ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' →
          (reflexiveCycle n y).Adj (Φ (k : ZMod m)) (Φ' (k : ZMod m))) ∧
        ((homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ →
          (reflexiveCycle n y).Adj (Φ' (k : ZMod m)) (Φ (k : ZMod m))) := by
      intro k hk
      obtain ⟨t, _, hEq⟩ := exists_eq_pushUpLiftInt φ' k
      have h1 := homLiftInt_of_isUpEdge hn hnc hup (k - (t : ℤ))
      rw [hs0_def] at h1
      have hle_φ := le_pushUpLiftInt_of_le φ hinc (by omega : k - (t : ℤ) ≤ k)
      have hs_eq : φ' ((k - (t : ℤ) : ℤ) : ZMod m) = φ ((k - (t : ℤ) : ℤ) : ZMod m) + 1 ∧
          homLiftInt φ (k - (t : ℤ)) = pushUpLiftInt φ k := by
        by_cases hif : φ' ((k - (t : ℤ) : ℤ) : ZMod m) = φ ((k - (t : ℤ) : ℤ) : ZMod m) + 1
        · rw [ite_eq_left_iff.mpr fun hn' ↦ absurd hif hn'] at h1
          exact ⟨hif, by omega⟩
        · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hif] at h1
          exfalso; omega
      have hφ_eq : φ ((k - (t : ℤ) : ℤ) : ZMod m) = Φ (k : ZMod m) := by
        rw [homLiftInt_cast_zmod hn φ, hs_eq.2]; exact (monotonePushUp_apply_int hn φ hinc k).symm
      have hφ'_eq : φ' ((k - (t : ℤ) : ℤ) : ZMod m) = Φ' (k : ZMod m) := by
        rw [hs_eq.1, hφ_eq]; exact (hqp_succ k k hk).symm
      constructor <;> intro hadj <;> rw [← hφ_eq, ← hφ'_eq] <;>
        exact hadj (reflexiveCycle_isReflexive m x _)
    have h_jump2 : ∀ k : ℤ, pushUpLiftInt φ' (k + 1) + s0 = pushUpLiftInt φ k + 2 →
        pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 ∧
        pushUpLiftInt φ' k + s0 = pushUpLiftInt φ k + 1 ∧
        φ ((k + 1 : ℤ) : ZMod m) = φ (k : ZMod m) + 1 ∧
        φ' ((k + 1 : ℤ) : ZMod m) = φ (k : ZMod m) + 2 := by
      intro k hk2
      have hb := pushUpLiftInt_step_bounds hn φ hinc k
      have hb' := pushUpLiftInt_step_bounds hn φ' hinc' k
      have hd0 := hpush_bd k; have hd1 := hpush_bd (k + 1)
      have hpk1 : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 := by omega
      have hqk : pushUpLiftInt φ' k + s0 = pushUpLiftInt φ k + 1 := by omega
      have hqk1 : pushUpLiftInt φ' (k + 1) = pushUpLiftInt φ' k + 1 := by omega
      obtain ⟨hL0, hL1⟩ := pushUpLiftInt_eq_of_succ_eq_add_one hn φ hinc k hpk1
      obtain ⟨_, hL1'⟩ := pushUpLiftInt_eq_of_succ_eq_add_one hn φ' hinc' k hqk1
      have h1_up := homLiftInt_of_isUpEdge hn hnc hup (k + 1)
      rw [hs0_def] at h1_up
      have hk1_step : φ' ((k + 1 : ℤ) : ZMod m) = φ ((k + 1 : ℤ) : ZMod m) + 1 := by
        by_contra hne
        rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hne] at h1_up
        omega
      have hφ_k1 : φ ((k + 1 : ℤ) : ZMod m) = φ (k : ZMod m) + 1 := by
        have hstep := homLiftInt_succ φ k
        have hdiff : homLiftInt φ (k + 1) - homLiftInt φ k = 1 := by omega
        have hcast : ((k : ZMod m) + 1) = ((k + 1 : ℤ) : ZMod m) := by push_cast; ring
        rw [hdiff] at hstep; rw [← hcast] at hstep ⊢
        exact succ_of_cycleStepSign_eq_one hn φ (k : ZMod m) hstep.symm
      refine ⟨hpk1, hqk, hφ_k1, ?_⟩
      rw [hk1_step, hφ_k1, add_assoc, show (1 : ZMod n) + 1 = 2 by ring]
    have h_step_fwd : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ φ' →
        (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj Φ Φ' := by
      intro hadj u v huv
      have h_consec : ∀ k : ℤ,
          ((reflexiveCycle m x).Adj (k : ZMod m) ((k + 1 : ℤ) : ZMod m) →
            (reflexiveCycle n y).Adj (Φ (k : ZMod m)) (Φ' ((k + 1 : ℤ) : ZMod m))) ∧
          ((reflexiveCycle m x).Adj ((k + 1 : ℤ) : ZMod m) (k : ZMod m) →
            (reflexiveCycle n y).Adj (Φ ((k + 1 : ℤ) : ZMod m)) (Φ' (k : ZMod m))) := by
        intro k
        have hb := pushUpLiftInt_step_bounds hn φ hinc k
        have hb' := pushUpLiftInt_step_bounds hn φ' hinc' k
        have hd0 := hpush_bd k; have hd1 := hpush_bd (k + 1)
        rcases le_or_gt (pushUpLiftInt φ' (k + 1) + s0) (pushUpLiftInt φ k) with h0 | h0
        · have hfeq := hqp_eq (k + 1) k (by omega)
          constructor <;> intro hc
          · rw [hfeq]; exact reflexiveCycle_isReflexive n y _
          · rcases eq_or_lt_of_le (by omega : pushUpLiftInt φ' k + s0 ≤
                pushUpLiftInt φ (k + 1)) with hqk | hqk
            · rw [hqp_eq k (k + 1) hqk]; exact reflexiveCycle_isReflexive n y _
            · have hpk1 : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 := by omega
              obtain ⟨_, hL1⟩ := pushUpLiftInt_eq_of_succ_eq_add_one hn φ hinc k hpk1
              have hφ1 : Φ ((k + 1 : ℤ) : ZMod m) = φ ((k + 1 : ℤ) : ZMod m) := by
                rw [monotonePushUp_apply_int hn φ hinc, ← hL1, ← homLiftInt_cast_zmod hn φ]
              have hφ'0 : Φ' (k : ZMod m) = φ' (k : ZMod m) := by
                have := homLiftInt_of_isUpEdge hn hnc hup k
                rw [hs0_def] at this
                have hle' := le_pushUpLiftInt_of_le φ' hinc' (le_rfl : k ≤ k)
                have hpk' : pushUpLiftInt φ' k = homLiftInt φ' k := by
                  split_ifs at this <;> omega
                rw [monotonePushUp_apply_int hn φ' hinc', hpk', ← homLiftInt_cast_zmod hn φ']
              rw [hφ1, hφ'0]; exact hadj hc
        · rcases eq_or_lt_of_le (by omega : pushUpLiftInt φ' (k + 1) + s0 ≤
              pushUpLiftInt φ k + 2) with h2 | h1
          · obtain ⟨hpk1, hqk, hφ_k1, hφ'_k1⟩ := h_jump2 k h2
            constructor <;> intro hc
            · exfalso
              have hD1 := φ.map_rel hc
              have hD2 := hadj hc
              rw [hφ_k1] at hD1; rw [hφ'_k1] at hD2
              exact strongNC_no_jump2_fwd hn y hnc (φ (k : ZMod m)) hD1 hD2
            · have heq : Φ' (k : ZMod m) = Φ ((k + 1 : ℤ) : ZMod m) :=
                hqp_eq k (k + 1) (by omega)
              rw [heq]; exact reflexiveCycle_isReflexive n y _
          · have h1_eq : pushUpLiftInt φ' (k + 1) + s0 = pushUpLiftInt φ k + 1 := by omega
            constructor <;> intro hc
            · rcases le_or_gt (pushUpLiftInt φ (k + 1)) (pushUpLiftInt φ k) with hle | hlt
              · have hfeq := hp_eq (k + 1) k (le_antisymm hle hb.1)
                rw [← hfeq]; exact (h_move_edge (k + 1) (by omega)).1 hadj
              · have hpk1 : pushUpLiftInt φ (k + 1) = pushUpLiftInt φ k + 1 := by omega
                obtain ⟨hL0, hL1⟩ := pushUpLiftInt_eq_of_succ_eq_add_one hn φ hinc k hpk1
                have hφ0 : Φ (k : ZMod m) = φ (k : ZMod m) := by
                  rw [monotonePushUp_apply_int hn φ hinc, ← hL0, ← homLiftInt_cast_zmod hn φ]
                have hsucc : φ ((k + 1 : ℤ) : ZMod m) = φ (k : ZMod m) + 1 := by
                  have hstep := homLiftInt_succ φ k
                  have hdiff : homLiftInt φ (k + 1) - homLiftInt φ k = 1 := by omega
                  have hcast : ((k : ZMod m) + 1) = ((k + 1 : ℤ) : ZMod m) := by push_cast; ring
                  rw [hdiff] at hstep; rw [← hcast] at hstep ⊢
                  exact succ_of_cycleStepSign_eq_one hn φ (k : ZMod m) hstep.symm
                rw [hqp_succ (k + 1) k h1_eq, hφ0, ← hsucc]; exact φ.map_rel hc
            · rcases eq_or_lt_of_le (hpush_bd k).1 with hqk | hqk
              · have hfeq := hqp_eq k k hqk.symm
                rw [hfeq]; exact Φ.map_rel hc
              · rcases le_or_gt (pushUpLiftInt φ (k + 1)) (pushUpLiftInt φ k) with hle | hlt
                · rw [hp_eq (k + 1) k (le_antisymm hle hb.1)]
                  exact (h_move_edge k (by omega)).1 hadj
                · rw [hqp_eq k (k + 1) (by omega)]
                  exact reflexiveCycle_isReflexive n y _
      simp only [reflexiveCycle_adj] at huv
      rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · have hu := zmod_val_intCast_eq u
        rw [← hu]
        rcases le_or_gt (pushUpLiftInt φ' (u.val : ℤ) + s0) (pushUpLiftInt φ (u.val : ℤ)) with
          hle | hlt
        · rw [hqp_eq (u.val : ℤ) (u.val : ℤ) (le_antisymm hle (hpush_bd _).1)]
          exact reflexiveCycle_isReflexive n y _
        · exact (h_move_edge (u.val : ℤ) (by have := (hpush_bd (u.val : ℤ)).2; omega)).1 hadj
      · have hu : ((u.val : ℤ) : ZMod m) = u := zmod_val_intCast_eq u
        have hu1 : (((u.val : ℤ) + 1 : ℤ) : ZMod m) = u + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := (h_consec (u.val : ℤ)).1 (by rw [hu, hu1]; simp [reflexiveCycle_adj, h1])
        rwa [hu, hu1] at hstep
      · have hv : ((v.val : ℤ) : ZMod m) = v := zmod_val_intCast_eq v
        have hv1 : (((v.val : ℤ) + 1 : ℤ) : ZMod m) = v + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := (h_consec (v.val : ℤ)).2 (by rw [hv, hv1]; simp [reflexiveCycle_adj, h2])
        rwa [hv, hv1] at hstep
    have h_step_bwd : (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj φ' φ →
        (homGraph (reflexiveCycle m x) (reflexiveCycle n y)).Adj Φ' Φ := by
      intro hadj u v huv
      have h_consec : ∀ k : ℤ,
          ((reflexiveCycle m x).Adj (k : ZMod m) ((k + 1 : ℤ) : ZMod m) →
            (reflexiveCycle n y).Adj (Φ' (k : ZMod m)) (Φ ((k + 1 : ℤ) : ZMod m))) ∧
          ((reflexiveCycle m x).Adj ((k + 1 : ℤ) : ZMod m) (k : ZMod m) →
            (reflexiveCycle n y).Adj (Φ' ((k + 1 : ℤ) : ZMod m)) (Φ (k : ZMod m))) := by
        intro k
        have hb := pushUpLiftInt_step_bounds hn φ hinc k
        have hb' := pushUpLiftInt_step_bounds hn φ' hinc' k
        have hd0 := hpush_bd k; have hd1 := hpush_bd (k + 1)
        rcases le_or_gt (pushUpLiftInt φ' k + s0) (pushUpLiftInt φ k) with h0 | h0
        · have hfeq := hqp_eq k k (le_antisymm h0 hd0.1)
          constructor <;> intro hc
          · rw [hfeq]; exact Φ.map_rel hc
          · rcases le_or_gt (pushUpLiftInt φ' (k + 1) + s0) (pushUpLiftInt φ k) with hle1 | hlt1
            · rw [hqp_eq (k + 1) k (by omega)]; exact reflexiveCycle_isReflexive n y _
            · rcases le_or_gt (pushUpLiftInt φ (k + 1)) (pushUpLiftInt φ k) with hle_k | hlt_k
              · rw [← hp_eq (k + 1) k (le_antisymm hle_k hb.1)]
                exact (h_move_edge (k + 1) (by omega)).2 hadj
              · rw [hqp_eq (k + 1) (k + 1) (by omega)]
                exact Φ.map_rel hc
        · have h1 : pushUpLiftInt φ' k + s0 = pushUpLiftInt φ k + 1 := by omega
          rcases eq_or_lt_of_le (by omega : pushUpLiftInt φ' (k + 1) + s0 ≤
              pushUpLiftInt φ k + 2) with hp2 | hp1
          · obtain ⟨hpk1, _, hφ_k1, hφ'_k1⟩ := h_jump2 k hp2
            constructor <;> intro hc
            · rw [hqp_eq k (k + 1) (by omega)]; exact reflexiveCycle_isReflexive n y _
            · exfalso
              have hD1 := φ.map_rel hc
              have hD2 := hadj hc
              rw [hφ_k1] at hD1; rw [hφ'_k1] at hD2
              exact strongNC_no_jump2_bwd hn y hnc (φ (k : ZMod m)) hD1 hD2
          · have hq1 : pushUpLiftInt φ' (k + 1) + s0 = pushUpLiftInt φ' k + s0 := by omega
            constructor <;> intro hc
            · rcases le_or_gt (pushUpLiftInt φ (k + 1)) (pushUpLiftInt φ k) with hle | hlt
              · rw [hp_eq (k + 1) k (le_antisymm hle hb.1)]
                exact (h_move_edge k h1).2 hadj
              · rw [hqp_eq k (k + 1) (by omega)]; exact reflexiveCycle_isReflexive n y _
            · rw [hq_eq (k + 1) k hq1]
              exact (h_move_edge k h1).2 hadj
      simp only [reflexiveCycle_adj] at huv
      rcases huv with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · have hu := zmod_val_intCast_eq u
        rw [← hu]
        rcases le_or_gt (pushUpLiftInt φ' (u.val : ℤ) + s0) (pushUpLiftInt φ (u.val : ℤ)) with
          hle | hlt
        · rw [hqp_eq (u.val : ℤ) (u.val : ℤ) (le_antisymm hle (hpush_bd _).1)]
          exact reflexiveCycle_isReflexive n y _
        · exact (h_move_edge (u.val : ℤ) (by have := (hpush_bd (u.val : ℤ)).2; omega)).2 hadj
      · have hu : ((u.val : ℤ) : ZMod m) = u := zmod_val_intCast_eq u
        have hu1 : (((u.val : ℤ) + 1 : ℤ) : ZMod m) = u + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := (h_consec (u.val : ℤ)).1 (by rw [hu, hu1]; simp [reflexiveCycle_adj, h1])
        rwa [hu, hu1] at hstep
      · have hv : ((v.val : ℤ) : ZMod m) = v := zmod_val_intCast_eq v
        have hv1 : (((v.val : ℤ) + 1 : ℤ) : ZMod m) = v + 1 := by
          push_cast; rw [ZMod.natCast_zmod_val]
        have hstep := (h_consec (v.val : ℤ)).2 (by rw [hv, hv1]; simp [reflexiveCycle_adj, h2])
        rwa [hv, hv1] at hstep
    rcases hup.1.2 with hadj | hadj
    · exact .inl (h_step_fwd hadj)
    · exact .inr (h_step_bwd hadj)

end Papers.arxiv_2501_01599
