module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03464.Defs
public import PaperLib.Combinatorics.SpectralGraph.BoxProduct

import Mathlib.Tactic.FinCases

/-!
# Elementary Finite, Infinite, and Grid Cop Numbers

This module formalizes the introductory finite, infinite, and grid cop-number results from
Section 1 of Fontenot, Nguyen, and Olsen (`arXiv:2509.03464v1`, lines 108, 205, and 209):
- `finite_copNumber_le_card`: every finite simple graph `G` has `G.copNumber ≤ Fintype.card V`.
- `copNumber_eq_one_of_universal` and `copNumber_natStarGraph`: every simple graph with a
  universal vertex, including the countably infinite star `natStarGraph`, has cop number `1`.
- `copNumber_cycleGraph_three`, `copNumber_cycleGraph_four`,
  `copNumber_boxPower_two_pathGraph`, and `copNumber_boxPower_two_pathGraph_five`:
  `C(C_3) = 1`, `C(C_4) = 2`, `C(P_m \Box P_m) = 2` for `2 ≤ m`, and `C(P_5 \Box P_5) = 2`.
- `copNumber_intLatticeGraph` and `copNumber_intLatticeGraph_zero`:
  `C(\mathbb{Z}^n) = \top` for `1 ≤ n`, and `C(\mathbb{Z}^0) = 1`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid

/-- Every finite simple graph `G` has cop number at most the number of vertices `Fintype.card V`. -/
theorem finite_copNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.copNumber ≤ Fintype.card V := by
  simpa only [Nat.card_eq_fintype_card] using G.copNumber_le_natCard

/-- Any simple graph `G` possessing a universal vertex `u` adjacent to every other vertex has
cop number `1`. -/
theorem copNumber_eq_one_of_universal {V : Type*} (G : SimpleGraph V) {u : V}
    (hu : ∀ v : V, v ≠ u → G.Adj u v) : G.copNumber = 1 :=
  SimpleGraph.copNumber_eq_one_of_universal hu

/-- The countably infinite star graph `natStarGraph` on `ℕ` has cop number `1`. -/
theorem copNumber_natStarGraph : natStarGraph.copNumber = 1 :=
  SimpleGraph.copNumber_eq_one_of_universal (u := 0) fun _ hv ↦
    natStarGraph_adj.mpr (.inl ⟨rfl, hv⟩)

/-- The `3`-cycle `SimpleGraph.cycleGraph 3` has cop number `1`. -/
theorem copNumber_cycleGraph_three : (SimpleGraph.cycleGraph 3).copNumber = 1 := by
  refine SimpleGraph.copNumber_eq_one_of_universal (u := 0) fun v hv ↦ ?_
  fin_cases v
  · exact absurd rfl hv
  · decide
  · decide

/-- The `4`-cycle `SimpleGraph.cycleGraph 4` has cop number `2`. -/
theorem copNumber_cycleGraph_four : (SimpleGraph.cycleGraph 4).copNumber = 2 :=
  SimpleGraph.copNumber_cycleGraph_four

private def axisStep (m : ℕ) (a b : Fin m) : Fin m :=
  if h1 : a.val < b.val then ⟨a.val + 1, by have := b.isLt; omega⟩
  else if h2 : b.val < a.val then ⟨a.val - 1, by have := a.isLt; omega⟩
  else a

private lemma axisStep_isStepOrStay (m : ℕ) (a b : Fin m) :
    (SimpleGraph.pathGraph m).IsStepOrStay a (axisStep m a b) := by
  rw [SimpleGraph.isStepOrStay_iff, SimpleGraph.pathGraph_adj]
  dsimp [axisStep]
  split_ifs with h1 h2
  · exact .inr (.inl rfl)
  · right; right; simp; omega
  · exact .inl rfl

private lemma axisStep_eq_self {m : ℕ} (a : Fin m) : axisStep m a a = a := by
  dsimp [axisStep]
  split_ifs <;> omega

private lemma axisStep_of_lt {m : ℕ} {a b : Fin m} (h : a.val < b.val) :
    (axisStep m a b).val = a.val + 1 := by
  dsimp [axisStep]
  split_ifs; simp

private lemma axisStep_of_gt {m : ℕ} {a b : Fin m} (h : b.val < a.val) :
    (axisStep m a b).val = a.val - 1 := by
  dsimp [axisStep]
  split_ifs <;> [omega; simp]

private lemma natAbs_axisStep_sub_eq_pred {m : ℕ} {a b : Fin m} (hne : a ≠ b) :
    ((axisStep m a b : ℤ) - b).natAbs + 1 = ((a : ℤ) - b).natAbs := by
  have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  rcases Nat.lt_trichotomy a.val b.val with h1 | h1 | h1
  · rw [axisStep_of_lt h1]; omega
  · exact absurd h1 hval
  · rw [axisStep_of_gt h1]; omega

private lemma natAbs_axisStep_sub_le {m : ℕ} (a b b' : Fin m)
    (hstep : (SimpleGraph.pathGraph m).IsStepOrStay b b') :
    ((axisStep m a b' : ℤ) - b').natAbs ≤ ((a : ℤ) - b).natAbs := by
  rw [SimpleGraph.isStepOrStay_iff, SimpleGraph.pathGraph_adj] at hstep
  rcases Nat.lt_trichotomy a.val b'.val with h1 | h1 | h1
  · rw [axisStep_of_lt h1]; rcases hstep with rfl | h | h <;> omega
  · have ha : a = b' := Fin.ext h1
    rw [ha, axisStep_eq_self]
    omega
  · rw [axisStep_of_gt h1]; rcases hstep with rfl | h | h <;> omega

private def axisPot (m : ℕ) (a b : Fin m) : ℕ :=
  2 * ((a : ℤ) - b).natAbs + if a < b then m - 1 - a.val else if b < a then a.val else 0

private lemma axisPot_eq_val (m : ℕ) (a b : Fin m) :
    axisPot m a b =
      2 * ((a : ℤ) - b).natAbs +
        if a.val < b.val then m - 1 - a.val else if b.val < a.val then a.val else 0 := rfl

private lemma axisPot_step_le (m : ℕ) (a b : Fin m) :
    axisPot m (axisStep m a b) b ≤ axisPot m a b := by
  rw [axisPot_eq_val, axisPot_eq_val]
  rcases Nat.lt_trichotomy a.val b.val with h1 | h1 | h1
  · have hs := axisStep_of_lt h1
    split_ifs <;> omega
  · have ha : a = b := Fin.ext h1
    rw [ha, axisStep_eq_self]
  · have hs := axisStep_of_gt h1
    split_ifs <;> omega

private lemma axisPot_step_lt_of_ne {m : ℕ} {a b b' : Fin m} (hne : a ≠ b)
    (hstep : (SimpleGraph.pathGraph m).IsStepOrStay b b') :
    axisPot m (axisStep m a b') b' < axisPot m a b := by
  have hval : a.val ≠ b.val := fun h ↦ hne (Fin.ext h)
  rw [SimpleGraph.isStepOrStay_iff, SimpleGraph.pathGraph_adj] at hstep
  rw [axisPot_eq_val, axisPot_eq_val]
  rcases Nat.lt_trichotomy a.val b'.val with h1 | h1 | h1
  · have hs := axisStep_of_lt h1
    have hlt := b'.isLt
    split_ifs <;> rcases hstep with rfl | h | h <;> omega
  · have ha : a = b' := Fin.ext h1
    rw [ha, axisStep_eq_self]
    rcases hstep with rfl | h | h
    · exact absurd h1 hval
    · have hlt := b'.isLt
      split_ifs <;> omega
    · have hlt := b.isLt
      split_ifs <;> omega
  · have hs := axisStep_of_gt h1
    have hlt := a.isLt
    split_ifs <;> rcases hstep with rfl | h | h <;> omega

private lemma axisPot_adj_le {m : ℕ} (a b b' : Fin m)
    (hadj : (SimpleGraph.pathGraph m).Adj b b') :
    axisPot m a b' ≤ axisPot m a b + m + 1 := by
  rw [SimpleGraph.pathGraph_adj] at hadj
  rw [axisPot_eq_val, axisPot_eq_val]
  have ha := a.isLt
  split_ifs <;> rcases hadj with h | h <;> omega

private def gridPot (m : ℕ) (c : Fin 2 → Fin 2 → Fin m) (r : Fin 2 → Fin m) : ℕ :=
  (3 * m + 4) * (((c 0 0 : ℤ) - r 0).natAbs + ((c 1 1 : ℤ) - r 1).natAbs) +
    axisPot m (c 0 1) (r 1) + axisPot m (c 1 0) (r 0)

private def gridResp (m : ℕ) (c : Fin 2 → Fin 2 → Fin m) (r' : Fin 2 → Fin m) :
    Fin 2 → Fin 2 → Fin m :=
  fun k ↦
    if k = 0 then
      if c 0 0 ≠ r' 0 then fun j ↦ if j = 0 then axisStep m (c 0 0) (r' 0) else c 0 1
      else fun j ↦ if j = 0 then c 0 0 else axisStep m (c 0 1) (r' 1)
    else
      if c 1 1 ≠ r' 1 then fun j ↦ if j = 1 then axisStep m (c 1 1) (r' 1) else c 1 0
      else fun j ↦ if j = 1 then c 1 1 else axisStep m (c 1 0) (r' 0)

private lemma fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> decide

private lemma gridResp_legal (m : ℕ) (c : Fin 2 → Fin 2 → Fin m) (r' : Fin 2 → Fin m) :
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).IsLegalCopStep c (gridResp m c r') := by
  rw [SimpleGraph.isLegalCopStep_iff]
  intro k
  rw [SimpleGraph.isStepOrStay_iff, SimpleGraph.boxPower_adj]
  rcases fin_two_cases k with rfl | rfl
  · simp only [gridResp, ↓reduceIte]
    split_ifs with hne
    · rcases axisStep_isStepOrStay m (c 0 0) (r' 0) with heq | hadj
      · left; funext j; rcases fin_two_cases j with rfl | rfl <;> simp [← heq]
      · right; refine ⟨0, by simpa using hadj, fun j hj ↦ ?_⟩
        rcases fin_two_cases j with rfl | rfl
        · exact absurd rfl hj
        · rfl
    · rcases axisStep_isStepOrStay m (c 0 1) (r' 1) with heq | hadj
      · left; funext j; rcases fin_two_cases j with rfl | rfl <;> simp [← heq]
      · right; refine ⟨1, by simpa using hadj, fun j hj ↦ ?_⟩
        rcases fin_two_cases j with rfl | rfl
        · rfl
        · exact absurd rfl hj
  · simp only [gridResp, Fin.reduceEq, ↓reduceIte]
    split_ifs with hne
    · rcases axisStep_isStepOrStay m (c 1 1) (r' 1) with heq | hadj
      · left; funext j; rcases fin_two_cases j with rfl | rfl <;> simp [← heq]
      · right; refine ⟨1, by simpa using hadj, fun j hj ↦ ?_⟩
        rcases fin_two_cases j with rfl | rfl
        · rfl
        · exact absurd rfl hj
    · rcases axisStep_isStepOrStay m (c 1 0) (r' 0) with heq | hadj
      · left; funext j; rcases fin_two_cases j with rfl | rfl <;> simp [← heq]
      · right; refine ⟨0, by simpa using hadj, fun j hj ↦ ?_⟩
        rcases fin_two_cases j with rfl | rfl
        · exact absurd rfl hj
        · rfl

private lemma gridResp_eval_zero {m : ℕ} (c : Fin 2 → Fin 2 → Fin m) (r' : Fin 2 → Fin m) :
    (gridResp m c r' 0 0 =
        if c 0 0 ≠ r' 0 then axisStep m (c 0 0) (r' 0) else c 0 0) ∧
      (gridResp m c r' 0 1 =
        if c 0 0 ≠ r' 0 then c 0 1 else axisStep m (c 0 1) (r' 1)) := by
  simp only [gridResp, ↓reduceIte]
  split_ifs <;> simp

private lemma gridResp_eval_one {m : ℕ} (c : Fin 2 → Fin 2 → Fin m) (r' : Fin 2 → Fin m) :
    (gridResp m c r' 1 1 =
        if c 1 1 ≠ r' 1 then axisStep m (c 1 1) (r' 1) else c 1 1) ∧
      (gridResp m c r' 1 0 =
        if c 1 1 ≠ r' 1 then c 1 0 else axisStep m (c 1 0) (r' 0)) := by
  simp only [gridResp, Fin.reduceEq, ↓reduceIte]
  split_ifs <;> simp

private lemma gridResp_pot_lt {m : ℕ} {c : Fin 2 → Fin 2 → Fin m} {r r' : Fin 2 → Fin m}
    (hnot : r ∉ Set.range c)
    (hstep : (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).IsStepOrStay r r') :
    gridPot m (gridResp m c r') r' < gridPot m c r := by
  have hc0 : c 0 ≠ r := fun h ↦ hnot ⟨0, h⟩
  have hc1 : c 1 ≠ r := fun h ↦ hnot ⟨1, h⟩
  obtain ⟨h00, h01⟩ := gridResp_eval_zero c r'
  obtain ⟨h11, h10⟩ := gridResp_eval_one c r'
  rw [SimpleGraph.isStepOrStay_iff, SimpleGraph.boxPower_adj] at hstep
  rcases hstep with rfl | ⟨i, hadj, heq⟩
  · have hc0_le :
        (3 * m + 4) * ((gridResp m c r 0 0 : ℤ) - r 0).natAbs +
          axisPot m (gridResp m c r 0 1) (r 1) <
        (3 * m + 4) * ((c 0 0 : ℤ) - r 0).natAbs + axisPot m (c 0 1) (r 1) := by
      rw [h00, h01]
      by_cases hne0 : c 0 0 = r 0
      · have hne1 : c 0 1 ≠ r 1 := by
          intro h1; apply hc0; funext j
          rcases fin_two_cases j with rfl | rfl <;> assumption
        have hlt := axisPot_step_lt_of_ne hne1 ((SimpleGraph.pathGraph m).isStepOrStay_refl _)
        simp only [hne0, ne_eq, not_true_eq_false, ↓reduceIte]
        omega
      · have hpred := natAbs_axisStep_sub_eq_pred hne0
        simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [← hpred, Nat.mul_add, Nat.mul_one]
        omega
    have hc1_le :
        (3 * m + 4) * ((gridResp m c r 1 1 : ℤ) - r 1).natAbs +
          axisPot m (gridResp m c r 1 0) (r 0) ≤
        (3 * m + 4) * ((c 1 1 : ℤ) - r 1).natAbs + axisPot m (c 1 0) (r 0) := by
      rw [h11, h10]
      by_cases hne1 : c 1 1 = r 1
      · simp only [hne1, ne_eq, not_true_eq_false, ↓reduceIte]
        have ha := axisPot_step_le m (c 1 0) (r 0)
        omega
      · simp only [hne1, ne_eq, not_false_eq_true, ↓reduceIte]
        have hpred := natAbs_axisStep_sub_eq_pred hne1
        rw [← hpred, Nat.mul_add, Nat.mul_one]
        omega
    unfold gridPot
    rw [Nat.mul_add, Nat.mul_add]
    omega
  · rcases fin_two_cases i with rfl | rfl
    · have hr1 : r' 1 = r 1 := (heq 1 (by decide)).symm
      have hc0_le :
          (3 * m + 4) * ((gridResp m c r' 0 0 : ℤ) - r' 0).natAbs +
            axisPot m (gridResp m c r' 0 1) (r' 1) ≤
          (3 * m + 4) * ((c 0 0 : ℤ) - r 0).natAbs + axisPot m (c 0 1) (r 1) := by
        rw [h00, h01, hr1]
        by_cases hne0 : c 0 0 = r' 0
        · simp only [hne0, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, Int.natAbs_zero,
            mul_zero, zero_add]
          have ha := axisPot_step_le m (c 0 1) (r 1)
          exact ha.trans (Nat.le_add_left _ _)
        · simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte]
          have hd := natAbs_axisStep_sub_le (c 0 0) (r 0) (r' 0) (.inr hadj)
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
      have hc1_lt :
          (3 * m + 4) * ((gridResp m c r' 1 1 : ℤ) - r' 1).natAbs +
            axisPot m (gridResp m c r' 1 0) (r' 0) <
          (3 * m + 4) * ((c 1 1 : ℤ) - r 1).natAbs + axisPot m (c 1 0) (r 0) := by
        rw [h11, h10, hr1]
        by_cases hne1 : c 1 1 = r 1
        · have hne0 : c 1 0 ≠ r 0 := by
            intro h0; apply hc1; funext j
            rcases fin_two_cases j with rfl | rfl <;> assumption
          have hlt := axisPot_step_lt_of_ne hne0 (.inr hadj)
          simp only [hne1, ne_eq, not_true_eq_false, ↓reduceIte]
          omega
        · simp only [hne1, ne_eq, not_false_eq_true, ↓reduceIte]
          have hpred := natAbs_axisStep_sub_eq_pred hne1
          have hadj_le := axisPot_adj_le (c 1 0) (r 0) (r' 0) hadj
          rw [← hpred, Nat.mul_add, Nat.mul_one]
          omega
      unfold gridPot
      rw [Nat.mul_add, Nat.mul_add]
      omega
    · have hr0 : r' 0 = r 0 := (heq 0 (by decide)).symm
      have hc1_le :
          (3 * m + 4) * ((gridResp m c r' 1 1 : ℤ) - r' 1).natAbs +
            axisPot m (gridResp m c r' 1 0) (r' 0) ≤
          (3 * m + 4) * ((c 1 1 : ℤ) - r 1).natAbs + axisPot m (c 1 0) (r 0) := by
        rw [h11, h10, hr0]
        by_cases hne1 : c 1 1 = r' 1
        · simp only [hne1, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, Int.natAbs_zero,
            mul_zero, zero_add]
          have ha := axisPot_step_le m (c 1 0) (r 0)
          exact ha.trans (Nat.le_add_left _ _)
        · simp only [hne1, ne_eq, not_false_eq_true, ↓reduceIte]
          have hd := natAbs_axisStep_sub_le (c 1 1) (r 1) (r' 1) (.inr hadj)
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _
      have hc0_lt :
          (3 * m + 4) * ((gridResp m c r' 0 0 : ℤ) - r' 0).natAbs +
            axisPot m (gridResp m c r' 0 1) (r' 1) <
          (3 * m + 4) * ((c 0 0 : ℤ) - r 0).natAbs + axisPot m (c 0 1) (r 1) := by
        rw [h00, h01, hr0]
        by_cases hne0 : c 0 0 = r 0
        · have hne1 : c 0 1 ≠ r 1 := by
            intro h1; apply hc0; funext j
            rcases fin_two_cases j with rfl | rfl <;> assumption
          have hlt := axisPot_step_lt_of_ne hne1 (.inr hadj)
          simp only [hne0, ne_eq, not_true_eq_false, ↓reduceIte]
          omega
        · simp only [hne0, ne_eq, not_false_eq_true, ↓reduceIte]
          have hpred := natAbs_axisStep_sub_eq_pred hne0
          have hadj_le := axisPot_adj_le (c 0 1) (r 1) (r' 1) hadj
          rw [← hpred, Nat.mul_add, Nat.mul_one]
          omega
      unfold gridPot
      rw [Nat.mul_add, Nat.mul_add]
      omega

private lemma robberFirstCapturesIn_gridPot (m : ℕ) (k : ℕ) (c : Fin 2 → Fin 2 → Fin m)
    (r : Fin 2 → Fin m) (hk : gridPot m c r ≤ k) :
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).RobberFirstCapturesIn k c r := by
  induction k generalizing c r with
  | zero =>
    rw [SimpleGraph.robberFirstCapturesIn_zero_iff]
    have hpot0 : gridPot m c r = 0 := Nat.eq_zero_of_le_zero hk
    have hmul0 :
        (3 * m + 4) * (((c 0 0 : ℤ) - r 0).natAbs + ((c 1 1 : ℤ) - r 1).natAbs) = 0 := by
      unfold gridPot at hpot0; omega
    have hsum0 : ((c 0 0 : ℤ) - r 0).natAbs + ((c 1 1 : ℤ) - r 1).natAbs = 0 :=
      (Nat.mul_eq_zero.mp hmul0).resolve_left (by omega)
    have hax0 : axisPot m (c 0 1) (r 1) = 0 := by
      unfold gridPot at hpot0; omega
    have hd01 : ((c 0 1 : ℤ) - r 1).natAbs = 0 := by
      unfold axisPot at hax0; omega
    have h00 : c 0 0 = r 0 := Fin.ext (by omega)
    have h01 : c 0 1 = r 1 := Fin.ext (by omega)
    refine ⟨0, funext fun j ↦ ?_⟩
    rcases fin_two_cases j with rfl | rfl <;> assumption
  | succ k ih =>
    rw [SimpleGraph.robberFirstCapturesIn_succ_iff]
    by_cases hmem : r ∈ Set.range c
    · exact .inl hmem
    · refine .inr fun r' hr' ↦ ⟨gridResp m c r', gridResp_legal m c r', ih _ _ ?_⟩
      have hlt := gridResp_pot_lt hmem hr'
      omega

private lemma triangleFree_boxPower_two_pathGraph (m : ℕ) :
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have parity_flip : ∀ {x y : Fin 2 → Fin m},
      (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).Adj x y →
      ((x 0).val + (x 1).val) % 2 ≠ ((y 0).val + (y 1).val) % 2 := by
    intro x y hxy
    rw [SimpleGraph.boxPower_adj] at hxy
    obtain ⟨i, hadj, heq⟩ := hxy
    rw [SimpleGraph.pathGraph_adj] at hadj
    rcases fin_two_cases i with rfl | rfl
    · have h1 : x 1 = y 1 := heq 1 (by decide)
      rw [h1]; rcases hadj with h | h <;> omega
    · have h0 : x 0 = y 0 := heq 0 (by decide)
      rw [h0]; rcases hadj with h | h <;> omega
  have hp1 := parity_flip hab
  have hp2 := parity_flip hac
  have hp3 := parity_flip hbc
  omega

/-- For every `m ≥ 2`, the `m × m` grid graph `P_m \Box P_m` has cop number `2`. -/
theorem copNumber_boxPower_two_pathGraph {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).copNumber = 2 := by
  have hm0 : 0 < m := by omega
  let z : Fin 2 → Fin m := fun _ ↦ ⟨0, hm0⟩
  let o : Fin 2 → Fin m := fun _ ↦ ⟨1, hm⟩
  have hnt : Nontrivial (Fin 2 → Fin m) :=
    ⟨⟨z, o, fun h ↦ by have := congr_fun h 0; simp [z, o] at this⟩⟩
  have hdeg : ∀ v : Fin 2 → Fin m, ∃ w₁ w₂ : Fin 2 → Fin m,
      w₁ ≠ w₂ ∧ (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).Adj v w₁ ∧
        (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).Adj v w₂ := by
    intro v
    let stepCoord : Fin 2 → Fin m := fun i ↦
      if (v i).val = 0 then ⟨1, hm⟩ else ⟨(v i).val - 1, by omega⟩
    have hadj_coord : ∀ i : Fin 2, (SimpleGraph.pathGraph m).Adj (v i) (stepCoord i) := by
      intro i
      rw [SimpleGraph.pathGraph_adj]
      dsimp [stepCoord]
      split_ifs with h0
      · left; simp [h0]
      · right; simp; omega
    have hne_coord : ∀ i : Fin 2, stepCoord i ≠ v i := by
      intro i h
      have hv := congr_arg Fin.val h
      dsimp [stepCoord] at hv
      split_ifs at hv with h0 <;> simp at hv <;> omega
    let w₁ := Function.update v 0 (stepCoord 0)
    let w₂ := Function.update v 1 (stepCoord 1)
    refine ⟨w₁, w₂, ?_, ?_, ?_⟩
    · intro h
      have h0 := congr_fun h 0
      exact hne_coord 0 (by simpa [w₁, w₂] using h0)
    · rw [SimpleGraph.boxPower_adj]
      exact ⟨0, by simpa [w₁] using hadj_coord 0, fun j hj ↦ by simp [w₁, hj]⟩
    · rw [SimpleGraph.boxPower_adj]
      exact ⟨1, by simpa [w₂] using hadj_coord 1, fun j hj ↦ by simp [w₂, hj]⟩
  have hge : (2 : ℕ∞) ≤ (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).copNumber :=
    SimpleGraph.two_le_copNumber_of_triangleFree (triangleFree_boxPower_two_pathGraph m) hdeg
  have hwin : (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).IsCopWin 2 :=
    ⟨fun _ ↦ z, fun r₀ ↦
      (robberFirstCapturesIn_gridPot m (gridPot m (fun _ ↦ z) r₀) (fun _ ↦ z) r₀
        le_rfl).to_robberFirstCaptures⟩
  have hle : (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).copNumber ≤ 2 :=
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph m)).copNumber_le_of_isCopWin hwin
  exact le_antisymm hle hge

/-- The `5 × 5` grid graph `P_5 \Box P_5` has cop number `2`. -/
theorem copNumber_boxPower_two_pathGraph_five :
    (SimpleGraph.boxPower 2 (SimpleGraph.pathGraph 5)).copNumber = 2 :=
  copNumber_boxPower_two_pathGraph (by omega)

/-- For every dimension `n ≥ 1`, the integer lattice graph `SimpleGraph.intLatticeGraph n` has
infinite cop number (`⊤`). -/
theorem copNumber_intLatticeGraph {n : ℕ} (hn : 1 ≤ n) :
    (SimpleGraph.intLatticeGraph n).copNumber = ⊤ := by
  rw [SimpleGraph.copNumber_eq_top_iff]
  rintro k ⟨c₀, hc₀⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let M : ℕ := Finset.univ.sup fun i : Fin k ↦ (c₀ i i₀).natAbs
  let r₀ : Fin n → ℤ := intAxisPoint n i₀ ((M : ℤ) + 2)
  refine SimpleGraph.not_isWinningCopConfig_of_invariant
      (fun _ (c : Fin k → Fin n → ℤ) (r : Fin n → ℤ) ↦ ∀ i : Fin k, c i i₀ + 2 ≤ r i₀)
      (c₀ := c₀) (r₀ := r₀)
      (fun i ↦ ?_)
      (fun _ c r hI ⟨i, hi⟩ ↦ ?_)
      (fun _ c r hI ↦ ?_)
      hc₀
  · have hle : (c₀ i i₀).natAbs ≤ M :=
      Finset.le_sup (f := fun j : Fin k ↦ (c₀ j i₀).natAbs) (Finset.mem_univ i)
    simp only [r₀, intAxisPoint_apply_self]
    omega
  · have h := hI i
    rw [hi] at h
    omega
  · refine ⟨r + intAxisPoint n i₀ 1, .inr ?_, fun c' hc' i ↦ ?_⟩
    · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_def,
        sub_add_cancel_left, intL1Norm_neg, intL1Norm_intAxisPoint]
      rfl
    · rw [SimpleGraph.isLegalCopStep_iff] at hc'
      have hstep := hc' i
      rw [SimpleGraph.isStepOrStay_iff] at hstep
      have hdiff : c' i i₀ ≤ c i i₀ + 1 := by
        rcases hstep with heq | hadj
        · rw [heq]; omega
        · rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one] at hadj
          have hcast := natCast_intL1Dist (c i) (c' i)
          rw [hadj, Nat.cast_one] at hcast
          have hle_sum : |c i i₀ - c' i i₀| ≤ ∑ j : Fin n, |c i j - c' i j| :=
            Finset.single_le_sum (f := fun j : Fin n ↦ |c i j - c' i j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
          have habs_le1 : |c i i₀ - c' i i₀| ≤ 1 := by omega
          have hsub_le1 : c' i i₀ - c i i₀ ≤ |c i i₀ - c' i i₀| := by
            rw [abs_sub_comm]; exact le_abs_self _
          omega
      have hI_i := hI i
      simp only [Pi.add_apply, intAxisPoint_apply_self]
      omega

/-- For dimension `0`, the one-vertex integer lattice graph `SimpleGraph.intLatticeGraph 0` has
cop number `1`. -/
theorem copNumber_intLatticeGraph_zero : (SimpleGraph.intLatticeGraph 0).copNumber = 1 :=
  SimpleGraph.copNumber_eq_one_of_universal (u := (0 : Fin 0 → ℤ)) fun v hv ↦
    absurd (Subsingleton.elim v 0) hv

end Papers.arxiv_2509_03464
