module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, "ETH-Tight FPT Algorithm
   for Makespan Minimization on Uniform Machines", arXiv:2501.04859,
   https://arxiv.org/abs/2501.04859. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2501_04859/README.md.
-/

public import Papers.arxiv_2501_04859.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inequality-to-Equality Slack Reduction for Multi-Choice Integer Programming

This module formalizes the slack-variable reduction for Corollary `cor:ilp2` (`main.tex:484-512`)
of `arXiv:2501.04859`, reducing Multi-Choice Integer Programming with inequality constraints
`Ax ≤ b` to the equality form `A' y = b'`.

## Main definitions

* `Papers.arxiv_2501_04859.MultiChoiceILP.keptRows`: non-trivial inequality rows
  `b_r < Δ * t`.
* `Papers.arxiv_2501_04859.MultiChoiceILP.reduceLeToEq`: slack-augmented equality ILP
  instance (`main.tex:499-512`).
* `Papers.arxiv_2501_04859.MultiChoiceILP.restrictFromReduceLe`: restriction of a solution
  of `I.reduceLeToEq` back to `Fin I.n → ℕ`.

## Main results

* `Papers.arxiv_2501_04859.MultiChoiceILP.reduceLeToEq_params`: parameter bounds on the
  reduced equality instance (`d' ≤ d`, `Δ' = max Δ 1`, `|P'| ≤ |P| + d`, `n' ≤ n + 2 d`,
  `t' ≤ t + 2 d t max Δ 1`).
* `Papers.arxiv_2501_04859.MultiChoiceILP.reduceLeToEq_equiv`: exact feasibility and objective
  equivalence between `I` (inequalities) and `I.reduceLeToEq` (equalities).
* `Papers.arxiv_2501_04859.MultiChoiceILP.isOptimalLe_of_isOptimalEq_reduceLeToEq`: optimality
  transfer for Corollary `cor:ilp2`.
-/

public section

namespace Papers.arxiv_2501_04859

namespace MultiChoiceILP

/-- List of non-trivial constraint row indices `r` with `I.b r < I.Δ * I.totalTarget`. -/
def keptRows (I : MultiChoiceILP) : List (Fin I.d) :=
  (List.finRange I.d).filter fun r => decide (I.b r < (I.Δ * I.totalTarget : ℤ))

/-- **Inequality-to-equality slack reduction (`main.tex:499-512`)**:
1. Drop every trivial constraint `r` with `(I.Δ * I.totalTarget : ℤ) ≤ I.b r`.
2. For each kept constraint `r'`, append two slack variables `(s_{r'}, s̄_{r'})` in a new block
   with cardinality target `2 * I.totalTarget * max I.Δ 1`, column `e_{r'}` for `s_{r'}`,
   column `0` for `s̄_{r'}`, and objective weight `0`. -/
@[expose]
def reduceLeToEq (I : MultiChoiceILP) : MultiChoiceILP :=
  let Δ' := max I.Δ 1
  let slackCap := 2 * I.totalTarget * Δ'
  let d' := I.keptRows.length
  let kept : Fin d' → Fin I.d := fun r' => I.keptRows[r'.val]
  { d := d'
    n := I.n + 2 * d'
    Δ := Δ'
    numParts := I.numParts + d'
    A := Matrix.of fun r' j' =>
      if hj : j'.val < I.n then
        I.A (kept r') ⟨j'.val, hj⟩
      else
        let off := j'.val - I.n
        if off % 2 = 0 ∧ off / 2 = r'.val then 1 else 0
    b := fun r' => I.b (kept r')
    c := fun j' => if hj : j'.val < I.n then I.c ⟨j'.val, hj⟩ else 0
    part := fun j' =>
      if hj : j'.val < I.n then
        ⟨(I.part ⟨j'.val, hj⟩).val,
          Nat.lt_of_lt_of_le (I.part ⟨j'.val, hj⟩).isLt (Nat.le_add_right _ _)⟩
      else
        ⟨I.numParts + (j'.val - I.n) / 2, by omega⟩
    target := fun q' =>
      if hq : q'.val < I.numParts then I.target ⟨q'.val, hq⟩ else slackCap
    hA := fun r' j' => by
      dsimp only [Matrix.of_apply]
      split_ifs with hj hs
      · exact (I.hA (kept r') ⟨j'.val, hj⟩).trans (Nat.le_max_left _ _)
      · simp [Δ']
      · simp }

/-- Extract the original `n` variables from a solution to `I.reduceLeToEq`. -/
def restrictFromReduceLe (I : MultiChoiceILP) (y : Fin I.reduceLeToEq.n → ℕ) : Fin I.n → ℕ :=
  fun j => y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

theorem keptRows_eq (I : MultiChoiceILP) :
    I.keptRows =
      (List.finRange I.d).filter fun r => decide (I.b r < (I.Δ * I.totalTarget : ℤ)) := by
  rfl

theorem restrictFromReduceLe_apply (I : MultiChoiceILP) (y : Fin I.reduceLeToEq.n → ℕ)
    (j : Fin I.n) :
    I.restrictFromReduceLe y j =
      y ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ := by
  rfl

theorem reduceLeToEq_d (I : MultiChoiceILP) : I.reduceLeToEq.d = I.keptRows.length := by rfl

theorem reduceLeToEq_n (I : MultiChoiceILP) :
    I.reduceLeToEq.n = I.n + 2 * I.keptRows.length := by rfl

theorem reduceLeToEq_Δ (I : MultiChoiceILP) : I.reduceLeToEq.Δ = max I.Δ 1 := by rfl

theorem reduceLeToEq_numParts (I : MultiChoiceILP) :
    I.reduceLeToEq.numParts = I.numParts + I.keptRows.length := by rfl

theorem reduceLeToEq_b (I : MultiChoiceILP) (r' : Fin I.reduceLeToEq.d) :
    I.reduceLeToEq.b r' = I.b (I.keptRows[r'.val]) := by rfl

theorem reduceLeToEq_A (I : MultiChoiceILP) (r' : Fin I.reduceLeToEq.d)
    (j' : Fin I.reduceLeToEq.n) :
    I.reduceLeToEq.A r' j' =
      if hj : j'.val < I.n then
        I.A (I.keptRows[r'.val]) ⟨j'.val, hj⟩
      else
        if (j'.val - I.n) % 2 = 0 ∧ (j'.val - I.n) / 2 = r'.val then 1 else 0 := by rfl

theorem reduceLeToEq_c (I : MultiChoiceILP) (j' : Fin I.reduceLeToEq.n) :
    I.reduceLeToEq.c j' = if hj : j'.val < I.n then I.c ⟨j'.val, hj⟩ else 0 := by rfl

theorem reduceLeToEq_part_val (I : MultiChoiceILP) (j' : Fin I.reduceLeToEq.n) :
    (I.reduceLeToEq.part j').val =
      if hj : j'.val < I.n then (I.part ⟨j'.val, hj⟩).val
      else I.numParts + (j'.val - I.n) / 2 := by
  dsimp only [reduceLeToEq]
  split_ifs <;> rfl

theorem reduceLeToEq_target (I : MultiChoiceILP) (q' : Fin I.reduceLeToEq.numParts) :
    I.reduceLeToEq.target q' =
      if hq : q'.val < I.numParts then I.target ⟨q'.val, hq⟩
      else 2 * I.totalTarget * max I.Δ 1 := by rfl

/-- **Parameter bounds for `reduceLeToEq` (`main.tex:510`)**. -/
theorem reduceLeToEq_params (I : MultiChoiceILP) :
    I.reduceLeToEq.d ≤ I.d ∧
    I.reduceLeToEq.Δ = max I.Δ 1 ∧
    I.reduceLeToEq.numParts ≤ I.numParts + I.d ∧
    I.reduceLeToEq.n ≤ I.n + 2 * I.d ∧
    I.reduceLeToEq.totalTarget ≤ I.totalTarget + 2 * I.d * I.totalTarget * max I.Δ 1 := by
  have hd' : I.keptRows.length ≤ I.d := by
    unfold keptRows
    calc ((List.finRange I.d).filter _).length ≤ (List.finRange I.d).length :=
          List.length_filter_le _ _
      _ = I.d := List.length_finRange
  refine ⟨hd', rfl, by dsimp [reduceLeToEq]; omega, by dsimp [reduceLeToEq]; omega, ?_⟩
  rw [I.reduceLeToEq.totalTarget_eq, I.totalTarget_eq]
  have hsum :
      ∑ q : Fin I.reduceLeToEq.numParts, I.reduceLeToEq.target q =
        ∑ q : Fin (I.numParts + I.keptRows.length),
          if hq : q.val < I.numParts then I.target ⟨q.val, hq⟩
          else 2 * I.totalTarget * max I.Δ 1 := rfl
  rw [hsum, Fin.sum_univ_add]
  have h1 : ∑ q : Fin I.numParts,
      (if hq : (Fin.castAdd I.keptRows.length q).val < I.numParts then
        I.target ⟨(Fin.castAdd I.keptRows.length q).val, hq⟩
        else 2 * I.totalTarget * max I.Δ 1) = ∑ q : Fin I.numParts, I.target q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [Fin.val_castAdd, q.isLt]
  have h2 : ∑ r' : Fin I.keptRows.length,
      (if hq : (Fin.natAdd I.numParts r').val < I.numParts then
        I.target ⟨(Fin.natAdd I.numParts r').val, hq⟩
        else 2 * I.totalTarget * max I.Δ 1) =
        I.keptRows.length * (2 * I.totalTarget * max I.Δ 1) := by
    have hconst : ∀ r' : Fin I.keptRows.length,
        (if hq : (Fin.natAdd I.numParts r').val < I.numParts then
          I.target ⟨(Fin.natAdd I.numParts r').val, hq⟩
          else 2 * I.totalTarget * max I.Δ 1) = 2 * I.totalTarget * max I.Δ 1 := fun r' => by
      simp [Fin.val_natAdd]
    simp_rw [hconst]
    simp
  rw [h1, h2]
  have hmul : I.keptRows.length * (2 * I.totalTarget * max I.Δ 1) ≤
      (2 * I.d * ∑ q, I.target q) * max I.Δ 1 := by
    rw [← I.totalTarget_eq]
    have hle := Nat.mul_le_mul_right (2 * I.totalTarget * max I.Δ 1) hd'
    linarith
  exact Nat.add_le_add_left hmul _

/-- **Equivalence Theorem for Corollary `cor:ilp2` (`main.tex:484-512`)**:
1. Every feasible solution `x` to the inequality ILP `I` lifts to a feasible solution `y` of
   `I.reduceLeToEq` with identical objective value `I.reduceLeToEq.evalObj y = I.evalObj x`.
2. Conversely, restricting any feasible solution `y` of `I.reduceLeToEq` to the first `I.n`
   variables yields a feasible solution `x = I.restrictFromReduceLe y` of `I` with identical
   objective value `I.evalObj x = I.reduceLeToEq.evalObj y`. -/
theorem reduceLeToEq_equiv (I : MultiChoiceILP) :
    (∀ x : Fin I.n → ℕ, I.IsFeasibleLe x →
      ∃ y : Fin I.reduceLeToEq.n → ℕ,
        I.reduceLeToEq.IsFeasibleEq y ∧
        I.restrictFromReduceLe y = x ∧
        I.reduceLeToEq.evalObj y = I.evalObj x) ∧
    (∀ y : Fin I.reduceLeToEq.n → ℕ, I.reduceLeToEq.IsFeasibleEq y →
      I.IsFeasibleLe (I.restrictFromReduceLe y) ∧
        I.evalObj (I.restrictFromReduceLe y) = I.reduceLeToEq.evalObj y) := by
  let Δ' := max I.Δ 1
  let slackCap := 2 * I.totalTarget * Δ'
  let d' := I.keptRows.length
  let kept : Fin d' → Fin I.d := fun r' => I.keptRows[r'.val]
  let qOrig : Fin I.numParts → Fin I.reduceLeToEq.numParts := fun q =>
    ⟨q.val, Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right _ _)⟩
  let qSlack : Fin d' → Fin I.reduceLeToEq.numParts := fun r' =>
    ⟨I.numParts + r'.val, Nat.add_lt_add_left r'.isLt _⟩
  have hobj_eq : ∀ y : Fin I.reduceLeToEq.n → ℕ,
      I.reduceLeToEq.evalObj y = I.evalObj (I.restrictFromReduceLe y) := by
    intro y
    let y' : Fin (I.n + 2 * d') → ℕ := fun j => y ⟨j.val, j.isLt⟩
    rw [I.reduceLeToEq.evalObj_eq, I.evalObj_eq]
    have hsum :
        ∑ j : Fin I.reduceLeToEq.n, I.reduceLeToEq.c j * (y j : ℤ) =
          ∑ j : Fin (I.n + 2 * d'),
            (if hj : j.val < I.n then I.c ⟨j.val, hj⟩ else 0) * (y' j : ℤ) := rfl
    rw [hsum, Fin.sum_univ_add]
    have h2 : ∑ k : Fin (2 * d'),
        (if hj : (Fin.natAdd I.n k).val < I.n then I.c ⟨(Fin.natAdd I.n k).val, hj⟩ else 0) *
          (y' (Fin.natAdd I.n k) : ℤ) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [Fin.val_natAdd]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, y', restrictFromReduceLe]
  have hevalA_eq : ∀ (y : Fin I.reduceLeToEq.n → ℕ) (r' : Fin I.reduceLeToEq.d),
      I.reduceLeToEq.evalA y r' =
        I.evalA (I.restrictFromReduceLe y) (kept r') +
          (y ⟨I.n + 2 * r'.val, by dsimp [reduceLeToEq]; omega⟩ : ℤ) := by
    intro y r'
    let y' : Fin (I.n + 2 * d') → ℕ := fun j => y ⟨j.val, j.isLt⟩
    have hr' : r'.val < d' := r'.isLt
    let k0 : Fin (2 * d') := ⟨2 * r'.val, by omega⟩
    rw [I.reduceLeToEq.evalA_eq, I.evalA_eq]
    have hsum :
        ∑ j : Fin I.reduceLeToEq.n, I.reduceLeToEq.A r' j * (y j : ℤ) =
          ∑ j : Fin (I.n + 2 * d'),
            (if hj : j.val < I.n then I.A (kept r') ⟨j.val, hj⟩
              else if (j.val - I.n) % 2 = 0 ∧ (j.val - I.n) / 2 = r'.val then 1 else 0) *
              (y' j : ℤ) := rfl
    rw [hsum, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, y', restrictFromReduceLe, kept]
    · have hsingle :
          ∑ k : Fin (2 * d'),
            (if hj : (Fin.natAdd I.n k).val < I.n then I.A (kept r') ⟨(Fin.natAdd I.n k).val, hj⟩
              else if ((Fin.natAdd I.n k).val - I.n) % 2 = 0 ∧
                ((Fin.natAdd I.n k).val - I.n) / 2 = r'.val then 1 else 0) *
              (y' (Fin.natAdd I.n k) : ℤ) =
            ∑ k : Fin (2 * d'),
              if k = k0 then (y' (Fin.natAdd I.n k) : ℤ) else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hnot : ¬ I.n + k.val < I.n := by omega
        simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        by_cases hk : k = k0
        · subst hk; simp [k0]
        · have hne : ¬ (k.val % 2 = 0 ∧ k.val / 2 = r'.val) := by
            rintro ⟨hmod, hdiv⟩
            exact hk (Fin.ext (by dsimp [k0]; omega))
          simp [hk, hne]
      rw [hsingle, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, y', Fin.natAdd, k0]
  -- Helper for original blocks `qOrig q`:
  have hpart_orig : ∀ (y : Fin I.reduceLeToEq.n → ℕ) (q : Fin I.numParts),
      ∑ j' : Fin I.reduceLeToEq.n with I.reduceLeToEq.part j' = qOrig q, y j' =
        ∑ j : Fin I.n with I.part j = q, I.restrictFromReduceLe y j := by
    intro y q
    let y' : Fin (I.n + 2 * d') → ℕ := fun j => y ⟨j.val, j.isLt⟩
    rw [Finset.sum_filter, Finset.sum_filter]
    have hsum :
        ∑ j' : Fin I.reduceLeToEq.n,
          (if I.reduceLeToEq.part j' = qOrig q then y j' else 0) =
          ∑ j' : Fin (I.n + 2 * d'),
            (if (if hj : j'.val < I.n then
                  (⟨(I.part ⟨j'.val, hj⟩).val,
                    Nat.lt_of_lt_of_le (I.part ⟨j'.val, hj⟩).isLt
                      (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
                else (⟨I.numParts + (j'.val - I.n) / 2, by dsimp [reduceLeToEq]; omega⟩ :
                  Fin I.reduceLeToEq.numParts)) = qOrig q
              then y' j' else 0) := rfl
    rw [hsum, Fin.sum_univ_add]
    have h2 : ∑ k : Fin (2 * d'),
        (if (if hj : (Fin.natAdd I.n k).val < I.n then
              (⟨(I.part ⟨(Fin.natAdd I.n k).val, hj⟩).val,
                Nat.lt_of_lt_of_le (I.part ⟨(Fin.natAdd I.n k).val, hj⟩).isLt
                  (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
            else (⟨I.numParts + ((Fin.natAdd I.n k).val - I.n) / 2,
              by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts)) = qOrig q
          then y' (Fin.natAdd I.n k) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : ¬ (Fin.natAdd I.n k).val < I.n := by simp [Fin.val_natAdd]
      simp only [hnot, ↓reduceDIte]
      have hne : (⟨I.numParts + ((Fin.natAdd I.n k).val - I.n) / 2,
          by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts) ≠ qOrig q := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [qOrig] at hval
        omega
      simp only [hne, ↓reduceIte]
    rw [h2, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta, Fin.ext_iff, y',
      restrictFromReduceLe, qOrig]
  -- Helper for slack blocks `qSlack r'`:
  have hpart_slack : ∀ (y : Fin I.reduceLeToEq.n → ℕ) (r' : Fin d'),
      ∑ j' : Fin I.reduceLeToEq.n with I.reduceLeToEq.part j' = qSlack r', y j' =
        y ⟨I.n + 2 * r'.val, by dsimp [reduceLeToEq]; omega⟩ +
          y ⟨I.n + (2 * r'.val + 1), by dsimp [reduceLeToEq]; omega⟩ := by
    intro y r'
    let y' : Fin (I.n + 2 * d') → ℕ := fun j => y ⟨j.val, j.isLt⟩
    rw [Finset.sum_filter]
    have hsum :
        ∑ j' : Fin I.reduceLeToEq.n,
          (if I.reduceLeToEq.part j' = qSlack r' then y j' else 0) =
          ∑ j' : Fin (I.n + 2 * d'),
            (if (if hj : j'.val < I.n then
                  (⟨(I.part ⟨j'.val, hj⟩).val,
                    Nat.lt_of_lt_of_le (I.part ⟨j'.val, hj⟩).isLt
                      (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
                else (⟨I.numParts + (j'.val - I.n) / 2, by dsimp [reduceLeToEq]; omega⟩ :
                  Fin I.reduceLeToEq.numParts)) = qSlack r'
              then y' j' else 0) := rfl
    rw [hsum, Fin.sum_univ_add]
    have h1 : ∑ j : Fin I.n,
        (if (if hj : (Fin.castAdd (2 * d') j).val < I.n then
              (⟨(I.part ⟨(Fin.castAdd (2 * d') j).val, hj⟩).val,
                Nat.lt_of_lt_of_le (I.part ⟨(Fin.castAdd (2 * d') j).val, hj⟩).isLt
                  (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
            else (⟨I.numParts + ((Fin.castAdd (2 * d') j).val - I.n) / 2,
              by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts)) = qSlack r'
          then y' (Fin.castAdd (2 * d') j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp only [Fin.val_castAdd, j.isLt, ↓reduceDIte]
      have hne : (⟨(I.part j).val,
          Nat.lt_of_lt_of_le (I.part j).isLt (Nat.le_add_right _ _)⟩ :
          Fin I.reduceLeToEq.numParts) ≠ qSlack r' := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [qSlack] at hval
        omega
      simp only [hne, ↓reduceIte]
    rw [h1, zero_add]
    let k0 : Fin (2 * d') := ⟨2 * r'.val, by omega⟩
    let k1 : Fin (2 * d') := ⟨2 * r'.val + 1, by omega⟩
    have hpair_ne : k0 ≠ k1 := fun h => by
      have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    have hsub :
        ∑ k : Fin (2 * d'),
          (if (if hj : (Fin.natAdd I.n k).val < I.n then
                (⟨(I.part ⟨(Fin.natAdd I.n k).val, hj⟩).val,
                  Nat.lt_of_lt_of_le (I.part ⟨(Fin.natAdd I.n k).val, hj⟩).isLt
                    (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
              else (⟨I.numParts + ((Fin.natAdd I.n k).val - I.n) / 2,
                by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts)) = qSlack r'
            then y' (Fin.natAdd I.n k) else 0) =
          ∑ k ∈ ({k0, k1} : Finset (Fin (2 * d'))),
            (if (if hj : (Fin.natAdd I.n k).val < I.n then
                  (⟨(I.part ⟨(Fin.natAdd I.n k).val, hj⟩).val,
                    Nat.lt_of_lt_of_le (I.part ⟨(Fin.natAdd I.n k).val, hj⟩).isLt
                      (Nat.le_add_right _ _)⟩ : Fin I.reduceLeToEq.numParts)
                else (⟨I.numParts + ((Fin.natAdd I.n k).val - I.n) / 2,
                  by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts)) = qSlack r'
              then y' (Fin.natAdd I.n k) else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ {k0, k1}) fun k _ hknot => ?_).symm
      have hnot : ¬ I.n + k.val < I.n := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hne : (⟨I.numParts + k.val / 2, by dsimp [reduceLeToEq]; omega⟩ :
          Fin I.reduceLeToEq.numParts) ≠ qSlack r' := by
        intro heq
        have hval := congrArg Fin.val heq
        dsimp [qSlack] at hval
        have hk_eq : k = k0 ∨ k = k1 := by
          by_cases hm : k.val % 2 = 0
          · left; exact Fin.ext (by dsimp [k0]; omega)
          · right; exact Fin.ext (by dsimp [k1]; omega)
        rcases hk_eq with rfl | rfl <;> exact hknot (by simp)
      simp only [hne, ↓reduceIte]
    rw [hsub, Finset.sum_pair hpair_ne]
    have hnot0 : ¬ I.n + 2 * r'.val < I.n := by omega
    have hnot1 : ¬ I.n + (2 * r'.val + 1) < I.n := by omega
    have heq0 : (⟨I.numParts + 2 * r'.val / 2,
        by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts) = qSlack r' := by
      apply Fin.ext; simp [qSlack]
    have heq1 : (⟨I.numParts + (2 * r'.val + 1) / 2,
        by dsimp [reduceLeToEq]; omega⟩ : Fin I.reduceLeToEq.numParts) = qSlack r' := by
      apply Fin.ext; dsimp [qSlack]; omega
    simp only [k0, k1, hnot0, hnot1, ↓reduceDIte, Nat.add_sub_cancel_left,
      heq0, heq1, ↓reduceIte, y', Fin.natAdd]
  constructor
  · intro x hx
    obtain ⟨hAx, hparts⟩ := (I.isFeasibleLe_iff x).mp hx
    have hparts' := (I.satisfiesParts_iff x).mp hparts
    let y : Fin I.reduceLeToEq.n → ℕ := fun j' =>
      if hj : j'.val < I.n then x ⟨j'.val, hj⟩
      else
        let off := j'.val - I.n
        let r' : Fin d' := ⟨off / 2, by
          have := j'.isLt; dsimp [reduceLeToEq] at this; omega⟩
        let sVal : ℕ := (I.b (kept r') - I.evalA x (kept r')).toNat
        if off % 2 = 0 then sVal else slackCap - sVal
    have hrest : I.restrictFromReduceLe y = x := by
      ext j
      simp [restrictFromReduceLe, y, j.isLt]
    have hsVal_le : ∀ r' : Fin d',
        (I.b (kept r') - I.evalA x (kept r')).toNat ≤ slackCap := by
      intro r'
      have hmem : kept r' ∈ I.keptRows := List.getElem_mem r'.isLt
      have hlt : I.b (kept r') < (I.Δ * I.totalTarget : ℤ) := by
        simpa [keptRows] using (List.mem_filter.mp hmem).2
      have hnat := I.evalA_natAbs_le hparts (kept r')
      have hge : -((I.Δ * I.totalTarget : ℕ) : ℤ) ≤ I.evalA x (kept r') := by
        have hneg : -((I.evalA x (kept r')).natAbs : ℤ) ≤ I.evalA x (kept r') := by
          omega
        omega
      have hΔ_le : I.Δ ≤ Δ' := Nat.le_max_left _ _
      have h2le : 2 * (I.Δ * I.totalTarget) ≤ slackCap := by
        dsimp only [slackCap]
        have := Nat.mul_le_mul_left (2 * I.totalTarget) hΔ_le
        linarith
      omega
    refine ⟨y, (I.reduceLeToEq.isFeasibleEq_iff y).mpr ⟨fun r' => ?_,
      (I.reduceLeToEq.satisfiesParts_iff y).mpr fun q' => ?_⟩, hrest,
      (hobj_eq y).trans (by rw [hrest])⟩
    · rw [hevalA_eq y r', hrest]
      have hsy : (y ⟨I.n + 2 * r'.val, by dsimp [reduceLeToEq]; omega⟩ : ℤ) =
          I.b (kept r') - I.evalA x (kept r') := by
        have hnot : ¬ I.n + 2 * r'.val < I.n := by omega
        have hnonneg : 0 ≤ I.b (kept r') - I.evalA x (kept r') := sub_nonneg.mpr (hAx (kept r'))
        simp only [y, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2)]
        exact Int.toNat_of_nonneg hnonneg
      rw [hsy]
      dsimp only [reduceLeToEq, kept]
      ring
    · by_cases hq : q'.val < I.numParts
      · let q : Fin I.numParts := ⟨q'.val, hq⟩
        have hq'_eq : q' = qOrig q := Fin.ext rfl
        rw [hq'_eq, hpart_orig y q, hrest, hparts' q]
        dsimp only [reduceLeToEq, qOrig]
        simp [q.isLt]
      · let r' : Fin d' := ⟨q'.val - I.numParts, by
          have := q'.isLt; dsimp [reduceLeToEq] at this; omega⟩
        have hq'_eq : q' = qSlack r' := Fin.ext (by simp [r', qSlack]; omega)
        rw [hq'_eq, hpart_slack y r']
        have htarget : I.reduceLeToEq.target (qSlack r') = slackCap := by
          dsimp only [reduceLeToEq, qSlack]
          simp [slackCap, Δ']
        rw [htarget]
        have hnot0 : ¬ I.n + 2 * r'.val < I.n := by omega
        have hnot1 : ¬ I.n + (2 * r'.val + 1) < I.n := by omega
        have hmod1 : (2 * r'.val + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (2 * r'.val + 1) / 2 = r'.val := by omega
        have hy0 : y ⟨I.n + 2 * r'.val, by dsimp [reduceLeToEq]; omega⟩ =
            (I.b (kept r') - I.evalA x (kept r')).toNat := by
          simp only [y, hnot0, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mul_mod_right, ↓reduceIte]
          have hr0 : (⟨2 * r'.val / 2, by omega⟩ : Fin d') = r' := Fin.ext (by dsimp; omega)
          rw [hr0]
        have hy1 : y ⟨I.n + (2 * r'.val + 1), by dsimp [reduceLeToEq]; omega⟩ =
            slackCap - (I.b (kept r') - I.evalA x (kept r')).toNat := by
          simp only [y, hnot1, ↓reduceDIte, Nat.add_sub_cancel_left, hmod1, ↓reduceIte]
          have hr1 : (⟨(2 * r'.val + 1) / 2, by omega⟩ : Fin d') = r' := Fin.ext hdiv1
          rw [hr1]
        have hle := hsVal_le r'
        rw [hy0, hy1]
        omega
  · intro y hy
    obtain ⟨hAy, hparts_y⟩ := (I.reduceLeToEq.isFeasibleEq_iff y).mp hy
    have hparts_y' := (I.reduceLeToEq.satisfiesParts_iff y).mp hparts_y
    have hparts_x : I.SatisfiesParts (I.restrictFromReduceLe y) := by
      rw [I.satisfiesParts_iff]
      intro q
      rw [← hpart_orig y q, hparts_y' (qOrig q)]
      dsimp only [reduceLeToEq, qOrig]
      simp [q.isLt]
    refine ⟨(I.isFeasibleLe_iff _).mpr ⟨fun r => ?_, hparts_x⟩, (hobj_eq y).symm⟩
    by_cases htriv : I.b r < (I.Δ * I.totalTarget : ℤ)
    · have hmem : r ∈ I.keptRows :=
        List.mem_filter.mpr ⟨List.mem_finRange r, by simpa using htriv⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
      let r' : Fin d' := ⟨idx, hidx_lt⟩
      have hkr : kept r' = r := hidx_eq
      have heq := hAy r'
      rw [hevalA_eq y r', hkr] at heq
      have hbr : I.reduceLeToEq.b r' = I.b r := by
        dsimp only [reduceLeToEq]
        exact congrArg I.b hkr
      rw [hbr] at heq
      omega
    · have hnat := I.evalA_natAbs_le hparts_x r
      have hle_abs : I.evalA (I.restrictFromReduceLe y) r ≤
          ((I.evalA (I.restrictFromReduceLe y) r).natAbs : ℤ) := Int.le_natAbs
      omega

/-- Optimality transfer for Corollary `cor:ilp2` (`main.tex:484-512`): if `y` is optimal for
the equality instance `I.reduceLeToEq`, then `I.restrictFromReduceLe y` is optimal for the
inequality instance `I`. -/
theorem isOptimalLe_of_isOptimalEq_reduceLeToEq (I : MultiChoiceILP)
    {y : Fin I.reduceLeToEq.n → ℕ} (hy : I.reduceLeToEq.IsOptimalEq y) :
    I.IsOptimalLe (I.restrictFromReduceLe y) := by
  obtain ⟨hy_feas, hy_max⟩ := (I.reduceLeToEq.isOptimalEq_iff y).mp hy
  obtain ⟨hlift, hrest⟩ := I.reduceLeToEq_equiv
  obtain ⟨hx_feas, hx_obj⟩ := hrest y hy_feas
  refine (I.isOptimalLe_iff _).mpr ⟨hx_feas, fun x' hx' => ?_⟩
  obtain ⟨y', hy'_feas, _, hy'_obj⟩ := hlift x' hx'
  rw [hx_obj, ← hy'_obj]
  exact hy_max y' hy'_feas

end MultiChoiceILP

end Papers.arxiv_2501_04859
