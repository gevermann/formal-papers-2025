module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Marc van Kreveld,
   Wouter Meulemans, Arjen Simons, "Minimizing Vertical Length in Linked Bar Charts",
   arXiv:2511.16812, https://arxiv.org/abs/2511.16812. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2511_16812.WithTopDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic 2D Boundary-Parameterized Merge DP Engine for Theorem 2

Provides the reusable `WithTop ℝ` dynamic-programming table engine `gridMergeDPTop` and the
`O(M^3)` transition operators corresponding to Equations (1)–(2) of Section 4 of `arXiv:2511.16812`:

- `gridMergeDPTop`: computes a 2D table `Fin (A + 1) → Fin (B + 1) → Fin M → Fin M → WithTop ℝ`
  over all prefix/suffix merge sizes `(p, q)` with general row/column transition operators
  `stepL`, `stepR`, in `O((A + 1)(B + 1)(T_step + M^2))` time.
- `stepIndepTop`, `stepOpenAdlLeftTop`, `stepOpenAdlRightTop`, `stepCloseAdlLeftTop`,
  `stepCloseAdlRightTop`: `O(M^2)` block transitions for independent blocks and opening/closing
  non-`F` ADLs incident to the current bar.
- `stepJoinChildLeftTop`, `stepJoinChildRightTop`, `stepFirstChildTop`: `O(M^3)` precomputed
  Equations (1)–(2) transitions joining a child subtree `T_c` along its parent DL and at most one
  seam ADL.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_2511_16812

/-! ### 1. Generic 2D Boundary-Parameterized Merge DP -/

private noncomputable def gridMergeRow {A B M : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (p : Fin (A + 1)) (prevRow : Option (Fin (B + 1) → Fin M → Fin M → WithTop ℝ)) :
    (q : ℕ) → q ≤ B → TimeM ℕ (Fin (B + 1) → Fin M → Fin M → WithTop ℝ)
  | 0, _ =>
    match prevRow with
    | none =>
      pure fun _ x y => if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤
    | some prow =>
      if hp : 0 < p.val then do
        let cell ← stepL ⟨p.val - 1, by omega⟩ 0 (prow 0)
        pure fun j => if j.val = 0 then cell else fun _ _ => ⊤
      else
        pure fun _ _ _ => ⊤
  | q + 1, hq => do
    let cur ← gridMergeRow stepL stepR p prevRow q (Nat.le_of_succ_le hq)
    let qFin : Fin B := ⟨q, hq⟩
    let qSucc : Fin (B + 1) := ⟨q + 1, Nat.succ_lt_succ hq⟩
    let tR ← stepR qFin p (cur ⟨q, by omega⟩)
    let cell ←
      match prevRow with
      | none => pure tR
      | some prow =>
        if hp : 0 < p.val then do
          let tL ← stepL ⟨p.val - 1, by omega⟩ qSucc (prow qSucc)
          evalTable2DTop (fun x y => do
            TimeM.tick 1
            pure (min (tL x y) (tR x y))) M le_rfl
        else
          pure tR
    pure fun j => if j.val = q + 1 then cell else cur j

private lemma gridMergeRow_time_le {A B M T : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (hL : ∀ i j tbl, (stepL i j tbl).time ≤ T)
    (hR : ∀ j i tbl, (stepR j i tbl).time ≤ T)
    (p : Fin (A + 1)) (prevRow : Option (Fin (B + 1) → Fin M → Fin M → WithTop ℝ))
    (q : ℕ) (hq : q ≤ B) :
    (gridMergeRow stepL stepR p prevRow q hq).time ≤ (q + 1) * (2 * T + M * M) := by
  induction q with
  | zero =>
    unfold gridMergeRow
    cases prevRow with
    | none => simp
    | some prow =>
      split_ifs with hp
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have := hL ⟨p.val - 1, by omega⟩ 0 (prow 0)
        omega
      · simp
  | succ q ih =>
    unfold gridMergeRow
    simp only [TimeM.time_bind]
    have hih := ih (Nat.le_of_succ_le hq)
    have hRt := hR ⟨q, hq⟩ p ((gridMergeRow stepL stepR p prevRow q (Nat.le_of_succ_le hq)).ret
      ⟨q, by omega⟩)
    cases prevRow with
    | none =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      nlinarith
    | some prow =>
      split_ifs with hp
      · simp only [TimeM.time_bind, evalTable2DTop_time, TimeM.time_tick, TimeM.time_pure,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have hLt := hL ⟨p.val - 1, by omega⟩ ⟨q + 1, Nat.succ_lt_succ hq⟩
          (prow ⟨q + 1, Nat.succ_lt_succ hq⟩)
        nlinarith
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        nlinarith

private lemma gridMergeRow_ret_zero {A B M : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (Sem : Fin (B + 1) → Fin M → Fin M → WithTop ℝ)
    (h0 : ∀ x y, Sem 0 x y = if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤)
    (hstep : ∀ (j : Fin B) x y, Sem j.succ x y = (stepR j 0 (Sem j.castSucc)).ret x y)
    (q : ℕ) (hq : q ≤ B) (j : Fin (B + 1)) (hj : j.val ≤ q) (x y : Fin M) :
    (gridMergeRow stepL stepR 0 none q hq).ret j x y = Sem j x y := by
  induction q generalizing j x y with
  | zero =>
    have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
    subst hj0
    simp only [gridMergeRow, TimeM.ret_pure, h0]
  | succ q ih =>
    simp only [gridMergeRow, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hjeq : j.val = q + 1
    · rw [ite_eq_left hjeq]
      have hcur : (gridMergeRow stepL stepR 0 none q (Nat.le_of_succ_le hq)).ret ⟨q, by omega⟩ =
          Sem ⟨q, by omega⟩ := by
        ext a b
        exact ih (Nat.le_of_succ_le hq) ⟨q, by omega⟩ le_rfl a b
      rw [hcur]
      have hjs : j = (⟨q, hq⟩ : Fin B).succ := Fin.ext (by simp [hjeq])
      subst hjs
      exact (hstep ⟨q, hq⟩ x y).symm
    · rw [ite_eq_right hjeq]
      exact ih (Nat.le_of_succ_le hq) j (by omega) x y

private lemma gridMergeRow_ret_succ {A B M : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (p : Fin A)
    (prow Sem : Fin (B + 1) → Fin M → Fin M → WithTop ℝ)
    (h0 : ∀ x y, Sem 0 x y = (stepL p 0 (prow 0)).ret x y)
    (hstep : ∀ (j : Fin B) x y,
      Sem j.succ x y =
        min ((stepL p j.succ (prow j.succ)).ret x y) ((stepR j p.succ (Sem j.castSucc)).ret x y))
    (q : ℕ) (hq : q ≤ B) (j : Fin (B + 1)) (hj : j.val ≤ q) (x y : Fin M) :
    (gridMergeRow stepL stepR p.succ (some prow) q hq).ret j x y = Sem j x y := by
  have hp_pos : 0 < p.succ.val := Nat.succ_pos p.val
  induction q generalizing j x y with
  | zero =>
    have hp_sub : (⟨p.succ.val - 1, by omega⟩ : Fin A) = p := Fin.ext (by simp)
    have hj0 : j = 0 := Fin.ext (show j.val = 0 by omega)
    subst hj0
    simp only [gridMergeRow, dite_eq_left hp_pos, TimeM.ret_bind, TimeM.ret_pure, hp_sub, h0]
    rw [ite_eq_left (Fin.val_zero _)]
  | succ q ih =>
    have hp_sub : (⟨p.succ.val - 1, by omega⟩ : Fin A) = p := Fin.ext (by simp)
    simp only [gridMergeRow, dite_eq_left hp_pos, TimeM.ret_bind, TimeM.ret_pure]
    by_cases hjeq : j.val = q + 1
    · rw [ite_eq_left hjeq]
      rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hcur : (gridMergeRow stepL stepR p.succ (some prow) q (Nat.le_of_succ_le hq)).ret
          ⟨q, by omega⟩ = Sem ⟨q, by omega⟩ := by
        ext a b
        exact ih (Nat.le_of_succ_le hq) ⟨q, by omega⟩ le_rfl a b
      rw [hcur, hp_sub]
      have hjs : j = (⟨q, hq⟩ : Fin B).succ := Fin.ext (by simp [hjeq])
      subst hjs
      exact (hstep ⟨q, hq⟩ x y).symm
    · rw [ite_eq_right hjeq]
      exact ih (Nat.le_of_succ_le hq) j (by omega) x y

private noncomputable def gridMergeRows {A B M : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ)) :
    (p : ℕ) → p ≤ A → TimeM ℕ (Fin (A + 1) → Fin (B + 1) → Fin M → Fin M → WithTop ℝ)
  | 0, _ => do
    let r0 ← gridMergeRow stepL stepR 0 none B le_rfl
    pure fun i => if i.val = 0 then r0 else fun _ _ _ => ⊤
  | p + 1, hp => do
    let prev ← gridMergeRows stepL stepR p (Nat.le_of_succ_le hp)
    let pSucc : Fin (A + 1) := ⟨p + 1, Nat.succ_lt_succ hp⟩
    let row ← gridMergeRow stepL stepR pSucc (some (prev ⟨p, by omega⟩)) B le_rfl
    pure fun i => if i.val = p + 1 then row else prev i

/-- Generic 2D boundary-parameterized DP over `(p, q) ∈ Fin (A + 1) × Fin (B + 1)` with boundary
indices `(x, y) ∈ Fin M × Fin M` and transition operators `stepL`, `stepR`. -/
noncomputable def gridMergeDPTop (A B M : ℕ)
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ)) :
    TimeM ℕ (Fin (A + 1) → Fin (B + 1) → Fin M → Fin M → WithTop ℝ) :=
  gridMergeRows stepL stepR A le_rfl

/-- Time bound for `gridMergeDPTop`: `≤ (A + 1) * (B + 1) * (2 * T + M * M)` when every transition
takes at most `T` ticks. -/
theorem gridMergeDPTop_time_le {A B M T : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (hL : ∀ i j tbl, (stepL i j tbl).time ≤ T)
    (hR : ∀ j i tbl, (stepR j i tbl).time ≤ T) :
    (gridMergeDPTop A B M stepL stepR).time ≤ (A + 1) * (B + 1) * (2 * T + M * M) := by
  have haux : ∀ (p : ℕ) (hp : p ≤ A),
      (gridMergeRows stepL stepR p hp).time ≤ (p + 1) * (B + 1) * (2 * T + M * M) := by
    intro p
    induction p with
    | zero =>
      intro _
      simp only [gridMergeRows, TimeM.time_bind, TimeM.time_pure, add_zero, zero_add, one_mul]
      exact gridMergeRow_time_le stepL stepR hL hR 0 none B le_rfl
    | succ p ih =>
      intro hp
      simp only [gridMergeRows, TimeM.time_bind, TimeM.time_pure, add_zero]
      have hih := ih (Nat.le_of_succ_le hp)
      have hrow := gridMergeRow_time_le stepL stepR hL hR ⟨p + 1, Nat.succ_lt_succ hp⟩
        (some ((gridMergeRows stepL stepR p (Nat.le_of_succ_le hp)).ret ⟨p, by omega⟩)) B le_rfl
      nlinarith
  exact haux A le_rfl

/-- Exact correctness of `gridMergeDPTop`: agrees at every `(p, q, x, y)` with any semantic table
`Sem` satisfying the base case and row/column recurrences. -/
theorem gridMergeDPTop_ret_eq {A B M : ℕ}
    (stepL : Fin A → Fin (B + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (stepR : Fin B → Fin (A + 1) → (Fin M → Fin M → WithTop ℝ) →
      TimeM ℕ (Fin M → Fin M → WithTop ℝ))
    (Sem : Fin (A + 1) → Fin (B + 1) → Fin M → Fin M → WithTop ℝ)
    (h00 : ∀ x y, Sem 0 0 x y = if x.val = 0 ∧ y.val = 0 then (0 : WithTop ℝ) else ⊤)
    (h0R : ∀ (j : Fin B) x y, Sem 0 j.succ x y = (stepR j 0 (Sem 0 j.castSucc)).ret x y)
    (hL0 : ∀ (i : Fin A) x y, Sem i.succ 0 x y = (stepL i 0 (Sem i.castSucc 0)).ret x y)
    (hLR : ∀ (i : Fin A) (j : Fin B) x y,
      Sem i.succ j.succ x y =
        min ((stepL i j.succ (Sem i.castSucc j.succ)).ret x y)
            ((stepR j i.succ (Sem i.succ j.castSucc)).ret x y))
    (i : Fin (A + 1)) (j : Fin (B + 1)) (x y : Fin M) :
    (gridMergeDPTop A B M stepL stepR).ret i j x y = Sem i j x y := by
  have haux : ∀ (p : ℕ) (hp : p ≤ A) (i : Fin (A + 1)), i.val ≤ p →
      ∀ j x y, (gridMergeRows stepL stepR p hp).ret i j x y = Sem i j x y := by
    intro p
    induction p with
    | zero =>
      intro _ i hi j x y
      have hi0 : i = 0 := Fin.ext (show i.val = 0 by omega)
      subst hi0
      simp only [gridMergeRows, TimeM.ret_bind, TimeM.ret_pure]
      rw [ite_eq_left (Fin.val_zero _)]
      exact gridMergeRow_ret_zero stepL stepR (Sem 0) h00 h0R B le_rfl j (Nat.le_of_lt_succ j.isLt)
        x y
    | succ p ih =>
      intro hp i hi j x y
      simp only [gridMergeRows, TimeM.ret_bind, TimeM.ret_pure]
      by_cases hieq : i.val = p + 1
      · rw [ite_eq_left hieq]
        have hprev : (gridMergeRows stepL stepR p (Nat.le_of_succ_le hp)).ret ⟨p, by omega⟩ =
            Sem ⟨p, by omega⟩ := by
          ext jj xx yy
          exact ih (Nat.le_of_succ_le hp) ⟨p, by omega⟩ le_rfl jj xx yy
        rw [hprev]
        have his : i = (⟨p, hp⟩ : Fin A).succ := Fin.ext (by simp [hieq])
        subst his
        exact gridMergeRow_ret_succ stepL stepR ⟨p, hp⟩ (Sem (⟨p, hp⟩ : Fin A).castSucc)
          (Sem (⟨p, hp⟩ : Fin A).succ) (hL0 ⟨p, hp⟩) (hLR ⟨p, hp⟩) B le_rfl j
          (Nat.le_of_lt_succ j.isLt) x y
      · rw [ite_eq_right hieq]
        exact ih (Nat.le_of_succ_le hp) i (by omega) j x y
  exact haux A le_rfl i (Nat.le_of_lt_succ i.isLt) j x y

/-! ### 2. Transition Operators (`O(M^2)` Independent / ADL and `O(M^3)` Eqs. (1)–(2) Child Join) -/

/-- Independent-block transition: adds a constant block cost `c` to every `(x, y)` cell. -/
noncomputable def stepIndepTop (M : ℕ) (c : TimeM ℕ ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let w ← c
  evalTable2DTop (fun x y => do
    TimeM.tick 1
    pure (prev x y + (w : WithTop ℝ))) M le_rfl

/-- Time bound for `stepIndepTop`. -/
lemma stepIndepTop_time (M : ℕ) (c : TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ) :
    (stepIndepTop M c prev).time = c.time + M * M := by
  simp only [stepIndepTop, TimeM.time_bind, evalTable2DTop_time, TimeM.time_tick, TimeM.time_pure,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Return value of `stepIndepTop`. -/
lemma stepIndepTop_ret (M : ℕ) (c : TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ)
    (x y : Fin M) :
    (stepIndepTop M c prev).ret x y = prev x y + (c.ret : WithTop ℝ) := by
  simp only [stepIndepTop, TimeM.ret_bind]
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp

/-- Opens a leftward boundary non-`F` ADL at bar position `pos` (from empty left boundary `0`). -/
noncomputable def stepOpenAdlLeftTop (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) :=
  evalTable2DTop (fun x y => do
    TimeM.tick 1
    if x.val = pos then pure (prev ⟨0, hM⟩ y) else pure ⊤) M le_rfl

/-- Time bound for `stepOpenAdlLeftTop`. -/
lemma stepOpenAdlLeftTop_time (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepOpenAdlLeftTop M hM pos prev).time = M * M := by
  unfold stepOpenAdlLeftTop
  rw [evalTable2DTop_time]
  trans ∑ _i : Fin M, ∑ _j : Fin M, 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp
  · simp

/-- Return value of `stepOpenAdlLeftTop`. -/
lemma stepOpenAdlLeftTop_ret (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepOpenAdlLeftTop M hM pos prev).ret x y =
      if x.val = pos then prev ⟨0, hM⟩ y else ⊤ := by
  unfold stepOpenAdlLeftTop
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp only [TimeM.ret_bind]
  split_ifs <;> simp

/-- Opens a rightward boundary non-`F` ADL at bar position `pos` (from empty right boundary `0`). -/
noncomputable def stepOpenAdlRightTop (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) :=
  evalTable2DTop (fun x y => do
    TimeM.tick 1
    if y.val = pos then pure (prev x ⟨0, hM⟩) else pure ⊤) M le_rfl

/-- Time bound for `stepOpenAdlRightTop`. -/
lemma stepOpenAdlRightTop_time (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepOpenAdlRightTop M hM pos prev).time = M * M := by
  unfold stepOpenAdlRightTop
  rw [evalTable2DTop_time]
  trans ∑ _i : Fin M, ∑ _j : Fin M, 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp
  · simp

/-- Return value of `stepOpenAdlRightTop`. -/
lemma stepOpenAdlRightTop_ret (M : ℕ) (hM : 0 < M) (pos : ℕ)
    (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepOpenAdlRightTop M hM pos prev).ret x y =
      if y.val = pos then prev x ⟨0, hM⟩ else ⊤ := by
  unfold stepOpenAdlRightTop
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp only [TimeM.ret_bind]
  split_ifs <;> simp

/-- Closes a leftward boundary non-`F` ADL at fixed bar position against `prev`'s left boundary
`x'`, leaving left boundary empty (`x = 0`). -/
noncomputable def stepCloseAdlLeftTop (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ) :
    TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let col0 ← evalTable1DTop (fun y =>
    minOverFinSuccTop (d := M - 1) fun x' => do
      let xFin : Fin M := ⟨x'.val, by omega⟩
      let w ← seam xFin
      TimeM.tick 1
      pure (prev xFin y + (w : WithTop ℝ))) M le_rfl
  evalTable2DTop (fun x y => do
    TimeM.tick 1
    if x.val = 0 then pure (col0 y) else pure ⊤) M le_rfl

/-- Time bound for `stepCloseAdlLeftTop` when `seam` takes at most `4` ticks. -/
lemma stepCloseAdlLeftTop_time_le (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (hseam : ∀ x', (seam x').time ≤ 4)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepCloseAdlLeftTop M hM seam prev).time ≤ 7 * M * M := by
  unfold stepCloseAdlLeftTop
  simp only [TimeM.time_bind, evalTable1DTop_time, evalTable2DTop_time]
  calc
    _ ≤ (∑ _y : Fin M, 6 * M) + ∑ _i : Fin M, ∑ _j : Fin M, 1 := by
      refine add_le_add (Finset.sum_le_sum fun y _ => ?_)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs : ∑ x' : Fin (M - 1 + 1), ((seam ⟨x'.val, by omega⟩).time + 1) ≤ 5 * M := by
          calc
            _ ≤ ∑ _x' : Fin (M - 1 + 1), 5 := Finset.sum_le_sum fun x' _ => by
              have := hseam ⟨x'.val, by omega⟩; omega
            _ = (M - 1 + 1) * 5 := by simp
            _ = 5 * M := by omega
        omega
      · simp only [TimeM.time_tick]
        split_ifs <;> simp
    _ = 7 * M * M := by simp; ring

/-- Return value of `stepCloseAdlLeftTop`. -/
lemma stepCloseAdlLeftTop_ret (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepCloseAdlLeftTop M hM seam prev).ret x y =
      if x.val = 0 then
        finsetInfTop Finset.univ fun x' : Fin M => prev x' y + ((seam x').ret : WithTop ℝ)
      else ⊤ := by
  unfold stepCloseAdlLeftTop
  simp only [TimeM.ret_bind]
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp only [TimeM.ret_bind]
  by_cases hx0 : x.val = 0
  · rw [ite_eq_left hx0, ite_eq_left hx0, TimeM.ret_pure, evalTable1DTop_ret _ M le_rfl y y.isLt,
      minOverFinSuccTop_ret]
    apply le_antisymm
    · refine le_finsetInfTop fun x' _ => ?_
      have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
        (do let xFin : Fin M := ⟨j.val, by omega⟩
            let w ← seam xFin
            TimeM.tick 1
            pure (prev xFin y + (w : WithTop ℝ))).ret)
        (Finset.mem_univ (⟨x'.val, by omega⟩ : Fin (M - 1 + 1)))
      simpa [TimeM.ret_bind, TimeM.ret_pure] using hle
    · refine le_finsetInfTop fun j _ => ?_
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact finsetInfTop_le (a := (⟨j.val, by omega⟩ : Fin M)) (Finset.mem_univ _)
  · rw [ite_eq_right hx0, ite_eq_right hx0, TimeM.ret_pure]

/-- Closes a rightward boundary non-`F` ADL at fixed bar position against `prev`'s right boundary
`y'`, leaving right boundary empty (`y = 0`). -/
noncomputable def stepCloseAdlRightTop (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ) :
    TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let row0 ← evalTable1DTop (fun x =>
    minOverFinSuccTop (d := M - 1) fun y' => do
      let yFin : Fin M := ⟨y'.val, by omega⟩
      let w ← seam yFin
      TimeM.tick 1
      pure (prev x yFin + (w : WithTop ℝ))) M le_rfl
  evalTable2DTop (fun x y => do
    TimeM.tick 1
    if y.val = 0 then pure (row0 x) else pure ⊤) M le_rfl

/-- Time bound for `stepCloseAdlRightTop` when `seam` takes at most `4` ticks. -/
lemma stepCloseAdlRightTop_time_le (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (hseam : ∀ y', (seam y').time ≤ 4)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepCloseAdlRightTop M hM seam prev).time ≤ 7 * M * M := by
  unfold stepCloseAdlRightTop
  simp only [TimeM.time_bind, evalTable1DTop_time, evalTable2DTop_time]
  calc
    _ ≤ (∑ _x : Fin M, 6 * M) + ∑ _i : Fin M, ∑ _j : Fin M, 1 := by
      refine add_le_add (Finset.sum_le_sum fun x _ => ?_)
        (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs : ∑ y' : Fin (M - 1 + 1), ((seam ⟨y'.val, by omega⟩).time + 1) ≤ 5 * M := by
          calc
            _ ≤ ∑ _y' : Fin (M - 1 + 1), 5 := Finset.sum_le_sum fun y' _ => by
              have := hseam ⟨y'.val, by omega⟩; omega
            _ = (M - 1 + 1) * 5 := by simp
            _ = 5 * M := by omega
        omega
      · simp only [TimeM.time_tick]
        split_ifs <;> simp
    _ = 7 * M * M := by simp; ring

/-- Return value of `stepCloseAdlRightTop`. -/
lemma stepCloseAdlRightTop_ret (M : ℕ) (hM : 0 < M)
    (seam : Fin M → TimeM ℕ ℝ) (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepCloseAdlRightTop M hM seam prev).ret x y =
      if y.val = 0 then
        finsetInfTop Finset.univ fun y' : Fin M => prev x y' + ((seam y').ret : WithTop ℝ)
      else ⊤ := by
  unfold stepCloseAdlRightTop
  simp only [TimeM.ret_bind]
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp only [TimeM.ret_bind]
  by_cases hy0 : y.val = 0
  · rw [ite_eq_left hy0, ite_eq_left hy0, TimeM.ret_pure, evalTable1DTop_ret _ M le_rfl x x.isLt,
      minOverFinSuccTop_ret]
    apply le_antisymm
    · refine le_finsetInfTop fun y' _ => ?_
      have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
        (do let yFin : Fin M := ⟨j.val, by omega⟩
            let w ← seam yFin
            TimeM.tick 1
            pure (prev x yFin + (w : WithTop ℝ))).ret)
        (Finset.mem_univ (⟨y'.val, by omega⟩ : Fin (M - 1 + 1)))
      simpa [TimeM.ret_bind, TimeM.ret_pure] using hle
    · refine le_finsetInfTop fun j _ => ?_
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact finsetInfTop_le (a := (⟨j.val, by omega⟩ : Fin M)) (Finset.mem_univ _)
  · rw [ite_eq_right hy0, ite_eq_right hy0, TimeM.ret_pure]

/-- Precomputed Equations (1)–(2) child-join operator attaching a child subtree `T_c` on the
**left** of `prev` in `O(M^3)` time. -/
noncomputable def stepJoinChildLeftTop (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let E1 ← evalTable2DTop (fun y χ =>
    minOverFinSuccTop (d := M - 1) fun x' => do
      let xFin : Fin M := ⟨x'.val, by omega⟩
      let w ← seam χ xFin
      TimeM.tick 1
      pure (prev xFin y + (w : WithTop ℝ))) M le_rfl
  let E2 ← evalTable2DTop (fun x χ =>
    minOverFinSuccTop (d := dK) fun k' => do
      let w ← edgeLam k'
      TimeM.tick 1
      pure (Pchild k' x χ + (w : WithTop ℝ))) M le_rfl
  evalTable2DTop (fun x y =>
    minOverFinSuccTop (d := M - 1) fun χ => do
      let χFin : Fin M := ⟨χ.val, by omega⟩
      TimeM.tick 1
      pure (E1 y χFin + E2 x χFin)) M le_rfl

private lemma sum_time_add_one_le {k : ℕ} (f : Fin k → TimeM ℕ ℝ) (hf : ∀ i, (f i).time ≤ 4) :
    ∑ i : Fin k, ((f i).time + 1) ≤ 5 * k := by
  calc
    _ ≤ ∑ _i : Fin k, 5 := Finset.sum_le_sum fun i _ => by have := hf i; omega
    _ = k * 5 := by simp
    _ = 5 * k := by ring

/-- Time bound for `stepJoinChildLeftTop`: `≤ 14 * M^3` when `dK + 1 ≤ M` and lookups take `≤ 4`.
-/
lemma stepJoinChildLeftTop_time_le (M : ℕ) (hM : 0 < M) (dK : ℕ) (hdK : dK + 1 ≤ M)
    (seam : Fin M → Fin M → TimeM ℕ ℝ) (hseam : ∀ χ x', (seam χ x').time ≤ 4)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ) (hedge : ∀ k', (edgeLam k').time ≤ 4)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepJoinChildLeftTop M hM dK seam edgeLam Pchild prev).time ≤ 14 * M * M * M := by
  unfold stepJoinChildLeftTop
  simp only [TimeM.time_bind, evalTable2DTop_time]
  calc
    _ ≤ (∑ _y : Fin M, ∑ _χ : Fin M, 6 * M) +
        ((∑ _x : Fin M, ∑ _χ : Fin M, 6 * M) + ∑ _x : Fin M, ∑ _y : Fin M, 2 * M) := by
      refine add_le_add (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun χ _ => ?_)
        (add_le_add (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun χ _ => ?_)
          (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_))
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs := sum_time_add_one_le (fun x' : Fin (M - 1 + 1) => seam χ ⟨x'.val, by omega⟩)
          (fun x' => hseam χ ⟨x'.val, by omega⟩)
        omega
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs := sum_time_add_one_le edgeLam hedge
        omega
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    _ = 14 * M * M * M := by simp; ring

/-- Exact return value of `stepJoinChildLeftTop` (matching Equations (1)–(2)). -/
lemma stepJoinChildLeftTop_ret (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepJoinChildLeftTop M hM dK seam edgeLam Pchild prev).ret x y =
      finsetInfTop Finset.univ fun χ : Fin M =>
        (finsetInfTop Finset.univ fun x' : Fin M => prev x' y + ((seam χ x').ret : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin (dK + 1) =>
          Pchild k' x χ + ((edgeLam k').ret : WithTop ℝ)) := by
  unfold stepJoinChildLeftTop
  set E1 := (evalTable2DTop (fun y χ =>
    minOverFinSuccTop (d := M - 1) fun x' => do
      let xFin : Fin M := ⟨x'.val, by omega⟩
      let w ← seam χ xFin
      TimeM.tick 1
      pure (prev xFin y + (w : WithTop ℝ))) M le_rfl).ret
  set E2 := (evalTable2DTop (fun x χ =>
    minOverFinSuccTop (d := dK) fun k' => do
      let w ← edgeLam k'
      TimeM.tick 1
      pure (Pchild k' x χ + (w : WithTop ℝ))) M le_rfl).ret
  have hE1 : ∀ χ : Fin M,
      E1 y χ = finsetInfTop Finset.univ fun x' : Fin M =>
        prev x' y + ((seam χ x').ret : WithTop ℝ) := by
    intro χ
    change (evalTable2DTop _ M le_rfl).ret y χ = _
    rw [evalTable2DTop_ret _ M le_rfl y y.isLt χ, minOverFinSuccTop_ret]
    apply le_antisymm
    · refine le_finsetInfTop fun x' _ => ?_
      have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
        (do let xFin : Fin M := ⟨j.val, by omega⟩
            let w ← seam χ xFin
            TimeM.tick 1
            pure (prev xFin y + (w : WithTop ℝ))).ret)
        (Finset.mem_univ (⟨x'.val, by omega⟩ : Fin (M - 1 + 1)))
      simpa [TimeM.ret_bind, TimeM.ret_pure] using hle
    · refine le_finsetInfTop fun j _ => ?_
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact finsetInfTop_le (a := (⟨j.val, by omega⟩ : Fin M)) (Finset.mem_univ _)
  have hE2 : ∀ χ : Fin M,
      E2 x χ = finsetInfTop Finset.univ fun k' : Fin (dK + 1) =>
        Pchild k' x χ + ((edgeLam k').ret : WithTop ℝ) := by
    intro χ
    change (evalTable2DTop _ M le_rfl).ret x χ = _
    rw [evalTable2DTop_ret _ M le_rfl x x.isLt χ, minOverFinSuccTop_ret]
    exact finsetInfTop_congr rfl fun k' _ => by simp
  simp only [TimeM.ret_bind]
  change (evalTable2DTop (fun x y =>
    minOverFinSuccTop (d := M - 1) fun χ => do
      let χFin : Fin M := ⟨χ.val, by omega⟩
      TimeM.tick 1
      pure (E1 y χFin + E2 x χFin)) M le_rfl).ret x y = _
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y, minOverFinSuccTop_ret]
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
      (do let χFin : Fin M := ⟨j.val, by omega⟩
          TimeM.tick 1
          pure (E1 y χFin + E2 x χFin)).ret)
      (Finset.mem_univ (⟨χ.val, by omega⟩ : Fin (M - 1 + 1)))
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hle
    rw [show (⟨χ.val, by omega⟩ : Fin M) = χ from Fin.ext rfl, hE1 χ, hE2 χ] at hle
    exact hle
  · refine le_finsetInfTop fun j _ => ?_
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    let χ : Fin M := ⟨j.val, by omega⟩
    rw [hE1 χ, hE2 χ]
    exact finsetInfTop_le (a := χ) (Finset.mem_univ _)

/-- Precomputed Equations (1)–(2) child-join operator attaching a child subtree `T_d` on the
**right** of `prev` in `O(M^3)` time. -/
noncomputable def stepJoinChildRightTop (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) := do
  let E1 ← evalTable2DTop (fun x χ =>
    minOverFinSuccTop (d := M - 1) fun y' => do
      let yFin : Fin M := ⟨y'.val, by omega⟩
      let w ← seam yFin χ
      TimeM.tick 1
      pure (prev x yFin + (w : WithTop ℝ))) M le_rfl
  let E2 ← evalTable2DTop (fun y χ =>
    minOverFinSuccTop (d := dK) fun k' => do
      let w ← edgeLam k'
      TimeM.tick 1
      pure (Pchild k' χ y + (w : WithTop ℝ))) M le_rfl
  evalTable2DTop (fun x y =>
    minOverFinSuccTop (d := M - 1) fun χ => do
      let χFin : Fin M := ⟨χ.val, by omega⟩
      TimeM.tick 1
      pure (E1 x χFin + E2 y χFin)) M le_rfl

/-- Time bound for `stepJoinChildRightTop`: `≤ 14 * M^3` when `dK + 1 ≤ M` and lookups take `≤ 4`.
-/
lemma stepJoinChildRightTop_time_le (M : ℕ) (hM : 0 < M) (dK : ℕ) (hdK : dK + 1 ≤ M)
    (seam : Fin M → Fin M → TimeM ℕ ℝ) (hseam : ∀ y' χ, (seam y' χ).time ≤ 4)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ) (hedge : ∀ k', (edgeLam k').time ≤ 4)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepJoinChildRightTop M hM dK seam edgeLam Pchild prev).time ≤ 14 * M * M * M := by
  unfold stepJoinChildRightTop
  simp only [TimeM.time_bind, evalTable2DTop_time]
  calc
    _ ≤ (∑ _x : Fin M, ∑ _χ : Fin M, 6 * M) +
        ((∑ _y : Fin M, ∑ _χ : Fin M, 6 * M) + ∑ _x : Fin M, ∑ _y : Fin M, 2 * M) := by
      refine add_le_add (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun χ _ => ?_)
        (add_le_add (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun χ _ => ?_)
          (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_))
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs := sum_time_add_one_le (fun y' : Fin (M - 1 + 1) => seam ⟨y'.val, by omega⟩ χ)
          (fun y' => hseam ⟨y'.val, by omega⟩ χ)
        omega
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hs := sum_time_add_one_le edgeLam hedge
        omega
      · rw [minOverFinSuccTop_time]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        omega
    _ = 14 * M * M * M := by simp; ring

/-- Exact return value of `stepJoinChildRightTop`. -/
lemma stepJoinChildRightTop_ret (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (seam : Fin M → Fin M → TimeM ℕ ℝ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepJoinChildRightTop M hM dK seam edgeLam Pchild prev).ret x y =
      finsetInfTop Finset.univ fun χ : Fin M =>
        (finsetInfTop Finset.univ fun y' : Fin M => prev x y' + ((seam y' χ).ret : WithTop ℝ)) +
        (finsetInfTop Finset.univ fun k' : Fin (dK + 1) =>
          Pchild k' χ y + ((edgeLam k').ret : WithTop ℝ)) := by
  unfold stepJoinChildRightTop
  set E1 := (evalTable2DTop (fun x χ =>
    minOverFinSuccTop (d := M - 1) fun y' => do
      let yFin : Fin M := ⟨y'.val, by omega⟩
      let w ← seam yFin χ
      TimeM.tick 1
      pure (prev x yFin + (w : WithTop ℝ))) M le_rfl).ret
  set E2 := (evalTable2DTop (fun y χ =>
    minOverFinSuccTop (d := dK) fun k' => do
      let w ← edgeLam k'
      TimeM.tick 1
      pure (Pchild k' χ y + (w : WithTop ℝ))) M le_rfl).ret
  have hE1 : ∀ χ : Fin M,
      E1 x χ = finsetInfTop Finset.univ fun y' : Fin M =>
        prev x y' + ((seam y' χ).ret : WithTop ℝ) := by
    intro χ
    change (evalTable2DTop _ M le_rfl).ret x χ = _
    rw [evalTable2DTop_ret _ M le_rfl x x.isLt χ, minOverFinSuccTop_ret]
    apply le_antisymm
    · refine le_finsetInfTop fun y' _ => ?_
      have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
        (do let yFin : Fin M := ⟨j.val, by omega⟩
            let w ← seam yFin χ
            TimeM.tick 1
            pure (prev x yFin + (w : WithTop ℝ))).ret)
        (Finset.mem_univ (⟨y'.val, by omega⟩ : Fin (M - 1 + 1)))
      simpa [TimeM.ret_bind, TimeM.ret_pure] using hle
    · refine le_finsetInfTop fun j _ => ?_
      simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact finsetInfTop_le (a := (⟨j.val, by omega⟩ : Fin M)) (Finset.mem_univ _)
  have hE2 : ∀ χ : Fin M,
      E2 y χ = finsetInfTop Finset.univ fun k' : Fin (dK + 1) =>
        Pchild k' χ y + ((edgeLam k').ret : WithTop ℝ) := by
    intro χ
    change (evalTable2DTop _ M le_rfl).ret y χ = _
    rw [evalTable2DTop_ret _ M le_rfl y y.isLt χ, minOverFinSuccTop_ret]
    exact finsetInfTop_congr rfl fun k' _ => by simp
  simp only [TimeM.ret_bind]
  change (evalTable2DTop (fun x y =>
    minOverFinSuccTop (d := M - 1) fun χ => do
      let χFin : Fin M := ⟨χ.val, by omega⟩
      TimeM.tick 1
      pure (E1 x χFin + E2 y χFin)) M le_rfl).ret x y = _
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y, minOverFinSuccTop_ret]
  apply le_antisymm
  · refine le_finsetInfTop fun χ _ => ?_
    have hle := finsetInfTop_le (f := fun j : Fin (M - 1 + 1) =>
      (do let χFin : Fin M := ⟨j.val, by omega⟩
          TimeM.tick 1
          pure (E1 x χFin + E2 y χFin)).ret)
      (Finset.mem_univ (⟨χ.val, by omega⟩ : Fin (M - 1 + 1)))
    simp only [TimeM.ret_bind, TimeM.ret_pure] at hle
    rw [show (⟨χ.val, by omega⟩ : Fin M) = χ from Fin.ext rfl, hE1 χ, hE2 χ] at hle
    exact hle
  · refine le_finsetInfTop fun j _ => ?_
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    let χ : Fin M := ⟨j.val, by omega⟩
    rw [hE1 χ, hE2 χ]
    exact finsetInfTop_le (a := χ) (Finset.mem_univ _)

/-- Attaches the first child subtree `T_c` to a child-free prefix `prev` (whose only valid boundary
entry is `(0, 0)`), inheriting both boundaries `(x, y)` directly from `T_c` in `O(M^3)` time. -/
noncomputable def stepFirstChildTop (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) : TimeM ℕ (Fin M → Fin M → WithTop ℝ) :=
  evalTable2DTop (fun x y => do
    let v ← minOverFinSuccTop (d := dK) fun k' => do
      let w ← edgeLam k'
      TimeM.tick 1
      pure (Pchild k' x y + (w : WithTop ℝ))
    TimeM.tick 1
    pure (prev ⟨0, hM⟩ ⟨0, hM⟩ + v)) M le_rfl

/-- Time bound for `stepFirstChildTop`: `≤ 7 * M^3` when `dK + 1 ≤ M` and lookups take `≤ 4`. -/
lemma stepFirstChildTop_time_le (M : ℕ) (hM : 0 < M) (dK : ℕ) (hdK : dK + 1 ≤ M)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ) (hedge : ∀ k', (edgeLam k').time ≤ 4)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) :
    (stepFirstChildTop M hM dK edgeLam Pchild prev).time ≤ 7 * M * M * M := by
  unfold stepFirstChildTop
  rw [evalTable2DTop_time]
  calc
    _ ≤ ∑ _x : Fin M, ∑ _y : Fin M, 7 * M := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        minOverFinSuccTop_time]
      have hs := sum_time_add_one_le edgeLam hedge
      omega
    _ = 7 * M * M * M := by simp; ring

/-- Exact return value of `stepFirstChildTop`. -/
lemma stepFirstChildTop_ret (M : ℕ) (hM : 0 < M) (dK : ℕ)
    (edgeLam : Fin (dK + 1) → TimeM ℕ ℝ)
    (Pchild : Fin (dK + 1) → Fin M → Fin M → WithTop ℝ)
    (prev : Fin M → Fin M → WithTop ℝ) (x y : Fin M) :
    (stepFirstChildTop M hM dK edgeLam Pchild prev).ret x y =
      prev ⟨0, hM⟩ ⟨0, hM⟩ +
        finsetInfTop Finset.univ fun k' : Fin (dK + 1) =>
          Pchild k' x y + ((edgeLam k').ret : WithTop ℝ) := by
  unfold stepFirstChildTop
  rw [evalTable2DTop_ret _ M le_rfl x x.isLt y]
  simp only [TimeM.ret_bind, TimeM.ret_pure, minOverFinSuccTop_ret]

end Papers.arxiv_2511_16812
