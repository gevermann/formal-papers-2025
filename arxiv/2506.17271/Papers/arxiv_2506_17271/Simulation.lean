module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lhomme, Nicolas Catusse, Nadia
   Brauner, "On the convergence of computational methods for the online bin stretching problem",
   arXiv:2506.17271, https://arxiv.org/abs/2506.17271. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17271.Defs

import Papers.arxiv_2506_17271.RepackingLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Construction for Upper Bound Game Convergence

This module formalizes the inductive construction of the simulated upper-bound-game strategy
`A^g`, its memory sequence `M_i`, and the per-bin load gap vector `δ_{i, j}` from the proof of
Theorem 2.1 of Lhomme, Catusse, and Brauner (arXiv:2506.17271), uniformly for any lower-bound-game
strategy `B : LBAlgorithm m`, using only standard Lean axioms.
-/

namespace Papers.arxiv_2506_17271

public section

noncomputable section

/-! ### Simulation state and core definitions -/

private def simChoice {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (memOrig : List ℕ)
    (delta : Fin m → ℤ) (y : ℕ) : Fin m :=
  let M := memOrig.map (· + 1)
  @dite (Fin m) (Real.sqrt g ≤ (y : ℝ) ∨ ∀ j : Fin m, 0 ≤ delta j) (Classical.propDecidable _)
    (fun _ => B M (y + 1))
    (fun h =>
      let negSet : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => delta j < 0)
      have hne : negSet.Nonempty := by
        rcases Classical.not_forall.mp (fun hall => h (Or.inr hall)) with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hj⟩⟩
      negSet.min' hne)

private def simStep {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (st : List ℕ × (Fin m → ℤ))
    (p : ℕ × Bool) : List ℕ × (Fin m → ℤ) :=
  let memOrig := st.1
  let delta := st.2
  let M := memOrig.map (· + 1)
  let y := p.1
  let o := p.2
  @dite (List ℕ × (Fin m → ℤ)) (Real.sqrt g ≤ (y : ℝ) ∨ ∀ j : Fin m, 0 ≤ delta j)
    (Classical.propDecidable _)
    (fun _ =>
      let j := B M (y + 1)
      (memOrig ++ [y], if o then delta else Function.update delta j (delta j - 1)))
    (fun h =>
      let negSet : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => delta j < 0)
      have hne : negSet.Nonempty := by
        rcases Classical.not_forall.mp (fun hall => h (Or.inr hall)) with ⟨j, hj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_not_ge hj⟩⟩
      let j := negSet.min' hne
      (memOrig, Function.update delta j (delta j + (y : ℤ) + (o.toNat : ℤ))))

private def simState {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) :
    List ℕ × (Fin m → ℤ) :=
  P.foldl (simStep g B) ([], fun _ => 0)

private lemma simState_append_singleton {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (p : ℕ × Bool) :
    simState g B (P ++ [p]) = simStep g B (simState g B P) p := by
  rw [simState, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- Sequence of original (unincremented) item classes from play `P` on which the simulated
strategy delegates to `B`. -/
def simMemoryOrig {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) : List ℕ :=
  (simState g B P).1

/-- Memory sequence of incremented item sizes `(y + 1)` fed to `B` during the simulation of
play `P`. -/
def simMemory {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) : List ℕ :=
  (simMemoryOrig g B P).map (· + 1)

/-- Per-bin integer load difference between the simulated upper-bound-game strategy and the
underlying lower-bound-game strategy `B` after play `P`. -/
def simDelta {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) : Fin m → ℤ :=
  (simState g B P).2

/-- Upper-bound-game strategy simulated from a lower-bound-game strategy `B` at granularity `g`:
delegates to `B` on large items (`y ≥ √g`) or when no gap is negative, and otherwise places small
items into the smallest-indexed bin with negative load gap. -/
def simulatedUBAlg {m : ℕ} (g : ℕ) (B : LBAlgorithm m) : UBAlgorithm m :=
  fun hist y => simChoice g B (simMemoryOrig g B hist) (simDelta g B hist) y

/-- Lower-bound-game strategy obtained from an online bin stretching algorithm `A` by dividing
integer item sizes by a real bin capacity `G`. -/
def scaledLBOfOnline {m : ℕ} (G : ℝ) (A : OnlineAlgorithm m) : LBAlgorithm m :=
  fun (hist : List ℕ) (x : ℕ) => A (hist.map (fun y : ℕ => (y : ℝ) / G)) ((x : ℝ) / G)

lemma simMemory_def {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) :
    simMemory g B P = (simMemoryOrig g B P).map (· + 1) := by
  rfl

lemma scaledLBOfOnline_def {m : ℕ} (G : ℝ) (A : OnlineAlgorithm m) :
    scaledLBOfOnline G A =
      fun (hist : List ℕ) (x : ℕ) => A (hist.map (fun y : ℕ => (y : ℝ) / G)) ((x : ℝ) / G) := by
  rfl

@[simp]
lemma scaledLBOfOnline_apply {m : ℕ} (G : ℝ) (A : OnlineAlgorithm m) (hist : List ℕ) (x : ℕ) :
    scaledLBOfOnline G A hist x = A (hist.map (fun y : ℕ => (y : ℝ) / G)) ((x : ℝ) / G) := by
  rfl

@[simp]
lemma simMemoryOrig_nil {m : ℕ} (g : ℕ) (B : LBAlgorithm m) :
    simMemoryOrig g B [] = [] := by
  rfl

@[simp]
lemma simMemory_nil {m : ℕ} (g : ℕ) (B : LBAlgorithm m) :
    simMemory g B [] = [] := by
  rfl

@[simp]
lemma simDelta_nil {m : ℕ} (g : ℕ) (B : LBAlgorithm m) :
    simDelta g B [] = fun _ => 0 := by
  rfl

lemma simMemoryOrig_append_singleton {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (p : ℕ × Bool) :
    simMemoryOrig g B (P ++ [p]) =
      @ite (List ℕ) (Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ j : Fin m, 0 ≤ simDelta g B P j)
        (Classical.propDecidable _)
        (simMemoryOrig g B P ++ [p.1])
        (simMemoryOrig g B P) := by
  rw [simMemoryOrig, simState_append_singleton, simStep]
  dsimp only [simMemoryOrig, simDelta]
  by_cases h : Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ j : Fin m, 0 ≤ (simState g B P).2 j
  · simp only [h, ↓reduceDIte, ↓reduceIte]
  · simp only [h, ↓reduceDIte, ↓reduceIte]

lemma simMemory_append_singleton {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (p : ℕ × Bool) :
    simMemory g B (P ++ [p]) =
      @ite (List ℕ) (Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ j : Fin m, 0 ≤ simDelta g B P j)
        (Classical.propDecidable _)
        (simMemory g B P ++ [p.1 + 1])
        (simMemory g B P) := by
  rw [simMemory, simMemoryOrig_append_singleton]
  split_ifs
  · simp [simMemory]
  · rfl

lemma simDelta_append_singleton {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (p : ℕ × Bool) :
    simDelta g B (P ++ [p]) =
      let j := simulatedUBAlg g B P p.1
      @ite (Fin m → ℤ) (Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ k : Fin m, 0 ≤ simDelta g B P k)
        (Classical.propDecidable _)
        (if p.2 then simDelta g B P
          else Function.update (simDelta g B P) j (simDelta g B P j - 1))
        (Function.update (simDelta g B P) j
          (simDelta g B P j + (p.1 : ℤ) + (p.2.toNat : ℤ))) := by
  rw [simDelta, simState_append_singleton, simStep]
  dsimp only [simulatedUBAlg, simChoice, simMemoryOrig, simDelta]
  by_cases h : Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ k : Fin m, 0 ≤ (simState g B P).2 k
  · simp only [h, ↓reduceDIte, ↓reduceIte]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rfl

private lemma simulatedUBAlg_of_delegate {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (y : ℕ)
    (h : Real.sqrt g ≤ (y : ℝ) ∨ ∀ j : Fin m, 0 ≤ simDelta g B P j) :
    simulatedUBAlg g B P y = B (simMemory g B P) (y + 1) := by
  simp [simulatedUBAlg, simChoice, simMemory, h]

private lemma simulatedUBAlg_delta_neg {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (y : ℕ)
    (h : ¬ (Real.sqrt g ≤ (y : ℝ) ∨ ∀ j : Fin m, 0 ≤ simDelta g B P j)) :
    simDelta g B P (simulatedUBAlg g B P y) < 0 := by
  have hmem :
      simulatedUBAlg g B P y ∈
        Finset.univ.filter (fun j : Fin m => simDelta g B P j < 0) := by
    simp only [simulatedUBAlg, simChoice, dite_eq_right h]
    exact Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

/-! ### Core invariants and load-gap bounds -/

/-- Exact load-difference invariant: in every bin `j`, `simDelta` equals the simulated
upper-bound-game bin load minus the lower-bound-game bin load on the memory sequence. -/
theorem simDelta_eq_sub {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) (j : Fin m) :
    (runUBLoads (simulatedUBAlg g B) P j : ℤ) - (runLBLoads B (simMemory g B P) j : ℤ) =
      simDelta g B P j := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P p ih =>
    rw [runUBLoads_append_singleton, simMemory_append_singleton, simDelta_append_singleton]
    by_cases h : Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ k : Fin m, 0 ≤ simDelta g B P k
    · simp only [h, ↓reduceIte]
      have hj : simulatedUBAlg g B P p.1 = B (simMemory g B P) (p.1 + 1) :=
        simulatedUBAlg_of_delegate g B P p.1 h
      rw [runLBLoads_append_singleton, ← hj]
      by_cases hjeq : j = simulatedUBAlg g B P p.1
      · subst hjeq
        simp only [Function.update_self]
        cases hp : p.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero,
            Function.update_self]
          push_cast
          linarith
        · simp only [↓reduceIte, Bool.toNat_true]
          push_cast
          linarith
      · simp only [Function.update_of_ne hjeq]
        cases hp : p.2
        · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hjeq]
          exact ih
        · simp only [↓reduceIte]
          exact ih
    · simp only [h, ↓reduceIte]
      by_cases hjeq : j = simulatedUBAlg g B P p.1
      · subst hjeq
        simp only [Function.update_self]
        push_cast
        linarith
      · simp only [Function.update_of_ne hjeq]
        exact ih

/-- The unincremented memory sequence is a sublist of the incoming item classes of `P`. -/
theorem simMemoryOrig_sublist {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) :
    List.Sublist (simMemoryOrig g B P) (P.map Prod.fst) := by
  induction P using List.reverseRecOn with
  | nil => simp
  | append_singleton P p ih =>
    rw [simMemoryOrig_append_singleton, List.map_append, List.map_singleton]
    split_ifs
    · exact ih.append (List.Sublist.refl [p.1])
    · exact ih.trans (List.sublist_append_left _ _)

/-- Upper bound on the per-bin load gap: `simDelta g B P j ≤ √g` for every play `P` and
bin `j`. -/
theorem simDelta_le_sqrt {m : ℕ} (g : ℕ) (B : LBAlgorithm m) (P : List (ℕ × Bool)) (j : Fin m) :
    (simDelta g B P j : ℝ) ≤ Real.sqrt g := by
  induction P using List.reverseRecOn with
  | nil =>
    simp [Real.sqrt_nonneg]
  | append_singleton P p ih =>
    rw [simDelta_append_singleton]
    by_cases h : Real.sqrt g ≤ (p.1 : ℝ) ∨ ∀ k : Fin m, 0 ≤ simDelta g B P k
    · simp only [h, ↓reduceIte]
      cases ho : p.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hjeq : j = simulatedUBAlg g B P p.1
        · subst hjeq
          simp only [Function.update_self]
          push_cast
          linarith
        · simp only [Function.update_of_ne hjeq]
          exact ih
      · simp only [↓reduceIte]
        exact ih
    · simp only [h, ↓reduceIte]
      by_cases hjeq : j = simulatedUBAlg g B P p.1
      · subst hjeq
        simp only [Function.update_self]
        have hy_lt : (p.1 : ℝ) < Real.sqrt g :=
          lt_of_not_ge fun hge => h (Or.inl hge)
        have hneg : simDelta g B P (simulatedUBAlg g B P p.1) < 0 :=
          simulatedUBAlg_delta_neg g B P p.1 h
        have hle_neg1 : simDelta g B P (simulatedUBAlg g B P p.1) ≤ -1 := by omega
        have ho_le : (p.2.toNat : ℤ) ≤ 1 := by cases p.2 <;> decide
        have hstep :
            simDelta g B P (simulatedUBAlg g B P p.1) + (p.1 : ℤ) + (p.2.toNat : ℤ) ≤
              (p.1 : ℤ) := by omega
        have hstepR :
            ((simDelta g B P (simulatedUBAlg g B P p.1) + (p.1 : ℤ) +
              (p.2.toNat : ℤ) : ℤ) : ℝ) ≤ (p.1 : ℝ) := by
          exact_mod_cast hstep
        exact hstepR.trans hy_lt.le
      · simp only [Function.update_of_ne hjeq]
        exact ih

private def largeCount (g : ℕ) (P : List (ℕ × Bool)) : ℕ :=
  (P.filter (fun p => @decide (Real.sqrt g ≤ (p.1 : ℝ)) (Classical.propDecidable _))).length

private lemma largeCount_nil (g : ℕ) : largeCount g [] = 0 := by
  rfl

private lemma largeCount_append_singleton (g : ℕ) (P : List (ℕ × Bool)) (p : ℕ × Bool) :
    largeCount g (P ++ [p]) =
      largeCount g P + @ite ℕ (Real.sqrt g ≤ (p.1 : ℝ)) (Classical.propDecidable _) 1 0 := by
  by_cases h : Real.sqrt g ≤ (p.1 : ℝ) <;> simp [largeCount, h]

private lemma neg_largeCount_sub_one_le_simDelta {m : ℕ} (g : ℕ) (B : LBAlgorithm m)
    (P : List (ℕ × Bool)) (j : Fin m) :
    -(largeCount g P : ℤ) - 1 ≤ simDelta g B P j := by
  induction P using List.reverseRecOn with
  | nil =>
    simp [largeCount_nil]
  | append_singleton P p ih =>
    rw [simDelta_append_singleton, largeCount_append_singleton]
    by_cases hlarge : Real.sqrt g ≤ (p.1 : ℝ)
    · simp only [hlarge, true_or, ↓reduceIte]
      cases ho : p.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hjeq : j = simulatedUBAlg g B P p.1
        · subst hjeq
          simp only [Function.update_self]
          omega
        · simp only [Function.update_of_ne hjeq]
          omega
      · simp only [↓reduceIte]
        omega
    · simp only [hlarge, false_or, ↓reduceIte, add_zero]
      by_cases hall : ∀ k : Fin m, 0 ≤ simDelta g B P k
      · simp only [hall, implies_true, ↓reduceIte]
        have hnn : 0 ≤ simDelta g B P j := hall j
        cases ho : p.2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hjeq : j = simulatedUBAlg g B P p.1
          · subst hjeq
            simp only [Function.update_self]
            omega
          · simp only [Function.update_of_ne hjeq]
            omega
        · simp only [↓reduceIte]
          omega
      · simp only [hall, ↓reduceIte]
        by_cases hjeq : j = simulatedUBAlg g B P p.1
        · subst hjeq
          simp only [Function.update_self]
          omega
        · simp only [Function.update_of_ne hjeq]
          exact ih

private lemma largeCount_mul_sqrt_le_sum (g : ℕ) (P : List (ℕ × Bool)) :
    (largeCount g P : ℝ) * Real.sqrt g ≤ (((P.map (fun p => p.1 + p.2.toNat)).sum : ℕ) : ℝ) := by
  induction P using List.reverseRecOn with
  | nil => simp [largeCount_nil]
  | append_singleton P p ih =>
    rw [largeCount_append_singleton, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    simp only [Nat.cast_add]
    split_ifs with h
    · simp only [Nat.cast_one]
      have ho : (0 : ℝ) ≤ (p.2.toNat : ℝ) := Nat.cast_nonneg _
      linarith
    · simp only [Nat.cast_zero]
      have hp : (0 : ℝ) ≤ (p.1 : ℝ) + (p.2.toNat : ℝ) := by positivity
      linarith

private lemma largeCount_le_floor {m g : ℕ} (hm : 0 < m) (hg : 0 < g)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) :
    largeCount g P ≤ ⌊(m : ℝ) * Real.sqrt g⌋₊ := by
  have hgR : (0 : ℝ) < g := Nat.cast_pos.mpr hg
  have hsq_pos : 0 < Real.sqrt g := Real.sqrt_pos.mpr hgR
  have hsum_lt_nat : (P.map (fun p => p.1 + p.2.toNat)).sum < m * g := by
    have hle := hP.sum_le
    have hpos : 0 < m * g := Nat.mul_pos hm hg
    omega
  have hsum_lt : (((P.map (fun p => p.1 + p.2.toNat)).sum : ℕ) : ℝ) < (m : ℝ) * (g : ℝ) := by
    exact_mod_cast hsum_lt_nat
  have hmul_lt : (largeCount g P : ℝ) * Real.sqrt g < ((m : ℝ) * Real.sqrt g) * Real.sqrt g := by
    have hsq2 : Real.sqrt (g : ℝ) * Real.sqrt (g : ℝ) = (g : ℝ) := Real.mul_self_sqrt hgR.le
    calc (largeCount g P : ℝ) * Real.sqrt g
        ≤ (((P.map (fun p => p.1 + p.2.toNat)).sum : ℕ) : ℝ) := largeCount_mul_sqrt_le_sum g P
      _ < (m : ℝ) * (g : ℝ) := hsum_lt
      _ = ((m : ℝ) * Real.sqrt g) * Real.sqrt g := by rw [mul_assoc, hsq2]
  have hlt : (largeCount g P : ℝ) < (m : ℝ) * Real.sqrt g :=
    lt_of_mul_lt_mul_right hmul_lt hsq_pos.le
  exact Nat.le_floor hlt.le

/-- Integer lower bound on the per-bin load gap in any valid upper-bound-game play. -/
theorem neg_floor_sub_one_le_simDelta {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) (j : Fin m) :
    -((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) ≤ simDelta g B P j := by
  have hlc : largeCount g P ≤ ⌊(m : ℝ) * Real.sqrt g⌋₊ := largeCount_le_floor hm hg hP
  have hlow := neg_largeCount_sub_one_le_simDelta g B P j
  omega

/-- Two-sided real load-gap invariant for every bin in a valid upper-bound-game play:
`-m √g - 1 ≤ simDelta g B P j ≤ √g`. -/
theorem simDelta_bounds {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) (j : Fin m) :
    -(m : ℝ) * Real.sqrt g - 1 ≤ (simDelta g B P j : ℝ) ∧
      (simDelta g B P j : ℝ) ≤ Real.sqrt g := by
  refine ⟨?_, simDelta_le_sqrt g B P j⟩
  have hlowZ := neg_floor_sub_one_le_simDelta hm hg B hP j
  have hlowR : -((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℝ) + 1) ≤ (simDelta g B P j : ℝ) := by
    exact_mod_cast hlowZ
  have hfl : (⌊(m : ℝ) * Real.sqrt g⌋₊ : ℝ) ≤ (m : ℝ) * Real.sqrt g :=
    Nat.floor_le (by positivity)
  linarith

/-! ### Well-definedness of the simulated memory sequence -/

private lemma list_map_add_one_sum (L : List ℕ) :
    (L.map (· + 1)).sum = L.length + L.sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

/-- Total incremented memory size is strictly bounded by `m * (g + ⌊m √g⌋ + 1)` on every valid
upper-bound-game play. -/
theorem simMemory_sum_lt {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) :
    (simMemoryOrig g B P).length + (simMemoryOrig g B P).sum <
      m * (g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1) := by
  have hsum_mem :
      (simMemoryOrig g B P).length + (simMemoryOrig g B P).sum =
        ∑ j : Fin m, runLBLoads B (simMemory g B P) j := by
    rw [sum_runLBLoads, simMemory_def, list_map_add_one_sum]
  rw [hsum_mem]
  have hbound_bin :
      ∀ j : Fin m,
        (runLBLoads B (simMemory g B P) j : ℤ) ≤
          (runUBLoads (simulatedUBAlg g B) P j : ℤ) + ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) := by
    intro j
    have heq := simDelta_eq_sub g B P j
    have hlow := neg_floor_sub_one_le_simDelta hm hg B hP j
    linarith
  have hsumZ :
      (∑ j : Fin m, (runLBLoads B (simMemory g B P) j : ℤ)) ≤
        (∑ j : Fin m, (runUBLoads (simulatedUBAlg g B) P j : ℤ)) +
          (m : ℤ) * ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) := by
    calc ∑ j : Fin m, (runLBLoads B (simMemory g B P) j : ℤ)
        ≤ ∑ j : Fin m, ((runUBLoads (simulatedUBAlg g B) P j : ℤ) +
            ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1)) :=
          Finset.sum_le_sum fun j _ => hbound_bin j
      _ = (∑ j : Fin m, (runUBLoads (simulatedUBAlg g B) P j : ℤ)) +
            ∑ _j : Fin m, ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) :=
          Finset.sum_add_distrib
      _ = (∑ j : Fin m, (runUBLoads (simulatedUBAlg g B) P j : ℤ)) +
            (m : ℤ) * ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) := by
          simp
  have hub_lt_nat : ∑ j : Fin m, runUBLoads (simulatedUBAlg g B) P j < m * g := by
    rw [sum_runUBLoads]
    have hle := hP.sum_le
    have hpos : 0 < m * g := Nat.mul_pos hm hg
    omega
  have hub_ltZ :
      (∑ j : Fin m, (runUBLoads (simulatedUBAlg g B) P j : ℤ)) < (m : ℤ) * (g : ℤ) := by
    have : ((∑ j : Fin m, runUBLoads (simulatedUBAlg g B) P j : ℕ) : ℤ) < ((m * g : ℕ) : ℤ) :=
      Nat.cast_lt.mpr hub_lt_nat
    simpa [Nat.cast_sum] using this
  have htotZ :
      ((∑ j : Fin m, runLBLoads B (simMemory g B P) j : ℕ) : ℤ) <
        ((m * (g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1) : ℕ) : ℤ) := by
    have hcast_lhs :
        ((∑ j : Fin m, runLBLoads B (simMemory g B P) j : ℕ) : ℤ) =
          ∑ j : Fin m, (runLBLoads B (simMemory g B P) j : ℤ) := by
      simp [Nat.cast_sum]
    have hcast_rhs :
        ((m * (g + ⌊(m : ℝ) * Real.sqrt g⌋₊ + 1) : ℕ) : ℤ) =
          (m : ℤ) * (g : ℤ) + (m : ℤ) * ((⌊(m : ℝ) * Real.sqrt g⌋₊ : ℤ) + 1) := by
      push_cast
      ring
    rw [hcast_lhs, hcast_rhs]
    linarith
  exact_mod_cast htotZ

/-- Scaling the simulated memory sequence by `scaledGranularity m g` yields a valid unit-bin
online bin stretching input. -/
theorem simMemory_validInput {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) :
    ValidInput m ((simMemory g B P).map (fun x : ℕ => (x : ℝ) / scaledGranularity m g)) := by
  have hg'_pos : 0 < scaledGranularity m g := scaledGranularity_pos (m := m) hg
  rw [validInput_def]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_map.mp hx with ⟨y, _, rfl⟩
    positivity
  · have hfit : FitsInBins m (g - 1) (simMemoryOrig g B P) :=
      hP.fits.sublist_nat (simMemoryOrig_sublist g B P)
    have hpack :
        FitsInBins m (scaledGranularity m g)
          ((simMemoryOrig g B P).map (fun y : ℕ => (y : ℝ) + 1)) :=
      repacking_to_scaledGranularity hm hg (simMemoryOrig g B P) hfit
        (simMemory_sum_lt hm hg B hP)
    have hdiv := hpack.div_pos hg'_pos
    rw [div_self hg'_pos.ne', List.map_map] at hdiv
    have hmap :
        ((simMemory g B P).map (fun x : ℕ => (x : ℝ) / scaledGranularity m g)) =
          (simMemoryOrig g B P).map
            ((· / scaledGranularity m g) ∘ fun y : ℕ => (y : ℝ) + 1) := by
      rw [simMemory_def, List.map_map]
      refine List.map_congr_left fun y _ => ?_
      simp
    rw [hmap]
    exact hdiv

/-- For any integer capacity `G ≥ scaledGranularity m g`, the simulated memory sequence is a valid
input for the lower bound game at granularity `G`. -/
theorem simMemory_validLBInput {m g G : ℕ} (hm : 0 < m) (hg : 0 < g)
    (hG : scaledGranularity m g ≤ (G : ℝ)) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) :
    ValidLBInput m G (simMemory g B P) := by
  have hfit : FitsInBins m (g - 1) (simMemoryOrig g B P) :=
    hP.fits.sublist_nat (simMemoryOrig_sublist g B P)
  have hg_le_G : g ≤ G := by
    have hreal : (g : ℝ) ≤ (G : ℝ) := (nat_le_scaledGranularity (m := m) hg).trans hG
    exact_mod_cast hreal
  rw [validLBInput_def]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [simMemory_def] at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hy_in : y ∈ P.map Prod.fst := (simMemoryOrig_sublist g B P).subset hy
    rcases List.mem_map.mp hy_in with ⟨p, hp, rfl⟩
    have hp_le : p.1 ≤ g - 1 := hP.fst_le hp
    omega
  · rw [simMemory_def]
    exact repacking_to_nat_bins hm hg hG (simMemoryOrig g B P) hfit
      (simMemory_sum_lt hm hg B hP)

/-! ### Load comparison and scaled online strategy -/

/-- Upper bound on the integer score of the simulated upper-bound-game strategy in terms of the
lower-bound-game makespan of `B` on `simMemory g B P`. -/
theorem ubPlayScoreNat_simulated_le {m g : ℕ} (hm : 0 < m) (hg : 0 < g) (B : LBAlgorithm m)
    {P : List (ℕ × Bool)} (hP : ValidUBPlay m g P) :
    (ubPlayScoreNat (simulatedUBAlg g B) P : ℝ) ≤
      (lbMakespanNat B (simMemory g B P) : ℝ) + (m : ℝ) * Real.sqrt g + 2 := by
  rw [ubPlayScoreNat_def]
  rcases exists_eq_maxLoadNat hm (runUBLoads (simulatedUBAlg g B) P) with ⟨j, hj⟩
  have hdelta_le : (simDelta g B P j : ℝ) ≤ Real.sqrt g := (simDelta_bounds hm hg B hP j).2
  have hsubR :
      (runUBLoads (simulatedUBAlg g B) P j : ℝ) - (runLBLoads B (simMemory g B P) j : ℝ) =
        (simDelta g B P j : ℝ) := by
    exact_mod_cast simDelta_eq_sub g B P j
  have hlb_le :
      (runLBLoads B (simMemory g B P) j : ℝ) ≤ (lbMakespanNat B (simMemory g B P) : ℝ) := by
    rw [lbMakespanNat_def]
    exact Nat.cast_le.mpr (le_maxLoadNat _ j)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsq_nonneg : 0 ≤ Real.sqrt g := Real.sqrt_nonneg _
  have hsq_le : Real.sqrt g ≤ (m : ℝ) * Real.sqrt g := by nlinarith
  have hmax :
      (maxLoadNat (runUBLoads (simulatedUBAlg g B) P) : ℝ) =
        (runUBLoads (simulatedUBAlg g B) P j : ℝ) := by
    rw [← hj]
  push_cast
  linarith

/-- Running an online algorithm `A` on the `1 / G`-scaled item sequence produces `1 / G` times
the integer bin loads of `scaledLBOfOnline G A`. -/
theorem runOnlineLoads_scaledLBOfOnline {m : ℕ} (G : ℝ) (A : OnlineAlgorithm m)
    (M : List ℕ) (b : Fin m) :
    runOnlineLoads A (M.map (fun y : ℕ => (y : ℝ) / G)) b =
      (runLBLoads (scaledLBOfOnline G A) M b : ℝ) / G := by
  induction M using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.map_append, List.map_singleton, runOnlineLoads_append_singleton,
      runLBLoads_append_singleton, scaledLBOfOnline_apply]
    by_cases hb : b = A (l.map (fun y : ℕ => (y : ℝ) / G)) ((x : ℝ) / G)
    · subst hb
      simp only [Function.update_self, Nat.cast_add, add_div]
      rw [ih]
    · simp only [Function.update_of_ne hb]
      exact ih

/-- Integer makespan of `scaledLBOfOnline G A` on a sequence `M` whose `1 / G`-rescaling is a
valid unit-bin input is at most `stretchingFactor A * G`. -/
theorem lbMakespanNat_scaledLBOfOnline_le {m : ℕ} (hm : 0 < m) {G : ℝ} (hG : 0 < G)
    (A : OnlineAlgorithm m) {M : List ℕ}
    (hM : ValidInput m (M.map (fun y : ℕ => (y : ℝ) / G))) :
    (lbMakespanNat (scaledLBOfOnline G A) M : ℝ) ≤ stretchingFactor A * G := by
  rw [lbMakespanNat_def]
  rcases exists_eq_maxLoadNat hm (runLBLoads (scaledLBOfOnline G A) M) with ⟨b, hb⟩
  rw [← hb]
  have hdiv :
      (runLBLoads (scaledLBOfOnline G A) M b : ℝ) / G ≤ stretchingFactor A := by
    rw [← runOnlineLoads_scaledLBOfOnline G A M b]
    calc runOnlineLoads A (M.map (fun y : ℕ => (y : ℝ) / G)) b
        ≤ onlineMakespan A (M.map (fun y : ℕ => (y : ℝ) / G)) := by
          rw [onlineMakespan_def]
          exact le_maxLoad _ b
      _ ≤ stretchingFactor A := onlineMakespan_le_stretchingFactor A hM
  exact (div_le_iff₀ hG).mp hdiv

end

end

end Papers.arxiv_2506_17271
