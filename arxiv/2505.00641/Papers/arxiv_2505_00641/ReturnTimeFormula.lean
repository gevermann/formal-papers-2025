module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nan An, "Expected First Return Times for
   Random Walks on Bounded Grids", arXiv:2505.00641 (main.tex, 2025-05-02),
   https://arxiv.org/abs/2505.00641. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author or copyright holder is implied. See README.md. -/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Papers.arxiv_2505_00641.WaitingRoom

/-!
# General Expected First Return Time Formula via the Waiting Room Construction

This module formalizes Section 1 (`main.tex`, lines 34–51) and the main theorem of Section 2
(`main.tex`, lines 228–264) of Nan An, *"Expected First Return Times for Random Walks on Bounded
Grids"* (`arXiv:2505.00641`, `main.tex`):

1. **First-return probabilities and expected first return time**: using the canonical Markov
   chain path law `ProbabilityTheory.Kernel.pathLaw` and hitting time `hittingAfter`, we define
   the probability `firstReturnProb U o k` of returning to `o` for the first time at step `k`
   and the expected first return time `expectedFirstReturnTime U o := ∑' k, (k : ℝ) * p_k`,
   proving `p_0 = 0`, `p_1 = U o o`, and `p_{k+2} = (s ᵥ* Q^k) ⬝ᵥ s'`.
2. **Bridge to `ProbabilityTheory.Kernel.meanReturnTime`**: whenever `Matrix.perronRoot Q < 1`,
   the first-return distribution sums to `1`, the first return time is almost surely finite, and
   `ENNReal.ofReal (expectedFirstReturnTime U o)` coincides with the canonical
   `(transitionKernelOfMatrix (fun x y ↦ U x y)).meanReturnTime o`.
3. **Repaired main return-time formula**: letting `N = (1 - Q)⁻¹`, we prove
   `expectedFirstReturnTime U o = 1 + (s ᵥ* N ^ 2) ⬝ᵥ s' = 1 + (s ᵥ* N) ⬝ᵥ (s' ᵥ* Nᵀ)`,
   decompose `1 = U o o + (s ᵥ* N) ⬝ᵥ s'` to explain the missing initial-step term `1 - U o o`
   in `main.tex` line 239, and derive the invariant-measure formula
   `expectedFirstReturnTime U o = (∑ w, μ w) / μ o` (specializing to `Fintype.card V` when `U` is
   symmetric).

## Main declarations

* `isStochasticMatrix_of_mem_rowStochastic`, `firstReturnProb`, `expectedFirstReturnTime`.
* `firstReturnProb_zero`, `firstReturnProb_one`, `firstReturnProb_add_two_eq_quadratic`,
  `firstReturnProb_add_two_eq_waitingRoomMatrix`.
* `outRow_vecMul_inv_one_sub_dot_inCol`, `tsum_firstReturnProb_eq_one_of_perronRoot_lt_one`,
  `ofReal_expectedFirstReturnTime_eq_meanReturnTime`,
  `expectedFirstReturnTime_eq_toReal_meanReturnTime`.
* `expectedFirstReturnTime_eq_one_add_quad`,
  `expectedFirstReturnTime_eq_one_add_quad_transpose`,
  `expectedFirstReturnTime_eq_diag_add_series_add_quad`,
  `expectedFirstReturnTime_eq_sum_div_of_vecMul_eq`,
  `expectedFirstReturnTime_eq_card_of_transpose_eq`.

## Source correspondence

* `main.tex`, Section 1, Problem Setup and Expected Return Time
  Definition (lines 34–51): `firstReturnProb`, `expectedFirstReturnTime`,
  `ofReal_expectedFirstReturnTime_eq_meanReturnTime`.
* `main.tex`, Section 2, Main Return-Time Theorem (lines 228–264, repaired):
  `expectedFirstReturnTime_eq_one_add_quad`,
  `expectedFirstReturnTime_eq_one_add_quad_transpose`,
  `expectedFirstReturnTime_eq_diag_add_series_add_quad`.
* `main.tex`, Section 3, Proof Method via Left-Invariant Vectors (lines 288–300):
  `expectedFirstReturnTime_eq_sum_div_of_vecMul_eq`,
  `expectedFirstReturnTime_eq_card_of_transpose_eq`.

## Formalization Notes

* In `main.tex`, line 239 (derived from line 246: `E = U_{o,o} + ∑_{k=1}^∞ k (s^k)_l`), the
  first step from `o` into `V \ {o}` before the `k` steps in the waiting-room chain was omitted,
  yielding `U_{o,o} + s N^2 (s')^T` instead of `U_{o,o} + ∑_{k=1}^∞ (k + 1) (s^k)_l =
  1 + s N^2 (s')^T` (the difference is `s N (s')^T = 1 - U_{o,o}`). Both the exact identity
  `expectedFirstReturnTime_eq_one_add_quad` and the decomposition
  `expectedFirstReturnTime_eq_diag_add_series_add_quad` are formalized here.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2505_00641

/-! ### 1. First-Return Probabilities and Path-Cylinder Expansion -/

section FirstReturnDef

private lemma sum_compl_eq_sub_self {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℝ) (o : V) :
    ∑ w : {v : V // v ≠ o}, f w.1 = (∑ v : V, f v) - f o := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun v : V ↦ v = o) (f := f)).symm
  have hsing : Finset.univ.filter (fun v : V ↦ v = o) = {o} := by ext v; simp
  rw [hsing, Finset.sum_singleton] at hsplit
  have hcomp : ∑ v ∈ Finset.univ.filter (fun v : V ↦ v ≠ o), f v =
      ∑ w : {v : V // v ≠ o}, f w.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun v : V ↦ v ≠ o) (fun v ↦ by simp)]
  linarith

/-- Any matrix `U ∈ Matrix.rowStochastic ℝ V` defines a
`ProbabilityTheory.Kernel.IsStochasticMatrix` entry function `(fun x y ↦ U x y)`. -/
theorem isStochasticMatrix_of_mem_rowStochastic {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (fun x y ↦ U x y) := by
  refine ⟨fun u v ↦ Matrix.nonneg_of_mem_rowStochastic hU,
    fun u ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
  rw [tsum_fintype]
  exact Matrix.sum_row_of_mem_rowStochastic hU u

/-- Probability `p_k` that the discrete-time Markov chain with transition matrix `U` started at
`o` returns to `o` for the first time at step `k`. -/
noncomputable def firstReturnProb {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) (k : ℕ) : ℝ :=
  (ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o).real
    {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {o} 1 ω = WithTop.some k}

/-- Definitional equality for `firstReturnProb`. -/
theorem firstReturnProb_def {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) (k : ℕ) :
    firstReturnProb U o k =
      (ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o).real
        {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {o} 1 ω = WithTop.some k} :=
  rfl

/-- Every first-return probability is nonnegative. -/
theorem firstReturnProb_nonneg {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) (k : ℕ) :
    0 ≤ firstReturnProb U o k := by
  rw [firstReturnProb_def]
  exact ENNReal.toReal_nonneg

/-- The probability of first return at step `0` is `0` (`hittingAfter ... 1 ≥ 1`). -/
@[simp]
theorem firstReturnProb_zero {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) :
    firstReturnProb U o 0 = 0 := by
  have hempty :
      {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {o} 1 ω = WithTop.some 0} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h0
    have hle : hittingAfter (fun n ω ↦ ω n) {o} 1 ω ≤ WithTop.some 0 := le_of_eq h0
    rw [hittingAfter_le_iff (i := 0)] at hle
    rcases hle with ⟨j, ⟨hj1, hj0⟩, -⟩
    omega
  rw [firstReturnProb_def, hempty, MeasureTheory.measureReal_def, measure_empty,
    ENNReal.toReal_zero]

/-- For a row-stochastic matrix `U`, the probability of first return to `o` at step `1` equals the
diagonal transition probability `U o o`. -/
@[simp]
theorem firstReturnProb_one {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V) (o : V) :
    firstReturnProb U o 1 = U o o := by
  classical
  have hP := isStochasticMatrix_of_mem_rowStochastic hU
  let _ := ProbabilityTheory.Kernel.isProbabilityMeasure_pathLaw hP o
  have h0_null :
      (ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o) {ω : ℕ → V | ω 0 ≠ o} = 0 := by
    have hcomp : {ω : ℕ → V | ω 0 ≠ o} = {ω : ℕ → V | ω 0 = o}ᶜ := rfl
    have hmeas : MeasurableSet {ω : ℕ → V | ω 0 = o} :=
      (measurableSet_singleton o).preimage (measurable_pi_apply 0)
    rw [hcomp, prob_compl_eq_zero_iff hmeas,
      ProbabilityTheory.Kernel.pathLaw_apply_coord_zero hP o o]
    simp
  have hev_eq :
      {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {o} 1 ω = WithTop.some 1} =ᵐ[
        ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o]
      {ω : ℕ → V | ∀ i : Fin 2, ω i.1 = (![o, o] : Fin 2 → V) i} := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0_null
    by_contra hω0
    simp only [mem_ofPred_eq, not_not] at hω0
    apply hω
    simp only [mem_ofPred_eq, Fin.forall_fin_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hω0, true_and]
    constructor
    · intro h1
      have hle : hittingAfter (fun n ω ↦ ω n) {o} 1 ω ≤ WithTop.some 1 := le_of_eq h1
      rw [hittingAfter_le_iff (i := 1)] at hle
      rcases hle with ⟨j, ⟨hj1, hjle1⟩, hjo⟩
      have hj : j = 1 := by omega
      subst hj
      exact mem_singleton_iff.mp hjo
    · intro hω1
      apply le_antisymm
      · rw [hittingAfter_le_iff (i := 1)]
        exact ⟨1, ⟨le_rfl, le_rfl⟩, mem_singleton_iff.mpr hω1⟩
      · exact le_hittingAfter (u := fun n ω ↦ ω n) (s := {o}) (n := 1) ω
  rw [firstReturnProb_def, MeasureTheory.measureReal_def, measure_congr hev_eq,
    ← MeasureTheory.measureReal_def,
    ProbabilityTheory.Kernel.pathLaw_real_cylinder_eq_prod hP 1 o ![o, o]]
  simp

private def transientPathExtend {V : Type*} (o : V) {k : ℕ}
    (w : Fin (k + 1) → {x : V // x ≠ o}) : Fin (k + 3) → V :=
  fun i ↦
    if h0 : i.1 = 0 then o
    else if hk : i.1 = k + 2 then o
    else (w ⟨i.1 - 1, by omega⟩).1

private lemma transientPathExtend_zero {V : Type*} (o : V) {k : ℕ}
    (w : Fin (k + 1) → {x : V // x ≠ o}) :
    transientPathExtend o w 0 = o := by
  simp [transientPathExtend]

private lemma transientPathExtend_last {V : Type*} (o : V) {k : ℕ}
    (w : Fin (k + 1) → {x : V // x ≠ o}) :
    transientPathExtend o w ⟨k + 2, by omega⟩ = o := by
  simp [transientPathExtend]

private lemma transientPathExtend_mid {V : Type*} (o : V) {k : ℕ}
    (w : Fin (k + 1) → {x : V // x ≠ o}) (j : Fin (k + 1)) :
    transientPathExtend o w ⟨j.1 + 1, by omega⟩ = (w j).1 := by
  have hj := j.2
  have h1 : j.1 + 1 ≠ 0 := by omega
  have h2 : j.1 + 1 ≠ k + 2 := by omega
  simp only [transientPathExtend, h1, h2, ↓reduceDIte]
  have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k + 1)) = j := Fin.ext (Nat.add_sub_cancel j.1 1)
  rw [hidx]

private lemma transientPathExtend_injective {V : Type*} (o : V) (k : ℕ) :
    Function.Injective (transientPathExtend o (k := k)) := by
  intro w₁ w₂ h
  ext j
  have hj := congrFun h ⟨j.1 + 1, by omega⟩
  rw [transientPathExtend_mid, transientPathExtend_mid] at hj
  exact hj

private lemma cylinder_prod_transientPathExtend {V : Type*} (U : Matrix V V ℝ) (o : V) (k : ℕ)
    (w : Fin (k + 1) → {x : V // x ≠ o}) :
    ∏ i : Fin (k + 2), U (transientPathExtend o w i.castSucc) (transientPathExtend o w i.succ) =
      waitingRoomOutRow U o (w 0) *
        (∏ j : Fin k, waitingRoomQ U o (w j.castSucc) (w j.succ)) *
        waitingRoomInCol U o (w ⟨k, Nat.lt_succ_self k⟩) := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have hfirst :
      U (transientPathExtend o w ((0 : Fin (k + 1)).castSucc).castSucc)
        (transientPathExtend o w ((0 : Fin (k + 1)).castSucc).succ) =
      waitingRoomOutRow U o (w 0) := by
    have h0 : ((0 : Fin (k + 1)).castSucc).castSucc = 0 := rfl
    have h1 : ((0 : Fin (k + 1)).castSucc).succ = ⟨(0 : Fin (k + 1)).1 + 1, by omega⟩ := rfl
    rw [h0, h1, transientPathExtend_zero, transientPathExtend_mid, waitingRoomOutRow_apply]
  have hlast :
      U (transientPathExtend o w (Fin.last (k + 1)).castSucc)
        (transientPathExtend o w (Fin.last (k + 1)).succ) =
      waitingRoomInCol U o (w ⟨k, Nat.lt_succ_self k⟩) := by
    have ha : (Fin.last (k + 1)).castSucc =
        ⟨(⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).1 + 1, by omega⟩ := rfl
    have hb : (Fin.last (k + 1)).succ = ⟨k + 2, by omega⟩ := rfl
    rw [ha, hb, transientPathExtend_mid, transientPathExtend_last, waitingRoomInCol_apply]
  have hmid :
      ∏ i : Fin k,
        U (transientPathExtend o w i.succ.castSucc.castSucc)
          (transientPathExtend o w i.succ.castSucc.succ) =
      ∏ j : Fin k, waitingRoomQ U o (w j.castSucc) (w j.succ) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have ha : j.succ.castSucc.castSucc = ⟨(j.castSucc).1 + 1, by omega⟩ := rfl
    have hb : j.succ.castSucc.succ = ⟨(j.succ).1 + 1, by omega⟩ := rfl
    rw [ha, hb, transientPathExtend_mid, transientPathExtend_mid, waitingRoomQ_apply]
  rw [hfirst, hlast, hmid]

private lemma quadForm_eq_sum {α : Type*} [Fintype α]
    (s : α → ℝ) (M : Matrix α α ℝ) (r : α → ℝ) :
    (s ᵥ* M) ⬝ᵥ r = ∑ a : α, ∑ b : α, s a * (M a b * r b) := by
  simp only [dotProduct, Matrix.vecMul, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma sum_transientPath_prod_gen {α : Type*} [Fintype α] [DecidableEq α]
    (Q : Matrix α α ℝ) (s r : α → ℝ) :
    ∀ k : ℕ,
      (∑ w : Fin (k + 1) → α,
        s (w 0) * (∏ j : Fin k, Q (w j.castSucc) (w j.succ)) * r (w ⟨k, Nat.lt_succ_self k⟩)) =
      (s ᵥ* (Q ^ k)) ⬝ᵥ r
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero, Matrix.vecMul_one]
    let e : (Fin 1 → α) ≃ α := Equiv.funUnique (Fin 1) α
    simpa [dotProduct, e] using Equiv.sum_comp e (fun x : α ↦ s x * r x)
  | k + 1 => by
    let e : α × (Fin (k + 1) → α) ≃ (Fin (k + 1 + 1) → α) :=
      Fin.snocEquiv (fun _ : Fin (k + 2) ↦ α)
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hstep :
        ∀ (p : Fin (k + 1) → α) (y : α),
          s (e (y, p) 0) *
            (∏ j : Fin (k + 1), Q (e (y, p) j.castSucc) (e (y, p) j.succ)) *
            r (e (y, p) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩) =
          (s (p 0) * (∏ j : Fin k, Q (p j.castSucc) (p j.succ))) *
            (Q (p ⟨k, Nat.lt_succ_self k⟩) y * r y) := by
      intro p y
      have h0 : e (y, p) 0 = p 0 :=
        Fin.snoc_castSucc (α := fun _ : Fin (k + 2) ↦ α) y p (0 : Fin (k + 1))
      have hlast : e (y, p) ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = y :=
        Fin.snoc_last (α := fun _ : Fin (k + 2) ↦ α) y p
      have hprod :
          (∏ j : Fin (k + 1), Q (e (y, p) j.castSucc) (e (y, p) j.succ)) =
          (∏ j : Fin k, Q (p j.castSucc) (p j.succ)) * Q (p ⟨k, Nat.lt_succ_self k⟩) y := by
        rw [Fin.prod_univ_castSucc]
        have htail :
            Q (e (y, p) (Fin.last k).castSucc) (e (y, p) (Fin.last k).succ) =
            Q (p ⟨k, Nat.lt_succ_self k⟩) y := by
          have ha : e (y, p) (Fin.last k).castSucc = p (Fin.last k) :=
            Fin.snoc_castSucc (α := fun _ : Fin (k + 2) ↦ α) y p (Fin.last k)
          have hb : e (y, p) (Fin.last k).succ = y :=
            Fin.snoc_last (α := fun _ : Fin (k + 2) ↦ α) y p
          rw [ha, hb]
          rfl
        have hhead :
            ∏ j : Fin k, Q (e (y, p) j.castSucc.castSucc)
              (e (y, p) j.castSucc.succ) =
            ∏ j : Fin k, Q (p j.castSucc) (p j.succ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have ha : e (y, p) j.castSucc.castSucc = p j.castSucc :=
            Fin.snoc_castSucc (α := fun _ : Fin (k + 2) ↦ α) y p j.castSucc
          have hb : e (y, p) j.castSucc.succ = p j.succ :=
            Fin.snoc_castSucc (α := fun _ : Fin (k + 2) ↦ α) y p j.succ
          rw [ha, hb]
        rw [htail, hhead]
      rw [h0, hlast, hprod]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
    have hsplit :
        (∑ p : Fin (k + 1) → α,
          (s (p 0) * ∏ j : Fin k, Q (p j.castSucc) (p j.succ)) *
          ∑ y : α, Q (p ⟨k, Nat.lt_succ_self k⟩) y * r y) =
        ∑ p : Fin (k + 1) → α,
          s (p 0) * (∏ j : Fin k, Q (p j.castSucc) (p j.succ)) *
            (Q *ᵥ r) (p ⟨k, Nat.lt_succ_self k⟩) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]
    rw [hsplit, sum_transientPath_prod_gen Q s (Q *ᵥ r) k, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, ← pow_succ]

private lemma sum_transientPath_prod {V : Type*} [Fintype V] [DecidableEq V]
    (U : Matrix V V ℝ) (o : V) (k : ℕ) :
    (∑ w : Fin (k + 1) → {x : V // x ≠ o},
      waitingRoomOutRow U o (w 0) *
        (∏ j : Fin k, waitingRoomQ U o (w j.castSucc) (w j.succ)) *
        waitingRoomInCol U o (w ⟨k, Nat.lt_succ_self k⟩)) =
    (waitingRoomOutRow U o ᵥ* (waitingRoomQ U o ^ k)) ⬝ᵥ waitingRoomInCol U o :=
  sum_transientPath_prod_gen (waitingRoomQ U o) (waitingRoomOutRow U o) (waitingRoomInCol U o) k

/-- **Quadratic transient-block formula for `p_{k + 2}`**: for every `k : ℕ`, the probability of
returning to `o` for the first time at step `k + 2` equals `(s ᵥ* Q^k) ⬝ᵥ s'`. -/
theorem firstReturnProb_add_two_eq_quadratic {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) (o : V) (k : ℕ) :
    firstReturnProb U o (k + 2) =
      (waitingRoomOutRow U o ᵥ* (waitingRoomQ U o ^ k)) ⬝ᵥ waitingRoomInCol U o := by
  classical
  have hP := isStochasticMatrix_of_mem_rowStochastic hU
  let _ := ProbabilityTheory.Kernel.isProbabilityMeasure_pathLaw hP o
  have h0_null :
      (ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o) {ω : ℕ → V | ω 0 ≠ o} = 0 := by
    have hcomp : {ω : ℕ → V | ω 0 ≠ o} = {ω : ℕ → V | ω 0 = o}ᶜ := rfl
    have hmeas : MeasurableSet {ω : ℕ → V | ω 0 = o} :=
      (measurableSet_singleton o).preimage (measurable_pi_apply 0)
    rw [hcomp, prob_compl_eq_zero_iff hmeas,
      ProbabilityTheory.Kernel.pathLaw_apply_coord_zero hP o o]
    simp
  let cyl : (Fin (k + 1) → {x : V // x ≠ o}) → Set (ℕ → V) := fun w ↦
    {ω : ℕ → V | ∀ i : Fin (k + 3), ω i.1 = transientPathExtend o w i}
  have hcyl_meas : ∀ w, MeasurableSet (cyl w) := fun w ↦ by
    have heq : cyl w = ⋂ i : Fin (k + 3),
        (fun ω : ℕ → V ↦ ω i.1) ⁻¹' {transientPathExtend o w i} := by
      ext ω; simp [cyl]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_singleton _).preimage (measurable_pi_apply i.1)
  have hcyl_disj : Pairwise (Function.onFun Disjoint cyl) := by
    intro w₁ w₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    apply transientPathExtend_injective o k
    ext i
    exact (h₁ i).symm.trans (h₂ i)
  have hev_ae :
      {ω : ℕ → V | hittingAfter (fun n ω ↦ ω n) {o} 1 ω = WithTop.some (k + 2)} =ᵐ[
        ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o]
      ⋃ w : Fin (k + 1) → {x : V // x ≠ o}, cyl w := by
    rw [Filter.eventuallyEqSet_iff, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) h0_null
    by_contra hω0
    simp only [mem_ofPred_eq, not_not] at hω0
    apply hω
    simp only [mem_ofPred_eq, mem_iUnion, cyl]
    constructor
    · intro hhit
      have hle : hittingAfter (fun n ω ↦ ω n) {o} 1 ω ≤ WithTop.some (k + 2) := le_of_eq hhit
      rw [hittingAfter_le_iff (i := k + 2)] at hle
      rcases hle with ⟨m, ⟨hm1, hmle⟩, hmo⟩
      have hm_eq : m = k + 2 := by
        by_contra hm_ne
        have hlt : hittingAfter (fun n ω ↦ ω n) {o} 1 ω < WithTop.some (k + 2) :=
          lt_of_le_of_lt
            (hittingAfter_le_of_mem hm1 hmo)
            (WithTop.coe_lt_coe.mpr (by omega))
        exact (ne_of_lt hlt) hhit
      subst hm_eq
      have hmid_ne : ∀ j : Fin (k + 1), ω (j.1 + 1) ≠ o := fun j hjo ↦ by
        have hlt : hittingAfter (fun n ω ↦ ω n) {o} 1 ω < WithTop.some (k + 2) :=
          lt_of_le_of_lt
            (hittingAfter_le_of_mem (by omega) (mem_singleton_iff.mpr hjo))
            (WithTop.coe_lt_coe.mpr (by omega))
        exact (ne_of_lt hlt) hhit
      refine ⟨fun j ↦ ⟨ω (j.1 + 1), hmid_ne j⟩, fun i ↦ ?_⟩
      by_cases hi0 : i.1 = 0
      · have hi0' : i = 0 := Fin.ext hi0
        subst hi0'
        rw [transientPathExtend_zero]
        exact hω0
      · by_cases hik : i.1 = k + 2
        · have hik' : i = ⟨k + 2, by omega⟩ := Fin.ext (by dsimp only; exact hik)
          rw [hik', transientPathExtend_last]
          exact mem_singleton_iff.mp hmo
        · have hi_lt := i.2
          let j : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
          have hi_mid : i = ⟨j.1 + 1, by dsimp only [j]; omega⟩ :=
            Fin.ext (by dsimp only [j]; omega)
          conv_rhs => rw [hi_mid]
          rw [transientPathExtend_mid]
          exact congrArg ω (by dsimp only [j]; omega)
    · rintro ⟨w, hw⟩
      apply le_antisymm
      · rw [hittingAfter_le_iff (i := k + 2)]
        refine ⟨k + 2, ⟨by omega, le_rfl⟩, mem_singleton_iff.mpr ?_⟩
        have hlast := hw ⟨k + 2, by omega⟩
        rwa [transientPathExtend_last] at hlast
      · rcases lt_or_ge (hittingAfter (fun n ω ↦ ω n) {o} 1 ω) (WithTop.some (k + 2))
          with hlt | hge
        · exfalso
          rw [WithTop.lt_iff_exists_coe] at hlt
          rcases hlt with ⟨m, hm_eq, hm_lt⟩
          have hm_lt' : m < k + 2 := WithTop.coe_lt_coe.mp hm_lt
          have hm_le : hittingAfter (fun n ω ↦ ω n) {o} 1 ω ≤ WithTop.some (k + 1) := by
            rw [hm_eq]
            exact WithTop.coe_le_coe.mpr (by omega)
          rw [hittingAfter_le_iff (i := k + 1)] at hm_le
          rcases hm_le with ⟨j, ⟨hj1, hjle⟩, hjo⟩
          let j' : Fin (k + 1) := ⟨j - 1, by omega⟩
          have hj_idx : (⟨j, by omega⟩ : Fin (k + 3)) = ⟨j'.1 + 1, by dsimp only [j']; omega⟩ :=
            Fin.ext (by dsimp only [j']; omega)
          have hval := hw ⟨j, by omega⟩
          rw [hj_idx, transientPathExtend_mid] at hval
          rw [mem_singleton_iff] at hjo
          have hval' : ω j = (w j').1 := (congrArg ω (by dsimp only [j']; omega)).trans hval
          exact (w j').2 (hval'.symm.trans hjo)
        · exact hge
  rw [firstReturnProb_def, MeasureTheory.measureReal_def, measure_congr hev_ae,
    measure_iUnion hcyl_disj hcyl_meas, tsum_fintype,
    ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _)]
  calc ∑ w : Fin (k + 1) → {x : V // x ≠ o},
        (ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o).real (cyl w)
      = ∑ w : Fin (k + 1) → {x : V // x ≠ o},
          ∏ i : Fin (k + 2),
            U (transientPathExtend o w i.castSucc) (transientPathExtend o w i.succ) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ProbabilityTheory.Kernel.pathLaw_real_cylinder_eq_prod hP (k + 2) o
          (transientPathExtend o w)]
        simp [transientPathExtend_zero]
    _ = ∑ w : Fin (k + 1) → {x : V // x ≠ o},
          waitingRoomOutRow U o (w 0) *
            (∏ j : Fin k, waitingRoomQ U o (w j.castSucc) (w j.succ)) *
            waitingRoomInCol U o (w ⟨k, Nat.lt_succ_self k⟩) := by
        refine Finset.sum_congr rfl fun w _ ↦ cylinder_prod_transientPathExtend U o k w
    _ = (waitingRoomOutRow U o ᵥ* (waitingRoomQ U o ^ k)) ⬝ᵥ waitingRoomInCol U o :=
        sum_transientPath_prod U o k

/-- **Waiting-room absorption representation of `p_{k + 2}`**: for every `k : ℕ`, `p_{k + 2}`
equals `∑ a : {x : V // x ≠ o}, U o a.1 * ((waitingRoomMatrix U o) ^ (k + 1)) (.inl a) (.inr 0)`.
-/
theorem firstReturnProb_add_two_eq_waitingRoomMatrix {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) (o : V) (k : ℕ) :
    firstReturnProb U o (k + 2) =
      ∑ a : {x : V // x ≠ o},
        U o a.1 * ((waitingRoomMatrix U o) ^ (k + 1)) (Sum.inl a) (Sum.inr 0) := by
  rw [firstReturnProb_add_two_eq_quadratic hU o k, quadForm_eq_sum]
  simp_rw [waitingRoomMatrix_pow_inl_inr_zero, Matrix.mul_apply, waitingRoomR_apply_zero,
    waitingRoomOutRow_apply, waitingRoomInCol_apply, Finset.mul_sum]

end FirstReturnDef

/-! ### 2. Fundamental Matrix Identities, Series Convergence, and Main Formula -/

section MainReturnFormula

/-- **Row-sum identity for `1 - Q`**: for any row-stochastic matrix `U`, multiplying `1 - Q` on
the right by the all-ones vector on `V \ {o}` yields `waitingRoomInCol U o` (`s'`). -/
theorem one_sub_waitingRoomQ_mulVec_one {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V) (o : V) :
    ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o) *ᵥ (fun _ ↦ 1) =
      waitingRoomInCol U o := by
  ext x
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
  have hpart := sum_compl_eq_sub_self (fun v : V ↦ U x.1 v) o
  have hrow1 := Matrix.sum_row_of_mem_rowStochastic hU x.1
  simp only [waitingRoomQ_apply, mul_one, waitingRoomInCol_apply]
  linarith

/-- **Fundamental-matrix column-sum identity**: when `Matrix.perronRoot (waitingRoomQ U o) < 1`,
`N *ᵥ s' = 1` where `N = (1 - Q)⁻¹`. -/
theorem inv_one_sub_waitingRoomQ_mulVec_inCol {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹ *ᵥ
        waitingRoomInCol U o =
      fun _ ↦ 1 := by
  have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hinv_mul :
      ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹ *
        (1 - waitingRoomQ U o) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  rw [← one_sub_waitingRoomQ_mulVec_one hU o, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]

/-- **Total escape-and-return probability identity**: `(s ᵥ* (1 - Q)⁻¹) ⬝ᵥ s' = 1 - U o o`. -/
theorem outRow_vecMul_inv_one_sub_dot_inCol {V : Type*} [Fintype V] [DecidableEq V]
    {U : Matrix V V ℝ} (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    (waitingRoomOutRow U o ᵥ*
        ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹) ⬝ᵥ
      waitingRoomInCol U o = 1 - U o o := by
  rw [← Matrix.dotProduct_mulVec, inv_one_sub_waitingRoomQ_mulVec_inCol hU hρ]
  simp only [dotProduct, waitingRoomOutRow_apply, mul_one]
  have hpart := sum_compl_eq_sub_self (fun v : V ↦ U o v) o
  have hrow1 := Matrix.sum_row_of_mem_rowStochastic hU o
  linarith

/-- Expected first return time `E = ∑_{k=1}^∞ k p_k` to vertex `o`. -/
noncomputable def expectedFirstReturnTime {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * firstReturnProb U o k

/-- Definitional equality for `expectedFirstReturnTime`. -/
theorem expectedFirstReturnTime_def {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (U : Matrix V V ℝ) (o : V) :
    expectedFirstReturnTime U o = ∑' k : ℕ, (k : ℝ) * firstReturnProb U o k :=
  rfl

/-- Summability of the first-return probabilities `k ↦ firstReturnProb U o k` whenever
`Matrix.perronRoot (waitingRoomQ U o) < 1`. -/
theorem summable_firstReturnProb_of_perronRoot_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    Summable (firstReturnProb U o) := by
  rw [← summable_nat_add_iff 2]
  have hsumQ := summable_pow_of_perronRoot_lt_one hρ
  have hlin :
      (fun k : ℕ ↦ firstReturnProb U o (k + 2)) =
      fun k : ℕ ↦ ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
        waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b) := by
    ext k
    rw [firstReturnProb_add_two_eq_quadratic hU o k, quadForm_eq_sum]
  rw [hlin]
  refine summable_sum fun a _ ↦ summable_sum fun b _ ↦ ?_
  have hentry : Summable (fun k : ℕ ↦ (waitingRoomQ U o ^ k) a b) :=
    (Pi.summable.mp (Pi.summable.mp hsumQ a)) b
  exact (hentry.mul_right _).mul_left _

/-- The first-return probabilities sum to `1` (`∑' k : ℕ, firstReturnProb U o k = 1`) whenever
`Matrix.perronRoot (waitingRoomQ U o) < 1`. -/
theorem tsum_firstReturnProb_eq_one_of_perronRoot_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    ∑' k : ℕ, firstReturnProb U o k = 1 := by
  have hsum := summable_firstReturnProb_of_perronRoot_lt_one hU hρ
  rw [← hsum.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    firstReturnProb_zero, firstReturnProb_one hU, zero_add]
  have hsumQ := summable_pow_of_perronRoot_lt_one hρ
  have hhasQ := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  have hquad :
      (∑' k : ℕ, firstReturnProb U o (k + 2)) =
      (waitingRoomOutRow U o ᵥ*
        ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹) ⬝ᵥ
        waitingRoomInCol U o := by
    have hlin :
        (fun k : ℕ ↦ firstReturnProb U o (k + 2)) =
        fun k : ℕ ↦ ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
          waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b) := by
      ext k
      rw [firstReturnProb_add_two_eq_quadratic hU o k, quadForm_eq_sum]
    rw [hlin, Summable.tsum_finsetSum fun a _ ↦ summable_sum fun b _ ↦
      (((Pi.summable.mp (Pi.summable.mp hsumQ a)) b).mul_right _).mul_left _]
    have hinner :
        ∀ a : {x : V // x ≠ o},
          (∑' k : ℕ, ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) =
          ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a *
              (((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹ a b *
                waitingRoomInCol U o b) := fun a ↦ by
      rw [Summable.tsum_finsetSum fun b _ ↦
        (((Pi.summable.mp (Pi.summable.mp hsumQ a)) b).mul_right _).mul_left _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [tsum_mul_left, tsum_mul_right]
      have hentry : (∑' k : ℕ, (waitingRoomQ U o ^ k) a b) =
          ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹ a b :=
        (Pi.hasSum.mp (Pi.hasSum.mp hhasQ a) b).tsum_eq
      rw [hentry]
    simp_rw [hinner]
    rw [quadForm_eq_sum]
  rw [outRow_vecMul_inv_one_sub_dot_inCol hU hρ] at hquad
  linarith

/-- Summability of the first-moment series `k ↦ (k : ℝ) * firstReturnProb U o k` whenever
`Matrix.perronRoot (waitingRoomQ U o) < 1`. -/
theorem summable_nat_mul_firstReturnProb_of_perronRoot_lt_one {V : Type*} [Fintype V]
    [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    Summable (fun k : ℕ ↦ (k : ℝ) * firstReturnProb U o k) := by
  rw [← summable_nat_add_iff 2]
  have hsum1 := summable_pow_of_perronRoot_lt_one hρ
  have hsum2 := summable_succ_nsmul_pow_of_perronRoot_lt_one hρ
  have hlin :
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * firstReturnProb U o (k + 2)) =
      fun k : ℕ ↦ ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
        waitingRoomOutRow U o a *
          ((((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b + (waitingRoomQ U o ^ k) a b) *
            waitingRoomInCol U o b) := by
    ext k
    rw [firstReturnProb_add_two_eq_quadratic hU o k, quadForm_eq_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hlin]
  refine summable_sum fun a _ ↦ summable_sum fun b _ ↦ ?_
  have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b) :=
    (Pi.summable.mp (Pi.summable.mp hsum2 a)) b
  have h2 : Summable (fun k : ℕ ↦ (waitingRoomQ U o ^ k) a b) :=
    (Pi.summable.mp (Pi.summable.mp hsum1 a)) b
  exact ((h1.add h2).mul_right _).mul_left _

/-- **Canonical `TauCeti.Probability` return-time equivalence**: when
`Matrix.perronRoot (waitingRoomQ U o) < 1`, `ENNReal.ofReal (expectedFirstReturnTime U o)` equals
`(transitionKernelOfMatrix (fun x y ↦ U x y)).meanReturnTime o`. -/
theorem ofReal_expectedFirstReturnTime_eq_meanReturnTime {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    ENNReal.ofReal (expectedFirstReturnTime U o) =
      @ProbabilityTheory.Kernel.meanReturnTime V _
        (ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ U x y))
        (ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix
          (isStochasticMatrix_of_mem_rowStochastic hU)) o := by
  classical
  have hP := isStochasticMatrix_of_mem_rowStochastic hU
  have : IsMarkovKernel (ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ U x y)) :=
    ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  let μ := ProbabilityTheory.Kernel.pathLaw (fun x y ↦ U x y) o
  have : IsProbabilityMeasure μ := ProbabilityTheory.Kernel.isProbabilityMeasure_pathLaw hP o
  let τ : (ℕ → V) → WithTop ℕ := fun ω ↦ hittingAfter (fun n ω ↦ ω n) {o} 1 ω
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1)
      (measurableSet_singleton o)).measurable'
  have hev_meas : ∀ k : ℕ, MeasurableSet {ω : ℕ → V | τ ω = WithTop.some k} := fun k ↦
    (measurableSet_singleton (WithTop.some k)).preimage hτ_meas
  have hdisj :
      Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω : ℕ → V | τ ω = WithTop.some k}) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω hm hn
    exact hmn (WithTop.coe_inj.mp (hm.symm.trans hn))
  have hunion :
      (⋃ k : ℕ, {ω : ℕ → V | τ ω = WithTop.some k}) = {ω : ℕ → V | τ ω ≠ ⊤} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    cases h : τ ω with
    | top => simp
    | coe k =>
      constructor
      · intro _; exact WithTop.coe_ne_top
      · intro _; exact ⟨k, rfl⟩
  have hsum_prob : (∑' k : ℕ, μ {ω : ℕ → V | τ ω = WithTop.some k}) = 1 := by
    have hnn : ∀ k : ℕ, 0 ≤ firstReturnProb U o k := firstReturnProb_nonneg U o
    have hsum_real := summable_firstReturnProb_of_perronRoot_lt_one hU hρ
    have htsum_one := tsum_firstReturnProb_eq_one_of_perronRoot_lt_one hU hρ
    have hconv : (∑' k : ℕ, μ {ω : ℕ → V | τ ω = WithTop.some k}) =
        ENNReal.ofReal (∑' k : ℕ, firstReturnProb U o k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum_real]
      refine tsum_congr fun k ↦ ?_
      rw [firstReturnProb_def, MeasureTheory.measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hconv, htsum_one, ENNReal.ofReal_one]
  have htop_null : μ {ω : ℕ → V | τ ω = ⊤} = 0 := by
    have hmeas_ne : MeasurableSet {ω : ℕ → V | τ ω ≠ ⊤} :=
      ((measurableSet_singleton (⊤ : WithTop ℕ)).preimage hτ_meas).compl
    have hne_one : μ {ω : ℕ → V | τ ω ≠ ⊤} = 1 := by
      rw [← hunion, measure_iUnion hdisj hev_meas, hsum_prob]
    have hcomp : {ω : ℕ → V | τ ω = ⊤} = {ω : ℕ → V | τ ω ≠ ⊤}ᶜ := by ext ω; simp
    rw [hcomp, prob_compl_eq_zero_iff hmeas_ne, hne_one]
  have hae_integrand :
      (fun ω : ℕ → V ↦ ENat.toENNReal (τ ω)) =ᵐ[μ]
      fun ω : ℕ → V ↦ ∑' k : ℕ, {ω : ℕ → V | τ ω = WithTop.some k}.indicator
        (fun _ ↦ (k : ℝ≥0∞)) ω := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) htop_null
    by_contra htop
    simp only [mem_ofPred_eq] at htop hω
    cases h : τ ω with
    | top => exact htop h
    | coe k =>
      apply hω
      have hterm :
          (∑' j : ℕ, {ω : ℕ → V | τ ω = WithTop.some j}.indicator (fun _ ↦ (j : ℝ≥0∞)) ω) =
          (k : ℝ≥0∞) := by
        rw [tsum_eq_single k]
        · exact Set.indicator_of_mem h _
        · intro j hj
          refine Set.indicator_of_notMem ?_ _
          simp only [mem_ofPred_eq, h, WithTop.coe_inj]
          exact Ne.symm hj
      rw [hterm, h]
      exact ENat.toENNReal_coe k
  rw [ProbabilityTheory.Kernel.meanReturnTime_def,
    ← ProbabilityTheory.Kernel.pathLaw_eq_markovChainLaw hP o]
  change ENNReal.ofReal (expectedFirstReturnTime U o) = ∫⁻ ω, ENat.toENNReal (τ ω) ∂μ
  rw [lintegral_congr_ae hae_integrand,
    lintegral_tsum fun k ↦ (measurable_const.indicator (hev_meas k)).aemeasurable]
  have hsum_mom := summable_nat_mul_firstReturnProb_of_perronRoot_lt_one hU hρ
  rw [expectedFirstReturnTime_def,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (firstReturnProb_nonneg U o k)) hsum_mom]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (hev_meas k), MeasureTheory.lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ENNReal.ofReal_natCast, firstReturnProb_def, MeasureTheory.measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _), mul_comm]

/-- Real-valued corollary: `expectedFirstReturnTime U o = (κ.meanReturnTime o).toReal`. -/
theorem expectedFirstReturnTime_eq_toReal_meanReturnTime {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    expectedFirstReturnTime U o =
      (@ProbabilityTheory.Kernel.meanReturnTime V _
        (ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ U x y))
        (ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix
          (isStochasticMatrix_of_mem_rowStochastic hU)) o).toReal := by
  have hP := isStochasticMatrix_of_mem_rowStochastic hU
  have : IsMarkovKernel (ProbabilityTheory.Kernel.transitionKernelOfMatrix (fun x y ↦ U x y)) :=
    ProbabilityTheory.Kernel.isMarkovKernel_transitionKernelOfMatrix hP
  rw [← ofReal_expectedFirstReturnTime_eq_meanReturnTime hU hρ, expectedFirstReturnTime_def,
    ENNReal.toReal_ofReal
      (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (firstReturnProb_nonneg U o k))]

/-- **Main Return-Time Theorem (repaired)**: for any row-stochastic matrix `U` with
`Matrix.perronRoot (waitingRoomQ U o) < 1`, letting `N = (1 - Q)⁻¹`, the expected first return
time to `o` satisfies `E = 1 + (s ᵥ* N^2) ⬝ᵥ s'`. -/
theorem expectedFirstReturnTime_eq_one_add_quad {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    let N := ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹
    expectedFirstReturnTime U o =
      1 + (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o := by
  intro N
  have hsum_mom := summable_nat_mul_firstReturnProb_of_perronRoot_lt_one hU hρ
  rw [expectedFirstReturnTime_def, ← hsum_mom.sum_add_tsum_nat_add 2, Finset.sum_range_succ,
    Finset.sum_range_one, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul,
    firstReturnProb_one hU, zero_add]
  have hsum1 := summable_pow_of_perronRoot_lt_one hρ
  have hsum2 := summable_succ_nsmul_pow_of_perronRoot_lt_one hρ
  have hhas1 := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  have hhas2 := hasSum_succ_nsmul_pow_of_perronRoot_lt_one hρ
  have hdecomp :
      (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) * firstReturnProb U o (k + 2)) =
      fun k : ℕ ↦
        (∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
          waitingRoomOutRow U o a *
            (((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) +
        (∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
          waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) := by
    ext k
    rw [firstReturnProb_add_two_eq_quadratic hU o k, quadForm_eq_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hS_quad : Summable (fun k : ℕ ↦ ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
      waitingRoomOutRow U o a *
        (((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) :=
    summable_sum fun a _ ↦ summable_sum fun b _ ↦
      (((Pi.summable.mp (Pi.summable.mp hsum2 a)) b).mul_right _).mul_left _
  have hS_lin : Summable (fun k : ℕ ↦ ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
      waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) :=
    summable_sum fun a _ ↦ summable_sum fun b _ ↦
      (((Pi.summable.mp (Pi.summable.mp hsum1 a)) b).mul_right _).mul_left _
  rw [hdecomp, hS_quad.tsum_add hS_lin]
  have hT2 :
      (∑' k : ℕ, ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
        waitingRoomOutRow U o a *
          (((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) =
      (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o := by
    rw [Summable.tsum_finsetSum fun a _ ↦ summable_sum fun b _ ↦
      (((Pi.summable.mp (Pi.summable.mp hsum2 a)) b).mul_right _).mul_left _]
    have hinner :
        ∀ a : {x : V // x ≠ o},
          (∑' k : ℕ, ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a *
              (((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) =
          ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a * ((N ^ 2) a b * waitingRoomInCol U o b) := fun a ↦ by
      rw [Summable.tsum_finsetSum fun b _ ↦
        (((Pi.summable.mp (Pi.summable.mp hsum2 a)) b).mul_right _).mul_left _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [tsum_mul_left, tsum_mul_right]
      have hentry : (∑' k : ℕ, ((k + 1 : ℝ) • waitingRoomQ U o ^ k) a b) = (N ^ 2) a b := by
        rw [sq]
        exact (Pi.hasSum.mp (Pi.hasSum.mp hhas2 a) b).tsum_eq
      rw [hentry]
    simp_rw [hinner]
    rw [quadForm_eq_sum]
  have hT1 :
      (∑' k : ℕ, ∑ a : {x : V // x ≠ o}, ∑ b : {x : V // x ≠ o},
        waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) =
      (waitingRoomOutRow U o ᵥ* N) ⬝ᵥ waitingRoomInCol U o := by
    rw [Summable.tsum_finsetSum fun a _ ↦ summable_sum fun b _ ↦
      (((Pi.summable.mp (Pi.summable.mp hsum1 a)) b).mul_right _).mul_left _]
    have hinner :
        ∀ a : {x : V // x ≠ o},
          (∑' k : ℕ, ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a * ((waitingRoomQ U o ^ k) a b * waitingRoomInCol U o b)) =
          ∑ b : {x : V // x ≠ o},
            waitingRoomOutRow U o a * (N a b * waitingRoomInCol U o b) := fun a ↦ by
      rw [Summable.tsum_finsetSum fun b _ ↦
        (((Pi.summable.mp (Pi.summable.mp hsum1 a)) b).mul_right _).mul_left _]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [tsum_mul_left, tsum_mul_right]
      have hentry : (∑' k : ℕ, (waitingRoomQ U o ^ k) a b) = N a b :=
        (Pi.hasSum.mp (Pi.hasSum.mp hhas1 a) b).tsum_eq
      rw [hentry]
    simp_rw [hinner]
    rw [quadForm_eq_sum]
  rw [hT2, hT1, outRow_vecMul_inv_one_sub_dot_inCol hU hρ]
  ring

/-- **Symmetric bilinear form of the main return-time formula**:
`expectedFirstReturnTime U o = 1 + (s ᵥ* N) ⬝ᵥ (s' ᵥ* Nᵀ)`. -/
theorem expectedFirstReturnTime_eq_one_add_quad_transpose {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    let N := ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹
    expectedFirstReturnTime U o =
      1 + (waitingRoomOutRow U o ᵥ* N) ⬝ᵥ (waitingRoomInCol U o ᵥ* Nᵀ) := by
  intro N
  rw [expectedFirstReturnTime_eq_one_add_quad hU hρ]
  change 1 + (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o =
    1 + (waitingRoomOutRow U o ᵥ* N) ⬝ᵥ (waitingRoomInCol U o ᵥ* Nᵀ)
  have htr : N *ᵥ waitingRoomInCol U o = waitingRoomInCol U o ᵥ* Nᵀ := by
    ext i
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  rw [sq, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, htr]

/-- **Three-term decomposition of `expectedFirstReturnTime`**:
`expectedFirstReturnTime U o = U o o + (s ᵥ* N) ⬝ᵥ s' + (s ᵥ* N^2) ⬝ᵥ s'`, clarifying the
additional `(s ᵥ* N) ⬝ᵥ s' = 1 - U o o` initial-step contribution absent from `main.tex` line 239.
-/
theorem expectedFirstReturnTime_eq_diag_add_series_add_quad {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    let N := ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹
    expectedFirstReturnTime U o =
      U o o + (waitingRoomOutRow U o ᵥ* N) ⬝ᵥ waitingRoomInCol U o +
        (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o := by
  intro N
  rw [expectedFirstReturnTime_eq_one_add_quad hU hρ, outRow_vecMul_inv_one_sub_dot_inCol hU hρ]
  ring

/-- **Left-invariant measure corollary (Kac-type formula via the waiting room)**: if `μ : V → ℝ`
satisfies `μ ᵥ* U = μ` and `μ o ≠ 0`, then `expectedFirstReturnTime U o = (∑ w : V, μ w) / μ o`.
-/
theorem expectedFirstReturnTime_eq_sum_div_of_vecMul_eq {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) {μ : V → ℝ}
    (hμ : μ ᵥ* U = μ) (hμo : μ o ≠ 0) :
    expectedFirstReturnTime U o = (∑ w : V, μ w) / μ o := by
  let N := ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o)⁻¹
  let x : {v : V // v ≠ o} → ℝ := fun v ↦ μ v.1 / μ o
  have hx_eq : x ᵥ* ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o) =
      waitingRoomOutRow U o := by
    ext z
    have hμz : ∑ w : V, μ w * U w z.1 = μ z.1 := congrFun hμ z.1
    have hsplit := sum_compl_eq_sub_self (fun w : V ↦ μ w * U w z.1) o
    have hsub : μ z.1 - ∑ w : {v : V // v ≠ o}, μ w.1 * U w.1 z.1 = μ o * U o z.1 := by linarith
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply,
      waitingRoomQ_apply, waitingRoomOutRow_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, x]
    calc μ z.1 / μ o - ∑ w : {v : V // v ≠ o}, μ w.1 / μ o * U w.1 z.1
        = (μ z.1 - ∑ w : {v : V // v ≠ o}, μ w.1 * U w.1 z.1) / μ o := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, sub_div]
      _ = (μ o * U o z.1) / μ o := by rw [hsub]
      _ = U o z.1 := mul_div_cancel_left₀ _ hμo
  have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ
  have hmul_inv :
      ((1 : Matrix {x : V // x ≠ o} {x : V // x ≠ o} ℝ) - waitingRoomQ U o) * N = 1 :=
    Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  have hsN : waitingRoomOutRow U o ᵥ* N = x := by
    rw [← hx_eq, Matrix.vecMul_vecMul, hmul_inv, Matrix.vecMul_one]
  have hquad :
      (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o =
      ∑ w : {v : V // v ≠ o}, x w := by
    rw [sq, ← Matrix.vecMul_vecMul, hsN, ← Matrix.dotProduct_mulVec,
      inv_one_sub_waitingRoomQ_mulVec_inCol hU hρ]
    simp [dotProduct]
  have hsum_all := sum_compl_eq_sub_self μ o
  rw [expectedFirstReturnTime_eq_one_add_quad hU hρ]
  change 1 + (waitingRoomOutRow U o ᵥ* (N ^ 2)) ⬝ᵥ waitingRoomInCol U o = (∑ w : V, μ w) / μ o
  rw [hquad]
  simp only [x, ← Finset.sum_div, hsum_all, sub_div, div_self hμo]
  ring

/-- **Symmetric transition matrix corollary**: if `U ∈ Matrix.rowStochastic ℝ V` is symmetric
(`Uᵀ = U`) and `Matrix.perronRoot (waitingRoomQ U o) < 1`, then
`expectedFirstReturnTime U o = Fintype.card V`. -/
theorem expectedFirstReturnTime_eq_card_of_transpose_eq {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {U : Matrix V V ℝ}
    (hU : U ∈ Matrix.rowStochastic ℝ V) (hsym : Uᵀ = U) {o : V}
    (hρ : Matrix.perronRoot (waitingRoomQ U o) < 1) :
    expectedFirstReturnTime U o = (Fintype.card V : ℝ) := by
  have hinv : (fun _ : V ↦ (1 : ℝ)) ᵥ* U = fun _ : V ↦ (1 : ℝ) := by
    ext y
    simp only [Matrix.vecMul, dotProduct, one_mul]
    have hcol : ∑ x : V, U x y = ∑ x : V, Uᵀ y x := by simp
    rw [hcol, hsym]
    exact Matrix.sum_row_of_mem_rowStochastic hU y
  rw [expectedFirstReturnTime_eq_sum_div_of_vecMul_eq hU hρ hinv one_ne_zero, div_one]
  simp

end MainReturnFormula

end Papers.arxiv_2505_00641
