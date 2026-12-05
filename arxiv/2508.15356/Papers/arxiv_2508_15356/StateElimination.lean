module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.Defs
public import Papers.arxiv_2508_15356.MarkovChainTheory
public import Papers.arxiv_2508_15356.SolanContinuity
public import Papers.arxiv_2508_15356.FloatingPoint
import Mathlib.Tactic

/-!
# Floating-Point State Elimination for Markov Chain Reachability (FM13 Theorem 4)

This module implements the subtraction-free floating-point state-elimination algorithm and proves
its accuracy bound unconditionally under standard Lean axioms, formalizing Frederiksen–Miltersen
[FM13] Theorem 4 (`main.tex:800-809`):

* `matOfFloat`: exact stochastic transition matrix represented by row-normalized `FloatNum`
  weights.
* `fpReachMask`: computable `n`-step graph reachability to target set `T`.
* `fpElimStep`: single subtraction-free state-elimination step using only `fpSumList`, `fpDiv`,
  `fpMul`, and `fpAdd`.
* `approxReachProb`: computable `ℓ`-bit floating-point approximation of `reachSetProb P T v`.
* `approxReachProb_spec`: proves `(approxReachProb ℓ W T v).IsPrec ℓ` and
  `|(approxReachProb ℓ W T v).val - reachSetProb (matOfFloat W) T v| ≤ 80 * n ^ 4 * 2 ^ (-ℓ)`
  whenever `1000 * n ^ 2 ≤ ℓ`, together with explicit exponent growth bounds for polynomial-time
  complexity analysis in `UpperBoundComplexity.lean`.
* `approxReachProbList`: list-based executable twin on `List (List FloatNum)` with exact
  equivalence `approxReachProbList_eq` for direct `CslibFrontier` `ComputableInPolyTime` proofs.
-/

public section

namespace Papers.arxiv_2508_15356

/-! ### Row-normalized stochastic matrix from `FloatNum` weights -/

/-- Exact stochastic matrix obtained by row-normalizing a table `W : Fin n → Fin n → FloatNum`
of floating-point weights. -/
@[expose] noncomputable def matOfFloat {n : ℕ} (W : Fin n → Fin n → FloatNum) :
    Fin n → Fin n → ℝ :=
  fun i j => (W i j).val / ∑ k : Fin n, (W i k).val

theorem matOfFloat_apply {n : ℕ} (W : Fin n → Fin n → FloatNum) (i j : Fin n) :
    matOfFloat W i j = (W i j).val / ∑ k : Fin n, (W i k).val := rfl

theorem matOfFloat_isStochastic {n : ℕ} {W : Fin n → Fin n → FloatNum}
    (hpos : ∀ i, 0 < ∑ k : Fin n, (W i k).val) :
    IsStochastic (matOfFloat W) where
  nonneg i j := div_nonneg (W i j).val_nonneg (hpos i).le
  row_sum i := by
    unfold matOfFloat
    rw [← Finset.sum_div, div_self (hpos i).ne']

theorem matOfFloat_pos_iff {n : ℕ} {W : Fin n → Fin n → FloatNum}
    (hpos : ∀ i, 0 < ∑ k : Fin n, (W i k).val) (i j : Fin n) :
    0 < matOfFloat W i j ↔ 0 < (W i j).mantissa := by
  unfold matOfFloat
  rw [div_pos_iff_of_pos_right (hpos i), FloatNum.val_pos_iff]

/-- Unit self-loop row at vertex `u`: `1` on the diagonal `(u, u)`, `0` elsewhere. -/
@[expose] def fpAbsorbRow {n : ℕ} (u : Fin n) : Fin n → FloatNum :=
  fun w => if w = u then ⟨1, 0⟩ else ⟨0, 0⟩

theorem fpAbsorbRow_apply {n : ℕ} (u w : Fin n) :
    fpAbsorbRow u w = if w = u then ⟨1, 0⟩ else ⟨0, 0⟩ := rfl

theorem fpAbsorbRow_isPrec {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (u w : Fin n) :
    (fpAbsorbRow u w).IsPrec ℓ := by
  rw [FloatNum.isPrec_iff]
  unfold fpAbsorbRow
  split_ifs
  · dsimp only
    have : 2 ≤ 2 ^ ℓ := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hℓ)
    omega
  · exact Nat.two_pow_pos ℓ

theorem fpAbsorbRow_val {n : ℕ} (u w : Fin n) :
    (fpAbsorbRow u w).val = if w = u then 1 else 0 := by
  unfold fpAbsorbRow
  split_ifs
  · exact FloatNum.val_one_zero
  · exact FloatNum.val_zero_mantissa 0

theorem fpAbsorbRow_sum {n : ℕ} (u : Fin n) : ∑ w : Fin n, (fpAbsorbRow u w).val = 1 := by
  simp [fpAbsorbRow_val]

theorem fpAbsorbRow_exp_zero {n : ℕ} (u w : Fin n) : (fpAbsorbRow u w).exp.natAbs = 0 := by
  unfold fpAbsorbRow; split_ifs <;> simp

/-! ### Computable Boolean reachability mask -/

/-- `k`-step backward reachability from target mask `isTarget : Fin n → Bool` using positive
mantissas of `W`. -/
@[expose] def fpReachStep {n : ℕ} (W : Fin n → Fin n → FloatNum) (isTarget : Fin n → Bool) :
    ℕ → Fin n → Bool
  | 0 => isTarget
  | k + 1 =>
    let prev := fpReachStep W isTarget k
    fun v => prev v || (List.finRange n).any fun w => decide (0 < (W v w).mantissa) && prev w

theorem fpReachStep_succ {n : ℕ} (W : Fin n → Fin n → FloatNum) (isTarget : Fin n → Bool)
    (k : ℕ) (v : Fin n) :
    fpReachStep W isTarget (k + 1) v =
      (fpReachStep W isTarget k v ||
        (List.finRange n).any fun w =>
          decide (0 < (W v w).mantissa) && fpReachStep W isTarget k w) := rfl

/-- Exact graph reachability to `T` in `n` steps. -/
@[expose] def fpReachMask {n : ℕ} (W : Fin n → Fin n → FloatNum) (T : Finset (Fin n)) :
    Fin n → Bool :=
  fpReachStep W (fun v => decide (v ∈ T)) n

theorem fpReachMask_eq_true_iff {n : ℕ} {W : Fin n → Fin n → FloatNum}
    (hpos : ∀ i, 0 < ∑ k : Fin n, (W i k).val) (T : Finset (Fin n)) (v : Fin n) :
    fpReachMask W T v = true ↔ CanReach (matOfFloat W) v T := by
  have hP := matOfFloat_isStochastic hpos
  have hstep : ∀ k (u : Fin n),
      fpReachStep W (fun x => decide (x ∈ T)) k u = true ↔
        ∃ j ≤ k, 0 < ∑ t ∈ T, stepProb (matOfFloat W) j u t := by
    intro k
    induction k with
    | zero =>
      intro u
      simp only [fpReachStep, decide_eq_true_eq, Nat.le_zero, exists_eq_left]
      constructor
      · intro hu
        have h1 : (0 : ℝ) < stepProb (matOfFloat W) 0 u u := by simp [stepProb_zero]
        have hle := Finset.single_le_sum (f := fun t => stepProb (matOfFloat W) 0 u t)
          (fun t _ => stepProb_nonneg hP 0 u t) hu
        linarith
      · intro hp
        obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hp)
        have : u = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
        exact this ▸ ht
    | succ k ih =>
      intro u
      simp only [fpReachStep, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, List.mem_finRange, true_and]
      constructor
      · rintro (hprev | ⟨w, hwpos, hwprev⟩)
        · obtain ⟨j, hj, hjp⟩ := (ih u).mp hprev
          exact ⟨j, Nat.le_succ_of_le hj, hjp⟩
        · obtain ⟨j, hj, hjp⟩ := (ih w).mp hwprev
          refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
          have hPuw : 0 < matOfFloat W u w := (matOfFloat_pos_iff hpos u w).mpr hwpos
          have hsum : ∑ t ∈ T, stepProb (matOfFloat W) (j + 1) u t =
              ∑ y : Fin n, matOfFloat W u y * ∑ t ∈ T, stepProb (matOfFloat W) j y t := by
            simp_rw [stepProb_succ]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
          rw [hsum]
          have hle := Finset.single_le_sum
            (f := fun y => matOfFloat W u y * ∑ t ∈ T, stepProb (matOfFloat W) j y t)
            (fun y _ => mul_nonneg (hP.nonneg u y)
              (Finset.sum_nonneg fun t _ => stepProb_nonneg hP j y t))
            (Finset.mem_univ w)
          linarith [mul_pos hPuw hjp]
      · rintro ⟨j, hj, hjp⟩
        by_cases hjk : j ≤ k
        · exact Or.inl ((ih u).mpr ⟨j, hjk, hjp⟩)
        · have hj_eq : j = k + 1 := by omega
          subst hj_eq
          right
          obtain ⟨w, hPuw, hwp⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hjp
          exact ⟨w, (matOfFloat_pos_iff hpos u w).mp hPuw, (ih w).mpr ⟨k, le_rfl, hwp⟩⟩
  unfold fpReachMask
  rw [hstep]
  constructor
  · rintro ⟨j, _, hj⟩; exact (canReach_iff_exists _ _ _).mpr ⟨j, hj⟩
  · intro hcan
    obtain ⟨k, hk, hp⟩ := stepProb_pos_of_canReach_min hP hcan
    simp only [Fintype.card_fin] at hk
    exact ⟨k, hk.le, hp⟩

/-! ### Single subtraction-free floating-point state-elimination step -/

/-- One floating-point state-elimination step eliminating state `u` using only nonnegative
floating-point addition, multiplication, and division (no `1 - P(u, u)` subtraction!). -/
@[expose] def fpElimStep {n : ℕ} (ℓ : ℕ) (A : Fin n → Fin n → FloatNum) (u : Fin n) :
    Fin n → Fin n → FloatNum :=
  let den := fpSumList ℓ (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z)
  fun v w =>
    if v = u then fpAbsorbRow u w
    else if w = u then ⟨0, 0⟩
    else fpAdd ℓ (A v w) (fpMul ℓ (A v u) (fpDiv ℓ (A u w) den))

theorem fpElimStep_apply {n : ℕ} (ℓ : ℕ) (A : Fin n → Fin n → FloatNum) (u v w : Fin n) :
    fpElimStep ℓ A u v w =
      if v = u then fpAbsorbRow u w
      else if w = u then ⟨0, 0⟩
      else fpAdd ℓ (A v w) (fpMul ℓ (A v u) (fpDiv ℓ (A u w)
        (fpSumList ℓ (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z)))) :=
  rfl

private theorem list_sum_filter_finRange {n : ℕ} (p : Fin n → Bool) (f : Fin n → ℝ) :
    ((((List.finRange n).filter p).map f).sum) =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => p x = true), f x := by
  have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
  rw [← List.sum_toFinset f hnodup]
  congr 1
  ext x
  simp

private theorem fpSumList_filter_finRange_isClose {n ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (p : Fin n → Bool) (f : Fin n → FloatNum) (hf : ∀ i, (f i).IsPrec ℓ) :
    IsClose ℓ n
      (fpSumList ℓ (((List.finRange n).filter p).map f)).val
      (∑ x ∈ Finset.univ.filter (fun x : Fin n => p x = true), (f x).val) := by
  have h1 := fpSumList_isClose hℓ (((List.finRange n).filter p).map f) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx; exact hf i)
  have hlen : (((List.finRange n).filter p).map f).length ≤ n := by
    rw [List.length_map]
    exact (List.length_filter_le p _).trans (by simp)
  have hsum : ((((List.finRange n).filter p).map f).map FloatNum.val).sum =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => p x = true), (f x).val := by
    rw [List.map_map]
    exact list_sum_filter_finRange p (fun i => (f i).val)
  rw [hsum] at h1
  exact h1.mono hℓ hlen

theorem fpElimStep_isPrec {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) (A : Fin n → Fin n → FloatNum) (u v w : Fin n) :
    (fpElimStep ℓ A u v w).IsPrec ℓ := by
  unfold fpElimStep
  split_ifs
  · exact fpAbsorbRow_isPrec hℓ u w
  · exact Nat.two_pow_pos ℓ
  · exact fpAdd_isPrec ℓ _ _

theorem fpElimStep_exp_natAbs_le {n ℓ E : ℕ} {A : Fin n → Fin n → FloatNum}
    (hP : ∀ i j, (A i j).IsPrec ℓ) (hE : ∀ i j, (A i j).exp.natAbs ≤ E) (u v w : Fin n) :
    (fpElimStep ℓ A u v w).exp.natAbs ≤ 3 * E + (n + 3) * (3 * ℓ + 1) := by
  unfold fpElimStep
  split_ifs
  · rw [fpAbsorbRow_exp_zero]; omega
  · simp
  · set den := fpSumList ℓ (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z)
    have hden_P : den.IsPrec ℓ := fpSumList_isPrec ℓ _
    have hden_len : (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z).length ≤
        n := by
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hden_E : den.exp.natAbs ≤ E + n * (3 * ℓ + 1) := by
      have h := fpSumList_exp_natAbs_le (E := E)
        (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z)
        (fun x hx => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx; exact hP u z)
        (fun x hx => by obtain ⟨z, -, rfl⟩ := List.mem_map.mp hx; exact hE u z)
      exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hden_len) E)
    have hdiv_P : (fpDiv ℓ (A u w) den).IsPrec ℓ := fpDiv_isPrec ℓ _ _
    have hdiv_E : (fpDiv ℓ (A u w) den).exp.natAbs ≤ (A u w).exp.natAbs + den.exp.natAbs + 3 * ℓ :=
      fpDiv_exp_natAbs_le (hP u w) hden_P
    have hmul_P : (fpMul ℓ (A v u) (fpDiv ℓ (A u w) den)).IsPrec ℓ := fpMul_isPrec ℓ _ _
    have hmul_E : (fpMul ℓ (A v u) (fpDiv ℓ (A u w) den)).exp.natAbs ≤
        (A v u).exp.natAbs + (fpDiv ℓ (A u w) den).exp.natAbs + 2 * ℓ :=
      fpMul_exp_natAbs_le (hP v u) hdiv_P
    have hadd_E := fpAdd_exp_natAbs_le (hP v w) hmul_P
    have h1 := hE v w
    have h2 := hE v u
    have h3 := hE u w
    have hlin : (n + 3) * (3 * ℓ + 1) = n * (3 * ℓ + 1) + 9 * ℓ + 3 := by ring
    omega

/-- Exact accuracy and structural preservation of one floating-point state-elimination step. -/
theorem fpElimStep_spec {n ℓ : ℕ} (hℓ : 2 ≤ ℓ) {A : Fin n → Fin n → FloatNum}
    (hP : ∀ i j, (A i j).IsPrec ℓ)
    (hrowpos : ∀ i, 0 < ∑ j : Fin n, (A i j).val)
    {u : Fin n} (hnonabs : matOfFloat A u u < 1) :
    let A' := fpElimStep ℓ A u
    (∀ i, 0 < ∑ j : Fin n, (A' i j).val) ∧
    (∀ i j, IsClose ℓ (2 * n + 6) (matOfFloat A' i j) (eliminateState (matOfFloat A) u i j)) ∧
    (∀ i j, 0 < matOfFloat A' i j ↔ 0 < eliminateState (matOfFloat A) u i j) ∧
    (∀ v, v ≠ u → (∀ w, w ≠ v → (A v w).mantissa = 0) →
      ∀ w, w ≠ v → (A' v w).mantissa = 0) := by
  intro A'
  set D_exact : ℝ := ∑ z ∈ Finset.univ.erase u, (A u z).val
  have hSu : 0 < ∑ z : Fin n, (A u z).val := hrowpos u
  have hDu_eq : D_exact = (1 - matOfFloat A u u) * ∑ z : Fin n, (A u z).val := by
    unfold matOfFloat
    have hsplit : ∑ z : Fin n, (A u z).val = (A u u).val + D_exact := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    field_simp [hSu.ne']
    linarith
  have hDu_pos : 0 < D_exact := by
    rw [hDu_eq]; exact mul_pos (by linarith) hSu
  set den := fpSumList ℓ (((List.finRange n).filter fun z => decide (z ≠ u)).map fun z => A u z)
  have hfilter_eq : Finset.univ.filter (fun z : Fin n => decide (z ≠ u) = true) =
      Finset.univ.erase u := by
    ext z; simp
  have hden_close : IsClose ℓ n den.val D_exact := by
    have h := fpSumList_filter_finRange_isClose hℓ (fun z => decide (z ≠ u)) (fun z => A u z)
      (fun z => hP u z)
    rwa [hfilter_eq] at h
  -- Entrywise `(ℓ, n + 3)`-closeness of `A' v w` to exact unnormalized eliminated weight `a'_v(w)`
  have hentry : ∀ v w : Fin n, v ≠ u → w ≠ u →
      IsClose ℓ (n + 3) (A' v w).val
        ((A v w).val + (A v u).val * ((A u w).val / D_exact)) := by
    intro v w hvu hwu
    have hdiv := fpDiv_isClose hℓ (IsClose.refl (A u w).val_nonneg) hden_close hDu_pos
    have hmul := fpMul_isClose hℓ (IsClose.refl (A v u).val_nonneg) hdiv
    have hadd := fpAdd_isClose hℓ (hP v w) (fpMul_isPrec ℓ _ _)
      (IsClose.refl (A v w).val_nonneg) hmul
    have hnum : max 0 (0 + (0 + n + 1) + 1) + 1 = n + 3 := by omega
    rw [hnum] at hadd
    simpa [A', fpElimStep, hvu, hwu, den] using hadd
  -- Row sum of exact unnormalized eliminated weights for `v ≠ u` equals `∑ w, (A v w).val`!
  have hsum_exact : ∀ v : Fin n, v ≠ u →
      ∑ w ∈ Finset.univ.erase u, ((A v w).val + (A v u).val * ((A u w).val / D_exact)) =
        ∑ w : Fin n, (A v w).val := by
    intro v _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      div_self hDu_pos.ne', mul_one]
    have := Finset.add_sum_erase Finset.univ (fun w => (A v w).val) (Finset.mem_univ u)
    linarith
  have hrow_close : ∀ v : Fin n, v ≠ u →
      IsClose ℓ (n + 3) (∑ w : Fin n, (A' v w).val) (∑ w : Fin n, (A v w).val) := by
    intro v hvu
    have hAu0 : (A' v u).val = 0 := by simp [A', fpElimStep, hvu, FloatNum.val_zero_mantissa]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hAu0, zero_add, ← hsum_exact v hvu]
    exact IsClose.sum (Finset.univ.erase u) fun w hw =>
      hentry v w hvu (Finset.mem_erase.mp hw).1
  have hrowpos' : ∀ v : Fin n, 0 < ∑ w : Fin n, (A' v w).val := by
    intro v
    by_cases hvu : v = u
    · subst hvu
      have : ∑ w : Fin n, (A' v w).val = 1 := by
        simpa [A', fpElimStep] using fpAbsorbRow_sum v
      linarith
    · have hcl := hrow_close v hvu
      have hc : 0 < closeFactor ℓ ^ (n + 3) := pow_pos (closeFactor_pos hℓ) (n + 3)
      exact lt_of_lt_of_le (mul_pos hc (hrowpos v)) hcl.2.2.2
  have helim_eq : ∀ v w : Fin n, v ≠ u → w ≠ u →
      eliminateState (matOfFloat A) u v w =
        ((A v w).val + (A v u).val * ((A u w).val / D_exact)) / ∑ z : Fin n, (A v z).val := by
    intro v w hvu hwu
    rw [eliminateState_of_ne_of_ne _ hvu hwu]
    unfold matOfFloat
    have h1m : 1 - (A u u).val / ∑ z : Fin n, (A u z).val = D_exact / ∑ z : Fin n, (A u z).val := by
      rw [hDu_eq, mul_div_cancel_right₀ _ hSu.ne']; unfold matOfFloat; rfl
    rw [h1m]
    have hSv : ∑ z : Fin n, (A v z).val ≠ 0 := (hrowpos v).ne'
    have hSu' : ∑ z : Fin n, (A u z).val ≠ 0 := hSu.ne'
    have hDu' : D_exact ≠ 0 := hDu_pos.ne'
    field_simp [hSv, hSu', hDu']
  have hclose_all : ∀ v w : Fin n,
      IsClose ℓ (2 * n + 6) (matOfFloat A' v w) (eliminateState (matOfFloat A) u v w) := by
    intro v w
    by_cases hvu : v = u
    · subst hvu
      have h1 : matOfFloat A' v w = if w = v then 1 else 0 := by
        unfold matOfFloat
        have hsum1 : ∑ z : Fin n, (A' v z).val = 1 := by
          simpa [A', fpElimStep] using fpAbsorbRow_sum v
        rw [hsum1, div_one]
        simpa [A', fpElimStep] using fpAbsorbRow_val v w
      have h2 : eliminateState (matOfFloat A) v v w = if w = v then 1 else 0 :=
        eliminateState_self _ v w
      rw [h1, h2]
      exact (IsClose.refl (by split_ifs <;> norm_num)).mono hℓ (Nat.zero_le _)
    · by_cases hwu : w = u
      · subst hwu
        have h1 : matOfFloat A' v w = 0 := by
          unfold matOfFloat; simp [A', fpElimStep, hvu, FloatNum.val_zero_mantissa]
        have h2 : eliminateState (matOfFloat A) w v w = 0 :=
          eliminateState_of_ne_self _ hvu
        rw [h1, h2]; exact (IsClose.refl le_rfl).mono hℓ (Nat.zero_le _)
      · rw [helim_eq v w hvu hwu]
        unfold matOfFloat
        have hdiv := (hentry v w hvu hwu).div hℓ (hrow_close v hvu) (hrowpos' v)
        rwa [show n + 3 + (n + 3) = 2 * n + 6 by omega] at hdiv
  refine ⟨hrowpos', hclose_all, fun v w => ?_, fun v hvu hzero w hwv => ?_⟩
  · have hcl := hclose_all v w
    have h1 := hcl.eq_zero_iff hℓ
    constructor
    · intro hp
      have hne : eliminateState (matOfFloat A) u v w ≠ 0 := fun h0 => hp.ne' (h1.mpr h0)
      exact lt_of_le_of_ne hcl.2.1 hne.symm
    · intro hp
      have hne : matOfFloat A' v w ≠ 0 := fun h0 => hp.ne' (h1.mp h0)
      exact lt_of_le_of_ne hcl.1 hne.symm
  · have hAu0 : (A v u).mantissa = 0 := hzero u hvu.symm
    have hAw0 : (A v w).mantissa = 0 := hzero w hwv
    have hcl := hclose_all v w
    by_cases hwu : w = u
    · subst hwu; simp [A', fpElimStep, hvu]
    · have h0 : eliminateState (matOfFloat A) u v w = 0 := by
        rw [helim_eq v w hvu hwu, (A v w).val_eq_zero_iff.mpr hAw0,
          (A v u).val_eq_zero_iff.mpr hAu0]
        simp
      have h1 : matOfFloat A' v w = 0 := (hcl.eq_zero_iff hℓ).mpr h0
      unfold matOfFloat at h1
      have hval0 : (A' v w).val = 0 := (div_eq_zero_iff.mp h1).resolve_right (hrowpos' v).ne'
      exact (A' v w).val_eq_zero_iff.mp hval0

/-! ### Full state-elimination algorithm and FM13 Theorem 4 accuracy (`main.tex:800-809`) -/

/-- Initial normalized floating-point matrix setting unreachable and target vertices to unit
self-loops. -/
@[expose] def fpInitElim {n : ℕ} (W : Fin n → Fin n → FloatNum)
    (isTarget isReach : Fin n → Bool) : Fin n → Fin n → FloatNum :=
  fun v w => if isReach v && !isTarget v then W v w else fpAbsorbRow v w

theorem fpInitElim_apply {n : ℕ} (W : Fin n → Fin n → FloatNum)
    (isTarget isReach : Fin n → Bool) (v w : Fin n) :
    fpInitElim W isTarget isReach v w =
      if isReach v && !isTarget v then W v w else fpAbsorbRow v w := rfl

/-- Computable `ℓ`-bit floating-point approximation of the reachability probability
`reachSetProb (matOfFloat W) T v` (`main.tex:800-809`). -/
@[expose] def approxReachProb {n : ℕ} (ℓ : ℕ) (W : Fin n → Fin n → FloatNum)
    (T : Finset (Fin n)) (v : Fin n) : FloatNum :=
  let isT : Fin n → Bool := fun x => decide (x ∈ T)
  let isR : Fin n → Bool := fpReachMask W T
  if isT v then ⟨1, 0⟩
  else if !isR v then ⟨0, 0⟩
  else
    let A0 := fpInitElim W isT isR
    let toElim := (List.finRange n).filter fun u => isR u && !isT u && decide (u ≠ v)
    let Af := toElim.foldl (fpElimStep ℓ) A0
    let num := fpSumList ℓ (((List.finRange n).filter isT).map fun t => Af v t)
    let den := fpSumList ℓ (((List.finRange n).filter fun w => decide (w ≠ v)).map fun w => Af v w)
    fpDiv ℓ num den

theorem approxReachProb_eq {n : ℕ} (ℓ : ℕ) (W : Fin n → Fin n → FloatNum)
    (T : Finset (Fin n)) (v : Fin n) :
    approxReachProb ℓ W T v =
      let isT : Fin n → Bool := fun x => decide (x ∈ T)
      let isR : Fin n → Bool := fpReachMask W T
      if isT v then ⟨1, 0⟩
      else if !isR v then ⟨0, 0⟩
      else
        let A0 := fpInitElim W isT isR
        let toElim := (List.finRange n).filter fun u => isR u && !isT u && decide (u ≠ v)
        let Af := toElim.foldl (fpElimStep ℓ) A0
        let num := fpSumList ℓ (((List.finRange n).filter isT).map fun t => Af v t)
        let den := fpSumList ℓ
          (((List.finRange n).filter fun w => decide (w ≠ v)).map fun w => Af v w)
        fpDiv ℓ num den := rfl

/-- **Frederiksen–Miltersen [FM13] Theorem 4 (Accuracy & Precision, `main.tex:800-809`)**:
for any `n`-state Markov chain whose transitions are represented by `ℓ`-bit floating-point
weights with `ℓ ≥ 1000 * n²`, `approxReachProb ℓ W T v` produces an `ℓ`-bit floating-point number
approximating `reachSetProb (matOfFloat W) T v` to within `80 * n⁴ * 2^(-ℓ)`. -/
theorem approxReachProb_spec {n ℓ : ℕ} (hℓ : 1000 * n ^ 2 ≤ ℓ)
    (W : Fin n → Fin n → FloatNum)
    (hW_prec : ∀ i j, (W i j).IsPrec ℓ)
    (hW_rowpos : ∀ i, 0 < ∑ j : Fin n, (W i j).val)
    (T : Finset (Fin n))
    (hT_abs : ∀ t ∈ T, matOfFloat W t t = 1) (v : Fin n) :
    (approxReachProb ℓ W T v).IsPrec ℓ ∧
    |(approxReachProb ℓ W T v).val - reachSetProb (matOfFloat W) T v| ≤
      80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact Fin.elim0 v
  have hℓ2 : 2 ≤ ℓ := by nlinarith
  have hP := matOfFloat_isStochastic hW_rowpos
  let isT : Fin n → Bool := fun x => decide (x ∈ T)
  let isR : Fin n → Bool := fpReachMask W T
  have hisR : ∀ x : Fin n, isR x = true ↔ CanReach (matOfFloat W) x T :=
    fun x => fpReachMask_eq_true_iff hW_rowpos T x
  unfold approxReachProb
  dsimp only
  by_cases hvT : decide (v ∈ T) = true
  · have hvT' : v ∈ T := of_decide_eq_true hvT
    simp only [hvT, ↓reduceIte]
    have h1_prec : (⟨1, 0⟩ : FloatNum).IsPrec ℓ := by
      rw [FloatNum.isPrec_iff]; dsimp only
      have : 2 ≤ 2 ^ ℓ := (by norm_num : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by omega) hℓ2)
      omega
    have hreach1 : reachSetProb (matOfFloat W) T v = 1 :=
      expectedReward_terminal hP hT_abs (fun _ => 1) hvT'
    refine ⟨h1_prec, ?_⟩
    rw [hreach1, FloatNum.val_one_zero, sub_self, abs_zero]
    positivity
  · have hvTf : decide (v ∈ T) = false := Bool.eq_false_iff.mpr hvT
    simp only [hvTf, Bool.false_eq_true, ↓reduceIte]
    have hvT' : v ∉ T := fun h => hvT (decide_eq_true h)
    by_cases hvR : fpReachMask W T v = true
    · have hnotR : (!fpReachMask W T v) = false := by simp [hvR]
      simp only [hnotR, Bool.false_eq_true, ↓reduceIte]
      set A0 := fpInitElim W isT isR
      set toElim := (List.finRange n).filter fun u => isR u && !isT u && decide (u ≠ v)
      set Af := toElim.foldl (fpElimStep ℓ) A0
      have hA0_prec : ∀ i j, (A0 i j).IsPrec ℓ := fun i j => by
        unfold A0 fpInitElim; split_ifs
        · exact hW_prec i j
        · exact fpAbsorbRow_isPrec hℓ2 i j
      have hA0_rowpos : ∀ i, 0 < ∑ j : Fin n, (A0 i j).val := fun i => by
        unfold A0 fpInitElim
        by_cases h : (isR i && !isT i) = true
        · simp only [h, ↓reduceIte]; exact hW_rowpos i
        · have hf : (isR i && !isT i) = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceIte, fpAbsorbRow_sum]; norm_num
      have hA0_T : ∀ t ∈ T, ∀ w, w ≠ t → (A0 t w).mantissa = 0 := fun t ht w hwt => by
        have htB : isT t = true := decide_eq_true ht
        simp [A0, fpInitElim, htB, fpAbsorbRow, hwt]
      have hA0_notR : ∀ x, isR x = false → ∀ w, w ≠ x → (A0 x w).mantissa = 0 :=
        fun x hx w hwx => by
          simp [A0, fpInitElim, hx, fpAbsorbRow, hwx]
      have hA0_T_abs : ∀ t ∈ T, matOfFloat A0 t t = 1 := fun t ht => by
        have htB : isT t = true := decide_eq_true ht
        unfold matOfFloat
        have hsum : ∑ k : Fin n, (A0 t k).val = 1 := by
          simpa [A0, fpInitElim, htB] using fpAbsorbRow_sum t
        rw [hsum, div_one]; simp [A0, fpInitElim, htB, fpAbsorbRow, FloatNum.val_one_zero]
      have hA0_reach_eq : ∀ x, CanReach (matOfFloat A0) x T ↔ CanReach (matOfFloat W) x T := by
        have hPA0 := matOfFloat_isStochastic hA0_rowpos
        have hfwd : ∀ k x, 0 < ∑ t ∈ T, stepProb (matOfFloat A0) k x t →
            CanReach (matOfFloat W) x T := by
          intro k
          induction k with
          | zero =>
            intro x hx
            obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
            have : x = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
            exact canReach_of_mem hP (this ▸ ht)
          | succ k ih =>
            intro x hx
            obtain ⟨z, hAz, hz⟩ := exists_pos_step_of_sum_stepProb_succ_pos hPA0 hx
            by_cases hxT : x ∈ T
            · exact canReach_of_mem hP hxT
            · by_cases hxR : isR x = true
              · exact (hisR x).mp hxR
              · have hxf : isR x = false := Bool.eq_false_iff.mpr hxR
                have hzx : z = x := by
                  by_contra hne
                  have h0 := hA0_notR x hxf z hne
                  have := (matOfFloat_pos_iff hA0_rowpos x z).mp hAz
                  omega
                subst hzx; exact ih z hz
        have hbwd : ∀ k x, 0 < ∑ t ∈ T, stepProb (matOfFloat W) k x t →
            CanReach (matOfFloat A0) x T := by
          intro k
          induction k with
          | zero =>
            intro x hx
            obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hx)
            have : x = t := by by_contra h; exact hne (by simp [stepProb_zero, h])
            exact canReach_of_mem hPA0 (this ▸ ht)
          | succ k ih =>
            intro x hx
            by_cases hxT : x ∈ T
            · exact canReach_of_mem hPA0 hxT
            · have hxR : isR x = true := (hisR x).mpr ((canReach_iff_exists _ _ _).mpr ⟨k + 1, hx⟩)
              have hxT' : isT x = false := Bool.eq_false_iff.mpr fun h => hxT (of_decide_eq_true h)
              obtain ⟨z, hWz, hz⟩ := exists_pos_step_of_sum_stepProb_succ_pos hP hx
              have hAz : 0 < matOfFloat A0 x z := by
                have hrow : ∀ w, A0 x w = W x w := fun w => by simp [A0, fpInitElim, hxR, hxT']
                have : matOfFloat A0 x z = matOfFloat W x z := by
                  unfold matOfFloat; simp_rw [hrow]
                rwa [this]
              exact canReach_of_step hPA0 hAz (ih z hz)
        intro x
        constructor
        · intro h; obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp h; exact hfwd k x hk
        · intro h; obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp h; exact hbwd k x hk
      have hA0_val_eq : reachSetProb (matOfFloat A0) T v = reachSetProb (matOfFloat W) T v := by
        have hPA0 := matOfFloat_isStochastic hA0_rowpos
        have hall : ∀ x, reachSetProb (matOfFloat W) T x = reachSetProb (matOfFloat A0) T x :=
          eq_expectedReward_of_harmonic hPA0 hA0_T_abs (fun _ => 1)
            (fun x => reachSetProb (matOfFloat W) T x)
            (fun t ht => expectedReward_terminal hP hT_abs (fun _ => 1) ht)
            (fun x hnot => expectedReward_eq_zero_of_not_canReach hP
              (fun h => hnot ((hA0_reach_eq x).mpr h)) (fun _ => 1))
            (fun x hxT hcan => by
              have hxR : isR x = true := (hisR x).mpr ((hA0_reach_eq x).mp hcan)
              have hxT' : isT x = false := Bool.eq_false_iff.mpr fun h => hxT (of_decide_eq_true h)
              have hrow : ∀ w, matOfFloat A0 x w = matOfFloat W x w := fun w => by
                unfold matOfFloat
                have : ∀ y, A0 x y = W x y := fun y => by simp [A0, fpInitElim, hxR, hxT']
                simp_rw [this]
              simp_rw [hrow]
              exact expectedReward_eq_sum hP hT_abs (fun _ => 1) x)
        exact (hall v).symm
      -- Smallness lemma for `(2n + 6) * 2^(1 - ℓ) ≤ 1/2`
      have hsmall_step : ((2 * n + 6 : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ 1 / 2 := by
        have hnat : 2 * n + 6 ≤ 2 ^ (ℓ - 2) := by
          have h1 : 2 * n + 6 ≤ 8 * n := by omega
          have h2 : 8 * n ≤ 2 ^ (n + 3) := by
            have := nat_le_two_pow n
            rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]; linarith
          have h3 : n + 3 ≤ ℓ - 2 := by
            have : n + 5 ≤ ℓ := by nlinarith
            omega
          exact h1.trans (h2.trans (Nat.pow_le_pow_right (by omega) h3))
        have hcast : ((2 * n + 6 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ℓ - 2) := by exact_mod_cast hnat
        have hpow : (2 : ℝ) ^ (ℓ - 2) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) = 1 / 2 := by
          rw [show ((2 : ℝ) ^ (ℓ - 2)) = (2 : ℝ) ^ ((ℓ : ℤ) - 2) by
            rw [← zpow_natCast]; congr 1; omega]
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          have : ((ℓ : ℤ) - 2) + (1 - (ℓ : ℤ)) = -1 := by omega
          rw [this]; norm_num
        calc ((2 * n + 6 : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ))
            ≤ (2 : ℝ) ^ (ℓ - 2) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) :=
              mul_le_mul_of_nonneg_right hcast (zpow_pos (by norm_num) _).le
          _ = 1 / 2 := hpow
      -- Induction over a nodup list `L` of states in `R \ (T ∪ {v})`!
      have hfold : ∀ (L : List (Fin n)) (A : Fin n → Fin n → FloatNum) (dead : Finset (Fin n)),
          L.Nodup →
          (∀ u ∈ L, u ∉ T ∧ u ≠ v ∧ u ∉ dead) →
          (∀ i j, (A i j).IsPrec ℓ) →
          (∀ i, 0 < ∑ j : Fin n, (A i j).val) →
          (∀ t ∈ T, ∀ w, w ≠ t → (A t w).mantissa = 0) →
          (∀ x ∈ dead, ∀ w, w ≠ x → (A x w).mantissa = 0) →
          (∀ u ∈ L, CanReach (matOfFloat A) u T) →
          CanReach (matOfFloat A) v T →
          let A' := L.foldl (fpElimStep ℓ) A
          (∀ i j, (A' i j).IsPrec ℓ) ∧
          (∀ i, 0 < ∑ j : Fin n, (A' i j).val) ∧
          (∀ t ∈ T, ∀ w, w ≠ t → (A' t w).mantissa = 0) ∧
          (∀ x ∈ dead ∪ L.toFinset, ∀ w, w ≠ x → (A' x w).mantissa = 0) ∧
          CanReach (matOfFloat A') v T ∧
          |reachSetProb (matOfFloat A') T v - reachSetProb (matOfFloat A) T v| ≤
            (L.length : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
        intro L
        induction L with
        | nil =>
          intro A dead _ _ hAP hApos hAT hAd _ hAv
          refine ⟨hAP, hApos, hAT, ?_, hAv, by simp⟩
          simpa using hAd
        | cons u L ih =>
          intro A dead hnodup hL_prop hAP hApos hAT hAd hL_can hAv
          have hu_prop := hL_prop u List.mem_cons_self
          have huT : u ∉ T := hu_prop.1
          have huv : u ≠ v := hu_prop.2.1
          have hu_can : CanReach (matOfFloat A) u T := hL_can u List.mem_cons_self
          have hPA := matOfFloat_isStochastic hApos
          have hAT_abs : ∀ t ∈ T, matOfFloat A t t = 1 := fun t ht => by
            have hsum := hPA.row_sum t
            have h0 : ∑ w ∈ Finset.univ.erase t, matOfFloat A t w = 0 :=
              Finset.sum_eq_zero fun w hw => by
                have hm0 := hAT t ht w (Finset.mem_erase.mp hw).1
                unfold matOfFloat; rw [(A t w).val_eq_zero_iff.mpr hm0, zero_div]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), h0, add_zero] at hsum
            exact hsum
          have hu_nonabs : matOfFloat A u u < 1 := by
            by_contra hge
            have h1 : matOfFloat A u u = 1 := le_antisymm (hPA.le_one u u) (not_lt.mp hge)
            obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp hu_can
            have h0 : ∑ t ∈ T, stepProb (matOfFloat A) k u t = 0 :=
              Finset.sum_eq_zero fun t ht =>
                stepProb_absorbing_ne hPA h1 (fun h => huT (h ▸ ht)) k
            linarith
          set A1 := fpElimStep ℓ A u
          have hstep := fpElimStep_spec hℓ2 hAP hApos hu_nonabs
          have hA1P : ∀ i j, (A1 i j).IsPrec ℓ := fun i j => fpElimStep_isPrec hℓ2 A u i j
          have hA1pos : ∀ i, 0 < ∑ j : Fin n, (A1 i j).val := hstep.1
          have hPA1 := matOfFloat_isStochastic hA1pos
          have hA1T : ∀ t ∈ T, ∀ w, w ≠ t → (A1 t w).mantissa = 0 := fun t ht =>
            hstep.2.2.2 t (fun h => huT (h ▸ ht)) (hAT t ht)
          have hA1T_abs : ∀ t ∈ T, matOfFloat A1 t t = 1 := fun t ht => by
            have hsum := hPA1.row_sum t
            have h0 : ∑ w ∈ Finset.univ.erase t, matOfFloat A1 t w = 0 :=
              Finset.sum_eq_zero fun w hw => by
                have hm0 := hA1T t ht w (Finset.mem_erase.mp hw).1
                unfold matOfFloat; rw [(A1 t w).val_eq_zero_iff.mpr hm0, zero_div]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), h0, add_zero] at hsum
            exact hsum
          have hA1d : ∀ x ∈ insert u dead, ∀ w, w ≠ x → (A1 x w).mantissa = 0 := by
            intro x hx w hwx
            rcases Finset.mem_insert.mp hx with rfl | hxd
            · simp [A1, fpElimStep, fpAbsorbRow, hwx]
            · exact hstep.2.2.2 x (fun h => hu_prop.2.2 (h ▸ hxd)) (hAd x hxd) w hwx
          have hcan_elim : ∀ x, x ≠ u → CanReach (matOfFloat A) x T →
              CanReach (matOfFloat A1) x T := by
            intro x hxu hcan
            have hreach_elim : CanReach (eliminateState (matOfFloat A) u) x T := by
              have hval := eliminateState_expectedReward hPA hAT_abs (fun _ => 1) huT hu_nonabs hxu
              have hpos_val : 0 < expectedReward (matOfFloat A) T (fun _ => 1) x := by
                obtain ⟨k, _, hk⟩ := stepProb_pos_of_canReach_min hPA hcan
                have hle : ∑ t ∈ T, stepProb (matOfFloat A) k x t ≤
                    expectedReward (matOfFloat A) T (fun _ => 1) x := by
                  rw [expectedReward_eq_sum_terminals]
                  refine Finset.sum_le_sum fun t _ => ?_
                  rw [mul_one]; exact stepProb_le_reachAbsorbingProb hPA k x t
                linarith
              by_contra hnot
              have h0 := expectedReward_eq_zero_of_not_canReach
                (eliminateState_isStochastic hPA hu_nonabs) hnot (fun _ => 1)
              linarith
            have hPelim := eliminateState_isStochastic hPA hu_nonabs
            have hsame0 : ∀ a b, matOfFloat A1 a b = 0 ↔ eliminateState (matOfFloat A) u a b = 0 :=
              fun a b =>
                ⟨fun h0 => le_antisymm
                  (not_lt.mp fun hp => by linarith [(hstep.2.2.1 a b).mpr hp]) (hPelim.nonneg a b),
                 fun h0 => le_antisymm
                  (not_lt.mp fun hp => by linarith [(hstep.2.2.1 a b).mp hp]) (hPA1.nonneg a b)⟩
            exact (canReach_iff_of_same_support hPA1 hPelim hsame0 x T).mpr hreach_elim
          have hdiff_step : |reachSetProb (matOfFloat A1) T v - reachSetProb (matOfFloat A) T v| ≤
              16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            have heq := eliminateState_expectedReward hPA hAT_abs (fun _ => 1)
              huT hu_nonabs huv.symm
            change reachSetProb (eliminateState (matOfFloat A) u) T v =
              reachSetProb (matOfFloat A) T v at heq
            rw [← heq]
            have hPelim := eliminateState_isStochastic hPA hu_nonabs
            have hPelimT : ∀ t ∈ T, eliminateState (matOfFloat A) u t t = 1 := fun t ht => by
              have htu : t ≠ u := fun h => huT (h ▸ ht)
              have h0 : matOfFloat A t u = 0 := hPA.eq_zero_of_absorbing (hAT_abs t ht) htu.symm
              rw [eliminateState_of_ne_of_ne _ htu htu, hAT_abs t ht, h0]; simp
            have hrel : ∀ i j, RelClose (4 * ((2 * n + 6 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)))
                (matOfFloat A1 i j) (eliminateState (matOfFloat A) u i j) := fun i j =>
              (hstep.2.1 i j).relClose_of_small hℓ2 hsmall_step
            have hsol := solan_continuity_reachability_tight hPA1 hPelim hA1T_abs hPelimT
              (by positivity) hrel v
            simp only [Fintype.card_fin] at hsol
            have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
            have hbd : (n : ℝ) * (4 * ((2 * n + 6 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) / 2) ≤
                16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
              have hlin : (n : ℝ) * (4 * ((2 * n + 6 : ℕ) : ℝ) / 2) ≤ 16 * (n : ℝ) ^ 2 := by
                push_cast; nlinarith [hnR]
              have hmul := mul_le_mul_of_nonneg_right hlin h2p
              linarith
            exact hsol.trans hbd
          have hnodup_L : L.Nodup := (List.nodup_cons.mp hnodup).2
          have hu_notL : u ∉ L := (List.nodup_cons.mp hnodup).1
          have hih := ih A1 (insert u dead) hnodup_L
            (fun w hw => ⟨(hL_prop w (List.mem_cons_of_mem u hw)).1,
              (hL_prop w (List.mem_cons_of_mem u hw)).2.1,
              fun hmem => by
                rcases Finset.mem_insert.mp hmem with rfl | hd
                · exact hu_notL hw
                · exact (hL_prop w (List.mem_cons_of_mem u hw)).2.2 hd⟩)
            hA1P hA1pos hA1T hA1d
            (fun w hw => hcan_elim w (fun h => hu_notL (h ▸ hw))
              (hL_can w (List.mem_cons_of_mem u hw)))
            (hcan_elim v huv.symm hAv)
          have hset_eq : dead ∪ (u :: L).toFinset = insert u dead ∪ L.toFinset := by
            ext x; simp
          refine ⟨hih.1, hih.2.1, hih.2.2.1, ?_, hih.2.2.2.2.1, ?_⟩
          · rw [hset_eq]; exact hih.2.2.2.1
          · change |reachSetProb (matOfFloat (L.foldl (fpElimStep ℓ) A1)) T v -
                reachSetProb (matOfFloat A) T v| ≤ _
            have htri := abs_add_le
              (reachSetProb (matOfFloat (L.foldl (fpElimStep ℓ) A1)) T v -
                reachSetProb (matOfFloat A1) T v)
              (reachSetProb (matOfFloat A1) T v - reachSetProb (matOfFloat A) T v)
            have hring : (reachSetProb (matOfFloat (L.foldl (fpElimStep ℓ) A1)) T v -
                reachSetProb (matOfFloat A1) T v) +
                (reachSetProb (matOfFloat A1) T v - reachSetProb (matOfFloat A) T v) =
                reachSetProb (matOfFloat (L.foldl (fpElimStep ℓ) A1)) T v -
                  reachSetProb (matOfFloat A) T v := by ring
            rw [hring] at htri
            calc _ ≤ (L.length : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) +
                  16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) :=
                htri.trans (add_le_add hih.2.2.2.2.2 hdiff_step)
              _ = (((u :: L).length : ℕ) : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
                simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      let dead0 : Finset (Fin n) := Finset.univ.filter fun x => isR x = false
      have hres := hfold toElim A0 dead0
        ((List.nodup_finRange n).filter _)
        (fun u hu => by
          simp only [toElim, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
            Bool.not_eq_true', decide_eq_true_eq] at hu
          refine ⟨fun hT => by simp [isT, hT] at hu, hu.2, fun hd => ?_⟩
          have h1 := (Finset.mem_filter.mp hd).2
          rw [hu.1.1] at h1; exact Bool.noConfusion h1)
        hA0_prec hA0_rowpos hA0_T
        (fun x hx => hA0_notR x (Finset.mem_filter.mp hx).2)
        (fun u hu => by
          simp only [toElim, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true] at hu
          exact (hA0_reach_eq u).mpr ((hisR u).mp hu.1.1))
        ((hA0_reach_eq v).mpr ((hisR v).mp hvR))
      -- Now in `Af`, EVERY state `w ≠ v` is either in `T` (absorbing) or in
      -- `dead0 ∪ toElim.toFinset` (absorbing outside `T`)!
      have hPAf := matOfFloat_isStochastic hres.2.1
      have hAfT_abs : ∀ t ∈ T, matOfFloat Af t t = 1 := fun t ht => by
        have hsum := hPAf.row_sum t
        have h0 : ∑ w ∈ Finset.univ.erase t, matOfFloat Af t w = 0 :=
          Finset.sum_eq_zero fun w hw => by
            have hm0 := hres.2.2.1 t ht w (Finset.mem_erase.mp hw).1
            unfold matOfFloat; rw [(Af t w).val_eq_zero_iff.mpr hm0, zero_div]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), h0, add_zero] at hsum
        exact hsum
      have hAf_other_zero : ∀ w : Fin n, w ≠ v → w ∉ T → reachSetProb (matOfFloat Af) T w = 0 := by
        intro w hwv hwT
        have hmem_dead : w ∈ dead0 ∪ toElim.toFinset := by
          by_cases hwR : isR w = true
          · apply Finset.mem_union_right
            have hwTf : isT w = false := Bool.eq_false_iff.mpr fun h => hwT (of_decide_eq_true h)
            simp [toElim, hwR, hwTf, hwv]
          · apply Finset.mem_union_left
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, Bool.eq_false_iff.mpr hwR⟩
        have hw_abs : matOfFloat Af w w = 1 := by
          have hsum := hPAf.row_sum w
          have h0 : ∑ z ∈ Finset.univ.erase w, matOfFloat Af w z = 0 :=
            Finset.sum_eq_zero fun z hz => by
              have hm0 := hres.2.2.2.1 w hmem_dead z (Finset.mem_erase.mp hz).1
              unfold matOfFloat; rw [(Af w z).val_eq_zero_iff.mpr hm0, zero_div]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), h0, add_zero] at hsum
          exact hsum
        refine expectedReward_eq_zero_of_not_canReach hPAf ?_ (fun _ => 1)
        intro hcan
        obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp hcan
        have h0 : ∑ t ∈ T, stepProb (matOfFloat Af) k w t = 0 :=
          Finset.sum_eq_zero fun t ht =>
            stepProb_absorbing_ne hPAf hw_abs (fun h => hwT (h ▸ ht)) k
        linarith
      -- Exact readout formula for `reachSetProb (matOfFloat Af) T v`!
      set numEx : ℝ := ∑ t ∈ T, (Af v t).val
      set denEx : ℝ := ∑ w ∈ Finset.univ.erase v, (Af v w).val
      have hv_nonabs : matOfFloat Af v v < 1 := by
        by_contra hge
        have h1 : matOfFloat Af v v = 1 := le_antisymm (hPAf.le_one v v) (not_lt.mp hge)
        obtain ⟨k, hk⟩ := (canReach_iff_exists _ _ _).mp hres.2.2.2.2.1
        have h0 : ∑ t ∈ T, stepProb (matOfFloat Af) k v t = 0 :=
          Finset.sum_eq_zero fun t ht =>
            stepProb_absorbing_ne hPAf h1 (fun h => hvT' (h ▸ ht)) k
        linarith
      have hdenEx_pos : 0 < denEx := by
        have hSv := hres.2.1 v
        have hsplit : ∑ w : Fin n, (Af v w).val = (Af v v).val + denEx :=
          (Finset.add_sum_erase Finset.univ (fun w => (Af v w).val) (Finset.mem_univ v)).symm
        unfold matOfFloat at hv_nonabs
        have hlt : (Af v v).val < ∑ w : Fin n, (Af v w).val := by
          rwa [div_lt_one hSv] at hv_nonabs
        linarith
      have hreadout_exact : reachSetProb (matOfFloat Af) T v = numEx / denEx := by
        have hstep := expectedReward_eq_sum hPAf hAfT_abs (fun _ => 1) v
        change reachSetProb (matOfFloat Af) T v =
          ∑ w : Fin n, matOfFloat Af v w * reachSetProb (matOfFloat Af) T w at hstep
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hstep
        have hrest : ∑ w ∈ Finset.univ.erase v,
            matOfFloat Af v w * reachSetProb (matOfFloat Af) T w =
            ∑ t ∈ T, matOfFloat Af v t := by
          have hsub : T ⊆ Finset.univ.erase v := fun t ht =>
            Finset.mem_erase.mpr ⟨fun h => hvT' (h ▸ ht), Finset.mem_univ t⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun t ht => ?_
            rw [reachSetProb_eq_expectedReward,
              expectedReward_terminal hPAf hAfT_abs (fun _ => 1) ht, mul_one]
          · intro w hw hwT
            rw [hAf_other_zero w (Finset.mem_erase.mp hw).1 hwT, mul_zero]
        rw [hrest] at hstep
        have hSv : 0 < ∑ w : Fin n, (Af v w).val := hres.2.1 v
        have h1m : 1 - matOfFloat Af v v = denEx / ∑ w : Fin n, (Af v w).val := by
          unfold matOfFloat
          have hsplit : ∑ w : Fin n, (Af v w).val = (Af v v).val + denEx :=
            (Finset.add_sum_erase Finset.univ (fun w => (Af v w).val) (Finset.mem_univ v)).symm
          field_simp [hSv.ne']; linarith
        have hTsum : ∑ t ∈ T, matOfFloat Af v t = numEx / ∑ w : Fin n, (Af v w).val := by
          unfold matOfFloat; rw [← Finset.sum_div]
        have hmul : (1 - matOfFloat Af v v) * reachSetProb (matOfFloat Af) T v =
            ∑ t ∈ T, matOfFloat Af v t := by linarith
        rw [h1m, hTsum] at hmul
        have hmul' : denEx * reachSetProb (matOfFloat Af) T v = numEx := by
          have hne : ∑ w : Fin n, (Af v w).val ≠ 0 := hSv.ne'
          have := congrArg (· * ∑ w : Fin n, (Af v w).val) hmul
          field_simp [hne] at this
          linarith
        exact eq_div_of_mul_eq hdenEx_pos.ne' (by linarith)
      set num := fpSumList ℓ (((List.finRange n).filter isT).map fun t => Af v t)
      set den := fpSumList ℓ
        (((List.finRange n).filter fun w => decide (w ≠ v)).map fun w => Af v w)
      have hnum_close : IsClose ℓ n num.val numEx := by
        have h := fpSumList_filter_finRange_isClose hℓ2 isT (fun t => Af v t) (fun t => hres.1 v t)
        have hf : Finset.univ.filter (fun x : Fin n => isT x = true) = T := by
          ext x; simp [isT]
        rwa [hf] at h
      have hden_close : IsClose ℓ n den.val denEx := by
        have h := fpSumList_filter_finRange_isClose hℓ2 (fun w => decide (w ≠ v))
          (fun w => Af v w) (fun w => hres.1 v w)
        have hf : Finset.univ.filter (fun x : Fin n => decide (x ≠ v) = true) =
            Finset.univ.erase v := by ext x; simp
        rwa [hf] at h
      have hdiv_close : IsClose ℓ (2 * n + 1) (fpDiv ℓ num den).val (numEx / denEx) := by
        have h := fpDiv_isClose hℓ2 hnum_close hden_close hdenEx_pos
        rwa [show n + n + 1 = 2 * n + 1 by omega] at h
      have hsmall_div : ((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ)) ≤ 1 / 2 := by
        have hle : ((2 * n + 1 : ℕ) : ℝ) ≤ ((2 * n + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        exact (mul_le_mul_of_nonneg_right hle (zpow_pos (by norm_num) _).le).trans hsmall_step
      have hdiv_rel := hdiv_close.relClose_of_small hℓ2 hsmall_div
      have hread_le1 : numEx / denEx ≤ 1 := by
        rw [← hreadout_exact]
        exact expectedReward_le_one hPAf hAfT_abs (fun _ _ => le_rfl) v
      have hread_err : |(fpDiv ℓ num den).val - reachSetProb (matOfFloat Af) T v| ≤
          8 * ((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [hreadout_exact, abs_le]
        set εr := 4 * ((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
        have hrc1 : (fpDiv ℓ num den).val ≤ (1 + εr) * (numEx / denEx) := hdiv_rel.1
        have hrc2 : numEx / denEx ≤ (1 + εr) * (fpDiv ℓ num den).val := hdiv_rel.2
        have hε_nn : 0 ≤ εr := by positivity
        have hε_le1 : εr ≤ 1 := by
          have h2pow : (2 : ℝ) ^ (1 - (ℓ : ℤ)) = 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          have : εr = 2 * (((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (1 - (ℓ : ℤ))) := by
            dsimp only [εr]; rw [h2pow]; ring
          linarith [hsmall_div]
        have hnn : 0 ≤ numEx / denEx := div_nonneg
          (Finset.sum_nonneg fun t _ => (Af v t).val_nonneg) hdenEx_pos.le
        have hfp_le2 : (fpDiv ℓ num den).val ≤ 2 := by nlinarith
        constructor <;> nlinarith
      have hlen_le : toElim.length ≤ n := (List.length_filter_le _ _).trans (by simp)
      have hlenR : (toElim.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := (zpow_pos (by norm_num) _).le
      refine ⟨fpDiv_isPrec ℓ num den, ?_⟩
      rw [← hA0_val_eq]
      have htri := abs_add_le
        ((fpDiv ℓ num den).val - reachSetProb (matOfFloat Af) T v)
        (reachSetProb (matOfFloat Af) T v - reachSetProb (matOfFloat A0) T v)
      have hring : ((fpDiv ℓ num den).val - reachSetProb (matOfFloat Af) T v) +
          (reachSetProb (matOfFloat Af) T v - reachSetProb (matOfFloat A0) T v) =
          (fpDiv ℓ num den).val - reachSetProb (matOfFloat A0) T v := by ring
      rw [hring] at htri
      have hfold_err := hres.2.2.2.2.2
      have hstep_bd : (toElim.length : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) ≤
          16 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        calc (toElim.length : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)))
            ≤ (n : ℝ) * (16 * (n : ℝ) ^ 2 * (2 : ℝ) ^ (-(ℓ : ℤ))) :=
              mul_le_mul_of_nonneg_right hlenR (by positivity)
          _ = 16 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by ring
      have hfin : 8 * ((2 * n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ)) +
          16 * (n : ℝ) ^ 3 * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤
          80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        push_cast
        have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hn3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
        have hn4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := by nlinarith
        nlinarith
      linarith
    · have hnotR : (!fpReachMask W T v) = true := by simp [Bool.eq_false_iff.mpr hvR]
      simp only [hnotR, ↓reduceIte]
      have h0 : reachSetProb (matOfFloat W) T v = 0 :=
        expectedReward_eq_zero_of_not_canReach hP (fun h => hvR ((hisR v).mpr h)) (fun _ => 1)
      refine ⟨Nat.two_pow_pos ℓ, ?_⟩
      rw [h0, FloatNum.val_zero_mantissa, sub_self, abs_zero]
      positivity

end Papers.arxiv_2508_15356
