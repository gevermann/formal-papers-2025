module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alankrita Bhatt, Or Ordentlich, Oron Sabag,
   "Optimal Online Bookmaking for Binary Games", arXiv:2501.06923v1,
   https://arxiv.org/abs/2501.06923v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06923.BiBalancedTrees

import Mathlib.Tactic.Positivity

/-!
# Optimal Online Bookmaking Algorithm and Main Minimax Theorem

Section 2.1 (`\label{alg:bets_for_bin_2}`), Section 2.2 (`\label{eq:strategy_continuous}`,
`\label{eq:strategy_continuous2}`), Section 3.3 (`\label{th:main_strategy}`), and Sections 1 & 3.4
(`\label{th:main}`, `\label{eq:opt_loss_theorem}`) of Alankrita Bhatt, Or Ordentlich, and
Oron Sabag, *Optimal Online Bookmaking for Binary Games* (`arXiv:2501.06923`, `Bookmaking_TIT.tex`
lines 205–222, 287–338, 650–698).

## Main declarations

- **Optimal house loss**: `binaryOptHouseLoss_eq_ofReal`, `optHouseLoss_bookmaking_binary`.
- **Forward value-function recursion**: `algStateUpdate`, `algState`, `algOddFromState`,
  `subtreeAt`, `algOdd_mem_Ioo`, `algOddFromState_algState_sqrt_mem_Ioo`,
  `algOddFromState_root_eq_half`, `isBiBalanced_subtreeAt`, `forward_recursion_of_isBiBalanced`.
- **Algorithm 1 (decisive gamblers)**: `algDecisiveStrategy`, `algDecisiveStrategy_zero`,
  `algDecisiveStrategy_succ_zero`, `algDecisiveStrategy_eq_stateOdd`,
  `algDecisiveStrategy_mem_Ioo`, `isBiBalanced_algDecisiveStrategy`,
  `algDecisiveStrategy_two_eq`, `binarySkeletonGameLoss_eq_of_isBiBalanced_self`,
  `binarySkeletonGameLoss_algDecisiveStrategy`, `binarySkeletonStrategyLoss_algDecisiveStrategy`,
  `gameLoss_expectedSkeleton_algDecisiveStrategy`.
- **Continuous-bet extension & minimax optimality**: `algContinuousStrategy`,
  `algContinuousHouseStrategy`, `algContinuousHouseStrategy_eq_expectedSkeleton`,
  `algContinuousStrategy_sum_eq`, `algContinuousStrategy_eq_integral`,
  `binaryGameLoss_algContinuousStrategy_le`, `binaryStrategyLoss_algContinuousStrategy_eq`,
  `gameLoss_algContinuousHouseStrategy_le`, `gameLoss_algContinuousHouseStrategy_decisive`,
  `strategyLoss_algContinuousHouseStrategy_eq`.

## Source correspondence

In `Bookmaking_TIT.tex`:
- Theorem 1 part 1 (`\label{th:main}`, `\label{eq:opt_loss_theorem}`, L207–211, L682–687):
  `binaryOptHouseLoss_eq_ofReal`, `optHouseLoss_bookmaking_binary`.
- Theorem 4 (`\label{th:main_strategy}`, `\label{eq:opt_strategy_recur}`,
  `\label{eq:th_opt_strategy_biblan}`, L652–678): `algStateUpdate`, `algState`, `algOddFromState`,
  `subtreeAt`, `algOdd_mem_Ioo`, `isBiBalanced_subtreeAt`, `forward_recursion_of_isBiBalanced`.
- Algorithm 1 (`\label{alg:bets_for_bin_2}`, L297–316) & Theorem 1 part 2 (L212–216, L688–695):
  `algDecisiveStrategy`, `algDecisiveStrategy_zero`, `algDecisiveStrategy_eq_stateOdd`,
  `algOddFromState_root_eq_half`, `isBiBalanced_algDecisiveStrategy`,
  `binarySkeletonGameLoss_algDecisiveStrategy`, `binarySkeletonStrategyLoss_algDecisiveStrategy`,
  `gameLoss_expectedSkeleton_algDecisiveStrategy`.
- Continuous-bet algorithm (`\label{eq:strategy_continuous}`, `\label{eq:strategy_continuous2}`,
  L319–337) & Theorem 1 part 3 (L216–218, L696–697): `algContinuousStrategy`,
  `algContinuousHouseStrategy`, `algContinuousStrategy_sum_eq`,
  `algContinuousStrategy_eq_integral`, `binaryGameLoss_algContinuousStrategy_le`,
  `binaryStrategyLoss_algContinuousStrategy_eq`, `gameLoss_algContinuousHouseStrategy_le`,
  `strategyLoss_algContinuousHouseStrategy_eq`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.«arxiv_2501_06923»

section OptHouseLoss

/-- Exact optimal binary house loss: for every horizon `T : ℕ`, `binaryOptHouseLoss T` equals
`ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem binaryOptHouseLoss_eq_ofReal (T : ℕ) :
    binaryOptHouseLoss T = ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rcases T.eq_zero_or_pos with rfl | hT
  · have hzero : ∀ r : BinaryStrategy 0, binaryStrategyLoss r = 0 := fun r ↦ by
      rw [binaryStrategyLoss_def]
      have hgame : ∀ q : Fin 0 → Set.Icc (0 : ℝ) 1, binaryGameLoss r q = 0 := fun q ↦ by
        rw [binaryGameLoss_def, binaryAccumZero_def, binaryAccumOne_def, Fin.sum_univ_zero,
          Fin.sum_univ_zero, max_self]
      simp_rw [hgame]
      exact ciSup_const
    rw [binaryOptHouseLoss_def]
    simp_rw [hzero]
    rw [ciInf_const]
    simp
  · obtain ⟨r, hEq, hOpt⟩ := exists_optimal_isEqualizing hT
    obtain ⟨_, hFin⟩ := isEqualizing_mem_Ioo hT hEq
    let x0 : Fin T → Bool := fun _ ↦ false
    have hconst : ∀ x : Fin T → Bool, lastBetLoss hT r x = lastBetLoss hT r x0 :=
      fun x ↦ hEq x x0
    have hStrat : binarySkeletonStrategyLoss r = lastBetLoss hT r x0 := by
      rw [sup_binarySkeletonGameLoss_eq_sup_lastBetLoss hT r]
      simp_rw [hconst]
      exact ciSup_const
    have hL_lt : lastBetLoss hT r x0 < ⊤ := hStrat ▸ hFin
    let V : ℝ := (lastBetLoss hT r x0).toReal
    have hV_eq : ENNReal.ofReal V = lastBetLoss hT r x0 := ENNReal.ofReal_toReal hL_lt.ne
    have hBi : IsBiBalanced hT r V V := by
      rw [isBiBalanced_def]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [← lastBetLoss_of_false hT r hx, hEq x x0, hV_eq]
      · rw [← lastBetLoss_of_true hT r hx, hEq x x0, hV_eq]
    obtain ⟨hTV, hbal⟩ := (exists_isBiBalanced_iff hT V V).mp ⟨r, hBi⟩
    have hV_val : V = (T : ℝ) + Real.sqrt T := (balTransform_fixed_iff hT hTV).mp hbal.symm
    rw [← hOpt, hStrat, ← hV_eq, hV_val]

/-- Exact optimal house loss for the `m = 2` online bookmaking game in simplex form:
`optHouseLoss 2 T bookmakingLossVec = ENNReal.ofReal (T + Real.sqrt T)` for every `T : ℕ`. -/
theorem optHouseLoss_bookmaking_binary (T : ℕ) :
    optHouseLoss 2 T bookmakingLossVec = ENNReal.ofReal ((T : ℝ) + Real.sqrt T) :=
  (optHouseLoss_two_eq_binaryOptHouseLoss T).trans (binaryOptHouseLoss_eq_ofReal T)

end OptHouseLoss

section ForwardRecursion

/-- Single-step forward value-function update along bet `b : Bool` with remaining depth `d` after
the bet: observing `false` sets the team-0 value to `balTransform d st.2`, while observing `true`
sets the team-1 value to `balTransform d st.1`. -/
def algStateUpdate (d : ℕ) (st : ℝ × ℝ) (b : Bool) : ℝ × ℝ :=
  if b then (st.1, balTransform d st.1) else (balTransform d st.2, st.2)

lemma algStateUpdate_def (d : ℕ) (st : ℝ × ℝ) (b : Bool) :
    algStateUpdate d st b =
      if b then (st.1, balTransform d st.1) else (balTransform d st.2, st.2) := rfl
@[simp, grind =] lemma algStateUpdate_false (d : ℕ) (st : ℝ × ℝ) :
    algStateUpdate d st false = (balTransform d st.2, st.2) := rfl
@[simp, grind =] lemma algStateUpdate_true (d : ℕ) (st : ℝ × ℝ) :
    algStateUpdate d st true = (st.1, balTransform d st.1) := rfl

/-- Forward recursive individual value state `(V^0_p, V^1_p)` along a length-`k` decisive
prefix `p : Fin k → Bool` in a horizon-`T` game starting from root values `(a0, b0)`. -/
def algState (T : ℕ) (a0 b0 : ℝ) : ∀ k : ℕ, (Fin k → Bool) → ℝ × ℝ
  | 0, _ => (a0, b0)
  | k + 1, p => algStateUpdate (T - (k + 1)) (algState T a0 b0 k (Fin.init p)) (p (Fin.last k))

@[simp] lemma algState_zero (T : ℕ) (a0 b0 : ℝ) (p : Fin 0 → Bool) :
    algState T a0 b0 0 p = (a0, b0) := rfl
lemma algState_succ (T : ℕ) (a0 b0 : ℝ) (k : ℕ) (p : Fin (k + 1) → Bool) :
    algState T a0 b0 (k + 1) p =
      algStateUpdate (T - (k + 1)) (algState T a0 b0 k (Fin.init p)) (p (Fin.last k)) := rfl

lemma algState_snoc_true_snd (T : ℕ) (a0 b0 : ℝ) (k : ℕ) (p : Fin k → Bool) :
    (algState T a0 b0 (k + 1) (Fin.snoc p true)).2 =
      balTransform (T - (k + 1)) (algState T a0 b0 k p).1 := by
  rw [algState_succ, Fin.init_snoc, Fin.snoc_last, algStateUpdate_true]

private lemma algState_succ_tail (d : ℕ) (a0 b0 : ℝ) :
    ∀ (k : ℕ) (p : Fin (k + 1) → Bool),
      algState (d + 1) a0 b0 (k + 1) p =
        let st1 := algStateUpdate d (a0, b0) (p 0)
        algState d st1.1 st1.2 k (Fin.tail p)
  | 0, p => by simp [algState_succ]
  | k + 1, p => by
      rw [algState_succ, algState_succ_tail d a0 b0 k (Fin.init p)]
      have h0 : Fin.init p 0 = p 0 := rfl
      have htail : Fin.tail (Fin.init p) = Fin.init (Fin.tail p) := by
        ext i; simp [Fin.tail, Fin.init]
      have hlast : p (Fin.last (k + 1)) = Fin.tail p (Fin.last k) := rfl
      rw [h0, htail, hlast, show d + 1 - (k + 1 + 1) = d - (k + 1) from by omega, algState_succ]

/-- Bookmaker odd `1 / (st.2 - balTransform dNext st.1)` induced by state `st` and remaining
depth `dNext` after the round. -/
def algOddFromState (dNext : ℕ) (st : ℝ × ℝ) : ℝ :=
  1 / (st.2 - balTransform dNext st.1)

lemma algOddFromState_def (dNext : ℕ) (st : ℝ × ℝ) :
    algOddFromState dNext st = 1 / (st.2 - balTransform dNext st.1) := rfl

/-- Depth-`(d - k)` subtree strategy obtained by restricting a depth-`d` binary skeleton strategy
`r` to extensions of prefix `p : Fin k → Bool` (`k < d`). -/
def subtreeAt {d : ℕ} (k : ℕ) (hk : k < d) (r : BinarySkeletonStrategy d)
    (p : Fin k → Bool) : BinarySkeletonStrategy (d - k) :=
  match k, d, hk, r, p with
  | 0, _, _, r, _ => r
  | _ + 1, 0, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, d + 1, hk, r, p =>
      (Nat.succ_sub_succ d k).symm ▸
        if p 0 then subtreeAt k (Nat.lt_of_succ_lt_succ hk) (rightSubtree r) (Fin.tail p)
        else subtreeAt k (Nat.lt_of_succ_lt_succ hk) (leftSubtree r) (Fin.tail p)

@[simp] lemma subtreeAt_zero {d : ℕ} (hd : 0 < d) (r : BinarySkeletonStrategy d)
    (p : Fin 0 → Bool) : subtreeAt 0 hd r p = r := by simp [subtreeAt]
@[simp] lemma subtreeAt_succ {d k : ℕ} (hk : k + 1 < d + 1)
    (r : BinarySkeletonStrategy (d + 1)) (p : Fin (k + 1) → Bool) :
    subtreeAt (k + 1) hk r p =
      (Nat.succ_sub_succ d k).symm ▸
        if p 0 then subtreeAt k (Nat.lt_of_succ_lt_succ hk) (rightSubtree r) (Fin.tail p)
        else subtreeAt k (Nat.lt_of_succ_lt_succ hk) (leftSubtree r) (Fin.tail p) := by
  simp [subtreeAt]

private lemma cast_strategy_zero {a b : ℕ} (hab : a = b) (ha : 0 < a) (hb : 0 < b)
    (r : BinarySkeletonStrategy a) :
    (hab ▸ r) ⟨0, hb⟩ Fin.elim0 = r ⟨0, ha⟩ Fin.elim0 := by subst hab; rfl

private lemma isBiBalanced_cast {a b : ℕ} (hab : a = b) {ha : 0 < a}
    {r : BinarySkeletonStrategy a} {V0 V1 : ℝ} (hr : IsBiBalanced ha r V0 V1) :
    IsBiBalanced (hab ▸ ha) (hab ▸ r) V0 V1 := by subst hab; exact hr

private lemma subtreeAt_root_eq : ∀ {d : ℕ} (k : ℕ) (hk : k < d) (r : BinarySkeletonStrategy d)
    (p : Fin k → Bool),
    subtreeAt k hk r p ⟨0, Nat.sub_pos_of_lt hk⟩ Fin.elim0 = r ⟨k, hk⟩ p
  | _, 0, hk, r, p => by
      rw [subtreeAt_zero]
      congr 1; exact Subsingleton.elim _ _
  | 0, _ + 1, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | d + 1, k + 1, hk, r, p => by
      have hk' : k < d := Nat.lt_of_succ_lt_succ hk
      rw [subtreeAt_succ, cast_strategy_zero (Nat.succ_sub_succ d k).symm (Nat.sub_pos_of_lt hk')]
      cases hp0 : p 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [subtreeAt_root_eq k hk' (leftSubtree r) (Fin.tail p), leftSubtree_apply]
        congr 1; rw [← hp0, Fin.cons_self_tail]
      · simp only [↓reduceIte]
        rw [subtreeAt_root_eq k hk' (rightSubtree r) (Fin.tail p), rightSubtree_apply]
        congr 1; rw [← hp0, Fin.cons_self_tail]

/-- Whenever `(V0p, V1p)` satisfies `(dNext + 1 : ℝ) < V1p` and
`V0p = balTransform (dNext + 1) V1p`, the odd `1 / (V1p - balTransform dNext V0p)` lies strictly
in `(0, 1)`. -/
theorem algOdd_mem_Ioo {dNext : ℕ} {V0p V1p : ℝ}
    (hV1 : ((dNext + 1 : ℕ) : ℝ) < V1p) (hbal : V0p = balTransform (dNext + 1) V1p) :
    1 / (V1p - balTransform dNext V0p) ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases dNext with _ | m
  · have h1 : (1 : ℝ) < V1p := by simpa using hV1
    rw [balTransform_zero, sub_zero]
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr h1⟩
  · let d : ℕ := m + 1
    have hV1' : ((d + 1 : ℕ) : ℝ) < V1p := hV1
    have hV0 : ((d + 1 : ℕ) : ℝ) < V0p := hbal ▸ balTransform_gt (Nat.succ_pos d) hV1'
    have hdd : (d : ℝ) + 1 = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
    have hdb : (d : ℝ) < V1p := by linarith
    have hda : (d : ℝ) < V0p := by linarith
    let u : ℝ := V1p - d
    let v : ℝ := V0p - d
    have hu1 : 1 < u := by dsimp [u]; linarith
    have hv1 : 1 < v := by dsimp [v]; linarith
    have hbal_sub := balTransform_sub_self (d + 1) hV1'.ne'
    have hsub_eq : v - 1 = ((d : ℝ) + 1) / (u - 1) := by
      rw [← hdd] at hbal_sub
      rw [← hbal] at hbal_sub
      simpa [u, v, sub_sub] using hbal_sub
    have huv_prod : u * v - d = u + v := by
      have hmul := (eq_div_iff (sub_pos.mpr hu1).ne').mp hsub_eq
      linarith
    have hfa := balTransform_sub_self d hda.ne'
    have hden_eq : V1p - balTransform d V0p = (u + v) / v := by
      have hv_ne : v ≠ 0 := (by linarith : 0 < v).ne'
      rw [show V1p - balTransform d V0p = u - d / v by linarith]
      field_simp; linarith
    rw [hden_eq, one_div_div]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma balTransform_pred_add_sqrt {T : ℕ} (hT : 0 < T) :
    balTransform (T - 1) ((T : ℝ) + Real.sqrt T) = (T : ℝ) + Real.sqrt T - 2 := by
  rcases T with _ | d
  · exact absurd hT (lt_irrefl 0)
  · rcases d with _ | m
    · simp [balTransform_zero]; norm_num
    · let T_real : ℝ := ((m + 2 : ℕ) : ℝ)
      let d_real : ℝ := ((m + 1 : ℕ) : ℝ)
      have hTd : T_real = d_real + 1 := by dsimp [T_real, d_real]; push_cast; ring
      have hTpos : (0 : ℝ) < T_real := by dsimp [T_real]; positivity
      have hsqrt1 : 1 < Real.sqrt T_real := by
        rw [Real.lt_sqrt zero_le_one]; dsimp [T_real]; norm_cast; omega
      let x : ℝ := T_real + Real.sqrt T_real
      have hxd : d_real < x := by dsimp [x]; linarith
      have hsub := balTransform_sub_self (m + 1) hxd.ne'
      have hden_ne : x - d_real ≠ 0 := (sub_pos.mpr hxd).ne'
      have hsq : Real.sqrt T_real ^ 2 = T_real := Real.sq_sqrt hTpos.le
      have hdiv_eq : d_real / (x - d_real) = x - 2 - d_real := by
        rw [div_eq_iff hden_ne]
        dsimp [x]
        nlinarith [hsq, hTd]
      rw [show m + 2 - 1 = m + 1 from rfl]
      change balTransform (m + 1) x = x - 2
      dsimp [d_real] at hdiv_eq
      linarith

/-- At the root of an optimal horizon-`T` tree (`0 < T`) with value `x = T + Real.sqrt T`,
the induced odd `1 / (x - balTransform (T - 1) (balTransform T x))` equals `1 / 2`. -/
theorem algOddFromState_root_eq_half {T : ℕ} (hT : 0 < T) :
    let x := (T : ℝ) + Real.sqrt T
    1 / (x - balTransform (T - 1) (balTransform T x)) = 1 / 2 := by
  intro x
  have hx : (T : ℝ) < x := lt_add_of_pos_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
  have hfix : balTransform T x = x := (balTransform_fixed_iff hT hx).mpr rfl
  rw [hfix, balTransform_pred_add_sqrt hT]
  ring

private lemma algState_invariant {T : ℕ} (a0 b0 : ℝ) (hT : 0 < T)
    (hV1 : (T : ℝ) < b0) (hbal : a0 = balTransform T b0) :
    ∀ k < T, ∀ (p : Fin k → Bool),
      let st := algState T a0 b0 k p
      ((T - k : ℕ) : ℝ) < st.1 ∧ ((T - k : ℕ) : ℝ) < st.2 ∧ st.1 = balTransform (T - k) st.2
  | 0, _, _ => by
      simpa using ⟨hbal ▸ balTransform_gt hT hV1, hV1, hbal⟩
  | k + 1, hk1, p => by
      have hk : k < T := Nat.lt_of_succ_lt hk1
      have hdPos : 0 < T - (k + 1) := Nat.sub_pos_of_lt hk1
      obtain ⟨h1, h2, _⟩ := algState_invariant a0 b0 hT hV1 hbal k hk (Fin.init p)
      have h1' : ((T - (k + 1) : ℕ) : ℝ) < (algState T a0 b0 k (Fin.init p)).1 := by
        have hlt : ((T - (k + 1) : ℕ) : ℝ) < ((T - k : ℕ) : ℝ) := by exact_mod_cast (by omega :
          T - (k + 1) < T - k)
        exact hlt.trans h1
      have h2' : ((T - (k + 1) : ℕ) : ℝ) < (algState T a0 b0 k (Fin.init p)).2 := by
        have hlt : ((T - (k + 1) : ℕ) : ℝ) < ((T - k : ℕ) : ℝ) := by exact_mod_cast (by omega :
          T - (k + 1) < T - k)
        exact hlt.trans h2
      rw [algState_succ]
      cases p (Fin.last k)
      · rw [algStateUpdate_false]
        exact ⟨balTransform_gt hdPos h2', h2', rfl⟩
      · rw [algStateUpdate_true]
        exact ⟨h1', balTransform_gt hdPos h1', (balTransform_invol hdPos h1'.ne').symm⟩

/-- For any horizon `T`, round `k < T`, and prefix `p : Fin k → Bool`, the odd computed from the
optimal forward state starting at `(T + √T, T + √T)` lies strictly inside `(0, 1)`. -/
lemma algOddFromState_algState_sqrt_mem_Ioo {T k : ℕ} (hk : k < T) (p : Fin k → Bool) :
    algOddFromState (T - (k + 1))
      (algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) k p) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hT : 0 < T := Nat.zero_lt_of_lt hk
  have hx : (T : ℝ) < (T : ℝ) + Real.sqrt T :=
    lt_add_of_pos_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
  have hfix : balTransform T ((T : ℝ) + Real.sqrt T) = (T : ℝ) + Real.sqrt T :=
    (balTransform_fixed_iff hT hx).mpr rfl
  obtain ⟨_, h2, hbal⟩ := algState_invariant _ _ hT hx hfix.symm k hk p
  have hsub : T - k = T - (k + 1) + 1 := by omega
  rw [hsub] at h2 hbal
  exact algOdd_mem_Ioo h2 hbal

private lemma isBiBalanced_root_odd {D : ℕ} (hD : 0 < D) {s : BinarySkeletonStrategy D}
    {V0 V1 : ℝ} (hs : IsBiBalanced hD s V0 V1) :
    (s ⟨0, hD⟩ Fin.elim0 : ℝ) = algOddFromState (D - 1) (V0, V1) := by
  rcases D with _ | m
  · exact absurd hD (lt_irrefl 0)
  · rcases m with _ | n
    · obtain ⟨hsIoo, _, hV1⟩ := isBiBalanced_mem_Ioo hD hs
      have hs0 := hsIoo ⟨0, hD⟩ Fin.elim0
      have h1 := hs.2 (fun _ ↦ true) rfl
      rw [binarySkeletonAccumOne_def, Fin.sum_univ_one,
        show (0 : Fin 1) = ⟨0, hD⟩ from rfl] at h1
      have hpref : seqPrefix (fun _ : Fin 1 ↦ true) ⟨0, hD⟩ = Fin.elim0 := Subsingleton.elim _ _
      simp only [↓reduceIte, hpref] at h1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hs0.1] at h1
      have heq := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hs0.1.le)
        (by linarith)).mp h1
      rw [algOddFromState_def, show (1 - 1 : ℕ) = 0 from rfl, balTransform_zero, sub_zero]
      have hne0 : (s ⟨0, hD⟩ Fin.elim0 : ℝ) ≠ 0 := hs0.1.ne'
      have hV1ne : V1 ≠ 0 := by linarith
      field_simp at heq ⊢
      exact heq.symm
    · have hm : 0 < n + 1 := Nat.succ_pos n
      obtain ⟨hsIoo, _, _⟩ := isBiBalanced_mem_Ioo hD hs
      have hs0 := hsIoo ⟨0, hD⟩ Fin.elim0
      have hsR := isBiBalanced_rightSubtree hm hs
      obtain ⟨_, hbal⟩ := (exists_isBiBalanced_iff_symm hm _ _).mp ⟨rightSubtree s, hsR⟩
      have hdiff : V1 - balTransform (n + 1) V0 =
          1 / (s ⟨0, Nat.succ_pos (n + 1)⟩ Fin.elim0 : ℝ) := by linarith
      rw [algOddFromState_def, show n + 1 + 1 - 1 = n + 1 from rfl, hdiff, one_div_one_div]

private lemma subtreeAt_algState_aux :
    ∀ (k : ℕ) {d : ℕ} (hk : k < d) (r : BinarySkeletonStrategy d) (a0 b0 : ℝ),
      IsBiBalanced (Nat.zero_lt_of_lt hk) r a0 b0 →
      ∀ p : Fin k → Bool,
        let st := algState d a0 b0 k p
        IsBiBalanced (Nat.sub_pos_of_lt hk) (subtreeAt k hk r p) st.1 st.2 ∧
          ((d - k : ℕ) : ℝ) < st.1 ∧ ((d - k : ℕ) : ℝ) < st.2 ∧
          st.1 = balTransform (d - k) st.2 ∧
          (r ⟨k, hk⟩ p : ℝ) = algOddFromState (d - (k + 1)) st
  | 0, d, hk, r, a0, b0, hr, p => by
      have hd : 0 < d := Nat.zero_lt_of_lt hk
      obtain ⟨_, hV0, hV1⟩ := isBiBalanced_mem_Ioo hd hr
      obtain ⟨_, hbal⟩ := (exists_isBiBalanced_iff hd a0 b0).mp ⟨r, hr⟩
      have hroot := isBiBalanced_root_odd hd hr
      rw [show r ⟨0, hk⟩ p = r ⟨0, hd⟩ Fin.elim0 from by congr 1; exact Subsingleton.elim _ _]
      simpa using ⟨hr, hV0, hV1, hbal, hroot⟩
  | k + 1, 0, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, m + 1, hk, r, a0, b0, hr, p => by
      have hk' : k < m := Nat.lt_of_succ_lt_succ hk
      have hm : 0 < m := Nat.zero_lt_of_lt hk'
      let st1 := algStateUpdate m (a0, b0) (p 0)
      let r1 := if p 0 then rightSubtree r else leftSubtree r
      have hr1 : IsBiBalanced hm r1 st1.1 st1.2 := by
        cases hp0 : p 0
        · have hL := isBiBalanced_leftSubtree hm hr
          obtain ⟨_, hL_bal⟩ := (exists_isBiBalanced_iff hm _ _).mp ⟨leftSubtree r, hL⟩
          simpa [r1, st1, hp0, ← hL_bal] using hL
        · have hR := isBiBalanced_rightSubtree hm hr
          obtain ⟨_, hR_bal⟩ := (exists_isBiBalanced_iff_symm hm _ _).mp ⟨rightSubtree r, hR⟩
          simpa [r1, st1, hp0, ← hR_bal] using hR
      obtain ⟨hBi, h1, h2, hbal, hodd⟩ :=
        subtreeAt_algState_aux k hk' r1 st1.1 st1.2 hr1 (Fin.tail p)
      have hst_eq : algState (m + 1) a0 b0 (k + 1) p = algState m st1.1 st1.2 k (Fin.tail p) :=
        algState_succ_tail m a0 b0 k p
      have hsub_eq : subtreeAt (k + 1) hk r p =
          (Nat.succ_sub_succ m k).symm ▸ subtreeAt k hk' r1 (Fin.tail p) := by
        rw [subtreeAt_succ]; cases hp0 : p 0 <;> simp [r1, hp0]
      have hr_eq : r1 ⟨k, hk'⟩ (Fin.tail p) = r ⟨k + 1, hk⟩ p := by
        cases hp0 : p 0
        · simp only [r1, hp0, Bool.false_eq_true, ↓reduceIte, leftSubtree_apply]
          congr 1; rw [← hp0, Fin.cons_self_tail]
        · simp only [r1, hp0, ↓reduceIte, rightSubtree_apply]
          congr 1; rw [← hp0, Fin.cons_self_tail]
      have hsub_num : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
      have hsub_num2 : m + 1 - (k + 1 + 1) = m - (k + 1) := by omega
      rw [hst_eq, hsub_eq, ← hr_eq]
      refine ⟨isBiBalanced_cast hsub_num.symm hBi, ?_, ?_, ?_, ?_⟩
      · rw [hsub_num]; exact h1
      · rw [hsub_num]; exact h2
      · rw [hsub_num]; exact hbal
      · rw [hsub_num2]; exact hodd

/-- Forward value-function characterization for an arbitrary bi-balanced tree `r` with root values
`(a0, b0)`: for every prefix `p : Fin k → Bool` (`k < T`), the subtree at `p` bi-balances
`algState T a0 b0 k p`, both coordinates exceed `T - k`, and the odd `r ⟨k, hk⟩ p` satisfies the
forward difference formula `1 / (V^1_p - f_{T - (k + 1)}(V^0_p)) ∈ (0, 1)`. -/
theorem isBiBalanced_subtreeAt {T : ℕ} (hT : 0 < T) {r : BinarySkeletonStrategy T}
    {a0 b0 : ℝ} (hr : IsBiBalanced hT r a0 b0) {k : ℕ} (hk : k < T) (p : Fin k → Bool) :
    let st := algState T a0 b0 k p
    IsBiBalanced (Nat.sub_pos_of_lt hk) (subtreeAt k hk r p) st.1 st.2 ∧
      ((T - k : ℕ) : ℝ) < st.1 ∧ ((T - k : ℕ) : ℝ) < st.2 ∧
      st.1 = balTransform (T - k) st.2 ∧
      (r ⟨k, hk⟩ p : ℝ) = 1 / (st.2 - balTransform (T - (k + 1)) st.1) ∧
      1 / (st.2 - balTransform (T - (k + 1)) st.1) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hBi, h1, h2, hbal, hodd⟩ := subtreeAt_algState_aux k hk r a0 b0 hr p
  have hsub : T - k = T - (k + 1) + 1 := by omega
  have hmem : 1 / ((algState T a0 b0 k p).2 -
      balTransform (T - (k + 1)) (algState T a0 b0 k p).1) ∈ Set.Ioo (0 : ℝ) 1 :=
    algOdd_mem_Ioo (hsub ▸ h2) (hsub ▸ hbal)
  exact ⟨hBi, h1, h2, hbal, hodd, hmem⟩

/-- Forward recursion theorem for a bi-balanced tree with root value `(balTransform T x, x)`:
along every prefix `p : Fin k → Bool` (`k < T`), `algState` tracks the subtree bi-balancing pair
`(V^0_p, V^1_p)` and the round odd `r ⟨k, hk⟩ p` equals both
`1 / (V^1_p - balTransform (T - (k + 1)) V^0_p)` and `1 / (V^1_p - V^1_{p1})`. -/
theorem forward_recursion_of_isBiBalanced {T : ℕ} (hT : 0 < T) {r : BinarySkeletonStrategy T}
    {x : ℝ} (hr : IsBiBalanced hT r (balTransform T x) x) {k : ℕ} (hk : k < T)
    (p : Fin k → Bool) :
    let st := algState T (balTransform T x) x k p
    IsBiBalanced (Nat.sub_pos_of_lt hk) (subtreeAt k hk r p) st.1 st.2 ∧
      ((T - k : ℕ) : ℝ) < st.1 ∧ ((T - k : ℕ) : ℝ) < st.2 ∧
      st.1 = balTransform (T - k) st.2 ∧
      (r ⟨k, hk⟩ p : ℝ) = 1 / (st.2 - balTransform (T - (k + 1)) st.1) ∧
      (r ⟨k, hk⟩ p : ℝ) =
        1 / (st.2 - (algState T (balTransform T x) x (k + 1) (Fin.snoc p true)).2) ∧
      1 / (st.2 - balTransform (T - (k + 1)) st.1) ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hBi, h1, h2, hbal, hodd, hmem⟩ := isBiBalanced_subtreeAt hT hr hk p
  refine ⟨hBi, h1, h2, hbal, hodd, ?_, hmem⟩
  rw [algState_snoc_true_snd]
  exact hodd

end ForwardRecursion

section AlgDecisive

/-- Optimal causal binary skeleton strategy for decisive gamblers, setting `r_0 = 1 / 2` and
computing `r_{k+1}(p) = 1 / (b - f_{T-(k+2)}(a))` from the forward value state `(a, b)`
initialized at `(T + √T, T + √T)`. -/
def algDecisiveStrategy (T : ℕ) : BinarySkeletonStrategy T :=
  fun t p ↦
    if t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
    else
      have hIoo := algOddFromState_algState_sqrt_mem_Ioo t.2 p
      ⟨algOddFromState (T - (t.1 + 1))
        (algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) t.1 p),
        hIoo.1.le, hIoo.2.le⟩

lemma algDecisiveStrategy_def (T : ℕ) :
    algDecisiveStrategy T = fun t p ↦
      if t.1 = 0 then ⟨1 / 2, by norm_num, by norm_num⟩
      else
        have hIoo := algOddFromState_algState_sqrt_mem_Ioo t.2 p
        ⟨algOddFromState (T - (t.1 + 1))
          (algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) t.1 p),
          hIoo.1.le, hIoo.2.le⟩ := rfl

/-- Initial round odd of `algDecisiveStrategy T` (`0 < T`): `r_0 = 1 / 2`. -/
lemma algDecisiveStrategy_zero {T : ℕ} (hT : 0 < T) (p : Fin 0 → Bool) :
    (algDecisiveStrategy T ⟨0, hT⟩ p : ℝ) = 1 / 2 := by
  rw [algDecisiveStrategy_def]; simp

/-- Simplification form of the initial round odd `algDecisiveStrategy (T + 1) 0 p`. -/
@[simp, grind =] lemma algDecisiveStrategy_succ_zero (T : ℕ) (p : Fin 0 → Bool) :
    (algDecisiveStrategy (T + 1) 0 p : ℝ) = 1 / 2 :=
  algDecisiveStrategy_zero (Nat.succ_pos T) p

/-- Uniform forward-state characterization of `algDecisiveStrategy T` at every round `t : Fin T`
and history `p : Fin t.1 → Bool`. -/
lemma algDecisiveStrategy_eq_stateOdd {T : ℕ} (t : Fin T) (p : Fin t.1 → Bool) :
    (algDecisiveStrategy T t p : ℝ) =
      algOddFromState (T - (t.1 + 1))
        (algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) t.1 p) := by
  rw [algDecisiveStrategy_def]
  dsimp only
  split_ifs with ht
  · have hT : 0 < T := Nat.lt_of_le_of_lt (Nat.zero_le t.1) t.2
    have hroot := algOddFromState_root_eq_half hT
    have hx : (T : ℝ) < (T : ℝ) + Real.sqrt T :=
      lt_add_of_pos_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
    have hfix : balTransform T ((T : ℝ) + Real.sqrt T) = (T : ℝ) + Real.sqrt T :=
      (balTransform_fixed_iff hT hx).mpr rfl
    have hst : algState T ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) t.1 p =
        ((T : ℝ) + Real.sqrt T, (T : ℝ) + Real.sqrt T) := by
      rcases t with ⟨tval, hlt⟩; dsimp only at ht; subst ht; rfl
    rw [hst, ht, zero_add, algOddFromState_def]
    dsimp only at hroot
    rw [hfix] at hroot
    exact hroot.symm
  · rfl

/-- Every odd produced by `algDecisiveStrategy T` lies strictly inside `(0, 1)`. -/
lemma algDecisiveStrategy_mem_Ioo {T : ℕ} (t : Fin T) (p : Fin t.1 → Bool) :
    (algDecisiveStrategy T t p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [algDecisiveStrategy_eq_stateOdd]
  exact algOddFromState_algState_sqrt_mem_Ioo t.2 p

/-- For `0 < T`, `algDecisiveStrategy T` is the unique binary skeleton strategy bi-balancing
`(T + √T, T + √T)`. -/
theorem isBiBalanced_algDecisiveStrategy {T : ℕ} (hT : 0 < T) :
    IsBiBalanced hT (algDecisiveStrategy T) ((T : ℝ) + Real.sqrt T) ((T : ℝ) + Real.sqrt T) := by
  let x : ℝ := (T : ℝ) + Real.sqrt T
  have hx : (T : ℝ) < x := lt_add_of_pos_right _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT))
  have hfix : balTransform T x = x := (balTransform_fixed_iff hT hx).mpr rfl
  obtain ⟨rStar, hrStar, _⟩ := existsUnique_isBiBalanced hT hx
  rw [hfix] at hrStar
  have heq : algDecisiveStrategy T = rStar := by
    funext t p
    apply Subtype.ext
    obtain ⟨_, _, _, _, hodd, _⟩ := isBiBalanced_subtreeAt hT hrStar t.2 p
    rw [algDecisiveStrategy_eq_stateOdd t p, algOddFromState_def, hodd]
  rw [heq]
  exact hrStar

/-- At horizon `T = 2`, `algDecisiveStrategy 2` coincides with `exampleTwoStrategy`. -/
theorem algDecisiveStrategy_two_eq : algDecisiveStrategy 2 = exampleTwoStrategy :=
  exampleTwoStrategy_unique_equalizing (algDecisiveStrategy 2)
    (isEqualizing_of_isBiBalanced_self (by decide) (isBiBalanced_algDecisiveStrategy (by decide))).1

private lemma seqPrefix_update_last {d : ℕ} (hd : 0 < d) (y : Fin d → Bool) (b : Bool)
    (t : Fin d) : seqPrefix (Function.update y ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ b) t =
      seqPrefix y t := by
  ext s
  have hne : (⟨s.1, s.2.trans t.2⟩ : Fin d) ≠ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ := fun h ↦ by
    have hv : s.1 = d - 1 := congrArg Fin.val h
    omega
  simp [seqPrefix_apply, Function.update_of_ne hne]

/-- Any binary skeleton strategy bi-balancing `(x, x)` (`0 < d`) incurs constant game loss
`ENNReal.ofReal x` against every decisive sequence `y : Fin d → Bool`. -/
theorem binarySkeletonGameLoss_eq_of_isBiBalanced_self {d : ℕ} (hd : 0 < d)
    {r : BinarySkeletonStrategy d} {x : ℝ} (hr : IsBiBalanced hd r x x) (y : Fin d → Bool) :
    binarySkeletonGameLoss r y = ENNReal.ofReal x := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  cases hy : y lastIdx
  · have h0 : binarySkeletonAccumZero r y = ENNReal.ofReal x := hr.1 y hy
    let y1 : Fin d → Bool := Function.update y lastIdx true
    have h1_le : binarySkeletonAccumOne r y ≤ binarySkeletonAccumOne r y1 := by
      rw [binarySkeletonAccumOne_def, binarySkeletonAccumOne_def]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [seqPrefix_update_last hd y true t]
      by_cases ht : t = lastIdx
      · subst ht; simp [y1, hy]
      · simp [y1, Function.update_of_ne ht]
    have h1 : binarySkeletonAccumOne r y ≤ ENNReal.ofReal x :=
      h1_le.trans_eq (hr.2 y1 (Function.update_self _ _ _))
    rw [binarySkeletonGameLoss_def, h0, max_eq_left h1]
  · have h1 : binarySkeletonAccumOne r y = ENNReal.ofReal x := hr.2 y hy
    let y0 : Fin d → Bool := Function.update y lastIdx false
    have h0_le : binarySkeletonAccumZero r y ≤ binarySkeletonAccumZero r y0 := by
      rw [binarySkeletonAccumZero_def, binarySkeletonAccumZero_def]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [seqPrefix_update_last hd y false t]
      by_cases ht : t = lastIdx
      · subst ht; simp [y0, hy]
      · simp [y0, Function.update_of_ne ht]
    have h0 : binarySkeletonAccumZero r y ≤ ENNReal.ofReal x :=
      h0_le.trans_eq (hr.1 y0 (Function.update_self _ _ _))
    rw [binarySkeletonGameLoss_def, h1, max_eq_right h0]

/-- Optimal decisive game loss of `algDecisiveStrategy T`: for every `T : ℕ` and every decisive
sequence `x : Fin T → Bool`, `binarySkeletonGameLoss (algDecisiveStrategy T) x` equals
`ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem binarySkeletonGameLoss_algDecisiveStrategy {T : ℕ} (x : Fin T → Bool) :
    binarySkeletonGameLoss (algDecisiveStrategy T) x = ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rcases T.eq_zero_or_pos with rfl | hT
  · simp [binarySkeletonGameLoss_def, binarySkeletonAccumZero_def, binarySkeletonAccumOne_def]
  · exact binarySkeletonGameLoss_eq_of_isBiBalanced_self hT (isBiBalanced_algDecisiveStrategy hT) x

/-- Worst-case decisive loss of `algDecisiveStrategy T` equals `ENNReal.ofReal (T + Real.sqrt T)`
for every `T : ℕ`. -/
theorem binarySkeletonStrategyLoss_algDecisiveStrategy (T : ℕ) :
    binarySkeletonStrategyLoss (algDecisiveStrategy T) =
      ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rw [binarySkeletonStrategyLoss_def]
  simp_rw [binarySkeletonGameLoss_algDecisiveStrategy]
  exact ciSup_const

/-- Simplex-bet form of decisive optimality: against any decisive bet sequence
`t ↦ boolToSimplex (x t)`, the expected house strategy induced by `algDecisiveStrategy T` incurs
exact game loss `ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem gameLoss_expectedSkeleton_algDecisiveStrategy {T : ℕ} (x : Fin T → Bool) :
    gameLoss bookmakingLossVec
      (expectedSkeletonStrategy ((binarySkeletonEquiv T).symm (algDecisiveStrategy T)))
      (fun t ↦ boolToSimplex (x t)) = ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  have hseq : (fun t ↦ boolToSimplex (x t)) = decisiveBetSeq (fun t ↦ boolToFin (x t)) :=
    funext fun t ↦ (boolToSimplex_def (x t)).trans
      (decisiveBetSeq_apply (fun s ↦ boolToFin (x s)) t).symm
  rw [hseq, gameLoss_decisiveBetSeq, toSkeletonStrategy_expectedSkeletonStrategy,
    skeletonGameLoss_binary_eq, binarySkeletonGameLoss_algDecisiveStrategy x]

end AlgDecisive

section AlgContinuous

/-- Continuous-bet binary house strategy obtained by taking the Bernoulli expectation of
`algDecisiveStrategy T` over independent decisive histories `X_s ~ Ber(q_s)`. -/
def algContinuousStrategy (T : ℕ) : BinaryStrategy T :=
  expectedBinaryStrategy (algDecisiveStrategy T)

lemma algContinuousStrategy_def (T : ℕ) :
    algContinuousStrategy T = expectedBinaryStrategy (algDecisiveStrategy T) := rfl

/-- Simplex-valued continuous-bet house strategy in `HouseStrategy 2 T` corresponding to
`algContinuousStrategy T`. -/
def algContinuousHouseStrategy (T : ℕ) : HouseStrategy 2 T :=
  (binaryHouseEquiv T).symm (algContinuousStrategy T)

lemma algContinuousHouseStrategy_def (T : ℕ) :
    algContinuousHouseStrategy T = (binaryHouseEquiv T).symm (algContinuousStrategy T) := rfl

/-- Identification of `algContinuousHouseStrategy T` with `expectedSkeletonStrategy` applied to
`algDecisiveStrategy T`. -/
lemma algContinuousHouseStrategy_eq_expectedSkeleton (T : ℕ) :
    algContinuousHouseStrategy T =
      expectedSkeletonStrategy ((binarySkeletonEquiv T).symm (algDecisiveStrategy T)) := by
  rw [algContinuousHouseStrategy_def, algContinuousStrategy_def, expectedBinaryStrategy_def,
    (binaryHouseEquiv T).symm_apply_apply]

/-- Explicit Bernoulli product-sum formula for `algContinuousStrategy T`. -/
theorem algContinuousStrategy_sum_eq {T : ℕ} (t : Fin T) (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (algContinuousStrategy T t q : ℝ) = ∑ x : Fin t.1 → Bool,
      (algDecisiveStrategy T t x : ℝ) *
        ∏ s : Fin t.1, if x s then (q s : ℝ) else 1 - (q s : ℝ) := by
  rw [algContinuousStrategy_def, expectedBinaryStrategy_coe_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Probabilistic expectation representation of `algContinuousStrategy T` with respect to the
product of independent `bernoulliMeasure` distributions. -/
theorem algContinuousStrategy_eq_integral {T : ℕ} (t : Fin T) (q : Fin t.1 → Set.Icc (0 : ℝ) 1) :
    (algContinuousStrategy T t q : ℝ) =
      ∫ x : Fin t.1 → Bool, (algDecisiveStrategy T t x : ℝ) ∂(MeasureTheory.Measure.pi fun s ↦
        ProbabilityTheory.bernoulliMeasure true false (q s)) := by
  rw [algContinuousStrategy_def]
  exact expectedBinaryStrategy_coe_eq_integral (algDecisiveStrategy T) t q

/-- Continuous-bet optimality upper bound: for every `T : ℕ` and every scalar bet sequence
`q : Fin T → Set.Icc (0 : ℝ) 1`, `algContinuousStrategy T` incurs loss at most
`ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem binaryGameLoss_algContinuousStrategy_le (T : ℕ) (q : Fin T → Set.Icc (0 : ℝ) 1) :
    binaryGameLoss (algContinuousStrategy T) q ≤ ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rw [algContinuousStrategy_def, ← binarySkeletonStrategyLoss_algDecisiveStrategy T]
  exact binaryGameLoss_expectedBinaryStrategy_le (algDecisiveStrategy T) q

/-- Exact worst-case loss of `algContinuousStrategy T` over all continuous binary bet sequences:
`binaryStrategyLoss (algContinuousStrategy T) = ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem binaryStrategyLoss_algContinuousStrategy_eq (T : ℕ) :
    binaryStrategyLoss (algContinuousStrategy T) = ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  refine le_antisymm ?_ ?_
  · rw [binaryStrategyLoss_def]
    exact iSup_le (binaryGameLoss_algContinuousStrategy_le T)
  · rw [← binaryOptHouseLoss_eq_ofReal T, binaryOptHouseLoss_def]
    exact iInf_le (fun r ↦ binaryStrategyLoss r) (algContinuousStrategy T)

/-- Simplex-bet form of the continuous-bet upper bound: for every `T : ℕ` and every sequence
`q : Fin T → Convexity.StdSimplex ℝ (Fin 2)`, `algContinuousHouseStrategy T` incurs game loss at
most `ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem gameLoss_algContinuousHouseStrategy_le (T : ℕ)
    (q : Fin T → Convexity.StdSimplex ℝ (Fin 2)) :
    gameLoss bookmakingLossVec (algContinuousHouseStrategy T) q ≤
      ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rw [gameLoss_binary_eq, show binaryHouseEquiv T (algContinuousHouseStrategy T) =
    algContinuousStrategy T from by rw [algContinuousHouseStrategy_def, Equiv.apply_symm_apply]]
  exact binaryGameLoss_algContinuousStrategy_le T (fun t ↦ Convexity.StdSimplex.equivIcc (q t))

/-- Against any decisive simplex bet sequence `t ↦ boolToSimplex (x t)`,
`algContinuousHouseStrategy T` attains exact game loss `ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem gameLoss_algContinuousHouseStrategy_decisive {T : ℕ} (x : Fin T → Bool) :
    gameLoss bookmakingLossVec (algContinuousHouseStrategy T) (fun t ↦ boolToSimplex (x t)) =
      ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rw [algContinuousHouseStrategy_eq_expectedSkeleton]
  exact gameLoss_expectedSkeleton_algDecisiveStrategy x

/-- Exact worst-case loss of `algContinuousHouseStrategy T` in the `m = 2` simplex game equals
`ENNReal.ofReal (T + Real.sqrt T)`. -/
theorem strategyLoss_algContinuousHouseStrategy_eq (T : ℕ) :
    strategyLoss bookmakingLossVec (algContinuousHouseStrategy T) =
      ENNReal.ofReal ((T : ℝ) + Real.sqrt T) := by
  rw [strategyLoss_binary_eq, show binaryHouseEquiv T (algContinuousHouseStrategy T) =
    algContinuousStrategy T from by rw [algContinuousHouseStrategy_def, Equiv.apply_symm_apply]]
  exact binaryStrategyLoss_algContinuousStrategy_eq T

end AlgContinuous

end Papers.«arxiv_2501_06923»
