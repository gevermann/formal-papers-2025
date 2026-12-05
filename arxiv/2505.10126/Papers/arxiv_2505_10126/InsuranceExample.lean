module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Guo, Xin Wen, "Nonstationary
   nonzero-sum Markov games under a probability criterion", arXiv:2505.10126,
   https://arxiv.org/abs/2505.10126. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_10126.Algorithm

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nonstationary Nonzero-Sum Markov Games: Two-Player Insurance Game Example and Table 1

This module formalizes Section 6.5 (Example 2 and Table 1) of
*Nonstationary nonzero-sum Markov games under a probability criterion* (arXiv:2505.10126) under
standard Lean axioms: the two-player insurance market game `insuranceGame`, exact uniform slump
minorization $\beta = 0.4$ (`AssumptionB`), Nash equilibrium existence, exact verification of all
ten truncation horizon entries $T(\epsilon)$ in Table 1 via `algoPeriod`, grid parameter
$K(0.1) = 8001$ via `algoGridDiv`, global $\epsilon$-Nash grid existence, and finite closed-window
search at the initial query `(1, (2, 3))`.

## Main declarations

- `InsuranceAct1`, `InsuranceAct2`, `InsuranceAct`, `insBoomProb`, `insReward0`, `insRewardSucc`,
  `insuranceInitGoal`, `insuranceGame`, `insuranceBoomState`: model data for Example 2.
- `insuranceGame_assumptionB`, `insuranceGame_infTargetTransProb_eq`,
  `insuranceGame_assumptionATraj`, `insuranceGame_assumptionA`,
  `insuranceGame_exists_nashEquilibrium`: verification of `AssumptionB (2 / 5)` and equilibrium
  existence.
- `insuranceMaxAvail`, `insuranceGame_avail_card_le`, `insuranceGame_table1_all`,
  `insuranceGame_algoGridDiv_point_one`, `insuranceGame_exists_grid_epsNash`,
  `insuranceGame_finite_gridSearch_point_one`: Table 1 verification and connection to Algorithm A.

## Source correspondence

- `\label{sec5}` (Example 2, Table 1): `InsuranceAct1`, `InsuranceAct2`, `InsuranceAct`,
  `insBoomProb`, `insReward0`, `insRewardSucc`, `insuranceInitGoal`, `insuranceGame`,
  `insuranceGame_assumptionB`, `insuranceGame_infTargetTransProb_eq`,
  `insuranceGame_exists_nashEquilibrium`, `insuranceGame_table1_all`,
  `insuranceGame_algoGridDiv_point_one`, `insuranceGame_exists_grid_epsNash`,
  `insuranceGame_finite_gridSearch_point_one`.

## Formalization Notes

- Blind grid enumeration in Step-II/Theorem 3 is replaced on `insuranceGame` at `(1, (2, 3))` by
  the finite closed evaluation window construction (`insuranceGame_finite_gridSearch_point_one`).
  Figure 1 (missing `f1.eps` plot) and Table 2 (empirical solver numerical output) are outside
  formal theorem scope.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

open NonstationaryMarkovGame

section TwoPointHelper

private noncomputable def twoPointPMF {α : Type*} (a b : α) (p : ℝ≥0) (hp : p ≤ 1) : PMF α :=
  (PMF.ofFintype (fun c : Bool ↦ if c then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])).map
      (fun c ↦ if c then a else b)

private lemma twoPointPMF_apply_right {α : Type*} {a b : α} (hab : a ≠ b) (p : ℝ≥0)
    (hp : p ≤ 1) : (twoPointPMF a b p hp b).toReal = 1 - (p : ℝ) := by
  classical
  rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hab.symm, ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.2 hp) ENNReal.one_ne_top]

end TwoPointHelper

section InsuranceExample

/-- Actions available to Insurer 1 ($a_{11}, a_{12}$ in boom state `1`; $a_{21}$ in slump `2`). -/
inductive InsuranceAct1 where | a11 | a12 | a21 deriving DecidableEq

/-- Actions available to Insurer 2 ($b_{11}, b_{12}$ in boom state `1`; $b_{21}$ in slump `2`). -/
inductive InsuranceAct2 where | b11 | b12 | b21 deriving DecidableEq

/-- Per-player action type for the two-player insurance market game. -/
abbrev InsuranceAct : Fin 2 → Type
  | ⟨0, _⟩ => InsuranceAct1
  | ⟨1, _⟩ => InsuranceAct2

/-- One-step probability of staying in boom state `1` given action profile `(a, b)` in state `1`. -/
def insBoomProb : InsuranceAct1 → InsuranceAct2 → ℚ
  | .a11, .b11 => 11 / 20
  | .a11, .b12 => 3 / 5
  | .a12, .b11 => 9 / 20
  | .a12, .b12 => 3 / 5
  | _, _ => 0

lemma insBoomProb_nonneg (a : InsuranceAct1) (b : InsuranceAct2) : 0 ≤ insBoomProb a b := by
  cases a <;> cases b <;> norm_num [insBoomProb]

lemma insBoomProb_le_one (a : InsuranceAct1) (b : InsuranceAct2) : insBoomProb a b ≤ 1 := by
  cases a <;> cases b <;> norm_num [insBoomProb]

/-- `ℝ≥0` version of `insBoomProb` for constructing `twoPointPMF`. -/
noncomputable def insBoomNNReal (a : InsuranceAct1) (b : InsuranceAct2) : ℝ≥0 :=
  ⟨(insBoomProb a b : ℝ), by exact_mod_cast insBoomProb_nonneg a b⟩

lemma insBoomNNReal_le_one (a : InsuranceAct1) (b : InsuranceAct2) : insBoomNNReal a b ≤ 1 :=
  NNReal.coe_le_coe.1 (by
    change (insBoomProb a b : ℝ) ≤ 1
    exact_mod_cast insBoomProb_le_one a b)

/-- Stage-$0$ reward table $r_0^k(1, a, b)$ for the insurance game. -/
def insReward0 (k : Fin 2) (a : InsuranceAct1) (b : InsuranceAct2) : ℚ :=
  match k.1, a, b with
  | 0, .a11, .b11 => 1 | 0, .a12, .b12 => 1
  | 1, .a11, .b11 => 1 | 1, .a12, .b11 => 1 | 1, .a12, .b12 => 1
  | _, _, _ => 0

/-- Stage-$n$ ($n \ge 1$) reward table $r_n^k(1, a, b)$ for the insurance game. -/
def insRewardSucc (k : Fin 2) (a : InsuranceAct1) (b : InsuranceAct2) : ℚ :=
  match k.1, a, b with
  | 0, .a11, .b11 => 1 | 0, .a11, .b12 => 1 | 1, .a11, .b12 => 1
  | _, _, _ => 0

lemma insReward0_nonneg (k : Fin 2) (a : InsuranceAct1) (b : InsuranceAct2) :
    0 ≤ insReward0 k a b := by fin_cases k <;> cases a <;> cases b <;> decide

lemma insRewardSucc_nonneg (k : Fin 2) (a : InsuranceAct1) (b : InsuranceAct2) :
    0 ≤ insRewardSucc k a b := by fin_cases k <;> cases a <;> cases b <;> decide

/-- Initial profit goal vector $\bm{\lambda}_0 = (2, 3)$ for the two-player insurance game. -/
def insuranceInitGoal : Fin 2 → ℚ := ![2, 3]

/-- Uniform finite action-count bound $A_{\max} = (2, 2)$ for the insurance game. -/
def insuranceMaxAvail : Fin 2 → ℕ := ![2, 2]

/-- Two-player nonstationary insurance market game on $S_n = \{1, 2\}$ with slump target
$D = \{2\}$. -/
noncomputable def insuranceGame : NonstationaryMarkovGame 2 ℕ (fun _ ↦ InsuranceAct) where
  S _ := {1, 2}
  D := {2}
  hD_ne := ⟨2, rfl⟩
  hD_sub _ _ hx := by simp only [Set.mem_singleton_iff] at hx; simp [hx]
  avail _ k i := match k with
    | ⟨0, _⟩ => if i.1 = 1 then {InsuranceAct1.a11, InsuranceAct1.a12} else {InsuranceAct1.a21}
    | ⟨1, _⟩ => if i.1 = 1 then {InsuranceAct2.b11, InsuranceAct2.b12} else {InsuranceAct2.b21}
  avail_nonempty _ k i := by fin_cases k <;> split_ifs <;> simp
  trans _ i a :=
    if i.1 = 1 then
      twoPointPMF ⟨1, Or.inl rfl⟩ ⟨2, Or.inr rfl⟩
        (insBoomNNReal (a 0).1 (a 1).1) (insBoomNNReal_le_one (a 0).1 (a 1).1)
    else PMF.pure ⟨2, Or.inr rfl⟩
  reward n k i a :=
    if i.1 = 1 then
      match n with
      | 0 => insReward0 k (a 0).1 (a 1).1
      | _ + 1 => insRewardSucc k (a 0).1 (a 1).1
    else 0
  reward_nonneg n k i a := by
    split_ifs
    · cases n
      · exact insReward0_nonneg k _ _
      · exact insRewardSucc_nonneg k _ _
    · exact le_rfl

/-- The boom state $1 \in S_n \setminus D$ at stage $n$. -/
def insuranceBoomState (n : ℕ) : insuranceGame.OutsideD n :=
  ⟨⟨1, Or.inl rfl⟩, by simp [insuranceGame]⟩

@[simp] lemma insuranceBoomState_val (n : ℕ) : (insuranceBoomState n).1.1 = 1 := by
  simp [insuranceBoomState]

lemma insuranceGame_avail_card_le (n : ℕ) (i : insuranceGame.S n) (k : Fin 2) :
    (insuranceGame.avail n k i).card ≤ insuranceMaxAvail k := by
  fin_cases k <;> dsimp only [insuranceGame, insuranceMaxAvail] <;> split_ifs
  · exact Finset.card_le_two
  · simp
  · exact Finset.card_le_two
  · simp

private lemma insuranceGame_targetTransProb_boom (n : ℕ)
    (a : insuranceGame.JointAction n (insuranceBoomState n).1) :
    insuranceGame.targetTransProb n (insuranceBoomState n).1 a =
      1 - (insBoomProb (a 0).1 (a 1).1 : ℝ) := by
  let j1 : insuranceGame.S (n + 1) := ⟨1, by simp [insuranceGame]⟩
  let j2 : insuranceGame.S (n + 1) := ⟨2, by simp [insuranceGame]⟩
  have htarget : insuranceGame.targetTransProb n (insuranceBoomState n).1 a =
      (insuranceGame.trans n (insuranceBoomState n).1 a j2).toReal := by
    rw [NonstationaryMarkovGame.targetTransProb_def, tsum_eq_single j2]
    · simp [insuranceGame, j2]
    · intro j hj; rw [Set.indicator_of_notMem]; intro hmem; apply hj; ext
      exact Set.mem_singleton_iff.1 hmem
  have hne : j1 ≠ j2 := fun h ↦ by have := congrArg Subtype.val h; simp [j1, j2] at this
  have htrans : insuranceGame.trans n (insuranceBoomState n).1 a j2 =
      twoPointPMF j1 j2
        (insBoomNNReal (a 0).1 (a 1).1) (insBoomNNReal_le_one (a 0).1 (a 1).1) j2 := by
    dsimp only [insuranceGame]; rw [ite_eq_left (insuranceBoomState_val n)]; rfl
  rw [htarget, htrans, twoPointPMF_apply_right hne]; rfl

private lemma insuranceGame_targetTransProb_slump (n : ℕ) {i : insuranceGame.S n}
    (hi : i.1 ≠ 1) (a : insuranceGame.JointAction n i) :
    insuranceGame.targetTransProb n i a = 1 := by
  let j2 : insuranceGame.S (n + 1) := ⟨2, by simp [insuranceGame]⟩
  have htarget : insuranceGame.targetTransProb n i a =
      (insuranceGame.trans n i a j2).toReal := by
    rw [NonstationaryMarkovGame.targetTransProb_def, tsum_eq_single j2]
    · simp [insuranceGame, j2]
    · intro j hj; rw [Set.indicator_of_notMem]; intro hmem; apply hj; ext
      exact Set.mem_singleton_iff.1 hmem
  have htrans : insuranceGame.trans n i a j2 = PMF.pure j2 j2 := by
    dsimp only [insuranceGame]; rw [ite_eq_right hi]; rfl
  rw [htarget, htrans, PMF.pure_apply_self, ENNReal.toReal_one]

/-- `insuranceGame` satisfies `AssumptionB (2 / 5)` ($\beta = 0.4$). -/
theorem insuranceGame_assumptionB : insuranceGame.AssumptionB (2 / 5) := by
  rw [assumptionB_iff]
  refine ⟨by norm_num, fun n i a ↦ ?_⟩
  by_cases hi1 : i.1 = 1
  · have hi_eq : i = (insuranceBoomState n).1 := Subtype.ext hi1
    let a' : insuranceGame.JointAction n (insuranceBoomState n).1 := fun k ↦ hi_eq ▸ a k
    have htarget_eq : insuranceGame.targetTransProb n i a =
        insuranceGame.targetTransProb n (insuranceBoomState n).1 a' := by
      subst hi_eq; rfl
    rw [htarget_eq, insuranceGame_targetTransProb_boom]
    have ha0 : (a' 0).1 = InsuranceAct1.a11 ∨ (a' 0).1 = InsuranceAct1.a12 := by
      have hmem := (a' 0).2
      change (a' 0).1 ∈ (if (insuranceBoomState n).1.1 = 1 then
        ({InsuranceAct1.a11, InsuranceAct1.a12} : Finset InsuranceAct1) else
        {InsuranceAct1.a21}) at hmem
      rw [ite_eq_left (insuranceBoomState_val n)] at hmem; simpa using hmem
    have ha1 : (a' 1).1 = InsuranceAct2.b11 ∨ (a' 1).1 = InsuranceAct2.b12 := by
      have hmem := (a' 1).2
      change (a' 1).1 ∈ (if (insuranceBoomState n).1.1 = 1 then
        ({InsuranceAct2.b11, InsuranceAct2.b12} : Finset InsuranceAct2) else
        {InsuranceAct2.b21}) at hmem
      rw [ite_eq_left (insuranceBoomState_val n)] at hmem; simpa using hmem
    rcases ha0 with ha0' | ha0' <;> rcases ha1 with ha1' | ha1' <;>
      simp [ha0', ha1', insBoomProb] <;> norm_num
  · rw [insuranceGame_targetTransProb_slump n hi1 a]; norm_num

/-- Exact infimum $\inf_{n, i, \bm{a}} p_n(D \mid i, \bm{a}) = 2/5$ for `insuranceGame`. -/
theorem insuranceGame_infTargetTransProb_eq : insuranceGame.infTargetTransProb = 2 / 5 := by
  rw [infTargetTransProb_def]
  let S : Set ℝ := Set.range fun p :
      (n : ℕ) × (i : insuranceGame.S n) × insuranceGame.JointAction n i ↦
    insuranceGame.targetTransProb p.1 p.2.1 p.2.2
  have hS_ne : S.Nonempty := ⟨_, ⟨⟨0, Classical.arbitrary _, Classical.arbitrary _⟩, rfl⟩⟩
  refine le_antisymm ?_ (le_csInf hS_ne ?_)
  · let aMin : insuranceGame.JointAction 0 (insuranceBoomState 0).1 := fun k ↦ match k with
      | ⟨0, _⟩ => ⟨InsuranceAct1.a11, by simp [insuranceGame]⟩
      | ⟨1, _⟩ => ⟨InsuranceAct2.b12, by simp [insuranceGame]⟩
    have hval : insuranceGame.targetTransProb 0 (insuranceBoomState 0).1 aMin = 2 / 5 := by
      rw [insuranceGame_targetTransProb_boom]
      have h0 : (aMin 0).1 = InsuranceAct1.a11 := rfl
      have h1 : (aMin 1).1 = InsuranceAct2.b12 := rfl
      rw [h0, h1, insBoomProb]; norm_num
    rw [← hval]
    exact csInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact insuranceGame.targetTransProb_nonneg _ _ _⟩
      ⟨⟨0, (insuranceBoomState 0).1, aMin⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ((assumptionB_iff _ _).1 insuranceGame_assumptionB).2 p.1 p.2.1 p.2.2

/-- `insuranceGame` satisfies `HasUniformTargetLowerBound (2 / 5)`. -/
theorem insuranceGame_hasUniformTargetLowerBound :
    insuranceGame.HasUniformTargetLowerBound (2 / 5) :=
  insuranceGame_assumptionB.hasUniformTargetLowerBound

/-- `insuranceGame` satisfies `AssumptionATraj`. -/
theorem insuranceGame_assumptionATraj : insuranceGame.AssumptionATraj :=
  insuranceGame_assumptionB.assumptionATraj

/-- `insuranceGame` satisfies `AssumptionA`. -/
theorem insuranceGame_assumptionA : insuranceGame.AssumptionA :=
  insuranceGame_assumptionB.assumptionA

/-- `insuranceGame` admits a randomized Markov Nash equilibrium by Theorem 2(c). -/
theorem insuranceGame_exists_nashEquilibrium :
    ∃ φStar : insuranceGame.MarkovMultipolicy,
      insuranceGame.IsNashEquilibrium (insuranceGame.markovToMultipolicy φStar) :=
  insuranceGame.exists_markov_isNashEquilibrium insuranceGame_assumptionA

private lemma algoPeriod_eq_of_pow_bounds {β ε : ℝ} {m : ℕ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hε : 0 < ε)
    (hlt : (1 - β) ^ (m + 1) < ε / 5 * β) (hle : ε / 5 * β ≤ (1 - β) ^ m) :
    algoPeriod β ε = m + 1 := by
  have h1β0 : 0 < 1 - β := sub_pos.2 hβ1
  have hlog_neg : Real.log (1 - β) < 0 := Real.log_neg h1β0 (sub_lt_self 1 hβ0)
  have hprod_pos : 0 < ε / 5 * β := by positivity
  have hlog_lt : ((m + 1 : ℕ) : ℝ) * Real.log (1 - β) < Real.log (ε / 5 * β) := by
    rw [← Real.log_pow]; exact Real.log_lt_log (pow_pos h1β0 _) hlt
  have hlog_le : Real.log (ε / 5 * β) ≤ (m : ℝ) * Real.log (1 - β) := by
    rw [← Real.log_pow]; exact Real.log_le_log hprod_pos hle
  have hdiv_ge : (m : ℝ) ≤ Real.log (ε / 5 * β) / Real.log (1 - β) :=
    (le_div_iff_of_neg hlog_neg).2 hlog_le
  have hdiv_lt : Real.log (ε / 5 * β) / Real.log (1 - β) < ((m : ℤ) + 1 : ℝ) := by
    rw [div_lt_iff_of_neg hlog_neg]; push_cast at hlog_lt ⊢; exact hlog_lt
  rw [algoPeriod_def, Int.floor_eq_iff.2 ⟨by exact_mod_cast hdiv_ge, hdiv_lt⟩,
    Int.toNat_natCast]

/-- Exact verification of all ten truncation horizons $T(\epsilon)$ in Table 1 for
$\beta = 0.4 = 2/5$ and $\epsilon \in \{0.1, 0.2, \dots, 1.0\}$. -/
theorem insuranceGame_table1_all :
    algoPeriod (2 / 5) (1 / 10) = 10 ∧
      algoPeriod (2 / 5) (2 / 10) = 9 ∧
      algoPeriod (2 / 5) (3 / 10) = 8 ∧
      algoPeriod (2 / 5) (4 / 10) = 7 ∧
      algoPeriod (2 / 5) (5 / 10) = 7 ∧
      algoPeriod (2 / 5) (6 / 10) = 6 ∧
      algoPeriod (2 / 5) (7 / 10) = 6 ∧
      algoPeriod (2 / 5) (8 / 10) = 6 ∧
      algoPeriod (2 / 5) (9 / 10) = 6 ∧
      algoPeriod (2 / 5) 1 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact algoPeriod_eq_of_pow_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- Exact grid subdivision count $K(0.1) = 8001$ in Algorithm A for `insuranceGame`. -/
theorem insuranceGame_algoGridDiv_point_one :
    algoGridDiv 2 (algoPeriod (2 / 5) (1 / 10)) insuranceMaxAvail (1 / 10) = 8001 := by
  rw [algoGridDiv_def, insuranceGame_table1_all.1]
  have hprod : (∏ k : Fin 2, (insuranceMaxAvail k : ℝ)) = 4 := by
    rw [Fin.prod_univ_two]; norm_num [insuranceMaxAvail]
  rw [hprod]
  have hval : (10 * ((10 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) * 4) / (1 / 10 : ℝ) = ((8000 : ℤ) : ℝ) := by
    norm_num
  rw [hval, Int.floor_intCast]; rfl

/-- For every $\epsilon > 0$, `insuranceGame` admits a $1/K$-grid Markov multipolicy satisfying
the stopping condition `(c-1*)` and `IsEpsNashEquilibrium ε`. -/
theorem insuranceGame_exists_grid_epsNash {ε : ℝ} (hε : 0 < ε) :
    let T := algoPeriod (2 / 5) ε
    let K := algoGridDiv 2 T insuranceMaxAvail ε
    ∃ φ : insuranceGame.MarkovMultipolicy,
      (∀ (k : Fin 2) (n : ℕ) (i : insuranceGame.S n) (lam : Fin 2 → ℚ),
        IsGridPMF K (φ k n i lam)) ∧
      (∀ (k : Fin 2) (i : insuranceGame.OutsideD 0) (lam : Fin 2 → ℚ),
        |insuranceGame.evalIter k φ T 0 i lam -
          insuranceGame.optIter k φ T 0 i lam| < 3 * ε / 5) ∧
      insuranceGame.IsEpsNashEquilibrium ε (insuranceGame.markovToMultipolicy φ) :=
  insuranceGame.exists_grid_algoStop_and_isEpsNashEquilibrium
    insuranceGame_hasUniformTargetLowerBound hε insuranceMaxAvail
    fun n _ i k ↦ insuranceGame_avail_card_le n i.1 k

private lemma insuranceGame_finiteSupport (n : ℕ) (i : insuranceGame.OutsideD n)
    (a : insuranceGame.JointAction n i.1) :
    {j : insuranceGame.OutsideD (n + 1) | 0 < insuranceGame.trans n i.1 a j.1}.Finite := by
  have _ : Finite (insuranceGame.S (n + 1)) :=
    (show ({1, 2} : Set ℕ).Finite from Set.finite_singleton 2 |>.insert 1).to_subtype
  have _ : Finite (insuranceGame.OutsideD (n + 1)) := Subtype.finite
  exact Set.toFinite _

/-- At $\epsilon = 0.1$ ($T = 10, K = 8001$), the initial query $(1, (2, 3))$ extends to a finite
closed evaluation window $W$ on which finite `GridWindowTable` search yields a grid table whose
extension satisfies `(c-1*)` and is $0.1$-optimal at $(1, (2, 3))$. -/
theorem insuranceGame_finite_gridSearch_point_one :
    ∃ W : (n : ℕ) → Finset (insuranceGame.OutsideD n × (Fin 2 → ℚ)),
      (insuranceBoomState 0, insuranceInitGoal) ∈ W 0 ∧
      insuranceGame.IsClosedEvalWindow 10 W ∧
      Fintype.card (insuranceGame.GridWindowTable W 10 8001) ≤
        (∏ n ∈ Finset.Iic 10, ∏ p ∈ W n, ∏ k : Fin 2,
          (8001 + 1) ^ (insuranceGame.avail n k p.1.1).card) ∧
      ∃ τ : insuranceGame.GridWindowTable W 10 8001,
        let φ := insuranceGame.extendGridWindowTable W 10 8001 τ
        ∀ k : Fin 2,
          |insuranceGame.evalIter k φ 10 0 (insuranceBoomState 0) insuranceInitGoal -
            insuranceGame.optIter k φ 10 0 (insuranceBoomState 0) insuranceInitGoal| < 3 / 50 ∧
          insuranceGame.bestResponseValue k (insuranceBoomState 0).1 insuranceInitGoal
              (insuranceGame.markovToMultipolicy φ) - 1 / 10 <
            insuranceGame.valueFun k (insuranceBoomState 0).1 insuranceInitGoal
              (insuranceGame.markovToMultipolicy φ) := by
  have hT : algoPeriod (2 / 5) (1 / 10) = 10 := insuranceGame_table1_all.1
  have hK : algoGridDiv 2 10 insuranceMaxAvail (1 / 10) = 8001 :=
    hT ▸ insuranceGame_algoGridDiv_point_one
  obtain ⟨W, hW0, hW⟩ := insuranceGame.exists_closedEvalWindow_of_finiteSupport
    (algoPeriod (2 / 5) (1 / 10))
    (fun n _ i a ↦ insuranceGame_finiteSupport n i a) {(insuranceBoomState 0, insuranceInitGoal)}
  have hsearch := insuranceGame.exists_finite_gridSearch_on_window
    insuranceGame_hasUniformTargetLowerBound (by norm_num : (0 : ℝ) < 1 / 10) insuranceMaxAvail
    (fun n _ i k ↦ insuranceGame_avail_card_le n i.1 k) W hW
  dsimp only at hsearch; rw [hT, hK] at hsearch; rw [hT] at hW
  refine ⟨W, ?_, hW, hsearch.1, ?_⟩
  · rw [hW0]; exact Finset.mem_singleton_self _
  · obtain ⟨τ, hτ⟩ := hsearch.2
    refine ⟨τ, fun k ↦ ?_⟩
    have hp := hτ k (insuranceBoomState 0, insuranceInitGoal)
      (by rw [hW0]; exact Finset.mem_singleton_self _)
    norm_num at hp ⊢; exact hp

end InsuranceExample

end Papers.arxiv_2505_10126
