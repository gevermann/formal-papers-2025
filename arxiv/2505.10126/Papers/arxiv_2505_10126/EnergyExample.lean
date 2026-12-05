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

public import Papers.arxiv_2505_10126.NashExistence

import PaperLib.Probability.StochasticApproximation.StepSize

/-!
# Nonstationary Nonzero-Sum Markov Games: Energy Management Example

This module formalizes Section 6.1–6.4 (Example 1, Condition C, Proposition 2, Proposition 3, and
Remark 2) of *Nonstationary nonzero-sum Markov games under a probability criterion*
(arXiv:2505.10126) under standard Lean axioms: the nonstationary three-player energy management
game, net demand distribution $\hat{q}_n^k$, hitting-probability lower bound $\beta_n$,
Condition C, Proposition 2 (valid parts, explicit counterexample to part (b), and repaired
conditions), Proposition 3 (Nash equilibrium existence via Theorem 2(c)), and Remark 2 comparing
Condition C with stationary uniform minorization together with a positive-reward joint
non-vacuity instance.

## Main declarations

- `EnergyAct`, `EnergyGame`, `EnergyGame.toGame`, `EnergyGame.qHat`, `EnergyGame.energyS23`,
  `EnergyGame.energyBeta`, `EnergyGame.EnergyConditionC`: three-player energy game and
  Condition C.
- `energyGame_targetTransProb_ge`, `energyConditionC_implies_assumptionATraj`,
  `energyConditionC_implies_assumptionA`, `proposition3_exists_nashEquilibrium`: one-step bound
  $p_n(D \mid i, \bm{a}) \ge \beta_n$, `AssumptionA`, and Proposition 3.
- `proposition2_a`, `proposition2_a1_special`, `proposition2_a2_special`,
  `proposition2_a_special`, `proposition2_b1_special`, `proposition2_b2_special`,
  `proposition2_b_repaired`, `proposition2_b_repaired_of_inf_pos_left`,
  `proposition2_b_repaired_of_inf_pos_right`, `energyGame_prop2b_counterexample`: Proposition 2,
  counterexample `prop2bCounterexampleEnergyGame`, and repaired sufficiency conditions.
- `energyConditionC_of_const_le`, `remark2EnergyGame`, `remark2EnergyGame_energyBeta_eq`,
  `remark2EnergyGame_properties`, `remark2PosRewardEnergyGame`,
  `remark2PosRewardEnergyGame_properties`: Remark 2 ($\beta_n \to 0$) and positive-reward
  non-vacuity check.

## Source correspondence

- `\label{sec5}` (`\label{ex1}`, Condition C): `EnergyAct`, `EnergyGame`, `EnergyGame.toGame`,
  `EnergyGame.qHat`, `EnergyGame.energyS23`, `EnergyGame.energyBeta`,
  `EnergyGame.EnergyConditionC`.
- `\label{sec5}` (Proposition 2): `proposition2_a`, `proposition2_a1_special`,
  `proposition2_a2_special`, `proposition2_a_special`, `proposition2_b1_special`,
  `proposition2_b2_special`, `proposition2_b_repaired`, `proposition2_b_repaired_of_inf_pos_left`,
  `proposition2_b_repaired_of_inf_pos_right`, `energyGame_prop2b_counterexample`.
- `\label{sec5}` (Proposition 3): `energyGame_targetTransProb_ge`,
  `energyConditionC_implies_assumptionATraj`, `energyConditionC_implies_assumptionA`,
  `proposition3_exists_nashEquilibrium`.
- `\label{rem3}` (Remark 2): `energyConditionC_of_const_le`, `remark2EnergyGame`,
  `remark2EnergyGame_energyBeta_eq`, `remark2EnergyGame_properties`,
  `remark2PosRewardEnergyGame`, `remark2PosRewardEnergyGame_properties`.

## Formalization Notes

- **Proposition 2(b)**: As stated, `(b1)` ($\inf_n q_n^1(M_n^1) > 0$) and `(b2)`
  ($\sum_n \sum_{m \ge M_n^k} \hat{q}_n^k(m) = \infty$ for $k = 2, 3$) do not imply Condition C
  ($\sum_n \beta_n = \infty$), even when $M_n^k \le M_*^k$ and the special cases of `(b1)` and
  `(b2)` hold. Witness `prop2bCounterexampleEnergyGame` has $M_n^k = 1$, $q_n^1(1) = 1/2$,
  $g_n^k(0) = g_n^k(1) = 1/2$, and $q_n^k(m) = \frac{1/2}{(n+m)(n+m+1)}$ for $m \ge 1$, giving
  $s_k(n) \asymp \frac{1}{n+1}$ (divergent sums) while $\beta_n \le \frac{1}{8(n+1)^2}$ is
  summable (`energyGame_prop2b_counterexample`). The repaired statement `proposition2_b_repaired`
  adds $\sum_{n=0}^\infty s_2(n) s_3(n) = \infty$.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_10126

/-! ### 1. Telescoping tail distributions and harmonic divergence helpers -/

section Helpers

private lemma hasSum_one_div_mul_succ {a : ℝ} (ha : 0 < a) :
    HasSum (fun j : ℕ ↦ 1 / ((a + j) * (a + j + 1))) (1 / a) := by
  have hterm : ∀ j : ℕ, 1 / ((a + j) * (a + j + 1)) =
      1 / (a + (j : ℝ)) - 1 / (a + ((j + 1 : ℕ) : ℝ)) := fun j ↦ by
    have h1 : 0 < a + (j : ℝ) := by positivity
    have h2 : 0 < a + ((j + 1 : ℕ) : ℝ) := by positivity
    push_cast; field_simp [h1.ne', h2.ne']; ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ K : ℕ, (∑ j ∈ Finset.range K,
        (1 / (a + (j : ℝ)) - 1 / (a + ((j + 1 : ℕ) : ℝ)))) = 1 / a - 1 / (a + K) := fun K ↦ by
      simpa using Finset.sum_range_sub' (fun j : ℕ ↦ 1 / (a + (j : ℝ))) K
    simp_rw [hsum]
    have htop : Tendsto (fun K : ℕ ↦ a + (K : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
    have hzero : Tendsto (fun K : ℕ ↦ 1 / (a + (K : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop
    simpa using tendsto_const_nhds.sub hzero
  · intro j
    exact sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))

private noncomputable def tailHarmonicWeight (δ : ℝ) (n m : ℕ) : ℝ :=
  match m with
  | 0 => 1 - δ / ((n : ℝ) + 1)
  | j + 1 => δ / (((n + (j + 1) : ℕ) : ℝ) * ((n + (j + 1) + 1 : ℕ) : ℝ))

private lemma tailHarmonicWeight_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n m : ℕ) :
    0 ≤ tailHarmonicWeight δ n m := by
  cases m with
  | zero =>
    dsimp [tailHarmonicWeight]
    linarith [(div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 (by linarith)]
  | succ j => dsimp [tailHarmonicWeight]; positivity

private lemma hasSum_tailHarmonicWeight {δ : ℝ} (n : ℕ) :
    HasSum (tailHarmonicWeight δ n) 1 := by
  have h1 := (hasSum_one_div_mul_succ (by positivity : 0 < (n : ℝ) + 1)).mul_left δ
  rw [mul_one_div] at h1
  have hsub : HasSum (fun j : ℕ ↦ tailHarmonicWeight δ n (j + 1)) (δ / ((n : ℝ) + 1)) :=
    h1.congr_fun fun j ↦ by dsimp [tailHarmonicWeight]; push_cast; ring
  have hsub' : HasSum (fun j : ℕ ↦ tailHarmonicWeight δ n (j + 1))
      (1 - ∑ i ∈ Finset.range 1, tailHarmonicWeight δ n i) := by
    convert hsub using 1; simp [tailHarmonicWeight]
  exact (hasSum_nat_add_iff' 1 (f := tailHarmonicWeight δ n)).1 hsub'

private noncomputable def tailHarmonicPMF (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) : PMF ℕ :=
  ⟨fun m ↦ ENNReal.ofReal (tailHarmonicWeight δ n m), by
    have hnn := tailHarmonicWeight_nonneg hδ0 hδ1 n
    have h2 : HasSum (fun m ↦ ENNReal.ofNNReal ⟨tailHarmonicWeight δ n m, hnn m⟩) 1 :=
      ENNReal.hasSum_coe.2 (NNReal.hasSum_coe.1 (hasSum_tailHarmonicWeight n))
    refine h2.congr_fun fun m ↦ ?_
    rw [ENNReal.ofReal_eq_coe_nnreal (hnn m)]; rfl⟩

private lemma tailHarmonicPMF_apply_zero (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    (tailHarmonicPMF δ hδ0 hδ1 n 0).toReal = 1 - δ / ((n : ℝ) + 1) := by
  change (ENNReal.ofReal (tailHarmonicWeight δ n 0)).toReal = _
  rw [ENNReal.toReal_ofReal (tailHarmonicWeight_nonneg hδ0 hδ1 n 0)]; rfl

private lemma tailHarmonicPMF_apply_succ (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n j : ℕ) :
    (tailHarmonicPMF δ hδ0 hδ1 n (j + 1)).toReal =
      δ / (((n + (j + 1) : ℕ) : ℝ) * ((n + (j + 1) + 1 : ℕ) : ℝ)) := by
  change (ENNReal.ofReal (tailHarmonicWeight δ n (j + 1))).toReal = _
  rw [ENNReal.toReal_ofReal (tailHarmonicWeight_nonneg hδ0 hδ1 n (j + 1))]; rfl

private noncomputable def twoPointPMF {α : Type*} (a b : α) (p : ℝ≥0) (hp : p ≤ 1) : PMF α :=
  (PMF.ofFintype (fun c : Bool ↦ if c then (p : ℝ≥0∞) else ((1 - p : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one])).map
      (fun c ↦ if c then a else b)

private lemma twoPointPMF_apply_left {α : Type*} {a b : α} (hab : a ≠ b) (p : ℝ≥0)
    (hp : p ≤ 1) : (twoPointPMF a b p hp a).toReal = p := by
  classical
  rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [hab]

private lemma twoPointPMF_apply_right {α : Type*} {a b : α} (hab : a ≠ b) (p : ℝ≥0)
    (hp : p ≤ 1) : (twoPointPMF a b p hp b).toReal = 1 - (p : ℝ) := by
  classical
  rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hab.symm, ENNReal.toReal_sub_of_le (ENNReal.coe_le_one_iff.2 hp) ENNReal.one_ne_top]

private lemma twoPointPMF_mem_support {α : Type*} {a b x : α} {p : ℝ≥0} {hp : p ≤ 1}
    (hx : x ∈ (twoPointPMF a b p hp).support) : x = a ∨ x = b := by
  classical
  rw [PMF.mem_support_iff, twoPointPMF, PMF.map_apply] at hx
  by_contra hnot; push Not at hnot
  exact hx (tsum_eq_zero_iff.2 fun c ↦ by cases c <;> simp [hnot.1, hnot.2])

private lemma not_summable_of_eventually_ge_harmonic {f : ℕ → ℝ}
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) (n₀ : ℕ)
    (hge : ∀ n ≥ n₀, c / ((n : ℝ) + γ) ≤ f n) : ¬ Summable f := by
  intro hsum
  have hpoly : Summable (polyStepSize c ((n₀ : ℝ) + γ) 1) := by
    refine ((summable_nat_add_iff n₀).2 hsum).of_nonneg_of_le
      (fun k ↦ polyStepSize_nonneg hc.le (by positivity) k) fun k ↦ ?_
    rw [polyStepSize_apply, Real.rpow_one]
    have hle := hge (k + n₀) (Nat.le_add_left n₀ k)
    push_cast at hle ⊢; simpa [add_assoc] using hle
  linarith [(summable_polyStepSize_iff hc (by positivity)).1 hpoly]

end Helpers

/-! ### 2. Three-player energy management game and Condition C -/

section EnergyExample

/-- Action space for the three-player energy management game: Player 0 chooses offers
`(a^{1,2}, a^{1,3}) : ℕ × ℕ`, while Players 1 and 2 choose demands in `ℕ`. -/
abbrev EnergyAct (k : Fin 3) : Type :=
  match k with
  | ⟨0, _⟩ => ℕ × ℕ
  | ⟨1, _⟩ => ℕ
  | ⟨2, _⟩ => ℕ

private instance instDecidableEqEnergyAct (k : Fin 3) : DecidableEq (EnergyAct k) :=
  match k with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance
  | ⟨2, _⟩ => inferInstance

/-- Nonstationary three-player energy management game with capacities $M_n^k$, available action
sets $A_n^k(i)$, independent consumption/generation laws $q_n^1, q_n^2, q_n^3$, utility-purchase
laws $g_n^2, g_n^3$, and nonnegative stage rational rewards $r_n^k$. -/
structure EnergyGame where
  /-- Storage capacities $M_n^k$ for player $k \in \{0, 1, 2\}$ in period $n$. -/
  M : ℕ → Fin 3 → ℕ
  /-- Finite nonempty available action sets $A_n^k(i)$ on $S_n$. -/
  avail : (n : ℕ) → (k : Fin 3) → {i : Fin 3 → ℕ // ∀ l, i l ≤ M n l} → Finset (EnergyAct k)
  /-- Nonemptiness of $A_n^k(i)$. -/
  avail_nonempty : ∀ n k i, (avail n k i).Nonempty
  /-- Player 0's energy offers satisfy $b_1 + b_2 \le i_0$. -/
  avail_sub_0 : ∀ n i b, b ∈ avail n 0 i → b.1 + b.2 ≤ i.1 0
  /-- Player 1's demand satisfies $b \le M_n^1 - i_1$. -/
  avail_sub_1 : ∀ n i b, b ∈ avail n 1 i → b ≤ M n 1 - i.1 1
  /-- Player 2's demand satisfies $b \le M_n^2 - i_2$. -/
  avail_sub_2 : ∀ n i b, b ∈ avail n 2 i → b ≤ M n 2 - i.1 2
  /-- Player 0 net energy law $q_n^1$ supported on $[-M_n^0, M_n^0]$. -/
  q1 : ℕ → PMF ℤ
  /-- Support bound for $q_n^1$. -/
  q1_support : ∀ n m, m ∈ (q1 n).support → -(M n 0 : ℤ) ≤ m ∧ m ≤ (M n 0 : ℤ)
  /-- Consumption laws $q_n^{1+k}$ on $\mathbb{N}$ for Players 1 and 2. -/
  q23 : ℕ → Fin 2 → PMF ℕ
  /-- Utility-purchase laws $g_n^{1+k}$ supported on $[0, M_n^{1+k}]$ for Players 1 and 2. -/
  g23 : ℕ → Fin 2 → PMF ℕ
  /-- Support bound for $g_n^{1+k}$. -/
  g23_support : ∀ n k m, m ∈ (g23 n k).support → m ≤ M n k.succ
  /-- Nonnegative stage rational rewards $r_n^k(i, \bm{a})$. -/
  r : (n : ℕ) → (k : Fin 3) → (i : {i : Fin 3 → ℕ // ∀ l, i l ≤ M n l}) →
    ((l : Fin 3) → avail n l i) → ℚ
  /-- Nonnegativity of stage rewards. -/
  r_nonneg : ∀ n k i a, 0 ≤ r n k i a

namespace EnergyGame

/-- Net demand PMF $\hat{q}_n^{1+k}$ for $\xi_n^{1+k} - \eta_n^{1+k}$ on $\mathbb{Z}$. -/
noncomputable def qHat (E : EnergyGame) (n : ℕ) (k : Fin 2) : PMF ℤ :=
  (E.q23 n k).bind fun (x : ℕ) ↦ PMF.map (fun (y : ℕ) ↦ (x : ℤ) - (y : ℤ)) (E.g23 n k)

/-- Definitional expansion of `qHat`. -/
lemma qHat_def (E : EnergyGame) (n : ℕ) (k : Fin 2) :
    E.qHat n k =
      (E.q23 n k).bind fun (x : ℕ) ↦ PMF.map (fun (y : ℕ) ↦ (x : ℤ) - (y : ℤ)) (E.g23 n k) := by
  rfl

/-- Convolution formula for $\hat{q}_n^{1+k}(m)$. -/
lemma qHat_apply_eq_sum (E : EnergyGame) (n : ℕ) (k : Fin 2) (m : ℤ) :
    E.qHat n k m =
      ∑ l ∈ Finset.Iic (E.M n k.succ),
        if 0 ≤ (l : ℤ) + m then E.q23 n k ((l : ℤ) + m).toNat * E.g23 n k l else 0 := by
  classical
  rw [qHat_def, PMF.bind_apply]
  have hinner : ∀ x : ℕ,
      E.q23 n k x * ((E.g23 n k).map fun y : ℕ ↦ (x : ℤ) - (y : ℤ)) m =
        ∑ l ∈ Finset.Iic (E.M n k.succ),
          if (x : ℤ) = (l : ℤ) + m then E.q23 n k x * E.g23 n k l else 0 := by
    intro x
    rw [PMF.map_apply, tsum_eq_sum (s := Finset.Iic (E.M n k.succ))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by omega : (x : ℤ) = (l : ℤ) + m) h2
      · exact absurd (by omega : m = (x : ℤ) - (l : ℤ)) h1
      · simp
    · intro y hy
      rw [Finset.mem_Iic, not_le] at hy
      have hg0 : E.g23 n k y = 0 := by
        by_contra hne
        exact absurd (E.g23_support n k y ((PMF.mem_support_iff (E.g23 n k) y).2 hne))
          (not_le.2 hy)
      rw [hg0]; simp only [ite_self]
  rw [tsum_congr hinner, Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hnonneg : 0 ≤ (l : ℤ) + m
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnonneg h), tsum_eq_single ((l : ℤ) + m).toNat]
    · simp [Int.toNat_of_nonneg hnonneg]
    · intro x hx; rw [ite_eq_right_iff]; intro hxeq
      exact absurd (by have := congrArg Int.toNat hxeq; simpa using this) hx
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hnonneg)]
    refine tsum_eq_zero_iff.2 fun x ↦ ite_eq_right_iff.2 fun hxeq ↦
      absurd (hxeq ▸ Int.natCast_nonneg x) hnonneg

/-- Evaluation of $\hat{q}_n^{1+k}(m)$ for $m \ge 0$. -/
lemma qHat_apply_of_nonneg (E : EnergyGame) (n : ℕ) (k : Fin 2) (m : ℕ) :
    (E.qHat n k (m : ℤ)).toReal =
      ∑ l ∈ Finset.Iic (E.M n k.succ), (E.q23 n k (m + l)).toReal * (E.g23 n k l).toReal := by
  rw [E.qHat_apply_eq_sum n k (m : ℤ)]
  have hne : ∀ l ∈ Finset.Iic (E.M n k.succ),
      (if (0 : ℤ) ≤ (l : ℤ) + (m : ℤ) then
        E.q23 n k ((l : ℤ) + (m : ℤ)).toNat * E.g23 n k l else 0) ≠ ⊤ := fun l _ ↦ by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · simp
  rw [ENNReal.toReal_sum hne]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h0 : (0 : ℤ) ≤ (l : ℤ) + (m : ℤ) := by positivity
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), ENNReal.toReal_mul]
  congr 1; rw [show ((l : ℤ) + (m : ℤ)).toNat = m + l from by omega]

/-- Evaluation of $\hat{q}_n^{1+k}(m)$ for $m < 0$. -/
lemma qHat_apply_of_neg (E : EnergyGame) (n : ℕ) (k : Fin 2) {m : ℤ} (hm : m < 0) :
    (E.qHat n k m).toReal =
      ∑ l ∈ Finset.Icc m.natAbs (E.M n k.succ),
        (E.q23 n k (l - m.natAbs)).toReal * (E.g23 n k l).toReal := by
  rw [E.qHat_apply_eq_sum n k m]
  have hne : ∀ l ∈ Finset.Iic (E.M n k.succ),
      (if (0 : ℤ) ≤ (l : ℤ) + m then
        E.q23 n k ((l : ℤ) + m).toNat * E.g23 n k l else 0) ≠ ⊤ := fun l _ ↦ by
    split_ifs
    · exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    · simp
  rw [ENNReal.toReal_sum hne]
  have hite : ∀ l : ℕ,
      (if (0 : ℤ) ≤ (l : ℤ) + m then
        E.q23 n k ((l : ℤ) + m).toNat * E.g23 n k l else 0).toReal =
        if (0 : ℤ) ≤ (l : ℤ) + m then
          (E.q23 n k ((l : ℤ) + m).toNat * E.g23 n k l).toReal else 0 := fun l ↦ by
    split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  have hmabs : (m.natAbs : ℤ) = -m := Int.ofNat_natAbs_of_nonpos hm.le
  have hflt : (Finset.Iic (E.M n k.succ)).filter (fun l : ℕ ↦ (0 : ℤ) ≤ (l : ℤ) + m) =
      Finset.Icc m.natAbs (E.M n k.succ) := by
    ext l; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]; omega
  rw [hflt]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_ge : m.natAbs ≤ l := (Finset.mem_Icc.1 hl).1
  have hnat : ((l : ℤ) + m).toNat = l - m.natAbs := by
    rw [← Int.ofNat_inj, Int.toNat_of_nonneg (by omega), Nat.cast_sub hl_ge, hmabs]; ring
  rw [ENNReal.toReal_mul, hnat]

/-- Stage storage evolution map for Player 0. -/
def step0 (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t1 t2 : ℕ) (m : ℤ) :
    Fin (E.M (n + 1) 0 + 1) :=
  ⟨min (E.M (n + 1) 0) ((i 0 : ℤ) - (t1 : ℤ) - (t2 : ℤ) - m).toNat,
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Value formula for `step0`. -/
@[simp] lemma step0_val (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t1 t2 : ℕ) (m : ℤ) :
    (E.step0 n i t1 t2 m).val =
      min (E.M (n + 1) 0) ((i 0 : ℤ) - (t1 : ℤ) - (t2 : ℤ) - m).toNat := by rfl

/-- Stage storage evolution map for Player 1. -/
def step1 (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t1 : ℕ) (m : ℤ) :
    Fin (E.M (n + 1) 1 + 1) :=
  ⟨min (E.M (n + 1) 1) ((i 1 : ℤ) + (t1 : ℤ) - m).toNat,
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Value formula for `step1`. -/
@[simp] lemma step1_val (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t1 : ℕ) (m : ℤ) :
    (E.step1 n i t1 m).val = min (E.M (n + 1) 1) ((i 1 : ℤ) + (t1 : ℤ) - m).toNat := by rfl

/-- Stage storage evolution map for Player 2. -/
def step2 (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t2 : ℕ) (m : ℤ) :
    Fin (E.M (n + 1) 2 + 1) :=
  ⟨min (E.M (n + 1) 2) ((i 2 : ℤ) + (t2 : ℤ) - m).toNat,
    Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Value formula for `step2`. -/
@[simp] lemma step2_val (E : EnergyGame) (n : ℕ) (i : Fin 3 → ℕ) (t2 : ℕ) (m : ℤ) :
    (E.step2 n i t2 m).val = min (E.M (n + 1) 2) ((i 2 : ℤ) + (t2 : ℤ) - m).toNat := by rfl

/-- Equivalence between per-player bounded coordinates and bounded state vectors in `S n`. -/
def coordEquiv (E : EnergyGame) (n : ℕ) :
    (∀ l : Fin 3, Fin (E.M n l + 1)) ≃ {j : Fin 3 → ℕ // ∀ l, j l ≤ E.M n l} where
  toFun f := ⟨fun l ↦ (f l).1, fun l ↦ Nat.lt_succ_iff.1 (f l).2⟩
  invFun j l := ⟨j.1 l, Nat.lt_succ_of_le (j.2 l)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `coordEquiv`. -/
@[simp] lemma coordEquiv_apply (E : EnergyGame) (n : ℕ)
    (f : ∀ l : Fin 3, Fin (E.M n l + 1)) (l : Fin 3) :
    (E.coordEquiv n f).1 l = (f l).1 := by rfl

/-- Inverse application of `coordEquiv`. -/
@[simp] lemma coordEquiv_symm_apply (E : EnergyGame) (n : ℕ)
    (j : {j : Fin 3 → ℕ // ∀ l, j l ≤ E.M n l}) (l : Fin 3) :
    ((E.coordEquiv n).symm j l).1 = j.1 l := by rfl

/-- Marginal next-state PMFs for the three players under action profile `a`. -/
noncomputable def coordTransPMF (E : EnergyGame) (n : ℕ)
    (i : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l}) (a : (l : Fin 3) → E.avail n l i) :
    (l : Fin 3) → PMF (Fin (E.M (n + 1) l + 1))
  | ⟨0, _⟩ => (E.q1 n).map (E.step0 n i.1 (min (a 0).1.1 (a 1).1) (min (a 0).1.2 (a 2).1))
  | ⟨1, _⟩ => (E.qHat n 0).map (E.step1 n i.1 (min (a 0).1.1 (a 1).1))
  | ⟨2, _⟩ => (E.qHat n 1).map (E.step2 n i.1 (min (a 0).1.2 (a 2).1))

/-- Coordinate-0 marginal law under `coordTransPMF`. -/
@[simp] lemma coordTransPMF_zero (E : EnergyGame) (n : ℕ)
    (i : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l}) (a : (l : Fin 3) → E.avail n l i) :
    E.coordTransPMF n i a 0 =
      (E.q1 n).map (E.step0 n i.1 (min (a 0).1.1 (a 1).1) (min (a 0).1.2 (a 2).1)) := by rfl

/-- Coordinate-1 marginal law under `coordTransPMF`. -/
@[simp] lemma coordTransPMF_one (E : EnergyGame) (n : ℕ)
    (i : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l}) (a : (l : Fin 3) → E.avail n l i) :
    E.coordTransPMF n i a 1 =
      (E.qHat n 0).map (E.step1 n i.1 (min (a 0).1.1 (a 1).1)) := by rfl

/-- Coordinate-2 marginal law under `coordTransPMF`. -/
@[simp] lemma coordTransPMF_two (E : EnergyGame) (n : ℕ)
    (i : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l}) (a : (l : Fin 3) → E.avail n l i) :
    E.coordTransPMF n i a 2 =
      (E.qHat n 1).map (E.step2 n i.1 (min (a 0).1.2 (a 2).1)) := by rfl

/-- Convert an `EnergyGame` into a 3-player `NonstationaryMarkovGame` with target set
$D = \{(0, 0, 0)\}$. -/
@[expose] noncomputable def toGame (E : EnergyGame) :
    NonstationaryMarkovGame 3 (Fin 3 → ℕ) (fun _ ↦ EnergyAct) where
  S n := {i : Fin 3 → ℕ | ∀ l, i l ≤ E.M n l}
  D := {fun _ ↦ 0}
  hD_ne := ⟨fun _ ↦ 0, rfl⟩
  hD_sub n _ hj l := by rw [Set.mem_singleton_iff.1 hj]; exact Nat.zero_le _
  avail n k i := E.avail n k i
  avail_nonempty n k i := E.avail_nonempty n k i
  trans n i a := (ProbabilityTheory.prodPMF (E.coordTransPMF n i a)).map (E.coordEquiv (n + 1))
  reward n k i a := E.r n k i a
  reward_nonneg n k i a := E.r_nonneg n k i a

/-- Stage-$n$ state space of `E.toGame`. -/
@[simp] lemma toGame_S (E : EnergyGame) (n : ℕ) :
    E.toGame.S n = {i : Fin 3 → ℕ | ∀ l, i l ≤ E.M n l} := by rfl

/-- Target set of `E.toGame`. -/
@[simp] lemma toGame_D (E : EnergyGame) : E.toGame.D = {fun _ ↦ 0} := by rfl

/-- Available actions in `E.toGame`. -/
@[simp] lemma toGame_avail (E : EnergyGame) (n : ℕ) (k : Fin 3) (i : E.toGame.S n) :
    E.toGame.avail n k i = E.avail n k i := by rfl

/-- Stage reward in `E.toGame`. -/
@[simp] lemma toGame_reward (E : EnergyGame) (n : ℕ) (k : Fin 3) (i : E.toGame.S n)
    (a : E.toGame.JointAction n i) :
    E.toGame.reward n k i a = E.r n k i a := by rfl

/-- Product transition formula for `E.toGame.trans`. -/
lemma toGame_trans_apply (E : EnergyGame) (n : ℕ) (i : E.toGame.S n)
    (a : E.toGame.JointAction n i) (j : E.toGame.S (n + 1)) :
    (E.toGame.trans n i a j).toReal =
      (E.coordTransPMF n i a 0 ⟨j.1 0, Nat.lt_succ_of_le (j.2 0)⟩).toReal *
        (E.coordTransPMF n i a 1 ⟨j.1 1, Nat.lt_succ_of_le (j.2 1)⟩).toReal *
        (E.coordTransPMF n i a 2 ⟨j.1 2, Nat.lt_succ_of_le (j.2 2)⟩).toReal := by
  classical
  let i' : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l} := ⟨i.1, i.2⟩
  let a' : (l : Fin 3) → E.avail n l i' := a
  let j' : {j : Fin 3 → ℕ // ∀ l, j l ≤ E.M (n + 1) l} := ⟨j.1, j.2⟩
  have hpmf : ((ProbabilityTheory.prodPMF (E.coordTransPMF n i' a')).map
      (E.coordEquiv (n + 1)) j') =
      ProbabilityTheory.prodPMF (E.coordTransPMF n i' a') ((E.coordEquiv (n + 1)).symm j') := by
    rw [PMF.map_apply]
    refine (tsum_eq_single ((E.coordEquiv (n + 1)).symm j') fun f hf ↦ ?_).trans ?_
    · split_ifs with hfj
      · exact absurd ((E.coordEquiv (n + 1)).eq_symm_apply.2 hfj.symm) hf
      · rfl
    · simp
  change (((ProbabilityTheory.prodPMF (E.coordTransPMF n i' a')).map
    (E.coordEquiv (n + 1)) j')).toReal = _
  rw [hpmf, ProbabilityTheory.toReal_prodPMF_apply, Fin.prod_univ_three]; rfl

/-- Upper-tail probability $s_{1+k}(n) = \sum_{m \ge M_n^{1+k}} \hat{q}_n^{1+k}(m)$ for Players
1 and 2. -/
noncomputable def energyS23 (E : EnergyGame) (k : Fin 2) (n : ℕ) : ℝ :=
  ∑' m : {m : ℤ // (E.M n k.succ : ℤ) ≤ m}, (E.qHat n k m.1).toReal

/-- Definitional expansion of `energyS23`. -/
lemma energyS23_def (E : EnergyGame) (k : Fin 2) (n : ℕ) :
    E.energyS23 k n =
      ∑' m : {m : ℤ // (E.M n k.succ : ℤ) ≤ m}, (E.qHat n k m.1).toReal := by rfl

/-- Nonnegativity of `energyS23`. -/
lemma energyS23_nonneg (E : EnergyGame) (k : Fin 2) (n : ℕ) : 0 ≤ E.energyS23 k n :=
  tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg

/-- Summability of real weights of `qHat`. -/
lemma summable_toReal_qHat (E : EnergyGame) (n : ℕ) (k : Fin 2) :
    Summable fun m : ℤ ↦ (E.qHat n k m).toReal :=
  ENNReal.summable_toReal (E.qHat n k).tsum_coe_ne_top

/-- Upper bound `energyS23 k n ≤ 1`. -/
lemma energyS23_le_one (E : EnergyGame) (k : Fin 2) (n : ℕ) : E.energyS23 k n ≤ 1 := by
  have hsum : Summable fun m : ℤ ↦ (E.qHat n k m).toReal := E.summable_toReal_qHat n k
  have hle : ∑' m : {m : ℤ // (E.M n k.succ : ℤ) ≤ m}, (E.qHat n k m.1).toReal ≤
      ∑' m : ℤ, (E.qHat n k m).toReal :=
    (hsum.subtype _).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl) hsum
  have h1 : ∑' m : ℤ, (E.qHat n k m).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun m ↦ (E.qHat n k).apply_ne_top m), (E.qHat n k).tsum_coe,
      ENNReal.toReal_one]
  exact hle.trans_eq h1

/-- Stage-$n$ lower bound $\beta_n = q_n^0(M_n^0) s_1(n) s_2(n)$ on the target-hitting probability
$p_n(D \mid i, \bm{a})$. -/
noncomputable def energyBeta (E : EnergyGame) (n : ℕ) : ℝ :=
  (E.q1 n (E.M n 0)).toReal * E.energyS23 0 n * E.energyS23 1 n

/-- Definitional expansion of `energyBeta`. -/
lemma energyBeta_def (E : EnergyGame) (n : ℕ) :
    E.energyBeta n = (E.q1 n (E.M n 0)).toReal * E.energyS23 0 n * E.energyS23 1 n := by rfl

/-- Nonnegativity of `energyBeta`. -/
lemma energyBeta_nonneg (E : EnergyGame) (n : ℕ) : 0 ≤ E.energyBeta n :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (E.energyS23_nonneg 0 n)) (E.energyS23_nonneg 1 n)

/-- Upper bound `(E.q1 n m).toReal ≤ 1`. -/
lemma q1_toReal_le_one (E : EnergyGame) (n : ℕ) (m : ℤ) : (E.q1 n m).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (E.q1 n) m)).trans_eq ENNReal.toReal_one

/-- Upper bound `energyBeta n ≤ 1`. -/
lemma energyBeta_le_one (E : EnergyGame) (n : ℕ) : E.energyBeta n ≤ 1 := by
  have h1 : (E.q1 n (E.M n 0)).toReal * E.energyS23 0 n ≤ 1 :=
    (mul_le_of_le_one_left (E.energyS23_nonneg 0 n) (E.q1_toReal_le_one n _)).trans
      (E.energyS23_le_one 0 n)
  exact (mul_le_of_le_one_left (E.energyS23_nonneg 1 n) h1).trans (E.energyS23_le_one 1 n)

/-- Condition C for the three-player energy management game: $\sum_{n=0}^\infty \beta_n = \infty$.
-/
def EnergyConditionC (E : EnergyGame) : Prop := ¬ Summable E.energyBeta

/-- Characterization of `EnergyConditionC`. -/
lemma energyConditionC_def (E : EnergyGame) :
    E.EnergyConditionC ↔ ¬ Summable E.energyBeta := Iff.rfl

end EnergyGame

private lemma tsum_subtype_le_map_zero {M1 M2 : ℕ} (q : PMF ℤ) (step : ℤ → Fin (M2 + 1))
    (hstep : ∀ m : ℤ, (M1 : ℤ) ≤ m → step m = 0) :
    (∑' m : {m : ℤ // (M1 : ℤ) ≤ m}, (q m.1).toReal) ≤ (q.map step 0).toReal := by
  have hle : ∑' m : {m : ℤ // (M1 : ℤ) ≤ m}, q m.1 ≤ q.map step 0 := by
    rw [PMF.map_apply]
    refine CompleteLattice.summable.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ bot_le) (fun m ↦ ?_) CompleteLattice.summable
    simp [hstep m.1 m.2]
  rw [← ENNReal.tsum_toReal_eq (fun m : {m : ℤ // (M1 : ℤ) ≤ m} ↦ q.apply_ne_top m.1)]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle

/-- For every state $i \in S_n$ (in particular $i \in S_n \setminus D$) and action profile
$\bm{a} \in \bm{A}_n(i)$, the one-step transition probability into $D = \{(0, 0, 0)\}$ is at least
$\beta_n$. -/
theorem energyGame_targetTransProb_ge (E : EnergyGame) (n : ℕ) (i : E.toGame.S n)
    (a : E.toGame.JointAction n i) :
    E.energyBeta n ≤ E.toGame.targetTransProb n i a := by
  classical
  let i' : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M n l} := ⟨i.1, i.2⟩
  let a' : (l : Fin 3) → E.avail n l i' := a
  let j0 : E.toGame.S (n + 1) := ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩
  have htarget : E.toGame.targetTransProb n i a = (E.toGame.trans n i a j0).toReal := by
    rw [NonstationaryMarkovGame.targetTransProb_def, tsum_eq_single j0]
    · simp [j0]
    · intro j hj; rw [Set.indicator_of_notMem]; intro hmem; apply hj; ext l
      have h0 : j.1 = fun _ ↦ 0 := Set.mem_singleton_iff.1 hmem; simp [j0, h0]
  rw [htarget, E.toGame_trans_apply n i a j0, EnergyGame.energyBeta_def]
  change _ ≤ (E.coordTransPMF n i' a' 0 0).toReal * (E.coordTransPMF n i' a' 1 0).toReal *
    (E.coordTransPMF n i' a' 2 0).toReal
  have hf0 : (E.q1 n (E.M n 0)).toReal ≤ (E.coordTransPMF n i' a' 0 0).toReal := by
    have hstep0 : E.step0 n i'.1 (min (a' 0).1.1 (a' 1).1) (min (a' 0).1.2 (a' 2).1)
        (E.M n 0 : ℤ) = 0 := by
      ext; rw [EnergyGame.step0_val]
      have hi0 : (i'.1 0 : ℤ) ≤ E.M n 0 := Int.ofNat_le.2 (i'.2 0)
      simp [Int.toNat_of_nonpos (by omega : (i'.1 0 : ℤ) - (min (a' 0).1.1 (a' 1).1 : ℤ) -
        (min (a' 0).1.2 (a' 2).1 : ℤ) - (E.M n 0 : ℤ) ≤ 0)]
    have hle : E.q1 n (E.M n 0) ≤ E.coordTransPMF n i' a' 0 0 := by
      rw [EnergyGame.coordTransPMF_zero, PMF.map_apply]
      exact le_trans (by simp [hstep0]) (le_tsum _ (E.M n 0 : ℤ))
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  have hf1 : E.energyS23 0 n ≤ (E.coordTransPMF n i' a' 1 0).toReal := by
    rw [EnergyGame.energyS23_def, EnergyGame.coordTransPMF_one]
    refine tsum_subtype_le_map_zero (E.qHat n 0) _ fun m hm ↦ ?_
    have ha1 := (Nat.le_sub_iff_add_le (i'.2 1)).1 (E.avail_sub_1 n i' (a' 1).1 (a' 1).2)
    have hmin : min (a' 0).1.1 (a' 1).1 ≤ (a' 1).1 := min_le_right _ _
    have hm1 : (E.M n 1 : ℤ) ≤ m := hm
    ext; rw [EnergyGame.step1_val]
    simp [Int.toNat_of_nonpos (by omega : (i'.1 1 : ℤ) + (min (a' 0).1.1 (a' 1).1 : ℤ) - m ≤ 0)]
  have hf2 : E.energyS23 1 n ≤ (E.coordTransPMF n i' a' 2 0).toReal := by
    rw [EnergyGame.energyS23_def, EnergyGame.coordTransPMF_two]
    refine tsum_subtype_le_map_zero (E.qHat n 1) _ fun m hm ↦ ?_
    have ha2 := (Nat.le_sub_iff_add_le (i'.2 2)).1 (E.avail_sub_2 n i' (a' 2).1 (a' 2).2)
    have hmin : min (a' 0).1.2 (a' 2).1 ≤ (a' 2).1 := min_le_right _ _
    have hm2 : (E.M n 2 : ℤ) ≤ m := hm
    ext; rw [EnergyGame.step2_val]
    simp [Int.toNat_of_nonpos (by omega : (i'.1 2 : ℤ) + (min (a' 0).1.2 (a' 2).1 : ℤ) - m ≤ 0)]
  exact mul_le_mul (mul_le_mul hf0 hf1 (E.energyS23_nonneg 0 n) ENNReal.toReal_nonneg) hf2
    (E.energyS23_nonneg 1 n) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Condition C implies prefix-level finite hitting (`AssumptionATraj`) for the energy
management game, handling both $\beta_m < 1$ everywhere in the tail and the atomic case
$\beta_m = 1$ at some stage $m \ge n$. -/
theorem energyConditionC_implies_assumptionATraj (E : EnergyGame) (hC : E.EnergyConditionC) :
    E.toGame.AssumptionATraj := by
  intro n π x hnotD
  by_cases hlt : ∀ m ≥ n, E.energyBeta m < 1
  · let β' : ℕ → ℝ := fun m ↦ if m < n then 0 else E.energyBeta m
    have hβ' : ∀ m, 0 ≤ β' m ∧ β' m < 1 := fun m ↦ by
      dsimp only [β']; split_ifs with hm
      · exact ⟨le_rfl, zero_lt_one⟩
      · exact ⟨E.energyBeta_nonneg m, hlt m (not_lt.1 hm)⟩
    have hbound' : ∀ m (i : E.toGame.S m), i.1 ∉ E.toGame.D →
        ∀ a : E.toGame.JointAction m i, β' m ≤ E.toGame.targetTransProb m i a := fun m i _ a ↦ by
      dsimp only [β']; split_ifs with hm
      · exact E.toGame.targetTransProb_nonneg m i a
      · exact energyGame_targetTransProb_ge E m i a
    have hdiv' : ¬ Summable β' := by
      intro hs
      have htail : Summable fun k ↦ β' (k + n) := (summable_nat_add_iff n).2 hs
      have htailE : Summable fun k ↦ E.energyBeta (k + n) :=
        htail.congr fun k ↦ by
          dsimp only [β']; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      exact hC ((summable_nat_add_iff n).1 htailE)
    exact E.toGame.assumptionATraj_of_sum_diverge hβ' hbound' hdiv' n π x hnotD
  · push Not at hlt
    obtain ⟨m, hnm, hm1⟩ := hlt
    have hm_eq : E.energyBeta m = 1 := le_antisymm (E.energyBeta_le_one m) hm1
    let k : ℕ := m - n + 1
    have hle := E.toGame.traj_tauD_gt_add_le (fun t ↦ E.energyBeta_le_one t)
      (fun t i _ a ↦ energyGame_targetTransProb_ge E t i a) π k n x hnotD
    have hprod0 : ∏ t ∈ Finset.Ico n (n + k), (1 - E.energyBeta t) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨hnm, by omega⟩) ?_; rw [hm_eq, sub_self]
    rw [hprod0] at hle
    have htoReal0 : (Kernel.traj (E.toGame.stepKernel π) n x
        {ω | ((n + k : ℕ) : ℕ∞) < E.toGame.tauD n ω}).toReal = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    have hmeas0 : Kernel.traj (E.toGame.stepKernel π) n x
        {ω | ((n + k : ℕ) : ℕ∞) < E.toGame.tauD n ω} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).1 htoReal0 |>.resolve_right (measure_ne_top _ _)
    have htop0 : Kernel.traj (E.toGame.stepKernel π) n x {ω | E.toGame.tauD n ω = ⊤} = 0 := by
      refine measure_mono_null (fun ω (hω : E.toGame.tauD n ω = ⊤) ↦ ?_) hmeas0
      change ((n + k : ℕ) : ℕ∞) < E.toGame.tauD n ω
      rw [hω]; exact WithTop.coe_lt_top (n + k)
    have hcompl : {ω : E.toGame.Path | E.toGame.tauD n ω < ⊤} =
        (E.toGame.tauD n ⁻¹' {⊤})ᶜ := by ext ω; simp [lt_top_iff_ne_top]
    rw [hcompl, prob_compl_eq_one_iff ((E.toGame.measurable_tauD n) (MeasurableSet.singleton ⊤))]
    exact htop0

/-- Condition C implies `AssumptionA` for the three-player energy management game. -/
theorem energyConditionC_implies_assumptionA (E : EnergyGame) (hC : E.EnergyConditionC) :
    E.toGame.AssumptionA :=
  (energyConditionC_implies_assumptionATraj E hC).assumptionA

/-- **Proposition 3**: under Condition C, the nonstationary three-player energy management game
admits a Nash equilibrium in randomized Markov multipolicies. -/
theorem proposition3_exists_nashEquilibrium (E : EnergyGame) (hC : E.EnergyConditionC) :
    ∃ φStar : E.toGame.MarkovMultipolicy,
      E.toGame.IsNashEquilibrium (E.toGame.markovToMultipolicy φStar) :=
  E.toGame.exists_markov_isNashEquilibrium (energyConditionC_implies_assumptionA E hC)

end EnergyExample

/-! ### 3. Proposition 2, erratum counterexample for part (b), and repaired condition -/

section Proposition2

/-- Part (a) of Proposition 2: divergence of $\sum_n q_n^0(M_n^0)$ together with uniform positive
lower bounds on $s_1(n)$ and $s_2(n)$ implies Condition C. -/
theorem proposition2_a (E : EnergyGame)
    (h1 : ¬ Summable fun n ↦ (E.q1 n (E.M n 0)).toReal)
    (h2 : 0 < sInf (Set.range (E.energyS23 0)))
    (h3 : 0 < sInf (Set.range (E.energyS23 1))) :
    E.EnergyConditionC := by
  intro hbeta
  let c2 : ℝ := sInf (Set.range (E.energyS23 0))
  let c3 : ℝ := sInf (Set.range (E.energyS23 1))
  have hc2_bdd : BddBelow (Set.range (E.energyS23 0)) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact E.energyS23_nonneg 0 n⟩
  have hc3_bdd : BddBelow (Set.range (E.energyS23 1)) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact E.energyS23_nonneg 1 n⟩
  have hc_pos : 0 < c2 * c3 := mul_pos h2 h3
  have hbound : ∀ n, (E.q1 n (E.M n 0)).toReal ≤ (c2 * c3)⁻¹ * E.energyBeta n := fun n ↦ by
    have hq_nn : 0 ≤ (E.q1 n (E.M n 0)).toReal := ENNReal.toReal_nonneg
    have hmul : (E.q1 n (E.M n 0)).toReal * (c2 * c3) ≤ E.energyBeta n := by
      rw [EnergyGame.energyBeta_def]
      calc (E.q1 n (E.M n 0)).toReal * (c2 * c3)
          = (E.q1 n (E.M n 0)).toReal * c2 * c3 := by ring
        _ ≤ (E.q1 n (E.M n 0)).toReal * E.energyS23 0 n * E.energyS23 1 n :=
            mul_le_mul (mul_le_mul_of_nonneg_left (csInf_le hc2_bdd ⟨n, rfl⟩) hq_nn)
              (csInf_le hc3_bdd ⟨n, rfl⟩) h3.le (mul_nonneg hq_nn (E.energyS23_nonneg 0 n))
    calc (E.q1 n (E.M n 0)).toReal
        = (c2 * c3)⁻¹ * ((E.q1 n (E.M n 0)).toReal * (c2 * c3)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hc_pos.ne', mul_one]
      _ ≤ (c2 * c3)⁻¹ * E.energyBeta n := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 hc_pos.le)
  exact h1 ((hbeta.mul_left (c2 * c3)⁻¹).of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg) hbound)

/-- Special case of `(a1)`: under $M_n^0 \le M_*^0$, $q_n^0(M_n^0) \ge \delta / (n + M_n^0)$ for
$1 \le n + M_n^0$ implies $\sum_n q_n^0(M_n^0) = \infty$. -/
theorem proposition2_a1_special (E : EnergyGame) (Mstar0 : ℕ)
    (hM : ∀ n, E.M n 0 ≤ Mstar0) {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ n, 1 ≤ n + E.M n 0 → δ / ((n + E.M n 0 : ℕ) : ℝ) ≤ (E.q1 n (E.M n 0)).toReal) :
    ¬ Summable fun n ↦ (E.q1 n (E.M n 0)).toReal := by
  refine not_summable_of_eventually_ge_harmonic hδ (by positivity : (0 : ℝ) < (Mstar0 : ℝ) + 1)
    1 fun n hn ↦ ?_
  have h1 : 1 ≤ n + E.M n 0 := by omega
  have hMn : (E.M n 0 : ℝ) ≤ Mstar0 := by exact_mod_cast hM n
  have hle_den : ((n + E.M n 0 : ℕ) : ℝ) ≤ (n : ℝ) + ((Mstar0 : ℝ) + 1) := by
    push_cast; linarith
  have hpos_den : 0 < ((n + E.M n 0 : ℕ) : ℝ) := by exact_mod_cast h1
  exact (div_le_div_of_nonneg_left hδ.le hpos_den hle_den).trans (hq n h1)

/-- Special case of `(a2)`: under $M_n^{1+k} \le M_*^{1+k}$ and common laws $q^{1+k}, g^{1+k}$,
a positive infimum over the $M_*^{1+k}$ upper tail implies $\inf_n s_{1+k}(n) > 0$. -/
theorem proposition2_a2_special (E : EnergyGame) (k : Fin 2) (Mstar : ℕ)
    (hM : ∀ n, E.M n k.succ ≤ Mstar) (qCommon gCommon : PMF ℕ)
    (hq : ∀ n, E.q23 n k = qCommon) (hg : ∀ n, E.g23 n k = gCommon)
    (hinf : 0 < sInf (Set.range fun n ↦
      ∑' m : {m : ℕ // Mstar ≤ m},
        ∑ l ∈ Finset.Iic (E.M n k.succ),
          (qCommon (m.1 + l)).toReal * (gCommon l).toReal)) :
    0 < sInf (Set.range (E.energyS23 k)) := by
  let f : ℕ → ℝ := fun n ↦
    ∑' m : {m : ℕ // Mstar ≤ m},
      ∑ l ∈ Finset.Iic (E.M n k.succ), (qCommon (m.1 + l)).toReal * (gCommon l).toReal
  have hle_n : ∀ n, f n ≤ E.energyS23 k n := fun n ↦ by
    have hsum_q : Summable fun m : ℤ ↦ (E.qHat n k m).toReal := E.summable_toReal_qHat n k
    have hsum_s : Summable fun m : {m : ℤ // (E.M n k.succ : ℤ) ≤ m} ↦
        (E.qHat n k m.1).toReal := hsum_q.subtype _
    let emb : {m : ℕ // Mstar ≤ m} → {m : ℤ // (E.M n k.succ : ℤ) ≤ m} :=
      fun m ↦ ⟨(m.1 : ℤ), by have := hM n; have := m.2; omega⟩
    have hemb : Function.Injective emb := fun a b hab ↦ by
      ext; exact Int.ofNat.inj (congrArg Subtype.val hab)
    have hinj_nat : Function.Injective (fun m : {m : ℕ // Mstar ≤ m} ↦ (m.1 : ℤ)) :=
      fun a b hab ↦ by ext; exact Int.ofNat.inj hab
    have hsum_f : Summable fun m : {m : ℕ // Mstar ≤ m} ↦
        ∑ l ∈ Finset.Iic (E.M n k.succ), (qCommon (m.1 + l)).toReal * (gCommon l).toReal :=
      (hsum_q.comp_injective hinj_nat).congr fun m ↦ by
        dsimp only [Function.comp_def]; rw [E.qHat_apply_of_nonneg n k m.1, hq n, hg n]
    rw [EnergyGame.energyS23_def]
    refine hsum_f.tsum_le_tsum_of_inj emb hemb (fun _ _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_)
      hsum_s
    dsimp only [emb]; rw [E.qHat_apply_of_nonneg n k m.1, hq n, hg n]
  have hbdd_f : BddBelow (Set.range f) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact tsum_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  have hle_all : ∀ n, sInf (Set.range f) ≤ E.energyS23 k n :=
    fun n ↦ (csInf_le hbdd_f ⟨n, rfl⟩).trans (hle_n n)
  exact hinf.trans_le (le_csInf (Set.range_nonempty _) (by rintro y ⟨n, rfl⟩; exact hle_all n))

/-- Combined special case of Proposition 2(a). -/
theorem proposition2_a_special (E : EnergyGame) (Mstar : Fin 3 → ℕ)
    (hM : ∀ n l, E.M n l ≤ Mstar l) {δ : ℝ} (hδ : 0 < δ)
    (hq0 : ∀ n, 1 ≤ n + E.M n 0 → δ / ((n + E.M n 0 : ℕ) : ℝ) ≤ (E.q1 n (E.M n 0)).toReal)
    (qCommon gCommon : Fin 2 → PMF ℕ)
    (hq23 : ∀ n k, E.q23 n k = qCommon k) (hg23 : ∀ n k, E.g23 n k = gCommon k)
    (hinf : ∀ k : Fin 2, 0 < sInf (Set.range fun n ↦
      ∑' m : {m : ℕ // Mstar k.succ ≤ m},
        ∑ l ∈ Finset.Iic (E.M n k.succ),
          (qCommon k (m.1 + l)).toReal * (gCommon k l).toReal)) :
    E.EnergyConditionC :=
  proposition2_a E
    (proposition2_a1_special E (Mstar 0) (fun n ↦ hM n 0) hδ hq0)
    (proposition2_a2_special E 0 (Mstar 1) (fun n ↦ hM n 1) (qCommon 0) (gCommon 0)
      (fun n ↦ hq23 n 0) (fun n ↦ hg23 n 0) (hinf 0))
    (proposition2_a2_special E 1 (Mstar 2) (fun n ↦ hM n 2) (qCommon 1) (gCommon 1)
      (fun n ↦ hq23 n 1) (fun n ↦ hg23 n 1) (hinf 1))

/-- Special case of `(b1)`: under $M_n^0 \le M_*^0$ and common $q^0$ with $q^0(M_n^0) > 0$,
$\inf_n q_n^0(M_n^0) > 0$. -/
theorem proposition2_b1_special (E : EnergyGame) (Mstar0 : ℕ)
    (hM : ∀ n, E.M n 0 ≤ Mstar0) (qCommon : PMF ℤ) (hq : ∀ n, E.q1 n = qCommon)
    (hpos : ∀ n, 0 < (qCommon (E.M n 0 : ℤ)).toReal) :
    0 < sInf (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal) := by
  let S : Set ℝ := Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal
  have hsub : S ⊆ (fun m : ℕ ↦ (qCommon (m : ℤ)).toReal) '' (Finset.Iic Mstar0 : Set ℕ) := by
    rintro y ⟨n, rfl⟩
    exact ⟨E.M n 0, by simpa [Finset.mem_Iic] using hM n, by dsimp; rw [hq n]⟩
  have hfin : S.Finite := ((Finset.Iic Mstar0).finite_toSet.image _).subset hsub
  obtain ⟨n₀, hn₀⟩ := hfin.isClosed.csInf_mem (Set.range_nonempty _) hfin.bddBelow
  dsimp only at hn₀; rw [← hn₀, hq n₀]; exact hpos n₀

/-- Special case of `(b2)`: under $M_n^{1+k} \le M_*^{1+k}$, quadratic-harmonic lower bounds on
$q_n^{1+k}(m)$ for $1 \le n + m$, and $\delta_3 \le g_n^{1+k}(m)$ on $[0, M_n^{1+k}]$,
$\sum_n s_{1+k}(n)$ diverges. -/
theorem proposition2_b2_special (E : EnergyGame) (k : Fin 2) (Mstar : ℕ)
    (hM : ∀ n, E.M n k.succ ≤ Mstar) {δ2 δ3 : ℝ} (hδ2 : 0 < δ2) (hδ3 : 0 < δ3)
    (hq : ∀ n m, 1 ≤ n + m →
      δ2 / (((n + m : ℕ) : ℝ) * ((n + m + 1 : ℕ) : ℝ)) ≤ (E.q23 n k m).toReal)
    (hg : ∀ n m, m ≤ E.M n k.succ → δ3 ≤ (E.g23 n k m).toReal) :
    ¬ Summable (E.energyS23 k) := by
  refine not_summable_of_eventually_ge_harmonic (mul_pos hδ2 hδ3)
    (by positivity : (0 : ℝ) < (Mstar : ℝ) + 1) 1 fun n hn ↦ ?_
  have ha_pos : 0 < ((n + E.M n k.succ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + E.M n _)
  let u : ℕ → ℝ := fun j ↦ (δ2 * δ3) /
    ((((n + E.M n k.succ : ℕ) : ℝ) + j) * (((n + E.M n k.succ : ℕ) : ℝ) + j + 1))
  have hu_sum : HasSum u ((δ2 * δ3) / ((n + E.M n k.succ : ℕ) : ℝ)) := by
    have h1 := (hasSum_one_div_mul_succ ha_pos).mul_left (δ2 * δ3)
    rw [mul_one_div] at h1; exact h1.congr_fun fun j ↦ by dsimp [u]; ring
  let emb : ℕ → {m : ℤ // (E.M n k.succ : ℤ) ≤ m} :=
    fun j ↦ ⟨((E.M n k.succ + j : ℕ) : ℤ), by omega⟩
  have hemb : Function.Injective emb := fun a b hab ↦ by
    have := congrArg Subtype.val hab; dsimp only [emb] at this; omega
  have hu_le : ∀ j : ℕ, u j ≤ (E.qHat n k (emb j).1).toReal := fun j ↦ by
    dsimp only [u, emb]; rw [E.qHat_apply_of_nonneg n k (E.M n k.succ + j)]
    have hterm0 := Finset.single_le_sum (f := fun l : ℕ ↦
        (E.q23 n k (E.M n k.succ + j + l)).toReal * (E.g23 n k l).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_Iic.2 (Nat.zero_le (E.M n k.succ)))
    have hprod : (δ2 / (((n + (E.M n k.succ + j) : ℕ) : ℝ) *
          ((n + (E.M n k.succ + j) + 1 : ℕ) : ℝ))) * δ3 ≤
        (E.q23 n k (E.M n k.succ + j + 0)).toReal * (E.g23 n k 0).toReal := by
      simpa using mul_le_mul (hq n (E.M n k.succ + j) (by omega)) (hg n 0 (Nat.zero_le _))
        hδ3.le ENNReal.toReal_nonneg
    refine le_trans ?_ (hprod.trans hterm0)
    push_cast; rw [div_mul_eq_mul_div, add_assoc]
  have htsum_le : (δ2 * δ3) / ((n + E.M n k.succ : ℕ) : ℝ) ≤ E.energyS23 k n := by
    rw [← hu_sum.tsum_eq, EnergyGame.energyS23_def]
    exact hu_sum.summable.tsum_le_tsum_of_inj emb hemb (fun _ _ ↦ ENNReal.toReal_nonneg)
      hu_le ((E.summable_toReal_qHat n k).subtype _)
  have hMn : (E.M n k.succ : ℝ) ≤ Mstar := by exact_mod_cast hM n
  exact (div_le_div_of_nonneg_left (mul_pos hδ2 hδ3).le ha_pos
    (by push_cast; linarith)).trans htsum_le

/-- Repaired Proposition 2(b): uniform positive lower bound on $q_n^0(M_n^0)$ together with
divergence of the product $\sum_n s_1(n) s_2(n)$ implies Condition C. -/
theorem proposition2_b_repaired (E : EnergyGame)
    (h1 : 0 < sInf (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal))
    (h23 : ¬ Summable fun n ↦ E.energyS23 0 n * E.energyS23 1 n) :
    E.EnergyConditionC := by
  intro hbeta
  let c1 : ℝ := sInf (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal)
  have hc1_bdd : BddBelow (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hbound : ∀ n, E.energyS23 0 n * E.energyS23 1 n ≤ c1⁻¹ * E.energyBeta n := fun n ↦ by
    have hnn := mul_nonneg (E.energyS23_nonneg 0 n) (E.energyS23_nonneg 1 n)
    have hmul : c1 * (E.energyS23 0 n * E.energyS23 1 n) ≤ E.energyBeta n := by
      rw [EnergyGame.energyBeta_def, mul_assoc]
      exact mul_le_mul_of_nonneg_right (csInf_le hc1_bdd ⟨n, rfl⟩) hnn
    calc E.energyS23 0 n * E.energyS23 1 n
        = c1⁻¹ * (c1 * (E.energyS23 0 n * E.energyS23 1 n)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1.ne', one_mul]
      _ ≤ c1⁻¹ * E.energyBeta n := mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 h1.le)
  exact h23 ((hbeta.mul_left c1⁻¹).of_nonneg_of_le
    (fun n ↦ mul_nonneg (E.energyS23_nonneg 0 n) (E.energyS23_nonneg 1 n)) hbound)

/-- Repaired Proposition 2(b) when $s_1$ has positive infimum and $\sum_n s_2(n)$ diverges. -/
theorem proposition2_b_repaired_of_inf_pos_left (E : EnergyGame)
    (h1 : 0 < sInf (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal))
    (h2 : 0 < sInf (Set.range (E.energyS23 0)))
    (h3 : ¬ Summable (E.energyS23 1)) : E.EnergyConditionC := by
  refine proposition2_b_repaired E h1 fun hprod ↦ h3 ?_
  let c2 : ℝ := sInf (Set.range (E.energyS23 0))
  have hc2_bdd : BddBelow (Set.range (E.energyS23 0)) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact E.energyS23_nonneg 0 n⟩
  refine (hprod.mul_left c2⁻¹).of_nonneg_of_le (fun n ↦ E.energyS23_nonneg 1 n) fun n ↦ ?_
  have hmul := mul_le_mul_of_nonneg_right (csInf_le hc2_bdd ⟨n, rfl⟩) (E.energyS23_nonneg 1 n)
  calc E.energyS23 1 n = c2⁻¹ * (c2 * E.energyS23 1 n) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2.ne', one_mul]
    _ ≤ c2⁻¹ * (E.energyS23 0 n * E.energyS23 1 n) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 h2.le)

/-- Repaired Proposition 2(b) when $\sum_n s_1(n)$ diverges and $s_2$ has positive infimum. -/
theorem proposition2_b_repaired_of_inf_pos_right (E : EnergyGame)
    (h1 : 0 < sInf (Set.range fun n ↦ (E.q1 n (E.M n 0 : ℤ)).toReal))
    (h2 : ¬ Summable (E.energyS23 0))
    (h3 : 0 < sInf (Set.range (E.energyS23 1))) : E.EnergyConditionC := by
  refine proposition2_b_repaired E h1 fun hprod ↦ h2 ?_
  let c3 : ℝ := sInf (Set.range (E.energyS23 1))
  have hc3_bdd : BddBelow (Set.range (E.energyS23 1)) :=
    ⟨0, by rintro y ⟨n, rfl⟩; exact E.energyS23_nonneg 1 n⟩
  refine (hprod.mul_left c3⁻¹).of_nonneg_of_le (fun n ↦ E.energyS23_nonneg 0 n) fun n ↦ ?_
  have hmul : c3 * E.energyS23 0 n ≤ E.energyS23 0 n * E.energyS23 1 n := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (csInf_le hc3_bdd ⟨n, rfl⟩) (E.energyS23_nonneg 0 n)
  calc E.energyS23 0 n = c3⁻¹ * (c3 * E.energyS23 0 n) := by
        rw [← mul_assoc, inv_mul_cancel₀ h3.ne', one_mul]
    _ ≤ c3⁻¹ * (E.energyS23 0 n * E.energyS23 1 n) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.2 h3.le)

/-- Counterexample energy game refuting the unguarded implication in Proposition 2(b):
$M_n^k = 1$, $q_n^0(1) = 1/2$, $g_n^k(0) = g_n^k(1) = 1/2$, and
$q_n^k(m) = \frac{1/2}{(n+m)(n+m+1)}$ for $m \ge 1$. -/
noncomputable def prop2bCounterexampleEnergyGame : EnergyGame where
  M _ _ := 1
  avail _ k _ := match k with | ⟨0, _⟩ => {(0, 0)} | ⟨1, _⟩ => {0} | ⟨2, _⟩ => {0}
  avail_nonempty _ k _ := by fin_cases k <;> simp
  avail_sub_0 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  avail_sub_1 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  avail_sub_2 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  q1 _ := twoPointPMF (1 : ℤ) 0 (1 / 2) (by norm_num)
  q1_support _ m hm := by rcases twoPointPMF_mem_support hm with rfl | rfl <;> norm_num
  q23 n _ := tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n
  g23 _ _ := twoPointPMF (1 : ℕ) 0 (1 / 2) (by norm_num)
  g23_support _ _ m hm := by rcases twoPointPMF_mem_support hm with rfl | rfl <;> norm_num
  r _ _ _ _ := 0
  r_nonneg _ _ _ _ := le_rfl

private lemma prop2bCounterexampleEnergyGame_energyS23_le (k : Fin 2) (n : ℕ) :
    prop2bCounterexampleEnergyGame.energyS23 k n ≤ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
  let e : ℕ ≃ {m : ℤ // (prop2bCounterexampleEnergyGame.M n k.succ : ℤ) ≤ m} :=
    { toFun := fun j ↦ ⟨((j + 1 : ℕ) : ℤ), by change (1 : ℤ) ≤ _; omega⟩
      invFun := fun m ↦ m.1.toNat - 1
      left_inv := fun j ↦ by simp
      right_inv := fun m ↦ by
        ext; have hm : (1 : ℤ) ≤ m.1 := by simpa [prop2bCounterexampleEnergyGame] using m.2
        dsimp only; omega }
  rw [EnergyGame.energyS23_def, ← e.tsum_eq]
  have hterm : ∀ j : ℕ, (prop2bCounterexampleEnergyGame.qHat n k (e j).1).toReal =
      (1 / 2 : ℝ) * (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 1)).toReal +
        (1 / 2 : ℝ) * (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 2)).toReal := by
    intro j
    have hej : (e j).1 = ((j + 1 : ℕ) : ℤ) := rfl
    rw [hej, EnergyGame.qHat_apply_of_nonneg prop2bCounterexampleEnergyGame n k (j + 1)]
    change ∑ l ∈ (Finset.Iic 1 : Finset ℕ),
        ((tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 1 + l)).toReal *
          (twoPointPMF (1 : ℕ) 0 (1 / 2) (by norm_num) l).toReal) = _
    rw [show (Finset.Iic 1 : Finset ℕ) = {0, 1} from by decide, Finset.sum_pair (by decide),
      twoPointPMF_apply_right (by decide : (1 : ℕ) ≠ 0),
      twoPointPMF_apply_left (by decide : (1 : ℕ) ≠ 0)]
    norm_num; ring
  simp_rw [hterm]
  have hsum1 : HasSum (fun j : ℕ ↦
      (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 1)).toReal)
      ((1 / 2 : ℝ) / ((n : ℝ) + 1)) := by
    have h1 := (hasSum_one_div_mul_succ (by positivity : 0 < (n : ℝ) + 1)).mul_left (1 / 2 : ℝ)
    rw [mul_one_div] at h1
    exact h1.congr_fun fun j ↦ by rw [tailHarmonicPMF_apply_succ]; push_cast; ring
  have hsum2 : Summable fun j : ℕ ↦
      (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 2)).toReal :=
    (summable_nat_add_iff 1).2 hsum1.summable
  have hle2 : (∑' j : ℕ,
      (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 2)).toReal) ≤
      (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
    rw [← hsum1.tsum_eq]
    refine hsum2.tsum_le_tsum (fun j ↦ ?_) hsum1.summable
    rw [tailHarmonicPMF_apply_succ, tailHarmonicPMF_apply_succ]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_; push_cast; nlinarith
  rw [Summable.tsum_add (hsum1.summable.mul_left _) (hsum2.mul_left _),
    tsum_mul_left, tsum_mul_left, hsum1.tsum_eq]
  linarith

/-- Explicit counterexample establishing that `(b1)` and `(b2)` (even together with bounded
capacities $M_n^k = 1$ and the special-case lower bounds) do not imply Condition C. -/
theorem energyGame_prop2b_counterexample :
    (∀ n k, prop2bCounterexampleEnergyGame.M n k ≤ 1) ∧
      (0 < sInf (Set.range fun n ↦
        (prop2bCounterexampleEnergyGame.q1 n
          (prop2bCounterexampleEnergyGame.M n 0 : ℤ)).toReal)) ∧
      (∀ k : Fin 2, ∀ n m, 1 ≤ n + m →
        (1 / 2 : ℝ) / (((n + m : ℕ) : ℝ) * ((n + m + 1 : ℕ) : ℝ)) ≤
          (prop2bCounterexampleEnergyGame.q23 n k m).toReal) ∧
      (∀ k : Fin 2, ∀ n m, m ≤ prop2bCounterexampleEnergyGame.M n k.succ →
        (1 / 2 : ℝ) ≤ (prop2bCounterexampleEnergyGame.g23 n k m).toReal) ∧
      (¬ Summable (prop2bCounterexampleEnergyGame.energyS23 0) ∧
        ¬ Summable (prop2bCounterexampleEnergyGame.energyS23 1)) ∧
      ¬ prop2bCounterexampleEnergyGame.EnergyConditionC := by
  have hM : ∀ n k, prop2bCounterexampleEnergyGame.M n k ≤ 1 := fun _ _ ↦ le_rfl
  have hq1_val : ∀ n, (prop2bCounterexampleEnergyGame.q1 n
      (prop2bCounterexampleEnergyGame.M n 0 : ℤ)).toReal = 1 / 2 := fun n ↦ by
    change (twoPointPMF (1 : ℤ) 0 (1 / 2) (by norm_num) 1).toReal = 1 / 2
    simpa using twoPointPMF_apply_left (by decide : (1 : ℤ) ≠ 0) (1 / 2) (by norm_num)
  have hb1 : 0 < sInf (Set.range fun n ↦
      (prop2bCounterexampleEnergyGame.q1 n
        (prop2bCounterexampleEnergyGame.M n 0 : ℤ)).toReal) := by
    have hrange : (Set.range fun n ↦
        (prop2bCounterexampleEnergyGame.q1 n
          (prop2bCounterexampleEnergyGame.M n 0 : ℤ)).toReal) = {(1 / 2 : ℝ)} := by
      ext y; simp [hq1_val]
    rw [hrange, csInf_singleton]; norm_num
  have hq23 : ∀ k : Fin 2, ∀ n m, 1 ≤ n + m →
      (1 / 2 : ℝ) / (((n + m : ℕ) : ℝ) * ((n + m + 1 : ℕ) : ℝ)) ≤
        (prop2bCounterexampleEnergyGame.q23 n k m).toReal := by
    intro k n m hnm; cases m with
    | zero =>
      have hn : 1 ≤ n := by omega
      change _ ≤ (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n 0).toReal
      rw [tailHarmonicPMF_apply_zero]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hlhs : (1 / 2 : ℝ) / (((n + 0 : ℕ) : ℝ) * ((n + 0 + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
        have hden : (2 : ℝ) ≤ ((n + 0 : ℕ) : ℝ) * ((n + 0 + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hden]
      have hrhs : 1 / 2 ≤ 1 - (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
        have : (1 / 2 : ℝ) / ((n : ℝ) + 1) ≤ 1 / 2 := div_le_self (by norm_num) (by linarith)
        linarith
      linarith
    | succ j =>
      change _ ≤ (tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n (j + 1)).toReal
      rw [tailHarmonicPMF_apply_succ]
  have hg23 : ∀ k : Fin 2, ∀ n m, m ≤ prop2bCounterexampleEnergyGame.M n k.succ →
      (1 / 2 : ℝ) ≤ (prop2bCounterexampleEnergyGame.g23 n k m).toReal := by
    intro k n m hm
    have hm1 : m = 0 ∨ m = 1 := by change m ≤ 1 at hm; omega
    rcases hm1 with rfl | rfl
    · change (1 / 2 : ℝ) ≤ (twoPointPMF (1 : ℕ) 0 (1 / 2) (by norm_num) 0).toReal
      rw [twoPointPMF_apply_right (by decide : (1 : ℕ) ≠ 0)]; norm_num
    · change (1 / 2 : ℝ) ≤ (twoPointPMF (1 : ℕ) 0 (1 / 2) (by norm_num) 1).toReal
      rw [twoPointPMF_apply_left (by decide : (1 : ℕ) ≠ 0)]; norm_num
  have hb2 : ¬ Summable (prop2bCounterexampleEnergyGame.energyS23 0) ∧
      ¬ Summable (prop2bCounterexampleEnergyGame.energyS23 1) :=
    ⟨proposition2_b2_special prop2bCounterexampleEnergyGame 0 1 (fun n ↦ hM n 1)
      (by norm_num) (by norm_num) (hq23 0) (hg23 0),
     proposition2_b2_special prop2bCounterexampleEnergyGame 1 1 (fun n ↦ hM n 2)
      (by norm_num) (by norm_num) (hq23 1) (hg23 1)⟩
  have hnotC : ¬ prop2bCounterexampleEnergyGame.EnergyConditionC := by
    rw [EnergyGame.energyConditionC_def, not_not]
    have hpoly : Summable (polyStepSize (1 / 8 : ℝ) 1 2) :=
      (summable_polyStepSize_iff (by norm_num) (by norm_num)).2 (by norm_num)
    refine hpoly.of_nonneg_of_le (fun n ↦ prop2bCounterexampleEnergyGame.energyBeta_nonneg n)
      fun n ↦ ?_
    rw [EnergyGame.energyBeta_def, hq1_val n, polyStepSize_apply,
      show (((n : ℝ) + 1) ^ (2 : ℝ)) = ((n : ℝ) + 1) ^ (2 : ℕ) from by norm_cast]
    have hmul : prop2bCounterexampleEnergyGame.energyS23 0 n *
        prop2bCounterexampleEnergyGame.energyS23 1 n ≤
        ((1 / 2 : ℝ) / ((n : ℝ) + 1)) * ((1 / 2 : ℝ) / ((n : ℝ) + 1)) :=
      mul_le_mul (prop2bCounterexampleEnergyGame_energyS23_le 0 n)
        (prop2bCounterexampleEnergyGame_energyS23_le 1 n)
        (prop2bCounterexampleEnergyGame.energyS23_nonneg 1 n) (by positivity)
    have hle : (1 / 2 : ℝ) * prop2bCounterexampleEnergyGame.energyS23 0 n *
          prop2bCounterexampleEnergyGame.energyS23 1 n ≤
        (1 / 2 : ℝ) * (((1 / 2 : ℝ) / ((n : ℝ) + 1)) * ((1 / 2 : ℝ) / ((n : ℝ) + 1))) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmul (by norm_num)
    refine hle.trans_eq ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]; ring
  exact ⟨hM, hb1, hq23, hg23, hb2, hnotC⟩

end Proposition2

/-! ### 4. Nonstationary Condition C vs. stationary uniform minorization -/

section Remark2

/-- Uniform positive lower bound $\beta > 0$ on $\beta_n$ implies Condition C (Remark 2). -/
theorem energyConditionC_of_const_le (E : EnergyGame) {β : ℝ} (hβ : 0 < β)
    (hge : ∀ n, β ≤ E.energyBeta n) : E.EnergyConditionC := by
  intro hsum
  have hle := ge_of_tendsto hsum.tendsto_atTop_zero (Filter.Eventually.of_forall hge)
  linarith

private lemma remark2_qHat_zero_eq (E : EnergyGame) (hM : ∀ n k, E.M n k = 1)
    (hq23_0 : ∀ n, E.q23 n 0 = tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0) (n : ℕ) (m : ℤ) :
    E.qHat n 0 m =
      if 0 ≤ m then tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n m.toNat else 0 := by
  rw [EnergyGame.qHat_apply_eq_sum]; simp only [hM, hq23_0, hg23]
  rw [show (Finset.Iic 1 : Finset ℕ) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  simp

private lemma remark2_qHat_one_eq (E : EnergyGame) (hM : ∀ n k, E.M n k = 1)
    (hq23_1 : ∀ n, E.q23 n 1 = PMF.pure 1)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0) (n : ℕ) (m : ℤ) :
    E.qHat n 1 m = if m = 1 then 1 else 0 := by
  rw [EnergyGame.qHat_apply_eq_sum]; simp only [hM, hq23_1, hg23]
  rw [show (Finset.Iic 1 : Finset ℕ) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  simp only [PMF.pure_apply, Nat.cast_zero, zero_add, ite_true, one_ne_zero, ite_false,
    mul_one, mul_zero, ite_self, add_zero]
  by_cases hm : m = 1
  · subst hm; simp
  · by_cases h0 : 0 ≤ m
    · simp [hm, h0, show m.toNat ≠ 1 from by omega]
    · simp [hm, h0]

private lemma remark2_energyS23_zero_eq (E : EnergyGame) (hM : ∀ n k, E.M n k = 1)
    (hq23_0 : ∀ n, E.q23 n 0 = tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0) (n : ℕ) :
    E.energyS23 0 n = (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
  let e : ℕ ≃ {m : ℤ // (E.M n (Fin.succ 0) : ℤ) ≤ m} :=
    { toFun := fun j ↦ ⟨((j + 1 : ℕ) : ℤ), by simp only [hM]; omega⟩
      invFun := fun m ↦ m.1.toNat - 1
      left_inv := fun j ↦ by simp
      right_inv := fun m ↦ by
        ext; have hm : (1 : ℤ) ≤ m.1 := by simpa [hM] using m.2
        dsimp only; omega }
  rw [EnergyGame.energyS23_def, ← e.tsum_eq]
  have hterm : ∀ j : ℕ, (E.qHat n 0 (e j).1).toReal =
      (1 / 2 : ℝ) / ((((n : ℝ) + 1) + j) * (((n : ℝ) + 1) + j + 1)) := fun j ↦ by
    have hej : (e j).1 = ((j + 1 : ℕ) : ℤ) := rfl
    rw [hej, remark2_qHat_zero_eq E hM hq23_0 hg23,
      ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : (0 : ℤ) ≤ ((j + 1 : ℕ) : ℤ)) h)]
    simp only [Int.toNat_natCast]; rw [tailHarmonicPMF_apply_succ]; push_cast; ring
  simp_rw [hterm]
  have hsum := (hasSum_one_div_mul_succ (by positivity : 0 < (n : ℝ) + 1)).mul_left (1 / 2 : ℝ)
  rw [mul_one_div] at hsum; exact (hsum.congr_fun fun j ↦ by ring).tsum_eq

private lemma remark2_energyS23_one_eq (E : EnergyGame) (hM : ∀ n k, E.M n k = 1)
    (hq23_1 : ∀ n, E.q23 n 1 = PMF.pure 1)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0) (n : ℕ) : E.energyS23 1 n = 1 := by
  rw [EnergyGame.energyS23_def, tsum_eq_single (⟨1, by simp only [hM]; omega⟩ :
      {m : ℤ // (E.M n (Fin.succ 1) : ℤ) ≤ m})]
  · rw [remark2_qHat_one_eq E hM hq23_1 hg23]; simp
  · intro m hm; rw [remark2_qHat_one_eq E hM hq23_1 hg23]
    simp [show m.1 ≠ 1 from fun h1 ↦ hm (Subtype.ext h1)]

private lemma energyBeta_eq_of_remark2_laws (E : EnergyGame)
    (hM : ∀ n k, E.M n k = 1) (hq1 : ∀ n, E.q1 n = PMF.pure 1)
    (hq23_0 : ∀ n, E.q23 n 0 = tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n)
    (hq23_1 : ∀ n, E.q23 n 1 = PMF.pure 1)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0) (n : ℕ) :
    E.energyBeta n = (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
  rw [EnergyGame.energyBeta_def, remark2_energyS23_zero_eq E hM hq23_0 hg23,
    remark2_energyS23_one_eq E hM hq23_1 hg23, hq1 n, hM n 0]
  have hp1 : (PMF.pure (1 : ℤ) (1 : ℕ)).toReal = 1 := by simp
  rw [hp1, one_mul, mul_one]

private lemma remark2_joint_properties_aux (E : EnergyGame)
    (hM : ∀ n k, E.M n k = 1) (hq1 : ∀ n, E.q1 n = PMF.pure 1)
    (hq23_0 : ∀ n, E.q23 n 0 = tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n)
    (hq23_1 : ∀ n, E.q23 n 1 = PMF.pure 1)
    (hg23 : ∀ n k, E.g23 n k = PMF.pure 0)
    (hact0 : ∀ N, (0, 0) ∈ E.avail N 0 ⟨fun _ ↦ 1, fun _ ↦ (hM N _).ge⟩)
    (hact1 : ∀ N, 0 ∈ E.avail N 1 ⟨fun _ ↦ 1, fun _ ↦ (hM N _).ge⟩)
    (hact2 : ∀ N, 0 ∈ E.avail N 2 ⟨fun _ ↦ 1, fun _ ↦ (hM N _).ge⟩) :
    (∀ n, 0 ≤ E.energyBeta n ∧ E.energyBeta n < 1) ∧
      E.EnergyConditionC ∧ E.toGame.AssumptionATraj ∧ E.toGame.AssumptionA ∧
      Tendsto E.energyBeta atTop (𝓝 0) ∧
      (∀ b > 0, ∃ (n : ℕ) (i : E.toGame.OutsideD n)
        (a : E.toGame.JointAction n i.1), E.toGame.targetTransProb n i.1 a < b) ∧
      ∃ φStar : E.toGame.MarkovMultipolicy,
        E.toGame.IsNashEquilibrium (E.toGame.markovToMultipolicy φStar) := by
  have hbeta := energyBeta_eq_of_remark2_laws E hM hq1 hq23_0 hq23_1 hg23
  have hbounds : ∀ n, 0 ≤ E.energyBeta n ∧ E.energyBeta n < 1 := fun n ↦ by
    rw [hbeta]; exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  have hC : E.EnergyConditionC := by
    rw [EnergyGame.energyConditionC_def]
    exact not_summable_of_eventually_ge_harmonic (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1) 0 fun n _ ↦ by rw [hbeta]
  have htend : Tendsto E.energyBeta atTop (𝓝 0) := by
    rw [show E.energyBeta = fun n : ℕ ↦ (1 / 2 : ℝ) / ((n : ℝ) + 1) from funext hbeta]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hnoB : ∀ b > 0, ∃ (n : ℕ) (i : E.toGame.OutsideD n)
      (a : E.toGame.JointAction n i.1), E.toGame.targetTransProb n i.1 a < b := by
    intro b hb
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop'.1 htend) (Set.Iio b) (Iio_mem_nhds hb)
    let iS : E.toGame.S N := ⟨fun _ ↦ 1, fun _ ↦ (hM N _).ge⟩
    have hiD : iS.1 ∉ E.toGame.D := fun hmem ↦ by
      have h0 := congrFun (Set.mem_singleton_iff.1 hmem) 0; norm_num [iS] at h0
    let i : E.toGame.OutsideD N := ⟨iS, hiD⟩
    let i' : {i : Fin 3 → ℕ // ∀ l, i l ≤ E.M N l} := ⟨iS.1, iS.2⟩
    let a : E.toGame.JointAction N i.1 := fun l ↦ match l with
      | ⟨0, _⟩ => ⟨(0, 0), hact0 N⟩
      | ⟨1, _⟩ => ⟨0, hact1 N⟩
      | ⟨2, _⟩ => ⟨0, hact2 N⟩
    let a' : (l : Fin 3) → E.avail N l i' := a
    refine ⟨N, i, a, ?_⟩
    have htarget : E.toGame.targetTransProb N i.1 a = E.energyBeta N := by
      let j0 : E.toGame.S (N + 1) := ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _⟩
      have ht : E.toGame.targetTransProb N i.1 a = (E.toGame.trans N i.1 a j0).toReal := by
        rw [NonstationaryMarkovGame.targetTransProb_def, tsum_eq_single j0]
        · simp [j0]
        · intro j hj; rw [Set.indicator_of_notMem]; intro hmem; apply hj; ext l
          have h0 : j.1 = fun _ ↦ 0 := Set.mem_singleton_iff.1 hmem; simp [j0, h0]
      rw [ht, E.toGame_trans_apply N i.1 a j0, EnergyGame.energyBeta_def]
      have hf0 : (E.coordTransPMF N i' a' 0 0).toReal = (E.q1 N (E.M N 0)).toReal := by
        rw [EnergyGame.coordTransPMF_zero, hq1 N, hM N 0]
        have hp1 : (PMF.pure (1 : ℤ) (1 : ℕ)).toReal = 1 := by simp
        rw [hp1, PMF.map_apply, tsum_eq_single (1 : ℤ)]
        · have hstep : E.step0 N i'.1 (min (a' 0).1.1 (a' 1).1)
              (min (a' 0).1.2 (a' 2).1) (1 : ℤ) = 0 := by
            ext; rw [EnergyGame.step0_val]; simp [i', iS, a', a]
          simp [hstep]
        · intro m hm; simp [PMF.pure_apply, hm]
      have hf2 : (E.coordTransPMF N i' a' 2 0).toReal = E.energyS23 1 N := by
        rw [remark2_energyS23_one_eq E hM hq23_1 hg23, EnergyGame.coordTransPMF_two,
          PMF.map_apply, tsum_eq_single (1 : ℤ)]
        · rw [remark2_qHat_one_eq E hM hq23_1 hg23]
          have hstep : E.step2 N i'.1 (min (a' 0).1.2 (a' 2).1) (1 : ℤ) = 0 := by
            ext; rw [EnergyGame.step2_val]; simp [i', iS, a', a]
          simp [hstep]
        · intro m hm; rw [remark2_qHat_one_eq E hM hq23_1 hg23]; simp [hm]
      have hf1 : (E.coordTransPMF N i' a' 1 0).toReal = E.energyS23 0 N := by
        have hstep_iff : ∀ m : ℤ,
            ((0 : Fin (E.M (N + 1) 1 + 1)) =
              E.step1 N i'.1 (min (a' 0).1.1 (a' 1).1) m) ↔ (1 : ℤ) ≤ m := fun m ↦ by
          have ha0 : (a' 0).1 = (0, 0) := rfl
          have ha1 : (a' 1).1 = 0 := rfl
          have hi1 : i'.1 1 = 1 := rfl
          constructor
          · intro h
            have hval : min (E.M (N + 1) 1) ((i'.1 1 : ℤ) +
                (min (a' 0).1.1 (a' 1).1 : ℤ) - m).toNat = 0 := by
              simpa [EnergyGame.step1_val] using (congrArg Fin.val h).symm
            rw [hM (N + 1) 1, hi1, ha0, ha1, min_self] at hval; omega
          · intro hm
            ext; rw [EnergyGame.step1_val, hM (N + 1) 1, hi1, ha0, ha1, min_self]
            simp [Int.toNat_of_nonpos (by omega : (1 : ℤ) - m ≤ 0)]
        have hpmf1 : E.coordTransPMF N i' a' 1 0 =
            ∑' m : {m : ℤ // (E.M N (Fin.succ 0) : ℤ) ≤ m}, E.qHat N 0 m.1 := by
          let S0 : Set ℤ := {m : ℤ | (E.M N (Fin.succ 0) : ℤ) ≤ m}
          trans ∑' m : ℤ, S0.indicator (fun m ↦ E.qHat N 0 m) m
          · rw [EnergyGame.coordTransPMF_one, PMF.map_apply]
            refine tsum_congr fun m ↦ ?_
            have hm' : (1 : ℤ) ≤ m ↔ m ∈ S0 := by
              dsimp only [S0]; rw [Set.mem_ofPred_eq, show (Fin.succ 0 : Fin 3) = 1 from rfl,
                hM N 1]; rfl
            by_cases hm : (1 : ℤ) ≤ m
            · rw [Set.indicator_of_mem (hm'.1 hm)]; simp [(hstep_iff m).2 hm]
            · rw [Set.indicator_of_notMem (fun h ↦ hm (hm'.2 h))]
              split_ifs with hs
              · exact absurd ((hstep_iff m).1 hs) hm
              · rfl
          · exact (_root_.tsum_subtype S0 (fun m ↦ E.qHat N 0 m)).symm
        rw [hpmf1, ENNReal.tsum_toReal_eq (fun m : {m : ℤ // (E.M N (Fin.succ 0) : ℤ) ≤ m} ↦
          (E.qHat N 0).apply_ne_top m.1), EnergyGame.energyS23_def]
      change (E.coordTransPMF N i' a' 0 0).toReal *
          (E.coordTransPMF N i' a' 1 0).toReal *
          (E.coordTransPMF N i' a' 2 0).toReal = _
      rw [hf0, hf1, hf2]
    rw [htarget]; exact hN N le_rfl
  exact ⟨hbounds, hC, energyConditionC_implies_assumptionATraj E hC,
    energyConditionC_implies_assumptionA E hC, htend, hnoB,
    proposition3_exists_nashEquilibrium E hC⟩

/-- Explicit nonstationary energy game with $\beta_n = \frac{1/2}{n+1}$ satisfying Condition C
(and `AssumptionA`) while $\inf_n \inf_{i, \bm{a}} p_n(D \mid i, \bm{a}) = 0$. -/
noncomputable def remark2EnergyGame : EnergyGame where
  M _ _ := 1
  avail _ k _ := match k with | ⟨0, _⟩ => {(0, 0)} | ⟨1, _⟩ => {0} | ⟨2, _⟩ => {0}
  avail_nonempty _ k _ := by fin_cases k <;> simp
  avail_sub_0 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  avail_sub_1 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  avail_sub_2 _ _ b hb := by simp only [Finset.mem_singleton] at hb; simp [hb]
  q1 _ := PMF.pure 1
  q1_support _ m hm := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm; norm_num
  q23 n k := match k with
    | ⟨0, _⟩ => tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n
    | ⟨1, _⟩ => PMF.pure 1
  g23 _ _ := PMF.pure 0
  g23_support _ _ m hm := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm; norm_num
  r _ _ _ _ := 0
  r_nonneg _ _ _ _ := le_rfl

/-- Exact formula $\beta_n = \frac{1/2}{n+1}$ for `remark2EnergyGame`. -/
theorem remark2EnergyGame_energyBeta_eq (n : ℕ) :
    remark2EnergyGame.energyBeta n = (1 / 2 : ℝ) / ((n : ℝ) + 1) :=
  energyBeta_eq_of_remark2_laws remark2EnergyGame
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) n

/-- `remark2EnergyGame` satisfies `0 ≤ β_n < 1`, Condition C, `AssumptionATraj`, `AssumptionA`,
$\beta_n \to 0$, vanishing uniform target transition infimum, and admits a Markov Nash
equilibrium. -/
theorem remark2EnergyGame_properties :
    (∀ n, 0 ≤ remark2EnergyGame.energyBeta n ∧ remark2EnergyGame.energyBeta n < 1) ∧
      remark2EnergyGame.EnergyConditionC ∧
      remark2EnergyGame.toGame.AssumptionATraj ∧
      remark2EnergyGame.toGame.AssumptionA ∧
      Tendsto remark2EnergyGame.energyBeta atTop (𝓝 0) ∧
      (∀ b > 0, ∃ (n : ℕ) (i : remark2EnergyGame.toGame.OutsideD n)
        (a : remark2EnergyGame.toGame.JointAction n i.1),
        remark2EnergyGame.toGame.targetTransProb n i.1 a < b) ∧
      ∃ φStar : remark2EnergyGame.toGame.MarkovMultipolicy,
        remark2EnergyGame.toGame.IsNashEquilibrium
          (remark2EnergyGame.toGame.markovToMultipolicy φStar) :=
  remark2_joint_properties_aux remark2EnergyGame
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [remark2EnergyGame]) (fun _ ↦ by simp [remark2EnergyGame])
    (fun _ ↦ by simp [remark2EnergyGame])

/-- Non-degenerate positive-reward variant of `remark2EnergyGame` with capacities $M_n^k = 1$,
multi-element available action sets when storage permits, and strictly positive action-dependent
rewards $r_n^k > 0$. -/
noncomputable def remark2PosRewardEnergyGame : EnergyGame where
  M _ _ := 1
  avail _ k i := match k with
    | ⟨0, _⟩ => if i.1 0 = 0 then {(0, 0)} else {(0, 0), (1, 0), (0, 1)}
    | ⟨1, _⟩ => if i.1 1 = 0 then {0, 1} else {0}
    | ⟨2, _⟩ => if i.1 2 = 0 then {0, 1} else {0}
  avail_nonempty _ k i := by fin_cases k <;> split_ifs <;> simp
  avail_sub_0 _ i b hb := by
    dsimp only at hb; split_ifs at hb with h0
    · simp only [Finset.mem_singleton] at hb; simp [hb]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      have hi0 : i.1 0 ≤ 1 := i.2 0; rcases hb with rfl | rfl | rfl <;> omega
  avail_sub_1 _ i b hb := by
    dsimp only at hb; split_ifs at hb with h1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [h1]
    · simp only [Finset.mem_singleton] at hb; subst hb; exact Nat.zero_le _
  avail_sub_2 _ i b hb := by
    dsimp only at hb; split_ifs at hb with h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [h2]
    · simp only [Finset.mem_singleton] at hb; subst hb; exact Nat.zero_le _
  q1 _ := PMF.pure 1
  q1_support _ m hm := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm; norm_num
  q23 n k := match k with
    | ⟨0, _⟩ => tailHarmonicPMF (1 / 2) (by norm_num) (by norm_num) n
    | ⟨1, _⟩ => PMF.pure 1
  g23 _ _ := PMF.pure 0
  g23_support _ _ m hm := by
    rw [PMF.support_pure, Set.mem_singleton_iff] at hm; subst hm; norm_num
  r _ k i a := (i.1 k : ℚ) + 1 +
    match k with
    | ⟨0, _⟩ => ((a 0).1.1 : ℚ) + ((a 0).1.2 : ℚ)
    | ⟨1, _⟩ => ((a 1).1 : ℚ)
    | ⟨2, _⟩ => ((a 2).1 : ℚ)
  r_nonneg _ k _ _ := by fin_cases k <;> positivity

/-- Joint non-vacuity for Proposition 3 and Remark 2 on `remark2PosRewardEnergyGame`: capacities
equal $1$, rewards are strictly positive, action sets are nontrivial, Condition C and
`AssumptionA` hold with $\beta_n = \frac{1/2}{n+1} \to 0$, stationary uniform minorization fails,
and a Markov Nash equilibrium exists. -/
theorem remark2PosRewardEnergyGame_properties :
    (∀ n k, remark2PosRewardEnergyGame.M n k = 1) ∧
      (∀ n k i a, 0 < remark2PosRewardEnergyGame.r n k i a) ∧
      (∀ k : Fin 3, 1 < (remark2PosRewardEnergyGame.avail 0 k
        ⟨![1, 0, 0], fun l ↦ by fin_cases l <;> decide⟩).card) ∧
      (∀ n, remark2PosRewardEnergyGame.energyBeta n = (1 / 2 : ℝ) / ((n : ℝ) + 1)) ∧
      remark2PosRewardEnergyGame.EnergyConditionC ∧
      remark2PosRewardEnergyGame.toGame.AssumptionATraj ∧
      remark2PosRewardEnergyGame.toGame.AssumptionA ∧
      Tendsto remark2PosRewardEnergyGame.energyBeta atTop (𝓝 0) ∧
      (∀ b > 0, ∃ (n : ℕ) (i : remark2PosRewardEnergyGame.toGame.OutsideD n)
        (a : remark2PosRewardEnergyGame.toGame.JointAction n i.1),
        remark2PosRewardEnergyGame.toGame.targetTransProb n i.1 a < b) ∧
      ∃ φStar : remark2PosRewardEnergyGame.toGame.MarkovMultipolicy,
        remark2PosRewardEnergyGame.toGame.IsNashEquilibrium
          (remark2PosRewardEnergyGame.toGame.markovToMultipolicy φStar) := by
  have hprops := remark2_joint_properties_aux remark2PosRewardEnergyGame
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp [remark2PosRewardEnergyGame]) (fun _ ↦ by simp [remark2PosRewardEnergyGame])
    (fun _ ↦ by simp [remark2PosRewardEnergyGame])
  exact ⟨fun _ _ ↦ rfl,
    fun _ k _ _ ↦ by fin_cases k <;> dsimp only [remark2PosRewardEnergyGame] <;> positivity,
    fun k ↦ by fin_cases k <;> decide,
    energyBeta_eq_of_remark2_laws remark2PosRewardEnergyGame
      (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl),
    hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
    hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2⟩

end Remark2

end Papers.arxiv_2505_10126
