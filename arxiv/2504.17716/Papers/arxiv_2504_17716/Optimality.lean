module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bertram, "Online Metric TSP",
   arXiv:2504.17716, https://arxiv.org/abs/2504.17716. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2504_17716.Defs

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Card
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_17716.LowerBoundEngine

/-!
# Generalized $\Omega(\sqrt{n})$ Lower Bound and Optimality (Section 4)

Unconditionally proves Corollary `generalized-lb` and Theorem `known-lb` from Christian Bertram,
*Online Metric TSP* (`arXiv:2504.17716`, Section 4, `main.tex:391-425`), establishing that the
$O(\sqrt{n})$ competitive ratio of `Recursively-Fill-Most-Blocks` is optimal for both deterministic
and randomized algorithms in `[0, 1]`, in `EuclideanSpace ℝ (Fin d)` ($d \ge 1$), in general
metric spaces, and in every metric space admitting evenly spaced segments.

## Main definitions

- `HasGeneralizedSegmentProperty`: hypothesis of Corollary `generalized-lb` (`main.tex:411-415`).
- `genAdvConst`: explicit universal lower-bound constant $c_0 = \frac{7 e^{-3}}{144} > 0$.

## Main results

- `generalized_lb_expected`, `generalized_lb_competitiveRatio`,
  `generalized_lb_det_competitiveRatio`: Corollary `generalized-lb` (`main.tex:410-417`).
- `unitInterval_hasGeneralizedSegmentProperty`, `known_lb_unitInterval`,
  `known_lb_unitInterval_det`: Theorem `known-lb` on `[0, 1]` (`main.tex:397-399`).
- `euclideanSpace_hasGeneralizedSegmentProperty`, `known_lb_euclideanSpace`: optimality in
  $d$-dimensional Euclidean space (`main.tex:404-405`), serving also as an intended-domain
  non-vacuity witness for Corollary `generalized-lb`.
-/

public section

namespace Papers.arxiv_2504_17716

open MeasureTheory

/-! ### Generalized Segment Property (`main.tex:411-415`) -/

/-- The geometric hypothesis of Corollary `generalized-lb` (`main.tex:411-415`): for every
$m \in \mathbb{N}$, there exist two endpoints $a_0, a_1 \in M$ and a set $X \subseteq M$ of
$m$ points such that, letting $S = X \cup \{a_0, a_1\}$ and $\ell = \mathrm{OPT}(S)$,
- $d(x, y) \ge \ell / m$ for all distinct $x, y \in X$, and
- $d(a_0, x) + d(x, a_1) \ge \ell$ for all $x \in X$. -/
@[expose] def HasGeneralizedSegmentProperty (M : Type*) [MetricSpace M] : Prop :=
  ∀ m : ℕ, ∃ (a₀ a₁ : M) (X S : Finset M),
    X.card = m ∧
    (∀ z : M, z ∈ S ↔ z ∈ X ∨ z = a₀ ∨ z = a₁) ∧
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → optSet S / (m : ℝ) ≤ dist x y) ∧
    (∀ x ∈ X, optSet S ≤ dist a₀ x + dist x a₁)

/-- Explicit positive constant in the $\Omega(\sqrt{n})$ lower bound:
$c_0 = \frac{7 e^{-3}}{144}$. -/
noncomputable def genAdvConst : ℝ :=
  7 * Real.exp (-3) / 144

/-- `genAdvConst` is strictly positive. -/
theorem genAdvConst_pos : 0 < genAdvConst := by
  unfold genAdvConst
  positivity

/-! ### Elementary Survival-Probability & Root Bounds -/

/-- For every `m ≥ 8`, $(1 - 2 / m)^m \ge e^{-3}$. -/
private theorem one_sub_two_div_pow_ge_exp {m : ℕ} (hm : 8 ≤ m) :
    Real.exp (-3) ≤ (1 - 2 / (m : ℝ)) ^ m := by
  have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have h1p_pos : 0 < 1 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
    linarith
  have hinv : (1 - 2 / (m : ℝ))⁻¹ = 1 + 2 / ((m : ℝ) - 2) := by
    field_simp [ne_of_gt hm_pos, ne_of_gt hm2_pos]
    ring
  have hstep : (1 - 2 / (m : ℝ))⁻¹ ≤ Real.exp (2 / ((m : ℝ) - 2)) := by
    rw [hinv]
    simpa [add_comm] using Real.add_one_le_exp (2 / ((m : ℝ) - 2))
  have hpow : ((1 - 2 / (m : ℝ))⁻¹) ^ m ≤ (Real.exp (2 / ((m : ℝ) - 2))) ^ m :=
    pow_le_pow_left₀ (by positivity) hstep m
  have hexp_mul :
      (Real.exp (2 / ((m : ℝ) - 2))) ^ m = Real.exp ((m : ℝ) * (2 / ((m : ℝ) - 2))) := by
    rw [← Real.exp_nat_mul]
  have harg_le : (m : ℝ) * (2 / ((m : ℝ) - 2)) ≤ 3 := by
    rw [mul_div_assoc', div_le_iff₀ hm2_pos]
    linarith
  have hpow_le : ((1 - 2 / (m : ℝ)) ^ m)⁻¹ ≤ Real.exp 3 := by
    rw [← inv_pow]
    exact le_trans hpow (by rw [hexp_mul]; exact Real.exp_le_exp.mpr harg_le)
  rw [Real.exp_neg]
  have hpow_pos : 0 < (1 - 2 / (m : ℝ)) ^ m := pow_pos h1p_pos m
  rw [inv_le_comm₀ (Real.exp_pos 3) hpow_pos]
  exact hpow_le

/-- For `n ≥ 64`, letting `m = Nat.sqrt n`, we have `7 / 9 * Real.sqrt n ≤ m - 1`. -/
private theorem sqrt_nat_sub_one_ge {n : ℕ} (hn : 64 ≤ n) :
    (7 / 9 : ℝ) * Real.sqrt n ≤ (Nat.sqrt n : ℝ) - 1 := by
  have hm8 : 8 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hm_r : (8 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hm8
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hlt_r : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) < ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.sqrt n + 1 : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at this
    nlinarith
  have hsq : Real.sqrt n ≤ (Nat.sqrt n : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by linarith)]
    exact le_of_lt hlt_r
  linarith

/-! ### Finite Two-Endpoint Epoch Adversary for Corollary `generalized-lb` -/

/-- Support index type of the two-endpoint epoch adversary on `m` epochs:
`none` survives all `m` epochs, while `some (j, b)` stops after `j + 1` epochs (`1 ≤ j + 1 < m`)
and fills remaining cells with `a₀` (`b = false`) or `a₁` (`b = true`). -/
private abbrev GenAdvIdx (m : ℕ) := Option (Fin (m - 1) × Bool)

/-- Probability weight of each outcome in `GenAdvIdx m` with stopping probability `p`. -/
private noncomputable def genAdvWeight (m : ℕ) (p : ℝ) : GenAdvIdx m → ℝ
  | none => (1 - p) ^ (m - 1)
  | some (j, _) => (1 - p) ^ j.1 * p / 2

/-- Weights in `genAdvWeight` are nonnegative whenever `0 ≤ p ≤ 1`. -/
private theorem genAdvWeight_nonneg {m : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : GenAdvIdx m) : 0 ≤ genAdvWeight m p s := by
  cases s with
  | none => exact pow_nonneg (by linarith) _
  | some jb =>
    rcases jb with ⟨j, b⟩
    dsimp only [genAdvWeight]
    have : 0 ≤ (1 - p) ^ j.1 := pow_nonneg (by linarith) _
    positivity

/-- Weights in `genAdvWeight` sum to `1`. -/
private theorem sum_genAdvWeight (m : ℕ) (p : ℝ) :
    ∑ s : GenAdvIdx m, genAdvWeight m p s = 1 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  dsimp only [genAdvWeight]
  have hbool : ∀ j : Fin (m - 1),
      ∑ _b : Bool, (1 - p) ^ j.1 * p / 2 = (1 - p) ^ j.1 - (1 - p) ^ (j.1 + 1) := by
    intro j
    rw [Fintype.sum_bool]
    rw [pow_succ]; ring
  simp_rw [hbool]
  have htele : ∀ k : ℕ,
      (1 - p) ^ k + ∑ j : Fin k, ((1 - p) ^ j.1 - (1 - p) ^ (j.1 + 1)) = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      dsimp only [Fin.val_castSucc, Fin.val_last]
      linarith
  exact htele (m - 1)

/-- Deterministic expected-cost lower bound for any `A : FixedOnlineTSPAlg M n` against the
two-endpoint epoch adversary (`n ≥ 64`, `m = Nat.sqrt n`). -/
private theorem det_generalized_lb_avg {M : Type*} [MetricSpace M] {n : ℕ} (hn : 64 ≤ n)
    (a₀ a₁ : M) (X S : Finset M) (hXcard : X.card = Nat.sqrt n)
    (hS : ∀ z : M, z ∈ S ↔ z ∈ X ∨ z = a₀ ∨ z = a₁)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → optSet S / (Nat.sqrt n : ℝ) ≤ dist x y)
    (hend : ∀ x ∈ X, optSet S ≤ dist a₀ x + dist x a₁) :
    ∃ (seq : GenAdvIdx (Nat.sqrt n) → Fin n → M),
      (∀ s, 0 < optSeq (seq s) ∧ optSeq (seq s) ≤ optSet S) ∧
      ∀ A : FixedOnlineTSPAlg M n,
        genAdvConst * Real.sqrt n * optSet S ≤
          ∑ s : GenAdvIdx (Nat.sqrt n),
            genAdvWeight (Nat.sqrt n) (2 / (Nat.sqrt n : ℝ)) s * A.algCost (seq s) := by
  classical
  set m : ℕ := Nat.sqrt n
  have hm8 : 8 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hm_pos : 0 < m := by omega
  have hmm_le : m * m ≤ n := Nat.sqrt_le n
  set ℓ : ℝ := optSet S
  have hℓ_nn : 0 ≤ ℓ := optSet_nonneg _
  have hm_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
  have hm_rpos : (0 : ℝ) < (m : ℝ) := by linarith
  set p : ℝ := 2 / (m : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    change 2 / (m : ℝ) ≤ 1
    rw [div_le_one hm_rpos]; linarith
  let eX : Fin m ≃ X := (X.equivFin.trans (finCongr hXcard)).symm
  -- Base stream: `m` consecutive copies of `X`, padded with `a₀`
  let baseSeq : Fin n → M := fun k ↦
    if k.1 < m * m then (eX ⟨k.1 % m, Nat.mod_lt _ hm_pos⟩).1 else a₀
  -- Stopped stream after `j + 1` epochs (`1 ≤ j + 1 < m`), filled with `a₀`/`a₁`
  let seq : GenAdvIdx m → Fin n → M
    | none => baseSeq
    | some (j, b) => fun k ↦
        if k.1 < (j.1 + 1) * m then baseSeq k else if b then a₁ else a₀
  refine ⟨seq, ?_, ?_⟩
  · -- Every sequence in the support contains `X` (so `optSeq > 0`) and stays in `S`
    intro s
    have himg_sub : Finset.univ.image (seq s) ⊆ S := by
      intro y hy
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
      have hbase_mem : baseSeq k ∈ S := by
        dsimp only [baseSeq]
        split_ifs
        · exact (hS _).mpr (Or.inl (eX _).2)
        · exact (hS _).mpr (Or.inr (Or.inl rfl))
      cases s with
      | none => exact hbase_mem
      | some jb =>
        rcases jb with ⟨j, b⟩
        dsimp only [seq]
        split_ifs
        · exact hbase_mem
        · exact (hS _).mpr (Or.inr (Or.inr rfl))
        · exact (hS _).mpr (Or.inr (Or.inl rfl))
    have hopt_le : optSeq (seq s) ≤ ℓ := by
      rw [optSeq_eq_optSet_image]
      exact optSet_mono himg_sub
    have hfirst_epoch : ∀ r : Fin m, seq s ⟨r.1, by nlinarith [r.2]⟩ = (eX r).1 := by
      intro r
      have hr_mm : r.1 < m * m := by nlinarith [r.2]
      have hbase_r : baseSeq ⟨r.1, by nlinarith [r.2]⟩ = (eX r).1 := by
        dsimp only [baseSeq]
        simp only [hr_mm, ↓reduceIte]
        congr 1
        exact congrArg eX (Fin.ext (Nat.mod_eq_of_lt r.2))
      cases s with
      | none => exact hbase_r
      | some jb =>
        rcases jb with ⟨j, b⟩
        have hr_jm : r.1 < (j.1 + 1) * m := by nlinarith [r.2]
        dsimp only [seq]
        simp only [hr_jm, ↓reduceIte]
        exact hbase_r
    have hopt_pos : 0 < optSeq (seq s) := by
      let r₀ : Fin m := ⟨0, by omega⟩
      let r₁ : Fin m := ⟨1, by omega⟩
      have hne : (eX r₀).1 ≠ (eX r₁).1 := by
        intro heq
        have := eX.injective (Subtype.ext heq)
        have := congrArg Fin.val this
        dsimp [r₀, r₁] at this; omega
      have hd_pos : 0 < dist (eX r₀).1 (eX r₁).1 := dist_pos.mpr hne
      have hd_le := dist_le_optSeq (seq s) ⟨0, by nlinarith⟩ ⟨1, by nlinarith⟩
      rw [hfirst_epoch r₀, hfirst_epoch r₁] at hd_le
      linarith
    exact ⟨hopt_pos, hopt_le⟩
  · intro A
    let T : ℕ → Fin n → Option M := fun j ↦ partialArr A baseSeq (j * m)
    let Arr : ℕ → Fin n → Option M := fun i ↦ T (m - i)
    -- Backward expected remaining cost `F i` with `i` epochs remaining (`j = m - i` completed)
    let F : ℕ → ℝ := Nat.rec
      (costDiff (T m) (partialArr A baseSeq n))
      (fun k prev ↦
        if k + 1 = m then
          costDiff (T 0) (T 1) + prev
        else
          let j := m - (k + 1)
          (p / 2) * (costDiff (T j) (fillRemaining (T j) a₀) +
            costDiff (T j) (fillRemaining (T j) a₁)) +
          (1 - p) * (costDiff (T j) (T (j + 1)) + prev))
    have hF0_eq : F 0 = costDiff (T m) (partialArr A baseSeq n) := rfl
    have hF_step_eq : ∀ k : ℕ, F (k + 1) =
        if k + 1 = m then
          costDiff (T 0) (T 1) + F k
        else
          (p / 2) * (costDiff (T (m - (k + 1))) (fillRemaining (T (m - (k + 1))) a₀) +
            costDiff (T (m - (k + 1))) (fillRemaining (T (m - (k + 1))) a₁)) +
          (1 - p) * (costDiff (T (m - (k + 1))) (T (m - (k + 1) + 1)) + F k) := fun _ ↦ rfl
    -- Every `T (j + 1)` is an epoch transition from `T j` for `j < m`
    have hepoch_T : ∀ j < m, EpochTransition (T j) (T (j + 1)) X := by
      intro j hj
      have hle : j * m + X.card ≤ n := by rw [hXcard]; nlinarith
      have heq_idx : (j + 1) * m = j * m + X.card := by rw [hXcard]; ring
      dsimp only [T]
      rw [heq_idx]
      refine epochTransition_partialArr A baseSeq X (j * m) hle
        ((finCongr hXcard).trans eX) fun r ↦ ?_
      have hlt_mm : j * m + r.1 < m * m := by
        have hr : r.1 < m := hXcard ▸ r.2
        nlinarith
      dsimp only [baseSeq]
      simp only [hlt_mm, ↓reduceIte]
      have hmod : (j * m + r.1) % m = r.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hXcard ▸ r.2)]
      congr 1
      exact congrArg eX (Fin.ext hmod)
    -- Stopping costs match `fillRemaining`
    have hstop_cost : ∀ (j : Fin (m - 1)) (b : Bool),
        A.algCost (seq (some (j, b))) =
          partialCost (T (j.1 + 1)) +
            costDiff (T (j.1 + 1)) (fillRemaining (T (j.1 + 1)) (if b then a₁ else a₀)) := by
      intro j b
      rw [costDiff_eq, partialCost_fillRemaining]
      have hfin : A.finalArray (seq (some (j, b))) =
          fillRemainingArray (T (j.1 + 1)) (if b then a₁ else a₀) := by
        refine finalArray_eq_fillRemainingArray_of_prefix_eq A ?_ ?_
        · intro k hk; dsimp only [seq]; simp [hk]
        · intro k hk; dsimp only [seq]; simp [Nat.not_lt.mpr hk]
      rw [A.algCost_eq_arrayCost, hfin]; ring
    -- Base cost matches `partialCost (T m) + F 0`
    have hbase_cost : A.algCost (seq none) = partialCost (T m) + F 0 := by
      rw [hF0_eq]
      dsimp only [seq]
      rw [costDiff_eq, partialCost_partialArr_full]; ring
    -- Connect `F m` to the weighted average `∑ s, genAdvWeight m p s * A.algCost (seq s)`
    have hsum_eq_Fm :
        ∑ s : GenAdvIdx m, genAdvWeight m p s * A.algCost (seq s) = F m := by
      have htail : ∀ r ≤ m - 1,
          (1 - p) ^ (m - 1) * A.algCost (seq none) +
            (∑ j : Fin (m - 1),
              if m - 1 - r ≤ j.1 then
                (1 - p) ^ j.1 * (p / 2) *
                  (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true))))
              else 0) =
          (1 - p) ^ (m - 1 - r) * (partialCost (T (m - r)) + F r) := by
        intro r
        induction r with
        | zero =>
          intro _
          have hzero : ∀ j : Fin (m - 1), ¬(m - 1 ≤ j.1) := fun j ↦ Nat.not_le.mpr j.2
          simp only [Nat.sub_zero, hzero, ↓reduceIte, Finset.sum_const_zero, add_zero, hbase_cost]
        | succ k ih =>
          intro hk
          have hih := ih (Nat.le_of_succ_le hk)
          let j₀ : Fin (m - 1) := ⟨m - 1 - (k + 1), by omega⟩
          have hsplit_sum :
              (∑ j : Fin (m - 1),
                if m - 1 - (k + 1) ≤ j.1 then
                  (1 - p) ^ j.1 * (p / 2) *
                    (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true))))
                else 0) =
              (1 - p) ^ j₀.1 * (p / 2) *
                (A.algCost (seq (some (j₀, false))) + A.algCost (seq (some (j₀, true)))) +
              ∑ j : Fin (m - 1),
                if m - 1 - k ≤ j.1 then
                  (1 - p) ^ j.1 * (p / 2) *
                    (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true))))
                else 0 := by
            let g : Fin (m - 1) → ℝ := fun j ↦
              (1 - p) ^ j.1 * (p / 2) *
                (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true))))
            have hpt : ∀ j : Fin (m - 1),
                (if m - 1 - (k + 1) ≤ j.1 then g j else 0) =
                  (if j = j₀ then g j else 0) + (if m - 1 - k ≤ j.1 then g j else 0) := by
              intro j
              by_cases hj : j = j₀
              · subst hj
                have h1 : m - 1 - (k + 1) ≤ j₀.1 := le_rfl
                have h2 : ¬(m - 1 - k ≤ j₀.1) := by dsimp [j₀]; omega
                simp [h1, h2]
              · have hne : j.1 ≠ m - 1 - (k + 1) := fun h ↦ hj (Fin.ext h)
                have hiff : m - 1 - (k + 1) ≤ j.1 ↔ m - 1 - k ≤ j.1 := by omega
                simp [hj, hiff]
            change (∑ j : Fin (m - 1), if m - 1 - (k + 1) ≤ j.1 then g j else 0) =
              g j₀ + ∑ j : Fin (m - 1), if m - 1 - k ≤ j.1 then g j else 0
            simp_rw [hpt]
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ g]
            simp
          have hF_succ : F (k + 1) =
              (p / 2) * (costDiff (T (m - (k + 1))) (fillRemaining (T (m - (k + 1))) a₀) +
                costDiff (T (m - (k + 1))) (fillRemaining (T (m - (k + 1))) a₁)) +
              (1 - p) * (costDiff (T (m - (k + 1))) (T (m - k)) + F k) := by
            have hne : ¬(k + 1 = m) := by omega
            have hnext : m - (k + 1) + 1 = m - k := by omega
            rw [hF_step_eq]
            simp only [hne, ↓reduceIte, hnext]
          have hj0_plus1 : j₀.1 + 1 = m - (k + 1) := by dsimp [j₀]; omega
          have hpow_step : (1 - p) ^ (m - 1 - k) = (1 - p) ^ j₀.1 * (1 - p) := by
            have heq : m - 1 - k = j₀.1 + 1 := by dsimp [j₀]; omega
            rw [heq, pow_succ]
          have hs0 := hstop_cost j₀ false
          have hs1 := hstop_cost j₀ true
          simp only [Bool.false_eq_true, ↓reduceIte, hj0_plus1] at hs0 hs1
          have hcd_eq : partialCost (T (m - k)) =
              partialCost (T (m - (k + 1))) + costDiff (T (m - (k + 1))) (T (m - k)) := by
            rw [costDiff_eq]; ring
          rw [hsplit_sum]
          have hcomb : (1 - p) ^ (m - 1) * A.algCost (seq none) +
              ((1 - p) ^ j₀.1 * (p / 2) *
                  (A.algCost (seq (some (j₀, false))) + A.algCost (seq (some (j₀, true)))) +
                ∑ j : Fin (m - 1),
                  if m - 1 - k ≤ j.1 then
                    (1 - p) ^ j.1 * (p / 2) *
                      (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true))))
                  else 0) =
              (1 - p) ^ j₀.1 * (p / 2) *
                (A.algCost (seq (some (j₀, false))) + A.algCost (seq (some (j₀, true)))) +
              (1 - p) ^ (m - 1 - k) * (partialCost (T (m - k)) + F k) := by
            linarith [hih]
          rw [hcomb, hs0, hs1, hpow_step, hcd_eq, hF_succ]
          change _ = (1 - p) ^ j₀.1 * _
          ring
      have htail_full := htail (m - 1) le_rfl
      simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, pow_zero, one_mul] at htail_full
      have hsub1 : m - (m - 1) = 1 := by omega
      rw [hsub1] at htail_full
      have hFm_eq : F m = partialCost (T 1) + F (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq]
        rw [hF_step_eq]
        have hcond : (m - 1) + 1 = m := by omega
        simp only [hcond, ↓reduceIte]
        have hT0 : partialCost (T 0) = 0 := by
          dsimp only [T]; rw [Nat.zero_mul, partialArr_zero, partialCost_none]
        rw [costDiff_eq, hT0, sub_zero]
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      have hpair : ∀ j : Fin (m - 1),
          ∑ b : Bool, genAdvWeight m p (some (j, b)) * A.algCost (seq (some (j, b))) =
            (1 - p) ^ j.1 * (p / 2) *
              (A.algCost (seq (some (j, false))) + A.algCost (seq (some (j, true)))) := by
        intro j
        rw [Fintype.sum_bool]
        dsimp only [genAdvWeight]
        ring
      simp_rw [hpair]
      dsimp only [genAdvWeight]
      linarith
    -- Nonnegativity of `F i` for all `i ≤ m`
    have hF_nonneg : ∀ i ≤ m, 0 ≤ F i := by
      intro i
      induction i with
      | zero =>
        intro _
        rw [hF0_eq]
        exact costDiff_nonneg_of_obtainedFrom (obtainedFrom_partialArr A baseSeq hmm_le)
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        rw [hF_step_eq]
        split_ifs with heq
        · have hcd := costDiff_nonneg_of_obtainedFrom (hepoch_T 0 hm_pos).1
          linarith
        · have hjlt : m - (k + 1) < m := by omega
          have h1 := costDiff_nonneg_of_obtainedFrom
            (obtainedFrom_fillRemaining (T (m - (k + 1))) a₀)
          have h2 := costDiff_nonneg_of_obtainedFrom
            (obtainedFrom_fillRemaining (T (m - (k + 1))) a₁)
          have h3 := costDiff_nonneg_of_obtainedFrom (hepoch_T (m - (k + 1)) hjlt).1
          have h1p : 0 ≤ 1 - p := by linarith
          nlinarith
    -- Verify the three recurrence inequalities for `claim3_trajectory_bound`
    have htraj := claim3_trajectory_bound (n := n) (m := m) (u := m) (p := p) (Δ := ℓ)
      hp0 hp1 hℓ_nn Arr F (hF_nonneg 0 (Nat.zero_le m))
      (fun i hi1 him hlow_i hlow_prev ↦ by
        cases i with
        | zero => omega
        | succ k =>
          have hstep_ep : EpochTransition (T (m - (k + 1))) (T (m - k)) X := by
            have hnext : m - (k + 1) + 1 = m - k := by omega
            rw [← hnext]; exact hepoch_T (m - (k + 1)) (by omega)
          have hclaim1 : 3 * ℓ / 16 ≤ costDiff (T (m - (k + 1))) (T (m - k)) := by
            have hc1 := claim1_low_to_low (div_nonneg hℓ_nn (le_of_lt hm_rpos))
              hsep hstep_ep (hXcard.symm ▸ hlow_i) (hXcard.symm ▸ hlow_prev)
            rw [hXcard] at hc1
            have hsimp : 3 * (m : ℝ) * (ℓ / (m : ℝ)) / 16 = 3 * ℓ / 16 := by
              field_simp [ne_of_gt hm_rpos]
            linarith
          change (1 - p) * (3 * ℓ / 16 + F k) ≤ F (k + 1)
          rw [hF_step_eq]
          split_ifs with heq
          · have hsub1 : m - (k + 1) = 0 := by omega
            have hsub2 : m - k = 1 := by omega
            rw [hsub1, hsub2] at hclaim1
            have hcd_nn := costDiff_nonneg_of_obtainedFrom (hepoch_T 0 hm_pos).1
            have hFk_nn := hF_nonneg k (by omega)
            nlinarith
          · have hnext : m - (k + 1) + 1 = m - k := by omega
            rw [hnext]
            have h1 := costDiff_nonneg_of_obtainedFrom
              (obtainedFrom_fillRemaining (T (m - (k + 1))) a₀)
            have h2 := costDiff_nonneg_of_obtainedFrom
              (obtainedFrom_fillRemaining (T (m - (k + 1))) a₁)
            have h1p : 0 ≤ 1 - p := by linarith
            nlinarith)
      (fun i hi1 him _ _ ↦ by
        cases i with
        | zero => omega
        | succ k =>
          change (1 - p) * F k ≤ F (k + 1)
          rw [hF_step_eq]
          split_ifs with heq
          · have hcd_nn := costDiff_nonneg_of_obtainedFrom (hepoch_T 0 hm_pos).1
            have hFk_nn := hF_nonneg k (by omega)
            nlinarith
          · have hjlt : m - (k + 1) < m := by omega
            have h1 := costDiff_nonneg_of_obtainedFrom
              (obtainedFrom_fillRemaining (T (m - (k + 1))) a₀)
            have h2 := costDiff_nonneg_of_obtainedFrom
              (obtainedFrom_fillRemaining (T (m - (k + 1))) a₁)
            have h3 := costDiff_nonneg_of_obtainedFrom (hepoch_T (m - (k + 1)) hjlt).1
            have h1p : 0 ≤ 1 - p := by linarith
            nlinarith)
      (fun i hi1 him hhigh_i ↦ by
        cases i with
        | zero => omega
        | succ k =>
          have hne_m : ¬(k + 1 = m) := by
            intro heq
            have hT0 : Arr (k + 1) = fun _ ↦ none := by
              dsimp only [Arr, T]; rw [heq, Nat.sub_self, Nat.zero_mul, partialArr_zero]
            have hg1 : gapCount (Arr (k + 1)) = 1 := by rw [hT0]; exact gapCount_empty (by omega)
            rw [highGaps_iff, hg1] at hhigh_i
            push_cast at hhigh_i
            linarith
          change ℓ / 8 + (1 - p) * F k ≤ F (k + 1)
          rw [hF_step_eq]
          simp only [hne_m, ↓reduceIte]
          set j := m - (k + 1)
          have hj_pos : 0 < j := by omega
          have hj_lt : j < m := by omega
          have hocc : 0 < occupiedCount (T j) := by
            dsimp only [T]
            rw [occupiedCount_partialArr A baseSeq (by nlinarith)]
            exact Nat.mul_pos hj_pos hm_pos
          have hdist_X :
              ∀ (cell : Fin n) (y : M), T j cell = some y → ℓ ≤ dist a₀ y + dist y a₁ := by
            intro cell y hy
            obtain ⟨hlt_jm, hy_eq⟩ := (partialArr_eq_some_iff A baseSeq (j * m) cell y).mp hy
            have hlt_mm : ((A.placePerm baseSeq).symm cell).1 < m * m := by nlinarith
            have hy_mem : y ∈ X := by
              rw [← hy_eq]
              change (if ((A.placePerm baseSeq).symm cell).1 < m * m then
                (eX ⟨((A.placePerm baseSeq).symm cell).1 % m, Nat.mod_lt _ hm_pos⟩).1 else a₀) ∈ X
              simp only [hlt_mm, ↓reduceIte]
              exact (eX _).2
            exact hend y hy_mem
          have hc2 := claim2_fillRemaining_two_point hocc hdist_X
          have hgap_gt : (m : ℝ) / 8 < (gapCount (T j) : ℝ) := hhigh_i
          have hstop_ge : ℓ / 8 ≤ (p / 2) *
              (costDiff (T j) (fillRemaining (T j) a₀) +
                costDiff (T j) (fillRemaining (T j) a₁)) := by
            have hp2 : p / 2 = 1 / (m : ℝ) := by dsimp only [p]; ring
            rw [hp2]
            have h1 : ((m : ℝ) / 8) * ℓ ≤ (gapCount (T j) : ℝ) * ℓ :=
              mul_le_mul_of_nonneg_right (le_of_lt hgap_gt) hℓ_nn
            have h2 : (1 / (m : ℝ)) * (((m : ℝ) / 8) * ℓ) ≤
                (1 / (m : ℝ)) * (costDiff (T j) (fillRemaining (T j) a₀) +
                  costDiff (T j) (fillRemaining (T j) a₁)) :=
              mul_le_mul_of_nonneg_left (le_trans h1 hc2) (by positivity)
            have hcancel : (1 / (m : ℝ)) * (((m : ℝ) / 8) * ℓ) = ℓ / 8 := by
              field_simp [ne_of_gt hm_rpos]
            linarith
          have h3 := costDiff_nonneg_of_obtainedFrom (hepoch_T j hj_lt).1
          have h1p : 0 ≤ 1 - p := by linarith
          nlinarith)
    -- Apply `htraj` at `i = m` (`Arr m = T 0 = ∅ ∈ LowGaps m`)
    have hlow_m : LowGaps m (Arr m) := by
      have hT0 : Arr m = fun _ ↦ none := by
        dsimp only [Arr, T]; rw [Nat.sub_self, Nat.zero_mul, partialArr_zero]
      rw [lowGaps_iff, hT0, gapCount_empty (by omega)]
      push_cast; linarith
    have hFm_lb := (htraj m le_rfl).2 hlow_m
    have hexp_lb := one_sub_two_div_pow_ge_exp hm8
    have hsqrt_lb := sqrt_nat_sub_one_ge hn
    rw [hsum_eq_Fm]
    calc
      genAdvConst * Real.sqrt n * ℓ
        = ((7 / 9 : ℝ) * Real.sqrt n) * ℓ * Real.exp (-3) / 16 := by
            unfold genAdvConst; ring
      _ ≤ ((m : ℝ) - 1) * ℓ * Real.exp (-3) / 16 := by
            have hfac : 0 ≤ ℓ * Real.exp (-3) / 16 := by positivity
            have := mul_le_mul_of_nonneg_right hsqrt_lb hfac
            linarith
      _ ≤ ((m : ℝ) - 1) * ℓ * (1 - p) ^ m / 16 := by
            have hm1 : 0 ≤ ((m : ℝ) - 1) * ℓ := mul_nonneg (by linarith) hℓ_nn
            have := mul_le_mul_of_nonneg_left hexp_lb hm1
            linarith
      _ ≤ F m := hFm_lb

/-! ### Corollary `generalized-lb` (`main.tex:410-417`) -/

/-- Corollary `generalized-lb` (randomized worst-case sequence form, `main.tex:410-417`): in any
metric space `(M, d)` satisfying `HasGeneralizedSegmentProperty M`, for every `n ≥ 64` and every
randomized online algorithm `R` in `M`, there exists an input stream `x : Fin n → M` with
`0 < optSeq x` on which $\mathbb{E}[R(x)] \ge c_0 \sqrt{n}\,\mathrm{OPT}(x)$. -/
theorem generalized_lb_expected {M : Type*} [MetricSpace M]
    (hseg : HasGeneralizedSegmentProperty M) {n : ℕ} (hn : 64 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : RandFixedOnlineTSPAlg M Ω μ n) :
    ∃ x : Fin n → M, 0 < optSeq x ∧ genAdvConst * Real.sqrt n * optSeq x ≤ R.expectedCost x := by
  classical
  set m := Nat.sqrt n
  obtain ⟨a₀, a₁, X, S, hXcard, hS, hsep, hend⟩ := hseg m
  obtain ⟨seq, hseq_opt, hdet_lb⟩ := det_generalized_lb_avg hn a₀ a₁ X S hXcard hS hsep hend
  set p : ℝ := 2 / (m : ℝ)
  have hm8 : 8 ≤ m := Nat.le_sqrt.mpr (by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    change 2 / (m : ℝ) ≤ 1
    have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    rw [div_le_one (by linarith)]; linarith
  -- Yao's principle: integrate the deterministic lower bound over `(Ω, μ)`
  have havg_lb :
      genAdvConst * Real.sqrt n * optSet S ≤
        ∑ s : GenAdvIdx m, genAdvWeight m p s * R.expectedCost (seq s) := by
    have hint_eq :
        ∑ s : GenAdvIdx m, genAdvWeight m p s * R.expectedCost (seq s) =
          ∫ ω, (∑ s : GenAdvIdx m, genAdvWeight m p s * (R.alg ω).algCost (seq s)) ∂μ := by
      have hint_s : ∀ s ∈ (Finset.univ : Finset (GenAdvIdx m)),
          Integrable (fun ω ↦ genAdvWeight m p s * (R.alg ω).algCost (seq s)) μ :=
        fun s _ ↦ (R.integrable_cost (seq s)).const_mul _
      rw [integral_finsetSum _ hint_s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [integral_const_mul, R.expectedCost_eq]
    rw [hint_eq]
    have hconst_int :
        ∫ _ω, (genAdvConst * Real.sqrt n * optSet S) ∂μ =
          genAdvConst * Real.sqrt n * optSet S := by
      simp
    rw [← hconst_int]
    refine integral_mono (integrable_const _)
      (integrable_finsetSum _ fun s _ ↦ (R.integrable_cost (seq s)).const_mul _)
      fun ω ↦ hdet_lb (R.alg ω)
  -- Some outcome `s` in the finite support must achieve at least the weighted average
  by_contra hall
  push Not at hall
  have hstrict_all : ∀ s : GenAdvIdx m,
      R.expectedCost (seq s) < genAdvConst * Real.sqrt n * optSet S := by
    intro s
    have h1 := hall (seq s) (hseq_opt s).1
    have h2 : genAdvConst * Real.sqrt n * optSeq (seq s) ≤
        genAdvConst * Real.sqrt n * optSet S :=
      mul_le_mul_of_nonneg_left (hseq_opt s).2
        (mul_nonneg (le_of_lt genAdvConst_pos) (Real.sqrt_nonneg _))
    linarith
  have hsum_lt :
      ∑ s : GenAdvIdx m, genAdvWeight m p s * R.expectedCost (seq s) <
        ∑ s : GenAdvIdx m,
          genAdvWeight m p s * (genAdvConst * Real.sqrt n * optSet S) := by
    refine Finset.sum_lt_sum
      (fun s _ ↦ mul_le_mul_of_nonneg_left (le_of_lt (hstrict_all s))
        (genAdvWeight_nonneg hp0 hp1 s))
      ⟨none, Finset.mem_univ _, ?_⟩
    have hw_pos : 0 < genAdvWeight m p none := by
      dsimp only [genAdvWeight]
      have : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      have h1p_pos : 0 < 1 - p := by
        change 0 < 1 - 2 / (m : ℝ)
        have : 2 / (m : ℝ) ≤ 2 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) this
        linarith
      exact pow_pos h1p_pos _
    exact mul_lt_mul_of_pos_left (hstrict_all none) hw_pos
  rw [← Finset.sum_mul, sum_genAdvWeight, one_mul] at hsum_lt
  linarith

/-- Corollary `generalized-lb` (randomized competitive-ratio form, `main.tex:410-417`): every
randomized algorithm for online TSP in a metric space `(M, d)` satisfying
`HasGeneralizedSegmentProperty M` has competitive ratio $\Omega(\sqrt{n})$. -/
theorem generalized_lb_competitiveRatio {M : Type*} [MetricSpace M]
    (hseg : HasGeneralizedSegmentProperty M) :
    ∃ c > 0, ∀ (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
      (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
      (R : ∀ n, RandFixedOnlineTSPAlg M (Ω n) (μ n) n) (C : ℕ → ℝ),
      HasExpectedFixedCompetitiveRatio M Ω μ R C → ∀ (n : ℕ), 64 ≤ n → c * Real.sqrt n ≤ C n := by
  refine ⟨genAdvConst, genAdvConst_pos, fun Ω _ μ _ R C hCR n hn ↦ ?_⟩
  obtain ⟨x, hopt_pos, hlb⟩ := generalized_lb_expected hseg hn (R n)
  have hub := hCR n x
  have hmul : genAdvConst * Real.sqrt n * optSeq x ≤ C n * optSeq x := le_trans hlb hub
  exact le_of_mul_le_mul_right hmul hopt_pos

/-- Corollary `generalized-lb` (deterministic competitive-ratio form, `main.tex:410-417`). -/
theorem generalized_lb_det_competitiveRatio {M : Type*} [MetricSpace M]
    (hseg : HasGeneralizedSegmentProperty M) :
    ∃ c > 0, ∀ (alg : ∀ n, FixedOnlineTSPAlg M n) (C : ℕ → ℝ),
      HasFixedCompetitiveRatio M alg C → ∀ (n : ℕ), 64 ≤ n → c * Real.sqrt n ≤ C n := by
  refine ⟨genAdvConst, genAdvConst_pos, fun alg C hCR n hn ↦ ?_⟩
  obtain ⟨x, hopt_pos, hlb⟩ := generalized_lb_expected hseg hn (alg n).toRand
  rw [FixedOnlineTSPAlg.expectedCost_toRand] at hlb
  have hub := hCR n x
  exact le_of_mul_le_mul_right (le_trans hlb hub) hopt_pos

/-! ### Theorem `known-lb` on `[0, 1]` and Euclidean Witness (`main.tex:397-405`) -/

/-- Auxiliary telescoping walk-cost formula on a monotone sequence in `ℝ`. -/
private theorem listWalkCost_monotone_real (L : List ℝ) (hsort : L.Pairwise (· ≤ ·)) :
    ∀ a b, L.head? = some a → L.getLast? = some b → listWalkCost L = b - a := by
  induction L with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro a b hhead hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      simp [listWalkCost_singleton]
    | cons y ys =>
      have hxy : x ≤ y := (List.pairwise_cons.mp hsort).1 y List.mem_cons_self
      have hsort' : (y :: ys).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
      have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
      have ih' := ih hsort' y b rfl hlast'
      change dist x y + listWalkCost (y :: ys) = b - x
      rw [ih', Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring

/-- The Euclidean unit interval `[0, 1]` satisfies `HasGeneralizedSegmentProperty`. -/
theorem unitInterval_hasGeneralizedSegmentProperty :
    HasGeneralizedSegmentProperty (Set.Icc (0 : ℝ) 1) := by
  classical
  intro m
  let a₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, by norm_num⟩
  let a₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, le_rfl⟩
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨a₀, a₁, ∅, {a₀, a₁}, rfl, fun z ↦ by simp,
      fun _ h ↦ False.elim (Finset.notMem_empty _ h),
      fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    let pt : Fin m → Set.Icc (0 : ℝ) 1 := fun k ↦
      ⟨(k.1 : ℝ) / (m : ℝ), by positivity, by
        rw [div_le_one hm_rpos]; exact_mod_cast Nat.le_of_lt k.2⟩
    have hpt_inj : Function.Injective pt := by
      intro k₁ k₂ heq
      have hv : (k₁.1 : ℝ) / (m : ℝ) = (k₂.1 : ℝ) / (m : ℝ) := congrArg Subtype.val heq
      have hmul : (k₁.1 : ℝ) = (k₂.1 : ℝ) := (div_left_inj₀ (ne_of_gt hm_rpos)).mp hv
      exact Fin.ext (by exact_mod_cast hmul)
    let X : Finset (Set.Icc (0 : ℝ) 1) := Finset.univ.image pt
    have hXcard : X.card = m := by
      rw [Finset.card_image_of_injective _ hpt_inj]; simp
    -- Compute `optSet (X ∪ {a₀, a₁}) = 1`
    have hopt_eq : optSet (X ∪ {a₀, a₁}) = 1 := by
      have hge : 1 ≤ optSet (X ∪ {a₀, a₁}) := by
        have h0 : a₀ ∈ X ∪ {a₀, a₁} := Finset.mem_union_right _ (by simp)
        have h1 : a₁ ∈ X ∪ {a₀, a₁} := Finset.mem_union_right _ (by simp)
        have hd := dist_le_optSet h0 h1
        have hd1 : dist a₀ a₁ = 1 := by
          change dist (0 : ℝ) (1 : ℝ) = 1
          rw [Real.dist_eq]; norm_num
        linarith
      have hle : optSet (X ∪ {a₀, a₁}) ≤ 1 := by
        let L : List (Set.Icc (0 : ℝ) 1) := List.ofFn pt ++ [a₁]
        have hcov : ∀ z ∈ X ∪ {a₀, a₁}, z ∈ L := by
          intro z hz
          rw [Finset.mem_union] at hz
          rcases hz with hzX | hz01
          · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzX
            exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz01
            rcases hz01 with rfl | rfl
            · have ha0 : a₀ = pt ⟨0, hm_pos⟩ := Subtype.ext (by simp [a₀, pt])
              rw [ha0]
              exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0, hm_pos⟩, rfl⟩)
            · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hcost_eq : listWalkCost L = listWalkCost (L.map Subtype.val) := by
          have hgen : ∀ M' : List (Set.Icc (0 : ℝ) 1),
              listWalkCost M' = listWalkCost (M'.map Subtype.val) := by
            intro M'
            induction M' with
            | nil => rfl
            | cons u us ih' =>
              cases us with
              | nil => rfl
              | cons v vs =>
                simp only [List.map_cons, listWalkCost_cons_cons]
                rw [ih']
                rfl
          exact hgen L
        have hsort : (L.map Subtype.val).Pairwise (· ≤ ·) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [L, List.map_append, List.map_ofFn, List.map_cons, List.map_nil,
            List.length_append, List.length_ofFn, List.length_singleton] at hi hj ⊢
          by_cases hjm : j < m
          · have him : i < m := Nat.lt_trans hij hjm
            rw [List.getElem_append_left (by simp [him]), List.getElem_append_left (by simp [hjm])]
            simp only [List.getElem_ofFn, Function.comp_apply, pt]
            exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_of_lt hij) (le_of_lt hm_rpos)
          · have hjeq : j = m := by omega
            have him : i < m := by omega
            rw [List.getElem_append_left (by simp [him]),
                List.getElem_append_right (by simp [hjeq])]
            simp only [List.getElem_ofFn, Function.comp_apply, pt, hjeq, List.length_ofFn,
              Nat.sub_self, List.getElem_cons_zero, a₁]
            rw [div_le_one hm_rpos]; exact_mod_cast Nat.le_of_lt him
        have hhead : (L.map Subtype.val).head? = some (0 : ℝ) := by
          have hne : (List.ofFn pt).length = m := List.length_ofFn
          cases hL : List.ofFn pt with
          | nil => rw [hL] at hne; simp at hne; omega
          | cons u us =>
            have hu : u = pt ⟨0, hm_pos⟩ := by
              have h0 : (List.ofFn pt)[0]'(by rw [List.length_ofFn]; exact hm_pos) =
                  pt ⟨0, hm_pos⟩ := List.getElem_ofFn _
              simpa [hL] using h0
            simp [L, hL, hu, pt]
        have hlast : (L.map Subtype.val).getLast? = some (1 : ℝ) := by
          simp [L, a₁]
        have hwalk : listWalkCost L = 1 := by
          rw [hcost_eq, listWalkCost_monotone_real _ hsort 0 1 hhead hlast]
          ring
        have hopt_le_L := optSet_le_listWalkCost (X ∪ {a₀, a₁}) L hcov
        linarith
      linarith
    refine ⟨a₀, a₁, X, X ∪ {a₀, a₁}, hXcard, fun z ↦ by simp; tauto, ?_, ?_⟩
    · intro x hx y hy hne
      obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp hy
      have hk_ne : k₁.1 ≠ k₂.1 := fun h ↦ hne (congrArg pt (Fin.ext h))
      rw [hopt_eq]
      change 1 / (m : ℝ) ≤ dist ((k₁.1 : ℝ) / (m : ℝ)) ((k₂.1 : ℝ) / (m : ℝ))
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hm_rpos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hm_rpos)
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have h1 : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    · intro x _
      rw [hopt_eq]
      change 1 ≤ dist (0 : ℝ) x.1 + dist x.1 (1 : ℝ)
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [x.2.1]),
          abs_of_nonpos (by linarith [x.2.2])]
      ring_nf; exact le_rfl

/-- Theorem `known-lb` (`main.tex:397-399`, Theorem 1 in [online-tsp]): the randomized competitive
ratio of online TSP in the Euclidean unit interval `[0, 1]` is $\Omega(\sqrt{n})$. -/
theorem known_lb_unitInterval :
    ∃ c > 0, ∀ (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
      (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
      (R : ∀ n, RandFixedOnlineTSPAlg (Set.Icc (0 : ℝ) 1) (Ω n) (μ n) n) (C : ℕ → ℝ),
      HasExpectedFixedCompetitiveRatio (Set.Icc (0 : ℝ) 1) Ω μ R C →
        ∀ (n : ℕ), 64 ≤ n → c * Real.sqrt n ≤ C n :=
  generalized_lb_competitiveRatio unitInterval_hasGeneralizedSegmentProperty

/-- Theorem `known-lb` (deterministic form on `[0, 1]`, `main.tex:397-399`). -/
theorem known_lb_unitInterval_det :
    ∃ c > 0, ∀ (alg : ∀ n, FixedOnlineTSPAlg (Set.Icc (0 : ℝ) 1) n) (C : ℕ → ℝ),
      HasFixedCompetitiveRatio (Set.Icc (0 : ℝ) 1) alg C →
        ∀ (n : ℕ), 64 ≤ n → c * Real.sqrt n ≤ C n :=
  generalized_lb_det_competitiveRatio unitInterval_hasGeneralizedSegmentProperty

/-- For every positive dimension `d ≥ 1`, `EuclideanSpace ℝ (Fin d)` satisfies
`HasGeneralizedSegmentProperty` (intended-domain non-vacuity witness for Corollary
`generalized-lb` and optimality of Corollary `sqrt-n-alg-euclidean`, `main.tex:404-405`). -/
theorem euclideanSpace_hasGeneralizedSegmentProperty {d : ℕ} (hd : 0 < d) :
    HasGeneralizedSegmentProperty (EuclideanSpace ℝ (Fin d)) := by
  classical
  let e0 : Fin d := ⟨0, hd⟩
  let emb : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ WithLp.toLp 2 (fun i : Fin d ↦ if i = e0 then t.1 else 0)
  have hemb_dist : ∀ u v : Set.Icc (0 : ℝ) 1, dist (emb u) (emb v) = dist u v := by
    intro u v
    rw [EuclideanSpace.dist_eq]
    have hsum :
        ∑ i : Fin d, dist (emb u i) (emb v i) ^ 2 = dist u.1 v.1 ^ 2 := by
      have hpt : ∀ i : Fin d,
          dist (emb u i) (emb v i) ^ 2 = if i = e0 then dist u.1 v.1 ^ 2 else 0 := by
        intro i
        dsimp only [emb]
        by_cases h : i = e0
        · subst h; simp
        · simp [h]
      simp_rw [hpt]
      simp
    rw [hsum, Real.sqrt_sq dist_nonneg]
    rfl
  have hemb_inj : Function.Injective emb := fun u v h ↦ by
    have hd0 : dist u v = 0 := by rw [← hemb_dist u v, h, dist_self]
    exact dist_eq_zero.mp hd0
  intro m
  obtain ⟨a₀, a₁, X, S, hXcard, hS, hsep, hend⟩ := unitInterval_hasGeneralizedSegmentProperty m
  have hopt_img : optSet (S.image emb) = optSet S := by
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let eImg : Fin S.card ≃ (S.image emb) :=
      eS.trans (Equiv.ofBijective (fun u ↦ ⟨emb u.1, Finset.mem_image_of_mem emb u.2⟩)
        ⟨fun u v h ↦ Subtype.ext (hemb_inj (congrArg Subtype.val h)),
         fun z ↦ by
           obtain ⟨u, hu, hzu⟩ := Finset.mem_image.mp z.2
           exact ⟨⟨u, hu⟩, Subtype.ext hzu⟩⟩)
    have hcard_img : (S.image emb).card = S.card :=
      Finset.card_image_of_injective S hemb_inj
    rw [optSet_eq_optSeq_of_equiv S eS,
        optSet_eq_optSeq_of_equiv (S.image emb) ((finCongr hcard_img).trans eImg)]
    have hcast : ∀ {k : ℕ} (hk : k = S.card),
        optSeq (fun i : Fin k ↦ (((finCongr hk).trans eImg) i).1) =
          optSeq (fun i : Fin S.card ↦ (eImg i).1) := by
      intro k hk; subst hk; rfl
    rw [hcast hcard_img]
    exact optSeq_congr_dist fun i j ↦ hemb_dist (eS i).1 (eS j).1
  refine ⟨emb a₀, emb a₁, X.image emb, S.image emb,
    by rw [Finset.card_image_of_injective _ hemb_inj, hXcard], ?_, ?_, ?_⟩
  · intro z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rcases (hS u).mp hu with huX | rfl | rfl
      · exact Or.inl ⟨u, huX, rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (⟨u, huX, rfl⟩ | rfl | rfl)
      · exact ⟨u, (hS u).mpr (Or.inl huX), rfl⟩
      · exact ⟨a₀, (hS a₀).mpr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨a₁, (hS a₁).mpr (Or.inr (Or.inr rfl)), rfl⟩
  · intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rw [hopt_img, hemb_dist]
    exact hsep u hu v hv (fun h ↦ hne (congrArg emb h))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    rw [hopt_img, hemb_dist, hemb_dist]
    exact hend u hu

/-- Optimality of Corollary `sqrt-n-alg-euclidean` (`main.tex:404-405`): for every dimension
$d \ge 1$, the randomized competitive ratio of online TSP in $d$-dimensional Euclidean space is
$\Omega(\sqrt{n})$. -/
theorem known_lb_euclideanSpace {d : ℕ} (hd : 0 < d) :
    ∃ c > 0, ∀ (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
      (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
      (R : ∀ n, RandFixedOnlineTSPAlg (EuclideanSpace ℝ (Fin d)) (Ω n) (μ n) n) (C : ℕ → ℝ),
      HasExpectedFixedCompetitiveRatio (EuclideanSpace ℝ (Fin d)) Ω μ R C →
        ∀ (n : ℕ), 64 ≤ n → c * Real.sqrt n ≤ C n :=
  generalized_lb_competitiveRatio (euclideanSpace_hasGeneralizedSegmentProperty hd)

end Papers.arxiv_2504_17716
