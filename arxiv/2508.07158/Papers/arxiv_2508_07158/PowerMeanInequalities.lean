module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shankhadeep Mondal, Deguang Han, R. N.
   Mohapatra, "Designing optimal dual frames for $\ell^p-$average error optimization",
   arXiv:2508.07158, https://arxiv.org/abs/2508.07158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Mean and Auxiliary Inequalities for $\ell^p$-Average Erasure Error

This module formalizes the real and complex analytic inequalities used throughout Sections 2–5
of Shankhadeep Mondal, Deguang Han, and R. N. Mohapatra,
*Designing optimal dual frames for $\ell^p$-average error optimization*, `arXiv:2508.07158`
(`Arxiv_lp_average.tex`), under standard Lean axioms:

- **Bernoulli-type real power inequalities**: strict and non-strict
  comparisons between $a^m - 1$ and $m(a - 1)$ for $a > 0$, together with the boundary
  counterexamples at $m \in \{0, 1\}$.
- **Weighted power-mean inequalities and equality characterization**:
  upper and lower bounds for $\left(\sum_i q_i a_i^m\right) / \sum_i q_i$ relative to
  $\left(\left(\sum_i q_i a_i\right) / \sum_i q_i\right)^m$ for positive weights $q_i > 0$
  and positive inputs $a_i > 0$, equality iff all $a_i$ coincide when $m \notin \{0, 1\}$, and
  the boundary counterexamples at $m \in \{0, 1\}$.
- **Unweighted power-mean and scalar-sum rigidity**: nonnegative $L^p$-mean lower bound and
  equality characterization (including zeros), plus norm-versus-real-part rigidity in `RCLike 𝕜`.
- **Perturbed squared-norm rigidity**: equality rigidity for
  $\sum_i ((L'_i)^2 + \alpha_i)^{p/2} \le |\iota| L^p$ with $L'_i \ge L > 0$ and
  $\sum_i \alpha_i = 0$ for $p > 2$, along with a counterexample at $p = 2$.
- **Zero-sum constant-modulus rigidity**: a counterexample on `Fin 3`
  showing that $\sum_i a_i = 0$ and $|c + a_i| = |c + a_j|$ alone do not force $a_i = 0$,
  together with sharp repaired formulations under $0 \le c + a_i$, $|c + a_i| \le c$, or
  $|\iota| \le 2$.
-/

@[expose] public section

namespace Papers.arxiv_2508_07158

open Finset

/-! ### Bernoulli-Type Power Inequalities -/

private lemma rpow_ne_one_of_pos_ne_one_ne_zero {a m : ℝ}
    (ha : 0 < a) (ha1 : a ≠ 1) (hm : m ≠ 0) : a ^ m ≠ 1 := by
  intro h
  have hlog := congrArg Real.log h
  rw [Real.log_rpow ha, Real.log_one] at hlog
  rcases mul_eq_zero.mp hlog with hm0 | hloga
  · exact hm hm0
  · rcases Real.log_eq_zero.mp hloga with rfl | rfl | hneg
    · exact absurd ha (by norm_num)
    · exact ha1 rfl
    · linarith

/-- Strict Bernoulli-type inequality for exponents in `(0, 1)`: for `0 < a`, `a ≠ 1`, and
`0 < m < 1`, we have `a ^ m - 1 < m * (a - 1)`. -/
theorem rpow_sub_one_lt_mul {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : 0 < m ∧ m < 1) :
    a ^ m - 1 < m * (a - 1) := by
  obtain ⟨hm0, hm1⟩ := hm
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  set u : ℝ := m * a + (1 - m)
  have hu : 0 < u := by positivity
  have hau : a / u ≠ 1 := by
    intro h
    have h1 : a = u := (div_eq_one_iff_eq hu.ne').mp h
    have : (1 - m) * (a - 1) = 0 := by dsimp [u] at h1; linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · exact ha1 (sub_eq_zero.mp h2)
  have h1u : 1 / u ≠ 1 := by
    intro h
    have h1 : 1 = u := (div_eq_one_iff_eq hu.ne').mp h
    have : m * (a - 1) = 0 := by dsimp [u] at h1; linarith
    rcases mul_eq_zero.mp this with h2 | h2
    · linarith
    · exact ha1 (sub_eq_zero.mp h2)
  have hexp1 : a / u < Real.exp (a / u - 1) := by
    simpa [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr hau)
  have hexp2 : 1 / u < Real.exp (1 / u - 1) := by
    simpa [sub_add_cancel] using Real.add_one_lt_exp (sub_ne_zero.mpr h1u)
  have hr1 : (a / u) ^ m < (Real.exp (a / u - 1)) ^ m :=
    Real.rpow_lt_rpow (by positivity) hexp1 hm0
  have hr2 : (1 / u) ^ (1 - m) < (Real.exp (1 / u - 1)) ^ (1 - m) :=
    Real.rpow_lt_rpow (by positivity) hexp2 h1m
  have hprod : (a / u) ^ m * (1 / u) ^ (1 - m) <
      (Real.exp (a / u - 1)) ^ m * (Real.exp (1 / u - 1)) ^ (1 - m) :=
    mul_lt_mul'' hr1 hr2 (by positivity) (by positivity)
  have hlhs : (a / u) ^ m * (1 / u) ^ (1 - m) = a ^ m / u := by
    rw [Real.div_rpow ha.le hu.le, Real.div_rpow zero_le_one hu.le, Real.one_rpow,
      div_mul_div_comm, mul_one, ← Real.rpow_add hu, add_sub_cancel, Real.rpow_one]
  have hrhs : (Real.exp (a / u - 1)) ^ m * (Real.exp (1 / u - 1)) ^ (1 - m) = 1 := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    have harg : (a / u - 1) * m + (1 / u - 1) * (1 - m) = 0 := by
      have hu_ne : u ≠ 0 := hu.ne'
      field_simp
      dsimp [u]
      ring
    rw [harg, Real.exp_zero]
  rw [hlhs, hrhs, div_lt_one hu] at hprod
  dsimp [u] at hprod
  linarith

/-- Strict Bernoulli-type inequality for exponents outside `[0, 1]`: for `0 < a`, `a ≠ 1`, and
`m < 0 ∨ 1 < m`, we have `m * (a - 1) < a ^ m - 1`. -/
theorem rpow_sub_one_gt_mul {a m : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hm : m < 0 ∨ 1 < m) :
    m * (a - 1) < a ^ m - 1 := by
  rcases hm with hm0 | hm1
  · have h1m : 0 < 1 - m := by linarith
    have hw : 0 < 1 / (1 - m) ∧ 1 / (1 - m) < 1 := by
      refine ⟨one_div_pos.mpr h1m, ?_⟩
      rw [div_lt_one h1m]
      linarith
    have hbase_pos : 0 < a ^ (m - 1) := Real.rpow_pos_of_pos ha _
    have hbase_ne : a ^ (m - 1) ≠ 1 :=
      rpow_ne_one_of_pos_ne_one_ne_zero ha ha1 (by linarith)
    have hlt := rpow_sub_one_lt_mul hbase_pos hbase_ne hw
    have hrpow : (a ^ (m - 1)) ^ (1 / (1 - m)) = a⁻¹ := by
      rw [← Real.rpow_mul ha.le]
      have hexp : (m - 1) * (1 / (1 - m)) = -1 := by
        have : 1 - m ≠ 0 := h1m.ne'
        field_simp
        ring
      rw [hexp, Real.rpow_neg_one]
    have hsub : a ^ (m - 1) = a ^ m * a⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg_one]
    rw [hrpow, hsub] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (mul_pos ha h1m)
    have hne1 : 1 - m ≠ 0 := h1m.ne'
    have hne2 : a ≠ 0 := ha.ne'
    have hleft : a * (1 - m) * (a⁻¹ - 1) = (1 - m) * (1 - a) := by
      field_simp
    have hright : a * (1 - m) * (1 / (1 - m) * (a ^ m * a⁻¹ - 1)) = a ^ m - a := by
      field_simp
    rw [hleft, hright] at hmul
    linarith
  · have hm0 : 0 < m := by linarith
    have hw : 0 < m⁻¹ ∧ m⁻¹ < 1 := ⟨inv_pos.mpr hm0, inv_lt_one_of_one_lt₀ hm1⟩
    have hbase_pos : 0 < a ^ m := Real.rpow_pos_of_pos ha m
    have hbase_ne : a ^ m ≠ 1 :=
      rpow_ne_one_of_pos_ne_one_ne_zero ha ha1 hm0.ne'
    have hlt := rpow_sub_one_lt_mul hbase_pos hbase_ne hw
    rw [← Real.rpow_mul ha.le, mul_inv_cancel₀ hm0.ne', Real.rpow_one] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hm0
    have hright : m * (m⁻¹ * (a ^ m - 1)) = a ^ m - 1 := by
      rw [← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
    rw [hright] at hmul
    exact hmul

/-- Specialization of `rpow_sub_one_gt_mul` to rational exponents `m : ℚ`. -/
theorem rpow_rat_sub_one_gt_mul {a : ℝ} {m : ℚ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : m < 0 ∨ 1 < m) : (m : ℝ) * (a - 1) < a ^ (m : ℝ) - 1 := by
  refine rpow_sub_one_gt_mul ha ha1 ?_
  rcases hm with hm0 | hm1
  · exact Or.inl (by exact_mod_cast hm0)
  · exact Or.inr (by exact_mod_cast hm1)

/-- Specialization of `rpow_sub_one_lt_mul` to rational exponents `m : ℚ`. -/
theorem rpow_rat_sub_one_lt_mul {a : ℝ} {m : ℚ} (ha : 0 < a) (ha1 : a ≠ 1)
    (hm : 0 < m ∧ m < 1) : a ^ (m : ℝ) - 1 < (m : ℝ) * (a - 1) :=
  rpow_sub_one_lt_mul ha ha1 ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩

/-- Non-strict Bernoulli-type inequality for `m ≤ 0 ∨ 1 ≤ m` and `0 < a`. -/
theorem rpow_sub_one_ge_mul {a m : ℝ} (ha : 0 < a) (hm : m ≤ 0 ∨ 1 ≤ m) :
    m * (a - 1) ≤ a ^ m - 1 := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simp
  rcases hm with hm0 | hm1
  · rcases lt_or_eq_of_le hm0 with hlt | rfl
    · exact le_of_lt (rpow_sub_one_gt_mul ha ha1 (Or.inl hlt))
    · simp
  · rcases lt_or_eq_of_le hm1 with hgt | rfl
    · exact le_of_lt (rpow_sub_one_gt_mul ha ha1 (Or.inr hgt))
    · simp

/-- Non-strict Bernoulli-type inequality for `0 ≤ m ∧ m ≤ 1` and `0 < a`. -/
theorem rpow_sub_one_le_mul {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m ∧ m ≤ 1) :
    a ^ m - 1 ≤ m * (a - 1) := by
  rcases eq_or_ne a 1 with rfl | ha1
  · simp
  obtain ⟨hm0, hm1⟩ := hm
  rcases lt_or_eq_of_le hm0 with h0 | rfl
  · rcases lt_or_eq_of_le hm1 with h1 | rfl
    · exact le_of_lt (rpow_sub_one_lt_mul ha ha1 ⟨h0, h1⟩)
    · simp
  · simp

/-- Endpoint counterexample showing that strict inequality `m * (a - 1) < a ^ m - 1` fails at
`m = 0` and `m = 1` (both outside the open interval `(0, 1)`). -/
theorem not_rpow_sub_one_gt_mul_at_zero_one :
    (¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧ ¬ ((0 : ℝ) * (2 - 1) < (2 : ℝ) ^ (0 : ℝ) - 1)) ∧
    (¬ (0 < (1 : ℝ) ∧ (1 : ℝ) < 1) ∧ ¬ ((1 : ℝ) * (2 - 1) < (2 : ℝ) ^ (1 : ℝ) - 1)) := by
  norm_num

/-! ### Weighted Power-Mean Inequalities -/

private lemma weighted_mean_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) :
    0 < ∑ i, q i ∧ 0 < (∑ i, q i * a i) / ∑ i, q i := by
  have hQ : 0 < ∑ i, q i := Finset.sum_pos (fun i _ => hq i) Finset.univ_nonempty
  have hnum : 0 < ∑ i, q i * a i :=
    Finset.sum_pos (fun i _ => mul_pos (hq i) (ha i)) Finset.univ_nonempty
  exact ⟨hQ, div_pos hnum hQ⟩

private lemma weighted_rpow_mean_diff {ι : Type*} [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i) (m : ℝ) :
    let Q := ∑ i, q i
    let μ := (∑ i, q i * a i) / Q
    ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) =
      (∑ i, q i * (a i) ^ m) / μ ^ m - Q := by
  intro Q μ
  obtain ⟨hQ, hμ⟩ := weighted_mean_pos ha hq
  have hμQ : μ * Q = ∑ i, q i * a i := div_mul_cancel₀ _ hQ.ne'
  have h1 : ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) =
      (∑ i, q i * (a i / μ) ^ m) - Q - m * ((∑ i, q i * (a i / μ)) - Q) := by
    have hsplit : ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) =
        (∑ i, q i * (a i / μ) ^ m) - (∑ i, q i) - ∑ i, q i * (m * (a i / μ - 1)) := by
      simp only [mul_sub, mul_one, sum_sub_distrib]
    have hlin : ∑ i, q i * (m * (a i / μ - 1)) = m * ((∑ i, q i * (a i / μ)) - Q) := by
      calc ∑ i, q i * (m * (a i / μ - 1))
          = ∑ i, m * (q i * (a i / μ) - q i) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = m * ∑ i, (q i * (a i / μ) - q i) := by rw [← Finset.mul_sum]
        _ = m * ((∑ i, q i * (a i / μ)) - Q) := by rw [Finset.sum_sub_distrib]
    rw [hsplit, hlin]
  have h2 : ∑ i, q i * (a i / μ) ^ m = (∑ i, q i * (a i) ^ m) / μ ^ m := by
    calc ∑ i, q i * (a i / μ) ^ m
        = ∑ i, q i * ((a i) ^ m / μ ^ m) :=
          Finset.sum_congr rfl fun i _ => by rw [Real.div_rpow (ha i).le hμ.le]
      _ = ∑ i, (q i * (a i) ^ m) / μ ^ m :=
          Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc']
      _ = (∑ i, q i * (a i) ^ m) / μ ^ m := (Finset.sum_div _ _ _).symm
  have h3 : ∑ i, q i * (a i / μ) = Q := by
    calc ∑ i, q i * (a i / μ)
        = ∑ i, (q i * a i) / μ := Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc']
      _ = (∑ i, q i * a i) / μ := (Finset.sum_div _ _ _).symm
      _ = Q := by rw [← hμQ, mul_div_cancel_left₀ _ hμ.ne']
  rw [h1, h2, h3, sub_self, mul_zero, sub_zero]

/-- Weighted power-mean inequality for `m ≤ 0 ∨ 1 ≤ m` with positive weights and positive
entries. -/
theorem weighted_rpow_mean_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {m : ℝ} (hm : m ≤ 0 ∨ 1 ≤ m) :
    ((∑ i, q i * a i) / ∑ i, q i) ^ m ≤ (∑ i, q i * (a i) ^ m) / ∑ i, q i := by
  obtain ⟨hQ, hμ⟩ := weighted_mean_pos ha hq
  set Q := ∑ i, q i
  set μ := (∑ i, q i * a i) / Q
  have hμm : 0 < μ ^ m := Real.rpow_pos_of_pos hμ m
  have hsum_nonneg : 0 ≤ ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hq i).le ?_
    have h := rpow_sub_one_ge_mul (div_pos (ha i) hμ) hm
    linarith
  have hdiff := weighted_rpow_mean_diff ha hq m
  dsimp only at hdiff
  rw [hdiff, sub_nonneg] at hsum_nonneg
  have hmul := mul_le_mul_of_nonneg_right hsum_nonneg hμm.le
  rw [div_mul_cancel₀ _ hμm.ne'] at hmul
  exact (le_div_iff₀' hQ).mpr hmul

/-- Weighted power-mean inequality for `0 < m ∧ m < 1` with positive weights and positive
entries. -/
theorem weighted_rpow_mean_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {m : ℝ} (hm : 0 < m ∧ m < 1) :
    (∑ i, q i * (a i) ^ m) / ∑ i, q i ≤ ((∑ i, q i * a i) / ∑ i, q i) ^ m := by
  obtain ⟨hQ, hμ⟩ := weighted_mean_pos ha hq
  set Q := ∑ i, q i
  set μ := (∑ i, q i * a i) / Q
  have hμm : 0 < μ ^ m := Real.rpow_pos_of_pos hμ m
  have hsum_nonpos : ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hq i).le ?_
    have h := rpow_sub_one_le_mul (div_pos (ha i) hμ) ⟨hm.1.le, hm.2.le⟩
    linarith
  have hdiff := weighted_rpow_mean_diff ha hq m
  dsimp only at hdiff
  rw [hdiff, sub_nonpos] at hsum_nonpos
  have hmul := mul_le_mul_of_nonneg_right hsum_nonpos hμm.le
  rw [div_mul_cancel₀ _ hμm.ne'] at hmul
  exact (div_le_iff₀' hQ).mpr hmul

/-- Equality condition in the weighted power-mean inequality for `m ≠ 0` and `m ≠ 1`: equality
holds if and only if all entries `a i` are equal. -/
theorem weighted_rpow_mean_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {a q : ι → ℝ} (ha : ∀ i, 0 < a i) (hq : ∀ i, 0 < q i)
    {m : ℝ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    ((∑ i, q i * (a i) ^ m) / ∑ i, q i = ((∑ i, q i * a i) / ∑ i, q i) ^ m) ↔
      ∀ i j, a i = a j := by
  obtain ⟨hQ, hμ⟩ := weighted_mean_pos ha hq
  set Q := ∑ i, q i
  set μ := (∑ i, q i * a i) / Q
  have hμm : 0 < μ ^ m := Real.rpow_pos_of_pos hμ m
  constructor
  · intro heq
    have hdiff0 : (∑ i, q i * (a i) ^ m) / μ ^ m - Q = 0 := by
      have hmul : ∑ i, q i * (a i) ^ m = μ ^ m * Q := (div_eq_iff hQ.ne').mp heq
      rw [hmul, mul_div_cancel_left₀ _ hμm.ne', sub_self]
    have hsum0 : ∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1)) = 0 := by
      have h := weighted_rpow_mean_diff ha hq m
      dsimp only at h
      rw [h, hdiff0]
    have h_eq_μ : ∀ i, a i = μ := by
      by_cases h_in : 0 < m ∧ m < 1
      · have hsum_neg :
            ∑ i, q i * (m * (a i / μ - 1) - ((a i / μ) ^ m - 1)) = 0 := by
          have : ∑ i, q i * (m * (a i / μ - 1) - ((a i / μ) ^ m - 1)) =
              -(∑ i, q i * ((a i / μ) ^ m - 1 - m * (a i / μ - 1))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [this, hsum0, neg_zero]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hq i).le (sub_nonneg.mpr
            (rpow_sub_one_le_mul (div_pos (ha i) hμ) ⟨h_in.1.le, h_in.2.le⟩))).mp hsum_neg
        intro i
        have hi0 := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left (hq i).ne'
        by_contra hne
        have hdiv_ne : a i / μ ≠ 1 := fun hd => hne ((div_eq_one_iff_eq hμ.ne').mp hd)
        have hlt := rpow_sub_one_lt_mul (div_pos (ha i) hμ) hdiv_ne h_in
        linarith
      · have hm_out : m < 0 ∨ 1 < m := by
          rcases lt_or_gt_of_ne hm0 with hlt0 | hgt0
          · exact Or.inl hlt0
          · rcases lt_or_gt_of_ne hm1 with hlt1 | hgt1
            · exact absurd ⟨hgt0, hlt1⟩ h_in
            · exact Or.inr hgt1
        have hm_le : m ≤ 0 ∨ 1 ≤ m := hm_out.elim (Or.inl ∘ le_of_lt) (Or.inr ∘ le_of_lt)
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hq i).le (sub_nonneg.mpr
            (rpow_sub_one_ge_mul (div_pos (ha i) hμ) hm_le))).mp hsum0
        intro i
        have hi0 := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left (hq i).ne'
        by_contra hne
        have hdiv_ne : a i / μ ≠ 1 := fun hd => hne ((div_eq_one_iff_eq hμ.ne').mp hd)
        have hgt := rpow_sub_one_gt_mul (div_pos (ha i) hμ) hdiv_ne hm_out
        linarith
    intro i j
    rw [h_eq_μ i, h_eq_μ j]
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : ∑ i, q i * (a i) ^ m = Q * (a i₀) ^ m := by
      calc ∑ i, q i * (a i) ^ m = ∑ i, q i * (a i₀) ^ m :=
            Finset.sum_congr rfl fun i _ => by rw [hall i i₀]
        _ = Q * (a i₀) ^ m := by rw [← Finset.sum_mul]
    have h2 : ∑ i, q i * a i = Q * a i₀ := by
      calc ∑ i, q i * a i = ∑ i, q i * a i₀ :=
            Finset.sum_congr rfl fun i _ => by rw [hall i i₀]
        _ = Q * a i₀ := by rw [← Finset.sum_mul]
    have hμ_eq : μ = a i₀ := by
      dsimp [μ]
      rw [h2, mul_div_cancel_left₀ _ hQ.ne']
    rw [h1, mul_div_cancel_left₀ _ hQ.ne', hμ_eq]

/-- Counterexample showing that equality in the weighted power-mean inequality holds for
distinct positive entries at `m = 0` and `m = 1`. -/
theorem not_weighted_rpow_mean_eq_iff_at_zero_one :
    let a : Fin 2 → ℝ := ![1, 2]
    let q : Fin 2 → ℝ := ![1, 1]
    (∀ i, 0 < a i) ∧ (∀ i, 0 < q i) ∧ a 0 ≠ a 1 ∧
    ((∑ i, q i * (a i) ^ (0 : ℝ)) / ∑ i, q i = ((∑ i, q i * a i) / ∑ i, q i) ^ (0 : ℝ)) ∧
    ((∑ i, q i * (a i) ^ (1 : ℝ)) / ∑ i, q i = ((∑ i, q i * a i) / ∑ i, q i) ^ (1 : ℝ)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · norm_num
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]

/-! ### Unweighted Power-Mean and Scalar-Sum Rigidity -/

/-- Unweighted power-mean inequality for nonnegative entries and `1 ≤ p`. -/
theorem rpow_mean_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    ((∑ i, x i) / Fintype.card ι) ^ p ≤ (∑ i, (x i) ^ p) / Fintype.card ι := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_nonneg : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
  have hmathlib := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ hp (fun i _ => hx i)
  rw [Finset.card_univ] at hmathlib
  rw [Real.div_rpow hsum_nonneg hcard.le, div_le_div_iff₀ (Real.rpow_pos_of_pos hcard p) hcard]
  have hpow : (Fintype.card ι : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ) =
      (Fintype.card ι : ℝ) ^ p := by
    nth_rw 2 [← Real.rpow_one (Fintype.card ι : ℝ)]
    rw [← Real.rpow_add hcard, sub_add_cancel]
  calc (∑ i, x i) ^ p * (Fintype.card ι : ℝ)
      ≤ ((Fintype.card ι : ℝ) ^ (p - 1) * ∑ i, (x i) ^ p) * (Fintype.card ι : ℝ) :=
        mul_le_mul_of_nonneg_right hmathlib hcard.le
    _ = (∑ i, (x i) ^ p) * ((Fintype.card ι : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ)) := by ring
    _ = (∑ i, (x i) ^ p) * (Fintype.card ι : ℝ) ^ p := by rw [hpow]

/-- Equality characterization in the unweighted power-mean inequality for nonnegative entries
and `1 < p`, including the case where some or all entries are zero. -/
theorem rpow_mean_eq_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {p : ℝ} (hp : 1 < p) :
    ((∑ i, (x i) ^ p) / Fintype.card ι = ((∑ i, x i) / Fintype.card ι) ^ p) ↔
      ∀ i j, x i = x j := by
  classical
  have hp0 : 0 < p := by linarith
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    set S : ℝ := ∑ i, x i
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ => hx i
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hx i).mp hS0.symm
      intro i j
      rw [hzero i (Finset.mem_univ i), hzero j (Finset.mem_univ j)]
    · have hall_pos : ∀ i, 0 < x i := by
        by_contra hnot
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        let sPos : Finset ι := Finset.univ.filter (fun i => 0 < x i)
        have hsPos_ne : sPos.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hall0 : ∀ i, x i = 0 := by
            intro i
            have hi_not : i ∉ sPos := by simp [hempty]
            simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi_not
            exact le_antisymm hi_not (hx i)
          have : S = 0 := Finset.sum_eq_zero fun i _ => hall0 i
          linarith
        have hsPos_ssub : sPos ⊂ Finset.univ := by
          refine ⟨Finset.subset_univ sPos, ?_⟩
          intro hsub
          have : i₀ ∈ sPos := hsub (Finset.mem_univ i₀)
          simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and] at this
          linarith
        have hcard_lt : (sPos.card : ℝ) < Fintype.card ι :=
          Nat.cast_lt.mpr (Finset.card_lt_card hsPos_ssub)
        have hsPos_card_pos : (0 : ℝ) < sPos.card :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr hsPos_ne)
        have hsum_sPos : ∑ i ∈ sPos, x i = S := by
          refine Finset.sum_subset (Finset.subset_univ sPos) fun i _ hi => ?_
          simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (hx i)
        have hrpow_sPos : ∑ i ∈ sPos, (x i) ^ p = ∑ i, (x i) ^ p := by
          refine Finset.sum_subset (Finset.subset_univ sPos) fun i _ hi => ?_
          simp only [sPos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          rw [le_antisymm hi (hx i), Real.zero_rpow hp0.ne']
        have hmathlib :=
          Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg sPos hp.le (fun i _ => hx i)
        rw [hsum_sPos, hrpow_sPos] at hmathlib
        have hpow_sum : ∑ i, (x i) ^ p = (Fintype.card ι : ℝ) ^ (1 - p) * S ^ p := by
          have heq' : ∑ i, (x i) ^ p = (S / Fintype.card ι) ^ p * (Fintype.card ι : ℝ) :=
            (div_eq_iff hcard.ne').mp heq
          rw [heq', Real.div_rpow hS_nonneg hcard.le]
          have hcard_pow : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ p)⁻¹ =
              (Fintype.card ι : ℝ) ^ (1 - p) := by
            rw [Real.rpow_sub hcard, Real.rpow_one, div_eq_mul_inv]
          calc (S ^ p / (Fintype.card ι : ℝ) ^ p) * (Fintype.card ι : ℝ)
              = ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ p)⁻¹) * S ^ p := by ring
            _ = (Fintype.card ι : ℝ) ^ (1 - p) * S ^ p := by rw [hcard_pow]
        have hpow_cmp : (Fintype.card ι : ℝ) ^ (p - 1) * (Fintype.card ι : ℝ) ^ (1 - p) = 1 := by
          rw [← Real.rpow_add hcard]
          ring_nf
          exact Real.rpow_zero _
        rw [hpow_sum] at hmathlib
        have hlt_pow : (sPos.card : ℝ) ^ (p - 1) < (Fintype.card ι : ℝ) ^ (p - 1) :=
          Real.rpow_lt_rpow hsPos_card_pos.le hcard_lt (sub_pos.mpr hp)
        have hfactor_pos : 0 < (Fintype.card ι : ℝ) ^ (1 - p) * S ^ p :=
          mul_pos (Real.rpow_pos_of_pos hcard _) (Real.rpow_pos_of_pos hS_pos p)
        have hstrict := mul_lt_mul_of_pos_right hlt_pow hfactor_pos
        have hrhs_eq : (Fintype.card ι : ℝ) ^ (p - 1) *
            ((Fintype.card ι : ℝ) ^ (1 - p) * S ^ p) = S ^ p := by
          rw [← mul_assoc, hpow_cmp, one_mul]
        linarith
      have hweighted :=
        (weighted_rpow_mean_eq_iff hall_pos (fun _ => zero_lt_one) hp0.ne' hp.ne').mp
      apply hweighted
      simpa only [one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using heq
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h1 : ∑ i, (x i) ^ p = (Fintype.card ι : ℝ) * (x i₀) ^ p := by
      calc ∑ i, (x i) ^ p = ∑ _ : ι, (x i₀) ^ p :=
            Finset.sum_congr rfl fun i _ => by rw [hall i i₀]
        _ = (Fintype.card ι : ℝ) * (x i₀) ^ p := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i, x i = (Fintype.card ι : ℝ) * x i₀ := by
      calc ∑ i, x i = ∑ _ : ι, x i₀ :=
            Finset.sum_congr rfl fun i _ => by rw [hall i i₀]
        _ = (Fintype.card ι : ℝ) * x i₀ := by
            simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, mul_div_cancel_left₀ _ hcard.ne', mul_div_cancel_left₀ _ hcard.ne']

/-- If a finite family in `𝕜` (`[RCLike 𝕜]`) has equal sums of norms and real parts, then every
term has zero imaginary part and nonnegative real part. -/
theorem sum_norm_eq_norm_sum_imp_real_nonneg {ι : Type*} [Fintype ι]
    {𝕜 : Type*} [RCLike 𝕜] {z : ι → 𝕜} {r : ℝ}
    (hre : ∑ i, RCLike.re (z i) = r) (hnorm : ∑ i, ‖z i‖ = r) :
    ∀ i, RCLike.im (z i) = 0 ∧ 0 ≤ RCLike.re (z i) := by
  have hsum_diff : ∑ i, (‖z i‖ - RCLike.re (z i)) = 0 := by
    rw [Finset.sum_sub_distrib, hnorm, hre, sub_self]
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    sub_nonneg.mpr (RCLike.re_le_norm (z i))).mp hsum_diff
  intro i
  have heq_re : ‖z i‖ = RCLike.re (z i) := sub_eq_zero.mp (hterm i (Finset.mem_univ i))
  exact ⟨RCLike.im_eq_zero_of_le heq_re.le, heq_re ▸ norm_nonneg (z i)⟩

/-- If `z : ι → 𝕜` (`[RCLike 𝕜]`) has constant norm `c` on every index and sum
`(Fintype.card ι : 𝕜) * (c : 𝕜)`, then `z i = (c : 𝕜)` for every index `i`. -/
theorem sum_norm_eq_const_and_sum_eq_imp_const {ι : Type*} [Fintype ι]
    {𝕜 : Type*} [RCLike 𝕜] {z : ι → 𝕜} {c : ℝ}
    (hsum : ∑ i, z i = (Fintype.card ι : 𝕜) * (c : 𝕜))
    (hnorm : ∀ i, ‖z i‖ = c) :
    ∀ i, z i = (c : 𝕜) := by
  have hre_sum : ∑ i, RCLike.re (z i) = (Fintype.card ι : ℝ) * c := by
    have h := congrArg RCLike.re hsum
    simp only [map_sum, RCLike.mul_re, RCLike.natCast_re, RCLike.natCast_im,
      RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, sub_zero] at h
    exact h
  have hnorm_sum : ∑ i, ‖z i‖ = (Fintype.card ι : ℝ) * c := by
    simp [hnorm, Finset.sum_const, nsmul_eq_mul]
  have hrig := sum_norm_eq_norm_sum_imp_real_nonneg hre_sum hnorm_sum
  intro i
  have heq_re : ‖z i‖ = RCLike.re (z i) := by
    have hsum_diff : ∑ j, (‖z j‖ - RCLike.re (z j)) = 0 := by
      rw [Finset.sum_sub_distrib, hnorm_sum, hre_sum, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sub_nonneg.mpr (RCLike.re_le_norm (z j))).mp hsum_diff
    exact sub_eq_zero.mp (hterm i (Finset.mem_univ i))
  have hre_c : RCLike.re (z i) = c := by rw [← heq_re, hnorm i]
  have hself := RCLike.re_eq_self_of_le heq_re.le
  rw [← hself, hre_c]

/-! ### Perturbed Squared-Norm Rigidity -/

private lemma rpow_sq_mul_half {L p : ℝ} (hL : 0 < L) : (L ^ 2) ^ (p / 2) = L ^ p := by
  rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL.le]
  congr 1
  push_cast
  ring

/-- For `2 ≤ p`, if `0 < L ≤ L' i`, `0 ≤ (L' i) ^ 2 + α i`, `∑ i, α i = 0`, and
`∑ i, ((L' i) ^ 2 + α i) ^ (p / 2) ≤ (Fintype.card ι : ℝ) * L ^ p`, then `L' i = L` for all `i`. -/
theorem sum_sq_add_rpow_half_eq_left {ι : Type*} [Fintype ι] [Nonempty ι]
    {L p : ℝ} (hL : 0 < L) (hp : 2 ≤ p) {L' α : ι → ℝ}
    (hL' : ∀ i, L ≤ L' i) (hnonneg : ∀ i, 0 ≤ (L' i) ^ 2 + α i)
    (hsum_α : ∑ i, α i = 0)
    (hle : ∑ i, ((L' i) ^ 2 + α i) ^ (p / 2) ≤ (Fintype.card ι : ℝ) * L ^ p) :
    ∀ i, L' i = L := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 1 ≤ p / 2 := by linarith
  have hq0 : 0 < p / 2 := by linarith
  let x : ι → ℝ := fun i => (L' i) ^ 2 + α i
  have hsum_x : ∑ i, x i = ∑ i, (L' i) ^ 2 := by
    dsimp [x]
    rw [Finset.sum_add_distrib, hsum_α, add_zero]
  have hsq_ge : ∀ i, L ^ 2 ≤ (L' i) ^ 2 := fun i => sq_le_sq.mpr (by
    rw [abs_of_pos hL, abs_of_pos (lt_of_lt_of_le hL (hL' i))]
    exact hL' i)
  have hsum_sq_ge : (Fintype.card ι : ℝ) * L ^ 2 ≤ ∑ i, (L' i) ^ 2 := by
    calc (Fintype.card ι : ℝ) * L ^ 2 = ∑ _ : ι, L ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i, (L' i) ^ 2 := Finset.sum_le_sum fun i _ => hsq_ge i
  have hmean_ge : L ^ 2 ≤ (∑ i, x i) / Fintype.card ι := by
    rw [hsum_x]
    exact (le_div_iff₀' hcard).mpr hsum_sq_ge
  have hmean_rpow : L ^ p ≤ ((∑ i, x i) / Fintype.card ι) ^ (p / 2) := by
    calc L ^ p = (L ^ 2) ^ (p / 2) := (rpow_sq_mul_half hL).symm
      _ ≤ ((∑ i, x i) / Fintype.card ι) ^ (p / 2) :=
          Real.rpow_le_rpow (sq_nonneg L) hmean_ge hq0.le
  have hrpow_ge := rpow_mean_ge hnonneg hq
  have hmean_rpow_eq : ((∑ i, x i) / Fintype.card ι) ^ (p / 2) = L ^ p := by
    apply le_antisymm _ hmean_rpow
    have hmul : (Fintype.card ι : ℝ) * ((∑ i, x i) / Fintype.card ι) ^ (p / 2) ≤
        (Fintype.card ι : ℝ) * L ^ p :=
      le_trans (mul_le_mul_of_nonneg_left hrpow_ge hcard.le)
        (by rw [mul_div_cancel₀ _ hcard.ne']; exact hle)
    exact (mul_le_mul_iff_of_pos_left hcard).mp hmul
  have hmean_eq : (∑ i, x i) / Fintype.card ι = L ^ 2 := by
    apply le_antisymm _ hmean_ge
    by_contra hlt
    push Not at hlt
    have hstrict := Real.rpow_lt_rpow (sq_nonneg L) hlt hq0
    rw [rpow_sq_mul_half hL] at hstrict
    linarith
  have hsum_sq_eq : ∑ i, ((L' i) ^ 2 - L ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, ← hsum_x, (div_eq_iff hcard.ne').mp hmean_eq]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    sub_nonneg.mpr (hsq_ge i)).mp hsum_sq_eq
  intro i
  have hsq_eq : (L' i) ^ 2 = L ^ 2 := sub_eq_zero.mp (hterm i (Finset.mem_univ i))
  have hLi_pos : 0 < L' i := lt_of_lt_of_le hL (hL' i)
  nlinarith

/-- Strict rigidity for `2 < p`: if `0 < L ≤ L' i`, `0 ≤ (L' i) ^ 2 + α i`, `∑ i, α i = 0`, and
`∑ i, ((L' i) ^ 2 + α i) ^ (p / 2) ≤ (Fintype.card ι : ℝ) * L ^ p`, then `α i = 0` and
`L' i = L` for all `i`. -/
theorem sum_sq_add_rpow_half_rigidity {ι : Type*} [Fintype ι] [Nonempty ι]
    {L p : ℝ} (hL : 0 < L) (hp : 2 < p) {L' α : ι → ℝ}
    (hL' : ∀ i, L ≤ L' i) (hnonneg : ∀ i, 0 ≤ (L' i) ^ 2 + α i)
    (hsum_α : ∑ i, α i = 0)
    (hle : ∑ i, ((L' i) ^ 2 + α i) ^ (p / 2) ≤ (Fintype.card ι : ℝ) * L ^ p) :
    ∀ i, α i = 0 ∧ L' i = L := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq : 1 < p / 2 := by linarith
  have hLeq := sum_sq_add_rpow_half_eq_left hL hp.le hL' hnonneg hsum_α hle
  let x : ι → ℝ := fun i => (L' i) ^ 2 + α i
  have hx_eq : ∀ i, x i = L ^ 2 + α i := fun i => by simp [x, hLeq i]
  have hsum_x : ∑ i, x i = (Fintype.card ι : ℝ) * L ^ 2 := by
    simp [hx_eq, Finset.sum_add_distrib, hsum_α, Finset.sum_const, nsmul_eq_mul]
  have hmean_eq : ((∑ i, x i) / Fintype.card ι) ^ (p / 2) = L ^ p := by
    rw [hsum_x, mul_div_cancel_left₀ _ hcard.ne', rpow_sq_mul_half hL]
  have hrpow_ge := rpow_mean_ge hnonneg hq.le
  have hrpow_eq : (∑ i, (x i) ^ (p / 2)) / Fintype.card ι =
      ((∑ i, x i) / Fintype.card ι) ^ (p / 2) := by
    apply le_antisymm _ hrpow_ge
    rw [hmean_eq]
    exact (div_le_iff₀' hcard).mpr hle
  have hall_x : ∀ i j, x i = x j := (rpow_mean_eq_iff hnonneg hq).mp hrpow_eq
  have hall_α : ∀ i j, α i = α j := by
    intro i j
    have hij := hall_x i j
    rw [hx_eq i, hx_eq j] at hij
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hα0 : α i₀ = 0 := by
    have hsum' : (Fintype.card ι : ℝ) * α i₀ = 0 := by
      calc (Fintype.card ι : ℝ) * α i₀ = ∑ _ : ι, α i₀ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i, α i := Finset.sum_congr rfl fun i _ => hall_α i₀ i
        _ = 0 := hsum_α
    exact (mul_eq_zero.mp hsum').resolve_left hcard.ne'
  intro i
  exact ⟨(hall_α i i₀).trans hα0, hLeq i⟩

/-- Counterexample showing that `α i = 0` in `sum_sq_add_rpow_half_rigidity` fails at `p = 2`. -/
theorem not_sum_sq_add_rpow_half_rigidity_at_two :
    let L : ℝ := 1
    let p : ℝ := 2
    let L' : Fin 2 → ℝ := ![1, 1]
    let α : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
    0 < L ∧ 2 ≤ p ∧ (∀ i, L ≤ L' i) ∧ (∀ i, 0 ≤ (L' i) ^ 2 + α i) ∧
    (∑ i, α i = 0) ∧
    (∑ i, ((L' i) ^ 2 + α i) ^ (p / 2) ≤ (Fintype.card (Fin 2) : ℝ) * L ^ p) ∧
    α 0 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, le_rfl, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    norm_num

/-! ### Zero-Sum Constant-Modulus Rigidity -/

/-- Repaired zero-sum constant-modulus rigidity when `0 ≤ c + a i` for every index `i`. -/
theorem abs_add_const_eq_imp_zero_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} {a : ι → ℝ} (hsum : ∑ i, a i = 0)
    (hnonneg : ∀ i, 0 ≤ c + a i) (heq : ∀ i j, |c + a i| = |c + a j|) :
    ∀ i, a i = 0 := by
  have hall_eq : ∀ i j, a i = a j := by
    intro i j
    have h := heq i j
    rw [abs_of_nonneg (hnonneg i), abs_of_nonneg (hnonneg j)] at h
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have ha0 : a i₀ = 0 := by
    have hsum' : (Fintype.card ι : ℝ) * a i₀ = 0 := by
      calc (Fintype.card ι : ℝ) * a i₀ = ∑ _ : ι, a i₀ := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => hall_eq i₀ i
        _ = 0 := hsum
    exact (mul_eq_zero.mp hsum').resolve_left hcard.ne'
  intro i
  exact (hall_eq i i₀).trans ha0

private lemma abs_add_const_sum_decomp {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} {a : ι → ℝ} (heq : ∀ i j, |c + a i| = |c + a j|) :
    ∃ (r : ℝ) (m n : ℕ), 0 ≤ r ∧ m + n = Fintype.card ι ∧
      (∀ i, |c + a i| = r) ∧
      ∑ i, a i = ((m : ℝ) - (n : ℝ)) * r - ((m : ℝ) + (n : ℝ)) * c ∧
      (n = 0 → ∀ i, a i = r - c) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let r : ℝ := |c + a i₀|
  have hr : ∀ i, |c + a i| = r := fun i => heq i i₀
  let sPos : Finset ι := Finset.univ.filter (fun i => a i = r - c)
  let sNeg : Finset ι := Finset.univ.filter (fun i => ¬ a i = r - c)
  refine ⟨r, sPos.card, sNeg.card, abs_nonneg _, ?_, hr, ?_, ?_⟩
  · have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a i = r - c) (fun _ => 1)
    simpa [sPos, sNeg] using h
  · have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a i = r - c) a).symm
    have hpos_sum : ∑ i ∈ sPos, a i = (sPos.card : ℝ) * (r - c) := by
      calc ∑ i ∈ sPos, a i = ∑ _ ∈ sPos, (r - c) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (sPos.card : ℝ) * (r - c) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hneg_sum : ∑ i ∈ sNeg, a i = (sNeg.card : ℝ) * (-(r + c)) := by
      calc ∑ i ∈ sNeg, a i = ∑ _ ∈ sNeg, (-(r + c)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : a i ≠ r - c := (Finset.mem_filter.mp hi).2
            rcases (abs_eq (abs_nonneg (c + a i₀))).mp (hr i) with h1 | h2
            · exact absurd (by linarith) hne
            · linarith
        _ = (sNeg.card : ℝ) * (-(r + c)) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hpart, hpos_sum, hneg_sum]
    ring
  · intro hn0 i
    have hnot_mem : i ∉ sNeg := by simp [Finset.card_eq_zero.mp hn0]
    simp only [sNeg, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_mem
    exact hnot_mem

/-- Repaired zero-sum constant-modulus rigidity when `|c + a i| ≤ c` for every index `i`. -/
theorem abs_add_const_eq_imp_zero_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {c : ℝ} (hc : 0 < c) {a : ι → ℝ} (hsum : ∑ i, a i = 0)
    (hle : ∀ i, |c + a i| ≤ c) (heq : ∀ i j, |c + a i| = |c + a j|) :
    ∀ i, a i = 0 := by
  obtain ⟨r, m, n, hr0, hmn, hr, hdecomp, hn_imp⟩ := abs_add_const_sum_decomp heq
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrc : r ≤ c := hr i₀ ▸ hle i₀
  have hbal : ((m : ℝ) - (n : ℝ)) * r = ((m : ℝ) + (n : ℝ)) * c := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by
    have : 0 < m + n := hmn.symm ▸ Fintype.card_pos
    exact_mod_cast this
  have hdiff_le : (m : ℝ) - (n : ℝ) ≤ (m : ℝ) + (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hdiff_nonneg : (0 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by nlinarith
  have hr_eq_c : r = c := by
    by_contra hne
    have hlt : r < c := lt_of_le_of_ne hrc hne
    have hstrict : ((m : ℝ) - (n : ℝ)) * r < ((m : ℝ) + (n : ℝ)) * c := by
      rcases eq_or_lt_of_le hdiff_nonneg with h0 | hpos
      · rw [← h0, zero_mul]
        exact mul_pos hmn_pos hc
      · calc ((m : ℝ) - (n : ℝ)) * r
            < ((m : ℝ) - (n : ℝ)) * c := mul_lt_mul_of_pos_left hlt hpos
          _ ≤ ((m : ℝ) + (n : ℝ)) * c := mul_le_mul_of_nonneg_right hdiff_le hc.le
    linarith
  have hn_eq : n = 0 := by
    rw [hr_eq_c] at hbal
    have hn_real : (n : ℝ) = 0 := by nlinarith
    exact Nat.cast_eq_zero.mp hn_real
  intro i
  rw [hn_imp hn_eq i, hr_eq_c, sub_self]

/-- Repaired zero-sum constant-modulus rigidity when `Fintype.card ι ≤ 2`. -/
theorem abs_add_const_eq_imp_zero_of_card_le_two {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard2 : Fintype.card ι ≤ 2) {c : ℝ} (hc : 0 < c) {a : ι → ℝ}
    (hsum : ∑ i, a i = 0) (heq : ∀ i j, |c + a i| = |c + a j|) :
    ∀ i, a i = 0 := by
  obtain ⟨r, m, n, hr0, hmn, hr, hdecomp, hn_imp⟩ := abs_add_const_sum_decomp heq
  have hbal : ((m : ℝ) - (n : ℝ)) * r = ((m : ℝ) + (n : ℝ)) * c := by linarith
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by
    have : 0 < m + n := hmn.symm ▸ Fintype.card_pos
    exact_mod_cast this
  have hdiff_pos : (0 : ℝ) < (m : ℝ) - (n : ℝ) := by
    by_contra hle
    push Not at hle
    have hnonpos : ((m : ℝ) - (n : ℝ)) * r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hr0
    have hpos : 0 < ((m : ℝ) + (n : ℝ)) * c := mul_pos hmn_pos hc
    linarith
  have hlt_nat : n < m := by
    have : (n : ℝ) < (m : ℝ) := by linarith
    exact Nat.cast_lt.mp this
  have hn_eq : n = 0 := by omega
  have hr_eq_c : r = c := by
    have hn_real : (n : ℝ) = 0 := Nat.cast_eq_zero.mpr hn_eq
    have hm_ne : (m : ℝ) ≠ 0 := by
      have : 0 < m := by omega
      exact_mod_cast this.ne'
    rw [hn_real, sub_zero, add_zero] at hbal
    exact mul_left_cancel₀ hm_ne hbal
  intro i
  rw [hn_imp hn_eq i, hr_eq_c, sub_self]

/-- Counterexample on `Fin 3` showing that `∑ i, a i = 0` and `|c + a i| = |c + a j|` with
`c > 0` do not imply `a i = 0` without a sign or modulus bound. -/
theorem not_abs_add_const_eq_imp_zero :
    let c : ℝ := 1
    let a : Fin 3 → ℝ := ![2, 2, -4]
    0 < c ∧ ∑ i, a i = 0 ∧ (∀ i j, |c + a i| = |c + a j|) ∧ a 0 ≠ 0 := by
  dsimp only
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · simp [Fin.sum_univ_three]
    norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num

end Papers.arxiv_2508_07158
