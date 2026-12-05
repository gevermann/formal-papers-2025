module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random CNF unsatisfiability and random bipartite graph expansion

This module proves the first-moment random CNF theorems from arXiv:2507.12124:

## Main results

* `sum_choose_le_rpow_binEntropyTwo`, `binEntropyTwo_one_tenth_lt_half`: binomial-entropy tail
  bound and explicit constant `H(1 / 10) < 1 / 2`.
* `randomCNF_satisfiable_prob_le`, `randomCNF_satisfiable_prob_le_exp`,
  `chvatal_szemeredi_unsat_whp`: Chvátal–Szemerédi unsatisfiability of `𝔉(m, n, Δ)` for
  `m ≥ ln 2 · 2 ^ Δ · n` (`th:unsat-ch-sz`, Section 1.1).
* `expanderRadiusConst`, `randomCNF_not_expander_prob_le`, `random_bipartite_graph_expander_whp`:
  random bipartite clause-variable graph expansion (`lm:exp-parameters`, Section 2).
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Probability Filter Topology

/-! ### Elementary analytic & combinatorial inequalities -/

section ElementaryBounds

/-- For `x ≥ 0`, `1 - x ≤ exp (-x - x ^ 2 / 2)`. -/
private theorem one_sub_le_exp_neg_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    1 - x ≤ Real.exp (-x - x ^ 2 / 2) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (t + t ^ 2 / 2)
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (-(t ^ 2) * Real.exp (t + t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ u + u ^ 2 / 2) (1 + t) t := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert this using 1
        ring
      exact (hasDerivAt_id t).add hsq
    have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (u + u ^ 2 / 2))
        (Real.exp (t + t ^ 2 / 2) * (1 + t)) t := h2.exp
    convert h1.mul h3 using 1
    ring
  have hanti : Antitone f := antitone_of_deriv_nonpos
    (fun t ↦ (hf_deriv t).differentiableAt)
    (fun t ↦ by
      rw [(hf_deriv t).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (Real.exp_pos _).le)
  have hle : f x ≤ f 0 := hanti hx
  simp only [f, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, Real.exp_zero, mul_one] at hle
  have hpos : 0 < Real.exp (x + x ^ 2 / 2) := Real.exp_pos _
  rw [show -x - x ^ 2 / 2 = -(x + x ^ 2 / 2) by ring, Real.exp_neg,
    ← one_div, le_div_iff₀ hpos]
  exact hle

/-- Standard upper bound `C(a, k) ≤ (e * a / k) ^ k` for `1 ≤ k`. -/
private theorem choose_le_exp_mul_div_pow (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (a.choose k : ℝ) ≤ (Real.exp 1 * a / k) ^ k := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdesc : (a.choose k : ℝ) * k.factorial ≤ (a : ℝ) ^ k := by
    have h1 : a.choose k * k.factorial = a.descFactorial k := by
      rw [Nat.mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast h1 ▸ Nat.descFactorial_le_pow a k
  have hexp_term : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    have hsingle := Finset.single_le_sum
      (f := fun j ↦ (k : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) hmem
    exact hsingle.trans hsum
  have hinv_fact : (1 : ℝ) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfact_pos (pow_pos hk_pos k), one_mul]
    rw [div_le_iff₀ hfact_pos] at hexp_term
    exact hexp_term
  have hpow_exp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  calc (a.choose k : ℝ)
      = ((a.choose k : ℝ) * k.factorial) * (1 / (k.factorial : ℝ)) := by
          field_simp [hfact_pos.ne']
    _ ≤ (a : ℝ) ^ k * (Real.exp (k : ℝ) / (k : ℝ) ^ k) :=
          mul_le_mul hdesc hinv_fact (by positivity) (by positivity)
    _ = (Real.exp 1 * a / k) ^ k := by
          rw [hpow_exp, div_pow, mul_pow]
          ring

/-- Hypergeometric ratio bound `C(t, Δ) / C(n, Δ) ≤ (t / n) ^ Δ` for `t ≤ n` and `Δ ≤ n`. -/
private theorem choose_div_choose_le_div_pow {t n Δ : ℕ} (htn : t ≤ n) (hΔn : Δ ≤ n) :
    (t.choose Δ : ℝ) / (n.choose Δ : ℝ) ≤ ((t : ℝ) / n) ^ Δ := by
  by_cases hΔt : Δ ≤ t
  · have hdesc : ∀ k : ℕ, k ≤ t → t ≤ n →
        (t.descFactorial k : ℝ) * (n : ℝ) ^ k ≤ (n.descFactorial k : ℝ) * (t : ℝ) ^ k := by
      intro k
      induction k with
      | zero => intro _ _; simp
      | succ k ih =>
        intro hk1 htn'
        have hk : k ≤ t := Nat.le_of_succ_le hk1
        have hkn : k ≤ n := hk.trans htn'
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        push_cast
        have hih := ih hk htn'
        have hstep : ((t - k : ℕ) : ℝ) * n ≤ ((n - k : ℕ) : ℝ) * t := by
          rw [Nat.cast_sub hk, Nat.cast_sub hkn]
          have htnR : (t : ℝ) ≤ n := Nat.cast_le.mpr htn'
          have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith
        calc ((t - k : ℕ) : ℝ) * (t.descFactorial k : ℝ) * ((n : ℝ) ^ k * n)
            = ((t.descFactorial k : ℝ) * (n : ℝ) ^ k) * (((t - k : ℕ) : ℝ) * n) := by ring
          _ ≤ ((n.descFactorial k : ℝ) * (t : ℝ) ^ k) * (((n - k : ℕ) : ℝ) * t) :=
              mul_le_mul hih hstep (by positivity) (by positivity)
          _ = ((n - k : ℕ) : ℝ) * (n.descFactorial k : ℝ) * ((t : ℝ) ^ k * t) := by ring
    have hchoose_pos : (0 : ℝ) < (n.choose Δ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hΔn)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hΔ0 : Δ = 0 := by omega
      subst hΔ0
      simp
    · have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hfact_pos : (0 : ℝ) < (Δ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos Δ)
      rw [div_pow, div_le_div_iff₀ hchoose_pos (pow_pos hnR Δ)]
      have h1 := hdesc Δ hΔt htn
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose] at h1
      push_cast at h1
      nlinarith
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hΔt), Nat.cast_zero, zero_div]
    positivity

/-- Binomial-entropy tail bound: for `0 < δ ≤ 1 / 2` and `k ≤ δ * Δ`,
`∑_{j ≤ k} C(Δ, j) ≤ 2 ^ (binEntropyTwo δ * Δ)`. -/
theorem sum_choose_le_rpow_binEntropyTwo {Δ k : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hk : (k : ℝ) ≤ δ * Δ) :
    (∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) ≤ (2 : ℝ) ^ (binEntropyTwo δ * Δ) := by
  have hδ1 : δ < 1 := by linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hratio : δ / (1 - δ) ≤ 1 := by
    rw [div_le_one h1δ]
    linarith
  have hweight : ∀ j ∈ Finset.range (k + 1),
      (2 : ℝ) ^ (-(binEntropyTwo δ * Δ)) ≤ δ ^ j * (1 - δ) ^ (Δ - j) := by
    intro j hj
    have hj_le_k : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hj_le_δΔ : (j : ℝ) ≤ δ * Δ := (Nat.cast_le.mpr hj_le_k).trans hk
    have hj_le_Δ : j ≤ Δ := by
      have h1 : (j : ℝ) ≤ (Δ : ℝ) := hj_le_δΔ.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) Δ])
      exact_mod_cast h1
    have hbase : (2 : ℝ) ^ (-(binEntropyTwo δ * Δ)) =
        δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) := by
      have h1 : -(binEntropyTwo δ * Δ) = (-binEntropyTwo δ) * (Δ : ℝ) := by ring
      rw [h1, Real.rpow_mul zero_le_two, rpow_neg_binEntropyTwo hδ0 hδ1,
        Real.mul_rpow (Real.rpow_nonneg hδ0.le _) (Real.rpow_nonneg h1δ.le _),
        ← Real.rpow_mul hδ0.le, ← Real.rpow_mul h1δ.le]
    rw [hbase, ← Real.rpow_natCast δ j, ← Real.rpow_natCast (1 - δ) (Δ - j),
      Nat.cast_sub hj_le_Δ]
    have hdiff_nonneg : 0 ≤ δ * Δ - j := sub_nonneg.mpr hj_le_δΔ
    have hstep : (δ / (1 - δ)) ^ (δ * Δ - j) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hδ0.le h1δ.le) hratio hdiff_nonneg
    rw [Real.div_rpow hδ0.le h1δ.le, div_le_one (Real.rpow_pos_of_pos h1δ _)] at hstep
    have hmul : δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) =
        (δ ^ (j : ℝ) * (1 - δ) ^ ((Δ : ℝ) - j)) *
          (δ ^ (δ * Δ - j) / (1 - δ) ^ (δ * Δ - j)) := by
      have hpos1 : 0 < (1 - δ) ^ (δ * Δ - j) := Real.rpow_pos_of_pos h1δ _
      rw [mul_div_assoc', eq_div_iff hpos1.ne']
      calc δ ^ (δ * Δ) * (1 - δ) ^ ((1 - δ) * Δ) * (1 - δ) ^ (δ * Δ - j)
          = δ ^ (δ * Δ) * ((1 - δ) ^ ((1 - δ) * Δ) * (1 - δ) ^ (δ * Δ - j)) := by ring
        _ = δ ^ ((j : ℝ) + (δ * Δ - j)) * (1 - δ) ^ (((1 - δ) * Δ) + (δ * Δ - j)) := by
            rw [← Real.rpow_add h1δ]; congr 2; ring
        _ = (δ ^ (j : ℝ) * δ ^ (δ * Δ - j)) * (1 - δ) ^ ((Δ : ℝ) - j) := by
            rw [Real.rpow_add hδ0]; congr 2; ring
        _ = δ ^ (j : ℝ) * (1 - δ) ^ ((Δ : ℝ) - j) * δ ^ (δ * Δ - j) := by ring
    rw [hmul]
    have hfrac_le : δ ^ (δ * Δ - j) / (1 - δ) ^ (δ * Δ - j) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos h1δ _)).mpr hstep
    exact mul_le_of_le_one_right (by positivity) hfrac_le
  have hsum_le : (2 : ℝ) ^ (-(binEntropyTwo δ * Δ)) *
      (∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ)) ≤ 1 := by
    rw [Finset.mul_sum]
    have hk_le_Δ : k ≤ Δ := by
      have : (k : ℝ) ≤ (Δ : ℝ) := hk.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) Δ])
      exact_mod_cast this
    calc ∑ j ∈ Finset.range (k + 1), (2 : ℝ) ^ (-(binEntropyTwo δ * Δ)) * (Δ.choose j : ℝ)
        ≤ ∑ j ∈ Finset.range (k + 1), (Δ.choose j : ℝ) * δ ^ j * (1 - δ) ^ (Δ - j) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hw := hweight j hj
          have hc : (0 : ℝ) ≤ Δ.choose j := Nat.cast_nonneg _
          nlinarith
      _ ≤ ∑ j ∈ Finset.range (Δ + 1), (Δ.choose j : ℝ) * δ ^ j * (1 - δ) ^ (Δ - j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hk_le_Δ)) fun j _ _ ↦ by positivity
      _ = (δ + (1 - δ)) ^ Δ := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 1 := by simp
  rw [Real.rpow_neg zero_le_two,
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_one] at hsum_le
  exact hsum_le

/-- Explicit numerical bound `binEntropyTwo (1 / 10) < 1 / 2` used in `lem:partition`. -/
theorem binEntropyTwo_one_tenth_lt_half : binEntropyTwo (1 / 10 : ℝ) < 1 / 2 := by
  have hpow : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (10 : ℕ) <
      ((2 : ℝ) ^ (-binEntropyTwo (1 / 10 : ℝ))) ^ (10 : ℕ) := by
    rw [rpow_neg_binEntropyTwo (by norm_num) (by norm_num)]
    have hlhs : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (10 : ℕ) = 1 / 32 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      norm_num
    have hrhs : ((1 / 10 : ℝ) ^ (1 / 10 : ℝ) * (1 - 1 / 10 : ℝ) ^ (1 - 1 / 10 : ℝ)) ^ (10 : ℕ) =
        (1 / 10 : ℝ) * (9 / 10 : ℝ) ^ 9 := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 10),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 - 1 / 10)]
      norm_num
    rw [hlhs, hrhs]
    norm_num
  have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < (2 : ℝ) ^ (-binEntropyTwo (1 / 10 : ℝ)) := by
    by_contra hle
    push Not at hle
    have hpow' := pow_le_pow_left₀ (Real.rpow_nonneg zero_le_two _) hle 10
    linarith
  have hexp : -(1 / 2 : ℝ) < -binEntropyTwo (1 / 10 : ℝ) :=
    (Real.rpow_lt_rpow_left_iff one_lt_two).mp hlt
  linarith

/-- Geometric-sum bound `∑_{s=1}^r q ^ s ≤ 2 * q` whenever `0 ≤ q ≤ 1 / 2`. -/
theorem sum_Icc_pow_le_two_mul {r : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∑ s ∈ Finset.Icc 1 r, q ^ s ≤ 2 * q := by
  induction r with
  | zero => simp; linarith
  | succ r ih =>
    have hstep : ∀ k : ℕ, ∑ s ∈ Finset.Icc 1 (k + 1), q ^ s =
        q + q * ∑ s ∈ Finset.Icc 1 k, q ^ s := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        conv_lhs => rw [Finset.sum_Icc_succ_top (by omega), ihk]
        conv_rhs => rw [Finset.sum_Icc_succ_top (by omega)]
        ring
    rw [hstep r]
    nlinarith

end ElementaryBounds

/-! ### Chvátal–Szemerédi unsatisfiability (`th:unsat-ch-sz`) -/

section ChvatalSzemeredi

/-- For any fixed assignment `σ`, exactly `n.choose Δ` of the `n.choose Δ * 2 ^ Δ` `Δ`-clauses are
falsified by `σ`. -/
private theorem card_kclause_falsified_eq {n Δ : ℕ} (σ : BitString n) :
    (Finset.univ.filter fun c : KClause n Δ ↦ c.eval σ = false).card = n.choose Δ := by
  classical
  have hcard : (Finset.univ.filter fun c : KClause n Δ ↦ c.eval σ = false).card =
      (Finset.powersetCard Δ (Finset.univ : Finset (Fin n))).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun c ↦
          ⟨c.1.vars, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, c.1.card_vars⟩⟩
        invFun := fun s ↦
          ⟨{ vars := s.1
             card_vars := (Finset.mem_powersetCard.mp s.2).2
             sign := fun v ↦ if v ∈ s.1 then !σ v else false
             sign_eq_false := fun v hv ↦ by simp [hv] },
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (KClause.eval_eq_false_iff _ σ).mpr fun v hv ↦ by simp [hv]⟩⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          have hf := (KClause.eval_eq_false_iff c σ).mp (Finset.mem_filter.mp hc).2
          apply Subtype.ext
          ext v
          · rfl
          · by_cases hv : v ∈ c.vars
            · simp only [hv, ↓reduceIte, hf v hv, Bool.not_not]
            · simp [hv, c.sign_eq_false v hv]
        right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext rfl }
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Finite Chvátal–Szemerédi satisfiability upper bound:
`Pr_{φ ~ 𝔉(m, n, Δ)}[φ.Satisfiable] ≤ 2 ^ n * (1 - 2 ^ (-Δ)) ^ m`. -/
theorem randomCNF_satisfiable_prob_le {m n Δ : ℕ} (hΔ : Δ ≤ n) :
    ((randomCNF m n Δ hΔ).toOuterMeasure { φ | φ.Satisfiable }).toReal ≤
      (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(Δ : ℝ))) ^ m := by
  classical
  let _ : Nonempty (KClause n Δ) := KClause.nonempty_of_le hΔ
  have hsingle : ∀ σ : BitString n,
      ((randomCNF m n Δ hΔ).toOuterMeasure { φ | ∀ i : Fin m, (φ i).eval σ = true }).toReal =
        (1 - (2 : ℝ) ^ (-(Δ : ℝ))) ^ m := by
    intro σ
    rw [toOuterMeasure_randomCNF_toReal]
    let goodC : Finset (KClause n Δ) := Finset.univ.filter fun c ↦ c.eval σ = true
    have hgood_card : goodC.card = n.choose Δ * 2 ^ Δ - n.choose Δ := by
      have hdisj : Disjoint goodC (Finset.univ.filter fun c : KClause n Δ ↦ c.eval σ = false) := by
        rw [Finset.disjoint_left]
        intro c h1 h2
        have hb1 := (Finset.mem_filter.mp h1).2
        have hb2 := (Finset.mem_filter.mp h2).2
        rw [hb1] at hb2
        exact Bool.noConfusion hb2
      have hunion : goodC ∪ (Finset.univ.filter fun c : KClause n Δ ↦ c.eval σ = false) =
          Finset.univ := by
        ext c
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, goodC]
        cases c.eval σ <;> simp
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, KClause.card_eq, card_kclause_falsified_eq] at htot
      omega
    have hfilt_card :
        (Finset.univ.filter (p := fun φ : KCNF m n Δ ↦
            φ ∈ { φ | ∀ i : Fin m, (φ i).eval σ = true })).card = goodC.card ^ m := by
      have heq : (Finset.univ.filter (p := fun φ : KCNF m n Δ ↦
            φ ∈ { φ | ∀ i : Fin m, (φ i).eval σ = true })).card =
          Fintype.card (Fin m → goodC) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun φ i ↦ ⟨φ.1 i, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp φ.2).2 i⟩⟩
            invFun := fun f ↦ ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun i ↦ (Finset.mem_filter.mp (f i).2).2⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    trans ((goodC.card ^ m : ℕ) : ℝ) / (Fintype.card (KCNF m n Δ) : ℝ)
    · rw [hfilt_card]
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, ← div_pow]
    congr 1
    have hch : (0 : ℝ) < n.choose Δ := Nat.cast_pos.mpr (Nat.choose_pos hΔ)
    have h2 : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
    have hle : n.choose Δ ≤ n.choose Δ * 2 ^ Δ :=
      Nat.le_mul_of_pos_right _ (by positivity)
    rw [hgood_card, KClause.card_eq, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      sub_div, div_self (mul_pos hch h2).ne', Real.rpow_neg zero_le_two, Real.rpow_natCast]
    field_simp [hch.ne', h2.ne']
  have hunion : { φ : KCNF m n Δ | φ.Satisfiable } =
      ⋃ σ : BitString n, { φ : KCNF m n Δ | ∀ i : Fin m, (φ i).eval σ = true } := by
    ext φ
    simp only [Set.mem_ofPred_eq, KCNF.satisfiable_iff, Set.mem_iUnion]
  rw [hunion]
  have hmeas : ((randomCNF m n Δ hΔ).toOuterMeasure
        (⋃ σ : BitString n, { φ | ∀ i : Fin m, (φ i).eval σ = true })).toReal ≤
      ∑ σ : BitString n,
        ((randomCNF m n Δ hΔ).toOuterMeasure { φ | ∀ i : Fin m, (φ i).eval σ = true }).toReal := by
    have h1 := MeasureTheory.measure_iUnion_fintype_le (μ := (randomCNF m n Δ hΔ).toOuterMeasure)
      (fun σ : BitString n ↦ { φ : KCNF m n Δ | ∀ i : Fin m, (φ i).eval σ = true })
    have h2 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _] at h2
  calc ((randomCNF m n Δ hΔ).toOuterMeasure
          (⋃ σ : BitString n, { φ | ∀ i : Fin m, (φ i).eval σ = true })).toReal
      ≤ ∑ σ : BitString n,
          ((randomCNF m n Δ hΔ).toOuterMeasure { φ | ∀ i : Fin m, (φ i).eval σ = true }).toReal :=
        hmeas
    _ = ∑ _σ : BitString n, (1 - (2 : ℝ) ^ (-(Δ : ℝ))) ^ m :=
        Finset.sum_congr rfl fun σ _ ↦ hsingle σ
    _ = (2 : ℝ) ^ n * (1 - (2 : ℝ) ^ (-(Δ : ℝ))) ^ m := by
        simp [Fintype.card_bool, Fintype.card_fin]

/-- Exponential decay form of Chvátal–Szemerédi when `m ≥ ln 2 · 2 ^ Δ · n`. -/
theorem randomCNF_satisfiable_prob_le_exp {m n Δ : ℕ} (hΔ : Δ ≤ n)
    (hm : Real.log 2 * (2 : ℝ) ^ Δ * n ≤ m) :
    ((randomCNF m n Δ hΔ).toOuterMeasure { φ | φ.Satisfiable }).toReal ≤
      Real.exp (-(Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * n) := by
  have hbase := randomCNF_satisfiable_prob_le (m := m) hΔ
  set p : ℝ := (2 : ℝ) ^ (-(Δ : ℝ))
  have hp0 : 0 ≤ p := Real.rpow_nonneg zero_le_two _
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h1p : (1 - p) ^ m ≤ Real.exp (-(m : ℝ) * (p + p ^ 2 / 2)) := by
    calc (1 - p) ^ m
        ≤ (Real.exp (-p - p ^ 2 / 2)) ^ m :=
          pow_le_pow_left₀ (sub_nonneg.mpr hp1) (one_sub_le_exp_neg_sub_sq_div_two hp0) m
      _ = Real.exp (-(m : ℝ) * (p + p ^ 2 / 2)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have h2n : (2 : ℝ) ^ n = Real.exp (Real.log 2 * n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
  calc ((randomCNF m n Δ hΔ).toOuterMeasure { φ | φ.Satisfiable }).toReal
      ≤ (2 : ℝ) ^ n * (1 - p) ^ m := hbase
    _ ≤ Real.exp (Real.log 2 * n) * Real.exp (-(m : ℝ) * (p + p ^ 2 / 2)) := by
        rw [h2n]
        exact mul_le_mul_of_nonneg_left h1p (Real.exp_pos _).le
    _ = Real.exp (Real.log 2 * n - m * p - m * p ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(Real.log 2 / 2) * p * n) := by
        apply Real.exp_le_exp.mpr
        have hmp : Real.log 2 * n ≤ (m : ℝ) * p := by
          have hinv : (2 : ℝ) ^ Δ * p = 1 := by
            dsimp only [p]
            rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, mul_inv_cancel₀ (by positivity)]
          have h1 := mul_le_mul_of_nonneg_right hm hp0
          calc Real.log 2 * n = Real.log 2 * ((2 : ℝ) ^ Δ * p) * n := by rw [hinv, mul_one]
            _ = Real.log 2 * (2 : ℝ) ^ Δ * n * p := by ring
            _ ≤ m * p := h1
        have hmp2 : (Real.log 2 / 2) * p * n ≤ (m : ℝ) * p ^ 2 / 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hmp hp0]
        linarith

/-- **Chvátal–Szemerédi Theorem (`th:unsat-ch-sz`, Section 1.1)**:
For any fixed width `Δ` (in particular `Δ ≥ 3`) and clause count `m n ≥ ln 2 · 2 ^ Δ · n`, a random
formula `φ ~ 𝔉(m n, n, Δ)` is unsatisfiable with probability tending to `1` as `n → ∞`. -/
theorem chvatal_szemeredi_unsat_whp (Δ : ℕ) (m : ℕ → ℕ)
    (hm : ∀ᶠ n : ℕ in atTop, Real.log 2 * (2 : ℝ) ^ Δ * n ≤ m n) :
    Tendsto
      (fun n : ℕ ↦
        if h : Δ ≤ n then
          ((randomCNF (m n) n Δ h).toOuterMeasure { φ | ¬φ.Satisfiable }).toReal
        else 1)
      atTop (𝓝 1) := by
  have hc_pos : 0 < (Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) :=
    mul_pos (half_pos (Real.log_pos one_lt_two)) (Real.rpow_pos_of_pos two_pos _)
  have hlower : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-((Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * n)))
      atTop (𝓝 1) := by
    have hmul : Tendsto (fun n : ℕ ↦ -((Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * (n : ℝ)))
        atTop atBot := by
      have h1 : Tendsto (fun n : ℕ ↦ ((Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ))) * (n : ℝ))
          atTop atTop :=
        Tendsto.const_mul_atTop hc_pos tendsto_natCast_atTop_atTop
      exact tendsto_neg_atTop_atBot.comp h1
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-((Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * n)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hmul
    simpa using tendsto_const_nhds.sub hexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop Δ, hm] with n hn hmn
    simp only [hn, ↓reduceDIte]
    have hcompl := PMF.toOuterMeasure_toReal_add_compl (randomCNF (m n) n Δ hn)
      { φ : KCNF (m n) n Δ | φ.Satisfiable }
    have hsat := randomCNF_satisfiable_prob_le_exp hn hmn
    have heq : { φ : KCNF (m n) n Δ | ¬φ.Satisfiable } =
        { φ : KCNF (m n) n Δ | φ.Satisfiable }ᶜ := rfl
    rw [heq]
    have hexp_eq : -((Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * n) =
        -(Real.log 2 / 2) * (2 : ℝ) ^ (-(Δ : ℝ)) * n := by ring
    rw [hexp_eq]
    linarith
  · refine Eventually.of_forall fun n ↦ ?_
    by_cases h : Δ ≤ n
    · simp only [h, ↓reduceDIte]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)
    · simp [h]

end ChvatalSzemeredi

/-! ### Random bipartite graph expansion (`lm:exp-parameters`) -/

section RandomExpander

/-- Probability under `randomCNF m n Δ` that every clause in `S` has all its variables inside `T`
equals `(C(|T|, Δ) / C(n, Δ)) ^ |S|`. -/
private theorem randomCNF_subset_vars_prob {m n Δ : ℕ} (hΔ : Δ ≤ n)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ((randomCNF m n Δ hΔ).toOuterMeasure
        { φ : KCNF m n Δ | ∀ i ∈ S, (φ i).vars ⊆ T }).toReal =
      ((T.card.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ S.card := by
  classical
  let _ : Nonempty (KClause n Δ) := KClause.nonempty_of_le hΔ
  rw [toOuterMeasure_randomCNF_toReal]
  let goodC : Finset (KClause n Δ) := Finset.univ.filter fun c ↦ c.vars ⊆ T
  have hgood_card : goodC.card = T.card.choose Δ * 2 ^ Δ := by
    have heq : goodC.card =
        Fintype.card ((s : { s : Finset (Fin n) // s ∈ T.powersetCard Δ }) × (s.1 → Bool)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun c ↦
            ⟨⟨c.1.vars, Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_filter.mp c.2).2, c.1.card_vars⟩⟩, fun v ↦ c.1.sign v.1⟩
          invFun := fun p ↦
            ⟨{ vars := p.1.1
               card_vars := (Finset.mem_powersetCard.mp p.1.2).2
               sign := fun v ↦ if hv : v ∈ p.1.1 then p.2 ⟨v, hv⟩ else false
               sign_eq_false := fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ (hv h).elim },
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp p.1.2).1⟩⟩
          left_inv := fun ⟨c, hc⟩ ↦ by
            apply Subtype.ext
            ext v
            · rfl
            · by_cases hv : v ∈ c.vars
              · simp [hv]
              · simp [hv, c.sign_eq_false v hv]
          right_inv := fun ⟨⟨s, hs⟩, f⟩ ↦ by
            ext
            · rfl
            · simp }
    rw [heq, Fintype.card_sigma]
    have hterm : ∀ s : { s : Finset (Fin n) // s ∈ T.powersetCard Δ },
        Fintype.card (s.1 → Bool) = 2 ^ Δ := fun s ↦ by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        (Finset.mem_powersetCard.mp s.2).2]
    simp only [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe,
      Finset.card_powersetCard]
  have hfilt_card :
      (Finset.univ.filter (p := fun φ : KCNF m n Δ ↦
          φ ∈ { φ | ∀ i ∈ S, (φ i).vars ⊆ T })).card =
        goodC.card ^ S.card * (Fintype.card (KClause n Δ)) ^ (m - S.card) := by
    have heq : (Finset.univ.filter (p := fun φ : KCNF m n Δ ↦
          φ ∈ { φ | ∀ i ∈ S, (φ i).vars ⊆ T })).card =
        Fintype.card ((S → goodC) × ((Sᶜ : Finset (Fin m)) → KClause n Δ)) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun φ ↦
            (fun i ↦ ⟨φ.1 i.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp φ.2).2 i.1 i.2⟩⟩,
             fun i ↦ φ.1 i.1)
          invFun := fun fg ↦
            ⟨fun i ↦ if hi : i ∈ S then (fg.1 ⟨i, hi⟩).1 else fg.2 ⟨i, Finset.mem_compl.mpr hi⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by
                simp only [hi, ↓reduceDIte]
                exact (Finset.mem_filter.mp (fg.1 ⟨i, hi⟩).2).2⟩⟩
          left_inv := fun ⟨φ, hφ⟩ ↦ by
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ S <;> simp [hi]
          right_inv := fun ⟨f, g⟩ ↦ by
            apply Prod.ext
            · funext i; apply Subtype.ext; simp [i.2]
            · funext i; simp [Finset.mem_compl.mp i.2] }
    rw [heq, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
  have hS_le : S.card ≤ m := by simpa using Finset.card_le_univ S
  have hpow_m : (Fintype.card (KClause n Δ) : ℝ) ^ m =
      (Fintype.card (KClause n Δ) : ℝ) ^ S.card *
        (Fintype.card (KClause n Δ) : ℝ) ^ (m - S.card) := by
    rw [← pow_add, Nat.add_sub_of_le hS_le]
  have hpos_c : (0 : ℝ) < Fintype.card (KClause n Δ) := by
    rw [KClause.card_eq]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hΔ) (by positivity))
  trans ((goodC.card ^ S.card * (Fintype.card (KClause n Δ)) ^ (m - S.card) : ℕ) : ℝ) /
      (Fintype.card (KCNF m n Δ) : ℝ)
  · rw [hfilt_card]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, hpow_m, mul_div_mul_right _ _ (pow_pos hpos_c _).ne', ← div_pow]
  congr 1
  rw [hgood_card, KClause.card_eq]
  push_cast
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ Δ := by positivity
  field_simp [h2pos.ne']

/-- Explicit expansion threshold constant `c₀(η) = (1 / (16 * e)) ^ (2 / η)` for
`lm:exp-parameters`. -/
noncomputable def expanderRadiusConst (η : ℝ) : ℝ :=
  (1 / (16 * Real.exp 1)) ^ (2 / η)

/-- `expanderRadiusConst η` is strictly positive. -/
theorem expanderRadiusConst_pos {η : ℝ} : 0 < expanderRadiusConst η := by
  unfold expanderRadiusConst
  positivity

/-- `expanderRadiusConst η < 1` for `η > 0`. -/
theorem expanderRadiusConst_lt_one {η : ℝ} (hη : 0 < η) : expanderRadiusConst η < 1 := by
  unfold expanderRadiusConst
  have hbase_pos : 0 < 1 / (16 * Real.exp 1) := by positivity
  have hbase_lt : 1 / (16 * Real.exp 1) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_one_gt_d9]
  exact Real.rpow_lt_one hbase_pos.le hbase_lt (div_pos two_pos hη)

/-- Finite union-bound probability that `φ.graph` fails to be an `(r, Δ, (1 - η) Δ)`-expander:
whenever `0 < η < 1`, `0 < α`, `1 ≤ Δ ≤ n`, `2 ≤ η * Δ`, `m ≤ α * n * 2 ^ Δ`, and
`r ≤ expanderRadiusConst η * n / Δ`, the failure probability is at most
`∑_{s=1}^r (e * α * (1 / 4) ^ Δ) ^ s`. -/
theorem randomCNF_not_expander_prob_le {m n r Δ : ℕ} {η α : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hα : 0 < α)
    (hΔ1 : 1 ≤ Δ) (hΔn : Δ ≤ n) (hηΔ : 2 ≤ η * Δ)
    (hm : (m : ℝ) ≤ α * n * (2 : ℝ) ^ Δ)
    (hr : (r : ℝ) ≤ expanderRadiusConst η * n / Δ) :
    ((randomCNF m n Δ hΔn).toOuterMeasure
        { φ : KCNF m n Δ | ¬φ.graph.IsExpander r Δ (1 - η) }).toReal ≤
      ∑ s ∈ Finset.Icc 1 r, (Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ) ^ s := by
  classical
  have hΔpos : (0 : ℝ) < Δ := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hc0_pos : 0 < expanderRadiusConst η := expanderRadiusConst_pos
  have hc0_lt1 : expanderRadiusConst η < 1 := expanderRadiusConst_lt_one hη0
  have hcover : { φ : KCNF m n Δ | ¬φ.graph.IsExpander r Δ (1 - η) } ⊆
      ⋃ s ∈ (Finset.Icc 1 r : Set ℕ),
        { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
            ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s } := by
    intro φ hnot
    rw [Set.mem_ofPred_eq, BipartiteGraph.isExpander_iff] at hnot
    push Not at hnot
    have hdeg : ∀ i : Fin m, (φ.graph.neighbors i).card ≤ Δ := fun i ↦ by
      rw [KCNF.graph_neighbors, (φ i).card_vars]
    obtain ⟨S, hSr, hlt⟩ := hnot hdeg
    have hSpos : 1 ≤ S.card := by
      by_contra h0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      simp only [Finset.card_empty, Nat.cast_zero, mul_zero,
        BipartiteGraph.neighborsSet_empty] at hlt
      exact lt_irrefl 0 hlt
    exact Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hSpos, hSr⟩) ⟨S, rfl, hlt⟩
  have hstep_s : ∀ s ∈ Finset.Icc 1 r,
      ((randomCNF m n Δ hΔn).toOuterMeasure
        { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
            ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s }).toReal ≤
        (Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ) ^ s := by
    intro s hs
    obtain ⟨hs1, hsr⟩ := Finset.mem_Icc.mp hs
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
    set t : ℕ := Nat.floor ((1 - η) * Δ * s)
    have ht_le_real : (t : ℝ) ≤ (1 - η) * Δ * s := Nat.floor_le (by
      have : 0 ≤ 1 - η := by linarith
      positivity)
    have hΔs_le_c0n : (Δ : ℝ) * s ≤ expanderRadiusConst η * n := by
      have hr' : (r : ℝ) * Δ ≤ expanderRadiusConst η * n := by
        rwa [le_div_iff₀ hΔpos] at hr
      have hsrR : (s : ℝ) ≤ r := Nat.cast_le.mpr hsr
      nlinarith
    have ht_le_n : t ≤ n := by
      have h1 : (t : ℝ) ≤ n := by
        calc (t : ℝ) ≤ (1 - η) * Δ * s := ht_le_real
          _ ≤ 1 * (Δ * s) := by
              have : 0 ≤ (Δ : ℝ) * s := by positivity
              nlinarith
          _ ≤ expanderRadiusConst η * n := by linarith
          _ ≤ 1 * n := by nlinarith
          _ = n := one_mul _
      exact_mod_cast h1
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · have hemp : { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
            ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s } = ∅ := by
        ext φ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and,
          not_lt]
        intro S hSc
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨i, hiS⟩ := hSne
        have hge1 : 1 ≤ (φ.graph.neighborsSet S).card := by
          have hsub : (φ i).vars ⊆ φ.graph.neighborsSet S := by
            intro v hv
            rw [BipartiteGraph.mem_neighborsSet_iff]
            exact ⟨i, hiS, by simpa using hv⟩
          have hc := Finset.card_le_card hsub
          rw [(φ i).card_vars] at hc
          omega
        have hlt1 : (1 - η) * Δ * s < 1 := by
          have := Nat.lt_floor_add_one ((1 - η) * Δ * s)
          rw [show Nat.floor ((1 - η) * Δ * s) = t from rfl, ht0] at this
          simpa using this
        have hge1R : (1 : ℝ) ≤ (φ.graph.neighborsSet S).card := Nat.one_le_cast.mpr hge1
        linarith
      rw [hemp, MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity
    · let pairs : Finset (Finset (Fin m) × Finset (Fin n)) :=
        (Finset.powersetCard s (Finset.univ : Finset (Fin m))) ×ˢ
          (Finset.powersetCard t (Finset.univ : Finset (Fin n)))
      have hsub_union : { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
            ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s } ⊆
          ⋃ p ∈ (pairs : Set (Finset (Fin m) × Finset (Fin n))),
            { φ : KCNF m n Δ | ∀ i ∈ p.1, (φ i).vars ⊆ p.2 } := by
        intro φ hφ
        obtain ⟨S, hSc, hlt⟩ := hφ
        have hnb_le_t : (φ.graph.neighborsSet S).card ≤ t := by
          have hlt' : ((φ.graph.neighborsSet S).card : ℝ) < (t : ℝ) + 1 :=
            hlt.trans (Nat.lt_floor_add_one _)
          have hltN : (φ.graph.neighborsSet S).card < t + 1 := by exact_mod_cast hlt'
          omega
        obtain ⟨T, hnbT, hTc⟩ :=
          Finset.exists_superset_card_eq hnb_le_t (by simpa using ht_le_n)
        refine Set.mem_iUnion₂.mpr ⟨(S, T), Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩,
           Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTc⟩⟩, ?_⟩
        intro i hi v hv
        exact hnbT ((BipartiteGraph.mem_neighborsSet_iff _).mpr ⟨i, hi, by simpa using hv⟩)
      have hmeas_union :
          ((randomCNF m n Δ hΔn).toOuterMeasure
            { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
                ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s }).toReal ≤
          ∑ p ∈ pairs,
            ((randomCNF m n Δ hΔn).toOuterMeasure
              { φ : KCNF m n Δ | ∀ i ∈ p.1, (φ i).vars ⊆ p.2 }).toReal := by
        have h1 := ((randomCNF m n Δ hΔn).toOuterMeasure.mono hsub_union).trans
          (MeasureTheory.measure_biUnion_finset_le
            (μ := (randomCNF m n Δ hΔn).toOuterMeasure) pairs fun p ↦
            { φ : KCNF m n Δ | ∀ i ∈ p.1, (φ i).vars ⊆ p.2 })
        have h2 := ENNReal.toReal_mono
          (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) h1
        rwa [ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _] at h2
      have hterm_eq : ∀ p ∈ pairs,
          ((randomCNF m n Δ hΔn).toOuterMeasure
            { φ : KCNF m n Δ | ∀ i ∈ p.1, (φ i).vars ⊆ p.2 }).toReal =
            ((t.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := by
        intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
        rw [randomCNF_subset_vars_prob, (Finset.mem_powersetCard.mp hp1).2,
          (Finset.mem_powersetCard.mp hp2).2]
      have hsum_eq : (∑ p ∈ pairs,
          ((randomCNF m n Δ hΔn).toOuterMeasure
            { φ : KCNF m n Δ | ∀ i ∈ p.1, (φ i).vars ⊆ p.2 }).toReal) =
          (m.choose s : ℝ) * (n.choose t : ℝ) *
            ((t.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := by
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul,
          Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
      have h1_ch : (m.choose s : ℝ) ≤ (Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s) ^ s := by
        refine (choose_le_exp_mul_div_pow m hs1).trans ?_
        apply pow_le_pow_left₀ (by positivity)
        have : Real.exp 1 * (m : ℝ) ≤ Real.exp 1 * (α * n * (2 : ℝ) ^ Δ) :=
          mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
        rw [div_le_div_iff_of_pos_right hs_pos]
        linarith
      have h2_ch : (n.choose t : ℝ) ≤ (Real.exp 1 * n / t) ^ t :=
        choose_le_exp_mul_div_pow n ht_pos
      have h3_hyp : ((t.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s ≤ ((t : ℝ) / n) ^ (Δ * s) := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (choose_div_choose_le_div_pow ht_le_n hΔn) s
      have ht_posR : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
      have ht_le_Δs : t ≤ Δ * s := by
        have h1 : (t : ℝ) ≤ Δ * s := ht_le_real.trans (by
          have : 0 ≤ (Δ : ℝ) * s := by positivity
          nlinarith)
        exact_mod_cast h1
      have hcancel : (Real.exp 1 * n / t) ^ t * ((t : ℝ) / n) ^ (Δ * s) =
          (Real.exp 1) ^ t * ((t : ℝ) / n) ^ (Δ * s - t) := by
        have hsplit : ((t : ℝ) / n) ^ (Δ * s) =
            ((t : ℝ) / n) ^ t * ((t : ℝ) / n) ^ (Δ * s - t) := by
          rw [← pow_add, Nat.add_sub_of_le ht_le_Δs]
        rw [hsplit, ← mul_assoc, ← mul_pow]
        congr 2
        field_simp [ht_posR.ne', hn_pos.ne']
      have hexp_t : (Real.exp 1) ^ t ≤ ((Real.exp 1) ^ Δ) ^ s := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith [Real.exp_one_gt_d9]) ht_le_Δs
      have hratio_le1 : (t : ℝ) / n ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast ht_le_n
      have hratio_le_Δs : (t : ℝ) / n ≤ (Δ : ℝ) * s / n := by
        rw [div_le_div_iff_of_pos_right hn_pos]
        exact_mod_cast ht_le_Δs
      have hΔs_div_pos : 0 < (Δ : ℝ) * s / n := by positivity
      have hΔs_div_le_c0 : (Δ : ℝ) * s / n ≤ expanderRadiusConst η := by
        rwa [div_le_iff₀ hn_pos]
      have hsub_ge : η * Δ * s ≤ ((Δ * s - t : ℕ) : ℝ) := by
        rw [Nat.cast_sub ht_le_Δs, Nat.cast_mul]
        linarith
      have hratio_pow : ((t : ℝ) / n) ^ (Δ * s - t) ≤
          (((Δ : ℝ) * s / n) ^ (η * Δ)) ^ s := by
        have h1 : ((t : ℝ) / n) ^ (Δ * s - t) ≤ ((t : ℝ) / n) ^ (η * Δ * s) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (div_pos ht_posR hn_pos) hratio_le1 hsub_ge
        have h2 : ((t : ℝ) / n) ^ (η * Δ * s) ≤ ((Δ : ℝ) * s / n) ^ (η * Δ * s) :=
          Real.rpow_le_rpow (by positivity) hratio_le_Δs (by positivity)
        have h3 : ((Δ : ℝ) * s / n) ^ (η * Δ * s) = (((Δ : ℝ) * s / n) ^ (η * Δ)) ^ s := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΔs_div_pos.le]
        exact h1.trans (h2.trans_eq h3)
      have hbase_le :
          Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s * (Real.exp 1) ^ Δ *
            ((Δ : ℝ) * s / n) ^ (η * Δ) ≤
          Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ := by
        have hrew : ((Δ : ℝ) * s / n) ^ (η * Δ) =
            ((Δ : ℝ) * s / n) * ((Δ : ℝ) * s / n) ^ (η * Δ - 1) := by
          conv_lhs => rw [show η * Δ = 1 + (η * Δ - 1) by ring]
          rw [Real.rpow_add hΔs_div_pos, Real.rpow_one]
        have hpow_c0 : ((Δ : ℝ) * s / n) ^ (η * Δ - 1) ≤ (1 / (16 * Real.exp 1)) ^ Δ := by
          have h1 : ((Δ : ℝ) * s / n) ^ (η * Δ - 1) ≤ (expanderRadiusConst η) ^ (η * Δ - 1) :=
            Real.rpow_le_rpow hΔs_div_pos.le hΔs_div_le_c0 (by linarith)
          have h2 : (expanderRadiusConst η) ^ (η * Δ - 1) ≤
              (expanderRadiusConst η) ^ (η * Δ / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hc0_pos hc0_lt1.le (by linarith)
          have h3 : (expanderRadiusConst η) ^ (η * Δ / 2) = (1 / (16 * Real.exp 1)) ^ Δ := by
            unfold expanderRadiusConst
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
            congr 1
            field_simp [hη0.ne']
          exact h1.trans (h2.trans_eq h3)
        have hΔ_le_2pow : (Δ : ℝ) ≤ (2 : ℝ) ^ Δ := by
          exact_mod_cast Nat.lt_two_pow_self.le
        calc Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s * (Real.exp 1) ^ Δ *
              ((Δ : ℝ) * s / n) ^ (η * Δ)
            = Real.exp 1 * α * (2 : ℝ) ^ Δ * (Real.exp 1) ^ Δ * Δ *
                ((Δ : ℝ) * s / n) ^ (η * Δ - 1) := by
              rw [hrew]
              field_simp [hs_pos.ne', hn_pos.ne']
          _ ≤ Real.exp 1 * α * (2 : ℝ) ^ Δ * (Real.exp 1) ^ Δ * Δ *
                (1 / (16 * Real.exp 1)) ^ Δ :=
              mul_le_mul_of_nonneg_left hpow_c0 (by positivity)
          _ = Real.exp 1 * α * Δ * (1 / 8 : ℝ) ^ Δ := by
              have h1 : (2 : ℝ) ^ Δ * (Real.exp 1) ^ Δ * (1 / (16 * Real.exp 1)) ^ Δ =
                  (1 / 8 : ℝ) ^ Δ := by
                rw [← mul_pow, ← mul_pow]
                congr 1
                field_simp [(Real.exp_pos 1).ne']
                norm_num
              calc Real.exp 1 * α * (2 : ℝ) ^ Δ * (Real.exp 1) ^ Δ * Δ *
                    (1 / (16 * Real.exp 1)) ^ Δ
                  = Real.exp 1 * α * Δ *
                      ((2 : ℝ) ^ Δ * (Real.exp 1) ^ Δ * (1 / (16 * Real.exp 1)) ^ Δ) := by ring
                _ = Real.exp 1 * α * Δ * (1 / 8 : ℝ) ^ Δ := by rw [h1]
          _ ≤ Real.exp 1 * α * (2 : ℝ) ^ Δ * (1 / 8 : ℝ) ^ Δ := by
              gcongr
          _ = Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ := by
              rw [mul_assoc (Real.exp 1 * α), ← mul_pow]
              norm_num
      calc ((randomCNF m n Δ hΔn).toOuterMeasure
            { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
                ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s }).toReal
          ≤ (m.choose s : ℝ) * (n.choose t : ℝ) *
              ((t.choose Δ : ℝ) / (n.choose Δ : ℝ)) ^ s := by linarith [hmeas_union, hsum_eq]
        _ ≤ (Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s) ^ s *
              ((Real.exp 1 * n / t) ^ t * ((t : ℝ) / n) ^ (Δ * s)) := by
            rw [mul_assoc]
            exact mul_le_mul h1_ch (mul_le_mul h2_ch h3_hyp (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = (Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s) ^ s *
              ((Real.exp 1) ^ t * ((t : ℝ) / n) ^ (Δ * s - t)) := by rw [hcancel]
        _ ≤ (Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s) ^ s *
              (((Real.exp 1) ^ Δ) ^ s * (((Δ : ℝ) * s / n) ^ (η * Δ)) ^ s) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hexp_t hratio_pow (by positivity) (by positivity)) (by positivity)
        _ = (Real.exp 1 * α * n * (2 : ℝ) ^ Δ / s * (Real.exp 1) ^ Δ *
              ((Δ : ℝ) * s / n) ^ (η * Δ)) ^ s := by
            rw [← mul_pow, ← mul_pow]; congr 1; ring
        _ ≤ (Real.exp 1 * α * (1 / 4 : ℝ) ^ Δ) ^ s :=
            pow_le_pow_left₀ (by positivity) hbase_le s
  have hmeas_top :
      ((randomCNF m n Δ hΔn).toOuterMeasure
        { φ : KCNF m n Δ | ¬φ.graph.IsExpander r Δ (1 - η) }).toReal ≤
      ∑ s ∈ Finset.Icc 1 r,
        ((randomCNF m n Δ hΔn).toOuterMeasure
          { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
              ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s }).toReal := by
    have h1 := ((randomCNF m n Δ hΔn).toOuterMeasure.mono hcover).trans
      (MeasureTheory.measure_biUnion_finset_le
        (μ := (randomCNF m n Δ hΔn).toOuterMeasure) (Finset.Icc 1 r) fun s ↦
        { φ : KCNF m n Δ | ∃ S : Finset (Fin m), S.card = s ∧
            ((φ.graph.neighborsSet S).card : ℝ) < (1 - η) * Δ * s })
    have h2 := ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _) h1
    rwa [ENNReal.toReal_sum fun _ _ ↦ PMF.toOuterMeasure_ne_top _ _] at h2
  exact hmeas_top.trans (Finset.sum_le_sum hstep_s)

/-- **Random bipartite graph expansion (`lm:exp-parameters`, Section 2)**:
For any `0 < η < 1`, `0 < α`, `0 < c`, asymptotic width `c * log₂ n ≤ Δ n ≤ n`, clause count
`m n ≤ α * n * 2 ^ (Δ n)`, and `r n = ⌊expanderRadiusConst η * n / Δ n⌋₊`, the incidence graph
`φ.graph` of `φ ~ 𝔉(m n, n, Δ n)` is an `(r n, Δ n, (1 - η) Δ n)`-expander with probability
tending to `1` as `n → ∞`. -/
theorem random_bipartite_graph_expander_whp {η α c : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hα : 0 < α) (hc : 0 < c) (Δ m : ℕ → ℕ)
    (hΔ_lo : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 (n : ℝ) ≤ Δ n)
    (hΔ_hi : ∀ n, Δ n ≤ n)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ α * n * (2 : ℝ) ^ (Δ n)) :
    Tendsto
      (fun n : ℕ ↦
        ((randomCNF (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
          { φ | φ.graph.IsExpander (Nat.floor (expanderRadiusConst η * n / Δ n)) (Δ n)
            (1 - η) }).toReal)
      atTop (𝓝 1) := by
  have hΔ_atTop : Tendsto (fun n : ℕ ↦ (Δ n : ℝ)) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ c * Real.logb 2 (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) atTop atTop :=
        Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop
      exact Tendsto.const_mul_atTop hc (h1.comp tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop hΔ_lo hlog
  have hq_zero : Tendsto (fun n : ℕ ↦ 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ (Δ n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hΔ_nat : Tendsto Δ atTop atTop := by
        rw [tendsto_atTop_atTop] at hΔ_atTop ⊢
        intro b
        obtain ⟨N, hN⟩ := hΔ_atTop b
        exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
      exact h1.comp hΔ_nat
    simpa using hpow.const_mul (2 * Real.exp 1 * α)
  have hlower : Tendsto (fun n : ℕ ↦ 1 - 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hq_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · have hev1 : ∀ᶠ n : ℕ in atTop, max 1 (2 / η) ≤ (Δ n : ℝ) :=
      hΔ_atTop.eventually_ge_atTop (max 1 (2 / η))
    have hev2 : ∀ᶠ n : ℕ in atTop, 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) ≤ 1 :=
      hq_zero.eventually (Iic_mem_nhds zero_lt_one)
    filter_upwards [hev1, hev2, hm] with n hΔbig hqsmall hmn
    have hΔ1 : 1 ≤ Δ n := by
      have : (1 : ℝ) ≤ Δ n := (le_max_left _ _).trans hΔbig
      exact_mod_cast this
    have hηΔ : 2 ≤ η * Δ n := by
      have : 2 / η ≤ Δ n := (le_max_right _ _).trans hΔbig
      rwa [div_le_iff₀ hη0, mul_comm] at this
    have hr : (Nat.floor (expanderRadiusConst η * n / Δ n) : ℝ) ≤
        expanderRadiusConst η * n / Δ n :=
      Nat.floor_le (div_nonneg (mul_nonneg expanderRadiusConst_pos.le (Nat.cast_nonneg n))
        (Nat.cast_nonneg _))
    have hfail := randomCNF_not_expander_prob_le hη0 hη1 hα hΔ1 (hΔ_hi n) hηΔ hmn hr
    have hq_le : Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) ≤ 1 / 2 := by linarith
    have hfail2 : ((randomCNF (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
        { φ | ¬φ.graph.IsExpander (Nat.floor (expanderRadiusConst η * n / Δ n)) (Δ n)
          (1 - η) }).toReal ≤ 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) := by
      calc _ ≤ ∑ s ∈ Finset.Icc 1 (Nat.floor (expanderRadiusConst η * n / Δ n)),
                (Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) ^ s := hfail
        _ ≤ 2 * (Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n)) :=
              sum_Icc_pow_le_two_mul (by positivity) hq_le
        _ = 2 * Real.exp 1 * α * (1 / 4 : ℝ) ^ (Δ n) := by ring
    have hcompl := PMF.toOuterMeasure_toReal_add_compl (randomCNF (m n) n (Δ n) (hΔ_hi n))
      { φ | φ.graph.IsExpander (Nat.floor (expanderRadiusConst η * n / Δ n)) (Δ n) (1 - η) }
    have hceq : { φ : KCNF (m n) n (Δ n) |
          ¬φ.graph.IsExpander (Nat.floor (expanderRadiusConst η * n / Δ n)) (Δ n) (1 - η) } =
        { φ | φ.graph.IsExpander (Nat.floor (expanderRadiusConst η * n / Δ n)) (Δ n) (1 - η) }ᶜ :=
      rfl
    rw [hceq] at hfail2
    linarith
  · refine Eventually.of_forall fun n ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)

end RandomExpander

end Papers.arxiv_2507_12124
