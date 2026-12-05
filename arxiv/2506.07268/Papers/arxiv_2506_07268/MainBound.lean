module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.BaseCaseBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Bound on $\alpha(k)$ and $\beta(k)$

This module formalizes Section 4.4, Appendix A.1, **Theorem 1.3** (,
Section 1), and the accompanying corollaries in the Abstract, Section 1, and Section 5 of
Chandran, Gajjala, and Meel (`arXiv:2506.07268`):

1. **Block-scale decomposition** (`exists_blockScale_decomp`, Section 4.4, Observation 4.6,
   ): Every $k \ge 1$ decomposes as
   $k = 2^{3q^2} + \gamma \cdot 2^{q^2} + \beta < 2^{3(q+1)^2}$ with $\beta < 2^{q^2}$.
2. **Inductive splitting step** (`alpha_three_sq_add_mul_two_pow_add_le`, Section 4.4, Lemma 4.7,
   ):
   $\alpha(2^{3q^2} + \gamma \cdot 2^{q^2} + \beta) \le
   \alpha(2^{3q^2} + \beta) + \alpha(\gamma) + 1$.
3. **Small-scale numerical bound** (`ceil_half_logb_add_one_lt`, Section 4.4, Observation 4.8,
   , and Appendix A.1, ):
   $\lceil \tfrac{1}{2}\log_2 k + 1 \rceil < 20\sqrt{\log_2 k}\log_2\log_2 k$ for all
   $3 \le k \le 2^{30000}$.
4. **Main Result** (`alpha_le_twenty_sqrt_logb` and `beta_bounds_main`, Section 1, Theorem 1.3,
   ): For every $k \ge 3$,
   $$\log_2(bl(k) + 1) \le \beta(k) \le
   \min\bigl\{20\sqrt{\log_2 k}\log_2\log_2 k,\, bl(k) + 1\bigr\}.$$
5. **Corollaries** (Abstract, Section 1, Section 5): Monotone DNF realization of the upper bound
   (`exists_monotoneDNF_size_le_twenty_sqrt_logb`) and infinitely many $\Omega(\log\log k)$ hard
   instances (`exists_infinitely_many_beta_ge_loglog`).

## Main declarations

- `Papers.arxiv_2506_07268.exists_blockScale_decomp`: Section 4.4, Observation 4.6.
- `Papers.arxiv_2506_07268.alpha_three_sq_add_mul_two_pow_add_le`: Section 4.4, Lemma 4.7.
- `ceil_half_logb_add_one_lt`: Section 4.4, Observation 4.8 and Appendix A.1.
- `Papers.arxiv_2506_07268.alpha_le_twenty_sqrt_logb` and
  `Papers.arxiv_2506_07268.beta_bounds_main`: Section 1, **Theorem 1.3**.
- `Papers.arxiv_2506_07268.exists_monotoneDNF_size_le_twenty_sqrt_logb`: Monotone DNF realization
  of **Theorem 1.3**.
- `Papers.arxiv_2506_07268.exists_infinitely_many_beta_ge_loglog`: Infinitely many
  $\Omega(\log\log k)$ hard instances (Abstract, Section 1, Section 5).
-/

namespace Papers.arxiv_2506_07268

@[expose] public section

/-! ### Block-Scale Decomposition and Inductive Splitting -/

private def findBlockScale (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if 2 ^ (3 * (m + 1) ^ 2) ≤ k then m + 1 else findBlockScale k m

private lemma findBlockScale_spec (k : ℕ) (hk : 1 ≤ k) :
    ∀ m : ℕ, k < 2 ^ (3 * (m + 1) ^ 2) →
      2 ^ (3 * (findBlockScale k m) ^ 2) ≤ k ∧ k < 2 ^ (3 * (findBlockScale k m + 1) ^ 2)
  | 0, hm => by
    simp only [findBlockScale, zero_pow (by decide : 2 ≠ 0), mul_zero, pow_zero, zero_add]
    exact ⟨hk, hm⟩
  | m + 1, hm => by
    simp only [findBlockScale]
    split_ifs with hle
    · exact ⟨hle, hm⟩
    · exact findBlockScale_spec k hk m (Nat.lt_of_not_ge hle)

/-- **Observation 4.6**: For every $k \ge 1$, there exist $q, \gamma, \beta
\in \mathbb{N}$ such that $k = 2^{3q^2} + \gamma \cdot 2^{q^2} + \beta < 2^{3(q+1)^2}$ and
$\beta < 2^{q^2}$. -/
theorem exists_blockScale_decomp {k : ℕ} (hk : 1 ≤ k) :
    ∃ q γ β : ℕ,
      k = 2 ^ (3 * q ^ 2) + γ * 2 ^ (q ^ 2) + β ∧ β < 2 ^ (q ^ 2) ∧ k < 2 ^ (3 * (q + 1) ^ 2) := by
  have hk_lt : k < 2 ^ (3 * (k + 1) ^ 2) := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have hexp : k ≤ 3 * (k + 1) ^ 2 := by nlinarith
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hexp)
  obtain ⟨hq_lo, hq_hi⟩ := findBlockScale_spec k hk k hk_lt
  let q := findBlockScale k k
  let γ := (k - 2 ^ (3 * q ^ 2)) / 2 ^ (q ^ 2)
  let β := (k - 2 ^ (3 * q ^ 2)) % 2 ^ (q ^ 2)
  refine ⟨q, γ, β, ?_, Nat.mod_lt _ (Nat.two_pow_pos _), hq_hi⟩
  have hdiv : γ * 2 ^ (q ^ 2) + β = k - 2 ^ (3 * q ^ 2) := by
    dsimp [γ, β]
    rw [mul_comm]
    exact Nat.div_add_mod _ _
  change 2 ^ (3 * q ^ 2) ≤ k at hq_lo
  omega

/-- **Lemma 4.7**: For all $q, \gamma, \beta \in \mathbb{N}$,
$$\alpha(2^{3q^2} + \gamma \cdot 2^{q^2} + \beta) \le
\alpha(2^{3q^2} + \beta) + \alpha(\gamma) + 1.$$ -/
theorem alpha_three_sq_add_mul_two_pow_add_le (q γ β : ℕ) :
    alpha (2 ^ (3 * q ^ 2) + γ * 2 ^ (q ^ 2) + β) ≤ alpha (2 ^ (3 * q ^ 2) + β) + alpha γ + 1 := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · simp
  have hγ_pos : 1 ≤ γ := Nat.pos_of_ne_zero hγ0
  have hbase_pos : 1 ≤ 2 ^ (3 * q ^ 2) + β := by
    have h1 : 1 ≤ 2 ^ (3 * q ^ 2) := Nat.one_le_two_pow
    omega
  have hγpow_pos : 1 ≤ γ * 2 ^ (q ^ 2) := by
    have h1 : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
    nlinarith
  have hrew : 2 ^ (3 * q ^ 2) + γ * 2 ^ (q ^ 2) + β = (2 ^ (3 * q ^ 2) + β) + γ * 2 ^ (q ^ 2) := by
    omega
  rw [hrew]
  have hsplit1 := alpha_add_le hbase_pos (γ * 2 ^ (q ^ 2))
  have hsplit2 := alpha_add_le hγpow_pos 1
  have h2 : alpha (1 + 1) ≤ 1 := by
    have h := alpha_two_pow_mul_le 1 1
    have h2_eq : 2 ^ 1 * 1 = 1 + 1 := by norm_num
    rw [h2_eq, alpha_one] at h
    exact h
  have hlift : alpha (γ * 2 ^ (q ^ 2)) ≤ alpha γ := by
    rw [mul_comm]
    exact alpha_two_pow_mul_le (q ^ 2) γ
  omega

/-! ### Small-Scale Inequality (, Appendix A.1) -/

private lemma logb_two_three_gt_three_halves : (3 / 2 : ℝ) < Real.logb 2 (3 : ℝ) := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  calc (3 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
    _ < Real.logb 2 ((3 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_lt_logb (by norm_num) (by positivity) (by norm_num)
    _ = 2 * Real.logb 2 (3 : ℝ) := by
        rw [Real.logb_pow]
        norm_num

private lemma logb_two_three_halves_gt_half : (1 / 2 : ℝ) < Real.logb 2 (3 / 2 : ℝ) := by
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  have h1 : (1 : ℝ) = Real.logb 2 (2 : ℝ) := (Real.logb_self_eq_one (by norm_num)).symm
  have hpow2 : ((2 : ℕ) : ℝ) * Real.logb 2 (3 / 2 : ℝ) = Real.logb 2 ((3 / 2 : ℝ) ^ (2 : ℕ)) := by
    rw [Real.logb_pow]
  rw [show (2 : ℝ) * Real.logb 2 (3 / 2 : ℝ) = ((2 : ℕ) : ℝ) * Real.logb 2 (3 / 2 : ℝ) by norm_num,
    hpow2, h1]
  refine Real.logb_lt_logb (by norm_num) (by norm_num) ?_
  norm_num

private lemma half_x_add_two_lt_twenty_sqrt_logb {x : ℝ} (hx_lo : (3 / 2 : ℝ) ≤ x)
    (hx_hi : x ≤ 30000) :
    (1 / 2 : ℝ) * x + 2 < 20 * Real.sqrt x * Real.logb 2 x := by
  by_cases h2 : x ≤ 2
  · have hsqrt : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog : (1 / 2 : ℝ) ≤ Real.logb 2 x :=
      le_trans (le_of_lt logb_two_three_halves_gt_half)
        (Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx_lo)
    have hprod : 20 * (1 : ℝ) * (1 / 2 : ℝ) ≤ 20 * Real.sqrt x * Real.logb 2 x := by
      nlinarith [Real.sqrt_nonneg x]
    linarith
  by_cases h16 : x ≤ 16
  · have hsqrt : (1 : ℝ) ≤ Real.sqrt x := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog : (1 : ℝ) ≤ Real.logb 2 x := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hprod : 20 * (1 : ℝ) * (1 : ℝ) ≤ 20 * Real.sqrt x * Real.logb 2 x := by
      nlinarith [Real.sqrt_nonneg x]
    linarith
  by_cases h256 : x ≤ 256
  · have hsqrt : (4 : ℝ) ≤ Real.sqrt x := by
      have h4 : (4 : ℝ) = Real.sqrt 16 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog : (4 : ℝ) ≤ Real.logb 2 x := by
      have h4 : (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h4]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hprod : 20 * (4 : ℝ) * (4 : ℝ) ≤ 20 * Real.sqrt x * Real.logb 2 x := by
      nlinarith [Real.sqrt_nonneg x]
    linarith
  by_cases h4096 : x ≤ 4096
  · have hsqrt : (16 : ℝ) ≤ Real.sqrt x := by
      have h16' : (16 : ℝ) = Real.sqrt 256 := by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h16']
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog : (8 : ℝ) ≤ Real.logb 2 x := by
      have h8 : (8 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (8 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h8]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hprod : 20 * (16 : ℝ) * (8 : ℝ) ≤ 20 * Real.sqrt x * Real.logb 2 x := by
      nlinarith [Real.sqrt_nonneg x]
    linarith
  · have hsqrt : (64 : ℝ) ≤ Real.sqrt x := by
      have h64 : (64 : ℝ) = Real.sqrt 4096 := by
        rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h64]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog : (12 : ℝ) ≤ Real.logb 2 x := by
      have h12 : (12 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (12 : ℕ)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        ring
      rw [h12]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hprod : 20 * (64 : ℝ) * (12 : ℝ) ≤ 20 * Real.sqrt x * Real.logb 2 x := by
      nlinarith [Real.sqrt_nonneg x]
    linarith

/-- **Observation 4.8 & Appendix A.1**:
For every integer $3 \le k \le 2^{30000}$,
$$\bigl\lceil \tfrac{1}{2}\log_2 k + 1 \bigr\rceil < 20\sqrt{\log_2 k}\,\log_2(\log_2 k).$$ -/
lemma ceil_half_logb_add_one_lt {k : ℕ} (hk3 : 3 ≤ k) (hk_hi : k ≤ 2 ^ 30000) :
    (⌈(1 / 2 : ℝ) * Real.logb 2 (k : ℝ) + 1⌉₊ : ℝ) <
      20 * Real.sqrt (Real.logb 2 (k : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hx_lo : (3 / 2 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
    refine le_trans (le_of_lt logb_two_three_gt_three_halves) ?_
    refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
    exact_mod_cast hk3
  have hx_hi : Real.logb 2 (k : ℝ) ≤ 30000 := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (30000 : ℕ) := by exact_mod_cast hk_hi
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hk_pos hk_le
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  have hceil : (⌈(1 / 2 : ℝ) * Real.logb 2 (k : ℝ) + 1⌉₊ : ℝ) <
      ((1 / 2 : ℝ) * Real.logb 2 (k : ℝ) + 1) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith [half_x_add_two_lt_twenty_sqrt_logb hx_lo hx_hi]

/-! ### Main Theorem -/

private lemma base_term_le_q_loglogk {q : ℕ} (hq : 100 ≤ q) {x : ℝ}
    (hx_lo : 3 * (q : ℝ) ^ 2 ≤ x) :
    ((q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 8) ≤
      (q : ℝ) * Real.logb 2 x := by
  have hq_r : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_ge6 : (6 : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    have h6 : (6 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (6 : ℕ)) := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      ring
    rw [h6]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  have hceil_q : (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) ≤ Real.logb 2 (q : ℝ) + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by linarith))
  have hbase_le :
      ((q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 8) ≤
      2 * (q : ℝ) * Real.logb 2 (q : ℝ) := by
    nlinarith
  have h2logq_le : 2 * Real.logb 2 (q : ℝ) ≤ Real.logb 2 x := by
    have hsq : 2 * Real.logb 2 (q : ℝ) = Real.logb 2 ((q : ℝ) ^ (2 : ℕ)) := by
      rw [Real.logb_pow]
      push_cast
      ring
    rw [hsq]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
  nlinarith

/-- **Theorem 1.3** (, upper bound on $\alpha(k)$):
For every integer $k \ge 3$,
$$\alpha(k) \le 20\sqrt{\log_2 k}\,\log_2(\log_2 k).$$ -/
theorem alpha_le_twenty_sqrt_logb :
    ∀ k : ℕ, 3 ≤ k →
      (alpha k : ℝ) ≤ 20 * Real.sqrt (Real.logb 2 (k : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk3
    obtain ⟨q, γ, β, hk_eq, hβ_lt, hk_hi⟩ := exists_blockScale_decomp (by omega : 1 ≤ k)
    by_cases hq100 : q < 100
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hx_lo : (3 / 2 : ℝ) ≤ Real.logb 2 (k : ℝ) := by
        refine le_trans (le_of_lt logb_two_three_gt_three_halves) ?_
        refine Real.logb_le_logb_of_le (by norm_num) (by norm_num) ?_
        exact_mod_cast hk3
      have hx_hi : Real.logb 2 (k : ℝ) ≤ 30000 := by
        have hk_le_r : (k : ℝ) ≤ (2 : ℝ) ^ (3 * (q + 1) ^ 2) := by
          exact_mod_cast le_of_lt hk_hi
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hk_pos hk_le_r
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
        push_cast at hlog
        have hq_nat : 3 * (q + 1) ^ 2 ≤ 30000 := by
          have hq99 : q ≤ 99 := Nat.le_pred_of_lt hq100
          have hq100' : q + 1 ≤ 100 := Nat.succ_le_succ hq99
          have hsq : (q + 1) ^ 2 ≤ 10000 := by
            calc (q + 1) ^ 2 = (q + 1) * (q + 1) := sq (q + 1)
              _ ≤ 100 * 100 := Nat.mul_le_mul hq100' hq100'
              _ = 10000 := rfl
          exact Nat.mul_le_mul_left 3 hsq
        have hq_exp : ((3 * (q + 1) ^ 2 : ℕ) : ℝ) ≤ 30000 := by exact_mod_cast hq_nat
        push_cast at hq_exp
        linarith
      have hα_le : (alpha k : ℝ) ≤ (1 / 2 : ℝ) * Real.logb 2 (k : ℝ) + 2 := by
        have hbc := blockCount_le_half_log_add_one (by omega : 1 ≤ k)
        have hα := alpha_le_blockCount_add_one k
        have hnat : alpha k ≤ Nat.log 2 k / 2 + 2 := by omega
        have hcast : (alpha k : ℝ) ≤ ((Nat.log 2 k / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast hnat
        have hdiv_r : 2 * ((Nat.log 2 k / 2 : ℕ) : ℝ) ≤ (Nat.log 2 k : ℝ) := by
          exact_mod_cast Nat.mul_div_le (Nat.log 2 k) 2
        have hlog_le : (Nat.log 2 k : ℝ) ≤ Real.logb 2 (k : ℝ) := by
          have hpow : (2 : ℝ) ^ Nat.log 2 k ≤ (k : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
          have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
          linarith
        linarith
      exact le_trans hα_le (le_of_lt (half_x_add_two_lt_twenty_sqrt_logb hx_lo hx_hi))
    · have hq : 100 ≤ q := by omega
      have hq_r : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk_ge_pow : (2 : ℝ) ^ (3 * q ^ 2) ≤ (k : ℝ) := by
        have h1 : 2 ^ (3 * q ^ 2) ≤ k := by omega
        exact_mod_cast h1
      have hx_ge_3q2 : 3 * (q : ℝ) ^ 2 ≤ Real.logb 2 (k : ℝ) := by
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hk_ge_pow
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
        push_cast at hlog
        linarith
      have hx_ge_30000 : (30000 : ℝ) ≤ Real.logb 2 (k : ℝ) := by nlinarith
      have hloglogx_ge_14 : (14 : ℝ) ≤ Real.logb 2 (Real.logb 2 (k : ℝ)) := by
        have h14 : (14 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (14 : ℕ)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          ring
        rw [h14]
        exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      have hsqrt3_q_le : Real.sqrt 3 * (q : ℝ) ≤ Real.sqrt (Real.logb 2 (k : ℝ)) := by
        have h3q2 : Real.sqrt (3 * (q : ℝ) ^ 2) = Real.sqrt 3 * (q : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hq_pos)]
        rw [← h3q2]
        exact Real.sqrt_le_sqrt hx_ge_3q2
      have hbase_nat : alpha (2 ^ (3 * q ^ 2) + β) ≤
          (q + 1) * ⌈Real.logb 2 (q : ℝ)⌉₊ + 4 * q + 6 :=
        alpha_two_pow_three_sq_add_le_ceil_logb hβ_lt
      have hbase_r : (alpha (2 ^ (3 * q ^ 2) + β) : ℝ) ≤
          (q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 6 := by
        exact_mod_cast hbase_nat
      have hstep_nat := alpha_three_sq_add_mul_two_pow_add_le q γ β
      rw [← hk_eq] at hstep_nat
      by_cases hγ3 : γ < 3
      · have hαγ_le1 : alpha γ ≤ 1 := by
          rcases eq_or_ne γ 0 with rfl | hγ0
          · simp [alpha_zero]
          rcases eq_or_ne γ 1 with rfl | hγ1
          · simp [alpha_one]
          have hγ2 : γ = 2 := by omega
          subst hγ2
          have h2 : alpha (2 ^ 1 * 1) ≤ alpha 1 := alpha_two_pow_mul_le 1 1
          have h2_eq : 2 ^ 1 * 1 = 2 := by norm_num
          rw [h2_eq, alpha_one] at h2
          exact h2
        have hαk_r : (alpha k : ℝ) ≤
            (q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 8 := by
          have hnat : alpha k ≤ (q + 1) * ⌈Real.logb 2 (q : ℝ)⌉₊ + 4 * q + 8 := by
            linarith [hstep_nat, hbase_nat, hαγ_le1]
          exact_mod_cast hnat
        have hq_loglog := base_term_le_q_loglogk hq hx_ge_3q2
        have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg (Real.logb 2 (k : ℝ))]
      · have hγ_ge3 : 3 ≤ γ := by omega
        have hγ_lt_k : γ < k := by
          have h1 : 1 ≤ 2 ^ (q ^ 2) := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ (3 * q ^ 2) := Nat.one_le_two_pow
          nlinarith
        have hih := ih γ hγ_lt_k hγ_ge3
        have hγ_pos : (0 : ℝ) < (γ : ℝ) := by positivity
        have hγ_le_k : (γ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hγ_lt_k
        have hlogγ_le_logk : Real.logb 2 (γ : ℝ) ≤ Real.logb 2 (k : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hγ_pos hγ_le_k
        have hlogγ_ge1 : (1 : ℝ) ≤ Real.logb 2 (γ : ℝ) := by
          rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
            (by exact_mod_cast (by omega : 2 ≤ γ))
        have hlogγ_pos : (0 : ℝ) < Real.logb 2 (γ : ℝ) := by linarith
        have hloglogγ_le : Real.logb 2 (Real.logb 2 (γ : ℝ)) ≤ Real.logb 2 (Real.logb 2 (k : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hlogγ_pos hlogγ_le_logk
        have hγ_prod_le : (γ : ℝ) * (2 : ℝ) ^ (q ^ 2) ≤ (k : ℝ) := by
          have hnat : γ * 2 ^ (q ^ 2) ≤ k := by
            rw [hk_eq]
            exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
          exact_mod_cast hnat
        have hlogγ_add_q2 : Real.logb 2 (γ : ℝ) + (q : ℝ) ^ 2 ≤ Real.logb 2 (k : ℝ) := by
          have hmul_log :
              Real.logb 2 ((γ : ℝ) * (2 : ℝ) ^ (q ^ 2)) = Real.logb 2 (γ : ℝ) + (q : ℝ) ^ 2 := by
            rw [Real.logb_mul (ne_of_gt hγ_pos) (by positivity), Real.logb_pow,
              Real.logb_self_eq_one (by norm_num)]
            push_cast
            ring
          rw [← hmul_log]
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hγ_prod_le
        have hlogk_le_3qp1 : Real.logb 2 (k : ℝ) ≤ 3 * ((q : ℝ) + 1) ^ 2 := by
          have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ (3 * (q + 1) ^ 2) := by
            exact_mod_cast le_of_lt hk_hi
          have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hk_pos hk_le_pow
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
          push_cast at hlog
          linarith
        have hlogγ_le_21q2 : Real.logb 2 (γ : ℝ) ≤ (21 / 10 : ℝ) * (q : ℝ) ^ 2 := by
          nlinarith
        have hsqrt_logγ : Real.sqrt (Real.logb 2 (γ : ℝ)) ≤ Real.sqrt (21 / 10 : ℝ) * (q : ℝ) := by
          have h21 :
              Real.sqrt ((21 / 10 : ℝ) * (q : ℝ) ^ 2) = Real.sqrt (21 / 10 : ℝ) * (q : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hq_pos)]
          rw [← h21]
          exact Real.sqrt_le_sqrt hlogγ_le_21q2
        have hαk_r : (alpha k : ℝ) ≤
            ((q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 8) + (alpha γ : ℝ) := by
          have hnat : alpha k ≤ (q + 1) * ⌈Real.logb 2 (q : ℝ)⌉₊ + 4 * q + 8 + alpha γ := by
            linarith [hstep_nat, hbase_nat]
          exact_mod_cast hnat
        have hq_loglog := base_term_le_q_loglogk hq hx_ge_3q2
        have hih_bound : (alpha γ : ℝ) ≤
            20 * Real.sqrt (21 / 10 : ℝ) * (q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
          have h1 :
              20 * Real.sqrt (Real.logb 2 (γ : ℝ)) ≤ 20 * (Real.sqrt (21 / 10 : ℝ) * (q : ℝ)) := by
            nlinarith
          have hnonneg : 0 ≤ Real.logb 2 (Real.logb 2 (γ : ℝ)) := by
            have h1 : (0 : ℝ) = Real.logb 2 1 := (Real.logb_one).symm
            rw [h1]
            exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
          calc (alpha γ : ℝ)
              ≤ 20 * Real.sqrt (Real.logb 2 (γ : ℝ)) * Real.logb 2 (Real.logb 2 (γ : ℝ)) := hih
            _ ≤ (20 * (Real.sqrt (21 / 10 : ℝ) * (q : ℝ))) * Real.logb 2 (Real.logb 2 (γ : ℝ)) :=
                mul_le_mul_of_nonneg_right h1 hnonneg
            _ ≤ (20 * (Real.sqrt (21 / 10 : ℝ) * (q : ℝ))) * Real.logb 2 (Real.logb 2 (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hloglogγ_le (by positivity)
            _ = 20 * Real.sqrt (21 / 10 : ℝ) * (q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
                ring
        have hconst_ineq : 20 * Real.sqrt (21 / 10 : ℝ) + 1 ≤ 20 * Real.sqrt 3 := by
          have hsqrt21 : Real.sqrt (21 / 10 : ℝ) ≤ 3 / 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
            exact Real.sqrt_le_sqrt (by norm_num)
          have hsqrt3 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 5)]
            exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        calc (alpha k : ℝ)
            ≤ ((q + 1 : ℝ) * (⌈Real.logb 2 (q : ℝ)⌉₊ : ℝ) + 4 * (q : ℝ) + 8) +
                (alpha γ : ℝ) := hαk_r
          _ ≤ (q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) +
              20 * Real.sqrt (21 / 10 : ℝ) * (q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ)) :=
              add_le_add hq_loglog hih_bound
          _ = (20 * Real.sqrt (21 / 10 : ℝ) + 1) *
                ((q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))) := by
              ring
          _ ≤ (20 * Real.sqrt 3) * ((q : ℝ) * Real.logb 2 (Real.logb 2 (k : ℝ))) :=
              mul_le_mul_of_nonneg_right hconst_ineq (by positivity)
          _ = 20 * (Real.sqrt 3 * (q : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by ring
          _ ≤ 20 * Real.sqrt (Real.logb 2 (k : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
              nlinarith

/-- **Theorem 1.3 (Main Result)**: For every integer $k \ge 3$,
$$\log_2(bl(k) + 1) \le \beta(k) \le
\min\bigl\{20\sqrt{\log_2 k}\,\log_2(\log_2 k),\; bl(k) + 1\bigr\}.$$ -/
theorem beta_bounds_main {k : ℕ} (hk : 3 ≤ k) :
    Real.logb 2 ((blockCount k : ℝ) + 1) ≤ (beta k : ℝ) ∧
      (beta k : ℝ) ≤
        min (20 * Real.sqrt (Real.logb 2 (k : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)))
          ((blockCount k : ℝ) + 1) := by
  refine ⟨logb_blockCount_add_one_le_beta k, ?_⟩
  rw [le_min_iff]
  have hβ_le_α : (beta k : ℝ) ≤ (alpha k : ℝ) := by
    exact_mod_cast beta_le_alpha k
  refine ⟨le_trans hβ_le_α (alpha_le_twenty_sqrt_logb k hk), ?_⟩
  have hα_le_bl : (alpha k : ℝ) ≤ (blockCount k : ℝ) + 1 := by
    exact_mod_cast alpha_le_blockCount_add_one k
  exact le_trans hβ_le_α hα_le_bl

/-! ### Exact Power-of-Two Value and Concrete Non-Vacuity Instantiations -/

/-- For every $t \in \mathbb{N}$, $\beta(2^t) = 1$: every power of two $2^t$ is realized as the
satisfying-assignment count of a single-term DNF formula. -/
theorem beta_two_pow (t : ℕ) : beta (2 ^ t) = 1 := by
  have hupper : beta (2 ^ t) ≤ 1 := by
    calc beta (2 ^ t) ≤ alpha (2 ^ t) := beta_le_alpha (2 ^ t)
      _ = alpha (2 ^ t * 1) := by rw [mul_one]
      _ ≤ alpha 1 := alpha_two_pow_mul_le t 1
      _ = 1 := alpha_one
  have hlower : 1 ≤ beta (2 ^ t) := by
    have hlog := logb_blockCount_add_one_le_beta (2 ^ t)
    rw [blockCount_two_pow, Nat.cast_one] at hlog
    have h1 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [h1, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
    exact_mod_cast hlog
  omega

/-- Non-vacuity check on the paper's running example $k = 49 = (110001)_2$ ($bl(49) = 2$):
both the lower and upper bounds of **Theorem 1.3** hold and $1 \le \beta(49) \le 3$. -/
theorem beta_bounds_main_forty_nine :
    blockCount 49 = 2 ∧
      Real.logb 2 ((blockCount 49 : ℝ) + 1) ≤ (beta 49 : ℝ) ∧
      (beta 49 : ℝ) ≤
        min (20 * Real.sqrt (Real.logb 2 (49 : ℝ)) * Real.logb 2 (Real.logb 2 (49 : ℝ)))
          ((blockCount 49 : ℝ) + 1) := by
  have hbc49 : blockCount 49 = 2 := by
    have h3 : blockCount 3 = 1 := by
      rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, blockCount_two_mul_add_one]
      simp
    have h24 : blockCount 24 = 1 := by
      rw [show (24 : ℕ) = 2 ^ 3 * 3 by rfl, blockCount_two_pow_mul, h3]
    rw [show (49 : ℕ) = 2 * 24 + 1 by rfl, blockCount_two_mul_add_one, h24]
    simp
  exact ⟨hbc49, beta_bounds_main (by decide)⟩

/-- Non-vacuity check at the threshold $k = 3$ ($bl(3) = 1$, $\beta(3) \le 2$). -/
theorem beta_bounds_main_three :
    blockCount 3 = 1 ∧
      Real.logb 2 ((blockCount 3 : ℝ) + 1) ≤ (beta 3 : ℝ) ∧
      (beta 3 : ℝ) ≤
        min (20 * Real.sqrt (Real.logb 2 (3 : ℝ)) * Real.logb 2 (Real.logb 2 (3 : ℝ)))
          ((blockCount 3 : ℝ) + 1) := by
  have hbc3 : blockCount 3 = 1 := by
    rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, blockCount_two_mul_add_one]
    simp
  exact ⟨hbc3, beta_bounds_main (by decide)⟩

/-! ### Monotone DNF Realization and Infinitely Many Hard Instances -/

/-- Monotone DNF realization of **Theorem 1.3**: for every
$k \ge 3$, there exists a monotone DNF formula with exactly $k$ satisfying assignments
and at most $20\sqrt{\log_2 k}\,\log_2(\log_2 k)$ terms. -/
theorem exists_monotoneDNF_size_le_twenty_sqrt_logb {k : ℕ} (hk : 3 ≤ k) :
    ∃ (m : ℕ) (D : BooleanFunction.DNFFormula m),
      IsMonotoneDNF D ∧ satCountDNF D = k ∧
        (D.size : ℝ) ≤
          20 * Real.sqrt (Real.logb 2 (k : ℝ)) * Real.logb 2 (Real.logb 2 (k : ℝ)) := by
  obtain ⟨m, D, hmono, hsat, hsize⟩ := exists_monotoneDNF_of_idealGen_card k
  refine ⟨m, D, hmono, hsat, ?_⟩
  rw [hsize]
  exact alpha_le_twenty_sqrt_logb k hk

private def altBits : ℕ → ℕ
  | 0 => 0
  | m + 1 => 4 * altBits m + 1

private lemma le_altBits : ∀ m : ℕ, m ≤ altBits m
  | 0 => le_rfl
  | m + 1 => by
    have ih := le_altBits m
    simp only [altBits]
    omega

private lemma three_le_altBits {m : ℕ} (hm : 2 ≤ m) : 3 ≤ altBits m := by
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => omega
    | succ r =>
      simp only [altBits]
      omega

private lemma altBits_lt_two_pow : ∀ m : ℕ, altBits m < 2 ^ (2 * m)
  | 0 => by simp [altBits]
  | m + 1 => by
    have ih := altBits_lt_two_pow m
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      ring
    simp only [altBits]
    omega

private lemma blockCount_altBits : ∀ m : ℕ, blockCount (altBits m) = m
  | 0 => by simp [altBits]
  | m + 1 => by
    have ih := blockCount_altBits m
    have hrew : altBits (m + 1) = 2 * (2 * altBits m) + 1 := by
      simp only [altBits]
      omega
    rw [hrew, blockCount_two_mul_add_one, blockCount_two_mul, ih]
    simp

/-- Infinitely many $\Omega(\log\log k)$ hard instances (Abstract, Section 1, Section 5):
for every $N \in \mathbb{N}$, there exists $k \ge N$ with $k \ge 3$ such that
$\log_2(\tfrac{1}{2}\log_2 k + 1) \le \beta(k)$. -/
theorem exists_infinitely_many_beta_ge_loglog (N : ℕ) :
    ∃ k : ℕ, N ≤ k ∧ 3 ≤ k ∧
      Real.logb 2 (Real.logb 2 (k : ℝ) / 2 + 1) ≤ (beta k : ℝ) := by
  let m := max N 2
  let k := altBits m
  have hmN : N ≤ m := le_max_left N 2
  have hm2 : 2 ≤ m := le_max_right N 2
  have hNk : N ≤ k := le_trans hmN (le_altBits m)
  have hk3 : 3 ≤ k := three_le_altBits hm2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbc : blockCount k = m := blockCount_altBits m
  have hlog_le : Real.logb 2 (k : ℝ) ≤ 2 * (m : ℝ) := by
    have hk_le_pow : (k : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast le_of_lt (altBits_lt_two_pow m)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hk_pos hk_le_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith
  have hlog_nonneg : 0 ≤ Real.logb 2 (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h0 : (0 : ℝ) = Real.logb 2 1 := Real.logb_one.symm
    rw [h0]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1
  have harg_pos : 0 < Real.logb 2 (k : ℝ) / 2 + 1 := by linarith
  have harg_le : Real.logb 2 (k : ℝ) / 2 + 1 ≤ (blockCount k : ℝ) + 1 := by
    rw [hbc]
    linarith
  refine ⟨k, hNk, hk3, ?_⟩
  calc Real.logb 2 (Real.logb 2 (k : ℝ) / 2 + 1)
      ≤ Real.logb 2 ((blockCount k : ℝ) + 1) :=
        Real.logb_le_logb_of_le (by norm_num) harg_pos harg_le
    _ ≤ (beta k : ℝ) := logb_blockCount_add_one_le_beta k

end

end Papers.arxiv_2506_07268
