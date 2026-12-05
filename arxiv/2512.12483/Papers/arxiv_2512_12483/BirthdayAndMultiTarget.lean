module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lily Erickson, "Mage: Cracking Elliptic
   Curve Cryptography with Cross-Axis Transformers", arXiv:2512.12483,
   https://arxiv.org/abs/2512.12483. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

/-!
# Birthday Paradox Bounds and Multi-Target Compromise Formulas (`arXiv:2512.12483`)

Formalizes Section 5.1 (`main.tex:331-395`) of Lily Erickson,
*Mage: Cracking Elliptic Curve Cryptography with Cross-Axis Transformers* (`arXiv:2512.12483`):

- Exact combinatorial birthday collision probability on `Fin n → Fin N` via injective embeddings
  `Fin n ↪ Fin N`, proved equal to `1 - ∏_{k < n} (1 - k / N)`.
- Rigorous exponential lower bound `1 - exp(-n(n - 1) / (2N)) ≤ birthdayExactProb N n`,
  specializing at `N = 365` to the *Handbook of Applied Cryptography* formula
  `1 - exp(-n(n - 1) / 730)` (`main.tex:336`), together with verified Table 5 intervals
  (`n = 2, 5, 10, 25`) and the `50%` constant `1.17 < √(2 ln 2) < 1.18` (`main.tex:359`).
- Multi-target compromise probability `p = 1 - (1 - m / a) ^ n` (`main.tex:393`), proved exact
  on canonical finite keyspaces `Fin n → Ω`, with monotonicity, Bernoulli union upper bound
  `p ≤ n * (m / a)`, and exponential lower bound `1 - exp(-n * (m / a)) ≤ p`.
- Formal refutation of the literal population-inversion formula `n = ln(p) / ln(1 - m / a)`
  (`main.tex:392`), concrete counterexample witness, and exact repaired inverse
  `n = ln(1 - p) / ln(1 - m / a)` with discrete ceiling characterization.
-/

public section

namespace Papers.arxiv_2512_12483

/-! ### Section 5.1: Birthday Paradox (`main.tex:331-360`, Table 5) -/

/-- Exact birthday collision probability for `n` independent uniform draws from `N` equally likely
outcomes: `1 - N.descFactorial n / N ^ n`. -/
noncomputable def birthdayExactProb (N n : ℕ) : ℝ :=
  1 - (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n

/-- *Handbook of Applied Cryptography* exponential birthday approximation (`main.tex:336` for
`N = 365`): `1 - exp(-n(n - 1) / (2N))`. -/
noncomputable def birthdayApproxProb (N n : ℕ) : ℝ :=
  1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))))

/-- Paper's truncated `50%` birthday threshold formula `1.17 * √N` (`main.tex:359`). -/
noncomputable def birthdayFiftyThreshold (N : ℝ) : ℝ :=
  (117 / 100 : ℝ) * Real.sqrt N

/-- Exact continuous `50%` birthday threshold `√(2 ln 2 · N)`. -/
noncomputable def exactFiftyThreshold (N : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log 2 * N)

/-- The number of non-injective functions `Fin n → Fin N` equals `N ^ n - N.descFactorial n`. -/
theorem card_nonInjective_fun_eq (N n : ℕ) :
    (Finset.univ.filter (fun f : Fin n → Fin N ↦ ¬ Function.Injective f)).card =
      N ^ n - Nat.descFactorial N n := by
  let e : (Fin n ↪ Fin N) ≃ {f : Fin n → Fin N // Function.Injective f} :=
    { toFun := fun g ↦ ⟨g, g.injective⟩
      invFun := fun f ↦ ⟨f.1, f.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hinj :
      (Finset.univ.filter (fun f : Fin n → Fin N ↦ Function.Injective f)).card =
        Nat.descFactorial N n := by
    rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → Fin N)))
    (p := fun f ↦ Function.Injective f)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hinj] at hsum
  omega

/-- `birthdayExactProb N n` equals the exact uniform fraction of non-injective maps
`Fin n → Fin N` when `0 < N`. -/
theorem birthdayExactProb_eq_nonInjective_ratio {N : ℕ} (hN : 0 < N) (n : ℕ) :
    birthdayExactProb N n =
      ((Finset.univ.filter (fun f : Fin n → Fin N ↦ ¬ Function.Injective f)).card : ℝ) /
        (Fintype.card (Fin n → Fin N) : ℝ) := by
  unfold birthdayExactProb
  rw [card_nonInjective_fun_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hle : Nat.descFactorial N n ≤ N ^ n := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Fin N))) (p := fun f ↦ Function.Injective f)
    have hnon := card_nonInjective_fun_eq N n
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hsum
    have hcard :
        (Finset.univ.filter (fun f : Fin n → Fin N ↦ Function.Injective f)).card =
          Nat.descFactorial N n := by
      let e : (Fin n ↪ Fin N) ≃ {f : Fin n → Fin N // Function.Injective f} :=
        { toFun := fun g ↦ ⟨g, g.injective⟩
          invFun := fun f ↦ ⟨f.1, f.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_embedding_eq,
        Fintype.card_fin, Fintype.card_fin]
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  rw [Nat.cast_sub hle]
  push_cast
  field_simp [ne_of_gt hNpos]

private lemma descFactorial_div_pow_eq_prod {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n =
      ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  by_cases hn : n ≤ N
  · induction n with
    | zero => simp
    | succ m ih =>
      have hm : m ≤ N := Nat.le_of_succ_le hn
      have hm_lt : m < N := Nat.lt_of_succ_le hn
      rw [Finset.prod_range_succ, ← ih hm, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hm, pow_succ]
      field_simp [hNne]
  · push Not at hn
    have hzero : Nat.descFactorial N n = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hn
    rw [hzero, Nat.cast_zero, zero_div]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hn) ?_
    rw [div_self hNne, sub_self]

/-- For `0 < N`, `birthdayExactProb N n` equals `1 - ∏ k ∈ Finset.range n, (1 - k / N)`. -/
theorem birthdayExactProb_eq_one_sub_prod {N : ℕ} (hN : 0 < N) (n : ℕ) :
    birthdayExactProb N n = 1 - ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) := by
  unfold birthdayExactProb
  rw [descFactorial_div_pow_eq_prod hN]

private lemma sum_range_cast_eq (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The exponential approximation `1 - exp(-n(n - 1) / (2N))` is a guaranteed lower bound on the
exact birthday collision probability for all `0 < N` and all `n : ℕ`. -/
theorem birthdayApproxProb_le_birthdayExactProb {N : ℕ} (hN : 0 < N) (n : ℕ) :
    birthdayApproxProb N n ≤ birthdayExactProb N n := by
  rw [birthdayExactProb_eq_one_sub_prod hN]
  unfold birthdayApproxProb
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hn : n ≤ N
  · have hprod_le :
        ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) ≤
          Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)))) := by
      have hterm :
          ∀ k ∈ Finset.range n,
            0 ≤ 1 - (k : ℝ) / (N : ℝ) ∧
              1 - (k : ℝ) / (N : ℝ) ≤ Real.exp (-((k : ℝ) / (N : ℝ))) := by
        intro k hk
        have hkN : (k : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast le_trans (le_of_lt (Finset.mem_range.mp hk)) hn
        refine ⟨?_, ?_⟩
        · rw [sub_nonneg, div_le_one hNpos]
          exact hkN
        · linarith [Real.add_one_le_exp (-((k : ℝ) / (N : ℝ)))]
      calc
        ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ))
            ≤ ∏ k ∈ Finset.range n, Real.exp (-((k : ℝ) / (N : ℝ))) := by
          gcongr with k hk
          · exact fun k hk ↦ (hterm k hk).1
          · exact (hterm k hk).2
        _ = Real.exp (∑ k ∈ Finset.range n, -((k : ℝ) / (N : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)))) := by
          congr 1
          rw [Finset.sum_neg_distrib]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, sum_range_cast_eq]
          ring
    linarith
  · push Not at hn
    have hzero : ∏ k ∈ Finset.range n, (1 - (k : ℝ) / (N : ℝ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hn) ?_
      rw [div_self (ne_of_gt hNpos), sub_self]
    rw [hzero]
    linarith [Real.exp_pos (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))))]

/-- Section 5.1 (`main.tex:336`): specializing `birthdayApproxProb` to `N = 365` yields
`1 - exp(-n(n - 1) / 730)`. -/
theorem birthdayApproxProb_365_eq (n : ℕ) :
    birthdayApproxProb 365 n = 1 - Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / 730)) := by
  unfold birthdayApproxProb
  norm_num

/-- Section 5.1 (`main.tex:359`): the exact 50% birthday constant `√(2 ln 2)` satisfies
`1.17 < √(2 ln 2) < 1.18`. -/
theorem sqrt_two_mul_log_two_bounds :
    (117 / 100 : ℝ) < Real.sqrt (2 * Real.log 2) ∧
      Real.sqrt (2 * Real.log 2) < (118 / 100 : ℝ) := by
  have hlo : (117 / 100 : ℝ) ^ 2 < 2 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hhi : 2 * Real.log 2 < (118 / 100 : ℝ) ^ 2 := by
    linarith [Real.log_two_lt_d9]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]
    exact hlo
  · rw [Real.sqrt_lt' (by norm_num)]
    exact hhi

/-- For `0 < N`, `birthdayApproxProb N n ≥ 1 / 2` holds if and only if
`2 * Real.log 2 * N ≤ n * (n - 1)`. -/
theorem birthdayApproxProb_ge_half_iff {N : ℕ} (hN : 0 < N) (n : ℕ) :
    (1 / 2 : ℝ) ≤ birthdayApproxProb N n ↔
      2 * Real.log 2 * (N : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  unfold birthdayApproxProb
  have hNpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  constructor
  · intro h
    have hexp : Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)))) ≤ 1 / 2 := by linarith
    have hlog : -((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))) ≤ Real.log (1 / 2) := by
      rw [← Real.log_exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))))]
      exact Real.log_le_log (Real.exp_pos _) hexp
    rw [one_div, Real.log_inv] at hlog
    have hdiv : Real.log 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) := by linarith
    rw [le_div_iff₀ hNpos] at hdiv
    linarith
  · intro h
    have hdiv : Real.log 2 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)) := by
      rw [le_div_iff₀ hNpos]
      linarith
    have hexp : Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ)))) ≤ 1 / 2 := by
      calc
        Real.exp (-((n : ℝ) * ((n : ℝ) - 1) / (2 * (N : ℝ))))
            ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
    linarith

/-- Whenever `exactFiftyThreshold N + 1 ≤ n` (with `0 < N`), the exact birthday collision
probability is at least `1 / 2`. -/
theorem birthdayExactProb_ge_half_of_threshold {N n : ℕ} (hN : 0 < N)
    (hn : exactFiftyThreshold (N : ℝ) + 1 ≤ (n : ℝ)) :
    (1 / 2 : ℝ) ≤ birthdayExactProb N n := by
  have hNnn : (0 : ℝ) ≤ 2 * Real.log 2 * (N : ℝ) := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hsq : 2 * Real.log 2 * (N : ℝ) = (exactFiftyThreshold (N : ℝ)) ^ 2 := by
    unfold exactFiftyThreshold
    exact (Real.sq_sqrt hNnn).symm
  have hth_nn : 0 ≤ exactFiftyThreshold (N : ℝ) := Real.sqrt_nonneg _
  have hquad : 2 * Real.log 2 * (N : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rw [hsq]
    nlinarith
  exact le_trans ((birthdayApproxProb_ge_half_iff hN n).mpr hquad)
    (birthdayApproxProb_le_birthdayExactProb hN n)

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    {lo hi : ℝ}
    (hlo : 1 / (1 - lo) ≤ ∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ))
    (hhi : (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) +
      x ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) ≤ 1 / (1 - hi))
    (hlo1 : lo < 1) (hhi1 : hi < 1) :
    lo ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ hi := by
  have h1lo : 0 < 1 - lo := by linarith
  have h1hi : 0 < 1 - hi := by linarith
  have hexp_lo : 1 / (1 - lo) ≤ Real.exp x :=
    le_trans hlo (Real.sum_le_exp_of_nonneg hx0 6)
  have hexp_hi : Real.exp x ≤ 1 / (1 - hi) := by
    have hb := Real.exp_bound' hx0 hx1 (by norm_num : 0 < 6)
    have hnorm :
        (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) +
            x ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * (6 : ℕ)) =
          (∑ m ∈ Finset.range 6, x ^ m / (m.factorial : ℝ)) +
            x ^ 6 * (6 + 1) / ((Nat.factorial 6 : ℝ) * 6) := by
      norm_num
    rw [hnorm] at hb
    exact le_trans hb hhi
  constructor
  · have hinv : Real.exp (-x) ≤ 1 - lo := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp x := Real.exp_pos x
      rw [inv_le_comm₀ hpos h1lo]
      simpa [one_div] using hexp_lo
    linarith
  · have hinv : 1 - hi ≤ Real.exp (-x) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp x := Real.exp_pos x
      rw [le_inv_comm₀ h1hi hpos]
      simpa [one_div] using hexp_hi
    linarith

/-- Table 5 (`main.tex:347`): for `n = 2` people, `birthdayApproxProb 365 2 ∈ [0.27%, 0.28%]`. -/
theorem birthday_table5_n2 :
    (27 / 10000 : ℝ) ≤ birthdayApproxProb 365 2 ∧
      birthdayApproxProb 365 2 ≤ (28 / 10000 : ℝ) := by
  rw [birthdayApproxProb_365_eq]
  have hx : ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) / 730 = 1 / 365 := by norm_num
  rw [hx]
  apply one_sub_exp_neg_bounds (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num

/-- Table 5 (`main.tex:348`): for `n = 5` people, `birthdayApproxProb 365 5 ∈ [2.7%, 2.8%]`. -/
theorem birthday_table5_n5 :
    (27 / 1000 : ℝ) ≤ birthdayApproxProb 365 5 ∧
      birthdayApproxProb 365 5 ≤ (28 / 1000 : ℝ) := by
  rw [birthdayApproxProb_365_eq]
  have hx : ((5 : ℕ) : ℝ) * (((5 : ℕ) : ℝ) - 1) / 730 = 2 / 73 := by norm_num
  rw [hx]
  apply one_sub_exp_neg_bounds (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num

/-- Table 5 (`main.tex:349`): for `n = 10` people, `birthdayApproxProb 365 10 ∈ [11.5%, 11.7%]`. -/
theorem birthday_table5_n10 :
    (115 / 1000 : ℝ) ≤ birthdayApproxProb 365 10 ∧
      birthdayApproxProb 365 10 ≤ (117 / 1000 : ℝ) := by
  rw [birthdayApproxProb_365_eq]
  have hx : ((10 : ℕ) : ℝ) * (((10 : ℕ) : ℝ) - 1) / 730 = 9 / 73 := by norm_num
  rw [hx]
  apply one_sub_exp_neg_bounds (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  · simp [Finset.sum_range_succ, Nat.factorial]
    norm_num

/-- Table 5 (`main.tex:350`, `main.tex:355`): for `n = 25` people,
`birthdayApproxProb 365 25 ∈ [56.0%, 56.1%]` and the exact collision probability exceeds `56%`. -/
theorem birthday_table5_n25 :
    (560 / 1000 : ℝ) ≤ birthdayApproxProb 365 25 ∧
      birthdayApproxProb 365 25 ≤ (561 / 1000 : ℝ) ∧
      (560 / 1000 : ℝ) ≤ birthdayExactProb 365 25 := by
  have happrox :
      (560 / 1000 : ℝ) ≤ birthdayApproxProb 365 25 ∧
        birthdayApproxProb 365 25 ≤ (561 / 1000 : ℝ) := by
    rw [birthdayApproxProb_365_eq]
    have hx : ((25 : ℕ) : ℝ) * (((25 : ℕ) : ℝ) - 1) / 730 = 60 / 73 := by norm_num
    rw [hx]
    apply one_sub_exp_neg_bounds (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)
    · simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    · simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
  exact ⟨happrox.1, happrox.2,
    le_trans happrox.1 (birthdayApproxProb_le_birthdayExactProb (by norm_num) 25)⟩

/-! ### Section 5.1: Multi-Target Compromise Formulas (`main.tex:384-395`) -/

/-- Section 5.1 (`main.tex:393`): probability that at least one of `n` independent targets is
contained among `m` memorized keys in a keyspace of size `a`: `1 - (1 - m / a) ^ n`. -/
noncomputable def multiTargetSolveProb (a m : ℝ) (n : ℕ) : ℝ :=
  1 - (1 - m / a) ^ n

/-- Continuous real-exponent extension of `multiTargetSolveProb` used to invert for target
population size `n : ℝ`. -/
noncomputable def multiTargetSolveProbReal (a m n : ℝ) : ℝ :=
  1 - (1 - m / a) ^ n

/-- Literal population formula printed in Section 5.1 (`main.tex:392`):
`n = ln(p) / ln(1 - m / a)`. (Refuted as an inverse of `main.tex:393` below.) -/
noncomputable def paperTargetPopFormula (a m p : ℝ) : ℝ :=
  Real.log p / Real.log (1 - m / a)

/-- Repaired population inversion formula for Section 5.1 (`main.tex:392`):
`n = ln(1 - p) / ln(1 - m / a)`. -/
noncomputable def repairedTargetPopFormula (a m p : ℝ) : ℝ :=
  Real.log (1 - p) / Real.log (1 - m / a)

/-- On any finite keyspace `Ω` with memorized subset `M : Finset Ω`, the number of `n`-target
samples `f : Fin n → Ω` hitting `M` at least once equals `|Ω| ^ n - (|Ω| - |M|) ^ n`. -/
theorem card_hit_fun_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (M : Finset Ω) (n : ℕ) :
    (Finset.univ.filter (fun f : Fin n → Ω ↦ ∃ i : Fin n, f i ∈ M)).card =
      (Fintype.card Ω) ^ n - (Fintype.card Ω - M.card) ^ n := by
  let e : (Fin n → {x : Ω // x ∉ M}) ≃ {f : Fin n → Ω // ∀ i : Fin n, f i ∉ M} :=
    { toFun := fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩
      invFun := fun f ↦ fun i ↦ ⟨f.1 i, f.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcompl_card : Fintype.card {x : Ω // x ∉ M} = Fintype.card Ω - M.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hmiss :
      (Finset.univ.filter (fun f : Fin n → Ω ↦ ¬ ∃ i : Fin n, f i ∈ M)).card =
        (Fintype.card Ω - M.card) ^ n := by
    have hfilt :
        Finset.univ.filter (fun f : Fin n → Ω ↦ ¬ ∃ i : Fin n, f i ∈ M) =
          Finset.univ.filter (fun f : Fin n → Ω ↦ ∀ i : Fin n, f i ∉ M) := by
      ext f
      simp
    rw [hfilt, ← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fun,
      Fintype.card_fin, hcompl_card]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Ω))) (p := fun f ↦ ∃ i : Fin n, f i ∈ M)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hmiss] at hsum
  omega

/-- Section 5.1 (`main.tex:393`): on any nonempty finite keyspace `Ω` with memorized subset `M`,
`multiTargetSolveProb |Ω| |M| n` equals the exact uniform probability that at least one of `n`
independent targets falls in `M`. -/
theorem multiTargetSolveProb_eq_uniform_hit_prob {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 0 < Fintype.card Ω) (M : Finset Ω) (n : ℕ) :
    multiTargetSolveProb (Fintype.card Ω : ℝ) (M.card : ℝ) n =
      ((Finset.univ.filter (fun f : Fin n → Ω ↦ ∃ i : Fin n, f i ∈ M)).card : ℝ) /
        (Fintype.card (Fin n → Ω) : ℝ) := by
  unfold multiTargetSolveProb
  rw [card_hit_fun_eq, Fintype.card_fun, Fintype.card_fin]
  have hMle : M.card ≤ Fintype.card Ω := Finset.card_le_univ M
  have hpow_le : (Fintype.card Ω - M.card) ^ n ≤ (Fintype.card Ω) ^ n :=
    Nat.pow_le_pow_left (Nat.sub_le _ _) n
  have hΩpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast hΩ
  have hΩne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hΩpos
  rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hMle]
  rw [sub_div, div_self (pow_ne_zero n hΩne), ← div_pow, sub_div, div_self hΩne]

/-- For `0 < a` and `0 ≤ m ≤ a`, `multiTargetSolveProb a m n` lies in `[0, 1]`. -/
theorem multiTargetSolveProb_mem_Icc {a m : ℝ} (ha : 0 < a) (hm0 : 0 ≤ m) (hma : m ≤ a) (n : ℕ) :
    0 ≤ multiTargetSolveProb a m n ∧ multiTargetSolveProb a m n ≤ 1 := by
  unfold multiTargetSolveProb
  have hfrac0 : 0 ≤ m / a := div_nonneg hm0 ha.le
  have hfrac1 : m / a ≤ 1 := (div_le_one ha).mpr hma
  have hbase0 : 0 ≤ 1 - m / a := by linarith
  have hbase1 : 1 - m / a ≤ 1 := by linarith
  constructor
  · have hpow : (1 - m / a) ^ n ≤ 1 := pow_le_one₀ hbase0 hbase1
    linarith
  · have hpow : 0 ≤ (1 - m / a) ^ n := pow_nonneg hbase0 n
    linarith

/-- For `0 < m < a` and `1 ≤ n`, `multiTargetSolveProb a m n` lies strictly in `(0, 1)`. -/
theorem multiTargetSolveProb_mem_Ioo {a m : ℝ} (hm0 : 0 < m) (hma : m < a) {n : ℕ} (hn : 1 ≤ n) :
    0 < multiTargetSolveProb a m n ∧ multiTargetSolveProb a m n < 1 := by
  unfold multiTargetSolveProb
  have ha : 0 < a := lt_trans hm0 hma
  have hfrac0 : 0 < m / a := div_pos hm0 ha
  have hfrac1 : m / a < 1 := (div_lt_one ha).mpr hma
  have hbase0 : 0 < 1 - m / a := by linarith
  have hbase1 : 1 - m / a < 1 := by linarith
  constructor
  · have hpow : (1 - m / a) ^ n < 1 := pow_lt_one₀ hbase0.le hbase1 (by omega)
    linarith
  · have hpow : 0 < (1 - m / a) ^ n := pow_pos hbase0 n
    linarith

/-- `multiTargetSolveProb` is monotone in the number of memorized keys `m`. -/
theorem multiTargetSolveProb_mono_m {a m₁ m₂ : ℝ} (ha : 0 < a) (hm₁ : m₁ ≤ m₂) (hm₂ : m₂ ≤ a)
    (n : ℕ) : multiTargetSolveProb a m₁ n ≤ multiTargetSolveProb a m₂ n := by
  unfold multiTargetSolveProb
  have hbase : 0 ≤ 1 - m₂ / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hm₂
  have hle : 1 - m₂ / a ≤ 1 - m₁ / a := by
    have : m₁ / a ≤ m₂ / a := div_le_div_of_nonneg_right hm₁ ha.le
    linarith
  have hpow : (1 - m₂ / a) ^ n ≤ (1 - m₁ / a) ^ n := pow_le_pow_left₀ hbase hle n
  linarith

/-- `multiTargetSolveProb` is monotone in the target population size `n`. -/
theorem multiTargetSolveProb_mono_n {a m : ℝ} (ha : 0 < a) (hm0 : 0 ≤ m) (hma : m ≤ a)
    {n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) :
    multiTargetSolveProb a m n₁ ≤ multiTargetSolveProb a m n₂ := by
  unfold multiTargetSolveProb
  have hbase0 : 0 ≤ 1 - m / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hma
  have hbase1 : 1 - m / a ≤ 1 := by
    have : 0 ≤ m / a := div_nonneg hm0 ha.le
    linarith
  have hpow : (1 - m / a) ^ n₂ ≤ (1 - m / a) ^ n₁ := pow_le_pow_of_le_one hbase0 hbase1 hn
  linarith

private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1x : 0 ≤ 1 - x := by linarith
    have hstep : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    rw [pow_succ]
    push_cast
    linarith

/-- Bernoulli / union upper bound: `multiTargetSolveProb a m n ≤ n * (m / a)`. -/
theorem multiTargetSolveProb_le_union_bound {a m : ℝ} (ha : 0 < a) (hma : m ≤ a)
    (n : ℕ) : multiTargetSolveProb a m n ≤ (n : ℝ) * (m / a) := by
  unfold multiTargetSolveProb
  have hx1 : m / a ≤ 1 := (div_le_one ha).mpr hma
  linarith [one_sub_mul_le_one_sub_pow hx1 n]

/-- Exponential lower bound: `1 - exp(-n * (m / a)) ≤ multiTargetSolveProb a m n`. -/
theorem one_sub_exp_le_multiTargetSolveProb {a m : ℝ} (ha : 0 < a) (hma : m ≤ a) (n : ℕ) :
    1 - Real.exp (-((n : ℝ) * (m / a))) ≤ multiTargetSolveProb a m n := by
  unfold multiTargetSolveProb
  have hbase0 : 0 ≤ 1 - m / a := by
    rw [sub_nonneg, div_le_one ha]
    exact hma
  have hle : 1 - m / a ≤ Real.exp (-(m / a)) := by
    linarith [Real.add_one_le_exp (-(m / a))]
  have hpow : (1 - m / a) ^ n ≤ Real.exp (-((n : ℝ) * (m / a))) := by
    calc
      (1 - m / a) ^ n ≤ (Real.exp (-(m / a))) ^ n := pow_le_pow_left₀ hbase0 hle n
      _ = Real.exp ((n : ℝ) * (-(m / a))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp (-((n : ℝ) * (m / a))) := by ring_nf
  linarith

/-- Product lower bound for `50%` compromise: if `multiTargetSolveProb a m n ≥ 1 / 2`, then
`a / 2 ≤ n * m`. -/
theorem multiTarget_half_product_lower_bound {a m : ℝ} (ha : 0 < a) (hma : m ≤ a)
    {n : ℕ} (hhalf : (1 / 2 : ℝ) ≤ multiTargetSolveProb a m n) :
    a / 2 ≤ (n : ℝ) * m := by
  have hub := le_trans hhalf (multiTargetSolveProb_le_union_bound ha hma n)
  have hmul : (1 / 2 : ℝ) * a ≤ (n : ℝ) * (m / a) * a := mul_le_mul_of_nonneg_right hub ha.le
  have hrew : (n : ℝ) * (m / a) * a = (n : ℝ) * m := by
    field_simp [ne_of_gt ha]
  linarith

/-! ### Section 5.1 (`main.tex:392`): Refutation of Literal Formula and Sharp Repair -/

private lemma one_sub_div_pos_and_log_neg {a m : ℝ} (hm0 : 0 < m) (hma : m < a) :
    0 < 1 - m / a ∧ 1 - m / a < 1 ∧ Real.log (1 - m / a) < 0 := by
  have ha : 0 < a := lt_trans hm0 hma
  have hbase_pos : 0 < 1 - m / a := by
    rw [sub_pos, div_lt_one ha]
    exact hma
  have hbase_lt1 : 1 - m / a < 1 := by
    have : 0 < m / a := div_pos hm0 ha
    linarith
  exact ⟨hbase_pos, hbase_lt1, Real.log_neg hbase_pos hbase_lt1⟩

/-- Evaluating the Section 5.1 solve-probability formula (`main.tex:393`) at the paper's literal
population formula `paperTargetPopFormula a m p = ln(p) / ln(1 - m / a)` (`main.tex:392`) yields
`1 - p` rather than `p`. -/
theorem paperTargetPopFormula_eval_eq_one_sub {a m p : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp0 : 0 < p) :
    multiTargetSolveProbReal a m (paperTargetPopFormula a m p) = 1 - p := by
  unfold multiTargetSolveProbReal paperTargetPopFormula
  obtain ⟨hbase_pos, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  rw [Real.rpow_def_of_pos hbase_pos, mul_div_cancel₀ _ (ne_of_lt hlog_neg), Real.exp_log hp0]

/-- Refutation of the literal inverse formula in Section 5.1 (`main.tex:392`): for all
`0 < m < a` and `0 < p` with `p ≠ 1 / 2`, `paperTargetPopFormula a m p` fails to satisfy
`multiTargetSolveProbReal a m n = p`. -/
theorem paperTargetPopFormula_ne_inverse {a m p : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp0 : 0 < p) (hp_half : p ≠ 1 / 2) :
    multiTargetSolveProbReal a m (paperTargetPopFormula a m p) ≠ p := by
  rw [paperTargetPopFormula_eval_eq_one_sub hm0 hma hp0]
  intro hEq
  apply hp_half
  linarith

/-- The literal formula `paperTargetPopFormula a m p` is strictly *decreasing* in the target
solve probability `p ∈ (0, 1)` (requesting a higher solve probability yields a smaller required
population). -/
theorem paperTargetPopFormula_strictAnti_p {a m p₁ p₂ : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp₁ : 0 < p₁) (hp : p₁ < p₂) :
    paperTargetPopFormula a m p₂ < paperTargetPopFormula a m p₁ := by
  unfold paperTargetPopFormula
  obtain ⟨_, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  have hlog_lt : Real.log p₁ < Real.log p₂ := Real.log_lt_log hp₁ hp
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hlog_lt (inv_lt_zero.mpr hlog_neg)

/-- Concrete unconditional counterexample witnessing the `main.tex:392` formula discrepancy:
at `a = 4`, `m = 1`, `p = 3 / 4`, `paperTargetPopFormula 4 1 (3 / 4) = 1`, which gives solve
probability `1 / 4 ≠ 3 / 4`. -/
theorem paperTargetPopFormula_counterexample :
    paperTargetPopFormula 4 1 (3 / 4) = 1 ∧
      multiTargetSolveProbReal 4 1 (paperTargetPopFormula 4 1 (3 / 4)) = 1 / 4 ∧
      multiTargetSolveProbReal 4 1 (paperTargetPopFormula 4 1 (3 / 4)) ≠ 3 / 4 := by
  have hval : paperTargetPopFormula 4 1 (3 / 4) = 1 := by
    unfold paperTargetPopFormula
    have h34 : (1 - (1 : ℝ) / 4) = 3 / 4 := by norm_num
    have hlog_ne : Real.log (3 / 4 : ℝ) ≠ 0 := ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
    rw [h34, div_self hlog_ne]
  have heval : multiTargetSolveProbReal 4 1 (paperTargetPopFormula 4 1 (3 / 4)) = 1 / 4 := by
    rw [paperTargetPopFormula_eval_eq_one_sub (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact ⟨hval, heval, by rw [heval]; norm_num⟩

/-- Sharp repaired inversion theorem for Section 5.1 (`main.tex:392-393`): for `0 < m < a` and
`p < 1`, `1 - (1 - m / a) ^ n = p` holds if and only if `n = ln(1 - p) / ln(1 - m / a)`. -/
theorem multiTargetSolveProbReal_eq_iff {a m p n : ℝ} (hm0 : 0 < m) (hma : m < a) (hp1 : p < 1) :
    multiTargetSolveProbReal a m n = p ↔ n = repairedTargetPopFormula a m p := by
  unfold multiTargetSolveProbReal repairedTargetPopFormula
  obtain ⟨hbase_pos, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  have hlog_ne : Real.log (1 - m / a) ≠ 0 := ne_of_lt hlog_neg
  have h1p : 0 < 1 - p := by linarith
  rw [Real.rpow_def_of_pos hbase_pos]
  constructor
  · intro h
    have hexp : Real.exp (Real.log (1 - m / a) * n) = 1 - p := by linarith
    have hmul : Real.log (1 - m / a) * n = Real.log (1 - p) := by
      rw [← Real.log_exp (Real.log (1 - m / a) * n), hexp]
    exact (eq_div_iff_mul_eq hlog_ne).mpr (by linarith)
  · intro hn
    rw [hn, mul_div_cancel₀ _ hlog_ne, Real.exp_log h1p]
    ring

/-- Discrete population threshold for the repaired formula: for `k : ℕ`, `0 < m < a`, and
`p < 1`, `p ≤ multiTargetSolveProb a m k` holds if and only if
`repairedTargetPopFormula a m p ≤ k`. -/
theorem multiTargetSolveProb_ge_iff_repaired {a m p : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp1 : p < 1) (k : ℕ) :
    p ≤ multiTargetSolveProb a m k ↔ repairedTargetPopFormula a m p ≤ (k : ℝ) := by
  unfold multiTargetSolveProb repairedTargetPopFormula
  obtain ⟨hbase_pos, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  have h1p : 0 < 1 - p := by linarith
  have hpow_pos : 0 < (1 - m / a) ^ k := pow_pos hbase_pos k
  constructor
  · intro h
    have hle : (1 - m / a) ^ k ≤ 1 - p := by linarith
    have hlog : (k : ℝ) * Real.log (1 - m / a) ≤ Real.log (1 - p) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hpow_pos hle
    exact (div_le_iff_of_neg hlog_neg).mpr hlog
  · intro hk
    have hlog : (k : ℝ) * Real.log (1 - m / a) ≤ Real.log (1 - p) :=
      (div_le_iff_of_neg hlog_neg).mp hk
    have hpow : (1 - m / a) ^ k ≤ 1 - p := by
      rw [← Real.exp_log hpow_pos, ← Real.exp_log h1p, Real.log_pow]
      exact Real.exp_le_exp.mpr hlog
    linarith

/-- For `0 < m < a` and `0 < p < 1`, the repaired required population is strictly positive. -/
theorem repairedTargetPopFormula_pos {a m p : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp0 : 0 < p) (hp1 : p < 1) : 0 < repairedTargetPopFormula a m p := by
  unfold repairedTargetPopFormula
  obtain ⟨_, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  exact div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith)) hlog_neg

/-- The repaired formula `repairedTargetPopFormula a m p` is strictly increasing in `p ∈ (0, 1)`. -/
theorem repairedTargetPopFormula_strictMono_p {a m p₁ p₂ : ℝ} (hm0 : 0 < m) (hma : m < a)
    (hp : p₁ < p₂) (hp₂ : p₂ < 1) :
    repairedTargetPopFormula a m p₁ < repairedTargetPopFormula a m p₂ := by
  unfold repairedTargetPopFormula
  obtain ⟨_, _, hlog_neg⟩ := one_sub_div_pos_and_log_neg hm0 hma
  have hlog_lt : Real.log (1 - p₂) < Real.log (1 - p₁) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right hlog_lt (inv_lt_zero.mpr hlog_neg)

end Papers.arxiv_2512_12483
