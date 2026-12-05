module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.RandomBlockModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# Properties of the Random Block Model `Γ(r, n, D)` (`arXiv:2511.23341`)

This module proves Proposition 4.2 of Allen, Böttcher, and Katz, *Bounds for Hypergraph
Universality* (`arXiv:2511.23341`), together with the sub-block cardinality bounds used in the
pseudorandomness and embedding stages and a counterexample to the literal constant in
Proposition 4.2(c):

- `two_le_numBlocks_eventually` and `modelprops_a`: asymptotic bounds on `N` and `Δ_{N - 1}`.
- `modelprops_b`: order bounds `100 r n ≤ |W_N| ≤ 100 · 3^{D - 1} r n`.
- `card_blockVertex_le_eventually`, `subBlockSet_card_ge_eventually`, and
  `subBlockSet_zero_card_ge_eventually`: total vertex count and sub-block lower bounds.
- `expected_edges_le_eventually`, `expected_edges_ge_eventually`, and `modelprops_c_repaired`:
  edge expectation bounds and upper Chernoff concentration with repaired constant `400`.
- `modelprops_c_literal_false`: proof that at `r = D = 2` the random block model asymptotically
  almost surely exceeds the literal Proposition 4.2(c) edge bound.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23341

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-! ### Private logarithm, degree-threshold, and asymptotic helpers -/

private lemma log2_two : log2 2 = 1 := by
  rw [log2_def, Real.logb_self_eq_one (by norm_num)]

private lemma log2_le_two_mul {x : ℝ} (hx : 0 < x) : log2 x ≤ 2 * x := by
  rw [log2_eq_div]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hle : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

private lemma log2_rpow_eq {x : ℝ} (hx : 0 < x) (y : ℝ) : log2 (x ^ y) = y * log2 x := by
  rw [log2_def, log2_def, Real.logb_rpow_eq_mul_logb_of_pos hx]

private lemma log2_pow_eq (x : ℝ) (k : ℕ) : log2 (x ^ k) = (k : ℝ) * log2 x := by
  rw [log2_def, log2_def, Real.logb_pow]

private lemma log2_mul_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  rw [log2_def, log2_def, log2_def, Real.logb_mul hx.ne' hy.ne']

private lemma log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) : log2 x < log2 y := by
  rw [log2_def, log2_def]
  exact Real.logb_lt_logb (by norm_num) hx hxy

private lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  rw [log2_def, log2_def]
  exact Real.logb_le_logb_of_le (by norm_num) hx hxy

private lemma log2_ge_of_pow_le {n m : ℕ} (h : 2 ^ m ≤ n) : (m : ℝ) ≤ log2 (n : ℝ) := by
  have hcast : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast h
  have hle := log2_le_log2 (by positivity) hcast
  rwa [log2_pow_eq, log2_two, mul_one] at hle

private lemma delta_one_eq (n D : ℕ) : delta n D 1 = (n : ℝ) ^ (1 / (D : ℝ)) := by
  rw [delta_of_ne_zero one_ne_zero, Nat.cast_one, zpow_neg_one, one_div]

private lemma delta_le_n {n D k : ℕ} (hn : 1 ≤ n) (hD : 2 ≤ D) (hk : 1 ≤ k) :
    delta n D k ≤ (n : ℝ) := by
  have h1 := delta_antitone (n := n) (D := D) (k₁ := 1) (k₂ := k) hn (by omega) le_rfl hk
  rw [delta_one_eq] at h1
  have h2 : (n : ℝ) ^ (1 / (D : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 1 ≤ D)
  rw [Real.rpow_one] at h2
  exact h1.trans h2

private lemma tendsto_log2_nat : Tendsto (fun n : ℕ => log2 (n : ℝ)) atTop atTop :=
  tendsto_log2_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log2_log2_nat :
    Tendsto (fun n : ℕ => log2 (log2 (n : ℝ))) atTop atTop :=
  tendsto_log2_atTop.comp tendsto_log2_nat

private lemma tendsto_log2_pow_div_rpow_zero {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => (log2 (n : ℝ)) ^ k / (n : ℝ) ^ c) atTop (nhds 0) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hbase : Tendsto (fun x : ℝ => log2 x / x ^ (c / (k : ℝ))) atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (div_pos hc hk_pos)).tendsto_div_nhds_zero
    have h1 := h0.div_const (Real.log 2)
    rw [zero_div] at h1
    exact h1.congr fun x => by rw [log2_eq_div]; ring
  have hpow := hbase.pow k
  rw [zero_pow hk] at hpow
  refine (hpow.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [Function.comp_apply, div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (c / (k : ℝ))),
    ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ c hk_pos.ne']

private lemma tendsto_exp_neg_div_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ) / c)) atTop (nhds 0) := by
  have hneg : Tendsto (fun n : ℕ => -(n : ℝ) / c) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_div_const hc)).congr
      fun n => by simp [neg_div]
  exact Real.tendsto_exp_atBot.comp hneg

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

/-! ### Proposition 4.2(a) and 4.2(b) -/

/-- For `D ≥ 2` and sufficiently large `n`, the random block model has at least `2` blocks. -/
theorem two_le_numBlocks_eventually {D : ℕ} (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ numBlocks n D := by
  filter_upwards [eventually_ge_atTop (3 ^ (D ^ 2) + 1)] with n hn
  have h1 : 1 ≤ numBlocks n D := one_le_numBlocks n D
  have hne : numBlocks n D ≠ 1 := by
    intro hEq
    have hpow : 1 ≤ 3 ^ (D ^ 2) := Nat.one_le_pow _ _ (by omega)
    have hspec := numBlocks_spec (n := n) (D := D) (by omega) hD
    rw [hEq] at hspec
    simp only [Nat.cast_one, sub_self, zpow_zero, Real.rpow_one] at hspec
    have hgt : (3 : ℝ) ^ (D ^ 2) < (n : ℝ) := by exact_mod_cast (by omega : 3 ^ (D ^ 2) < n)
    linarith
  omega

/-- **Proposition 4.2(a)**: asymptotic bounds on `N = numBlocks n D` and `Δ_{N - 1}`. -/
theorem modelprops_a {D : ℕ} (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      log2 (log2 (n : ℝ)) / (2 * log2 (D : ℝ)) ≤ (numBlocks n D : ℝ) ∧
      (numBlocks n D : ℝ) < log2 (log2 (n : ℝ)) ∧
      (3 : ℝ) ^ D ≤ delta n D (numBlocks n D - 1) ∧
      delta n D (numBlocks n D - 1) ≤ (3 : ℝ) ^ (D ^ 2) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hlogD_pos : 0 < log2 (D : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < D))
  have hlog3_gt1 : 1 < log2 3 := by
    rw [← log2_two]; exact log2_lt_log2 (by norm_num) (by norm_num)
  have hconst_ev : ∀ᶠ n : ℕ in atTop, 2 * log2 ((D : ℝ) * log2 3) ≤ log2 (log2 (n : ℝ)) :=
    tendsto_log2_log2_nat.eventually (eventually_ge_atTop _)
  filter_upwards [two_le_numBlocks_eventually hD, eventually_ge_atTop 4, hconst_ev] with
      n hN2 hn4 hconst
  set N := numBlocks n D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
  have hdelta_eq : delta n D (N - 1) = (n : ℝ) ^ ((D : ℝ) ^ (1 - (N : ℤ))) := by
    rw [delta_of_ne_zero (by omega)]; congr 2; omega
  have hspec := numBlocks_spec (n := n) (D := D) (by omega) hD
  have hmin := numBlocks_min (n := n) (D := D) (m := N - 1) (by omega) hD (by omega) (by omega)
  have hdelta_ub : delta n D (N - 1) ≤ (3 : ℝ) ^ (D ^ 2) := by rw [hdelta_eq]; exact hspec
  have hdelta_lb : (3 : ℝ) ^ D ≤ delta n D (N - 1) := by
    have hpow : (delta n D (N - 1)) ^ D = (n : ℝ) ^ ((D : ℝ) ^ (1 - ((N - 1 : ℕ) : ℤ))) := by
      rw [hdelta_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1
      rw [show (1 : ℤ) - ((N - 1 : ℕ) : ℤ) = (1 - (N : ℤ)) + 1 by omega, zpow_add_one₀ hD_pos.ne']
    have hlt_pow : ((3 : ℝ) ^ D) ^ D < (delta n D (N - 1)) ^ D := by
      rw [← pow_mul, ← sq, hpow]; exact hmin
    exact le_of_lt (lt_of_pow_lt_pow_left₀ D (le_of_lt (delta_pos (by omega) (by omega) _)) hlt_pow)
  have hDN_pos : (0 : ℝ) < (D : ℝ) ^ N := by positivity
  have hN_ub : (N : ℝ) < log2 (log2 (n : ℝ)) := by
    have hlog := log2_lt_log2 (by positivity) hmin
    rw [log2_pow_eq, log2_rpow_eq hn_pos] at hlog
    have hexp : (D : ℝ) ^ (1 - ((N - 1 : ℕ) : ℤ)) = (D : ℝ) ^ 2 / (D : ℝ) ^ N := by
      rw [show (1 : ℤ) - ((N - 1 : ℕ) : ℤ) = (2 : ℤ) - (N : ℤ) by omega,
        zpow_sub₀ hD_pos.ne', zpow_natCast, zpow_ofNat]
    rw [hexp, div_mul_eq_mul_div, lt_div_iff₀ hDN_pos] at hlog
    push_cast at hlog
    have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
    have h1 : (D : ℝ) ^ N * log2 3 < log2 (n : ℝ) := by nlinarith
    have h2D : (2 : ℝ) ^ N ≤ (D : ℝ) ^ N :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hD) N
    have h2 : (2 : ℝ) ^ N < log2 (n : ℝ) := by nlinarith
    have hlog2N := log2_lt_log2 (by positivity) h2
    rwa [log2_pow_eq, log2_two, mul_one] at hlog2N
  have hN_lb : log2 (log2 (n : ℝ)) / (2 * log2 (D : ℝ)) ≤ (N : ℝ) := by
    have hlog := log2_le_log2 (Real.rpow_pos_of_pos hn_pos _) hspec
    rw [log2_rpow_eq hn_pos, log2_pow_eq] at hlog
    have hexp : (D : ℝ) ^ (1 - (N : ℤ)) = (D : ℝ) / (D : ℝ) ^ N := by
      rw [zpow_sub₀ hD_pos.ne', zpow_one, zpow_natCast]
    rw [hexp, div_mul_eq_mul_div, div_le_iff₀ hDN_pos] at hlog
    push_cast at hlog
    have h1 : log2 (n : ℝ) ≤ (D : ℝ) * log2 3 * (D : ℝ) ^ N := by nlinarith
    have h2 := log2_le_log2 hlogn_pos h1
    rw [log2_mul_eq (by positivity) hDN_pos, log2_pow_eq] at h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact ⟨hN_lb, hN_ub, hdelta_lb, hdelta_ub⟩

/-- **Proposition 4.2(b)**: order bounds `100 r n ≤ |W_N| ≤ 100 · 3^{D - 1} r n` for the final
block `W_N`. -/
theorem modelprops_b {r D : ℕ} (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      100 * r * n ≤ blockSize r n D (numBlocks n D) ∧
      blockSize r n D (numBlocks n D) ≤ 100 * 3 ^ (D - 1) * r * n := by
  filter_upwards [two_le_numBlocks_eventually hD, modelprops_a hD, eventually_ge_atTop 2] with
      n hN2 ⟨_, _, hdlb, hdub⟩ hn2
  set N := numBlocks n D
  have hdN_pos : 0 < delta n D N := delta_pos (by omega) (by omega) N
  have hpow : (delta n D N) ^ D = delta n D (N - 1) :=
    delta_pow_D_eq_pred (by omega) (by omega) hN2
  have h3_le : (3 : ℝ) ≤ delta n D N := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hdN_pos.le (by omega : D ≠ 0)
    linarith
  have hdN_le : delta n D N ≤ (3 : ℝ) ^ D := by
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by omega : D ≠ 0)
    rw [← pow_mul, ← sq] at this
    linarith
  have hlb : 100 * r * n ≤ blockSize r n D N := by
    have hreal : ((100 * r * n : ℕ) : ℝ) ≤ (blockSize r n D N : ℝ) := by
      refine (le_div_iff₀ hdN_pos |>.mpr ?_).trans (le_blockSize r n D N)
      push_cast
      have hnn : (0 : ℝ) ≤ 100 * (r : ℝ) * (n : ℝ) := by positivity
      nlinarith
    exact_mod_cast hreal
  have hub : blockSize r n D N ≤ 100 * 3 ^ (D - 1) * r * n := by
    rw [blockSize_def, Nat.ceil_le, div_le_iff₀ hdN_pos]
    push_cast
    have h3pow : (3 : ℝ) ^ D = (3 : ℝ) ^ (D - 1) * 3 := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ]
    rw [h3pow]
    have hnn : (0 : ℝ) ≤ 100 * (3 : ℝ) ^ (D - 1) * (r : ℝ) * (n : ℝ) := by positivity
    nlinarith
  exact ⟨hlb, hub⟩

/-! ### Total vertex count and sub-block cardinality bounds -/

private lemma delta_ge_three_pow_step {n D : ℕ} (hn : 2 ≤ n) (hD : 2 ≤ D)
    (hN2 : 2 ≤ numBlocks n D) (h3 : (3 : ℝ) ≤ delta n D (numBlocks n D)) :
    ∀ t : ℕ, t ≤ numBlocks n D - 1 → (3 : ℝ) ^ (t + 1) ≤ delta n D (numBlocks n D - t) := by
  intro t
  induction t with
  | zero => intro _; simpa using h3
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    have hpred : (delta n D (numBlocks n D - t)) ^ D = delta n D (numBlocks n D - (t + 1)) := by
      rw [show numBlocks n D - (t + 1) = numBlocks n D - t - 1 by omega]
      exact delta_pow_D_eq_pred (by omega) (by omega) (by omega)
    rw [← hpred]
    have hpow1 := pow_le_pow_left₀ (by positivity) hprev D
    have hpow2 : (3 : ℝ) ^ (t + 2) ≤ (3 : ℝ) ^ ((t + 1) * D) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    rw [pow_mul] at hpow2
    exact hpow2.trans hpow1

/-- Total vertex count bound: eventually `|W| ≤ 200 · 3^D · r · n`. -/
theorem card_blockVertex_le_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, Fintype.card (BlockVertex r n D) ≤ 200 * 3 ^ D * r * n := by
  filter_upwards [two_le_numBlocks_eventually hD, modelprops_a hD, eventually_ge_atTop 4] with
      n hN2 ⟨_, hNub, hdlb, _⟩ hn4
  set N := numBlocks n D
  have hdN_pos : 0 < delta n D N := delta_pos (by omega) (by omega) N
  have h3_le : (3 : ℝ) ≤ delta n D N := by
    have hpow := delta_pow_D_eq_pred (n := n) (D := D) (by omega) (by omega) hN2
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hdN_pos.le (by omega : D ≠ 0)
    linarith
  have hsum_inv : ∑ k : Fin N, (1 : ℝ) / delta n D (k.1 + 1) ≤ 1 / 2 := by
    have hstep : ∀ k : Fin N,
        (1 : ℝ) / delta n D (k.1 + 1) ≤ (1 / 3 : ℝ) ^ (N - (k.1 + 1) + 1) := by
      intro k
      have hk := delta_ge_three_pow_step (by omega) hD hN2 h3_le (N - (k.1 + 1)) (by omega)
      rw [show N - (N - (k.1 + 1)) = k.1 + 1 by omega] at hk
      rw [one_div_pow]
      exact one_div_le_one_div_of_le (by positivity) hk
    calc
      ∑ k : Fin N, (1 : ℝ) / delta n D (k.1 + 1)
          ≤ ∑ k : Fin N, (1 / 3 : ℝ) ^ (N - (k.1 + 1) + 1) :=
        Finset.sum_le_sum fun k _ => hstep k
      _ = ∑ t ∈ range N, (1 / 3 : ℝ) ^ (t + 1) := by
        refine Finset.sum_bij (fun k _ => N - (k.1 + 1)) ?_ ?_ ?_ ?_
        · intro k _; exact mem_range.mpr (by omega)
        · intro k₁ _ k₂ _ hEq; exact Fin.ext (by omega)
        · intro t ht
          have ht' := mem_range.mp ht
          exact ⟨⟨N - 1 - t, by omega⟩, mem_univ _, by dsimp only; omega⟩
        · intro _ _; rfl
      _ = (1 / 3 : ℝ) * ∑ t ∈ range N, (1 / 3 : ℝ) ^ t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => pow_succ' _ _
      _ = (1 - (1 / 3 : ℝ) ^ N) / 2 := by rw [geom_sum_eq (by norm_num)]; ring
      _ ≤ 1 / 2 := by
        have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ N := by positivity
        linarith
  have hcard_ub : (Fintype.card (BlockVertex r n D) : ℝ) ≤
      50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) + (N : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      ∑ k : Fin N, ((Fintype.card (Fin (blockSize r n D (k.1 + 1))) : ℕ) : ℝ)
          ≤ ∑ k : Fin N, (100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) + 1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Fintype.card_fin]
        exact le_of_lt (blockSize_lt_add_one (n := n) (D := D) (by omega) (by omega) _)
      _ = 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) * (∑ k : Fin N, (1 : ℝ) / delta n D (k.1 + 1)) +
            (N : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) * (1 / 2) + (N : ℝ) := by gcongr
      _ = 50 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) + (N : ℝ) := by ring
  have hN_le_4n : (N : ℝ) ≤ 4 * (n : ℝ) := by
    have hlogn_pos : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
    linarith [log2_le_two_mul hlogn_pos, log2_le_two_mul (show (0 : ℝ) < (n : ℝ) by positivity)]
  have hfinal : (Fintype.card (BlockVertex r n D) : ℝ) ≤ ((200 * 3 ^ D * r * n : ℕ) : ℝ) := by
    push_cast
    have h3D : (9 : ℝ) ≤ (3 : ℝ) ^ D := by
      have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) hD
      linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have h18 : (18 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) := by nlinarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  exact_mod_cast hfinal

/-- Lower bound `|W_k| / (2 log₂ n) ≤ |W_{k, j}|` for every block `k` and sub-block `j`. -/
theorem subBlockSet_card_ge_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
      (blockSize r n D (k.1 + 1) : ℝ) / (2 * log2 (n : ℝ)) ≤
        ((subBlockSet r n D k j).card : ℝ) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (log2 (n : ℝ)) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ) ≤ 1 :=
    (tendsto_log2_pow_div_rpow_zero (by norm_num) (by norm_num)).eventually
      (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop 4, hsmall] with n hn4 hlog_sq
  intro k j
  set s := blockSize r n D (k.1 + 1)
  have hlogn_ge2 : (2 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 2) (by omega)
  have hsqrt_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hd_le : delta n D (k.1 + 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := delta_antitone (n := n) (D := D) (k₁ := 1) (k₂ := k.1 + 1)
      (by omega) (by omega) le_rfl (Nat.succ_pos k.1)
    rw [delta_one_eq] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_)
    rw [one_div, one_div]
    exact inv_anti₀ (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD)
  have hs_ge_log : 2 * (log2 (n : ℝ)) ^ 2 ≤ (s : ℝ) := by
    have hden_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
    have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by exact_mod_cast (by omega : 1 ≤ r))
    have hn_eq : (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff hsqrt_pos.ne', ← Real.rpow_add (by positivity)]; norm_num
    have h1 : 100 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (s : ℝ) := by
      have hnum : 100 * (n : ℝ) ≤ 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
      have hfrac : 100 * (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) ≤
          100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) :=
        (div_le_div_of_nonneg_right hnum hsqrt_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hden_pos hd_le)
      rw [mul_div_assoc, hn_eq] at hfrac
      exact hfrac.trans (le_blockSize r n D (k.1 + 1))
    have hsq : (log2 (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := (div_le_one hsqrt_pos).mp hlog_sq
    linarith
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · rw [show j = ⟨0, by have := two_le_numSubBlocks n; omega⟩ from Fin.ext hj0,
      card_subBlockSet_zero]
    have hhalf : (s : ℝ) / 2 - 1 ≤ ((s / 2 : ℕ) : ℝ) := by
      have : (s : ℝ) ≤ 2 * ((s / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : s ≤ 2 * (s / 2) + 1)
      linarith
    have hdiv : (s : ℝ) / (2 * log2 (n : ℝ)) ≤ (s : ℝ) / 4 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg s) (by norm_num) (by linarith)
    nlinarith
  · have hge_real : (((s - s / 2) / (numSubBlocks n - 1) : ℕ) : ℝ) ≤
        ((subBlockSet r n D k j).card : ℝ) := by
      exact_mod_cast card_subBlockSet_pos_ge r n D k hjpos
    have hm2 : 2 ≤ numSubBlocks n := two_le_numSubBlocks n
    have hm1_pos : (0 : ℝ) < ((numSubBlocks n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm1_le : ((numSubBlocks n - 1 : ℕ) : ℝ) ≤ log2 (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith [numSubBlocks_le_log2 hn4]
    have ha_ge : (s : ℝ) / 2 ≤ ((s - s / 2 : ℕ) : ℝ) := by
      have : (s : ℝ) ≤ 2 * ((s - s / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s ≤ 2 * (s - s / 2))
      linarith
    have hdiv_nat : ((s - s / 2 : ℕ) : ℝ) / ((numSubBlocks n - 1 : ℕ) : ℝ) - 1 ≤
        (((s - s / 2) / (numSubBlocks n - 1) : ℕ) : ℝ) := by
      have hnat : s - s / 2 ≤ ((s - s / 2) / (numSubBlocks n - 1) + 1) * (numSubBlocks n - 1) := by
        rw [add_mul, one_mul, mul_comm ((s - s / 2) / _)]
        have := Nat.div_add_mod (s - s / 2) (numSubBlocks n - 1)
        have := Nat.mod_lt (s - s / 2) (by omega : 0 < numSubBlocks n - 1)
        omega
      have hcast : ((s - s / 2 : ℕ) : ℝ) ≤
          ((((s - s / 2) / (numSubBlocks n - 1) : ℕ) : ℝ) + 1) *
            ((numSubBlocks n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ hm1_pos]
      exact hcast
    have hln_pos : (0 : ℝ) < log2 (n : ℝ) := by linarith
    have hln1_pos : (0 : ℝ) < log2 (n : ℝ) - 1 := by linarith
    have hstep1 : (s : ℝ) / (2 * (log2 (n : ℝ) - 1)) ≤
        ((s - s / 2 : ℕ) : ℝ) / ((numSubBlocks n - 1 : ℕ) : ℝ) := by
      calc
        (s : ℝ) / (2 * (log2 (n : ℝ) - 1)) = ((s : ℝ) / 2) / (log2 (n : ℝ) - 1) := by
          rw [div_div]
        _ ≤ ((s : ℝ) / 2) / ((numSubBlocks n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hm1_pos hm1_le
        _ ≤ ((s - s / 2 : ℕ) : ℝ) / ((numSubBlocks n - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right ha_ge hm1_pos.le
    have hstep2 : (s : ℝ) / (2 * log2 (n : ℝ)) + 1 ≤ (s : ℝ) / (2 * (log2 (n : ℝ) - 1)) := by
      rw [← sub_nonneg]
      have hdiff : (s : ℝ) / (2 * (log2 (n : ℝ) - 1)) - ((s : ℝ) / (2 * log2 (n : ℝ)) + 1) =
          ((s : ℝ) - 2 * log2 (n : ℝ) * (log2 (n : ℝ) - 1)) /
            (2 * log2 (n : ℝ) * (log2 (n : ℝ) - 1)) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
        ring
      rw [hdiff]
      exact div_nonneg (by nlinarith) (by positivity)
    linarith

/-- Lower bound `49 · 3^D · r · n / Δ_{k+1} ≤ |W_{k, 0}|` for the first sub-block of every block. -/
theorem subBlockSet_zero_card_ge_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ k : Fin (numBlocks n D),
      49 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) ≤
        ((subBlockSet r n D k ⟨0, by have := two_le_numSubBlocks n; omega⟩).card : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn1
  intro k
  rw [card_subBlockSet_zero]
  set s := blockSize r n D (k.1 + 1)
  have hd_pos : 0 < delta n D (k.1 + 1) := delta_pos hn1 (by omega) _
  have hd_le_n : delta n D (k.1 + 1) ≤ (n : ℝ) := delta_le_n hn1 hD (Nat.succ_pos k.1)
  have h1_le : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) := by
    rw [le_div_iff₀ hd_pos, one_mul]
    have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (by exact_mod_cast (by omega : 1 ≤ r))
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hhalf : (s : ℝ) / 2 - 1 ≤ ((s / 2 : ℕ) : ℝ) := by
    have : (s : ℝ) ≤ 2 * ((s / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : s ≤ 2 * (s / 2) + 1)
    linarith
  have hle : 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) ≤ (s : ℝ) :=
    le_blockSize r n D (k.1 + 1)
  have h100 : 100 * ((3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1)) =
      100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) := by ring
  have h49 : 49 * ((3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1)) =
      49 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D (k.1 + 1) := by ring
  linarith

/-! ### Expectation bounds and Chernoff concentration for edge counts -/

private lemma sum_card_eq_prod_le_sum_pow {α : Type*} [Fintype α]
    (r : ℕ) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ e ∈ (univ : Finset (Finset α)).filter (fun e => e.card = r), (∏ a ∈ e, f a) ≤
      (∑ a : α, f a) ^ r := by
  classical
  have hpow : (∑ a : α, f a) ^ r = ∑ g : Fin r → α, ∏ i : Fin r, f (g i) := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) (a : α) => f a), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  let S := (univ : Finset (Finset α)).filter (fun e => e.card = r)
  let φ : {e : Finset α // e ∈ S} → (Fin r → α) := fun e i =>
    (e.1.equivFinOfCardEq (mem_filter.mp e.2).2).symm i
  have hφ_inj : Function.Injective φ := by
    intro e₁ e₂ hEq
    apply Subtype.ext; ext a
    constructor
    · intro ha
      let i := e₁.1.equivFinOfCardEq (mem_filter.mp e₁.2).2 ⟨a, ha⟩
      have h1 : φ e₁ i = a := by
        change ((e₁.1.equivFinOfCardEq _).symm (e₁.1.equivFinOfCardEq _ ⟨a, ha⟩)).1 = a; simp
      rw [← h1, congrFun hEq i]
      exact ((e₂.1.equivFinOfCardEq (mem_filter.mp e₂.2).2).symm i).2
    · intro ha
      let i := e₂.1.equivFinOfCardEq (mem_filter.mp e₂.2).2 ⟨a, ha⟩
      have h1 : φ e₂ i = a := by
        change ((e₂.1.equivFinOfCardEq _).symm (e₂.1.equivFinOfCardEq _ ⟨a, ha⟩)).1 = a; simp
      rw [← h1, ← congrFun hEq i]
      exact ((e₁.1.equivFinOfCardEq (mem_filter.mp e₁.2).2).symm i).2
  have hprod_eq : ∀ e : {e : Finset α // e ∈ S},
      (∏ a ∈ e.1, f a) = ∏ i : Fin r, f (φ e i) := fun e => by
    rw [← Finset.prod_coe_sort e.1 f]
    exact ((e.1.equivFinOfCardEq (mem_filter.mp e.2).2).symm.prod_comp (fun x : e.1 => f x.1)).symm
  calc
    ∑ e ∈ S, (∏ a ∈ e, f a)
        = ∑ e : {e : Finset α // e ∈ S}, ∏ a ∈ e.1, f a := (Finset.sum_coe_sort S _).symm
    _ = ∑ e : {e : Finset α // e ∈ S}, ∏ i : Fin r, f (φ e i) :=
      Finset.sum_congr rfl fun e _ => hprod_eq e
    _ = ∑ g ∈ univ.image φ, ∏ i : Fin r, f (g i) :=
      (Finset.sum_image (f := fun g => ∏ i : Fin r, f (g i)) fun _ _ _ _ h => hφ_inj h).symm
    _ ≤ ∑ g : Fin r → α, ∏ i : Fin r, f (g i) :=
      Finset.sum_le_univ_sum_of_nonneg fun g => Finset.prod_nonneg fun i _ => hf (g i)

private lemma pStar_const_mul_le {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    (2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) * (101 : ℝ) ^ r ≤
      (400 : ℝ) ^ r := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hD_le_pow : D ≤ 2 ^ (D - 1) := by
    have haux : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
      induction m with | zero => norm_num | succ m ih => rw [pow_succ]; omega
    have := haux (D - 1); omega
  have hrpow_le : (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) ≤ 2 * (r : ℝ) := by
    have hbase : 2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ) ≤ (2 * (r : ℝ)) ^ D := by
      have h1 : 2 * ((r - 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by
        have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
        linarith
      have h2 : (D : ℝ) ≤ (2 * (r : ℝ)) ^ (D - 1) := by
        have h2a : (D : ℝ) ≤ (2 : ℝ) ^ (D - 1) := by exact_mod_cast hD_le_pow
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        have h2b : (2 : ℝ) ^ (D - 1) ≤ (2 * (r : ℝ)) ^ (D - 1) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
        exact h2a.trans h2b
      have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
      have hpow : 2 * (r : ℝ) * (2 * (r : ℝ)) ^ (D - 1) = (2 * (r : ℝ)) ^ D := by
        conv_rhs => rw [show D = (D - 1) + 1 by omega, pow_succ']
      linarith
    calc
      (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ))
          ≤ ((2 * (r : ℝ)) ^ D) ^ (1 / (D : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
      _ = 2 * (r : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  have hr_le_pow : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (3 / 2 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
  have h2pow : (2 : ℝ) ^ (r - 1) * (2 * (r : ℝ)) = (r : ℝ) * (2 : ℝ) ^ r := by
    have : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - 1) * 2 := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    rw [this]; ring
  calc
    (2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) * (101 : ℝ) ^ r
        ≤ (2 : ℝ) ^ (r - 1) * (2 * (r : ℝ)) * (101 : ℝ) ^ r := by gcongr
    _ = (r : ℝ) * ((2 : ℝ) * 101) ^ r := by rw [h2pow, mul_pow]; ring
    _ ≤ (3 / 2 : ℝ) ^ r * ((2 : ℝ) * 101) ^ r := by gcongr; exact hr_le_pow r hr
    _ = (303 : ℝ) ^ r := by rw [← mul_pow]; norm_num
    _ ≤ (400 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r

/-- Upper bound on the expected edge count of `Γ(r, n, D)` with repaired constant `400`. -/
theorem expected_edges_le_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      ∫ Γ, (Γ.edges.card : ℝ) ∂(randomBlockMeasure r n D) ≤
        (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r *
          (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
          (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
  filter_upwards [modelprops_a hD, eventually_ge_atTop 16] with n ⟨_, hNub, _, _⟩ hn16
  set N := numBlocks n D
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_nn : 0 ≤ pStar r n D := le_of_lt (pStar_pos hr (by omega) hD)
  have hsum_v : ∑ v : BlockVertex r n D, delta n D (v.1.1 + 1) ≤
      log2 (log2 (n : ℝ)) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ)) := by
    rw [Fintype.sum_sigma]
    have hterm : ∀ k : Fin N,
        (∑ _x : Fin (blockSize r n D (k.1 + 1)), delta n D (k.1 + 1)) ≤
          101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) := by
      intro k
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd_pos : 0 < delta n D (k.1 + 1) := delta_pos (by omega) (by omega) _
      have hlt := blockSize_lt_add_one (r := r) (n := n) (D := D) (by omega) (by omega) (k.1 + 1)
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hlt) hd_pos.le
      rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul] at hmul
      have hd_le_n : delta n D (k.1 + 1) ≤ (n : ℝ) := delta_le_n (by omega) hD (Nat.succ_pos k.1)
      have h3r : (1 : ℝ) ≤ (3 : ℝ) ^ D * (r : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by exact_mod_cast (by omega : 1 ≤ r))
      nlinarith
    calc
      ∑ k : Fin N, ∑ _x : Fin (blockSize r n D (k.1 + 1)), delta n D (k.1 + 1)
          ≤ ∑ _k : Fin N, (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ)) :=
        Finset.sum_le_sum fun k _ => hterm k
      _ = (N : ℝ) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ log2 (log2 (n : ℝ)) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ)) := by gcongr
  have hint_le : ∫ Γ, (Γ.edges.card : ℝ) ∂(randomBlockMeasure r n D) ≤
      pStar r n D * (log2 (log2 (n : ℝ)) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ))) ^ r := by
    rw [randomBlockMeasure_def, integral_card_edges_inhomRandomMeasure]
    calc
      ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
          (edgeProb r n D e : ℝ)
          ≤ ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
              pStar r n D * ∏ v ∈ e, delta n D (v.1.1 + 1) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [edgeProb_coe hr (by omega) hD, edgeProbReal_eq_min_prod]
        exact min_le_right _ _
      _ = pStar r n D *
            ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
              ∏ v ∈ e, delta n D (v.1.1 + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ pStar r n D * (∑ v : BlockVertex r n D, delta n D (v.1.1 + 1)) ^ r := by
        gcongr
        exact sum_card_eq_prod_le_sum_pow r _ fun v =>
          le_of_lt (delta_pos (by omega) (by omega) _)
      _ ≤ pStar r n D * (log2 (log2 (n : ℝ)) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ))) ^ r := by
        gcongr
        exact Finset.sum_nonneg fun v _ => le_of_lt (delta_pos (by omega) (by omega) _)
  refine hint_le.trans ?_
  rw [pStar_def, delta_one_eq]
  have hpow_n : (n : ℝ) ^ r / (n : ℝ) ^ (1 / (D : ℝ)) = (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
    rw [Real.rpow_sub hn_pos, Real.rpow_natCast]
  have hloglog_pow : (log2 (log2 (n : ℝ))) ^ (r + 1) * (log2 (log2 (n : ℝ))) ^ r =
      (log2 (log2 (n : ℝ))) ^ (2 * r + 1) := by rw [← pow_add]; congr 1; omega
  have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
  have hlogn_nn : 0 ≤ (log2 (n : ℝ)) ^ (2 / (D : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hloglog_nn : 0 ≤ (log2 (log2 (n : ℝ))) ^ (2 * r + 1) :=
    pow_nonneg (log2_nonneg (by linarith)) _
  have hnr_nn : 0 ≤ (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := Real.rpow_nonneg hn_pos.le _
  have h3r_nn : 0 ≤ ((3 : ℝ) ^ D * (r : ℝ)) ^ r := by positivity
  calc
    (2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) *
        (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (log2 (log2 (n : ℝ))) ^ (r + 1) /
        (n : ℝ) ^ (1 / (D : ℝ)) *
        (log2 (log2 (n : ℝ)) * (101 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ))) ^ r
        = ((2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) * (101 : ℝ) ^ r) *
          (((3 : ℝ) ^ D * (r : ℝ)) ^ r *
            ((log2 (log2 (n : ℝ))) ^ (r + 1) * (log2 (log2 (n : ℝ))) ^ r) *
            (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * ((n : ℝ) ^ r / (n : ℝ) ^ (1 / (D : ℝ)))) := by
      simp only [mul_pow]; ring
    _ = ((2 : ℝ) ^ (r - 1) * (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) * (101 : ℝ) ^ r) *
          (((3 : ℝ) ^ D * (r : ℝ)) ^ r * (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
            (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))) := by
      rw [hloglog_pow, hpow_n]
    _ ≤ (400 : ℝ) ^ r *
          (((3 : ℝ) ^ D * (r : ℝ)) ^ r * (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
            (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))) := by
      gcongr; exact pStar_const_mul_le hr hD
    _ = (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r * (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
          (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) := by
      simp only [mul_pow]; ring

/-- Lower bound on the expected edge count of `Γ(r, n, D)` from the first block `W_1`. -/
theorem expected_edges_ge_eventually {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (D : ℝ)) ≤
        ∫ Γ, (Γ.edges.card : ℝ) ∂(randomBlockMeasure r n D) := by
  filter_upwards [eventually_ge_atTop 16] with n hn16
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hd1_pos : 0 < delta n D 1 := delta_pos (by omega) (by omega) 1
  let k0 : Fin (numBlocks n D) := ⟨0, one_le_numBlocks n D⟩
  let S1 : Finset (Finset (BlockVertex r n D)) := (blockSet r n D k0).powersetCard r
  have hS1_sub : S1 ⊆ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r) :=
    fun e he => mem_filter.mpr ⟨mem_univ _, (mem_powersetCard.mp he).2⟩
  have hprob_one : ∀ e ∈ S1, (edgeProb r n D e : ℝ) = 1 := by
    intro e he
    rw [edgeProb_coe hr (by omega) hD, edgeProbReal_eq_min_prod]
    refine min_eq_left ?_
    have hprod : ∏ v ∈ e, delta n D (v.1.1 + 1) = (delta n D 1) ^ r := by
      have hconst : ∀ v ∈ e, delta n D (v.1.1 + 1) = delta n D 1 := fun v hv => by
        rw [mem_blockSet_iff.mp ((mem_powersetCard.mp he).1 hv)]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const, (mem_powersetCard.mp he).2]
    rw [hprod, pStar_def]
    have hdiv_pow : (delta n D 1) ^ r / delta n D 1 = (delta n D 1) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      exact mul_div_cancel_right₀ _ hd1_pos.ne'
    have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (r - 1) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * ((r - 1 : ℕ) : ℝ) * (D : ℝ)) ^ (1 / (D : ℝ)) := by
      refine Real.one_le_rpow ?_ (by positivity)
      have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
      nlinarith
    have h3 : (1 : ℝ) ≤ (log2 (n : ℝ)) ^ (2 / (D : ℝ)) :=
      Real.one_le_rpow (by linarith) (by positivity)
    have h4 : (1 : ℝ) ≤ (log2 (log2 (n : ℝ))) ^ (r + 1) := by
      have hll : (1 : ℝ) ≤ log2 (log2 (n : ℝ)) := by
        have := log2_le_log2 (by norm_num) (show (2 : ℝ) ≤ log2 (n : ℝ) by linarith)
        rwa [log2_two] at this
      exact one_le_pow₀ hll
    have h5 : (1 : ℝ) ≤ (delta n D 1) ^ (r - 1) :=
      one_le_pow₀ (one_le_delta (by omega) (by omega) 1)
    rw [div_mul_eq_mul_div, mul_div_assoc, hdiv_pow]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5
  have hs1_ge : (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) ≤ (blockSize r n D 1 : ℝ) := by
    have hnd : (n : ℝ) / delta n D 1 = (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by
      rw [delta_one_eq, Real.rpow_sub hn_pos, Real.rpow_one]
    have h3D : (1 : ℝ) ≤ (3 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := Real.rpow_nonneg hn_pos.le _
    have h1 : (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) ≤
        100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) / delta n D 1 := by
      rw [mul_div_assoc, hnd]
      have hrp_nn : (0 : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by positivity
      have h100 : (1 : ℝ) ≤ 100 * (3 : ℝ) ^ D := by linarith
      calc
        (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ))
            = 1 * ((r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ))) := (one_mul _).symm
        _ ≤ 100 * (3 : ℝ) ^ D * ((r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ))) :=
          mul_le_mul_of_nonneg_right h100 hrp_nn
        _ = 100 * (3 : ℝ) ^ D * (r : ℝ) * (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by ring
    exact h1.trans (le_blockSize r n D 1)
  have hr_le_s1 : r ≤ blockSize r n D 1 := by
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ)) := by
      refine Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) ?_
      have : 1 / (D : ℝ) ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast (by omega : 1 ≤ D))
      linarith
    have hcast : (r : ℝ) ≤ (blockSize r n D 1 : ℝ) := by
      have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith
    exact_mod_cast hcast
  rw [randomBlockMeasure_def, integral_card_edges_inhomRandomMeasure]
  calc
    (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (D : ℝ))
        = ((n : ℝ) ^ ((1 : ℝ) - 1 / (D : ℝ))) ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; ring
    _ ≤ ((blockSize r n D 1 : ℝ) / (r : ℝ)) ^ r := by
      refine pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) ?_ r
      rw [le_div_iff₀ (by positivity)]; linarith
    _ ≤ ((blockSize r n D 1).choose r : ℝ) := choose_lower_bound (by omega) hr_le_s1
    _ = (S1.card : ℝ) := by rw [card_powersetCard, card_blockSet]
    _ = ∑ e ∈ S1, (edgeProb r n D e : ℝ) := by
      rw [Finset.sum_congr rfl hprob_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
          (edgeProb r n D e : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun e _ _ => (edgeProb r n D e).2.1

private noncomputable def edgeInd (r n D : ℕ) (e : Finset (BlockVertex r n D))
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) : ℝ :=
  ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) | e ∈ H.edges}).indicator (fun _ => 1) Γ

private lemma sum_edgeInd_eq_card (r n D : ℕ)
    (Γ : TauCeti.UniformHypergraph r (BlockVertex r n D)) :
    ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
      edgeInd r n D e Γ = (Γ.edges.card : ℝ) := by
  classical
  have hfilt : Γ.edges = (univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r)).filter
      (fun e => e ∈ Γ.edges) := by
    ext e; simp only [mem_filter, mem_univ, true_and, iff_and_self]; exact Γ.edge_card e
  conv_rhs => rw [hfilt]
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ Γ.edges <;> simp [edgeInd, Set.indicator, he]

private lemma measurable_edges_card (r n D : ℕ) :
    Measurable (fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) => (Γ.edges.card : ℝ)) := by
  have heq : (fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) => (Γ.edges.card : ℝ)) =
      fun Γ => ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
        edgeInd r n D e Γ := funext fun Γ => (sum_edgeInd_eq_card r n D Γ).symm
  rw [heq]
  exact Finset.measurable_sum _ fun e _ => measurable_const.indicator (measurableSet_mem_edges e)

private lemma iIndepFun_edgeInd (r n D : ℕ) :
    iIndepFun (edgeInd r n D) (randomBlockMeasure r n D) := by
  classical
  have hind := iIndepFun_mem_edges_inhomRandomMeasure r (BlockVertex r n D) (edgeProb r n D)
  have hcomp := hind.comp (fun _ (b : Prop) => if b then (1 : ℝ) else 0)
    (fun _ => measurable_of_finite _)
  have heq : (fun (e : Finset (BlockVertex r n D)) =>
      (fun b : Prop => if b then (1 : ℝ) else 0) ∘
        fun Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) => e ∈ Γ.edges) =
      edgeInd r n D := by
    ext e Γ
    simp only [Function.comp_apply, edgeInd, Set.indicator]
    by_cases he : e ∈ Γ.edges <;> simp [he]
  rw [randomBlockMeasure_def, ← heq]
  exact hcomp

private lemma sum_integral_edgeInd_eq (r n D : ℕ) :
    ∑ e ∈ univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r),
      (randomBlockMeasure r n D)[edgeInd r n D e] =
    ∫ Γ, (Γ.edges.card : ℝ) ∂(randomBlockMeasure r n D) := by
  rw [randomBlockMeasure_def, integral_card_edges_inhomRandomMeasure]
  refine Finset.sum_congr rfl fun e he => ?_
  change ∫ Γ, ({H : TauCeti.UniformHypergraph r (BlockVertex r n D) | e ∈ H.edges}).indicator
      (fun _ => (1 : ℝ)) Γ ∂(inhomRandomMeasure r (BlockVertex r n D) (edgeProb r n D)) = _
  rw [integral_indicator_const _ (measurableSet_mem_edges e), smul_eq_mul, mul_one,
    inhomRandomMeasure_real_mem_edge _ (mem_filter.mp he).2]

private lemma chernoff_upper_edges (r n D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (randomBlockMeasure r n D).real
      {Γ | (1 + δ) * (∫ H, (H.edges.card : ℝ) ∂(randomBlockMeasure r n D)) ≤
        (Γ.edges.card : ℝ)} ≤
    Real.exp (-(δ ^ 2 / (2 + δ)) * (∫ H, (H.edges.card : ℝ) ∂(randomBlockMeasure r n D))) := by
  have h := chernoff_upper (iIndepFun_edgeInd r n D)
    (s := univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r))
    (fun e _ => (measurable_const.indicator (measurableSet_mem_edges e)).aemeasurable)
    (fun e _ => Filter.Eventually.of_forall fun Γ => by
      by_cases he : e ∈ Γ.edges <;> simp [edgeInd, Set.indicator, he])
    hδ
  simpa only [sum_edgeInd_eq_card, sum_integral_edgeInd_eq] using h

private lemma chernoff_lower_edges (r n D : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    (randomBlockMeasure r n D).real
      {Γ | (Γ.edges.card : ℝ) ≤
        (1 - δ) * (∫ H, (H.edges.card : ℝ) ∂(randomBlockMeasure r n D))} ≤
    Real.exp (-(δ ^ 2 / 2) * (∫ H, (H.edges.card : ℝ) ∂(randomBlockMeasure r n D))) := by
  have h := chernoff_lower (iIndepFun_edgeInd r n D)
    (s := univ.filter (fun e : Finset (BlockVertex r n D) => e.card = r))
    (fun e _ => (measurable_const.indicator (measurableSet_mem_edges e)).aemeasurable)
    (fun e _ => Filter.Eventually.of_forall fun Γ => by
      by_cases he : e ∈ Γ.edges <;> simp [edgeInd, Set.indicator, he])
    hδ0
  simpa only [sum_edgeInd_eq_card, sum_integral_edgeInd_eq] using h

/-- **Proposition 4.2(c) (repaired constant `400`)**: `Γ(r, n, D)` has at most `200 · 3^D · r · n`
vertices and asymptotically almost surely at most
`2 (400 · 3^D · r)^r (log₂ log₂ n)^{2r + 1} (log₂ n)^{2/D} n^{r - 1/D}` edges. -/
theorem modelprops_c_repaired {r D : ℕ} (hr : 2 ≤ r) (hD : 2 ≤ D) :
    (∀ᶠ n : ℕ in atTop, Fintype.card (BlockVertex r n D) ≤ 200 * 3 ^ D * r * n) ∧
    Tendsto (fun n : ℕ => (randomBlockMeasure r n D).real
      {Γ | (Γ.edges.card : ℝ) ≤
        2 * (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r *
          (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
          (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))})
      atTop (nhds 1) := by
  refine ⟨card_blockVertex_le_eventually hr hD, ?_⟩
  have hlow : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ) / 3)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_exp_neg_div_zero (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [expected_edges_le_eventually hr hD, expected_edges_ge_eventually hr hD,
      eventually_ge_atTop 1] with n hle hge hn1
    set μ := randomBlockMeasure r n D
    set B : ℝ := 2 * (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r *
      (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
      (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
      (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))
    set A : Set (TauCeti.UniformHypergraph r (BlockVertex r n D)) := {Γ | (Γ.edges.card : ℝ) ≤ B}
    have hA_meas : MeasurableSet A :=
      measurableSet_le (measurable_edges_card r n D) measurable_const
    have hcompl : μ.real A = 1 - μ.real Aᶜ := by
      have := probReal_compl_eq_one_sub (μ := μ) hA_meas
      linarith
    have hsub : Aᶜ ⊆ {Γ | (1 + 1) * (∫ H, (H.edges.card : ℝ) ∂μ) ≤ (Γ.edges.card : ℝ)} := by
      intro Γ hΓ
      have hgt : B < (Γ.edges.card : ℝ) := not_le.mp hΓ
      have h2le : 2 * (∫ H, (H.edges.card : ℝ) ∂μ) ≤ B := by
        have hB_eq : B = 2 * ((400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r *
          (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
          (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))) := by ring
        linarith
      change (1 + 1) * (∫ H, (H.edges.card : ℝ) ∂μ) ≤ (Γ.edges.card : ℝ)
      linarith
    have hch := chernoff_upper_edges r n D (δ := 1) (by norm_num)
    have hn_le_rpow : (n : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - (r : ℝ) / (D : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (r : ℝ) - (r : ℝ) / (D : ℝ) := by
        have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hdiv : (r : ℝ) / (D : ℝ) ≤ (r : ℝ) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hD2
        linarith
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) h1
    have hexp_le : Real.exp (-((1 : ℝ) ^ 2 / (2 + 1)) * (∫ H, (H.edges.card : ℝ) ∂μ)) ≤
        Real.exp (-(n : ℝ) / 3) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : -((1 : ℝ) ^ 2 / (2 + 1)) * (∫ H, (H.edges.card : ℝ) ∂μ) =
          -(∫ H, (H.edges.card : ℝ) ∂μ) / 3 := by ring
      linarith
    change 1 - Real.exp (-(n : ℝ) / 3) ≤ μ.real A
    rw [hcompl]
    linarith [(measureReal_mono hsub).trans (hch.trans hexp_le)]
  · exact Filter.Eventually.of_forall fun n => measureReal_le_one_of_prob _ _

/-! ### Counterexample to literal Proposition 4.2(c) at `r = 2, D = 2` -/

private lemma expected_edges_r2_D2_ge_eventually :
    ∀ᶠ n : ℕ in atTop,
      720000 * (log2 (log2 (n : ℝ))) ^ 5 * log2 (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        ∫ Γ, (Γ.edges.card : ℝ) ∂(randomBlockMeasure 2 n 2) := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (log2 (n : ℝ)) ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 32 :=
    (tendsto_log2_pow_div_rpow_zero (by norm_num) (by norm_num)).eventually
      (ge_mem_nhds (by norm_num))
  have hll24 : ∀ᶠ n : ℕ in atTop, (24 : ℝ) ≤ log2 (log2 (n : ℝ)) :=
    tendsto_log2_log2_nat.eventually (eventually_ge_atTop 24)
  filter_upwards [modelprops_a (D := 2) le_rfl, eventually_ge_atTop 16, hsmall, hll24] with
      n ⟨hNlb, _, _, _⟩ hn16 hsmall_n hll24
  set N := numBlocks n 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < log2 (n : ℝ) := log2_pos (by exact_mod_cast (by omega : 1 < n))
  have hN_ge_half : log2 (log2 (n : ℝ)) / 2 ≤ (N : ℝ) := by
    rw [Nat.cast_ofNat, log2_two, mul_one] at hNlb; exact hNlb
  have hN_ge12 : 12 ≤ N := by exact_mod_cast (show (12 : ℝ) ≤ (N : ℝ) by linarith)
  have hpStar_eq : pStar 2 n 2 =
      4 * log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ 3 / (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [pStar_def, delta_one_eq]
    have h4 : (2 * ((2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) ^ (1 / ((2 : ℕ) : ℝ)) = 2 := by
      rw [show 2 * ((2 - 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4, show (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    norm_num
  have hpStar_prod_le_one : ∀ u v : BlockVertex 2 n 2, 2 ≤ u.1.1 → 2 ≤ v.1.1 →
      pStar 2 n 2 * (delta n 2 (u.1.1 + 1) * delta n 2 (v.1.1 + 1)) ≤ 1 := by
    intro u v hu hv
    have hd3 : delta n 2 3 = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [delta_of_ne_zero (by omega)]; congr 1; norm_num
    have hd1 : delta n 2 (u.1.1 + 1) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      hd3 ▸ delta_antitone (by omega) (by omega) (by omega) (by omega)
    have hd2 : delta n 2 (v.1.1 + 1) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      hd3 ▸ delta_antitone (by omega) (by omega) (by omega) (by omega)
    have hprod_le : delta n 2 (u.1.1 + 1) * delta n 2 (v.1.1 + 1) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      calc
        delta n 2 (u.1.1 + 1) * delta n 2 (v.1.1 + 1)
            ≤ (n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul hd1 hd2 (le_of_lt (delta_pos (by omega) (by omega) _)) (by positivity)
        _ = (n : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hnum_le : 4 * log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ 3 ≤ 32 * (log2 (n : ℝ)) ^ 4 := by
      have hcube := pow_le_pow_left₀ (by linarith) (log2_le_two_mul hlogn_pos) 3
      calc
        4 * log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ 3
            ≤ 4 * log2 (n : ℝ) * (2 * log2 (n : ℝ)) ^ 3 := by gcongr
        _ = 32 * (log2 (n : ℝ)) ^ 4 := by ring
    have hden : (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) = ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hn_pos, show (1 / 4 : ℝ) - 1 / 2 = -(1 / 4 : ℝ) by norm_num,
        Real.rpow_neg hn_pos.le]
    calc
      pStar 2 n 2 * (delta n 2 (u.1.1 + 1) * delta n 2 (v.1.1 + 1))
          ≤ pStar 2 n 2 * (n : ℝ) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_le (le_of_lt (pStar_pos le_rfl (by omega) le_rfl))
      _ = 4 * log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ 3 *
            ((n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) := by rw [hpStar_eq]; ring
      _ = 4 * log2 (n : ℝ) * (log2 (log2 (n : ℝ))) ^ 3 / (n : ℝ) ^ (1 / 4 : ℝ) := by
        rw [hden]; ring
      _ ≤ 32 * (log2 (n : ℝ)) ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = 32 * ((log2 (n : ℝ)) ^ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ ≤ 1 := by linarith
  let f : BlockVertex 2 n 2 → ℝ := fun v => delta n 2 (v.1.1 + 1)
  have hf_nn : ∀ v, 0 ≤ f v := fun v => le_of_lt (delta_pos (by omega) (by omega) _)
  let S : Finset (Fin N) := univ.filter fun k => 2 ≤ k.1
  let U : Finset (BlockVertex 2 n 2) := univ.filter fun v => 2 ≤ v.1.1
  let T : Finset (BlockVertex 2 n 2 × BlockVertex 2 n 2) :=
    (U ×ˢ U).filter fun uv => uv.1.1.1 < uv.2.1.1
  let T' : Finset (BlockVertex 2 n 2 × BlockVertex 2 n 2) :=
    (U ×ˢ U).filter fun uv => uv.2.1.1 < uv.1.1.1
  let Deq : Finset (BlockVertex 2 n 2 × BlockVertex 2 n 2) :=
    (U ×ˢ U).filter fun uv => uv.1.1 = uv.2.1
  have hS_card : S.card = N - 2 := by
    rw [← Nat.card_Ico 2 N]
    refine Finset.card_bij (fun k _ => k.1) (fun k hk => mem_Ico.mpr ⟨(mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h => Fin.ext h) fun m hm =>
        ⟨⟨m, (mem_Ico.mp hm).2⟩, mem_filter.mpr ⟨mem_univ _, (mem_Ico.mp hm).1⟩, rfl⟩
  have hblk_lb : ∀ k ∈ S, 1800 * (n : ℝ) ≤ ∑ v ∈ blockSet 2 n 2 k, f v := by
    intro k _
    have hsum : ∑ v ∈ blockSet 2 n 2 k, f v =
        (blockSize 2 n 2 (k.1 + 1) : ℝ) * delta n 2 (k.1 + 1) := by
      have hc : ∀ v ∈ blockSet 2 n 2 k, f v = delta n 2 (k.1 + 1) := fun v hv => by
        simp only [f, mem_blockSet_iff.mp hv]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_blockSet, nsmul_eq_mul]
    rw [hsum]
    have hle := le_blockSize 2 n 2 (k.1 + 1)
    rw [div_le_iff₀ (delta_pos (by omega) (by omega) _)] at hle
    norm_num at hle; linarith
  have hblk_ub : ∀ k ∈ S, ∑ v ∈ blockSet 2 n 2 k, f v ≤ 1801 * (n : ℝ) := by
    intro k _
    have hsum : ∑ v ∈ blockSet 2 n 2 k, f v =
        (blockSize 2 n 2 (k.1 + 1) : ℝ) * delta n 2 (k.1 + 1) := by
      have hc : ∀ v ∈ blockSet 2 n 2 k, f v = delta n 2 (k.1 + 1) := fun v hv => by
        simp only [f, mem_blockSet_iff.mp hv]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, card_blockSet, nsmul_eq_mul]
    rw [hsum]
    have hd_pos := delta_pos (n := n) (D := 2) (by omega) (by omega) (k.1 + 1)
    have hlt := blockSize_lt_add_one (r := 2) (n := n) (D := 2) (by omega) (by omega) (k.1 + 1)
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hlt) hd_pos.le
    rw [add_mul, div_mul_cancel₀ _ hd_pos.ne', one_mul] at hmul
    have hd_le_n := delta_le_n (n := n) (D := 2) (by omega) le_rfl (Nat.succ_pos k.1)
    norm_num at hmul; linarith
  have hU_eq : U = S.biUnion (blockSet 2 n 2) := by
    ext v; simp [U, S]
  have hU_sum : ((N - 2 : ℕ) : ℝ) * (1800 * (n : ℝ)) ≤ ∑ v ∈ U, f v := by
    have hdisj : (S : Set (Fin N)).PairwiseDisjoint (blockSet 2 n 2) := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun v h₁ h₂ =>
        hne ((mem_blockSet_iff.mp h₁).symm.trans (mem_blockSet_iff.mp h₂))
    rw [hU_eq, Finset.sum_biUnion hdisj]
    calc
      ((N - 2 : ℕ) : ℝ) * (1800 * (n : ℝ)) = ∑ _k ∈ S, (1800 * (n : ℝ)) := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]
      _ ≤ ∑ k ∈ S, ∑ v ∈ blockSet 2 n 2 k, f v := Finset.sum_le_sum hblk_lb
  have hDeq_sum : ∑ uv ∈ Deq, f uv.1 * f uv.2 ≤ ((N - 2 : ℕ) : ℝ) * (1801 * (n : ℝ)) ^ 2 := by
    have hsub : Deq ⊆ S.biUnion fun k => blockSet 2 n 2 k ×ˢ blockSet 2 n 2 k := by
      intro uv huv
      rcases mem_filter.mp huv with ⟨hprod, heq⟩
      rcases mem_product.mp hprod with ⟨hu, _⟩
      exact mem_biUnion.mpr ⟨uv.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩,
        mem_product.mpr ⟨mem_blockSet_iff.mpr rfl, mem_blockSet_iff.mpr heq.symm⟩⟩
    have hdisj_sq : (S : Set (Fin N)).PairwiseDisjoint
        (fun k => blockSet 2 n 2 k ×ˢ blockSet 2 n 2 k) := fun k₁ _ k₂ _ hne =>
      Finset.disjoint_left.mpr fun uv h₁ h₂ =>
        hne ((mem_blockSet_iff.mp (mem_product.mp h₁).1).symm.trans
          (mem_blockSet_iff.mp (mem_product.mp h₂).1))
    calc
      ∑ uv ∈ Deq, f uv.1 * f uv.2
          ≤ ∑ uv ∈ S.biUnion (fun k => blockSet 2 n 2 k ×ˢ blockSet 2 n 2 k), f uv.1 * f uv.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun uv _ _ => mul_nonneg (hf_nn _) (hf_nn _)
      _ = ∑ k ∈ S, ∑ uv ∈ blockSet 2 n 2 k ×ˢ blockSet 2 n 2 k, f uv.1 * f uv.2 :=
        Finset.sum_biUnion hdisj_sq
      _ = ∑ k ∈ S, (∑ v ∈ blockSet 2 n 2 k, f v) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ ≤ ∑ _k ∈ S, (1801 * (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun k hk => pow_le_pow_left₀
          (Finset.sum_nonneg fun _ _ => hf_nn _) (hblk_ub k hk) 2
      _ = ((N - 2 : ℕ) : ℝ) * (1801 * (n : ℝ)) ^ 2 := by
        rw [Finset.sum_const, hS_card, nsmul_eq_mul]
  have hT'_eq : ∑ uv ∈ T', f uv.1 * f uv.2 = ∑ uv ∈ T, f uv.1 * f uv.2 :=
    Finset.sum_bij (fun uv _ => uv.swap)
      (fun uv huv => by
        rcases mem_filter.mp huv with ⟨hp, hlt⟩
        rcases mem_product.mp hp with ⟨hu, hv⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, hlt⟩)
      (fun _ _ _ _ h => Prod.swap_injective h)
      (fun uv huv => by
        rcases mem_filter.mp huv with ⟨hp, hlt⟩
        rcases mem_product.mp hp with ⟨hu, hv⟩
        exact ⟨uv.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, hlt⟩, Prod.swap_swap uv⟩)
      (fun _ _ => mul_comm _ _)
  have hT_sum : (log2 (log2 (n : ℝ))) ^ 2 / 18 * (1800 * (n : ℝ)) ^ 2 ≤
      ∑ uv ∈ T, f uv.1 * f uv.2 := by
    have hcov : U ×ˢ U = (T ∪ T') ∪ Deq := by
      ext uv
      simp only [mem_union, T, T', Deq, mem_filter]
      constructor
      · intro huv
        rcases lt_trichotomy uv.1.1.1 uv.2.1.1 with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨huv, hlt⟩)
        · exact Or.inr ⟨huv, Fin.ext heq⟩
        · exact Or.inl (Or.inr ⟨huv, hgt⟩)
      · rintro ((⟨huv, _⟩ | ⟨huv, _⟩) | ⟨huv, _⟩) <;> exact huv
    have hdisj1 : Disjoint T T' := Finset.disjoint_left.mpr fun uv h₁ h₂ => by
      have := (mem_filter.mp h₁).2; have := (mem_filter.mp h₂).2; omega
    have hdisj2 : Disjoint (T ∪ T') Deq := Finset.disjoint_left.mpr fun uv h₁ h₂ => by
      have heq : uv.1.1.1 = uv.2.1.1 := congrArg Fin.val (mem_filter.mp h₂).2
      rcases mem_union.mp h₁ with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hsq_eq : (∑ v ∈ U, f v) ^ 2 =
        2 * (∑ uv ∈ T, f uv.1 * f uv.2) + ∑ uv ∈ Deq, f uv.1 * f uv.2 := by
      have h1 : (∑ v ∈ U, f v) ^ 2 = ∑ uv ∈ U ×ˢ U, f uv.1 * f uv.2 := by
        rw [sq, Finset.sum_mul_sum]
        exact (Finset.sum_product (s := U) (t := U) (f := fun uv => f uv.1 * f uv.2)).symm
      rw [h1, hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hT'_eq]
      ring
    have hsq_lb : (((N - 2 : ℕ) : ℝ) * (1800 * (n : ℝ))) ^ 2 ≤ (∑ v ∈ U, f v) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hU_sum 2
    have hN2_ge : log2 (log2 (n : ℝ)) / 3 ≤ ((N - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hN4_ge : log2 (log2 (n : ℝ)) / 3 ≤ ((N - 2 : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have hdiff : ((N - 2 : ℕ) : ℝ) * (((N - 2 : ℕ) : ℝ) - 2) * (1800 * (n : ℝ)) ^ 2 ≤
        (((N - 2 : ℕ) : ℝ) * (1800 * (n : ℝ))) ^ 2 - ((N - 2 : ℕ) : ℝ) * (1801 * (n : ℝ)) ^ 2 := by
      have hnn : (0 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hprod_ge : (log2 (log2 (n : ℝ))) ^ 2 / 9 ≤
        ((N - 2 : ℕ) : ℝ) * (((N - 2 : ℕ) : ℝ) - 2) := by
      have := mul_le_mul hN2_ge hN4_ge (by linarith) (by positivity)
      linarith
    have hprod_mul : (log2 (log2 (n : ℝ))) ^ 2 / 9 * (1800 * (n : ℝ)) ^ 2 ≤
        ((N - 2 : ℕ) : ℝ) * (((N - 2 : ℕ) : ℝ) - 2) * (1800 * (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right hprod_ge (by positivity)
    linarith
  let φ : BlockVertex 2 n 2 × BlockVertex 2 n 2 → Finset (BlockVertex 2 n 2) :=
    fun uv => ({uv.1, uv.2} : Finset _)
  have hφ_inj : Set.InjOn φ T := by
    intro uv₁ h₁ uv₂ h₂ hEq
    dsimp only [φ] at hEq
    have hlt₁ : uv₁.1.1.1 < uv₁.2.1.1 := (mem_filter.mp (mem_coe.mp h₁)).2
    have hlt₂ : uv₂.1.1.1 < uv₂.2.1.1 := (mem_filter.mp (mem_coe.mp h₂)).2
    have hm1 : uv₁.1 ∈ ({uv₂.1, uv₂.2} : Finset _) := hEq ▸ mem_insert_self _ _
    have hm2 : uv₁.2 ∈ ({uv₂.1, uv₂.2} : Finset _) := hEq ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hm1 with h11 | h12
    · rcases mem_insert.mp hm2 with h21 | h22
      · rw [h11, h21] at hlt₁; omega
      · exact Prod.ext h11 (mem_singleton.mp h22)
    · have h12' := mem_singleton.mp h12
      rcases mem_insert.mp hm2 with h21 | h22
      · rw [h12', h21] at hlt₁; omega
      · rw [h12', mem_singleton.mp h22] at hlt₁; omega
  have himg_sub : T.image φ ⊆ univ.filter (fun e : Finset (BlockVertex 2 n 2) => e.card = 2) := by
    intro e he
    rcases mem_image.mp he with ⟨uv, huv, rfl⟩
    have hlt : uv.1.1.1 < uv.2.1.1 := (mem_filter.mp huv).2
    have hne : uv.1 ≠ uv.2 := fun h => by rw [h] at hlt; omega
    exact mem_filter.mpr ⟨mem_univ _, Finset.card_pair hne⟩
  have hn_pow : (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hn_pos]; norm_num
  rw [randomBlockMeasure_def, integral_card_edges_inhomRandomMeasure]
  calc
    720000 * (log2 (log2 (n : ℝ))) ^ 5 * log2 (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)
        = pStar 2 n 2 * ((log2 (log2 (n : ℝ))) ^ 2 / 18 * (1800 * (n : ℝ)) ^ 2) := by
      rw [hpStar_eq, ← hn_pow]; ring
    _ ≤ pStar 2 n 2 * ∑ uv ∈ T, f uv.1 * f uv.2 :=
      mul_le_mul_of_nonneg_left hT_sum (le_of_lt (pStar_pos le_rfl (by omega) le_rfl))
    _ = ∑ uv ∈ T, (edgeProb 2 n 2 (φ uv) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv huv => ?_
      rcases mem_filter.mp huv with ⟨hp, hlt⟩
      rcases mem_product.mp hp with ⟨hu, hv⟩
      have hne : uv.1 ≠ uv.2 := fun h => by rw [h] at hlt; omega
      rw [edgeProb_coe le_rfl (by omega) le_rfl, edgeProbReal_eq_min_prod, Finset.prod_pair hne,
        min_eq_right (hpStar_prod_le_one uv.1 uv.2 (mem_filter.mp hu).2 (mem_filter.mp hv).2)]
    _ = ∑ e ∈ T.image φ, (edgeProb 2 n 2 e : ℝ) :=
      (Finset.sum_image (f := fun e => (edgeProb 2 n 2 e : ℝ)) hφ_inj).symm
    _ ≤ ∑ e ∈ univ.filter (fun e : Finset (BlockVertex 2 n 2) => e.card = 2),
          (edgeProb 2 n 2 e : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun e _ _ => (edgeProb 2 n 2 e).2.1

/-- **Counterexample to literal Proposition 4.2(c)**: at `r = 2, D = 2`, the edge count of
`Γ(2, n, 2)` asymptotically almost surely strictly exceeds the literal bound
`2 (20 · 3^2 · 2)^2 (log₂ log₂ n)^5 (log₂ n)^{2/2} n^{2 - 1/2}`. -/
theorem modelprops_c_literal_false :
    Tendsto (fun n : ℕ => (randomBlockMeasure 2 n 2).real
      {Γ | 2 * (20 * (3 : ℝ) ^ (2 : ℕ) * (2 : ℝ)) ^ (2 : ℕ) *
          (log2 (log2 (n : ℝ))) ^ (2 * 2 + 1) *
          (log2 (n : ℝ)) ^ (2 / (2 : ℝ)) *
          (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ)) < (Γ.edges.card : ℝ)})
      atTop (nhds 1) := by
  have hlow : Tendsto (fun n : ℕ => 1 - Real.exp (-(n : ℝ) / 8)) atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_exp_neg_div_zero (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [expected_edges_r2_D2_ge_eventually,
      expected_edges_ge_eventually (r := 2) (D := 2) le_rfl le_rfl,
      eventually_ge_atTop 16] with n hE_big hE_n hn16
    set μ := randomBlockMeasure 2 n 2
    set B : ℝ := 2 * (20 * (3 : ℝ) ^ (2 : ℕ) * (2 : ℝ)) ^ (2 : ℕ) *
      (log2 (log2 (n : ℝ))) ^ (2 * 2 + 1) *
      (log2 (n : ℝ)) ^ (2 / (2 : ℝ)) *
      (n : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ))
    set A : Set (TauCeti.UniformHypergraph 2 (BlockVertex 2 n 2)) := {Γ | B < (Γ.edges.card : ℝ)}
    have hA_meas : MeasurableSet A :=
      measurableSet_lt measurable_const (measurable_edges_card 2 n 2)
    have hcompl : μ.real A = 1 - μ.real Aᶜ := by
      have := probReal_compl_eq_one_sub (μ := μ) hA_meas
      linarith
    have hB_eq : B = 259200 * (log2 (log2 (n : ℝ))) ^ 5 * log2 (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      dsimp only [B]
      rw [show (2 : ℝ) / (2 : ℝ) = 1 by norm_num, Real.rpow_one,
        show (2 : ℝ) - 1 / (2 : ℝ) = 3 / 2 by norm_num]
      ring
    have hfactor_pos : 0 < (log2 (log2 (n : ℝ))) ^ 5 * log2 (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hlog4 : (4 : ℝ) ≤ log2 (n : ℝ) := log2_ge_of_pow_le (m := 4) (by omega)
      have hll_pos : 0 < log2 (log2 (n : ℝ)) := log2_pos (by linarith)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      positivity
    have hsub : Aᶜ ⊆ {Γ | (Γ.edges.card : ℝ) ≤ (1 - 1 / 2) * (∫ H, (H.edges.card : ℝ) ∂μ)} := by
      intro Γ hΓ
      have hle : (Γ.edges.card : ℝ) ≤ B := not_lt.mp hΓ
      change (Γ.edges.card : ℝ) ≤ (1 - 1 / 2) * (∫ H, (H.edges.card : ℝ) ∂μ)
      linarith
    have hch := chernoff_lower_edges 2 n 2 (δ := 1 / 2) (by norm_num)
    have hE_ge_n : (n : ℝ) ≤ ∫ H, (H.edges.card : ℝ) ∂μ := by
      norm_num at hE_n; exact hE_n
    have hexp_le : Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) * (∫ H, (H.edges.card : ℝ) ∂μ)) ≤
        Real.exp (-(n : ℝ) / 8) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul : -((1 / 2 : ℝ) ^ 2 / 2) * (∫ H, (H.edges.card : ℝ) ∂μ) =
          -(∫ H, (H.edges.card : ℝ) ∂μ) / 8 := by ring
      rw [hmul]
      exact div_le_div_of_nonneg_right (neg_le_neg hE_ge_n) (by norm_num)
    change 1 - Real.exp (-(n : ℝ) / 8) ≤ μ.real A
    rw [hcompl]
    linarith [(measureReal_mono hsub).trans (hch.trans hexp_le)]
  · exact Filter.Eventually.of_forall fun n => measureReal_le_one_of_prob _ _

end Papers.arxiv_2511_23341
