module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22624.UniformlyBounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Theorem (Theorem 1)

Formalization of Theorem 1 (`theorem:main`, `main.tex:305-324`) of Brodutch, Baimetov, Tham, and
Delfosse, *Recursive Clifford noise reduction* (`arXiv:2511.22624`), together with an explicit
counterexample showing that the tiny-circuit sub-regime `s p ≤ √(n p)` requires a linear size
condition `s = Ω(n)` for `ω_G ≤ 24`, and a non-degenerate family witness with `n_k = (k + 1)^2`,
`s_k = (k + 1)^4`, `p_k = (k + 1)^{-3}` exercising unbounded recursion depth `D_k → ∞`.

## Main definitions

- `Papers.arxiv_2511_22624.mainDepth`: recursion depth `D = max 1 ⌈log_2(s p) + 1⌉₊`.
- `Papers.arxiv_2511_22624.CliffordCircuitFamily`: family of `n_k`-qubit Clifford circuits
  `C_k : Cslib.Quantum.Circuit (n_k)` with `1 ≤ n_k` and `1 ≤ (C_k).length`.
- `Papers.arxiv_2511_22624.allXCliffordCircuit`: concrete non-identity `n`-qubit Clifford
  circuit of arbitrary length `s` used in the family witness.

## Main results

- `Papers.arxiv_2511_22624.four_pow_mainDepth_le`: for every `s p > 1`,
  `4 ^ (mainDepth s p) ≤ 24 * ⌈(s p)^4⌉₊` (repairing the broken `2 * 12^D` step of `main.tex:322`).
- `Papers.arxiv_2511_22624.tendsto_paramR_mul_sqrt_np_zero` and
  `tendsto_rsvBlockSize_mul_p_zero`: as `n p → 0`, both `R(p, n) * √(n p) → 0` and `m p → 0`.
- `Papers.arxiv_2511_22624.theorem_main_large_circuits`: Theorem 1 in the recursive regime
  `s_k p_k > 1`, unconditional on `s_k / n_k`, with explicit `q_k ≤ (5/3) β(c, n_k) p_k → 0`.
- `Papers.arxiv_2511_22624.theorem_main`: full Theorem 1 (`theorem:main`, `main.tex:305-307`) on
  families of Clifford circuits covering both `s_k p_k > 1` and `s_k p_k ≤ 1`.
- `Papers.arxiv_2511_22624.thm1_tiny_circuit_gateOverhead_counterexample`: compiling
  counterexample showing that `s p ≤ 1` with `(A_P + A_I) n > 23 s` makes `ω_G > 24` for every
  depth-1 `CliNR_{1, r}` circuit.
- `Papers.arxiv_2511_22624.theorem_main_witness`: non-degenerate intended-domain witness of
  `theorem_main` with quadratic circuit size `s_k = n_k^2` and unbounded depth `D_k → ∞`.
-/

namespace Papers.arxiv_2511_22624

public section

open Filter Topology
open InformationTheory.Coding

/-! ### 1. Recursion depth `D = max 1 ⌈log_2(s p) + 1⌉₊` and power bounds -/

/-- Recursion depth `D = max {1, ⌈log_2(s p) + 1⌉₊}` of Theorem 1 (`main.tex:306`). -/
@[expose] noncomputable def mainDepth (s : ℕ) (p : ℝ) : ℕ :=
  max 1 ⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊

theorem one_le_mainDepth (s : ℕ) (p : ℝ) : 1 ≤ mainDepth s p :=
  le_max_left 1 _

theorem mainDepth_eq_one_of_le_one {s : ℕ} {p : ℝ} (hsp0 : 0 < (s : ℝ) * p)
    (hsp1 : (s : ℝ) * p ≤ 1) : mainDepth s p = 1 := by
  unfold mainDepth
  have hlog : Real.logb 2 ((s : ℝ) * p) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt hsp0) hsp1
  have hceil : ⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
  exact max_eq_left hceil

theorem two_le_mainDepth_of_one_lt {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    2 ≤ mainDepth s p := by
  unfold mainDepth
  have hlog : 0 < Real.logb 2 ((s : ℝ) * p) := Real.logb_pos (by norm_num) hsp
  have hlt1 : (1 : ℝ) < Real.logb 2 ((s : ℝ) * p) + 1 := by linarith
  have hge2 : 2 ≤ ⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ := by
    by_contra h
    push Not at h
    have hle1 : ⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ ≤ 1 := by omega
    have hle1_r : Real.logb 2 ((s : ℝ) * p) + 1 ≤ 1 := by
      simpa using (Nat.ceil_le.mp hle1)
    linarith
  exact le_trans hge2 (le_max_right 1 _)

theorem mainDepth_eq_ceil_of_one_lt {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    mainDepth s p = ⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ := by
  have hge2 := two_le_mainDepth_of_one_lt hsp
  unfold mainDepth at hge2 ⊢
  omega

theorem mul_le_two_pow_mainDepth_sub_one {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    (s : ℝ) * p ≤ (2 : ℝ) ^ (mainDepth s p - 1) := by
  have hD_eq := mainDepth_eq_ceil_of_one_lt hsp
  have hD_ge2 := two_le_mainDepth_of_one_lt hsp
  have hceil : Real.logb 2 ((s : ℝ) * p) + 1 ≤ (mainDepth s p : ℝ) := by
    rw [hD_eq]; exact Nat.le_ceil _
  have hlog_le : Real.logb 2 ((s : ℝ) * p) ≤ ((mainDepth s p - 1 : ℕ) : ℝ) := by
    have hcast : ((mainDepth s p - 1 : ℕ) : ℝ) = (mainDepth s p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    linarith
  rw [← Real.rpow_natCast (2 : ℝ) (mainDepth s p - 1)]
  exact (Real.logb_le_iff_le_rpow (by norm_num) (by linarith)).mp hlog_le

/-- Key repaired inequality for Theorem 1's gate overhead: for EVERY `s p > 1`,
`4 ^ (mainDepth s p) ≤ 24 * ⌈(s p)^4⌉₊`, replacing the broken `2 * 12^D < 24 * ⌈(s p)^4⌉₊` step
of `main.tex:322`. -/
theorem four_pow_mainDepth_le {s : ℕ} {p : ℝ} (hsp : 1 < (s : ℝ) * p) :
    (4 : ℝ) ^ (mainDepth s p) ≤ 24 * (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) := by
  have hD_ge2 := two_le_mainDepth_of_one_lt hsp
  have hD_eq := mainDepth_eq_ceil_of_one_lt hsp
  have hlt_ceil : (mainDepth s p : ℝ) - 1 < Real.logb 2 ((s : ℝ) * p) + 1 := by
    have hpos : 0 < mainDepth s p := by omega
    rw [hD_eq] at hpos ⊢
    have hiff := (Nat.ceil_eq_iff (Nat.ne_of_gt hpos)).mp rfl
    have hcast : ((⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ - 1 : ℕ) : ℝ) =
        (⌈Real.logb 2 ((s : ℝ) * p) + 1⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    linarith [hiff.1]
  have hlt_log : ((mainDepth s p - 2 : ℕ) : ℝ) < Real.logb 2 ((s : ℝ) * p) := by
    have hcast : ((mainDepth s p - 2 : ℕ) : ℝ) = (mainDepth s p : ℝ) - 2 := by
      rw [Nat.cast_sub hD_ge2]; norm_num
    linarith
  have h2_lt : (2 : ℝ) ^ (mainDepth s p - 2) < (s : ℝ) * p := by
    rw [← Real.rpow_natCast (2 : ℝ) (mainDepth s p - 2)]
    exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mp hlt_log
  have h16_lt : (16 : ℝ) ^ (mainDepth s p - 2) < ((s : ℝ) * p) ^ 4 := by
    have hpow : ((2 : ℝ) ^ (mainDepth s p - 2)) ^ 4 < ((s : ℝ) * p) ^ 4 :=
      pow_lt_pow_left₀ h2_lt (by positivity) (by norm_num)
    have heq : ((2 : ℝ) ^ (mainDepth s p - 2)) ^ 4 = (16 : ℝ) ^ (mainDepth s p - 2) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    linarith
  have h4_le_16 : (4 : ℝ) ^ (mainDepth s p - 2) ≤ (16 : ℝ) ^ (mainDepth s p - 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hD_split : mainDepth s p = (mainDepth s p - 2) + 2 := by omega
  have hceil4 : ((s : ℝ) * p) ^ 4 ≤ (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) := Nat.le_ceil _
  calc
    (4 : ℝ) ^ (mainDepth s p)
      = (4 : ℝ) ^ ((mainDepth s p - 2) + 2) := by rw [← hD_split]
    _ = 16 * (4 : ℝ) ^ (mainDepth s p - 2) := by rw [pow_add]; ring
    _ ≤ 16 * (16 : ℝ) ^ (mainDepth s p - 2) := by linarith
    _ ≤ 16 * ((s : ℝ) * p) ^ 4 := by linarith
    _ ≤ 16 * (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) := by linarith
    _ ≤ 24 * (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) := by
        have h0 : (0 : ℝ) ≤ (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) := Nat.cast_nonneg _
        linarith

/-! ### 2. Asymptotic bounds as `n p → 0` -/

/-- Elementary lower bound `(1 - p)^s ≥ 1 / 4` (hence `g_p(s) ≤ 3 / 4`) whenever `0 ≤ p ≤ 1 / 20`
and `s * p ≤ 1`, obtained by splitting `s = 4 * (s / 4) + s % 4` and applying Bernoulli. -/
theorem gp_le_three_fourths_of_mul_le_one {s : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp20 : p ≤ 1 / 20)
    (hsp : (s : ℝ) * p ≤ 1) : gp p s ≤ 3 / 4 := by
  rw [gp_eq_one_sub_pow]
  have hp1 : p ≤ 1 := by linarith
  have hq_nat : 4 * (s / 4) ≤ s := Nat.mul_div_le s 4
  have hq_r : (4 : ℝ) * ((s / 4 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hq_nat
  have hqp : ((s / 4 : ℕ) : ℝ) * p ≤ 1 / 4 := by nlinarith
  have hq_lb : (3 : ℝ) / 4 ≤ (1 - p) ^ (s / 4) := by
    have hb := one_sub_mul_le_one_sub_pow hp1 (s / 4)
    linarith
  have hr_nat : s % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt s (by omega))
  have hr_r : ((s % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hr_nat
  have hrp : ((s % 4 : ℕ) : ℝ) * p ≤ 3 / 20 := by nlinarith
  have hr_lb : (17 : ℝ) / 20 ≤ (1 - p) ^ (s % 4) := by
    have hb := one_sub_mul_le_one_sub_pow hp1 (s % 4)
    linarith
  have hsplit : (1 - p) ^ s = ((1 - p) ^ (s / 4)) ^ 4 * (1 - p) ^ (s % 4) := by
    have hs : s = (s / 4) * 4 + s % 4 := by omega
    conv_lhs => rw [hs, pow_add, pow_mul]
  have hpow4 : (3 / 4 : ℝ) ^ 4 ≤ ((1 - p) ^ (s / 4)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hq_lb 4
  have hprod : (1 : ℝ) / 4 ≤ (1 - p) ^ s := by
    rw [hsplit]
    calc
      (1 : ℝ) / 4 ≤ (3 / 4 : ℝ) ^ 4 * (17 / 20) := by norm_num
      _ ≤ ((1 - p) ^ (s / 4)) ^ 4 * (1 - p) ^ (s % 4) :=
          mul_le_mul hpow4 hr_lb (by norm_num) (by positivity)
  linarith

/-- Pointwise logarithmic upper bound on `paramR c p n` when `0 < n * p ≤ 1`. -/
theorem paramR_le_const_add_neg_log {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hnp1 : (n : ℝ) * p ≤ 1) :
    (paramR c p n : ℝ) ≤
      (Real.log ((c.aP : ℝ) + 1) / Real.log 2 + 1) +
        (1 / Real.log 2) * (-Real.log ((n : ℝ) * p)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hAv_ge1 : (1 : ℝ) ≤ (c.aV : ℝ) := by exact_mod_cast hAv
  have hu_pos : 0 < (n : ℝ) * p := mul_pos hn_pos hp0
  have hK_ge1 : (1 : ℝ) ≤ (c.aP : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) c.aP]
  have hnum_pos : 0 < p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by positivity
  have hden_pos : 0 < 2 * (c.aV : ℝ) * (n : ℝ) * p := by positivity
  have hnum_le : p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 ≤ (c.aP : ℝ) + 1 := by
    have : p * (c.aP : ℝ) * (n : ℝ) = (c.aP : ℝ) * ((n : ℝ) * p) := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) c.aP]
  have hden_ge : (n : ℝ) * p ≤ 2 * (c.aV : ℝ) * (n : ℝ) * p := by nlinarith
  have hquot_le : (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) /
      (2 * (c.aV : ℝ) * (n : ℝ) * p) ≤ ((c.aP : ℝ) + 1) / ((n : ℝ) * p) :=
    div_le_div₀ (by positivity) hnum_le hu_pos hden_ge
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.logb 2 (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) -
      Real.logb 2 (2 * (c.aV : ℝ) * (n : ℝ) * p) ≤
      (Real.log ((c.aP : ℝ) + 1) - Real.log ((n : ℝ) * p)) / Real.log 2 := by
    rw [← Real.logb_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
    have hmono := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (div_pos hnum_pos hden_pos) hquot_le
    refine hmono.trans_eq ?_
    rw [Real.logb, Real.log_div (by linarith) (ne_of_gt hu_pos)]
  have hrhs_nonneg : 0 ≤ (Real.log ((c.aP : ℝ) + 1) - Real.log ((n : ℝ) * p)) / Real.log 2 := by
    have hlogK : 0 ≤ Real.log ((c.aP : ℝ) + 1) := Real.log_nonneg hK_ge1
    have hlogu : Real.log ((n : ℝ) * p) ≤ 0 := Real.log_nonpos (le_of_lt hu_pos) hnp1
    exact div_nonneg (by linarith) (le_of_lt hlog2_pos)
  have hR_le : (paramR c p n : ℝ) ≤
      (Real.log ((c.aP : ℝ) + 1) - Real.log ((n : ℝ) * p)) / Real.log 2 + 1 := by
    unfold paramR
    by_cases hneg : Real.logb 2 (p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3) -
        Real.logb 2 (2 * (c.aV : ℝ) * (n : ℝ) * p) ≤ 0
    · rw [Nat.ceil_eq_zero.mpr hneg, Nat.cast_zero]
      linarith
    · push Not at hneg
      have hlt := Nat.ceil_lt_add_one (le_of_lt hneg)
      linarith
  have heq : (Real.log ((c.aP : ℝ) + 1) - Real.log ((n : ℝ) * p)) / Real.log 2 + 1 =
      (Real.log ((c.aP : ℝ) + 1) / Real.log 2 + 1) +
        (1 / Real.log 2) * (-Real.log ((n : ℝ) * p)) := by ring
  linarith

/-- As `n_k p_k → 0`, `R(p_k, n_k) * √(n_k p_k) → 0`. -/
theorem tendsto_paramR_mul_sqrt_np_zero {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ → ℕ} {p : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k)
    (hnp : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (paramR c (p k) (n k) : ℝ) * Real.sqrt ((n k : ℝ) * p k))
      atTop (𝓝 0) := by
  have hu_pos : ∀ k, 0 < (n k : ℝ) * p k := fun k ↦
    mul_pos (by exact_mod_cast hn k) (hp0 k)
  have hnhdsGT : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnp
      (Eventually.of_forall fun k ↦ hu_pos k)
  have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hnp
  have hlog_tend :
      Tendsto (fun k ↦ -(Real.log ((n k : ℝ) * p k) / ((n k : ℝ) * p k) ^ (-(1 / 2 : ℝ))))
        atTop (𝓝 0) := by
    have h0 := (tendsto_log_div_rpow_nhdsGT_zero (r := -(1 / 2 : ℝ)) (by norm_num)).comp hnhdsGT
    simpa using h0.neg
  set C1 : ℝ := Real.log ((c.aP : ℝ) + 1) / Real.log 2 + 1
  set C2 : ℝ := 1 / Real.log 2
  have hrhs_tend :
      Tendsto (fun k ↦ C1 * Real.sqrt ((n k : ℝ) * p k) +
        C2 * (-(Real.log ((n k : ℝ) * p k) / ((n k : ℝ) * p k) ^ (-(1 / 2 : ℝ)))))
        atTop (𝓝 0) := by
    have h1 := hsqrt_tend.const_mul C1
    have h2 := hlog_tend.const_mul C2
    simpa using h1.add h2
  have hev_le1 : ∀ᶠ k in atTop, (n k : ℝ) * p k ≤ 1 := by
    have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact (hnp.eventually hmem).mono fun k hk ↦ le_of_lt hk
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) ?_
  filter_upwards [hev_le1] with k hk1
  have hR := paramR_le_const_add_neg_log hAv (hn k) (hp0 k) hk1
  have hsqrt_eq : Real.sqrt ((n k : ℝ) * p k) = (((n k : ℝ) * p k) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (le_of_lt (hu_pos k)), inv_inv]
  have hmul := mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg ((n k : ℝ) * p k))
  have hident :
      (C1 + C2 * (-Real.log ((n k : ℝ) * p k))) * Real.sqrt ((n k : ℝ) * p k) =
        C1 * Real.sqrt ((n k : ℝ) * p k) +
          C2 * (-(Real.log ((n k : ℝ) * p k) / ((n k : ℝ) * p k) ^ (-(1 / 2 : ℝ)))) := by
    rw [div_eq_mul_inv, ← hsqrt_eq]
    ring
  linarith

/-- As `n_k p_k → 0`, `m_k p_k / √(n_k p_k) → 0` (and in particular `m_k p_k → 0`). -/
theorem tendsto_rsvBlockSize_mul_p_div_sqrt_zero {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ → ℕ} {p : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k)
    (hnp : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k /
        Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
  have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hnp
  have hRsqrt := tendsto_paramR_mul_sqrt_np_zero hAv hn hp0 hnp
  have hrhs_tend : Tendsto (fun k ↦ (c.aP : ℝ) * Real.sqrt ((n k : ℝ) * p k) +
      ((c.aV : ℝ) + (c.bV : ℝ)) *
        ((paramR c (p k) (n k) : ℝ) * Real.sqrt ((n k : ℝ) * p k))) atTop (𝓝 0) := by
    simpa using (hsqrt_tend.const_mul (c.aP : ℝ)).add (hRsqrt.const_mul ((c.aV : ℝ) + (c.bV : ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tend
    (Eventually.of_forall fun k ↦
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hp0 k))) (Real.sqrt_nonneg _))
    (Eventually.of_forall fun k ↦ ?_)
  have hn_ge1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn k
  have hu_pos : 0 < (n k : ℝ) * p k := mul_pos (by linarith) (hp0 k)
  have hsqrt_pos : 0 < Real.sqrt ((n k : ℝ) * p k) := Real.sqrt_pos.mpr hu_pos
  have hsq : Real.sqrt ((n k : ℝ) * p k) * Real.sqrt ((n k : ℝ) * p k) = (n k : ℝ) * p k :=
    Real.mul_self_sqrt (le_of_lt hu_pos)
  rw [div_le_iff₀ hsqrt_pos, rsvBlockSize_eq_add]
  push_cast
  have hbv_le : (c.bV : ℝ) ≤ (c.bV : ℝ) * (n k : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) c.bV]
  have h1 : (c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ) ≤ ((c.aV : ℝ) + (c.bV : ℝ)) * (n k : ℝ) := by
    linarith
  have h2 : (paramR c (p k) (n k) : ℝ) * ((c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ)) ≤
      (paramR c (p k) (n k) : ℝ) * (((c.aV : ℝ) + (c.bV : ℝ)) * (n k : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hm_le : ((c.aP : ℝ) * (n k : ℝ) +
      (paramR c (p k) (n k) : ℝ) * ((c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ))) * p k ≤
      (c.aP : ℝ) * ((n k : ℝ) * p k) +
        ((c.aV : ℝ) + (c.bV : ℝ)) * (paramR c (p k) (n k) : ℝ) * ((n k : ℝ) * p k) := by
    have h3 := mul_le_mul_of_nonneg_right (add_le_add_left h2 ((c.aP : ℝ) * (n k : ℝ)))
      (le_of_lt (hp0 k))
    linarith
  have hrhs_eq : ((c.aP : ℝ) * Real.sqrt ((n k : ℝ) * p k) +
      ((c.aV : ℝ) + (c.bV : ℝ)) *
        ((paramR c (p k) (n k) : ℝ) * Real.sqrt ((n k : ℝ) * p k))) *
      Real.sqrt ((n k : ℝ) * p k) =
      (c.aP : ℝ) * ((n k : ℝ) * p k) +
        ((c.aV : ℝ) + (c.bV : ℝ)) * (paramR c (p k) (n k) : ℝ) * ((n k : ℝ) * p k) := by
    calc
      _ = ((c.aP : ℝ) + ((c.aV : ℝ) + (c.bV : ℝ)) * (paramR c (p k) (n k) : ℝ)) *
            (Real.sqrt ((n k : ℝ) * p k) * Real.sqrt ((n k : ℝ) * p k)) := by ring
      _ = _ := by rw [hsq]; ring
  linarith

/-- As `n_k p_k → 0`, the RSV block error budget `m_k p_k → 0`. -/
theorem tendsto_rsvBlockSize_mul_p_zero {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n : ℕ → ℕ} {p : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k)
    (hnp : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k)
      atTop (𝓝 0) := by
  have h1 := tendsto_rsvBlockSize_mul_p_div_sqrt_zero hAv hn hp0 hnp
  have h2 : Tendsto (fun k ↦ Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hnp
  have hmul : Tendsto (fun k ↦ ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k /
      Real.sqrt ((n k : ℝ) * p k)) * Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine hmul.congr fun k ↦ ?_
  have hpos : 0 < Real.sqrt ((n k : ℝ) * p k) :=
    Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn k) (hp0 k))
  exact div_mul_cancel₀ _ (ne_of_gt hpos)

/-- As `n_k p_k → 0`, `betaFactor c (n_k) * p_k → 0`. -/
theorem tendsto_betaFactor_mul_p_zero (c : ImplementationConstants)
    {n : ℕ → ℕ} {p : ℕ → ℝ} (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k)
    (hnp : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝 0)) :
    Tendsto (fun k ↦ betaFactor c (n k) * p k) atTop (𝓝 0) := by
  set K : ℝ := (18 * (4 * (c.aV : ℝ) + 2 * (c.bV : ℝ)) + 3 * (c.aI : ℝ)) / 2
  have hK_tend : Tendsto (fun k ↦ K * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa using hnp.const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_tend
    (Eventually.of_forall fun k ↦ mul_nonneg (betaFactor_nonneg c (n k)) (le_of_lt (hp0 k)))
    (Eventually.of_forall fun k ↦ ?_)
  have hn_ge1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn k
  have hbv : (c.bV : ℝ) ≤ (c.bV : ℝ) * (n k : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) c.bV]
  have hcoef : betaFactor c (n k) ≤ K * (n k : ℝ) := by
    rw [betaFactor_eq_div]
    dsimp only [K]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (le_of_lt (hp0 k))
  linarith

/-! ### 3. Single-level `D = 1` bounds for `s p ≤ 1` (`main.tex:311`) -/

/-- Sub-regime `√(n p) < s p ≤ 1` (`D = 1`): `CliNR_{1, R}` achieves logical error `O(n p)` and
gate overhead `≤ (40 / 9) * (1 + m / s) + A_I n / s`. -/
theorem clinr1_mid_regime_bounds {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n s : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp20 : p ≤ 1 / 20)
    (hs_pos : 0 < s) (hsp1 : (s : ℝ) * p ≤ 1)
    (hmp : (rsvBlockSize c n (paramR c p n) : ℝ) * p ≤ 1 / 10) :
    let R := paramR c p n
    clinr1ErrorBound c n R p (gp p s) ≤
        (40 / 9 : ℝ) * (5 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p +
          (c.aI : ℝ) * (n : ℝ) * p ∧
      clinr1OverheadBound c n R p (gp p s) (s : ℝ) ≤
        (40 / 9 : ℝ) * (1 + (rsvBlockSize c n R : ℝ) / (s : ℝ)) +
          (c.aI : ℝ) * (n : ℝ) / (s : ℝ) := by
  intro R
  have hp1 : p < 1 := by linarith
  have hgp_le : gp p s ≤ 3 / 4 := gp_le_three_fourths_of_mul_le_one (le_of_lt hp0) hp20 hsp1
  have hbern_m : (9 : ℝ) / 10 ≤ (1 - p) ^ rsvBlockSize c n R := by
    have hb := one_sub_mul_le_one_sub_pow (le_of_lt hp1) (rsvBlockSize c n R)
    linarith
  have hden_ge : (9 : ℝ) / 40 ≤ (1 - p) ^ rsvBlockSize c n R * (1 - gp p s) := by nlinarith
  have h2R_le : (2 : ℝ) ^ (-(R : ℤ)) ≤ 3 * (c.aV : ℝ) * (n : ℝ) * p := by
    have hR := two_zpow_neg_paramR_le hAv hn hp0
    have hden_ge23 : (2 : ℝ) / 3 ≤ p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) + 2 / 3 := by
      have : 0 ≤ p * (c.aP : ℝ) * (n : ℝ) * (1 - 2 / 3) := by positivity
      linarith
    have hdiv := div_le_div₀ (by positivity : 0 ≤ 2 * (c.aV : ℝ) * (n : ℝ) * p) le_rfl
      (by norm_num : (0 : ℝ) < 2 / 3) hden_ge23
    have h3 : 2 * (c.aV : ℝ) * (n : ℝ) * p / (2 / 3) = 3 * (c.aV : ℝ) * (n : ℝ) * p := by ring
    linarith
  constructor
  · rw [clinr1ErrorBound_eq_split, clinr1ErrorBoundSplit_eq_add]
    have h1m_le1 : 1 - (1 - p) ^ (c.aP * n) * (1 - gp p s) ≤ 1 := by
      have : 0 ≤ (1 - p) ^ (c.aP * n) * (1 - gp p s) :=
        mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
      linarith
    have hrsp_le : (1 - (1 - p) ^ (c.aP * n) * (1 - gp p s)) * (2 : ℝ) ^ (-(R : ℤ)) ≤
        3 * (c.aV : ℝ) * (n : ℝ) * p := by
      calc
        _ ≤ 1 * (2 : ℝ) ^ (-(R : ℤ)) := mul_le_mul_of_nonneg_right h1m_le1 (by positivity)
        _ = (2 : ℝ) ^ (-(R : ℤ)) := one_mul _
        _ ≤ 3 * (c.aV : ℝ) * (n : ℝ) * p := h2R_le
    have hrsv_le : 2 * gp p (c.aV * n + c.bV) ≤ 2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p := by
      have h := gp_le_mul (le_of_lt hp1) (c.aV * n + c.bV)
      push_cast at h; linarith
    have hrsi_le : gp p (c.aI * n) ≤ (c.aI : ℝ) * (n : ℝ) * p := by
      have h := gp_le_mul (le_of_lt hp1) (c.aI * n)
      push_cast at h; linarith
    have hnum_le : (1 - (1 - p) ^ (c.aP * n) * (1 - gp p s)) * (2 : ℝ) ^ (-(R : ℤ)) +
        2 * gp p (c.aV * n + c.bV) ≤ (5 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p := by
      linarith
    have hdiv := div_le_div₀ (by positivity) hnum_le (by norm_num : (0 : ℝ) < 9 / 40) hden_ge
    have heq : ((5 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p) / (9 / 40) =
        (40 / 9 : ℝ) * (5 * (c.aV : ℝ) * (n : ℝ) + 2 * (c.bV : ℝ)) * p := by ring
    linarith
  · rw [clinr1OverheadBound_eq_add]
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hnum0 : 0 ≤ (rsvBlockSize c n R : ℝ) + (s : ℝ) := by positivity
    have hden_s_ge : (s : ℝ) * (9 / 40) ≤
        (s : ℝ) * (1 - p) ^ rsvBlockSize c n R * (1 - gp p s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hden_ge (le_of_lt hs_pos_r)
    have hdiv := div_le_div₀ hnum0 le_rfl (by positivity : (0 : ℝ) < (s : ℝ) * (9 / 40)) hden_s_ge
    have hsimp : ((rsvBlockSize c n R : ℝ) + (s : ℝ)) / ((s : ℝ) * (9 / 40)) +
        (c.aI : ℝ) * (n : ℝ) / (s : ℝ) =
        (40 / 9 : ℝ) * (1 + (rsvBlockSize c n R : ℝ) / (s : ℝ)) +
          (c.aI : ℝ) * (n : ℝ) / (s : ℝ) := by
      field_simp [ne_of_gt hs_pos_r]
      ring
    linarith

/-- Sub-regime `s p ≤ √(n p)` (`D = 1`): `CliNR_{1, 0}` achieves vanishing logical error
`≤ 2 * (A_P n p + s p + 2 (A_V n + B_V) p) + A_I n p` and gate overhead `≤ 24` whenever
`(A_P + A_I) n ≤ 20 s`. -/
theorem clinr1_tiny_regime_bounds {c : ImplementationConstants}
    {n s : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs_pos : 0 < s)
    (haPp : (c.aP : ℝ) * (n : ℝ) * p ≤ 1 / 20) (hsp : (s : ℝ) * p ≤ 1 / 20)
    (hsize : (c.aP + c.aI) * n ≤ 20 * s) :
    clinr1ErrorBound c n 0 p (gp p s) ≤
        2 * ((c.aP : ℝ) * (n : ℝ) * p + (s : ℝ) * p +
          2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p) + (c.aI : ℝ) * (n : ℝ) * p ∧
      clinr1OverheadBound c n 0 p (gp p s) (s : ℝ) ≤ 24 := by
  have hm0 : rsvBlockSize c n 0 = c.aP * n := rsvBlockSize_zero c n
  have hbern_aP : (19 : ℝ) / 20 ≤ (1 - p) ^ (c.aP * n) := by
    have hb := one_sub_mul_le_one_sub_pow (le_of_lt hp1) (c.aP * n)
    push_cast at hb; linarith
  have hgp_le : gp p s ≤ (s : ℝ) * p := gp_le_mul (le_of_lt hp1) s
  have hden_ge : (9 : ℝ) / 10 ≤ (1 - p) ^ (c.aP * n) * (1 - gp p s) := by nlinarith
  constructor
  · rw [clinr1ErrorBound_eq_split, clinr1ErrorBoundSplit_eq_add, hm0]
    have hrsp_le : (1 - (1 - p) ^ (c.aP * n) * (1 - gp p s)) * (2 : ℝ) ^ (-(0 : ℤ)) ≤
        (c.aP : ℝ) * (n : ℝ) * p + (s : ℝ) * p := by
      have hb_aP := one_sub_mul_le_one_sub_pow (le_of_lt hp1) (c.aP * n)
      push_cast at hb_aP
      have h1 : (1 - (c.aP : ℝ) * (n : ℝ) * p) * (1 - (s : ℝ) * p) ≤
          (1 - p) ^ (c.aP * n) * (1 - gp p s) :=
        mul_le_mul hb_aP (by linarith) (by linarith) (by positivity)
      have hprod_nn : 0 ≤ ((c.aP : ℝ) * (n : ℝ) * p) * ((s : ℝ) * p) := by positivity
      simp only [neg_zero, zpow_zero, mul_one]
      nlinarith
    have hrsv_le : 2 * gp p (c.aV * n + c.bV) ≤ 2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p := by
      have h := gp_le_mul (le_of_lt hp1) (c.aV * n + c.bV)
      push_cast at h; linarith
    have hrsi_le : gp p (c.aI * n) ≤ (c.aI : ℝ) * (n : ℝ) * p := by
      have h := gp_le_mul (le_of_lt hp1) (c.aI * n)
      push_cast at h; linarith
    have hnum_le : (1 - (1 - p) ^ (c.aP * n) * (1 - gp p s)) * (2 : ℝ) ^ (-(0 : ℤ)) +
        2 * gp p (c.aV * n + c.bV) ≤
        (c.aP : ℝ) * (n : ℝ) * p + (s : ℝ) * p +
          2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p := by
      linarith
    have hnum_nn : 0 ≤ (c.aP : ℝ) * (n : ℝ) * p + (s : ℝ) * p +
        2 * ((c.aV : ℝ) * (n : ℝ) + (c.bV : ℝ)) * p := by positivity
    have hhalf_le : (1 : ℝ) / 2 ≤ (1 - p) ^ (c.aP * n) * (1 - gp p s) := by linarith
    have hdiv := div_le_div₀ hnum_nn hnum_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf_le
    linarith
  · rw [clinr1OverheadBound_eq_add, hm0]
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hnum0 : 0 ≤ ((c.aP * n : ℕ) : ℝ) + (s : ℝ) := by positivity
    have hden_s_ge : (s : ℝ) * (9 / 10) ≤ (s : ℝ) * (1 - p) ^ (c.aP * n) * (1 - gp p s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hden_ge (le_of_lt hs_pos_r)
    have hdiv := div_le_div₀ hnum0 le_rfl (by positivity : (0 : ℝ) < (s : ℝ) * (9 / 10)) hden_s_ge
    have hsize_r : ((c.aP : ℝ) + (c.aI : ℝ)) * (n : ℝ) ≤ 20 * (s : ℝ) := by exact_mod_cast hsize
    have hsimp : (((c.aP * n : ℕ) : ℝ) + (s : ℝ)) / ((s : ℝ) * (9 / 10)) +
        (c.aI : ℝ) * (n : ℝ) / (s : ℝ) =
        ((10 / 9 : ℝ) * ((c.aP : ℝ) * (n : ℝ) + (s : ℝ)) + (c.aI : ℝ) * (n : ℝ)) / (s : ℝ) := by
      field_simp [ne_of_gt hs_pos_r]
      push_cast; ring
    have hle24 : ((10 / 9 : ℝ) * ((c.aP : ℝ) * (n : ℝ) + (s : ℝ)) + (c.aI : ℝ) * (n : ℝ)) /
        (s : ℝ) ≤ 24 := by
      rw [div_le_iff₀ hs_pos_r]
      have haI_nn : 0 ≤ (c.aI : ℝ) * (n : ℝ) := by positivity
      linarith
    linarith

/-! ### 4. Theorem 1 (`theorem:main`, `main.tex:305-324`) -/

/-- **Theorem 1 in the recursive regime (`s_k p_k > 1`, unconditional on `s_k / n_k`)**:
for any implementation constants `c` (`A_V > 0`) and any sequence `(n_k, s_k, p_k)` with
`1 ≤ n_k`, `0 < p_k`, `1 < s_k p_k`, and `n_k p_k → 0`:
eventually `T_k := uniformlyBoundedTree` of exact depth `D_k = mainDepth (s_k) (p_k)` is valid,
and EVERY valid execution `E_k` of `T_k` satisfies:
1. explicit vanishing logical error `q_k ≤ (5 / 3) * β(c, n_k) * p_k → 0`,
2. gate overhead `sHat_k / s_k ≤ 24 * ⌈(s_k p_k)^4⌉₊`,
3. exact qubit overhead `qubitOverhead D_k (n_k) = (2 D_k + 1) + 1 / n_k`. -/
theorem theorem_main_large_circuits {c : ImplementationConstants} (hAv : 0 < c.aV)
    {n s : ℕ → ℕ} {p : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k) (hsp : ∀ k, 1 < (s k : ℝ) * p k)
    (hnp : Tendsto (fun k ↦ (n k : ℝ) * p k) atTop (𝓝 0)) :
    (∀ᶠ k in atTop,
      ∃ (hT : 0 < repairedT c (p k) (n k)),
        let d := mainDepth (s k) (p k) - 1
        let t := uniformlyBoundedTree c (n k) d (s k) (p k) hT
        d + 1 = mainDepth (s k) (p k) ∧
        t.IsValid ∧
        (∀ q sHat, TreeExecution c (n k) (p k) t q sHat →
          q ≤ (5 / 3 : ℝ) * (betaFactor c (n k) * p k) ∧
          sHat / (s k : ℝ) ≤ 24 * (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ)) ∧
        (∃ q sHat, Nonempty (TreeExecution c (n k) (p k) t q sHat)) ∧
        qubitOverhead (n k) (mainDepth (s k) (p k)) =
          (2 * (mainDepth (s k) (p k) : ℝ) + 1) + 1 / (n k : ℝ)) ∧
    Tendsto (fun k ↦ (5 / 3 : ℝ) * (betaFactor c (n k) * p k)) atTop (𝓝 0) := by
  have hmp_tend := tendsto_rsvBlockSize_mul_p_zero hAv hn hp0 hnp
  have hbeta_tend := tendsto_betaFactor_mul_p_zero c hn hp0 hnp
  have haIp_tend : Tendsto (fun k ↦ (c.aI : ℝ) * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa using hnp.const_mul (c.aI : ℝ)
  have h2mp_tend :
      Tendsto (fun k ↦
        ((c.aP * n k + 2 * paramR c (p k) (n k) * (c.aV * n k + c.bV) + c.aI * n k : ℕ) : ℝ) *
          p k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 2 * ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k) +
        (c.aI : ℝ) * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
      simpa using (hmp_tend.const_mul 2).add haIp_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hp0 k)))
      (Eventually.of_forall fun k ↦ ?_)
    have hp_nn : 0 ≤ p k := le_of_lt (hp0 k)
    have haPn_nn : 0 ≤ (c.aP : ℝ) * (n k : ℝ) := by positivity
    rw [rsvBlockSize_eq_add]
    push_cast
    nlinarith
  have hev_p11 : ∀ᶠ k in atTop, p k ≤ 1 / 11 := by
    have hlt : ∀ᶠ k in atTop, (n k : ℝ) * p k < 1 / 11 :=
      hnp.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hlt] with k hk
    have hn1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hn k
    nlinarith [hp0 k]
  have hev_mp10 : ∀ᶠ k in atTop,
      (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k ≤ 1 / 10 :=
    (hmp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))).mono fun _ h ↦ le_of_lt h
  have hev_aIp10 : ∀ᶠ k in atTop, (c.aI * n k : ℝ) * p k ≤ 1 / 10 := by
    have h := haIp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))
    filter_upwards [h] with k hk; linarith
  have hev_beta4 : ∀ᶠ k in atTop, betaFactor c (n k) * p k ≤ 1 / 4 :=
    (hbeta_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ le_of_lt h
  have hev_hyp : ∀ᶠ k in atTop,
      ((c.aP * n k + 2 * paramR c (p k) (n k) * (c.aV * n k + c.bV) + c.aI * n k : ℕ) : ℝ) <
        1 / (2 * p k) := by
    filter_upwards [h2mp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have h2p : 0 < 2 * p k := mul_pos two_pos (hp0 k)
    rw [lt_div_iff₀ h2p]
    linarith
  refine ⟨?_, by simpa using hbeta_tend.const_mul (5 / 3 : ℝ)⟩
  filter_upwards [hev_p11, hev_mp10, hev_aIp10, hev_beta4, hev_hyp] with
    k hp11 hmp10 haIp10 hbeta4 hhyp
  have hT : 0 < repairedT c (p k) (n k) :=
    one_le_repairedT_of_beta_le_one hAv (hn k) (hp0 k) (by linarith)
  refine ⟨hT, ?_, ?_, ?_, ?_, ?_⟩
  · have hge2 := two_le_mainDepth_of_one_lt (hsp k); omega
  · exact uniformlyBoundedTree_isValid (hsp k) hT
  · intro q sHat E
    have hsp_div : 1 / p k < (s k : ℝ) := (div_lt_iff₀ (hp0 k)).mpr (by linarith [hsp k])
    have hd_ge1 : 1 ≤ mainDepth (s k) (p k) - 1 := by
      have := two_le_mainDepth_of_one_lt (hsp k); omega
    constructor
    · have hq := lemma_logical_bounded_closedForm hAv (hn k) (hp0 k) hp11 hsp_div hhyp
        (by linarith) hT E
      set d := mainDepth (s k) (p k) - 1
      have hsp_le : (s k : ℝ) * p k ≤ (2 : ℝ) ^ d := mul_le_two_pow_mainDepth_sub_one (hsp k)
      have h2bp : 2 * (betaFactor c (n k) * p k) ≤ 1 / 2 := by linarith
      have hbp_nn : 0 ≤ betaFactor c (n k) * p k :=
        le_of_lt (mul_pos (betaFactor_pos hAv (hn k)) (hp0 k))
      have h2bp_nn : 0 ≤ 2 * (betaFactor c (n k) * p k) := by linarith
      have hpow_le : (2 * (betaFactor c (n k) * p k)) ^ d ≤ (1 / 2 : ℝ) ^ d :=
        pow_le_pow_left₀ h2bp_nn h2bp d
      have hterm : (s k : ℝ) * p k * (2 : ℝ) ^ d * (betaFactor c (n k) * p k) ^ (d + 1) ≤
          betaFactor c (n k) * p k := by
        have hrew : (s k : ℝ) * p k * (2 : ℝ) ^ d * (betaFactor c (n k) * p k) ^ (d + 1) =
            ((s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ d) *
              (betaFactor c (n k) * p k) := by
          rw [mul_pow, pow_succ]; ring
        have hprod_le1 : (s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ d ≤ 1 := by
          calc
            (s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ d
              ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d :=
                mul_le_mul hsp_le hpow_le (pow_nonneg h2bp_nn d) (by positivity)
            _ = 1 := by rw [← mul_pow]; norm_num
        rw [hrew]
        nlinarith
      linarith
    · have h4 := lemma_gate_overhead_small_mp hAv (hn k) hd_ge1 (hp0 k) hp11 hsp_div hmp10
        haIp10 hT E
      have hD : mainDepth (s k) (p k) - 1 + 1 = mainDepth (s k) (p k) := by omega
      rw [hD] at h4
      exact h4.trans (four_pow_mainDepth_le (hsp k))
  · have hhp1 : p k < 1 := by linarith
    have hsp_div : 1 / p k < (s k : ℝ) := (div_lt_iff₀ (hp0 k)).mpr (by linarith [hsp k])
    have hpbar := uniformlyBounded_pBar_le_two_thirds (d := mainDepth (s k) (p k) - 1)
      hAv (hn k) (hp0 k) hp11 hsp_div (by linarith)
    have hlt : ∀ j < mainDepth (s k) (p k) - 1 + 1,
        pBarFromBottom c (n k) (p k)
          (fun j ↦ if j = mainDepth (s k) (p k) - 1 then
            natCeilDiv (leafCount (s k) (p k)) (repairedT c (p k) (n k) ^
              (mainDepth (s k) (p k) - 1))
          else repairedT c (p k) (n k))
          (fun _ ↦ paramR c (p k) (n k)) (fun _ ↦ paramR c (p k) (n k))
          (s k / leafCount (s k) (p k) + 1) j < 1 :=
      fun j hj ↦ lt_of_le_of_lt (hpbar j (Nat.lt_succ_iff.mp hj)) (by norm_num)
    obtain ⟨q, sHat, E⟩ := canonicalTreeExecution (hn k) (le_of_lt (hp0 k)) hhp1
      (uniformlyBoundedTree c (n k) (mainDepth (s k) (p k) - 1) (s k) (p k) hT)
      (uniformlyBoundedTree_satisfiesHeightBounds c (n k) (mainDepth (s k) (p k) - 1)
        (s k) (p k) hT)
      hlt
    exact ⟨q, sHat, ⟨E⟩⟩
  · exact qubitOverhead_eq (hn k) (mainDepth (s k) (p k))

/-- A family of `n_k`-qubit Clifford circuits `C_k` of positive size `s_k = (C_k).length`
(`main.tex:306`). -/
structure CliffordCircuitFamily where
  /-- Number of logical qubits `n_k ≥ 1`. -/
  qubits : ℕ → ℕ
  /-- The `k`-th quantum circuit `C_k : Cslib.Quantum.Circuit (qubits k)`. -/
  circuit : ∀ k, Cslib.Quantum.Circuit (qubits k)
  /-- Every circuit in the family is a Clifford circuit. -/
  isClifford : ∀ k, IsCliffordCircuit (circuit k)
  /-- Each circuit acts on at least one qubit (`n_k ≥ 1`). -/
  qubits_pos : ∀ k, 1 ≤ qubits k
  /-- Each circuit has at least one gate (`s_k ≥ 1`). -/
  size_pos : ∀ k, 1 ≤ (circuit k).length

/-- Helper to cast a depth-`D'` tree to depth `D` along an equality `D' = D`. -/
@[expose] def castOrderedTree {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : OrderedTree d₁) : OrderedTree d₂ :=
  h ▸ t

/-- **Full Theorem 1 (`theorem:main`, `main.tex:305-307`)**:
for any implementation constants `c` (`A_V > 0`), any family `F : CliffordCircuitFamily` of
`n_k`-qubit Clifford circuits `C_k` of size `s_k = (C_k).length`, and physical error rates
`p_k > 0` with `n_k p_k → 0` and the sharp tiny-circuit size guard
`√(n_k p_k) < s_k p_k ∨ (A_P + A_I) n_k ≤ 20 s_k`:
there exists a family of recursive `CliNR` trees `T_k : OrderedTree (mainDepth s_k p_k)` such that:
1. Eventually `T_k` is valid, has size `s_k`, partitions `C_k` faithfully into leaf subcircuits
   whose concatenation equals `C_k`, and admits a valid stochastic execution.
2. Every sequence of valid executions `(q_k, sHat_k)` of `T_k` has vanishing logical error rate
   `q_k → 0` and eventually satisfies `sHat_k / s_k ≤ 24 * ⌈(s_k p_k)^4⌉₊`.
3. For every `k`, the qubit overhead is `qubitOverhead D_k n_k = (2 D_k + 1) + 1 / n_k`. -/
theorem theorem_main {c : ImplementationConstants} (hAv : 0 < c.aV)
    (F : CliffordCircuitFamily) {p : ℕ → ℝ} (hp0 : ∀ k, 0 < p k)
    (hnp : Tendsto (fun k ↦ (F.qubits k : ℝ) * p k) atTop (𝓝 0))
    (hsize : ∀ k,
      Real.sqrt ((F.qubits k : ℝ) * p k) < ((F.circuit k).length : ℝ) * p k ∨
        (c.aP + c.aI) * F.qubits k ≤ 20 * (F.circuit k).length) :
    ∃ (T : ∀ k, OrderedTree (mainDepth (F.circuit k).length (p k))),
      (∀ᶠ k in atTop,
        (T k).IsValid ∧
        (T k).treeSize = (F.circuit k).length ∧
        (subcircuitsAtHeight (T k) (F.circuit k) 0 (Nat.zero_le _)).flatten = F.circuit k ∧
        (∃ q sHat, Nonempty (TreeExecution c (F.qubits k) (p k) (T k) q sHat))) ∧
      (∀ (q sHat : ℕ → ℝ),
        (∀ᶠ k in atTop, Nonempty (TreeExecution c (F.qubits k) (p k) (T k) (q k) (sHat k))) →
          Tendsto q atTop (𝓝 0) ∧
          (∀ᶠ k in atTop,
            sHat k / ((F.circuit k).length : ℝ) ≤
              24 * (⌈(((F.circuit k).length : ℝ) * p k) ^ 4⌉₊ : ℝ))) ∧
      (∀ k,
        qubitOverhead (F.qubits k) (mainDepth (F.circuit k).length (p k)) =
          (2 * (mainDepth (F.circuit k).length (p k) : ℝ) + 1) + 1 / (F.qubits k : ℝ)) := by
  let n := F.qubits
  let s := fun k ↦ (F.circuit k).length
  let D := fun k ↦ mainDepth (s k) (p k)
  -- Define the explicit recursive CliNR tree `T k` of exact depth `D k`.
  let T : ∀ k, OrderedTree (D k) := fun k ↦
    if hgt : 1 < (s k : ℝ) * p k then
      if hT : 0 < repairedT c (p k) (n k) then
        castOrderedTree
          (show D k - 1 + 1 = D k by
            dsimp only [D]; have := two_le_mainDepth_of_one_lt hgt; omega)
          (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT)
      else
        castOrderedTree
          (show D k - 1 + 1 = D k by
            dsimp only [D]; have := two_le_mainDepth_of_one_lt hgt; omega)
          (buildUniformTree (D k - 1) (s k) 1 1 0 (by omega))
    else
      have hD1 : 1 = D k := (mainDepth_eq_one_of_le_one
        (mul_pos (by exact_mod_cast F.size_pos k) (hp0 k)) (le_of_not_gt hgt)).symm
      if Real.sqrt ((n k : ℝ) * p k) < (s k : ℝ) * p k then
        castOrderedTree hD1 (clinr1Tree (s k) (paramR c (p k) (n k)))
      else
        castOrderedTree hD1 (clinr1Tree (s k) 0)
  -- Establish all shared eventual smallness conditions as `n_k p_k → 0`.
  have hmp_tend := tendsto_rsvBlockSize_mul_p_zero hAv F.qubits_pos hp0 hnp
  have hmp_sqrt_tend := tendsto_rsvBlockSize_mul_p_div_sqrt_zero hAv F.qubits_pos hp0 hnp
  have hbeta_tend := tendsto_betaFactor_mul_p_zero c F.qubits_pos hp0 hnp
  have hsqrt_tend : Tendsto (fun k ↦ Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hnp
  have haIp_tend : Tendsto (fun k ↦ (c.aI : ℝ) * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa using hnp.const_mul (c.aI : ℝ)
  have haPp_tend : Tendsto (fun k ↦ (c.aP : ℝ) * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
    simpa using hnp.const_mul (c.aP : ℝ)
  have h2mp_tend :
      Tendsto (fun k ↦
        ((c.aP * n k + 2 * paramR c (p k) (n k) * (c.aV * n k + c.bV) + c.aI * n k : ℕ) : ℝ) *
          p k) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ 2 * ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k) +
        (c.aI : ℝ) * ((n k : ℝ) * p k)) atTop (𝓝 0) := by
      simpa using (hmp_tend.const_mul 2).add haIp_tend
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hp0 k)))
      (Eventually.of_forall fun k ↦ ?_)
    have hp_nn : 0 ≤ p k := le_of_lt (hp0 k)
    have haPn_nn : 0 ≤ (c.aP : ℝ) * (n k : ℝ) := by positivity
    rw [rsvBlockSize_eq_add]; push_cast; nlinarith
  have hev_p20 : ∀ᶠ k in atTop, p k ≤ 1 / 20 := by
    filter_upwards [hnp.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with k hk
    have hn1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast F.qubits_pos k
    nlinarith [hp0 k]
  have hev_mp10 : ∀ᶠ k in atTop,
      (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k ≤ 1 / 10 :=
    (hmp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))).mono fun _ h ↦ le_of_lt h
  have hev_mp_sqrt1 : ∀ᶠ k in atTop,
      (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k /
        Real.sqrt ((n k : ℝ) * p k) ≤ 1 :=
    (hmp_sqrt_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ le_of_lt h
  have hev_aIp10 : ∀ᶠ k in atTop, (c.aI * n k : ℝ) * p k ≤ 1 / 10 := by
    filter_upwards [haIp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with k hk
    linarith
  have hev_aI_sqrt1 : ∀ᶠ k in atTop, (c.aI : ℝ) * Real.sqrt ((n k : ℝ) * p k) ≤ 1 := by
    have ht : Tendsto (fun k ↦ (c.aI : ℝ) * Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
      simpa using hsqrt_tend.const_mul (c.aI : ℝ)
    exact (ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h ↦ le_of_lt h
  have hev_aPp20 : ∀ᶠ k in atTop, (c.aP : ℝ) * (n k : ℝ) * p k ≤ 1 / 20 := by
    filter_upwards [haPp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))] with k hk
    linarith
  have hev_sqrt20 : ∀ᶠ k in atTop, Real.sqrt ((n k : ℝ) * p k) ≤ 1 / 20 :=
    (hsqrt_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20))).mono fun _ h ↦
      le_of_lt h
  have hev_beta4 : ∀ᶠ k in atTop, betaFactor c (n k) * p k ≤ 1 / 4 :=
    (hbeta_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ le_of_lt h
  have hev_hyp : ∀ᶠ k in atTop,
      ((c.aP * n k + 2 * paramR c (p k) (n k) * (c.aV * n k + c.bV) + c.aI * n k : ℕ) : ℝ) <
        1 / (2 * p k) := by
    filter_upwards [h2mp_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have h2p : 0 < 2 * p k := mul_pos two_pos (hp0 k)
    rw [lt_div_iff₀ h2p]
    linarith
  -- Common vanishing upper bound on `q k` across all three regimes:
  let errBound : ℕ → ℝ := fun k ↦
    (5 / 3 : ℝ) * (betaFactor c (n k) * p k) +
      (40 / 9 : ℝ) * (5 * (c.aV : ℝ) * (n k : ℝ) + 2 * (c.bV : ℝ)) * p k +
      2 * ((c.aP : ℝ) * (n k : ℝ) * p k + Real.sqrt ((n k : ℝ) * p k) +
        2 * ((c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ)) * p k) +
      (c.aI : ℝ) * (n k : ℝ) * p k
  have herr_tend : Tendsto errBound atTop (𝓝 0) := by
    have hK_tend : Tendsto (fun k ↦
        (5 / 3 : ℝ) * (betaFactor c (n k) * p k) +
        ((40 / 9 : ℝ) * (5 * (c.aV : ℝ) + 2 * (c.bV : ℝ)) +
          2 * (c.aP : ℝ) + 4 * ((c.aV : ℝ) + (c.bV : ℝ)) + (c.aI : ℝ)) *
          ((n k : ℝ) * p k) +
        2 * Real.sqrt ((n k : ℝ) * p k)) atTop (𝓝 0) := by
      have h1 := hbeta_tend.const_mul (5 / 3 : ℝ)
      have h2 := hnp.const_mul ((40 / 9 : ℝ) * (5 * (c.aV : ℝ) + 2 * (c.bV : ℝ)) +
        2 * (c.aP : ℝ) + 4 * ((c.aV : ℝ) + (c.bV : ℝ)) + (c.aI : ℝ))
      have h3 := hsqrt_tend.const_mul 2
      simpa using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_tend
      (Eventually.of_forall fun k ↦ by
        dsimp only [errBound]
        have hbn : 0 ≤ betaFactor c (n k) * p k :=
          mul_nonneg (betaFactor_nonneg c (n k)) (le_of_lt (hp0 k))
        have hpnn : 0 ≤ p k := le_of_lt (hp0 k)
        positivity)
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [errBound]
    have hn1 : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast F.qubits_pos k
    have hbv : (c.bV : ℝ) ≤ (c.bV : ℝ) * (n k : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) c.bV]
    have hpnn : 0 ≤ p k := le_of_lt (hp0 k)
    have hmul := mul_le_mul_of_nonneg_right hbv hpnn
    linarith
  -- Main per-`k` certification combining all three regimes.
  have hmain_ev : ∀ᶠ k in atTop,
      (T k).IsValid ∧
      (T k).treeSize = s k ∧
      (subcircuitsAtHeight (T k) (F.circuit k) 0 (Nat.zero_le _)).flatten = F.circuit k ∧
      (∃ q sHat, Nonempty (TreeExecution c (n k) (p k) (T k) q sHat)) ∧
      (∀ q sHat, TreeExecution c (n k) (p k) (T k) q sHat →
        q ≤ errBound k ∧
        sHat / (s k : ℝ) ≤ 24 * (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ)) := by
    filter_upwards [hev_p20, hev_mp10, hev_mp_sqrt1, hev_aIp10, hev_aI_sqrt1,
      hev_aPp20, hev_sqrt20, hev_beta4, hev_hyp] with
      k hp20 hmp10 hmp_sqrt1 haIp10 haI_sqrt1 haPp20 hsqrt20 hbeta4 hhyp
    have hp11 : p k ≤ 1 / 11 := by linarith
    have hp1 : p k < 1 := by linarith
    have hpnn : 0 ≤ p k := le_of_lt (hp0 k)
    have hbp_nn : 0 ≤ betaFactor c (n k) * p k :=
      le_of_lt (mul_pos (betaFactor_pos hAv (F.qubits_pos k)) (hp0 k))
    have ht_mid_nn : 0 ≤ (40 / 9 : ℝ) * (5 * (c.aV : ℝ) * (n k : ℝ) + 2 * (c.bV : ℝ)) * p k := by
      positivity
    have ht_tiny_nn : 0 ≤ 2 * ((c.aP : ℝ) * (n k : ℝ) * p k + Real.sqrt ((n k : ℝ) * p k) +
        2 * ((c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ)) * p k) := by positivity
    have ht_ai_nn : 0 ≤ (c.aI : ℝ) * (n k : ℝ) * p k := by positivity
    have herr_ge_large : (5 / 3 : ℝ) * (betaFactor c (n k) * p k) ≤ errBound k := by
      dsimp only [errBound]; linarith
    have herr_ge_mid : (40 / 9 : ℝ) * (5 * (c.aV : ℝ) * (n k : ℝ) + 2 * (c.bV : ℝ)) * p k +
        (c.aI : ℝ) * (n k : ℝ) * p k ≤ errBound k := by
      dsimp only [errBound]; linarith
    have herr_ge_tiny : 2 * ((c.aP : ℝ) * (n k : ℝ) * p k + Real.sqrt ((n k : ℝ) * p k) +
        2 * ((c.aV : ℝ) * (n k : ℝ) + (c.bV : ℝ)) * p k) +
        (c.aI : ℝ) * (n k : ℝ) * p k ≤ errBound k := by
      dsimp only [errBound]; linarith
    by_cases hgt : 1 < (s k : ℝ) * p k
    · -- Regime 1: `s_k p_k > 1`, uniformly bounded tree of depth `D_k ≥ 2`.
      have hT : 0 < repairedT c (p k) (n k) :=
        one_le_repairedT_of_beta_le_one hAv (F.qubits_pos k) (hp0 k) (by linarith)
      have hD_eq : D k - 1 + 1 = D k := by
        dsimp only [D]; have := two_le_mainDepth_of_one_lt hgt; omega
      have hTk : T k = castOrderedTree hD_eq
          (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT) := by
        dsimp only [T]; simp only [hgt, hT, ↓reduceDIte]
      have haux :
          ∀ {D' : ℕ} (hEq : D k - 1 + 1 = D'),
            let u := castOrderedTree hEq (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT)
            u.IsValid ∧ u.treeSize = s k ∧
            (subcircuitsAtHeight u (F.circuit k) 0 (Nat.zero_le _)).flatten = F.circuit k ∧
            (∃ q sHat, Nonempty (TreeExecution c (n k) (p k) u q sHat)) ∧
            (∀ q sHat, TreeExecution c (n k) (p k) u q sHat →
              q ≤ errBound k ∧
              sHat / (s k : ℝ) ≤ 24 * (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ)) := by
        intro D' hEq
        subst hEq
        dsimp only [castOrderedTree]
        have hvalid : (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT).IsValid :=
          uniformlyBoundedTree_isValid hgt hT
        have hsz : (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT).treeSize = s k :=
          uniformlyBoundedTree_treeSize c (n k) (D k - 1) (s k) (p k) hT
        have hflat := subcircuitsAtHeight_flatten_eq hvalid (F.circuit k) hsz.symm 0 (Nat.zero_le _)
        have hsp_div : 1 / p k < (s k : ℝ) := (div_lt_iff₀ (hp0 k)).mpr (by linarith)
        have hd_ge1 : 1 ≤ D k - 1 := by
          dsimp only [D]; have := two_le_mainDepth_of_one_lt hgt; omega
        have hpbar := uniformlyBounded_pBar_le_two_thirds (d := D k - 1)
          hAv (F.qubits_pos k) (hp0 k) hp11 hsp_div (by linarith)
        have hlt : ∀ j < D k - 1 + 1,
            pBarFromBottom c (n k) (p k)
              (fun j ↦ if j = D k - 1 then
                natCeilDiv (leafCount (s k) (p k)) (repairedT c (p k) (n k) ^ (D k - 1))
              else repairedT c (p k) (n k))
              (fun _ ↦ paramR c (p k) (n k)) (fun _ ↦ paramR c (p k) (n k))
              (s k / leafCount (s k) (p k) + 1) j < 1 :=
          fun j hj ↦ lt_of_le_of_lt (hpbar j (Nat.lt_succ_iff.mp hj)) (by norm_num)
        obtain ⟨q0, sHat0, E0⟩ := canonicalTreeExecution (F.qubits_pos k) (le_of_lt (hp0 k)) hp1
          (uniformlyBoundedTree c (n k) (D k - 1) (s k) (p k) hT)
          (uniformlyBoundedTree_satisfiesHeightBounds c (n k) (D k - 1) (s k) (p k) hT) hlt
        refine ⟨hvalid, hsz, hflat, ⟨q0, sHat0, ⟨E0⟩⟩, fun q sHat E ↦ ⟨?_, ?_⟩⟩
        · have hq := lemma_logical_bounded_closedForm hAv (F.qubits_pos k) (hp0 k) hp11
            hsp_div hhyp (by linarith) hT E
          have hsp_le : (s k : ℝ) * p k ≤ (2 : ℝ) ^ (D k - 1) :=
            mul_le_two_pow_mainDepth_sub_one hgt
          have h2bp : 2 * (betaFactor c (n k) * p k) ≤ 1 / 2 := by linarith
          have hpow_le : (2 * (betaFactor c (n k) * p k)) ^ (D k - 1) ≤ (1 / 2 : ℝ) ^ (D k - 1) :=
            pow_le_pow_left₀ (by linarith) h2bp (D k - 1)
          have hrew : (s k : ℝ) * p k * (2 : ℝ) ^ (D k - 1) *
              (betaFactor c (n k) * p k) ^ (D k - 1 + 1) =
              ((s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ (D k - 1)) *
                (betaFactor c (n k) * p k) := by
            rw [mul_pow, pow_succ]; ring
          have hprod_le1 : (s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ (D k - 1) ≤ 1 := by
            calc
              (s k : ℝ) * p k * (2 * (betaFactor c (n k) * p k)) ^ (D k - 1)
                ≤ (2 : ℝ) ^ (D k - 1) * (1 / 2 : ℝ) ^ (D k - 1) :=
                  mul_le_mul hsp_le hpow_le (pow_nonneg (by linarith) _) (by positivity)
              _ = 1 := by rw [← mul_pow]; norm_num
          have hterm : (s k : ℝ) * p k * (2 : ℝ) ^ (D k - 1) *
              (betaFactor c (n k) * p k) ^ (D k - 1 + 1) ≤ betaFactor c (n k) * p k := by
            rw [hrew]; nlinarith
          linarith
        · have h4 := lemma_gate_overhead_small_mp hAv (F.qubits_pos k) hd_ge1 (hp0 k) hp11
            hsp_div hmp10 haIp10 hT E
          rw [hD_eq] at h4
          exact h4.trans (four_pow_mainDepth_le hgt)
      rw [hTk]
      exact haux hD_eq
    · -- Regimes 2a & 2b: `s_k p_k ≤ 1`, depth `D_k = 1`.
      have hsp_le1 : (s k : ℝ) * p k ≤ 1 := le_of_not_gt hgt
      have hsp_pos : 0 < (s k : ℝ) * p k :=
        mul_pos (by exact_mod_cast F.size_pos k) (hp0 k)
      have hD1 : 1 = D k := (mainDepth_eq_one_of_le_one hsp_pos hsp_le1).symm
      have hceil_ge1 : (1 : ℝ) ≤ (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ) := by
        have hpos : 0 < ⌈((s k : ℝ) * p k) ^ 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
        exact_mod_cast hpos
      by_cases hmid : Real.sqrt ((n k : ℝ) * p k) < (s k : ℝ) * p k
      · -- Sub-regime 2a: `√(n_k p_k) < s_k p_k ≤ 1`, `clinr1Tree (s k) (paramR c (p k) (n k))`.
        have hTk : T k = castOrderedTree hD1 (clinr1Tree (s k) (paramR c (p k) (n k))) := by
          dsimp only [T]; simp only [hgt, hmid, ↓reduceDIte, ↓reduceIte]
        have haux :
            ∀ {D' : ℕ} (hEq : 1 = D'),
              let u := castOrderedTree hEq (clinr1Tree (s k) (paramR c (p k) (n k)))
              u.IsValid ∧ u.treeSize = s k ∧
              (subcircuitsAtHeight u (F.circuit k) 0 (Nat.zero_le _)).flatten = F.circuit k ∧
              (∃ q sHat, Nonempty (TreeExecution c (n k) (p k) u q sHat)) ∧
              (∀ q sHat, TreeExecution c (n k) (p k) u q sHat →
                q ≤ errBound k ∧
                sHat / (s k : ℝ) ≤ 24 * (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ)) := by
          intro D' hEq
          subst hEq
          dsimp only [castOrderedTree]
          have hvalid : (clinr1Tree (s k) (paramR c (p k) (n k))).IsValid :=
            clinr1Tree_isValid (s k) (paramR c (p k) (n k))
          have hsz : (clinr1Tree (s k) (paramR c (p k) (n k))).treeSize = s k := rfl
          have hflat :=
            subcircuitsAtHeight_flatten_eq hvalid (F.circuit k) hsz.symm 0 (Nat.zero_le _)
          have hgp_lt1 : gp (p k) (s k) < 1 := gp_lt_one hp1 (s k)
          have hmid_b := clinr1_mid_regime_bounds hAv (F.qubits_pos k) (hp0 k) hp20
            (F.size_pos k) hsp_le1 hmp10
          have hfan_bnd := clinr1Tree_satisfiesHeightBounds (s k) (paramR c (p k) (n k))
          have hlt1 : ∀ j < 1,
              pBarFromBottom c (n k) (p k) (fun _ ↦ 1) (fun _ ↦ paramR c (p k) (n k))
                (fun _ ↦ paramR c (p k) (n k)) (s k) j < 1 := by
            intro j hj
            have h0 : j = 0 := by omega
            subst h0
            exact hgp_lt1
          obtain ⟨q0, sHat0, E0⟩ := canonicalTreeExecution (F.qubits_pos k) (le_of_lt (hp0 k)) hp1
            (clinr1Tree (s k) (paramR c (p k) (n k))) hfan_bnd hlt1
          refine ⟨hvalid, hsz, hflat, ⟨q0, sHat0, ⟨E0⟩⟩, fun q sHat E ↦ ?_⟩
          have hbounds := treeExecution_bounds_from_bottom (le_of_lt (hp0 k)) hp1 hfan_bnd hlt1 E
          have hq_le :
              q ≤ clinr1ErrorBound c (n k) (paramR c (p k) (n k)) (p k) (gp (p k) (s k)) := by
            have h1 := hbounds.1
            rw [pBarFromBottom_succ, pBarFromBottom_zero, Nat.cast_one, one_mul,
              ← clinr1ErrorBound_eq_split] at h1
            exact h1
          have hsHat_le : sHat ≤ clinr1ExpectedGatesBound c (n k) (paramR c (p k) (n k)) (p k)
              (gp (p k) (s k)) (s k) := by
            have h2 := hbounds.2
            rw [sHatFromBottom_succ, sHatFromBottom_zero, pBarFromBottom_zero, Nat.cast_one,
              one_mul, ← clinr1ExpectedGatesBound_eq_split] at h2
            exact h2
          have hs_pos_r : (0 : ℝ) < (s k : ℝ) := by exact_mod_cast F.size_pos k
          have hover_le : sHat / (s k : ℝ) ≤
              clinr1OverheadBound c (n k) (paramR c (p k) (n k)) (p k) (gp (p k) (s k)) (s k) := by
            have hdiv := div_le_div_of_nonneg_right hsHat_le (le_of_lt hs_pos_r)
            rwa [clinr1ExpectedGatesBound_div_eq_overhead] at hdiv
          have hm_div_s : (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) / (s k : ℝ) ≤ 1 := by
            have hsp_eq : (rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) / (s k : ℝ) =
                ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k) /
                  ((s k : ℝ) * p k) := by
              field_simp [ne_of_gt (hp0 k)]
            rw [hsp_eq]
            have hsqrt_pos : 0 < Real.sqrt ((n k : ℝ) * p k) :=
              Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast F.qubits_pos k) (hp0 k))
            calc
              ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k) / ((s k : ℝ) * p k)
                ≤ ((rsvBlockSize c (n k) (paramR c (p k) (n k)) : ℝ) * p k) /
                    Real.sqrt ((n k : ℝ) * p k) :=
                  div_le_div_of_nonneg_left (by positivity) hsqrt_pos (le_of_lt hmid)
              _ ≤ 1 := hmp_sqrt1
          have haI_div_s : (c.aI : ℝ) * (n k : ℝ) / (s k : ℝ) ≤ 1 := by
            have heq : (c.aI : ℝ) * (n k : ℝ) / (s k : ℝ) =
                ((c.aI : ℝ) * ((n k : ℝ) * p k)) / ((s k : ℝ) * p k) := by
              field_simp [ne_of_gt (hp0 k)]
            rw [heq]
            have hu_pos : 0 < (n k : ℝ) * p k :=
              mul_pos (by exact_mod_cast F.qubits_pos k) (hp0 k)
            have hsqrt_pos : 0 < Real.sqrt ((n k : ℝ) * p k) := Real.sqrt_pos.mpr hu_pos
            calc
              ((c.aI : ℝ) * ((n k : ℝ) * p k)) / ((s k : ℝ) * p k)
                ≤ ((c.aI : ℝ) * ((n k : ℝ) * p k)) / Real.sqrt ((n k : ℝ) * p k) :=
                  div_le_div_of_nonneg_left (by positivity) hsqrt_pos (le_of_lt hmid)
              _ = (c.aI : ℝ) * Real.sqrt ((n k : ℝ) * p k) := by
                  have hsq : Real.sqrt ((n k : ℝ) * p k) * Real.sqrt ((n k : ℝ) * p k) =
                      (n k : ℝ) * p k := Real.mul_self_sqrt (le_of_lt hu_pos)
                  rw [div_eq_iff (ne_of_gt hsqrt_pos)]
                  calc
                    (c.aI : ℝ) * ((n k : ℝ) * p k) =
                        (c.aI : ℝ) * (Real.sqrt ((n k : ℝ) * p k) *
                          Real.sqrt ((n k : ℝ) * p k)) := by rw [hsq]
                    _ = _ := by ring
              _ ≤ 1 := haI_sqrt1
          exact ⟨by linarith [hmid_b.1], by linarith [hmid_b.2]⟩
        rw [hTk]
        exact haux hD1
      · -- Sub-regime 2b: `s_k p_k ≤ √(n_k p_k)`, `clinr1Tree (s k) 0`.
        have hsp_le_sqrt : (s k : ℝ) * p k ≤ Real.sqrt ((n k : ℝ) * p k) := le_of_not_gt hmid
        have hsize_k : (c.aP + c.aI) * n k ≤ 20 * s k := (hsize k).resolve_left hmid
        have hTk : T k = castOrderedTree hD1 (clinr1Tree (s k) 0) := by
          dsimp only [T]; simp only [hgt, hmid, ↓reduceDIte, ↓reduceIte]
        have haux :
            ∀ {D' : ℕ} (hEq : 1 = D'),
              let u := castOrderedTree hEq (clinr1Tree (s k) 0)
              u.IsValid ∧ u.treeSize = s k ∧
              (subcircuitsAtHeight u (F.circuit k) 0 (Nat.zero_le _)).flatten = F.circuit k ∧
              (∃ q sHat, Nonempty (TreeExecution c (n k) (p k) u q sHat)) ∧
              (∀ q sHat, TreeExecution c (n k) (p k) u q sHat →
                q ≤ errBound k ∧
                sHat / (s k : ℝ) ≤ 24 * (⌈((s k : ℝ) * p k) ^ 4⌉₊ : ℝ)) := by
          intro D' hEq
          subst hEq
          dsimp only [castOrderedTree]
          have hvalid : (clinr1Tree (s k) 0).IsValid := clinr1Tree_isValid (s k) 0
          have hsz : (clinr1Tree (s k) 0).treeSize = s k := rfl
          have hflat :=
            subcircuitsAtHeight_flatten_eq hvalid (F.circuit k) hsz.symm 0 (Nat.zero_le _)
          have hgp_lt1 : gp (p k) (s k) < 1 := gp_lt_one hp1 (s k)
          have htiny_b := clinr1_tiny_regime_bounds (hp0 k) hp1 (F.size_pos k)
            haPp20 (by linarith) hsize_k
          have hfan_bnd := clinr1Tree_satisfiesHeightBounds (s k) 0
          have hlt1 : ∀ j < 1,
              pBarFromBottom c (n k) (p k) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (s k) j < 1 := by
            intro j hj
            have h0 : j = 0 := by omega
            subst h0
            exact hgp_lt1
          obtain ⟨q0, sHat0, E0⟩ := canonicalTreeExecution (F.qubits_pos k) (le_of_lt (hp0 k)) hp1
            (clinr1Tree (s k) 0) hfan_bnd hlt1
          refine ⟨hvalid, hsz, hflat, ⟨q0, sHat0, ⟨E0⟩⟩, fun q sHat E ↦ ?_⟩
          have hbounds := treeExecution_bounds_from_bottom (le_of_lt (hp0 k)) hp1 hfan_bnd hlt1 E
          have hq_le : q ≤ clinr1ErrorBound c (n k) 0 (p k) (gp (p k) (s k)) := by
            have h1 := hbounds.1
            rw [pBarFromBottom_succ, pBarFromBottom_zero, Nat.cast_one, one_mul,
              ← clinr1ErrorBound_eq_split] at h1
            exact h1
          have hsHat_le : sHat ≤ clinr1ExpectedGatesBound c (n k) 0 (p k)
              (gp (p k) (s k)) (s k) := by
            have h2 := hbounds.2
            rw [sHatFromBottom_succ, sHatFromBottom_zero, pBarFromBottom_zero, Nat.cast_one,
              one_mul, ← clinr1ExpectedGatesBound_eq_split] at h2
            exact h2
          have hs_pos_r : (0 : ℝ) < (s k : ℝ) := by exact_mod_cast F.size_pos k
          have hover_le : sHat / (s k : ℝ) ≤
              clinr1OverheadBound c (n k) 0 (p k) (gp (p k) (s k)) (s k) := by
            have hdiv := div_le_div_of_nonneg_right hsHat_le (le_of_lt hs_pos_r)
            rwa [clinr1ExpectedGatesBound_div_eq_overhead] at hdiv
          exact ⟨by linarith [htiny_b.1], by linarith [htiny_b.2]⟩
        rw [hTk]
        exact haux hD1
  refine ⟨T, ?_, ?_, fun k ↦ qubitOverhead_eq (F.qubits_pos k) (D k)⟩
  · filter_upwards [hmain_ev] with k ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro q sHat hE
    refine ⟨?_, ?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_tend ?_ ?_
      · filter_upwards [hE] with k ⟨E⟩
        exact E.q_nonneg
      · filter_upwards [hmain_ev, hE] with k ⟨_, _, _, _, hall⟩ ⟨E⟩
        exact (hall (q k) (sHat k) E).1
    · filter_upwards [hmain_ev, hE] with k ⟨_, _, _, _, hall⟩ ⟨E⟩
      exact (hall (q k) (sHat k) E).2

/-! ### 5. Counterexample to tiny-circuit `ω_G ≤ 24` without `s = Ω(n)` -/

/-- **Counterexample to Theorem 1's `ω_G ≤ 24 ⌈(s p)^4⌉₊` in the tiny-circuit regime `s p ≤ 1`
without a size lower bound `s = Ω(n)`**:
for `c = ⟨2, 2, 4, 5⟩`, `n = 10`, `s = 1`, and `p = 1 / 10^6`, we have `D = mainDepth s p = 1`
and `24 * ⌈(s p)^4⌉₊ = 24`, yet for EVERY stabilizer check count `r : ℕ`, the single-level
`CliNR_{1, r}` gate overhead satisfies `clinr1OverheadBound c n r p (gp p s) s > 24` (even the
noiseless deterministic RSP + circuit + RSI gate count `(A_P n + s + A_I n) / s = 71 > 24`). -/
theorem thm1_tiny_circuit_gateOverhead_counterexample :
    let c : ImplementationConstants := ⟨2, 2, 4, 5⟩
    let n : ℕ := 10
    let s : ℕ := 1
    let p : ℝ := 1 / 1000000
    mainDepth s p = 1 ∧
      24 * (⌈((s : ℝ) * p) ^ 4⌉₊ : ℝ) = 24 ∧
      ∀ r : ℕ, 24 < clinr1OverheadBound c n r p (gp p s) (s : ℝ) := by
  have hD : mainDepth 1 (1 / 1000000 : ℝ) = 1 :=
    mainDepth_eq_one_of_le_one (by norm_num) (by norm_num)
  have hceil : ⌈(((1 : ℕ) : ℝ) * (1 / 1000000)) ^ 4⌉₊ = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  refine ⟨hD, by rw [hceil]; norm_num, fun r ↦ ?_⟩
  rw [clinr1OverheadBound_eq_add]
  have hden_pos : 0 < (1 : ℝ) * (1 - (1 / 1000000 : ℝ)) ^ rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r *
      (1 - gp (1 / 1000000 : ℝ) 1) :=
    mul_pos (mul_pos one_pos (pow_pos (by norm_num) _)) (by rw [gp_one]; norm_num)
  have hden_le1 : (1 : ℝ) * (1 - (1 / 1000000 : ℝ)) ^ rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r *
      (1 - gp (1 / 1000000 : ℝ) 1) ≤ 1 := by
    have h1 : (1 - (1 / 1000000 : ℝ)) ^ rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 1 - gp (1 / 1000000 : ℝ) 1 ≤ 1 := by rw [gp_one]; norm_num
    have h2nn : 0 ≤ 1 - gp (1 / 1000000 : ℝ) 1 := by rw [gp_one]; norm_num
    nlinarith
  have hm_ge : (20 : ℝ) ≤ (rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r : ℝ) := by
    rw [rsvBlockSize_eq_add]; push_cast
    have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hfrac_ge : (21 : ℝ) ≤ ((rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r : ℝ) + ((1 : ℕ) : ℝ)) /
      (((1 : ℕ) : ℝ) * (1 - (1 / 1000000 : ℝ)) ^ rsvBlockSize ⟨2, 2, 4, 5⟩ 10 r *
        (1 - gp (1 / 1000000 : ℝ) 1)) := by
    push_cast at hden_pos hden_le1 ⊢
    rw [le_div_iff₀ hden_pos]
    nlinarith
  push_cast at hfrac_ge ⊢
  linarith

/-! ### 6. Non-degenerate intended-domain family witness (`s_k = n_k^2`, `D_k → ∞`) -/

/-- The `n`-qubit all-`X` Pauli operator `X^{⊗ n} : PauliOp (Fin n)`. -/
def allXPauli (n : ℕ) : PauliOp (Fin n) :=
  ⟨0, fun _ ↦ 1, fun _ ↦ 0⟩

/-- Single placed gate applying `X^{⊗ n}` across all `n` wires. -/
noncomputable def allXPlacedGate (n : ℕ) : Cslib.Quantum.PlacedGate n :=
  { arity := n
    gate := pauliUnitary (allXPauli n)
    wires := Function.Embedding.refl (Fin n) }

theorem allXPlacedGate_matrix (n : ℕ) :
    (allXPlacedGate n).matrix = pauliUnitary (allXPauli n) := by
  apply Subtype.ext
  ext y x
  rw [Cslib.Quantum.PlacedGate.matrix_apply]
  split_ifs with h
  · dsimp only [allXPlacedGate]; rfl
  · exact (h fun j hj ↦ (hj ⟨j, rfl⟩).elim).elim

/-- Concrete `n`-qubit Clifford circuit of exact length `s` consisting of `s` applications of
`X^{⊗ n}`. -/
noncomputable def allXCliffordCircuit (n s : ℕ) : Cslib.Quantum.Circuit n :=
  List.replicate s (allXPlacedGate n)

theorem allXCliffordCircuit_length (n s : ℕ) : (allXCliffordCircuit n s).length = s :=
  List.length_replicate

theorem allXCliffordCircuit_isClifford (n s : ℕ) :
    IsCliffordCircuit (allXCliffordCircuit n s) := by
  induction s with
  | zero => exact isCliffordCircuit_nil n
  | succ s ih =>
    unfold allXCliffordCircuit at ih ⊢
    rw [List.replicate_succ]
    refine isCliffordCircuit_cons ?_ ih
    rw [allXPlacedGate_matrix]
    exact isCliffordUnitary_pauli (allXPauli n)

/-- Concrete intended-domain family matching Section 5 (`main.tex:664`): `n_k = (k + 1)^2` qubits,
quadratic circuit size `s_k = n_k^2 = (k + 1)^4` gates, physical error rate `p_k = (k + 1)^{-3}`
(so `n_k p_k = 1 / (k + 1) → 0` and `s_k p_k = k + 1 → ∞`, exercising unbounded recursion depth
`D_k → ∞`). -/
noncomputable def quadraticCliffordFamily : CliffordCircuitFamily where
  qubits k := (k + 1) ^ 2
  circuit k := allXCliffordCircuit ((k + 1) ^ 2) ((k + 1) ^ 4)
  isClifford k := allXCliffordCircuit_isClifford ((k + 1) ^ 2) ((k + 1) ^ 4)
  qubits_pos k := Nat.one_le_pow 2 (k + 1) (by omega)
  size_pos k := by rw [allXCliffordCircuit_length]; exact Nat.one_le_pow 4 (k + 1) (by omega)

/-- **Non-degenerate intended-domain witness for Theorem 1 (`theorem_main`)**:
instantiates `theorem_main` on `c = ⟨2, 2, 4, 5⟩`, `quadraticCliffordFamily` (`n_k = (k+1)^2`,
`s_k = (k+1)^4`), and `p_k = (k+1)^{-3}`, witnessing all hypotheses jointly, unbounded recursion
depth `∀ M, ∃ k, M ≤ mainDepth (s k) (p k)`, vanishing logical error rate, gate overhead
`≤ 24 ⌈(s_k p_k)^4⌉₊`, and exact qubit overhead `(2 D_k + 1) + 1 / n_k`. -/
theorem theorem_main_witness :
    let c : ImplementationConstants := ⟨2, 2, 4, 5⟩
    let p : ℕ → ℝ := fun k ↦ 1 / ((k + 1 : ℝ) ^ 3)
    (∀ M : ℕ, ∃ k : ℕ, M ≤ mainDepth (quadraticCliffordFamily.circuit k).length (p k)) ∧
    ∃ (T : ∀ k, OrderedTree (mainDepth (quadraticCliffordFamily.circuit k).length (p k))),
      (∀ᶠ k in atTop,
        (T k).IsValid ∧
        (T k).treeSize = (quadraticCliffordFamily.circuit k).length ∧
        (subcircuitsAtHeight (T k) (quadraticCliffordFamily.circuit k) 0 (Nat.zero_le _)).flatten =
          quadraticCliffordFamily.circuit k ∧
        (∃ q sHat,
          Nonempty (TreeExecution c (quadraticCliffordFamily.qubits k) (p k) (T k) q sHat))) ∧
      (∀ (q sHat : ℕ → ℝ),
        (∀ᶠ k in atTop,
          Nonempty
            (TreeExecution c (quadraticCliffordFamily.qubits k) (p k) (T k) (q k) (sHat k))) →
          Tendsto q atTop (𝓝 0) ∧
          (∀ᶠ k in atTop,
            sHat k / ((quadraticCliffordFamily.circuit k).length : ℝ) ≤
              24 * (⌈(((quadraticCliffordFamily.circuit k).length : ℝ) * p k) ^ 4⌉₊ : ℝ))) ∧
      (∀ k,
        qubitOverhead (quadraticCliffordFamily.qubits k)
          (mainDepth (quadraticCliffordFamily.circuit k).length (p k)) =
          (2 * (mainDepth (quadraticCliffordFamily.circuit k).length (p k) : ℝ) + 1) +
            1 / (quadraticCliffordFamily.qubits k : ℝ)) := by
  have hp0 : ∀ k : ℕ, 0 < (1 : ℝ) / ((k + 1 : ℝ) ^ 3) := fun k ↦ by positivity
  have hnp : Tendsto (fun k : ℕ ↦ (quadraticCliffordFamily.qubits k : ℝ) *
      (1 / ((k + 1 : ℝ) ^ 3))) atTop (𝓝 0) := by
    have heq : (fun k : ℕ ↦ (quadraticCliffordFamily.qubits k : ℝ) * (1 / ((k + 1 : ℝ) ^ 3))) =
        fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) := by
      ext k
      dsimp only [quadraticCliffordFamily]
      push_cast
      have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    rw [heq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hsize : ∀ k : ℕ,
      Real.sqrt ((quadraticCliffordFamily.qubits k : ℝ) * (1 / ((k + 1 : ℝ) ^ 3))) <
        ((quadraticCliffordFamily.circuit k).length : ℝ) * (1 / ((k + 1 : ℝ) ^ 3)) ∨
        (2 + 5) * quadraticCliffordFamily.qubits k ≤
          20 * (quadraticCliffordFamily.circuit k).length := by
    intro k
    right
    dsimp only [quadraticCliffordFamily]
    rw [allXCliffordCircuit_length]
    have hle : (k + 1) ^ 2 ≤ (k + 1) ^ 4 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc
      (2 + 5) * (k + 1) ^ 2 ≤ 20 * (k + 1) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 20 * (k + 1) ^ 4 := Nat.mul_le_mul_left 20 hle
  refine ⟨?_, theorem_main (c := ⟨2, 2, 4, 5⟩) (by decide) quadraticCliffordFamily hp0 hnp hsize⟩
  intro M
  refine ⟨2 ^ M, ?_⟩
  have hsp : ((quadraticCliffordFamily.circuit (2 ^ M)).length : ℝ) *
      (1 / (((2 ^ M : ℕ) + 1 : ℝ) ^ 3)) = (2 ^ M : ℝ) + 1 := by
    dsimp only [quadraticCliffordFamily]
    rw [allXCliffordCircuit_length]
    push_cast
    have hpos : ((2 : ℝ) ^ M + 1) ≠ 0 := by positivity
    field_simp [hpos]
  rw [mainDepth, hsp]
  have hM_le_log : (M : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ M + 1) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    linarith
  have hceil := Nat.le_ceil (Real.logb 2 ((2 : ℝ) ^ M + 1) + 1)
  have hM_le_ceil : M ≤ ⌈Real.logb 2 ((2 : ℝ) ^ M + 1) + 1⌉₊ := by
    have : (M : ℝ) ≤ (⌈Real.logb 2 ((2 : ℝ) ^ M + 1) + 1⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  exact le_trans hM_le_ceil (le_max_right 1 _)

end

end Papers.arxiv_2511_22624
