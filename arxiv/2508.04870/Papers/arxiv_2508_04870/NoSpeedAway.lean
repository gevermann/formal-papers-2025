module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaled Jawhar, Evangelos Kranakis, "Linear
   Search for Capturing an Oblivious Mobile Target in the Sender/Receiver Model",
   arXiv:2508.04870, https://arxiv.org/abs/2508.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2508_04870.NoSpeedAwayModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The NoSpeed Away Model: Theorem 6 Refutations and Sharp Bounds (Section 3.2)

Analysis of Algorithm 6 (`NoSpeedAway S/R`) and Theorem 6 (`\label{thm:NoSpeedAwayS/RAlgorithm}`,
`main.tex:565-636`) of Khaled Jawhar and Evangelos Kranakis, *Linear Search for Capturing an
Oblivious Mobile Target in the Sender/Receiver Model* (`arXiv:2508.04870`).

The paper's proof (`main.tex:599-634`) evaluates only the Left-`R`-confirmation subcase (where
`1 + O(u^(10/3) log u)` indeed holds, proved in `noSpeedAway_left_confirm_upper_bound`). On a
right-side target missed at `v_{2m-1}`, `R` cannot wirelessly notify `S` in the S/R model, so `S`
completes its left leg of length `D_S(m) ~ 2^(f(2m)) T_m` and the competitive ratio grows as
`Ω(u^(14/3) log u)`. Moreover, `noSpeedAway_theorem_refuted_any_seq` shows that **no** strictly
increasing integer sequence `f : ℕ → ℕ` with `f 0 = 1` achieves `1 + O(u^(10/3) log u)`.

## Main results

- `noSpeedAwayUnitTime_ge_pow_sum`: universal exponential lower bound on `T_m` for arbitrary `f`.
- `noSpeedAway_theorem_refuted_any_seq`: universal refutation of Theorem 6 for all strictly
  increasing `f : ℕ → ℕ` with `f 0 = 1`.
- `noSpeedAway_theorem_refuted_pow2`: refutation of Theorem 6 for `f_k = 2^k`.
- `noSpeedAway_refutation_nonvacuous`: non-vacuity witness for the standing hypotheses.
- `noSpeedAway_left_confirm_upper_bound`: sound `1 + O(u^(10/3) log u)` bound in Subcase 3.
- `noSpeedAway_true_upper_bound`: sharp global `1 + O(u^(14/3) log u)` upper bound for `f_k = 2^k`.
-/

namespace Papers.arxiv_2508_04870

public section

/-- Strict monotonicity of the base-2 exponential sequence `k ↦ 2 ^ k`. -/
theorem pow2_strictMono : StrictMono (fun k : ℕ ↦ 2 ^ k) :=
  fun _ _ h ↦ Nat.pow_lt_pow_right one_lt_two h

/-! ### Refutation of Theorem 6 (Both `f_k = 2^k` and Arbitrary Strictly Increasing `f`) -/

/-- Universal exponential lower bound on `noSpeedAwayUnitTime f m` for ANY strictly increasing
sequence `f : ℕ → ℕ` with `f 0 = 1`. -/
theorem noSpeedAwayUnitTime_ge_pow_sum {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 1) :
    ∀ m : ℕ, 1 ≤ m →
      (2 : ℝ) ^ (2 * ∑ j ∈ Finset.range m, f (2 * j + 1)) ≤ noSpeedAwayUnitTime f m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add]
      rw [noSpeedAwayUnitTime_one]
      have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ f 1 := by
        have hf1 : 1 ≤ f 1 := by have := hf (show 0 < 1 by omega); omega
        exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hf1)
      have hsq : (2 : ℝ) ^ (2 * f 1) = ((2 : ℝ) ^ f 1) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hsq]
      nlinarith
    | succ k =>
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, mul_add, pow_add, noSpeedAwayUnitTime_succ]
      have hfk : 1 ≤ f (2 * (k + 1) + 1) := by
        have := hf (show 0 < 2 * (k + 1) + 1 by omega); omega
      have hp : (2 : ℝ) ≤ (2 : ℝ) ^ f (2 * (k + 1) + 1) :=
        le_trans (by norm_num) (pow_le_pow_right₀ one_le_two hfk)
      have hT := noSpeedAwayUnitTime_nonneg f (k + 1)
      have hTmid := noSpeedAwayUnitMidTime_ge_pow_mul hfk
      have hmid_nn : 0 ≤ noSpeedAwayUnitMidTime f (k + 1) :=
        le_trans (mul_nonneg (by positivity) hT) hTmid
      have hD2 := two_mul_noSpeedAwayUnitDistR2_ge hfk
      have hsq : (2 : ℝ) ^ (2 * f (2 * (k + 1) + 1)) =
          (2 : ℝ) ^ f (2 * (k + 1) + 1) * (2 : ℝ) ^ f (2 * (k + 1) + 1) := by
        rw [two_mul, pow_add]
      rw [hsq]
      nlinarith

/-- Exact capture iteration when `v_{2m-1} < I.speed ≤ v_{2m+1}`. -/
private theorem noSpeedAwayCaptureIter_of_between {f : ℕ → ℕ} (hf : StrictMono f)
    {I : AwayInstance} {m : ℕ} (hm : 1 ≤ m)
    (hlo : guessSpeed f (2 * (m - 1) + 1) < I.speed)
    (hhi : I.speed ≤ guessSpeed f (2 * m + 1)) :
    noSpeedAwayCaptureIter hf I = m := by
  apply noSpeedAwayCaptureIter_eq hf hhi
  intro k hk
  have hle : 2 * k + 1 ≤ 2 * (m - 1) + 1 := by omega
  exact lt_of_le_of_lt ((guessSpeed_strictMono hf).monotone hle) hlo

/-- Helper: `log (2 * 2^n) ≤ n + 1` for all `n : ℕ`. -/
private theorem log_two_mul_pow_le (n : ℕ) :
    Real.log (2 * (2 : ℝ) ^ n) ≤ (n : ℝ) + 1 := by
  have h1 : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  rw [h1, Real.log_pow]
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_le_log zero_lt_two h2e
    rwa [Real.log_exp] at this
  push_cast
  nlinarith

/-- Helper: for any `C : ℝ`, there exists `N₀ : ℕ` such that for all `n ≥ N₀`,
`1 + max C 1 * (2 * 2^n)^(10/3) * log (2 * 2^n) < (2 : ℝ) ^ ((7 : ℝ) / 2 * n)`. -/
private theorem exists_nat_rpow_seven_halves_gt (C : ℝ) :
    ∃ N₀ : ℕ, 7 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      1 + max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) * Real.log (2 * (2 : ℝ) ^ n) <
        (2 : ℝ) ^ (((7 : ℝ) / 2) * (n : ℝ)) := by
  have hpow_sq : ∀ k : ℕ, 4 ≤ k → (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 4 < k + 1 + 1)) with h4 | hgt
      · have hk3 : k = 3 := by omega
        subst hk3; norm_num
      · have hk4 : 4 ≤ k := by omega
        have ih' := ih hk4
        have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        have hk_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
        push_cast
        nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 + 128 * max C 1)
  let N₀ := max 24 (6 * (K + 4))
  refine ⟨N₀, by omega, fun n hn ↦ ?_⟩
  let k := n / 6
  have hk4 : 4 ≤ k := by omega
  have hkK : K + 4 ≤ k := by omega
  have hnk : (6 * k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 6 * k ≤ n by omega)
  have hnk_hi : (n : ℝ) + 1 ≤ 6 * (k : ℝ) + 6 := by
    have : n + 1 ≤ 6 * k + 6 := by omega
    exact_mod_cast this
  have h2pow_split : (2 : ℝ) ^ (((7 : ℝ) / 2) * (n : ℝ)) =
      (2 : ℝ) ^ (((10 : ℝ) / 3) * (n : ℝ)) * (2 : ℝ) ^ (((1 : ℝ) / 6) * (n : ℝ)) := by
    rw [← Real.rpow_add zero_lt_two]
    congr 1; ring
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (((1 : ℝ) / 6) * (n : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h103_eq :
      (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) ≤ 16 * (2 : ℝ) ^ (((10 : ℝ) / 3) * (n : ℝ)) := by
    have hmul : (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) =
        (2 : ℝ) ^ ((10 : ℝ) / 3) * ((2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) :=
      Real.mul_rpow (by positivity) (by positivity)
    rw [hmul, ← Real.rpow_natCast, ← Real.rpow_mul zero_lt_two.le, mul_comm (n : ℝ)]
    have h2_103 : (2 : ℝ) ^ ((10 : ℝ) / 3) ≤ 16 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    exact mul_le_mul_of_nonneg_right h2_103 (by positivity)
  have hlog := log_two_mul_pow_le n
  have hlog_nn : 0 ≤ Real.log (2 * (2 : ℝ) ^ n) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two; linarith)
  have hC1 : 1 ≤ max C 1 := le_max_right C 1
  have hLHS : max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) * Real.log (2 * (2 : ℝ) ^ n) ≤
      16 * max C 1 * ((n : ℝ) + 1) * (2 : ℝ) ^ (((10 : ℝ) / 3) * (n : ℝ)) := by
    have h1 : max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) ≤
        max C 1 * (16 * (2 : ℝ) ^ (((10 : ℝ) / 3) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left h103_eq (by linarith)
    have h2 := mul_le_mul h1 hlog hlog_nn (by positivity)
    linarith
  have hbase_ge1 : 1 ≤ (2 : ℝ) ^ (((10 : ℝ) / 3) * (n : ℝ)) :=
    Real.one_le_rpow one_le_two (by positivity)
  have hdom : 1 + 16 * max C 1 * ((n : ℝ) + 1) < (2 : ℝ) ^ k := by
    have hsq := hpow_sq k hk4
    have hk_real : (K : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast hkK
    have hk4_real : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    have h8k : (n : ℝ) + 1 ≤ 8 * (k : ℝ) := by linarith
    have h1 : 1 + 16 * max C 1 * ((n : ℝ) + 1) ≤ (1 + 128 * max C 1) * (k : ℝ) := by nlinarith
    have h2 : (1 + 128 * max C 1) * (k : ℝ) < (k : ℝ) ^ 2 := by nlinarith
    linarith
  rw [h2pow_split]
  nlinarith

/-- **Universal Refutation of Theorem 6 (`\label{thm:NoSpeedAwayS/RAlgorithm}`,
`main.tex:565-572`)**: For EVERY strictly increasing integer sequence `f : ℕ → ℕ` with
`f 0 = 1`, EVERY known distance `d > 0`, and EVERY constant `C : ℝ`, there exists an away
instance `I` (`I.dist = d`, `0 < I.speed < 1`) such that Algorithm 6's competitive ratio
strictly exceeds `1 + C * u^(10/3) * log u` (where `u = 1 / (1 - I.speed)`). -/
theorem noSpeedAway_theorem_refuted_any_seq {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 1)
    {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∃ (I : AwayInstance), I.dist = d ∧
      1 + C * (1 / (1 - I.speed)) ^ ((10 : ℝ) / 3) * Real.log (1 / (1 - I.speed)) <
        competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) := by
  by_contra hall
  push Not at hall
  obtain ⟨N₀, hN₀7, hN₀⟩ := exists_nat_rpow_seven_halves_gt C
  have hbound_of_u : ∀ (n : ℕ) (I : AwayInstance), N₀ ≤ n → I.dist = d →
      1 / (1 - I.speed) = (2 : ℝ) ^ n + 1 →
      competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) <
        (2 : ℝ) ^ (((7 : ℝ) / 2) * (n : ℝ)) := by
    intro n I hn hId hu
    have hI := hall I hId
    have hu_le : (2 : ℝ) ^ n + 1 ≤ 2 * (2 : ℝ) ^ n := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
      linarith
    have hu_ge1 : 1 ≤ (2 : ℝ) ^ n + 1 := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      linarith
    have hlog_le : Real.log ((2 : ℝ) ^ n + 1) ≤ Real.log (2 * (2 : ℝ) ^ n) :=
      Real.log_le_log (by linarith) hu_le
    have hrpow_le : ((2 : ℝ) ^ n + 1) ^ ((10 : ℝ) / 3) ≤ (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) :=
      Real.rpow_le_rpow (by linarith) hu_le (by norm_num)
    have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ n + 1) := Real.log_nonneg hu_ge1
    have h1 : C * ((2 : ℝ) ^ n + 1) ^ ((10 : ℝ) / 3) * Real.log ((2 : ℝ) ^ n + 1) ≤
        max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) * Real.log (2 * (2 : ℝ) ^ n) := by
      have hC : C ≤ max C 1 := le_max_left C 1
      have h1a : C * ((2 : ℝ) ^ n + 1) ^ ((10 : ℝ) / 3) ≤
          max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) := by
        calc C * ((2 : ℝ) ^ n + 1) ^ ((10 : ℝ) / 3)
            ≤ max C 1 * ((2 : ℝ) ^ n + 1) ^ ((10 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_right hC (by positivity)
          _ ≤ max C 1 * (2 * (2 : ℝ) ^ n) ^ ((10 : ℝ) / 3) :=
              mul_le_mul_of_nonneg_left hrpow_le (by linarith [le_max_right C 1])
      exact mul_le_mul h1a hlog_le hlog_nn (by positivity)
    rw [hu] at hI
    linarith [hN₀ n hn]
  have hexp_lt : ∀ K n : ℕ, (2 : ℝ) ^ K < (2 : ℝ) ^ (((7 : ℝ) / 2) * (n : ℝ)) →
      2 * K < 7 * n := by
    intro K n hlt
    rw [← Real.rpow_natCast] at hlt
    have hreal : (K : ℝ) < ((7 : ℝ) / 2) * (n : ℝ) :=
      (Real.rpow_lt_rpow_left_iff one_lt_two).mp hlt
    have h2 : (2 * K : ℝ) < (7 * n : ℝ) := by linarith
    exact_mod_cast h2
  let S : ℕ → ℕ := fun m ↦ ∑ j ∈ Finset.range m, f (2 * j + 1)
  have hsub2 : ∀ m : ℕ, N₀ + 2 ≤ m → 2 * f (2 * m) + 4 * S m < 7 * f (2 * m - 1) := by
    intro m hm
    let n := f (2 * m - 1)
    have hid : 2 * m - 1 ≤ f (2 * m - 1) := hf.id_le (2 * m - 1)
    have hn_ge : N₀ ≤ n := by omega
    let u : ℝ := (2 : ℝ) ^ n + 1
    have hu_gt1 : 1 < u := by
      simp only [u]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      linarith
    let v : ℝ := 1 - 1 / u
    have hv0 : 0 ≤ v := by
      simp only [v]
      have : 1 / u ≤ 1 := div_le_one_of_le₀ hu_gt1.le (by linarith)
      linarith
    have hv1 : v < 1 := by
      simp only [v]
      have hpos : 0 < 1 / u := by positivity
      linarith
    have h1v : 1 / (1 - v) = u := by
      simp only [v]
      field_simp [(by linarith : u ≠ 0)]
      ring
    let I : AwayInstance := ⟨⟨.right, d, v, hd, hv0⟩, hv1⟩
    have hm_iter : noSpeedAwayCaptureIter hf I = m := by
      apply noSpeedAwayCaptureIter_of_between hf (by omega)
      · have heq : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
        rw [heq, guessSpeed_lt_iff]
        simp only [I, v, u, n, sub_sub_cancel]
        exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
      · rw [le_guessSpeed_iff]
        simp only [I, v, u, n, sub_sub_cancel]
        have hlt : (2 : ℝ) ^ f (2 * m - 1) + 1 ≤ (2 : ℝ) ^ f (2 * m + 1) := by
          have h1 : f (2 * m - 1) + 1 ≤ f (2 * m + 1) := by
            have := hf (show 2 * m - 1 < 2 * m + 1 by omega); omega
          have h2 : 2 * (2 : ℝ) ^ f (2 * m - 1) ≤ (2 : ℝ) ^ f (2 * m + 1) := by
            rw [mul_comm, ← pow_succ]
            exact pow_le_pow_right₀ one_le_two h1
          have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m - 1) := one_le_pow₀ one_le_two
          linarith
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hlt
    have hCR_eq : competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) =
        1 + noSpeedAwayUnitTime f m + 2 * noSpeedAwayUnitDistS f m := by
      rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_right hf (show I.dir = .right from rfl),
        hm_iter]
      have hne1 : 1 - v ≠ 0 := (sub_pos.mpr hv1).ne'
      simp only [I]
      field_simp [hd.ne', hne1]
    have hCR_ge : (2 : ℝ) ^ (f (2 * m) + 2 * S m) ≤
        competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) := by
      rw [hCR_eq, pow_add]
      have hTm := noSpeedAwayUnitTime_ge_pow_sum hf hf0 m (by omega)
      have hf2m : 1 ≤ f (2 * m) := by have := hf (show 0 < 2 * m by omega); omega
      have hDS := two_mul_noSpeedAwayUnitDistS_ge hf2m
      have hTm_nn := noSpeedAwayUnitTime_nonneg f m
      have hmul := mul_le_mul_of_nonneg_left hTm (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ f (2 * m))
      linarith
    have hlt := lt_of_le_of_lt hCR_ge (hbound_of_u n I hn_ge rfl h1v)
    have hexp := hexp_lt (f (2 * m) + 2 * S m) n hlt
    omega
  have hsub3 : ∀ m : ℕ, N₀ + 2 ≤ m → 2 * f (2 * m + 1) + 4 * S m < 7 * f (2 * m) := by
    intro m hm
    let n := f (2 * m)
    have hid : 2 * m ≤ f (2 * m) := hf.id_le (2 * m)
    have hn_ge : N₀ ≤ n := by omega
    let u : ℝ := (2 : ℝ) ^ n + 1
    have hu_gt1 : 1 < u := by
      simp only [u]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      linarith
    let v : ℝ := 1 - 1 / u
    have hv0 : 0 ≤ v := by
      simp only [v]
      have : 1 / u ≤ 1 := div_le_one_of_le₀ hu_gt1.le (by linarith)
      linarith
    have hv1 : v < 1 := by
      simp only [v]
      have hpos : 0 < 1 / u := by positivity
      linarith
    have h1v : 1 / (1 - v) = u := by
      simp only [v]
      field_simp [(by linarith : u ≠ 0)]
      ring
    let I : AwayInstance := ⟨⟨.left, d, v, hd, hv0⟩, hv1⟩
    have hv_gt_2m : guessSpeed f (2 * m) < v := by
      rw [guessSpeed_lt_iff]
      simp only [v, u, n, sub_sub_cancel]
      exact div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    have hm_iter : noSpeedAwayCaptureIter hf I = m := by
      apply noSpeedAwayCaptureIter_of_between hf (by omega)
      · have h1 := guessSpeed_strictMono hf (show 2 * (m - 1) + 1 < 2 * m by omega)
        exact lt_trans h1 hv_gt_2m
      · rw [le_guessSpeed_iff]
        simp only [I, v, u, n, sub_sub_cancel]
        have hlt : (2 : ℝ) ^ f (2 * m) + 1 ≤ (2 : ℝ) ^ f (2 * m + 1) := by
          have h1 : f (2 * m) + 1 ≤ f (2 * m + 1) := by
            have := hf (show 2 * m < 2 * m + 1 by omega); omega
          have h2 : 2 * (2 : ℝ) ^ f (2 * m) ≤ (2 : ℝ) ^ f (2 * m + 1) := by
            rw [mul_comm, ← pow_succ]
            exact pow_le_pow_right₀ one_le_two h1
          have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ f (2 * m) := one_le_pow₀ one_le_two
          linarith
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hlt
    have hCR_eq : competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) =
        1 + noSpeedAwayUnitMidTime f m := by
      have hgt' : guessSpeed f (2 * noSpeedAwayCaptureIter hf I) < I.speed := by
        rw [hm_iter]; exact hv_gt_2m
      rw [competitiveRatio_away_eq,
        noSpeedAwayCaptureTime_left_gt hf (show I.dir = .left from rfl) hgt', hm_iter]
      have hne1 : 1 - v ≠ 0 := (sub_pos.mpr hv1).ne'
      simp only [I]
      field_simp [hd.ne', hne1]
    have hCR_ge : (2 : ℝ) ^ (f (2 * m + 1) + 2 * S m) ≤
        competitiveRatio (noSpeedAwayCaptureTime hf I) (tOptAway I) := by
      rw [hCR_eq, pow_add]
      have hTm := noSpeedAwayUnitTime_ge_pow_sum hf hf0 m (by omega)
      have hf2m1 : 1 ≤ f (2 * m + 1) := by have := hf (show 0 < 2 * m + 1 by omega); omega
      have hmid := noSpeedAwayUnitMidTime_ge_pow_mul hf2m1
      have hmul := mul_le_mul_of_nonneg_left hTm
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ f (2 * m + 1))
      linarith
    have hlt := lt_of_le_of_lt hCR_ge (hbound_of_u n I hn_ge rfl h1v)
    have hexp := hexp_lt (f (2 * m + 1) + 2 * S m) n hlt
    omega
  let m := N₀ + 2
  have h2_m := hsub2 m le_rfl
  have h2_m1 := hsub2 (m + 1) (by omega)
  have h3_m := hsub3 m le_rfl
  have hS_step : S (m + 1) = S m + f (2 * m + 1) := by
    simp only [S, Finset.sum_range_succ]
  have hS_prev : S m = S (m - 1) + f (2 * (m - 1) + 1) := by
    have hsplit : m = (m - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    simp only [S, Finset.sum_range_succ]
  have hidx1 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  have hidx2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hidx1] at hS_prev
  rw [hidx2] at h2_m1
  have hmono_m : f (2 * m - 1) < f (2 * m) := hf (by omega)
  have hmono_m1 : f (2 * m + 1) < f (2 * (m + 1)) := hf (by omega)
  omega

/-- **Refutation of Theorem 6 for the paper's explicit sequence `f_k = 2^k`
(`main.tex:565-572, 612`)**. -/
theorem noSpeedAway_theorem_refuted_pow2 {d : ℝ} (hd : 0 < d) (C : ℝ) :
    ∃ (I : AwayInstance), I.dist = d ∧
      1 + C * (1 / (1 - I.speed)) ^ ((10 : ℝ) / 3) * Real.log (1 / (1 - I.speed)) <
        competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) :=
  noSpeedAway_theorem_refuted_any_seq pow2_strictMono rfl hd C

/-- Non-vacuity witness confirming that the standing hypotheses of
`noSpeedAway_theorem_refuted_any_seq` (`StrictMono f`, `f 0 = 1`, `0 < d`) are jointly
satisfied on concrete intended-domain parameters. -/
theorem noSpeedAway_refutation_nonvacuous :
    ∃ (f : ℕ → ℕ) (d : ℝ), StrictMono f ∧ f 0 = 1 ∧ 0 < d :=
  ⟨fun k ↦ 2 ^ k, 1, pow2_strictMono, rfl, zero_lt_one⟩

/-! ### Sharp Positive Upper Bounds for Algorithm 6 with `f_k = 2^k` -/

private def evenPow2Sum (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, 2 ^ (2 * j + 2)

private theorem three_mul_evenPow2Sum (m : ℕ) :
    3 * evenPow2Sum m + 4 = 4 * 4 ^ m := by
  induction m with
  | zero => simp [evenPow2Sum]
  | succ m ih =>
    simp only [evenPow2Sum, Finset.sum_range_succ] at ih ⊢
    have h4 : 2 ^ (2 * m + 2) = 4 * 4 ^ m := by
      rw [pow_add, pow_mul]; ring
    omega

private theorem noSpeedAwayUnitTime_pow2_upper (m : ℕ) (hm : 1 ≤ m) :
    noSpeedAwayUnitTime (fun k ↦ 2 ^ k) m ≤
      (10 - 2 / (2 : ℝ) ^ m) * (4 : ℝ) ^ m * (2 : ℝ) ^ (evenPow2Sum m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [noSpeedAwayUnitTime_one_pow2]
      simp only [evenPow2Sum]
      norm_num
    | succ k =>
      cases k with
      | zero =>
        rw [noSpeedAwayUnitTime_two_pow2]
        simp only [evenPow2Sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        norm_num
      | succ j =>
        set n := j + 2
        have hn2 : 2 ≤ n := by omega
        have ih' := ih (by omega)
        have hTn_ge : (2 : ℝ) ^ (evenPow2Sum n) ≤ noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n := by
          have hlow := noSpeedAwayUnitTime_ge_pow_sum pow2_strictMono rfl n (by omega)
          have hEq : 2 * ∑ i ∈ Finset.range n, (2 : ℕ) ^ (2 * i + 1) = evenPow2Sum n := by
            simp only [evenPow2Sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_succ]; ring
          rwa [hEq] at hlow
        have hsum_succ : evenPow2Sum (n + 1) = evenPow2Sum n + 2 ^ (2 * n + 2) := by
          simp [evenPow2Sum, Finset.sum_range_succ]
        set P : ℝ := (2 : ℝ) ^ (2 ^ (2 * n + 1))
        have hP2 : (2 : ℝ) ^ (2 ^ (2 * n + 2)) = P ^ 2 := by
          simp only [P]
          rw [← pow_mul]
          congr 1
        have hP_ge_n : (64 * (2 : ℝ) ^ (n + 1)) ≤ P := by
          have hexp : n + 7 ≤ 2 ^ (2 * n + 1) := by
            clear ih ih' hTn_ge hsum_succ hP2
            induction j with
            | zero => norm_num [n]
            | succ j ihj =>
              have hj := ihj
              have hstep : 2 ^ (2 * (j + 1 + 2) + 1) = 4 * 2 ^ (2 * (j + 2) + 1) := by
                rw [show 2 * (j + 1 + 2) + 1 = (2 * (j + 2) + 1) + 2 by omega, pow_add]; ring
              dsimp only [n] at hj ⊢
              omega
          have h1 : (2 : ℝ) ^ (n + 7) ≤ P := pow_le_pow_right₀ one_le_two hexp
          have h2 : (2 : ℝ) ^ (n + 7) = 64 * (2 : ℝ) ^ (n + 1) := by
            rw [show n + 7 = (n + 1) + 6 by omega, pow_add]; ring
          linarith
        have hEn_ge_n : (64 * (2 : ℝ) ^ (n + 1)) ≤ (2 : ℝ) ^ (evenPow2Sum n) := by
          have hE : n + 7 ≤ evenPow2Sum n := by
            clear ih ih' hTn_ge hsum_succ hP2 hP_ge_n
            induction j with
            | zero =>
              simp only [n, evenPow2Sum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
              norm_num
            | succ j ihj =>
              have hj := ihj
              dsimp only [n] at hj ⊢
              simp only [evenPow2Sum, Finset.sum_range_succ] at hj ⊢
              have : 1 ≤ 2 ^ (2 * (j + 2) + 2) := Nat.one_le_pow _ _ (by norm_num)
              omega
          have h1 : (2 : ℝ) ^ (n + 7) ≤ (2 : ℝ) ^ (evenPow2Sum n) :=
            pow_le_pow_right₀ one_le_two hE
          have h2 : (2 : ℝ) ^ (n + 7) = 64 * (2 : ℝ) ^ (n + 1) := by
            rw [show n + 7 = (n + 1) + 6 by omega, pow_add]; ring
          linarith
        have hP_pos : 0 < P := by positivity
        have hP1 : 1 ≤ P := by
          have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ one_le_two
          linarith
        have hTn_ge_n : 64 * (2 : ℝ) ^ (n + 1) ≤ noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n :=
          le_trans hEn_ge_n hTn_ge
        have hT_next : noSpeedAwayUnitTime (fun k ↦ 2 ^ k) (n + 1) ≤
            4 * P ^ 2 * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
            8 * P * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
            4 * P ^ 2 + 4 * P :=
          noSpeedAwayUnitTime_succ_le_quad (fun k ↦ 2 ^ k) n
        have h2n1_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
        have hinvP : 8 * P ≤ 4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1)) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have hinvT : 4 * P ^ 2 + 4 * P ≤
            (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n := by
          have h1 : 4 * P ^ 2 + 4 * P ≤ 8 * P ^ 2 := by nlinarith
          have h2 : 8 * P ^ 2 ≤
              (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * (64 * (2 : ℝ) ^ (n + 1)) := by
            have hEq : (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * (64 * (2 : ℝ) ^ (n + 1)) =
                8 * P ^ 2 := by field_simp [h2n1_pos.ne']; ring
            linarith
          have h3 : (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * (64 * (2 : ℝ) ^ (n + 1)) ≤
              (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n :=
            mul_le_mul_of_nonneg_left hTn_ge_n (by positivity)
          linarith
        have hfactor : noSpeedAwayUnitTime (fun k ↦ 2 ^ k) (n + 1) ≤
            4 * P ^ 2 * (1 + 1 / (16 * (2 : ℝ) ^ (n + 1))) *
              noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n := by
          have hTn_nn := noSpeedAwayUnitTime_nonneg (fun k ↦ 2 ^ k) n
          have hmulP : 8 * P * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n ≤
              (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n :=
            mul_le_mul_of_nonneg_right hinvP hTn_nn
          have hEq : 4 * P ^ 2 * (1 + 1 / (16 * (2 : ℝ) ^ (n + 1))) *
                noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n =
              4 * P ^ 2 * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
              (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
              (4 * P ^ 2 / (32 * (2 : ℝ) ^ (n + 1))) * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n := by
            field_simp [h2n1_pos.ne']
            ring
          linarith
        have hcoeff :
            (10 - 2 / (2 : ℝ) ^ n) * (1 + 1 / (16 * (2 : ℝ) ^ (n + 1))) ≤
              10 - 2 / (2 : ℝ) ^ (n + 1) := by
          have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have h2n1 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
          rw [h2n1]
          field_simp [h2n_pos.ne']
          have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
          nlinarith
        calc noSpeedAwayUnitTime (fun k ↦ 2 ^ k) (n + 1)
            ≤ 4 * P ^ 2 * (1 + 1 / (16 * (2 : ℝ) ^ (n + 1))) *
                ((10 - 2 / (2 : ℝ) ^ n) * (4 : ℝ) ^ n * (2 : ℝ) ^ (evenPow2Sum n)) := by
              refine le_trans hfactor (mul_le_mul_of_nonneg_left ih' (by positivity))
          _ = ((10 - 2 / (2 : ℝ) ^ n) * (1 + 1 / (16 * (2 : ℝ) ^ (n + 1)))) *
                (4 * (4 : ℝ) ^ n) * (P ^ 2 * (2 : ℝ) ^ (evenPow2Sum n)) := by ring
          _ ≤ (10 - 2 / (2 : ℝ) ^ (n + 1)) * (4 * (4 : ℝ) ^ n) *
                (P ^ 2 * (2 : ℝ) ^ (evenPow2Sum n)) := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
          _ = (10 - 2 / (2 : ℝ) ^ (n + 1)) * (4 : ℝ) ^ (n + 1) *
                (2 : ℝ) ^ (evenPow2Sum (n + 1)) := by
              rw [hsum_succ, pow_add (2 : ℝ) (evenPow2Sum n), hP2, pow_succ (4 : ℝ)]
              ring

private theorem log2_ge_one {u : ℝ} (hu : 1 ≤ u) : 1 ≤ Real.log (2 * u) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hlog2, one_mul]
  exact Real.log_le_log zero_lt_two (by linarith)

private theorem pow2_le_log2 {k : ℕ} {u : ℝ} (hu : (2 : ℝ) ^ (2 ^ k) ≤ u) :
    ((2 : ℝ) ^ k) ≤ Real.log (2 * u) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hlog2]
  have h1 : (2 : ℝ) ^ (2 ^ k) ≤ 2 * u := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
    linarith
  have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k)) h1
  rw [Real.log_pow] at h2
  have hcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
  rwa [hcast] at h2

/-- Sound positive theorem matching the Left-`R`-confirmation subcase analyzed in
`main.tex:599-634`: when the target is on the left and missed by `S` in iteration `m`
(so `guessSpeed (fun k ↦ 2 ^ k) (2 * m) < I.speed`), Algorithm 6 with `f_k = 2^k` achieves
`CR ≤ 1 + 64 * u^(10/3) * log_2(2 u)` (i.e. `1 + O(u^(10/3) log u)`). -/
theorem noSpeedAway_left_confirm_upper_bound (I : AwayInstance)
    (hdir : I.dir = .left)
    (hmiss : guessSpeed (fun k ↦ 2 ^ k)
      (2 * noSpeedAwayCaptureIter pow2_strictMono I) < I.speed) :
    let u := 1 / (1 - I.speed)
    competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) ≤
      1 + 64 * u ^ ((10 : ℝ) / 3) * (Real.log (2 * u) / Real.log 2) := by
  set m := noSpeedAwayCaptureIter pow2_strictMono I
  set u := 1 / (1 - I.speed)
  set L := Real.log (2 * u) / Real.log 2
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hu1 : 1 ≤ u := by
    simp only [u]; rw [le_div_iff₀ h1v]; linarith [I.speed_nonneg]
  have hL1 : 1 ≤ L := log2_ge_one hu1
  have hu10 : 1 ≤ u ^ ((10 : ℝ) / 3) := Real.one_le_rpow hu1 (by norm_num)
  have hCR_eq : competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) =
      1 + noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) m := by
    rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_left_gt pow2_strictMono hdir hmiss]
    field_simp [I.dist_pos.ne', h1v.ne']
    rfl
  rw [hCR_eq, add_le_add_iff_left]
  cases hmEq : m with
  | zero =>
    rw [noSpeedAwayUnitMidTime_zero]
    norm_num
    nlinarith
  | succ k =>
    set n := k + 1
    rw [hmEq] at hmiss
    have hB_lt : (2 : ℝ) ^ (2 ^ (2 * n)) < u := by
      have hsub : 1 - I.speed < 1 / (2 : ℝ) ^ (2 ^ (2 * n)) := guessSpeed_lt_iff.mp hmiss
      simp only [u]
      rw [lt_div_iff₀ h1v]
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * n)))).mp hsub
      linarith
    have h4n_le_L : (4 : ℝ) ^ n ≤ L := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      rw [h4]
      exact pow2_le_log2 hB_lt.le
    have hE_le : (2 : ℝ) ^ (evenPow2Sum n) ≤ u ^ ((4 : ℝ) / 3) := by
      have h3 := three_mul_evenPow2Sum n
      have hexp : (evenPow2Sum n : ℝ) ≤ ((4 : ℝ) / 3) * ((2 ^ (2 * n) : ℕ) : ℝ) := by
        have hnat : 3 * evenPow2Sum n ≤ 4 * 2 ^ (2 * n) := by
          have h4 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
          omega
        have hreal : (3 : ℝ) * (evenPow2Sum n : ℝ) ≤ 4 * ((2 ^ (2 * n) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc (2 : ℝ) ^ (evenPow2Sum n)
          = (2 : ℝ) ^ (evenPow2Sum n : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (((4 : ℝ) / 3) * ((2 ^ (2 * n) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = ((2 : ℝ) ^ (2 ^ (2 * n))) ^ ((4 : ℝ) / 3) := by
            rw [mul_comm, Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
        _ ≤ u ^ ((4 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hB_lt.le (by norm_num)
    have hTn_upper : noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n ≤ 10 * u ^ ((4 : ℝ) / 3) * L := by
      have hu0 := noSpeedAwayUnitTime_pow2_upper n (by omega)
      have hc : 10 - 2 / (2 : ℝ) ^ n ≤ 10 := by
        have hpos : 0 < 2 / (2 : ℝ) ^ n := by positivity
        linarith
      calc noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n
          ≤ 10 * (4 : ℝ) ^ n * (2 : ℝ) ^ (evenPow2Sum n) := by
            have h1 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
            have h2 := mul_le_mul_of_nonneg_right h1
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (evenPow2Sum n))
            linarith
        _ ≤ 10 * L * u ^ ((4 : ℝ) / 3) := by
            have h1 : 10 * (4 : ℝ) ^ n ≤ 10 * L := by linarith
            exact mul_le_mul h1 hE_le (by positivity) (by positivity)
        _ = 10 * u ^ ((4 : ℝ) / 3) * L := by ring
    have hP_le : (2 : ℝ) ^ (2 ^ (2 * n + 1)) ≤ u ^ (2 : ℝ) := by
      have hsq : (2 : ℝ) ^ (2 ^ (2 * n + 1)) = ((2 : ℝ) ^ (2 ^ (2 * n))) ^ (2 : ℕ) := by
        rw [← pow_mul]; congr 1
      rw [hsq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hB_lt.le (by norm_num)
    have hu_split : u ^ (2 : ℝ) * u ^ ((4 : ℝ) / 3) = u ^ ((10 : ℝ) / 3) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
    have hu4_le : u ^ ((4 : ℝ) / 3) ≤ u ^ ((10 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hu2_le : u ^ (2 : ℝ) ≤ u ^ ((10 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hMid_le : noSpeedAwayUnitMidTime (fun k ↦ 2 ^ k) n ≤
        noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
          2 * (2 : ℝ) ^ (2 ^ (2 * n + 1)) * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) :=
      noSpeedAwayUnitMidTime_le_pow_mul (fun k ↦ 2 ^ k) n
    have hprod : (2 : ℝ) ^ (2 ^ (2 * n + 1)) * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) ≤
        u ^ (2 : ℝ) * (1 + 10 * u ^ ((4 : ℝ) / 3) * L) :=
      mul_le_mul hP_le (by linarith) (by linarith [noSpeedAwayUnitTime_nonneg (fun k ↦ 2 ^ k) n])
        (by positivity)
    have hterm : u ^ (2 : ℝ) * (1 + 10 * u ^ ((4 : ℝ) / 3) * L) =
        u ^ (2 : ℝ) + 10 * u ^ ((10 : ℝ) / 3) * L := by
      rw [mul_add, mul_one, ← mul_assoc, mul_left_comm (u ^ (2 : ℝ)) 10, hu_split]
    nlinarith

/-- Sharp global upper bound for Algorithm 6 with `f_k = 2^k` across ALL target sides and ALL
speeds `0 ≤ v < 1`: `CR ≤ 1 + 256 * u^(14/3) * log_2(2 u)` (matching the `Ω(u^(14/3) log u)`
lower bound on right-side targets). -/
theorem noSpeedAway_true_upper_bound (I : AwayInstance) :
    let u := 1 / (1 - I.speed)
    competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) ≤
      1 + 256 * u ^ ((14 : ℝ) / 3) * (Real.log (2 * u) / Real.log 2) := by
  set m := noSpeedAwayCaptureIter pow2_strictMono I
  set u := 1 / (1 - I.speed)
  set L := Real.log (2 * u) / Real.log 2
  have h1v : 0 < 1 - I.speed := sub_pos.mpr I.speed_lt_one
  have hu1 : 1 ≤ u := by
    simp only [u]; rw [le_div_iff₀ h1v]; linarith [I.speed_nonneg]
  have hL1 : 1 ≤ L := log2_ge_one hu1
  have hu14 : 1 ≤ u ^ ((14 : ℝ) / 3) := Real.one_le_rpow hu1 (by norm_num)
  have hu1_le14 : u ≤ u ^ ((14 : ℝ) / 3) := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 14 / 3 by norm_num)
  by_cases hsub3 : I.dir = .left ∧ guessSpeed (fun k ↦ 2 ^ k) (2 * m) < I.speed
  · have h1 := noSpeedAway_left_confirm_upper_bound I hsub3.1 hsub3.2
    have hpow : u ^ ((10 : ℝ) / 3) ≤ u ^ ((14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    nlinarith
  cases hmEq : m with
  | zero =>
    cases hdir : I.dir with
    | right =>
      have hCR : competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) = 5 := by
        rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_right pow2_strictMono hdir]
        have hm0 : noSpeedAwayCaptureIter pow2_strictMono I = 0 := hmEq
        rw [hm0, noSpeedAwayUnitTime_zero, noSpeedAwayUnitDistS_zero]
        field_simp [I.dist_pos.ne', h1v.ne']
        norm_num
      rw [hCR]; nlinarith
    | left =>
      have hvS : I.speed ≤ guessSpeed (fun k ↦ 2 ^ k)
          (2 * noSpeedAwayCaptureIter pow2_strictMono I) := by
        by_contra hlt; push Not at hlt; exact hsub3 ⟨hdir, hlt⟩
      have hCR :
          competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) = 1 + 2 * u := by
        rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_left_le pow2_strictMono hdir hvS]
        have hm0 : noSpeedAwayCaptureIter pow2_strictMono I = 0 := hmEq
        rw [hm0, noSpeedAwayUnitTime_zero]
        simp only [mul_zero, sub_zero, add_zero, u]
        field_simp [I.dist_pos.ne', h1v.ne']
      rw [hCR]; nlinarith
  | succ k =>
    set n := k + 1
    have hmiss_prev : guessSpeed (fun k ↦ 2 ^ k) (2 * k + 1) < I.speed :=
      noSpeedAwayCaptureIter_min pow2_strictMono I
        (by rw [show noSpeedAwayCaptureIter pow2_strictMono I = k + 1 from hmEq]; omega)
    have hB_lt : (2 : ℝ) ^ (2 ^ (2 * k + 1)) < u := by
      have hsub : 1 - I.speed < 1 / (2 : ℝ) ^ (2 ^ (2 * k + 1)) := guessSpeed_lt_iff.mp hmiss_prev
      simp only [u]
      rw [lt_div_iff₀ h1v]
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k + 1)))).mp hsub
      linarith
    have h4n_le_2L : (4 : ℝ) ^ n ≤ 2 * L := by
      have h4 : (4 : ℝ) ^ n = 2 * (2 : ℝ) ^ (2 * k + 1) := by
        simp only [n, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
      rw [h4]
      linarith [pow2_le_log2 hB_lt.le]
    have hE_le : (2 : ℝ) ^ (evenPow2Sum n) ≤ u ^ ((8 : ℝ) / 3) := by
      have h3 := three_mul_evenPow2Sum n
      have hexp : (evenPow2Sum n : ℝ) ≤ ((8 : ℝ) / 3) * ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
        have hnat : 3 * evenPow2Sum n ≤ 8 * 2 ^ (2 * k + 1) := by
          have h4 : 4 ^ n = 2 * 2 ^ (2 * k + 1) := by
            simp only [n, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
            rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ]; ring
          omega
        have hreal : (3 : ℝ) * (evenPow2Sum n : ℝ) ≤ 8 * ((2 ^ (2 * k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc (2 : ℝ) ^ (evenPow2Sum n)
          = (2 : ℝ) ^ (evenPow2Sum n : ℝ) := (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (((8 : ℝ) / 3) * ((2 ^ (2 * k + 1) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = ((2 : ℝ) ^ (2 ^ (2 * k + 1))) ^ ((8 : ℝ) / 3) := by
            rw [mul_comm, Real.rpow_mul zero_lt_two.le, Real.rpow_natCast]
        _ ≤ u ^ ((8 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) hB_lt.le (by norm_num)
    have hTn_upper : noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n ≤ 20 * u ^ ((8 : ℝ) / 3) * L := by
      have hu0 := noSpeedAwayUnitTime_pow2_upper n (by omega)
      have hc : 10 - 2 / (2 : ℝ) ^ n ≤ 10 := by
        have hpos : 0 < 2 / (2 : ℝ) ^ n := by positivity
        linarith
      calc noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n
          ≤ 10 * (4 : ℝ) ^ n * (2 : ℝ) ^ (evenPow2Sum n) := by
            have h1 := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ n)
            have h2 := mul_le_mul_of_nonneg_right h1
              (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (evenPow2Sum n))
            linarith
        _ ≤ 10 * (2 * L) * u ^ ((8 : ℝ) / 3) := by
            have h1 : 10 * (4 : ℝ) ^ n ≤ 10 * (2 * L) := by linarith
            exact mul_le_mul h1 hE_le (by positivity) (by positivity)
        _ = 20 * u ^ ((8 : ℝ) / 3) * L := by ring
    have hP2n_le : (2 : ℝ) ^ (2 ^ (2 * n)) ≤ u ^ (2 : ℝ) := by
      have hsq : (2 : ℝ) ^ (2 ^ (2 * n)) = ((2 : ℝ) ^ (2 ^ (2 * k + 1))) ^ (2 : ℕ) := by
        rw [← pow_mul]; congr 1
      rw [hsq, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hB_lt.le (by norm_num)
    have hu_split2 : u ^ (2 : ℝ) * u ^ ((8 : ℝ) / 3) = u ^ ((14 : ℝ) / 3) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
    have hu_split1 : u * u ^ ((8 : ℝ) / 3) = u ^ ((11 : ℝ) / 3) := by
      calc u * u ^ ((8 : ℝ) / 3)
          = u ^ (1 : ℝ) * u ^ ((8 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + (8 : ℝ) / 3) := (Real.rpow_add (by linarith) _ _).symm
        _ = u ^ ((11 : ℝ) / 3) := by norm_num
    have hu8_le : u ^ ((8 : ℝ) / 3) ≤ u ^ ((14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hu11_le : u ^ ((11 : ℝ) / 3) ≤ u ^ ((14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    have hu2_le : u ^ (2 : ℝ) ≤ u ^ ((14 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
    cases hdir : I.dir with
    | right =>
      have hCR : competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) =
          1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
            2 * noSpeedAwayUnitDistS (fun k ↦ 2 ^ k) n := by
        rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_right pow2_strictMono hdir]
        have hmn : noSpeedAwayCaptureIter pow2_strictMono I = n := hmEq
        rw [hmn]
        field_simp [I.dist_pos.ne', h1v.ne']
      rw [hCR]
      have hDS : noSpeedAwayUnitDistS (fun k ↦ 2 ^ k) n ≤
          (2 : ℝ) ^ (2 ^ (2 * n)) * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) :=
        noSpeedAwayUnitDistS_le_pow_mul (fun k ↦ 2 ^ k) n
      have hprod : (2 : ℝ) ^ (2 ^ (2 * n)) * (1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) ≤
          u ^ (2 : ℝ) * (1 + 20 * u ^ ((8 : ℝ) / 3) * L) :=
        mul_le_mul hP2n_le (by linarith)
          (by linarith [noSpeedAwayUnitTime_nonneg (fun k ↦ 2 ^ k) n]) (by positivity)
      have hterm : u ^ (2 : ℝ) * (1 + 20 * u ^ ((8 : ℝ) / 3) * L) =
          u ^ (2 : ℝ) + 20 * u ^ ((14 : ℝ) / 3) * L := by
        rw [mul_add, mul_one, ← mul_assoc, mul_left_comm (u ^ (2 : ℝ)) 20, hu_split2]
      nlinarith
    | left =>
      have hvS : I.speed ≤ guessSpeed (fun k ↦ 2 ^ k)
          (2 * noSpeedAwayCaptureIter pow2_strictMono I) := by
        by_contra hlt; push Not at hlt; exact hsub3 ⟨hdir, hlt⟩
      have hCR : competitiveRatio (noSpeedAwayCaptureTime pow2_strictMono I) (tOptAway I) =
          1 + noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n +
            2 * u * (1 + I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) := by
        rw [competitiveRatio_away_eq, noSpeedAwayCaptureTime_left_le pow2_strictMono hdir hvS]
        have hmn : noSpeedAwayCaptureIter pow2_strictMono I = n := hmEq
        rw [hmn]
        simp only [u]
        field_simp [I.dist_pos.ne', h1v.ne']
        ring
      rw [hCR]
      have hv_lt1 : I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n ≤
          noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n := by
        nlinarith [I.speed_lt_one, noSpeedAwayUnitTime_nonneg (fun k ↦ 2 ^ k) n]
      have h2u : 2 * u * (1 + I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) ≤
          2 * u + 40 * u ^ ((11 : ℝ) / 3) * L := by
        have h1 : 2 * u * (1 + I.speed * noSpeedAwayUnitTime (fun k ↦ 2 ^ k) n) ≤
            2 * u * (1 + 20 * u ^ ((8 : ℝ) / 3) * L) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        have h2 : 2 * u * (1 + 20 * u ^ ((8 : ℝ) / 3) * L) =
            2 * u + 40 * u ^ ((11 : ℝ) / 3) * L := by
          rw [mul_add, mul_one, ← mul_assoc, mul_left_comm (2 * u) 20]
          have : 2 * u * u ^ ((8 : ℝ) / 3) = 2 * (u * u ^ ((8 : ℝ) / 3)) := by ring
          rw [this, hu_split1]; ring
        linarith
      nlinarith

end

end Papers.arxiv_2508_04870
