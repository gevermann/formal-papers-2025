module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengcai Liu, Siwei Chen, Zejun Xiang,
   Shasha Zhang, Xiangyong Zeng, "Enhancing Deep Learning-Based Rotational-XOR Attacks on
   Lightweight Block Ciphers Simon32/64 and Simeck32/64", arXiv:2511.06336,
   https://arxiv.org/abs/2511.06336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2511_06336.DataFormats
public import Papers.arxiv_2511_06336.RXPropagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bayesian Key-Recovery Scoring, Complexity Bounds, and Non-Vacuity Witnesses

This module formalizes the key-recovery scoring formulas, complexity calculations, and
sensitive-bit space reductions from Sections 5 and 6 of `arXiv:2511.06336`, together with
unconditional non-degenerate witnesses on `n = 16`:

- **Log-odds scoring (`Algorithm 3`, Line 6, `main.tex:508`)**:
  `logOdds v = log₂(v / (1 - v))`, proved antisymmetric around `1 / 2`, strictly increasing on
  `(0, 1)`, positive iff `v > 1 / 2`, and additive over independent samples.
- **Weighted WKR / JWKR Bayesian key-search objective (`Algorithm 3`, Line 10, `main.tex:516`)**:
  `bayesianKeyScore`, proved nonnegative, vanishing iff observed means exactly match the shifted
  WKR profile, and globally (and uniquely, under profile identifiability) minimized at the true
  subkey `kTrue`.
- **Attack data and residual key-space complexities (`main.tex:150-184, 566-666`)**:
  - Exact chosen-plaintext counts and `log₂` brackets for Simon32/64 (`57344`,
    `15.80 < log₂ < 15.81`) and Simeck32/64 (`73728`, `16.166 < log₂ < 16.171`).
  - `card_consistentKeys`: fixing `b` recovered key bits in `BitString K` leaves exactly
    `2 ^ (K - b)` master-key candidates (`2 ^ 32` for 14r/15r Simon32/64, `2 ^ 51` for 16r
    Simeck32/64, `2 ^ 54` for 17r Simeck32/64).
  - Full JWKR runtime projection (`25 * 2 ^ 16 = 1638400`, `20.6 < log₂ < 20.67`, `main.tex:599`)
    and exact sensitive-bit pair-table reduction (`2 ^ 32 → 2 ^ 10` for 5 bits and `2 ^ 16` for 8
    bits, `main.tex:604, 643, 656`).
- **Joint non-vacuity witnesses (`docs/CHECKLIST.md`)**:
  concrete non-degenerate `n = 16` witnesses inhabiting the paper's main predicates and scoring
  theorems simultaneously.
-/

public section

namespace Papers.arxiv_2511_06336

open Cslib

/-! ### Log-Odds Scoring (`Algorithm 3`, `main.tex:508`) -/

/-- Log-odds score `w(v) = log₂(v / (1 - v))` used in `BayesianKeySearch` (`main.tex:508`). -/
noncomputable def logOdds (v : ℝ) : ℝ :=
  Real.logb 2 (v / (1 - v))

/-- A random-chance distinguisher score `v = 1 / 2` gives log-odds `0`. -/
theorem logOdds_half : logOdds (1 / 2) = 0 := by
  rw [logOdds]
  norm_num

/-- Antisymmetry of log-odds around `1 / 2`: `w(1 - v) = -w(v)`. -/
theorem logOdds_one_sub (v : ℝ) :
    logOdds (1 - v) = -logOdds v := by
  rw [logOdds, logOdds, sub_sub_cancel, ← inv_div, Real.logb_inv]

/-- `logOdds` is strictly increasing on `(0, 1)`. -/
theorem logOdds_strictMonoOn : StrictMonoOn logOdds (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rw [logOdds, logOdds]
  have ha1 : 0 < 1 - a := sub_pos.mpr ha.2
  have hb1 : 0 < 1 - b := sub_pos.mpr hb.2
  have hpos : 0 < a / (1 - a) := div_pos ha.1 ha1
  have hlt : a / (1 - a) < b / (1 - b) := by
    rw [div_lt_div_iff₀ ha1 hb1]
    nlinarith
  exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- For `v ∈ (0, 1)`, log-odds is strictly positive iff `v > 1 / 2`. -/
theorem logOdds_pos_iff {v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    0 < logOdds v ↔ 1 / 2 < v := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hv : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
  rw [← logOdds_half]
  exact logOdds_strictMonoOn.lt_iff_lt hhalf hv

/-- Summing log-odds across `s` equals `log₂` of the product of odds ratios (`main.tex:508`). -/
theorem sum_logOdds_eq_logb_prod {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 < v i) (h1 : ∀ i ∈ s, v i < 1) :
    ∑ i ∈ s, logOdds (v i) = Real.logb 2 (∏ i ∈ s, (v i / (1 - v i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, Real.logb_one]
  | insert a t ha ih =>
    have ha0 : 0 < v a := h0 a (Finset.mem_insert_self a t)
    have ha1 : v a < 1 := h1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 < v i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, v i < 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hpa : v a / (1 - v a) ≠ 0 := ne_of_gt (div_pos ha0 (sub_pos.mpr ha1))
    have hpt : (∏ i ∈ t, v i / (1 - v i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
      exact ne_of_gt (div_pos (ht0 i hi) (sub_pos.mpr (ht1 i hi)))
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ih ht0 ht1, logOdds,
      Real.logb_mul hpa hpt]

/-! ### Bayesian Key Search Weighted Score (`Algorithm 3`, `main.tex:516`) -/

/-- Weighted squared-deviation score
`λ_k = ∑_{j=0}^{m-1} (m_{k_j} - μ_{k_j ⊕ k})² / σ_{k_j ⊕ k}²` in `BayesianKeySearch`
(`Algorithm 3`, Line 10, `main.tex:516`). -/
noncomputable def bayesianKeyScore {n m : ℕ} (cand : Fin m → BitString n)
    (obsMean : Fin m → ℝ) (mu sigma : BitString n → ℝ) (k : BitString n) : ℝ :=
  ∑ j : Fin m, (obsMean j - mu (cand j + k)) ^ 2 / (sigma (cand j + k)) ^ 2

/-- Every candidate subkey has nonnegative Bayesian key-search score `λ_k ≥ 0`. -/
theorem bayesianKeyScore_nonneg {n m : ℕ} (cand : Fin m → BitString n)
    (obsMean : Fin m → ℝ) (mu sigma : BitString n → ℝ) (k : BitString n) :
    0 ≤ bayesianKeyScore cand obsMean mu sigma k := by
  rw [bayesianKeyScore]
  exact Finset.sum_nonneg fun j _ => by positivity

/-- Under strictly positive standard deviations `σ_d > 0`, `λ_k = 0` holds iff the observed mean
responses match the shifted WKR profile `μ_{k_j ⊕ k}` at every candidate `j`. -/
theorem bayesianKeyScore_eq_zero_iff {n m : ℕ} (cand : Fin m → BitString n)
    (obsMean : Fin m → ℝ) (mu sigma : BitString n → ℝ)
    (hsigma : ∀ d : BitString n, 0 < sigma d) (k : BitString n) :
    bayesianKeyScore cand obsMean mu sigma k = 0 ↔
      ∀ j : Fin m, obsMean j = mu (cand j + k) := by
  rw [bayesianKeyScore, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    have hs : (sigma (cand j + k)) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hsigma _))
    rw [div_eq_zero_iff] at hj
    rcases hj with hnum | hden
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hnum)
    · exact (hs hden).elim
  · intro h j _
    rw [h j, sub_self, zero_pow (by decide), zero_div]

/-- **Exact global minimization at the true subkey (`main.tex:516, 547`)**:
when observed responses match the ideal WKR profile centered at `kTrue`, `kTrue` attains the
global minimum score `0` across all `2 ^ n` subkey candidates. -/
theorem bayesianKeyScore_minimized_at_trueKey {n m : ℕ} (cand : Fin m → BitString n)
    (obsMean : Fin m → ℝ) (mu sigma : BitString n → ℝ) (kTrue : BitString n)
    (hsigma : ∀ d : BitString n, 0 < sigma d)
    (hmatch : ∀ j : Fin m, obsMean j = mu (cand j + kTrue)) :
    bayesianKeyScore cand obsMean mu sigma kTrue = 0 ∧
      ∀ k : BitString n,
        bayesianKeyScore cand obsMean mu sigma kTrue ≤
          bayesianKeyScore cand obsMean mu sigma k := by
  have h0 : bayesianKeyScore cand obsMean mu sigma kTrue = 0 :=
    (bayesianKeyScore_eq_zero_iff cand obsMean mu sigma hsigma kTrue).mpr hmatch
  refine ⟨h0, fun k => ?_⟩
  rw [h0]
  exact bayesianKeyScore_nonneg cand obsMean mu sigma k

/-- **Unique identification of the true subkey**: if no wrong key `k ≠ kTrue` induces the exact
same shifted WKR profile across `cand`, then `kTrue` is the unique zero-score minimizer and
every wrong subkey has strictly positive score. -/
theorem bayesianKeyScore_unique_minimizer {n m : ℕ} (cand : Fin m → BitString n)
    (obsMean : Fin m → ℝ) (mu sigma : BitString n → ℝ) (kTrue : BitString n)
    (hsigma : ∀ d : BitString n, 0 < sigma d)
    (hmatch : ∀ j : Fin m, obsMean j = mu (cand j + kTrue))
    (hsep : ∀ k : BitString n, (∀ j : Fin m, mu (cand j + kTrue) = mu (cand j + k)) → k = kTrue)
    (k : BitString n) :
    (bayesianKeyScore cand obsMean mu sigma k = 0 ↔ k = kTrue) ∧
      (k ≠ kTrue → 0 < bayesianKeyScore cand obsMean mu sigma k) := by
  have hiff : bayesianKeyScore cand obsMean mu sigma k = 0 ↔ k = kTrue := by
    rw [bayesianKeyScore_eq_zero_iff cand obsMean mu sigma hsigma k]
    constructor
    · intro hk
      exact hsep k fun j => (hmatch j).symm.trans (hk j)
    · intro hk j
      rw [hk]
      exact hmatch j
  refine ⟨hiff, fun hne => ?_⟩
  exact lt_of_le_of_ne (bayesianKeyScore_nonneg cand obsMean mu sigma k)
    (Ne.symm (mt hiff.mp hne))

/-! ### Attack Data Complexity, Residual Key Space, and JWKR Reduction (`main.tex:566-666`) -/

/-- Number of chosen plaintexts in `m` ciphertext structures of `k`-multi-ciphertext pairs:
`2 * m * k` (`main.tex:531, 576, 653, 665`). -/
def chosenPlaintextCount (m k : ℕ) : ℕ :=
  2 * m * k

private theorem logb_two_lt_of_pow_lt {x : ℝ} (p q : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hpow : x ^ q < (2 : ℝ) ^ p) :
    Real.logb 2 x < (p : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [lt_div_iff₀ hqpos]
  have hlog : Real.logb 2 (x ^ q) < Real.logb 2 ((2 : ℝ) ^ p) :=
    Real.logb_lt_logb (by norm_num) (pow_pos hx q) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

private theorem lt_logb_two_of_pow_lt {x : ℝ} (p q : ℕ) (hq : 0 < q)
    (hpow : (2 : ℝ) ^ p < x ^ q) :
    (p : ℝ) / (q : ℝ) < Real.logb 2 x := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [div_lt_iff₀ hqpos]
  have hlog : Real.logb 2 ((2 : ℝ) ^ p) < Real.logb 2 (x ^ q) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  linarith

/-- **Simon32/64 14- and 15-round attack data complexity (`main.tex:159-160, 576, 588`)**:
with `m = 2 ^ 10` structures and `k = 28` pairs, the attack uses `57344` chosen plaintexts,
satisfying `15.80 < log₂(57344) < 15.81` (reported as `2 ^ 15.81`). -/
theorem simon_attack_data_complexity :
    chosenPlaintextCount (2 ^ 10) 28 = 57344 ∧
    (15.80 : ℝ) < Real.logb 2 (chosenPlaintextCount (2 ^ 10) 28 : ℝ) ∧
    Real.logb 2 (chosenPlaintextCount (2 ^ 10) 28 : ℝ) < (15.81 : ℝ) := by
  have hval : chosenPlaintextCount (2 ^ 10) 28 = 57344 := by
    rw [chosenPlaintextCount]
    norm_num
  have hdecomp : (57344 : ℝ) = (2 : ℝ) ^ 13 * 7 := by norm_num
  have hlog : Real.logb 2 (57344 : ℝ) = 13 + Real.logb 2 7 := by
    rw [hdecomp, Real.logb_mul (by positivity) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hlo7 : (14 : ℝ) / 5 < Real.logb 2 7 :=
    lt_logb_two_of_pow_lt 14 5 (by omega) (by norm_num)
  have hhi7 : Real.logb 2 7 < (73 : ℝ) / 26 :=
    logb_two_lt_of_pow_lt 73 26 (by norm_num) (by omega) (by norm_num)
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; norm_num; rw [hlog]; linarith
  · rw [hval]; norm_num; rw [hlog]; linarith

/-- **Simeck32/64 16- and 17-round attack data complexity (`main.tex:171, 173, 653, 665`)**:
with `m = 2 ^ 10` structures and `k = 36` pairs, the attack uses `73728` chosen plaintexts,
satisfying `16.166 < log₂(73728) < 16.171` (reported as `2 ^ 16.17`). -/
theorem simeck_attack_data_complexity :
    chosenPlaintextCount (2 ^ 10) 36 = 73728 ∧
    (16.166 : ℝ) < Real.logb 2 (chosenPlaintextCount (2 ^ 10) 36 : ℝ) ∧
    Real.logb 2 (chosenPlaintextCount (2 ^ 10) 36 : ℝ) < (16.171 : ℝ) := by
  have hval : chosenPlaintextCount (2 ^ 10) 36 = 73728 := by
    rw [chosenPlaintextCount]
    norm_num
  have hdecomp : (73728 : ℝ) = (2 : ℝ) ^ 13 * (3 : ℝ) ^ 2 := by norm_num
  have hlog : Real.logb 2 (73728 : ℝ) = 13 + 2 * Real.logb 2 3 := by
    rw [hdecomp, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hlo3 : (19 : ℝ) / 12 < Real.logb 2 3 :=
    lt_logb_two_of_pow_lt 19 12 (by omega) (by norm_num)
  have hhi3 : Real.logb 2 3 < (65 : ℝ) / 41 :=
    logb_two_lt_of_pow_lt 65 41 (by norm_num) (by omega) (by norm_num)
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]; norm_num; rw [hlog]; linarith
  · rw [hval]; norm_num; rw [hlog]; linarith

/-- **Full-space JWKR projected runtime (`main.tex:599`)**:
enumerating all `2 ^ 32` subkey pairs scales the 25-minute single-key WKR computation by
`2 ^ 16` to `25 * 2 ^ 16 = 1638400` minutes, satisfying `20.6 < log₂(1638400) < 20.67`
(reported as `2 ^ 20.6` minutes). -/
theorem jwkr_full_runtime_projection :
    Fintype.card (BitString 16 × BitString 16) = 2 ^ 32 ∧
    25 * 2 ^ 16 = 1638400 ∧
    (20.6 : ℝ) < Real.logb 2 (1638400 : ℝ) ∧
    Real.logb 2 (1638400 : ℝ) < (20.67 : ℝ) := by
  have hcard : Fintype.card (BitString 16 × BitString 16) = 2 ^ 32 := by
    rw [Fintype.card_prod, BitString.card]
    norm_num
  have hdecomp : (1638400 : ℝ) = (2 : ℝ) ^ 16 * (5 : ℝ) ^ 2 := by norm_num
  have hlog : Real.logb 2 (1638400 : ℝ) = 16 + 2 * Real.logb 2 5 := by
    rw [hdecomp, Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one]
    norm_num
  have hlo5 : (23 : ℝ) / 10 < Real.logb 2 5 :=
    lt_logb_two_of_pow_lt 23 10 (by omega) (by norm_num)
  have hhi5 : Real.logb 2 5 < (7 : ℝ) / 3 :=
    logb_two_lt_of_pow_lt 7 3 (by norm_num) (by omega) (by norm_num)
  refine ⟨hcard, by norm_num, ?_, ?_⟩
  · rw [hlog]; linarith
  · rw [hlog]; linarith

/-- The set of `K`-bit master keys agreeing with `vals` on a recovered subset `recovered` of
bit positions (`main.tex:576, 653, 665`). -/
def consistentKeys (K : ℕ) (recovered : Finset (Fin K)) (vals : Fin K → Bool) :
    Finset (BitString K) :=
  Finset.univ.filter fun key : BitString K => ∀ i ∈ recovered, key i = vals i

/-- **Exact residual brute-force key-space theorem (`main.tex:576, 653, 665`)**:
recovering `recovered.card` bits of a `K`-bit master key reduces the exhaustive search space
from `2 ^ K` to exactly `2 ^ (K - recovered.card)` candidate keys. -/
theorem card_consistentKeys (K : ℕ) (recovered : Finset (Fin K)) (vals : Fin K → Bool) :
    (consistentKeys K recovered vals).card = 2 ^ (K - recovered.card) := by
  classical
  let freeIdx : Finset (Fin K) := recoveredᶜ
  have hfree : freeIdx.card = K - recovered.card := by
    simp only [freeIdx, Finset.card_compl, Fintype.card_fin]
  have hbij :
      (consistentKeys K recovered vals).card = Fintype.card (freeIdx → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun key _ => fun i : freeIdx => key i.val) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ hEq
      simp only [consistentKeys, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
      funext i
      by_cases hi : i ∈ recovered
      · rw [hk₁ i hi, hk₂ i hi]
      · have hmem : i ∈ freeIdx := by simp only [freeIdx, Finset.mem_compl, hi, not_false_eq_true]
        exact congrFun hEq ⟨i, hmem⟩
    · intro f _
      let key : BitString K := fun i =>
        if h : i ∈ freeIdx then f ⟨i, h⟩ else vals i
      refine ⟨key, ?_, ?_⟩
      · simp only [consistentKeys, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        have hnot : i ∉ freeIdx := by simp only [freeIdx, Finset.mem_compl, not_not, hi]
        simp only [key, hnot, ↓reduceDIte]
      · funext ⟨i, hi⟩
        simp only [key, hi, ↓reduceDIte]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hfree]

/-- Sensitive bit positions `[5, 9, 10, 14, 15]` identified by KBST for `rk¹⁶` and `rk¹⁷` of
Simeck32/64 (`main.tex:643, 656`). -/
def simeckSensitiveBits5 : Finset (Fin 16) :=
  {⟨5, by omega⟩, ⟨9, by omega⟩, ⟨10, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩}

/-- Sensitive bit positions `[4, 5, 8, 9, 10, 13, 14, 15]` identified by KBST for `rk¹⁵` (and
`rk¹⁸`) of Simeck32/64 (`main.tex:604, 643`). -/
def simeckSensitiveBits8 : Finset (Fin 16) :=
  {⟨4, by omega⟩, ⟨5, by omega⟩, ⟨8, by omega⟩, ⟨9, by omega⟩,
   ⟨10, by omega⟩, ⟨13, by omega⟩, ⟨14, by omega⟩, ⟨15, by omega⟩}

/-- **Residual brute-force time complexities and JWKR table-size reductions
(`main.tex:159-173, 576, 604, 643, 653, 656, 665`)**:
- 14r/15r Simon32/64 recovers `32` key bits, leaving `2 ^ 32` candidates;
- 16r Simeck32/64 recovers `8 + 5 = 13` sensitive key bits, leaving `2 ^ 51` candidates;
- 17r Simeck32/64 recovers `5 + 5 = 10` sensitive key bits, leaving `2 ^ 54` candidates;
- Restricting JWKR to `simeckSensitiveBits5` (`5` bits) and `simeckSensitiveBits8` (`8` bits)
  reduces the `2 ^ 32` subkey-pair space to `2 ^ 10 = 1024` and `2 ^ 16 = 65536`, respectively. -/
theorem attack_keyspace_and_jwkr_reduction
    (vals : Fin 64 → Bool)
    (recSimon recSimeck16 recSimeck17 : Finset (Fin 64))
    (hSimon : recSimon.card = 32)
    (hSimeck16 : recSimeck16.card = simeckSensitiveBits8.card + simeckSensitiveBits5.card)
    (hSimeck17 : recSimeck17.card = simeckSensitiveBits5.card + simeckSensitiveBits5.card) :
    simeckSensitiveBits5.card = 5 ∧
    simeckSensitiveBits8.card = 8 ∧
    simeckSensitiveBits5 ⊆ simeckSensitiveBits8 ∧
    (consistentKeys 64 recSimon vals).card = 2 ^ 32 ∧
    (consistentKeys 64 recSimeck16 vals).card = 2 ^ 51 ∧
    (consistentKeys 64 recSimeck17 vals).card = 2 ^ 54 ∧
    Fintype.card ((simeckSensitiveBits5 → Bool) × (simeckSensitiveBits5 → Bool)) = 2 ^ 10 ∧
    Fintype.card ((simeckSensitiveBits8 → Bool) × (simeckSensitiveBits8 → Bool)) = 2 ^ 16 := by
  have h5 : simeckSensitiveBits5.card = 5 := by decide
  have h8 : simeckSensitiveBits8.card = 8 := by decide
  have hsub : simeckSensitiveBits5 ⊆ simeckSensitiveBits8 := by decide
  have hcSimon : (consistentKeys 64 recSimon vals).card = 2 ^ 32 := by
    rw [card_consistentKeys, hSimon]
  have hcSimeck16 : (consistentKeys 64 recSimeck16 vals).card = 2 ^ 51 := by
    rw [card_consistentKeys, hSimeck16, h8, h5]
  have hcSimeck17 : (consistentKeys 64 recSimeck17 vals).card = 2 ^ 54 := by
    rw [card_consistentKeys, hSimeck17, h5]
  have hjwkr5 :
      Fintype.card ((simeckSensitiveBits5 → Bool) × (simeckSensitiveBits5 → Bool)) = 2 ^ 10 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h5]
    norm_num
  have hjwkr8 :
      Fintype.card ((simeckSensitiveBits8 → Bool) × (simeckSensitiveBits8 → Bool)) = 2 ^ 16 := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h8]
    norm_num
  exact ⟨h5, h8, hsub, hcSimon, hcSimeck16, hcSimeck17, hjwkr5, hjwkr8⟩

/-! ### Unconditional Non-Degenerate Joint Witnesses (`docs/CHECKLIST.md`) -/

/-- Unconditional non-degenerate `n = 16` witness simultaneously inhabiting `IsHalfRXDiff`
(`[15, 0x3]` from Table IV), deterministic 1-round Simon32/64 propagation, and `2`-multi-ciphertext
`IsMultiCiphertextFormat` on `formatD2` (`main.tex:229, 264, 306`). -/
theorem nonvacuity_halfRX_and_multiCiphertext :
    let dR : BitString 16 := ofNatBitString 16 0x3
    let p₁ : BitString 16 × BitString 16 := (ofNatBitString 16 0x1234, ofNatBitString 16 0x5678)
    let p₁' : BitString 16 × BitString 16 := (rotl 15 p₁.1, rotl 15 p₁.2 + dR)
    let k : BitString 16 := ofNatBitString 16 0x9abc
    let k' : BitString 16 := ofNatBitString 16 0xdef0
    let c₁ := feistelEncryptRoundEquiv simonF k p₁
    let c₁' := feistelEncryptRoundEquiv simonF k' p₁'
    let rel : BitString 16 → BitString 16 → Prop := fun a b => a + b = rxDiff 15 c₁.2 c₁'.2
    IsHalfRXDiff 16 15 0 dR ∧
    rxDiff 15 c₁.1 c₁'.1 = dR + rxDiff 15 k k' ∧
    rxDiff 15 c₁.2 c₁'.2 = 0 ∧
    IsMultiCiphertextFormat rel 2
      (multiPairFormat (fun _ : Fin 2 => formatD2 15 c₁ c₁')) := by
  intro dR p₁ p₁' k k' c₁ c₁' rel
  have hmem := table4_simon_candidates_and_duality.1
  have hhalf : IsHalfRXDiff 16 15 0 dR := (mem_halfRXDiffWeightSet_iff.mp hmem).1
  have hL : rxDiff 15 p₁.1 p₁'.1 = 0 := by
    rw [rxDiff_eq_rotl_add]
    exact BitString.add_self (rotl 15 p₁.1)
  have hR : rxDiff 15 p₁.2 p₁'.2 = dR := by
    rw [rxDiff_eq_rotl_add]
    exact BitString.add_cancel_left (rotl 15 p₁.2) dR
  have hprop := feistelEncryptRoundEquiv_rxDiff_of_halfRX 15 1 8 2 k k' hL dR hR
  have hF : (simonF : BitString 16 → BitString 16) = simonLikeF 1 8 2 := funext simonF_eq
  rw [← hF] at hprop
  refine ⟨hhalf, hprop.1, hprop.2, ?_⟩
  refine isMultiCiphertextFormat_multiPairFormat
    (s₁ := ⟨1, by omega⟩) (s₂ := ⟨3, by omega⟩) (by decide) _ fun _ => ?_
  simp only [rel, formatD2_one, formatD2_three]
  exact (rxDiff_eq_rotl_add 15 c₁.2 c₁'.2).symm

/-- Unconditional non-degenerate `n = 16` witness for `bayesianKeyScore_unique_minimizer`:
on a 2-candidate WKR profile peaking at zero key-difference (`0.61` vs `0.39`, matching
`main.tex:575`), the nonzero target subkey `0x1234` uniquely achieves score `0` while wrong key
`0x5678` has strictly positive score. -/
theorem nonvacuity_bayesianKeyScore_unique :
    let kTrue : BitString 16 := ofNatBitString 16 0x1234
    let kWrong : BitString 16 := ofNatBitString 16 0x5678
    let cand : Fin 2 → BitString 16 :=
      fun j => if j.val = 0 then kTrue else ofNatBitString 16 0x0001
    let mu : BitString 16 → ℝ := fun d => if d = 0 then 0.61 else 0.39
    let sigma : BitString 16 → ℝ := fun _ => 0.05
    let obsMean : Fin 2 → ℝ := fun j => mu (cand j + kTrue)
    kWrong ≠ kTrue ∧
    bayesianKeyScore cand obsMean mu sigma kTrue = 0 ∧
    0 < bayesianKeyScore cand obsMean mu sigma kWrong := by
  intro kTrue kWrong cand mu sigma obsMean
  have hne : kWrong ≠ kTrue := by
    intro h
    have hv := congrArg BitString.equivBitVec h
    simp only [kWrong, kTrue, equivBitVec_ofNatBitString] at hv
    revert hv
    decide
  have hsigma : ∀ d : BitString 16, 0 < sigma d := fun _ => by norm_num [sigma]
  have hsep : ∀ k : BitString 16,
      (∀ j : Fin 2, mu (cand j + kTrue) = mu (cand j + k)) → k = kTrue := by
    intro k hk
    have h0 := hk ⟨0, by omega⟩
    simp only [cand, ↓reduceIte, BitString.add_self, mu] at h0
    by_contra hkn
    have hnz : kTrue + k ≠ 0 := by
      intro hz
      apply hkn
      have := congrArg (kTrue + ·) hz
      simpa only [BitString.add_cancel_left, add_zero] using this
    simp only [hnz, ↓reduceIte] at h0
    norm_num at h0
  have hTrue := bayesianKeyScore_unique_minimizer cand obsMean mu sigma kTrue
    hsigma (fun _ => rfl) hsep kTrue
  have hWrong := bayesianKeyScore_unique_minimizer cand obsMean mu sigma kTrue
    hsigma (fun _ => rfl) hsep kWrong
  exact ⟨hne, hTrue.1.mpr rfl, hWrong.2 hne⟩

end Papers.arxiv_2511_06336
