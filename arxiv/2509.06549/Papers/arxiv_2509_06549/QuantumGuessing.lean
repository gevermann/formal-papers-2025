module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Glaser, Alexander May, Julian
   Nowakowski, "Super-Quadratic Quantum Speed-ups and Guessing Many Likely Keys",
   arXiv:2509.06549, https://arxiv.org/abs/2509.06549. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Search
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Event
public import Papers.arxiv_2509_06549.ClassicalGuessing
public import Papers.arxiv_2509_06549.Entropy
public import Papers.arxiv_2509_06549.ExactGrover
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Single-Key and Multi-Key Guessing

Formalization of Section 4 of Glaser, May, and Nowakowski, *Super-Quadratic Quantum Speed-ups
and Guessing Many Likely Keys* (`arXiv:2509.06549`), covering:

* Quantum single-key guessing complexity `T_Q(D) = ∑_i √i p_i` and the Cauchy–Schwarz quadratic
  speed-up baseline `T_Q(D) ≤ √T_C(D)` (`s ≥ 2`).
* Theorem 4.2 (`theo:quantumArikan`): tight Rényi-entropy bounds on Montanaro's runtime
  `2^{H_{2/3}(D)/2} / √(1 + log₂|K|) ≤ T_Q(D) ≤ 2^{H_{2/3}(D)/2}`.
* Theorem 4.3 (`theo:speedup`): quantum speed-up lower bound
  `s ≥ 2 (H_{1/2}(D) - log₂(1 + log₂|K|)) / H_{2/3}(D)`, product-distribution form
  `s ≥ 2 (H_{1/2}(χ) / H_{2/3}(χ)) (1 - O(log n / n))`, and strict asymptotic super-quadratic
  speed-up for every non-uniform finite-support distribution `χ`.
* Algorithm 4 (`QuantumMultiKeyGuess`, `alg:qGuess`), implemented via Exact Grover search on
  doubling key-enumeration prefixes `t = 2, 4, …, 2^{α_max}`, and Theorem 4.4 (`theo:qConst`):
  high-probability amortized quantum cost `O(2^{H(χ)n/2})` for `c < 1/2` and
  `O(2^{H(χ)n/2 + O(√n)})` for `1/2 ≤ c < 1`.
-/

public section

namespace Papers.arxiv_2509_06549

open Finset Real Cslib.Quantum

variable {κ α : Type*}

/-! ### Quantum single-key complexity, Cauchy–Schwarz, and Theorem 4.2 -/

/-- Quantum single-key guessing complexity `T_Q(D) = T_QKG(D) = ∑_{i=1}^{|K|} √i · p_i`
(up to universal constant factors, the optimal expected quantum query complexity of
Theorem 4.1). -/
noncomputable def quantumExpectedTime [Finite κ] (p : PMF κ) : ℝ :=
  guessingMoment p (1 / 2)

/-- Coordinate sum formula for `quantumExpectedTime p` matching Theorem 4.1 (`∑_i √i p_i`). -/
theorem quantumExpectedTime_eq_sum [Finite κ] {p : PMF κ} (e : KeyEnum p) :
    quantumExpectedTime p =
      ∑ i : Fin (supportCard p), Real.sqrt (i.val + 1 : ℕ) * e.prob i := by
  rw [quantumExpectedTime, guessingMoment_eq_sum e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.sqrt_eq_rpow]

/-- `T_Q(D) ≥ 1` for every finite-support distribution `D`. -/
theorem quantumExpectedTime_ge_one [Finite κ] (p : PMF κ) :
    1 ≤ quantumExpectedTime p :=
  guessingMoment_ge_one p (by norm_num)

/-- `T_Q(D) > 1` whenever `|supp(D)| > 1`. -/
theorem one_lt_quantumExpectedTime [Finite κ] {p : PMF κ} (hcard : 1 < supportCard p) :
    1 < quantumExpectedTime p :=
  one_lt_guessingMoment hcard (by norm_num)

/-- Quantum speed-up exponent `s(D) = log₂(T_C(D)) / log₂(T_Q(D))` (`main.tex:924`). -/
noncomputable def quantumSpeedup [Finite κ] (p : PMF κ) : ℝ :=
  Real.logb 2 (classicalExpectedTime p) / Real.logb 2 (quantumExpectedTime p)

/-- Cauchy–Schwarz inequality (`main.tex:888-891`): for every finite-support distribution `D`,
`T_Q(D) = ∑_i √i p_i ≤ √(∑_i i p_i) = √(T_C(D))`. -/
theorem quantumExpectedTime_le_sqrt_classicalExpectedTime [Finite κ] (p : PMF κ) :
    quantumExpectedTime p ≤ Real.sqrt (classicalExpectedTime p) := by
  obtain ⟨e⟩ := exists_keyEnum p
  rw [quantumExpectedTime_eq_sum e, classicalExpectedTime_eq_guessingMoment,
    guessingMoment_eq_sum e]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (supportCard p)))
    (fun i => Real.sqrt (i.val + 1 : ℕ) * Real.sqrt (e.prob i))
    (fun i => Real.sqrt (e.prob i))
  have hlhs : ∑ i : Fin (supportCard p),
      (Real.sqrt (i.val + 1 : ℕ) * Real.sqrt (e.prob i)) * Real.sqrt (e.prob i) =
      ∑ i : Fin (supportCard p), Real.sqrt (i.val + 1 : ℕ) * e.prob i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Real.mul_self_sqrt (e.prob_pos i).le]
  have hrhs1 : ∑ i : Fin (supportCard p),
      (Real.sqrt (i.val + 1 : ℕ) * Real.sqrt (e.prob i)) ^ 2 =
      ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ (1 : ℝ) * e.prob i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (e.prob_pos i).le, Real.rpow_one]
  have hrhs2 : ∑ i : Fin (supportCard p), Real.sqrt (e.prob i) ^ 2 = 1 := by
    calc ∑ i : Fin (supportCard p), Real.sqrt (e.prob i) ^ 2
        = ∑ i : Fin (supportCard p), e.prob i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (e.prob_pos i).le
      _ = 1 := e.sum_prob
  rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
  have hnn : 0 ≤ ∑ i : Fin (supportCard p), ((i.val + 1 : ℕ) : ℝ) ^ (1 : ℝ) * e.prob i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (e.prob_pos i).le
  exact (Real.le_sqrt_of_sq_le hcs)

/-- Baseline quadratic speed-up (`main.tex:892`): whenever `|supp(D)| > 1`, `s(D) ≥ 2`. -/
theorem two_le_quantumSpeedup [Finite κ] {p : PMF κ} (hcard : 1 < supportCard p) :
    2 ≤ quantumSpeedup p := by
  have hQ_gt : 1 < quantumExpectedTime p := one_lt_quantumExpectedTime hcard
  have hC_ge : 1 ≤ classicalExpectedTime p := one_le_classicalExpectedTime p
  have hlogQ_pos : 0 < Real.logb 2 (quantumExpectedTime p) :=
    Real.logb_pos (by norm_num) hQ_gt
  have hcs := quantumExpectedTime_le_sqrt_classicalExpectedTime p
  have hlog_le : Real.logb 2 (quantumExpectedTime p) ≤
      Real.logb 2 (classicalExpectedTime p) / 2 := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hcs
    rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at h1
    linarith
  rw [quantumSpeedup, le_div_iff₀ hlogQ_pos]
  linarith

/-- **Theorem 4.2 (Montanaro Runtime)** (`main.tex:895-906`, `theo:quantumArikan`):
for every finite-support distribution `D` with support size `|K|`,
`2^{H_{2/3}(D) / 2} / √(1 + log₂ |K|) ≤ T_Q(D) ≤ 2^{H_{2/3}(D) / 2}`. -/
theorem montanaro_runtime_bounds [Finite κ] (p : PMF κ) :
    (2 : ℝ) ^ (renyiEntropy (2 / 3) p / 2) / Real.sqrt (1 + Real.logb 2 (supportCard p)) ≤
        quantumExpectedTime p ∧
      quantumExpectedTime p ≤ (2 : ℝ) ^ (renyiEntropy (2 / 3) p / 2) := by
  have h := arikan_inequality p (by norm_num : (0 : ℝ) < 1 / 2)
  have h23 : (1 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
  have hmul : (1 / 2 : ℝ) * renyiEntropy (2 / 3) p = renyiEntropy (2 / 3) p / 2 := by ring
  rw [h23, hmul, ← Real.sqrt_eq_rpow] at h
  exact h

/-! ### Theorem 4.3 (Quantum Speed-up) -/

/-- **Theorem 4.3, General Distribution** (`main.tex:908-915`, `theo:speedup`):
for every finite-support distribution `D` with `|supp(D)| > 1`, Montanaro's algorithm achieves
quantum speed-up `s ≥ 2 · (H_{1/2}(D) - log₂(1 + log₂|K|)) / H_{2/3}(D)`. -/
theorem quantum_speedup_lower_bound [Finite κ] {p : PMF κ} (hcard : 1 < supportCard p) :
    2 * (renyiEntropy (1 / 2) p - Real.logb 2 (1 + Real.logb 2 (supportCard p))) /
        renyiEntropy (2 / 3) p ≤
      quantumSpeedup p := by
  have hQ_gt : 1 < quantumExpectedTime p := one_lt_quantumExpectedTime hcard
  have hC_ge : 1 ≤ classicalExpectedTime p := one_le_classicalExpectedTime p
  have hlogQ_pos : 0 < Real.logb 2 (quantumExpectedTime p) :=
    Real.logb_pos (by norm_num) hQ_gt
  have hlogC_nn : 0 ≤ Real.logb 2 (classicalExpectedTime p) :=
    Real.logb_nonneg (by norm_num) hC_ge
  have hH23_pos : 0 < renyiEntropy (2 / 3) p :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hQ_ub : Real.logb 2 (quantumExpectedTime p) ≤ renyiEntropy (2 / 3) p / 2 := by
    have h := (montanaro_runtime_bounds p).2
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) h
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  have hdenom_pos : 0 < 1 + Real.logb 2 (supportCard p) := by
    have : 0 ≤ Real.logb 2 (supportCard p) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_supportCard p)
    linarith
  have hC_lb : renyiEntropy (1 / 2) p - Real.logb 2 (1 + Real.logb 2 (supportCard p)) ≤
      Real.logb 2 (classicalExpectedTime p) := by
    have h := (arikan_classical_runtime p).1
    have hdiv_pos : 0 < (2 : ℝ) ^ renyiEntropy (1 / 2) p / (1 + Real.logb 2 (supportCard p)) :=
      div_pos (by positivity) hdenom_pos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hdiv_pos h
    rw [Real.logb_div (by positivity) hdenom_pos.ne',
      Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    exact hlog
  set num := renyiEntropy (1 / 2) p - Real.logb 2 (1 + Real.logb 2 (supportCard p))
  by_cases hnum : num ≤ 0
  · have hlhs_le : 2 * num / renyiEntropy (2 / 3) p ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hH23_pos.le
    exact hlhs_le.trans (div_nonneg hlogC_nn hlogQ_pos.le)
  · push Not at hnum
    have hstep1 : 2 * num / renyiEntropy (2 / 3) p = num / (renyiEntropy (2 / 3) p / 2) := by
      field_simp
    rw [hstep1, quantumSpeedup]
    calc num / (renyiEntropy (2 / 3) p / 2)
        ≤ num / Real.logb 2 (quantumExpectedTime p) :=
          div_le_div_of_nonneg_left hnum.le hlogQ_pos hQ_ub
      _ ≤ Real.logb 2 (classicalExpectedTime p) / Real.logb 2 (quantumExpectedTime p) :=
          div_le_div_of_nonneg_right hC_lb hlogQ_pos.le

/-- **Theorem 4.3, Product Distributions** (`main.tex:916-920`, `theo:speedup`):
for a product distribution `D = χ^n` with `1 < |supp(χ)|`, there exists `C > 0` depending only on
`χ` such that for all `n ≥ 2`,
`s(χ^n) ≥ 2 (H_{1/2}(χ) / H_{2/3}(χ)) (1 - C · log₂ n / n)`. -/
theorem quantum_speedup_product_lower_bound [Finite α] {χ : PMF α}
    (hcard : 1 < supportCard χ) :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      2 * (renyiEntropy (1 / 2) χ / renyiEntropy (2 / 3) χ) * (1 - C * (Real.logb 2 n / n)) ≤
        quantumSpeedup (Cslib.Probability.PMF.iid χ n) := by
  have hH12_pos : 0 < renyiEntropy (1 / 2) χ :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hH23_pos : 0 < renyiEntropy (2 / 3) χ :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hlogK_nn : 0 ≤ Real.logb 2 (supportCard χ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast one_le_supportCard χ)
  set A : ℝ := Real.logb 2 (1 + Real.logb 2 (supportCard χ)) + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ Real.logb 2 (1 + Real.logb 2 (supportCard χ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  refine ⟨A / renyiEntropy (1 / 2) χ, div_pos hA_pos hH12_pos, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcard_n : 1 < supportCard (Cslib.Probability.PMF.iid χ n) := by
    rw [supportCard_iid]
    exact one_lt_pow₀ hcard (by omega)
  have hlb := quantum_speedup_lower_bound hcard_n
  rw [renyiEntropy_iid, renyiEntropy_iid, supportCard_iid, Nat.cast_pow, Real.logb_pow] at hlb
  have hlogn_ge : 1 ≤ Real.logb 2 n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
    rwa [Real.logb_self_eq_one (by norm_num)] at h1
  have hinner_le : 1 + (n : ℝ) * Real.logb 2 (supportCard χ) ≤
      (1 + Real.logb 2 (supportCard χ)) * n := by
    have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hlog_bound : Real.logb 2 (1 + (n : ℝ) * Real.logb 2 (supportCard χ)) ≤
      A * Real.logb 2 n := by
    have hpos1 : 0 < 1 + (n : ℝ) * Real.logb 2 (supportCard χ) := by positivity
    calc Real.logb 2 (1 + (n : ℝ) * Real.logb 2 (supportCard χ))
        ≤ Real.logb 2 ((1 + Real.logb 2 (supportCard χ)) * n) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1 hinner_le
      _ = Real.logb 2 (1 + Real.logb 2 (supportCard χ)) + Real.logb 2 n :=
          Real.logb_mul (by linarith) hn_pos.ne'
      _ ≤ Real.logb 2 (1 + Real.logb 2 (supportCard χ)) * Real.logb 2 n + Real.logb 2 n := by
          have hnn : 0 ≤ Real.logb 2 (1 + Real.logb 2 (supportCard χ)) :=
            Real.logb_nonneg (by norm_num) (by linarith)
          nlinarith
      _ = A * Real.logb 2 n := by simp only [A]; ring
  refine le_trans ?_ hlb
  have hrew : 2 * (renyiEntropy (1 / 2) χ / renyiEntropy (2 / 3) χ) *
        (1 - A / renyiEntropy (1 / 2) χ * (Real.logb 2 n / n)) =
      2 * ((n : ℝ) * renyiEntropy (1 / 2) χ - A * Real.logb 2 n) /
        ((n : ℝ) * renyiEntropy (2 / 3) χ) := by
    have h1 : renyiEntropy (1 / 2) χ ≠ 0 := hH12_pos.ne'
    have h2 : renyiEntropy (2 / 3) χ ≠ 0 := hH23_pos.ne'
    have h3 : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  rw [hrew]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith

/-- Asymptotic super-quadratic speed-up corollary (`main.tex:933-935`): for every non-uniform
finite-support distribution `χ`, there exist `η > 0` and `N₀` such that `s(χ^n) ≥ 2 + η` for all
`n ≥ N₀`. -/
theorem quantum_speedup_superquadratic_eventually [Finite α] {χ : PMF α}
    (hnu : ¬ IsUniformOnSupport χ) :
    ∃ η > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
      2 + η ≤ quantumSpeedup (Cslib.Probability.PMF.iid χ n) := by
  have hcard : 1 < supportCard χ := by
    rw [one_lt_supportCard_iff]
    rw [isUniformOnSupport_iff_toReal] at hnu
    push Not at hnu
    obtain ⟨x, hx, y, hy, hne⟩ := hnu
    exact ⟨x, hx, y, hy, fun hxy => hne (by rw [hxy])⟩
  have hH23_pos : 0 < renyiEntropy (2 / 3) χ :=
    renyiEntropy_pos_of_one_lt_supportCard hcard (by norm_num)
  have hlt := (shannon_lt_renyi_two_thirds_lt_half_lt_log_card hnu).2.1
  set r : ℝ := 2 * (renyiEntropy (1 / 2) χ / renyiEntropy (2 / 3) χ)
  have hr_gt : 2 < r := by
    have : 1 < renyiEntropy (1 / 2) χ / renyiEntropy (2 / 3) χ :=
      (one_lt_div hH23_pos).mpr hlt
    simp only [r]; linarith
  obtain ⟨C, hC_pos, hprod⟩ := quantum_speedup_product_lower_bound hcard
  set η : ℝ := (r - 2) / 2
  have hη_pos : 0 < η := by simp only [η]; linarith
  set ε : ℝ := η / r
  have hε_pos : 0 < ε := div_pos hη_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N₀ : ℕ := max 2 (Nat.ceil ((2 * C / (Real.log 2 * ε)) ^ 2))
  refine ⟨η, hη_pos, N₀, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left 2 _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlogn_le : Real.logb 2 n ≤ (2 / Real.log 2) * √(n : ℝ) := by
    rw [Real.logb]
    have hln_sq : Real.log √(n : ℝ) ≤ √(n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqn_pos]
    have hln : Real.log (n : ℝ) = 2 * Real.log √(n : ℝ) := by
      have : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      conv_lhs => rw [this]
      rw [Real.log_pow]
      norm_num
    rw [hln]
    have : 2 * Real.log √(n : ℝ) / Real.log 2 = (2 / Real.log 2) * Real.log √(n : ℝ) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hln_sq (by positivity)
  have hsqn_ge : 2 * C / (Real.log 2 * ε) ≤ √(n : ℝ) := by
    have h1 : (2 * C / (Real.log 2 * ε)) ^ 2 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
    exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt h1)
  have hC_term : C * (Real.logb 2 n / n) ≤ ε := by
    have h1 : Real.logb 2 n / n ≤ (2 / Real.log 2) / √(n : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hlogn_le hn_pos.le
      refine hdiv.trans_eq ?_
      have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hn_pos.le).symm
      calc (2 / Real.log 2) * √(n : ℝ) / (n : ℝ)
          = (2 / Real.log 2) * √(n : ℝ) / (√(n : ℝ) * √(n : ℝ)) := by rw [← hsq]
        _ = (2 / Real.log 2) / √(n : ℝ) := by field_simp
    have h2 : C * ((2 / Real.log 2) / √(n : ℝ)) ≤ ε := by
      have hmul := (div_le_iff₀ (mul_pos hlog2_pos hε_pos)).mp hsqn_ge
      have hrew : C * ((2 / Real.log 2) / √(n : ℝ)) = (2 * C) / (Real.log 2 * √(n : ℝ)) := by ring
      rw [hrew, div_le_iff₀ (mul_pos hlog2_pos hsqn_pos)]
      linarith
    exact (mul_le_mul_of_nonneg_left h1 hC_pos.le).trans h2
  have hmain := hprod hn2
  have hstep : 2 + η ≤ r * (1 - C * (Real.logb 2 n / n)) := by
    have h1 : r * (1 - ε) = 2 + η := by
      simp only [ε, η]
      have hrne : r ≠ 0 := by linarith
      field_simp; ring
    have h2 : r * (1 - ε) ≤ r * (1 - C * (Real.logb 2 n / n)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact hstep.trans hmain

/-! ### Algorithm 4 (`QuantumMultiKeyGuess`) and Theorem 4.4 (`theo:qConst`) -/

/-- Prefix oracle `1_{k_j}(GetKey_D(·))` restricted to the first `min t |K|` keys. -/
noncomputable def quantumPrefixOracle [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : Fin (min t (supportCard p)) → Bool :=
  fun i => oracle (e.toEquiv ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).1

/-- Exact Grover quantum state prepared in one inner-loop call of Algorithm 4 (`alg:qGuess`,
`main.tex:957-960`) on the `min t |K|` most likely keys. -/
noncomputable def quantumPrefixState [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : State (min t (supportCard p)) Unit :=
  exactGroverState (min t (supportCard p)) (quantumPrefixOracle e oracle t)

/-- On any key `k` belonging to the `t` most likely keys `topKeys e t`, measuring
`quantumPrefixState e (keyOracle k) t` yields `k`'s prefix index with probability **1**. -/
theorem quantumPrefixState_correct [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) {t : ℕ}
    (hlt : (e.toEquiv.symm ⟨k, hk⟩).val < t) :
    regProb (quantumPrefixState e (keyOracle k) t)
      ⟨(e.toEquiv.symm ⟨k, hk⟩).val, lt_min hlt (e.toEquiv.symm ⟨k, hk⟩).isLt⟩ = 1 := by
  let z : Fin (min t (supportCard p)) :=
    ⟨(e.toEquiv.symm ⟨k, hk⟩).val, lt_min hlt (e.toEquiv.symm ⟨k, hk⟩).isLt⟩
  have horacle : quantumPrefixOracle e (keyOracle k) t = marked z := by
    funext i
    simp only [quantumPrefixOracle, marked]
    rw [Bool.eq_iff_iff, keyOracle_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      have hsub : e.toEquiv ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ = ⟨k, hk⟩ :=
        Subtype.ext h
      have hidx := congrArg e.toEquiv.symm hsub
      simp only [Equiv.symm_apply_apply] at hidx
      have hval : i.val = (e.toEquiv.symm ⟨k, hk⟩).val := congrArg Fin.val hidx
      exact Fin.ext hval
    · intro hi
      have hval : i.val = (e.toEquiv.symm ⟨k, hk⟩).val := congrArg Fin.val hi
      have hfin : (⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ : Fin (supportCard p)) =
          e.toEquiv.symm ⟨k, hk⟩ := Fin.ext hval
      rw [hfin, Equiv.apply_symm_apply]
  unfold quantumPrefixState
  rw [horacle]
  exact exactGrover_correct_pos (lt_of_le_of_lt (Nat.zero_le _) z.isLt) z

/-- Deterministic output of one Exact Grover inner call (`main.tex:957-961`): measures the
probability-`1` outcome of `quantumPrefixState` and verifies it via one classical oracle query. -/
noncomputable def quantumPrefixGuess [Finite κ] {p : PMF κ} (e : KeyEnum p) (oracle : κ → Bool)
    (t : ℕ) : Option κ :=
  ((List.finRange (min t (supportCard p))).find? fun i =>
      decide (regProb (quantumPrefixState e oracle t) i = 1) &&
      quantumPrefixOracle e oracle t i).map fun i =>
    (e.toEquiv ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩).1

/-- Exact equivalence between one Exact Grover prefix call and membership in `topKeys e t`. -/
theorem quantumPrefixGuess_eq_some_iff [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) (t : ℕ) :
    quantumPrefixGuess e (keyOracle k) t = some k ↔ k ∈ topKeys e t := by
  rw [mem_topKeys_iff]
  unfold quantumPrefixGuess
  let idx : Fin (supportCard p) := e.toEquiv.symm ⟨k, hk⟩
  by_cases hlt : idx.val < t
  · let z : Fin (min t (supportCard p)) := ⟨idx.val, lt_min hlt idx.isLt⟩
    have hprob := quantumPrefixState_correct e hk hlt
    have hfind : (List.finRange (min t (supportCard p))).find? (fun i =>
        decide (regProb (quantumPrefixState e (keyOracle k) t) i = 1) &&
        quantumPrefixOracle e (keyOracle k) t i) = some z := by
      refine finRange_find?_eq_some_of_unique ?_ fun i hi => ?_
      · simp only [Bool.and_eq_true, decide_eq_true_eq, quantumPrefixOracle, keyOracle_eq_true]
        refine ⟨hprob, ?_⟩
        have hfin : (⟨z.val, lt_of_lt_of_le z.isLt (min_le_right _ _)⟩ : Fin (supportCard p)) =
            idx := rfl
        rw [hfin]
        simp [idx]
      · simp only [Bool.and_eq_true, decide_eq_true_eq, quantumPrefixOracle,
          keyOracle_eq_true] at hi
        have hsub : e.toEquiv ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ = ⟨k, hk⟩ :=
          Subtype.ext hi.2
        have hidx := congrArg e.toEquiv.symm hsub
        simp only [Equiv.symm_apply_apply] at hidx
        have hval : i.val = idx.val := congrArg Fin.val hidx
        exact Fin.ext hval
    simp only [hfind, Option.map_some, Option.some.injEq]
    have hz : (e.toEquiv ⟨z.val, lt_of_lt_of_le z.isLt (min_le_right _ _)⟩).1 = k := by
      have hfin : (⟨z.val, lt_of_lt_of_le z.isLt (min_le_right _ _)⟩ : Fin (supportCard p)) =
          idx := rfl
      rw [hfin]
      simp [idx]
    exact ⟨fun _ => ⟨hk, hlt⟩, fun _ => hz⟩
  · have hnone : (List.finRange (min t (supportCard p))).find? (fun i =>
        decide (regProb (quantumPrefixState e (keyOracle k) t) i = 1) &&
        quantumPrefixOracle e (keyOracle k) t i) = none := by
      refine finRange_find?_eq_none_of_all_false fun i => ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, quantumPrefixOracle,
        keyOracle_eq_false]
      right
      intro heq
      have hsub : e.toEquiv ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩ = ⟨k, hk⟩ :=
        Subtype.ext heq
      have hidx := congrArg e.toEquiv.symm hsub
      simp only [Equiv.symm_apply_apply] at hidx
      have hval : i.val = idx.val := congrArg Fin.val hidx
      exact hlt (hval ▸ lt_of_lt_of_le i.isLt (min_le_left _ _))
    simp only [hnone, Option.map_none, reduceCtorEq, false_iff, not_exists]
    intro _
    exact hlt

/-- `quantumPrefixGuess` returns `some _` iff `k ∈ topKeys e t`. -/
theorem quantumPrefixGuess_isSome_iff [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {k : κ} (hk : k ∈ p.support) (t : ℕ) :
    (quantumPrefixGuess e (keyOracle k) t).isSome = true ↔ k ∈ topKeys e t := by
  rw [← quantumPrefixGuess_eq_some_iff e hk t]
  constructor
  · intro h
    cases hval : quantumPrefixGuess e (keyOracle k) t with
    | none => simp [hval] at h
    | some x =>
      unfold quantumPrefixGuess at hval
      cases hf : (List.finRange (min t (supportCard p))).find? (fun i =>
          decide (regProb (quantumPrefixState e (keyOracle k) t) i = 1) &&
          quantumPrefixOracle e (keyOracle k) t i) with
      | none => simp [hf] at hval
      | some i =>
        have hi := List.find?_some hf
        simp only [Bool.and_eq_true, quantumPrefixOracle, keyOracle_eq_true,
          decide_eq_true_eq] at hi
        simp only [hf, Option.map_some, Option.some.injEq] at hval
        rw [← hval, hi.2]
  · intro h; simp [h]

/-- Stopping round `α_max ≥ 1` of Algorithm 4 (`QuantumMultiKeyGuess`, `alg:qGuess`,
`main.tex:942-972`). -/
noncomputable def quantumMultiKeyGuessRounds [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℕ :=
  let maxR := max 1 (Nat.clog 2 (supportCard p))
  match (List.range' 1 maxR).find? fun α =>
      decide (c * m ≤ ((Finset.univ.filter fun j : Fin m =>
        (quantumPrefixGuess e (oracles j) (2 ^ α)).isSome = true).card : ℝ)) with
  | some α => α
  | none => maxR

/-- Algorithm 4 (`QuantumMultiKeyGuess`, `alg:qGuess`, `main.tex:942-972`): runs Exact Grover on
doubling prefix sizes `t = 2, 4, …, 2^{α_max}` until at least `c * m` keys are found. -/
noncomputable def quantumMultiKeyGuess [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : Fin m → Option κ :=
  fun j => quantumPrefixGuess e (oracles j) (2 ^ quantumMultiKeyGuessRounds e oracles c)

/-- Total quantum oracle queries made by Algorithm 4 (`QuantumMultiKeyGuess`) across rounds
`α = 1, …, α_max` and all `m` keys. -/
noncomputable def quantumMultiKeyGuessQueries [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℕ :=
  ∑ α ∈ Finset.Icc 1 (quantumMultiKeyGuessRounds e oracles c),
    m * exactGroverQueries (min (2 ^ α) (supportCard p))

/-- Amortized quantum query cost per key `T_QMKG` of Algorithm 4 (`QuantumMultiKeyGuess`). -/
noncomputable def quantumMultiKeyGuessAmortizedCost [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (oracles : Fin m → κ → Bool) (c : ℝ) : ℝ :=
  (quantumMultiKeyGuessQueries e oracles c : ℝ) / m

/-- On any supported key tuple, Algorithm 4 stops at the exact same round as Algorithm 3. -/
theorem quantumMultiKeyGuessRounds_eq [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} {k : Fin m → κ} (hk : ∀ j, k j ∈ p.support) (c : ℝ) :
    quantumMultiKeyGuessRounds e (fun j => keyOracle (k j)) c =
      multiKeyGuessRounds e (fun j => keyOracle (k j)) c := by
  rw [multiKeyGuessRounds_eq_find?]
  unfold quantumMultiKeyGuessRounds
  dsimp only
  congr 1
  congr 1
  funext α
  rw [decide_eq_decide]
  have hEq : (Finset.univ.filter fun j : Fin m =>
      (quantumPrefixGuess e (keyOracle (k j)) (2 ^ α)).isSome = true) =
      (Finset.univ.filter fun j : Fin m =>
        (abortedKeyGuess e (keyOracle (k j)) (2 ^ α)).isSome = true) := by
    ext j
    simp [quantumPrefixGuess_isSome_iff e (hk j), abortedKeyGuess_isSome_iff e (hk j)]
  rw [hEq]

/-- On any supported key tuple with `c ≤ 1`, Algorithm 4 (`QuantumMultiKeyGuess`) outputs a valid
multi-key solution. -/
theorem quantumMultiKeyGuess_isSolution [Finite κ] [DecidableEq κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} {k : Fin m → κ} (hk : ∀ j, k j ∈ p.support) {c : ℝ} (hc : c ≤ 1) :
    IsMultiKeySolution k c (quantumMultiKeyGuess e (fun j => keyOracle (k j)) c) := by
  have hcl := multiKeyGuess_isSolution e hk hc
  rw [isMultiKeySolution_iff] at hcl ⊢
  refine hcl.trans_eq ?_
  congr 2
  congr 1
  ext j
  simp only [multiKeyGuess_apply, quantumMultiKeyGuess, quantumMultiKeyGuessRounds_eq e hk c,
    abortedKeyGuess_eq_some_iff e (hk j), quantumPrefixGuess_eq_some_iff e (hk j)]

/-- Geometric-series bound on amortized quantum cost per key:
`T_QMKG ≤ 12 · 2^{α_max / 2}`. -/
theorem quantumMultiKeyGuessAmortizedCost_le [Finite κ] {p : PMF κ} (e : KeyEnum p)
    {m : ℕ} (hm : 0 < m) (oracles : Fin m → κ → Bool) (c : ℝ) :
    quantumMultiKeyGuessAmortizedCost e oracles c ≤
      12 * (2 : ℝ) ^ ((quantumMultiKeyGuessRounds e oracles c : ℝ) / 2) := by
  set r := quantumMultiKeyGuessRounds e oracles c
  have hsqrt2_ge : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  have hsqrt2_le : 2 * √2 ≤ 3 := by
    have hsq : (2 * √2) ^ 2 ≤ 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hterm : ∀ α : ℕ, 1 ≤ α →
      (exactGroverQueries (min (2 ^ α) (supportCard p)) : ℝ) ≤ 3 * (√2) ^ α := by
    intro α hα
    set M := min (2 ^ α) (supportCard p)
    have hq : (exactGroverQueries M : ℝ) ≤ (⌈Real.pi / 4 * Real.sqrt M⌉₊ : ℝ) + 1 := by
      exact_mod_cast exactGroverQueries_le M
    have hsqM : Real.sqrt M ≤ (√2) ^ α := by
      have h1 : (M : ℝ) ≤ ((√2) ^ α) ^ 2 := by
        have hnat : M ≤ 2 ^ α := min_le_left _ _
        have h2 : ((2 ^ α : ℕ) : ℝ) = ((√2) ^ α) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast; rfl
        exact (Nat.cast_le.mpr hnat).trans_eq h2
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hceil : (⌈Real.pi / 4 * Real.sqrt M⌉₊ : ℝ) ≤ Real.pi / 4 * (√2) ^ α + 1 := by
      have hlt := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.pi / 4 * Real.sqrt M)).le
      have hmul : Real.pi / 4 * Real.sqrt M ≤ Real.pi / 4 * (√2) ^ α :=
        mul_le_mul_of_nonneg_left hsqM (by positivity)
      linarith
    have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    have hpow1 : (1 : ℝ) ≤ (√2) ^ α := one_le_pow₀ hsqrt2_ge
    nlinarith
  have hgeom : ∀ k : ℕ, ∑ α ∈ Finset.Icc 1 k, (√2) ^ α ≤ 4 * (√2) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hpow : (√2) ^ (n + 1) = √2 * (√2) ^ n := by rw [pow_succ, mul_comm]
      have hstep : 4 * (√2) ^ n + √2 * (√2) ^ n ≤ 4 * (√2 * (√2) ^ n) := by
        have hcoeff : 4 + √2 ≤ 4 * √2 := by
          have : 2 * √2 ≤ 3 * √2 := by linarith
          have hsq : (4 : ℝ) ^ 2 ≤ (3 * √2) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          have h4le : (4 : ℝ) ≤ 3 * √2 := le_of_sq_le_sq hsq (by positivity)
          linarith
        nlinarith [pow_nonneg (Real.sqrt_nonneg 2) n]
      rw [hpow]
      linarith
  have hsum_le : ∑ α ∈ Finset.Icc 1 r,
      (exactGroverQueries (min (2 ^ α) (supportCard p)) : ℝ) ≤ 12 * (√2) ^ r := by
    calc ∑ α ∈ Finset.Icc 1 r, (exactGroverQueries (min (2 ^ α) (supportCard p)) : ℝ)
        ≤ ∑ α ∈ Finset.Icc 1 r, 3 * (√2) ^ α :=
          Finset.sum_le_sum fun α hα => hterm α (Finset.mem_Icc.mp hα).1
      _ = 3 * ∑ α ∈ Finset.Icc 1 r, (√2) ^ α := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * (4 * (√2) ^ r) := mul_le_mul_of_nonneg_left (hgeom r) (by norm_num)
      _ = 12 * (√2) ^ r := by ring
  have hpow_eq : (√2) ^ r = (2 : ℝ) ^ ((r : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  unfold quantumMultiKeyGuessAmortizedCost quantumMultiKeyGuessQueries
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  push_cast
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hmR.ne', ← hpow_eq]
  exact hsum_le

/-- **Theorem 4.4, Part 1 (`theo:qConst`, `main.tex:979-988`)**:
for a product distribution `D = χ^n` with finite support and `c < 1/2`, there exist constants
`β > 0` and `N₀` such that for all `n ≥ N₀` and `m ≥ 1`, with probability at least
`1 - exp(-β m)`, `QuantumMultiKeyGuess` solves the multi-key instance with amortized quantum
cost per key at most `24 · 2^{H(χ) n / 2}` (in particular `Õ(2^{H(χ)n/2})`). -/
theorem quantumMultiKeyGuess_small_c [Finite α] [DecidableEq α] (χ : PMF α)
    {c : ℝ} (hc1 : c < 1 / 2) :
    ∃ β > 0, ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → ∀ {m : ℕ}, 0 < m →
      ∀ (e : KeyEnum (Cslib.Probability.PMF.iid χ n)),
        1 - Real.exp (-β * m) ≤
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m).toOuterMeasure
            {ks | IsMultiKeySolution ks c
                (quantumMultiKeyGuess e (fun j => keyOracle (ks j)) c) ∧
              quantumMultiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
                24 * (2 : ℝ) ^ (shannonEntropy χ * n / 2)}).toReal := by
  obtain ⟨β, hβ, N₀, hcl⟩ := multiKeyGuess_small_c χ hc1
  refine ⟨β, hβ, N₀, fun {n} hn {m} hm e => ?_⟩
  refine (hcl hn hm e).trans ?_
  refine toOuterMeasure_toReal_mono_inter_support
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m) ?_
  rintro ks ⟨⟨_, hrounds, _⟩, hsupp⟩
  have hks : ∀ j, ks j ∈ (Cslib.Probability.PMF.iid χ n).support :=
    (Cslib.Probability.PMF.mem_support_iid_iff _ ks).mp hsupp
  have hsol := quantumMultiKeyGuess_isSolution e hks (by linarith : c ≤ 1)
  have hqcost : quantumMultiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
      24 * (2 : ℝ) ^ (shannonEntropy χ * n / 2) := by
    have h1 := quantumMultiKeyGuessAmortizedCost_le e hm (fun j => keyOracle (ks j)) c
    rw [quantumMultiKeyGuessRounds_eq e hks c] at h1
    have hHnn : 0 ≤ shannonEntropy χ * n :=
      mul_nonneg (Cslib.Probability.PMF.entropy_nonneg χ) (Nat.cast_nonneg n)
    have hroundsR : (multiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2 ≤
        shannonEntropy χ * n / 2 + 1 := by
      have hrmax : (max 1 ⌈shannonEntropy χ * n⌉₊ : ℝ) ≤ shannonEntropy χ * n + 1 := by
        rcases eq_or_lt_of_le (Nat.zero_le ⌈shannonEntropy χ * n⌉₊) with h0 | hpos
        · rw [← h0]; simp; linarith
        · rw [max_eq_right (by exact_mod_cast hpos : (1 : ℝ) ≤ (⌈shannonEntropy χ * n⌉₊ : ℝ))]
          exact (Nat.ceil_lt_add_one hHnn).le
      have hleR : (multiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) ≤
          (max 1 ⌈shannonEntropy χ * n⌉₊ : ℝ) := by exact_mod_cast hrounds
      linarith
    have hpow : (2 : ℝ) ^ ((multiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2) ≤
        2 * (2 : ℝ) ^ (shannonEntropy χ * n / 2) := by
      calc (2 : ℝ) ^ ((multiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2)
          ≤ (2 : ℝ) ^ (shannonEntropy χ * n / 2 + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hroundsR
        _ = (2 : ℝ) ^ (shannonEntropy χ * n / 2) * 2 := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
        _ = 2 * (2 : ℝ) ^ (shannonEntropy χ * n / 2) := mul_comm _ _
    linarith
  exact ⟨⟨hsol, hqcost⟩, hsupp⟩

/-- **Theorem 4.4, Part 2 (`theo:qConst`, `main.tex:989-990`)**:
for a product distribution `D = χ^n` with finite support and `1/2 ≤ c < 1`, there exist constants
`C > 0` and `β > 0` such that for all `n ≥ 1` and `m ≥ 1`, with probability at least
`1 - exp(-β m)`, `QuantumMultiKeyGuess` solves the multi-key instance with amortized quantum cost
per key at most `24 · 2^{H(χ) n / 2 + C √n}`. -/
theorem quantumMultiKeyGuess_large_c [Finite α] [DecidableEq α] (χ : PMF α)
    {c : ℝ} (hc0 : 1 / 2 ≤ c) (hc1 : c < 1) :
    ∃ C > 0, ∃ β > 0, ∀ {n : ℕ}, 0 < n → ∀ {m : ℕ}, 0 < m →
      ∀ (e : KeyEnum (Cslib.Probability.PMF.iid χ n)),
        1 - Real.exp (-β * m) ≤
          ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m).toOuterMeasure
            {ks | IsMultiKeySolution ks c
                (quantumMultiKeyGuess e (fun j => keyOracle (ks j)) c) ∧
              quantumMultiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
                24 * (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C * √(n : ℝ))}).toReal := by
  obtain ⟨C₀, hC₀pos, hcore⟩ := exists_delta_coreSet_prob_ge χ
  set c' : ℝ := (c + 1) / 2
  have hcc' : c < c' := by simp only [c']; linarith
  have hε0 : 0 < 1 - c' := by simp only [c']; linarith
  have hε1 : 1 - c' < 1 := by simp only [c']; linarith [hc0]
  have hlog_pos : 0 < Real.log (1 - c')⁻¹ := Real.log_pos (one_lt_inv_iff₀.mpr ⟨hε0, hε1⟩)
  set C : ℝ := C₀ * √(Real.log (1 - c')⁻¹)
  have hC_pos : 0 < C := by positivity
  refine ⟨C / 2, by positivity, 2 * (c' - c) ^ 2, by positivity, ?_⟩
  intro n hn m hm e
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set δ : ℝ := C₀ * √(Real.log (1 - c')⁻¹ / n)
  have hδn : δ * n = C * √(n : ℝ) := by
    simp only [δ, C, Real.sqrt_div hlog_pos.le]
    have hsq : (n : ℝ) = √(n : ℝ) * √(n : ℝ) := (Real.mul_self_sqrt hnR.le).symm
    have hsq_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
    calc C₀ * (√(Real.log (1 - c')⁻¹) / √(n : ℝ)) * n
        = C₀ * (√(Real.log (1 - c')⁻¹) / √(n : ℝ)) * (√(n : ℝ) * √(n : ℝ)) := by rw [← hsq]
      _ = C₀ * √(Real.log (1 - c')⁻¹) * √(n : ℝ) := by field_simp
  set r : ℕ := max 1 ⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊
  have hr_ge : shannonEntropy χ * n + δ * n ≤ (r : ℝ) := by
    rw [hδn]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hmass_core : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ coreSet χ n δ}).toReal := by
    have h := hcore hn hε0 hε1
    linarith
  have hmass_top : c' ≤ ((Cslib.Probability.PMF.iid χ n).toOuterMeasure
      {k | k ∈ topKeys e (2 ^ r)}).toReal :=
    hmass_core.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun k hk =>
      coreSet_subset_topKeys χ n δ e hr_ge hk)
  have htail := prob_card_topKeys_ge_of_mass_ge (Cslib.Probability.PMF.iid χ n) e hcc' hmass_top m
  have hexp_eq : -(2 * (c' - c) ^ 2) * m = -2 * (c' - c) ^ 2 * m := by ring
  rw [hexp_eq]
  refine htail.trans ?_
  refine toOuterMeasure_toReal_mono_inter_support
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.iid χ n) m) ?_
  rintro ks ⟨hcard, hsupp⟩
  have hks : ∀ j, ks j ∈ (Cslib.Probability.PMF.iid χ n).support :=
    (Cslib.Probability.PMF.mem_support_iid_iff _ ks).mp hsupp
  have hsol := quantumMultiKeyGuess_isSolution e hks hc1.le
  have hrounds : quantumMultiKeyGuessRounds e (fun j => keyOracle (ks j)) c ≤ r := by
    rw [quantumMultiKeyGuessRounds_eq e hks c]
    exact multiKeyGuessRounds_le_of_card_ge e hks (le_max_left 1 _) hcard
  have hcost : quantumMultiKeyGuessAmortizedCost e (fun j => keyOracle (ks j)) c ≤
      24 * (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ)) := by
    have h1 := quantumMultiKeyGuessAmortizedCost_le e hm (fun j => keyOracle (ks j)) c
    have hexp_pos : 0 < shannonEntropy χ * n + C * √(n : ℝ) := by
      have hHnn : 0 ≤ shannonEntropy χ * n :=
        mul_nonneg (Cslib.Probability.PMF.entropy_nonneg χ) (Nat.cast_nonneg n)
      have hCsq : 0 < C * √(n : ℝ) := mul_pos hC_pos (Real.sqrt_pos.mpr hnR)
      linarith
    have hr_eq : r = ⌈shannonEntropy χ * n + C * √(n : ℝ)⌉₊ :=
      max_eq_right (Nat.ceil_pos.mpr hexp_pos)
    have hle_exp : (quantumMultiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2 ≤
        shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ) + 1 := by
      have hrR : (quantumMultiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hrounds
      have hceil : (r : ℝ) ≤ shannonEntropy χ * n + C * √(n : ℝ) + 1 := by
        rw [hr_eq]; exact (Nat.ceil_lt_add_one hexp_pos.le).le
      linarith
    have hpow : (2 : ℝ) ^ ((quantumMultiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2) ≤
        2 * (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ)) := by
      calc (2 : ℝ) ^ ((quantumMultiKeyGuessRounds e (fun j => keyOracle (ks j)) c : ℝ) / 2)
          ≤ (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_exp
        _ = (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ)) * 2 := by
            rw [Real.rpow_add two_pos, Real.rpow_one]
        _ = 2 * (2 : ℝ) ^ (shannonEntropy χ * n / 2 + C / 2 * √(n : ℝ)) := mul_comm _ _
    linarith
  exact ⟨⟨hsol, hcost⟩, hsupp⟩

end Papers.arxiv_2509_06549
