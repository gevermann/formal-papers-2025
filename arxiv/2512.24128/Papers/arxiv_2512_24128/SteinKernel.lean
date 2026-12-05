module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24128.SteinOperator
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Stein Kernel `h_s`, Parameter Derivatives, and PGF Characterization (Corollary 1.2)

Formalizes the Stein kernel `h_s(x, t) = L_s (k ↦ t^k)(x)`, its first and second parameter
derivatives `g_s = ∂_s h_s` and `∂_s^2 h_s`, uniform bounds on `[0, 1]`, and the probability
generating function characterization of the Zeta distribution (Section 1, `\label{cor:char}` and
`\label{eq:SOP_PGF}`, plus Section 2.1 derivative bounds) under standard Lean axioms.

## Main declarations

* **Stein kernel & parameter derivatives**: `Papers.arxiv_2512_24128.steinKernel`,
  `Papers.arxiv_2512_24128.steinKernelDeriv`,
  `Papers.arxiv_2512_24128.steinKernelSecondDeriv`,
  `Papers.arxiv_2512_24128.steinOp_pow_eq_steinKernel`,
  `Papers.arxiv_2512_24128.hasDerivAt_steinKernel`,
  `Papers.arxiv_2512_24128.hasDerivAt_steinKernelDeriv`,
  `Papers.arxiv_2512_24128.continuous_steinKernel`,
  `Papers.arxiv_2512_24128.continuous_steinKernelDeriv`.
* **Uniform bounds & second-derivative sign**:
  `Papers.arxiv_2512_24128.abs_steinKernel_le`,
  `Papers.arxiv_2512_24128.abs_steinKernelDeriv_le`,
  `Papers.arxiv_2512_24128.abs_steinKernelSecondDeriv_le`,
  `Papers.arxiv_2512_24128.steinKernelSecondDeriv_nonneg`,
  `Papers.arxiv_2512_24128.steinKernelSecondDeriv_pos`.
* **Corollary 1.2**:
  `Papers.arxiv_2512_24128.forall_integral_steinKernel_eq_zero_iff`,
  `Papers.arxiv_2512_24128.not_forall_integral_steinKernel_eq_zero_of_le_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_24128

/-! ### Corollary 1.2 and Stein Kernels `h_s`, `g_s`, `∂_s^2 h_s` -/

section SteinKernel

/-- The Stein kernel `h_s(x, t) = L_s (k ↦ t ^ k)(x)` for `x ≥ 1` (`0` for `x = 0`). -/
def steinKernel (s : ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  if x = 1 then -t * (1 - t)
  else if 2 ≤ x then (1 - t) * t ^ (x - 1) * (((x : ℝ) / ((x : ℝ) - 1)) ^ s - t)
  else 0

/-- Definitional formula for `steinKernel`. -/
theorem steinKernel_def (s : ℝ) (x : ℕ) (t : ℝ) :
    steinKernel s x t = if x = 1 then -t * (1 - t)
      else if 2 ≤ x then (1 - t) * t ^ (x - 1) * (((x : ℝ) / ((x : ℝ) - 1)) ^ s - t)
      else 0 := rfl

@[simp, grind =]
theorem steinKernel_zero (s : ℝ) (t : ℝ) : steinKernel s 0 t = 0 := by simp [steinKernel_def]

@[simp, grind =]
theorem steinKernel_one (s : ℝ) (t : ℝ) : steinKernel s 1 t = -t * (1 - t) := by
  simp [steinKernel_def]

/-- Explicit formula for `steinKernel s x t` when `x ≥ 2`. -/
theorem steinKernel_of_two_le (s : ℝ) {x : ℕ} (hx : 2 ≤ x) (t : ℝ) :
    steinKernel s x t = (1 - t) * t ^ (x - 1) * (((x : ℝ) / ((x : ℝ) - 1)) ^ s - t) := by
  rw [steinKernel_def]; split_ifs <;> first | rfl | omega

/-- The first parameter derivative `g_s(x, t) = ∂_s h_s(x, t)`. -/
def steinKernelDeriv (s : ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  if 2 ≤ x then
    (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s * Real.log ((x : ℝ) / ((x : ℝ) - 1))
  else 0

/-- Definitional formula for `steinKernelDeriv`. -/
theorem steinKernelDeriv_def (s : ℝ) (x : ℕ) (t : ℝ) :
    steinKernelDeriv s x t = if 2 ≤ x then
      (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s * Real.log ((x : ℝ) / ((x : ℝ) - 1))
    else 0 := rfl

@[simp, grind =]
theorem steinKernelDeriv_zero (s : ℝ) (t : ℝ) : steinKernelDeriv s 0 t = 0 := by
  simp [steinKernelDeriv_def]

@[simp, grind =]
theorem steinKernelDeriv_one (s : ℝ) (t : ℝ) : steinKernelDeriv s 1 t = 0 := by
  simp [steinKernelDeriv_def]

/-- Explicit formula for `steinKernelDeriv s x t` when `x ≥ 2`. -/
theorem steinKernelDeriv_of_two_le (s : ℝ) {x : ℕ} (hx : 2 ≤ x) (t : ℝ) :
    steinKernelDeriv s x t = (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s *
      Real.log ((x : ℝ) / ((x : ℝ) - 1)) := by
  simp [steinKernelDeriv_def, hx]

/-- The second parameter derivative `∂_s^2 h_s(x, t)`. -/
def steinKernelSecondDeriv (s : ℝ) (x : ℕ) (t : ℝ) : ℝ :=
  if 2 ≤ x then
    (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s *
      Real.log ((x : ℝ) / ((x : ℝ) - 1)) ^ 2
  else 0

/-- Definitional formula for `steinKernelSecondDeriv`. -/
theorem steinKernelSecondDeriv_def (s : ℝ) (x : ℕ) (t : ℝ) :
    steinKernelSecondDeriv s x t = if 2 ≤ x then
      (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s *
        Real.log ((x : ℝ) / ((x : ℝ) - 1)) ^ 2
    else 0 := rfl

@[simp, grind =]
theorem steinKernelSecondDeriv_zero (s : ℝ) (t : ℝ) : steinKernelSecondDeriv s 0 t = 0 := by
  simp [steinKernelSecondDeriv_def]

@[simp, grind =]
theorem steinKernelSecondDeriv_one (s : ℝ) (t : ℝ) : steinKernelSecondDeriv s 1 t = 0 := by
  simp [steinKernelSecondDeriv_def]

/-- Explicit formula for `steinKernelSecondDeriv s x t` when `x ≥ 2`. -/
theorem steinKernelSecondDeriv_of_two_le (s : ℝ) {x : ℕ} (hx : 2 ≤ x) (t : ℝ) :
    steinKernelSecondDeriv s x t = (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s *
      Real.log ((x : ℝ) / ((x : ℝ) - 1)) ^ 2 := by
  simp [steinKernelSecondDeriv_def, hx]

/-- Applying `L_s` to `k ↦ t ^ k` yields `steinKernel s x t` for `x ≥ 1`. -/
theorem steinOp_pow_eq_steinKernel (s : ℝ) {x : ℕ} (hx : 1 ≤ x) (t : ℝ) :
    steinOp s (fun k ↦ t ^ k) x = steinKernel s x t := by
  rcases eq_or_lt_of_le hx with rfl | hx2
  · simp [steinOp_one]; ring
  · rw [steinOp_of_two_le s _ hx2, steinKernel_of_two_le s hx2]
    have hpow1 : t ^ (x + 1) = t ^ (x - 1) * t ^ 2 := by
      rw [← pow_add, show (x - 1) + 2 = x + 1 by omega]
    have hpow0 : t ^ x = t ^ (x - 1) * t := by
      rw [← pow_succ, show (x - 1) + 1 = x by omega]
    rw [hpow1, hpow0]; ring

/-- `s ↦ steinKernel s x t` has derivative `steinKernelDeriv s x t`. -/
theorem hasDerivAt_steinKernel (s : ℝ) (x : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ steinKernel u x t) (steinKernelDeriv s x t) s := by
  by_cases hx1 : x = 1
  · subst hx1; simpa [steinKernel_one, steinKernelDeriv_one] using hasDerivAt_const s (-t * (1 - t))
  · by_cases hx2 : 2 ≤ x
    · have hr := zero_lt_one.trans (ratio_bounds_of_two_le hx2).1
      rw [show (fun u ↦ steinKernel u x t) = fun u ↦
            (1 - t) * t ^ (x - 1) * (((x : ℝ) / ((x : ℝ) - 1)) ^ u - t) from
          funext fun u ↦ steinKernel_of_two_le u hx2 t, steinKernelDeriv_of_two_le s hx2 t]
      refine ((((hasDerivAt_id s).const_rpow hr).sub_const t).const_mul
        ((1 - t) * t ^ (x - 1))).congr_deriv ?_
      simp only [id_eq, mul_one]; ring
    · have hx0 : x = 0 := by omega
      subst hx0; simpa [steinKernel_zero, steinKernelDeriv_zero] using hasDerivAt_const s (0 : ℝ)

/-- `s ↦ steinKernelDeriv s x t` has derivative `steinKernelSecondDeriv s x t`. -/
theorem hasDerivAt_steinKernelDeriv (s : ℝ) (x : ℕ) (t : ℝ) :
    HasDerivAt (fun u ↦ steinKernelDeriv u x t) (steinKernelSecondDeriv s x t) s := by
  by_cases hx2 : 2 ≤ x
  · have hr := zero_lt_one.trans (ratio_bounds_of_two_le hx2).1
    rw [show (fun u ↦ steinKernelDeriv u x t) = fun u ↦ (1 - t) * t ^ (x - 1) *
          Real.log ((x : ℝ) / ((x : ℝ) - 1)) * ((x : ℝ) / ((x : ℝ) - 1)) ^ u from
        funext fun u ↦ by rw [steinKernelDeriv_of_two_le u hx2 t]; ring,
      steinKernelSecondDeriv_of_two_le s hx2 t]
    refine (((hasDerivAt_id s).const_rpow hr).const_mul
      ((1 - t) * t ^ (x - 1) * Real.log ((x : ℝ) / ((x : ℝ) - 1)))).congr_deriv ?_
    simp only [id_eq, mul_one]; ring
  · have h0 : ∀ u, steinKernelDeriv u x t = 0 := fun u ↦ by
      rw [steinKernelDeriv_def]; split_ifs; rfl
    have h0' : steinKernelSecondDeriv s x t = 0 := by
      rw [steinKernelSecondDeriv_def]; split_ifs; rfl
    simpa [h0, h0'] using hasDerivAt_const s (0 : ℝ)

/-- For each `s` and `x`, `t ↦ steinKernel s x t` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_steinKernel (s : ℝ) (x : ℕ) : Continuous (steinKernel s x) := by
  by_cases hx1 : x = 1
  · subst hx1
    rw [show steinKernel s 1 = fun t ↦ -t * (1 - t) from funext (steinKernel_one s)]
    fun_prop
  · by_cases hx2 : 2 ≤ x
    · rw [show steinKernel s x = fun t ↦
          (1 - t) * t ^ (x - 1) * (((x : ℝ) / ((x : ℝ) - 1)) ^ s - t) from
        funext (steinKernel_of_two_le s hx2)]
      fun_prop
    · have hx0 : x = 0 := by omega
      subst hx0
      rw [show steinKernel s 0 = fun _ ↦ (0 : ℝ) from funext (steinKernel_zero s)]
      exact continuous_const

/-- For each `s` and `x`, `t ↦ steinKernelDeriv s x t` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_steinKernelDeriv (s : ℝ) (x : ℕ) : Continuous (steinKernelDeriv s x) := by
  by_cases hx2 : 2 ≤ x
  · rw [show steinKernelDeriv s x = fun t ↦
        (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s *
          Real.log ((x : ℝ) / ((x : ℝ) - 1)) from
      funext (steinKernelDeriv_of_two_le s hx2)]
    fun_prop
  · rw [show steinKernelDeriv s x = fun _ ↦ (0 : ℝ) from funext fun t ↦ by
      rw [steinKernelDeriv_def]; split_ifs; rfl]
    exact continuous_const

private lemma unit_factor_nonneg_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    0 ≤ (1 - t) * t ^ m ∧ (1 - t) * t ^ m ≤ 1 := by
  refine ⟨mul_nonneg (sub_nonneg.mpr ht.2) (pow_nonneg ht.1 m), ?_⟩
  calc (1 - t) * t ^ m ≤ 1 * 1 :=
      mul_le_mul (sub_le_self 1 ht.1) (pow_le_one₀ ht.1 ht.2) (pow_nonneg ht.1 m) zero_le_one
    _ = 1 := one_mul 1

private lemma steinKernel_deriv_factor_bounds (s : ℝ) {x : ℕ} (hx : 2 ≤ x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s ∧
      (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s ≤ 2 ^ max s 0 := by
  obtain ⟨hunit0, hunit1⟩ := unit_factor_nonneg_le_one ht (x - 1)
  have hrpos := zero_lt_one.trans (ratio_bounds_of_two_le hx).1
  refine ⟨mul_nonneg hunit0 (Real.rpow_nonneg hrpos.le s), ?_⟩
  calc (1 - t) * t ^ (x - 1) * ((x : ℝ) / ((x : ℝ) - 1)) ^ s
      ≤ 1 * 2 ^ max s 0 :=
        mul_le_mul hunit1 (ratio_rpow_le_two_rpow_max s hx)
          (Real.rpow_nonneg hrpos.le s) zero_le_one
    _ = 2 ^ max s 0 := one_mul _

/-- Uniform bound on `|h_s(x, t)|` over `[0, 1]` and all `x : ℕ`. -/
theorem abs_steinKernel_le (s : ℝ) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernel s x t| ≤ 2 ^ max s 0 := by
  have h2max : (1 : ℝ) ≤ 2 ^ max s 0 := Real.one_le_rpow one_le_two (le_max_right s 0)
  by_cases hx1 : x = 1
  · subst hx1
    rw [steinKernel_one, abs_mul, abs_neg, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    calc t * (1 - t) ≤ 1 * 1 :=
        mul_le_mul ht.2 (sub_le_self 1 ht.1) (sub_nonneg.mpr ht.2) zero_le_one
      _ ≤ 2 ^ max s 0 := by linarith
  · by_cases hx2 : 2 ≤ x
    · rw [steinKernel_of_two_le s hx2 t]
      obtain ⟨hunit0, hunit1⟩ := unit_factor_nonneg_le_one ht (x - 1)
      have hrpos := zero_lt_one.trans (ratio_bounds_of_two_le hx2).1
      have hpow_le := ratio_rpow_le_two_rpow_max s hx2
      have hdiff : |((x : ℝ) / ((x : ℝ) - 1)) ^ s - t| ≤ 2 ^ max s 0 := by
        rw [abs_le]
        exact ⟨by linarith [ht.2, h2max, Real.rpow_nonneg hrpos.le s], by linarith [ht.1, hpow_le]⟩
      rw [abs_mul, abs_of_nonneg hunit0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hunit1).trans hdiff
    · have hx0 : x = 0 := by omega
      subst hx0; rw [steinKernel_zero, abs_zero]; exact Real.rpow_nonneg zero_le_two _

/-- Uniform bound on `|g_s(x, t)| = |∂_s h_s(x, t)|` over `[0, 1]` and all `x : ℕ`. -/
theorem abs_steinKernelDeriv_le (s : ℝ) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernelDeriv s x t| ≤ Real.log 2 * 2 ^ max s 0 := by
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  by_cases hx2 : 2 ≤ x
  · rw [steinKernelDeriv_of_two_le s hx2 t]
    obtain ⟨hf0, hf1⟩ := steinKernel_deriv_factor_bounds s hx2 ht
    obtain ⟨hr1, hr2⟩ := ratio_bounds_of_two_le hx2
    have hlog_nn := (Real.log_pos hr1).le
    have hlog_le := Real.log_le_log (zero_lt_one.trans hr1) hr2
    rw [abs_of_nonneg (mul_nonneg hf0 hlog_nn)]
    calc _ ≤ 2 ^ max s 0 * Real.log 2 := mul_le_mul hf1 hlog_le hlog_nn (by positivity)
      _ = Real.log 2 * 2 ^ max s 0 := by ring
  · rw [steinKernelDeriv_def]; split_ifs; rw [abs_zero]
    exact mul_nonneg hlog2 (Real.rpow_nonneg zero_le_two _)

/-- Uniform bound on `|∂_s^2 h_s(x, t)|` over `[0, 1]` and all `x : ℕ`. -/
theorem abs_steinKernelSecondDeriv_le (s : ℝ) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |steinKernelSecondDeriv s x t| ≤ Real.log 2 ^ 2 * 2 ^ max s 0 := by
  by_cases hx2 : 2 ≤ x
  · rw [steinKernelSecondDeriv_of_two_le s hx2 t]
    obtain ⟨hf0, hf1⟩ := steinKernel_deriv_factor_bounds s hx2 ht
    obtain ⟨hr1, hr2⟩ := ratio_bounds_of_two_le hx2
    have hlog_nn := (Real.log_pos hr1).le
    have hlog_le : Real.log ((x : ℝ) / ((x : ℝ) - 1)) ^ 2 ≤ Real.log 2 ^ 2 := by
      have := Real.log_le_log (zero_lt_one.trans hr1) hr2
      gcongr
    rw [abs_of_nonneg (mul_nonneg hf0 (sq_nonneg _))]
    calc _ ≤ 2 ^ max s 0 * Real.log 2 ^ 2 := mul_le_mul hf1 hlog_le (sq_nonneg _) (by positivity)
      _ = Real.log 2 ^ 2 * 2 ^ max s 0 := by ring
  · rw [steinKernelSecondDeriv_def]; split_ifs; rw [abs_zero]
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg zero_le_two _)

/-- Nonnegativity of `∂_s^2 h_s(x, t)` for all `x : ℕ` and `t ∈ [0, 1]`. -/
theorem steinKernelSecondDeriv_nonneg (s : ℝ) (x : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ steinKernelSecondDeriv s x t := by
  by_cases hx2 : 2 ≤ x
  · rw [steinKernelSecondDeriv_of_two_le s hx2 t]
    exact mul_nonneg (steinKernel_deriv_factor_bounds s hx2 ht).1 (sq_nonneg _)
  · rw [steinKernelSecondDeriv_def]; split_ifs; exact le_rfl

/-- Strict positivity of `∂_s^2 h_s(x, t)` for `x ≥ 2` and `t ∈ (0, 1)`. -/
theorem steinKernelSecondDeriv_pos (s : ℝ) {x : ℕ} (hx : 2 ≤ x) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 < steinKernelSecondDeriv s x t := by
  rw [steinKernelSecondDeriv_of_two_le s hx t]
  obtain ⟨hr1, _⟩ := ratio_bounds_of_two_le hx
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr ht.2) (pow_pos ht.1 (x - 1)))
    (Real.rpow_pos_of_pos (zero_lt_one.trans hr1) s)) (sq_pos_of_pos (Real.log_pos hr1))

private lemma coeff_eq_zero_of_tsum_mul_pow_eq_zero {c : ℕ → ℝ} {M : ℝ}
    (hc_bound : ∀ k : ℕ, |c k| ≤ M)
    (hsum_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, c k * t ^ k = 0) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra hne
    let M' : ℝ := max M 1
    have hM' : 1 ≤ M' := le_max_right M 1
    let t : ℝ := min (1 / 2) (|c n| / (4 * M'))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (abs_pos.mpr hne) (by linarith))
    have htle : t ≤ 1 / 2 := min_le_left _ _
    have htail_sum : Summable fun m : ℕ ↦ c (n + 1 + m) * t ^ m := by
      refine Summable.of_norm_bounded (summable_geometric_two.mul_left M') fun m ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0.le]
      simpa [one_div] using mul_le_mul ((hc_bound _).trans (le_max_left M 1))
        (pow_le_pow_left₀ ht0.le htle m) (pow_nonneg ht0.le m) (by positivity)
    have hsum_n : Summable fun k : ℕ ↦ c (n + k) * t ^ k := by
      rw [← summable_nat_add_iff 1]
      exact (htail_sum.mul_right t).congr fun m ↦ by
        rw [show n + (m + 1) = n + 1 + m by omega, pow_succ]; ring
    have hsum_all : Summable fun k : ℕ ↦ c k * t ^ k := by
      rw [← summable_nat_add_iff n]
      exact (hsum_n.mul_left (t ^ n)).congr fun m ↦ by rw [add_comm n m, pow_add]; ring
    have hfull : ∑' k : ℕ, c k * t ^ k = t ^ n * ∑' m : ℕ, c (n + m) * t ^ m := by
      rw [← hsum_all.sum_add_tsum_nat_add n]
      have hpre : ∑ k ∈ Finset.range n, c k * t ^ k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
      rw [hpre, zero_add, ← tsum_mul_left]
      exact tsum_congr fun m ↦ by rw [add_comm m n, pow_add]; ring
    have htail_zero : ∑' m : ℕ, c (n + m) * t ^ m = 0 := by
      have h0 := hsum_zero t ⟨ht0, htle.trans_lt (by norm_num)⟩
      rw [hfull] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n ht0.ne')
    rw [hsum_n.tsum_eq_zero_add, add_zero, pow_zero, mul_one] at htail_zero
    have hcn_eq : c n = -t * ∑' m : ℕ, c (n + 1 + m) * t ^ m := by
      have hshift : (∑' m : ℕ, c (n + (m + 1)) * t ^ (m + 1)) =
          t * ∑' m : ℕ, c (n + 1 + m) * t ^ m := by
        rw [← tsum_mul_left]
        exact tsum_congr fun m ↦ by rw [show n + (m + 1) = n + 1 + m by omega, pow_succ]; ring
      linarith
    have htail_le : |∑' m : ℕ, c (n + 1 + m) * t ^ m| ≤ 2 * M' := by
      calc |∑' m : ℕ, c (n + 1 + m) * t ^ m|
          ≤ ∑' m : ℕ, M' * (1 / 2 : ℝ) ^ m := by
            refine (norm_tsum_le_tsum_norm htail_sum.norm).trans ?_
            refine Summable.tsum_le_tsum (fun m ↦ ?_) htail_sum.norm
              (summable_geometric_two.mul_left M')
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht0.le]
            exact mul_le_mul ((hc_bound _).trans (le_max_left M 1))
              (pow_le_pow_left₀ ht0.le htle m) (pow_nonneg ht0.le m) (by positivity)
        _ = 2 * M' := by rw [tsum_mul_left, tsum_geometric_two]; ring
    have hcn_lt : |c n| < |c n| := by
      calc |c n| = t * |∑' m : ℕ, c (n + 1 + m) * t ^ m| := by
            rw [hcn_eq, abs_mul, abs_neg, abs_of_nonneg ht0.le]
        _ ≤ (|c n| / (4 * M')) * (2 * M') :=
            mul_le_mul (min_le_right _ _) htail_le (abs_nonneg _) (by positivity)
        _ = |c n| / 2 := by field_simp [show (M' : ℝ) ≠ 0 by linarith]; ring
        _ < |c n| := half_lt_self (abs_pos.mpr hne)
    exact lt_irrefl _ hcn_lt

private lemma measureReal_eq_mul_rpow_of_forall_integral_steinKernel_eq_zero {P : Measure ℕ}
    [IsProbabilityMeasure P] (hP0 : P {0} = 0) (s : ℝ)
    (hker : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x, steinKernel s x t ∂P = 0) :
    ∀ k : ℕ, 1 ≤ k → P.real {k} = P.real {1} * (k : ℝ) ^ (-s) := by
  let c : ℕ → ℝ := fun k ↦ P.real {k + 1} * deathRate s (k + 1) - P.real {k}
  have hc_bound : ∀ k : ℕ, |c k| ≤ 2 ^ max s 0 + 1 := fun k ↦ by
    have hP1 : P.real {k + 1} ≤ 1 :=
      (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ
    have hP0' : P.real {k} ≤ 1 :=
      (measureReal_mono (μ := P) (Set.subset_univ _)).trans_eq probReal_univ
    have hmul := mul_le_mul hP1 (deathRate_le_two_rpow_max s (k + 1))
      (deathRate_nonneg s (k + 1)) zero_le_one
    have hnn := mul_nonneg (measureReal_nonneg (μ := P) (s := {k + 1})) (deathRate_nonneg s (k + 1))
    rw [abs_le]
    exact ⟨by linarith, by linarith [measureReal_nonneg (μ := P) (s := {k})]⟩
  have hc_zero := coeff_eq_zero_of_tsum_mul_pow_eq_zero hc_bound fun t ht ↦ by
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hint : Integrable (fun x ↦ steinKernel s x t) P :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (2 ^ max s 0)
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs] using abs_steinKernel_le s x ht_icc)
    have h0 := hker t ht_icc
    rw [integral_countable hint] at h0
    have hsum_P := (hasSum_measureReal_singleton_one P).summable
    have hsum_G : Summable fun k : ℕ ↦ P.real {k} * t ^ k :=
      Summable.of_norm_bounded hsum_P fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow,
          abs_of_nonneg ht.1.le]
        exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ ht.1.le ht.2.le)
    have hsum_H : Summable fun k : ℕ ↦ P.real {k + 1} * deathRate s (k + 1) * t ^ k :=
      Summable.of_norm_bounded (((summable_nat_add_iff 1).mpr hsum_P).mul_right _) fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
          abs_of_nonneg (deathRate_nonneg s (k + 1)), abs_pow, abs_of_nonneg ht.1.le]
        exact (mul_le_of_le_one_right (mul_nonneg measureReal_nonneg (deathRate_nonneg s (k + 1)))
          (pow_le_one₀ ht.1.le ht.2.le)).trans
          (mul_le_mul_of_nonneg_left (deathRate_le_two_rpow_max s (k + 1)) measureReal_nonneg)
    have heq_G : ∑' x : ℕ, P.real {x} * t ^ x =
        P.real {1} * t + ∑' k : ℕ, P.real {k + 2} * t ^ (k + 2) := by
      rw [hsum_G.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_G).tsum_eq_zero_add]
      simp [measureReal_def, hP0]
    have heq_H : ∑' k : ℕ, P.real {k + 1} * deathRate s (k + 1) * t ^ k =
        ∑' k : ℕ, P.real {k + 2} * deathRate s (k + 2) * t ^ (k + 1) := by
      rw [hsum_H.tsum_eq_zero_add]; simp [deathRate_one]
    have hsum_x' : Summable fun x : ℕ ↦ P.real {x} * steinKernel s x t := by
      refine Summable.of_norm ?_
      refine (summable_measureReal_mul_norm_of_integrable hint).congr fun x ↦ ?_
      simp_rw [Real.norm_eq_abs]
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have hterm : ∑' x : ℕ, P.real {x} • steinKernel s x t =
        (1 - t) * (∑' k : ℕ, P.real {k + 2} * deathRate s (k + 2) * t ^ (k + 1) -
          (P.real {1} * t + ∑' k : ℕ, P.real {k + 2} * t ^ (k + 2))) := by
      rw [show (∑' x : ℕ, P.real {x} • steinKernel s x t) =
          ∑' x : ℕ, P.real {x} * steinKernel s x t from tsum_congr fun x ↦ smul_eq_mul _ _,
        hsum_x'.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum_x').tsum_eq_zero_add]
      simp only [steinKernel_zero, mul_zero, zero_add, steinKernel_one]
      have hterm2 : (fun k : ℕ ↦ P.real {k + 2} * steinKernel s (k + 2) t) =
          fun k : ℕ ↦ (1 - t) * (P.real {k + 2} * deathRate s (k + 2) * t ^ (k + 1)) -
            (1 - t) * (P.real {k + 2} * t ^ (k + 2)) := by
        ext k
        rw [steinKernel_of_two_le s (by omega : 2 ≤ k + 2) t,
          deathRate_of_two_le s (by omega : 2 ≤ k + 2), show (k + 2) - 1 = k + 1 by omega,
          pow_succ]
        push_cast; ring
      have hs1 : Summable fun k : ℕ ↦ P.real {k + 2} * deathRate s (k + 2) * t ^ (k + 1) := by
        simpa using (summable_nat_add_iff 1).mpr hsum_H
      have hs2 := (summable_nat_add_iff 2).mpr hsum_G
      rw [hterm2, Summable.tsum_sub (hs1.mul_left _) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
      ring
    rw [hterm, ← heq_H, ← heq_G, ← hsum_H.tsum_sub hsum_G] at h0
    have h0' := (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht.2.ne')
    rw [← h0']
    exact tsum_congr fun k ↦ by simp only [c]; ring
  exact measureReal_eq_mul_rpow_of_detailedBalance s fun m _ ↦ by
    have hcm := hc_zero m; dsimp [c] at hcm; linarith

/-- **Corollary 1.2.** A probability measure `P` on `ℕ` with `P {0} = 0`
equals `zipfMeasure s` (`s > 1`) if and only if `E_P[h_s(X, t)] = 0` for all `t ∈ [0, 1]`. -/
theorem forall_integral_steinKernel_eq_zero_iff {P : Measure ℕ} [IsProbabilityMeasure P]
    (hP0 : P {0} = 0) {s : ℝ} (hs : 1 < s) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x, steinKernel s x t ∂P = 0) ↔ P = zipfMeasure s := by
  constructor
  · intro hker
    exact eq_zipfMeasure_of_measureReal_eq_mul_rpow hP0 hs
      (measureReal_eq_mul_rpow_of_forall_integral_steinKernel_eq_zero hP0 s hker)
  · rintro rfl t ht
    have hae : (fun x ↦ steinKernel s x t) =ᵐ[zipfMeasure s]
        fun x ↦ steinOp s (fun k ↦ t ^ k) x := by
      filter_upwards [ae_pos_zipfMeasure s] with x hx
      exact (steinOp_pow_eq_steinKernel s hx t).symm
    rw [integral_congr_ae hae]
    refine integral_steinOp_zipfMeasure_eq_zero_of_bdd hs ⟨1, fun k ↦ ?_⟩
    rw [abs_pow, abs_of_nonneg ht.1]; exact pow_le_one₀ ht.1 ht.2

/-- **Non-Zeta parameter sharpness.** When `s ≤ 1`, no probability measure `P` on `ℕ` with
`P {0} = 0` satisfies `E_P[h_s(X, t)] = 0` for all `t ∈ [0, 1]`. -/
theorem not_forall_integral_steinKernel_eq_zero_of_le_one {P : Measure ℕ}
    [IsProbabilityMeasure P] (hP0 : P {0} = 0) {s : ℝ} (hs : s ≤ 1) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∫ x, steinKernel s x t ∂P = 0) := by
  intro hker
  have hpow := measureReal_eq_mul_rpow_of_forall_integral_steinKernel_eq_zero hP0 s hker
  have hs_P := (hasSum_measureReal_singleton_one P).summable
  have hsum_one : ∑' k : ℕ, P.real {k} = 1 := (hasSum_measureReal_singleton_one P).tsum_eq
  have hP1_ne : P.real {1} ≠ 0 := by
    intro h0
    have hall : ∀ k : ℕ, P.real {k} = 0 := fun k ↦ by
      rcases k with _ | m
      · simp [measureReal_def, hP0]
      · simp [hpow (m + 1) (by omega), h0]
    simp [hall] at hsum_one
  have hP1_pos : 0 < P.real {1} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hP1_ne)
  have hsum_rpow : Summable fun k : ℕ ↦ (k : ℝ) ^ (-s) := by
    rw [← summable_nat_add_iff 1]
    refine (((summable_nat_add_iff 1).mpr hs_P).mul_left (P.real {1})⁻¹).congr fun m ↦ ?_
    rw [hpow (m + 1) (by omega), ← mul_assoc, inv_mul_cancel₀ hP1_pos.ne', one_mul]
  rw [Real.summable_nat_rpow] at hsum_rpow
  linarith

end SteinKernel

end Papers.arxiv_2512_24128
