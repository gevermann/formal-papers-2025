module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter W. Glynn and Zeyu Zheng, "A Regeneration-based a Posteriori Error Bound for a Markov Chain
Stationary Distribution Truncation Algorithm", arXiv:2505.03157v1,
https://arxiv.org/abs/2505.03157v1. Original paper copyright (c) 2025 Peter W. Glynn and Zeyu Zheng,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# G/M/1 Queue Model, Markov Kernel, and Matrix Counterexample

Formalizes the G/M/1 queueing transition structure from Section 3 (`lines 527–535` and `540`) of
`main.tex` (`arXiv:2505.03157`):

1. **Arrival parameter and Poisson-integral weights**: `gm1Lam` (`201 / 100`) and `gm1Beta`,
   together with strict positivity (`gm1Beta_pos`), the integration-by-parts recurrence
   (`gm1Beta_zero`, `gm1Beta_succ`), strict monotonicity (`strictAnti_gm1Beta`), and the strict
   sub-unity partial-sum bound `sum_gm1Beta_lt_one`.
2. **Repaired G/M/1 transition matrix and kernel**: `gm1Matrix` (with transition index
   `\beta_{x + 1 - y}` for `1 ≤ y ≤ x + 1`), row-finiteness (`isRowFiniteMatrix_gm1Matrix`),
   row stochasticity (`isStochasticMatrix_gm1Matrix`), and the Markov kernel `gm1Kernel` with
   `isMarkovKernel_gm1Kernel`, `instIsMarkovKernelGm1Kernel`, `isIrreducible_gm1Kernel`, and
   `instIsIrreducibleGm1Kernel`.
3. **Raw typeset matrix counterexample**: `gm1RawMatrix` (with the literal `\beta_{x + y - 1}`
   index), proving row `1` sums strictly below `1` (`tsum_gm1RawMatrix_one_lt_one`) and hence
   `not_isStochasticMatrix_gm1RawMatrix`.

Moment bounds, Foster–Lyapunov drift, positive recurrence, exterior boundaries, and Assumption 1
admissibility for `gm1Kernel` are established in `Papers.«arxiv-2505.03157».GM1Drift`.

## Main declarations

* `Papers.«arxiv-2505.03157».gm1Lam`, `Papers.«arxiv-2505.03157».gm1Lam_def`,
  `Papers.«arxiv-2505.03157».gm1Lam_pos`, `Papers.«arxiv-2505.03157».gm1Lam_nonneg`.
* `Papers.«arxiv-2505.03157».gm1Beta`, `Papers.«arxiv-2505.03157».gm1Beta_def`,
  `Papers.«arxiv-2505.03157».gm1Beta_pos`, `Papers.«arxiv-2505.03157».gm1Beta_nonneg`,
  `Papers.«arxiv-2505.03157».gm1Beta_zero`, `Papers.«arxiv-2505.03157».gm1Beta_succ`,
  `Papers.«arxiv-2505.03157».gm1Beta_succ_lt`, `Papers.«arxiv-2505.03157».strictAnti_gm1Beta`,
  `Papers.«arxiv-2505.03157».sum_gm1Beta_lt_one`.
* `Papers.«arxiv-2505.03157».gm1Matrix`, `Papers.«arxiv-2505.03157».gm1Matrix_def`,
  `Papers.«arxiv-2505.03157».gm1Matrix_nonneg`,
  `Papers.«arxiv-2505.03157».isRowFiniteMatrix_gm1Matrix`,
  `Papers.«arxiv-2505.03157».isStochasticMatrix_gm1Matrix`, `Papers.«arxiv-2505.03157».gm1Kernel`,
  `Papers.«arxiv-2505.03157».gm1Kernel_def`,
  `Papers.«arxiv-2505.03157».isMarkovKernel_gm1Kernel`,
  `Papers.«arxiv-2505.03157».instIsMarkovKernelGm1Kernel`,
  `Papers.«arxiv-2505.03157».isIrreducible_gm1Kernel`,
  `Papers.«arxiv-2505.03157».instIsIrreducibleGm1Kernel`.
* `Papers.«arxiv-2505.03157».gm1RawMatrix`, `Papers.«arxiv-2505.03157».gm1RawMatrix_def`,
  `Papers.«arxiv-2505.03157».tsum_gm1RawMatrix_one_lt_one`,
  `Papers.«arxiv-2505.03157».not_isStochasticMatrix_gm1RawMatrix`.

## Source correspondence

* Section 3, `lines 527–535` and `540` of `main.tex`
  (`arXiv:2505.03157`).

## Formalization notes

* In `lines 529–533` of `main.tex` (`arXiv:2505.03157`), the
  transition probability for `1 ≤ y ≤ x + 1` is typeset as `\beta_{x + y - 1}` (`gm1RawMatrix`),
  which fails row stochasticity (`not_isStochasticMatrix_gm1RawMatrix`, with row `1` summing to
  `1 - \beta_0 + \beta_2 < 1`). The standard G/M/1 transition index is `\beta_{x + 1 - y}`
  (`gm1Matrix`), which is row-stochastic (`isStochasticMatrix_gm1Matrix`) and agrees with the
  boundary entry `P(a, a + 1) = \beta_0` in `line 540`.
-/

@[expose] public section

namespace Papers.arxiv_2505_03157

open Filter Function MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Set
open scoped BigOperators ENNReal

/-! ### 1. Arrival-rate parameter `gm1Lam` and arrival-count probabilities `gm1Beta` -/

/-- Arrival-rate parameter `\lambda = 2.01` (`201 / 100`) of the G/M/1 queueing example. -/
noncomputable def gm1Lam : ℝ := 201 / 100

/-- Definitional expansion of `gm1Lam`. -/
theorem gm1Lam_def : gm1Lam = 201 / 100 := rfl

/-- Strict positivity of `gm1Lam`. -/
theorem gm1Lam_pos : 0 < gm1Lam := by rw [gm1Lam_def]; norm_num

/-- Nonnegativity of `gm1Lam`. -/
theorem gm1Lam_nonneg : 0 ≤ gm1Lam := gm1Lam_pos.le

private noncomputable abbrev gm1Integrand (i : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ)

private lemma continuous_gm1Integrand (i : ℕ) : Continuous (gm1Integrand i) := by
  fun_prop

private lemma intervalIntegrable_gm1Integrand (i : ℕ) (a b : ℝ) :
    IntervalIntegrable (gm1Integrand i) volume a b :=
  (continuous_gm1Integrand i).intervalIntegrable a b

/-- The `i`-th G/M/1 arrival-count probability
`\beta_i = \lambda^{-1} \int_0^\lambda e^{-t} t^i / i! \, dt`. -/
noncomputable def gm1Beta (i : ℕ) : ℝ :=
  gm1Lam⁻¹ * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ)

/-- Definitional expansion of `gm1Beta`. -/
theorem gm1Beta_def (i : ℕ) :
    gm1Beta i =
      gm1Lam⁻¹ * ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := rfl

/-- Every arrival-count weight `gm1Beta i` is strictly positive. -/
theorem gm1Beta_pos (i : ℕ) : 0 < gm1Beta i := by
  rw [gm1Beta_def]
  refine mul_pos (inv_pos.mpr gm1Lam_pos) ?_
  refine intervalIntegral.integral_pos gm1Lam_pos
    (continuous_gm1Integrand i).continuousOn ?_ ?_
  · intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    positivity
  · refine ⟨gm1Lam, ⟨gm1Lam_nonneg, le_rfl⟩, ?_⟩
    have hlam : 0 < gm1Lam := gm1Lam_pos
    positivity

/-- Every arrival-count weight `gm1Beta i` is nonnegative. -/
theorem gm1Beta_nonneg (i : ℕ) : 0 ≤ gm1Beta i := (gm1Beta_pos i).le

/-- Exact closed form for `gm1Beta 0`: `\lambda^{-1} (1 - e^{-\lambda})`. -/
theorem gm1Beta_zero : gm1Beta 0 = gm1Lam⁻¹ * (1 - Real.exp (-gm1Lam)) := by
  rw [gm1Beta_def]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-s))
        (Real.exp (-t) * t ^ 0 / (Nat.factorial 0 : ℝ)) t := by
    intro t _
    have h : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (-(Real.exp (-t) * -1)) t :=
      (hasDerivAt_neg t).exp.neg
    refine h.congr_deriv ?_
    simp [Nat.factorial_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_gm1Integrand 0 0 gm1Lam)]
  simp [sub_eq_add_neg, add_comm]

/-- Integration-by-parts recurrence for `gm1Beta (i + 1)` via the Fundamental Theorem of
Calculus. -/
theorem gm1Beta_succ (i : ℕ) :
    gm1Beta (i + 1) =
      gm1Beta i -
        gm1Lam⁻¹ * (Real.exp (-gm1Lam) * gm1Lam ^ (i + 1) / (Nat.factorial (i + 1) : ℝ)) := by
  let F : ℝ → ℝ := fun t ↦ -(Real.exp (-t) * t ^ (i + 1) / (Nat.factorial (i + 1) : ℝ))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) gm1Lam,
      HasDerivAt F (gm1Integrand (i + 1) t - gm1Integrand i t) t := by
    intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (i + 1)) (((i + 1 : ℕ) : ℝ) * t ^ i) t :=
      hasDerivAt_pow (i + 1) t
    have hfull : HasDerivAt F
        (-(((-Real.exp (-t)) * t ^ (i + 1) + Real.exp (-t) * (((i + 1 : ℕ) : ℝ) * t ^ i)) /
          (Nat.factorial (i + 1) : ℝ))) t :=
      ((hexp.mul hpow).div_const (Nat.factorial (i + 1) : ℝ)).neg
    refine hfull.congr_deriv ?_
    change -((-Real.exp (-t) * t ^ (i + 1) + Real.exp (-t) * (((i + 1 : ℕ) : ℝ) * t ^ i)) /
        (Nat.factorial (i + 1) : ℝ)) =
      Real.exp (-t) * t ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) -
        Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ)
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (Nat.factorial i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hsucc_ne : ((i + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
    field_simp
    ring
  have hdiff_int : IntervalIntegrable (fun t ↦ gm1Integrand (i + 1) t - gm1Integrand i t)
      volume 0 gm1Lam :=
    (intervalIntegrable_gm1Integrand (i + 1) 0 gm1Lam).sub
      (intervalIntegrable_gm1Integrand i 0 gm1Lam)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hdiff_int
  rw [intervalIntegral.integral_sub (intervalIntegrable_gm1Integrand (i + 1) 0 gm1Lam)
    (intervalIntegrable_gm1Integrand i 0 gm1Lam)] at hftc
  have hF0 : F 0 = 0 := by simp [F, zero_pow (Nat.succ_ne_zero i)]
  rw [hF0, sub_zero] at hftc
  have hsub : ∫ t in (0 : ℝ)..gm1Lam, gm1Integrand (i + 1) t =
      (∫ t in (0 : ℝ)..gm1Lam, gm1Integrand i t) -
        Real.exp (-gm1Lam) * gm1Lam ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) := by
    dsimp only [F] at hftc
    linarith
  rw [gm1Beta_def, gm1Beta_def]
  change gm1Lam⁻¹ * ∫ t in (0 : ℝ)..gm1Lam, gm1Integrand (i + 1) t =
    gm1Lam⁻¹ * (∫ t in (0 : ℝ)..gm1Lam, gm1Integrand i t) -
      gm1Lam⁻¹ * (Real.exp (-gm1Lam) * gm1Lam ^ (i + 1) / (Nat.factorial (i + 1) : ℝ))
  rw [hsub, mul_sub]

/-- Strict decrease at each step: `gm1Beta (i + 1) < gm1Beta i`. -/
theorem gm1Beta_succ_lt (i : ℕ) : gm1Beta (i + 1) < gm1Beta i := by
  rw [gm1Beta_succ i]
  have hlam : 0 < gm1Lam := gm1Lam_pos
  have hpos : 0 < gm1Lam⁻¹ *
      (Real.exp (-gm1Lam) * gm1Lam ^ (i + 1) / (Nat.factorial (i + 1) : ℝ)) := by positivity
  linarith

/-- The sequence `i ↦ gm1Beta i` is strictly decreasing. -/
theorem strictAnti_gm1Beta : StrictAnti gm1Beta :=
  strictAnti_nat_of_succ_lt gm1Beta_succ_lt

/-- Every finite partial sum `\sum_{i=0}^{x} \beta_i` is strictly less than `1`. -/
theorem sum_gm1Beta_lt_one (x : ℕ) : ∑ i ∈ Finset.range (x + 1), gm1Beta i < 1 := by
  let g : ℝ → ℝ := fun t ↦
    1 - Real.exp (-t) * ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ)
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have hpos_int : 0 < ∫ t in (0 : ℝ)..gm1Lam, g t := by
    refine intervalIntegral.integral_pos gm1Lam_pos hcont.continuousOn ?_ ?_
    · intro t ht
      have hle : ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ) ≤ Real.exp t :=
        Real.sum_le_exp_of_nonneg ht.1.le (x + 1)
      have hmul : Real.exp (-t) *
          ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ) ≤ 1 := by
        calc Real.exp (-t) * ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ)
            ≤ Real.exp (-t) * Real.exp t :=
              mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (-t))
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact sub_nonneg.mpr hmul
    · refine ⟨gm1Lam, ⟨gm1Lam_nonneg, le_rfl⟩, ?_⟩
      have hle2 : ∑ i ∈ Finset.range (x + 2),
          gm1Lam ^ i / (Nat.factorial i : ℝ) ≤ Real.exp gm1Lam :=
        Real.sum_le_exp_of_nonneg gm1Lam_nonneg (x + 2)
      rw [Finset.sum_range_succ] at hle2
      have hlam : 0 < gm1Lam := gm1Lam_pos
      have hrem : 0 < gm1Lam ^ (x + 1) / (Nat.factorial (x + 1) : ℝ) := by positivity
      have hlt : ∑ i ∈ Finset.range (x + 1),
          gm1Lam ^ i / (Nat.factorial i : ℝ) < Real.exp gm1Lam := by linarith
      have hmul : Real.exp (-gm1Lam) *
          ∑ i ∈ Finset.range (x + 1), gm1Lam ^ i / (Nat.factorial i : ℝ) < 1 := by
        calc Real.exp (-gm1Lam) *
              ∑ i ∈ Finset.range (x + 1), gm1Lam ^ i / (Nat.factorial i : ℝ)
            < Real.exp (-gm1Lam) * Real.exp gm1Lam :=
              mul_lt_mul_of_pos_left hlt (Real.exp_pos (-gm1Lam))
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact sub_pos.mpr hmul
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 gm1Lam :=
    continuous_const.intervalIntegrable 0 gm1Lam
  have hint_sum : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) * ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ))
      volume 0 gm1Lam := by
    have hc : Continuous
        (fun t : ℝ ↦ Real.exp (-t) * ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ)) :=
      by fun_prop
    exact hc.intervalIntegrable 0 gm1Lam
  have heval_g : ∫ t in (0 : ℝ)..gm1Lam, g t =
      gm1Lam - ∑ i ∈ Finset.range (x + 1),
        ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := by
    dsimp only [g]
    rw [intervalIntegral.integral_sub hint_const hint_sum, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    have hfun : (fun t : ℝ ↦ Real.exp (-t) *
          ∑ i ∈ Finset.range (x + 1), t ^ i / (Nat.factorial i : ℝ)) =
        fun t ↦ ∑ i ∈ Finset.range (x + 1),
          Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) := by
      ext t
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_div_assoc _ _ _).symm
    rw [hfun, intervalIntegral.integral_finsetSum]
    intro i _
    exact intervalIntegrable_gm1Integrand i 0 gm1Lam
  rw [heval_g] at hpos_int
  have hlt_lam : ∑ i ∈ Finset.range (x + 1),
      ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) < gm1Lam := by
    linarith
  have hmul : gm1Lam⁻¹ * ∑ i ∈ Finset.range (x + 1),
      ∫ t in (0 : ℝ)..gm1Lam, Real.exp (-t) * t ^ i / (Nat.factorial i : ℝ) <
      gm1Lam⁻¹ * gm1Lam :=
    mul_lt_mul_of_pos_left hlt_lam (inv_pos.mpr gm1Lam_pos)
  rw [Finset.mul_sum, inv_mul_cancel₀ gm1Lam_pos.ne'] at hmul
  simpa [gm1Beta_def] using hmul

/-! ### 2. Repaired G/M/1 matrix, Markov kernel, and raw typeset counterexample -/

/-- Repaired G/M/1 transition matrix on `ℕ`:
`P(x, 0) = 1 - \sum_{i=0}^x \beta_i`, `P(x, y) = \beta_{x + 1 - y}` for `1 ≤ y ≤ x + 1`, and
`P(x, y) = 0` for `y > x + 1`. -/
noncomputable def gm1Matrix (x y : ℕ) : ℝ :=
  if y = 0 then 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i
  else if y ≤ x + 1 then gm1Beta (x + 1 - y)
  else 0

/-- Definitional expansion of `gm1Matrix`. -/
theorem gm1Matrix_def (x y : ℕ) :
    gm1Matrix x y =
      if y = 0 then 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i
      else if y ≤ x + 1 then gm1Beta (x + 1 - y)
      else 0 := rfl

/-- Evaluation of `gm1Matrix` at target state `0`. -/
@[simp, grind =]
theorem gm1Matrix_zero (x : ℕ) :
    gm1Matrix x 0 = 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i := by
  rw [gm1Matrix_def, ite_eq_left rfl]

/-- Evaluation of `gm1Matrix` on `1 ≤ y ≤ x + 1`. -/
@[simp, grind =]
theorem gm1Matrix_of_pos_le {x y : ℕ} (hy0 : 0 < y) (hyx : y ≤ x + 1) :
    gm1Matrix x y = gm1Beta (x + 1 - y) := by
  rw [gm1Matrix_def, ite_eq_right hy0.ne', ite_eq_left hyx]

/-- Evaluation of `gm1Matrix` above the upward jump cutoff `y > x + 1`. -/
@[simp, grind =]
theorem gm1Matrix_of_gt {x y : ℕ} (hyx : x + 1 < y) : gm1Matrix x y = 0 := by
  have hy0 : y ≠ 0 := by omega
  have hle : ¬ y ≤ x + 1 := not_le.mpr hyx
  rw [gm1Matrix_def, ite_eq_right hy0, ite_eq_right hle]

/-- Single-step upward transition entry `gm1Matrix x (x + 1) = gm1Beta 0`. -/
theorem gm1Matrix_succ_self (x : ℕ) : gm1Matrix x (x + 1) = gm1Beta 0 := by
  rw [gm1Matrix_of_pos_le (Nat.succ_pos x) le_rfl, Nat.sub_self]

/-- Strict positivity of the reset probability `gm1Matrix x 0`. -/
theorem gm1Matrix_zero_pos (x : ℕ) : 0 < gm1Matrix x 0 := by
  rw [gm1Matrix_zero]
  exact sub_pos.mpr (sum_gm1Beta_lt_one x)

/-- Strict positivity of the single-step upward transition `gm1Matrix x (x + 1)`. -/
theorem gm1Matrix_succ_self_pos (x : ℕ) : 0 < gm1Matrix x (x + 1) := by
  rw [gm1Matrix_succ_self]
  exact gm1Beta_pos 0

/-- Every entry of `gm1Matrix` is nonnegative. -/
theorem gm1Matrix_nonneg (x y : ℕ) : 0 ≤ gm1Matrix x y := by
  by_cases hy0 : y = 0
  · subst hy0; exact (gm1Matrix_zero_pos x).le
  · by_cases hyx : y ≤ x + 1
    · rw [gm1Matrix_of_pos_le (Nat.pos_of_ne_zero hy0) hyx]
      exact gm1Beta_nonneg _
    · rw [gm1Matrix_of_gt (lt_of_not_ge hyx)]

/-- Every row of `gm1Matrix` has finite support (contained in `Finset.range (x + 2)`). -/
theorem isRowFiniteMatrix_gm1Matrix : IsRowFiniteMatrix gm1Matrix := by
  rw [isRowFiniteMatrix_iff]
  intro x
  refine (Finset.range (x + 2)).finite_toSet.subset fun y hy ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  exact hy (gm1Matrix_of_gt (by omega))

/-- Finite row sum of `gm1Matrix x` over `Finset.range (x + 2)` equals `1`. -/
theorem gm1Matrix_row_sum (x : ℕ) : ∑ y ∈ Finset.range (x + 2), gm1Matrix x y = 1 := by
  rw [show x + 2 = x + 1 + 1 from rfl, Finset.sum_range_succ', gm1Matrix_zero]
  have hsucc : ∑ k ∈ Finset.range (x + 1), gm1Matrix x (k + 1) =
      ∑ i ∈ Finset.range (x + 1), gm1Beta i := by
    have hcongr : ∑ k ∈ Finset.range (x + 1), gm1Matrix x (k + 1) =
        ∑ k ∈ Finset.range (x + 1), gm1Beta (x + 1 - 1 - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [gm1Matrix_of_pos_le (Nat.succ_pos k) (by omega)]
      congr 1
      omega
    rw [hcongr, Finset.sum_range_reflect]
  rw [hsucc]
  ring

/-- The repaired G/M/1 matrix `gm1Matrix` is row-stochastic. -/
theorem isStochasticMatrix_gm1Matrix : IsStochasticMatrix gm1Matrix := by
  rw [isStochasticMatrix_iff]
  refine ⟨gm1Matrix_nonneg, fun x ↦ ?_⟩
  have hzero : ∀ y ∉ Finset.range (x + 2), gm1Matrix x y = 0 := fun y hy ↦
    gm1Matrix_of_gt (by rw [Finset.mem_range, not_lt] at hy; omega)
  refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
  rw [tsum_eq_sum hzero, gm1Matrix_row_sum x]

/-- Markov transition kernel `Kernel ℕ ℕ` induced by `gm1Matrix`. -/
noncomputable def gm1Kernel : Kernel ℕ ℕ :=
  transitionKernelOfMatrix gm1Matrix

/-- Definitional expansion of `gm1Kernel`. -/
theorem gm1Kernel_def : gm1Kernel = transitionKernelOfMatrix gm1Matrix := rfl

/-- Singleton evaluation of `gm1Kernel`. -/
@[simp, grind =]
theorem gm1Kernel_apply_singleton (x y : ℕ) :
    gm1Kernel x {y} = ENNReal.ofReal (gm1Matrix x y) := by
  rw [gm1Kernel_def, transitionKernelOfMatrix_apply_singleton]

/-- `gm1Kernel` is a Markov kernel. -/
theorem isMarkovKernel_gm1Kernel : IsMarkovKernel gm1Kernel := by
  rw [gm1Kernel_def]
  exact isMarkovKernel_transitionKernelOfMatrix isStochasticMatrix_gm1Matrix

/-- Typeclass instance witnessing that `gm1Kernel` is a Markov kernel. -/
instance instIsMarkovKernelGm1Kernel : IsMarkovKernel gm1Kernel :=
  isMarkovKernel_gm1Kernel

/-- `gm1Kernel` is irreducible with respect to counting measure on `ℕ`. -/
theorem isIrreducible_gm1Kernel : gm1Kernel.IsIrreducible Measure.count := by
  rw [isIrreducible_count_iff_forall_reaches]
  have htoZero : ∀ u : ℕ, gm1Kernel.Reaches u 0 := fun u ↦
    reaches_of_pos (by
      rw [gm1Kernel_apply_singleton, ENNReal.ofReal_pos]
      exact gm1Matrix_zero_pos u)
  have hstep : ∀ u : ℕ, gm1Kernel.Reaches u (u + 1) := fun u ↦
    reaches_of_pos (by
      rw [gm1Kernel_apply_singleton, ENNReal.ofReal_pos]
      exact gm1Matrix_succ_self_pos u)
  have hfromZero : ∀ y : ℕ, gm1Kernel.Reaches 0 y := by
    intro y
    induction y with
    | zero => exact Reaches.refl 0
    | succ y ih => exact ih.trans (hstep y)
  intro x y
  exact (htoZero x).trans (hfromZero y)

/-- Typeclass instance witnessing `Measure.count`-irreducibility of `gm1Kernel`. -/
instance instIsIrreducibleGm1Kernel : gm1Kernel.IsIrreducible Measure.count :=
  isIrreducible_gm1Kernel

/-- Raw typeset G/M/1 transition matrix using `\beta_{x + y - 1}` for `1 ≤ y ≤ x + 1`. -/
noncomputable def gm1RawMatrix (x y : ℕ) : ℝ :=
  if y = 0 then 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i
  else if y ≤ x + 1 then gm1Beta (x + y - 1)
  else 0

/-- Definitional expansion of `gm1RawMatrix`. -/
theorem gm1RawMatrix_def (x y : ℕ) :
    gm1RawMatrix x y =
      if y = 0 then 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i
      else if y ≤ x + 1 then gm1Beta (x + y - 1)
      else 0 := rfl

/-- Evaluation of `gm1RawMatrix` at target state `0`. -/
@[simp, grind =]
theorem gm1RawMatrix_zero (x : ℕ) :
    gm1RawMatrix x 0 = 1 - ∑ i ∈ Finset.range (x + 1), gm1Beta i := by
  rw [gm1RawMatrix_def, ite_eq_left rfl]

/-- Evaluation of `gm1RawMatrix` on `1 ≤ y ≤ x + 1`. -/
@[simp, grind =]
theorem gm1RawMatrix_of_pos_le {x y : ℕ} (hy0 : 0 < y) (hyx : y ≤ x + 1) :
    gm1RawMatrix x y = gm1Beta (x + y - 1) := by
  rw [gm1RawMatrix_def, ite_eq_right hy0.ne', ite_eq_left hyx]

/-- Evaluation of `gm1RawMatrix` above `x + 1`. -/
@[simp, grind =]
theorem gm1RawMatrix_of_gt {x y : ℕ} (hyx : x + 1 < y) : gm1RawMatrix x y = 0 := by
  have hy0 : y ≠ 0 := by omega
  have hle : ¬ y ≤ x + 1 := not_le.mpr hyx
  rw [gm1RawMatrix_def, ite_eq_right hy0, ite_eq_right hle]

/-- Row `1` of `gm1RawMatrix` has total sum `1 - \beta_0 + \beta_2 < 1`. -/
theorem tsum_gm1RawMatrix_one_lt_one : ∑' y : ℕ, gm1RawMatrix 1 y < 1 := by
  have hzero : ∀ y ∉ Finset.range 3, gm1RawMatrix 1 y = 0 := fun y hy ↦
    gm1RawMatrix_of_gt (by rw [Finset.mem_range, not_lt] at hy; omega)
  rw [tsum_eq_sum hzero]
  have hsum : ∑ y ∈ Finset.range 3, gm1RawMatrix 1 y = 1 - gm1Beta 0 + gm1Beta 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [gm1RawMatrix_zero, gm1RawMatrix_of_pos_le zero_lt_one (by decide),
      gm1RawMatrix_of_pos_le (by decide) (by decide)]
    simp [Finset.sum_range_succ]
    ring
  rw [hsum]
  have hlt : gm1Beta 2 < gm1Beta 0 := (gm1Beta_succ_lt 1).trans (gm1Beta_succ_lt 0)
  linarith

/-- The raw typeset matrix `gm1RawMatrix` is not row-stochastic. -/
theorem not_isStochasticMatrix_gm1RawMatrix : ¬ IsStochasticMatrix gm1RawMatrix :=
  fun h ↦ tsum_gm1RawMatrix_one_lt_one.ne (h.tsum_eq_one 1)

end Papers.arxiv_2505_03157
