module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Volkov, Oleksandr Volkov, Nataliia
   Voinalovych, "Mixed exponential statistical structures and their approximation operators",
   arXiv:2512.07870, https://arxiv.org/abs/2512.07870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07870.ExamplesH
public import Papers.arxiv_2512_07870.StructureB

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Statistical Structures of Phillips Type (`arXiv:2512.07870`, Section 3)

Formalizes the definitions, linearity/positivity/monotonicity properties, first moment `α(x)`,
and central moments `μ_m(x)` of Section 3 ("Structures of Phillips Type", `matstud__6_.tex:381-405`)
of Volkov, Volkov, and Voinalovych (2025):
- Phillips-type mixed densities `p_n(x, t) = ∑_{k=0}^∞ b_{n,k}(x) h_{n,k}(t)` and linear positive
  operators `P_n(f, x)` (`phillipsDensity`, `phillipsOp`, eq. `(7)`),
- expectation `α(x) = (n x + b) / (n - 2 a)` for quadratic `h(t) = a t^2 + b t + c`
  (`phillipsMean`, `phillipsOp_id_eq`),
- central moments `μ_m(x)` and base cases `μ_0(x) = 1`, `μ_1(x) = 0` (`phillipsCentralMoment`,
  `phillipsCentralMoment_zero`, `phillipsCentralMoment_one_quadratic`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2512_07870

open scoped Topology

public section

/-! ### Phillips-Type Density and Operator (`arXiv:2512.07870`, Section 3, eq. `(7)`) -/

/-- Mixed Phillips-type probability density `p_n(x, t) = ∑_{k=0}^∞ b_{n,k}(x) h_{n,k}(t)`
(`arXiv:2512.07870`, Section 3, Definition). -/
noncomputable def phillipsDensity (B : StatisticalStructureB) (H : StatisticalStructureH)
    (n : ℕ) (x t : ℝ) : ℝ :=
  ∑' k : ℕ, B.prob n k x * H.density n k t

/-- Definitional unfolding of `phillipsDensity`. -/
theorem phillipsDensity_def (B : StatisticalStructureB) (H : StatisticalStructureH)
    (n : ℕ) (x t : ℝ) :
    phillipsDensity B H n x t = ∑' k : ℕ, B.prob n k x * H.density n k t := by
  rw [phillipsDensity]

/-- Linear positive Phillips-type approximation operator
`P_n(f, x) = ∑_{k=0}^∞ b_{n,k}(x) ∫_{-∞}^∞ f(t) h_{n,k}(t) dt`
(`arXiv:2512.07870`, Section 3, eq. `(7)`). -/
noncomputable def phillipsOp (B : StatisticalStructureB) (H : StatisticalStructureH)
    (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, B.prob n k x * ∫ t : ℝ, f t * H.density n k t

/-- Definitional unfolding of `phillipsOp`. -/
theorem phillipsOp_def (B : StatisticalStructureB) (H : StatisticalStructureH)
    (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    phillipsOp B H n f x = ∑' k : ℕ, B.prob n k x * ∫ t : ℝ, f t * H.density n k t := by
  rw [phillipsOp]

/-- Non-negativity of the Phillips-type density `p_n(x, t) ≥ 0`. -/
theorem phillipsDensity_nonneg (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain) (t : ℝ) :
    0 ≤ phillipsDensity B H n x t := by
  rw [phillipsDensity_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (B.prob_nonneg hnB hx) (H.density_nonneg hnH)

/-- Positivity (non-negativity preservation) of the Phillips-type operator `P_n(f, x) ≥ 0`
for `f ≥ 0` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_nonneg (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ f t) :
    0 ≤ phillipsOp B H n f x := by
  rw [phillipsOp_def]
  exact tsum_nonneg fun k ↦ mul_nonneg (B.prob_nonneg hnB hx)
    (MeasureTheory.integral_nonneg fun t ↦ mul_nonneg (hf t) (H.density_nonneg hnH))

/-- Additivity `P_n(f + g, x) = P_n(f, x) + P_n(g, x)` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_add (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} {f g : ℝ → ℝ}
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t))
    (hg_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ g t * H.density n k t))
    (hf_sum : Summable (fun k ↦ B.prob n k x * ∫ t, f t * H.density n k t))
    (hg_sum : Summable (fun k ↦ B.prob n k x * ∫ t, g t * H.density n k t)) :
    phillipsOp B H n (fun t ↦ f t + g t) x = phillipsOp B H n f x + phillipsOp B H n g x := by
  rw [phillipsOp_def, phillipsOp_def, phillipsOp_def, ← hf_sum.tsum_add hg_sum]
  refine tsum_congr fun k ↦ ?_
  rcases hvalid k with hp | hk
  · simp [hp]
  · have hfn : (fun t ↦ (f t + g t) * H.density n k t) =
        fun t ↦ f t * H.density n k t + g t * H.density n k t := by ext t; ring
    rw [hfn, MeasureTheory.integral_add (hf_int k hk) (hg_int k hk), mul_add]

/-- Subtraction `P_n(f - g, x) = P_n(f, x) - P_n(g, x)` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_sub (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} {f g : ℝ → ℝ}
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t))
    (hg_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ g t * H.density n k t))
    (hf_sum : Summable (fun k ↦ B.prob n k x * ∫ t, f t * H.density n k t))
    (hg_sum : Summable (fun k ↦ B.prob n k x * ∫ t, g t * H.density n k t)) :
    phillipsOp B H n (fun t ↦ f t - g t) x = phillipsOp B H n f x - phillipsOp B H n g x := by
  rw [phillipsOp_def, phillipsOp_def, phillipsOp_def, ← hf_sum.tsum_sub hg_sum]
  refine tsum_congr fun k ↦ ?_
  rcases hvalid k with hp | hk
  · simp [hp]
  · have hfn : (fun t ↦ (f t - g t) * H.density n k t) =
        fun t ↦ f t * H.density n k t - g t * H.density n k t := by ext t; ring
    rw [hfn, MeasureTheory.integral_sub (hf_int k hk) (hg_int k hk), mul_sub]

/-- Scalar homogeneity `P_n(c • f, x) = c * P_n(f, x)` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_const_mul (B : StatisticalStructureB) (H : StatisticalStructureH)
    (n : ℕ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    phillipsOp B H n (fun t ↦ c * f t) x = c * phillipsOp B H n f x := by
  rw [phillipsOp_def, phillipsOp_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfn : (fun t ↦ c * f t * H.density n k t) = fun t ↦ c * (f t * H.density n k t) := by
    ext t; ring
  rw [hfn, MeasureTheory.integral_const_mul]; ring

/-- Action on constants `P_n(fun _ ↦ c, x) = c` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_const (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) (c : ℝ) :
    phillipsOp B H n (fun _ ↦ c) x = c := by
  rw [phillipsOp_def]
  have hterm : (fun k ↦ B.prob n k x * ∫ t : ℝ, c * H.density n k t) =
      fun k ↦ c * B.prob n k x := by
    ext k
    rcases hvalid k with hp | hk
    · simp [hp]
    · rw [MeasureTheory.integral_const_mul, H.integral_density_eq_one hnH hk]; ring
  rw [hterm, tsum_mul_left, (B.hasSum_prob_one hnB hx).tsum_eq, mul_one]

/-- Reproduction of constants `P_n(1, x) = 1` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_one (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) :
    phillipsOp B H n (fun _ ↦ (1 : ℝ)) x = 1 :=
  phillipsOp_const B H hnB hnH hx hvalid 1

/-- Monotonicity `P_n(f, x) ≤ P_n(g, x)` whenever `f ≤ g` (`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_mono (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    {f g : ℝ → ℝ} (hfg : ∀ t : ℝ, f t ≤ g t)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t))
    (hg_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ g t * H.density n k t))
    (hf_sum : Summable (fun k ↦ B.prob n k x * ∫ t, f t * H.density n k t))
    (hg_sum : Summable (fun k ↦ B.prob n k x * ∫ t, g t * H.density n k t)) :
    phillipsOp B H n f x ≤ phillipsOp B H n g x := by
  rw [phillipsOp_def, phillipsOp_def]
  refine hf_sum.tsum_le_tsum (fun k ↦ ?_) hg_sum
  rcases hvalid k with hp | hk
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left
      (MeasureTheory.integral_mono (hf_int k hk) (hg_int k hk) fun t ↦
        mul_le_mul_of_nonneg_right (hfg t) (H.density_nonneg hnH))
      (B.prob_nonneg hnB hx)

/-- Total integral of the Phillips-type density `∫_{-∞}^∞ p_n(x, t) dt = 1`
(`arXiv:2512.07870`, Section 3). -/
theorem integral_phillipsDensity_eq_one (B : StatisticalStructureB) (H : StatisticalStructureH)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) :
    ∫ t : ℝ, phillipsDensity B H n x t = 1 := by
  have hint : ∀ k : ℕ, MeasureTheory.Integrable (fun t : ℝ ↦ B.prob n k x * H.density n k t) := by
    intro k
    rcases hvalid k with hp | hk
    · simp [hp]
    · exact (H.integrable_density hnH hk).const_mul _
  have hnorm : Summable (fun k : ℕ ↦ ∫ t : ℝ, ‖B.prob n k x * H.density n k t‖) := by
    have hfn : (fun k : ℕ ↦ ∫ t : ℝ, ‖B.prob n k x * H.density n k t‖) =
        fun k ↦ B.prob n k x := by
      ext k
      have hnn : ∀ t : ℝ, ‖B.prob n k x * H.density n k t‖ = B.prob n k x * H.density n k t := by
        intro t
        rw [Real.norm_of_nonneg (mul_nonneg (B.prob_nonneg hnB hx) (H.density_nonneg hnH))]
      simp_rw [hnn, MeasureTheory.integral_const_mul]
      rcases hvalid k with hp | hk
      · simp [hp]
      · rw [H.integral_density_eq_one hnH hk, mul_one]
    rw [hfn]
    exact (B.hasSum_prob_one hnB hx).summable
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm
  have hsum_k : (∑' k : ℕ, ∫ t : ℝ, B.prob n k x * H.density n k t) = 1 := by
    have hfn : (fun k : ℕ ↦ ∫ t : ℝ, B.prob n k x * H.density n k t) = fun k ↦ B.prob n k x := by
      ext k
      rw [MeasureTheory.integral_const_mul]
      rcases hvalid k with hp | hk
      · simp [hp]
      · rw [H.integral_density_eq_one hnH hk, mul_one]
    rw [hfn]
    exact (B.hasSum_prob_one hnB hx).tsum_eq
  simp_rw [phillipsDensity_def]; rw [← hswap, hsum_k]

/-- Expectation representation `∫_{-∞}^∞ f(t) p_n(x, t) dt = P_n(f, x)`
(`arXiv:2512.07870`, Section 3, eq. `(7)`). -/
theorem integral_mul_phillipsDensity_eq_phillipsOp (B : StatisticalStructureB)
    (H : StatisticalStructureH) {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n)
    (hx : x ∈ B.domain) (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) (f : ℝ → ℝ)
    (hf_int : ∀ k, H.validIndex n k → MeasureTheory.Integrable (fun t ↦ f t * H.density n k t))
    (hf_abs_sum : Summable (fun k ↦ B.prob n k x * ∫ t, |f t| * H.density n k t)) :
    ∫ t : ℝ, f t * phillipsDensity B H n x t = phillipsOp B H n f x := by
  have hint : ∀ k : ℕ,
      MeasureTheory.Integrable (fun t : ℝ ↦ B.prob n k x * (f t * H.density n k t)) := by
    intro k
    rcases hvalid k with hp | hk
    · simp [hp]
    · exact (hf_int k hk).const_mul _
  have hnorm : Summable (fun k : ℕ ↦ ∫ t : ℝ, ‖B.prob n k x * (f t * H.density n k t)‖) := by
    have hfn : (fun k : ℕ ↦ ∫ t : ℝ, ‖B.prob n k x * (f t * H.density n k t)‖) =
        fun k ↦ B.prob n k x * ∫ t : ℝ, |f t| * H.density n k t := by
      ext k
      have hnn : ∀ t : ℝ, ‖B.prob n k x * (f t * H.density n k t)‖ =
          B.prob n k x * (|f t| * H.density n k t) := by
        intro t
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (B.prob_nonneg hnB hx),
          abs_of_nonneg (H.density_nonneg hnH)]
      simp_rw [hnn, MeasureTheory.integral_const_mul]
    rw [hfn]
    exact hf_abs_sum
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hint hnorm
  have hpoint : (fun t : ℝ ↦ f t * phillipsDensity B H n x t) =
      fun t ↦ ∑' k : ℕ, B.prob n k x * (f t * H.density n k t) := by
    ext t
    rw [phillipsDensity_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ by ring
  rw [hpoint, ← hswap, phillipsOp_def]
  refine tsum_congr fun k ↦ ?_
  rw [MeasureTheory.integral_const_mul]

/-! ### Expectation `α(x)` for Quadratic Structures **H** (`arXiv:2512.07870`, Section 3) -/

/-- Expectation `α(x) = (n x + b) / (n - 2 a)` of the Phillips-type structure when
`h(t) = a t^2 + b t + c` (`arXiv:2512.07870`, Section 3). -/
noncomputable def phillipsMean (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)

/-- Definitional unfolding of `phillipsMean`. -/
theorem phillipsMean_def (a b : ℝ) (n : ℕ) (x : ℝ) :
    phillipsMean a b n x = ((n : ℝ) * x + b) / ((n : ℝ) - 2 * a) := by
  rw [phillipsMean]

/-- Constant derivative `α'(x) = n / (n - 2 a)` of `phillipsMean`. -/
noncomputable def phillipsMeanDeriv (a : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / ((n : ℝ) - 2 * a)

/-- Definitional unfolding of `phillipsMeanDeriv`. -/
theorem phillipsMeanDeriv_def (a : ℝ) (n : ℕ) :
    phillipsMeanDeriv a n = (n : ℝ) / ((n : ℝ) - 2 * a) := by
  rw [phillipsMeanDeriv]

/-- Pointwise differentiability `HasDerivAt (phillipsMean a b n) (phillipsMeanDeriv a n) x`. -/
theorem hasDerivAt_phillipsMean (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (phillipsMean a b n) (phillipsMeanDeriv a n) x := by
  have hnum : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t + b) (n : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).add_const b
  convert hnum.div_const ((n : ℝ) - 2 * a) using 1
  · ext t; rw [phillipsMean_def]
  · rw [phillipsMeanDeriv_def]

private theorem summable_phillips_id (B : StatisticalStructureB) (H : StatisticalStructureH)
    {a b c : ℝ} (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) (hna : (n : ℝ) - 2 * a ≠ 0) :
    Summable (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, id t * H.density n k t) := by
  have hterm : (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, id t * H.density n k t) =
      fun k : ℕ ↦ (((k : ℝ) - (n : ℝ) * x) * B.prob n k x) / ((n : ℝ) - 2 * a) +
        (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) * B.prob n k x := by
    ext k
    rcases hvalid k with hp | hk
    · simp [hp]
    · have hmom : (∫ t : ℝ, id t * H.density n k t) = ((k : ℝ) + b) / ((n : ℝ) - 2 * a) := by
        simpa [id, initialMomentH_def] using initialMomentH_eq H hcov hnH hk hna
      rw [hmom]; field_simp [hna]; ring
  rw [hterm]
  exact (((B.summable_moment hnB hx 1).congr fun k ↦ by ring).div_const _).add
    ((B.hasSum_prob_one hnB hx).summable.mul_left _)

/-- First moment `P_n(id, x) = (n x + b) / (n - 2 a)` for quadratic `h(t) = a t^2 + b t + c`
(`arXiv:2512.07870`, Section 3). -/
theorem phillipsOp_id_eq (B : StatisticalStructureB) (H : StatisticalStructureH) {a b c : ℝ}
    (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) (hna : (n : ℝ) - 2 * a ≠ 0) :
    phillipsOp B H n id x = phillipsMean a b n x := by
  rw [phillipsOp_def, phillipsMean_def]
  have hterm : (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, id t * H.density n k t) =
      fun k : ℕ ↦ (((k : ℝ) - (n : ℝ) * x) * B.prob n k x) / ((n : ℝ) - 2 * a) +
        (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) * B.prob n k x := by
    ext k
    rcases hvalid k with hp | hk
    · simp [hp]
    · have hmom : (∫ t : ℝ, id t * H.density n k t) = ((k : ℝ) + b) / ((n : ℝ) - 2 * a) := by
        simpa [id, initialMomentH_def] using initialMomentH_eq H hcov hnH hk hna
      rw [hmom]; field_simp [hna]; ring
  have hs1 : Summable
      (fun k : ℕ ↦ (((k : ℝ) - (n : ℝ) * x) * B.prob n k x) / ((n : ℝ) - 2 * a)) :=
    ((B.summable_moment hnB hx 1).congr fun k ↦ by ring).div_const _
  have hs2 : Summable (fun k : ℕ ↦ (((n : ℝ) * x + b) / ((n : ℝ) - 2 * a)) * B.prob n k x) :=
    (B.hasSum_prob_one hnB hx).summable.mul_left _
  rw [hterm, hs1.tsum_add hs2, tsum_div_const, B.tsum_sub_mul_prob hnB hx, zero_div, zero_add,
    tsum_mul_left, (B.hasSum_prob_one hnB hx).tsum_eq, mul_one]

/-! ### Central Moments `μ_m(x)` (`arXiv:2512.07870`, Section 3) -/

/-- `m`-th central moment `μ_m(x) = ∑_{k=0}^∞ b_{n,k}(x) ∫_{-∞}^∞ (t - α(x))^m h_{n,k}(t) dt`
of a Phillips-type structure (`arXiv:2512.07870`, Section 3). -/
noncomputable def phillipsCentralMoment (B : StatisticalStructureB) (H : StatisticalStructureH)
    (α : ℝ → ℝ) (n m : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t

/-- Definitional unfolding of `phillipsCentralMoment`. -/
theorem phillipsCentralMoment_def (B : StatisticalStructureB) (H : StatisticalStructureH)
    (α : ℝ → ℝ) (n m : ℕ) (x : ℝ) :
    phillipsCentralMoment B H α n m x =
      ∑' k : ℕ, B.prob n k x * ∫ t : ℝ, (t - α x) ^ m * H.density n k t := by
  rw [phillipsCentralMoment]

/-- Operator representation `μ_m(x) = P_n((· - α(x))^m, x)`. -/
theorem phillipsCentralMoment_eq_phillipsOp (B : StatisticalStructureB) (H : StatisticalStructureH)
    (α : ℝ → ℝ) (n m : ℕ) (x : ℝ) :
    phillipsCentralMoment B H α n m x = phillipsOp B H n (fun t ↦ (t - α x) ^ m) x := by
  rw [phillipsCentralMoment_def, phillipsOp_def]

/-- Zeroth central moment `μ_0(x) = 1` (`arXiv:2512.07870`, Section 3, eq. `(8)`). -/
theorem phillipsCentralMoment_zero (B : StatisticalStructureB) (H : StatisticalStructureH)
    (α : ℝ → ℝ) {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) :
    phillipsCentralMoment B H α n 0 x = 1 := by
  rw [phillipsCentralMoment_eq_phillipsOp]
  simpa using phillipsOp_one B H hnB hnH hx hvalid

/-- First central moment `μ_1(x) = P_n(id, x) - α(x)`. -/
theorem phillipsCentralMoment_one_eq (B : StatisticalStructureB) (H : StatisticalStructureH)
    (α : ℝ → ℝ) {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k)
    (hid_sum : Summable (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, id t * H.density n k t)) :
    phillipsCentralMoment B H α n 1 x = phillipsOp B H n id x - α x := by
  rw [phillipsCentralMoment_eq_phillipsOp]
  have hfn : (fun t : ℝ ↦ (t - α x) ^ 1) = fun t ↦ id t - α x := by ext t; simp
  have hconst_sum : Summable (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, α x * H.density n k t) := by
    have hconst : (fun k : ℕ ↦ B.prob n k x * ∫ t : ℝ, α x * H.density n k t) =
        fun k : ℕ ↦ α x * B.prob n k x := by
      ext k
      rcases hvalid k with hp | hk
      · simp [hp]
      · rw [MeasureTheory.integral_const_mul, H.integral_density_eq_one hnH hk]; ring
    rw [hconst]; exact (B.hasSum_prob_one hnB hx).summable.mul_left _
  rw [hfn, phillipsOp_sub B H hvalid
      (fun k hk ↦ by simpa [id] using H.integrable_mul_density hnH hk)
      (fun k hk ↦ (H.integrable_density hnH hk).const_mul _) hid_sum hconst_sum,
    phillipsOp_const B H hnB hnH hx hvalid]

/-- Vanishing first central moment `μ_1(x) = 0` for `α(x) = (n x + b) / (n - 2 a)`
(`arXiv:2512.07870`, Section 3, eq. `(8)`). -/
theorem phillipsCentralMoment_one_quadratic (B : StatisticalStructureB) (H : StatisticalStructureH)
    {a b c : ℝ} (hcov : ∀ t ∈ H.support, H.covChar t = a * t ^ 2 + b * t + c)
    {n : ℕ} {x : ℝ} (hnB : 1 ≤ n) (hnH : H.minOrder ≤ n) (hx : x ∈ B.domain)
    (hvalid : ∀ k, B.prob n k x = 0 ∨ H.validIndex n k) (hna : (n : ℝ) - 2 * a ≠ 0) :
    phillipsCentralMoment B H (phillipsMean a b n) n 1 x = 0 := by
  rw [phillipsCentralMoment_one_eq B H (phillipsMean a b n) hnB hnH hx hvalid
      (summable_phillips_id B H hcov hnB hnH hx hvalid hna),
    phillipsOp_id_eq B H hcov hnB hnH hx hvalid hna, sub_self]

end

end Papers.arxiv_2512_07870
