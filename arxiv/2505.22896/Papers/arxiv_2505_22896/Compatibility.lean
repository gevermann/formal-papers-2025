module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22896.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Compatibility with Classical Integration by Parts

Formalizes Section 3.1 of R. D. George and C. Vignat, "Exploring Integration by Differentiation"
(`arXiv:2505.22896`, `paper2.tex:305-351`), verifying
compatibility with integration by parts via the commutator identity
`f(-∂_y)(y e^{-xy}) = -∂_x(f(-∂_y) e^{-xy}) = -e^{-xy}(f'(x) - y f(x))`, finite-interval
Laplace IBP + `y → 0` limit, and half-line `(0, ∞)` Laplace IBP + `y → 0⁺` limit.
(Section 3.2 change-of-variables compatibility is formalized in `ChangeOfVariables.lean`.)

## Main declarations

* `Papers.«arxiv-2505.22896».pseudoDiffOp_mul_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».neg_deriv_pseudoDiffOp_exp_neg_mul`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_mul_exp_neg_mul_eq_neg_deriv`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_mul_exp_neg_mul_of_summable`
* `Papers.«arxiv-2505.22896».laplace_Icc_ibp_inner`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Icc_boundary`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Icc_interior`,
  `Papers.«arxiv-2505.22896».laplace_Icc_ibp_compatibility`,
  `Papers.«arxiv-2505.22896».intervalIntegral_ibp_of_pseudoDiffOp`
* `Papers.«arxiv-2505.22896».laplace_Ioi_ibp_inner`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Ioi_boundary`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_laplace_Ioi_interior`,
  `Papers.«arxiv-2505.22896».laplace_Ioi_ibp_compatibility`,
  `Papers.«arxiv-2505.22896».integral_Ioi_ibp_of_pseudoDiffOp`
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Interval Nat

/-! ### Operator linearity and the commutator identity -/

section OperatorCommutator

private lemma hasDerivAt_exp_neg_mul (x y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y))) (-y * Real.exp (-(x * y))) x := by
  simpa [neg_mul, mul_comm] using ((hasDerivAt_id x).mul_const y).neg.exp

private lemma pseudoDiffOp_neg (c : ℕ → ℝ) (Φ : ℝ → ℝ) (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ -Φ u) y = -pseudoDiffOp c Φ y := by
  simp only [pseudoDiffOp_apply, smul_eq_mul, iteratedDeriv_fun_neg, mul_neg, tsum_neg]

private lemma pseudoDiffOp_const_add {c : ℕ → ℝ} (C : ℝ) {J : ℝ → ℝ} {y : ℝ}
    (hJ : Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n J y)) :
    pseudoDiffOp c (fun u : ℝ ↦ C + J u) y = c 0 * C + pseudoDiffOp c J y := by
  have hiter : ∀ n : ℕ, iteratedDeriv n (fun u : ℝ ↦ C + J u) y =
      (if n = 0 then C else 0) + iteratedDeriv n J y := by
    intro n; cases n with
    | zero => simp
    | succ k =>
      have hd : deriv (fun u : ℝ ↦ C + J u) = deriv J := deriv_const_add' C
      simp [iteratedDeriv_succ', hd]
  have hC : Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * if n = 0 then C else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.notMem_singleton.mp hn]
  simp only [pseudoDiffOp_apply, smul_eq_mul, hiter, mul_add, hC.tsum_add hJ]
  rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
  simp

private lemma pseudoDiffOp_add_of_ball {c : ℕ → ℝ} {Φ Ψ : ℝ → ℝ} {y₀ ε y : ℝ}
    (hy : y ∈ Metric.ball y₀ ε)
    (hΦ : Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n Φ y))
    (hΨ : Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n Ψ y))
    (hdΦ : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      HasDerivAt (iteratedDeriv n Φ) (iteratedDeriv (n + 1) Φ u) u)
    (hdΨ : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      HasDerivAt (iteratedDeriv n Ψ) (iteratedDeriv (n + 1) Ψ u) u) :
    pseudoDiffOp c (fun u : ℝ ↦ Φ u + Ψ u) y =
      pseudoDiffOp c Φ y + pseudoDiffOp c Ψ y := by
  have hiter : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      iteratedDeriv n (fun t : ℝ ↦ Φ t + Ψ t) u = iteratedDeriv n Φ u + iteratedDeriv n Ψ u := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro u hu
      have hev : iteratedDeriv n (fun t : ℝ ↦ Φ t + Ψ t) =ᶠ[𝓝 u]
          fun t : ℝ ↦ iteratedDeriv n Φ t + iteratedDeriv n Ψ t :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, ((hdΦ n u hu).fun_add (hdΨ n u hu)).deriv]
  simp only [pseudoDiffOp_apply, smul_eq_mul]
  rw [← hΦ.tsum_add hΨ]
  exact tsum_congr fun n ↦ by rw [hiter n y hy]; ring

private lemma iteratedDeriv_const_mul_exp_neg_mul (n : ℕ) (a b y : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ a * Real.exp (-(b * u))) y =
      a * (-b) ^ n * Real.exp (-(b * y)) := by
  have h : (fun u : ℝ ↦ Real.exp (-(b * u))) = fun u : ℝ ↦ Real.exp (-(u * b)) :=
    funext fun u ↦ by rw [mul_comm b u]
  rw [iteratedDeriv_const_mul_field, h, iteratedDeriv_exp_neg_mul, mul_comm y b]; ring

private lemma iteratedDeriv_mul_exp_neg_mul (n : ℕ) (x y : ℝ) :
    iteratedDeriv n (fun u : ℝ ↦ u * Real.exp (-(x * u))) y =
      ((-x) ^ n * y + if n = 0 then 0 else (n : ℝ) * (-x) ^ (n - 1)) *
        Real.exp (-(x * y)) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun u : ℝ ↦ u * Real.exp (-(x * u))) =
      fun u : ℝ ↦ ((-x) ^ n * u + if n = 0 then 0 else (n : ℝ) * (-x) ^ (n - 1)) *
        Real.exp (-(x * u)) from funext ih]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(x * u))) (-x * Real.exp (-(x * y))) y := by
      simpa [mul_comm] using hasDerivAt_exp_neg_mul y x
    have hlin : HasDerivAt (fun u : ℝ ↦ (-x) ^ n * u +
        if n = 0 then (0 : ℝ) else (n : ℝ) * (-x) ^ (n - 1)) ((-x) ^ n) y := by
      simpa using ((hasDerivAt_id' y).const_mul ((-x) ^ n)).add_const
        (if n = 0 then (0 : ℝ) else (n : ℝ) * (-x) ^ (n - 1))
    rw [(hlin.fun_mul hexp).deriv]
    cases n with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]; ring

/-- Explicit series evaluation of `f(-∂_y)(y e^{-xy})` (`paper2.tex:338-344`). -/
theorem pseudoDiffOp_mul_exp_neg_mul {c : ℕ → ℝ} {x v v' : ℝ}
    (hc : HasSum (fun n : ℕ ↦ c n * x ^ n) v)
    (hc' : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) v') (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ u * Real.exp (-(x * u))) y =
      - Real.exp (-(x * y)) * (v' - y * v) := by
  have h1 : HasSum (fun n : ℕ ↦ y * (c n * x ^ n) * Real.exp (-(x * y)))
      (y * v * Real.exp (-(x * y))) := ((hc.mul_left y).mul_right _).congr_fun fun _ ↦ by ring
  have h2_shift : HasSum (fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * c n * x ^ (n - 1)) v' := by
    rw [← hasSum_nat_add_iff' 1]; simpa [Nat.cast_add, Nat.cast_one] using hc'
  have hsub := h1.sub (h2_shift.mul_right (Real.exp (-(x * y))))
  rw [pseudoDiffOp_apply, show -Real.exp (-(x * y)) * (v' - y * v) =
    y * v * Real.exp (-(x * y)) - v' * Real.exp (-(x * y)) by ring]
  refine HasSum.tsum_eq (hsub.congr_fun fun n ↦ ?_)
  simp only [smul_eq_mul, iteratedDeriv_mul_exp_neg_mul]
  cases n with
  | zero => simp; ring
  | succ k =>
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have h1pow : (-1 : ℝ) ^ (k + 1) * (-x) ^ (k + 1) = x ^ (k + 1) := by rw [← mul_pow]; simp
    have h2pow : (-1 : ℝ) ^ (k + 1) * (-x) ^ k = -(x ^ k) := by
      rw [pow_succ', show (-x) ^ k = (-1 : ℝ) ^ k * x ^ k by rw [← mul_pow]; simp]
      calc (-1 : ℝ) * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * x ^ k)
          = -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * x ^ k) := by ring
        _ = -(x ^ k) := by rw [hsq, one_mul]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc c (k + 1) * ((-1 : ℝ) ^ (k + 1) *
            (((-x) ^ (k + 1) * y + ((k : ℝ) + 1) * (-x) ^ k) * Real.exp (-(x * y))))
        = c (k + 1) * (((-1 : ℝ) ^ (k + 1) * (-x) ^ (k + 1)) * y +
            ((k : ℝ) + 1) * ((-1 : ℝ) ^ (k + 1) * (-x) ^ k)) * Real.exp (-(x * y)) := by ring
      _ = y * (c (k + 1) * x ^ (k + 1)) * Real.exp (-(x * y)) -
            ((k : ℝ) + 1) * c (k + 1) * x ^ k * Real.exp (-(x * y)) := by
          rw [h1pow, h2pow]; ring

/-- Derivative form of the commutator right-hand side (`paper2.tex:343-344`). -/
theorem neg_deriv_pseudoDiffOp_exp_neg_mul {c : ℕ → ℝ} {f : ℝ → ℝ} {x v' : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasSum (fun n : ℕ ↦ c n * t ^ n) (f t))
    (hfd : HasDerivAt f v' x) (y : ℝ) :
    - deriv (fun t : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ Real.exp (-(t * u))) y) x =
      - Real.exp (-(x * y)) * (v' - y * f x) := by
  have hev : (fun t : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ Real.exp (-(t * u))) y) =ᶠ[𝓝 x]
      fun t : ℝ ↦ f t * Real.exp (-(t * y)) := by
    filter_upwards [hf] with t ht
    rw [show (fun u : ℝ ↦ Real.exp (-(t * u))) = fun u : ℝ ↦ Real.exp (-(u * t)) from
      funext fun u ↦ by rw [mul_comm t u], pseudoDiffOp_exp_neg_mul ht y, mul_comm y t]
  rw [hev.deriv_eq, (hfd.fun_mul (hasDerivAt_exp_neg_mul x y)).deriv]; ring

/-- Commutator identity (`paper2.tex:338-344`):
`f(-∂_y)(y e^{-xy}) = -∂_x (f(-∂_y) e^{-xy})`. -/
theorem pseudoDiffOp_mul_exp_neg_mul_eq_neg_deriv {c : ℕ → ℝ} {f : ℝ → ℝ} {x v' : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasSum (fun n : ℕ ↦ c n * t ^ n) (f t))
    (hfd : HasDerivAt f v' x)
    (hc' : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) v') (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ u * Real.exp (-(x * u))) y =
      - deriv (fun t : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ Real.exp (-(t * u))) y) x := by
  rw [pseudoDiffOp_mul_exp_neg_mul hf.self_of_nhds hc' y,
    neg_deriv_pseudoDiffOp_exp_neg_mul hf hfd y]

private lemma summable_deriv_of_summable_radius {c : ℕ → ℝ} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hR : Summable fun n : ℕ ↦ |c n| * R ^ n) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * r ^ n := by
  have hR0 : 0 < R := lt_trans hr hrR
  obtain ⟨C, hC⟩ := hR.tendsto_atTop_zero.bddAbove_range
  have hq : ‖r / R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.le hR0.le), div_lt_one hR0]; exact hrR
  have hgeom : Summable fun n : ℕ ↦ (C / R) * (n : ℝ) * (r / R) ^ n + (C / R) * (r / R) ^ n :=
    (((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left (C / R)).add
      ((summable_geometric_of_lt_one (div_nonneg hr.le hR0.le)
        ((div_lt_one hR0).mpr hrR)).mul_left (C / R))).congr fun _ ↦ by simp only [pow_one]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
  have hdiv : |c (n + 1)| ≤ C / R ^ (n + 1) := (le_div_iff₀ (pow_pos hR0 _)).mpr (hC ⟨n + 1, rfl⟩)
  calc (n + 1 : ℝ) * |c (n + 1)| * r ^ n ≤ (n + 1 : ℝ) * (C / R ^ (n + 1)) * r ^ n := by gcongr
    _ = (C / R) * (n : ℝ) * (r / R) ^ n + (C / R) * (r / R) ^ n := by
        rw [pow_succ, div_pow]; field_simp [hR0.ne']

/-- Commutator identity derived automatically from power-series convergence on `|x| < R`. -/
theorem pseudoDiffOp_mul_exp_neg_mul_of_summable {c : ℕ → ℝ} {x R : ℝ}
    (hxR : |x| < R) (hR : Summable fun n : ℕ ↦ |c n| * R ^ n) (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ u * Real.exp (-(x * u))) y =
      - deriv (fun t : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ Real.exp (-(t * u))) y) x := by
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg x) hxR
  let r : ℝ := (|x| + R) / 2
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hxr : |x| < r := by dsimp [r]; linarith
  have hsum2 := summable_deriv_of_summable_radius hr_pos (by dsimp [r]; linarith) hR
  have hu : Summable fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * |c n| * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]; simpa [Nat.cast_add, Nat.cast_one] using hsum2
  have h0 : Summable fun n : ℕ ↦ c n * (0 : ℝ) ^ n :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      simp [Finset.notMem_singleton.mp hn]
  have hd_term : ∀ n : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun s : ℝ ↦ c n * s ^ n)
        (if n = 0 then 0 else (n : ℝ) * c n * t ^ (n - 1)) t := fun n t _ ↦ by
    cases n with
    | zero => simpa using hasDerivAt_const t (c 0)
    | succ k => convert (hasDerivAt_pow (k + 1) t).const_mul (c (k + 1)) using 1; push_cast; ring
  have hbound : ∀ n : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) r,
      ‖if n = 0 then 0 else (n : ℝ) * c n * t ^ (n - 1)‖ ≤
        if n = 0 then 0 else (n : ℝ) * |c n| * r ^ (n - 1) := fun n t ht ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have ht_abs : |t| ≤ r := (mem_ball_zero_iff.mp ht).le
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
        abs_pow, Nat.abs_cast]
      gcongr
  have hres := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) r).isPreconnected hd_term hbound (Metric.mem_ball_self hr_pos) h0
    (mem_ball_zero_iff.mpr hxr)
  have htail : Summable fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) * c n * x ^ (n - 1) := by
    refine hu.of_norm_bounded fun n ↦ ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul,
        abs_pow, Nat.abs_cast]
      gcongr
  rw [htail.tsum_eq_zero_add] at hres
  have hfd : HasDerivAt (fun t : ℝ ↦ ∑' n : ℕ, c n * t ^ n)
      (∑' n : ℕ, (n + 1 : ℝ) * c (n + 1) * x ^ n) x := by simpa using hres
  have hf_nhds : ∀ᶠ t in 𝓝 x, HasSum (fun n : ℕ ↦ c n * t ^ n) (∑' n : ℕ, c n * t ^ n) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hxR)] with t ht
    refine Summable.hasSum (hR.of_norm_bounded fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg t) (mem_ball_zero_iff.mp ht).le n) (abs_nonneg _)
  have hc' : HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n)
      (∑' n : ℕ, (n + 1 : ℝ) * c (n + 1) * x ^ n) := by
    refine Summable.hasSum (hsum2.of_norm_bounded fun n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
    gcongr
  exact pseudoDiffOp_mul_exp_neg_mul_eq_neg_deriv hf_nhds hfd hc' y

end OperatorCommutator

/-! ### Section 3.1: Integration by Parts Compatibility -/

section IntegrationByParts

private lemma exp_neg_mul_le_of_ball {u y x M : ℝ} (hu : u ∈ Metric.ball y 1) (hx : |x| ≤ M) :
    Real.exp (-(x * u)) ≤ Real.exp ((|y| + 1) * M) := by
  have hu_abs : |u| ≤ |y| + 1 := by
    have : |u - y| < 1 := by simpa [Real.dist_eq] using hu
    linarith [abs_sub_abs_le_abs_sub u y]
  refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
  rw [abs_mul, mul_comm |x| |u|]
  exact mul_le_mul hu_abs hx (abs_nonneg _) (by positivity)

private lemma hasDerivAt_setIntegral_pow_mul_exp_neg_comp {I : Set ℝ} (hI : MeasurableSet I)
    {phi ψ : ℝ → ℝ} {y₀ ε : ℝ}
    (hint : ∀ n : ℕ, ∀ w ∈ Metric.ball y₀ ε,
      IntegrableOn (fun x : ℝ ↦ (phi x) ^ n * Real.exp (-(phi x * w)) * ψ x) I)
    (hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B I ∧
      ∀ w ∈ Metric.ball y₀ ε, ∀ x ∈ I, ‖(-phi x) ^ (n + 1) * Real.exp (-(phi x * w)) * ψ x‖ ≤ B x)
    (n : ℕ) {w : ℝ} (hw : w ∈ Metric.ball y₀ ε) :
    HasDerivAt (fun t : ℝ ↦ ∫ x in I, (-phi x) ^ n * Real.exp (-(phi x * t)) * ψ x)
      (∫ x in I, (-phi x) ^ (n + 1) * Real.exp (-(phi x * w)) * ψ x) w := by
  obtain ⟨B, hBint, hBbound⟩ := hdom n
  have hball : Metric.ball y₀ ε ∈ 𝓝 w := Metric.isOpen_ball.mem_nhds hw
  have hrew : ∀ (k : ℕ) (t : ℝ), (fun x : ℝ ↦ (-phi x) ^ k * Real.exp (-(phi x * t)) * ψ x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ k * ((phi x) ^ k * Real.exp (-(phi x * t)) * ψ x) := fun k t ↦ by
    ext x; rw [show (-phi x) ^ k = (-1 : ℝ) ^ k * (phi x) ^ k by rw [← mul_pow]; simp]; ring
  have hF_meas : ∀ᶠ t in 𝓝 w,
      AEStronglyMeasurable (fun x : ℝ ↦ (-phi x) ^ n * Real.exp (-(phi x * t)) * ψ x)
        (volume.restrict I) := by
    filter_upwards [hball] with t ht
    rw [hrew n t]; exact ((hint n t ht).const_mul _).aestronglyMeasurable
  have hF_int : Integrable (fun x : ℝ ↦ (-phi x) ^ n * Real.exp (-(phi x * w)) * ψ x)
      (volume.restrict I) := by rw [hrew n w]; exact (hint n w hw).const_mul _
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ ↦ (-phi x) ^ (n + 1) * Real.exp (-(phi x * w)) * ψ x) (volume.restrict I) := by
    rw [hrew (n + 1) w]; exact ((hint (n + 1) w hw).const_mul _).aestronglyMeasurable
  have h_diff : ∀ᵐ x ∂(volume.restrict I), ∀ t ∈ Metric.ball y₀ ε,
      HasDerivAt (fun s : ℝ ↦ (-phi x) ^ n * Real.exp (-(phi x * s)) * ψ x)
        ((-phi x) ^ (n + 1) * Real.exp (-(phi x * t)) * ψ x) t := .of_forall fun x t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-(phi x * s)))
        (-phi x * Real.exp (-(phi x * t))) t := by
      simpa [mul_comm] using hasDerivAt_exp_neg_mul t (phi x)
    convert (hd.const_mul ((-phi x) ^ n)).mul_const (ψ x) using 1
    rw [pow_succ]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int hF'_meas
    (by filter_upwards [ae_restrict_mem hI] with x hx t ht; exact hBbound t ht x hx)
    hBint h_diff).2

private lemma iteratedDeriv_mul_setIntegral_exp_neg_mul {I : Set ℝ} (hI : MeasurableSet I)
    {g : ℝ → ℝ} {y₀ ε : ℝ}
    (hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g x) I)
    (hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B I ∧
      ∀ u ∈ Metric.ball y₀ ε, ∀ x ∈ I, ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x) :
    (∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      iteratedDeriv n (fun t : ℝ ↦ t * ∫ x in I, Real.exp (-(t * x)) * g x) u =
        u * iteratedDeriv n (fun t : ℝ ↦ ∫ x in I, Real.exp (-(t * x)) * g x) u +
          if n = 0 then 0 else (n : ℝ) *
            iteratedDeriv (n - 1) (fun t : ℝ ↦ ∫ x in I, Real.exp (-(t * x)) * g x) u) ∧
    (∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      HasDerivAt (iteratedDeriv n (fun t : ℝ ↦ t * ∫ x in I, Real.exp (-(t * x)) * g x))
        (iteratedDeriv (n + 1) (fun t : ℝ ↦ t * ∫ x in I, Real.exp (-(t * x)) * g x) u) u) := by
  let H : ℝ → ℝ := fun t ↦ ∫ x in I, Real.exp (-(t * x)) * g x
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul hI hint hdom
  have hint_c : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      IntegrableOn (fun x : ℝ ↦ (id x) ^ n * Real.exp (-(id x * u)) * g x) I := fun n u hu ↦
    (hint n u hu).congr (.of_forall fun x ↦ by dsimp; rw [mul_comm u x])
  have hdom_c : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B I ∧ ∀ u ∈ Metric.ball y₀ ε, ∀ x ∈ I,
      ‖(-id x) ^ (n + 1) * Real.exp (-(id x * u)) * g x‖ ≤ B x := by
    intro n; obtain ⟨B, hBi, hBb⟩ := hdom n
    exact ⟨B, hBi, fun u hu x hx ↦ by simpa [mul_comm u x] using hBb u hu x hx⟩
  have hH_deriv : ∀ k : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      HasDerivAt (iteratedDeriv k H) (iteratedDeriv (k + 1) H u) u := fun k u hu ↦ by
    have hev : iteratedDeriv k H =ᶠ[𝓝 u]
        fun t : ℝ ↦ ∫ x in I, (-id x) ^ k * Real.exp (-(id x * t)) * g x :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun t ht ↦ by
        rw [hderiv k t ht]; exact setIntegral_congr_fun hI fun x _ ↦ by dsimp; rw [mul_comm t x]
    have hd := (hasDerivAt_setIntegral_pow_mul_exp_neg_comp hI hint_c hdom_c k
      hu).congr_of_eventuallyEq hev
    rw [hderiv (k + 1) u hu]; simpa [mul_comm u _] using hd
  have hleib : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      iteratedDeriv n (fun t : ℝ ↦ t * H t) u =
        u * iteratedDeriv n H u + if n = 0 then 0 else (n : ℝ) * iteratedDeriv (n - 1) H u := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro u hu
      have hev : iteratedDeriv n (fun t : ℝ ↦ t * H t) =ᶠ[𝓝 u] fun t : ℝ ↦
          t * iteratedDeriv n H t + if n = 0 then 0 else (n : ℝ) * iteratedDeriv (n - 1) H t :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) ih
      have h1 := (hasDerivAt_id' u).fun_mul (hH_deriv n u hu)
      have h2 : HasDerivAt (fun t : ℝ ↦
          if n = 0 then (0 : ℝ) else (n : ℝ) * iteratedDeriv (n - 1) H t)
          (if n = 0 then 0 else (n : ℝ) * iteratedDeriv n H u) u := by
        cases n with
        | zero => simpa using hasDerivAt_const u (0 : ℝ)
        | succ k => simpa using (hH_deriv k u hu).const_mul ((k + 1 : ℕ) : ℝ)
      rw [iteratedDeriv_succ, hev.deriv_eq, (h1.fun_add h2).deriv]
      cases n with | zero => simp; ring | succ k => simp; ring
  refine ⟨hleib, fun n u hu ↦ ?_⟩
  have hev : iteratedDeriv n (fun t : ℝ ↦ t * H t) =ᶠ[𝓝 u] fun t : ℝ ↦
      t * iteratedDeriv n H t + if n = 0 then 0 else (n : ℝ) * iteratedDeriv (n - 1) H t :=
    eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (hleib n)
  have h1 := (hasDerivAt_id' u).fun_mul (hH_deriv n u hu)
  have h2 : HasDerivAt (fun t : ℝ ↦
      if n = 0 then (0 : ℝ) else (n : ℝ) * iteratedDeriv (n - 1) H t)
      (if n = 0 then 0 else (n : ℝ) * iteratedDeriv n H u) u := by
    cases n with
    | zero => simpa using hasDerivAt_const u (0 : ℝ)
    | succ k => simpa using (hH_deriv k u hu).const_mul ((k + 1 : ℕ) : ℝ)
  have hmain := (h1.fun_add h2).congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ, hmain.deriv]; exact hmain

private lemma integrableOn_hasSum_of_summable_integral_norm {I : Set ℝ} (hI : MeasurableSet I)
    {u : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hu_int : ∀ n : ℕ, IntegrableOn (u n) I)
    (hu_sum : Summable fun n : ℕ ↦ ∫ x in I, ‖u n x‖)
    (hF : ∀ x ∈ I, HasSum (fun n : ℕ ↦ u n x) (F x)) :
    IntegrableOn F I := by
  refine ⟨?_, ?_⟩
  · refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun N x ↦ ∑ n ∈ Finset.range N, u n x)
      (fun N ↦ (integrable_finsetSum (Finset.range N) fun n _ ↦ hu_int n).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hI] with x hx
    exact (hF x hx).tendsto_sum_nat
  · refine lt_of_le_of_lt (b := ∑' n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ) ?_ (lt_top_iff_ne_top.mpr ?_)
    · calc ∫⁻ x in I, ‖F x‖ₑ
          ≤ ∫⁻ x in I, ∑' n : ℕ, ‖u n x‖ₑ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem hI] with x hx
            rw [← (hF x hx).tsum_eq]
            exact eNorm_tsum_le_tsum_eNorm
        _ = ∑' n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ :=
            lintegral_tsum fun n ↦ (hu_int n).aestronglyMeasurable.eNorm
    · have heq : ∀ n : ℕ, ∫⁻ x in I, ‖u n x‖ₑ = ‖∫ x in I, ‖u n x‖‖ₑ := fun n ↦ by
        have hnn : 0 ≤ ∫ x in I, ‖u n x‖ := integral_nonneg fun x ↦ norm_nonneg (u n x)
        rw [show (fun x ↦ ‖u n x‖ₑ) = fun x ↦ ENNReal.ofReal ‖u n x‖ from
          funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs],
          ← ofReal_integral_eq_lintegral_ofReal (hu_int n).norm (.of_forall fun _ ↦ norm_nonneg _),
          Real.eNorm_eq_ofReal hnn]
      simp_rw [heq]
      exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hu_sum.abs

private lemma pseudoDiffOp_mul_setIntegral_exp_neg_mul {I : Set ℝ} (hI : MeasurableSet I)
    {c : ℕ → ℝ} {f f' g : ℝ → ℝ} {y₀ ε y : ℝ} (hy : y ∈ Metric.ball y₀ ε)
    (hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y₀ ε,
      IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g x) I)
    (hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B I ∧
      ∀ u ∈ Metric.ball y₀ ε, ∀ x ∈ I, ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x)
    (hsumnorm1 : Summable fun n : ℕ ↦
      ∫ x in I, ‖c n * x ^ n * Real.exp (-(y * x)) * g x‖)
    (hsumnorm2 : Summable fun n : ℕ ↦
      ∫ x in I, ‖(n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x‖)
    (hf : ∀ x ∈ I, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ I, HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    pseudoDiffOp c (fun u : ℝ ↦ u * ∫ x in I, g x * Real.exp (-(x * u))) y =
      (- ∫ x in I, g x * Real.exp (-(x * y)) * (f' x - y * f x)) ∧
    Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n *
      iteratedDeriv n (fun u : ℝ ↦ u * ∫ x in I, g x * Real.exp (-(x * u))) y) := by
  let H : ℝ → ℝ := fun t ↦ ∫ x in I, Real.exp (-(t * x)) * g x
  have hH_eq : (fun u : ℝ ↦ u * ∫ x in I, g x * Real.exp (-(x * u))) = fun u ↦ u * H u := by
    ext u; congr 1
    exact setIntegral_congr_fun hI fun x _ ↦ by rw [mul_comm x u, mul_comm]
  have hderiv := iteratedDeriv_setIntegral_exp_neg_mul hI hint hdom
  have hleib := (iteratedDeriv_mul_setIntegral_exp_neg_mul hI hint hdom).1
  have hint_c : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦ c n * x ^ n * Real.exp (-(y * x)) * g x) I :=
    fun n ↦ ((hint n y hy).const_mul (c n)).congr (.of_forall fun _ ↦ by dsimp; ring)
  have hint_c' : ∀ n : ℕ, IntegrableOn (fun x : ℝ ↦
      (n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x) I :=
    fun n ↦ ((hint n y hy).const_mul ((n + 1 : ℝ) * c (n + 1))).congr
      (.of_forall fun _ ↦ by dsimp; ring)
  have hop1 := pseudoDiffOp_laplace_set hI hint_c hsumnorm1 (fun n ↦ hderiv n y hy)
  have hop2 := pseudoDiffOp_laplace_set hI hint_c' hsumnorm2 (fun n ↦ hderiv n y hy)
  have hs1 : Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n H y) := by
    refine hsumnorm1.of_norm_bounded fun n ↦ ?_
    rw [hderiv n y hy, ← integral_const_mul, ← integral_const_mul]
    have hcongr : (fun x : ℝ ↦ c n * ((-1 : ℝ) ^ n * ((-x) ^ n * Real.exp (-(y * x)) * g x))) =
        fun x : ℝ ↦ c n * x ^ n * Real.exp (-(y * x)) * g x := by
      ext x
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [show (-x) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← mul_pow]; simp]
      calc c n * ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * x ^ n * Real.exp (-(y * x)) * g x))
          = c n * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x ^ n * Real.exp (-(y * x)) * g x)) := by
            ring
        _ = _ := by rw [hsq, one_mul]; ring
    rw [setIntegral_congr_fun hI fun x _ ↦ congrFun hcongr x, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  have hs2 : Summable fun n : ℕ ↦
      if n = 0 then (0 : ℝ) else
        (n : ℝ) * c n * ((-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) H y) := by
    rw [← summable_nat_add_iff 1]
    refine hsumnorm2.of_norm_bounded fun n ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    rw [hderiv n y hy, ← integral_const_mul, ← integral_const_mul]
    have hcongr : (fun x : ℝ ↦ ((n : ℝ) + 1) * c (n + 1) *
        ((-1 : ℝ) ^ n * ((-x) ^ n * Real.exp (-(y * x)) * g x))) =
        fun x : ℝ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x := by
      ext x
      have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [show (-x) ^ n = (-1 : ℝ) ^ n * x ^ n by rw [← mul_pow]; simp]
      calc ((n : ℝ) + 1) * c (n + 1) *
            ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * x ^ n * Real.exp (-(y * x)) * g x))
          = ((n : ℝ) + 1) * c (n + 1) * (((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) *
              (x ^ n * Real.exp (-(y * x)) * g x)) := by ring
        _ = _ := by rw [hsq, one_mul]; ring
    rw [setIntegral_congr_fun hI fun x _ ↦ congrFun hcongr x, Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  have hterm : ∀ n : ℕ, c n * ((-1 : ℝ) ^ n * iteratedDeriv n (fun t ↦ t * H t) y) =
      y * (c n * ((-1 : ℝ) ^ n * iteratedDeriv n H y)) -
        if n = 0 then 0 else (n : ℝ) * c n * ((-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) H y) := by
    intro n; rw [hleib n y hy]
    cases n with
    | zero => simp; ring
    | succ k => simp [pow_succ']; ring
  rw [hH_eq]
  refine ⟨?_, ((hs1.mul_left y).sub hs2).congr fun n ↦ (hterm n).symm⟩
  rw [pseudoDiffOp_apply]
  simp_rw [smul_eq_mul, hterm]
  rw [(hs1.mul_left y).tsum_sub hs2]
  have hts1 : (∑' n : ℕ, y * (c n * ((-1 : ℝ) ^ n * iteratedDeriv n H y))) =
      y * ∫ x in I, f x * Real.exp (-(y * x)) * g x := by
    rw [tsum_mul_left, show (∑' n : ℕ, c n * ((-1 : ℝ) ^ n * iteratedDeriv n H y)) =
      pseudoDiffOp c H y by simp [pseudoDiffOp_apply], ← hop1]
    congr 1; exact setIntegral_congr_fun hI fun x hx ↦ by rw [(hf x hx).tsum_eq]
  have hts2 : (∑' n : ℕ, if n = 0 then 0 else
      (n : ℝ) * c n * ((-1 : ℝ) ^ (n - 1) * iteratedDeriv (n - 1) H y)) =
      ∫ x in I, f' x * Real.exp (-(y * x)) * g x := by
    rw [hs2.tsum_eq_zero_add]
    simp only [↓reduceIte, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hshift : (∑' k : ℕ, ((k : ℝ) + 1) * c (k + 1) * ((-1 : ℝ) ^ k * iteratedDeriv k H y)) =
        pseudoDiffOp (fun k ↦ (k + 1 : ℝ) * c (k + 1)) H y := by
      simp [pseudoDiffOp_apply]
    rw [hshift, ← hop2]
    exact setIntegral_congr_fun hI fun x hx ↦ by rw [(hf' x hx).tsum_eq]
  rw [hts1, hts2]
  have hf_int : IntegrableOn (fun x : ℝ ↦ y * (f x * Real.exp (-(y * x)) * g x)) I := by
    refine (integrableOn_hasSum_of_summable_integral_norm hI hint_c hsumnorm1
      fun x hx ↦ ?_).const_mul y
    exact ((hf x hx).mul_right (Real.exp (-(y * x)))).mul_right (g x)
  have hf'_int : IntegrableOn (fun x : ℝ ↦ f' x * Real.exp (-(y * x)) * g x) I := by
    refine integrableOn_hasSum_of_summable_integral_norm hI hint_c' hsumnorm2 fun x hx ↦ ?_
    exact ((hf' x hx).mul_right (Real.exp (-(y * x)))).mul_right (g x)
  rw [← integral_const_mul, ← integral_sub hf_int hf'_int, ← integral_neg]
  refine setIntegral_congr_fun hI fun x _ ↦ ?_
  rw [mul_comm y x]; ring

/-- Inner integration-by-parts decomposition of the Laplace transform of `g'` on `[a, b]`
(`paper2.tex:322-328`). -/
theorem laplace_Icc_ibp_inner {a b : ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (uIcc a b)) (y : ℝ) :
    ∫ x in a..b, g' x * Real.exp (-(x * y)) =
      (g b * Real.exp (-(b * y)) - g a * Real.exp (-(a * y))) +
        y * ∫ x in a..b, g x * Real.exp (-(x * y)) := by
  have hu : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * y))) (-y * Real.exp (-(x * y))) x :=
    fun x _ ↦ hasDerivAt_exp_neg_mul x y
  have hu' : IntervalIntegrable (fun x : ℝ ↦ -y * Real.exp (-(x * y))) volume a b :=
    (by fun_prop : Continuous fun x : ℝ ↦ -y * Real.exp (-(x * y))).intervalIntegrable a b
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hg hu' hg'.intervalIntegrable
  have h1 : (∫ x in a..b, g' x * Real.exp (-(x * y))) =
      ∫ x in a..b, Real.exp (-(x * y)) * g' x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have h2 : (∫ x in a..b, -y * Real.exp (-(x * y)) * g x) =
      -(y * ∫ x in a..b, g x * Real.exp (-(x * y))) := by
    calc (∫ x in a..b, -y * Real.exp (-(x * y)) * g x)
        = ∫ x in a..b, (-y) * (g x * Real.exp (-(x * y))) :=
          intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = (-y) * ∫ x in a..b, g x * Real.exp (-(x * y)) :=
          intervalIntegral.integral_const_mul _ _
      _ = -(y * ∫ x in a..b, g x * Real.exp (-(x * y))) := by ring
  rw [h1, hibp, h2]; ring

private lemma pseudoDiffOp_laplace_Icc_boundary_aux {a b : ℝ} {c : ℕ → ℝ} {g : ℝ → ℝ}
    {va vb : ℝ} (ha : HasSum (fun n : ℕ ↦ c n * a ^ n) va)
    (hb : HasSum (fun n : ℕ ↦ c n * b ^ n) vb) (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ g b * Real.exp (-(b * u)) - g a * Real.exp (-(a * u))) y =
      vb * g b * Real.exp (-(b * y)) - va * g a * Real.exp (-(a * y)) ∧
    Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n *
      iteratedDeriv n (fun u : ℝ ↦ g b * Real.exp (-(b * u)) - g a * Real.exp (-(a * u))) y) := by
  let Φ : ℝ → ℝ := fun u ↦ g b * Real.exp (-(b * u))
  let Ψ : ℝ → ℝ := fun u ↦ -(g a * Real.exp (-(a * u)))
  have hiter_neg : ∀ n : ℕ, ∀ u : ℝ,
      iteratedDeriv n Ψ u = (-g a) * (-a) ^ n * Real.exp (-(a * u)) := fun n u ↦ by
    have hΨ : Ψ = fun t ↦ (-g a) * Real.exp (-(a * t)) := funext fun t ↦ by dsimp [Ψ]; ring
    rw [hΨ, iteratedDeriv_const_mul_exp_neg_mul]
  have hdΦ : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
      HasDerivAt (iteratedDeriv n Φ) (iteratedDeriv (n + 1) Φ u) u := fun n u _ ↦ by
    have hfun : iteratedDeriv n Φ = fun t : ℝ ↦ (g b * (-b) ^ n) * Real.exp (-(b * t)) :=
      funext fun t ↦ iteratedDeriv_const_mul_exp_neg_mul n (g b) b t
    rw [hfun, iteratedDeriv_const_mul_exp_neg_mul]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t))) (-b * Real.exp (-(b * u))) u := by
      simpa [mul_comm] using hasDerivAt_exp_neg_mul u b
    convert hexp.const_mul (g b * (-b) ^ n) using 1
    rw [pow_succ]; ring
  have hdΨ : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
      HasDerivAt (iteratedDeriv n Ψ) (iteratedDeriv (n + 1) Ψ u) u := fun n u _ ↦ by
    have hfun : iteratedDeriv n Ψ = fun t : ℝ ↦ (-g a * (-a) ^ n) * Real.exp (-(a * t)) :=
      funext fun t ↦ hiter_neg n t
    rw [hfun, hiter_neg (n + 1) u]
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t))) (-a * Real.exp (-(a * u))) u := by
      simpa [mul_comm] using hasDerivAt_exp_neg_mul u a
    convert hexp.const_mul (-g a * (-a) ^ n) using 1
    rw [pow_succ]; ring
  have hsumΦ : HasSum (fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n Φ y))
      (vb * g b * Real.exp (-(b * y))) := by
    rw [mul_assoc vb]
    refine ((hb.mul_right (g b * Real.exp (-(b * y)))).congr_fun fun n ↦ ?_)
    have hpow : (-1 : ℝ) ^ n * (-b) ^ n = b ^ n := by rw [← mul_pow]; simp
    rw [iteratedDeriv_const_mul_exp_neg_mul,
      show c n * ((-1 : ℝ) ^ n * (g b * (-b) ^ n * Real.exp (-(b * y)))) =
        c n * (((-1 : ℝ) ^ n * (-b) ^ n) * (g b * Real.exp (-(b * y)))) by ring,
      hpow]
    ring
  have hsumΨ : HasSum (fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n * iteratedDeriv n Ψ y))
      (-(va * g a * Real.exp (-(a * y)))) := by
    rw [mul_assoc va]
    refine (((ha.mul_right (g a * Real.exp (-(a * y)))).neg).congr_fun fun n ↦ ?_)
    have hpow : (-1 : ℝ) ^ n * (-a) ^ n = a ^ n := by rw [← mul_pow]; simp
    rw [hiter_neg n y,
      show c n * ((-1 : ℝ) ^ n * (-g a * (-a) ^ n * Real.exp (-(a * y)))) =
        -(c n * (((-1 : ℝ) ^ n * (-a) ^ n) * (g a * Real.exp (-(a * y))))) by ring,
      hpow]
    ring
  have hadd := pseudoDiffOp_add_of_ball (Metric.mem_ball_self zero_lt_one)
    hsumΦ.summable hsumΨ.summable hdΦ hdΨ
  have hcomb : (fun u : ℝ ↦ g b * Real.exp (-(b * u)) - g a * Real.exp (-(a * u))) =
      fun u : ℝ ↦ Φ u + Ψ u := funext fun u ↦ by dsimp [Φ, Ψ]; ring
  have hiter_sum : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
      iteratedDeriv n (fun t ↦ Φ t + Ψ t) u = iteratedDeriv n Φ u + iteratedDeriv n Ψ u := by
    intro n; induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro u hu
      have hev : iteratedDeriv k (fun t ↦ Φ t + Ψ t) =ᶠ[𝓝 u]
          fun t ↦ iteratedDeriv k Φ t + iteratedDeriv k Ψ t :=
        eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, ((hdΦ k u hu).fun_add (hdΨ k u hu)).deriv]
  refine ⟨?_, ?_⟩
  · rw [hcomb, hadd, pseudoDiffOp_apply, pseudoDiffOp_apply]
    simp_rw [smul_eq_mul]
    rw [hsumΦ.tsum_eq, hsumΨ.tsum_eq]; ring
  · rw [hcomb]
    refine (hsumΦ.summable.add hsumΨ.summable).congr fun n ↦ ?_
    rw [hiter_sum n y (Metric.mem_ball_self zero_lt_one)]; ring

/-- Boundary term evaluation under `pseudoDiffOp` (`paper2.tex:332-335`). -/
theorem pseudoDiffOp_laplace_Icc_boundary {a b : ℝ} {c : ℕ → ℝ} {g : ℝ → ℝ} {va vb : ℝ}
    (ha : HasSum (fun n : ℕ ↦ c n * a ^ n) va)
    (hb : HasSum (fun n : ℕ ↦ c n * b ^ n) vb) (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ g b * Real.exp (-(b * u)) - g a * Real.exp (-(a * u))) y =
      vb * g b * Real.exp (-(b * y)) - va * g a * Real.exp (-(a * y)) :=
  (pseudoDiffOp_laplace_Icc_boundary_aux ha hb y).1

private lemma Icc_bound_of_mem_Ioc {a b x : ℝ} (hx : x ∈ Ioc a b) : |x| ≤ max |a| |b| := by
  have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
  exact abs_le.mpr ⟨by linarith [abs_le.mp (le_max_left |a| |b|), hx'.1],
    by linarith [abs_le.mp (le_max_right |a| |b|), hx'.2]⟩

private lemma dom_Ioc_exp_neg_mul {a b y C : ℝ} {g : ℝ → ℝ}
    (hCg : ∀ x ∈ Icc a b, ‖g x‖ ≤ C) (n : ℕ) :
    ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
      ∀ u ∈ Metric.ball y 1, ∀ x ∈ Ioc a b,
        ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  refine ⟨fun _ ↦ M ^ (n + 1) * Real.exp ((|y| + 1) * M) * C,
    integrableOn_const (hs := measure_Ioc_lt_top.ne), ?_⟩
  intro u hu x hx
  have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
  have hexp : Real.exp (-(u * x)) ≤ Real.exp ((|y| + 1) * M) := by
    rw [mul_comm u x]; exact exp_neg_mul_le_of_ball hu hxM
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos (Real.exp_pos _)]
  have h1 : |x| ^ (n + 1) * Real.exp (-(u * x)) ≤ M ^ (n + 1) * Real.exp ((|y| + 1) * M) :=
    mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) hxM _) hexp (Real.exp_pos _).le
      (pow_nonneg hM _)
  exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hCg x (Ioc_subset_Icc_self hx))
    (abs_nonneg _) (by positivity)

private lemma pseudoDiffOp_laplace_Icc_interior_aux {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ}
    {f f' g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hsum : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n)
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (max |a| |b|) ^ n)
    (hf : ∀ x ∈ Ioc a b, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioc a b, HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x))
    (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ u * ∫ x in a..b, g x * Real.exp (-(x * u))) y =
      (- ∫ x in a..b, g x * Real.exp (-(x * y)) * (f' x - y * f x)) ∧
    Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n *
      iteratedDeriv n (fun u : ℝ ↦ u * ∫ x in a..b, g x * Real.exp (-(x * u))) y) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  obtain ⟨C, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hC0 : 0 ≤ C := (norm_nonneg (g a)).trans (hCg a (left_mem_Icc.mpr hab))
  have hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
      IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g x) (Ioc a b) := fun n u _ ↦
    ((ContinuousOn.mul
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-(u * x))).continuousOn
      hg).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
      ∀ u ∈ Metric.ball y 1, ∀ x ∈ Ioc a b,
        ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x := fun n ↦
    dom_Ioc_exp_neg_mul hCg n
  have hsumnorm1 : Summable fun n : ℕ ↦
      ∫ x in Ioc a b, ‖c n * x ^ n * Real.exp (-(y * x)) * g x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum.mul_right (Real.exp (|y| * M) * C * (b - a)))
    have hle : ∫ x in Ioc a b, ‖c n * x ^ n * Real.exp (-(y * x)) * g x‖ ≤
        ∫ _ in Ioc a b, |c n| * M ^ n * Real.exp (|y| * M) * C := by
      refine setIntegral_mono_on (hint n y (Metric.mem_ball_self zero_lt_one) |>.const_mul (c n)
        |>.congr (.of_forall fun _ ↦ by dsimp; ring) |>.norm)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
      have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
      have hexp : Real.exp (-(y * x)) ≤ Real.exp (|y| * M) :=
        Real.exp_le_exp.mpr ((neg_le_abs _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxM (abs_nonneg y)))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have h1 : |c n| * |x| ^ n * Real.exp (-(y * x)) ≤
          |c n| * M ^ n * Real.exp (|y| * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxM _)
          (abs_nonneg _)) hexp (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hM _))
      exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hCg x (Ioc_subset_Icc_self hx))
        (abs_nonneg _) (by positivity)
    refine hle.trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
    exact le_of_eq (by ring)
  have hsumnorm2 : Summable fun n : ℕ ↦
      ∫ x in Ioc a b, ‖(n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum'.mul_right (Real.exp (|y| * M) * C * (b - a)))
    have hle : ∫ x in Ioc a b, ‖(n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x‖ ≤
        ∫ _ in Ioc a b, (n + 1 : ℝ) * |c (n + 1)| * M ^ n * Real.exp (|y| * M) * C := by
      refine setIntegral_mono_on (hint n y (Metric.mem_ball_self zero_lt_one) |>.const_mul
        ((n + 1 : ℝ) * c (n + 1)) |>.congr (.of_forall fun _ ↦ by dsimp; ring) |>.norm)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
      have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
      have hexp : Real.exp (-(y * x)) ≤ Real.exp (|y| * M) :=
        Real.exp_le_exp.mpr ((neg_le_abs _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxM (abs_nonneg y)))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), abs_of_pos (Real.exp_pos _)]
      have h1 : ((n : ℝ) + 1) * |c (n + 1)| * |x| ^ n * Real.exp (-(y * x)) ≤
          ((n : ℝ) + 1) * |c (n + 1)| * M ^ n * Real.exp (|y| * M) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxM _)
          (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hCg x (Ioc_subset_Icc_self hx))
        (abs_nonneg _) (by positivity)
    refine hle.trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
    exact le_of_eq (by ring)
  have hmain := pseudoDiffOp_mul_setIntegral_exp_neg_mul measurableSet_Ioc
    (Metric.mem_ball_self zero_lt_one) hint hdom hsumnorm1 hsumnorm2 hf hf'
  have hrew : (fun u : ℝ ↦ u * ∫ x in a..b, g x * Real.exp (-(x * u))) =
      fun u : ℝ ↦ u * ∫ x in Ioc a b, g x * Real.exp (-(x * u)) := by
    ext u; rw [intervalIntegral.integral_of_le hab]
  rw [hrew, intervalIntegral.integral_of_le hab]
  exact hmain

/-- Interior commutator action under `pseudoDiffOp` on `[a, b]` (`paper2.tex:336-345`). -/
theorem pseudoDiffOp_laplace_Icc_interior {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ}
    {f f' g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hsum : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n)
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (max |a| |b|) ^ n)
    (hf : ∀ x ∈ Ioc a b, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioc a b, HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x))
    (y : ℝ) :
    pseudoDiffOp c (fun u : ℝ ↦ u * ∫ x in a..b, g x * Real.exp (-(x * u))) y =
      - ∫ x in a..b, g x * Real.exp (-(x * y)) * (f' x - y * f x) :=
  (pseudoDiffOp_laplace_Icc_interior_aux hab hg hsum hsum' hf hf' y).1

private lemma continuousOn_power_series_Icc {a b : ℝ} {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hsum : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n)
    (hf : ∀ x ∈ Icc a b, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x)) :
    ContinuousOn f (Icc a b) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ ∑' n : ℕ, c n * x ^ n) (Icc a b) := by
    refine continuousOn_tsum
      (fun n ↦ (by fun_prop : Continuous fun x : ℝ ↦ c n * x ^ n).continuousOn)
      hsum fun n x hx ↦ ?_
    have hxM : |x| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [abs_le.mp (le_max_left |a| |b|), hx.1],
       by linarith [abs_le.mp (le_max_right |a| |b|), hx.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxM n) (abs_nonneg _)
  exact hcont.congr fun x hx ↦ (hf x hx).tsum_eq.symm

/-- Full Laplace integration-by-parts compatibility on `[a, b]` (`paper2.tex:319-351`):
at fixed `y`, `f(-∂_y) ∫_a^b g'(x) e^{-xy} dx` splits into boundary + interior commutator terms,
and as `y → 0` it tends to `(f b * g b - f a * g a) - ∫ x in a..b, f' x * g x`. -/
theorem laplace_Icc_ibp_compatibility {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ}
    {f f' g g' : ℝ → ℝ}
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (uIcc a b))
    (hsum : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n)
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (max |a| |b|) ^ n)
    (hf : ∀ x ∈ Icc a b, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Icc a b, HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    (∀ y : ℝ,
      pseudoDiffOp c (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) y =
        (f b * g b * Real.exp (-(b * y)) - f a * g a * Real.exp (-(a * y))) -
          ∫ x in a..b, g x * Real.exp (-(x * y)) * (f' x - y * f x)) ∧
    Tendsto
      (fun y : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) y)
      (𝓝 0) (𝓝 ((f b * g b - f a * g a) - ∫ x in a..b, f' x * g x)) := by
  have hg_cont : ContinuousOn g (Icc a b) := fun x hx ↦
    (hg x (uIcc_of_le hab ▸ hx)).continuousAt.continuousWithinAt
  have ha_sum := hf a (left_mem_Icc.mpr hab)
  have hb_sum := hf b (right_mem_Icc.mpr hab)
  have heval : ∀ y : ℝ,
      pseudoDiffOp c (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) y =
        (f b * g b * Real.exp (-(b * y)) - f a * g a * Real.exp (-(a * y))) -
          ∫ x in a..b, g x * Real.exp (-(x * y)) * (f' x - y * f x) := by
    intro y
    let Φ₁ : ℝ → ℝ := fun u ↦ g b * Real.exp (-(b * u)) - g a * Real.exp (-(a * u))
    let Φ₂ : ℝ → ℝ := fun u ↦ u * ∫ x in a..b, g x * Real.exp (-(x * u))
    have hinner : (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) =
        fun u ↦ Φ₁ u + Φ₂ u := funext fun u ↦ laplace_Icc_ibp_inner hg hg' u
    have hbd := pseudoDiffOp_laplace_Icc_boundary_aux (g := g) ha_sum hb_sum y
    have hint := pseudoDiffOp_laplace_Icc_interior_aux hab hg_cont hsum hsum'
      (fun x hx ↦ hf x (Ioc_subset_Icc_self hx)) (fun x hx ↦ hf' x (Ioc_subset_Icc_self hx)) y
    have hd1 : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
        HasDerivAt (iteratedDeriv n Φ₁) (iteratedDeriv (n + 1) Φ₁ u) u := by
      let A : ℝ → ℝ := fun u ↦ g b * Real.exp (-(b * u))
      let B : ℝ → ℝ := fun u ↦ (-g a) * Real.exp (-(a * u))
      have hdA : ∀ n : ℕ, ∀ u : ℝ,
          HasDerivAt (iteratedDeriv n A) (iteratedDeriv (n + 1) A u) u := fun n u ↦ by
        have hfun : iteratedDeriv n A = fun t : ℝ ↦ (g b * (-b) ^ n) * Real.exp (-(b * t)) :=
          funext fun t ↦ iteratedDeriv_const_mul_exp_neg_mul n (g b) b t
        rw [hfun, iteratedDeriv_const_mul_exp_neg_mul]
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(b * t)))
            (-b * Real.exp (-(b * u))) u := by
          simpa [mul_comm] using hasDerivAt_exp_neg_mul u b
        convert hexp.const_mul (g b * (-b) ^ n) using 1; rw [pow_succ]; ring
      have hdB : ∀ n : ℕ, ∀ u : ℝ,
          HasDerivAt (iteratedDeriv n B) (iteratedDeriv (n + 1) B u) u := fun n u ↦ by
        have hfun : iteratedDeriv n B = fun t : ℝ ↦ (-g a * (-a) ^ n) * Real.exp (-(a * t)) :=
          funext fun t ↦ iteratedDeriv_const_mul_exp_neg_mul n (-g a) a t
        rw [hfun, iteratedDeriv_const_mul_exp_neg_mul]
        have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(a * t)))
            (-a * Real.exp (-(a * u))) u := by
          simpa [mul_comm] using hasDerivAt_exp_neg_mul u a
        convert hexp.const_mul (-g a * (-a) ^ n) using 1; rw [pow_succ]; ring
      have hΦ₁_eq : Φ₁ = fun u ↦ A u + B u := funext fun u ↦ by dsimp [Φ₁, A, B]; ring
      intro n u _
      have hiter : ∀ k : ℕ, iteratedDeriv k Φ₁ =
          fun t : ℝ ↦ iteratedDeriv k A t + iteratedDeriv k B t := fun k ↦ by
        induction k with
        | zero => exact hΦ₁_eq
        | succ k ih =>
          ext t
          rw [iteratedDeriv_succ, ih, ((hdA k t).fun_add (hdB k t)).deriv]
      rw [hiter n, hiter (n + 1)]
      exact (hdA n u).fun_add (hdB n u)
    have hd2 : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
        HasDerivAt (iteratedDeriv n Φ₂) (iteratedDeriv (n + 1) Φ₂ u) u := by
      let M : ℝ := max |a| |b|
      have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
      obtain ⟨C, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
      have hC0 : 0 ≤ C := (norm_nonneg (g a)).trans (hCg a (left_mem_Icc.mpr hab))
      have hint2 : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
          IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g x) (Ioc a b) := fun n u _ ↦
        ((ContinuousOn.mul
          (by fun_prop : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-(u * x))).continuousOn
          hg_cont).integrableOn_Icc).mono_set Ioc_subset_Icc_self
      have hdom2 : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
          ∀ u ∈ Metric.ball y 1, ∀ x ∈ Ioc a b,
            ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x := fun n ↦
        dom_Ioc_exp_neg_mul hCg n
      have hmul := (iteratedDeriv_mul_setIntegral_exp_neg_mul measurableSet_Ioc hint2 hdom2).2
      have hΦ₂_eq : Φ₂ = fun u : ℝ ↦ u * ∫ x in Ioc a b, Real.exp (-(u * x)) * g x := by
        ext u; dsimp [Φ₂]; congr 1
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by rw [mul_comm x u, mul_comm]
      rw [hΦ₂_eq]; exact hmul
    rw [hinner, pseudoDiffOp_add_of_ball (Metric.mem_ball_self zero_lt_one) hbd.2 hint.2 hd1 hd2,
      hbd.1, hint.1]
    ring
  refine ⟨heval, ?_⟩
  simp_rw [heval]
  have hbd_lim : Tendsto
      (fun y : ℝ ↦ f b * g b * Real.exp (-(b * y)) - f a * g a * Real.exp (-(a * y))) (𝓝 0)
      (𝓝 (f b * g b - f a * g a)) := by
    have hc : ContinuousAt
        (fun y : ℝ ↦ f b * g b * Real.exp (-(b * y)) - f a * g a * Real.exp (-(a * y))) 0 := by
      fun_prop
    simpa using hc.tendsto
  have hf_cont : ContinuousOn f (Icc a b) := continuousOn_power_series_Icc hsum hf
  have hf'_cont : ContinuousOn f' (Icc a b) := by
    refine continuousOn_power_series_Icc (c := fun n ↦ (n + 1 : ℝ) * c (n + 1)) ?_ hf'
    refine hsum'.congr fun n ↦ ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hint_cont : ContinuousOn (fun x : ℝ ↦ g x * f' x) (Icc a b) := hg_cont.mul hf'_cont
  have hf_g_cont : ContinuousOn (fun x : ℝ ↦ g x * f x) (Icc a b) := hg_cont.mul hf_cont
  obtain ⟨K1, hK1⟩ := isCompact_Icc.exists_bound_of_continuousOn hint_cont
  obtain ⟨K2, hK2⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_g_cont
  let M : ℝ := max |a| |b|
  have hint_lim : Tendsto
      (fun y : ℝ ↦ ∫ x in a..b, g x * Real.exp (-(x * y)) * (f' x - y * f x)) (𝓝 0)
      (𝓝 (∫ x in a..b, f' x * g x)) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    have hcongr_lim : (∫ x in Ioc a b, f' x * g x) = ∫ x in Ioc a b, g x * f' x :=
      setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ mul_comm _ _
    rw [hcongr_lim]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ Real.exp M * (K1 + K2)) ?_ ?_
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards with y
      exact ((hg_cont.mul (by fun_prop)).mul (hf'_cont.sub (continuousOn_const.mul hf_cont))
        |>.mono Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hy1 : |y| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball_zero_iff.mp hy).le
      have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
      have hexp : Real.exp (-(x * y)) ≤ Real.exp M := by
        refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) hy1 |>.trans hxM
      have hrew : g x * Real.exp (-(x * y)) * (f' x - y * f x) =
          Real.exp (-(x * y)) * (g x * f' x - y * (g x * f x)) := by ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul hexp ?_ (abs_nonneg _) (Real.exp_pos _).le
      calc |g x * f' x - y * (g x * f x)|
          ≤ |g x * f' x| + |y * (g x * f x)| := abs_sub _ _
        _ ≤ K1 + |y| * |g x * f x| := by
            gcongr
            · simpa [Real.norm_eq_abs] using hK1 x (Ioc_subset_Icc_self hx)
            · rw [abs_mul]
        _ ≤ K1 + 1 * K2 := by
            gcongr
            simpa [Real.norm_eq_abs] using hK2 x (Ioc_subset_Icc_self hx)
        _ = K1 + K2 := by ring
    · filter_upwards with x
      have hc : ContinuousAt (fun y : ℝ ↦ g x * Real.exp (-(x * y)) * (f' x - y * f x)) 0 := by
        fun_prop
      simpa using hc.tendsto
  exact hbd_lim.sub hint_lim

/-- Classical integration-by-parts formula deduced from Laplace differentiation compatibility
(`paper2.tex:319-351`):
`∫ x in a..b, f x * g' x = (f b * g b - f a * g a) - ∫ x in a..b, f' x * g x`. -/
theorem intervalIntegral_ibp_of_pseudoDiffOp {a b : ℝ} (hab : a ≤ b) {c : ℕ → ℝ}
    {f f' g g' : ℝ → ℝ}
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hg' : ContinuousOn g' (uIcc a b))
    (hsum : Summable fun n : ℕ ↦ |c n| * (max |a| |b|) ^ n)
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (max |a| |b|) ^ n)
    (hf : ∀ x ∈ Icc a b, HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Icc a b, HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    ∫ x in a..b, f x * g' x = (f b * g b - f a * g a) - ∫ x in a..b, f' x * g x := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  have hg'_icc : ContinuousOn g' (Icc a b) := uIcc_of_le hab ▸ hg'
  obtain ⟨Cg', hCg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_icc
  have hCg'0 : 0 ≤ Cg' := (norm_nonneg (g' a)).trans (hCg' a (left_mem_Icc.mpr hab))
  have hlhs_eq : ∀ y : ℝ,
      pseudoDiffOp c (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) y =
        ∫ x in a..b, f x * g' x * Real.exp (-(x * y)) := by
    intro y
    have hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y 1,
        IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g' x) (Ioc a b) := fun n u _ ↦
      ((ContinuousOn.mul
        (by fun_prop : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-(u * x))).continuousOn
        hg'_icc).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioc a b) ∧
        ∀ u ∈ Metric.ball y 1, ∀ x ∈ Ioc a b,
          ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g' x‖ ≤ B x := fun n ↦
      dom_Ioc_exp_neg_mul hCg' n
    have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioc hint hdom
    have hint_c : ∀ n : ℕ,
        IntegrableOn (fun x : ℝ ↦ c n * x ^ n * Real.exp (-(y * x)) * g' x) (Ioc a b) :=
      fun n ↦ ((hint n y (Metric.mem_ball_self zero_lt_one)).const_mul (c n)).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    have hsumnorm : Summable fun n : ℕ ↦
        ∫ x in Ioc a b, ‖c n * x ^ n * Real.exp (-(y * x)) * g' x‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hsum.mul_right (Real.exp (|y| * M) * Cg' * (b - a)))
      have hle : ∫ x in Ioc a b, ‖c n * x ^ n * Real.exp (-(y * x)) * g' x‖ ≤
          ∫ _ in Ioc a b, |c n| * M ^ n * Real.exp (|y| * M) * Cg' := by
        refine setIntegral_mono_on (hint_c n).norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x hx ↦ ?_
        have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
        have hexp : Real.exp (-(y * x)) ≤ Real.exp (|y| * M) :=
          Real.exp_le_exp.mpr ((neg_le_abs _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hxM (abs_nonneg y)))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have h1 : |c n| * |x| ^ n * Real.exp (-(y * x)) ≤
            |c n| * M ^ n * Real.exp (|y| * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxM _)
            (abs_nonneg _)) hexp (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (pow_nonneg hM _))
        exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hCg' x (Ioc_subset_Icc_self hx))
          (abs_nonneg _) (by positivity)
      refine hle.trans ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
      exact le_of_eq (by ring)
    have hset := pseudoDiffOp_laplace_set measurableSet_Ioc hint_c hsumnorm
      (fun n ↦ hderiv n y (Metric.mem_ball_self zero_lt_one))
    have hrew1 : (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) =
        fun u : ℝ ↦ ∫ x in Ioc a b, Real.exp (-(u * x)) * g' x := by
      ext u; rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ by rw [mul_comm x u, mul_comm]
    rw [hrew1, ← hset, intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [(hf x (Ioc_subset_Icc_self hx)).tsum_eq, mul_comm y x]; ring
  have hf_cont : ContinuousOn f (Icc a b) := continuousOn_power_series_Icc hsum hf
  have hfg'_cont : ContinuousOn (fun x : ℝ ↦ f x * g' x) (Icc a b) := hf_cont.mul hg'_icc
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hfg'_cont
  have hlhs_lim : Tendsto
      (fun y : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ ∫ x in a..b, g' x * Real.exp (-(x * u))) y)
      (𝓝 0) (𝓝 (∫ x in a..b, f x * g' x)) := by
    simp_rw [hlhs_eq, intervalIntegral.integral_of_le hab]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ K * Real.exp M) ?_ ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
    · filter_upwards with y
      exact ((hfg'_cont.mul (by fun_prop)).mono Ioc_subset_Icc_self
        |>.aestronglyMeasurable measurableSet_Ioc)
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hy1 : |y| ≤ 1 := by simpa [Real.dist_eq] using (mem_ball_zero_iff.mp hy).le
      have hxM : |x| ≤ M := Icc_bound_of_mem_Ioc hx
      have hexp : Real.exp (-(x * y)) ≤ Real.exp M := by
        refine Real.exp_le_exp.mpr ((neg_le_abs _).trans ?_)
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg x) hy1 |>.trans hxM
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hK x (Ioc_subset_Icc_self hx))
        hexp (Real.exp_pos _).le ((norm_nonneg _).trans (hK x (Ioc_subset_Icc_self hx)))
    · filter_upwards with x
      have hc : ContinuousAt (fun y : ℝ ↦ f x * g' x * Real.exp (-(x * y))) 0 := by fun_prop
      simpa using hc.tendsto
  exact tendsto_nhds_unique hlhs_lim
    (laplace_Icc_ibp_compatibility hab hg hg' hsum hsum' hf hf').2

/-- Half-line inner integration by parts (`paper2.tex:322-328`). -/
theorem laplace_Ioi_ibp_inner {g g' : ℝ → ℝ} {y : ℝ}
    (hg : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x)
    (hg'_int : IntegrableOn (fun x : ℝ ↦ g' x * Real.exp (-(x * y))) (Ioi 0))
    (hg_int : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-(x * y))) (Ioi 0))
    (hlim : Tendsto (fun x : ℝ ↦ g x * Real.exp (-(x * y))) atTop (𝓝 0)) :
    ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * y)) =
      -(g 0) + y * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ g t * Real.exp (-(t * y)))
        (g' x * Real.exp (-(x * y)) - y * (g x * Real.exp (-(x * y)))) x := fun x hx ↦ by
    convert (hg x hx).fun_mul (hasDerivAt_exp_neg_mul x y) using 1; ring
  have hint : IntegrableOn
      (fun x : ℝ ↦ g' x * Real.exp (-(x * y)) - y * (g x * Real.exp (-(x * y)))) (Ioi 0) :=
    hg'_int.sub (hg_int.const_mul y)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [integral_sub hg'_int (hg_int.const_mul y), integral_const_mul,
    show g 0 * Real.exp (-(0 * y)) = g 0 by simp] at hftc
  linarith

/-- Half-line boundary term under `pseudoDiffOp` (`paper2.tex:332-335`). -/
theorem pseudoDiffOp_laplace_Ioi_boundary (c : ℕ → ℝ) (g : ℝ → ℝ) (y : ℝ) :
    pseudoDiffOp c (fun _ : ℝ ↦ -(g 0)) y = -(c 0 * g 0) := by
  rw [pseudoDiffOp_apply, tsum_eq_single 0]
  · simp [smul_eq_mul]
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [smul_eq_mul, iteratedDeriv_succ']

private lemma pseudoDiffOp_laplace_Ioi_interior_aux {c : ℕ → ℝ} {f f' g : ℝ → ℝ} {y C : ℝ}
    (hy : 0 < y) (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bd : ∀ x ∈ Ioi (0 : ℝ), |g x| ≤ C)
    (hsum : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1))
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (n ! : ℝ) / y ^ (n + 1))
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    pseudoDiffOp c (fun u : ℝ ↦ u * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * u))) y =
      (- ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * (f' x - y * f x)) ∧
    Summable fun n : ℕ ↦ c n * ((-1 : ℝ) ^ n *
      iteratedDeriv n (fun u : ℝ ↦ u * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * u))) y) := by
  have hC0 : 0 ≤ C := (abs_nonneg (g 1)).trans (hg_bd 1 zero_lt_one)
  have hpos_ball : ∀ u ∈ Metric.ball y (y / 2), y / 2 < u := fun u hu ↦ by
    have : |u - y| < y / 2 := by simpa [Real.dist_eq] using hu
    linarith [(abs_lt.mp this).1]
  have hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y (y / 2),
      IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g x) (Ioi 0) := fun n u hu ↦ by
    have hu_pos : 0 < u := lt_trans (half_pos hy) (hpos_ball u hu)
    refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hu_pos).const_mul C).mono' ?_ ?_
    · exact ((by fun_prop : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)))
        |>.aestronglyMeasurable.mul hg_meas)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hx0,
        abs_of_pos (Real.exp_pos _)]
      calc x ^ n * Real.exp (-(u * x)) * |g x|
          ≤ x ^ n * Real.exp (-(u * x)) * C :=
            mul_le_mul_of_nonneg_left (hg_bd x hx) (by positivity)
        _ = C * (x ^ n * Real.exp (-(u * x))) := by ring
  have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
      ∀ u ∈ Metric.ball y (y / 2), ∀ x ∈ Ioi 0,
        ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g x‖ ≤ B x := fun n ↦ by
    refine ⟨fun x ↦ C * (x ^ (n + 1) * Real.exp (-((y / 2) * x))),
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (n + 1) (half_pos hy)).const_mul C, ?_⟩
    intro u hu x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hu_gt : y / 2 < u := hpos_ball u hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hx0,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-(u * x)) ≤ Real.exp (-((y / 2) * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [hx0.le])
    calc x ^ (n + 1) * Real.exp (-(u * x)) * |g x|
        ≤ x ^ (n + 1) * Real.exp (-((y / 2) * x)) * C :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (pow_nonneg hx0.le _)) (hg_bd x hx)
            (abs_nonneg _) (by positivity)
      _ = C * (x ^ (n + 1) * Real.exp (-((y / 2) * x))) := by ring
  have hsumnorm1 : Summable fun n : ℕ ↦
      ∫ x in Ioi (0 : ℝ), ‖c n * x ^ n * Real.exp (-(y * x)) * g x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum.mul_left C)
    have hint_n : IntegrableOn (fun x : ℝ ↦ c n * x ^ n * Real.exp (-(y * x)) * g x) (Ioi 0) :=
      ((hint n y (Metric.mem_ball_self (half_pos hy))).const_mul (c n)).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    have hle : ∫ x in Ioi (0 : ℝ), ‖c n * x ^ n * Real.exp (-(y * x)) * g x‖ ≤
        ∫ x in Ioi (0 : ℝ), (|c n| * C) * (x ^ n * Real.exp (-(y * x))) := by
      refine setIntegral_mono_on hint_n.norm
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hy).const_mul (|c n| * C))
        measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hx0,
        abs_of_pos (Real.exp_pos _)]
      calc |c n| * x ^ n * Real.exp (-(y * x)) * |g x|
          ≤ |c n| * x ^ n * Real.exp (-(y * x)) * C :=
            mul_le_mul_of_nonneg_left (hg_bd x hx) (by positivity)
        _ = (|c n| * C) * (x ^ n * Real.exp (-(y * x))) := by ring
    refine hle.trans ?_
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hy]
    exact le_of_eq (by ring)
  have hsumnorm2 : Summable fun n : ℕ ↦
      ∫ x in Ioi (0 : ℝ), ‖(n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum'.mul_left C)
    have hint_n : IntegrableOn
        (fun x : ℝ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x) (Ioi 0) :=
      ((hint n y (Metric.mem_ball_self (half_pos hy))).const_mul
        ((n + 1 : ℝ) * c (n + 1))).congr (.of_forall fun _ ↦ by dsimp; ring)
    have hle : ∫ x in Ioi (0 : ℝ),
          ‖(n + 1 : ℝ) * c (n + 1) * x ^ n * Real.exp (-(y * x)) * g x‖ ≤
        ∫ x in Ioi (0 : ℝ),
          ((n + 1 : ℝ) * |c (n + 1)| * C) * (x ^ n * Real.exp (-(y * x))) := by
      refine setIntegral_mono_on hint_n.norm
        ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hy).const_mul
          ((n + 1 : ℝ) * |c (n + 1)| * C)) measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hx0,
        abs_of_pos (Real.exp_pos _), abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      calc ((n : ℝ) + 1) * |c (n + 1)| * x ^ n * Real.exp (-(y * x)) * |g x|
          ≤ ((n : ℝ) + 1) * |c (n + 1)| * x ^ n * Real.exp (-(y * x)) * C :=
            mul_le_mul_of_nonneg_left (hg_bd x hx) (by positivity)
        _ = ((n + 1 : ℝ) * |c (n + 1)| * C) * (x ^ n * Real.exp (-(y * x))) := by ring
    refine hle.trans ?_
    rw [integral_const_mul, TauCeti.integral_pow_mul_exp_neg_mul_Ioi n hy]
    exact le_of_eq (by ring)
  exact pseudoDiffOp_mul_setIntegral_exp_neg_mul measurableSet_Ioi
    (Metric.mem_ball_self (half_pos hy)) hint hdom hsumnorm1 hsumnorm2 hf hf'

/-- Half-line interior commutator action under `pseudoDiffOp` (`paper2.tex:336-345`). -/
theorem pseudoDiffOp_laplace_Ioi_interior {c : ℕ → ℝ} {f f' g : ℝ → ℝ} {y C : ℝ} (hy : 0 < y)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)))
    (hg_bd : ∀ x ∈ Ioi (0 : ℝ), |g x| ≤ C)
    (hsum : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1))
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (n ! : ℝ) / y ^ (n + 1))
    (hf : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    pseudoDiffOp c (fun u : ℝ ↦ u * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * u))) y =
      - ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * (f' x - y * f x) :=
  (pseudoDiffOp_laplace_Ioi_interior_aux hy hg_meas hg_bd hsum hsum' hf hf').1

/-- Half-line Laplace integration-by-parts compatibility (`paper2.tex:319-351`):
for `y > 0`, `f(-∂_y) ∫_0^∞ g'(x) e^{-xy} dx` splits into
`-(f 0 * g 0) - ∫_0^∞ g e^{-xy}(f' - yf)`. -/
theorem laplace_Ioi_ibp_compatibility {c : ℕ → ℝ} {f f' g g' : ℝ → ℝ} {y C : ℝ} (hy : 0 < y)
    (hg : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x)
    (hg_bd : ∀ x ∈ Ici (0 : ℝ), |g x| ≤ C)
    (hg'_int : IntegrableOn g' (Ioi 0))
    (hsum : Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1))
    (hsum' : Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (n ! : ℝ) / y ^ (n + 1))
    (hf : ∀ x ∈ Ici (0 : ℝ), HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x)) :
    pseudoDiffOp c (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) y =
      -(f 0 * g 0) - ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * (f' x - y * f x) := by
  have hg_cont : ContinuousOn g (Ioi 0) := fun x hx ↦
    (hg x (Ioi_subset_Ici_self hx)).continuousAt.continuousWithinAt
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    hg_cont.aestronglyMeasurable measurableSet_Ioi
  have hc0 : c 0 = f 0 := by
    have h0 := hf 0 self_mem_Ici
    have h0' : HasSum (fun n : ℕ ↦ c n * (0 : ℝ) ^ n) (c 0) :=
      (hasSum_ite_eq 0 (c 0)).congr_fun fun n ↦ by cases n <;> simp
    exact h0'.unique h0
  have hev : (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) =ᶠ[𝓝 y]
      fun u : ℝ ↦ -(g 0) + u * ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * u)) := by
    filter_upwards [Ioi_mem_nhds hy] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hg'_u : IntegrableOn (fun x : ℝ ↦ g' x * Real.exp (-(x * u))) (Ioi 0) := by
      refine hg'_int.abs.mono'
        (hg'_int.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp hx).le hu0.le)))
    have hg_u : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-(x * u))) (Ioi 0) := by
      refine ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hu0).const_mul C).mono'
        (hg_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |g x| * Real.exp (-(x * u))
          ≤ C * Real.exp (-(x * u)) :=
            mul_le_mul_of_nonneg_right (hg_bd x (Ioi_subset_Ici_self hx)) (Real.exp_pos _).le
        _ = C * (x ^ 0 * Real.exp (-(u * x))) := by simp [mul_comm x u]
    have hlim_u : Tendsto (fun x : ℝ ↦ g x * Real.exp (-(x * u))) atTop (𝓝 0) := by
      have hbd0 : Tendsto (fun x : ℝ ↦ C * Real.exp (-(u * x))) atTop (𝓝 0) := by
        have := (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu0))).const_mul C
        simpa using this
      refine squeeze_zero_norm' ?_ hbd0
      filter_upwards [Ici_mem_atTop 0] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |g x| * Real.exp (-(x * u))
          ≤ C * Real.exp (-(x * u)) :=
            mul_le_mul_of_nonneg_right (hg_bd x hx) (Real.exp_pos _).le
        _ = C * Real.exp (-(u * x)) := by rw [mul_comm x u]
    exact laplace_Ioi_ibp_inner hg hg'_u hg_u hlim_u
  have hint := pseudoDiffOp_laplace_Ioi_interior_aux hy hg_meas
    (fun x hx ↦ hg_bd x (Ioi_subset_Ici_self hx)) hsum hsum'
    (fun x hx ↦ hf x (Ioi_subset_Ici_self hx)) hf'
  rw [pseudoDiffOp_congr_eventuallyEq hev, pseudoDiffOp_const_add (-(g 0)) hint.2, hint.1, hc0]
  ring

/-- Half-line integration by parts deduced from Laplace differentiation compatibility as `y → 0⁺`
(`paper2.tex:308-351`):
`∫ x in Ioi 0, f x * g' x = -(f 0 * g 0) - ∫ x in Ioi 0, f' x * g x`. -/
theorem integral_Ioi_ibp_of_pseudoDiffOp {c : ℕ → ℝ} {f f' g g' : ℝ → ℝ} {C : ℝ}
    (hg : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g (g' x) x)
    (hg_bd : ∀ x ∈ Ici (0 : ℝ), |g x| ≤ C)
    (hg'_int : IntegrableOn g' (Ioi 0))
    (hfg'_int : IntegrableOn (fun x : ℝ ↦ f x * g' x) (Ioi 0))
    (hf'g_int : IntegrableOn (fun x : ℝ ↦ f' x * g x) (Ioi 0))
    (hfg_int : IntegrableOn (fun x : ℝ ↦ f x * g x) (Ioi 0))
    (hf : ∀ x ∈ Ici (0 : ℝ), HasSum (fun n : ℕ ↦ c n * x ^ n) (f x))
    (hf' : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ ↦ (n + 1 : ℝ) * c (n + 1) * x ^ n) (f' x))
    (hsum : ∀ᶠ y in 𝓝[>] (0 : ℝ), Summable fun n : ℕ ↦ |c n| * (n ! : ℝ) / y ^ (n + 1))
    (hsum' : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      Summable fun n : ℕ ↦ (n + 1 : ℝ) * |c (n + 1)| * (n ! : ℝ) / y ^ (n + 1)) :
    ∫ x in Ioi (0 : ℝ), f x * g' x = -(f 0 * g 0) - ∫ x in Ioi (0 : ℝ), f' x * g x := by
  have hg_cont : ContinuousOn g (Ioi 0) := fun x hx ↦
    (hg x (Ioi_subset_Ici_self hx)).continuousAt.continuousWithinAt
  have hlhs_eq : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      pseudoDiffOp c (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) y =
        ∫ x in Ioi (0 : ℝ), (f x * g' x) * Real.exp (-(y * x)) := by
    filter_upwards [self_mem_nhdsWithin, hsum] with y hy0 hy_sum
    have hy : 0 < y := mem_Ioi.mp hy0
    have hpos_ball : ∀ u ∈ Metric.ball y (y / 2), y / 2 < u := fun u hu ↦ by
      have : |u - y| < y / 2 := by simpa [Real.dist_eq] using hu
      linarith [(abs_lt.mp this).1]
    have hpow_le : ∀ (u : ℝ), 0 < u → ∀ (n : ℕ) {x : ℝ}, 0 ≤ x →
        x ^ n * Real.exp (-(u * x)) ≤ (n ! : ℝ) / u ^ n := fun u hu n x hx ↦ by
      have hsum_e : HasSum (fun k : ℕ ↦ (u * x) ^ k / (k ! : ℝ)) (Real.exp (u * x)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (u * x)
      have hle : (u * x) ^ n / (n ! : ℝ) ≤ Real.exp (u * x) :=
        (hsum_e.summable.le_tsum n fun k _ ↦ by positivity).trans_eq hsum_e.tsum_eq
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n !), mul_pow] at hle
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu n)]
      calc x ^ n * u ^ n = u ^ n * x ^ n := mul_comm _ _
        _ ≤ Real.exp (u * x) * (n ! : ℝ) := hle
        _ = (n ! : ℝ) * Real.exp (u * x) := mul_comm _ _
    have hint : ∀ n : ℕ, ∀ u ∈ Metric.ball y (y / 2),
        IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)) * g' x) (Ioi 0) := fun n u hu ↦ by
      have hu_pos : 0 < u := lt_trans (half_pos hy) (hpos_ball u hu)
      refine (hg'_int.abs.const_mul ((n ! : ℝ) / u ^ n)).mono'
        ((by fun_prop : Continuous fun x : ℝ ↦ x ^ n * Real.exp (-(u * x)))
          |>.aestronglyMeasurable.mul hg'_int.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hx0.le n)
        (Real.exp_pos _).le)]
      exact mul_le_mul_of_nonneg_right (hpow_le u hu_pos n hx0.le) (abs_nonneg _)
    have hdom : ∀ n : ℕ, ∃ B : ℝ → ℝ, IntegrableOn B (Ioi 0) ∧
        ∀ u ∈ Metric.ball y (y / 2), ∀ x ∈ Ioi 0,
          ‖(-x) ^ (n + 1) * Real.exp (-(u * x)) * g' x‖ ≤ B x := fun n ↦ by
      refine ⟨fun x ↦ (((n + 1)! : ℝ) / (y / 2) ^ (n + 1)) * |g' x|,
        hg'_int.abs.const_mul _, ?_⟩
      intro u hu x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hu_gt : y / 2 < u := hpos_ball u hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_of_pos hx0,
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-(u * x)) ≤ Real.exp (-((y / 2) * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [hx0.le])
      have h1 := (mul_le_mul_of_nonneg_left hexp (pow_nonneg hx0.le _)).trans
        (hpow_le (y / 2) (half_pos hy) (n + 1) hx0.le)
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hderiv := iteratedDeriv_setIntegral_exp_neg_mul measurableSet_Ioi hint hdom
    have hint_c : ∀ n : ℕ,
        IntegrableOn (fun x : ℝ ↦ c n * x ^ n * Real.exp (-(y * x)) * g' x) (Ioi 0) :=
      fun n ↦ ((hint n y (Metric.mem_ball_self (half_pos hy))).const_mul (c n)).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    have hsumnorm : Summable fun n : ℕ ↦
        ∫ x in Ioi (0 : ℝ), ‖c n * x ^ n * Real.exp (-(y * x)) * g' x‖ := by
      let Ig' : ℝ := ∫ x in Ioi (0 : ℝ), |g' x|
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (hy_sum.mul_left (y * Ig'))
      have hle : ∫ x in Ioi (0 : ℝ), ‖c n * x ^ n * Real.exp (-(y * x)) * g' x‖ ≤
          ∫ x in Ioi (0 : ℝ), (|c n| * (n ! : ℝ) / y ^ n) * |g' x| := by
        refine setIntegral_mono_on (hint_c n).norm (hg'_int.abs.const_mul _)
          measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := mem_Ioi.mp hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos hx0,
          abs_of_pos (Real.exp_pos _)]
        calc |c n| * x ^ n * Real.exp (-(y * x)) * |g' x|
            = |c n| * (x ^ n * Real.exp (-(y * x))) * |g' x| := by ring
          _ ≤ |c n| * ((n ! : ℝ) / y ^ n) * |g' x| := by
              gcongr; exact hpow_le y hy n hx0.le
          _ = (|c n| * (n ! : ℝ) / y ^ n) * |g' x| := by ring
      refine hle.trans ?_
      rw [integral_const_mul]
      refine le_of_eq ?_
      rw [pow_succ]; field_simp [hy.ne']; ring
    have hset := pseudoDiffOp_laplace_set measurableSet_Ioi hint_c hsumnorm
      (fun n ↦ hderiv n y (Metric.mem_ball_self (half_pos hy)))
    have hrew1 : (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) =
        fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * g' x := by
      ext u; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_comm x u, mul_comm]
    rw [hrew1, ← hset]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [(hf x (Ioi_subset_Ici_self hx)).tsum_eq]; ring
  have hrhs_eq : ∀ᶠ y in 𝓝[>] (0 : ℝ),
      pseudoDiffOp c (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) y =
        -(f 0 * g 0) -
          ((∫ x in Ioi (0 : ℝ), (f' x * g x) * Real.exp (-(y * x))) -
            y * (∫ x in Ioi (0 : ℝ), (f x * g x) * Real.exp (-(y * x)))) := by
    filter_upwards [self_mem_nhdsWithin, hsum, hsum'] with y hy0 hy_sum hy_sum'
    have hy : 0 < y := mem_Ioi.mp hy0
    rw [laplace_Ioi_ibp_compatibility hy hg hg_bd hg'_int hy_sum hy_sum' hf hf']
    have hexp_meas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(x * y)))
        (volume.restrict (Ioi 0)) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x * y))).aestronglyMeasurable
    have h1 : IntegrableOn (fun x : ℝ ↦ g x * Real.exp (-(x * y)) * f' x) (Ioi 0) := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f' x * g x) * Real.exp (-(x * y)))
          (volume.restrict (Ioi 0)) := hf'g_int.aestronglyMeasurable.mul hexp_meas
      refine hf'g_int.abs.mono'
        (hmeas.congr (.of_forall fun x ↦ by dsimp; ring)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [show g x * Real.exp (-(x * y)) * f' x = (f' x * g x) * Real.exp (-(x * y)) by ring]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp hx).le hy.le)))
    have h2 : IntegrableOn (fun x : ℝ ↦ y * (g x * Real.exp (-(x * y)) * f x)) (Ioi 0) := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (f x * g x) * Real.exp (-(x * y)))
          (volume.restrict (Ioi 0)) := hfg_int.aestronglyMeasurable.mul hexp_meas
      refine (hfg_int.abs.mono'
        (hmeas.congr (.of_forall fun x ↦ by dsimp; ring)) ?_).const_mul y
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [show g x * Real.exp (-(x * y)) * f x = (f x * g x) * Real.exp (-(x * y)) by ring]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mem_Ioi.mp hx).le hy.le)))
    have hcongr : ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * (f' x - y * f x) =
        ∫ x in Ioi (0 : ℝ),
          (g x * Real.exp (-(x * y)) * f' x - y * (g x * Real.exp (-(x * y)) * f x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
    rw [hcongr, integral_sub h1 h2, integral_const_mul]
    have h1' : ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * f' x =
        ∫ x in Ioi (0 : ℝ), (f' x * g x) * Real.exp (-(y * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_comm x y]; ring
    have h2' : ∫ x in Ioi (0 : ℝ), g x * Real.exp (-(x * y)) * f x =
        ∫ x in Ioi (0 : ℝ), (f x * g x) * Real.exp (-(y * x)) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [mul_comm x y]; ring
    rw [h1', h2']
  have hlhs_lim : Tendsto
      (fun y : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) y)
      (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), f x * g' x)) :=
    (tendsto_laplace_Ioi_nhdsGT_zero hfg'_int).congr' (hlhs_eq.mono fun _ h ↦ h.symm)
  have hrhs_lim : Tendsto
      (fun y : ℝ ↦ pseudoDiffOp c (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), g' x * Real.exp (-(x * u))) y)
      (𝓝[>] 0) (𝓝 (-(f 0 * g 0) - ∫ x in Ioi (0 : ℝ), f' x * g x)) := by
    have ht1 := tendsto_laplace_Ioi_nhdsGT_zero hf'g_int
    have ht2 := (tendsto_id.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).mul
      (tendsto_laplace_Ioi_nhdsGT_zero hfg_int)
    simp only [id_eq, zero_mul] at ht2
    have hsub := tendsto_const_nhds (x := -(f 0 * g 0)) |>.sub (ht1.sub ht2)
    rw [sub_zero] at hsub
    exact hsub.congr' (hrhs_eq.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hlhs_lim hrhs_lim

end IntegrationByParts

end Papers.arxiv_2505_22896
