module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hebert Pérez-Rosés, "Asymptotic Analysis of
   Central Binomiacci Numbers", arXiv:2503.17462 (v1), https://arxiv.org/abs/2503.17462.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2503_17462.Basic
public import Papers.arxiv_2503_17462.GeneratingFunctions
public import TauCeti.Analysis.Contour.Residue.Basic

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.Analysis.Contour.Residue.Theorem

/-!
# Diagonal Generating Function of Central Binomiacci Numbers

This module formalizes Theorem 2.2 (`\label{theo:diagonal-genfun1}`, equation
`\label{eq:diagonal-genfun1}`) and the removable-singularity and branch-point decomposition steps
of Section 3 of `arXiv:2503.17462v1` under standard Lean axioms.

Following Stanley's analytic diagonal method, we extract the diagonal generating function
`C(s) = ∑_{n ≥ 0} B_{n,n} s^n` as the Cauchy contour integral `(2πi)⁻¹ ∮_{|z|=1/3} z⁻¹ G(z, s/z) dz`
for `0 < ‖s‖ < 1 / 12`, evaluate the residues at the three enclosed simple poles `poleZ1`,
`poleZ2`, and `poleZ3`, verify that their sum matches the closed-form expression
`centralGenFunFormula`, resolve the removable singularity at `s = √5 - 2` via the holomorphic
rationalized form `centralGenFun`, and extend the generating-function identity to the full open
disc `‖s‖ < 1 / 4` by the identity theorem for holomorphic functions.

## Main declarations

- `Papers.arxiv_2503_17462.centralGenFunFormula`: literal radical formula for `C(s)`.
- `Papers.arxiv_2503_17462.centralGenFun`: rationalized holomorphic form of `C(s)` extending
  analytically across the removable singularity at `√5 - 2`.
- `Papers.arxiv_2503_17462.centralAnalyticDomain`,
  `Papers.arxiv_2503_17462.differentiableOn_centralGenFun`: open domain containing
  `closedBall 0 (1 / 4) \ {1 / 4}` on which `centralGenFun` is complex-differentiable.
- `Papers.arxiv_2503_17462.diagonal_circleIntegral_eq_tsum`: Cauchy circle-integral diagonal
  extraction on `|z| = 1 / 3` for `‖s‖ < 1 / 12`.
- `Papers.arxiv_2503_17462.poleZ1`, `Papers.arxiv_2503_17462.poleZ2`,
  `Papers.arxiv_2503_17462.poleZ3`, `Papers.arxiv_2503_17462.residue_diagIntegrand_poleZ1`,
  `Papers.arxiv_2503_17462.residue_diagIntegrand_poleZ2`,
  `Papers.arxiv_2503_17462.residue_diagIntegrand_poleZ3`,
  `Papers.arxiv_2503_17462.sum_residues_eq_centralGenFunFormula`: the three simple poles inside
  `|z| < 1 / 3` and their explicit residues.
- `Papers.arxiv_2503_17462.hasSum_centralBinomiacci`,
  `Papers.arxiv_2503_17462.hasSum_centralBinomiacci_formula`: power-series convergence of
  `∑_{n ≥ 0} B_{n,n} s^n` on `‖s‖ < 1 / 4`.
- `Papers.arxiv_2503_17462.centralGenFun_eq_singularity_decomp`: algebraic branch-point
  decomposition of `C(s)` near `s = 1 / 4`.

## Source correspondence

Formalizes Section 2, Theorem 2.2 (`\label{theo:diagonal-genfun1}`, `Binomiacci1A.tex:285-338`) and
the removable-singularity and algebraic decomposition steps of Section 3
(`Binomiacci1A.tex:350-368`) of `arXiv:2503.17462v1`
(`Binomiacci1A.tex`).
-/

public section

namespace Papers.arxiv_2503_17462

open Filter Topology
open scoped BigOperators

/-! ### Closed-form central generating function and removable singularity -/

/-- Closed-form radical expression `((s - 1) * (√(1 - 4s) - s)) / ((s^2 + 4s - 1) * √(1 - 4s))`
for the central Binomiacci generating function away from the removable singularity `s = √5 - 2`. -/
noncomputable def centralGenFunFormula (s : ℂ) : ℂ :=
  ((s - 1) * ((1 - 4 * s) ^ (1 / 2 : ℂ) - s)) /
    ((s ^ 2 + 4 * s - 1) * (1 - 4 * s) ^ (1 / 2 : ℂ))

/-- Unfolding formula for `centralGenFunFormula`. -/
theorem centralGenFunFormula_def :
    centralGenFunFormula = fun s : ℂ ↦
      ((s - 1) * ((1 - 4 * s) ^ (1 / 2 : ℂ) - s)) /
        ((s ^ 2 + 4 * s - 1) * (1 - 4 * s) ^ (1 / 2 : ℂ)) := by
  funext s
  rw [centralGenFunFormula]

/-- Evaluation formula for `centralGenFunFormula`. -/
@[simp, grind =]
theorem centralGenFunFormula_apply (s : ℂ) :
    centralGenFunFormula s =
      ((s - 1) * ((1 - 4 * s) ^ (1 / 2 : ℂ) - s)) /
        ((s ^ 2 + 4 * s - 1) * (1 - 4 * s) ^ (1 / 2 : ℂ)) := by
  rw [centralGenFunFormula]

/-- Holomorphic rationalized form `(1 - s) / (√(1 - 4s) * (√(1 - 4s) + s))` of the central
Binomiacci generating function, analytic across `s = √5 - 2`. -/
noncomputable def centralGenFun (s : ℂ) : ℂ :=
  (1 - s) / ((1 - 4 * s) ^ (1 / 2 : ℂ) * ((1 - 4 * s) ^ (1 / 2 : ℂ) + s))

/-- Unfolding formula for `centralGenFun`. -/
theorem centralGenFun_def :
    centralGenFun = fun s : ℂ ↦
      (1 - s) / ((1 - 4 * s) ^ (1 / 2 : ℂ) * ((1 - 4 * s) ^ (1 / 2 : ℂ) + s)) := by
  funext s
  rw [centralGenFun]

/-- Evaluation formula for `centralGenFun`. -/
@[simp, grind =]
theorem centralGenFun_apply (s : ℂ) :
    centralGenFun s =
      (1 - s) / ((1 - 4 * s) ^ (1 / 2 : ℂ) * ((1 - 4 * s) ^ (1 / 2 : ℂ) + s)) := by
  rw [centralGenFun]

/-- Maximal slit-plane analyticity domain `{s : ℂ | 1 - 4 * s ∈ slitPlane ∧ s ≠ -2 - √5}` for
`centralGenFun`. -/
def centralAnalyticDomain : Set ℂ :=
  {s : ℂ | 1 - 4 * s ∈ Complex.slitPlane ∧ s ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ)}

/-- Unfolding formula for `centralAnalyticDomain`. -/
theorem centralAnalyticDomain_def :
    centralAnalyticDomain =
      {s : ℂ | 1 - 4 * s ∈ Complex.slitPlane ∧ s ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ)} := by
  rw [centralAnalyticDomain]

/-- Membership characterization for `centralAnalyticDomain`. -/
@[simp, grind =]
theorem mem_centralAnalyticDomain {s : ℂ} :
    s ∈ centralAnalyticDomain ↔
      1 - 4 * s ∈ Complex.slitPlane ∧ s ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ) := by
  rw [centralAnalyticDomain]
  rfl

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  simp [one_div]

private lemma re_cpow_half_pos_of_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re]
  have hlt_pi : z.arg < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  have hgt_npi : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
  have him : z.arg / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos : 0 < Real.cos (z.arg / 2) := Real.cos_pos_of_mem_Ioo him
  have him_prod : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
      show (1 / 2 : ℂ).im = 0 by norm_num, mul_zero, zero_add, Complex.log_im]
    ring
  rw [him_prod]
  exact mul_pos (Real.exp_pos _) hcos

private lemma sqrt5_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  exact ⟨by nlinarith, by nlinarith⟩

private lemma csqrt5_sq : ((Real.sqrt 5 : ℂ)) ^ 2 = 5 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma quad_factor_s (s : ℂ) :
    s ^ 2 + 4 * s - 1 =
      (s - ((Real.sqrt 5 - 2 : ℝ) : ℂ)) * (s - ((-2 - Real.sqrt 5 : ℝ) : ℂ)) := by
  push_cast
  linear_combination csqrt5_sq

/-- The domain `centralAnalyticDomain` is an open subset of `ℂ`. -/
theorem isOpen_centralAnalyticDomain : IsOpen centralAnalyticDomain := by
  rw [centralAnalyticDomain_def]
  exact (Complex.isOpen_slitPlane.preimage (by fun_prop)).inter isOpen_ne

/-- The punctured closed disc `closedBall 0 (1 / 4) \ {1 / 4}` is contained in
`centralAnalyticDomain`. -/
theorem closedBall_quarter_diff_subset_centralAnalyticDomain :
    Metric.closedBall (0 : ℂ) (1 / 4) \ {(1 / 4 : ℂ)} ⊆ centralAnalyticDomain := by
  intro s ⟨hs_ball, hs_ne⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hs_ball
  rw [Set.mem_singleton_iff] at hs_ne
  rw [mem_centralAnalyticDomain]
  refine ⟨?_, ?_⟩
  · rw [Complex.mem_slitPlane_iff]
    left
    have hw_norm : ‖4 * s‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    have hw_sq : (4 * s).re ^ 2 + (4 * s).im ^ 2 ≤ 1 := by
      have hnsq : (4 * s).re ^ 2 + (4 * s).im ^ 2 = ‖4 * s‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      nlinarith [norm_nonneg (4 * s)]
    have hre_le : (4 * s).re ≤ 1 := by nlinarith [sq_nonneg (4 * s).im]
    have hre_lt : (4 * s).re < 1 := by
      rcases lt_or_eq_of_le hre_le with hlt | heq
      · exact hlt
      · exfalso
        have him0 : (4 * s).im = 0 := by nlinarith [sq_nonneg (4 * s).im]
        have h4s : 4 * s = 1 := Complex.ext (by simp [heq]) (by simp [him0])
        exact hs_ne (by linear_combination (1 / 4 : ℂ) * h4s)
    have h1 : (1 - 4 * s).re = 1 - (4 * s).re := by simp
    linarith
  · intro heq
    have hnorm : ‖((-2 - Real.sqrt 5 : ℝ) : ℂ)‖ ≤ 1 / 4 := heq ▸ hs_ball
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    have h5 := sqrt5_bounds.1
    have habs : |-2 - Real.sqrt 5| = 2 + Real.sqrt 5 := by
      rw [abs_of_neg (by linarith)]
      ring
    linarith

private lemma one_sub_four_mul_mem_slitPlane_of_norm_lt {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    1 - 4 * s ∈ Complex.slitPlane := by
  refine (closedBall_quarter_diff_subset_centralAnalyticDomain ⟨?_, ?_⟩).1
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hs.le
  · rw [Set.mem_singleton_iff]
    intro heq
    rw [heq] at hs
    norm_num at hs

private lemma csqrt_add_self_ne_zero {s : ℂ} (hs : s ∈ centralAnalyticDomain) :
    (1 - 4 * s) ^ (1 / 2 : ℂ) + s ≠ 0 := by
  rcases mem_centralAnalyticDomain.mp hs with ⟨hslit, hne_neg⟩
  intro hsum
  have heq : (1 - 4 * s) ^ (1 / 2 : ℂ) = -s := eq_neg_of_add_eq_zero_left hsum
  have hsq : 1 - 4 * s = s ^ 2 := by
    calc 1 - 4 * s = ((1 - 4 * s) ^ (1 / 2 : ℂ)) ^ 2 := (cpow_half_sq _).symm
      _ = (-s) ^ 2 := by rw [heq]
      _ = s ^ 2 := neg_sq s
  have hquad : s ^ 2 + 4 * s - 1 = 0 := by linear_combination -hsq
  rw [quad_factor_s] at hquad
  rcases mul_eq_zero.mp hquad with hroot1 | hroot2
  · have hs_val : s = ((Real.sqrt 5 - 2 : ℝ) : ℂ) := sub_eq_zero.mp hroot1
    have hre_pos : 0 < ((1 - 4 * s) ^ (1 / 2 : ℂ)).re := re_cpow_half_pos_of_mem_slitPlane hslit
    rw [heq, hs_val] at hre_pos
    simp only [Complex.neg_re, Complex.ofReal_re] at hre_pos
    linarith [sqrt5_bounds.1]
  · exact hne_neg (sub_eq_zero.mp hroot2)

/-- The rationalized generating function `centralGenFun` is complex-differentiable on
`centralAnalyticDomain`. -/
theorem differentiableOn_centralGenFun :
    DifferentiableOn ℂ centralGenFun centralAnalyticDomain := by
  intro s hs
  rw [centralGenFun_def]
  have hslit : 1 - 4 * s ∈ Complex.slitPlane := (mem_centralAnalyticDomain.mp hs).1
  have hinner : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - 4 * w) s := by fun_prop
  have hsqrt : DifferentiableAt ℂ (fun w : ℂ ↦ (1 - 4 * w) ^ (1 / 2 : ℂ)) s :=
    hinner.cpow_const hslit
  have hnum : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) s := by fun_prop
  have hden : DifferentiableAt ℂ
      (fun w : ℂ ↦ (1 - 4 * w) ^ (1 / 2 : ℂ) * ((1 - 4 * w) ^ (1 / 2 : ℂ) + w)) s :=
    hsqrt.mul (hsqrt.add differentiableAt_id)
  have hsqrt_ne : (1 - 4 * s) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have := cpow_half_sq (1 - 4 * s)
    rw [h0, zero_pow two_ne_zero] at this
    exact Complex.slitPlane_ne_zero hslit this.symm
  have hden_ne : (1 - 4 * s) ^ (1 / 2 : ℂ) * ((1 - 4 * s) ^ (1 / 2 : ℂ) + s) ≠ 0 :=
    mul_ne_zero hsqrt_ne (csqrt_add_self_ne_zero hs)
  exact (hnum.div hden hden_ne).differentiableWithinAt

/-- Away from `s = 1 / 4` and the roots of `s^2 + 4s - 1 = 0`, the literal radical expression
`centralGenFunFormula` agrees with `centralGenFun`. -/
theorem centralGenFunFormula_eq_centralGenFun {s : ℂ} (h4s : 1 - 4 * s ≠ 0)
    (hquad : s ^ 2 + 4 * s - 1 ≠ 0) :
    centralGenFunFormula s = centralGenFun s := by
  rw [centralGenFunFormula_apply, centralGenFun_apply]
  set r : ℂ := (1 - 4 * s) ^ (1 / 2 : ℂ)
  have hr_sq : r ^ 2 = 1 - 4 * s := cpow_half_sq (1 - 4 * s)
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hr_sq
    exact h4s hr_sq.symm
  have hprod : (r - s) * (r + s) = -(s ^ 2 + 4 * s - 1) := by
    linear_combination hr_sq
  have hr_add_ne : r + s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact hquad (by linear_combination hprod)
  have hq_eq : s ^ 2 + 4 * s - 1 = -(r - s) * (r + s) := by
    linear_combination hprod
  have hr_sub_ne : r - s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hquad (by linear_combination hprod)
  rw [hq_eq]
  field_simp [hr_ne, hr_add_ne, hr_sub_ne]
  ring

/-- The literal formula `centralGenFunFormula` has a removable singularity at `s = √5 - 2`,
converging to `centralGenFun (√5 - 2)` along punctured neighborhoods. -/
theorem tendsto_centralGenFunFormula_removable :
    Tendsto centralGenFunFormula (𝓝[≠] ((Real.sqrt 5 - 2 : ℝ) : ℂ))
      (𝓝 (centralGenFun ((Real.sqrt 5 - 2 : ℝ) : ℂ))) := by
  set s₀ : ℂ := ((Real.sqrt 5 - 2 : ℝ) : ℂ)
  have hs₀_norm : ‖s₀‖ < 1 / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sqrt5_bounds.1])]
    linarith [sqrt5_bounds.2]
  have hs₀_mem : s₀ ∈ centralAnalyticDomain := by
    refine closedBall_quarter_diff_subset_centralAnalyticDomain ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hs₀_norm.le
    · rw [Set.mem_singleton_iff]
      intro heq
      rw [heq] at hs₀_norm
      norm_num at hs₀_norm
  have hcont : ContinuousAt centralGenFun s₀ :=
    (differentiableOn_centralGenFun.analyticOnNhd isOpen_centralAnalyticDomain s₀ hs₀_mem
      ).continuousAt
  have htend : Tendsto centralGenFun (𝓝[≠] s₀) (𝓝 (centralGenFun s₀)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hne_other : s₀ ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ) := (mem_centralAnalyticDomain.mp hs₀_mem).2
  have hev_dom : ∀ᶠ s in 𝓝[≠] s₀, s ∈ centralAnalyticDomain :=
    nhdsWithin_le_nhds (isOpen_centralAnalyticDomain.mem_nhds hs₀_mem)
  have hev_other : ∀ᶠ s in 𝓝[≠] s₀, s ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ) :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne_other)
  have hev_self : ∀ᶠ s in 𝓝[≠] s₀, s ≠ s₀ := eventually_mem_nhdsWithin
  filter_upwards [hev_dom, hev_other, hev_self] with s hs_dom hs_other hs_self
  symm
  refine centralGenFunFormula_eq_centralGenFun
    (Complex.slitPlane_ne_zero (mem_centralAnalyticDomain.mp hs_dom).1) ?_
  rw [quad_factor_s]
  exact mul_ne_zero (sub_ne_zero.mpr hs_self) (sub_ne_zero.mpr hs_other)

/-- Algebraic branch-point decomposition of `centralGenFun` near `s = 1 / 4` into an analytic
regular part `(s - 1) / (s^2 + 4s - 1)` plus `((s - s^2) / (s^2 + 4s - 1)) / (1 - s / (1/4))^(1/2)`.
-/
theorem centralGenFun_eq_singularity_decomp {s : ℂ} (h4s : 1 - 4 * s ≠ 0)
    (hquad : s ^ 2 + 4 * s - 1 ≠ 0) :
    centralGenFun s =
      (s - 1) / (s ^ 2 + 4 * s - 1) +
        ((s - s ^ 2) / (s ^ 2 + 4 * s - 1)) /
          (1 - s / (1 / 4 : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) := by
  rw [← centralGenFunFormula_eq_centralGenFun h4s hquad, centralGenFunFormula_apply]
  have harg : 1 - s / (1 / 4 : ℂ) = 1 - 4 * s := by ring
  have hexp : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
  rw [harg, hexp]
  set r : ℂ := (1 - 4 * s) ^ (1 / 2 : ℂ)
  have hr_ne : r ≠ 0 := by
    intro h0
    have hsq : r ^ 2 = 1 - 4 * s := cpow_half_sq (1 - 4 * s)
    rw [h0, zero_pow two_ne_zero] at hsq
    exact h4s hsq.symm
  field_simp [hquad, hr_ne]
  ring

/-! ### Cauchy circle-integral diagonal extraction on `|z| = 1 / 3` -/

/-- Diagonal contour integrand `F_s(z) = z⁻¹ * G(z, s / z)` in Stanley's analytic diagonal
extraction. -/
noncomputable def diagIntegrand (s z : ℂ) : ℂ :=
  z⁻¹ * bivarGenFun z (s / z)

/-- Unfolding formula for `diagIntegrand`. -/
theorem diagIntegrand_def :
    diagIntegrand = fun s z : ℂ ↦ z⁻¹ * bivarGenFun z (s / z) := by
  funext s z
  rw [diagIntegrand]

/-- Evaluation formula for `diagIntegrand`. -/
@[simp, grind =]
theorem diagIntegrand_apply (s z : ℂ) :
    diagIntegrand s z = z⁻¹ * bivarGenFun z (s / z) := by
  rw [diagIntegrand]

private lemma term_circleIntegral_eval (s : ℂ) (p : ℕ × ℕ) :
    (∮ z in C(0, 1 / 3),
        z⁻¹ * ((binomiacci p.1 p.2 : ℂ) * z ^ p.2 * (s / z) ^ p.1)) =
      if p.1 = p.2 then ((binomiacci p.2 p.2 : ℂ) * s ^ p.2) * (2 * Real.pi * Complex.I)
      else 0 := by
  have hcongr : (∮ z in C(0, 1 / 3),
        z⁻¹ * ((binomiacci p.1 p.2 : ℂ) * z ^ p.2 * (s / z) ^ p.1)) =
      ((binomiacci p.1 p.2 : ℂ) * s ^ p.1) *
        (∮ z in C(0, 1 / 3), (z - 0) ^ ((p.2 : ℤ) - 1 - (p.1 : ℤ))) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr (by positivity) fun z hz ↦ ?_
    have hz_norm : ‖z‖ = 1 / 3 := by simpa using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [sub_zero, zpow_sub₀ hz0, zpow_sub₀ hz0, zpow_natCast, zpow_natCast, zpow_one, div_pow]
    field_simp [hz0]
  rw [hcongr]
  split_ifs with heq
  · rw [heq]
    have hexp : (p.2 : ℤ) - 1 - (p.2 : ℤ) = -1 := by omega
    rw [hexp]
    have hinv : (∮ z in C(0, 1 / 3), (z - 0) ^ (-1 : ℤ)) = 2 * Real.pi * Complex.I := by
      simpa only [zpow_neg_one] using
        circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num : (1 / 3 : ℝ) ≠ 0)
    rw [hinv]
  · have hne : (p.2 : ℤ) - 1 - (p.1 : ℤ) ≠ -1 := by omega
    rw [circleIntegral.integral_sub_zpow_of_ne hne, mul_zero]

private lemma hasSum_diagonal_circleIntegral {s : ℂ} (hs : ‖s‖ < 1 / 12) :
    HasSum (fun n : ℕ ↦ (binomiacci n n : ℂ) * s ^ n)
      ((2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z))) := by
  let R : ℝ := 1 / 3
  have hR_pos : 0 < R := by norm_num [R]
  let term : ℕ × ℕ → ℂ → ℂ := fun p z ↦
    z⁻¹ * ((binomiacci p.1 p.2 : ℂ) * z ^ p.2 * (s / z) ^ p.1)
  have hbound_sum : Summable fun p : ℕ × ℕ ↦ (6 * ‖s‖) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by
    have h1 : Summable fun k : ℕ ↦ (6 * ‖s‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    have h2 : Summable fun n : ℕ ↦ (2 / 3 : ℝ) ^ n :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    exact h1.mul_of_nonneg h2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hdom : HasSum (fun p : ℕ × ℕ ↦ ∮ z in C(0, R), term p z)
      (∮ z in C(0, R), z⁻¹ * bivarGenFun z (s / z)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _θ ↦ (6 * ‖s‖) ^ p.1 * (2 / 3 : ℝ) ^ p.2)
      (fun p ↦ ?_) (fun p ↦ ?_) (Eventually.of_forall fun _ _ ↦ hbound_sum)
      intervalIntegrable_const (Eventually.of_forall fun θ _ ↦ ?_)
    · have hcont : Continuous fun θ : ℝ ↦
          deriv (circleMap 0 R) θ • term p (circleMap 0 R θ) := by
        simp only [deriv_circleMap, term, smul_eq_mul]
        refine Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)
        · exact (continuous_circleMap 0 R).inv₀ fun θ ↦ circleMap_ne_center hR_pos.ne'
        · refine Continuous.mul (continuous_const.mul ((continuous_circleMap 0 R).pow _)) ?_
          exact (continuous_const.div (continuous_circleMap 0 R)
            fun θ ↦ circleMap_ne_center hR_pos.ne').pow _
      exact hcont.aestronglyMeasurable
    · refine Eventually.of_forall fun θ _ ↦ ?_
      have hz_norm : ‖circleMap 0 R θ‖ = 1 / 3 := by simp [R]
      have hderiv_norm : ‖deriv (circleMap 0 R) θ‖ = 1 / 3 := by
        rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hR_pos, Complex.norm_I]
        norm_num [R]
      rw [norm_smul, hderiv_norm]
      dsimp only [term]
      rw [norm_mul, norm_inv, hz_norm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
        norm_pow, norm_div, hz_norm]
      have hbin : (binomiacci p.1 p.2 : ℝ) ≤ 2 ^ p.1 * 2 ^ p.2 := by
        exact_mod_cast (binomiacci_le_two_pow p.1 p.2).trans_eq (pow_add 2 p.1 p.2)
      have hrew : (1 / 3 : ℝ) * ((1 / 3 : ℝ)⁻¹ *
          ((binomiacci p.1 p.2 : ℝ) * (1 / 3) ^ p.2 * (‖s‖ / (1 / 3)) ^ p.1)) =
          (binomiacci p.1 p.2 : ℝ) * (1 / 3) ^ p.2 * (3 * ‖s‖) ^ p.1 := by
        have h3 : ‖s‖ / (1 / 3 : ℝ) = 3 * ‖s‖ := by ring
        rw [h3]
        ring
      rw [hrew]
      calc (binomiacci p.1 p.2 : ℝ) * (1 / 3) ^ p.2 * (3 * ‖s‖) ^ p.1
          ≤ (2 ^ p.1 * 2 ^ p.2) * (1 / 3) ^ p.2 * (3 * ‖s‖) ^ p.1 := by gcongr
        _ = (2 ^ p.1 * (3 * ‖s‖) ^ p.1) * (2 ^ p.2 * (1 / 3 : ℝ) ^ p.2) := by ring
        _ = (6 * ‖s‖) ^ p.1 * (2 / 3 : ℝ) ^ p.2 := by
            rw [← mul_pow, ← mul_pow]
            ring_nf
    · have hz_norm : ‖circleMap 0 R θ‖ = 1 / 3 := by simp [R]
      have h5 : (2 : ℝ) < Real.sqrt 5 := sqrt5_bounds.1
      have hz_lt : ‖circleMap 0 R θ‖ < (Real.sqrt 5 - 1) / 2 := by linarith
      have hw_lt : ‖s / circleMap 0 R θ‖ < (Real.sqrt 5 - 1) / 2 := by
        rw [norm_div, hz_norm]
        linarith
      have hzw_lt : ‖circleMap 0 R θ‖ + ‖s / circleMap 0 R θ‖ < 1 := by
        rw [norm_div, hz_norm]
        linarith
      have hbiv := (hasSum_bivar_binomiacci hz_lt hw_lt hzw_lt).mul_left (circleMap 0 R θ)⁻¹
      simpa only [smul_eq_mul, term] using hbiv.mul_left (deriv (circleMap 0 R) θ)
  have hdom' : HasSum (fun p : ℕ × ℕ ↦
        if p.1 = p.2 then ((binomiacci p.2 p.2 : ℂ) * s ^ p.2) * (2 * Real.pi * Complex.I)
        else 0)
      (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z)) := by
    refine hdom.congr_fun fun p ↦ ?_
    exact (term_circleIntegral_eval s p).symm
  let diag : ℕ → ℕ × ℕ := fun n ↦ (n, n)
  have hdiag_inj : Function.Injective diag := fun m n h ↦ (Prod.mk.inj h).1
  have hdiag_comp : HasSum ((fun p : ℕ × ℕ ↦
        if p.1 = p.2 then ((binomiacci p.2 p.2 : ℂ) * s ^ p.2) * (2 * Real.pi * Complex.I)
        else 0) ∘ diag)
      (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z)) := by
    refine (hdiag_inj.hasSum_iff ?_).mpr hdom'
    intro p hp
    have hne : p.1 ≠ p.2 := fun heq ↦ hp ⟨p.2, Prod.ext heq.symm rfl⟩
    simp [hne]
  have hdiag_sum : HasSum (fun n : ℕ ↦
        ((binomiacci n n : ℂ) * s ^ n) * (2 * Real.pi * Complex.I))
      (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z)) :=
    hdiag_comp.congr_fun fun n ↦ by simp [diag]
  have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  convert hdiag_sum.mul_left (2 * Real.pi * Complex.I)⁻¹ using 1
  ext n
  field_simp [h2pi_ne]

/-- Cauchy diagonal extraction on the circle `|z| = 1 / 3`: for `‖s‖ < 1 / 12`, the central
Binomiacci series equals `(2πi)⁻¹ ∮_{|z|=1/3} z⁻¹ G(z, s / z) dz`. -/
theorem diagonal_circleIntegral_eq_tsum {s : ℂ} (hs : ‖s‖ < 1 / 12) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z)) =
      ∑' n : ℕ, (binomiacci n n : ℂ) * s ^ n :=
  (hasSum_diagonal_circleIntegral hs).tsum_eq.symm

/-! ### Simple poles inside `|z| < 1 / 3` and explicit residue evaluation -/

/-- First enclosed simple pole `z₁(s) = (1 - √(1 - 4s)) / 2` of `diagIntegrand s`, coming from the
denominator factor `z - s - z^2`. -/
noncomputable def poleZ1 (s : ℂ) : ℂ :=
  (1 - (1 - 4 * s) ^ (1 / 2 : ℂ)) / 2

/-- Unfolding formula for `poleZ1`. -/
theorem poleZ1_def : poleZ1 = fun s : ℂ ↦ (1 - (1 - 4 * s) ^ (1 / 2 : ℂ)) / 2 := by
  funext s
  rw [poleZ1]

/-- Evaluation formula for `poleZ1`. -/
@[simp, grind =]
theorem poleZ1_apply (s : ℂ) : poleZ1 s = (1 - (1 - 4 * s) ^ (1 / 2 : ℂ)) / 2 := by
  rw [poleZ1]

/-- Second enclosed simple pole `z₂(s) = ((1 + √5) / 2) * s` of `diagIntegrand s`, coming from the
denominator factor `z^2 - z s - s^2`. -/
noncomputable def poleZ2 (s : ℂ) : ℂ :=
  (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * s

/-- Unfolding formula for `poleZ2`. -/
theorem poleZ2_def : poleZ2 = fun s : ℂ ↦ (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * s := by
  funext s
  rw [poleZ2]

/-- Evaluation formula for `poleZ2`. -/
@[simp, grind =]
theorem poleZ2_apply (s : ℂ) : poleZ2 s = (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ) * s := by
  rw [poleZ2]

/-- Third enclosed simple pole `z₃(s) = ((1 - √5) / 2) * s` of `diagIntegrand s`, coming from the
denominator factor `z^2 - z s - s^2`. -/
noncomputable def poleZ3 (s : ℂ) : ℂ :=
  (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * s

/-- Unfolding formula for `poleZ3`. -/
theorem poleZ3_def : poleZ3 = fun s : ℂ ↦ (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * s := by
  funext s
  rw [poleZ3]

/-- Evaluation formula for `poleZ3`. -/
@[simp, grind =]
theorem poleZ3_apply (s : ℂ) : poleZ3 s = (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ) * s := by
  rw [poleZ3]

private noncomputable def poleZ1Conj (s : ℂ) : ℂ :=
  (1 + (1 - 4 * s) ^ (1 / 2 : ℂ)) / 2

private noncomputable def diagRatIntegrand (s z : ℂ) : ℂ :=
  (z * (z - s - z ^ 2 + z * s - z * s ^ 2)) /
    ((1 - z - z ^ 2) * (z - s - z ^ 2) * (z ^ 2 - z * s - s ^ 2))

private lemma diagIntegrand_eq_diagRatIntegrand {s z : ℂ} (hz : z ≠ 0) :
    diagIntegrand s z = diagRatIntegrand s z := by
  rw [diagIntegrand_apply, bivarGenFun_apply, diagRatIntegrand]
  have hnum : 1 - z - s / z + z * (s / z) - z ^ 2 * (s / z) ^ 2 =
      (z - s - z ^ 2 + z * s - z * s ^ 2) / z := by
    field_simp [hz]
    ring
  have hden : (1 - z - z ^ 2) * (1 - s / z - (s / z) ^ 2) * (1 - z - s / z) =
      ((1 - z - z ^ 2) * (z - s - z ^ 2) * (z ^ 2 - z * s - s ^ 2)) / z ^ 3 := by
    field_simp [hz]
    ring
  rw [hnum, hden]
  by_cases hD : (1 - z - z ^ 2) * (z - s - z ^ 2) * (z ^ 2 - z * s - s ^ 2) = 0
  · simp [hD]
  · field_simp [hz, hD]

private lemma factor_z_sub_s_sub_sq (s z : ℂ) :
    z - s - z ^ 2 = -(z - poleZ1 s) * (z - poleZ1Conj s) := by
  rw [poleZ1_apply, poleZ1Conj]
  linear_combination -(1 / 4 : ℂ) * cpow_half_sq (1 - 4 * s)

private lemma factor_z_sq_sub_zs_sub_s_sq (s z : ℂ) :
    z ^ 2 - z * s - s ^ 2 = (z - poleZ2 s) * (z - poleZ3 s) := by
  rw [poleZ2_apply, poleZ3_apply]
  push_cast
  linear_combination (s ^ 2 / 4) * csqrt5_sq

private lemma quad_s_ne_zero_of_norm_lt {s : ℂ} (hs : ‖s‖ < 1 / 12) :
    s ^ 2 + 4 * s - 1 ≠ 0 := by
  have hnorm : ‖s ^ 2 + 4 * s‖ < 1 := by
    calc ‖s ^ 2 + 4 * s‖ ≤ ‖s ^ 2‖ + ‖4 * s‖ := norm_add_le _ _
      _ = ‖s‖ ^ 2 + 4 * ‖s‖ := by rw [norm_pow, norm_mul, Complex.norm_ofNat]
      _ < (1 / 12 : ℝ) ^ 2 + 4 * (1 / 12 : ℝ) := by nlinarith [norm_nonneg s]
      _ < 1 := by norm_num
  intro h0
  have heq : s ^ 2 + 4 * s = 1 := by linear_combination h0
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma bezout_quad_factors (s z : ℂ) :
    s ^ 2 * (s ^ 2 + 4 * s - 1) =
      -((1 - s) * z + 2 * s ^ 2) * (z - s - z ^ 2) +
        ((1 - s) ^ 2 - (1 - s) * z - 2 * s ^ 2) * (z ^ 2 - z * s - s ^ 2) := by
  ring

private lemma one_sub_z_sub_sq_ne_zero_on_closedBall {z : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) (1 / 3)) :
    1 - z - z ^ 2 ≠ 0 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hnorm : ‖z + z ^ 2‖ < 1 := by
    calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ = ‖z‖ + ‖z‖ ^ 2 := by rw [norm_pow]
      _ ≤ 1 / 3 + (1 / 3 : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
      _ < 1 := by norm_num
  intro h0
  have heq : z + z ^ 2 = 1 := by linear_combination -h0
  rw [heq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma half_lt_norm_poleZ1Conj {s : ℂ} (hs : ‖s‖ < 1 / 12) :
    1 / 2 < ‖poleZ1Conj s‖ := by
  have hslit : 1 - 4 * s ∈ Complex.slitPlane :=
    one_sub_four_mul_mem_slitPlane_of_norm_lt (by linarith)
  have hre : 0 < ((1 - 4 * s) ^ (1 / 2 : ℂ)).re := re_cpow_half_pos_of_mem_slitPlane hslit
  have hconj_re : 1 / 2 < (poleZ1Conj s).re := by
    rw [poleZ1Conj]
    have hdiv : ((1 + (1 - 4 * s) ^ (1 / 2 : ℂ)) / 2).re =
        (1 + ((1 - 4 * s) ^ (1 / 2 : ℂ)).re) / 2 := by simp [add_div]
    linarith
  exact hconj_re.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))

private lemma poleZ1_mem_ball_and_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    poleZ1 s ∈ Metric.ball (0 : ℂ) (1 / 3) ∧ poleZ1 s ≠ 0 := by
  have hconj_gt : 1 / 2 < ‖poleZ1Conj s‖ := half_lt_norm_poleZ1Conj hs
  have hconj_ne : poleZ1Conj s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hprod : poleZ1 s * poleZ1Conj s = s := by
    have h := factor_z_sub_s_sub_sq s 0
    linear_combination h
  have heq : poleZ1 s = s / poleZ1Conj s := eq_div_of_mul_eq hconj_ne hprod
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, heq, norm_div]
    rw [div_lt_iff₀ (norm_pos_iff.mpr hconj_ne)]
    nlinarith [norm_nonneg s]
  · rw [heq]
    exact div_ne_zero hs0 hconj_ne

private lemma poleZ2_mem_ball_and_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    poleZ2 s ∈ Metric.ball (0 : ℂ) (1 / 3) ∧ poleZ2 s ≠ 0 := by
  have h5 := sqrt5_bounds
  have hphi_pos : 0 < (1 + Real.sqrt 5) / 2 := by linarith
  have hphi_lt : (1 + Real.sqrt 5) / 2 < 2 := by linarith
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, poleZ2_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hphi_pos]
    nlinarith [norm_nonneg s]
  · rw [poleZ2_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hphi_pos.ne') hs0

private lemma poleZ3_mem_ball_and_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    poleZ3 s ∈ Metric.ball (0 : ℂ) (1 / 3) ∧ poleZ3 s ≠ 0 := by
  have h5 := sqrt5_bounds
  have hpsi_neg : (1 - Real.sqrt 5) / 2 < 0 := by linarith
  have hpsi_abs : |(1 - Real.sqrt 5) / 2| < 1 := by
    rw [abs_of_neg hpsi_neg]
    linarith
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, poleZ3_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    nlinarith [norm_nonneg s, abs_nonneg ((1 - Real.sqrt 5) / 2)]
  · rw [poleZ3_apply]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hpsi_neg.ne) hs0

private lemma poles_pairwise_distinct {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    poleZ1 s ≠ poleZ2 s ∧ poleZ1 s ≠ poleZ3 s ∧ poleZ2 s ≠ poleZ3 s := by
  have hquad_ne : s ^ 2 + 4 * s - 1 ≠ 0 := quad_s_ne_zero_of_norm_lt hs
  have hno_common : ∀ z : ℂ, z - s - z ^ 2 = 0 → z ^ 2 - z * s - s ^ 2 ≠ 0 := by
    intro z h1 h2
    have hb := bezout_quad_factors s z
    rw [h1, h2, mul_zero, mul_zero, add_zero] at hb
    exact mul_ne_zero (pow_ne_zero 2 hs0) hquad_ne hb
  have hz1_root : poleZ1 s - s - poleZ1 s ^ 2 = 0 := by
    rw [factor_z_sub_s_sub_sq, sub_self, neg_zero, zero_mul]
  have hz2_root : poleZ2 s ^ 2 - poleZ2 s * s - s ^ 2 = 0 := by
    rw [factor_z_sq_sub_zs_sub_s_sq, sub_self, zero_mul]
  have hz3_root : poleZ3 s ^ 2 - poleZ3 s * s - s ^ 2 = 0 := by
    rw [factor_z_sq_sub_zs_sub_s_sq, sub_self, mul_zero]
  refine ⟨fun h12 ↦ hno_common (poleZ1 s) hz1_root (h12 ▸ hz2_root),
    fun h13 ↦ hno_common (poleZ1 s) hz1_root (h13 ▸ hz3_root), ?_⟩
  intro h23
  have hdiff : poleZ2 s - poleZ3 s = (Real.sqrt 5 : ℂ) * s := by
    rw [poleZ2_apply, poleZ3_apply]
    push_cast
    ring
  rw [h23, sub_self] at hdiff
  have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [sqrt5_bounds.1])
  exact mul_ne_zero h5_ne hs0 hdiff.symm

private lemma residue_diagIntegrand_of_simple_pole {s p : ℂ} {g : ℂ → ℂ} (hp0 : p ≠ 0)
    (hg_an : AnalyticAt ℂ g p)
    (hfac : ∀ z : ℂ, diagRatIntegrand s z = g z / (z - p)) :
    TauCeti.Contour.residue (diagIntegrand s) p = g p := by
  have hev : diagIntegrand s =ᶠ[𝓝[≠] p] fun z ↦ g z / (z - p) ^ (0 + 1) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp0)] with z hz0
    rw [diagIntegrand_eq_diagRatIntegrand hz0, hfac z, pow_one]
  rw [TauCeti.Contour.residue_congr_nhdsNE hev,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt hg_an 0]
  simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]

/-- Residue of `diagIntegrand s` at the first simple pole `poleZ1 s` for `0 < ‖s‖ < 1 / 12`. -/
theorem residue_diagIntegrand_poleZ1 {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    TauCeti.Contour.residue (diagIntegrand s) (poleZ1 s) =
      s * (1 - s) / ((1 - 4 * s) ^ (1 / 2 : ℂ) * (s ^ 2 + 4 * s - 1)) := by
  have hp1 := poleZ1_mem_ball_and_ne_zero hs0 hs
  have hconj_gt : 1 / 2 < ‖poleZ1Conj s‖ := half_lt_norm_poleZ1Conj hs
  have hp1_norm : ‖poleZ1 s‖ < 1 / 3 := by simpa using hp1.1
  have hne_conj : poleZ1 s - poleZ1Conj s ≠ 0 := by
    intro h0
    have heq := sub_eq_zero.mp h0
    rw [heq] at hp1_norm
    linarith
  have h1mz : 1 - poleZ1 s - poleZ1 s ^ 2 ≠ 0 :=
    one_sub_z_sub_sq_ne_zero_on_closedBall (Metric.ball_subset_closedBall hp1.1)
  have hquad_z1 : poleZ1 s ^ 2 - poleZ1 s * s - s ^ 2 ≠ 0 := by
    intro h0
    have hz1_root : poleZ1 s - s - poleZ1 s ^ 2 = 0 := by
      rw [factor_z_sub_s_sub_sq, sub_self, neg_zero, zero_mul]
    have hb := bezout_quad_factors s (poleZ1 s)
    rw [hz1_root, h0, mul_zero, mul_zero, add_zero] at hb
    exact mul_ne_zero (pow_ne_zero 2 hs0) (quad_s_ne_zero_of_norm_lt hs) hb
  let g : ℂ → ℂ := fun z ↦
    (z * (z - s - z ^ 2 + z * s - z * s ^ 2)) /
      (-((1 - z - z ^ 2) * (z - poleZ1Conj s) * (z ^ 2 - z * s - s ^ 2)))
  have hg_an : AnalyticAt ℂ g (poleZ1 s) := by
    refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h1mz hne_conj) hquad_z1)
  rw [residue_diagIntegrand_of_simple_pole hp1.2 hg_an fun z ↦ by
    rw [diagRatIntegrand]; nth_rw 2 [factor_z_sub_s_sub_sq]; dsimp only [g]; rw [div_div]
    congr 1; ring]
  dsimp only [g]
  have hz1_root : poleZ1 s - s - poleZ1 s ^ 2 = 0 := by
    rw [factor_z_sub_s_sub_sq, sub_self, neg_zero, zero_mul]
  have hprod_id : (1 - poleZ1 s - poleZ1 s ^ 2) * (poleZ1 s ^ 2 - poleZ1 s * s - s ^ 2) =
      (s ^ 2 + 4 * s - 1) * poleZ1 s ^ 2 := by
    have hpoly : ∀ z : ℂ, (1 - z - z ^ 2) * (z ^ 2 - z * s - s ^ 2) =
        (s ^ 2 + 4 * s - 1) * z ^ 2 + (z - s - z ^ 2) * (z ^ 2 + (2 - s) * z + s) := fun _ ↦ by
      ring
    rw [hpoly (poleZ1 s), hz1_root, zero_mul, add_zero]
  have hdiff_conj : poleZ1 s - poleZ1Conj s = -(1 - 4 * s) ^ (1 / 2 : ℂ) := by
    rw [poleZ1_apply, poleZ1Conj]
    ring
  have hnum_z1 : poleZ1 s * (poleZ1 s - s - poleZ1 s ^ 2 + poleZ1 s * s - poleZ1 s * s ^ 2) =
      poleZ1 s ^ 2 * s * (1 - s) := by
    linear_combination poleZ1 s * hz1_root
  have hden_z1 : -((1 - poleZ1 s - poleZ1 s ^ 2) * (poleZ1 s - poleZ1Conj s) *
      (poleZ1 s ^ 2 - poleZ1 s * s - s ^ 2)) =
      (1 - 4 * s) ^ (1 / 2 : ℂ) * (s ^ 2 + 4 * s - 1) * poleZ1 s ^ 2 := by
    calc -((1 - poleZ1 s - poleZ1 s ^ 2) * (poleZ1 s - poleZ1Conj s) *
          (poleZ1 s ^ 2 - poleZ1 s * s - s ^ 2))
        = -(((1 - poleZ1 s - poleZ1 s ^ 2) * (poleZ1 s ^ 2 - poleZ1 s * s - s ^ 2)) *
            (poleZ1 s - poleZ1Conj s)) := by ring
      _ = -(((s ^ 2 + 4 * s - 1) * poleZ1 s ^ 2) * (-(1 - 4 * s) ^ (1 / 2 : ℂ))) := by
          rw [hprod_id, hdiff_conj]
      _ = (1 - 4 * s) ^ (1 / 2 : ℂ) * (s ^ 2 + 4 * s - 1) * poleZ1 s ^ 2 := by ring
  rw [hnum_z1, hden_z1]
  have hsqrt_ne : (1 - 4 * s) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [← neg_ne_zero, ← hdiff_conj]
    exact hne_conj
  have hq_ne : s ^ 2 + 4 * s - 1 ≠ 0 := quad_s_ne_zero_of_norm_lt hs
  set r : ℂ := (1 - 4 * s) ^ (1 / 2 : ℂ)
  have hz1_ne : poleZ1 s ≠ 0 := hp1.2
  field_simp [hz1_ne, hsqrt_ne, hq_ne]

/-- Residue of `diagIntegrand s` at the second simple pole `poleZ2 s` for `0 < ‖s‖ < 1 / 12`. -/
theorem residue_diagIntegrand_poleZ2 {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    TauCeti.Contour.residue (diagIntegrand s) (poleZ2 s) =
      -2 / ((Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1)) := by
  have hp2 := poleZ2_mem_ball_and_ne_zero hs0 hs
  have hdist := poles_pairwise_distinct hs0 hs
  have h1mz : 1 - poleZ2 s - poleZ2 s ^ 2 ≠ 0 :=
    one_sub_z_sub_sq_ne_zero_on_closedBall (Metric.ball_subset_closedBall hp2.1)
  have hz2_sub_s : poleZ2 s - s - poleZ2 s ^ 2 ≠ 0 := by
    rw [factor_z_sub_s_sub_sq]
    have hconj_gt : 1 / 2 < ‖poleZ1Conj s‖ := half_lt_norm_poleZ1Conj hs
    have hp2_norm : ‖poleZ2 s‖ < 1 / 3 := by simpa using hp2.1
    have hne_c : poleZ2 s - poleZ1Conj s ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0] at hp2_norm; linarith
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hdist.1.symm)) hne_c
  let g : ℂ → ℂ := fun z ↦
    (z * (z - s - z ^ 2 + z * s - z * s ^ 2)) /
      ((1 - z - z ^ 2) * (z - s - z ^ 2) * (z - poleZ3 s))
  have hg_an : AnalyticAt ℂ g (poleZ2 s) := by
    refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (mul_ne_zero h1mz hz2_sub_s) (sub_ne_zero.mpr hdist.2.2)
  rw [residue_diagIntegrand_of_simple_pole hp2.2 hg_an fun z ↦ by
    rw [diagRatIntegrand, factor_z_sq_sub_zs_sub_s_sq]; dsimp only [g]; rw [div_div]
    congr 1; ring]
  dsimp only [g]
  have hz2_root : poleZ2 s ^ 2 - poleZ2 s * s - s ^ 2 = 0 := by
    rw [factor_z_sq_sub_zs_sub_s_sq, sub_self, zero_mul]
  have hnum_id : poleZ2 s * (poleZ2 s - s - poleZ2 s ^ 2 + poleZ2 s * s - poleZ2 s * s ^ 2) =
      s ^ 2 * (1 - poleZ2 s - poleZ2 s ^ 2) := by
    linear_combination (1 - poleZ2 s) * hz2_root
  have hfac_z2 : poleZ2 s - s - poleZ2 s ^ 2 =
      -(s / 2) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) := by
    rw [poleZ2_apply]
    push_cast
    linear_combination -(s ^ 2 / 4) * csqrt5_sq
  have hdiff23 : poleZ2 s - poleZ3 s = (Real.sqrt 5 : ℂ) * s := by
    rw [poleZ2_apply, poleZ3_apply]
    push_cast
    ring
  have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [sqrt5_bounds.1])
  have hlin_ne : (3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac_z2
    exact hz2_sub_s hfac_z2
  rw [hnum_id, hfac_z2, hdiff23]
  field_simp [h1mz, hs0, h5_ne, hlin_ne]

/-- Residue of `diagIntegrand s` at the third simple pole `poleZ3 s` for `0 < ‖s‖ < 1 / 12`. -/
theorem residue_diagIntegrand_poleZ3 {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    TauCeti.Contour.residue (diagIntegrand s) (poleZ3 s) =
      2 / ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) := by
  have hp3 := poleZ3_mem_ball_and_ne_zero hs0 hs
  have hdist := poles_pairwise_distinct hs0 hs
  have h1mz : 1 - poleZ3 s - poleZ3 s ^ 2 ≠ 0 :=
    one_sub_z_sub_sq_ne_zero_on_closedBall (Metric.ball_subset_closedBall hp3.1)
  have hz3_sub_s : poleZ3 s - s - poleZ3 s ^ 2 ≠ 0 := by
    rw [factor_z_sub_s_sub_sq]
    have hconj_gt : 1 / 2 < ‖poleZ1Conj s‖ := half_lt_norm_poleZ1Conj hs
    have hp3_norm : ‖poleZ3 s‖ < 1 / 3 := by simpa using hp3.1
    have hne_c : poleZ3 s - poleZ1Conj s ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0] at hp3_norm; linarith
    exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hdist.2.1.symm)) hne_c
  let g : ℂ → ℂ := fun z ↦
    (z * (z - s - z ^ 2 + z * s - z * s ^ 2)) /
      ((1 - z - z ^ 2) * (z - s - z ^ 2) * (z - poleZ2 s))
  have hg_an : AnalyticAt ℂ g (poleZ3 s) := by
    refine AnalyticAt.div (by fun_prop) (by fun_prop) ?_
    exact mul_ne_zero (mul_ne_zero h1mz hz3_sub_s) (sub_ne_zero.mpr hdist.2.2.symm)
  rw [residue_diagIntegrand_of_simple_pole hp3.2 hg_an fun z ↦ by
    rw [diagRatIntegrand, factor_z_sq_sub_zs_sub_s_sq]; dsimp only [g]; rw [div_div]
    congr 1; ring]
  dsimp only [g]
  have hz3_root : poleZ3 s ^ 2 - poleZ3 s * s - s ^ 2 = 0 := by
    rw [factor_z_sq_sub_zs_sub_s_sq, sub_self, mul_zero]
  have hnum_id : poleZ3 s * (poleZ3 s - s - poleZ3 s ^ 2 + poleZ3 s * s - poleZ3 s * s ^ 2) =
      s ^ 2 * (1 - poleZ3 s - poleZ3 s ^ 2) := by
    linear_combination (1 - poleZ3 s) * hz3_root
  have hprod_z3 : (poleZ3 s - s - poleZ3 s ^ 2) * (poleZ3 s - poleZ2 s) =
      (s ^ 2 / 2) * ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) := by
    rw [poleZ2_apply, poleZ3_apply]
    push_cast
    linear_combination (s ^ 2 / 2 + ((Real.sqrt 5 : ℂ) - 2) * s ^ 3 / 4) * csqrt5_sq
  have hlin_ne : (3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5 ≠ 0 := by
    intro h0
    have hmul_ne : (poleZ3 s - s - poleZ3 s ^ 2) * (poleZ3 s - poleZ2 s) ≠ 0 :=
      mul_ne_zero hz3_sub_s (sub_ne_zero.mpr hdist.2.2.symm)
    rw [hprod_z3, h0, mul_zero] at hmul_ne
    exact hmul_ne rfl
  have hassoc : (1 - poleZ3 s - poleZ3 s ^ 2) * (poleZ3 s - s - poleZ3 s ^ 2) *
      (poleZ3 s - poleZ2 s) =
      (1 - poleZ3 s - poleZ3 s ^ 2) *
        ((poleZ3 s - s - poleZ3 s ^ 2) * (poleZ3 s - poleZ2 s)) := by ring
  rw [hnum_id, hassoc, hprod_z3]
  field_simp [h1mz, hs0, hlin_ne]

/-- The sum of the residues of `diagIntegrand s` at `poleZ1 s`, `poleZ2 s`, and `poleZ3 s`
simplifies to `centralGenFunFormula s` for `0 < ‖s‖ < 1 / 12`. -/
theorem sum_residues_eq_centralGenFunFormula {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    TauCeti.Contour.residue (diagIntegrand s) (poleZ1 s) +
      TauCeti.Contour.residue (diagIntegrand s) (poleZ2 s) +
      TauCeti.Contour.residue (diagIntegrand s) (poleZ3 s) =
      centralGenFunFormula s := by
  rw [residue_diagIntegrand_poleZ1 hs0 hs, residue_diagIntegrand_poleZ2 hs0 hs,
    residue_diagIntegrand_poleZ3 hs0 hs, centralGenFunFormula_apply]
  have h5_ne : (Real.sqrt 5 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [sqrt5_bounds.1])
  have hquad_ne : s ^ 2 + 4 * s - 1 ≠ 0 := quad_s_ne_zero_of_norm_lt hs
  have hslit : 1 - 4 * s ∈ Complex.slitPlane :=
    one_sub_four_mul_mem_slitPlane_of_norm_lt (by linarith)
  have hsqrt_ne : (1 - 4 * s) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have hsq := cpow_half_sq (1 - 4 * s)
    rw [h0, zero_pow two_ne_zero] at hsq
    exact Complex.slitPlane_ne_zero hslit hsq.symm
  have hd2_prod : ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) *
      ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) =
      4 * (Real.sqrt 5 : ℂ) * (s ^ 2 + 4 * s - 1) := by
    linear_combination (3 * s ^ 2 - 2 * s - 1) * csqrt5_sq
  have hd2_ne : (3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hd2_prod
    exact mul_ne_zero (mul_ne_zero (by norm_num) h5_ne) hquad_ne hd2_prod.symm
  have hd3_ne : (3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd2_prod
    exact mul_ne_zero (mul_ne_zero (by norm_num) h5_ne) hquad_ne hd2_prod.symm
  have hr23 :
      -2 / ((Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1)) +
        2 / ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) =
        (s - 1) / (s ^ 2 + 4 * s - 1) := by
    have hrd2_ne : (Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) ≠
        0 := mul_ne_zero h5_ne hd2_ne
    rw [div_add_div _ _ hrd2_ne hd3_ne]
    have hnum23 :
        -2 * ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) +
          (Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) * 2 =
          20 * (s - 1) := by
      linear_combination 2 * (s - 1) * csqrt5_sq
    have hden23 :
        (Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) *
          ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5) =
          20 * (s ^ 2 + 4 * s - 1) := by
      calc (Real.sqrt 5 : ℂ) * ((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) *
            ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5)
          = (Real.sqrt 5 : ℂ) * (((3 + (Real.sqrt 5 : ℂ)) * s - (Real.sqrt 5 : ℂ) + 1) *
              ((3 * (Real.sqrt 5 : ℂ) - 5) * s + (Real.sqrt 5 : ℂ) + 5)) := by ring
        _ = (Real.sqrt 5 : ℂ) * (4 * (Real.sqrt 5 : ℂ) * (s ^ 2 + 4 * s - 1)) := by rw [hd2_prod]
        _ = 20 * (s ^ 2 + 4 * s - 1) := by
            linear_combination 4 * (s ^ 2 + 4 * s - 1) * csqrt5_sq
    rw [hnum23, hden23, mul_div_mul_left _ _ (by norm_num : (20 : ℂ) ≠ 0)]
  rw [add_assoc, hr23]
  set r : ℂ := (1 - 4 * s) ^ (1 / 2 : ℂ)
  field_simp [hsqrt_ne, hquad_ne]
  ring

/-- Residue theorem evaluation of `∮_{|z|=1/3} diagIntegrand s z dz` as `2πi` times the sum of
the residues at `poleZ1 s`, `poleZ2 s`, and `poleZ3 s` for `0 < ‖s‖ < 1 / 12`. -/
theorem circleIntegral_diagIntegrand_eq_two_pi_I_mul_sum_residues {s : ℂ}
    (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 12) :
    (∮ z in C(0, 1 / 3), diagIntegrand s z) =
      2 * Real.pi * Complex.I *
        (TauCeti.Contour.residue (diagIntegrand s) (poleZ1 s) +
          TauCeti.Contour.residue (diagIntegrand s) (poleZ2 s) +
          TauCeti.Contour.residue (diagIntegrand s) (poleZ3 s)) := by
  classical
  have hp1 := poleZ1_mem_ball_and_ne_zero hs0 hs
  have hp2 := poleZ2_mem_ball_and_ne_zero hs0 hs
  have hp3 := poleZ3_mem_ball_and_ne_zero hs0 hs
  have hdist := poles_pairwise_distinct hs0 hs
  let S : Finset ℂ := {poleZ1 s, poleZ2 s, poleZ3 s}
  have hint_eq : (∮ z in C(0, 1 / 3), diagIntegrand s z) =
      (∮ z in C(0, 1 / 3), diagRatIntegrand s z) := by
    refine circleIntegral.integral_congr (by positivity) fun z hz ↦ ?_
    have hz_norm : ‖z‖ = 1 / 3 := by simpa using hz
    exact diagIntegrand_eq_diagRatIntegrand (norm_pos_iff.mp (by linarith))
  have hmero : MeromorphicOn (diagRatIntegrand s) (Metric.closedBall (0 : ℂ) (1 / 3)) := by
    intro z _hz
    refine MeromorphicAt.div ?_ ?_
    · exact (by fun_prop : AnalyticAt ℂ
        (fun w : ℂ ↦ w * (w - s - w ^ 2 + w * s - w * s ^ 2)) z).meromorphicAt
    · exact (by fun_prop : AnalyticAt ℂ
        (fun w : ℂ ↦ (1 - w - w ^ 2) * (w - s - w ^ 2) * (w ^ 2 - w * s - s ^ 2)) z).meromorphicAt
  have hS_sub : (S : Set ℂ) ⊆ Metric.ball (0 : ℂ) (1 / 3) := by
    intro z hz
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hsupp : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 3),
      meromorphicOrderAt (diagRatIntegrand s) z < 0 → z ∈ S := by
    intro z hz hord
    by_contra hzS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hzS
    have h1mz : 1 - z - z ^ 2 ≠ 0 := one_sub_z_sub_sq_ne_zero_on_closedBall hz
    have hconj_gt : 1 / 2 < ‖poleZ1Conj s‖ := half_lt_norm_poleZ1Conj hs
    have hz_norm : ‖z‖ ≤ 1 / 3 := by simpa [Metric.mem_closedBall] using hz
    have hne_conj : z - poleZ1Conj s ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0] at hz_norm; linarith
    have hf1 : z - s - z ^ 2 ≠ 0 := by
      rw [factor_z_sub_s_sub_sq]
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hzS.1)) hne_conj
    have hf2 : z ^ 2 - z * s - s ^ 2 ≠ 0 := by
      rw [factor_z_sq_sub_zs_sub_s_sq]
      exact mul_ne_zero (sub_ne_zero.mpr hzS.2.1) (sub_ne_zero.mpr hzS.2.2)
    have han : AnalyticAt ℂ (diagRatIntegrand s) z :=
      AnalyticAt.div (by fun_prop) (by fun_prop) (mul_ne_zero (mul_ne_zero h1mz hf1) hf2)
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hord
  rw [hint_eq, TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    (by positivity) S hmero hS_sub hsupp]
  have hres_eq : ∀ p : ℂ, p ≠ 0 →
      TauCeti.Contour.residue (diagRatIntegrand s) p =
        TauCeti.Contour.residue (diagIntegrand s) p := by
    intro p hp0
    refine TauCeti.Contour.residue_congr_nhdsNE ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hp0)] with z hz0
    exact (diagIntegrand_eq_diagRatIntegrand hz0).symm
  have hsum_S : ∑ p ∈ S, TauCeti.Contour.residue (diagRatIntegrand s) p =
      TauCeti.Contour.residue (diagIntegrand s) (poleZ1 s) +
        TauCeti.Contour.residue (diagIntegrand s) (poleZ2 s) +
        TauCeti.Contour.residue (diagIntegrand s) (poleZ3 s) := by
    have hnot1 : poleZ1 s ∉ ({poleZ2 s, poleZ3 s} : Finset ℂ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hdist.1, hdist.2.1, or_self,
        not_false_eq_true]
    have hnot2 : poleZ2 s ∉ ({poleZ3 s} : Finset ℂ) := by
      simp only [Finset.mem_singleton, hdist.2.2, not_false_eq_true]
    dsimp only [S]
    rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton,
      hres_eq _ hp1.2, hres_eq _ hp2.2, hres_eq _ hp3.2, add_assoc]
  rw [hsum_S]

/-! ### Analytic continuation to the full open disc `‖s‖ < 1 / 4` -/

/-- Absolute summability of the central Binomiacci generating series `∑_{n ≥ 0} B_{n,n} s^n` on
the open disc `‖s‖ < 1 / 4`. -/
theorem summable_norm_centralBinomiacci_mul_pow {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    Summable fun n : ℕ ↦ ‖(binomiacci n n : ℂ) * s ^ n‖ := by
  have hgeo : Summable fun n : ℕ ↦ (4 * ‖s‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeo.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast, norm_pow]
  have hbd : (binomiacci n n : ℝ) ≤ 4 ^ n := by exact_mod_cast centralBinomiacci_le_four_pow n
  calc (binomiacci n n : ℝ) * ‖s‖ ^ n ≤ 4 ^ n * ‖s‖ ^ n := by gcongr
    _ = (4 * ‖s‖) ^ n := (mul_pow 4 ‖s‖ n).symm

private lemma analyticOnNhd_centralSeries :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∑' n : ℕ, (binomiacci n n : ℂ) * s ^ n)
      (Metric.ball (0 : ℂ) (1 / 4)) := by
  let c : ℕ → ℂ := fun n ↦ (binomiacci n n : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  let r₀ : NNReal := ⟨1 / 4, by positivity⟩
  have hr₀_pos : (0 : ENNReal) < (r₀ : ENNReal) :=
    ENNReal.coe_pos.mpr (by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 4))
  have hr_le : (r₀ : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    dsimp only [c, r₀]
    rw [Complex.norm_natCast]
    have hbd : (binomiacci n n : ℝ) ≤ 4 ^ n := by exact_mod_cast centralBinomiacci_le_four_pow n
    calc (binomiacci n n : ℝ) * (1 / 4 : ℝ) ^ n
        ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by gcongr
      _ = (4 * (1 / 4 : ℝ)) ^ n := (mul_pow 4 (1 / 4 : ℝ) n).symm
      _ = 1 := by norm_num
  have hfp : HasFPowerSeriesOnBall p.sum p 0 (r₀ : ENNReal) :=
    (p.hasFPowerSeriesOnBall (hr₀_pos.trans_le hr_le)).mono hr₀_pos hr_le
  have han : AnalyticOnNhd ℂ p.sum (Metric.ball (0 : ℂ) (1 / 4)) := by
    have heball : Metric.eball (0 : ℂ) (r₀ : ENNReal) = Metric.ball (0 : ℂ) (1 / 4) := by
      rw [Metric.eball_coe]
      rfl
    simpa only [heball] using hfp.analyticOnNhd
  have hfun_eq : p.sum = fun s : ℂ ↦ ∑' n : ℕ, (binomiacci n n : ℂ) * s ^ n := by
    funext s
    rw [FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rwa [hfun_eq] at han

private lemma tsum_eq_centralGenFun_on_small_ball {s : ℂ} (hs : ‖s‖ < 1 / 12) :
    (∑' n : ℕ, (binomiacci n n : ℂ) * s ^ n) = centralGenFun s := by
  by_cases hs0 : s = 0
  · subst hs0
    have hsum0 : HasSum (fun n : ℕ ↦ (binomiacci n n : ℂ) * (0 : ℂ) ^ n) 1 := by
      convert hasSum_single (f := fun n : ℕ ↦ (binomiacci n n : ℂ) * (0 : ℂ) ^ n) 0
        (fun n hn ↦ by rw [zero_pow hn, mul_zero]) using 1
      simp
    rw [hsum0.tsum_eq, centralGenFun_apply]
    norm_num
  · rw [← diagonal_circleIntegral_eq_tsum hs]
    have hint : (∮ z in C(0, 1 / 3), z⁻¹ * bivarGenFun z (s / z)) =
        (∮ z in C(0, 1 / 3), diagIntegrand s z) := rfl
    rw [hint, circleIntegral_diagIntegrand_eq_two_pi_I_mul_sum_residues hs0 hs,
      sum_residues_eq_centralGenFunFormula hs0 hs]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [inv_mul_cancel_left₀ h2pi_ne]
    exact centralGenFunFormula_eq_centralGenFun
      (Complex.slitPlane_ne_zero (one_sub_four_mul_mem_slitPlane_of_norm_lt (by linarith)))
      (quad_s_ne_zero_of_norm_lt hs)

/-- Convergent generating-function evaluation `∑_{n ≥ 0} B_{n,n} s^n = centralGenFun s` across the
entire open disc `‖s‖ < 1 / 4`. -/
theorem hasSum_centralBinomiacci {s : ℂ} (hs : ‖s‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (binomiacci n n : ℂ) * s ^ n) (centralGenFun s) := by
  have han_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n : ℕ, (binomiacci n n : ℂ) * w ^ n)
      (Metric.ball (0 : ℂ) (1 / 4)) := analyticOnNhd_centralSeries
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ centralAnalyticDomain := by
    intro w hw
    refine closedBall_quarter_diff_subset_centralAnalyticDomain
      ⟨Metric.ball_subset_closedBall hw, ?_⟩
    rw [Set.mem_singleton_iff]
    intro heq
    rw [heq, Metric.mem_ball, dist_zero_right] at hw
    norm_num at hw
  have han_rhs : AnalyticOnNhd ℂ centralGenFun (Metric.ball (0 : ℂ) (1 / 4)) :=
    (differentiableOn_centralGenFun.analyticOnNhd isOpen_centralAnalyticDomain).mono hsub
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ),
      (∑' n : ℕ, (binomiacci n n : ℂ) * w ^ n) = centralGenFun w := by
    have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ),
        (∑' n : ℕ, (binomiacci n n : ℂ) * w ^ n) = centralGenFun w := by
      have hball : Metric.ball (0 : ℂ) (1 / 12) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 (by positivity)
      filter_upwards [nhdsWithin_le_nhds hball] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact tsum_eq_centralGenFun_on_small_ball hw
    exact hev.frequently
  have heq_on := han_lhs.eqOn_of_preconnected_of_frequently_eq han_rhs
    (convex_ball (0 : ℂ) (1 / 4)).isPreconnected (Metric.mem_ball_self (by positivity)) hfreq
  have hmem : s ∈ Metric.ball (0 : ℂ) (1 / 4) := by rwa [Metric.mem_ball, dist_zero_right]
  rw [← heq_on hmem]
  exact (Summable.of_norm (summable_norm_centralBinomiacci_mul_pow hs)).hasSum

/-- Closed-form generating-function identity `∑_{n ≥ 0} B_{n,n} s^n = centralGenFunFormula s` for
all `s` in the open disc `‖s‖ < 1 / 4` away from the removable singularity `s = √5 - 2`. -/
theorem hasSum_centralBinomiacci_formula {s : ℂ} (hs : ‖s‖ < 1 / 4)
    (hne : s ≠ ((Real.sqrt 5 - 2 : ℝ) : ℂ)) :
    HasSum (fun n : ℕ ↦ (binomiacci n n : ℂ) * s ^ n) (centralGenFunFormula s) := by
  have h4s : 1 - 4 * s ≠ 0 :=
    Complex.slitPlane_ne_zero (one_sub_four_mul_mem_slitPlane_of_norm_lt hs)
  have hne_neg : s ≠ ((-2 - Real.sqrt 5 : ℝ) : ℂ) := by
    have hdom := closedBall_quarter_diff_subset_centralAnalyticDomain ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hs.le, by
      rw [Set.mem_singleton_iff]; intro heq; rw [heq] at hs; norm_num at hs⟩
    exact (mem_centralAnalyticDomain.mp hdom).2
  have hquad : s ^ 2 + 4 * s - 1 ≠ 0 := by
    rw [quad_factor_s]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hne_neg)
  rw [centralGenFunFormula_eq_centralGenFun h4s hquad]
  exact hasSum_centralBinomiacci hs

end Papers.arxiv_2503_17462
