module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delporte, Giacomo La Scala, Naoki
   Sasakura, Reiko Toriumi, "Real eigenvalue/vector distributions of random real antisymmetric
   tensors", arXiv:2510.20398 (v1), https://arxiv.org/abs/2510.20398v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2510_20398.SaddlePoint

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Spectral Edge, Injective-Norm Scaling, and Large-`N` Universality

This module formalizes Sections 8.4 and 9 of Delporte, La Scala, Sasakura, and Toriumi
(`arXiv:2510.20398v1`) under the standard Lean axioms:

* the critical scales `ν_c^{2(p-2)}` and `z_c`, the scaled ratio `x = 4 ξ`, and combination of
  the Stirling prefactor with the transverse saddle action into `(universalRateC p x).re`;
* analyticity and strict monotonicity of `universalRate p` on `(0, 1]`, strict positivity on
  `[1, ∞)`, divergence to `-∞` as `x → 0⁺`, existence and uniqueness of the spectral edge
  `spectralEdge p ∈ (0, 1)`, and the `p = 3` numerical bracket `(0.9712, 0.9713)`;
* the edge injective-norm bound `(ν_edge^{2(p-2)})^{-1/2}` under unit variance `α = C(N, p) / 2`
  and its large-`N` asymptotic `2 ((p - 1) / (x^edge_p N^{p - 1}))^{1/2} + o(N^{-(p - 2)/2})`;
* large-`N` universality matching `universalRate` (up to `B`) across real symmetric tensors,
  complex independent tensors, and `p = 3` complex symmetric tensors.

## Main declarations

* `Papers.arxiv_2510_20398.criticalNormPow`,
  `Papers.arxiv_2510_20398.criticalEigenvalue`,
  `Papers.arxiv_2510_20398.scaleRatio_eq`,
  `Papers.arxiv_2510_20398.tendsto_genuine_rate_eq_universalRateC_re`.
* `Papers.arxiv_2510_20398.hasDerivAt_universalRate`,
  `Papers.arxiv_2510_20398.strictMonoOn_universalRate`,
  `Papers.arxiv_2510_20398.universalRate_one_pos`,
  `Papers.arxiv_2510_20398.universalRateC_re_pos_of_one_le`,
  `Papers.arxiv_2510_20398.tendsto_universalRate_atBot_zero`.
* `Papers.arxiv_2510_20398.existsUnique_spectralEdge`,
  `Papers.arxiv_2510_20398.spectralEdge`,
  `Papers.arxiv_2510_20398.spectralEdge_three_bounds`.
* `Papers.arxiv_2510_20398.edgeNormPow`,
  `Papers.arxiv_2510_20398.edgeInjectiveBound`,
  `Papers.arxiv_2510_20398.edgeInjectiveBound_of_unitVar`,
  `Papers.arxiv_2510_20398.tendsto_edgeInjectiveBound_asymptotic`.
* `Papers.arxiv_2510_20398.realSymThreshold`, `Papers.arxiv_2510_20398.realSymRate`,
  `Papers.arxiv_2510_20398.realSymRate_eq_universalRate`.
* `Papers.arxiv_2510_20398.complexIndepY`, `Papers.arxiv_2510_20398.complexIndepQ`,
  `Papers.arxiv_2510_20398.complexIndepRate`,
  `Papers.arxiv_2510_20398.complexIndepRate_eq_two_mul_universalRate`.
* `Papers.arxiv_2510_20398.complexSymL`, `Papers.arxiv_2510_20398.complexSymRate`,
  `Papers.arxiv_2510_20398.hasDerivAt_complexSymRate_complexSymL`,
  `Papers.arxiv_2510_20398.complexSymRate_eq_two_mul_universalRate_three`.

## Source correspondence

* `arXiv:2510.20398v1`, Section 8.4 (`eq:nrhofinal`–`eq:nvcvalue`) and Section 9
  (`eq:nuniversal`–`eq:vedgeuni`, Sections 9.1–9.3, `eq:ntheta`–`eq:nione`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20398

open Filter Topology

/-! ### Part 1: Critical Scale and Large-`N` Genuine Rate -/

/-- Critical squared-norm scale `ν_c^{2(p-2)} = α p (p - 2)! / (2 N)` at which `x = 1`. -/
def criticalNormPow (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  α * (p : ℝ) * ((p - 2).factorial : ℝ) / (2 * (N : ℝ))

theorem criticalNormPow_def (p : ℕ) (α : ℝ) (N : ℕ) :
    criticalNormPow p α N = α * (p : ℝ) * ((p - 2).factorial : ℝ) / (2 * (N : ℝ)) := by rfl

/-- Critical eigenvalue `z_c = √(2 N / (α p (p - 2)!)) = (ν_c^{p-2})⁻¹`. -/
def criticalEigenvalue (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (2 * (N : ℝ) / (α * (p : ℝ) * ((p - 2).factorial : ℝ)))

theorem criticalEigenvalue_def (p : ℕ) (α : ℝ) (N : ℕ) :
    criticalEigenvalue p α N =
      Real.sqrt (2 * (N : ℝ) / (α * (p : ℝ) * ((p - 2).factorial : ℝ))) := by rfl

theorem criticalNormPow_pos {p N : ℕ} (hp : 1 ≤ p) (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    0 < criticalNormPow p α N := by
  rw [criticalNormPow_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  positivity

theorem criticalEigenvalue_pos {p N : ℕ} (hp : 1 ≤ p) (hN : 0 < N) {α : ℝ} (hα : 0 < α) :
    0 < criticalEigenvalue p α N := by
  rw [criticalEigenvalue_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  exact Real.sqrt_pos.mpr (by positivity)

/-- Reciprocal relation `ν_c^{2(p-2)} z_c^2 = 1` between critical norm power and eigenvalue. -/
theorem criticalNormPow_mul_criticalEigenvalue_sq {p N : ℕ} (hp : 1 ≤ p) (hN : 0 < N)
    {α : ℝ} (hα : 0 < α) :
    criticalNormPow p α N * criticalEigenvalue p α N ^ 2 = 1 := by
  rw [criticalNormPow_def, criticalEigenvalue_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  rw [Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hα, ne_of_gt hp_pos, ne_of_gt hN_pos, ne_of_gt hfac_pos]

/-- Identification of the norm ratio `ν^{2(p-2)} / ν_c^{2(p-2)}` with the eigenvalue ratio
`z_c^2 / z^2` for `z = (ν^{p-2})⁻¹`. -/
theorem scaleRatio_eq_eigenvalue {p N : ℕ} (hp : 1 ≤ p) (hN : 0 < N) {α ν : ℝ}
    (hα : 0 < α) (hν : 0 < ν) :
    let z := (ν ^ (p - 2))⁻¹
    ν ^ (2 * (p - 2)) / criticalNormPow p α N = (criticalEigenvalue p α N) ^ 2 / z ^ 2 := by
  intro z
  have hprod := criticalNormPow_mul_criticalEigenvalue_sq hp hN hα
  have hcrit : 0 < criticalNormPow p α N := criticalNormPow_pos hp hN hα
  have hz_sq : ν ^ (2 * (p - 2)) * z ^ 2 = 1 := by
    dsimp [z]
    rw [mul_comm 2 (p - 2), pow_mul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 (pow_ne_zero (p - 2) (ne_of_gt hν)))]
  have hz0 : z ≠ 0 := inv_ne_zero (pow_ne_zero (p - 2) (ne_of_gt hν))
  field_simp [ne_of_gt hcrit, hz0]
  calc ν ^ (2 * (p - 2)) * z ^ 2 = 1 := hz_sq
    _ = criticalNormPow p α N * criticalEigenvalue p α N ^ 2 := hprod.symm

/-- Equivalence of the three parameterizations `ν^{2(p-2)} / ν_c^{2(p-2)}`, `z_c^2 / z^2`, and
`4 ξ` under the large-`N` scaling `ν = νtilde / N^{1 / (2(p-2))}`. -/
theorem scaleRatio_eq {p N : ℕ} (hp : 3 ≤ p) (hN : 0 < N) {α νtilde : ℝ}
    (hα : 0 < α) (hν : 0 < νtilde) :
    let ν := νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2)))
    let z := (ν ^ (p - 2))⁻¹
    let ξ := νtilde ^ (2 * (p - 2)) / (2 * α * (p : ℝ) * ((p - 2).factorial : ℝ))
    ν ^ (2 * (p - 2)) / criticalNormPow p α N = (criticalEigenvalue p α N) ^ 2 / z ^ 2 ∧
      (criticalEigenvalue p α N) ^ 2 / z ^ 2 = 4 * ξ := by
  intro ν z ξ
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp2_pos : 0 < (p : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  have hrN_pos : 0 < (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2))) := Real.rpow_pos_of_pos hN_pos _
  have hν_pos : 0 < ν := div_pos hν hrN_pos
  have h1 : ν ^ (2 * (p - 2)) / criticalNormPow p α N =
      (criticalEigenvalue p α N) ^ 2 / z ^ 2 :=
    scaleRatio_eq_eigenvalue (by omega) hN hα hν_pos
  refine ⟨h1, ?_⟩
  rw [← h1, criticalNormPow_def]
  have hrN_pow : ((N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2)))) ^ (2 * (p - 2)) = (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    have hp2_nat : ((2 * (p - 2) : ℕ) : ℝ) = 2 * ((p : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      norm_num
    rw [hp2_nat, one_div_mul_cancel (ne_of_gt (mul_pos zero_lt_two hp2_pos)), Real.rpow_one]
  have hν_pow : ν ^ (2 * (p - 2)) = νtilde ^ (2 * (p - 2)) / (N : ℝ) := by
    dsimp [ν]
    rw [div_pow, hrN_pow]
  rw [hν_pow]
  dsimp [ξ]
  field_simp [ne_of_gt hN_pos, ne_of_gt hα, ne_of_gt hp_pos, ne_of_gt hfac_pos]
  ring

/-- Combining the Stirling prefactor asymptotic `tendsto_log_normDensityPrefactor_div` with the
transverse saddle action `signedEffAction ξ (signedSaddle ξ)` yields `(universalRateC p x).re`. -/
theorem tendsto_genuine_rate_eq_universalRateC_re {p : ℕ} (hp : 3 ≤ p) {α νtilde : ℝ}
    (hα : 0 < α) (hν : 0 < νtilde) :
    let ξ := νtilde ^ (2 * (p - 2)) / (2 * α * (p : ℝ) * ((p - 2).factorial : ℝ))
    let x := 4 * ξ
    Tendsto
      (fun N : ℕ ↦
        Real.log (normDensityPrefactor N p α
          (νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2)))) *
          Real.exp ((N : ℝ) * (p : ℝ) * (signedEffAction ξ (signedSaddle ξ)).re)) /
          ((N : ℝ) * (p : ℝ)))
      atTop (𝓝 (universalRateC p x).re) := by
  intro ξ x
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hpref := tendsto_log_normDensityPrefactor_div hp hα hν
  have hlim_eq : prefactorLimit p α νtilde + (signedEffAction ξ (signedSaddle ξ)).re =
      (universalRateC p x).re := by
    have hC := prefactorLimit_add_signedEffAction hp hα hν
    have hre := congrArg Complex.re hC
    simpa [ξ, x] using hre
  rw [← hlim_eq]
  have hadd : Tendsto
      (fun N : ℕ ↦ Real.log (normDensityPrefactor N p α
        (νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2))))) / ((N : ℝ) * (p : ℝ)) +
        (signedEffAction ξ (signedSaddle ξ)).re)
      atTop (𝓝 (prefactorLimit p α νtilde + (signedEffAction ξ (signedSaddle ξ)).re)) := by
    simpa [prefactorLimit_def] using hpref.add tendsto_const_nhds
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrN_pos : 0 < (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2))) := Real.rpow_pos_of_pos hN_pos _
  have hnorm_pos : 0 < normDensityPrefactor N p α
      (νtilde / (N : ℝ) ^ (1 / (2 * ((p : ℝ) - 2)))) :=
    normDensityPrefactor_pos N hp hα (div_pos hν hrN_pos)
  rw [Real.log_mul (ne_of_gt hnorm_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, add_div]
  have hNp0 : (N : ℝ) * (p : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hN_pos) (ne_of_gt hp_pos)
  rw [mul_div_cancel_left₀ _ hNp0]

/-! ### Part 2: Monotonicity, Positivity, Spectral Edge, and `p = 3` Bracket -/

/-- Exact derivative `h_p'(x) = (p - 2 + p √(1 - x)) / (p x^2)` on `0 < x < 1`, exhibiting the
exact cancellation of the `1 / √(1 - x)` terms. -/
theorem hasDerivAt_universalRate {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (universalRate p)
      (((p : ℝ) - 2 + (p : ℝ) * Real.sqrt (1 - x)) / ((p : ℝ) * x ^ 2)) x := by
  set s : ℝ := Real.sqrt (1 - x)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1x_pos
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (le_of_lt h1x_pos)
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx0' : x ≠ 0 := ne_of_gt hx0
  have h1s0 : 1 - s ≠ 0 := by linarith
  have hd_1x : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have hd_s : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t)) (-1 / (2 * s)) x := by
    convert hd_1x.sqrt (ne_of_gt h1x_pos) using 1
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
    convert hasDerivAt_inv hx0' using 1
    · ext t; exact one_div t
    · ring
  have hd_fac : HasDerivAt (fun t : ℝ ↦ -1 + 2 / (p : ℝ) - Real.sqrt (1 - t))
      (1 / (2 * s)) x := by
    convert hd_s.const_sub (-1 + 2 / (p : ℝ)) using 1
    ring
  have hd_prod : HasDerivAt
      (fun t : ℝ ↦ (1 / t) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - t)))
      ((-1 / x ^ 2) * (-1 + 2 / (p : ℝ) - s) + (1 / x) * (1 / (2 * s))) x :=
    hd_inv.fun_mul hd_fac
  have hd_logx : HasDerivAt (fun t : ℝ ↦ (1 / 2) * Real.log t) ((1 / 2) * x⁻¹) x :=
    (Real.hasDerivAt_log hx0').const_mul (1 / 2)
  have hd_1ms : HasDerivAt (fun t : ℝ ↦ 1 - Real.sqrt (1 - t)) (1 / (2 * s)) x := by
    convert hd_s.const_sub (1 : ℝ) using 1
    ring
  have hd_log1s : HasDerivAt (fun t : ℝ ↦ Real.log (1 - Real.sqrt (1 - t)))
      ((1 - s)⁻¹ * (1 / (2 * s))) x := by
    convert hd_1ms.log h1s0 using 1
    ring
  have hd_all : HasDerivAt
      (fun t : ℝ ↦ (1 / 2) * Real.log ((p : ℝ) - 1) +
        (1 / t) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - t)) +
        (1 / 2) * Real.log t - Real.log (1 - Real.sqrt (1 - t)))
      (0 + ((-1 / x ^ 2) * (-1 + 2 / (p : ℝ) - s) + (1 / x) * (1 / (2 * s))) +
        (1 / 2) * x⁻¹ - (1 - s)⁻¹ * (1 / (2 * s))) x :=
    (((hasDerivAt_const x _).fun_add hd_prod).fun_add hd_logx).fun_sub hd_log1s
  have hfun : (fun t : ℝ ↦ (1 / 2) * Real.log ((p : ℝ) - 1) +
      (1 / t) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - t)) +
      (1 / 2) * Real.log t - Real.log (1 - Real.sqrt (1 - t))) = universalRate p := by
    ext t
    exact (universalRate_def p t).symm
  rw [hfun] at hd_all
  convert hd_all using 1
  have hsx : (1 - s) * (1 + s) = x := by
    calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
      _ = x := by rw [hs_sq]; ring
  field_simp [hp0, hx0', ne_of_gt hs_pos, h1s0]
  linear_combination -(p : ℝ) * x * hsx

/-- Continuity of `universalRate p` on `(0, 1]`. -/
theorem continuousOn_universalRate (p : ℕ) :
    ContinuousOn (universalRate p) (Set.Ioc 0 1) := by
  have h_eq : Set.EqOn (universalRate p) (fun t : ℝ ↦ (1 / 2) * Real.log ((p : ℝ) - 1) +
      (1 / t) * (-1 + 2 / (p : ℝ) - Real.sqrt (1 - t)) +
      (1 / 2) * Real.log t - Real.log (1 - Real.sqrt (1 - t))) (Set.Ioc 0 1) := fun t _ ↦
    universalRate_def p t
  refine ContinuousOn.congr ?_ h_eq
  refine (((continuousOn_const.add ?_).add ?_).sub ?_)
  · refine ContinuousOn.mul (continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt ht.1) ?_
    exact continuousOn_const.sub
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn
  · exact continuousOn_const.mul (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt ht.1)
  · refine ContinuousOn.comp Real.continuousOn_log
      (continuousOn_const.sub
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousOn)
      fun t ht ↦ ?_
    have hsqrt_lt : Real.sqrt (1 - t) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith [ht.1]
    exact ne_of_gt (sub_pos.mpr hsqrt_lt)

/-- Strict monotonicity of `universalRate p` on `(0, 1]` for `p ≥ 3`. -/
theorem strictMonoOn_universalRate {p : ℕ} (hp : 3 ≤ p) :
    StrictMonoOn (universalRate p) (Set.Ioc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun x : ℝ ↦ (((p : ℝ) - 2 + (p : ℝ) * Real.sqrt (1 - x)) / ((p : ℝ) * x ^ 2)))
    (convex_Ioc 0 1) (continuousOn_universalRate p) ?_ ?_
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_universalRate hp hx.1 hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
    have hx_sq : 0 < x ^ 2 := sq_pos_of_pos hx.1
    have hs_nonneg : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
    positivity

/-- Value of `universalRate p` at the critical point `x = 1`. -/
theorem universalRate_one (p : ℕ) :
    universalRate p 1 = (1 / 2) * Real.log ((p : ℝ) - 1) - 1 + 2 / (p : ℝ) := by
  rw [universalRate_def]
  simp
  ring

/-- Strict positivity of `universalRate p 1` for all `p ≥ 3`. -/
theorem universalRate_one_pos {p : ℕ} (hp : 3 ≤ p) : 0 < universalRate p 1 := by
  rw [universalRate_one]
  set g : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log (t - 1) - 1 + 2 / t
  have hg3 : 0 < g 3 := by
    dsimp [g]
    have hlog2 := Real.log_two_gt_d9
    norm_num at *
    linarith
  have hg_mono : StrictMonoOn g (Set.Ici (3 : ℝ)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos
      (f' := fun t : ℝ ↦ (t - 2) ^ 2 / (2 * (t - 1) * t ^ 2)) (convex_Ici 3) ?_ ?_ ?_
    · refine ((continuousOn_const.mul ?_).sub continuousOn_const).add ?_
      · refine Real.continuousOn_log.comp (continuousOn_id.sub continuousOn_const) fun t ht ↦ ?_
        have h3 : (3 : ℝ) ≤ t := Set.mem_Ici.mp ht
        simp [sub_eq_zero]
        linarith
      · refine continuousOn_const.div continuousOn_id fun t ht ↦ ?_
        have h3 : (3 : ℝ) ≤ t := Set.mem_Ici.mp ht
        linarith
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have ht1 : t - 1 ≠ 0 := by linarith
      have ht0 : t ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * Real.log (u - 1) - 1)
          ((1 / 2) * (t - 1)⁻¹) t := by
        have hsub : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
        have hlog := ((Real.hasDerivAt_log ht1).comp t hsub).const_mul (1 / 2)
        simpa using hlog.sub_const (1 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ ↦ 2 / u) (-2 / t ^ 2) t := by
        convert (hasDerivAt_inv ht0).const_mul (2 : ℝ) using 1
        · ext u; exact div_eq_mul_inv 2 u
        · ring
      have heq : (1 / 2) * (t - 1)⁻¹ + (-2 / t ^ 2) =
          (t - 2) ^ 2 / (2 * (t - 1) * t ^ 2) := by
        field_simp [ht1, ht0]
        ring
      have hdg := (hd1.fun_add hd2).hasDerivWithinAt (s := interior (Set.Ici 3))
      rwa [heq] at hdg
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have ht1 : 0 < t - 1 := by linarith
      have ht0 : 0 < t := by linarith
      have ht2 : 0 < (t - 2) ^ 2 := sq_pos_of_pos (by linarith)
      positivity
  rcases eq_or_lt_of_le hp with rfl | hgt
  · exact hg3
  · have hp_ge : (3 : ℝ) < (p : ℝ) := by exact_mod_cast hgt
    exact hg3.trans (hg_mono (by simp : (3 : ℝ) ∈ Set.Ici 3) (le_of_lt hp_ge) hp_ge)

/-- Strict positivity of `(universalRateC p x).re` for all `p ≥ 3` and `x ≥ 1`. -/
theorem universalRateC_re_pos_of_one_le {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx : 1 ≤ x) :
    0 < (universalRateC p x).re := by
  rw [universalRateC_re_of_one_le (by omega) hx]
  have h1 : universalRate p 1 = (1 / 2) * Real.log ((p : ℝ) - 1) + (-1 + 2 / (p : ℝ)) := by
    rw [universalRate_one]
    ring
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hcoeff_nonpos : -1 + 2 / (p : ℝ) ≤ 0 := by
    have : 2 / (p : ℝ) ≤ 2 / 3 := by gcongr
    linarith
  have hinv_le : 1 / x ≤ 1 := div_le_one_of_le₀ hx (by linarith)
  have hterm : -1 + 2 / (p : ℝ) ≤ (1 / x) * (-1 + 2 / (p : ℝ)) := by
    nlinarith
  linarith [universalRate_one_pos hp]

/-- Divergence `universalRate p x → -∞` as `x → 0⁺` for `p ≥ 3`. -/
theorem tendsto_universalRate_atBot_zero {p : ℕ} (hp : 3 ≤ p) :
    Tendsto (universalRate p) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hlim_c : -2 + 2 / (p : ℝ) < 0 := by
    have : 2 / (p : ℝ) ≤ 2 / 3 := by gcongr
    linarith
  have hinv : Tendsto (fun x : ℝ ↦ 1 / x) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    simpa [one_div] using tendsto_inv_nhdsGT_zero
  have hsqrt : Tendsto (fun x : ℝ ↦ Real.sqrt (1 - x)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ ↦ Real.sqrt (1 - x)) 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hxlog : Tendsto (fun x : ℝ ↦ (x / 2) * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have h0 := _root_.tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have h0' : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * (Real.log x * x ^ (1 : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ((1 / 2 : ℝ) * 0)) := tendsto_const_nhds.mul h0
    simp only [mul_zero, Real.rpow_one] at h0'
    refine h0'.congr fun x ↦ ?_
    ring
  have hnum : Tendsto (fun x : ℝ ↦ (-1 + 2 / (p : ℝ) - Real.sqrt (1 - x)) -
      (x / 2) * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-2 + 2 / (p : ℝ))) := by
    have h1 : Tendsto (fun x : ℝ ↦ -1 + 2 / (p : ℝ) - Real.sqrt (1 - x))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (-1 + 2 / (p : ℝ) - 1)) :=
      tendsto_const_nhds.sub hsqrt
    simpa [sub_zero, show (-1 + 2 / (p : ℝ) - 1 = -2 + 2 / (p : ℝ)) by ring] using h1.sub hxlog
  have hprod_bot : Tendsto
      (fun x : ℝ ↦ (1 / x) * ((-1 + 2 / (p : ℝ) - Real.sqrt (1 - x)) - (x / 2) * Real.log x))
      (nhdsWithin 0 (Set.Ioi 0)) atBot :=
    hinv.atTop_mul_neg hlim_c hnum
  have hconst_part : Tendsto
      (fun x : ℝ ↦ (1 / 2) * Real.log ((p : ℝ) - 1) + Real.log (1 + Real.sqrt (1 - x)))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((1 / 2) * Real.log ((p : ℝ) - 1) + Real.log 2)) := by
    have hlog_add : Tendsto (fun x : ℝ ↦ Real.log (1 + Real.sqrt (1 - x)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.log (1 + 1))) :=
      (Real.continuousAt_log (by norm_num)).tendsto.comp (tendsto_const_nhds.add hsqrt)
    simpa [show (1 + 1 : ℝ) = 2 by norm_num] using tendsto_const_nhds.add hlog_add
  have htot := hprod_bot.atBot_add hconst_part
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  set s := Real.sqrt (1 - x)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith [hx.1]
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (by linarith [hx.2])
  have h1s_pos : 0 < 1 - s := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hprod : 1 - s = x / (1 + s) := by
    field_simp [ne_of_gt h1ps_pos]
    nlinarith [hs_sq]
  have hlog : Real.log (1 - s) = Real.log x - Real.log (1 + s) := by
    rw [hprod, Real.log_div (ne_of_gt hx.1) (ne_of_gt h1ps_pos)]
  rw [universalRate_def]
  dsimp only [s] at hlog ⊢
  rw [hlog]
  field_simp [ne_of_gt hx.1]
  ring

/-- Existence and uniqueness of the spectral edge `x^edge_p ∈ (0, 1)` solving `h_p(x) = 0` for
all `p ≥ 3`. -/
theorem existsUnique_spectralEdge {p : ℕ} (hp : 3 ≤ p) :
    ∃! x : ℝ, x ∈ Set.Ioo 0 1 ∧ universalRate p x = 0 := by
  have hbot := tendsto_universalRate_atBot_zero hp
  have hev : ∀ᶠ x in nhdsWithin 0 (Set.Ioi 0), universalRate p x < 0 := hbot (Iio_mem_atBot 0)
  have hev_inter := hev.and (Ioo_mem_nhdsGT zero_lt_one)
  obtain ⟨x₀, hx₀_neg, hx₀_mem⟩ := hev_inter.exists
  have h1_pos : 0 < universalRate p 1 := universalRate_one_pos hp
  have hcont : ContinuousOn (universalRate p) (Set.Icc x₀ 1) :=
    (continuousOn_universalRate p).mono fun t ht ↦ ⟨lt_of_lt_of_le hx₀_mem.1 ht.1, ht.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (universalRate p x₀) (universalRate p 1) :=
    ⟨le_of_lt hx₀_neg, le_of_lt h1_pos⟩
  obtain ⟨x, hx_icc, hx_eq⟩ :=
    intermediate_value_Icc (le_of_lt hx₀_mem.2) hcont h0_mem
  have hx_ne0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hx₀_mem.1 hx_icc.1)
  have hx_ne1 : x ≠ 1 := by
    intro h1
    rw [h1] at hx_eq
    linarith
  have hx_oo : x ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hx₀_mem.1 hx_icc.1,
    lt_of_le_of_ne hx_icc.2 hx_ne1⟩
  refine ⟨x, ⟨hx_oo, hx_eq⟩, fun y hy ↦ ?_⟩
  have hmono := strictMonoOn_universalRate hp
  exact hmono.injOn ⟨hy.1.1, le_of_lt hy.1.2⟩ ⟨hx_oo.1, le_of_lt hx_oo.2⟩ (hy.2.trans hx_eq.symm)

/-- Unique spectral edge `x^edge_p ∈ (0, 1)` solving `universalRate p x = 0` for `p ≥ 3`. -/
def spectralEdge (p : ℕ) : ℝ :=
  if hp : 3 ≤ p then Classical.choose (existsUnique_spectralEdge hp).exists else 0

theorem spectralEdge_mem_Ioo {p : ℕ} (hp : 3 ≤ p) : spectralEdge p ∈ Set.Ioo 0 1 := by
  rw [spectralEdge]
  split_ifs
  exact (Classical.choose_spec (existsUnique_spectralEdge hp).exists).1

theorem spectralEdge_pos {p : ℕ} (hp : 3 ≤ p) : 0 < spectralEdge p :=
  (spectralEdge_mem_Ioo hp).1

theorem spectralEdge_lt_one {p : ℕ} (hp : 3 ≤ p) : spectralEdge p < 1 :=
  (spectralEdge_mem_Ioo hp).2

theorem universalRate_spectralEdge {p : ℕ} (hp : 3 ≤ p) :
    universalRate p (spectralEdge p) = 0 := by
  rw [spectralEdge]
  split_ifs
  exact (Classical.choose_spec (existsUnique_spectralEdge hp).exists).2

theorem eq_spectralEdge_of_mem_Ioo {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx : x ∈ Set.Ioo 0 1)
    (h0 : universalRate p x = 0) : x = spectralEdge p :=
  (existsUnique_spectralEdge hp).unique ⟨hx, h0⟩
    ⟨spectralEdge_mem_Ioo hp, universalRate_spectralEdge hp⟩

/-- Exponential suppression `(universalRateC p x).re < 0` below the spectral edge
`0 < x < x^edge_p`. -/
theorem universalRateC_re_neg_of_lt_spectralEdge {p : ℕ} (hp : 3 ≤ p) {x : ℝ}
    (hx0 : 0 < x) (hx : x < spectralEdge p) : (universalRateC p x).re < 0 := by
  have hx1 : x ≤ 1 := le_of_lt (hx.trans (spectralEdge_lt_one hp))
  rw [universalRateC_eq_ofReal (by omega) hx0 hx1, Complex.ofReal_re,
    ← universalRate_spectralEdge hp]
  exact strictMonoOn_universalRate hp ⟨hx0, hx1⟩
    ⟨spectralEdge_pos hp, le_of_lt (spectralEdge_lt_one hp)⟩ hx

/-- Exponential positivity `0 < (universalRateC p x).re` above the spectral edge
`x^edge_p < x`. -/
theorem universalRateC_re_pos_of_spectralEdge_lt {p : ℕ} (hp : 3 ≤ p) {x : ℝ}
    (hx : spectralEdge p < x) : 0 < (universalRateC p x).re := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hx0 : 0 < x := (spectralEdge_pos hp).trans hx
    rw [universalRateC_eq_ofReal (by omega) hx0 hx1, Complex.ofReal_re,
      ← universalRate_spectralEdge hp]
    exact strictMonoOn_universalRate hp
      ⟨spectralEdge_pos hp, le_of_lt (spectralEdge_lt_one hp)⟩ ⟨hx0, hx1⟩ hx
  · exact universalRateC_re_pos_of_one_le hp (le_of_lt hx1)

private lemma abs_log_one_sub_add_sum_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    |(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) + Real.log (1 - t)| ≤
      t ^ (n + 1) / (1 - t) := by
  have habs : |t| = t := abs_of_nonneg ht0
  have h := Real.abs_log_sub_add_sum_range_le (by rwa [habs]) n
  rwa [habs] at h

private lemma log_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) - t ^ (n + 1) / (1 - t) ≤
        Real.log (1 - t) ∧
      Real.log (1 - t) ≤
        -(∑ i ∈ Finset.range n, t ^ (i + 1) / (i + 1)) + t ^ (n + 1) / (1 - t) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (abs_log_one_sub_add_sum_le ht0 ht1 n)
  exact ⟨by linarith, by linarith⟩

/-- Numerical bracket `0.9712 < x^edge_{p=3} < 0.9713` confirming `x^edge_{p=3} ≈ 0.971236`. -/
theorem spectralEdge_three_bounds :
    (9712 / 10000 : ℝ) < spectralEdge 3 ∧ spectralEdge 3 < (9713 / 10000 : ℝ) := by
  have hp : (3 : ℕ) ≤ 3 := le_refl 3
  have hmono := strictMonoOn_universalRate hp
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h_lo : universalRate 3 (9712 / 10000) < 0 := by
    let x : ℝ := 9712 / 10000
    let s : ℝ := Real.sqrt (1 - x)
    have hs_lo : (169705 / 1000000 : ℝ) < s := by
      dsimp [s, x]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : s < (169706 / 1000000 : ℝ) := by
      dsimp [s, x]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hx_eq : x = 1 - (288 / 10000 : ℝ) := by norm_num [x]
    have hlogx_hi : Real.log x ≤
        -(∑ i ∈ Finset.range 4, (288 / 10000 : ℝ) ^ (i + 1) / (i + 1)) +
          (288 / 10000 : ℝ) ^ 5 / (1 - 288 / 10000) := by
      rw [hx_eq]
      exact (log_one_sub_bounds (t := 288 / 10000) (by norm_num) (by norm_num) 4).2
    norm_num [Finset.sum_range_succ] at hlogx_hi
    have h1ms_lo : (1 - 169706 / 1000000 : ℝ) < 1 - s := by linarith
    have hlog1ms_lo : Real.log (1 - 169706 / 1000000) < Real.log (1 - s) :=
      Real.log_lt_log (by norm_num) h1ms_lo
    have h169706_lo :=
      (log_one_sub_bounds (t := 169706 / 1000000) (by norm_num) (by norm_num) 8).1
    norm_num [Finset.sum_range_succ] at h169706_lo
    have hterm1 : (1 / 2 : ℝ) * Real.log ((3 : ℕ) - 1) < (1 / 2 : ℝ) * 0.6931471808 := by
      norm_num; linarith
    have hterm2 : (1 / x) * (-1 + 2 / ((3 : ℕ) : ℝ) - s) <
        (10000 / 9712 : ℝ) * (-1 / 3 - 169705 / 1000000) := by
      have hx_val : (1 / x : ℝ) = 10000 / 9712 := by norm_num [x]
      have h23 : (-1 + 2 / ((3 : ℕ) : ℝ) - s : ℝ) = -1 / 3 - s := by norm_num
      rw [hx_val, h23]
      linarith
    have hterm3 : (1 / 2 : ℝ) * Real.log x ≤
        (1 / 2 : ℝ) * (-(541328746608 / 18524169921875)) := by linarith
    have hterm4 : -Real.log (1 - s) <
        (50667219346084968892553904143747897662098944232707951 /
          272440218750000000000000000000000000000000000000000000 : ℝ) := by
      linarith
    rw [universalRate_def]
    change (1 / 2) * Real.log ((3 : ℕ) - 1) +
        (1 / x) * (-1 + 2 / ((3 : ℕ) : ℝ) - s) +
        (1 / 2) * Real.log x - Real.log (1 - s) < 0
    linarith
  have h_hi : 0 < universalRate 3 (9713 / 10000) := by
    let x : ℝ := 9713 / 10000
    let s : ℝ := Real.sqrt (1 - x)
    have hs_lo : (169410 / 1000000 : ℝ) < s := by
      dsimp [s, x]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : s < (169411 / 1000000 : ℝ) := by
      dsimp [s, x]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hx_eq : x = 1 - (287 / 10000 : ℝ) := by norm_num [x]
    have hlogx_lo :
        -(∑ i ∈ Finset.range 4, (287 / 10000 : ℝ) ^ (i + 1) / (i + 1)) -
          (287 / 10000 : ℝ) ^ 5 / (1 - 287 / 10000) ≤ Real.log x := by
      rw [hx_eq]
      exact (log_one_sub_bounds (t := 287 / 10000) (by norm_num) (by norm_num) 4).1
    norm_num [Finset.sum_range_succ] at hlogx_lo
    have h1ms_hi : 1 - s < (1 - 169410 / 1000000 : ℝ) := by linarith
    have hlog1ms_hi : Real.log (1 - s) < Real.log (1 - 169410 / 1000000) :=
      Real.log_lt_log (by linarith) h1ms_hi
    have h169410_hi :=
      (log_one_sub_bounds (t := 169410 / 1000000) (by norm_num) (by norm_num) 8).2
    norm_num [Finset.sum_range_succ] at h169410_hi
    have hterm1 : (1 / 2 : ℝ) * 0.6931471803 < (1 / 2 : ℝ) * Real.log ((3 : ℕ) - 1) := by
      norm_num; linarith
    have hterm2 : (10000 / 9713 : ℝ) * (-1 / 3 - 169411 / 1000000) <
        (1 / x) * (-1 + 2 / ((3 : ℕ) : ℝ) - s) := by
      have hx_val : (1 / x : ℝ) = 10000 / 9713 := by norm_num [x]
      have h23 : (-1 + 2 / ((3 : ℕ) : ℝ) - s : ℝ) = -1 / 3 - s := by norm_num
      rw [hx_val, h23]
      linarith
    have hterm3 : (1 / 2 : ℝ) * (-(33941007697634921863 / 1165560000000000000000)) ≤
        (1 / 2 : ℝ) * Real.log x := by linarith
    have hterm4 :
        (8633696245828537775091882383563764713681042157 /
          46513040000000000000000000000000000000000000000 : ℝ) < -Real.log (1 - s) := by
      linarith
    rw [universalRate_def]
    change 0 < (1 / 2) * Real.log ((3 : ℕ) - 1) +
        (1 / x) * (-1 + 2 / ((3 : ℕ) : ℝ) - s) +
        (1 / 2) * Real.log x - Real.log (1 - s)
    linarith
  have hmem_lo : (9712 / 10000 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hmem_hi : (9713 / 10000 : ℝ) ∈ Set.Ioc 0 1 := ⟨by norm_num, by norm_num⟩
  have hedge_mem : spectralEdge 3 ∈ Set.Ioc 0 1 :=
    ⟨spectralEdge_pos hp, le_of_lt (spectralEdge_lt_one hp)⟩
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hge := hmono.monotoneOn hedge_mem hmem_lo hle
    rw [universalRate_spectralEdge hp] at hge
    linarith
  · by_contra hle
    push Not at hle
    have hge := hmono.monotoneOn hmem_hi hedge_mem hle
    rw [universalRate_spectralEdge hp] at hge
    linarith

/-! ### Part 3: Edge Norm and Asymptotic Injective-Norm Scaling -/

/-- Edge squared-norm scale `ν_edge^{2(p-2)} = x^edge_p * ν_c^{2(p-2)}`. -/
def edgeNormPow (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  spectralEdge p * criticalNormPow p α N

theorem edgeNormPow_def (p : ℕ) (α : ℝ) (N : ℕ) :
    edgeNormPow p α N = spectralEdge p * criticalNormPow p α N := by rfl

/-- Asymptotic edge upper bound `1 / ν_edge^{p-2} = (ν_edge^{2(p-2)})^{-1/2}` on the injective
norm of the random antisymmetric tensor. -/
def edgeInjectiveBound (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  (edgeNormPow p α N) ^ (-(1 : ℝ) / 2)

theorem edgeInjectiveBound_def (p : ℕ) (α : ℝ) (N : ℕ) :
    edgeInjectiveBound p α N = (edgeNormPow p α N) ^ (-(1 : ℝ) / 2) := by rfl

private lemma prod_Ico_nat_cast_mul_cast {p N : ℕ} (hp : 1 ≤ p) (hN : p ≤ N) :
    (Nat.choose N p : ℝ) * (p.factorial : ℝ) =
      (N : ℝ) * ∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ)) := by
  have hdesc : Nat.descFactorial N p = p.factorial * Nat.choose N p :=
    Nat.descFactorial_eq_factorial_mul_choose N p
  have hprod : Nat.descFactorial N p = ∏ k ∈ Finset.range p, (N - k) :=
    Nat.descFactorial_eq_prod_range N p
  have hnat : Nat.choose N p * p.factorial = N * ∏ k ∈ Finset.Ico 1 p, (N - k) := by
    rw [mul_comm, ← hdesc, hprod, Finset.range_eq_Ico,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.left_mem_Ico.mpr hp)]
    have hdiff : Finset.Ico 0 p \ {0} = Finset.Ico 1 p := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]
      omega
    rw [hdiff, Nat.sub_zero]
  have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hcast
  rw [hcast]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hk_lt : k ≤ N := (Finset.mem_Ico.mp hk).2.le.trans hN
  rw [Nat.cast_sub hk_lt]

/-- Exact finite-`N` formula for `edgeInjectiveBound` under the unit-variance normalization
`α = C(N, p) / 2` (`p ≤ N`). -/
theorem edgeInjectiveBound_of_unitVar {p N : ℕ} (hp : 3 ≤ p) (hN : p ≤ N) :
    edgeInjectiveBound p ((Nat.choose N p : ℝ) / 2) N =
      2 * Real.sqrt (((p : ℝ) - 1) /
        (spectralEdge p * ∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ)))) := by
  have hp1 : 1 ≤ p := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < p) hN)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hp_sub_pos : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hpm2_fac_pos : 0 < ((p - 2).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (p - 2)
  have hpfac : (p.factorial : ℝ) = (p : ℝ) * ((p : ℝ) - 1) * ((p - 2).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    simp only [show k + 3 - 2 = k + 1 by omega,
      show k + 3 = (k + 2) + 1 from rfl, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  have hprod_pos : 0 < ∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ)) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hk_lt : (k : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hN
    linarith
  have hcomb := prod_Ico_nat_cast_mul_cast hp1 hN
  have hcrit : criticalNormPow p ((Nat.choose N p : ℝ) / 2) N =
      (∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ))) / (4 * ((p : ℝ) - 1)) := by
    rw [criticalNormPow_def]
    have hchoose : (Nat.choose N p : ℝ) * (p : ℝ) * ((p - 2).factorial : ℝ) =
        (N : ℝ) * (∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ))) / ((p : ℝ) - 1) := by
      have := hcomb
      rw [hpfac] at this
      field_simp [ne_of_gt hp_sub_pos]
      linarith
    calc ((Nat.choose N p : ℝ) / 2) * (p : ℝ) * ((p - 2).factorial : ℝ) / (2 * (N : ℝ))
        = ((Nat.choose N p : ℝ) * (p : ℝ) * ((p - 2).factorial : ℝ)) / (4 * (N : ℝ)) := by ring
      _ = ((N : ℝ) * (∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ))) / ((p : ℝ) - 1)) /
            (4 * (N : ℝ)) := by rw [hchoose]
      _ = (∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ))) / (4 * ((p : ℝ) - 1)) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hp_sub_pos]
  have hedge_pos : 0 < spectralEdge p := spectralEdge_pos hp
  have hpow_pos : 0 < edgeNormPow p ((Nat.choose N p : ℝ) / 2) N := by
    rw [edgeNormPow_def, hcrit]
    positivity
  rw [edgeInjectiveBound_def, neg_div, Real.rpow_neg (le_of_lt hpow_pos), ← Real.sqrt_eq_rpow,
    ← Real.sqrt_inv, edgeNormPow_def, hcrit]
  have h4 : (spectralEdge p * ((∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ))) /
      (4 * ((p : ℝ) - 1))))⁻¹ =
      4 * (((p : ℝ) - 1) / (spectralEdge p * ∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ)))) := by
    field_simp [ne_of_gt hedge_pos, ne_of_gt hp_sub_pos, ne_of_gt hprod_pos]
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  rw [h4, Real.sqrt_mul (by norm_num), hsqrt4]

/-- Large-`N` asymptotic scaling of the injective-norm bound under unit variance `α = C(N, p) / 2`:
`edgeInjectiveBound p (C(N, p) / 2) N = 2 √((p - 1) / (x^edge_p N^{p-1})) + o(N^{-(p-2)/2})`. -/
theorem tendsto_edgeInjectiveBound_asymptotic {p : ℕ} (hp : 3 ≤ p) :
    Tendsto
      (fun N : ℕ ↦ (N : ℝ) ^ (((p : ℝ) - 2) / 2) *
        (edgeInjectiveBound p ((Nat.choose N p : ℝ) / 2) N -
          2 * Real.sqrt (((p : ℝ) - 1) / (spectralEdge p * (N : ℝ) ^ (p - 1)))))
      atTop (𝓝 0) := by
  have hp_sub_pos : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hedge_pos : 0 < spectralEdge p := spectralEdge_pos hp
  have hinv_N : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfin_prod : ∀ s : Finset ℕ, Tendsto
      (fun N : ℕ ↦ ∏ k ∈ s, (1 - (k : ℝ) / (N : ℝ))) atTop (𝓝 1) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t _ ih =>
      simp_rw [Finset.prod_cons]
      have ha : Tendsto (fun N : ℕ ↦ 1 - (a : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv_N)
      simpa [div_eq_mul_inv] using ha.mul ih
  have hP_lim := hfin_prod (Finset.Ico 1 p)
  have hsqrtP : Tendsto
      (fun N : ℕ ↦ (Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹ - 1)
      atTop (𝓝 0) := by
    have hinvP : Tendsto
        (fun N : ℕ ↦ (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ)))⁻¹) atTop (𝓝 1⁻¹) :=
      hP_lim.inv₀ one_ne_zero
    have hs : Tendsto
        (fun N : ℕ ↦ (Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹)
        atTop (𝓝 1) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hinvP
    simpa using hs.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hN_half : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hmain : Tendsto
      (fun N : ℕ ↦ (2 * Real.sqrt (((p : ℝ) - 1) / spectralEdge p)) *
        ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹ - 1)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hN_half.mul hsqrtP)
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop p] with N hN
  refine Eq.symm ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < p) hN)
  have hprod_factor :
      ∏ k ∈ Finset.Ico 1 p, ((N : ℝ) - (k : ℝ)) =
        (N : ℝ) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ)) := by
    have hcard : (Finset.Ico 1 p).card = p - 1 := by rw [Nat.card_Ico]
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    field_simp [ne_of_gt hN_pos]
  have hP_pos : 0 < ∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ)) := by
    refine Finset.prod_pos fun k hk ↦ ?_
    have hk_lt : (k : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hN
    have : (k : ℝ) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr hk_lt
    linarith
  have hNp1_pos : 0 < (N : ℝ) ^ (p - 1) := pow_pos hN_pos (p - 1)
  have hsqrt_Npow : Real.sqrt ((N : ℝ) ^ (p - 1)) = (N : ℝ) ^ (((p : ℝ) - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    have hp1_nat : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hp1_nat]
    ring_nf
  have hNp_ratio : (N : ℝ) ^ (((p : ℝ) - 2) / 2) / Real.sqrt ((N : ℝ) ^ (p - 1)) =
      (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hsqrt_Npow, ← Real.rpow_sub hN_pos]
    congr 1
    ring
  rw [edgeInjectiveBound_of_unitVar hp hN, hprod_factor]
  have heq1 : ((p : ℝ) - 1) / (spectralEdge p * ((N : ℝ) ^ (p - 1) *
      ∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ)))) =
      (((p : ℝ) - 1) / spectralEdge p) *
        ((∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ)))⁻¹ * ((N : ℝ) ^ (p - 1))⁻¹) := by
    ring
  have heq2 : ((p : ℝ) - 1) / (spectralEdge p * (N : ℝ) ^ (p - 1)) =
      (((p : ℝ) - 1) / spectralEdge p) * ((N : ℝ) ^ (p - 1))⁻¹ := by
    ring
  rw [heq1, heq2, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_inv, Real.sqrt_inv]
  calc (N : ℝ) ^ (((p : ℝ) - 2) / 2) *
        (2 * (Real.sqrt (((p : ℝ) - 1) / spectralEdge p) *
          ((Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹ *
            (Real.sqrt ((N : ℝ) ^ (p - 1)))⁻¹)) -
          2 * (Real.sqrt (((p : ℝ) - 1) / spectralEdge p) *
            (Real.sqrt ((N : ℝ) ^ (p - 1)))⁻¹))
      = 2 * Real.sqrt (((p : ℝ) - 1) / spectralEdge p) *
          (((N : ℝ) ^ (((p : ℝ) - 2) / 2) / Real.sqrt ((N : ℝ) ^ (p - 1))) *
            ((Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹ - 1)) := by
        rw [div_eq_mul_inv]
        ring
    _ = 2 * Real.sqrt (((p : ℝ) - 1) / spectralEdge p) *
          ((N : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((Real.sqrt (∏ k ∈ Finset.Ico 1 p, (1 - (k : ℝ) / (N : ℝ))))⁻¹ - 1)) := by
        rw [hNp_ratio]

/-! ### Part 4: Large-`N` Universality Across Tensor Ensembles -/

/-! #### Section 9.1: Real Symmetric Random Tensors -/

/-- Critical energy threshold `E_∞ = 2 √((p - 1) / p)` for the spherical `p`-spin model and real
symmetric random tensors. -/
def realSymThreshold (p : ℕ) : ℝ :=
  2 * Real.sqrt (((p : ℝ) - 1) / (p : ℝ))

theorem realSymThreshold_def (p : ℕ) :
    realSymThreshold p = 2 * Real.sqrt (((p : ℝ) - 1) / (p : ℝ)) := by rfl

theorem realSymThreshold_pos {p : ℕ} (hp : 2 ≤ p) : 0 < realSymThreshold p := by
  rw [realSymThreshold_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (div_pos hp1_pos hp_pos))

/-- Large-`N` complexity rate `Θ_p(u)` of real eigenvalues of real symmetric random tensors
(`arXiv:2510.20398v1`, `eq:ntheta`–`eq:nione`). -/
def realSymRate (p : ℕ) (u : ℝ) : ℝ :=
  (1 / 2) * Real.log ((p : ℝ) - 1) - (((p : ℝ) - 2) / (4 * ((p : ℝ) - 1))) * u ^ 2 -
    (-(u / realSymThreshold p ^ 2) * Real.sqrt (u ^ 2 - realSymThreshold p ^ 2) -
      Real.log (-u + Real.sqrt (u ^ 2 - realSymThreshold p ^ 2)) +
      Real.log (realSymThreshold p))

theorem realSymRate_def (p : ℕ) (u : ℝ) :
    realSymRate p u =
      (1 / 2) * Real.log ((p : ℝ) - 1) - (((p : ℝ) - 2) / (4 * ((p : ℝ) - 1))) * u ^ 2 -
        (-(u / realSymThreshold p ^ 2) * Real.sqrt (u ^ 2 - realSymThreshold p ^ 2) -
          Real.log (-u + Real.sqrt (u ^ 2 - realSymThreshold p ^ 2)) +
          Real.log (realSymThreshold p)) := by rfl

/-- Critical squared-norm scale `ν_c^{2(p-2)} = α p / (2 N (p - 1))` for real symmetric random
tensors (`B = 1`). -/
def realSymCriticalNormPow (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  α * (p : ℝ) / (2 * (N : ℝ) * ((p : ℝ) - 1))

theorem realSymCriticalNormPow_def (p : ℕ) (α : ℝ) (N : ℕ) :
    realSymCriticalNormPow p α N = α * (p : ℝ) / (2 * (N : ℝ) * ((p : ℝ) - 1)) := by rfl

/-- Under `α = 1 / 2` (standard normal tensor entries), `√N E_∞ = 1 / ν_c^{p-2}`. -/
theorem realSymCriticalNormPow_half_mul_sq {p N : ℕ} (hp : 2 ≤ p) (hN : 0 < N) :
    realSymCriticalNormPow p (1 / 2) N * ((Real.sqrt N) * realSymThreshold p) ^ 2 = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [realSymCriticalNormPow_def, realSymThreshold_def, mul_pow, mul_pow,
    Real.sq_sqrt (le_of_lt hN_pos), Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hN_pos]

/-- Exact universality identity `Θ_p(-E_∞ / √x) = h_p(x)` for real symmetric random tensors
(`3 ≤ p`, `0 < x ≤ 1`, corresponding to `B = 1`). -/
theorem realSymRate_eq_universalRate {p : ℕ} (hp : 3 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    realSymRate p (-realSymThreshold p / Real.sqrt x) = universalRate p x := by
  set E : ℝ := realSymThreshold p
  set s : ℝ := Real.sqrt (1 - x)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hE_pos : 0 < E := realSymThreshold_pos (by omega)
  have hE_sq : E ^ 2 = 4 * ((p : ℝ) - 1) / (p : ℝ) := by
    dsimp [E]
    rw [realSymThreshold_def, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx0)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx1)
  set u : ℝ := -E / Real.sqrt x
  have hu_sq : u ^ 2 = E ^ 2 / x := by
    dsimp [u]
    rw [div_pow, neg_sq, hsx_sq]
  have hu2_sub : u ^ 2 - E ^ 2 = (E * s / Real.sqrt x) ^ 2 := by
    rw [hu_sq, div_pow, mul_pow, hsx_sq, hs_sq]
    field_simp [ne_of_gt hx0]
  have hsqrt_u2 : Real.sqrt (u ^ 2 - E ^ 2) = E * s / Real.sqrt x := by
    rw [hu2_sub, Real.sqrt_sq (by positivity)]
  have h1ps_pos : 0 < 1 + s := by linarith
  have h1ms_pos : 0 < 1 - s := by linarith
  have harg : -u + Real.sqrt (u ^ 2 - E ^ 2) = E * (1 + s) / Real.sqrt x := by
    rw [hsqrt_u2]
    dsimp [u]
    ring
  have hlog_arg : Real.log (-u + Real.sqrt (u ^ 2 - E ^ 2)) =
      Real.log E + Real.log (1 + s) - (1 / 2) * Real.log x := by
    rw [harg, Real.log_div (ne_of_gt (mul_pos hE_pos h1ps_pos)) (ne_of_gt hsx_pos),
      Real.log_mul (ne_of_gt hE_pos) (ne_of_gt h1ps_pos), Real.log_sqrt (le_of_lt hx0)]
    ring
  have hprod : 1 - s = x / (1 + s) := by
    field_simp [ne_of_gt h1ps_pos]
    nlinarith [hs_sq]
  have hlog_1ms : Real.log (1 - s) = Real.log x - Real.log (1 + s) := by
    rw [hprod, Real.log_div (ne_of_gt hx0) (ne_of_gt h1ps_pos)]
  have hquad_term : (((p : ℝ) - 2) / (4 * ((p : ℝ) - 1))) * u ^ 2 =
      ((p : ℝ) - 2) / ((p : ℝ) * x) := by
    rw [hu_sq, hE_sq]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hx0]
  have hlin_term : -(u / E ^ 2) * Real.sqrt (u ^ 2 - E ^ 2) = s / x := by
    rw [hsqrt_u2]
    dsimp [u]
    calc -((-E / Real.sqrt x) / E ^ 2) * (E * s / Real.sqrt x)
        = (E ^ 2 / E ^ 2) * (s / (Real.sqrt x ^ 2)) := by ring
      _ = 1 * (s / x) := by rw [div_self (pow_ne_zero 2 (ne_of_gt hE_pos)), hsx_sq]
      _ = s / x := one_mul _
  rw [realSymRate_def, universalRate_def]
  change (1 / 2) * Real.log ((p : ℝ) - 1) - (((p : ℝ) - 2) / (4 * ((p : ℝ) - 1))) * u ^ 2 -
      (-(u / E ^ 2) * Real.sqrt (u ^ 2 - E ^ 2) -
        Real.log (-u + Real.sqrt (u ^ 2 - E ^ 2)) + Real.log E) =
    (1 / 2) * Real.log ((p : ℝ) - 1) + (1 / x) * (-1 + 2 / (p : ℝ) - s) +
      (1 / 2) * Real.log x - Real.log (1 - s)
  rw [hquad_term, hlin_term, hlog_arg, hlog_1ms]
  field_simp [ne_of_gt hp_pos, ne_of_gt hx0]
  ring

/-! #### Section 9.2: Complex Random Tensors with Independent Indices -/

/-- Physical branch `y` solving `p - 2 + 2 y - p √(1 + 4 g y^2 / p) = 0`, written in the
rationalized form `2 (p - 1) / (p - 2 + p √(1 - 4 ((p - 1) / p) g))` avoiding the apparent
singularity at `1 - p g = 0`. -/
def complexIndepY (p : ℕ) (g : ℝ) : ℝ :=
  2 * ((p : ℝ) - 1) /
    ((p : ℝ) - 2 + (p : ℝ) * Real.sqrt (1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g))

theorem complexIndepY_def (p : ℕ) (g : ℝ) :
    complexIndepY p g =
      2 * ((p : ℝ) - 1) /
        ((p : ℝ) - 2 + (p : ℝ) * Real.sqrt (1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g)) := by rfl

/-- Auxiliary saddle parameter `Q` in the complex independent random tensor ensemble. -/
def complexIndepQ (p : ℕ) (g : ℝ) : ℝ :=
  (p : ℝ) * (Real.sqrt (1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ)) - 1) /
    (2 * g * complexIndepY p g)

theorem complexIndepQ_def (p : ℕ) (g : ℝ) :
    complexIndepQ p g =
      (p : ℝ) * (Real.sqrt (1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ)) - 1) /
        (2 * g * complexIndepY p g) := by rfl

/-- Large-`N` rate function `h_cp` of the signed eigenvector distribution for complex random
tensors with independent indices. -/
def complexIndepRate (p : ℕ) (g : ℝ) : ℝ :=
  -Real.log g - 1 / g + Real.log (p : ℝ) - 1 + 2 * complexIndepQ p g -
    g * (1 - 1 / (p : ℝ)) * complexIndepQ p g ^ 2 - 2 * Real.log (complexIndepQ p g)

theorem complexIndepRate_def (p : ℕ) (g : ℝ) :
    complexIndepRate p g =
      -Real.log g - 1 / g + Real.log (p : ℝ) - 1 + 2 * complexIndepQ p g -
        g * (1 - 1 / (p : ℝ)) * complexIndepQ p g ^ 2 -
        2 * Real.log (complexIndepQ p g) := by rfl

/-- Critical squared-norm scale `ν_c^{2(p-2)} = α / (4 (p - 1) N)` for complex independent random
tensors (`B = 2 p`). -/
def complexIndepCriticalNormPow (p : ℕ) (α : ℝ) (N : ℕ) : ℝ :=
  α / (4 * ((p : ℝ) - 1) * (N : ℝ))

theorem complexIndepCriticalNormPow_def (p : ℕ) (α : ℝ) (N : ℕ) :
    complexIndepCriticalNormPow p α N = α / (4 * ((p : ℝ) - 1) * (N : ℝ)) := by rfl

theorem complexIndepY_pos {p : ℕ} (hp : 3 ≤ p) (g : ℝ) : 0 < complexIndepY p g := by
  rw [complexIndepY_def]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
  have hden_pos : 0 < (p : ℝ) - 2 +
      (p : ℝ) * Real.sqrt (1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g) := by
    have := Real.sqrt_nonneg (1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g)
    nlinarith
  exact div_pos (by positivity) hden_pos

/-- Verification that `complexIndepY p g` solves `p - 2 + 2 y - p √(1 + 4 g y^2 / p) = 0` on
`0 ≤ g ≤ p / (4 (p - 1))`. -/
theorem complexIndepY_eq {p : ℕ} (hp : 3 ≤ p) {g : ℝ} (hg : g ≤ (p : ℝ) / (4 * ((p : ℝ) - 1))) :
    (p : ℝ) - 2 + 2 * complexIndepY p g -
      (p : ℝ) * Real.sqrt (1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ)) = 0 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
  set rad : ℝ := 1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g
  have hrad_nonneg : 0 ≤ rad := by
    dsimp [rad]
    have hmul : 4 * (((p : ℝ) - 1) / (p : ℝ)) * g ≤ 1 := by
      have : 4 * (((p : ℝ) - 1) / (p : ℝ)) * ((p : ℝ) / (4 * ((p : ℝ) - 1))) = 1 := by
        field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
      nlinarith [div_pos hp1_pos hp_pos]
    linarith
  set s : ℝ := Real.sqrt rad
  have hs_sq : s ^ 2 = rad := Real.sq_sqrt hrad_nonneg
  have hden_pos : 0 < (p : ℝ) - 2 + (p : ℝ) * s := by
    have : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hy : complexIndepY p g = 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2 + (p : ℝ) * s) :=
    complexIndepY_def p g
  have hrad2 : 1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ) =
      (((p : ℝ) + ((p : ℝ) - 2) * s) / ((p : ℝ) - 2 + (p : ℝ) * s)) ^ 2 := by
    rw [hy, div_pow, div_pow]
    have hs_sub : 4 * (((p : ℝ) - 1) / (p : ℝ)) * g = 1 - s ^ 2 := by
      rw [hs_sq]
      dsimp [rad]
      ring
    have hg_mul : 4 * g * ((p : ℝ) - 1) = (p : ℝ) * (1 - s ^ 2) := by
      field_simp [ne_of_gt hp_pos] at hs_sub
      linarith
    have hg_eq : 4 * g = (p : ℝ) * (1 - s ^ 2) / ((p : ℝ) - 1) :=
      (eq_div_iff (ne_of_gt hp1_pos)).mpr hg_mul
    calc 1 + 4 * g * ((2 * ((p : ℝ) - 1)) ^ 2 / ((p : ℝ) - 2 + (p : ℝ) * s) ^ 2) / (p : ℝ)
        = 1 + ((p : ℝ) * (1 - s ^ 2) / ((p : ℝ) - 1)) *
            ((2 * ((p : ℝ) - 1)) ^ 2 / ((p : ℝ) - 2 + (p : ℝ) * s) ^ 2) / (p : ℝ) := by
          rw [hg_eq]
      _ = ((p : ℝ) + ((p : ℝ) - 2) * s) ^ 2 / ((p : ℝ) - 2 + (p : ℝ) * s) ^ 2 := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hden_pos]
          ring
  have hnum_nonneg : 0 ≤ ((p : ℝ) + ((p : ℝ) - 2) * s) / ((p : ℝ) - 2 + (p : ℝ) * s) := by
    have : 0 ≤ s := Real.sqrt_nonneg _
    positivity
  rw [hrad2, Real.sqrt_sq hnum_nonneg, hy]
  field_simp [ne_of_gt hden_pos]
  ring

/-- Scaling relation `g = (p / (4 (p - 1))) * (ν^{2(p-2)} / ν_c^{2(p-2)})` for
`g = N p ν^{2(p-2)} / α`. -/
theorem complexIndepScale_eq {p N : ℕ} (hp : 2 ≤ p) (hN : 0 < N) {α ν : ℝ} (hα : 0 < α) :
    (N : ℝ) * (p : ℝ) * ν ^ (2 * (p - 2)) / α =
      ((p : ℝ) / (4 * ((p : ℝ) - 1))) *
        (ν ^ (2 * (p - 2)) / complexIndepCriticalNormPow p α N) := by
  have hp1_pos : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [complexIndepCriticalNormPow_def]
  field_simp [ne_of_gt hα, ne_of_gt hp1_pos, ne_of_gt hN_pos]

/-- Exact universality identity `h_cp(g_c x) = 2 h_p(x)` for complex random tensors with
independent indices (`3 ≤ p`, `0 < x ≤ 1`, corresponding to `B = 2 p`). -/
theorem complexIndepRate_eq_two_mul_universalRate {p : ℕ} (hp : 3 ≤ p) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    complexIndepRate p (((p : ℝ) / (4 * ((p : ℝ) - 1))) * x) = 2 * universalRate p x := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : 0 < (p : ℝ) - 1 := by linarith
  have hp2_pos : 0 < (p : ℝ) - 2 := by linarith
  set g : ℝ := ((p : ℝ) / (4 * ((p : ℝ) - 1))) * x
  have hg_pos : 0 < g := by positivity
  have hg_le : g ≤ (p : ℝ) / (4 * ((p : ℝ) - 1)) := by
    dsimp [g]
    exact mul_le_of_le_one_right (by positivity) hx1
  set s : ℝ := Real.sqrt (1 - x)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx1)
  have h1s_pos : 0 < 1 - s := by linarith
  have hrad_eq : 1 - 4 * (((p : ℝ) - 1) / (p : ℝ)) * g = 1 - x := by
    dsimp [g]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos]
  have hden_pos : 0 < (p : ℝ) - 2 + (p : ℝ) * s := by nlinarith
  have hy_eq : complexIndepY p g = 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2 + (p : ℝ) * s) := by
    rw [complexIndepY_def, hrad_eq]
  have hy_pos : 0 < complexIndepY p g := complexIndepY_pos hp g
  have hY_sol := complexIndepY_eq hp hg_le
  have hsqrt_Y : Real.sqrt (1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ)) =
      ((p : ℝ) - 2 + 2 * complexIndepY p g) / (p : ℝ) := by
    have hmul : (p : ℝ) * Real.sqrt (1 + 4 * g * complexIndepY p g ^ 2 / (p : ℝ)) =
        (p : ℝ) - 2 + 2 * complexIndepY p g := by linarith
    exact (eq_div_iff (ne_of_gt hp_pos)).mpr (by linarith)
  have hQ_eq : complexIndepQ p g = 2 * (1 - s) / x := by
    rw [complexIndepQ_def, hsqrt_Y, hy_eq]
    have hsx : 1 - s ^ 2 = x := by linarith [hs_sq]
    dsimp [g]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hx0, ne_of_gt hden_pos]
    nlinarith [hsx]
  have hQ_pos : 0 < complexIndepQ p g := by
    rw [hQ_eq]
    positivity
  have hQ_quad : g * (1 - 1 / (p : ℝ)) * complexIndepQ p g ^ 2 = complexIndepQ p g - 1 := by
    rw [hQ_eq]
    have h1ms_sq : (1 - s) ^ 2 = 2 * (1 - s) - x := by
      calc (1 - s) ^ 2 = 1 - 2 * s + s ^ 2 := by ring
        _ = 1 - 2 * s + (1 - x) := by rw [hs_sq]
        _ = 2 * (1 - s) - x := by ring
    dsimp [g]
    calc ((p : ℝ) / (4 * ((p : ℝ) - 1)) * x) * (1 - 1 / (p : ℝ)) * (2 * (1 - s) / x) ^ 2
        = ((1 - s) ^ 2) / x := by
          field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hx0]
          ring
      _ = (2 * (1 - s) - x) / x := by rw [h1ms_sq]
      _ = 2 * (1 - s) / x - 1 := by field_simp [ne_of_gt hx0]
  have hlog_g : Real.log g = Real.log (p : ℝ) - Real.log 4 - Real.log ((p : ℝ) - 1) +
      Real.log x := by
    dsimp [g]
    rw [Real.log_mul (by positivity) (ne_of_gt hx0),
      Real.log_div (ne_of_gt hp_pos) (by positivity),
      Real.log_mul four_ne_zero (ne_of_gt hp1_pos)]
    ring
  have hlog_Q : Real.log (complexIndepQ p g) =
      Real.log 2 + Real.log (1 - s) - Real.log x := by
    rw [hQ_eq, Real.log_div (ne_of_gt (mul_pos zero_lt_two h1s_pos)) (ne_of_gt hx0),
      Real.log_mul two_ne_zero (ne_of_gt h1s_pos)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 * 2 := by norm_num
    rw [this, Real.log_mul two_ne_zero two_ne_zero]
    ring
  have h1g : 1 / g = 4 * ((p : ℝ) - 1) / ((p : ℝ) * x) := by
    dsimp [g]
    field_simp [ne_of_gt hp_pos, ne_of_gt hp1_pos, ne_of_gt hx0]
  rw [complexIndepRate_def, universalRate_def, hQ_quad, hlog_Q, hQ_eq, hlog_g, hlog4, h1g]
  dsimp only [s]
  field_simp [ne_of_gt hp_pos, ne_of_gt hx0]
  ring

/-! #### Section 9.3: Complex Symmetric Random Tensors (`p = 3`) -/

/-- Stationary branch `l = (1 - 2 g - √(1 - 4 g)) / (2 g)` for `p = 3` complex symmetric
random tensors. -/
def complexSymL (g : ℝ) : ℝ :=
  (1 - 2 * g - Real.sqrt (1 - 4 * g)) / (2 * g)

theorem complexSymL_def (g : ℝ) :
    complexSymL g = (1 - 2 * g - Real.sqrt (1 - 4 * g)) / (2 * g) := by rfl

/-- Large-`N` effective action `h_sym_cp(g, l)` for `p = 3` complex symmetric random tensors. -/
def complexSymRate (g l : ℝ) : ℝ :=
  Real.log 2 - 2 / (3 * g) - Real.log l + l / (g * (1 + l))

theorem complexSymRate_def (g l : ℝ) :
    complexSymRate g l = Real.log 2 - 2 / (3 * g) - Real.log l + l / (g * (1 + l)) := by rfl

/-- Critical squared-norm scale `ν_c^2 = 3 α / (8 N)` for `p = 3` complex symmetric random
tensors (`B = 2`). -/
def complexSymCriticalNormPow (α : ℝ) (N : ℕ) : ℝ :=
  3 * α / (8 * (N : ℝ))

theorem complexSymCriticalNormPow_def (α : ℝ) (N : ℕ) :
    complexSymCriticalNormPow α N = 3 * α / (8 * (N : ℝ)) := by rfl

theorem complexSymScale_eq {N : ℕ} (hN : 0 < N) {α ν : ℝ} (hα : 0 < α) :
    2 * (N : ℝ) * ν ^ 2 / (3 * α) = (ν ^ 2 / complexSymCriticalNormPow α N) / 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [complexSymCriticalNormPow_def]
  field_simp [ne_of_gt hN_pos, ne_of_gt hα]
  ring

theorem complexSymL_pos {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1 / 4) : 0 < complexSymL g := by
  rw [complexSymL_def]
  set s : ℝ := Real.sqrt (1 - 4 * g)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - 4 * g := Real.sq_sqrt (by linarith)
  have hnum : 1 - 2 * g - s = ((1 - s) ^ 2) / 2 := by
    nlinarith [hs_sq]
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have h1s_pos : 0 < 1 - s := by linarith
  rw [hnum]
  positivity

/-- Stationarity `∂h_sym_cp / ∂l = 0` at `l = complexSymL g` for `0 < g ≤ 1 / 4`. -/
theorem hasDerivAt_complexSymRate_complexSymL {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1 / 4) :
    HasDerivAt (complexSymRate g) 0 (complexSymL g) := by
  set l : ℝ := complexSymL g
  have hl_pos : 0 < l := complexSymL_pos hg0 hg1
  have h1l_pos : 0 < 1 + l := by linarith
  have hquad : g * (1 + l) ^ 2 = l := by
    dsimp [l]
    rw [complexSymL_def]
    have hs_sq : Real.sqrt (1 - 4 * g) ^ 2 = 1 - 4 * g := Real.sq_sqrt (by linarith)
    field_simp [ne_of_gt hg0]
    rw [show 1 - g * 4 = 1 - 4 * g by ring]
    linear_combination hs_sq
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log 2 - 2 / (3 * g) - Real.log t) (-l⁻¹) l := by
    have h := (hasDerivAt_const l (Real.log 2 - 2 / (3 * g))).fun_sub
      (Real.hasDerivAt_log (ne_of_gt hl_pos))
    simpa using h
  have hd_den : HasDerivAt (fun t : ℝ ↦ g * (1 + t)) g l := by
    have h := ((hasDerivAt_const l (1 : ℝ)).fun_add (hasDerivAt_id l)).const_mul g
    simpa using h
  have hd_frac : HasDerivAt (fun t : ℝ ↦ t / (g * (1 + t)))
      ((1 * (g * (1 + l)) - l * g) / (g * (1 + l)) ^ 2) l :=
    (hasDerivAt_id l).fun_div hd_den (ne_of_gt (mul_pos hg0 h1l_pos))
  have hd_all := hd_log.fun_add hd_frac
  have hfun : (fun t : ℝ ↦ Real.log 2 - 2 / (3 * g) - Real.log t + t / (g * (1 + t))) =
      complexSymRate g := by
    ext t
    exact (complexSymRate_def g t).symm
  rw [hfun] at hd_all
  have hzero : -l⁻¹ + (1 * (g * (1 + l)) - l * g) / (g * (1 + l)) ^ 2 = 0 := by
    field_simp [ne_of_gt hl_pos, ne_of_gt hg0, ne_of_gt h1l_pos]
    linear_combination -hquad
  rwa [hzero] at hd_all

/-- Exact universality identity `h_sym_cp(x / 4, l(x / 4)) = 2 h_3(x)` for `p = 3` complex
symmetric random tensors (`0 < x ≤ 1`, corresponding to `B = 2`). -/
theorem complexSymRate_eq_two_mul_universalRate_three {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    complexSymRate (x / 4) (complexSymL (x / 4)) = 2 * universalRate 3 x := by
  set s : ℝ := Real.sqrt (1 - x)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_lt : s < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith
  have hs_sq : s ^ 2 = 1 - x := Real.sq_sqrt (sub_nonneg.mpr hx1)
  have h1s_pos : 0 < 1 - s := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hl_eq : complexSymL (x / 4) = (1 - s) ^ 2 / x := by
    rw [complexSymL_def, show 1 - 4 * (x / 4) = 1 - x by ring]
    change (1 - 2 * (x / 4) - s) / (2 * (x / 4)) = (1 - s) ^ 2 / x
    have : 2 - x - 2 * s = (1 - s) ^ 2 := by linarith [hs_sq]
    field_simp [ne_of_gt hx0]
    linarith
  have hl_pos : 0 < complexSymL (x / 4) := by
    rw [hl_eq]
    positivity
  have h1l_eq : 1 + complexSymL (x / 4) = 2 * (1 - s) / x := by
    rw [hl_eq]
    field_simp [ne_of_gt hx0]
    linarith [hs_sq]
  have hfrac : complexSymL (x / 4) / ((x / 4) * (1 + complexSymL (x / 4))) =
      2 * (1 - s) / x := by
    rw [h1l_eq, hl_eq]
    field_simp [ne_of_gt hx0, ne_of_gt h1s_pos]
    ring
  have hlog_l : Real.log (complexSymL (x / 4)) = 2 * Real.log (1 - s) - Real.log x := by
    rw [hl_eq, Real.log_div (pow_ne_zero 2 (ne_of_gt h1s_pos)) (ne_of_gt hx0), Real.log_pow]
    norm_num
  rw [complexSymRate_def, universalRate_def, hfrac, hlog_l]
  dsimp only [s]
  norm_num
  field_simp [ne_of_gt hx0]
  ring

end Papers.arxiv_2510_20398
