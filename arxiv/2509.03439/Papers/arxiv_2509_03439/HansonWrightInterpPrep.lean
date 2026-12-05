module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfan Zhao, "Concentration Inequalities
   for Sub-Weibull Random Tensors", arXiv:2509.03439 (v2), https://arxiv.org/abs/2509.03439.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03439.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Basic

/-!
# Interpolation-Regime (`1 < α < 2`) Analytic, Linear `L^p`, and Entropy/Herbst Helpers

This module formalizes preparatory results for the `1 < α < 2` interpolation regime of Theorem 3.1
(`thm:3.1`, `main.tex:178-183`) of *Concentration Inequalities for Sub-Weibull Random Tensors*
(`arXiv:2509.03439v2`): $L^p$ Minkowski/integrability helpers, finite-dimensional $\ell^r$ vector
norms, symmetric MGF and linear $L^p$ moment bounds, product entropy tensorization, and Herbst
concentration for clamped $\ell^{\alpha^*}$ norms.

## Main definitions

* `lpVecNorm`: $\ell^r$ norm $(\sum_i |v_i|^r)^{1/r}$ on `Fin n → ℝ`.
* `alphaConj`: Hölder conjugate exponent $\alpha^* = \alpha / (\alpha - 1)$ for $\alpha > 1$.
* `cLinInterp`: explicit $\alpha$-dependent constant in the linear $L^p$ moment bound.
* `boxEnt`, `fClamp`, `fClampInf`: product entropy functional and clamped $\ell^{\alpha^*}$ norm.

## Main results

* `rpow_integral_add_le`, `rpow_integral_add3_le`, `memLp_of_integrable_rpow`,
  `integrable_rpow_of_memLp`: $L^p$ Minkowski inequalities and moment integrability bridges.
* `lpVecNorm_le_l2`, `l2_opNorm_mulVec_le`: $\ell^r \le \ell^2$ ($r \ge 2$) and matrix operator norm
  vector bounds.
* `linear_lp_moment_bound_interp`: symmetric linear $L^p$ moment bound in $\ell^2$ and
  $\ell^{\alpha^*}$ norms.
* `boxEnt_pi_le_sum`, `boxEnt_exp_le_sq_diff`, `herbst_lp_pos_bound`,
  `lpVecNorm_sub_inf_sq_sum_le`: entropy tensorization and Herbst $L^q$ bounds.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator Matrix Topology

namespace Papers.arxiv_2509_03439

/-! ### 1. Elementary Analytic, `L^p`, and Vector `ℓ^r` Helpers -/

section Helpers

/-- Power cancellation helper: `a ^ (1 / p) ≤ b` implies `a ≤ b ^ p` for `0 ≤ a` and `0 < p`. -/
theorem rpow_cancel_one_div_le {a b p : ℝ} (ha : 0 ≤ a) (hp : 0 < p)
    (h : a ^ (1 / p) ≤ b) : a ≤ b ^ p := by
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hp.le
  rwa [← Real.rpow_mul ha, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

/-- Minkowski inequality in $L^p$ ($p \ge 1$) for nonnegative functions. -/
theorem rpow_integral_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {f g : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    (∫ ω, (f ω + g ω) ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, f ω ^ p ∂μ) ^ (1 / p) + (∫ ω, g ω ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfg := lpNorm_add_le hf (ENNReal.one_le_ofReal.mpr hp) (g := g)
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top
      (hf.add hg).aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal hq0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le] at hfg
  have h1 : (∫ x, ‖f x‖ ^ p ∂μ) = ∫ ω, f ω ^ p ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ p) (Real.norm_of_nonneg (hf_nn ω)))
  have h2 : (∫ x, ‖g x‖ ^ p ∂μ) = ∫ ω, g ω ^ p ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ p) (Real.norm_of_nonneg (hg_nn ω)))
  have h3 : (∫ x, ‖(f + g) x‖ ^ p ∂μ) = ∫ ω, (f ω + g ω) ^ p ∂μ := integral_congr_ae
    (.of_forall fun ω ↦ congrArg (· ^ p) (Real.norm_of_nonneg (add_nonneg (hf_nn ω) (hg_nn ω))))
  rw [h1, h2, h3] at hfg; simpa [one_div] using hfg

/-- Three-term Minkowski inequality in $L^p$ ($p \ge 1$) for nonnegative functions. -/
theorem rpow_integral_add3_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 1 ≤ p) {f g h : Ω → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hh_nn : ∀ ω, 0 ≤ h ω) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal p) μ) (hh : MemLp h (ENNReal.ofReal p) μ) :
    (∫ ω, (f ω + g ω + h ω) ^ p ∂μ) ^ (1 / p) ≤
      (∫ ω, f ω ^ p ∂μ) ^ (1 / p) + (∫ ω, g ω ^ p ∂μ) ^ (1 / p) +
        (∫ ω, h ω ^ p ∂μ) ^ (1 / p) := by
  have h1 := rpow_integral_add_le hp (fun ω ↦ add_nonneg (hf_nn ω) (hg_nn ω)) hh_nn (hf.add hg) hh
  linarith [rpow_integral_add_le hp hf_nn hg_nn hf hg]

/-- `MemLp` membership from domination of `|f ·| ^ p` by an integrable function. -/
theorem memLp_of_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hle : ∀ ω, |f ω| ^ p ≤ g ω) : MemLp f (ENNReal.ofReal p) μ :=
  (integrable_norm_rpow_iff hf (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
    (hg.mono' ((hf.norm.aemeasurable.pow_const p).aestronglyMeasurable.congr
      (.of_forall fun ω ↦ by rw [ENNReal.toReal_ofReal hp.le])) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs]
        exact hle ω))

/-- Integrability of `|f ·| ^ p` from `MemLp f (ENNReal.ofReal p) μ`. -/
theorem integrable_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ |f ω| ^ p) μ :=
  (hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).congr
    (.of_forall fun ω ↦ by simp [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs])

/-- The finite-dimensional $\ell^r$ norm $(\sum_i |v_i|^r)^{1/r}$ on `Fin n → ℝ`. -/
@[expose] noncomputable def lpVecNorm (r : ℝ) {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |v i| ^ r) ^ (1 / r)

/-- Definitional formula for `lpVecNorm`. -/
theorem lpVecNorm_def (r : ℝ) {n : ℕ} (v : Fin n → ℝ) :
    lpVecNorm r v = (∑ i : Fin n, |v i| ^ r) ^ (1 / r) := rfl

/-- Nonnegativity of `lpVecNorm`. -/
theorem lpVecNorm_nonneg (r : ℝ) {n : ℕ} (v : Fin n → ℝ) : 0 ≤ lpVecNorm r v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) r) _

/-- `lpVecNorm` vanishes on the zero vector for `r ≠ 0`. -/
theorem lpVecNorm_zero {r : ℝ} (hr : r ≠ 0) (n : ℕ) : lpVecNorm r (0 : Fin n → ℝ) = 0 := by
  rw [lpVecNorm, one_div]; simp [Real.zero_rpow hr, Real.zero_rpow (inv_ne_zero hr)]

/-- Triangle inequality for `lpVecNorm r` when `1 ≤ r`. -/
theorem lpVecNorm_add_le {r : ℝ} (hr : 1 ≤ r) {n : ℕ} (u v : Fin n → ℝ) :
    lpVecNorm r (u + v) ≤ lpVecNorm r u + lpVecNorm r v :=
  (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (u i) (v i))
      (zero_le_one.trans hr)) (by positivity)).trans
    (Real.Lp_add_le_of_nonneg Finset.univ hr (fun i _ ↦ abs_nonneg (u i))
      fun i _ ↦ abs_nonneg (v i))

/-- Monotonicity $\ell^r \le \ell^2$ for $r \ge 2$. -/
theorem lpVecNorm_le_l2 {r : ℝ} (hr : 2 ≤ r) {n : ℕ} (v : Fin n → ℝ) :
    lpVecNorm r v ≤ Real.sqrt (∑ i : Fin n, v i ^ 2) := by
  have hr0 : 0 < r := by linarith
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (v i)) with
      h0 | hsum_pos
  · have hv0 : v = 0 := funext fun i ↦ sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i (Finset.mem_univ i))
    rw [hv0, lpVecNorm_zero hr0.ne']; exact Real.sqrt_nonneg _
  · set S : ℝ := Real.sqrt (∑ i : Fin n, v i ^ 2)
    have hS_pos : 0 < S := Real.sqrt_pos.mpr hsum_pos
    have hsum_div : ∑ i : Fin n, (|v i| / S) ^ r ≤ 1 := calc
      ∑ i : Fin n, (|v i| / S) ^ r ≤ ∑ i : Fin n, (|v i| / S) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have h1 : |v i| / S ≤ 1 := (div_le_one hS_pos).mpr <| by
          rw [← Real.sqrt_sq (abs_nonneg (v i)), sq_abs]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
        simpa [Real.rpow_two] using
          Real.rpow_le_rpow_of_exponent_ge' (by positivity) h1 zero_le_two hr
      _ = (∑ i : Fin n, v i ^ 2) / S ^ 2 := by simp_rw [div_pow, sq_abs, ← Finset.sum_div]
      _ = 1 := by rw [Real.sq_sqrt hsum_pos.le, div_self hsum_pos.ne']
    have hsum_le : ∑ i : Fin n, |v i| ^ r ≤ S ^ r := by
      have hmul := mul_le_mul_of_nonneg_right hsum_div (Real.rpow_nonneg hS_pos.le r)
      rw [one_mul, Finset.sum_mul] at hmul
      exact hmul.trans_eq' (Finset.sum_congr rfl fun i _ ↦ by
        rw [Real.div_rpow (abs_nonneg _) hS_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos r).ne'])
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le
      (one_div_pos.mpr hr0).le).trans_eq
      (by rw [← Real.rpow_mul hS_pos.le, mul_one_div_cancel hr0.ne', Real.rpow_one])

/-- Euclidean matrix-vector operator norm bound $\|M y\|_2 \le \|M\|_{\mathrm{op}} \|y\|_2$. -/
theorem l2_opNorm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (M *ᵥ y) i ^ 2) ≤ ‖M‖ * Real.sqrt (∑ j : Fin n, y j ^ 2) := by
  simpa [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs] using M.l2_opNorm_mulVec (WithLp.toLp 2 y)

end Helpers

/-! ### 2. Symmetric MGF and Linear `L^p` Moment Bound (`1 < α < 2`) -/

section SymmetricLinearBound

/-- Hölder conjugate exponent $\alpha^* = \alpha / (\alpha - 1)$ for $\alpha > 1$. -/
noncomputable def alphaConj (α : ℝ) : ℝ := α / (α - 1)

/-- For $1 < \alpha < 2$, the conjugate exponent satisfies $\alpha^* > 2$. -/
theorem two_lt_alphaConj {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) : 2 < alphaConj α := by
  dsimp [alphaConj]; rw [lt_div_iff₀ (sub_pos.mpr hα1)]; linarith

/-- `α` and `alphaConj α` are Hölder conjugates for `1 < α`. -/
theorem holderConjugate_alphaConj {α : ℝ} (hα1 : 1 < α) :
    Real.HolderConjugate α (alphaConj α) := Real.HolderConjugate.conjExponent hα1

/-- Conjugate identity $1 - 1/\alpha^* = 1/\alpha$ for $\alpha > 1$. -/
theorem one_sub_inv_alphaConj {α : ℝ} (hα1 : 1 < α) : 1 - 1 / alphaConj α = 1 / α := by
  have hc := (holderConjugate_alphaConj hα1).inv_add_inv_eq_one
  rw [← one_div, ← one_div] at hc; linarith

private noncomputable def cYoung (α : ℝ) : ℝ :=
  (alphaConj α)⁻¹ * (α / 2) ^ (-(alphaConj α / α))

private lemma abs_mul_le_half_rpow_add_cYoung {α : ℝ} (hα1 : 1 < α) (t x : ℝ) :
    |t * x| ≤ |x| ^ α / 2 + cYoung α * |t| ^ alphaConj α := by
  have hc := holderConjugate_alphaConj hα1
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hcs0 : 0 < alphaConj α := hc.symm.pos
  have hy := Real.geom_mean_le_arith_mean2_weighted (div_nonneg zero_le_one hα0.le)
    (div_nonneg zero_le_one hcs0.le) (by positivity : 0 ≤ (α / 2) * |x| ^ α)
    (by positivity : 0 ≤ (α / 2) ^ (-(alphaConj α / α)) * |t| ^ alphaConj α)
    (by simpa [one_div] using hc.inv_add_inv_eq_one)
  have hleft : ((α / 2) * |x| ^ α) ^ (1 / α) *
      ((α / 2) ^ (-(alphaConj α / α)) * |t| ^ alphaConj α) ^ (1 / alphaConj α) = |t * x| := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (abs_nonneg x), mul_one_div_cancel hα0.ne', Real.rpow_one,
      ← Real.rpow_mul (by positivity),
      show -(alphaConj α / α) * (1 / alphaConj α) = -(1 / α) by field_simp [hα0.ne', hcs0.ne'],
      ← Real.rpow_mul (abs_nonneg t), mul_one_div_cancel hcs0.ne', Real.rpow_one,
      Real.rpow_neg (by positivity), abs_mul]
    field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < α / 2) (1 / α)).ne']
  rw [hleft] at hy; exact hy.trans_eq (by dsimp [cYoung]; field_simp [hα0.ne', hcs0.ne'])

private lemma exp_le_one_add_add_sq_div_two_mul_exp_abs (u : ℝ) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * Real.exp |u| := by
  have hs (x : ℝ) : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  have ht : HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ))
      (Real.exp u - (1 + u)) := by
    simpa [Finset.sum_range_succ, Nat.factorial, add_comm] using (hasSum_nat_add_iff' 2).mpr (hs u)
  suffices Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp |u| by linarith
  rw [← ht.tsum_eq, ← ((hs |u|).mul_left (u ^ 2 / 2)).tsum_eq]
  refine ht.summable.tsum_le_tsum (fun k ↦ (le_abs_self _).trans ?_) ((hs |u|).mul_left _).summable
  have hfac : (2 : ℝ) * (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.factorial_succ, mul_assoc] using
      Nat.mul_le_mul_right k.factorial (show 2 ≤ (k + 2) * (k + 1) by nlinarith))
  rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k + 2).factorial), pow_add, sq_abs,
    mul_comm, show u ^ 2 / 2 * (|u| ^ k / (k.factorial : ℝ)) =
      u ^ 2 * |u| ^ k / (2 * (k.factorial : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

private lemma sq_mul_exp_le_exp_rpow {α : ℝ} (hα1 : 1 < α) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp x ≤ 8 * Real.exp (cYoung α) * Real.exp (x ^ α) := by
  have hsq : x ^ 2 ≤ 8 * Real.exp (x ^ α / 2) := by
    by_cases hx1 : x ≤ 1
    · exact (pow_le_one₀ hx hx1).trans (by linarith [Real.one_le_exp (by positivity : 0 ≤
      x ^ α / 2)])
    · push Not at hx1
      have h2α : (x ^ α) ^ 2 ≤ 8 * Real.exp (x ^ α / 2) := by
        have h := Real.pow_div_factorial_le_exp (x ^ α / 2) (by positivity) 2
        norm_num [Nat.factorial_succ] at h; linarith
      have hx2 : x ^ 2 ≤ (x ^ α) ^ 2 := by
        rw [← Real.rpow_two x, ← Real.rpow_two (x ^ α), ← Real.rpow_mul hx]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
      exact hx2.trans h2α
  have hexp : Real.exp x ≤ Real.exp (cYoung α) * Real.exp (x ^ α / 2) := by
    have h1 := abs_mul_le_half_rpow_add_cYoung hα1 1 x
    rw [one_mul, abs_one, Real.one_rpow, mul_one, abs_of_nonneg hx] at h1
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul hsq hexp (Real.exp_pos _).le (by positivity)).trans_eq
    (by rw [mul_assoc, mul_left_comm (Real.exp (x ^ α / 2)), ← Real.exp_add, add_halves]; ring)

private noncomputable def cMgfInterp (α : ℝ) : ℝ :=
  max (cYoung α + 1) (8 * Real.exp (cYoung α))

private lemma cMgfInterp_pos {α : ℝ} : 0 < cMgfInterp α :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Exponential moment bound `∫ ω, Real.exp (|X ω| ^ α) ∂μ ≤ 2` from unit $\psi_\alpha$-norm. -/
theorem integral_exp_rpow_le_two_of_psiOrliczNorm_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hmem : MemOrliczPsi α X μ)
    (hnorm : psiOrliczNorm α X μ ≤ 1) :
    Integrable (fun ω ↦ Real.exp (|X ω| ^ α)) μ ∧ ∫ ω, Real.exp (|X ω| ^ α) ∂μ ≤ 2 := by
  have he : eOrliczPsiNorm α X μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hmem,
      ← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hnorm
  simpa using (eOrliczPsiNorm_le_iff_integral_exp_le_two hα hXm (c := 1) zero_lt_one).mp he

private lemma symmetric_mgf_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {α : ℝ} (hα1 : 1 < α) {X : Ω → ℝ}
    (hXm : AEStronglyMeasurable X μ) (hsym : IdentDistrib (-X) X μ μ)
    (hmem : MemOrliczPsi α X μ) (hnorm : psiOrliczNorm α X μ ≤ 1) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) μ ∧
      mgf X μ t ≤ Real.exp (cMgfInterp α * (t ^ 2 + |t| ^ alphaConj α)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hcs0 : 0 < alphaConj α := (holderConjugate_alphaConj hα1).symm.pos
  obtain ⟨hint_exp, hexp_le2⟩ := integral_exp_rpow_le_two_of_psiOrliczNorm_le_one hα0 hXm hmem hnorm
  have hint_t (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * X ω)) μ :=
    (hint_exp.const_mul (Real.exp (cYoung α * |s| ^ alphaConj α))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hXm.const_mul s)) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          linarith [abs_mul_le_half_rpow_add_cYoung hα1 s (X ω),
            Real.rpow_nonneg (abs_nonneg (X ω)) α])))
  refine ⟨hint_t t, ?_⟩
  by_cases ht1 : |t| ≤ 1
  · have hsym_int : ∫ ω, Real.exp (t * X ω) ∂μ = ∫ ω, Real.exp (-(t * X ω)) ∂μ := by
      have h1 := congrFun (mgf_congr_identDistrib hsym) t
      rw [mgf_neg, mgf, mgf] at h1; simpa [neg_mul] using h1.symm
    have hpt (ω : Ω) : (Real.exp (t * X ω) + Real.exp (-(t * X ω))) / 2 ≤
        1 + (t ^ 2 / 2) * (8 * Real.exp (cYoung α) * Real.exp (|X ω| ^ α)) := by
      have h1 := exp_le_one_add_add_sq_div_two_mul_exp_abs (t * X ω)
      have h2 := exp_le_one_add_add_sq_div_two_mul_exp_abs (-(t * X ω))
      rw [abs_neg, neg_sq] at h2
      have hexp_abs : Real.exp |t * X ω| ≤ Real.exp |X ω| := by
        rw [abs_mul]; exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (abs_nonneg _) ht1)
      have hterm : (t * X ω) ^ 2 / 2 * Real.exp |t * X ω| ≤
          (t ^ 2 / 2) * (8 * Real.exp (cYoung α) * Real.exp (|X ω| ^ α)) := by
        rw [mul_pow, ← sq_abs (X ω)]
        nlinarith [mul_le_mul_of_nonneg_left hexp_abs (by positivity : 0 ≤ t ^ 2 * |X ω| ^ 2 / 2),
          mul_le_mul_of_nonneg_left (sq_mul_exp_le_exp_rpow hα1 (abs_nonneg (X ω)))
            (by positivity : 0 ≤ t ^ 2 / 2)]
      linarith
    have hI := integral_mono (((hint_t t).add (by simpa [neg_mul] using hint_t (-t))).div_const 2)
      ((integrable_const (1 : ℝ)).add ((hint_exp.const_mul _).const_mul _)) hpt
    simp only [Pi.add_apply, integral_div, integral_add (hint_t t)
      (by simpa [neg_mul] using hint_t (-t)), integral_add (integrable_const (1 : ℝ))
      ((hint_exp.const_mul _).const_mul _), integral_const, probReal_univ, one_smul,
      integral_const_mul] at hI
    rw [← hsym_int] at hI
    have hm : (t ^ 2 / 2) * (8 * Real.exp (cYoung α) * ∫ ω, Real.exp (|X ω| ^ α) ∂μ) ≤
        8 * Real.exp (cYoung α) * t ^ 2 := by
      have h1 : 8 * Real.exp (cYoung α) * ∫ ω, Real.exp (|X ω| ^ α) ∂μ ≤
          8 * Real.exp (cYoung α) * 2 :=
        mul_le_mul_of_nonneg_left hexp_le2 (by positivity)
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring)
    have hI1 : mgf X μ t ≤ 1 + 8 * Real.exp (cYoung α) * t ^ 2 := by rw [mgf]; linarith
    refine (hI1.trans_eq (add_comm _ _)).trans
      ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ?_))
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg t)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) cMgfInterp_pos.le)
  · push Not at ht1
    have hhalf_pt (ω : Ω) : Real.exp (|X ω| ^ α / 2) ≤ (1 + Real.exp (|X ω| ^ α)) / 2 := by
      have hsq : Real.exp (|X ω| ^ α / 2) ^ 2 = Real.exp (|X ω| ^ α) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (|X ω| ^ α / 2) - 1)]
    have hint_half : Integrable (fun ω ↦ Real.exp (|X ω| ^ α / 2)) μ :=
      (((integrable_const (1 : ℝ)).add hint_exp).div_const 2).mono'
        (Real.continuous_exp.comp_aestronglyMeasurable
          (((hXm.norm.aemeasurable.pow_const α).div_const 2).aestronglyMeasurable))
        (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hhalf_pt ω)
    have hI_half : ∫ ω, Real.exp (|X ω| ^ α / 2) ∂μ ≤ 3 / 2 := by
      have hm := integral_mono hint_half (((integrable_const (1 : ℝ)).add hint_exp).div_const 2)
        hhalf_pt
      simp only [Pi.add_apply, integral_div, integral_add (integrable_const (1 : ℝ)) hint_exp,
        integral_const, probReal_univ, one_smul] at hm; linarith
    have hpt2 (ω : Ω) : Real.exp (t * X ω) ≤
        Real.exp (cYoung α * |t| ^ alphaConj α) * Real.exp (|X ω| ^ α / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        linarith [abs_mul_le_half_rpow_add_cYoung hα1 t (X ω)]))
    have hI2 := (integral_mono (hint_t t) (hint_half.const_mul _) hpt2).trans_eq
      (integral_const_mul _ _)
    calc mgf X μ t ≤ Real.exp (cYoung α * |t| ^ alphaConj α) * (3 / 2) :=
          hI2.trans (mul_le_mul_of_nonneg_left hI_half (Real.exp_pos _).le)
      _ ≤ Real.exp (cYoung α * |t| ^ alphaConj α) * Real.exp (|t| ^ alphaConj α) :=
          mul_le_mul_of_nonneg_left ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (3 / 2 : ℝ) ≤
            Real.exp 1).trans (Real.exp_le_exp.mpr (Real.one_le_rpow ht1.le hcs0.le)))
            (Real.exp_pos _).le
      _ = Real.exp ((cYoung α + 1) * |t| ^ alphaConj α) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (cMgfInterp α * (t ^ 2 + |t| ^ alphaConj α)) := Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg t)) cMgfInterp_pos.le))

/-- Constant in `linear_lp_moment_bound_interp`. -/
noncomputable def cLinInterp (α : ℝ) : ℝ :=
  2 * Real.exp 2 * max (Real.sqrt (cMgfInterp α)) (cMgfInterp α ^ (1 / alphaConj α))

/-- Positivity of `cLinInterp α`. -/
theorem cLinInterp_pos {α : ℝ} : 0 < cLinInterp α := by
  have := cMgfInterp_pos (α := α); dsimp [cLinInterp]; positivity

/-- Symmetric linear $L^p$ moment bound (`1 < α`, `p ≥ 1`) in $\ell^2$ and $\ell^{\alpha^*}$
norms. -/
theorem linear_lp_moment_bound_interp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {U : Fin n → Ω → ℝ} (hind : iIndepFun U μ) (hUm : ∀ i, AEStronglyMeasurable (U i) μ)
    (hsym : ∀ i, IdentDistrib (-U i) (U i) μ μ) {α : ℝ} (hα1 : 1 < α)
    (hmem : ∀ i, MemOrliczPsi α (U i) μ) (hnorm : ∀ i, psiOrliczNorm α (U i) μ ≤ 1)
    (v : Fin n → ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (∫ ω, |∑ i : Fin n, v i * U i ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤
      cLinInterp α * (Real.sqrt (p : ℝ) * Real.sqrt (∑ i : Fin n, v i ^ 2) +
        (p : ℝ) ^ (1 / α) * lpVecNorm (alphaConj α) v) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hcs0 : 0 < alphaConj α := (holderConjugate_alphaConj hα1).symm.pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set V2 : ℝ := Real.sqrt (∑ i : Fin n, v i ^ 2); set Vs : ℝ := lpVecNorm (alphaConj α) v
  by_cases hv : v = 0
  · subst hv; have hV2 : 0 ≤ V2 := Real.sqrt_nonneg _; have hVs : 0 ≤ Vs := lpVecNorm_nonneg _ _
    have hCL : 0 ≤ cLinInterp α := cLinInterp_pos.le
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, abs_zero,
      zero_pow (Nat.ne_of_gt hp), integral_zero, one_div, Real.zero_rpow (inv_pos.mpr hp_pos).ne']
    positivity
  · have hV2_pos : 0 < V2 :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm fun h0 ↦ hv (funext fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i (Finset.mem_univ i)))))
    have hVs_pos : 0 < Vs :=
      Real.rpow_pos_of_pos (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (Ne.symm fun h0 ↦ hv (funext fun i ↦ abs_eq_zero.mp
          ((Real.rpow_eq_zero (abs_nonneg _) hcs0.ne').mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
              h0 i (Finset.mem_univ i)))))) _
    set C0 : ℝ := cMgfInterp α; have hC0 : 0 < C0 := cMgfInterp_pos
    set a : ℝ := Real.sqrt ((p : ℝ) / C0) / V2
    set b : ℝ := ((p : ℝ) / C0) ^ (1 / alphaConj α) / Vs
    set lam : ℝ := min a b
    have hlam_pos : 0 < lam := lt_min (div_pos (Real.sqrt_pos.mpr (div_pos hp_pos hC0)) hV2_pos)
      (div_pos (Real.rpow_pos_of_pos (div_pos hp_pos hC0) _) hVs_pos)
    let W : Fin n → Ω → ℝ := fun i ω ↦ v i * U i ω
    have hindW : iIndepFun W μ :=
      hind.comp (fun i x ↦ v i * x) fun _ ↦ measurable_const.mul measurable_id
    have hWm : ∀ i, AEStronglyMeasurable (W i) μ := fun i ↦ (hUm i).const_mul (v i)
    have hsum_mgf (s : ℝ) : Integrable (fun ω ↦ Real.exp (s * ∑ i : Fin n, W i ω)) μ ∧
        ∫ ω, Real.exp (s * ∑ i : Fin n, W i ω) ∂μ ≤
          Real.exp (C0 * (s ^ 2 * V2 ^ 2 + |s| ^ alphaConj α * Vs ^ alphaConj α)) := by
      have hmgf (i : Fin n) : Integrable (fun ω ↦ Real.exp (s * W i ω)) μ ∧
          mgf (W i) μ s ≤ Real.exp (C0 * ((s * v i) ^ 2 + |s * v i| ^ alphaConj α)) := by
        simpa only [W, mgf, mul_assoc] using
          symmetric_mgf_bound hα1 (hUm i) (hsym i) (hmem i) (hnorm i) (s * v i)
      refine ⟨hindW.integrable_exp_mul_sum_of_aemeasurable (fun i _ ↦ (hWm i).aemeasurable)
        (fun i _ ↦ (hmgf i).1), (hindW.mgf_sum_le_exp_sum (t := s) (s := Finset.univ)
        (fun i _ ↦ (hWm i).aemeasurable) (fun i _ ↦ (hmgf i).2)).trans_eq ?_⟩
      congr 1; rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hsq : ∑ i : Fin n, (s * v i) ^ 2 = s ^ 2 * V2 ^ 2 := by
        dsimp [V2]; simp_rw [mul_pow, ← Finset.mul_sum,
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hr : ∑ i : Fin n, |s * v i| ^ alphaConj α = |s| ^ alphaConj α * Vs ^ alphaConj α := by
        simp_rw [abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg _), ← Finset.mul_sum]
        dsimp [Vs, lpVecNorm]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hcs0.ne',
          Real.rpow_one]
      rw [hsq, hr]
    have hlam_V2 : C0 * (lam ^ 2 * V2 ^ 2) ≤ (p : ℝ) := by
      have h2 := pow_le_pow_left₀ hlam_pos.le (min_le_left a b : lam ≤ a) 2
      rw [div_pow, Real.sq_sqrt (by positivity)] at h2
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hC0.le).trans_eq
        (by field_simp [hC0.ne', hV2_pos.ne'])
    have hlam_Vs : C0 * (lam ^ alphaConj α * Vs ^ alphaConj α) ≤ (p : ℝ) := by
      have h2 := Real.rpow_le_rpow hlam_pos.le (min_le_right a b : lam ≤ b) hcs0.le
      rw [Real.div_rpow (by positivity) hVs_pos.le, ← Real.rpow_mul (by positivity),
        one_div_mul_cancel hcs0.ne', Real.rpow_one] at h2
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h2 (by positivity)) hC0.le).trans_eq
        (by field_simp [hC0.ne', (Real.rpow_pos_of_pos hVs_pos _).ne'])
    have h_pos := hsum_mgf lam; rw [abs_of_pos hlam_pos] at h_pos
    have h_neg := hsum_mgf (-lam); rw [neg_sq, abs_neg, abs_of_pos hlam_pos] at h_neg
    set S : Ω → ℝ := fun ω ↦ ∑ i : Fin n, W i ω
    have hpt_dom (ω : Ω) : (lam ^ p / (p.factorial : ℝ)) * |S ω| ^ p ≤
        Real.exp (lam * S ω) + Real.exp (-lam * S ω) := by
      have hfac := Real.pow_div_factorial_le_exp (|lam * S ω|) (abs_nonneg _) p
      have hexp : Real.exp |lam * S ω| ≤ Real.exp (lam * S ω) + Real.exp (-lam * S ω) := by
        rcases le_total 0 (lam * S ω) with h | h
        · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-lam * S ω)]
        · rw [abs_of_nonpos h, neg_mul]; linarith [Real.exp_pos (lam * S ω)]
      rw [show (lam ^ p / (p.factorial : ℝ)) * |S ω| ^ p = |lam * S ω| ^ p / (p.factorial : ℝ) by
        rw [abs_mul, abs_of_pos hlam_pos, mul_pow]; ring]
      exact hfac.trans hexp
    have hint_S : Integrable (fun ω ↦ |S ω| ^ p) μ :=
      ((h_pos.1.add h_neg.1).const_mul ((p.factorial : ℝ) / lam ^ p)).mono'
        (((Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hWm i).norm).pow p)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) p)]
          exact (mul_le_mul_of_nonneg_left (hpt_dom ω)
            (by positivity : 0 ≤ (p.factorial : ℝ) / lam ^ p)).trans_eq'
            (by field_simp [(pow_pos hlam_pos p).ne',
              (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne']))
    have hm := integral_mono (hint_S.const_mul (lam ^ p / (p.factorial : ℝ)))
      (h_pos.1.add h_neg.1) hpt_dom
    rw [integral_const_mul, Pi.add_def, integral_add h_pos.1 h_neg.1] at hm
    have hexp_2p : Real.exp (C0 * (lam ^ 2 * V2 ^ 2 + lam ^ alphaConj α * Vs ^ alphaConj α)) ≤
        Real.exp (2 * (p : ℝ)) := Real.exp_le_exp.mpr (by rw [mul_add]; linarith)
    have hI_le : ∫ ω, |S ω| ^ p ∂μ ≤ (2 * Real.exp 2 * (p : ℝ) / lam) ^ p := by
      have hm2 : (lam ^ p / (p.factorial : ℝ)) * ∫ ω, |S ω| ^ p ∂μ ≤
          2 * Real.exp (2 * (p : ℝ)) := hm.trans (by linarith [h_pos.2, h_neg.2, hexp_2p])
      have hf : (p.factorial : ℝ) ≤ (p : ℝ) ^ p := by exact_mod_cast Nat.factorial_le_pow p
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ p := le_self_pow₀ one_le_two (Nat.ne_of_gt hp)
      calc ∫ ω, |S ω| ^ p ∂μ
          = ((p.factorial : ℝ) / lam ^ p) * ((lam ^ p / (p.factorial : ℝ)) *
              ∫ ω, |S ω| ^ p ∂μ) := by
            field_simp [(pow_pos hlam_pos p).ne', (Nat.cast_pos.mpr (Nat.factorial_pos p)).ne']
        _ ≤ ((p.factorial : ℝ) * (2 * Real.exp (2 * (p : ℝ)))) / lam ^ p := by
            rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_left hm2 (by positivity)
        _ ≤ ((p : ℝ) ^ p * 2 ^ p * (Real.exp 2) ^ p) / lam ^ p := by
            refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlam_pos.le p)
            rw [← Real.exp_nat_mul, mul_comm (p : ℝ) 2, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hf h2p (by positivity) (by positivity)) (Real.exp_pos _).le
        _ = (2 * Real.exp 2 * (p : ℝ) / lam) ^ p := by rw [div_pow, mul_pow, mul_pow]; ring
    have hr_le : (∫ ω, |S ω| ^ p ∂μ) ^ (1 / (p : ℝ)) ≤ 2 * Real.exp 2 * ((p : ℝ) / lam) := by
      have h1 := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hI_le
        (one_div_pos.mpr hp_pos).le
      rw [← Real.rpow_natCast (_ / lam) p, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
      simpa [mul_div_assoc] using h1
    have hinv_lam : (p : ℝ) / lam ≤ max (Real.sqrt C0) (C0 ^ (1 / alphaConj α)) *
        (Real.sqrt (p : ℝ) * V2 + (p : ℝ) ^ (1 / α) * Vs) := by
      rcases min_choice a b with hlam | hlam
      · rw [show lam = a from hlam]; dsimp [a]
        have heq : (p : ℝ) / (Real.sqrt ((p : ℝ) / C0) / V2) =
            Real.sqrt C0 * (Real.sqrt (p : ℝ) * V2) := by
          rw [Real.sqrt_div hp_pos.le, div_div_eq_mul_div,
            div_eq_iff (div_pos (Real.sqrt_pos.mpr hp_pos) (Real.sqrt_pos.mpr hC0)).ne']
          field_simp [(Real.sqrt_pos.mpr hC0).ne']; nlinarith [Real.mul_self_sqrt hp_pos.le]
        rw [heq]; exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
      · rw [show lam = b from hlam]; dsimp [b]
        have hp_rp : (p : ℝ) / (p : ℝ) ^ (1 / alphaConj α) = (p : ℝ) ^ (1 / α) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
          conv_lhs => lhs; rw [← Real.rpow_one (p : ℝ)]
          rw [← Real.rpow_add hp_pos, ← sub_eq_add_neg, one_sub_inv_alphaConj hα1]
        have heq : (p : ℝ) / (((p : ℝ) / C0) ^ (1 / alphaConj α) / Vs) =
            C0 ^ (1 / alphaConj α) * ((p : ℝ) ^ (1 / α) * Vs) := by
          rw [Real.div_rpow hp_pos.le hC0.le, div_div_eq_mul_div, ← hp_rp]
          field_simp [(Real.rpow_pos_of_pos hp_pos _).ne', (Real.rpow_pos_of_pos hC0 _).ne']
        rw [heq]; exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    exact hr_le.trans ((mul_le_mul_of_nonneg_left hinv_lam (by positivity)).trans_eq
      (by dsimp [cLinInterp, C0]; ring))

end SymmetricLinearBound

/-! ### 3. Product Entropy Tensorization, Herbst Concentration, and Norm Infimum -/

section HerbstConvexConc

/-- Measurability of updating coordinate `j` in `(Fin m → ℝ) × ℝ`. -/
theorem measurable_prod_update {m : ℕ} (j : Fin m) :
    Measurable fun q : (Fin m → ℝ) × ℝ ↦ Function.update q.1 j q.2 :=
  measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp_rw [Function.update_self]; exact measurable_snd
    · simp_rw [Function.update_of_ne hk]; exact (measurable_pi_apply k).comp measurable_fst

/-- Measurability of updating coordinate `i` of `y : Fin n → ℝ` as a function of `u : ℝ`. -/
theorem measurable_update_coord {n : ℕ} (i : Fin n) (y : Fin n → ℝ) :
    Measurable fun u : ℝ ↦ Function.update y i u :=
  measurable_pi_iff.mpr fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp_rw [Function.update_self]; exact measurable_id
    · simp_rw [Function.update_of_ne hk]; exact measurable_const

private lemma integral_Icc_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {c C : ℝ}
    (hbd : ∀ a, c ≤ f a ∧ f a ≤ C) :
    Integrable f μ ∧ c ≤ ∫ a, f a ∂μ ∧ ∫ a, f a ∂μ ≤ C :=
  have hi : Integrable f μ := Integrable.of_mem_Icc c C hf.aemeasurable (.of_forall hbd)
  ⟨hi, (integral_mono (integrable_const c) hi fun a ↦ (hbd a).1).trans_eq'
      (by rw [integral_const, probReal_univ, one_smul]),
    (integral_mono hi (integrable_const C) fun a ↦ (hbd a).2).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])⟩

private lemma abs_log_le_of_mem_Icc {c C v : ℝ} (hc : 0 < c) (hv : c ≤ v ∧ v ≤ C) :
    |Real.log v| ≤ max |Real.log c| |Real.log C| :=
  abs_le.mpr
    ⟨by linarith [Real.log_le_log hc hv.1, neg_abs_le (Real.log c),
       le_max_left |Real.log c| |Real.log C|],
     by linarith [Real.log_le_log (hc.trans_le hv.1) hv.2, le_abs_self (Real.log C),
       le_max_right |Real.log c| |Real.log C|]⟩

/-- Product entropy functional $\mathrm{Ent}_\mu(g) = \int g \log g - (\int g) \log(\int g)$. -/
noncomputable def boxEnt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → ℝ) : ℝ :=
  ∫ a, g a * Real.log (g a) ∂μ - (∫ a, g a ∂μ) * Real.log (∫ a, g a ∂μ)

private lemma integrable_mul_log_of_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {c C : ℝ} (hc : 0 < c) (hf_bd : ∀ a, c ≤ f a ∧ f a ≤ C) (hg_bd : ∀ a, c ≤ g a ∧ g a ≤ C) :
    Integrable (fun a ↦ f a * Real.log (g a)) μ := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hC0 : 0 ≤ C := hc.le.trans ((hf_bd a₀).1.trans (hf_bd a₀).2)
  set M : ℝ := C * max |Real.log c| |Real.log C|
  refine Integrable.of_mem_Icc (-M) M (hf.mul hg.log).aemeasurable (.of_forall fun a ↦ abs_le.mp ?_)
  rw [abs_mul, abs_of_pos (hc.trans_le (hf_bd a).1)]
  exact mul_le_mul (hf_bd a).2 (abs_log_le_of_mem_Icc hc (hg_bd a)) (abs_nonneg _) hC0

private lemma boxEnt_le_const_log_diff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} {c d C : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hgm : Measurable g) (hg_bd : ∀ a, c ≤ g a ∧ g a ≤ C) :
    boxEnt μ g ≤ ∫ a, (g a * Real.log (g a / d) - g a + d) ∂μ := by
  obtain ⟨hint_g, hG_ge, _⟩ := integral_Icc_bounds μ hgm hg_bd
  have hint_gl := integrable_mul_log_of_Icc (μ := μ) hgm hgm hc hg_bd hg_bd
  have hG_pos : 0 < ∫ a, g a ∂μ := hc.trans_le hG_ge
  have hsub := integral_sub hint_gl (hint_g.const_mul (Real.log d + 1))
  have hadd := integral_add (hint_gl.sub (hint_g.const_mul (Real.log d + 1))) (integrable_const d)
  simp only [Pi.sub_apply, integral_const, probReal_univ, one_smul, integral_const_mul] at hadd hsub
  have h_eq : ∫ a, (g a * Real.log (g a / d) - g a + d) ∂μ =
      ∫ a, g a * Real.log (g a) ∂μ - (Real.log d + 1) * ∫ a, g a ∂μ + d := calc
    ∫ a, (g a * Real.log (g a / d) - g a + d) ∂μ
        = ∫ a, (g a * Real.log (g a) - (Real.log d + 1) * g a + d) ∂μ := integral_congr_ae
          (.of_forall fun a ↦ by
            dsimp only; rw [Real.log_div (hc.trans_le (hg_bd a).1).ne' hd.ne']; ring)
    _ = ∫ a, g a * Real.log (g a) ∂μ - (Real.log d + 1) * ∫ a, g a ∂μ + d := by rw [hadd, hsub]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hd hG_pos)
  rw [Real.log_div hd.ne' hG_pos.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hG_pos.le
  simp_rw [mul_sub, mul_one, mul_div_cancel₀ _ hG_pos.ne'] at hmul
  rw [h_eq, boxEnt]; linarith

/-- Integrability of conditional entropy `x ↦ boxEnt μ (fun u ↦ ψ (x, u))` for bounded `ψ`. -/
theorem boxEnt_bounded_integrable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure Ω₁} {ν : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ψ : Ω₂ × Ω₁ → ℝ} (hψ : Measurable ψ) {c C : ℝ} (hc : 0 < c)
    (hψbd : ∀ q, c ≤ ψ q ∧ ψ q ≤ C) :
    Integrable (fun x : Ω₂ ↦ boxEnt μ (fun u ↦ ψ (x, u))) ν := by
  have hm1 : Measurable (fun x : Ω₂ ↦ ∫ u, ψ (x, u) ∂μ) :=
    hψ.stronglyMeasurable.integral_prod_right'.measurable
  have hm2 : Measurable (fun x : Ω₂ ↦ ∫ u, ψ (x, u) * Real.log (ψ (x, u)) ∂μ) :=
    (hψ.mul hψ.log).stronglyMeasurable.integral_prod_right'.measurable
  set M : ℝ := 2 * C * max 1 (max |Real.log c| |Real.log C|)
  refine Integrable.of_mem_Icc (-M) M (hm2.sub (hm1.mul hm1.log)).aemeasurable
    (.of_forall fun x ↦ abs_le.mp ?_)
  have hmx : Measurable (fun u ↦ ψ (x, u)) := hψ.comp (measurable_const.prodMk measurable_id)
  have hGbd := (integral_Icc_bounds μ hmx (fun u ↦ hψbd (x, u))).2
  have hil := integrable_mul_log_of_Icc (μ := μ) hmx hmx hc (fun u ↦ hψbd (x, u))
    (fun u ↦ hψbd (x, u))
  have hC0 : 0 ≤ C := hc.le.trans (hGbd.1.trans hGbd.2)
  have hlog_m (v : ℝ) (hv : c ≤ v ∧ v ≤ C) :
      |v * Real.log v| ≤ C * max |Real.log c| |Real.log C| := by
    rw [abs_mul, abs_of_pos (hc.trans_le hv.1)]
    exact mul_le_mul hv.2 (abs_log_le_of_mem_Icc hc hv) (abs_nonneg _) hC0
  have h1 : |∫ u, ψ (x, u) * Real.log (ψ (x, u)) ∂μ| ≤ C * max |Real.log c| |Real.log C| :=
    (norm_integral_le_integral_norm _).trans ((integral_mono hil.norm (integrable_const _)
      fun u ↦ hlog_m _ (hψbd (x, u))).trans_eq (by rw [integral_const, probReal_univ, one_smul]))
  have h2 := hlog_m _ hGbd
  have hmax : max |Real.log c| |Real.log C| ≤ max 1 (max |Real.log c| |Real.log C|) :=
    le_max_right _ _
  exact (abs_sub _ _).trans (by dsimp [M]; nlinarith)

private lemma log_sum_ineq_ent {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ₀ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    {f : α → β → ℝ} (hf_meas : Measurable (Function.uncurry f)) {c C : ℝ} (hc : 0 < c)
    (hf_bd : ∀ x₀ u, c ≤ f x₀ u ∧ f x₀ u ≤ C) :
    boxEnt ν (fun u ↦ ∫ x₀, f x₀ u ∂μ₀) ≤ ∫ x₀, boxEnt ν (f x₀) ∂μ₀ := by
  let b (u : β) : ℝ := ∫ x₀, f x₀ u ∂μ₀; let A (x₀ : α) : ℝ := ∫ u, f x₀ u ∂ν
  have hf_mx (x₀ : α) : Measurable (f x₀) := hf_meas.comp (measurable_const.prodMk measurable_id)
  have hf_mu (u : β) : Measurable (fun x₀ ↦ f x₀ u) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  have hb_meas : Measurable b := hf_meas.stronglyMeasurable.integral_prod_left.measurable
  have hA_meas : Measurable A := hf_meas.stronglyMeasurable.integral_prod_right.measurable
  have hb_bd (u : β) := (integral_Icc_bounds μ₀ (hf_mu u) (fun x₀ ↦ hf_bd x₀ u)).2
  have hA_bd (x₀ : α) := (integral_Icc_bounds ν (hf_mx x₀) (hf_bd x₀)).2
  obtain ⟨hb_int, hB_ge, _⟩ := integral_Icc_bounds ν hb_meas hb_bd
  obtain ⟨hA_int, _⟩ := integral_Icc_bounds μ₀ hA_meas hA_bd
  set B : ℝ := ∫ u, b u ∂ν; have hB_pos : 0 < B := hc.trans_le hB_ge
  have hf_prod_int : Integrable (Function.uncurry f) (μ₀.prod ν) :=
    Integrable.of_mem_Icc c C hf_meas.aemeasurable (.of_forall fun p ↦ hf_bd p.1 p.2)
  have hAB : ∫ x₀, A x₀ ∂μ₀ = B :=
    (integral_prod (Function.uncurry f) hf_prod_int).symm.trans
      (integral_prod_symm (Function.uncurry f) hf_prod_int)
  have hflogf_prod := integrable_mul_log_of_Icc (μ := μ₀.prod ν) hf_meas hf_meas hc
    (fun p ↦ hf_bd p.1 p.2) (fun p ↦ hf_bd p.1 p.2)
  have hflogb_prod := integrable_mul_log_of_Icc (μ := μ₀.prod ν) hf_meas
    (hb_meas.comp measurable_snd) hc (fun p ↦ hf_bd p.1 p.2) (fun p ↦ hb_bd p.2)
  have hstep_x (x₀ : α) :
      ∫ u, f x₀ u * Real.log (b u) ∂ν - A x₀ * Real.log B ≤ boxEnt ν (f x₀) := by
    have hApos : 0 < A x₀ := hc.trans_le (hA_bd x₀).1
    have hi1 := integrable_mul_log_of_Icc (μ := ν) (hf_mx x₀) (hf_mx x₀) hc (hf_bd x₀) (hf_bd x₀)
    have hi2 := integrable_mul_log_of_Icc (μ := ν) (hf_mx x₀) hb_meas hc (hf_bd x₀) hb_bd
    have hint_fx := (integral_Icc_bounds ν (hf_mx x₀) (hf_bd x₀)).1
    have htan (u : β) : f x₀ u * Real.log (b u) - f x₀ u * Real.log B - b u * (A x₀ / B) +
        f x₀ u ≤ f x₀ u * Real.log (f x₀ u) - f x₀ u * Real.log (A x₀) := by
      have hfpos : 0 < f x₀ u := hc.trans_le (hf_bd x₀ u).1
      have hbpos : 0 < b u := hc.trans_le (hb_bd u).1
      have hlog' := Real.log_le_sub_one_of_pos
        (div_pos (div_pos hApos hB_pos) (div_pos hfpos hbpos))
      rw [Real.log_div (div_pos hApos hB_pos).ne' (div_pos hfpos hbpos).ne',
        Real.log_div hApos.ne' hB_pos.ne', Real.log_div hfpos.ne' hbpos.ne'] at hlog'
      have hm := mul_le_mul_of_nonneg_left hlog' hfpos.le
      have hquot : f x₀ u * (A x₀ / B / (f x₀ u / b u) - 1) = b u * (A x₀ / B) - f x₀ u := by
        field_simp [hfpos.ne', hbpos.ne', hB_pos.ne']
      rw [hquot] at hm; simp only [mul_sub] at hm; linarith
    have hm := integral_mono
      (((hi2.sub (hint_fx.mul_const _)).sub (hb_int.mul_const _)).add hint_fx)
      (hi1.sub (hint_fx.mul_const _)) htan
    have hL := integral_add ((hi2.sub (hint_fx.mul_const (Real.log B))).sub
      (hb_int.mul_const (A x₀ / B))) hint_fx
    have hLa := integral_sub (hi2.sub (hint_fx.mul_const (Real.log B)))
      (hb_int.mul_const (A x₀ / B))
    have hLs := integral_sub hi2 (hint_fx.mul_const (Real.log B))
    have hR := integral_sub hi1 (hint_fx.mul_const (Real.log (A x₀)))
    simp only [Pi.sub_apply, Pi.add_apply, integral_mul_const] at hm hL hLa hLs hR
    have hBA : B * (A x₀ / B) = A x₀ := mul_div_cancel₀ _ hB_pos.ne'
    change _ ≤ ∫ u, f x₀ u * Real.log (f x₀ u) ∂ν - A x₀ * Real.log (A x₀); linarith
  have hm := integral_mono (hflogb_prod.integral_prod_left.sub (hA_int.mul_const (Real.log B)))
    (hflogf_prod.integral_prod_left.sub
      (integrable_mul_log_of_Icc (μ := μ₀) hA_meas hA_meas hc hA_bd hA_bd)) hstep_x
  have hL := integral_sub hflogb_prod.integral_prod_left (hA_int.mul_const (Real.log B))
  have hF : ∫ u, b u * Real.log (b u) ∂ν =
      ∫ x₀, ∫ u, Function.uncurry f (x₀, u) * Real.log ((b ∘ Prod.snd) (x₀, u)) ∂ν ∂μ₀ := by
    rw [← integral_prod _ hflogb_prod, integral_prod_symm _ hflogb_prod]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp [b]; rw [integral_mul_const])
  simp only [Pi.sub_apply, integral_mul_const] at hm hL
  rw [boxEnt, hF]; rw [hL, hAB] at hm; exact hm

/-- Product entropy tensorization inequality on `Measure.pi ν`. -/
theorem boxEnt_pi_le_sum :
    ∀ (n : ℕ) (ν : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
      (T : (Fin n → ℝ) → ℝ), Measurable T → ∀ (c C : ℝ), 0 < c → (∀ x, c ≤ T x ∧ T x ≤ C) →
      boxEnt (Measure.pi ν) T ≤
        ∑ i : Fin n, ∫ x, boxEnt (ν i) (fun u ↦ T (Function.update x i u)) ∂(Measure.pi ν)
  | 0, ν, _, T, _, _, _, _, _ => by
    have hconst : T = fun _ ↦ T 0 := funext fun x ↦ congrArg T (Subsingleton.elim x 0)
    rw [boxEnt, hconst, integral_const, integral_const, probReal_univ, one_smul]; simp
  | n + 1, ν, _, T, hTm, c, C, hc, hT_bd => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let μ₀ : Measure ℝ := ν 0; let ν' : Fin n → Measure ℝ := fun j ↦ ν j.succ
    let P' : Measure (Fin n → ℝ) := Measure.pi ν'
    let T' : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ T (e.symm p)
    have hmp : MeasurePreserving e (Measure.pi ν) (μ₀.prod P') := by
      simpa only [Fin.succAbove_zero] using measurePreserving_piFinSuccAbove ν 0
    have hT'm : Measurable T' := hTm.comp e.symm.measurable
    have hT'bd (p : ℝ × (Fin n → ℝ)) : c ≤ T' p ∧ T' p ≤ C := hT_bd _
    have hT'_int : Integrable T' (μ₀.prod P') :=
      Integrable.of_mem_Icc c C hT'm.aemeasurable (.of_forall hT'bd)
    have hT'log_int := integrable_mul_log_of_Icc (μ := μ₀.prod P') hT'm hT'm hc hT'bd hT'bd
    let S : (Fin n → ℝ) → ℝ := fun x' ↦ ∫ u, T' (u, x') ∂μ₀
    have hSm : Measurable S := hT'm.stronglyMeasurable.integral_prod_left'.measurable
    have hSbd (x' : Fin n → ℝ) : c ≤ S x' ∧ S x' ≤ C :=
      (integral_Icc_bounds μ₀ (hT'm.comp (measurable_id.prodMk measurable_const))
        (fun u ↦ hT'bd (u, x'))).2
    have hSlog_int := integrable_mul_log_of_Icc (μ := P') hSm hSm hc hSbd hSbd
    have hent_split :
        boxEnt (Measure.pi ν) T = (∫ x', boxEnt μ₀ (fun u ↦ T' (u, x')) ∂P') + boxEnt P' S := by
      rw [boxEnt, ← hmp.symm.integral_comp', ← hmp.symm.integral_comp']
      have hsub := integral_sub hT'log_int.integral_prod_right hSlog_int
      change (∫ p, T' p * Real.log (T' p) ∂(μ₀.prod P')) - (∫ p, T' p ∂(μ₀.prod P')) *
        Real.log (∫ p, T' p ∂(μ₀.prod P')) = _
      rw [integral_prod_symm T' hT'_int,
        integral_prod_symm (fun p ↦ T' p * Real.log (T' p)) hT'log_int, boxEnt]
      change _ = (∫ x', (∫ u, T' (u, x') * Real.log (T' (u, x')) ∂μ₀ -
        S x' * Real.log (S x')) ∂P') + _
      linarith
    have hupd0 (u₀ u : ℝ) (x' : Fin n → ℝ) :
        Function.update (e.symm (u₀, x')) 0 u = e.symm (u, x') := by
      ext k; exact Fin.cases (by simp [e]) (fun j ↦ by simp [e]) k
    have hupds (j : Fin n) (u₀ u : ℝ) (x' : Fin n → ℝ) :
        Function.update (e.symm (u₀, x')) j.succ u = e.symm (u₀, Function.update x' j u) := by
      ext k; exact Fin.cases (by simp [e, Function.update_of_ne (Fin.succ_ne_zero j).symm])
        (fun m ↦ by by_cases hm : m = j <;> simp [e, hm]) k
    have hterm0 : ∫ x', boxEnt μ₀ (fun u ↦ T' (u, x')) ∂P' =
        ∫ x, boxEnt (ν 0) (fun u ↦ T (Function.update x 0 u)) ∂(Measure.pi ν) := by
      have hint_b : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ boxEnt μ₀ (fun u ↦ T' (u, p.2)))
          (μ₀.prod P') :=
        ((integrable_const (μ := μ₀) (1 : ℝ)).mul_prod
          (hT'log_int.integral_prod_right.sub hSlog_int)).congr (.of_forall fun _ ↦ one_mul _)
      rw [← hmp.symm.integral_comp']
      calc ∫ x', boxEnt μ₀ (fun u ↦ T' (u, x')) ∂P'
          = ∫ p : ℝ × (Fin n → ℝ), boxEnt μ₀ (fun u ↦ T' (u, p.2)) ∂(μ₀.prod P') := by
            rw [integral_prod_symm _ hint_b]; simp [integral_const, probReal_univ]
        _ = _ := (integral_congr_ae (.of_forall fun p ↦ by simp_rw [hupd0]; rfl)).symm
    have hih := boxEnt_pi_le_sum n ν' S hSm c C hc hSbd
    have hterms (j : Fin n) :
        ∫ x', boxEnt (ν' j) (fun u ↦ S (Function.update x' j u)) ∂P' ≤
          ∫ x, boxEnt (ν j.succ) (fun u ↦ T (Function.update x j.succ u)) ∂(Measure.pi ν) := by
      let ψ : (ℝ × (Fin n → ℝ)) × ℝ → ℝ := fun q ↦ T' (q.1.1, Function.update q.1.2 j q.2)
      have hψm : Measurable ψ := hT'm.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_prod_update j).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      let φ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ boxEnt (ν' j) (fun u ↦ ψ (p, u))
      have hφ_int : Integrable φ (μ₀.prod P') := boxEnt_bounded_integrable hψm hc (fun _ ↦ hT'bd _)
      have hSφ_int : Integrable (fun x' ↦ boxEnt (ν' j) (fun u ↦ S (Function.update x' j u))) P' :=
        boxEnt_bounded_integrable (hSm.comp (measurable_prod_update j)) hc (fun _ ↦ hSbd _)
      have hpt (x' : Fin n → ℝ) :
          boxEnt (ν' j) (fun u ↦ S (Function.update x' j u)) ≤ ∫ u₀, φ (u₀, x') ∂μ₀ :=
        log_sum_ineq_ent (f := fun u₀ u ↦ T' (u₀, Function.update x' j u))
          (hT'm.comp (measurable_fst.prodMk ((measurable_update_coord j x').comp measurable_snd)))
          hc (fun _ _ ↦ hT'bd _)
      calc ∫ x', boxEnt (ν' j) (fun u ↦ S (Function.update x' j u)) ∂P'
          ≤ ∫ x', ∫ u₀, φ (u₀, x') ∂μ₀ ∂P' := integral_mono hSφ_int hφ_int.integral_prod_right hpt
        _ = ∫ p, φ p ∂(μ₀.prod P') := (integral_prod_symm φ hφ_int).symm
        _ = ∫ x, boxEnt (ν j.succ) (fun u ↦ T (Function.update x j.succ u)) ∂(Measure.pi ν) := by
            rw [← hmp.symm.integral_comp']
            exact integral_congr_ae (.of_forall fun p ↦ by simp_rw [hupds]; rfl)
    calc boxEnt (Measure.pi ν) T
        = (∫ x', boxEnt μ₀ (fun u ↦ T' (u, x')) ∂P') + boxEnt P' S := hent_split
      _ ≤ ∫ x, boxEnt (ν 0) (fun u ↦ T (Function.update x 0 u)) ∂(Measure.pi ν) +
            ∑ j : Fin n, ∫ x, boxEnt (ν j.succ) (fun u ↦ T (Function.update x j.succ u))
              ∂(Measure.pi ν) := by
          linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterms j]
      _ = ∑ i : Fin (n + 1),
            ∫ x, boxEnt (ν i) (fun u ↦ T (Function.update x i u)) ∂(Measure.pi ν) := by
          rw [Fin.sum_univ_succ]

private lemma exp_neg_le_one_sub_add_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let φ (x : ℝ) : ℝ := x ^ 2 / 2 + 1 - x - Real.exp (-x)
  have hderiv (x : ℝ) : HasDerivAt φ (x - 1 + Real.exp (-x)) x := by
    have h1 := (((hasDerivAt_pow 2 x).div_const 2).add_const 1).sub (hasDerivAt_id x)
    exact (h1.sub (hasDerivAt_id x).neg.exp).congr_deriv (by simp)
  have hmono : MonotoneOn φ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).hasDerivWithinAt) fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hu hu; dsimp [φ] at h0; norm_num at h0; linarith

/-- Modified log-Sobolev inequality for `exp (lam * h)` relative to a lower bound `m ≤ h`. -/
theorem boxEnt_exp_le_sq_diff {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (hhm : Measurable h) {R m lam : ℝ} (hlam : 0 < lam) (hhbd : ∀ u, 0 ≤ h u ∧ h u ≤ R)
    (hm_ge0 : 0 ≤ m) (hm_le : ∀ u, m ≤ h u) :
    boxEnt ν (fun u ↦ Real.exp (lam * h u)) ≤
      (lam ^ 2 / 2) * ∫ u, Real.exp (lam * h u) * (h u - m) ^ 2 ∂ν := by
  set d : ℝ := Real.exp (lam * m)
  have hgm : Measurable (fun u ↦ Real.exp (lam * h u)) := (hhm.const_mul lam).exp
  have hgbd (u : ℝ) : 1 ≤ Real.exp (lam * h u) ∧ Real.exp (lam * h u) ≤ Real.exp (lam * R) :=
    ⟨Real.one_le_exp (mul_nonneg hlam.le (hhbd u).1),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hhbd u).2 hlam.le)⟩
  have h1 := boxEnt_le_const_log_diff ν zero_lt_one (Real.exp_pos (lam * m)) hgm hgbd
  have hlog_eq (u : ℝ) : Real.log (Real.exp (lam * h u) / d) = lam * (h u - m) := by
    dsimp [d]; rw [← Real.exp_sub, Real.log_exp]; ring
  have hpt (u : ℝ) : Real.exp (lam * h u) * Real.log (Real.exp (lam * h u) / d) -
      Real.exp (lam * h u) + d ≤ (lam ^ 2 / 2) * (Real.exp (lam * h u) * (h u - m) ^ 2) := by
    set δ : ℝ := lam * (h u - m); have hδ : 0 ≤ δ := mul_nonneg hlam.le (sub_nonneg.mpr (hm_le u))
    have hTeq : Real.exp (lam * h u) * Real.exp (-δ) = d := by
      dsimp [d, δ]; rw [← Real.exp_add]; congr 1; ring
    rw [hlog_eq u]
    have hquad : δ - 1 + Real.exp (-δ) ≤ δ ^ 2 / 2 := by
      linarith [exp_neg_le_one_sub_add_sq_div_two hδ]
    calc Real.exp (lam * h u) * δ - Real.exp (lam * h u) + d
        = Real.exp (lam * h u) * (δ - 1 + Real.exp (-δ)) := by linarith [hTeq]
      _ ≤ Real.exp (lam * h u) * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_left hquad (Real.exp_pos _).le
      _ = (lam ^ 2 / 2) * (Real.exp (lam * h u) * (h u - m) ^ 2) := by dsimp [δ]; ring
  have hm1 : Integrable (fun u ↦ Real.exp (lam * h u) * Real.log (Real.exp (lam * h u) / d) -
      Real.exp (lam * h u) + d) ν := by
    simp_rw [hlog_eq]
    refine Integrable.of_mem_Icc (-(Real.exp (lam * R) * (lam * (R + m) + 1) + d))
      (Real.exp (lam * R) * (lam * (R + m) + 1) + d)
      ((hgm.mul ((hhm.sub_const m).const_mul lam)).sub hgm |>.add_const d).aemeasurable
      (.of_forall fun u ↦ abs_le.mp ?_)
    have hl : |lam * (h u - m)| ≤ lam * (R + m) := by
      rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by linarith [abs_of_nonneg (hhbd u).1, abs_of_nonneg hm_ge0,
          (hhbd u).2])) hlam.le
    have ha := abs_add_le (Real.exp (lam * h u) * (lam * (h u - m)) - Real.exp (lam * h u)) d
    have hb := abs_sub (Real.exp (lam * h u) * (lam * (h u - m))) (Real.exp (lam * h u))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hb; rw [abs_of_pos (Real.exp_pos _)] at ha
    have hmul : Real.exp (lam * h u) * |lam * (h u - m)| ≤ Real.exp (lam * R) * (lam * (R + m)) :=
      mul_le_mul (hgbd u).2 hl (abs_nonneg _) (Real.exp_pos _).le
    dsimp [d] at ha ⊢; linarith [(hgbd u).2]
  have hGint : Integrable (fun u ↦ Real.exp (lam * h u) * (h u - m) ^ 2) ν :=
    Integrable.of_mem_Icc 0 (Real.exp (lam * R) * R ^ 2)
      (hgm.mul ((hhm.sub_const m).pow_const 2)).aemeasurable
      (.of_forall fun u ↦ ⟨mul_nonneg (Real.exp_pos _).le (sq_nonneg _),
        mul_le_mul (hgbd u).2 (pow_le_pow_left₀ (sub_nonneg.mpr (hm_le u))
          (by linarith [(hhbd u).2]) 2) (sq_nonneg _) (Real.exp_pos _).le⟩)
  exact h1.trans ((integral_mono hm1 (hGint.const_mul _) hpt).trans_eq (integral_const_mul _ _))

private lemma herbst_subgaussian_mgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) {R B : ℝ}
    (hR : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ R)
    (hEnt : ∀ lam : ℝ, 0 < lam →
      boxEnt μ (fun ω ↦ Real.exp (lam * Z ω)) ≤
        (lam ^ 2 * B ^ 2 / 2) * ∫ ω, Real.exp (lam * Z ω) ∂μ) :
    ∀ lam : ℝ, 0 < lam →
      ∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ ≤ Real.exp (lam ^ 2 * B ^ 2 / 2) := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hR0 : 0 ≤ R := (hR ω₀).1.trans (hR ω₀).2
  let M (t : ℝ) : ℝ := ∫ ω, Real.exp (t * Z ω) ∂μ
  let M' (t : ℝ) : ℝ := ∫ ω, Z ω * Real.exp (t * Z ω) ∂μ
  have hZbd (t : ℝ) (ω : Ω) : Real.exp (-|t| * R) ≤ Real.exp (t * Z ω) ∧
      Real.exp (t * Z ω) ≤ Real.exp (|t| * R) := by
    have h1 : |t * Z ω| ≤ |t| * R := by
      rw [abs_mul, abs_of_nonneg (hR ω).1]; exact mul_le_mul_of_nonneg_left (hR ω).2 (abs_nonneg t)
    exact ⟨Real.exp_le_exp.mpr (by linarith [neg_abs_le (t * Z ω)]),
      Real.exp_le_exp.mpr (by linarith [le_abs_self (t * Z ω)])⟩
  have hM_int (t : ℝ) : Integrable (fun ω ↦ Real.exp (t * Z ω)) μ :=
    Integrable.of_mem_Icc _ _ (hZm.const_mul t).exp.aemeasurable (.of_forall (hZbd t))
  have hM_pos (t : ℝ) : 0 < M t := lt_of_lt_of_le (Real.exp_pos _) (by
    simpa [integral_const, probReal_univ] using
      integral_mono (integrable_const _) (hM_int t) fun ω ↦ (hZbd t ω).1)
  have hM_deriv (t : ℝ) : HasDerivAt M (M' t) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun x ω ↦ Z ω * Real.exp (x * Z ω))
      (Metric.ball_mem_nhds t zero_lt_one)
      (.of_forall fun x ↦ (hZm.const_mul x).exp.aestronglyMeasurable) (hM_int t)
      (hZm.mul (hZm.const_mul t).exp).aestronglyMeasurable
      (.of_forall fun ω x hx ↦ ?_) (integrable_const (R * Real.exp ((|t| + 1) * R)))
      (.of_forall fun ω x _ ↦ ?_)).2
    · rw [Metric.mem_ball, Real.dist_eq] at hx
      have hxz : |x| ≤ |t| + 1 := by linarith [abs_sub_abs_le_abs_sub x t]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hR ω).1, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (hR ω).2 (Real.exp_le_exp.mpr ((le_abs_self (x * Z ω)).trans
        (by rw [abs_mul, abs_of_nonneg (hR ω).1]
            exact mul_le_mul hxz (hR ω).2 (hR ω).1 (by positivity)))) (Real.exp_pos _).le hR0
    · simpa [mul_comm] using ((hasDerivAt_id x).mul_const (Z ω)).exp
  let L (t : ℝ) : ℝ := Real.log (M t)
  have hL_deriv (t : ℝ) : HasDerivAt L (M' t / M t) t := (hM_deriv t).log (hM_pos t).ne'
  have hM0 : M 0 = 1 := by simp [M, integral_const, probReal_univ]
  have hL0 : L 0 = 0 := by simp [L, hM0]
  have hM'0 : M' 0 = ∫ ω, Z ω ∂μ := by simp [M']
  let H (t : ℝ) : ℝ := L t / t - (B ^ 2 / 2) * t
  let H' (t : ℝ) : ℝ := ((M' t / M t) * t - L t) / t ^ 2 - B ^ 2 / 2
  have hH_deriv (t : ℝ) (ht : t ∈ Set.Ioi (0 : ℝ)) : HasDerivAt H (H' t) t := by
    have hd := ((hL_deriv t).fun_div (hasDerivAt_id t) (ne_of_gt ht)).fun_sub
      ((hasDerivAt_id t).const_mul (B ^ 2 / 2))
    refine hd.congr_deriv ?_
    dsimp [H']; ring
  have hH'_nonpos (t : ℝ) (ht : t ∈ interior (Set.Ioi (0 : ℝ))) : H' t ≤ 0 := by
    rw [interior_Ioi] at ht; have h1 := hEnt t ht
    have hlog_eq : ∫ ω, Real.exp (t * Z ω) * Real.log (Real.exp (t * Z ω)) ∂μ = t * M' t := by
      simp_rw [Real.log_exp]; rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun ω ↦ by dsimp only; ring)
    rw [boxEnt, hlog_eq] at h1; change t * M' t - M t * L t ≤ (t ^ 2 * B ^ 2 / 2) * M t at h1
    dsimp [H']; rw [sub_nonpos, div_le_iff₀ (sq_pos_of_pos ht)]
    have hmt : (M' t / M t) * t - L t = (t * M' t - M t * L t) / M t := by
      field_simp [(hM_pos t).ne']
    rw [hmt, div_le_iff₀ (hM_pos t)]; linarith
  have hH_anti : AntitoneOn H (Set.Ioi 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hH_deriv t (interior_subset ht)).hasDerivWithinAt) hH'_nonpos
  have htend : Tendsto H (𝓝[>] 0) (𝓝 (∫ ω, Z ω ∂μ)) := by
    have hL_sl := hasDerivAt_iff_tendsto_slope.mp (by simpa [hM0, hM'0] using hL_deriv 0)
    have hsl : Tendsto (fun t ↦ L t / t) (𝓝[>] 0) (𝓝 (∫ ω, Z ω ∂μ)) :=
      (hL_sl.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr
        fun t ↦ by simp [slope_def_field, hL0]
    have hlin : Tendsto (fun t ↦ (B ^ 2 / 2) * t) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    simpa [H] using hsl.sub hlin
  intro lam hlam
  have hle : H lam ≤ ∫ ω, Z ω ∂μ :=
    ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hlam) fun s hs ↦ hH_anti hs.1 hlam hs.2.le)
  have hlog_le : Real.log (M lam) ≤ lam * ∫ ω, Z ω ∂μ + lam ^ 2 * B ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hle hlam.le
    rw [show lam * H lam = Real.log (M lam) - lam ^ 2 * B ^ 2 / 2 by
      dsimp [H, L]; field_simp [hlam.ne']] at this; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le; rw [Real.exp_log (hM_pos lam)] at hexp_le
  calc ∫ ω, Real.exp (lam * (Z ω - ∫ ω', Z ω' ∂μ)) ∂μ
      = ∫ ω, Real.exp (-lam * ∫ ω', Z ω' ∂μ) * Real.exp (lam * Z ω) ∂μ :=
        integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
    _ = Real.exp (-lam * ∫ ω', Z ω' ∂μ) * M lam := integral_const_mul _ _
    _ ≤ Real.exp (-lam * ∫ ω', Z ω' ∂μ) * Real.exp (lam * ∫ ω, Z ω ∂μ + lam ^ 2 * B ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * B ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Herbst $L^q$ upper-tail bound from a sub-Gaussian modified log-Sobolev inequality. -/
theorem herbst_lp_pos_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) {R B : ℝ}
    (hR : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ R) (hB_pos : 0 < B)
    (hEnt : ∀ lam : ℝ, 0 < lam →
      boxEnt μ (fun ω ↦ Real.exp (lam * Z ω)) ≤
        (lam ^ 2 * B ^ 2 / 2) * ∫ ω, Real.exp (lam * Z ω) ∂μ)
    {q : ℕ} (hq : 1 ≤ q) :
    (∫ ω, (max (Z ω - ∫ ω', Z ω' ∂μ) 0) ^ q ∂μ) ^ (1 / (q : ℝ)) ≤
      Real.exp (1 / 2) * Real.sqrt (q : ℝ) * B := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hR0 : 0 ≤ R := (hR ω₀).1.trans (hR ω₀).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set EZ : ℝ := ∫ ω', Z ω' ∂μ
  have hEZ0 : 0 ≤ EZ := integral_nonneg fun ω ↦ (hR ω).1
  have hpos_int : Integrable (fun ω ↦ (max (Z ω - EZ) 0) ^ q) μ :=
    Integrable.of_mem_Icc 0 ((R + |EZ|) ^ q)
      (((hZm.sub measurable_const).max measurable_const).pow_const q).aemeasurable
      (.of_forall fun ω ↦ ⟨pow_nonneg (le_max_right _ _) q, pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith [(hR ω).2, neg_abs_le EZ]) (by positivity)) q⟩)
  set lam : ℝ := Real.sqrt (q : ℝ) / B
  have hlam_pos : 0 < lam := div_pos (Real.sqrt_pos.mpr hq_pos) hB_pos
  have hmgf := herbst_subgaussian_mgf hZm hR hEnt lam hlam_pos
  have hpt (ω : Ω) : (lam ^ q / (q.factorial : ℝ)) * (max (Z ω - EZ) 0) ^ q ≤
      Real.exp (lam * (Z ω - EZ)) := by
    rcases le_total (Z ω - EZ) 0 with h | h
    · rw [max_eq_right h, zero_pow (Nat.ne_of_gt hq), mul_zero]; exact (Real.exp_pos _).le
    · rw [max_eq_left h, show lam ^ q / (q.factorial : ℝ) * (Z ω - EZ) ^ q =
        (lam * (Z ω - EZ)) ^ q / (q.factorial : ℝ) by rw [mul_pow]; ring]
      exact Real.pow_div_factorial_le_exp _ (mul_nonneg hlam_pos.le h) q
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * (Z ω - EZ))) μ :=
    Integrable.of_mem_Icc 0 (Real.exp (lam * (R + |EZ|)))
      ((hZm.sub measurable_const).const_mul lam).exp.aemeasurable
      (.of_forall fun ω ↦ ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [(hR ω).2, neg_abs_le EZ]) hlam_pos.le)⟩)
  have hm := (integral_mono (hpos_int.const_mul _) hexp_int hpt).trans hmgf
  rw [integral_const_mul, show Real.exp (lam ^ 2 * B ^ 2 / 2) = Real.exp ((q : ℝ) / 2) by
    congr 1; dsimp [lam]; rw [div_pow, Real.sq_sqrt hq_pos.le]; field_simp [hB_pos.ne']] at hm
  have hI_le : ∫ ω, (max (Z ω - EZ) 0) ^ q ∂μ ≤ (Real.exp (1 / 2) * Real.sqrt (q : ℝ) * B) ^ q := by
    calc ∫ ω, (max (Z ω - EZ) 0) ^ q ∂μ
        = ((q.factorial : ℝ) / lam ^ q) * ((lam ^ q / (q.factorial : ℝ)) *
            ∫ ω, (max (Z ω - EZ) 0) ^ q ∂μ) := by
          field_simp [(pow_pos hlam_pos q).ne', (Nat.cast_pos.mpr (Nat.factorial_pos q)).ne']
      _ ≤ ((q.factorial : ℝ) * Real.exp ((q : ℝ) / 2)) / lam ^ q := by
          rw [← div_mul_eq_mul_div]; exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ ≤ ((q : ℝ) ^ q * (Real.exp (1 / 2)) ^ q) / lam ^ q := by
          refine div_le_div_of_nonneg_right ?_ (pow_nonneg hlam_pos.le q)
          rw [← Real.exp_nat_mul, show (q : ℝ) * (1 / 2) = (q : ℝ) / 2 by ring]
          exact mul_le_mul (by exact_mod_cast Nat.factorial_le_pow q) le_rfl (by positivity)
            (by positivity)
      _ = (Real.exp (1 / 2) * Real.sqrt (q : ℝ) * B) ^ q := by
          rw [← mul_pow, ← div_pow]; congr 1
          dsimp [lam]; rw [div_div_eq_mul_div, div_eq_iff (Real.sqrt_pos.mpr hq_pos).ne']
          rw [mul_assoc _ _ (Real.sqrt _), mul_assoc (Real.exp (1 / 2)),
            mul_left_comm (Real.sqrt _), Real.mul_self_sqrt hq_pos.le]; ring
  have hr := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hI_le
    (one_div_pos.mpr hq_pos).le
  rwa [← Real.rpow_natCast (_ * B) q, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hq_pos.ne', Real.rpow_one] at hr

private noncomputable def clampBox (M₀ x : ℝ) : ℝ := max (-M₀) (min x M₀)

private lemma abs_clampBox_le {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (x : ℝ) : |clampBox M₀ x| ≤ M₀ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private lemma clampBox_eq_self {M₀ x : ℝ} (hx : |x| ≤ M₀) : clampBox M₀ x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx; simp [clampBox, min_eq_left h2, max_eq_right h1]

private noncomputable def clampVec (M₀ : ℝ) {n : ℕ} (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ clampBox M₀ (y i)

/-- Clamped $\ell^{\alpha^*}$ norm `lpVecNorm (alphaConj α) (M *ᵥ clampVec M₀ y)`. -/
noncomputable def fClamp (α M₀ : ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : ℝ := lpVecNorm (alphaConj α) (M *ᵥ clampVec M₀ y)

/-- Coordinatewise rational infimum of `fClamp α M₀ M` along coordinate `i`. -/
noncomputable def fClampInf (α M₀ : ℝ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (y : Fin n → ℝ) : ℝ := ⨅ q : ℚ, fClamp α M₀ M (Function.update y i (q : ℝ))

/-- When all coordinates satisfy `|y j| ≤ M₀`, `fClamp α M₀ M y` equals
`lpVecNorm (alphaConj α) (M *ᵥ y)`. -/
theorem fClamp_eq_of_abs_le {α M₀ : ℝ} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : ∀ j, |y j| ≤ M₀) :
    fClamp α M₀ M y = lpVecNorm (alphaConj α) (M *ᵥ y) := by
  dsimp [fClamp]; congr 2; ext j; exact clampBox_eq_self (hy j)

/-- Continuity of `fClamp α M₀ M` for `1 < α`. -/
theorem continuous_fClamp {α M₀ : ℝ} (hα1 : 1 < α) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (fClamp α M₀ M) := by
  have hcs0 : 0 < alphaConj α := (holderConjugate_alphaConj hα1).symm.pos
  refine Continuous.rpow_const (continuous_finsetSum Finset.univ fun k _ ↦
    (Continuous.abs ?_).rpow_const fun _ ↦ Or.inr hcs0.le) (fun _ ↦ Or.inr (by positivity))
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum Finset.univ fun j _ ↦
    continuous_const.mul (continuous_const.max ((continuous_apply j).min continuous_const))

/-- Measurability of `fClampInf α M₀ M i` for `1 < α`. -/
theorem measurable_fClampInf {α M₀ : ℝ} (hα1 : 1 < α) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Measurable (fClampInf α M₀ M i) :=
  Measurable.iInf fun q : ℚ ↦ (continuous_fClamp hα1 M).measurable.comp
    (measurable_pi_iff.mpr fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp_rw [Function.update_self]; exact measurable_const
      · simp_rw [Function.update_of_ne hk]; exact measurable_pi_apply k)

/-- Invariance of `fClampInf α M₀ M i` under updating coordinate `i`. -/
theorem fClampInf_update_eq {α M₀ : ℝ} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (y : Fin n → ℝ) (u : ℝ) :
    fClampInf α M₀ M i (Function.update y i u) = fClampInf α M₀ M i y := by
  simp only [fClampInf, Function.update_idem]

/-- Nonnegativity of `fClampInf α M₀ M i y`. -/
theorem fClampInf_nonneg {α M₀ : ℝ} {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (y : Fin n → ℝ) : 0 ≤ fClampInf α M₀ M i y :=
  le_ciInf fun _ ↦ lpVecNorm_nonneg _ _

/-- Nonnegativity and uniform upper bound for `fClamp α M₀ M`. -/
theorem fClamp_bounds {α M₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hM₀ : 0 ≤ M₀) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    0 ≤ fClamp α M₀ M y ∧ fClamp α M₀ M y ≤ Real.sqrt (n : ℝ) * M₀ * ‖M‖ := by
  refine ⟨lpVecNorm_nonneg _ _,
    (lpVecNorm_le_l2 (two_lt_alphaConj hα1 hα2).le _).trans ((l2_opNorm_mulVec_le M _).trans ?_)⟩
  have hsum : ∑ j : Fin n, clampVec M₀ y j ^ 2 ≤ (n : ℝ) * M₀ ^ 2 :=
    calc ∑ j : Fin n, clampVec M₀ y j ^ 2
        ≤ ∑ _ : Fin n, M₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (clampVec M₀ y j)]) (abs_clampBox_le hM₀ _)
      _ = (n : ℝ) * M₀ ^ 2 := by simp
  have hsq : Real.sqrt (∑ j : Fin n, clampVec M₀ y j ^ 2) ≤ Real.sqrt (n : ℝ) * M₀ :=
    (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hM₀])
  exact (mul_le_mul_of_nonneg_left hsq (norm_nonneg M)).trans_eq (by ring)

/-- Coordinatewise oscillation bound `∑ i, (fClamp - fClampInf i)^2 ≤ (2 * M₀ * ‖M‖)^2`. -/
theorem lpVecNorm_sub_inf_sq_sum_le {α M₀ : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hM₀ : 0 ≤ M₀)
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (∀ i : Fin n, 0 ≤ fClamp α M₀ M y - fClampInf α M₀ M i y) ∧
      ∑ i : Fin n, (fClamp α M₀ M y - fClampInf α M₀ M i y) ^ 2 ≤ (2 * M₀ * ‖M‖) ^ 2 := by
  have hα0 : 0 < α := zero_lt_one.trans hα1; have hc := holderConjugate_alphaConj hα1
  have hr2 : 2 < alphaConj α := two_lt_alphaConj hα1 hα2
  have hbdd (i : Fin n) :
      BddBelow (Set.range fun q : ℚ ↦ fClamp α M₀ M (Function.update y i (q : ℝ))) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact lpVecNorm_nonneg _ _⟩
  have hle (i : Fin n) : fClampInf α M₀ M i y ≤ fClamp α M₀ M y := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ fClamp α M₀ M (Function.update y i t)) (y i) :=
      (continuous_fClamp hα1 M).continuousAt.comp (continuousAt_pi.mpr fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp_rw [Function.update_self]; exact continuousAt_id
        · simp_rw [Function.update_of_ne hk]; exact continuousAt_const)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y i - δ < y i + δ by linarith)
    have hq_lt := hδ_lt (show dist (q : ℝ) (y i) < δ by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Function.update_eq_self, Real.dist_eq] at hq_lt
    exact lt_of_le_of_lt (ciInf_le (hbdd i) q)
      (by linarith [le_abs_self (fClamp α M₀ M (Function.update y i q) - fClamp α M₀ M y)])
  refine ⟨fun i ↦ sub_nonneg.mpr (hle i), ?_⟩
  set y' : Fin n → ℝ := clampVec M₀ y; set u : Fin n → ℝ := M *ᵥ y'
  set r : ℝ := alphaConj α; set s : ℝ := lpVecNorm r u
  rcases eq_or_lt_of_le (lpVecNorm_nonneg r u) with hs0 | hs_pos
  · have hz (i : Fin n) : fClamp α M₀ M y - fClampInf α M₀ M i y = 0 := by
      have : 0 ≤ fClampInf α M₀ M i y := le_ciInf fun _ ↦ lpVecNorm_nonneg _ _
      have : fClamp α M₀ M y = 0 := hs0.symm
      linarith [hle i]
    simp_rw [hz, zero_pow two_ne_zero, Finset.sum_const_zero]; positivity
  · have hr1 : 0 < r - 1 := by linarith
    have hsr_pos : 0 < s ^ (r - 1) := Real.rpow_pos_of_pos hs_pos _
    have hralpha : (r - 1) * α = r := by
      dsimp [r, alphaConj]; field_simp [(sub_pos.mpr hα1).ne']; ring
    have hsr : ∑ k : Fin n, |u k| ^ r = s ^ r := by
      dsimp [s, lpVecNorm]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
        one_div_mul_cancel (by linarith : r ≠ 0), Real.rpow_one]
    let w : Fin n → ℝ := fun k ↦ (if 0 ≤ u k then 1 else -1) * |u k| ^ (r - 1) / s ^ (r - 1)
    have hw_u : ∑ k : Fin n, w k * u k = s := by
      have hterm (k : Fin n) : w k * u k = |u k| ^ r / s ^ (r - 1) := by
        have hsgn : (if 0 ≤ u k then (1 : ℝ) else -1) * u k = |u k| := by
          by_cases h0 : 0 ≤ u k
          · simp [h0, abs_of_nonneg h0]
          · simp [h0, abs_of_neg (lt_of_not_ge h0)]
        rw [show w k * u k = (|u k| ^ (r - 1) * ((if 0 ≤ u k then 1 else -1) * u k)) /
            s ^ (r - 1) by dsimp [w]; ring, hsgn]
        rcases eq_or_ne (u k) 0 with hk0 | hk0
        · simp [hk0, Real.zero_rpow hr1.ne', Real.zero_rpow (by linarith : r ≠ 0)]
        · rw [← Real.rpow_add_one (abs_pos.mpr hk0).ne', sub_add_cancel]
      simp_rw [hterm, ← Finset.sum_div]; rw [hsr, div_eq_iff hsr_pos.ne']
      conv_lhs => rw [show r = 1 + (r - 1) by ring, Real.rpow_add hs_pos, Real.rpow_one]
    have hw_alpha : ∑ k : Fin n, |w k| ^ α = 1 := by
      have hterm (k : Fin n) : |w k| ^ α = |u k| ^ r / s ^ r := by
        have hwabs : |w k| = |u k| ^ (r - 1) / s ^ (r - 1) := by
          dsimp [w]; rw [abs_div, abs_mul, abs_of_pos hsr_pos,
            show |(if 0 ≤ u k then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, one_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        rw [hwabs, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsr_pos.le,
          ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hs_pos.le, hralpha]
      simp_rw [hterm, ← Finset.sum_div]; rw [hsr, div_self (Real.rpow_pos_of_pos hs_pos r).ne']
    have hw_l2 : ∑ k : Fin n, w k ^ 2 ≤ 1 := (Finset.sum_le_sum fun k _ ↦ by
      have hk_pow : |w k| ^ α ≤ 1 := hw_alpha ▸
        Finset.single_le_sum (f := fun j ↦ |w j| ^ α) (fun _ _ ↦ by positivity) (Finset.mem_univ k)
      have hk1 : |w k| ≤ 1 := by by_contra hlt; push Not at hlt; linarith [Real.one_lt_rpow hlt hα0]
      simpa [Real.rpow_two] using
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (w k)) hk1 hα0.le hα2.le
      ).trans_eq hw_alpha
    let g : Fin n → ℝ := Mᵀ *ᵥ w
    have hg_norm : ∑ i : Fin n, g i ^ 2 ≤ ‖M‖ ^ 2 := by
      have hnorm_T : ‖Mᵀ‖ = ‖M‖ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial M, Matrix.l2_opNorm_conjTranspose]
      have h1 := (l2_opNorm_mulVec_le Mᵀ w).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hw_l2) (norm_nonneg Mᵀ))
      rw [hnorm_T, mul_one] at h1
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h3
    have hdiff_le (i : Fin n) (q : ℚ) :
        s - fClamp α M₀ M (Function.update y i (q : ℝ)) ≤ |g i| * (2 * M₀) := by
      set z : Fin n → ℝ := clampVec M₀ (Function.update y i (q : ℝ))
      have hhol : ∑ k : Fin n, w k * (M *ᵥ z) k ≤ fClamp α M₀ M (Function.update y i (q : ℝ)) := by
        have h := Real.inner_le_Lp_mul_Lq Finset.univ w (M *ᵥ z) hc
        rw [hw_alpha, Real.one_rpow, one_mul] at h; exact h
      have hsub : ∑ k : Fin n, w k * u k - ∑ k : Fin n, w k * (M *ᵥ z) k =
          g i * (y' i - clampBox M₀ q) := by
        have hrow (k : Fin n) : u k - (M *ᵥ z) k = M k i * (y' i - clampBox M₀ q) := by
          dsimp [u]; simp_rw [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by
            simp [z, y', clampVec,
              Function.update_of_ne hji]) (fun h ↦ absurd (Finset.mem_univ i) h)]
          simp [z, y', clampVec]
        rw [← Finset.sum_sub_distrib]
        calc ∑ k : Fin n, (w k * u k - w k * (M *ᵥ z) k)
            = ∑ k : Fin n, (Mᵀ i k * w k) * (y' i - clampBox M₀ q) := Finset.sum_congr rfl
              fun k _ ↦ by rw [← mul_sub, hrow k, Matrix.transpose_apply]; ring
          _ = g i * (y' i - clampBox M₀ q) := by
              rw [← Finset.sum_mul]; dsimp [g, Matrix.mulVec, dotProduct]
      have hbd : |y' i - clampBox M₀ q| ≤ 2 * M₀ := by
        have h1 : |y' i| ≤ M₀ := abs_clampBox_le hM₀ (y i)
        have h2 : |clampBox M₀ (q : ℝ)| ≤ M₀ := abs_clampBox_le hM₀ (q : ℝ)
        linarith [abs_sub (y' i) (clampBox M₀ q)]
      calc s - fClamp α M₀ M (Function.update y i (q : ℝ))
          ≤ ∑ k : Fin n, w k * u k - ∑ k : Fin n, w k * (M *ᵥ z) k := by linarith
        _ = g i * (y' i - clampBox M₀ q) := hsub
        _ ≤ |g i| * (2 * M₀) := (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _))
    have hinf_le (i : Fin n) : fClamp α M₀ M y - fClampInf α M₀ M i y ≤ |g i| * (2 * M₀) := by
      have : fClamp α M₀ M y - |g i| * (2 * M₀) ≤ fClampInf α M₀ M i y :=
        le_ciInf fun q ↦ by change s - |g i| * (2 * M₀) ≤ _; linarith [hdiff_le i q]
      linarith
    calc ∑ i : Fin n, (fClamp α M₀ M y - fClampInf α M₀ M i y) ^ 2
        ≤ ∑ i : Fin n, (|g i| * (2 * M₀)) ^ 2 := Finset.sum_le_sum fun i _ ↦
          sq_le_sq' (by linarith [hle i, mul_nonneg (abs_nonneg (g i)) hM₀]) (hinf_le i)
      _ = (2 * M₀) ^ 2 * ∑ i : Fin n, g i ^ 2 := by
          simp_rw [mul_pow, sq_abs, ← Finset.sum_mul]; rw [mul_comm]
      _ ≤ (2 * M₀) ^ 2 * ‖M‖ ^ 2 := mul_le_mul_of_nonneg_left hg_norm (by positivity)
      _ = (2 * M₀ * ‖M‖) ^ 2 := by ring

end HerbstConvexConc

end Papers.arxiv_2509_03439
