module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.FellerReduction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Feller's Singular Zero-Data Solution `\eqref{sol}`

Formalization of Feller's exact zero-data solution
$u(t, y) = t^{c/a - 2} \exp(-y / (a t)) = t^{-\nu - 1} \exp(-y / (2 t))$ (`\eqref{sol}`) for the
zero-drift Feller divergence equation $u_t = (2 y u)_{yy} - (c u)_y$ ($b = 0$), its zero initial
limit for $y > 0$, its exact half-line integral
$\int_0^y u(t, z)\,dz = 2 t^{-\nu} (1 - e^{-y/(2t)})$,
and its $t \to 0^+$ limit across the subcritical ($\alpha < 1$) and supercritical ($\alpha > 1$)
regimes from Section 3 of Ekaterina A. Ladykova and Olga S. Rozanova,
*On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- `Papers.arxiv_2501_18721.fellerSingularSol`,
  `Papers.arxiv_2501_18721.fellerSingularSol_of_nonpos`,
  `Papers.arxiv_2501_18721.fellerSingularSol_of_pos`: Feller's exact solution
  $u(t, y) = t^{-\nu - 1} \exp(-y / (2 t))$ extended by $0$ for $t \le 0$.
- `Papers.arxiv_2501_18721.fellerSingularSol_solvesFellerEqOn`: verification that
  `fellerSingularSol α` solves Feller's divergence equation `\eqref{FellerEq}` with $a = 2$,
  $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$ on $(0, \infty) \times (0, \infty)$.
- `Papers.arxiv_2501_18721.tendsto_fellerSingularSol_nhdsGT_zero`: zero initial limit
  $u(t, y) \to 0$ as $t \to 0^+$ for every fixed $y > 0$.
- `Papers.arxiv_2501_18721.integral_fellerSingularSol_Ioc`,
  `Papers.arxiv_2501_18721.tendsto_integral_fellerSingularSol_nhdsGT_zero_of_lt_one`,
  `Papers.arxiv_2501_18721.tendsto_integral_fellerSingularSol_nhdsGT_zero_of_one_lt`: exact
  spatial integral $2 t^{-\nu}(1 - e^{-y/(2t)})$ and its $t \to 0^+$ limits ($0$ for $\alpha < 1$,
  $+\infty$ for $\alpha > 1$).

## Source correspondence

- **Feller's singular zero-data solution (`\eqref{sol}`)** (Section 3,
  `main.tex` lines 285--293):
  `Papers.arxiv_2501_18721.fellerSingularSol`,
  `Papers.arxiv_2501_18721.fellerSingularSol_solvesFellerEqOn`,
  `Papers.arxiv_2501_18721.tendsto_fellerSingularSol_nhdsGT_zero`,
  `Papers.arxiv_2501_18721.integral_fellerSingularSol_Ioc`,
  `Papers.arxiv_2501_18721.tendsto_integral_fellerSingularSol_nhdsGT_zero_of_lt_one`,
  `Papers.arxiv_2501_18721.tendsto_integral_fellerSingularSol_nhdsGT_zero_of_one_lt`.

## Formalization Notes

- **Section 3, lines 287--293 of `arXiv:2501.18721v1` (Regime for $t \to 0^+$ mass blow-up)**:
  For $u(t, y) = t^{c_{\mathrm{back}}/a - 2}\exp(-y/(at)) = t^{-\nu - 1}\exp(-y/(2t))$, lines
  291--292 state that if $c < a$ ($\alpha < 1$), then $\int_0^y u(t, z)\,dz$ diverges as
  $t \to 0$. In fact, $c_{\mathrm{back}} < a = 2 \iff \alpha > 1$ (whereas
  $c_{\mathrm{fwd}} < a \iff \alpha < 1$), and $\int_0^y u(t, z)\,dz = 2 t^{-\nu}(1 - e^{-y/(2t)})$
  converges to $0$ as $t \to 0^+$ for $\alpha < 1$ ($\nu < 0$, e.g. $\alpha = 1/2$) while diverging
  to $+\infty$ as $t \to 0^+$ for $\alpha > 1$ ($\nu > 0$, where $c_{\mathrm{back}} < a$).
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set

/-! ### 1. Feller's Singular Zero-Data Solution `\eqref{sol}` and Source Erratum 3b -/

/-- Feller's exact solution
$u(t, y) = t^{c/a - 2} \exp(-y / (a t)) = t^{-\nu - 1} \exp(-y / (2 t))$
of \eqref{FellerEq} with $a = 2$, $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$ (extended by $0$
for $t \le 0$). -/
noncomputable def fellerSingularSol (α t y : ℝ) : ℝ :=
  if t ≤ 0 then 0 else t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t))

/-- Unfolding formula for `fellerSingularSol`. -/
theorem fellerSingularSol_def (α t y : ℝ) :
    fellerSingularSol α t y =
      if t ≤ 0 then 0 else t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t)) := by rfl

@[simp, grind =]
theorem fellerSingularSol_apply (α t y : ℝ) :
    fellerSingularSol α t y =
      if t ≤ 0 then 0 else t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t)) := by rfl

/-- Evaluation of `fellerSingularSol` for $t \le 0$. -/
theorem fellerSingularSol_of_nonpos (α : ℝ) {t : ℝ} (ht : t ≤ 0) (y : ℝ) :
    fellerSingularSol α t y = 0 := by simp [ht]

/-- Evaluation of `fellerSingularSol` for $t > 0$. -/
theorem fellerSingularSol_of_pos (α : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    fellerSingularSol α t y = t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t)) := by
  simp [not_le.mpr ht]

private lemma hasDerivAt_fellerSingularSol_time {α t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s ↦ fellerSingularSol α s y)
      (((-fellerNu α - 1) * t ^ (-fellerNu α - 2) +
        t ^ (-fellerNu α - 1) * (y / (2 * t ^ 2))) * Real.exp (-y / (2 * t))) t := by
  have hev : (fun s ↦ fellerSingularSol α s y) =ᶠ[𝓝 t]
      fun s ↦ s ^ (-fellerNu α - 1) * Real.exp (-y / (2 * s)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using fellerSingularSol_of_pos α hs y
  have hp := Real.hasDerivAt_rpow_const (p := -fellerNu α - 1) (Or.inl ht.ne')
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-y / (2 * s)))
      (Real.exp (-y / (2 * t)) * (y / (2 * t ^ 2))) t := by
    have hinv : HasDerivAt (fun s : ℝ ↦ -y / (2 * s)) (y / (2 * t ^ 2)) t := by
      refine (((hasDerivAt_id' t).const_mul (2 : ℝ)).inv (by positivity)
        |>.const_mul (-y)).congr_deriv ?_
      have ht_ne : t ≠ 0 := ht.ne'; field_simp [ht_ne]
    exact hinv.exp
  refine ((hp.mul hexp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [show -fellerNu α - 1 - 1 = -fellerNu α - 2 by ring]; ring

private lemma hasDerivAt_fellerSingularSol_space (α : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fellerSingularSol α t)
      (-(1 / (2 * t)) * t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t))) y := by
  rw [show fellerSingularSol α t = fun z ↦ t ^ (-fellerNu α - 1) * Real.exp (-z / (2 * t)) from
    funext fun z ↦ fellerSingularSol_of_pos α ht z]
  have hlin : HasDerivAt (fun z : ℝ ↦ -z / (2 * t)) (-(1 / (2 * t))) y :=
    ((hasDerivAt_id' y).neg.div_const (2 * t)).congr_deriv (by ring)
  exact (hlin.exp.const_mul (t ^ (-fellerNu α - 1))).congr_deriv (by ring)

private lemma hasDerivAt_deriv_fellerSingularSol_space (α : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (deriv (fellerSingularSol α t))
      ((1 / (4 * t ^ 2)) * t ^ (-fellerNu α - 1) * Real.exp (-y / (2 * t))) y := by
  rw [show deriv (fellerSingularSol α t) =
      fun z ↦ -(1 / (2 * t)) * t ^ (-fellerNu α - 1) * Real.exp (-z / (2 * t)) from
    funext fun z ↦ (hasDerivAt_fellerSingularSol_space α ht z).deriv]
  have hlin : HasDerivAt (fun z : ℝ ↦ -z / (2 * t)) (-(1 / (2 * t))) y :=
    ((hasDerivAt_id' y).neg.div_const (2 * t)).congr_deriv (by ring)
  refine (hlin.exp.const_mul (-(1 / (2 * t)) * t ^ (-fellerNu α - 1))).congr_deriv ?_
  have ht_ne : t ≠ 0 := ht.ne'; field_simp [ht_ne]; ring

/-- For $\alpha \ne 1$, `fellerSingularSol α` is a classical solution of Feller's divergence
equation \eqref{FellerEq} with $a = 2$, $b = 0$, and $c = c_{\mathrm{back}}(\alpha)$ on
$(0, \infty) \times (0, \infty)$. -/
theorem fellerSingularSol_solvesFellerEqOn {α : ℝ} (hα : α ≠ 1) :
    SolvesFellerEqOn 2 0 (fellerBackwardC α) (Set.Ioi 0) (fellerSingularSol α) := by
  rw [solvesFellerEqOn_zero_drift_iff_expanded]
  intro t (ht : 0 < t) y _
  have hdt := hasDerivAt_fellerSingularSol_time (α := α) ht y
  have hdy := hasDerivAt_fellerSingularSol_space α ht y
  have hd2y := hasDerivAt_deriv_fellerSingularSol_space α ht y
  refine ⟨hdt.differentiableAt, hdy.differentiableAt, hd2y.differentiableAt, ?_⟩
  rw [hdt.deriv, hdy.deriv, hd2y.deriv, fellerBackwardC_eq_two_mul hα]
  have hpow : t ^ (-fellerNu α - 1) = t * t ^ (-fellerNu α - 2) := by
    nth_rw 2 [← Real.rpow_one t]
    rw [← Real.rpow_add ht]; congr 1; ring
  rw [hpow]
  have ht_ne : t ≠ 0 := ht.ne'; field_simp [ht_ne]; ring

/-- For every $\alpha \in \mathbb{R}$ and every fixed $y > 0$, `fellerSingularSol α t y → 0` as
$t \to 0^+$, verifying the zero initial condition away from $y = 0$ in \eqref{sol}. -/
theorem tendsto_fellerSingularSol_nhdsGT_zero (α : ℝ) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t ↦ fellerSingularSol α t y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (fellerNu α + 1)
  have hs_lim : Tendsto (fun t : ℝ ↦ y / (2 * t)) (𝓝[>] 0) atTop := by
    rw [show (fun t : ℝ ↦ y / (2 * t)) = fun t : ℝ ↦ (y / 2) * t⁻¹ from funext fun _ ↦ by ring]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hy)
  have hdom_t : Tendsto (fun t : ℝ ↦ (y / 2) ^ (-fellerNu α - 1) *
      ((y / (2 * t)) ^ n * Real.exp (-(y / (2 * t))))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hs_lim).const_mul
      ((y / 2) ^ (-fellerNu α - 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_t ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [fellerSingularSol_of_pos α ht y]; positivity
  · filter_upwards [hs_lim.eventually_ge_atTop 1, self_mem_nhdsWithin] with t hs1 (ht : 0 < t)
    rw [fellerSingularSol_of_pos α ht y]
    have hsplit : t ^ (-fellerNu α - 1) =
        (y / 2) ^ (-fellerNu α - 1) * (y / (2 * t)) ^ (fellerNu α + 1) := by
      have hr : t = (y / 2) * (y / (2 * t))⁻¹ := by
        have hy_ne : y ≠ 0 := hy.ne'; have ht_ne : t ≠ 0 := ht.ne'; field_simp [hy_ne, ht_ne]
      conv_lhs => rw [hr]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), show -(-fellerNu α - 1) = fellerNu α + 1 by ring]
    rw [hsplit, mul_assoc, show -y / (2 * t) = -(y / (2 * t)) by ring]
    gcongr
    calc
      (y / (2 * t)) ^ (fellerNu α + 1) ≤ (y / (2 * t)) ^ (n : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs1 hn
      _ = (y / (2 * t)) ^ n := Real.rpow_natCast _ n

/-- Exact spatial integral of `fellerSingularSol α t` over $(0, y]$ for $t > 0$:
$\int_0^y t^{-\nu - 1} e^{-z / (2t)}\,dz = 2 t^{-\nu} (1 - e^{-y / (2t)})$. -/
theorem integral_fellerSingularSol_Ioc (α : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ∫ z in (0 : ℝ)..y, fellerSingularSol α t z =
      2 * t ^ (-fellerNu α) * (1 - Real.exp (-y / (2 * t))) := by
  let F : ℝ → ℝ := fun z ↦ -2 * t ^ (-fellerNu α) * Real.exp (-z / (2 * t))
  have hderiv : ∀ z ∈ uIcc (0 : ℝ) y, HasDerivAt F (fellerSingularSol α t z) z := by
    intro z _
    have hlin : HasDerivAt (fun u : ℝ ↦ -u / (2 * t)) (-(1 / (2 * t))) z :=
      ((hasDerivAt_id' z).neg.div_const (2 * t)).congr_deriv (by ring)
    refine (hlin.exp.const_mul (-2 * t ^ (-fellerNu α))).congr_deriv ?_
    rw [fellerSingularSol_of_pos α ht z, Real.rpow_sub_one ht.ne' (-fellerNu α)]
    have ht_ne : t ≠ 0 := ht.ne'; field_simp [ht_ne]
  have hint : IntervalIntegrable (fellerSingularSol α t) MeasureTheory.volume 0 y := by
    have hcont : Continuous (fellerSingularSol α t) := by
      rw [show fellerSingularSol α t = fun z ↦ t ^ (-fellerNu α - 1) * Real.exp (-z / (2 * t)) from
        funext fun z ↦ fellerSingularSol_of_pos α ht z]
      fun_prop
    exact hcont.intervalIntegrable 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring

private lemma tendsto_one_sub_exp_neg_div_two_mul_nhdsGT_zero {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℝ ↦ 1 - Real.exp (-y / (2 * t))) (𝓝[>] 0) (𝓝 1) := by
  have hs_lim : Tendsto (fun t : ℝ ↦ y / (2 * t)) (𝓝[>] 0) atTop := by
    rw [show (fun t : ℝ ↦ y / (2 * t)) = fun t : ℝ ↦ (y / 2) * t⁻¹ from funext fun _ ↦ by ring]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (half_pos hy)
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-y / (2 * t))) (𝓝[>] 0) (𝓝 0) := by
    rw [show (fun t : ℝ ↦ Real.exp (-y / (2 * t))) = fun t : ℝ ↦ Real.exp (-(y / (2 * t))) from
      funext fun _ ↦ by ring_nf]
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs_lim)
  simpa using tendsto_const_nhds.sub h1

/-- **Source Erratum 3b (subcritical regime $\alpha < 1$)**: For $\alpha < 1$ ($\nu < 0$,
corresponding to $c_{\mathrm{fwd}}(\alpha) < a = 2$ and $c_{\mathrm{back}}(\alpha) > a = 2$), the
integral $\int_0^y u(t, z)\,dz$ of `fellerSingularSol` converges to $0$ (and does not diverge) as
$t \to 0^+$ for every $y > 0$. -/
theorem tendsto_integral_fellerSingularSol_nhdsGT_zero_of_lt_one {α : ℝ} (hα : α < 1) {y : ℝ}
    (hy : 0 < y) :
    Tendsto (fun t ↦ ∫ z in (0 : ℝ)..y, fellerSingularSol α t z) (𝓝[>] 0) (𝓝 0) := by
  have hν_pos : 0 < -fellerNu α := neg_pos.mpr (fellerNu_neg hα)
  have ht_pow : Tendsto (fun t : ℝ ↦ t ^ (-fellerNu α)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ t ^ (-fellerNu α)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hν_pos.le
    have h0 : (0 : ℝ) ^ (-fellerNu α) = 0 := Real.zero_rpow hν_pos.ne'
    have hlim : Tendsto (fun t : ℝ ↦ t ^ (-fellerNu α)) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ (-fellerNu α))) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at hlim
  have hprod := ((tendsto_const_nhds (x := (2 : ℝ))).mul ht_pow).mul
    (tendsto_one_sub_exp_neg_div_two_mul_nhdsGT_zero hy)
  rw [mul_zero, mul_one] at hprod
  exact hprod.congr' (eventually_nhdsWithin_of_forall fun _ ht ↦
    (integral_fellerSingularSol_Ioc α ht y).symm)

/-- **Source Erratum 3b (supercritical regime $\alpha > 1$)**: For $\alpha > 1$ ($\nu > 0$, where
$c_{\mathrm{back}}(\alpha) < a = 2$), the integral $\int_0^y u(t, z)\,dz$ of `fellerSingularSol`
diverges to $+\infty$ as $t \to 0^+$ for every $y > 0$, exhibiting a non-integrable singularity at
$t = 0$. -/
theorem tendsto_integral_fellerSingularSol_nhdsGT_zero_of_one_lt {α : ℝ} (hα : 1 < α) {y : ℝ}
    (hy : 0 < y) :
    Tendsto (fun t ↦ ∫ z in (0 : ℝ)..y, fellerSingularSol α t z) (𝓝[>] 0) atTop := by
  have hν_pos : 0 < fellerNu α := fellerNu_pos hα
  have ht_pow : Tendsto (fun t : ℝ ↦ 2 * t ^ (-fellerNu α)) (𝓝[>] 0) atTop := by
    have h1 : (fun t : ℝ ↦ t ^ (-fellerNu α)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (t⁻¹) ^ (fellerNu α) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    exact (((tendsto_rpow_atTop hν_pos).comp tendsto_inv_nhdsGT_zero).congr'
      h1.symm).const_mul_atTop zero_lt_two
  exact (ht_pow.atTop_mul_pos zero_lt_one
    (tendsto_one_sub_exp_neg_div_two_mul_nhdsGT_zero hy)).congr'
    (eventually_nhdsWithin_of_forall fun _ ht ↦ (integral_fellerSingularSol_Ioc α ht y).symm)

end Papers.arxiv_2501_18721
