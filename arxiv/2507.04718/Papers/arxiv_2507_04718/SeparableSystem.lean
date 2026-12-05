module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Akbarian, "Beyond the stability",
   arXiv:2507.04718, https://arxiv.org/abs/2507.04718v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2507_04718.OvershootStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Overshoot Stability Analysis of Separable Nonautonomous Systems

Formalizes the separable nonautonomous benchmark system (`report.tex`, lines 190–235, equations
`(equ.17)`–`(equ.21)`) of Majid Akbarian, *Beyond the stability*, `arXiv:2507.04718v1` (2025),
under standard Lean axioms.

For the coordinate-decoupled system
$$\dot{x}_i = \frac{\beta(t)\, x_i}{1 + h(x_i)}, \qquad i = 1, \dots, n,$$
with continuous positive integrable rate $\beta : [0, \infty) \to (0, \infty)$ ($M_1 =
\int_0^\infty \beta(\tau)\, d\tau < \infty$) and locally Lipschitz nonnegative denominator term
$h : \mathbb{R} \to [0, \infty)$, every nonzero state has strictly positive orbital derivative
$\dot{V}(t, x) > 0$ for the quadratic candidate $V(x) = \frac{1}{2}\|x\|^2$. Consequently, $V$
cannot certify uniform stability via classical negative-semidefinite Lyapunov arguments, yet
applying `isNonautUniformlyStable_of_overshoot` with $W^*(t, x) = \dot{V}(t, x)$ establishes
uniform stability on bounded balls `ball 0 R` and on `univ`.

## Main declarations

- `Papers.arxiv_2507_04718.separableField`, `separableLyapunov`, `separableOvershoot`:
  vector field, quadratic Lyapunov candidate, and overshoot rate on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2507_04718.coord_eq_mul_exp_separableField`,
  `log_abs_coord_sub_eq_integral_separableField`, and `abs_coord_le_mul_exp_separableField`:
  exact integrating-factor separation identity and coordinate Grönwall-type bound `(equ.18)`.
- `Papers.arxiv_2507_04718.norm_sq_le_separableField` and
  `exists_isNonautGlobalSol_separableField`: Euclidean norm-squared bound `(equ.19)` and global
  forward solution existence on `univ`.
- `Papers.arxiv_2507_04718.lyapunovDeriv_separableLyapunov`,
  `lyapunovDeriv_separableLyapunov_zero`, and `lyapunovDeriv_separableLyapunov_pos`:
  exact orbital derivative formula, vanishing at the origin, and strict positivity off the origin
  `(equ.20)`.
- `Papers.arxiv_2507_04718.integral_max_separableOvershoot_le`,
  `integrableOn_and_integral_max_separableOvershoot_Ici_le`, and
  `lyapunovDeriv_sub_max_separableOvershoot`: finite-horizon and improper-integral overshoot bounds
  `(equ.21)` and exact dissipation cancellation.
- `Papers.arxiv_2507_04718.isNonautUniformlyStable_separableField_ball`,
  `isNonautUniformlyStable_separableField`, and `ContDiff ℝ 1` specializations: uniform stability
  via `isNonautUniformlyStable_of_overshoot`.
- `Papers.arxiv_2507_04718.isNonautUniformlyStable_separableField_exp_abs_fin2`: concrete
  planar instantiation with $\beta(t) = e^{-t}$ and non-smooth $h(u) = |u|$.

## Source correspondence

- System `(equ.17)` (`report.tex:191-195`): `separableField`,
  `isPiecewiseContinuousInTime_separableField`, `isLocallyLipschitzInState_separableField`,
  `exists_isNonautGlobalSol_separableField`.
- Separation derivation `(equ.18)` (`report.tex:197-206`): `coord_eq_mul_exp_separableField`,
  `log_abs_coord_sub_eq_integral_separableField`, `abs_coord_le_mul_exp_integral_separableField`,
  `abs_coord_le_mul_exp_separableField`.
- Norm-squared bound `(equ.19)` (`report.tex:208-210`): `norm_sq_le_separableField`.
- Quadratic Lyapunov derivative `(equ.20)` (`report.tex:212-220`): `separableLyapunov`,
  `separableOvershoot`, `lyapunovDeriv_separableLyapunov`, `lyapunovDeriv_separableLyapunov_pos`.
- Overshoot integral estimate `(equ.21)` and uniform stability (`report.tex:221-235`):
  `integral_max_separableOvershoot_le`,
  `integrableOn_and_integral_max_separableOvershoot_Ici_le`,
  `lyapunovDeriv_sub_max_separableOvershoot`,
  `isNonautUniformlyStable_separableField_ball`, `isNonautUniformlyStable_separableField`.

## Formalization Notes

- **Formalization note on `(equ.18)` and `(equ.20)` at $x = 0$**: In `(equ.18)`
  (`report.tex:199`), dividing by $x_i$ requires $x_i(t_0) \neq 0$;
  `coord_eq_mul_exp_separableField` proves the
  division-free integrating-factor identity $x_i(t) = x_i(t_0) \exp(\int_{t_0}^t \beta(\tau)/(1 +
  h(x_i(\tau)))\, d\tau)$ valid for all $x_0 \in \mathbb{R}^n$, from which both the logarithmic
  formula for $x_i(t_0) \neq 0$ and the bound $|x_i(t)| \le |x_i(t_0)| e^{M_1}$ follow. In
  `(equ.20)` (`report.tex:214`), $\dot{V}(x) > 0$ holds strictly for $x \neq 0$, whereas
  $\dot{V}(0) = 0$ (`lyapunovDeriv_separableLyapunov_zero`).
-/

public section

namespace Papers.arxiv_2507_04718

open ODE Filter Function MeasureTheory Metric Set
open scoped ContDiff NNReal Topology

/-! ### 1. Separable Vector Field, Quadratic Candidate & Overshoot Function -/

/-- Coordinate-separable nonautonomous vector field
$f_i(t, x) = \beta(t)\, x_i / (1 + h(x_i))$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def separableField (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ β t * x i / (1 + h (x i))

theorem separableField_def (n : ℕ) (β h : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    separableField n β h t x = WithLp.toLp 2 fun i ↦ β t * x i / (1 + h (x i)) := by rfl

@[simp, grind =]
theorem separableField_apply (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    separableField n β h t x i = β t * x i / (1 + h (x i)) := by rfl

@[simp]
theorem separableField_zero (n : ℕ) (β h : ℝ → ℝ) (t : ℝ) :
    separableField n β h t 0 = 0 := by
  ext i
  simp

/-- Quadratic Lyapunov candidate $V(x) = \frac{1}{2}\|x\|^2$ for the separable system on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def separableLyapunov (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem separableLyapunov_def (n : ℕ) :
    separableLyapunov n = fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

@[simp, grind =]
theorem separableLyapunov_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    separableLyapunov n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- The quadratic Lyapunov candidate `separableLyapunov n` vanishes at the origin. -/
theorem separableLyapunov_zero (n : ℕ) : separableLyapunov n 0 = 0 := by simp

/-- Positive overshoot function $W^*(t, x) = \sum_{i=1}^n \beta(t)\, x_i^2 / (1 + h(x_i))$
associated with `separableField` and `separableLyapunov`. -/
noncomputable def separableOvershoot (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, β t * (x i) ^ 2 / (1 + h (x i))

theorem separableOvershoot_def (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableOvershoot n β h t x = ∑ i : Fin n, β t * (x i) ^ 2 / (1 + h (x i)) := by rfl

@[simp, grind =]
theorem separableOvershoot_apply (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    separableOvershoot n β h t x = ∑ i : Fin n, β t * (x i) ^ 2 / (1 + h (x i)) := by rfl

/-- The separable overshoot function `separableOvershoot n β h` vanishes at the origin. -/
theorem separableOvershoot_zero (n : ℕ) (β h : ℝ → ℝ) (t : ℝ) :
    separableOvershoot n β h t 0 = 0 := by simp

/-! ### 2. Joint Continuity & Local Lipschitz Regularity -/

private lemma one_add_nonneg_pos {h : ℝ → ℝ} (hh_nonneg : ∀ u, 0 ≤ h u) (u : ℝ) :
    0 < 1 + h u := by
  linarith [hh_nonneg u]

private lemma one_le_one_add_of_nonneg {h : ℝ → ℝ} (hh_nonneg : ∀ u, 0 ≤ h u) (u : ℝ) :
    1 ≤ 1 + h u := by
  linarith [hh_nonneg u]

/-- Joint continuity of `separableField n β h` on `[0, ∞) × D` when $\beta$ is continuous on
$[0, \infty)$ and $h$ is continuous and nonnegative on $\mathbb{R}$. -/
theorem continuousOn_uncurry_separableField (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    ContinuousOn (Function.uncurry (separableField n β h)) (Ici 0 ×ˢ D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  have hβ' : Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦ β p.1.1 :=
    hβ_cont.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2.1
  have hxi : Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦ p.1.2 i :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
      (continuous_snd.comp continuous_subtype_val)
  have hden : Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦ 1 + h (p.1.2 i) :=
    continuous_const.add (hh_cont.comp hxi)
  exact (hβ'.mul hxi).div hden fun p ↦ (one_add_nonneg_pos hh_nonneg _).ne'

/-- Piecewise-in-time continuity of `separableField n β h` on any domain $D$. -/
theorem isPiecewiseContinuousInTime_separableField (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsPiecewiseContinuousInTime (separableField n β h) D :=
  IsPiecewiseContinuousInTime.of_continuousOn
    (continuousOn_uncurry_separableField n hβ_cont hh_cont hh_nonneg)

/-- Joint continuity of `separableOvershoot n β h` on `[0, ∞) × D`. -/
theorem continuousOn_uncurry_separableOvershoot (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    ContinuousOn (Function.uncurry (separableOvershoot n β h)) (Ici 0 ×ˢ D) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hterm : ∀ i : Fin n, Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦
      β p.1.1 * (p.1.2 i) ^ 2 / (1 + h (p.1.2 i)) := fun i ↦ by
    have hβ' : Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦ β p.1.1 :=
      hβ_cont.comp_continuous (continuous_fst.comp continuous_subtype_val) fun p ↦ p.2.1
    have hxi : Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦ p.1.2 i :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp
        (continuous_snd.comp continuous_subtype_val)
    exact (hβ'.mul (hxi.pow 2)).div (continuous_const.add (hh_cont.comp hxi))
      fun _ ↦ (one_add_nonneg_pos hh_nonneg _).ne'
  change Continuous fun p : ↑(Ici (0 : ℝ) ×ˢ D) ↦
    ∑ i ∈ (Finset.univ : Finset (Fin n)), β p.1.1 * (p.1.2 i) ^ 2 / (1 + h (p.1.2 i))
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    fun_prop

private lemma abs_div_one_add_sub_le {h : ℝ → ℝ} (hh_nonneg : ∀ u, 0 ≤ h u)
    {R L u v : ℝ} (hu : |u| ≤ R) (hh_uv : |h u - h v| ≤ L * |u - v|) :
    |u / (1 + h u) - v / (1 + h v)| ≤ (1 + R * L) * |u - v| := by
  have hdu : 1 ≤ 1 + h u := one_le_one_add_of_nonneg hh_nonneg u
  have hdv : 1 ≤ 1 + h v := one_le_one_add_of_nonneg hh_nonneg v
  have hdu_pos : 0 < 1 + h u := zero_lt_one.trans_le hdu
  have hdv_pos : 0 < 1 + h v := zero_lt_one.trans_le hdv
  have hsplit : u / (1 + h u) - v / (1 + h v) =
      (u - v) / (1 + h v) + u * (h v - h u) / ((1 + h u) * (1 + h v)) := by
    field_simp [hdu_pos.ne', hdv_pos.ne']
    ring
  have h1 : |(u - v) / (1 + h v)| ≤ |u - v| := by
    rw [abs_div, abs_of_pos hdv_pos]
    exact div_le_self (abs_nonneg _) hdv
  have hprod_ge : 1 ≤ (1 + h u) * (1 + h v) := by nlinarith
  have h2 : |u * (h v - h u) / ((1 + h u) * (1 + h v))| ≤ R * L * |u - v| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hdu_pos hdv_pos), abs_sub_comm]
    refine (div_le_self (by positivity) hprod_ge).trans ?_
    have hR : 0 ≤ R := (abs_nonneg u).trans hu
    calc |u| * |h u - h v|
      _ ≤ R * (L * |u - v|) := mul_le_mul hu hh_uv (abs_nonneg _) hR
      _ = R * L * |u - v| := by ring
  rw [hsplit]
  calc |(u - v) / (1 + h v) + u * (h v - h u) / ((1 + h u) * (1 + h v))|
    _ ≤ |(u - v) / (1 + h v)| + |u * (h v - h u) / ((1 + h u) * (1 + h v))| := abs_add_le _ _
    _ ≤ |u - v| + R * L * |u - v| := add_le_add h1 h2
    _ = (1 + R * L) * |u - v| := by ring

/-- Local Lipschitz regularity in state of `separableField n β h` on any domain $D$ when $\beta$
is continuous on $[0, \infty)$ and $h$ is locally Lipschitz and nonnegative on $\mathbb{R}$. -/
theorem isLocallyLipschitzInState_separableField (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_lip : LocallyLipschitz h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsLocallyLipschitzInState (separableField n β h) D := by
  refine IsLocallyLipschitzInState.mono ?_ (subset_univ D)
  rw [isLocallyLipschitzInState_iff]
  intro b hb x _
  obtain ⟨B_raw, hB_raw⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hβ_cont.mono fun _ ht ↦ ht.1)
  let B : ℝ := max B_raw 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hloc : ∀ i : Fin n, ∃ ri > 0, ∃ Li : ℝ≥0, LipschitzOnWith Li h (ball (x i) ri) := by
    intro i
    obtain ⟨Li, s, hs, hLi⟩ := hh_lip (x i)
    obtain ⟨ri, hri, hsub⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨ri, hri, Li, hLi.mono hsub⟩
  choose ri hri Li hLi using hloc
  let U : Finset (Fin n) := Finset.univ
  let r : ℝ := U.fold min 1 ri
  have hr_pos : 0 < r := by
    dsimp only [r]
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i S _ ih =>
      rw [Finset.fold_insert_idem]
      exact lt_min (hri i) ih
  have hr_le_one : r ≤ 1 := (Finset.fold_min_le (s := U) (b := (1 : ℝ)) (f := ri) 1).mpr
    (Or.inl le_rfl)
  have hr_le : ∀ i : Fin n, r ≤ ri i := fun i ↦
    (Finset.fold_min_le (s := U) (b := (1 : ℝ)) (f := ri) (ri i)).mpr
      (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  let L : ℝ≥0 := U.sup Li
  let R : ℝ := ‖x‖ + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let K_real : ℝ := B * (1 + R * (L : ℝ))
  have hK_nonneg : 0 ≤ K_real := by positivity
  let K : ℝ≥0 := ⟨K_real, hK_nonneg⟩
  refine ⟨r, hr_pos, K, fun t ht ↦ ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  have hβt : |β t| ≤ B := (Real.norm_eq_abs _ ▸ hB_raw t ht).trans (le_max_left _ _)
  have hcoord_le : ∀ w : EuclideanSpace ℝ (Fin n), ∀ i : Fin n, |w i| ≤ ‖w‖ :=
    fun w i ↦ Real.norm_eq_abs (w i) ▸ PiLp.norm_apply_le w i
  have hy_ball : ∀ i : Fin n, y i ∈ ball (x i) (ri i) := fun i ↦ by
    rw [mem_ball, Real.dist_eq]
    exact (hcoord_le (y - x) i).trans_lt ((mem_ball.mp hy.1).trans_le (hr_le i))
  have hz_ball : ∀ i : Fin n, z i ∈ ball (x i) (ri i) := fun i ↦ by
    rw [mem_ball, Real.dist_eq]
    exact (hcoord_le (z - x) i).trans_lt ((mem_ball.mp hz.1).trans_le (hr_le i))
  have hy_R : ∀ i : Fin n, |y i| ≤ R := fun i ↦ by
    have h1 : |y i - x i| < 1 :=
      (hcoord_le (y - x) i).trans_lt ((mem_ball.mp hy.1).trans_le hr_le_one)
    have h2 : |x i| ≤ ‖x‖ := hcoord_le x i
    dsimp only [R]
    linarith [abs_sub_abs_le_abs_sub (y i) (x i)]
  have hcoord : ∀ i : Fin n,
      ‖separableField n β h t y i - separableField n β h t z i‖ ^ 2 ≤
        K_real ^ 2 * ‖y i - z i‖ ^ 2 := fun i ↦ by
    have hh_yz : |h (y i) - h (z i)| ≤ (L : ℝ) * |y i - z i| := by
      have hd := (hLi i).dist_le_mul (y i) (hy_ball i) (z i) (hz_ball i)
      rw [Real.dist_eq, Real.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (Finset.le_sup (Finset.mem_univ i))) (abs_nonneg _))
    have hfrac := abs_div_one_add_sub_le hh_nonneg (hy_R i) hh_yz
    have hdiff : separableField n β h t y i - separableField n β h t z i =
        β t * (y i / (1 + h (y i)) - z i / (1 + h (z i))) := by
      simp only [separableField_apply]
      ring
    have habs : |separableField n β h t y i - separableField n β h t z i| ≤
        K_real * |y i - z i| := by
      rw [hdiff, abs_mul]
      calc |β t| * |y i / (1 + h (y i)) - z i / (1 + h (z i))|
        _ ≤ B * ((1 + R * (L : ℝ)) * |y i - z i|) :=
            mul_le_mul hβt hfrac (abs_nonneg _) hB_nonneg
        _ = K_real * |y i - z i| := by dsimp only [K_real]; ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [dist_eq_norm, dist_eq_norm]
  change ‖separableField n β h t y - separableField n β h t z‖ ≤ K_real * ‖y - z‖
  have hsq : ‖separableField n β h t y - separableField n β h t z‖ ^ 2 ≤
      (K_real * ‖y - z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  exact le_of_sq_le_sq hsq (mul_nonneg hK_nonneg (norm_nonneg _))

/-- Smooth-$h$ specialization of local Lipschitz regularity for `separableField n β h`. -/
theorem isLocallyLipschitzInState_separableField_of_contDiff (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cd : ContDiff ℝ 1 h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsLocallyLipschitzInState (separableField n β h) D :=
  isLocallyLipschitzInState_separableField n hβ_cont hh_cd.locallyLipschitz hh_nonneg

/-! ### 3. Separation Identity, Coordinate Bounds & Norm Bound (`(equ.18)`–`(equ.19)`) -/

private lemma integral_beta_le_improper {β : ℝ → ℝ}
    (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t) (hβ_int : IntegrableOn β (Ici 0))
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₀ ≤ t₁) :
    ∫ τ in t₀..t₁, β τ ≤ ∫ τ in Ici 0, β τ := by
  rw [intervalIntegral.integral_of_le ht₁]
  refine setIntegral_mono_set hβ_int ?_
    (Filter.Eventually.of_forall fun _ (hτ : _ ∈ Ioc t₀ t₁) ↦ ht₀.trans hτ.1.le)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with τ hτ
  exact hβ_nonneg τ hτ

/-- **Exact integrating-factor separation identity** along any local solution of
`separableField n β h`: for each coordinate $i$ and $t \in [t_0, t_1]$,
$x_i(t) = x_{0, i} \exp(\int_{t_0}^t \beta(\tau) / (1 + h(x_i(\tau)))\, d\tau)$. -/
theorem coord_eq_mul_exp_separableField {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    x t i = x₀ i * Real.exp (∫ τ in t₀..t, β τ / (1 + h (x τ i))) := by
  let clamp : ℝ → ℝ := fun τ ↦ max t₀ (min τ t₁)
  have hclamp_cont : Continuous clamp := continuous_const.sup (continuous_id.inf continuous_const)
  have hclamp_mem : ∀ τ : ℝ, clamp τ ∈ Icc t₀ t₁ := fun τ ↦
    ⟨le_max_left _ _, max_le hx.le_t₁ (min_le_right _ _)⟩
  have hclamp_id : ∀ τ ∈ Icc t₀ t₁, clamp τ = τ := fun τ hτ ↦
    (max_eq_right (le_min hτ.1 hx.le_t₁)).trans (min_eq_left hτ.2)
  have hx_clamp_cont : Continuous fun τ ↦ x (clamp τ) i := by
    have hxi : ContinuousOn (fun s ↦ x s i) (Icc t₀ t₁) :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn hx.continuousOn
    exact hxi.comp_continuous hclamp_cont hclamp_mem
  have hβ_clamp_cont : Continuous fun τ ↦ β (clamp τ) :=
    hβ_cont.comp_continuous hclamp_cont fun τ ↦ hx.nonneg_t₀.trans (hclamp_mem τ).1
  let r_ext : ℝ → ℝ := fun τ ↦ β (clamp τ) / (1 + h (x (clamp τ) i))
  have hr_cont : Continuous r_ext :=
    hβ_clamp_cont.div (continuous_const.add (hh_cont.comp hx_clamp_cont))
      fun _ ↦ (one_add_nonneg_pos hh_nonneg _).ne'
  let g_ext : ℝ → ℝ := fun τ ↦ r_ext τ * x (clamp τ) i
  have hg_cont : Continuous g_ext := hr_cont.mul hx_clamp_cont
  let X : ℝ → ℝ := fun s ↦ x₀ i + ∫ τ in t₀..s, g_ext τ
  let R : ℝ → ℝ := fun s ↦ ∫ τ in t₀..s, r_ext τ
  have hX_eq : ∀ s ∈ Icc t₀ t₁, X s = x s i := fun s hs ↦ by
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (EuclideanSpace.proj (𝕜 := ℝ) i) (hx.intervalIntegrable hs)
    have hxs : x s i = x₀ i + ∫ τ in t₀..s, separableField n β h τ (x τ) i := by
      have heq := congr_arg (EuclideanSpace.proj (𝕜 := ℝ) i) (hx.eq_add_integral hs)
      rw [map_add, ← hproj] at heq
      exact heq
    dsimp only [X]
    rw [hxs]
    congr 1
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hs.1]
    intro τ hτ
    have hτI : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans hs.2⟩
    dsimp only [g_ext, r_ext]
    rw [hclamp_id τ hτI, separableField_apply]
    ring
  have hR_eq : R t = ∫ τ in t₀..t, β τ / (1 + h (x τ i)) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht.1]
    intro τ hτ
    have hτI : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
    dsimp only [r_ext]
    rw [hclamp_id τ hτI]
  let ψ : ℝ → ℝ := fun s ↦ X s * Real.exp (-R s)
  have hψ_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hsI : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.trans ht.2⟩
    have hdX : HasDerivAt X (g_ext s) s :=
      (hg_cont.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add (x₀ i)
    have hdR : HasDerivAt R (r_ext s) s := (hr_cont.integral_hasStrictDerivAt t₀ s).hasDerivAt
    have hdexp : HasDerivAt (fun u ↦ Real.exp (-R u)) (-r_ext s * Real.exp (-R s)) s := by
      have hdneg : HasDerivAt (fun u ↦ -R u) (-r_ext s) s :=
        ((hdR.const_mul (-1)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)
      exact hdneg.exp.congr_deriv (by ring)
    refine (hdX.mul hdexp).congr_deriv ?_
    have hg_val : g_ext s = r_ext s * X s := by
      dsimp only [g_ext]
      rw [hclamp_id s hsI, ← hX_eq s hsI]
    rw [hg_val]
    ring
  have hψ_cont : Continuous ψ := by
    have hXc : Continuous X :=
      continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b ↦ hg_cont.intervalIntegrable a b) t₀)
    have hRc : Continuous R :=
      intervalIntegral.continuous_primitive (fun a b ↦ hr_cont.intervalIntegrable a b) t₀
    exact hXc.mul (Real.continuous_exp.comp hRc.neg)
  have hψ_sub : ∫ _ in t₀..t, (0 : ℝ) = ψ t - ψ t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hψ_cont.continuousOn
      (fun s hs ↦ hψ_deriv s ⟨hs.1.le, hs.2.le⟩) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hψ_sub
  have hψ_eq : ψ t = x₀ i := by
    have h0 : ψ t₀ = x₀ i := by simp [ψ, X, R]
    linarith
  have hxt : x t i = ψ t * Real.exp (R t) := by
    rw [← hX_eq t ht]
    dsimp only [ψ]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hxt, hψ_eq, hR_eq]

/-- **Logarithmic separation identity** for nonzero initial coordinates $x_{0, i} \neq 0$:
$$\ln |x_i(t)| - \ln |x_{0, i}| = \int_{t_0}^t \frac{\beta(\tau)}{1 + h(x_i(\tau))}\, d\tau.$$ -/
theorem log_abs_coord_sub_eq_integral_separableField {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x)
    {i : Fin n} (hx₀i : x₀ i ≠ 0) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    Real.log |x t i| - Real.log |x₀ i| = ∫ τ in t₀..t, β τ / (1 + h (x τ i)) := by
  rw [coord_eq_mul_exp_separableField hβ_cont hh_cont hh_nonneg hx i ht, abs_mul,
    abs_of_pos (Real.exp_pos _), Real.log_mul (abs_ne_zero.mpr hx₀i) (Real.exp_pos _).ne',
    Real.log_exp, add_sub_cancel_left]

/-- **Finite-horizon coordinate bound** along `separableField n β h`:
$|x_i(t)| \le |x_{0, i}|\, \exp(\int_{t_0}^t \beta(\tau)\, d\tau)$. -/
theorem abs_coord_le_mul_exp_integral_separableField {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    |x t i| ≤ |x₀ i| * Real.exp (∫ τ in t₀..t, β τ) := by
  rw [coord_eq_mul_exp_separableField hβ_cont hh_cont hh_nonneg hx i ht, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hxi : ContinuousOn (fun s ↦ x s i) (Icc t₀ t) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_continuousOn hx.continuousOn).mono
      (Icc_subset_Icc_right ht.2)
  have hβ_sub : ContinuousOn β (Icc t₀ t) :=
    hβ_cont.mono fun τ hτ ↦ hx.nonneg_t₀.trans hτ.1
  have hint_lhs : IntervalIntegrable (fun τ ↦ β τ / (1 + h (x τ i))) volume t₀ t :=
    (hβ_sub.div (continuousOn_const.add (hh_cont.comp_continuousOn hxi))
      fun _ _ ↦ (one_add_nonneg_pos hh_nonneg _).ne').intervalIntegrable_of_Icc ht.1
  have hint_rhs : IntervalIntegrable β volume t₀ t := hβ_sub.intervalIntegrable_of_Icc ht.1
  have hmono : ∫ τ in t₀..t, β τ / (1 + h (x τ i)) ≤ ∫ τ in t₀..t, β τ :=
    intervalIntegral.integral_mono_on ht.1 hint_lhs hint_rhs fun τ hτ ↦
      div_le_self (hβ_nonneg τ (hx.nonneg_t₀.trans hτ.1))
        (one_le_one_add_of_nonneg hh_nonneg (x τ i))
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmono) (abs_nonneg _)

/-- **Uniform coordinate bound** along `separableField n β h`: when $\beta$ is nonnegative and
integrable on $[0, \infty)$ with $M_1 = \int_0^\infty \beta(\tau)\, d\tau$, every coordinate
satisfies $|x_i(t)| \le |x_{0, i}|\, e^{M_1}$. -/
theorem abs_coord_le_mul_exp_separableField {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x)
    (i : Fin n) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    |x t i| ≤ |x₀ i| * Real.exp (∫ τ in Ici 0, β τ) :=
  (abs_coord_le_mul_exp_integral_separableField hβ_cont hβ_nonneg hh_cont hh_nonneg hx i ht).trans
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (integral_beta_le_improper hβ_nonneg hβ_int hx.nonneg_t₀ ht.1))
      (abs_nonneg _))

/-- **Euclidean norm-squared bound** along `separableField n β h`:
$\|x(t)\|^2 \le \|x_0\|^2\, \exp(2 \int_0^\infty \beta(\tau)\, d\tau)$. -/
theorem norm_sq_le_separableField {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x)
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ) := by
  let M₁ : ℝ := ∫ τ in Ici 0, β τ
  have hexp2 : Real.exp M₁ ^ 2 = Real.exp (2 * M₁) := by
    rw [show (2 : ℝ) * M₁ = M₁ + M₁ by ring, Real.exp_add]; ring
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc :=
    abs_coord_le_mul_exp_separableField hβ_cont hβ_nonneg hβ_int hh_cont hh_nonneg hx i ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hexp2, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hc 2

/-! ### 4. Quadratic Lyapunov Derivative, Overshoot Integral & Uniform Stability -/

private lemma hasFDerivAt_separableLyapunov (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (separableLyapunov n) (innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ x) x := by
    simpa only [sub_zero] using TauCeti.hasFDerivAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin n)) x
  exact (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp [two_smul]; ring)

/-- Orbital derivative of `separableLyapunov n` along `separableField n β h` equals
`separableOvershoot n β h`. -/
theorem lyapunovDeriv_separableLyapunov (n : ℕ) (β h : ℝ → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovDeriv (fun _ ↦ separableLyapunov n) (separableField n β h) t x =
      separableOvershoot n β h t x := by
  rw [lyapunovDeriv_const_time, (hasFDerivAt_separableLyapunov n x).fderiv, innerSL_apply_apply,
    PiLp.inner_apply, separableOvershoot_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, separableField_apply]
  ring

/-- At the equilibrium $x = 0$, the orbital derivative of `separableLyapunov n` along
`separableField n β h` vanishes (`simp` also simplifies this via `separableField_zero`). -/
theorem lyapunovDeriv_separableLyapunov_zero (n : ℕ) (β h : ℝ → ℝ) (t : ℝ) :
    lyapunovDeriv (fun _ ↦ separableLyapunov n) (separableField n β h) t 0 = 0 := by
  simp

/-- **Strict positivity of the quadratic Lyapunov derivative off the origin**: whenever
$\beta(t) > 0$, $h \ge 0$, and $x \neq 0$, the orbital derivative of `separableLyapunov n` along
`separableField n β h` is strictly positive. -/
theorem lyapunovDeriv_separableLyapunov_pos {n : ℕ} {β h : ℝ → ℝ} {t : ℝ}
    (hβ_pos : 0 < β t) (hh_nonneg : ∀ u, 0 ≤ h u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < lyapunovDeriv (fun _ ↦ separableLyapunov n) (separableField n β h) t x := by
  rw [lyapunovDeriv_separableLyapunov, separableOvershoot_apply]
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · exact div_nonneg (mul_nonneg hβ_pos.le (sq_nonneg _)) (one_add_nonneg_pos hh_nonneg _).le
  · exact div_pos (mul_pos hβ_pos (sq_pos_of_ne_zero hi₀)) (one_add_nonneg_pos hh_nonneg _)

private lemma separableOvershoot_nonneg {n : ℕ} {β h : ℝ → ℝ} {t : ℝ}
    (hβ_nonneg : 0 ≤ β t) (hh_nonneg : ∀ u, 0 ≤ h u) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ separableOvershoot n β h t x := by
  rw [separableOvershoot_apply]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (mul_nonneg hβ_nonneg (sq_nonneg _)) (one_add_nonneg_pos hh_nonneg _).le

/-- **Exact dissipation cancellation** $\dot{V}(x) - \max(W^*(t, x), 0) = 0$ for the separable
system when $\beta(t) \ge 0$ and $h \ge 0$. -/
theorem lyapunovDeriv_sub_max_separableOvershoot {n : ℕ} {β h : ℝ → ℝ} {t : ℝ}
    (hβ_nonneg : 0 ≤ β t) (hh_nonneg : ∀ u, 0 ≤ h u) (x : EuclideanSpace ℝ (Fin n)) :
    lyapunovDeriv (fun _ ↦ separableLyapunov n) (separableField n β h) t x -
      max (separableOvershoot n β h t x) 0 = 0 := by
  rw [lyapunovDeriv_separableLyapunov,
    max_eq_left (separableOvershoot_nonneg hβ_nonneg hh_nonneg x), sub_self]

/-- **Overshoot integral bound**: along any local solution of `separableField n β h` on
$[t_0, t_1]$ starting at $x_0$,
$$\int_{t_0}^{t_1} \max\{W^*(\tau, x(\tau)), 0\}\, d\tau \le M_1\, \|x_0\|^2\, e^{2 M_1},$$
where $M_1 = \int_0^\infty \beta(\tau)\, d\tau$. -/
theorem integral_max_separableOvershoot_le {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ t₁ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautLocalSol (separableField n β h) D t₀ t₁ x₀ x) :
    ∫ τ in t₀..t₁, max (separableOvershoot n β h τ (x τ)) 0 ≤
      (∫ τ in Ici 0, β τ) * ‖x₀‖ ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ) := by
  let M₁ : ℝ := ∫ τ in Ici 0, β τ
  have hmaps : MapsTo (fun τ ↦ (τ, x τ)) (Icc t₀ t₁) (Ici 0 ×ˢ D) :=
    fun τ hτ ↦ ⟨hx.nonneg_t₀.trans hτ.1, hx.mem_domain hτ⟩
  have hW_cont : ContinuousOn (fun τ ↦ separableOvershoot n β h τ (x τ)) (Icc t₀ t₁) :=
    (continuousOn_uncurry_separableOvershoot n hβ_cont hh_cont hh_nonneg).comp
      (continuousOn_id.prodMk hx.continuousOn) hmaps
  have hint_lhs :
      IntervalIntegrable (fun τ ↦ max (separableOvershoot n β h τ (x τ)) 0) volume t₀ t₁ :=
    (hW_cont.sup continuousOn_const).intervalIntegrable_of_Icc hx.le_t₁
  have hβ_sub : ContinuousOn β (Icc t₀ t₁) :=
    hβ_cont.mono fun τ hτ ↦ hx.nonneg_t₀.trans hτ.1
  have hint_β : IntervalIntegrable β volume t₀ t₁ := hβ_sub.intervalIntegrable_of_Icc hx.le_t₁
  have hint_rhs :
      IntervalIntegrable (fun τ ↦ β τ * (‖x₀‖ ^ 2 * Real.exp (2 * M₁))) volume t₀ t₁ :=
    hint_β.mul_const _
  have hmono : ∫ τ in t₀..t₁, max (separableOvershoot n β h τ (x τ)) 0 ≤
      ∫ τ in t₀..t₁, β τ * (‖x₀‖ ^ 2 * Real.exp (2 * M₁)) := by
    refine intervalIntegral.integral_mono_on hx.le_t₁ hint_lhs hint_rhs fun τ hτ ↦ ?_
    have hβτ : 0 ≤ β τ := hβ_nonneg τ (hx.nonneg_t₀.trans hτ.1)
    rw [max_eq_left (separableOvershoot_nonneg hβτ hh_nonneg (x τ)), separableOvershoot_apply]
    have hsum_le : ∑ i : Fin n, β τ * (x τ i) ^ 2 / (1 + h (x τ i)) ≤
        β τ * ‖x τ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact div_le_self (mul_nonneg hβτ (sq_nonneg _))
        (one_le_one_add_of_nonneg hh_nonneg (x τ i))
    exact hsum_le.trans (mul_le_mul_of_nonneg_left
      (norm_sq_le_separableField hβ_cont hβ_nonneg hβ_int hh_cont hh_nonneg hx hτ) hβτ)
  rw [intervalIntegral.integral_mul_const] at hmono
  have hβ_le : ∫ τ in t₀..t₁, β τ ≤ M₁ :=
    integral_beta_le_improper hβ_nonneg hβ_int hx.nonneg_t₀ hx.le_t₁
  have hmul : (∫ τ in t₀..t₁, β τ) * (‖x₀‖ ^ 2 * Real.exp (2 * M₁)) ≤
      M₁ * ‖x₀‖ ^ 2 * Real.exp (2 * M₁) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hβ_le (by positivity)
  exact hmono.trans hmul

/-- **Global forward solution existence** for `separableField n β h` on `univ` for every initial
time $t_0 \ge 0$ and initial state $x_0 \in \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$.
-/
theorem exists_isNonautGlobalSol_separableField (n : ℕ) {β h : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_lip : LocallyLipschitz h) (hh_nonneg : ∀ u, 0 ≤ h u)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ x, IsNonautGlobalSol (separableField n β h) univ t₀ x₀ x := by
  let M₁ : ℝ := ∫ τ in Ici 0, β τ
  have hM₁_nonneg : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ici fun t ht ↦ hβ_nonneg t ht
  let r : ℝ := (‖x₀‖ + 1) * Real.exp M₁
  have hr_pos : 0 < r := mul_pos (by positivity) (Real.exp_pos M₁)
  have hx₀_lt : ‖x₀‖ < r := by
    have hexp_ge : 1 ≤ Real.exp M₁ := Real.one_le_exp hM₁_nonneg
    have h1 : ‖x₀‖ ≤ ‖x₀‖ * Real.exp M₁ := le_mul_of_one_le_right (norm_nonneg x₀) hexp_ge
    have h2 : ‖x₀‖ * Real.exp M₁ < (‖x₀‖ + 1) * Real.exp M₁ :=
      mul_lt_mul_of_pos_right (lt_add_one ‖x₀‖) (Real.exp_pos M₁)
    exact h1.trans_lt h2
  refine exists_isNonautGlobalSol_of_trapped_closedBall
    (isPiecewiseContinuousInTime_separableField n hβ_cont hh_lip.continuous hh_nonneg)
    (isLocallyLipschitzInState_separableField n hβ_cont hh_lip hh_nonneg)
    hr_pos (subset_univ _) ht₀ hx₀_lt fun t₁ _ x hx _ t ht ↦ ?_
  have hsq :=
    norm_sq_le_separableField hβ_cont hβ_nonneg hβ_int hh_lip.continuous hh_nonneg hx ht
  have hexp2 : Real.exp (2 * M₁) = Real.exp M₁ ^ 2 := by
    rw [show (2 : ℝ) * M₁ = M₁ + M₁ by ring, Real.exp_add]; ring
  change ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (2 * M₁) at hsq
  rw [hexp2, ← mul_pow] at hsq
  have hlt_base : ‖x₀‖ * Real.exp M₁ < r :=
    mul_lt_mul_of_pos_right (lt_add_one ‖x₀‖) (Real.exp_pos M₁)
  have hsq_lt : ‖x t‖ ^ 2 < r ^ 2 :=
    hsq.trans_lt (pow_lt_pow_left₀ hlt_base (by positivity) (by norm_num))
  nlinarith [norm_nonneg (x t)]

/-- **Improper-integral overshoot bound**: along any global solution of `separableField n β h` on
$[t_0, \infty)$ starting at $x_0$, $\max\{W^*(\tau, x(\tau)), 0\}$ is integrable on $[t_0, \infty)$
and satisfies
$$\int_{t_0}^\infty \max\{W^*(\tau, x(\tau)), 0\}\, d\tau \le M_1\, \|x_0\|^2\, e^{2 M_1},$$
where $M_1 = \int_0^\infty \beta(\tau)\, d\tau$. -/
theorem integrableOn_and_integral_max_separableOvershoot_Ici_le {n : ℕ} {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))} {t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cont : Continuous h) (hh_nonneg : ∀ u, 0 ≤ h u)
    (hx : IsNonautGlobalSol (separableField n β h) D t₀ x₀ x) :
    IntegrableOn (fun τ ↦ max (separableOvershoot n β h τ (x τ)) 0) (Ici t₀) ∧
      ∫ τ in Ici t₀, max (separableOvershoot n β h τ (x τ)) 0 ≤
        (∫ τ in Ici 0, β τ) * ‖x₀‖ ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ) := by
  let g : ℝ → ℝ := fun τ ↦ max (separableOvershoot n β h τ (x τ)) 0
  let B : ℝ := (∫ τ in Ici 0, β τ) * ‖x₀‖ ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ)
  let b : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ)
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left atTop t₀ tendsto_natCast_atTop_atTop
  have hg_int : ∀ k : ℕ, IntegrableOn g (Ioc t₀ (b k)) volume := fun k ↦ by
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx_loc := hx.localSol hk
    have hmaps : MapsTo (fun τ ↦ (τ, x τ)) (Icc t₀ (b k)) (Ici 0 ×ˢ D) :=
      fun τ hτ ↦ ⟨hx_loc.nonneg_t₀.trans hτ.1, hx_loc.mem_domain hτ⟩
    have hcont : ContinuousOn g (Icc t₀ (b k)) :=
      ((continuousOn_uncurry_separableOvershoot n hβ_cont hh_cont hh_nonneg).comp
        (continuousOn_id.prodMk hx_loc.continuousOn) hmaps).sup continuousOn_const
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hk).mp (hcont.intervalIntegrable_of_Icc hk)
  have hnorm_le : ∀ᶠ k : ℕ in atTop, (∫ τ in t₀..b k, ‖g τ‖) ≤ B := by
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hk : t₀ ≤ b k := by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hcongr : EqOn (fun τ ↦ ‖g τ‖) g (uIcc t₀ (b k)) := by
      rw [uIcc_of_le hk]
      exact fun τ _ ↦ Real.norm_of_nonneg (le_max_right _ _)
    rw [intervalIntegral.integral_congr hcongr]
    exact integral_max_separableOvershoot_le hβ_cont hβ_nonneg hβ_int hh_cont hh_nonneg
      (hx.localSol hk)
  have hint_Ioi : IntegrableOn g (Ioi t₀) volume :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀ hg_int hb hnorm_le
  have htend := intervalIntegral_tendsto_integral_Ioi t₀ hint_Ioi hb
  have hval_Ioi : ∫ τ in Ioi t₀, g τ ≤ B :=
    le_of_tendsto htend <| Filter.Eventually.of_forall fun k ↦
      integral_max_separableOvershoot_le hβ_cont hβ_nonneg hβ_int hh_cont hh_nonneg
        (hx.localSol (by dsimp only [b]; linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact ⟨hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm,
    (integral_Ici_eq_integral_Ioi (f := g)).trans_le hval_Ioi⟩

private lemma isNonautUniformlyStable_separableField_on_open (n : ℕ) {β h : ℝ → ℝ}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) (h0D : (0 : EuclideanSpace ℝ (Fin n)) ∈ D)
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_pos : ∀ t ≥ 0, 0 < β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_lip : LocallyLipschitz h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsNonautUniformlyStable (separableField n β h) D := by
  have hh_cont : Continuous h := hh_lip.continuous
  have hβ_nonneg : ∀ t ≥ 0, 0 ≤ β t := fun t ht ↦ (hβ_pos t ht).le
  have hV_cd : ContDiffOn ℝ 1
      (Function.uncurry fun (_ : ℝ) ↦ separableLyapunov n) (Ici 0 ×ˢ D) := by
    have heq : (Function.uncurry fun (_ : ℝ) ↦ separableLyapunov n) =
        fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := by rfl
    rw [heq]
    exact (contDiff_const.mul (contDiff_snd.norm_sq ℝ)).contDiffOn
  have hV_cont : ContinuousOn (separableLyapunov n) D := by
    rw [separableLyapunov_def]
    exact (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hV_pd : IsPositiveDefiniteOn (separableLyapunov n) D := by
    rw [isPositiveDefiniteOn_iff]
    exact ⟨separableLyapunov_zero n, fun x _ hne ↦ by
      rw [separableLyapunov_apply]
      exact mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hne))⟩
  let M₁ : ℝ := ∫ τ in Ici 0, β τ
  let M : EuclideanSpace ℝ (Fin n) → ℝ := fun x₀ ↦ M₁ * ‖x₀‖ ^ 2 * Real.exp (2 * M₁)
  exact theorem1_uniformlyStable hD h0D (fun t _ ↦ separableField_zero n β h t)
    (isPiecewiseContinuousInTime_separableField n hβ_cont hh_cont hh_nonneg)
    (isLocallyLipschitzInState_separableField n hβ_cont hh_lip hh_nonneg)
    hV_cd hV_cont hV_pd hV_cont hV_pd
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
    (continuousOn_uncurry_separableOvershoot n hβ_cont hh_cont hh_nonneg)
    (by fun_prop) (by simp)
    (fun _ _ _ _ _ _ _ hx ↦
      integral_max_separableOvershoot_le hβ_cont hβ_nonneg hβ_int hh_cont hh_nonneg hx)
    (fun t ht x _ ↦
      (lyapunovDeriv_sub_max_separableOvershoot (hβ_nonneg t ht) hh_nonneg x).le)

/-- **Uniform stability of `separableField n β h` on bounded balls `ball 0 R` (`R > 0`)**:
on any open ball around the origin, $M(x_0) = M_1 \|x_0\|^2 e^{2 M_1}$ is bounded, continuous, and
vanishes at $0$, and direct application of `theorem1_uniformlyStable` establishes uniform
stability. -/
theorem isNonautUniformlyStable_separableField_ball (n : ℕ) {β h : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_pos : ∀ t ≥ 0, 0 < β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_lip : LocallyLipschitz h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    (∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      |(∫ τ in Ici 0, β τ) * ‖x₀‖ ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ)| ≤
        (∫ τ in Ici 0, β τ) * R ^ 2 * Real.exp (2 * ∫ τ in Ici 0, β τ)) ∧
    IsNonautUniformlyStable (separableField n β h) (ball 0 R) := by
  refine ⟨fun x₀ hx₀ ↦ ?_, isNonautUniformlyStable_separableField_on_open n isOpen_ball
    (mem_ball_self hR) hβ_cont hβ_pos hβ_int hh_lip hh_nonneg⟩
  have hM₁ : 0 ≤ ∫ τ in Ici 0, β τ :=
    setIntegral_nonneg measurableSet_Ici fun t ht ↦ (hβ_pos t ht).le
  have hsq : ‖x₀‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x₀) (mem_ball_zero_iff.mp hx₀).le 2
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hM₁) (Real.exp_nonneg _)

/-- **Uniform stability of `separableField n β h` on `univ`** via `theorem1_uniformlyStable`. -/
theorem isNonautUniformlyStable_separableField (n : ℕ) {β h : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_pos : ∀ t ≥ 0, 0 < β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_lip : LocallyLipschitz h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsNonautUniformlyStable (separableField n β h) univ :=
  isNonautUniformlyStable_separableField_on_open n isOpen_univ (mem_univ 0) hβ_cont hβ_pos
    hβ_int hh_lip hh_nonneg

/-- Smooth-$h$ specialization of uniform stability of `separableField n β h` on `ball 0 R`. -/
theorem isNonautUniformlyStable_separableField_ball_of_contDiff (n : ℕ) {β h : ℝ → ℝ}
    {R : ℝ} (hR : 0 < R)
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_pos : ∀ t ≥ 0, 0 < β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cd : ContDiff ℝ 1 h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsNonautUniformlyStable (separableField n β h) (ball 0 R) :=
  (isNonautUniformlyStable_separableField_ball n hR hβ_cont hβ_pos hβ_int
    hh_cd.locallyLipschitz hh_nonneg).2

/-- Smooth-$h$ specialization of uniform stability of `separableField n β h` on `univ`. -/
theorem isNonautUniformlyStable_separableField_of_contDiff (n : ℕ) {β h : ℝ → ℝ}
    (hβ_cont : ContinuousOn β (Ici 0)) (hβ_pos : ∀ t ≥ 0, 0 < β t)
    (hβ_int : IntegrableOn β (Ici 0))
    (hh_cd : ContDiff ℝ 1 h) (hh_nonneg : ∀ u, 0 ≤ h u) :
    IsNonautUniformlyStable (separableField n β h) univ :=
  isNonautUniformlyStable_separableField n hβ_cont hβ_pos hβ_int hh_cd.locallyLipschitz hh_nonneg

/-! ### 5. Concrete Non-Smooth Planar Instantiation (`β(t) = e^{-t}`, `h(u) = |u|`) -/

private lemma integrableOn_and_integral_exp_neg_Ici_zero :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) ∧
      ∫ τ in Ici (0 : ℝ), Real.exp (-τ) = 1 := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ (-1 : ℝ) * Real.exp (-s)) (Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      (hasDerivAt_id t).neg.exp.congr_deriv (by simp)
    exact (h1.const_mul (-1)).congr_deriv (by ring)
  have htend : Tendsto (fun s : ℝ ↦ (-1 : ℝ) * Real.exp (-s)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (-1)
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos (-t)).le) htend
  have hval_Ioi : ∫ τ in Ioi (0 : ℝ), Real.exp (-τ) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ ↦ (Real.exp_pos (-t)).le) htend]
    simp
  exact ⟨hint_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm,
    (integral_Ici_eq_integral_Ioi (f := fun τ : ℝ ↦ Real.exp (-τ))).trans hval_Ioi⟩

/-- **Concrete intended-domain planar witness**: on `EuclideanSpace ℝ (Fin 2)` with $\beta(t) =
e^{-t}$ ($\int_0^\infty e^{-\tau}\, d\tau = 1$) and non-smooth locally Lipschitz denominator term
$h(u) = |u|$, `separableField 2 (fun t ↦ Real.exp (-t)) abs` has strictly positive quadratic
Lyapunov derivative off the origin yet is uniformly stable on `univ` and on every open ball
`ball 0 R` ($R > 0$). -/
theorem isNonautUniformlyStable_separableField_exp_abs_fin2 :
    let β : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let f := separableField 2 β abs
    IntegrableOn β (Ici 0) ∧
    ∫ τ in Ici (0 : ℝ), β τ = 1 ∧
    0 < lyapunovDeriv (fun _ ↦ separableLyapunov 2) f 0
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∧
    IsNonautUniformlyStable f univ ∧
    ∀ R > 0, IsNonautUniformlyStable f (ball 0 R) := by
  dsimp only
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_exp_neg_Ici_zero
  have hβ_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) :=
    Continuous.continuousOn (by fun_prop)
  have hβ_pos : ∀ t ≥ (0 : ℝ), 0 < Real.exp (-t) := fun t _ ↦ Real.exp_pos (-t)
  have hh_lip : LocallyLipschitz (abs : ℝ → ℝ) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub u v).locallyLipschitz
  have he₀_ne : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 0 := by rw [h0]; simp
    simp at h1
  exact ⟨hint, hval,
    lyapunovDeriv_separableLyapunov_pos (β := fun t ↦ Real.exp (-t)) (t := 0)
      (Real.exp_pos _) abs_nonneg he₀_ne,
    isNonautUniformlyStable_separableField 2 hβ_cont hβ_pos hint hh_lip abs_nonneg,
    fun R hR ↦ (isNonautUniformlyStable_separableField_ball 2 hR hβ_cont hβ_pos hint hh_lip
      abs_nonneg).2⟩

end Papers.arxiv_2507_04718
