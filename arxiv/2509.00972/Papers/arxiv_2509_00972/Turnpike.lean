module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Jafarimoghaddam, Manuel Soler, María
   Cerezo-Magaña, "A Surrogate Framework for General Cruise-Phase Optimization of Commercial
   Aircraft", arXiv:2509.00972, https://arxiv.org/abs/2509.00972. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Order.Monotone.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cruise Speed Turnpike Property

This module formalizes the cruise-phase monotonicity and local exponential turnpike analysis for
commercial aircraft speed dynamics under standard Lean axioms.

## Main results

- `state_monotonicity_of_deriv_signs`: strict monotonicity of horizontal position `(x, y)` and
  strict antitonicity of aircraft mass `m` on `[0, tf]` from derivative sign conditions.
- `cruiseSpeedField`, `cruiseSpeedField_eq_zero_iff`, `stationary_throttle_eq`: constant-mass
  cruise speed vector field `F_v(v) = (π * T_max(v) - D(m, v)) / m` and stationary throttle
  characterization `π = D(m, v) / T_max(v)`.
- `local_exponential_stability_ode`: general local exponential stability for 1D autonomous ODEs
  at a hyperbolic stable equilibrium (`F vStar = 0`, `F'(vStar) = λ < 0`), proved via a squared
  Lyapunov barrier and exit-time argument.
- `IsStableCruiseEquilibrium` and `local_exponential_turnpike_speed`: local exponential stability,
  asymptotic convergence, and the turnpike property on `[T₀, tf - T₀]` for cruise speed dynamics.
- `exists_isStableCruiseEquilibrium_witness` and `example_local_exponential_turnpike`: non-vacuity
  witness on a physical quadratic drag polar and linearly decreasing maximum thrust model.
-/

public section

namespace Papers.arxiv_2509_00972

/-! ### State Monotonicity -/

/-- If `x` and `y` have strictly positive derivatives and `m` has a strictly negative derivative
throughout `[0, tf]`, then `x` and `y` are strictly increasing on `[0, tf]` and `m` is strictly
decreasing on `[0, tf]`. -/
theorem state_monotonicity_of_deriv_signs {tf : ℝ} {x y m x' y' m' : ℝ → ℝ}
    (hx : ∀ t ∈ Set.Icc 0 tf, HasDerivAt x (x' t) t ∧ 0 < x' t)
    (hy : ∀ t ∈ Set.Icc 0 tf, HasDerivAt y (y' t) t ∧ 0 < y' t)
    (hm : ∀ t ∈ Set.Icc 0 tf, HasDerivAt m (m' t) t ∧ m' t < 0) :
    StrictMonoOn x (Set.Icc 0 tf) ∧
      StrictMonoOn y (Set.Icc 0 tf) ∧
      StrictAntiOn m (Set.Icc 0 tf) := by
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc 0 tf)
      (fun t ht ↦ (hx t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hx t ht').1.deriv]; exact (hx t ht').2),
    strictMonoOn_of_deriv_pos (convex_Icc 0 tf)
      (fun t ht ↦ (hy t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hy t ht').1.deriv]; exact (hy t ht').2),
    strictAntiOn_of_deriv_neg (convex_Icc 0 tf)
      (fun t ht ↦ (hm t ht).1.continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hm t ht').1.deriv]; exact (hm t ht').2)⟩

/-- Over a positive time horizon `[0, tf]`, positive horizontal velocity components and negative
mass rate imply strictly greater final position and strictly smaller final mass. -/
theorem state_endpoint_inequalities {tf : ℝ} {x y m x' y' m' : ℝ → ℝ}
    (htf : 0 < tf)
    (hx : ∀ t ∈ Set.Icc 0 tf, HasDerivAt x (x' t) t ∧ 0 < x' t)
    (hy : ∀ t ∈ Set.Icc 0 tf, HasDerivAt y (y' t) t ∧ 0 < y' t)
    (hm : ∀ t ∈ Set.Icc 0 tf, HasDerivAt m (m' t) t ∧ m' t < 0) :
    x 0 < x tf ∧ y 0 < y tf ∧ m tf < m 0 := by
  obtain ⟨hxm, hym, hmm⟩ := state_monotonicity_of_deriv_signs hx hy hm
  have h0 : (0 : ℝ) ∈ Set.Icc 0 tf := ⟨le_rfl, htf.le⟩
  have h1 : tf ∈ Set.Icc 0 tf := ⟨htf.le, le_rfl⟩
  exact ⟨hxm h0 h1 htf, hym h0 h1 htf, hmm h0 h1 htf⟩

/-! ### Cruise Speed Vector Field and Stationary Throttle -/

/-- Constant-mass cruise speed vector field `F_v(v) = (π * T_max(v) - D(m, v)) / m`. -/
noncomputable def cruiseSpeedField (m π : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v : ℝ) : ℝ :=
  (π * Tmax v - D m v) / m

/-- Definitional unfolding of `cruiseSpeedField`. -/
theorem cruiseSpeedField_def (m π : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ) :
    cruiseSpeedField m π Tmax D = fun v ↦ (π * Tmax v - D m v) / m := by
  rfl

/-- Pointwise evaluation of `cruiseSpeedField`. -/
@[simp]
theorem cruiseSpeedField_apply (m π : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (v : ℝ) :
    cruiseSpeedField m π Tmax D v = (π * Tmax v - D m v) / m := by
  rfl

/-- For nonzero mass `m`, the cruise speed vector field vanishes at `v` if and only if thrust
balances drag: `π * T_max(v) = D(m, v)`. -/
theorem cruiseSpeedField_eq_zero_iff {m π v : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hm : m ≠ 0) :
    cruiseSpeedField m π Tmax D v = 0 ↔ π * Tmax v = D m v := by
  simp only [cruiseSpeedField_apply, div_eq_zero_iff, hm, or_false, sub_eq_zero]

/-- For nonzero mass `m` and nonzero maximum thrust `T_max(v)`, the cruise speed equilibrium
condition determines the stationary throttle ratio `π = D(m, v) / T_max(v)`. -/
theorem stationary_throttle_eq {m π v : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hm : m ≠ 0) (hT : Tmax v ≠ 0) :
    cruiseSpeedField m π Tmax D v = 0 ↔ π = D m v / Tmax v := by
  rw [cruiseSpeedField_eq_zero_iff hm, eq_div_iff hT]

/-- Derivative of the constant-mass cruise speed vector field in terms of the speed derivatives
of maximum thrust and aerodynamic drag. -/
theorem hasDerivAt_cruiseSpeedField {m π v Tmax' D' : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hT : HasDerivAt Tmax Tmax' v) (hD : HasDerivAt (D m) D' v) :
    HasDerivAt (cruiseSpeedField m π Tmax D) ((π * Tmax' - D') / m) v := by
  rw [cruiseSpeedField_def]
  exact ((hT.const_mul π).sub hD).div_const m

/-- If mass is positive, throttle is nonnegative, maximum thrust is nonincreasing with speed,
and drag is strictly increasing with speed, then the cruise speed vector field has strictly
negative speed derivative. -/
theorem deriv_cruiseSpeedField_neg_of_signs {m π v Tmax' D' : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (hm : 0 < m) (hπ : 0 ≤ π) (hT : HasDerivAt Tmax Tmax' v) (hD : HasDerivAt (D m) D' v)
    (hT' : Tmax' ≤ 0) (hD' : 0 < D') :
    deriv (cruiseSpeedField m π Tmax D) v < 0 := by
  rw [(hasDerivAt_cruiseSpeedField hT hD).deriv]
  have hmul : π * Tmax' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hπ hT'
  exact div_neg_of_neg_of_pos (by linarith) hm

/-! ### Local Exponential Stability for 1D Autonomous ODEs -/

private theorem linear_remainder_bound {F : ℝ → ℝ} {vStar lam : ℝ}
    (hF0 : F vStar = 0) (hderiv : HasDerivAt F lam vStar) (hlam : lam < 0) :
    ∃ δ > 0, ∀ u, |u - vStar| ≤ δ → |F u - lam * (u - vStar)| ≤ (-lam / 2) * |u - vStar| := by
  have hlo := (hasDerivAt_iff_isLittleO.mp hderiv).bound (show 0 < -lam / 2 by linarith)
  rw [Metric.eventually_nhds_iff] at hlo
  obtain ⟨r, hr, hball⟩ := hlo
  refine ⟨r / 2, half_pos hr, fun u hu ↦ ?_⟩
  have hdist : dist u vStar < r := by rw [Real.dist_eq]; linarith
  simpa only [Real.norm_eq_abs, hF0, sub_zero, smul_eq_mul, mul_comm (u - vStar) lam] using
    hball hdist

private theorem lyapunov_deriv_le {F : ℝ → ℝ} {vStar lam δ u : ℝ}
    (hrem : ∀ w, |w - vStar| ≤ δ → |F w - lam * (w - vStar)| ≤ (-lam / 2) * |w - vStar|)
    (hu : |u - vStar| ≤ δ) :
    2 * (u - vStar) * F u ≤ lam * (u - vStar) ^ 2 := by
  set ε := u - vStar
  set r := F u - lam * ε
  have hr : |r| ≤ (-lam / 2) * |ε| := hrem u hu
  have hF : F u = lam * ε + r := by simp [r]
  have hεr : ε * r ≤ |ε| * |r| := (le_abs_self _).trans_eq (abs_mul ε r)
  have hprod : |ε| * |r| ≤ (-lam / 2) * ε ^ 2 := by
    calc |ε| * |r| ≤ |ε| * ((-lam / 2) * |ε|) := mul_le_mul_of_nonneg_left hr (abs_nonneg ε)
      _ = (-lam / 2) * |ε| ^ 2 := by ring
      _ = (-lam / 2) * ε ^ 2 := by rw [sq_abs]
  rw [hF]
  linarith

/-- Local exponential stability for a 1D autonomous ODE `dv/dt = F(v)` near an equilibrium
`F(vStar) = 0` with negative linearization `F'(vStar) = lam < 0`. Every solution starting within
a sufficiently small closed neighborhood `|v(0) - vStar| ≤ δ` remains in that neighborhood and
decays exponentially at rate `lam / 2`. -/
theorem local_exponential_stability_ode {F : ℝ → ℝ} {vStar lam : ℝ}
    (hF0 : F vStar = 0) (hderiv : HasDerivAt F lam vStar) (hlam : lam < 0) :
    ∃ δ > 0, ∀ v : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt v (F (v t)) t) →
      |v 0 - vStar| ≤ δ →
      ∀ t ≥ 0, |v t - vStar| ≤ |v 0 - vStar| * Real.exp ((lam / 2) * t) := by
  obtain ⟨δ, hδ, hrem⟩ := linear_remainder_bound hF0 hderiv hlam
  refine ⟨δ, hδ, fun v hv h0 ↦ ?_⟩
  set μ : ℝ := -lam / 2
  have hμ : 0 < μ := by simp only [μ]; linarith
  set E : ℝ → ℝ := fun t ↦ (v t - vStar) ^ 2
  set W : ℝ → ℝ := fun t ↦ Real.exp (2 * μ * t) * E t
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E (2 * (v t - vStar) * F (v t)) t := fun t ht ↦ by
    convert ((hv t ht).sub_const vStar).pow 2 using 1
    ring
  have hW_deriv : ∀ t ≥ 0,
      HasDerivAt W (Real.exp (2 * μ * t) * (2 * μ * E t + 2 * (v t - vStar) * F (v t))) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (2 * μ * s)) (2 * μ * Real.exp (2 * μ * t)) t := by
      have hlin : HasDerivAt (fun s ↦ 2 * μ * s) (2 * μ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * μ)
      simpa [mul_comm] using hlin.exp
    convert hexp.mul (hE_deriv t ht) using 1
    ring
  have hW_deriv_nonpos : ∀ t ≥ 0, |v t - vStar| ≤ δ → deriv W t ≤ 0 := by
    intro t ht hbd
    rw [(hW_deriv t ht).deriv]
    have hlyap : 2 * (v t - vStar) * F (v t) ≤ lam * E t := lyapunov_deriv_le hrem hbd
    have h2μ : 2 * μ = -lam := by simp only [μ]; ring
    have hcoeff : 2 * μ * E t + 2 * (v t - vStar) * F (v t) ≤ 0 := by rw [h2μ]; linarith
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcoeff
  have hstay : ∀ t ≥ 0, |v t - vStar| ≤ δ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t₀, ht₀_nonneg, ht₀_gt⟩ := hnot
    set S : Set ℝ := {t | 0 ≤ t ∧ δ < |v t - vStar|}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀_nonneg, ht₀_gt⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1⟩
    set t₁ : ℝ := sInf S
    have ht₁_nonneg : 0 ≤ t₁ := le_csInf hS_ne fun t ht ↦ ht.1
    have hcont_abs : ContinuousAt (fun t ↦ |v t - vStar|) t₁ :=
      ((hv t₁ ht₁_nonneg).continuousAt.sub continuousAt_const).abs
    have ht₁_eq : |v t₁ - vStar| = δ := by
      rcases lt_trichotomy |v t₁ - vStar| δ with hlt | heq | hgt
      · obtain ⟨η, hη, hη_lt⟩ := Metric.eventually_nhds_iff.mp
          (hcont_abs.eventually (Iio_mem_nhds hlt))
        obtain ⟨t, htS, htt₁⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right t₁ hη)
        have hle : t₁ ≤ t := csInf_le hS_bdd htS
        have hdist : dist t t₁ < η := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
        exact absurd (hη_lt hdist) (not_lt.mpr htS.2.le)
      · exact heq
      · have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_nonneg fun hzero ↦
          not_lt.mpr h0 (hzero ▸ hgt)
        obtain ⟨η, hη, hη_gt⟩ := Metric.eventually_nhds_iff.mp
          (hcont_abs.eventually (Ioi_mem_nhds hgt))
        set s : ℝ := t₁ - min (t₁ / 2) (η / 2)
        have hmin_pos : 0 < min (t₁ / 2) (η / 2) := lt_min (half_pos ht₁_pos) (half_pos hη)
        have hs_lt : s < t₁ := by linarith
        have hs_nonneg : 0 ≤ s := by linarith [min_le_left (t₁ / 2) (η / 2)]
        have hs_dist : dist s t₁ < η := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_lt.le)]
          linarith [min_le_right (t₁ / 2) (η / 2)]
        exact absurd (csInf_le hS_bdd ⟨hs_nonneg, hη_gt hs_dist⟩) (not_le.mpr hs_lt)
    rcases eq_or_lt_of_le ht₁_nonneg with ht₁_zero | ht₁_pos
    · have hE0_eq : E 0 = δ ^ 2 := by
        change (v 0 - vStar) ^ 2 = δ ^ 2
        rw [← sq_abs (v 0 - vStar), ht₁_zero, ht₁_eq]
      have hE0_neg : 2 * (v 0 - vStar) * F (v 0) < 0 := by
        have hlyap : 2 * (v 0 - vStar) * F (v 0) ≤ lam * E 0 := lyapunov_deriv_le hrem h0
        rw [hE0_eq] at hlyap
        nlinarith [sq_pos_of_pos hδ]
      have hev := (hasDerivAt_iff_tendsto_slope.mp (hE_deriv 0 le_rfl)).eventually
        (Iio_mem_nhds hE0_neg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨η, hη, hη_neg⟩ := hev
      obtain ⟨t, htS, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t₁ < η by linarith)
      have ht_pos : 0 < t := lt_of_le_of_ne htS.1 fun htz ↦ not_lt.mpr h0 (htz ▸ htS.2)
      have hdist : dist t 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact ht_lt
      have hsl_lt : t⁻¹ * (E t - E 0) < 0 := by
        simpa [slope, vsub_eq_sub, smul_eq_mul] using hη_neg hdist (ne_of_gt ht_pos)
      have hEt_lt : E t < E 0 := by nlinarith [inv_pos.mpr ht_pos]
      have hEt_gt : δ ^ 2 < E t := by
        change δ ^ 2 < (v t - vStar) ^ 2
        rw [← sq_abs (v t - vStar)]
        nlinarith [htS.2, hδ]
      linarith
    · have hbd_Icc : ∀ t ∈ Set.Icc 0 t₁, |v t - vStar| ≤ δ := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ht₁_eq.le
        · by_contra hgt; push Not at hgt
          exact not_le.mpr hlt (csInf_le hS_bdd ⟨ht.1, hgt⟩)
      have hW_anti : AntitoneOn W (Set.Icc 0 t₁) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁)
          (fun t ht ↦ (hW_deriv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hW_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ hW_deriv_nonpos t (interior_subset ht).1 (hbd_Icc t (interior_subset ht)))
      have hW_le : W t₁ ≤ W 0 := hW_anti ⟨le_rfl, ht₁_pos.le⟩ ⟨ht₁_pos.le, le_rfl⟩ ht₁_pos.le
      have hEt₁ : E t₁ = δ ^ 2 := by
        change (v t₁ - vStar) ^ 2 = δ ^ 2; rw [← sq_abs (v t₁ - vStar), ht₁_eq]
      have hE0_le : E 0 ≤ δ ^ 2 := by
        change (v 0 - vStar) ^ 2 ≤ δ ^ 2; rw [← sq_abs (v 0 - vStar)]
        nlinarith [h0, abs_nonneg (v 0 - vStar)]
      have hexp_gt : 1 < Real.exp (2 * μ * t₁) := Real.one_lt_exp_iff.mpr (by positivity)
      have hW0 : W 0 = E 0 := by simp [W]
      have hWt₁ : W t₁ = Real.exp (2 * μ * t₁) * δ ^ 2 := by simp [W, hEt₁]
      nlinarith [sq_pos_of_pos hδ]
  have hW_anti_Ici : AntitoneOn W (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hW_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ hW_deriv_nonpos t (interior_subset ht) (hstay t (interior_subset ht)))
  intro t ht
  have hW_le : W t ≤ (v 0 - vStar) ^ 2 := by
    simpa [W, E] using hW_anti_Ici le_rfl ht ht
  have hsq_le : |v t - vStar| ^ 2 ≤ (|v 0 - vStar| * Real.exp ((lam / 2) * t)) ^ 2 := by
    have hmul_exp : Real.exp (2 * μ * t) * (Real.exp ((lam / 2) * t)) ^ 2 = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      have harg : 2 * μ * t + (2 : ℕ) * ((lam / 2) * t) = 0 := by
        simp only [μ, Nat.cast_ofNat]; ring
      rw [harg, Real.exp_zero]
    have h1 : Real.exp (2 * μ * t) * |v t - vStar| ^ 2 ≤
        Real.exp (2 * μ * t) * (|v 0 - vStar| * Real.exp ((lam / 2) * t)) ^ 2 := by
      calc Real.exp (2 * μ * t) * |v t - vStar| ^ 2
          = W t := by simp [W, E, sq_abs]
        _ ≤ (v 0 - vStar) ^ 2 := hW_le
        _ = |v 0 - vStar| ^ 2 * (Real.exp (2 * μ * t) * (Real.exp ((lam / 2) * t)) ^ 2) := by
            rw [sq_abs, hmul_exp, mul_one]
        _ = Real.exp (2 * μ * t) * (|v 0 - vStar| * Real.exp ((lam / 2) * t)) ^ 2 := by ring
    exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
  exact le_of_sq_le_sq hsq_le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

/-! ### Turnpike Property and Asymptotic Convergence -/

/-- Uniform exponential decay of trajectories starting within `δ` of `vStar` implies the
turnpike property: for every tolerance `ε > 0`, there is a boundary duration `T₀ > 0` such that
every trajectory stays within `ε` of `vStar` on `[T₀, tf - T₀]` for all horizons `tf ≥ 2 * T₀`. -/
theorem turnpike_of_exponential_decay {vStar δ μ : ℝ} {P : (ℝ → ℝ) → Prop}
    (hδ : 0 < δ) (hμ : 0 < μ)
    (hdecay : ∀ v : ℝ → ℝ, P v → |v 0 - vStar| ≤ δ →
      ∀ t ≥ 0, |v t - vStar| ≤ |v 0 - vStar| * Real.exp (-μ * t)) :
    ∀ ε > 0, ∃ T₀ > 0, ∀ tf ≥ 2 * T₀, ∀ v : ℝ → ℝ, P v → |v 0 - vStar| ≤ δ →
      ∀ t ∈ Set.Icc T₀ (tf - T₀), |v t - vStar| ≤ ε := by
  intro ε hε
  set T₀ : ℝ := max 1 (Real.log (δ / ε) / μ)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨T₀, hT₀_pos, fun tf _htf v hPv h0 t ht ↦ ?_⟩
  have hlog_le : Real.log (δ / ε) ≤ μ * T₀ := by
    rw [mul_comm]; exact (div_le_iff₀ hμ).mp (le_max_right _ _)
  have hexp_le : Real.exp (-μ * t) ≤ ε / δ := by
    calc Real.exp (-μ * t)
        ≤ Real.exp (-Real.log (δ / ε)) := Real.exp_le_exp.mpr (by nlinarith [ht.1])
      _ = (Real.exp (Real.log (δ / ε)))⁻¹ := Real.exp_neg _
      _ = (δ / ε)⁻¹ := by rw [Real.exp_log (div_pos hδ hε)]
      _ = ε / δ := inv_div δ ε
  calc |v t - vStar|
      ≤ |v 0 - vStar| * Real.exp (-μ * t) := hdecay v hPv h0 t (le_trans hT₀_pos.le ht.1)
    _ ≤ δ * Real.exp (-μ * t) := mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le
    _ ≤ δ * (ε / δ) := mul_le_mul_of_nonneg_left hexp_le hδ.le
    _ = ε := mul_div_cancel₀ ε hδ.ne'

/-- Exponential decay `|v t - vStar| ≤ |v 0 - vStar| * exp (-μ * t)` with `μ > 0` implies
asymptotic convergence `v(t) → vStar` as `t → +∞`. -/
theorem tendsto_of_exponential_decay {v : ℝ → ℝ} {vStar μ : ℝ} (hμ : 0 < μ)
    (hdecay : ∀ t ≥ 0, |v t - vStar| ≤ |v 0 - vStar| * Real.exp (-μ * t)) :
    Filter.Tendsto v Filter.atTop (nhds vStar) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases h0 : |v 0 - vStar| = 0
  · refine ⟨0, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have hle := hdecay t ht
    rw [h0, zero_mul] at hle
    exact lt_of_le_of_lt hle hε
  · have hc : 0 < |v 0 - vStar| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    refine ⟨max 0 (Real.log (|v 0 - vStar| / (ε / 2)) / μ), fun t ht ↦ ?_⟩
    have hlog_le : Real.log (|v 0 - vStar| / (ε / 2)) ≤ μ * t := by
      rw [mul_comm]; exact (div_le_iff₀ hμ).mp (le_trans (le_max_right _ _) ht)
    have hexp_le : Real.exp (-μ * t) ≤ (ε / 2) / |v 0 - vStar| := by
      calc Real.exp (-μ * t)
          ≤ Real.exp (-Real.log (|v 0 - vStar| / (ε / 2))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (|v 0 - vStar| / (ε / 2))))⁻¹ := Real.exp_neg _
        _ = (|v 0 - vStar| / (ε / 2))⁻¹ := by rw [Real.exp_log (div_pos hc (half_pos hε))]
        _ = (ε / 2) / |v 0 - vStar| := inv_div _ _
    rw [Real.dist_eq]
    calc |v t - vStar|
        ≤ |v 0 - vStar| * Real.exp (-μ * t) := hdecay t (le_trans (le_max_left _ _) ht)
      _ ≤ |v 0 - vStar| * ((ε / 2) / |v 0 - vStar|) := mul_le_mul_of_nonneg_left hexp_le hc.le
      _ = ε / 2 := mul_div_cancel₀ _ hc.ne'
      _ < ε := half_lt_self hε

/-! ### Stable Cruise Equilibrium and Local Exponential Turnpike Theorem -/

/-- Standing regularity and stability hypotheses for a constant-mass cruise speed equilibrium
`vStar > 0` under fixed mass `m > 0` and throttle `πStar ∈ [0, 1]`. -/
def IsStableCruiseEquilibrium (m πStar : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ) (vStar : ℝ) : Prop :=
  0 < m ∧
    πStar ∈ Set.Icc (0 : ℝ) 1 ∧
    0 < vStar ∧
    πStar * Tmax vStar = D m vStar ∧
    (∀ v > 0, cruiseSpeedField m πStar Tmax D v = 0 → v = vStar) ∧
    ContDiffAt ℝ 2 (cruiseSpeedField m πStar Tmax D) vStar ∧
    deriv (cruiseSpeedField m πStar Tmax D) vStar < 0

/-- Expansion of `IsStableCruiseEquilibrium` into its defining conditions. -/
@[simp]
theorem isStableCruiseEquilibrium_iff (m πStar : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ)
    (vStar : ℝ) :
    IsStableCruiseEquilibrium m πStar Tmax D vStar ↔
      0 < m ∧
        πStar ∈ Set.Icc (0 : ℝ) 1 ∧
        0 < vStar ∧
        πStar * Tmax vStar = D m vStar ∧
        (∀ v > 0, cruiseSpeedField m πStar Tmax D v = 0 → v = vStar) ∧
        ContDiffAt ℝ 2 (cruiseSpeedField m πStar Tmax D) vStar ∧
        deriv (cruiseSpeedField m πStar Tmax D) vStar < 0 := by
  rfl

/-- At a stable cruise equilibrium, the cruise speed vector field vanishes. -/
theorem IsStableCruiseEquilibrium.cruiseSpeedField_eq_zero {m πStar vStar : ℝ}
    {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (h : IsStableCruiseEquilibrium m πStar Tmax D vStar) :
    cruiseSpeedField m πStar Tmax D vStar = 0 :=
  (cruiseSpeedField_eq_zero_iff h.1.ne').mpr h.2.2.2.1

/-- At a stable cruise equilibrium, the cruise speed vector field is differentiable with its
`deriv` value. -/
theorem IsStableCruiseEquilibrium.hasDerivAt_cruiseSpeedField {m πStar vStar : ℝ}
    {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (h : IsStableCruiseEquilibrium m πStar Tmax D vStar) :
    HasDerivAt (cruiseSpeedField m πStar Tmax D)
      (deriv (cruiseSpeedField m πStar Tmax D) vStar) vStar :=
  (h.2.2.2.2.2.1.differentiableAt (by norm_num)).hasDerivAt

/-- Local exponential stability and turnpike property for the constant-mass aircraft cruise speed
dynamics `dv/dt = F_v(v)` around a stable cruise equilibrium `vStar`. -/
theorem local_exponential_turnpike_speed {m πStar vStar : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (h : IsStableCruiseEquilibrium m πStar Tmax D vStar) :
    ∃ δ > 0, ∃ μ > 0,
      (∀ v : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt v (cruiseSpeedField m πStar Tmax D (v t)) t) →
        |v 0 - vStar| ≤ δ →
        ∀ t ≥ 0, |v t - vStar| ≤ |v 0 - vStar| * Real.exp (-μ * t)) ∧
      (∀ ε > 0, ∃ T₀ > 0, ∀ tf ≥ 2 * T₀, ∀ v : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt v (cruiseSpeedField m πStar Tmax D (v t)) t) →
        |v 0 - vStar| ≤ δ →
        ∀ t ∈ Set.Icc T₀ (tf - T₀), |v t - vStar| ≤ ε) := by
  set lam : ℝ := deriv (cruiseSpeedField m πStar Tmax D) vStar
  obtain ⟨δ, hδ, hstab⟩ := local_exponential_stability_ode
    h.cruiseSpeedField_eq_zero h.hasDerivAt_cruiseSpeedField h.2.2.2.2.2.2
  set μ : ℝ := -lam / 2
  have hμ : 0 < μ := by simp only [μ]; linarith [h.2.2.2.2.2.2]
  have hdecay : ∀ v : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt v (cruiseSpeedField m πStar Tmax D (v t)) t) →
      |v 0 - vStar| ≤ δ →
      ∀ t ≥ 0, |v t - vStar| ≤ |v 0 - vStar| * Real.exp (-μ * t) := by
    intro v hv h0 t ht
    have hrate : -μ * t = (lam / 2) * t := by simp only [μ]; ring
    rw [hrate]
    exact hstab v hv h0 t ht
  exact ⟨δ, hδ, μ, hμ, hdecay, turnpike_of_exponential_decay hδ hμ hdecay⟩

/-- Under a stable cruise equilibrium, every cruise speed trajectory initialized sufficiently
close to `vStar` converges asymptotically to `vStar` as `t → +∞`. -/
theorem local_asymptotic_stability_speed {m πStar vStar : ℝ} {Tmax : ℝ → ℝ} {D : ℝ → ℝ → ℝ}
    (h : IsStableCruiseEquilibrium m πStar Tmax D vStar) :
    ∃ δ > 0, ∀ v : ℝ → ℝ,
      (∀ t ≥ 0, HasDerivAt v (cruiseSpeedField m πStar Tmax D (v t)) t) →
      |v 0 - vStar| ≤ δ →
      Filter.Tendsto v Filter.atTop (nhds vStar) := by
  obtain ⟨δ, hδ, μ, hμ, hdecay, _⟩ := local_exponential_turnpike_speed h
  exact ⟨δ, hδ, fun v hv h0 ↦ tendsto_of_exponential_decay hμ (hdecay v hv h0)⟩

/-! ### Physical Aircraft Intended-Domain Witness -/

/-- Linearly speed-decreasing maximum thrust model `T_max(v) = 500000 * (1 - v / 1000)`. -/
noncomputable def exampleMaxThrust (v : ℝ) : ℝ := 500000 * (1 - v / 1000)

/-- Definitional unfolding of `exampleMaxThrust`. -/
theorem exampleMaxThrust_def : exampleMaxThrust = fun v ↦ 500000 * (1 - v / 1000) := by rfl

/-- Pointwise evaluation of `exampleMaxThrust`. -/
@[simp]
theorem exampleMaxThrust_apply (v : ℝ) : exampleMaxThrust v = 500000 * (1 - v / 1000) := by rfl

/-- Quadratic parasitic plus weight-proportional drag polar
`D(m, v) = (1 / 2) * v ^ 2 + (6 / 5) * m`. -/
noncomputable def exampleDrag (m v : ℝ) : ℝ := (1 / 2) * v ^ 2 + (6 / 5) * m

/-- Definitional unfolding of `exampleDrag`. -/
theorem exampleDrag_def : exampleDrag = fun m v ↦ (1 / 2) * v ^ 2 + (6 / 5) * m := by rfl

/-- Pointwise evaluation of `exampleDrag`. -/
@[simp]
theorem exampleDrag_apply (m v : ℝ) : exampleDrag m v = (1 / 2) * v ^ 2 + (6 / 5) * m := by rfl

/-- A 150-ton commercial cruise aircraft at throttle `1 / 2` with `exampleMaxThrust` and
`exampleDrag` satisfies all hypotheses of `IsStableCruiseEquilibrium` at `vStar = 200` m/s. -/
theorem isStableCruiseEquilibrium_example :
    IsStableCruiseEquilibrium 150000 (1 / 2) exampleMaxThrust exampleDrag 200 := by
  rw [isStableCruiseEquilibrium_iff]
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [exampleMaxThrust_apply, exampleDrag_apply]; norm_num
  · intro v hv hzero
    rw [cruiseSpeedField_eq_zero_iff (by norm_num)] at hzero
    simp only [exampleMaxThrust_apply, exampleDrag_apply] at hzero
    rcases mul_eq_zero.mp (show (v - 200) * (v + 700) = 0 by linarith) with h1 | h2 <;> linarith
  · have hfn : cruiseSpeedField 150000 (1 / 2) exampleMaxThrust exampleDrag =
        fun v : ℝ ↦ ((1 / 2 : ℝ) * (500000 * (1 - v / 1000)) -
          ((1 / 2) * v ^ 2 + (6 / 5) * 150000)) / 150000 := by
      ext v; simp only [cruiseSpeedField_apply, exampleMaxThrust_apply, exampleDrag_apply]
    rw [hfn]
    have hc : ContDiff ℝ 2 (fun v : ℝ ↦
        ((1 / 2 : ℝ) * (500000 * (1 - v / 1000)) -
          ((1 / 2) * v ^ 2 + (6 / 5) * 150000)) / 150000) :=
      (((contDiff_const.mul (contDiff_const.mul
        (contDiff_const.sub (contDiff_id.div_const 1000)))).sub
        ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const)).div_const 150000)
    exact hc.contDiffAt
  · have hT : HasDerivAt exampleMaxThrust (-500) 200 := by
      rw [exampleMaxThrust_def]
      have h1 : HasDerivAt (fun v : ℝ ↦ 1 - v / 1000) (-(1 / 1000)) 200 :=
        ((hasDerivAt_id (200 : ℝ)).div_const 1000).const_sub 1
      convert h1.const_mul 500000 using 1; norm_num
    have hD : HasDerivAt (exampleDrag 150000) 200 200 := by
      have hfn : exampleDrag 150000 = fun v : ℝ ↦ (1 / 2) * v ^ 2 + (6 / 5) * 150000 := by
        ext v; simp [exampleDrag_apply]
      rw [hfn]
      have h1 : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) 200 200 := by
        convert ((hasDerivAt_id' (200 : ℝ)).pow 2).const_mul (1 / 2 : ℝ) using 1
        norm_num
      exact h1.add_const ((6 / 5 : ℝ) * 150000)
    exact deriv_cruiseSpeedField_neg_of_signs (by norm_num) (by norm_num) hT hD
      (by norm_num) (by norm_num)

/-- Non-vacuity of `IsStableCruiseEquilibrium` on a non-degenerate physical cruise model. -/
theorem exists_isStableCruiseEquilibrium_witness :
    ∃ (m πStar vStar : ℝ) (Tmax : ℝ → ℝ) (D : ℝ → ℝ → ℝ),
      IsStableCruiseEquilibrium m πStar Tmax D vStar :=
  ⟨150000, 1 / 2, 200, exampleMaxThrust, exampleDrag, isStableCruiseEquilibrium_example⟩

/-- Direct instantiation of the local exponential turnpike theorem on the benchmark physical
cruise aircraft model. -/
theorem example_local_exponential_turnpike :
    ∃ δ > 0, ∃ μ > 0,
      (∀ v : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt v
          (cruiseSpeedField 150000 (1 / 2) exampleMaxThrust exampleDrag (v t)) t) →
        |v 0 - 200| ≤ δ →
        ∀ t ≥ 0, |v t - 200| ≤ |v 0 - 200| * Real.exp (-μ * t)) ∧
      (∀ ε > 0, ∃ T₀ > 0, ∀ tf ≥ 2 * T₀, ∀ v : ℝ → ℝ,
        (∀ t ≥ 0, HasDerivAt v
          (cruiseSpeedField 150000 (1 / 2) exampleMaxThrust exampleDrag (v t)) t) →
        |v 0 - 200| ≤ δ →
        ∀ t ∈ Set.Icc T₀ (tf - T₀), |v t - 200| ≤ ε) :=
  local_exponential_turnpike_speed isStableCruiseEquilibrium_example

end Papers.arxiv_2509_00972
