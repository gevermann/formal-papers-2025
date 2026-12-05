module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.EulerConvergence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Continuous Convergence of Forward-Euler + Trapezoidal Approximation

Convergence in `PreyPredatorSpace` of the Forward-Euler + Trapezoidal discretization under
continuity alone (`ContinuousOn B_tilde (Ici 0)` and `ContinuousOn μ_B (Ici 0)`), without
assuming piecewise smoothness of `B_tilde` or `μ_B`, proved via Weierstrass polynomial
approximation, additive Volterra Grönwall stability of characteristic solutions, black-box
`O(h)` convergence for polynomial rates, and discrete perturbation stability.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped Polynomial Topology

/-! ## Polynomial Approximation and Additive Volterra Grönwall -/

private noncomputable def clamp0 (τ_max τ : ℝ) : ℝ := max 0 (min τ_max τ)

private lemma clamp0_mem {τ_max : ℝ} (hτ : 0 ≤ τ_max) (τ : ℝ) :
    clamp0 τ_max τ ∈ Icc 0 τ_max :=
  ⟨le_max_left 0 _, max_le hτ (min_le_left τ_max τ)⟩

private lemma clamp0_eq {τ_max τ : ℝ} (hτ : τ ∈ Icc 0 τ_max) : clamp0 τ_max τ = τ := by
  rw [clamp0, min_eq_right hτ.2, max_eq_right hτ.1]

private lemma continuous_clamp0 (τ_max : ℝ) : Continuous (clamp0 τ_max) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma exists_poly_clamped_approx {τ_max M_f δ : ℝ} {f : ℝ → ℝ}
    (hτ : 0 ≤ τ_max) (hf : ContinuousOn f (Ici 0)) (hδ : 0 < δ)
    (hf_bdd : ∀ τ ∈ Icc 0 τ_max, |f τ| ≤ M_f) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ IsPiecewiseSmoothOn g 0 τ_max ∧
      (∀ τ : ℝ, |g τ| ≤ M_f + δ) ∧ (∀ τ ∈ Icc 0 τ_max, |f τ - g τ| ≤ δ) := by
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn 0 τ_max f (hf.mono Icc_subset_Ici_self) δ hδ
  let g : ℝ → ℝ := fun τ ↦ p.eval (clamp0 τ_max τ)
  have hg_cont : Continuous g := p.continuous.comp (continuous_clamp0 τ_max)
  have hg_eq : EqOn g (fun τ ↦ p.eval τ) (Icc 0 τ_max) := fun τ hτm ↦ by
    dsimp [g]; rw [clamp0_eq hτm]
  have hp_sm : ContDiff ℝ 1 (fun τ : ℝ ↦ p.eval τ) := by
    simpa [Polynomial.aeval_def] using p.contDiff_aeval (𝕜 := ℝ) 1
  have hg_sm : IsPiecewiseSmoothOn g 0 τ_max :=
    IsPiecewiseSmoothOn.of_contDiffOn (hp_sm.contDiffOn.congr hg_eq)
  refine ⟨g, hg_cont.continuousOn, hg_sm, fun τ ↦ ?_, fun τ hτm ↦ ?_⟩
  · set σ := clamp0 τ_max τ; have hσ : σ ∈ Icc 0 τ_max := clamp0_mem hτ τ
    have h3 : |g τ| ≤ δ + M_f := by
      simpa only [g, σ, sub_zero] using (abs_sub_le (p.eval σ) (f σ) 0).trans
        (add_le_add (hp σ hσ).le (by simpa only [sub_zero] using hf_bdd σ hσ))
    linarith
  · rw [hg_eq hτm, abs_sub_comm]; exact (hp τ hτm).le

private lemma le_mul_exp_of_volterra_integral_le {T_s A L M : ℝ} {g : ℝ → ℝ}
    (hT : 0 ≤ T_s) (_hA : 0 ≤ A) (hL : 0 ≤ L) (hg_bdd : ∀ t ∈ Icc 0 T_s, g t ≤ M)
    (hg_int : IntervalIntegrable g volume 0 T_s)
    (hvolt : ∀ t ∈ Icc 0 T_s, g t ≤ A + L * ∫ s in 0..t, g s) :
    ∀ t ∈ Icc 0 T_s, g t ≤ A * Real.exp (L * t) := by
  have hiter (n : ℕ) : ∀ t ∈ Icc 0 T_s,
      g t ≤ A * ∑ k ∈ Finset.range n, (L * t) ^ k / (Nat.factorial k : ℝ) +
        M * ((L * t) ^ n / (Nat.factorial n : ℝ)) := by
    induction n with
    | zero => intro t ht; simpa using hg_bdd t ht
    | succ n ih =>
      intro t ht
      let c : ℕ → ℝ := fun k ↦ A * (L ^ k / (Nat.factorial k : ℝ))
      let d : ℝ := M * (L ^ n / (Nat.factorial n : ℝ))
      let ub : ℝ → ℝ := fun s ↦ (∑ k ∈ Finset.range n, c k * s ^ k) + d * s ^ n
      have hg_t : IntervalIntegrable g volume 0 t :=
        hg_int.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hT]; exact ht))
      have hub_int : IntervalIntegrable ub volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      have hpoint : ∀ s ∈ Icc 0 t, g s ≤ ub s := fun s hs ↦ by
        refine (ih s ⟨hs.1, hs.2.trans ht.2⟩).trans_eq ?_
        dsimp [ub, c, d]; rw [Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
        · rw [mul_pow]; ring
      have hint_p (k : ℕ) : ∫ s in 0..t, s ^ k = t ^ (k + 1) / ((k : ℝ) + 1) := by
        have hpow (m : ℕ) (s : ℝ) :
            HasDerivAt (fun ξ : ℝ ↦ ξ ^ (m + 1)) (((m : ℝ) + 1) * s ^ m) s := by
          induction m with
          | zero => simpa using hasDerivAt_id' s
          | succ j ihj =>
            exact ((ihj.mul (hasDerivAt_id' s)).congr_deriv (by
              change ((j : ℝ) + 1) * s ^ j * s + s ^ (j + 1) * 1 =
                (((j + 1 : ℕ) : ℝ) + 1) * s ^ (j + 1)
              rw [pow_succ]; push_cast; ring)).congr_of_eventuallyEq
              (Eventually.of_forall fun ξ ↦ pow_succ ξ (j + 1))
        have hd : ∀ s ∈ uIcc 0 t,
            HasDerivAt (fun ξ : ℝ ↦ ξ ^ (k + 1) / ((k : ℝ) + 1)) (s ^ k) s := fun s _ ↦
          ((hpow k s).div_const ((k : ℝ) + 1)).congr_deriv (mul_div_cancel_left₀ _ (by positivity))
        simpa only [zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero] using
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
      have hint_sum (N : ℕ) : ∫ s in 0..t, ∑ k ∈ Finset.range N, c k * s ^ k =
          ∑ k ∈ Finset.range N, c k * (t ^ (k + 1) / ((k : ℝ) + 1)) := by
        induction N with
        | zero => simp
        | succ m ihm =>
          simp only [Finset.sum_range_succ]
          rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t), ihm,
            intervalIntegral.integral_const_mul, hint_p m]
      have hint_ub : ∫ s in 0..t, ub s =
          (∑ k ∈ Finset.range n, c k * (t ^ (k + 1) / ((k : ℝ) + 1))) +
            d * (t ^ (n + 1) / ((n : ℝ) + 1)) := by
        dsimp [ub]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 t)
          (Continuous.intervalIntegrable (by fun_prop) 0 t), hint_sum n,
          intervalIntegral.integral_const_mul, hint_p n]
      refine ((hvolt t ht).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((intervalIntegral.integral_mono_on ht.1 hg_t hub_int hpoint).trans_eq hint_ub)
        hL))).trans_eq ?_
      have hterm (k : ℕ) : L * (L ^ k / (Nat.factorial k : ℝ) * (t ^ (k + 1) / ((k : ℝ) + 1))) =
          (L * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
        have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]; push_cast; field_simp; ring
      have hrhs_eq : A * ∑ k ∈ Finset.range (n + 1), (L * t) ^ k / (Nat.factorial k : ℝ) +
          M * ((L * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) =
          A + (A * ∑ k ∈ Finset.range n, (L * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) +
            M * ((L * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))) := by
        rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          mul_add, mul_one]; ring
      have hs1 : (∑ k ∈ Finset.range n, L * (c k * (t ^ (k + 1) / ((k : ℝ) + 1)))) =
          ∑ k ∈ Finset.range n, A * ((L * t) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
        Finset.sum_congr rfl fun k _ ↦ by dsimp [c]; rw [← hterm k]; ring
      rw [hrhs_eq, mul_add, Finset.mul_sum, Finset.mul_sum, hs1]
      dsimp [d]; rw [← hterm n]; ring
  intro t ht
  have hsum : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (L * t) ^ k / (Nat.factorial k : ℝ))
      atTop (𝓝 (Real.exp (L * t))) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp (L * t)).tendsto_sum_nat
  have htail : Tendsto (fun n ↦ M * ((L * t) ^ n / (Nat.factorial n : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (L * t)).const_mul M
  exact ge_of_tendsto (by simpa using (hsum.const_mul A).add htail)
    (Eventually.of_forall fun n ↦ hiter n t ht)

/-! ## Exact Solution Continuity Dependence and Full `[0, T_1]` Existence -/

private lemma exists_yNorm_bound_at_zero
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 ≤ T_1)
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {R_sol : ℝ} (hR : ∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol ∧ |u t 0| ≤ R_sol ∧
      (∫ τ in Ici 0, |u t τ|) ≤ R_sol) :
    |x₀| + (∫ τ in Ici 0, |u₀ τ|) ≤ 2 * R_sol := by
  have h0 := hR 0 ⟨le_rfl, hT⟩
  have hu_eq : (∫ τ in Ici 0, |u₀ τ|) = ∫ τ in Ici 0, |u 0 τ| :=
    setIntegral_congr_fun measurableSet_Ici fun τ hτ ↦ by rw [hsol.predator_init hτ]
  rw [← hsol.prey_init, hu_eq]; linarith [h0.1, h0.2.2]

private lemma integral_abs_Ici_cohort_le {τ_0max t : ℝ} {w g_ren g_ini : ℝ → ℝ}
    (hτ0 : 0 ≤ τ_0max) (ht : 0 ≤ t) (hw_int : IntegrableOn w (Ici 0) volume)
    (hw_supp : ∀ τ, maxAge τ_0max t < τ → w τ = 0) (hg_ren : IntervalIntegrable g_ren volume 0 t)
    (hg_ini : IntervalIntegrable g_ini volume 0 τ_0max)
    (hren : ∀ t₀ ∈ Ioo 0 t, |w (t - t₀)| ≤ g_ren t₀)
    (hini : ∀ τ₀ ∈ Icc 0 τ_0max, |w (t + τ₀)| ≤ g_ini τ₀) :
    (∫ τ in Ici 0, |w τ|) ≤ (∫ t₀ in 0..t, g_ren t₀) + ∫ τ₀ in 0..τ_0max, g_ini τ₀ := by
  let aw : ℝ → ℝ := fun τ ↦ |w τ|; have haw : IntegrableOn aw (Ici 0) volume := hw_int.norm
  have hmax : 0 ≤ τ_0max + t := add_nonneg hτ0 ht
  have hdisj : Disjoint (Icc 0 (τ_0max + t)) (Ioi (τ_0max + t)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have htail : ∫ τ in Ioi (τ_0max + t), aw τ = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun τ hτ ↦ by
      dsimp [aw]; rw [hw_supp τ (by rwa [maxAge_apply]), abs_zero] : EqOn aw 0 _)]; simp
  have h1 : IntervalIntegrable aw volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr (haw.mono_set fun _ hx ↦ hx.1.le)
  have h2 : IntervalIntegrable aw volume t (τ_0max + t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (haw.mono_set fun _ hx ↦ ht.trans hx.1.le)
  have hIcc : ∫ τ in Ici 0, aw τ = ∫ τ in 0..(τ_0max + t), aw τ := by
    rw [← Icc_union_Ioi_eq_Ici hmax, setIntegral_union hdisj measurableSet_Ioi
      (haw.mono_set Icc_subset_Ici_self) (haw.mono_set (Ioi_subset_Ici hmax)), htail, add_zero,
      intervalIntegral.integral_of_le hmax, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hsub : ∫ t₀ in 0..t, aw (t - t₀) = ∫ τ in 0..t, aw τ := by
    rw [intervalIntegral.integral_comp_sub_left aw t, sub_self, sub_zero]
  have hadd : ∫ τ₀ in 0..τ_0max, aw (t + τ₀) = ∫ τ in t..(τ_0max + t), aw τ := by
    rw [intervalIntegral.integral_comp_add_left aw t, add_zero, add_comm t τ_0max]
  rw [show (∫ τ in Ici 0, |w τ|) = (∫ t₀ in 0..t, |w (t - t₀)|) + ∫ τ₀ in 0..τ_0max, |w (t + τ₀)|
    from hIcc.trans ((intervalIntegral.integral_add_adjacent_intervals h1 h2).symm.trans
      (congrArg₂ (· + ·) hsub.symm hadd.symm))]
  refine add_le_add (intervalIntegral.integral_mono_on_of_le_Ioo ht ?_ hg_ren hren)
    (intervalIntegral.integral_mono_on hτ0 ?_ hg_ini hini)
  · simpa [aw, sub_self, sub_zero] using (h1.comp_sub_left t).symm
  · simpa [aw, sub_self, add_sub_cancel_right] using h2.comp_add_left t

private lemma abs_sub_le_integral_of_hasDerivAt {f f' g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf_cont : ContinuousOn f (Icc 0 t)) (hf' : ∀ s ∈ Ioo 0 t, HasDerivAt f (f' s) s)
    (hg : IntervalIntegrable g volume 0 t) (hle : ∀ s ∈ Ioo 0 t, |f' s| ≤ g s) :
    |f t - f 0| ≤ ∫ s in 0..t, g s := by
  have hres : volume.restrict (Ioc 0 t) = volume.restrict (Ioo 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  have hg_ioo : Integrable g (volume.restrict (Ioo 0 t)) := by
    rw [← hres]; exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg
  have hf'_meas := (aestronglyMeasurable_deriv f (volume.restrict (Ioo 0 t))).congr
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ (hf' s hs).deriv)
  have hf'_ioo := hg_ioo.norm.mono' hf'_meas
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact (hle s hs).trans (le_abs_self _))
  have hf'_int : IntervalIntegrable f' volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    change Integrable f' (volume.restrict (Ioc 0 t)); rwa [hres]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hf_cont hf' hf'_int]
  exact (intervalIntegral.abs_integral_le_integral_abs ht).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo ht hf'_int.abs hg hle)

private lemma abs_deathRate_sub_x_le {g μ_M ρ ν τ_star R : ℝ} {μ_B : ℝ → ℝ}
    {x₁ x₂ τ : ℝ} (hx₁ : |x₁| ≤ R) (hx₂ : |x₂| ≤ R) :
    |deathRate g μ_M ρ ν τ_star μ_B x₁ τ - deathRate g μ_M ρ ν τ_star μ_B x₂ τ| ≤
      (|g| + |μ_M| * |ρ| * Real.exp (|ρ| * R)) * |x₁ - x₂| := by
  rw [deathRate_apply, deathRate_apply]
  set φ := smoothJuvenileIndicator ν τ_star τ
  have h1 : |g * (x₁ - x₂) * φ| ≤ |g| * |x₁ - x₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (smoothJuvenileIndicator_nonneg _ _ _)]
    exact mul_le_of_le_one_right (by positivity) (smoothJuvenileIndicator_le_one _ _ _)
  have h2 : |μ_M * (Real.exp (-ρ * x₁) - Real.exp (-ρ * x₂))| ≤
      |μ_M| * |ρ| * Real.exp (|ρ| * R) * |x₁ - x₂| := by
    have hz₁ : -ρ * x₁ ≤ |ρ| * R := (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx₁ (abs_nonneg _))
    have hz₂ : -ρ * x₂ ≤ |ρ| * R := (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx₂ (abs_nonneg _))
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (abs_exp_sub_le hz₁ hz₂) (abs_nonneg _)).trans_eq ?_
    rw [show -ρ * x₁ - -ρ * x₂ = (-ρ) * (x₁ - x₂) by ring, abs_mul, abs_neg]; ring
  rw [show g * x₁ * φ + μ_B τ + μ_M * Real.exp (-ρ * x₁) -
    (g * x₂ * φ + μ_B τ + μ_M * Real.exp (-ρ * x₂)) =
    g * (x₁ - x₂) * φ + μ_M * (Real.exp (-ρ * x₁) - Real.exp (-ρ * x₂)) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_birthRate_sub_B_le {k ζ ν τ_star R : ℝ} {B₁ B₂ : ℝ → ℝ} {x_v τ : ℝ}
    (hx : |x_v| ≤ R) :
    |birthRate k ζ ν τ_star B₁ x_v τ - birthRate k ζ ν τ_star B₂ x_v τ| ≤
      (1 + Real.exp (|ζ| * R)) * |B₁ τ - B₂ τ| := by
  rw [birthRate_apply, birthRate_apply, show
    (k * x_v * smoothAdultIndicator ν τ_star τ + B₁ τ * (1 - Real.exp (-ζ * x_v))) -
    (k * x_v * smoothAdultIndicator ν τ_star τ + B₂ τ * (1 - Real.exp (-ζ * x_v))) =
    (1 - Real.exp (-ζ * x_v)) * (B₁ τ - B₂ τ) by ring, abs_mul]
  have hex : |1 - Real.exp (-ζ * x_v)| ≤ 1 + Real.exp (|ζ| * R) :=
    (abs_sub 1 _).trans (by
      rw [abs_one, abs_of_pos (Real.exp_pos _)]
      refine add_le_add le_rfl (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_))
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  exact mul_le_mul_of_nonneg_right hex (abs_nonneg _)

private lemma exact_perturbation_mort_diff
    {g μ_M ρ ν τ_star T_1 τ_max M_μB R E_max L_d δ T_p : ℝ}
    {μ_B μ_p x x_p D : ℝ → ℝ}
    (hTp_nn : 0 ≤ T_p) (hTp_le : T_p ≤ T_1)
    (hLd_nn : 0 ≤ L_d) (hδ_nn : 0 ≤ δ) (hE_eq : E_max = Real.exp ((|g| * R + (M_μB + 1) +
      |μ_M| * Real.exp (|ρ| * R)) * T_1))
    (hLd_eq : L_d = |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R))
    (hμB_cont : ContinuousOn μ_B (Ici 0)) (hμp_cont : ContinuousOn μ_p (Ici 0))
    (hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_μB + 1)
    (hμp_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_p τ| ≤ M_μB + 1)
    (hμ_diff : ∀ τ ∈ Icc 0 τ_max, |μ_B τ - μ_p τ| ≤ δ)
    (hx_cont : ContinuousOn x (Icc 0 T_p)) (hxp_cont : ContinuousOn x_p (Icc 0 T_p))
    (hx_bdd : ∀ s ∈ Icc 0 T_p, |x s| ≤ R) (hxp_bdd : ∀ s ∈ Icc 0 T_p, |x_p s| ≤ R)
    (hxD : ∀ s, |x s - x_p s| ≤ D s) (hD_nn : ∀ s, 0 ≤ D s)
    (hD_iv : IntervalIntegrable D volume 0 T_p)
    {a_l b_l : ℝ} (ha : 0 ≤ a_l) (hab : a_l ≤ b_l) (hb : b_l ≤ T_p) (α : ℝ → ℝ)
    (hα_cont : ContinuousOn α (Icc a_l b_l)) (hα_mem : ∀ s ∈ Icc a_l b_l, α s ∈ Icc 0 τ_max) :
    Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) ≤ E_max ∧
      Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s)) ≤ E_max ∧
      |Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) -
        Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s))| ≤
        E_max * (L_d * (∫ s in 0..b_l, D s) + T_1 * δ) := by
  let M_μ : ℝ := |g| * R + (M_μB + 1) + |μ_M| * Real.exp (|ρ| * R)
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx_bdd 0 ⟨le_rfl, hTp_nn⟩)
  have hMμB : 0 ≤ M_μB + 1 := (abs_nonneg _).trans (hμp_bdd 0 ⟨le_rfl,
    (hα_mem a_l ⟨le_rfl, hab⟩).1.trans (hα_mem a_l ⟨le_rfl, hab⟩).2⟩)
  have hMμ_nn : 0 ≤ M_μ := by positivity
  have hsubP : Icc a_l b_l ⊆ Icc 0 T_p := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hb⟩
  have hbd_int {μ' x' : ℝ → ℝ} (hμ'c : ContinuousOn μ' (Ici 0))
      (hμ'b : ∀ τ ∈ Icc 0 τ_max, |μ' τ| ≤ M_μB + 1)
      (hx'c : ContinuousOn x' (Icc 0 T_p)) (hx'b : ∀ s ∈ Icc 0 T_p, |x' s| ≤ R) :
      (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ' (x' s) (α s)) ≤ M_μ * T_1 := by
    have hqc := ((continuousOn_const.mul (hx'c.mono hsubP)).mul
      ((contDiff_smoothJuvenileIndicator ν τ_star (n := 0)).continuous.comp_continuousOn
        hα_cont)).add (hμ'c.comp hα_cont fun s hs ↦ (hα_mem s hs).1) |>.add
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hx'c.mono hsubP)))) |>.congr
        fun _ _ ↦ deathRate_apply g μ_M ρ ν τ_star μ' _ _
    refine (neg_le_abs _).trans ((intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab (hqc.intervalIntegrable_of_Icc hab).abs
        intervalIntegrable_const fun s hs ↦
          deathRate_bound hμ'b (hx'b s (hsubP hs)) (hα_mem s hs)).trans ?_))
    rw [intervalIntegral.integral_const, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by linarith [hb, hTp_le]) hMμ_nn).trans_eq (mul_comm _ _)
  have hI₁ := hbd_int hμB_cont hμB_bdd hx_cont hx_bdd
  have hI₂ := hbd_int hμp_cont hμp_bdd hxp_cont hxp_bdd
  have hint_dr {μ' x' : ℝ → ℝ} (hμ'c : ContinuousOn μ' (Ici 0))
      (hx'c : ContinuousOn x' (Icc 0 T_p)) :
      IntervalIntegrable (fun s ↦ deathRate g μ_M ρ ν τ_star μ' (x' s) (α s))
        volume a_l b_l :=
    deathRate_intervalIntegrable g μ_M ρ ν τ_star hab (hx'c.mono hsubP) hα_cont
      (fun s hs ↦ (hα_mem s hs).1) hμ'c
  have hq₁ := hint_dr hμB_cont hx_cont; have hq₂ := hint_dr hμp_cont hxp_cont
  have hD_ab := hD_iv.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hTp_nn]; exact hsubP)
  have hD_b := hD_iv.mono_set (uIcc_subset_uIcc_left (by
    rw [uIcc_of_le hTp_nn]; exact ⟨ha.trans hab, hb⟩))
  have hexp_sub := abs_exp_sub_le hI₁ hI₂
  rw [hE_eq]
  refine ⟨Real.exp_le_exp.mpr hI₁, Real.exp_le_exp.mpr hI₂, hexp_sub.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [neg_sub_neg, ← intervalIntegral.integral_sub hq₂ hq₁]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab (hq₂.sub hq₁).abs
      ((hD_ab.const_mul L_d).add (intervalIntegrable_const (c := δ))) fun s hs ↦ ?_).trans ?_)
  · rw [abs_sub_comm, show deathRate g μ_M ρ ν τ_star μ_B (x s) (α s) -
        deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s) =
        (deathRate g μ_M ρ ν τ_star μ_B (x s) (α s) -
          deathRate g μ_M ρ ν τ_star μ_B (x_p s) (α s)) + (μ_B (α s) - μ_p (α s))
        by rw [deathRate_apply, deathRate_apply, deathRate_apply]; ring]
    have h_dx := hLd_eq ▸ abs_deathRate_sub_x_le (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν)
      (τ_star := τ_star) (μ_B := μ_B) (τ := α s) (hx_bdd s (hsubP hs)) (hxp_bdd s (hsubP hs))
    exact (abs_add_le _ _).trans (add_le_add (h_dx.trans
      (mul_le_mul_of_nonneg_left (hxD s) hLd_nn)) (hμ_diff (α s) (hα_mem s hs)))
  · rw [intervalIntegral.integral_add (hD_ab.const_mul L_d) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    have hD_mono := intervalIntegral.integral_mono_interval ha hab le_rfl
      (Eventually.of_forall hD_nn) hD_b
    exact (add_le_add (mul_le_mul_of_nonneg_left hD_mono hLd_nn)
      (mul_le_mul_of_nonneg_right (by linarith [hb, hTp_le] : b_l - a_l ≤ T_1) hδ_nn)).trans_eq
      (by ring)

private lemma exact_perturbation_u_l1_diff
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max T_p R_sol E_max L_d δ C_u C_uδ : ℝ}
    {B_tilde μ_B B_p μ_p u₀ x x_p D : ℝ → ℝ} {u u_p : ℝ → ℝ → ℝ}
    (hτ0 : 0 ≤ τ_0max) (hTp_nn : 0 ≤ T_p) (hTp_le : T_p ≤ T_1)
    (hRsol_nn : 0 ≤ R_sol) (hE_nn : 0 ≤ E_max) (hLd_nn : 0 ≤ L_d) (hδ_nn : 0 ≤ δ)
    (hCu_eq : C_u = E_max * (1 + T_1 * R_sol * L_d + L_d * ∫ τ₀ in 0..τ_0max, |u₀ τ₀|))
    (hCuδ_eq : C_uδ = E_max * (T_1 * R_sol + ∫ τ₀ in 0..τ_0max, |u₀ τ₀|) * T_1)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hu₀_iv : IntervalIntegrable (fun τ₀ ↦ |u₀ τ₀|) volume 0 τ_0max)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) (hμp_cont : ContinuousOn μ_p (Ici 0))
    (hsol_res : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_tilde μ_B u₀ x u)
    (hsol_p : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_p μ_p u₀ x_p u_p)
    (hu_bdd : ∀ t ∈ Icc 0 T_p, |u t 0| ≤ R_sol)
    (hD_nn : ∀ s, 0 ≤ D s) (hD_iv : IntervalIntegrable D volume 0 T_p)
    (huD : ∀ s, |u s 0 - u_p s 0| ≤ D s)
    (hmort : ∀ {a_l b_l : ℝ}, 0 ≤ a_l → a_l ≤ b_l → b_l ≤ T_p → ∀ (α : ℝ → ℝ),
      ContinuousOn α (Icc a_l b_l) → (∀ s ∈ Icc a_l b_l, α s ∈ Icc 0 (maxAge τ_0max T_1)) →
      Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) ≤ E_max ∧
        Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s)) ≤ E_max ∧
        |Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) -
          Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s))| ≤
          E_max * (L_d * (∫ s in 0..b_l, D s) + T_1 * δ))
    {t : ℝ} (ht : t ∈ Icc 0 T_p) :
    (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤ C_u * (∫ s in 0..t, D s) + C_uδ * δ := by
  have hD_t : IntervalIntegrable D volume 0 t :=
    hD_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hTp_nn]; exact ht))
  set J := ∫ s in 0..t, D s
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hD_nn s
  have hcohort : (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤
      (∫ t₀ in 0..t, (E_max * D t₀ + R_sol * (E_max * (L_d * J + T_1 * δ)))) +
        ∫ τ₀ in 0..τ_0max, E_max * (L_d * J + T_1 * δ) * |u₀ τ₀| := by
    refine integral_abs_Ici_cohort_le hτ0 ht.1
      ((hsol_res.integrableOn ht).sub (hsol_p.integrableOn ht))
      (fun τ hτ ↦ by rw [predator_eq_zero_of_gt_maxAge hsol_res hμB_cont hτ0 hu₀_supp ht hτ,
        predator_eq_zero_of_gt_maxAge hsol_p hμp_cont hτ0 hu₀_supp ht hτ, sub_zero])
      ((hD_t.const_mul E_max).add intervalIntegrable_const)
      (hu₀_iv.const_mul (E_max * (L_d * J + T_1 * δ))) ?_ ?_
    · intro t₀ ht₀
      rw [renewalCohort_eq_exp hsol_res hμB_cont ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ ⟨ht₀.2.le, ht.2⟩,
        renewalCohort_eq_exp hsol_p hμp_cont ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ ⟨ht₀.2.le, ht.2⟩]
      obtain ⟨_, hexp₂_le, hexp_diff⟩ := hmort ht₀.1.le ht₀.2.le ht.2 (fun s ↦ s - t₀)
        (continuousOn_id.sub continuousOn_const) fun s hs ↦
          ⟨sub_nonneg.mpr hs.1, by rw [maxAge_apply]; linarith [hs.2, ht.2, hTp_le, hτ0, ht₀.1]⟩
      set e₁ := Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_B (x s) (s - t₀))
      set e₂ := Real.exp (-∫ s in t₀..t, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (s - t₀))
      rw [show u t₀ 0 * e₁ - u_p t₀ 0 * e₂ = (u t₀ 0 - u_p t₀ 0) * e₂ + u t₀ 0 * (e₁ - e₂)
        by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, mul_comm, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul hexp₂_le (huD t₀) (abs_nonneg _) hE_nn
      · rw [abs_mul]
        exact mul_le_mul (hu_bdd t₀ ⟨ht₀.1.le, ht₀.2.le.trans ht.2⟩) hexp_diff (abs_nonneg _)
          hRsol_nn
    · intro τ₀ hτ₀
      rw [initialCohort_eq_exp hsol_res hμB_cont hτ₀.1 ht,
        initialCohort_eq_exp hsol_p hμp_cont hτ₀.1 ht, ← mul_sub, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmort le_rfl ht.1 ht.2 (fun s ↦ s + τ₀)
        (continuousOn_id.add continuousOn_const) fun s hs ↦
          ⟨add_nonneg hs.1 hτ₀.1, by rw [maxAge_apply]; linarith [hs.2, ht.2, hTp_le, hτ₀.2]⟩).2.2
        (abs_nonneg _)
  refine hcohort.trans ?_
  rw [intervalIntegral.integral_add (hD_t.const_mul E_max) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  have hT_nn : 0 ≤ T_1 := ht.1.trans (ht.2.trans hTp_le)
  have hmul_t := mul_le_mul_of_nonneg_right (ht.2.trans hTp_le)
    (by positivity : 0 ≤ R_sol * (E_max * (L_d * J + T_1 * δ)))
  rw [hCu_eq, hCuδ_eq]; linarith

private lemma exact_perturbation_x_diff
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max T_p R C_u C_uδ C_x C_x' C_xδ δ : ℝ}
    {B_tilde μ_B B_p μ_p u₀ x x_p D : ℝ → ℝ} {u u_p : ℝ → ℝ → ℝ}
    (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max) (hTp_nn : 0 ≤ T_p) (hTp_le : T_p ≤ T_1)
    (hR_nn : 0 ≤ R) (hCu_nn : 0 ≤ C_u) (hCuδ_nn : 0 ≤ C_uδ) (hδ_nn : 0 ≤ δ)
    (hCx_eq : C_x = |r| + 4 * |a| * R + 2 * max |s| |b| * R)
    (hCx'_eq : C_x' = C_x * (1 + T_1 * C_u)) (hCxδ_eq : C_xδ = C_x * T_1 * C_uδ)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hμB_cont : ContinuousOn μ_B (Ici 0)) (hμp_cont : ContinuousOn μ_p (Ici 0))
    (hsol_res : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_tilde μ_B u₀ x u)
    (hsol_p : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_p μ_p u₀ x_p u_p)
    (hx_cont : ContinuousOn x (Icc 0 T_p)) (hxp_cont : ContinuousOn x_p (Icc 0 T_p))
    (hx_bdd : ∀ σ ∈ Icc 0 T_p, |x σ| ≤ R ∧ (∫ τ in Ici 0, |u σ τ|) ≤ R)
    (hxp_bdd : ∀ σ ∈ Icc 0 T_p, |x_p σ| ≤ R ∧ (∫ τ in Ici 0, |u_p σ τ|) ≤ R)
    (hD_nn : ∀ σ, 0 ≤ D σ) (hD_iv : IntervalIntegrable D volume 0 T_p)
    (hxD : ∀ σ, |x σ - x_p σ| ≤ D σ)
    (hu_l1_diff : ∀ σ ∈ Icc 0 T_p,
      (∫ τ in Ici 0, |u σ τ - u_p σ τ|) ≤ C_u * (∫ ξ in 0..σ, D ξ) + C_uδ * δ)
    {t : ℝ} (ht : t ∈ Icc 0 T_p) :
    |x t - x_p t| ≤ C_x' * (∫ ξ in 0..t, D ξ) + C_xδ * δ := by
  have hD_t : IntervalIntegrable D volume 0 t :=
    hD_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hTp_nn]; exact ht))
  set J := ∫ ξ in 0..t, D ξ; have hJ : 0 ≤ J :=
    intervalIntegral.integral_nonneg ht.1 fun ξ _ ↦ hD_nn ξ
  have hCx_nn : 0 ≤ C_x := by
    have : 0 ≤ max |s| |b| := (abs_nonneg _).trans (le_max_left _ _); rw [hCx_eq]; positivity
  have hf_deriv : ∀ σ ∈ Ioo 0 t, HasDerivAt (fun ξ ↦ x ξ - x_p ξ)
      (preyRhs r a s b τ_star (x σ) (u σ) - preyRhs r a s b τ_star (x_p σ) (u_p σ)) σ :=
    fun σ hσ ↦ (((hsol_res.hasDerivWithinAt_prey ⟨hσ.1.le, hσ.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2))).sub ((hsol_p.hasDerivWithinAt_prey
        ⟨hσ.1.le, hσ.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2))))
  have hftc := abs_sub_le_integral_of_hasDerivAt ht.1
    ((hx_cont.sub hxp_cont).mono (Icc_subset_Icc_right ht.2)) hf_deriv
    ((hD_t.const_mul C_x).add (intervalIntegrable_const (c := C_x * (C_u * J + C_uδ * δ))))
    fun σ hσ ↦ by
      have hσP : σ ∈ Icc 0 T_p := ⟨hσ.1.le, hσ.2.le.trans ht.2⟩; let τ_m := maxAge τ_0max σ
      have hm₁ : MemLp (u σ) 1 (AgeMeasure τ_m) :=
        memLp_one_iff_integrable.mpr ((hsol_res.integrableOn hσP).mono_set Icc_subset_Ici_self)
      have hm₂ : MemLp (u_p σ) 1 (AgeMeasure τ_m) :=
        memLp_one_iff_integrable.mpr ((hsol_p.integrableOn hσP).mono_set Icc_subset_Ici_self)
      let z₁ : PreyPredatorSpace τ_m := WithLp.toLp 1 (x σ, hm₁.toLp (u σ))
      let z₂ : PreyPredatorSpace τ_m := WithLp.toLp 1 (x_p σ, hm₂.toLp (u_p σ))
      have hnl {w : ℝ → ℝ} {v : AgeLpSpace τ_m} (hw : IntegrableOn w (Ici 0) volume)
          (hae : (v : ℝ → ℝ) =ᵐ[AgeMeasure τ_m] w) : ‖v‖ ≤ ∫ τ in Ici 0, |w τ| := by
        rw [norm_ageLpSpace_eq, integral_congr_ae (hae.mono fun _ h ↦ congrArg abs h)]
        exact setIntegral_mono_set hw.norm (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall Icc_subset_Ici_self)
      have hz₁ : ‖z₁‖ ≤ 2 * R := (norm_preyPredatorSpace_eq τ_m z₁).trans_le ((add_le_add
        (hx_bdd σ hσP).1 ((hnl (hsol_res.integrableOn hσP) hm₁.coeFn_toLp).trans
          (hx_bdd σ hσP).2)).trans_eq (two_mul R).symm)
      have hz₂ : ‖z₂‖ ≤ 2 * R := (norm_preyPredatorSpace_eq τ_m z₂).trans_le ((add_le_add
        (hxp_bdd σ hσP).1 ((hnl (hsol_p.integrableOn hσP) hm₂.coeFn_toLp).trans
          (hxp_bdd σ hσP).2)).trans_eq (two_mul R).symm)
      have hzsnd : ‖z₁.snd - z₂.snd‖ ≤ ∫ τ in Ici 0, |u σ τ - u_p σ τ| := hnl
        ((hsol_res.integrableOn hσP).sub (hsol_p.integrableOn hσP))
        ((Lp.coeFn_sub _ _).trans (hm₁.coeFn_toLp.sub hm₂.coeFn_toLp))
      have hrf₁ : preyRhs r a s b τ_star (x σ) (u σ) = rhsF1 r a s b τ_star τ_m z₁ :=
        Eq.symm (rhsF1_eq_preyRhs (z := z₁) hτ_star hm₁ (fun _ ↦
          predator_eq_zero_of_gt_maxAge hsol_res hμB_cont hτ0 hu₀_supp hσP) rfl)
      have hrf₂ : preyRhs r a s b τ_star (x_p σ) (u_p σ) = rhsF1 r a s b τ_star τ_m z₂ :=
        Eq.symm (rhsF1_eq_preyRhs (z := z₂) hτ_star hm₂ (fun _ ↦
          predator_eq_zero_of_gt_maxAge hsol_p hμp_cont hτ0 hu₀_supp hσP) rfl)
      rw [hrf₁, hrf₂]
      have hF1 := abs_rhsF1_sub_le r a s b τ_star τ_m hz₁ hz₂
      change |rhsF1 _ _ _ _ _ _ z₁ - rhsF1 _ _ _ _ _ _ z₂| ≤
        |x σ - x_p σ| * _ + max |s| |b| * (2 * R) * (|x σ - x_p σ| + ‖z₁.snd - z₂.snd‖) at hF1
      have hint_u := (hu_l1_diff σ hσP).trans (add_le_add (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval le_rfl hσ.1.le hσ.2.le
          (Eventually.of_forall hD_nn) hD_t) hCu_nn) le_rfl)
      have h1 : 0 ≤ max |s| |b| * (2 * R) := by
        have : 0 ≤ max |s| |b| := (abs_nonneg s).trans (le_max_left _ _); positivity
      have h2 := (mul_le_mul_of_nonneg_right (hxD σ) (by positivity :
        0 ≤ |r| + 2 * |a| * (2 * R))).trans_eq (show D σ * (|r| + 2 * |a| * (2 * R)) =
        (|r| + 4 * |a| * R) * D σ by ring)
      have h3 := (mul_le_mul_of_nonneg_left (add_le_add (hxD σ) (hzsnd.trans hint_u)) h1).trans_eq
        (show max |s| |b| * (2 * R) * (D σ + (C_u * J + C_uδ * δ)) =
          (2 * max |s| |b| * R) * D σ + (2 * max |s| |b| * R) * (C_u * J + C_uδ * δ) by ring)
      have h4 : 0 ≤ (|r| + 4 * |a| * R) * (C_u * J + C_uδ * δ) := by positivity
      rw [hCx_eq]; linarith
  dsimp only [Pi.sub_apply] at hftc
  rw [hsol_res.prey_init, hsol_p.prey_init, sub_self, sub_zero] at hftc
  refine hftc.trans ?_
  rw [intervalIntegral.integral_add (hD_t.const_mul C_x) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_right (ht.2.trans hTp_le) (mul_nonneg hCx_nn (by positivity :
    0 ≤ C_u * J + C_uδ * δ))
  rw [hCx'_eq, hCxδ_eq]; linarith

private lemma birthRate_mul_integrableOn (k ζ ν τ_star R B_bd : ℝ) {B' v' : ℝ → ℝ} {w' : ℝ}
    (hB_bd : 0 ≤ B_bd) (hBc : ContinuousOn B' (Ici 0)) (hBb : ∀ τ ≥ 0, |B' τ| ≤ B_bd)
    (hw' : |w'| ≤ R) (hv' : IntegrableOn v' (Ici 0) volume) :
    IntegrableOn (fun τ ↦ birthRate k ζ ν τ_star B' w' τ * v' τ) (Ici 0) volume := by
  have hadult : AEStronglyMeasurable (smoothAdultIndicator ν τ_star) (volume.restrict (Ici 0)) :=
    (contDiff_smoothAdultIndicator ν τ_star (n := 0)).continuous.aestronglyMeasurable
  have hBfn : AEStronglyMeasurable (birthRate k ζ ν τ_star B' w') (volume.restrict (Ici 0)) :=
    ((hadult.const_mul (k * w')).add ((hBc.aestronglyMeasurable measurableSet_Ici).mul_const
      (1 - Real.exp (-ζ * w')))).congr (Eventually.of_forall fun _ ↦ (birthRate_apply ..).symm)
  refine Integrable.mono' (hv'.norm.const_mul (|k| * R + B_bd * (1 + Real.exp (|ζ| * R))))
    (hBfn.mul hv'.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ici).mpr (Eventually.of_forall fun τ hτ ↦ ?_))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right ((birthRate_bound_lip hB_bd).1 hw' (hBb τ hτ)) (abs_nonneg _)

private lemma exact_perturbation_u0_diff
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max T_p R_sol B₀ R B_max L_B C_u C_uδ C_x' C_xδ
      C_0 C_0δ δ : ℝ}
    {B_tilde μ_B B_p μ_p u₀ x x_p D : ℝ → ℝ} {u u_p : ℝ → ℝ → ℝ}
    (hτ0 : 0 ≤ τ_0max) (hTp_le : T_p ≤ T_1) (hRsol_nn : 0 ≤ R_sol) (hB₀_nn : 0 ≤ B₀)
    (hBmax_nn : 0 ≤ B_max) (hLB_nn : 0 ≤ L_B) (hCuδ_nn : 0 ≤ C_uδ) (hCxδ_nn : 0 ≤ C_xδ)
    (hδ_nn : 0 ≤ δ) (hBmax_eq : B_max = |k| * R + (B₀ + 1) * (1 + Real.exp (|ζ| * R)))
    (hLB_eq : L_B = |k| + B₀ * |ζ| * Real.exp (|ζ| * R))
    (hC0_eq : C_0 = B_max * C_u + L_B * R_sol * C_x')
    (hC0δ_eq : C_0δ = B_max * C_uδ + L_B * R_sol * C_xδ + (1 + Real.exp (|ζ| * R)) * R_sol)
    (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_cont : ContinuousOn B_tilde (Ici 0)) (hBp_cont : ContinuousOn B_p (Ici 0))
    (hμB_cont : ContinuousOn μ_B (Ici 0)) (hμp_cont : ContinuousOn μ_p (Ici 0))
    (hB₀ : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) (hBp_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_p τ| ≤ B₀ + 1)
    (hB_diff : ∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |B_tilde τ - B_p τ| ≤ δ)
    (hsol_res : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_tilde μ_B u₀ x u)
    (hsol_p : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_p μ_p u₀ x_p u_p)
    (hx_bdd : ∀ s ∈ Icc 0 T_p, |x s| ≤ R ∧ (∫ τ in Ici 0, |u s τ|) ≤ R_sol)
    (hxp_bdd : ∀ s ∈ Icc 0 T_p, |x_p s| ≤ R)
    (hu_l1_diff : ∀ t ∈ Icc 0 T_p,
      (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤ C_u * (∫ s in 0..t, D s) + C_uδ * δ)
    (hx_diff : ∀ t ∈ Icc 0 T_p, |x t - x_p t| ≤ C_x' * (∫ s in 0..t, D s) + C_xδ * δ)
    {t : ℝ} (ht : t ∈ Icc 0 T_p) : |u t 0 - u_p t 0| ≤ C_0 * (∫ s in 0..t, D s) + C_0δ * δ := by
  have hC0δ_nn : 0 ≤ C_0δ := by rw [hC0δ_eq]; positivity
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hsol_res.predator_init le_rfl, hsol_p.predator_init le_rfl, sub_self, abs_zero,
      intervalIntegral.integral_same, mul_zero, zero_add]; exact mul_nonneg hC0δ_nn hδ_nn
  · set J := ∫ s in 0..t, D s
    have hi1 := birthRate_mul_integrableOn k ζ ν τ_star R (B₀ + 1) (by positivity) hB_cont
      (fun τ hτ ↦ (hB₀ τ hτ).trans (by linarith)) (hx_bdd t ht).1 (hsol_res.integrableOn ht)
    have hi2 := birthRate_mul_integrableOn k ζ ν τ_star R (B₀ + 1) (by positivity) hBp_cont
      hBp_bdd (hxp_bdd t ht) (hsol_p.integrableOn ht)
    rw [hsol_res.renewal_boundary ⟨ht_pos, ht.2⟩, hsol_p.renewal_boundary ⟨ht_pos, ht.2⟩,
      ← integral_sub hi1 hi2]
    let c_diff : ℝ := L_B * |x t - x_p t| + (1 + Real.exp (|ζ| * R)) * δ
    have hr1 : IntegrableOn (fun τ ↦ B_max * |u t τ - u_p t τ|) (Ici 0) volume :=
      ((hsol_res.integrableOn ht).sub (hsol_p.integrableOn ht)).norm.const_mul B_max
    have hr2 : IntegrableOn (fun τ ↦ c_diff * |u t τ|) (Ici 0) volume :=
      (hsol_res.integrableOn ht).norm.const_mul c_diff
    have hc_nn : 0 ≤ c_diff := by positivity
    have hnorm : |∫ τ in Ici 0, (birthRate k ζ ν τ_star B_tilde (x t) τ * u t τ -
        birthRate k ζ ν τ_star B_p (x_p t) τ * u_p t τ)| ≤
        ∫ τ in Ici 0, (B_max * |u t τ - u_p t τ| + c_diff * |u t τ|) := by
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on (hi1.sub hi2).norm (hr1.add hr2) measurableSet_Ici fun τ hτ ↦ ?_)
      rcases le_or_gt τ (maxAge τ_0max T_1) with hτ_le | hτ_gt
      · set b₁ := birthRate k ζ ν τ_star B_tilde (x t) τ
        set b₂ := birthRate k ζ ν τ_star B_p (x_p t) τ
        rw [show b₁ * u t τ - b₂ * u_p t τ = b₂ * (u t τ - u_p t τ) + (b₁ - b₂) * u t τ by ring]
        have hb₂ : |b₂| ≤ B_max := hBmax_eq ▸
          (birthRate_bound_lip (by positivity : 0 ≤ B₀ + 1)).1 (hxp_bdd t ht) (hBp_bdd τ hτ)
        have h1 : |birthRate k ζ ν τ_star B_tilde (x t) τ -
            birthRate k ζ ν τ_star B_tilde (x_p t) τ| ≤ L_B * |x t - x_p t| :=
          hLB_eq ▸ (birthRate_bound_lip hB₀_nn).2 (hx_bdd t ht).1 (hxp_bdd t ht) (hB₀ τ hτ)
        have h2 : |birthRate k ζ ν τ_star B_tilde (x_p t) τ -
            birthRate k ζ ν τ_star B_p (x_p t) τ| ≤ (1 + Real.exp (|ζ| * R)) * δ :=
          (abs_birthRate_sub_B_le (hxp_bdd t ht)).trans
            (mul_le_mul_of_nonneg_left (hB_diff τ ⟨hτ, hτ_le⟩) (by positivity))
        have hb₁₂ : |b₁ - b₂| ≤ c_diff := by
          dsimp [b₁, b₂, c_diff]; linarith [abs_sub_le (birthRate k ζ ν τ_star B_tilde (x t) τ)
            (birthRate k ζ ν τ_star B_tilde (x_p t) τ) (birthRate k ζ ν τ_star B_p (x_p t) τ)]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb₂ (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb₁₂ (abs_nonneg _)
      · have hgt1 : maxAge τ_0max t < τ := by rw [maxAge_apply] at *; linarith [ht.2, hTp_le]
        rw [predator_eq_zero_of_gt_maxAge hsol_res hμB_cont hτ0 hu₀_supp ht hgt1,
          predator_eq_zero_of_gt_maxAge hsol_p hμp_cont hτ0 hu₀_supp ht hgt1,
          mul_zero, mul_zero, sub_zero, norm_zero]
        exact add_nonneg (mul_nonneg hBmax_nn (abs_nonneg _)) (mul_nonneg hc_nn (abs_nonneg _))
    refine hnorm.trans ?_; rw [integral_add hr1 hr2, integral_const_mul, integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (hu_l1_diff t ht) hBmax_nn
    have h2 := mul_le_mul (le_refl c_diff) (hx_bdd t ht).2
      (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _) hc_nn
    have h3 : c_diff * R_sol ≤ L_B * R_sol * (C_x' * J + C_xδ * δ) +
        (1 + Real.exp (|ζ| * R)) * R_sol * δ := by
      dsimp [c_diff]; linarith [mul_le_mul_of_nonneg_left (hx_diff t ht)
        (mul_nonneg hLB_nn hRsol_nn)]
    rw [hC0_eq, hC0δ_eq]; linarith

private lemma exists_exact_perturbation_bound
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_cont : ContinuousOn B_tilde (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∃ R_sol B₀ M_μB C_exact : ℝ,
      0 ≤ R_sol ∧ 0 ≤ B₀ ∧ 0 ≤ M_μB ∧ 0 ≤ C_exact ∧
      (∀ t ∈ Icc 0 T_1, |x t| ≤ R_sol ∧ |u t 0| ≤ R_sol ∧ (∫ τ in Ici 0, |u t τ|) ≤ R_sol) ∧
      (∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀) ∧
      (∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |μ_B τ| ≤ M_μB) ∧
      ∀ ⦃δ : ℝ⦄ ⦃B_p μ_p : ℝ → ℝ⦄, 0 < δ → δ ≤ 1 → C_exact * δ ≤ 1 →
        ContinuousOn B_p (Ici 0) → ContinuousOn μ_p (Ici 0) →
        (∀ τ : ℝ, 0 ≤ τ → |B_p τ| ≤ B₀ + 1) →
        (∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |μ_p τ| ≤ M_μB + 1) →
        (∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |B_tilde τ - B_p τ| ≤ δ) →
        (∀ τ ∈ Icc 0 (maxAge τ_0max T_1), |μ_B τ - μ_p τ| ≤ δ) →
        ∃ (x_p : ℝ → ℝ) (u_p : ℝ → ℝ → ℝ),
          IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_p μ_p u₀ x_p u_p ∧
          (∀ t ∈ Icc 0 T_1, |x_p t| + (∫ τ in Ici 0, |u_p t τ|) ≤ 2 * R_sol + 2) ∧
          ∀ t ∈ Icc 0 T_1,
            |x t - x_p t| + (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤ C_exact * δ := by
  obtain ⟨R_sol, hRsol_nn, hRsol⟩ := exists_yNorm_bound_of_isCharacteristicSolution hsol hμB_cont
    hB_bdd hτ0 hu₀_supp hT.le
  obtain ⟨B₀_raw, hB₀_raw⟩ := hB_bdd
  let B₀ : ℝ := max B₀_raw 0; have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
  have hB₀ : ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀ := fun τ hτ ↦ (hB₀_raw τ hτ).trans (le_max_left _ _)
  set τ_max : ℝ := maxAge τ_0max T_1
  obtain ⟨M_μB_raw, hMμB_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hμB_cont.mono (Icc_subset_Ici_self : Icc 0 τ_max ⊆ Ici 0))
  let M_μB : ℝ := max M_μB_raw 0; have hMμB_nn : 0 ≤ M_μB := le_max_right _ _
  have hμB_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_μB := fun τ hτ ↦
    (Real.norm_eq_abs _ ▸ hMμB_raw τ hτ).trans (le_max_left _ _)
  set R : ℝ := 2 * R_sol + 2
  have hR_nn : 0 ≤ R := (by positivity); have hRsol_le_R : R_sol ≤ R := by dsimp [R]; linarith
  set M_μ : ℝ := |g| * R + (M_μB + 1) + |μ_M| * Real.exp (|ρ| * R)
  set E_max : ℝ := Real.exp (M_μ * T_1); have hE_nn : 0 ≤ E_max := (Real.exp_pos _).le
  set L_d : ℝ := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R); have hLd_nn : 0 ≤ L_d := by positivity
  have hu₀_iv : IntervalIntegrable (fun τ₀ ↦ |u₀ τ₀|) volume 0 τ_0max := by
    have hint0 := (hsol.integrableOn ⟨le_rfl, hT.le⟩).congr_fun
      (fun _ hτ ↦ hsol.predator_init hτ) measurableSet_Ici
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ0).mpr
      (IntegrableOn.mono_set hint0.norm fun _ hx ↦ hx.1.le)
  set U₀_l1 : ℝ := ∫ τ₀ in 0..τ_0max, |u₀ τ₀|
  have hU₀_nn : 0 ≤ U₀_l1 := intervalIntegral.integral_nonneg hτ0 fun _ _ ↦ abs_nonneg _
  set C_u : ℝ := E_max * (1 + T_1 * R_sol * L_d + L_d * U₀_l1)
  set C_uδ : ℝ := E_max * (T_1 * R_sol + U₀_l1) * T_1
  have hCu_nn : 0 ≤ C_u := (by positivity); have hCuδ_nn : 0 ≤ C_uδ := (by positivity)
  set C_x : ℝ := |r| + 4 * |a| * R + 2 * max |s| |b| * R
  have hCx_nn : 0 ≤ C_x := by
    have : 0 ≤ max |s| |b| := (abs_nonneg s).trans (le_max_left _ _); positivity
  set C_x' : ℝ := C_x * (1 + T_1 * C_u); set C_xδ : ℝ := C_x * T_1 * C_uδ
  have hCx'_nn : 0 ≤ C_x' := (by positivity); have hCxδ_nn : 0 ≤ C_xδ := (by positivity)
  set B_max : ℝ := |k| * R + (B₀ + 1) * (1 + Real.exp (|ζ| * R))
  set L_B : ℝ := |k| + B₀ * |ζ| * Real.exp (|ζ| * R)
  set C_0 : ℝ := B_max * C_u + L_B * R_sol * C_x'
  set C_0δ : ℝ := B_max * C_uδ + L_B * R_sol * C_xδ + (1 + Real.exp (|ζ| * R)) * R_sol
  have hBmax_nn : 0 ≤ B_max := (by positivity); have hLB_nn : 0 ≤ L_B := (by positivity)
  have hC0_nn : 0 ≤ C_0 := (by positivity); have hC0δ_nn : 0 ≤ C_0δ := (by positivity)
  set A_D : ℝ := (C_xδ + C_0δ) * Real.exp ((C_x' + C_0) * T_1)
  set C_exact : ℝ := (C_x' + C_u) * T_1 * A_D + C_xδ + C_uδ
  have hAD_nn : 0 ≤ A_D := (by positivity); have hCex_nn : 0 ≤ C_exact := (by positivity)
  refine ⟨R_sol, B₀, M_μB, C_exact, hRsol_nn, hB₀_nn, hMμB_nn, hCex_nn, hRsol, hB₀, hμB_bdd,
    fun {δ B_p μ_p} hδ_pos _ hCδ hBp_cont hμp_cont hBp_bdd hμp_bdd hB_diff hμ_diff ↦ ?_⟩
  have hR0_lt : |x₀| + (∫ τ in Ici 0, |u₀ τ|) < R := by
    have h0 := exists_yNorm_bound_at_zero hT.le hsol hRsol; dsimp [R]; linarith
  obtain ⟨x_p, u_p, hTp_Icc, hTp_pos_imp, hsol_p, hp_le, _, hp_exit, _⟩ :=
    lemma_existence_of_continuousOn r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 R τ_0max B_p μ_p u₀
      hT.le hτ_star hτ0 hu₀_smooth hu₀_supp hμp_cont hBp_cont ⟨B₀ + 1, hBp_bdd⟩ hR0_lt
  set T_p : ℝ := cylinderExitTime T_1 R x_p u_p
  have hTp_pos : 0 < T_p := hTp_pos_imp hT
  have hx_cont := continuousOn_prey_of_isCharacteristicSolution hsol
  have hxp_cont := continuousOn_prey_of_isCharacteristicSolution hsol_p
  have hsubT : Icc 0 T_p ⊆ Icc 0 T_1 := Icc_subset_Icc_right hTp_Icc.2
  have hsol_res : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_p B_tilde μ_B u₀ x u :=
    (isCharacteristicSolution_iff ..).mpr ⟨fun _ ht ↦ hsol.integrableOn (hsubT ht),
      fun _ ht ↦ (hsol.hasDerivWithinAt_prey (hsubT ht)).mono hsubT,
      fun _ hτ₀ _ ht ↦ (hsol.hasDerivWithinAt_initialCohort hτ₀ (hsubT ht)).mono hsubT,
      fun _ ht₀ _ ht ↦ (hsol.hasDerivWithinAt_renewalCohort ⟨ht₀.1, ht₀.2.trans hTp_Icc.2⟩
        ⟨ht.1, ht.2.trans hTp_Icc.2⟩).mono (Icc_subset_Icc_right hTp_Icc.2),
      fun _ ht ↦ hsol.renewal_boundary ⟨ht.1, ht.2.trans hTp_Icc.2⟩,
      hsol.prey_init, fun _ hτ ↦ hsol.predator_init hτ⟩
  have hbp₁ (t) (ht : t ∈ Icc 0 T_p) : |x t| ≤ R ∧ |u t 0| ≤ R_sol ∧ (∫ τ in Ici 0, |u t τ|) ≤ R :=
    ⟨(hRsol t (hsubT ht)).1.trans hRsol_le_R, (hRsol t (hsubT ht)).2.1,
      (hRsol t (hsubT ht)).2.2.trans hRsol_le_R⟩
  have hbp₂ (t) (ht : t ∈ Icc 0 T_p) : |x_p t| ≤ R ∧ (∫ τ in Ici 0, |u_p t τ|) ≤ R :=
    ⟨by have hnn : 0 ≤ ∫ τ in Ici 0, |u_p t τ| :=
          setIntegral_nonneg measurableSet_Ici fun _ _ ↦ abs_nonneg _; linarith [hp_le t ht],
      by linarith [hp_le t ht, abs_nonneg (x_p t)]⟩
  let D : ℝ → ℝ := fun s ↦ |x s - x_p s| + |u s 0 - u_p s 0|
  have hD_nn (s : ℝ) : 0 ≤ D s := by positivity
  have hD_iv : IntervalIntegrable D volume 0 T_p :=
    (((hx_cont.mono hsubT).sub hxp_cont).abs.intervalIntegrable_of_Icc hTp_Icc.1).add
      (((intervalIntegrable_renewal_of_isCharacteristicSolution hsol hμB_cont hT).mono_set
        (by rw [uIcc_of_le hTp_Icc.1, uIcc_of_le hT.le]; exact hsubT)).sub
        (intervalIntegrable_renewal_of_isCharacteristicSolution hsol_p hμp_cont hTp_pos)).abs
  have hD_int {b : ℝ} (hb : b ∈ Icc 0 T_p) : IntervalIntegrable D volume 0 b :=
    hD_iv.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hTp_Icc.1]; exact hb))
  have hup0_bdd : ∀ t ∈ Icc 0 T_p, |u_p t 0| ≤ max R_sol (B_max * R) := by
    intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hsol_p.predator_init le_rfl, ← hsol.predator_init le_rfl]
      exact (hRsol 0 ⟨le_rfl, hT.le⟩).2.1.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _); rw [hsol_p.renewal_boundary ⟨ht_pos, ht.2⟩]
      have hint_b := birthRate_mul_integrableOn k ζ ν τ_star R (B₀ + 1) (by positivity) hBp_cont
        hBp_bdd (hbp₂ t ht).1 (hsol_p.integrableOn ht)
      refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint_b.norm ((hsol_p.integrableOn ht).norm.const_mul B_max)
          measurableSet_Ici fun τ hτ ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right ((birthRate_bound_lip (by positivity :
              0 ≤ B₀ + 1)).1 (hbp₂ t ht).1 (hBp_bdd τ hτ)) (abs_nonneg _)).trans ?_)
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hbp₂ t ht).2 hBmax_nn
  have hD_bdd (s : ℝ) (hs : s ∈ Icc 0 T_p) : D s ≤ 2 * R + R_sol + max R_sol (B_max * R) := by
    dsimp [D]; linarith [abs_sub (x s) (x_p s), abs_sub (u s 0) (u_p s 0), (hbp₁ s hs).1,
      (hbp₂ s hs).1, (hbp₁ s hs).2.1, hup0_bdd s hs]
  have hmort_diff {a_l b_l : ℝ} (ha : 0 ≤ a_l) (hab : a_l ≤ b_l) (hb : b_l ≤ T_p) (α : ℝ → ℝ)
      (hα_cont : ContinuousOn α (Icc a_l b_l)) (hα_mem : ∀ s ∈ Icc a_l b_l, α s ∈ Icc 0 τ_max) :
      Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) ≤ E_max ∧
        Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s)) ≤ E_max ∧
        |Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_B (x s) (α s)) -
          Real.exp (-∫ s in a_l..b_l, deathRate g μ_M ρ ν τ_star μ_p (x_p s) (α s))| ≤
          E_max * (L_d * (∫ s in 0..b_l, D s) + T_1 * δ) :=
    exact_perturbation_mort_diff (ν := ν) (τ_star := τ_star) hTp_Icc.1 hTp_Icc.2 hLd_nn hδ_pos.le
      rfl rfl hμB_cont hμp_cont (fun τ hτ ↦ (hμB_bdd τ hτ).trans (by linarith)) hμp_bdd hμ_diff
      (hx_cont.mono hsubT) hxp_cont (fun s hs ↦ (hbp₁ s hs).1) (fun s hs ↦ (hbp₂ s hs).1)
      (fun s ↦ le_add_of_nonneg_right (abs_nonneg _)) hD_nn hD_iv ha hab hb α hα_cont hα_mem
  have hu_l1_diff (t) (ht : t ∈ Icc 0 T_p) :
      (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤ C_u * (∫ s in 0..t, D s) + C_uδ * δ :=
    exact_perturbation_u_l1_diff hτ0 hTp_Icc.1 hTp_Icc.2 hRsol_nn hE_nn hLd_nn hδ_pos.le rfl rfl
      hu₀_supp hu₀_iv hμB_cont hμp_cont hsol_res hsol_p (fun s hs ↦ (hbp₁ s hs).2.1) hD_nn hD_iv
      (fun s ↦ le_add_of_nonneg_left (abs_nonneg _)) hmort_diff ht
  have hx_diff (t) (ht : t ∈ Icc 0 T_p) : |x t - x_p t| ≤ C_x' * (∫ s in 0..t, D s) + C_xδ * δ :=
    exact_perturbation_x_diff hτ_star hτ0 hTp_Icc.1 hTp_Icc.2 hR_nn hCu_nn hCuδ_nn hδ_pos.le rfl
      rfl rfl hu₀_supp hμB_cont hμp_cont hsol_res hsol_p (hx_cont.mono hsubT) hxp_cont
      (fun σ hσ ↦ ⟨(hbp₁ σ hσ).1, (hbp₁ σ hσ).2.2⟩) hbp₂ hD_nn hD_iv
      (fun σ ↦ le_add_of_nonneg_right (abs_nonneg _)) hu_l1_diff ht
  have hu0_diff (t) (ht : t ∈ Icc 0 T_p) :
      |u t 0 - u_p t 0| ≤ C_0 * (∫ s in 0..t, D s) + C_0δ * δ :=
    exact_perturbation_u0_diff hτ0 hTp_Icc.2 hRsol_nn hB₀_nn hBmax_nn hLB_nn hCuδ_nn hCxδ_nn
      hδ_pos.le rfl rfl rfl rfl hu₀_supp hB_cont hBp_cont hμB_cont hμp_cont hB₀ hBp_bdd hB_diff
      hsol_res hsol_p (fun s hs ↦ ⟨(hbp₁ s hs).1, (hRsol s (hsubT hs)).2.2⟩)
      (fun s hs ↦ (hbp₂ s hs).1) hu_l1_diff hx_diff ht
  have hD_gron := le_mul_exp_of_volterra_integral_le hTp_Icc.1
    (mul_nonneg (add_nonneg hCxδ_nn hC0δ_nn) hδ_pos.le) (add_nonneg hCx'_nn hC0_nn) hD_bdd hD_iv
    fun t ht ↦ by dsimp [D]; linarith [hx_diff t ht, hu0_diff t ht]
  have hD_le (t) (ht : t ∈ Icc 0 T_p) : D t ≤ A_D * δ := by
    refine (hD_gron t ht).trans ?_; dsimp [A_D]; rw [mul_assoc, mul_comm δ _, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans hTp_Icc.2) (add_nonneg hCx'_nn hC0_nn)))
      (add_nonneg hCxδ_nn hC0δ_nn)) hδ_pos.le
  have hJ_le (t) (ht : t ∈ Icc 0 T_p) : (∫ s in 0..t, D s) ≤ T_1 * A_D * δ := by
    refine (intervalIntegral.integral_mono_on ht.1 (hD_int ht) intervalIntegrable_const
      fun s hs ↦ hD_le s ⟨hs.1, hs.2.trans ht.2⟩).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ht.2.trans hTp_Icc.2)
      (mul_nonneg hAD_nn hδ_pos.le)).trans_eq (by ring)
  have hdiff_Tp : ∀ t ∈ Icc 0 T_p, |x t - x_p t| + (∫ τ in Ici 0, |u t τ - u_p t τ|) ≤
    C_exact * δ :=
    fun t ht ↦ by
      have h1 := (hx_diff t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (hJ_le t ht) hCx'_nn)
        le_rfl)
      have h2 := (hu_l1_diff t ht).trans (add_le_add (mul_le_mul_of_nonneg_left (hJ_le t ht)
        hCu_nn) le_rfl)
      dsimp [C_exact]; linarith
  have hTp_eq : T_p = T_1 := by
    by_contra hne
    have hex := hp_exit (lt_of_le_of_ne hTp_Icc.2 hne)
    have hTp_mem : T_p ∈ Icc 0 T_p := ⟨hTp_Icc.1, le_rfl⟩
    have h_tri : |x_p T_p| + (∫ τ in Ici 0, |u_p T_p τ|) ≤
        (|x T_p| + ∫ τ in Ici 0, |u T_p τ|) +
        (|x T_p - x_p T_p| + ∫ τ in Ici 0, |u T_p τ - u_p T_p τ|) := by
      have hi1 := hsol.integrableOn (hsubT hTp_mem); have hi2 := hsol_p.integrableOn hTp_mem
      have his : IntegrableOn (fun τ ↦ ‖u T_p τ - u_p T_p τ‖) (Ici 0) volume := (hi1.sub hi2).norm
      have hi_u : (∫ τ in Ici 0, |u_p T_p τ|) ≤
          (∫ τ in Ici 0, |u T_p τ|) + ∫ τ in Ici 0, |u T_p τ - u_p T_p τ| := by
        simp only [← Real.norm_eq_abs]; rw [← integral_add hi1.norm his]
        refine setIntegral_mono_on hi2.norm (hi1.norm.add his) measurableSet_Ici fun τ _ ↦ ?_
        simp only [Real.norm_eq_abs]; rw [abs_sub_comm (u T_p τ)]
        linarith [abs_sub_abs_le_abs_sub (u_p T_p τ) (u T_p τ)]
      rw [abs_sub_comm (x T_p)]; linarith [abs_sub_abs_le_abs_sub (x_p T_p) (x T_p)]
    have h_ex_bd := hRsol T_p (hsubT hTp_mem); have h_diff := hdiff_Tp T_p hTp_mem
    dsimp [R] at hex; linarith
  rw [hTp_eq] at hsol_p hp_le hdiff_Tp
  exact ⟨x_p, u_p, hsol_p, hp_le, hdiff_Tp⟩

/-! ## Step 4: Discrete-to-`L¹` Comparison and Discrete Perturbation Stability -/

private lemma sum_Ico_intervalIntegral_eq_zero_mul {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) {N : ℕ}
    (hf : IntervalIntegrable f volume 0 ((N : ℝ) * h)) :
    ∑ j ∈ Finset.Ico 0 N, ∫ τ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), f τ =
      ∫ τ in 0..((N : ℝ) * h), f τ := by
  induction N with
  | zero => simp
  | succ m ih =>
    have h1 : IntervalIntegrable f volume 0 ((m : ℝ) * h) := hf.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_right (by gcongr; exact m.le_succ))
    have h2 : IntervalIntegrable f volume ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) := hf.mono_set (by
      rw [uIcc_of_le (by gcongr; exact m.le_succ), uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_left (by positivity))
    rw [Finset.sum_Ico_succ_top (Nat.zero_le m), ih h1,
      intervalIntegral.integral_add_adjacent_intervals h1 h2]

private lemma discreteAbsNorm_le_four_mul_integral_piecewiseLinearAge
    {h : ℝ} (hh : 0 < h) (N₂ : ℕ) (U : ℕ → ℝ) :
    discreteAbsNorm h N₂ U ≤
      4 * ∫ τ in Icc 0 ((N₂ : ℝ) * h), |piecewiseLinearAge h N₂ U τ| := by
  let f := piecewiseLinearAge h N₂ U
  have hf_abs_iv : IntervalIntegrable (fun τ ↦ |f τ|) volume 0 ((N₂ : ℝ) * h) :=
    (continuousOn_piecewiseLinearAge h N₂ U).abs.intervalIntegrable_of_Icc (by positivity)
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by positivity),
    ← sum_Ico_intervalIntegral_eq_zero_mul hh.le hf_abs_iv, Finset.mul_sum,
    discreteAbsNorm_apply, discreteTrap_eq_sum_Ico]
  refine Finset.sum_le_sum fun j hj' ↦ ?_
  have hj : j < N₂ := (Finset.mem_Ico.mp hj').2
  set a : ℝ := (j : ℝ) * h; set b : ℝ := ((j + 1 : ℕ) : ℝ) * h; set m : ℝ := a + h / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [a, b, m]; push_cast; linarith
  have hab : a ≤ b := ham.trans hmb
  have hma : m - a = h / 2 := by dsimp [m]; ring
  have hbm : b - m = h / 2 := by dsimp [a, b, m]; push_cast; ring
  have hint_ab : IntervalIntegrable (fun τ ↦ |f τ|) volume a b := hf_abs_iv.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le (by positivity)]
    exact Icc_subset_Icc (by dsimp [a]; positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le))
  have hint_am : IntervalIntegrable (fun τ ↦ |f τ|) volume a m := hint_ab.mono_set
    (by rw [uIcc_of_le ham, uIcc_of_le hab]; exact Icc_subset_Icc_right hmb)
  have hint_mb : IntervalIntegrable (fun τ ↦ |f τ|) volume m b := hint_ab.mono_set
    (by rw [uIcc_of_le hmb, uIcc_of_le hab]; exact Icc_subset_Icc_left ham)
  have hsplit : ∫ τ in a..b, |f τ| = (∫ τ in a..m, |f τ|) + ∫ τ in m..b, |f τ| :=
    (intervalIntegral.integral_add_adjacent_intervals hint_am hint_mb).symm
  have hnn_am : 0 ≤ ∫ τ in a..m, |f τ| :=
    intervalIntegral.integral_nonneg ham fun _ _ ↦ abs_nonneg _
  have hnn_mb : 0 ≤ ∫ τ in m..b, |f τ| :=
    intervalIntegral.integral_nonneg hmb fun _ _ ↦ abs_nonneg _
  rcases le_total |U (j + 1)| |U j| with hU | hU
  · have h_low : ∀ τ ∈ Icc a m, (2 * (m - τ) / h) * |U j| ≤ |f τ| := fun τ hτ ↦ by
      set θ := (τ - a) / h; have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hτ.1) hh.le
      have hθ_half : θ ≤ 1 / 2 := (div_le_iff₀ hh).mpr (by dsimp [m] at hτ; linarith [hτ.2])
      dsimp [f]; rw [piecewiseLinearAge_cell U hh hj ⟨hτ.1, hτ.2.trans hmb⟩]
      have htri := abs_add_le ((1 - θ) * U j + θ * U (j + 1)) (-(θ * U (j + 1)))
      rw [add_neg_cancel_right, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by linarith),
        abs_of_nonneg hθ0] at htri
      have h_alg : 2 * (m - τ) / h = 1 - 2 * θ := by dsimp [θ, m]; field_simp [hh.ne']; ring
      have hθU := mul_le_mul_of_nonneg_left hU hθ0; rw [h_alg]; linarith
    have h_int_val : ∫ τ in a..m, 2 * (m - τ) / h = h / 4 := by
      have hd_sq (τ : ℝ) :
          HasDerivAt (fun ξ : ℝ ↦ -((m - ξ) * (m - ξ) / h)) (2 * (m - τ) / h) τ :=
        ((((hasDerivAt_id' τ).const_sub m).mul
          ((hasDerivAt_id' τ).const_sub m)).div_const h).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_sq τ)
        (Continuous.intervalIntegrable (by fun_prop) a m), sub_self, zero_mul, zero_div, neg_zero,
        zero_sub, neg_neg, hma]; field_simp [hh.ne']; ring
    have hmono := intervalIntegral.integral_mono_on ham
      (Continuous.intervalIntegrable (by fun_prop) a m) hint_am h_low
    rw [intervalIntegral.integral_mul_const, h_int_val] at hmono
    have h_trap_cell : h * ((|U j| + |U (j + 1)|) / 2) ≤ h * |U j| :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith [mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4),
      show h * |U j| = 4 * (h / 4 * |U j|) by ring]
  · have h_low : ∀ τ ∈ Icc m b, (2 * (τ - m) / h) * |U (j + 1)| ≤ |f τ| := fun τ hτ ↦ by
      have hτab : τ ∈ Icc a b := ⟨ham.trans hτ.1, hτ.2⟩; set θ := (τ - a) / h
      have hθ_half : 1 / 2 ≤ θ := (le_div_iff₀ hh).mpr (by dsimp [m] at hτ; linarith [hτ.1])
      have hθ1 : θ ≤ 1 := (div_le_one hh).mpr (by dsimp [a, b] at hτab ⊢; linarith [hτab.2])
      have h1θ : 0 ≤ 1 - θ := by linarith
      dsimp [f]; rw [piecewiseLinearAge_cell U hh hj hτab]
      have htri := abs_add_le ((1 - θ) * U j + θ * U (j + 1)) (-((1 - θ) * U j))
      rw [show (1 - θ) * U j + θ * U (j + 1) + -((1 - θ) * U j) = θ * U (j + 1) by ring,
        abs_neg, abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg (by linarith)] at htri
      have h_alg : 2 * (τ - m) / h = 2 * θ - 1 := by dsimp [θ, m]; field_simp [hh.ne']; ring
      have hθU := mul_le_mul_of_nonneg_left hU h1θ
      rw [h_alg]; change (2 * θ - 1) * |U (j + 1)| ≤ |(1 - θ) * U j + θ * U (j + 1)|; linarith
    have h_int_val : ∫ τ in m..b, 2 * (τ - m) / h = h / 4 := by
      have hd_sq (τ : ℝ) : HasDerivAt (fun ξ : ℝ ↦ (ξ - m) * (ξ - m) / h) (2 * (τ - m) / h) τ :=
        ((((hasDerivAt_id' τ).sub_const m).mul
          ((hasDerivAt_id' τ).sub_const m)).div_const h).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_sq τ)
        (Continuous.intervalIntegrable (by fun_prop) m b), sub_self, zero_mul, zero_div,
        sub_zero, hbm]; field_simp [hh.ne']; ring
    have hmono := intervalIntegral.integral_mono_on hmb
      (Continuous.intervalIntegrable (by fun_prop) m b) hint_mb h_low
    rw [intervalIntegral.integral_mul_const, h_int_val] at hmono
    have h_trap_cell : h * ((|U j| + |U (j + 1)|) / 2) ≤ h * |U (j + 1)| :=
      mul_le_mul_of_nonneg_left (by linarith) hh.le
    linarith [mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4),
      show h * |U (j + 1)| = 4 * (h / 4 * |U (j + 1)|) by ring]

private lemma eulerPredator_eq_zero_of_gt'
    {r a s b k g ζ μ_M ρ ν τ_star : ℝ} {B_tilde μ_B : ℝ → ℝ} {h : ℝ} {N₁ N₂ : ℕ}
    {x₀ : ℝ} {u₀ : ℝ → ℝ} {m j : ℕ} (hj : N₂ < j) :
    eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ m j = 0 := by
  cases m with
  | zero =>
    rw [eulerPredator_zero, eulerInitPredator_apply]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hj (not_lt_of_ge hle)
  | succ m => cases j with
    | zero => exact absurd hj (Nat.not_lt_zero _)
    | succ j' =>
      rw [eulerPredator_succ, eulerPredatorStep_succ]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hj (not_lt_of_ge hle)

private lemma discreteTrap_tail_eq_half' {h : ℝ} {N₁ N₂ : ℕ} (hN : N₂ < N₁) {U : ℕ → ℝ}
    (hU : ∀ j, N₂ < j → U j = 0) : discreteTrap h N₂ N₁ U = h * (U N₂ / 2) := by
  rw [discreteTrap_of_lt h hN, hU N₁ hN,
    Finset.sum_eq_zero fun k hk ↦ hU k (Finset.mem_Ico.mp hk).1]; ring

private lemma half_mul_abs_last_le_discreteTrap' {h : ℝ} (hh : 0 ≤ h) {N₂ : ℕ} (hN₂ : 0 < N₂)
    (A : ℕ → ℝ) : h * (|A N₂| / 2) ≤ discreteTrap h 0 N₂ (fun j ↦ |A j|) := by
  rw [discreteTrap_eq_sum_Ico]
  have hsingle := Finset.single_le_sum (f := fun j ↦ h * ((|A j| + |A (j + 1)|) / 2))
    (fun j _ ↦ mul_nonneg hh (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_two))
    (Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.sub_lt hN₂ Nat.zero_lt_one⟩)
  rw [Nat.sub_add_cancel hN₂] at hsingle
  exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (A (N₂ - 1))]) hh).trans hsingle

private lemma discreteY_abs_le_two_mul_discreteTrap {h : ℝ} (hh : 0 ≤ h) {N₁ N₂ : ℕ}
    (hN₂ : 0 < N₂) {V : ℕ → ℝ} (hV : ∀ j, N₂ < j → V j = 0) :
    |discreteY1 h N₁ V| ≤ 2 * discreteTrap h 0 N₂ (fun j ↦ |V j|) ∧
      |discreteY2 h N₁ N₂ V| ≤ 2 * discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
  have hT_nn : 0 ≤ discreteTrap h 0 N₂ (fun j ↦ |V j|) :=
    discreteTrap_nonneg hh fun _ _ ↦ abs_nonneg _
  rcases le_or_gt N₁ N₂ with hN12 | hN21
  · have hadd := discreteTrap_add_adjacent h (Nat.zero_le N₁) hN12 (fun j ↦ |V j|)
    have hn1 := discreteTrap_nonneg hh (a_idx := 0) (b_idx := N₁) (U := fun j ↦ |V j|)
      fun _ _ ↦ abs_nonneg _
    have hn2 := discreteTrap_nonneg hh (a_idx := N₁) (b_idx := N₂) (U := fun j ↦ |V j|)
      fun _ _ ↦ abs_nonneg _
    have h1 : |discreteY1 h N₁ V| ≤ discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
      rw [discreteY1_apply]; exact (abs_discreteTrap_le hh 0 N₁ V).trans (by linarith)
    have h2 : |discreteY2 h N₁ N₂ V| ≤ discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
      rw [discreteY2_apply]; exact (abs_discreteTrap_le hh N₁ N₂ V).trans (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have h2 : |discreteY2 h N₁ N₂ V| ≤ 2 * discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
      rw [discreteY2_apply, discreteTrap_of_ge h hN21.le, abs_zero]; linarith
    have h1 : |discreteY1 h N₁ V| ≤ 2 * discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
      rw [discreteY1_apply, ← discreteTrap_add_adjacent h (Nat.zero_le N₂) hN21.le V,
        discreteTrap_tail_eq_half' hN21 hV]
      have h_last : |h * (V N₂ / 2)| ≤ discreteTrap h 0 N₂ (fun j ↦ |V j|) := by
        rw [abs_mul, abs_of_nonneg hh, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        exact half_mul_abs_last_le_discreteTrap' hh hN₂ V
      exact (abs_add_le _ _).trans (by linarith [abs_discreteTrap_le hh 0 N₂ V, h_last])
    exact ⟨h1, h2⟩

private lemma discreteTrap_shift_add_le' {h c : ℝ} {N₂ : ℕ} (hh : 0 ≤ h) (hc : 0 ≤ c)
    (hN₂ : 0 < N₂) (V A d : ℕ → ℝ) (hA : ∀ j ≤ N₂, 0 ≤ A j) (hd : ∀ j < N₂, 0 ≤ d j)
    (hshift : ∀ j < N₂, V (j + 1) ≤ c * A j + d j) :
    discreteTrap h 0 N₂ V ≤
      h * (V 0 / 2) + c * discreteTrap h 0 N₂ A + h * (c * A 0 / 2) +
        ∑ j ∈ Finset.Ico 0 N₂, h * d j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN₂.ne'
  have hsharp : discreteTrap h 0 (m + 1) V ≤ h * (V 0 / 2) + c * discreteTrap h 0 m A +
      h * (c * A 0 / 2) + ∑ j ∈ Finset.Ico 0 m, h * d j + h * (d m / 2) := by
    induction m with
    | zero =>
      rw [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton,
        discreteTrap_of_ge h le_rfl A, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero,
        add_zero]
      exact (mul_le_mul_of_nonneg_left (by linarith [hshift 0 Nat.zero_lt_one] :
        (V 0 + V 1) / 2 ≤ V 0 / 2 + c * A 0 / 2 + d 0 / 2) hh).trans_eq (by ring)
    | succ k ih =>
      have hk := ih (Nat.succ_pos k) (fun j hj ↦ hA j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hshift j (Nat.lt_succ_of_lt hj))
      rw [← discreteTrap_add_adjacent h (Nat.zero_le (k + 1)) (Nat.le_succ (k + 1)) V,
        ← discreteTrap_add_adjacent h (Nat.zero_le k) (Nat.le_succ k) A,
        Finset.sum_Ico_succ_top (Nat.zero_le k)]
      have hlast : discreteTrap h (k + 1) (k + 2) V ≤
          c * discreteTrap h k (k + 1) A + h * (d k / 2) + h * (d (k + 1) / 2) := by
        simp only [discreteTrap_eq_sum_Ico, Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact (mul_le_mul_of_nonneg_left
          (by linarith [hshift k (by omega), hshift (k + 1) (by omega)] :
          (V (k + 1) + V (k + 2)) / 2 ≤ c * ((A k + A (k + 1)) / 2) + d k / 2 + d (k + 1) / 2)
          hh).trans_eq (by ring)
      linarith
  rw [← discreteTrap_add_adjacent h (Nat.zero_le m) (Nat.le_succ m) A,
    Finset.sum_Ico_succ_top (Nat.zero_le m)]
  have hnn : 0 ≤ discreteTrap h m (m + 1) A := discreteTrap_nonneg hh fun k hk ↦
    hA k (Finset.mem_Icc.mp hk).2
  have hdm : 0 ≤ d m := hd m (Nat.lt_succ_self m); nlinarith

private lemma sum_Ico_mul_abs_le_two_mul_discreteTrap {h : ℝ} (hh : 0 ≤ h) (N₂ : ℕ) (U : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 0 N₂, h * |U j| ≤ 2 * discreteTrap h 0 N₂ (fun j ↦ |U j|) := by
  rw [discreteTrap_eq_sum_Ico, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; have hnn : 0 ≤ |U (j + 1)| := abs_nonneg _; nlinarith

private lemma abs_piecewiseLinearAge_sub_le' (h : ℝ) (N₂ : ℕ) (U V : ℕ → ℝ) (τ : ℝ) :
    |piecewiseLinearAge h N₂ U τ - piecewiseLinearAge h N₂ V τ| ≤
      piecewiseLinearAge h N₂ (fun j ↦ |U j - V j|) τ := by
  rw [piecewiseLinearAge_apply, piecewiseLinearAge_apply, piecewiseLinearAge_apply]
  split_ifs with hc
  · obtain ⟨hh, hN₂, hτ⟩ := hc
    set j := min (N₂ - 1) ⌊τ / h⌋₊; set θ := (τ - (j : ℝ) * h) / h
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ((le_div_iff₀ hh).mp
      ((Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (div_nonneg hτ.1 hh.le)))))
      hh.le
    have hθ1 : θ ≤ 1 := (div_le_one hh).mpr <| by
      rcases le_or_gt ⌊τ / h⌋₊ (N₂ - 1) with hle | hgt
      · linarith [(div_lt_iff₀ hh).mp (show τ / h < (j : ℝ) + 1 by
          rw [show j = ⌊τ / h⌋₊ from Nat.min_eq_right hle]; exact Nat.lt_floor_add_one (τ / h))]
      · rw [show (j : ℝ) = (N₂ : ℝ) - 1 by
          rw [show j = N₂ - 1 from Nat.min_eq_left hgt.le, Nat.cast_sub hN₂, Nat.cast_one]]
        linarith [hτ.2]
    rw [show (1 - θ) * U j + θ * U (j + 1) - ((1 - θ) * V j + θ * V (j + 1)) =
      (1 - θ) * (U j - V j) + θ * (U (j + 1) - V (j + 1)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
  · simp

private lemma discrete_euler_perturbation_le
    (r a s b k g ζ μ_M ρ ν τ_star T_1 τ_max B_max_bd M_μB_bd R_num : ℝ)
    (hT : 0 ≤ T_1) (hB_bd : 0 ≤ B_max_bd) (hμ_bd : 0 ≤ M_μB_bd) (hR_num : 0 ≤ R_num) :
    ∃ h_disc C_stab : ℝ, 0 < h_disc ∧ 0 ≤ C_stab ∧
      ∀ ⦃δ h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄ ⦃B_tilde μ_B B_p μ_p u₀ : ℝ → ℝ⦄ ⦃x₀ : ℝ⦄,
        0 ≤ δ → C_stab * δ ≤ 1 → 0 < h → h ≤ h_disc → 0 < N₂ → (N₂ : ℝ) * h = τ_max →
        (∀ τ ∈ Icc 0 τ_max, |B_tilde τ| ≤ B_max_bd) → (∀ τ ∈ Icc 0 τ_max, |B_p τ| ≤ B_max_bd) →
        (∀ τ ∈ Icc 0 τ_max, |μ_B τ| ≤ M_μB_bd) → (∀ τ ∈ Icc 0 τ_max, |μ_p τ| ≤ M_μB_bd) →
        (∀ τ ∈ Icc 0 τ_max, |B_tilde τ - B_p τ| ≤ δ) →
        (∀ τ ∈ Icc 0 τ_max, |μ_B τ - μ_p τ| ≤ δ) →
        (∀ m : ℕ, (m : ℝ) * h ≤ T_1 → discreteTotalNorm h N₂
          (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ m)
          (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ m) ≤ R_num) →
        ∀ m : ℕ, (m : ℝ) * h ≤ T_1 →
          let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
          let X_p := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
          let U_p := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
          |X m - X_p m| + discreteTrap h 0 N₂ (fun j ↦ |U m j - U_p m j|) +
            h * |U m 0 - U_p m 0| ≤ C_stab * δ := by
  set R' : ℝ := R_num + 1; have hR'_nn : 0 ≤ R' := by dsimp [R']; linarith
  set C_dx : ℝ :=
    |r| + |a| * (R' + R_num) + 2 * |s| * R_num + 2 * |b| * R_num + 2 * R' * (|s| + |b|)
  set B_max : ℝ := |k| * R' + B_max_bd * (1 + Real.exp (|ζ| * R'))
  set L_B : ℝ := |k| + B_max_bd * |ζ| * Real.exp (|ζ| * R')
  set C_db : ℝ := max B_max (L_B * R_num); set C_dbδ : ℝ := (1 + Real.exp (|ζ| * R')) * R_num
  set μ_max : ℝ := |g| * R' + M_μB_bd + |μ_M| * Real.exp (|ρ| * R')
  set L_d : ℝ := |g| + |μ_M| * |ρ| * Real.exp (|ρ| * R')
  have hCdx_nn : 0 ≤ C_dx := by positivity
  have hBmax_nn : 0 ≤ B_max := (by positivity); have hLB_nn : 0 ≤ L_B := (by positivity)
  have hCdb_nn : 0 ≤ C_db := hBmax_nn.trans (le_max_left _ _)
  have hCdbδ_nn : 0 ≤ C_dbδ := (by positivity); have hμmax_nn : 0 ≤ μ_max := (by positivity)
  have hLd_nn : 0 ≤ L_d := by positivity
  set C₁ : ℝ := μ_max + C_dx + 2 * R_num * L_d + 3 / 2 * C_db + 1
  set C₂ : ℝ := 2 * R_num + 3 / 2 * C_dbδ
  have hC₁_pos : 0 < C₁ := (by positivity); have hC₂_nn : 0 ≤ C₂ := (by positivity)
  set h_disc : ℝ := 1 / (μ_max + 1); set C_stab : ℝ := (Real.exp (C₁ * T_1) - 1) * (C₂ / C₁)
  have hhdisc_pos : 0 < h_disc := by positivity
  have hCstab_nn : 0 ≤ C_stab := mul_nonneg
    (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hC₁_pos.le hT))) (div_nonneg hC₂_nn hC₁_pos.le)
  refine ⟨h_disc, C_stab, hhdisc_pos, hCstab_nn, fun {δ h N₁ N₂ B_tilde μ_B B_p μ_p u₀ x₀}
      hδ_nn hCδ hh_pos hh_le hN₂_pos hN2τ hB_bdd hBp_bdd hμB_bdd hμp_bdd hB_diff hμ_diff
      hRp m hm ↦ ?_⟩
  let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let X_p := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
  let U_p := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
  let E_u (k : ℕ) := discreteTrap h 0 N₂ (fun j ↦ |U k j - U_p k j|)
  let Φ (k : ℕ) := |X k - X_p k| + E_u k + h * |U k 0 - U_p k 0|
  have hμ_le : h * μ_max ≤ 1 := (mul_le_mul_of_nonneg_right hh_le hμmax_nn).trans
    ((mul_le_mul_of_nonneg_left (by linarith : μ_max ≤ μ_max + 1) (by positivity)).trans_eq
      (one_div_mul_cancel (by linarith)))
  have hΦ_ind : ∀ m' : ℕ, (m' : ℝ) * h ≤ T_1 →
      Φ m' ≤ (Real.exp (C₁ * ((m' : ℝ) * h)) - 1) * (C₂ / C₁) * δ := by
    intro m'; induction m' with
    | zero =>
      intro _; have hEu0 : E_u 0 = 0 := by simp [E_u, U, U_p]
      simp [Φ, X, X_p, U, U_p, hEu0]
    | succ m ih =>
      intro hm1
      have hm_le : (m : ℝ) * h ≤ T_1 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m.le_succ) hh_pos.le).trans hm1
      have hΦm := ih hm_le
      have hΦm_le_one : Φ m ≤ 1 := (hΦm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (sub_le_sub_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le hC₁_pos.le)) 1)
          (div_nonneg hC₂_nn hC₁_pos.le)) hδ_nn)).trans hCδ
      have hEum_nn : 0 ≤ E_u m := discreteTrap_nonneg hh_pos.le fun _ _ ↦ abs_nonneg _
      have hXp_norm := hRp m hm_le; rw [discreteTotalNorm_apply] at hXp_norm
      have hXp_R : |X_p m| ≤ R_num := by linarith [discreteAbsNorm_nonneg hh_pos.le N₂ (U_p m)]
      have hUp_trap : discreteTrap h 0 N₂ (fun j ↦ |U_p m j|) ≤ R_num := by
        rw [← discreteAbsNorm_apply]; linarith [abs_nonneg (X_p m)]
      have hXm_diff_le : |X m - X_p m| ≤ 1 := by
        have : 0 ≤ h * |U m 0 - U_p m 0| := mul_nonneg hh_pos.le (abs_nonneg _)
        dsimp [Φ] at hΦm_le_one; linarith
      have hXm_R : |X m| ≤ R' := by dsimp [R']; linarith [abs_sub_abs_le_abs_sub (X m) (X_p m)]
      have hXpm_R' : |X_p m| ≤ R' := hXp_R.trans (by dsimp [R']; linarith)
      have hY_p := discreteY_abs_le_two_mul_discreteTrap hh_pos.le hN₂_pos (N₁ := N₁) (V := U_p m)
        fun _ hj ↦ eulerPredator_eq_zero_of_gt' hj
      have hY1p_R : |discreteY1 h N₁ (U_p m)| ≤ 2 * R_num := hY_p.1.trans (by linarith)
      have hY2p_R : |discreteY2 h N₁ N₂ (U_p m)| ≤ 2 * R_num := hY_p.2.trans (by linarith)
      have hY_d := discreteY_abs_le_two_mul_discreteTrap hh_pos.le hN₂_pos (N₁ := N₁)
        (V := fun j ↦ U m j - U_p m j) fun j hj ↦ by
          simp [U, U_p, eulerPredator_eq_zero_of_gt' hj]
      have hY1_d : |discreteY1 h N₁ (U m) - discreteY1 h N₁ (U_p m)| ≤ 2 * E_u m := by
        rw [discreteY1_apply, discreteY1_apply, ← discreteTrap_sub]
        simpa [discreteY1_apply, E_u] using hY_d.1
      have hY2_d : |discreteY2 h N₁ N₂ (U m) - discreteY2 h N₁ N₂ (U_p m)| ≤ 2 * E_u m := by
        rw [discreteY2_apply, discreteY2_apply, ← discreteTrap_sub]
        simpa [discreteY2_apply, E_u] using hY_d.2
      have hX_step : |X (m + 1) - X_p (m + 1)| ≤
          |X m - X_p m| + C_dx * h * (|X m - X_p m| + E_u m) := by
        set Y1 := discreteY1 h N₁ (U m); set Y2 := discreteY2 h N₁ N₂ (U m)
        set Y1p := discreteY1 h N₁ (U_p m); set Y2p := discreteY2 h N₁ N₂ (U_p m)
        have halg : X (m + 1) - X_p (m + 1) = (X m - X_p m) + h * ((X m - X_p m) *
            (r - a * (X m + X_p m) + s * Y1p - b * Y2p) +
            X m * (s * (Y1 - Y1p) - b * (Y2 - Y2p))) := by
          dsimp only [X, X_p]
          rw [eulerPrey_succ, eulerPrey_succ, eulerPreyStep_apply, eulerPreyStep_apply]; ring
        have h1 : |r - a * (X m + X_p m) + s * Y1p - b * Y2p| ≤
            |r| + |a| * (R' + R_num) + 2 * |s| * R_num + 2 * |b| * R_num := by
          have hax : |a * (X m + X_p m)| ≤ |a| * (R' + R_num) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left
              ((abs_add_le _ _).trans (add_le_add hXm_R hXp_R)) (abs_nonneg _)
          have hs1 : |s * Y1p| ≤ 2 * |s| * R_num := by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hY1p_R (abs_nonneg _)).trans_eq (by ring)
          have hb2 : |b * Y2p| ≤ 2 * |b| * R_num := by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hY2p_R (abs_nonneg _)).trans_eq (by ring)
          linarith [abs_sub (r - a * (X m + X_p m) + s * Y1p) (b * Y2p),
            abs_add_le (r - a * (X m + X_p m)) (s * Y1p), abs_sub r (a * (X m + X_p m))]
        have hsb : |s * (Y1 - Y1p) - b * (Y2 - Y2p)| ≤ 2 * (|s| + |b|) * E_u m := by
          have h1s := (abs_mul s _).trans_le (mul_le_mul_of_nonneg_left hY1_d (abs_nonneg s))
          have h2b := (abs_mul b _).trans_le (mul_le_mul_of_nonneg_left hY2_d (abs_nonneg b))
          linarith [abs_sub (s * (Y1 - Y1p)) (b * (Y2 - Y2p))]
        have ht1 : |(X m - X_p m) * (r - a * (X m + X_p m) + s * Y1p - b * Y2p)| ≤
            (|r| + |a| * (R' + R_num) + 2 * |s| * R_num + 2 * |b| * R_num) * |X m - X_p m| := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_comm _ _)
        have h2 : |X m * (s * (Y1 - Y1p) - b * (Y2 - Y2p))| ≤ 2 * R' * (|s| + |b|) * E_u m := by
          rw [abs_mul]; exact (mul_le_mul hXm_R hsb (abs_nonneg _) hR'_nn).trans_eq (by ring)
        have hprod : |(X m - X_p m) * (r - a * (X m + X_p m) + s * Y1p - b * Y2p) +
            X m * (s * (Y1 - Y1p) - b * (Y2 - Y2p))| ≤ C_dx * (|X m - X_p m| + E_u m) := by
          have hdx_n : 0 ≤ (|r| + |a| * (R' + R_num) + 2 * |s| * R_num + 2 * |b| * R_num) *
              E_u m := by positivity
          have h2r_n : 0 ≤ 2 * R' * (|s| + |b|) * |X m - X_p m| := by positivity
          have h_sum := (abs_add_le _ _).trans (add_le_add ht1 h2); dsimp [C_dx]; linarith
        rw [halg]; refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul, abs_of_pos hh_pos]
        exact (mul_le_mul_of_nonneg_left hprod hh_pos.le).trans_eq (by ring)
      have hbd_step : |U (m + 1) 0 - U_p (m + 1) 0| ≤
          C_db * (|X m - X_p m| + E_u m) + C_dbδ * δ := by
        dsimp only [U, U_p]; rw [eulerPredator_succ, eulerPredator_succ, eulerPredatorStep_zero,
          eulerPredatorStep_zero]
        set B1 := discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U m)
        set B2 := discreteBirth k ζ ν τ_star B_tilde h N₂ (X m) (U_p m)
        set B3 := discreteBirth k ζ ν τ_star B_tilde h N₂ (X_p m) (U_p m)
        set B4 := discreteBirth k ζ ν τ_star B_p h N₂ (X_p m) (U_p m)
        have hjmem : ∀ j ∈ Finset.Icc 0 N₂, (j : ℝ) * h ∈ Icc 0 τ_max := fun j hj ↦ ⟨by positivity,
          hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2) hh_pos.le⟩
        have hB12 : |B1 - B2| ≤ B_max * E_u m := by
          dsimp [B1, B2, E_u]; rw [discreteBirth_apply, discreteBirth_apply, ← discreteTrap_sub]
          refine (abs_discreteTrap_le hh_pos.le 0 N₂ _).trans ?_; rw [← discreteTrap_const_mul]
          refine discreteTrap_mono hh_pos.le fun j hj ↦ ?_
          rw [← mul_sub, abs_mul]
          exact mul_le_mul_of_nonneg_right
            ((birthRate_bound_lip hB_bd).1 hXm_R (hB_bdd _ (hjmem j hj))) (abs_nonneg _)
        have hB23 : |B2 - B3| ≤ L_B * R_num * |X m - X_p m| := by
          dsimp [B2, B3]; rw [discreteBirth_apply, discreteBirth_apply, ← discreteTrap_sub]
          refine (abs_discreteTrap_le hh_pos.le 0 N₂ _).trans ?_
          refine (discreteTrap_mono hh_pos.le (V := fun j ↦ (L_B * |X m - X_p m|) * |U_p m j|)
            fun j hj ↦ ?_).trans ?_
          · rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((birthRate_bound_lip hB_bd).2 hXm_R hXpm_R' (hB_bdd _ (hjmem j hj))) (abs_nonneg _)
          · rw [discreteTrap_const_mul]
            exact (mul_le_mul_of_nonneg_left hUp_trap (by positivity)).trans_eq (by ring)
        have hB34 : |B3 - B4| ≤ C_dbδ * δ := by
          dsimp [B3, B4]; rw [discreteBirth_apply, discreteBirth_apply, ← discreteTrap_sub]
          refine (abs_discreteTrap_le hh_pos.le 0 N₂ _).trans ?_
          refine (discreteTrap_mono hh_pos.le
            (V := fun j ↦ ((1 + Real.exp (|ζ| * R')) * δ) * |U_p m j|) fun j hj ↦ ?_).trans ?_
          · rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right ((abs_birthRate_sub_B_le hXpm_R').trans
              (mul_le_mul_of_nonneg_left (hB_diff _ (hjmem j hj)) (by positivity))) (abs_nonneg _)
          · rw [discreteTrap_const_mul]
            exact (mul_le_mul_of_nonneg_left hUp_trap (by positivity)).trans_eq
              (by dsimp [C_dbδ]; ring)
        have hC1 : B_max * E_u m + L_B * R_num * |X m - X_p m| ≤ C_db * (|X m - X_p m| + E_u m) :=
          (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hEum_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))).trans_eq (by ring)
        linarith [abs_sub_le B1 B2 B4, abs_sub_le B2 B3 B4]
      let V j := |U (m + 1) j - U_p (m + 1) j|; let A j := |U m j - U_p m j|
      let d_j j := h * (L_d * |X m - X_p m| + δ) * |U_p m j|
      have hd_nn (j : ℕ) : 0 ≤ d_j j := mul_nonneg (mul_nonneg hh_pos.le
        (add_nonneg (mul_nonneg hLd_nn (abs_nonneg _)) hδ_nn)) (abs_nonneg _)
      have hchar_step : ∀ j < N₂, V (j + 1) ≤ (1 + h * μ_max) * A j + d_j j := fun j hj ↦ by
        have hjh : (j : ℝ) * h ∈ Icc 0 τ_max := ⟨by positivity,
          hN2τ ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hh_pos.le⟩
        set μ_num := deathRate g μ_M ρ ν τ_star μ_B (X m) ((j : ℝ) * h)
        set μ_p_num := deathRate g μ_M ρ ν τ_star μ_p (X_p m) ((j : ℝ) * h)
        have hU_succ : U (m + 1) (j + 1) = U m j * (1 - h * μ_num) := by
          dsimp [U]; rw [eulerPredator_succ]
          exact eulerPredatorStep_succ_of_le k g ζ μ_M ρ ν τ_star B_tilde μ_B h hj (X m) (U m)
        have hUp_succ : U_p (m + 1) (j + 1) = U_p m j * (1 - h * μ_p_num) := by
          dsimp [U_p]; rw [eulerPredator_succ]
          exact eulerPredatorStep_succ_of_le k g ζ μ_M ρ ν τ_star B_p μ_p h hj (X_p m) (U_p m)
        have hSnum : |1 - h * μ_num| ≤ 1 + h * μ_max := (abs_sub 1 (h * μ_num)).trans <| by
          rw [abs_one, abs_mul, abs_of_pos hh_pos]; exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (deathRate_bound hμB_bdd hXm_R hjh) hh_pos.le)
        have hμ_diff_pt : |μ_p_num - μ_num| ≤ L_d * |X m - X_p m| + δ := by
          have hsp : μ_p_num - μ_num = (deathRate g μ_M ρ ν τ_star μ_B (X_p m) ((j : ℝ) * h) -
              deathRate g μ_M ρ ν τ_star μ_B (X m) ((j : ℝ) * h)) +
              (μ_p ((j : ℝ) * h) - μ_B ((j : ℝ) * h)) := by
            dsimp [μ_p_num, μ_num]; rw [deathRate_apply, deathRate_apply, deathRate_apply]; ring
          have hdx := abs_deathRate_sub_x_le (g := g) (μ_M := μ_M) (ρ := ρ) (ν := ν)
            (τ_star := τ_star) (μ_B := μ_B) (τ := (j : ℝ) * h) hXpm_R' hXm_R
          rw [abs_sub_comm (X_p m)] at hdx; rw [hsp]
          exact (abs_add_le _ _).trans (add_le_add hdx (by rw [abs_sub_comm]; exact hμ_diff _ hjh))
        dsimp [V, A, d_j]; rw [show U (m + 1) (j + 1) - U_p (m + 1) (j + 1) =
          (U m j - U_p m j) * (1 - h * μ_num) + U_p m j * (h * (μ_p_num - μ_num)) by
          rw [hU_succ, hUp_succ]; ring]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact (mul_le_mul_of_nonneg_left hSnum (abs_nonneg _)).trans_eq (mul_comm _ _)
        · rw [abs_mul, abs_mul, abs_of_pos hh_pos]; exact (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hμ_diff_pt hh_pos.le) (abs_nonneg _)).trans_eq (by ring)
      have htrap_u := discreteTrap_shift_add_le' hh_pos.le (c := 1 + h * μ_max) (by positivity)
        hN₂_pos V A d_j (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hd_nn j) hchar_step
      have hsum_d : ∑ j ∈ Finset.Ico 0 N₂, h * d_j j ≤
          2 * R_num * L_d * h * |X m - X_p m| + 2 * R_num * δ * h := by
        have hfact : ∑ j ∈ Finset.Ico 0 N₂, h * d_j j =
            h * (L_d * |X m - X_p m| + δ) * ∑ j ∈ Finset.Ico 0 N₂, h * |U_p m j| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [d_j]; ring
        have hsum_u := (sum_Ico_mul_abs_le_two_mul_discreteTrap hh_pos.le N₂ (U_p m)).trans
          (mul_le_mul_of_nonneg_left hUp_trap zero_le_two)
        rw [hfact]; exact (mul_le_mul_of_nonneg_left hsum_u (mul_nonneg hh_pos.le
          (add_nonneg (mul_nonneg hLd_nn (abs_nonneg _)) hδ_nn))).trans_eq (by ring)
      have hA0_le : h * ((1 + h * μ_max) * A 0 / 2) ≤ h * A 0 := by
        rw [show h * ((1 + h * μ_max) * A 0 / 2) = ((1 + h * μ_max) / 2) * (h * A 0) by ring]
        exact mul_le_of_le_one_left (mul_nonneg hh_pos.le (abs_nonneg _)) (by linarith [hμ_le])
      have hEu1 : E_u (m + 1) ≤ h * (|U (m + 1) 0 - U_p (m + 1) 0| / 2) +
          (1 + h * μ_max) * E_u m + h * |U m 0 - U_p m 0| +
          2 * R_num * L_d * h * |X m - X_p m| + 2 * R_num * δ * h := by
        dsimp [V, A, E_u] at htrap_u hA0_le ⊢; linarith
      have hΦ_step : Φ (m + 1) ≤ (1 + C₁ * h) * Φ m + C₂ * δ * h := by
        set a₁ : ℝ := |X m - X_p m|; set a₂ : ℝ := E_u m; set a₃ : ℝ := h * |U m 0 - U_p m 0|
        have h_b1 := mul_le_mul_of_nonneg_left hbd_step (by positivity : 0 ≤ 3 / 2 * h)
        have h_half : h * (|U (m + 1) 0 - U_p (m + 1) 0| / 2) + h * |U (m + 1) 0 - U_p (m + 1) 0| =
            3 / 2 * h * |U (m + 1) 0 - U_p (m + 1) 0| := by ring
        have h_rem : 0 ≤ (μ_max + 1) * (h * a₁) + (2 * R_num * L_d + 1) * (h * a₂) +
            C₁ * (h * a₃) := by positivity
        have h_id : (1 + C₁ * h) * Φ m + C₂ * δ * h - (a₁ + C_dx * h * (a₁ + a₂) +
            (1 + h * μ_max) * a₂ + a₃ + 2 * R_num * L_d * h * a₁ + 2 * R_num * δ * h +
            3 / 2 * h * (C_db * (a₁ + a₂) + C_dbδ * δ)) =
            (μ_max + 1) * (h * a₁) + (2 * R_num * L_d + 1) * (h * a₂) + C₁ * (h * a₃) := by
          dsimp [Φ, C₁, C₂]; ring
        dsimp [Φ]; linarith
      have hC1ne : C₁ ≠ 0 := hC₁_pos.ne'
      have hexp_mul : (1 + C₁ * h) * ((Real.exp (C₁ * ((m : ℝ) * h)) - 1) * (C₂ / C₁) * δ) +
          C₂ * δ * h = ((1 + C₁ * h) * Real.exp (C₁ * ((m : ℝ) * h)) - 1) * (C₂ / C₁) * δ := by
        field_simp; ring
      have hexp_le : (1 + C₁ * h) * Real.exp (C₁ * ((m : ℝ) * h)) ≤
          Real.exp (C₁ * (((m + 1 : ℕ) : ℝ) * h)) :=
        (mul_le_mul_of_nonneg_right ((add_comm 1 (C₁ * h)).trans_le (Real.add_one_le_exp (C₁ * h)))
          (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; push_cast; ring)
      refine (hΦ_step.trans
        (add_le_add (mul_le_mul_of_nonneg_left hΦm (by positivity)) le_rfl)).trans ?_
      rw [hexp_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_right hexp_le 1)
        (div_nonneg hC₂_nn hC₁_pos.le)) hδ_nn
  dsimp only
  exact (hΦ_ind m hm).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hC₁_pos.le)) 1)
    (div_nonneg hC₂_nn hC₁_pos.le)) hδ_nn)

/-! ## Public Continuous-Data Convergence Theorems -/

/-- Global convergence in `PreyPredatorSpace ((N₂ : ℝ) * h)` of the Forward-Euler + Trapezoidal
discretization under continuity alone (`ContinuousOn B_tilde (Ici 0)` and
`ContinuousOn μ_B (Ici 0)`), without requiring piecewise smoothness of `B_tilde` or `μ_B` or
ordering `N₁ ≤ N₂`. -/
theorem eulerTrajectory_continuous_convergence
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_cont : ContinuousOn B_tilde (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u) :
    ∀ ε > 0, ∃ h_max : ℝ, 0 < h_max ∧
      ∀ ⦃h : ℝ⦄ ⦃N₁ N₂ : ℕ⦄, 0 < h → h ≤ h_max → 0 < N₂ →
        (N₁ : ℝ) * h = τ_star → (N₂ : ℝ) * h = maxAge τ_0max T_1 →
        ∀ n : ℕ, (n : ℝ) * h ≤ T_1 →
          ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
            exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ ε := by
  set τ_max : ℝ := maxAge τ_0max T_1
  have hmax_nn : 0 ≤ τ_max := by dsimp [τ_max]; rw [maxAge_apply]; linarith
  obtain ⟨R_sol, B₀, M_μB, C_exact, hRsol_nn, _, _, hCex_nn, _, hB₀, hμB_bdd, h_ex_pert⟩ :=
    exists_exact_perturbation_bound hT hτ_star hτ0 hu₀_smooth hu₀_supp hB_cont hB_bdd hμB_cont hsol
  set R_num : ℝ := 4 * (2 * R_sol + 3)
  obtain ⟨h_disc, C_stab, hhdisc_pos, hCstab_nn, h_disc_pert⟩ :=
    discrete_euler_perturbation_le r a s b k g ζ μ_M ρ ν τ_star T_1 τ_max (B₀ + 1) (M_μB + 1)
      R_num hT.le (by linarith) (by linarith) (by dsimp [R_num]; linarith)
  intro ε hε
  set δ : ℝ := min 1 (min (1 / (C_exact + 1)) (min (1 / (C_stab + 1))
    (min (ε / (3 * (C_exact + 1))) (ε / (3 * (C_stab + 1))))))
  have hδ_pos : 0 < δ := by positivity
  have hmul_ratio : ∀ {C B x_v : ℝ}, 0 ≤ C → 0 ≤ B → x_v ≤ B / (C + 1) → C * x_v ≤ B :=
    fun {C B x_v} hC hB hle ↦ (mul_le_mul_of_nonneg_left hle hC).trans <|
      (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1)
        (div_nonneg hB (by linarith))).trans_eq (mul_div_cancel₀ B (by linarith))
  have hCex_one : C_exact * δ ≤ 1 := hmul_ratio hCex_nn zero_le_one
    ((min_le_right _ _).trans (min_le_left _ _))
  have hCstab_one : C_stab * δ ≤ 1 := hmul_ratio hCstab_nn zero_le_one
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCex_eps : C_exact * δ ≤ ε / 3 := hmul_ratio hCex_nn (by positivity) <| by
    rw [div_div]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hCstab_eps : C_stab * δ ≤ ε / 3 := hmul_ratio hCstab_nn (by positivity) <| by
    rw [div_div]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨B_p, hBp_cont, hBp_smooth, hBp_bdd', hB_diff⟩ :=
    exists_poly_clamped_approx hmax_nn hB_cont hδ_pos (fun τ hτ ↦ hB₀ τ hτ.1)
  obtain ⟨μ_p, hμp_cont, hμp_smooth, hμp_bdd', hμ_diff⟩ :=
    exists_poly_clamped_approx hmax_nn hμB_cont hδ_pos hμB_bdd
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hBp_bdd : ∀ τ : ℝ, 0 ≤ τ → |B_p τ| ≤ B₀ + 1 := fun τ _ ↦ (hBp_bdd' τ).trans (by linarith)
  have hμp_bdd : ∀ τ ∈ Icc 0 τ_max, |μ_p τ| ≤ M_μB + 1 := fun τ _ ↦ (hμp_bdd' τ).trans (by linarith)
  obtain ⟨x_p, u_p, hsol_p, hp_le, h_ex_diff⟩ :=
    h_ex_pert hδ_pos hδ_le1 hCex_one hBp_cont hμp_cont hBp_bdd hμp_bdd hB_diff hμ_diff
  obtain ⟨h_p, A_p, hhp_pos, hAp_nn, hrate_p⟩ := eulerTrajectory_convergence_rate hT hτ_star hτ0
    hu₀_smooth hu₀_supp hBp_smooth hμp_cont hμp_smooth hsol_p
  set h_max : ℝ := min h_p (min h_disc (min (1 / (A_p + 1)) (ε / (3 * (A_p + 1)))))
  refine ⟨h_max, by positivity, fun {h N₁ N₂} hh_pos hh_le hN₂_pos hN1τ hN2τ n hn ↦ ?_⟩
  have hh_p : h ≤ h_p := hh_le.trans (min_le_left _ _)
  have hh_disc : h ≤ h_disc := hh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hAp_one : A_p * h ≤ 1 := hmul_ratio hAp_nn zero_le_one
    (hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hAp_eps : A_p * h ≤ ε / 3 := hmul_ratio hAp_nn (by positivity) <| by
    rw [div_div]
    exact hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let X := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let U := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀
  let X_p := eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
  let U_p := eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀
  have hRp : ∀ m : ℕ, (m : ℝ) * h ≤ T_1 → discreteTotalNorm h N₂ (X_p m) (U_p m) ≤ R_num := by
    intro m hm; have hm_Icc : (m : ℝ) * h ∈ Icc 0 T_1 := ⟨by positivity, hm⟩
    have h_err := (hrate_p hh_pos hh_p hN₂_pos hN1τ hN2τ m hm).trans hAp_one
    have h_ex_bd : ‖exactStateLp ((N₂ : ℝ) * h) (x_p ((m : ℝ) * h)) (u_p ((m : ℝ) * h))‖ ≤
        2 * R_sol + 2 := (norm_exactStateLp_le (hsol_p.integrableOn hm_Icc)).trans (hp_le _ hm_Icc)
    have h_num_bd : ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ m‖ ≤
        2 * R_sol + 3 := by
      linarith [norm_sub_norm_le
        (eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ m)
        (exactStateLp ((N₂ : ℝ) * h) (x_p ((m : ℝ) * h)) (u_p ((m : ℝ) * h)))]
    have h_l1_eq : ∫ τ in Icc 0 ((N₂ : ℝ) * h), |piecewiseLinearAge h N₂ (U_p m) τ| =
        ∫ τ in Icc 0 ((N₂ : ℝ) * h), |(eulerStateLp h N₂ (X_p m) (U_p m)).snd τ| :=
      integral_congr_ae ((eulerStateLp_snd_coe_ae h N₂ (X_p m) (U_p m)).symm.mono
        fun _ hτ ↦ congrArg abs hτ)
    have h_four := discreteAbsNorm_le_four_mul_integral_piecewiseLinearAge hh_pos N₂ (U_p m)
    rw [discreteTotalNorm_apply]; rw [eulerTrajectoryLp_apply,
      norm_preyPredatorSpace_eq_abs_add_integral, eulerStateLp_fst, ← h_l1_eq] at h_num_bd
    have hXp_nn : 0 ≤ |X_p m| := abs_nonneg _; dsimp [R_num]; linarith
  have h_disc_n := h_disc_pert hδ_pos.le hCstab_one hh_pos hh_disc hN₂_pos hN2τ
    (fun τ hτ ↦ (hB₀ τ hτ.1).trans (by linarith)) (fun τ hτ ↦ hBp_bdd τ hτ.1)
    (fun τ hτ ↦ (hμB_bdd τ hτ).trans (by linarith)) hμp_bdd hB_diff hμ_diff hRp n hn
  have h_term1 : ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B h N₁ N₂ x₀ u₀ n -
      eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ n‖ ≤ ε / 3 := by
    rw [eulerTrajectoryLp_apply, eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq,
      ← exactStateLp_piecewiseLinearAge_eq, norm_exactStateLp_sub_eq
      (continuousOn_piecewiseLinearAge h N₂ _).integrableOn_Icc
      (continuousOn_piecewiseLinearAge h N₂ _).integrableOn_Icc]
    have h_quad := integral_piecewiseLinearAge_Icc (fun j ↦ |U n j - U_p n j|) hh_pos
      (Nat.zero_le N₂) le_rfl
    rw [Nat.cast_zero, zero_mul] at h_quad
    have h_int_le : ∫ τ in Icc 0 ((N₂ : ℝ) * h),
        |piecewiseLinearAge h N₂ (U n) τ - piecewiseLinearAge h N₂ (U_p n) τ| ≤
        discreteTrap h 0 N₂ (fun j ↦ |U n j - U_p n j|) :=
      (integral_mono ((continuousOn_piecewiseLinearAge h N₂ _).sub
        (continuousOn_piecewiseLinearAge h N₂ _)).abs.integrableOn_Icc
        (continuousOn_piecewiseLinearAge h N₂ _).integrableOn_Icc
        (abs_piecewiseLinearAge_sub_le' h N₂ (U n) (U_p n))).trans_eq h_quad
    have hbd_nn : 0 ≤ h * |U n 0 - U_p n 0| := mul_nonneg hh_pos.le (abs_nonneg _)
    change |X n - X_p n| + _ ≤ _; linarith [h_disc_n, hCstab_eps]
  have h_term2 : ‖eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ n -
      exactStateLp ((N₂ : ℝ) * h) (x_p ((n : ℝ) * h)) (u_p ((n : ℝ) * h))‖ ≤ ε / 3 :=
    (hrate_p hh_pos hh_p hN₂_pos hN1τ hN2τ n hn).trans hAp_eps
  have h_term3 : ‖exactStateLp ((N₂ : ℝ) * h) (x_p ((n : ℝ) * h)) (u_p ((n : ℝ) * h)) -
      exactStateLp ((N₂ : ℝ) * h) (x ((n : ℝ) * h)) (u ((n : ℝ) * h))‖ ≤ ε / 3 := by
    have hn_Icc : (n : ℝ) * h ∈ Icc 0 T_1 := ⟨by positivity, hn⟩
    rw [norm_exactStateLp_sub_eq ((hsol_p.integrableOn hn_Icc).mono_set Icc_subset_Ici_self)
      ((hsol.integrableOn hn_Icc).mono_set Icc_subset_Ici_self)]
    have h_int_le : ∫ τ in Icc 0 ((N₂ : ℝ) * h), |u_p ((n : ℝ) * h) τ - u ((n : ℝ) * h) τ| ≤
        ∫ τ in Ici 0, |u ((n : ℝ) * h) τ - u_p ((n : ℝ) * h) τ| := by
      rw [setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ abs_sub_comm _ _]
      exact setIntegral_mono_set ((hsol.integrableOn hn_Icc).sub (hsol_p.integrableOn hn_Icc)).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall Icc_subset_Ici_self)
    have h_ex_n := h_ex_diff ((n : ℝ) * h) hn_Icc
    rw [abs_sub_comm (x_p ((n : ℝ) * h))]; linarith
  exact ((norm_sub_le_norm_sub_add_norm_sub _
    (eulerTrajectoryLp r a s b k g ζ μ_M ρ ν τ_star B_p μ_p h N₁ N₂ x₀ u₀ n) _).trans
    (add_le_add h_term1 ((norm_sub_le_norm_sub_add_norm_sub _
      (exactStateLp ((N₂ : ℝ) * h) (x_p ((n : ℝ) * h)) (u_p ((n : ℝ) * h))) _).trans
      (add_le_add h_term2 h_term3)))).trans_eq (by ring)

/-- Dyadic Forward-Euler refinement sequence converges in `PreyPredatorSpace (maxAge τ_0max T_1)`
to the exact characteristic solution at time `t = n * h` (and hence is a `CauchySeq`) under
continuity alone of `B_tilde` and `μ_B` on `[0, ∞)`, without requiring `N₁ ≤ N₂`. -/
theorem tendsto_dyadic_eulerTrajectory_of_continuous
    {r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 τ_0max : ℝ} {B_tilde μ_B u₀ x : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T_1) (hτ_star : 0 ≤ τ_star) (hτ0 : 0 ≤ τ_0max)
    (hu₀_smooth : IsPiecewiseSmoothOn u₀ 0 τ_0max) (hu₀_supp : ∀ τ, τ_0max < τ → u₀ τ = 0)
    (hB_cont : ContinuousOn B_tilde (Ici 0))
    (hB_bdd : ∃ B₀ : ℝ, ∀ τ : ℝ, 0 ≤ τ → |B_tilde τ| ≤ B₀)
    (hμB_cont : ContinuousOn μ_B (Ici 0))
    (hsol : IsCharacteristicSolution r a s b k g ζ μ_M ρ ν τ_star x₀ T_1 B_tilde μ_B u₀ x u)
    {h : ℝ} {N₁ N₂ : ℕ} (hh : 0 < h) (hN₂ : 0 < N₂)
    (hN1τ : (N₁ : ℝ) * h = τ_star) (hN2τ : (N₂ : ℝ) * h = maxAge τ_0max T_1)
    {n : ℕ} (hn : (n : ℝ) * h ≤ T_1) :
    let approx := fun p : ℕ ↦ exactStateLp (maxAge τ_0max T_1)
      (eulerPrey r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
        (2 ^ p * N₂) x₀ u₀ (2 ^ p * n))
      (piecewiseLinearAge (h / 2 ^ p) (2 ^ p * N₂)
        (eulerPredator r a s b k g ζ μ_M ρ ν τ_star B_tilde μ_B (h / 2 ^ p) (2 ^ p * N₁)
          (2 ^ p * N₂) x₀ u₀ (2 ^ p * n)))
    Tendsto approx atTop
      (𝓝 (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) ∧
      CauchySeq approx := by
  have hconv := eulerTrajectory_continuous_convergence hT hτ_star hτ0 hu₀_smooth hu₀_supp
    hB_cont hB_bdd hμB_cont hsol
  intro approx
  have htend_step : Tendsto (fun p : ℕ ↦ h / (2 : ℝ) ^ p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have htend : Tendsto approx atTop
      (𝓝 (exactStateLp (maxAge τ_0max T_1) (x ((n : ℝ) * h)) (u ((n : ℝ) * h)))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨h_max, hh_max, hbd⟩ := hconv (ε / 2) (half_pos hε)
    obtain ⟨P, hP⟩ := eventually_atTop.mp (htend_step.eventually (Iic_mem_nhds hh_max))
    refine ⟨P, fun p hp ↦ ?_⟩
    have h2pos : (0 : ℝ) < 2 ^ p := by positivity
    have hNp1τ : ((2 ^ p * N₁ : ℕ) : ℝ) * (h / 2 ^ p) = τ_star := by
      push_cast; field_simp [h2pos.ne']; exact hN1τ
    have hNp2τ : ((2 ^ p * N₂ : ℕ) : ℝ) * (h / 2 ^ p) = maxAge τ_0max T_1 := by
      push_cast; field_simp [h2pos.ne']; exact hN2τ
    have htn : ((2 ^ p * n : ℕ) : ℝ) * (h / 2 ^ p) = (n : ℝ) * h := by
      push_cast; field_simp [h2pos.ne']
    have hr := hbd (div_pos hh h2pos) (hP p hp) (Nat.mul_pos (pow_pos (by norm_num) p) hN₂)
      hNp1τ hNp2τ (2 ^ p * n) (htn ▸ hn)
    dsimp [approx]
    rw [eulerTrajectoryLp_apply, ← exactStateLp_piecewiseLinearAge_eq, hNp2τ, htn] at hr
    rw [dist_eq_norm]; exact hr.trans_lt (half_lt_self hε)
  exact ⟨htend, htend.cauchySeq⟩

end Papers.arxiv_2502_19748
