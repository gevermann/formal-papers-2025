module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Puhalskii, "On tightness and exponential
   tightness in generalised Jackson networks", arXiv:2511.00873,
   https://arxiv.org/abs/2511.00873. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00873.PathBounds

import PaperLib.Probability.Concentration.ProhorovPeeling
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Large-Deviation Exponential Tightness for Generalised Jackson Networks

This module proves the stationary exponential queue-length tail bound and the large-deviation
exponential tightness statement (`Theorem \ref{the:tight}` Part 1, `\eqref{eq:26}`) for
A. Puhalskii, *"On tightness and exponential tightness in generalised Jackson networks"*
(`arXiv:2511.00873`, Section 2 `\label{sec:main-results-1}` and Section 4, *"Proof of the main
results."*):

1. **Quadratic MGF bounds for centered increments**: elementary second-order exponential moment
   bounds $\mathbb{E}[e^{t Y}] \le \exp(C_0 t^2)$ for centered random variables that are either
   bounded below by `-1` with finite exponential moment or bounded above by `1` with finite second
   moment.
2. **Stationary exponential tail (`exponential_tail_Q`)**: combining the Lyapunov telescoping bound
   `IsStationarySubcriticalGJN.measureReal_Q_ge_le_tsum_oscillation`, the primitive oscillation
   decomposition `IsStationarySubcriticalGJN.measureReal_oscillation_ge_le`, the exponential
   maximal partial-sum inequality `ProbabilityTheory.measureReal_exists_partialSum_ge_le_exp`, and
   equilibrium/initial-delay Cramér moment transfers gives
   $\mathbf{P}(Q_k(0) \ge x) \le C e^{-r x}$ for all $x \ge 0$ under standard Lean axioms.
3. **Large-deviation exponential tightness (`theorem_tight_part1`)**:
   $\lim_{x \to \infty} \limsup_{n \to \infty} \mathbf{P}(Q_k(0) / n \ge x)^{1/n} = 0$ for every
   station $k \in \mathcal{K}$ (`Theorem \ref{the:tight}` Part 1, `\eqref{eq:26}`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2511_00873

section QuadraticMGF

private lemma exp_mul_le_one_add_add_sq_mul_exp {s u : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u) :
    Real.exp (s * u) ≤ 1 + s * u + s ^ 2 * Real.exp u := by
  have hs_su : HasSum (fun n : ℕ ↦ (s * u) ^ n / (n ! : ℝ)) (Real.exp (s * u)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (s * u)
  have hsu : HasSum (fun n : ℕ ↦ (s * u) ^ (n + 2) / ((n + 2)! : ℝ))
      (Real.exp (s * u) - 1 - s * u) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hs_su
  have hs_u : HasSum (fun n : ℕ ↦ u ^ n / (n ! : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have hu1 : HasSum (fun n : ℕ ↦ u ^ (n + 2) / ((n + 2)! : ℝ)) (Real.exp u - 1 - u) := by
    simpa [Finset.sum_range_succ, sub_sub] using (hasSum_nat_add_iff' 2).2 hs_u
  have hu2 : HasSum (fun n : ℕ ↦ s ^ 2 * (u ^ (n + 2) / ((n + 2)! : ℝ)))
      (s ^ 2 * (Real.exp u - 1 - u)) := hu1.mul_left (s ^ 2)
  have hterm : ∀ n : ℕ, (s * u) ^ (n + 2) / ((n + 2)! : ℝ) ≤
      s ^ 2 * (u ^ (n + 2) / ((n + 2)! : ℝ)) := fun n ↦ by
    have hfac : (0 : ℝ) < ((n + 2)! : ℝ) := by positivity
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hfac, mul_pow, pow_add s n 2]
    have hsn : s ^ n ≤ 1 := pow_le_one₀ hs0 hs1
    have hu_nn : 0 ≤ u ^ (n + 2) := pow_nonneg hu (n + 2)
    calc s ^ n * s ^ 2 * u ^ (n + 2) = s ^ n * (s ^ 2 * u ^ (n + 2)) := by ring
      _ ≤ 1 * (s ^ 2 * u ^ (n + 2)) :=
            mul_le_mul_of_nonneg_right hsn (mul_nonneg (sq_nonneg s) hu_nn)
      _ = s ^ 2 * u ^ (n + 2) := one_mul _
  have hle := hasSum_le hterm hsu hu2
  nlinarith [sq_nonneg s]

private lemma exp_mul_le_of_ge_neg_one {θ₀ t y : ℝ}
    (hθ₀ : 0 < θ₀) (ht0 : 0 ≤ t) (ht : t ≤ θ₀) (hy : -1 ≤ y) :
    Real.exp (t * y) ≤ 1 + t * y + t ^ 2 * (1 / 2 + θ₀⁻¹ ^ 2 * Real.exp (θ₀ * y)) := by
  rcases le_total y 0 with hy0 | hy0
  · have h1 := Real.exp_le_one_add_add_sq_div_two_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht0 hy0)
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    have h2 : (t * y) ^ 2 / 2 ≤ t ^ 2 * (1 / 2) := by
      rw [mul_pow]; nlinarith [sq_nonneg t]
    have h3 : 0 ≤ t ^ 2 * (θ₀⁻¹ ^ 2 * Real.exp (θ₀ * y)) := by positivity
    linarith
  · have hs0 : 0 ≤ t / θ₀ := div_nonneg ht0 hθ₀.le
    have hs1 : t / θ₀ ≤ 1 := (div_le_one hθ₀).mpr ht
    have h1 := exp_mul_le_one_add_add_sq_mul_exp hs0 hs1 (mul_nonneg hθ₀.le hy0)
    have hmul : (t / θ₀) * (θ₀ * y) = t * y := by field_simp [hθ₀.ne']
    have hsq : (t / θ₀) ^ 2 = t ^ 2 * θ₀⁻¹ ^ 2 := by rw [div_eq_mul_inv, mul_pow]
    rw [hmul, hsq] at h1
    nlinarith [sq_nonneg t]

private lemma exp_mul_le_of_le_one {t y : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hy : y ≤ 1) :
    Real.exp (t * y) ≤ 1 + t * y + t ^ 2 * y ^ 2 := by
  have hty : t * y ≤ 1 := (mul_le_mul_of_nonneg_left hy ht0).trans (by linarith)
  have h1 := Real.exp_le_one_add_add_sq_div_of_le hty zero_le_one (by norm_num : (1 : ℝ) < 3)
  have hdiv : (t * y) ^ 2 / (2 * (1 - 1 / 3)) = (3 / 4) * (t ^ 2 * y ^ 2) := by ring
  rw [hdiv] at h1
  nlinarith [sq_nonneg t, sq_nonneg y]

private lemma exists_quad_mgf_of_lower_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_int : Integrable Y P) (hY_mean : ∫ ω, Y ω ∂P = 0)
    (hY_lb : ∀ ω, -1 ≤ Y ω) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hmgf : Integrable (fun ω ↦ Real.exp (θ₀ * Y ω)) P) :
    ∃ C₀ > 0, ∀ t : ℝ, 0 < t → t ≤ θ₀ →
      Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        ∫ ω, Real.exp (t * Y ω) ∂P ≤ Real.exp (C₀ * t ^ 2) := by
  let C₀ : ℝ := 1 / 2 + θ₀⁻¹ ^ 2 * ∫ ω, Real.exp (θ₀ * Y ω) ∂P
  have hC₀_pos : 0 < C₀ := by
    have hnn : 0 ≤ ∫ ω, Real.exp (θ₀ * Y ω) ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    dsimp [C₀]; positivity
  refine ⟨C₀, hC₀_pos, fun t ht0 ht ↦ ?_⟩
  have hint_t : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
    refine ((integrable_const (1 : ℝ)).fun_add hmgf).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rcases le_total (Y ω) 0 with hy | hy
    · have h1 : Real.exp (t * Y ω) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht0.le hy)
      linarith [Real.exp_pos (θ₀ * Y ω)]
    · have h1 : Real.exp (t * Y ω) ≤ Real.exp (θ₀ * Y ω) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hy)
      linarith
  refine ⟨hint_t, ?_⟩
  have hdom_int : Integrable
      (fun ω ↦ (1 + t * Y ω) + t ^ 2 * (1 / 2 + θ₀⁻¹ ^ 2 * Real.exp (θ₀ * Y ω))) P :=
    ((integrable_const (1 : ℝ)).fun_add (hY_int.const_mul t)).fun_add
      (((integrable_const (1 / 2 : ℝ)).fun_add (hmgf.const_mul (θ₀⁻¹ ^ 2))).const_mul (t ^ 2))
  have hmono := integral_mono hint_t hdom_int fun ω ↦
    exp_mul_le_of_ge_neg_one hθ₀ ht0.le ht (hY_lb ω)
  rw [integral_add ((integrable_const (1 : ℝ)).fun_add (hY_int.const_mul t))
      (((integrable_const (1 / 2 : ℝ)).fun_add (hmgf.const_mul (θ₀⁻¹ ^ 2))).const_mul (t ^ 2)),
    integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul t),
    integral_const_mul, integral_const_mul,
    integral_add (integrable_const (1 / 2 : ℝ)) (hmgf.const_mul (θ₀⁻¹ ^ 2)),
    integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    hY_mean, mul_zero, add_zero] at hmono
  have hC_eq : 1 + t ^ 2 * (1 / 2 + θ₀⁻¹ ^ 2 * ∫ ω, Real.exp (θ₀ * Y ω) ∂P) =
      C₀ * t ^ 2 + 1 := by dsimp [C₀]; ring
  rw [hC_eq] at hmono
  exact hmono.trans (Real.add_one_le_exp _)

private lemma exists_quad_mgf_of_upper_bdd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY_int : Integrable Y P) (hY_sq : Integrable (fun ω ↦ Y ω ^ 2) P)
    (hY_mean : ∫ ω, Y ω ∂P = 0) (hY_ub : ∀ ω, Y ω ≤ 1) :
    ∃ C₀ > 0, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (fun ω ↦ Real.exp (t * Y ω)) P ∧
        ∫ ω, Real.exp (t * Y ω) ∂P ≤ Real.exp (C₀ * t ^ 2) := by
  let C₀ : ℝ := (∫ ω, Y ω ^ 2 ∂P) + 1
  have hC₀_pos : 0 < C₀ := by
    have hnn : 0 ≤ ∫ ω, Y ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp [C₀]; linarith
  refine ⟨C₀, hC₀_pos, fun t ht0 ht1 ↦ ?_⟩
  have hint_t : Integrable (fun ω ↦ Real.exp (t * Y ω)) P := by
    refine (integrable_const (Real.exp 1)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul hY)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (hY_ub ω) ht0.le).trans (by linarith))
  refine ⟨hint_t, ?_⟩
  have hdom_int : Integrable (fun ω ↦ (1 + t * Y ω) + t ^ 2 * Y ω ^ 2) P :=
    ((integrable_const (1 : ℝ)).fun_add (hY_int.const_mul t)).fun_add (hY_sq.const_mul (t ^ 2))
  have hmono := integral_mono hint_t hdom_int fun ω ↦
    exp_mul_le_of_le_one ht0.le ht1 (hY_ub ω)
  rw [integral_add ((integrable_const (1 : ℝ)).fun_add (hY_int.const_mul t))
      (hY_sq.const_mul (t ^ 2)),
    integral_add (integrable_const (1 : ℝ)) (hY_int.const_mul t),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hY_mean, mul_zero, add_zero] at hmono
  have hstep : 1 + t ^ 2 * ∫ ω, Y ω ^ 2 ∂P ≤ C₀ * t ^ 2 + 1 := by
    dsimp [C₀]; nlinarith [sq_nonneg t]
  exact (hmono.trans hstep).trans (Real.add_one_le_exp _)

end QuadraticMGF

section ExponentialDecayHelpers

private lemma exists_exp_bound_max_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P)
    (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    {t₀ C₀ : ℝ} (ht₀ : 0 < t₀) (hC₀ : 0 < C₀)
    (hmgf : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      Integrable (fun ω ↦ Real.exp (t * Y 0 ω)) P ∧
        ∫ ω, Real.exp (t * Y 0 ω) ∂P ≤ Real.exp (C₀ * t ^ 2))
    (N : ℝ → ℕ) (a : ℝ → ℝ) {α β γ δ₀ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hN : ∀ z : ℝ, 0 < z → (N z : ℝ) ≤ α * z + β)
    (ha : ∀ z : ℝ, 0 < z → γ * z - δ₀ ≤ a z) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | ∃ m ≤ N z, a z ≤ ∑ j ∈ Finset.range m, Y j ω} ≤ C * Real.exp (-r * z) := by
  let t : ℝ := min t₀ (γ / (2 * α * C₀))
  have ht_pos : 0 < t := lt_min ht₀ (by positivity)
  have ht_le : t ≤ t₀ := min_le_left _ _
  have hαC : α * C₀ * t ≤ γ / 2 := by
    have h1 : t ≤ γ / (2 * α * C₀) := min_le_right _ _
    have hden : 0 < 2 * α * C₀ := by positivity
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  obtain ⟨hint0, hbd0⟩ := hmgf t ht_pos ht_le
  have hφ_meas : Measurable fun x : ℝ ↦ Real.exp (t * x) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hint : ∀ j, Integrable (fun ω ↦ Real.exp (t * Y j ω)) P := fun j ↦
    ((hid j).comp hφ_meas).integrable_iff.mpr hint0
  have hmax_le : ∀ j, max (∫ ω, Real.exp (t * Y j ω) ∂P) 1 ≤ Real.exp (C₀ * t ^ 2) := fun j ↦ by
    refine max_le ?_ (Real.one_le_exp (by positivity))
    have heq : ∫ ω, Real.exp (t * Y j ω) ∂P = ∫ ω, Real.exp (t * Y 0 ω) ∂P :=
      ((hid j).comp hφ_meas).integral_eq
    rw [heq]
    exact hbd0
  let r : ℝ := t * γ / 2
  let C : ℝ := Real.exp (t * δ₀ + β * C₀ * t ^ 2)
  refine ⟨C, Real.exp_pos _, r, by positivity, fun z hz ↦ ?_⟩
  have hmax_ineq := measureReal_exists_partialSum_ge_le_exp hY hind ht_pos hint (N z) (a z)
  have hprod_le : ∏ j ∈ Finset.range (N z), max (∫ ω, Real.exp (t * Y j ω) ∂P) 1 ≤
      Real.exp ((N z : ℝ) * (C₀ * t ^ 2)) := by
    calc ∏ j ∈ Finset.range (N z), max (∫ ω, Real.exp (t * Y j ω) ∂P) 1
        ≤ ∏ _ ∈ Finset.range (N z), Real.exp (C₀ * t ^ 2) :=
          Finset.prod_le_prod₀ (fun j _ ↦ le_trans zero_le_one (le_max_right _ _))
            (fun j _ ↦ hmax_le j)
      _ = Real.exp (C₀ * t ^ 2) ^ (N z) := by simp
      _ = Real.exp ((N z : ℝ) * (C₀ * t ^ 2)) := (Real.exp_nat_mul _ _).symm
  have hcomb : Real.exp (-t * a z) * Real.exp ((N z : ℝ) * (C₀ * t ^ 2)) ≤
      C * Real.exp (-r * z) := by
    rw [← Real.exp_add, show C * Real.exp (-r * z) =
        Real.exp ((t * δ₀ + β * C₀ * t ^ 2) + (-r * z)) by rw [Real.exp_add]]
    refine Real.exp_le_exp.mpr ?_
    have ha' := ha z hz
    have hN' := hN z hz
    have h1 : -t * a z ≤ -t * (γ * z - δ₀) := by nlinarith
    have h2 : (N z : ℝ) * (C₀ * t ^ 2) ≤ (α * z + β) * (C₀ * t ^ 2) :=
      mul_le_mul_of_nonneg_right hN' (by positivity)
    have h3 : (α * C₀ * t) * (t * z) ≤ (γ / 2) * (t * z) :=
      mul_le_mul_of_nonneg_right hαC (mul_nonneg ht_pos.le hz.le)
    dsimp [r]
    nlinarith
  exact hmax_ineq.trans ((mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le).trans hcomb)

private lemma exists_exp_bound_add {f g : ℝ → ℝ}
    (hf : ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z → f z ≤ C * Real.exp (-r * z))
    (hg : ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z → g z ≤ C * Real.exp (-r * z)) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z → f z + g z ≤ C * Real.exp (-r * z) := by
  rcases hf with ⟨C₁, hC₁, r₁, hr₁, hf⟩
  rcases hg with ⟨C₂, hC₂, r₂, hr₂, hg⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, min r₁ r₂, lt_min hr₁ hr₂, fun z hz ↦ ?_⟩
  have h1 : Real.exp (-r₁ * z) ≤ Real.exp (-min r₁ r₂ * z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hz.le)
  have h2 : Real.exp (-r₂ * z) ≤ Real.exp (-min r₁ r₂ * z) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hz.le)
  have hf' := (hf z hz).trans (mul_le_mul_of_nonneg_left h1 hC₁.le)
  have hg' := (hg z hz).trans (mul_le_mul_of_nonneg_left h2 hC₂.le)
  linarith

private lemma exists_exp_bound_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z → f i z ≤ C * Real.exp (-r * z)) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z → ∑ i ∈ s, f i z ≤ C * Real.exp (-r * z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun z _ ↦ by simp [(Real.exp_pos _).le]⟩
  | @insert a s ha ih =>
    have ha_bd := hf a (Finset.mem_insert_self a s)
    have hs_bd := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using exists_exp_bound_add ha_bd hs_bd

private lemma measureReal_gt_le_exp_of_integrable_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * X ω)) P) (s : ℝ) :
    P.real {ω | s < X ω} ≤ (∫ ω, Real.exp (θ * X ω) ∂P) * Real.exp (-θ * s) := by
  have hsub : {ω | s < X ω} ⊆ {ω | Real.exp (θ * s) ≤ Real.exp (θ * X ω)} := fun ω hω ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hθ.le)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (θ * s))
  have hle : P.real {ω | Real.exp (θ * s) ≤ Real.exp (θ * X ω)} ≤
      (∫ ω, Real.exp (θ * X ω) ∂P) * Real.exp (-θ * s) := by
    have hdiv := (le_div_iff₀' (Real.exp_pos (θ * s))).mpr hmarkov
    rwa [div_eq_mul_inv, ← Real.exp_neg, ← neg_mul] at hdiv
  exact (measureReal_mono hsub).trans hle

end ExponentialDecayHelpers

section PrimitiveMoments

private lemma integrable_sq_of_integrable_exp_nnreal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ≥0} (hX : Measurable X) {θ : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * (X ω : ℝ))) P) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ 2) P := by
  refine (hint.const_mul (2 / θ ^ 2)).mono'
    ((measurable_coe_nnreal_real.comp hX).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hq := Real.quadratic_le_exp_of_nonneg (mul_nonneg hθ.le (NNReal.coe_nonneg (X ω)))
  have hmul : (θ * (X ω : ℝ)) ^ 2 / 2 ≤ Real.exp (θ * (X ω : ℝ)) := by
    linarith [hq, mul_nonneg hθ.le (NNReal.coe_nonneg (X ω))]
  rw [mul_pow] at hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hθ)]
  linarith

private lemma integrable_exp_arrGap_zero {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {θ : ℝ} (hθ : 0 < θ) {k : Fin K}
    (hxi : Integrable (fun ω ↦ Real.exp (θ * (net.arrGap k 1 ω : ℝ))) P) :
    Integrable (fun ω ↦ Real.exp (θ * (net.arrGap k 0 ω : ℝ))) P := by
  let F : Measure ℝ≥0 := P.map (net.arrGap k 1)
  have hF_prob : IsProbabilityMeasure F :=
    ⟨by rw [Measure.map_apply (hnet.arrGap_meas k 1) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hF_mean_int : Integrable (fun u : ℝ≥0 ↦ (u : ℝ)) F :=
    (integrable_map_measure measurable_coe_nnreal_real.aestronglyMeasurable
      (hnet.arrGap_meas k 1).aemeasurable).mpr (hnet.arrGap_mean_int k)
  have hF_mean_pos : 0 < ∫ u : ℝ≥0, (u : ℝ) ∂F := by
    rw [integral_map (hnet.arrGap_meas k 1).aemeasurable
      measurable_coe_nnreal_real.aestronglyMeasurable]
    exact hnet.arrGap_mean_pos k
  have hF_exp_int : Integrable (fun u : ℝ≥0 ↦ Real.exp (θ * (u : ℝ))) F :=
    (integrable_map_measure (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
      (hnet.arrGap_meas k 1).aemeasurable).mpr hxi
  have hint_eq := Measure.integrable_exp_mul_equilibriumExcessLaw F hθ le_rfl
    hF_mean_pos hF_mean_int hF_exp_int
  have hlaw := hnet.arrGap_zero_law k
  rw [← hlaw.map_eq] at hint_eq
  exact (integrable_map_measure (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_id)).aestronglyMeasurable
    (measurable_coe_nnreal_real.comp (hnet.arrGap_meas k 0)).aemeasurable).mp hint_eq

private lemma integrable_exp_servGap_zero {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {θ : ℝ} (hθ : 0 < θ) {l : Fin K}
    (heta : Integrable (fun ω ↦ Real.exp (θ * (net.servGap l 1 ω : ℝ))) P) :
    Integrable (fun ω ↦ Real.exp (θ * (net.servGap l 0 ω : ℝ))) P := by
  let F : Measure ℝ≥0 := P.map (net.servGap l 1)
  have hF_prob : IsProbabilityMeasure F :=
    ⟨by rw [Measure.map_apply (hnet.servGap_meas l 1) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hF_exp_lt : ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (θ * (u : ℝ))) ∂F < ⊤ := by
    have hφ : Measurable fun u : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (θ * (u : ℝ))) :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
    rw [lintegral_map hφ (hnet.servGap_meas l 1),
      ← ofReal_integral_eq_lintegral_ofReal heta (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  have hF_mean_ne0 : (∫⁻ u : ℝ≥0, (u : ℝ≥0∞) ∂F) ≠ 0 := by
    rw [lintegral_map measurable_coe_nnreal_ennreal (hnet.servGap_meas l 1)]
    have heq := ofReal_integral_eq_lintegral_ofReal (hnet.servGap_mean_int l)
      (ae_of_all _ fun ω ↦ (net.servGap l 1 ω).2)
    have hcast : (fun ω ↦ ENNReal.ofReal (net.servGap l 1 ω : ℝ)) =
        fun ω ↦ (net.servGap l 1 ω : ℝ≥0∞) := by ext ω; exact ENNReal.ofReal_coe_nnreal
    rw [← hcast, ← heq]
    exact (ENNReal.ofReal_pos.mpr (hnet.servGap_mean_pos l)).ne'
  have hFeq_lt : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (θ * t)) ∂F.equilibriumExcessLaw < ⊤ :=
    (Measure.lintegral_exp_mul_equilibriumExcessLaw_le F hθ le_rfl).trans_lt <|
      ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hF_mean_ne0))
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hθ)))
        hF_exp_lt
  have hlt : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (net.servGap l 0 ω : ℝ))) ∂P < ⊤ :=
    (Measure.lintegral_exp_mul_le_of_tail_le_add_equilibriumExcessLaw
      (hnet.servGap_meas l 0) hθ (fun _ hx ↦ hnet.measure_servGap_zero_gt_le l hx)).trans_lt <|
        ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨measure_lt_top P _, hF_exp_lt⟩, hFeq_lt⟩
  refine ⟨(Real.continuous_exp.measurable.comp
    (measurable_const.mul (measurable_coe_nnreal_real.comp
      (hnet.servGap_meas l 0)))).aestronglyMeasurable, ?_⟩
  simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal (Real.exp_pos _).le] using hlt

private lemma exists_exp_bound_gap_neg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    {rate θ c_T c_b : ℝ} (hr : 0 < rate) (hθ : 0 < θ) (hc_T : 0 < c_T) (hc_b : 0 < c_b)
    (hG_meas : Measurable G) (hG_int : Integrable (fun ω ↦ (G ω : ℝ)) P)
    (hG_exp : Integrable (fun ω ↦ Real.exp (θ * (G ω : ℝ))) P)
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY0 : ∀ ω, Y 0 ω = 1 - rate * (G ω : ℝ)) (hmean : ∫ ω, Y 0 ω ∂P = 0) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | ∃ m ≤ ⌈rate * (c_T * z) + c_b * z⌉₊,
        c_b * z - 1 ≤ ∑ j ∈ Finset.range m, Y j ω} ≤ C * Real.exp (-r * z) := by
  have hsq_gap := integrable_sq_of_integrable_exp_nnreal hG_meas hθ hG_exp
  have hY0_eq : Y 0 = fun ω ↦ 1 - rate * (G ω : ℝ) := funext hY0
  have hY_int : Integrable (Y 0) P :=
    hY0_eq ▸ (integrable_const (1 : ℝ)).sub (hG_int.const_mul rate)
  have hY_sq : Integrable (fun ω ↦ Y 0 ω ^ 2) P := by
    refine ((integrable_const (2 : ℝ)).fun_add (hsq_gap.const_mul (2 * rate ^ 2))).mono'
      ((hY 0).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hY0 ω]
    nlinarith [sq_nonneg (1 + rate * (G ω : ℝ))]
  obtain ⟨C₀, hC₀, hmgf⟩ := exists_quad_mgf_of_upper_bdd (hY 0) hY_int hY_sq hmean fun ω ↦ by
    rw [hY0 ω]; linarith [mul_nonneg hr.le (NNReal.coe_nonneg (G ω))]
  exact exists_exp_bound_max_partialSum hY hind hid zero_lt_one hC₀ hmgf
    (fun z ↦ ⌈rate * (c_T * z) + c_b * z⌉₊) (fun z ↦ c_b * z - 1)
    (α := rate * c_T + c_b) (β := 1) (γ := c_b) (δ₀ := 1) (by positivity) hc_b
    (fun z hz ↦ (Nat.ceil_lt_add_one (by positivity)).le.trans_eq (by ring)) (fun _ _ ↦ le_rfl)

private lemma exists_exp_bound_gap_pos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ≥0} {Y : ℕ → Ω → ℝ}
    {rate θ c_T c_b : ℝ} (hr : 0 < rate) (hθ : 0 < θ) (hc_T : 0 < c_T) (hc_b : 0 < c_b)
    (hG_int : Integrable (fun ω ↦ (G ω : ℝ)) P)
    (hG_exp : Integrable (fun ω ↦ Real.exp (θ * (G ω : ℝ))) P)
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY0 : ∀ ω, Y 0 ω = rate * (G ω : ℝ) - 1) (hmean : ∫ ω, Y 0 ω ∂P = 0) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | ∃ m ≤ ⌊rate * (c_T * z)⌋₊,
        (c_b * z) / 2 ≤ ∑ j ∈ Finset.range m, Y j ω} ≤ C * Real.exp (-r * z) := by
  let θ₁ : ℝ := θ / rate
  have hθ₁ : 0 < θ₁ := div_pos hθ hr
  have hY0_eq : Y 0 = fun ω ↦ rate * (G ω : ℝ) - 1 := funext hY0
  have hY_int : Integrable (Y 0) P :=
    hY0_eq ▸ (hG_int.const_mul rate).sub (integrable_const (1 : ℝ))
  have hY_mgf : Integrable (fun ω ↦ Real.exp (θ₁ * Y 0 ω)) P := by
    have heq : (fun ω ↦ Real.exp (θ₁ * Y 0 ω)) =
        fun ω ↦ Real.exp (-θ₁) * Real.exp (θ * (G ω : ℝ)) := by
      ext ω; rw [← Real.exp_add, hY0 ω]; congr 1; dsimp [θ₁]; field_simp [hr.ne']; ring
    rw [heq]; exact hG_exp.const_mul _
  obtain ⟨C₀, hC₀, hmgf⟩ := exists_quad_mgf_of_lower_bdd (hY 0) hY_int hmean
    (fun ω ↦ by rw [hY0 ω]; linarith [mul_nonneg hr.le (NNReal.coe_nonneg (G ω))]) hθ₁ hY_mgf
  exact exists_exp_bound_max_partialSum hY hind hid hθ₁ hC₀ hmgf
    (fun z ↦ ⌊rate * (c_T * z)⌋₊) (fun z ↦ (c_b * z) / 2)
    (α := rate * c_T) (β := 0) (γ := c_b / 2) (δ₀ := 0) (by positivity) (by positivity)
    (fun z hz ↦ (Nat.floor_le (by positivity)).trans_eq (by ring))
    (fun _ _ ↦ by ring_nf; exact le_rfl)

private lemma exists_exp_bound_init_gap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G₀ : Ω → ℝ≥0} {rate θ c_b : ℝ}
    (hr : 0 < rate) (hθ : 0 < θ) (hc_b : 0 < c_b)
    (hint0 : Integrable (fun ω ↦ Real.exp (θ * (G₀ ω : ℝ))) P) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | (c_b * z) / (2 * rate) < (G₀ ω : ℝ)} ≤ C * Real.exp (-r * z) := by
  let M : ℝ := (∫ ω, Real.exp (θ * (G₀ ω : ℝ)) ∂P) + 1
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∫ ω, Real.exp (θ * (G₀ ω : ℝ)) ∂P := integral_nonneg fun _ ↦ (Real.exp_pos _).le
    dsimp [M]; linarith
  refine ⟨M, hM_pos, θ * c_b / (2 * rate), by positivity, fun z _ ↦ ?_⟩
  have hm := measureReal_gt_le_exp_of_integrable_exp hθ hint0 ((c_b * z) / (2 * rate))
  have hexp : -θ * ((c_b * z) / (2 * rate)) = -(θ * c_b / (2 * rate)) * z := by ring
  rw [hexp] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (Real.exp_pos _).le)

private lemma exists_exp_bound_bdd_inc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {rate c_T c_b : ℝ}
    (hr : 0 < rate) (hc_T : 0 < c_T) (hc_b : 0 < c_b)
    (hY : ∀ j, Measurable (Y j)) (hind : iIndepFun Y P) (hid : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hmean : ∫ ω, Y 0 ω ∂P = 0) (hbdd : ∀ ω, |Y 0 ω| ≤ 1) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | ∃ m ≤ ⌊rate * (c_T * z) + c_b * z⌋₊,
        c_b * z ≤ ∑ j ∈ Finset.range m, Y j ω} ≤ C * Real.exp (-r * z) := by
  have hY_int : Integrable (Y 0) P :=
    (integrable_const (1 : ℝ)).mono' (hY 0).aestronglyMeasurable (ae_of_all _ hbdd)
  have hY_sq : Integrable (fun ω ↦ Y 0 ω ^ 2) P :=
    (integrable_const (1 : ℝ)).mono' ((hY 0).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        nlinarith [hbdd ω, abs_nonneg (Y 0 ω)])
  obtain ⟨C₀, hC₀, hmgf⟩ := exists_quad_mgf_of_upper_bdd (hY 0) hY_int hY_sq hmean
    fun ω ↦ (le_abs_self _).trans (hbdd ω)
  exact exists_exp_bound_max_partialSum hY hind hid zero_lt_one hC₀ hmgf
    (fun z ↦ ⌊rate * (c_T * z) + c_b * z⌋₊) (fun z ↦ c_b * z)
    (α := rate * c_T + c_b) (β := 0) (γ := c_b) (δ₀ := 0) (by positivity) hc_b
    (fun z hz ↦ (Nat.floor_le (by positivity)).trans_eq (by ring))
    (fun _ _ ↦ by ring_nf; exact le_rfl)

private lemma exists_exp_bound_oscillation {K : ℕ} [NeZero K] {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P) {θ : ℝ} (hθ : 0 < θ)
    (hxi : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.arrGap k 1 ω : ℝ))) P)
    (heta : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.servGap k 1 ω : ℝ))) P)
    {c_T c_a : ℝ} (hc_T : 0 < c_T) (hc_a : 0 < c_a) :
    ∃ C > 0, ∃ r > 0, ∀ z : ℝ, 0 < z →
      P.real {ω | c_a * z ≤ net.oscillation P (c_T * z).toNNReal ω} ≤ C * Real.exp (-r * z) := by
  let c_b : ℝ := c_a / (4 * (K : ℝ) + 4)
  have hc_b : 0 < c_b := div_pos hc_a (by positivity)
  have h1 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
    exists_exp_bound_gap_neg (hnet.arrRate_pos k) hθ hc_T hc_b (hnet.arrGap_meas k 1)
      (hnet.arrGap_mean_int k) (hxi k) (hnet.measurable_arrIncNeg k) (hnet.iIndepFun_arrIncNeg k)
      (hnet.identDistrib_arrIncNeg k) (fun _ ↦ rfl) (hnet.integral_arrIncNeg k 0)
  have h2 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
    exists_exp_bound_init_gap (hnet.arrRate_pos k) hθ hc_b
      (integrable_exp_arrGap_zero hnet hθ (hxi k))
  have h3 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
    exists_exp_bound_gap_pos (hnet.arrRate_pos k) hθ hc_T hc_b (hnet.arrGap_mean_int k) (hxi k)
      (hnet.measurable_arrIncPos k) (hnet.iIndepFun_arrIncPos k) (hnet.identDistrib_arrIncPos k)
      (fun _ ↦ rfl) (hnet.integral_arrIncPos k 0)
  have h4 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun l _ ↦
    exists_exp_bound_gap_neg (hnet.servRate_pos l) hθ hc_T hc_b (hnet.servGap_meas l 1)
      (hnet.servGap_mean_int l) (heta l) (hnet.measurable_servIncNeg l)
      (hnet.iIndepFun_servIncNeg l) (hnet.identDistrib_servIncNeg l) (fun _ ↦ rfl)
      (hnet.integral_servIncNeg l 0)
  have h5 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun l _ ↦
    exists_exp_bound_init_gap (hnet.servRate_pos l) hθ hc_b
      (integrable_exp_servGap_zero hnet hθ (heta l))
  have h6 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun l _ ↦
    exists_exp_bound_gap_pos (hnet.servRate_pos l) hθ hc_T hc_b (hnet.servGap_mean_int l) (heta l)
      (hnet.measurable_servIncPos l) (hnet.iIndepFun_servIncPos l) (hnet.identDistrib_servIncPos l)
      (fun _ ↦ rfl) (hnet.integral_servIncPos l 0)
  have h7 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun l _ ↦
    exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
      exists_exp_bound_bdd_inc (hnet.servRate_pos l) hc_T hc_b (hnet.measurable_routeIncPos l k)
        (hnet.iIndepFun_routeIncPos l k) (hnet.identDistrib_routeIncPos l k)
        (hnet.integral_routeIncPos l k 0) (hnet.abs_routeIncPos_le_one l k 0)
  have h8 := exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun l _ ↦
    exists_exp_bound_finset_sum (Finset.univ : Finset (Fin K)) fun k _ ↦
      exists_exp_bound_bdd_inc (hnet.servRate_pos l) hc_T hc_b (hnet.measurable_routeIncNeg l k)
        (hnet.iIndepFun_routeIncNeg l k) (hnet.identDistrib_routeIncNeg l k)
        (hnet.integral_routeIncNeg l k 0) (hnet.abs_routeIncNeg_le_one l k 0)
  obtain ⟨C, hC, r, hr, hall⟩ := exists_exp_bound_add
    (exists_exp_bound_add
      (exists_exp_bound_add
        (exists_exp_bound_add
          (exists_exp_bound_add (exists_exp_bound_add (exists_exp_bound_add h1 h2) h3) h4) h5)
        h6)
      h7)
    h8
  refine ⟨C, hC, r, hr, fun z hz ↦ ?_⟩
  have hdec := hnet.measureReal_oscillation_ge_le (c_T * z).toNNReal (mul_pos hc_a hz)
  have hT_coe : ((c_T * z).toNNReal : ℝ) = c_T * z :=
    Real.coe_toNNReal _ (mul_nonneg hc_T.le hz.le)
  have hcb_eq : (c_a * z) / (4 * (K : ℝ) + 4) = c_b * z := by dsimp [c_b]; ring
  simp only [hT_coe, hcb_eq] at hdec
  exact hdec.trans (hall z hz)

end PrimitiveMoments

section MainTheorems

/-- Stationary exponential queue-length tail bound for a subcritical generalised Jackson network:
if interarrival and service times possess a finite exponential moment at some $\theta > 0$, then
every stationary queue length $Q_k(0)$ admits an exponential upper tail
$\mathbf{P}(Q_k(0) \ge x) \le C e^{-r x}$ for all $x \ge 0$. -/
theorem exponential_tail_Q {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P)
    {θ : ℝ} (hθ : 0 < θ)
    (hxi : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.arrGap k 1 ω : ℝ))) P)
    (heta : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.servGap k 1 ω : ℝ))) P)
    (k : Fin K) :
    ∃ C > 0, ∃ r > 0, ∀ x : ℝ, 0 ≤ x →
      P.real {ω | x ≤ (net.Q k 0 ω : ℝ)} ≤ C * Real.exp (-r * x) := by
  have : NeZero K := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k.1) k.2)⟩
  set δ : ℝ := (net.routingMatrix P).jacksonSlack
  have hδ_pos : 0 < δ := hnet.isSubstochasticRouting.jacksonSlack_pos
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin K ↦
    jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j /
      (net.routingMatrix P).jacksonWeights j
  have hc_pos : 0 < c := by
    rw [Finset.lt_inf'_iff]
    intro j _
    exact div_pos (hnet.effectiveDrift_pos j) (hnet.isSubstochasticRouting.jacksonWeights_pos j)
  have hc : ∀ j, c ≤
      jacksonEffectiveDrift (net.routingMatrix P) (net.arrRate P) (net.servRate P) j /
        (net.routingMatrix P).jacksonWeights j := fun j ↦
    Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨C₀, hC₀, r₀, hr₀, hosc⟩ := exists_exp_bound_oscillation hnet hθ hxi heta
    (c_T := δ ^ 2 / c) (c_a := δ ^ 3 / 6) (by positivity) (by positivity)
  let q : ℝ := Real.exp (-r₀ * (δ / 2))
  have hq_nn : 0 ≤ q := (Real.exp_pos _).le
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let C₁ : ℝ := C₀ / (1 - q)
  have hC₁_pos : 0 < C₁ := div_pos hC₀ (sub_pos.mpr hq_lt1)
  let C : ℝ := max C₁ (Real.exp r₀)
  refine ⟨C, lt_of_lt_of_le hC₁_pos (le_max_left _ _), r₀, hr₀, fun x hx ↦ ?_⟩
  rcases le_or_gt 1 x with hx1 | hx1
  · let b : ℕ → ℝ := fun m ↦ (C₀ * Real.exp (-r₀ * x)) * q ^ m
    have hb_sum : Summable b := (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    have hb : ∀ m : ℕ, P.real {ω | (δ ^ 2 / 6) * (1 + δ / 2) ^ m * (δ * x) ≤
        net.oscillation P ((δ / c) * (1 + δ / 2) ^ m * (δ * x)).toNNReal ω} ≤ b m := fun m ↦ by
      let z : ℝ := (1 + δ / 2) ^ m * x
      have hz : 0 < z := mul_pos (pow_pos (by linarith) m) (by linarith)
      have ha_eq : (δ ^ 2 / 6) * (1 + δ / 2) ^ m * (δ * x) = (δ ^ 3 / 6) * z := by
        dsimp [z]; ring
      have hT_eq : (δ / c) * (1 + δ / 2) ^ m * (δ * x) = (δ ^ 2 / c) * z := by
        dsimp [z]; ring
      rw [ha_eq, hT_eq]
      refine (hosc z hz).trans ?_
      have hbern : 1 + (m : ℝ) * (δ / 2) ≤ (1 + δ / 2) ^ m := by
        simpa [add_comm] using one_add_mul_le_pow (show (-2 : ℝ) ≤ δ / 2 by linarith) m
      have hz_ge : x + (m : ℝ) * (δ / 2) ≤ z := by
        dsimp [z]
        have h1 : (1 + (m : ℝ) * (δ / 2)) * x ≤ (1 + δ / 2) ^ m * x :=
          mul_le_mul_of_nonneg_right hbern (by linarith)
        have h2 : (m : ℝ) * (δ / 2) ≤ (m : ℝ) * (δ / 2) * x :=
          le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg m) (by linarith)) hx1
        linarith
      have hexp_le : Real.exp (-r₀ * z) ≤ Real.exp (-r₀ * x) * q ^ m := by
        rw [show q ^ m = Real.exp ((m : ℝ) * (-r₀ * (δ / 2))) from (Real.exp_nat_mul _ m).symm,
          ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc C₀ * Real.exp (-r₀ * z)
          ≤ C₀ * (Real.exp (-r₀ * x) * q ^ m) := mul_le_mul_of_nonneg_left hexp_le hC₀.le
        _ = b m := by dsimp [b]; ring
    have htel := hnet.measureReal_Q_ge_le_tsum_oscillation k hc_pos hc (by linarith) hb_sum hb
    have htsum : ∑' m : ℕ, b m = C₁ * Real.exp (-r₀ * x) := by
      dsimp [b, C₁]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
      ring
    rw [htsum] at htel
    exact htel.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hprob : P.real {ω | x ≤ (net.Q k 0 ω : ℝ)} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h1 : (1 : ℝ) ≤ Real.exp r₀ * Real.exp (-r₀ * x) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith
    exact hprob.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

/-- Large-deviation exponential tightness: for a stationary subcritical generalised Jackson network
whose generic interarrival and service times have finite exponential moments at some $\theta > 0$,
$\lim_{x \to \infty} \limsup_{n \to \infty} \mathbf{P}(Q_k(0) / n \ge x)^{1/n} = 0$
for every station $k \in \mathcal{K}$. -/
theorem theorem_tight_part1 {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : GeneralizedJacksonNetwork K Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hnet : IsStationarySubcriticalGJN net P)
    {θ : ℝ} (hθ : 0 < θ)
    (hxi : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.arrGap k 1 ω : ℝ))) P)
    (heta : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (θ * (net.servGap k 1 ω : ℝ))) P)
    (k : Fin K) :
    Tendsto (fun x : ℝ ↦
      limsup (fun n : ℕ ↦
        (P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)}) ^ ((n : ℝ)⁻¹)) atTop)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, r, hr, htail⟩ := exponential_tail_Q hnet hθ hxi heta k
  let f : ℝ → ℝ := fun x ↦
    limsup (fun n : ℕ ↦
      (P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)}) ^ ((n : ℝ)⁻¹)) atTop
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ by
    let u : ℕ → ℝ := fun n ↦ (P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)}) ^ ((n : ℝ)⁻¹)
    have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ Real.rpow_nonneg measureReal_nonneg _
    have hu_le1 : ∀ n : ℕ, u n ≤ 1 := fun n ↦
      Real.rpow_le_one measureReal_nonneg
        ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u := isBoundedUnder_of ⟨1, hu_le1⟩
    exact le_limsup_of_le hbdd fun b hb ↦ by
      obtain ⟨n, hn⟩ := hb.exists
      exact (hu_nn n).trans hn
  have hf_le : ∀ x : ℝ, 0 < x → f x ≤ Real.exp (-r * x) := fun x hx ↦ by
    let u : ℕ → ℝ := fun n ↦ (P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)}) ^ ((n : ℝ)⁻¹)
    let g : ℕ → ℝ := fun n ↦ C ^ ((n : ℝ)⁻¹) * Real.exp (-r * x)
    have hu_cobdd : IsCoboundedUnder (· ≤ ·) atTop u :=
      (isBoundedUnder_of ⟨0, fun n ↦ Real.rpow_nonneg measureReal_nonneg _⟩).isCoboundedUnder_le
    have hg_tend : Tendsto g atTop (𝓝 (Real.exp (-r * x))) := by
      have hC_tend : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) =
            fun n : ℕ ↦ Real.exp (Real.log C * (n : ℝ)⁻¹) := by
          ext n; exact Real.rpow_def_of_pos hC _
        rw [hrew, ← Real.exp_zero]
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_const_nhds (x := Real.log C)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa only [one_mul] using hC_tend.mul_const (Real.exp (-r * x))
    have hle_ev : u ≤ᶠ[atTop] g := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hset : {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)} =
          {ω | (n : ℝ) * x ≤ (net.Q k 0 ω : ℝ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, le_div_iff₀ hn_pos, mul_comm x (n : ℝ)]
      have h1 : P.real {ω | x ≤ (net.Q k 0 ω : ℝ) / (n : ℝ)} ≤
          C * Real.exp (-r * ((n : ℝ) * x)) := by
        rw [hset]
        exact htail ((n : ℝ) * x) (mul_nonneg hn_pos.le hx.le)
      have h2 := Real.rpow_le_rpow measureReal_nonneg h1 (inv_nonneg.mpr hn_pos.le)
      have h3 : (C * Real.exp (-r * ((n : ℝ) * x))) ^ ((n : ℝ)⁻¹) = g n := by
        rw [Real.mul_rpow hC.le (Real.exp_pos _).le, ← Real.exp_mul]
        congr 2
        field_simp [hn_pos.ne']
      exact h2.trans_eq h3
    calc f x ≤ limsup g atTop := limsup_le_limsup hle_ev hu_cobdd hg_tend.isBoundedUnder_le
      _ = Real.exp (-r * x) := hg_tend.limsup_eq
  have hexp_tend : Tendsto (fun x : ℝ ↦ Real.exp (-r * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hr)).congr fun x ↦ by
        simp [neg_mul])
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tend
    (Filter.Eventually.of_forall hf_nn)
    (eventually_atTop.mpr ⟨1, fun x hx ↦ hf_le x (by linarith)⟩)

end MainTheorems

end Papers.arxiv_2511_00873
