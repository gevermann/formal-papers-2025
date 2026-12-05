module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Luis Fredes, Eméric
   Gbaguidi, "An hybrid stochastic Newton algorithm for logistic regression", arXiv:2512.01790
   (v1), https://arxiv.org/abs/2512.01790. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_01790.LargeStepModel

/-!
# Large-Step Counterexamples to Theorem 3.2 When $\alpha + \beta > 2$

This module proves that the $\mathcal{O}(\frac{\log n}{n})$ convergence rate in Theorem 3.2
(`hsna_th_rates`, `main.tex`, Equation (13), `\label{hsna_th_rates}`)
requires the step-scale restriction $\alpha + \beta < 2$, using the $1$-dimensional Bernoulli
logistic regression model `oneDimBernoulliModel` at $\alpha = 0$, $\beta = 20$
($\alpha + \beta = 20 > 2$):

1. `counterexample_th_rates_large_step`: with initial iterate $\widehat{\theta}_0 = e_0$,
   $\mathbb{E}[\|\widehat{\theta}_n - \theta\|^2] \ge c_0 (n + 1)^{-9/10}$ for all $n \ge 6400$,
   so the expected squared error decays strictly slower than $C \frac{\log n}{n}$.
2. `counterexample_th_rates_large_step_ae`: with initial iterate $\widehat{\theta}_0 = 2000 e_0$,
   the literal almost-sure statement of Theorem 3.2 fails:
   $\neg(\text{a.s. } \exists C > 0,\, \forall n \ge 2,\,
   \|\widehat{\theta}_n - \theta\|^2 \le C \frac{\log n}{n})$.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2512_01790

section LargeStepL2Counterexample

private lemma ceStepFn_sq_avg_ge (st : ℝ × ℝ) (hs : 5 ≤ st.2) :
    (1 - 1 / (2 * st.2)) * st.1 ^ 2 ≤
      (1 / 2 : ℝ) * ((ceStepFn st true).1 ^ 2 + (ceStepFn st false).1 ^ 2) := by
  simp only [ceStepFn_def, boolIndicator_true, boolIndicator_false]
  set p := Real.sigmoid st.1
  set s := st.2
  set d1 := s + 20 * (p - 1) ^ 2
  set d0 := s + 20 * (p - 0) ^ 2
  have hd1_pos : 0 < d1 := by dsimp only [d1]; positivity
  have hd0_pos : 0 < d0 := by dsimp only [d0]; positivity
  have hs_pos : 0 < s := by linarith
  have hp0 : 0 ≤ p := Real.sigmoid_nonneg st.1
  have hp1 : p ≤ 1 := Real.sigmoid_le_one st.1
  have hident :
      (1 / 2 : ℝ) * ((st.1 - (p - 1) / d1) ^ 2 + (st.1 - (p - 0) / d0) ^ 2) =
        st.1 ^ 2 -
          st.1 * (2 * p - 1) * (s - 20 * p * (1 - p)) / (d1 * d0) +
          (1 / 2 : ℝ) * (((p - 1) / d1) ^ 2 + ((p - 0) / d0) ^ 2) := by
    have hd1_ne : d1 ≠ 0 := hd1_pos.ne'
    have hd0_ne : d0 ≠ 0 := hd0_pos.ne'
    dsimp only [d1, d0]
    field_simp [hd1_ne, hd0_ne]
    ring
  have hprod_nn : 0 ≤ st.1 * (2 * p - 1) := by
    by_cases hx : 0 ≤ st.1
    · have hp_ge : 1 / 2 ≤ p := by
        simpa [p, Real.sigmoid_zero] using Real.sigmoid_monotone hx
      exact mul_nonneg hx (by linarith)
    · push Not at hx
      have hp_le : p ≤ 1 / 2 := by
        simpa [p, Real.sigmoid_zero] using Real.sigmoid_monotone hx.le
      exact mul_nonneg_of_nonpos_of_nonpos hx.le (by linarith)
  have hprod_le : st.1 * (2 * p - 1) ≤ (1 / 2 : ℝ) * st.1 ^ 2 := by
    have hlip := abs_logisticLink_sub_le st.1 0
    rw [logisticLink_def, logisticLink_def, Real.sigmoid_zero, sub_zero] at hlip
    have habs_2p : |2 * p - 1| ≤ (1 / 2 : ℝ) * |st.1| := by
      have h2 : |2 * p - 1| = 2 * |p - 1 / 2| := by
        rw [show 2 * p - 1 = 2 * (p - 1 / 2) by ring, abs_mul, abs_of_pos zero_lt_two]
      linarith
    calc st.1 * (2 * p - 1) = |st.1 * (2 * p - 1)| := (abs_of_nonneg hprod_nn).symm
      _ = |st.1| * |2 * p - 1| := abs_mul _ _
      _ ≤ |st.1| * ((1 / 2 : ℝ) * |st.1|) :=
          mul_le_mul_of_nonneg_left habs_2p (abs_nonneg _)
      _ = (1 / 2 : ℝ) * st.1 ^ 2 := by rw [← sq_abs]; ring
  have hnum_nn : 0 ≤ s - 20 * p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hnum_le : s - 20 * p * (1 - p) ≤ s := by nlinarith
  have hden_ge : s ^ 2 ≤ d1 * d0 := by
    have h1 : s ≤ d1 := by dsimp only [d1]; nlinarith [sq_nonneg (p - 1)]
    have h0 : s ≤ d0 := by dsimp only [d0]; nlinarith [sq_nonneg (p - 0)]
    nlinarith
  have hdrift_le :
      st.1 * (2 * p - 1) * (s - 20 * p * (1 - p)) / (d1 * d0) ≤ (1 / (2 * s)) * st.1 ^ 2 := by
    calc st.1 * (2 * p - 1) * (s - 20 * p * (1 - p)) / (d1 * d0)
        ≤ ((1 / 2 : ℝ) * st.1 ^ 2) * s / (d1 * d0) := by
          refine div_le_div_of_nonneg_right ?_ (mul_pos hd1_pos hd0_pos).le
          exact mul_le_mul hprod_le hnum_le hnum_nn (by positivity)
      _ ≤ ((1 / 2 : ℝ) * st.1 ^ 2) * s / s ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) hden_ge
      _ = (1 / (2 * s)) * st.1 ^ 2 := by
          field_simp [hs_pos.ne']
  have hsq_nn : 0 ≤ (1 / 2 : ℝ) * (((p - 1) / d1) ^ 2 + ((p - 0) / d0) ^ 2) := by positivity
  linarith

private lemma measurable_ceStepFn_sq_avg :
    Measurable fun st : ℝ × ℝ ↦
      (1 / 2 : ℝ) * ((ceStepFn st true).1 ^ 2 + (ceStepFn st false).1 ^ 2) := by
  have hm1 : Measurable fun st : ℝ × ℝ ↦ Real.sigmoid st.1 :=
    (continuous_iff_continuousAt.mpr
      fun z ↦ (Real.hasDerivAt_sigmoid z).continuousAt).measurable.comp measurable_fst
  have hm2 : Measurable fun st : ℝ × ℝ ↦ st.2 := measurable_snd
  have hm_num1 : Measurable fun st : ℝ × ℝ ↦ Real.sigmoid st.1 - 1 := hm1.sub measurable_const
  have hm_den1 : Measurable fun st : ℝ × ℝ ↦ st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2 :=
    hm2.add ((hm_num1.pow_const 2).const_mul 20)
  have hm_num0 : Measurable fun st : ℝ × ℝ ↦ Real.sigmoid st.1 - 0 := hm1.sub measurable_const
  have hm_den0 : Measurable fun st : ℝ × ℝ ↦ st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2 :=
    hm2.add ((hm_num0.pow_const 2).const_mul 20)
  have ht1 : Measurable fun st : ℝ × ℝ ↦
      (st.1 - (Real.sigmoid st.1 - 1) / (st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2)) ^ 2 :=
    (measurable_fst.sub (hm_num1.div hm_den1)).pow_const 2
  have ht0 : Measurable fun st : ℝ × ℝ ↦
      (st.1 - (Real.sigmoid st.1 - 0) / (st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2)) ^ 2 :=
    (measurable_fst.sub (hm_num0.div hm_den0)).pow_const 2
  have hfn : (fun st : ℝ × ℝ ↦
      (1 / 2 : ℝ) * ((ceStepFn st true).1 ^ 2 + (ceStepFn st false).1 ^ 2)) =
      fun st : ℝ × ℝ ↦
        (1 / 2 : ℝ) *
          ((st.1 - (Real.sigmoid st.1 - 1) / (st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2)) ^ 2 +
            (st.1 - (Real.sigmoid st.1 - 0) / (st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2)) ^ 2) := by
    funext st
    simp [ceStepFn_def]
  rw [hfn]
  exact (ht1.add ht0).const_mul (1 / 2 : ℝ)

private lemma integrable_ceStateAt_one_sq (m : ℕ) :
    Integrable (fun ω ↦ (ceStateAt 1 m ω).1 ^ 2) coinSeqMeasure := by
  refine Integrable.of_bound
    (((by fun_prop : Continuous fun st : ℝ × ℝ ↦ st.1 ^ 2).measurable).comp
      (measurable_ceStateAt_ambient 1 m)).aestronglyMeasurable
    (((m : ℝ) + 1) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (ceStateAt_bound 1 m ω).1 2

private lemma integrable_ceStepFn_sq_avg (k : ℕ) :
    Integrable (fun ω ↦
      (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 k ω) true).1 ^ 2 +
        (ceStepFn (ceStateAt 1 k ω) false).1 ^ 2)) coinSeqMeasure := by
  refine Integrable.of_bound
    (measurable_ceStepFn_sq_avg.comp
      (measurable_ceStateAt_ambient 1 k)).aestronglyMeasurable
    ((((k + 1 : ℕ) : ℝ) + 1) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hstep_sq : ∀ b : Bool,
      (ceStepFn (ceStateAt 1 k ω) b).1 ^ 2 ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 2 := fun b ↦ by
    have h1 := ceStateAt_bound 1 (k + 1) (Function.update ω k b)
    have h2 := ceStateAt_succ_and_inv 1 k (Function.update ω k b)
    have hprev : ceStateAt 1 k (Function.update ω k b) = ceStateAt 1 k ω :=
      stronglyMeasurable_coinFiltration_dependsOn
        (measurable_ceStateAt 1 k).stronglyMeasurable fun j hj ↦ by
          rw [Finset.mem_range] at hj
          simp [Function.update_of_ne (show j ≠ k by omega)]
    rw [h2.1, hprev, Function.update_self] at h1
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) h1.1 2
  linarith [hstep_sq true, hstep_sq false]

private lemma integral_ceState_sq_rec (k : ℕ) (hk : 9 ≤ k) :
    (1 - 7 / (8 * (k : ℝ))) * (∫ ω, (ceStateAt 1 k ω).1 ^ 2 ∂coinSeqMeasure) -
      ((k : ℝ) + 1) ^ 2 * (64 / 65 : ℝ) ^ k ≤
    ∫ ω, (ceStateAt 1 (k + 1) ω).1 ^ 2 ∂coinSeqMeasure := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_ceStepFn_comp 1 k (fun st : ℝ × ℝ ↦ st.1 ^ 2) (by fun_prop)
    (integrable_ceStateAt_one_sq (k + 1))]
  let bad : Set (ℕ → Bool) := {ω | (ceStateAt 1 k ω).2 < (4 / 7 : ℝ) * (k : ℝ)}
  have hbad_meas : MeasurableSet bad := by
    have hmeas : Measurable (fun ω ↦ (ceStateAt 1 k ω).2) :=
      ((by fun_prop : Continuous fun st : ℝ × ℝ ↦ st.2).measurable).comp
        (measurable_ceStateAt_ambient 1 k)
    exact measurableSet_lt hmeas measurable_const
  have hpt : ∀ ω,
      (1 - 7 / (8 * (k : ℝ))) * (ceStateAt 1 k ω).1 ^ 2 -
        bad.indicator (fun _ ↦ ((k : ℝ) + 1) ^ 2) ω ≤
      (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 k ω) true).1 ^ 2 +
        (ceStepFn (ceStateAt 1 k ω) false).1 ^ 2) := by
    intro ω
    by_cases hω : ω ∈ bad
    · simp only [bad, Set.indicator_of_mem hω]
      have hsq_le : (ceStateAt 1 k ω).1 ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (ceStateAt_bound 1 k ω).1 2
      have havg_nn : 0 ≤ (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 k ω) true).1 ^ 2 +
          (ceStepFn (ceStateAt 1 k ω) false).1 ^ 2) := by positivity
      have hk1_le : (1 - 7 / (8 * (k : ℝ))) * (ceStateAt 1 k ω).1 ^ 2 ≤
          (ceStateAt 1 k ω).1 ^ 2 := by
        nlinarith [sq_nonneg (ceStateAt 1 k ω).1, show 0 < 7 / (8 * (k : ℝ)) by positivity]
      linarith
    · simp only [bad, Set.indicator_of_notMem hω, sub_zero]
      have hs_ge : (4 / 7 : ℝ) * (k : ℝ) ≤ (ceStateAt 1 k ω).2 := not_lt.mp hω
      have hs_ge5 : 5 ≤ (ceStateAt 1 k ω).2 := by
        have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hstep := ceStepFn_sq_avg_ge (ceStateAt 1 k ω) hs_ge5
      have hcoeff : 1 - 7 / (8 * (k : ℝ)) ≤ 1 - 1 / (2 * (ceStateAt 1 k ω).2) := by
        have h1 : 1 / (2 * (ceStateAt 1 k ω).2) ≤ 7 / (8 * (k : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        linarith
      calc (1 - 7 / (8 * (k : ℝ))) * (ceStateAt 1 k ω).1 ^ 2
          ≤ (1 - 1 / (2 * (ceStateAt 1 k ω).2)) * (ceStateAt 1 k ω).1 ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ ≤ (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 k ω) true).1 ^ 2 +
              (ceStepFn (ceStateAt 1 k ω) false).1 ^ 2) := hstep
  have hint_lhs : Integrable (fun ω ↦
      (1 - 7 / (8 * (k : ℝ))) * (ceStateAt 1 k ω).1 ^ 2 -
        bad.indicator (fun _ ↦ ((k : ℝ) + 1) ^ 2) ω) coinSeqMeasure :=
    ((integrable_ceStateAt_one_sq k).const_mul _).sub ((integrable_const _).indicator hbad_meas)
  have hmono := integral_mono hint_lhs (integrable_ceStepFn_sq_avg k) hpt
  rw [integral_sub ((integrable_ceStateAt_one_sq k).const_mul _)
      ((integrable_const _).indicator hbad_meas),
    integral_const_mul, integral_indicator_const _ hbad_meas, smul_eq_mul] at hmono
  have hmeas_bnd := mul_le_mul_of_nonneg_left
    (measureReal_ceStateAt_lt_four_sevenths 1 k) (by positivity : 0 ≤ ((k : ℝ) + 1) ^ 2)
  linarith

private lemma rpow_nine_tenths_step_le {x : ℝ} (hx_ge : (4480 : ℝ) ≤ x) :
    (x + 2) ^ (-(9 / 10 : ℝ)) ≤
      (1 - 1791 / (2000 * (x + 2))) * (x + 1) ^ (-(9 / 10 : ℝ)) := by
  have hx1_pos : (0 : ℝ) < x + 1 := by linarith
  have hx2_pos : (0 : ℝ) < x + 2 := by linarith
  set u : ℝ := 1 / (x + 2)
  set t : ℝ := (9 / 10 : ℝ) * u
  have hu_pos : 0 < u := by positivity
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 200 := by
    have ht_eq : t = 9 / (10 * (x + 2)) := by
      dsimp only [t, u]; field_simp [hx2_pos.ne']
    rw [ht_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h1 : (x + 1) / (x + 2) ≤ Real.exp (-u) := by
    have hid : (x + 1) / (x + 2) = (-u) + 1 := by
      dsimp only [u]; field_simp [hx2_pos.ne']; ring
    rw [hid]
    exact Real.add_one_le_exp (-u)
  have h2 : ((x + 1) / (x + 2)) ^ (9 / 10 : ℝ) ≤ Real.exp (-t) := by
    calc ((x + 1) / (x + 2)) ^ (9 / 10 : ℝ)
        ≤ (Real.exp (-u)) ^ (9 / 10 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = Real.exp (-u * (9 / 10 : ℝ)) := (Real.exp_mul (-u) (9 / 10 : ℝ)).symm
      _ = Real.exp (-t) := by congr 1; dsimp only [t]; ring
  have h3 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp t])
  have h4 : (1 + t)⁻¹ ≤ 1 - (199 / 200 : ℝ) * t := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h5 : ((x + 1) / (x + 2)) ^ (9 / 10 : ℝ) ≤ 1 - 1791 / (2000 * (x + 2)) := by
    have ht_eq : (199 / 200 : ℝ) * t = 1791 / (2000 * (x + 2)) := by
      dsimp only [t, u]; field_simp [hx2_pos.ne']; ring
    linarith [h2.trans (h3.trans h4)]
  rw [Real.div_rpow hx1_pos.le hx2_pos.le] at h5
  rw [Real.rpow_neg hx2_pos.le, Real.rpow_neg hx1_pos.le, ← div_eq_mul_inv,
    inv_eq_one_div,
    div_le_div_iff₀ (Real.rpow_pos_of_pos hx2_pos _) (Real.rpow_pos_of_pos hx1_pos _)]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hx2_pos _)] at h5
  linarith

private lemma log_le_twenty_rpow {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 20 * x ^ (1 / 20 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 20 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith [Real.rpow_pos_of_pos hx (1 / 20 : ℝ)]

/-- **Counterexample demonstrating necessity of $\alpha + \beta < 2$ in Theorem 3.2 (in $L^2$)**
(`main.tex`, Section 3, Theorem 3.2, Equation (13),
`\label{hsna_th_rates}`): on $\Omega = \mathbb{N} \to \mathrm{Bool}$ in dimension $d = 1$ with
$\theta = 0$, constant unit feature $\Phi_{n+1} \equiv e_0$, i.i.d. $\mathrm{Bernoulli}(1/2)$
responses $Y_{n+1}$, initial iterate $\widehat{\theta}_0 = e_0$, and step-scale parameters
$\alpha = 0$, $\beta = 20$ ($\alpha + \beta = 20 > 2$), the mean-squared error
$\mathbb{E}[\|\widehat{\theta}_n - \theta\|^2]$ decays no faster than
$c_0 (n + 1)^{-9/10} \gg \frac{\log n}{n}$, so there is no constant $C \in \mathbb{R}$
for which $\mathbb{E}[\|\widehat{\theta}_n - \theta\|^2] \le C \frac{\log n}{n}$ holds for all
$n \ge 2$. -/
theorem counterexample_th_rates_large_step :
    ∃ (M : LogisticRegressionModel 1 (ℕ → Bool)) (θ₀ : EuclideanSpace ℝ (Fin 1)),
      M.θ = 0 ∧ M.d_Φ = 1 ∧ M.hessianG M.θ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧
        C * (Real.log (n : ℝ) / (n : ℝ)) <
          ∫ ω, ‖thetaHat M 0 20 θ₀ n ω - M.θ‖ ^ 2 ∂M.μ := by
  refine ⟨oneDimBernoulliModel, unitVec1, oneDimBernoulliModel_theta,
    oneDimBernoulliModel_d_Φ, oneDimBernoulliModel_hessianG, ?_⟩
  intro C
  let u : ℕ → ℝ := fun k ↦ ∫ ω, (ceStateAt 1 k ω).1 ^ 2 ∂coinSeqMeasure
  have hs_ub : ∀ k : ℕ, ∀ ω : ℕ → Bool, (ceStateAt 1 k ω).2 ≤ 1 + 20 * (k : ℝ) := by
    intro k ω
    induction k with
    | zero => rw [ceStateAt_zero]; norm_num
    | succ k ih =>
      rw [(ceStateAt_succ_and_inv 1 k ω).1, ceStepFn_def]
      set p := Real.sigmoid (ceStateAt 1 k ω).1
      set y := boolIndicator (ω k)
      have hp0 : 0 ≤ p := Real.sigmoid_nonneg _
      have hp1 : p ≤ 1 := Real.sigmoid_le_one _
      have hy0 : 0 ≤ y := by dsimp only [y]; cases ω k <;> simp
      have hy1 : y ≤ 1 := by dsimp only [y]; cases ω k <;> simp
      have hsq : (p - y) ^ 2 ≤ 1 := by nlinarith
      push_cast
      linarith
  have hu_poly_lb : ∀ k : ℕ, 1 / (4 * (21 + 20 * (k : ℝ)) ^ 2) ≤ u k := by
    intro k
    cases k with
    | zero =>
      have h0 : u 0 = 1 := by
        dsimp only [u]
        have hfn : (fun ω : ℕ → Bool ↦ (ceStateAt 1 0 ω).1 ^ 2) = fun _ ↦ 1 :=
          funext fun ω ↦ by rw [ceStateAt_zero]; norm_num
        rw [hfn, integral_const, probReal_univ, one_smul]
      rw [h0]
      norm_num
    | succ m =>
      let hint_sq := integrable_ceStateAt_one_sq (m + 1)
      have hpt : ∀ ω : ℕ → Bool,
          1 / (4 * (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2) ≤
            (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 m ω) true).1 ^ 2 +
              (ceStepFn (ceStateAt 1 m ω) false).1 ^ 2) := by
        intro ω
        simp only [ceStepFn_def, boolIndicator_true, boolIndicator_false]
        set p := Real.sigmoid (ceStateAt 1 m ω).1
        set s := (ceStateAt 1 m ω).2
        have hs1 : 1 ≤ s := (ceStateAt_bound 1 m ω).2
        have hs_m : s ≤ 1 + 20 * (m : ℝ) := hs_ub m ω
        have hp_pos : 0 < p := Real.sigmoid_pos _
        have h1p_pos : 0 < 1 - p := sub_pos.mpr (Real.sigmoid_lt_one _)
        have hd1_pos : 0 < s + 20 * (p - 1) ^ 2 := by positivity
        have hd0_pos : 0 < s + 20 * (p - 0) ^ 2 := by positivity
        have hd1_le : s + 20 * (p - 1) ^ 2 ≤ 21 + 20 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hd0_le : s + 20 * (p - 0) ^ 2 ≤ 21 + 20 * ((m + 1 : ℕ) : ℝ) := by
          push_cast; nlinarith
        have hden_pos : 0 < 21 + 20 * ((m + 1 : ℕ) : ℝ) := by positivity
        have hdiff :
            1 / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ≤
              (ceStateAt 1 m ω).1 - (p - 1) / (s + 20 * (p - 1) ^ 2) -
                ((ceStateAt 1 m ω).1 - (p - 0) / (s + 20 * (p - 0) ^ 2)) := by
          have h1 : (1 - p) / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ≤
              (1 - p) / (s + 20 * (p - 1) ^ 2) :=
            div_le_div_of_nonneg_left h1p_pos.le hd1_pos hd1_le
          have h2 : p / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ≤
              p / (s + 20 * (p - 0) ^ 2) :=
            div_le_div_of_nonneg_left hp_pos.le hd0_pos hd0_le
          have hid :
              (ceStateAt 1 m ω).1 - (p - 1) / (s + 20 * (p - 1) ^ 2) -
                ((ceStateAt 1 m ω).1 - (p - 0) / (s + 20 * (p - 0) ^ 2)) =
              (1 - p) / (s + 20 * (p - 1) ^ 2) + p / (s + 20 * (p - 0) ^ 2) := by ring
          have hsum : 1 / (21 + 20 * ((m + 1 : ℕ) : ℝ)) =
              (1 - p) / (21 + 20 * ((m + 1 : ℕ) : ℝ)) +
                p / (21 + 20 * ((m + 1 : ℕ) : ℝ)) := by
            rw [← add_div, sub_add_cancel]
          linarith
        have hsq_diff :
            1 / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
              ((ceStateAt 1 m ω).1 - (p - 1) / (s + 20 * (p - 1) ^ 2) -
                ((ceStateAt 1 m ω).1 - (p - 0) / (s + 20 * (p - 0) ^ 2))) ^ 2 := by
          calc 1 / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2
              = (1 / (21 + 20 * ((m + 1 : ℕ) : ℝ))) ^ 2 := by field_simp
            _ ≤ ((ceStateAt 1 m ω).1 - (p - 1) / (s + 20 * (p - 1) ^ 2) -
                ((ceStateAt 1 m ω).1 - (p - 0) / (s + 20 * (p - 0) ^ 2))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hdiff 2
        set a := (ceStateAt 1 m ω).1 - (p - 1) / (s + 20 * (p - 1) ^ 2)
        set b := (ceStateAt 1 m ω).1 - (p - 0) / (s + 20 * (p - 0) ^ 2)
        have hab : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
        have hq : 1 / (4 * (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2) =
            (1 / 4 : ℝ) * (1 / (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2) := by
          field_simp
        linarith
      dsimp only [u]
      rw [integral_ceStepFn_comp 1 m (fun st : ℝ × ℝ ↦ st.1 ^ 2) (by fun_prop) hint_sq]
      calc 1 / (4 * (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2)
          = ∫ _ : ℕ → Bool, 1 / (4 * (21 + 20 * ((m + 1 : ℕ) : ℝ)) ^ 2) ∂coinSeqMeasure := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ ω, (1 / 2 : ℝ) * ((ceStepFn (ceStateAt 1 m ω) true).1 ^ 2 +
              (ceStepFn (ceStateAt 1 m ω) false).1 ^ 2) ∂coinSeqMeasure :=
            integral_mono (integrable_const _) (integrable_ceStepFn_sq_avg m) hpt
  have hexp_base : ∀ m : ℕ, 6400 ≤ m →
      (64 / 65 : ℝ) ^ m ≤ 1 / (160 * ((m : ℝ) + 1) ^ 6) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have h64 : (64 / 65 : ℝ) ^ 64 ≤ 1 / 2 := by norm_num
      have h100 : ((1 / 2 : ℝ)) ^ 100 ≤ 1 / (160 * ((6400 : ℕ) + 1 : ℝ) ^ 6) := by norm_num
      calc (64 / 65 : ℝ) ^ 6400 = ((64 / 65 : ℝ) ^ 64) ^ 100 := by rw [← pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ 100 := pow_le_pow_left₀ (by positivity) h64 100
        _ ≤ 1 / (160 * ((6400 : ℕ) + 1 : ℝ) ^ 6) := h100
    | succ m hm ihm =>
      have hm_ge : (6400 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hstep_rat :
          (64 / 65 : ℝ) * (1 / (160 * ((m : ℝ) + 1) ^ 6)) ≤
            1 / (160 * (((m + 1 : ℕ) : ℝ) + 1) ^ 6) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_nonneg (show 0 ≤ (m : ℝ) by linarith) 6,
          pow_nonneg (show 0 ≤ (m : ℝ) by linarith) 5,
          pow_nonneg (show 0 ≤ (m : ℝ) by linarith) 4,
          pow_nonneg (show 0 ≤ (m : ℝ) by linarith) 3, sq_nonneg (m : ℝ)]
      calc (64 / 65 : ℝ) ^ (m + 1) = (64 / 65 : ℝ) * (64 / 65 : ℝ) ^ m := by ring
        _ ≤ (64 / 65 : ℝ) * (1 / (160 * ((m : ℝ) + 1) ^ 6)) :=
            mul_le_mul_of_nonneg_left ihm (by norm_num)
        _ ≤ 1 / (160 * (((m + 1 : ℕ) : ℝ) + 1) ^ 6) := hstep_rat
  let v : ℕ → ℝ := fun k ↦ u k - 160 * ((k : ℝ) + 1) ^ 3 * (64 / 65 : ℝ) ^ k
  have hv_le_u : ∀ k : ℕ, v k ≤ u k := fun k ↦ by
    dsimp only [v]
    linarith [show 0 ≤ 160 * ((k : ℝ) + 1) ^ 3 * (64 / 65 : ℝ) ^ k by positivity]
  have hv6400_pos : 0 < v 6400 := by
    have hu_lb : (1 / 10 ^ 11 : ℝ) ≤ u 6400 :=
      (by norm_num : (1 / 10 ^ 11 : ℝ) ≤ 1 / (4 * (21 + 20 * (6400 : ℝ)) ^ 2)).trans
        (by simpa using hu_poly_lb 6400)
    have hexp_ub : (64 / 65 : ℝ) ^ 6400 ≤ 1 / (160 * ((6400 : ℝ) + 1) ^ 6) := by
      simpa using hexp_base 6400 le_rfl
    have hsub_ub :
        160 * (((6400 : ℕ) : ℝ) + 1) ^ 3 * (64 / 65 : ℝ) ^ 6400 ≤ (1 / 10 ^ 11 : ℝ) / 2 := by
      calc 160 * (((6400 : ℕ) : ℝ) + 1) ^ 3 * (64 / 65 : ℝ) ^ 6400
          ≤ 160 * ((6400 : ℝ) + 1) ^ 3 * (1 / (160 * ((6400 : ℝ) + 1) ^ 6)) := by
            simpa using mul_le_mul_of_nonneg_left hexp_ub (by positivity)
        _ ≤ (1 / 10 ^ 11 : ℝ) / 2 := by norm_num
    dsimp only [v]
    exact (by norm_num : (0 : ℝ) < (1 / 10 ^ 11 : ℝ) - (1 / 10 ^ 11 : ℝ) / 2).trans_le
      (sub_le_sub hu_lb hsub_ub)
  let c0 : ℝ := min (v 6400 * (6401 : ℝ) ^ (9 / 10 : ℝ)) 1
  have hc0_pos : 0 < c0 := lt_min (mul_pos hv6400_pos (by positivity)) zero_lt_one
  have hv_ge : ∀ k : ℕ, 6400 ≤ k → c0 * ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ)) ≤ v k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : c0 ≤ v 6400 * (6401 : ℝ) ^ (9 / 10 : ℝ) := min_le_left _ _
      have h6401_pos : (0 : ℝ) < (6401 : ℝ) := by norm_num
      have hcast : ((6400 : ℝ) + 1) = (6401 : ℝ) := by norm_num
      simp only [Nat.cast_ofNat]
      rw [hcast]
      calc c0 * (6401 : ℝ) ^ (-(9 / 10 : ℝ))
          ≤ (v 6400 * (6401 : ℝ) ^ (9 / 10 : ℝ)) * (6401 : ℝ) ^ (-(9 / 10 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = v 6400 * ((6401 : ℝ) ^ (9 / 10 : ℝ) * (6401 : ℝ) ^ (-(9 / 10 : ℝ))) := by
            rw [mul_assoc]
        _ = v 6400 * (6401 : ℝ) ^ ((9 / 10 : ℝ) + -(9 / 10 : ℝ)) := by
            rw [← Real.rpow_add h6401_pos]
        _ = v 6400 := by simp only [add_neg_cancel, Real.rpow_zero, mul_one]
    | succ k hk ih =>
      have hk_ge : (4480 : ℝ) ≤ (k : ℝ) := by
        have hk6400 : (6400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      have hrec := integral_ceState_sq_rec k (by omega)
      have hcoeff_nn : 0 ≤ 1 - 7 / (8 * (k : ℝ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have hratio9 : ((k : ℝ) + 2) ^ (-(9 / 10 : ℝ)) ≤
          (1 - 1791 / (2000 * ((k : ℝ) + 2))) * ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ)) :=
        rpow_nine_tenths_step_le hk_ge
      have hcoeff9 : 1 - 1791 / (2000 * ((k : ℝ) + 2)) ≤ 1 - 7 / (8 * (k : ℝ)) := by
        rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hbrack :
          0 ≤ 160 * (1 - 7 / (8 * (k : ℝ))) * ((k : ℝ) + 1) ^ 3 -
            160 * ((k : ℝ) + 2) ^ 3 * (64 / 65 : ℝ) - ((k : ℝ) + 1) ^ 2 := by
        have hc_lb : (5119 / 5120 : ℝ) ≤ 1 - 7 / (8 * (k : ℝ)) := by
          have hsmall : 7 / (8 * (k : ℝ)) ≤ 1 / 5120 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hcube_ub : ((k : ℝ) + 2) ^ 3 ≤ (4482 / 4481 : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 3 := by
          calc ((k : ℝ) + 2) ^ 3 ≤ ((4482 / 4481 : ℝ) * ((k : ℝ) + 1)) ^ 3 :=
                pow_le_pow_left₀ hk2_pos.le (by linarith) 3
            _ = (4482 / 4481 : ℝ) ^ 3 * ((k : ℝ) + 1) ^ 3 := by ring
        have hsq_ub : ((k : ℝ) + 1) ^ 2 ≤ (1 / 4481 : ℝ) * ((k : ℝ) + 1) ^ 3 := by
          nlinarith [sq_nonneg ((k : ℝ) + 1)]
        nlinarith [pow_pos hk1_pos 3]
      have hv_step : (1 - 7 / (8 * (k : ℝ))) * v k ≤ v (k + 1) := by
        have hpow_succ : (64 / 65 : ℝ) ^ (k + 1) = (64 / 65 : ℝ) * (64 / 65 : ℝ) ^ k := by ring
        have hpow_nn : 0 ≤ (64 / 65 : ℝ) ^ k := by positivity
        have hid :
            (1 - 7 / (8 * (k : ℝ))) * u k - ((k : ℝ) + 1) ^ 2 * (64 / 65 : ℝ) ^ k -
              160 * ((k : ℝ) + 2) ^ 3 * ((64 / 65 : ℝ) * (64 / 65 : ℝ) ^ k) =
            (1 - 7 / (8 * (k : ℝ))) * v k +
              (160 * (1 - 7 / (8 * (k : ℝ))) * ((k : ℝ) + 1) ^ 3 -
                160 * ((k : ℝ) + 2) ^ 3 * (64 / 65 : ℝ) - ((k : ℝ) + 1) ^ 2) *
                (64 / 65 : ℝ) ^ k := by
          dsimp only [v]; ring
        have hmul_nn : 0 ≤ (160 * (1 - 7 / (8 * (k : ℝ))) * ((k : ℝ) + 1) ^ 3 -
            160 * ((k : ℝ) + 2) ^ 3 * (64 / 65 : ℝ) - ((k : ℝ) + 1) ^ 2) *
            (64 / 65 : ℝ) ^ k := mul_nonneg hbrack hpow_nn
        dsimp only [v] at hrec ⊢
        push_cast
        rw [hpow_succ]
        linarith
      calc c0 * (((k + 1 : ℕ) : ℝ) + 1) ^ (-(9 / 10 : ℝ))
          = c0 * ((k : ℝ) + 2) ^ (-(9 / 10 : ℝ)) := by
            congr 2; push_cast; ring
        _ ≤ c0 * ((1 - 1791 / (2000 * ((k : ℝ) + 2))) * ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_left hratio9 hc0_pos.le
        _ ≤ c0 * ((1 - 7 / (8 * (k : ℝ))) * ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcoeff9 (by positivity)) hc0_pos.le
        _ = (1 - 7 / (8 * (k : ℝ))) * (c0 * ((k : ℝ) + 1) ^ (-(9 / 10 : ℝ))) := by ring
        _ ≤ (1 - 7 / (8 * (k : ℝ))) * v k := mul_le_mul_of_nonneg_left ih hcoeff_nn
        _ ≤ v (k + 1) := hv_step
  let C1 : ℝ := max C 1
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let B : ℝ := 40 * C1 / c0
  have hB_pos : 0 < B := by positivity
  let n : ℕ := max 6400 (Nat.ceil (B ^ 20) + 2)
  have hn_ge_6400 : 6400 ≤ n := le_max_left _ _
  have hn_ge2 : 2 ≤ n := le_trans (by omega : 2 ≤ 6400) hn_ge_6400
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_ge_B20 : B ^ 20 < (n : ℝ) := by
    have h1 : B ^ 20 ≤ (Nat.ceil (B ^ 20) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (B ^ 20) + 2 : ℕ) ≤ n := le_max_right _ _
    have h3 : ((Nat.ceil (B ^ 20) + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    push_cast at h3
    linarith
  have hB_lt_rpow : B < (n : ℝ) ^ (1 / 20 : ℝ) := by
    have h1 : (B ^ 20) ^ (1 / 20 : ℝ) < (n : ℝ) ^ (1 / 20 : ℝ) :=
      Real.rpow_lt_rpow (by positivity) hn_ge_B20 (by norm_num)
    rw [← Real.rpow_natCast B 20, ← Real.rpow_mul hB_pos.le] at h1
    norm_num at h1
    exact h1
  have hlog_le : Real.log (n : ℝ) ≤ 20 * (n : ℝ) ^ (1 / 20 : ℝ) :=
    log_le_twenty_rpow hn_pos
  have hn1_rpow : (1 / 2 : ℝ) * (n : ℝ) ^ (-(9 / 10 : ℝ)) ≤
      ((n : ℝ) + 1) ^ (-(9 / 10 : ℝ)) := by
    have hle : ((n : ℝ) + 1) ^ (9 / 10 : ℝ) ≤ 2 * (n : ℝ) ^ (9 / 10 : ℝ) := by
      have h1 : ((n : ℝ) + 1) ^ (9 / 10 : ℝ) ≤ (2 * (n : ℝ)) ^ (9 / 10 : ℝ) :=
        Real.rpow_le_rpow hn1_pos.le (by linarith) (by norm_num)
      rw [Real.mul_rpow zero_le_two hn_pos.le] at h1
      have h29 : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (9 / 10 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      nlinarith [Real.rpow_nonneg hn_pos.le (9 / 10 : ℝ)]
    rw [Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_div, one_div]
    exact inv_anti₀ (by positivity) hle
  have hsplit_rpow : (n : ℝ) ^ (-(9 / 10 : ℝ)) =
      (n : ℝ) ^ (1 / 20 : ℝ) * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹) := by
    have hinv : (n : ℝ)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (n : ℝ)).symm
    rw [hinv, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; norm_num
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have hlhs_le : C * (Real.log (n : ℝ) / (n : ℝ)) ≤
      20 * C1 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹) := by
    calc C * (Real.log (n : ℝ) / (n : ℝ))
        ≤ C1 * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (div_nonneg hlog_nn hn_pos.le)
      _ ≤ C1 * ((20 * (n : ℝ) ^ (1 / 20 : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hn_pos.le) hC1_pos.le
      _ = 20 * C1 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹) := by rw [div_eq_mul_inv]; ring
  have hrhs_gt : 20 * C1 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹) <
      c0 * ((n : ℝ) + 1) ^ (-(9 / 10 : ℝ)) := by
    have h1 : 20 * C1 < (c0 / 2) * (n : ℝ) ^ (1 / 20 : ℝ) := by
      have hB_mul : 40 * C1 < c0 * (n : ℝ) ^ (1 / 20 : ℝ) := by
        rw [mul_comm c0, ← div_lt_iff₀ hc0_pos]
        exact hB_lt_rpow
      linarith
    have hfactor_pos : 0 < (n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹ := by positivity
    calc 20 * C1 * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹)
        < ((c0 / 2) * (n : ℝ) ^ (1 / 20 : ℝ)) * ((n : ℝ) ^ (1 / 20 : ℝ) * (n : ℝ)⁻¹) :=
          mul_lt_mul_of_pos_right h1 hfactor_pos
      _ = c0 * ((1 / 2 : ℝ) * (n : ℝ) ^ (-(9 / 10 : ℝ))) := by
          rw [hsplit_rpow]; ring
      _ ≤ c0 * ((n : ℝ) + 1) ^ (-(9 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hn1_rpow hc0_pos.le
  have hint_eq :
      ∫ ω, ‖thetaHat oneDimBernoulliModel 0 20 unitVec1 n ω -
        oneDimBernoulliModel.θ‖ ^ 2 ∂oneDimBernoulliModel.μ = u n := by
    rw [oneDimBernoulliModel_theta, oneDimBernoulliModel_mu]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [ceStateAt_def, Real.norm_eq_abs, sq_abs]
  refine ⟨n, hn_ge2, ?_⟩
  rw [hint_eq]
  exact ((hlhs_le.trans_lt hrhs_gt).trans_le (hv_ge n hn_ge_6400)).trans_le (hv_le_u n)

end LargeStepL2Counterexample

section LargeStepAECounterexample

private def ceX (k : ℕ) (ω : ℕ → Bool) : ℝ := (ceStateAt 2000 k ω).1

private def ceS (k : ℕ) (ω : ℕ → Bool) : ℝ := (ceStateAt 2000 k ω).2

private def ceZ (k : ℕ) (ω : ℕ → Bool) : ℝ := (k : ℝ) ^ (9 / 20 : ℝ) * ceX k ω

private def ceStepMean (st : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((ceStepFn st true).1 + (ceStepFn st false).1)

private def ceStepDiff (st : ℝ × ℝ) (b : Bool) : ℝ :=
  (ceStepFn st b).1 - ceStepMean st

private def ceGoodUntil (k : ℕ) : Set (ℕ → Bool) :=
  {ω | ∀ j ∈ Finset.Icc 640 k, (4 / 7 : ℝ) * (j : ℝ) ≤ ceS j ω ∧ 0 < ceX j ω}

private def ceMartInc (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if 640 ≤ k then
    (ceGoodUntil k).indicator
      (fun ω' ↦ ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepDiff (ceStateAt 2000 k ω') (ω' k)) ω
  else 0

private def ceMartSum (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  ∑ k ∈ Finset.range n, ceMartInc k ω

private lemma ceX_640_ge (ω : ℕ → Bool) : (1360 : ℝ) ≤ ceX 640 ω := by
  have hstep : ∀ k : ℕ, 2000 - (k : ℝ) ≤ ceX k ω := by
    intro k
    induction k with
    | zero => simp [ceX, ceStateAt_zero]
    | succ k ih =>
      have hsucc := (ceStateAt_succ_and_inv 2000 k ω).1
      have hs1 : 1 ≤ (ceStateAt 2000 k ω).2 := (ceStateAt_succ_and_inv 2000 k ω).2.1
      change 2000 - ((k + 1 : ℕ) : ℝ) ≤ (ceStateAt 2000 (k + 1) ω).1
      rw [hsucc, ceStepFn_def]
      set p := Real.sigmoid (ceStateAt 2000 k ω).1
      set y := boolIndicator (ω k)
      have hp0 : 0 ≤ p := Real.sigmoid_nonneg _
      have hp1 : p ≤ 1 := Real.sigmoid_le_one _
      have hy0 : 0 ≤ y := by dsimp only [y]; cases ω k <;> simp
      have hy1 : y ≤ 1 := by dsimp only [y]; cases ω k <;> simp
      have hden : 1 ≤ (ceStateAt 2000 k ω).2 + 20 * (p - y) ^ 2 := by
        nlinarith [sq_nonneg (p - y)]
      have hdiv : (p - y) / ((ceStateAt 2000 k ω).2 + 20 * (p - y) ^ 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      change 2000 - (k : ℝ) ≤ (ceStateAt 2000 k ω).1 at ih
      push_cast
      linarith
  have h640 := hstep 640
  norm_num at h640
  exact h640

private lemma ceZ_640_ge (ω : ℕ → Bool) : (21760 : ℝ) ≤ ceZ 640 ω := by
  have h512 : (16 : ℝ) ≤ (640 : ℝ) ^ (9 / 20 : ℝ) := by
    have hpow2 : (16 : ℝ) ≤ (2 : ℝ) ^ (81 / 20 : ℝ) := by
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ (81 / 20 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hpow512 : (2 : ℝ) ^ (81 / 20 : ℝ) = (512 : ℝ) ^ (9 / 20 : ℝ) := by
      have h9 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
      rw [h9, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (16 : ℝ) ≤ (512 : ℝ) ^ (9 / 20 : ℝ) := by linarith
      _ ≤ (640 : ℝ) ^ (9 / 20 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hx := ceX_640_ge ω
  dsimp only [ceZ]
  push_cast
  nlinarith

private lemma ceStepMean_ge {k : ℕ} (hk : 640 ≤ k) {st : ℝ × ℝ} (hx : 0 < st.1)
    (hs : (4 / 7 : ℝ) * (k : ℝ) ≤ st.2) :
    (1 - 7 / (16 * (k : ℝ))) * st.1 ≤ ceStepMean st := by
  simp only [ceStepMean, ceStepFn_def, boolIndicator_true, boolIndicator_false]
  set p := Real.sigmoid st.1
  set s := st.2
  set d1 := s + 20 * (p - 1) ^ 2
  set d0 := s + 20 * (p - 0) ^ 2
  have hk_ge : (640 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_ge5 : 5 ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hd1_pos : 0 < d1 := by dsimp only [d1]; positivity
  have hd0_pos : 0 < d0 := by dsimp only [d0]; positivity
  have hid :
      (1 / 2 : ℝ) * ((st.1 - (p - 1) / d1) + (st.1 - (p - 0) / d0)) =
        st.1 - (2 * p - 1) * (s - 20 * p * (1 - p)) / (2 * (d1 * d0)) := by
    have hd1_ne : d1 ≠ 0 := hd1_pos.ne'
    have hd0_ne : d0 ≠ 0 := hd0_pos.ne'
    dsimp only [d1, d0]
    field_simp [hd1_ne, hd0_ne]
    ring
  have hp_ge : 1 / 2 ≤ p := by simpa [p, Real.sigmoid_zero] using Real.sigmoid_monotone hx.le
  have h2p_nn : 0 ≤ 2 * p - 1 := by linarith
  have h2p_le : 2 * p - 1 ≤ (1 / 2 : ℝ) * st.1 := by
    have hlip := abs_logisticLink_sub_le st.1 0
    rw [logisticLink_def, logisticLink_def, Real.sigmoid_zero, sub_zero,
      abs_of_nonneg (by linarith), abs_of_pos hx] at hlip
    linarith
  have hnum_nn : 0 ≤ s - 20 * p * (1 - p) := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hnum_le : s - 20 * p * (1 - p) ≤ s := by
    nlinarith [Real.sigmoid_nonneg st.1, Real.sigmoid_le_one st.1]
  have hden_ge : s ^ 2 ≤ d1 * d0 := by
    have h1 : s ≤ d1 := by dsimp only [d1]; nlinarith [sq_nonneg (p - 1)]
    have h0 : s ≤ d0 := by dsimp only [d0]; nlinarith [sq_nonneg (p - 0)]
    nlinarith
  have hdrift_le :
      (2 * p - 1) * (s - 20 * p * (1 - p)) / (2 * (d1 * d0)) ≤ 7 / (16 * (k : ℝ)) * st.1 := by
    have h1 : (2 * p - 1) * (s - 20 * p * (1 - p)) / (2 * (d1 * d0)) ≤
        ((1 / 2 : ℝ) * st.1) * s / (2 * s ^ 2) := by
      calc (2 * p - 1) * (s - 20 * p * (1 - p)) / (2 * (d1 * d0))
          ≤ ((1 / 2 : ℝ) * st.1) * s / (2 * (d1 * d0)) :=
            div_le_div_of_nonneg_right (mul_le_mul h2p_le hnum_le hnum_nn (by positivity))
              (by positivity)
        _ ≤ ((1 / 2 : ℝ) * st.1) * s / (2 * s ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : ((1 / 2 : ℝ) * st.1) * s / (2 * s ^ 2) = (1 / (4 * s)) * st.1 := by
      field_simp [hs_pos.ne']; ring
    have h3 : 1 / (4 * s) ≤ 7 / (16 * (k : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (2 * p - 1) * (s - 20 * p * (1 - p)) / (2 * (d1 * d0))
        ≤ (1 / (4 * s)) * st.1 := h1.trans_eq h2
      _ ≤ (7 / (16 * (k : ℝ))) * st.1 := mul_le_mul_of_nonneg_right h3 hx.le
  linarith

private lemma rpow_nine_twentieths_step {k : ℕ} (hk : 640 ≤ k) :
    (k : ℝ) ^ (9 / 20 : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * (1 - 7 / (16 * (k : ℝ))) := by
  have hk_ge : (640 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  set u : ℝ := 1 / ((k : ℝ) + 1)
  set t : ℝ := (9 / 20 : ℝ) * u
  have ht_pos : 0 < t := by positivity
  have h1 : (k : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-u) := by
    have hid : (k : ℝ) / ((k : ℝ) + 1) = (-u) + 1 := by
      dsimp only [u]; field_simp [hk1_pos.ne']; ring
    rw [hid]
    exact Real.add_one_le_exp (-u)
  have h2 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (9 / 20 : ℝ) ≤ Real.exp (-t) := by
    calc ((k : ℝ) / ((k : ℝ) + 1)) ^ (9 / 20 : ℝ)
        ≤ (Real.exp (-u)) ^ (9 / 20 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = Real.exp (-u * (9 / 20 : ℝ)) := (Real.exp_mul (-u) (9 / 20 : ℝ)).symm
      _ = Real.exp (-t) := by congr 1; dsimp only [t]; ring
  have h3 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp t])
  have h4 : (1 + t)⁻¹ ≤ 1 - 7 / (16 * (k : ℝ)) := by
    have ht_eq : 1 + t = (20 * (k : ℝ) + 29) / (20 * ((k : ℝ) + 1)) := by
      dsimp only [t, u]; field_simp [hk1_pos.ne']; ring
    have hrhs_eq : 1 - 7 / (16 * (k : ℝ)) = (16 * (k : ℝ) - 7) / (16 * (k : ℝ)) := by
      field_simp [hk_pos.ne']
    rw [ht_eq, inv_div, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h5 : ((k : ℝ) / ((k : ℝ) + 1)) ^ (9 / 20 : ℝ) ≤ 1 - 7 / (16 * (k : ℝ)) :=
    h2.trans (h3.trans h4)
  rw [Real.div_rpow hk_pos.le hk1_pos.le] at h5
  have hmul := mul_le_mul_of_nonneg_left h5
    (Real.rpow_nonneg hk1_pos.le (9 / 20 : ℝ))
  have hcancel :
      ((k : ℝ) + 1) ^ (9 / 20 : ℝ) * ((k : ℝ) ^ (9 / 20 : ℝ) / ((k : ℝ) + 1) ^ (9 / 20 : ℝ)) =
        (k : ℝ) ^ (9 / 20 : ℝ) := by
    have hne : ((k : ℝ) + 1) ^ (9 / 20 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hk1_pos _).ne'
    field_simp [hne]
  push_cast
  linarith

private lemma ceStepDiff_true_add_false (st : ℝ × ℝ) :
    ceStepDiff st true + ceStepDiff st false = 0 := by
  dsimp only [ceStepDiff, ceStepMean]
  ring

private lemma abs_ceStepDiff_le (st : ℝ × ℝ) (hs : 1 ≤ st.2) (b : Bool) :
    |ceStepDiff st b| ≤ 1 / (2 * st.2) := by
  have hd_eq : (ceStepFn st true).1 - (ceStepFn st false).1 =
      (1 - Real.sigmoid st.1) / (st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2) +
        Real.sigmoid st.1 / (st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2) := by
    simp only [ceStepFn_def, boolIndicator_true, boolIndicator_false]
    ring
  have hs_pos : 0 < st.2 := by linarith
  have hp0 : 0 ≤ Real.sigmoid st.1 := Real.sigmoid_nonneg _
  have hp1 : Real.sigmoid st.1 ≤ 1 := Real.sigmoid_le_one _
  have hd_nn : 0 ≤ (ceStepFn st true).1 - (ceStepFn st false).1 := by
    rw [hd_eq]
    have ht1 : 0 ≤ (1 - Real.sigmoid st.1) / (st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2) :=
      div_nonneg (sub_nonneg.mpr hp1) (by positivity)
    have ht2 : 0 ≤ Real.sigmoid st.1 / (st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2) :=
      div_nonneg hp0 (by positivity)
    linarith
  have hd_le : (ceStepFn st true).1 - (ceStepFn st false).1 ≤ 1 / st.2 := by
    rw [hd_eq]
    have h1 : (1 - Real.sigmoid st.1) / (st.2 + 20 * (Real.sigmoid st.1 - 1) ^ 2) ≤
        (1 - Real.sigmoid st.1) / st.2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hp1) hs_pos
        (by nlinarith [sq_nonneg (Real.sigmoid st.1 - 1)])
    have h2 : Real.sigmoid st.1 / (st.2 + 20 * (Real.sigmoid st.1 - 0) ^ 2) ≤
        Real.sigmoid st.1 / st.2 :=
      div_le_div_of_nonneg_left hp0 hs_pos (by nlinarith [sq_nonneg (Real.sigmoid st.1 - 0)])
    have hsum : (1 - Real.sigmoid st.1) / st.2 + Real.sigmoid st.1 / st.2 = 1 / st.2 := by
      rw [← add_div, sub_add_cancel]
    linarith
  have hval : |ceStepDiff st b| =
      (1 / 2 : ℝ) * ((ceStepFn st true).1 - (ceStepFn st false).1) := by
    cases b
    · have hid : ceStepDiff st false =
          -((1 / 2 : ℝ) * ((ceStepFn st true).1 - (ceStepFn st false).1)) := by
        dsimp only [ceStepDiff, ceStepMean]; ring
      rw [hid, abs_neg, abs_of_nonneg (by positivity)]
    · have hid : ceStepDiff st true =
          (1 / 2 : ℝ) * ((ceStepFn st true).1 - (ceStepFn st false).1) := by
        dsimp only [ceStepDiff, ceStepMean]; ring
      rw [hid, abs_of_nonneg (by positivity)]
  rw [hval]
  calc (1 / 2 : ℝ) * ((ceStepFn st true).1 - (ceStepFn st false).1)
      ≤ (1 / 2 : ℝ) * (1 / st.2) := mul_le_mul_of_nonneg_left hd_le (by norm_num)
    _ = 1 / (2 * st.2) := by ring

private lemma measurableSet_ceGoodUntil (k : ℕ) :
    MeasurableSet[coinFiltration k] (ceGoodUntil k) := by
  have heq : ceGoodUntil k =
      ⋂ j ∈ Finset.Icc 640 k,
        ({ω | (4 / 7 : ℝ) * (j : ℝ) ≤ ceS j ω} ∩ {ω | 0 < ceX j ω}) := by
    ext ω; simp [ceGoodUntil]
  rw [heq]
  refine Finset.measurableSet_biInter (Finset.Icc 640 k) fun j hj ↦ ?_
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
  have hmeas_j : Measurable[coinFiltration k] (ceStateAt 2000 j) :=
    (measurable_ceStateAt 2000 j).mono (coinFiltration.mono hjk) le_rfl
  have hS_meas : Measurable[coinFiltration k] (ceS j) := measurable_snd.comp hmeas_j
  have hX_meas : Measurable[coinFiltration k] (ceX j) := measurable_fst.comp hmeas_j
  exact (measurableSet_le measurable_const hS_meas).inter
    (measurableSet_lt measurable_const hX_meas)

private lemma ceGoodUntil_mono {j k : ℕ} (hjk : j ≤ k) :
    ceGoodUntil k ⊆ ceGoodUntil j := fun _ hω i hi ↦
  hω i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hjk⟩)

private lemma measurable_ceStepDiff_pair :
    Measurable fun p : (ℝ × ℝ) × Bool ↦ ceStepDiff p.1 p.2 := by
  have hm_mean : Measurable fun st : ℝ × ℝ ↦ ceStepMean st := by
    have ht : Measurable fun st : ℝ × ℝ ↦ (ceStepFn st true).1 :=
      measurable_fst.comp (measurable_ceStepFn_pair.comp (measurable_id.prodMk measurable_const))
    have hf : Measurable fun st : ℝ × ℝ ↦ (ceStepFn st false).1 :=
      measurable_fst.comp (measurable_ceStepFn_pair.comp (measurable_id.prodMk measurable_const))
    exact (ht.add hf).const_mul (1 / 2)
  exact (measurable_fst.comp measurable_ceStepFn_pair).sub (hm_mean.comp measurable_fst)

private lemma measurable_ceMartInc (k : ℕ) :
    Measurable[coinFiltration (k + 1)] (ceMartInc k) := by
  by_cases hk : 640 ≤ k
  · have hfn : ceMartInc k =
        (ceGoodUntil k).indicator (fun ω ↦
          ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepDiff (ceStateAt 2000 k ω) (ω k)) := by
      funext ω
      simp only [ceMartInc, ite_eq_left hk]
    rw [hfn]
    have hE : MeasurableSet[coinFiltration (k + 1)] (ceGoodUntil k) :=
      coinFiltration.mono (Nat.le_succ k) _ (measurableSet_ceGoodUntil k)
    have hst : Measurable[coinFiltration (k + 1)] (ceStateAt 2000 k) :=
      (measurable_ceStateAt 2000 k).mono (coinFiltration.mono (Nat.le_succ k)) le_rfl
    have hb : Measurable[coinFiltration (k + 1)] (fun ω : ℕ → Bool ↦ ω k) :=
      measurable_coinCoord_filtration (Nat.lt_succ_self k)
    exact ((measurable_ceStepDiff_pair.comp (hst.prodMk hb)).const_mul _).indicator hE
  · have hfn : ceMartInc k = fun _ ↦ 0 := by
      funext ω
      simp only [ceMartInc, ite_eq_right hk]
    rw [hfn]
    exact measurable_const

private lemma abs_ceMartInc_le (k : ℕ) (ω : ℕ → Bool) :
    |ceMartInc k ω| ≤ ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2 := by
  by_cases hk : 640 ≤ k
  · by_cases hω : ω ∈ ceGoodUntil k
    · simp only [ceMartInc, ite_eq_left hk, Set.indicator_of_mem hω, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _)]
      have hdiff := abs_ceStepDiff_le (ceStateAt 2000 k ω) (ceStateAt_bound 2000 k ω).2 (ω k)
      have hhalf : 1 / (2 * (ceStateAt 2000 k ω).2) ≤ 1 / 2 := by
        have hs1 : 1 ≤ (ceStateAt 2000 k ω).2 := (ceStateAt_bound 2000 k ω).2
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      calc ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * |ceStepDiff (ceStateAt 2000 k ω) (ω k)|
          ≤ ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * (1 / 2) :=
            mul_le_mul_of_nonneg_left (hdiff.trans hhalf)
              (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _)
        _ = ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2 := by ring
    · simp only [ceMartInc, ite_eq_left hk, Set.indicator_of_notMem hω, abs_zero]
      positivity
  · simp only [ceMartInc, ite_eq_right hk, abs_zero]
    positivity

private lemma integrable_ceMartInc (k : ℕ) : Integrable (ceMartInc k) coinSeqMeasure :=
  Integrable.of_bound
    ((measurable_ceMartInc k).mono (coinFiltration.le (k + 1)) le_rfl).aestronglyMeasurable
    (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2) (ae_of_all _ (abs_ceMartInc_le k))

private lemma integrable_ceMartInc_mul (j k : ℕ) :
    Integrable (fun ω ↦ ceMartInc j ω * ceMartInc k ω) coinSeqMeasure := by
  refine Integrable.of_bound
    ((measurable_ceMartInc j |>.mono (coinFiltration.le (j + 1)) le_rfl).mul
      ((measurable_ceMartInc k).mono (coinFiltration.le (k + 1)) le_rfl)).aestronglyMeasurable
    ((((j + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2) * (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2))
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_ceMartInc_le j ω) (abs_ceMartInc_le k ω) (abs_nonneg _) (by positivity)

private lemma integral_ceMartInc_mul_eq_zero {j k : ℕ} (hjk : j < k) :
    ∫ ω, ceMartInc j ω * ceMartInc k ω ∂coinSeqMeasure = 0 := by
  by_cases hk : 640 ≤ k
  · let F : (ℕ → Bool) → ℝ × ℝ × (ℝ × ℝ) := fun ω ↦
      (ceMartInc j ω, (ceGoodUntil k).indicator (fun _ ↦ (1 : ℝ)) ω, ceStateAt 2000 k ω)
    have hF_meas : Measurable[coinFiltration k] F := by
      have h1 : Measurable[coinFiltration k] (ceMartInc j) :=
        (measurable_ceMartInc j).mono (coinFiltration.mono hjk) le_rfl
      have h2 : Measurable[coinFiltration k]
          ((ceGoodUntil k).indicator (fun _ ↦ (1 : ℝ))) :=
        measurable_const.indicator (measurableSet_ceGoodUntil k)
      exact h1.prodMk (h2.prodMk (measurable_ceStateAt 2000 k))
    let g : ℝ × ℝ × (ℝ × ℝ) → Bool → ℝ := fun p b ↦
      p.1 * (p.2.1 * (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepDiff p.2.2 b))
    have hg_meas : Measurable fun q : (ℝ × ℝ × (ℝ × ℝ)) × Bool ↦ g q.1 q.2 := by
      have hst : Measurable fun q : (ℝ × ℝ × (ℝ × ℝ)) × Bool ↦ (q.1.2.2, q.2) :=
        (measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd
      have hdiff : Measurable fun q : (ℝ × ℝ × (ℝ × ℝ)) × Bool ↦ ceStepDiff q.1.2.2 q.2 :=
        measurable_ceStepDiff_pair.comp hst
      exact (measurable_fst.comp measurable_fst).mul
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).mul (hdiff.const_mul _))
    have heq_mul : (fun ω ↦ ceMartInc j ω * ceMartInc k ω) = fun ω ↦ g (F ω) (ω k) := by
      funext ω
      by_cases hω : ω ∈ ceGoodUntil k
      · simp [F, g, ceMartInc, ite_eq_left hk, Set.indicator_of_mem hω]
      · simp [F, g, ceMartInc, Set.indicator_of_notMem hω]
    rw [heq_mul, integral_coinFiltration_mul_step_eq F hF_meas hF_meas.stronglyMeasurable g hg_meas
      (by simpa [← heq_mul] using integrable_ceMartInc_mul j k)]
    have hzero : (fun ω ↦ (1 / 2 : ℝ) * (g (F ω) true + g (F ω) false)) = fun _ ↦ 0 := by
      funext ω
      dsimp only [g]
      let c := ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ)
      let f1 := (F ω).1
      let f2 := (F ω).2.1
      let st := (F ω).2.2
      calc (1 / 2 : ℝ) *
            (f1 * (f2 * (c * ceStepDiff st true)) + f1 * (f2 * (c * ceStepDiff st false)))
          = (1 / 2 : ℝ) * f1 * f2 * c * (ceStepDiff st true + ceStepDiff st false) := by ring
        _ = 0 := by rw [ceStepDiff_true_add_false st]; ring
    rw [hzero, integral_zero]
  · have hk0 : (fun ω ↦ ceMartInc j ω * ceMartInc k ω) = fun _ ↦ 0 := by
      funext ω; simp [ceMartInc, ite_eq_right hk]
    rw [hk0, integral_zero]

private lemma rpow_neg_eleven_tenths_le {k : ℕ} (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) ≤
      20 * ((k : ℝ) ^ (-(1 / 10 : ℝ)) - ((k + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have h1 : 1 + 1 / (20 * ((k + 1 : ℕ) : ℝ)) ≤
      Real.exp (1 / (20 * ((k + 1 : ℕ) : ℝ))) := by
    linarith [Real.add_one_le_exp (1 / (20 * ((k + 1 : ℕ) : ℝ)))]
  have h2 : (1 + 1 / (20 * ((k + 1 : ℕ) : ℝ))) ^ 10 ≤
      Real.exp (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by
    calc (1 + 1 / (20 * ((k + 1 : ℕ) : ℝ))) ^ 10
        ≤ (Real.exp (1 / (20 * ((k + 1 : ℕ) : ℝ)))) ^ 10 :=
          pow_le_pow_left₀ (by positivity) h1 10
      _ = Real.exp (10 * (1 / (20 * ((k + 1 : ℕ) : ℝ)))) :=
          (Real.exp_nat_mul _ 10).symm
      _ = Real.exp (1 / (2 * ((k + 1 : ℕ) : ℝ))) := by congr 1; ring
  have hx_lt1 : 1 / (2 * ((k + 1 : ℕ) : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast; linarith
  have h3 : Real.exp (1 / (2 * ((k + 1 : ℕ) : ℝ))) ≤
      (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)))⁻¹ := by
    rw [← inv_inv (Real.exp (1 / (2 * ((k + 1 : ℕ) : ℝ)))), ← Real.exp_neg]
    exact inv_anti₀ (sub_pos.mpr hx_lt1) (by
      linarith [Real.add_one_le_exp (-(1 / (2 * ((k + 1 : ℕ) : ℝ))))])
  have h4 : (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)))⁻¹ ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hid : 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) =
        (2 * (k : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hk1_pos.ne']; ring
    rw [hid, inv_div, div_le_div_iff₀ (by positivity) hk_pos]
    push_cast
    nlinarith
  have hpow10 : (1 + 1 / (20 * ((k + 1 : ℕ) : ℝ))) ^ 10 ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) :=
    h2.trans (h3.trans h4)
  have hroot : 1 + 1 / (20 * ((k + 1 : ℕ) : ℝ)) ≤
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (1 / 10 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) hpow10 (show (0 : ℝ) ≤ 1 / 10 by norm_num)
    rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (by positivity)] at h5
    rw [show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h5
    exact h5
  have hmul := mul_le_mul_of_nonneg_right hroot
    (Real.rpow_nonneg hk1_pos.le (-(1 / 10 : ℝ)))
  have hleft1 :
      1 / (20 * ((k + 1 : ℕ) : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) =
        (1 / 20 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by
    have hinv : (((k + 1 : ℕ) : ℝ))⁻¹ = ((k + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      (Real.rpow_neg_one _).symm
    rw [show 1 / (20 * ((k + 1 : ℕ) : ℝ)) = (1 / 20 : ℝ) * (((k + 1 : ℕ) : ℝ))⁻¹ by ring,
      mul_assoc, hinv, ← Real.rpow_add hk1_pos]
    congr 2; norm_num
  have hright :
      (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ (1 / 10 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) =
        (k : ℝ) ^ (-(1 / 10 : ℝ)) := by
    rw [Real.div_rpow hk1_pos.le hk_pos.le, Real.rpow_neg hk1_pos.le, Real.rpow_neg hk_pos.le]
    have hne : ((k + 1 : ℕ) : ℝ) ^ (1 / 10 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos hk1_pos _).ne'
    have hne2 : (k : ℝ) ^ (1 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
    field_simp [hne, hne2]
  rw [add_mul, one_mul, hleft1, hright] at hmul
  linarith

private lemma integral_ceMartSum_sq_le (n : ℕ) :
    ∫ ω, ceMartSum n ω ^ 2 ∂coinSeqMeasure ≤ 20 := by
  let hint_prod := integrable_ceMartInc_mul
  have hsq_eq : (fun ω ↦ ceMartSum n ω ^ 2) =
      fun ω ↦ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ceMartInc j ω * ceMartInc k ω := by
    funext ω
    dsimp only [ceMartSum]
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsq_eq, integral_finsetSum _ fun j _ ↦
    integrable_finsetSum _ fun k _ ↦ hint_prod j k]
  have hdiag :
      ∑ j ∈ Finset.range n, ∫ ω, (∑ k ∈ Finset.range n, ceMartInc j ω * ceMartInc k ω)
          ∂coinSeqMeasure =
        ∑ j ∈ Finset.range n, ∫ ω, ceMartInc j ω ^ 2 ∂coinSeqMeasure := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hint_prod j k, ← Finset.add_sum_erase _ _ hj]
    have hoff : ∑ k ∈ (Finset.range n).erase j,
        ∫ ω, ceMartInc j ω * ceMartInc k ω ∂coinSeqMeasure = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact integral_ceMartInc_mul_eq_zero hlt
      · simpa only [mul_comm] using integral_ceMartInc_mul_eq_zero hgt
    rw [hoff, add_zero]
    simp only [sq]
  rw [hdiag]
  have hterm_le : ∀ k : ℕ, 640 ≤ k →
      ∫ ω, ceMartInc k ω ^ 2 ∂coinSeqMeasure ≤ ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by
    intro k hk
    have hpt : ∀ ω : ℕ → Bool, ceMartInc k ω ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by
      intro ω
      by_cases hω : ω ∈ ceGoodUntil k
      · have hs_ge : (4 / 7 : ℝ) * (k : ℝ) ≤ ceS k ω :=
          (hω k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hdiff := abs_ceStepDiff_le (ceStateAt 2000 k ω) (ceStateAt_bound 2000 k ω).2 (ω k)
        have hstep_le : |ceStepDiff (ceStateAt 2000 k ω) (ω k)| ≤ 7 / (8 * (k : ℝ)) := by
          have hs_pos : 0 < (ceStateAt 2000 k ω).2 := by linarith [(ceStateAt_bound 2000 k ω).2]
          have hinv : 1 / (2 * (ceStateAt 2000 k ω).2) ≤ 7 / (8 * (k : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            exact by
              have hS : (4 / 7 : ℝ) * (k : ℝ) ≤ (ceStateAt 2000 k ω).2 := hs_ge
              linarith
          exact hdiff.trans hinv
        have hinc_sq : ceMartInc k ω ^ 2 ≤
            (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * (7 / (8 * (k : ℝ)))) ^ 2 := by
          rw [← sq_abs (ceMartInc k ω)]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          simp only [ceMartInc, ite_eq_left hk, Set.indicator_of_mem hω, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _)]
          exact mul_le_mul_of_nonneg_left hstep_le (Real.rpow_nonneg (Nat.cast_nonneg (k + 1)) _)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hpow_eq :
            (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * (7 / (8 * (k : ℝ)))) ^ 2 =
              ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) *
                ((49 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2) := by
          have h1 : (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ)) ^ 2 =
              ((k + 1 : ℕ) : ℝ) ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk1_pos.le]
            congr 1; norm_num
          have h2 : ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ) =
              ((k + 1 : ℕ) : ℝ) ^ (9 / 10 : ℝ) := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hk1_pos]
            congr 1; norm_num
          rw [mul_pow, h1, ← h2]
          have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
          field_simp [hkne]
          ring
        have hfac : (49 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2 ≤ 1 := by
          have hk640 : (640 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hratio : ((k + 1 : ℕ) : ℝ) / (k : ℝ) ≤ 641 / 640 := by
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            push_cast; linarith
          calc (49 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2
              ≤ (49 / 64 : ℝ) * (641 / 640 : ℝ) ^ 2 := by
                refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2)
                  (by norm_num)
            _ ≤ 1 := by norm_num
        calc ceMartInc k ω ^ 2
            ≤ ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) *
                ((49 / 64 : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ 2) := hinc_sq.trans_eq hpow_eq
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hk1_pos.le _)
          _ = ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := mul_one _
      · simp only [ceMartInc, ite_eq_left hk, Set.indicator_of_notMem hω, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ ω, ceMartInc k ω ^ 2 ∂coinSeqMeasure
        ≤ ∫ _ : ℕ → Bool, ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) ∂coinSeqMeasure :=
          integral_mono (by simpa [sq] using hint_prod k k) (integrable_const _) hpt
      _ = ((k + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) := by
          rw [integral_const, probReal_univ, one_smul]
  by_cases hn : n ≤ 640
  · have hsum0 : ∑ j ∈ Finset.range n, ∫ ω, ceMartInc j ω ^ 2 ∂coinSeqMeasure = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj640 : ¬ (640 ≤ j) := by rw [Finset.mem_range] at hj; omega
      have h0 : (fun ω ↦ ceMartInc j ω ^ 2) = fun _ ↦ 0 := by
        funext ω; simp [ceMartInc, ite_eq_right hj640]
      rw [h0, integral_zero]
    rw [hsum0]
    norm_num
  · push Not at hn
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j ↦ ∫ ω, ceMartInc j ω ^ 2 ∂coinSeqMeasure) hn.le
    have hlow0 : ∑ j ∈ Finset.range 640, ∫ ω, ceMartInc j ω ^ 2 ∂coinSeqMeasure = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj640 : ¬ (640 ≤ j) := by rw [Finset.mem_range] at hj; omega
      have h0 : (fun ω ↦ ceMartInc j ω ^ 2) = fun _ ↦ 0 := by
        funext ω; simp [ceMartInc, ite_eq_right hj640]
      rw [h0, integral_zero]
    rw [← hsplit, hlow0, zero_add]
    have htele : ∑ i ∈ Finset.Ico 640 n,
        ((i : ℝ) ^ (-(1 / 10 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) =
        (640 : ℝ) ^ (-(1 / 10 : ℝ)) - (n : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have h := Finset.sum_Ico_sub (fun j : ℕ ↦ (j : ℝ) ^ (-(1 / 10 : ℝ))) hn.le
      have hneg : ∑ i ∈ Finset.Ico 640 n,
          ((i : ℝ) ^ (-(1 / 10 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) =
          -∑ i ∈ Finset.Ico 640 n,
            (((i + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ)) - (i : ℝ) ^ (-(1 / 10 : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hneg, h, neg_sub]
      simp only [Nat.cast_ofNat]
    calc ∑ j ∈ Finset.Ico 640 n, ∫ ω, ceMartInc j ω ^ 2 ∂coinSeqMeasure
        ≤ ∑ j ∈ Finset.Ico 640 n, ((j + 1 : ℕ) : ℝ) ^ (-(11 / 10 : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j (Finset.mem_Ico.mp hj).1
      _ ≤ ∑ j ∈ Finset.Ico 640 n,
            20 * ((j : ℝ) ^ (-(1 / 10 : ℝ)) - ((j + 1 : ℕ) : ℝ) ^ (-(1 / 10 : ℝ))) :=
          Finset.sum_le_sum fun j hj ↦
            rpow_neg_eleven_tenths_le (by have := (Finset.mem_Ico.mp hj).1; omega)
      _ = 20 * ((640 : ℝ) ^ (-(1 / 10 : ℝ)) - (n : ℝ) ^ (-(1 / 10 : ℝ))) := by
          rw [← Finset.mul_sum, htele]
      _ ≤ 20 * 1 := by
          have h640_le1 : (640 : ℝ) ^ (-(1 / 10 : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
          have hn_nn : 0 ≤ (n : ℝ) ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
          linarith
      _ = 20 := mul_one 20

private lemma integrable_ceMartSum_sq (N : ℕ) :
    Integrable (fun ω ↦ ceMartSum N ω ^ 2) coinSeqMeasure := by
  have hmeas : Measurable fun ω ↦ ceMartSum N ω ^ 2 := by
    refine (Finset.measurable_sum (Finset.range N) fun k _ ↦ ?_).pow_const 2
    exact (measurable_ceMartInc k).mono (coinFiltration.le (k + 1)) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    ((∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) / 2) ^ 2)
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  dsimp only [ceMartSum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ abs_ceMartInc_le k ω)

private lemma measure_le_of_sq_ceMartSum_ge {S : Set (ℕ → Bool)} {N : ℕ} {c : ℝ} (hc : 0 < c)
    (hsub : S ⊆ {ω | c ^ 2 ≤ ceMartSum N ω ^ 2}) :
    coinSeqMeasure S ≤ ENNReal.ofReal (20 / c ^ 2) := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω ↦ sq_nonneg (ceMartSum N ω)) (integrable_ceMartSum_sq N) (c ^ 2)
  have h1 : c ^ 2 * coinSeqMeasure.real S ≤ 20 :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
      (hmarkov.trans (integral_ceMartSum_sq_le N))
  rw [← ofReal_measureReal (measure_ne_top coinSeqMeasure S)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (sq_pos_of_pos hc)).mpr h1)

private lemma ceMartSum_le_ceZ_sub {N : ℕ} (hN : 640 ≤ N) {ω : ℕ → Bool}
    (hω : ω ∈ ceGoodUntil (N - 1)) :
    ceMartSum N ω ≤ ceZ N ω - 21760 := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ ceMartInc k ω) hN
  have hlow0 : ∑ k ∈ Finset.range 640, ceMartInc k ω = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk640 : ¬ (640 ≤ k) := by rw [Finset.mem_range] at hk; omega
    simp only [ceMartInc, ite_eq_right hk640]
  have hstep_le : ∀ k ∈ Finset.Ico 640 N, ceMartInc k ω ≤ ceZ (k + 1) ω - ceZ k ω := by
    intro k hk
    have hk640 : 640 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkN : k ≤ N - 1 := by have := (Finset.mem_Ico.mp hk).2; omega
    have hωk : ω ∈ ceGoodUntil k := ceGoodUntil_mono hkN hω
    have hjk : (4 / 7 : ℝ) * (k : ℝ) ≤ ceS k ω ∧ 0 < ceX k ω :=
      hωk k (Finset.mem_Icc.mpr ⟨hk640, le_rfl⟩)
    have hmean := ceStepMean_ge hk640 hjk.2 hjk.1
    have hrpow := rpow_nine_twentieths_step hk640
    have hdrift : ceZ k ω ≤ ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepMean (ceStateAt 2000 k ω) :=
      calc ceZ k ω = (k : ℝ) ^ (9 / 20 : ℝ) * ceX k ω := rfl
        _ ≤ (((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * (1 - 7 / (16 * (k : ℝ)))) * ceX k ω :=
            mul_le_mul_of_nonneg_right hrpow hjk.2.le
        _ = ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ((1 - 7 / (16 * (k : ℝ))) * ceX k ω) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepMean (ceStateAt 2000 k ω) :=
            mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by positivity) _)
    have hsucc : ceX (k + 1) ω = (ceStepFn (ceStateAt 2000 k ω) (ω k)).1 := by
      dsimp only [ceX]
      rw [(ceStateAt_succ_and_inv 2000 k ω).1]
    have hinc_eq : ceMartInc k ω =
        ceZ (k + 1) ω - ((k + 1 : ℕ) : ℝ) ^ (9 / 20 : ℝ) * ceStepMean (ceStateAt 2000 k ω) := by
      simp only [ceMartInc, ite_eq_left hk640, Set.indicator_of_mem hωk, ceStepDiff, ceZ, hsucc]
      push_cast
      ring
    linarith
  calc ceMartSum N ω
      = ∑ k ∈ Finset.range 640, ceMartInc k ω + ∑ k ∈ Finset.Ico 640 N, ceMartInc k ω := hsplit.symm
    _ = ∑ k ∈ Finset.Ico 640 N, ceMartInc k ω := by rw [hlow0, zero_add]
    _ ≤ ∑ k ∈ Finset.Ico 640 N, (ceZ (k + 1) ω - ceZ k ω) := Finset.sum_le_sum hstep_le
    _ = ceZ N ω - ceZ 640 ω := Finset.sum_Ico_sub (fun k ↦ ceZ k ω) hN
    _ ≤ ceZ N ω - 21760 := by linarith [ceZ_640_ge ω]

/-- **Literal almost-sure counterexample demonstrating necessity of $\alpha + \beta < 2$ in Theorem
3.2** (`main.tex`, Section 3, Theorem 3.2, Equation (13),
`\label{hsna_th_rates}`): on $\Omega = \mathbb{N} \to \mathrm{Bool}$ in dimension $d = 1$ with
$\theta = 0$, constant unit feature $\Phi_{n+1} \equiv e_0$, i.i.d. $\mathrm{Bernoulli}(1/2)$
responses $Y_{n+1}$, initial iterate $\widehat{\theta}_0 = 2000 e_0$, and step-scale parameters
$\alpha = 0$, $\beta = 20$ ($\alpha + \beta = 20 > 2$), the almost-sure convergence rate
$\|\widehat{\theta}_n - \theta\|^2 = \mathcal{O}(\frac{\log n}{n})$ fails: there is positive
probability (strictly exceeding $4/5$) that $n^{9/20}|\widehat{\theta}_n - \theta|$ does not
converge to $0$. -/
theorem counterexample_th_rates_large_step_ae :
    ∃ (M : LogisticRegressionModel 1 (ℕ → Bool)) (θ₀ : EuclideanSpace ℝ (Fin 1)),
      M.θ = 0 ∧ M.d_Φ = 1 ∧ M.hessianG M.θ = (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ (∀ᵐ ω ∂M.μ, ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
        ‖thetaHat M 0 20 θ₀ n ω - M.θ‖ ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ))) := by
  refine ⟨oneDimBernoulliModel, (2000 : ℝ) • unitVec1, oneDimBernoulliModel_theta,
    oneDimBernoulliModel_d_Φ, oneDimBernoulliModel_hessianG, ?_⟩
  intro h_ae
  rw [oneDimBernoulliModel_mu, oneDimBernoulliModel_theta] at h_ae
  let B : ℕ → Set (ℕ → Bool) := fun N ↦
    {ω | ∃ k ∈ Finset.Icc 641 N, ω ∈ ceGoodUntil (k - 1) ∧ ceX k ω ≤ 0}
  have hB_mono : Monotone B := fun N₁ N₂ hN ω ⟨k, hk, hω⟩ ↦
    ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hN⟩, hω⟩
  have hB_le : ∀ N : ℕ, coinSeqMeasure (B N) ≤ ENNReal.ofReal (20 / 21760 ^ 2) := by
    intro N
    have hpt_sub : B N ⊆ {ω | (21760 : ℝ) ^ 2 ≤ ceMartSum N ω ^ 2} := by
      intro ω ⟨k, hk, hω_good, hk_le0⟩
      have hk641 : 641 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
      have hk_sum : ceMartSum k ω ≤ -21760 := by
        have hzk : ceZ k ω ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (Nat.cast_nonneg k) _) hk_le0
        linarith [ceMartSum_le_ceZ_sub (show 640 ≤ k by omega) hω_good]
      have htail0 : ∑ m ∈ Finset.Ico k N, ceMartInc m ω = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hkm : k ≤ m := (Finset.mem_Ico.mp hm).1
        have hm640 : 640 ≤ m := by omega
        have hnot : ω ∉ ceGoodUntil m := fun hmem ↦
          not_lt_of_ge hk_le0 (hmem k (Finset.mem_Icc.mpr ⟨by omega, hkm⟩)).2
        simp only [ceMartInc, ite_eq_left hm640, Set.indicator_of_notMem hnot]
      have hMN : ceMartSum N ω = ceMartSum k ω := by
        have hsp := Finset.sum_range_add_sum_Ico (fun m ↦ ceMartInc m ω) hkN
        dsimp only [ceMartSum]
        rw [← hsp, htail0, add_zero]
      change (21760 : ℝ) ^ 2 ≤ ceMartSum N ω ^ 2
      rw [hMN]
      calc (21760 : ℝ) ^ 2 ≤ (-ceMartSum k ω) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = ceMartSum k ω ^ 2 := neg_sq _
    exact measure_le_of_sq_ceMartSum_ge (by norm_num) hpt_sub
  have hB_union : coinSeqMeasure (⋃ N, B N) ≤ ENNReal.ofReal (20 / 21760 ^ 2) := by
    rw [hB_mono.measure_iUnion]
    exact iSup_le hB_le
  let A_bad : Set (ℕ → Bool) :=
    ⋃ m : ℕ, {ω | ceS (m + 640) ω < (4 / 7 : ℝ) * ((m + 640 : ℕ) : ℝ)}
  have hAbad_le : coinSeqMeasure A_bad ≤ ENNReal.ofReal (65 / 1024) := by
    have hterm : ∀ m : ℕ,
        coinSeqMeasure {ω | ceS (m + 640) ω < (4 / 7 : ℝ) * ((m + 640 : ℕ) : ℝ)} ≤
          (ENNReal.ofReal (64 / 65)) ^ (m + 640) := fun m ↦ by
      have h1 := measureReal_ceStateAt_lt_four_sevenths 2000 (m + 640)
      rw [← ofReal_measureReal (measure_ne_top coinSeqMeasure _)]
      calc ENNReal.ofReal
            (coinSeqMeasure.real {ω | ceS (m + 640) ω < (4 / 7 : ℝ) * ((m + 640 : ℕ) : ℝ)})
          ≤ ENNReal.ofReal ((64 / 65 : ℝ) ^ (m + 640)) := ENNReal.ofReal_le_ofReal h1
        _ = (ENNReal.ofReal (64 / 65)) ^ (m + 640) :=
            ENNReal.ofReal_pow (show (0 : ℝ) ≤ 64 / 65 by norm_num) (m + 640)
    have hsum_le :
        (∑' m : ℕ, (ENNReal.ofReal (64 / 65)) ^ (m + 640)) ≤ ENNReal.ofReal (65 / 1024) := by
      have hgeom :
          ∑' m : ℕ, (ENNReal.ofReal (64 / 65)) ^ (m + 640) =
            (ENNReal.ofReal (64 / 65)) ^ 640 * (1 - ENNReal.ofReal (64 / 65))⁻¹ := by
        simp only [pow_add, mul_comm _ ((ENNReal.ofReal (64 / 65)) ^ 640)]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have h640 : (ENNReal.ofReal (64 / 65)) ^ 640 ≤ (ENNReal.ofReal (1 / 2)) ^ 10 := by
        have h64 : (ENNReal.ofReal (64 / 65)) ^ 64 ≤ ENNReal.ofReal (1 / 2) := by
          rw [← ENNReal.ofReal_pow (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        calc (ENNReal.ofReal (64 / 65)) ^ 640
            = ((ENNReal.ofReal (64 / 65)) ^ 64) ^ 10 := by rw [← pow_mul]
          _ ≤ (ENNReal.ofReal (1 / 2)) ^ 10 := pow_le_pow_left' h64 10
      have h1sub : (1 - ENNReal.ofReal (64 / 65))⁻¹ = ENNReal.ofReal 65 := by
        have hsub : (1 : ℝ≥0∞) - ENNReal.ofReal (64 / 65) = ENNReal.ofReal (1 / 65) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
          norm_num
        rw [hsub, ← ENNReal.ofReal_inv_of_pos (by positivity)]
        norm_num
      rw [hgeom, h1sub]
      calc (ENNReal.ofReal (64 / 65)) ^ 640 * ENNReal.ofReal 65
          ≤ (ENNReal.ofReal (1 / 2)) ^ 10 * ENNReal.ofReal 65 := by gcongr
        _ = ENNReal.ofReal (65 / 1024) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            norm_num
    exact (measure_iUnion_le _).trans ((tsum_le_tsum hterm).trans hsum_le)
  let G : Set (ℕ → Bool) := ⋂ k : ℕ, ceGoodUntil k
  have hG_meas : MeasurableSet G :=
    MeasurableSet.iInter fun k ↦ coinFiltration.le k _ (measurableSet_ceGoodUntil k)
  have hGc_sub : Gᶜ ⊆ A_bad ∪ ⋃ N, B N := by
    intro ω hωG
    by_cases hA : ω ∈ A_bad
    · exact Or.inl hA
    · right
      have hS_ge : ∀ j : ℕ, 640 ≤ j → (4 / 7 : ℝ) * (j : ℝ) ≤ ceS j ω := by
        intro j hj
        by_contra hlt
        push Not at hlt
        refine hA (Set.mem_iUnion.mpr ⟨j - 640, ?_⟩)
        simpa [Nat.sub_add_cancel hj] using hlt
      have hex_le0 : ∃ j : ℕ, 640 ≤ j ∧ ceX j ω ≤ 0 := by
        by_contra hpos
        push Not at hpos
        refine hωG (Set.mem_iInter.mpr fun k j hj ↦ ?_)
        have hj640 := (Finset.mem_Icc.mp hj).1
        exact ⟨hS_ge j hj640, hpos j hj640⟩
      classical
      let k0 : ℕ := Nat.find hex_le0
      have hk0_spec : 640 ≤ k0 ∧ ceX k0 ω ≤ 0 := Nat.find_spec hex_le0
      have hk0_ne : k0 ≠ 640 := by
        intro heq
        have h640 := ceX_640_ge ω
        linarith [hk0_spec.2, heq ▸ h640]
      have hk0_ge641 : 641 ≤ k0 := by omega
      refine Set.mem_iUnion.mpr ⟨k0, k0, Finset.mem_Icc.mpr ⟨hk0_ge641, le_rfl⟩, ?_, hk0_spec.2⟩
      intro i hi
      have hi640 : 640 ≤ i := (Finset.mem_Icc.mp hi).1
      have hik0 : i < k0 := by have := (Finset.mem_Icc.mp hi).2; omega
      exact ⟨hS_ge i hi640, lt_of_not_ge fun hle0 ↦ Nat.find_min hex_le0 hik0 ⟨hi640, hle0⟩⟩
  have hGc_le : coinSeqMeasure Gᶜ < ENNReal.ofReal (1 / 5) := by
    calc coinSeqMeasure Gᶜ
        ≤ coinSeqMeasure (A_bad ∪ ⋃ N, B N) := measure_mono hGc_sub
      _ ≤ coinSeqMeasure A_bad + coinSeqMeasure (⋃ N, B N) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (65 / 1024) + ENNReal.ofReal (20 / 21760 ^ 2) :=
          add_le_add hAbad_le hB_union
      _ = ENNReal.ofReal (65 / 1024 + 20 / 21760 ^ 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal (1 / 5) :=
          ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hG_gt : ENNReal.ofReal (4 / 5) < coinSeqMeasure G := by
    have hsum := measure_add_measure_compl hG_meas (μ := coinSeqMeasure)
    rw [measure_univ] at hsum
    by_contra! hle
    have hlt_one : coinSeqMeasure G + coinSeqMeasure Gᶜ < 1 := by
      calc coinSeqMeasure G + coinSeqMeasure Gᶜ
          < ENNReal.ofReal (4 / 5) + ENNReal.ofReal (1 / 5) :=
            ENNReal.add_lt_add_of_le_of_lt (measure_ne_top coinSeqMeasure G) hle hGc_le
        _ = ENNReal.ofReal (4 / 5 + 1 / 5) :=
            (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
        _ = 1 := by norm_num
    rw [hsum] at hlt_one
    exact lt_irrefl (1 : ℝ≥0∞) hlt_one
  let goodSet : Set (ℕ → Bool) :=
    {ω | ∃ C : ℝ, 0 < C ∧ ∀ n ≥ 2,
      ‖thetaHat oneDimBernoulliModel 0 20 ((2000 : ℝ) • unitVec1) n ω‖ ^ 2 ≤
        C * (Real.log (n : ℝ) / (n : ℝ))}
  have hgood_compl : coinSeqMeasure goodSetᶜ = 0 := by
    simp only [sub_zero] at h_ae
    exact ae_iff.mp h_ae
  let U : ℕ → Set (ℕ → Bool) := fun m ↦ G ∩ {ω | ∀ n : ℕ, m + 640 ≤ n → |ceZ n ω| ≤ 1}
  have hU_mono : Monotone U := fun m₁ m₂ hm ω ⟨hG, htail⟩ ↦
    ⟨hG, fun n hn ↦ htail n (by omega)⟩
  have hG_sub_U : G ⊆ (⋃ m, U m) ∪ goodSetᶜ := by
    intro ω hG
    by_cases hω : ω ∈ goodSet
    · left
      obtain ⟨C, hC_pos, hC_bnd⟩ := hω
      let m : ℕ := Nat.ceil ((20 * C) ^ 20) + 1
      refine Set.mem_iUnion.mpr ⟨m, hG, fun n hn ↦ ?_⟩
      have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_gt : (20 * C) ^ 20 < (n : ℝ) := by
        have h1 : (20 * C) ^ 20 ≤ (Nat.ceil ((20 * C) ^ 20) : ℝ) := Nat.le_ceil _
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
        have h2 : (Nat.ceil ((20 * C) ^ 20) : ℝ) + 1 = (m : ℝ) := by dsimp only [m]; push_cast; ring
        linarith
      have hsqrt_bnd := hC_bnd n hn2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at hsqrt_bnd
      have hx_sq : ceX n ω ^ 2 ≤ C * (Real.log (n : ℝ) / (n : ℝ)) := by
        simpa [ceX, ceStateAt_def, Real.norm_eq_abs, sq_abs] using hsqrt_bnd
      have hlog_le : Real.log (n : ℝ) ≤ 20 * (n : ℝ) ^ (1 / 20 : ℝ) :=
        log_le_twenty_rpow hn_pos
      have hZ_sq : ceZ n ω ^ 2 ≤ (20 * C) / (n : ℝ) ^ (1 / 20 : ℝ) := by
        have hpow_split : (n : ℝ) ^ (9 / 10 : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) ≤
            20 / (n : ℝ) ^ (1 / 20 : ℝ) := by
          have hid : (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) / (n : ℝ) =
              1 / (n : ℝ) ^ (1 / 20 : ℝ) := by
            have hinv : ((n : ℝ))⁻¹ = (n : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (n : ℝ)).symm
            have hexp : (9 / 10 : ℝ) + (1 / 20 + -1) = -(1 / 20 : ℝ) := by norm_num
            rw [div_eq_mul_inv, mul_assoc, hinv, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
              hexp, Real.rpow_neg hn_pos.le, ← one_div]
          calc (n : ℝ) ^ (9 / 10 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))
              ≤ (n : ℝ) ^ (9 / 10 : ℝ) * ((20 * (n : ℝ) ^ (1 / 20 : ℝ)) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hn_pos.le)
                  (Real.rpow_nonneg hn_pos.le _)
            _ = 20 * ((n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 20 : ℝ) / (n : ℝ)) := by ring
            _ = 20 / (n : ℝ) ^ (1 / 20 : ℝ) := by rw [hid]; ring
        have hZ_eq : ceZ n ω ^ 2 = (n : ℝ) ^ (9 / 10 : ℝ) * ceX n ω ^ 2 := by
          dsimp only [ceZ]
          rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
          congr 2; norm_num
        calc ceZ n ω ^ 2
            = (n : ℝ) ^ (9 / 10 : ℝ) * ceX n ω ^ 2 := hZ_eq
          _ ≤ (n : ℝ) ^ (9 / 10 : ℝ) * (C * (Real.log (n : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hx_sq (Real.rpow_nonneg hn_pos.le _)
          _ = C * ((n : ℝ) ^ (9 / 10 : ℝ) * (Real.log (n : ℝ) / (n : ℝ))) := by ring
          _ ≤ C * (20 / (n : ℝ) ^ (1 / 20 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_split hC_pos.le
          _ = (20 * C) / (n : ℝ) ^ (1 / 20 : ℝ) := by ring
      have h20C_lt : 20 * C < (n : ℝ) ^ (1 / 20 : ℝ) := by
        have h1 : ((20 * C) ^ 20) ^ (1 / 20 : ℝ) < (n : ℝ) ^ (1 / 20 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) hn_gt (by norm_num)
        rw [← Real.rpow_natCast (20 * C) 20, ← Real.rpow_mul (by positivity)] at h1
        norm_num at h1
        exact h1
      have hZ_sq_le1 : ceZ n ω ^ 2 ≤ 1 :=
        hZ_sq.trans ((div_le_one (Real.rpow_pos_of_pos hn_pos _)).mpr h20C_lt.le)
      rw [← sq_abs] at hZ_sq_le1
      nlinarith [abs_nonneg (ceZ n ω)]
    · exact Or.inr hω
  have hU_le : ∀ m : ℕ, coinSeqMeasure (U m) ≤ ENNReal.ofReal (20 / 21759 ^ 2) := by
    intro m
    let N : ℕ := m + 640
    have hpt_sub : U m ⊆ {ω | (21759 : ℝ) ^ 2 ≤ ceMartSum N ω ^ 2} := by
      intro ω ⟨hG, htail⟩
      have hN640 : 640 ≤ N := by dsimp only [N]; omega
      have hmemE : ω ∈ ceGoodUntil (N - 1) := Set.mem_iInter.mp hG (N - 1)
      have hZ1 : |ceZ N ω| ≤ 1 := htail N le_rfl
      have hM : ceMartSum N ω ≤ -21759 := by
        have hle := ceMartSum_le_ceZ_sub hN640 hmemE
        linarith [(abs_le.mp hZ1).2]
      change (21759 : ℝ) ^ 2 ≤ ceMartSum N ω ^ 2
      calc (21759 : ℝ) ^ 2 ≤ (-ceMartSum N ω) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) (by linarith) 2
        _ = ceMartSum N ω ^ 2 := neg_sq _
    exact measure_le_of_sq_ceMartSum_ge (by norm_num) hpt_sub
  have hG_le : coinSeqMeasure G ≤ ENNReal.ofReal (20 / 21759 ^ 2) :=
    calc coinSeqMeasure G
        ≤ coinSeqMeasure ((⋃ m, U m) ∪ goodSetᶜ) := measure_mono hG_sub_U
      _ ≤ coinSeqMeasure (⋃ m, U m) + coinSeqMeasure goodSetᶜ := measure_union_le _ _
      _ = coinSeqMeasure (⋃ m, U m) := by rw [hgood_compl, add_zero]
      _ = ⨆ m, coinSeqMeasure (U m) := hU_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (20 / 21759 ^ 2) := iSup_le hU_le
  have hcontra : ENNReal.ofReal (4 / 5) < ENNReal.ofReal (20 / 21759 ^ 2) :=
    lt_of_lt_of_le hG_gt hG_le
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hcontra
  norm_num at hcontra

end LargeStepAECounterexample

end Papers.arxiv_2512_01790

end
