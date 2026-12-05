module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janis Keck, "Frequentist Asymptotics of
   Variational Laplace", arXiv:2507.17697, https://arxiv.org/abs/2507.17697. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2507_17697.AuxFoundations
public import Papers.arxiv_2507_17697.LinearModelUpdates

import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Sample Laws of Large Numbers and Consistency in the Linear Model

This module formalizes the sample-moment laws of large numbers, Lambert $W$ linear-argument
asymptotics, $O_P(1)$ bounds, and Proposition 3 (`prop3`) consistency of Variational Laplace
fixed points in the two-parameter linear Gaussian model with unknown log-variance from Janis Keck,
*Frequentist Asymptotics of Variational Laplace* (`arXiv:2507.17697`):

1. **Sample laws of large numbers and Lambert $W$ linear-argument asymptotics**: convergence in
   probability of the sample mean and sample second moment under
   $\mathcal{N}(a \theta_0, e^{\lambda_0})$, together with the deterministic limit
   $W_0(n (s_\lambda^2 / 2) c e^{n (s_\lambda^2 / 2) - m_\lambda}) -
   (n (s_\lambda^2 / 2) - m_\lambda) \to \ln c$ for $c > 0$.
2. **Consistency of fixed points (`prop3`)**: boundedness in probability
   $\mu_\lambda^{(n)} = O_P(1)$ without prior constraints on $\mu_\lambda^{(n)}$, followed by full
   4-tuple consistency $(\mu_\theta^{(n)}, \sigma_\theta^{(n)}, \mu_\lambda^{(n)},
   \sigma_\lambda^{(n)}) \xrightarrow{\mathbb{P}} (\theta_0, 0, \lambda_0, 0)$.

## Main declarations

* `Papers.arxiv_2507_17697.tendsto_lambertW_linear_arg`,
  `Papers.arxiv_2507_17697.linear_sampleMean_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_sampleSqMean_isLittleOP`: Lambert $W$ shifted asymptotic limit
  and Gaussian sample-moment laws of large numbers.
* `Papers.arxiv_2507_17697.linear_vl_muTheta_isBigOP`,
  `Papers.arxiv_2507_17697.linear_vl_muLambda_isBigOP`,
  `Papers.arxiv_2507_17697.linear_vl_muTheta_consistent`,
  `Papers.arxiv_2507_17697.linear_vl_sigmaTheta_consistent`,
  `Papers.arxiv_2507_17697.linear_vl_residualSqMean_isLittleOP`,
  `Papers.arxiv_2507_17697.linear_vl_muLambda_consistent`,
  `Papers.arxiv_2507_17697.linear_vl_sigmaLambda_consistent`,
  `Papers.arxiv_2507_17697.prop3_linear_vl_consistent`: boundedness in probability and full
  consistency of Variational Laplace fixed points.

## Source correspondence

From `thesis.tex` (`arXiv:2507.17697`):

* `\label{prop3}`, `\label{expr}` (L931–933, L1579–1740): `tendsto_lambertW_linear_arg`,
  `linear_vl_muTheta_isBigOP`, `linear_vl_muLambda_isBigOP`, `linear_vl_muTheta_consistent`,
  `linear_vl_sigmaTheta_consistent`, `linear_vl_muLambda_consistent`,
  `linear_vl_sigmaLambda_consistent`, `prop3_linear_vl_consistent`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_17697

/-! ### 1. Lambert $W$ Linear-Argument Limit and Sample-Moment Laws of Large Numbers -/

section LambertWAndMoments

/-- Deterministic Lambert $W$ shifted limit underlying `\label{mulambdaderivation}` and
`\label{limit}` (L1635–1647, L1705–1736): for any $c > 0$ and $s_\lambda > 0$,
$W_0(n (s_\lambda^2 / 2) c e^{n (s_\lambda^2 / 2) - m_\lambda}) -
(n (s_\lambda^2 / 2) - m_\lambda) \to \ln c$ as $n \to \infty$. -/
theorem tendsto_lambertW_linear_arg {c : ℝ} (hc : 0 < c) {s_lam : ℝ} (hs_lam : 0 < s_lam)
    (m_lam : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        Real.lambertW
          ((n : ℝ) * (s_lam ^ 2 / 2) * c * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
          ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam))
      atTop (𝓝 (Real.log c)) := by
  set α : ℝ := s_lam ^ 2 / 2
  have hα : 0 < α := by positivity
  let v : ℕ → ℝ := fun n ↦ (n : ℝ) * α
  let u : ℕ → ℝ := fun n ↦ v n - m_lam
  let x : ℕ → ℝ := fun n ↦ v n * c * Real.exp (u n)
  have hv_top : Tendsto v atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hα
  have hu_top : Tendsto u atTop atTop :=
    hv_top.atTop_add tendsto_const_nhds
  have hx_top : Tendsto x atTop atTop :=
    (hv_top.atTop_mul_const hc).atTop_mul_atTop₀ (Real.tendsto_exp_atTop.comp hu_top)
  have hW : Tendsto (fun n ↦ Real.lambertW (x n) - (Real.log (x n) - Real.log (Real.log (x n))))
      atTop (𝓝 0) :=
    Real.tendsto_lambertW_sub_log_add_log_log_atTop.comp hx_top
  have hm_div : Tendsto (fun n ↦ m_lam / v n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hv_top
  have hlog_div : Tendsto (fun n ↦ Real.log (v n * c) / v n) atTop (𝓝 0) := by
    have hvc_top : Tendsto (fun n ↦ v n * c) atTop atTop := hv_top.atTop_mul_const hc
    have h1 : Tendsto (fun n ↦ Real.log (v n * c) / (v n * c)) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hvc_top
    have h2 : Tendsto (fun n ↦ c * (Real.log (v n * c) / (v n * c))) atTop (𝓝 0) := by
      simpa using h1.const_mul c
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < v n := mul_pos (Nat.cast_pos.mpr (by omega)) hα
    field_simp [hc.ne', hn_pos.ne']
  have hden : Tendsto (fun n ↦ 1 - m_lam / v n + Real.log (v n * c) / v n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hm_div).add hlog_div
  have hquot : Tendsto (fun n ↦ c / (1 - m_lam / v n + Real.log (v n * c) / v n))
      atTop (𝓝 c) := by
    have hmul := (tendsto_const_nhds (x := c)).mul (hden.inv₀ one_ne_zero)
    simpa only [inv_one, mul_one, div_eq_mul_inv] using hmul
  have hlog_quot : Tendsto
      (fun n ↦ Real.log (c / (1 - m_lam / v n + Real.log (v n * c) / v n)))
      atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hquot
  have hsum : Tendsto
      (fun n ↦ (Real.lambertW (x n) - (Real.log (x n) - Real.log (Real.log (x n)))) +
        Real.log (c / (1 - m_lam / v n + Real.log (v n * c) / v n)))
      atTop (𝓝 (Real.log c)) := by
    simpa using hW.add hlog_quot
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hx_top.eventually_gt_atTop 1,
    hden.eventually (lt_mem_nhds zero_lt_one)] with n hn hx1 hden_pos
  have hv_pos : 0 < v n := mul_pos (Nat.cast_pos.mpr (by omega)) hα
  have hvc_pos : 0 < v n * c := mul_pos hv_pos hc
  have hlogx_pos : 0 < Real.log (x n) := Real.log_pos hx1
  have hlogx_eq : Real.log (x n) = Real.log (v n * c) + u n := by
    dsimp only [x]
    rw [Real.log_mul hvc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hden_pos' : 0 < 1 - m_lam / v n + Real.log (v n * c) / v n := hden_pos
  have hfrac_eq : c / (1 - m_lam / v n + Real.log (v n * c) / v n) =
      (v n * c) / Real.log (x n) := by
    have hmul : v n * (1 - m_lam / v n + Real.log (v n * c) / v n) = Real.log (x n) := by
      rw [hlogx_eq]; dsimp only [u]; field_simp [hv_pos.ne']; ring
    rw [div_eq_div_iff hden_pos'.ne' hlogx_pos.ne', ← hmul]
    ring
  rw [hfrac_eq, Real.log_div hvc_pos.ne' hlogx_pos.ne', hlogx_eq]
  dsimp only [x, u, v, α]
  ring

private lemma isLittleOP_sampleMean_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ_int : Integrable (Z 0) P)
    (hZ_indep : iIndepFun Z P) (hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P) :
    IsLittleOP P (fun n ω ↦ (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ) - ∫ ω', Z 0 ω' ∂P) := by
  have hmeas_i (i : ℕ) : AEStronglyMeasurable (Z i) P :=
    (hZ_ident i).aestronglyMeasurable_iff.mpr hZ_int.aestronglyMeasurable
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, Z i ω) / (n : ℝ)) P := by
    have hsum : AEStronglyMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) P :=
      Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun i _ ↦ hmeas_i i
    exact (hsum.const_smul (n : ℝ)⁻¹).congr
      (Eventually.of_forall fun ω ↦ by simp [div_eq_inv_mul])
  have hae := ProbabilityTheory.strong_law_ae Z hZ_int
    (fun i j hij ↦ hZ_indep.indepFun hij) hZ_ident
  refine isLittleOP_sub_const_of_ae_tendsto hmeas ?_
  filter_upwards [hae] with ω hω
  exact hω.congr fun n ↦ by simp [div_eq_inv_mul]

section SampleMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}

/-- Sample-mean law of large numbers in probability (L1609): for i.i.d.
$y_i \sim \mathcal{N}(a \theta_0, e^{\lambda_0})$,
$(\sum_{i < n} y_i) / n - a \theta_0 = o_P(1)$. -/
theorem linear_sampleMean_isLittleOP (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P) :
    IsLittleOP P (fun n ω ↦ (∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * θ₀) := by
  have hint : Integrable (y 0) P :=
    ((hlaw 0).memLp (memLp_id_gaussianReal 2)).integrable one_le_two
  have hmean : ∫ ω', y 0 ω' ∂P = a * θ₀ := by
    rw [(hlaw 0).integral_eq]; exact integral_id_gaussianReal
  simpa only [hmean] using
    isLittleOP_sampleMean_iid hint hindep fun i ↦ (hlaw i).identDistrib (hlaw 0)

/-- Sample-second-moment law of large numbers in probability (L1624, L1685): for i.i.d.
$y_i \sim \mathcal{N}(a \theta_0, e^{\lambda_0})$,
$(\sum_{i < n} y_i^2) / n - ((a \theta_0)^2 + e^{\lambda_0}) = o_P(1)$. -/
theorem linear_sampleSqMean_isLittleOP (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P) :
    IsLittleOP P (fun n ω ↦
      (∑ i ∈ Finset.range n, (y i ω) ^ 2) / (n : ℝ) - ((a * θ₀) ^ 2 + Real.exp lam₀)) := by
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (y i ω) ^ 2
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := (continuous_pow 2).measurable
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ x ↦ x ^ 2) (fun _ ↦ hsq_meas)
  have hZ_ident (i : ℕ) : IdentDistrib (Z i) (Z 0) P P :=
    ((hlaw i).identDistrib (hlaw 0)).comp hsq_meas
  have hZ_int : Integrable (Z 0) P :=
    ((hlaw 0).memLp (memLp_id_gaussianReal 2)).integrable_sq
  have hmean : ∫ ω', Z 0 ω' ∂P = (a * θ₀) ^ 2 + Real.exp lam₀ := by
    have hmap : ∫ ω', (y 0 ω') ^ 2 ∂P =
        ∫ x, x ^ 2 ∂gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal :=
      (integral_map (hlaw 0).aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm.trans (by rw [(hlaw 0).map_eq])
    rw [show ∫ ω', Z 0 ω' ∂P = ∫ ω', (y 0 ω') ^ 2 ∂P from rfl, hmap,
      TauCeti.Probability.integral_sq_gaussianReal,
      Real.coe_toNNReal _ (Real.exp_pos lam₀).le, add_comm]
  simpa only [Z, hmean] using isLittleOP_sampleMean_iid hZ_int hZ_indep hZ_ident

end SampleMoments

end LambertWAndMoments

/-! ### 2. Boundedness in Probability and Proposition 3 (`prop3`, L931–933, L1579–1740) -/

section ConsistencyProp3

/-- Eta-expanded restatement of `IsLinearVLFixedPoint` for dot-notation projection lemmas. -/
theorem isLinearVLFixedPoint_eta {a m_θ s_θ m_lam s_lam : ℝ} {n : ℕ} {y : ℕ → ℝ}
    {x : ℝ × ℝ × ℝ × ℝ} (hx : IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y x) :
    IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n y (x.1, x.2.1, x.2.2.1, x.2.2.2) :=
  hx

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a m_θ s_θ m_lam s_lam θ₀ lam₀ : ℝ} {y : ℕ → Ω → ℝ}
  {fp : ℕ → Ω → ℝ × ℝ × ℝ × ℝ}

/-- Unconditional $O_P(1)$ bound on $\mu_\theta^{(n)}$ (Eq. L1665–1672): using only positivity of
$\sigma_\lambda^{(n)}$ and $\exp(\mu_\lambda^{(n)})$, $\mu_\theta^{(n)} = O_P(1)$. -/
theorem linear_vl_muTheta_isBigOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsBigOP P (fun n ω ↦ (fp n ω).1) := by
  have hybar := linear_sampleMean_isLittleOP hindep hlaw
  rw [isBigOP_iff]
  intro ε hε
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨(|a * θ₀| + |a|) / |a| + |m_θ|, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (hybar |a| ha_pos).eventually (gt_mem_nhds hε)] with n hn1 hn_ev
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn_ev
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra! hlt
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn1 ω)
  have hle := hfp'.abs_muTheta_le ha hs_θ hs_lam.ne' hn1
  set ybar : ℝ := (∑ i ∈ Finset.range n, y i ω) / (n : ℝ)
  have hy_le : |ybar| ≤ |a * θ₀| + |a| := by
    have htri := abs_add_le (ybar - a * θ₀) (a * θ₀)
    rw [sub_add_cancel] at htri
    linarith
  have hdiv_le : |ybar / a| ≤ (|a * θ₀| + |a|) / |a| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right hy_le ha_pos.le
  linarith

/-- Algebraic centering identity for the sample residual second moment around $a \mu_\theta$. -/
theorem residualSqMean_sub_identity (a θ₀ lam₀ μ_θ : ℝ) (n : ℕ) (hn : 1 ≤ n) (y : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2) / (n : ℝ) -
      (Real.exp lam₀ + (a * (θ₀ - μ_θ)) ^ 2) =
    ((∑ i ∈ Finset.range n, (y i) ^ 2) / (n : ℝ) - ((a * θ₀) ^ 2 + Real.exp lam₀)) -
      2 * a * μ_θ * ((∑ i ∈ Finset.range n, y i) / (n : ℝ) - a * θ₀) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ i ∈ Finset.range n, (y i - a * μ_θ) ^ 2 =
      (∑ i ∈ Finset.range n, (y i) ^ 2) - 2 * a * μ_θ * (∑ i ∈ Finset.range n, y i) +
        (n : ℝ) * (a * μ_θ) ^ 2 := by
    have hexp (i : ℕ) : (y i - a * μ_θ) ^ 2 =
        (y i) ^ 2 - 2 * a * μ_θ * y i + (a * μ_θ) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum]
  field_simp [hn_pos.ne']
  ring

/-- Step 1 of Proposition 3 (Eqs. `\label{bounds}`, L1661–1738):
$\mu_\lambda^{(n)} = O_P(1)$ unconditionally at any fixed point sequence of $F_n$. -/
theorem linear_vl_muLambda_isBigOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsBigOP P (fun n ω ↦ (fp n ω).2.2.1) := by
  let μ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).1
  let σ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.1
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  let A_n : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) + a ^ 2 * σ_θ n ω
  let r_n : ℕ → Ω → ℝ := fun n ω ↦ (a * (θ₀ - μ_θ n ω)) ^ 2 + a ^ 2 * σ_θ n ω
  have hμ_big : IsBigOP P μ_θ := linear_vl_muTheta_isBigOP ha hs_θ hs_lam hindep hlaw hfp
  have hybar := linear_sampleMean_isLittleOP hindep hlaw
  have hy2bar := linear_sampleSqMean_isLittleOP hindep hlaw
  have he_op : IsLittleOP P (fun n ω ↦ A_n n ω - (Real.exp lam₀ + r_n n ω)) := by
    have hprod : IsLittleOP P (fun n ω ↦
        (2 * a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * θ₀)) * μ_θ n ω) :=
      (hybar.const_mul (2 * a)).mul_isBigOP hμ_big
    refine (hy2bar.sub hprod).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    funext ω
    have hid := residualSqMean_sub_identity a θ₀ lam₀ (μ_θ n ω) n hn (fun i ↦ y i ω)
    dsimp only [A_n, r_n]
    linarith
  have hr_big : IsBigOP P r_n := by
    have hdiff_big : IsBigOP P (fun n ω ↦ θ₀ - μ_θ n ω) := by
      have hc_big : IsBigOP P (fun _ _ ↦ θ₀) :=
        isBigOP_of_isLittleOP_sub_const (c := θ₀) (by
          simpa using isLittleOP_const (P := P) (a := fun _ : ℕ ↦ (0 : ℝ)) tendsto_const_nhds)
      have hneg_big : IsBigOP P (fun n ω ↦ -μ_θ n ω) :=
        isBigOP_of_norm_le hμ_big (Eventually.of_forall fun _ _ ↦ (norm_neg _).le)
      simpa only [sub_eq_add_neg] using hc_big.add hneg_big
    intro ε hε
    obtain ⟨K, hK_pos, hevK⟩ := hdiff_big ε hε
    refine ⟨a ^ 2 * K ^ 2 + a ^ 2 * s_θ ^ 2 + 1, by positivity, ?_⟩
    filter_upwards [hevK, eventually_ge_atTop 1] with n hnK hn1
    refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hnK
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hle
    rw [Real.norm_eq_abs] at hle
    have hsq1 : (a * (θ₀ - μ_θ n ω)) ^ 2 ≤ a ^ 2 * K ^ 2 := by
      have h1 : |θ₀ - μ_θ n ω| ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs] at h1
      nlinarith [sq_nonneg a]
    have hfp' := isLinearVLFixedPoint_eta (hfp n hn1 ω)
    have hσ_pos : 0 < σ_θ n ω := hfp'.sigmaTheta_pos hs_θ.ne'
    have hσ_le : σ_θ n ω ≤ s_θ ^ 2 := hfp'.sigmaTheta_le
    have hr_nn : 0 ≤ r_n n ω := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg a) hσ_pos.le)
    have hr_ub : ‖r_n n ω‖ ≤ a ^ 2 * K ^ 2 + a ^ 2 * s_θ ^ 2 := by
      rw [Real.norm_of_nonneg hr_nn]
      dsimp [r_n]
      nlinarith [sq_nonneg a]
    linarith
  intro ε hε
  obtain ⟨R, hR_pos, hevR⟩ := hr_big (ε / 2) (half_pos hε)
  set m_lo : ℝ := Real.exp lam₀ / 2
  set M_hi : ℝ := Real.exp lam₀ + R + Real.exp lam₀ / 2
  have hm_pos : 0 < m_lo := by dsimp [m_lo]; positivity
  have hM_pos : 0 < M_hi := by dsimp [M_hi]; positivity
  have heve := (he_op m_lo hm_pos).eventually (gt_mem_nhds (half_pos hε))
  let W_seq (c : ℝ) (n : ℕ) : ℝ :=
    Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2) * c * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  have hW_lo := (tendsto_lambertW_linear_arg hm_pos hs_lam m_lam).eventually
    (Metric.ball_mem_nhds (Real.log m_lo) zero_lt_one)
  have hW_hi := (tendsto_lambertW_linear_arg hM_pos hs_lam m_lam).eventually
    (Metric.ball_mem_nhds (Real.log M_hi) zero_lt_one)
  set B_lim : ℝ := max |Real.log m_lo| |Real.log M_hi| + 1
  have hB_pos : 0 < B_lim := by
    have : 0 ≤ max |Real.log m_lo| |Real.log M_hi| := le_trans (abs_nonneg _) (le_max_left _ _)
    dsimp [B_lim]; linarith
  refine ⟨B_lim, hB_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hevR, heve, hW_lo, hW_hi] with n hn1 hnR hne hnlo hnhi
  have hsub : {ω : Ω | B_lim < ‖μ_lam n ω‖} ⊆
      {ω | R < ‖r_n n ω‖} ∪ {ω | m_lo ≤ ‖A_n n ω - (Real.exp lam₀ + r_n n ω)‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hgood
    obtain ⟨hR_le, he_lt⟩ := hgood
    have hfp' := isLinearVLFixedPoint_eta (hfp n hn1 ω)
    have hσ_pos : 0 < σ_θ n ω := hfp'.sigmaTheta_pos hs_θ.ne'
    have hr_nn : 0 ≤ r_n n ω := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg a) hσ_pos.le)
    rw [Real.norm_of_nonneg hr_nn] at hR_le
    rw [Real.norm_eq_abs] at he_lt
    have hA_lo : m_lo ≤ A_n n ω := by
      have := (abs_lt.mp he_lt).1
      dsimp [m_lo] at this ⊢
      linarith
    have hA_hi : A_n n ω ≤ M_hi := by
      have := (abs_lt.mp he_lt).2
      dsimp [m_lo, M_hi] at this ⊢
      linarith
    set k_n : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
    have hk_nn : 0 ≤ k_n := by dsimp [k_n]; positivity
    have hneg_e : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1 : ℝ)]
    have hμ_eq : μ_lam n ω = Real.lambertW (k_n * A_n n ω) -
        ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by
      have h3 : μ_lam n ω = linearUpdateMuLambda a m_lam s_lam n (fun i ↦ y i ω)
          (μ_θ n ω) (σ_θ n ω) := ((isLinearVLFixedPoint_iff ..).mp hfp').2.2.1
      rw [h3, linearUpdateMuLambda_def]
      dsimp [A_n, k_n]
      congr 2; ring
    have hmono_lo : W_seq m_lo n ≤ μ_lam n ω := by
      rw [hμ_eq]
      dsimp [W_seq]
      rw [show (n : ℝ) * (s_lam ^ 2 / 2) * m_lo *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * m_lo by dsimp [k_n]; ring]
      linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn hm_pos.le))
        (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hA_lo)))
        (mul_le_mul_of_nonneg_left hA_lo hk_nn)]
    have hmono_hi : μ_lam n ω ≤ W_seq M_hi n := by
      rw [hμ_eq]
      dsimp [W_seq]
      rw [show (n : ℝ) * (s_lam ^ 2 / 2) * M_hi *
        Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * M_hi by dsimp [k_n]; ring]
      linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hA_lo)))
        (hneg_e.trans (mul_nonneg hk_nn hM_pos.le)) (mul_le_mul_of_nonneg_left hA_hi hk_nn)]
    rw [Real.dist_eq] at hnlo hnhi
    have hlo_bd : -B_lim ≤ W_seq m_lo n := by
      have h1 : Real.log m_lo - 1 < W_seq m_lo n := by
        dsimp [W_seq]; linarith [(abs_lt.mp hnlo).1]
      have h2 : -|Real.log m_lo| ≤ Real.log m_lo := neg_abs_le _
      have h3 : |Real.log m_lo| ≤ max |Real.log m_lo| |Real.log M_hi| := le_max_left _ _
      dsimp [B_lim]; linarith
    have hhi_bd : W_seq M_hi n ≤ B_lim := by
      have h1 : W_seq M_hi n < Real.log M_hi + 1 := by
        dsimp [W_seq]; linarith [(abs_lt.mp hnhi).2]
      have h2 : Real.log M_hi ≤ |Real.log M_hi| := le_abs_self _
      have h3 : |Real.log M_hi| ≤ max |Real.log m_lo| |Real.log M_hi| := le_max_right _ _
      dsimp [B_lim]; linarith
    have habs_le : ‖μ_lam n ω‖ ≤ B_lim := by
      rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

/-- Exponential preservation of boundedness in probability: $X_n = O_P(1) \implies
e^{X_n} = O_P(1)$. -/
theorem isBigOP_exp_of_isBigOP {X : ℕ → Ω → ℝ} (hX : IsBigOP P X) :
    IsBigOP P (fun n ω ↦ Real.exp (X n ω)) := by
  intro ε hε
  obtain ⟨M, _, hev⟩ := hX ε hε
  refine ⟨Real.exp M, Real.exp_pos M, hev.mono fun n hn ↦ ?_⟩
  refine (measureReal_mono fun ω hω ↦ ?_).trans_lt hn
  simp only [Set.mem_ofPred_eq, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs] at hω ⊢
  exact lt_of_lt_of_le (Real.exp_lt_exp.mp hω) (le_abs_self _)

/-- Dividing an $O_P(1)$ sequence by $n$ yields an $o_P(1)$ sequence. -/
theorem isLittleOP_div_nat_of_isBigOP {X : ℕ → Ω → ℝ} (hX : IsBigOP P X) :
    IsLittleOP P (fun n ω ↦ X n ω / (n : ℝ)) := by
  have hinv : IsLittleOP P (fun (n : ℕ) (_ : Ω) ↦ (n : ℝ)⁻¹) :=
    isLittleOP_const (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  exact (hinv.mul_isBigOP hX).congr' (Eventually.of_forall fun n ↦ by funext ω; ring)

/-- Consistency of $\mu_\theta^{(n)}$ (`\label{muthetaderivation}`, L1598–1609):
$\mu_\theta^{(n)} - \theta_0 = o_P(1)$. -/
theorem linear_vl_muTheta_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (fp n ω).1 - θ₀) := by
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  let σ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.2
  let Z_nn : ℕ → Ω → ℝ := fun n ω ↦ max 0 (σ_lam n ω / 2)
  have hexp_div : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) / (n : ℝ)) :=
    isLittleOP_div_nat_of_isBigOP
      (isBigOP_exp_of_isBigOP (linear_vl_muLambda_isBigOP ha hs_θ hs_lam hindep hlaw hfp))
  have hterm2 : IsLittleOP P (fun n ω ↦
      (Real.exp (μ_lam n ω) * m_θ / ((n : ℝ) * s_θ ^ 2)) /
        (a ^ 2 * (1 + Z_nn n ω) + Real.exp (μ_lam n ω) / ((n : ℝ) * s_θ ^ 2))) := by
    have hnum : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) * m_θ / ((n : ℝ) * s_θ ^ 2)) := by
      refine (hexp_div.const_mul (m_θ / s_θ ^ 2)).congr' (Eventually.of_forall fun n ↦ ?_)
      funext ω; ring
    exact isLittleOP_div_add_nonneg (sq_pos_of_ne_zero ha) zero_lt_one hnum
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_max_left _ _)
  have hfrac1 : IsLittleOP P (fun n ω ↦
      (Real.exp (μ_lam n ω) / (n : ℝ)) /
        ((s_θ ^ 2 * a ^ 2) * (1 + Z_nn n ω) + 0)) :=
    isLittleOP_div_add_nonneg (by positivity : 0 < s_θ ^ 2 * a ^ 2) zero_lt_one hexp_div
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_max_left _ _)
  have hden1 : IsLittleOP P (fun n ω ↦
      a * (1 + (Real.exp (μ_lam n ω) / (n : ℝ)) / ((s_θ ^ 2 * a ^ 2) * (1 + Z_nn n ω))) - a) := by
    refine (hfrac1.const_mul a).congr' (Eventually.of_forall fun n ↦ ?_)
    funext ω; simp only [add_zero]; ring
  have hybar := linear_sampleMean_isLittleOP hindep hlaw
  have hterm1 : IsLittleOP P (fun n ω ↦
      ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ)) /
        (a * (1 + (Real.exp (μ_lam n ω) / (n : ℝ)) / ((s_θ ^ 2 * a ^ 2) * (1 + Z_nn n ω)))) -
        θ₀) := by
    have hq := isLittleOP_div_sub_div ha hybar hden1
    rwa [mul_div_cancel_left₀ θ₀ ha] at hq
  refine (hterm1.add hterm2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have h1 : (fp n ω).1 = linearUpdateMuTheta a m_θ s_θ n (fun i ↦ y i ω) (μ_lam n ω) (σ_lam n ω) :=
    ((isLinearVLFixedPoint_iff ..).mp hfp').1
  have hσ_pos : 0 < σ_lam n ω := hfp'.sigmaLambda_pos hs_lam.ne'
  have hZ_eq : Z_nn n ω = σ_lam n ω / 2 := max_eq_right (by positivity)
  rw [hZ_eq, h1, linearUpdateMuTheta_def]
  have h1p : 0 < 1 + σ_lam n ω / 2 := by positivity
  have hden_pos : 0 < a ^ 2 * (1 + σ_lam n ω / 2) +
      Real.exp (μ_lam n ω) / ((n : ℝ) * s_θ ^ 2) := by positivity
  have hden2_ne : 1 + Real.exp (μ_lam n ω) / (n : ℝ) /
      (s_θ ^ 2 * a ^ 2 * (1 + σ_lam n ω / 2)) ≠ 0 := by
    have : 0 ≤ Real.exp (μ_lam n ω) / (n : ℝ) / (s_θ ^ 2 * a ^ 2 * (1 + σ_lam n ω / 2)) := by
      positivity
    linarith
  field_simp [ha, hs_θ.ne', hn_pos.ne', h1p.ne', hden_pos.ne', hden2_ne]
  ring

/-- Consistency of $\sigma_\theta^{(n)}$ (Eq. L1614): $\sigma_\theta^{(n)} = o_P(1)$. -/
theorem linear_vl_sigmaTheta_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (fp n ω).2.1) := by
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  have hexp_div : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) * s_θ ^ 2 / (n : ℝ)) := by
    have h1 := isLittleOP_div_nat_of_isBigOP
      (isBigOP_exp_of_isBigOP (linear_vl_muLambda_isBigOP ha hs_θ hs_lam hindep hlaw hfp))
    exact (h1.const_mul (s_θ ^ 2)).congr' (Eventually.of_forall fun n ↦ by funext ω; ring)
  have hfrac : IsLittleOP P (fun n ω ↦
      (Real.exp (μ_lam n ω) * s_θ ^ 2 / (n : ℝ)) /
        ((a ^ 2 * s_θ ^ 2) * (1 + 0) + Real.exp (μ_lam n ω) / (n : ℝ))) :=
    isLittleOP_div_add_nonneg (by positivity : 0 < a ^ 2 * s_θ ^ 2) zero_lt_one hexp_div
      (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
  refine hfrac.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have h2 : (fp n ω).2.1 = linearUpdateSigmaTheta a s_θ n (μ_lam n ω) :=
    ((isLinearVLFixedPoint_iff ..).mp hfp').2.1
  rw [h2, linearUpdateSigmaTheta_def]
  have hden1 : 0 < a ^ 2 * s_θ ^ 2 + Real.exp (μ_lam n ω) / (n : ℝ) := by positivity
  have hden2 : 0 < a ^ 2 * (n : ℝ) * s_θ ^ 2 + Real.exp (μ_lam n ω) := by positivity
  simp only [add_zero, mul_one]
  field_simp [hn_pos.ne', hden1.ne', hden2.ne']

/-- Residual second-moment convergence in probability (Eq. L1624):
$(\sum_{i < n} (y_i - a \mu_\theta^{(n)})^2) / n - e^{\lambda_0} = o_P(1)$. -/
theorem linear_vl_residualSqMean_isLittleOP (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦
      (∑ i ∈ Finset.range n, (y i ω - a * (fp n ω).1) ^ 2) / (n : ℝ) - Real.exp lam₀) := by
  let μ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).1
  have hμ_cons : IsLittleOP P (fun n ω ↦ μ_θ n ω - θ₀) :=
    linear_vl_muTheta_consistent ha hs_θ hs_lam hindep hlaw hfp
  have hμ_big : IsBigOP P μ_θ := isBigOP_of_isLittleOP_sub_const (E := ℝ) hμ_cons
  have hybar := linear_sampleMean_isLittleOP hindep hlaw
  have hy2bar := linear_sampleSqMean_isLittleOP hindep hlaw
  have hsq : IsLittleOP P (fun n ω ↦ (a * (θ₀ - μ_θ n ω)) ^ 2) := by
    have hlin : IsLittleOP P (fun n ω ↦ a * (θ₀ - μ_θ n ω) - 0) := by
      refine (hμ_cons.neg.const_mul a).congr' (Eventually.of_forall fun _ ↦ ?_)
      funext ω; ring
    simpa using isLittleOP_sub_of_continuousAt (E := ℝ) (F := ℝ) ((continuous_pow 2).continuousAt)
      hlin
  have hprod : IsLittleOP P (fun n ω ↦
      (2 * a * ((∑ i ∈ Finset.range n, y i ω) / (n : ℝ) - a * θ₀)) * μ_θ n ω) :=
    (hybar.const_mul (2 * a)).mul_isBigOP hμ_big
  refine ((hy2bar.sub hprod).add hsq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hid := residualSqMean_sub_identity a θ₀ lam₀ (μ_θ n ω) n hn (fun i ↦ y i ω)
  dsimp [μ_θ] at hid ⊢
  linarith

/-- Consistency of $\mu_\lambda^{(n)}$ (`\label{mulambdaderivation}`, L1635–1647):
$\mu_\lambda^{(n)} - \lambda_0 = o_P(1)$. -/
theorem linear_vl_muLambda_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (fp n ω).2.2.1 - lam₀) := by
  let μ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).1
  let σ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.1
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  let A_n : ℕ → Ω → ℝ := fun n ω ↦
    (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) + a ^ 2 * σ_θ n ω
  have hS_op := linear_vl_residualSqMean_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
  have hσ_op := linear_vl_sigmaTheta_consistent ha hs_θ hs_lam hindep hlaw hfp
  have hA_op : IsLittleOP P (fun n ω ↦ A_n n ω - Real.exp lam₀) := by
    refine (hS_op.add (hσ_op.const_mul (a ^ 2))).congr' (Eventually.of_forall fun n ↦ ?_)
    funext ω; dsimp [A_n, μ_θ, σ_θ]; ring
  rw [isLittleOP_iff]
  intro ε hε
  set δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  set m_lo : ℝ := Real.exp (lam₀ - δ)
  set M_hi : ℝ := Real.exp (lam₀ + δ)
  have hm_pos : 0 < m_lo := Real.exp_pos _
  have hM_pos : 0 < M_hi := Real.exp_pos _
  set η_gap : ℝ := min (Real.exp lam₀ - m_lo) (M_hi - Real.exp lam₀)
  have hη_pos : 0 < η_gap := lt_min
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
  let W_seq (c : ℝ) (n : ℕ) : ℝ :=
    Real.lambertW ((n : ℝ) * (s_lam ^ 2 / 2) * c * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  have hW_lo : Tendsto (W_seq m_lo) atTop (𝓝 (lam₀ - δ)) := by
    simpa [m_lo, Real.log_exp] using tendsto_lambertW_linear_arg hm_pos hs_lam m_lam
  have hW_hi : Tendsto (W_seq M_hi) atTop (𝓝 (lam₀ + δ)) := by
    simpa [M_hi, Real.log_exp] using tendsto_lambertW_linear_arg hM_pos hs_lam m_lam
  have hev_lo := hW_lo.eventually (Metric.ball_mem_nhds (lam₀ - δ) (half_pos hδ))
  have hev_hi := hW_hi.eventually (Metric.ball_mem_nhds (lam₀ + δ) (half_pos hδ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hA_op η_gap hη_pos)
  filter_upwards [eventually_ge_atTop 1, hev_lo, hev_hi] with n hn1 hnlo hnhi
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hA_close
  rw [Real.norm_eq_abs] at hA_close
  have hA_lo : m_lo ≤ A_n n ω := by
    have h1 := (abs_lt.mp hA_close).1
    have h2 : η_gap ≤ Real.exp lam₀ - m_lo := min_le_left _ _
    linarith
  have hA_hi : A_n n ω ≤ M_hi := by
    have h1 := (abs_lt.mp hA_close).2
    have h2 : η_gap ≤ M_hi - Real.exp lam₀ := min_le_right _ _
    linarith
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn1 ω)
  set k_n : ℝ := (n : ℝ) * (s_lam ^ 2 / 2) * Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam)
  have hk_nn : 0 ≤ k_n := by dsimp [k_n]; positivity
  have hneg_e : -Real.exp (-1) ≤ 0 := by linarith [Real.exp_pos (-1 : ℝ)]
  have hμ_eq : μ_lam n ω = Real.lambertW (k_n * A_n n ω) -
      ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) := by
    have h3 : μ_lam n ω = linearUpdateMuLambda a m_lam s_lam n (fun i ↦ y i ω)
        (μ_θ n ω) (σ_θ n ω) := ((isLinearVLFixedPoint_iff ..).mp hfp').2.2.1
    rw [h3, linearUpdateMuLambda_def]
    dsimp [A_n, k_n]
    congr 2; ring
  have hmono_lo : W_seq m_lo n ≤ μ_lam n ω := by
    rw [hμ_eq]
    dsimp [W_seq]
    rw [show (n : ℝ) * (s_lam ^ 2 / 2) * m_lo *
      Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * m_lo by dsimp [k_n]; ring]
    linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn hm_pos.le))
      (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hA_lo)))
      (mul_le_mul_of_nonneg_left hA_lo hk_nn)]
  have hmono_hi : μ_lam n ω ≤ W_seq M_hi n := by
    rw [hμ_eq]
    dsimp [W_seq]
    rw [show (n : ℝ) * (s_lam ^ 2 / 2) * M_hi *
      Real.exp ((n : ℝ) * (s_lam ^ 2 / 2) - m_lam) = k_n * M_hi by dsimp [k_n]; ring]
    linarith [Real.lambertW_monoOn (hneg_e.trans (mul_nonneg hk_nn (hm_pos.le.trans hA_lo)))
      (hneg_e.trans (mul_nonneg hk_nn hM_pos.le)) (mul_le_mul_of_nonneg_left hA_hi hk_nn)]
  rw [Real.dist_eq] at hnlo hnhi
  have hlo_gt : lam₀ - 3 * (δ / 2) < μ_lam n ω := by linarith [(abs_lt.mp hnlo).1]
  have hhi_lt : μ_lam n ω < lam₀ + 3 * (δ / 2) := by linarith [(abs_lt.mp hnhi).2]
  have habs_lt : ‖(fp n ω).2.2.1 - lam₀‖ < ε := by
    change ‖μ_lam n ω - lam₀‖ < ε
    rw [Real.norm_eq_abs]
    have : |μ_lam n ω - lam₀| < 3 * (δ / 2) := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [δ] at this
    linarith
  linarith

/-- Consistency of $\sigma_\lambda^{(n)}$ (Eq. L1651–1656): $\sigma_\lambda^{(n)} = o_P(1)$. -/
theorem linear_vl_sigmaLambda_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ (fp n ω).2.2.2) := by
  let μ_θ : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).1
  let μ_lam : ℕ → Ω → ℝ := fun n ω ↦ (fp n ω).2.2.1
  have hμl_cons := linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp
  have hexp_cons : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) - Real.exp lam₀) :=
    isLittleOP_sub_of_continuousAt Real.continuous_exp.continuousAt hμl_cons
  have hexp_div : IsLittleOP P (fun n ω ↦ Real.exp (μ_lam n ω) / (n : ℝ)) :=
    isLittleOP_div_nat_of_isBigOP (isBigOP_of_isLittleOP_sub_const hexp_cons)
  have hnum : IsLittleOP P (fun n ω ↦ 2 * Real.exp (μ_lam n ω) * s_lam ^ 2 / (n : ℝ) - 0) := by
    refine (hexp_div.const_mul (2 * s_lam ^ 2)).congr' (Eventually.of_forall fun n ↦ ?_)
    funext ω; ring
  have hS_op := linear_vl_residualSqMean_isLittleOP ha hs_θ hs_lam hindep hlaw hfp
  have hden : IsLittleOP P (fun n ω ↦
      ((∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 +
        2 * Real.exp (μ_lam n ω) / (n : ℝ)) - Real.exp lam₀ * s_lam ^ 2) := by
    refine ((hS_op.const_mul (s_lam ^ 2)).add (hexp_div.const_mul 2)).congr'
      (Eventually.of_forall fun n ↦ ?_)
    funext ω; dsimp [μ_θ]; ring
  have hden_ne : Real.exp lam₀ * s_lam ^ 2 ≠ 0 := by positivity
  have hquot := isLittleOP_div_sub_div hden_ne hnum hden
  rw [zero_div] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  funext ω
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfp' := isLinearVLFixedPoint_eta (hfp n hn ω)
  have h4 : (fp n ω).2.2.2 = linearUpdateSigmaLambda a s_lam n (fun i ↦ y i ω)
      (μ_θ n ω) (μ_lam n ω) := ((isLinearVLFixedPoint_iff ..).mp hfp').2.2.2
  rw [h4, linearUpdateSigmaLambda_def, sub_zero]
  have hS_nn : 0 ≤ ∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hden1 : 0 < (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 +
      2 * Real.exp (μ_lam n ω) / (n : ℝ) := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) / (n : ℝ) * s_lam ^ 2 := by
      positivity
    have : 0 < 2 * Real.exp (μ_lam n ω) / (n : ℝ) := by positivity
    linarith
  have hden2 : 0 < (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) * s_lam ^ 2 +
      2 * Real.exp (μ_lam n ω) := by
    have : 0 ≤ (∑ i ∈ Finset.range n, (y i ω - a * μ_θ n ω) ^ 2) * s_lam ^ 2 := by positivity
    linarith [Real.exp_pos (μ_lam n ω)]
  field_simp [hn_pos.ne', hden1.ne', hden2.ne']

/-- **Proposition 3 (`prop3`, L931–933, proof L1579–1740)**: for i.i.d. observations
$y_i \sim \mathcal{N}(a \theta_0, e^{\lambda_0})$ with $a \ne 0$, $s_\theta > 0$, and
$s_\lambda > 0$, any sequence of fixed points
$(\mu_\theta^{(n)}, \sigma_\theta^{(n)}, \mu_\lambda^{(n)}, \sigma_\lambda^{(n)})$ of $F_n$
converges in probability to $(\theta_0, 0, \lambda_0, 0)$ (both as a 4-tuple in
$\mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{R}$ and componentwise). -/
theorem prop3_linear_vl_consistent (ha : a ≠ 0) (hs_θ : 0 < s_θ) (hs_lam : 0 < s_lam)
    (hindep : iIndepFun y P)
    (hlaw : ∀ i, HasLaw (y i) (gaussianReal (a * θ₀) (Real.exp lam₀).toNNReal) P)
    (hfp : ∀ n, 1 ≤ n → ∀ ω,
      IsLinearVLFixedPoint a m_θ s_θ m_lam s_lam n (fun i ↦ y i ω) (fp n ω)) :
    IsLittleOP P (fun n ω ↦ fp n ω - (θ₀, (0 : ℝ), lam₀, (0 : ℝ))) ∧
      IsLittleOP P (fun n ω ↦ (fp n ω).1 - θ₀) ∧
      IsLittleOP P (fun n ω ↦ (fp n ω).2.1) ∧
      IsLittleOP P (fun n ω ↦ (fp n ω).2.2.1 - lam₀) ∧
      IsLittleOP P (fun n ω ↦ (fp n ω).2.2.2) := by
  have h1 := linear_vl_muTheta_consistent ha hs_θ hs_lam hindep hlaw hfp
  have h2 := linear_vl_sigmaTheta_consistent ha hs_θ hs_lam hindep hlaw hfp
  have h3 := linear_vl_muLambda_consistent ha hs_θ hs_lam hindep hlaw hfp
  have h4 := linear_vl_sigmaLambda_consistent ha hs_θ hs_lam hindep hlaw hfp
  refine ⟨?_, h1, h2, h3, h4⟩
  have hsum : IsLittleOP P (fun n ω ↦
      ‖(fp n ω).1 - θ₀‖ + ‖(fp n ω).2.1‖ + ‖(fp n ω).2.2.1 - lam₀‖ + ‖(fp n ω).2.2.2‖) :=
    (((isLittleOP_of_norm_le h1 (Eventually.of_forall fun _ _ ↦ by simp)).add
      (isLittleOP_of_norm_le h2 (Eventually.of_forall fun _ _ ↦ by simp))).add
      (isLittleOP_of_norm_le h3 (Eventually.of_forall fun _ _ ↦ by simp))).add
      (isLittleOP_of_norm_le h4 (Eventually.of_forall fun _ _ ↦ by simp))
  refine isLittleOP_of_norm_le hsum (Eventually.of_forall fun n ω ↦ ?_)
  set n1 : ℝ := ‖(fp n ω).1 - θ₀‖; set n2 : ℝ := ‖(fp n ω).2.1‖
  set n3 : ℝ := ‖(fp n ω).2.2.1 - lam₀‖; set n4 : ℝ := ‖(fp n ω).2.2.2‖
  have h1_nn : 0 ≤ n1 := norm_nonneg _; have h2_nn : 0 ≤ n2 := norm_nonneg _
  have h3_nn : 0 ≤ n3 := norm_nonneg _; have h4_nn : 0 ≤ n4 := norm_nonneg _
  rw [Real.norm_of_nonneg (by linarith)]
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Prod.norm_def]
  change max n1 (max n2 (max n3 n4)) ≤ n1 + n2 + n3 + n4
  exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))

end ConsistencyProp3

end Papers.arxiv_2507_17697
