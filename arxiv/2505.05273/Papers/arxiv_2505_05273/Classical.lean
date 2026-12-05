module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Soen, "A Connection Between
   Learning to Reject and Bhattacharyya Divergences", arXiv:2505.05273 (v1),
   https://arxiv.org/abs/2505.05273. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05273.Basic

/-!
# Chow's Rule and Marginal KL-Regularized Density-Ratio Rejection

Formalization of Section 2 of `arXiv:2505.05273v1`:
1. Chow's optimal post-hoc rejection rule minimizing the
   post-hoc rejection objective over all measurable binary rejectors.
2. Specialization of Chow's rule to log-loss / cross-entropy, expressing
   optimal rejection via an instance-dependent threshold $c - H(\eta^\star(x))$ on
   $\mathrm{KL}(\eta^\star(x) \Vert \eta(x))$.
3. Closed-form exponential-tilting minimizer of the
   marginal KL-regularized ideal distribution objective (`\label{eq:rejobj}` with
   $\mathsc{D} = \mathsc{KL}$), proved via `MeasureTheory.Measure.tilted`.
4. Exact equivalence between thresholding the marginal KL ideal
   density ratio and Chow's rule for cost $c \ge 0$ and $\lambda > 0$.

## Main declarations

* `Papers.arxiv_2505_05273.chowsRule`, `Papers.arxiv_2505_05273.chowsRule_optimal`:
  Chow's rule and global optimality over measurable rejectors.
* `Papers.arxiv_2505_05273.logLoss_condRisk_eq_pmfKLDiv_add_shannonEntropy`,
  `Papers.arxiv_2505_05273.chowsRule_logLoss_eq`: cross-entropy conditional risk identity and
  KL-divergence threshold form of Chow's rule.
* `Papers.arxiv_2505_05273.marginalKLObj`, `Papers.arxiv_2505_05273.marginalPartition`,
  `Papers.arxiv_2505_05273.marginalIdealDist`, `Papers.arxiv_2505_05273.marginalDensityRatio`,
  `Papers.arxiv_2505_05273.marginalDRRejector`,
  `Papers.arxiv_2505_05273.rnDeriv_marginalIdealDist`,
  `Papers.arxiv_2505_05273.marginalKLObj_min_le`,
  `Papers.arxiv_2505_05273.marginalKLObj_eq_iff`: marginal KL-regularized variational
  minimizer and density ratio.
* `Papers.arxiv_2505_05273.marginalDRRejector_eq_chowsRule_of_threshold`,
  `Papers.arxiv_2505_05273.exists_threshold_marginalDRRejector_eq_chowsRule`: exact threshold
  correspondence recovering Chow's rule from the marginal density ratio rejector.

## Source correspondence

* `sections/classical.tex`:
  `\label{thm:chow}` (`chowsRule`, `chowsRule_optimal`),
  `\label{ex:log_loss}` (`logLoss_condRisk_eq_pmfKLDiv_add_shannonEntropy`, `chowsRule_logLoss_eq`),
  `\label{thm:ideal_dr}` (`marginalIdealDist`, `marginalDensityRatio`, `rnDeriv_marginalIdealDist`,
  `marginalKLObj_min_le`, `marginalKLObj_eq_iff`),
  `\label{cor:connect_chow}` (`exists_threshold_marginalDRRejector_eq_chowsRule`).

## Formalization Notes

* `sections/classical.tex` (line 76) prints $r^{\mathrm{(dr)}}(x; \tau) \coloneqq
  \llbracket \rho(x) \ge \tau \rrbracket$, whereas Eq. (4) and Theorem 3 require $\llbracket
  \rho(x) \le \tau \rrbracket$ because
  $z \mapsto \exp(-z / \lambda)$ is antitone for $\lambda > 0$.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_05273

/-! ### 1. Chow's Rule and Optimal Post-Hoc Rejection -/

section ChowsRule

variable {X Y Y' : Type*} [Fintype Y]

/-- Chow's optimal post-hoc rejector (Eq. 5 of `arXiv:2505.05273v1`):
$r^\star(x; c) = \llbracket \mathbb{E}_{Y \sim \eta^\star(x)}[\ell(Y, h(x))] \ge c \rrbracket$. -/
noncomputable def chowsRule (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (c : ℝ)
    (x : X) : Bool :=
  upperThresholdRejector (condRisk ℓ h ηStar) c x

theorem chowsRule_def (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (c : ℝ) (x : X) :
    chowsRule ℓ h ηStar c x = upperThresholdRejector (condRisk ℓ h ηStar) c x := rfl

@[simp]
theorem chowsRule_eq_true (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (c : ℝ) (x : X) :
    chowsRule ℓ h ηStar c x = true ↔ c ≤ condRisk ℓ h ηStar x := by
  rw [chowsRule_def, upperThresholdRejector_eq_true]

theorem measurable_chowsRule [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x)) (c : ℝ) :
    Measurable (chowsRule ℓ h ηStar c) :=
  measurable_upperThresholdRejector (measurable_condRisk hη hℓ) c

/-- Pointwise optimality of Chow's rule on the integrand
$R(x) + r(x)(c - R(x))$ of the post-hoc rejection objective. -/
theorem chowsRule_pointwise_le (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (c : ℝ)
    (r : X → Bool) (x : X) :
    condRisk ℓ h ηStar x +
        rejectorIndicator (chowsRule ℓ h ηStar c) x * (c - condRisk ℓ h ηStar x) ≤
      condRisk ℓ h ηStar x + rejectorIndicator r x * (c - condRisk ℓ h ηStar x) := by
  by_cases hc : c ≤ condRisk ℓ h ηStar x
  · have hstar : chowsRule ℓ h ηStar c x = true := (chowsRule_eq_true ℓ h ηStar c x).2 hc
    rw [rejectorIndicator_true hstar]
    have hle1 := rejectorIndicator_le_one r x
    nlinarith
  · have hstar : chowsRule ℓ h ηStar c x = false := by
      cases hb : chowsRule ℓ h ηStar c x
      · rfl
      · exact False.elim (hc ((chowsRule_eq_true ℓ h ηStar c x).1 hb))
    rw [rejectorIndicator_false hstar]
    have hnn0 := rejectorIndicator_nonneg r x
    have hlt : condRisk ℓ h ηStar x < c := lt_of_not_ge hc
    nlinarith

/-- **Theorem 1 (Chow's Rule)**: Chow's rejector $r^\star(\cdot; c)$
minimizes the post-hoc rejection risk `rejectionRisk (jointMeasure P_x ηStar) ℓ h c r` over all
measurable binary rejectors $r : \mathcal{X} \to \mathrm{Bool}$. -/
theorem chowsRule_optimal [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x))
    (hint : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) (jointMeasure P_x ηStar))
    (c : ℝ) {r : X → Bool} (hr : Measurable r) :
    rejectionRisk (jointMeasure P_x ηStar) ℓ h c (chowsRule ℓ h ηStar c) ≤
      rejectionRisk (jointMeasure P_x ηStar) ℓ h c r := by
  rw [rejectionRisk_eq_integral hη hℓ hint c (measurable_chowsRule hη hℓ c),
    rejectionRisk_eq_integral hη hℓ hint c hr]
  have hrisk_int : Integrable (condRisk ℓ h ηStar) P_x := integrable_condRisk hη hℓ hint
  have hint_fn : ∀ r₀ : X → Bool, Measurable r₀ →
      Integrable (fun x : X ↦ condRisk ℓ h ηStar x +
        rejectorIndicator r₀ x * (c - condRisk ℓ h ηStar x)) P_x := by
    intro r₀ hr₀
    refine hrisk_int.add ((Integrable.sub (integrable_const c) hrisk_int).bdd_mul (c := 1)
      ((measurable_rejectorIndicator hr₀).aestronglyMeasurable (μ := P_x))
      (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (rejectorIndicator_nonneg r₀ x)]
    exact rejectorIndicator_le_one r₀ x
  exact integral_mono (hint_fn _ (measurable_chowsRule hη hℓ c)) (hint_fn r hr)
    (chowsRule_pointwise_le ℓ h ηStar c r)

end ChowsRule

/-! ### 2. Log-Loss / Cross-Entropy Specialization -/

section LogLossExample

/-- Cross-entropy decomposition: for any finite distribution $p \in \triangle([L])$ and logit
vector $z \in \mathbb{R}^L$,
$\mathbb{E}_{Y \sim p}[\ell_{\log}(Y, z)] = \mathrm{KL}(p \Vert \mathrm{softmax}(z)) + H(p)$. -/
theorem logLoss_condRisk_eq_pmfKLDiv_add_shannonEntropy {L : ℕ} [NeZero L]
    (p : PMF (Fin L)) (z : Fin L → ℝ) :
    (∑ y : Fin L, (p y).toReal * logLoss y z) =
      pmfKLDiv p (softmax z) + shannonEntropy p := by
  rw [pmfKLDiv_def, shannonEntropy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [logLoss_def]
  have hq_pos : 0 < (softmax z y).toReal := softmax_toReal_pos z y
  rcases eq_or_ne (p y).toReal 0 with hp0 | hp0
  · simp [hp0]
  · have hp_pos : 0 < (p y).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    rw [Real.log_div hp_pos.ne' hq_pos.ne']
    ring

/-- **Example 1**: under log-loss $\ell_{\log}$, Chow's rule thresholds
the KL divergence $\mathrm{KL}(\eta^\star(x) \Vert \eta(x))$ at the instance-dependent threshold
$c'(x) = c - H(\eta^\star(x))$. -/
theorem chowsRule_logLoss_eq {X : Type*} {L : ℕ} [NeZero L]
    (h : X → Fin L → ℝ) (ηStar : X → PMF (Fin L)) (c : ℝ) (x : X) :
    chowsRule logLoss h ηStar c x =
      upperThresholdRejector
        (fun x' ↦ pmfKLDiv (ηStar x') (modelPosterior h x'))
        (c - shannonEntropy (ηStar x)) x := by
  refine Bool.eq_iff_iff.2 ?_
  rw [chowsRule_eq_true, upperThresholdRejector_eq_true, condRisk_def,
    logLoss_condRisk_eq_pmfKLDiv_add_shannonEntropy, modelPosterior_def]
  constructor <;> intro hle <;> linarith

end LogLossExample

/-! ### 3. Marginal KL-Regularized Ideal Distribution and Density Ratio -/

section MarginalIdealDR

variable {X Y Y' : Type*} [MeasurableSpace X] [Fintype Y]

/-- Marginal KL-regularized ideal distribution objective (Eq. 3 of `arXiv:2505.05273v1` with
$\mathsc{D} = \mathsc{KL}$):
$\mathbb{E}_{X \sim Q_{\mathrm{x}}}[\mathbb{E}_{Y \sim \eta^\star(X)}[\ell(Y, h(X))]] +
\lambda\,\mathrm{KL}(Q_{\mathrm{x}} \Vert P_{\mathrm{x}})$. -/
noncomputable def marginalKLObj (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (Q_x : Measure X) : ℝ :=
  ∫ x : X, condRisk ℓ h ηStar x ∂Q_x + lam * (InformationTheory.klDiv Q_x P_x).toReal

theorem marginalKLObj_def (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (Q_x : Measure X) :
    marginalKLObj P_x ℓ h ηStar lam Q_x =
      ∫ x : X, condRisk ℓ h ηStar x ∂Q_x + lam * (InformationTheory.klDiv Q_x P_x).toReal := rfl

/-- Partition function $Z = \mathbb{E}_{X \sim P_{\mathrm{x}}}[\exp(-R(X)/\lambda)]$ of the
marginal KL-regularized ideal distribution. -/
noncomputable def marginalPartition (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) : ℝ :=
  ∫ x : X, Real.exp (-condRisk ℓ h ηStar x / lam) ∂P_x

theorem marginalPartition_def (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) :
    marginalPartition P_x ℓ h ηStar lam =
      ∫ x : X, Real.exp (-condRisk ℓ h ηStar x / lam) ∂P_x := rfl

/-- Marginal ideal distribution $Q_{\mathrm{x}}^\star \in \triangle(\mathcal{X})$, realized as
the exponentially tilted measure $P_{\mathrm{x}}.\mathrm{tilted}(x \mapsto -R(x) / \lambda)$. -/
noncomputable def marginalIdealDist (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) : Measure X :=
  P_x.tilted (fun x ↦ -condRisk ℓ h ηStar x / lam)

theorem marginalIdealDist_def (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) :
    marginalIdealDist P_x ℓ h ηStar lam =
      P_x.tilted (fun x ↦ -condRisk ℓ h ηStar x / lam) := rfl

/-- Optimal marginal density ratio (Eq. 6 of `arXiv:2505.05273v1`):
$\rho(x) = Z^{-1} \exp(-\mathbb{E}_{Y \sim \eta^\star(x)}[\ell(Y, h(x))] / \lambda)$. -/
noncomputable def marginalDensityRatio (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (x : X) : ℝ :=
  (marginalPartition P_x ℓ h ηStar lam)⁻¹ * Real.exp (-condRisk ℓ h ηStar x / lam)

theorem marginalDensityRatio_def (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam : ℝ) (x : X) :
    marginalDensityRatio P_x ℓ h ηStar lam x =
      (marginalPartition P_x ℓ h ηStar lam)⁻¹ * Real.exp (-condRisk ℓ h ηStar x / lam) := rfl

/-- Marginal density-ratio rejector
$r^{\mathrm{(dr)}}(x; \tau) = \llbracket \rho(x) \le \tau \rrbracket$. -/
noncomputable def marginalDRRejector (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam τ : ℝ) : X → Bool :=
  thresholdRejector (marginalDensityRatio P_x ℓ h ηStar lam) τ

theorem marginalDRRejector_def (P_x : Measure X) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (ηStar : X → PMF Y) (lam τ : ℝ) :
    marginalDRRejector P_x ℓ h ηStar lam τ =
      thresholdRejector (marginalDensityRatio P_x ℓ h ηStar lam) τ := rfl

section Properties

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma integrable_exp_neg_div_of_nonneg {P : Measure X} [IsProbabilityMeasure P]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ Real.exp (-f x / lam)) P := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp (hf_meas.neg.div_const lam)).aestronglyMeasurable (μ := P)) 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hf_nn x)) hlam.le

private lemma mul_exp_neg_div_le {u lam : ℝ} (hlam : 0 < lam) :
    u * Real.exp (-u / lam) ≤ lam := by
  have h1 : u / lam ≤ Real.exp (u / lam) := by
    linarith [Real.add_one_le_exp (u / lam)]
  have hexp_pos : 0 < Real.exp (u / lam) := Real.exp_pos _
  have hmul : (u / lam) * Real.exp (-u / lam) ≤ 1 := by
    rw [neg_div, Real.exp_neg]
    calc
      (u / lam) * (Real.exp (u / lam))⁻¹ ≤ Real.exp (u / lam) * (Real.exp (u / lam))⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hexp_pos.le)
      _ = 1 := mul_inv_cancel₀ hexp_pos.ne'
  calc
    u * Real.exp (-u / lam) = lam * ((u / lam) * Real.exp (-u / lam)) := by
      field_simp [hlam.ne']
    _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hmul hlam.le
    _ = lam := mul_one lam

/-- Integrability of $x \mapsto \exp(-R(x)/\lambda)$ under $P_{\mathrm{x}}$ for nonnegative
measurable losses and $\lambda > 0$. -/
theorem integrable_exp_neg_condRisk_div {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x ↦ Real.exp (-condRisk ℓ h ηStar x / lam)) P_x :=
  integrable_exp_neg_div_of_nonneg (measurable_condRisk hη hℓ_meas)
    (condRisk_nonneg hℓ_nn h ηStar) hlam

/-- Strict positivity $0 < Z$ of the marginal partition function. -/
theorem marginalPartition_pos {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    0 < marginalPartition P_x ℓ h ηStar lam := by
  rw [marginalPartition_def]
  exact integral_exp_pos (integrable_exp_neg_condRisk_div hη hℓ_nn hℓ_meas hlam)

/-- Upper bound $Z \le 1$ on the marginal partition function for nonnegative losses. -/
theorem marginalPartition_le_one {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    marginalPartition P_x ℓ h ηStar lam ≤ 1 := by
  rw [marginalPartition_def]
  have hle : (∫ x : X, Real.exp (-condRisk ℓ h ηStar x / lam) ∂P_x) ≤ ∫ _ : X, (1 : ℝ) ∂P_x :=
    integral_mono (integrable_exp_neg_condRisk_div hη hℓ_nn hℓ_meas hlam) (integrable_const 1)
      fun x ↦ Real.exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (condRisk_nonneg hℓ_nn h ηStar x)) hlam.le)
  simpa using hle

/-- The marginal ideal distribution $Q_{\mathrm{x}}^\star$ is a probability measure. -/
theorem isProbabilityMeasure_marginalIdealDist {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (marginalIdealDist P_x ℓ h ηStar lam) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_condRisk_div hη hℓ_nn hℓ_meas hlam)

/-- Radon–Nikodym derivative identification:
$\frac{\mathrm{d}Q_{\mathrm{x}}^\star}{\mathrm{d}P_{\mathrm{x}}}(x) = \rho(x)$
$P_{\mathrm{x}}$-a.e. -/
theorem rnDeriv_marginalIdealDist {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    (marginalIdealDist P_x ℓ h ηStar lam).rnDeriv P_x =ᵐ[P_x]
      fun x ↦ ENNReal.ofReal (marginalDensityRatio P_x ℓ h ηStar lam x) := by
  have hexp := integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  filter_upwards [rnDeriv_tilted_left P_x (ν := P_x)
    ((measurable_condRisk hη hℓ_meas).neg.div_const lam).aemeasurable,
    Measure.rnDeriv_self P_x] with x hx hself
  dsimp only [Pi.neg_apply, Pi.one_apply] at hx hself
  rw [marginalIdealDist_def, hx, hself, mul_one,
    marginalDensityRatio_def, marginalPartition_def, div_eq_mul_inv,
    mul_comm, ENNReal.ofReal_mul (inv_nonneg.2 (integral_exp_pos hexp).le),
    ENNReal.ofReal_inv_of_pos (integral_exp_pos hexp)]

/-- Conditional risk is integrable under the marginal ideal distribution $Q_{\mathrm{x}}^\star$. -/
theorem integrable_condRisk_marginalIdealDist {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (condRisk ℓ h ηStar) (marginalIdealDist P_x ℓ h ηStar lam) := by
  have hexp := integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  have hr_meas := measurable_condRisk hη hℓ_meas
  rw [marginalIdealDist_def, integrable_tilted_iff hexp]
  refine Integrable.of_bound
    (((Real.measurable_exp.comp (hr_meas.neg.div_const lam)).smul hr_meas).aestronglyMeasurable
      (μ := P_x))
    lam (ae_of_all _ fun x ↦ ?_)
  rw [smul_eq_mul, mul_comm, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (condRisk_nonneg hℓ_nn h ηStar x) (Real.exp_pos _).le)]
  exact mul_exp_neg_div_le hlam

/-- Relative entropy $\mathrm{KL}(Q_{\mathrm{x}}^\star \Vert P_{\mathrm{x}})$ is finite. -/
theorem klDiv_marginalIdealDist_ne_top {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.klDiv (marginalIdealDist P_x ℓ h ηStar lam) P_x ≠ ∞ := by
  have hprob : IsProbabilityMeasure (marginalIdealDist P_x ℓ h ηStar lam) :=
    isProbabilityMeasure_marginalIdealDist hη hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  have hac : marginalIdealDist P_x ℓ h ηStar lam ≪ P_x := tilted_absolutelyContinuous P_x _
  have h_int_f : Integrable (fun x ↦ -condRisk ℓ h ηStar x / lam)
      (marginalIdealDist P_x ℓ h ηStar lam) := by
    have hr := integrable_condRisk_marginalIdealDist (P_x := P_x) hη hℓ_nn hℓ_meas hlam
    simpa [div_eq_mul_inv, neg_mul] using (hr.neg.div_const lam)
  exact klDiv_ne_top hac
    ((integrable_congr (hac.ae_le (log_rnDeriv_tilted_left_self hexp))).mpr
      (h_int_f.sub (integrable_const _)))

/-- Exact variational identity for the marginal KL-regularized rejection objective:
$\mathbb{E}_{Q_{\mathrm{x}}}[R] + \lambda\,\mathrm{KL}(Q_{\mathrm{x}} \Vert P_{\mathrm{x}}) =
\lambda\,\mathrm{KL}(Q_{\mathrm{x}} \Vert Q_{\mathrm{x}}^\star) - \lambda \log Z$. -/
theorem marginalKLObj_variational_eq {P_x Q_x : Measure X}
    [IsProbabilityMeasure P_x] [IsProbabilityMeasure Q_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q_x P_x ≠ ∞)
    (hintQ : Integrable (condRisk ℓ h ηStar) Q_x) :
    marginalKLObj P_x ℓ h ηStar lam Q_x =
      lam * (InformationTheory.klDiv Q_x (marginalIdealDist P_x ℓ h ηStar lam)).toReal -
        lam * Real.log (marginalPartition P_x ℓ h ηStar lam) := by
  have hprob : IsProbabilityMeasure (marginalIdealDist P_x ℓ h ηStar lam) :=
    isProbabilityMeasure_marginalIdealDist hη hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have hQ_tilt : Q_x ≪ marginalIdealDist P_x ℓ h ηStar lam :=
    hQP.trans (absolutelyContinuous_tilted hexp)
  have hfQ : Integrable (fun x ↦ -condRisk ℓ h ηStar x / lam) Q_x :=
    hintQ.neg.div_const lam
  have hid := integral_llr_tilted_right hQP hfQ hexp hllr
  rw [← marginalIdealDist_def,
    ← toReal_klDiv_of_measure_eq hQ_tilt (by simp),
    ← toReal_klDiv_of_measure_eq hQP (by simp)] at hid
  have hint_div : ∫ x : X, -condRisk ℓ h ηStar x / lam ∂Q_x =
      -(∫ x : X, condRisk ℓ h ηStar x ∂Q_x) / lam := by
    rw [integral_div, integral_neg]
  rw [hint_div] at hid
  rw [marginalKLObj_def, marginalPartition_def, hid]
  field_simp [hlam.ne']
  ring

/-- **Theorem 2 (`\label{thm:ideal_dr}`, optimality)**: for $\lambda > 0$ and nonnegative
measurable loss $\ell$, $Q_{\mathrm{x}}^\star = \mathrm{marginalIdealDist}$ globally minimizes
`marginalKLObj P_x ℓ h ηStar lam` over all probability measures $Q_{\mathrm{x}}$ with finite
$\mathrm{KL}(Q_{\mathrm{x}} \Vert P_{\mathrm{x}})$ and $Q_{\mathrm{x}}$-integrable conditional
risk. -/
theorem marginalKLObj_min_le {P_x Q_x : Measure X}
    [IsProbabilityMeasure P_x] [IsProbabilityMeasure Q_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q_x P_x ≠ ∞)
    (hintQ : Integrable (condRisk ℓ h ηStar) Q_x) :
    marginalKLObj P_x ℓ h ηStar lam (marginalIdealDist P_x ℓ h ηStar lam) ≤
      marginalKLObj P_x ℓ h ηStar lam Q_x := by
  have hprob : IsProbabilityMeasure (marginalIdealDist P_x ℓ h ηStar lam) :=
    isProbabilityMeasure_marginalIdealDist hη hℓ_nn hℓ_meas hlam
  rw [marginalKLObj_variational_eq hη hℓ_nn hℓ_meas hlam
      (klDiv_marginalIdealDist_ne_top hη hℓ_nn hℓ_meas hlam)
      (integrable_condRisk_marginalIdealDist hη hℓ_nn hℓ_meas hlam),
    marginalKLObj_variational_eq hη hℓ_nn hℓ_meas hlam hkl hintQ,
    klDiv_self, ENNReal.toReal_zero, mul_zero]
  have hnonneg :
      0 ≤ lam * (InformationTheory.klDiv Q_x (marginalIdealDist P_x ℓ h ηStar lam)).toReal :=
    mul_nonneg hlam.le ENNReal.toReal_nonneg
  linarith

/-- Uniqueness of the marginal KL-regularized minimizer: a feasible probability measure
$Q_{\mathrm{x}}$ attains the optimal objective value if and only if
$Q_{\mathrm{x}} = Q_{\mathrm{x}}^\star$. -/
theorem marginalKLObj_eq_iff {P_x Q_x : Measure X}
    [IsProbabilityMeasure P_x] [IsProbabilityMeasure Q_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam)
    (hkl : InformationTheory.klDiv Q_x P_x ≠ ∞)
    (hintQ : Integrable (condRisk ℓ h ηStar) Q_x) :
    marginalKLObj P_x ℓ h ηStar lam Q_x =
        marginalKLObj P_x ℓ h ηStar lam (marginalIdealDist P_x ℓ h ηStar lam) ↔
      Q_x = marginalIdealDist P_x ℓ h ηStar lam := by
  have hprob : IsProbabilityMeasure (marginalIdealDist P_x ℓ h ηStar lam) :=
    isProbabilityMeasure_marginalIdealDist hη hℓ_nn hℓ_meas hlam
  have hexp := integrable_exp_neg_condRisk_div (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  have hkl_tilt : InformationTheory.klDiv Q_x (marginalIdealDist P_x ℓ h ηStar lam) ≠ ∞ := by
    obtain ⟨hQP, hllr⟩ := klDiv_ne_top_iff.mp hkl
    exact klDiv_ne_top (hQP.trans (absolutelyContinuous_tilted hexp))
      (integrable_llr_tilted_right hQP (hintQ.neg.div_const lam) hllr hexp)
  rw [marginalKLObj_variational_eq hη hℓ_nn hℓ_meas hlam hkl hintQ,
    marginalKLObj_variational_eq hη hℓ_nn hℓ_meas hlam
      (klDiv_marginalIdealDist_ne_top hη hℓ_nn hℓ_meas hlam)
      (integrable_condRisk_marginalIdealDist hη hℓ_nn hℓ_meas hlam),
    klDiv_self, ENNReal.toReal_zero, mul_zero, sub_left_inj, mul_eq_zero,
    ENNReal.toReal_eq_zero_iff]
  simp only [hlam.ne', false_or, hkl_tilt, or_false, klDiv_eq_zero_iff]

/-! ### 4. Equivalence with Chow's Rule -/

/-- Exact threshold formula: for $\tau = Z^{-1} \exp(-c / \lambda) > 0$, the marginal
density-ratio rejector $r^{\mathrm{(dr)}}(\cdot; \tau)$ coincides pointwise with Chow's rule
$r^\star(\cdot; c)$. -/
theorem marginalDRRejector_eq_chowsRule_of_threshold {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    marginalDRRejector P_x ℓ h ηStar lam
        ((marginalPartition P_x ℓ h ηStar lam)⁻¹ * Real.exp (-c / lam)) =
      chowsRule ℓ h ηStar c := by
  have hZ := marginalPartition_pos (P_x := P_x) hη hℓ_nn hℓ_meas hlam
  funext x
  refine Bool.eq_iff_iff.2 ?_
  rw [marginalDRRejector_def, thresholdRejector_eq_true, marginalDensityRatio_def,
    chowsRule_eq_true, mul_le_mul_iff_of_pos_left (inv_pos.2 hZ), Real.exp_le_exp,
    div_le_div_iff_of_pos_right hlam, neg_le_neg_iff]

/-- **Theorem 3**: for every $\lambda > 0$ and every rejection cost
$c \ge 0$, there exists a threshold $\tau > 0$ such that the marginal KL density-ratio rejector
$r^{\mathrm{(dr)}}(\cdot; \tau)$ is identical to Chow's optimal rejector $r^\star(\cdot; c)$. -/
theorem exists_threshold_marginalDRRejector_eq_chowsRule {P_x : Measure X}
    [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ_nn : ∀ y z, 0 ≤ ℓ y z)
    (hℓ_meas : ∀ y, Measurable fun x ↦ ℓ y (h x)) {lam : ℝ} (hlam : 0 < lam)
    {c : ℝ} (_hc : 0 ≤ c) :
    ∃ τ : ℝ, 0 < τ ∧ marginalDRRejector P_x ℓ h ηStar lam τ = chowsRule ℓ h ηStar c := by
  refine ⟨(marginalPartition P_x ℓ h ηStar lam)⁻¹ * Real.exp (-c / lam), ?_,
    marginalDRRejector_eq_chowsRule_of_threshold hη hℓ_nn hℓ_meas hlam c⟩
  exact mul_pos (inv_pos.2 (marginalPartition_pos hη hℓ_nn hℓ_meas hlam)) (Real.exp_pos _)

end Properties

end MarginalIdealDR

end Papers.arxiv_2505_05273
