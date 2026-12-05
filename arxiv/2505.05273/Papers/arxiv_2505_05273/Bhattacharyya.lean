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

public import Papers.arxiv_2505_05273.Joint
public import PaperLib.InformationTheory.Renyi.SkewedBhattacharyya

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Connection Between Joint Density-Ratio Rejection and Skewed Bhattacharyya Divergences

Formalization of Section 4 and Appendices C–E
(`appendix/proof-connect-bhatta.tex`, `appendix/proof-connect-kl.tex`,
`appendix/proof-bhatta-kl-connect.tex`) of `arXiv:2505.05273v1`:
1. The modified log-loss $\tilde{\ell}_{\log}(y, h(x)) = -\log \eta_y(x) + \log \eta^\star_y(x)$
and the corrected model-cascade decomposition of its post-hoc
   rejection risk (`\label{eq:tilde_log_loss}`, proving both the exact `- 𝔼[H(η*(X))]` identity
   and a concrete counterexample disproving the paper's printed `+ 𝔼[H(η*(X))]` sign).
2. Exact identification of the joint ideal density ratio $\rho_{\mathrm{j}}(x)$ with the skewed
   Bhattacharyya coefficient $Z_{\mathrm{j}}^{-1} C_{1/\lambda}(\eta(x) \Vert \eta^\star(x))$ and
   of $r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \tau)$ with thresholding
   $\mathcal{B}_{1 - 1/\lambda}(\eta^\star(x) \Vert \eta(x)) \ge \kappa_{\mathrm{j}}$ for
   $\lambda > 1$ and $\kappa_{\mathrm{j}} = -\log(Z_{\mathrm{j}}\,\tau)$.
3. Exact identification of the marginal ideal density-ratio rejector under $\tilde{\ell}_{\log}$
   with constant-threshold KL rejection $\mathrm{KL}(\eta^\star(x) \Vert \eta(x)) \ge \kappa$ for
   $\lambda > 0$ and $\kappa = -\lambda \log(Z\,\tau)$.
4. Divergence-monotone comparison $\mathcal{B}_{1 - 1/\lambda}(\eta^\star(x) \Vert \eta(x)) \le
   \lambda^{-1}\mathrm{KL}(\eta^\star(x) \Vert \eta(x))$ and normalization-free rejector
   ordering $r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \kappa) \le r^{\mathrm{(dr)}}(x; \lambda \kappa)$
   for $\lambda > 1$.

## Main declarations

* `Papers.arxiv_2505_05273.modifiedLogLossPointwise`,
  `Papers.arxiv_2505_05273.modifiedLogLoss`: modified cross-entropy loss comparing predicted
  and Bayes-optimal class probabilities.
* `Papers.arxiv_2505_05273.rejectionRisk_modifiedLogLoss_eq`,
  `Papers.arxiv_2505_05273.modifiedLogLoss_plus_entropy_counterexample`: repaired model-cascade
  risk decomposition and concrete disproof of the paper's printed `+ 𝔼[H(η*(X))]` sign.
* `Papers.arxiv_2505_05273.jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff`,
  `Papers.arxiv_2505_05273.jointDRRejector_modifiedLogLoss_eq_bhattaDiv`: Bhattacharyya
  coefficient and divergence characterization of the joint ideal density-ratio rejector.
* `Papers.arxiv_2505_05273.marginalDensityRatio_modifiedLogLoss_eq`,
  `Papers.arxiv_2505_05273.marginalDRRejector_modifiedLogLoss_eq_klDiv`: constant-threshold KL
  characterization of the marginal ideal density-ratio rejector under $\tilde{\ell}_{\log}$.
* `Papers.arxiv_2505_05273.bhattaDiv_le_inv_mul_klDiv`,
  `Papers.arxiv_2505_05273.jointDRRejector_le_marginalDRRejector_bhatta_kl`: skewed
  Bhattacharyya–KL bound and normalization-free rejector dominance.
* `Papers.arxiv_2505_05273.exists_nontrivial_rejection_bhatta_strict_lt_kl`: concrete
  non-vacuity witness on `Bool × Fin 2` with strict Bhattacharyya–KL gap and strict rejector
  separation.

## Source correspondence

* `sections/bhatta.tex`:
  `\label{eq:modified_log}` (`modifiedLogLoss`),
  `\label{eq:tilde_log_loss}` (`rejectionRisk_modifiedLogLoss_eq`,
  `modifiedLogLoss_plus_entropy_counterexample`),
  `\label{thm:connect_bhatta}` (`jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff`,
  `jointDRRejector_modifiedLogLoss_eq_bhattaDiv`),
  `\label{cor:connect_kl}` (`marginalDensityRatio_modifiedLogLoss_eq`,
  `marginalDRRejector_modifiedLogLoss_eq_klDiv`),
  `\label{lem:bhatta_kl_connect}` (`bhattaDiv_le_inv_mul_klDiv`,
  `jointDRRejector_le_marginalDRRejector_bhatta_kl`).
* `appendix/proof-connect-bhatta.tex`:
  Theorem 5 proof (`jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff`,
  `jointDRRejector_modifiedLogLoss_eq_bhattaDiv`).
* `appendix/proof-connect-kl.tex`:
  Corollary 1 proof (`marginalDensityRatio_modifiedLogLoss_eq`,
  `marginalDRRejector_modifiedLogLoss_eq_klDiv`).
* `appendix/proof-bhatta-kl-connect.tex`:
  Lemma 2 proof (`bhattaDiv_le_inv_mul_klDiv`,
  `jointDRRejector_le_marginalDRRejector_bhatta_kl`).

## Formalization Notes

* `sections/bhatta.tex` (lines 39–55) writes the post-hoc rejection
  risk under $\tilde{\ell}_{\log}$ with $+ \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$
  instead of $- \mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$; formally disproved in
  `modifiedLogLoss_plus_entropy_counterexample` and repaired in
  `rejectionRisk_modifiedLogLoss_eq`.
* `appendix/proof-connect-kl.tex` (line 49) omits the minus sign on the right-hand side of the
  intermediate inequality $\mathrm{KL}(\eta^\star(x) \Vert \eta(x)) \ge -\lambda \log(Z\,\tau)$,
  though Corollary 1 (`sections/bhatta.tex`, line 99) states $\kappa = -\lambda \log(Z\,\tau)$
  correctly.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_05273

/-! ### 1. Modified Log-Loss and Model-Cascade Risk Decomposition -/

section ModifiedLogLoss

variable {L : ℕ} [NeZero L]

/-- Pointwise modified log-loss (Eq. 13 of `arXiv:2505.05273v1`):
$\tilde{\ell}_{\log}(y, z; p) = \ell_{\log}(y, z) + \log p_y = -\log \mathrm{softmax}(z)_y +
\log p_y$. -/
noncomputable def modifiedLogLossPointwise (p : PMF (Fin L)) (y : Fin L) (z : Fin L → ℝ) : ℝ :=
  logLoss y z + Real.log (p y).toReal

theorem modifiedLogLossPointwise_def (p : PMF (Fin L)) (y : Fin L) (z : Fin L → ℝ) :
    modifiedLogLossPointwise p y z = logLoss y z + Real.log (p y).toReal := rfl

/-- Ratio form $\tilde{\ell}_{\log}(y, z; p) = -\log(\mathrm{softmax}(z)_y / p_y)$ when
$p_y > 0$. -/
theorem modifiedLogLossPointwise_eq_neg_log_div {p : PMF (Fin L)} {y : Fin L}
    (hp : 0 < p y) (z : Fin L → ℝ) :
    modifiedLogLossPointwise p y z = -Real.log ((softmax z y).toReal / (p y).toReal) := by
  have hq_pos : 0 < (softmax z y).toReal := softmax_toReal_pos z y
  have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hp.ne' (p.apply_ne_top y)
  rw [modifiedLogLossPointwise_def, logLoss_def, Real.log_div hq_pos.ne' hp_pos.ne']
  ring

/-- Instance-indexed modified log-loss
$\tilde{\ell}_{\log}(y, x) = -\log \eta_y(x) + \log \eta^\star_y(x)$. -/
noncomputable def modifiedLogLoss {X : Type*} (ηStar : X → PMF (Fin L)) (h : X → Fin L → ℝ)
    (y : Fin L) (x : X) : ℝ :=
  modifiedLogLossPointwise (ηStar x) y (h x)

theorem modifiedLogLoss_def {X : Type*} (ηStar : X → PMF (Fin L)) (h : X → Fin L → ℝ)
    (y : Fin L) (x : X) :
    modifiedLogLoss ηStar h y x = modifiedLogLossPointwise (ηStar x) y (h x) := rfl

/-- Conditional expectation of $\tilde{\ell}_{\log}$ under $\eta^\star(x)$ equals the forward KL
divergence $\mathrm{KL}(\eta^\star(x) \Vert \eta(x))$ (Appendix D, line 13). -/
theorem condRisk_modifiedLogLoss_eq_pmfKLDiv {X : Type*} (ηStar : X → PMF (Fin L))
    (h : X → Fin L → ℝ) (x : X) :
    condRisk (modifiedLogLoss ηStar h) id ηStar x =
      pmfKLDiv (ηStar x) (modelPosterior h x) := by
  rw [condRisk_def, pmfKLDiv_def, modelPosterior_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [id_eq, modifiedLogLoss_def, modifiedLogLossPointwise_def, logLoss_def]
  have hq_pos : 0 < (softmax (h x) y).toReal := softmax_toReal_pos (h x) y
  rcases eq_or_ne ((ηStar x y).toReal) 0 with hp0 | hp0
  · simp [hp0]
  · have hp_pos : 0 < (ηStar x y).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    rw [Real.log_div hp_pos.ne' hq_pos.ne']
    ring

/-- Conditional expectation of $\tilde{\ell}_{\log}$ decomposes as
$\mathbb{E}_{Y \sim \eta^\star(x)}[\ell_{\log}(Y, h(x))] - H(\eta^\star(x))$. -/
theorem condRisk_modifiedLogLoss_eq_sub_shannonEntropy {X : Type*} (ηStar : X → PMF (Fin L))
    (h : X → Fin L → ℝ) (x : X) :
    condRisk (modifiedLogLoss ηStar h) id ηStar x =
      condRisk logLoss h ηStar x - shannonEntropy (ηStar x) := by
  rw [condRisk_modifiedLogLoss_eq_pmfKLDiv, condRisk_def,
    logLoss_condRisk_eq_pmfKLDiv_add_shannonEntropy, modelPosterior_def]
  ring

/-- **Repaired Remark 1**: under $\tilde{\ell}_{\log}$, the post-hoc
rejection objective equals routing between $h$ and the Bayes-optimal predictor
$h^\star(x)_y = \log \eta^\star_y(x)$ minus $\mathbb{E}_{X \sim P_{\mathrm{x}}}[H(\eta^\star(X))]$
(correcting the sign error $+ \mathbb{E}[H(\eta^\star(X))]$ in `sections/bhatta.tex` line 51). -/
theorem rejectionRisk_modifiedLogLoss_eq {X : Type*} [MeasurableSpace X]
    {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF (Fin L)} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    (hη_pos : ∀ x y, 0 < ηStar x y)
    {h : X → Fin L → ℝ} (hh : Measurable h)
    (hint : Integrable (fun z : X × Fin L ↦ modifiedLogLoss ηStar h z.2 z.1)
      (jointMeasure P_x ηStar))
    (c : ℝ) {r : X → Bool} (hr : Measurable r) :
    let hStar : X → Fin L → ℝ := fun x y ↦ Real.log (ηStar x y).toReal
    rejectionRisk (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id c r =
      rejectionRisk (jointMeasure P_x ηStar) logLoss h c r +
        (∫ x : X, rejectorIndicator r x * condRisk logLoss hStar ηStar x ∂P_x) -
        (∫ x : X, shannonEntropy (ηStar x) ∂P_x) := by
  intro hStar
  have hη_meas : ∀ y : Fin L, Measurable fun x : X ↦ ηStar x y := by
    intro y
    have hsing : Measurable fun x : X ↦ (ηStar x).toMeasure {y} :=
      (Measure.measurable_coe (measurableSet_singleton y)).comp hη
    convert hsing using 1
    ext x
    exact ((ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)).symm
  have hlog_soft_meas : ∀ y : Fin L, Measurable fun x : X ↦ logLoss y (h x) := by
    intro y
    have hsm : Measurable fun x : X ↦ (softmax (h x) y).toReal := by
      have heq : (fun x : X ↦ (softmax (h x) y).toReal) =
          fun x ↦ Real.exp (h x y) / ∑ y' : Fin L, Real.exp (h x y') := by
        ext x; exact softmax_apply_toReal (h x) y
      rw [heq]
      exact (Real.measurable_exp.comp ((measurable_pi_apply y).comp hh)).div
        (Finset.measurable_sum Finset.univ fun y' _ ↦
          Real.measurable_exp.comp ((measurable_pi_apply y').comp hh))
    exact (Real.measurable_log.comp hsm).neg
  have hmod_meas : ∀ y : Fin L, Measurable fun x : X ↦ modifiedLogLoss ηStar h y (id x) := by
    intro y
    exact (hlog_soft_meas y).add
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hη_meas y)))
  have hH_eq : ∀ x : X, condRisk logLoss hStar ηStar x = shannonEntropy (ηStar x) := by
    intro x
    rw [condRisk_def, shannonEntropy_def]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hp_pos : 0 < (ηStar x y).toReal :=
      ENNReal.toReal_pos (hη_pos x y).ne' ((ηStar x).apply_ne_top y)
    have hsum1 : ∑ y' : Fin L, Real.exp (hStar x y') = 1 := by
      have hterm : ∀ y' : Fin L, Real.exp (hStar x y') = (ηStar x y').toReal := by
        intro y'
        have hp' : 0 < (ηStar x y').toReal :=
          ENNReal.toReal_pos (hη_pos x y').ne' ((ηStar x).apply_ne_top y')
        exact Real.exp_log hp'
      simp_rw [hterm]
      have hsum_enn : ∑ y' : Fin L, ηStar x y' = 1 := by
        simpa [tsum_fintype] using (ηStar x).tsum_coe
      have hreal := congrArg ENNReal.toReal hsum_enn
      rwa [ENNReal.toReal_sum (fun y' _ ↦ (ηStar x).apply_ne_top y'), ENNReal.toReal_one] at hreal
    rw [logLoss_def, softmax_apply_toReal, hsum1, div_one, Real.log_exp]
    dsimp only [hStar]
    ring
  have hH_meas : Measurable fun x : X ↦ shannonEntropy (ηStar x) := by
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    exact (ENNReal.measurable_toReal.comp (hη_meas y)).neg.mul
      (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hη_meas y)))
  have hH_bound : ∀ x : X, shannonEntropy (ηStar x) ≤ (Fintype.card (Fin L) : ℝ) := by
    intro x
    rw [shannonEntropy_def]
    calc
      ∑ y : Fin L, -(ηStar x y).toReal * Real.log (ηStar x y).toReal
        ≤ ∑ _ : Fin L, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hp_pos : 0 < (ηStar x y).toReal :=
            ENNReal.toReal_pos (hη_pos x y).ne' ((ηStar x).apply_ne_top y)
          have hlog_le : -Real.log (ηStar x y).toReal ≤ ((ηStar x y).toReal)⁻¹ - 1 := by
            rw [← Real.log_inv]
            exact Real.log_le_sub_one_of_pos (inv_pos.2 hp_pos)
          have hmul : (ηStar x y).toReal * (-Real.log (ηStar x y).toReal) ≤
              (ηStar x y).toReal * (((ηStar x y).toReal)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hlog_le hp_pos.le
          have hsimp : (ηStar x y).toReal * (((ηStar x y).toReal)⁻¹ - 1) =
              1 - (ηStar x y).toReal := by
            field_simp [hp_pos.ne']
          linarith
      _ = (Fintype.card (Fin L) : ℝ) := by simp
  have hH_int : Integrable (fun x : X ↦ shannonEntropy (ηStar x)) P_x := by
    refine Integrable.of_bound (hH_meas.aestronglyMeasurable (μ := P_x))
      (Fintype.card (Fin L) : ℝ) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shannonEntropy_nonneg (ηStar x))]
    exact hH_bound x
  classical
  have hpair : ∀ x : X, Measurable fun y : Fin L ↦ (x, y) :=
    fun _ ↦ measurable_const.prodMk measurable_id
  have hfiber_meas :
      Measurable fun x : X ↦ (ηStar x).toMeasure.map (fun y : Fin L ↦ (x, y)) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : (fun x : X ↦ ((ηStar x).toMeasure.map (fun y : Fin L ↦ (x, y))) s) =
        fun x : X ↦ ∑ y : Fin L, if (x, y) ∈ s then ηStar x y else 0 := by
      ext x
      rw [Measure.map_apply (hpair x) hs, (ηStar x).toMeasure_apply ((hpair x) hs), tsum_fintype]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : (x, y) ∈ s <;> simp [hxy]
    rw [h1]
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    exact Measurable.ite ((measurable_id.prodMk measurable_const) hs) (hη_meas y) measurable_const
  have hlog_eta_meas : Measurable fun z : X × Fin L ↦ Real.log (ηStar z.1 z.2).toReal := by
    have heq : (fun z : X × Fin L ↦ Real.log (ηStar z.1 z.2).toReal) =
        fun z ↦ ∑ y : Fin L, if z.2 = y then Real.log (ηStar z.1 y).toReal else 0 := by
      ext ⟨x, y⟩; simp
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
    exact Measurable.ite (measurable_snd (measurableSet_singleton y))
      ((Real.measurable_log.comp (ENNReal.measurable_toReal.comp (hη_meas y))).comp measurable_fst)
      measurable_const
  have hlog_eta_int : Integrable (fun z : X × Fin L ↦ Real.log (ηStar z.1 z.2).toReal)
      (jointMeasure P_x ηStar) := by
    refine ⟨hlog_eta_meas.aestronglyMeasurable (μ := jointMeasure P_x ηStar), ?_⟩
    rw [HasFiniteIntegral, jointMeasure_def,
      Measure.lintegral_bind hfiber_meas.aemeasurable hlog_eta_meas.eNorm.aemeasurable]
    have hfiber_enorm : ∀ x : X,
        (∫⁻ z : X × Fin L, ‖Real.log (ηStar z.1 z.2).toReal‖ₑ
          ∂((ηStar x).toMeasure.map (fun y : Fin L ↦ (x, y)))) =
        ENNReal.ofReal (shannonEntropy (ηStar x)) := by
      intro x
      rw [lintegral_map hlog_eta_meas.eNorm (hpair x), lintegral_fintype, shannonEntropy_def,
        ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ by
          have hp_pos : 0 < (ηStar x y).toReal :=
            ENNReal.toReal_pos (hη_pos x y).ne' ((ηStar x).apply_ne_top y)
          have hp_le1 : (ηStar x y).toReal ≤ 1 := by
            have hle : ηStar x y ≤ 1 := (ηStar x).coe_le_one y
            simpa using
              (ENNReal.toReal_le_toReal ((ηStar x).apply_ne_top y) ENNReal.one_ne_top).2 hle
          have hlog_le0 : Real.log (ηStar x y).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
          nlinarith)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hp_pos : 0 < (ηStar x y).toReal :=
        ENNReal.toReal_pos (hη_pos x y).ne' ((ηStar x).apply_ne_top y)
      have hp_le1 : (ηStar x y).toReal ≤ 1 := by
        have hle : ηStar x y ≤ 1 := (ηStar x).coe_le_one y
        simpa using (ENNReal.toReal_le_toReal ((ηStar x).apply_ne_top y) ENNReal.one_ne_top).2 hle
      have hlog_le0 : Real.log (ηStar x y).toReal ≤ 0 := Real.log_nonpos hp_pos.le hp_le1
      rw [(ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y), mul_comm,
        Real.eNorm_eq_ofReal_abs, abs_of_nonpos hlog_le0,
        ← ENNReal.ofReal_toReal ((ηStar x).apply_ne_top y),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      ring
    simp_rw [hfiber_enorm]
    calc
      (∫⁻ x : X, ENNReal.ofReal (shannonEntropy (ηStar x)) ∂P_x)
        ≤ ∫⁻ _ : X, ENNReal.ofReal (Fintype.card (Fin L) : ℝ) ∂P_x :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hH_bound x)
      _ = ENNReal.ofReal (Fintype.card (Fin L) : ℝ) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hlog_int : Integrable (fun z : X × Fin L ↦ logLoss z.2 (h z.1))
      (jointMeasure P_x ηStar) := by
    have heq : (fun z : X × Fin L ↦ logLoss z.2 (h z.1)) =
        fun z ↦ modifiedLogLoss ηStar h z.2 z.1 - Real.log (ηStar z.1 z.2).toReal := by
      ext ⟨x, y⟩
      simp only [modifiedLogLoss_def, modifiedLogLossPointwise_def, add_sub_cancel_right]
    rw [heq]
    exact hint.sub hlog_eta_int
  have hrc : Integrable (condRisk logLoss h ηStar) P_x :=
    integrable_condRisk hη hlog_soft_meas hlog_int
  have h1 : Integrable (fun x : X ↦ condRisk logLoss h ηStar x +
      rejectorIndicator r x * (c - condRisk logLoss h ηStar x)) P_x := by
    refine hrc.add ((Integrable.sub (integrable_const c) hrc).bdd_mul (c := 1)
      ((measurable_rejectorIndicator hr).aestronglyMeasurable (μ := P_x))
      (ae_of_all _ fun x ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (rejectorIndicator_nonneg r x)]
    exact rejectorIndicator_le_one r x
  have h2 : Integrable (fun x : X ↦ rejectorIndicator r x * condRisk logLoss hStar ηStar x)
      P_x := by
    simp_rw [hH_eq]
    refine hH_int.bdd_mul (c := 1)
      ((measurable_rejectorIndicator hr).aestronglyMeasurable (μ := P_x))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rejectorIndicator_nonneg r x)]
    exact rejectorIndicator_le_one r x
  rw [rejectionRisk_eq_integral hη hmod_meas hint c hr,
    rejectionRisk_eq_integral hη hlog_soft_meas hlog_int c hr,
    ← integral_add h1 h2, ← integral_sub _ hH_int]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [condRisk_modifiedLogLoss_eq_sub_shannonEntropy, hH_eq x]
    ring
  · exact (h1.add h2)

end ModifiedLogLoss

/-- **Erratum counterexample for Remark 1**: on $X = \mathrm{Unit}$,
$Y = \mathrm{Fin}\,2$, $P_{\mathrm{x}} = \delta_{()}$, uniform $\eta^\star(()) = (1/2, 1/2)$,
$h(()) = 0$, $c = 0$, and $r(()) = \mathrm{true}$, the true rejection risk under
$\tilde{\ell}_{\log}$ is $0$ whereas the paper's printed formula with $+ H(\eta^\star(X))$
evaluates to $2 \log 2 > 0$. -/
theorem modifiedLogLoss_plus_entropy_counterexample :
    let P_x : Measure Unit := Measure.dirac ()
    let unif2 : PMF (Fin 2) :=
      ⟨fun _ ↦ ((2 : ℝ≥0)⁻¹ : ℝ≥0∞), by
        convert hasSum_fintype _
        rw [Fin.sum_univ_two]
        exact ENNReal.inv_two_add_inv_two.symm⟩
    let ηStar : Unit → PMF (Fin 2) := fun _ ↦ unif2
    let h : Unit → Fin 2 → ℝ := fun _ _ ↦ 0
    let hStar : Unit → Fin 2 → ℝ := fun x y ↦ Real.log (ηStar x y).toReal
    let r : Unit → Bool := fun _ ↦ true
    rejectionRisk (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id 0 r ≠
      rejectionRisk (jointMeasure P_x ηStar) logLoss h 0 r +
        (∫ x : Unit, rejectorIndicator r x * condRisk logLoss hStar ηStar x ∂P_x) +
        (∫ x : Unit, shannonEntropy (ηStar x) ∂P_x) := by
  intro P_x unif2 ηStar h hStar r
  have hη : Measurable fun x : Unit ↦ (ηStar x).toMeasure :=
    measurable_const (a := unif2.toMeasure)
  have hh : Measurable h := measurable_const (a := (fun _ : Fin 2 ↦ (0 : ℝ)))
  have hr : Measurable r := measurable_const (a := true)
  have hη_pos : ∀ (x : Unit) (y : Fin 2), 0 < ηStar x y := by
    intro _ y
    change (0 : ℝ≥0∞) < ((2 : ℝ≥0)⁻¹ : ℝ≥0∞)
    norm_num
  have hint : Integrable (fun z : Unit × Fin 2 ↦ modifiedLogLoss ηStar h z.2 z.1)
      (jointMeasure P_x ηStar) := by
    have hprob : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
      isProbabilityMeasure_jointMeasure P_x hη
    exact Integrable.of_finite
  have htrue := rejectionRisk_modifiedLogLoss_eq hη hη_pos hh hint 0 hr
  dsimp only at htrue
  have hH_pos : 0 < ∫ x : Unit, shannonEntropy (ηStar x) ∂P_x := by
    rw [integral_dirac]
    have hval : shannonEntropy (ηStar ()) = Real.log 2 := by
      rw [shannonEntropy_def, Fin.sum_univ_two]
      have h0 : (ηStar () 0).toReal = (2 : ℝ)⁻¹ := by
        change (((2 : ℝ≥0)⁻¹ : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹
        norm_num
      have h1 : (ηStar () 1).toReal = (2 : ℝ)⁻¹ := by
        change (((2 : ℝ≥0)⁻¹ : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹
        norm_num
      rw [h0, h1, Real.log_inv]
      ring
    rw [hval]
    exact Real.log_pos (by norm_num)
  intro heq
  linarith

/-! ### 2. Connection to Skewed Bhattacharyya Divergences -/

section ConnectBhattacharyya

variable {L : ℕ} [NeZero L]

/-- Pointwise exponential identity (Appendix C, line 15):
$p_y \exp(-\tilde{\ell}_{\log}(y, z; p) / \lambda) =
\mathrm{softmax}(z)_y^{1/\lambda} \, p_y^{1 - 1/\lambda}$. -/
theorem exp_neg_modifiedLogLossPointwise_div {p : PMF (Fin L)} {y : Fin L}
    (hp : 0 < p y) (z : Fin L → ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (p y).toReal * Real.exp (-modifiedLogLossPointwise p y z / lam) =
      (softmax z y).toReal ^ (1 / lam) * (p y).toReal ^ (1 - 1 / lam) := by
  have hq_pos : 0 < (softmax z y).toReal := softmax_toReal_pos z y
  have hp_pos : 0 < (p y).toReal := ENNReal.toReal_pos hp.ne' (p.apply_ne_top y)
  have hexp : Real.exp (-modifiedLogLossPointwise p y z / lam) =
      (softmax z y).toReal ^ (1 / lam) / (p y).toReal ^ (1 / lam) := by
    have harg : -modifiedLogLossPointwise p y z / lam =
        Real.log (softmax z y).toReal * (1 / lam) - Real.log (p y).toReal * (1 / lam) := by
      rw [modifiedLogLossPointwise_def, logLoss_def]
      field_simp [hlam]
      ring
    rw [harg, Real.exp_sub, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hp_pos]
  rw [hexp, div_eq_mul_inv, ← mul_assoc, mul_comm ((p y).toReal) _, mul_assoc]
  congr 1
  have hp1 : (p y).toReal = (p y).toReal ^ (1 : ℝ) := (Real.rpow_one _).symm
  nth_rw 1 [hp1]
  rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_add hp_pos, sub_eq_add_neg]

/-- Fiber expectation equals the skewed Bhattacharyya coefficient
$C_{1/\lambda}(\eta(x) \Vert \eta^\star(x))$ (Appendix C, line 25). -/
theorem sum_eta_mul_exp_neg_modifiedLogLoss_div {X : Type*} {ηStar : X → PMF (Fin L)}
    (hη_pos : ∀ x y, 0 < ηStar x y) (h : X → Fin L → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    (∑ y : Fin L, (ηStar x y).toReal * Real.exp (-modifiedLogLoss ηStar h y x / lam)) =
      pmfSkewedBhattacharyyaCoeff (1 / lam) (modelPosterior h x) (ηStar x) := by
  rw [pmfSkewedBhattacharyyaCoeff_def, modelPosterior_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [modifiedLogLoss_def, exp_neg_modifiedLogLossPointwise_div (hη_pos x y) (h x) hlam]

/-- **Theorem 5**: under
$\tilde{\ell}_{\log}$ and $\lambda \ne 0$, the joint ideal density ratio equals
$\rho_{\mathrm{j}}(x) = Z_{\mathrm{j}}^{-1} C_{1/\lambda}(\eta(x) \Vert \eta^\star(x))$. -/
theorem jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff {X : Type*} [MeasurableSpace X]
    (P_x : Measure X) {ηStar : X → PMF (Fin L)} (hη_pos : ∀ x y, 0 < ηStar x y)
    (h : X → Fin L → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (x : X) :
    jointDensityRatio P_x (modifiedLogLoss ηStar h) id ηStar lam x =
      (jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam)⁻¹ *
        pmfSkewedBhattacharyyaCoeff (1 / lam) (modelPosterior h x) (ηStar x) := by
  rw [jointDensityRatio_def]
  congr 1
  simpa only [id_eq] using sum_eta_mul_exp_neg_modifiedLogLoss_div hη_pos h hlam x

/-- **Theorem 5**: for $\lambda > 1$,
$\tau > 0$, and $Z_{\mathrm{j}} > 0$, thresholding the joint ideal density ratio at $\tau$ is
identical to thresholding the skewed Bhattacharyya divergence
$\mathcal{B}_{1 - 1/\lambda}(\eta^\star(x) \Vert \eta(x))$ at
$\kappa_{\mathrm{j}} = -\log(Z_{\mathrm{j}}\,\tau)$. -/
theorem jointDRRejector_modifiedLogLoss_eq_bhattaDiv {X : Type*} [MeasurableSpace X]
    (P_x : Measure X) {ηStar : X → PMF (Fin L)} (hη_pos : ∀ x y, 0 < ηStar x y)
    (h : X → Fin L → ℝ) {lam : ℝ} (hlam : 1 < lam)
    {τ : ℝ} (hτ : 0 < τ)
    (hZj : 0 < jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam)
    (x : X) :
    jointDRRejector P_x (modifiedLogLoss ηStar h) id ηStar lam τ x =
      upperThresholdRejector
        (fun x' ↦ pmfSkewedBhattacharyyaDiv (1 - 1 / lam) (ηStar x') (modelPosterior h x'))
        (-Real.log (jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam * τ))
        x := by
  have hlam0 : lam ≠ 0 := by linarith
  have hc_pos : 0 < pmfSkewedBhattacharyyaCoeff (1 - 1 / lam) (ηStar x) (modelPosterior h x) :=
    pmfSkewedBhattacharyyaCoeff_pos_of_pos (ηStar x) (modelPosterior h x) (modelPosterior_pos h x)
  have hZt_pos :
      0 < jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam * τ :=
    mul_pos hZj hτ
  refine Bool.eq_iff_iff.2 ?_
  rw [jointDRRejector_def, thresholdRejector_eq_true,
    jointDensityRatio_modifiedLogLoss_eq_bhattaCoeff P_x hη_pos h hlam0 x,
    ← pmfSkewedBhattacharyyaCoeff_one_sub (1 / lam) (ηStar x) (modelPosterior h x),
    upperThresholdRejector_eq_true, pmfSkewedBhattacharyyaDiv_def, neg_le_neg_iff]
  calc
    (jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam)⁻¹ *
        pmfSkewedBhattacharyyaCoeff (1 - 1 / lam) (ηStar x) (modelPosterior h x) ≤ τ
      ↔ pmfSkewedBhattacharyyaCoeff (1 - 1 / lam) (ηStar x) (modelPosterior h x) ≤
          jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam * τ := by
        rw [← mul_le_mul_iff_of_pos_left hZj, ← mul_assoc, mul_inv_cancel₀ hZj.ne', one_mul]
    _ ↔ Real.log (pmfSkewedBhattacharyyaCoeff (1 - 1 / lam) (ηStar x) (modelPosterior h x)) ≤
          Real.log (jointPartition (jointMeasure P_x ηStar) (modifiedLogLoss ηStar h) id lam * τ) :=
        (Real.log_le_log_iff hc_pos hZt_pos).symm

end ConnectBhattacharyya

/-! ### 3. Marginal KL-Divergence Rejector and Bhattacharyya–KL Ordering -/

section ConnectKLAndComparison

variable {L : ℕ} [NeZero L]

/-- **Corollary 1 (`\label{cor:connect_kl}`, density ratio)**: under $\tilde{\ell}_{\log}$, the
marginal ideal density ratio is
$\rho(x) = Z^{-1} \exp(-\lambda^{-1} \mathrm{KL}(\eta^\star(x) \Vert \eta(x)))$. -/
theorem marginalDensityRatio_modifiedLogLoss_eq {X : Type*} [MeasurableSpace X]
    (P_x : Measure X) (ηStar : X → PMF (Fin L)) (h : X → Fin L → ℝ) (lam : ℝ) (x : X) :
    marginalDensityRatio P_x (modifiedLogLoss ηStar h) id ηStar lam x =
      (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam)⁻¹ *
        Real.exp (-(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) := by
  rw [marginalDensityRatio_def, condRisk_modifiedLogLoss_eq_pmfKLDiv]
  congr 2
  ring

/-- **Corollary 1**: for $\lambda > 0$, $\tau > 0$, and $Z > 0$,
thresholding the marginal ideal density ratio under $\tilde{\ell}_{\log}$ at $\tau$ coincides with
constant-threshold KL rejection $\mathrm{KL}(\eta^\star(x) \Vert \eta(x)) \ge \kappa$ where
$\kappa = -\lambda \log(Z\,\tau)$. -/
theorem marginalDRRejector_modifiedLogLoss_eq_klDiv {X : Type*} [MeasurableSpace X]
    (P_x : Measure X) (ηStar : X → PMF (Fin L)) (h : X → Fin L → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {τ : ℝ} (hτ : 0 < τ)
    (hZ : 0 < marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam) (x : X) :
    marginalDRRejector P_x (modifiedLogLoss ηStar h) id ηStar lam τ x =
      upperThresholdRejector
        (fun x' ↦ pmfKLDiv (ηStar x') (modelPosterior h x'))
        (-lam * Real.log (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ))
        x := by
  have hZt_pos :
      0 < marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ :=
    mul_pos hZ hτ
  refine Bool.eq_iff_iff.2 ?_
  rw [marginalDRRejector_def, thresholdRejector_eq_true,
    marginalDensityRatio_modifiedLogLoss_eq, upperThresholdRejector_eq_true]
  calc
    (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam)⁻¹ *
        Real.exp (-(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) ≤ τ
      ↔ Real.exp (-(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) ≤
          marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ := by
        rw [← mul_le_mul_iff_of_pos_left hZ, ← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
    _ ↔ -(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x) ≤
          Real.log (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ) := by
        constructor
        · intro hle
          rw [← Real.log_exp (-(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x))]
          exact Real.log_le_log (Real.exp_pos _) hle
        · intro hle
          rw [← Real.exp_log hZt_pos]
          exact Real.exp_le_exp.2 hle
    _ ↔ -lam * Real.log (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ) ≤
          pmfKLDiv (ηStar x) (modelPosterior h x) := by
        constructor
        · intro hle
          have hmul := mul_le_mul_of_nonneg_left hle hlam.le
          have hsimp : lam * (-(1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) =
              -pmfKLDiv (ηStar x) (modelPosterior h x) := by
            field_simp [hlam.ne']
          linarith
        · intro hge
          have hinv_pos : 0 < lam⁻¹ := inv_pos.2 hlam
          have hmul := mul_le_mul_of_nonneg_left hge hinv_pos.le
          have hsimp : lam⁻¹ * (-lam *
              Real.log (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ)) =
              -Real.log (marginalPartition P_x (modifiedLogLoss ηStar h) id ηStar lam * τ) := by
            field_simp [hlam.ne']
          have hsimp2 : lam⁻¹ * pmfKLDiv (ηStar x) (modelPosterior h x) =
              (1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x) := by
            rw [one_div]
          linarith

omit [NeZero L] in
/-- **Lemma 2 (`\label{lem:bhatta_kl_connect}`, divergence bound)**: for $\lambda > 1$ and any
$p, q \in \triangle([L])$ with full support on $q$,
$\mathcal{B}_{1 - 1/\lambda}(p \Vert q) \le \lambda^{-1}\mathrm{KL}(p \Vert q)$. -/
theorem bhattaDiv_le_inv_mul_klDiv {lam : ℝ} (hlam : 1 < lam)
    {p q : PMF (Fin L)} (hq : ∀ y, 0 < q y) :
    pmfSkewedBhattacharyyaDiv (1 - 1 / lam) p q ≤ (1 / lam) * pmfKLDiv p q := by
  have hlam_pos : 0 < lam := by linarith
  have hinv_pos : 0 < 1 / lam := div_pos zero_lt_one hlam_pos
  have hinv_lt1 : 1 / lam < 1 := (div_lt_one hlam_pos).2 hlam
  have hβ₀ : 0 < 1 - 1 / lam := sub_pos.2 hinv_lt1
  have hβ₁ : 1 - 1 / lam < 1 := sub_lt_self 1 hinv_pos
  have h := InformationTheory.pmfSkewedBhattacharyyaDiv_le_mul_toReal_klDiv (p := p) hβ₀ hβ₁ hq
  rw [sub_sub_cancel, ← pmfKLDiv_eq_toReal_klDiv hq] at h
  exact h

/-- **Lemma 2 (`\label{lem:bhatta_kl_connect}`, normalization-free rejector ordering)**: for
$\lambda > 1$ and any divergence threshold $\kappa \in \mathbb{R}$, the Bhattacharyya-thresholded
joint rejector is pointwise less aggressive than the KL-thresholded marginal rejector:
$r_{\mathrm{j}}^{\mathrm{(dr)}}(x; \kappa) \le r^{\mathrm{(dr)}}(x; \lambda \kappa)$. -/
theorem jointDRRejector_le_marginalDRRejector_bhatta_kl {X : Type*}
    (ηStar : X → PMF (Fin L)) (h : X → Fin L → ℝ)
    {lam : ℝ} (hlam : 1 < lam) (κ : ℝ) (x : X) :
    upperThresholdRejector
        (fun x' ↦ pmfSkewedBhattacharyyaDiv (1 - 1 / lam) (ηStar x') (modelPosterior h x'))
        κ x ≤
      upperThresholdRejector
        (fun x' ↦ pmfKLDiv (ηStar x') (modelPosterior h x')) (lam * κ) x := by
  have hlam_pos : 0 < lam := by linarith
  rw [Bool.le_iff_imp]
  intro hrej
  rw [upperThresholdRejector_eq_true] at hrej ⊢
  have hdiv := bhattaDiv_le_inv_mul_klDiv hlam (modelPosterior_pos h x) (p := ηStar x)
  have hmul : lam * κ ≤ lam * ((1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) :=
    mul_le_mul_of_nonneg_left (hrej.trans hdiv) hlam_pos.le
  have hsimp : lam * ((1 / lam) * pmfKLDiv (ηStar x) (modelPosterior h x)) =
      pmfKLDiv (ηStar x) (modelPosterior h x) := by
    field_simp [hlam_pos.ne']
  linarith

/-- Concrete non-vacuity witness on $\mathcal{X} = \mathrm{Bool}$, $\mathcal{Y} = \mathrm{Fin}\,2$,
$\lambda = 2$, and $\kappa = \frac{1}{5}\log 3$: on a non-degenerate query $x = \mathrm{true}$,
the skewed Bhattacharyya divergence is strictly positive and strictly smaller than
$\lambda^{-1}\mathrm{KL}$, and the marginal KL rejector rejects while the joint Bhattacharyya
rejector accepts. -/
theorem exists_nontrivial_rejection_bhatta_strict_lt_kl :
    ∃ (ηStar : Bool → PMF (Fin 2)) (h : Bool → Fin 2 → ℝ) (κ : ℝ),
      0 < pmfSkewedBhattacharyyaDiv (1 - 1 / (2 : ℝ)) (ηStar true) (modelPosterior h true) ∧
      pmfSkewedBhattacharyyaDiv (1 - 1 / (2 : ℝ)) (ηStar true) (modelPosterior h true) <
        (1 / (2 : ℝ)) * pmfKLDiv (ηStar true) (modelPosterior h true) ∧
      upperThresholdRejector
          (fun x' ↦ pmfSkewedBhattacharyyaDiv (1 - 1 / (2 : ℝ)) (ηStar x') (modelPosterior h x'))
          κ true = false ∧
      upperThresholdRejector
          (fun x' ↦ pmfKLDiv (ηStar x') (modelPosterior h x')) ((2 : ℝ) * κ) true = true := by
  let pTrue : PMF (Fin 2) :=
    ⟨fun i : Fin 2 ↦ if i = 0 then ((1 / 4 : ℝ≥0) : ℝ≥0∞) else ((3 / 4 : ℝ≥0) : ℝ≥0∞), by
      convert hasSum_fintype _
      rw [Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero]
      rw [← ENNReal.coe_add]
      norm_num⟩
  let ηStar : Bool → PMF (Fin 2) := fun _ ↦ pTrue
  let h : Bool → Fin 2 → ℝ := fun _ i ↦ if i = 0 then Real.log 3 else 0
  have hp0 : (pTrue 0).toReal = 1 / 4 := by
    change (((1 / 4 : ℝ≥0) : ℝ≥0∞)).toReal = 1 / 4
    norm_num
  have hp1 : (pTrue 1).toReal = 3 / 4 := by
    change (((3 / 4 : ℝ≥0) : ℝ≥0∞)).toReal = 3 / 4
    norm_num
  have hq0 : (modelPosterior h true 0).toReal = 3 / 4 := by
    rw [modelPosterior_def, softmax_apply_toReal, Fin.sum_univ_two]
    simp only [h, ↓reduceIte, Fin.isValue, one_ne_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_zero]
    norm_num
  have hq1 : (modelPosterior h true 1).toReal = 1 / 4 := by
    rw [modelPosterior_def, softmax_apply_toReal, Fin.sum_univ_two]
    simp only [h, ↓reduceIte, Fin.isValue, one_ne_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3),
      Real.exp_zero]
    norm_num
  have hbhatta :
      pmfSkewedBhattacharyyaDiv (1 - 1 / (2 : ℝ)) (ηStar true) (modelPosterior h true) =
        -Real.log (Real.sqrt 3 / 2) := by
    rw [pmfSkewedBhattacharyyaDiv_def, pmfSkewedBhattacharyyaCoeff_def, Fin.sum_univ_two]
    dsimp only [ηStar]
    rw [hp0, hp1, hq0, hq1]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    simp_rw [hhalf, ← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have h1 : (1 / 4 : ℝ) * (3 / 4) = 3 / 16 := by norm_num
    have h2 : (3 / 4 : ℝ) * (1 / 4) = 3 / 16 := by norm_num
    rw [h1, h2, Real.sqrt_div (by norm_num)]
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h16]
    ring_nf
  have hkl : pmfKLDiv (ηStar true) (modelPosterior h true) = (1 / 2 : ℝ) * Real.log 3 := by
    rw [pmfKLDiv_def, Fin.sum_univ_two]
    dsimp only [ηStar]
    rw [hp0, hp1, hq0, hq1]
    have hdiv0 : (1 / 4 : ℝ) / (3 / 4) = 3⁻¹ := by norm_num
    have hdiv1 : (3 / 4 : ℝ) / (1 / 4) = 3 := by norm_num
    rw [hdiv0, hdiv1, Real.log_inv]
    ring
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hbhatta_lt_fifth : -Real.log (Real.sqrt 3 / 2) < (1 / 5 : ℝ) * Real.log 3 := by
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hlog_half : Real.log (Real.sqrt 3 / 2) = (1 / 2 : ℝ) * Real.log 3 - Real.log 2 := by
      rw [Real.log_div hsqrt_pos.ne' (by norm_num), Real.sqrt_eq_rpow,
        Real.log_rpow (by norm_num)]
    have hlog_cmp : 11 * Real.log 2 < 7 * Real.log 3 := by
      have h1 : (11 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (11 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      have h2 : (7 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (7 : ℕ)) := by
        rw [Real.log_pow]; norm_num
      rw [h1, h2]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  refine ⟨ηStar, h, (1 / 5 : ℝ) * Real.log 3, ?_, ?_, ?_, ?_⟩
  · rw [hbhatta, neg_pos]
    refine Real.log_neg (by positivity) ?_
    have hsqrt : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [hbhatta, hkl]
    linarith
  · rw [Bool.eq_false_iff, ne_eq, upperThresholdRejector_eq_true, not_le, hbhatta]
    exact hbhatta_lt_fifth
  · rw [upperThresholdRejector_eq_true, hkl]
    linarith

end ConnectKLAndComparison

end Papers.arxiv_2505_05273
