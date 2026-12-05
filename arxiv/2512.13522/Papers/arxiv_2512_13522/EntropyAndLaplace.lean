module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Frédéric Blondeel, Lorenzo Pareschi, and Giovanni Samaey, "Collective Annealing by Switching
Temperatures: a Boltzmann-type framework", arXiv:2512.13522, https://arxiv.org/abs/2512.13522.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
public import Papers.arxiv_2512_13522.KineticOperators
public import TauCeti.InformationTheory.KullbackLeibler.Pinsker

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Shannon–Boltzmann Entropy Dissipation and Zero-Temperature Laplace Principle

This module formalizes Section 3.1.1 ("Entropy structure of the exploration operator") of
Blondeel, Pareschi, and Samaey (*Collective Annealing by Switching Temperatures: a Boltzmann-type
framework*, `arXiv:2512.13522v2`):

1. **Zero-temperature Laplace principle for probability densities (Eq. (3.1))**:
   `Papers.«arxiv-2512.13522».laplacePrinciple_density` establishes
   $\lim_{T \to 0^+} (-T \log \int_{\mathbb{R}^d} g(x)\exp(-\mathcal{F}(x)/T)\,dx) =
   \inf_{x \in \mathrm{supp}(g)} \mathcal{F}(x)$ for any continuous probability density $g$ on
   $\mathbb{R}^d$ and continuous objective $\mathcal{F}$ bounded below on $\mathrm{supp}(g)$.
2. **Shannon–Boltzmann relative entropy (Eq. (3.2))**:
   `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy` defines
   $H(f \mid f^\infty_{\mathcal{F}}) =
   \int_{\Omega} f(x, T)\log(f(x, T)/f^\infty_{\mathcal{F}}(x, T))\,d\Omega$
   and `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_eq_toReal_klDiv` identifies it with the
   real-valued Kullback–Leibler divergence `(InformationTheory.klDiv μ ν).toReal` on $\Omega$,
   yielding nonnegativity (`Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_nonneg`).
3. **Entropy production integrand and Fisher dissipation (Eq. (3.3), Theorem 3.1 / Eq. (3.4))**:
   `Papers.«arxiv-2512.13522».entropyProductionIntegrand`
   ($h(x, y) = (x - y)(\log x - \log y) \ge 0$) and
   `Papers.«arxiv-2512.13522».fisherEntropyDissipation` ($I_{\mathcal{F}}[f] \ge 0$), the exact
   symmetrized weak-form dissipation identity
   `Papers.«arxiv-2512.13522».explorationWeakSymm_log_ratio_eq_neg_fisher`
   ($\langle \mathcal{L}(f), \log(f/f^\infty) \rangle_{\Omega} = -I_{\mathcal{F}}[f]$), its
   specialization to fiberwise Boltzmann–Gibbs equilibria
   (`Papers.«arxiv-2512.13522».explorationWeakSymm_fiberGibbs_log_ratio_eq_neg_fisher`), and the
   entropy dissipation theorem
   `Papers.«arxiv-2512.13522».hasDerivAt_shannonBoltzmannEntropy_eq_neg_fisher`.
4. **Grönwall exponential decay and Csiszár–Kullback $L^1$ convergence (Eq. (3.7))**:
   differential inequality `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_le_exp_mul`
   ($H(t) \le H(0) e^{-\omega t}$), the Csiszár–Kullback–Pinsker $L^1$ bound
   `Papers.«arxiv-2512.13522».l1_dist_sq_le_two_mul_shannonBoltzmannEntropy`
   ($\|f - f^\infty\|_{L^1(\Omega)}^2 \le 2 H(f \mid f^\infty)$), and exponential $L^1$
   convergence `Papers.«arxiv-2512.13522».tendsto_l1_dist_zero_of_exp_entropy_decay`.
5. **Time-dependent cooling asymptotic rates (Remark 3.1, Eqs. (3.8)–(3.9))**:
   verification that $T(t) = t^{-1}$ satisfies $\lim_{t \to \infty} T'(t)/T(t)^2 = -1 \ne 0$
   (`Papers.«arxiv-2512.13522».tendsto_inv_t_deriv_div_sq`), whereas the inverse-logarithmic
   schedule $T(t) = (\log t)^{-1}$ satisfies $\lim_{t \to \infty} T'(t)/T(t)^2 = 0$
   (`Papers.«arxiv-2512.13522».tendsto_inv_log_deriv_div_sq`).

## Main declarations

* `Papers.«arxiv-2512.13522».laplacePrinciple_density`.
* `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy`,
  `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_def`,
  `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_eq_toReal_klDiv`,
  `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_nonneg`.
* `Papers.«arxiv-2512.13522».entropyProductionIntegrand`,
  `Papers.«arxiv-2512.13522».entropyProductionIntegrand_def`,
  `Papers.«arxiv-2512.13522».entropyProductionIntegrand_apply`,
  `Papers.«arxiv-2512.13522».entropyProductionIntegrand_nonneg`,
  `Papers.«arxiv-2512.13522».entropyProductionIntegrand_eq_zero_iff`,
  `Papers.«arxiv-2512.13522».entropyProductionIntegrand_pos`.
* `Papers.«arxiv-2512.13522».fisherEntropyDissipation`,
  `Papers.«arxiv-2512.13522».fisherEntropyDissipation_def`,
  `Papers.«arxiv-2512.13522».fisherEntropyDissipation_nonneg`,
  `Papers.«arxiv-2512.13522».explorationWeakSymm_log_ratio_eq_neg_fisher`,
  `Papers.«arxiv-2512.13522».explorationWeakSymm_fiberGibbs_log_ratio_eq_neg_fisher`,
  `Papers.«arxiv-2512.13522».hasDerivAt_shannonBoltzmannEntropy_eq_neg_fisher`,
  `Papers.«arxiv-2512.13522».exists_counterexample_eq_SAentr_long`.
* `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_le_exp_mul`,
  `Papers.«arxiv-2512.13522».l1_dist_sq_le_two_mul_shannonBoltzmannEntropy`,
  `Papers.«arxiv-2512.13522».tendsto_l1_dist_zero_of_exp_entropy_decay`,
  `Papers.«arxiv-2512.13522».tendsto_l1_dist_zero_of_entropy_dissipation`.
* `Papers.«arxiv-2512.13522».hasDerivAt_inv_t`, `Papers.«arxiv-2512.13522».inv_t_deriv_div_sq`,
  `Papers.«arxiv-2512.13522».tendsto_inv_t_deriv_div_sq`,
  `Papers.«arxiv-2512.13522».hasDerivAt_inv_log`,
  `Papers.«arxiv-2512.13522».inv_log_deriv_div_sq`,
  `Papers.«arxiv-2512.13522».tendsto_inv_log_deriv_div_sq`.

## Source correspondence

* `main.tex` (`arXiv:2512.13522v2`, Section 3.1.1):
  * Eq. (3.1): `Papers.«arxiv-2512.13522».laplacePrinciple_density`.
  * Eq. (3.2): `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy`,
    `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_eq_toReal_klDiv`,
    `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_nonneg`.
  * Eq. (3.3): `Papers.«arxiv-2512.13522».entropyProductionIntegrand`,
    `Papers.«arxiv-2512.13522».entropyProductionIntegrand_nonneg`,
    `Papers.«arxiv-2512.13522».explorationWeakSymm_log_ratio_eq_neg_fisher`,
    `Papers.«arxiv-2512.13522».explorationWeakSymm_fiberGibbs_log_ratio_eq_neg_fisher`,
    `Papers.«arxiv-2512.13522».exists_counterexample_eq_SAentr_long`.
  * Theorem 3.1 (Eqs. (3.4)–(3.5)): `Papers.«arxiv-2512.13522».fisherEntropyDissipation`,
    `Papers.«arxiv-2512.13522».fisherEntropyDissipation_nonneg`,
    `Papers.«arxiv-2512.13522».hasDerivAt_shannonBoltzmannEntropy_eq_neg_fisher`.
  * Eq. (3.7) and Csiszár–Kullback $L^1$ convergence:
    `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_le_exp_mul`,
    `Papers.«arxiv-2512.13522».l1_dist_sq_le_two_mul_shannonBoltzmannEntropy`,
    `Papers.«arxiv-2512.13522».tendsto_l1_dist_zero_of_exp_entropy_decay`,
    `Papers.«arxiv-2512.13522».tendsto_l1_dist_zero_of_entropy_dissipation`.
  * Remark 3.1 (Eqs. (3.8)–(3.9)):
    `Papers.«arxiv-2512.13522».hasDerivAt_inv_t`, `Papers.«arxiv-2512.13522».inv_t_deriv_div_sq`,
    `Papers.«arxiv-2512.13522».tendsto_inv_t_deriv_div_sq`,
    `Papers.«arxiv-2512.13522».hasDerivAt_inv_log`,
    `Papers.«arxiv-2512.13522».inv_log_deriv_div_sq`,
    `Papers.«arxiv-2512.13522».tendsto_inv_log_deriv_div_sq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2512_13522

/-! ### 1. Zero-temperature Laplace principle for probability densities -/

section LaplacePrinciple

/-- **Zero-temperature Laplace principle for probability densities**:
for any continuous probability density $g : \mathbb{R}^d \to \mathbb{R}$ ($g \ge 0$, $\int g = 1$)
and continuous objective $\mathcal{F} : \mathbb{R}^d \to \mathbb{R}$ bounded below on
$\mathrm{supp}(g)$,
$$\lim_{T \to 0^+} -T \log \left(\int_{\mathbb{R}^d} g(x)\exp(-\mathcal{F}(x)/T)\,dx\right)
  = \inf_{x \in \mathrm{supp}(g)} \mathcal{F}(x).$$ -/
theorem laplacePrinciple_density {d : ℕ}
    {g F : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) (hg0 : ∀ x, 0 ≤ g x)
    (hg1 : ∫ x, g x = 1) (hF : Continuous F) (hbdd : BddBelow (F '' Function.support g)) :
    Tendsto (fun T : ℝ ↦ -T * Real.log (∫ x, g x * gibbsWeight F x T))
      (𝓝[>] 0) (𝓝 (sInf (F '' Function.support g))) := by
  set m : ℝ := sInf (F '' Function.support g)
  have hg_int : Integrable g volume := by
    by_contra hnot
    exact zero_ne_one ((integral_undef hnot).symm.trans hg1)
  have hS_ne : (Function.support g).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : g = 0 := Function.support_eq_empty_iff.mp h
    have hint0 : ∫ x, g x = 0 := by simp [h0]
    exact zero_ne_one (hint0.symm.trans hg1)
  have hint_T : ∀ {T : ℝ}, 0 < T →
      Integrable (fun x ↦ g x * gibbsWeight F x T) volume := by
    intro T hT
    refine (hg_int.const_mul (Real.exp (-(m / T)))).mono' ?_ ?_
    · exact (hg.mul (Real.continuous_exp.comp ((hF.div_const T).neg))).aestronglyMeasurable
    · refine Eventually.of_forall fun x ↦ ?_
      have hnn : 0 ≤ g x * gibbsWeight F x T := mul_nonneg (hg0 x) (gibbsWeight_pos F x T).le
      rw [Real.norm_of_nonneg hnn]
      by_cases hx : x ∈ Function.support g
      · have hm_le : m ≤ F x := csInf_le hbdd ⟨x, hx, rfl⟩
        have hexp : gibbsWeight F x T ≤ Real.exp (-(m / T)) := by
          rw [gibbsWeight_apply]
          exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hm_le hT.le))
        calc g x * gibbsWeight F x T
            ≤ g x * Real.exp (-(m / T)) := mul_le_mul_of_nonneg_left hexp (hg0 x)
          _ = Real.exp (-(m / T)) * g x := mul_comm _ _
      · have hgx0 : g x = 0 := Function.notMem_support.mp hx
        simp [hgx0]
  have hupper_I : ∀ {T : ℝ}, 0 < T →
      ∫ x, g x * gibbsWeight F x T ≤ Real.exp (-(m / T)) := by
    intro T hT
    calc ∫ x, g x * gibbsWeight F x T
        ≤ ∫ x, Real.exp (-(m / T)) * g x := by
          refine integral_mono (hint_T hT) (hg_int.const_mul _) fun x ↦ ?_
          by_cases hx : x ∈ Function.support g
          · have hm_le : m ≤ F x := csInf_le hbdd ⟨x, hx, rfl⟩
            have hexp : gibbsWeight F x T ≤ Real.exp (-(m / T)) := by
              rw [gibbsWeight_apply]
              exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hm_le hT.le))
            calc g x * gibbsWeight F x T
                ≤ g x * Real.exp (-(m / T)) := mul_le_mul_of_nonneg_left hexp (hg0 x)
              _ = Real.exp (-(m / T)) * g x := mul_comm _ _
          · have hgx0 : g x = 0 := Function.notMem_support.mp hx
            simp [hgx0]
      _ = Real.exp (-(m / T)) * ∫ x, g x := integral_const_mul _ _
      _ = Real.exp (-(m / T)) := by rw [hg1, mul_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ :=
    (csInf_lt_iff hbdd (hS_ne.image F)).mp (by linarith : m < m + ε / 4)
  have hgx₀ : 0 < g x₀ := (hg0 x₀).lt_of_ne' (Function.mem_support.mp hx₀)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.continuousAt_iff.mp hg.continuousAt (g x₀ / 2) (half_pos hgx₀)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    Metric.continuousAt_iff.mp hF.continuousAt (ε / 4) (by positivity)
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume x₀ hr_pos).ne'
      (measure_ball_lt_top (x := x₀) (r := r)).ne
  set c : ℝ := volume.real B * (g x₀ / 2)
  have hc_pos : 0 < c := mul_pos hB_pos (half_pos hgx₀)
  set δ : ℝ := (ε / 2) / (|Real.log c| + 1)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with T hT
  have hT_pos : 0 < T := hT.1
  have hlow_I : c * Real.exp (-((m + ε / 2) / T)) ≤ ∫ x, g x * gibbsWeight F x T := by
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) ↦ (g x₀ / 2) * Real.exp (-((m + ε / 2) / T)))
        B volume :=
      integrableOn_const (hs := (measure_ball_lt_top (x := x₀) (r := r)).ne)
    calc c * Real.exp (-((m + ε / 2) / T))
        = volume.real B * ((g x₀ / 2) * Real.exp (-((m + ε / 2) / T))) := by
          dsimp only [c]; ring
      _ = ∫ _ in B, (g x₀ / 2) * Real.exp (-((m + ε / 2) / T)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, g x * gibbsWeight F x T := by
          refine setIntegral_mono_on hconst_int (hint_T hT_pos).integrableOn
            measurableSet_ball fun x hx ↦ ?_
          have hdist : dist x x₀ < r := hx
          have hg_low : g x₀ / 2 ≤ g x := by
            have h1 := hr₁ (hdist.trans_le (min_le_left r₁ r₂))
            rw [Real.dist_eq, abs_lt] at h1
            linarith
          have hF_high : F x ≤ m + ε / 2 := by
            have h2 := hr₂ (hdist.trans_le (min_le_right r₁ r₂))
            rw [Real.dist_eq, abs_lt] at h2
            linarith
          have hexp_low : Real.exp (-((m + ε / 2) / T)) ≤ gibbsWeight F x T := by
            rw [gibbsWeight_apply]
            exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hF_high hT_pos.le))
          exact mul_le_mul hg_low hexp_low (Real.exp_pos _).le (hg0 x)
      _ ≤ ∫ x, g x * gibbsWeight F x T :=
          setIntegral_le_integral (hint_T hT_pos)
            (Eventually.of_forall fun x ↦ mul_nonneg (hg0 x) (gibbsWeight_pos F x T).le)
  have hI_pos : 0 < ∫ x, g x * gibbsWeight F x T :=
    lt_of_lt_of_le (mul_pos hc_pos (Real.exp_pos _)) hlow_I
  have hlog_low : Real.log c - (m + ε / 2) / T ≤ Real.log (∫ x, g x * gibbsWeight F x T) := by
    have h1 := Real.log_le_log (mul_pos hc_pos (Real.exp_pos _)) hlow_I
    rwa [Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← sub_eq_add_neg] at h1
  have hlog_high : Real.log (∫ x, g x * gibbsWeight F x T) ≤ -(m / T) := by
    have h1 := Real.log_le_log hI_pos (hupper_I hT_pos)
    rwa [Real.log_exp] at h1
  have hm_le : m ≤ -T * Real.log (∫ x, g x * gibbsWeight F x T) := by
    have h1 := mul_le_mul_of_nonpos_left hlog_high (neg_nonpos.mpr hT_pos.le)
    have h2 : -T * -(m / T) = m := by field_simp [hT_pos.ne']
    linarith
  have hm_high : -T * Real.log (∫ x, g x * gibbsWeight F x T) ≤ -T * Real.log c + m + ε / 2 := by
    have h1 := mul_le_mul_of_nonpos_left hlog_low (neg_nonpos.mpr hT_pos.le)
    have h2 : -T * (Real.log c - (m + ε / 2) / T) = -T * Real.log c + m + ε / 2 := by
      field_simp [hT_pos.ne']; ring
    linarith
  have hTlogc : |-T * Real.log c| < ε / 2 := by
    rw [abs_mul, abs_neg, abs_of_pos hT_pos]
    calc T * |Real.log c|
        ≤ T * (|Real.log c| + 1) := mul_le_mul_of_nonneg_left (by linarith) hT_pos.le
      _ < δ * (|Real.log c| + 1) := mul_lt_mul_of_pos_right hT.2 (by positivity)
      _ = ε / 2 := by dsimp only [δ]; field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [abs_lt.mp hTlogc]

end LaplacePrinciple

/-! ### 2. Shannon–Boltzmann relative entropy and Kullback–Leibler divergence -/

section ShannonBoltzmannEntropy

/-- **Shannon–Boltzmann relative entropy**:
$$H(f \mid f^\infty) :=
  \int_{\Omega} f(x, T)\log\left(\frac{f(x, T)}{f^\infty(x, T)}\right)\,d\Omega$$
over the extended phase space $\Omega = \mathbb{R}^d \times (0, \infty)$. -/
@[expose] def shannonBoltzmannEntropy {d : ℕ}
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  ∫ p in omegaPhase d, f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy`. -/
theorem shannonBoltzmannEntropy_def {d : ℕ}
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    shannonBoltzmannEntropy f fInf =
      ∫ p in omegaPhase d, f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2) := rfl

private lemma integrableOn_omegaPhase_of_integral_eq_one {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg1 : ∫ p in omegaPhase d, g p.1 p.2 = 1) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ g p.1 p.2)
      (omegaPhase d) volume := by
  by_contra hnot
  have h0 : ∫ p in omegaPhase d, g p.1 p.2 = 0 := integral_undef hnot
  exact zero_ne_one (h0.symm.trans hg1)

private lemma isProbabilityMeasure_omegaPhase_withDensity {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hg_nn : ∀ p ∈ omegaPhase d, 0 ≤ g p.1 p.2)
    (hg1 : ∫ p in omegaPhase d, g p.1 p.2 = 1) :
    IsProbabilityMeasure (((volume.prod volume).restrict (omegaPhase d)).withDensity
      (fun p ↦ ENNReal.ofReal (g p.1 p.2))) := by
  rw [← Measure.volume_eq_prod]
  have hg_int := integrableOn_omegaPhase_of_integral_eq_one hg1
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_mem (measurableSet_omegaPhase d)).mono hg_nn),
    hg1, ENNReal.ofReal_one]

private lemma omegaPhase_withDensity_ac {d : ℕ}
    {f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2) :
    (((volume.prod volume).restrict (omegaPhase d)).withDensity
        (fun p ↦ ENNReal.ofReal (f p.1 p.2))) ≪
      (((volume.prod volume).restrict (omegaPhase d)).withDensity
        (fun p ↦ ENNReal.ofReal (fInf p.1 p.2))) := by
  set ρ := (volume.prod volume).restrict (omegaPhase d)
  refine (withDensity_absolutelyContinuous ρ _).trans ?_
  refine withDensity_absolutelyContinuous' hfInf_meas.ennreal_ofReal.aemeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
  exact (ENNReal.ofReal_pos.mpr (hfInf_pos p hp)).ne'

private lemma omegaPhase_llr_ae_eq {d : ℕ}
    {f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2))
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hf_nn : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2)
    (hfInf1 : ∫ p in omegaPhase d, fInf p.1 p.2 = 1) :
    let ρ := (volume.prod volume).restrict (omegaPhase d)
    let μ := ρ.withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2))
    let ν := ρ.withDensity (fun p ↦ ENNReal.ofReal (fInf p.1 p.2))
    llr μ ν =ᵐ[μ] fun p ↦ Real.log (f p.1 p.2 / fInf p.1 p.2) := by
  intro ρ μ ν
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_omegaPhase_withDensity (fun p hp ↦ (hfInf_pos p hp).le) hfInf1
  have hμρ : μ ≪ ρ := withDensity_absolutelyContinuous ρ _
  have hρν : ρ ≪ ν := by
    refine withDensity_absolutelyContinuous' hfInf_meas.ennreal_ofReal.aemeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    exact (ENNReal.ofReal_pos.mpr (hfInf_pos p hp)).ne'
  have h_rn_left : μ.rnDeriv ρ =ᵐ[ρ] fun p ↦ ENNReal.ofReal (f p.1 p.2) :=
    Measure.rnDeriv_withDensity ρ hf_meas.ennreal_ofReal
  have h_rn_right : ρ.rnDeriv ν =ᵐ[ρ] fun p ↦ (ENNReal.ofReal (fInf p.1 p.2))⁻¹ := by
    have h1 := Measure.rnDeriv_withDensity_right ρ ρ hfInf_meas.ennreal_ofReal.aemeasurable
      (by
        filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
        exact (ENNReal.ofReal_pos.mpr (hfInf_pos p hp)).ne')
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top.ne)
    filter_upwards [h1, Measure.rnDeriv_self ρ] with p hp1 hp2
    rw [hp1, hp2, mul_one]
  have h_chain_ν : μ.rnDeriv ρ * ρ.rnDeriv ν =ᵐ[ν] μ.rnDeriv ν :=
    Measure.rnDeriv_mul_rnDeriv hμρ
  have h_chain_ρ : μ.rnDeriv ρ * ρ.rnDeriv ν =ᵐ[ρ] μ.rnDeriv ν := hρν h_chain_ν
  have h_rn_ρ : μ.rnDeriv ν =ᵐ[ρ]
      fun p ↦ ENNReal.ofReal (f p.1 p.2) * (ENNReal.ofReal (fInf p.1 p.2))⁻¹ := by
    filter_upwards [h_chain_ρ, h_rn_left, h_rn_right] with p hc hl hr
    rw [← hc, Pi.mul_apply, hl, hr]
  have h_rn_μ : μ.rnDeriv ν =ᵐ[μ]
      fun p ↦ ENNReal.ofReal (f p.1 p.2) * (ENNReal.ofReal (fInf p.1 p.2))⁻¹ :=
    hμρ h_rn_ρ
  have h_mem_μ : ∀ᵐ p ∂μ, p ∈ omegaPhase d :=
    hμρ (ae_restrict_mem (measurableSet_omegaPhase d))
  filter_upwards [h_rn_μ, h_mem_μ] with p hp hmem
  change Real.log ((μ.rnDeriv ν p).toReal) = Real.log (f p.1 p.2 / fInf p.1 p.2)
  rw [hp, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (hf_nn p hmem), ENNReal.toReal_ofReal (hfInf_pos p hmem).le,
    div_eq_mul_inv]

/-- **Identification of Shannon–Boltzmann entropy with Kullback–Leibler divergence**: for
measurable probability densities $f, f^\infty$ on $\Omega = \mathbb{R}^d \times (0, \infty)$ with
$f \ge 0$, $f^\infty > 0$, $\int_\Omega f = \int_\Omega f^\infty = 1$, and
$f \log(f / f^\infty) \in L^1(\Omega)$, the Shannon–Boltzmann entropy equals
`(InformationTheory.klDiv μ ν).toReal` where $\mu = f\,\mathrm{Leb}|_\Omega$ and
$\nu = f^\infty\,\mathrm{Leb}|_\Omega$. -/
theorem shannonBoltzmannEntropy_eq_toReal_klDiv {d : ℕ}
    {f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2))
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hf_nn : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2)
    (hf1 : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hfInf1 : ∫ p in omegaPhase d, fInf p.1 p.2 = 1)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) volume) :
    let ρ := (volume.prod volume).restrict (omegaPhase d)
    let μ := ρ.withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2))
    let ν := ρ.withDensity (fun p ↦ ENNReal.ofReal (fInf p.1 p.2))
    shannonBoltzmannEntropy f fInf = (InformationTheory.klDiv μ ν).toReal := by
  intro ρ μ ν
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_omegaPhase_withDensity hf_nn hf1
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_omegaPhase_withDensity (fun p hp ↦ (hfInf_pos p hp).le) hfInf1
  have hμν : μ ≪ ν := omegaPhase_withDensity_ac hfInf_meas hfInf_pos
  have hllr := omegaPhase_llr_ae_eq hf_meas hfInf_meas hf_nn hfInf_pos hfInf1
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hint_μ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.log (f p.1 p.2 / fInf p.1 p.2)) μ := by
    rw [integrable_withDensity_iff_integrable_smul₀'
      hf_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_prod.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    rw [ENNReal.toReal_ofReal (hf_nn p hp), smul_eq_mul]
  have hint_llr : Integrable (llr μ ν) μ := hint_μ_prod.congr hllr.symm
  have hint_eq : ∫ p, llr μ ν p ∂μ = shannonBoltzmannEntropy f fInf := by
    rw [integral_congr_ae hllr,
      integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      shannonBoltzmannEntropy_def]
    change (∫ p in omegaPhase d, (ENNReal.ofReal (f p.1 p.2)).toReal •
        Real.log (f p.1 p.2 / fInf p.1 p.2) ∂(volume.prod volume)) =
      ∫ p in omegaPhase d, f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)
    rw [← Measure.volume_eq_prod]
    refine setIntegral_congr_ae (measurableSet_omegaPhase d) ?_
    filter_upwards with p hp
    rw [ENNReal.toReal_ofReal (hf_nn p hp), smul_eq_mul]
  have hnonneg : 0 ≤ shannonBoltzmannEntropy f fInf := by
    have h0 := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hμν hint_llr
    simp only [probReal_univ, add_sub_cancel_right] at h0
    linarith
  rw [InformationTheory.klDiv_of_ac_of_integrable hμν hint_llr,
    ENNReal.toReal_ofReal (by simp [probReal_univ, hint_eq, hnonneg])]
  simp [probReal_univ, hint_eq]

/-- **Gibbs inequality / nonnegativity of Shannon–Boltzmann relative entropy**: under the
hypotheses of `Papers.«arxiv-2512.13522».shannonBoltzmannEntropy_eq_toReal_klDiv`,
$0 \le H(f \mid f^\infty)$. -/
theorem shannonBoltzmannEntropy_nonneg {d : ℕ}
    {f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2))
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hf_nn : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2)
    (hf1 : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hfInf1 : ∫ p in omegaPhase d, fInf p.1 p.2 = 1)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) volume) :
    0 ≤ shannonBoltzmannEntropy f fInf := by
  rw [shannonBoltzmannEntropy_eq_toReal_klDiv hf_meas hfInf_meas hf_nn hfInf_pos hf1 hfInf1 hint]
  exact ENNReal.toReal_nonneg

end ShannonBoltzmannEntropy

/-! ### 3. Entropy production integrand, Fisher dissipation, and weak dissipation identity -/

section EntropyDissipation

/-- Relative entropy production integrand $h(x, y) = (x - y)(\log x - \log y)$. -/
@[expose] def entropyProductionIntegrand (x y : ℝ) : ℝ :=
  (x - y) * (Real.log x - Real.log y)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».entropyProductionIntegrand`. -/
theorem entropyProductionIntegrand_def (x y : ℝ) :
    entropyProductionIntegrand x y = (x - y) * (Real.log x - Real.log y) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2512.13522».entropyProductionIntegrand`. -/
@[simp, grind =]
theorem entropyProductionIntegrand_apply (x y : ℝ) :
    entropyProductionIntegrand x y = (x - y) * (Real.log x - Real.log y) := rfl

/-- Nonnegativity of `Papers.«arxiv-2512.13522».entropyProductionIntegrand` on $(0, \infty)^2$:
$h(x, y) = (x - y)(\log x - \log y) \ge 0$ for all $x, y > 0$. -/
theorem entropyProductionIntegrand_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 ≤ entropyProductionIntegrand x y := by
  rw [entropyProductionIntegrand_apply]
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      (sub_nonpos.mpr (Real.log_le_log hx hxy))
  · exact mul_nonneg (sub_nonneg.mpr hyx) (sub_nonneg.mpr (Real.log_le_log hy hyx))

/-- Characterization of the zero locus of `Papers.«arxiv-2512.13522».entropyProductionIntegrand`
on $(0, \infty)^2$: $h(x, y) = 0 \iff x = y$. -/
theorem entropyProductionIntegrand_eq_zero_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    entropyProductionIntegrand x y = 0 ↔ x = y := by
  rw [entropyProductionIntegrand_apply, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id fun hlog ↦ Real.log_injOn_pos hx hy hlog, fun h ↦ Or.inl h⟩

/-- Strict positivity of `Papers.«arxiv-2512.13522».entropyProductionIntegrand` for distinct
positive inputs $x \ne y$. -/
theorem entropyProductionIntegrand_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    0 < entropyProductionIntegrand x y :=
  (entropyProductionIntegrand_nonneg hx hy).lt_of_ne'
    (mt (entropyProductionIntegrand_eq_zero_iff hx hy).mp hne)

/-- **Fisher-type relative entropy dissipation functional**:
$$I_{\mathcal{F}}[f] = \frac{1}{2} \int_0^\infty \int_{\mathbb{R}^d} \int_{\mathbb{R}^d}
  \mathcal{B}_{\mathcal{F}}(x \to x', T)\,f^\infty(x, T)\,
  h\!\left(\frac{f(x', T)}{f^\infty(x', T)}, \frac{f(x, T)}{f^\infty(x, T)}\right)
  dx\,d\nu_T(\xi)\,dT,$$
where $x' = x + \eta(T)\,\xi$. -/
@[expose] def fisherEntropyDissipation {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
    (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) * fInf x T *
      entropyProductionIntegrand
        (f (explorationCandidate x T η ξ) T / fInf (explorationCandidate x T η ξ) T)
        (f x T / fInf x T)) ∂(ν T)

/-- Definitional unfolding of `Papers.«arxiv-2512.13522».fisherEntropyDissipation`. -/
theorem fisherEntropyDissipation_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    fisherEntropyDissipation F η ν f fInf =
      (1 / 2 : ℝ) * ∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
        (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) * fInf x T *
          entropyProductionIntegrand
            (f (explorationCandidate x T η ξ) T / fInf (explorationCandidate x T η ξ) T)
            (f x T / fInf x T)) ∂(ν T) := rfl

/-- **Nonnegativity of Fisher entropy dissipation**: whenever $f > 0$ and $f^\infty > 0$ on
$\Omega = \mathbb{R}^d \times (0, \infty)$, $0 \le I_{\mathcal{F}}[f]$. -/
theorem fisherEntropyDissipation_nonneg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hf_pos : ∀ x T, 0 < T → 0 < f x T)
    (hfInf_pos : ∀ x T, 0 < T → 0 < fInf x T) :
    0 ≤ fisherEntropyDissipation F η ν f fInf := by
  rw [fisherEntropyDissipation_def]
  refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun T hT ↦ ?_)
  refine integral_nonneg fun ξ ↦ integral_nonneg fun x ↦ ?_
  set x' := explorationCandidate x T η ξ
  have hB : 0 ≤ castAcceptProb F T x x' := (castAcceptProb_pos F T x x').le
  have hfInf : 0 ≤ fInf x T := (hfInf_pos x T hT).le
  have hh : 0 ≤ entropyProductionIntegrand (f x' T / fInf x' T) (f x T / fInf x T) :=
    entropyProductionIntegrand_nonneg
      (div_pos (hf_pos x' T hT) (hfInf_pos x' T hT))
      (div_pos (hf_pos x T hT) (hfInf_pos x T hT))
  exact mul_nonneg (mul_nonneg hB hfInf) hh

/-- **Symmetrized weak-form entropy dissipation identity**: under pointwise detailed balance
$\mathcal{B}_{\mathcal{F}}(x \to x', T) f^\infty(x, T) =
\mathcal{B}_{\mathcal{F}}(x' \to x, T) f^\infty(x', T)$
and positivity $f^\infty > 0$ on $\Omega = \mathbb{R}^d \times (0, \infty)$, pairing
`Papers.«arxiv-2512.13522».explorationWeakSymm` with
$\varphi(x, T) = \log(f(x, T)/f^\infty(x, T))$ yields $-I_{\mathcal{F}}[f]$. -/
theorem explorationWeakSymm_log_ratio_eq_neg_fisher {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hdb : ∀ x x' T, 0 < T →
      castAcceptProb F T x x' * fInf x T = castAcceptProb F T x' x * fInf x' T)
    (hfInf_pos : ∀ x T, 0 < T → 0 < fInf x T) :
    explorationWeakSymm F η ν f (fun x T ↦ Real.log (f x T / fInf x T)) =
      -fisherEntropyDissipation F η ν f fInf := by
  rw [explorationWeakSymm_def, fisherEntropyDissipation_def, ← mul_neg]
  congr 1
  rw [← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  set x' := explorationCandidate x T η ξ
  have hb : fInf x T ≠ 0 := (hfInf_pos x T hT).ne'
  have hb' : fInf x' T ≠ 0 := (hfInf_pos x' T hT).ne'
  have hbal : castAcceptProb F T x x' * fInf x T = castAcceptProb F T x' x * fInf x' T :=
    hdb x x' T hT
  have hflux : castAcceptProb F T x x' * f x T - castAcceptProb F T x' x * f x' T =
      -(castAcceptProb F T x x' * fInf x T * (f x' T / fInf x' T - f x T / fInf x T)) := by
    calc castAcceptProb F T x x' * f x T - castAcceptProb F T x' x * f x' T
        = (castAcceptProb F T x x' * fInf x T) * (f x T / fInf x T) -
            (castAcceptProb F T x' x * fInf x' T) * (f x' T / fInf x' T) := by
          field_simp [hb, hb']
      _ = (castAcceptProb F T x x' * fInf x T) * (f x T / fInf x T) -
            (castAcceptProb F T x x' * fInf x T) * (f x' T / fInf x' T) := by
          rw [hbal]
      _ = -(castAcceptProb F T x x' * fInf x T * (f x' T / fInf x' T - f x T / fInf x T)) := by
          ring
  rw [hflux, entropyProductionIntegrand_apply]
  ring

/-- **Symmetrized weak-form dissipation at fiberwise Boltzmann–Gibbs equilibrium**: specialization
of `Papers.«arxiv-2512.13522».explorationWeakSymm_log_ratio_eq_neg_fisher` to
$f^\infty = \mathrm{fiberGibbsEquilibrium}\ \mathcal{F}\ m$ for positive temperature marginal
$m(T) > 0$ and partition function $Z(T) > 0$. -/
theorem explorationWeakSymm_fiberGibbs_log_ratio_eq_neg_fisher {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (m : ℝ → ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (hm : ∀ T > 0, 0 < m T)
    (hZ : ∀ T > 0, 0 < spatialGibbsPartition F T) :
    explorationWeakSymm F η ν f
        (fun x T ↦ Real.log (f x T / fiberGibbsEquilibrium F m x T)) =
      -fisherEntropyDissipation F η ν f (fiberGibbsEquilibrium F m) := by
  refine explorationWeakSymm_log_ratio_eq_neg_fisher F η ν f (fiberGibbsEquilibrium F m)
    (fun x x' T hT ↦ ?_) (fun x T hT ↦ ?_)
  · have hc : 0 < m T * (spatialGibbsPartition F T)⁻¹ :=
      mul_pos (hm T hT) (inv_pos.mpr (hZ T hT))
    have hdb := (castAcceptProb_eq_ratio_equilibria F
      (c := fun S ↦ m S * (spatialGibbsPartition F S)⁻¹) hT hc x x').2
    dsimp only at hdb
    simpa only [fiberGibbsEquilibrium_apply, mul_comm (castAcceptProb F T _ _)] using hdb
  · rw [fiberGibbsEquilibrium_apply]
    exact mul_pos (mul_pos (hm T hT) (inv_pos.mpr (hZ T hT))) (gibbsWeight_pos F x T)

/-- **Shannon–Boltzmann entropy dissipation theorem**: when the time derivative of
$H(f(t) \mid f^\infty)$ equals $\langle \mathcal{L}(f(t)), \log(f(t)/f^\infty) \rangle_{\Omega}$
and the weak exploration form agrees with its symmetrized form at $f(t)$,
$$\frac{d}{dt} H(f(t) \mid f^\infty) = -I_{\mathcal{F}}[f(t)] \le 0.$$ -/
theorem hasDerivAt_shannonBoltzmannEntropy_eq_neg_fisher {d : ℕ}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ → ℝ)
    (ν : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ)
    (hdb : ∀ x x' T, 0 < T →
      castAcceptProb F T x x' * fInf x T = castAcceptProb F T x' x * fInf x' T)
    (hf_pos : ∀ x T, 0 < T → 0 < f t x T)
    (hfInf_pos : ∀ x T, 0 < T → 0 < fInf x T)
    (hderiv : HasDerivAt (fun s ↦ shannonBoltzmannEntropy (f s) fInf)
      (explorationWeak F η ν (f t) (fun x T ↦ Real.log (f t x T / fInf x T))) t)
    (hweak : explorationWeak F η ν (f t) (fun x T ↦ Real.log (f t x T / fInf x T)) =
      explorationWeakSymm F η ν (f t) (fun x T ↦ Real.log (f t x T / fInf x T))) :
    HasDerivAt (fun s ↦ shannonBoltzmannEntropy (f s) fInf)
        (-fisherEntropyDissipation F η ν (f t) fInf) t ∧
      -fisherEntropyDissipation F η ν (f t) fInf ≤ 0 := by
  have heq : explorationWeak F η ν (f t) (fun x T ↦ Real.log (f t x T / fInf x T)) =
      -fisherEntropyDissipation F η ν (f t) fInf :=
    hweak.trans (explorationWeakSymm_log_ratio_eq_neg_fisher F η ν (f t) fInf hdb hfInf_pos)
  refine ⟨heq ▸ hderiv, neg_nonpos.mpr ?_⟩
  exact fisherEntropyDissipation_nonneg F η ν (f t) fInf hf_pos hfInf_pos

/-- **Sign-necessity witness for the weak entropy dissipation identity (Eq. (3.3))**: on
$\mathbb{R}^1$ with $\mathcal{F} \equiv 0$, $\eta \equiv 1$, symmetric Dirac noise
$\nu_T = \delta_{e_0} + \delta_{-e_0}$ ($e_0 = (2)$), equilibrium weight
$f^\infty(x, T) = e^{-T}\exp(-\mathcal{F}(x)/T) = e^{-T}$, and non-equilibrium state
$f(x, T) = e^{-T}(1 + \mathbf{1}_{\overline{B}_{1/2}(0)}(x))$, detailed balance holds on $\Omega$,
yet $\langle \mathcal{L}(f), \log(f/f^\infty) \rangle_{\mathrm{symm}} = -I_{\mathcal{F}}[f] < 0 <
I_{\mathcal{F}}[f]$, confirming the necessity of the leading minus sign in Eq. (3.3). -/
theorem exists_counterexample_eq_SAentr_long :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℝ → ℝ)
      (ν : ℝ → Measure (EuclideanSpace ℝ (Fin 1)))
      (f fInf : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ),
      (∀ T > 0, (ν T).map Neg.neg = ν T) ∧
      (∀ x x' T, 0 < T →
        castAcceptProb F T x x' * fInf x T = castAcceptProb F T x' x * fInf x' T) ∧
      (∀ x T, 0 < T → 0 < f x T) ∧
      (∀ x T, 0 < T → 0 < fInf x T) ∧
      explorationWeakSymm F η ν f (fun x T ↦ Real.log (f x T / fInf x T)) < 0 ∧
      0 < fisherEntropyDissipation F η ν f fInf ∧
      explorationWeakSymm F η ν f (fun x T ↦ Real.log (f x T / fInf x T)) ≠
        fisherEntropyDissipation F η ν f fInf := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 2 : ℝ)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let η : ℝ → ℝ := fun _ ↦ 1
  let ν : ℝ → Measure (EuclideanSpace ℝ (Fin 1)) :=
    fun _ ↦ Measure.dirac e₀ + Measure.dirac (-e₀)
  let fInf : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    fun x T ↦ Real.exp (-T) * gibbsWeight F x T
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 + B.indicator (fun _ ↦ (1 : ℝ)) x
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun x T ↦ Real.exp (-T) * g x
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hg_meas : Measurable g := measurable_const.add (measurable_const.indicator hB_meas)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ by
    dsimp only [g]
    have hi : 0 ≤ B.indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    linarith
  have hg_le : ∀ x, g x ≤ 2 := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ∈ B
    · simp [hx]; norm_num
    · simp [hx]
  have hfInf_eq : ∀ x T, fInf x T = Real.exp (-T) := fun x T ↦ by
    simp [fInf, F, gibbsWeight_apply]
  have hacc_one : ∀ T x x', castAcceptProb F T x x' = 1 := fun T x x' ↦ by
    simp [F]
  have he₀_norm : ‖e₀‖ = 2 := by
    rw [PiLp.norm_single]
    norm_num
  have hdisj_pos : ∀ x ∈ B, x + e₀ ∉ B := by
    intro x hx hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hx hmem
    have htri : ‖e₀‖ ≤ ‖x + e₀‖ + ‖x‖ := by
      calc ‖e₀‖ = ‖(x + e₀) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + e₀‖ + ‖x‖ := norm_sub_le _ _
    linarith
  have hdisj_neg : ∀ x ∈ B, x + (-e₀) ∉ B := by
    intro x hx hmem
    rw [Metric.mem_closedBall, dist_zero_right] at hx hmem
    have htri : ‖e₀‖ ≤ ‖x + (-e₀)‖ + ‖x‖ := by
      calc ‖e₀‖ = ‖x - (x + (-e₀))‖ := by
            have : x - (x + -e₀) = e₀ := by abel
            rw [this]
        _ ≤ ‖x‖ + ‖x + (-e₀)‖ := norm_sub_le _ _
        _ = ‖x + (-e₀)‖ + ‖x‖ := add_comm _ _
    linarith
  let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ x ↦
    entropyProductionIntegrand (g (x + ξ)) (g x)
  have hψ_meas : ∀ ξ, Measurable (ψ ξ) := fun ξ ↦ by
    dsimp only [ψ]
    simp_rw [entropyProductionIntegrand_apply]
    have h1 : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x + ξ)) :=
      hg_meas.comp (measurable_id.add_const ξ)
    exact (h1.sub hg_meas).mul
      ((Real.measurable_log.comp h1).sub (Real.measurable_log.comp hg_meas))
  have hψ_nn : ∀ ξ x, 0 ≤ ψ ξ x := fun ξ x ↦
    entropyProductionIntegrand_nonneg (hg_pos (x + ξ)) (hg_pos x)
  have hψ_int : ∀ ξ, Integrable (ψ ξ) volume := fun ξ ↦ by
    let K : Set (EuclideanSpace ℝ (Fin 1)) := B ∪ (fun y ↦ y + ξ) ⁻¹' B
    have hK_meas : MeasurableSet K := hB_meas.union ((measurable_id.add_const ξ) hB_meas)
    have hpre : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y + ξ) ⁻¹' B =
        Metric.closedBall (-ξ) (1 / 2 : ℝ) := by
      ext y
      simp only [Set.mem_preimage, B, Metric.mem_closedBall, dist_eq_norm, sub_zero,
        sub_neg_eq_add]
    have hK_fin : volume K < ⊤ := by
      refine (measure_union_le B ((fun y ↦ y + ξ) ⁻¹' B)).trans_lt ?_
      rw [hpre]
      exact ENNReal.add_lt_top.mpr ⟨(isCompact_closedBall _ _).measure_lt_top,
        (isCompact_closedBall _ _).measure_lt_top⟩
    let M : ℝ := 2 * Real.log 2
    have hK_ind_int : Integrable (K.indicator (fun _ ↦ M)) volume :=
      (integrableOn_const (hs := hK_fin.ne)).integrable_indicator hK_meas
    refine hK_ind_int.mono' (hψ_meas ξ).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hψ_nn ξ x)]
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      dsimp only [ψ, M]
      rw [entropyProductionIntegrand_apply]
      have h1 := hg_pos (x + ξ)
      have h2 := hg_le (x + ξ)
      have h3 := hg_pos x
      have h4 := hg_le x
      have hg1_ge : 1 ≤ g (x + ξ) := by
        dsimp only [g]
        linarith [Set.indicator_nonneg (s := B) (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) (x + ξ)]
      have hg2_ge : 1 ≤ g x := by
        dsimp only [g]
        linarith [Set.indicator_nonneg (s := B) (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) x]
      have hl1_nn : 0 ≤ Real.log (g (x + ξ)) := Real.log_nonneg hg1_ge
      have hl1_le : Real.log (g (x + ξ)) ≤ Real.log 2 := Real.log_le_log h1 h2
      have hl2_nn : 0 ≤ Real.log (g x) := Real.log_nonneg hg2_ge
      have hl2_le : Real.log (g x) ≤ Real.log 2 := Real.log_le_log h3 h4
      rcases le_total (g (x + ξ)) (g x) with hle | hle
      · have : 0 ≤ g x - g (x + ξ) := sub_nonneg.mpr hle
        have : g x - g (x + ξ) ≤ 1 := by linarith
        have : 0 ≤ Real.log (g x) - Real.log (g (x + ξ)) :=
          sub_nonneg.mpr (Real.log_le_log h1 hle)
        have : Real.log (g x) - Real.log (g (x + ξ)) ≤ Real.log 2 := by linarith
        nlinarith
      · have : 0 ≤ g (x + ξ) - g x := sub_nonneg.mpr hle
        have : g (x + ξ) - g x ≤ 1 := by linarith
        have : 0 ≤ Real.log (g (x + ξ)) - Real.log (g x) :=
          sub_nonneg.mpr (Real.log_le_log h3 hle)
        have : Real.log (g (x + ξ)) - Real.log (g x) ≤ Real.log 2 := by linarith
        nlinarith
    · rw [Set.indicator_of_notMem hxK]
      have hx1 : x ∉ B := fun h ↦ hxK (Or.inl h)
      have hx2 : x + ξ ∉ B := fun h ↦ hxK (Or.inr h)
      dsimp only [ψ, g]
      simp [hx1, hx2, entropyProductionIntegrand_apply]
  have hψ_pos_int : 0 < ∫ x, ψ e₀ x := by
    have hB_pos : 0 < (volume.real B) :=
      ENNReal.toReal_pos
        (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 1)) (by norm_num)).ne'
        (isCompact_closedBall _ _).measure_lt_top.ne
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_on_B : ∀ x ∈ B, Real.log 2 ≤ ψ e₀ x := by
      intro x hx
      have hx' : x + e₀ ∉ B := hdisj_pos x hx
      dsimp only [ψ, g]
      simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem hx', add_zero,
        entropyProductionIntegrand_apply]
      norm_num
    calc 0 < volume.real B * Real.log 2 := mul_pos hB_pos hlog2
      _ = ∫ _ in B, Real.log 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in B, ψ e₀ x :=
          setIntegral_mono_on (integrableOn_const
            (hs := (isCompact_closedBall _ _).measure_lt_top.ne))
            (hψ_int e₀).integrableOn hB_meas h_on_B
      _ ≤ ∫ x, ψ e₀ x :=
          setIntegral_le_integral (hψ_int e₀) (Eventually.of_forall (hψ_nn e₀))
  have h_inner_eq : ∀ T > 0, ∀ ξ,
      (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) * fInf x T *
        entropyProductionIntegrand
          (f (explorationCandidate x T η ξ) T / fInf (explorationCandidate x T η ξ) T)
          (f x T / fInf x T)) =
      Real.exp (-T) * ∫ x, ψ ξ x := by
    intro T _ ξ
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hene : Real.exp (-T) ≠ 0 := (Real.exp_pos (-T)).ne'
    have hcand : explorationCandidate x T η ξ = x + ξ := by
      simp [η, explorationCandidate_apply]
    rw [hcand, hacc_one, one_mul, hfInf_eq, hfInf_eq]
    dsimp only [f, ψ]
    rw [mul_div_cancel_left₀ _ hene, mul_div_cancel_left₀ _ hene]
  have hfisher_pos : 0 < fisherEntropyDissipation F η ν f fInf := by
    rw [fisherEntropyDissipation_def]
    have hT_eq : (∫ T in Set.Ioi (0 : ℝ), ∫ ξ,
        (∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) * fInf x T *
          entropyProductionIntegrand
            (f (explorationCandidate x T η ξ) T / fInf (explorationCandidate x T η ξ) T)
            (f x T / fInf x T)) ∂(ν T)) =
        ∫ T in Set.Ioi (0 : ℝ), Real.exp (-T) * ((∫ x, ψ e₀ x) + (∫ x, ψ (-e₀) x)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun T hT ↦ ?_
      let hξ : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦
        ∫ x, castAcceptProb F T x (explorationCandidate x T η ξ) * fInf x T *
          entropyProductionIntegrand
            (f (explorationCandidate x T η ξ) T / fInf (explorationCandidate x T η ξ) T)
            (f x T / fInf x T)
      have hhξ_eq : hξ = fun ξ ↦ Real.exp (-T) * ∫ x, ψ ξ x :=
        funext fun ξ ↦ h_inner_eq T hT ξ
      change ∫ ξ, hξ ξ ∂(Measure.dirac e₀ + Measure.dirac (-e₀)) = _
      rw [hhξ_eq]
      have hint_d1 : Integrable (fun ξ ↦ Real.exp (-T) * ∫ x, ψ ξ x) (Measure.dirac e₀) :=
        integrable_dirac (eNorm_lt_top)
      have hint_d2 : Integrable (fun ξ ↦ Real.exp (-T) * ∫ x, ψ ξ x) (Measure.dirac (-e₀)) :=
        integrable_dirac (eNorm_lt_top)
      rw [integral_add_measure hint_d1 hint_d2, integral_dirac, integral_dirac, mul_add]
    rw [hT_eq, integral_mul_const]
    have hsum_pos : 0 < (∫ x, ψ e₀ x) + (∫ x, ψ (-e₀) x) :=
      add_pos_of_pos_of_nonneg hψ_pos_int (integral_nonneg (hψ_nn (-e₀)))
    have hexp_pos : 0 < ∫ T in Set.Ioi (0 : ℝ), Real.exp (-T) := by
      have hint_exp : IntegrableOn (fun T : ℝ ↦ Real.exp (-T)) (Set.Ioi 0) volume :=
        integrableOn_exp_neg_Ioi 0
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := fun _ h ↦ h.1
      have hlow : ∀ T ∈ Set.Ioo (0 : ℝ) 1, Real.exp (-1) ≤ Real.exp (-T) :=
        fun T hT ↦ Real.exp_le_exp.mpr (by linarith [hT.2])
      calc 0 < Real.exp (-1) := Real.exp_pos (-1)
        _ = volume.real (Set.Ioo (0 : ℝ) 1) * Real.exp (-1) := by simp [Real.volume_real_Ioo]
        _ = ∫ _ in Set.Ioo (0 : ℝ) 1, Real.exp (-1) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ ∫ T in Set.Ioo (0 : ℝ) 1, Real.exp (-T) :=
            setIntegral_mono_on (integrableOn_const (hs := by simp))
              (hint_exp.mono_set hsub) measurableSet_Ioo hlow
        _ ≤ ∫ T in Set.Ioi (0 : ℝ), Real.exp (-T) :=
            setIntegral_mono_set hint_exp
              (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
              (Eventually.of_forall hsub)
    positivity
  have hdb_all : ∀ x x' T, 0 < T →
      castAcceptProb F T x x' * fInf x T = castAcceptProb F T x' x * fInf x' T := by
    intro x x' T hT
    have hdb := (castAcceptProb_eq_ratio_equilibria F
      (c := fun S ↦ Real.exp (-S)) hT (Real.exp_pos (-T)) x x').2
    dsimp only at hdb
    simpa only [fInf, mul_comm (castAcceptProb F T _ _)] using hdb
  have hfInf_pos_all : ∀ x T, 0 < T → 0 < fInf x T := fun x T _ ↦
    mul_pos (Real.exp_pos _) (gibbsWeight_pos F x T)
  have hsymm_eq : explorationWeakSymm F η ν f (fun x T ↦ Real.log (f x T / fInf x T)) =
      -fisherEntropyDissipation F η ν f fInf :=
    explorationWeakSymm_log_ratio_eq_neg_fisher F η ν f fInf hdb_all hfInf_pos_all
  refine ⟨F, η, ν, f, fInf, ?_, hdb_all, ?_, hfInf_pos_all, ?_, hfisher_pos, ?_⟩
  · intro T _
    dsimp only [ν]
    rw [Measure.map_add _ _ measurable_neg,
      Measure.map_dirac' measurable_neg e₀, Measure.map_dirac' measurable_neg (-e₀),
      neg_neg, add_comm]
  · intro x T _
    exact mul_pos (Real.exp_pos _) (hg_pos x)
  · linarith
  · linarith

end EntropyDissipation

/-! ### 4. Grönwall exponential decay and Csiszár–Kullback $L^1$ convergence -/

section ExponentialDecayAndL1

/-- **Grönwall exponential decay of Shannon–Boltzmann entropy**: if $H : \mathbb{R} \to \mathbb{R}$
is continuous on $[0, \infty)$ with derivative $H'(t) \le -\omega H(t)$ for all $t \ge 0$, then
$H(t) \le H(0) e^{-\omega t}$ for all $t \ge 0$. -/
theorem shannonBoltzmannEntropy_le_exp_mul {H H' : ℝ → ℝ} {ω : ℝ}
    (hcont : ContinuousOn H (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt H (H' t) t)
    (hineq : ∀ t ∈ Set.Ici (0 : ℝ), H' t ≤ -ω * H t) :
    ∀ t ∈ Set.Ici (0 : ℝ), H t ≤ H 0 * Real.exp (-ω * t) := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (ω * t) * H t
  have hG_cont : ContinuousOn G (Set.Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont
  have hG_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt G ((Real.exp (ω * t) * ω) * H t + Real.exp (ω * t) * H' t)
        (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have he : HasDerivAt (fun s ↦ Real.exp (ω * s)) (Real.exp (ω * t) * ω) t := by
      have h1 := ((hasDerivAt_id t).const_mul ω).exp
      simpa only [id_eq, mul_one] using h1
    exact (he.mul (hderiv t (le_of_lt ht))).hasDerivWithinAt
  have hG_nonpos : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      (Real.exp (ω * t) * ω) * H t + Real.exp (ω * t) * H' t ≤ 0 := by
    intro t ht
    rw [interior_Ici] at ht
    have hexp : 0 < Real.exp (ω * t) := Real.exp_pos _
    have h1 := mul_le_mul_of_nonneg_left (hineq t (le_of_lt ht)) hexp.le
    linarith
  have hant : AntitoneOn G (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hG_cont hG_deriv hG_nonpos
  intro t ht
  have hle : G t ≤ G 0 := hant (le_refl (0 : ℝ)) ht ht
  dsimp only [G] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  calc H t = Real.exp (-ω * t) * (Real.exp (ω * t) * H t) := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf
        simp
    _ ≤ Real.exp (-ω * t) * H 0 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = H 0 * Real.exp (-ω * t) := mul_comm _ _

/-- **Csiszár–Kullback–Pinsker $L^1$ bound on $\Omega = \mathbb{R}^d \times (0, \infty)$**: for
measurable probability densities $f, f^\infty$ on $\Omega$ with $f \ge 0$, $f^\infty > 0$,
$\int_\Omega f = \int_\Omega f^\infty = 1$, and $f \log(f / f^\infty) \in L^1(\Omega)$,
$$\left(\int_\Omega |f(x, T) - f^\infty(x, T)|\,d\Omega\right)^2 \le 2\,H(f \mid f^\infty).$$ -/
theorem l1_dist_sq_le_two_mul_shannonBoltzmannEntropy {d : ℕ}
    {f fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2))
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hf_nn : ∀ p ∈ omegaPhase d, 0 ≤ f p.1 p.2)
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2)
    (hf1 : ∫ p in omegaPhase d, f p.1 p.2 = 1)
    (hfInf1 : ∫ p in omegaPhase d, fInf p.1 p.2 = 1)
    (hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) volume) :
    (∫ p in omegaPhase d, |f p.1 p.2 - fInf p.1 p.2|) ^ 2 ≤
      2 * shannonBoltzmannEntropy f fInf := by
  let ρ := (volume.prod volume).restrict (omegaPhase d)
  let μ := ρ.withDensity (fun p ↦ ENNReal.ofReal (f p.1 p.2))
  let ν := ρ.withDensity (fun p ↦ ENNReal.ofReal (fInf p.1 p.2))
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_omegaPhase_withDensity hf_nn hf1
  have _ : IsProbabilityMeasure ν :=
    isProbabilityMeasure_omegaPhase_withDensity (fun p hp ↦ (hfInf_pos p hp).le) hfInf1
  have hf_int_ρ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f p.1 p.2) ρ := by
    dsimp only [ρ]
    rw [← Measure.volume_eq_prod]
    exact integrableOn_omegaPhase_of_integral_eq_one hf1
  have hfInf_int_ρ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2) ρ := by
    dsimp only [ρ]
    rw [← Measure.volume_eq_prod]
    exact integrableOn_omegaPhase_of_integral_eq_one hfInf1
  let f₀ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    (omegaPhase d).indicator (fun p ↦ f p.1 p.2)
  let g₀ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    (omegaPhase d).indicator (fun p ↦ fInf p.1 p.2)
  have hμ_eq : μ = ρ.withDensity (fun p ↦ ENNReal.ofReal (f₀ p)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    simp [f₀, hp]
  have hν_eq : ν = ρ.withDensity (fun p ↦ ENNReal.ofReal (g₀ p)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    simp [g₀, hp]
  have hf₀_meas : Measurable f₀ := hf_meas.indicator (measurableSet_omegaPhase d)
  have hg₀_meas : Measurable g₀ := hfInf_meas.indicator (measurableSet_omegaPhase d)
  have hf₀_nn : ∀ p, 0 ≤ f₀ p := fun p ↦ by
    by_cases hp : p ∈ omegaPhase d
    · simp [f₀, hp, hf_nn p hp]
    · simp [f₀, hp]
  have hg₀_nn : ∀ p, 0 ≤ g₀ p := fun p ↦ by
    by_cases hp : p ∈ omegaPhase d
    · simp [g₀, hp, (hfInf_pos p hp).le]
    · simp [g₀, hp]
  have hf₀_ae : f₀ =ᵐ[ρ] fun p ↦ f p.1 p.2 := by
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    exact Set.indicator_of_mem hp _
  have hg₀_ae : g₀ =ᵐ[ρ] fun p ↦ fInf p.1 p.2 := by
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    exact Set.indicator_of_mem hp _
  have hf₀_int : Integrable f₀ ρ := hf_int_ρ.congr hf₀_ae.symm
  have hg₀_int : Integrable g₀ ρ := hfInf_int_ρ.congr hg₀_ae.symm
  have hf₀_1 : ∫ p, f₀ p ∂ρ = 1 := by
    rw [integral_congr_ae hf₀_ae]
    dsimp only [ρ]
    rwa [← Measure.volume_eq_prod]
  have hg₀_1 : ∫ p, g₀ p ∂ρ = 1 := by
    rw [integral_congr_ae hg₀_ae]
    dsimp only [ρ]
    rwa [← Measure.volume_eq_prod]
  have htv_half :
      probTvDist μ ν = (1 / 2 : ℝ) * ∫ p in omegaPhase d, |f p.1 p.2 - fInf p.1 p.2| := by
    rw [hμ_eq, hν_eq,
      ProbabilityTheory.probTvDist_withDensity_eq_half_integral_abs_sub ρ
        hf₀_meas hg₀_meas hf₀_nn hg₀_nn hf₀_int hg₀_int hf₀_1 hg₀_1]
    congr 1
    dsimp only [ρ]
    rw [← Measure.volume_eq_prod]
    refine setIntegral_congr_ae (measurableSet_omegaPhase d) ?_
    filter_upwards with p hp
    simp [f₀, g₀, hp]
  have hetv_eq : tvDist μ ν = ∫ p in omegaPhase d, |f p.1 p.2 - fInf p.1 p.2| := by
    rw [ProbabilityTheory.probTvDist_def] at htv_half
    linarith
  have hpinsker : etvDist μ ν ^ 2 ≤ 2 * InformationTheory.klDiv μ ν :=
    TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have hμν : μ ≪ ν := omegaPhase_withDensity_ac hfInf_meas hfInf_pos
  have hllr := omegaPhase_llr_ae_eq hf_meas hfInf_meas hf_nn hfInf_pos hfInf1
  have hint_prod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f p.1 p.2 * Real.log (f p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hint_llr : Integrable (llr μ ν) μ := by
    refine (Integrable.congr ?_ hllr.symm)
    rw [integrable_withDensity_iff_integrable_smul₀'
      hf_meas.ennreal_ofReal.aemeasurable (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hint_prod.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_omegaPhase d)] with p hp
    rw [ENNReal.toReal_ofReal (hf_nn p hp), smul_eq_mul]
  have hkl_ne_top : InformationTheory.klDiv μ ν ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hμν hint_llr
  have hkl_eq : shannonBoltzmannEntropy f fInf = (InformationTheory.klDiv μ ν).toReal :=
    shannonBoltzmannEntropy_eq_toReal_klDiv hf_meas hfInf_meas hf_nn hfInf_pos hf1 hfInf1 hint
  rw [← ofReal_tvDist μ ν, hetv_eq] at hpinsker
  have hl1_nn : 0 ≤ ∫ p in omegaPhase d, |f p.1 p.2 - fInf p.1 p.2| :=
    setIntegral_nonneg (measurableSet_omegaPhase d) fun _ _ ↦ abs_nonneg _
  rw [← ENNReal.ofReal_pow hl1_nn] at hpinsker
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl_ne_top) hpinsker
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← hkl_eq]
    at hreal
  exact hreal

/-- **Exponential $L^1$ convergence from exponential entropy decay**: if $\omega > 0$ and
$\|f(t) - f^\infty\|_{L^1(\Omega)}^2 \le 2 H_0 e^{-\omega t}$ for all $t \ge 0$, then
$\|f(t) - f^\infty\|_{L^1(\Omega)} \to 0$ as $t \to \infty$. -/
theorem tendsto_l1_dist_zero_of_exp_entropy_decay {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {H0 ω : ℝ} (hω : 0 < ω)
    (hbound : ∀ t ∈ Set.Ici (0 : ℝ),
      (∫ p in omegaPhase d, |f t p.1 p.2 - fInf p.1 p.2|) ^ 2 ≤
        2 * (H0 * Real.exp (-ω * t))) :
    Tendsto (fun t ↦ ∫ p in omegaPhase d, |f t p.1 p.2 - fInf p.1 p.2|) atTop (𝓝 0) := by
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.sqrt (2 * (H0 * Real.exp (-ω * t))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -ω * t) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hω)
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-ω * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    have h2 : Tendsto (fun t : ℝ ↦ 2 * (H0 * Real.exp (-ω * t))) atTop (𝓝 0) := by
      have hmul := (tendsto_const_nhds (x := (2 : ℝ))).mul
        ((tendsto_const_nhds (x := H0)).mul hexp)
      simpa only [mul_zero] using hmul
    have h3 := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h2
    simpa only [Function.comp_def, Real.sqrt_zero] using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero ?_ ?_
  · exact Eventually.of_forall fun t ↦
      setIntegral_nonneg (measurableSet_omegaPhase d) fun _ _ ↦ abs_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hnn : 0 ≤ ∫ p in omegaPhase d, |f t p.1 p.2 - fInf p.1 p.2| :=
      setIntegral_nonneg (measurableSet_omegaPhase d) fun _ _ ↦ abs_nonneg _
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt (hbound t ht)

/-- **Combined Grönwall + Csiszár–Kullback $L^1$ convergence to equilibrium**: if
$H(t) = H(f(t) \mid f^\infty)$ satisfies $\frac{d}{dt} H(t) \le -\omega H(t)$ on $[0, \infty)$
with $\omega > 0$ and $(f(t), f^\infty)$ are probability densities on $\Omega$ with finite
relative entropy, then $\lim_{t \to \infty} \|f(t) - f^\infty\|_{L^1(\Omega)} = 0$. -/
theorem tendsto_l1_dist_zero_of_entropy_dissipation {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {fInf : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {H' : ℝ → ℝ} {ω : ℝ} (hω : 0 < ω)
    (hcont : ContinuousOn (fun t ↦ shannonBoltzmannEntropy (f t) fInf) (Set.Ici 0))
    (hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ shannonBoltzmannEntropy (f s) fInf) (H' t) t)
    (hineq : ∀ t ∈ Set.Ici (0 : ℝ), H' t ≤ -ω * shannonBoltzmannEntropy (f t) fInf)
    (hf_meas : ∀ t ∈ Set.Ici (0 : ℝ),
      Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ f t p.1 p.2))
    (hfInf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ fInf p.1 p.2))
    (hf_nn : ∀ t ∈ Set.Ici (0 : ℝ), ∀ p ∈ omegaPhase d, 0 ≤ f t p.1 p.2)
    (hfInf_pos : ∀ p ∈ omegaPhase d, 0 < fInf p.1 p.2)
    (hf1 : ∀ t ∈ Set.Ici (0 : ℝ), ∫ p in omegaPhase d, f t p.1 p.2 = 1)
    (hfInf1 : ∫ p in omegaPhase d, fInf p.1 p.2 = 1)
    (hint : ∀ t ∈ Set.Ici (0 : ℝ), IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      f t p.1 p.2 * Real.log (f t p.1 p.2 / fInf p.1 p.2)) (omegaPhase d) volume) :
    Tendsto (fun t ↦ ∫ p in omegaPhase d, |f t p.1 p.2 - fInf p.1 p.2|) atTop (𝓝 0) := by
  have hexp := shannonBoltzmannEntropy_le_exp_mul hcont hderiv hineq
  refine tendsto_l1_dist_zero_of_exp_entropy_decay
    (H0 := shannonBoltzmannEntropy (f 0) fInf) hω fun t ht ↦ ?_
  exact (l1_dist_sq_le_two_mul_shannonBoltzmannEntropy (hf_meas t ht) hfInf_meas
    (hf_nn t ht) hfInf_pos (hf1 t ht) hfInf1 (hint t ht)).trans
    (mul_le_mul_of_nonneg_left (hexp t ht) (by norm_num))

end ExponentialDecayAndL1

/-! ### 5. Time-dependent cooling asymptotic rates -/

section CoolingSchedules

/-- Derivative of the inverse-linear cooling schedule $T(t) = t^{-1}$ for $t \ne 0$:
$T'(t) = -(t^{-1})^2 = -t^{-2}$. -/
theorem hasDerivAt_inv_t {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t⁻¹ ^ 2)) t := by
  simpa only [inv_pow] using hasDerivAt_inv ht

/-- Exact ratio $T'(t) / T(t)^2 = -1$ for $T(t) = t^{-1}$ and $t \ne 0$. -/
theorem inv_t_deriv_div_sq {t : ℝ} (ht : t ≠ 0) :
    (-(t⁻¹ ^ 2)) / (t⁻¹) ^ 2 = -1 := by
  have hne : (t⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero ht)
  rw [neg_div, div_self hne]

/-- **Failure of asymptotic adiabaticity for $T(t) = t^{-1}$**: for the inverse-linear cooling
schedule $T(t) = t^{-1}$, $\lim_{t \to \infty} T'(t)/T(t)^2 = -1 \ne 0$. -/
theorem tendsto_inv_t_deriv_div_sq :
    Tendsto (fun t : ℝ ↦ (-(t⁻¹ ^ 2)) / (t⁻¹) ^ 2) atTop (𝓝 (-1)) ∧ (-1 : ℝ) ≠ 0 := by
  refine ⟨tendsto_const_nhds.congr' ?_, by norm_num⟩
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
  exact (inv_t_deriv_div_sq ht).symm

/-- Derivative of the continuous inverse-logarithmic cooling schedule $T(t) = (\log t)^{-1}$
for $t > 1$: $T'(t) = -(t (\log t)^2)^{-1}$. -/
theorem hasDerivAt_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.log s)⁻¹) (-(t * (Real.log t) ^ 2)⁻¹) t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t ≠ 1 := ht.ne'
  have htm1 : t ≠ -1 := by linarith
  have hd := Real.hasDerivAt_inv_log ht0 ht1 htm1
  have heq : -t⁻¹ / Real.log t ^ 2 = -(t * Real.log t ^ 2)⁻¹ := by
    rw [neg_div, div_eq_mul_inv, ← mul_inv]
  exact heq ▸ hd

/-- Exact algebraic simplification of $T'(t)/T(t)^2 = -t^{-1}$ for $T(t) = (\log t)^{-1}$ and
$t > 1$. -/
theorem inv_log_deriv_div_sq {t : ℝ} (ht : 1 < t) :
    (-(t * (Real.log t) ^ 2)⁻¹) / ((Real.log t)⁻¹) ^ 2 = -t⁻¹ := by
  have ht0 : t ≠ 0 := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  field_simp [ht0, hlog]

/-- **Asymptotic adiabaticity of $T(t) = (\log t)^{-1}$**: for the continuous inverse-logarithmic
cooling schedule $T(t) = (\log t)^{-1}$, $\lim_{t \to \infty} T'(t)/T(t)^2 =
\lim_{t \to \infty} (-t^{-1}) = 0$. -/
theorem tendsto_inv_log_deriv_div_sq :
    Tendsto (fun t : ℝ ↦ (-(t * (Real.log t) ^ 2)⁻¹) / ((Real.log t)⁻¹) ^ 2)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ -t⁻¹) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [neg_zero] using h0.neg
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  exact (inv_log_deriv_div_sq ht).symm

end CoolingSchedules

end Papers.arxiv_2512_13522
