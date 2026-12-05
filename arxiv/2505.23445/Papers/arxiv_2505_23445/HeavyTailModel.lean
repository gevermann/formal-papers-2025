module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2505_23445.Definitions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Exponential Goal and Heavy-Tailed Discrepancy Coupling Model

Coupled exponential-goal / heavy-tailed-discrepancy model and exact Fubini integral reductions
from Section 4.4 (`results.tex:220-277`) and Appendix 6.4–6.7 (`appendix.tex:390-398`,
`670-788`) of Majka and El-Mhamdi (`arXiv:2505.23445v2`).

## Main declarations

* `Papers.arxiv_2505_23445.heavyCondDensityReal`, `heavyTailDensityReal`, `heavyTailMeasure`,
  `heavyGoal`, `heavyNoise`, `heavyProxy`, `isProbabilityMeasure_heavyTailMeasure`.
* `Papers.arxiv_2505_23445.map_heavyGoal_heavyTailMeasure`, `map_heavyNoise_heavyTailMeasure`,
  `leftEndpoint_map_heavyGoal`, `rightEndpoint_map_heavyGoal`, `rightEndpoint_map_heavyProxy`.
* `Papers.arxiv_2505_23445.measureReal_heavyProxy_gt`, `setIntegral_heavyGoal_heavyProxy_gt`,
  `setIntegral_heavyNoise_heavyProxy_gt`.
* `Papers.arxiv_2505_23445.not_integrable_heavyNoise_condMeasureAbove_of_le_two`,
  `not_lemma_esp_noise_heavy_of_lt_two`.

## Source correspondence

* `results.tex:222-224`, `appendix.tex:392-397`: `heavyCondDensityReal`, `heavyTailDensityReal`,
  `heavyTailMeasure`, `map_heavyGoal_heavyTailMeasure`, `map_heavyNoise_heavyTailMeasure`.
* `appendix.tex:679-703`, `720-723`, `760-781`: `setIntegral_Ioi_heavyKernel`,
  `measureReal_heavyProxy_gt`, `setIntegral_heavyGoal_heavyProxy_gt`,
  `setIntegral_heavyNoise_heavyProxy_gt`.
* `results.tex:227-232` (, Lemma 4.2):
  `not_integrable_heavyNoise_condMeasureAbove_of_le_two`, `not_lemma_esp_noise_heavy_of_lt_two`.

## Formalization notes

* `results.tex:227-232` (, Lemma 4.2) and `appendix.tex:751-756`
  state $\mathbb{E}[\xi \mid M > m] \sim m(b-1)/(b-2)$ under $b > 1$ (`appendix.tex:392`),
  leaving $b > 2$ implicit when integrating $x^{1-b}$ on $(m, \infty)$ (`appendix.tex:775-777`).
  For $1 < b \le 2$, $\xi$ is not integrable on $\{M > m\}$, refuting the equivalence for
  $1 < b < 2$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology ProbabilityTheory ENNReal NNReal

namespace Papers.arxiv_2505_23445

section ModelAndDensity

/-- Conditional density $p_{\xi\mid G}(x)$ of $\xi$ given $G = g$ (`results.tex:224`). -/
def heavyCondDensityReal (η b g x : ℝ) : ℝ :=
  if η < x then
    g * Real.exp (-g * ((x / η) ^ (b - 1) - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1)
  else 0

/-- Definitional unfolding of `heavyCondDensityReal`. -/
theorem heavyCondDensityReal_def (η b g x : ℝ) :
    heavyCondDensityReal η b g x =
      if η < x then
        g * Real.exp (-g * ((x / η) ^ (b - 1) - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1)
      else 0 := by rfl

/-- Joint density of $(G, \xi)$ on $\mathbb{R} \times \mathbb{R}$ (`appendix.tex:679`). -/
def heavyTailDensityReal (η b : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ η < p.2 then
    p.1 * Real.exp (-p.1 * (p.2 / η) ^ (b - 1)) * (p.2 ^ (b - 2) / η ^ (b - 1)) * (b - 1)
  else 0

/-- Definitional unfolding of `heavyTailDensityReal`. -/
theorem heavyTailDensityReal_def (η b : ℝ) (p : ℝ × ℝ) :
    heavyTailDensityReal η b p =
      if 0 < p.1 ∧ η < p.2 then
        p.1 * Real.exp (-p.1 * (p.2 / η) ^ (b - 1)) * (p.2 ^ (b - 2) / η ^ (b - 1)) * (b - 1)
      else 0 := by rfl

/-- Factorization $p_{G,\xi}(g, x) = e^{-g} p_{\xi\mid G=g}(x)$ for $g > 0$. -/
theorem heavyTailDensityReal_eq_exp_mul_cond {η b : ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    heavyTailDensityReal η b p = Real.exp (-p.1) * heavyCondDensityReal η b p.1 p.2 := by
  rw [heavyTailDensityReal_def, heavyCondDensityReal_def]
  by_cases hx : η < p.2
  · simp only [hp, hx, and_self, ↓reduceIte]
    have hexp : Real.exp (-p.1) * Real.exp (-p.1 * ((p.2 / η) ^ (b - 1) - 1)) =
        Real.exp (-p.1 * (p.2 / η) ^ (b - 1)) := by rw [← Real.exp_add]; congr 1; ring
    calc
      p.1 * Real.exp (-p.1 * (p.2 / η) ^ (b - 1)) * (p.2 ^ (b - 2) / η ^ (b - 1)) * (b - 1) =
          p.1 * (Real.exp (-p.1) * Real.exp (-p.1 * ((p.2 / η) ^ (b - 1) - 1))) *
            (p.2 ^ (b - 2) / η ^ (b - 1)) * (b - 1) := by rw [hexp]
      _ = Real.exp (-p.1) * (p.1 * Real.exp (-p.1 * ((p.2 / η) ^ (b - 1) - 1)) *
            (p.2 ^ (b - 2) / η ^ (b - 1)) * (b - 1)) := by ring
  · simp [hx]

private lemma measurable_heavyCondDensityReal (η b g : ℝ) :
    Measurable (heavyCondDensityReal η b g) := by
  unfold heavyCondDensityReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma measurable_heavyTailDensityReal (η b : ℝ) :
    Measurable (heavyTailDensityReal η b) := by
  unfold heavyTailDensityReal
  exact Measurable.ite
    ((measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd))
    (by fun_prop) measurable_const

private lemma heavyCondDensityReal_nonneg {η b g : ℝ} (hη : 0 < η) (hb : 1 < b) (hg : 0 ≤ g)
    (x : ℝ) : 0 ≤ heavyCondDensityReal η b g x := by
  rw [heavyCondDensityReal_def]; split_ifs with hx
  · have : 0 < x := hη.trans hx
    have : 0 ≤ b - 1 := by linarith
    positivity
  · exact le_rfl

private lemma heavyTailDensityReal_nonneg {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (p : ℝ × ℝ) :
    0 ≤ heavyTailDensityReal η b p := by
  rw [heavyTailDensityReal_def]; split_ifs with hp
  · have : 0 < p.2 := hη.trans hp.2
    have : 0 < p.1 := hp.1
    have : 0 ≤ b - 1 := by linarith
    positivity
  · exact le_rfl

private lemma hasDerivAt_neg_exp_heavyKernel {η b g x : ℝ} (hη : 0 < η) (hx : 0 < x) :
    HasDerivAt (fun y ↦ -Real.exp (-g * (y / η) ^ (b - 1)))
      (g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1)) x := by
  have hev : (fun y : ℝ ↦ -Real.exp (-g * (y / η) ^ (b - 1))) =ᶠ[𝓝 x]
      fun y : ℝ ↦ -Real.exp (-g * (y ^ (b - 1) / η ^ (b - 1))) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using by rw [Real.div_rpow hy.le hη.le]
  have h := (((Real.hasDerivAt_rpow_const (p := b - 1) (Or.inl hx.ne')).div_const
    (η ^ (b - 1))).const_mul (-g)).exp.neg
  have hval : -(Real.exp (-g * (x ^ (b - 1) / η ^ (b - 1))) *
      (-g * ((b - 1) * x ^ (b - 1 - 1) / η ^ (b - 1)))) =
      g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1) := by
    rw [← Real.div_rpow hx.le hη.le, show b - 1 - 1 = b - 2 by ring]
    ring_nf
  rw [hval] at h
  exact h.congr_of_eventuallyEq hev

private lemma tendsto_neg_exp_heavyKernel_atTop {η b g : ℝ} (hη : 0 < η) (hb : 1 < b)
    (hg : 0 < g) :
    Tendsto (fun y : ℝ ↦ -Real.exp (-g * (y / η) ^ (b - 1))) atTop (𝓝 0) := by
  have ht1 : Tendsto (fun y : ℝ ↦ (y / η) ^ (b - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < b - 1)).comp
      (Filter.Tendsto.atTop_div_const hη tendsto_id)
  simpa using (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -g < 0) ht1)).neg

private lemma integrableOn_Ioi_heavyKernel {η b g c : ℝ} (hη : 0 < η) (hb : 1 < b)
    (hg : 0 < g) (hc : η ≤ c) :
    IntegrableOn
      (fun x ↦ g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1))
      (Ioi c) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun x hx ↦ hasDerivAt_neg_exp_heavyKernel hη (hη.trans_le (hc.trans hx)))
    (fun x hx ↦ ?_) (tendsto_neg_exp_heavyKernel_atTop hη hb hg)
  have : 0 < x := hη.trans_le (hc.trans hx.le)
  have : 0 ≤ b - 1 := by linarith
  positivity

/-- Exact tail integral of the stretched-exponential kernel (`appendix.tex:696-698`). -/
theorem setIntegral_Ioi_heavyKernel {η b g c : ℝ} (hη : 0 < η) (hb : 1 < b) (hg : 0 < g)
    (hc : η ≤ c) :
    ∫ x in Ioi c,
        g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1) =
      Real.exp (-g * (c / η) ^ (b - 1)) := by
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun x hx ↦ hasDerivAt_neg_exp_heavyKernel hη (hη.trans_le (hc.trans hx)))
    (fun x hx ↦ by
      have : 0 < x := hη.trans_le (hc.trans hx.le)
      have : 0 ≤ b - 1 := by linarith
      positivity)
    (tendsto_neg_exp_heavyKernel_atTop hη hb hg)

private lemma eqOn_heavyCondDensityReal_Ioi {η b g : ℝ} (hg : 0 < g) :
    EqOn (heavyCondDensityReal η b g)
      (fun x ↦ Real.exp g *
        (g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1)))
      (Ioi η) := fun x hx ↦ by
  have hlt : η < x := hx
  have h := heavyTailDensityReal_eq_exp_mul_cond (η := η) (b := b) (p := (g, x)) hg
  rw [heavyTailDensityReal_def] at h
  simp only [hg, hlt, and_self, ↓reduceIte] at h
  calc
    heavyCondDensityReal η b g x =
        Real.exp g * (Real.exp (-g) * heavyCondDensityReal η b g x) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = Real.exp g * (g * Real.exp (-g * (x / η) ^ (b - 1)) *
          (x ^ (b - 2) / η ^ (b - 1)) * (b - 1)) := by rw [← h]

private lemma support_heavyCondDensityReal_subset (η b g : ℝ) :
    Function.support (heavyCondDensityReal η b g) ⊆ Ioi η := fun x hx ↦ by
  by_contra hle; apply hx; rw [heavyCondDensityReal_def]; simp [show ¬ η < x from hle]

private lemma integrable_heavyCondDensityReal {η b g : ℝ} (hη : 0 < η) (hb : 1 < b)
    (hg : 0 < g) : Integrable (heavyCondDensityReal η b g) := by
  have hker : IntegrableOn (fun x ↦ Real.exp g *
      (g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1))) (Ioi η) :=
    (integrableOn_Ioi_heavyKernel hη hb hg le_rfl).const_mul (Real.exp g)
  exact (integrableOn_iff_integrable_of_support_subset
    (support_heavyCondDensityReal_subset η b g)).mp
    (IntegrableOn.congr_fun hker (eqOn_heavyCondDensityReal_Ioi hg).symm measurableSet_Ioi)

/-- Normalization $\int_{\mathbb{R}} p_{\xi\mid G=g}(x)\,\mathrm{d}x = 1$ for $\eta > 0$,
$b > 1$, and $g > 0$. -/
theorem integral_heavyCondDensityReal {η b g : ℝ} (hη : 0 < η) (hb : 1 < b) (hg : 0 < g) :
    ∫ x, heavyCondDensityReal η b g x = 1 := by
  have hsupp := support_heavyCondDensityReal_subset η b g
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx (hsupp h),
    setIntegral_congr_fun measurableSet_Ioi (eqOn_heavyCondDensityReal_Ioi hg),
    integral_const_mul, setIntegral_Ioi_heavyKernel hη hb hg le_rfl, div_self hη.ne',
    Real.one_rpow, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Joint Borel measure on $\mathbb{R} \times \mathbb{R}$ with density
`heavyTailDensityReal η b`. -/
def heavyTailMeasure (η b : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (heavyTailDensityReal η b p))

/-- Definitional unfolding of `heavyTailMeasure`. -/
theorem heavyTailMeasure_def (η b : ℝ) :
    heavyTailMeasure η b =
      volume.withDensity (fun p ↦ ENNReal.ofReal (heavyTailDensityReal η b p)) := by rfl

/-- Goal observable $G(g, x) = g$ on $\mathbb{R} \times \mathbb{R}$. -/
def heavyGoal : ℝ × ℝ → ℝ := Prod.fst

/-- Discrepancy observable $\xi(g, x) = x$ on $\mathbb{R} \times \mathbb{R}$. -/
def heavyNoise : ℝ × ℝ → ℝ := Prod.snd

/-- Proxy observable $M(g, x) = g + x$ on $\mathbb{R} \times \mathbb{R}$. -/
def heavyProxy : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2

/-- Coordinate evaluation of `heavyGoal`. -/
@[simp, grind =]
theorem heavyGoal_apply (p : ℝ × ℝ) : heavyGoal p = p.1 := by rfl

/-- Coordinate evaluation of `heavyNoise`. -/
@[simp, grind =]
theorem heavyNoise_apply (p : ℝ × ℝ) : heavyNoise p = p.2 := by rfl

/-- Coordinate evaluation of `heavyProxy`. -/
@[simp, grind =]
theorem heavyProxy_apply (p : ℝ × ℝ) : heavyProxy p = p.1 + p.2 := by rfl

/-- Decomposition $M = G + \xi$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem heavyProxy_eq_add : heavyProxy = fun p ↦ heavyGoal p + heavyNoise p := by ext p; simp

/-- `heavyGoal` is Borel measurable. -/
@[fun_prop]
theorem measurable_heavyGoal : Measurable heavyGoal := measurable_fst

/-- `heavyNoise` is Borel measurable. -/
@[fun_prop]
theorem measurable_heavyNoise : Measurable heavyNoise := measurable_snd

/-- `heavyProxy` is Borel measurable. -/
@[fun_prop]
theorem measurable_heavyProxy : Measurable heavyProxy := measurable_fst.add measurable_snd

private lemma lintegral_snd_heavyTailDensityReal {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (g : ℝ) :
    ∫⁻ x, ENNReal.ofReal (heavyTailDensityReal η b (g, x)) =
      if 0 < g then ENNReal.ofReal (Real.exp (-g)) else 0 := by
  by_cases hg : 0 < g
  · simp only [hg, ↓reduceIte]
    have hcongr : (fun x ↦ ENNReal.ofReal (heavyTailDensityReal η b (g, x))) =
        fun x ↦ ENNReal.ofReal (Real.exp (-g)) * ENNReal.ofReal (heavyCondDensityReal η b g x) := by
      ext x; rw [heavyTailDensityReal_eq_exp_mul_cond hg, ENNReal.ofReal_mul (Real.exp_nonneg (-g))]
    rw [hcongr, lintegral_const_mul _ (measurable_heavyCondDensityReal η b g).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_heavyCondDensityReal hη hb hg)
        (Eventually.of_forall (heavyCondDensityReal_nonneg hη hb hg.le)),
      integral_heavyCondDensityReal hη hb hg, ENNReal.ofReal_one, mul_one]
  · simp only [hg, ↓reduceIte]
    have hzero : ∀ x : ℝ, ENNReal.ofReal (heavyTailDensityReal η b (g, x)) = 0 := fun x ↦ by
      rw [heavyTailDensityReal_def]; simp [hg]
    simp [hzero]

private lemma ae_lintegral_snd_eq_exponentialPDF_one {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun g ↦ ∫⁻ x, ENNReal.ofReal (heavyTailDensityReal η b (g, x))) =ᵐ[volume]
      exponentialPDF 1 := by
  have h0 : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  filter_upwards [h0] with g hg
  rw [lintegral_snd_heavyTailDensityReal hη hb g, exponentialPDF_eq]
  rcases lt_trichotomy g 0 with hlt | rfl | hgt
  · simp [not_lt.mpr hlt.le, not_le.mpr hlt]
  · exact False.elim (hg rfl)
  · simp [hgt, hgt.le]

/-- `heavyTailMeasure η b` is a probability measure for $\eta > 0$ and $b > 1$. -/
theorem isProbabilityMeasure_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    IsProbabilityMeasure (heavyTailMeasure η b) := by
  constructor
  rw [heavyTailMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ (measurable_heavyTailDensityReal η b).ennreal_ofReal.aemeasurable,
    lintegral_congr_ae (ae_lintegral_snd_eq_exponentialPDF_one hη hb)]
  exact lintegral_exponentialPDF_eq_one zero_lt_one

end ModelAndDensity

section MarginalsAndEndpoints

private lemma hasDerivAt_neg_lin_mul_exp {a t : ℝ} (ha : a ≠ 0) :
    HasDerivAt (fun g ↦ -(g / a + 1 / a ^ 2) * Real.exp (-a * g)) (t * Real.exp (-a * t)) t := by
  have d1 : HasDerivAt (fun g ↦ -(g / a + 1 / a ^ 2)) (-(1 / a + 0)) t :=
    (((hasDerivAt_id t).div_const a).add (hasDerivAt_const t (1 / a ^ 2))).neg
  have d2 : HasDerivAt (fun g ↦ Real.exp (-a * g)) (Real.exp (-a * t) * (-a * 1)) t :=
    ((hasDerivAt_id t).const_mul (-a)).exp
  have d3 := d1.mul d2
  have hval : -(1 / a + 0) * Real.exp (-a * t) +
      -(t / a + 1 / a ^ 2) * (Real.exp (-a * t) * (-a * 1)) = t * Real.exp (-a * t) := by
    field_simp [ha]; ring
  rwa [hval] at d3

private lemma tendsto_neg_lin_mul_exp_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun g ↦ -(g / a + 1 / a ^ 2) * Real.exp (-a * g)) atTop (𝓝 0) := by
  have hEq : (fun g ↦ -(g / a + 1 / a ^ 2) * Real.exp (-a * g)) =
      fun g ↦ -((a ^ 2)⁻¹ * ((a * g) ^ (1 : ℕ) * Real.exp (-(a * g)) +
        Real.exp (-(a * g)))) := by
    ext g; simp only [pow_one, show -(a * g) = -a * g by ring_nf]; field_simp [ha.ne']
  rw [hEq]
  have hta : Tendsto (fun g ↦ a * g) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha tendsto_id
  have ht1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hta
  have htneg : Tendsto (fun g ↦ -(a * g)) atTop atBot := by
    simpa [neg_mul] using Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
  simpa using (((ht1.add (Real.tendsto_exp_atBot.comp htneg)).const_mul (a ^ 2)⁻¹).neg)

private lemma integrableOn_Ioi_mul_exp_neg_mul {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    IntegrableOn (fun g ↦ g * Real.exp (-a * g)) (Ioi M) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (fun g _ ↦ hasDerivAt_neg_lin_mul_exp ha.ne')
    (fun g hg ↦ ?_) (tendsto_neg_lin_mul_exp_atTop ha)
  have : 0 ≤ g := hM.trans hg.le
  positivity

private lemma setIntegral_Ioi_mul_exp_neg_mul {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∫ g in Ioi M, g * Real.exp (-a * g) = (M / a + 1 / a ^ 2) * Real.exp (-a * M) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun g _ ↦ hasDerivAt_neg_lin_mul_exp ha.ne')
    (fun g hg ↦ by have : 0 ≤ g := hM.trans hg.le; positivity)
    (tendsto_neg_lin_mul_exp_atTop ha)]
  ring_nf

/-- The goal marginal of `heavyTailMeasure η b` is $\mathcal{E}(1)$ (`results.tex:222`). -/
theorem map_heavyGoal_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (heavyTailMeasure η b).map heavyGoal = expMeasure 1 := by
  ext s hs
  rw [Measure.map_apply measurable_heavyGoal hs, heavyTailMeasure_def,
    withDensity_apply _ (hs.preimage measurable_heavyGoal),
    show heavyGoal ⁻¹' s = s ×ˢ univ by ext p; simp, Measure.volume_eq_prod ℝ ℝ,
    setLIntegral_prod _ (measurable_heavyTailDensityReal η b).ennreal_ofReal.aemeasurable]
  simp only [Measure.restrict_univ]
  rw [expMeasure_eq_withDensity, withDensity_apply _ hs]
  exact lintegral_congr_ae (ae_restrict_of_ae (ae_lintegral_snd_eq_exponentialPDF_one hη hb))

private lemma lintegral_fst_heavyTailDensityReal {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (x : ℝ) :
    ∫⁻ g, ENNReal.ofReal (heavyTailDensityReal η b (g, x)) =
      if η < x then ENNReal.ofReal ((b - 1) * η ^ (b - 1) * x ^ (-((b - 1) + 1))) else 0 := by
  by_cases hx : η < x
  · simp only [hx, ↓reduceIte]
    have hx0 : 0 < x := hη.trans hx
    set a := (x / η) ^ (b - 1)
    have ha : 0 < a := by positivity
    set c := (b - 1) * (x ^ (b - 2) / η ^ (b - 1))
    let φ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator fun g ↦ c * (g * Real.exp (-a * g))
    have hφ_eq : ∀ g, heavyTailDensityReal η b (g, x) = φ g := fun g ↦ by
      rw [heavyTailDensityReal_def]
      by_cases hg : 0 < g
      · simp only [φ, hg, hx, and_self, ↓reduceIte, mem_Ioi, indicator_of_mem, c, a]; ring_nf
      · simp [φ, hg]
    have hφ_nn : 0 ≤ᵐ[volume] φ := Eventually.of_forall fun g ↦
      hφ_eq g ▸ heavyTailDensityReal_nonneg hη hb (g, x)
    have hφ_int : Integrable φ := (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_Ioi_mul_exp_neg_mul ha le_rfl).const_mul c)
    rw [show (fun g ↦ ENNReal.ofReal (heavyTailDensityReal η b (g, x))) =
        fun g ↦ ENNReal.ofReal (φ g) by ext g; rw [hφ_eq],
      ← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn]
    congr 1
    rw [integral_indicator measurableSet_Ioi, integral_const_mul,
      setIntegral_Ioi_mul_exp_neg_mul ha le_rfl]
    simp only [zero_div, zero_add, mul_zero, Real.exp_zero, mul_one, c, a]
    have hηp : η ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hη (b - 1)).ne'
    have hxp : x ^ (b - 1) ≠ 0 := (Real.rpow_pos_of_pos hx0 (b - 1)).ne'
    have hrat : x ^ (b - 2) / (x ^ (b - 1)) ^ 2 = x ^ (-((b - 1) + 1)) := by
      rw [sq, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]; congr 1; ring
    calc
      (b - 1) * (x ^ (b - 2) / η ^ (b - 1)) * (1 / ((x / η) ^ (b - 1)) ^ 2) =
          (b - 1) * η ^ (b - 1) * (x ^ (b - 2) / (x ^ (b - 1)) ^ 2) := by
        rw [Real.div_rpow hx0.le hη.le]; field_simp [hηp, hxp]
      _ = (b - 1) * η ^ (b - 1) * x ^ (-((b - 1) + 1)) := by rw [hrat]
  · simp only [hx, ↓reduceIte]
    have hzero : ∀ g : ℝ, ENNReal.ofReal (heavyTailDensityReal η b (g, x)) = 0 := fun g ↦ by
      rw [heavyTailDensityReal_def]; simp [hx]
    simp [hzero]

private lemma ae_lintegral_fst_eq_paretoPDF {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun x ↦ ∫⁻ g, ENNReal.ofReal (heavyTailDensityReal η b (g, x))) =ᵐ[volume]
      paretoPDF η (b - 1) := by
  have hsingle : ({η} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton η
  filter_upwards [hsingle] with x hx
  rw [lintegral_fst_heavyTailDensityReal hη hb x, paretoPDF_eq]
  rcases lt_trichotomy x η with hlt | rfl | hgt
  · simp [not_lt.mpr hlt.le, not_le.mpr hlt]
  · exact False.elim (hx rfl)
  · simp [hgt, hgt.le]

/-- The discrepancy marginal of `heavyTailMeasure η b` is `paretoMeasure η (b - 1)`
(`results.tex:222-223`, `appendix.tex:397`). -/
theorem map_heavyNoise_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (heavyTailMeasure η b).map heavyNoise = paretoMeasure η (b - 1) := by
  ext s hs
  rw [Measure.map_apply measurable_heavyNoise hs, heavyTailMeasure_def,
    withDensity_apply _ (hs.preimage measurable_heavyNoise),
    show heavyNoise ⁻¹' s = univ ×ˢ s by ext p; simp, Measure.volume_eq_prod ℝ ℝ,
    setLIntegral_prod _ (measurable_heavyTailDensityReal η b).ennreal_ofReal.aemeasurable]
  simp only [Measure.restrict_univ]
  rw [lintegral_lintegral_swap (measurable_heavyTailDensityReal η b).ennreal_ofReal.aemeasurable,
    paretoMeasure_eq_withDensity_ofReal, withDensity_apply _ hs]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_lintegral_fst_eq_paretoPDF hη hb)] with x hx
  rw [hx, paretoPDF_eq]; rfl

/-- The goal marginal of `heavyTailMeasure η b` has topological support `[0, ∞)`. -/
theorem support_map_heavyGoal {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ((heavyTailMeasure η b).map heavyGoal).support = Ici 0 := by
  rw [map_heavyGoal_heavyTailMeasure hη hb]; exact support_expMeasure zero_lt_one

/-- Lower support endpoint of the goal marginal: `leftEndpoint = 0`. -/
theorem leftEndpoint_map_heavyGoal {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    leftEndpoint ((heavyTailMeasure η b).map heavyGoal) = 0 := by
  rw [map_heavyGoal_heavyTailMeasure hη hb]; exact leftEndpoint_expMeasure zero_lt_one

/-- Upper support endpoint of the goal marginal: `rightEndpoint = ⊤`. -/
theorem rightEndpoint_map_heavyGoal {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    rightEndpoint ((heavyTailMeasure η b).map heavyGoal) = ⊤ := by
  rw [map_heavyGoal_heavyTailMeasure hη hb]; exact rightEndpoint_expMeasure zero_lt_one

/-- Pushforward of `heavyTailMeasure η b` along `heavyProxy` is a probability measure. -/
theorem isProbabilityMeasure_map_heavyProxy {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    IsProbabilityMeasure ((heavyTailMeasure η b).map heavyProxy) :=
  (Measure.isProbabilityMeasure_map_iff measurable_heavyProxy.aemeasurable).mpr
    (isProbabilityMeasure_heavyTailMeasure hη hb)

private lemma measure_eq_zero_of_forall {η b : ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s)
    (h : ∀ p ∈ s, heavyTailDensityReal η b p = 0) : (heavyTailMeasure η b) s = 0 := by
  rw [heavyTailMeasure_def, withDensity_apply _ hs]
  have h0 : ∀ p ∈ s, ENNReal.ofReal (heavyTailDensityReal η b p) = 0 := fun p hp ↦ by
    rw [h p hp, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun hs h0]; simp

/-- For every threshold $m \in \mathbb{R}$, `{p | m < heavyProxy p}` has nonzero measure. -/
theorem measure_heavyProxy_gt_pos {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (m : ℝ) :
    (heavyTailMeasure η b) {p | m < heavyProxy p} ≠ 0 := by
  intro hzero
  have hsub : {p : ℝ × ℝ | m < p.1} ⊆ {p | m < heavyProxy p} ∪ {p | p.2 ≤ η} := fun p hp ↦
    (le_or_gt p.2 η).elim Or.inr fun hp2 ↦
      Or.inl (by change m < p.1 + p.2; change m < p.1 at hp; linarith)
  have hle : (heavyTailMeasure η b) (heavyGoal ⁻¹' Ioi m) ≤
      (heavyTailMeasure η b) {p | m < heavyProxy p} + (heavyTailMeasure η b) {p | p.2 ≤ η} :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have hη0 : (heavyTailMeasure η b) {p | p.2 ≤ η} = 0 :=
    measure_eq_zero_of_forall (measurableSet_Iic.preimage measurable_snd) fun p hp ↦ by
      have hp' : p.2 ≤ η := hp
      rw [heavyTailDensityReal_def]; simp [not_lt.mpr hp']
  rw [hzero, hη0, add_zero] at hle
  have hgoal_zero : ((heavyTailMeasure η b).map heavyGoal) (Ioi m) = 0 := by
    rw [Measure.map_apply measurable_heavyGoal measurableSet_Ioi]
    exact nonpos_iff_eq_zero.mp hle
  rw [map_heavyGoal_heavyTailMeasure hη hb, measure_Ioi_expMeasure zero_lt_one,
    ENNReal.ofReal_eq_zero] at hgoal_zero
  split_ifs at hgoal_zero
  · exact absurd hgoal_zero (not_le.mpr (Real.exp_pos _))
  · linarith

/-- Real-valued probability $\mathbb{P}(M > m) > 0$ for every threshold $m \in \mathbb{R}$. -/
theorem measureReal_heavyProxy_gt_pos {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (m : ℝ) :
    0 < (heavyTailMeasure η b).real {p | m < heavyProxy p} := by
  have _ := isProbabilityMeasure_heavyTailMeasure hη hb
  exact ENNReal.toReal_pos (measure_heavyProxy_gt_pos hη hb m) (measure_ne_top _ _)

/-- Ratio formula expressing `condExpAbove` under `heavyTailMeasure η b` on `{M > m}`. -/
theorem condExpAbove_heavyTailMeasure_eq_div {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    (X : ℝ × ℝ → ℝ) (m : ℝ) :
    condExpAbove (heavyTailMeasure η b) X heavyProxy m =
      (∫ p in {p | m < heavyProxy p}, X p ∂heavyTailMeasure η b) /
        (heavyTailMeasure η b).real {p | m < heavyProxy p} := by
  have _ := isProbabilityMeasure_heavyTailMeasure hη hb
  rw [eq_div_iff (measureReal_heavyProxy_gt_pos hη hb m).ne', mul_comm,
    measureReal_mul_condExpAbove]

/-- Upper support endpoint of the proxy marginal $M = G + \xi$: `rightEndpoint = ⊤`. -/
theorem rightEndpoint_map_heavyProxy {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    rightEndpoint ((heavyTailMeasure η b).map heavyProxy) = ⊤ := by
  have _ := isProbabilityMeasure_heavyTailMeasure hη hb
  have _ := isProbabilityMeasure_map_heavyProxy hη hb
  refine (rightEndpoint_eq_top_iff _).mpr fun m ↦ ?_
  rw [cdf_eq_real, show (Iic m : Set ℝ) = (Ioi m)ᶜ by ext y; simp,
    probReal_compl_eq_one_sub measurableSet_Ioi,
    map_measureReal_apply measurable_heavyProxy measurableSet_Ioi]
  have hpos : 0 < (heavyTailMeasure η b).real (heavyProxy ⁻¹' Ioi m) :=
    measureReal_heavyProxy_gt_pos hη hb m
  linarith

end MarginalsAndEndpoints

section FubiniReductions

private lemma integrable_indicator_heavyTailDensityReal_mul {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    {f : ℝ × ℝ → ℝ} (hf : Integrable f (heavyTailMeasure η b)) (m : ℝ) :
    Integrable
      (({p : ℝ × ℝ | m < heavyProxy p}).indicator fun p ↦ heavyTailDensityReal η b p * f p)
      (volume.prod volume) := by
  have hint : Integrable (fun p ↦ heavyTailDensityReal η b p * f p) :=
    (integrable_withDensity_ofReal_iff (measurable_heavyTailDensityReal η b).aemeasurable
      (Eventually.of_forall (heavyTailDensityReal_nonneg hη hb))).mp hf
  rw [← Measure.volume_eq_prod ℝ ℝ]
  exact (integrable_indicator_iff (measurableSet_Ioi.preimage measurable_heavyProxy)).mpr
    hint.integrableOn

private lemma setIntegral_heavyTailMeasure_eq_prod {η b : ℝ} (hη : 0 < η) (hb : 1 < b)
    (f : ℝ × ℝ → ℝ) (m : ℝ) :
    ∫ p in {p | m < heavyProxy p}, f p ∂heavyTailMeasure η b =
      ∫ p, ({p | m < heavyProxy p}).indicator (fun p ↦ heavyTailDensityReal η b p * f p) p
        ∂(volume.prod volume) := by
  have hS : MeasurableSet {p : ℝ × ℝ | m < heavyProxy p} :=
    measurableSet_Ioi.preimage measurable_heavyProxy
  rw [show (∫ p in {p | m < heavyProxy p}, f p ∂heavyTailMeasure η b) =
      ∫ p, f p ∂(heavyTailMeasure η b).restrict {p | m < heavyProxy p} from rfl,
    heavyTailMeasure_def, restrict_withDensity hS,
    integral_withDensity_ofReal (measurable_heavyTailDensityReal η b).aemeasurable
      (ae_restrict_of_ae (Eventually.of_forall (heavyTailDensityReal_nonneg hη hb))),
    ← integral_indicator hS, Measure.volume_eq_prod ℝ ℝ]
  rfl

private lemma setIntegral_Ioi_zero_split {d : ℝ} (hd : 0 ≤ d) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) :
    ∫ g in Ioi (0 : ℝ), f g = (∫ g in (0 : ℝ)..d, f g) + ∫ g in Ioi d, f g := by
  rw [show (Ioi (0 : ℝ)) = Ioc 0 d ∪ Ioi d from (Ioc_union_Ioi_eq_Ioi hd).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi hd)),
    intervalIntegral.integral_of_le hd]

private lemma inner_integral_heavyTailDensityReal_proxy_gt {η b m : ℝ} (hη : 0 < η)
    (hb : 1 < b) (g : ℝ) :
    (∫ x, ({p : ℝ × ℝ | m < heavyProxy p}).indicator (heavyTailDensityReal η b) (g, x)) =
      if 0 < g then Real.exp (-g * (max η (m - g) / η) ^ (b - 1)) else 0 := by
  by_cases hg : 0 < g
  · simp only [hg, ↓reduceIte]
    have hcongr :
        (fun x ↦ ({p : ℝ × ℝ | m < heavyProxy p}).indicator (heavyTailDensityReal η b) (g, x)) =
          (Ioi (max η (m - g))).indicator fun x ↦
            g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1) := by
      ext x
      by_cases hx : max η (m - g) < x
      · have hxη : η < x := (le_max_left η (m - g)).trans_lt hx
        have hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p} := by
          have : m - g < x := (le_max_right η (m - g)).trans_lt hx
          change m < g + x; linarith
        rw [indicator_of_mem hmemS, indicator_of_mem hx, heavyTailDensityReal_def]; simp [hg, hxη]
      · conv_rhs => rw [indicator_of_notMem hx]
        by_cases hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p}
        · rw [indicator_of_mem hmemS, heavyTailDensityReal_def]
          have hxm : m - g < x := by change m < g + x at hmemS; linarith
          simp [show ¬ η < x from fun h ↦ hx (max_lt h hxm)]
        · exact indicator_of_notMem hmemS _
    rw [hcongr, integral_indicator measurableSet_Ioi,
      setIntegral_Ioi_heavyKernel hη hb hg (le_max_left η (m - g))]
  · simp only [hg, ↓reduceIte]
    have hzero :
        (fun x ↦ ({p : ℝ × ℝ | m < heavyProxy p}).indicator (heavyTailDensityReal η b) (g, x)) =
          0 := by
      ext x
      by_cases hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p}
      · rw [indicator_of_mem hmemS, Pi.zero_apply, heavyTailDensityReal_def]; simp [hg]
      · exact indicator_of_notMem hmemS _
    rw [hzero]; simp

/-- Exact Fubini reduction of $\mathbb{P}(G + \xi > m)$ (`appendix.tex:679-703`). -/
theorem measureReal_heavyProxy_gt {η b m : ℝ} (hη : 0 < η) (hb : 1 < b) (hm : η < m) :
    (heavyTailMeasure η b).real {p | m < heavyProxy p} =
      (∫ g in (0 : ℝ)..(m - η), Real.exp (-g * ((m - g) / η) ^ (b - 1))) +
        Real.exp (-(m - η)) := by
  have _ := isProbabilityMeasure_heavyTailMeasure hη hb
  have hint_ind := integrable_indicator_heavyTailDensityReal_mul hη hb (integrable_const (1 : ℝ)) m
  simp only [mul_one] at hint_ind
  rw [show (heavyTailMeasure η b).real {p | m < heavyProxy p} =
      ∫ _ in {p | m < heavyProxy p}, (1 : ℝ) ∂heavyTailMeasure η b by simp,
    setIntegral_heavyTailMeasure_eq_prod hη hb (fun _ ↦ 1) m]
  simp only [mul_one]
  rw [integral_prod _ hint_ind]
  have houter_int := hint_ind.integral_prod_left
  have hcongr :
      (fun g ↦ ∫ x, ({p | m < heavyProxy p}).indicator (heavyTailDensityReal η b) (g, x)) =
        (Ioi (0 : ℝ)).indicator fun g ↦ Real.exp (-g * (max η (m - g) / η) ^ (b - 1)) := by
    ext g; rw [inner_integral_heavyTailDensityReal_proxy_gt hη hb g]
    by_cases hg : 0 < g <;> simp [hg]
  rw [hcongr] at houter_int ⊢
  rw [integral_indicator measurableSet_Ioi,
    setIntegral_Ioi_zero_split (by linarith : 0 ≤ m - η)
      ((integrable_indicator_iff measurableSet_Ioi).mp houter_int)]
  congr 1
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun g hg ↦ ?_)
    rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ m - η)] at hg
    simp only [max_eq_right (by linarith [hg.2] : η ≤ m - g)]
  · have hEq : EqOn (fun g ↦ Real.exp (-g * (max η (m - g) / η) ^ (b - 1)))
        (fun g ↦ Real.exp (-g)) (Ioi (m - η)) := fun g hg ↦ by
      have hg' : m - η < g := hg
      simp only [max_eq_left (by linarith : m - g ≤ η), div_self hη.ne', Real.one_rpow, mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_exp_neg_Ioi]

/-- Global integrability of `heavyGoal` under `heavyTailMeasure η b` for $\eta > 0$ and $b > 1$. -/
theorem integrable_heavyGoal_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    Integrable heavyGoal (heavyTailMeasure η b) := by
  have _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hmap : Integrable (id : ℝ → ℝ) ((heavyTailMeasure η b).map heavyGoal) := by
    rw [map_heavyGoal_heavyTailMeasure hη hb]
    exact (memLp_id_expMeasure zero_lt_one).integrable one_le_two
  exact (integrable_map_measure aestronglyMeasurable_id measurable_heavyGoal.aemeasurable).mp hmap

/-- `heavyGoal` is integrable on every proxy superlevel set `{p | m < heavyProxy p}`. -/
theorem integrableOn_heavyGoal_heavyProxy_gt {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (m : ℝ) :
    IntegrableOn heavyGoal {p | m < heavyProxy p} (heavyTailMeasure η b) :=
  (integrable_heavyGoal_heavyTailMeasure hη hb).integrableOn

/-- Exact Fubini reduction of $\int_{\{M > m\}} G\,\mathrm{d}\mathbb{P}$
(`appendix.tex:720-723`). -/
theorem setIntegral_heavyGoal_heavyProxy_gt {η b m : ℝ} (hη : 0 < η) (hb : 1 < b)
    (hm : η < m) :
    ∫ p in {p | m < heavyProxy p}, heavyGoal p ∂heavyTailMeasure η b =
      (∫ g in (0 : ℝ)..(m - η), g * Real.exp (-g * ((m - g) / η) ^ (b - 1))) +
        (m - η + 1) * Real.exp (-(m - η)) := by
  have hint_ind := integrable_indicator_heavyTailDensityReal_mul hη hb
    (integrable_heavyGoal_heavyTailMeasure hη hb) m
  rw [setIntegral_heavyTailMeasure_eq_prod hη hb heavyGoal m, integral_prod _ hint_ind]
  have houter_int := hint_ind.integral_prod_left
  have hcongr :
      (fun g ↦ ∫ x, ({p | m < heavyProxy p}).indicator
        (fun p ↦ heavyTailDensityReal η b p * heavyGoal p) (g, x)) =
        (Ioi (0 : ℝ)).indicator fun g ↦ g * Real.exp (-g * (max η (m - g) / η) ^ (b - 1)) := by
    ext g
    have hpull :
        (fun x ↦ ({p | m < heavyProxy p}).indicator
          (fun p ↦ heavyTailDensityReal η b p * heavyGoal p) (g, x)) =
          fun x ↦ g * ({p | m < heavyProxy p}).indicator (heavyTailDensityReal η b) (g, x) := by
      ext x
      by_cases hmem : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p}
      · rw [indicator_of_mem hmem, indicator_of_mem hmem]; simp [mul_comm]
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, mul_zero]
    rw [hpull, integral_const_mul, inner_integral_heavyTailDensityReal_proxy_gt hη hb g]
    by_cases hg : 0 < g <;> simp [hg]
  rw [hcongr] at houter_int ⊢
  rw [integral_indicator measurableSet_Ioi,
    setIntegral_Ioi_zero_split (by linarith : 0 ≤ m - η)
      ((integrable_indicator_iff measurableSet_Ioi).mp houter_int)]
  congr 1
  · refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun g hg ↦ ?_)
    rw [uIoc_of_le (by linarith : (0 : ℝ) ≤ m - η)] at hg
    simp only [max_eq_right (by linarith [hg.2] : η ≤ m - g)]
  · have hEq : EqOn (fun g ↦ g * Real.exp (-g * (max η (m - g) / η) ^ (b - 1)))
        (fun g ↦ g * Real.exp (-(1 : ℝ) * g)) (Ioi (m - η)) := fun g hg ↦ by
      have hg' : m - η < g := hg
      simp only [max_eq_left (by linarith : m - g ≤ η), div_self hη.ne', Real.one_rpow]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,
      setIntegral_Ioi_mul_exp_neg_mul zero_lt_one (by linarith : 0 ≤ m - η)]
    ring_nf

/-- Global integrability of `heavyNoise` under `heavyTailMeasure η b` when $\eta > 0$, $b > 2$. -/
theorem integrable_heavyNoise_heavyTailMeasure {η b : ℝ} (hη : 0 < η) (hb : 2 < b) :
    Integrable heavyNoise (heavyTailMeasure η b) := by
  have hmap : Integrable (id : ℝ → ℝ) ((heavyTailMeasure η b).map heavyNoise) := by
    rw [map_heavyNoise_heavyTailMeasure hη (by linarith)]
    exact (integrable_id_paretoMeasure_iff hη (by linarith : 0 < b - 1)).mpr
      (by linarith : 1 < b - 1)
  exact (integrable_map_measure aestronglyMeasurable_id measurable_heavyNoise.aemeasurable).mp hmap

/-- `heavyNoise` is integrable on `{p | m < heavyProxy p}` when $\eta > 0$ and $b > 2$. -/
theorem integrableOn_heavyNoise_heavyProxy_gt {η b : ℝ} (hη : 0 < η) (hb : 2 < b) (m : ℝ) :
    IntegrableOn heavyNoise {p | m < heavyProxy p} (heavyTailMeasure η b) :=
  (integrable_heavyNoise_heavyTailMeasure hη hb).integrableOn

private lemma inner_integral_heavyNoise_proxy_gt {η b m : ℝ} (hη : 0 < η) (x : ℝ) :
    (∫ g, ({p : ℝ × ℝ | m < heavyProxy p}).indicator
        (fun p ↦ heavyTailDensityReal η b p * heavyNoise p) (g, x)) =
      if η < x then
        (b - 1) * (max 0 (m - x) + η ^ (b - 1) / x ^ (b - 1)) *
          Real.exp (-max 0 (m - x) * (x / η) ^ (b - 1))
      else 0 := by
  by_cases hx : η < x
  · simp only [hx, ↓reduceIte]
    have hx0 : 0 < x := hη.trans hx
    set a := (x / η) ^ (b - 1)
    have ha : 0 < a := by positivity
    set M := max (0 : ℝ) (m - x)
    have hxpow : x ^ (b - 2) * x = x ^ (b - 1) := by
      have h := Real.rpow_add hx0 (b - 2) 1
      rw [Real.rpow_one, show b - 2 + 1 = b - 1 by ring] at h
      exact h.symm
    have hadiv : x ^ (b - 1) / η ^ (b - 1) = a := (Real.div_rpow hx0.le hη.le (b - 1)).symm
    have hcongr :
        (fun g ↦ ({p : ℝ × ℝ | m < heavyProxy p}).indicator
            (fun p ↦ heavyTailDensityReal η b p * heavyNoise p) (g, x)) =
          (Ioi M).indicator fun g ↦ ((b - 1) * a) * (g * Real.exp (-a * g)) := by
      ext g
      by_cases hg : M < g
      · have hg0 : 0 < g := (le_max_left 0 (m - x)).trans_lt hg
        have hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p} := by
          have : m - x < g := (le_max_right 0 (m - x)).trans_lt hg
          change m < g + x; linarith
        rw [indicator_of_mem hmemS, indicator_of_mem hg, heavyTailDensityReal_def]
        simp only [hg0, hx, and_self, ↓reduceIte, heavyNoise_apply]
        calc
          g * Real.exp (-g * (x / η) ^ (b - 1)) * (x ^ (b - 2) / η ^ (b - 1)) * (b - 1) * x =
              (b - 1) * ((x ^ (b - 2) * x) / η ^ (b - 1)) * (g * Real.exp (-a * g)) := by
            simp only [a]; ring_nf
          _ = ((b - 1) * a) * (g * Real.exp (-a * g)) := by rw [hxpow, hadiv]
      · conv_rhs => rw [indicator_of_notMem hg]
        by_cases hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p}
        · rw [indicator_of_mem hmemS, heavyTailDensityReal_def]
          have hsub : m - x < g := by change m < g + x at hmemS; linarith
          simp [show ¬ 0 < g from fun h ↦ hg (max_lt h hsub)]
        · exact indicator_of_notMem hmemS _
    rw [hcongr, integral_indicator measurableSet_Ioi, integral_const_mul,
      setIntegral_Ioi_mul_exp_neg_mul ha (le_max_left 0 (m - x))]
    have hainv : 1 / a = η ^ (b - 1) / x ^ (b - 1) := by rw [← hadiv, one_div, inv_div]
    have hmul : ((b - 1) * a) * ((M / a + 1 / a ^ 2) * Real.exp (-a * M)) =
        (b - 1) * (M + 1 / a) * Real.exp (-M * a) := by field_simp [ha.ne']
    rw [hmul, hainv]
  · simp only [hx, ↓reduceIte]
    have hzero :
        (fun g ↦ ({p : ℝ × ℝ | m < heavyProxy p}).indicator
            (fun p ↦ heavyTailDensityReal η b p * heavyNoise p) (g, x)) = 0 := by
      ext g
      by_cases hmemS : (g, x) ∈ {p : ℝ × ℝ | m < heavyProxy p}
      · rw [indicator_of_mem hmemS, Pi.zero_apply, heavyTailDensityReal_def]; simp [hx]
      · exact indicator_of_notMem hmemS _
    rw [hzero]; simp

private lemma intervalIntegrable_heavyNoise_term1 {η b m : ℝ} (hη : 0 < η) (hm : η < m) :
    IntervalIntegrable (fun u ↦ u * Real.exp (-u * ((m - u) / η) ^ (b - 1))) volume 0 (m - η) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ m - η)]
  refine continuousOn_id.mul (ContinuousOn.rexp (continuousOn_id.neg.mul ?_))
  exact ContinuousOn.rpow_const ((continuousOn_const.sub continuousOn_id).div_const η) fun u hu ↦
    Or.inl (div_pos (by linarith [hu.2]) hη).ne'

private lemma intervalIntegrable_heavyNoise_term2 {η b m : ℝ} (hη : 0 < η) (hm : η < m) :
    IntervalIntegrable
      (fun u ↦ η ^ (b - 1) / (m - u) ^ (b - 1) * Real.exp (-u * ((m - u) / η) ^ (b - 1)))
      volume 0 (m - η) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ m - η)]
  have hpos : ∀ u ∈ Icc (0 : ℝ) (m - η), 0 < m - u := fun u hu ↦ by linarith [hu.2]
  have hpow : ContinuousOn (fun u ↦ (m - u) ^ (b - 1)) (Icc 0 (m - η)) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun u hu ↦
      Or.inl (hpos u hu).ne'
  refine (continuousOn_const.div hpow fun u hu ↦
    (Real.rpow_pos_of_pos (hpos u hu) _).ne').mul (ContinuousOn.rexp (continuousOn_id.neg.mul ?_))
  exact ContinuousOn.rpow_const ((continuousOn_const.sub continuousOn_id).div_const η) fun u hu ↦
    Or.inl (div_pos (hpos u hu) hη).ne'

/-- Exact Fubini reduction of $\int_{\{M > m\}} \xi\,\mathrm{d}\mathbb{P}$
(`appendix.tex:760-781`). -/
theorem setIntegral_heavyNoise_heavyProxy_gt {η b m : ℝ} (hη : 0 < η) (hb : 2 < b)
    (hm : η < m) :
    ∫ p in {p | m < heavyProxy p}, heavyNoise p ∂heavyTailMeasure η b =
      (b - 1) * (∫ u in (0 : ℝ)..(m - η), u * Real.exp (-u * ((m - u) / η) ^ (b - 1))) +
        (b - 1) * (∫ u in (0 : ℝ)..(m - η),
          η ^ (b - 1) / (m - u) ^ (b - 1) * Real.exp (-u * ((m - u) / η) ^ (b - 1))) +
        (b - 1) * η ^ (b - 1) / ((b - 2) * m ^ (b - 2)) := by
  have hint_ind := integrable_indicator_heavyTailDensityReal_mul hη (by linarith)
    (integrable_heavyNoise_heavyTailMeasure hη hb) m
  rw [setIntegral_heavyTailMeasure_eq_prod hη (by linarith) heavyNoise m,
    integral_prod_symm _ hint_ind]
  have houter_int := hint_ind.integral_prod_right
  let J : ℝ → ℝ := fun x ↦ (b - 1) * (max 0 (m - x) + η ^ (b - 1) / x ^ (b - 1)) *
    Real.exp (-max 0 (m - x) * (x / η) ^ (b - 1))
  have hcongr :
      (fun x ↦ ∫ g, ({p | m < heavyProxy p}).indicator
        (fun p ↦ heavyTailDensityReal η b p * heavyNoise p) (g, x)) = (Ioi η).indicator J := by
    ext x; rw [inner_integral_heavyNoise_proxy_gt hη x]
    by_cases hx : η < x <;> simp [J, hx]
  rw [hcongr] at houter_int ⊢
  have hJ_on : IntegrableOn J (Ioi η) := (integrable_indicator_iff measurableSet_Ioi).mp houter_int
  rw [integral_indicator measurableSet_Ioi,
    show Ioi η = Ioc η m ∪ Ioi m from (Ioc_union_Ioi_eq_Ioi hm.le).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hJ_on.mono_set Ioc_subset_Ioi_self) (hJ_on.mono_set (Ioi_subset_Ioi hm.le))]
  congr 1
  · let K : ℝ → ℝ := fun x ↦
      (b - 1) * ((m - x) * Real.exp (-(m - x) * (x / η) ^ (b - 1))) +
        (b - 1) * (η ^ (b - 1) / x ^ (b - 1) * Real.exp (-(m - x) * (x / η) ^ (b - 1)))
    have hJK : EqOn J K (Ioc η m) := fun x hx ↦ by
      simp only [J, K, max_eq_right (by linarith [hx.2] : (0 : ℝ) ≤ m - x)]; ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioc hJK, ← intervalIntegral.integral_of_le hm.le]
    have hsub := intervalIntegral.integral_comp_sub_left (f := K) (a := (0 : ℝ)) (b := m - η) m
    rw [show m - (m - η) = η by ring, sub_zero] at hsub
    rw [← hsub, show (fun u ↦ K (m - u)) = fun u ↦
        (b - 1) * (u * Real.exp (-u * ((m - u) / η) ^ (b - 1))) +
          (b - 1) * (η ^ (b - 1) / (m - u) ^ (b - 1) * Real.exp (-u * ((m - u) / η) ^ (b - 1))) by
      ext u; simp only [K, sub_sub_cancel],
      intervalIntegral.integral_add
        ((intervalIntegrable_heavyNoise_term1 hη hm).const_mul (b - 1))
        ((intervalIntegrable_heavyNoise_term2 hη hm).const_mul (b - 1)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · have hm0 : 0 < m := hη.trans hm
    have hEq : EqOn J (fun x ↦ ((b - 1) * η ^ (b - 1)) * x ^ (1 - b)) (Ioi m) := fun x hx ↦ by
      have hx' : m < x := hx
      have hx0 : 0 < x := hm0.trans hx'
      simp only [J, max_eq_left (by linarith : m - x ≤ 0), zero_add, neg_zero, zero_mul,
        Real.exp_zero, mul_one]
      rw [show (1 - b : ℝ) = -(b - 1) by ring, Real.rpow_neg hx0.le, div_eq_mul_inv]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : 1 - b < -1) hm0]
    have hpow : m ^ (1 - b + 1) = (m ^ (b - 2))⁻¹ := by
      rw [show (1 - b + 1 : ℝ) = -(b - 2) by ring, Real.rpow_neg hm0.le]
    have hb2 : b - 2 ≠ 0 := by linarith
    have hmp : m ^ (b - 2) ≠ 0 := (Real.rpow_pos_of_pos hm0 (b - 2)).ne'
    rw [hpow, show (1 - b + 1 : ℝ) = -(b - 2) by ring]
    field_simp [hb2, hmp]

end FubiniReductions

section NonIntegrabilityCounterexample

private lemma condMeasureAbove_eq_smul_restrict {η b : ℝ} (m : ℝ) :
    condMeasureAbove (heavyTailMeasure η b) heavyProxy m =
      ((heavyTailMeasure η b) {p | m < heavyProxy p})⁻¹ •
        (heavyTailMeasure η b).restrict {p | m < heavyProxy p} := by
  rw [condMeasureAbove_def]
  ext t ht
  rw [ProbabilityTheory.cond_apply' ht, smul_apply, Measure.restrict_apply ht,
    smul_eq_mul, inter_comm]

/-- For $1 < b \le 2$ and all $m \in \mathbb{R}$, `heavyNoise` is not integrable under
`condMeasureAbove (heavyTailMeasure η b) heavyProxy m`. -/
theorem not_integrable_heavyNoise_condMeasureAbove_of_le_two {η b : ℝ}
    (hη : 0 < η) (hb1 : 1 < b) (hb2 : b ≤ 2) (m : ℝ) :
    ¬ Integrable heavyNoise (condMeasureAbove (heavyTailMeasure η b) heavyProxy m) := by
  intro hInt
  let μ := heavyTailMeasure η b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_heavyTailMeasure hη hb1
  let S : Set (ℝ × ℝ) := {p | m < heavyProxy p}
  have hinv_ne0 : (μ S)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top μ S)
  have hinv_ne_top : (μ S)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr (measure_heavyProxy_gt_pos hη hb1 m)
  rw [condMeasureAbove_eq_smul_restrict m] at hInt
  have hIntS : IntegrableOn heavyNoise S μ :=
    (integrable_smul_measure hinv_ne0 hinv_ne_top).mp hInt
  let K : ℝ := max η m
  let T : Set (ℝ × ℝ) := heavyNoise ⁻¹' Ioi K
  have hIntT1 : IntegrableOn heavyNoise (T ∩ {p | 0 < p.1}) μ :=
    hIntS.mono_set fun p ⟨hpT, hp1⟩ ↦ by
      have : m ≤ K := le_max_right η m
      change K < p.2 at hpT; change 0 < p.1 at hp1; change m < p.1 + p.2; linarith
  have hg0 : μ {p | p.1 ≤ 0} = 0 :=
    measure_eq_zero_of_forall (measurableSet_Iic.preimage measurable_fst) fun p hp ↦ by
      have hp' : p.1 ≤ 0 := hp
      rw [heavyTailDensityReal_def]; simp [not_lt.mpr hp']
  have hIntT2 : IntegrableOn heavyNoise (T ∩ {p | p.1 ≤ 0}) μ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_right hg0)]
    exact integrable_zero_measure
  have hT_union : T = (T ∩ {p | 0 < p.1}) ∪ (T ∩ {p | p.1 ≤ 0}) := by
    ext p; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hp ↦ (lt_or_ge 0 p.1).elim (fun h ↦ Or.inl ⟨hp, h⟩) (fun h ↦ Or.inr ⟨hp, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hIntT : IntegrableOn heavyNoise T μ := hT_union ▸ hIntT1.union hIntT2
  have hInt_ind : Integrable ((Ioi K).indicator id ∘ heavyNoise) μ := by
    rw [show (Ioi K).indicator id ∘ heavyNoise = T.indicator heavyNoise by
      ext p; by_cases hp : K < p.2 <;> simp [T, hp]]
    exact (integrable_indicator_iff (measurableSet_Ioi.preimage measurable_heavyNoise)).mpr hIntT
  have hInt_pareto_tail : IntegrableOn (id : ℝ → ℝ) (Ioi K) (paretoMeasure η (b - 1)) := by
    have hmap := (integrable_map_measure (aestronglyMeasurable_id.indicator measurableSet_Ioi)
      measurable_heavyNoise.aemeasurable).mpr hInt_ind
    rw [map_heavyNoise_heavyTailMeasure hη hb1] at hmap
    exact (integrable_indicator_iff measurableSet_Ioi).mp hmap
  have _ := isProbabilityMeasure_paretoMeasure hη (by linarith : 0 < b - 1)
  have hInt_Ici : IntegrableOn (id : ℝ → ℝ) (Ici η) (paretoMeasure η (b - 1)) := by
    rw [← Icc_union_Ioi_eq_Ici (le_max_left η m)]
    exact continuous_id.integrableOn_Icc.union hInt_pareto_tail
  have hInt_all : Integrable (id : ℝ → ℝ) (paretoMeasure η (b - 1)) := by
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_paretoMeasure_mem_Ici η (b - 1))]
      at hInt_Ici
  exact not_integrable_id_paretoMeasure hη (by linarith : 0 < b - 1) (by linarith : b - 1 ≤ 1)
    hInt_all

/-- For $1 < b < 2$, the asymptotic $\mathbb{E}[\xi \mid M > m] \sim m (b - 1) / (b - 2)$ of
 (`results.tex:227-232`, Lemma 4.2) fails. -/
theorem not_lemma_esp_noise_heavy_of_lt_two {η b : ℝ}
    (hη : 0 < η) (hb1 : 1 < b) (hb2 : b < 2) :
    ¬ (condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy ~[atTop]
        fun m ↦ m * (b - 1) / (b - 2)) := by
  intro hEq
  have hzero : condExpAbove (heavyTailMeasure η b) heavyNoise heavyProxy = fun _ ↦ (0 : ℝ) := by
    ext m; rw [condExpAbove_eq_integral]
    exact integral_undef (not_integrable_heavyNoise_condMeasureAbove_of_le_two hη hb1 hb2.le m)
  rw [hzero] at hEq
  obtain ⟨R, hR⟩ := eventually_atTop.mp (isEquivalent_zero_iff_eventually_zero.mp hEq.symm)
  have hm₀_pos : 0 < max (1 : ℝ) R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R)
  exact div_ne_zero (mul_ne_zero hm₀_pos.ne' (by linarith)) (by linarith)
    (hR (max 1 R) (le_max_right 1 R))

end NonIntegrabilityCounterexample

end Papers.arxiv_2505_23445

end
