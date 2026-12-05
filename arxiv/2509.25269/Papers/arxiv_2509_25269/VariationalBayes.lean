module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Welker, Lorenz Kuger, Tim Roith,
   Berthy Feng, Martin Burger, Timo Gerkmann, Henry Chapman, "Position-Blind Ptychography:
   Viability of image reconstruction via data-driven variational inference", arXiv:2509.25269
   (v1), https://arxiv.org/abs/2509.25269v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Optimization.FirstOrder.AlternatingMinimization.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Tilted
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

/-!
# Position-Blind Ptychography: Variational Bayes, Gaussian Entropy, and Challis–Barber Convexity

Formalization (under standard Lean axioms) of Sections 3.1–3.3 (`sections/3recmethods.tex`,
`sections/3_01_cvg_analysis.tex`) of `arXiv:2509.25269v1`: Bayesian posteriors, VI–KL / ELBO
equivalence, mean-field splitting, CAVI coordinate Gibbs optimality, real and proper complex
Gaussian variational differential entropies (with strict concavity and compiled-source
counterexamples), Challis–Barber reparametrization convexity, and Prékopa–Leindler marginal
log-concavity.
-/

@[expose] public section
namespace Papers.arxiv_2509_25269
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal Topology BigOperators Matrix ComplexOrder RealInnerProductSpace

/-! ### 1. Bayesian Posteriors and Variational Inference Equivalence -/
section BayesianPosteriors
variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
/-- Bayesian posterior measure proportional to `exp(-nll x)` tilted from `p_prior`. -/
noncomputable def bayesPosterior (p_prior : Measure X) (nll : X → ℝ) : Measure X :=
  p_prior.tilted fun x ↦ -nll x
theorem bayesPosterior_def (p_prior : Measure X) (nll : X → ℝ) :
    bayesPosterior p_prior nll = p_prior.tilted fun x ↦ -nll x := rfl
/-- Model evidence (partition function) `∫ exp(-nll x) ∂p_prior`. -/
noncomputable def bayesEvidence (p_prior : Measure X) (nll : X → ℝ) : ℝ :=
  ∫ x, Real.exp (-nll x) ∂p_prior
theorem bayesEvidence_def (p_prior : Measure X) (nll : X → ℝ) :
    bayesEvidence p_prior nll = ∫ x, Real.exp (-nll x) ∂p_prior := rfl
theorem integrable_exp_neg_nll {p_prior : Measure X} [IsProbabilityMeasure p_prior]
    {nll : X → ℝ} (hm : AEMeasurable nll p_prior) (h0 : 0 ≤ᵐ[p_prior] nll) :
    Integrable (fun x ↦ Real.exp (-nll x)) p_prior :=
  (integrable_const 1).mono' hm.neg.exp.aestronglyMeasurable
    (by filter_upwards [h0] with x hx; simpa [Real.abs_exp] using hx)
theorem bayesEvidence_pos_le_one {p_prior : Measure X} [IsProbabilityMeasure p_prior]
    {nll : X → ℝ} (hm : AEMeasurable nll p_prior) (h0 : 0 ≤ᵐ[p_prior] nll) :
    0 < bayesEvidence p_prior nll ∧ bayesEvidence p_prior nll ≤ 1 :=
  ⟨integral_exp_pos (integrable_exp_neg_nll hm h0), (integral_mono_ae (integrable_exp_neg_nll hm h0)
    (integrable_const 1) (by filter_upwards [h0] with x hx; simpa using hx)).trans_eq (by simp)⟩
theorem isProbabilityMeasure_bayesPosterior {p_prior : Measure X} [IsProbabilityMeasure p_prior]
    {nll : X → ℝ} (hm : AEMeasurable nll p_prior) (h0 : 0 ≤ᵐ[p_prior] nll) :
    IsProbabilityMeasure (bayesPosterior p_prior nll) :=
  isProbabilityMeasure_tilted (integrable_exp_neg_nll hm h0)
theorem klDiv_bayesPosterior_add_ofReal_neg_log {q p_prior : Measure X} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_prior] {nll : X → ℝ} (hm : AEMeasurable nll p_prior)
    (h0 : 0 ≤ᵐ[p_prior] nll) :
    klDiv q (bayesPosterior p_prior nll) + ENNReal.ofReal (-Real.log (bayesEvidence p_prior nll)) =
      (∫⁻ x, ENNReal.ofReal (nll x) ∂q) + klDiv q p_prior :=
  TauCeti.klDiv_tilted_neg_add_ofReal_neg_log hm h0
theorem klDiv_bayesPosterior_ne_top_iff {q p_prior : Measure X} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_prior] {nll : X → ℝ} (hm : AEMeasurable nll p_prior)
    (h0 : 0 ≤ᵐ[p_prior] nll) :
    klDiv q (bayesPosterior p_prior nll) ≠ ∞ ↔ Integrable nll q ∧ klDiv q p_prior ≠ ∞ := by
  have hid := klDiv_bayesPosterior_add_ofReal_neg_log (q := q) hm h0
  refine ⟨fun hne ↦ ?_, fun ⟨hi, hkl⟩ ↦ (ENNReal.add_ne_top.mp (hid ▸ ENNReal.add_ne_top.mpr
    ⟨(lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
      ((klDiv_ne_top_iff.mp hkl).1.ae_le h0)).mpr hi, hkl⟩)).1⟩
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp (hid ▸ ENNReal.add_ne_top.mpr ⟨hne, by simp⟩)
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable (hm.mono_ac (klDiv_ne_top_iff.mp
    h2).1).aestronglyMeasurable ((klDiv_ne_top_iff.mp h2).1.ae_le h0)).mp h1, h2⟩
theorem toReal_klDiv_bayesPosterior_eq {q p_prior : Measure X} [IsProbabilityMeasure q]
    [IsProbabilityMeasure p_prior] {nll : X → ℝ} (hm : AEMeasurable nll p_prior)
    (h0 : 0 ≤ᵐ[p_prior] nll) (hi : Integrable nll q) (hkl : klDiv q p_prior ≠ ∞) :
    (klDiv q (bayesPosterior p_prior nll)).toReal =
      (∫ x, nll x ∂q) + (klDiv q p_prior).toReal + Real.log (bayesEvidence p_prior nll) := by
  have hZ := bayesEvidence_pos_le_one hm h0
  have hq0 : 0 ≤ᵐ[q] nll := (klDiv_ne_top_iff.mp hkl).1.ae_le h0
  have hid := congrArg ENNReal.toReal (klDiv_bayesPosterior_add_ofReal_neg_log (q := q) hm h0)
  rw [ENNReal.toReal_add ((klDiv_bayesPosterior_ne_top_iff hm h0).mpr ⟨hi, hkl⟩)
      ENNReal.ofReal_ne_top, ENNReal.toReal_add ((lintegral_ofReal_ne_top_iff_integrable
      hi.aestronglyMeasurable hq0).mpr hi) hkl, ENNReal.toReal_ofReal (neg_nonneg.mpr
      (Real.log_nonpos hZ.1.le hZ.2)), ← ofReal_integral_eq_lintegral_ofReal hi hq0,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hq0)] at hid; linarith
/-- Negative ELBO objective `E_q[nll - logPrior] - H(q)` with Lebesgue differential entropy. -/
noncomputable def viNegElbo (m : Measure X) (logPrior nll : X → ℝ) (q : Measure X) : EReal :=
  ((∫ x, nll x ∂q : ℝ) : EReal) - ((∫ x, logPrior x ∂q : ℝ) : EReal) - relDiffEntropy m q
theorem viNegElbo_def (m : Measure X) (logPrior nll : X → ℝ) (q : Measure X) :
    viNegElbo m logPrior nll q =
      ((∫ x, nll x ∂q : ℝ) : EReal) - ((∫ x, logPrior x ∂q : ℝ) : EReal) - relDiffEntropy m q :=
  rfl
/-- Lebesgue-density decomposition of posterior KL via `relDiffEntropy`. -/
theorem klDiv_bayesPosterior_eq_viNegElbo {m q : Measure X} [NeZero m] [IsProbabilityMeasure q]
    {logPrior nll : X → ℝ} (hexpP : Integrable (fun x ↦ Real.exp (logPrior x)) m)
    (hiP : Integrable logPrior q) (hiN : Integrable nll q)
    (hmN : AEMeasurable nll (m.tilted logPrior)) (h0 : ∀ x, 0 ≤ nll x) :
    (klDiv q (bayesPosterior (m.tilted logPrior) nll) : EReal) = viNegElbo m logPrior nll q +
      ((Real.log (∫ x, Real.exp (logPrior x) ∂m) +
        Real.log (bayesEvidence (m.tilted logPrior) nll) : ℝ) : EReal) := by
  have _ := isProbabilityMeasure_tilted hexpP
  have hZ := bayesEvidence_pos_le_one hmN (ae_of_all _ h0)
  have hid := congrArg (fun x : ℝ≥0∞ ↦ (x : EReal))
    (klDiv_bayesPosterior_add_ofReal_neg_log (q := q) hmN (ae_of_all _ h0))
  have htilt := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := q) hexpP hiP
  simp only [probReal_univ, one_mul, ← EReal.coe_one, EReal.add_sub_cancel_right] at htilt
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left
      (neg_nonneg.mpr (Real.log_nonpos hZ.1.le hZ.2)), ← ofReal_integral_eq_lintegral_ofReal hiN
      (ae_of_all _ h0), EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg h0), htilt,
    ← neg_neg (TauCeti.boltzmannEntropy m q), ← relDiffEntropy_def] at hid
  set a : EReal := (klDiv q (bayesPosterior (m.tilted logPrior) nll) : EReal)
  rcases eq_or_ne (TauCeti.boltzmannEntropy m q) ⊤ with htop | hntop
  · have hrel : relDiffEntropy m q = ⊥ := by rw [relDiffEntropy_def, htop]; rfl
    rw [hrel, EReal.neg_bot, EReal.top_sub_coe, EReal.top_add_coe] at hid; have ha_top : a = ⊤ := by
      by_contra h; lift a to ℝ using ⟨h, EReal.coe_ennreal_ne_bot _⟩ with ar; simp at hid
    rw [ha_top, viNegElbo, hrel]; simp [sub_eq_add_neg]
  · lift (TauCeti.boltzmannEntropy m q) to ℝ using
      ⟨hntop, TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexpP hiP⟩ with b hb
    have hrel : relDiffEntropy m q = ((-b : ℝ) : EReal) := by rw [relDiffEntropy_def, ← hb]; rfl
    rw [hrel] at hid; have ha_top : a ≠ ⊤ := fun ht ↦ by
      rw [ht, EReal.top_add_coe] at hid; norm_cast at hid; exact EReal.top_ne_coe _ hid
    lift a to ℝ using ⟨ha_top, EReal.coe_ennreal_ne_bot _⟩ with ar
    norm_cast at hid; rw [viNegElbo, hrel]; norm_cast; linarith
theorem isMinOn_klDiv_bayesPosterior_iff_elbo {p_prior : Measure X} [IsProbabilityMeasure p_prior]
    {nll : X → ℝ} (hm : AEMeasurable nll p_prior) (h0 : 0 ≤ᵐ[p_prior] nll) {Q : Set (Measure X)}
    (hQ : ∀ q ∈ Q, IsProbabilityMeasure q) {q_star : Measure X} (hq_star : q_star ∈ Q) :
    IsMinOn (fun q ↦ klDiv q (bayesPosterior p_prior nll)) Q q_star ↔
      IsMinOn (fun q ↦ (∫⁻ x, ENNReal.ofReal (nll x) ∂q) + klDiv q p_prior) Q q_star := by
  have hid (q) (hq : q ∈ Q) := have := hQ q hq; klDiv_bayesPosterior_add_ofReal_neg_log (q := q)
    hm h0
  simp only [isMinOn_iff]; refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ (ENNReal.add_le_add_iff_right
    ENNReal.ofReal_ne_top).mp (by rw [hid q_star hq_star, hid q hq]; exact h q hq)⟩
  rw [← hid q_star hq_star, ← hid q hq]; exact add_le_add (h q hq) le_rfl
theorem isMinOn_toReal_klDiv_bayesPosterior_iff_elbo {p_prior : Measure X}
    [IsProbabilityMeasure p_prior] {nll : X → ℝ} (hm : AEMeasurable nll p_prior)
    (h0 : 0 ≤ᵐ[p_prior] nll) {Q : Set (Measure X)}
    (hQ : ∀ q ∈ Q, IsProbabilityMeasure q ∧ Integrable nll q ∧ klDiv q p_prior ≠ ∞)
    {q_star : Measure X} (hq_star : q_star ∈ Q) :
    IsMinOn (fun q ↦ (klDiv q (bayesPosterior p_prior nll)).toReal) Q q_star ↔
      IsMinOn (fun q ↦ (∫ x, nll x ∂q) + (klDiv q p_prior).toReal) Q q_star := by
  have hid (q) (hq : q ∈ Q) :=
    let ⟨_, hi, hkl⟩ := hQ q hq; toReal_klDiv_bayesPosterior_eq hm h0 hi hkl
  simp only [isMinOn_iff]; exact ⟨fun h q hq ↦ by linarith [h q hq, hid q_star hq_star, hid q hq],
    fun h q hq ↦ by linarith [h q hq, hid q_star hq_star, hid q hq]⟩
/-- Joint Bayesian posterior over image and position under independent priors. -/
noncomputable def blindBayesPosterior (p_img : Measure X) (p_pos : Measure R)
    (nll : X × R → ℝ) : Measure (X × R) := bayesPosterior (p_img.prod p_pos) nll
theorem blindBayesPosterior_def (p_img : Measure X) (p_pos : Measure R) (nll : X × R → ℝ) :
    blindBayesPosterior p_img p_pos nll = bayesPosterior (p_img.prod p_pos) nll := rfl
theorem isProbabilityMeasure_blindBayesPosterior {p_img : Measure X} {p_pos : Measure R}
    [IsProbabilityMeasure p_img] [IsProbabilityMeasure p_pos] {nll : X × R → ℝ}
    (hm : AEMeasurable nll (p_img.prod p_pos)) (h0 : 0 ≤ᵐ[p_img.prod p_pos] nll) :
    IsProbabilityMeasure (blindBayesPosterior p_img p_pos nll) :=
  isProbabilityMeasure_bayesPosterior hm h0
theorem klDiv_blindBayesPosterior_prod_add_ofReal_neg_log {q_x p_img : Measure X}
    {q_r p_pos : Measure R} [IsProbabilityMeasure q_x] [IsProbabilityMeasure q_r]
    [IsProbabilityMeasure p_img] [IsProbabilityMeasure p_pos] {nll : X × R → ℝ}
    (hm : AEMeasurable nll (p_img.prod p_pos)) (h0 : 0 ≤ᵐ[p_img.prod p_pos] nll) :
    klDiv (q_x.prod q_r) (blindBayesPosterior p_img p_pos nll) +
        ENNReal.ofReal (-Real.log (bayesEvidence (p_img.prod p_pos) nll)) =
      (∫⁻ z, ENNReal.ofReal (nll z) ∂(q_x.prod q_r)) + klDiv q_x p_img + klDiv q_r p_pos := by
  rw [blindBayesPosterior, klDiv_bayesPosterior_add_ofReal_neg_log hm h0,
    TauCeti.klDiv_prod_prod, add_assoc]
end BayesianPosteriors

/-! ### 2. Mean-Field Splitting, CAVI Optimality, and Alternating Minimization -/
section MeanFieldCAVI
open PaperLib
variable {X R : Type*} [MeasurableSpace X] [MeasurableSpace R]
/-- Product mean-field variational distribution `q_x ⊗ q_r`. -/
noncomputable def meanFieldJoint (q_x : Measure X) (q_r : Measure R) : Measure (X × R) :=
  q_x.prod q_r
theorem meanFieldJoint_def (q_x : Measure X) (q_r : Measure R) :
    meanFieldJoint q_x q_r = q_x.prod q_r := rfl
/-- Probability measure instance for the mean-field product measure `meanFieldJoint`. -/
instance instIsProbabilityMeasureMeanFieldJoint (q_x : Measure X) (q_r : Measure R)
    [IsProbabilityMeasure q_x] [IsProbabilityMeasure q_r] :
    IsProbabilityMeasure (meanFieldJoint q_x q_r) := by rw [meanFieldJoint]; infer_instance
theorem relDiffEntropy_meanFieldJoint {m_x q_x : Measure X} {m_r q_r : Measure R}
    [SigmaFinite m_x] [SigmaFinite m_r] [IsProbabilityMeasure q_x] [IsProbabilityMeasure q_r]
    (hx : q_x ≪ m_x) (hr : q_r ≪ m_r) (hix : Integrable
      (fun x ↦ (q_x.rnDeriv m_x x).toReal * Real.log (q_x.rnDeriv m_x x).toReal) m_x)
    (hir : Integrable
      (fun r ↦ (q_r.rnDeriv m_r r).toReal * Real.log (q_r.rnDeriv m_r r).toReal) m_r) :
    relDiffEntropy (m_x.prod m_r) (meanFieldJoint q_x q_r) =
      relDiffEntropy m_x q_x + relDiffEntropy m_r q_r :=
  InformationTheory.relDiffEntropy_prod hx hr hix hir
/-- Expected negative log-likelihood term `F₁` under the mean-field product `q_x ⊗ q_r`. -/
noncomputable def meanFieldF1 (nll : X × R → ℝ) (q_x : Measure X) (q_r : Measure R) : ℝ :=
  ∫ z, nll z ∂(meanFieldJoint q_x q_r)
theorem meanFieldF1_def (nll : X × R → ℝ) (q_x : Measure X) (q_r : Measure R) :
    meanFieldF1 nll q_x q_r = ∫ z, nll z ∂(meanFieldJoint q_x q_r) := rfl
/-- Real-valued KL penalty term `(klDiv q p_prior).toReal`. -/
noncomputable def meanFieldKLTerm {Y : Type*} [MeasurableSpace Y] (p_prior q : Measure Y) : ℝ :=
  (klDiv q p_prior).toReal
theorem meanFieldKLTerm_def {Y : Type*} [MeasurableSpace Y] (p_prior q : Measure Y) :
    meanFieldKLTerm p_prior q = (klDiv q p_prior).toReal := rfl
/-- Mean-field variational Bayes objective `F₁ + KL(q_x || p_img) + KL(q_r || p_pos)`. -/
noncomputable def meanFieldObj (p_img : Measure X) (p_pos : Measure R) (nll : X × R → ℝ)
    (q_x : Measure X) (q_r : Measure R) : ℝ :=
  meanFieldF1 nll q_x q_r + meanFieldKLTerm p_img q_x + meanFieldKLTerm p_pos q_r
theorem meanFieldObj_def (p_img : Measure X) (p_pos : Measure R) (nll : X × R → ℝ)
    (q_x : Measure X) (q_r : Measure R) :
    meanFieldObj p_img p_pos nll q_x q_r =
      meanFieldF1 nll q_x q_r + meanFieldKLTerm p_img q_x + meanFieldKLTerm p_pos q_r := rfl
theorem meanFieldObj_eq_add {p_img : Measure X} {p_pos : Measure R} {nll : X × R → ℝ}
    {q_x : Measure X} {q_r : Measure R} [IsProbabilityMeasure q_x] [IsProbabilityMeasure q_r]
    [IsProbabilityMeasure p_img] [IsProbabilityMeasure p_pos]
    (hm : AEMeasurable nll (p_img.prod p_pos)) (h0 : 0 ≤ᵐ[p_img.prod p_pos] nll)
    (hi : Integrable nll (meanFieldJoint q_x q_r)) (hx : klDiv q_x p_img ≠ ∞)
    (hr : klDiv q_r p_pos ≠ ∞) : meanFieldObj p_img p_pos nll q_x q_r =
      (klDiv (meanFieldJoint q_x q_r) (blindBayesPosterior p_img p_pos nll)).toReal -
        Real.log (bayesEvidence (p_img.prod p_pos) nll) := by
  have hreal := toReal_klDiv_bayesPosterior_eq hm h0 hi
    (by rw [meanFieldJoint, TauCeti.klDiv_prod_prod]; exact ENNReal.add_ne_top.mpr ⟨hx, hr⟩)
  rw [meanFieldJoint, TauCeti.klDiv_prod_prod, ENNReal.toReal_add hx hr] at hreal
  rw [meanFieldObj, meanFieldF1, meanFieldKLTerm, meanFieldKLTerm, meanFieldJoint,
    blindBayesPosterior]; linarith
/-- Optimal CAVI Gibbs update for the image marginal `q_x`. -/
noncomputable def caviImageUpdate (p_img : Measure X) (nll : X × R → ℝ) (q_r : Measure R) :
    Measure X := p_img.tilted fun x ↦ -∫ r, nll (x, r) ∂q_r
/-- Optimal CAVI Gibbs update for the position marginal `q_r`. -/
noncomputable def caviParamUpdate (p_pos : Measure R) (nll : X × R → ℝ) (q_x : Measure X) :
    Measure R := p_pos.tilted fun r ↦ -∫ x, nll (x, r) ∂q_x
private theorem cavi_tilted_min_iff {Y : Type*} [MeasurableSpace Y] {p : Measure Y}
    [IsProbabilityMeasure p] {f : Y → ℝ} (hm : AEMeasurable f p) (h0 : 0 ≤ᵐ[p] f) :
    let q_star := p.tilted fun y ↦ -f y
    IsProbabilityMeasure q_star ∧ Integrable f q_star ∧ klDiv q_star p ≠ ∞ ∧
      ∀ q : Measure Y, IsProbabilityMeasure q → Integrable f q → klDiv q p ≠ ∞ →
        ((∫ y, f y ∂q_star) + (klDiv q_star p).toReal ≤ (∫ y, f y ∂q) + (klDiv q p).toReal) ∧
        (((∫ y, f y ∂q) + (klDiv q p).toReal =
          (∫ y, f y ∂q_star) + (klDiv q_star p).toReal) ↔ q = q_star) := by
  intro q_star; have _ := isProbabilityMeasure_tilted (integrable_exp_neg_nll hm h0)
  have hid_star := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := q_star) hm h0
  change klDiv q_star q_star + _ = _ at hid_star; rw [klDiv_self, zero_add] at hid_star
  obtain ⟨hl_ne, hkl_star⟩ := ENNReal.add_ne_top.mp (hid_star ▸ ENNReal.ofReal_ne_top)
  have hac := (klDiv_ne_top_iff.mp hkl_star).1
  have hf_star : Integrable f q_star := (lintegral_ofReal_ne_top_iff_integrable
    (hm.mono_ac hac).aestronglyMeasurable (hac.ae_le h0)).mp hl_ne
  refine ⟨inferInstance, hf_star, hkl_star, fun q _ hfq hklq ↦ ?_⟩
  have h0' := toReal_klDiv_bayesPosterior_eq (q := q_star) hm h0 hf_star hkl_star
  have hq_val := toReal_klDiv_bayesPosterior_eq (q := q) hm h0 hfq hklq
  change (klDiv q_star q_star).toReal = _ at h0'; change (klDiv q q_star).toReal = _ at hq_val
  rw [klDiv_self, ENNReal.toReal_zero] at h0'; have hpost_ne : klDiv q q_star ≠ ∞ :=
    (klDiv_bayesPosterior_ne_top_iff (q := q) hm h0).mpr ⟨hfq, hklq⟩
  refine ⟨by linarith [ENNReal.toReal_nonneg (a := klDiv q q_star)], ⟨fun heq ↦
    klDiv_eq_zero_iff.mp (by rw [← ENNReal.ofReal_toReal hpost_ne,
      show (klDiv q q_star).toReal = 0 by linarith, ENNReal.ofReal_zero]), fun h ↦ h ▸ rfl⟩⟩
/-- **CAVI image-block Gibbs optimality (`sections/3recmethods.tex` L202-205)**. -/
theorem cavi_optimal_image_iff {p_img : Measure X} {q_r : Measure R} [IsProbabilityMeasure p_img]
    [IsProbabilityMeasure q_r] {nll : X × R → ℝ}
    (hm : Measurable nll) (h0 : ∀ x r, 0 ≤ nll (x, r)) : let q_star := caviImageUpdate p_img nll q_r
    let obj := fun q_x : Measure X ↦ (∫ x, (∫ r, nll (x, r) ∂q_r) ∂q_x) + (klDiv q_x p_img).toReal
    IsProbabilityMeasure q_star ∧ Integrable (fun x ↦ ∫ r, nll (x, r) ∂q_r) q_star ∧
      klDiv q_star p_img ≠ ∞ ∧ ∀ q_x : Measure X, IsProbabilityMeasure q_x →
        Integrable (fun x ↦ ∫ r, nll (x, r) ∂q_r) q_x → klDiv q_x p_img ≠ ∞ →
        obj q_star ≤ obj q_x ∧ (obj q_x = obj q_star ↔ q_x = q_star) :=
  cavi_tilted_min_iff hm.stronglyMeasurable.integral_prod_right'.aemeasurable
    (ae_of_all _ fun x ↦ integral_nonneg (h0 x))
/-- **CAVI parameter-block Gibbs optimality (`sections/3recmethods.tex` L202-205)**. -/
theorem cavi_optimal_param_iff {p_pos : Measure R} {q_x : Measure X} [IsProbabilityMeasure p_pos]
    [IsProbabilityMeasure q_x] {nll : X × R → ℝ}
    (hm : Measurable nll) (h0 : ∀ x r, 0 ≤ nll (x, r)) : let q_star := caviParamUpdate p_pos nll q_x
    let obj := fun q_r : Measure R ↦ (∫ r, (∫ x, nll (x, r) ∂q_x) ∂q_r) + (klDiv q_r p_pos).toReal
    IsProbabilityMeasure q_star ∧ Integrable (fun r ↦ ∫ x, nll (x, r) ∂q_x) q_star ∧
      klDiv q_star p_pos ≠ ∞ ∧ ∀ q_r : Measure R, IsProbabilityMeasure q_r →
        Integrable (fun r ↦ ∫ x, nll (x, r) ∂q_x) q_r → klDiv q_r p_pos ≠ ∞ →
        obj q_star ≤ obj q_r ∧ (obj q_r = obj q_star ↔ q_r = q_star) :=
  cavi_tilted_min_iff hm.stronglyMeasurable.integral_prod_left'.aemeasurable
    (ae_of_all _ fun r ↦ integral_nonneg fun x ↦ h0 x r)
/-- Parametrized mean-field variational objective `meanFieldObj` evaluated at `(qImg χ, qPos ρ)`. -/
noncomputable def meanFieldParamObj {E₁ E₂ : Type*} (qImg : E₁ → Measure X)
    (qPos : E₂ → Measure R) (p_img : Measure X) (p_pos : Measure R) (nll : X × R → ℝ)
    (χ : E₁) (ρ : E₂) : ℝ := meanFieldObj p_img p_pos nll (qImg χ) (qPos ρ)
theorem meanFieldParamObj_def {E₁ E₂ : Type*} (qImg : E₁ → Measure X)
    (qPos : E₂ → Measure R) (p_img : Measure X) (p_pos : Measure R) (nll : X × R → ℝ)
    (χ : E₁) (ρ : E₂) :
    meanFieldParamObj qImg qPos p_img p_pos nll χ ρ =
      meanFieldObj p_img p_pos nll (qImg χ) (qPos ρ) := rfl
theorem meanFieldAltMin_le_step {E₁ E₂ : Type*} {L : E₁ → E₂ → ℝ} {χ : ℕ → E₁} {ρ : ℕ → E₂}
    (hseq : Optimization.IsTwoBlockAltMinSeq L χ ρ) (k : ℕ) :
    L (χ (k + 1)) (ρ k) ≤ L (χ k) (ρ k) ∧ L (χ (k + 1)) (ρ (k + 1)) ≤ L (χ (k + 1)) (ρ k) ∧
      L (χ (k + 1)) (ρ (k + 1)) ≤ L (χ k) (ρ k) ∧ Antitone (fun j ↦ L (χ j) (ρ j)) :=
  ⟨hseq.le_fst_step k, hseq.le_snd_step k, hseq.le_step k, hseq.antitone⟩
end MeanFieldCAVI

/-! ### 3. Real and Proper Complex Gaussian Parametrizations and Entropy Concavity -/
section GaussianVariationalFamily
/-- Isotropic real Gaussian product measure on `Fin K × Fin 2 → ℝ`. -/
noncomputable def posGaussianMeasure {K : ℕ} (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ) :
    Measure (Fin K × Fin 2 → ℝ) := Measure.pi fun p : Fin K × Fin 2 ↦
  gaussianReal (μ p.1 p.2) (NNReal.mk ((σ p.1) ^ 2) (sq_nonneg _))
theorem posGaussianMeasure_def {K : ℕ} (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ) :
    posGaussianMeasure μ σ = Measure.pi fun p : Fin K × Fin 2 ↦
      gaussianReal (μ p.1 p.2) (NNReal.mk ((σ p.1) ^ 2) (sq_nonneg _)) := rfl
/-- Probability measure instance for `posGaussianMeasure`. -/
instance instIsProbabilityMeasurePosGaussianMeasure {K : ℕ} (μ : Fin K → Fin 2 → ℝ)
    (σ : Fin K → ℝ) :
    IsProbabilityMeasure (posGaussianMeasure μ σ) := by rw [posGaussianMeasure]; infer_instance
/-- Closed-form differential entropy of `posGaussianMeasure`. -/
noncomputable def posGaussEntropy {K : ℕ} (σ : Fin K → ℝ) : ℝ :=
  (K : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + 2 * ∑ k : Fin K, Real.log (σ k)
theorem posGaussEntropy_def {K : ℕ} (σ : Fin K → ℝ) :
    posGaussEntropy σ =
      (K : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + 2 * ∑ k : Fin K, Real.log (σ k) := rfl
theorem relDiffEntropy_posGaussianMeasure {K : ℕ} (μ : Fin K → Fin 2 → ℝ) {σ : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) : relDiffEntropy (Measure.pi fun _ : Fin K × Fin 2 ↦ (volume : Measure ℝ))
        (posGaussianMeasure μ σ) = ((posGaussEntropy σ : ℝ) : EReal) := by
  have hv : ∀ p : Fin K × Fin 2, NNReal.mk ((σ p.1) ^ 2) (sq_nonneg _) ≠ 0 := fun p h ↦
    (pow_pos (hσ p.1) 2).ne' (congrArg NNReal.toReal h)
  rw [posGaussianMeasure, relDiffEntropy_pi_gaussianReal _ hv]; congr 1
  have hterm (p : Fin K × Fin 2) : Real.log (2 * Real.pi * Real.exp 1 * (σ p.1) ^ 2) =
      Real.log (2 * Real.pi * Real.exp 1) + 2 * Real.log (σ p.1) := by
    rw [Real.log_mul (by positivity) (pow_pos (hσ p.1) 2).ne', Real.log_pow]; ring
  simp only [NNReal.coe_mk, hterm, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ← Finset.mul_sum, posGaussEntropy]; ring
open TauCeti.Probability
/-- Diagonal proper complex Gaussian measure on `ι → ℂ`. -/
noncomputable def imgGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℂ)
    (σ : ι → ℝ) : Measure (ι → ℂ) :=
  properComplexGaussianMeasure μ (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ))
theorem imgGaussianMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → ℂ)
    (σ : ι → ℝ) :
    imgGaussianMeasure μ σ =
      properComplexGaussianMeasure μ (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) := rfl
/-- Probability measure instance for `imgGaussianMeasure`. -/
instance instIsProbabilityMeasureImgGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (σ : ι → ℝ) :
    IsProbabilityMeasure (imgGaussianMeasure μ σ) := by rw [imgGaussianMeasure]; infer_instance
/-- Closed-form differential entropy of `imgGaussianMeasure`. -/
noncomputable def imgGaussEntropy {ι : Type*} [Fintype ι] (σ : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) + ∑ i : ι, Real.log (σ i ^ 2)
theorem imgGaussEntropy_def {ι : Type*} [Fintype ι] (σ : ι → ℝ) :
    imgGaussEntropy σ =
      (Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) +
        ∑ i : ι, Real.log (σ i ^ 2) := rfl
/-- Exact differential entropy for any positive-definite proper complex Gaussian. -/
theorem relDiffEntropy_properComplexGaussian_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℂ) {C : Matrix ι ι ℂ} (hC : C.PosDef) :
    relDiffEntropy (volume : Measure (ι → ℂ)) (properComplexGaussianMeasure m C) =
      (((Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) +
        Real.log C.det.re : ℝ) : EReal) := by
  let e := TauCeti.complexToRealEuclidean ι; let mR := e m
  let SR := complexGaussianRealCovariance C
  have hSR : SR.PosDef := (posDef_complexGaussianRealCovariance_iff C).mpr hC
  have hdet := hSR.det_pos
  have hmp : MeasurePreserving e volume volume := TauCeti.volume_preserving_complexToRealEuclidean
  let fR := multivariateGaussianPDFReal mR SR; let fC := properComplexGaussianPDFReal m C
  have hlog (y) : Real.log (fR y) = (-(Fintype.card (ι ⊕ ι) : ℝ) / 2) * Real.log (2 * Real.pi) -
      2⁻¹ * Real.log SR.det - 2⁻¹ * ⟪y - mR, SR⁻¹.toEuclideanLin (y - mR)⟫ := by
    simp only [fR, multivariateGaussianPDFReal_def]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos hdet _).ne', Real.log_rpow (by positivity), Real.log_rpow hdet,
      Real.log_exp]; ring
  have hq_mem := integrable_inner_toEuclideanLin_sub_of_memLp_two
    (P := multivariateGaussian mR SR) IsGaussian.memLp_two_id SR⁻¹ mR
  have hm_pdf := measurable_multivariateGaussianPDF mR SR
  have hlt_pdf := ae_of_all volume (multivariateGaussianPDF_lt_top mR SR)
  have hint_real : Integrable (fun y ↦ fR y * Real.log (fR y)) volume := by
    have hiff := integrable_withDensity_iff_integrable_smul' (g := fun y ↦ Real.log (fR y))
      hm_pdf hlt_pdf; rw [← multivariateGaussian_eq_withDensity hSR] at hiff
    simpa only [fR, toReal_multivariateGaussianPDF, smul_eq_mul] using
      hiff.mp (by simp_rw [hlog]; exact (integrable_const _).sub (hq_mem.const_mul _))
  have hcomp : (fun z ↦ fC z * Real.log (fC z)) = (fun y ↦ fR y * Real.log (fR y)) ∘ e :=
    funext fun z ↦ by simp only [fC, fR, mR, SR, e, Function.comp_apply,
      properComplexGaussianPDFReal_eq_multivariateGaussianPDFReal m z hC]
  have hrn : (fun z ↦ ((properComplexGaussianMeasure m C).rnDeriv volume z).toReal *
      Real.log ((properComplexGaussianMeasure m C).rnDeriv volume z).toReal) =ᵐ[volume]
      fun z ↦ fC z * Real.log (fC z) := (rnDeriv_properComplexGaussianMeasure m hC).mono
    fun z hz ↦ by dsimp only; rw [hz, toReal_properComplexGaussianPDF]
  have hval_real : ∫ y, fR y * Real.log (fR y) ∂volume =
      -((Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) + Real.log C.det.re) := by
    have hint_eq : ∫ y, fR y * Real.log (fR y) ∂volume =
        ∫ y, Real.log (fR y) ∂(multivariateGaussian mR SR) := by
      rw [multivariateGaussian_eq_withDensity hSR, integral_withDensity_eq_integral_toReal_smul
        hm_pdf hlt_pdf]; simp only [fR, toReal_multivariateGaussianPDF, smul_eq_mul]
    have hlogSR : Real.log SR.det = (Fintype.card (ι ⊕ ι) : ℝ) * Real.log (2⁻¹ : ℝ) +
        2 * Real.log C.det.re := by
      rw [show SR.det = (2⁻¹ : ℝ) ^ (Fintype.card (ι ⊕ ι)) * C.det.re ^ 2 by
          simp only [SR, complexGaussianRealCovariance_def, Matrix.det_smul, Matrix.det_realify,
            RCLike.normSq_to_complex, Complex.normSq_apply, (Complex.pos_iff.mp hC.det_pos).2.symm,
            ← pow_two]; ring,
        Real.log_mul (by positivity) (pow_pos (Complex.pos_iff.mp hC.det_pos).1 2).ne',
        Real.log_pow, Real.log_pow]; ring
    rw [hint_eq]; simp_rw [hlog]; rw [integral_sub (integrable_const _) (hq_mem.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, show ∫ y, ⟪y - mR,
        SR⁻¹.toEuclideanLin (y - mR)⟫ ∂(multivariateGaussian mR SR) = (Fintype.card (ι ⊕ ι) : ℝ)
      by rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id
        hSR.inv.isHermitian mR, integral_id_multivariateGaussian, covMatrix_multivariateGaussian mR
        hSR.posSemidef, Matrix.nonsing_inv_mul SR (isUnit_iff_ne_zero.mpr hdet.ne'),
        Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero], hlogSR,
      Fintype.card_sum, Nat.cast_add, Real.log_inv, Real.log_mul Real.pi_pos.ne'
      (Real.exp_pos 1).ne', Real.log_mul two_ne_zero Real.pi_pos.ne', Real.log_exp]; ring
  let emb := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [relDiffEntropy_of_integrable ((properComplexGaussianMeasure_eq_withDensity m hC) ▸
      withDensity_absolutelyContinuous _ _) ((integrable_congr hrn).mpr (hcomp ▸
        (hmp.integrable_comp_emb emb).mpr hint_real)), integral_congr_ae hrn, hcomp]
  change ((-∫ x, fR (e x) * Real.log (fR (e x)) : ℝ) : EReal) = _
  rw [(hmp.integral_comp emb (fun y ↦ fR y * Real.log (fR y))).trans hval_real, neg_neg]
theorem relDiffEntropy_imgGaussianMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    relDiffEntropy (volume : Measure (ι → ℂ)) (imgGaussianMeasure μ σ) =
      ((imgGaussEntropy σ : ℝ) : EReal) := by
  let C : Matrix ι ι ℂ := Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)
  rw [imgGaussianMeasure, relDiffEntropy_properComplexGaussian_posDef μ
    (Matrix.PosDef.diagonal fun i ↦ by exact_mod_cast pow_pos (hσ i) 2)]; congr 1
  rw [show C.det.re = ∏ i : ι, σ i ^ 2 by simp only [C, Matrix.det_diagonal]; norm_cast,
    Real.log_prod (fun i _ ↦ (pow_pos (hσ i) 2).ne'), imgGaussEntropy]
private theorem convex_posOrthant (ι : Type*) : Convex ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} := by
  rw [show {σ : ι → ℝ | ∀ i, 0 < σ i} = Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ) by ext; simp]
  exact convex_pi fun _ _ ↦ convex_Ioi 0
private theorem strictConcaveOn_const_add_two_sum_log {ι : Type*} [Fintype ι] (c : ℝ) :
    StrictConcaveOn ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} (fun σ ↦ c + 2 * ∑ i : ι, Real.log (σ i)) := by
  have hsum : StrictConcaveOn ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} (fun σ ↦ ∑ i : ι, Real.log (σ i)) := by
    refine ⟨convex_posOrthant ι, fun σ₁ h₁ σ₂ h₂ hne a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h ↦ hne (funext h)
    refine Finset.sum_lt_sum (fun i _ ↦ if hi : σ₁ i = σ₂ i then by simp [hi, ← add_mul, hab]
        else (strictConcaveOn_log_Ioi.2 (h₁ i) (h₂ i) hi ha hb hab).le)
      ⟨i₀, Finset.mem_univ i₀, strictConcaveOn_log_Ioi.2 (h₁ i₀) (h₂ i₀) hi₀ ha hb hab⟩
  exact ((hsum.add hsum).add_const c).congr fun σ _ ↦ by simp only [Pi.add_apply]; ring
theorem strictConcaveOn_posGaussEntropy {K : ℕ} :
    StrictConcaveOn ℝ {σ : Fin K → ℝ | ∀ k, 0 < σ k} (posGaussEntropy (K := K)) :=
  strictConcaveOn_const_add_two_sum_log _
theorem concaveOn_posGaussEntropy {K : ℕ} :
    ConcaveOn ℝ {σ : Fin K → ℝ | ∀ k, 0 < σ k} (posGaussEntropy (K := K)) :=
  strictConcaveOn_posGaussEntropy.concaveOn
theorem convexOn_neg_posGaussEntropy {K : ℕ} :
    ConvexOn ℝ {σ : Fin K → ℝ | ∀ k, 0 < σ k} (fun σ ↦ -posGaussEntropy (K := K) σ) :=
  concaveOn_posGaussEntropy.neg
theorem convexOn_neg_posGaussEntropy_prod {K : ℕ} :
    ConvexOn ℝ {p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k}
      (fun p ↦ -posGaussEntropy (K := K) p.2) :=
  convexOn_neg_posGaussEntropy.comp_linearMap (LinearMap.snd ℝ _ _)
theorem strictConcaveOn_imgGaussEntropy {ι : Type*} [Fintype ι] :
    StrictConcaveOn ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} (imgGaussEntropy (ι := ι)) := by
  refine (strictConcaveOn_const_add_two_sum_log
    ((Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1))).congr fun σ _ ↦ ?_
  simp only [imgGaussEntropy, Real.log_pow, Nat.cast_ofNat, Finset.mul_sum]
theorem concaveOn_imgGaussEntropy {ι : Type*} [Fintype ι] :
    ConcaveOn ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} (imgGaussEntropy (ι := ι)) :=
  strictConcaveOn_imgGaussEntropy.concaveOn
theorem convexOn_neg_imgGaussEntropy {ι : Type*} [Fintype ι] :
    ConvexOn ℝ {σ : ι → ℝ | ∀ i, 0 < σ i} (fun σ ↦ -imgGaussEntropy (ι := ι) σ) :=
  concaveOn_imgGaussEntropy.neg
theorem convexOn_neg_imgGaussEntropy_prod {ι : Type*} [Fintype ι] :
    ConvexOn ℝ {p : (ι → ℂ) × (ι → ℝ) | ∀ i, 0 < p.2 i} (fun p ↦ -imgGaussEntropy (ι := ι) p.2) :=
  convexOn_neg_imgGaussEntropy.comp_linearMap (LinearMap.snd ℝ _ _)
theorem posGaussEntropy_logParam_affine {K : ℕ} (u : Fin K → ℝ) :
    posGaussEntropy (fun k ↦ Real.exp (u k)) =
      (K : ℝ) * Real.log (2 * Real.pi * Real.exp 1) + 2 * ∑ k : Fin K, u k := by
  simp [posGaussEntropy, Real.log_exp]
theorem imgGaussEntropy_logParam_affine {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    imgGaussEntropy (fun i ↦ Real.exp (u i)) =
      (Fintype.card ι : ℝ) * Real.log (Real.pi * Real.exp 1) + 2 * ∑ i : ι, u i := by
  simp only [imgGaussEntropy, Real.log_pow, Nat.cast_ofNat, Real.log_exp, Finset.mul_sum]
private theorem not_convex_of_strictConcave {f : (Fin 1 → ℝ) → ℝ}
    (hf : StrictConcaveOn ℝ {σ : Fin 1 → ℝ | ∀ i, 0 < σ i} f) :
    let σ₁ : Fin 1 → ℝ := fun _ ↦ 1; let σ₂ : Fin 1 → ℝ := fun _ ↦ 3
    (∀ i, 0 < σ₁ i) ∧ (∀ i, 0 < σ₂ i) ∧
      (1 / 2 : ℝ) * f σ₁ + (1 / 2 : ℝ) * f σ₂ < f ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂) ∧
      ¬ ConvexOn ℝ {σ : Fin 1 → ℝ | ∀ i, 0 < σ i} f := by
  intro σ₁ σ₂; have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : ∀ i, 0 < σ₁ i := fun _ ↦ one_pos; have h2 : ∀ i, 0 < σ₂ i := fun _ ↦ by norm_num
  have hs := hf.2 h1 h2 (fun h ↦ by have := congrFun h 0; norm_num [σ₁, σ₂] at this) hh hh
    (by norm_num)
  exact ⟨h1, h2, hs, fun hc ↦ by have hle := hc.2 h1 h2 hh.le hh.le (by norm_num)
                                 simp only [smul_eq_mul] at hs hle; linarith⟩
/-- **Disproof of `sections/3_01_cvg_analysis.tex` L70-82 (real position entropy convexity)**. -/
theorem posGaussEntropy_not_convex_witness :
    let σ₁ : Fin 1 → ℝ := fun _ ↦ 1; let σ₂ : Fin 1 → ℝ := fun _ ↦ 3
    (∀ k, 0 < σ₁ k) ∧ (∀ k, 0 < σ₂ k) ∧
      (1 / 2 : ℝ) * posGaussEntropy σ₁ + (1 / 2 : ℝ) * posGaussEntropy σ₂ <
        posGaussEntropy ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂) ∧
      ¬ ConvexOn ℝ {σ : Fin 1 → ℝ | ∀ k, 0 < σ k} (posGaussEntropy (K := 1)) :=
  not_convex_of_strictConcave strictConcaveOn_posGaussEntropy
/-- **Disproof of `sections/3_01_cvg_analysis.tex` L70-82 (complex image entropy convexity)**. -/
theorem imgGaussEntropy_not_convex_witness :
    let σ₁ : Fin 1 → ℝ := fun _ ↦ 1; let σ₂ : Fin 1 → ℝ := fun _ ↦ 3
    (∀ i, 0 < σ₁ i) ∧ (∀ i, 0 < σ₂ i) ∧
      (1 / 2 : ℝ) * imgGaussEntropy σ₁ + (1 / 2 : ℝ) * imgGaussEntropy σ₂ <
        imgGaussEntropy ((1 / 2 : ℝ) • σ₁ + (1 / 2 : ℝ) • σ₂) ∧
      ¬ ConvexOn ℝ {σ : Fin 1 → ℝ | ∀ i, 0 < σ i} (imgGaussEntropy (ι := Fin 1)) :=
  not_convex_of_strictConcave strictConcaveOn_imgGaussEntropy
/-- **Disproof of the `1/2` factor in `sections/3_01_cvg_analysis.tex` L78**. -/
theorem imgGaussEntropy_complex_factor_refutation :
    let σ_e : Fin 1 → ℝ := fun _ ↦ Real.exp 1; let σ_1 : Fin 1 → ℝ := fun _ ↦ 1
    (relDiffEntropy (volume : Measure (Fin 1 → ℂ)) (imgGaussianMeasure 0 σ_e)).toReal -
      (relDiffEntropy (volume : Measure (Fin 1 → ℂ)) (imgGaussianMeasure 0 σ_1)).toReal = 2 ∧
    (2 : ℝ) = Real.log ((Real.exp 1) ^ 2) ∧ (1 / 2 : ℝ) * Real.log ((Real.exp 1) ^ 2) = 1 ∧
    (2 : ℝ) ≠ (1 / 2 : ℝ) * Real.log ((Real.exp 1) ^ 2) := by
  intro σ_e σ_1; rw [relDiffEntropy_imgGaussianMeasure (ι := Fin 1) 0 fun _ ↦ Real.exp_pos 1,
    relDiffEntropy_imgGaussianMeasure (ι := Fin 1) 0 fun _ ↦ one_pos, EReal.toReal_coe,
    EReal.toReal_coe, imgGaussEntropy, imgGaussEntropy]; simp [Real.log_exp]
end GaussianVariationalFamily

/-! ### 4. Challis-Barber Convexity and Prekopa-Leindler Marginalization -/
section ChallisBarberAndLogConcavity
open TauCeti.Probability
private theorem convexOn_integral_of_linear {P E Z : Type*} [AddCommMonoid P] [Module ℝ P]
    [AddCommMonoid E] [Module ℝ E] [MeasurableSpace Z] {U : E → ℝ} (hU : ConvexOn ℝ Set.univ U)
    {ν : Measure Z} {s : Set P} (hs : Convex ℝ s) (L : Z → P →ₗ[ℝ] E)
    (hInt : ∀ p ∈ s, Integrable (fun z ↦ U (L z p)) ν) :
    ConvexOn ℝ s (fun p ↦ ∫ z, U (L z p) ∂ν) := by
  refine ⟨hs, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ (integral_mono (hInt _ (hs hp₁ hp₂ ha hb hab))
    (((hInt p₁ hp₁).const_mul a).add ((hInt p₂ hp₂).const_mul b)) fun z ↦ by
      dsimp only [Pi.add_apply]; rw [(L z).map_add, (L z).map_smul, (L z).map_smul]
      simpa only [smul_eq_mul] using hU.2 trivial trivial ha hb hab).trans_eq ?_⟩
  dsimp only [Pi.add_apply]; rw [integral_add ((hInt p₁ hp₁).const_mul a)
    ((hInt p₂ hp₂).const_mul b), integral_const_mul, integral_const_mul]; rfl
private def complexReparamMap {ι : Type*} (z : ι → ℂ) : ((ι → ℂ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℂ) where
  toFun p i := p.1 i + (p.2 i : ℂ) * z i; map_add' p q := by ext i; simp; ring
  map_smul' a p := by ext i; simp [Complex.real_smul, smul_eq_mul]; ring
theorem challisBarber_expectation_convexOn {ι : Type*} [MeasurableSpace (ι → ℝ)]
    {U : (ι → ℝ) → ℝ} (hU : ConvexOn ℝ Set.univ U) {ν : Measure (ι → ℝ)}
    (hInt : ∀ μ σ : ι → ℝ, Integrable (fun z ↦ U (μ + σ * z)) ν) :
    ConvexOn ℝ Set.univ (fun p : (ι → ℝ) × (ι → ℝ) ↦ ∫ z, U (p.1 + p.2 * z) ∂ν) :=
  convexOn_integral_of_linear hU convex_univ (fun z ↦
    { toFun := fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 + p.2 * z
      map_add' := fun p q ↦ by ext i; simp; ring
      map_smul' := fun a p ↦ by ext i; simp [smul_eq_mul]; ring }) fun p _ ↦ hInt p.1 p.2
theorem challisBarber_expectation_convexOn_complex {ι : Type*} [MeasurableSpace (ι → ℂ)]
    {U : (ι → ℂ) → ℝ} (hU : ConvexOn ℝ Set.univ U) {ν : Measure (ι → ℂ)}
    (hInt : ∀ (μ : ι → ℂ) (σ : ι → ℝ), Integrable (fun z ↦ U (fun i ↦ μ i + (σ i : ℂ) * z i)) ν) :
    ConvexOn ℝ Set.univ
      (fun p : (ι → ℂ) × (ι → ℝ) ↦ ∫ z, U (fun i ↦ p.1 i + (p.2 i : ℂ) * z i) ∂ν) :=
  convexOn_integral_of_linear hU convex_univ complexReparamMap fun p _ ↦ hInt p.1 p.2
private lemma map_add_mul_gaussianReal_zero_one (μ σ : ℝ) :
    (gaussianReal 0 1).map (fun z ↦ μ + σ * z) =
      gaussianReal μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  rw [gaussianReal_map_const_add_const_mul]; simp
theorem map_add_mul_pi_gaussianReal_zero_one {ι : Type*} [Fintype ι] (μ σ : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ)).map (fun z i ↦ μ i + σ i * z i) =
      Measure.pi fun i ↦ gaussianReal (μ i) (NNReal.mk (σ i ^ 2) (sq_nonneg _)) := by
  have _ : ∀ i : ι, IsProbabilityMeasure ((gaussianReal (0 : ℝ) 1).map (fun z ↦ μ i + σ i * z)) :=
    fun i ↦ by rw [map_add_mul_gaussianReal_zero_one]; infer_instance
  rw [Measure.pi_map_pi (f := fun i z ↦ μ i + σ i * z) fun i ↦ by fun_prop]
  exact congrArg Measure.pi (funext fun i ↦ map_add_mul_gaussianReal_zero_one (μ i) (σ i))
theorem map_add_mul_posGaussianMeasure_zero_one {K : ℕ} (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ) :
    (posGaussianMeasure (K := K) 0 1).map (fun z p ↦ μ p.1 p.2 + σ p.1 * z p) =
      posGaussianMeasure μ σ := by
  rw [posGaussianMeasure, posGaussianMeasure]; simpa using map_add_mul_pi_gaussianReal_zero_one
    (fun p : Fin K × Fin 2 ↦ μ p.1 p.2) (fun p : Fin K × Fin 2 ↦ σ p.1)
theorem map_add_mul_imgGaussianMeasure_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℂ) (σ : ι → ℝ) :
    (imgGaussianMeasure (ι := ι) 0 1).map (fun z i ↦ μ i + (σ i : ℂ) * z i) =
      imgGaussianMeasure μ σ := by
  let e := TauCeti.complexToRealEuclidean ι
  let L : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := Matrix.diagonal (Sum.elim σ σ)
  have hl (y : EuclideanSpace ℝ (ι ⊕ ι)) (k : ι ⊕ ι) :
      (L.toEuclideanLin y) k = Sum.elim σ σ k * y k := by
    rw [show L.toEuclideanLin y = Matrix.toLpLin 2 2 L y from rfl, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hfg : (fun z i ↦ μ i + (σ i : ℂ) * z i) ∘ e.symm =
      e.symm ∘ (fun y ↦ L.toEuclideanLin y + e μ) := by
    ext y i; apply Complex.ext <;> (simp only [Function.comp_apply, e, Complex.add_re,
      Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, TauCeti.complexToRealEuclidean_symm_apply_re,
      TauCeti.complexToRealEuclidean_symm_apply_im, PiLp.add_apply, hl,
      TauCeti.complexToRealEuclidean_apply, Sum.elim_inl, Sum.elim_inr]; ring)
  have hcov : L * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * L.transpose =
      complexGaussianRealCovariance (Matrix.diagonal fun i ↦ ((σ i ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_transpose, Matrix.mul_assoc]; ext j k
    simp only [L, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases j with j | j <;> rcases k with k | k <;> by_cases hjk : j = k <;>
      simp [hjk, -Complex.ofReal_pow] <;> ring
  have hpos1 := (posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).mpr .one
  rw [imgGaussianMeasure, imgGaussianMeasure,
    show (Matrix.diagonal fun i : ι ↦ ((((1 : ι → ℝ) i) ^ 2 : ℝ) : ℂ)) = 1 by simp,
    properComplexGaussianMeasure_def, properComplexGaussianMeasure_def, map_zero,
    Measure.map_map (by fun_prop) (by fun_prop), hfg, ← Measure.map_map (by fun_prop) (by fun_prop),
    map_affine_multivariateGaussian 0 hpos1 L (e μ), map_zero, zero_add, hcov]
/-- Expected position potential minus Gaussian entropy $\mathcal{F}_3(\mu, \sigma)$. -/
noncomputable def posF3 {K : ℕ} (negLogPrior : (Fin K × Fin 2 → ℝ) → ℝ)
    (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ) : ℝ :=
  (∫ r, negLogPrior r ∂posGaussianMeasure μ σ) - posGaussEntropy σ
theorem posF3_def {K : ℕ} (negLogPrior : (Fin K × Fin 2 → ℝ) → ℝ)
    (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ) :
    posF3 negLogPrior μ σ = (∫ r, negLogPrior r ∂posGaussianMeasure μ σ) - posGaussEntropy σ :=
  rfl
/-- Expected image potential minus Gaussian entropy $\mathcal{F}_2(\mu, \sigma)$. -/
noncomputable def imgF2 {ι : Type*} [Fintype ι] [DecidableEq ι] (negLogPrior : (ι → ℂ) → ℝ)
    (μ : ι → ℂ) (σ : ι → ℝ) : ℝ := (∫ x, negLogPrior x ∂imgGaussianMeasure μ σ) - imgGaussEntropy σ
theorem imgF2_def {ι : Type*} [Fintype ι] [DecidableEq ι] (negLogPrior : (ι → ℂ) → ℝ)
    (μ : ι → ℂ) (σ : ι → ℝ) :
    imgF2 negLogPrior μ σ = (∫ x, negLogPrior x ∂imgGaussianMeasure μ σ) - imgGaussEntropy σ :=
  rfl
theorem F3_convexOn {K : ℕ} {U : (Fin K × Fin 2 → ℝ) → ℝ} (hU : ConvexOn ℝ Set.univ U)
    (hm : Measurable U) (hInt : ∀ (μ : Fin K → Fin 2 → ℝ) (σ : Fin K → ℝ),
      Integrable (fun z ↦ U (fun p ↦ μ p.1 p.2 + σ p.1 * z p)) (posGaussianMeasure (K := K) 0 1)) :
    ConvexOn ℝ {p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k}
      (fun p ↦ posF3 U p.1 p.2) := by
  let L : (Fin K × Fin 2 → ℝ) → ((Fin K → Fin 2 → ℝ) × (Fin K → ℝ)) →ₗ[ℝ] (Fin K × Fin 2 → ℝ) :=
    fun z ↦
    { toFun := fun p ij ↦ p.1 ij.1 ij.2 + p.2 ij.1 * z ij
      map_add' := fun p q ↦ by ext ij; simp; ring
      map_smul' := fun a p ↦ by ext ij; simp [smul_eq_mul]; ring }
  have hs : Convex ℝ {p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k} :=
    (convex_posOrthant (Fin K)).linear_preimage (LinearMap.snd ℝ _ _)
  have hdom : ConvexOn ℝ {p : (Fin K → Fin 2 → ℝ) × (Fin K → ℝ) | ∀ k, 0 < p.2 k}
      (fun p ↦ ∫ r, U r ∂posGaussianMeasure p.1 p.2) :=
    (convexOn_integral_of_linear hU hs L fun p _ ↦ hInt p.1 p.2).congr fun p _ ↦ by
      rw [← map_add_mul_posGaussianMeasure_zero_one p.1 p.2,
        integral_map (Continuous.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]; rfl
  exact (hdom.add convexOn_neg_posGaussEntropy_prod).congr fun p _ ↦ by simp [posF3, sub_eq_add_neg]
theorem F2_convexOn {ι : Type*} [Fintype ι] [DecidableEq ι] {U : (ι → ℂ) → ℝ}
    (hU : ConvexOn ℝ Set.univ U) (hm : Measurable U) (hInt : ∀ (μ : ι → ℂ) (σ : ι → ℝ),
      Integrable (fun z ↦ U (fun i ↦ μ i + (σ i : ℂ) * z i)) (imgGaussianMeasure (ι := ι) 0 1)) :
    ConvexOn ℝ {p : (ι → ℂ) × (ι → ℝ) | ∀ i, 0 < p.2 i} (fun p ↦ imgF2 U p.1 p.2) := by
  have hs : Convex ℝ {p : (ι → ℂ) × (ι → ℝ) | ∀ i, 0 < p.2 i} :=
    (convex_posOrthant ι).linear_preimage (LinearMap.snd ℝ _ _)
  have hdom : ConvexOn ℝ {p : (ι → ℂ) × (ι → ℝ) | ∀ i, 0 < p.2 i}
      (fun p ↦ ∫ x, U x ∂imgGaussianMeasure p.1 p.2) :=
    (convexOn_integral_of_linear hU hs complexReparamMap fun p _ ↦ hInt p.1 p.2).congr fun p _ ↦
      by rw [← map_add_mul_imgGaussianMeasure_zero_one p.1 p.2,
        integral_map (Continuous.aemeasurable (by fun_prop)) hm.aestronglyMeasurable]; rfl
  exact (hdom.add convexOn_neg_imgGaussEntropy_prod).congr fun p _ ↦ by simp [imgF2, sub_eq_add_neg]
theorem marginal_logConcave_of_joint {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    {p : E × F → ℝ≥0∞} (hp : Measurable p) (hlc : TauCeti.LogConcave p) :
    TauCeti.LogConcave fun x ↦ ∫⁻ y, p (x, y) ∂ν :=
  hlc.lintegral_prod_right (fun _ h0 h1 ↦ ν.hasPrekopaLeindler_of_isAddHaarMeasure h0 h1) hp
theorem marginal_exp_logConcave_of_convex {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
    {U : E × F → ℝ} (hm : Measurable U) (hU : ConvexOn ℝ Set.univ U) :
    TauCeti.LogConcave fun x ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-U (x, y))) ∂ν :=
  marginal_logConcave_of_joint ν hm.neg.exp.ennreal_ofReal
    (TauCeti.logConcave_ofReal_exp_iff.mpr hU.neg)
end ChallisBarberAndLogConcavity
end Papers.arxiv_2509_25269
