module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamed Ndoye, Aba Diop, "Regularized
   zero-inflated Bernoulli regression model", arXiv:2502.16574 (v1),
   https://arxiv.org/abs/2502.16574v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2502_16574.Models

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.Monoid

/-!
# Identifiability, Lipschitz Envelope, KL Divergence, and Sharpness for `ZIBerRM`

Measurability, global Lipschitz U-SLLN bounds, conditional KL divergence, design-support
identifiability, finite witnesses, and unidentifiability counterexamples for `arXiv:2502.16574v1`
(`main.tex:90, 275-292`), under standard Lean axioms. See `Papers/arxiv_2502_16574/README.md`.
-/

public section

namespace Papers.arxiv_2502_16574

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix Topology

/-! ## Measurable Observation Carrier and Single-Observation Log-Likelihood Kernel -/

/-- Canonical measurable product carrier $\mathbb{R} \times \mathbb{R}^p \times \mathbb{R}^q$. -/
abbrev ObsTuple (p q : ℕ) : Type := ℝ × (Fin p → ℝ) × (Fin q → ℝ)

/-- Converts `(y, x, z)` in `ObsTuple p q` to `Observation p q`. -/
def tupleToObs {p q : ℕ} (w : ObsTuple p q) : Observation p q := ⟨w.1, w.2.1, w.2.2⟩

/-- Converts `Observation p q` to `(obs.y, obs.x, obs.z)` in `ObsTuple p q`. -/
def obsToTuple {p q : ℕ} (obs : Observation p q) : ObsTuple p q := (obs.y, obs.x, obs.z)

/-- Definitional unfolding of `tupleToObs`. -/
theorem tupleToObs_def {p q : ℕ} (w : ObsTuple p q) :
    tupleToObs w = ⟨w.1, w.2.1, w.2.2⟩ := by rfl

/-- Definitional unfolding of `obsToTuple`. -/
theorem obsToTuple_def {p q : ℕ} (obs : Observation p q) :
    obsToTuple obs = (obs.y, obs.x, obs.z) := by rfl

/-- Left inverse between `tupleToObs` and `obsToTuple`. -/
@[simp] theorem tupleToObs_obsToTuple {p q : ℕ} (obs : Observation p q) :
    tupleToObs (obsToTuple obs) = obs := by rfl

/-- Right inverse between `obsToTuple` and `tupleToObs`. -/
@[simp] theorem obsToTuple_tupleToObs {p q : ℕ} (w : ObsTuple p q) :
    obsToTuple (tupleToObs w) = w := by rfl

/-- Single-observation log-likelihood $l_i(\theta)$ on `ObsTuple p q × ParamSpace p q`. -/
noncomputable def obsLogLikKernel {p q : ℕ} (w : ObsTuple p q) (θ : ParamSpace p q) : ℝ :=
  obsLogLikelihood (paramBeta θ) (paramGamma θ) (tupleToObs w)

/-- Definitional unfolding of `obsLogLikKernel`. -/
theorem obsLogLikKernel_def {p q : ℕ} (w : ObsTuple p q) (θ : ParamSpace p q) :
    obsLogLikKernel w θ =
      obsLogLikelihood (paramBeta θ) (paramGamma θ) (tupleToObs w) := by rfl

/-- Simplification of `obsLogLikKernel` evaluated on `obsToTuple obs`. -/
@[simp] theorem obsLogLikKernel_obsToTuple {p q : ℕ} (obs : Observation p q)
    (θ : ParamSpace p q) : obsLogLikKernel (obsToTuple obs) θ =
      obsLogLikelihood (paramBeta θ) (paramGamma θ) obs := by rfl

/-- Measurability of the zero-response indicator $y \mapsto \mathbf{1}_{\{y = 0\}}$. -/
theorem measurable_zeroInd : Measurable zeroInd := by
  rw [show zeroInd = Set.indicator ({0} : Set ℝ) (fun _ ↦ (1 : ℝ)) by
    ext y; simp only [zeroInd_def, Set.indicator_apply, Set.mem_singleton_iff]]
  exact measurable_const.indicator (measurableSet_singleton 0)

/-- Measurability of $w \mapsto l(w, \theta)$ on `ObsTuple p q` for every $\theta$. -/
theorem measurable_obsLogLikKernel {p q : ℕ} (θ : ParamSpace p q) :
    Measurable (fun w : ObsTuple p q ↦ obsLogLikKernel w θ) := by
  simp only [obsLogLikKernel_def, obsLogLikelihood_def, tupleToObs_def]
  have mdp : ∀ {k : ℕ} (c : Fin k → ℝ), Measurable (fun x : Fin k → ℝ ↦ c ⬝ᵥ x) := fun c ↦ by
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)
  have hJ : Measurable (fun w : ObsTuple p q ↦ zeroInd w.1) :=
    measurable_zeroInd.comp measurable_fst
  have hu : Measurable (fun w : ObsTuple p q ↦ paramBeta θ ⬝ᵥ w.2.1) :=
    (mdp (paramBeta θ)).comp (measurable_fst.comp measurable_snd)
  have hv : Measurable (fun w : ObsTuple p q ↦ paramGamma θ ⬝ᵥ w.2.2) :=
    (mdp (paramGamma θ)).comp (measurable_snd.comp measurable_snd)
  exact ((hJ.mul (hv.exp.add (measurable_const.add hu.exp).inv).log).sub
    (measurable_const.add hv.exp).log).add
    ((measurable_const.sub hJ).mul
      ((measurable_fst.mul hu).sub (measurable_const.add hu.exp).log))

/-! ## Global Lipschitz Envelope, Boundedness, and Uniform SLLN -/

private lemma abs_log_add_mul_exp_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : ℝ) :
    |Real.log (a + b * Real.exp x) - Real.log (a + b * Real.exp y)| ≤ |x - y| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.log (a + b * Real.exp s))
      (b * Real.exp t / (a + b * Real.exp t)) t := fun t ↦
    (((Real.hasDerivAt_exp t).const_mul b).const_add a).log (by positivity)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hd t).differentiableAt)
    (fun t _ ↦ by
      rw [(hd t).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity))
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using hmv

private lemma zeroInd_eq_zero_or_one (y : ℝ) : zeroInd y = 0 ∨ zeroInd y = 1 := by
  rw [zeroInd_def]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

private lemma abs_obsLogLikelihood_sub_le_scalar (y u₁ u₂ v₁ v₂ : ℝ) :
    |(zeroInd y * Real.log (Real.exp v₁ + (1 + Real.exp u₁)⁻¹) - Real.log (1 + Real.exp v₁) +
          (1 - zeroInd y) * (y * u₁ - Real.log (1 + Real.exp u₁))) -
        (zeroInd y * Real.log (Real.exp v₂ + (1 + Real.exp u₂)⁻¹) - Real.log (1 + Real.exp v₂) +
          (1 - zeroInd y) * (y * u₂ - Real.log (1 + Real.exp u₂)))| ≤
      (2 + |y|) * |u₁ - u₂| + 2 * |v₁ - v₂| := by
  let M (u v : ℝ) := Real.log (1 + Real.exp v * (1 + Real.exp u))
  have hrew : ∀ u v, zeroInd y * Real.log (Real.exp v + (1 + Real.exp u)⁻¹) -
      Real.log (1 + Real.exp v) + (1 - zeroInd y) * (y * u - Real.log (1 + Real.exp u)) =
      zeroInd y * M u v - Real.log (1 + Real.exp u) - Real.log (1 + Real.exp v) +
        (1 - zeroInd y) * y * u := fun u v ↦ by
    have hd : Real.exp v + (1 + Real.exp u)⁻¹ =
        (1 + Real.exp v * (1 + Real.exp u)) / (1 + Real.exp u) := by
      field_simp [(by positivity : 0 < 1 + Real.exp u).ne']; ring
    dsimp [M]; rw [hd, Real.log_div (by positivity) (by positivity)]; ring
  have hM : |M u₁ v₁ - M u₂ v₂| ≤ |u₁ - u₂| + |v₁ - v₂| := (abs_sub_le _ (M u₂ v₁) _).trans <|
    add_le_add
      (by simpa [M, show ∀ u, 1 + Real.exp v₁ * (1 + Real.exp u) =
          (1 + Real.exp v₁) + Real.exp v₁ * Real.exp u from fun u ↦ by ring] using
        abs_log_add_mul_exp_sub_le (by positivity) (Real.exp_pos v₁) u₁ u₂)
      (by simpa [M, show ∀ v, 1 + Real.exp v * (1 + Real.exp u₂) =
          1 + (1 + Real.exp u₂) * Real.exp v from fun v ↦ by ring] using
        abs_log_add_mul_exp_sub_le zero_lt_one (by positivity) v₁ v₂)
  have hl : ∀ a b : ℝ, |Real.log (1 + Real.exp a) - Real.log (1 + Real.exp b)| ≤ |a - b| :=
    fun a b ↦ by simpa using abs_log_add_mul_exp_sub_le zero_lt_one zero_lt_one a b
  have ⟨hJ, h1J⟩ : |zeroInd y| ≤ 1 ∧ |1 - zeroInd y| ≤ 1 := by
    rcases zeroInd_eq_zero_or_one y with h | h <;> simp [h]
  have ht1 : |zeroInd y * (M u₁ v₁ - M u₂ v₂)| ≤ |u₁ - u₂| + |v₁ - v₂| := by
    simpa [abs_mul] using (mul_le_mul_of_nonneg_right hJ (abs_nonneg _)).trans (by simpa using hM)
  have ht4 : |(1 - zeroInd y) * y * (u₁ - u₂)| ≤ |y| * |u₁ - u₂| := by
    simpa [abs_mul, mul_assoc] using
      mul_le_mul_of_nonneg_right h1J (mul_nonneg (abs_nonneg y) (abs_nonneg _))
  set A := zeroInd y * (M u₁ v₁ - M u₂ v₂)
  set B := Real.log (1 + Real.exp u₁) - Real.log (1 + Real.exp u₂)
  set C := Real.log (1 + Real.exp v₁) - Real.log (1 + Real.exp v₂)
  set D := (1 - zeroInd y) * y * (u₁ - u₂)
  rw [hrew u₁ v₁, hrew u₂ v₂, show (zeroInd y * M u₁ v₁ - Real.log (1 + Real.exp u₁) -
      Real.log (1 + Real.exp v₁) + (1 - zeroInd y) * y * u₁) -
      (zeroInd y * M u₂ v₂ - Real.log (1 + Real.exp u₂) -
        Real.log (1 + Real.exp v₂) + (1 - zeroInd y) * y * u₂) = A - B - C + D by
    dsimp [A, B, C, D]; ring]
  linarith [abs_add_le (A - B - C) D, abs_sub (A - B) C, abs_sub A B, hl u₁ u₂, hl v₁ v₂]

/-- Global Lipschitz envelope $(2 + |y|)\sum_{i=1}^p |x_i| + 2\sum_{j=1}^q |z_j|$ on
`ParamSpace p q`. -/
noncomputable def obsLipEnvelope {p q : ℕ} (w : ObsTuple p q) : ℝ :=
  (2 + |w.1|) * (∑ i : Fin p, |w.2.1 i|) + 2 * (∑ j : Fin q, |w.2.2 j|)

/-- Definitional unfolding of `obsLipEnvelope`. -/
theorem obsLipEnvelope_def {p q : ℕ} (w : ObsTuple p q) : obsLipEnvelope w =
    (2 + |w.1|) * (∑ i : Fin p, |w.2.1 i|) + 2 * (∑ j : Fin q, |w.2.2 j|) := by rfl

/-- Non-negativity of `obsLipEnvelope`. -/
theorem obsLipEnvelope_nonneg {p q : ℕ} (w : ObsTuple p q) : 0 ≤ obsLipEnvelope w :=
  obsLipEnvelope_def w ▸
    add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Measurability of `obsLipEnvelope` on `ObsTuple p q`. -/
theorem measurable_obsLipEnvelope {p q : ℕ} : Measurable (obsLipEnvelope : ObsTuple p q → ℝ) := by
  rw [show (obsLipEnvelope : ObsTuple p q → ℝ) = fun w ↦
      (2 + |w.1|) * (∑ i : Fin p, |w.2.1 i|) + 2 * (∑ j : Fin q, |w.2.2 j|) from rfl]
  exact ((measurable_const.add (continuous_abs.measurable.comp measurable_fst)).mul
      (Finset.measurable_sum Finset.univ fun i _ ↦ continuous_abs.measurable.comp
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
      continuous_abs.measurable.comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))))

private lemma abs_dotProduct_sub_le {k : ℕ} {a b x : Fin k → ℝ} {d : ℝ}
    (hd : ∀ i, |a i - b i| ≤ d) : |a ⬝ᵥ x - b ⬝ᵥ x| ≤ (∑ i : Fin k, |x i|) * d := by
  rw [show a ⬝ᵥ x - b ⬝ᵥ x = ∑ i : Fin k, (a i - b i) * x i by
    simp only [dotProduct, ← Finset.sum_sub_distrib, ← sub_mul]]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦ by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_right (hd i) (abs_nonneg (x i))).trans_eq
    (by rw [← Finset.mul_sum, mul_comm])

/-- Global Lipschitz bound for `obsLogLikKernel` on `ParamSpace p q`. -/
theorem abs_obsLogLikKernel_sub_le {p q : ℕ} (w : ObsTuple p q) (θ₁ θ₂ : ParamSpace p q) :
    |obsLogLikKernel w θ₁ - obsLogLikKernel w θ₂| ≤ obsLipEnvelope w * dist θ₁ θ₂ := by
  rw [obsLogLikKernel_def, obsLogLikKernel_def, obsLogLikelihood_def, obsLogLikelihood_def]
  simp only [tupleToObs_def]
  have hsc := abs_obsLogLikelihood_sub_le_scalar w.1 (paramBeta θ₁ ⬝ᵥ w.2.1)
    (paramBeta θ₂ ⬝ᵥ w.2.1) (paramGamma θ₁ ⬝ᵥ w.2.2) (paramGamma θ₂ ⬝ᵥ w.2.2)
  have h1 := mul_le_mul_of_nonneg_left
    (abs_dotProduct_sub_le (x := w.2.1) (abs_paramBeta_sub_le_dist θ₁ θ₂))
    (by positivity : 0 ≤ 2 + |w.1|)
  have h2 := mul_le_mul_of_nonneg_left
    (abs_dotProduct_sub_le (x := w.2.2) (abs_paramGamma_sub_le_dist θ₁ θ₂)) zero_le_two
  rw [obsLipEnvelope_def]; linarith

/-- Point-zero bound $|l(w, 0)| \le 2\log 2$ for all observation tuples $w$. -/
theorem abs_obsLogLikKernel_zero_le {p q : ℕ} (w : ObsTuple p q) :
    |obsLogLikKernel w 0| ≤ 2 * Real.log 2 := by
  rw [obsLogLikKernel_def, obsLogLikelihood_def]
  simp only [tupleToObs_def, paramBeta_zero, paramGamma_zero, zero_dotProduct, Real.exp_zero,
    mul_zero, zero_sub]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases zeroInd_eq_zero_or_one w.1 with h0 | h1
  · rw [h0]; norm_num; rw [← neg_add, abs_neg, abs_of_nonneg (by positivity)]; linarith
  · rw [h1, show (1 : ℝ) + (1 + (1 : ℝ))⁻¹ = 3 / 2 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]
    simp only [one_mul, sub_self, zero_mul, add_zero]; rw [abs_le]
    constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3 / 2),
      Real.log_le_log (by norm_num) (by norm_num : (3 / 2 : ℝ) ≤ 2)]

/-- Global growth bound $|l(w, \theta)| \le 2\log 2 +
\mathrm{obsLipEnvelope}(w)\,\mathrm{dist}(\theta, 0)$. -/
theorem abs_obsLogLikKernel_le {p q : ℕ} (w : ObsTuple p q) (θ : ParamSpace p q) :
    |obsLogLikKernel w θ| ≤ 2 * Real.log 2 + obsLipEnvelope w * dist θ 0 := by
  have htri : |obsLogLikKernel w θ| ≤
      |obsLogLikKernel w θ - obsLogLikKernel w 0| + |obsLogLikKernel w 0| := by
    simpa only [sub_add_cancel] using
      abs_add_le (obsLogLikKernel w θ - obsLogLikKernel w 0) (obsLogLikKernel w 0)
  linarith [abs_obsLogLikKernel_sub_le w θ 0, abs_obsLogLikKernel_zero_le w]

private lemma obsLipEnvelope_le_of_binary_bound {p q : ℕ} {w : ObsTuple p q} {B : ℝ}
    (hy : w.1 = 0 ∨ w.1 = 1) (hx : ∀ i, |w.2.1 i| ≤ B) (hz : ∀ j, |w.2.2 j| ≤ B) :
    obsLipEnvelope w ≤ 3 * (p : ℝ) * max B 0 + 2 * (q : ℝ) * max B 0 := by
  rw [obsLipEnvelope_def]
  have hy1 : |w.1| ≤ 1 := by rcases hy with h | h <;> simp [h]
  have hsx : ∑ i : Fin p, |w.2.1 i| ≤ (p : ℝ) * max B 0 :=
    (Finset.sum_le_sum fun i _ ↦ (hx i).trans (le_max_left B 0)).trans_eq (by simp)
  have hsz : ∑ j : Fin q, |w.2.2 j| ≤ (q : ℝ) * max B 0 :=
    (Finset.sum_le_sum fun j _ ↦ (hz j).trans (le_max_left B 0)).trans_eq (by simp)
  linarith [mul_le_mul (by linarith : 2 + |w.1| ≤ 3) hsx
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left hsz zero_le_two]

/-- Integrability of `obsLipEnvelope ∘ W` under a.s. binary responses and bounded covariates. -/
theorem integrable_obsLipEnvelope_of_binary_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℕ} {W : Ω → ObsTuple p q} (B : ℝ)
    (hW : Measurable W) (hbdd : ∀ᵐ ω ∂μ, ((W ω).1 = 0 ∨ (W ω).1 = 1) ∧
      (∀ i, |(W ω).2.1 i| ≤ B) ∧ (∀ j, |(W ω).2.2 j| ≤ B)) :
    Integrable (fun ω ↦ obsLipEnvelope (W ω)) μ := by
  refine Integrable.of_bound (measurable_obsLipEnvelope.comp hW).aestronglyMeasurable
    (3 * (p : ℝ) * max B 0 + 2 * (q : ℝ) * max B 0) ?_
  filter_upwards [hbdd] with ω ⟨hy, hx, hz⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (obsLipEnvelope_nonneg _)]
  exact obsLipEnvelope_le_of_binary_bound hy hx hz

/-- Integrability of `ω ↦ obsLogLikKernel (W ω) θ` under a.s. binary responses and bounded
covariates. -/
theorem integrable_obsLogLikKernel_of_binary_ae_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℕ} {W : Ω → ObsTuple p q} (B : ℝ)
    (hW : Measurable W) (hbdd : ∀ᵐ ω ∂μ, ((W ω).1 = 0 ∨ (W ω).1 = 1) ∧
      (∀ i, |(W ω).2.1 i| ≤ B) ∧ (∀ j, |(W ω).2.2 j| ≤ B)) (θ : ParamSpace p q) :
    Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ := by
  refine Integrable.of_bound ((measurable_obsLogLikKernel θ).comp hW).aestronglyMeasurable
    (2 * Real.log 2 + (3 * (p : ℝ) * max B 0 + 2 * (q : ℝ) * max B 0) * dist θ 0) ?_
  filter_upwards [hbdd] with ω ⟨hy, hx, hz⟩
  rw [Real.norm_eq_abs]
  linarith [abs_obsLogLikKernel_le (W ω) θ, mul_le_mul_of_nonneg_right
    (obsLipEnvelope_le_of_binary_bound hy hx hz) (dist_nonneg : 0 ≤ dist θ 0)]

/-- Almost-sure uniform SLLN for the empirical average log-likelihood on compact subsets $\Theta$
under i.i.d. bounded observations. -/
theorem ae_uniform_tendsto_sampleAvgLogLik_of_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {p q : ℕ} {Θ : Set (ParamSpace p q)}
    {W : ℕ → Ω → ObsTuple p q} (B : ℝ) (hΘ : IsCompact Θ)
    (hindep : Pairwise fun i j ↦ IndepFun (W i) (W j) μ)
    (hident : ∀ k, IdentDistrib (W k) (W 0) μ μ) (hW0 : Measurable (W 0))
    (hbdd : ∀ᵐ ω ∂μ, ((W 0 ω).1 = 0 ∨ (W 0 ω).1 = 1) ∧
      (∀ i, |(W 0 ω).2.1 i| ≤ B) ∧ (∀ j, |(W 0 ω).2.2 j| ≤ B)) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ θ ∈ Θ,
      |sampleAvgCriterion (fun k ω' θ' ↦ obsLogLikKernel (W k ω') θ') n ω θ -
        ∫ ω', obsLogLikKernel (W 0 ω') θ ∂μ| < ε :=
  ae_uniform_tendsto_sampleAvgCriterion_of_iid hΘ hindep hident obsLipEnvelope_nonneg
    (fun w θ₁ _ θ₂ _ ↦ abs_obsLogLikKernel_sub_le w θ₁ θ₂)
    (fun θ _ ↦ measurable_obsLogLikKernel θ) measurable_obsLipEnvelope
    (fun θ _ ↦ integrable_obsLogLikKernel_of_binary_ae_bound B hW0 hbdd θ)
    (integrable_obsLipEnvelope_of_binary_ae_bound B hW0 hbdd)

/-! ## Pointwise Conditional KL Divergence and Joint ZIBerRM Law -/

/-- Conditional positive-response probability $(1 - \sigma(\gamma' z))\sigma(\beta' x)$. -/
noncomputable def ziberEventProb {p q : ℕ} (θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) : ℝ :=
  (1 - probZeroInflation (paramGamma θ) z) * probSusceptible (paramBeta θ) x

/-- Definitional unfolding of `ziberEventProb`. -/
theorem ziberEventProb_def {p q : ℕ} (θ : ParamSpace p q) (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ziberEventProb θ x z =
      (1 - probZeroInflation (paramGamma θ) z) * probSusceptible (paramBeta θ) x := by rfl

/-- Strict positivity $0 < q_\theta(x, z)$. -/
theorem ziberEventProb_pos {p q : ℕ} (θ : ParamSpace p q) (x : Fin p → ℝ) (z : Fin q → ℝ) :
    0 < ziberEventProb θ x z := ziberEventProb_def θ x z ▸
  mul_pos (sub_pos.mpr (probZeroInflation_lt_one _ _)) (probSusceptible_pos _ _)

/-- Strict upper bound $q_\theta(x, z) < 1$. -/
theorem ziberEventProb_lt_one {p q : ℕ} (θ : ParamSpace p q) (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ziberEventProb θ x z < 1 :=
  ziberEventProb_def θ x z ▸ (mul_lt_mul_of_pos_right (sub_lt_self 1 (probZeroInflation_pos _ _))
    (probSusceptible_pos _ _)).trans (by simpa using probSusceptible_lt_one (paramBeta θ) x)

/-- Continuity of `(x, z) ↦ ziberEventProb θ x z`. -/
theorem continuous_ziberEventProb {p q : ℕ} (θ : ParamSpace p q) :
    Continuous (fun xz : (Fin p → ℝ) × (Fin q → ℝ) ↦ ziberEventProb θ xz.1 xz.2) := by
  rw [show (fun xz : (Fin p → ℝ) × (Fin q → ℝ) ↦ ziberEventProb θ xz.1 xz.2) = fun xz ↦
      (1 - Real.sigmoid (paramGamma θ ⬝ᵥ xz.2)) * Real.sigmoid (paramBeta θ ⬝ᵥ xz.1) by
    ext xz; rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def]]
  exact (continuous_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp continuous_snd)).sigmoid).mul
    (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp continuous_fst)).sigmoid

/-- Measurability of `(x, z) ↦ ziberEventProb θ x z`. -/
theorem measurable_ziberEventProb {p q : ℕ} (θ : ParamSpace p q) :
    Measurable (fun xz : (Fin p → ℝ) × (Fin q → ℝ) ↦ ziberEventProb θ xz.1 xz.2) :=
  (continuous_ziberEventProb θ).measurable

/-- Identification of `ziberObsProb` at $Y = 1$ with `ziberEventProb`. -/
theorem ziberObsProb_one_eq_ziberEventProb {p q : ℕ} (θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ziberObsProb (paramBeta θ) (paramGamma θ) ⟨1, x, z⟩ = ziberEventProb θ x z := by
  rw [ziberObsProb_def, ziberPmfVal_one, ziberEventProb_def]

/-- Identification of `ziberObsProb` at $Y = 0$ with `1 - ziberEventProb`. -/
theorem ziberObsProb_zero_eq_one_sub_ziberEventProb {p q : ℕ} (θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ziberObsProb (paramBeta θ) (paramGamma θ) ⟨0, x, z⟩ = 1 - ziberEventProb θ x z := by
  rw [ziberObsProb_def, ziberPmfVal_zero, ziberEventProb_def]; ring

/-- Conditional expected log-likelihood $\mathbb{E}_{\theta_0}[l_i(\theta) \mid x, z]$. -/
noncomputable def condExpectedLogLik {p q : ℕ} (θ₀ θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) : ℝ :=
  (1 - ziberEventProb θ₀ x z) * obsLogLikelihood (paramBeta θ) (paramGamma θ) ⟨0, x, z⟩ +
    ziberEventProb θ₀ x z * obsLogLikelihood (paramBeta θ) (paramGamma θ) ⟨1, x, z⟩

/-- Definitional unfolding of `condExpectedLogLik`. -/
theorem condExpectedLogLik_def {p q : ℕ} (θ₀ θ : ParamSpace p q) (x : Fin p → ℝ) (z : Fin q → ℝ) :
    condExpectedLogLik θ₀ θ x z =
      (1 - ziberEventProb θ₀ x z) * obsLogLikelihood (paramBeta θ) (paramGamma θ) ⟨0, x, z⟩ +
        ziberEventProb θ₀ x z * obsLogLikelihood (paramBeta θ) (paramGamma θ) ⟨1, x, z⟩ := by
  rfl

/-- Bernoulli cross-entropy expression for `condExpectedLogLik`. -/
theorem condExpectedLogLik_eq_kl {p q : ℕ} (θ₀ θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) : condExpectedLogLik θ₀ θ x z =
      (1 - ziberEventProb θ₀ x z) * Real.log (1 - ziberEventProb θ x z) +
        ziberEventProb θ₀ x z * Real.log (ziberEventProb θ x z) := by
  rw [condExpectedLogLik_def, obsLogLikelihood_eq_log_ziberObsProb _ _ _ (Or.inl rfl),
    obsLogLikelihood_eq_log_ziberObsProb _ _ _ (Or.inr rfl),
    ziberObsProb_zero_eq_one_sub_ziberEventProb, ziberObsProb_one_eq_ziberEventProb]

private lemma bernoulli_kl_le_and_lt {q₀ q₁ : ℝ}
    (hq₀0 : 0 < q₀) (hq₀1 : q₀ < 1) (hq₁0 : 0 < q₁) (hq₁1 : q₁ < 1) :
    (1 - q₀) * Real.log (1 - q₁) + q₀ * Real.log q₁ ≤
        (1 - q₀) * Real.log (1 - q₀) + q₀ * Real.log q₀ ∧
      (q₁ ≠ q₀ → (1 - q₀) * Real.log (1 - q₁) + q₀ * Real.log q₁ <
        (1 - q₀) * Real.log (1 - q₀) + q₀ * Real.log q₀) := by
  have h10 : 0 < 1 - q₀ := sub_pos.mpr hq₀1
  have hr : ∀ a b : ℝ, a ≠ 0 → a * (Real.log b - b / a) = a * Real.log b - b :=
    fun a b ha ↦ by field_simp [ha]
  have hm0 := mul_le_mul_of_nonneg_left (Real.log_sub_div_le_log_sub_one h10 (sub_pos.mpr hq₁1))
    h10.le
  rw [hr (1 - q₀) (1 - q₁) h10.ne'] at hm0
  refine ⟨?_, fun hne ↦ ?_⟩
  · have hm1 := mul_le_mul_of_nonneg_left (Real.log_sub_div_le_log_sub_one hq₀0 hq₁0) hq₀0.le
    rw [hr q₀ q₁ hq₀0.ne'] at hm1; linarith
  · have hm1 := mul_lt_mul_of_pos_left (Real.log_sub_div_lt_log_sub_one hq₀0 hq₁0 hne.symm) hq₀0
    rw [hr q₀ q₁ hq₀0.ne'] at hm1; linarith

/-- Pointwise Gibbs inequality for `condExpectedLogLik`. -/
theorem condExpectedLogLik_le_self {p q : ℕ} (θ₀ θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) :
    condExpectedLogLik θ₀ θ x z ≤ condExpectedLogLik θ₀ θ₀ x z := by
  rw [condExpectedLogLik_eq_kl, condExpectedLogLik_eq_kl]
  exact (bernoulli_kl_le_and_lt (ziberEventProb_pos θ₀ x z) (ziberEventProb_lt_one θ₀ x z)
    (ziberEventProb_pos θ x z) (ziberEventProb_lt_one θ x z)).1

/-- Strict pointwise Gibbs inequality iff conditional event probabilities differ. -/
theorem condExpectedLogLik_lt_self_iff {p q : ℕ} (θ₀ θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) :
    condExpectedLogLik θ₀ θ x z < condExpectedLogLik θ₀ θ₀ x z ↔
      ziberEventProb θ x z ≠ ziberEventProb θ₀ x z :=
  ⟨fun hlt heq ↦ by simp only [condExpectedLogLik_eq_kl, heq, lt_self_iff_false] at hlt,
    fun hne ↦ by
      rw [condExpectedLogLik_eq_kl, condExpectedLogLik_eq_kl]
      exact (bernoulli_kl_le_and_lt (ziberEventProb_pos θ₀ x z) (ziberEventProb_lt_one θ₀ x z)
        (ziberEventProb_pos θ x z) (ziberEventProb_lt_one θ x z)).2 hne⟩

/-- Pointwise KL-equality iff conditional event probabilities coincide. -/
theorem condExpectedLogLik_eq_self_iff {p q : ℕ} (θ₀ θ : ParamSpace p q)
    (x : Fin p → ℝ) (z : Fin q → ℝ) :
    condExpectedLogLik θ₀ θ x z = condExpectedLogLik θ₀ θ₀ x z ↔
      ziberEventProb θ x z = ziberEventProb θ₀ x z :=
  ⟨fun heq ↦ by_contra fun hne ↦ ((condExpectedLogLik_lt_self_iff θ₀ θ x z).mpr hne).ne heq,
    fun heq ↦ by simp only [condExpectedLogLik_eq_kl, heq]⟩

/-- Joint distributional specification for $W = (Y, \mathbf{X}, \mathbf{Z})$ following the
ZIBerRM conditional law at $\theta_0$, characterized via `lintegral` disintegration. -/
def IsZIBerObservationLaw {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (μ : Measure Ω) (W : Ω → ObsTuple p q) (θ₀ : ParamSpace p q) : Prop :=
  Measurable W ∧ ∀ f : ObsTuple p q → ℝ≥0∞, Measurable f →
    ∫⁻ ω, f (W ω) ∂μ = ∫⁻ ω,
      (ENNReal.ofReal (1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
          f (0, (W ω).2.1, (W ω).2.2) +
        ENNReal.ofReal (ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
          f (1, (W ω).2.1, (W ω).2.2)) ∂μ

/-- Characterization of `IsZIBerObservationLaw`. -/
@[simp, grind =]
theorem isZIBerObservationLaw_iff {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} {W : Ω → ObsTuple p q} {θ₀ : ParamSpace p q} :
    IsZIBerObservationLaw μ W θ₀ ↔ Measurable W ∧ ∀ f : ObsTuple p q → ℝ≥0∞, Measurable f →
      ∫⁻ ω, f (W ω) ∂μ = ∫⁻ ω,
        (ENNReal.ofReal (1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
            f (0, (W ω).2.1, (W ω).2.2) +
          ENNReal.ofReal (ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) *
            f (1, (W ω).2.1, (W ω).2.2)) ∂μ := Iff.rfl

/-- Any observation vector satisfying `IsZIBerObservationLaw` is a.s. binary. -/
theorem ae_binary_of_isZIBerObservationLaw {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    {μ : Measure Ω} {W : Ω → ObsTuple p q} {θ₀ : ParamSpace p q}
    (hW : IsZIBerObservationLaw μ W θ₀) : ∀ᵐ ω ∂μ, (W ω).1 = 0 ∨ (W ω).1 = 1 := by
  let S : Set (ObsTuple p q) := {w | w.1 ≠ 0 ∧ w.1 ≠ 1}
  let f : ObsTuple p q → ℝ≥0∞ := S.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator
    ((measurable_fst (measurableSet_singleton (0 : ℝ)).compl).inter
      (measurable_fst (measurableSet_singleton (1 : ℝ)).compl))
  have hint0 : ∫⁻ ω, f (W ω) ∂μ = 0 := by
    rw [hW.2 f hf]
    simp only [show ∀ x z, f (0, x, z) = 0 from fun _ _ ↦ Set.indicator_of_notMem (by simp [S]) _,
      show ∀ x z, f (1, x, z) = 0 from fun _ _ ↦ Set.indicator_of_notMem (by simp [S]) _,
      mul_zero, add_zero, lintegral_zero]
  filter_upwards [(lintegral_eq_zero_iff (hf.comp hW.1)).mp hint0] with ω hω
  change f (W ω) = 0 at hω; by_contra hnot; push Not at hnot
  rw [show f (W ω) = 1 from Set.indicator_of_mem hnot _] at hω; exact one_ne_zero hω

/-- Bochner tower expectation formula under `IsZIBerObservationLaw`. -/
theorem integral_eq_condExpected_of_isZIBerObservationLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q} {θ₀ : ParamSpace p q}
    (hW : IsZIBerObservationLaw μ W θ₀) {g : ObsTuple p q → ℝ}
    (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (W ω)) μ) :
    Integrable (fun ω ↦
        (1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) * g (0, (W ω).2.1, (W ω).2.2) +
          ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 * g (1, (W ω).2.1, (W ω).2.2)) μ ∧
      ∫ ω, g (W ω) ∂μ =
        ∫ ω, ((1 - ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) * g (0, (W ω).2.1, (W ω).2.2) +
          ziberEventProb θ₀ (W ω).2.1 (W ω).2.2 * g (1, (W ω).2.1, (W ω).2.2)) ∂μ := by
  let q₀ ω := ziberEventProb θ₀ (W ω).2.1 (W ω).2.2
  let t₀ (f : ObsTuple p q → ℝ) ω := (1 - q₀ ω) * f (0, (W ω).2.1, (W ω).2.2)
  let t₁ (f : ObsTuple p q → ℝ) ω := q₀ ω * f (1, (W ω).2.1, (W ω).2.2)
  let cond (f : ObsTuple p q → ℝ) ω := t₀ f ω + t₁ f ω
  have hcov : Measurable (fun ω ↦ (W ω).2) := measurable_snd.comp hW.1
  have hq₀ : Measurable q₀ := (measurable_ziberEventProb θ₀).comp hcov
  have hof : ∀ {f : Ω → ℝ}, (∀ ω, 0 ≤ f ω) →
      (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ ENNReal.ofReal (f ω) :=
    fun hnn ↦ funext fun ω ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (hnn ω)]
  have ieq : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) →
      ∫ ω, f ω ∂μ = (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ).toReal := fun hm hnn ↦
    integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) hm.aestronglyMeasurable
  have nonneg : ∀ {h : ObsTuple p q → ℝ}, Measurable h → (∀ w, 0 ≤ h w) →
      Integrable (fun ω ↦ h (W ω)) μ →
      Integrable (cond h) μ ∧ ∫ ω, h (W ω) ∂μ = ∫ ω, cond h ω ∂μ := fun {h} hm hnn hint ↦ by
    have ht₀_m : Measurable (t₀ h) := (measurable_const.sub hq₀).mul
      (hm.comp (measurable_const.prodMk hcov))
    have ht₁_m : Measurable (t₁ h) := hq₀.mul (hm.comp (measurable_const.prodMk hcov))
    have ht₀_nn : ∀ ω, 0 ≤ t₀ h ω := fun _ ↦
      mul_nonneg (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le (hnn _)
    have ht₁_nn : ∀ ω, 0 ≤ t₁ h ω := fun _ ↦ mul_nonneg (ziberEventProb_pos θ₀ _ _).le (hnn _)
    have hl : ∫⁻ ω, ENNReal.ofReal (h (W ω)) ∂μ =
        (∫⁻ ω, ENNReal.ofReal (t₀ h ω) ∂μ) + ∫⁻ ω, ENNReal.ofReal (t₁ h ω) ∂μ := by
      rw [hW.2 (fun w ↦ ENNReal.ofReal (h w)) (ENNReal.measurable_ofReal.comp hm),
        show (fun ω ↦ ENNReal.ofReal (1 - q₀ ω) * ENNReal.ofReal (h (0, (W ω).2.1, (W ω).2.2)) +
            ENNReal.ofReal (q₀ ω) * ENNReal.ofReal (h (1, (W ω).2.1, (W ω).2.2))) =
            fun ω ↦ ENNReal.ofReal (t₀ h ω) + ENNReal.ofReal (t₁ h ω) from funext fun ω ↦ by
          rw [← ENNReal.ofReal_mul (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le,
            ← ENNReal.ofReal_mul (ziberEventProb_pos θ₀ _ _).le]]
      exact lintegral_add_left (ENNReal.measurable_ofReal.comp ht₀_m) _
    have hlt_top : ∫⁻ ω, ENNReal.ofReal (h (W ω)) ∂μ < ⊤ := by
      rw [← hof fun ω ↦ hnn (W ω)]; exact hint.hasFiniteIntegral
    have ht₀_lt := le_self_add.trans_lt (hl ▸ hlt_top)
    have ht₁_lt := le_add_self.trans_lt (hl ▸ hlt_top)
    have ht₀_i : Integrable (t₀ h) μ :=
      ⟨ht₀_m.aestronglyMeasurable, by rw [HasFiniteIntegral, hof ht₀_nn]; exact ht₀_lt⟩
    have ht₁_i : Integrable (t₁ h) μ :=
      ⟨ht₁_m.aestronglyMeasurable, by rw [HasFiniteIntegral, hof ht₁_nn]; exact ht₁_lt⟩
    refine ⟨ht₀_i.add ht₁_i, ?_⟩
    change ∫ ω, h (W ω) ∂μ = ∫ ω, t₀ h ω + t₁ h ω ∂μ
    rw [integral_add ht₀_i ht₁_i,
      ieq (show Measurable (fun ω ↦ h (W ω)) from hm.comp hW.1) fun ω ↦ hnn (W ω),
      ieq ht₀_m ht₀_nn, ieq ht₁_m ht₁_nn, hl, ENNReal.toReal_add ht₀_lt.ne ht₁_lt.ne]
  let gPos : ObsTuple p q → ℝ := fun w ↦ max (g w) 0
  let gNeg : ObsTuple p q → ℝ := fun w ↦ max (-g w) 0
  have hpM : Measurable gPos := hg_meas.max measurable_const
  have hnM : Measurable gNeg := hg_meas.neg.max measurable_const
  have hpI0 : Integrable (fun ω ↦ gPos (W ω)) μ := hg_int.pos_part
  have hnI0 : Integrable (fun ω ↦ gNeg (W ω)) μ := hg_int.neg_part
  obtain ⟨hpI, hpeq⟩ := nonneg hpM (fun _ ↦ le_max_right _ _) hpI0
  obtain ⟨hnI, hneq⟩ := nonneg hnM (fun _ ↦ le_max_right _ _) hnI0
  have hdec : ∀ w, gPos w - gNeg w = g w := fun w ↦ by
    dsimp [gPos, gNeg]; rcases le_total 0 (g w) with hr | hr <;> simp [hr]
  have hfc : cond g = fun ω ↦ cond gPos ω - cond gNeg ω := by
    ext ω; dsimp [cond, t₀, t₁]
    rw [← hdec (0, (W ω).2.1, (W ω).2.2), ← hdec (1, (W ω).2.1, (W ω).2.2)]; ring
  change Integrable (cond g) μ ∧ ∫ ω, g (W ω) ∂μ = ∫ ω, cond g ω ∂μ
  refine ⟨by rw [hfc]; exact hpI.sub hnI, ?_⟩
  rw [show (fun ω ↦ g (W ω)) = fun ω ↦ gPos (W ω) - gNeg (W ω) from funext fun ω ↦ (hdec _).symm,
    hfc, integral_sub hpI0 hnI0, hpeq, hneq]
  exact (integral_sub hpI hnI).symm

/-- Population expected log-likelihood coincides with the expectation of `condExpectedLogLik`. -/
theorem expectedLogLik_eq_integral_condExpectedLogLik {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q} {θ₀ θ : ParamSpace p q}
    (hW : IsZIBerObservationLaw μ W θ₀)
    (hint : Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    Integrable (fun ω ↦ condExpectedLogLik θ₀ θ (W ω).2.1 (W ω).2.2) μ ∧
      ∫ ω, obsLogLikKernel (W ω) θ ∂μ =
        ∫ ω, condExpectedLogLik θ₀ θ (W ω).2.1 (W ω).2.2 ∂μ := by
  simpa only [condExpectedLogLik_def, obsLogLikKernel_def, tupleToObs_def] using
    integral_eq_condExpected_of_isZIBerObservationLaw hW (measurable_obsLogLikKernel θ) hint

/-- Population Gibbs inequality: $\theta_0$ maximizes expected log-likelihood. -/
theorem expectedLogLik_le_self {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q} {θ₀ θ : ParamSpace p q}
    (hW : IsZIBerObservationLaw μ W θ₀)
    (hint₀ : Integrable (fun ω ↦ obsLogLikKernel (W ω) θ₀) μ)
    (hint : Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    ∫ ω, obsLogLikKernel (W ω) θ ∂μ ≤ ∫ ω, obsLogLikKernel (W ω) θ₀ ∂μ := by
  obtain ⟨hc, heq⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW hint
  obtain ⟨hc₀, heq₀⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW hint₀
  rw [heq, heq₀]; exact integral_mono hc hc₀ fun ω ↦ condExpectedLogLik_le_self θ₀ θ _ _

/-- Global Lipschitz bound for the population log-likelihood. -/
theorem abs_expectedLogLik_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q}
    (henv : Integrable (fun ω ↦ obsLipEnvelope (W ω)) μ) {θ₁ θ₂ : ParamSpace p q}
    (hint₁ : Integrable (fun ω ↦ obsLogLikKernel (W ω) θ₁) μ)
    (hint₂ : Integrable (fun ω ↦ obsLogLikKernel (W ω) θ₂) μ) :
    |∫ ω, obsLogLikKernel (W ω) θ₁ ∂μ - ∫ ω, obsLogLikKernel (W ω) θ₂ ∂μ| ≤
      (∫ ω, obsLipEnvelope (W ω) ∂μ) * dist θ₁ θ₂ := by
  rw [← integral_sub hint₁ hint₂]
  exact MeasureTheory.abs_integral_le_integral_abs.trans <|
    (integral_mono (hint₁.sub hint₂).abs (henv.mul_const _) fun ω ↦
      abs_obsLogLikKernel_sub_le (W ω) θ₁ θ₂).trans_eq (integral_mul_const _ _)

/-- Continuity of the population expected log-likelihood on `ParamSpace p q`. -/
theorem continuous_expectedLogLik {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q}
    (henv : Integrable (fun ω ↦ obsLipEnvelope (W ω)) μ)
    (hint : ∀ θ : ParamSpace p q, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    Continuous (fun θ : ParamSpace p q ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) := by
  rw [Metric.continuous_iff]; intro θ ε hε
  let L : ℝ := max (∫ ω, obsLipEnvelope (W ω) ∂μ) 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  refine ⟨ε / L, div_pos hε hL, fun θ' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_expectedLogLik_sub_le henv (hint θ') (hint θ)).trans_lt
    ((mul_le_mul_of_nonneg_right (le_max_left _ 1) dist_nonneg).trans_lt
      ((mul_lt_mul_of_pos_left hdist hL).trans_eq (mul_div_cancel₀ ε hL.ne')))

/-- Exact characterization of strict KL identifiability of the ZIBerRM population
log-likelihood. -/
theorem isKLIdentifiableOn_populationLogLik_iff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple p q}
    {Θ : Set (ParamSpace p q)} {θ₀ : ParamSpace p q}
    (hθ₀ : θ₀ ∈ Θ) (hW : IsZIBerObservationLaw μ W θ₀)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    IsKLIdentifiableOn Θ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ ↔
      ∀ θ ∈ Θ, θ ≠ θ₀ → ¬ (∀ᵐ ω ∂μ, ziberEventProb θ (W ω).2.1 (W ω).2.2 =
          ziberEventProb θ₀ (W ω).2.1 (W ω).2.2) := by
  rw [isKLIdentifiableOn_iff]
  refine ⟨fun ⟨_, hlt⟩ θ hθ hne hae ↦ ?_, fun hsep ↦ ⟨hθ₀, fun θ hθ hne ↦ ?_⟩⟩
  · obtain ⟨_, heq⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW (hint θ hθ)
    obtain ⟨_, heq₀⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW (hint θ₀ hθ₀)
    have hint_eq := integral_congr_ae
      (hae.mono fun ω hω ↦ (condExpectedLogLik_eq_self_iff θ₀ θ _ _).mpr hω)
    linarith [hlt θ hθ hne, heq, heq₀, hint_eq]
  · obtain ⟨hc, heq⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW (hint θ hθ)
    obtain ⟨hc₀, heq₀⟩ := expectedLogLik_eq_integral_condExpectedLogLik hW (hint θ₀ hθ₀)
    let gap ω := condExpectedLogLik θ₀ θ₀ (W ω).2.1 (W ω).2.2 -
      condExpectedLogLik θ₀ θ (W ω).2.1 (W ω).2.2
    have hgap_nn : 0 ≤ gap := fun ω ↦ sub_nonneg.mpr (condExpectedLogLik_le_self θ₀ θ _ _)
    have hgap_ne : ∫ ω, gap ω ∂μ ≠ 0 := fun hzero ↦ hsep θ hθ hne <| by
      filter_upwards [(integral_eq_zero_iff_of_nonneg hgap_nn (hc₀.sub hc)).mp hzero] with ω hω
      exact (condExpectedLogLik_eq_self_iff θ₀ θ _ _).mp (sub_eq_zero.mp hω).symm
    have hgap_pos : 0 < ∫ ω, gap ω ∂μ := lt_of_le_of_ne (integral_nonneg hgap_nn) hgap_ne.symm
    linarith [integral_sub hc₀ hc]

/-! ## Design-Support Identifiability, Witnesses, and Sharpness Counterexamples -/

private lemma sigmoid_three_point_scale_eq_one {a₀ a₁ u₀ δ v₀ η : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hδ : δ ≠ 0)
    (hm : a₁ * Real.sigmoid (v₀ - η) = a₀ * Real.sigmoid (u₀ - δ))
    (h0 : a₁ * Real.sigmoid v₀ = a₀ * Real.sigmoid u₀)
    (hp : a₁ * Real.sigmoid (v₀ + η) = a₀ * Real.sigmoid (u₀ + δ)) : a₁ = a₀ := by
  let c : ℝ := a₁ / a₀
  have hinv : ∀ y w : ℝ, a₁ * Real.sigmoid y = a₀ * Real.sigmoid w →
      Real.exp (-y) = c * (1 + Real.exp (-w)) - 1 := fun y w hyw ↦ by
    have hmul : (Real.sigmoid y)⁻¹ = c * (Real.sigmoid w)⁻¹ := by
      dsimp [c]; field_simp [ha₀.ne', (Real.sigmoid_pos y).ne', (Real.sigmoid_pos w).ne']
      rw [← hyw, mul_comm]
    rw [Real.sigmoid_def, inv_inv, Real.sigmoid_def, inv_inv] at hmul; linarith
  have hsq : ∀ s t : ℝ, Real.exp (-(s - t)) * Real.exp (-(s + t)) = (Real.exp (-s)) ^ 2 :=
    fun s t ↦ by rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hrel : (c * (1 + Real.exp (-(u₀ - δ))) - 1) * (c * (1 + Real.exp (-(u₀ + δ))) - 1) =
      (c * (1 + Real.exp (-u₀)) - 1) ^ 2 := by
    rw [← hinv _ _ hm, ← hinv _ _ hp, ← hinv _ _ h0, hsq v₀ η]
  have hfactor : c * (c - 1) *
      (Real.exp (-(u₀ - δ)) + Real.exp (-(u₀ + δ)) - 2 * Real.exp (-u₀)) = 0 := by
    linear_combination hrel - c ^ 2 * hsq u₀ δ
  have hcosh : Real.exp (-(u₀ - δ)) + Real.exp (-(u₀ + δ)) - 2 * Real.exp (-u₀) =
      Real.exp (-u₀) * Real.exp (-δ) * (Real.exp δ - 1) ^ 2 := by
    have he1 : Real.exp (-δ) * Real.exp δ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [show Real.exp (-(u₀ - δ)) = Real.exp (-u₀) * Real.exp δ by
          rw [← Real.exp_add]; congr 1; ring,
      show Real.exp (-(u₀ + δ)) = Real.exp (-u₀) * Real.exp (-δ) by
          rw [← Real.exp_add]; congr 1; ring,
      mul_assoc, show Real.exp (-δ) * (Real.exp δ - 1) ^ 2 =
          Real.exp δ + Real.exp (-δ) - 2 by linear_combination (Real.exp δ - 2) * he1]; ring
  have hcosh_pos : 0 < Real.exp (-(u₀ - δ)) + Real.exp (-(u₀ + δ)) - 2 * Real.exp (-u₀) := by
    rw [hcosh]; exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (by simpa using Real.exp_injective.ne hδ)))
  exact (div_eq_one_iff_eq ha₀.ne').mp (sub_eq_zero.mp <|
    (mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hcosh_pos.ne')).resolve_left
      (div_pos ha₁ ha₀).ne')

private lemma eq_of_dotProduct_eq_on_span {k : ℕ} {a b : Fin k → ℝ} {T : Set (Fin k → ℝ)}
    (hT : Submodule.span ℝ T = ⊤) (h : ∀ x ∈ T, a ⬝ᵥ x = b ⬝ᵥ x) : a = b := by
  refine sub_eq_zero.mp (dotProduct_eq_zero _ fun w ↦ ?_)
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp) (fun x y _ _ hx hy ↦ ?_)
    (fun c x _ hx ↦ ?_) (by rw [hT]; trivial : w ∈ Submodule.span ℝ T)
  · change (a - b) ⬝ᵥ x = 0
    simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (h x hx)
  · simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hx hy ⊢; linarith
  · simp only [dotProduct, Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [show ∑ i : Fin k, (a - b) i * (c * x i) = c * ∑ i : Fin k, (a - b) i * x i by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hx, mul_zero]

/-- General algebraic identifiability criterion on a covariate support set $S$ containing three
collinear $x$-points at a fixed $z_{\mathrm{base}}$ with $\beta_0 \cdot v \neq 0$, a spanning
$x$-slice at $z_{\mathrm{base}}$, and a spanning $z$-projection. -/
theorem param_eq_of_ziberEventProb_eq_on {p q : ℕ}
    {S : Set ((Fin p → ℝ) × (Fin q → ℝ))} {θ₀ θ : ParamSpace p q}
    {x₀ v : Fin p → ℝ} {zBase : Fin q → ℝ} (hv : paramBeta θ₀ ⬝ᵥ v ≠ 0)
    (hxm : (x₀ - v, zBase) ∈ S) (hx0 : (x₀, zBase) ∈ S) (hxp : (x₀ + v, zBase) ∈ S)
    (hxSpan : Submodule.span ℝ {x : Fin p → ℝ | (x, zBase) ∈ S} = ⊤)
    (hzSpan : Submodule.span ℝ {z : Fin q → ℝ | ∃ x, (x, z) ∈ S} = ⊤)
    (heq : ∀ x z, (x, z) ∈ S → ziberEventProb θ x z = ziberEventProb θ₀ x z) : θ = θ₀ := by
  have hpi₀ : 0 < 1 - probZeroInflation (paramGamma θ₀) zBase :=
    sub_pos.mpr (probZeroInflation_lt_one _ _)
  have hpi₁ : 0 < 1 - probZeroInflation (paramGamma θ) zBase :=
    sub_pos.mpr (probZeroInflation_lt_one _ _)
  have hds (β : Fin p → ℝ) : β ⬝ᵥ (x₀ - v) = β ⬝ᵥ x₀ - β ⬝ᵥ v := by
    simp [dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hda (β : Fin p → ℝ) : β ⬝ᵥ (x₀ + v) = β ⬝ᵥ x₀ + β ⬝ᵥ v := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  have ha_eq := sigmoid_three_point_scale_eq_one hpi₀ hpi₁ hv
    (by simpa only [ziberEventProb_def, probSusceptible_def, hds] using heq _ _ hxm)
    (by simpa only [ziberEventProb_def, probSusceptible_def] using heq _ _ hx0)
    (by simpa only [ziberEventProb_def, probSusceptible_def, hda] using heq _ _ hxp)
  have hbeta : paramBeta θ = paramBeta θ₀ := eq_of_dotProduct_eq_on_span hxSpan fun x hx ↦ by
    have heqx := heq x zBase hx; rw [ziberEventProb_def, ziberEventProb_def, ha_eq] at heqx
    have hsig := mul_left_cancel₀ hpi₀.ne' heqx
    rwa [probSusceptible_def, probSusceptible_def, Real.sigmoid_inj] at hsig
  have hgamma : paramGamma θ = paramGamma θ₀ := eq_of_dotProduct_eq_on_span hzSpan
    fun z ⟨x, hxz⟩ ↦ by
      have heqz := heq x z hxz; rw [ziberEventProb_def, ziberEventProb_def, hbeta] at heqz
      have h1sub := mul_right_cancel₀ (probSusceptible_pos (paramBeta θ₀) x).ne' heqz
      have hsig : probZeroInflation (paramGamma θ) z = probZeroInflation (paramGamma θ₀) z := by
        linarith
      rwa [probZeroInflation_def, probZeroInflation_def, Real.sigmoid_inj] at hsig
  exact paramSpace_ext_iff.mpr ⟨hbeta, hgamma⟩

private lemma span_fin2_basis_grid {T : Set (Fin 2 → ℝ)}
    (h0 : (![1, 0] : Fin 2 → ℝ) ∈ T) (h1 : (![1, 1] : Fin 2 → ℝ) ∈ T) :
    Submodule.span ℝ T = ⊤ := by
  rw [Submodule.eq_top_iff']; intro w
  rw [show w = (w 0 - w 1) • (![1, 0] : Fin 2 → ℝ) + w 1 • (![1, 1] : Fin 2 → ℝ) by
    ext i; fin_cases i <;> simp]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
    (Submodule.smul_mem _ _ (Submodule.subset_span h1))

/-- Explicit $p = q = 2$ three-point grid identifiability theorem on
$\{(1, -1), (1, 0), (1, 1)\} \times \{(1, 0), (1, 1)\}$ when $(\beta_0)_1 \neq 0$. -/
theorem ziberEventProb_eq_imp_eq_of_grid {θ₀ θ : ParamSpace 2 2} (hslope : paramBeta θ₀ 1 ≠ 0)
    (heq : ∀ x ∈ ({![1, -1], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)),
      ∀ z ∈ ({![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)),
        ziberEventProb θ x z = ziberEventProb θ₀ x z) : θ = θ₀ :=
  param_eq_of_ziberEventProb_eq_on (S := ({![1, -1], ![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)) ×ˢ
      ({![1, 0], ![1, 1]} : Set (Fin 2 → ℝ)))
    (x₀ := ![1, 0]) (v := ![0, 1]) (zBase := ![1, 0]) (by simpa [dotProduct] using hslope)
    ⟨by rw [show (![1, 0] : Fin 2 → ℝ) - ![0, 1] = ![1, -1] by ext i; fin_cases i <;> norm_num]
        simp, by simp⟩
    ⟨by simp, by simp⟩
    ⟨by rw [show (![1, 0] : Fin 2 → ℝ) + ![0, 1] = ![1, 1] by ext i; fin_cases i <;> norm_num]
        simp, by simp⟩
    (span_fin2_basis_grid ⟨by simp, by simp⟩ ⟨by simp, by simp⟩)
    (span_fin2_basis_grid ⟨![1, 0], by simp, by simp⟩ ⟨![1, 0], by simp, by simp⟩)
    fun x z hxz ↦ heq x hxz.1 z hxz.2

/-- Sufficient topological-support condition for `IsKLIdentifiableOn` under
`IsZIBerObservationLaw`. -/
theorem isKLIdentifiableOn_of_support {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : ℕ}
    {W : Ω → ObsTuple p q} {Θ : Set (ParamSpace p q)} {θ₀ : ParamSpace p q}
    {S : Set ((Fin p → ℝ) × (Fin q → ℝ))} {x₀ v : Fin p → ℝ} {zBase : Fin q → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hW : IsZIBerObservationLaw μ W θ₀)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ)
    (hsupp : ∀ xz ∈ S, ∀ U ∈ 𝓝 xz, μ {ω | (W ω).2 ∈ U} ≠ 0) (hv : paramBeta θ₀ ⬝ᵥ v ≠ 0)
    (hxm : (x₀ - v, zBase) ∈ S) (hx0 : (x₀, zBase) ∈ S) (hxp : (x₀ + v, zBase) ∈ S)
    (hxSpan : Submodule.span ℝ {x : Fin p → ℝ | (x, zBase) ∈ S} = ⊤)
    (hzSpan : Submodule.span ℝ {z : Fin q → ℝ | ∃ x, (x, z) ∈ S} = ⊤) :
    IsKLIdentifiableOn Θ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ := by
  rw [isKLIdentifiableOn_populationLogLik_iff hθ₀ hW hint]; intro θ _ hne hae; apply hne
  refine param_eq_of_ziberEventProb_eq_on hv hxm hx0 hxp hxSpan hzSpan fun x z hxz ↦ ?_
  by_contra hneq
  exact hsupp (x, z) hxz _
    ((isOpen_ne_fun (continuous_ziberEventProb θ) (continuous_ziberEventProb θ₀)).mem_nhds hneq)
    (measure_mono_null (fun _ h ↦ h) (ae_iff.mp hae))

/-- Discrete-support specialization of `isKLIdentifiableOn_of_support`. -/
theorem isKLIdentifiableOn_of_atom_support {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℕ} {W : Ω → ObsTuple p q} {Θ : Set (ParamSpace p q)} {θ₀ : ParamSpace p q}
    {S : Set ((Fin p → ℝ) × (Fin q → ℝ))} {x₀ v : Fin p → ℝ} {zBase : Fin q → ℝ}
    (hθ₀ : θ₀ ∈ Θ) (hW : IsZIBerObservationLaw μ W θ₀)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ)
    (hsupp : ∀ xz ∈ S, μ {ω | (W ω).2 = xz} ≠ 0) (hv : paramBeta θ₀ ⬝ᵥ v ≠ 0)
    (hxm : (x₀ - v, zBase) ∈ S) (hx0 : (x₀, zBase) ∈ S) (hxp : (x₀ + v, zBase) ∈ S)
    (hxSpan : Submodule.span ℝ {x : Fin p → ℝ | (x, zBase) ∈ S} = ⊤)
    (hzSpan : Submodule.span ℝ {z : Fin q → ℝ | ∃ x, (x, z) ∈ S} = ⊤) :
    IsKLIdentifiableOn Θ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ :=
  isKLIdentifiableOn_of_support hθ₀ hW hint (fun xz hxz _ hU h0 ↦ hsupp xz hxz <|
    measure_mono_null (fun _ (hω : (W _).2 = xz) ↦ by simpa [hω] using mem_of_mem_nhds hU) h0)
    hv hxm hx0 hxp hxSpan hzSpan

/-- Uniform-covariate joint ZIBerRM probability mass function on `CovIdx × Bool`. -/
noncomputable def ziberFiniteJointPMF {CovIdx : Type*} [Fintype CovIdx] [Nonempty CovIdx]
    {p q : ℕ} (θ₀ : ParamSpace p q) (xMap : CovIdx → Fin p → ℝ) (zMap : CovIdx → Fin q → ℝ) :
    PMF (CovIdx × Bool) :=
  PMF.ofFintype (fun ω ↦ (Fintype.card CovIdx : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (if ω.2 then ziberEventProb θ₀ (xMap ω.1) (zMap ω.1)
        else 1 - ziberEventProb θ₀ (xMap ω.1) (zMap ω.1)))
    (by
      rw [Fintype.sum_prod_type]
      have hin (c : CovIdx) : (∑ b : Bool, (Fintype.card CovIdx : ℝ≥0∞)⁻¹ * ENNReal.ofReal
          (if b then ziberEventProb θ₀ (xMap c) (zMap c)
            else 1 - ziberEventProb θ₀ (xMap c) (zMap c))) = (Fintype.card CovIdx : ℝ≥0∞)⁻¹ := by
        rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte, ← mul_add,
          ← ENNReal.ofReal_add (ziberEventProb_pos θ₀ _ _).le
            (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]; simp
      simp_rw [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _))

/-- Pointwise probability mass formula for `ziberFiniteJointPMF`. -/
@[simp]
theorem ziberFiniteJointPMF_apply {CovIdx : Type*} [Fintype CovIdx] [Nonempty CovIdx]
    {p q : ℕ} (θ₀ : ParamSpace p q) (xMap : CovIdx → Fin p → ℝ) (zMap : CovIdx → Fin q → ℝ)
    (ω : CovIdx × Bool) :
    ziberFiniteJointPMF θ₀ xMap zMap ω = (Fintype.card CovIdx : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (if ω.2 then ziberEventProb θ₀ (xMap ω.1) (zMap ω.1)
        else 1 - ziberEventProb θ₀ (xMap ω.1) (zMap ω.1)) := by
  simp [ziberFiniteJointPMF]

/-- `ziberFiniteJointPMF` satisfies `IsZIBerObservationLaw` at `θ₀`. -/
theorem ziberFiniteJointPMF_law {CovIdx : Type*} [Fintype CovIdx] [Nonempty CovIdx]
    [MeasurableSpace CovIdx] [MeasurableSingletonClass CovIdx]
    {p q : ℕ} (θ₀ : ParamSpace p q) (xMap : CovIdx → Fin p → ℝ) (zMap : CovIdx → Fin q → ℝ) :
    IsZIBerObservationLaw (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure
      (fun ω : CovIdx × Bool ↦ (if ω.2 then (1 : ℝ) else 0, xMap ω.1, zMap ω.1)) θ₀ := by
  refine ⟨measurable_of_finite _, fun f _ ↦ ?_⟩
  rw [lintegral_fintype, lintegral_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    ziberFiniteJointPMF, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true]
  set q₀ := ziberEventProb θ₀ (xMap c) (zMap c); set w := (Fintype.card CovIdx : ℝ≥0∞)⁻¹
  have h1 : ENNReal.ofReal q₀ + ENNReal.ofReal (1 - q₀) = 1 := by
    rw [← ENNReal.ofReal_add (ziberEventProb_pos θ₀ _ _).le
      (sub_pos.mpr (ziberEventProb_lt_one θ₀ _ _)).le]; simp
  trans (ENNReal.ofReal (1 - q₀) * f (0, xMap c, zMap c) +
      ENNReal.ofReal q₀ * f (1, xMap c, zMap c)) *
      (w * (ENNReal.ofReal q₀ + ENNReal.ofReal (1 - q₀)))
  · rw [h1, mul_one]; ring
  · ring

/-- Each covariate atom `(xMap c, zMap c)` has strictly positive probability under
`ziberFiniteJointPMF`. -/
theorem ziberFiniteJointPMF_atom_pos {CovIdx : Type*} [Fintype CovIdx] [Nonempty CovIdx]
    [MeasurableSpace CovIdx] [MeasurableSingletonClass CovIdx]
    {p q : ℕ} (θ₀ : ParamSpace p q) (xMap : CovIdx → Fin p → ℝ) (zMap : CovIdx → Fin q → ℝ)
    (c : CovIdx) :
    (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure
      {ω : CovIdx × Bool | (xMap ω.1, zMap ω.1) = (xMap c, zMap c)} ≠ 0 := by
  intro h0
  have hle : (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure {(c, true)} ≤ 0 :=
    (measure_mono (Set.singleton_subset_iff.mpr rfl)).trans h0.le
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), nonpos_iff_eq_zero] at hle
  simp only [ziberFiniteJointPMF, PMF.ofFintype_apply, ↓reduceIte] at hle
  exact (ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.ofReal_pos.mpr (ziberEventProb_pos θ₀ _ _)).ne').ne' hle

/-- Bounded covariates yield binary-response and integrability bounds under
`ziberFiniteJointPMF`. -/
theorem ziberFiniteJointPMF_bdd_int {CovIdx : Type*} [Fintype CovIdx] [Nonempty CovIdx]
    [MeasurableSpace CovIdx] [MeasurableSingletonClass CovIdx] {p q : ℕ}
    (θ₀ : ParamSpace p q) (xMap : CovIdx → Fin p → ℝ) (zMap : CovIdx → Fin q → ℝ)
    (hx : ∀ c i, |xMap c i| ≤ 1) (hz : ∀ c j, |zMap c j| ≤ 1) :
    (∀ ω : CovIdx × Bool, ((if ω.2 then (1 : ℝ) else 0) = 0 ∨
          (if ω.2 then (1 : ℝ) else 0) = 1) ∧
        (∀ i, |xMap ω.1 i| ≤ 1) ∧ (∀ j, |zMap ω.1 j| ≤ 1)) ∧
      (∀ θ : ParamSpace p q, Integrable (fun ω : CovIdx × Bool ↦
          obsLogLikKernel (if ω.2 then (1 : ℝ) else 0, xMap ω.1, zMap ω.1) θ)
        (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure) := by
  have hbdd : ∀ ω : CovIdx × Bool, ((if ω.2 then (1 : ℝ) else 0) = 0 ∨
        (if ω.2 then (1 : ℝ) else 0) = 1) ∧
      (∀ i, |xMap ω.1 i| ≤ 1) ∧ (∀ j, |zMap ω.1 j| ≤ 1) :=
    fun ω ↦ ⟨by cases ω.2 <;> simp, fun i ↦ hx ω.1 i, fun j ↦ hz ω.1 j⟩
  exact ⟨hbdd, integrable_obsLogLikKernel_of_binary_ae_bound
    (μ := (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure) 1
    (ziberFiniteJointPMF_law θ₀ xMap zMap).1 (.of_forall hbdd)⟩

/-- Concrete finite-probability witness where `IsZIBerObservationLaw`, boundedness,
integrability, and `IsKLIdentifiableOn Set.univ` hold jointly. -/
theorem exists_ziber_klIdentifiable_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2) (θ₀ : ParamSpace 2 2),
      θ₀ ≠ 0 ∧
      IsZIBerObservationLaw μ W θ₀ ∧
        (∀ ω, ((W ω).1 = 0 ∨ (W ω).1 = 1) ∧
          (∀ i, |(W ω).2.1 i| ≤ 1) ∧ (∀ j, |(W ω).2.2 j| ≤ 1)) ∧
        (∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) ∧
        IsKLIdentifiableOn Set.univ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ := by
  let Cov := Fin 3 × Fin 2
  let xMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 0], ![1, 1]] : Fin 3 → Fin 2 → ℝ) c.1
  let zMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, 0], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.2
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 1] ![0, 0]
  let μ := (ziberFiniteJointPMF θ₀ xMap zMap).toMeasure
  let W : Cov × Bool → ObsTuple 2 2 := fun ω ↦ (if ω.2 then (1 : ℝ) else 0, xMap ω.1, zMap ω.1)
  have hθ₀_ne : θ₀ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg paramBeta h) 1
    simp [θ₀] at this
  have hlaw := ziberFiniteJointPMF_law θ₀ xMap zMap
  obtain ⟨hbdd, hint⟩ := ziberFiniteJointPMF_bdd_int θ₀ xMap zMap
    (fun ⟨c1, _⟩ i ↦ by dsimp [xMap]; fin_cases c1 <;> fin_cases i <;> norm_num)
    (fun ⟨_, c2⟩ j ↦ by dsimp [zMap]; fin_cases c2 <;> fin_cases j <;> norm_num)
  refine ⟨Cov × Bool, inferInstance, μ, inferInstance, W, θ₀, hθ₀_ne, hlaw, hbdd, hint, ?_⟩
  rw [isKLIdentifiableOn_populationLogLik_iff (Set.mem_univ θ₀) hlaw (fun θ _ ↦ hint θ)]
  intro θ _ hne hae; apply hne
  refine ziberEventProb_eq_imp_eq_of_grid (by simp [θ₀]) fun x hx z hz ↦ ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, xMap (i, 0) = x := by
    rcases hx with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]
  obtain ⟨j, rfl⟩ : ∃ j : Fin 2, zMap (0, j) = z := by
    rcases hz with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
  by_contra hneq
  exact ziberFiniteJointPMF_atom_pos θ₀ xMap zMap (i, j) <| measure_mono_null (fun ω hω ↦ by
    have ⟨hxw, hzw⟩ := Prod.ext_iff.mp hω
    change ziberEventProb θ (W ω).2.1 (W ω).2.2 ≠ ziberEventProb θ₀ (W ω).2.1 (W ω).2.2
    simp only [W, xMap, zMap] at *
    rw [hxw, hzw]; exact hneq) (ae_iff.mp hae)

/-! ### Sharpness Counterexample 1: Shared Covariates ($X = Z$) -/

/-- Logistic-symmetry swap identity when $p = q$ and $X = Z = x$. -/
theorem ziberEventProb_neg_swap {p : ℕ} (β₀ γ₀ x : Fin p → ℝ) :
    ziberEventProb (mkParam (-γ₀) (-β₀)) x x = ziberEventProb (mkParam β₀ γ₀) x x := by
  rw [ziberEventProb_def, ziberEventProb_def, probZeroInflation_def, probZeroInflation_def,
    probSusceptible_def, probSusceptible_def, paramBeta_mkParam, paramGamma_mkParam,
    paramBeta_mkParam, paramGamma_mkParam]
  simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Real.sigmoid_neg]; ring

/-- Distinctness of `mkParam (-γ₀) (-β₀)` when `β₀ + γ₀ ≠ 0`. -/
theorem mkParam_neg_swap_ne {p : ℕ} {β₀ γ₀ : Fin p → ℝ} (hne : β₀ + γ₀ ≠ 0) :
    mkParam (-γ₀) (-β₀) ≠ mkParam β₀ γ₀ := fun h ↦ hne <| by
  rw [paramSpace_ext_iff, paramBeta_mkParam, paramGamma_mkParam,
    paramBeta_mkParam, paramGamma_mkParam] at h
  rw [← h.2, add_neg_cancel]

/-- Failure of KL identifiability whenever $X = Z$ a.s. and $\beta_0 + \gamma_0 \neq 0$. -/
theorem not_isKLIdentifiableOn_of_shared_covariates {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {W : Ω → ObsTuple p p} {Θ : Set (ParamSpace p p)}
    {β₀ γ₀ : Fin p → ℝ} (hθ₀ : mkParam β₀ γ₀ ∈ Θ) (hswap : mkParam (-γ₀) (-β₀) ∈ Θ)
    (hne : β₀ + γ₀ ≠ 0) (hW : IsZIBerObservationLaw μ W (mkParam β₀ γ₀))
    (hXZ : ∀ᵐ ω ∂μ, (W ω).2.1 = (W ω).2.2)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    ¬ IsKLIdentifiableOn Θ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) (mkParam β₀ γ₀) := by
  rw [isKLIdentifiableOn_populationLogLik_iff hθ₀ hW hint]; push Not
  refine ⟨mkParam (-γ₀) (-β₀), hswap, mkParam_neg_swap_ne hne, ?_⟩
  filter_upwards [hXZ] with ω hω
  rw [hω]; exact ziberEventProb_neg_swap β₀ γ₀ (W ω).2.2

/-- Concrete $p = q = 2$ witness with $X = Z$ everywhere and bounded spanning covariates where
`IsKLIdentifiableOn Set.univ` fails. -/
theorem exists_shared_covariate_unidentifiable_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2) (θ₀ : ParamSpace 2 2),
      IsZIBerObservationLaw μ W θ₀ ∧ (∀ ω, (W ω).2.1 = (W ω).2.2) ∧
        (∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) ∧
        ¬ IsKLIdentifiableOn Set.univ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) θ₀ := by
  let xMap : Fin 3 → Fin 2 → ℝ := ![![1, -1], ![1, 0], ![1, 1]]
  let θ₀ : ParamSpace 2 2 := mkParam ![0, 1] ![0, 1]
  let μ := (ziberFiniteJointPMF θ₀ xMap xMap).toMeasure
  let W : Fin 3 × Bool → ObsTuple 2 2 := fun ω ↦ (if ω.2 then (1 : ℝ) else 0, xMap ω.1, xMap ω.1)
  have hlaw := ziberFiniteJointPMF_law θ₀ xMap xMap
  have hbx : ∀ c i, |xMap c i| ≤ 1 := fun c i ↦ by
    dsimp [xMap]; fin_cases c <;> fin_cases i <;> norm_num
  obtain ⟨_, hint⟩ := ziberFiniteJointPMF_bdd_int θ₀ xMap xMap hbx hbx
  have hne : (![0, 1] : Fin 2 → ℝ) + ![0, 1] ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; norm_num at h1
  exact ⟨Fin 3 × Bool, inferInstance, μ, inferInstance, W, θ₀, hlaw, fun _ ↦ rfl, hint,
    not_isKLIdentifiableOn_of_shared_covariates (Set.mem_univ θ₀) (Set.mem_univ _) hne hlaw
      (.of_forall fun _ ↦ rfl) (fun θ _ ↦ hint θ)⟩

/-! ### Sharpness Counterexample 2: Vanishing Slopes and Intercept Confounding -/

/-- At $\theta = 0$, the conditional event probability equals $1/4$ identically. -/
theorem ziberEventProb_zero_param {p q : ℕ} (x : Fin p → ℝ) (z : Fin q → ℝ) :
    ziberEventProb (0 : ParamSpace p q) x z = 1 / 4 := by
  rw [ziberEventProb_def, probZeroInflation_def, probSusceptible_def, paramBeta_zero,
    paramGamma_zero, zero_dotProduct, zero_dotProduct, Real.sigmoid_zero]; norm_num

/-- Nonzero parameter $(\log 3, 0, \dots, 0; \log 2, 0, \dots, 0)$ matching $\theta_0 = 0$
whenever $x_0 = z_0 = 1$. -/
noncomputable def confoundedInterceptParam (p q : ℕ) : ParamSpace (p + 1) (q + 1) :=
  mkParam (fun i : Fin (p + 1) ↦ if i = 0 then Real.log 3 else 0)
    (fun j : Fin (q + 1) ↦ if j = 0 then Real.log 2 else 0)

/-- Definitional unfolding of `confoundedInterceptParam`. -/
theorem confoundedInterceptParam_def (p q : ℕ) : confoundedInterceptParam p q =
    mkParam (fun i : Fin (p + 1) ↦ if i = 0 then Real.log 3 else 0)
      (fun j : Fin (q + 1) ↦ if j = 0 then Real.log 2 else 0) := by rfl

/-- `confoundedInterceptParam p q` is strictly distinct from `0`. -/
theorem confoundedInterceptParam_ne_zero (p q : ℕ) :
    confoundedInterceptParam p q ≠ 0 := fun h ↦ by
  have h0 := congrFun (congrArg paramBeta h) 0
  rw [confoundedInterceptParam_def, paramBeta_mkParam, paramBeta_zero] at h0
  simp only [↓reduceIte, Pi.zero_apply] at h0
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]

/-- Whenever $x_0 = 1$ and $z_0 = 1$, `confoundedInterceptParam p q` gives probability $1/4$. -/
theorem ziberEventProb_confoundedInterceptParam {p q : ℕ}
    {x : Fin (p + 1) → ℝ} {z : Fin (q + 1) → ℝ} (hx0 : x 0 = 1) (hz0 : z 0 = 1) :
    ziberEventProb (confoundedInterceptParam p q) x z = 1 / 4 := by
  rw [ziberEventProb_def, confoundedInterceptParam_def, probZeroInflation_def,
    probSusceptible_def, paramBeta_mkParam, paramGamma_mkParam,
    show (fun i : Fin (p + 1) ↦ if i = 0 then Real.log 3 else 0) ⬝ᵥ x = Real.log 3 by
      simp [dotProduct, hx0],
    show (fun j : Fin (q + 1) ↦ if j = 0 then Real.log 2 else 0) ⬝ᵥ z = Real.log 2 by
      simp [dotProduct, hz0],
    sigmoid_eq_exp_div, sigmoid_eq_exp_div, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)]
  norm_num

/-- Failure of KL identifiability at $\theta_0 = 0$ when $X_0 = Z_0 = 1$ a.s. -/
theorem not_isKLIdentifiableOn_of_zero_param_intercept {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q : ℕ} {W : Ω → ObsTuple (p + 1) (q + 1)}
    {Θ : Set (ParamSpace (p + 1) (q + 1))} (h0 : (0 : ParamSpace (p + 1) (q + 1)) ∈ Θ)
    (hconf : confoundedInterceptParam p q ∈ Θ) (hW : IsZIBerObservationLaw μ W 0)
    (hint1 : ∀ᵐ ω ∂μ, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1)
    (hint : ∀ θ ∈ Θ, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) :
    ¬ IsKLIdentifiableOn Θ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) 0 := by
  rw [isKLIdentifiableOn_populationLogLik_iff h0 hW hint]; push Not
  refine ⟨confoundedInterceptParam p q, hconf, confoundedInterceptParam_ne_zero p q, ?_⟩
  filter_upwards [hint1] with ω ⟨hx, hz⟩
  rw [ziberEventProb_confoundedInterceptParam hx hz, ziberEventProb_zero_param]

/-- Concrete $p = q = 2$ witness with independent covariates $X_2, Z_2 \in \{-1, 1\}$ and
intercept $X_1 = Z_1 = 1$ where `IsKLIdentifiableOn Set.univ` fails at $\theta_0 = 0$. -/
theorem exists_zero_slope_unidentifiable_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (W : Ω → ObsTuple 2 2),
      IsZIBerObservationLaw μ W 0 ∧ (∀ ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1) ∧
        (∀ θ : ParamSpace 2 2, Integrable (fun ω ↦ obsLogLikKernel (W ω) θ) μ) ∧
        ¬ IsKLIdentifiableOn Set.univ (fun θ ↦ ∫ ω, obsLogLikKernel (W ω) θ ∂μ) 0 := by
  let Cov := Fin 2 × Fin 2
  let xMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.1
  let zMap : Cov → Fin 2 → ℝ := fun c ↦ (![![1, -1], ![1, 1]] : Fin 2 → Fin 2 → ℝ) c.2
  let μ := (ziberFiniteJointPMF (0 : ParamSpace 2 2) xMap zMap).toMeasure
  let W : Cov × Bool → ObsTuple 2 2 := fun ω ↦ (if ω.2 then (1 : ℝ) else 0, xMap ω.1, zMap ω.1)
  have hlaw := ziberFiniteJointPMF_law (0 : ParamSpace 2 2) xMap zMap
  obtain ⟨_, hint⟩ := ziberFiniteJointPMF_bdd_int (0 : ParamSpace 2 2) xMap zMap
    (fun ⟨c1, _⟩ i ↦ by dsimp [xMap]; fin_cases c1 <;> fin_cases i <;> norm_num)
    (fun ⟨_, c2⟩ j ↦ by dsimp [zMap]; fin_cases c2 <;> fin_cases j <;> norm_num)
  have h1 : ∀ ω, (W ω).2.1 0 = 1 ∧ (W ω).2.2 0 = 1 := fun ⟨⟨c1, c2⟩, b⟩ ↦ by
    dsimp [W, xMap, zMap]; constructor <;> [fin_cases c1; fin_cases c2] <;> norm_num
  exact ⟨Cov × Bool, inferInstance, μ, inferInstance, W, hlaw, h1, hint,
    not_isKLIdentifiableOn_of_zero_param_intercept (Set.mem_univ 0) (Set.mem_univ _) hlaw
      (.of_forall h1) (fun θ _ ↦ hint θ)⟩

end Papers.arxiv_2502_16574
