module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_22375.Defs
public import «Papers».arxiv_2509_22375.EntropyAndHarris
public import «Papers».arxiv_2509_22375.VariationalSymmetry
public import PaperLib.Probability.Concentration.SubGamma
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import «Papers».arxiv_2509_22375.BoucheronComparison
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symmetry of Concentration for $(M, a, b)$ Self-Bounding Functions

This module formalizes the cumulant differential inequality, upper and lower tail concentration
bounds (Theorem 3), negative-$\lambda$ counterexample, and non-degenerate product-space witnesses
for $(M, a, b)$ self-bounding functions from Crowley and Esnaola (`arXiv:2509.22375`), building
on the unified optimal tilts and variational symmetry results in
`Papers.«arxiv-2509.22375».VariationalSymmetry`:

1. **Cumulant differential inequality and integration**: derivation of
   $(\lambda - a\,\psi(-M \lambda) / M) G'(\lambda) - G(\lambda)
   \leq (a \mathbb{E}[Z] + b)\,\psi(-M \lambda) / M$
   for all $\lambda \in \mathbb{R}$, integration on $0 \leq \lambda$ with $a M \lambda < 2$ to
   obtain $G(\lambda) \leq (a \mathbb{E}[Z] + b) M \lambda^2 / (2 (1 - a M \lambda / 2))$,
   integration on $\lambda < 0$ in terms of $\int_\lambda^0 \psi(-M s) / (M s^2)\,ds$, the
   unconditional rational negative-$\lambda$ CGF bound
   $G(\lambda) \leq (a \mathbb{E}[Z] + b) M \lambda^2 / (2 (1 + M \lambda / 3))$ for all
   $-3 / M < \lambda \leq 0$, and an explicit counterexample at $\lambda = -10$ showing that the
   positive-$\lambda$ cumulant formula does not extend verbatim to large negative $\lambda$ when
   $a < 1/3$.
2. **Symmetric concentration bounds (Theorem 3)**: packaging the positive-$\lambda$ cumulant
   bound into `ProbabilityTheory.HasSubGammaMGF`, unconditional upper-tail concentration
   $\mathbb{P}(Z - \mathbb{E}[Z] \geq t) \leq \exp(-(1/M) t^2 / (2(a\mathbb{E}[Z] + b) + a t))$
   for all $t > 0$ (including boundary regimes $a = 0$ and $a\mathbb{E}[Z] + b = 0$), unconditional
   sub-gamma lower-tail concentration
   $\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
   \leq \exp(-(1/M) t^2 / (2(a\mathbb{E}[Z] + b) + \frac{2}{3} t))$
   for all $a \geq 0$ and all $t > 0$ (combined in `ImprovedConcentration` with the $a \geq 1/3$
   Gaussian negative-tilt bound to yield Theorem 3(b) verbatim for all $a \geq 1/3$), and concrete
   upper-tail instantiations on `twoBoolSum` and `fun x ↦ twoBoolSum x / 2`.

## Main declarations

* `Papers.«arxiv-2509.22375».cgf_differential_ineq`,
  `Papers.«arxiv-2509.22375».cgf_le_of_isScaledSelfBounding`,
  `Papers.«arxiv-2509.22375».cgf_le_of_isScaledSelfBounding_of_pos`,
  `Papers.«arxiv-2509.22375».cgf_neg_integral_le_of_isScaledSelfBounding`,
  `Papers.«arxiv-2509.22375».cgf_le_zero_div_one_add_third`,
  `Papers.«arxiv-2509.22375».not_cgf_le_of_isScaledSelfBounding_neg`.
* `Papers.«arxiv-2509.22375».hasSubGammaMGF_sub_integral_of_isScaledSelfBounding`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg_subGamma_third`.
* `Papers.«arxiv-2509.22375».measureReal_twoBoolSum_sub_integral_ge_le`,
  `Papers.«arxiv-2509.22375».measureReal_half_twoBoolSum_sub_integral_ge_le`.

## Source correspondence

* `Draft.tex`:
  - Section 2, Theorem 3 (`\label{theorem:M_symmetry}`, lines 121–137):
    `cgf_le_of_isScaledSelfBounding`, `cgf_le_of_isScaledSelfBounding_of_pos`,
    `hasSubGammaMGF_sub_integral_of_isScaledSelfBounding`, `measureReal_sub_integral_ge_le`.
  - Section 4.1, proof of Theorem 3 (lines 316–384): `cgf_differential_ineq`,
    `cgf_neg_integral_le_of_isScaledSelfBounding`, `cgf_le_zero_div_one_add_third`,
    `measureReal_sub_integral_le_neg_subGamma_third`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Cumulant Differential Inequality and Integration -/

section DifferentialInequality

private lemma integrable_finset_sum_fun {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset κ) {g : κ → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun x ↦ ∑ i ∈ s, g i x) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact h1.add h2

private lemma integral_finset_sum_fun {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset κ) {g : κ → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ x, (∑ i ∈ s, g i x) ∂P = ∑ i ∈ s, ∫ x, g i x ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 := hg i (Finset.mem_insert_self i s)
    have hsum := integrable_finset_sum_fun s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [integral_add h1 hsum, ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma nonempty_pi_of_isProb {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] :
    Nonempty (∀ i, α i) := by
  refine ⟨fun i ↦ ?_⟩
  have hne : Nonempty (α i) := by
    by_contra hemp
    have h1 : (μ i) Set.univ = 1 := measure_univ
    simp [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hemp)] at h1
  exact Classical.choice hne

private lemma coordInf_bdd {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {M a b : ℝ} (hf : IsScaledSelfBounding f M a b) :
    ∃ C', ∀ i x, |coordInf f i x| ≤ C' := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  refine ⟨C + M, fun i x ↦ ?_⟩
  have h0 : 0 ≤ f x - coordInf f i x := hf.sub_coordInf_nonneg x i
  have hM : f x - coordInf f i x ≤ M := hf.sub_coordInf_le x i
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hC x)).1]
  · linarith [(abs_le.mp (hC x)).2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

private lemma integrable_mul_exp_of_scaledSelfBounding {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) (lam : ℝ) :
    Integrable (fun x ↦ f x * Real.exp (lam * f x)) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_pi_of_isProb μ).some)
  refine Integrable.of_bound ((hf_meas.mul (hf_meas.const_mul lam).exp).aestronglyMeasurable)
    (C * Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul (hC x) (Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))
    (Real.exp_nonneg _) hC0

private lemma integral_exp_pos_of_scaledSelfBounding {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) (lam : ℝ) :
    0 < ∫ x, Real.exp (lam * f x) ∂(Measure.pi μ) :=
  integral_exp_pos (hf.integrable_exp_mul_of_measurable hf_meas (Measure.pi μ) lam)

private lemma cgf_sub_integral_eq_sub_mean {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) (lam : ℝ) :
    cgf (fun x ↦ f x - ∫ y, f y ∂(Measure.pi μ)) (Measure.pi μ) lam =
      Real.log (∫ x, Real.exp (lam * f x) ∂(Measure.pi μ)) -
        lam * ∫ y, f y ∂(Measure.pi μ) := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  let E_Z : ℝ := ∫ y, f y ∂P
  have hm_pos : 0 < ∫ x, Real.exp (lam * f x) ∂P :=
    integral_exp_pos_of_scaledSelfBounding μ hf hf_meas lam
  have hmgf : mgf (fun x ↦ f x - E_Z) P lam =
      Real.exp (-lam * E_Z) * ∫ x, Real.exp (lam * f x) ∂P := by
    rw [mgf, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [cgf, hmgf, Real.log_mul (Real.exp_pos _).ne' hm_pos.ne', Real.log_exp]
  ring

private lemma deriv_cgf_sub_integral_eq_div_sub_mean {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) (lam : ℝ) :
    deriv (fun s ↦ cgf (fun x ↦ f x - ∫ y, f y ∂(Measure.pi μ)) (Measure.pi μ) s) lam =
      (∫ x, f x * Real.exp (lam * f x) ∂(Measure.pi μ)) /
        (∫ x, Real.exp (lam * f x) ∂(Measure.pi μ)) -
        ∫ y, f y ∂(Measure.pi μ) := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  let E_Z : ℝ := ∫ y, f y ∂P
  have hm_pos : 0 < ∫ x, Real.exp (lam * f x) ∂P :=
    integral_exp_pos_of_scaledSelfBounding μ hf hf_meas lam
  have hfE_int : Integrable (fun x ↦ f x * Real.exp (lam * f x)) P :=
    integrable_mul_exp_of_scaledSelfBounding μ hf hf_meas lam
  have hE_int : Integrable (fun x ↦ Real.exp (lam * f x)) P :=
    hf.integrable_exp_mul_of_measurable hf_meas P lam
  rw [(hasDerivAt_cgf_sub_integral hf_meas hf.exists_abs_le lam).deriv]
  have hnum : ∫ x, (f x - E_Z) * Real.exp (lam * (f x - E_Z)) ∂P =
      Real.exp (-lam * E_Z) *
        ((∫ x, f x * Real.exp (lam * f x) ∂P) - E_Z * ∫ x, Real.exp (lam * f x) ∂P) := by
    have heq : (fun x ↦ (f x - E_Z) * Real.exp (lam * (f x - E_Z))) =
        fun x ↦ Real.exp (-lam * E_Z) *
          (f x * Real.exp (lam * f x) - E_Z * Real.exp (lam * f x)) := by
      ext x
      have hexp : Real.exp (lam * (f x - E_Z)) =
          Real.exp (-lam * E_Z) * Real.exp (lam * f x) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [heq, MeasureTheory.integral_const_mul, integral_sub hfE_int (hE_int.const_mul E_Z),
      MeasureTheory.integral_const_mul]
  have hden : mgf (fun x ↦ f x - E_Z) P lam =
      Real.exp (-lam * E_Z) * ∫ x, Real.exp (lam * f x) ∂P := by
    rw [mgf, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne', sub_div,
    mul_div_cancel_right₀ _ hm_pos.ne']

private lemma a_mul_integral_add_b_nonneg {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) :
    0 ≤ a * ∫ y, f y ∂(Measure.pi μ) + b := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  have hf_int : Integrable f P := hf.integrable_of_measurable hf_meas P
  have hpt : ∀ x, (0 : ℝ) ≤ a * f x + b := fun x ↦ by
    have hsum_nn : 0 ≤ ∑ i : ι, (f x - coordInf f i x) :=
      Finset.sum_nonneg fun i _ ↦ hf.sub_coordInf_nonneg x i
    exact hsum_nn.trans (hf.sum_sub_coordInf_le x)
  have hint : ∫ _, (0 : ℝ) ∂P ≤ ∫ x, (a * f x + b) ∂P :=
    integral_mono (integrable_const 0) ((hf_int.const_mul a).add (integrable_const b)) hpt
  rw [integral_zero, integral_add (hf_int.const_mul a) (integrable_const b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    at hint
  exact hint

/-- **CGF differential inequality (`\label{eq:differential_ineq}`)**: for every measurable
$(M, a, b)$ self-bounding function $f$ with measurable coordinate infima and every
$\lambda \in \mathbb{R}$, the centered cumulant-generating function
$G(\lambda) = \log \mathbb{E}[e^{\lambda (f(X) - \mathbb{E}[f(X)])}]$ satisfies
$$(\lambda - a\,\psi(-M \lambda)/M) G'(\lambda) - G(\lambda)
  \leq (a\,\mathbb{E}[f(X)] + b)\,\psi(-M \lambda)/M.$$ -/
theorem cgf_differential_ineq {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (lam : ℝ) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
    (lam - a * (psi (-M * lam) / M)) * deriv G lam - G lam ≤
      (a * E_Z + b) * (psi (-M * lam) / M) := by
  intro P E_Z G
  have hM : 0 < M := hf.nonneg_params.1
  have hm_pos : 0 < ∫ x, Real.exp (lam * f x) ∂P :=
    integral_exp_pos_of_scaledSelfBounding μ hf hf_meas lam
  have hfE_int : Integrable (fun x ↦ f x * Real.exp (lam * f x)) P :=
    integrable_mul_exp_of_scaledSelfBounding μ hf hf_meas lam
  have hE_int : Integrable (fun x ↦ Real.exp (lam * f x)) P :=
    hf.integrable_exp_mul_of_measurable hf_meas P lam
  have hmls := modified_log_sobolev_pi μ hf_meas hf.exists_abs_le hg_meas
    (coordInf_update_self f) (coordInf_bdd hf) lam
  have hpsi_eq : psi (-lam * M) = psi (-M * lam) := by ring_nf
  have hrhs_bound :
      (∑ i : ι, ∫ x, Real.exp (lam * f x) * psi (-lam * (f x - coordInf f i x)) ∂P) ≤
        (psi (-M * lam) / M) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P := by
    have hstep1 :
        (∑ i : ι, ∫ x, Real.exp (lam * f x) * psi (-lam * (f x - coordInf f i x)) ∂P) ≤
          ∑ i : ι, ∫ x, Real.exp (lam * f x) *
            ((f x - coordInf f i x) * (psi (-M * lam) / M)) ∂P := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hint1 : Integrable
          (fun x ↦ Real.exp (lam * f x) * psi (-lam * (f x - coordInf f i x))) P := by
        obtain ⟨C, hC⟩ := hf.exists_abs_le
        obtain ⟨C', hC'⟩ := coordInf_bdd hf
        have hmeas_i : Measurable
            (fun x ↦ Real.exp (lam * f x) * psi (-lam * (f x - coordInf f i x))) := by
          have hd : Measurable (fun x ↦ -lam * (f x - coordInf f i x)) :=
            (hf_meas.sub (hg_meas i)).const_mul (-lam)
          have hpsi_m : Measurable (fun x ↦ psi (-lam * (f x - coordInf f i x))) := by
            simp_rw [psi_apply]
            exact (hd.exp.sub hd).sub measurable_const
          exact (hf_meas.const_mul lam).exp.mul hpsi_m
        refine Integrable.of_bound hmeas_i.aestronglyMeasurable
          (Real.exp (|lam| * C) * (Real.exp (|lam| * (C + C')) + |lam| * (C + C') + 1))
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (psi_nonneg _))]
        have hE_le : Real.exp (lam * f x) ≤ Real.exp (|lam| * C) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam)))
        have harg : |-lam * (f x - coordInf f i x)| ≤ |lam| * (C + C') := by
          rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hC x) (hC' i x))) (abs_nonneg lam)
        have hpsi_le : psi (-lam * (f x - coordInf f i x)) ≤
            Real.exp (|lam| * (C + C')) + |lam| * (C + C') + 1 := by
          rw [psi_apply]
          have e1 : Real.exp (-lam * (f x - coordInf f i x)) ≤ Real.exp (|lam| * (C + C')) :=
            Real.exp_le_exp.mpr ((le_abs_self _).trans harg)
          have e2 : -(-lam * (f x - coordInf f i x)) ≤ |lam| * (C + C') := (neg_le_abs _).trans harg
          linarith
        exact mul_le_mul hE_le hpsi_le (psi_nonneg _) (Real.exp_nonneg _)
      have hint2 : Integrable
          (fun x ↦ Real.exp (lam * f x) * ((f x - coordInf f i x) * (psi (-M * lam) / M))) P := by
        obtain ⟨C, hC⟩ := hf.exists_abs_le
        obtain ⟨C', hC'⟩ := coordInf_bdd hf
        have hmeas_i : Measurable
            (fun x ↦ Real.exp (lam * f x) *
              ((f x - coordInf f i x) * (psi (-M * lam) / M))) :=
          (hf_meas.const_mul lam).exp.mul
            ((hf_meas.sub (hg_meas i)).mul measurable_const)
        refine Integrable.of_bound hmeas_i.aestronglyMeasurable
          (Real.exp (|lam| * C) * ((C + C') * (psi (-M * lam) / M)))
          (ae_of_all _ fun x ↦ ?_)
        have hnn : 0 ≤ Real.exp (lam * f x) *
            ((f x - coordInf f i x) * (psi (-M * lam) / M)) :=
          mul_nonneg (Real.exp_nonneg _)
            (mul_nonneg (hf.sub_coordInf_nonneg x i) (div_nonneg (psi_nonneg _) hM.le))
        rw [Real.norm_of_nonneg hnn]
        have hE_le : Real.exp (lam * f x) ≤ Real.exp (|lam| * C) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam)))
        have hd_le : f x - coordInf f i x ≤ C + C' := by
          linarith [(abs_le.mp (hC x)).2, (abs_le.mp (hC' i x)).1]
        exact mul_le_mul hE_le
          (mul_le_mul_of_nonneg_right hd_le (div_nonneg (psi_nonneg _) hM.le))
          (mul_nonneg (hf.sub_coordInf_nonneg x i) (div_nonneg (psi_nonneg _) hM.le))
          (Real.exp_nonneg _)
      refine integral_mono hint1 hint2 fun x ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
      rw [← hpsi_eq]
      exact psi_neg_mul_le hM (hf.sub_coordInf_nonneg x i) (hf.sub_coordInf_le x i) lam
    have hsum_int :
        (∑ i : ι, ∫ x, Real.exp (lam * f x) *
            ((f x - coordInf f i x) * (psi (-M * lam) / M)) ∂P) =
          (psi (-M * lam) / M) *
            ∫ x, Real.exp (lam * f x) * ∑ i : ι, (f x - coordInf f i x) ∂P := by
      have hint_term : ∀ i : ι, Integrable
          (fun x ↦ Real.exp (lam * f x) * ((f x - coordInf f i x) * (psi (-M * lam) / M))) P := by
        intro i
        have heq : (fun x ↦ Real.exp (lam * f x) *
            ((f x - coordInf f i x) * (psi (-M * lam) / M))) =
            fun x ↦ (psi (-M * lam) / M) *
              (f x * Real.exp (lam * f x) - coordInf f i x * Real.exp (lam * f x)) := by
          ext x; ring
        rw [heq]
        obtain ⟨C', hC'⟩ := coordInf_bdd hf
        have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC' i (nonempty_pi_of_isProb μ).some)
        obtain ⟨C, hC⟩ := hf.exists_abs_le
        have hgE_int : Integrable (fun x ↦ coordInf f i x * Real.exp (lam * f x)) P := by
          refine Integrable.of_bound
            (((hg_meas i).mul (hf_meas.const_mul lam).exp).aestronglyMeasurable)
            (C' * Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul (hC' i x) (Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))
            (Real.exp_nonneg _) hC'0
        exact (hfE_int.sub hgE_int).const_mul _
      rw [← integral_finset_sum_fun Finset.univ fun i _ ↦ hint_term i,
        ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hterm : ∀ i : ι, Real.exp (lam * f x) *
          ((f x - coordInf f i x) * (psi (-M * lam) / M)) =
          (Real.exp (lam * f x) * (psi (-M * lam) / M)) * (f x - coordInf f i x) := fun i ↦ by ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    have hstep2 :
        (psi (-M * lam) / M) *
            ∫ x, Real.exp (lam * f x) * ∑ i : ι, (f x - coordInf f i x) ∂P ≤
          (psi (-M * lam) / M) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (psi_nonneg _) hM.le)
      have hint_lhs : Integrable
          (fun x ↦ Real.exp (lam * f x) * ∑ i : ι, (f x - coordInf f i x)) P := by
        have heq : (fun x ↦ Real.exp (lam * f x) * ∑ i : ι, (f x - coordInf f i x)) =
            fun x ↦ ∑ i : ι, (f x * Real.exp (lam * f x) -
              coordInf f i x * Real.exp (lam * f x)) := by
          ext x
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq]
        refine integrable_finset_sum_fun Finset.univ fun i _ ↦ ?_
        obtain ⟨C', hC'⟩ := coordInf_bdd hf
        have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC' i (nonempty_pi_of_isProb μ).some)
        obtain ⟨C, hC⟩ := hf.exists_abs_le
        have hgE_int : Integrable (fun x ↦ coordInf f i x * Real.exp (lam * f x)) P := by
          refine Integrable.of_bound
            (((hg_meas i).mul (hf_meas.const_mul lam).exp).aestronglyMeasurable)
            (C' * Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul (hC' i x) (Real.exp_le_exp.mpr ((le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))
            (Real.exp_nonneg _) hC'0
        exact hfE_int.sub hgE_int
      have hint_rhs : Integrable (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) P := by
        have heq : (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) =
            fun x ↦ a * (f x * Real.exp (lam * f x)) + b * Real.exp (lam * f x) := by
          ext x; ring
        rw [heq]
        exact (hfE_int.const_mul a).add (hE_int.const_mul b)
      exact integral_mono hint_lhs hint_rhs fun x ↦
        mul_le_mul_of_nonneg_left (hf.sum_sub_coordInf_le x) (Real.exp_nonneg _)
    exact (hstep1.trans_eq hsum_int).trans hstep2
  have hcomb :
      lam * ∫ x, f x * Real.exp (lam * f x) ∂P -
          (∫ x, Real.exp (lam * f x) ∂P) * Real.log (∫ x, Real.exp (lam * f x) ∂P) ≤
        (psi (-M * lam) / M) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P :=
    hmls.trans hrhs_bound
  have hdiv :
      (lam * ∫ x, f x * Real.exp (lam * f x) ∂P -
          (∫ x, Real.exp (lam * f x) ∂P) * Real.log (∫ x, Real.exp (lam * f x) ∂P)) /
        (∫ x, Real.exp (lam * f x) ∂P) ≤
      ((psi (-M * lam) / M) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P) /
        (∫ x, Real.exp (lam * f x) ∂P) :=
    div_le_div_of_nonneg_right hcomb hm_pos.le
  have hlhs_eq :
      (lam * ∫ x, f x * Real.exp (lam * f x) ∂P -
          (∫ x, Real.exp (lam * f x) ∂P) * Real.log (∫ x, Real.exp (lam * f x) ∂P)) /
        (∫ x, Real.exp (lam * f x) ∂P) =
      lam * deriv G lam - G lam := by
    have hd := deriv_cgf_sub_integral_eq_div_sub_mean μ hf hf_meas lam
    have hg := cgf_sub_integral_eq_sub_mean μ hf hf_meas lam
    rw [sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hm_pos.ne']
    have hd' : (∫ x, f x * Real.exp (lam * f x) ∂P) / (∫ x, Real.exp (lam * f x) ∂P) =
        deriv G lam + E_Z := by
      have : deriv G lam = (∫ x, f x * Real.exp (lam * f x) ∂P) /
          (∫ x, Real.exp (lam * f x) ∂P) - E_Z := hd
      linarith
    have hg' : Real.log (∫ x, Real.exp (lam * f x) ∂P) = G lam + lam * E_Z := by
      have : G lam = Real.log (∫ x, Real.exp (lam * f x) ∂P) - lam * E_Z := hg
      linarith
    rw [hd', hg']
    ring
  have hrhs_eq :
      ((psi (-M * lam) / M) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P) /
        (∫ x, Real.exp (lam * f x) ∂P) =
      a * (psi (-M * lam) / M) * deriv G lam + (a * E_Z + b) * (psi (-M * lam) / M) := by
    have heq : (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) =
        fun x ↦ a * (f x * Real.exp (lam * f x)) + b * Real.exp (lam * f x) := by
      ext x; ring
    rw [heq, integral_add (hfE_int.const_mul a) (hE_int.const_mul b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, mul_div_assoc, add_div,
      mul_div_assoc, mul_div_cancel_right₀ _ hm_pos.ne']
    have hd := deriv_cgf_sub_integral_eq_div_sub_mean μ hf hf_meas lam
    have hq : (∫ x, f x * Real.exp (lam * f x) ∂P) / (∫ x, Real.exp (lam * f x) ∂P) =
        deriv G lam + E_Z := by
      have : deriv G lam = (∫ x, f x * Real.exp (lam * f x) ∂P) /
          (∫ x, Real.exp (lam * f x) ∂P) - E_Z := hd
      linarith
    rw [hq]
    ring
  rw [hlhs_eq, hrhs_eq] at hdiv
  linarith

private lemma cgf_sub_integral_zero_and_deriv_zero {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
    G 0 = 0 ∧ deriv G 0 = 0 := by
  intro P E_Z G
  have hG0 : G 0 = 0 := by simp [G]
  have hd0 : deriv G 0 = 0 := by
    rw [(hasDerivAt_cgf_sub_integral hf_meas hf.exists_abs_le 0).deriv]
    have hf_int : Integrable f P := hf.integrable_of_measurable hf_meas P
    simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero', probReal_univ, div_one]
    rw [integral_sub hf_int (integrable_const E_Z), MeasureTheory.integral_const,
      probReal_univ, one_smul]
    exact sub_self E_Z
  exact ⟨hG0, hd0⟩

private lemma tendsto_cgf_div_self_zero {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
    Tendsto (fun s ↦ G s / s) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s ↦ G s / s) (𝓝[<] 0) (𝓝 0) := by
  intro P E_Z G
  have h0 : G 0 = 0 ∧ deriv G 0 = 0 := cgf_sub_integral_zero_and_deriv_zero μ hf hf_meas
  have hderiv0 : HasDerivAt G 0 0 := by
    have hd := hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le 0
    rw [← hd.deriv] at hd
    rwa [h0.2] at hd
  have hslope_eq : (fun s : ℝ ↦ s⁻¹ • (G (0 + s) - G 0)) = fun s ↦ G s / s := by
    ext s
    rw [zero_add, h0.1, sub_zero, smul_eq_mul, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · have ht := hderiv0.tendsto_slope_zero_right
    rwa [hslope_eq] at ht
  · have ht := hderiv0.tendsto_slope_zero_left
    rwa [hslope_eq] at ht

/-- **Symmetric cumulant bound on `0 ≤ lam` with `a * M * lam < 2`
(`\label{eq:cumulant_bound_symmetry}`)**: for any measurable $(M, a, b)$ self-bounding function
$f$ with measurable coordinate infima and any $\lambda \geq 0$ with $a M \lambda < 2$,
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{(a \mathbb{E}[Z] + b) M \lambda^2}{2 (1 - a M \lambda / 2)}.$$ -/
theorem cgf_le_of_isScaledSelfBounding {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_lt : a * M * lam < 2) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤
      ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 - a * M * lam / 2)) := by
  intro P E_Z
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp
  let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
  let v : ℝ := a * E_Z + b
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv : 0 ≤ v := a_mul_integral_add_b_nonneg μ hf hf_meas
  let Φ : ℝ → ℝ := fun s ↦ (1 / s - a * M / 2) * G s - (v * M / 2) * s
  have hΦ_deriv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt Φ
        ((1 / s - a * M / 2) * deriv G s - G s / s ^ 2 - v * M / 2) s := by
    intro s (hs : 0 < s)
    have hG_deriv : HasDerivAt G (deriv G s) s := by
      have hd := hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le s
      rwa [← hd.deriv] at hd
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x - a * M / 2) (-1 / s ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs.ne'
      convert h1.sub (hasDerivAt_const s (a * M / 2)) using 1
      · ext x; simp [one_div]
      · ring
    have hprod := hinv.mul hG_deriv
    convert hprod.sub ((hasDerivAt_id s).const_mul (v * M / 2)) using 1
    · ext x; simp [Φ]
    · ring
  have hΦ_anti : AntitoneOn Φ (Ioi (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun s hs ↦ (hΦ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hΦ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs_pos : 0 < s := interior_subset hs
    rw [(hΦ_deriv s hs_pos).deriv]
    have hdiff := cgf_differential_ineq μ hf hf_meas hg_meas s
    dsimp only at hdiff
    have hpsi_le : psi (-M * s) / M ≤ M * s ^ 2 / 2 := by
      have hq := psi_neg_le_half_sq (mul_nonneg hM.le hs_pos.le)
      rw [div_le_iff₀ hM]
      calc psi (-M * s) = psi (-(M * s)) := by ring_nf
        _ ≤ (M * s) ^ 2 / 2 := hq
        _ = (M * s ^ 2 / 2) * M := by ring
    have hdG_nn : 0 ≤ deriv G s :=
      deriv_cgf_sub_integral_nonneg_of_pos hf_meas hf.exists_abs_le hs_pos
    have h1 : (s - a * (M * s ^ 2 / 2)) * deriv G s ≤
        (s - a * (psi (-M * s) / M)) * deriv G s :=
      mul_le_mul_of_nonneg_right (by nlinarith) hdG_nn
    have h2 : v * (psi (-M * s) / M) ≤ v * (M * s ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left hpsi_le hv
    have h3 : (s - a * M * s ^ 2 / 2) * deriv G s - G s ≤ v * M * s ^ 2 / 2 := by
      linarith
    have h4 : ((s - a * M * s ^ 2 / 2) * deriv G s - G s) / s ^ 2 ≤ (v * M * s ^ 2 / 2) / s ^ 2 :=
      div_le_div_of_nonneg_right h3 (sq_nonneg s)
    have h5 : (1 / s - a * M / 2) * deriv G s - G s / s ^ 2 ≤ v * M / 2 := by
      convert h4 using 1 <;> field_simp [hs_pos.ne']
    linarith
  have hΦ_tendsto : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have h0 : G 0 = 0 ∧ deriv G 0 = 0 := cgf_sub_integral_zero_and_deriv_zero μ hf hf_meas
    have hslope : Tendsto (fun s ↦ G s / s) (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun s ↦ G s / s) (𝓝[<] 0) (𝓝 0) := tendsto_cgf_div_self_zero μ hf hf_meas
    have hG_cont : ContinuousAt G 0 :=
      (hasDerivAt_cgf_sub_integral hf_meas hf.exists_abs_le 0).continuousAt
    have hG_tend : Tendsto G (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hG_cont.tendsto.mono_left nhdsWithin_le_nhds
      rwa [h0.1] at ht
    have hid_tend : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrewrite : Φ = fun s ↦ G s / s - (a * M / 2) * G s - (v * M / 2) * s := by
      ext s; dsimp [Φ]; ring
    rw [hrewrite]
    simpa using (hslope.1.sub (hG_tend.const_mul (a * M / 2))).sub
      (hid_tend.const_mul (v * M / 2))
  have hΦ_le : Φ lam ≤ 0 := by
    have hev : ∀ᶠ s in 𝓝[>] 0, Φ lam ≤ Φ s := by
      filter_upwards [Ioo_mem_nhdsGT hlam_pos] with s hs
      exact hΦ_anti hs.1 hlam_pos hs.2.le
    exact ge_of_tendsto hΦ_tendsto hev
  have hmul : Φ lam * lam ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΦ_le hlam_pos.le
  have hexp : Φ lam * lam = (1 - a * M * lam / 2) * G lam - (v * M * lam ^ 2) / 2 := by
    dsimp [Φ]
    field_simp [hlam_pos.ne']
  rw [hexp] at hmul
  have hden : 0 < 1 - a * M * lam / 2 := by linarith
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Corollary of `cgf_le_of_isScaledSelfBounding` for `0 < a` and `0 ≤ lam < 2 / (a * M)`. -/
theorem cgf_le_of_isScaledSelfBounding_of_pos {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (ha : 0 < a)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_lt : lam < 2 / (a * M)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤
      ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 - a * M * lam / 2)) := by
  have hlam' : a * M * lam < 2 := by
    have hlt := (lt_div_iff₀ (mul_pos ha hf.nonneg_params.1)).mp hlam_lt
    linarith
  exact cgf_le_of_isScaledSelfBounding μ hf hf_meas hg_meas hlam0 hlam'

private lemma psi_le_half_sq_mul_exp {u B : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) :
    psi u ≤ (u ^ 2 / 2) * Real.exp B := by
  let g : ℝ → ℝ := fun x ↦ (x ^ 2 / 2) * Real.exp B - psi x
  have hg_cont : Continuous g := by
    have hg_eq : g = fun x ↦ (x ^ 2 / 2) * Real.exp B - (Real.exp x - x - 1) := by
      ext x
      dsimp [g]
      rw [psi_apply]
    rw [hg_eq]
    fun_prop
  have hg_mono : MonotoneOn g (Icc 0 B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 B) hg_cont.continuousOn
      (fun x _ ↦ ?_) (fun x hx ↦ ?_)
    · have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * Real.exp B) (x * Real.exp B) x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).mul_const (Real.exp B)
      have h2 : HasDerivAt psi (Real.exp x - 1) x := by
        convert ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub
          (hasDerivAt_const x (1 : ℝ)) using 1
        · ext t; simp [psi_apply]
        · ring
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · have hx_mem : x ∈ Icc 0 B := interior_subset hx
      have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * Real.exp B) (x * Real.exp B) x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2).mul_const (Real.exp B)
      have h2 : HasDerivAt psi (Real.exp x - 1) x := by
        convert ((Real.hasDerivAt_exp x).sub (hasDerivAt_id x)).sub
          (hasDerivAt_const x (1 : ℝ)) using 1
        · ext t; simp [psi_apply]
        · ring
      have hd : deriv g x = x * Real.exp B - (Real.exp x - 1) := (h1.sub h2).deriv
      rw [hd, sub_nonneg]
      have hsub : Real.exp x - 1 ≤ x * Real.exp x := by
        have hneg := Real.add_one_le_exp (-x)
        have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos x).le
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        linarith
      exact hsub.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx_mem.2) hx_mem.1)
  have hg0 : g 0 ≤ g u := hg_mono ⟨le_rfl, hu0.trans huB⟩ ⟨hu0, huB⟩ hu0
  simp only [g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    zero_mul, psi_zero, sub_self] at hg0
  linarith

/-- Negative-$\lambda$ integrated differential bound (`\label{eq:lb_diff_ineq}`): for $\lambda < 0$,
$$-\left(\frac{1}{\lambda} - \frac{a M}{2}\right) G(\lambda)
  \leq (a\,\mathbb{E}[Z] + b) \int_{\lambda}^{0} \frac{\psi(-M s)}{M s^2}\,ds.$$ -/
theorem cgf_neg_integral_le_of_isScaledSelfBounding {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {lam : ℝ} (hlam : lam < 0) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s;
    -(1 / lam - a * M / 2) * G lam ≤
      (a * E_Z + b) * (∫ s in lam..0, psi (-M * s) / (M * s ^ 2)) := by
  intro P E_Z G
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg μ hf hf_meas
  let H : ℝ → ℝ := fun s ↦ if s = 0 then 0 else (1 / s - a * M / 2) * G s
  have hH_deriv : ∀ s ∈ Ioo lam 0,
      HasDerivAt H ((1 / s - a * M / 2) * deriv G s - G s / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := hs.2.ne
    have hG_deriv : HasDerivAt G (deriv G s) s := by
      have hd := hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le s
      rwa [← hd.deriv] at hd
    have hinv : HasDerivAt (fun x : ℝ ↦ 1 / x - a * M / 2) (-1 / s ^ 2) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
      convert h1.sub (hasDerivAt_const s (a * M / 2)) using 1
      · ext x; simp [one_div]
      · ring
    have hprod : HasDerivAt (fun x ↦ (1 / x - a * M / 2) * G x)
        ((1 / s - a * M / 2) * deriv G s - G s / s ^ 2) s := by
      convert hinv.mul hG_deriv using 1
      ring
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs0] with x hx
    simp [H, hx]
  have hH_cont : ContinuousOn H (Icc lam 0) := by
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · have h0 : G 0 = 0 ∧ deriv G 0 = 0 := cgf_sub_integral_zero_and_deriv_zero μ hf hf_meas
      have hslope : Tendsto (fun s ↦ G s / s) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun s ↦ G s / s) (𝓝[<] 0) (𝓝 0) := tendsto_cgf_div_self_zero μ hf hf_meas
      have hG_cont : ContinuousAt G 0 :=
        (hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le 0).continuousAt
      have hG_tend : Tendsto G (𝓝[<] 0) (𝓝 0) := by
        have ht : Tendsto G (𝓝[<] 0) (𝓝 (G 0)) := hG_cont.tendsto.mono_left nhdsWithin_le_nhds
        rwa [h0.1] at ht
      have hlim : Tendsto H (𝓝[<] 0) (𝓝 0) := by
        have hev : ∀ᶠ x in 𝓝[<] (0 : ℝ), H x = G x / x - (a * M / 2) * G x := by
          filter_upwards [self_mem_nhdsWithin] with x (hx : x < 0)
          simp [H, hx.ne]
          ring
        rw [tendsto_congr' hev]
        have hzero : (0 : ℝ) - (a * M / 2) * 0 = 0 := by ring
        simpa [hzero] using hslope.2.sub (hG_tend.const_mul (a * M / 2))
      rw [ContinuousWithinAt, show H 0 = 0 by simp [H], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
      refine ⟨δ, hδ, fun x hx_mem hx_dist ↦ ?_⟩
      rcases eq_or_ne x 0 with rfl | hx_ne
      · simpa [H] using hε
      · exact hball (lt_of_le_of_ne hx_mem.2 hx_ne) hx_dist
    · have hcont_at : ContinuousAt (fun x ↦ (1 / x - a * M / 2) * G x) s := by
        have hG_cont : ContinuousAt G s :=
          (hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le s).continuousAt
        exact ((continuousAt_const.div continuousAt_id hs0).sub continuousAt_const).mul hG_cont
      refine (hcont_at.congr ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds hs0] with x hx
      simp [H, hx]
  let q : ℝ → ℝ := fun s ↦ (a * E_Z + b) * (psi (-M * s) / (M * s ^ 2))
  have hH_le : ∀ s ∈ Ioo lam 0,
      ((1 / s - a * M / 2) * deriv G s - G s / s ^ 2) ≤ q s := by
    intro s hs
    have hs_neg : s < 0 := hs.2
    have hdiff := cgf_differential_ineq μ hf hf_meas hg_meas s
    dsimp only at hdiff
    have hpsi_ge : M * s ^ 2 / 2 ≤ psi (-M * s) / M := by
      have hq := half_sq_le_psi_neg (mul_nonpos_of_nonneg_of_nonpos hM.le hs_neg.le)
      have hq' : (M * s) ^ 2 / 2 ≤ psi (-M * s) := by
        convert hq using 2
        ring
      rw [le_div_iff₀ hM]
      calc (M * s ^ 2 / 2) * M = (M * s) ^ 2 / 2 := by ring
        _ ≤ psi (-M * s) := hq'
    have hdG_np : deriv G s ≤ 0 :=
      deriv_cgf_sub_integral_nonpos_of_neg hf_meas hf.exists_abs_le hs_neg
    have h1 : (s - a * (M * s ^ 2 / 2)) * deriv G s ≤
        (s - a * (psi (-M * s) / M)) * deriv G s :=
      mul_le_mul_of_nonpos_right (by nlinarith) hdG_np
    have h2 : (s - a * M * s ^ 2 / 2) * deriv G s - G s ≤ (a * E_Z + b) * (psi (-M * s) / M) := by
      linarith
    have h3 : ((s - a * M * s ^ 2 / 2) * deriv G s - G s) / s ^ 2 ≤
        ((a * E_Z + b) * (psi (-M * s) / M)) / s ^ 2 :=
      div_le_div_of_nonneg_right h2 (sq_nonneg s)
    dsimp only [q]
    convert h3 using 1 <;> field_simp [hs_neg.ne]
  have hq_int : IntervalIntegrable q volume lam 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlam.le]
    have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioc lam 0)) := by
      have hq_eq : q = fun s : ℝ ↦
          (a * E_Z + b) * ((Real.exp (-M * s) - (-M * s) - 1) / (M * s ^ 2)) := by
        ext s; dsimp only [q]; simp only [psi_apply]
      rw [hq_eq]
      exact (Measurable.const_mul
        ((((measurable_const.mul measurable_id).exp.sub
          (measurable_const.mul measurable_id)).sub measurable_const).div
          (measurable_const.mul (measurable_id.pow_const 2))) _).aestronglyMeasurable
    have : Fact (volume (Ioc lam 0) < ⊤) := ⟨measure_Ioc_lt_top⟩
    refine Integrable.of_bound hq_meas
      ((a * E_Z + b) * (M * Real.exp (-M * lam) / 2)) ?_
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    rcases eq_or_ne s 0 with rfl | hs0
    · simp only [q, mul_zero, psi_zero, zero_div, norm_zero]
      positivity
    · have hs_neg : s < 0 := lt_of_le_of_ne hs.2 hs0
      have hq_nn : 0 ≤ q s :=
        mul_nonneg hv (div_nonneg (psi_nonneg _) (mul_nonneg hM.le (sq_nonneg s)))
      rw [Real.norm_of_nonneg hq_nn]
      refine mul_le_mul_of_nonneg_left ?_ hv
      have hu0 : 0 ≤ -M * s := by nlinarith
      have huB : -M * s ≤ -M * lam := by nlinarith [hs.1]
      have hpsi_ub := psi_le_half_sq_mul_exp hu0 huB
      rw [div_le_iff₀ (mul_pos hM (sq_pos_of_ne_zero hs_neg.ne))]
      calc psi (-M * s) ≤ ((-M * s) ^ 2 / 2) * Real.exp (-M * lam) := hpsi_ub
        _ = M * Real.exp (-M * lam) / 2 * (M * s ^ 2) := by ring
  let W : ℝ → ℝ := fun s ↦ H s - ∫ t in lam..s, q t
  have hW_cont : ContinuousOn W (Icc lam 0) := by
    have hq_icc : IntegrableOn q (uIcc lam 0) volume := by
      rw [uIcc_of_le hlam.le]
      exact hq_int.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hprim := intervalIntegral.continuousOn_primitive_interval hq_icc
    rw [uIcc_of_le hlam.le] at hprim
    exact hH_cont.sub hprim
  have hW_deriv : ∀ s ∈ Ioo lam 0,
      HasDerivAt W (((1 / s - a * M / 2) * deriv G s - G s / s ^ 2) - q s) s := by
    have hq_contOn : ContinuousOn q (Ioo lam 0) := by
      intro x hx
      have hq_eq : q = fun z : ℝ ↦
          (a * E_Z + b) * ((Real.exp (-M * z) - (-M * z) - 1) / (M * z ^ 2)) := by
        ext z; dsimp only [q]; simp only [psi_apply]
      rw [hq_eq]
      exact ContinuousAt.continuousWithinAt
        (by fun_prop (disch := exact mul_ne_zero hM.ne' (pow_ne_zero 2 hx.2.ne)))
    intro s hs
    have hq_cont : ContinuousAt q s := hq_contOn.continuousAt (isOpen_Ioo.mem_nhds hs)
    have hq_int_s : IntervalIntegrable q volume lam s := by
      refine hq_int.mono_set ?_
      rw [uIcc_of_le hlam.le, uIcc_of_le hs.1.le]
      exact Icc_subset_Icc_right hs.2.le
    have hprim_deriv := intervalIntegral.integral_hasDerivAt_right hq_int_s
      (hq_contOn.stronglyMeasurableAtFilter isOpen_Ioo s hs) hq_cont
    exact (hH_deriv s hs).sub hprim_deriv
  have hW_anti : AntitoneOn W (Icc lam 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc lam 0) hW_cont
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hW_deriv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hW_deriv s hs).deriv, sub_nonpos]
      exact hH_le s hs
  have hW_le := hW_anti (left_mem_Icc.mpr hlam.le) (right_mem_Icc.mpr hlam.le) hlam.le
  have hH0 : H 0 = 0 := by simp [H]
  have hHlam : H lam = (1 / lam - a * M / 2) * G lam := by simp [H, hlam.ne]
  dsimp only [W] at hW_le
  rw [hH0, hHlam, intervalIntegral.integral_same, sub_zero, zero_sub,
    intervalIntegral.integral_const_mul] at hW_le
  linarith

/-- Unconditional negative-$\lambda$ rational CGF upper bound for all $-3 / M < \lambda \leq 0$:
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{(a \mathbb{E}[Z] + b) M \lambda^2}{2(1 + M \lambda / 3)}.$$ -/
theorem cgf_le_zero_div_one_add_third {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i))
    {lam : ℝ} (hlam0 : -3 / M < lam) (hlam1 : lam ≤ 0) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤
      ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3)) := by
  intro P E_Z
  rcases hlam1.eq_or_lt with rfl | hlam_neg
  · simp
  · have hM : 0 < M := hf.nonneg_params.1
    have ha : 0 ≤ a := hf.nonneg_params.2.1
    have hv : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg μ hf hf_meas
    have hMlam_gt : -3 < M * lam := by
      have h1 := (div_lt_iff₀ hM).mp hlam0
      linarith
    have hden_pos : 0 < 1 + M * lam / 3 := by linarith
    have hint_diff := cgf_neg_integral_le_of_isScaledSelfBounding μ hf hf_meas hg_meas hlam_neg
    dsimp only at hint_diff
    let K : ℝ := M / (2 * (1 + M * lam / 3))
    have hK_nn : 0 ≤ K := by positivity
    have hdom : ∀ s ∈ Icc lam 0, psi (-M * s) / (M * s ^ 2) ≤ K := by
      intro s hs
      rcases eq_or_ne s 0 with rfl | hs0
      · simp only [mul_zero, psi_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div]
        positivity
      · have hs_neg : s < 0 := lt_of_le_of_ne hs.2 hs0
        have hMs_gt : -3 < M * s := by nlinarith [hs.1]
        have hMs_den : 0 < 1 + M * s / 3 := by linarith
        have hpsi : psi (-M * s) ≤ (M * s) ^ 2 / (2 * (1 + M * s / 3)) := by
          have h := psi_neg_le_sq_div_two_mul_one_add_third hMs_gt
          simpa [neg_mul] using h
        have hden_le : 2 * (1 + M * lam / 3) ≤ 2 * (1 + M * s / 3) := by nlinarith [hs.1]
        have hstep1 : psi (-M * s) / (M * s ^ 2) ≤
            ((M * s) ^ 2 / (2 * (1 + M * s / 3))) / (M * s ^ 2) :=
          div_le_div_of_nonneg_right hpsi (by positivity)
        have hstep2 : ((M * s) ^ 2 / (2 * (1 + M * s / 3))) / (M * s ^ 2) =
            M / (2 * (1 + M * s / 3)) := by
          field_simp [hM.ne', hs0]
        have hstep3 : M / (2 * (1 + M * s / 3)) ≤ K :=
          div_le_div_of_nonneg_left hM.le (by positivity) hden_le
        linarith
    have hq_int : IntervalIntegrable (fun s ↦ psi (-M * s) / (M * s ^ 2)) volume lam 0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlam_neg.le]
      have hq_meas : AEStronglyMeasurable
          (fun s : ℝ ↦ psi (-M * s) / (M * s ^ 2)) (volume.restrict (Ioc lam 0)) := by
        have hq_eq : (fun s : ℝ ↦ psi (-M * s) / (M * s ^ 2)) = fun s : ℝ ↦
            (Real.exp (-M * s) - (-M * s) - 1) / (M * s ^ 2) := by
          ext s; simp only [psi_apply]
        rw [hq_eq]
        exact ((((measurable_const.mul measurable_id).exp.sub
          (measurable_const.mul measurable_id)).sub measurable_const).div
          (measurable_const.mul (measurable_id.pow_const 2))).aestronglyMeasurable
      have : Fact (volume (Ioc lam 0) < ⊤) := ⟨measure_Ioc_lt_top⟩
      refine Integrable.of_bound hq_meas K ?_
      refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (div_nonneg (psi_nonneg _) (by positivity))]
      exact hdom s ⟨hs.1.le, hs.2⟩
    have hint_le : (∫ s in lam..0, psi (-M * s) / (M * s ^ 2)) ≤ (0 - lam) * K := by
      calc (∫ s in lam..0, psi (-M * s) / (M * s ^ 2))
          ≤ ∫ _ in lam..0, K :=
            intervalIntegral.integral_mono_on hlam_neg.le hq_int intervalIntegrable_const hdom
        _ = (0 - lam) * K := by simp
    have hG_nn : 0 ≤ cgf (fun x ↦ f x - E_Z) P lam :=
      cgf_sub_integral_nonneg hf_meas hf.exists_abs_le lam
    have hcoeff_ge : 1 / (-lam) ≤ -(1 / lam - a * M / 2) := by
      have haM : 0 ≤ a * M / 2 := by positivity
      have heq : -(1 / lam - a * M / 2) = 1 / (-lam) + a * M / 2 := by
        field_simp [hlam_neg.ne]; ring
      linarith
    have h1 : (1 / (-lam)) * cgf (fun x ↦ f x - E_Z) P lam ≤
        -(1 / lam - a * M / 2) * cgf (fun x ↦ f x - E_Z) P lam :=
      mul_le_mul_of_nonneg_right hcoeff_ge hG_nn
    have h2 : -(1 / lam - a * M / 2) * cgf (fun x ↦ f x - E_Z) P lam ≤
        (a * E_Z + b) * ((0 - lam) * K) :=
      hint_diff.trans (mul_le_mul_of_nonneg_left hint_le hv)
    have h3 : (1 / (-lam)) * cgf (fun x ↦ f x - E_Z) P lam ≤ (a * E_Z + b) * ((0 - lam) * K) :=
      h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h3 (neg_pos.mpr hlam_neg).le
    have h4 : (-lam) * ((1 / (-lam)) * cgf (fun x ↦ f x - E_Z) P lam) =
        cgf (fun x ↦ f x - E_Z) P lam := by
      field_simp [hlam_neg.ne]
    rw [h4] at hmul
    refine hmul.trans_eq ?_
    dsimp only [K]
    field_simp [hden_pos.ne']
    ring

end DifferentialInequality

/-! ### 2. Negative-$\lambda$ Counterexample -/

section Counterexample

private def twoInd (x : Fin 2 → Bool) : ℝ :=
  (if x 0 then 1 else 0) + (if x 1 then 1 else 0)

private lemma coordInf_twoInd_zero (x : Fin 2 → Bool) :
    coordInf twoInd 0 x = if x 1 then 1 else 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun y : Bool ↦ twoInd (Function.update x 0 y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [twoInd]
      split_ifs <;> norm_num
    exact (coordInf_le hbdd false).trans_eq (by simp [twoInd])
  · refine le_ciInf fun y ↦ ?_
    dsimp only [twoInd]
    simp only [Function.update_self, ne_eq, one_ne_zero, not_false_eq_true, Function.update_of_ne]
    cases y <;> cases x 1 <;> norm_num

private lemma coordInf_twoInd_one (x : Fin 2 → Bool) :
    coordInf twoInd 1 x = if x 0 then 1 else 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow (Set.range fun y : Bool ↦ twoInd (Function.update x 1 y)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only [twoInd]
      split_ifs <;> norm_num
    exact (coordInf_le hbdd false).trans_eq (by simp [twoInd])
  · refine le_ciInf fun y ↦ ?_
    dsimp only [twoInd]
    simp only [Function.update_self, ne_eq, zero_ne_one, not_false_eq_true, Function.update_of_ne]
    cases x 0 <;> cases y <;> norm_num

private lemma isScaledSelfBounding_twoInd : IsScaledSelfBounding twoInd 1 1 0 := by
  rw [isScaledSelfBounding_iff twoInd 1 1 0]
  refine ⟨zero_lt_one, zero_le_one, le_rfl, fun x i ↦ ?_, fun x ↦ ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, coordInf_twoInd_zero]
      dsimp only [twoInd]
      cases x 0 <;> cases x 1 <;> norm_num
    · simp only [Fin.mk_one, coordInf_twoInd_one]
      dsimp only [twoInd]
      cases x 0 <;> cases x 1 <;> norm_num
  · rw [Fin.sum_univ_two, coordInf_twoInd_zero, coordInf_twoInd_one]
    dsimp only [twoInd]
    cases x 0 <;> cases x 1 <;> norm_num

private lemma fairCoinBool_singleton' (b : Bool) :
    Measure.fairCoinBool {b} = (2⁻¹ : ℝ≥0∞) := by
  rw [Measure.fairCoinBool_apply]
  cases b <;> simp

private lemma fairCoinBool_pi_finTwo_singleton' (x : Fin 2 → Bool) :
    (Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) {x} = (4⁻¹ : ℝ≥0∞) := by
  have hset : ({x} : Set (Fin 2 → Bool)) = Set.univ.pi fun i ↦ {x i} := by
    ext y
    simp [funext_iff]
  rw [hset, Measure.pi_pi]
  simp_rw [fairCoinBool_singleton']
  rw [Fin.prod_univ_two, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma integral_twoInd_fairCoin_eq_one :
    ∫ x, twoInd x ∂(Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool) = 1 := by
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
  rw [integral_fintype Integrable.of_finite]
  have hsum : (∑ x : Fin 2 → Bool, P.real {x} • twoInd x) =
      (1 / 4 : ℝ) * ∑ x : Fin 2 → Bool, twoInd x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, fairCoinBool_pi_finTwo_singleton', smul_eq_mul]
    norm_num
  rw [hsum]
  have hfin : (∑ x : Fin 2 → Bool, twoInd x) =
      ∑ b₀ : Bool, ∑ b₁ : Bool, twoInd ![b₀, b₁] := by
    rw [← Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv.symm)
      (fun p : Bool × Bool ↦ twoInd (MeasurableEquiv.finTwoArrow.symm p))
      twoInd (fun _ ↦ rfl), Fintype.sum_prod_type]
    rfl
  rw [hfin]
  simp only [twoInd, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_bool]
  norm_num

/-- **Counterexample to extending `\label{eq:cumulant_bound_symmetry}` to $\lambda < 0$**: for the
two-bit sum on `Fin 2 → Bool` (`M = 1, a = 1, b = 0`) under the fair product Bernoulli measure
($\mathbb{E}[Z] = 1$) at $\lambda = -10 < 2 / (a M)$,
$$\log \mathbb{E}[e^{-10 (Z - 1)}] > 10 - \frac{5}{3} = \frac{25}{3}
  = \frac{(a \mathbb{E}[Z] + b) M (-10)^2}{2 (1 - a M (-10) / 2)}.$$ -/
theorem not_cgf_le_of_isScaledSelfBounding_neg :
    ¬ (∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
      [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
      {f : (∀ i, α i) → ℝ} {M a b : ℝ},
      IsScaledSelfBounding f M a b → Measurable f → (∀ i, Measurable (coordInf f i)) →
      ∀ lam : ℝ, lam < 2 / (a * M) →
        let P : Measure (∀ i, α i) := Measure.pi μ
        let E_Z : ℝ := ∫ y, f y ∂P
        cgf (fun x ↦ f x - E_Z) P lam ≤
          ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 - a * M * lam / 2))) := by
  intro hall
  let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
  have hbound := hall (fun _ : Fin 2 ↦ Measure.fairCoinBool)
    isScaledSelfBounding_twoInd Measurable.of_discrete
    (fun _ ↦ Measurable.of_discrete) (-10) (by norm_num)
  dsimp only at hbound
  rw [integral_twoInd_fairCoin_eq_one] at hbound
  have hmgf_eq : mgf (fun x ↦ twoInd x - 1) P (-10) =
      (1 / 4 : ℝ) * Real.exp 10 + 1 / 2 + (1 / 4 : ℝ) * Real.exp (-10) := by
    rw [mgf, integral_fintype Integrable.of_finite]
    have hsum : (∑ x : Fin 2 → Bool, P.real {x} • Real.exp (-10 * (twoInd x - 1))) =
        (1 / 4 : ℝ) * ∑ x : Fin 2 → Bool, Real.exp (-10 * (twoInd x - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [measureReal_def, fairCoinBool_pi_finTwo_singleton', smul_eq_mul]
      norm_num
    rw [hsum]
    have hfin : (∑ x : Fin 2 → Bool, Real.exp (-10 * (twoInd x - 1))) =
        ∑ b₀ : Bool, ∑ b₁ : Bool, Real.exp (-10 * (twoInd ![b₀, b₁] - 1)) := by
      rw [← Fintype.sum_equiv (MeasurableEquiv.finTwoArrow.toEquiv.symm)
        (fun p : Bool × Bool ↦
          Real.exp (-10 * (twoInd (MeasurableEquiv.finTwoArrow.symm p) - 1)))
        (fun x ↦ Real.exp (-10 * (twoInd x - 1))) (fun _ ↦ rfl), Fintype.sum_prod_type]
      rfl
    rw [hfin]
    simp only [twoInd, Matrix.cons_val_zero, Matrix.cons_val_one, Fintype.sum_bool]
    norm_num
    ring
  have hmgf_gt : (1 / 4 : ℝ) * Real.exp 10 < mgf (fun x ↦ twoInd x - 1) P (-10) := by
    rw [hmgf_eq]
    have hexp_pos : 0 < (1 / 4 : ℝ) * Real.exp (-10) := by positivity
    linarith
  have hcgf_gt : 10 - Real.log 4 < cgf (fun x ↦ twoInd x - 1) P (-10) := by
    rw [cgf]
    have hlog_lt := Real.log_lt_log (by positivity : 0 < (1 / 4 : ℝ) * Real.exp 10) hmgf_gt
    rw [show (1 / 4 : ℝ) * Real.exp 10 = (4 : ℝ)⁻¹ * Real.exp 10 by norm_num,
      Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp] at hlog_lt
    linarith
  have hlog4_lt : Real.log 4 < 5 / 3 := by
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg zero_le_one 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one, Nat.cast_mul, one_pow, div_one] at hs
      linarith
    have hpow : (4 : ℝ) ^ 3 < Real.exp 5 := by
      have h1 : (4 : ℝ) ^ 3 < (8 / 3 : ℝ) ^ 5 := by norm_num
      have h2 : (8 / 3 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 :=
        pow_le_pow_left₀ (by positivity) hexp1 5
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hlog := Real.log_lt_log (by positivity : 0 < (4 : ℝ) ^ 3) hpow
    rw [Real.log_pow, Real.log_exp] at hlog
    norm_num at hlog
    linarith
  have hrhs : ((1 * (1 : ℝ) + 0) * 1 * (-10) ^ 2) / (2 * (1 - 1 * 1 * (-10) / 2)) = 25 / 3 := by
    norm_num
  linarith

end Counterexample

/-! ### 3. Symmetric Concentration Bounds (Theorem 3) -/

section SymmetricConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Right-tail sub-Gamma MGF property of $f(X) - \mathbb{E}[f(X)]$ with variance factor
$v = (a \mathbb{E}[f(X)] + b) M$ and scale parameter $c = a M / 2$. -/
theorem hasSubGammaMGF_sub_integral_of_isScaledSelfBounding
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    HasSubGammaMGF (fun x ↦ f x - E_Z)
      (Real.toNNReal ((a * E_Z + b) * M)) (Real.toNNReal (a * M / 2)) P := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv0 : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg μ hf hf_meas
  have hvm : 0 ≤ (a * E_Z + b) * M := mul_nonneg hv0 hM.le
  have hcm : 0 ≤ a * M / 2 := by positivity
  have hv_coe : ((Real.toNNReal ((a * E_Z + b) * M) : ℝ≥0) : ℝ) = (a * E_Z + b) * M :=
    Real.coe_toNNReal _ hvm
  have hc_coe : ((Real.toNNReal (a * M / 2) : ℝ≥0) : ℝ) = a * M / 2 :=
    Real.coe_toNNReal _ hcm
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t _ _ ↦ ?_, fun t ht hct ↦ ?_⟩
  · have heq : (fun x ↦ Real.exp (t * (f x - E_Z))) =
        fun x ↦ Real.exp (-t * E_Z) * Real.exp (t * f x) := by
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact (hf.integrable_exp_mul_of_measurable hf_meas P t).const_mul _
  · rw [hc_coe] at hct ⊢
    rw [hv_coe]
    have hlam_lt : a * M * t < 2 := by linarith
    have hcgf := cgf_le_of_isScaledSelfBounding μ hf hf_meas hg_meas ht hlam_lt
    dsimp only at hcgf
    have hint_t : Integrable (fun x ↦ Real.exp (t * (f x - E_Z))) P := by
      have heq : (fun x ↦ Real.exp (t * (f x - E_Z))) =
          fun x ↦ Real.exp (-t * E_Z) * Real.exp (t * f x) := by
        ext x
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact (hf.integrable_exp_mul_of_measurable hf_meas P t).const_mul _
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P t := mgf_pos hint_t
    rw [cgf] at hcgf
    calc mgf (fun x ↦ f x - E_Z) P t
        = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P t)) := (Real.exp_log hmgf_pos).symm
      _ ≤ Real.exp (((a * E_Z + b) * M * t ^ 2) / (2 * (1 - a * M * t / 2))) :=
          Real.exp_le_exp.mpr hcgf
      _ = Real.exp (((a * E_Z + b) * M) * t ^ 2 / (2 * (1 - (a * M / 2) * t))) := by
          congr 1
          ring

/-- **Theorem 3(a) (upper-tail concentration)**: for every measurable $(M, a, b)$ self-bounding
function $f$ with measurable coordinate infima and every $t > 0$ (including boundary regimes
$a = 0$ and $a \mathbb{E}[Z] + b = 0$),
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + a t}\right).$$ -/
theorem measureReal_sub_integral_ge_le
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + a * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv0 : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg μ hf hf_meas
  have hsg := hasSubGammaMGF_sub_integral_of_isScaledSelfBounding μ hf hf_meas hg_meas
  dsimp only at hsg
  have htail := hsg.measureReal_ge_le ht.le
  rw [Real.coe_toNNReal _ (mul_nonneg hv0 hM.le), Real.coe_toNNReal _ (by positivity)] at htail
  refine htail.trans_eq ?_
  congr 1
  field_simp [hM.ne']

/-- **Unconditional sub-Gamma lower-tail concentration for all $(M, a, b)$ self-bounding
functions and all $t > 0$**:
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + \frac{2}{3} t}\right).$$ -/
theorem measureReal_sub_integral_le_neg_subGamma_third
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + (2 / 3) * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have hv : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg μ hf hf_meas
  rcases hv.eq_or_lt with hv0 | hv_pos
  · let s : ℝ := 5 / (2 * M)
    have hs : 0 < s := by positivity
    let lam : ℝ := -s
    have hlam_neg : lam < 0 := neg_lt_zero.mpr hs
    have hlam0 : -3 / M < lam := by
      rw [div_lt_iff₀ hM]
      dsimp only [lam, s]
      have hmul : -(5 / (2 * M)) * M = -5 / 2 := by field_simp [hM.ne']
      linarith
    have hcgf := cgf_le_zero_div_one_add_third μ hf hf_meas hg_meas hlam0 hlam_neg.le
    dsimp only at hcgf
    rw [← hv0, zero_mul, zero_mul, zero_div] at hcgf
    let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (s * (E_Z - f x))
    have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
    have hg_int : Integrable g P := by
      have heq : g = fun x ↦ Real.exp (s * E_Z) * Real.exp (lam * f x) := by
        ext x; dsimp only [g, lam]; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hf.integrable_exp_mul_of_measurable hf_meas P lam).const_mul _
    have hsub : {x | f x - E_Z ≤ -t} ⊆ {x | Real.exp (s * t) ≤ g x} := by
      intro x (hx : f x - E_Z ≤ -t)
      dsimp only [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (s * t))
    have hint_eq : ∫ x, g x ∂P = mgf (fun x ↦ f x - E_Z) P lam := by
      rw [mgf]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [g, lam]
      congr 1
      ring
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := by
      rw [← hint_eq]; exact integral_exp_pos hg_int
    rw [cgf] at hcgf
    have hint_le : ∫ x, g x ∂P ≤ 1 := by
      rw [hint_eq]
      calc mgf (fun x ↦ f x - E_Z) P lam
          = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hcgf
        _ = 1 := Real.exp_zero
    have hmeas_le : P.real {x | f x - E_Z ≤ -t} ≤ Real.exp (-(s * t)) := by
      have h1 : Real.exp (s * t) * P.real {x | f x - E_Z ≤ -t} ≤ 1 :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
          (hmarkov.trans hint_le)
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(s * t)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hmul
      exact hmul
    refine hmeas_le.trans (Real.exp_le_exp.mpr ?_)
    rw [← hv0]
    dsimp only [s]
    have h1 : -(5 / (2 * M) * t) = -5 * (t / (2 * M)) := by ring
    have h2 : -(1 / M) * (t ^ 2 / (2 * 0 + 2 / 3 * t)) = -3 * (t / (2 * M)) := by
      field_simp [hM.ne', ht.ne']; ring
    rw [h1, h2]
    have hpos : 0 < t / (2 * M) := by positivity
    linarith
  · let v : ℝ := a * E_Z + b
    have hv_pos' : 0 < v := hv_pos
    have hden_pos : 0 < v + t / 3 := by linarith
    let s : ℝ := t / (M * (v + t / 3))
    have hs : 0 < s := div_pos ht (mul_pos hM hden_pos)
    let lam : ℝ := -s
    have hlam_neg : lam < 0 := neg_lt_zero.mpr hs
    have hMs_lt : M * s < 3 := by
      have h1 : M * s = t / (v + t / 3) := by
        dsimp only [s]; field_simp [hM.ne', hden_pos.ne']
      rw [h1, div_lt_iff₀ hden_pos]
      linarith
    have hlam0 : -3 / M < lam := by
      rw [div_lt_iff₀ hM]
      dsimp only [lam]
      linarith
    have hcgf := cgf_le_zero_div_one_add_third μ hf hf_meas hg_meas hlam0 hlam_neg.le
    dsimp only at hcgf
    let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (s * (E_Z - f x))
    have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
    have hg_int : Integrable g P := by
      have heq : g = fun x ↦ Real.exp (s * E_Z) * Real.exp (lam * f x) := by
        ext x
        dsimp only [g, lam]
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact (hf.integrable_exp_mul_of_measurable hf_meas P lam).const_mul _
    have hsub : {x | f x - E_Z ≤ -t} ⊆ {x | Real.exp (s * t) ≤ g x} := by
      intro x (hx : f x - E_Z ≤ -t)
      dsimp only [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (s * t))
    have hint_eq : ∫ x, g x ∂P = mgf (fun x ↦ f x - E_Z) P lam := by
      rw [mgf]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [g, lam]
      congr 1
      ring
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := by
      rw [← hint_eq]
      exact integral_exp_pos hg_int
    rw [cgf] at hcgf
    have hint_le : ∫ x, g x ∂P ≤
        Real.exp (((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3))) := by
      rw [hint_eq]
      calc mgf (fun x ↦ f x - E_Z) P lam
          = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
        _ ≤ Real.exp (((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3))) :=
            Real.exp_le_exp.mpr hcgf
    have hmeas_le : P.real {x | f x - E_Z ≤ -t} ≤
        Real.exp (-(s * t) + ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3))) := by
      have h1 : Real.exp (s * t) * P.real {x | f x - E_Z ≤ -t} ≤
          Real.exp (((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3))) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
          (hmarkov.trans hint_le)
      have h2 : P.real {x | f x - E_Z ≤ -t} ≤
          Real.exp (-(s * t)) *
            Real.exp (((a * E_Z + b) * M * lam ^ 2) / (2 * (1 + M * lam / 3))) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(s * t)))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      rwa [← Real.exp_add] at h2
    refine hmeas_le.trans_eq ?_
    congr 1
    have h1_sub : 1 + M * lam / 3 = v / (v + t / 3) := by
      dsimp only [lam, s]
      field_simp [hM.ne', hden_pos.ne']
      ring
    change -(s * t) + v * M * lam ^ 2 / (2 * (1 + M * lam / 3)) =
      -(1 / M) * (t ^ 2 / (2 * v + 2 / 3 * t))
    rw [h1_sub]
    dsimp only [lam, s]
    field_simp [hM.ne', hden_pos.ne', hv_pos'.ne']
    ring

end SymmetricConcentration

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete instantiation of Theorem 3(a) on `twoBoolSum` (`M = 3 / 2, a = 1, b = 0`) under the
fair Bernoulli product measure on `Fin 2 → Bool`. -/
theorem measureReal_twoBoolSum_sub_integral_ge_le {t : ℝ} (ht : 0 < t) :
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
    let E_Z : ℝ := ∫ y, twoBoolSum y ∂P
    P.real {x | t ≤ twoBoolSum x - E_Z} ≤
      Real.exp (-(2 / 3 : ℝ) * (t ^ 2 / (2 * E_Z + t))) := by
  have h := measureReal_sub_integral_ge_le (fun _ : Fin 2 ↦ Measure.fairCoinBool)
    isScaledSelfBounding_twoBoolSum Measurable.of_discrete
    (fun _ ↦ Measurable.of_discrete) ht
  refine h.trans_eq ?_
  congr 1
  ring

/-- Concrete instantiation of Theorem 3(a) on `fun x ↦ twoBoolSum x / 2`
(`M = 1 / 2, a = 1, b = 0`) under the fair Bernoulli product measure on `Fin 2 → Bool`. -/
theorem measureReal_half_twoBoolSum_sub_integral_ge_le {t : ℝ} (ht : 0 < t) :
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
    let E_Z : ℝ := ∫ y, twoBoolSum y / 2 ∂P
    P.real {x | t ≤ twoBoolSum x / 2 - E_Z} ≤
      Real.exp (-2 * (t ^ 2 / (2 * E_Z + t))) := by
  have h := measureReal_sub_integral_ge_le (fun _ : Fin 2 ↦ Measure.fairCoinBool)
    isScaledSelfBounding_half_twoBoolSum Measurable.of_discrete
    (fun _ ↦ Measurable.of_discrete) ht
  refine h.trans_eq ?_
  congr 1
  ring

end Witnesses

end Papers.arxiv_2509_22375
