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

public import «Papers».arxiv_2509_22375.BoucheronComparison
public import «Papers».arxiv_2509_22375.Defs
public import «Papers».arxiv_2509_22375.EntropyAndHarris
public import «Papers».arxiv_2509_22375.ImprovedParameters
public import «Papers».arxiv_2509_22375.SymmetryConcentration
public import «Papers».arxiv_2509_22375.VariationalSymmetry
public import PaperLib.Probability.Concentration.SubGamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Improved Concentration Bounds for $(M, a, b)$ Self-Bounding Functions

This module formalizes Theorem 4 (`\label{theorem:M_improved}`) and the sharpened upper-tail
bounds of Remark 2 (`\label{remark:t_delta}`) and Remark 6 (`\label{remark:improvement_upper_tail}`)
from Sections 3 and 4.2–4.4 of Crowley and Esnaola (`arXiv:2509.22375`):

1. **Right- and left-interval Boucheron differential comparisons**: specialized one-sided versions
   of Lemma 3 on $[0, R)$ and $(L, 0]$ comparing the centered CGF $G(\lambda)$ against the
   parametric sub-Gamma family $(a \mathbb{E}[Z] + b)\,G_\gamma(\lambda)$.
2. **Improved upper-tail cumulant and tail bounds (Theorem 4(a))**:
   $$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
     \leq \frac{(a \mathbb{E}[Z] + b) M \lambda^2}{2(1 - \delta(a, M)_+ M \lambda / 2)}
     \quad (0 \leq \lambda,\ \delta(a, M)_+ M \lambda < 2)$$
   and
   $$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
     \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + \delta(a, M)_+ t}\right)
     \quad (t > 0).$$
3. **Symmetric and improved lower-tail concentration (Theorems 3(b) and 4(b))**: unconditional
   Gaussian-type bound
   $$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
     \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b)}\right)
     \quad (a \geq 1/3,\ 0 < t \leq \mathbb{E}[Z])$$
   and unconditional unified Theorem 3(b) and Theorem 4(b) bounds across all $a \geq 0$ matching
   $a t$ and $\delta(a, M)_- t = 0$ verbatim for all $a \geq 1/3$.
4. **Sharpened upper-tail bounds for $0 < M < 1/2$ (Remark 2) and numerical intervals (Remark 6)**:
   replacement of $\delta(a, M)_+$ by $a - 1/3$ for $0 < t \leq \mathrm{tDeltaUpper}$ and for
   numerical solution intervals $(0, \tilde{\lambda})$.

## Main declarations

* `Papers.«arxiv-2509.22375».cgf_le_deltaPlus`,
  `Papers.«arxiv-2509.22375».hasSubGammaMGF_sub_integral_deltaPlus`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le_deltaPlus`: improved upper-tail CGF
  bound, sub-Gamma MGF property, and Theorem 4(a) tail bound.
* `Papers.«arxiv-2509.22375».cgf_le_zero_of_third_le`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg_of_third_le`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg_deltaMinus_of_third_le`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_le_neg_deltaMinus`: improved lower-tail CGF
  bound for $a \geq 1/3$ and unconditional Theorem 3(b) and Theorem 4(b) tail bounds.
* `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le_of_le_tDeltaUpper`,
  `Papers.«arxiv-2509.22375».measureReal_sub_integral_ge_le_of_numerical`: Remark 2 and Remark 6
  sharpened upper-tail concentration bounds.
* `Papers.«arxiv-2509.22375».measureReal_twoBoolSum_sub_integral_le_neg`: concrete Theorem 3(b)
  witness on `Fin 2 → Bool`.

## Source correspondence

* `Draft.tex`:
  - Section 2, Theorem 3(b) (`\label{theorem:M_symmetry}`, lines 132–137):
    `measureReal_sub_integral_le_neg_of_third_le`, `measureReal_sub_integral_le_neg`.
  - Section 3, Theorem 4 (`\label{theorem:M_improved}`, lines 148–172):
    `cgf_le_deltaPlus`, `measureReal_sub_integral_ge_le_deltaPlus`,
    `measureReal_sub_integral_le_neg_deltaMinus_of_third_le`,
    `measureReal_sub_integral_le_neg_deltaMinus`.
  - Section 3, Remark 2 (`\label{remark:t_delta}`, lines 174–180) and Section 4.4 (lines 579–581):
    `measureReal_sub_integral_ge_le_of_le_tDeltaUpper`.
  - Section 4.4, Remark 6 (`\label{remark:improvement_upper_tail}`, lines 583–601):
    `measureReal_sub_integral_ge_le_of_numerical`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Smoothness, Positivity, and One-Sided Boucheron Comparison for Centered CGFs -/

section OneSidedComparison

private lemma nonempty_of_isProb' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra hne
  have h1 : P Set.univ = 1 := measure_univ
  simp [Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)] at h1

private lemma a_mul_integral_add_b_nonneg' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f) :
    0 ≤ a * ∫ y, f y ∂(Measure.pi μ) + b := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  have hf_int : Integrable f P := hf.integrable_of_measurable hf_meas P
  have hpt : ∀ x, (0 : ℝ) ≤ a * f x + b := fun x ↦
    (Finset.sum_nonneg fun i _ ↦ hf.sub_coordInf_nonneg x i).trans (hf.sum_sub_coordInf_le x)
  have hint : ∫ _, (0 : ℝ) ∂P ≤ ∫ x, (a * f x + b) ∂P :=
    integral_mono (integrable_const 0)
      (Integrable.add (hf_int.const_mul a) (integrable_const b)) hpt
  rw [integral_zero, integral_add (hf_int.const_mul a) (integrable_const b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    at hint
  exact hint

private lemma ae_sub_integral_eq_zero_of_mul_integral_add_b_eq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (ha_pos : 0 < a) (hv_zero : a * ∫ y, f y ∂(Measure.pi μ) + b = 0) :
    ∀ᵐ x ∂(Measure.pi μ), f x - ∫ y, f y ∂(Measure.pi μ) = 0 := by
  let P : Measure (∀ i, α i) := Measure.pi μ
  let E_Z : ℝ := ∫ y, f y ∂P
  have hf_int : Integrable f P := hf.integrable_of_measurable hf_meas P
  have hlin_nn : ∀ x, 0 ≤ a * f x + b := fun x ↦
    (Finset.sum_nonneg fun i _ ↦ hf.sub_coordInf_nonneg x i).trans (hf.sum_sub_coordInf_le x)
  have hlin_int : Integrable (fun x ↦ a * f x + b) P :=
    (hf_int.const_mul a).add (integrable_const b)
  have hlin_int0 : ∫ x, (a * f x + b) ∂P = 0 := by
    rw [integral_add (hf_int.const_mul a) (integrable_const b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
    exact hv_zero
  have hae0 : (fun x ↦ a * f x + b) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg hlin_nn hlin_int).mp hlin_int0
  refine hae0.mono fun x (hx : a * f x + b = 0) ↦ ?_
  have : a * (f x - E_Z) = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left ha_pos.ne'

private lemma contDiff_cgf_sub_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) :
    ContDiff ℝ 2 (fun s ↦ cgf (fun ω ↦ Z ω - ∫ y, Z y ∂P) P s) := by
  obtain ⟨C, hC⟩ := hZ_bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb' (P := P)).some)
  have hZ_int : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  have hm_le : |∫ y, Z y ∂P| ≤ C := by
    calc |∫ y, Z y ∂P|
        ≤ ∫ y, ‖Z y‖ ∂P := norm_integral_le_integral_norm Z
      _ ≤ ∫ _, C ∂P := integral_mono hZ_int.norm (integrable_const C)
            (fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
      _ = C := by simp
  let Y : Ω → ℝ := fun ω ↦ Z ω - ∫ y, Z y ∂P
  have hY_meas : Measurable Y := hZ.sub measurable_const
  have hint_all : integrableExpSet Y P = univ := by
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, mem_univ, iff_true]
    refine Integrable.of_bound ((hY_meas.const_mul s).exp.aestronglyMeasurable)
      (Real.exp (|s| * (2 * C))) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
    calc |Z ω - ∫ y, Z y ∂P| ≤ |Z ω| + |∫ y, Z y ∂P| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hC ω]
  rw [contDiff_iff_contDiffAt]
  intro s
  have hmem : s ∈ interior (integrableExpSet Y P) := by
    rw [hint_all, interior_univ]
    exact mem_univ s
  exact (analyticAt_cgf hmem).contDiffAt

private lemma cgf_zero_and_deriv_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : Measurable Z)
    (hZ_bdd : ∃ C, ∀ ω, |Z ω| ≤ C) :
    let E_Z : ℝ := ∫ y, Z y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun ω ↦ Z ω - E_Z) P s
    G 0 = 0 ∧ deriv G 0 = 0 := by
  intro E_Z G
  obtain ⟨C, hC⟩ := hZ_bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb' (P := P)).some)
  have hZ_int : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC ω)
  refine ⟨by simp [G], ?_⟩
  rw [(hasDerivAt_cgf_sub_integral (P := P) hZ ⟨C, hC⟩ 0).deriv]
  simp only [zero_mul, Real.exp_zero, mul_one, mgf_zero', probReal_univ, div_one]
  rw [integral_sub hZ_int (integrable_const E_Z), MeasureTheory.integral_const,
    probReal_univ, one_smul]
  exact sub_self E_Z

private lemma a_mul_deriv_cgf_add_v_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hv : 0 < a * ∫ y, f y ∂(Measure.pi μ) + b) (lam : ℝ) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    let G : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
    0 < a * deriv G lam + (a * E_Z + b) := by
  intro P E_Z G
  have hf_int : Integrable f P := hf.integrable_of_measurable hf_meas P
  have hE_int : Integrable (fun x ↦ Real.exp (lam * f x)) P :=
    hf.integrable_exp_mul_of_measurable hf_meas P lam
  obtain ⟨C, hC⟩ := hf.exists_abs_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProb' (P := P)).some)
  have hfE_int : Integrable (fun x ↦ f x * Real.exp (lam * f x)) P := by
    refine Integrable.of_bound ((hf_meas.mul (hf_meas.const_mul lam).exp).aestronglyMeasurable)
      (C * Real.exp (|lam| * C)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_mul (hC x) (Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg lam))))
      (Real.exp_nonneg _) hC0
  have hm_pos : 0 < ∫ x, Real.exp (lam * f x) ∂P := integral_exp_pos hE_int
  have hderiv_eq : deriv G lam + E_Z =
      (∫ x, f x * Real.exp (lam * f x) ∂P) / (∫ x, Real.exp (lam * f x) ∂P) := by
    rw [(hasDerivAt_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le lam).deriv]
    have hnum : ∫ x, (f x - E_Z) * Real.exp (lam * (f x - E_Z)) ∂P =
        Real.exp (-lam * E_Z) *
          ((∫ x, f x * Real.exp (lam * f x) ∂P) - E_Z * ∫ x, Real.exp (lam * f x) ∂P) := by
      have heq : (fun x ↦ (f x - E_Z) * Real.exp (lam * (f x - E_Z))) =
          fun x ↦ Real.exp (-lam * E_Z) *
            (f x * Real.exp (lam * f x) - E_Z * Real.exp (lam * f x)) := by
        ext x
        have hexp : Real.exp (lam * (f x - E_Z)) =
            Real.exp (-lam * E_Z) * Real.exp (lam * f x) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      rw [heq, MeasureTheory.integral_const_mul, integral_sub hfE_int (hE_int.const_mul E_Z),
        MeasureTheory.integral_const_mul]
    have hden : mgf (fun x ↦ f x - E_Z) P lam =
        Real.exp (-lam * E_Z) * ∫ x, Real.exp (lam * f x) ∂P := by
      rw [mgf, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos _).ne', sub_div,
      mul_div_cancel_right₀ _ hm_pos.ne']
    ring
  have hcomb_eq : a * deriv G lam + (a * E_Z + b) =
      (∫ x, (a * f x + b) * Real.exp (lam * f x) ∂P) / (∫ x, Real.exp (lam * f x) ∂P) := by
    have heq : (fun x ↦ (a * f x + b) * Real.exp (lam * f x)) =
        fun x ↦ a * (f x * Real.exp (lam * f x)) + b * Real.exp (lam * f x) := by
      ext x; ring
    rw [heq, integral_add (hfE_int.const_mul a) (hE_int.const_mul b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, add_div,
      mul_div_assoc, mul_div_cancel_right₀ _ hm_pos.ne', ← hderiv_eq]
    ring
  rw [hcomb_eq]
  refine div_pos ?_ hm_pos
  have hlin_nn : ∀ x, 0 ≤ a * f x + b := fun x ↦
    (Finset.sum_nonneg fun i _ ↦ hf.sub_coordInf_nonneg x i).trans (hf.sum_sub_coordInf_le x)
  have hprod_nn : ∀ x, 0 ≤ (a * f x + b) * Real.exp (lam * f x) := fun x ↦
    mul_nonneg (hlin_nn x) (Real.exp_nonneg _)
  have hprod_int : Integrable (fun x ↦ (a * f x + b) * Real.exp (lam * f x)) P := by
    have heq : (fun x ↦ (a * f x + b) * Real.exp (lam * f x)) =
        fun x ↦ a * (f x * Real.exp (lam * f x)) + b * Real.exp (lam * f x) := by
      ext x; ring
    rw [heq]; exact (hfE_int.const_mul a).add (hE_int.const_mul b)
  have hnonneg : 0 ≤ ∫ x, (a * f x + b) * Real.exp (lam * f x) ∂P :=
    integral_nonneg hprod_nn
  rcases hnonneg.eq_or_lt with hzero | hpos
  · exfalso
    have hae := (integral_eq_zero_iff_of_nonneg hprod_nn hprod_int).mp hzero.symm
    have hae0 : (fun x ↦ a * f x + b) =ᵐ[P] 0 :=
      hae.mono fun _ hx ↦ (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'
    have hint0 : ∫ x, (a * f x + b) ∂P = 0 := by
      simp [integral_congr_ae hae0]
    rw [integral_add (hf_int.const_mul a) (integrable_const b),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
      at hint0
    linarith
  · exact hpos

private lemma boucheron_comparison_Ico {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M a b gamma R : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (hR : 0 < R)
    (hne_two : ∀ lam ∈ Ico 0 R, M * gamma * lam ≠ 2)
    (hD_pos : ∀ lam ∈ Ico 0 R, 0 < denomParam M a gamma lam)
    (hrho_le : ∀ lam ∈ Ico 0 R, psi (-lam * M) ≤ rhoParam M a gamma lam) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    ∀ lam ∈ Ico 0 R,
      cgf (fun x ↦ f x - E_Z) P lam ≤ (a * E_Z + b) * scaledSubGammaCGF M gamma lam := by
  intro P E_Z lam hlam
  rcases hlam.1.eq_or_lt with rfl | hlam_pos
  · simp
  let v : ℝ := a * E_Z + b
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv_nn : 0 ≤ v := a_mul_integral_add_b_nonneg' μ hf hf_meas
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hv_zero : a * E_Z + b = 0 := hv0.symm
    have hH_le0 : cgf (fun x ↦ f x - E_Z) P lam ≤ 0 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have h3 := cgf_le_of_isScaledSelfBounding μ hf hf_meas hg_meas hlam.1 (by norm_num)
        dsimp only at h3
        rw [hv_zero] at h3
        simpa using h3
      · have hae_sub :=
          ae_sub_integral_eq_zero_of_mul_integral_add_b_eq_zero μ hf hf_meas ha_pos hv_zero
        have hmgf1 : mgf (fun x ↦ f x - E_Z) P lam = 1 := by
          rw [mgf]
          have heq : (fun x ↦ Real.exp (lam * (f x - E_Z))) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
            hae_sub.mono fun x hx ↦ by simp [E_Z, P, hx]
          rw [integral_congr_ae heq, MeasureTheory.integral_const, probReal_univ, one_smul]
        simp [cgf, hmgf1]
    rw [hv_zero, zero_mul]
    exact hH_le0
  let H : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
  let G₀ : ℝ → ℝ := scaledSubGammaCGF M gamma
  let f₀ : ℝ → ℝ := fun x ↦ x + a * G₀ x
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀, G₀]
  have hf₀_deriv : ∀ x ∈ Ico 0 R, HasDerivAt f₀ (1 + a * deriv G₀ x) x := by
    intro x hx
    have hG₀_d := hasDerivAt_scaledSubGammaCGF M gamma x (hne_two x hx)
    exact ((hasDerivAt_id x).add (hG₀_d.const_mul a)).congr_deriv (by rw [hG₀_d.deriv])
  have hf₀_pos_deriv : ∀ x ∈ Ico 0 R, 0 < 1 + a * deriv G₀ x := fun x hx ↦
    one_add_mul_deriv_scaledSubGammaCGF_pos M a gamma x (hne_two x hx) (hD_pos x hx)
  have hf₀_pos : ∀ x ∈ Ioc 0 lam, 0 < f₀ x := by
    intro x hx
    have hsub : Icc 0 x ⊆ Ico 0 R := fun y hy ↦ ⟨hy.1, hy.2.trans_lt (hx.2.trans_lt hlam.2)⟩
    have hmono : MonotoneOn f₀ (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun y hy ↦ (hf₀_deriv y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf₀_deriv y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hf₀_deriv y (hsub (interior_subset hy))).deriv]
        exact (hf₀_pos_deriv y (hsub (interior_subset hy))).le
    have h0x : 0 ≤ f₀ x := hf₀_zero ▸ hmono (left_mem_Icc.mpr hx.1.le)
      (right_mem_Icc.mpr hx.1.le) hx.1.le
    rcases h0x.eq_or_lt with hfx0 | hpos
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hx.1
        (fun y hy ↦ (hf₀_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (hf₀_zero.trans hfx0)
      have hcI : c ∈ Ico 0 R := hsub (Ioo_subset_Icc_self hc)
      rw [(hf₀_deriv c hcI).deriv] at hc0
      linarith [hf₀_pos_deriv c hcI]
    · exact hpos
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 0 else H x / f₀ x
  let w : ℝ → ℝ := fun x ↦ if x = 0 then 0 else v * (G₀ x / f₀ x)
  let φ : ℝ → ℝ := fun x ↦ q x - w x
  have hH_c2 : ContDiff ℝ 2 H := contDiff_cgf_sub_integral hf_meas hf.exists_abs_le
  have hH0_and : H 0 = 0 ∧ deriv H 0 = 0 := cgf_zero_and_deriv_zero hf_meas hf.exists_abs_le
  have hG₀'0 : deriv G₀ 0 = 0 := deriv_scaledSubGammaCGF_zero M gamma
  have hφ_cont : ContinuousOn φ (Icc 0 lam) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · have hH_s := (hH_c2.differentiable (by norm_num) 0).hasDerivAt.tendsto_slope_zero
      have hG₀_s :=
        (hasDerivAt_scaledSubGammaCGF M gamma 0 (hne_two 0 ⟨le_rfl, hR⟩)).tendsto_slope_zero
      have hf₀_s := (hf₀_deriv 0 ⟨le_rfl, hR⟩).tendsto_slope_zero
      rw [hH0_and.1, hH0_and.2] at hH_s
      rw [scaledSubGammaCGF_zero] at hG₀_s
      rw [hf₀_zero, hG₀'0] at hf₀_s
      simp only [sub_zero, zero_mul, zero_div, zero_add, smul_eq_mul, mul_zero, add_zero]
        at hH_s hG₀_s hf₀_s
      have hq_t : Tendsto (fun t ↦ H t / f₀ t) (𝓝[≠] 0) (𝓝 0) := by
        have hd := hH_s.div hf₀_s one_ne_zero; rw [zero_div] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [Pi.div_apply]; field_simp [ht]
      have hw_t : Tendsto (fun t ↦ v * (G₀ t / f₀ t)) (𝓝[≠] 0) (𝓝 0) := by
        have hd := (hG₀_s.div hf₀_s one_ne_zero).const_mul v; rw [zero_div, mul_zero] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [Pi.div_apply, G₀]; field_simp [ht]
      have hφ_t : Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
        have hsub := hq_t.sub hw_t; rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp [φ, q, w, ht]
      rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ, q, w], Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ_t δ hδ
      refine ⟨r, hr, fun t _ ht_dist ↦ ?_⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [φ, q, w] using hδ
      · exact hball ht0 ht_dist
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 hx0.symm
      have hfx : f₀ x ≠ 0 := (hf₀_pos x ⟨hx_pos, hx.2⟩).ne'
      have hcont_at : ContinuousAt (fun t ↦ H t / f₀ t - v * (G₀ t / f₀ t)) x := by
        have hH_ca : ContinuousAt H x := hH_c2.continuous.continuousAt
        have hG₀_ca : ContinuousAt G₀ x :=
          (hasDerivAt_scaledSubGammaCGF M gamma x
            (hne_two x ⟨hx.1, hx.2.trans_lt hlam.2⟩)).continuousAt
        have hf₀_ca : ContinuousAt f₀ x := (hf₀_deriv x ⟨hx.1, hx.2.trans_lt hlam.2⟩).continuousAt
        exact (hH_ca.div hf₀_ca hfx).sub (continuousAt_const.mul (hG₀_ca.div hf₀_ca hfx))
      refine (hcont_at.congr ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds hx0] with t (ht : t ≠ 0)
      simp [φ, q, w, ht]
  have hφ_deriv : ∀ x ∈ Ioo 0 lam,
      HasDerivAt φ
        (((f₀ x * deriv H x - deriv f₀ x * H x) - v * (x * deriv G₀ x - G₀ x)) / f₀ x ^ 2) x := by
    intro x hx
    have hxI : x ∈ Ico 0 R := ⟨hx.1.le, hx.2.trans hlam.2⟩
    have hfx : f₀ x ≠ 0 := (hf₀_pos x ⟨hx.1, hx.2.le⟩).ne'
    have hH_d : HasDerivAt H (deriv H x) x := (hH_c2.differentiable (by norm_num) x).hasDerivAt
    have hG₀_d : HasDerivAt G₀ (deriv G₀ x) x := by
      have hd := hasDerivAt_scaledSubGammaCGF M gamma x (hne_two x hxI)
      rwa [← hd.deriv] at hd
    have hf₀_d : HasDerivAt f₀ (deriv f₀ x) x := by
      have hd := hf₀_deriv x hxI
      rwa [← hd.deriv] at hd
    have hdiv1 := hH_d.div hf₀_d hfx
    have hdiv2 := (hG₀_d.div hf₀_d hfx).const_mul v
    have hev : ∀ᶠ t in 𝓝 x, φ t = H t / f₀ t - v * (G₀ t / f₀ t) :=
      Filter.mem_of_superset (eventually_ne_nhds hx.1.ne') fun t (ht : t ≠ 0) ↦ by
        simp [φ, q, w, ht]
    refine ((hdiv1.sub hdiv2).congr_of_eventuallyEq hev).congr_deriv ?_
    have hfd_eq : deriv f₀ x = 1 + a * deriv G₀ x := (hf₀_deriv x hxI).deriv
    dsimp only [f₀] at hfd_eq ⊢
    rw [hfd_eq]
    field_simp [hfx]
    ring
  have hφ_anti : AntitoneOn φ (Icc 0 lam) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 lam) hφ_cont
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hφ_deriv x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hφ_deriv x hx).deriv]
    have hxI : x ∈ Ico 0 R := ⟨hx.1.le, hx.2.trans hlam.2⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hdiff := cgf_differential_ineq μ hf hf_meas hg_meas x
    dsimp only at hdiff
    have hpsi_eq : psi (-M * x) = psi (-x * M) := by ring_nf
    have hH_ode : M * (x * deriv H x - H x) ≤ rhoParam M a gamma x * (a * deriv H x + v) := by
      have h1 : M * (x * deriv H x - H x) ≤ psi (-M * x) * (a * deriv H x + v) := by
        have hstep :
            (x - a * (psi (-M * x) / M)) * deriv H x - H x ≤ v * (psi (-M * x) / M) := hdiff
        have hmul := mul_le_mul_of_nonneg_left hstep hM.le
        have h1' : M * ((x - a * (psi (-M * x) / M)) * deriv H x - H x) =
            M * (x * deriv H x - H x) - a * psi (-M * x) * deriv H x := by
          field_simp [hM.ne']; ring
        have h2' : M * (v * (psi (-M * x) / M)) = v * psi (-M * x) := by
          field_simp [hM.ne']
        linarith
      have hpos_v : 0 < a * deriv H x + v := a_mul_deriv_cgf_add_v_pos μ hf hf_meas hv_pos x
      exact h1.trans (mul_le_mul_of_nonneg_right (hpsi_eq ▸ hrho_le x hxI) hpos_v.le)
    have hG₀_ode := scaledSubGammaCGF_ode M a gamma x (hne_two x hxI) (hD_pos x hxI).ne'
    have h2 := mul_le_mul_of_nonneg_left hH_ode (hf₀_pos_deriv x hxI).le
    have h3 : (1 + a * deriv G₀ x) * (rhoParam M a gamma x * (a * deriv H x + v)) =
        M * ((x * deriv G₀ x - G₀ x) * (a * deriv H x + v)) := by
      calc (1 + a * deriv G₀ x) * (rhoParam M a gamma x * (a * deriv H x + v))
          = (rhoParam M a gamma x * (a * deriv G₀ x + 1)) * (a * deriv H x + v) := by ring
        _ = M * (x * deriv G₀ x - G₀ x) * (a * deriv H x + v) := by rw [← hG₀_ode]
        _ = M * ((x * deriv G₀ x - G₀ x) * (a * deriv H x + v)) := by ring
    rw [h3, ← mul_assoc, mul_comm (1 + a * deriv G₀ x) M, mul_assoc] at h2
    have h4 := le_of_mul_le_mul_left h2 hM
    have hfd_eq : deriv f₀ x = 1 + a * deriv G₀ x := (hf₀_deriv x hxI).deriv
    dsimp only [f₀]
    rw [hfd_eq]
    linarith
  have hφ_le : φ lam ≤ φ 0 :=
    hφ_anti (left_mem_Icc.mpr hlam_pos.le) (right_mem_Icc.mpr hlam_pos.le) hlam_pos.le
  have hφ0 : φ 0 = 0 := by simp [φ, q, w]
  have hflam_pos : 0 < f₀ lam := hf₀_pos lam ⟨hlam_pos, le_rfl⟩
  have hq_le : H lam / f₀ lam ≤ v * (G₀ lam / f₀ lam) := by
    have : q lam ≤ w lam := by linarith
    simpa [q, w, hlam_pos.ne'] using this
  have hmul := mul_le_mul_of_nonneg_left hq_le hflam_pos.le
  have h1 : f₀ lam * (H lam / f₀ lam) = H lam := mul_div_cancel₀ _ hflam_pos.ne'
  have h2 : f₀ lam * (v * (G₀ lam / f₀ lam)) = v * G₀ lam := by
    calc f₀ lam * (v * (G₀ lam / f₀ lam)) = v * (f₀ lam * (G₀ lam / f₀ lam)) := by ring
      _ = v * G₀ lam := by rw [mul_div_cancel₀ _ hflam_pos.ne']
  linarith

private lemma boucheron_comparison_Ioc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M a b gamma L : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (hL : L < 0)
    (hne_two : ∀ lam ∈ Ioc L 0, M * gamma * lam ≠ 2)
    (hD_pos : ∀ lam ∈ Ioc L 0, 0 < denomParam M a gamma lam)
    (hrho_le : ∀ lam ∈ Ioc L 0, psi (-lam * M) ≤ rhoParam M a gamma lam) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    ∀ lam ∈ Ioc L 0,
      cgf (fun x ↦ f x - E_Z) P lam ≤ (a * E_Z + b) * scaledSubGammaCGF M gamma lam := by
  intro P E_Z lam hlam
  rcases hlam.2.eq_or_lt with rfl | hlam_neg
  · simp
  let v : ℝ := a * E_Z + b
  have hM : 0 < M := hf.nonneg_params.1
  have ha : 0 ≤ a := hf.nonneg_params.2.1
  have hv_nn : 0 ≤ v := a_mul_integral_add_b_nonneg' μ hf hf_meas
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hv_zero : a * E_Z + b = 0 := hv0.symm
    have hdiff := cgf_differential_ineq μ hf hf_meas hg_meas
    let H : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
    have hH_ode0 : ∀ s, (s - a * (psi (-M * s) / M)) * deriv H s - H s ≤ 0 := by
      intro s
      have hd := hdiff s
      dsimp only at hd
      rw [hv_zero, zero_mul] at hd
      exact hd
    have hH_le0 : H lam ≤ 0 := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hH_c2' : ContDiff ℝ 2 H := contDiff_cgf_sub_integral hf_meas hf.exists_abs_le
        have hH0_and' : H 0 = 0 ∧ deriv H 0 = 0 := cgf_zero_and_deriv_zero hf_meas hf.exists_abs_le
        let q₀ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else H s / s
        have hq₀_cont : ContinuousOn q₀ (Icc lam 0) := by
          intro x hx
          rcases eq_or_ne x 0 with rfl | hx0
          · have hH_s := (hH_c2'.differentiable (by norm_num) 0).hasDerivAt.tendsto_slope_zero
            rw [hH0_and'.1, hH0_and'.2] at hH_s
            simp only [sub_zero, smul_eq_mul] at hH_s
            have hq₀_t : Tendsto q₀ (𝓝[≠] 0) (𝓝 0) := by
              refine hH_s.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
              simp [q₀, ht, div_eq_inv_mul]
            rw [ContinuousWithinAt, show q₀ 0 = 0 by simp [q₀], Metric.tendsto_nhdsWithin_nhds]
            intro δ hδ
            obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hq₀_t δ hδ
            refine ⟨r, hr, fun t _ ht_dist ↦ ?_⟩
            rcases eq_or_ne t 0 with rfl | ht0
            · simpa [q₀] using hδ
            · exact hball ht0 ht_dist
          · have hcont_at : ContinuousAt (fun t ↦ H t / t) x :=
              hH_c2'.continuous.continuousAt.div continuousAt_id hx0
            refine (hcont_at.congr ?_).continuousWithinAt
            filter_upwards [eventually_ne_nhds hx0] with t (ht : t ≠ 0)
            simp [q₀, ht]
        have hq₀_deriv : ∀ x ∈ Ioo lam 0,
            HasDerivAt q₀ ((x * deriv H x - H x) / x ^ 2) x := by
          intro x hx
          have hH_d : HasDerivAt H (deriv H x) x :=
            (hH_c2'.differentiable (by norm_num) x).hasDerivAt
          have hd : HasDerivAt (fun t ↦ H t / t) ((x * deriv H x - H x) / x ^ 2) x :=
            (hH_d.div (hasDerivAt_id x) hx.2.ne).congr_deriv (by dsimp; ring)
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [eventually_ne_nhds hx.2.ne] with t (ht : t ≠ 0)
          simp [q₀, ht]
        have hq₀_anti : AntitoneOn q₀ (Icc lam 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc lam 0) hq₀_cont
            (fun x hx ↦ by
              rw [interior_Icc] at hx
              exact (hq₀_deriv x hx).differentiableAt.differentiableWithinAt)
            fun x hx ↦ by
              rw [interior_Icc] at hx
              rw [(hq₀_deriv x hx).deriv]
              refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
              simpa using hH_ode0 x
        have hq₀_ge : q₀ 0 ≤ q₀ lam :=
          hq₀_anti (left_mem_Icc.mpr hlam_neg.le) (right_mem_Icc.mpr hlam_neg.le) hlam_neg.le
        have hdiv_nn : 0 ≤ H lam / lam := by
          simpa [q₀, hlam_neg.ne] using hq₀_ge
        have hmul_np := mul_nonpos_of_nonneg_of_nonpos hdiv_nn hlam_neg.le
        rwa [div_mul_cancel₀ _ hlam_neg.ne] at hmul_np
      · have hae_sub :=
          ae_sub_integral_eq_zero_of_mul_integral_add_b_eq_zero μ hf hf_meas ha_pos hv_zero
        have hmgf1 : mgf (fun x ↦ f x - E_Z) P lam = 1 := by
          rw [mgf]
          have heq : (fun x ↦ Real.exp (lam * (f x - E_Z))) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
            hae_sub.mono fun x hx ↦ by simp [E_Z, P, hx]
          rw [integral_congr_ae heq, MeasureTheory.integral_const, probReal_univ, one_smul]
        simp [H, cgf, hmgf1]
    rw [hv_zero, zero_mul]
    exact hH_le0
  let H : ℝ → ℝ := fun s ↦ cgf (fun x ↦ f x - E_Z) P s
  let G₀ : ℝ → ℝ := scaledSubGammaCGF M gamma
  let f₀ : ℝ → ℝ := fun x ↦ x + a * G₀ x
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀, G₀]
  have hf₀_deriv : ∀ x ∈ Ioc L 0, HasDerivAt f₀ (1 + a * deriv G₀ x) x := by
    intro x hx
    have hG₀_d := hasDerivAt_scaledSubGammaCGF M gamma x (hne_two x hx)
    exact ((hasDerivAt_id x).add (hG₀_d.const_mul a)).congr_deriv (by rw [hG₀_d.deriv])
  have hf₀_pos_deriv : ∀ x ∈ Ioc L 0, 0 < 1 + a * deriv G₀ x := fun x hx ↦
    one_add_mul_deriv_scaledSubGammaCGF_pos M a gamma x (hne_two x hx) (hD_pos x hx)
  have hf₀_neg : ∀ x ∈ Ico lam 0, f₀ x < 0 := by
    intro x hx
    have hsub : Icc x 0 ⊆ Ioc L 0 := fun y hy ↦ ⟨(hlam.1.trans_le hx.1).trans_le hy.1, hy.2⟩
    have hmono : MonotoneOn f₀ (Icc x 0) := monotoneOn_of_deriv_nonneg (convex_Icc x 0)
      (fun y hy ↦ (hf₀_deriv y (hsub hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ (hf₀_deriv y (hsub (interior_subset hy))).differentiableAt.differentiableWithinAt)
      fun y hy ↦ by
        rw [(hf₀_deriv y (hsub (interior_subset hy))).deriv]
        exact (hf₀_pos_deriv y (hsub (interior_subset hy))).le
    have hx0 : f₀ x ≤ 0 := hf₀_zero ▸ hmono (left_mem_Icc.mpr hx.2.le)
      (right_mem_Icc.mpr hx.2.le) hx.2.le
    rcases hx0.lt_or_eq with hneg | hfx0
    · exact hneg
    · obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hx.2
        (fun y hy ↦ (hf₀_deriv y (hsub hy)).continuousAt.continuousWithinAt)
        (hfx0.trans hf₀_zero.symm)
      have hcI : c ∈ Ioc L 0 := hsub (Ioo_subset_Icc_self hc)
      rw [(hf₀_deriv c hcI).deriv] at hc0
      linarith [hf₀_pos_deriv c hcI]
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 0 else H x / f₀ x
  let w : ℝ → ℝ := fun x ↦ if x = 0 then 0 else v * (G₀ x / f₀ x)
  let φ : ℝ → ℝ := fun x ↦ q x - w x
  have hH_c2 : ContDiff ℝ 2 H := contDiff_cgf_sub_integral hf_meas hf.exists_abs_le
  have hH0_and : H 0 = 0 ∧ deriv H 0 = 0 := cgf_zero_and_deriv_zero hf_meas hf.exists_abs_le
  have hG₀'0 : deriv G₀ 0 = 0 := deriv_scaledSubGammaCGF_zero M gamma
  have hφ_cont : ContinuousOn φ (Icc lam 0) := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · have hH_s := (hH_c2.differentiable (by norm_num) 0).hasDerivAt.tendsto_slope_zero
      have hG₀_s :=
        (hasDerivAt_scaledSubGammaCGF M gamma 0 (hne_two 0 ⟨hL, le_rfl⟩)).tendsto_slope_zero
      have hf₀_s := (hf₀_deriv 0 ⟨hL, le_rfl⟩).tendsto_slope_zero
      rw [hH0_and.1, hH0_and.2] at hH_s
      rw [scaledSubGammaCGF_zero] at hG₀_s
      rw [hf₀_zero, hG₀'0] at hf₀_s
      simp only [sub_zero, zero_mul, zero_div, zero_add, smul_eq_mul, mul_zero, add_zero]
        at hH_s hG₀_s hf₀_s
      have hq_t : Tendsto (fun t ↦ H t / f₀ t) (𝓝[≠] 0) (𝓝 0) := by
        have hd := hH_s.div hf₀_s one_ne_zero; rw [zero_div] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [Pi.div_apply]; field_simp [ht]
      have hw_t : Tendsto (fun t ↦ v * (G₀ t / f₀ t)) (𝓝[≠] 0) (𝓝 0) := by
        have hd := (hG₀_s.div hf₀_s one_ne_zero).const_mul v; rw [zero_div, mul_zero] at hd
        refine hd.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [Pi.div_apply, G₀]; field_simp [ht]
      have hφ_t : Tendsto φ (𝓝[≠] 0) (𝓝 0) := by
        have hsub := hq_t.sub hw_t; rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp [φ, q, w, ht]
      rw [ContinuousWithinAt, show φ 0 = 0 by simp [φ, q, w], Metric.tendsto_nhdsWithin_nhds]
      intro δ hδ
      obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ_t δ hδ
      refine ⟨r, hr, fun t _ ht_dist ↦ ?_⟩
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa [φ, q, w] using hδ
      · exact hball ht0 ht_dist
    · have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hx0
      have hfx : f₀ x ≠ 0 := (hf₀_neg x ⟨hx.1, hx_neg⟩).ne
      have hcont_at : ContinuousAt (fun t ↦ H t / f₀ t - v * (G₀ t / f₀ t)) x := by
        have hH_ca : ContinuousAt H x := hH_c2.continuous.continuousAt
        have hG₀_ca : ContinuousAt G₀ x :=
          (hasDerivAt_scaledSubGammaCGF M gamma x
            (hne_two x ⟨hlam.1.trans_le hx.1, hx.2⟩)).continuousAt
        have hf₀_ca : ContinuousAt f₀ x :=
          (hf₀_deriv x ⟨hlam.1.trans_le hx.1, hx.2⟩).continuousAt
        exact (hH_ca.div hf₀_ca hfx).sub (continuousAt_const.mul (hG₀_ca.div hf₀_ca hfx))
      refine (hcont_at.congr ?_).continuousWithinAt
      filter_upwards [eventually_ne_nhds hx0] with t (ht : t ≠ 0)
      simp [φ, q, w, ht]
  have hφ_deriv : ∀ x ∈ Ioo lam 0,
      HasDerivAt φ
        (((f₀ x * deriv H x - deriv f₀ x * H x) - v * (x * deriv G₀ x - G₀ x)) / f₀ x ^ 2) x := by
    intro x hx
    have hxI : x ∈ Ioc L 0 := ⟨hlam.1.trans hx.1, hx.2.le⟩
    have hfx : f₀ x ≠ 0 := (hf₀_neg x ⟨hx.1.le, hx.2⟩).ne
    have hH_d : HasDerivAt H (deriv H x) x := (hH_c2.differentiable (by norm_num) x).hasDerivAt
    have hG₀_d : HasDerivAt G₀ (deriv G₀ x) x := by
      have hd := hasDerivAt_scaledSubGammaCGF M gamma x (hne_two x hxI)
      rwa [← hd.deriv] at hd
    have hf₀_d : HasDerivAt f₀ (deriv f₀ x) x := by
      have hd := hf₀_deriv x hxI
      rwa [← hd.deriv] at hd
    have hdiv1 := hH_d.div hf₀_d hfx
    have hdiv2 := (hG₀_d.div hf₀_d hfx).const_mul v
    have hev : ∀ᶠ t in 𝓝 x, φ t = H t / f₀ t - v * (G₀ t / f₀ t) :=
      Filter.mem_of_superset (eventually_ne_nhds hx.2.ne) fun t (ht : t ≠ 0) ↦ by
        simp [φ, q, w, ht]
    refine ((hdiv1.sub hdiv2).congr_of_eventuallyEq hev).congr_deriv ?_
    have hfd_eq : deriv f₀ x = 1 + a * deriv G₀ x := (hf₀_deriv x hxI).deriv
    dsimp only [f₀] at hfd_eq ⊢
    rw [hfd_eq]
    field_simp [hfx]
    ring
  have hφ_anti : AntitoneOn φ (Icc lam 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc lam 0) hφ_cont
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hφ_deriv x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hφ_deriv x hx).deriv]
    have hxI : x ∈ Ioc L 0 := ⟨hlam.1.trans hx.1, hx.2.le⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hdiff := cgf_differential_ineq μ hf hf_meas hg_meas x
    dsimp only at hdiff
    have hpsi_eq : psi (-M * x) = psi (-x * M) := by ring_nf
    have hH_ode : M * (x * deriv H x - H x) ≤ rhoParam M a gamma x * (a * deriv H x + v) := by
      have h1 : M * (x * deriv H x - H x) ≤ psi (-M * x) * (a * deriv H x + v) := by
        have hstep :
            (x - a * (psi (-M * x) / M)) * deriv H x - H x ≤ v * (psi (-M * x) / M) := hdiff
        have hmul := mul_le_mul_of_nonneg_left hstep hM.le
        have h1' : M * ((x - a * (psi (-M * x) / M)) * deriv H x - H x) =
            M * (x * deriv H x - H x) - a * psi (-M * x) * deriv H x := by
          field_simp [hM.ne']; ring
        have h2' : M * (v * (psi (-M * x) / M)) = v * psi (-M * x) := by
          field_simp [hM.ne']
        linarith
      have hpos_v : 0 < a * deriv H x + v := a_mul_deriv_cgf_add_v_pos μ hf hf_meas hv_pos x
      exact h1.trans (mul_le_mul_of_nonneg_right (hpsi_eq ▸ hrho_le x hxI) hpos_v.le)
    have hG₀_ode := scaledSubGammaCGF_ode M a gamma x (hne_two x hxI) (hD_pos x hxI).ne'
    have h2 := mul_le_mul_of_nonneg_left hH_ode (hf₀_pos_deriv x hxI).le
    have h3 : (1 + a * deriv G₀ x) * (rhoParam M a gamma x * (a * deriv H x + v)) =
        M * ((x * deriv G₀ x - G₀ x) * (a * deriv H x + v)) := by
      calc (1 + a * deriv G₀ x) * (rhoParam M a gamma x * (a * deriv H x + v))
          = (rhoParam M a gamma x * (a * deriv G₀ x + 1)) * (a * deriv H x + v) := by ring
        _ = M * (x * deriv G₀ x - G₀ x) * (a * deriv H x + v) := by rw [← hG₀_ode]
        _ = M * ((x * deriv G₀ x - G₀ x) * (a * deriv H x + v)) := by ring
    rw [h3, ← mul_assoc, mul_comm (1 + a * deriv G₀ x) M, mul_assoc] at h2
    have h4 := le_of_mul_le_mul_left h2 hM
    have hfd_eq : deriv f₀ x = 1 + a * deriv G₀ x := (hf₀_deriv x hxI).deriv
    dsimp only [f₀]
    rw [hfd_eq]
    linarith
  have hφ_ge : φ 0 ≤ φ lam :=
    hφ_anti (left_mem_Icc.mpr hlam_neg.le) (right_mem_Icc.mpr hlam_neg.le) hlam_neg.le
  have hφ0 : φ 0 = 0 := by simp [φ, q, w]
  have hflam_neg : f₀ lam < 0 := hf₀_neg lam ⟨le_rfl, hlam_neg⟩
  have hq_ge : v * (G₀ lam / f₀ lam) ≤ H lam / f₀ lam := by
    have : w lam ≤ q lam := by linarith
    simpa [q, w, hlam_neg.ne] using this
  have hmul := mul_le_mul_of_nonpos_left hq_ge hflam_neg.le
  have h1 : f₀ lam * (H lam / f₀ lam) = H lam := mul_div_cancel₀ _ hflam_neg.ne
  have h2 : f₀ lam * (v * (G₀ lam / f₀ lam)) = v * G₀ lam := by
    calc f₀ lam * (v * (G₀ lam / f₀ lam)) = v * (f₀ lam * (G₀ lam / f₀ lam)) := by ring
      _ = v * G₀ lam := by rw [mul_div_cancel₀ _ hflam_neg.ne]
  linarith

end OneSidedComparison

/-! ### 2. Improved Upper-Tail Concentration (Theorem 4(a)) -/

section ImprovedUpperTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Improved upper-tail CGF bound (Theorem 4(a) cumulant inequality)**: for every measurable
$(M, a, b)$ self-bounding function $f$ with measurable coordinate infima and every $\lambda \geq 0$
satisfying $\delta(a, M)_+ M \lambda < 2$,
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{(a \mathbb{E}[Z] + b) M \lambda^2}{2(1 - \delta(a, M)_+ M \lambda / 2)}.$$ -/
theorem cgf_le_deltaPlus {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_lt : deltaPlus a M * M * lam < 2) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤
      ((a * E_Z + b) * M * lam ^ 2) / (2 * (1 - deltaPlus a M * M * lam / 2)) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha0 : 0 ≤ a := hf.nonneg_params.2.1
  by_cases ha_le : a ≤ 1 / 3
  · rw [deltaPlus_eq_zero_of_le_third ha_le M] at hlam_lt ⊢
    have hcomp := boucheron_comparison_Ico μ hf hf_meas hg_meas (R := lam + 1) (by linarith)
      (fun s hs ↦ (cond1_deltaPlus_zero ha0 ha_le hM hs.1).1)
      (fun s hs ↦ (cond1_deltaPlus_zero ha0 ha_le hM hs.1).2.1)
      (fun s hs ↦ (cond1_deltaPlus_zero ha0 ha_le hM hs.1).2.2)
      lam ⟨hlam0, by linarith⟩
    dsimp only [scaledSubGammaCGF] at hcomp
    convert hcomp using 1
    ring
  · push Not at ha_le
    by_cases hreg : (1 / 2 < M ∧ M ≤ 1) ∨ (1 < M ∧ a < M / (3 * (M - 1)))
    · have hdp : deltaPlus a M = a - 1 / 3 := by
        rcases hreg with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact deltaPlus_eq_sub_third_of_le_one ha_le h1 h2
        · exact deltaPlus_eq_sub_third_of_one_lt ha_le h1 h2
      rw [hdp] at hlam_lt ⊢
      have ha' : 0 < a - 1 / 3 := by linarith
      have hlam_two : lam < 2 / (M * (a - 1 / 3)) := by
        rw [lt_div_iff₀ (mul_pos hM ha')]
        linarith
      have hR_pos : 0 < min (lamStarPos M a) (2 / (M * (a - 1 / 3))) :=
        lt_min (lamStarPos_pos hM ha_le) (div_pos two_pos (mul_pos hM ha'))
      have hlam_R : lam < min (lamStarPos M a) (2 / (M * (a - 1 / 3))) :=
        lt_min (hlam_two.trans (two_div_lt_lamStarPos hM ha_le)) hlam_two
      have hcomp := boucheron_comparison_Ico μ hf hf_meas hg_meas hR_pos
        (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha_le hs.1 hs.2).1)
        (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha_le hs.1 hs.2).2.1)
        (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha_le hs.1 hs.2).2.2)
        lam ⟨hlam0, hlam_R⟩
      dsimp only [scaledSubGammaCGF] at hcomp
      convert hcomp using 1
      ring
    · push Not at hreg
      have h1 : ¬ (1 / 2 < M ∧ M ≤ 1) := fun h ↦ not_le.mpr (hreg.1 h.1) h.2
      have h2 : ¬ (1 < M ∧ a < M / (3 * (M - 1))) := fun h ↦ not_le.mpr h.2 (hreg.2 h.1)
      rw [deltaPlus_eq_self_of_not_sub_third ha_le h1 h2] at hlam_lt ⊢
      exact cgf_le_of_isScaledSelfBounding μ hf hf_meas hg_meas hlam0 hlam_lt

/-- Right-tail sub-Gamma MGF property with improved scale parameter $c = \delta(a, M)_+ M / 2$. -/
theorem hasSubGammaMGF_sub_integral_deltaPlus
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    HasSubGammaMGF (fun x ↦ f x - E_Z)
      (Real.toNNReal ((a * E_Z + b) * M)) (Real.toNNReal (deltaPlus a M * M / 2)) P := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have hv0 : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg' μ hf hf_meas
  have hvm : 0 ≤ (a * E_Z + b) * M := mul_nonneg hv0 hM.le
  have hcm : 0 ≤ deltaPlus a M * M / 2 :=
    div_nonneg (mul_nonneg (deltaPlus_nonneg a M) hM.le) two_pos.le
  have hv_coe : ((Real.toNNReal ((a * E_Z + b) * M) : ℝ≥0) : ℝ) = (a * E_Z + b) * M :=
    Real.coe_toNNReal _ hvm
  have hc_coe : ((Real.toNNReal (deltaPlus a M * M / 2) : ℝ≥0) : ℝ) = deltaPlus a M * M / 2 :=
    Real.coe_toNNReal _ hcm
  rw [hasSubGammaMGF_iff]
  refine ⟨fun t _ _ ↦ ?_, fun t ht hct ↦ ?_⟩
  · have heq : (fun x ↦ Real.exp (t * (f x - E_Z))) =
        fun x ↦ Real.exp (-t * E_Z) * Real.exp (t * f x) := by
      ext x; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hf.integrable_exp_mul_of_measurable hf_meas P t).const_mul _
  · rw [hc_coe] at hct ⊢
    rw [hv_coe]
    have hlam_lt : deltaPlus a M * M * t < 2 := by linarith
    have hcgf := cgf_le_deltaPlus μ hf hf_meas hg_meas ht hlam_lt
    dsimp only at hcgf
    have hint_t : Integrable (fun x ↦ Real.exp (t * (f x - E_Z))) P := by
      have heq : (fun x ↦ Real.exp (t * (f x - E_Z))) =
          fun x ↦ Real.exp (-t * E_Z) * Real.exp (t * f x) := by
        ext x; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (hf.integrable_exp_mul_of_measurable hf_meas P t).const_mul _
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P t := mgf_pos hint_t
    rw [cgf] at hcgf
    calc mgf (fun x ↦ f x - E_Z) P t
        = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P t)) := (Real.exp_log hmgf_pos).symm
      _ ≤ Real.exp (((a * E_Z + b) * M * t ^ 2) / (2 * (1 - deltaPlus a M * M * t / 2))) :=
          Real.exp_le_exp.mpr hcgf
      _ = Real.exp (((a * E_Z + b) * M) * t ^ 2 / (2 * (1 - (deltaPlus a M * M / 2) * t))) := by
          congr 1; ring

/-- **Theorem 4(a) (improved upper-tail concentration)**: for every measurable $(M, a, b)$
self-bounding function $f$ with measurable coordinate infima and every $t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + \delta(a, M)_+ t}\right).$$ -/
theorem measureReal_sub_integral_ge_le_deltaPlus
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + deltaPlus a M * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have hv0 : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg' μ hf hf_meas
  have hsg := hasSubGammaMGF_sub_integral_deltaPlus μ hf hf_meas hg_meas
  dsimp only at hsg
  have htail := hsg.measureReal_ge_le ht.le
  rw [Real.coe_toNNReal _ (mul_nonneg hv0 hM.le),
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg (deltaPlus_nonneg a M) hM.le) two_pos.le)]
    at htail
  refine htail.trans_eq ?_
  congr 1
  field_simp [hM.ne']

end ImprovedUpperTail

/-! ### 3. Improved Lower-Tail Concentration (Theorem 4(b)) -/

section ImprovedLowerTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- **Negative-$\lambda$ sub-Gaussian CGF bound for $a \geq 1/3$**: for
$-1 / (a M) \leq \lambda \leq 0$,
$$\log \mathbb{E}[e^{\lambda (Z - \mathbb{E}[Z])}]
  \leq \frac{(a \mathbb{E}[Z] + b) M \lambda^2}{2}.$$ -/
theorem cgf_le_zero_of_third_le
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (ha : 1 / 3 ≤ a)
    {lam : ℝ} (hlam0 : -1 / (a * M) ≤ lam) (hlam1 : lam ≤ 0) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    cgf (fun x ↦ f x - E_Z) P lam ≤ (a * E_Z + b) * M * lam ^ 2 / 2 := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha_pos : 0 < a := by linarith
  have hL : -1 / (a * M) < 0 := div_neg_of_neg_of_pos (by norm_num) (mul_pos ha_pos hM)
  have hopen : ∀ s ∈ Ioc (-1 / (a * M)) 0,
      cgf (fun x ↦ f x - E_Z) P s ≤ (a * E_Z + b) * M * s ^ 2 / 2 := by
    intro s hs
    have hcomp := boucheron_comparison_Ioc μ hf hf_meas hg_meas hL
      (fun t ht ↦ (cond1_deltaMinus_zero ha hM ht.1 ht.2).1)
      (fun t ht ↦ (cond1_deltaMinus_zero ha hM ht.1 ht.2).2.1)
      (fun t ht ↦ (cond1_deltaMinus_zero ha hM ht.1 ht.2).2.2)
      s hs
    dsimp only [scaledSubGammaCGF] at hcomp
    convert hcomp using 1
    ring
  rcases hlam0.eq_or_lt with rfl | hlam_gt
  · have hG_cont : Continuous (fun s ↦ cgf (fun x ↦ f x - E_Z) P s) :=
      (contDiff_cgf_sub_integral (P := P) hf_meas hf.exists_abs_le).continuous
    have hrhs_cont : Continuous (fun s : ℝ ↦ (a * E_Z + b) * M * s ^ 2 / 2) := by fun_prop
    have hev : ∀ᶠ s in 𝓝[>] (-1 / (a * M)),
        cgf (fun x ↦ f x - E_Z) P s ≤ (a * E_Z + b) * M * s ^ 2 / 2 := by
      filter_upwards [Ioo_mem_nhdsGT hL] with s hs
      exact hopen s ⟨hs.1, hs.2.le⟩
    exact le_of_tendsto_of_tendsto
      (hG_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hrhs_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev
  · exact hopen lam ⟨hlam_gt, hlam1⟩

/-- **Theorem 4(b) (improved lower-tail concentration for $a \geq 1/3$)**: unconditionally for all
$a \geq 1/3$ and $0 < t \leq \mathbb{E}[Z]$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b)}\right)
  = \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + \delta(a, M)_- t}\right).$$ -/
theorem measureReal_sub_integral_le_neg_deltaMinus_of_third_le
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (ha : 1 / 3 ≤ a)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ ∫ y, f y ∂(Measure.pi μ)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + deltaMinus a M * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha_pos : 0 < a := by linarith
  have hez_pos : 0 < E_Z := ht0.trans_le ht1
  have hv : 0 < a * E_Z + b := by
    have hb : 0 ≤ b := hf.nonneg_params.2.2
    have haez : 0 < a * E_Z := mul_pos ha_pos hez_pos
    linarith
  obtain ⟨hlam_lo, hlam_neg⟩ := cond2_deltaMinus_zero ha hM hf.nonneg_params.2.2 ht0 ht1
  let lam : ℝ := lamStarLower M 0 (a * E_Z + b) t
  have hcgf := cgf_le_zero_of_third_le μ hf hf_meas hg_meas ha hlam_lo hlam_neg.le
  dsimp only at hcgf
  let s : ℝ := -lam
  have hs : 0 < s := neg_pos.mpr hlam_neg
  let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (s * (E_Z - f x))
  have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
  have hg_int : Integrable g P := by
    have heq : g = fun x ↦ Real.exp (s * E_Z) * Real.exp (lam * f x) := by
      ext x; dsimp only [g, s]; rw [← Real.exp_add]; congr 1; ring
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
    dsimp only [g, s]; congr 1; ring
  have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := by
    rw [← hint_eq]; exact integral_exp_pos hg_int
  rw [cgf] at hcgf
  have hint_le : ∫ x, g x ∂P ≤ Real.exp ((a * E_Z + b) * M * lam ^ 2 / 2) := by
    rw [hint_eq]
    calc mgf (fun x ↦ f x - E_Z) P lam
        = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
      _ ≤ Real.exp ((a * E_Z + b) * M * lam ^ 2 / 2) := Real.exp_le_exp.mpr hcgf
  have hmeas_le : P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(-t * lam - (a * E_Z + b) * M * lam ^ 2 / 2)) := by
    have h1 : Real.exp (s * t) * P.real {x | f x - E_Z ≤ -t} ≤
        Real.exp ((a * E_Z + b) * M * lam ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
        (hmarkov.trans hint_le)
    have h2 : P.real {x | f x - E_Z ≤ -t} ≤
        Real.exp (-(s * t)) * Real.exp ((a * E_Z + b) * M * lam ^ 2 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(s * t)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    refine h2.trans_eq ?_
    rw [← Real.exp_add]; congr 1; dsimp only [s]; ring
  rw [deltaMinus_eq_zero_of_third_le ha M, zero_mul, add_zero]
  refine hmeas_le.trans_eq ?_
  congr 1
  dsimp only [lam]
  rw [lamStarLower_zero_gamma]
  field_simp [hM.ne', hv.ne']
  ring

/-- **Theorem 3(b) (symmetric lower-tail concentration for $a \geq 1/3$)**: unconditionally for
all $a \geq 1/3$, $b \geq 0$, $M > 0$, and all $t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + a t}\right).$$ -/
theorem measureReal_sub_integral_le_neg_of_third_le
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (ha : 1 / 3 ≤ a)
    {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + a * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha_pos : 0 < a := by linarith
  let v : ℝ := a * E_Z + b
  have hpt_ge : ∀ x, -v ≤ a * (f x - E_Z) := fun x ↦ by
    have hfx_nn : 0 ≤ a * f x + b :=
      (Finset.sum_nonneg fun i _ ↦ hf.sub_coordInf_nonneg x i).trans (hf.sum_sub_coordInf_le x)
    dsimp only [v]
    linarith
  by_cases ht_gt : v < a * t
  · have hemp : {x | f x - E_Z ≤ -t} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      have h1 := hpt_ge x
      have h2 : a * (-t) < a * (f x - E_Z) := by linarith
      exact lt_of_mul_lt_mul_left h2 ha_pos.le
    rw [hemp, measureReal_empty]
    exact Real.exp_nonneg _
  · push Not at ht_gt
    have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos ha_pos ht) ht_gt
    let lam : ℝ := -t / (M * v)
    have hlam_neg : lam < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (mul_pos hM hv_pos)
    have hlam0 : -1 / (a * M) ≤ lam := by
      dsimp only [lam]
      rw [div_le_div_iff₀ (mul_pos ha_pos hM) (mul_pos hM hv_pos)]
      nlinarith
    have hcgf := cgf_le_zero_of_third_le μ hf hf_meas hg_meas ha hlam0 hlam_neg.le
    dsimp only at hcgf
    let s : ℝ := -lam
    have hs : 0 < s := neg_pos.mpr hlam_neg
    let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (s * (E_Z - f x))
    have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
    have hg_int : Integrable g P := by
      have heq : g = fun x ↦ Real.exp (s * E_Z) * Real.exp (lam * f x) := by
        ext x; dsimp only [g, s]; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hf.integrable_exp_mul_of_measurable hf_meas P lam).const_mul _
    have hsub : {x | f x - E_Z ≤ -t} ⊆ {x | Real.exp (s * t) ≤ g x} := by
      intro x (hx : f x - E_Z ≤ -t)
      dsimp only [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (s * t))
    have hint_eq : ∫ x, g x ∂P = mgf (fun x ↦ f x - E_Z) P lam := by
      rw [mgf]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [g, s]; congr 1; ring
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := by
      rw [← hint_eq]; exact integral_exp_pos hg_int
    rw [cgf] at hcgf
    have hint_le : ∫ x, g x ∂P ≤ Real.exp (v * M * lam ^ 2 / 2) := by
      rw [hint_eq]
      calc mgf (fun x ↦ f x - E_Z) P lam
          = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
        _ ≤ Real.exp (v * M * lam ^ 2 / 2) := Real.exp_le_exp.mpr hcgf
    have h1 : Real.exp (s * t) * P.real {x | f x - E_Z ≤ -t} ≤
        Real.exp (v * M * lam ^ 2 / 2) :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
        (hmarkov.trans hint_le)
    have h2 : P.real {x | f x - E_Z ≤ -t} ≤
        Real.exp (-(s * t)) * Real.exp (v * M * lam ^ 2 / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(s * t)))
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
      exact hmul
    rw [← Real.exp_add] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hrew_l : -(s * t) + v * M * lam ^ 2 / 2 = -(t ^ 2 / (2 * M * v)) := by
      dsimp only [s, lam]
      field_simp [hM.ne', hv_pos.ne']
      ring
    have hrew_r : -(1 / M) * (t ^ 2 / (2 * v + a * t)) = -(t ^ 2 / (M * (2 * v + a * t))) := by
      field_simp [hM.ne']
    rw [hrew_l, hrew_r, neg_le_neg_iff]
    have hpos_mat : 0 < M * (a * t) := by positivity
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)

/-- **Theorem 3(b) (unconditional unified symmetric lower-tail concentration)**: for every
measurable $(M, a, b)$ self-bounding function $f$ with measurable coordinate infima and every
$t > 0$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t) \leq
  \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) +
    (\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; a \;\mathrm{else}\; 2/3) t}\right),$$
which matches Theorem 3(b) verbatim ($\exp(-\frac{1}{M}\frac{t^2}{2(a\mathbb{E}[Z]+b)+at})$) for
all $a \geq 1/3$ and all $t > 0$. -/
theorem measureReal_sub_integral_le_neg
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i))
    {t : ℝ} (ht : 0 < t) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(1 / M) *
        (t ^ 2 / (2 * (a * E_Z + b) + (if 1 / 3 ≤ a then a else 2 / 3) * t))) := by
  by_cases ha_ge : 1 / 3 ≤ a
  · simp only [ha_ge, ↓reduceIte]
    exact measureReal_sub_integral_le_neg_of_third_le μ hf hf_meas hg_meas ha_ge ht
  · simp only [ha_ge, ↓reduceIte]
    exact measureReal_sub_integral_le_neg_subGamma_third μ hf hf_meas hg_meas ht

/-- **Theorem 4(b) (unconditional unified improved lower-tail concentration)**: for every
measurable $(M, a, b)$ self-bounding function $f$ with measurable coordinate infima and every
$0 < t \leq \mathbb{E}[Z]$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \leq -t) \leq
  \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) +
    (\mathrm{if}\; 1/3 \leq a \;\mathrm{then}\; \delta(a, M)_- \;\mathrm{else}\; 2/3) t}\right),$$
which simplifies identically to
$\exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + \delta(a, M)_- t}\right)$
for all $a \geq 1/3$ (where $\delta(a, M)_- = 0$). -/
theorem measureReal_sub_integral_le_neg_deltaMinus
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ ∫ y, f y ∂(Measure.pi μ)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | f x - E_Z ≤ -t} ≤
      Real.exp (-(1 / M) *
        (t ^ 2 / (2 * (a * E_Z + b) + (if 1 / 3 ≤ a then deltaMinus a M else 2 / 3) * t))) := by
  by_cases ha_ge : 1 / 3 ≤ a
  · simp only [ha_ge, ↓reduceIte]
    exact measureReal_sub_integral_le_neg_deltaMinus_of_third_le μ hf hf_meas hg_meas ha_ge ht0 ht1
  · simp only [ha_ge, ↓reduceIte]
    exact measureReal_sub_integral_le_neg_subGamma_third μ hf hf_meas hg_meas ht0

end ImprovedLowerTail

/-! ### 4. Remark 2 and Remark 6 Sharpened Upper-Tail Bounds -/

section SharpenedUpperTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]

private lemma measureReal_sub_integral_ge_le_sub_third_of_lt_lamStarPos
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i)) (ha : 1 / 3 < a)
    {t : ℝ} (ht : 0 < t)
    (hopt_lt :
      let P : Measure (∀ i, α i) := Measure.pi μ
      let E_Z : ℝ := ∫ y, f y ∂P
      lamStarUpper M (a - 1 / 3) (a * E_Z + b) t <
        min (lamStarPos M a) (2 / (M * (a - 1 / 3)))) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + (a - 1 / 3) * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha' : 0 < a - 1 / 3 := by linarith
  have hv_nn : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg' μ hf hf_meas
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hae_sub := ae_sub_integral_eq_zero_of_mul_integral_add_b_eq_zero μ hf hf_meas
      (by linarith) hv0.symm
    have hsub_null : P {x | t ≤ f x - E_Z} = 0 :=
      measure_mono_null (fun x (hx : t ≤ f x - E_Z) ↦ show f x - E_Z ≠ 0 by intro h0; linarith)
        hae_sub
    simp [measureReal_def, hsub_null, Real.exp_nonneg]
  · let lam : ℝ := lamStarUpper M (a - 1 / 3) (a * E_Z + b) t
    have hlam_pos : 0 < lam := lamStarUpper_pos hM ha'.le hv_pos ht
    have hR_pos : 0 < min (lamStarPos M a) (2 / (M * (a - 1 / 3))) :=
      lt_min (lamStarPos_pos hM ha) (div_pos two_pos (mul_pos hM ha'))
    have hcomp := boucheron_comparison_Ico μ hf hf_meas hg_meas hR_pos
      (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha hs.1 hs.2).1)
      (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha hs.1 hs.2).2.1)
      (fun s hs ↦ (cond1_deltaPlus_sub_third hM ha hs.1 hs.2).2.2)
      lam ⟨hlam_pos.le, hopt_lt⟩
    let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (lam * (f x - E_Z))
    have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
    have hg_int : Integrable g P := by
      have heq : g = fun x ↦ Real.exp (-lam * E_Z) * Real.exp (lam * f x) := by
        ext x; dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hf.integrable_exp_mul_of_measurable hf_meas P lam).const_mul _
    have hsub : {x | t ≤ f x - E_Z} ⊆ {x | Real.exp (lam * t) ≤ g x} := by
      intro x (hx : t ≤ f x - E_Z)
      dsimp only [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_pos.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (lam * t))
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := mgf_pos hg_int
    rw [cgf] at hcomp
    have hint_le : ∫ x, g x ∂P ≤
        Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) := by
      calc ∫ x, g x ∂P
          = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
        _ ≤ Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) :=
            Real.exp_le_exp.mpr hcomp
    have hmeas_le : P.real {x | t ≤ f x - E_Z} ≤
        Real.exp (-(t * lam - (a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam)) := by
      have h1 : Real.exp (lam * t) * P.real {x | t ≤ f x - E_Z} ≤
          Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
          (hmarkov.trans hint_le)
      have h2 : P.real {x | t ≤ f x - E_Z} ≤
          Real.exp (-(lam * t)) *
            Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(lam * t)))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      refine h2.trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    have hexp_ge := t_mul_lamStarUpper_sub_cgf_ge hM ha'.le hv_pos ht
    dsimp only [scaledSubGammaCGF] at hmeas_le
    refine hmeas_le.trans ((Real.exp_le_exp.mpr (neg_le_neg hexp_ge)).trans_eq ?_)
    congr 1
    field_simp [hM.ne']

/-- **Remark 2 sharpened upper-tail bound**: for $0 < M < 1/2$, $a > 1/3$, and
$0 < t \leq \mathrm{tDeltaUpper}(M, a, a \mathbb{E}[Z] + b)$, the scale coefficient $\delta(a, M)_+$
strengthens from $a$ to $a - 1/3$:
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + (a - 1/3) t}\right).$$ -/
theorem measureReal_sub_integral_ge_le_of_le_tDeltaUpper
    {f : (∀ i, α i) → ℝ} {M a b : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i))
    (hM2 : M < 1 / 2) (ha : 1 / 3 < a) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ tDeltaUpper M a (a * ∫ y, f y ∂(Measure.pi μ) + b)) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + (a - 1 / 3) * t))) := by
  intro P E_Z
  have hM1 : 0 < M := hf.nonneg_params.1
  have hv_nn : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg' μ hf hf_meas
  have _ := tDeltaUpper_nonneg hM1 hM2 ha hv_nn
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · exact measureReal_sub_integral_ge_le_sub_third_of_lt_lamStarPos μ hf hf_meas hg_meas ha ht0
      (by
        have ht1' : t ≤ tDeltaUpper M a (a * E_Z + b) := ht1
        rw [hv0.symm, tDeltaUpper_apply, zero_div, zero_mul] at ht1'
        linarith)
  · exact measureReal_sub_integral_ge_le_sub_third_of_lt_lamStarPos μ hf hf_meas hg_meas ha ht0
      ((cond2_deltaPlus_sub_third hM1 ha hv_pos ht0).2)

/-- **Remark 6 numerical-interval upper-tail bound**: if $a > 1/3$ and Condition 1 holds for
$\gamma = a - 1/3$ on $[0, \tilde{\lambda})$ with $\tilde{\lambda} > 0$, then whenever either
$1 - \frac{\tilde{\lambda}}{2}(a - 1/3) M \leq 0$ (for all $t > 0$) or
$t < \mathrm{tNumericalUpper}(M, a, a \mathbb{E}[Z] + b, \tilde{\lambda})$,
$$\mathbb{P}(Z - \mathbb{E}[Z] \geq t)
  \leq \exp\left(-\frac{1}{M}\frac{t^2}{2(a \mathbb{E}[Z] + b) + (a - 1/3) t}\right).$$ -/
theorem measureReal_sub_integral_ge_le_of_numerical
    {f : (∀ i, α i) → ℝ} {M a b lamTilde : ℝ}
    (hf : IsScaledSelfBounding f M a b) (hf_meas : Measurable f)
    (hg_meas : ∀ i, Measurable (coordInf f i))
    (ha : 1 / 3 < a) (hlam : 0 < lamTilde)
    (hcond1 : ∀ s ∈ Ico 0 lamTilde,
      M * (a - 1 / 3) * s ≠ 2 ∧
        0 < denomParam M a (a - 1 / 3) s ∧
        psi (-s * M) ≤ rhoParam M a (a - 1 / 3) s)
    {t : ℝ} (ht0 : 0 < t)
    (ht_reg :
      1 - (lamTilde / 2) * (a - 1 / 3) * M ≤ 0 ∨
        t < tNumericalUpper M a (a * ∫ y, f y ∂(Measure.pi μ) + b) lamTilde) :
    let P : Measure (∀ i, α i) := Measure.pi μ
    let E_Z : ℝ := ∫ y, f y ∂P
    P.real {x | t ≤ f x - E_Z} ≤
      Real.exp (-(1 / M) * (t ^ 2 / (2 * (a * E_Z + b) + (a - 1 / 3) * t))) := by
  intro P E_Z
  have hM : 0 < M := hf.nonneg_params.1
  have ha' : 0 < a - 1 / 3 := by linarith
  have hv_nn : 0 ≤ a * E_Z + b := a_mul_integral_add_b_nonneg' μ hf hf_meas
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · have hae_sub := ae_sub_integral_eq_zero_of_mul_integral_add_b_eq_zero μ hf hf_meas
      (by linarith) hv0.symm
    have hsub_null : P {x | t ≤ f x - E_Z} = 0 :=
      measure_mono_null (fun x (hx : t ≤ f x - E_Z) ↦ show f x - E_Z ≠ 0 by intro h0; linarith)
        hae_sub
    simp [measureReal_def, hsub_null, Real.exp_nonneg]
  · let lam : ℝ := lamStarUpper M (a - 1 / 3) (a * E_Z + b) t
    have hlam_pos : 0 < lam := lamStarUpper_pos hM ha'.le hv_pos ht0
    have hlam_lt : lam < lamTilde := by
      rcases le_or_gt (1 - (lamTilde / 2) * (a - 1 / 3) * M) 0 with hnp | hone
      · exact lamStarUpper_lt_of_nonpos hM ha hv_pos ht0.le hnp
      · have ht_lt : t < tNumericalUpper M a (a * E_Z + b) lamTilde :=
          ht_reg.resolve_left (not_le.mpr hone)
        exact lamStarUpper_lt_of_le_tNumericalUpper hM ha hv_pos ht0 hone ht_lt
    have hcomp := boucheron_comparison_Ico μ hf hf_meas hg_meas hlam
      (fun s hs ↦ (hcond1 s hs).1)
      (fun s hs ↦ (hcond1 s hs).2.1)
      (fun s hs ↦ (hcond1 s hs).2.2)
      lam ⟨hlam_pos.le, hlam_lt⟩
    let g : (∀ i, α i) → ℝ := fun x ↦ Real.exp (lam * (f x - E_Z))
    have hg_nn : 0 ≤ᵐ[P] g := ae_of_all _ fun x ↦ Real.exp_nonneg _
    have hg_int : Integrable g P := by
      have heq : g = fun x ↦ Real.exp (-lam * E_Z) * Real.exp (lam * f x) := by
        ext x; dsimp only [g]; rw [← Real.exp_add]; congr 1; ring
      rw [heq]; exact (hf.integrable_exp_mul_of_measurable hf_meas P lam).const_mul _
    have hsub : {x | t ≤ f x - E_Z} ⊆ {x | Real.exp (lam * t) ≤ g x} := by
      intro x (hx : t ≤ f x - E_Z)
      dsimp only [g]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam_pos.le)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hg_nn hg_int (Real.exp (lam * t))
    have hmgf_pos : 0 < mgf (fun x ↦ f x - E_Z) P lam := mgf_pos hg_int
    rw [cgf] at hcomp
    have hint_le : ∫ x, g x ∂P ≤
        Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) := by
      calc ∫ x, g x ∂P
          = Real.exp (Real.log (mgf (fun x ↦ f x - E_Z) P lam)) := (Real.exp_log hmgf_pos).symm
        _ ≤ Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) :=
            Real.exp_le_exp.mpr hcomp
    have hmeas_le : P.real {x | t ≤ f x - E_Z} ≤
        Real.exp (-(t * lam - (a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam)) := by
      have h1 : Real.exp (lam * t) * P.real {x | t ≤ f x - E_Z} ≤
          Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
          (hmarkov.trans hint_le)
      have h2 : P.real {x | t ≤ f x - E_Z} ≤
          Real.exp (-(lam * t)) *
            Real.exp ((a * E_Z + b) * scaledSubGammaCGF M (a - 1 / 3) lam) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-(lam * t)))
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
        exact hmul
      refine h2.trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring
    have hexp_ge := t_mul_lamStarUpper_sub_cgf_ge hM ha'.le hv_pos ht0
    dsimp only [scaledSubGammaCGF] at hmeas_le
    refine hmeas_le.trans ((Real.exp_le_exp.mpr (neg_le_neg hexp_ge)).trans_eq ?_)
    congr 1
    field_simp [hM.ne']

end SharpenedUpperTail

/-- Concrete instantiation of Theorem 3(b) on `twoBoolSum` (`M = 3 / 2, a = 1, b = 0`) under the
fair Bernoulli product measure on `Fin 2 → Bool`. -/
theorem measureReal_twoBoolSum_sub_integral_le_neg {t : ℝ} (ht : 0 < t) :
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Measure.fairCoinBool
    let E_Z : ℝ := ∫ y, twoBoolSum y ∂P
    P.real {x | twoBoolSum x - E_Z ≤ -t} ≤
      Real.exp (-(2 / 3 : ℝ) * (t ^ 2 / (2 * E_Z + t))) := by
  have h := measureReal_sub_integral_le_neg (fun _ : Fin 2 ↦ Measure.fairCoinBool)
    isScaledSelfBounding_twoBoolSum Measurable.of_discrete
    (fun _ ↦ Measurable.of_discrete) ht
  simp only [show (1 / 3 : ℝ) ≤ 1 by norm_num, ↓reduceIte] at h
  refine h.trans_eq ?_
  congr 1
  ring

end Papers.arxiv_2509_22375
