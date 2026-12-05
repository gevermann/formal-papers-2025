module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Jerry George, Rodrigo Veiga, Nicolas
   Macris, "Analysis of Diffusion Models for Manifold Data", arXiv:2502.04339 (v1),
   https://arxiv.org/abs/2502.04339, DOI: https://doi.org/10.1109/ISIT63088.2025.11195641.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04339.Model
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Moments.Variance

/-!
# Empirical Partition Decomposition, KL Divergence Dominance, and Orthogonal Invariance

This module formalizes Section 4.1 (`main.tex:243–276`) of George, Veiga, and Macris
(`arXiv:2502.04339v1`):

- **Empirical partition decomposition** (`main.tex:247–257`): separation of the empirical
  diffused density `P_t^e(x)` around a sample `x_1` into the single-sample basin term `Z_1(t)` and
  remaining-sample partition sum `Z_2(t) = Z_2^+(t) + Z_2^-(t)`, plus the finite-`d` REM balance
  condition `remBalance_iff`.
- **Forward component measure and strict KL divergence inequality** (`main.tex:260–272`):
  probability measure `forwardComponentMeasure` (`P_t^±`), positivity, continuity, mutual
  absolute continuity `P_t^+ ≪ P_t^-`, strict positivity of `klDiv P_t^+ P_t^-`, and strict
  cross-entropy dominance `E_{P_t^+}[log P_t^-] < E_{P_t^+}[log P_t^+]`.
- **Orthogonal rotation invariance** (`main.tex:274`): explicit Householder reflection
  `Submodule.reflection` mapping `m 1_p` (`m = ‖μ_+‖ / √p`) to `μ_+`, transforming
  `P_t^±(x; F, μ)` into `P_t^±(x; F R, m 1_p)`.

## Source correspondence

- `main.tex` (Section 4.1, lines 243–276).
-/

public section

noncomputable section

open MeasureTheory Real Finset
open scoped NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2502_04339

section DensityHelpers

theorem gaussianVecDensity_pos {k : ℕ} (μ : Fin k → ℝ) {v : ℝ} (hv : 0 < v)
    (x : Fin k → ℝ) : 0 < gaussianVecDensity μ v x := by
  rw [gaussianVecDensity_def]; positivity

theorem gaussianVecDensity_le_const {k : ℕ} (μ : Fin k → ℝ) {v : ℝ} (hv : 0 < v)
    (x : Fin k → ℝ) : gaussianVecDensity μ v x ≤ (2 * Real.pi * v) ^ (-(k : ℝ) / 2) := by
  rw [gaussianVecDensity_def]
  have hexp : Real.exp (-((∑ i : Fin k, (x i - μ i) ^ 2) / (2 * v))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : 0 ≤ (2 * Real.pi * v) ^ (-(k : ℝ) / 2) := by positivity
  simpa using mul_le_mul_of_nonneg_left hexp hc

theorem gaussianVecDensity_measurable {k : ℕ} (μ : Fin k → ℝ) (v : ℝ) :
    Measurable (gaussianVecDensity μ v) := by
  rw [show gaussianVecDensity μ v = fun x : Fin k → ℝ ↦ (2 * Real.pi * v) ^ (-(k : ℝ) / 2) *
    Real.exp (-((∑ i : Fin k, (x i - μ i) ^ 2) / (2 * v))) from
    funext (gaussianVecDensity_def μ v)]
  fun_prop

theorem integrable_gaussianVecDensity {k : ℕ} (μ : Fin k → ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (gaussianVecDensity μ v) := by
  rw [show gaussianVecDensity μ v = fun x : Fin k → ℝ ↦
    ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (μ i) ⟨v, hv.le⟩ (x i) from
    funext (gaussianVecDensity_eq_prod_gaussianPDFReal μ hv)]
  exact Integrable.fintype_prod fun i ↦
    ProbabilityTheory.integrable_gaussianPDFReal (μ i) ⟨v, hv.le⟩

theorem integral_gaussianVecDensity {k : ℕ} (μ : Fin k → ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ x : Fin k → ℝ, gaussianVecDensity μ v x = 1 := by
  have hvv : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0 := fun h ↦ hv.ne' (congrArg Subtype.val h)
  rw [show gaussianVecDensity μ v = fun x : Fin k → ℝ ↦
      ∏ i : Fin k, ProbabilityTheory.gaussianPDFReal (μ i) ⟨v, hv.le⟩ (x i) from
      funext (gaussianVecDensity_eq_prod_gaussianPDFReal μ hv),
    integral_fintype_prod_volume_eq_prod]
  simp [ProbabilityTheory.integral_gaussianPDFReal_eq_one _ hvv]

theorem latentComponentDensity_pos {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ ξ : Fin p → ℝ) :
    0 < latentComponentDensity ρ μ ξ := by
  rw [latentComponentDensity_def]; exact gaussianVecDensity_pos μ hρ ξ

theorem latentComponentDensity_measurable {p : ℕ} (ρ : ℝ) (μ : Fin p → ℝ) :
    Measurable (latentComponentDensity ρ μ) := by
  rw [show latentComponentDensity ρ μ = gaussianVecDensity μ ρ from
    funext (latentComponentDensity_def ρ μ)]
  exact gaussianVecDensity_measurable μ ρ

theorem integrable_latentComponentDensity {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) :
    Integrable (latentComponentDensity ρ μ) := by
  rw [show latentComponentDensity ρ μ = gaussianVecDensity μ ρ from
    funext (latentComponentDensity_def ρ μ)]
  exact integrable_gaussianVecDensity μ hρ

theorem integral_latentComponentDensity {p : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) :
    ∫ ξ : Fin p → ℝ, latentComponentDensity ρ μ ξ = 1 := by
  rw [show latentComponentDensity ρ μ = gaussianVecDensity μ ρ from
    funext (latentComponentDensity_def ρ μ)]
  exact integral_gaussianVecDensity μ hρ

private theorem integral_gaussianReal_sq (m : ℝ) {v : ℝ≥0} :
    ∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal m v = m ^ 2 + (v : ℝ) := by
  have hvar : (v : ℝ) = (∫ x : ℝ, x ^ 2 ∂ProbabilityTheory.gaussianReal m v) - m ^ 2 := by
    simpa [ProbabilityTheory.variance_fun_id_gaussianReal,
      ProbabilityTheory.integral_id_gaussianReal] using
      ProbabilityTheory.variance_eq_sub (ProbabilityTheory.memLp_id_gaussianReal (μ := m) 2)
  linarith

private theorem measurable_manifoldEmbed {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable (manifoldEmbed F φ) := by
  refine measurable_pi_iff.mpr fun j ↦ hφ.comp ?_
  simp only [Matrix.mulVec, dotProduct]; fun_prop

theorem measurable_tiltedQuad {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) :
    Measurable (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
      (∑ j : Fin d, (q.1 j - ouSignalScale t * manifoldEmbed F φ q.2 j) ^ 2) /
        (2 * ouNoiseVar t)) :=
  Measurable.div_const (Finset.measurable_sum Finset.univ fun j _ ↦
    (((measurable_pi_apply j).comp measurable_fst).sub
      (measurable_const.mul ((measurable_pi_apply j).comp
        ((measurable_manifoldEmbed F hφ).comp measurable_snd)))).pow_const 2) _

theorem measurable_tiltedQuad_slice {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) (x : Fin d → ℝ) :
    Measurable (fun ξ : Fin p → ℝ ↦
      (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
        (2 * ouNoiseVar t)) :=
  Measurable.div_const (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.sub (measurable_const.mul
      ((measurable_pi_apply j).comp (measurable_manifoldEmbed F hφ)))).pow_const 2) _

private theorem measurable_forwardIntegrand {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) :
    Measurable (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
      latentComponentDensity ρ μ q.2 *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ q.2 j)
          (ouNoiseVar t) q.1) := by
  rw [show (fun q : (Fin d → ℝ) × (Fin p → ℝ) ↦
      latentComponentDensity ρ μ q.2 *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ q.2 j)
          (ouNoiseVar t) q.1) = fun q ↦ latentComponentDensity ρ μ q.2 *
      ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ j : Fin d, (q.1 j - ouSignalScale t * manifoldEmbed F φ q.2 j) ^ 2) /
          (2 * ouNoiseVar t)))) from funext fun _ ↦ by rw [gaussianVecDensity_def]]
  exact ((latentComponentDensity_measurable ρ μ).comp measurable_snd).mul
    (measurable_const.mul (Real.measurable_exp.comp (measurable_tiltedQuad F hφ t).neg))

private theorem integrable_forwardSlice {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    Integrable (fun ξ : Fin p → ℝ ↦
      latentComponentDensity ρ μ ξ *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
          (ouNoiseVar t) x) := by
  have hh := ouNoiseVar_pos ht
  let c : ℝ := (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)
  refine Integrable.mono' ((integrable_latentComponentDensity hρ μ).const_mul c)
    ((measurable_forwardIntegrand F hφ ρ μ t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  filter_upwards with ξ
  have hq0 := (latentComponentDensity_pos hρ μ ξ).le
  have hg0 := (gaussianVecDensity_pos (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) hh x).le
  rw [Real.norm_of_nonneg (mul_nonneg hq0 hg0)]
  exact (mul_le_mul_of_nonneg_left (gaussianVecDensity_le_const _ hh x) hq0).trans_eq (mul_comm _ c)

private theorem integrable_and_integral_sum_finset {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (F : ι → α → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, F i x) μ ∧
      ∫ x, (∑ i ∈ s, F i x) ∂μ = ∑ i ∈ s, ∫ x, F i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hFa : Integrable (F a) μ := hF a (Finset.mem_insert_self a s)
    obtain ⟨hsum_int, hsum_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact ⟨hFa.add hsum_int, by rw [integral_add hFa hsum_int, hsum_eq, Finset.sum_insert ha]⟩

theorem integrable_and_integral_sum_sq_mul_gaussianVecDensity {k : ℕ} (v : ℝ)
    (hv : 0 < v) :
    Integrable (fun y : Fin k → ℝ ↦ (∑ j : Fin k, y j ^ 2) * gaussianVecDensity 0 v y) ∧
      ∫ y : Fin k → ℝ, (∑ j : Fin k, y j ^ 2) * gaussianVecDensity 0 v y = (k : ℝ) * v := by
  let vv : ℝ≥0 := ⟨v, hv.le⟩
  have hv0 : vv ≠ 0 := fun h ↦ hv.ne' (congrArg Subtype.val h)
  classical
  let g := ProbabilityTheory.gaussianPDFReal 0 vv
  let f : Fin k → Fin k → ℝ → ℝ := fun j i u ↦ if i = j then u ^ 2 * g u else g u
  have hfactor : ∀ (j : Fin k) (y : Fin k → ℝ),
      y j ^ 2 * ∏ i : Fin k, g (y i) = ∏ i : Fin k, f j i (y i) := fun j y ↦ by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ f j i (y i)) (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ g (y i)) (Finset.mem_univ j), ← mul_assoc]
    simp only [f, ↓reduceIte]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦
      (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)).symm
  have hsq_int : Integrable (fun u : ℝ ↦ u ^ 2 * g u) := by
    have hmem := ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := vv) 2
    have hint := (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv0,
      ProbabilityTheory.gaussianPDF_def] at hint
    exact ((integrable_withDensity_iff
      (by fun_prop : Measurable (ProbabilityTheory.gaussianPDFReal 0 vv)).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hint).congr
      (Filter.Eventually.of_forall fun u ↦ by
        simp [g, ENNReal.toReal_ofReal (ProbabilityTheory.gaussianPDFReal_nonneg 0 vv u)])
  have hint_j : ∀ j : Fin k, Integrable (fun y : Fin k → ℝ ↦ ∏ i : Fin k, f j i (y i)) :=
    fun j ↦ Integrable.fintype_prod fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa [f] using hsq_int
      · simpa [f, hij] using ProbabilityTheory.integrable_gaussianPDFReal 0 vv
  rw [show (fun y : Fin k → ℝ ↦ (∑ j : Fin k, y j ^ 2) * gaussianVecDensity 0 v y) =
    fun y : Fin k → ℝ ↦ ∑ j : Fin k, ∏ i : Fin k, f j i (y i) from by
      ext y; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [gaussianVecDensity_eq_prod_gaussianPDFReal 0 hv y]; exact hfactor j y]
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_sum_finset volume Finset.univ _ fun j _ ↦ hint_j j
  refine ⟨hsum_int, hsum_eq.trans ?_⟩
  have hterm : ∀ j : Fin k, ∫ y : Fin k → ℝ, ∏ i : Fin k, f j i (y i) = v := fun j ↦ by
    rw [integral_fintype_prod_volume_eq_prod,
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∫ u : ℝ, f j i u) (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, (∫ u : ℝ, f j i u) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [show f j i = g from funext fun u ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
        exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 hv0
    rw [hrest, mul_one]; simp only [f, ↓reduceIte, g]
    have h := integral_gaussianReal_sq 0 (v := vv)
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv0] at h
    simp only [smul_eq_mul, zero_pow (by decide : 2 ≠ 0), zero_add, vv] at h
    calc (∫ u : ℝ, u ^ 2 * ProbabilityTheory.gaussianPDFReal 0 vv u)
        = ∫ u : ℝ, ProbabilityTheory.gaussianPDFReal 0 vv u * u ^ 2 :=
          integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _)
      _ = v := h
  simp [hterm]

theorem sum_sq_embed_bounds_of_bdd {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (φ : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hφ_C : ∀ u, |φ u| ≤ C) (t : ℝ)
    (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 ≤
      2 * (∑ j : Fin d, x j ^ 2) + 2 * (ouSignalScale t ^ 2 * d * C ^ 2)) ∧
    ((∑ j : Fin d, x j ^ 2) / 2 - ouSignalScale t ^ 2 * d * C ^ 2 ≤
      ∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) := by
  have hnorm_phi : ∑ j : Fin d, (ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 ≤
      ouSignalScale t ^ 2 * d * C ^ 2 := by
    calc ∑ j : Fin d, (ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2
        ≤ ∑ _j : Fin d, ouSignalScale t ^ 2 * C ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmj : |manifoldEmbed F φ ξ j| ≤ C := by rw [manifoldEmbed_apply]; exact hφ_C _
          have h2 : (manifoldEmbed F φ ξ j) ^ 2 ≤ C ^ 2 := by
            nlinarith [sq_abs (manifoldEmbed F φ ξ j), abs_nonneg (manifoldEmbed F φ ξ j)]
          nlinarith [sq_nonneg (ouSignalScale t),
            show (ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 =
              ouSignalScale t ^ 2 * (manifoldEmbed F φ ξ j) ^ 2 by ring]
      _ = ouSignalScale t ^ 2 * d * C ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨?_, ?_⟩
  · have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ show
        (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 ≤
          2 * x j ^ 2 + 2 * (ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 by
      nlinarith [sq_nonneg (x j + ouSignalScale t * manifoldEmbed F φ ξ j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1; linarith
  · have h1 := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ show
        x j ^ 2 ≤ 2 * (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 +
          2 * (ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2 by
      nlinarith [sq_nonneg (x j - 2 * ouSignalScale t * manifoldEmbed F φ ξ j)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1; linarith

private theorem gaussianVecDensity_embed_le_gauss {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ u, |φ u| ≤ C)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x ≤
      (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
          ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t))) := by
  have hh := ouNoiseVar_pos ht
  rw [gaussianVecDensity_def]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have hb := (sum_sq_embed_bounds_of_bdd F φ hC hφ_bdd t x ξ).2
  have hrw : ((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
      ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) * (2 * ouNoiseVar t) =
      (∑ j : Fin d, x j ^ 2) / 2 - ouSignalScale t ^ 2 * d * C ^ 2 := by
    field_simp [hh.ne']; ring
  linarith

private theorem forwardComponentDensity_bounds_of_bdd {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
          ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t))
      ≤ forwardComponentDensity F φ ρ μ t x ∧
    forwardComponentDensity F φ ρ μ t x ≤
      (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
          ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t))) := by
  have hh := ouNoiseVar_pos ht
  have hint := integrable_forwardSlice F hφ_meas hρ μ ht x
  let c1 := (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
    Real.exp (-((∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
      ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t))
  let c2 := (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
    Real.exp (-((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
      ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)))
  constructor
  · have h1 := integral_mono ((integrable_latentComponentDensity hρ μ).mul_const c1) hint fun ξ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (latentComponentDensity_pos hρ μ ξ).le
      dsimp only [c1]; rw [gaussianVecDensity_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have hb := (sum_sq_embed_bounds_of_bdd F φ hC hφ_bdd t x ξ).1
      have hrw : ((∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
          ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t) * (2 * ouNoiseVar t) =
          2 * (∑ j : Fin d, x j ^ 2) + 2 * (ouSignalScale t ^ 2 * d * C ^ 2) := by
        field_simp [hh.ne']
      linarith
    rwa [integral_mul_const, integral_latentComponentDensity hρ μ, one_mul] at h1
  · have h2 := integral_mono hint ((integrable_latentComponentDensity hρ μ).mul_const c2) fun ξ ↦
      mul_le_mul_of_nonneg_left (gaussianVecDensity_embed_le_gauss F φ hC hφ_bdd ht x ξ)
        (latentComponentDensity_pos hρ μ ξ).le
    rwa [integral_mul_const, integral_latentComponentDensity hρ μ, one_mul] at h2

theorem forwardComponentDensity_le_gauss {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {C : ℝ} (hC : 0 ≤ C) (hφ_bdd : ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    forwardComponentDensity F φ ρ μ t x ≤
      (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
        Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) *
        Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * (2 * ouNoiseVar t)))) := by
  refine (forwardComponentDensity_bounds_of_bdd F hφ_meas hC hφ_bdd hρ μ ht x).2.trans_eq ?_
  have he : -((∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) -
      ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) =
      ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t) +
      -((∑ j : Fin d, x j ^ 2) / (2 * (2 * ouNoiseVar t))) := by ring
  rw [he, Real.exp_add]; ring

theorem integrable_quad_mul_exp_neg_div {d : ℕ} (v A B : ℝ) (hv : 0 < v) :
    Integrable (fun x : Fin d → ℝ ↦
      (A + B * ∑ j : Fin d, x j ^ 2) * Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * v)))) := by
  have heq : (fun x : Fin d → ℝ ↦
      (A + B * ∑ j : Fin d, x j ^ 2) * Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * v)))) =
      fun x : Fin d → ℝ ↦
        (A * (2 * Real.pi * v) ^ ((d : ℝ) / 2)) * gaussianVecDensity 0 v x +
          (B * (2 * Real.pi * v) ^ ((d : ℝ) / 2)) *
            ((∑ j : Fin d, x j ^ 2) * gaussianVecDensity 0 v x) := by
    ext x; rw [gaussianVecDensity_def]
    have hpow : (2 * Real.pi * v) ^ ((d : ℝ) / 2) * (2 * Real.pi * v) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    simp only [Pi.zero_apply, sub_zero]
    calc (A + B * ∑ j : Fin d, x j ^ 2) * Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * v)))
        = (A + B * ∑ j : Fin d, x j ^ 2) * (((2 * Real.pi * v) ^ ((d : ℝ) / 2) *
            (2 * Real.pi * v) ^ (-(d : ℝ) / 2)) *
              Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * v)))) := by rw [hpow, one_mul]
      _ = _ := by ring
  rw [heq]
  exact ((integrable_gaussianVecDensity 0 hv).const_mul _).add
    ((integrable_and_integral_sum_sq_mul_gaussianVecDensity v hv).1.const_mul _)

theorem tiltedQuad_bounds_of_bdd {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    (φ : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hφ_C : ∀ u, |φ u| ≤ C) {t : ℝ} (ht : 0 < t)
    (x : Fin d → ℝ) (ξ : Fin p → ℝ) :
    0 ≤ (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t) ∧
      (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t) ≤
        (∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
          ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t := by
  have hh := ouNoiseVar_pos ht
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hb := (sum_sq_embed_bounds_of_bdd F φ hC hφ_C t x ξ).1
  have hrw : ((∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
      ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t) * (2 * ouNoiseVar t) =
      2 * (∑ j : Fin d, x j ^ 2) + 2 * (ouSignalScale t ^ 2 * d * C ^ 2) := by
    field_simp [hh.ne']
  linarith

theorem integrable_tilted_weighted {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) {C : ℝ} (hC : 0 ≤ C) (hφ_C : ∀ u, |φ u| ≤ C)
    {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ) {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (x : Fin d → ℝ) :
    Integrable (fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ *
        Real.exp (-r * ((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t)))) ∧
      Integrable (fun ξ : Fin p → ℝ ↦ latentComponentDensity ρ μ ξ *
        ((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t)) *
        Real.exp (-r * ((∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) /
          (2 * ouNoiseVar t)))) := by
  let Q : (Fin p → ℝ) → ℝ := fun ξ ↦
    (∑ j : Fin d, (x j - ouSignalScale t * manifoldEmbed F φ ξ j) ^ 2) / (2 * ouNoiseVar t)
  let Qmax : ℝ := (∑ j : Fin d, x j ^ 2) / ouNoiseVar t +
    ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t
  have hQ_meas : Measurable Q := measurable_tiltedQuad_slice F hφ_meas t x
  have hQ_bnd : ∀ ξ, 0 ≤ Q ξ ∧ Q ξ ≤ Qmax :=
    fun ξ ↦ tiltedQuad_bounds_of_bdd F φ hC hφ_C ht x ξ
  have hexp1 : ∀ ξ, Real.exp (-r * Q ξ) ≤ 1 := fun ξ ↦
    Real.exp_le_one_iff.mpr (by nlinarith [(hQ_bnd ξ).1])
  refine ⟨?_, ?_⟩
  · refine Integrable.mono' (integrable_latentComponentDensity hρ μ)
      ((latentComponentDensity_measurable ρ μ).mul
        (Real.measurable_exp.comp (hQ_meas.const_mul (-r)))).aestronglyMeasurable ?_
    filter_upwards with ξ
    have hq0 := (latentComponentDensity_pos hρ μ ξ).le
    rw [Real.norm_of_nonneg (mul_nonneg hq0 (Real.exp_pos _).le)]
    simpa using mul_le_mul_of_nonneg_left (hexp1 ξ) hq0
  · refine Integrable.mono' ((integrable_latentComponentDensity hρ μ).const_mul Qmax)
      (((latentComponentDensity_measurable ρ μ).mul hQ_meas).mul
        (Real.measurable_exp.comp (hQ_meas.const_mul (-r)))).aestronglyMeasurable ?_
    filter_upwards with ξ
    have hq0 := (latentComponentDensity_pos hρ μ ξ).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq0 (hQ_bnd ξ).1) (Real.exp_pos _).le)]
    calc latentComponentDensity ρ μ ξ * Q ξ * Real.exp (-r * Q ξ)
        ≤ latentComponentDensity ρ μ ξ * Qmax * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hQ_bnd ξ).2 hq0) (hexp1 ξ) (Real.exp_pos _).le
            (mul_nonneg hq0 ((hQ_bnd ξ).1.trans (hQ_bnd ξ).2))
      _ = Qmax * latentComponentDensity ρ μ ξ := by ring

end DensityHelpers

section EmpiricalPartition

/-- Basin term `Z_1(t) = exp(-‖z‖² / 2)` from the single data point `x_1` (`main.tex:248–251`). -/
@[expose] def remFirstTerm {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  Real.exp (-((∑ j : Fin d, z j ^ 2) / 2))

/-- Unfolding lemma for `remFirstTerm`. -/
theorem remFirstTerm_def {d : ℕ} (z : Fin d → ℝ) :
    remFirstTerm z = Real.exp (-((∑ j : Fin d, z j ^ 2) / 2)) := rfl

/-- Partition sum `Z_2(t) = ∑_i exp(-‖x - a_t x_i‖² / (2 h_t))` over remaining samples
(`main.tex:248–251`). -/
@[expose] def remRestTerm {d n : ℕ} (xs : Fin n → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-((∑ j : Fin d, (x j - ouSignalScale t * xs i j) ^ 2) /
    (2 * ouNoiseVar t)))

/-- Unfolding lemma for `remRestTerm`. -/
theorem remRestTerm_def {d n : ℕ} (xs : Fin n → Fin d → ℝ) (t : ℝ) (x : Fin d → ℝ) :
    remRestTerm xs t x = ∑ i : Fin n,
      Real.exp (-((∑ j : Fin d, (x j - ouSignalScale t * xs i j) ^ 2) /
        (2 * ouNoiseVar t))) := rfl

/-- Exact REM decomposition `P_t^e(x) = n⁻¹ (2π h_t)^{-d/2} (Z_1(t) + Z_2(t))` around sample
`x_1 = xs 0` at `x = a_t xs 0 + √h_t z` (`main.tex:248–251`). -/
theorem empiricalForwardDensity_split {d n : ℕ} (xs : Fin (n + 1) → Fin d → ℝ)
    {t : ℝ} (ht : 0 < t) (z x : Fin d → ℝ)
    (hx : ∀ j : Fin d, x j = ouSignalScale t * xs 0 j + Real.sqrt (ouNoiseVar t) * z j) :
    empiricalForwardDensity xs t x =
      ((n + 1 : ℝ)⁻¹ * (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2)) *
        (remFirstTerm z + remRestTerm (fun i : Fin n ↦ xs i.succ) t x) := by
  have hh_pos := ouNoiseVar_pos ht
  rw [empiricalForwardDensity_def, remFirstTerm_def, remRestTerm_def]
  simp only [gaussianVecDensity_def]
  rw [← Finset.mul_sum, Fin.sum_univ_succ]
  have h0 : Real.exp (-((∑ j : Fin d, (x j - ouSignalScale t * xs 0 j) ^ 2) /
      (2 * ouNoiseVar t))) = Real.exp (-((∑ j : Fin d, z j ^ 2) / 2)) := by
    congr 2
    have hsq : ∑ j : Fin d, (x j - ouSignalScale t * xs 0 j) ^ 2 =
        ouNoiseVar t * ∑ j : Fin d, z j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hx j]
      have hs : (ouSignalScale t * xs 0 j + Real.sqrt (ouNoiseVar t) * z j -
          ouSignalScale t * xs 0 j) ^ 2 = (Real.sqrt (ouNoiseVar t)) ^ 2 * z j ^ 2 := by ring
      rw [hs, Real.sq_sqrt hh_pos.le]
    rw [hsq]; field_simp [hh_pos.ne']
  rw [h0]; push_cast; ring

/-- Splitting `Z_2(t) = Z_2^+(t) + Z_2^-(t)` across positive and negative class samples indexed
by a partition equivalence `Fin n₁ ⊕ Fin n₂ ≃ Fin n` (`main.tex:254`). -/
theorem remRestTerm_split {d n n₁ n₂ : ℕ} (xs : Fin n → Fin d → ℝ)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (t : ℝ) (x : Fin d → ℝ) :
    remRestTerm xs t x =
      remRestTerm (fun i : Fin n₁ ↦ xs (e (.inl i))) t x +
        remRestTerm (fun i : Fin n₂ ↦ xs (e (.inr i))) t x := by
  simp only [remRestTerm_def]; rw [← Equiv.sum_comp e, Fintype.sum_sum_type]

/-- When `‖z‖² = d`, the single-sample basin term satisfies `Z_1(t) = exp(-d / 2)`
(`main.tex:254`). -/
theorem remFirstTerm_eq_exp_neg_half_dim {d : ℕ} {z : Fin d → ℝ}
    (hz : ∑ j : Fin d, z j ^ 2 = d) :
    remFirstTerm z = Real.exp (-(d : ℝ) / 2) := by
  rw [remFirstTerm_def, hz, neg_div]

/-- Finite-`d` REM balance `exp(-d / 2) = (1 / 2) exp(d f_2)` holds if and only if
`f_2 = -1/2 + (log 2) / d` (`main.tex:256–257`). -/
theorem remBalance_iff {d : ℕ} (hd : 0 < d) (f₂ : ℝ) :
    Real.exp (-(d : ℝ) / 2) = (1 / 2 : ℝ) * Real.exp ((d : ℝ) * f₂) ↔
      f₂ = -(1 / 2 : ℝ) + Real.log 2 / d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hlog : (1 / 2 : ℝ) * Real.exp ((d : ℝ) * f₂) = Real.exp ((d : ℝ) * f₂ - Real.log 2) := by
    rw [Real.exp_sub, Real.exp_log zero_lt_two]; ring
  rw [hlog, Real.exp_eq_exp]
  constructor <;> intro h
  · have h1 : (d : ℝ) * f₂ = -(d : ℝ) / 2 + Real.log 2 := by linarith
    calc f₂ = ((d : ℝ) * f₂) / d := by field_simp [hd_ne]
      _ = (-(d : ℝ) / 2 + Real.log 2) / d := by rw [h1]
      _ = -(1 / 2 : ℝ) + Real.log 2 / d := by field_simp [hd_ne]
  · rw [h]; field_simp [hd_ne]; ring

end EmpiricalPartition

section ComponentMeasureAndKL

/-- Forward diffused probability measure `P_t^±` on ambient space `ℝ^d` with Lebesgue density
`forwardComponentDensity F φ ρ μ t` (`main.tex:261`). -/
@[expose] def forwardComponentMeasure {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (forwardComponentDensity F φ ρ μ t x))

/-- Unfolding lemma for `forwardComponentMeasure`. -/
theorem forwardComponentMeasure_def {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ)
    (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) :
    forwardComponentMeasure F φ ρ μ t =
      volume.withDensity (fun x ↦ ENNReal.ofReal (forwardComponentDensity F φ ρ μ t x)) := rfl

/-- The forward component density `P_t^±(x)` is strictly positive everywhere when `φ` is
measurable, `ρ > 0`, and `t > 0`. -/
theorem forwardComponentDensity_pos {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) (x : Fin d → ℝ) :
    0 < forwardComponentDensity F φ ρ μ t x := by
  have hh := ouNoiseVar_pos ht
  rw [forwardComponentDensity_def, integral_pos_iff_support_of_nonneg]
  · have hsupp : Function.support (fun ξ : Fin p → ℝ ↦
        latentComponentDensity ρ μ ξ *
          gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
            (ouNoiseVar t) x) = Set.univ := by
      ext ξ; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (mul_pos (latentComponentDensity_pos hρ μ ξ) (gaussianVecDensity_pos _ hh x)).ne'
    rw [hsupp]; exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  · exact fun ξ ↦ mul_nonneg (latentComponentDensity_pos hρ μ ξ).le
      (gaussianVecDensity_pos _ hh x).le
  · exact integrable_forwardSlice F hφ hρ μ ht x

/-- The forward component density `P_t^±` is continuous on `ℝ^d` whenever `φ` is measurable,
`ρ > 0`, and `t > 0`. -/
theorem forwardComponentDensity_continuous {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Continuous (forwardComponentDensity F φ ρ μ t) := by
  have hh := ouNoiseVar_pos ht
  refine continuous_of_dominated (F := fun x ξ ↦ latentComponentDensity ρ μ ξ *
      gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x)
    (bound := fun ξ ↦ (2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
      latentComponentDensity ρ μ ξ) ?_ ?_ ((integrable_latentComponentDensity hρ μ).const_mul _) ?_
  · intro x
    exact ((measurable_forwardIntegrand F hφ ρ μ t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · intro x; filter_upwards with ξ
    have hq0 := (latentComponentDensity_pos hρ μ ξ).le
    have hg0 := (gaussianVecDensity_pos (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) hh x).le
    rw [Real.norm_of_nonneg (mul_nonneg hq0 hg0)]
    exact (mul_le_mul_of_nonneg_left (gaussianVecDensity_le_const _ hh x) hq0).trans_eq
      (mul_comm _ _)
  · filter_upwards with ξ; simp only [gaussianVecDensity_def]; fun_prop

/-- Measurability of `forwardComponentDensity F φ ρ μ t` when `φ` is measurable, `ρ > 0`, and
`t > 0`. -/
theorem forwardComponentDensity_measurable {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Measurable (forwardComponentDensity F φ ρ μ t) :=
  (forwardComponentDensity_continuous F hφ hρ μ ht).measurable

/-- `forwardComponentMeasure F φ ρ μ t` is a probability measure on `ℝ^d` whenever `φ` is
measurable, `ρ > 0`, and `t > 0`. -/
theorem isProbabilityMeasure_forwardComponentMeasure {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (forwardComponentMeasure F φ ρ μ t) := by
  have hh := ouNoiseVar_pos ht
  refine ⟨?_⟩
  rw [forwardComponentMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq : ∀ x : Fin d → ℝ, ENNReal.ofReal (forwardComponentDensity F φ ρ μ t x) =
      ∫⁻ ξ : Fin p → ℝ, ENNReal.ofReal (latentComponentDensity ρ μ ξ *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j)
          (ouNoiseVar t) x) := fun x ↦ by
    rw [forwardComponentDensity_def,
      ofReal_integral_eq_lintegral_ofReal (integrable_forwardSlice F hφ hρ μ ht x)]
    exact Filter.Eventually.of_forall fun ξ ↦
      mul_nonneg (latentComponentDensity_pos hρ μ ξ).le (gaussianVecDensity_pos _ hh x).le
  simp_rw [heq]
  rw [lintegral_lintegral_swap (measurable_forwardIntegrand F hφ ρ μ t).ennreal_ofReal.aemeasurable]
  have hinner : ∀ ξ : Fin p → ℝ,
      (∫⁻ x : Fin d → ℝ, ENNReal.ofReal (latentComponentDensity ρ μ ξ *
        gaussianVecDensity (fun j ↦ ouSignalScale t * manifoldEmbed F φ ξ j) (ouNoiseVar t) x)) =
        ENNReal.ofReal (latentComponentDensity ρ μ ξ) := fun ξ ↦ by
    simp_rw [fun x ↦ ENNReal.ofReal_mul (latentComponentDensity_pos hρ μ ξ).le]
    rw [lintegral_const_mul _ (gaussianVecDensity_measurable _ _).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianVecDensity _ hh)
        (Filter.Eventually.of_forall fun x ↦ (gaussianVecDensity_pos _ hh x).le),
      integral_gaussianVecDensity _ hh, ENNReal.ofReal_one, mul_one]
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_latentComponentDensity hρ μ)
    (Filter.Eventually.of_forall fun ξ ↦ (latentComponentDensity_pos hρ μ ξ).le),
    integral_latentComponentDensity hρ μ, ENNReal.ofReal_one]

/-- Mutual absolute continuity of component measures `P_t^+ ≪ P_t^-` whenever `φ` is measurable,
`ρ > 0`, and `t > 0`. -/
theorem forwardComponentMeasure_absolutelyContinuous {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    forwardComponentMeasure F φ ρ μPos t ≪ forwardComponentMeasure F φ ρ μNeg t := by
  refine (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    (forwardComponentDensity_measurable F hφ hρ μNeg ht).ennreal_ofReal.aemeasurable ?_)
  filter_upwards with x
  exact (ENNReal.ofReal_pos.mpr (forwardComponentDensity_pos F hφ hρ μNeg ht x)).ne'

/-- Two forward component measures differ if and only if their densities differ at some point. -/
theorem forwardComponentMeasure_ne_iff {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    forwardComponentMeasure F φ ρ μPos t ≠ forwardComponentMeasure F φ ρ μNeg t ↔
      forwardComponentDensity F φ ρ μPos t ≠ forwardComponentDensity F φ ρ μNeg t := by
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ by simp [forwardComponentMeasure_def, h]⟩
  have h1 := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    (forwardComponentDensity_measurable F hφ hρ μPos ht).ennreal_ofReal
  have h2 := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    (forwardComponentDensity_measurable F hφ hρ μNeg ht).ennreal_ofReal
  have h_ae : forwardComponentDensity F φ ρ μPos t =ᵐ[volume]
      forwardComponentDensity F φ ρ μNeg t := by
    filter_upwards [h1, h2] with x hx1 hx2
    have hxq : (volume.withDensity fun y ↦
        ENNReal.ofReal (forwardComponentDensity F φ ρ μPos t y)).rnDeriv volume x =
      (volume.withDensity fun y ↦
        ENNReal.ofReal (forwardComponentDensity F φ ρ μNeg t y)).rnDeriv volume x := by
      rw [← forwardComponentMeasure_def, ← forwardComponentMeasure_def, h]
    rw [hx1, hx2] at hxq
    exact (ENNReal.ofReal_eq_ofReal_iff (forwardComponentDensity_pos F hφ hρ μPos ht x).le
      (forwardComponentDensity_pos F hφ hρ μNeg ht x).le).mp hxq
  exact (Continuous.ae_eq_iff_eq volume (forwardComponentDensity_continuous F hφ hρ μPos ht)
    (forwardComponentDensity_continuous F hφ hρ μNeg ht)).mp h_ae

private theorem llr_forwardComponentMeasure_ae_eq {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    MeasureTheory.llr (forwardComponentMeasure F φ ρ μPos t)
        (forwardComponentMeasure F φ ρ μNeg t) =ᵐ[forwardComponentMeasure F φ ρ μPos t]
      fun x ↦ Real.log (forwardComponentDensity F φ ρ μPos t x) -
        Real.log (forwardComponentDensity F φ ρ μNeg t x) := by
  have := isProbabilityMeasure_forwardComponentMeasure F hφ hρ μPos ht
  have h_right := Measure.rnDeriv_withDensity_right (forwardComponentMeasure F φ ρ μPos t)
    (volume : Measure (Fin d → ℝ))
    (forwardComponentDensity_measurable F hφ hρ μNeg ht).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun x ↦
      (ENNReal.ofReal_pos.mpr (forwardComponentDensity_pos F hφ hρ μNeg ht x)).ne')
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have h_left := Measure.rnDeriv_withDensity (volume : Measure (Fin d → ℝ))
    (forwardComponentDensity_measurable F hφ hρ μPos ht).ennreal_ofReal
  have h_rn : (forwardComponentMeasure F φ ρ μPos t).rnDeriv
      (forwardComponentMeasure F φ ρ μNeg t) =ᵐ[volume]
      fun x ↦ (ENNReal.ofReal (forwardComponentDensity F φ ρ μNeg t x))⁻¹ *
        ENNReal.ofReal (forwardComponentDensity F φ ρ μPos t x) := by
    filter_upwards [h_right, h_left] with x hrx hlx
    change (volume.withDensity
        fun y ↦ ENNReal.ofReal (forwardComponentDensity F φ ρ μPos t y)).rnDeriv
      (volume.withDensity
        fun y ↦ ENNReal.ofReal (forwardComponentDensity F φ ρ μNeg t y)) x = _
    rw [← forwardComponentMeasure_def, hrx, forwardComponentMeasure_def, hlx]
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le h_rn] with x hx
  have hp := forwardComponentDensity_pos F hφ hρ μPos ht x
  have hn := forwardComponentDensity_pos F hφ hρ μNeg ht x
  simp only [MeasureTheory.llr_def]
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hn.le, inv_mul_eq_div,
    Real.log_div hp.ne' hn.ne']

/-- Strict positivity of the Kullback–Leibler divergence `klDiv P_t^+ P_t^- > 0` whenever `P_t^+`
and `P_t^-` have distinct densities (`main.tex:270–272`). -/
theorem klDiv_forwardComponentMeasure_pos {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hne : forwardComponentDensity F φ ρ μPos t ≠ forwardComponentDensity F φ ρ μNeg t)
    (hInt : Integrable (MeasureTheory.llr (forwardComponentMeasure F φ ρ μPos t)
      (forwardComponentMeasure F φ ρ μNeg t)) (forwardComponentMeasure F φ ρ μPos t)) :
    0 < (InformationTheory.klDiv (forwardComponentMeasure F φ ρ μPos t)
      (forwardComponentMeasure F φ ρ μNeg t)).toReal := by
  have := isProbabilityMeasure_forwardComponentMeasure F hφ hρ μPos ht
  have := isProbabilityMeasure_forwardComponentMeasure F hφ hρ μNeg ht
  have h_ac := forwardComponentMeasure_absolutelyContinuous F hφ hρ μPos μNeg ht
  have h_ne := (forwardComponentMeasure_ne_iff F hφ hρ μPos μNeg ht).mpr hne
  exact ENNReal.toReal_pos (fun h0 ↦ h_ne ((InformationTheory.klDiv_eq_zero_iff).mp h0))
    (InformationTheory.klDiv_ne_top h_ac hInt)

/-- Strict cross-entropy inequality `E_{P_t^+}[log P_t^-] < E_{P_t^+}[log P_t^+]` (`main.tex:271`)
deduced from KL divergence positivity. -/
theorem integral_log_forwardComponentDensity_lt {d p : ℕ} (F : Matrix (Fin d) (Fin p) ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hne : forwardComponentDensity F φ ρ μPos t ≠ forwardComponentDensity F φ ρ μNeg t)
    (hIntPos : Integrable (fun x ↦ Real.log (forwardComponentDensity F φ ρ μPos t x))
      (forwardComponentMeasure F φ ρ μPos t))
    (hIntNeg : Integrable (fun x ↦ Real.log (forwardComponentDensity F φ ρ μNeg t x))
      (forwardComponentMeasure F φ ρ μPos t)) :
    (∫ x, Real.log (forwardComponentDensity F φ ρ μNeg t x)
        ∂forwardComponentMeasure F φ ρ μPos t) <
      ∫ x, Real.log (forwardComponentDensity F φ ρ μPos t x)
        ∂forwardComponentMeasure F φ ρ μPos t := by
  have := isProbabilityMeasure_forwardComponentMeasure F hφ hρ μPos ht
  have := isProbabilityMeasure_forwardComponentMeasure F hφ hρ μNeg ht
  have h_ac := forwardComponentMeasure_absolutelyContinuous F hφ hρ μPos μNeg ht
  have h_llr := llr_forwardComponentMeasure_ae_eq F hφ hρ μPos μNeg ht
  have hInt := (integrable_congr h_llr).mpr (hIntPos.sub hIntNeg)
  have hpos := klDiv_forwardComponentMeasure_pos F hφ hρ μPos μNeg ht hne hInt
  have huniv : forwardComponentMeasure F φ ρ μPos t Set.univ =
      forwardComponentMeasure F φ ρ μNeg t Set.univ := by simp [measure_univ]
  rw [InformationTheory.toReal_klDiv_of_measure_eq h_ac huniv, integral_congr_ae h_llr,
    integral_sub hIntPos hIntNeg] at hpos
  linarith

/-- For bounded measurable activation `φ`, `log P_t^±` is integrable with respect to `P_t^+`. -/
theorem integrable_log_forwardComponentDensity_of_bdd {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (μ₁ μ₂ : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x ↦ Real.log (forwardComponentDensity F φ ρ μ₂ t x))
      (forwardComponentMeasure F φ ρ μ₁ t) := by
  rcases hφ_bdd with ⟨C0, hC0⟩
  let C := max C0 0
  have hC : 0 ≤ C := le_max_right _ _
  have hφ_C : ∀ u, |φ u| ≤ C := fun u ↦ (hC0 u).trans (le_max_left _ _)
  have hh := ouNoiseVar_pos ht
  let L0 := Real.log ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2))
  let B0 := ouSignalScale t ^ 2 * d * C ^ 2 / ouNoiseVar t
  have hmeas_d1 := forwardComponentDensity_measurable F hφ_meas hρ μ₁ ht
  have hmeas_d2 := forwardComponentDensity_measurable F hφ_meas hρ μ₂ ht
  rw [forwardComponentMeasure_def, integrable_withDensity_iff hmeas_d1.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom := (integrable_quad_mul_exp_neg_div (d := d) (2 * ouNoiseVar t)
    (|L0| + B0) (ouNoiseVar t)⁻¹ (by positivity)).const_mul
    ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
      Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)))
  refine Integrable.mono' hdom (((Real.measurable_log.comp hmeas_d2).mul
    (ENNReal.measurable_toReal.comp hmeas_d1.ennreal_ofReal)).aestronglyMeasurable) ?_
  filter_upwards with x
  have hb2 := forwardComponentDensity_bounds_of_bdd F hφ_meas hC hφ_C hρ μ₂ ht x
  have hpos1 := forwardComponentDensity_pos F hφ_meas hρ μ₁ ht x
  have hpos2 := forwardComponentDensity_pos F hφ_meas hρ μ₂ ht x
  rw [ENNReal.toReal_ofReal hpos1.le, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos1.le]
  have hlog_bnd : |Real.log (forwardComponentDensity F φ ρ μ₂ t x)| ≤
      |L0| + B0 + (∑ j : Fin d, x j ^ 2) / ouNoiseVar t := by
    have hlo := Real.log_le_log (by positivity) hb2.1
    have hhi := Real.log_le_log hpos2 hb2.2
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlo hhi
    have hB0 : ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t) ≤ B0 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h3 : 0 ≤ (∑ j : Fin d, x j ^ 2) / (4 * ouNoiseVar t) := by positivity
    have h4 : 0 ≤ (∑ j : Fin d, x j ^ 2) / ouNoiseVar t := by positivity
    exact abs_le.mpr ⟨by linarith [neg_abs_le L0], by linarith [le_abs_self L0, hB0]⟩
  calc |Real.log (forwardComponentDensity F φ ρ μ₂ t x)| * forwardComponentDensity F φ ρ μ₁ t x
      ≤ (|L0| + B0 + (∑ j : Fin d, x j ^ 2) / ouNoiseVar t) *
          ((2 * Real.pi * ouNoiseVar t) ^ (-(d : ℝ) / 2) *
            Real.exp (ouSignalScale t ^ 2 * d * C ^ 2 / (2 * ouNoiseVar t)) *
            Real.exp (-((∑ j : Fin d, x j ^ 2) / (2 * (2 * ouNoiseVar t))))) :=
          mul_le_mul hlog_bnd (forwardComponentDensity_le_gauss F hφ_meas hC hφ_C hρ μ₁ ht x)
            hpos1.le (by positivity)
    _ = _ := by simp only [div_eq_mul_inv]; ring

/-- Unconditional strict cross-entropy inequality `E_{P_t^+}[log P_t^-] < E_{P_t^+}[log P_t^+]`
for bounded measurable activations (`main.tex:271`). -/
theorem integral_log_forwardComponentDensity_lt_of_bdd {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_bdd : ∃ C : ℝ, ∀ u, |φ u| ≤ C) {ρ : ℝ} (hρ : 0 < ρ) (μPos μNeg : Fin p → ℝ)
    {t : ℝ} (ht : 0 < t)
    (hne : forwardComponentDensity F φ ρ μPos t ≠ forwardComponentDensity F φ ρ μNeg t) :
    (∫ x, Real.log (forwardComponentDensity F φ ρ μNeg t x)
        ∂forwardComponentMeasure F φ ρ μPos t) <
      ∫ x, Real.log (forwardComponentDensity F φ ρ μPos t x)
        ∂forwardComponentMeasure F φ ρ μPos t :=
  integral_log_forwardComponentDensity_lt F hφ_meas hρ μPos μNeg ht hne
    (integrable_log_forwardComponentDensity_of_bdd F hφ_meas hφ_bdd hρ μPos μPos ht)
    (integrable_log_forwardComponentDensity_of_bdd F hφ_meas hφ_bdd hρ μPos μNeg ht)

end ComponentMeasureAndKL

section OrthogonalInvariance

/-- Constant vector `m 1_p ∈ ℝ^p` with every coordinate equal to `m` (`main.tex:274`). -/
@[expose] def equalCoordVec (p : ℕ) (m : ℝ) : Fin p → ℝ := fun _ ↦ m

/-- Unfolding lemma for `equalCoordVec`. -/
@[simp]
theorem equalCoordVec_apply (p : ℕ) (m : ℝ) (k : Fin p) :
    equalCoordVec p m k = m := rfl

/-- Explicit orthogonal matrix `R` (constructed via `Submodule.reflection` across
`(ℝ ∙ (v - w))ᗮ`) mapping `equalCoordVec p m` to `μ`, where `m = ‖μ‖ / √p` (`main.tex:274`). -/
theorem exists_orthogonal_rotation_to_equalCoordVec {p : ℕ} (hp : 0 < p) (μ : Fin p → ℝ) :
    let m := Real.sqrt ((∑ k : Fin p, μ k ^ 2) / p)
    ∃ R : Matrix (Fin p) (Fin p) ℝ,
      R * Rᵀ = 1 ∧ Rᵀ * R = 1 ∧ R.mulVec (equalCoordVec p m) = μ := by
  intro m
  let v : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (equalCoordVec p m)
  let w : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 μ
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hnorm_sq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [v, w, equalCoordVec_apply]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sq_sqrt (by positivity)]
    field_simp [hp_ne]
  have hnorm : ‖v‖ = ‖w‖ := by nlinarith [norm_nonneg v, norm_nonneg w]
  let U : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    Submodule.reflection (ℝ ∙ (v - w))ᗮ
  let R : Matrix (Fin p) (Fin p) ℝ := Matrix.toEuclideanLin.symm U.toLinearMap
  have hR_lin : R.toEuclideanLin = U.toLinearMap := Matrix.toEuclideanLin.apply_symm_apply _
  have hU_adj : U.toLinearMap.adjoint = U.symm.toLinearMap := by
    symm
    refine (LinearMap.eq_adjoint_iff U.symm.toLinearMap U.toLinearMap).mpr fun x y ↦ ?_
    calc ⟪U.symm.toLinearMap x, y⟫ = ⟪U (U.symm x), U y⟫ := (U.inner_map_map _ _).symm
      _ = ⟪x, U y⟫ := by simp
  have hRT_lin : Rᵀ.toEuclideanLin = U.symm.toLinearMap := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hR_lin, hU_adj]
  have hR1 : R * Rᵀ = 1 := Matrix.toEuclideanLin.injective (by
    rw [Matrix.toLpLin_mul, hR_lin, hRT_lin, Matrix.toLpLin_one]; ext x; simp)
  have hR2 : Rᵀ * R = 1 := Matrix.toEuclideanLin.injective (by
    rw [Matrix.toLpLin_mul, hR_lin, hRT_lin, Matrix.toLpLin_one]; ext x; simp)
  have hR_mul : R.mulVec (equalCoordVec p m) = μ := by
    ext i
    have hv_eq : R.toEuclideanLin v = w := by rw [hR_lin]; exact Submodule.reflection_sub hnorm
    simpa [v, w, Matrix.toLpLin_apply] using
      congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z i) hv_eq
  exact ⟨R, hR1, hR2, hR_mul⟩

/-- Orthogonal change of variables inside `forwardComponentDensity`: if `Rᵀ * R = 1` and
`R μ' = μ`, then `P_t^±(x; F, μ) = P_t^±(x; F R, μ')` (`main.tex:274`). -/
theorem forwardComponentDensity_eq_mul_orthogonal {d p : ℕ}
    (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ)
    (x : Fin d → ℝ) {R : Matrix (Fin p) (Fin p) ℝ} (hR : Rᵀ * R = 1)
    {μ' : Fin p → ℝ} (hμ' : R.mulVec μ' = μ) :
    forwardComponentDensity F φ ρ μ t x =
      forwardComponentDensity (F * R) φ ρ μ' t x := by
  have hR1 : R * Rᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin p))).mpr hR
  let fLin : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) := R.toEuclideanLin
  let gLin : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) := Rᵀ.toEuclideanLin
  have hisom : ∀ u : EuclideanSpace ℝ (Fin p), ‖fLin u‖ = ‖u‖ := fun u ↦ by
    have hsq : ‖fLin u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      calc ⟪fLin u, fLin u⟫ = ⟪fLin.adjoint (fLin u), u⟫ :=
            (LinearMap.adjoint_inner_left fLin u (fLin u)).symm
        _ = ⟪(Matrix.toLpLin 2 2 Rᵀ ∘ₗ Matrix.toLpLin 2 2 R) u, u⟫ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint R]; rfl
        _ = ⟪Matrix.toLpLin 2 2 (Rᵀ * R) u, u⟫ := by rw [Matrix.toLpLin_mul]
        _ = ⟪u, u⟫ := by rw [hR, Matrix.toLpLin_one]; rfl
    nlinarith [norm_nonneg (fLin u), norm_nonneg u]
  let e : EuclideanSpace ℝ (Fin p) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toLinearEquiv := LinearEquiv.ofLinearMap fLin gLin
        (by change Matrix.toLpLin 2 2 R ∘ₗ Matrix.toLpLin 2 2 Rᵀ = LinearMap.id
            rw [← Matrix.toLpLin_mul, hR1, Matrix.toLpLin_one])
        (by change Matrix.toLpLin 2 2 Rᵀ ∘ₗ Matrix.toLpLin 2 2 R = LinearMap.id
            rw [← Matrix.toLpLin_mul, hR, Matrix.toLpLin_one])
      norm_map' := hisom }
  let T : (Fin p → ℝ) ≃ᵐ (Fin p → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin p → ℝ)).trans
      (e.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm)
  have hmp : MeasurePreserving T volume volume :=
    (PiLp.volume_preserving_ofLp (Fin p)).comp
      (e.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin p)))
  rw [forwardComponentDensity_def, forwardComponentDensity_def, ← hmp.integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  have hT : T η = R.mulVec η := by
    ext i; change (fLin (WithLp.toLp 2 η)).ofLp i = (R.mulVec η) i
    simp [fLin, Matrix.toLpLin_apply]
  rw [hT]
  have hlat : latentComponentDensity ρ μ (R.mulVec η) = latentComponentDensity ρ μ' η := by
    rw [latentComponentDensity_def, latentComponentDensity_def,
      gaussianVecDensity_def, gaussianVecDensity_def]
    congr 2
    have hvec : R.mulVec η - μ = R.mulVec (η - μ') := by rw [Matrix.mulVec_sub, hμ']
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) (hisom (WithLp.toLp 2 (η - μ')))
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hsq
    have hlhs : ∑ k : Fin p, (R.mulVec η k - μ k) ^ 2 =
        ∑ k : Fin p, (fLin (WithLp.toLp 2 (η - μ')) k) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        simpa [fLin, Matrix.toLpLin_apply] using congrArg (fun r : ℝ ↦ r ^ 2) (congrFun hvec k)
    have hsq' : (∑ k : Fin p, (fLin (WithLp.toLp 2 (η - μ')) k) ^ 2) =
        ∑ k : Fin p, (η k - μ' k) ^ 2 := by simpa [map_sub] using hsq
    rw [hlhs, hsq']
  have hemb : manifoldEmbed F φ (R.mulVec η) = manifoldEmbed (F * R) φ η := by
    ext j; simp [manifoldEmbed_apply, Matrix.mulVec_mulVec]
  rw [hlat, hemb]

/-- Orthogonal rotation invariance reducing an arbitrary component center `μ ∈ ℝ^p` (`p > 0`)
to the uniform center `m 1_p` with `m = ‖μ‖ / √p` (`main.tex:274`). -/
theorem forwardComponentDensity_rotation_to_equalCoordVec {d p : ℕ} (hp : 0 < p)
    (F : Matrix (Fin d) (Fin p) ℝ) (φ : ℝ → ℝ) (ρ : ℝ) (μ : Fin p → ℝ) (t : ℝ) :
    let m := Real.sqrt ((∑ k : Fin p, μ k ^ 2) / p)
    ∃ R : Matrix (Fin p) (Fin p) ℝ,
      R * Rᵀ = 1 ∧ Rᵀ * R = 1 ∧ R.mulVec (equalCoordVec p m) = μ ∧
        ∀ x : Fin d → ℝ,
          forwardComponentDensity F φ ρ μ t x =
            forwardComponentDensity (F * R) φ ρ (equalCoordVec p m) t x := by
  intro m
  rcases exists_orthogonal_rotation_to_equalCoordVec hp μ with ⟨R, hR1, hR2, hμ⟩
  exact ⟨R, hR1, hR2, hμ, fun x ↦
    forwardComponentDensity_eq_mul_orthogonal F φ ρ μ t x hR2 hμ⟩

end OrthogonalInvariance

end Papers.arxiv_2502_04339
