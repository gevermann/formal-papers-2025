module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Birke, Tim Greger, "Bias Reduction
   for nonparametric Estimators applied to functional Data Analysis", arXiv:2511.16389 (v1),
   https://arxiv.org/abs/2511.16389. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16389.GeneralBiasReduction
public import Papers.arxiv_2511_16389.SmallBallMoments
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration

/-!
# Kernel-Weight Representation and Law-of-Total-Variance Decomposition

This module formalizes the effective sample kernel-weight representation of bias-reduced
functional estimators and the exact finite-sample law-of-total-variance decomposition under
conditional variance versions, forming the structural core for the asymptotic variance theorem
(compiled Theorem 3.8 / Appendix 3.7, `\label{TheoVar}`, proved in
`Papers.«arxiv-2511.16389».BiasReducedVarianceAsymptotics`) from Birke and Greger
(`arXiv:2511.16389v1`) in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2511.16389».biasReducedKernelWeight`: effective sample weight
  $G_k(\mathcal{X}_1, \dots, \mathcal{X}_n)$ of the bias-reduced functional estimator.
- `Papers.«arxiv-2511.16389».sum_g_mul_functionalKernelEst_eq_sum_weight`: representation
  $\sum_{i=1}^B g_i \widehat{m}_{\Phi, h_i}(\chi) = \sum_{k=1}^n G_k \Phi(Y_k)$.
- `Papers.«arxiv-2511.16389».variance_sum_weight_mul_eq`: exact finite-sample law-of-total-variance
  decomposition $\mathrm{Var}(\sum_{k=1}^n G_k \Phi(Y_k)) =
  \mathrm{Var}(\sum_{k=1}^n G_k m_\Phi(\mathcal{X}_k)) +
  n \, \mathbb{E}[G_1^2 D_\Phi(\mathcal{X}_1)]$.

## Source correspondence

From `biasreduct_check.2_eingereicht.tex` (`arXiv:2511.16389v1`):

- Section 3.1, Assumption $A_7$, compiled Theorem 3.8 (`TheoVar`, lines 455--470), and Appendix A.2
  (lines 790--820): `biasReducedKernelWeight`, `sum_g_mul_functionalKernelEst_eq_sum_weight`,
  `variance_sum_weight_mul_eq`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Asymptotics ENNReal NNReal

namespace Papers.arxiv_2511_16389

/-! ### 1. Effective Sample Kernel Weights -/

section KernelWeights

/-- Effective sample weight $G_k(\mathcal{X}_1, \dots, \mathcal{X}_n)$ of a bias-reduced
functional kernel estimator with bandwidth multipliers $C_i$, baseline bandwidth $h_0$, and
combination weights $g_i$ (guarded to $0$ on each bandwidth whose kernel sum vanishes). -/
@[expose] noncomputable def biasReducedKernelWeight {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (χ : E)
    (k : Fin n) (ω : Ω) : ℝ :=
  ∑ i : Fin B, g i *
    if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) = 0 then 0
    else K (‖X k ω - χ‖ / (C i * h₀)) / ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀))

/-- Unfolding lemma for `biasReducedKernelWeight`. -/
theorem biasReducedKernelWeight_def {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (χ : E) :
    biasReducedKernelWeight K C g h₀ n X χ = fun (k : Fin n) ω ↦ ∑ i : Fin B, g i *
      if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) = 0 then 0
      else K (‖X k ω - χ‖ / (C i * h₀)) / ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) := rfl

/-- Pointwise evaluation of `biasReducedKernelWeight`. -/
@[simp, grind =]
theorem biasReducedKernelWeight_apply {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (χ : E)
    (k : Fin n) (ω : Ω) :
    biasReducedKernelWeight K C g h₀ n X χ k ω = ∑ i : Fin B, g i *
      if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) = 0 then 0
      else K (‖X k ω - χ‖ / (C i * h₀)) / ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) := rfl

/-- Sample-sum representation $\sum_{i=1}^B g_i \widehat{m}_{\Phi, C_i h_0}(\chi) =
\sum_{k=1}^n G_k(\mathcal{X}_1, \dots, \mathcal{X}_n) \Phi(Y_k)$. -/
theorem sum_g_mul_functionalKernelEst_eq_sum_weight {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (Φ : ℝ → ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ) (χ : E) (ω : Ω) :
    (∑ i : Fin B, g i * functionalKernelEst K (C i * h₀) Φ n X Y χ ω) =
      ∑ k : Fin n, biasReducedKernelWeight K C g h₀ n X χ k ω * Φ (Y k ω) := by
  simp_rw [biasReducedKernelWeight_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [functionalKernelEst_eq_ite]
  split_ifs with h0
  · simp
  · rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Measurability of `biasReducedKernelWeight`. -/
theorem measurable_biasReducedKernelWeight {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {K : ℝ → ℝ} (hK : Measurable K) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    {X : ℕ → Ω → E} (hX : ∀ k, Measurable (X k)) (χ : E) (k : Fin n) :
    Measurable (biasReducedKernelWeight K C g h₀ n X χ k) := by
  rw [biasReducedKernelWeight_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_
  have hK_l : ∀ l : Fin n, Measurable (fun ω ↦ K (‖X l ω - χ‖ / (C i * h₀))) := fun l ↦
    hK.comp ((((continuous_sub_right χ).norm.measurable).comp (hX l)).div_const _)
  have hden : Measurable (fun ω ↦ ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀))) :=
    Finset.measurable_sum Finset.univ fun l _ ↦ hK_l l
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
    ((hK_l k).div hden)

/-- Pointwise bound $|G_k(\omega)| \le \sum_i |g_i|$ for `biasReducedKernelWeight`. -/
theorem abs_biasReducedKernelWeight_le {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : ∀ t, 0 ≤ K t) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (χ : E) (k : Fin n) (ω : Ω) :
    |biasReducedKernelWeight K C g h₀ n X χ k ω| ≤ ∑ i : Fin B, |g i| := by
  rw [biasReducedKernelWeight_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs with h0
  · simp
  · have hpos : 0 < ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hK _) (Ne.symm h0)
    rw [abs_of_nonneg (div_nonneg (hK _) hpos.le), div_le_one hpos]
    exact Finset.single_le_sum (f := fun l : Fin n ↦ K (‖X l ω - χ‖ / (C i * h₀)))
      (fun l _ ↦ hK _) (Finset.mem_univ k)

private lemma sum_abs_biasReducedKernelWeight_le {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : ∀ t, 0 ≤ K t) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ)
    (X : ℕ → Ω → E) (χ : E) (ω : Ω) :
    ∑ k : Fin n, |biasReducedKernelWeight K C g h₀ n X χ k ω| ≤ ∑ i : Fin B, |g i| := by
  have hle : ∀ k : Fin n, |biasReducedKernelWeight K C g h₀ n X χ k ω| ≤
      ∑ i : Fin B, |g i| *
        if ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) = 0 then 0
        else K (‖X k ω - χ‖ / (C i * h₀)) / ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) := fun k ↦ by
    rw [biasReducedKernelWeight_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    split_ifs with h0
    · simp
    · exact le_of_eq (abs_of_nonneg (div_nonneg (hK _) (Finset.sum_nonneg fun l _ ↦ hK _)))
  refine (Finset.sum_le_sum fun k _ ↦ hle k).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  split_ifs with h0
  · simp
  · rw [← Finset.sum_div, div_self h0]

private lemma sum_biasReducedKernelWeight_eq_sum_g {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (χ : E) (ω : Ω)
    (hne : ∀ i : Fin B, ∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀)) ≠ 0) :
    ∑ k : Fin n, biasReducedKernelWeight K C g h₀ n X χ k ω = ∑ i : Fin B, g i := by
  simp_rw [biasReducedKernelWeight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (hne i)]
  rw [← Finset.mul_sum, ← Finset.sum_div, div_self (hne i), mul_one]

/-- Vanishing of `biasReducedKernelWeight` outside the largest ball `‖X k ω - χ‖ ≤ Cmax * h₀`. -/
theorem biasReducedKernelWeight_eq_zero_of_gt {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) {C : Fin B → ℝ} (hC : ∀ i, 0 < C i)
    (g : Fin B → ℝ) {h₀ Cmax : ℝ} (hh₀ : 0 < h₀) (hCmax : ∀ i, C i ≤ Cmax)
    (n : ℕ) (X : ℕ → Ω → E) (χ : E) (k : Fin n) (ω : Ω)
    (hgt : Cmax * h₀ < ‖X k ω - χ‖) :
    biasReducedKernelWeight K C g h₀ n X χ k ω = 0 := by
  rw [biasReducedKernelWeight_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have h1 : 1 < ‖X k ω - χ‖ / (C i * h₀) := by
    rw [one_lt_div (mul_pos (hC i) hh₀)]
    exact (mul_le_mul_of_nonneg_right (hCmax i) hh₀.le).trans_lt hgt
  rw [hK.1 _ fun hm ↦ h1.not_ge hm.2, zero_div, ite_self, mul_zero]

end KernelWeights

/-! ### 2. Law of Total Variance Decomposition -/

section VarianceDecomposition

private lemma memLp_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    {f g : Ω → ℝ} {p : ℝ≥0∞} {M : ℝ} (hf : MemLp f p P) (hg : AEStronglyMeasurable g P)
    (hM : ∀ ω, |g ω| ≤ M) : MemLp (fun ω ↦ g ω * f ω) p P :=
  hf.of_le_mul (hg.mul hf.aestronglyMeasurable) (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM ω) (abs_nonneg _))

private lemma integral_mul_sub_condMean_eq_zero_single {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsFiniteMeasure P] {X₀ : Ω → E}
    {Y₀ : Ω → ℝ} {Φ : ℝ → ℝ} {mΦ f : E → ℝ} (hX₀ : Measurable X₀) (hf : Measurable f)
    (hcm : IsCondMeanVersion P X₀ (Φ ∘ Y₀) mΦ)
    (hint : Integrable (fun ω ↦ f (X₀ ω) * (Φ (Y₀ ω) - mΦ (X₀ ω))) P) :
    ∫ ω, f (X₀ ω) * (Φ (Y₀ ω) - mΦ (X₀ ω)) ∂P = 0 := by
  have hm : MeasurableSpace.comap X₀ inferInstance ≤ mΩ := hX₀.comap_le
  have hZ_int : Integrable (fun ω ↦ Φ (Y₀ ω) - mΦ (X₀ ω)) P := hcm.1.sub hcm.integrable_comp
  have hf_sm : StronglyMeasurable[MeasurableSpace.comap X₀ inferInstance] (fun ω ↦ f (X₀ ω)) :=
    hf.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  have hmul_int : Integrable (fun ω ↦ (Φ (Y₀ ω) - mΦ (X₀ ω)) * f (X₀ ω)) P :=
    hint.congr (.of_forall fun ω ↦ mul_comm _ _)
  rw [show (fun ω ↦ f (X₀ ω) * (Φ (Y₀ ω) - mΦ (X₀ ω))) =
      fun ω ↦ (Φ (Y₀ ω) - mΦ (X₀ ω)) * f (X₀ ω) from funext fun ω ↦ mul_comm _ _,
    ← integral_condExp hm]
  have hce_mΦ : P[mΦ ∘ X₀ | MeasurableSpace.comap X₀ inferInstance] = mΦ ∘ X₀ :=
    condExp_of_stronglyMeasurable hm
      (hcm.2.1.stronglyMeasurable.comp_measurable (measurable_iff_comap_le.mpr le_rfl))
      hcm.integrable_comp
  have hce_zero : P[Φ ∘ Y₀ - mΦ ∘ X₀ | MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hcm.1 hcm.integrable_comp (MeasurableSpace.comap X₀ inferInstance),
      hcm.2.2] with ω h1 h2
    dsimp only [Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, hce_mΦ, sub_self]
  have hce : P[(Φ ∘ Y₀ - mΦ ∘ X₀) * (f ∘ X₀) |
      MeasurableSpace.comap X₀ inferInstance] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_aestronglyMeasurable_right hf_sm.aestronglyMeasurable
      hmul_int hZ_int, hce_zero] with ω h1 h2
    have h1' : P[(Φ ∘ Y₀ - mΦ ∘ X₀) * (f ∘ X₀) | MeasurableSpace.comap X₀ inferInstance] ω =
        P[Φ ∘ Y₀ - mΦ ∘ X₀ | MeasurableSpace.comap X₀ inferInstance] ω * f (X₀ ω) := h1
    simp [h1', h2]
  rw [show (fun ω ↦ (Φ (Y₀ ω) - mΦ (X₀ ω)) * f (X₀ ω)) = (Φ ∘ Y₀ - mΦ ∘ X₀) * (f ∘ X₀) from rfl,
    integral_congr_ae hce]
  simp

private lemma integral_mul_sub_condMean_eq_zero {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {Φ : ℝ → ℝ} {mΦ : E → ℝ} (hΦ_meas : Measurable Φ)
    (hcm : IsCondMeanVersion P X₀ (Φ ∘ Y₀) mΦ) (hΦ_L2 : MemLp (Φ ∘ Y₀) 2 P)
    (k : Fin n) {H : E → (Finset.univ.erase k → E × ℝ) → ℝ}
    (hH_meas : Measurable (Function.uncurry H))
    (hW_L2 : MemLp (fun ω ↦ H (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω))) 2 P) :
    ∫ ω, H (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) *
      (Φ (Y k ω) - mΦ (X k ω)) ∂P = 0 := by
  let U₁ : Ω → E × ℝ := fun ω ↦ (X k ω, Y k ω)
  let U₂ : Ω → Finset.univ.erase k → E × ℝ := fun ω l ↦ (X l ω, Y l ω)
  have hU₁_meas : Measurable U₁ := (hX_meas k).prodMk (hY_meas k)
  have hU₂_meas : Measurable U₂ :=
    Measurable.of_eval fun l ↦ (hX_meas l).prodMk (hY_meas l)
  have hind_fin := (hindep.precomp Fin.val_injective).indepFun_finset
    ({k} : Finset (Fin n)) (Finset.univ.erase k) (Finset.disjoint_singleton_left.mpr (by simp))
    fun l ↦ (hX_meas l).prodMk (hY_meas l)
  have hU_indep : U₁ ⟂ᵢ[P] U₂ := by
    simpa only [U₁, U₂, Function.comp_def, id_eq] using
      hind_fin.comp (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) measurable_id
  let μ₁ : Measure (E × ℝ) := P.map U₁
  let μ₂ : Measure (Finset.univ.erase k → E × ℝ) := P.map U₂
  have hμ₁_eq : μ₁ = P.map (fun ω ↦ (X₀ ω, Y₀ ω)) := (hid k).map_eq
  have hmap_prod : P.map (fun ω ↦ (U₁ ω, U₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hU₁_meas.aemeasurable hU₂_meas.aemeasurable).mp hU_indep
  let Fp : (E × ℝ) × (Finset.univ.erase k → E × ℝ) → ℝ :=
    fun p ↦ H p.1.1 p.2 * (Φ p.1.2 - mΦ p.1.1)
  have hFp_meas : Measurable Fp :=
    (hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      ((hΦ_meas.comp (measurable_snd.comp measurable_fst)).sub
        (hcm.2.1.comp (measurable_fst.comp measurable_fst)))
  have hZ₀_L2 : MemLp (fun ω ↦ Φ (Y₀ ω) - mΦ (X₀ ω)) 2 P :=
    hΦ_L2.sub ((hΦ_L2.condExp one_le_two).ae_eq hcm.2.2)
  have hZk_L2 : MemLp (fun ω ↦ Φ (Y k ω) - mΦ (X k ω)) 2 P :=
    ((hid k).comp ((hΦ_meas.comp measurable_snd).sub
      (hcm.2.1.comp measurable_fst))).symm.memLp_snd hZ₀_L2
  have hprod_int_P : Integrable (fun ω ↦ Fp (U₁ ω, U₂ ω)) P := hW_L2.integrable_mul hZk_L2
  have hFp_int : Integrable Fp (μ₁.prod μ₂) :=
    hmap_prod ▸ (integrable_map_measure hFp_meas.aestronglyMeasurable
      (hU₁_meas.prodMk hU₂_meas).aemeasurable).mpr hprod_int_P
  rw [show (fun ω ↦ H (X k ω) (U₂ ω) * (Φ (Y k ω) - mΦ (X k ω))) =
      fun ω ↦ Fp (U₁ ω, U₂ ω) from rfl,
    ← integral_map (hU₁_meas.prodMk hU₂_meas).aemeasurable hFp_meas.aestronglyMeasurable,
    hmap_prod, integral_prod Fp hFp_int, integral_integral_swap hFp_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFp_int.prod_left_ae] with u₂ hu₂
  rw [hμ₁_eq] at hu₂ ⊢
  have hu₂_P : Integrable (fun ω ↦ H (X₀ ω) u₂ * (Φ (Y₀ ω) - mΦ (X₀ ω))) P :=
    (integrable_map_measure
      (hFp_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hX₀.prodMk hY₀).aemeasurable).mp hu₂
  rw [integral_map (hX₀.prodMk hY₀).aemeasurable (f := fun x : E × ℝ ↦ Fp (x, u₂))
    (hFp_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  exact integral_mul_sub_condMean_eq_zero_single hX₀
    (hH_meas.comp (measurable_id.prodMk measurable_const)) hcm hu₂_P

private lemma integral_sq_mul_sub_condMean_sq_eq {E Ω : Type*} [MeasurableSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {Φ : ℝ → ℝ} {mΦ D : E → ℝ} (hΦ_meas : Measurable Φ)
    (hcv : IsCondVarVersion P X₀ (Φ ∘ Y₀) mΦ D)
    (k : Fin n) {H : E → (Finset.univ.erase k → E × ℝ) → ℝ}
    (hH_meas : Measurable (Function.uncurry H)) {M : ℝ} (hH_bdd : ∀ x u, |H x u| ≤ M) :
    ∫ ω, H (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) ^ 2 *
      (Φ (Y k ω) - mΦ (X k ω)) ^ 2 ∂P =
      ∫ ω, H (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) ^ 2 * D (X k ω) ∂P := by
  let U₁ : Ω → E × ℝ := fun ω ↦ (X k ω, Y k ω)
  let U₂ : Ω → Finset.univ.erase k → E × ℝ := fun ω l ↦ (X l ω, Y l ω)
  have hU₁_meas : Measurable U₁ := (hX_meas k).prodMk (hY_meas k)
  have hU₂_meas : Measurable U₂ :=
    Measurable.of_eval fun l ↦ (hX_meas l).prodMk (hY_meas l)
  have hind_fin := (hindep.precomp Fin.val_injective).indepFun_finset
    ({k} : Finset (Fin n)) (Finset.univ.erase k) (Finset.disjoint_singleton_left.mpr (by simp))
    fun l ↦ (hX_meas l).prodMk (hY_meas l)
  have hU_indep : U₁ ⟂ᵢ[P] U₂ := by
    simpa only [U₁, U₂, Function.comp_def, id_eq] using
      hind_fin.comp (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩) measurable_id
  let μ₁ : Measure (E × ℝ) := P.map U₁
  let μ₂ : Measure (Finset.univ.erase k → E × ℝ) := P.map U₂
  have hμ₁_eq : μ₁ = P.map (fun ω ↦ (X₀ ω, Y₀ ω)) := (hid k).map_eq
  have hmap_prod : P.map (fun ω ↦ (U₁ ω, U₂ ω)) = μ₁.prod μ₂ :=
    (indepFun_iff_map_prod_eq_prod_map_map hU₁_meas.aemeasurable hU₂_meas.aemeasurable).mp hU_indep
  let Fp₁ : (E × ℝ) × (Finset.univ.erase k → E × ℝ) → ℝ :=
    fun p ↦ H p.1.1 p.2 ^ 2 * (Φ p.1.2 - mΦ p.1.1) ^ 2
  let Fp₂ : (E × ℝ) × (Finset.univ.erase k → E × ℝ) → ℝ :=
    fun p ↦ H p.1.1 p.2 ^ 2 * D p.1.1
  have hFp₁_meas : Measurable Fp₁ :=
    ((hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const 2).mul
      (((hΦ_meas.comp (measurable_snd.comp measurable_fst)).sub
        (hcv.1.2.1.comp (measurable_fst.comp measurable_fst))).pow_const 2)
  have hFp₂_meas : Measurable Fp₂ :=
    ((hH_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).pow_const 2).mul
      (hcv.2.2.2.1.comp (measurable_fst.comp measurable_fst))
  have hZ₀_L2 : MemLp (fun ω ↦ Φ (Y₀ ω) - mΦ (X₀ ω)) 2 P :=
    hcv.2.1.sub ((hcv.2.1.condExp one_le_two).ae_eq hcv.1.2.2)
  have hZk_L2 : MemLp (fun ω ↦ Φ (Y k ω) - mΦ (X k ω)) 2 P :=
    ((hid k).comp ((hΦ_meas.comp measurable_snd).sub
      (hcv.1.2.1.comp measurable_fst))).symm.memLp_snd hZ₀_L2
  have hDk_int : Integrable (fun ω ↦ D (X k ω)) P :=
    ((hid k).comp (hcv.2.2.2.1.comp measurable_fst)).integrable_iff.mpr
      (show Integrable ((D ∘ Prod.fst) ∘ fun ω ↦ (X₀ ω, Y₀ ω)) P from hcv.2.2.integrable_comp)
  have h1_int : Integrable (fun ω ↦ Fp₁ (U₁ ω, U₂ ω)) P := by
    refine (hZk_L2.integrable_sq.const_mul (M ^ 2)).mono'
      (hFp₁_meas.comp (hU₁_meas.prodMk hU₂_meas)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Fp₁, U₁, U₂]
    rw [Real.norm_eq_abs, abs_mul, abs_sq, abs_sq]
    have hM0 : 0 ≤ M := (abs_nonneg (H (X k ω) (U₂ ω))).trans (hH_bdd _ _)
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hH_bdd _ _)) (sq_nonneg _)
  have h2_int : Integrable (fun ω ↦ Fp₂ (U₁ ω, U₂ ω)) P := by
    refine (hDk_int.norm.const_mul (M ^ 2)).mono'
      (hFp₂_meas.comp (hU₁_meas.prodMk hU₂_meas)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    dsimp only [Fp₂, U₁, U₂]
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have hM0 : 0 ≤ M := (abs_nonneg (H (X k ω) (U₂ ω))).trans (hH_bdd _ _)
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hH_bdd _ _)) (abs_nonneg _)
  have hFp₁_prod : Integrable Fp₁ (μ₁.prod μ₂) :=
    hmap_prod ▸ (integrable_map_measure hFp₁_meas.aestronglyMeasurable
      (hU₁_meas.prodMk hU₂_meas).aemeasurable).mpr h1_int
  have hFp₂_prod : Integrable Fp₂ (μ₁.prod μ₂) :=
    hmap_prod ▸ (integrable_map_measure hFp₂_meas.aestronglyMeasurable
      (hU₁_meas.prodMk hU₂_meas).aemeasurable).mpr h2_int
  rw [show (fun ω ↦ H (X k ω) (U₂ ω) ^ 2 * (Φ (Y k ω) - mΦ (X k ω)) ^ 2) =
      fun ω ↦ Fp₁ (U₁ ω, U₂ ω) from rfl,
    show (fun ω ↦ H (X k ω) (U₂ ω) ^ 2 * D (X k ω)) = fun ω ↦ Fp₂ (U₁ ω, U₂ ω) from rfl,
    ← integral_map (hU₁_meas.prodMk hU₂_meas).aemeasurable hFp₁_meas.aestronglyMeasurable,
    ← integral_map (hU₁_meas.prodMk hU₂_meas).aemeasurable hFp₂_meas.aestronglyMeasurable,
    hmap_prod, integral_prod Fp₁ hFp₁_prod, integral_prod Fp₂ hFp₂_prod,
    integral_integral_swap hFp₁_prod]
  conv_rhs => rw [integral_integral_swap hFp₂_prod]
  refine integral_congr_ae ?_
  filter_upwards with u₂
  rw [hμ₁_eq,
    integral_map (hX₀.prodMk hY₀).aemeasurable (f := fun x : E × ℝ ↦ Fp₁ (x, u₂))
      (hFp₁_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
    integral_map (hX₀.prodMk hY₀).aemeasurable (f := fun x : E × ℝ ↦ Fp₂ (x, u₂))
      (hFp₂_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  dsimp only [Fp₁, Fp₂]
  simp_rw [mul_comm (H (X₀ _) u₂ ^ 2)]
  exact hcv.integral_sub_sq_mul_comp hX₀
    ((hH_meas.comp (measurable_id.prodMk measurable_const)).pow_const 2)
    ⟨M ^ 2, fun x ↦ by
      have hM0 : 0 ≤ M := (abs_nonneg (H x u₂)).trans (hH_bdd x u₂)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hM0]; exact hH_bdd x u₂)⟩

private noncomputable def splitKernelWeightSelf {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (χ : E) (k : Fin n)
    (x_k : E) (u₂ : Finset.univ.erase k → E × ℝ) : ℝ :=
  ∑ i : Fin B, g i *
    if (K (‖x_k - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖(u₂ l).1 - χ‖ / (C i * h₀))) = 0 then 0
    else K (‖x_k - χ‖ / (C i * h₀)) /
      (K (‖x_k - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖(u₂ l).1 - χ‖ / (C i * h₀)))

private noncomputable def splitKernelWeightOther {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (χ : E) (k j : Fin n) (hjk : j ≠ k)
    (x_k : E) (u₂ : Finset.univ.erase k → E × ℝ) : ℝ :=
  let j' : Finset.univ.erase k := ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
  ∑ i : Fin B, g i *
    if (K (‖x_k - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖(u₂ l).1 - χ‖ / (C i * h₀))) = 0 then 0
    else K (‖(u₂ j').1 - χ‖ / (C i * h₀)) /
      (K (‖x_k - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖(u₂ l).1 - χ‖ / (C i * h₀)))

private lemma measurable_splitKernelWeightSelf {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : ℝ → ℝ} (hK : Measurable K)
    (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (χ : E) (k : Fin n) :
    Measurable (Function.uncurry (splitKernelWeightSelf K C g h₀ n χ k)) := by
  refine Finset.measurable_sum (Finset.univ : Finset (Fin B)) fun i _ ↦ measurable_const.mul ?_
  have h1 : Measurable (fun p : E × (Finset.univ.erase k → E × ℝ) ↦
      K (‖p.1 - χ‖ / (C i * h₀))) :=
    hK.comp ((((continuous_sub_right χ).norm.measurable).comp measurable_fst).div_const _)
  have h2 : Measurable (fun p : E × (Finset.univ.erase k → E × ℝ) ↦
      ∑ l : Finset.univ.erase k, K (‖(p.2 l).1 - χ‖ / (C i * h₀))) :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      hK.comp ((((continuous_sub_right χ).norm.measurable).comp
        (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))).div_const _)
  exact Measurable.ite (measurableSet_eq_fun (h1.add h2) measurable_const) measurable_const
    (h1.div (h1.add h2))

private lemma measurable_splitKernelWeightOther {B : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {K : ℝ → ℝ} (hK : Measurable K)
    (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (χ : E) (k j : Fin n) (hjk : j ≠ k) :
    Measurable (Function.uncurry (splitKernelWeightOther K C g h₀ n χ k j hjk)) := by
  let j' : Finset.univ.erase k := ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
  refine Finset.measurable_sum (Finset.univ : Finset (Fin B)) fun i _ ↦ measurable_const.mul ?_
  have h1 : Measurable (fun p : E × (Finset.univ.erase k → E × ℝ) ↦
      K (‖p.1 - χ‖ / (C i * h₀))) :=
    hK.comp ((((continuous_sub_right χ).norm.measurable).comp measurable_fst).div_const _)
  have hj_m : Measurable (fun p : E × (Finset.univ.erase k → E × ℝ) ↦
      K (‖(p.2 j').1 - χ‖ / (C i * h₀))) :=
    hK.comp ((((continuous_sub_right χ).norm.measurable).comp
      (measurable_fst.comp ((measurable_pi_apply j').comp measurable_snd))).div_const _)
  have h2 : Measurable (fun p : E × (Finset.univ.erase k → E × ℝ) ↦
      ∑ l : Finset.univ.erase k, K (‖(p.2 l).1 - χ‖ / (C i * h₀))) :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      hK.comp ((((continuous_sub_right χ).norm.measurable).comp
        (measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))).div_const _)
  exact Measurable.ite (measurableSet_eq_fun (h1.add h2) measurable_const) measurable_const
    (hj_m.div (h1.add h2))

private lemma biasReducedKernelWeight_eq_splitSelf {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ)
    (χ : E) (k : Fin n) (ω : Ω) :
    biasReducedKernelWeight K C g h₀ n X χ k ω =
      splitKernelWeightSelf K C g h₀ n χ k (X k ω)
        (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) := by
  rw [biasReducedKernelWeight_apply, splitKernelWeightSelf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : (∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀))) =
      K (‖X k ω - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖X l.1 ω - χ‖ / (C i * h₀)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.sum_attach (Finset.univ.erase k)]
    rfl
  rw [hden]

private lemma biasReducedKernelWeight_eq_splitOther {B : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    (K : ℝ → ℝ) (C g : Fin B → ℝ) (h₀ : ℝ) (n : ℕ) (X : ℕ → Ω → E) (Y : ℕ → Ω → ℝ)
    (χ : E) (k j : Fin n) (hjk : j ≠ k) (ω : Ω) :
    biasReducedKernelWeight K C g h₀ n X χ j ω =
      splitKernelWeightOther K C g h₀ n χ k j hjk (X k ω)
        (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) := by
  rw [biasReducedKernelWeight_apply, splitKernelWeightOther]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hden : (∑ l : Fin n, K (‖X l ω - χ‖ / (C i * h₀))) =
      K (‖X k ω - χ‖ / (C i * h₀)) +
        ∑ l : Finset.univ.erase k, K (‖X l.1 ω - χ‖ / (C i * h₀)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.sum_attach (Finset.univ.erase k)]
    rfl
  rw [hden]

private lemma integral_weight_sq_mul_eq_zero_idx {B n : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ}
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K : ℝ → ℝ} (hK : IsOneSidedKernel K) (C g : Fin B → ℝ) (h₀ : ℝ)
    {D : E → ℝ} (hD_meas : Measurable D) (χ : E) (hn : 1 ≤ n) (k : Fin n) :
    ∫ ω, biasReducedKernelWeight K C g h₀ n X χ k ω ^ 2 * D (X k ω) ∂P =
      ∫ ω, biasReducedKernelWeight K C g h₀ n X χ ⟨0, hn⟩ ω ^ 2 *
        D (X (⟨0, hn⟩ : Fin n) ω) ∂P := by
  let k₀ : Fin n := ⟨0, hn⟩
  let σ : Fin n ≃ Fin n := Equiv.swap k k₀
  let Ztuple : Ω → Fin n → E × ℝ := fun ω l ↦ (X l ω, Y l ω)
  have hZ_meas : ∀ l : Fin n, Measurable (fun ω ↦ (X l ω, Y l ω)) :=
    fun l ↦ (hX_meas l).prodMk (hY_meas l)
  have hZ_indep : iIndepFun (fun l : Fin n ↦ fun ω ↦ (X l ω, Y l ω)) P :=
    hindep.precomp Fin.val_injective
  let μ₀ : Measure (E × ℝ) := P.map (fun ω ↦ (X₀ ω, Y₀ ω))
  have hmap_pi : P.map Ztuple = Measure.pi (fun _ : Fin n ↦ μ₀) := by
    rw [hZ_indep.map_fun_eq_pi_map fun l ↦ (hZ_meas l).aemeasurable]
    congr 1; exact funext fun l ↦ (hid l).map_eq
  let Φ_eval : Fin n → (Fin n → E × ℝ) → ℝ := fun j z ↦
    (∑ i : Fin B, g i *
      if ∑ l : Fin n, K (‖(z l).1 - χ‖ / (C i * h₀)) = 0 then 0
      else K (‖(z j).1 - χ‖ / (C i * h₀)) / ∑ l : Fin n, K (‖(z l).1 - χ‖ / (C i * h₀))) ^ 2 *
      D (z j).1
  have hΦ_meas : ∀ j : Fin n, Measurable (Φ_eval j) := fun j ↦ by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul ?_).pow_const 2
      |>.mul (hD_meas.comp (measurable_fst.comp (measurable_pi_apply j)))
    have hK_l : ∀ l : Fin n, Measurable (fun z : Fin n → E × ℝ ↦
        K (‖(z l).1 - χ‖ / (C i * h₀))) := fun l ↦
      hK.measurable.comp ((((continuous_sub_right χ).norm.measurable).comp
        (measurable_fst.comp (measurable_pi_apply l))).div_const _)
    have hden : Measurable (fun z : Fin n → E × ℝ ↦
        ∑ l : Fin n, K (‖(z l).1 - χ‖ / (C i * h₀))) :=
      Finset.measurable_sum Finset.univ fun l _ ↦ hK_l l
    exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
      ((hK_l j).div hden)
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E × ℝ) σ)
      (Measure.pi fun _ : Fin n ↦ μ₀) (Measure.pi fun _ : Fin n ↦ μ₀) :=
    measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ₀) σ
  have h_inv : ∀ z : Fin n → E × ℝ,
      Φ_eval k₀ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ E × ℝ) σ z) = Φ_eval k z := by
    intro z
    have hidx : σ.symm k₀ = k := by simp [σ]
    simp only [Φ_eval, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eqRec_eq_cast,
      cast_eq, hidx]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (g i * ·) ?_
    have hsum : (∑ l : Fin n, K (‖(z (σ.symm l)).1 - χ‖ / (C i * h₀))) =
        ∑ l : Fin n, K (‖(z l).1 - χ‖ / (C i * h₀)) :=
      σ.symm.sum_comp fun l ↦ K (‖(z l).1 - χ‖ / (C i * h₀))
    simp only [hsum]
  rw [show (fun ω ↦ biasReducedKernelWeight K C g h₀ n X χ k ω ^ 2 * D (X k ω)) =
      fun ω ↦ Φ_eval k (Ztuple ω) from rfl,
    show (fun ω ↦ biasReducedKernelWeight K C g h₀ n X χ k₀ ω ^ 2 * D (X k₀ ω)) =
      fun ω ↦ Φ_eval k₀ (Ztuple ω) from rfl,
    ← integral_map (Measurable.of_eval hZ_meas).aemeasurable (hΦ_meas k).aestronglyMeasurable,
    ← integral_map (Measurable.of_eval hZ_meas).aemeasurable (hΦ_meas k₀).aestronglyMeasurable,
    hmap_pi, ← hmp.integral_comp' (Φ_eval k₀)]
  exact integral_congr_ae (.of_forall fun z ↦ (h_inv z).symm)

/-- Exact finite-sample law-of-total-variance decomposition for `biasReducedKernelWeight`. -/
theorem variance_sum_weight_mul_eq {B n : ℕ} {E Ω : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, Measurable (X k)) (hY_meas : ∀ k, Measurable (Y k))
    (hindep : iIndepFun (fun k ω ↦ (X k ω, Y k ω)) P)
    {X₀ : Ω → E} {Y₀ : Ω → ℝ} (hX₀ : Measurable X₀) (hY₀ : Measurable Y₀)
    (hid : ∀ k, IdentDistrib (fun ω ↦ (X k ω, Y k ω)) (fun ω ↦ (X₀ ω, Y₀ ω)) P P)
    {K Φ : ℝ → ℝ} (hK : IsOneSidedKernel K) (hΦ_meas : Measurable Φ)
    {mΦ D : E → ℝ} (hcv : IsCondVarVersion P X₀ (Φ ∘ Y₀) mΦ D)
    (C g : Fin B → ℝ) (h₀ : ℝ) (χ : E) (hn : 1 ≤ n) :
    Var[fun ω ↦ ∑ k : Fin n, biasReducedKernelWeight K C g h₀ n X χ k ω * Φ (Y k ω); P] =
      Var[fun ω ↦ ∑ k : Fin n, biasReducedKernelWeight K C g h₀ n X χ k ω * mΦ (X k ω); P] +
        (n : ℝ) * ∫ ω, biasReducedKernelWeight K C g h₀ n X χ ⟨0, hn⟩ ω ^ 2 *
          D (X (⟨0, hn⟩ : Fin n) ω) ∂P := by
  let G : Fin n → Ω → ℝ := fun k ↦ biasReducedKernelWeight K C g h₀ n X χ k
  let Z : Fin n → Ω → ℝ := fun k ω ↦ Φ (Y k ω) - mΦ (X k ω)
  let A : Ω → ℝ := fun ω ↦ ∑ k : Fin n, G k ω * mΦ (X k ω)
  let Bw : Ω → ℝ := fun ω ↦ ∑ k : Fin n, G k ω * Z k ω
  let Mg : ℝ := ∑ i : Fin B, |g i|
  have hG_meas : ∀ k : Fin n, Measurable (G k) :=
    fun k ↦ measurable_biasReducedKernelWeight hK.measurable C g h₀ n hX_meas χ k
  have hG_bdd : ∀ k : Fin n, ∀ ω, |G k ω| ≤ Mg :=
    fun k ω ↦ abs_biasReducedKernelWeight_le hK.nonneg C g h₀ n X χ k ω
  have hGk_L2 : ∀ k : Fin n, MemLp (G k) 2 P := fun k ↦ by
    simpa only [mul_one] using
      memLp_bdd_mul (memLp_const (1 : ℝ) : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P)
        (hG_meas k).aestronglyMeasurable (hG_bdd k)
  have hm₀_L2 : MemLp (mΦ ∘ X₀) 2 P := (hcv.2.1.condExp one_le_two).ae_eq hcv.1.2.2
  have hZ₀_L2 : MemLp (fun ω ↦ Φ (Y₀ ω) - mΦ (X₀ ω)) 2 P := hcv.2.1.sub hm₀_L2
  have hmk_L2 : ∀ k : Fin n, MemLp (fun ω ↦ mΦ (X k ω)) 2 P := fun k ↦
    ((hid k).comp (hcv.1.2.1.comp measurable_fst)).symm.memLp_snd hm₀_L2
  have hZk_L2 : ∀ k : Fin n, MemLp (Z k) 2 P := fun k ↦
    ((hid k).comp ((hΦ_meas.comp measurable_snd).sub
      (hcv.1.2.1.comp measurable_fst))).symm.memLp_snd hZ₀_L2
  have hGm_L2 : ∀ k : Fin n, MemLp (fun ω ↦ G k ω * mΦ (X k ω)) 2 P := fun k ↦
    memLp_bdd_mul (hmk_L2 k) (hG_meas k).aestronglyMeasurable (hG_bdd k)
  have hGZ_L2 : ∀ k : Fin n, MemLp (fun ω ↦ G k ω * Z k ω) 2 P := fun k ↦
    memLp_bdd_mul (hZk_L2 k) (hG_meas k).aestronglyMeasurable (hG_bdd k)
  have hA_L2 : MemLp A 2 P := memLp_finsetSum Finset.univ fun k _ ↦ hGm_L2 k
  have hB_L2 : MemLp Bw 2 P := memLp_finsetSum Finset.univ fun k _ ↦ hGZ_L2 k
  have hGZ_mean : ∀ k : Fin n, ∫ ω, G k ω * Z k ω ∂P = 0 := fun k ↦ by
    simp_rw [G, biasReducedKernelWeight_eq_splitSelf K C g h₀ n X Y χ k]
    exact integral_mul_sub_condMean_eq_zero hX_meas hY_meas hindep hX₀ hY₀ hid hΦ_meas
      hcv.1 hcv.2.1 k (measurable_splitKernelWeightSelf hK.measurable C g h₀ n χ k)
      ((hGk_L2 k).ae_eq (.of_forall (biasReducedKernelWeight_eq_splitSelf K C g h₀ n X Y χ k)))
  have hB_mean : ∫ ω, Bw ω ∂P = 0 := by
    dsimp [Bw]
    rw [integral_finsetSum _ fun k _ ↦ (hGZ_L2 k).integrable one_le_two]
    simp [hGZ_mean]
  have hAB_mean : ∫ ω, A ω * Bw ω ∂P = 0 := by
    have hcongr : (fun ω ↦ A ω * Bw ω) = fun ω ↦ ∑ k : Fin n, (A ω * G k ω) * Z k ω := by
      ext ω; dsimp [Bw]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_k : ∀ k : Fin n, Integrable (fun ω ↦ (A ω * G k ω) * Z k ω) P := fun k ↦
      ((memLp_bdd_mul hA_L2 (hG_meas k).aestronglyMeasurable (hG_bdd k)).ae_eq
        (.of_forall fun ω ↦ mul_comm _ _)).integrable_mul (hZk_L2 k)
    rw [hcongr, integral_finsetSum _ fun k _ ↦ hint_k k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    let H_AG : E → (Finset.univ.erase k → E × ℝ) → ℝ := fun x u₂ ↦
      (splitKernelWeightSelf K C g h₀ n χ k x u₂ * mΦ x +
        ∑ l : Finset.univ.erase k,
          splitKernelWeightOther K C g h₀ n χ k l.1 (Finset.ne_of_mem_erase l.2) x u₂ *
            mΦ (u₂ l).1) *
        splitKernelWeightSelf K C g h₀ n χ k x u₂
    have hH_AG_meas : Measurable (Function.uncurry H_AG) := by
      refine (((measurable_splitKernelWeightSelf hK.measurable C g h₀ n χ k).mul
          (hcv.1.2.1.comp measurable_fst)).add
        (Finset.measurable_sum Finset.univ fun l _ ↦
          (measurable_splitKernelWeightOther hK.measurable C g h₀ n χ k l.1
            (Finset.ne_of_mem_erase l.2)).mul
            (hcv.1.2.1.comp (measurable_fst.comp
              ((measurable_pi_apply l).comp measurable_snd))))).mul
        (measurable_splitKernelWeightSelf hK.measurable C g h₀ n χ k)
    have hH_AG_eq : ∀ ω, H_AG (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) =
        A ω * G k ω := fun ω ↦ by
      dsimp only [H_AG, A, G]
      rw [← biasReducedKernelWeight_eq_splitSelf K C g h₀ n X Y χ k ω,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
        ← Finset.sum_attach (Finset.univ.erase k)]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← biasReducedKernelWeight_eq_splitOther K C g h₀ n X Y χ k l.1
        (Finset.ne_of_mem_erase l.2) ω]
    simp_rw [← hH_AG_eq]
    exact integral_mul_sub_condMean_eq_zero hX_meas hY_meas hindep hX₀ hY₀ hid hΦ_meas
      hcv.1 hcv.2.1 k hH_AG_meas
      (by simpa only [hH_AG_eq, mul_comm] using
        memLp_bdd_mul hA_L2 (hG_meas k).aestronglyMeasurable (hG_bdd k))
  have hcov0 : cov[A, Bw; P] = 0 := by
    rw [covariance_eq_sub hA_L2 hB_L2, hB_mean, mul_zero, sub_zero]
    exact hAB_mean
  have hF_eq : (fun ω ↦ ∑ k : Fin n, G k ω * Φ (Y k ω)) = fun ω ↦ A ω + Bw ω := by
    ext ω; dsimp [A, Bw, Z]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [show (fun ω ↦ ∑ k : Fin n, biasReducedKernelWeight K C g h₀ n X χ k ω * Φ (Y k ω)) =
      fun ω ↦ ∑ k : Fin n, G k ω * Φ (Y k ω) from rfl,
    hF_eq, variance_fun_add hA_L2 hB_L2, hcov0, mul_zero, add_zero]
  refine congrArg (Var[A; P] + ·) ?_
  rw [variance_of_integral_eq_zero hB_L2.aemeasurable hB_mean]
  have hB_sq : (fun ω ↦ Bw ω ^ 2) =
      fun ω ↦ ∑ j : Fin n, ∑ k : Fin n, (G j ω * Z j ω) * (G k ω * Z k ω) := by
    ext ω; dsimp [Bw]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum ..
  have hint_jk : ∀ j k : Fin n, Integrable (fun ω ↦ (G j ω * Z j ω) * (G k ω * Z k ω)) P :=
    fun j k ↦ (hGZ_L2 j).integrable_mul (hGZ_L2 k)
  rw [hB_sq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hint_jk j k]
  have hoff : ∀ j k : Fin n, j ≠ k → ∫ ω, (G j ω * Z j ω) * (G k ω * Z k ω) ∂P = 0 := by
    intro j k hjk
    let H_off : E → (Finset.univ.erase k → E × ℝ) → ℝ := fun x u₂ ↦
      let j' : Finset.univ.erase k := ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      splitKernelWeightOther K C g h₀ n χ k j hjk x u₂ *
        (Φ (u₂ j').2 - mΦ (u₂ j').1) *
        splitKernelWeightSelf K C g h₀ n χ k x u₂
    have hH_off_meas : Measurable (Function.uncurry H_off) := by
      let j' : Finset.univ.erase k := ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      refine (((measurable_splitKernelWeightOther hK.measurable C g h₀ n χ k j hjk).mul
          ((hΦ_meas.comp (measurable_snd.comp ((measurable_pi_apply j').comp measurable_snd))).sub
            (hcv.1.2.1.comp (measurable_fst.comp
              ((measurable_pi_apply j').comp measurable_snd))))).mul
        (measurable_splitKernelWeightSelf hK.measurable C g h₀ n χ k))
    have hH_off_eq : ∀ ω, H_off (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) =
        G j ω * Z j ω * G k ω := fun ω ↦ by
      dsimp only [H_off, G, Z]
      rw [← biasReducedKernelWeight_eq_splitOther K C g h₀ n X Y χ k j hjk ω,
        ← biasReducedKernelWeight_eq_splitSelf K C g h₀ n X Y χ k ω]
    have hcongr : (fun ω ↦ (G j ω * Z j ω) * (G k ω * Z k ω)) =
        fun ω ↦ H_off (X k ω) (fun l : Finset.univ.erase k ↦ (X l ω, Y l ω)) * Z k ω := by
      ext ω; rw [hH_off_eq ω]; ring
    rw [hcongr]
    exact integral_mul_sub_condMean_eq_zero hX_meas hY_meas hindep hX₀ hY₀ hid hΦ_meas
      hcv.1 hcv.2.1 k hH_off_meas
      (by simpa only [hH_off_eq, mul_comm] using
        memLp_bdd_mul (hGZ_L2 j) (hG_meas k).aestronglyMeasurable (hG_bdd k))
  have hdiag : ∑ j : Fin n, ∫ ω, ∑ k : Fin n, (G j ω * Z j ω) * (G k ω * Z k ω) ∂P =
      ∑ k : Fin n, ∫ ω, G k ω ^ 2 * Z k ω ^ 2 ∂P := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_jk k j,
      Finset.sum_eq_single k (fun j _ hjk ↦ hoff k j hjk.symm) (by simp)]
    exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  rw [hdiag]
  have hterm_k : ∀ k : Fin n, ∫ ω, G k ω ^ 2 * Z k ω ^ 2 ∂P =
      ∫ ω, G ⟨0, hn⟩ ω ^ 2 * D (X (⟨0, hn⟩ : Fin n) ω) ∂P := fun k ↦ by
    have h1 : ∫ ω, G k ω ^ 2 * Z k ω ^ 2 ∂P = ∫ ω, G k ω ^ 2 * D (X k ω) ∂P := by
      simp_rw [G, biasReducedKernelWeight_eq_splitSelf K C g h₀ n X Y χ k]
      exact integral_sq_mul_sub_condMean_sq_eq (M := Mg) hX_meas hY_meas hindep hX₀ hY₀ hid hΦ_meas
        hcv k (measurable_splitKernelWeightSelf hK.measurable C g h₀ n χ k)
        (fun x u₂ ↦ by
          dsimp only [splitKernelWeightSelf]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul]
          refine mul_le_of_le_one_right (abs_nonneg _) ?_
          split_ifs with h0
          · simp
          · have hpos : 0 < K (‖x - χ‖ / (C i * h₀)) +
                ∑ l : Finset.univ.erase k, K (‖(u₂ l).1 - χ‖ / (C i * h₀)) :=
              lt_of_le_of_ne (add_nonneg (hK.nonneg _)
                (Finset.sum_nonneg fun l _ ↦ hK.nonneg _)) (Ne.symm h0)
            rw [abs_of_nonneg (div_nonneg (hK.nonneg _) hpos.le), div_le_one hpos]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hK.nonneg _))
    exact h1.trans (integral_weight_sq_mul_eq_zero_idx hX_meas hY_meas hindep hid
      hK C g h₀ hcv.2.2.2.1 χ hn k)
  rw [Finset.sum_congr rfl fun k _ ↦ hterm_k k, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

end VarianceDecomposition

end Papers.arxiv_2511_16389
