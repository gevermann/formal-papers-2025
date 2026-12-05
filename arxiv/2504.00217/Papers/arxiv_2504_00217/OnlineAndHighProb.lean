module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Zheng, Andrew Lamperski,
   "Non-Asymptotic Analysis of Classical Spectrum Estimators for $L$-mixing Time-series Data
   with Estimated Means", arXiv:2504.00217 (v2), https://arxiv.org/abs/2504.00217. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00217.MeanEstimate

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Online Spectrum Estimator Convergence and High-Probability Error Bounds

Formalizes Theorem 3 (`theorem_main_online`) and Theorem 4 (`thm:highProb`) from Zheng and
Lamperski (`arXiv:2504.00217v2`, Section 3.2 and Section 5.2):
- `Papers.arxiv_2504_00217.sum_inv_sqrt_le_three_sqrt`: elementary partial-sum bound
  $\sum_{i=1}^{k-1} i^{-1/2} \le 3\sqrt{k}$ for $k \ge 1$.
- `Papers.arxiv_2504_00217.sum_inv_le_two_sqrt`: elementary partial-sum bound
  $\sum_{i=1}^{k-1} i^{-1} \le 2\sqrt{k}$ for $k \ge 2$.
- `Papers.arxiv_2504_00217.theorem_main_online`: $L^q$ convergence bound for the online
  spectrum estimator (`theorem_main_online`) for $k \ge 2$ and real $q \ge 1$.
- `Papers.arxiv_2504_00217.theorem_highProb`,
  `Papers.arxiv_2504_00217.theorem_highProb_batch`,
  `Papers.arxiv_2504_00217.theorem_highProb_online`, and
  `Papers.arxiv_2504_00217.theorem_highProb_of_theorem_main_online`: polynomial-moment-to-tail
  high-probability error bounds (`thm:highProb`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00217

section PartialSums

private lemma inv_sqrt_le_two_mul_sub {i : ℕ} (hi : 1 ≤ i) :
    (Real.sqrt i)⁻¹ ≤ 2 * (Real.sqrt i - Real.sqrt (i - 1)) := by
  have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqi_pos : 0 < Real.sqrt i := Real.sqrt_pos.mpr hipos
  have h1_le_i : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hle_sqrt : Real.sqrt ((i : ℝ) - 1) ≤ Real.sqrt i :=
    Real.sqrt_le_sqrt (sub_le_self (i : ℝ) zero_le_one)
  have hdiff_nn : 0 ≤ Real.sqrt i - Real.sqrt ((i : ℝ) - 1) := sub_nonneg.mpr hle_sqrt
  have hprod :
      (Real.sqrt i - Real.sqrt ((i : ℝ) - 1)) * (Real.sqrt i + Real.sqrt ((i : ℝ) - 1)) = 1 := by
    have h1 :
        (Real.sqrt i - Real.sqrt ((i : ℝ) - 1)) * (Real.sqrt i + Real.sqrt ((i : ℝ) - 1)) =
        (Real.sqrt i) ^ 2 - (Real.sqrt ((i : ℝ) - 1)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt hipos.le, Real.sq_sqrt (sub_nonneg.mpr h1_le_i)]
    ring
  have hsum_le : Real.sqrt i + Real.sqrt (i - 1) ≤ 2 * Real.sqrt i := by linarith
  have h1 : 1 ≤ 2 * (Real.sqrt i - Real.sqrt (i - 1)) * Real.sqrt i := by
    calc (1 : ℝ) = (Real.sqrt i - Real.sqrt (i - 1)) * (Real.sqrt i + Real.sqrt (i - 1)) :=
          hprod.symm
      _ ≤ (Real.sqrt i - Real.sqrt (i - 1)) * (2 * Real.sqrt i) :=
          mul_le_mul_of_nonneg_left hsum_le hdiff_nn
      _ = 2 * (Real.sqrt i - Real.sqrt (i - 1)) * Real.sqrt i := by ring
  calc (Real.sqrt i)⁻¹ = 1 * (Real.sqrt i)⁻¹ := (one_mul _).symm
    _ ≤ (2 * (Real.sqrt i - Real.sqrt (i - 1)) * Real.sqrt i) * (Real.sqrt i)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hsqi_pos.le)
    _ = 2 * (Real.sqrt i - Real.sqrt (i - 1)) := by
        rw [mul_assoc, mul_inv_cancel₀ hsqi_pos.ne', mul_one]

private lemma sum_inv_sqrt_le_two_sqrt_sub_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 k, (Real.sqrt i)⁻¹ ≤ 2 * Real.sqrt (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
      simp
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hstep := inv_sqrt_le_two_mul_sub hm
      linarith

/-- Elementary partial-sum bound $\sum_{i=1}^{k-1} i^{-1/2} \le 3\sqrt{k}$ for $k \ge 1$. -/
theorem sum_inv_sqrt_le_three_sqrt {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Ico 1 k, (Real.sqrt i)⁻¹ ≤ 3 * Real.sqrt k := by
  have h1 := sum_inv_sqrt_le_two_sqrt_sub_one hk
  have h2 : Real.sqrt (k - 1) ≤ Real.sqrt k :=
    Real.sqrt_le_sqrt (sub_le_self (k : ℝ) zero_le_one)
  have h3 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  linarith

private lemma inv_le_two_mul_sqrt_succ_sub {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ)⁻¹ ≤ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) := by
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_le_sq : ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
    push_cast
    nlinarith
  have hsq1_le : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ (m : ℝ) :=
    (Real.sqrt_le_sqrt hm1_le_sq).trans_eq (Real.sqrt_sq hm_pos.le)
  have hsq0_le : Real.sqrt m ≤ (m : ℝ) := by
    have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hm_le_sq).trans_eq (Real.sqrt_sq hm_pos.le)
  have hdiff_nn : 0 ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
  have hprod :
      (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
        (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m) = 1 := by
    have h1 :
        (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m) =
        (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt m) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hm_pos.le]
    push_cast
    ring
  have hsum_le : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m ≤ 2 * (m : ℝ) := by linarith
  have h1 : 1 ≤ 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) * (m : ℝ) := by
    calc (1 : ℝ) =
          (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt m) := hprod.symm
      _ ≤ (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le hdiff_nn
      _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) * (m : ℝ) := by ring
  calc (m : ℝ)⁻¹ = 1 * (m : ℝ)⁻¹ := (one_mul _).symm
    _ ≤ (2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) * (m : ℝ)) * (m : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hm_pos.le)
    _ = 2 * (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt m) := by
        rw [mul_assoc, mul_inv_cancel₀ hm_pos.ne', mul_one]

/-- Elementary partial-sum bound $\sum_{i=1}^{k-1} i^{-1} \le 2\sqrt{k}$ for $k \ge 2$. -/
theorem sum_inv_le_two_sqrt {k : ℕ} (hk : 2 ≤ k) :
    ∑ i ∈ Finset.Ico 1 k, (i : ℝ)⁻¹ ≤ 2 * Real.sqrt k := by
  induction k, hk using Nat.le_induction with
  | base =>
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton, Nat.cast_one, inv_one]
      have h1 : (1 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)
      linarith
  | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m)]
      have hstep := inv_le_two_mul_sqrt_succ_sub hm
      linarith

end PartialSums

section OnlineTheorem

variable {n : ℕ}

private lemma outerComplex_add_add (u v : EuclideanSpace ℂ (Fin n)) :
    outerComplex (u + v) (u + v) =
      outerComplex u u + outerComplex u v + outerComplex v u + outerComplex v v := by
  ext a b
  simp only [outerComplex_apply, Matrix.add_apply, PiLp.add_apply, star_add]
  ring

private lemma memLp_and_eLpNorm_outerComplex_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U V : Ω → EuclideanSpace ℂ (Fin n)} {q : ℝ≥0} (hq : 1 ≤ q)
    (hU : MemLp U ((4 * q : ℝ≥0) : ℝ≥0∞) μ) (hV : MemLp V ((4 * q : ℝ≥0) : ℝ≥0∞) μ) :
    MemLp (fun ω ↦ outerComplex (U ω) (V ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ ∧
    (eLpNorm (fun ω ↦ outerComplex (U ω) (V ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm U ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
        (eLpNorm V ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
  have hae : AEStronglyMeasurable (fun ω ↦ outerComplex (U ω) (V ω)) μ :=
    continuous_outerComplex.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)
  have hnorm_eq : (fun ω ↦ ‖outerComplex (U ω) (V ω)‖) = fun ω ↦ ‖U ω‖ * ‖V ω‖ :=
    funext fun ω ↦ norm_outerComplex (U ω) (V ω)
  have hhol := eLpNorm_mul_le_holder hq hU.norm hV.norm
  have hmem_prod : MemLp (fun ω ↦ ‖U ω‖ * ‖V ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    memLp_mul_of_memLp_four hq hU.norm hV.norm
  have heLp_eq : eLpNorm (fun ω ↦ outerComplex (U ω) (V ω)) ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
      eLpNorm (fun ω ↦ ‖U ω‖ * ‖V ω‖) ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
    (eLpNorm_norm (fun ω ↦ outerComplex (U ω) (V ω)) hae).symm.trans (by rw [hnorm_eq])
  rw [eLpNorm_norm U hU.aestronglyMeasurable, eLpNorm_norm V hV.aestronglyMeasurable] at hhol
  refine ⟨?_, ?_⟩
  · rw [memLp_iff, heLp_eq]
    exact hmem_prod.eLpNorm_lt_top
  · rw [heLp_eq]
    exact hhol

private lemma norm_processMean_le_momentBound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) {p : ℝ≥0} (hp : 1 ≤ p) :
    ‖processMean μ Y‖ ≤ momentBound μ Y p := by
  have hp_inf : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have h1 : ‖processMean μ Y‖ ≤ ∫ ω, ‖Y 0 ω‖ ∂μ := by
    rw [processMean_def]
    exact norm_integral_le_integral_norm _
  have h2 : ∫ ω, ‖Y 0 ω‖ ∂μ = (eLpNorm (Y 0) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm (hY.memLp le_rfl 0).aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm (hY.memLp le_rfl 0).aestronglyMeasurable]
  have h3 : (eLpNorm (Y 0) 1 μ).toReal ≤ (eLpNorm (Y 0) p μ).toReal :=
    ENNReal.toReal_mono (hY.eLpNorm_ne_top hp 0)
      (eLpNorm_le_eLpNorm_of_exponent_le hp_inf (f := Y 0) (μ := μ))
  exact h1.trans (h2.le.trans (h3.trans (hY.eLpNorm_le_momentBound hp 0)))

private lemma eLpNorm_finset_sum_toReal_le {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} (s : Finset ι)
    {f : ι → Ω → E} {p : ℝ≥0} (hp : 1 ≤ p) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ ∧
    (eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ).toReal ≤
      ∑ i ∈ s, (eLpNorm (f i) p μ).toReal := by
  have hp_inf : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hfn : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i :=
    funext fun ω ↦ (Finset.sum_apply ω s f).symm
  have hmem : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := memLp_finsetSum s hf
  have htri : eLpNorm (fun ω ↦ ∑ i ∈ s, f i ω) p μ ≤
      ∑ i ∈ s, eLpNorm (f i) p μ := by
    rw [hfn]
    exact eLpNorm_sum_le (μ := μ) (s := s) hp_inf
  have hne : (∑ i ∈ s, eLpNorm (f i) p μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i hi ↦ (hf i hi).eLpNorm_ne_top
  refine ⟨hmem, ?_⟩
  exact (ENNReal.toReal_mono hne htri).trans_eq
    (ENNReal.toReal_sum fun i hi ↦ (hf i hi).eLpNorm_ne_top)

private lemma eLpNorm_add4_toReal_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {f₁ f₂ f₃ f₄ : Ω → E}
    {p : ℝ≥0} (hp : 1 ≤ p)
    (hf₁ : MemLp f₁ p μ) (hf₂ : MemLp f₂ p μ)
    (hf₃ : MemLp f₃ p μ) (hf₄ : MemLp f₄ p μ) :
    MemLp (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) p μ ∧
    (eLpNorm (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) p μ).toReal ≤
      (eLpNorm f₁ p μ).toReal + (eLpNorm f₂ p μ).toReal +
        (eLpNorm f₃ p μ).toReal + (eLpNorm f₄ p μ).toReal := by
  let g : Fin 4 → Ω → E
    | 0 => f₁
    | 1 => f₂
    | 2 => f₃
    | 3 => f₄
  have hg : ∀ j ∈ (Finset.univ : Finset (Fin 4)), MemLp (g j) p μ := by
    intro j _
    fin_cases j
    · exact hf₁
    · exact hf₂
    · exact hf₃
    · exact hf₄
  have hsum := eLpNorm_finset_sum_toReal_le (Finset.univ : Finset (Fin 4)) hp hg
  have heq_fn : (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) = fun ω ↦ ∑ j : Fin 4, g j ω :=
    funext fun ω ↦ (Fin.sum_univ_four fun j ↦ g j ω).symm
  rw [heq_fn]
  exact ⟨hsum.1, hsum.2.trans_eq (Fin.sum_univ_four fun j ↦ (eLpNorm (g j) p μ).toReal)⟩

private lemma memLp_and_eLpNorm_avg_toReal_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}
    {k : ℕ} {p : ℝ≥0} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {f : ℕ → Ω → E} (hf : ∀ i ∈ Finset.range k, MemLp (f i) p μ) :
    MemLp (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, f i ω) p μ ∧
    (eLpNorm (fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, f i ω) p μ).toReal ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (eLpNorm (f i) p μ).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum := eLpNorm_finset_sum_toReal_le (Finset.range k) hp hf
  have hmem : MemLp ((k : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range k, f i ω) p μ :=
    hsum.1.const_smul (k : ℝ)⁻¹
  have hle : (eLpNorm ((k : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range k, f i ω) p μ).toReal ≤
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k, (eLpNorm (f i) p μ).toReal := by
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_of_nonneg (inv_nonneg.mpr hk_pos.le)]
    exact mul_le_mul_of_nonneg_left hsum.2 (inv_nonneg.mpr hk_pos.le)
  exact ⟨hmem, hle⟩

private lemma eLpNorm_exponent_mono_toReal {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} {q p : ℝ≥0} (hqp : q ≤ p) (hf : MemLp f p μ) :
    (eLpNorm f q μ).toReal ≤ (eLpNorm f p μ).toReal := by
  have hqp_inf : (q : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hqp
  have h1 : eLpNorm (fun ω ↦ ‖f ω‖) q μ ≤ eLpNorm (fun ω ↦ ‖f ω‖) p μ :=
    eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := fun ω ↦ ‖f ω‖) hqp_inf
  rw [eLpNorm_norm f hf.aestronglyMeasurable,
    eLpNorm_norm f hf.aestronglyMeasurable] at h1
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top h1

private lemma memLp_onlineMeanEst_sub_processMean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (K : ℕ) {M i : ℕ} {p : ℝ≥0}
    (hM : 1 ≤ M) (hi : 1 ≤ i) (hp : 1 ≤ p) :
    MemLp (fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y) p μ := by
  set N : ℕ := (i - 1) * K + M
  have hYc_mix := hY.sub_const (processMean μ Y)
  have heq : (fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y) =
      fun ω ↦ ((M * i : ℝ))⁻¹ • ∑ l ∈ Finset.range N,
        (overlapCount M K i l : ℝ) • (Y l ω - processMean μ Y) :=
    funext fun ω ↦ by
      rw [onlineMeanEst_eq_runningMean M K Y hi ω]
      exact runningMean_sub_processMean_eq_sum μ M K Y hi hM ω
  rw [heq]
  have hsum := (eLpNorm_finset_sum_toReal_le (Finset.range N) hp fun l _ ↦
    (hYc_mix.memLp hp l).const_smul (overlapCount M K i l : ℝ)).1
  exact hsum.const_smul ((M * i : ℝ))⁻¹

private lemma memLp_and_eLpNorm_onlineSpectrumEst_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    MemLp (fun ω ↦ onlineSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ ∧
    (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      constOnlineB μ 𝒢 Y M K q / Real.sqrt k +
        ((momentBound μ Y (4 * q)) ^ 2 +
          2 * constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q)) * (M / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have h2q : (1 : ℝ≥0) ≤ 2 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have h4q : (1 : ℝ≥0) ≤ 4 * q := hq.trans (le_mul_of_one_le_left' (by norm_num))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hw' := (isValidWindow_def M K w).mp hw
  have hM1 : 1 ≤ M := hw'.1.trans hw'.2.1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hsqM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hsqM_le_M : Real.sqrt M ≤ (M : ℝ) := by
    have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    exact (Real.sqrt_le_sqrt hM_le_sq).trans_eq (Real.sqrt_sq hM_pos.le)
  let Φbar : Matrix (Fin n) (Fin n) ℂ := expectedSegmentSpectrum μ M K w Y s
  let Ytilde : ℕ → Ω → EuclideanSpace ℂ (Fin n) :=
    fun i ω ↦ centeredSegmentFourier μ M K w Y i s ω
  let Δμ : ℕ → Ω → EuclideanSpace ℂ (Fin n) :=
    fun i ω ↦ windowSum M w s • toComplexVec (processMean μ Y - onlineMeanEst M K Y i ω)
  let W₀ : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun i ω ↦ outerComplex (Ytilde i ω) (Ytilde i ω)
  let W : ℕ → Ω → Matrix (Fin n) (Fin n) ℂ := fun i ω ↦ W₀ i ω - Φbar
  let T₁ : Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, W i ω
  let T₂ : Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Ytilde i ω) (Δμ i ω)
  let T₃ : Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Δμ i ω) (Ytilde i ω)
  let T₄ : Ω → Matrix (Fin n) (Fin n) ℂ :=
    fun ω ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, outerComplex (Δμ i ω) (Δμ i ω)
  have hdecomp : ∀ ω : Ω,
      onlineSpectrumEst M K w Y k s ω - Φbar = T₁ ω + T₂ ω + T₃ ω + T₄ ω := fun ω ↦ by
    rw [onlineSpectrumEst_eq_avg M K w Y hk1 s ω]
    have hΦ : Φbar = (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, Φbar := by
      rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hk_pos.ne', one_smul]
    have hd : ∀ i : ℕ,
        segmentFourier M K w Y i s ω -
          windowSum M w s • toComplexVec (onlineMeanEst M K Y i ω) =
        Ytilde i ω + Δμ i ω := fun i ↦ by
      dsimp only [Ytilde, Δμ]
      rw [centeredSegmentFourier_def, toComplexVec_sub, smul_sub]
      abel
    calc (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
          (let d := segmentFourier M K w Y i s ω -
            windowSum M w s • toComplexVec (onlineMeanEst M K Y i ω)
          outerComplex d d) - Φbar
        = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
            outerComplex (Ytilde i ω + Δμ i ω) (Ytilde i ω + Δμ i ω) -
          (k : ℝ)⁻¹ • ∑ _i ∈ Finset.range k, Φbar := by
            conv_lhs => rw [hΦ]
            congr 2
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only
            rw [hd i]
      _ = (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k,
            (W i ω + outerComplex (Ytilde i ω) (Δμ i ω) +
              outerComplex (Δμ i ω) (Ytilde i ω) + outerComplex (Δμ i ω) (Δμ i ω)) := by
            rw [← smul_sub, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [outerComplex_add_add]
            dsimp only [W, W₀]
            abel
      _ = T₁ ω + T₂ ω + T₃ ω + T₄ ω := by
            simp only [Finset.sum_add_distrib, smul_add, T₁, T₂, T₃, T₄]
  -- Lemmas 1 and 2 properties
  have hL1 := lemma_L_mixing_constant_collection hY hstat hw hq s
  have hYtilde_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) Ytilde := hL1.1
  have hW₀_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) W₀ := hL1.2.1
  have hW₀_mom : momentBound μ W₀ (2 * q) ≤ (constC1 μ 𝒢 Y (2 * q)) ^ 2 := hL1.2.2.2.2.1
  have hW₀_sum : mixingSum μ (segmentFuture 𝒢 M K) W₀ (2 * q) ≤
      6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := hL1.2.2.2.2.2
  have hC1_nn : 0 ≤ constC1 μ 𝒢 Y (2 * q) := by rw [constC1_def]; positivity
  have hMeanC_nn : 0 ≤ constMeanC μ 𝒢 Y M K (2 * q) := by
    rw [constMeanC_def]
    exact mul_nonneg hC1_nn (by positivity)
  have hM4q_nn : 0 ≤ momentBound μ Y (4 * q) := momentBound_nonneg μ Y _
  -- Bound on T₁ via Theorem 1
  have hW_mix : IsDiscreteLMixing μ (segmentPast ℱ M K) (segmentFuture 𝒢 M K) W :=
    hW₀_mix.sub_const Φbar
  have hW_zero : ∀ i : ℕ, ∫ ω, W i ω ∂μ = 0 := fun i ↦ by
    dsimp only [W, W₀, Ytilde, Φbar]
    rw [integral_sub (hW₀_mix.integrable i) (integrable_const _), integral_const, probReal_univ,
      one_smul, integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w i s, sub_self]
  have hW_mom : momentBound μ W (2 * q) ≤ 2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2 := by
    have hΦ_eq : Φbar = ∫ ω', W₀ 0 ω' ∂μ :=
      (integral_outerComplex_centeredSegmentFourier_eq hY hstat M K w 0 s).symm
    have hsub_eq : W = fun i ω ↦ W₀ i ω - ∫ ω', W₀ 0 ω' ∂μ :=
      funext fun i ↦ funext fun ω ↦ by dsimp only [W]; rw [hΦ_eq]
    rw [hsub_eq]
    exact (momentBound_sub_mean_le hW₀_mix h2q).trans
      (mul_le_mul_of_nonneg_left hW₀_mom zero_le_two)
  have hW_sum : mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) ≤
      6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q) := by
    rw [mixingSum_sub_const hW₀_mix Φbar (2 * q)]
    exact hW₀_sum
  have hT₁_eq : T₁ = fun ω ↦ ∑ i ∈ Finset.range k, ((k : ℂ))⁻¹ • W i ω :=
    funext fun ω ↦ by
      dsimp only [T₁]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext a b
      simp [Complex.real_smul]
  have hT₁_mem : MemLp T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    rw [hT₁_eq]
    exact (eLpNorm_finset_sum_toReal_le (Finset.range k) h2q fun i _ ↦
      (hW_mix.memLp h2q i).const_smul ((k : ℂ))⁻¹).1
  have hT₁_le : (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
        (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
    rw [hT₁_eq]
    have hzl_app := theorem_L_mixing_sum_matrix hW_mix hW_zero
      (fun _ ↦ ((k : ℂ))⁻¹) k q hq
    have hw_sum : ∑ _i ∈ Finset.range k, ‖((k : ℂ))⁻¹‖ ^ 2 = (k : ℝ)⁻¹ := by
      have hnorm_inv : ‖((k : ℂ))⁻¹‖ = (k : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_natCast]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hnorm_inv]
      field_simp [hk_pos.ne']
    rw [hw_sum] at hzl_app
    have h2q_sub_nn : (0 : ℝ) ≤ 2 * (q : ℝ) - 1 := by
      have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hrad_le : 2 * (2 * (q : ℝ) - 1) * momentBound μ W (2 * q) *
        mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) * (k : ℝ)⁻¹ ≤
        4 * (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
          constC2 μ 𝒢 Y M K (2 * q)) * ((Real.sqrt k)⁻¹) ^ 2 := by
      have hmul1 : 2 * (2 * (q : ℝ) - 1) * momentBound μ W (2 * q) *
          mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) ≤
          2 * (2 * (q : ℝ) - 1) * (2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2) *
            (6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q)) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_left hW_mom (mul_nonneg zero_le_two h2q_sub_nn))
          hW_sum (mixingSum_nonneg μ _ _ _)
          (mul_nonneg (mul_nonneg zero_le_two h2q_sub_nn) (mul_nonneg zero_le_two (sq_nonneg _)))
      have hsqk_inv : ((Real.sqrt k)⁻¹) ^ 2 = (k : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hk_pos.le]
      rw [hsqk_inv]
      have halg : 2 * (2 * (q : ℝ) - 1) * (2 * (constC1 μ 𝒢 Y (2 * q)) ^ 2) *
          (6 * constC1 μ 𝒢 Y (2 * q) * constC2 μ 𝒢 Y M K (2 * q)) =
          4 * (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
            constC2 μ 𝒢 Y M K (2 * q)) := by ring
      rw [← halg]
      exact mul_le_mul_of_nonneg_right hmul1 (inv_nonneg.mpr hk_pos.le)
    have hC2_nn : 0 ≤ constC2 μ 𝒢 Y M K (2 * q) := by
      rw [constC2_def]
      exact add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hC1_nn)
        (mul_nonneg (by positivity) (mixingSum_nonneg μ _ _ _))
    have hbase_nn : 0 ≤ 4 * (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
        constC2 μ 𝒢 Y M K (2 * q)) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2q_sub_nn)
        (pow_nonneg hC1_nn 3)) hC2_nn)
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    calc (eLpNorm (fun ω ↦ ∑ i ∈ Finset.range k, ((k : ℂ))⁻¹ • W i ω)
            ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
        ≤ 2 * Real.sqrt (2 * (2 * (q : ℝ) - 1) * momentBound μ W (2 * q) *
            mixingSum μ (segmentFuture 𝒢 M K) W (2 * q) * (k : ℝ)⁻¹) := hzl_app
      _ ≤ 2 * Real.sqrt (4 * (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
            constC2 μ 𝒢 Y M K (2 * q)) * ((Real.sqrt k)⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le) zero_le_two
      _ = 2 * (2 * Real.sqrt (6 * (2 * (q : ℝ) - 1) * (constC1 μ 𝒢 Y (2 * q)) ^ 3 *
            constC2 μ 𝒢 Y M K (2 * q)) * (Real.sqrt k)⁻¹) := by
          rw [Real.sqrt_mul hbase_nn, Real.sqrt_mul (by norm_num),
            hsqrt4, Real.sqrt_sq (inv_nonneg.mpr hsqk_pos.le)]
      _ = 4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
            (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k := by
          rw [div_eq_mul_inv]; ring
  -- L_{4q} bounds on Ytilde i and Δμ i
  have hYtilde_mem4q : ∀ i : ℕ, MemLp (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ := fun i ↦
    hYtilde_mix.memLp h4q i
  have hYtilde_le4q : ∀ i : ℕ,
      (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        constC1 μ 𝒢 Y (2 * q) := fun i ↦ by
    have hm1 := momentBound_centeredSegmentFourier_le hY hstat hw h2q s
    have h4 : (4 * q : ℝ≥0) = 2 * (2 * q) := by ring
    refine (hYtilde_mix.eLpNorm_le_momentBound h4q i).trans ?_
    rw [h4]
    exact hm1
  have hΔμ_mem4q : ∀ i : ℕ, MemLp (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      have h0 : Δμ 0 = fun _ ↦ windowSum M w s • toComplexVec (processMean μ Y) :=
        funext fun ω ↦ by simp [Δμ, onlineMeanEst_zero]
      rw [h0]
      exact memLp_const _
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
      have hdiff_mem :
          MemLp (fun ω ↦ processMean μ Y - onlineMeanEst M K Y i ω)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
        have hneg_eq : (fun ω ↦ processMean μ Y - onlineMeanEst M K Y i ω) =
            -(fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y) :=
          funext fun ω ↦ (neg_sub _ _).symm
        rw [hneg_eq]
        exact (memLp_onlineMeanEst_sub_processMean hY K hM1 hi1 h4q).neg
      have hcx_mem : MemLp (fun ω ↦ toComplexVec (processMean μ Y - onlineMeanEst M K Y i ω))
          ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
        rw [memLp_iff]
        exact (eLpNorm_toComplexVec _ hdiff_mem.aestronglyMeasurable _).trans_lt
          hdiff_mem.eLpNorm_lt_top
      exact hcx_mem.const_smul (windowSum M w s)
  have hΔμ0_le : (eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      Real.sqrt M * momentBound μ Y (4 * q) := by
    have h0 : Δμ 0 = fun _ ↦ windowSum M w s • toComplexVec (processMean μ Y) :=
      funext fun ω ↦ by simp [Δμ, onlineMeanEst_zero]
    have h4q0 : ((4 * q : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
      ENNReal.coe_ne_zero.mpr (zero_lt_one.trans_le h4q).ne'
    have hpm : ‖processMean μ Y‖ ≤ momentBound μ Y (4 * q) :=
      norm_processMean_le_momentBound hY h4q
    rw [h0, eLpNorm_const _ h4q0 (IsProbabilityMeasure.ne_zero μ), measure_univ, ENNReal.one_rpow,
      mul_one, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, norm_toComplexVec]
    exact mul_le_mul (norm_windowSum_le_sqrt hw s) hpm (norm_nonneg _) hsqM_pos.le
  have hΔμi_le : ∀ {i : ℕ}, 1 ≤ i →
      (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        constMeanC μ 𝒢 Y M K (2 * q) * (Real.sqrt i)⁻¹ := fun {i} hi1 ↦ by
    have hdiff_mem := memLp_onlineMeanEst_sub_processMean hY K hM1 hi1 h4q
    have hsmul_eq : Δμ i = windowSum M w s •
        fun ω ↦ toComplexVec (processMean μ Y - onlineMeanEst M K Y i ω) := rfl
    have hdiff_neg_mem :
        MemLp (fun ω ↦ processMean μ Y - onlineMeanEst M K Y i ω)
          ((4 * q : ℝ≥0) : ℝ≥0∞) μ := by
      have hneg_eq : (fun ω ↦ processMean μ Y - onlineMeanEst M K Y i ω) =
          -(fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y) :=
        funext fun ω ↦ (neg_sub _ _).symm
      rw [hneg_eq]
      exact hdiff_mem.neg
    have hneg_norm : eLpNorm (fun ω ↦ toComplexVec (processMean μ Y - onlineMeanEst M K Y i ω))
        ((4 * q : ℝ≥0) : ℝ≥0∞) μ =
        eLpNorm (fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y)
          ((4 * q : ℝ≥0) : ℝ≥0∞) μ :=
      (eLpNorm_toComplexVec _ hdiff_neg_mem.aestronglyMeasurable _).trans
        (eLpNorm_congr_norm_ae hdiff_neg_mem.aestronglyMeasurable hdiff_mem.aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ norm_sub_rev _ _))
    have hlem2 := lemma_mean_estimate_error hY hstat hw'.1 hw'.2.1 hi1 h2q
    have h4q_eq : (2 * (2 * q) : ℝ≥0) = 4 * q := by ring
    rw [h4q_eq] at hlem2
    have hsmul_norm : (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal =
        ‖windowSum M w s‖ *
          (eLpNorm (fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y)
            ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
      rw [hsmul_eq, eLpNorm_const_smul, ENNReal.toReal_mul, ← ofReal_norm,
        ENNReal.toReal_ofReal (norm_nonneg _), hneg_norm]
    have hprod_le : ‖windowSum M w s‖ *
        (eLpNorm (fun ω ↦ onlineMeanEst M K Y i ω - processMean μ Y)
          ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        Real.sqrt M * (constMeanC μ 𝒢 Y M K (2 * q) / (Real.sqrt M * Real.sqrt i)) :=
      mul_le_mul (norm_windowSum_le_sqrt hw s) hlem2 ENNReal.toReal_nonneg hsqM_pos.le
    have hcancel : Real.sqrt M * (constMeanC μ 𝒢 Y M K (2 * q) / (Real.sqrt M * Real.sqrt i)) =
        constMeanC μ 𝒢 Y M K (2 * q) * (Real.sqrt i)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv,
        show Real.sqrt M * (constMeanC μ 𝒢 Y M K (2 * q) *
          ((Real.sqrt M)⁻¹ * (Real.sqrt i)⁻¹)) =
          (Real.sqrt M * (Real.sqrt M)⁻¹) *
            (constMeanC μ 𝒢 Y M K (2 * q) * (Real.sqrt i)⁻¹) by ring,
        mul_inv_cancel₀ hsqM_pos.ne', one_mul]
    exact hsmul_norm.le.trans (hprod_le.trans_eq hcancel)
  -- Bounds on T₂, T₃, T₄
  have hT₂_avg := memLp_and_eLpNorm_avg_toReal_le hk1 h2q
    (f := fun i ω ↦ outerComplex (Ytilde i ω) (Δμ i ω))
    (fun i _ ↦ (memLp_and_eLpNorm_outerComplex_le hq (hYtilde_mem4q i) (hΔμ_mem4q i)).1)
  have hT₃_avg := memLp_and_eLpNorm_avg_toReal_le hk1 h2q
    (f := fun i ω ↦ outerComplex (Δμ i ω) (Ytilde i ω))
    (fun i _ ↦ (memLp_and_eLpNorm_outerComplex_le hq (hΔμ_mem4q i) (hYtilde_mem4q i)).1)
  have hT₄_avg := memLp_and_eLpNorm_avg_toReal_le hk1 h2q
    (f := fun i ω ↦ outerComplex (Δμ i ω) (Δμ i ω))
    (fun i _ ↦ (memLp_and_eLpNorm_outerComplex_le hq (hΔμ_mem4q i) (hΔμ_mem4q i)).1)
  have hT₂_mem : MemLp T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hT₂_avg.1
  have hT₃_mem : MemLp T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hT₃_avg.1
  have hT₄_mem : MemLp T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ := hT₄_avg.1
  have hcross_sum :
      (k : ℝ)⁻¹ * ∑ i ∈ Finset.range k,
        (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
          (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
        constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk1]
    have h0_le :
        (eLpNorm (Ytilde 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
          (eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q)) :=
      mul_le_mul (hYtilde_le4q 0) hΔμ0_le ENNReal.toReal_nonneg hC1_nn
    have hIco_le :
        ∑ i ∈ Finset.Ico 1 k,
          (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
            (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) * (3 * Real.sqrt k) := by
      calc ∑ i ∈ Finset.Ico 1 k,
              (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
                (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal
          ≤ ∑ i ∈ Finset.Ico 1 k,
              constC1 μ 𝒢 Y (2 * q) * (constMeanC μ 𝒢 Y M K (2 * q) * (Real.sqrt i)⁻¹) :=
            Finset.sum_le_sum fun i hi ↦
              mul_le_mul (hYtilde_le4q i) (hΔμi_le (Finset.mem_Ico.mp hi).1)
                ENNReal.toReal_nonneg hC1_nn
        _ = constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) *
              ∑ i ∈ Finset.Ico 1 k, (Real.sqrt i)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) * (3 * Real.sqrt k) :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_le_three_sqrt hk1)
              (mul_nonneg hC1_nn hMeanC_nn)
    have hinv_sqk : (k : ℝ)⁻¹ * (3 * Real.sqrt k) = 3 / Real.sqrt k := by
      rw [eq_div_iff hsqk_pos.ne', mul_assoc, mul_assoc, Real.mul_self_sqrt hk_pos.le,
        inv_mul_eq_div, mul_div_cancel_right₀ _ hk_pos.ne']
    have h0_M : (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q))) ≤
        constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) := by
      have h1 : constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q)) ≤
          constC1 μ 𝒢 Y (2 * q) * ((M : ℝ) * momentBound μ Y (4 * q)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsqM_le_M hM4q_nn) hC1_nn
      calc (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q)))
          ≤ (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * ((M : ℝ) * momentBound μ Y (4 * q))) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hk_pos.le)
        _ = constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) := by
            rw [div_eq_mul_inv]; ring
    calc (k : ℝ)⁻¹ * ((eLpNorm (Ytilde 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
            (eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          ∑ i ∈ Finset.Ico 1 k,
            (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
              (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal)
        ≤ (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q)) +
            constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) * (3 * Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0_le hIco_le) (inv_nonneg.mpr hk_pos.le)
      _ = constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) * ((k : ℝ)⁻¹ * (3 * Real.sqrt k)) +
            (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q))) := by
          ring
      _ = 3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
            (k : ℝ)⁻¹ * (constC1 μ 𝒢 Y (2 * q) * (Real.sqrt M * momentBound μ Y (4 * q))) := by
          rw [hinv_sqk, div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ ≤ 3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
            constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) :=
          add_le_add_right h0_M _
  have hT₂_le : (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
        constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) :=
    hT₂_avg.2.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (memLp_and_eLpNorm_outerComplex_le hq (hYtilde_mem4q i) (hΔμ_mem4q i)).2)
      (inv_nonneg.mpr hk_pos.le)).trans hcross_sum)
  have hT₃_le : (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
        constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ)) := by
    have hcomm : ∑ i ∈ Finset.range k,
        (eLpNorm (fun ω ↦ outerComplex (Δμ i ω) (Ytilde i ω))
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        ∑ i ∈ Finset.range k,
          (eLpNorm (Ytilde i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal *
            (eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
      Finset.sum_le_sum fun i _ ↦
        (memLp_and_eLpNorm_outerComplex_le hq (hΔμ_mem4q i) (hYtilde_mem4q i)).2.trans_eq
          (mul_comm _ _)
    exact hT₃_avg.2.trans ((mul_le_mul_of_nonneg_left hcomm
      (inv_nonneg.mpr hk_pos.le)).trans hcross_sum)
  have hT₄_le : (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k +
        (momentBound μ Y (4 * q)) ^ 2 * ((M : ℝ) / (k : ℝ)) := by
    have hsq_sum : ∑ i ∈ Finset.range k,
        (eLpNorm (fun ω ↦ outerComplex (Δμ i ω) (Δμ i ω))
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
        ∑ i ∈ Finset.range k, ((eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        (memLp_and_eLpNorm_outerComplex_le hq (hΔμ_mem4q i) (hΔμ_mem4q i)).2.trans_eq (sq _).symm
    refine hT₄_avg.2.trans ((mul_le_mul_of_nonneg_left hsq_sum
      (inv_nonneg.mpr hk_pos.le)).trans ?_)
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk1]
    have h0_sq : ((eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 ≤
        (M : ℝ) * (momentBound μ Y (4 * q)) ^ 2 := by
      calc ((eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2
          ≤ (Real.sqrt M * momentBound μ Y (4 * q)) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hΔμ0_le 2
        _ = (Real.sqrt M) ^ 2 * (momentBound μ Y (4 * q)) ^ 2 := by ring
        _ = (M : ℝ) * (momentBound μ Y (4 * q)) ^ 2 := by rw [Real.sq_sqrt hM_pos.le]
    have hIco_sq : ∑ i ∈ Finset.Ico 1 k,
        ((eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 ≤
        (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 * (2 * Real.sqrt k) := by
      calc ∑ i ∈ Finset.Ico 1 k, ((eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2
          ≤ ∑ i ∈ Finset.Ico 1 k, (constMeanC μ 𝒢 Y M K (2 * q) * (Real.sqrt i)⁻¹) ^ 2 :=
            Finset.sum_le_sum fun i hi ↦
              pow_le_pow_left₀ ENNReal.toReal_nonneg (hΔμi_le (Finset.mem_Ico.mp hi).1) 2
        _ = (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 * ∑ i ∈ Finset.Ico 1 k, (i : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg i)]
        _ ≤ (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 * (2 * Real.sqrt k) :=
            mul_le_mul_of_nonneg_left (sum_inv_le_two_sqrt hk) (sq_nonneg _)
    have hinv_sqk : (k : ℝ)⁻¹ * (2 * Real.sqrt k) = 2 / Real.sqrt k := by
      rw [eq_div_iff hsqk_pos.ne', mul_assoc, mul_assoc, Real.mul_self_sqrt hk_pos.le,
        inv_mul_eq_div, mul_div_cancel_right₀ _ hk_pos.ne']
    calc (k : ℝ)⁻¹ * (((eLpNorm (Δμ 0) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2 +
          ∑ i ∈ Finset.Ico 1 k, ((eLpNorm (Δμ i) ((4 * q : ℝ≥0) : ℝ≥0∞) μ).toReal) ^ 2)
        ≤ (k : ℝ)⁻¹ * ((M : ℝ) * (momentBound μ Y (4 * q)) ^ 2 +
            (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 * (2 * Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left (add_le_add h0_sq hIco_sq) (inv_nonneg.mpr hk_pos.le)
      _ = (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 * ((k : ℝ)⁻¹ * (2 * Real.sqrt k)) +
            (momentBound μ Y (4 * q)) ^ 2 * ((M : ℝ) / (k : ℝ)) := by
          rw [div_eq_mul_inv]; ring
      _ = 2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k +
            (momentBound μ Y (4 * q)) ^ 2 * ((M : ℝ) / (k : ℝ)) := by
          rw [hinv_sqk, div_eq_mul_inv, div_eq_mul_inv]; ring
  -- Combine T₁ + T₂ + T₃ + T₄ in L_{2q} and pass to L_q
  have hadd4 := eLpNorm_add4_toReal_le h2q hT₁_mem hT₂_mem hT₃_mem hT₄_mem
  have hdiff_eq : (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar) =
      fun ω ↦ T₁ ω + T₂ ω + T₃ ω + T₄ ω := funext hdecomp
  have hdiff_mem2q : MemLp (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
      ((2 * q : ℝ≥0) : ℝ≥0∞) μ := by
    rw [hdiff_eq]
    exact hadd4.1
  have hdiff_tri :
      (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
        (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := by
    rw [hdiff_eq]
    exact hadd4.2
  have hq_le_2q : q ≤ 2 * q := le_mul_of_one_le_left' one_le_two
  have hmono :
      (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar) q μ).toReal ≤
      (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal :=
    eLpNorm_exponent_mono_toReal hq_le_2q hdiff_mem2q
  have hdiff_mem_q : MemLp (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar) q μ := by
    rw [memLp_iff]
    have hnorm_eq_q : eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar) q μ =
        eLpNorm (fun ω ↦ ‖onlineSpectrumEst M K w Y k s ω - Φbar‖) q μ :=
      (eLpNorm_norm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
        hdiff_mem2q.aestronglyMeasurable).symm
    have hnorm_eq_2q : eLpNorm (fun ω ↦ ‖onlineSpectrumEst M K w Y k s ω - Φbar‖)
        ((2 * q : ℝ≥0) : ℝ≥0∞) μ =
        eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
          ((2 * q : ℝ≥0) : ℝ≥0∞) μ :=
      eLpNorm_norm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - Φbar)
        hdiff_mem2q.aestronglyMeasurable
    have hnorm_le := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ)
      (f := fun ω ↦ ‖onlineSpectrumEst M K w Y k s ω - Φbar‖)
      (by exact_mod_cast hq_le_2q : (q : ℝ≥0∞) ≤ ((2 * q : ℝ≥0) : ℝ≥0∞))
    exact hnorm_eq_q.trans_lt ((hnorm_le.trans_eq hnorm_eq_2q).trans_lt hdiff_mem2q.eLpNorm_lt_top)
  dsimp only [Φbar] at hmono hdiff_tri hdiff_mem_q
  refine ⟨hdiff_mem_q, ?_⟩
  calc (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω -
          expectedSegmentSpectrum μ M K w Y s) q μ).toReal
      ≤ (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω -
          expectedSegmentSpectrum μ M K w Y s) ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hmono
    _ ≤ (eLpNorm T₁ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₂ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₃ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal +
          (eLpNorm T₄ ((2 * q : ℝ≥0) : ℝ≥0∞) μ).toReal := hdiff_tri
    _ ≤ constOnlineB μ 𝒢 Y M K q / Real.sqrt k +
          ((momentBound μ Y (4 * q)) ^ 2 +
            2 * constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q)) * ((M : ℝ) / (k : ℝ)) := by
        rw [constOnlineB_def]
        have halg : (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
              (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) +
            6 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) +
            2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2) / Real.sqrt k +
            ((momentBound μ Y (4 * q)) ^ 2 +
              2 * constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q)) * ((M : ℝ) / (k : ℝ)) =
            (4 * Real.sqrt (6 * (2 * (q : ℝ) - 1) *
              (constC1 μ 𝒢 Y (2 * q)) ^ 3 * constC2 μ 𝒢 Y M K (2 * q)) / Real.sqrt k) +
            (3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
              constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ))) +
            (3 * constC1 μ 𝒢 Y (2 * q) * constMeanC μ 𝒢 Y M K (2 * q) / Real.sqrt k +
              constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q) * ((M : ℝ) / (k : ℝ))) +
            (2 * (constMeanC μ 𝒢 Y M K (2 * q)) ^ 2 / Real.sqrt k +
              (momentBound μ Y (4 * q)) ^ 2 * ((M : ℝ) / (k : ℝ))) := by
          simp only [div_eq_mul_inv]; ring
        rw [halg]
        linarith

/-- Theorem 3 (`theorem_main_online`, Section 3.2): $L^q$ convergence bound for the online
spectrum estimator $\hat{\mathbf{\Phi}}_k(s)$ with unknown mean for $k \ge 2$ and real $q \ge 1$. -/
theorem theorem_main_online {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {q : ℝ≥0} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 2 ≤ k) (hq : 1 ≤ q)
    (s : ℝ) :
    (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω -
      expectedSegmentSpectrum μ M K w Y s) q μ).toReal ≤
      constOnlineB μ 𝒢 Y M K q / Real.sqrt k +
        ((momentBound μ Y (4 * q)) ^ 2 +
          2 * constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q)) * (M / (k : ℝ)) :=
  (memLp_and_eLpNorm_onlineSpectrumEst_sub hY hstat hw hk hq s).2

end OnlineTheorem

section HighProbability

private lemma theorem_highProb_normed {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω}
    (X : Ω → E) {r f_k : ℝ} (hr : 0 < r)
    (hX : ∀ q : ℝ, 1 ≤ q →
      MemLp X (ENNReal.ofReal q) μ ∧
      (eLpNorm X (ENNReal.ofReal q) μ).toReal ≤ f_k * q ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | f_k * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) < ‖X ω‖} ≤ ν := by
  have h1_bound : (eLpNorm X (ENNReal.ofReal 1) μ).toReal ≤ f_k := by
    have h := (hX 1 le_rfl).2
    rwa [Real.one_rpow, mul_one] at h
  have hfk_nn : 0 ≤ f_k := ENNReal.toReal_nonneg.trans h1_bound
  rcases eq_or_lt_of_le hfk_nn with hfk0 | hfk_pos
  · subst hfk0
    have hnorm0 : (eLpNorm X 1 μ).toReal = 0 := by
      have hle : (eLpNorm X 1 μ).toReal ≤ 0 := by
        rw [← ENNReal.ofReal_one]
        exact h1_bound
      exact le_antisymm hle ENNReal.toReal_nonneg
    have hmem1 : MemLp X 1 μ := by
      rw [← ENNReal.ofReal_one]
      exact (hX 1 le_rfl).1
    have heLp0 : eLpNorm X 1 μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hnorm0).resolve_right hmem1.eLpNorm_ne_top
    have hlint0 : (∫⁻ ω, ‖X ω‖ₑ ∂μ) = 0 := by
      rwa [← eLpNorm_one_eq_lintegral_eNorm hmem1.aestronglyMeasurable]
    have hae_enorm0 : (fun ω ↦ ‖X ω‖ₑ) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff' hmem1.aestronglyMeasurable.eNorm).mp hlint0
    have hsub : {ω | (0 : ℝ) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) < ‖X ω‖} ⊆
        {ω | ‖X ω‖ₑ ≠ 0} := by
      intro ω hω
      change (0 : ℝ) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) < ‖X ω‖ at hω
      rw [zero_mul, zero_mul] at hω
      exact (eNorm_pos.mpr (norm_pos_iff.mp hω)).ne'
    have hmeas0 : μ {ω | (0 : ℝ) * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) < ‖X ω‖} = 0 :=
      measure_mono_null hsub (ae_iff.mp hae_enorm0)
    simp only [Measure.real, hmeas0, ENNReal.toReal_zero, hν0.le]
  · set u : ℝ := Real.log ν⁻¹ / r
    set q : ℝ := max 1 u
    have hinv_gt1 : 1 < ν⁻¹ := (one_lt_inv₀ hν0).mpr hν1
    have hlog_pos : 0 < Real.log ν⁻¹ := Real.log_pos hinv_gt1
    have hu_pos : 0 < u := div_pos hlog_pos hr
    have hq1 : 1 ≤ q := le_max_left 1 u
    have huq : u ≤ q := le_max_right 1 u
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
    have hmax_eq : max 1 ((Real.log ν⁻¹) ^ r / r ^ r) = q ^ r := by
      have hu_rpow : u ^ r = (Real.log ν⁻¹) ^ r / r ^ r :=
        Real.div_rpow hlog_pos.le hr.le r
      rw [← hu_rpow]
      rcases le_total 1 u with h1u | hu1
      · have hq_eq : q = u := max_eq_right h1u
        have hpow : (1 : ℝ) ≤ u ^ r := Real.one_le_rpow h1u hr.le
        rw [hq_eq, max_eq_right hpow]
      · have hq_eq : q = 1 := max_eq_left hu1
        have hpow : u ^ r ≤ (1 : ℝ) := Real.rpow_le_one hu_pos.le hu1 hr.le
        rw [hq_eq, max_eq_left hpow, Real.one_rpow]
    rw [hmax_eq]
    set ε : ℝ := f_k * Real.exp r * q ^ r
    have hε_pos : 0 < ε :=
      mul_pos (mul_pos hfk_pos (Real.exp_pos r)) (Real.rpow_pos_of_pos hq_pos r)
    set S : Set Ω := {ω | ε < ‖X ω‖}
    have hmemq := (hX q hq1).1
    have hboundq := (hX q hq1).2
    have hq_ofReal_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
    have hq_ofReal_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
    have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
    have hS_meas : NullMeasurableSet S μ :=
      nullMeasurableSet_lt aemeasurable_const hmemq.norm.aemeasurable
    have hmarkov_lint : ENNReal.ofReal (ε ^ q) * μ S ≤ ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ := by
      calc ENNReal.ofReal (ε ^ q) * μ S
          = ∫⁻ ω, S.indicator (fun _ ↦ ENNReal.ofReal (ε ^ q)) ω ∂μ :=
            (lintegral_indicator_const₀ hS_meas (ENNReal.ofReal (ε ^ q))).symm
        _ ≤ ∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ := by
            refine lintegral_mono fun ω ↦ ?_
            by_cases hω : ω ∈ S
            · rw [Set.indicator_of_mem hω]
              have hle : ε ≤ ‖X ω‖ := le_of_lt hω
              have hpow : ε ^ q ≤ ‖X ω‖ ^ q := Real.rpow_le_rpow hε_pos.le hle hq_pos.le
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (X ω)) hq_pos.le]
              exact ENNReal.ofReal_le_ofReal hpow
            · rw [Set.indicator_of_notMem hω]
              exact bot_le
    have hmarkov_real : ε * μ.real S ^ (1 / q) ≤ (eLpNorm X (ENNReal.ofReal q) μ).toReal := by
      have hrpow := ENNReal.rpow_le_rpow hmarkov_lint (one_div_nonneg.mpr hq_pos.le)
      have heps_rpow : ENNReal.ofReal (ε ^ q) ^ (1 / q) = ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hε_pos q),
          ← Real.rpow_mul hε_pos.le, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq_pos.le), heps_rpow] at hrpow
      have h_eq_eLp : (∫⁻ ω, ‖X ω‖ₑ ^ q ∂μ) ^ (1 / q) = eLpNorm X (ENNReal.ofReal q) μ := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ofReal_ne0 hq_ofReal_top
          hmemq.aestronglyMeasurable, hq_toReal]
      rw [h_eq_eLp] at hrpow
      have hmono := ENNReal.toReal_mono hmemq.eLpNorm_ne_top hrpow
      have hμS_rpow : ((μ S) ^ (1 / q)).toReal = μ.real S ^ (1 / q) := by
        rw [Measure.real, ENNReal.toReal_rpow]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le, hμS_rpow] at hmono
      exact hmono
    have hμS_rpow_le : μ.real S ^ (1 / q) ≤ Real.exp (-r) := by
      have h1 : ε * μ.real S ^ (1 / q) ≤ f_k * q ^ r := hmarkov_real.trans hboundq
      have h2 : μ.real S ^ (1 / q) ≤ (f_k * q ^ r) / ε :=
        (le_div_iff₀' hε_pos).mpr h1
      have hratio : (f_k * q ^ r) / ε = Real.exp (-r) := by
        dsimp only [ε]
        rw [Real.exp_neg]
        field_simp [hfk_pos.ne', (Real.exp_pos r).ne', (Real.rpow_pos_of_pos hq_pos r).ne']
      rwa [hratio] at h2
    calc μ.real S
        = (μ.real S ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul measureReal_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      _ ≤ (Real.exp (-r)) ^ q :=
          Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg _) hμS_rpow_le hq_pos.le
      _ = Real.exp (-r * q) := (Real.exp_mul (-r) q).symm
      _ ≤ Real.exp (-r * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left huq (by linarith))
      _ = ν := by
          have hexp_eq : -r * u = Real.log ν := by
            dsimp only [u]
            rw [Real.log_inv]
            field_simp [hr.ne']
          rw [hexp_eq, Real.exp_log hν0]

variable {n : ℕ}

/-- Theorem 4 (`thm:highProb`, Section 3.2): high-probability tail bound derived from
polynomial $L^q$-moment growth $\|E\|_{L_q} \le f_k q^r$ for all $q \ge 1$. -/
theorem theorem_highProb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (E : Ω → Matrix (Fin n) (Fin n) ℂ)
    {r f_k : ℝ} (hr : 0 < r)
    (hE : ∀ q : ℝ, 1 ≤ q →
      MemLp E (ENNReal.ofReal q) μ ∧
      (eLpNorm E (ENNReal.ofReal q) μ).toReal ≤ f_k * q ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | f_k * Real.exp r * max 1 ((Real.log ν⁻¹) ^ r / r ^ r) < ‖E ω‖} ≤ ν :=
  theorem_highProb_normed E hr hE hν0 hν1

/-- Corollary of Theorem 4 (`thm:highProb`) for the batch spectrum estimator with
$f_k = a_1 / \sqrt{k}$. -/
theorem theorem_highProb_batch {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (M K k : ℕ) (w : ℕ → ℝ → ℂ) (s : ℝ)
    {a₁ r : ℝ} (hr : 0 < r)
    (hbound : ∀ q : ℝ, 1 ≤ q →
      MemLp (fun ω ↦ batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
        (ENNReal.ofReal q) μ ∧
      (eLpNorm (fun ω ↦ batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
        (ENNReal.ofReal q) μ).toReal ≤
        (a₁ / Real.sqrt k) * q ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k) * Real.exp r *
      max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν :=
  theorem_highProb
    (fun ω ↦ batchSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
    hr hbound hν0 hν1

/-- Corollary of Theorem 4 (`thm:highProb`) for the online spectrum estimator with
$f_k = a_1 / \sqrt{k} + a_2 (M / k)$. -/
theorem theorem_highProb_online {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω}
    (Y : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (M K k : ℕ) (w : ℕ → ℝ → ℂ) (s : ℝ)
    {a₁ a₂ r : ℝ} (hr : 0 < r)
    (hbound : ∀ q : ℝ, 1 ≤ q →
      MemLp (fun ω ↦ onlineSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
        (ENNReal.ofReal q) μ ∧
      (eLpNorm (fun ω ↦ onlineSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
        (ENNReal.ofReal q) μ).toReal ≤
        (a₁ / Real.sqrt k + a₂ * ((M : ℝ) / (k : ℝ))) * q ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k + a₂ * ((M : ℝ) / (k : ℝ))) * Real.exp r *
      max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖onlineSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν :=
  theorem_highProb
    (fun ω ↦ onlineSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s)
    hr hbound hν0 hν1

/-- Direct Theorem-3-to-Theorem-4 corollary (`theorem_main_online` to `thm:highProb`): derives the
high-probability tail bound for the online spectrum estimator from polynomial growth in $q \ge 1$ of
the Theorem 3 upper bound. -/
theorem theorem_highProb_of_theorem_main_online {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ 𝒢 : ℕ → MeasurableSpace Ω} {Y : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    (hY : IsDiscreteLMixing μ ℱ 𝒢 Y) (hstat : IsSecondOrderStationary μ Y)
    {M K k : ℕ} {w : ℕ → ℝ → ℂ} (hw : IsValidWindow M K w) (hk : 2 ≤ k) (s : ℝ)
    {a₁ a₂ r : ℝ} (hr : 0 < r)
    (hpoly : ∀ q : ℝ≥0, 1 ≤ q →
      constOnlineB μ 𝒢 Y M K q / Real.sqrt k +
        ((momentBound μ Y (4 * q)) ^ 2 +
          2 * constC1 μ 𝒢 Y (2 * q) * momentBound μ Y (4 * q)) * (M / (k : ℝ)) ≤
        (a₁ / Real.sqrt k + a₂ * ((M : ℝ) / (k : ℝ))) * (q : ℝ) ^ r)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    μ.real {ω | (a₁ / Real.sqrt k + a₂ * ((M : ℝ) / (k : ℝ))) * Real.exp r *
      max 1 ((Real.log ν⁻¹) ^ r / r ^ r) <
      ‖onlineSpectrumEst M K w Y k s ω - expectedSegmentSpectrum μ M K w Y s‖} ≤ ν := by
  refine theorem_highProb_online Y M K k w s hr (fun q hq ↦ ?_) hν0 hν1
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let qnn : ℝ≥0 := ⟨q, hq0⟩
  have hqnn : (1 : ℝ≥0) ≤ qnn := hq
  have hmem_and_le := memLp_and_eLpNorm_onlineSpectrumEst_sub hY hstat hw hk hqnn s
  have hofReal : ENNReal.ofReal q = (qnn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  rw [hofReal]
  exact ⟨hmem_and_le.1, hmem_and_le.2.trans (hpoly qnn hqnn)⟩

end HighProbability

end Papers.arxiv_2504_00217
