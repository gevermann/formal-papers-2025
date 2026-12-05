module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "A Quantitative Cramér-Wold Theorem for Zolotarev Distances", arXiv:2506.17745,
   https://arxiv.org/abs/2506.17745. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17745.Defs
public import Papers.arxiv_2506_17745.FourierBounds
public import Papers.arxiv_2506_17745.ZolotarevSeminorm

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Smoothing by Signed Measures and Convolution–Plancherel Bridge (Section 3 & Section 7)

Formalization of Section 3 (moment preservation, Proposition 3.1, Lemma 3.2, Corollary 3.3) and the
Section 7 convolution moment bound and Plancherel bridge from Sergey G. Bobkov and Friedrich Götze,
*A Quantitative Cramér–Wold Theorem for Zolotarev Distances* (`arXiv:2506.17745`).

## Main declarations

- `tvNorm_signedScale`, `totalVariation_conv_le`, `signedIntegral_conv`,
  `signedIntegral_conv_signedScale`, `hasFiniteMomentSM_conv_signedScale`,
  `signedIntegral_multiIndexPow_conv_signedScale`, `hasZeroMomentsUpTo_conv_signedScale`.
- `proposition_3_1_smoothing_error_eseminorm`, `proposition_3_1_smoothing_error`.
- `smoothingDensity`, `smoothingKernel`, `isSmoothingKernel_smoothingKernel`,
  `tvNorm_smoothingKernel_le`, `lemma_3_2_exists_smoothing_kernel`.
- `corollary_3_3_smoothing_error_eseminorm`, `corollary_3_3_smoothing_error`.
- `moment_bound_conv_smoothingKernel`, `fourierTransformCW_smoothingDensity_conj`,
  `fourierTransformCW_smoothingDensity_l2_bound`, `signedIntegral_conv_smoothingKernel_eq_fourier`.

## Source correspondence

- `Cramer-Wold.for.Zolotarev.distance.4.tex`, Section 3
  (lines 417–646) and Section 7 (lines 1148–1237).
-/

public section

namespace Papers.arxiv_2506_17745

open scoped ENNReal NNReal MeasureTheory BigOperators Convolution InnerProductSpace
open MeasureTheory Set Filter

/-! ### Part 1: Scaling, Total Variation, Convolution Integration, and Moment Preservation -/

private theorem ae_norm_le_of_closedBall_compl {d : ℕ} {r : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = 0) :
    ∀ᵐ x ∂μ, ‖x‖ ≤ r := by
  have h0 : ∀ᵐ x ∂μ, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    rw [ae_iff]; exact h
  filter_upwards [h0] with x hx; simpa [Metric.mem_closedBall, dist_zero_right] using hx

private theorem toJordanDecomposition_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    (signedScale ε κ).toJordanDecomposition =
      { posPart := κ.toJordanDecomposition.posPart.map (fun x ↦ ε • x)
        negPart := κ.toJordanDecomposition.negPart.map (fun x ↦ ε • x)
        posPart_finite := inferInstance
        negPart_finite := inferInstance
        mutuallySingular := by
          obtain ⟨A, hA, hA_pos, hA_neg⟩ := κ.toJordanDecomposition.mutuallySingular
          have hf_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ε • x) :=
            (continuous_const_smul ε).measurable
          let B : Set (EuclideanSpace ℝ (Fin d)) := (fun x ↦ ε⁻¹ • x) ⁻¹' A
          have hB : MeasurableSet B := (continuous_const_smul ε⁻¹).measurable hA
          have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ ε • x) ⁻¹' B = A := by
            ext x; simp [B, inv_smul_smul₀ hε.ne']
          exact ⟨B, hB, by rw [Measure.map_apply hf_meas hB, hpre]; exact hA_pos,
            by rw [Measure.map_apply hf_meas hB.compl, Set.preimage_compl, hpre]; exact hA_neg⟩ } :=
  SignedMeasure.toJordanDecomposition_eq (by rw [signedScale_def]; rfl)

private theorem totalVariation_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    (signedScale ε κ).totalVariation = κ.totalVariation.map (fun x ↦ ε • x) := by
  change (signedScale ε κ).toJordanDecomposition.posPart +
      (signedScale ε κ).toJordanDecomposition.negPart =
    (κ.toJordanDecomposition.posPart + κ.toJordanDecomposition.negPart).map (fun x ↦ ε • x)
  rw [toJordanDecomposition_signedScale hε κ,
    Measure.map_add _ _ (continuous_const_smul ε).measurable]

/-- Scaling a signed measure by `ε > 0` preserves its total variation norm. -/
theorem tvNorm_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    tvNorm (signedScale ε κ) = tvNorm κ := by
  rw [tvNorm_def, tvNorm_def, totalVariation_signedScale hε κ, Measure.real, Measure.real,
    Measure.map_apply (continuous_const_smul ε).measurable MeasurableSet.univ, Set.preimage_univ]

private theorem signedScale_totalVariation_closedBall_compl {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hsupp : κ.totalVariation (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0) :
    (signedScale ε κ).totalVariation (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ = 0 := by
  rw [totalVariation_signedScale hε κ,
    Measure.map_apply (continuous_const_smul ε).measurable measurableSet_closedBall.compl]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦ ε • x) ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      norm_smul, Real.norm_of_nonneg hε.le]
    exact not_congr ⟨fun h ↦ le_of_mul_le_mul_left (h.trans_eq (mul_one ε).symm) hε,
      fun h ↦ (mul_le_mul_of_nonneg_left h hε.le).trans_eq (mul_one ε)⟩
  rw [hpre]; exact hsupp

private theorem signedIntegral_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (κ : SignedMeasure (EuclideanSpace ℝ (Fin d))) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Continuous u) :
    signedIntegral (signedScale ε κ) u = signedIntegral κ (fun y ↦ u (ε • y)) := by
  rw [signedIntegral_def, signedIntegral_def, toJordanDecomposition_signedScale hε κ]
  simp only [integral_map (continuous_const_smul ε).measurable.aemeasurable hu.aestronglyMeasurable]

/-- Submultiplicativity of total variation under signed measure convolution:
`|s * t| ≤ |s| * |t|`. -/
theorem totalVariation_conv_le {d : ℕ}
    (s t : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    (s.conv t).totalVariation ≤ s.totalVariation ∗ t.totalVariation := by
  rw [SignedMeasure.conv_def]
  refine (totalVariation_toSignedMeasure_sub_le _ _).trans_eq ?_
  change (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.posPart +
      s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.negPart) +
    (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.negPart +
      s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.posPart) =
    (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart) ∗
      (t.toJordanDecomposition.posPart + t.toJordanDecomposition.negPart)
  rw [Measure.add_conv, Measure.conv_add, Measure.conv_add]; abel

private theorem integrable_integral_conv_left {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Integrable u (μ ∗ ν)) :
    Integrable (fun x ↦ ∫ y, u (x + y) ∂ν) μ :=
  ((integrable_map_measure hu.aestronglyMeasurable measurable_add.aemeasurable).mp hu
    ).integral_prod_left

/-- Fubini integration formula for convolution of signed measures:
`∫ u d(s * t) = ∫ (∫ u(x + y) dt(y)) ds(x)`. -/
theorem signedIntegral_conv {d : ℕ}
    (s t : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u (s.totalVariation ∗ t.totalVariation)) :
    signedIntegral (s.conv t) u =
      signedIntegral s (fun x ↦ signedIntegral t (fun y ↦ u (x + y))) := by
  have htv_eq : s.totalVariation ∗ t.totalVariation =
      (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.posPart +
        s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.negPart) +
      (s.toJordanDecomposition.posPart ∗ t.toJordanDecomposition.negPart +
        s.toJordanDecomposition.negPart ∗ t.toJordanDecomposition.posPart) := by
    change (s.toJordanDecomposition.posPart + s.toJordanDecomposition.negPart) ∗
        (t.toJordanDecomposition.posPart + t.toJordanDecomposition.negPart) = _
    rw [Measure.add_conv, Measure.conv_add, Measure.conv_add]; abel
  rw [htv_eq] at hu
  have h1 := hu.left_of_add_measure; have h2 := hu.right_of_add_measure
  have hpp := h1.left_of_add_measure; have hnn := h1.right_of_add_measure
  have hpn := h2.left_of_add_measure; have hnp := h2.right_of_add_measure
  rw [SignedMeasure.conv_def, signedIntegral_toSignedMeasure_sub _ _ h1 h2,
    integral_add_measure hpp hnn, integral_add_measure hpn hnp,
    MeasureTheory.integral_conv hpp, MeasureTheory.integral_conv hnn,
    MeasureTheory.integral_conv hpn, MeasureTheory.integral_conv hnp, signedIntegral_def s]
  simp only [signedIntegral_def t]
  rw [integral_sub (integrable_integral_conv_left hpp) (integrable_integral_conv_left hpn),
    integral_sub (integrable_integral_conv_left hnp) (integrable_integral_conv_left hnn)]
  ring

/-- Fubini integration formula for convolution with a dilated signed measure `signedScale ε κ`. -/
theorem signedIntegral_conv_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (s κ : SignedMeasure (EuclideanSpace ℝ (Fin d)))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu : Integrable u (s.totalVariation ∗ (signedScale ε κ).totalVariation)) :
    signedIntegral (s.conv (signedScale ε κ)) u =
      signedIntegral s (fun x ↦ signedIntegral κ (fun y ↦ u (x + ε • y))) := by
  rw [signedIntegral_conv s (signedScale ε κ) hu]
  congr 1; funext x
  exact signedIntegral_signedScale hε κ (hu_cont.comp (continuous_const.add continuous_id))

private theorem integrable_norm_rpow_conv_of_support {d : ℕ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) μ)
    (hν : ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ = 0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) (μ ∗ ν) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ q) :=
    continuous_norm.rpow_const fun _ ↦ Or.inr hq
  rw [Measure.conv, integrable_map_measure hcont.aestronglyMeasurable measurable_add.aemeasurable]
  have hbound_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (2 : ℝ) ^ q * (‖p.1‖ ^ q + ε ^ q)) (μ.prod ν) :=
    ((hμ.comp_fst ν).add (integrable_const (ε ^ q))).const_mul ((2 : ℝ) ^ q)
  refine hbound_int.mono' (hcont.comp continuous_add).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_norm_le_of_closedBall_compl hν)]
    with p hp
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  have htri : ‖p.1 + p.2‖ ≤ 2 * max ‖p.1‖ ε := by
    have := norm_add_le p.1 p.2; have := le_max_left ‖p.1‖ ε; have := le_max_right ‖p.1‖ ε
    linarith
  have hmax : (max ‖p.1‖ ε) ^ q ≤ ‖p.1‖ ^ q + ε ^ q := by
    rcases le_total ‖p.1‖ ε with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (norm_nonneg p.1) q]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hε.le q]
  calc ‖p.1 + p.2‖ ^ q
      ≤ (2 * max ‖p.1‖ ε) ^ q := Real.rpow_le_rpow (norm_nonneg _) htri hq
    _ = (2 : ℝ) ^ q * (max ‖p.1‖ ε) ^ q :=
        Real.mul_rpow (by norm_num) (le_trans hε.le (le_max_right _ _))
    _ ≤ (2 : ℝ) ^ q * (‖p.1‖ ^ q + ε ^ q) :=
        mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) q)

/-- Convolution with a dilated kernel supported on `B_1` preserves finite `q`-th absolute moments
for any `q ≥ 0`. -/
theorem hasFiniteMomentSM_conv_signedScale {d : ℕ} {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM q s)
    (hsupp : κ.totalVariation (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0) :
    HasFiniteMomentSM q (s.conv (signedScale ε κ)) :=
  (hasFiniteMomentSM_iff q _).mpr <|
    (integrable_norm_rpow_conv_of_support hq hε ((hasFiniteMomentSM_iff q s).mp hs)
      (signedScale_totalVariation_closedBall_compl hε hsupp)).mono_measure
      (totalVariation_conv_le s (signedScale ε κ))

private theorem integrable_of_continuous_of_support_closedBall {d : ℕ} {r : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ = 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
      hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_norm_le_of_closedBall_compl hsupp] with y hy
  exact hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)

private theorem isSmoothingKernel_apply_univ {d p : ℕ}
    {κ : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hκ : IsSmoothingKernel p κ) :
    κ Set.univ = 1 := by
  rw [isSmoothingKernel_iff] at hκ
  have htv : (κ.toJordanDecomposition.posPart + κ.toJordanDecomposition.negPart)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := hκ.1
  have hcompl : κ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
    rw [SignedMeasure.apply_eq_posPart_real_sub_negPart_real κ measurableSet_closedBall.compl]
    rw [add_apply] at htv
    simp [Measure.real, (add_eq_zero.mp htv).1, (add_eq_zero.mp htv).2]
  have huniv : (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
      Metric.closedBall 0 1 ∪ (Metric.closedBall 0 1)ᶜ := (Set.union_compl_self _).symm
  rw [huniv, κ.of_union disjoint_compl_right measurableSet_closedBall
    measurableSet_closedBall.compl, hκ.2.1, hcompl, add_zero]

private theorem signedIntegral_sum_sm {α ι : Type*} [MeasurableSpace α]
    (s : SignedMeasure α) (S : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) s.totalVariation) :
    signedIntegral s (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, signedIntegral s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using signedIntegral_zero_fun s
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [signedIntegral_add s (hf a (Finset.mem_insert_self a S))
      (integrable_finsetSum S fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem multiIndexPow_add_smul {d : ℕ} (ε : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (α : Fin d → ℕ) :
    multiIndexPow (x + ε • y) α =
      ∑ β ∈ Fintype.piFinset (fun i : Fin d ↦ Finset.Iic (α i)),
        (∏ i : Fin d, (Nat.choose (α i) (β i) : ℝ)) * ε ^ (multiIndexLen β) *
          multiIndexPow x (α - β) * multiIndexPow y β := by
  rw [multiIndexPow_def]
  have hcoord : ∀ i : Fin d,
      ((x + ε • y) i) ^ (α i) =
        ∑ k ∈ Finset.Iic (α i),
          (Nat.choose (α i) k : ℝ) * (x i) ^ (α i - k) * (ε * y i) ^ k := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [add_comm (x i) (ε * y i), add_pow, Nat.range_succ_eq_Iic]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hcoord]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [multiIndexPow_def, multiIndexLen_def, Pi.sub_apply, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- **Moment preservation (`Cramer-Wold.for.Zolotarev.distance.4.tex:428-433`)**:
convolving `s` with a dilated smoothing kernel `signedScale ε κ` preserves all mixed moments up to
order `p - 1`. -/
theorem signedIntegral_multiIndexPow_conv_signedScale {d p : ℕ} {ε : ℝ} (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hκ : IsSmoothingKernel p κ)
    (α : Fin d → ℕ) (hα : multiIndexLen α ≤ p - 1) :
    signedIntegral (s.conv (signedScale ε κ)) (fun x ↦ multiIndexPow x α) =
      signedIntegral s (fun x ↦ multiIndexPow x α) := by
  classical
  have hκ_supp := (isSmoothingKernel_iff p κ).mp hκ
  have hconv_mom := integrable_norm_rpow_conv_of_support (Nat.cast_nonneg p) hε
    ((hasFiniteMomentSM_iff (p : ℝ) s).mp hs)
    (signedScale_totalVariation_closedBall_compl hε hκ_supp.1)
  rw [signedIntegral_conv_signedScale hε s κ (contDiff_multiIndexPow α).continuous
    (integrable_multiIndexPow_of_measure hconv_mom α (by omega))]
  congr 1; funext x
  let S : Finset (Fin d → ℕ) := Fintype.piFinset (fun i : Fin d ↦ Finset.Iic (α i))
  rw [show (fun y ↦ multiIndexPow (x + ε • y) α) = fun y ↦ ∑ β ∈ S,
      ((∏ i : Fin d, (Nat.choose (α i) (β i) : ℝ)) * ε ^ (multiIndexLen β) *
        multiIndexPow x (α - β)) * multiIndexPow y β from
      funext fun y ↦ multiIndexPow_add_smul ε x y α,
    signedIntegral_sum_sm κ S _ fun β _ ↦ (integrable_of_continuous_of_support_closedBall
      hκ_supp.1 (contDiff_multiIndexPow β).continuous).const_mul _,
    Finset.sum_eq_single (0 : Fin d → ℕ)]
  · have hsub0 : α - (0 : Fin d → ℕ) = α := by ext i; simp
    simp [hsub0, signedIntegral_const, isSmoothingKernel_apply_univ hκ]
  · intro β hβ hβ0
    rw [signedIntegral_const_mul]
    have hβ_le : multiIndexLen β ≤ multiIndexLen α := by
      rw [multiIndexLen_def, multiIndexLen_def]
      exact Finset.sum_le_sum fun i _ ↦ Finset.mem_Iic.mp ((Fintype.mem_piFinset.mp hβ) i)
    have hβ_pos : 1 ≤ multiIndexLen β := by
      by_contra hlt; push Not at hlt; apply hβ0; ext i
      have hle : β i ≤ multiIndexLen β := by
        rw [multiIndexLen_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      exact Nat.eq_zero_of_le_zero (by omega)
    rw [hκ_supp.2.2 β hβ_pos (le_trans hβ_le hα), mul_zero]
  · exact fun hnot ↦ absurd (by simp [S, Fintype.mem_piFinset]) hnot

/-- Convolution with a dilated smoothing kernel preserves vanishing mixed moments up to order
`p - 1`. -/
theorem hasZeroMomentsUpTo_conv_signedScale {d p : ℕ} {ε : ℝ} (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : HasFiniteMomentSM (p : ℝ) s) (hzm : HasZeroMomentsUpTo p s)
    (hκ : IsSmoothingKernel p κ) :
    HasZeroMomentsUpTo p (s.conv (signedScale ε κ)) :=
  (hasZeroMomentsUpTo_iff p _).mpr fun α hα ↦ by
    rw [signedIntegral_multiIndexPow_conv_signedScale hε hs hκ α hα]
    exact (hasZeroMomentsUpTo_iff p s).mp hzm α hα

/-! ### Part 2: Proposition 3.1 (Smoothing Error in Zolotarev Semi-Norm) -/

private theorem integrable_inner_signedScale {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hu : Integrable u (s.totalVariation ∗ (signedScale ε κ).totalVariation)) :
    Integrable (fun x ↦ signedIntegral κ (fun y ↦ u (x + ε • y))) s.totalVariation := by
  have hpos : Integrable (fun x ↦ ∫ y, u (x + y) ∂(signedScale ε κ).toJordanDecomposition.posPart)
      s.totalVariation :=
    integrable_integral_conv_left (hu.mono_measure <| by
      change s.totalVariation ∗ (signedScale ε κ).toJordanDecomposition.posPart ≤
        s.totalVariation ∗ ((signedScale ε κ).toJordanDecomposition.posPart +
          (signedScale ε κ).toJordanDecomposition.negPart)
      rw [Measure.conv_add]; exact Measure.le_add_right le_rfl)
  have hneg : Integrable (fun x ↦ ∫ y, u (x + y) ∂(signedScale ε κ).toJordanDecomposition.negPart)
      s.totalVariation :=
    integrable_integral_conv_left (hu.mono_measure <| by
      change s.totalVariation ∗ (signedScale ε κ).toJordanDecomposition.negPart ≤
        s.totalVariation ∗ ((signedScale ε κ).toJordanDecomposition.posPart +
          (signedScale ε κ).toJordanDecomposition.negPart)
      rw [Measure.conv_add]; exact Measure.le_add_left le_rfl)
  refine (hpos.sub hneg).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.sub_apply]
  rw [← signedIntegral_def (signedScale ε κ) (fun y ↦ u (x + y))]
  exact signedIntegral_signedScale hε κ (hu_cont.comp (continuous_const.add continuous_id))

/-- **Proposition 3.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:438-485`, extended-real form):
`‖s * κ_ε - s‖_{ζ_p} ≤ ((d ε)^p / p!) ‖s‖_TV ‖κ‖_TV`. -/
theorem proposition_3_1_smoothing_error_eseminorm {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hκ : IsSmoothingKernel p κ) (hs : HasFiniteMomentSM (p : ℝ) s) :
    zolotarevESeminorm p (s.conv (signedScale ε κ) - s) ≤
      ENNReal.ofReal (((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm s * tvNorm κ) := by
  have hκ_spec := (isSmoothingKernel_iff p κ).mp hκ
  have hκ_univ : κ Set.univ = 1 := isSmoothingKernel_apply_univ hκ
  rw [zolotarevESeminorm_def]
  refine iSup₂_le fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
  have hu' := (hasBoundedPartialDeriv_iff p u).mp hu
  have hu_conv_int : Integrable u (s.totalVariation ∗ (signedScale ε κ).totalVariation) :=
    integrable_of_hasBoundedPartialDeriv_measure hu
      (integrable_norm_rpow_conv_of_support (Nat.cast_nonneg p) hε
        ((hasFiniteMomentSM_iff (p : ℝ) s).mp hs)
        (signedScale_totalVariation_closedBall_compl hε hκ_spec.1))
  have hu_s_int := integrable_of_hasBoundedPartialDeriv hu hs
  have hu_sconv_int := hu_conv_int.mono_measure (totalVariation_conv_le s (signedScale ε κ))
  have hinner_int := integrable_inner_signedScale hε hu'.1.continuous hu_conv_int
  have hsub_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      signedIntegral κ (fun y ↦ u (x + ε • y)) - u x =
        signedIntegral κ (fun y ↦ u (x + ε • y) - u x) := fun x ↦ by
    have hconst : u x = signedIntegral κ (fun _ ↦ u x) := by
      rw [signedIntegral_const, hκ_univ, mul_one]
    conv_lhs => rw [hconst]
    exact (signedIntegral_sub κ (integrable_of_continuous_of_support_closedBall hκ_spec.1
      (hu'.1.continuous.comp (continuous_const.add (continuous_const_smul ε))))
      (integrable_const (u x))).symm
  have hdiff_eq : signedIntegral (s.conv (signedScale ε κ) - s) u =
      signedIntegral s (fun x ↦ signedIntegral κ (fun y ↦ u (x + ε • y) - u x)) := by
    rw [sub_eq_add_neg, signedIntegral_add_measure _ _ hu_sconv_int
        (by rw [SignedMeasure.totalVariation_neg]; exact hu_s_int),
      signedIntegral_neg_measure, signedIntegral_conv_signedScale hε s κ hu'.1.continuous
        hu_conv_int, ← sub_eq_add_neg, ← signedIntegral_sub s hinner_int hu_s_int]
    congr 1; exact funext hsub_pt
  have hg_int : Integrable (fun x ↦ signedIntegral κ (fun y ↦ u (x + ε • y) - u x))
      s.totalVariation :=
    (hinner_int.sub hu_s_int).congr
      (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; exact hsub_pt x)
  have hpointwise : ∀ x : EuclideanSpace ℝ (Fin d),
      |signedIntegral κ (fun y ↦ u (x + ε • y) - u x)| ≤
        ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm κ := by
    intro x
    let R : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ α ∈ multiIndexSphere d p,
      ((p : ℝ) / (multiIndexFact α : ℝ)) * multiIndexPow (ε • y) α *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (p - 1) * partialDeriv α u (x + t • (ε • y))
    let P : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      ∑ k ∈ Finset.Ico 1 p, ∑ α ∈ multiIndexSphere d k,
        (multiIndexFact α : ℝ)⁻¹ * multiIndexPow (ε • y) α * partialDeriv α u x
    have hdecomp : ∀ y : EuclideanSpace ℝ (Fin d), u (x + ε • y) - u x = P y + R y := fun y ↦ by
      have htay := taylor_integral_multidim hp hu'.1 x (ε • y)
      have hsplit_range : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hsph0 : multiIndexSphere d 0 = {0} := by
        ext α; simp only [mem_multiIndexSphere_iff, Finset.mem_singleton]
        refine ⟨fun h ↦ funext fun i ↦ Nat.eq_zero_of_le_zero (h ▸ ?_), fun h ↦ by simp [h]⟩
        rw [multiIndexLen_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rw [hsplit_range, Finset.sum_insert (by simp), hsph0, Finset.sum_singleton,
        multiIndexFact_zero, Nat.cast_one, inv_one, one_mul, multiIndexPow_zero_index,
        one_mul, partialDeriv_zero_index] at htay
      change u (x + ε • y) - (u x + P y) = R y at htay; linarith
    have hterm_int : ∀ (α : Fin d → ℕ), Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        (multiIndexFact α : ℝ)⁻¹ * multiIndexPow (ε • y) α * partialDeriv α u x)
        κ.totalVariation := fun α ↦
      integrable_of_continuous_of_support_closedBall hκ_spec.1
        ((continuous_const.mul ((contDiff_multiIndexPow α).continuous.comp
          (continuous_const_smul ε))).mul continuous_const)
    have hP_int : Integrable P κ.totalVariation :=
      integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun α _ ↦ hterm_int α
    have hR_int : Integrable R κ.totalVariation := by
      rw [show R = fun y ↦ (u (x + ε • y) - u x) - P y from funext fun y ↦ by linarith [hdecomp y]]
      exact (integrable_of_continuous_of_support_closedBall hκ_spec.1
        ((hu'.1.continuous.comp (continuous_const.add (continuous_const_smul ε))).sub
          continuous_const)).sub hP_int
    have hP_zero : signedIntegral κ P = 0 := by
      change signedIntegral κ (fun y ↦ ∑ k ∈ Finset.Ico 1 p, ∑ α ∈ multiIndexSphere d k,
        (multiIndexFact α : ℝ)⁻¹ * multiIndexPow (ε • y) α * partialDeriv α u x) = 0
      rw [signedIntegral_sum_sm κ (Finset.Ico 1 p) _ fun _ _ ↦
        integrable_finsetSum _ fun α _ ↦ hterm_int α]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [signedIntegral_sum_sm κ (multiIndexSphere d k) _ fun α _ ↦ hterm_int α]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hlen : multiIndexLen α = k := mem_multiIndexSphere_iff.mp hα
      have hk' := Finset.mem_Ico.mp hk
      rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
            (multiIndexFact α : ℝ)⁻¹ * multiIndexPow (ε • y) α * partialDeriv α u x) =
          fun y ↦ ((multiIndexFact α : ℝ)⁻¹ * ε ^ k * partialDeriv α u x) * multiIndexPow y α from
        funext fun y ↦ by rw [multiIndexPow_smul, hlen]; ring,
        signedIntegral_const_mul, hκ_spec.2.2 α (by omega) (by omega), mul_zero]
    rw [show (fun y ↦ u (x + ε • y) - u x) = fun y ↦ P y + R y from funext hdecomp,
      signedIntegral_add κ hP_int hR_int, hP_zero, zero_add]
    have hR_bound : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 →
        |R y| ≤ ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) := fun y hy ↦ by
      have hterm : ∀ α ∈ multiIndexSphere d p,
          |((p : ℝ) / (multiIndexFact α : ℝ)) * multiIndexPow (ε • y) α *
              ∫ t in (0 : ℝ)..1, (1 - t) ^ (p - 1) * partialDeriv α u (x + t • (ε • y))| ≤
            ε ^ p * (multiIndexFact α : ℝ)⁻¹ := fun α hα ↦ by
        have hlen : multiIndexLen α = p := mem_multiIndexSphere_iff.mp hα
        have hpow_le : |multiIndexPow (ε • y) α| ≤ ε ^ p := by
          rw [multiIndexPow_smul, hlen, abs_mul, abs_of_pos (pow_pos hε p)]
          exact (mul_le_mul_of_nonneg_left (abs_multiIndexPow_le_one_of_norm_le_one hy α)
            (pow_pos hε p).le).trans_eq (mul_one _)
        have hcont_t : Continuous (fun t : ℝ ↦
            |(1 - t) ^ (p - 1) * partialDeriv α u (x + t • (ε • y))|) :=
          (((continuous_const.sub continuous_id).pow (p - 1)).mul
            ((contDiff_partialDeriv (m := 0) α (by simpa [hlen] using hu'.1)
              le_rfl).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const)))).abs
        have hpow_int : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (p - 1)) volume 0 1 :=
          ((continuous_const.sub continuous_id).pow (p - 1)).intervalIntegrable 0 1
        have hint_le : |∫ t in (0 : ℝ)..1,
            (1 - t) ^ (p - 1) * partialDeriv α u (x + t • (ε • y))| ≤ (p : ℝ)⁻¹ := by
          refine ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
            (intervalIntegral.integral_mono_on zero_le_one (hcont_t.intervalIntegrable 0 1) hpow_int
              fun t ht ↦ ?_)).trans_eq ?_
          · rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith [ht.2]) _)]
            exact (mul_le_mul_of_nonneg_left (hu'.2 α hlen _)
              (pow_nonneg (by linarith [ht.2]) _)).trans_eq (mul_one _)
          · rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ (p - 1)) 1, sub_self,
              sub_zero, integral_pow, one_pow, zero_pow (by omega), sub_zero,
              show ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) by exact_mod_cast Nat.sub_add_cancel hp, one_div]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
        refine (show (p : ℝ) / (multiIndexFact α : ℝ) * |multiIndexPow (ε • y) α| *
            |∫ t in (0 : ℝ)..1, (1 - t) ^ (p - 1) * partialDeriv α u (x + t • (ε • y))| ≤
            (p : ℝ) / (multiIndexFact α : ℝ) * ε ^ p * (p : ℝ)⁻¹ by gcongr).trans_eq ?_
        field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
      calc |R y| ≤ ∑ α ∈ multiIndexSphere d p, _ := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α ∈ multiIndexSphere d p, ε ^ p * (multiIndexFact α : ℝ)⁻¹ :=
            Finset.sum_le_sum hterm
        _ = ε ^ p * ((d : ℝ) ^ p / (p.factorial : ℝ)) := by
            rw [← Finset.mul_sum, multinomial_sum_inv_fact_one]
        _ = ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) := by rw [mul_pow]; ring
    calc |signedIntegral κ R|
        ≤ ∫ y, |R y| ∂κ.totalVariation := abs_signedIntegral_le κ hR_int
      _ ≤ ∫ _y, (((d : ℝ) * ε) ^ p / (p.factorial : ℝ)) ∂κ.totalVariation :=
          integral_mono_ae hR_int.abs (integrable_const _)
            ((ae_norm_le_of_closedBall_compl hκ_spec.1).mono fun y hy ↦ hR_bound y hy)
      _ = ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm κ := by
          rw [integral_const, smul_eq_mul, tvNorm_def, mul_comm]
  rw [hdiff_eq]
  calc |signedIntegral s (fun x ↦ signedIntegral κ (fun y ↦ u (x + ε • y) - u x))|
      ≤ ∫ x, |signedIntegral κ (fun y ↦ u (x + ε • y) - u x)| ∂s.totalVariation :=
        abs_signedIntegral_le s hg_int
    _ ≤ ∫ _x, (((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm κ) ∂s.totalVariation :=
        integral_mono hg_int.abs (integrable_const _) hpointwise
    _ = ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm s * tvNorm κ := by
        rw [integral_const, smul_eq_mul, ← tvNorm_def]; ring

/-- **Proposition 3.1** (`Cramer-Wold.for.Zolotarev.distance.4.tex:438-485`, real-valued form):
`‖s * κ_ε - s‖_{ζ_p} ≤ ((d ε)^p / p!) ‖s‖_TV ‖κ‖_TV`. -/
theorem proposition_3_1_smoothing_error {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {s κ : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hκ : IsSmoothingKernel p κ) (hs : HasFiniteMomentSM (p : ℝ) s) :
    zolotarevSeminorm p (s.conv (signedScale ε κ) - s) ≤
      ((d : ℝ) * ε) ^ p / (p.factorial : ℝ) * tvNorm s * tvNorm κ := by
  rw [zolotarevSeminorm_def]
  have := tvNorm_nonneg s; have := tvNorm_nonneg κ
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (proposition_3_1_smoothing_error_eseminorm hp hε hκ hs)

/-! ### Part 3: Lemma 3.2 (Explicit Rotationally Invariant Smoothing Kernel) -/

private theorem alternating_sum_choose_pow_eq_zero :
    ∀ (k : ℕ) (p : ℕ), k < p →
      ∑ i ∈ Finset.range (p + 1), (-1 : ℝ) ^ i * (Nat.choose p i : ℝ) * (i : ℝ) ^ k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p hkp
    cases k with
    | zero =>
      have hbinom := add_pow (-1 : ℝ) (1 : ℝ) p
      rw [neg_add_cancel, zero_pow (by omega)] at hbinom
      simpa [mul_comm] using hbinom.symm
    | succ m =>
      cases p with
      | zero => omega
      | succ q =>
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero]
        have hrew : ∀ j ∈ Finset.range (q + 1),
            (-1 : ℝ) ^ (j + 1) * (Nat.choose (q + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (m + 1) =
              -((q + 1 : ℝ) * ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) *
                  ((-1 : ℝ) ^ j * (Nat.choose q j : ℝ) * (j : ℝ) ^ r)) := fun j _ ↦ by
          have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (q + 1) (j + 1) : ℝ) =
              ((q + 1 : ℕ) : ℝ) * (Nat.choose q j : ℝ) := by
            exact_mod_cast (mul_comm (j + 1) _).trans (Nat.add_one_mul_choose_eq q j).symm
          have hexp : ((j + 1 : ℕ) : ℝ) ^ m =
              ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ) * (j : ℝ) ^ r := by
            rw [Nat.cast_add, Nat.cast_one, add_pow]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
          rw [pow_succ (-1 : ℝ) j, pow_succ ((j + 1 : ℕ) : ℝ) m]
          have h1 : (-1 : ℝ) ^ j * (-1) * (Nat.choose (q + 1) (j + 1) : ℝ) *
              (((j + 1 : ℕ) : ℝ) ^ m * ((j + 1 : ℕ) : ℝ)) =
            -((-1 : ℝ) ^ j * (((j + 1 : ℕ) : ℝ) * (Nat.choose (q + 1) (j + 1) : ℝ)) *
              ((j + 1 : ℕ) : ℝ) ^ m) := by ring
          rw [h1, hch, hexp, Finset.mul_sum, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_comm,
          Finset.sum_eq_zero fun r hr ↦ by
            have hr' : r < m + 1 := Finset.mem_range.mp hr
            rw [← Finset.mul_sum, ih r hr' q (by omega), mul_zero],
          mul_zero, neg_zero]

private theorem sum_range_eq_neg_sum_Icc (p : ℕ) (g : ℕ → ℝ) :
    ∑ j ∈ Finset.range p, (-1 : ℝ) ^ (j + 1) * g (j + 1) =
      -∑ i ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (i - 1) * g i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega),
      by have := (Finset.mem_Icc.mp hi).1; omega⟩)
    (fun j _ ↦ by simp [pow_succ])

private theorem sum_smoothing_weights_eq_one {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) = 1 := by
  have h0 := alternating_sum_choose_pow_eq_zero 0 p (by omega)
  simp only [pow_zero, mul_one] at h0; rw [Finset.sum_range_succ'] at h0
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at h0
  rw [sum_range_eq_neg_sum_Icc p (fun i ↦ (Nat.choose p i : ℝ))] at h0; linarith

private theorem sum_smoothing_weights_pow_eq_zero {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    ∑ i ∈ Finset.Icc 1 p,
      (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * ((i : ℝ) / (p : ℝ)) ^ k = 0 := by
  have h0 := alternating_sum_choose_pow_eq_zero k p (by omega)
  rw [Finset.sum_range_succ'] at h0
  simp only [Nat.cast_zero, zero_pow (by omega : k ≠ 0), mul_zero, add_zero] at h0
  have hrew : ∑ j ∈ Finset.range p,
        (-1 : ℝ) ^ (j + 1) * (Nat.choose p (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) ^ k =
      -∑ i ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * (i : ℝ) ^ k := by
    simpa only [mul_assoc] using
      sum_range_eq_neg_sum_Icc p (fun i ↦ (Nat.choose p i : ℝ) * (i : ℝ) ^ k)
  rw [hrew, neg_eq_zero] at h0
  rw [show ∑ i ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * ((i : ℝ) / (p : ℝ)) ^ k =
      ((p : ℝ) ^ k)⁻¹ * ∑ i ∈ Finset.Icc 1 p,
        (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * (i : ℝ) ^ k by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_pow, div_eq_mul_inv]; ring,
    h0, mul_zero]

private theorem volume_ball_toReal {d : ℕ} {r : ℝ} (hr : 0 < r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).toReal =
      r ^ d * unitBallVol d := by
  cases d with
  | zero =>
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) r =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
      ext x; rw [Subsingleton.elim x 0]; simp [hr]
    rw [hball, unitBallVol_def, pow_zero, one_mul]
  | succ m =>
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball volume 0 r, unitBallVol_def,
      Measure.addHaar_closedBall' volume (0 : EuclideanSpace ℝ (Fin (m + 1))) hr.le]
    simp [finrank_euclideanSpace, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- Explicit rotationally invariant smoothing density `w` from Lemma 3.2, given as a finite linear
combination of uniform densities on concentric Euclidean balls `B(0, i/p)` (`1 ≤ i ≤ p`) with
weights `a_i = (-1)^(i - 1) C(p, i)`. -/
noncomputable def smoothingDensity (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i ∈ Finset.Icc 1 p,
    ((-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ)) *
      ((unitBallVol d * ((i : ℝ) / (p : ℝ)) ^ d)⁻¹ *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
          (fun _ ↦ (1 : ℝ)) x)

/-- Definitional expansion of `smoothingDensity`. -/
theorem smoothingDensity_def (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothingDensity d p x =
      ∑ i ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ)) *
          ((unitBallVol d * ((i : ℝ) / (p : ℝ)) ^ d)⁻¹ *
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
              (fun _ ↦ (1 : ℝ)) x) := by
  rw [smoothingDensity]

private theorem measurable_smoothingDensity (d p : ℕ) :
    Measurable (smoothingDensity d p) := by
  rw [show smoothingDensity d p = _ from funext (smoothingDensity_def d p)]
  exact Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (measurable_const.mul (measurable_const.indicator measurableSet_ball))

/-- `smoothingDensity d p` is Lebesgue integrable on `ℝ^d`. -/
theorem smoothingDensity_integrable (d p : ℕ) :
    Integrable (smoothingDensity d p) volume := by
  rw [show smoothingDensity d p = _ from funext (smoothingDensity_def d p)]
  exact integrable_finsetSum _ fun _ _ ↦
    (((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball).const_mul _).const_mul _

/-- `smoothingDensity d p` lies in `L²(ℝ^d)`. -/
theorem smoothingDensity_memLp (d p : ℕ) :
    MemLp (smoothingDensity d p) 2 volume := by
  rw [show smoothingDensity d p = _ from funext (smoothingDensity_def d p)]
  exact memLp_finsetSum _ fun _ _ ↦
    ((memLp_indicator_const (μ := volume) 2 measurableSet_ball.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne)).const_mul _).const_mul _

/-- Rotational invariance of `smoothingDensity d p` under orthogonal transformations. -/
theorem smoothingDensity_rot_inv (d p : ℕ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothingDensity d p (U x) = smoothingDensity d p x := by
  rw [smoothingDensity_def, smoothingDensity_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : U x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ)) ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ)) := by
    simp [Metric.mem_ball, dist_zero_right, U.norm_map]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hmem.mp hx), Set.indicator_of_notMem hx]

/-- Evenness of `smoothingDensity d p`: `w(-x) = w(x)`. -/
theorem smoothingDensity_neg (d p : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothingDensity d p (-x) = smoothingDensity d p x :=
  smoothingDensity_rot_inv d p (LinearIsometryEquiv.neg ℝ) x

/-- `smoothingDensity d p` vanishes outside the open unit ball (`‖x‖ ≥ 1`). -/
theorem smoothingDensity_eq_zero_of_norm_ge_one (d p : ℕ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 1 ≤ ‖x‖) :
    smoothingDensity d p x = 0 := by
  rw [smoothingDensity_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  have hnot : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ)) := by
    simp only [Metric.mem_ball, dist_zero_right, not_lt]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact le_trans ((div_le_one hp_pos).mpr (by exact_mod_cast hi'.2)) hx
  simp [Set.indicator_of_notMem hnot]

private theorem sum_choose_Icc_le_two_pow (p : ℕ) :
    ∑ i ∈ Finset.Icc 1 p, (Nat.choose p i : ℝ) ≤ (2 : ℝ) ^ p :=
  (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (p + 1))
    (fun i hi ↦ Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hi).2; omega))
    fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (by exact_mod_cast Nat.sum_range_choose p)

private theorem abs_smoothingDensity_le_sharp {d p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin d)) :
    |smoothingDensity d p x| ≤ (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (2 : ℝ) ^ p := by
  rw [smoothingDensity_def]
  have hω : 0 < unitBallVol d := unitBallVol_pos d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.Icc 1 p, _
      ≤ ∑ i ∈ Finset.Icc 1 p, (Nat.choose p i : ℝ) * ((unitBallVol d)⁻¹ * (p : ℝ) ^ d) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hinv : (unitBallVol d * ((i : ℝ) / (p : ℝ)) ^ d)⁻¹ ≤
            (unitBallVol d)⁻¹ * (p : ℝ) ^ d := by
          rw [mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hω.le)
          rw [inv_le_comm₀ (by positivity) (by positivity), div_pow, div_eq_mul_inv]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hi_ge)
        have hind_le : |(Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ)) <;>
            simp [hx]
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_left hind_le (by positivity)).trans (by simpa using hinv)
    _ = ((unitBallVol d)⁻¹ * (p : ℝ) ^ d) * ∑ i ∈ Finset.Icc 1 p, (Nat.choose p i : ℝ) := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (2 : ℝ) ^ p :=
        mul_le_mul_of_nonneg_left (sum_choose_Icc_le_two_pow p) (by positivity)

/-- Uniform density bound from Lemma 3.2 eq. `(3.5)`:
`|w(x)| ≤ ω_d⁻¹ p^{d+1} 8^p`. -/
theorem abs_smoothingDensity_le {d p : ℕ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ (Fin d)) :
    |smoothingDensity d p x| ≤ (unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by
  have hω : 0 < unitBallVol d := unitBallVol_pos d
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  calc |smoothingDensity d p x|
      ≤ (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (2 : ℝ) ^ p := abs_smoothingDensity_le_sharp hp x
    _ ≤ (unitBallVol d)⁻¹ * ((p : ℝ) ^ d * (p : ℝ)) * (8 : ℝ) ^ p := by
        have h1 : (p : ℝ) ^ d ≤ (p : ℝ) ^ d * (p : ℝ) := le_mul_of_one_le_right (by positivity) hp1
        have h2 : (2 : ℝ) ^ p ≤ (8 : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
        gcongr
    _ = (unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by rw [pow_succ]

private theorem integral_unitBall_density {d : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ x : EuclideanSpace ℝ (Fin d), (unitBallVol d * r ^ d)⁻¹ *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
  have hω : 0 < unitBallVol d := unitBallVol_pos d
  simp only [integral_const_mul, integral_indicator_const _ measurableSet_ball,
    smul_eq_mul, mul_one, Measure.real, volume_ball_toReal hr]
  have hne : unitBallVol d * r ^ d ≠ 0 := by positivity
  field_simp [hne]

private theorem integral_abs_smoothingDensity_le {d p : ℕ} (hp : 1 ≤ p) :
    ∫ x : EuclideanSpace ℝ (Fin d), |smoothingDensity d p x| ≤ (2 : ℝ) ^ p := by
  have hω : 0 < unitBallVol d := unitBallVol_pos d
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ (Nat.choose p i : ℝ) *
    ((unitBallVol d * ((i : ℝ) / (p : ℝ)) ^ d)⁻¹ *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator (fun _ ↦ 1) x)
  have hF_int : ∀ i ∈ Finset.Icc 1 p, Integrable (F i) volume := fun _ _ ↦
    (((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
      measurableSet_ball).const_mul _).const_mul _
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      |smoothingDensity d p x| ≤ ∑ i ∈ Finset.Icc 1 p, F i x := fun x ↦ by
    rw [smoothingDensity_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
    have hind_nn : 0 ≤ (Metric.ball (0 : EuclideanSpace ℝ (Fin d))
        ((i : ℝ) / (p : ℝ))).indicator (fun _ ↦ (1 : ℝ)) x :=
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), abs_of_nonneg hind_nn]
  calc ∫ x : EuclideanSpace ℝ (Fin d), |smoothingDensity d p x|
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), ∑ i ∈ Finset.Icc 1 p, F i x :=
        integral_mono (smoothingDensity_integrable d p).abs (integrable_finsetSum _ hF_int) hpt
    _ = ∑ i ∈ Finset.Icc 1 p, ∫ x : EuclideanSpace ℝ (Fin d), F i x := integral_finsetSum _ hF_int
    _ = ∑ i ∈ Finset.Icc 1 p, (Nat.choose p i : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
        have hr : 0 < (i : ℝ) / (p : ℝ) :=
          div_pos (by exact_mod_cast (Finset.mem_Icc.mp hi).1) hp_pos
        simp only [F, integral_const_mul, integral_unitBall_density hr, mul_one]
    _ ≤ (2 : ℝ) ^ p := sum_choose_Icc_le_two_pow p

/-- Explicit smoothing signed measure `κ = w dx` constructed in Lemma 3.2. -/
noncomputable def smoothingKernel (d p : ℕ) : SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  signedMeasureOfDensity (smoothingDensity_integrable d p)

/-- Definitional expansion of `smoothingKernel`. -/
theorem smoothingKernel_def (d p : ℕ) :
    smoothingKernel d p = signedMeasureOfDensity (smoothingDensity_integrable d p) := by
  rw [smoothingKernel]

/-- `smoothingKernel d p` satisfies the smoothing kernel axioms `(3.1)` for all `p ≥ 1`. -/
theorem isSmoothingKernel_smoothingKernel {d p : ℕ} (hp : 1 ≤ p) :
    IsSmoothingKernel p (smoothingKernel d p) := by
  rw [isSmoothingKernel_iff]
  have hw := smoothingDensity_integrable d p
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hzero_sub : ∀ S : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet S →
      S ⊆ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ → smoothingKernel d p S = 0 := by
    intro S hS hsub
    have hsi : smoothingKernel d p S =
        signedIntegral (smoothingKernel d p) (S.indicator (fun _ ↦ (1 : ℝ))) := by
      rw [signedIntegral_def, integral_indicator_const _ hS, integral_indicator_const _ hS,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        SignedMeasure.apply_eq_posPart_real_sub_negPart_real _ hS]
    have hprod0 : (fun x : EuclideanSpace ℝ (Fin d) ↦
        S.indicator (fun _ ↦ (1 : ℝ)) x * smoothingDensity d p x) = 0 := funext fun x ↦ by
      by_cases hx : x ∈ S
      · have hgt : 1 < ‖x‖ := by
          simpa only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
            using hsub hx
        simp [Set.indicator_of_mem hx, smoothingDensity_eq_zero_of_norm_ge_one d p hgt.le]
      · simp [Set.indicator_of_notMem hx]
    rw [hsi, smoothingKernel_def,
      signedIntegral_signedMeasureOfDensity hw (by rw [hprod0]; exact integrable_zero _ _ _)
        (aestronglyMeasurable_const.indicator hS), hprod0]
    simp
  obtain ⟨P, hP, hPpos, hPneg, hpos_eq, hneg_eq⟩ := (smoothingKernel d p).toJordanDecomposition_spec
  have hsupp_tv : (smoothingKernel d p).totalVariation
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ = 0 := by
    change (smoothingKernel d p).toJordanDecomposition.posPart _ +
      (smoothingKernel d p).toJordanDecomposition.negPart _ = 0
    have h1 := hzero_sub _ (hP.inter measurableSet_closedBall.compl) Set.inter_subset_right
    have h2 := hzero_sub _ (hP.compl.inter measurableSet_closedBall.compl) Set.inter_subset_right
    rw [hpos_eq, (smoothingKernel d p).toMeasureOfZeroLE_apply hPpos hP
        measurableSet_closedBall.compl, hneg_eq,
      (smoothingKernel d p).toMeasureOfLEZero_apply hPneg hP.compl measurableSet_closedBall.compl]
    simp [h1, h2]
  have hmass : smoothingKernel d p (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 1 := by
    have heq_univ : smoothingKernel d p (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) =
        smoothingKernel d p Set.univ := by
      rw [show (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
          Metric.closedBall 0 1 ∪ (Metric.closedBall 0 1)ᶜ from (Set.union_compl_self _).symm,
        (smoothingKernel d p).of_union disjoint_compl_right measurableSet_closedBall
        measurableSet_closedBall.compl, hzero_sub _ measurableSet_closedBall.compl subset_rfl,
        add_zero]
    rw [heq_univ,
      show smoothingKernel d p Set.univ = signedIntegral (smoothingKernel d p) (fun _ ↦ 1) by
        rw [signedIntegral_const, one_mul],
      smoothingKernel_def,
      signedIntegral_signedMeasureOfDensity hw (by simpa using hw) aestronglyMeasurable_const]
    simp only [one_mul, smoothingDensity_def]
    rw [integral_finsetSum _ fun _ _ ↦ (((integrableOn_const (hs := measure_ball_lt_top.ne)
      ).integrable_indicator measurableSet_ball).const_mul _).const_mul _]
    calc ∑ i ∈ Finset.Icc 1 p, ∫ x : EuclideanSpace ℝ (Fin d), _
        = ∑ i ∈ Finset.Icc 1 p, (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hr : 0 < (i : ℝ) / (p : ℝ) :=
              div_pos (by exact_mod_cast (Finset.mem_Icc.mp hi).1) hp_pos
            rw [integral_const_mul, integral_unitBall_density hr, mul_one]
      _ = 1 := sum_smoothing_weights_eq_one hp
  refine ⟨hsupp_tv, hmass, fun α hα1 hαp ↦ ?_⟩
  have hmul_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      multiIndexPow x α * smoothingDensity d p x) volume :=
    hw.norm.mono'
      ((contDiff_multiIndexPow α).continuous.aestronglyMeasurable.mul hw.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        by_cases hx : ‖x‖ ≤ 1
        · exact (mul_le_mul_of_nonneg_right (abs_multiIndexPow_le_one_of_norm_le_one hx α)
            (abs_nonneg _)).trans_eq (one_mul _)
        · push Not at hx
          rw [smoothingDensity_eq_zero_of_norm_ge_one d p hx.le, abs_zero, mul_zero])
  rw [smoothingKernel_def, signedIntegral_signedMeasureOfDensity hw hmul_int
    (contDiff_multiIndexPow α).continuous.aestronglyMeasurable]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ multiIndexPow x α * smoothingDensity d p x) =
      fun x ↦ ∑ i ∈ Finset.Icc 1 p,
        ((-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * (unitBallVol d)⁻¹) *
          ((((i : ℝ) / (p : ℝ)) ^ d)⁻¹ * (multiIndexPow x α *
            (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
              (fun _ ↦ (1 : ℝ)) x)) := funext fun x ↦ by
    rw [smoothingDensity_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_inv]; ring
  have hterm_int : ∀ i ∈ Finset.Icc 1 p, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * (unitBallVol d)⁻¹) *
        ((((i : ℝ) / (p : ℝ)) ^ d)⁻¹ * (multiIndexPow x α *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
            (fun _ ↦ (1 : ℝ)) x))) volume := fun i hi ↦ by
    have hr_le : (i : ℝ) / (p : ℝ) ≤ 1 :=
      (div_le_one hp_pos).mpr (by exact_mod_cast (Finset.mem_Icc.mp hi).2)
    have hB : Integrable
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
          (fun _ ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    refine ((hB.mono' ((contDiff_multiIndexPow α).continuous.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.indicator measurableSet_ball))
      (ae_of_all _ fun x ↦ ?_)).const_mul _).const_mul _
    dsimp only [Pi.mul_apply]; rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))
    · rw [Set.indicator_of_mem hx, abs_one, mul_one]
      simp only [Metric.mem_ball, dist_zero_right] at hx
      exact abs_multiIndexPow_le_one_of_norm_le_one (by linarith) α
    · simp [Set.indicator_of_notMem hx]
  rw [hfun, integral_finsetSum _ hterm_int]
  let I₀ : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), multiIndexPow y α *
    (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) y
  have hscale : ∀ i ∈ Finset.Icc 1 p,
      (((i : ℝ) / (p : ℝ)) ^ d)⁻¹ * ∫ x : EuclideanSpace ℝ (Fin d), multiIndexPow x α *
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((i : ℝ) / (p : ℝ))).indicator
          (fun _ ↦ (1 : ℝ)) x = ((i : ℝ) / (p : ℝ)) ^ (multiIndexLen α) * I₀ := fun i hi ↦ by
    let r : ℝ := (i : ℝ) / (p : ℝ)
    have hr : 0 < r := div_pos (by exact_mod_cast (Finset.mem_Icc.mp hi).1) hp_pos
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      multiIndexPow x α * (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ 1) x
    have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume) f r (hR := hr.le)
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hcomp
    rw [← hcomp, show (fun y : EuclideanSpace ℝ (Fin d) ↦ f (r • y)) =
        fun y ↦ r ^ (multiIndexLen α) * (multiIndexPow y α *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).indicator (fun _ ↦ (1 : ℝ)) y) from by
      funext y; simp only [f, multiIndexPow_smul]
      have hmem : r • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ↔
          y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
        exact ⟨fun h ↦ lt_of_mul_lt_mul_left (h.trans_eq (mul_one r).symm) hr.le,
          fun h ↦ (mul_lt_mul_of_pos_left h hr).trans_eq (mul_one r)⟩
      by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 <;>
        simp [hy, hmem],
      integral_const_mul]
  calc ∑ i ∈ Finset.Icc 1 p, ∫ x : EuclideanSpace ℝ (Fin d), _
      = (∑ i ∈ Finset.Icc 1 p,
          (-1 : ℝ) ^ (i - 1) * (Nat.choose p i : ℝ) * ((i : ℝ) / (p : ℝ)) ^ (multiIndexLen α)) *
          ((unitBallVol d)⁻¹ * I₀) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [integral_const_mul, integral_const_mul, hscale i hi]; ring
    _ = 0 := by rw [sum_smoothing_weights_pow_eq_zero hα1 hαp, zero_mul]

/-- Total variation norm bound from Lemma 3.2: `‖κ‖_TV ≤ p · 2^{3p - 1}`. -/
theorem tvNorm_smoothingKernel_le {d p : ℕ} (hp : 1 ≤ p) :
    tvNorm (smoothingKernel d p) ≤ (p : ℝ) * (2 : ℝ) ^ (3 * p - 1) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  calc tvNorm (smoothingKernel d p)
      ≤ ∫ x : EuclideanSpace ℝ (Fin d), |smoothingDensity d p x| :=
        tvNorm_signedMeasureOfDensity_le (smoothingDensity_integrable d p)
    _ ≤ (2 : ℝ) ^ p := integral_abs_smoothingDensity_le hp
    _ ≤ 1 * (2 : ℝ) ^ (3 * p - 1) := by
        rw [one_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (p : ℝ) * (2 : ℝ) ^ (3 * p - 1) :=
        mul_le_mul_of_nonneg_right hp1 (by positivity)

/-- **Lemma 3.2** (`Cramer-Wold.for.Zolotarev.distance.4.tex:494-500`):
for every `p ≥ 1`, there exists a rotationally invariant smoothing kernel `κ = w dx` on `B_1`
satisfying `(3.1)`, `|w(x)| ≤ ω_d⁻¹ p^{d+1} 8^p`, and `‖κ‖_TV ≤ p 2^{3p - 1}`. -/
theorem lemma_3_2_exists_smoothing_kernel {d p : ℕ} (hp : 1 ≤ p) :
    ∃ (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : Integrable w volume),
      (∀ (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (x : EuclideanSpace ℝ (Fin d)), w (U x) = w x) ∧
      IsSmoothingKernel p (signedMeasureOfDensity hw) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        |w x| ≤ (unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p) ∧
      tvNorm (signedMeasureOfDensity hw) ≤ (p : ℝ) * (2 : ℝ) ^ (3 * p - 1) :=
  ⟨smoothingDensity d p, smoothingDensity_integrable d p, smoothingDensity_rot_inv d p,
    isSmoothingKernel_smoothingKernel hp, abs_smoothingDensity_le hp, tvNorm_smoothingKernel_le hp⟩

/-! ### Part 4: Corollary 3.3 (Specialized Smoothing Error Bound) -/

/-- **Corollary 3.3** (`Cramer-Wold.for.Zolotarev.distance.4.tex:509-515`, extended-real form):
`‖s * κ_ε - s‖_{ζ_p} ≤ ((8 d ε)^p / (2 (p - 1)!)) ‖s‖_TV`. -/
theorem corollary_3_3_smoothing_error_eseminorm {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasFiniteMomentSM (p : ℝ) s) :
    zolotarevESeminorm p (s.conv (signedScale ε (smoothingKernel d p)) - s) ≤
      ENNReal.ofReal
        (((8 * (d : ℝ) * ε) ^ p / (2 * ((p - 1).factorial : ℝ))) * tvNorm s) := by
  refine (proposition_3_1_smoothing_error_eseminorm hp hε
    (isSmoothingKernel_smoothingKernel hp) hs).trans (ENNReal.ofReal_le_ofReal ?_)
  have htv := tvNorm_smoothingKernel_le (d := d) hp
  have hs_nn : 0 ≤ tvNorm s := tvNorm_nonneg s
  refine (mul_le_mul_of_nonneg_left htv (by positivity)).trans_eq ?_
  have hfact : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
    exact_mod_cast (show p.factorial = p * (p - 1).factorial by
      cases p with | zero => omega | succ m => simp [Nat.factorial_succ])
  have hpow8 : (2 : ℝ) * (2 : ℝ) ^ (3 * p - 1) = (8 : ℝ) ^ p := by
    calc (2 : ℝ) * (2 : ℝ) ^ (3 * p - 1)
        = (2 : ℝ) ^ 1 * (2 : ℝ) ^ (3 * p - 1) := by rw [pow_one]
      _ = (2 : ℝ) ^ (1 + (3 * p - 1)) := (pow_add 2 1 (3 * p - 1)).symm
      _ = (2 : ℝ) ^ (3 * p) := by rw [show 1 + (3 * p - 1) = 3 * p by omega]
      _ = ((2 : ℝ) ^ 3) ^ p := pow_mul 2 3 p
      _ = (8 : ℝ) ^ p := by norm_num
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((p - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - 1))
  rw [hfact, show (8 * (d : ℝ) * ε) ^ p = (8 : ℝ) ^ p * ((d : ℝ) * ε) ^ p by
      rw [mul_assoc, mul_pow], ← hpow8]
  field_simp [hp0, hf0]

/-- **Corollary 3.3** (`Cramer-Wold.for.Zolotarev.distance.4.tex:509-515`, real-valued form):
`‖s * κ_ε - s‖_{ζ_p} ≤ ((8 d ε)^p / (2 (p - 1)!)) ‖s‖_TV`. -/
theorem corollary_3_3_smoothing_error {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    {s : SignedMeasure (EuclideanSpace ℝ (Fin d))} (hs : HasFiniteMomentSM (p : ℝ) s) :
    zolotarevSeminorm p (s.conv (signedScale ε (smoothingKernel d p)) - s) ≤
      ((8 * (d : ℝ) * ε) ^ p / (2 * ((p - 1).factorial : ℝ))) * tvNorm s := by
  rw [zolotarevSeminorm_def]; have := tvNorm_nonneg s
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (corollary_3_3_smoothing_error_eseminorm hp hε hs)

/-! ### Part 5: Section 7 Convolution Moment Bound and Plancherel Bridge -/

private theorem measure_conv_mono_left {d : ℕ}
    {μ₁ μ₂ ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite ν]
    (h : μ₁ ≤ μ₂) : μ₁ ∗ ν ≤ μ₂ ∗ ν := by
  have hprod : μ₁.prod ν ≤ μ₂.prod ν := Measure.prod_mono h le_rfl
  unfold Measure.conv
  exact Measure.map_mono hprod measurable_add

private theorem integral_norm_rpow_conv_le {d : ℕ} {q ε : ℝ} (hq : 1 ≤ q) (hε : 0 < ε)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : HasMomentBound q 1 μ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ν (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ε)ᶜ = 0) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂(μ ∗ ν) ≤ ν.real Set.univ * (1 + ε) ^ q := by
  have hμ' := (hasMomentBound_iff q 1 μ).mp hμ
  have hq0 : 0 ≤ q := by linarith
  have hint_conv := integrable_norm_rpow_conv_of_support hq0 hε hμ'.2.1 hν
  rw [MeasureTheory.integral_conv hint_conv]
  have hconv_rpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ q) := convexOn_rpow hq
  let a : ℝ := 1 / (1 + ε); let b : ℝ := ε / (1 + ε)
  have hab : a + b = 1 := by simp only [a, b]; field_simp [(by linarith : 1 + ε ≠ 0)]
  have hpt_add : ∀ x : EuclideanSpace ℝ (Fin d),
      (‖x‖ + ε) ^ q ≤ a * (1 + ε) ^ q * ‖x‖ ^ q + b * (1 + ε) ^ q := fun x ↦ by
    have hlin : a • ((1 + ε) * ‖x‖) + b • (1 + ε) = ‖x‖ + ε := by
      simp only [smul_eq_mul, a, b]; field_simp [(by linarith : 1 + ε ≠ 0)]
    have hj := hconv_rpow.2 (Set.mem_Ici.mpr (show 0 ≤ (1 + ε) * ‖x‖ by positivity))
      (Set.mem_Ici.mpr (show (0 : ℝ) ≤ 1 + ε by linarith))
      (show 0 ≤ a by positivity) (show 0 ≤ b by positivity) hab
    dsimp only at hj
    rw [hlin, smul_eq_mul, smul_eq_mul, Real.mul_rpow (by linarith) (norm_nonneg x)] at hj
    linarith
  have hinner_le : ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ y, ‖x + y‖ ^ q ∂ν ≤ ν.real Set.univ * (a * (1 + ε) ^ q * ‖x‖ ^ q + b * (1 + ε) ^ q) := by
    intro x
    have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x + y‖ ^ q) ν :=
      integrable_of_continuous_of_support_closedBall hν
        ((continuous_norm.comp (continuous_const.add continuous_id)).rpow_const
          fun _ ↦ Or.inr hq0)
    have hae_y : ∀ᵐ y ∂ν, ‖x + y‖ ^ q ≤ (‖x‖ + ε) ^ q :=
      (ae_norm_le_of_closedBall_compl hν).mono fun y hy ↦
        Real.rpow_le_rpow (norm_nonneg _) ((norm_add_le x y).trans (by linarith)) hq0
    calc ∫ y, ‖x + y‖ ^ q ∂ν
        ≤ ∫ _y, (‖x‖ + ε) ^ q ∂ν := integral_mono_ae hy_int (integrable_const _) hae_y
      _ = ν.real Set.univ * (‖x‖ + ε) ^ q := by rw [integral_const, smul_eq_mul]
      _ ≤ ν.real Set.univ * (a * (1 + ε) ^ q * ‖x‖ ^ q + b * (1 + ε) ^ q) :=
          mul_le_mul_of_nonneg_left (hpt_add x) measureReal_nonneg
  have hrhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ν.real Set.univ * (a * (1 + ε) ^ q * ‖x‖ ^ q + b * (1 + ε) ^ q)) μ :=
    ((hμ'.2.1.const_mul _).add (integrable_const _)).const_mul _
  calc ∫ x, ∫ y, ‖x + y‖ ^ q ∂ν ∂μ
      ≤ ∫ x, ν.real Set.univ * (a * (1 + ε) ^ q * ‖x‖ ^ q + b * (1 + ε) ^ q) ∂μ :=
        integral_mono (integrable_integral_conv_left hint_conv) hrhs_int hinner_le
    _ = ν.real Set.univ * (a * (1 + ε) ^ q * (∫ x, ‖x‖ ^ q ∂μ) + b * (1 + ε) ^ q) := by
        rw [integral_const_mul, integral_add (hμ'.2.1.const_mul _) (integrable_const _),
          integral_const_mul, integral_const, probReal_univ (μ := μ), one_smul]
    _ ≤ ν.real Set.univ * (a * (1 + ε) ^ q * 1 + b * (1 + ε) ^ q) := by
        have h1 : ∫ x, ‖x‖ ^ q ∂μ ≤ 1 := by simpa using hμ'.2.2
        have : 0 ≤ a := by positivity
        gcongr
    _ = ν.real Set.univ * (1 + ε) ^ q := by
        calc ν.real Set.univ * (a * (1 + ε) ^ q * 1 + b * (1 + ε) ^ q)
            = ν.real Set.univ * ((a + b) * (1 + ε) ^ q) := by ring
          _ = ν.real Set.univ * (1 + ε) ^ q := by rw [hab, one_mul]

/-- **Section 7 moment bound (`Cramer-Wold.for.Zolotarev.distance.4.tex:1148-1174`)**:
for probability measures `μ, ν ∈ 𝔓_q(1)` (`1 ≤ p < q`) and `ε > 0`, the convolved difference
`s_ε = (μ - ν) * κ_ε` satisfies `∫ ‖x‖^q d|s_ε| ≤ p 2^{3p} (1 + ε)^q`. -/
theorem moment_bound_conv_smoothingKernel {d p : ℕ} (hp : 1 ≤ p) {q ε : ℝ} (hq : (p : ℝ) < q)
    (hε : 0 < ε) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasMomentBound q 1 μ) (hν : HasMomentBound q 1 ν) :
    HasFiniteMomentSM q ((μ.toSignedMeasure - ν.toSignedMeasure).conv
        (signedScale ε (smoothingKernel d p))) ∧
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ q ∂((μ.toSignedMeasure - ν.toSignedMeasure).conv
          (signedScale ε (smoothingKernel d p))).totalVariation ≤
        (p : ℝ) * (2 : ℝ) ^ (3 * p) * (1 + ε) ^ q := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq1 : 1 ≤ q := by linarith
  have hq0 : 0 ≤ q := by linarith
  set κ := smoothingKernel d p; set κ_ε := signedScale ε κ
  set s := μ.toSignedMeasure - ν.toSignedMeasure
  have hκε_supp := signedScale_totalVariation_closedBall_compl hε
    ((isSmoothingKernel_iff p κ).mp (isSmoothingKernel_smoothingKernel hp)).1
  have htv_le : (s.conv κ_ε).totalVariation ≤
      μ ∗ κ_ε.totalVariation + ν ∗ κ_ε.totalVariation := by
    calc (s.conv κ_ε).totalVariation
        ≤ s.totalVariation ∗ κ_ε.totalVariation := totalVariation_conv_le s κ_ε
      _ ≤ (μ + ν) ∗ κ_ε.totalVariation :=
          measure_conv_mono_left (totalVariation_toSignedMeasure_sub_le μ ν)
      _ = μ ∗ κ_ε.totalVariation + ν ∗ κ_ε.totalVariation := Measure.add_conv _ _ _
  have hμ_conv := integrable_norm_rpow_conv_of_support hq0 hε
    ((hasMomentBound_iff q 1 μ).mp hμ).2.1 hκε_supp
  have hν_conv := integrable_norm_rpow_conv_of_support hq0 hε
    ((hasMomentBound_iff q 1 ν).mp hν).2.1 hκε_supp
  refine ⟨(hasFiniteMomentSM_iff q _).mpr ((hμ_conv.add_measure hν_conv).mono_measure htv_le), ?_⟩
  have hmono := integral_mono_measure htv_le
    (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) q) (hμ_conv.add_measure hν_conv)
  calc ∫ x, ‖x‖ ^ q ∂(s.conv κ_ε).totalVariation
      ≤ ∫ x, ‖x‖ ^ q ∂(μ ∗ κ_ε.totalVariation) + ∫ x, ‖x‖ ^ q ∂(ν ∗ κ_ε.totalVariation) :=
        hmono.trans_eq (integral_add_measure hμ_conv hν_conv)
    _ ≤ κ_ε.totalVariation.real Set.univ * (1 + ε) ^ q +
          κ_ε.totalVariation.real Set.univ * (1 + ε) ^ q :=
        add_le_add (integral_norm_rpow_conv_le hq1 hε hμ hκε_supp)
          (integral_norm_rpow_conv_le hq1 hε hν hκε_supp)
    _ = 2 * tvNorm κ * (1 + ε) ^ q := by
        rw [← tvNorm_def, tvNorm_signedScale hε κ]; ring
    _ ≤ 2 * ((p : ℝ) * (2 : ℝ) ^ (3 * p - 1)) * (1 + ε) ^ q := by
        have := tvNorm_smoothingKernel_le (d := d) hp; gcongr
    _ = (p : ℝ) * (2 : ℝ) ^ (3 * p) * (1 + ε) ^ q := by
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (3 * p - 1) = (2 : ℝ) ^ (3 * p) := by
          calc (2 : ℝ) * (2 : ℝ) ^ (3 * p - 1)
              = (2 : ℝ) ^ 1 * (2 : ℝ) ^ (3 * p - 1) := by rw [pow_one]
            _ = (2 : ℝ) ^ (1 + (3 * p - 1)) := (pow_add 2 1 (3 * p - 1)).symm
            _ = (2 : ℝ) ^ (3 * p) := by rw [show 1 + (3 * p - 1) = 3 * p by omega]
        calc 2 * ((p : ℝ) * (2 : ℝ) ^ (3 * p - 1)) * (1 + ε) ^ q
            = (p : ℝ) * (2 * (2 : ℝ) ^ (3 * p - 1)) * (1 + ε) ^ q := by ring
          _ = (p : ℝ) * (2 : ℝ) ^ (3 * p) * (1 + ε) ^ q := by rw [h2]

/-- The Fourier transform of `smoothingDensity d p` is real-valued (`conj (h(t)) = h(t)`). -/
theorem fourierTransformCW_smoothingDensity_conj (d p : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (fourierTransformCW (smoothingDensity d p) t) =
      fourierTransformCW (smoothingDensity d p) t := by
  rw [fourierTransformCW_def, ← integral_conj]
  have hneg : ∫ x : EuclideanSpace ℝ (Fin d),
        starRingEnd ℂ (Complex.exp (Complex.I * (inner ℝ t x : ℂ)) *
          (smoothingDensity d p x : ℂ)) =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (inner ℝ t (-x) : ℂ)) * (smoothingDensity d p (-x) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal, inner_neg_right, Complex.ofReal_neg, smoothingDensity_neg]
    congr 2; ring
  rw [hneg, integral_neg_eq_self (f := fun x : EuclideanSpace ℝ (Fin d) ↦
    Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (smoothingDensity d p x : ℂ))]

private theorem memLp_fourierTransformCW_two {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : Integrable u volume) (hu₂ : MemLp u 2 volume) :
    MemLp (fourierTransformCW u) 2 volume := by
  have hlp := (Complex.ofRealCLM.integrable_comp hu).memLp_bochnerFourier_two
    (Complex.ofRealCLM.comp_memLp' hu₂)
  have hfun : fourierTransformCW u = fun t ↦
      ((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ) • bochnerFourier (fun x ↦ (u x : ℂ)) (-t) :=
    funext fun t ↦ by
      rw [fourierTransformCW_eq_bochnerFourierInv, bochnerFourierInv_eq_bochnerFourier_neg]
  rw [hfun]
  exact (hlp.comp_measurePreserving (Measure.measurePreserving_neg volume)).const_smul
    (((2 * Real.pi) ^ ((d : ℝ) / 2) : ℝ))

private theorem integrable_comp_smul_of_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ f (ε • t)) volume := by
  have hmap : Measure.map (fun t : EuclideanSpace ℝ (Fin d) ↦ ε • t) volume =
      ENNReal.ofReal |(ε ^ d)⁻¹| • volume := by
    simpa [finrank_euclideanSpace] using
      Measure.map_addHaar_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hε.ne'
  have hsmul_int : Integrable f
      (Measure.map (fun t : EuclideanSpace ℝ (Fin d) ↦ ε • t) volume) := by
    rw [hmap]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure hsmul_int.aestronglyMeasurable
    (continuous_const_smul ε).measurable.aemeasurable).mp hsmul_int

/-- **Section 7 `L²` Fourier bound (`Cramer-Wold.for.Zolotarev.distance.4.tex:1218-1225`)**:
`∫ |h(ε t)|² dt ≤ (2π)^d ε^{-d} ω_d⁻¹ p^{d+1} 8^p`. -/
theorem fourierTransformCW_smoothingDensity_l2_bound {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierTransformCW (smoothingDensity d p) (ε • t)‖ ^ 2) volume ∧
      ∫ t : EuclideanSpace ℝ (Fin d),
          ‖fourierTransformCW (smoothingDensity d p) (ε • t)‖ ^ 2 ≤
        (2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
          (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by
  have hw := smoothingDensity_integrable d p
  have hw₂ := smoothingDensity_memLp d p
  have hft_lp := memLp_fourierTransformCW_two hw hw₂
  refine ⟨integrable_comp_smul_of_pos hε
    ((memLp_two_iff_integrable_sq_norm hft_lp.aestronglyMeasurable).mp hft_lp), ?_⟩
  have hscale := Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖fourierTransformCW (smoothingDensity d p) t‖ ^ 2)
    ε (hR := hε.le)
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hscale
  rw [integral_norm_sq_fourierTransformCW_eq hw hw₂] at hscale; rw [hscale]
  have hw_sq_le : ∫ x : EuclideanSpace ℝ (Fin d), (smoothingDensity d p x) ^ 2 ≤
      (unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by
    have hω : 0 < unitBallVol d := unitBallVol_pos d
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    let M : ℝ := (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (2 : ℝ) ^ p
    calc ∫ x : EuclideanSpace ℝ (Fin d), (smoothingDensity d p x) ^ 2
        ≤ ∫ x : EuclideanSpace ℝ (Fin d), M * |smoothingDensity d p x| :=
          integral_mono hw₂.integrable_sq (hw.abs.const_mul M) fun x ↦ by
            rw [← sq_abs, sq]
            exact mul_le_mul_of_nonneg_right (abs_smoothingDensity_le_sharp hp x) (abs_nonneg _)
      _ = M * ∫ x : EuclideanSpace ℝ (Fin d), |smoothingDensity d p x| := integral_const_mul M _
      _ ≤ M * (2 : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (integral_abs_smoothingDensity_le hp) (by positivity)
      _ = (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (4 : ℝ) ^ p := by
          have h4 : (2 : ℝ) ^ p * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by rw [← mul_pow]; norm_num
          calc M * (2 : ℝ) ^ p = (unitBallVol d)⁻¹ * (p : ℝ) ^ d * ((2 : ℝ) ^ p * (2 : ℝ) ^ p) :=
                by simp only [M]; ring
            _ = (unitBallVol d)⁻¹ * (p : ℝ) ^ d * (4 : ℝ) ^ p := by rw [h4]
      _ ≤ (unitBallVol d)⁻¹ * ((p : ℝ) ^ d * (p : ℝ)) * (8 : ℝ) ^ p := by
          have h1 : (p : ℝ) ^ d ≤ (p : ℝ) ^ d * (p : ℝ) :=
            le_mul_of_one_le_right (by positivity) hp1
          have h2 : (4 : ℝ) ^ p ≤ (8 : ℝ) ^ p := pow_le_pow_left₀ (by norm_num) (by norm_num) p
          gcongr
      _ = (unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by rw [pow_succ]
  have hε_rpow : (ε ^ d)⁻¹ = ε ^ (-(d : ℝ)) := by rw [Real.rpow_neg hε.le, Real.rpow_natCast]
  calc (ε ^ d)⁻¹ * ((2 * Real.pi) ^ d * ∫ x, (smoothingDensity d p x) ^ 2)
      = (2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * ∫ x, (smoothingDensity d p x) ^ 2 := by
        rw [hε_rpow]; ring
    _ ≤ (2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) *
          ((unitBallVol d)⁻¹ * (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p) :=
        mul_le_mul_of_nonneg_left hw_sq_le (by positivity)
    _ = (2 * Real.pi) ^ d * ε ^ (-(d : ℝ)) * (unitBallVol d)⁻¹ *
          (p : ℝ) ^ (d + 1) * (8 : ℝ) ^ p := by ring

private theorem exists_bound_of_cont_supp {d : ℕ} {r : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : Continuous u) (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin d), |u x| ≤ M := by
  obtain ⟨Mu, hMu⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).exists_bound_of_continuousOn
      hu_cont.continuousOn
  refine ⟨max Mu 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ ≤ r
  · have h1 := hMu x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  · push Not at hx; rw [hsupp x hx, abs_zero]; exact le_max_right _ _

private theorem integrable_scaled_density_sub_prod {d p : ℕ} {ε : ℝ} (hε : 0 < ε)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • (z.2 - z.1))) (η.prod volume) := by
  let wε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • x)
  have hwε_meas : Measurable wε := measurable_const.mul
    ((measurable_smoothingDensity d p).comp (continuous_const_smul ε⁻¹).measurable)
  have hwε_int : Integrable wε volume :=
    (integrable_comp_smul_of_pos (inv_pos.mpr hε) (smoothingDensity_integrable d p)).const_mul _
  refine ⟨(hwε_meas.comp (measurable_snd.sub measurable_fst)).aestronglyMeasurable, ?_⟩
  change ∫⁻ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
    ‖wε (z.2 - z.1)‖ₑ ∂(η.prod volume) < ⊤
  rw [lintegral_prod (f := fun z ↦ ‖wε (z.2 - z.1)‖ₑ)
    (hwε_meas.comp (measurable_snd.sub measurable_fst)).eNorm.aemeasurable]
  dsimp only
  simp_rw [lintegral_sub_right_eq_self (fun x ↦ ‖wε x‖ₑ), lintegral_const, measure_univ, mul_one]
  exact hwε_int.2

private theorem convolved_density_props {d p : ℕ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε)
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] :
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      ∫ y, (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • (x - y)) ∂η
    Integrable ρ volume ∧ MemLp ρ 2 volume ∧
      (∀ t : EuclideanSpace ℝ (Fin d),
        fourierTransformCW ρ t = charFun η t * fourierTransformCW (smoothingDensity d p) (ε • t)) ∧
      (∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ), Continuous u →
        (∀ x, r < ‖x‖ → u x = 0) →
        signedIntegral (η.toSignedMeasure.conv (signedScale ε (smoothingKernel d p))) u =
          ∫ x, u x * ρ x) := by
  intro ρ
  let wε : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • x)
  have hprod_int := integrable_scaled_density_sub_prod (p := p) hε η
  have hρ_int : Integrable ρ volume := hprod_int.integral_prod_right
  let Mε : ℝ := (ε ^ d)⁻¹ * ((unitBallVol d)⁻¹ * (p : ℝ) ^ d * (2 : ℝ) ^ p)
  have hwε_bd : ∀ z : EuclideanSpace ℝ (Fin d), |wε z| ≤ Mε := fun z ↦ by
    simp only [wε, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hε d))]
    exact mul_le_mul_of_nonneg_left (abs_smoothingDensity_le_sharp hp _) (by positivity)
  have hρ_bd : ∀ x : EuclideanSpace ℝ (Fin d), |ρ x| ≤ Mε := fun x ↦ by
    have hwε_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ wε (x - y)) :=
      (measurable_const.mul ((measurable_smoothingDensity d p).comp
        (continuous_const_smul ε⁻¹).measurable)).comp (measurable_const.sub measurable_id)
    calc |ρ x| ≤ ∫ y, |wε (x - y)| ∂η := abs_integral_le_integral_abs
      _ ≤ ∫ _y, Mε ∂η := integral_mono
          (Integrable.of_bound hwε_meas.aestronglyMeasurable Mε
            (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hwε_bd _)).abs
          (integrable_const Mε) (fun y ↦ hwε_bd _)
      _ = Mε := by rw [integral_const, probReal_univ, one_smul]
  have hρ_lp : MemLp ρ 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hρ_int.aestronglyMeasurable]
    refine (hρ_int.abs.const_mul Mε).mono' (hρ_int.aestronglyMeasurable.norm.pow 2)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hρ_bd x) (abs_nonneg _)
  have hft : ∀ t : EuclideanSpace ℝ (Fin d),
      fourierTransformCW ρ t = charFun η t * fourierTransformCW (smoothingDensity d p) (ε • t) := by
    intro t
    let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun x y ↦
      Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (wε (x - y) : ℂ)
    have hF_int : Integrable (Function.uncurry F) (volume.prod η) := by
      have hswap : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          wε (z.1 - z.2)) (volume.prod η) := hprod_int.swap
      have hmeas_exp : AEStronglyMeasurable
          (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (Complex.I * (inner ℝ t z.1 : ℂ))) (volume.prod η) :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_fst)))).aestronglyMeasurable
      refine hswap.norm.mono' (hmeas_exp.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        hswap.aestronglyMeasurable)) (ae_of_all _ fun z ↦ ?_)
      dsimp only [Function.uncurry, F]
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
    rw [fourierTransformCW_def]
    have hrew1 : ∀ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ρ x : ℂ) = ∫ y, F x y ∂η := fun x ↦ by
      have hof : (ρ x : ℂ) = ∫ y, (wε (x - y) : ℂ) ∂η :=
        (integral_ofReal (𝕜 := ℂ) (μ := η) (f := fun y ↦ wε (x - y))).symm
      rw [hof, ← integral_const_mul]
    simp_rw [hrew1]
    rw [integral_integral_swap hF_int]
    have hshift : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫ x : EuclideanSpace ℝ (Fin d), F x y =
          Complex.exp (Complex.I * (inner ℝ t y : ℂ)) *
            fourierTransformCW (smoothingDensity d p) (ε • t) := fun y ↦ by
      rw [← integral_add_right_eq_self (μ := volume) (fun x ↦ F x y) y,
        show (fun x : EuclideanSpace ℝ (Fin d) ↦ F (x + y) y) =
          fun x ↦ Complex.exp (Complex.I * (inner ℝ t y : ℂ)) *
            (Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (wε x : ℂ)) from funext fun x ↦ by
          simp only [F, add_sub_cancel_right, inner_add_right, Complex.ofReal_add, mul_add,
            Complex.exp_add]; ring, integral_const_mul]
      congr 1
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) *
            (smoothingDensity d p (ε⁻¹ • x) : ℂ)) ε (hR := hε.le)
      simp only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul] at hcomp
      have hlhs : ∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (wε x : ℂ) =
          (((ε ^ d)⁻¹ : ℝ) : ℂ) * ∫ x : EuclideanSpace ℝ (Fin d),
            Complex.exp (Complex.I * (inner ℝ t x : ℂ)) *
              (smoothingDensity d p (ε⁻¹ • x) : ℂ) := by
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [wε, Complex.ofReal_mul]; ring)
      rw [hlhs, ← hcomp, fourierTransformCW_def]
      exact integral_congr_ae (ae_of_all _ fun v ↦ by
        dsimp only; rw [inv_smul_smul₀ hε.ne', inner_smul_right, inner_smul_left]; simp)
    simp_rw [hshift]
    rw [integral_mul_const, MeasureTheory.charFun_apply]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [real_inner_comm, mul_comm Complex.I])
  have hint_u : ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ), Continuous u →
      (∀ x, r < ‖x‖ → u x = 0) →
      signedIntegral (η.toSignedMeasure.conv (signedScale ε (smoothingKernel d p))) u =
        ∫ x, u x * ρ x := by
    intro u r hu_cont hsupp
    obtain ⟨Mu, _, hu_bd⟩ := exists_bound_of_cont_supp hu_cont hsupp
    have hu_conv_int : Integrable u
        (η.toSignedMeasure.totalVariation ∗ (signedScale ε (smoothingKernel d p)).totalVariation) :=
      Integrable.of_bound hu_cont.aestronglyMeasurable Mu
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd x)
    rw [signedIntegral_conv_signedScale hε η.toSignedMeasure (smoothingKernel d p) hu_cont
      hu_conv_int]
    have hjd : η.toSignedMeasure.toJordanDecomposition =
        ⟨η, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
    rw [signedIntegral_def, hjd]; simp only [integral_zero_measure, sub_zero]
    have hinner_eq : ∀ y : EuclideanSpace ℝ (Fin d),
        signedIntegral (smoothingKernel d p) (fun z ↦ u (y + ε • z)) =
          ∫ x : EuclideanSpace ℝ (Fin d), u x * wε (x - y) := fun y ↦ by
      have hcont_z : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ u (y + ε • z)) :=
        hu_cont.comp (continuous_const.add (continuous_const_smul ε))
      have hmul_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
          u (y + ε • z) * smoothingDensity d p z) volume :=
        ((smoothingDensity_integrable d p).norm.const_mul Mu).mono'
          (hcont_z.aestronglyMeasurable.mul (smoothingDensity_integrable d p).aestronglyMeasurable)
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right (hu_bd _) (abs_nonneg _))
      rw [smoothingKernel_def,
        signedIntegral_signedMeasureOfDensity (smoothingDensity_integrable d p) hmul_int
          hcont_z.aestronglyMeasurable]
      have hcomp := Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun v : EuclideanSpace ℝ (Fin d) ↦ u (y + v) * smoothingDensity d p (ε⁻¹ • v))
        ε (hR := hε.le)
      simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at hcomp
      rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ u (y + ε • z) * smoothingDensity d p z) =
          fun z ↦ u (y + ε • z) * smoothingDensity d p (ε⁻¹ • (ε • z)) from
        funext fun z ↦ by rw [inv_smul_smul₀ hε.ne'], hcomp, ← integral_const_mul,
        ← integral_sub_right_eq_self (μ := volume) (fun v : EuclideanSpace ℝ (Fin d) ↦
          (ε ^ d)⁻¹ * (u (y + v) * smoothingDensity d p (ε⁻¹ • v))) y]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [wε, add_sub_cancel]; ring)
    simp_rw [hinner_eq]
    have hprod_u : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        u z.2 * wε (z.2 - z.1)) (η.prod volume) :=
      (hprod_int.norm.const_mul Mu).mono'
        ((hu_cont.comp continuous_snd).aestronglyMeasurable.mul hprod_int.aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hu_bd z.2) (abs_nonneg _))
    rw [integral_integral_swap hprod_u]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [integral_const_mul])
  exact ⟨hρ_int, hρ_lp, hft, hint_u⟩

/-- **Section 7 Plancherel bridge (`Cramer-Wold.for.Zolotarev.distance.4.tex:1196-1205`)**:
for probability measures `μ, ν` and continuous `u` supported on `B_r` (`r ≥ 0`),
`∫ u d((μ - ν) * κ_ε) = (2π)^{-d} ∫ û(t) conj(f_μ(t) - f_ν(t)) h(ε t) dt`. -/
theorem signedIntegral_conv_smoothingKernel_eq_fourier {d p : ℕ} (hp : 1 ≤ p)
    {ε r : ℝ} (hε : 0 < ε)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_cont : Continuous u)
    (hsupp : ∀ x : EuclideanSpace ℝ (Fin d), r < ‖x‖ → u x = 0) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
        fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
          fourierTransformCW (smoothingDensity d p) (ε • t)) volume ∧
      ((signedIntegral ((μ.toSignedMeasure - ν.toSignedMeasure).conv
          (signedScale ε (smoothingKernel d p))) u : ℝ) : ℂ) =
        ((2 * Real.pi) ^ d : ℂ)⁻¹ *
          ∫ t : EuclideanSpace ℝ (Fin d),
            fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
              fourierTransformCW (smoothingDensity d p) (ε • t) := by
  have hu_cs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) fun x hx ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]
        by_contra hlt; push Not at hlt; exact hx (hsupp x hlt)
  have hu_int : Integrable u volume := hu_cont.integrable_of_hasCompactSupport hu_cs
  have hu_lp : MemLp u 2 volume := hu_cont.memLp_of_hasCompactSupport hu_cs
  obtain ⟨hρμ_int, hρμ_lp, hρμ_ft, hρμ_u⟩ := convolved_density_props hp hε μ
  obtain ⟨hρν_int, hρν_lp, hρν_ft, hρν_u⟩ := convolved_density_props hp hε ν
  let ρμ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∫ y, (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • (x - y)) ∂μ
  let ρν : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ∫ y, (ε ^ d)⁻¹ * smoothingDensity d p (ε⁻¹ • (x - y)) ∂ν
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ρμ x - ρν x
  have hv_int : Integrable v volume := hρμ_int.sub hρν_int
  have hv_lp : MemLp v 2 volume := hρμ_lp.sub hρν_lp
  have hv_ft : ∀ t : EuclideanSpace ℝ (Fin d),
      fourierTransformCW v t =
        (charFun μ t - charFun ν t) * fourierTransformCW (smoothingDensity d p) (ε • t) := by
    intro t
    have hint_f : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Integrable f volume →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (f x : ℂ)) volume := fun f hf ↦ by
      have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ))) volume :=
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable
      refine hf.norm.mono' (hmeas.mul (Complex.ofRealCLM.continuous.comp_aestronglyMeasurable
        hf.aestronglyMeasurable)) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real]
    rw [fourierTransformCW_def, show (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (v x : ℂ)) =
        fun x ↦ Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ρμ x : ℂ) -
          Complex.exp (Complex.I * (inner ℝ t x : ℂ)) * (ρν x : ℂ) from
        funext fun x ↦ by simp only [v, Complex.ofReal_sub]; ring,
      integral_sub (hint_f ρμ hρμ_int) (hint_f ρν hρν_int),
      ← fourierTransformCW_def, ← fourierTransformCW_def, hρμ_ft t, hρν_ft t]
    ring
  have hintegrand_eq : (fun t : EuclideanSpace ℝ (Fin d) ↦
        fourierTransformCW u t * starRingEnd ℂ (charFun μ t - charFun ν t) *
          fourierTransformCW (smoothingDensity d p) (ε • t)) =
      fun t ↦ fourierTransformCW u t * starRingEnd ℂ (fourierTransformCW v t) :=
    funext fun t ↦ by rw [hv_ft t, map_mul, fourierTransformCW_smoothingDensity_conj, mul_assoc]
  have hfu_lp := memLp_fourierTransformCW_two hu_int hu_lp
  have hfv_conj_lp : MemLp (fun t ↦ starRingEnd ℂ (fourierTransformCW v t)) 2 volume :=
    Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_fourierTransformCW_two hv_int hv_lp)
  refine ⟨by rw [hintegrand_eq]; exact hfu_lp.integrable_mul hfv_conj_lp, ?_⟩
  have hparseval := integral_mul_conj_fourierTransformCW_eq hu_int hu_lp hv_int hv_lp
  rw [← hintegrand_eq] at hparseval
  have h2pi_ne : ((2 * Real.pi) ^ d : ℂ) ≠ 0 := by
    norm_cast; positivity
  have hlhs_real : signedIntegral ((μ.toSignedMeasure - ν.toSignedMeasure).conv
        (signedScale ε (smoothingKernel d p))) u = ∫ x, u x * v x := by
    obtain ⟨Mu, _, hu_bd⟩ := exists_bound_of_cont_supp hu_cont hsupp
    have hu_int_sm : ∀ s : SignedMeasure (EuclideanSpace ℝ (Fin d)),
        Integrable u s.totalVariation := fun _ ↦
      Integrable.of_bound hu_cont.aestronglyMeasurable Mu
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hu_bd x)
    have h1 : Integrable (fun x ↦ u x * ρμ x) volume := hu_lp.integrable_mul hρμ_lp
    have h2 : Integrable (fun x ↦ u x * ρν x) volume := hu_lp.integrable_mul hρν_lp
    rw [SignedMeasure.sub_conv, sub_eq_add_neg,
      signedIntegral_add_measure _ _ (hu_int_sm _)
        (by rw [SignedMeasure.totalVariation_neg]; exact hu_int_sm _),
      signedIntegral_neg_measure, ← sub_eq_add_neg,
      hρμ_u u r hu_cont hsupp, hρν_u u r hu_cont hsupp, ← integral_sub h1 h2]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [v]; ring)
  have hof : ((∫ x, u x * v x : ℝ) : ℂ) = ∫ x, ((u x * v x : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun x ↦ u x * v x)).symm
  rw [hlhs_real, hof, hparseval, inv_mul_cancel_left₀ h2pi_ne]

end Papers.arxiv_2506_17745
