module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05032.AccuracyAndSmoothing
public import Papers.arxiv_2506_05032.HigherDimTheorems

/-!
# Empirical Metric Benchmarks and Joint Intended-Domain Non-Vacuity Witness

This module provides constructive PGD and feature-attribution metric benchmarks together with a
joint intended-domain non-vacuity witness exercising all main results simultaneously for Zeming
Wei, Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial
Training"* (`arXiv:2506.05032v1`):

1. **Empirical metric and PGD sanity checks**:
   - `Papers.arxiv_2506_05032.linftyBallProj_clamp_example` and
     `Papers.arxiv_2506_05032.binarySharedLogit_sub_example`: concrete $\ell_\infty$ clamping
     onto `Metric.closedBall 0 1` and shared-feature cancellation in binary classification.
   - `Papers.arxiv_2506_05032.cas_orthogonal_classifier_eq_zero` and
     `Papers.arxiv_2506_05032.cas_shared_classifier_eq_two`: contrasting `CAS = 0` for
     orthogonal class attribution vectors against `CAS = 2` when two classes share a feature via
     `classMeanAttribution` and `featureAttrCorrMatrix`.
   - `Papers.arxiv_2506_05032.iCas_vs_allPairs_cancellation`: instance-wise metric benchmark on
     sign-symmetric class clusters where `allPairsCorrMatrix` vanishes (`CAS = 0`) while
     `instanceWiseCorrMatrix` stays positive (`I-CAS = 2`).
2. **Joint intended-domain non-vacuity witness**:
   - `Papers.arxiv_2506_05032.intendedDomain_nonVacuity_witness`: verifies all standing and
     sharp hypotheses simultaneously at
     $(\mu, \sigma, \lambda, \beta, K) = (2, \sqrt{\pi}, 1, 1/6, 2)$ and exercises the main
     threshold, accuracy monotonicity, label-smoothing, and `6K`-dimensional results on those
     concrete parameters.

## Main declarations

- `Papers.arxiv_2506_05032.linftyBallProj_clamp_example`,
  `Papers.arxiv_2506_05032.binarySharedLogit_sub_example`,
  `Papers.arxiv_2506_05032.cas_orthogonal_classifier_eq_zero`,
  `Papers.arxiv_2506_05032.cas_shared_classifier_eq_two`,
  `Papers.arxiv_2506_05032.iCas_vs_allPairs_cancellation`.
- `Papers.arxiv_2506_05032.intendedDomain_nonVacuity_witness`.

## Source correspondence

- Section 2.1: `linftyBallProj_clamp_example`.
- Appendix E.1 (`\label{sec:high-dim}`, binary classification remark):
  `binarySharedLogit_sub_example`.
- Section 3.1 & Appendix A:
  `cas_orthogonal_classifier_eq_zero`, `cas_shared_classifier_eq_two`.
- Section 5.3 (Instance-wise Metric Analysis): `iCas_vs_allPairs_cancellation`.
- Section 4.2 & Appendix E.1: `intendedDomain_nonVacuity_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2506_05032

/-! ### Empirical metric and PGD sanity checks -/

section EmpiricalMetricSanity

/-- Concrete $\ell_\infty$ clamping check: `linftyBallProj (0 : Fin 2 → ℝ) 1` clamps `(3, -2)`
to `(1, -1)` inside `Metric.closedBall 0 1`, while leaving `(1/2, -1/2)` unchanged. -/
theorem linftyBallProj_clamp_example :
    let x : Fin 2 → ℝ := 0
    let zOut : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else -2
    let zIn : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 / 2 else -1 / 2
    linftyBallProj x 1 zOut 0 = 1 ∧
    linftyBallProj x 1 zOut 1 = -1 ∧
    linftyBallProj x 1 zOut ∈ Metric.closedBall x 1 ∧
    linftyBallProj x 1 zIn = zIn := by
  intro x zOut zIn
  have hzIn : zIn ∈ Metric.closedBall x 1 := by
    rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
    intro j
    fin_cases j <;> simp [x, zIn] <;> norm_num
  refine ⟨?_, ?_, linftyBallProj_mem_closedBall x zero_le_one zOut, linftyBallProj_eq_self hzIn⟩
  · simp only [linftyBallProj_apply, x, zOut, Pi.zero_apply, ↓reduceIte]
    norm_num
  · simp only [linftyBallProj_apply, x, zOut, Pi.zero_apply, Fin.one_eq_zero_iff]
    norm_num

/-- Concrete check of binary shared-feature cancellation: changing the shared coordinate leaves the
logit difference `binarySharedLogit 2 5 3 1 c 0 - binarySharedLogit 2 5 3 1 c 1 = 4` unchanged. -/
theorem binarySharedLogit_sub_example :
    binarySharedLogit 2 5 3 1 7 0 - binarySharedLogit 2 5 3 1 7 1 = 4 ∧
    binarySharedLogit 2 5 3 1 7 0 - binarySharedLogit 2 5 3 1 7 1 =
      binarySharedLogit 2 5 3 1 100 0 - binarySharedLogit 2 5 3 1 100 1 := by
  rw [binarySharedLogit_sub_eq, binarySharedLogit_sub_eq]
  norm_num

private lemma euclid3_inner_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma euclid2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_eq_one_of_inner_self_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : E} (hu : ⟪u, u⟫_ℝ = 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, hu]
  have hnonneg : (0 : ℝ) ≤ ‖u‖ := norm_nonneg u
  nlinarith

private lemma sup'_pair_real {α : Type*} [DecidableEq α] (a b : α) (f : α → ℝ) :
    ({a, b} : Finset α).sup' (Finset.insert_nonempty _ _) f = max (f a) (f b) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ f fun x hx ↦ ?_
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact le_max_left _ _
    · rw [Finset.mem_singleton.mp hx']
      exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' f (Finset.mem_insert_self a {b}))
      (Finset.le_sup' f (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))

/-- Orthogonal attribution sanity benchmark (`K = 3, n = 3`): when `W = 1`, `g = id`, and each class
cluster `D i` consists of the clean standard basis vector `Pi.single i 1`, the class mean
attributions `classMeanAttribution` are pairwise orthogonal and yield `CAS = 0`. -/
theorem cas_orthogonal_classifier_eq_zero :
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := id
    let D : Fin 3 → Finset (Fin 3 → ℝ) := fun i ↦ {Pi.single i (1 : ℝ)}
    let adv : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ x ↦ x
    let A : Fin 3 → EuclideanSpace ℝ (Fin 3) := classMeanAttribution W g D adv
    (∀ i j : Fin 3, i ≠ j → featureAttrCorrMatrix A i j = 0) ∧
    cas (featureAttrCorrMatrix A) = 0 := by
  intro W g D adv A
  have hperp : ∀ i j : Fin 3, i ≠ j → ⟪A i, A j⟫_ℝ = 0 := by
    intro i j hij
    rw [euclid3_inner_eq]
    have hcoord : ∀ k l : Fin 3, A k l = if k = l then 1 else 0 := by
      intro k l
      dsimp only [A, D, g, adv, W, id_eq]
      rw [classMeanAttribution_def]
      simp only [Finset.card_singleton, Nat.cast_one, inv_one, one_smul, Finset.sum_singleton,
        attributionVec_apply, Matrix.one_apply]
      fin_cases k <;> fin_cases l <;> simp
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨fun i j hij ↦ ?_, cas_eq_zero_of_orthogonal A hperp⟩
  rw [featureAttrCorrMatrix_apply, cosineSim_def, hperp i j hij, zero_div]

/-- Cross-class attribution sanity benchmark (`K = 3, n = 3`): when classes `0` and `1` place
weight `1` on shared coordinate `2` while class `2` uses exclusive coordinate `0` on uniform input
`fun _ ↦ 1`, `classMeanAttribution` yields `cosineSim (A 0) (A 1) = 1` and `CAS = 2`. -/
theorem cas_shared_classifier_eq_two :
    let W : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 2 then (if j = 0 then 1 else 0) else (if j = 2 then 1 else 0)
    let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := id
    let D : Fin 3 → Finset (Fin 3 → ℝ) := fun _ ↦ {fun _ ↦ (1 : ℝ)}
    let adv : Fin 3 → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun _ x ↦ x
    let A : Fin 3 → EuclideanSpace ℝ (Fin 3) := classMeanAttribution W g D adv
    featureAttrCorrMatrix A 0 1 = 1 ∧
    featureAttrCorrMatrix A 0 2 = 0 ∧
    cas (featureAttrCorrMatrix A) = 2 := by
  intro W g D adv A
  have hA0 : ∀ l : Fin 3, A 0 l = if l = 2 then 1 else 0 := by
    intro l
    dsimp only [A, D, g, adv, W]
    rw [classMeanAttribution_def]
    simp [attributionVec_apply]
  have hA1 : ∀ l : Fin 3, A 1 l = if l = 2 then 1 else 0 := by
    intro l
    dsimp only [A, D, g, adv, W]
    rw [classMeanAttribution_def]
    simp [attributionVec_apply]
  have hA2 : ∀ l : Fin 3, A 2 l = if l = 0 then 1 else 0 := by
    intro l
    dsimp only [A, D, g, adv, W]
    rw [classMeanAttribution_def]
    simp [attributionVec_apply]
  have h00 : ⟪A 0, A 0⟫_ℝ = 1 := by rw [euclid3_inner_eq, hA0 0, hA0 1, hA0 2]; norm_num
  have h11 : ⟪A 1, A 1⟫_ℝ = 1 := by rw [euclid3_inner_eq, hA1 0, hA1 1, hA1 2]; norm_num
  have h22 : ⟪A 2, A 2⟫_ℝ = 1 := by rw [euclid3_inner_eq, hA2 0, hA2 1, hA2 2]; norm_num
  have hn0 : ‖A 0‖ = 1 := norm_eq_one_of_inner_self_eq_one h00
  have hn1 : ‖A 1‖ = 1 := norm_eq_one_of_inner_self_eq_one h11
  have hn2 : ‖A 2‖ = 1 := norm_eq_one_of_inner_self_eq_one h22
  have hc01 : featureAttrCorrMatrix A 0 1 = 1 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, euclid3_inner_eq, hA0 0, hA0 1, hA0 2,
      hA1 0, hA1 1, hA1 2, hn0, hn1]
    norm_num
  have hc02 : featureAttrCorrMatrix A 0 2 = 0 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, euclid3_inner_eq, hA0 0, hA0 1, hA0 2,
      hA2 0, hA2 1, hA2 2, hn0, hn2]
    norm_num
  have hc12 : featureAttrCorrMatrix A 1 2 = 0 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, euclid3_inner_eq, hA1 0, hA1 1, hA1 2,
      hA2 0, hA2 1, hA2 2, hn1, hn2]
    norm_num
  have hc10 : featureAttrCorrMatrix A 1 0 = 1 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_comm, ← featureAttrCorrMatrix_apply, hc01]
  have hc20 : featureAttrCorrMatrix A 2 0 = 0 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_comm, ← featureAttrCorrMatrix_apply, hc02]
  have hc21 : featureAttrCorrMatrix A 2 1 = 0 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_comm, ← featureAttrCorrMatrix_apply, hc12]
  refine ⟨hc01, hc02, ?_⟩
  rw [cas_def, Fin.sum_univ_three]
  simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
  have hd0 : featureAttrCorrMatrix A 0 0 = 1 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, h00, hn0]; norm_num
  have hd1 : featureAttrCorrMatrix A 1 1 = 1 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, h11, hn1]; norm_num
  have hd2 : featureAttrCorrMatrix A 2 2 = 1 := by
    rw [featureAttrCorrMatrix_apply, cosineSim_def, h22, hn2]; norm_num
  rw [hc01, hc02, hc10, hc12, hc20, hc21, hd0, hd1, hd2]
  norm_num

/-- Instance-wise metric cancellation benchmark (`K = 3, n = 2`): on opposite-sign sample pairs in
classes `0` and `1` and an orthogonal cluster in class `2`, all-pairs averaging cancels to `0`
(`cas (allPairsCorrMatrix D attr) = 0`), whereas `instanceWiseCorrMatrix D attr 0 1 = 1` and
`iCas D attr = 2`. -/
theorem iCas_vs_allPairs_cancellation :
    let fPos : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 0
    let fNeg : Fin 2 → ℝ := fun j ↦ if j = 0 then -1 else 0
    let fTwo : Fin 2 → ℝ := fun j ↦ if j = 1 then 1 else 0
    let D : Fin 3 → Finset (Fin 2 → ℝ) := fun i ↦ if i = 2 then {fTwo} else {fPos, fNeg}
    let attr : Fin 3 → (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := fun _ x ↦ WithLp.toLp 2 x
    allPairsCorrMatrix D attr 0 1 = 0 ∧
    instanceWiseCorrMatrix D attr 0 1 = 1 ∧
    cas (allPairsCorrMatrix D attr) = 0 ∧
    iCas D attr = 2 := by
  intro fPos fNeg fTwo D attr
  let ePos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fPos
  let eNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fNeg
  let eTwo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fTwo
  have hnePN : fPos ≠ fNeg := fun h ↦ by
    have h0 := congrFun h 0
    simp only [fPos, fNeg, ↓reduceIte] at h0
    norm_num at h0
  have hne01 : ({fPos, fNeg} : Finset (Fin 2 → ℝ)).card = 2 := Finset.card_pair hnePN
  have hD0_ne : (D 0).Nonempty := ⟨fPos, by simp [D]⟩
  have hD1_ne : (D 1).Nonempty := ⟨fPos, by simp [D]⟩
  have hD2_ne : (D 2).Nonempty := ⟨fTwo, by simp [D]⟩
  have hnPos : ‖ePos‖ = 1 := norm_eq_one_of_inner_self_eq_one (by
    rw [euclid2_inner_eq]; simp [ePos, fPos])
  have hnNeg : ‖eNeg‖ = 1 := norm_eq_one_of_inner_self_eq_one (by
    rw [euclid2_inner_eq]; simp [eNeg, fNeg])
  have hnTwo : ‖eTwo‖ = 1 := norm_eq_one_of_inner_self_eq_one (by
    rw [euclid2_inner_eq]; simp [eTwo, fTwo])
  have hcsPP : cosineSim ePos ePos = 1 := by
    rw [cosineSim_def, euclid2_inner_eq, hnPos]; simp [ePos, fPos]
  have hcsNN : cosineSim eNeg eNeg = 1 := by
    rw [cosineSim_def, euclid2_inner_eq, hnNeg]; simp [eNeg, fNeg]
  have hcsPN : cosineSim ePos eNeg = -1 := by
    rw [cosineSim_def, euclid2_inner_eq, hnPos, hnNeg]; simp [ePos, eNeg, fPos, fNeg]
  have hcsNP : cosineSim eNeg ePos = -1 := by rw [cosineSim_comm, hcsPN]
  have hcsPT : cosineSim ePos eTwo = 0 := by
    rw [cosineSim_def, euclid2_inner_eq, hnPos, hnTwo]; simp [ePos, eTwo, fPos, fTwo]
  have hcsNT : cosineSim eNeg eTwo = 0 := by
    rw [cosineSim_def, euclid2_inner_eq, hnNeg, hnTwo]; simp [eNeg, eTwo, fNeg, fTwo]
  have hcsTP : cosineSim eTwo ePos = 0 := by rw [cosineSim_comm, hcsPT]
  have hcsTN : cosineSim eTwo eNeg = 0 := by rw [cosineSim_comm, hcsNT]
  have hap01 : allPairsCorrMatrix D attr 0 1 = 0 := by
    rw [allPairsCorrMatrix_apply]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN]
    change (2 : ℝ)⁻¹ * 2⁻¹ * ((cosineSim ePos ePos + cosineSim ePos eNeg) +
      (cosineSim eNeg ePos + cosineSim eNeg eNeg)) = 0
    rw [hcsPP, hcsPN, hcsNP, hcsNN]; norm_num
  have hap10 : allPairsCorrMatrix D attr 1 0 = 0 := by
    rw [allPairsCorrMatrix_apply]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN]
    change (2 : ℝ)⁻¹ * 2⁻¹ * ((cosineSim ePos ePos + cosineSim ePos eNeg) +
      (cosineSim eNeg ePos + cosineSim eNeg eNeg)) = 0
    rw [hcsPP, hcsPN, hcsNP, hcsNN]; norm_num
  have hap_to_2 : ∀ i ∈ ({0, 1} : Finset (Fin 3)), allPairsCorrMatrix D attr i 2 = 0 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · rw [allPairsCorrMatrix_apply]
      simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Finset.card_singleton,
        Nat.cast_ofNat, Nat.cast_one, inv_one, mul_one, Finset.sum_pair hnePN,
        Finset.sum_singleton]
      change (2 : ℝ)⁻¹ * (cosineSim ePos eTwo + cosineSim eNeg eTwo) = 0
      rw [hcsPT, hcsNT]; norm_num
    · rw [Finset.mem_singleton.mp hi', allPairsCorrMatrix_apply]
      simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Finset.card_singleton,
        Nat.cast_ofNat, Nat.cast_one, inv_one, mul_one, Finset.sum_pair hnePN,
        Finset.sum_singleton]
      change (2 : ℝ)⁻¹ * (cosineSim ePos eTwo + cosineSim eNeg eTwo) = 0
      rw [hcsPT, hcsNT]; norm_num
  have hap20 : allPairsCorrMatrix D attr 2 0 = 0 := by
    rw [allPairsCorrMatrix_apply]
    simp only [D, Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.card_singleton, Nat.cast_one,
      inv_one, hne01, Nat.cast_ofNat, one_mul, Finset.sum_singleton, Finset.sum_pair hnePN]
    change (2 : ℝ)⁻¹ * (cosineSim eTwo ePos + cosineSim eTwo eNeg) = 0
    rw [hcsTP, hcsTN]; norm_num
  have hap21 : allPairsCorrMatrix D attr 2 1 = 0 := by
    rw [allPairsCorrMatrix_apply]
    simp only [D, Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.card_singleton, Nat.cast_one,
      inv_one, hne01, Nat.cast_ofNat, one_mul, Finset.sum_singleton, Finset.sum_pair hnePN]
    change (2 : ℝ)⁻¹ * (cosineSim eTwo ePos + cosineSim eTwo eNeg) = 0
    rw [hcsTP, hcsTN]; norm_num
  have hiw01 : instanceWiseCorrMatrix D attr 0 1 = 1 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 0 hD1_ne]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN, sup'_pair_real]
    change (2 : ℝ)⁻¹ * (max (cosineSim ePos ePos) (cosineSim ePos eNeg) +
        max (cosineSim eNeg ePos) (cosineSim eNeg eNeg)) = 1
    rw [hcsPP, hcsPN, hcsNP, hcsNN]; norm_num
  have hiw10 : instanceWiseCorrMatrix D attr 1 0 = 1 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 1 hD0_ne]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN, sup'_pair_real]
    change (2 : ℝ)⁻¹ * (max (cosineSim ePos ePos) (cosineSim ePos eNeg) +
        max (cosineSim eNeg ePos) (cosineSim eNeg eNeg)) = 1
    rw [hcsPP, hcsPN, hcsNP, hcsNN]; norm_num
  have hiw02 : instanceWiseCorrMatrix D attr 0 2 = 0 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 0 hD2_ne]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN, Finset.sup'_singleton]
    change (2 : ℝ)⁻¹ * (cosineSim ePos eTwo + cosineSim eNeg eTwo) = 0
    rw [hcsPT, hcsNT]; norm_num
  have hiw12 : instanceWiseCorrMatrix D attr 1 2 = 0 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 1 hD2_ne]
    simp only [D, Fin.isValue, Fin.reduceEq, ↓reduceIte, hne01, Nat.cast_ofNat,
      Finset.sum_pair hnePN, Finset.sup'_singleton]
    change (2 : ℝ)⁻¹ * (cosineSim ePos eTwo + cosineSim eNeg eTwo) = 0
    rw [hcsPT, hcsNT]; norm_num
  have hiw20 : instanceWiseCorrMatrix D attr 2 0 = 0 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 2 hD0_ne]
    simp only [D, Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.card_singleton, Nat.cast_one,
      inv_one, one_mul, Finset.sum_singleton, sup'_pair_real]
    change max (cosineSim eTwo ePos) (cosineSim eTwo eNeg) = 0
    rw [hcsTP, hcsTN]; norm_num
  have hiw21 : instanceWiseCorrMatrix D attr 2 1 = 0 := by
    rw [instanceWiseCorrMatrix_apply_nonempty D attr 2 hD1_ne]
    simp only [D, Fin.isValue, ↓reduceIte, Fin.reduceEq, Finset.card_singleton, Nat.cast_one,
      inv_one, one_mul, Finset.sum_singleton, sup'_pair_real]
    change max (cosineSim eTwo ePos) (cosineSim eTwo eNeg) = 0
    rw [hcsTP, hcsTN]; norm_num
  refine ⟨hap01, hiw01, ?_, ?_⟩
  · rw [cas_def, Fin.sum_univ_three]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
    have h02 := hap_to_2 0 (by decide)
    have h12 := hap_to_2 1 (by decide)
    rw [hap01, h02, hap10, h12, hap20, hap21]; norm_num
  · rw [iCas_def, cas_def, Fin.sum_univ_three]
    simp only [Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
    rw [hiw01, hiw02, hiw10, hiw12, hiw20, hiw21]; norm_num

end EmpiricalMetricSanity

/-! ### Joint intended-domain non-vacuity witness -/

section IntendedDomainWitness

private lemma witness_robust_threshold_eq {μ σ lam ε₀ : ℝ} (hσ : 0 < σ)
    (hσ_lt : σ < √π * μ) (hlam : 0 < lam) (hε₀ : ε₀ ∈ Set.Ioo 0 (μ / 2))
    (hpos : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
      IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → 0 < w₂)
    (hzero : ∀ ε ∈ Set.Ioo ε₀ (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
      IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → w₂ = 0) :
    ε₀ = robustThreshold μ σ := by
  have hmem := robustThreshold_mem_Ioo hσ hσ_lt
  have hmin : ∀ {ε : ℝ}, 0 ≤ ε →
      IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
        (robustOptW1 μ lam ε, robustOptW2 μ σ lam ε) :=
    fun hε ↦ (isMinOn_robustRisk_iff μ hσ.le hlam hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let εm := (ε₀ + robustThreshold μ σ) / 2
    have hm_pos : 0 ≤ εm := by dsimp only [εm]; linarith [hε₀.1, hmem.1]
    have hz := hzero εm ⟨by dsimp only [εm]; linarith, by dsimp only [εm]; linarith [hmem.2]⟩
      _ _ (le_max_right _ 0) (le_max_right _ 0) (hmin hm_pos)
    exact (robustOptW2_pos_of_lt hlam (by dsimp only [εm]; linarith)).ne' hz
  · let εm := (robustThreshold μ σ + ε₀) / 2
    have hm_pos : 0 < εm := by dsimp only [εm]; linarith [hmem.1, hε₀.1]
    have hp := hpos εm ⟨hm_pos, by dsimp only [εm]; linarith⟩
      _ _ (le_max_right _ 0) (le_max_right _ 0) (hmin hm_pos.le)
    exact (robustOptW2_eq_zero_of_le hlam (by dsimp only [εm]; linarith)).not_gt hp

private lemma witness_ls_threshold_eq {μ σ lam β ε₁ : ℝ} (hσ : 0 < σ)
    (hlam : 0 < lam) (hβ_lt : β < 1 / 3) (hε₁ : ε₁ ∈ Set.Ioo (robustThreshold μ σ) (μ / 2))
    (hlt_half : lsThreshold μ σ β < μ / 2) (hpos_rob : 0 < robustThreshold μ σ)
    (hpos_ls : 0 < lsThreshold μ σ β)
    (hpos : ∀ ε ∈ Set.Ioo 0 ε₁, ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
      IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → 0 < w₂)
    (hzero : ∀ ε ∈ Set.Ioo ε₁ (μ / 2), ∀ w₁ w₂ : ℝ, 0 ≤ w₁ → 0 ≤ w₂ →
      IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (w₁, w₂) → w₂ = 0) :
    ε₁ = lsThreshold μ σ β := by
  have hβ1 : β < 1 := by linarith
  have hmin : ∀ {ε : ℝ}, 0 ≤ ε →
      IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))
        (lsOptW1 μ β lam ε, lsOptW2 μ σ β lam ε) :=
    fun hε ↦ (isMinOn_lsRisk_iff μ hσ.le hlam hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let εm := (ε₁ + lsThreshold μ σ β) / 2
    have hm_pos : 0 ≤ εm := by dsimp only [εm]; linarith [hpos_rob, hε₁.1, hpos_ls]
    have hz := hzero εm ⟨by dsimp only [εm]; linarith, by dsimp only [εm]; linarith [hlt_half]⟩
      _ _ (le_max_right _ 0) (le_max_right _ 0) (hmin hm_pos)
    exact ((lsOptW2_pos_iff hβ1 hlam).mpr (by dsimp only [εm]; linarith)).ne' hz
  · let εm := (lsThreshold μ σ β + ε₁) / 2
    have hm_pos : 0 < εm := by dsimp only [εm]; linarith [hpos_rob, hε₁.1, hpos_ls]
    have hp := hpos εm ⟨hm_pos, by dsimp only [εm]; linarith⟩
      _ _ (le_max_right _ 0) (le_max_right _ 0) (hmin hm_pos.le)
    exact ((lsOptW2_eq_zero_iff hβ1 hlam).mpr (by dsimp only [εm]; linarith)).not_gt hp

private lemma witness_hd_threshold_eq {K : ℕ} [NeZero K] {μ σ lam εK : ℝ} (hσ : 0 < σ)
    (hσ_lt : σ < √((K : ℝ) * π) * μ) (hlam : 0 < lam) (hεK : εK ∈ Set.Ioo 0 (μ / 2))
    (hpos : ∀ ε ∈ Set.Ioo 0 εK, ∀ w₁ w₂ : Fin K → ℝ, (∀ k, 0 ≤ w₁ k) → (∀ k, 0 ≤ w₂ k) →
      IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
          hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (w₁, w₂) → ∀ k, 0 < w₂ k)
    (hzero : ∀ ε ∈ Set.Ioo εK (μ / 2), ∀ w₁ w₂ : Fin K → ℝ, (∀ k, 0 ≤ w₁ k) → (∀ k, 0 ≤ w₂ k) →
      IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
          hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ))) (w₁, w₂) → ∀ k, w₂ k = 0) :
    εK = hdThreshold K μ σ := by
  have hmem := hdThreshold_mem_Ioo (K := K) hσ hσ_lt
  have hmin : ∀ {ε : ℝ}, 0 ≤ ε → ε < μ / 2 →
      IsMinOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
          hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)))
        (hdOptW1 K μ lam ε, hdOptW2 K μ σ lam ε) :=
    fun hε₀ hε_lt ↦ (isMinOn_hdRobustRisk_iff hσ.le hlam hε₀ hε_lt
      (Set.mem_prod.mpr ⟨fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0),
        fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0)⟩)).mpr rfl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let εm := (εK + hdThreshold K μ σ) / 2
    have hm_pos : 0 < εm := by dsimp only [εm]; linarith [hεK.1, hmem.1]
    have hm_half : εm < μ / 2 := by dsimp only [εm]; linarith [hεK.2, hmem.2]
    have hz := hzero εm ⟨by dsimp only [εm]; linarith, hm_half⟩ _ _
      (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0) (hmin hm_pos.le hm_half) 0
    have hm_lt : εm < hdThreshold K μ σ := by dsimp only [εm]; linarith
    rw [hdThreshold_def] at hm_lt
    have hgt0 : 0 < (μ - 2 * εm - σ / √((K : ℝ) * π)) / lam := div_pos (by linarith) hlam
    exact (lt_max_of_lt_left hgt0).ne' hz
  · let εm := (hdThreshold K μ σ + εK) / 2
    have hm_pos : 0 < εm := by dsimp only [εm]; linarith [hεK.1, hmem.1]
    have hm_half : εm < μ / 2 := by dsimp only [εm]; linarith [hεK.2, hmem.2]
    have hp := hpos εm ⟨hm_pos, by dsimp only [εm]; linarith⟩ _ _
      (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0) (hmin hm_pos.le hm_half) 0
    have hm_ge : hdThreshold K μ σ ≤ εm := by dsimp only [εm]; linarith
    rw [hdThreshold_def] at hm_ge
    have hle0 : (μ - 2 * εm - σ / √((K : ℝ) * π)) / lam ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
    exact (max_eq_right hle0).not_gt hp

/-- Joint non-vacuity witness on intended-domain parameters
`μ = 2, σ = √π, lam = 1, β = 1/6, K = 2`: verifies all standing and sharp hypotheses
simultaneously and concretely instantiates the threshold collapse, accuracy monotonicity,
label-smoothing preservation, and `6K`-dimensional theorems. -/
theorem intendedDomain_nonVacuity_witness :
    let μ : ℝ := 2
    let σ : ℝ := √π
    let lam : ℝ := 1
    let β : ℝ := 1 / 6
    (0 < μ ∧ 0 < σ ∧ σ < √π * μ ∧ 0 < lam ∧ 0 < β ∧ β < 1 / 3 ∧
      β * μ / (1 - β) < σ / √π ∧ σ < √((2 : ℝ) * π) * μ) ∧
    robustThreshold μ σ = 1 / 2 ∧
    lsThreshold μ σ β = 7 / 10 ∧
    (0 < robustOptW2 μ σ lam (1 / 4) ∧
      robustOptW2 μ σ lam (3 / 5) = 0 ∧
      0 < robustOptW1 μ lam (3 / 5)) ∧
    ((classDist μ ⟨σ ^ 2, sq_nonneg σ⟩ 0).real
        {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) (1 / 4),
          logit 1 0 (x + δ) 1 < logit 1 0 (x + δ) 0} <
      (classDist μ ⟨σ ^ 2, sq_nonneg σ⟩ 0).real
        {x : Sample | ∀ δ ∈ Metric.closedBall (0 : Sample) (1 / 4),
          logit 1 (1 / 2) (x + δ) 1 < logit 1 (1 / 2) (x + δ) 0}) ∧
    (0 < lsOptW2 μ σ β lam (3 / 5) ∧
      lsOptW2 μ σ β lam (4 / 5) = 0 ∧
      robustOptW2 μ σ lam (3 / 5) < lsOptW2 μ σ β lam (3 / 5)) ∧
    (hdThreshold 1 μ σ = robustThreshold μ σ ∧
      1 / 4 < hdThreshold 2 μ σ ∧ hdThreshold 2 μ σ < 3 / 4 ∧
      (∀ k : Fin 2, 0 < hdOptW2 2 μ σ lam (1 / 4) k) ∧
      (∀ k : Fin 2, hdOptW2 2 μ σ lam (3 / 4) k = 0) ∧
      (hdClassDist 2 μ ⟨σ ^ 2, sq_nonneg σ⟩ 0).real
          {x : HDSample 2 | ∀ δ ∈ Metric.closedBall (0 : HDSample 2) (1 / 4),
            hdLogit (fun _ ↦ 1) (fun _ ↦ 0) (x + δ) 1 <
              hdLogit (fun _ ↦ 1) (fun _ ↦ 0) (x + δ) 0} <
        (hdClassDist 2 μ ⟨σ ^ 2, sq_nonneg σ⟩ 0).real
          {x : HDSample 2 | ∀ δ ∈ Metric.closedBall (0 : HDSample 2) (1 / 4),
            hdLogit (fun _ ↦ 1) (fun _ ↦ 1 / 2) (x + δ) 1 <
              hdLogit (fun _ ↦ 1) (fun _ ↦ 1 / 2) (x + δ) 0}) := by
  intro μ σ lam β
  have hpi : 0 < √π := Real.sqrt_pos.mpr pi_pos
  have hpi_ne : √π ≠ 0 := hpi.ne'
  have hdiv : σ / √π = 1 := div_self hpi_ne
  have hσ_lt : σ < √π * μ := by change √π < √π * 2; linarith
  have hsharp : β * μ / (1 - β) < σ / √π := by rw [hdiv]; norm_num [β, μ]
  have h2pi_gt1 : 1 < √2 := by
    have hsq : (1 : ℝ) ^ 2 < (√2) ^ 2 := by rw [Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) hsq
  have hσ_hd_lt : σ < √((2 : ℝ) * π) * μ := by
    have h1 : √π < √((2 : ℝ) * π) := by
      rw [Real.sqrt_mul zero_le_two]
      exact lt_mul_of_one_lt_left hpi h2pi_gt1
    have h2 : √((2 : ℝ) * π) < √((2 : ℝ) * π) * 2 := by
      have hp : 0 < √((2 : ℝ) * π) := Real.sqrt_pos.mpr (by positivity)
      linarith
    exact h1.trans h2
  have hrob_th : robustThreshold μ σ = 1 / 2 := by rw [robustThreshold_def, hdiv]; norm_num [μ]
  have hls_th : lsThreshold μ σ β = 7 / 10 := by rw [lsThreshold_def, hdiv]; norm_num [μ, β]
  have hmin_rob : ∀ {ε : ℝ}, 0 ≤ ε →
      IsMinOn (fun p : ℝ × ℝ ↦ robustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (robustOptW1 μ lam ε, robustOptW2 μ σ lam ε) :=
    fun hε ↦ (isMinOn_robustRisk_iff μ hpi.le one_pos hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  have hmin_ls : ∀ {ε : ℝ}, 0 ≤ ε →
      IsMinOn (fun p : ℝ × ℝ ↦ lsRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam β ε p.1 p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) (lsOptW1 μ β lam ε, lsOptW2 μ σ β lam ε) :=
    fun hε ↦ (isMinOn_lsRisk_iff μ hpi.le one_pos hε
      (Set.mk_mem_prod (Set.mem_Ici.mpr (le_max_right _ 0))
        (Set.mem_Ici.mpr (le_max_right _ 0)))).mpr rfl
  obtain ⟨ε₀, hε₀, htr_pos, htr_zero, htr_w1⟩ :=
    train_robust_threshold (μ := μ) (σ := σ) (lam := lam) hpi hσ_lt one_pos
  have hε₀_eq : ε₀ = 1 / 2 :=
    (witness_robust_threshold_eq hpi hσ_lt one_pos hε₀ htr_pos htr_zero).trans hrob_th
  have hacc := robust_acc_strictMonoOn (μ := μ) (σ := σ) (w₁ := 1) (ε := 1 / 4)
    hpi one_pos (by norm_num) (by norm_num [μ]) (y := 0) (y' := 1) (by decide)
  have hacc_lt := hacc (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  obtain ⟨ε₁, hε₁, hls_pos, hls_zero⟩ := ls_threshold_theorem (μ := μ) (σ := σ) (lam := lam)
    (β := β) (by norm_num [μ]) hpi hσ_lt one_pos (by norm_num [β]) (by norm_num [β]) hsharp
  have hε₁_eq : ε₁ = 7 / 10 :=
    (witness_ls_threshold_eq hpi one_pos (by norm_num [β]) hε₁ (by rw [hls_th]; norm_num [μ])
      (by rw [hrob_th]; norm_num) (by rw [hls_th]; norm_num) hls_pos hls_zero).trans hls_th
  have hcor := ls_preserves_cross_class_weight_isMinOn (μ := μ) (σ := σ) (lam := lam) (β := β)
    (ε := 3 / 5) hpi one_pos (by norm_num [β]) (by norm_num [β]) (by norm_num)
    (by rw [hls_th]; norm_num [μ])
    (le_max_right _ 0) (le_max_right _ 0) (le_max_right _ 0) (le_max_right _ 0)
    (hmin_rob (by norm_num)) (hmin_ls (by norm_num))
  have hhd_th1 : hdThreshold 1 μ σ = robustThreshold μ σ := by
    rw [hdThreshold_def, robustThreshold_def]; simp
  have hsqrt2_gt_half : 1 / 2 < 1 / √2 := by
    have hlt2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]; norm_num
    rw [one_div_lt_one_div (by norm_num) (Real.sqrt_pos.mpr zero_lt_two)]
    exact hlt2
  have hsqrt2_lt1 : 1 / √2 < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr zero_lt_two)]
    exact h2pi_gt1
  have hK2_ratio : σ / √(((2 : ℕ) : ℝ) * π) = 1 / √2 := by
    rw [Nat.cast_ofNat, Real.sqrt_mul zero_le_two]
    dsimp only [σ]
    field_simp [hpi_ne]
  have hhd_low : 1 / 4 < hdThreshold 2 μ σ := by rw [hdThreshold_def, hK2_ratio]; linarith
  have hhd_high : hdThreshold 2 μ σ < 3 / 4 := by rw [hdThreshold_def, hK2_ratio]; linarith
  have hmin_hd : ∀ {ε : ℝ}, 0 ≤ ε → ε < μ / 2 →
      IsMinOn (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
          hdRobustRisk μ ⟨σ ^ 2, sq_nonneg σ⟩ lam ε p.1 p.2)
        (Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)) ×ˢ
          Set.pi Set.univ (fun _ ↦ Set.Ici (0 : ℝ)))
        (hdOptW1 2 μ lam ε, hdOptW2 2 μ σ lam ε) :=
    fun hε₀ hε_lt ↦ (isMinOn_hdRobustRisk_iff hpi.le one_pos hε₀ hε_lt
      (Set.mem_prod.mpr ⟨fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0),
        fun _ _ ↦ Set.mem_Ici.mpr (le_max_right _ 0)⟩)).mpr rfl
  obtain ⟨εK, hεK, hhd_pos, hhd_zero, _⟩ :=
    hd_train_robust_threshold (K := 2) (μ := μ) (σ := σ) (lam := lam) hpi hσ_hd_lt one_pos
  have hεK_eq : εK = hdThreshold 2 μ σ :=
    witness_hd_threshold_eq hpi hσ_hd_lt one_pos hεK hhd_pos hhd_zero
  have hhd_acc := hd_robust_acc_uniform_strictMonoOn (K := 2) (μ := μ) (σ := σ) (c₁ := 1)
    (ε := 1 / 4) hpi one_pos (by norm_num) (by norm_num [μ]) (y := 0) (y' := 1) (by decide)
  have hhd_acc_lt := hhd_acc (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
  refine ⟨⟨by norm_num [μ], hpi, hσ_lt, one_pos, by norm_num [β], by norm_num [β], hsharp,
      hσ_hd_lt⟩,
    hrob_th, hls_th, ⟨?_, ?_, ?_⟩, hacc_lt, ⟨?_, ?_, hcor⟩,
    ⟨hhd_th1, hhd_low, hhd_high, ?_, ?_, hhd_acc_lt⟩⟩
  · exact htr_pos (1 / 4) ⟨by norm_num, by rw [hε₀_eq]; norm_num⟩ _ _ (le_max_right _ 0)
      (le_max_right _ 0) (hmin_rob (by norm_num))
  · exact htr_zero (3 / 5) ⟨by rw [hε₀_eq]; norm_num, by norm_num [μ]⟩ _ _ (le_max_right _ 0)
      (le_max_right _ 0) (hmin_rob (by norm_num))
  · exact htr_w1 (3 / 5) ⟨by norm_num, by norm_num [μ]⟩ _ _ (le_max_right _ 0)
      (le_max_right _ 0) (hmin_rob (by norm_num))
  · exact hls_pos (3 / 5) ⟨by norm_num, by rw [hε₁_eq]; norm_num⟩ _ _ (le_max_right _ 0)
      (le_max_right _ 0) (hmin_ls (by norm_num))
  · exact hls_zero (4 / 5) ⟨by rw [hε₁_eq]; norm_num, by norm_num [μ]⟩ _ _ (le_max_right _ 0)
      (le_max_right _ 0) (hmin_ls (by norm_num))
  · exact hhd_pos (1 / 4) ⟨by norm_num, by rw [hεK_eq]; exact hhd_low⟩ _ _
      (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0) (hmin_hd (by norm_num) (by norm_num))
  · exact hhd_zero (3 / 4) ⟨by rw [hεK_eq]; exact hhd_high, by norm_num [μ]⟩ _ _
      (fun _ ↦ le_max_right _ 0) (fun _ ↦ le_max_right _ 0) (hmin_hd (by norm_num) (by norm_num))

end IntendedDomainWitness

end Papers.arxiv_2506_05032
