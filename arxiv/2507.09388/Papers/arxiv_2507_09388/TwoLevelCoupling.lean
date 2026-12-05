module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Tony Cai, Abhinav Chakraborty, Yichen
   Wang, "Optimal Differentially Private Ranking from Pairwise Comparisons", arXiv:2507.09388,
   https://arxiv.org/abs/2507.09388v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_09388.DPFanoPacking
public import Papers.arxiv_2507_09388.LinkModel

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Two-Level Pairwise Probability Matrices and Model Couplings

Formalizes `twoLevelMatrix`, `twoLevelParam`, `exists_twoLevelParam_of_continuous`,
and edge-DP / individual-DP couplings and chi-square KL bounds for `arXiv:2507.09388`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 4: Two-level pairwise probability matrices and parametric realization -/

/-- Two-level pairwise probability matrix with top set `S` and gap `η`. -/
noncomputable def twoLevelMatrix {n : ℕ} (S : Finset (Fin n)) (η : ℝ) (i j : Fin n) : ℝ :=
  if i ∈ S ∧ j ∉ S then 1 / 2 + η else if i ∉ S ∧ j ∈ S then 1 / 2 - η else 1 / 2

lemma twoLevelMatrix_def {n : ℕ} (S : Finset (Fin n)) (η : ℝ) (i j : Fin n) :
    twoLevelMatrix S η i j =
      if i ∈ S ∧ j ∉ S then 1 / 2 + η else if i ∉ S ∧ j ∈ S then 1 / 2 - η else 1 / 2 := by rfl

/-- `twoLevelMatrix S η` is a valid pairwise probability matrix when `0 ≤ η ≤ 1 / 2`. -/
theorem isPairwiseProbMatrix_twoLevelMatrix {n : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) : IsPairwiseProbMatrix (twoLevelMatrix S η) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_⟩ <;>
    simp only [twoLevelMatrix_def] <;> split_ifs <;> first | linarith | tauto

private lemma card_filter_notMem {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter fun j : Fin n ↦ j ∉ S).card = n - S.card := by
  rw [show Finset.univ.filter (fun j : Fin n ↦ j ∉ S) = Sᶜ by ext j; simp,
    Finset.card_compl, Fintype.card_fin]

/-- Exact average winning probability of `twoLevelMatrix S η`. -/
lemma avgWinProb_twoLevelMatrix {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) (η : ℝ) (i : Fin n) :
    avgWinProb (twoLevelMatrix S η) i =
      if i ∈ S then 1 / 2 + ((n - S.card : ℝ) / n) * η else 1 / 2 - ((S.card : ℝ) / n) * η := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgWinProb_def]; by_cases hi : i ∈ S <;> simp only [hi, ↓reduceIte]
  · rw [Finset.sum_congr rfl fun j _ ↦ show twoLevelMatrix S η i j =
        (1 / 2 : ℝ) + if j ∉ S then η else 0 by by_cases hj : j ∈ S <;>
          simp [twoLevelMatrix_def, hi, hj],
      Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      card_filter_notMem, Nat.cast_sub (by simpa using Finset.card_le_univ S)]; field_simp [hn'.ne']
  · rw [Finset.sum_congr rfl fun j _ ↦ show twoLevelMatrix S η i j =
        (1 / 2 : ℝ) - if j ∈ S then η else 0 by by_cases hj : j ∈ S <;>
          simp [twoLevelMatrix_def, hi, hj],
      Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter]; field_simp [hn'.ne']

/-- For `0 < η`, `topKSet` and `gapAt` of `twoLevelMatrix S η` equal `S` and `η` exactly. -/
theorem topKSet_and_gapAt_twoLevelMatrix {n k m : ℕ} (hk : m < k) (hkn : k + m < n)
    {S : Finset (Fin n)} (hS : S.card = k) {η : ℝ} (hη : 0 < η) :
    topKSet (avgWinProb (twoLevelMatrix S η)) k = S ∧
      gapAt (avgWinProb (twoLevelMatrix S η)) k m hk hkn = η := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set v : Fin n → ℝ := avgWinProb (twoLevelMatrix S η)
  have hstrict : ∀ i ∈ S, ∀ j ∉ S, v j < v i := fun i hi j hj ↦ by
    simp only [v, avgWinProb_twoLevelMatrix hn S η, hi, hj, ↓reduceIte]
    have : (1 / 2 + ((n - S.card : ℝ) / n) * η) - (1 / 2 - ((S.card : ℝ) / n) * η) = η := by
      field_simp [hn'.ne']; ring
    linarith
  have htop : topKSet v k = S := eq_of_isTopKSet_of_strict
    ((isTopKSet_iff v k S).mpr ⟨hS, fun i hi j hj ↦ (hstrict i hi j hj).le⟩)
    (isTopKSet_topKSet v (by omega)) hstrict
  refine ⟨htop, ?_⟩
  rw [gapAt_def, orderStat_def, orderStat_def]
  have h1 : Tuple.sortDesc v ⟨k - 1 - m, by omega⟩ ∈ S := (Finset.ext_iff.mp htop _).mp <|
    (mem_topKSet_iff v k _).mpr (by rw [Equiv.symm_apply_apply]; dsimp; omega)
  have h2 : Tuple.sortDesc v ⟨k + m, hkn⟩ ∉ S := mt (Finset.ext_iff.mp htop _).mpr <|
    mt (mem_topKSet_iff v k _).mp (by rw [Equiv.symm_apply_apply]; dsimp; omega)
  simp only [v, avgWinProb_twoLevelMatrix hn S η, h1, h2, ↓reduceIte]; field_simp [hn'.ne']; ring

/-- Centered two-level parameter vector $\theta_S \in \Theta_0$ realizing `twoLevelMatrix S η`. -/
noncomputable def twoLevelParam {n : ℕ} (S : Finset (Fin n)) (a : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    if i ∈ S then (1 - (S.card : ℝ) / (n : ℝ)) * a else -((S.card : ℝ) / (n : ℝ)) * a

@[simp] lemma twoLevelParam_apply {n : ℕ} (S : Finset (Fin n)) (a : ℝ) (i : Fin n) :
    twoLevelParam S a i =
      if i ∈ S then (1 - (S.card : ℝ) / (n : ℝ)) * a else -((S.card : ℝ) / (n : ℝ)) * a := by
  simp [twoLevelParam]

lemma twoLevelParam_mem_paramBall {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : twoLevelParam S a ∈ ParamBall n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfrac0 : 0 ≤ (S.card : ℝ) / n := div_nonneg (Nat.cast_nonneg _) hn'.le
  have hfrac1 : (S.card : ℝ) / n ≤ 1 :=
    (div_le_one hn').mpr (by exact_mod_cast (by simpa using Finset.card_le_univ S : S.card ≤ n))
  rw [mem_paramBall_iff]; refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [twoLevelParam, WithLp.ofLp_toLp]; split_ifs
    · rw [abs_of_nonneg (mul_nonneg (by linarith) ha0)]; nlinarith
    · rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hfrac0 ha0)]; nlinarith
  · simp only [twoLevelParam, WithLp.ofLp_toLp]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_mem_eq_inter, Finset.univ_inter, card_filter_notMem,
      Nat.cast_sub (by simpa using Finset.card_le_univ S)]; field_simp [hn'.ne']; ring

lemma parametricProbMatrix_twoLevelParam {n : ℕ} {F : ℝ → ℝ} (hF_symm : ∀ x, F x = 1 - F (-x))
    (S : Finset (Fin n)) {a η : ℝ} (hFa : F a = 1 / 2 + η) :
    parametricProbMatrix F (twoLevelParam S a) = twoLevelMatrix S η := by
  have hF0 : F 0 = 1 / 2 := by have h := hF_symm 0; simp only [neg_zero] at h; linarith
  have hFneg : F (-a) = 1 / 2 - η := by linarith [hF_symm a]
  ext i j; simp only [parametricProbMatrix_def, twoLevelParam, WithLp.ofLp_toLp, twoLevelMatrix_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, and_self, and_false,
    false_and, not_true_eq_false, not_false_eq_true, ↓reduceIte]
  · rw [sub_self, hF0]
  · rw [show (1 - (S.card : ℝ) / n) * a - -((S.card : ℝ) / n) * a = a by ring, hFa]
  · rw [show -((S.card : ℝ) / n) * a - (1 - (S.card : ℝ) / n) * a = -a by ring, hFneg]
  · rw [sub_self, hF0]

/-- Existence of `a ∈ [0, 1]` solving `F a = 1 / 2 + η` for any continuous symmetric link `F`. -/
lemma exists_twoLevelParam_of_continuous {F : ℝ → ℝ} (hF_symm : ∀ x, F x = 1 - F (-x))
    (hF_cont : Continuous F) {η : ℝ} (hη0 : 0 ≤ η) (hηF : η ≤ F 1 - 1 / 2) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ F a = 1 / 2 + η := by
  have hF0 : F 0 = 1 / 2 := by have h := hF_symm 0; simp only [neg_zero] at h; linarith
  obtain ⟨a, ⟨ha0, ha1⟩, hFa⟩ := intermediate_value_Icc zero_le_one hF_cont.continuousOn
    (show (1 / 2 + η : ℝ) ∈ Set.Icc (F 0) (F 1) from ⟨by linarith, by linarith⟩)
  exact ⟨a, ha0, ha1, hFa⟩

lemma sum_pair_twoLevelMatrix_bounds {n : ℕ} (S₁ S₂ : Finset (Fin n)) {η : ℝ} (hη : 0 ≤ η) :
    (∑ e : Pair n, |twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd|) ≤
      2 * (setHammingDist S₁ S₂ : ℝ) * (n : ℝ) * η ∧
    (∑ e : Pair n, (twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd) ^ 2) ≤
      4 * (setHammingDist S₁ S₂ : ℝ) * (n : ℝ) * η ^ 2 := by
  let T : Finset (Fin n) := symmDiff S₁ S₂
  have hdiff_le : ∀ i j : Fin n, |twoLevelMatrix S₁ η i j - twoLevelMatrix S₂ η i j| ≤
      if i ∈ T ∨ j ∈ T then 2 * η else 0 := fun i j ↦ by
    by_cases hT : i ∈ T ∨ j ∈ T
    · simp only [hT, ↓reduceIte, twoLevelMatrix_def]; split_ifs <;> rw [abs_le] <;>
        constructor <;> linarith
    · have hm : ∀ x, x ∉ T → (x ∈ S₁ ↔ x ∈ S₂) := fun x hx ↦ by
        simp only [T, Finset.mem_symmDiff, not_or, not_and_or, not_not] at hx; tauto
      push Not at hT; simp [show ¬(i ∈ T ∨ j ∈ T) by tauto, twoLevelMatrix_def,
        hm i hT.1, hm j hT.2]
  let hit : Finset (Pair n) := Finset.univ.filter fun e ↦ e.fst ∈ T ∨ e.snd ∈ T
  have hcount : hit.card ≤ T.card * n := (Finset.card_le_card_of_injOn (t := T ×ˢ Finset.univ)
    (fun e : Pair n ↦ if e.fst ∈ T then (e.fst, e.snd) else (e.snd, e.fst))
    (fun e he ↦ by
      have hor := (Finset.mem_filter.mp he).2; dsimp only; split_ifs with h1
      · exact Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩
      · exact Finset.mem_product.mpr ⟨hor.resolve_left h1, Finset.mem_univ _⟩)
    (fun e₁ _ e₂ _ heq ↦ by
      have h1 := e₁.2; have h2 := e₂.2; dsimp only at heq
      simp only [Pair.fst_def, Pair.snd_def] at heq; split_ifs at heq with ha hb
      · exact Subtype.ext heq
      · rcases Prod.mk.inj heq with ⟨ha1, hb1⟩; exact absurd (hb1 ▸ ha1 ▸ h1) (not_lt.mpr h2.le)
      · rcases Prod.mk.inj heq with ⟨ha1, hb1⟩; exact absurd (hb1 ▸ ha1 ▸ h2) (not_lt.mpr h1.le)
      · rcases Prod.mk.inj heq with ⟨ha1, hb1⟩; exact Subtype.ext (Prod.ext hb1 ha1))).trans_eq
    (by simp)
  have hL1 : ∑ e : Pair n, |twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd| ≤
      2 * (setHammingDist S₁ S₂ : ℝ) * (n : ℝ) * η :=
    (Finset.sum_le_sum fun e _ ↦ hdiff_le e.fst e.snd).trans <|
      (by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul] : _ = (hit.card : ℝ) * (2 * η)).trans_le <|
      (mul_le_mul_of_nonneg_right (show (hit.card : ℝ) ≤ (setHammingDist S₁ S₂ : ℝ) * n by
        rw [setHammingDist_def]; exact_mod_cast hcount) (by positivity)).trans_eq (by ring)
  refine ⟨hL1, (Finset.sum_le_sum fun e _ ↦ by
    have hd : |twoLevelMatrix S₁ η e.fst e.snd - twoLevelMatrix S₂ η e.fst e.snd| ≤ 2 * η :=
      (hdiff_le e.fst e.snd).trans (by split_ifs <;> linarith)
    rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans <|
    (Finset.mul_sum ..).symm.trans_le <|
      (mul_le_mul_of_nonneg_left hL1 (by positivity)).trans_eq (by ring)⟩

/-! ### Section 5: Edge-DP and Individual-DP couplings and KL bounds -/

private noncomputable def edgePairCoupling (p r₁ r₂ : ℝ) : Measure (EdgeObs × EdgeObs) :=
  ENNReal.ofReal (1 - p) • Measure.dirac (.unobserved, .unobserved) +
  ENNReal.ofReal (p * min r₁ r₂) • Measure.dirac (.firstWins, .firstWins) +
  ENNReal.ofReal (p * min (1 - r₁) (1 - r₂)) • Measure.dirac (.secondWins, .secondWins) +
  ENNReal.ofReal (p * max (r₁ - r₂) 0) • Measure.dirac (.firstWins, .secondWins) +
  ENNReal.ofReal (p * max (r₂ - r₁) 0) • Measure.dirac (.secondWins, .firstWins)

private lemma edgePairCoupling_props {p r₁ r₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) :
    IsProbabilityMeasure (edgePairCoupling p r₁ r₂) ∧
    (edgePairCoupling p r₁ r₂).map Prod.fst = edgePairLaw p r₁ ∧
    (edgePairCoupling p r₁ r₂).map Prod.snd = edgePairLaw p r₂ ∧
    (∀ a b : EdgeObs, ¬(a = .unobserved ↔ b = .unobserved) →
      edgePairCoupling p r₁ r₂ {(a, b)} = 0) ∧
    (edgePairCoupling p r₁ r₂).real {w : EdgeObs × EdgeObs | w.1 ≠ w.2} = p * |r₁ - r₂| := by
  have halg : (1 - p) + p * min r₁ r₂ + p * min (1 - r₁) (1 - r₂) +
        p * max (r₁ - r₂) 0 + p * max (r₂ - r₁) 0 = 1 ∧
      p * min r₁ r₂ + p * max (r₁ - r₂) 0 = p * r₁ ∧
      p * min (1 - r₁) (1 - r₂) + p * max (r₂ - r₁) 0 = p * (1 - r₁) ∧
      p * min r₁ r₂ + p * max (r₂ - r₁) 0 = p * r₂ ∧
      p * min (1 - r₁) (1 - r₂) + p * max (r₁ - r₂) 0 = p * (1 - r₂) ∧
      p * max (r₁ - r₂) 0 + p * max (r₂ - r₁) 0 = p * |r₁ - r₂| := by
    rcases le_total r₁ r₂ with h | h
    · rw [min_eq_left h, min_eq_right (by linarith), max_eq_right (by linarith),
        max_eq_left (by linarith), abs_of_nonpos (by linarith)]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    · rw [min_eq_right h, min_eq_left (by linarith), max_eq_left (by linarith),
        max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  have hdir1 (a b x : EdgeObs) :
      Measure.dirac (a, b) (Prod.fst ⁻¹' {x}) = if a = x then 1 else 0 := by
    by_cases h : a = x
    · rw [Measure.dirac_apply_of_mem (by simpa using h)]; simp [h]
    · rw [Measure.dirac_apply' _
          (MeasurableSet.preimage (measurableSet_singleton _) measurable_fst),
        Set.indicator_of_notMem (by simpa using h)]; simp [h]
  have hdir2 (a b x : EdgeObs) :
      Measure.dirac (a, b) (Prod.snd ⁻¹' {x}) = if b = x then 1 else 0 := by
    by_cases h : b = x
    · rw [Measure.dirac_apply_of_mem (by simpa using h)]; simp [h]
    · rw [Measure.dirac_apply' _
          (MeasurableSet.preimage (measurableSet_singleton _) measurable_snd),
        Set.indicator_of_notMem (by simpa using h)]; simp [h]
  have hdir0 (y x : EdgeObs) : Measure.dirac y ({x} : Set EdgeObs) = if y = x then 1 else 0 := by
    by_cases h : y = x <;> simp [h]
  refine ⟨⟨by
      simp only [edgePairCoupling, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
      repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [halg.1, ENNReal.ofReal_one]⟩,
    measure_eq_of_singleton fun x ↦ by
      rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
      cases x <;> simp only [edgePairCoupling, edgePairLaw_def, add_apply, smul_apply, smul_eq_mul,
        hdir1, hdir0, reduceCtorEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg.2.1]
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg.2.2.1],
    measure_eq_of_singleton fun x ↦ by
      rw [Measure.map_apply measurable_snd (measurableSet_singleton x)]
      cases x <;> simp only [edgePairCoupling, edgePairLaw_def, add_apply, smul_apply, smul_eq_mul,
        hdir2, hdir0, reduceCtorEq, ↓reduceIte, mul_zero, mul_one, add_zero, zero_add]
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg.2.2.2.1]
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), halg.2.2.2.2.1],
    fun a b h ↦ by cases a <;> cases b <;> simp_all [edgePairCoupling], by
      have hne1 : Measure.dirac (EdgeObs.firstWins, EdgeObs.secondWins)
          {w : EdgeObs × EdgeObs | w.1 ≠ w.2} = 1 :=
        Measure.dirac_apply_of_mem (by decide)
      have hne2 : Measure.dirac (EdgeObs.secondWins, EdgeObs.firstWins)
          {w : EdgeObs × EdgeObs | w.1 ≠ w.2} = 1 :=
        Measure.dirac_apply_of_mem (by decide)
      have heq0 (a : EdgeObs) :
          Measure.dirac (a, a) {w : EdgeObs × EdgeObs | w.1 ≠ w.2} = 0 := by
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simp)]
      simp only [Measure.real, edgePairCoupling, add_apply, smul_apply, smul_eq_mul,
        hne1, hne2, heq0, mul_zero, add_zero, zero_add, mul_one]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.toReal_ofReal (by positivity), halg.2.2.2.2.2]⟩

lemma edgeDataMeasure_coupling_and_kl {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ρ₁ ρ₂ : Fin n → Fin n → ℝ} (hρ₁ : IsPairwiseProbMatrix ρ₁) (hρ₂ : IsPairwiseProbMatrix ρ₂)
    (hρ₂_mid : ∀ e : Pair n, 1 / 4 ≤ ρ₂ e.fst e.snd ∧ ρ₂ e.fst e.snd ≤ 3 / 4) (M : ℝ) :
    (∃ C : Measure (EdgeDataset n × EdgeDataset n), IsProbabilityMeasure C ∧
      C.map Prod.fst = edgeDataMeasure p ρ₁ ∧ C.map Prod.snd = edgeDataMeasure p ρ₂ ∧
      Integrable (fun z ↦ if ∀ e, z.1 e = .unobserved ↔ z.2 e = .unobserved
        then (hammingDist z.1 z.2 : ℝ) else M) C ∧
      ∫ z, (if ∀ e, z.1 e = .unobserved ↔ z.2 e = .unobserved
        then (hammingDist z.1 z.2 : ℝ) else M) ∂C =
        p * ∑ e : Pair n, |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd|) ∧
    klDiv (edgeDataMeasure p ρ₁) (edgeDataMeasure p ρ₂) ≤
      ENNReal.ofReal (8 * p * ∑ e : Pair n, (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2) := by
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ₁ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ₁.nonneg _ _) (hρ₁.le_one _ _)
  have _ : ∀ e : Pair n, IsProbabilityMeasure (edgePairLaw p (ρ₂ e.fst e.snd)) :=
    fun e ↦ isProbabilityMeasure_edgePairLaw hp0 hp1 (hρ₂.nonneg _ _) (hρ₂.le_one _ _)
  have hprops := fun e : Pair n ↦ edgePairCoupling_props hp0 hp1 (hρ₁.nonneg e.fst e.snd)
    (hρ₁.le_one e.fst e.snd) (hρ₂.nonneg e.fst e.snd) (hρ₂.le_one e.fst e.snd)
  have _ : ∀ e : Pair n, IsProbabilityMeasure
      (edgePairCoupling p (ρ₁ e.fst e.snd) (ρ₂ e.fst e.snd)) := fun e ↦ (hprops e).1
  constructor
  · obtain ⟨C, hCp, hCf, hCs, hCz, _, hEq⟩ := exists_pi_coupling_of_coord
      (fun e : Pair n ↦ edgePairLaw p (ρ₁ e.fst e.snd))
      (fun e : Pair n ↦ edgePairLaw p (ρ₂ e.fst e.snd))
      (fun e : Pair n ↦ edgePairCoupling p (ρ₁ e.fst e.snd) (ρ₂ e.fst e.snd))
      (fun e ↦ (hprops e).2.1) (fun e ↦ (hprops e).2.2.1)
    refine ⟨C, hCp, edgeDataMeasure_def p ρ₁ ▸ hCf, edgeDataMeasure_def p ρ₂ ▸ hCs,
      Integrable.of_finite, ?_⟩
    rw [show p * ∑ e : Pair n, |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd| =
        ∫ z, (hammingDist z.1 z.2 : ℝ) ∂C by
          rw [hEq]; simp_rw [(hprops _).2.2.2.2, ← Finset.mul_sum],
      integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h : ∀ e, z.1 e = .unobserved ↔ z.2 e = .unobserved
    · simp [h]
    · obtain ⟨e, he⟩ := not_forall.mp h
      simp [Measure.real, hCz z.1 z.2 ⟨e, (hprops e).2.2.2.1 _ _ he⟩]
  · rw [edgeDataMeasure_def, edgeDataMeasure_def, klDiv_pi_eq_sum]
    have hsing : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 →
        (edgePairLaw p r).real {.unobserved} = 1 - p ∧
        (edgePairLaw p r).real {.firstWins} = p * r ∧
        (edgePairLaw p r).real {.secondWins} = p * (1 - r) := fun r hr0 hr1 ↦
      ⟨by simp [edgePairLaw_def, Measure.real, ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)],
       by simp [edgePairLaw_def, Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ p * r)],
       by simp [edgePairLaw_def, Measure.real,
         ENNReal.toReal_ofReal (by nlinarith : 0 ≤ p * (1 - r))]⟩
    refine (Finset.sum_le_sum (g := fun e : Pair n ↦
        ENNReal.ofReal (8 * p * (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2)) fun e _ ↦ ?_).trans_eq <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, Finset.mul_sum]
    have hmid := hρ₂_mid e
    have h1 := hsing _ (hρ₁.nonneg e.fst e.snd) (hρ₁.le_one e.fst e.snd)
    have h2 := hsing _ (hρ₂.nonneg e.fst e.snd) (hρ₂.le_one e.fst e.snd)
    refine (klDiv_le_ofReal_sum_sq_div _ _ fun x hx ↦ by
      simp only [Pair.fst_def, Pair.snd_def] at hmid; cases x
      · simpa [edgePairLaw_def] using hx
      · simp [edgePairLaw_def] at hx ⊢; simp [show p = 0 by nlinarith [hmid.1]]
      · simp [edgePairLaw_def] at hx ⊢; simp [show p = 0 by nlinarith [hmid.2]]).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [show (Finset.univ : Finset EdgeObs) = {.unobserved, .firstWins, .secondWins} by
        ext x; cases x <;> simp,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, ite_self, zero_add]
    exact weighted_bernoulli_chisq_le hp0 hmid

lemma indivDataMeasure_coupling_and_kl {n m L : ℕ} (hn : 2 ≤ n)
    {ρ₁ ρ₂ : Fin n → Fin n → ℝ} (hρ₁ : IsPairwiseProbMatrix ρ₁) (hρ₂ : IsPairwiseProbMatrix ρ₂)
    (hρ₂_mid : ∀ e : Pair n, 1 / 4 ≤ ρ₂ e.fst e.snd ∧ ρ₂ e.fst e.snd ≤ 3 / 4) :
    (∃ C : Measure (IndivDataset n m L × IndivDataset n m L), IsProbabilityMeasure C ∧
      C.map Prod.fst = indivDataMeasure m L ρ₁ ∧ C.map Prod.snd = indivDataMeasure m L ρ₂ ∧
      Integrable (fun z ↦ (hammingDist z.1 z.2 : ℝ)) C ∧
      ∫ z, (hammingDist z.1 z.2 : ℝ) ∂C ≤
        (m : ℝ) * (L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ *
          ∑ e : Pair n, |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd|) ∧
    klDiv (indivDataMeasure m L ρ₁) (indivDataMeasure m L ρ₂) ≤
      ENNReal.ofReal (8 * (m : ℝ) * (L : ℝ) * (Fintype.card (Pair n) : ℝ)⁻¹ *
        ∑ e : Pair n, (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2) := by
  have hcard_pos : (0 : ℝ) < Fintype.card (Pair n) := by
    rw [card_pair_real]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ₁
  have _ := isProbabilityMeasure_indivSingleLaw hn hρ₂
  have _ : IsProbabilityMeasure (indivUserLaw L ρ₁) := by rw [indivUserLaw_def]; infer_instance
  have _ : IsProbabilityMeasure (indivUserLaw L ρ₂) := by rw [indivUserLaw_def]; infer_instance
  have hsing : ∀ (ρ : Fin n → Fin n → ℝ) (_ : IsPairwiseProbMatrix ρ) (e : Pair n) (b : Bool),
      (indivSingleLaw ρ).real {(e, b)} =
        (Fintype.card (Pair n) : ℝ)⁻¹ * if b then ρ e.fst e.snd else 1 - ρ e.fst e.snd := by
    intro ρ hρ e b
    have hsum : ∀ (s : Finset (Pair n)) (f : Pair n → Measure (Pair n × Bool))
        (E : Set (Pair n × Bool)), (∑ i ∈ s, f i) E = ∑ i ∈ s, f i E := fun s f E ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    rw [Measure.real, indivSingleLaw_def, hsum, Finset.sum_eq_single e]
    · cases b <;> simp only [add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_apply,
        Set.mem_singleton_iff, Prod.mk.injEq, true_and, reduceCtorEq, ↓reduceIte, mul_zero,
        zero_add, add_zero, Pi.one_apply, mul_one, Bool.false_eq_true]
      · exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hcard_pos.le)
          (sub_nonneg.mpr (hρ.le_one _ _)))
      · exact ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hcard_pos.le) (hρ.nonneg _ _))
    · intro e' _ hne; simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ e) h
  constructor
  · have huniv : indivUserLaw L ρ₁ Set.univ = indivUserLaw L ρ₂ Set.univ := by simp
    have hcoup := isCoupling_dobrushinCoupling huniv
    have _ : IsProbabilityMeasure (dobrushinCoupling (indivUserLaw L ρ₁) (indivUserLaw L ρ₂)) :=
      ⟨by rw [← hcoup.measure_univ_left, measure_univ]⟩
    obtain ⟨C, hCp, hCf, hCs, _, hInt, hEq⟩ := exists_pi_coupling_of_coord
      (fun _ : Fin m ↦ indivUserLaw L ρ₁) (fun _ : Fin m ↦ indivUserLaw L ρ₂)
      (fun _ ↦ dobrushinCoupling (indivUserLaw L ρ₁) (indivUserLaw L ρ₂))
      (fun _ ↦ hcoup.fst_eq) (fun _ ↦ hcoup.snd_eq)
    refine ⟨C, hCp, indivDataMeasure_def m L ρ₁ ▸ hCf, indivDataMeasure_def m L ρ₂ ▸ hCs, hInt, ?_⟩
    have hdiag : (dobrushinCoupling (indivUserLaw L ρ₁) (indivUserLaw L ρ₂)).real
        {w | w.1 ≠ w.2} = probTvDist (indivUserLaw L ρ₁) (indivUserLaw L ρ₂) := by
      have h2 := two_mul_dobrushinCoupling_real_compl_diagonal huniv
      rw [show ({w : (Fin L → Pair n × Bool) × _ | w.1 ≠ w.2} : Set _) = (Set.diagonal _)ᶜ by
        ext ⟨a, b⟩; simp [Set.diagonal], probTvDist_def]; linarith
    have htv_single : probTvDist (indivSingleLaw ρ₁) (indivSingleLaw ρ₂) =
        (Fintype.card (Pair n) : ℝ)⁻¹ * ∑ e : Pair n, |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd| := by
      rw [probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, hsing ρ₁ hρ₁, hsing ρ₂ hρ₂, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.sum_congr rfl fun e _ ↦ show
          |(Fintype.card (Pair n) : ℝ)⁻¹ * ρ₁ e.fst e.snd -
              (Fintype.card (Pair n) : ℝ)⁻¹ * ρ₂ e.fst e.snd| +
          |(Fintype.card (Pair n) : ℝ)⁻¹ * (1 - ρ₁ e.fst e.snd) -
              (Fintype.card (Pair n) : ℝ)⁻¹ * (1 - ρ₂ e.fst e.snd)| =
          2 * (Fintype.card (Pair n) : ℝ)⁻¹ * |ρ₁ e.fst e.snd - ρ₂ e.fst e.snd| by
        rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos),
          show (1 - ρ₁ e.fst e.snd) - (1 - ρ₂ e.fst e.snd) =
            -(ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) by ring, abs_neg]; ring,
        ← Finset.mul_sum]; ring
    rw [hEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiag]
    exact (mul_le_mul_of_nonneg_left (show probTvDist (indivUserLaw L ρ₁) (indivUserLaw L ρ₂) ≤
        (L : ℝ) * probTvDist (indivSingleLaw ρ₁) (indivSingleLaw ρ₂) by
      rw [indivUserLaw_def, indivUserLaw_def]; exact probTvDist_pi_le_mul _ _ L)
      (Nat.cast_nonneg m)).trans_eq (by rw [htv_single]; ring)
  · rw [indivDataMeasure_def, indivDataMeasure_def, klDiv_pi_const, indivUserLaw_def,
      indivUserLaw_def, klDiv_pi_const, Fintype.card_fin, Fintype.card_fin]
    have hkl_single : klDiv (indivSingleLaw ρ₁) (indivSingleLaw ρ₂) ≤
        ENNReal.ofReal (8 * (Fintype.card (Pair n) : ℝ)⁻¹ *
          ∑ e : Pair n, (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2) :=
      (klDiv_le_ofReal_sum_sq_div _ _ fun ⟨e, b⟩ hx ↦ by
        have h0 : (indivSingleLaw ρ₂).real {(e, b)} = 0 := by simp [Measure.real, hx]
        rw [hsing ρ₂ hρ₂ e b] at h0; have := hρ₂_mid e
        exact absurd h0 (by cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          exact (mul_pos (inv_pos.mpr hcard_pos) (by linarith)).ne')).trans <|
      ENNReal.ofReal_le_ofReal <| by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        rw [Fintype.sum_bool, hsing ρ₁ hρ₁, hsing ρ₂ hρ₂, hsing ρ₁ hρ₁, hsing ρ₂ hρ₂]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact weighted_bernoulli_chisq_le (inv_nonneg.mpr hcard_pos.le) (hρ₂_mid e)
    exact (by gcongr : (m : ℝ≥0∞) * ((L : ℝ≥0∞) * klDiv (indivSingleLaw ρ₁) (indivSingleLaw ρ₂)) ≤
        (m : ℝ≥0∞) * ((L : ℝ≥0∞) * ENNReal.ofReal (8 * (Fintype.card (Pair n) : ℝ)⁻¹ *
          ∑ e : Pair n, (ρ₁ e.fst e.snd - ρ₂ e.fst e.snd) ^ 2))).trans_eq <| by
      rw [← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_natCast L,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg L), ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
      congr 1; ring


end Papers.arxiv_2507_09388
