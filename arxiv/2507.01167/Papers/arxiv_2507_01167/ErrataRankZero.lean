/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.FixedPolyModel
import Mathlib.MeasureTheory.Measure.Tight
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Quantile

/-!
# Rank-Zero Asymptotic Over-Rejection (`thm:AsySz`, `arXiv:2507.01167v1`)

Establishes strict asymptotic over-rejection (`rankZero_asymptoticSize_gt` and
`subsetARStat_overrejection_rankZero_witness`) at rank zero (`m = 0`, `r = 0 < d_γ = 1`) for the
single fixed polynomial moment `fixedPolyMoment` evaluated on the stationary i.i.d. tight
Gaussian sequence `doubleArrayEval` over `GaussSeqSpace := ℕ → Fin 4 → ℝ`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697).

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section RankZeroOverRejection

private def scaledSumU (n : ℕ) (ω : GaussSeqSpace) (i : Fin 4) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i

private lemma scaledSumU_eq_rpow_smul_zBar0 {n : ℕ} (hn : 1 ≤ n) (ω : GaussSeqSpace)
    (i : Fin 4) : scaledSumU n ω i = (n : ℝ) ^ (1 / 2 : ℝ) * zBar 0 n ω i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  simp only [scaledSumU, zBar_def, gaussMean_def, Fin.isValue]
  split_ifs <;> rw [← mul_assoc, hpow] <;> simp

private lemma rankZero_U_norm_tail {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R) :
    (gaussSeqMeasure 0).real {ω | R ≤ ‖scaledSumU n ω‖} ≤ 4 / R ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hsub : {ω : GaussSeqSpace | R ≤ ‖scaledSumU n ω‖} ⊆
      {ω | R * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖zBar 0 n ω‖} := fun ω hω ↦ by
    change R ≤ ‖scaledSumU n ω‖ at hω
    have hU : scaledSumU n ω = (n : ℝ) ^ (1 / 2 : ℝ) • zBar 0 n ω := by
      ext i; exact scaledSumU_eq_rpow_smul_zBar0 hn ω i
    have hnorm : ‖scaledSumU n ω‖ = (n : ℝ) ^ (1 / 2 : ℝ) * ‖zBar 0 n ω‖ := by
      rw [hU, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    have hprod : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [hnorm] at hω
    calc R * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (n : ℝ) ^ (1 / 2 : ℝ) * ‖zBar 0 n ω‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hω hr_pos.le
      _ = ‖zBar 0 n ω‖ := by rw [mul_right_comm, hprod, one_mul]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  have hb := zBar_chebyshev_bound 0 hn (mul_pos hR hr_pos)
  refine hb.trans_eq ?_
  have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
    rw [sq]; exact rpow_neg_half_sq_rz hn
  rw [mul_pow, hsq]; field_simp [hn_pos.ne']

private lemma gaussianReal_zero_one_Iio_zero :
    (gaussianReal 0 1).real (Set.Iio 0) = 1 / 2 := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  have hneg : μ₁.real (Set.Iio 0) = μ₁.real (Set.Ioi 0) := by
    have hmap : μ₁.map (Neg.neg : ℝ → ℝ) = μ₁ := by
      simpa using ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext x; simp
    calc μ₁.real (Set.Iio 0)
        = μ₁.real ((Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi 0) := by rw [hpre]
      _ = (μ₁.map (Neg.neg : ℝ → ℝ)).real (Set.Ioi 0) := by
          rw [measureReal_def, measureReal_def,
            Measure.map_apply measurable_neg measurableSet_Ioi]
      _ = μ₁.real (Set.Ioi 0) := by rw [hmap]
  have h0 : μ₁.real {(0 : ℝ)} = 0 := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero {(0 : ℝ)},
      Measure.restrict_eq_zero.mpr (by simp), MeasureTheory.integral_zero_measure,
      ENNReal.ofReal_zero, ENNReal.toReal_zero]
  have huniv : Set.Iio (0 : ℝ) ∪ Set.Ioi 0 ∪ {0} = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    rcases lt_trichotomy x 0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have h12 : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
  have h123 : Disjoint (Set.Iio (0 : ℝ) ∪ Set.Ioi 0) {0} :=
    Set.disjoint_singleton_right.mpr fun h ↦ by rcases h with h | h <;> exact h.ne rfl
  have htot : μ₁.real (Set.Iio (0 : ℝ) ∪ Set.Ioi 0 ∪ {0}) = 1 := by rw [huniv, probReal_univ]
  rw [measureReal_union h123 (measurableSet_singleton 0),
    measureReal_union h12 measurableSet_Ioi, hneg, h0] at htot
  linarith

private lemma rankZero_U_pos_chiSq2_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    (gaussSeqMeasure 0).real {ω | 0 < scaledSumU n ω 0 ∧
      t < (scaledSumU n ω 0) ^ 2 + (scaledSumU n ω 1) ^ 2} = 1 / 2 * Real.exp (-t / 2) := by
  let ν : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  have hν_eq : gaussStepMeasure 0 = ν := by
    rw [gaussStepMeasure_def]; dsimp only [ν]; congr 1; funext i; simp [gaussMean_def]
  have hlaw : HasLaw (scaledSumU n) ν (gaussSeqMeasure 0) := by
    rw [← hν_eq]; exact hasLaw_scaledSum_stdSeq hn
  have hmeas_U : Measurable (scaledSumU n) := measurable_pi_iff.mpr fun i ↦ measurable_const.mul
    (Finset.measurable_sum _ fun t' _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply t'))
  have hm0 : Measurable (fun x : Fin 4 → ℝ ↦ x 0) := measurable_pi_apply 0
  have hm1 : Measurable (fun x : Fin 4 → ℝ ↦ x 1) := measurable_pi_apply 1
  have hm_sq : Measurable (fun x : Fin 4 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) :=
    (hm0.pow_const 2).add (hm1.pow_const 2)
  have hset_pos : MeasurableSet {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} :=
    (measurableSet_lt measurable_const hm0).inter (measurableSet_lt measurable_const hm_sq)
  have hset_neg : MeasurableSet {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} :=
    (measurableSet_lt hm0 measurable_const).inter (measurableSet_lt measurable_const hm_sq)
  have hset_zero : MeasurableSet {x : Fin 4 → ℝ | x 0 = 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} :=
    ((measurableSet_singleton 0).preimage hm0).inter (measurableSet_lt measurable_const hm_sq)
  have hpush : (gaussSeqMeasure 0).real {ω | 0 < scaledSumU n ω 0 ∧
      t < (scaledSumU n ω 0) ^ 2 + (scaledSumU n ω 1) ^ 2} =
      ν.real {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by
    change (gaussSeqMeasure 0).real
      (scaledSumU n ⁻¹' {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2}) = _
    rw [← hlaw.map_eq, measureReal_def, measureReal_def, Measure.map_apply hmeas_U hset_pos]
  let flip0 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x i ↦ if i = 0 then -x i else x i
  have hmp_flip : MeasurePreserving flip0 ν ν := by
    refine ⟨measurable_pi_iff.mpr fun i ↦ ?_, ?_⟩
    · by_cases hi : i = 0
      · subst hi
        have h : (fun x : Fin 4 → ℝ ↦ flip0 x 0) = fun x ↦ -x 0 := rfl
        rw [h]; exact (measurable_pi_apply (0 : Fin 4)).neg
      · have h : (fun x : Fin 4 → ℝ ↦ flip0 x i) = fun x ↦ x i := by
          ext x; simp [flip0, hi]
        rw [h]; exact measurable_pi_apply i
    · let f : Fin 4 → ℝ → ℝ := fun i ↦ if i = 0 then (fun u ↦ -u) else id
      have hf : ∀ i, AEMeasurable (f i) (gaussianReal 0 1) := fun i ↦ by
        by_cases hi : i = 0
        · simp [f, hi, measurable_neg.aemeasurable]
        · simp [f, hi, aemeasurable_id]
      have hfun : (fun (x : Fin 4 → ℝ) (i : Fin 4) ↦ f i (x i)) = flip0 := by
        ext x i; by_cases hi : i = 0 <;> simp [f, flip0, hi]
      dsimp [ν]
      rw [← hfun, Measure.pi_map_pi hf]
      congr 1; funext i
      by_cases hi : i = 0
      · simp [f, hi, ProbabilityTheory.gaussianReal_map_neg]
      · simp [f, hi]
  have hflip_eq : ν.real {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} =
      ν.real {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by
    have hpre : flip0 ⁻¹' {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} =
        {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by
      ext x; simp [flip0]
    calc ν.real {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2}
        = (ν.map flip0).real {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by
          rw [hmp_flip.map_eq]
      _ = ν.real (flip0 ⁻¹' {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2}) := by
          rw [measureReal_def, measureReal_def, Measure.map_apply hmp_flip.measurable hset_pos]
      _ = ν.real {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by rw [hpre]
  have hzero_real : ν.real {x : Fin 4 → ℝ | x 0 = 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} = 0 := by
    have hsub : {x : Fin 4 → ℝ | x 0 = 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} ⊆
        (Function.eval 0) ⁻¹' {(0 : ℝ)} := fun _ hx ↦ hx.1
    have hmp0 : MeasurePreserving (Function.eval (0 : Fin 4)) ν (gaussianReal 0 1) :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) 0
    have hnull : ν ((Function.eval 0) ⁻¹' {(0 : ℝ)}) = 0 := by
      rw [← Measure.map_apply hmp0.measurable (measurableSet_singleton 0), hmp0.map_eq,
        gaussianReal_apply_eq_integral 0 one_ne_zero {(0 : ℝ)},
        Measure.restrict_eq_zero.mpr (by simp), MeasureTheory.integral_zero_measure,
        ENNReal.ofReal_zero]
    exact le_antisymm ((measureReal_mono hsub (measure_ne_top _ _)).trans
      (by simp [measureReal_def, hnull])) measureReal_nonneg
  have hchi2 : ν.real {x : Fin 4 → ℝ | t < (x 0) ^ 2 + (x 1) ^ 2} = Real.exp (-t / 2) := by
    let e2 : Fin 2 → Fin 4 := Fin.castLE (by decide)
    have hlaw2 : HasLaw (fun x : Fin 4 → ℝ ↦ ∑ i : Fin 2, (x (e2 i)) ^ 2)
        (TauCeti.Probability.chiSquaredMeasure 2) ν := by
      simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
        ((iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).precomp
          (Fin.castLE_injective (by decide)))
        (fun i ↦ (MeasureTheory.measurePreserving_eval
          (fun _ : Fin 4 ↦ gaussianReal 0 1) (e2 i)).hasLaw)
    have heq : {x : Fin 4 → ℝ | t < (x 0) ^ 2 + (x 1) ^ 2} =
        (fun x : Fin 4 → ℝ ↦ ∑ i : Fin 2, (x (e2 i)) ^ 2) ⁻¹' Set.Ioi t := by
      ext x; simp [Fin.sum_univ_two, e2]
    have hm_sum : Measurable (fun x : Fin 4 → ℝ ↦ ∑ i : Fin 2, (x (e2 i)) ^ 2) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply (e2 i)).pow_const 2
    rw [heq, measureReal_def, ← Measure.map_apply hm_sum measurableSet_Ioi, hlaw2.map_eq,
      ← measureReal_def, TauCeti.Probability.chiSquaredMeasure_two,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) t,
      ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    ring_nf
  have hunion : {x : Fin 4 → ℝ | t < (x 0) ^ 2 + (x 1) ^ 2} =
      ({x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} ∪
       {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2}) ∪
       {x : Fin 4 → ℝ | x 0 = 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx
      rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hlt, hx⟩)
      · exact Or.inr ⟨heq, hx⟩
      · exact Or.inl (Or.inl ⟨hgt, hx⟩)
    · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
  have hd1 : Disjoint {x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2}
      {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1 h2.1
  have hd2 : Disjoint ({x : Fin 4 → ℝ | 0 < x 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} ∪
      {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2})
      {x : Fin 4 → ℝ | x 0 = 0 ∧ t < (x 0) ^ 2 + (x 1) ^ 2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> [exact h1.1.ne' h2.1; exact h1.1.ne h2.1]
  rw [hpush]
  rw [hunion, measureReal_union hd2 hset_zero, measureReal_union hd1 hset_neg, hflip_eq,
    hzero_real] at hchi2
  linarith

private lemma rankZero_U_neg_chiSq1_tail {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (gaussSeqMeasure 0).real {ω | scaledSumU n ω 0 < 0 ∧ t < (scaledSumU n ω 1) ^ 2} =
      1 / 2 * (gaussianReal 0 1).real {x : ℝ | t < x ^ 2} := by
  let ν : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  have hν_eq : gaussStepMeasure 0 = ν := by
    rw [gaussStepMeasure_def]; dsimp only [ν]; congr 1; funext i; simp [gaussMean_def]
  have hlaw : HasLaw (scaledSumU n) ν (gaussSeqMeasure 0) := by
    rw [← hν_eq]; exact hasLaw_scaledSum_stdSeq hn
  have hmeas_U : Measurable (scaledSumU n) := measurable_pi_iff.mpr fun i ↦ measurable_const.mul
    (Finset.measurable_sum _ fun t' _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply t'))
  have hm0 : Measurable (fun x : Fin 4 → ℝ ↦ x 0) := measurable_pi_apply 0
  have hm1 : Measurable (fun x : Fin 4 → ℝ ↦ (x 1) ^ 2) := (measurable_pi_apply 1).pow_const 2
  have hset : MeasurableSet {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 1) ^ 2} :=
    (measurableSet_lt hm0 measurable_const).inter (measurableSet_lt measurable_const hm1)
  have hpush : (gaussSeqMeasure 0).real {ω | scaledSumU n ω 0 < 0 ∧
      t < (scaledSumU n ω 1) ^ 2} = ν.real {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 1) ^ 2} := by
    change (gaussSeqMeasure 0).real (scaledSumU n ⁻¹' {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 1) ^ 2}) = _
    rw [← hlaw.map_eq, measureReal_def, measureReal_def, Measure.map_apply hmeas_U hset]
  let S : Set (Fin 4 → ℝ) := Set.univ.pi fun i : Fin 4 ↦
    if i = 0 then Set.Iio 0 else if i = 1 then {x : ℝ | t < x ^ 2} else Set.univ
  have heq : {x : Fin 4 → ℝ | x 0 < 0 ∧ t < (x 1) ^ 2} = S := by
    ext x; simp only [Set.mem_ofPred_eq, S, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro ⟨h0, h1⟩ i; fin_cases i <;> simp [h0, h1]
    · intro h; exact ⟨by simpa using h 0, by simpa using h 1⟩
  rw [hpush, heq]
  dsimp only [ν]
  rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_four]
  simp [measure_univ, ENNReal.toReal_mul, ← measureReal_def, gaussianReal_zero_one_Iio_zero]

private lemma gaussianReal_sq_Ioc_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    (gaussianReal 0 1).real {x : ℝ | c < x ^ 2} -
      (gaussianReal 0 1).real {x : ℝ | c + δ < x ^ 2} ≤ δ / Real.sqrt c := by
  let μ₁ : Measure ℝ := gaussianReal 0 1
  have hcov : {x : ℝ | c < x ^ 2} ⊆
      {x : ℝ | c + δ < x ^ 2} ∪
        (Set.Icc (Real.sqrt c) (Real.sqrt (c + δ)) ∪
         Set.Icc (-Real.sqrt (c + δ)) (-Real.sqrt c)) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Icc] at hx ⊢
    by_cases hgt : c + δ < x ^ 2
    · exact Or.inl hgt
    · right
      push Not at hgt
      have h1 : Real.sqrt c ≤ |x| := by
        rw [Real.sqrt_le_left (abs_nonneg x), sq_abs]; exact hx.le
      have h2 : |x| ≤ Real.sqrt (c + δ) :=
        Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hgt)
      rcases le_total 0 x with hx0 | hx0
      · left; rw [abs_of_nonneg hx0] at h1 h2; exact ⟨h1, h2⟩
      · right; rw [abs_of_nonpos hx0] at h1 h2; exact ⟨by linarith, by linarith⟩
  have hle_sqrt : Real.sqrt (c + δ) - Real.sqrt c ≤ δ / (2 * Real.sqrt c) := by
    have hs1 : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hs2 : Real.sqrt c ≤ Real.sqrt (c + δ) := Real.sqrt_le_sqrt (by linarith)
    have hsum_pos : 0 < Real.sqrt (c + δ) + Real.sqrt c := by positivity
    have hdiff_sq : (Real.sqrt (c + δ) - Real.sqrt c) * (Real.sqrt (c + δ) + Real.sqrt c) = δ := by
      have h1 : Real.sqrt (c + δ) * Real.sqrt (c + δ) = c + δ :=
        Real.mul_self_sqrt (by positivity)
      have h2 : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
      linarith [show (Real.sqrt (c + δ) - Real.sqrt c) * (Real.sqrt (c + δ) + Real.sqrt c) =
        Real.sqrt (c + δ) * Real.sqrt (c + δ) - Real.sqrt c * Real.sqrt c by ring]
    rw [le_div_iff₀ (by positivity)]
    have h2c : 2 * Real.sqrt c ≤ Real.sqrt (c + δ) + Real.sqrt c := by linarith
    have hnn : 0 ≤ Real.sqrt (c + δ) - Real.sqrt c := sub_nonneg.mpr hs2
    nlinarith [mul_le_mul_of_nonneg_left h2c hnn]
  have hs_le : Real.sqrt c ≤ Real.sqrt (c + δ) := Real.sqrt_le_sqrt (by linarith)
  have hm1 := (measureReal_mono hcov (measure_ne_top μ₁ _)).trans (measureReal_union_le _ _)
  have hm2 := measureReal_union_le (μ := μ₁)
    (Set.Icc (Real.sqrt c) (Real.sqrt (c + δ))) (Set.Icc (-Real.sqrt (c + δ)) (-Real.sqrt c))
  have hi1 := gaussianReal_zero_one_real_Icc_le hs_le
  have hi2 := gaussianReal_zero_one_real_Icc_le (by linarith : -Real.sqrt (c + δ) ≤ -Real.sqrt c)
  have h2eq : 2 * (δ / (2 * Real.sqrt c)) = δ / Real.sqrt c := by
    field_simp [(Real.sqrt_pos.mpr hc).ne']
  linarith

private lemma rankZero_cue_big_gamma {c δ : ℝ} {v : Fin 2 → ℝ} {Ωhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hc_pos : 0 < c) (hδ1 : δ ≤ 1) (hom_pd : Ωhat.PosDef)
    (hv0_sq : 7 * (c + 1) ≤ (v 0) ^ 2) (hom00 : Ωhat 0 0 ≤ 7) :
    c + δ / 4 ≤ v ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by
  obtain ⟨h00_pos, hquad_ge⟩ := quadForm_fin_two_ge_first_sq_div hom_pd v
  have hdiv : c + 1 ≤ (v 0) ^ 2 / Ωhat 0 0 := by
    rw [le_div_iff₀ h00_pos]
    exact (mul_le_mul_of_nonneg_left hom00 (by positivity)).trans (by linarith only [hv0_sq])
  exact (by linarith only [hδ1] : c + δ / 4 ≤ c + 1).trans (hdiv.trans hquad_ge)

private lemma rankZero_cue_small_gamma {c δ R ε_M γ0 : ℝ} {n : ℕ} {u : Fin 4 → ℝ}
    {v : Fin 2 → ℝ} {Ωhat : Matrix (Fin 2) (Fin 2) ℝ}
    (hδ_pos : 0 < δ) (_hεM_nn : 0 ≤ ε_M)
    (hεM_c : 9 * ε_M * (c + δ / 4) ≤ δ / 4) (hn1 : 1 ≤ n)
    (hδ_18 : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ / 4)
    (hδ_tot : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
      (R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ δ / 2)
    (hU_coord : ∀ i : Fin 4, |u i| ≤ R) (hbig : |γ0| ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)))
    (hv_eq0 : v 0 = u 0 + γ0 * u 2 + (n : ℝ) ^ (1 / 2 : ℝ) * γ0 ^ 2)
    (hv_eq1 : v 1 = u 1 + γ0 * u 3) (hom_pd : Ωhat.PosDef)
    (hom_norm : ‖Ωhat‖ ≤ 1 + 9 * ε_M)
    (hA : (0 < u 0 ∧ c + δ < (u 0) ^ 2 + (u 1) ^ 2) ∨ (u 0 < 0 ∧ c + δ < (u 1) ^ 2)) :
    c + δ / 4 ≤ v ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hR_nn : 0 ≤ R := (abs_nonneg (u 0)).trans (hU_coord 0)
  let r : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hsr : s * r = 1 := by dsimp [s, r]; rw [← Real.rpow_add hn_pos]; norm_num
  have hquad_inv := quadForm_inv_ge_of_opNorm_le hom_pd (by positivity : 0 < 1 + 9 * ε_M)
    hom_norm v
  have hv1_sq : (u 1) ^ 2 - 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (v 1) ^ 2 := by
    have hcross : |2 * (u 1) * (γ0 * u 3)| ≤ 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_mul]
      calc 2 * |u 1| * (|γ0| * |u 3|)
          ≤ 2 * R * ((n : ℝ) ^ (-(1 / 8 : ℝ)) * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hU_coord 1) (by norm_num))
              (mul_le_mul hbig (hU_coord 3) (abs_nonneg _) (Real.rpow_nonneg hn_pos.le _))
              (by positivity) (by positivity)
        _ = 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by ring
    have hcr := (abs_le.mp hcross).1
    rw [hv_eq1]
    nlinarith only [hcr, sq_nonneg (γ0 * u 3)]
  have hv_dot_ge : c + δ / 2 ≤ v ⬝ᵥ v := by
    have hv_dot : v ⬝ᵥ v = (v 0) ^ 2 + (v 1) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_two, sq]
    rcases hA with ⟨hU0_pos, hchi⟩ | ⟨_, hchi⟩
    · have hv0_low : u 0 - R ^ 2 / 4 * r ≤ v 0 := by
        have hcomp : v 0 = (u 0 - (u 2) ^ 2 / (4 * s)) +
            s * (γ0 + u 2 / (2 * s)) ^ 2 := by
          rw [hv_eq0]; dsimp only [s]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']; ring
        have hs_nn : 0 ≤ s * (γ0 + u 2 / (2 * s)) ^ 2 :=
          mul_nonneg (Real.rpow_nonneg hn_pos.le _) (sq_nonneg _)
        have hU2_sq : (u 2) ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hU_coord 2) 2
        have hdiv_le : (u 2) ^ 2 / (4 * s) ≤ R ^ 2 / 4 * r := by
          have hsr_inv : (4 * s)⁻¹ = r / 4 := by
            have h1s : s⁻¹ = r := (eq_inv_of_mul_eq_one_right (mul_comm s r ▸ hsr)).symm
            rw [mul_inv, h1s]; ring
          rw [div_eq_mul_inv, hsr_inv, show R ^ 2 / 4 * r = R ^ 2 * (r / 4) by ring]
          exact mul_le_mul_of_nonneg_right hU2_sq (by positivity)
        linarith only [hcomp, hs_nn, hdiv_le]
      have hr2 : r ^ 2 = (n : ℝ)⁻¹ := by
        dsimp [r]; rw [sq]; exact rpow_neg_half_sq_rz hn1
      have hv0_sq : (u 0) ^ 2 - (R ^ 3 / 2 * r + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ (v 0) ^ 2 := by
        by_cases hcut : R ^ 2 / 4 * r ≤ u 0
        · have hv0_nn : 0 ≤ u 0 - R ^ 2 / 4 * r := sub_nonneg.mpr hcut
          have h1 := pow_le_pow_left₀ hv0_nn hv0_low 2
          have h2 : 2 * u 0 * (R ^ 2 / 4 * r) ≤ R ^ 3 / 2 * r := by
            have hle : u 0 ≤ R := (abs_le.mp (hU_coord 0)).2
            have h3 := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ R ^ 2 / 4 * r)
            linarith only [h3]
          have hexp : (u 0 - R ^ 2 / 4 * r) ^ 2 =
              (u 0) ^ 2 - 2 * u 0 * (R ^ 2 / 4 * r) + R ^ 4 / 16 * (n : ℝ)⁻¹ := by
            calc (u 0 - R ^ 2 / 4 * r) ^ 2
                = (u 0) ^ 2 - 2 * u 0 * (R ^ 2 / 4 * r) + R ^ 4 / 16 * r ^ 2 := by ring
              _ = (u 0) ^ 2 - 2 * u 0 * (R ^ 2 / 4 * r) + R ^ 4 / 16 * (n : ℝ)⁻¹ := by rw [hr2]
          have hnn4 : 0 ≤ R ^ 4 / 16 * (n : ℝ)⁻¹ := by positivity
          linarith only [h1, h2, hexp, hnn4]
        · push Not at hcut
          have hU0_sq : (u 0) ^ 2 ≤ R ^ 4 / 16 * (n : ℝ)⁻¹ := by
            have h1 := pow_le_pow_left₀ hU0_pos.le hcut.le 2
            calc (u 0) ^ 2 ≤ (R ^ 2 / 4 * r) ^ 2 := h1
              _ = R ^ 4 / 16 * r ^ 2 := by ring
              _ = R ^ 4 / 16 * (n : ℝ)⁻¹ := by rw [hr2]
          have h3nn : 0 ≤ R ^ 3 / 2 * r := by positivity
          nlinarith only [hU0_sq, sq_nonneg (v 0), h3nn]
      have hδ_tot' : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
          (R ^ 3 / 2 * r + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ δ / 2 := hδ_tot
      linarith only [hv_dot, hv0_sq, hv1_sq, hchi, hδ_tot']
    · linarith only [hv_dot, sq_nonneg (v 0), hv1_sq, hchi, hδ_18, hδ_pos]
  have hstep : c + δ / 4 ≤ (1 + 9 * ε_M)⁻¹ * (v ⬝ᵥ v) := by
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hexp : (c + δ / 4) * (1 + 9 * ε_M) = c + δ / 4 + 9 * ε_M * (c + δ / 4) := by ring
    linarith only [hv_dot_ge, hεM_c, hexp]
  exact hstep.trans hquad_inv

private lemma rankZero_hom00_le {n : ℕ} {ω : GaussSeqSpace} {γ : Fin 1 → ℝ}
    (hn1 : 1 ≤ n) (hM_le : ‖sampleSecondMom 0 n ω - 1‖ ≤ 1 / 4) (hγ_le : |γ 0| ≤ 1) :
    hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω 0 0 ≤ 7 := by
  let Ωhat := hacLongRunVar truncatedKernel (fun _ ↦ 1)
    (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω
  have hq : ![1, 0] ⬝ᵥ (Ωhat *ᵥ ![1, 0]) ≤
      (5 + 2 * (fixedPolyOffset 0 0 γ 0) ^ 2) * ((![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0]) :=
    hacLongRunVar_fixedPoly_quadForm_le 0 (β := 0) hn1 hM_le hγ_le ![1, 0]
  have he0 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ (Ωhat *ᵥ ![1, 0]) = Ωhat 0 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    simp
  have hdot1 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 := by
    simp only [dotProduct, Fin.sum_univ_two]
    simp
  have hof0 : (fixedPolyOffset 0 0 γ 0) ^ 2 ≤ 1 := by
    simp only [fixedPolyOffset_zero, Pi.zero_apply, neg_zero, zero_mul, zero_add]
    have h1 : (γ 0) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hγ_le 2).trans (by norm_num)
    nlinarith only [h1, sq_nonneg ((γ 0) ^ 2)]
  rw [he0, hdot1, mul_one] at hq
  change Ωhat 0 0 ≤ 7
  linarith only [hq, hof0]

private lemma rankZero_hom_norm_le {R ε_M : ℝ} {n : ℕ} {ω : GaussSeqSpace} {γ : Fin 1 → ℝ}
    (hn1 : 1 ≤ n) (hγ_le : |γ 0| ≤ 1) (hbig : |γ 0| ≤ (n : ℝ) ^ (-(1 / 8 : ℝ)))
    (hU_lt : ‖scaledSumU n ω‖ < R) (hM_lt : ‖sampleSecondMom 0 n ω - 1‖ < ε_M)
    (hε_om : 20 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε_M) :
    ‖hacLongRunVar truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω‖ ≤ 1 + 9 * ε_M := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hR_nn : 0 ≤ R := (norm_nonneg (scaledSumU n ω)).trans hU_lt.le
  let r : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  have hsr : s * r = 1 := by dsimp [s, r]; rw [← Real.rpow_add hn_pos]; norm_num
  have hγ_sq : (γ 0) ^ 2 ≤ (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
    calc (γ 0) ^ 2 = |γ 0| ^ 2 := (sq_abs _).symm
      _ ≤ ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbig 2
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          norm_num
  let Ωhat := hacLongRunVar truncatedKernel (fun _ ↦ 1)
    (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω
  have hdiff := hacLongRunVar_fixedPoly_sub_one_norm_le (m := 0) (by norm_num) hn1 0 hγ_le ω
  simp only [Pi.zero_apply, abs_zero, zero_add] at hdiff
  have h9g : 2 * (3 * |γ 0|) ^ 2 = 18 * (γ 0) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hzm : 8 * ‖zBar 0 n ω‖ * (3 * |γ 0|) ≤ 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hzR : ‖zBar 0 n ω‖ ≤ R * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hz_eq : zBar 0 n ω = r • scaledSumU n ω := by
        ext i; rw [Pi.smul_apply, smul_eq_mul, scaledSumU_eq_rpow_smul_zBar0 hn1 ω i,
          ← mul_assoc, show r * s = 1 by rw [mul_comm, hsr], one_mul]
      rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _), mul_comm]
      exact mul_le_mul_of_nonneg_right hU_lt.le (Real.rpow_nonneg hn_pos.le _)
    calc 8 * ‖zBar 0 n ω‖ * (3 * |γ 0|) = 24 * ‖zBar 0 n ω‖ * |γ 0| := by ring
      _ ≤ 24 * (R * (n : ℝ) ^ (-(1 / 2 : ℝ))) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hzR (by norm_num)) hγ_le
            (abs_nonneg _) (by positivity)
      _ = 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have htri := norm_add_le (Ωhat - 1) 1
  rw [sub_add_cancel] at htri
  have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  have hdiff' : ‖Ωhat - 1‖ ≤ 2 * (γ 0) ^ 2 + 8 * ‖sampleSecondMom 0 n ω - 1‖ +
      8 * ‖zBar 0 n ω‖ * (3 * |γ 0|) + 2 * (3 * |γ 0|) ^ 2 := hdiff
  change ‖Ωhat‖ ≤ 1 + 9 * ε_M
  linarith only [hdiff', hM_lt, h9g, hzm, hγ_sq, hε_om, htri, hone]

private lemma rankZero_cue_gt_of_good_event {c δ R ε_M : ℝ} {n : ℕ} {ω : GaussSeqSpace}
    {γ : Fin 1 → ℝ} (hc_pos : 0 < c) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    (hεM_c : 9 * ε_M * (c + δ / 4) ≤ δ / 4) (hn1 : 1 ≤ n)
    (hM_le : ‖sampleSecondMom 0 n ω - 1‖ ≤ 1 / 4) (hz_le : ‖zBar 0 n ω‖ ≤ 1 / 4)
    (hn_q : 2 * R + Real.sqrt (7 * (c + 1)) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hε_om : 20 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε_M)
    (hδ_18 : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ / 4)
    (hδ_tot : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
      (R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ δ / 2)
    (hU_lt : ‖scaledSumU n ω‖ < R) (hU_coord : ∀ i : Fin 4, |scaledSumU n ω i| ≤ R)
    (hM_lt : ‖sampleSecondMom 0 n ω - 1‖ < ε_M) (hγ_le : |γ 0| ≤ 1)
    (hA : (0 < scaledSumU n ω 0 ∧ c + δ < (scaledSumU n ω 0) ^ 2 + (scaledSumU n ω 1) ^ 2) ∨
      (scaledSumU n ω 0 < 0 ∧ c + δ < (scaledSumU n ω 1) ^ 2)) :
    c + δ / 4 ≤ cueCriterion truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hR_nn : 0 ≤ R := (norm_nonneg (scaledSumU n ω)).trans hU_lt.le
  let Ωhat : Matrix (Fin 2) (Fin 2) ℝ := hacLongRunVar truncatedKernel (fun _ ↦ 1)
    (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω
  have hom_pd : Ωhat.PosDef := hacLongRunVar_fixedPoly_posDef 0 hn1 0 γ hM_le hz_le
  let r : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let s : ℝ := (n : ℝ) ^ (1 / 2 : ℝ)
  let v : Fin 2 → ℝ := s • empiricalMoment (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ)
    n 0 γ ω
  have hsr : s * r = 1 := by dsimp [s, r]; rw [← Real.rpow_add hn_pos]; norm_num
  have hv_eq0 : v 0 = scaledSumU n ω 0 + γ 0 * scaledSumU n ω 2 + s * (γ 0) ^ 2 := by
    have hem0 : empiricalMoment (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω 0 =
        zBar 0 n ω 0 + γ 0 * zBar 0 n ω 2 + (γ 0) ^ 2 := by
      rw [empiricalMoment_fixedPoly_eq 0 hn1 0 γ ω]
      simp [dotProduct, fixedPolyMat_def, fixedPolyOffset_def, Fin.sum_univ_four]
    have hz0 : s * zBar 0 n ω 0 = scaledSumU n ω 0 :=
      (scaledSumU_eq_rpow_smul_zBar0 hn1 ω 0).symm
    have hz2 : s * zBar 0 n ω 2 = scaledSumU n ω 2 :=
      (scaledSumU_eq_rpow_smul_zBar0 hn1 ω 2).symm
    dsimp only [v]
    rw [Pi.smul_apply, smul_eq_mul, hem0, mul_add, mul_add, hz0,
      show s * (γ 0 * zBar 0 n ω 2) = γ 0 * (s * zBar 0 n ω 2) by ring, hz2]
  have hv_eq1 : v 1 = scaledSumU n ω 1 + γ 0 * scaledSumU n ω 3 := by
    have hem1 : empiricalMoment (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω 1 =
        zBar 0 n ω 1 + γ 0 * zBar 0 n ω 3 := by
      rw [empiricalMoment_fixedPoly_eq 0 hn1 0 γ ω]
      simp [dotProduct, fixedPolyMat_def, fixedPolyOffset_def, Fin.sum_univ_four]
    have hz1 : s * zBar 0 n ω 1 = scaledSumU n ω 1 :=
      (scaledSumU_eq_rpow_smul_zBar0 hn1 ω 1).symm
    have hz3 : s * zBar 0 n ω 3 = scaledSumU n ω 3 :=
      (scaledSumU_eq_rpow_smul_zBar0 hn1 ω 3).symm
    dsimp only [v]
    rw [Pi.smul_apply, smul_eq_mul, hem1, mul_add, hz1,
      show s * (γ 0 * zBar 0 n ω 3) = γ 0 * (s * zBar 0 n ω 3) by ring, hz3]
  have hcue_v : cueCriterion truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω = v ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by
    have hg_eq : empiricalMoment (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 γ ω =
        r • v := by
      ext i; dsimp only [v]; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, show r * s = 1 by rw [mul_comm, hsr], one_mul]
    rw [cueCriterion_def, hg_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul]
    change (n : ℝ) * (r * (r * (v ⬝ᵥ (Ωhat⁻¹ *ᵥ v)))) = v ⬝ᵥ (Ωhat⁻¹ *ᵥ v)
    calc (n : ℝ) * (r * (r * (v ⬝ᵥ (Ωhat⁻¹ *ᵥ v))))
        = ((n : ℝ) * (r * r)) * (v ⬝ᵥ (Ωhat⁻¹ *ᵥ v)) := by ring
      _ = ((n : ℝ) * (n : ℝ)⁻¹) * (v ⬝ᵥ (Ωhat⁻¹ *ᵥ v)) := by
          rw [show r * r = (n : ℝ)⁻¹ from rpow_neg_half_sq_rz hn1]
      _ = v ⬝ᵥ (Ωhat⁻¹ *ᵥ v) := by rw [mul_inv_cancel₀ hn_pos.ne', one_mul]
  rw [hcue_v]
  by_cases hbig : (n : ℝ) ^ (-(1 / 8 : ℝ)) < |γ 0|
  · have hsq_big : (n : ℝ) ^ (-(1 / 4 : ℝ)) < (γ 0) ^ 2 := by
      calc (n : ℝ) ^ (-(1 / 4 : ℝ))
          = ((n : ℝ) ^ (-(1 / 8 : ℝ))) ^ 2 := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]; norm_num
        _ < |γ 0| ^ 2 := pow_lt_pow_left₀ hbig (Real.rpow_nonneg hn_pos.le _) two_ne_zero
        _ = (γ 0) ^ 2 := sq_abs _
    have hquart : (n : ℝ) ^ (1 / 4 : ℝ) < s * (γ 0) ^ 2 := by
      have hs_p : (n : ℝ) ^ (1 / 4 : ℝ) = s * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
        dsimp [s]; rw [← Real.rpow_add hn_pos]; norm_num
      rw [hs_p]
      exact mul_lt_mul_of_pos_left hsq_big (Real.rpow_pos_of_pos hn_pos _)
    have hv0_ge : Real.sqrt (7 * (c + 1)) ≤ v 0 := by
      have h0 : -R ≤ scaledSumU n ω 0 := (abs_le.mp (hU_coord 0)).1
      have h2 : -R ≤ γ 0 * scaledSumU n ω 2 := by
        have habs : |γ 0 * scaledSumU n ω 2| ≤ R := by
          rw [abs_mul]; exact (mul_le_mul hγ_le (hU_coord 2) (abs_nonneg _) zero_le_one).trans
            (by rw [one_mul])
        exact (abs_le.mp habs).1
      linarith only [hv_eq0, h0, h2, hquart, hn_q]
    have hv0_sq : 7 * (c + 1) ≤ (v 0) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hv0_ge 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    exact rankZero_cue_big_gamma hc_pos hδ1 hom_pd hv0_sq (rankZero_hom00_le hn1 hM_le hγ_le)
  · push Not at hbig
    have hom_norm := rankZero_hom_norm_le hn1 hγ_le hbig hU_lt hM_lt hε_om
    exact rankZero_cue_small_gamma hδ_pos (hε_om.trans' (by positivity)) hεM_c hn1
      hδ_18 hδ_tot hU_coord hbig hv_eq0 hv_eq1 hom_pd hom_norm hA

private lemma rankZero_subsetARStat_gt_of_good_event {c δ R ε_M : ℝ} {n : ℕ}
    {ω : GaussSeqSpace} (hc_pos : 0 < c) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1)
    (hεM_le : ε_M ≤ 1 / 4) (hεM_c : 9 * ε_M * (c + δ / 4) ≤ δ / 4)
    (hn1 : 1 ≤ n) (hR_z : (n : ℝ) ^ (-(1 / 2 : ℝ)) * R ≤ 1 / 4)
    (hn_q : 2 * R + Real.sqrt (7 * (c + 1)) ≤ (n : ℝ) ^ (1 / 4 : ℝ))
    (hε_om : 20 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε_M)
    (hδ_18 : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ / 4)
    (hδ_tot : 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
      (R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ δ / 2)
    (hU_lt : ‖scaledSumU n ω‖ < R) (hM_lt : ‖sampleSecondMom 0 n ω - 1‖ < ε_M)
    (hA : (0 < scaledSumU n ω 0 ∧ c + δ < (scaledSumU n ω 0) ^ 2 + (scaledSumU n ω 1) ^ 2) ∨
      (scaledSumU n ω 0 < 0 ∧ c + δ < (scaledSumU n ω 1) ^ 2)) :
    c < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
      (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hM_le : ‖sampleSecondMom 0 n ω - 1‖ ≤ 1 / 4 := hM_lt.le.trans hεM_le
  have hz_le : ‖zBar 0 n ω‖ ≤ 1 / 4 := by
    have hz_eq : zBar 0 n ω = (n : ℝ) ^ (-(1 / 2 : ℝ)) • scaledSumU n ω := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul, scaledSumU_eq_rpow_smul_zBar0 hn1 ω i, ← mul_assoc]
      have h1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [h1, one_mul]
    rw [hz_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
    exact (mul_le_mul_of_nonneg_left hU_lt.le (Real.rpow_nonneg hn_pos.le _)).trans hR_z
  have hU_coord : ∀ i : Fin 4, |scaledSumU n ω i| ≤ R := fun i ↦
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (scaledSumU n ω) i :
      |scaledSumU n ω i| ≤ ‖scaledSumU n ω‖).trans hU_lt.le
  refine lt_of_lt_of_le (by linarith only [hδ_pos] : c < c + δ / 4) ?_
  rw [subsetARStat_def]
  have h0mem : ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ rankZeroTheta :=
    ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  exact le_csInf ⟨_, 0, h0mem, rfl⟩ fun _ ⟨γ, hγ_mem, hy⟩ ↦
    hy ▸ rankZero_cue_gt_of_good_event hc_pos hδ_pos hδ1 hεM_c hn1 hM_le hz_le hn_q hε_om
      hδ_18 hδ_tot hU_lt hU_coord hM_lt (abs_le.mpr (hγ_mem.2 0 (Set.mem_univ 0))) hA

/-- Strict asymptotic over-rejection (`\alpha < \mathrm{AsySz}_\alpha`) of `fixedPolyMoment` at
rank zero (`m = 0`) on `GaussSeqSpace` for every nominal level `\alpha \in (0, 1)`. -/
theorem rankZero_asymptoticSize_gt {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    α < asymptoticSize (fun (_ : Unit) (_ : ℕ) ↦ gaussSeqMeasure 0) rankZeroTheta truncatedKernel
      (fun _ ↦ 1) (fun _ _ t β γ ω ↦ fixedPolyMoment (ω t) β γ) (fun _ _ ↦ 0) α := by
  let P₀ : Measure GaussSeqSpace := gaussSeqMeasure 0
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let c : ℝ := (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α)
  have hc_pos : 0 < c :=
    ProbabilityTheory.chiSquaredMeasure_quantile_pos zero_lt_one (by linarith [hα.2])
      (by linarith [hα.1])
  obtain ⟨hexp_c, hle_c, _⟩ := chiSquaredMeasure_two_tail_gt_level hα
  let η : ℝ := α * (1 - α)
  have hη_pos : 0 < η := mul_pos hα.1 (by linarith [hα.2])
  have hexp_ge : α + η ≤ Real.exp (-c / 2) := by linarith
  have hchi1_gt : μ₁.real {x : ℝ | c < x ^ 2} = α := by
    have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hchi1_le : μ₁.real {x : ℝ | x ^ 2 ≤ c} = 1 - α := by
      have hmap : (μ₁.map (fun x : ℝ ↦ x ^ 2)).real (Set.Iic c) =
          μ₁.real {x : ℝ | x ^ 2 ≤ c} := by
        rw [measureReal_def, Measure.map_apply hsq_meas measurableSet_Iic, ← measureReal_def]; rfl
      have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) := by
        rw [← TauCeti.Probability.gaussianReal_map_sq]
        exact (Measure.isProbabilityMeasure_map_iff hsq_meas.aemeasurable).mpr inferInstance
      rw [← hmap, TauCeti.Probability.gaussianReal_map_sq, ← ProbabilityTheory.cdf_eq_real,
        ProbabilityTheory.cdf_chiSquaredMeasure_quantile zero_lt_one hα.1 hα.2]
    have hcompl : {x : ℝ | c < x ^ 2} = {x : ℝ | x ^ 2 ≤ c}ᶜ := by ext x; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hsq_meas measurable_const), hchi1_le]
    ring
  let δ : ℝ := min 1 (min (Real.log ((α + η) / (α + 7 * η / 8))) ((η / 8) * Real.sqrt c))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < Real.log ((α + η) / (α + 7 * η / 8)) :=
      Real.log_pos (by rw [one_lt_div (by linarith [hα.1])]; linarith)
    have h2 : 0 < (η / 8) * Real.sqrt c := mul_pos (by linarith) (Real.sqrt_pos.mpr hc_pos)
    exact lt_min zero_lt_one (lt_min h1 h2)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_exp : 1 / 2 * (α + 7 * η / 8) ≤ 1 / 2 * Real.exp (-(c + δ) / 2) := by
    have hlog : δ ≤ Real.log ((α + η) / (α + 7 * η / 8)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hnum_pos : 0 < α + 7 * η / 8 := by linarith [hα.1]
    have hden_pos : 0 < α + η := by linarith [hα.1]
    have hle1 : Real.exp (-(c + δ) / 2) = Real.exp (-c / 2) * Real.exp (-δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hle2 : (α + 7 * η / 8) / (α + η) ≤ Real.exp (-δ / 2) := by
      have h1 : δ / 2 ≤ δ := by linarith
      have h2 : Real.exp (-δ) ≤ Real.exp (-δ / 2) := Real.exp_le_exp.mpr (by linarith)
      have h3 : (α + 7 * η / 8) / (α + η) ≤ Real.exp (-δ) := by
        rw [Real.exp_neg, ← inv_div]
        refine inv_anti₀ (Real.exp_pos δ) ?_
        rw [← Real.exp_log (div_pos hden_pos hnum_pos)]
        exact Real.exp_le_exp.mpr hlog
      exact h3.trans h2
    rw [hle1]
    have h4 : α + 7 * η / 8 ≤ Real.exp (-c / 2) * Real.exp (-δ / 2) := by
      calc α + 7 * η / 8 = (α + η) * ((α + 7 * η / 8) / (α + η)) := by field_simp [hden_pos.ne']
        _ ≤ Real.exp (-c / 2) * Real.exp (-δ / 2) :=
            mul_le_mul hexp_ge hle2 (div_nonneg hnum_pos.le hden_pos.le) (Real.exp_nonneg _)
    linarith
  have hδ_chi1 : 1 / 2 * α - η / 16 ≤ 1 / 2 * μ₁.real {x : ℝ | c + δ < x ^ 2} := by
    have hle : δ / Real.sqrt c ≤ η / 8 := by
      have h1 : δ ≤ (η / 8) * Real.sqrt c := (min_le_right _ _).trans (min_le_right _ _)
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hc_pos)).mpr h1
    have hdiff := gaussianReal_sq_Ioc_le hc_pos hδ_pos
    rw [hchi1_gt] at hdiff
    linarith
  let R : ℝ := max 1 (8 / Real.sqrt η)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_tail : ∀ {n : ℕ}, 1 ≤ n → P₀.real {ω | R ≤ ‖scaledSumU n ω‖} ≤ η / 16 := fun hn ↦ by
    refine (rankZero_U_norm_tail hn hR_pos).trans ?_
    have hR2 : 64 / η ≤ R ^ 2 := by
      have h1 : 8 / Real.sqrt η ≤ R := le_max_right _ _
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, Real.sq_sqrt hη_pos.le] at h2
      linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by norm_num : (0 : ℝ) < 16)]
    have h3 : 64 ≤ R ^ 2 * η := (div_le_iff₀ hη_pos).mp hR2
    linarith
  let ε_M : ℝ := min (1 / 4) (δ / (36 * (c + 1)))
  have hεM_pos : 0 < ε_M := lt_min (by norm_num) (by positivity)
  have hεM_le : ε_M ≤ 1 / 4 := min_le_left _ _
  have hεM_c : 9 * ε_M * (c + δ / 4) ≤ δ / 4 := by
    have h1 : ε_M ≤ δ / (36 * (c + 1)) := min_le_right _ _
    have h2 : c + δ / 4 ≤ c + 1 := by linarith
    have hc1_ne : (c + 1 : ℝ) ≠ 0 := by positivity
    have h3 : 9 * ε_M ≤ δ / (4 * (c + 1)) := by
      calc 9 * ε_M ≤ 9 * (δ / (36 * (c + 1))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = δ / (4 * (c + 1)) := by field_simp [hc1_ne]; ring
    calc 9 * ε_M * (c + δ / 4) ≤ (δ / (4 * (c + 1))) * (c + 1) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = δ / 4 := by field_simp [hc1_ne]
  obtain ⟨C₂, hC₂_pos, hC₂_bound⟩ := sampleSecondMom_chebyshev_bound
  have hN_det : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * R ≤ 1 / 4 ∧
      2 * R + Real.sqrt (7 * (c + 1)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧
      20 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε_M ∧
      2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) ≤ δ / 4 ∧
      2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
        (R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + R ^ 4 / 16 * (n : ℝ)⁻¹) ≤ δ / 2 ∧
      C₂ / ((n : ℝ) * ε_M ^ 2) ≤ η / 16 := by
    have ht1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * R) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        tendsto_natCast_atTop_atTop).mul_const R
    have ht2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
    have ht3 : Tendsto (fun n : ℕ ↦
        20 * (n : ℝ) ^ (-(1 / 4 : ℝ)) + 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ 20 * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
          tendsto_natCast_atTop_atTop).const_mul 20
      have hb : Tendsto (fun n : ℕ ↦ 24 * R * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (24 * R)
      simpa using ha.add hb
    have ht4 : Tendsto (fun n : ℕ ↦ 2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul (2 * R ^ 2)
    have ht5 : Tendsto (fun n : ℕ ↦
        2 * R ^ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) +
          (R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) + R ^ 4 / 16 * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
      have ha : Tendsto (fun n : ℕ ↦ R ^ 3 / 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul (R ^ 3 / 2)
        rw [mul_zero] at h; exact h
      have hb : Tendsto (fun n : ℕ ↦ R ^ 4 / 16 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (R ^ 4 / 16)
        rw [mul_zero] at h; exact h
      have hsum := ht4.add (ha.add hb)
      rw [add_zero, add_zero] at hsum; exact hsum
    have ht6 : Tendsto (fun n : ℕ ↦ C₂ / ((n : ℝ) * ε_M ^ 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun n : ℕ ↦ (C₂ / ε_M ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        have h' := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (C₂ / ε_M ^ 2)
        rw [mul_zero] at h'; exact h'
      exact h.congr fun n ↦ by ring
    exact (Filter.eventually_ge_atTop 1).and
      ((ht1.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and
        ((ht2.eventually (Filter.eventually_ge_atTop (2 * R + Real.sqrt (7 * (c + 1))))).and
          ((ht3.eventually (ge_mem_nhds hεM_pos)).and
            ((ht4.eventually (ge_mem_nhds (by positivity : 0 < δ / 4))).and
              ((ht5.eventually (ge_mem_nhds (by positivity : 0 < δ / 2))).and
                (ht6.eventually (ge_mem_nhds (by positivity : 0 < η / 16))))))))
  have hev : ∀ᶠ n : ℕ in atTop,
      α + η / 8 ≤ P₀.real {ω : GaussSeqSpace |
        (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
          (1 - α) < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
            (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω} := by
    refine hN_det.mono fun n ⟨hn1, hR_z, hn_q, hε_om, hδ_18, hδ_tot, hM_tail⟩ ↦ ?_
    let Apos : Set GaussSeqSpace :=
      {ω | 0 < scaledSumU n ω 0 ∧ c + δ < (scaledSumU n ω 0) ^ 2 + (scaledSumU n ω 1) ^ 2}
    let Aneg : Set GaussSeqSpace :=
      {ω | scaledSumU n ω 0 < 0 ∧ c + δ < (scaledSumU n ω 1) ^ 2}
    let B : Set GaussSeqSpace :=
      {ω | R ≤ ‖scaledSumU n ω‖} ∪ {ω | ε_M ≤ ‖sampleSecondMom 0 n ω - 1‖}
    have hdisj : Disjoint Apos Aneg :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1 h2.1
    have hApos_meas : P₀.real Apos = 1 / 2 * Real.exp (-(c + δ) / 2) :=
      rankZero_U_pos_chiSq2_tail hn1 (by positivity)
    have hAneg_meas : P₀.real Aneg = 1 / 2 * μ₁.real {x : ℝ | c + δ < x ^ 2} :=
      rankZero_U_neg_chiSq1_tail hn1 (c + δ)
    have hm_U : Measurable (scaledSumU n) := measurable_pi_iff.mpr fun i ↦ measurable_const.mul
      (Finset.measurable_sum _ fun t' _ ↦ (measurable_pi_apply i).comp (measurable_pi_apply t'))
    have hAneg_measSet : MeasurableSet Aneg :=
      (measurableSet_lt ((measurable_pi_apply 0).comp hm_U) measurable_const).inter
        (measurableSet_lt measurable_const (((measurable_pi_apply 1).comp hm_U).pow_const 2))
    have hA_union : α + η / 4 ≤ P₀.real (Apos ∪ Aneg) := by
      rw [measureReal_union hdisj hAneg_measSet, hApos_meas, hAneg_meas]
      linarith
    have hB_meas : P₀.real B ≤ η / 8 := by
      have h1 : P₀.real {ω | R ≤ ‖scaledSumU n ω‖} ≤ η / 16 := hR_tail hn1
      have h2 : P₀.real {ω | ε_M ≤ ‖sampleSecondMom 0 n ω - 1‖} ≤ η / 16 :=
        (hC₂_bound 0 hn1 hεM_pos).trans hM_tail
      exact (measureReal_union_le _ _).trans (by linarith)
    have hdiff_ge : α + η / 8 ≤ P₀.real ((Apos ∪ Aneg) \ B) := by
      have hcov : Apos ∪ Aneg ⊆ ((Apos ∪ Aneg) \ B) ∪ B := fun ω hω ↦
        if hB : ω ∈ B then Or.inr hB else Or.inl ⟨hω, hB⟩
      have h1 := (measureReal_mono hcov (measure_ne_top P₀ _)).trans (measureReal_union_le _ _)
      linarith
    have hq_eq : (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
        (1 - α) = (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α) := by norm_num
    have hsub_rej : (Apos ∪ Aneg) \ B ⊆ {ω : GaussSeqSpace |
        (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
          (1 - α) < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
            (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω} := by
      intro ω ⟨hA, hnotB⟩
      simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnotB
      have hlt := rankZero_subsetARStat_gt_of_good_event hc_pos hδ_pos hδ1 hεM_le hεM_c
        hn1 hR_z hn_q hε_om hδ_18 hδ_tot hnotB.1 hnotB.2 hA
      change (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
        (1 - α) < _
      rwa [hq_eq]
    exact hdiff_ge.trans (measureReal_mono hsub_rej (measure_ne_top _ _))
  rw [asymptoticSize_def]
  have hfreq : ∃ᶠ n : ℕ in atTop,
      α + η / 8 ≤ ⨆ _ : Unit, P₀.real {ω : GaussSeqSpace |
        (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
          (1 - α) < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
            (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω} := by
    rw [Filter.frequently_atTop]; obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev; intro N
    refine ⟨max N N₀, le_max_left N N₀, ?_⟩
    rw [ciSup_unique]; exact hN₀ (max N N₀) (le_max_right N N₀)
  have hbnd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      ⨆ _ : Unit, P₀.real {ω : GaussSeqSpace |
        (TauCeti.Probability.chiSquaredMeasure (((2 : ℕ) : ℝ) - ((1 : ℕ) : ℝ))).quantile
          (1 - α) < subsetARStat rankZeroTheta truncatedKernel (fun _ ↦ 1)
            (fun _ t β γ ω' ↦ fixedPolyMoment (ω' t) β γ) n 0 ω}) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ by
      rw [ciSup_unique]; exact MeasureTheory.measureReal_le_one)⟩
  exact lt_of_lt_of_le (by linarith : α < α + η / 8)
    (Filter.le_limsup_of_frequently_le hfreq hbnd)

/-- Genuine `d = 2, d_β = 1, d_γ = 1` unidentified (`r = 0 < d_γ = 1`) model on `GaussSeqSpace`
with a single fixed polynomial moment `fixedPolyMoment` and stationary tight Gaussian double array
`doubleArrayEval` satisfying `IsStandardHACKernel`, `IsUniformSubsetARModel`,
`IsAsympTightSequence` (for both `doubleArrayEval` and `stackedScoreSum`), `HoldsNullMomentCond`,
`HoldsOmegaConv`, `HoldsJacConv`, `HoldsLambdaConv`, `HoldsJointCLT`, and `piGamma = 0`, yet
exhibiting strict asymptotic over-rejection `asymptoticSize > α` at every nominal level
`α ∈ (0, 1)`. -/
theorem subsetARStat_overrejection_rankZero_witness :
    let P : ℕ → Measure GaussSeqSpace := fun _ ↦ gaussSeqMeasure 0
    let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
      fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ
    let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
      fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ
    let β₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let γ₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
    let subseq : ℕ → ℕ := fun m ↦ m + 1
    let ΩLim : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ 1
    IsStandardHACKernel truncatedKernel ∧
      IsUniformSubsetARModel (fun _ : Unit ↦ P) rankZeroTheta truncatedKernel (fun _ ↦ 1)
        (fun _ ↦ doubleArrayEval) fixedPolyMoment fixedPolyMomentJac (fun _ ↦ β₀) (fun _ ↦ γ₀) ∧
      IsAsympTightSequence P (fun _ ω t ↦ ω t) ∧
      IsAsympTightSequence P (fun n ω ↦ stackedScoreSum P g_d gJac_d β₀ γ₀ n ω) ∧
      HoldsNullMomentCond P rankZeroTheta g_d gJac_d β₀ γ₀ subseq 0 0 ∧
      HoldsOmegaConv P rankZeroTheta truncatedKernel (fun _ ↦ 1) g_d β₀ γ₀ subseq 0 0 ΩLim ∧
      HoldsJacConv P gJac_d β₀ γ₀ subseq 0 ∧
      HoldsLambdaConv P truncatedKernel (fun _ ↦ 1) g_d gJac_d β₀ γ₀ subseq 0 ∧
      HoldsJointCLT P g_d gJac_d β₀ γ₀ subseq (fun _ ↦ 1) 1 ∧
      (∀ n : ℕ, 1 ≤ n → piGamma (P n) gJac_d β₀ γ₀ n = 0) ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1,
        α < asymptoticSize (fun _ : Unit ↦ P) rankZeroTheta truncatedKernel (fun _ ↦ 1)
          (fun _ _ t β γ ω ↦ fixedPolyMoment (ω t) β γ) (fun _ ↦ β₀) α := by
  let μ : Measure GaussSeqSpace := gaussSeqMeasure 0
  let P : ℕ → Measure GaussSeqSpace := fun _ ↦ μ
  let g_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Fin 2 → ℝ :=
    fun _ t β γ ω ↦ fixedPolyMoment (ω t) β γ
  let gJac_d : ℕ → ℕ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → GaussSeqSpace → Matrix (Fin 2) (Fin 1) ℝ :=
    fun _ t β γ ω ↦ fixedPolyMomentJac (ω t) β γ
  have hsub_mono : StrictMono (fun m : ℕ ↦ m + 1) := fun _ _ h ↦ Nat.add_lt_add_right h 1
  obtain ⟨hnull, hOmega, hjac, hLambda, hclt⟩ :=
    fixedPoly_isSubseqLimitPoint (fun _ ↦ 0) (fun _ ↦ by norm_num) 0 _ hsub_mono tendsto_const_nhds
  have hmean0 : meanJacMatrix 0 = 0 := by
    ext i j; rw [Subsingleton.elim j 0]; fin_cases i <;> simp [meanJacMatrix_def]
  rw [hmean0] at hjac
  have htight_chi : IsAsympTightSequence P (fun _ ω t ↦ ω t) :=
    gaussSeqMeasure_tight P (fun _ ↦ Or.inl rfl)
  have htight_S : IsAsympTightSequence P
      (fun n ω ↦ stackedScoreSum P g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n ω) := by
    let E := EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))
    have hX0 : stackedScoreSum P g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) 0 = fun _ ↦ 0 := by
      ext ω idx; simp [stackedScoreSum_def]
    have hmeas : ∀ n : ℕ, Measurable (stackedScoreSum P g_d gJac_d (fun _ ↦ 0) (fun _ ↦ 0) n) :=
      fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [hX0]; exact measurable_const
        · exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun idx ↦ by
            refine measurable_const.mul (Finset.measurable_sum _ fun t _ ↦ ?_)
            rcases idx with i | ⟨j, i⟩
            · exact (measurable_pi_apply i).comp
                ((fixedPoly_measurable_and_memLp 0 n t).1.1 0)
            · exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
                ((fixedPoly_measurable_and_memLp 0 n t).1.2))).sub measurable_const)
    refine ⟨hmeas, ((MeasureTheory.isTightMeasureSet_singleton (μ := Measure.dirac (0 : E))).union
        (MeasureTheory.isTightMeasureSet_singleton (μ := stdGaussian E))).subset ?_⟩
    rintro ν ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · left; simp [P, hX0]
    · right; simpa [P, μ] using (hasLaw_stackedScoreSum_fixedPoly (fun _ ↦ 0) hn).map_eq
  exact ⟨truncatedKernel_isStandardHACKernel, fixedPoly_isUniformSubsetARModel (by norm_num),
    htight_chi, htight_S, hnull, hOmega, hjac, hLambda, hclt,
    fun n hn ↦ (piGamma_fixedPoly_eq 0 hn).trans hmean0,
    fun _ hα ↦ rankZero_asymptoticSize_gt hα⟩

end RankZeroOverRejection

end Papers.arxiv_2507_01167
