module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Khartov, "Denseness in total
   variation and the class of rational-infinitely divisible distributions", arXiv:2510.24219,
   https://arxiv.org/abs/2510.24219. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_24219.DiscreteGeneralCriterion
public import Papers.arxiv_2510_24219.MainTools

import PaperLib.Probability.LevyProcess.QuasiInfinitelyDivisibleExt
import Mathlib.Analysis.Real.Cardinality
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Negative Results on Denseness in Total Variation for Rational-Infinitely Divisible Laws

Formalizes Section 4 ("The 'negative' results") of Khartov (`arXiv:2510.24219`) under standard
Lean axioms:

1. `th_DiscreteTV` (`\label{th_DiscreteTV}`): `RIDdisc` is not dense in variation in `DFdiscNL`.
2. `co_th_DiscreteTV` (unlabelled corollary after `\label{th_DiscreteTV}`): `RIDdiscNL` is not
   dense in variation in `DFdiscNL`.
3. `th_QFdNL` (`\label{th_QFdNL}`): `RID` is not dense in variation in `DFdiscNL`.
4. `th_QF` (`\label{th_QF}`): `RID` is not dense in variation in `DF`.

## Source correspondence

- `arXiv:2510.24219v2`, `\label{th_DiscreteTV}` (`DensenessQ_Arxiv_v2.tex`): `th_DiscreteTV`.
- `arXiv:2510.24219v2`, unlabelled corollary after `\label{th_DiscreteTV}`
  (`DensenessQ_Arxiv_v2.tex`):
  `co_th_DiscreteTV`.
- `arXiv:2510.24219v2`, `\label{th_QFdNL}` (`DensenessQ_Arxiv_v2.tex`): `th_QFdNL`.
- `arXiv:2510.24219v2`, `\label{th_QF}` (`DensenessQ_Arxiv_v2.tex`): `th_QF`.
-/

public section

namespace Papers.arxiv_2510_24219

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal

/-! ### Part 1: Discrete-plus-continuous decomposition of an arbitrary distribution function -/

private lemma countable_atom_set (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    {x : ℝ | 0 < μ {x}}.Countable := by
  let A : ℕ → Set ℝ := fun n ↦ {x : ℝ | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ {x}}
  have hsub : {x : ℝ | 0 < μ {x}} ⊆ ⋃ n : ℕ, A n := by
    intro x (hx : 0 < μ {x})
    have hx_real : 0 < μ.real {x} :=
      ENNReal.toReal_pos hx.ne' (measure_ne_top μ {x})
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / μ.real {x})
    have hn1 : 1 / μ.real {x} ≤ (n : ℝ) + 1 := hn.le.trans (by linarith)
    have hle_real : 1 / ((n : ℝ) + 1) ≤ μ.real {x} :=
      (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hx_real).mp hn1 |>.trans_eq (mul_comm _ _))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    exact (ENNReal.ofReal_le_ofReal hle_real).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top μ {x}))
  have hA_fin : ∀ n : ℕ, (A n).Finite := fun n ↦ by
    by_contra hinf
    obtain ⟨F_fin, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
    have hdisj : Set.Pairwise (F_fin : Set ℝ) fun x y ↦ Disjoint ({x} : Set ℝ) {y} :=
      fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy
    have hmeas_sum : (∑ x ∈ F_fin, μ {x}) = μ (⋃ x ∈ F_fin, ({x} : Set ℝ)) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _).symm
    have hle_one : (∑ x ∈ F_fin, ENNReal.ofReal (1 / ((n : ℝ) + 1))) ≤ 1 := by
      calc (∑ x ∈ F_fin, ENNReal.ofReal (1 / ((n : ℝ) + 1)))
          ≤ ∑ x ∈ F_fin, μ {x} := Finset.sum_le_sum fun x hx ↦ hF_sub hx
        _ = μ (⋃ x ∈ F_fin, ({x} : Set ℝ)) := hmeas_sum
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    rw [Finset.sum_const, hF_card, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast (n + 2),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle_one
    have hgt : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      push_cast; linarith
    linarith
  exact (countable_iUnion fun n ↦ (hA_fin n).countable).mono hsub

/-- Every distribution function `G ∈ DF` decomposes as `G = c_d * F_d + (1 - c_d) * F_c` with
`c_d ∈ [0, 1]`, `F_d ∈ DFdisc`, and `F_c ∈ DFcont`. -/
theorem exists_disc_cont_decomp_of_mem_DF {G : ℝ → ℝ} (hG : G ∈ DF) :
    ∃ c_d ∈ Icc (0 : ℝ) 1, ∃ F_d ∈ DFdisc, ∃ F_c ∈ DFcont,
      ∀ x : ℝ, G x = c_d * F_d x + (1 - c_d) * F_c x := by
  let μ := cdfMeasure G
  let S : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hS_cnt : S.Countable := countable_atom_set μ
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  let c_d : ℝ := μ.real S
  have hc_nn : 0 ≤ c_d := measureReal_nonneg
  have hc_le : c_d ≤ 1 := by
    have h := measureReal_mono (subset_univ S) (μ := μ)
    simpa [c_d, measureReal_def] using h
  have hc_mem : c_d ∈ Icc (0 : ℝ) 1 := ⟨hc_nn, hc_le⟩
  have h1_sub : 1 - c_d = μ.real Sᶜ := by
    have hunion : μ.real S + μ.real Sᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hS_meas.compl, union_compl_self,
        measureReal_def, measure_univ, ENNReal.toReal_one]
    dsimp only [c_d]; linarith
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hμS : μ S = 0 := by
      have h0 : (μ S).toReal = 0 := hc0.symm
      exact (ENNReal.toReal_eq_zero_iff (μ S)).mp h0 |>.resolve_right (measure_ne_top μ S)
    have hns : NullSingletonClass μ := ⟨fun x ↦ by
      by_contra hx_ne
      have hx_mem : x ∈ S := pos_iff_ne_zero.mpr hx_ne
      have hle : μ {x} ≤ μ S := measure_mono (singleton_subset_iff.mpr hx_mem)
      exact hx_ne (le_zero_iff.mp (hμS ▸ hle))⟩
    have hG_cont : G ∈ DFcont := (mem_DFcont_iff_nullSingletonClass hG).mpr hns
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, diracCdf 0, diracCdf_mem_DFdisc 0, G, hG_cont, fun x ↦ ?_⟩
    ring
  · rcases eq_or_lt_of_le hc_le with hc1 | hc_lt1
    · have hSc_real : μ.real Sᶜ = 0 := by linarith [h1_sub, hc1]
      have hμSc : μ Sᶜ = 0 :=
        (ENNReal.toReal_eq_zero_iff (μ Sᶜ)).mp hSc_real |>.resolve_right (measure_ne_top μ Sᶜ)
      have hG_disc : G ∈ DFdisc := mem_DFdisc_iff.mpr ⟨hG, S, hS_cnt, hμSc⟩
      let B : ℝ → ℝ := cdf (continuousBernoulliMeasure (1 / 2))
      let : IsProbabilityMeasure (continuousBernoulliMeasure (1 / 2)) :=
        isProbabilityMeasure_continuousBernoulliMeasure (by norm_num)
      have hB_abs : B ∈ DFabs := mem_DFabs_iff.mpr ⟨cdf_mem_DF _, by
        rw [cdfMeasure_cdf, continuousBernoulliMeasure_def]
        exact withDensity_absolutelyContinuous _ _⟩
      refine ⟨1, ⟨zero_le_one, le_rfl⟩, G, hG_disc, B, DFabs_subset_DFcont hB_abs, fun x ↦ ?_⟩
      ring
    · have hμS_ne0 : μ S ≠ 0 := fun h0 ↦ by simp [c_d, measureReal_def, h0] at hc_pos
      have hSc_pos : 0 < μ.real Sᶜ := by linarith [h1_sub, hc_lt1]
      have hμSc_ne0 : μ Sᶜ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hSc_pos
      let ν_d : Measure ℝ := (μ S)⁻¹ • μ.restrict S
      let ν_c : Measure ℝ := (μ Sᶜ)⁻¹ • μ.restrict Sᶜ
      have : IsProbabilityMeasure ν_d := ⟨by
        simp [ν_d, ENNReal.inv_mul_cancel hμS_ne0 (measure_ne_top μ S)]⟩
      have : IsProbabilityMeasure ν_c := ⟨by
        simp [ν_c, ENNReal.inv_mul_cancel hμSc_ne0 (measure_ne_top μ Sᶜ)]⟩
      let F_d : ℝ → ℝ := cdf ν_d
      let F_c : ℝ → ℝ := cdf ν_c
      have hFd_disc : F_d ∈ DFdisc := by
        refine mem_DFdisc_iff.mpr ⟨cdf_mem_DF ν_d, S, hS_cnt, ?_⟩
        rw [cdfMeasure_cdf, smul_apply, Measure.restrict_apply hS_meas.compl,
          compl_inter_self, measure_empty, smul_zero]
      have hFc_cont : F_c ∈ DFcont := by
        refine (mem_DFcont_iff_nullSingletonClass (cdf_mem_DF ν_c)).mpr ⟨fun x ↦ ?_⟩
        rw [cdfMeasure_cdf, smul_apply,
          Measure.restrict_apply (measurableSet_singleton x)]
        by_cases hx : x ∈ S
        · have hempty : ({x} : Set ℝ) ∩ Sᶜ = ∅ := by ext y; simp [hx]
          rw [hempty, measure_empty, smul_zero]
        · have hsub : ({x} : Set ℝ) ∩ Sᶜ ⊆ {x} := inter_subset_left
          have h0 : μ {x} = 0 := le_zero_iff.mp (not_lt.mp hx)
          rw [measure_mono_null hsub h0, smul_zero]
      refine ⟨c_d, hc_mem, F_d, hFd_disc, F_c, hFc_cont, fun x ↦ ?_⟩
      have hFd_x : F_d x = c_d⁻¹ * μ.real (Iic x ∩ S) := by
        rw [show F_d x = ν_d.real (Iic x) from cdf_eq_real ν_d x]
        simp only [ν_d, measureReal_def, smul_apply,
          Measure.restrict_apply measurableSet_Iic, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv, c_d]
      have hFc_x : F_c x = (1 - c_d)⁻¹ * μ.real (Iic x \ S) := by
        rw [show F_c x = ν_c.real (Iic x) from cdf_eq_real ν_c x, h1_sub]
        simp only [ν_c, measureReal_def, smul_apply,
          Measure.restrict_apply measurableSet_Iic, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_inv]
        rfl
      have hsplit_x : μ.real (Iic x ∩ S) + μ.real (Iic x \ S) = μ.real (Iic x) := by
        rw [← measureReal_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          (measurableSet_Iic.diff hS_meas), inter_union_sdiff]
      rw [apply_eq_cdfMeasure_real_Iic hG x, show cdfMeasure G = μ from rfl, hFd_x, hFc_x,
        ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul,
        ← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr hc_lt1).ne', one_mul, hsplit_x]

/-! ### Part 2: Carrier-parametrized atomic decomposition and three-point counterexample -/

private lemma carrier_cdfMeasure_decomp {H : ℝ → ℝ} {S : Set ℝ} (hS_cnt : S.Countable)
    (hS_null : cdfMeasure H Sᶜ = 0) :
    HasSum (fun i : S ↦ (cdfMeasure H).real {i.1}) 1 ∧
      cdfMeasure H = Measure.sum (fun i : S ↦
        ENNReal.ofReal ((cdfMeasure H).real {i.1}) • Measure.dirac i.1) ∧
      ∀ t : ℝ, cdfCharFun H t = ∑' i : S,
        (((cdfMeasure H).real {i.1} : ℝ) : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ)) := by
  let : Countable S := hS_cnt.to_subtype
  let μ := cdfMeasure H
  have hdisj : Pairwise fun i j : S ↦ Disjoint ({i.1} : Set ℝ) ({j.1} : Set ℝ) :=
    fun _ _ hij ↦ disjoint_singleton.mpr (Subtype.val_injective.ne hij)
  have hmeas_eq : ∀ E : Set ℝ, MeasurableSet E →
      μ E = ∑' i : S, ENNReal.ofReal (μ.real {i.1}) * Measure.dirac i.1 E := by
    intro E hE
    have hES : μ E = μ (E ∩ S) := by
      have hdiff : μ (E \ S) = 0 := measure_mono_null (sdiff_subset_compl E S) hS_null
      rw [← measure_inter_add_sdiff E hS_cnt.measurableSet, hdiff, add_zero]
    have hunion : E ∩ S = ⋃ i : S, E ∩ {i.1} := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, mem_singleton_iff, Subtype.exists]
      exact ⟨fun ⟨hxE, hxS⟩ ↦ ⟨x, hxS, hxE, rfl⟩, fun ⟨_, hyS, hxE, hxy⟩ ↦ ⟨hxE, hxy ▸ hyS⟩⟩
    have hdisj_E : Pairwise fun i j : S ↦ Disjoint (E ∩ {i.1}) (E ∩ {j.1}) :=
      fun _ _ hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right
    rw [hES, hunion, measure_iUnion hdisj_E (fun _ ↦ hE.inter (measurableSet_singleton _))]
    refine tsum_congr fun i ↦ ?_
    by_cases hxi : i.1 ∈ E
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hxi), Measure.dirac_apply' _ hE,
        indicator_of_mem hxi, Pi.one_apply, mul_one, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · rw [inter_singleton_eq_empty.mpr hxi, measure_empty, Measure.dirac_apply' _ hE,
        indicator_of_notMem hxi, mul_zero]
  have hmu_sum :
      μ = Measure.sum (fun i : S ↦ ENNReal.ofReal (μ.real {i.1}) • Measure.dirac i.1) := by
    ext E hE
    rw [hmeas_eq E hE, Measure.sum_apply _ hE]
    simp only [smul_apply, smul_eq_mul]
  have htsum_enn : (∑' i : S, μ {i.1}) = 1 := by
    have huniv := hmeas_eq univ MeasurableSet.univ
    rw [measure_univ] at huniv
    refine (tsum_congr fun i ↦ ?_).trans huniv.symm
    rw [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hsum_real : Summable (fun i : S ↦ μ.real {i.1}) := by
    simpa [Measure.real] using ENNReal.summable_toReal (f := fun i : S ↦ μ {i.1})
      (by rw [htsum_enn]; exact ENNReal.one_ne_top)
  have htsum_real : (∑' i : S, μ.real {i.1}) = 1 := by
    simp only [Measure.real]
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _), htsum_enn, ENNReal.toReal_one]
  refine ⟨htsum_real ▸ hsum_real.hasSum, hmu_sum, fun t ↦ ?_⟩
  have hint_char : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ ↦ by rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [hmu_sum] at hint_char
  conv_lhs =>
    rw [cdfCharFun_apply, show cdfMeasure H = μ from rfl, charFun_apply_real, hmu_sum,
      integral_sum_measure hint_char]
  refine tsum_congr fun i ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal measureReal_nonneg,
    Complex.real_smul]
  exact congrArg _ (congrArg Complex.exp (by ring))

private lemma exists_pos_not_ratCast : ∃ α : ℝ, 0 < α ∧ ∀ q : ℚ, α ≠ (q : ℝ) := by
  have hne : ((range (Rat.cast : ℚ → ℝ))ᶜ : Set ℝ).Nonempty :=
    nonempty_compl.mpr fun hall ↦ Cardinal.not_countable_real (hall ▸ countable_range _)
  obtain ⟨x, hx⟩ := hne
  have hx0 : x ≠ 0 := fun h0 ↦ hx ⟨0, by simp [h0]⟩
  refine ⟨|x|, abs_pos.mpr hx0, fun q hq ↦ ?_⟩
  rcases abs_cases x with ⟨habs, _⟩ | ⟨habs, _⟩
  · exact hx ⟨q, by linarith⟩
  · exact hx ⟨-q, by push_cast; linarith⟩

private lemma linearIndependent_one_irrat {α : ℝ} (hα : ∀ q : ℚ, α ≠ (q : ℝ)) :
    LinearIndependent ℚ (fun j : Fin 2 ↦ if j.1 = 0 then (1 : ℝ) else α) := by
  rw [Fintype.linearIndependent_iff]
  intro r hr
  rw [Fin.sum_univ_two] at hr
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero, Rat.smul_def, mul_one] at hr
  have hr1 : r 1 = 0 := by
    by_contra h1
    have h1r : (r 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    refine hα (-r 0 / r 1) ?_
    push_cast
    rw [eq_div_iff h1r]
    linarith
  have hr0 : r 0 = 0 := by
    have h0r : (r 0 : ℝ) = 0 := by simpa [hr1] using hr
    exact Rat.cast_eq_zero.mp h0r
  intro j
  match j with
  | ⟨0, _⟩ => exact hr0
  | ⟨1, _⟩ => exact hr1

private lemma cdfSupp_diracCdf_eq (γ : ℝ) : cdfSupp (diracCdf γ) = {γ} := by
  rw [cdfSupp_eq_support_cdfMeasure (diracCdf_mem_DF γ), cdfMeasure_diracCdf,
    Measure.support_dirac, isClosed_singleton.closure_eq]

private noncomputable def threePointCdf (α : ℝ) (x : ℝ) : ℝ :=
  (1 / 3 : ℝ) * diracCdf 1 x +
    (1 - 1 / 3 : ℝ) * ((1 / 2 : ℝ) * diracCdf α x + (1 - 1 / 2 : ℝ) * diracCdf (1 + α) x)

private lemma threePointCdf_mem_DF (α : ℝ) : threePointCdf α ∈ DF :=
  convexComb_mem_DF (diracCdf_mem_DF 1)
    (convexComb_mem_DF (diracCdf_mem_DF α) (diracCdf_mem_DF (1 + α)) (by norm_num))
    (by norm_num)

private lemma cdfSupp_threePointCdf (α : ℝ) :
    cdfSupp (threePointCdf α) = ({1, α, 1 + α} : Set ℝ) := by
  unfold threePointCdf
  rw [cdfSupp_convexComb (diracCdf_mem_DF 1)
      (convexComb_mem_DF (diracCdf_mem_DF α) (diracCdf_mem_DF (1 + α)) (by norm_num))
      (by norm_num) (by norm_num),
    cdfSupp_convexComb (diracCdf_mem_DF α) (diracCdf_mem_DF (1 + α)) (by norm_num) (by norm_num),
    cdfSupp_diracCdf_eq, cdfSupp_diracCdf_eq, cdfSupp_diracCdf_eq]
  ext y; simp only [mem_union, mem_insert_iff, mem_singleton_iff]

private lemma cdfMeasure_threePointCdf (α : ℝ) :
    cdfMeasure (threePointCdf α) =
      ENNReal.ofReal (1 / 3) • Measure.dirac 1 +
        ENNReal.ofReal (1 / 3) • Measure.dirac α +
        ENNReal.ofReal (1 / 3) • Measure.dirac (1 + α) := by
  unfold threePointCdf
  rw [cdfMeasure_convexComb (diracCdf_mem_DF 1)
      (convexComb_mem_DF (diracCdf_mem_DF α) (diracCdf_mem_DF (1 + α)) (by norm_num))
      (by norm_num),
    cdfMeasure_convexComb (diracCdf_mem_DF α) (diracCdf_mem_DF (1 + α)) (by norm_num),
    cdfMeasure_diracCdf, cdfMeasure_diracCdf, cdfMeasure_diracCdf, smul_add, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num [add_assoc]

private lemma threePointCdf_mem_DFdiscNL {α : ℝ} (hα : ∀ q : ℚ, α ≠ (q : ℝ)) :
    threePointCdf α ∈ DFdiscNL := by
  have hF_df := threePointCdf_mem_DF α
  have hsupp := cdfSupp_threePointCdf α
  have hcnt : ({1, α, 1 + α} : Set ℝ).Countable := by simp
  have hF_disc : threePointCdf α ∈ DFdisc := by
    refine mem_DFdisc_iff.mpr ⟨hF_df, {1, α, 1 + α}, hcnt, ?_⟩
    rw [← hsupp]
    exact cdfMeasure_compl_cdfSupp hF_df
  refine mem_DFdiscNL_iff.mpr ⟨hF_disc, fun hlat ↦ ?_⟩
  obtain ⟨_, a, b, _, hsub⟩ := mem_DFdiscLat_iff.mp hlat
  rw [hsupp] at hsub
  obtain ⟨k₁, hk₁⟩ := hsub (by simp : (1 : ℝ) ∈ ({1, α, 1 + α} : Set ℝ))
  obtain ⟨k₂, hk₂⟩ := hsub (by simp : α ∈ ({1, α, 1 + α} : Set ℝ))
  obtain ⟨k₃, hk₃⟩ := hsub (by simp : 1 + α ∈ ({1, α, 1 + α} : Set ℝ))
  have h1 : b * ((k₃ - k₂ : ℤ) : ℝ) = 1 := by push_cast; linarith
  have hα_eq : b * ((k₃ - k₁ : ℤ) : ℝ) = α := by push_cast; linarith
  have hk_ne : ((k₃ - k₂ : ℤ) : ℝ) ≠ 0 :=
    fun h0 ↦ by rw [h0, mul_zero] at h1; exact zero_ne_one h1
  refine hα (((k₃ - k₁ : ℤ) : ℚ) / ((k₃ - k₂ : ℤ) : ℚ)) ?_
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hk_ne]
  calc α * ((k₃ - k₂ : ℤ) : ℝ)
      = (b * ((k₃ - k₁ : ℤ) : ℝ)) * ((k₃ - k₂ : ℤ) : ℝ) := by rw [hα_eq]
    _ = (b * ((k₃ - k₂ : ℤ) : ℝ)) * ((k₃ - k₁ : ℤ) : ℝ) := by ring
    _ = ((k₃ - k₁ : ℤ) : ℝ) := by rw [h1, one_mul]

private lemma norm_cexp_I_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Quantitative separation for Khartov's three-point non-lattice law: every `G ∈ RIDdisc` has
total-variation distance at least `1 / 3` from `threePointCdf α` whenever `α > 0` is irrational. -/
private lemma one_third_le_totalVar_sub_threePointCdf {α : ℝ} (hα_pos : 0 < α)
    (hα_irrat : ∀ q : ℚ, α ≠ (q : ℝ)) {G : ℝ → ℝ} (hG : G ∈ RIDdisc) :
    (1 / 3 : ℝ) ≤ totalVar (G - threePointCdf α) := by
  by_contra! htv_lt
  obtain ⟨hG_rid, hG_disc⟩ := mem_RIDdisc_iff.mp hG
  obtain ⟨hG_df, S_G, hSG_cnt, hSG_null⟩ := mem_DFdisc_iff.mp hG_disc
  have hF_df : threePointCdf α ∈ DF := threePointCdf_mem_DF α
  have hα_ne1 : α ≠ 1 := fun h ↦ hα_irrat 1 (by simpa using h)
  have h1_ne_add : (1 : ℝ) ≠ 1 + α := by linarith
  have hα_ne_add : α ≠ 1 + α := by linarith
  obtain ⟨μ₀, hμ₀_pos, hG_ge⟩ :=
    (mem_RID_iff_exists_pos_le_norm_cdfCharFun_of_mem_DFdisc hG_disc).mp hG_rid
  let S : Set ℝ := S_G ∪ {1, α, 1 + α}
  have hS_cnt : S.Countable := hSG_cnt.union (by simp)
  let : Countable S := hS_cnt.to_subtype
  have hG_S_null : cdfMeasure G Sᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr subset_union_left) hSG_null
  have hF_S_null : cdfMeasure (threePointCdf α) Sᶜ = 0 :=
    measure_mono_null
      (compl_subset_compl.mpr (cdfSupp_threePointCdf α ▸ subset_union_right))
      (cdfMeasure_compl_cdfSupp hF_df)
  obtain ⟨hp_has, hG_sum, hG_cf⟩ := carrier_cdfMeasure_decomp hS_cnt hG_S_null
  obtain ⟨hq_has, hF_sum, _⟩ := carrier_cdfMeasure_decomp hS_cnt hF_S_null
  let p : S → ℝ := fun i ↦ (cdfMeasure G).real {i.1}
  let q : S → ℝ := fun i ↦ (cdfMeasure (threePointCdf α)).real {i.1}
  have hp_nn : ∀ i : S, 0 ≤ p i := fun _ ↦ measureReal_nonneg
  have hq_nn : ∀ i : S, 0 ≤ q i := fun _ ↦ measureReal_nonneg
  have htv_eq : totalVar (G - threePointCdf α) = ∑' i : S, |p i - q i| :=
    totalVar_sub_of_cdfMeasure_sum_dirac hG_df hF_df Subtype.val_injective
      hp_nn hq_nn hp_has.summable hq_has.summable hG_sum hF_sum
  let i₁ : S := ⟨1, Or.inr (by simp)⟩
  let i₂ : S := ⟨α, Or.inr (by simp)⟩
  let i₃ : S := ⟨1 + α, Or.inr (by simp)⟩
  have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hα_ne1.symm (congrArg Subtype.val h)
  have hi₁₃ : i₁ ≠ i₃ := fun h ↦ h1_ne_add (congrArg Subtype.val h)
  have hi₂₃ : i₂ ≠ i₃ := fun h ↦ hα_ne_add (congrArg Subtype.val h)
  have hdirac_sing : ∀ a y : ℝ, Measure.dirac a {y} = if y = a then 1 else 0 := fun a y ↦ by
    rw [Measure.dirac_apply' a (measurableSet_singleton y)]
    by_cases h : y = a
    · subst h; simp
    · simp [h]
  have hi₁_val : i₁.1 = 1 := rfl
  have hi₂_val : i₂.1 = α := rfl
  have hi₃_val : i₃.1 = 1 + α := rfl
  have h13_nn : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hq_val : ∀ i : S,
      q i = if i = i₁ ∨ i = i₂ ∨ i = i₃ then (1 / 3 : ℝ) else 0 := fun i ↦ by
    dsimp only [q]
    rw [measureReal_def, cdfMeasure_threePointCdf α]
    simp only [add_apply, smul_apply, hdirac_sing, smul_eq_mul]
    by_cases h1 : i = i₁
    · subst h1
      rw [hi₁_val]
      simp only [eq_self, hα_ne1.symm, h1_ne_add, ↓reduceIte, mul_one, mul_zero, add_zero,
        true_or, ENNReal.toReal_ofReal h13_nn]
    · by_cases h2 : i = i₂
      · subst h2
        rw [hi₂_val]
        simp only [eq_self, hα_ne1, hα_ne_add, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero,
          true_or, or_true, ENNReal.toReal_ofReal h13_nn]
      · by_cases h3 : i = i₃
        · subst h3
          rw [hi₃_val]
          simp only [eq_self, h1_ne_add.symm, hα_ne_add.symm, ↓reduceIte, mul_one, mul_zero,
            zero_add, or_true, ENNReal.toReal_ofReal h13_nn]
        · have hx1 : i.1 ≠ 1 := fun hx ↦ h1 (Subtype.ext hx)
          have hx2 : i.1 ≠ α := fun hx ↦ h2 (Subtype.ext hx)
          have hx3 : i.1 ≠ 1 + α := fun hx ↦ h3 (Subtype.ext hx)
          simp only [h1, h2, h3, hx1, hx2, hx3, ↓reduceIte, mul_zero, add_zero, or_self,
            ENNReal.toReal_zero]
  obtain ⟨F_tail, hF_ev⟩ :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp hp_has (μ₀ / 2) (half_pos hμ₀_pos))
  let B₀ : Finset S := {i₁, i₂, i₃}
  let F₀ : Finset S := F_tail ∪ B₀
  have hF₀_dist := hF_ev F₀ Finset.subset_union_left
  rw [Real.dist_eq, abs_sub_lt_iff] at hF₀_dist
  let Fc : Set S := (↑F₀ : Set S)ᶜ
  have htail_lt : (∑' i : Fc, p i.1) < μ₀ / 2 := by
    have hadd := hp_has.summable.sum_add_tsum_compl (s := F₀)
    linarith [hF₀_dist.2, hp_has.tsum_eq]
  let fTil : ℝ → ℂ := fun t ↦
    ∑ i ∈ F₀, (p i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ))
  have hfTil_ge : ∀ t : ℝ, μ₀ / 2 ≤ ‖fTil t‖ := fun t ↦ by
    let g : S → ℂ := fun i ↦ (p i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ))
    have hg_sum : Summable g := Summable.of_norm <| hp_has.summable.congr fun i ↦ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i),
        show Complex.I * (t : ℂ) * (i.1 : ℂ) = ((t * i.1 : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hadd := hg_sum.sum_add_tsum_compl (s := F₀)
    have hsub : cdfCharFun G t - fTil t = ∑' i : Fc, g i.1 := by
      rw [hG_cf t]; dsimp only [fTil, g]; linear_combination -hadd
    have hg_compl : Summable fun i : Fc ↦ ‖g i.1‖ :=
      (hp_has.summable.comp_injective Subtype.val_injective).congr fun i ↦ by
        dsimp only [Function.comp_def, g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i.1),
          show Complex.I * (t : ℂ) * (i.1.1 : ℂ) = ((t * i.1.1 : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hdiff_lt : ‖cdfCharFun G t - fTil t‖ < μ₀ / 2 := by
      rw [hsub]
      calc ‖∑' i : Fc, g i.1‖
          ≤ ∑' i : Fc, ‖g i.1‖ := norm_tsum_le_tsum_norm hg_compl
        _ = ∑' i : Fc, p i.1 := tsum_congr fun i ↦ by
            dsimp only [g]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn i.1),
              show Complex.I * (t : ℂ) * (i.1.1 : ℂ) = ((t * i.1.1 : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ < μ₀ / 2 := htail_lt
    have htri := norm_add_le (fTil t) (cdfCharFun G t - fTil t)
    rw [add_sub_cancel] at htri
    linarith [hG_ge t]
  let F_rest : Finset S := F₀ \ B₀
  have hB₀_sub : B₀ ⊆ F₀ := Finset.subset_union_right
  let e : Fin F_rest.card ≃ F_rest := F_rest.equivFin.symm
  let u : Fin F_rest.card → ℝ := fun k ↦ (e k).1.1
  let β₀ : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 1 else α
  obtain ⟨M, hM, β, κ, A, hκ_pos, hβ_indep, hβ_ext, hu_eq⟩ :=
    exists_rat_indep_int_comb_extending (linearIndependent_one_irrat hα_irrat) u
  let j₀ : Fin M := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hM⟩
  let j₁ : Fin M := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hM⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hκβ₀ : (κ : ℝ) * β j₀ = 1 := hβ_ext ⟨0, by decide⟩
  have hκβ₁ : (κ : ℝ) * β j₁ = α := hβ_ext ⟨1, by decide⟩
  let φTil : (Fin M → ℝ) → ℂ := fun x ↦
    (p i₁ : ℂ) * Complex.exp (Complex.I * ((κ : ℂ) * (β j₀ : ℂ) * (x j₀ : ℂ))) +
      (p i₂ : ℂ) * Complex.exp (Complex.I * ((κ : ℂ) * (β j₁ : ℂ) * (x j₁ : ℂ))) +
      (p i₃ : ℂ) * Complex.exp (Complex.I *
        ((κ : ℂ) * (β j₀ : ℂ) * (x j₀ : ℂ) + (κ : ℂ) * (β j₁ : ℂ) * (x j₁ : ℂ))) +
      ∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (x j : ℂ))
  have hφTil_cont : Continuous φTil := by
    dsimp only [φTil]
    fun_prop
  have hφTil_per : ∀ (j : Fin M) (x : Fin M → ℝ),
      φTil (Function.update x j (x j + 2 * Real.pi / β j)) = φTil x := fun j x ↦ by
    have hβc_ne : (β j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hβ_indep.ne_zero j)
    have hstep_coord : ∀ (m : ℤ) (r : Fin M),
        Complex.exp (Complex.I * ((m : ℂ) * (β r : ℂ) *
          (Function.update x j (x j + 2 * Real.pi / β j) r : ℂ))) =
          Complex.exp (Complex.I * ((m : ℂ) * (β r : ℂ) * (x r : ℂ))) := fun m r ↦ by
      by_cases hrj : r = j
      · subst hrj
        rw [Function.update_self]
        have hexp : Complex.I * ((m : ℂ) * (β r : ℂ) * ((x r + 2 * Real.pi / β r : ℝ) : ℂ)) =
            Complex.I * ((m : ℂ) * (β r : ℂ) * (x r : ℂ)) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hβc_ne]
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · simp [hrj]
    have hstep_nat : ∀ r : Fin M,
        Complex.exp (Complex.I * ((κ : ℂ) * (β r : ℂ) *
          (Function.update x j (x j + 2 * Real.pi / β j) r : ℂ))) =
          Complex.exp (Complex.I * ((κ : ℂ) * (β r : ℂ) * (x r : ℂ))) := fun r ↦ by
      simpa using hstep_coord (κ : ℤ) r
    have ht3 : Complex.exp (Complex.I *
          ((κ : ℂ) * (β j₀ : ℂ) * (Function.update x j (x j + 2 * Real.pi / β j) j₀ : ℂ) +
            (κ : ℂ) * (β j₁ : ℂ) * (Function.update x j (x j + 2 * Real.pi / β j) j₁ : ℂ))) =
        Complex.exp (Complex.I *
          ((κ : ℂ) * (β j₀ : ℂ) * (x j₀ : ℂ) + (κ : ℂ) * (β j₁ : ℂ) * (x j₁ : ℂ))) := by
      rw [mul_add, Complex.exp_add, mul_add, Complex.exp_add, hstep_nat j₀, hstep_nat j₁]
    have ht4 : (∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
          Complex.exp (Complex.I * ∑ r : Fin M, (A k r : ℂ) * (β r : ℂ) *
            (Function.update x j (x j + 2 * Real.pi / β j) r : ℂ))) =
        ∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
          Complex.exp (Complex.I * ∑ r : Fin M, (A k r : ℂ) * (β r : ℂ) * (x r : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg ((p (e k).1 : ℂ) * ·) <| by
        simp_rw [Finset.mul_sum, Complex.exp_sum]
        exact Finset.prod_congr rfl fun r _ ↦ by simpa [mul_assoc] using hstep_coord (A k r) r
    dsimp only [φTil]
    rw [hstep_nat j₀, hstep_nat j₁, ht3, ht4]
  have hφTil_diag : ∀ t : ℝ, φTil (fun _ ↦ t) = fTil t := fun t ↦ by
    dsimp only [fTil]
    rw [← Finset.sum_sdiff hB₀_sub,
      Finset.sum_insert (by simp [hi₁₂, hi₁₃]),
      Finset.sum_insert (by simp [hi₂₃]),
      Finset.sum_singleton,
      ← F_rest.sum_coe_sort (fun i ↦ (p i : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (i.1 : ℂ))),
      ← Equiv.sum_comp e]
    have he1 : Complex.I * ((κ : ℂ) * (β j₀ : ℂ) * (t : ℂ)) =
        Complex.I * (t : ℂ) * (i₁.1 : ℂ) := by
      dsimp [i₁]; have := congrArg (Complex.ofReal) hκβ₀; push_cast at this ⊢
      linear_combination Complex.I * (t : ℂ) * this
    have he2 : Complex.I * ((κ : ℂ) * (β j₁ : ℂ) * (t : ℂ)) =
        Complex.I * (t : ℂ) * (i₂.1 : ℂ) := by
      dsimp [i₂]; have := congrArg (Complex.ofReal) hκβ₁; push_cast at this ⊢
      linear_combination Complex.I * (t : ℂ) * this
    have he3 : Complex.I * ((κ : ℂ) * (β j₀ : ℂ) * (t : ℂ) + (κ : ℂ) * (β j₁ : ℂ) * (t : ℂ)) =
        Complex.I * (t : ℂ) * (i₃.1 : ℂ) := by
      dsimp [i₃]
      have h0c := congrArg Complex.ofReal hκβ₀
      have h1c := congrArg Complex.ofReal hκβ₁
      push_cast at h0c h1c ⊢
      linear_combination Complex.I * (t : ℂ) * (h0c + h1c)
    have hrest_eq : (∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
          Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (t : ℂ))) =
        ∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
          Complex.exp (Complex.I * (t : ℂ) * ((e k).1.1 : ℂ)) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg ((p (e k).1 : ℂ) * ·) <| congrArg Complex.exp <| by
        have huk := congrArg Complex.ofReal (hu_eq k)
        dsimp [u] at huk; push_cast at huk ⊢
        rw [huk, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [φTil]
    rw [he1, he2, he3, hrest_eq]
    ring
  have hφTil_ge : ∀ x : Fin M → ℝ, μ₀ / 2 ≤ ‖φTil x‖ := fun x ↦
    le_norm_of_periodic_linearIndependent_diag hβ_indep hφTil_cont hφTil_per
      (fun s ↦ by rw [hφTil_diag s]; exact hfTil_ge s) x
  let pt : ℝ → ℝ → Fin M → ℝ := fun t₁ t₂ ↦
    Function.update (Function.update 0 j₀ t₁) j₁ (t₂ / α)
  let g : ℝ → ℝ → ℂ := fun t₁ t₂ ↦ φTil (pt t₁ t₂)
  have hg_cont : Continuous fun r : ℝ × ℝ ↦ g r.1 r.2 := by
    refine hφTil_cont.comp (continuous_pi fun j ↦ ?_)
    dsimp only [pt]
    by_cases hj1 : j = j₁
    · subst hj1; simp only [Function.update_self]; exact continuous_snd.div_const α
    · simp only [Function.update_of_ne hj1]
      by_cases hj0 : j = j₀
      · subst hj0; simp only [Function.update_self]; exact continuous_fst
      · simp only [Function.update_of_ne hj0, Pi.zero_apply]; exact continuous_const
  have hg_approx : ∀ t₁ ∈ Icc (-Real.pi) Real.pi, ∀ t₂ ∈ Icc (-Real.pi) Real.pi,
      ‖g t₁ t₂ - kutluPhi t₁ t₂‖ < 1 / 3 := fun t₁ _ t₂ _ ↦ by
    have hpt0 : pt t₁ t₂ j₀ = t₁ := by
      simp [pt, Function.update_of_ne hj₀₁]
    have hpt1 : pt t₁ t₂ j₁ = t₂ / α := by
      simp [pt]
    have ht1_exp : (κ : ℂ) * (β j₀ : ℂ) * (pt t₁ t₂ j₀ : ℂ) = (t₁ : ℂ) := by
      rw [hpt0]
      have h0c := congrArg Complex.ofReal hκβ₀
      push_cast at h0c ⊢
      linear_combination (t₁ : ℂ) * h0c
    have ht2_exp : (κ : ℂ) * (β j₁ : ℂ) * (pt t₁ t₂ j₁ : ℂ) = (t₂ : ℂ) := by
      rw [hpt1]
      have h1c := congrArg Complex.ofReal hκβ₁
      have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      push_cast at h1c ⊢
      calc (κ : ℂ) * (β j₁ : ℂ) * ((t₂ : ℂ) / (α : ℂ))
          = ((κ : ℂ) * (β j₁ : ℂ)) * ((t₂ : ℂ) / (α : ℂ)) := rfl
        _ = (α : ℂ) * ((t₂ : ℂ) / (α : ℂ)) := by rw [h1c]
        _ = (t₂ : ℂ) := mul_div_cancel₀ _ hαc
    have hg_sub : g t₁ t₂ - kutluPhi t₁ t₂ =
        ((p i₁ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
          ((p i₂ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)) +
          ((p i₃ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) +
          ∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
            Complex.exp (Complex.I *
              ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ)) := by
      dsimp only [g, φTil]
      rw [kutluPhi_apply, ht1_exp, ht2_exp]
      push_cast; ring
    have hrest_norm : ‖∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
          Complex.exp (Complex.I *
            ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ))‖ ≤
        ∑ i ∈ F_rest, |p i - q i| := by
      calc ‖∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
              Complex.exp (Complex.I *
                ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ))‖
          ≤ ∑ k : Fin F_rest.card, ‖(p (e k).1 : ℂ) *
              Complex.exp (Complex.I *
                ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ k : Fin F_rest.card, p (e k).1 := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn _),
              show Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ) =
                ((∑ j : Fin M, (A k j : ℝ) * β j * pt t₁ t₂ j : ℝ) : ℂ) * Complex.I by
                  push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
        _ = ∑ i ∈ F_rest, p i := by
            rw [Equiv.sum_comp e (fun x : F_rest ↦ p x.1), F_rest.sum_coe_sort]
        _ = ∑ i ∈ F_rest, |p i - q i| := Finset.sum_congr rfl fun i hi ↦ by
            have hi_not : ¬(i = i₁ ∨ i = i₂ ∨ i = i₃) := by
              have hnotB := (Finset.mem_sdiff.mp hi).2
              simpa [B₀] using hnotB
            rw [hq_val i, ite_eq_right_iff.mpr fun h ↦ absurd h hi_not, sub_zero,
              abs_of_nonneg (hp_nn i)]
    have hF₀_sum : |p i₁ - 1 / 3| + |p i₂ - 1 / 3| + |p i₃ - 1 / 3| +
        ∑ i ∈ F_rest, |p i - q i| = ∑ i ∈ F₀, |p i - q i| := by
      have hq1 : q i₁ = 1 / 3 := by simp [hq_val i₁]
      have hq2 : q i₂ = 1 / 3 := by simp [hq_val i₂]
      have hq3 : q i₃ = 1 / 3 := by simp [hq_val i₃]
      rw [← Finset.sum_sdiff hB₀_sub,
        Finset.sum_insert (by simp [hi₁₂, hi₁₃]),
        Finset.sum_insert (by simp [hi₂₃]),
        Finset.sum_singleton, hq1, hq2, hq3]
      ring
    have hsum_le_tsum : ∑ i ∈ F₀, |p i - q i| ≤ ∑' i : S, |p i - q i| :=
      (hp_has.summable.sub hq_has.summable).abs.sum_le_tsum F₀ fun _ _ ↦ abs_nonneg _
    rw [hg_sub]
    have htri1 := norm_add_le
      (((p i₁ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
        ((p i₂ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)) +
        ((p i₃ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)))
      (∑ k : Fin F_rest.card, (p (e k).1 : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin M, (A k j : ℂ) * (β j : ℂ) * (pt t₁ t₂ j : ℂ)))
    have htri2 := norm_add_le
      (((p i₁ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)) +
        ((p i₂ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)))
      (((p i₃ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)))
    have htri3 := norm_add_le
      (((p i₁ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ)))
      (((p i₂ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ)))
    have hn1 : ‖((p i₁ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₁ : ℂ))‖ =
        |p i₁ - 1 / 3| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real, mul_one]
    have hn2 : ‖((p i₂ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * (t₂ : ℂ))‖ =
        |p i₂ - 1 / 3| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real, mul_one]
    have hn3 : ‖((p i₃ - 1 / 3 : ℝ) : ℂ) * Complex.exp (Complex.I * ((t₁ + t₂ : ℝ) : ℂ))‖ =
        |p i₃ - 1 / 3| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_I_real, mul_one]
    linarith [htv_eq]
  obtain ⟨t₁, t₂, hzero⟩ := exists_eq_zero_of_norm_sub_kutluPhi_lt hg_cont hg_approx
  have hge0 : μ₀ / 2 ≤ ‖g t₁ t₂‖ := hφTil_ge (pt t₁ t₂)
  rw [hzero, norm_zero] at hge0
  linarith

/-! ### Part 3: Main negative theorems (`th_DiscreteTV`, `co_th_DiscreteTV`, `th_QFdNL`, `th_QF`) -/

/-- **Theorem 4 (`\label{th_DiscreteTV}`)**: the class `RIDdisc` of discrete rational-infinitely
divisible distribution functions is not dense in total variation in the class `DFdiscNL` of
discrete non-lattice distribution functions. -/
theorem th_DiscreteTV : ¬ DenseInVariation RIDdisc DFdiscNL := by
  intro hdense
  obtain ⟨α, hα_pos, hα_irrat⟩ := exists_pos_not_ratCast
  obtain ⟨G, hG_rid, htv_lt⟩ :=
    (denseInVariation_iff.mp hdense) (threePointCdf α) (threePointCdf_mem_DFdiscNL hα_irrat)
      (1 / 3) (by positivity)
  linarith [one_third_le_totalVar_sub_threePointCdf hα_pos hα_irrat hG_rid]

/-- **Corollary to Theorem 4**: the class `RIDdiscNL` of discrete non-lattice rational-infinitely
divisible distribution functions is not dense in total variation in `DFdiscNL`. -/
theorem co_th_DiscreteTV : ¬ DenseInVariation RIDdiscNL DFdiscNL := fun h ↦
  th_DiscreteTV (h.mono_left fun _ hG ↦ (mem_RIDdiscNL_iff.mp hG).1)

/-- **Theorem 5 (`\label{th_QFdNL}`)**: the full class `RID` of rational-infinitely divisible
distribution functions is not dense in total variation in `DFdiscNL`. -/
theorem th_QFdNL : ¬ DenseInVariation RID DFdiscNL := by
  intro hdense
  obtain ⟨α, hα_pos, hα_irrat⟩ := exists_pos_not_ratCast
  let F := threePointCdf α
  have hF_nl : F ∈ DFdiscNL := threePointCdf_mem_DFdiscNL hα_irrat
  have hF_disc : F ∈ DFdisc := (mem_DFdiscNL_iff.mp hF_nl).1
  have hF_df : F ∈ DF := (mem_DFdisc_iff.mp hF_disc).1
  obtain ⟨G, hG_rid, htv_lt⟩ :=
    (denseInVariation_iff.mp hdense) F hF_nl (1 / 3) (by positivity)
  have hG_df : G ∈ DF := (mem_RID_iff.mp hG_rid).1
  obtain ⟨c_d, hc_mem, G_d, hGd_disc, G_c, hGc_cont, hG_eq⟩ :=
    exists_disc_cont_decomp_of_mem_DF hG_df
  have hGd_df : G_d ∈ DF := (mem_DFdisc_iff.mp hGd_disc).1
  have htv_split : totalVar (G - F) =
      totalVar (fun x ↦ c_d * G_d x - F x) + (1 - c_d) := by
    have hfun : G - F = fun x ↦ (c_d * G_d x + (1 - c_d) * G_c x) - F x := by
      ext x; simp [hG_eq x]
    rw [hfun]
    exact totalVar_convexComb_disc_cont_sub_disc hGd_disc hGc_cont hF_disc hc_mem
  have hc_pos : 0 < c_d := by
    have hnn := totalVar_nonneg (fun x ↦ c_d * G_d x - F x)
    linarith [htv_lt, htv_split]
  have hsep : 0 < ⨅ t : ℝ, ‖cdfCharFun G_d t‖ :=
    lm_fdsep0 hc_mem hGd_disc hGc_cont hG_eq hG_rid hc_pos
  have hGd_rid : G_d ∈ RID := (fact_disc hGd_disc).mpr hsep
  have hGd_riddisc : G_d ∈ RIDdisc := mem_RIDdisc_iff.mpr ⟨hGd_rid, hGd_disc⟩
  have hGd_le : totalVar (G_d - F) ≤ totalVar (G - F) := by
    have hdecomp : G_d - F = (1 - c_d) • G_d + (c_d • G_d - F) := by
      ext x; simp; ring
    have hbv1 : BoundedVariationOn ((1 - c_d) • G_d) univ :=
      boundedVariationOn_smul (1 - c_d) (boundedVariationOn_of_mem_DF hGd_df)
    have hbv2 : BoundedVariationOn (c_d • G_d - F) univ :=
      BoundedVariationOn.sub (boundedVariationOn_smul c_d (boundedVariationOn_of_mem_DF hGd_df))
        (boundedVariationOn_of_mem_DF hF_df)
    rw [hdecomp]
    calc totalVar ((1 - c_d) • G_d + (c_d • G_d - F))
        ≤ totalVar ((1 - c_d) • G_d) + totalVar (c_d • G_d - F) := totalVar_add_le hbv1 hbv2
      _ = (1 - c_d) + totalVar (fun x ↦ c_d * G_d x - F x) := by
          rw [totalVar_smul, abs_of_nonneg (sub_nonneg.mpr hc_mem.2),
            totalVar_of_mem_DF hGd_df, mul_one]
          rfl
      _ = totalVar (G - F) := by linarith [htv_split]
  have hge := one_third_le_totalVar_sub_threePointCdf hα_pos hα_irrat hGd_riddisc
  linarith

/-- **Theorem 6 (`\label{th_QF}`)**: the class `RID` of rational-infinitely divisible distribution
functions is not dense in total variation in the class `DF` of all distribution functions on `ℝ`. -/
theorem th_QF : ¬ DenseInVariation RID DF := fun h ↦
  th_QFdNL (h.mono_right fun _ hF ↦ (mem_DFdisc_iff.mp (mem_DFdiscNL_iff.mp hF).1).1)

end Papers.arxiv_2510_24219
