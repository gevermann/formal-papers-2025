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


public import PaperLib.InformationTheory.DifferentialPrivacy.RelPrivacy
public import Papers.arxiv_2507_09388.Defs

import PaperLib.Statistics.HighDimensional.MetricFano
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Differentially Private Fano Inequality, Product Couplings, and Subset Packings

Formalizes Theorem 6.1 (`dpFano_testing_lower_bound`, `dpFano_minimax_lower_bound`),
product couplings, Hamming adjacency chains, discrete chi-square KL bounds, and greedy subset
packings (`exists_subset_packing`, `exists_topK_packing`) for `arXiv:2507.09388`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal

namespace Papers.arxiv_2507_09388

/-! ### Section 1: Theorem 6.1 (Differentially private Fano's inequality) -/

private lemma avg_toReal_klDiv_le {ι X : Type*} [MeasurableSpace X] {I : Finset ι} (hI : 0 < I.card)
    {P : ι → Measure X} (hP : ∀ i ∈ I, IsProbabilityMeasure (P i)) {i₀ : ι} (hi₀ : i₀ ∈ I)
    {β : ℝ} (hβ : 0 ≤ β) (hkl : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → klDiv (P i) (P j) ≤ ENNReal.ofReal β) :
    (∀ i ∈ I, klDiv (P i) (P i₀) ≠ ⊤) ∧ (∑ i ∈ I, (klDiv (P i) (P i₀)).toReal) / I.card ≤ β := by
  classical
  have hle : ∀ i ∈ I, klDiv (P i) (P i₀) ≤ ENNReal.ofReal β := fun i hi ↦ by
    have _ := hP i hi; by_cases h : i = i₀
    · subst h; rw [klDiv_self]; exact zero_le
    · exact hkl i hi i₀ hi₀ h
  exact ⟨fun i hi ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle i hi),
    (div_le_iff₀ (Nat.cast_pos.mpr hI)).mpr <| (Finset.sum_le_sum fun i hi ↦
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle i hi)).trans_eq
        (ENNReal.toReal_ofReal hβ)).trans_eq (by simp [mul_comm])⟩

/-- **Combined classical and $(\varepsilon, \delta)$-DP Fano testing lower bound** (Theorem 6.1). -/
theorem dpFano_testing_lower_bound {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {I : Finset ι} (hI : 2 ≤ I.card) {P : ι → Measure X} (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    {B : ι → Set Θ} (hB_meas : ∀ i ∈ I, MeasurableSet (B i))
    (hB_disj : (I : Set ι).PairwiseDisjoint B)
    (Adj : X → X → Prop) (M : Kernel X Θ) [IsMarkovKernel M] {d : X → X → ℝ}
    (hd_nonneg : ∀ x y, 0 ≤ d x y) (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    {β D ε δ : ℝ} (hβ : 0 ≤ β) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hkl : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → klDiv (P i) (P j) ≤ ENNReal.ofReal β)
    (hM : IsRelDifferentiallyPrivate Adj M ε δ)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
      C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧ Integrable (fun p ↦ d p.1 p.2) C ∧
      ∫ p, d p.1 p.2 ∂C ≤ D) :
    max (1 - (β + Real.log 2) / Real.log I.card)
      (0.45 * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        10 * ((I.card : ℝ) - 1) * D * δ) ≤ (∑ i ∈ I, (M ∘ₘ P i).real (B i)ᶜ) / I.card := by
  rw [Finset.sum_congr rfl fun i hi ↦ by
    have _ := hP i hi; rw [measureReal_compl (hB_meas i hi), probReal_univ]]
  refine max_le ?_ (dp_fano_testing_lower_bound_of_relDP hI hP hB_meas hB_disj Adj M hd_nonneg
    hd_meas hD hε hδ hM hchain hcoup)
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hprob : ∀ i ∈ I, IsProbabilityMeasure (M ∘ₘ P i) := fun i hi ↦ by
    have _ := hP i hi; infer_instance
  obtain ⟨hkl_fin, hkl_avg⟩ := avg_toReal_klDiv_le (by omega) hprob hi₀ hβ fun i hi j hj hne ↦ by
    have _ := hP i hi; have _ := hP j hj
    exact (klDiv_comp_right_le (P i) (P j) M).trans (hkl i hi j hj hne)
  have _ := hprob i₀ hi₀
  have hfano := InformationTheory.one_sub_avg_klDiv_add_log_two_div_log_le hI hB_disj hB_meas
    hprob (M ∘ₘ P i₀) hkl_fin
  have hI_pos : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hlog : 0 < Real.log I.card := Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  have : ((∑ i ∈ I, (klDiv (M ∘ₘ P i) (M ∘ₘ P i₀)).toReal) / I.card + Real.log 2) /
      Real.log I.card ≤ (β + Real.log 2) / Real.log I.card := by gcongr
  have : 1 - (∑ i ∈ I, (M ∘ₘ P i).real (B i)) / I.card =
      (∑ i ∈ I, (1 - (M ∘ₘ P i).real (B i))) / I.card := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self hI_pos.ne']
  linarith

/-- **Theorem 6.1 (`thm: private fano`, `6_Proofs_Edge_Privacy.tex`)**: $(\varepsilon, \delta)$-DP
Fano minimax lower bound under a measurable symmetric semimetric loss $\rho$. -/
theorem dpFano_minimax_lower_bound {ι X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    {I : Finset ι} (hI : 2 ≤ I.card) {P : ι → Measure X} (hP : ∀ i ∈ I, IsProbabilityMeasure (P i))
    {θ : ι → Θ} {ρ : Θ → Θ → ℝ} (hρ_nonneg : ∀ u v, 0 ≤ ρ u v) (hρ_symm : ∀ u v, ρ u v = ρ v u)
    (hρ_tri : ∀ u v w, ρ u w ≤ ρ u v + ρ v w) (hρ_meas : ∀ i ∈ I, Measurable fun u ↦ ρ (θ i) u)
    {α β D ε δ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → α ≤ ρ (θ i) (θ j))
    (hkl : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → klDiv (P i) (P j) ≤ ENNReal.ofReal β)
    (Adj : X → X → Prop) {d : X → X → ℝ} (hd_nonneg : ∀ x y, 0 ≤ d x y)
    (hd_meas : Measurable fun p : X × X ↦ d p.1 p.2)
    (hchain : ∀ x y : X, d x y ≤ 10 * D → ∃ k : ℕ, (k : ℝ) ≤ 10 * D ∧ AdjChain Adj k x y)
    (hcoup : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ C : Measure (X × X), IsProbabilityMeasure C ∧
      C.map Prod.fst = P i ∧ C.map Prod.snd = P j ∧ Integrable (fun p ↦ d p.1 p.2) C ∧
      ∫ p, d p.1 p.2 ∂C ≤ D) :
    max ((α / 2) * (1 - (β + Real.log 2) / Real.log I.card))
      (0.225 * α * min 1 (((I.card : ℝ) - 1) / Real.exp (10 * ε * D)) -
        5 * α * ((I.card : ℝ) - 1) * D * δ) ≤
      sInf {R : ℝ | ∃ M : Kernel X Θ, IsMarkovKernel M ∧ IsRelDifferentiallyPrivate Adj M ε δ ∧
        (∀ i ∈ I, Integrable (fun u ↦ ρ (θ i) u) (M ∘ₘ P i)) ∧
        R = ⨆ i ∈ I, ∫ u, ρ (θ i) u ∂(M ∘ₘ P i)} := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have _ := hP i₀ hi₀
  obtain ⟨hkl_fin, hkl_avg⟩ := avg_toReal_klDiv_le (by omega) hP hi₀ hβ hkl
  have hlog : 0 < Real.log I.card := Real.log_pos (by exact_mod_cast (by omega : 1 < I.card))
  exact (max_le_max (by gcongr) le_rfl).trans (dp_fano_minimaxRisk_lower_bound hI hP hρ_nonneg
    hρ_symm hρ_tri hρ_meas hα hsep (P i₀) hkl_fin Adj hd_nonneg hd_meas hD hε hδ hchain hcoup)

/-! ### Section 2: Finite-product couplings, Hamming chains, and discrete KL bounds -/

lemma measure_eq_of_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  cases nonempty_fintype α
  refine Measure.ext fun s _ ↦ ?_
  rw [show s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) by ext x; simp,
    ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ h x

lemma exists_pi_coupling_of_coord {ι α : Type*} [Fintype ι] [Finite α]
    [DecidableEq α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ ν : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (γ : ι → Measure (α × α)) [∀ i, IsProbabilityMeasure (γ i)]
    (hfst : ∀ i, (γ i).map Prod.fst = μ i) (hsnd : ∀ i, (γ i).map Prod.snd = ν i) :
    ∃ C : Measure ((ι → α) × (ι → α)), IsProbabilityMeasure C ∧
      C.map Prod.fst = Measure.pi μ ∧ C.map Prod.snd = Measure.pi ν ∧
      (∀ x y : ι → α, (∃ i, γ i {(x i, y i)} = 0) → C {(x, y)} = 0) ∧
      Integrable (fun p : (ι → α) × (ι → α) ↦ (hammingDist p.1 p.2 : ℝ)) C ∧
      ∫ p, (hammingDist p.1 p.2 : ℝ) ∂C = ∑ i : ι, (γ i).real {w : α × α | w.1 ≠ w.2} := by
  classical
  cases nonempty_fintype α
  let Γ : Measure (ι → α × α) := Measure.pi γ
  let unzip : (ι → α × α) → (ι → α) × (ι → α) := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hu : Measurable unzip := .of_discrete
  have hproj : ∀ (f : α × α → α) (σ : ι → Measure α) [∀ i, IsProbabilityMeasure (σ i)],
      (∀ i, (γ i).map f = σ i) → Γ.map (fun x i ↦ f (x i)) = Measure.pi σ := fun f σ _ hm ↦
    measure_eq_of_singleton fun y ↦ by
      rw [Measure.map_apply .of_discrete (measurableSet_singleton y), Measure.pi_singleton,
        show (fun x : ι → α × α ↦ fun i ↦ f (x i)) ⁻¹' {y} = Set.univ.pi fun i ↦ f ⁻¹' {y i} by
          ext x; simp [funext_iff], Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y i)), hm i]
  refine ⟨Γ.map unzip,
    ⟨by rw [Measure.map_apply hu MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    by rw [Measure.map_map measurable_fst hu]; exact hproj Prod.fst μ hfst,
    by rw [Measure.map_map measurable_snd hu]; exact hproj Prod.snd ν hsnd,
    fun x y ⟨i₀, hi₀⟩ ↦ by
      rw [Measure.map_apply hu (measurableSet_singleton (x, y)),
        show unzip ⁻¹' {(x, y)} = {fun i ↦ (x i, y i)} by
          ext f; simp only [Set.mem_preimage, Set.mem_singleton_iff, unzip, Prod.ext_iff,
            funext_iff]
          exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩,
        Measure.pi_singleton]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, Integrable.of_finite, ?_⟩
  rw [integral_map hu.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  let ind : α × α → ℝ := ({w : α × α | w.1 ≠ w.2}).indicator 1
  rw [show (fun f : ι → α × α ↦ (hammingDist (unzip f).1 (unzip f).2 : ℝ)) =
      fun f ↦ ∑ i : ι, ind (f i) by
    ext f; simp only [unzip, hammingDist, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, ind]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : (f i).1 ≠ (f i).2 <;> simp [h],
    integral_fintype Integrable.of_finite]
  simp_rw [smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_indicator_one MeasurableSet.of_discrete, ← (MeasureTheory.measurePreserving_eval
    γ i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul, Γ, ind]

lemma adjChain_of_coordStep {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    {Adj Inv : (ι → α) → (ι → α) → Prop}
    (hInv : ∀ x y i₀, Inv x y → Inv x (Function.update y i₀ (x i₀)))
    (hStep : ∀ x y i₀, Inv x y → x i₀ ≠ y i₀ → Adj (Function.update y i₀ (x i₀)) y)
    {x y : ι → α} (hxy : Inv x y) : AdjChain Adj (hammingDist x y) x y := by
  generalize hk : hammingDist x y = k
  induction k generalizing x y with
  | zero => rw [hammingDist_eq_zero] at hk; subst hk; exact AdjChain.zero x
  | succ k ih =>
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by rw [← hammingDist]; omega :
      0 < (Finset.univ.filter fun i : ι ↦ x i ≠ y i).card)
    have hne : x i₀ ≠ y i₀ := (Finset.mem_filter.mp hi₀).2
    have hcard : hammingDist x y = hammingDist x (Function.update y i₀ (x i₀)) + 1 := by
      rw [hammingDist, show (Finset.univ.filter fun i : ι ↦ x i ≠ y i) =
          insert i₀ (Finset.univ.filter fun i : ι ↦ x i ≠ Function.update y i₀ (x i₀) i) by
        ext i; by_cases hi : i = i₀ <;> simp [hi, hne, Function.update],
        Finset.card_insert_of_notMem (by simp)]; rfl
    exact AdjChain.succ (ih (hInv x y i₀ hxy) (by omega)) (hStep x y i₀ hxy hne)

lemma klDiv_le_ofReal_sum_sq_div {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hac : ∀ x : α, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν ≤ ENNReal.ofReal
      (∑ x : α, if ν.real {x} = 0 then 0 else (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x}) := by
  classical
  have hAC : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [show s = ((Finset.univ.filter (· ∈ s) : Finset α) : Set α) by ext x; simp,
      ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun x hx ↦ hac x <|
      measure_mono_null (Set.singleton_subset_iff.mpr (Finset.mem_filter.mp hx).2) hs
  rw [klDiv_of_ac_of_integrable hAC Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_fintype Integrable.of_finite]
  refine ENNReal.ofReal_le_ofReal <| (show ∑ x : α, μ.real {x} • llr μ ν x =
      ∑ x : α, (μ.real {x} * llr μ ν x + ν.real {x} - μ.real {x}) by
    rw [show ∑ x : α, (μ.real {x} * llr μ ν x + ν.real {x} - μ.real {x}) =
        (∑ x : α, μ.real {x} * llr μ ν x) + ∑ x : α, (ν.real {x} - μ.real {x}) by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, sum_probReal_singleton, sum_probReal_singleton, sub_self,
      add_zero]; rfl).trans_le <| Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hνx : ν.real {x} = 0
  · have hν0 : ν {x} = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hνx).resolve_right (measure_ne_top _ _)
    simp [Measure.real, hν0, hac x hν0]
  · have hb : 0 < ν.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hνx)
    simp only [hνx, ↓reduceIte]
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν x (fun h0 ↦ hνx (by simp [Measure.real, h0]))
      (measure_ne_top ν {x})]
    rcases (measureReal_nonneg (μ := μ) (s := {x})).eq_or_lt with ha0 | ha_pos
    · rw [← ha0]; simp only [zero_mul, zero_add, sub_zero, zero_sub, neg_sq]
      exact le_of_eq (by field_simp [hb.ne'])
    · have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos ha_pos hb)) ha_pos.le
      have : μ.real {x} * (μ.real {x} / ν.real {x} - 1) + ν.real {x} - μ.real {x} =
          (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} := by field_simp [hb.ne']; ring
      linarith

lemma weighted_bernoulli_chisq_le {w r₁ r₂ : ℝ} (hw : 0 ≤ w)
    (hm : 1 / 4 ≤ r₂ ∧ r₂ ≤ 3 / 4) :
    (if w * r₂ = 0 then 0 else (w * r₁ - w * r₂) ^ 2 / (w * r₂)) +
    (if w * (1 - r₂) = 0 then 0 else (w * (1 - r₁) - w * (1 - r₂)) ^ 2 / (w * (1 - r₂))) ≤
      8 * w * (r₁ - r₂) ^ 2 := by
  have half : ∀ a b : ℝ, 1 / 4 ≤ b →
      (if w * b = 0 then 0 else (w * a - w * b) ^ 2 / (w * b)) ≤ 4 * w * (a - b) ^ 2 := fun a b hb ↦
    hw.eq_or_lt.elim (fun h ↦ by subst h; simp) fun hw_pos ↦ by
      simp only [show w * b ≠ 0 by nlinarith, ↓reduceIte]; rw [div_le_iff₀ (by nlinarith)]
      nlinarith [show 0 ≤ w ^ 2 * (a - b) ^ 2 by positivity]
  have h1 := half r₁ r₂ hm.1; have h2 := half (1 - r₁) (1 - r₂) (by linarith)
  rw [show (1 - r₁ - (1 - r₂)) ^ 2 = (r₁ - r₂) ^ 2 by ring] at h2; linarith

/-! ### Section 3: Subset packing lemma (Gilbert–Varshamov / Shah–Wainwright) -/

/-- Elementary greedy subset packing on `Fin N`: for $t \le r \le N$, there exists a family
$\mathcal{A}$ of $r$-subsets of `Fin N` with pairwise intersection $< t$, $|\mathcal{A}| \le N^r$,
and $N^t \le |\mathcal{A}| \cdot r^t \cdot 2^r$. -/
theorem exists_subset_packing {N r t : ℕ} (htr : t ≤ r) (hrN : r ≤ N) :
    ∃ 𝒜 : Finset (Finset (Fin N)),
      (∀ B ∈ 𝒜, B.card = r) ∧ (∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜, B₁ ≠ B₂ → (B₁ ∩ B₂).card < t) ∧
      𝒜.card ≤ N ^ r ∧ N ^ t ≤ 𝒜.card * r ^ t * 2 ^ r := by
  classical
  let allR : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard r
  let valid := allR.powerset.filter fun 𝒜 ↦ ∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜, B₁ ≠ B₂ → (B₁ ∩ B₂).card < t
  obtain ⟨𝒜, h𝒜_mem, h𝒜_max⟩ := Finset.exists_max_image valid Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  have h𝒜_sub : 𝒜 ⊆ allR := Finset.mem_powerset.mp (Finset.mem_filter.mp h𝒜_mem).1
  have h𝒜_sep := (Finset.mem_filter.mp h𝒜_mem).2
  have h𝒜_card : ∀ B ∈ 𝒜, B.card = r := fun B hB ↦ (Finset.mem_powersetCard.mp (h𝒜_sub hB)).2
  have hcover : allR ⊆ 𝒜.biUnion fun B ↦ allR.filter fun B' ↦ t ≤ (B ∩ B').card := fun B' hB' ↦ by
    by_cases hmem : B' ∈ 𝒜
    · exact Finset.mem_biUnion.mpr ⟨B', hmem,
        Finset.mem_filter.mpr ⟨hB', by rw [Finset.inter_self, h𝒜_card B' hmem]; exact htr⟩⟩
    · by_contra hnot
      simp only [Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and, not_le] at hnot
      have hle := h𝒜_max (insert B' 𝒜) <| Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hB' h𝒜_sub), fun X hX Y hY hne ↦ by
          rcases Finset.mem_insert.mp hX with rfl | hX' <;>
            rcases Finset.mem_insert.mp hY with rfl | hY'
          · exact absurd rfl hne
          · rw [Finset.inter_comm]; exact hnot Y hY' hB'
          · exact hnot X hX' hB'
          · exact h𝒜_sep X hX' Y hY' hne⟩
      rw [Finset.card_insert_of_notMem hmem] at hle; omega
  have hball : ∀ B ∈ 𝒜,
      (allR.filter fun B' ↦ t ≤ (B ∩ B').card).card ≤ r.choose t * (N - t).choose (r - t) :=
    fun B hB ↦ (Finset.card_le_card (t := (B.powersetCard t).biUnion fun T ↦
        (((Finset.univ : Finset (Fin N)) \ T).powersetCard (r - t)).image (T ∪ ·))
      fun B' hB' ↦ by
        obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Finset.mem_filter.mp hB').2
        have hTB' : T ⊆ B' := hTsub.trans Finset.inter_subset_right
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr
          ⟨hTsub.trans Finset.inter_subset_left, hTcard⟩, Finset.mem_image.mpr
          ⟨B' \ T, Finset.mem_powersetCard.mpr ⟨fun x hx ↦ Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩, by
              rw [Finset.card_sdiff_of_subset hTB',
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB').1).2, hTcard]⟩,
            Finset.union_sdiff_of_subset hTB'⟩⟩).trans <|
      Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun T hT ↦ Finset.card_image_le.trans <| by
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
          Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2]).trans_eq <| by
        rw [Finset.sum_const, Finset.card_powersetCard, h𝒜_card B hB, smul_eq_mul]
  have hallR : allR.card = N.choose r := by simp [allR, Finset.card_powersetCard]
  have hpack : N.choose r ≤ 𝒜.card * (r.choose t * (N - t).choose (r - t)) :=
    (hallR ▸ Finset.card_le_card hcover).trans <| Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum hball).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hcancel1 : N.choose t ≤ 𝒜.card * (r.choose t) ^ 2 :=
    Nat.le_of_mul_le_mul_right ((show N.choose t * (N - t).choose (r - t) =
      N.choose r * r.choose t by have := Nat.choose_mul (n := N) htr; omega).symm ▸
      ((Nat.mul_le_mul_right _ hpack).trans_eq (by ring))) (Nat.choose_pos (by omega))
  have hpow : N ^ t * r.choose t ≤ r ^ t * N.choose t := Nat.le_of_mul_le_mul_left (by
    rw [show t.factorial * (N ^ t * r.choose t) = N ^ t * r.descFactorial t by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring,
        show t.factorial * (r ^ t * N.choose t) = r ^ t * N.descFactorial t by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring,
        Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
        show N ^ t = ∏ _j ∈ Finset.range t, N by simp,
        show r ^ t = ∏ _j ∈ Finset.range t, r by simp,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; zify [show j ≤ r by omega, show j ≤ N by omega]; nlinarith)
    (Nat.factorial_pos t)
  have hrt_le : r.choose t ≤ 2 ^ r := Nat.sum_range_choose r ▸
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hup : 𝒜.card ≤ N ^ r := (hallR ▸ Finset.card_le_card h𝒜_sub).trans <|
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)).trans
      (Nat.descFactorial_eq_factorial_mul_choose N r ▸ Nat.descFactorial_le_pow N r)
  exact ⟨𝒜, h𝒜_card, h𝒜_sep, hup,
    (Nat.le_of_mul_le_mul_right (hpow.trans <|
      (Nat.mul_le_mul_left _ hcancel1).trans_eq (by ring)) (Nat.choose_pos htr)).trans
      (Nat.mul_le_mul_left _ hrt_le)⟩

private lemma embed_packing_of_le {n k N r t : ℕ} (hN : N = n - k) (hk : r ≤ k) (hkn : k ≤ n - k)
    (𝒜 : Finset (Finset (Fin N))) (hcard : ∀ B ∈ 𝒜, B.card = r)
    (hsep : ∀ B₁ ∈ 𝒜, ∀ B₂ ∈ 𝒜, B₁ ≠ B₂ → (B₁ ∩ B₂).card < t) :
    ∃ I : Finset (Finset (Fin n)), I.card = 𝒜.card ∧ (∀ S ∈ I, S.card = k) ∧
      (∀ S₁ ∈ I, ∀ S₂ ∈ I, S₁ ≠ S₂ → 2 * (r + 1 - t) ≤ setHammingDist S₁ S₂) ∧
      (∀ S₁ ∈ I, ∀ S₂ ∈ I, setHammingDist S₁ S₂ ≤ 2 * r) := by
  classical
  subst hN
  let base : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ i.1 ∧ i.1 < k
  let emb : Fin (n - k) ↪ Fin n :=
    ⟨fun j ↦ ⟨k + j.1, by omega⟩, fun a b h ↦ Fin.ext (by simp only [Fin.mk.injEq] at h; omega)⟩
  let f : Finset (Fin (n - k)) → Finset (Fin n) := fun B ↦ base ∪ B.map emb
  have hdisj : ∀ B : Finset (Fin (n - k)), Disjoint base (B.map emb) := fun B ↦
    Finset.disjoint_left.mpr fun x hxb hxm ↦ by
      rcases Finset.mem_map.mp hxm with ⟨j, _, rfl⟩
      have hxb' := (Finset.mem_filter.mp hxb).2; change r ≤ k + j.1 ∧ k + j.1 < k at hxb'; omega
  have hbase_card : base.card = k - r := by
    rw [show base.card = (Finset.Ico r k).card from Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, by have := (Finset.mem_Ico.mp hj).2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hj⟩, rfl⟩), Nat.card_Ico]
  have hsymm (B₁ B₂ : Finset (Fin (n - k))) :
      symmDiff (f B₁) (f B₂) = (symmDiff B₁ B₂).map emb := by
    ext x; by_cases hx : x ∈ base
    · simp [f, hx, Finset.mem_symmDiff, Finset.disjoint_left.mp (hdisj (symmDiff B₁ B₂)) hx]
    · simp only [f, Finset.mem_symmDiff, Finset.mem_union, hx, false_or, Finset.mem_map]
      refine ⟨?_, ?_⟩
      · rintro (⟨⟨j, hj, rfl⟩, h2⟩ | ⟨⟨j, hj, rfl⟩, h2⟩)
        · exact ⟨j, Or.inl ⟨hj, fun h ↦ h2 ⟨j, h, rfl⟩⟩, rfl⟩
        · exact ⟨j, Or.inr ⟨hj, fun h ↦ h2 ⟨j, h, rfl⟩⟩, rfl⟩
      · rintro ⟨j, ⟨h1, h2⟩ | ⟨h2, h1⟩, rfl⟩
        · exact Or.inl ⟨⟨j, h1, rfl⟩, fun ⟨j', hj', he⟩ ↦ h2 (emb.injective he ▸ hj')⟩
        · exact Or.inr ⟨⟨j, h2, rfl⟩, fun ⟨j', hj', he⟩ ↦ h1 (emb.injective he ▸ hj')⟩
  have hinj : Function.Injective f := fun B₁ B₂ h ↦ symmDiff_eq_bot.mp <| Finset.bot_eq_empty ▸
    Finset.map_eq_empty.mp (by rw [← hsymm, h, symmDiff_self, Finset.bot_eq_empty])
  refine ⟨𝒜.image f, Finset.card_image_of_injective 𝒜 hinj, fun S hS ↦ by
      rcases Finset.mem_image.mp hS with ⟨B, hB, rfl⟩
      rw [Finset.card_union_of_disjoint (hdisj B), hbase_card, Finset.card_map, hcard B hB]; omega,
    fun S₁ h₁ S₂ h₂ hne ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨B₂, hB₂, rfl⟩
      have := hsep B₁ hB₁ B₂ hB₂ (mt (congrArg f) hne)
      rw [setHammingDist_def, hsymm, Finset.card_map, Finset.symmDiff_def,
        Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
      have h1 := Finset.card_sdiff_add_card_inter B₁ B₂
      have h2 := Finset.card_sdiff_add_card_inter B₂ B₁
      rw [Finset.inter_comm] at h2; rw [hcard B₁ hB₁] at h1; rw [hcard B₂ hB₂] at h2; omega,
    fun S₁ h₁ S₂ h₂ ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨B₂, hB₂, rfl⟩
      rw [setHammingDist_def, hsymm, Finset.card_map]
      exact (Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢; tauto).trans <|
        (Finset.card_union_le B₁ B₂).trans (by rw [hcard B₁ hB₁, hcard B₂ hB₂]; omega)⟩

/-- Logarithmic size threshold `packLogThresh ν₁ ν₂` guaranteeing the existence of a well-separated
top-$k$ subset packing. -/
noncomputable def packLogThresh (ν₁ ν₂ : ℝ) : ℝ :=
  max (2 * (Real.log 4 + (4 / min ν₂ 1) * Real.log 2) / min ν₁ (1 / 2))
    (2 * Real.log 4 / (min ν₁ (1 / 2) * min ν₂ 1))

lemma exists_nat_packLogThresh (ν₁ ν₂ : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n → packLogThresh ν₁ ν₂ ≤ Real.log n :=
  ⟨Nat.ceil (Real.exp (packLogThresh ν₁ ν₂)) + 2, by omega, fun n hn ↦
    Real.log_exp (packLogThresh ν₁ ν₂) ▸ Real.log_le_log (Real.exp_pos _)
      ((Nat.le_ceil _).trans (by exact_mod_cast (by omega : _ ≤ n)))⟩

lemma exists_topK_packing {n k m : ℕ} {ν₁ ν₂ : ℝ} (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂)
    (hk : m < k) (hkn : k + m < n)
    (hm_bound : (2 * m : ℝ) ≤
      (1 + ν₂)⁻¹ * min ((n : ℝ) ^ (1 - ν₁)) (min (k : ℝ) ((n - k : ℕ) : ℝ)))
    (hn_large : packLogThresh ν₁ ν₂ ≤ Real.log n) :
    ∃ I : Finset (Finset (Fin n)),
      4 ≤ I.card ∧ I.card ≤ n ^ (if m = 0 then 1 else 4 * m) ∧
      (1 / 2) * min ν₁ (1 / 2) * min ν₂ 1 * ((max m 1 : ℕ) : ℝ) * Real.log n ≤ Real.log I.card ∧
      (∀ S ∈ I, S.card = k) ∧ (∀ S₁ ∈ I, ∀ S₂ ∈ I, S₁ ≠ S₂ → 4 * m < setHammingDist S₁ S₂) ∧
      (∀ S₁ ∈ I, ∀ S₂ ∈ I, setHammingDist S₁ S₂ ≤ 8 * max m 1) := by
  set ν₁' : ℝ := min ν₁ (1 / 2); set ν₂' : ℝ := min ν₂ 1
  have hν₁'_pos : 0 < ν₁' := lt_min hν₁ (by norm_num)
  have hν₂'_pos : 0 < ν₂' := lt_min hν₂ zero_lt_one
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_bound' : 2 * (1 + ν₂') * (m : ℝ) ≤
      min ((n : ℝ) ^ (1 - ν₁')) (min (k : ℝ) ((n - k : ℕ) : ℝ)) := by
    have hrpow : (n : ℝ) ^ (1 - ν₁) ≤ (n : ℝ) ^ (1 - ν₁') :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [min_le_left ν₁ (1 / 2)])
    have h1 := hm_bound.trans ((mul_le_mul_of_nonneg_right
      (inv_anti₀ (by linarith : (0 : ℝ) < 1 + ν₂')
        (by linarith [min_le_left ν₂ 1] : 1 + ν₂' ≤ 1 + ν₂))
      (le_min (Real.rpow_nonneg hn_pos.le _) (le_min (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)))).trans
      (mul_le_mul_of_nonneg_left (min_le_min hrpow le_rfl) (by positivity)))
    rw [inv_mul_eq_div, le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ν₂')] at h1; linarith
  let t : ℕ := max 1 (Nat.floor (2 * ν₂' * (m : ℝ)))
  let r : ℕ := 2 * m + t; let N : ℕ := max k (n - k)
  have ht_pos : 1 ≤ t := le_max_left _ _; have hN_posN : 0 < N := by dsimp [N]; omega
  obtain ⟨hr_le_min, hr_le_4m, hr_eq_m, ht_ge_ν₂m, hr_le_n⟩ :
      r ≤ min k (n - k) ∧ r ≤ 4 * max m 1 ∧ r ≤ (if m = 0 then 1 else 4 * m) ∧
      ν₂' * ((max m 1 : ℕ) : ℝ) ≤ (t : ℝ) ∧ (r : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ν₁') := by
    have hfl_le := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * ν₂' * (m : ℝ))
    have hmn := hm_bound'.trans (min_le_left _ _)
    have hmk := hm_bound'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmnk := hm_bound'.trans ((min_le_right _ _).trans (min_le_right _ _))
    have : (1 : ℝ) ≤ (n : ℝ) ^ (1 - ν₁') :=
      Real.one_le_rpow hn_ge1 (by linarith [min_le_right ν₁ (1 / 2)])
    have ht_le : (t : ℝ) ≤ 1 + 2 * ν₂' * (m : ℝ) := by
      dsimp only [t]; rcases max_choice 1 (Nat.floor (2 * ν₂' * (m : ℝ))) with h | h <;> rw [h]
      · push_cast; linarith [show (0 : ℝ) ≤ 2 * ν₂' * m by positivity]
      · linarith
    have hr_n : (r : ℝ) ≤ 2 * (n : ℝ) ^ (1 - ν₁') := by push_cast [r]; linarith
    by_cases hm0 : m = 0
    · subst hm0; simp only [Nat.cast_zero, mul_zero, Nat.floor_zero, max_eq_left (Nat.zero_le 1),
        max_eq_right (Nat.zero_le 1), ↓reduceIte, r, t, zero_add, Nat.cast_one, mul_one]
      exact ⟨by omega, by omega, by omega, min_le_right ν₂ 1, by simpa [r, t] using hr_n⟩
    · have hfl_2m : Nat.floor (2 * ν₂' * (m : ℝ)) ≤ 2 * m := Nat.cast_le.mp <|
        hfl_le.trans (by push_cast; nlinarith [min_le_right ν₂ 1])
      refine ⟨?_, by omega, by simp [hm0]; omega, ?_, hr_n⟩
      · by_cases hfl : 1 ≤ Nat.floor (2 * ν₂' * (m : ℝ))
        · have : (r : ℝ) ≤ 2 * (1 + ν₂') * (m : ℝ) := by
            push_cast [r]
            linarith [show (t : ℝ) ≤ 2 * ν₂' * m by dsimp only [t]; rwa [max_eq_right hfl]]
          exact le_min (by exact_mod_cast this.trans hmk) (by exact_mod_cast this.trans hmnk)
        · have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
          have : 2 * m < k := by exact_mod_cast (by nlinarith : (2 * m : ℝ) < k)
          have : 2 * m < n - k := by exact_mod_cast (by nlinarith : (2 * m : ℝ) < (n - k : ℕ))
          exact le_min (by omega) (by omega)
      · rw [max_eq_left (by omega : 1 ≤ m)]; by_cases h1 : 2 * ν₂' * (m : ℝ) < 1
        · linarith [show (1 : ℝ) ≤ t by exact_mod_cast ht_pos]
        · push Not at h1
          have := Nat.lt_floor_add_one (2 * ν₂' * (m : ℝ))
          have : (1 : ℝ) ≤ (Nat.floor (2 * ν₂' * (m : ℝ)) : ℝ) := by
            exact_mod_cast Nat.le_floor (by norm_cast : ((1 : ℕ) : ℝ) ≤ 2 * ν₂' * (m : ℝ))
          have : (Nat.floor (2 * ν₂' * (m : ℝ)) : ℝ) ≤ t := by exact_mod_cast le_max_right 1 _
          linarith
  have hr_le_t : (r : ℝ) ≤ (4 / ν₂') * (t : ℝ) :=
    (by exact_mod_cast hr_le_4m : (r : ℝ) ≤ 4 * ((max m 1 : ℕ) : ℝ)).trans <|
      (show 4 * ((max m 1 : ℕ) : ℝ) = (4 / ν₂') * (ν₂' * ((max m 1 : ℕ) : ℝ)) by
        field_simp [hν₂'_pos.ne']).trans_le (mul_le_mul_of_nonneg_left ht_ge_ν₂m (by positivity))
  obtain ⟨𝒜, h𝒜_card, h𝒜_sep, h𝒜_up, h𝒜_low⟩ := exists_subset_packing (by omega : t ≤ r)
    (hr_le_min.trans ((min_le_left _ _).trans (le_max_left _ _)))
  have h𝒜_pos : (0 : ℝ) < 𝒜.card := Nat.cast_pos.mpr <| by
    by_contra h0; have h0' : 𝒜.card = 0 := by omega
    rw [h0', zero_mul, zero_mul] at h𝒜_low; exact absurd h𝒜_low (not_le.mpr (pow_pos hN_posN t))
  have hlog_𝒜 : (1 / 2) * ν₁' * ν₂' * ((max m 1 : ℕ) : ℝ) * Real.log n ≤ Real.log 𝒜.card := by
    have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_posN
    have hlog_ineq := Real.log_le_log (pow_pos hN_pos t)
      (by exact_mod_cast h𝒜_low : (N : ℝ) ^ t ≤ (𝒜.card : ℝ) * (r : ℝ) ^ t * (2 : ℝ) ^ r)
    rw [Real.log_pow, Real.log_mul (mul_pos h𝒜_pos (pow_pos hr_pos t)).ne' (by positivity),
      Real.log_mul h𝒜_pos.ne' (pow_pos hr_pos t).ne', Real.log_pow, Real.log_pow] at hlog_ineq
    have hlog_ratio : ν₁' * Real.log n - Real.log 4 ≤ Real.log N - Real.log r := by
      rw [← Real.log_div hN_pos.ne' hr_pos.ne']
      refine (show ν₁' * Real.log n - Real.log 4 = Real.log ((1 / 4 : ℝ) * (n : ℝ) ^ ν₁') by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hn_pos _).ne',
          Real.log_rpow hn_pos, one_div, Real.log_inv]; ring).trans_le <|
        Real.log_le_log (by positivity) <| (le_div_iff₀ hr_pos).mpr <|
          (mul_le_mul_of_nonneg_left hr_le_n (by positivity)).trans <|
          (by rw [show (1 / 4 : ℝ) * (n : ℝ) ^ ν₁' * (2 * (n : ℝ) ^ (1 - ν₁')) =
                (1 / 2 : ℝ) * ((n : ℝ) ^ ν₁' * (n : ℝ) ^ (1 - ν₁')) by ring,
                ← Real.rpow_add hn_pos]; norm_num; ring : _ = (n : ℝ) / 2).trans_le
            (by linarith [show (n : ℝ) ≤ 2 * (N : ℝ) by exact_mod_cast (by omega : n ≤ 2 * N)])
    have := (div_le_iff₀ hν₁'_pos).mp ((le_max_left _ _).trans hn_large)
    have := mul_le_mul_of_nonneg_left hlog_ratio (Nat.cast_nonneg t)
    have := mul_le_mul_of_nonneg_right hr_le_t (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have := mul_le_mul_of_nonneg_right ht_ge_ν₂m (by positivity : 0 ≤ (1 / 2) * ν₁' * Real.log n)
    nlinarith [show (0 : ℝ) ≤ t from Nat.cast_nonneg t]
  have h𝒜_ge4 : 4 ≤ 𝒜.card := by
    have := (div_le_iff₀ (mul_pos hν₁'_pos hν₂'_pos)).mp ((le_max_right _ _).trans hn_large)
    have : (1 : ℝ) ≤ ((max m 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right m 1
    exact_mod_cast (Real.log_le_log_iff (by norm_num) h𝒜_pos).mp
      (by nlinarith [mul_pos (mul_pos hν₁'_pos hν₂'_pos) hlogn_pos] : Real.log 4 ≤ Real.log 𝒜.card)
  obtain ⟨I, hc, hkI, hs, hd⟩ : ∃ I : Finset (Finset (Fin n)), I.card = 𝒜.card ∧
      (∀ S ∈ I, S.card = k) ∧ (∀ S₁ ∈ I, ∀ S₂ ∈ I, S₁ ≠ S₂ → 2 * (r + 1 - t) ≤ setHammingDist S₁ S₂)
      ∧ (∀ S₁ ∈ I, ∀ S₂ ∈ I, setHammingDist S₁ S₂ ≤ 2 * r) := by
    by_cases hkn_le : k ≤ n - k
    · exact embed_packing_of_le (max_eq_right hkn_le) (hr_le_min.trans (min_le_left _ _))
        hkn_le 𝒜 h𝒜_card h𝒜_sep
    · obtain ⟨J, hJcard, hJ_nk, hJ_sep, hJ_diam⟩ := embed_packing_of_le
        (show N = n - (n - k) by omega) (hr_le_min.trans (min_le_right _ _)) (by omega)
        𝒜 h𝒜_card h𝒜_sep
      have hsc (T₁ T₂ : Finset (Fin n)) : setHammingDist T₁ᶜ T₂ᶜ = setHammingDist T₁ T₂ := by
        rw [setHammingDist_def, setHammingDist_def]; congr 1
        ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
      refine ⟨J.image (·ᶜ), by rw [Finset.card_image_of_injective J compl_injective, hJcard],
        fun S hS ↦ by rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
                      rw [Finset.card_compl, Fintype.card_fin, hJ_nk T hT]; omega,
        fun S₁ h₁ S₂ h₂ hne ↦ by
          rcases Finset.mem_image.mp h₁ with ⟨T₁, hT₁, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨T₂, hT₂, rfl⟩
          rw [hsc]; exact hJ_sep T₁ hT₁ T₂ hT₂ (mt (congrArg _) hne),
        fun S₁ h₁ S₂ h₂ ↦ by
          rcases Finset.mem_image.mp h₁ with ⟨T₁, hT₁, rfl⟩
          rcases Finset.mem_image.mp h₂ with ⟨T₂, hT₂, rfl⟩
          rw [hsc]; exact hJ_diam T₁ hT₁ T₂ hT₂⟩
  exact ⟨I, hc ▸ h𝒜_ge4, hc ▸ h𝒜_up.trans ((Nat.pow_le_pow_left (by omega : N ≤ n) r).trans
    (Nat.pow_le_pow_right (by omega) hr_eq_m)), hc ▸ hlog_𝒜, hkI,
    fun S₁ h₁ S₂ h₂ hne ↦ (by omega : 4 * m < 2 * (r + 1 - t)).trans_le (hs S₁ h₁ S₂ h₂ hne),
    fun S₁ h₁ S₂ h₂ ↦ (hd S₁ h₁ S₂ h₂).trans (by omega)⟩


end Papers.arxiv_2507_09388
