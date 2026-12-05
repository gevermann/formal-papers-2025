module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Subhra Hazra, Frank den Hollander,
   Nelly Litvak, Azadeh Parvaneh, "The friendship paradox for trees", arXiv:2505.21774,
   https://arxiv.org/abs/2505.21774, DOI: https://doi.org/10.1214/26-ejp1575. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.TreeMeasure
public import Papers.arxiv_2505_21774.Defs

import PaperLib.Probability.BranchingProcess.SubtreeSLLN
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Infinite Galton–Watson Tree Densities and Edge-Type Correlations

This module formalizes the almost-sure limiting vertex-type densities, directed edge-type
correlations, joint probability representation, and marginal identities for infinite supercritical
Galton–Watson trees from R. S. Hazra, F. den Hollander, N. Litvak, and A. Parvaneh,
*"The friendship paradox for trees"* (`arXiv:2505.21774`, *Electron. J. Probab.* 2026):

1. **Vertex-type densities (Theorem 1.4(a)–(b))**:
   - `ballTypeCount_div_ulamHarrisBallSize_tendsto`: almost sure convergence of
     $N_m^\chi / N_m \to f^\chi$ under `SatisfiesOffspringCond μ`.
   - `sum_vertexTypeDensity`: $\sum_{\chi \in S} f^\chi = 1$.
2. **Edge-type correlations (Theorem 1.6(a)–(b))**:
   - `ballEdgeTypeCount_div_ulamHarrisBallSize_tendsto`: almost sure convergence of
     $N_m^{\tilde{\chi}\chi} / N_m \to f^{\tilde{\chi}\chi}$ under `SatisfiesOffspringCond μ`.
3. **Joint representation and marginals (Remark 1.7 / `AP-fxx`)**:
   - `edgeTypeCorrelation_eq_prod_measure`: both product-measure forms of $f^{\tilde{\chi}\chi}$.
   - `sum_left_edgeTypeCorrelation` and `sum_right_edgeTypeCorrelation`:
     $\sum_{\tilde{\chi}} f^{\tilde{\chi}\chi} = f^\chi$ and
     $\sum_{\chi} f^{\tilde{\chi}\chi} = \tilde{f}^{\tilde{\chi}}$.

All statements hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_21774

open Finset Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### 1. Measure, independence, and ball-decomposition helpers -/

section Helpers

private lemma measurableSet_signType_eq {α : Type*} [MeasurableSpace α] {f : α → ℝ}
    (hf : Measurable f) (χ : VertexType) :
    MeasurableSet {x : α | signType (f x) = χ} := by
  cases χ with
  | neg =>
    have h : {x : α | signType (f x) = .neg} = f ⁻¹' Set.Iio 0 := by ext x; simp
    exact h ▸ hf measurableSet_Iio
  | neutral =>
    have h : {x : α | signType (f x) = .neutral} = f ⁻¹' {0} := by ext x; simp
    exact h ▸ hf (measurableSet_singleton 0)
  | pos =>
    have h : {x : α | signType (f x) = .pos} = f ⁻¹' Set.Ioi 0 := by ext x; simp
    exact h ▸ hf measurableSet_Ioi

private lemma measurable_sum_range {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℕ} (hN : Measurable N) {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ Finset.range (N ω), f i ω) := by
  have hprod : Measurable (fun p : ℕ × Ω ↦ ∑ i ∈ Finset.range p.1, f i p.2) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦ hf i
  exact hprod.comp (hN.prodMk measurable_id)

private lemma measurable_natSum_range {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → ℕ} (hN : Measurable N) {f : ℕ → Ω → ℕ} (hf : ∀ i, Measurable (f i)) :
    Measurable (fun ω ↦ ∑ i ∈ Finset.range (N ω), f i ω) := by
  have hprod : Measurable (fun p : ℕ × Ω ↦ ∑ i ∈ Finset.range p.1, f i p.2) :=
    measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum (Finset.range n) fun i _ ↦ hf i
  exact hprod.comp (hN.prodMk measurable_id)

private lemma measurable_coe_nat_real : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top

private lemma measurable_natCast_eval (u : List ℕ) :
    Measurable (fun ω : List ℕ → ℕ ↦ (ω u : ℝ)) :=
  measurable_coe_nat_real.comp (measurable_pi_apply u)

private lemma measurableSet_eval_eq (u : List ℕ) (n : ℕ) :
    MeasurableSet {ω : List ℕ → ℕ | ω u = n} :=
  (measurable_pi_apply u : Measurable fun ω : List ℕ → ℕ ↦ ω u) (measurableSet_singleton n)

private lemma measureReal_prod_eq_tsum_left {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∑' x : α, μ.real {x} * ν.real (Prod.mk x ⁻¹' s) := by
  rw [Measure.real_def, Measure.prod_apply hs, lintegral_countable']
  have hne : ∀ x : α, ν (Prod.mk x ⁻¹' s) * μ {x} ≠ ⊤ := fun x ↦
    ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top μ _)
  rw [ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun x ↦ ?_
  rw [ENNReal.toReal_mul, mul_comm, Measure.real_def, Measure.real_def]

private lemma summable_measureReal_singleton {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] :
    Summable (fun x : α ↦ μ.real {x}) := by
  have htsum_ne : (∑' x : α, μ {x}) ≠ ⊤ := by
    have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at h
    rw [h]
    exact measure_ne_top μ Set.univ
  simpa [Measure.real_def] using ENNReal.summable_toReal htsum_ne

private lemma tsum_measureReal_singleton_eq_one (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∑' k : ℕ, μ.real {k} = 1 := by
  have h := Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  simp only [Set.indicator_univ] at h
  rw [← ENNReal.toReal_one, ← measure_univ (μ := μ), ← h,
    ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top μ {k})]
  rfl

private lemma isFiniteMeasure_natSizeBias (μ : Measure ℕ) :
    IsFiniteMeasure (natSizeBias μ) := by
  have : IsZeroOrProbabilityMeasure (natSizeBias μ) := by
    rw [natSizeBias_def]; exact Measure.isZeroOrProbabilityMeasure_weighted
  infer_instance

private lemma measureReal_natSizeBias_prod_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure ℕ) (ν : Measure α) [IsProbabilityMeasure ν] (s : Set (ℕ × α)) :
    ((natSizeBias μ).prod ν).real s ≤ 1 := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  have : IsZeroOrProbabilityMeasure (natSizeBias μ) := by
    rw [natSizeBias_def]; exact Measure.isZeroOrProbabilityMeasure_weighted
  calc
    ((natSizeBias μ).prod ν).real s ≤ ((natSizeBias μ).prod ν).real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    _ = (natSizeBias μ).real Set.univ * ν.real Set.univ := by
      rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul,
        ← Measure.real_def, ← Measure.real_def]
    _ ≤ 1 * 1 := mul_le_mul measureReal_le_one probReal_univ.le measureReal_nonneg zero_le_one
    _ = 1 := mul_one 1

private lemma summable_mul_of_le_one {α : Type*} {f g : α → ℝ}
    (hf : Summable f) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    Summable (fun x ↦ f x * g x) :=
  Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hf0 x) (hg0 x))
    (fun x ↦ mul_le_of_le_one_right (hf0 x) (hg1 x)) hf

private lemma tsum_mul_tsum_comm_of_nonneg {f g : ℕ → ℝ} {h : ℕ → ℕ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g)
    (hh0 : ∀ i j, 0 ≤ h i j) (hh1 : ∀ i j, h i j ≤ 1) :
    (∑' i : ℕ, f i * ∑' j : ℕ, g j * h i j) = ∑' j : ℕ, g j * ∑' i : ℕ, f i * h i j := by
  have hprod_bound : Summable (fun p : ℕ × ℕ ↦ f p.1 * g p.2) :=
    Summable.mul_of_nonneg hf hg hf0 hg0
  have hprod : Summable (Function.uncurry fun i j : ℕ ↦ f i * (g j * h i j)) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (hf0 p.1) (mul_nonneg (hg0 p.2) (hh0 p.1 p.2)))
      (fun p ↦ by
        simp only [Function.uncurry]
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (hf0 p.1) (hg0 p.2)) (hh1 p.1 p.2))
      hprod_bound
  have hlhs : (∑' i : ℕ, f i * ∑' j : ℕ, g j * h i j) =
      ∑' i : ℕ, ∑' j : ℕ, f i * (g j * h i j) := tsum_congr fun i ↦ tsum_mul_left.symm
  have hrhs : (∑' j : ℕ, g j * ∑' i : ℕ, f i * h i j) =
      ∑' j : ℕ, ∑' i : ℕ, f i * (g j * h i j) :=
    tsum_congr fun j ↦ by rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by ring
  rw [hlhs, hrhs]
  exact hprod.tsum_comm.symm

private lemma natSizeBias_real_singleton {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (n : ℕ) :
    (natSizeBias μ).real {n} = (n : ℝ) * μ.real {n} / offspringMean μ := by
  have hint := integral_natSizeBias_of_integrable h1 (({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)))
  have hL : ∫ k : ℕ, ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k ∂natSizeBias μ =
      (natSizeBias μ).real {n} := by
    rw [integral_indicator (measurableSet_singleton n), setIntegral_const, smul_eq_mul, mul_one]
  have hfun : (fun k : ℕ ↦ (k : ℝ) * ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k) =
      ({n} : Set ℕ).indicator (fun _ ↦ (n : ℝ)) := by
    ext k; by_cases hk : k = n <;> simp [hk]
  have hR : ∫ k : ℕ, (k : ℝ) * ({n} : Set ℕ).indicator (fun _ ↦ (1 : ℝ)) k ∂μ =
      μ.real {n} * (n : ℝ) := by
    rw [hfun, integral_indicator (measurableSet_singleton n), setIntegral_const, smul_eq_mul]
  rw [hL, hR, ← offspringMean_def] at hint
  rw [hint]
  ring

private lemma mul_measureReal_eq_offspringMean_mul_natSizeBias {μ : Measure ℕ}
    (h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (hm : 0 < offspringMean μ) (n : ℕ) :
    (n : ℝ) * μ.real {n} = offspringMean μ * (natSizeBias μ).real {n} := by
  rw [natSizeBias_real_singleton h1 n]
  field_simp [hm.ne']

private lemma integral_iUnion_nat_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} (hs : MeasurableSet s)
    {X : Ω → ℕ} (hX : Measurable X) {f : Ω → ℝ} (hf : IntegrableOn f s P) :
    ∫ ω in s, f ω ∂P = ∑' n : ℕ, ∫ ω in s ∩ {ω | X ω = n}, f ω ∂P := by
  have hsets : ∀ n : ℕ, MeasurableSet (s ∩ {ω | X ω = n}) := fun n ↦
    hs.inter (hX (measurableSet_singleton n))
  have hdisj : Pairwise fun m n : ℕ ↦
      Disjoint (s ∩ {ω | X ω = m}) (s ∩ {ω | X ω = n}) := by
    intro m n hmn
    rw [Set.disjoint_left]
    rintro ω ⟨_, hm⟩ ⟨_, hn⟩
    exact hmn (hm.symm.trans hn)
  have hunion : ⋃ n : ℕ, s ∩ {ω | X ω = n} = s := by ext ω; simp
  have hsum : IntegrableOn f (⋃ n : ℕ, s ∩ {ω | X ω = n}) P := by rwa [hunion]
  conv_lhs => rw [← hunion]
  rw [integral_iUnion hsets hdisj hsum]

private lemma gwTreeMeasure_real_eval_singleton (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : List ℕ) (n : ℕ) :
    (gwTreeMeasure μ).real {ω : List ℕ → ℕ | ω u = n} = μ.real {n} := by
  have hm := measurePreserving_eval_gwTreeMeasure μ u
  have hpre : {ω : List ℕ → ℕ | ω u = n} = (fun ω : List ℕ → ℕ ↦ ω u) ⁻¹' {n} := rfl
  rw [hpre, Measure.real_def, Measure.real_def,
    hm.measure_preimage (measurableSet_singleton n).nullMeasurableSet]

private lemma gwTreeMeasure_integral_ite_eval (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (u : List ℕ) (n : ℕ) :
    ∫ ω, (if ω u = n then (1 : ℝ) else 0) ∂gwTreeMeasure μ = μ.real {n} := by
  have hset : (fun ω : List ℕ → ℕ ↦ if ω u = n then (1 : ℝ) else 0) =
      {ω : List ℕ → ℕ | ω u = n}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator_apply]
  rw [hset, integral_indicator (measurableSet_eval_eq u n), setIntegral_const, smul_eq_mul,
    mul_one, gwTreeMeasure_real_eval_singleton]

private lemma gwTreeMeasure_integral_ite_sum (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {ψ : ℕ → List ℕ} (hψ : Function.Injective ψ) (s : Finset ℕ) (p : ℕ → Prop)
    [DecidablePred p] :
    ∫ ω, (if p (∑ j ∈ s, ω (ψ j)) then (1 : ℝ) else 0) ∂gwTreeMeasure μ =
      (μ.convolutionPower s.card).real {k : ℕ | p k} := by
  let P := gwTreeMeasure μ
  let Y : ℕ → (List ℕ → ℕ) → ℕ := fun j ω ↦ ω (ψ j)
  have hY_indep : iIndepFun Y P := (iIndepFun_eval_gwTreeMeasure μ).precomp hψ
  have hY_law : ∀ j : ℕ, HasLaw (Y j) μ P := fun j ↦
    (measurePreserving_eval_gwTreeMeasure μ (ψ j)).hasLaw
  have hsum_law : HasLaw (∑ j ∈ s, Y j) (μ.convolutionPower s.card) P :=
    hY_indep.hasLaw_finset_sum_convolutionPower hY_law s
  let S : (List ℕ → ℕ) → ℕ := fun ω ↦ ∑ j ∈ s, ω (ψ j)
  have hS_eq : (∑ j ∈ s, Y j) = S := by ext ω; simp [S, Y]
  rw [hS_eq] at hsum_law
  have hS_meas : Measurable S := Finset.measurable_sum s fun j _ ↦ measurable_pi_apply (ψ j)
  have hA_meas : MeasurableSet {k : ℕ | p k} := MeasurableSet.of_discrete
  have hset : (fun ω : List ℕ → ℕ ↦ if p (S ω) then (1 : ℝ) else 0) =
      (S ⁻¹' {k : ℕ | p k}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [Set.indicator_apply]
  rw [hset, integral_indicator (hS_meas hA_meas), setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.real_def, ← hsum_law.map_eq, Measure.map_apply hS_meas hA_meas]

private lemma sum_ulamHarrisBallFinset_succ (ω : List ℕ → ℕ) (m : ℕ) (f : List ℕ → ℝ) :
    ∑ u ∈ ulamHarrisBallFinset ω (m + 1), f u =
      f [] + ∑ v ∈ ulamHarrisBallFinset ω m, ∑ i ∈ Finset.range (ω v), f (v ++ [i]) := by
  have hnil : [] ∈ ulamHarrisBallFinset ω (m + 1) := by simp [mem_ulamHarrisBallFinset]
  have hbi : (ulamHarrisBallFinset ω (m + 1)).erase [] =
      (ulamHarrisBallFinset ω m).biUnion fun v ↦
        (Finset.range (ω v)).image (fun i ↦ v ++ [i]) := by
    ext w
    simp only [Finset.mem_erase, mem_ulamHarrisBallFinset, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨hwne, hwlen, hwalive⟩
      obtain ⟨v, i, rfl⟩ : ∃ v i, w = v ++ [i] := by
        cases w using List.reverseRecOn with
        | nil => exact absurd rfl hwne
        | append_singleton v i => exact ⟨v, i, rfl⟩
      rw [ulamHarrisAlive_snoc, Bool.and_eq_true, decide_eq_true_eq] at hwalive
      simp only [List.length_append, List.length_singleton] at hwlen
      exact ⟨v, ⟨by omega, hwalive.1⟩, i, hwalive.2, rfl⟩
    · rintro ⟨v, ⟨hvlen, hvalive⟩, i, hi, rfl⟩
      refine ⟨by simp, by simp; omega, ?_⟩
      rw [ulamHarrisAlive_snoc, hvalive, Bool.true_and, decide_eq_true_eq]; exact hi
  have hdisj : ((ulamHarrisBallFinset ω m : Set (List ℕ))).PairwiseDisjoint
      fun v ↦ (Finset.range (ω v)).image (fun i ↦ v ++ [i]) := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_range]
    rintro _ ⟨i₁, _, rfl⟩ ⟨i₂, _, heq⟩
    exact hne (List.append_inj_left' heq (by simp)).symm
  have hinj (v : List ℕ) : Set.InjOn (fun i ↦ v ++ [i]) (Finset.range (ω v)) := fun _ _ _ _ h ↦
    List.singleton_inj.mp (List.append_cancel_left h)
  rw [← Finset.add_sum_erase (ulamHarrisBallFinset ω (m + 1)) f hnil, hbi,
    Finset.sum_biUnion hdisj]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_image (by intro i₁ hi₁ i₂ hi₂ heq; exact hinj v hi₁ hi₂ heq)]

private lemma one_le_ulamHarrisBallSize (ω : List ℕ → ℕ) (R : ℕ) :
    (1 : ℝ) ≤ (ulamHarrisBallSize ω R : ℝ) := by
  have hnil : [] ∈ ulamHarrisBallFinset ω R := by simp [mem_ulamHarrisBallFinset]
  exact_mod_cast (by rw [ulamHarrisBallSize_apply]; exact Finset.card_pos.mpr ⟨[], hnil⟩ :
    1 ≤ ulamHarrisBallSize ω R)

private lemma tendsto_ballCount_div_ballSize_of_shiftSum
    {count shiftSum ballSize : ℕ → ℝ} {m W L B : ℝ} {d : ℕ}
    (hm : 1 < m) (hW : 0 < W) (hball_pos : ∀ R, 1 ≤ ballSize R)
    (hball_lim : Tendsto (fun R ↦ ballSize R / m ^ R) atTop (𝓝 (W * (m / (m - 1)))))
    (hshift_lim : Tendsto (fun R ↦ shiftSum R / ballSize R) atTop (𝓝 (m ^ d * L)))
    (hdiff : ∀ R, |count (R + d) - shiftSum R| ≤ B) :
    Tendsto (fun R ↦ count R / ballSize R) atTop (𝓝 L) := by
  have hm_pos : 0 < m := by linarith
  have hLB_pos : 0 < W * (m / (m - 1)) := by have : 0 < m - 1 := sub_pos.mpr hm; positivity
  have hball_atTop : Tendsto ballSize atTop atTop := by
    have hmul : Tendsto (fun R ↦ (ballSize R / m ^ R) * m ^ R) atTop atTop :=
      hball_lim.pos_mul_atTop hLB_pos (tendsto_pow_atTop_atTop_of_one_lt hm)
    refine hmul.congr' (Eventually.of_forall fun R ↦ ?_)
    have hpow_ne : m ^ R ≠ 0 := (pow_pos hm_pos R).ne'
    field_simp [hpow_ne]
  have hB_div_zero : Tendsto (fun R ↦ B / ballSize (R + d)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hball_atTop.comp (tendsto_add_atTop_nat d))
  have hratio_lim : Tendsto (fun R ↦ ballSize R / ballSize (R + d)) atTop (𝓝 ((m ^ d)⁻¹)) := by
    have hq : Tendsto (fun R ↦ ((ballSize R / m ^ R) / (ballSize (R + d) / m ^ (R + d))) *
        (m ^ d)⁻¹) atTop (𝓝 ((W * (m / (m - 1)) / (W * (m / (m - 1)))) * (m ^ d)⁻¹)) :=
      (hball_lim.div (hball_lim.comp (tendsto_add_atTop_nat d)) hLB_pos.ne').mul_const ((m ^ d)⁻¹)
    rw [div_self hLB_pos.ne', one_mul] at hq
    refine hq.congr' (Eventually.of_forall fun R ↦ ?_)
    have h1 : ballSize (R + d) ≠ 0 := (lt_of_lt_of_le zero_lt_one (hball_pos (R + d))).ne'
    have h2 : m ^ R ≠ 0 := (pow_pos hm_pos R).ne'
    have h3 : m ^ d ≠ 0 := (pow_pos hm_pos d).ne'
    rw [pow_add]; field_simp [h1, h2, h3]
  have hshift_div_lim : Tendsto (fun R ↦ shiftSum R / ballSize (R + d)) atTop (𝓝 L) := by
    have hmul : Tendsto (fun R ↦ (shiftSum R / ballSize R) * (ballSize R / ballSize (R + d)))
        atTop (𝓝 ((m ^ d * L) * (m ^ d)⁻¹)) := hshift_lim.mul hratio_lim
    have h3 : m ^ d ≠ 0 := (pow_pos hm_pos d).ne'
    rw [mul_assoc, mul_comm L ((m ^ d)⁻¹), ← mul_assoc, mul_inv_cancel₀ h3, one_mul] at hmul
    refine hmul.congr' (Eventually.of_forall fun R ↦ ?_)
    have h0 : ballSize R ≠ 0 := (lt_of_lt_of_le zero_lt_one (hball_pos R)).ne'
    field_simp [h0]
  have hsub_zero :
      Tendsto (fun R ↦ count (R + d) / ballSize (R + d) - shiftSum R / ballSize (R + d))
        atTop (𝓝 0) := by
    have hbound : ∀ R,
        -(B / ballSize (R + d)) ≤
          count (R + d) / ballSize (R + d) - shiftSum R / ballSize (R + d) ∧
        count (R + d) / ballSize (R + d) - shiftSum R / ballSize (R + d) ≤
          B / ballSize (R + d) := fun R ↦ by
      have hpos : 0 < ballSize (R + d) := lt_of_lt_of_le zero_lt_one (hball_pos (R + d))
      refine abs_le.mp ?_
      rw [← sub_div, abs_div, abs_of_pos hpos]
      exact div_le_div_of_nonneg_right (hdiff R) hpos.le
    have hneg : Tendsto (fun R ↦ -(B / ballSize (R + d))) atTop (𝓝 0) := by
      simpa using hB_div_zero.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hB_div_zero
      (fun R ↦ (hbound R).1) (fun R ↦ (hbound R).2)
  have hadd_lim : Tendsto (fun R ↦ count (R + d) / ballSize (R + d)) atTop (𝓝 L) := by
    have h := hsub_zero.add hshift_div_lim
    rw [zero_add] at h
    exact h.congr (fun R ↦ sub_add_cancel _ _)
  exact (tendsto_add_atTop_iff_nat d).mp hadd_lim

end Helpers

/-! ### 2. Limiting vertex-type densities (Theorem 1.4(a)–(b)) -/

section VertexTypeDensities

private noncomputable def rootChildSign (χ : VertexType) (tl i : ℕ) (ω : List ℕ → ℕ) : ℝ :=
  if signType ((tl : ℝ) + (∑ j ∈ Finset.range (ω [i]), (ω [i, j] : ℝ)) -
      (ω [i] : ℝ) * ((ω [i] : ℝ) + 1)) = χ then 1 else 0

private lemma measurable_rootChildSign (χ : VertexType) (tl i : ℕ) :
    Measurable (rootChildSign χ tl i) := by
  have hsum : Measurable (fun ω : List ℕ → ℕ ↦ ∑ j ∈ Finset.range (ω [i]), (ω [i, j] : ℝ)) :=
    measurable_sum_range (measurable_pi_apply [i]) fun j ↦ measurable_natCast_eval [i, j]
  have hdeg := measurable_natCast_eval [i]
  exact measurable_const.ite (measurableSet_signType_eq
    ((measurable_const.add hsum).sub (hdeg.mul (hdeg.add measurable_const))) χ) measurable_const

private noncomputable def rootChildTypeCount (χ : VertexType) (ω : List ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range (ω []), rootChildSign χ (ω []) i ω

private lemma measurable_rootChildTypeCount (χ : VertexType) :
    Measurable (rootChildTypeCount χ) := by
  refine measurable_sum_range (measurable_pi_apply []) fun i ↦ ?_
  have hsum : Measurable (fun ω : List ℕ → ℕ ↦ ∑ j ∈ Finset.range (ω [i]), (ω [i, j] : ℝ)) :=
    measurable_sum_range (measurable_pi_apply [i]) fun j ↦ measurable_natCast_eval [i, j]
  have h0 := measurable_natCast_eval []
  have h1 := measurable_natCast_eval [i]
  exact measurable_const.ite (measurableSet_signType_eq
    ((h0.add hsum).sub (h1.mul (h1.add measurable_const))) χ) measurable_const

private lemma rootChildTypeCount_nonneg (χ : VertexType) (ω : List ℕ → ℕ) :
    0 ≤ rootChildTypeCount χ ω :=
  Finset.sum_nonneg fun i _ ↦ by dsimp only [rootChildSign]; split_ifs <;> norm_num

private lemma rootChildTypeCount_le (χ : VertexType) (ω : List ℕ → ℕ) :
    rootChildTypeCount χ ω ≤ (ω [] : ℝ) := by
  calc
    ∑ i ∈ Finset.range (ω []), rootChildSign χ (ω []) i ω
      ≤ ∑ _i ∈ Finset.range (ω []), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by dsimp only [rootChildSign]; split_ifs <;> norm_num
    _ = (ω [] : ℝ) := by simp

private lemma integrable_rootChildTypeCount (μ : Measure ℕ) (hμ : HasFiniteOffspringMean μ)
    (χ : VertexType) : Integrable (rootChildTypeCount χ) (gwTreeMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.toIsProbabilityMeasure
  have hroot_int := (measurePreserving_eval_gwTreeMeasure μ []).integrable_comp_of_integrable
    hμ.integrable_natCast
  refine hroot_int.mono' (measurable_rootChildTypeCount χ).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rootChildTypeCount_nonneg χ ω)]
  exact rootChildTypeCount_le χ ω

private lemma childTypeProb_eval (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (χ : VertexType) (tk i k : ℕ) :
    ∫ ω, (if ω [] = tk then (1 : ℝ) else 0) * (if ω [i] = k then (1 : ℝ) else 0) *
      (if signType ((tk : ℝ) + (∑ j ∈ Finset.range k, (ω [i, j] : ℝ)) -
          (k : ℝ) * ((k : ℝ) + 1)) = χ then (1 : ℝ) else 0) ∂gwTreeMeasure μ =
      μ.real {tk} * μ.real {k} * (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := by
  let P := gwTreeMeasure μ
  let α : Fin 3 → Type | 0 => Unit | 1 => Unit | 2 => Finset.range k
  let φ : ∀ r : Fin 3, α r → List ℕ | 0, _ => [] | 1, _ => [i] | 2, j => [i, j.1]
  have hφ_inj : ∀ r : Fin 3, Function.Injective (φ r) := fun r ↦ by
    fin_cases r
    · exact fun a b _ ↦ Subsingleton.elim a b
    · exact fun a b _ ↦ Subsingleton.elim a b
    · exact fun a b hab ↦ Subtype.ext (by simpa [φ] using hab)
  have hφ_disj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (φ r₁)) (Set.range (φ r₂)) := by
    intro r₁ r₂ hr; rw [Set.disjoint_left]; rintro w ⟨a, rfl⟩ ⟨b, hab⟩
    fin_cases r₁ <;> fin_cases r₂ <;> simp [φ] at hr hab
  have hindep : iIndepFun (fun r (ω : List ℕ → ℕ) (a : α r) ↦ ω (φ r a)) P := by
    simpa [P, gwTreeMeasure_def] using
      iIndepFun_infinitePi_comp_of_pairwiseDisjoint (fun _ : List ℕ ↦ μ) φ hφ_inj hφ_disj
  let X : ∀ r : Fin 3, (List ℕ → ℕ) → (α r → ℕ) := fun r ω a ↦ ω (φ r a)
  let f : ∀ r : Fin 3, (α r → ℕ) → ℝ
    | 0, x => if x () = tk then 1 else 0
    | 1, x => if x () = k then 1 else 0
    | 2, x => if signType ((tk : ℝ) + (∑ j : Finset.range k, (x j : ℝ)) -
        (k : ℝ) * ((k : ℝ) + 1)) = χ then 1 else 0
  have hmX : ∀ r : Fin 3, AEMeasurable (X r) P := fun r ↦
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (φ r a)).aemeasurable
  have hf_aesm : ∀ r : Fin 3, AEStronglyMeasurable (f r) (P.map (X r)) := fun r ↦ by
    fin_cases r <;> exact (measurable_of_countable _).aestronglyMeasurable
  have hprod_eq := iIndepFun.integral_fun_prod_comp hindep hmX hf_aesm
  rw [Fin.prod_univ_three] at hprod_eq
  have h0 : (∫ ω, f 0 (X 0 ω) ∂P) = μ.real {tk} := by
    simpa [f, X, φ] using gwTreeMeasure_integral_ite_eval μ [] tk
  have h1 : (∫ ω, f 1 (X 1 ω) ∂P) = μ.real {k} := by
    simpa [f, X, φ] using gwTreeMeasure_integral_ite_eval μ [i] k
  have h2 : (∫ ω, f 2 (X 2 ω) ∂P) = (μ.convolutionPower k).real
      {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := by
    have hinj : Function.Injective (fun j : ℕ ↦ ([i, j] : List ℕ)) := fun _ _ h ↦ by simpa using h
    have hlaw := gwTreeMeasure_integral_ite_sum μ hinj (Finset.range k)
      (fun s ↦ signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ)
    rw [Finset.card_range] at hlaw
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hlaw
    dsimp only [f, X, φ]
    rw [Finset.sum_coe_sort (Finset.range k) (fun j ↦ (ω [i, j] : ℝ)), ← Nat.cast_sum]
  have heq : (fun ω : List ℕ → ℕ ↦ (if ω [] = tk then (1 : ℝ) else 0) *
      (if ω [i] = k then (1 : ℝ) else 0) * (if signType ((tk : ℝ) +
        (∑ j ∈ Finset.range k, (ω [i, j] : ℝ)) - (k : ℝ) * ((k : ℝ) + 1)) = χ
      then (1 : ℝ) else 0)) = fun ω ↦ ∏ r : Fin 3, f r (X r ω) := by
    ext ω; rw [Fin.prod_univ_three]
    dsimp only [f, X, φ]
    rw [Finset.sum_coe_sort (Finset.range k) (fun j ↦ (ω [i, j] : ℝ))]
  rw [heq, hprod_eq, h0, h1, h2]

private lemma integral_rootChildTypeCount (μ : Measure ℕ) (hμ : SatisfiesOffspringCond μ)
    (χ : VertexType) :
    ∫ ω, rootChildTypeCount χ ω ∂gwTreeMeasure μ = offspringMean μ * vertexTypeDensity μ χ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hfin : HasFiniteOffspringMean μ := hμ.hasFiniteOffspringMean
  have hm : 0 < offspringMean μ := zero_lt_one.trans hμ.one_lt_offspringMean
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  let P := gwTreeMeasure μ
  have hint := integrable_rootChildTypeCount μ hfin χ
  have h1 : ∫ ω, rootChildTypeCount χ ω ∂P =
      ∑' tk : ℕ, ∫ ω in {ω : List ℕ → ℕ | ω [] = tk}, rootChildTypeCount χ ω ∂P := by
    have h := integral_iUnion_nat_eq (s := Set.univ) MeasurableSet.univ (measurable_pi_apply [])
      hint.integrableOn
    simpa only [Set.univ_inter, Measure.restrict_univ] using h
  have htk_eq : ∀ tk : ℕ, (∫ ω in {ω : List ℕ → ℕ | ω [] = tk}, rootChildTypeCount χ ω ∂P) =
      (tk : ℝ) * μ.real {tk} * ∑' k : ℕ, μ.real {k} * (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := fun tk ↦ by
    have hset_tk := measurableSet_eval_eq [] tk
    have hg_int : ∀ i, IntegrableOn (rootChildSign χ tk i) {ω : List ℕ → ℕ | ω [] = tk} P :=
      fun i ↦ (integrable_const (1 : ℝ)).integrableOn.mono'
        (measurable_rootChildSign χ tk i).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by dsimp only [rootChildSign]; split_ifs <;> simp)
    have hcongr : Set.EqOn (rootChildTypeCount χ)
        (∑ i ∈ Finset.range tk, rootChildSign χ tk i) {ω : List ℕ → ℕ | ω [] = tk} := by
      intro ω hω; simp only [Set.mem_ofPred_eq] at hω
      simp [rootChildTypeCount, hω, Finset.sum_apply]
    rw [setIntegral_congr_fun hset_tk hcongr]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ hg_int i]
    have hi_eq : ∀ i : ℕ, (∫ ω in {ω : List ℕ → ℕ | ω [] = tk}, rootChildSign χ tk i ω ∂P) =
        μ.real {tk} * ∑' k : ℕ, μ.real {k} * (μ.convolutionPower k).real
          {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} := fun i ↦ by
      rw [integral_iUnion_nat_eq hset_tk (measurable_pi_apply [i]) (hg_int i)]
      have hk_eq : ∀ k : ℕ, (∫ ω in {ω : List ℕ → ℕ | ω [] = tk} ∩ {ω : List ℕ → ℕ | ω [i] = k},
          rootChildSign χ tk i ω ∂P) = μ.real {tk} * (μ.real {k} * (μ.convolutionPower k).real
            {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ}) := fun k ↦ by
        have hset_k := hset_tk.inter (measurableSet_eval_eq [i] k)
        have hcongr_k : Set.EqOn (rootChildSign χ tk i) (fun ω ↦ if signType ((tk : ℝ) +
            (∑ j ∈ Finset.range k, (ω [i, j] : ℝ)) - (k : ℝ) * ((k : ℝ) + 1)) = χ then (1 : ℝ)
            else 0) ({ω : List ℕ → ℕ | ω [] = tk} ∩ {ω : List ℕ → ℕ | ω [i] = k}) := by
          intro ω hω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
          simp [rootChildSign, hω.2]
        rw [setIntegral_congr_fun hset_k hcongr_k, ← integral_indicator hset_k]
        have hind_eq : ({ω : List ℕ → ℕ | ω [] = tk} ∩ {ω : List ℕ → ℕ | ω [i] = k}).indicator
            (fun ω ↦ if signType ((tk : ℝ) + (∑ j ∈ Finset.range k, (ω [i, j] : ℝ)) -
              (k : ℝ) * ((k : ℝ) + 1)) = χ then (1 : ℝ) else 0) = fun ω ↦
            (if ω [] = tk then (1 : ℝ) else 0) * (if ω [i] = k then (1 : ℝ) else 0) *
            (if signType ((tk : ℝ) + (∑ j ∈ Finset.range k, (ω [i, j] : ℝ)) -
              (k : ℝ) * ((k : ℝ) + 1)) = χ then (1 : ℝ) else 0) := by
          ext ω; by_cases h0 : ω [] = tk <;> by_cases h1 : ω [i] = k <;> simp [h0, h1]
        rw [hind_eq]; simpa [mul_assoc] using childTypeProb_eval μ χ tk i k
      simp_rw [hk_eq, tsum_mul_left]
    simp_rw [hi_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [h1]; simp_rw [htk_eq]
  have hsb : ∀ tk : ℕ, (tk : ℝ) * μ.real {tk} * ∑' k : ℕ, μ.real {k} *
      (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ} =
      offspringMean μ * ((natSizeBias μ).real {tk} * ∑' k : ℕ, μ.real {k} *
        (μ.convolutionPower k).real
          {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ}) := fun tk ↦ by
    rw [mul_measureReal_eq_offspringMean_mul_natSizeBias hfin.integrable_natCast hm tk, mul_assoc]
  simp_rw [hsb, tsum_mul_left]
  congr 1
  rw [tsum_mul_tsum_comm_of_nonneg (fun _ ↦ measureReal_nonneg)
    (summable_measureReal_singleton (natSizeBias μ))
    (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton μ)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one), vertexTypeDensity_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower k)
    MeasurableSet.of_discrete]
  rfl

private lemma ballTypeCount_succ_sub_ballShiftSum (ω : List ℕ → ℕ) (m : ℕ) (χ : VertexType) :
    |(ballTypeCount ω (m + 1) χ : ℝ) -
        ∑ v ∈ ulamHarrisBallFinset ω m, rootChildTypeCount χ (ulamHarrisShift v ω)| ≤
      1 + 2 * (ω [] : ℝ) := by
  let f : List ℕ → ℝ := fun u ↦ if gwVertexType ω u = χ then 1 else 0
  have hball_eq : (ballTypeCount ω (m + 1) χ : ℝ) = ∑ u ∈ ulamHarrisBallFinset ω (m + 1), f u := by
    rw [ballTypeCount_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [f]; split_ifs <;> simp
  have hnil : [] ∈ ulamHarrisBallFinset ω m := by simp [mem_ulamHarrisBallFinset]
  have hsplit : (ballTypeCount ω (m + 1) χ : ℝ) = f [] + (∑ i ∈ Finset.range (ω []), f [i]) +
      ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], ∑ i ∈ Finset.range (ω v), f (v ++ [i]) := by
    rw [hball_eq, sum_ulamHarrisBallFinset_succ,
      ← Finset.add_sum_erase (ulamHarrisBallFinset ω m) _ hnil, add_assoc]
    simp
  have hshift_nonroot :
      ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], ∑ i ∈ Finset.range (ω v), f (v ++ [i]) =
        ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], rootChildTypeCount χ (ulamHarrisShift v ω) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_erase, mem_ulamHarrisBallFinset] at hv
    dsimp only [rootChildTypeCount]
    simp only [ulamHarrisShift_apply, List.append_nil]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    dsimp only [f, rootChildSign]
    refine if_congr ?_ rfl rfl
    rw [gwVertexType_append_snoc_eq hv.2.2 hv.1 hi]
    simp only [ulamHarrisShift_apply, List.append_nil]
  have hshift_split :
      ∑ v ∈ ulamHarrisBallFinset ω m, rootChildTypeCount χ (ulamHarrisShift v ω) =
        rootChildTypeCount χ ω +
          ∑ v ∈ (ulamHarrisBallFinset ω m).erase [],
            rootChildTypeCount χ (ulamHarrisShift v ω) := by
    rw [← Finset.add_sum_erase (ulamHarrisBallFinset ω m)
      (fun v ↦ rootChildTypeCount χ (ulamHarrisShift v ω)) hnil, ulamHarrisShift_nil]
  rw [hsplit, hshift_nonroot, hshift_split]
  have hdiff_eq : f [] + (∑ i ∈ Finset.range (ω []), f [i]) +
      (∑ v ∈ (ulamHarrisBallFinset ω m).erase [], rootChildTypeCount χ (ulamHarrisShift v ω)) -
      (rootChildTypeCount χ ω +
        ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], rootChildTypeCount χ (ulamHarrisShift v ω)) =
      f [] + (∑ i ∈ Finset.range (ω []), f [i]) - rootChildTypeCount χ ω := by ring
  rw [hdiff_eq]
  have hf0 : 0 ≤ f [] ∧ f [] ≤ 1 := by dsimp only [f]; split_ifs <;> norm_num
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (ω []), f [i] :=
    Finset.sum_nonneg fun i _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hsum1 : ∑ i ∈ Finset.range (ω []), f [i] ≤ (ω [] : ℝ) := by
    calc ∑ i ∈ Finset.range (ω []), f [i] ≤ ∑ _i ∈ Finset.range (ω []), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by dsimp only [f]; split_ifs <;> norm_num
      _ = (ω [] : ℝ) := by simp
  have hrc0 := rootChildTypeCount_nonneg χ ω
  have hrc1 := rootChildTypeCount_le χ ω
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 1.4(a)–(b)**: for an infinite Galton–Watson tree whose offspring distribution `μ`
satisfies `SatisfiesOffspringCond μ`, the ball empirical density $N_m^\chi / N_m$ of every vertex
type $\chi \in S$ converges $\mathrm{GW}(\mu)$-almost surely to `vertexTypeDensity μ χ`. -/
theorem ballTypeCount_div_ulamHarrisBallSize_tendsto (μ : Measure ℕ)
    (hμ : SatisfiesOffspringCond μ) (χ : VertexType) :
    ∀ᵐ ω ∂gwTreeMeasure μ,
      Tendsto (fun m ↦ (ballTypeCount ω m χ : ℝ) / (ulamHarrisBallSize ω m : ℝ))
        atTop (𝓝 (vertexTypeDensity μ χ)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hm : 1 < offspringMean μ := hμ.one_lt_offspringMean
  have hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ := hμ.integrable_mul_log
  have hfin : HasFiniteOffspringMean μ := hμ.hasFiniteOffspringMean
  have hae_pos := ae_pos_gwMartingaleLimit_of_llogl μ hm hlog hμ.measure_zero
  have hae_ball := ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl μ hm hlog
  have hae_slln := ae_tendsto_ballShiftSum_div_ballSize_of_llogl μ hm hlog
    (measurable_rootChildTypeCount χ) (integrable_rootChildTypeCount μ hfin χ)
  filter_upwards [hae_pos, hae_ball, hae_slln] with ω hW_pos hball_lim hslln
  have hslln' : Tendsto (fun m ↦ (∑ v ∈ ulamHarrisBallFinset ω m,
      rootChildTypeCount χ (ulamHarrisShift v ω)) / (ulamHarrisBallSize ω m : ℝ))
      atTop (𝓝 (offspringMean μ ^ 1 * vertexTypeDensity μ χ)) := by
    rw [pow_one, ← integral_rootChildTypeCount μ hμ χ]; exact hslln hW_pos
  exact tendsto_ballCount_div_ballSize_of_shiftSum hm hW_pos
    (fun m ↦ one_le_ulamHarrisBallSize ω m) hball_lim hslln'
    (fun m ↦ ballTypeCount_succ_sub_ballShiftSum ω m χ)

/-- Under `SatisfiesOffspringCond μ`, the limiting vertex-type densities sum to `1`. -/
theorem sum_vertexTypeDensity (μ : Measure ℕ) (hμ : SatisfiesOffspringCond μ) :
    ∑ χ : VertexType, vertexTypeDensity μ χ = 1 := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂gwTreeMeasure μ, ∀ χ : VertexType,
      Tendsto (fun m ↦ (ballTypeCount ω m χ : ℝ) / (ulamHarrisBallSize ω m : ℝ))
        atTop (𝓝 (vertexTypeDensity μ χ)) :=
    ae_all_iff.mpr (ballTypeCount_div_ulamHarrisBallSize_tendsto μ hμ)
  obtain ⟨ω, hω⟩ := hae.exists
  have hsum_tendsto : Tendsto (fun m ↦ ∑ χ : VertexType,
      (ballTypeCount ω m χ : ℝ) / (ulamHarrisBallSize ω m : ℝ))
      atTop (𝓝 (∑ χ : VertexType, vertexTypeDensity μ χ)) := by
    simp only [sum_vertexType]
    exact ((hω .neg).add (hω .neutral)).add (hω .pos)
  have hconst : (fun m ↦ ∑ χ : VertexType,
      (ballTypeCount ω m χ : ℝ) / (ulamHarrisBallSize ω m : ℝ)) = fun _ ↦ (1 : ℝ) := by
    ext m; rw [← Finset.sum_div, ← Nat.cast_sum, sum_ballTypeCount]
    exact div_self (lt_of_lt_of_le zero_lt_one (one_le_ulamHarrisBallSize ω m)).ne'
  rw [hconst] at hsum_tendsto
  exact tendsto_nhds_unique hsum_tendsto tendsto_const_nhds

end VertexTypeDensities

/-! ### 3. Limiting directed edge-type correlations (Theorem 1.6(a)–(b)) -/

section EdgeTypeCorrelations

private noncomputable def childEdgeTerm (χ₁ χ₂ : VertexType) (tl i : ℕ)
    (ω : List ℕ → ℕ) : ℝ :=
  if signType ((tl : ℝ) + (∑ r ∈ Finset.range (ω [i]), (ω [i, r] : ℝ)) -
      (ω [i] : ℝ) * ((ω [i] : ℝ) + 1)) = χ₁ then
    ∑ j ∈ Finset.range (ω [i]),
      if signType ((ω [i] : ℝ) + (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
          (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then 1 else 0
  else 0

private lemma measurable_childEdgeTerm (χ₁ χ₂ : VertexType) (tl i : ℕ) :
    Measurable (childEdgeTerm χ₁ χ₂ tl i) := by
  have hsum_r := measurable_sum_range (measurable_pi_apply [i]) fun r ↦
    measurable_natCast_eval [i, r]
  have hdeg_i := measurable_natCast_eval [i]
  have hgc : ∀ j : ℕ, Measurable (fun ω : List ℕ → ℕ ↦
      if signType ((ω [i] : ℝ) + (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
          (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0) := fun j ↦ by
    have hsum_s := measurable_sum_range (measurable_pi_apply [i, j]) fun s ↦
      measurable_natCast_eval [i, j, s]
    have hdeg_ij := measurable_natCast_eval [i, j]
    exact measurable_const.ite (measurableSet_signType_eq
      ((hdeg_i.add hsum_s).sub (hdeg_ij.mul (hdeg_ij.add measurable_const))) χ₂) measurable_const
  exact (measurable_sum_range (measurable_pi_apply [i]) hgc).ite
    (measurableSet_signType_eq ((measurable_const (a := (tl : ℝ)).add hsum_r).sub
      (hdeg_i.mul (hdeg_i.add (measurable_const (a := (1 : ℝ)))))) χ₁)
    measurable_const

private noncomputable def grandchildEdgeTerm (χ₁ χ₂ : VertexType) (tl i tk j : ℕ)
    (ω : List ℕ → ℕ) : ℝ :=
  (if signType ((tl : ℝ) + (∑ r ∈ Finset.range tk, (ω [i, r] : ℝ)) -
      (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
  (if signType ((tk : ℝ) + (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
      (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0)

private lemma measurable_grandchildEdgeTerm (χ₁ χ₂ : VertexType) (tl i tk j : ℕ) :
    Measurable (grandchildEdgeTerm χ₁ χ₂ tl i tk j) := by
  have hsum_r := Finset.measurable_sum (Finset.range tk) fun r _ ↦ measurable_natCast_eval [i, r]
  have hsum_s := measurable_sum_range (measurable_pi_apply [i, j]) fun s ↦
    measurable_natCast_eval [i, j, s]
  have hdeg_ij := measurable_natCast_eval [i, j]
  exact (measurable_const.ite (measurableSet_signType_eq
      ((measurable_const.add hsum_r).sub measurable_const) χ₁) measurable_const).mul
    (measurable_const.ite (measurableSet_signType_eq
      ((measurable_const.add hsum_s).sub (hdeg_ij.mul (hdeg_ij.add measurable_const))) χ₂)
      measurable_const)

private noncomputable def rootGrandchildEdgeTypeCount (χ₁ χ₂ : VertexType)
    (ω : List ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.range (ω []), childEdgeTerm χ₁ χ₂ (ω []) i ω

private lemma measurable_rootGrandchildEdgeTypeCount (χ₁ χ₂ : VertexType) :
    Measurable (rootGrandchildEdgeTypeCount χ₁ χ₂) := by
  refine measurable_sum_range (measurable_pi_apply []) fun i ↦ ?_
  have h0 := measurable_natCast_eval []
  have hsum_r := measurable_sum_range (measurable_pi_apply [i]) fun r ↦
    measurable_natCast_eval [i, r]
  have hdeg_i := measurable_natCast_eval [i]
  have hgc : ∀ j : ℕ, Measurable (fun ω : List ℕ → ℕ ↦
      if signType ((ω [i] : ℝ) + (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
          (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0) := fun j ↦ by
    have hsum_s := measurable_sum_range (measurable_pi_apply [i, j]) fun s ↦
      measurable_natCast_eval [i, j, s]
    have hdeg_ij := measurable_natCast_eval [i, j]
    exact measurable_const.ite (measurableSet_signType_eq
      ((hdeg_i.add hsum_s).sub (hdeg_ij.mul (hdeg_ij.add measurable_const))) χ₂) measurable_const
  exact (measurable_sum_range (measurable_pi_apply [i]) hgc).ite
    (measurableSet_signType_eq ((h0.add hsum_r).sub (hdeg_i.mul (hdeg_i.add measurable_const))) χ₁)
    measurable_const

private lemma rootGrandchildEdgeTypeCount_nonneg (χ₁ χ₂ : VertexType) (ω : List ℕ → ℕ) :
    0 ≤ rootGrandchildEdgeTypeCount χ₁ χ₂ ω :=
  Finset.sum_nonneg fun i _ ↦ by
    dsimp only [childEdgeTerm]
    split_ifs
    · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
    · exact le_rfl

private lemma ulamHarrisGenSize_two_eq (ω : List ℕ → ℕ) :
    ulamHarrisGenSize ω 2 = ∑ i ∈ Finset.range (ω []), ω [i] := by
  rw [ulamHarrisGenSize_succ_eq_sum_ulamHarrisShift ω 1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ulamHarrisGenSize_one, ulamHarrisShift_apply, List.append_nil]

private lemma rootGrandchildEdgeTypeCount_le (χ₁ χ₂ : VertexType) (ω : List ℕ → ℕ) :
    rootGrandchildEdgeTypeCount χ₁ χ₂ ω ≤ (ulamHarrisGenSize ω 2 : ℝ) := by
  rw [ulamHarrisGenSize_two_eq, Nat.cast_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  dsimp only [childEdgeTerm]
  split_ifs
  · calc ∑ j ∈ Finset.range (ω [i]), (if signType ((ω [i] : ℝ) +
          (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
          (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0)
        ≤ ∑ _j ∈ Finset.range (ω [i]), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
      _ = (ω [i] : ℝ) := by simp
  · exact Nat.cast_nonneg _

private lemma integrable_rootGrandchildEdgeTypeCount (μ : Measure ℕ)
    (hμ : HasFiniteOffspringMean μ) (χ₁ χ₂ : VertexType) :
    Integrable (rootGrandchildEdgeTypeCount χ₁ χ₂) (gwTreeMeasure μ) := by
  have : IsProbabilityMeasure μ := hμ.toIsProbabilityMeasure
  refine (integrable_ulamHarrisGenSize μ 2).mono'
    (measurable_rootGrandchildEdgeTypeCount χ₁ χ₂).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (rootGrandchildEdgeTypeCount_nonneg χ₁ χ₂ ω)]
  exact rootGrandchildEdgeTypeCount_le χ₁ χ₂ ω

private lemma grandchildEdgeTypeProb_eval (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (χ₁ χ₂ : VertexType) (tl i tk j k : ℕ) (hj : j ∈ Finset.range tk) :
    ∫ ω, (if ω [] = tl then (1 : ℝ) else 0) * (if ω [i] = tk then (1 : ℝ) else 0) *
      (if ω [i, j] = k then (1 : ℝ) else 0) *
      (if signType ((tl : ℝ) + (k : ℝ) +
          (∑ r ∈ (Finset.range tk).erase j, (ω [i, r] : ℝ)) -
          (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
      (if signType ((tk : ℝ) + (∑ s ∈ Finset.range k, (ω [i, j, s] : ℝ)) -
          (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0) ∂gwTreeMeasure μ =
      μ.real {tl} * μ.real {tk} * μ.real {k} *
        (μ.convolutionPower (tk - 1)).real
          {s : ℕ | signType ((tl : ℝ) + (k : ℝ) + (s : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
        (μ.convolutionPower k).real
          {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := by
  let P := gwTreeMeasure μ
  let α : Fin 5 → Type
    | 0 => Unit | 1 => Unit | 2 => Unit
    | 3 => ((Finset.range tk).erase j : Finset ℕ) | 4 => Finset.range k
  let φ : ∀ r : Fin 5, α r → List ℕ
    | 0, _ => [] | 1, _ => [i] | 2, _ => [i, j] | 3, r => [i, r.1] | 4, s => [i, j, s.1]
  have hφ_inj : ∀ r : Fin 5, Function.Injective (φ r) := fun r ↦ by
    fin_cases r
    · exact fun a b _ ↦ Subsingleton.elim a b
    · exact fun a b _ ↦ Subsingleton.elim a b
    · exact fun a b _ ↦ Subsingleton.elim a b
    · exact fun a b hab ↦ Subtype.ext (by simpa [φ] using hab)
    · exact fun a b hab ↦ Subtype.ext (by simpa [φ] using hab)
  have hφ_disj : Pairwise fun r₁ r₂ ↦ Disjoint (Set.range (φ r₁)) (Set.range (φ r₂)) := by
    intro r₁ r₂ hr; rw [Set.disjoint_left]; rintro w ⟨a, rfl⟩ ⟨b, hab⟩
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp only [α, φ] at a b hab
    all_goals try exact absurd rfl hr
    all_goals try
      (have hlen := congrArg List.length hab
       simp only [List.length_cons, List.length_nil] at hlen
       omega)
    · exact (Finset.mem_erase.mp b.2).1 (Option.some.inj (congrArg (fun l : List ℕ ↦ l[1]?) hab))
    · exact (Finset.mem_erase.mp a.2).1
        (Option.some.inj (congrArg (fun l : List ℕ ↦ l[1]?) hab.symm))
  have hindep : iIndepFun (fun r (ω : List ℕ → ℕ) (a : α r) ↦ ω (φ r a)) P := by
    simpa [P, gwTreeMeasure_def] using
      iIndepFun_infinitePi_comp_of_pairwiseDisjoint (fun _ : List ℕ ↦ μ) φ hφ_inj hφ_disj
  let X : ∀ r : Fin 5, (List ℕ → ℕ) → (α r → ℕ) := fun r ω a ↦ ω (φ r a)
  let f : ∀ r : Fin 5, (α r → ℕ) → ℝ
    | 0, x => if x () = tl then 1 else 0
    | 1, x => if x () = tk then 1 else 0
    | 2, x => if x () = k then 1 else 0
    | 3, x => if signType ((tl : ℝ) + (k : ℝ) +
        (∑ r : ((Finset.range tk).erase j : Finset ℕ), (x r : ℝ)) -
        (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then 1 else 0
    | 4, x => if signType ((tk : ℝ) + (∑ s : Finset.range k, (x s : ℝ)) -
        (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then 1 else 0
  have hmX : ∀ r : Fin 5, AEMeasurable (X r) P := fun r ↦
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (φ r a)).aemeasurable
  have hf_aesm : ∀ r : Fin 5, AEStronglyMeasurable (f r) (P.map (X r)) := fun r ↦ by
    fin_cases r <;> exact (measurable_of_countable _).aestronglyMeasurable
  have hprod_eq := iIndepFun.integral_fun_prod_comp hindep hmX hf_aesm
  rw [Fin.prod_univ_five] at hprod_eq
  have h0 : (∫ ω, f 0 (X 0 ω) ∂P) = μ.real {tl} := by
    simpa [f, X, φ] using gwTreeMeasure_integral_ite_eval μ [] tl
  have h1 : (∫ ω, f 1 (X 1 ω) ∂P) = μ.real {tk} := by
    simpa [f, X, φ] using gwTreeMeasure_integral_ite_eval μ [i] tk
  have h2 : (∫ ω, f 2 (X 2 ω) ∂P) = μ.real {k} := by
    simpa [f, X, φ] using gwTreeMeasure_integral_ite_eval μ [i, j] k
  have h3 : (∫ ω, f 3 (X 3 ω) ∂P) = (μ.convolutionPower (tk - 1)).real
      {s : ℕ | signType ((tl : ℝ) + (k : ℝ) + (s : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} := by
    have hinj : Function.Injective (fun r : ℕ ↦ ([i, r] : List ℕ)) := fun _ _ h ↦ by simpa using h
    have hlaw := gwTreeMeasure_integral_ite_sum μ hinj ((Finset.range tk).erase j)
      (fun s ↦ signType ((tl : ℝ) + (k : ℝ) + (s : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁)
    rw [Finset.card_erase_of_mem hj, Finset.card_range] at hlaw
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hlaw
    dsimp only [f, X, φ]
    rw [Finset.sum_coe_sort ((Finset.range tk).erase j) (fun r ↦ (ω [i, r] : ℝ)), ← Nat.cast_sum]
  have h4 : (∫ ω, f 4 (X 4 ω) ∂P) = (μ.convolutionPower k).real
      {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := by
    have hinj : Function.Injective (fun s : ℕ ↦ ([i, j, s] : List ℕ)) :=
      fun _ _ h ↦ by simpa using h
    have hlaw := gwTreeMeasure_integral_ite_sum μ hinj (Finset.range k)
      (fun s ↦ signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂)
    rw [Finset.card_range] at hlaw
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hlaw
    dsimp only [f, X, φ]
    rw [Finset.sum_coe_sort (Finset.range k) (fun s ↦ (ω [i, j, s] : ℝ)), ← Nat.cast_sum]
  have heq : (fun ω : List ℕ → ℕ ↦ (if ω [] = tl then (1 : ℝ) else 0) *
      (if ω [i] = tk then (1 : ℝ) else 0) * (if ω [i, j] = k then (1 : ℝ) else 0) *
      (if signType ((tl : ℝ) + (k : ℝ) +
          (∑ r ∈ (Finset.range tk).erase j, (ω [i, r] : ℝ)) -
          (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
      (if signType ((tk : ℝ) + (∑ s ∈ Finset.range k, (ω [i, j, s] : ℝ)) -
          (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0)) =
      fun ω ↦ ∏ r : Fin 5, f r (X r ω) := by
    ext ω; rw [Fin.prod_univ_five]
    dsimp only [f, X, φ]
    rw [Finset.sum_coe_sort ((Finset.range tk).erase j) (fun r ↦ (ω [i, r] : ℝ)),
      Finset.sum_coe_sort (Finset.range k) (fun s ↦ (ω [i, j, s] : ℝ))]
  rw [heq, hprod_eq, h0, h1, h2, h3, h4]

private lemma integral_rootGrandchildEdgeTypeCount (μ : Measure ℕ)
    (hμ : SatisfiesOffspringCond μ) (χ₁ χ₂ : VertexType) :
    ∫ ω, rootGrandchildEdgeTypeCount χ₁ χ₂ ω ∂gwTreeMeasure μ =
      (offspringMean μ) ^ 2 * edgeTypeCorrelation μ χ₁ χ₂ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hfin : HasFiniteOffspringMean μ := hμ.hasFiniteOffspringMean
  have hm : 0 < offspringMean μ := zero_lt_one.trans hμ.one_lt_offspringMean
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  let P := gwTreeMeasure μ
  let P₁ : ℕ → ℕ → ℕ → ℝ := fun tl tk k ↦ (μ.convolutionPower (tk - 1)).real
    {s : ℕ | signType ((tl : ℝ) + (k : ℝ) + (s : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁}
  let P₂ : ℕ → ℕ → ℝ := fun tk k ↦ (μ.convolutionPower k).real
    {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}
  have hint := integrable_rootGrandchildEdgeTypeCount μ hfin χ₁ χ₂
  have h1 : ∫ ω, rootGrandchildEdgeTypeCount χ₁ χ₂ ω ∂P =
      ∑' tl : ℕ, ∫ ω in {ω : List ℕ → ℕ | ω [] = tl},
        rootGrandchildEdgeTypeCount χ₁ χ₂ ω ∂P := by
    have h := integral_iUnion_nat_eq (s := Set.univ) MeasurableSet.univ (measurable_pi_apply [])
      hint.integrableOn
    simpa only [Set.univ_inter, Measure.restrict_univ] using h
  have htl_eq : ∀ tl : ℕ,
      (∫ ω in {ω : List ℕ → ℕ | ω [] = tl}, rootGrandchildEdgeTypeCount χ₁ χ₂ ω ∂P) =
        (tl : ℝ) * μ.real {tl} * ∑' tk : ℕ, (tk : ℝ) * μ.real {tk} *
          ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k := fun tl ↦ by
    let E_tl : Set (List ℕ → ℕ) := {ω | ω [] = tl}
    have hset_tl : MeasurableSet E_tl := measurableSet_eval_eq [] tl
    have hchild_int : ∀ i, IntegrableOn (childEdgeTerm χ₁ χ₂ tl i) E_tl P := fun i ↦ by
      have hωi := (measurePreserving_eval_gwTreeMeasure μ [i]).integrable_comp_of_integrable
        hfin.integrable_natCast
      refine hωi.integrableOn.mono' (measurable_childEdgeTerm χ₁ χ₂ tl i).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      have h0 : 0 ≤ childEdgeTerm χ₁ χ₂ tl i ω := by
        dsimp only [childEdgeTerm]
        split_ifs
        · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> norm_num
        · exact le_rfl
      rw [Real.norm_of_nonneg h0]; dsimp only [childEdgeTerm]
      split_ifs
      · calc ∑ j ∈ Finset.range (ω [i]), (if signType ((ω [i] : ℝ) +
              (∑ s ∈ Finset.range (ω [i, j]), (ω [i, j, s] : ℝ)) -
              (ω [i, j] : ℝ) * ((ω [i, j] : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0)
            ≤ ∑ _j ∈ Finset.range (ω [i]), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ by split_ifs <;> norm_num
          _ = (ω [i] : ℝ) := by simp
      · exact Nat.cast_nonneg _
    have hcongr_tl : Set.EqOn (rootGrandchildEdgeTypeCount χ₁ χ₂)
        (∑ i ∈ Finset.range tl, childEdgeTerm χ₁ χ₂ tl i) E_tl := by
      intro ω hω; simp only [E_tl, Set.mem_ofPred_eq] at hω
      simp [rootGrandchildEdgeTypeCount, hω, Finset.sum_apply]
    rw [setIntegral_congr_fun hset_tl hcongr_tl]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ ↦ hchild_int i]
    have hi_eq : ∀ i : ℕ, (∫ ω in E_tl, childEdgeTerm χ₁ χ₂ tl i ω ∂P) =
        μ.real {tl} * ∑' tk : ℕ, (tk : ℝ) * μ.real {tk} *
          ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k := fun i ↦ by
      rw [integral_iUnion_nat_eq hset_tl (measurable_pi_apply [i]) (hchild_int i)]
      have htk_inner : ∀ tk : ℕ, (∫ ω in E_tl ∩ {ω | ω [i] = tk},
          childEdgeTerm χ₁ χ₂ tl i ω ∂P) = μ.real {tl} * ((tk : ℝ) * μ.real {tk} *
            ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k) := fun tk ↦ by
        let E_tk : Set (List ℕ → ℕ) := E_tl ∩ {ω | ω [i] = tk}
        have hset_tk : MeasurableSet E_tk := hset_tl.inter (measurableSet_eval_eq [i] tk)
        have hgc_int : ∀ j, IntegrableOn (grandchildEdgeTerm χ₁ χ₂ tl i tk j) E_tk P := fun j ↦
          (integrable_const (1 : ℝ)).integrableOn.mono'
            (measurable_grandchildEdgeTerm χ₁ χ₂ tl i tk j).aestronglyMeasurable
            (Eventually.of_forall fun ω ↦ by
              have h01 : 0 ≤ grandchildEdgeTerm χ₁ χ₂ tl i tk j ω ∧
                  grandchildEdgeTerm χ₁ χ₂ tl i tk j ω ≤ 1 := by
                dsimp only [grandchildEdgeTerm]; split_ifs <;> norm_num
              rw [Real.norm_of_nonneg h01.1]; exact h01.2)
        have hcongr_tk : Set.EqOn (childEdgeTerm χ₁ χ₂ tl i)
            (∑ j ∈ Finset.range tk, grandchildEdgeTerm χ₁ χ₂ tl i tk j) E_tk := by
          intro ω hω; simp only [E_tk, Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
          dsimp only [childEdgeTerm]
          rw [hω.2, Finset.sum_apply]
          dsimp only [grandchildEdgeTerm]
          by_cases hsign : signType ((tl : ℝ) + (∑ r ∈ Finset.range tk, (ω [i, r] : ℝ)) -
              (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁
          · simp only [hsign, ↓reduceIte, one_mul]
          · simp only [hsign, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        rw [setIntegral_congr_fun hset_tk hcongr_tk]
        simp_rw [Finset.sum_apply]
        rw [integral_finsetSum _ fun j _ ↦ hgc_int j]
        have hj_eq : ∀ j ∈ Finset.range tk, (∫ ω in E_tk,
            grandchildEdgeTerm χ₁ χ₂ tl i tk j ω ∂P) =
              μ.real {tl} * μ.real {tk} * ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k := by
          intro j hj
          rw [integral_iUnion_nat_eq hset_tk (measurable_pi_apply [i, j]) (hgc_int j)]
          have hk_inner : ∀ k : ℕ, (∫ ω in E_tk ∩ {ω | ω [i, j] = k},
              grandchildEdgeTerm χ₁ χ₂ tl i tk j ω ∂P) =
                μ.real {tl} * μ.real {tk} * (μ.real {k} * P₁ tl tk k * P₂ tk k) := fun k ↦ by
            have hset_k := hset_tk.inter (measurableSet_eval_eq [i, j] k)
            have hcongr_k : Set.EqOn (grandchildEdgeTerm χ₁ χ₂ tl i tk j) (fun ω ↦
                (if signType ((tl : ℝ) + (k : ℝ) +
                    (∑ r ∈ (Finset.range tk).erase j, (ω [i, r] : ℝ)) -
                    (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
                (if signType ((tk : ℝ) + (∑ s ∈ Finset.range k, (ω [i, j, s] : ℝ)) -
                    (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0))
                (E_tk ∩ {ω | ω [i, j] = k}) := by
              intro ω hω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω
              dsimp only [grandchildEdgeTerm]
              rw [← Finset.add_sum_erase (Finset.range tk) (fun r ↦ (ω [i, r] : ℝ)) hj,
                hω.2, add_assoc]
            rw [setIntegral_congr_fun hset_k hcongr_k, ← integral_indicator hset_k]
            have hind_eq : (E_tk ∩ {ω | ω [i, j] = k}).indicator (fun ω ↦
                    (if signType ((tl : ℝ) + (k : ℝ) +
                        (∑ r ∈ (Finset.range tk).erase j, (ω [i, r] : ℝ)) -
                        (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
                    (if signType ((tk : ℝ) + (∑ s ∈ Finset.range k, (ω [i, j, s] : ℝ)) -
                        (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0)) = fun ω ↦
                    (if ω [] = tl then (1 : ℝ) else 0) * (if ω [i] = tk then (1 : ℝ) else 0) *
                    (if ω [i, j] = k then (1 : ℝ) else 0) *
                    (if signType ((tl : ℝ) + (k : ℝ) +
                        (∑ r ∈ (Finset.range tk).erase j, (ω [i, r] : ℝ)) -
                        (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ then (1 : ℝ) else 0) *
                    (if signType ((tk : ℝ) + (∑ s ∈ Finset.range k, (ω [i, j, s] : ℝ)) -
                        (k : ℝ) * ((k : ℝ) + 1)) = χ₂ then (1 : ℝ) else 0) := by
              ext ω; by_cases h0 : ω [] = tl <;> by_cases h1 : ω [i] = tk <;>
                by_cases h2 : ω [i, j] = k <;> simp [E_tk, E_tl, h0, h1, h2]
            rw [hind_eq]
            simpa [P₁, P₂, mul_assoc] using grandchildEdgeTypeProb_eval μ χ₁ χ₂ tl i tk j k hj
          simp_rw [hk_inner, tsum_mul_left]
        rw [Finset.sum_congr rfl hj_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      simp_rw [htk_inner, tsum_mul_left]
    rw [Finset.sum_congr rfl (fun i _ ↦ hi_eq i), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [h1]; simp_rw [htl_eq]
  have hrewrite : ∀ tl : ℕ, (tl : ℝ) * μ.real {tl} * ∑' tk : ℕ, (tk : ℝ) * μ.real {tk} *
      ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k =
      (offspringMean μ) ^ 2 * ((natSizeBias μ).real {tl} * ∑' tk : ℕ, (natSizeBias μ).real {tk} *
        ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k) := fun tl ↦ by
    rw [mul_measureReal_eq_offspringMean_mul_natSizeBias hfin.integrable_natCast hm tl]
    have hinner : ∀ tk : ℕ, (tk : ℝ) * μ.real {tk} * ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k =
        offspringMean μ * ((natSizeBias μ).real {tk} *
          ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k) := fun tk ↦ by
      rw [mul_measureReal_eq_offspringMean_mul_natSizeBias hfin.integrable_natCast hm tk, mul_assoc]
    simp_rw [hinner, tsum_mul_left]; ring
  simp_rw [hrewrite, tsum_mul_left]
  congr 1
  have hcomm1 := tsum_mul_tsum_comm_of_nonneg
    (f := fun tl : ℕ ↦ (natSizeBias μ).real {tl})
    (g := fun tk : ℕ ↦ (natSizeBias μ).real {tk})
    (h := fun tl tk : ℕ ↦ ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k)
    (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton (natSizeBias μ))
    (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton (natSizeBias μ))
    (fun _ _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
    (fun tl tk ↦ by
      have hb : ∀ k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k ≤ μ.real {k} := fun k ↦ by
        calc μ.real {k} * P₁ tl tk k * P₂ tk k ≤ μ.real {k} * 1 * 1 := by
              gcongr <;> exact measureReal_le_one
          _ = μ.real {k} := by ring
      calc ∑' k : ℕ, μ.real {k} * P₁ tl tk k * P₂ tk k ≤ ∑' k : ℕ, μ.real {k} :=
            Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le
              (fun _ ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
                measureReal_nonneg) hb (summable_measureReal_singleton μ))
              (summable_measureReal_singleton μ)
        _ = 1 := tsum_measureReal_singleton_eq_one μ)
  rw [hcomm1, edgeTypeCorrelation_def]
  refine tsum_congr fun tk ↦ ?_
  have hcomm2 := tsum_mul_tsum_comm_of_nonneg
    (f := fun tl : ℕ ↦ (natSizeBias μ).real {tl})
    (g := fun k : ℕ ↦ μ.real {k} * P₂ tk k) (h := fun tl k : ℕ ↦ P₁ tl tk k)
    (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton (natSizeBias μ))
    (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    (summable_mul_of_le_one (summable_measureReal_singleton μ) (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one)
  have hlhs_swap : (∑' tl : ℕ, (natSizeBias μ).real {tl} * ∑' k : ℕ,
      μ.real {k} * P₁ tl tk k * P₂ tk k) =
      ∑' tl : ℕ, (natSizeBias μ).real {tl} * ∑' k : ℕ, (μ.real {k} * P₂ tk k) * P₁ tl tk k :=
    tsum_congr fun tl ↦ by congr 1; exact tsum_congr fun k ↦ by ring
  rw [hlhs_swap, hcomm2]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [mul_comm (P₂ tk k)]
  congr 1
  have hprod_eq : ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
      {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) -
        (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} =
      ∑' tl : ℕ, (natSizeBias μ).real {tl} * P₁ tl tk k := by
    rw [measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower (tk - 1))
      MeasurableSet.of_discrete]
    refine tsum_congr fun tl ↦ ?_
    congr 2; ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [add_right_comm (tl : ℝ) (s : ℝ) (k : ℝ)]
  rw [hprod_eq]

private lemma ballEdgeTypeCount_add_two_sub_ballShiftSum (ω : List ℕ → ℕ) (m : ℕ)
    (χ₁ χ₂ : VertexType) :
    |(ballEdgeTypeCount ω (m + 2) χ₁ χ₂ : ℝ) -
        ∑ v ∈ ulamHarrisBallFinset ω m,
          rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω)| ≤
      (ω [] : ℝ) + 2 * (ulamHarrisGenSize ω 2 : ℝ) := by
  let f : List ℕ → ℝ := fun u ↦ if gwVertexType ω u = χ₁ then
    (((Finset.range (ω u)).filter fun j ↦ gwVertexType ω (u ++ [j]) = χ₂).card : ℝ) else 0
  have hball_eq : (ballEdgeTypeCount ω (m + 2) χ₁ χ₂ : ℝ) =
      ∑ u ∈ ulamHarrisBallFinset ω (m + 1), f u := by
    rw [ballEdgeTypeCount_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; simp only [f]; split_ifs <;> simp
  have hnil : [] ∈ ulamHarrisBallFinset ω m := by simp [mem_ulamHarrisBallFinset]
  have hsplit : (ballEdgeTypeCount ω (m + 2) χ₁ χ₂ : ℝ) =
      f [] + (∑ i ∈ Finset.range (ω []), f [i]) +
      ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], ∑ i ∈ Finset.range (ω v), f (v ++ [i]) := by
    rw [hball_eq, sum_ulamHarrisBallFinset_succ,
      ← Finset.add_sum_erase (ulamHarrisBallFinset ω m) _ hnil, add_assoc]; simp
  have hshift_nonroot :
      ∑ v ∈ (ulamHarrisBallFinset ω m).erase [], ∑ i ∈ Finset.range (ω v), f (v ++ [i]) =
        ∑ v ∈ (ulamHarrisBallFinset ω m).erase [],
          rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_erase, mem_ulamHarrisBallFinset] at hv
    dsimp only [rootGrandchildEdgeTypeCount, childEdgeTerm]
    simp only [ulamHarrisShift_apply, List.append_nil]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    have hvi_alive : ulamHarrisAlive ω (v ++ [i]) = true := by
      rw [ulamHarrisAlive_snoc, hv.2.2, Bool.true_and, decide_eq_true_eq]; exact hi
    have htype_vi := gwVertexType_append_snoc_eq hv.2.2 hv.1 hi
    dsimp only [f]
    rw [Finset.card_filter, Nat.cast_sum]
    refine if_congr (by rw [htype_vi]; simp only [ulamHarrisShift_apply, List.append_nil])
      ?_ rfl
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have htype_vij := gwVertexType_append_snoc_eq hvi_alive (by simp) hj
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    refine if_congr (by
        rw [htype_vij]
        simp only [ulamHarrisShift_apply, List.append_nil, List.append_assoc,
          List.cons_append, List.nil_append])
      rfl rfl
  have hshift_split :
      ∑ v ∈ ulamHarrisBallFinset ω m, rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω) =
        rootGrandchildEdgeTypeCount χ₁ χ₂ ω +
          ∑ v ∈ (ulamHarrisBallFinset ω m).erase [],
            rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω) := by
    rw [← Finset.add_sum_erase (ulamHarrisBallFinset ω m)
      (fun v ↦ rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω)) hnil, ulamHarrisShift_nil]
  rw [hsplit, hshift_nonroot, hshift_split]
  have hdiff_eq : f [] + (∑ i ∈ Finset.range (ω []), f [i]) +
      (∑ v ∈ (ulamHarrisBallFinset ω m).erase [],
        rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω)) -
      (rootGrandchildEdgeTypeCount χ₁ χ₂ ω +
        ∑ v ∈ (ulamHarrisBallFinset ω m).erase [],
          rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω)) =
      f [] + (∑ i ∈ Finset.range (ω []), f [i]) - rootGrandchildEdgeTypeCount χ₁ χ₂ ω := by ring
  rw [hdiff_eq]
  have hf0 : 0 ≤ f [] ∧ f [] ≤ (ω [] : ℝ) := by
    refine ⟨by dsimp only [f]; split_ifs <;> positivity, ?_⟩
    dsimp only [f]; split_ifs
    · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    · exact Nat.cast_nonneg _
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (ω []), f [i] :=
    Finset.sum_nonneg fun i _ ↦ by dsimp only [f]; split_ifs <;> positivity
  have hsum1 : ∑ i ∈ Finset.range (ω []), f [i] ≤ (ulamHarrisGenSize ω 2 : ℝ) := by
    rw [ulamHarrisGenSize_two_eq, Nat.cast_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [f]; split_ifs
    · exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    · exact Nat.cast_nonneg _
  have hrg0 := rootGrandchildEdgeTypeCount_nonneg χ₁ χ₂ ω
  have hrg1 := rootGrandchildEdgeTypeCount_le χ₁ χ₂ ω
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Theorem 1.6(a)–(b)**: for an infinite Galton–Watson tree whose offspring distribution `μ`
satisfies `SatisfiesOffspringCond μ`, the ball empirical edge-type frequency
$N_m^{\tilde{\chi}\chi} / N_m$ converges $\mathrm{GW}(\mu)$-almost surely to
`edgeTypeCorrelation μ χ₁ χ₂`. -/
theorem ballEdgeTypeCount_div_ulamHarrisBallSize_tendsto (μ : Measure ℕ)
    (hμ : SatisfiesOffspringCond μ) (χ₁ χ₂ : VertexType) :
    ∀ᵐ ω ∂gwTreeMeasure μ,
      Tendsto (fun m ↦ (ballEdgeTypeCount ω m χ₁ χ₂ : ℝ) / (ulamHarrisBallSize ω m : ℝ))
        atTop (𝓝 (edgeTypeCorrelation μ χ₁ χ₂)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hm : 1 < offspringMean μ := hμ.one_lt_offspringMean
  have hlog : Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) μ := hμ.integrable_mul_log
  have hfin : HasFiniteOffspringMean μ := hμ.hasFiniteOffspringMean
  have hae_pos := ae_pos_gwMartingaleLimit_of_llogl μ hm hlog hμ.measure_zero
  have hae_ball := ae_tendsto_ulamHarrisBallSize_div_pow_of_llogl μ hm hlog
  have hae_slln := ae_tendsto_ballShiftSum_div_ballSize_of_llogl μ hm hlog
    (measurable_rootGrandchildEdgeTypeCount χ₁ χ₂)
    (integrable_rootGrandchildEdgeTypeCount μ hfin χ₁ χ₂)
  filter_upwards [hae_pos, hae_ball, hae_slln] with ω hW_pos hball_lim hslln
  have hslln' : Tendsto (fun m ↦ (∑ v ∈ ulamHarrisBallFinset ω m,
      rootGrandchildEdgeTypeCount χ₁ χ₂ (ulamHarrisShift v ω)) / (ulamHarrisBallSize ω m : ℝ))
      atTop (𝓝 (offspringMean μ ^ 2 * edgeTypeCorrelation μ χ₁ χ₂)) := by
    rw [← integral_rootGrandchildEdgeTypeCount μ hμ χ₁ χ₂]; exact hslln hW_pos
  exact tendsto_ballCount_div_ballSize_of_shiftSum hm hW_pos
    (fun m ↦ one_le_ulamHarrisBallSize ω m) hball_lim hslln'
    (fun m ↦ ballEdgeTypeCount_add_two_sub_ballShiftSum ω m χ₁ χ₂)

end EdgeTypeCorrelations

/-! ### 4. Joint representation (Remark 1.7 / `AP-fxx`) and edge marginals -/

section JointAndMarginals

/-- **Remark 1.7 (`AP-fxx`)**: for any probability measure `μ` on `ℕ`, `edgeTypeCorrelation μ χ₁ χ₂`
equals both the $(\tilde{k}, k)$-mixture of joint probabilities on
`(natSizeBias μ).prod ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k))` and the single
joint probability on the canonical product law for $(\tilde{X}, X, \tilde{X}^*, S_{\tilde{X}-1},
S_X^*)$. -/
theorem edgeTypeCorrelation_eq_prod_measure (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (χ₁ χ₂ : VertexType) :
    edgeTypeCorrelation μ χ₁ χ₂ =
      (∑' tk : ℕ, ∑' k : ℕ, (natSizeBias μ).real {tk} * μ.real {k} *
        ((natSizeBias μ).prod ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k))).real
          {p : ℕ × ℕ × ℕ |
            signType ((p.1 : ℝ) + (k : ℝ) + (p.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
            signType ((tk : ℝ) + (p.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}) ∧
    edgeTypeCorrelation μ χ₁ χ₂ =
      (((natSizeBias μ).prod μ).prod ((natSizeBias μ).prod
        ((Measure.infinitePi fun _ : ℕ ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)))).real
        {p : (ℕ × ℕ) × (ℕ × ((ℕ → ℕ) × (ℕ → ℕ))) |
          signType ((p.2.1 : ℝ) + (p.1.2 : ℝ) +
            ((∑ r ∈ Finset.range (p.1.1 - 1), p.2.2.1 r : ℕ) : ℝ) -
            (p.1.1 : ℝ) * ((p.1.1 : ℝ) + 1)) = χ₁ ∧
          signType ((p.1.1 : ℝ) + ((∑ s ∈ Finset.range p.1.2, p.2.2.2 s : ℕ) : ℝ) -
            (p.1.2 : ℝ) * ((p.1.2 : ℝ) + 1)) = χ₂} := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  have hline1 : edgeTypeCorrelation μ χ₁ χ₂ =
      ∑' tk : ℕ, ∑' k : ℕ, (natSizeBias μ).real {tk} * μ.real {k} *
        ((natSizeBias μ).prod ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k))).real
          {p : ℕ × ℕ × ℕ |
            signType ((p.1 : ℝ) + (k : ℝ) + (p.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
            signType ((tk : ℝ) + (p.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := by
    rw [edgeTypeCorrelation_def]
    refine tsum_congr fun tk ↦ tsum_congr fun k ↦ ?_
    let A : Set (ℕ × ℕ) :=
      {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁}
    let B : Set ℕ := {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}
    have hprod_split :
        ((natSizeBias μ).prod ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k))).real
          {p : ℕ × ℕ × ℕ |
            signType ((p.1 : ℝ) + (k : ℝ) + (p.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
            signType ((tk : ℝ) + (p.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} =
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real A *
          (μ.convolutionPower k).real B := by
      rw [measureReal_prod_eq_tsum_left (natSizeBias μ)
        ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k)) MeasurableSet.of_discrete]
      have hsec : ∀ x : ℕ, ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k)).real
          (Prod.mk x ⁻¹' {p : ℕ × ℕ × ℕ |
            signType ((p.1 : ℝ) + (k : ℝ) + (p.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
            signType ((tk : ℝ) + (p.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}) =
          (μ.convolutionPower (tk - 1)).real {y : ℕ | (x, y) ∈ A} *
            (μ.convolutionPower k).real B := fun x ↦ by
        have hpre : Prod.mk x ⁻¹' {p : ℕ × ℕ × ℕ |
            signType ((p.1 : ℝ) + (k : ℝ) + (p.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
            signType ((tk : ℝ) + (p.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} =
            {y : ℕ | (x, y) ∈ A} ×ˢ B := by ext ⟨y, z⟩; simp [A, B, add_assoc, add_comm]
        rw [hpre, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
          ← Measure.real_def]
      simp_rw [hsec, ← mul_assoc, tsum_mul_right]
      congr 1
      rw [measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower (tk - 1))
        MeasurableSet.of_discrete]; rfl
    rw [hprod_split, mul_assoc]
  refine ⟨hline1, ?_⟩
  rw [hline1]
  let ν := (natSizeBias μ).prod μ
  let piMu := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Q := (natSizeBias μ).prod (piMu.prod piMu)
  let Ω := (ℕ × ℕ) × (ℕ × ((ℕ → ℕ) × (ℕ → ℕ)))
  let E : Set Ω :=
    {p | signType ((p.2.1 : ℝ) + (p.1.2 : ℝ) +
        ((∑ r ∈ Finset.range (p.1.1 - 1), p.2.2.1 r : ℕ) : ℝ) -
        (p.1.1 : ℝ) * ((p.1.1 : ℝ) + 1)) = χ₁ ∧
      signType ((p.1.1 : ℝ) + ((∑ s ∈ Finset.range p.1.2, p.2.2.2 s : ℕ) : ℝ) -
        (p.1.2 : ℝ) * ((p.1.2 : ℝ) + 1)) = χ₂}
  have hE_meas : MeasurableSet E := by
    let p11 : Ω → ℕ := fun p ↦ p.1.1
    let p12 : Ω → ℕ := fun p ↦ p.1.2
    let p21 : Ω → ℕ := fun p ↦ p.2.1
    have hp11 : Measurable p11 := by fun_prop
    have hp12 : Measurable p12 := by fun_prop
    have hp21 : Measurable p21 := by fun_prop
    have hS1 : Measurable (fun p : Ω ↦ ∑ r ∈ Finset.range (p.1.1 - 1), p.2.2.1 r) :=
      measurable_natSum_range (hp11.sub measurable_const) fun r ↦ by fun_prop
    have hS2 : Measurable (fun p : Ω ↦ ∑ s ∈ Finset.range p.1.2, p.2.2.2 s) :=
      measurable_natSum_range hp12 fun s ↦ by fun_prop
    have h1 := (((measurable_coe_nat_real.comp hp21).add (measurable_coe_nat_real.comp hp12)).add
      (measurable_coe_nat_real.comp hS1)).sub ((measurable_coe_nat_real.comp hp11).mul
      ((measurable_coe_nat_real.comp hp11).add (measurable_const (a := (1 : ℝ)))))
    have h2 := ((measurable_coe_nat_real.comp hp11).add (measurable_coe_nat_real.comp hS2)).sub
      ((measurable_coe_nat_real.comp hp12).mul
        ((measurable_coe_nat_real.comp hp12).add (measurable_const (a := (1 : ℝ)))))
    exact (measurableSet_signType_eq h1 χ₁).inter (measurableSet_signType_eq h2 χ₂)
  rw [measureReal_prod_eq_tsum_left ν Q hE_meas]
  have hpair_eq : ∀ p : ℕ × ℕ, ν.real {p} * Q.real (Prod.mk p ⁻¹' E) =
      (natSizeBias μ).real {p.1} * μ.real {p.2} *
        ((natSizeBias μ).prod ((μ.convolutionPower (p.1 - 1)).prod
          (μ.convolutionPower p.2))).real {q : ℕ × ℕ × ℕ |
            signType ((q.1 : ℝ) + (p.2 : ℝ) + (q.2.1 : ℝ) - (p.1 : ℝ) * ((p.1 : ℝ) + 1)) = χ₁ ∧
            signType ((p.1 : ℝ) + (q.2.2 : ℝ) - (p.2 : ℝ) * ((p.2 : ℝ) + 1)) = χ₂} := by
    intro ⟨tk, k⟩
    have hν : ν.real {(tk, k)} = (natSizeBias μ).real {tk} * μ.real {k} := by
      have hsing : ({(tk, k)} : Set (ℕ × ℕ)) = {tk} ×ˢ {k} := by ext ⟨a, b⟩; simp
      rw [hsing, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real_def,
        ← Measure.real_def]
    have hmap_sum : ∀ m : ℕ, piMu.map (fun x : ℕ → ℕ ↦ ∑ r ∈ Finset.range m, x r) =
        μ.convolutionPower m := fun m ↦ by
      have hindep := ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
        (X := fun _ ↦ (id : ℕ → ℕ)) (fun _ ↦ measurable_id)
      have hlaw := hindep.hasLaw_finset_sum_convolutionPower
        (fun r ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) r).hasLaw) (Finset.range m)
      simpa only [Finset.card_range, Finset.sum_fn, id_eq] using hlaw.map_eq
    let g1 : (ℕ → ℕ) → ℕ := fun x ↦ ∑ r ∈ Finset.range (tk - 1), x r
    let g2 : (ℕ → ℕ) → ℕ := fun x ↦ ∑ s ∈ Finset.range k, x s
    have hg1 : Measurable g1 := Finset.measurable_sum (Finset.range (tk - 1)) fun r _ ↦
      measurable_pi_apply r
    have hg2 : Measurable g2 := Finset.measurable_sum (Finset.range k) fun s _ ↦
      measurable_pi_apply s
    let G : (ℕ × ((ℕ → ℕ) × (ℕ → ℕ))) → ℕ × ℕ × ℕ := Prod.map id (Prod.map g1 g2)
    have hG_meas : Measurable G := measurable_id.prodMap (hg1.prodMap hg2)
    have hG_map : Q.map G =
        (natSizeBias μ).prod ((μ.convolutionPower (tk - 1)).prod (μ.convolutionPower k)) := by
      rw [show G = Prod.map id (Prod.map g1 g2) from rfl,
        ← Measure.map_prod_map (natSizeBias μ) (piMu.prod piMu) measurable_id (hg1.prodMap hg2),
        Measure.map_id, ← Measure.map_prod_map piMu piMu hg1 hg2, hmap_sum (tk - 1), hmap_sum k]
    let A : Set (ℕ × ℕ × ℕ) := {q : ℕ × ℕ × ℕ |
      signType ((q.1 : ℝ) + (k : ℝ) + (q.2.1 : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁ ∧
      signType ((tk : ℝ) + (q.2.2 : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}
    have hpre_E : Prod.mk (tk, k) ⁻¹' E = G ⁻¹' A := by
      ext ⟨txs, y, z⟩
      dsimp only [Set.mem_preimage, E, A, G, g1, g2, Ω]
      simp
    rw [hν, hpre_E]
    simp only [Measure.real_def]
    rw [← Measure.map_apply hG_meas (MeasurableSet.of_discrete (s := A)), hG_map]
  simp_rw [hpair_eq]
  have hsumm : Summable (fun p : ℕ × ℕ ↦ (natSizeBias μ).real {p.1} * μ.real {p.2} *
      ((natSizeBias μ).prod ((μ.convolutionPower (p.1 - 1)).prod (μ.convolutionPower p.2))).real
        {q : ℕ × ℕ × ℕ |
          signType ((q.1 : ℝ) + (p.2 : ℝ) + (q.2.1 : ℝ) - (p.1 : ℝ) * ((p.1 : ℝ) + 1)) = χ₁ ∧
          signType ((p.1 : ℝ) + (q.2.2 : ℝ) - (p.2 : ℝ) * ((p.2 : ℝ) + 1)) = χ₂}) :=
    Summable.of_nonneg_of_le
      (fun p ↦ mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg)
      (fun p ↦ mul_le_of_le_one_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
        (measureReal_natSizeBias_prod_le_one μ _ _))
      (Summable.mul_of_nonneg (summable_measureReal_singleton (natSizeBias μ))
        (summable_measureReal_singleton μ) (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ measureReal_nonneg))
  exact (hsumm.tsum_prod' fun tk ↦ hsumm.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)).symm

private lemma tsum_measureReal_signType_univ {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] {f : α → ℝ} (hf : Measurable f) :
    ∑ χ : VertexType, ρ.real {x : α | signType (f x) = χ} = 1 := by
  have hpart : ⋃ χ : VertexType, {x : α | signType (f x) = χ} = Set.univ := by ext x; simp
  have hdisj : Pairwise fun χ₁ χ₂ : VertexType ↦
      Disjoint {x : α | signType (f x) = χ₁} {x : α | signType (f x) = χ₂} := by
    intro χ₁ χ₂ hne; rw [Set.disjoint_left]; intro x h1 h2; exact hne (h1.symm.trans h2)
  have hsum : ∑ χ : VertexType, ρ {x : α | signType (f x) = χ} = ρ Set.univ := by
    rw [← hpart, measure_iUnion hdisj fun χ ↦ measurableSet_signType_eq hf χ, tsum_fintype]
  have htoReal : ∑ χ : VertexType, ρ.real {x : α | signType (f x) = χ} =
      (∑ χ : VertexType, ρ {x : α | signType (f x) = χ}).toReal := by
    simp only [Measure.real_def]; exact (ENNReal.toReal_sum fun χ _ ↦ measure_ne_top ρ _).symm
  rw [htoReal, hsum, measure_univ, ENNReal.toReal_one]

private noncomputable def edgeCorrTerm (μ : Measure ℕ) (χ₁ χ₂ : VertexType) (tk k : ℕ) : ℝ :=
  (natSizeBias μ).real {tk} * μ.real {k} *
    ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real
      {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
    (μ.convolutionPower k).real
      {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂}

private lemma edgeTypeCorrelation_summable_inner (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (χ₁ χ₂ : VertexType) (tk : ℕ) : Summable (edgeCorrTerm μ χ₁ χ₂ tk) := by
  have : IsFiniteMeasure (natSizeBias μ) := isFiniteMeasure_natSizeBias μ
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg
      measureReal_nonneg) measureReal_nonneg) measureReal_nonneg)
    (fun k ↦ by
      calc edgeCorrTerm μ χ₁ χ₂ tk k ≤ (natSizeBias μ).real {tk} * μ.real {k} * 1 * 1 := by
            dsimp only [edgeCorrTerm]; gcongr
            · exact measureReal_natSizeBias_prod_le_one μ _ _
            · exact measureReal_le_one
        _ = (natSizeBias μ).real {tk} * μ.real {k} := by ring)
    ((summable_measureReal_singleton μ).mul_left ((natSizeBias μ).real {tk}))

private lemma edgeTypeCorrelation_summable_outer (μ : Measure ℕ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure (natSizeBias μ)] (χ₁ χ₂ : VertexType) :
    Summable (fun tk : ℕ ↦ ∑' k : ℕ, edgeCorrTerm μ χ₁ χ₂ tk k) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)
        measureReal_nonneg) measureReal_nonneg)
    (fun tk ↦ by
      calc ∑' k : ℕ, edgeCorrTerm μ χ₁ χ₂ tk k
          ≤ ∑' k : ℕ, (natSizeBias μ).real {tk} * μ.real {k} := by
            refine Summable.tsum_le_tsum (fun k ↦ by
              calc edgeCorrTerm μ χ₁ χ₂ tk k ≤ (natSizeBias μ).real {tk} * μ.real {k} * 1 * 1 := by
                    dsimp only [edgeCorrTerm]; gcongr <;> exact measureReal_le_one
                _ = (natSizeBias μ).real {tk} * μ.real {k} := by ring)
              (edgeTypeCorrelation_summable_inner μ χ₁ χ₂ tk)
              ((summable_measureReal_singleton μ).mul_left _)
        _ = (natSizeBias μ).real {tk} * ∑' k : ℕ, μ.real {k} := tsum_mul_left
        _ = (natSizeBias μ).real {tk} := by rw [tsum_measureReal_singleton_eq_one, mul_one])
    (summable_measureReal_singleton (natSizeBias μ))

/-- **Left marginal of `edgeTypeCorrelation`**: summing over parent types $\tilde{\chi} \in S$
recovers `vertexTypeDensity μ χ₂`. -/
theorem sum_left_edgeTypeCorrelation (μ : Measure ℕ) (hμ : SatisfiesOffspringCond μ)
    (χ₂ : VertexType) :
    ∑ χ₁ : VertexType, edgeTypeCorrelation μ χ₁ χ₂ = vertexTypeDensity μ χ₂ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  rw [sum_vertexType]
  simp_rw [edgeTypeCorrelation_def]
  change (∑' tk, ∑' k, edgeCorrTerm μ .neg χ₂ tk k) +
      (∑' tk, ∑' k, edgeCorrTerm μ .neutral χ₂ tk k) +
      (∑' tk, ∑' k, edgeCorrTerm μ .pos χ₂ tk k) = vertexTypeDensity μ χ₂
  rw [← (edgeTypeCorrelation_summable_outer μ .neg χ₂).tsum_add
      (edgeTypeCorrelation_summable_outer μ .neutral χ₂),
    ← ((edgeTypeCorrelation_summable_outer μ .neg χ₂).add
      (edgeTypeCorrelation_summable_outer μ .neutral χ₂)).tsum_add
      (edgeTypeCorrelation_summable_outer μ .pos χ₂)]
  have hswap1 : ∀ tk : ℕ,
      ((∑' k, edgeCorrTerm μ .neg χ₂ tk k) + (∑' k, edgeCorrTerm μ .neutral χ₂ tk k) +
        (∑' k, edgeCorrTerm μ .pos χ₂ tk k)) =
      ∑' k : ℕ, (natSizeBias μ).real {tk} * μ.real {k} * (μ.convolutionPower k).real
        {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} := fun tk ↦ by
    rw [← (edgeTypeCorrelation_summable_inner μ .neg χ₂ tk).tsum_add
        (edgeTypeCorrelation_summable_inner μ .neutral χ₂ tk),
      ← ((edgeTypeCorrelation_summable_inner μ .neg χ₂ tk).add
        (edgeTypeCorrelation_summable_inner μ .neutral χ₂ tk)).tsum_add
        (edgeTypeCorrelation_summable_inner μ .pos χ₂ tk)]
    refine tsum_congr fun k ↦ ?_
    have hsum1 := tsum_measureReal_signType_univ
      ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))) Measurable.of_discrete
      (f := fun p : ℕ × ℕ ↦ (p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1))
    rw [sum_vertexType] at hsum1
    calc _ = (natSizeBias μ).real {tk} * μ.real {k} * (μ.convolutionPower k).real
          {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = χ₂} *
          (((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real {p : ℕ × ℕ |
            signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = .neg} +
          ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real {p : ℕ × ℕ |
            signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = .neutral} +
          ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real {p : ℕ × ℕ |
            signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = .pos}) := by
          dsimp only [edgeCorrTerm]; ring
      _ = _ := by rw [hsum1, mul_one]
  simp_rw [hswap1, mul_assoc, tsum_mul_left]
  rw [tsum_mul_tsum_comm_of_nonneg (fun _ ↦ measureReal_nonneg)
    (summable_measureReal_singleton (natSizeBias μ))
    (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton μ)
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one), vertexTypeDensity_def]
  refine tsum_congr fun k ↦ ?_
  congr 1
  rw [measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower k)
    MeasurableSet.of_discrete]
  rfl

/-- **Right marginal of `edgeTypeCorrelation`**: summing over child types $\chi \in S$ recovers
`parentTypeDensity μ χ₁`. -/
theorem sum_right_edgeTypeCorrelation (μ : Measure ℕ) (hμ : SatisfiesOffspringCond μ)
    (χ₁ : VertexType) :
    ∑ χ₂ : VertexType, edgeTypeCorrelation μ χ₁ χ₂ = parentTypeDensity μ χ₁ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have : IsProbabilityMeasure (natSizeBias μ) := hμ.isProbabilityMeasure_natSizeBias
  rw [sum_vertexType]
  simp_rw [edgeTypeCorrelation_def]
  change (∑' tk, ∑' k, edgeCorrTerm μ χ₁ .neg tk k) +
      (∑' tk, ∑' k, edgeCorrTerm μ χ₁ .neutral tk k) +
      (∑' tk, ∑' k, edgeCorrTerm μ χ₁ .pos tk k) = parentTypeDensity μ χ₁
  rw [← (edgeTypeCorrelation_summable_outer μ χ₁ .neg).tsum_add
      (edgeTypeCorrelation_summable_outer μ χ₁ .neutral),
    ← ((edgeTypeCorrelation_summable_outer μ χ₁ .neg).add
      (edgeTypeCorrelation_summable_outer μ χ₁ .neutral)).tsum_add
      (edgeTypeCorrelation_summable_outer μ χ₁ .pos)]
  have hswap1 : ∀ tk : ℕ,
      ((∑' k, edgeCorrTerm μ χ₁ .neg tk k) + (∑' k, edgeCorrTerm μ χ₁ .neutral tk k) +
        (∑' k, edgeCorrTerm μ χ₁ .pos tk k)) =
      (natSizeBias μ).real {tk} * ∑' k : ℕ, μ.real {k} *
        ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real {p : ℕ × ℕ |
          signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} :=
    fun tk ↦ by
      rw [← (edgeTypeCorrelation_summable_inner μ χ₁ .neg tk).tsum_add
          (edgeTypeCorrelation_summable_inner μ χ₁ .neutral tk),
        ← ((edgeTypeCorrelation_summable_inner μ χ₁ .neg tk).add
          (edgeTypeCorrelation_summable_inner μ χ₁ .neutral tk)).tsum_add
          (edgeTypeCorrelation_summable_inner μ χ₁ .pos tk),
        ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hsum2 := tsum_measureReal_signType_univ
        (μ.convolutionPower k) Measurable.of_discrete
        (f := fun s : ℕ ↦ (tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1))
      rw [sum_vertexType] at hsum2
      calc _ = (natSizeBias μ).real {tk} * μ.real {k} *
            ((natSizeBias μ).prod (μ.convolutionPower (tk - 1))).real {p : ℕ × ℕ |
              signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) - (tk : ℝ) * ((tk : ℝ) + 1)) = χ₁} *
            ((μ.convolutionPower k).real
              {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .neg} +
            (μ.convolutionPower k).real
              {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .neutral} +
            (μ.convolutionPower k).real
              {s : ℕ | signType ((tk : ℝ) + (s : ℝ) - (k : ℝ) * ((k : ℝ) + 1)) = .pos}) := by
            dsimp only [edgeCorrTerm]; ring
        _ = _ := by rw [hsum2, mul_one, mul_assoc]
  simp_rw [hswap1]
  rw [parentTypeDensity_def]
  refine tsum_congr fun tk ↦ ?_
  rcases tk with _ | m
  · simp [Measure.real_def, natSizeBias_singleton_zero]
  · congr 1
    simp only [Nat.add_sub_cancel]
    have hinner_lhs : ∀ k : ℕ,
        ((natSizeBias μ).prod (μ.convolutionPower m)).real
          {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) + (k : ℝ) -
            ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) = χ₁} =
        ∑' tx : ℕ, (natSizeBias μ).real {tx} * (μ.convolutionPower m).real
          {s : ℕ | signType ((tx : ℝ) + (s : ℝ) + (k : ℝ) -
            ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) = χ₁} := fun k ↦
      measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower m)
        MeasurableSet.of_discrete
    simp_rw [hinner_lhs]
    rw [tsum_mul_tsum_comm_of_nonneg (fun _ ↦ measureReal_nonneg)
      (summable_measureReal_singleton μ)
      (fun _ ↦ measureReal_nonneg) (summable_measureReal_singleton (natSizeBias μ))
      (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ measureReal_le_one),
      measureReal_prod_eq_tsum_left (natSizeBias μ) (μ.convolutionPower (m + 1))
        MeasurableSet.of_discrete]
    refine tsum_congr fun tx ↦ ?_
    congr 1
    let A : Set ℕ := {z : ℕ | signType ((tx : ℝ) + (z : ℝ) -
      ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) = χ₁}
    have hA_eq : Prod.mk tx ⁻¹' {p : ℕ × ℕ | signType ((p.1 : ℝ) + (p.2 : ℝ) -
        ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) = χ₁} = A := rfl
    have hconv : (μ.convolutionPower (m + 1)).real A =
        (μ.prod (μ.convolutionPower m)).real {q : ℕ × ℕ | q.1 + q.2 ∈ A} := by
      rw [Measure.convolutionPower_succ', Measure.conv, Measure.real_def, Measure.real_def,
        Measure.map_apply measurable_add MeasurableSet.of_discrete]; rfl
    rw [hA_eq, hconv, measureReal_prod_eq_tsum_left μ (μ.convolutionPower m)
      MeasurableSet.of_discrete]
    refine tsum_congr fun k ↦ ?_
    congr 2; ext s; simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Nat.cast_add]; ring_nf

end JointAndMarginals

end Papers.arxiv_2505_21774
