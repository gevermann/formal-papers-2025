module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Franco, Gerardo Febres, Nelson
   Fernández, Carlos Gershenson, "The Art of Misclassification: Too Many Classes, Not Enough
   Points", arXiv:2502.08041 (v1), https://arxiv.org/abs/2502.08041v1, DOI:
   https://doi.org/10.1140/epjds/s13688-025-00565-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08041.Defs
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Finite-Sample and $k$-Nearest Neighbor Limits of Classificability Estimators

Formalization of Section 5 (Lemmas 3–6) and the Section 4 punctured-neighborhood counterexample
from *The Art of Misclassification: Too Many Classes, Not Enough Points* (`arXiv:2502.08041v1`).

## Main declarations

- `Papers.arxiv_2502_08041.empClassificability_eq_one_of_injective_of_le`,
  `Papers.arxiv_2502_08041.empClassificability_tendsto_one_of_injective`,
  `Papers.arxiv_2502_08041.ae_injective_of_indep_noAtoms`,
  `Papers.arxiv_2502_08041.empClassificability_tendsto_one_ae`,
  `Papers.arxiv_2502_08041.prob_empClassificability_tendsto_one_eq_one`: small-threshold limit
  $\lim_{\theta \to 0^+} \widehat{\mathscr{C}_D}(\theta) = 1$ with probability $1$ under atomless
  independent feature observations (Section 5, Lemma 3, `lemma:class_converges_th_0`).
- `Papers.arxiv_2502_08041.empClassificability_eq_sup_proportion_of_gt`,
  `Papers.arxiv_2502_08041.empClassificability_tendsto_sup_proportion`: large-threshold limit
  $\lim_{\theta \to \infty} \widehat{\mathscr{C}_D}(\theta) = \max_{\alpha \in \Gamma}
  |D_\alpha| / |D|$ (Section 5, Lemma 4, `lemma:class_converges_th_inf`).
- `Papers.arxiv_2502_08041.empRelProbKNN_tendsto_in_probability`: convergence in probability of
  the $k$-nearest neighbor local class probability $\hat{p}(\bar{x}, \alpha; k) \to
  p(\bar{x}, \alpha)$ as $n \to \infty$, $k \to \infty$, and $k / n \to 0$ (Section 5, Lemma 5,
  `lemma:p_k_neighbors_converges`).
- `Papers.arxiv_2502_08041.empClassificabilityKNN_eq_sup_proportion_at_card`,
  `Papers.arxiv_2502_08041.empClassificabilityKNN_tendsto_sup_proportion`: full-sample limit
  $\lim_{k \to |D|} \widehat{\mathscr{C}_D}(k) = \max_{\alpha \in \Gamma} |D_\alpha| / |D|$
  (Section 5, Lemma 6, `lemma:class_converges_k_neighbors_inf`).
- `Papers.arxiv_2502_08041.puncturedThresholdBall`,
  `Papers.arxiv_2502_08041.puncturedEmpRelProb`,
  `Papers.arxiv_2502_08041.puncturedEmpClassificability`,
  `Papers.arxiv_2502_08041.errataCounterexampleDataset`,
  `Papers.arxiv_2502_08041.puncturedThresholdBall_errataCounterexample_eq_empty`,
  `Papers.arxiv_2502_08041.puncturedEmpClassificability_counterexample`,
  `Papers.arxiv_2502_08041.puncturedEmpClassificability_tendsto_zero`: two-point counterexample
  refuting the punctured neighborhood definition $D \setminus \{\bar{x}\}$ in Section 4
  (`Classificability.tex:396`) and Lemma 3 (`Classificability.tex:501`).

## Source correspondence

- Section 5 (`sec5`): Lemma 3 (`lemma:class_converges_th_0`), Lemma 4
  (`lemma:class_converges_th_inf`), Lemma 5 (`lemma:p_k_neighbors_converges`), and Lemma 6
  (`lemma:class_converges_k_neighbors_inf`).
- Section 4 (`sec4`, `Classificability.tex:396`): punctured neighborhood $D \setminus \{\bar{x}\}$
  counterexample.

## Formalization Notes

- In Section 4 (`Classificability.tex:396`), defining $\mathcal{B}(\bar{x}, \theta)$ over
  $D \setminus \{\bar{x}\}$ leaves $\mathcal{B}(\bar{x}_i, \theta) = \emptyset$ for every
  sample in a finite dataset once $\theta$ is smaller than the minimum inter-point distance,
  causing division by zero in $\hat{p}(\bar{x}_i, \alpha)$ and driving the simplified
  classificability estimator $1 - \frac{1}{|D|}\sum_i (1 - \max_\alpha \hat{p}(x_i, \alpha))$
  to $0$ rather than $1$. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2502_08041

open MeasureTheory Finset Filter Topology
open scoped ProbabilityTheory ENNReal

public section

/-! ### Private Entropy and Class-Proportion Helpers -/

private lemma inf'_exp_one_sub_eq {Γ : Type*} [Fintype Γ] [Nonempty Γ] (p : Γ → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty fun β ↦ Real.exp (1 - p β)) =
      Real.exp (1 - Finset.univ.sup' Finset.univ_nonempty p) := by
  apply le_antisymm
  · obtain ⟨β₀, _, hβ₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    rw [hβ₀]; exact Finset.inf'_le _ (Finset.mem_univ β₀)
  · refine Finset.le_inf' Finset.univ_nonempty _ fun β _ ↦ Real.exp_le_exp.mpr ?_
    linarith [Finset.le_sup' p (Finset.mem_univ β)]

private lemma pointwiseLocalEntropy_constInvariantDensity_eq {Γ : Type*} [Fintype Γ]
    [Nonempty Γ] {p : Γ → ℝ} (hp₀ : ∀ α, 0 ≤ p α) (hp₁ : ∑ α, p α = 1) :
    pointwiseLocalEntropy p (constInvariantDensity p) =
      1 - Finset.univ.sup' Finset.univ_nonempty p := by
  let _ := hp₀
  rw [pointwiseLocalEntropy_def, InformationTheory.discreteKLDiv_eq_sum]
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  have hterm : ∀ α : Γ,
      p α * Real.log (p α / constInvariantDensity p α) = p α * -(1 - M) := fun α ↦ by
    rw [constInvariantDensity_apply, inf'_exp_one_sub_eq]
    by_cases hpα : p α = 0
    · simp [hpα]
    · rw [div_mul_cancel_left₀ hpα _, Real.log_inv, Real.log_exp]
  simp_rw [hterm, ← Finset.sum_mul, hp₁, one_mul]; ring

private lemma pointwiseLocalEntropy_constInvariantDensity_pure {Γ : Type*} [Fintype Γ]
    [Nonempty Γ] {p : Γ → ℝ} (α₀ : Γ) (hp₀ : p α₀ = 1) (hp_other : ∀ α ≠ α₀, p α = 0) :
    pointwiseLocalEntropy p (constInvariantDensity p) = 0 := by
  have hnonneg : ∀ α, 0 ≤ p α := fun α ↦ by
    by_cases hα : α = α₀
    · subst hα; linarith
    · linarith [hp_other α hα]
  have hsum : ∑ α, p α = 1 := by
    rw [Finset.sum_eq_single α₀ (fun α _ hα ↦ hp_other α hα)
      (fun h ↦ (h (Finset.mem_univ α₀)).elim), hp₀]
  have hsup : Finset.univ.sup' Finset.univ_nonempty p = 1 := by
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty p fun α _ ↦ ?_)
      (hp₀ ▸ Finset.le_sup' p (Finset.mem_univ α₀))
    by_cases hα : α = α₀
    · subst hα; exact le_of_eq hp₀
    · linarith [hp_other α hα]
  rw [pointwiseLocalEntropy_constInvariantDensity_eq hnonneg hsum, hsup, sub_self]

private lemma classProportion_nonneg {Ω Γ : Type*} {n : ℕ} (D : LabeledDataset Ω Γ n) (α : Γ) :
    0 ≤ classProportion D α := by
  rw [classProportion_def]; positivity

private lemma sum_classProportion_eq_one {Ω Γ : Type*} [Fintype Γ] {n : ℕ} (hn : 0 < n)
    (D : LabeledDataset Ω Γ n) :
    ∑ α : Γ, classProportion D α = 1 := by
  classical
  simp_rw [classProportion_def, classCount_def, ← Finset.sum_div, ← Nat.cast_sum]
  have hdisj : ((Finset.univ : Finset Γ) : Set Γ).PairwiseDisjoint (classIndices D) := by
    intro α _ β _ hαβ
    rw [Function.onFun, Finset.disjoint_left]
    intro i hiα hiβ
    rw [mem_classIndices_iff] at hiα hiβ; exact hαβ (hiα.symm.trans hiβ)
  have hunion : (Finset.univ : Finset Γ).biUnion (classIndices D) = Finset.univ := by
    ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_classIndices_iff, iff_true]
    exact ⟨D.label i, rfl⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin,
    div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### Section 5, Lemma 3: Small-Threshold Limit ($\theta \to 0^+$) -/

/-- If the sample locations of a non-empty dataset $D$ in a metric space are pairwise distinct,
there exists $\theta_0 > 0$ such that for all $0 < \theta \le \theta_0$, each $\theta$-ball
contains only its center and $\widehat{\mathscr{C}_D}(\theta) = 1$ (Section 5, Lemma 3). -/
theorem empClassificability_eq_one_of_injective_of_le {Ω Γ : Type*} [MetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n)
    (hinj : Function.Injective D.point) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ θ₀ → empClassificability D θ = 1 := by
  classical
  let _ := hn
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hball_singleton : ∀ {θ₀ : ℝ},
      (∀ p ∈ offDiag, θ₀ ≤ dist (D.point p.1) (D.point p.2)) →
      ∀ {θ : ℝ}, 0 < θ → θ ≤ θ₀ → ∀ i : Fin n, thresholdBall D (D.point i) θ = {i} := by
    intro θ₀ hθ₀ θ hθ_pos hθ_le i; ext j
    rw [mem_thresholdBall_iff, Finset.mem_singleton]
    refine ⟨fun hdist ↦ ?_, fun h ↦ by subst h; simpa only [dist_self] using hθ_pos⟩
    by_contra hji; linarith [hθ₀ (j, i) (by simp [offDiag, hji])]
  have hentropy_zero : ∀ {θ₀ : ℝ},
      (∀ p ∈ offDiag, θ₀ ≤ dist (D.point p.1) (D.point p.2)) →
      ∀ {θ : ℝ}, 0 < θ → θ ≤ θ₀ → empClassificability D θ = 1 := by
    intro θ₀ hθ₀ θ hθ_pos hθ_le
    have hent : ∀ i : Fin n, empLocalEntropy D (D.point i) θ = 0 := fun i ↦ by
      have hinv : empInvariantDensity D (D.point i) θ =
          constInvariantDensity (empRelProb D (D.point i) θ) :=
        funext fun α ↦ empInvariantDensity_def D (D.point i) θ α
      rw [empLocalEntropy_def, hinv]
      refine pointwiseLocalEntropy_constInvariantDensity_pure (D.label i) ?_ ?_
      · rw [empRelProb_eq_sum, hball_singleton hθ₀ hθ_pos hθ_le i]; simp [Finset.filter_singleton]
      · intro α hα; rw [empRelProb_eq_sum, hball_singleton hθ₀ hθ_pos hθ_le i]; simp [Ne.symm hα]
    rw [empClassificability_def]; simp [hent]
  by_cases hoff : offDiag.Nonempty
  · refine ⟨offDiag.inf' hoff (fun p ↦ dist (D.point p.1) (D.point p.2)), ?_,
      hentropy_zero fun p hp ↦ Finset.inf'_le _ hp⟩
    rw [Finset.lt_inf'_iff]
    exact fun p hp ↦ dist_pos.mpr fun h ↦ (Finset.mem_filter.mp hp).2 (hinj h)
  · exact ⟨1, zero_lt_one, hentropy_zero fun p hp ↦ (hoff ⟨p, hp⟩).elim⟩

/-- For any non-empty dataset with pairwise distinct feature points in a metric space,
$\lim_{\theta \to 0^+} \widehat{\mathscr{C}_D}(\theta) = 1$ (Section 5, Lemma 3). -/
theorem empClassificability_tendsto_one_of_injective {Ω Γ : Type*} [MetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n)
    (hinj : Function.Injective D.point) :
    Tendsto (empClassificability D) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  obtain ⟨θ₀, hθ₀, hconst⟩ := empClassificability_eq_one_of_injective_of_le hn D hinj
  have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), empClassificability D θ = 1 := by
    filter_upwards [Ioo_mem_nhdsGT hθ₀] with θ hθ; exact hconst hθ.1 hθ.2.le
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma prob_eq_zero_of_indepFun_nullSingleton {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableEq Ω]
    (P : Measure E) [IsProbabilityMeasure P] {X Y : E → Ω}
    (hX : Measurable X) (hY : Measurable Y) (hindep : X ⟂ᵢ[P] Y)
    (hnoAtoms : NullSingletonClass (Measure.map X P)) :
    P {ω | X ω = Y ω} = 0 := by
  have hprod : Measure.map (fun ω ↦ (X ω, Y ω)) P = (Measure.map X P).prod (Measure.map Y P) := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [Measure.map_apply (hX.prodMk hY) (hA.prod hB),
      Measure.map_apply hX hA, Measure.map_apply hY hB]
    exact hindep.measure_inter_preimage_eq_mul A B hA hB
  have hdiag : MeasurableSet (Set.diagonal Ω) := measurableSet_diagonal
  have hpre : {ω | X ω = Y ω} = (fun ω ↦ (X ω, Y ω)) ⁻¹' Set.diagonal Ω := rfl
  rw [hpre, ← Measure.map_apply (hX.prodMk hY) hdiag, hprod, Measure.prod_apply_symm hdiag]
  have hslice : ∀ y : Ω,
      Measure.map X P ((fun x : Ω ↦ (x, y)) ⁻¹' Set.diagonal Ω) = 0 := fun y ↦ by
    have heq : (fun x : Ω ↦ (x, y)) ⁻¹' Set.diagonal Ω = {y} := by ext x; simp
    rw [heq]; exact measure_singleton y
  rw [lintegral_congr hslice, lintegral_zero]

/-- A finite collection of mutually independent atomless random variables is almost surely
injective (Section 5, Lemma 3). -/
theorem ae_injective_of_indep_noAtoms {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableEq Ω]
    (P : Measure E) [IsProbabilityMeasure P] {n : ℕ} (X : Fin n → E → Ω)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ∀ i j, i ≠ j → X i ⟂ᵢ[P] X j)
    (hnoAtoms : ∀ i, NullSingletonClass (Measure.map (X i) P)) :
    ∀ᵐ ω ∂P, Function.Injective (fun i ↦ X i ω) := by
  have hpair : ∀ p : Fin n × Fin n, p.1 ≠ p.2 → ∀ᵐ ω ∂P, X p.1 ω ≠ X p.2 ω := fun p hp ↦ by
    rw [ae_iff]
    simpa [not_not] using prob_eq_zero_of_indepFun_nullSingleton P (hmeas p.1) (hmeas p.2)
      (hindep p.1 p.2 hp) (hnoAtoms p.1)
  have hall : ∀ᵐ ω ∂P, ∀ p : Fin n × Fin n, p.1 ≠ p.2 → X p.1 ω ≠ X p.2 ω := by
    rw [ae_all_iff]; intro p
    by_cases hp : p.1 = p.2
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hp).elim
    · filter_upwards [hpair p hp] with ω hω _; exact hω
  filter_upwards [hall] with ω hω i j hij
  by_contra hne; exact hω (i, j) hne hij

/-- Almost surely under independent atomless feature observations, the empirical classificability
$\widehat{\mathscr{C}_D}(\theta)$ converges to $1$ as $\theta \to 0^+$ (Section 5, Lemma 3). -/
theorem empClassificability_tendsto_one_ae {E Ω Γ : Type*} [MeasurableSpace E]
    [MetricSpace Ω] [MeasurableSpace Ω] [MeasurableEq Ω] [Fintype Γ] [Nonempty Γ]
    (P : Measure E) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : Fin n → E → Ω) (Y : E → Fin n → Γ)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ∀ i j, i ≠ j → X i ⟂ᵢ[P] X j)
    (hnoAtoms : ∀ i, NullSingletonClass (Measure.map (X i) P)) :
    ∀ᵐ ω ∂P, Tendsto (empClassificability
      ({ point := fun i ↦ X i ω, label := Y ω } : LabeledDataset Ω Γ n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  filter_upwards [ae_injective_of_indep_noAtoms P X hmeas hindep hnoAtoms] with ω hinj
  exact empClassificability_tendsto_one_of_injective hn _ hinj

/-- High-probability corollary of Lemma 3: under independent atomless feature observations,
$\mathbb{P}(\lim_{\theta \to 0^+} \widehat{\mathscr{C}_D}(\theta) = 1) = 1$. -/
theorem prob_empClassificability_tendsto_one_eq_one {E Ω Γ : Type*} [MeasurableSpace E]
    [MetricSpace Ω] [MeasurableSpace Ω] [MeasurableEq Ω] [Fintype Γ] [Nonempty Γ]
    (P : Measure E) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (X : Fin n → E → Ω) (Y : E → Fin n → Γ)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : ∀ i j, i ≠ j → X i ⟂ᵢ[P] X j)
    (hnoAtoms : ∀ i, NullSingletonClass (Measure.map (X i) P)) :
    P {ω | Tendsto (empClassificability
      ({ point := fun i ↦ X i ω, label := Y ω } : LabeledDataset Ω Γ n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)} = 1 := by
  set S : Set E := {ω | Tendsto (empClassificability
    ({ point := fun i ↦ X i ω, label := Y ω } : LabeledDataset Ω Γ n))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)}
  have hnull : P Sᶜ = 0 :=
    ae_iff.mp (empClassificability_tendsto_one_ae P hn X Y hmeas hindep hnoAtoms)
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
    _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
    _ = P S := by rw [hnull, add_zero]

/-! ### Section 5, Lemma 4: Large-Threshold Limit ($\theta \to \infty$) -/

/-- Once $\theta$ exceeds the diameter of the dataset $D$, every $\theta$-neighborhood covers all
$n$ samples and $\widehat{\mathscr{C}_D}(\theta)$ equals the majority-class proportion
$\max_{\alpha \in \Gamma} |D_\alpha| / |D|$ (Section 5, Lemma 4). -/
theorem empClassificability_eq_sup_proportion_of_gt {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) :
    ∃ Θ : ℝ, 0 ≤ Θ ∧ ∀ {θ : ℝ}, Θ < θ →
      empClassificability D θ = Finset.univ.sup' Finset.univ_nonempty (classProportion D) := by
  classical
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Θ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin n × Fin n ↦ dist (D.point p.1) (D.point p.2))
  refine ⟨Θ, ?_, ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
    have hle := Finset.le_sup' (fun p : Fin n × Fin n ↦ dist (D.point p.1) (D.point p.2))
      (Finset.mem_univ (i₀, i₀))
    simpa only [dist_self] using hle
  · intro θ hθ
    have hball_univ : ∀ i : Fin n, thresholdBall D (D.point i) θ = Finset.univ := fun i ↦ by
      ext j; rw [mem_thresholdBall_iff]; simp only [Finset.mem_univ, iff_true]
      exact lt_of_le_of_lt (Finset.le_sup'
        (fun p : Fin n × Fin n ↦ dist (D.point p.1) (D.point p.2)) (Finset.mem_univ (j, i))) hθ
    have hprob : ∀ (i : Fin n) (α : Γ), empRelProb D (D.point i) θ α = classProportion D α := by
      intro i α; rw [empRelProb_eq_sum, hball_univ i, classProportion_def, classCount_def]
      have hcard_eq : (Finset.univ.filter fun j ↦ D.label j = α).card =
          (classIndices D α).card := by congr 1; ext j; simp [mem_classIndices_iff]
      simp [hcard_eq]
    have hent : ∀ i : Fin n, empLocalEntropy D (D.point i) θ =
        1 - Finset.univ.sup' Finset.univ_nonempty (classProportion D) := fun i ↦ by
      have hfn : empRelProb D (D.point i) θ = classProportion D := funext (hprob i)
      have hinv : empInvariantDensity D (D.point i) θ =
          constInvariantDensity (empRelProb D (D.point i) θ) :=
        funext fun α ↦ empInvariantDensity_def D (D.point i) θ α
      rw [empLocalEntropy_def, hinv, hfn]
      exact pointwiseLocalEntropy_constInvariantDensity_eq
        (classProportion_nonneg D) (sum_classProportion_eq_one hn D)
    rw [empClassificability_def]
    simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]; ring

/-- As $\theta \to \infty$, $\widehat{\mathscr{C}_D}(\theta)$ converges to the majority-class
proportion $\max_{\alpha \in \Gamma} |D_\alpha| / |D|$ (Section 5, Lemma 4). -/
theorem empClassificability_tendsto_sup_proportion {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) :
    Tendsto (empClassificability D) Filter.atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty (classProportion D))) := by
  obtain ⟨Θ, _, hconst⟩ := empClassificability_eq_sup_proportion_of_gt hn D
  have hev : ∀ᶠ θ in Filter.atTop,
      empClassificability D θ = Finset.univ.sup' Finset.univ_nonempty (classProportion D) :=
    (Filter.eventually_gt_atTop Θ).mono fun _ h ↦ hconst h
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-! ### Section 5, Lemma 5: $k$-Nearest Neighbor Local Probability Consistency -/

private lemma weightedRelClassProb_mem_Icc {Ω Γ : Type*} [Fintype Γ] (prior : Γ → ℝ)
    (f : Γ → Ω → ℝ) (hprior : ∀ β, 0 ≤ prior β) (hf : ∀ β y, 0 ≤ f β y) (y : Ω) (α : Γ) :
    weightedRelClassProb prior f y α ∈ Set.Icc 0 1 := by
  rw [weightedRelClassProb_def, Set.mem_Icc]
  have hnum : 0 ≤ prior α * f α y := mul_nonneg (hprior α) (hf α y)
  have hle : prior α * f α y ≤ ∑ β : Γ, prior β * f β y :=
    Finset.single_le_sum (fun β _ ↦ mul_nonneg (hprior β) (hf β y)) (Finset.mem_univ α)
  refine ⟨div_nonneg hnum (le_trans hnum hle), ?_⟩
  rcases eq_or_lt_of_le (le_trans hnum hle) with hzero | hpos
  · rw [← hzero, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr hle

private lemma continuous_mixture_sum {Ω Γ : Type*} [TopologicalSpace Ω] [Fintype Γ]
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (hf_cont : ∀ β, Continuous (f β)) :
    Continuous fun y ↦ ∑ β : Γ, prior β * f β y := by
  classical
  refine Finset.induction_on Finset.univ continuous_const fun β s hβ ih ↦ ?_
  have hfun : (fun y ↦ ∑ γ ∈ insert β s, prior γ * f γ y) =
      (fun y ↦ prior β * f β y) + fun y ↦ ∑ γ ∈ s, prior γ * f γ y :=
    funext fun y ↦ Finset.sum_insert hβ
  rw [hfun]; exact (continuous_const.mul (hf_cont β)).add ih

private lemma measurable_weightedRelClassProb {Ω Γ : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [Fintype Γ] (prior : Γ → ℝ) (f : Γ → Ω → ℝ)
    (hf_cont : ∀ β, Continuous (f β)) (α : Γ) :
    Measurable fun y ↦ weightedRelClassProb prior f y α := by
  have heq : (fun y ↦ weightedRelClassProb prior f y α) =
      fun y ↦ (prior α * f α y) / ∑ β : Γ, prior β * f β y :=
    funext fun y ↦ weightedRelClassProb_def prior f y α
  rw [heq]
  exact (continuous_const.mul (hf_cont α)).measurable.div
    (continuous_mixture_sum prior f hf_cont).measurable

private lemma continuousAt_weightedRelClassProb {Ω Γ : Type*} [TopologicalSpace Ω] [Fintype Γ]
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (x : Ω) (α : Γ)
    (hf_cont : ∀ β, Continuous (f β)) (hdenom_pos : 0 < ∑ β, prior β * f β x) :
    ContinuousAt (fun y ↦ weightedRelClassProb prior f y α) x := by
  have heq : (fun y ↦ weightedRelClassProb prior f y α) =
      (fun y ↦ prior α * f α y) / fun y ↦ ∑ β : Γ, prior β * f β y :=
    funext fun y ↦ weightedRelClassProb_def prior f y α
  rw [heq]
  exact (continuous_const.mul (hf_cont α)).continuousAt.div
    (continuous_mixture_sum prior f hf_cont).continuousAt hdenom_pos.ne'

private lemma integral_mul_residual_eq_zero {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] (μ : Measure (Ω × Γ))
    [IsProbabilityMeasure μ] (ϕ : Ω × Γ → ℝ)
    (hϕ_meas : Measurable ϕ) (hϕ_bound : ∀ z, |ϕ z| ≤ 1)
    (hϕ_set : ∀ {A : Set Ω}, MeasurableSet A → ∫ z in A ×ˢ Set.univ, ϕ z ∂μ = 0)
    {g : Ω → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bound : ∀ y, |g y| ≤ C) :
    ∫ z, g z.1 * ϕ z ∂μ = 0 := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨y₀⟩ := hΩ
    have hC : 0 ≤ C := le_trans (abs_nonneg (g y₀)) (hg_bound y₀)
    have hsimple : ∀ s : SimpleFunc Ω ℝ, ∫ z, s z.1 * ϕ z ∂μ = 0 := fun s ↦ by
      refine SimpleFunc.induction (motive := fun s ↦ ∫ z, s z.1 * ϕ z ∂μ = 0) ?_ ?_ s
      · intro c A hA
        have hpcw : (fun z : Ω × Γ ↦
            (SimpleFunc.piecewise A hA (SimpleFunc.const Ω c) (SimpleFunc.const Ω 0)) z.1 * ϕ z) =
            (A ×ˢ Set.univ).indicator (fun z ↦ c * ϕ z) := by
          ext ⟨y, γ⟩; by_cases hy : y ∈ A <;> simp [SimpleFunc.piecewise_apply, hy]
        rw [hpcw, integral_indicator (hA.prod MeasurableSet.univ), integral_const_mul,
          hϕ_set hA, mul_zero]
      · intro f₁ f₂ _ hf₁ hf₂
        have hadd : (fun z : Ω × Γ ↦ (f₁ + f₂) z.1 * ϕ z) =
            fun z ↦ f₁ z.1 * ϕ z + f₂ z.1 * ϕ z := funext fun z ↦ by simp [add_mul]
        have hint_f : ∀ f : SimpleFunc Ω ℝ, Integrable (fun z : Ω × Γ ↦ f z.1 * ϕ z) μ :=
          fun f ↦ by
            obtain ⟨B, hB⟩ := f.exists_forall_norm_le
            refine Integrable.of_bound
              ((f.measurable.comp measurable_fst).mul hϕ_meas).aestronglyMeasurable B
              (Filter.Eventually.of_forall fun z ↦ ?_)
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (by rfl) (hϕ_bound z) (abs_nonneg _) (abs_nonneg _)).trans
              (by simpa [Real.norm_eq_abs] using hB z.1)
        rw [hadd, integral_add (hint_f f₁) (hint_f f₂), hf₁, hf₂, add_zero]
    let seq : ℕ → SimpleFunc Ω ℝ := SimpleFunc.approxOn g hg_meas Set.univ 0 (Set.mem_univ 0)
    have hlim : Tendsto (fun m ↦ ∫ z, seq m z.1 * ϕ z ∂μ) Filter.atTop
        (nhds (∫ z, g z.1 * ϕ z ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * C)
        (fun m ↦ (((seq m).measurable.comp measurable_fst).mul hϕ_meas).aestronglyMeasurable)
        (integrable_const (2 * C)) (fun m ↦ Filter.Eventually.of_forall fun z ↦ ?_)
        (Filter.Eventually.of_forall fun z ↦
          (SimpleFunc.tendsto_approxOn hg_meas (Set.mem_univ (0 : ℝ)) (x := z.1) (by simp)).mul
            tendsto_const_nhds)
      rw [Real.norm_eq_abs, abs_mul]
      have hseq_le : |seq m z.1| ≤ |g z.1| + |g z.1| := by
        have h := SimpleFunc.norm_approxOn_zero_le hg_meas (Set.mem_univ (0 : ℝ)) z.1 m
        rwa [Real.norm_eq_abs, Real.norm_eq_abs] at h
      calc |seq m z.1| * |ϕ z| ≤ (|g z.1| + |g z.1|) * 1 :=
            mul_le_mul hseq_le (hϕ_bound z) (abs_nonneg _) (by positivity)
        _ ≤ 2 * C := by linarith [hg_bound z.1]
    simp_rw [hsimple] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · have : IsEmpty (Ω × Γ) := ⟨fun z ↦ hΩ ⟨z.1⟩⟩
    exact integral_of_isEmpty

private lemma measurable_piSplitAt_symm {α : Type*} [MeasurableSpace α] {n : ℕ} (j : Fin n) :
    Measurable (Equiv.piSplitAt j (fun _ : Fin n ↦ α)).symm := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  by_cases hr : r = j
  · subst hr; simp [Equiv.piSplitAt_symm_apply, measurable_fst]
  · simp only [Equiv.piSplitAt_symm_apply, hr, ↓reduceDIte]
    exact (measurable_pi_apply (⟨r, hr⟩ : {i // i ≠ j})).comp measurable_snd

private lemma measurable_piSplitAt_symm_fst {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] {n : ℕ} (j : Fin n) :
    Measurable fun q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ) ↦
      (fun r : Fin n ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1) :=
  measurable_pi_iff.mpr fun r ↦
    measurable_fst.comp ((measurable_pi_apply r).comp (measurable_piSplitAt_symm j))

private lemma piSplitAt_symm_fst_apply {Ω Γ : Type*} {n : ℕ} (j : Fin n)
    (z : Ω × Γ) (w' : {r : Fin n // r ≠ j} → Ω × Γ) :
    (fun r : Fin n ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm (z, w') r).1) =
      fun r : Fin n ↦ if hr : r = j then z.1 else (w' ⟨r, hr⟩).1 := by
  ext r; by_cases hr : r = j
  · subst hr; simp [Equiv.piSplitAt_symm_apply]
  · simp [Equiv.piSplitAt_symm_apply, hr]

private lemma integrable_of_abs_le_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hb x)

private lemma integral_piSplit_coord {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure (Ω × Γ)) [IsProbabilityMeasure μ] {n : ℕ} (j : Fin n)
    {F : (Fin n → Ω × Γ) → ℝ} (G : (Ω × Γ) → ({r : Fin n // r ≠ j} → Ω × Γ) → ℝ)
    (hFG : ∀ w : Fin n → Ω × Γ,
      F w = G (w j) (fun r : {i : Fin n // i ≠ j} ↦ w r.1))
    (hG_int : Integrable (fun q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ) ↦ G q.1 q.2)
      (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ))) :
    ∫ w : Fin n → Ω × Γ, F w ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ w' : {r : Fin n // r ≠ j} → Ω × Γ, ∫ z : Ω × Γ, G z w' ∂μ ∂
        (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ) := by
  let e := Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)
  let mp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ μ)
      (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ)) :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin n ↦ μ) j
  have he_meas : Measurable e :=
    (measurable_pi_apply j).prodMk
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
  have hme : MeasurableEmbedding e :=
    { injective := e.injective
      measurable := he_meas
      measurableSet_image' := fun s hs ↦ by
        rw [e.image_eq_preimage_symm]
        exact (measurable_piSplitAt_symm j) hs }
  calc ∫ w : Fin n → Ω × Γ, F w ∂(Measure.pi fun _ : Fin n ↦ μ)
      = ∫ w : Fin n → Ω × Γ, G (e w).1 (e w).2 ∂(Measure.pi fun _ : Fin n ↦ μ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun w ↦ hFG w)
    _ = ∫ q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ), G q.1 q.2 ∂
          (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ)) :=
        mp.integral_comp hme (fun q ↦ G q.1 q.2)
    _ = ∫ w' : {r : Fin n // r ≠ j} → Ω × Γ, ∫ z : Ω × Γ, G z w' ∂μ ∂
          (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ) := integral_prod_symm _ hG_int

private lemma knnSet_variance_bound {E Ω Γ : Type*} [MeasurableSpace E]
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [DecidableEq Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    (P : Measure E) [IsProbabilityMeasure P]
    (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hX_meas : ∀ m, Measurable (X m)) (hY_meas : ∀ m, Measurable (Y m))
    (hiid : ProbabilityTheory.iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (x : Ω) (α : Γ)
    (hprior_nonneg : ∀ β, 0 ≤ prior β) (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hf_cont : ∀ β, Continuous (f β))
    (hcond : ∀ {A : Set Ω}, MeasurableSet A →
      ∫ ω in {ω | X 0 ω ∈ A}, (if Y 0 ω = α then (1 : ℝ) else 0) ∂P =
        ∫ ω in {ω | X 0 ω ∈ A}, weightedRelClassProb prior f (X 0 ω) α ∂P)
    {n k : ℕ} (hk_pos : 0 < k) (hk_le : k ≤ n)
    {δ ε : ℝ} (hε : 0 < ε)
    (hcont_δ : ∀ y : Ω, dist y x < δ →
      |weightedRelClassProb prior f y α - weightedRelClassProb prior f x α| ≤ ε / 2) :
    P.real ({ω | ∀ j ∈ knnSet (prefixDataset X Y n ω) x k, dist (X j.1 ω) x < δ} ∩
      {ω | ε ≤ |empRelProbKNN (prefixDataset X Y n ω) x k α -
        weightedRelClassProb prior f x α|}) ≤
      1 / (4 * (k : ℝ) * (ε / 2) ^ 2) := by
  classical
  let knnFn : (Fin n → Ω) → Finset (Fin n) := fun v ↦
    knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x k
  have hknn_meas : ∀ s, MeasurableSet {v : Fin n → Ω | knnFn v = s} := fun s ↦
    measurableSet_knnSet_eq x k s
  have hknn_eq : ∀ ω, knnSet (prefixDataset X Y n ω) x k = knnFn (fun j : Fin n ↦ X j.1 ω) :=
    fun ω ↦ (knnSet_eq_point (prefixDataset X Y n ω) x k).trans (by congr 1; ext j; simp)
  have hknn_card : ∀ ω, (knnSet (prefixDataset X Y n ω) x k).card = k := fun ω ↦
    knnSet_card_of_le (prefixDataset X Y n ω) x hk_le
  let Z : ℕ → E → Ω × Γ := fun m ω ↦ (X m ω, Y m ω)
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦ (hX_meas m).prodMk (hY_meas m)
  let μ : Measure (Ω × Γ) := Measure.map (Z 0) P
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let pFn : Ω → ℝ := fun y ↦ weightedRelClassProb prior f y α
  have hp_meas : Measurable pFn := measurable_weightedRelClassProb prior f hf_cont α
  have hp_Icc : ∀ y, pFn y ∈ Set.Icc 0 1 := fun y ↦
    weightedRelClassProb_mem_Icc prior f hprior_nonneg hf_nonneg y α
  let indFn : Ω × Γ → ℝ := fun z ↦ if z.2 = α then 1 else 0
  have hind_meas : Measurable indFn :=
    measurable_const.ite (measurable_snd (MeasurableSet.of_discrete (s := {α}))) measurable_const
  let ϕ : Ω × Γ → ℝ := fun z ↦ indFn z - pFn z.1
  have hϕ_meas : Measurable ϕ := hind_meas.sub (hp_meas.comp measurable_fst)
  have hϕ_bound : ∀ z, |ϕ z| ≤ 1 := fun z ↦ by
    have hp01 := hp_Icc z.1; rw [abs_le]
    by_cases hz : z.2 = α <;> simp [ϕ, indFn, hz] <;> constructor <;> linarith [hp01.1, hp01.2]
  have hϕ_set : ∀ {A : Set Ω}, MeasurableSet A → ∫ z in A ×ˢ Set.univ, ϕ z ∂μ = 0 := by
    intro A hA
    have hint_ϕ : Integrable ϕ μ := integrable_of_abs_le_const (C := 1) hϕ_meas hϕ_bound
    rw [← integral_indicator (hA.prod MeasurableSet.univ),
      integral_map (hZ_meas 0).aemeasurable
        (hint_ϕ.indicator (hA.prod MeasurableSet.univ)).aestronglyMeasurable]
    have hcomp : (fun ω ↦ (A ×ˢ Set.univ).indicator ϕ (Z 0 ω)) =
        (X 0 ⁻¹' A).indicator (fun ω ↦ indFn (Z 0 ω) - pFn (X 0 ω)) := by
      ext ω; by_cases hω : X 0 ω ∈ A <;> simp [Z, ϕ, hω]
    have hint_i1 : Integrable (fun ω ↦ indFn (Z 0 ω)) P :=
      integrable_of_abs_le_const (C := 1) (hind_meas.comp (hZ_meas 0)) fun ω ↦ by
        dsimp [indFn]; split_ifs <;> norm_num
    have hint_i2 : Integrable (fun ω ↦ pFn (X 0 ω)) P :=
      integrable_of_abs_le_const (C := 1) (hp_meas.comp (hX_meas 0)) fun ω ↦ by
        have h01 := hp_Icc (X 0 ω); rw [abs_of_nonneg h01.1]; exact h01.2
    rw [hcomp, integral_indicator (hA.preimage (hX_meas 0)),
      integral_sub hint_i1.integrableOn hint_i2.integrableOn, sub_eq_zero]
    exact hcond hA
  have horth : ∀ {g : Ω → ℝ}, Measurable g → ∀ {C : ℝ}, (∀ y, |g y| ≤ C) →
      ∫ z, g z.1 * ϕ z ∂μ = 0 := fun hg _ hb ↦
    integral_mul_residual_eq_zero μ ϕ hϕ_meas hϕ_bound hϕ_set hg hb
  have hsq : ∀ {g : Ω → ℝ}, Measurable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      ∫ z, g z.1 * (ϕ z) ^ 2 ∂μ ≤ (1 / 4 : ℝ) * ∫ z, g z.1 ∂μ := by
    intro g hg hg0 hg1
    let hlin : Ω → ℝ := fun y ↦ g y * (1 - 2 * pFn y)
    have hhlin_meas : Measurable hlin :=
      hg.mul (measurable_const.sub (measurable_const.mul hp_meas))
    have hhlin_bound : ∀ y, |hlin y| ≤ 3 := fun y ↦ by
      have hp01 := hp_Icc y
      have habs : |1 - 2 * pFn y| ≤ 3 := abs_le.mpr ⟨by linarith [hp01.2], by linarith [hp01.1]⟩
      rw [abs_mul, abs_of_nonneg (hg0 y)]
      exact (mul_le_mul (hg1 y) habs (abs_nonneg _) zero_le_one).trans_eq (by norm_num)
    have hdecomp : ∀ z : Ω × Γ, g z.1 * (ϕ z) ^ 2 =
        hlin z.1 * ϕ z + g z.1 * (pFn z.1 * (1 - pFn z.1)) := fun z ↦ by
      have hind2 : (indFn z) ^ 2 = indFn z := by by_cases hz : z.2 = α <;> simp [indFn, hz]
      dsimp [hlin, ϕ]; linear_combination g z.1 * hind2
    have hint1 : Integrable (fun z ↦ hlin z.1 * ϕ z) μ :=
      integrable_of_abs_le_const (C := 3) ((hhlin_meas.comp measurable_fst).mul hϕ_meas) fun z ↦ by
        rw [abs_mul]
        nlinarith [hhlin_bound z.1, hϕ_bound z, abs_nonneg (hlin z.1), abs_nonneg (ϕ z)]
    have hint2 : Integrable (fun z ↦ g z.1 * (pFn z.1 * (1 - pFn z.1))) μ :=
      integrable_of_abs_le_const (C := 1) ((hg.comp measurable_fst).mul
        ((hp_meas.comp measurable_fst).mul (measurable_const.sub (hp_meas.comp measurable_fst))))
        fun z ↦ by
          have hp01 := hp_Icc z.1
          have hqnn : 0 ≤ pFn z.1 * (1 - pFn z.1) := mul_nonneg hp01.1 (sub_nonneg.mpr hp01.2)
          have hqle : pFn z.1 * (1 - pFn z.1) ≤ 1 := by nlinarith [sq_nonneg (pFn z.1 - 1 / 2)]
          change |g z.1 * (pFn z.1 * (1 - pFn z.1))| ≤ 1
          rw [abs_of_nonneg (mul_nonneg (hg0 z.1) hqnn)]
          exact (mul_le_mul (hg1 z.1) hqle hqnn zero_le_one).trans_eq (one_mul 1)
    have hint3 : Integrable (fun z ↦ (1 / 4 : ℝ) * g z.1) μ :=
      integrable_of_abs_le_const (C := 1) (measurable_const.mul (hg.comp measurable_fst)) fun z ↦ by
        rw [abs_of_nonneg (mul_nonneg (by norm_num) (hg0 z.1))]; linarith [hg1 z.1]
    simp_rw [hdecomp]
    rw [integral_add hint1 hint2, horth hhlin_meas hhlin_bound, zero_add, ← integral_const_mul]
    refine integral_mono hint2 hint3 fun z ↦ ?_
    have hquad : pFn z.1 * (1 - pFn z.1) ≤ 1 / 4 := by nlinarith [sq_nonneg (pFn z.1 - 1 / 2)]
    nlinarith [hg0 z.1]
  have hpi : Measure.map (fun ω (j : Fin n) ↦ Z j.1 ω) P = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hindep_fin : ProbabilityTheory.iIndepFun (fun j : Fin n ↦ Z j.1) P :=
      hiid.precomp Fin.val_injective
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      (fun j : Fin n ↦ (hZ_meas j.1).aemeasurable)] at hindep_fin
    have hmarg : (fun j : Fin n ↦ Measure.map (Z j.1) P) = fun _ : Fin n ↦ μ :=
      funext fun j ↦ (hident j.1).map_eq
    rwa [hmarg] at hindep_fin
  let Xfin : E → Fin n → Ω := fun ω j ↦ X j.1 ω
  have hXfin_meas : Measurable Xfin := measurable_pi_iff.mpr fun j ↦ hX_meas j.1
  let B : Set E := {ω | ∀ j ∈ knnSet (prefixDataset X Y n ω) x k, dist (X j.1 ω) x < δ}
  let A_err : Set E := {ω | ε ≤ |empRelProbKNN (prefixDataset X Y n ω) x k α - pFn x|}
  let S_idx : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  let G : Finset (Fin n) → Set (Fin n → Ω) := fun s ↦
    {v | knnFn v = s} ∩ ⋂ j ∈ s, {v | dist (v j) x < δ}
  have hG_meas : ∀ s, MeasurableSet (G s) := fun s ↦
    (hknn_meas s).inter (Finset.measurableSet_biInter s fun j _ ↦
      (isOpen_lt (Continuous.dist continuous_id continuous_const)
        continuous_const).measurableSet.preimage (measurable_pi_apply j))
  let H : Finset (Fin n) → Set E := fun s ↦ Xfin ⁻¹' G s
  have hH_meas : ∀ s, MeasurableSet (H s) := fun s ↦ (hG_meas s).preimage hXfin_meas
  have hH_eq : ∀ s ∈ S_idx, H s = B ∩ {ω | knnSet (prefixDataset X Y n ω) x k = s} := by
    intro s _; ext ω
    simp only [H, G, B, Xfin, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_iInter, hknn_eq ω]
    exact ⟨fun ⟨hs, hd⟩ ↦ ⟨fun j hj ↦ hd j (hs ▸ hj), hs⟩,
      fun ⟨hd, hs⟩ ↦ ⟨hs, fun j hj ↦ hd j (hs.symm ▸ hj)⟩⟩
  have hB_union : B = ⋃ s ∈ S_idx, H s := by
    ext ω; simp only [Set.mem_iUnion, exists_prop]
    refine ⟨fun hω ↦ ⟨knnSet (prefixDataset X Y n ω) x k,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hknn_card ω⟩, ?_⟩,
      fun ⟨s, hs, hω⟩ ↦ (hH_eq s hs ▸ hω).1⟩
    rw [hH_eq _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hknn_card ω⟩)]
    exact ⟨hω, rfl⟩
  have hH_disj : (S_idx : Set (Finset (Fin n))).PairwiseDisjoint H := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rw [hH_eq s₁ hs₁] at h₁; rw [hH_eq s₂ hs₂] at h₂; exact hne (h₁.2.symm.trans h₂.2)
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_real_ne : (k : ℝ) ≠ 0 := hk_real_pos.ne'
  let ξ : Fin n → E → ℝ := fun j ω ↦ ϕ (Z j.1 ω)
  have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ hϕ_meas.comp (hZ_meas j.1)
  have hξ_bound : ∀ j ω, |ξ j ω| ≤ 1 := fun j ω ↦ hϕ_bound (Z j.1 ω)
  have hA_meas : MeasurableSet A_err := by
    have hemp_meas : Measurable fun ω ↦ empRelProbKNN (prefixDataset X Y n ω) x k α := by
      have heq : (fun ω ↦ empRelProbKNN (prefixDataset X Y n ω) x k α) =
          fun ω ↦ ((∑ j : Fin n,
            (if j ∈ knnFn (Xfin ω) then (1 : ℝ) else 0) * indFn (Z j.1 ω)) / (k : ℝ)) := by
        ext ω; rw [empRelProbKNN_eq_sum, hknn_eq ω]; simp only [prefixDataset_label]
        congr 1; rw [Nat.cast_sum]
        symm
        calc ∑ j : Fin n, (if j ∈ knnFn (Xfin ω) then (1 : ℝ) else 0) * indFn (Z j.1 ω)
            = ∑ j : Fin n, if j ∈ knnFn (Xfin ω) then indFn (Z j.1 ω) else 0 :=
              Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
          _ = ∑ j ∈ knnFn (Xfin ω), indFn (Z j.1 ω) := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ j ∈ knnFn (Xfin ω), ((if Y j.1 ω = α then (1 : ℕ) else 0 : ℕ) : ℝ) :=
              Finset.sum_congr rfl fun j _ ↦ by
                dsimp [indFn, Z]; by_cases hj : Y j.1 ω = α <;> simp [hj]
      rw [heq]
      refine (Finset.measurable_sum Finset.univ fun j _ ↦ ?_).div_const _
      have hset_j : {ω | j ∈ knnFn (Xfin ω)} =
          ⋃ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ j ∈ T),
            Xfin ⁻¹' {v | knnFn v = T} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, Set.mem_preimage]
        exact ⟨fun hj ↦ ⟨knnFn (Xfin ω), hj, rfl⟩, fun ⟨_, hj, hT⟩ ↦ hT ▸ hj⟩
      have hmeas_j : MeasurableSet {ω | j ∈ knnFn (Xfin ω)} := by
        rw [hset_j]
        exact Finset.measurableSet_biUnion _ fun T _ ↦ (hknn_meas T).preimage hXfin_meas
      exact (measurable_const.ite hmeas_j measurable_const).mul (hind_meas.comp (hZ_meas j.1))
    exact isClosed_Ici.measurableSet.preimage (hemp_meas.sub measurable_const).norm
  have hstep_s : ∀ s ∈ S_idx,
      ((k : ℝ) * (ε / 2)) ^ 2 * P.real (H s ∩ A_err) ≤ ((k : ℝ) / 4) * P.real (H s) := by
    intro s hs
    have hs_card : s.card = k := (Finset.mem_powersetCard.mp hs).2
    have hdev : ∀ ω ∈ H s ∩ A_err, ((k : ℝ) * (ε / 2)) ^ 2 ≤ (∑ j ∈ s, ξ j ω) ^ 2 := by
      intro ω ⟨hHs, hA⟩
      rw [hH_eq s hs] at hHs
      have hp_eq : empRelProbKNN (prefixDataset X Y n ω) x k α =
          (∑ j ∈ s, indFn (Z j.1 ω)) / (k : ℝ) := by
        rw [empRelProbKNN_eq_sum, hHs.2]
        congr 1; rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [indFn, Z]; by_cases hj : Y j.1 ω = α <;> simp [hj]
      have hp_mean : pFn x = (∑ _j ∈ s, pFn x) / (k : ℝ) := by
        rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_div_cancel_left₀ _ hk_real_ne]
      have hdiff : empRelProbKNN (prefixDataset X Y n ω) x k α - pFn x =
          (∑ j ∈ s, ξ j ω) / (k : ℝ) + (∑ j ∈ s, (pFn (X j.1 ω) - pFn x)) / (k : ℝ) := by
        rw [hp_eq]
        conv_lhs => rhs; rw [hp_mean]
        calc (∑ j ∈ s, indFn (Z j.1 ω)) / (k : ℝ) - (∑ _j ∈ s, pFn x) / (k : ℝ)
            = (∑ j ∈ s, (indFn (Z j.1 ω) - pFn x)) / (k : ℝ) := by
              rw [← sub_div, ← Finset.sum_sub_distrib]
          _ = (∑ j ∈ s, (ξ j ω + (pFn (X j.1 ω) - pFn x))) / (k : ℝ) := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [ξ, ϕ, Z]; ring
          _ = (∑ j ∈ s, ξ j ω) / (k : ℝ) + (∑ j ∈ s, (pFn (X j.1 ω) - pFn x)) / (k : ℝ) := by
              rw [Finset.sum_add_distrib, add_div]
      have hbias : |(∑ j ∈ s, (pFn (X j.1 ω) - pFn x)) / (k : ℝ)| ≤ ε / 2 := by
        rw [abs_div, abs_of_pos hk_real_pos, div_le_iff₀ hk_real_pos]
        calc |∑ j ∈ s, (pFn (X j.1 ω) - pFn x)| ≤ ∑ j ∈ s, |pFn (X j.1 ω) - pFn x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ s, (ε / 2) :=
              Finset.sum_le_sum fun j hj ↦ hcont_δ (X j.1 ω) (hHs.1 j (hHs.2 ▸ hj))
          _ = (ε / 2) * (k : ℝ) := by rw [Finset.sum_const, hs_card, nsmul_eq_mul, mul_comm]
      have habs : ε ≤ |(∑ j ∈ s, ξ j ω) / (k : ℝ)| + ε / 2 := by
        calc ε ≤ |empRelProbKNN (prefixDataset X Y n ω) x k α - pFn x| := hA
          _ ≤ |(∑ j ∈ s, ξ j ω) / (k : ℝ)| +
                |(∑ j ∈ s, (pFn (X j.1 ω) - pFn x)) / (k : ℝ)| := by
              rw [hdiff]; exact abs_add_le _ _
          _ ≤ |(∑ j ∈ s, ξ j ω) / (k : ℝ)| + ε / 2 := by linarith
      have hk_eps : (k : ℝ) * (ε / 2) ≤ |∑ j ∈ s, ξ j ω| := by
        have h1 : ε / 2 ≤ |∑ j ∈ s, ξ j ω| / (k : ℝ) := by
          rw [abs_div, abs_of_pos hk_real_pos] at habs; linarith
        rwa [le_div_iff₀ hk_real_pos, mul_comm] at h1
      calc ((k : ℝ) * (ε / 2)) ^ 2 ≤ |∑ j ∈ s, ξ j ω| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hk_eps 2
        _ = (∑ j ∈ s, ξ j ω) ^ 2 := sq_abs _
    have hint_sq_bound : Integrable (fun ω ↦ (∑ j ∈ s, ξ j ω) ^ 2) P :=
      integrable_of_abs_le_const (C := (k : ℝ) ^ 2)
        ((Finset.measurable_sum s fun j _ ↦ hξ_meas j).pow_const 2) fun ω ↦ by
          have habs_le : |∑ j ∈ s, ξ j ω| ≤ (k : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun j _ ↦ hξ_bound j ω).trans (by simp [hs_card]))
          change |(∑ j ∈ s, ξ j ω) ^ 2| ≤ (k : ℝ) ^ 2
          rw [abs_sq, ← sq_abs (∑ j ∈ s, ξ j ω)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hmarkov : ((k : ℝ) * (ε / 2)) ^ 2 * P.real (H s ∩ A_err) ≤
        ∫ ω in H s, (∑ j ∈ s, ξ j ω) ^ 2 ∂P := by
      have hset : ((k : ℝ) * (ε / 2)) ^ 2 * P.real (H s ∩ A_err) ≤
          ∫ ω in H s ∩ A_err, (∑ j ∈ s, ξ j ω) ^ 2 ∂P := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        exact setIntegral_mono_on (integrableOn_const (by simp)) hint_sq_bound.integrableOn
          ((hH_meas s).inter hA_meas) hdev
      exact hset.trans (setIntegral_mono_set hint_sq_bound.integrableOn
        (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _) Set.inter_subset_left.eventuallySubset)
    let indG : (Fin n → Ω) → ℝ := (G s).indicator fun _ ↦ 1
    have hindG_meas : Measurable indG := measurable_const.indicator (hG_meas s)
    have hindG_bound : ∀ v, |indG v| ≤ 1 := fun v ↦ by
      by_cases hv : v ∈ G s <;> simp [indG, hv]
    have hZfin_meas : Measurable (fun ω (r : Fin n) ↦ Z r.1 ω) :=
      measurable_pi_iff.mpr fun r ↦ hZ_meas r.1
    have hH_real : P.real (H s) =
        ∫ w : Fin n → Ω × Γ, indG (fun r ↦ (w r).1) ∂(Measure.pi fun _ : Fin n ↦ μ) := by
      have h1 : P.real (H s) = ∫ ω, indG (Xfin ω) ∂P := by
        have hcomp : (fun ω ↦ indG (Xfin ω)) = (H s).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω; by_cases hω : ω ∈ H s
          · have hG : Xfin ω ∈ G s := hω
            simp [indG, hω, hG]
          · have hG : Xfin ω ∉ G s := hω
            simp [indG, hω, hG]
        rw [hcomp, integral_indicator (hH_meas s), setIntegral_const, smul_eq_mul, mul_one,
          Measure.real]
      rw [h1, ← hpi]
      exact (integral_map hZfin_meas.aemeasurable
        (hindG_meas.comp (measurable_pi_iff.mpr fun r ↦
          measurable_fst.comp (measurable_pi_apply r))).aestronglyMeasurable).symm
    have hdiag_term : ∀ j ∈ s, ∫ ω in H s, (ξ j ω) ^ 2 ∂P ≤ (1 / 4 : ℝ) * P.real (H s) := by
      intro j _
      let ν_rest : Measure ({r : Fin n // r ≠ j} → Ω × Γ) :=
        Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ
      have hcomp_j : (H s).indicator (fun ω ↦ (ξ j ω) ^ 2) =
          fun ω ↦ indG (Xfin ω) * (ϕ (Z j.1 ω)) ^ 2 := by
        ext ω; by_cases hω : ω ∈ H s
        · have hG : Xfin ω ∈ G s := hω
          simp [indG, ξ, hω, hG]
        · have hG : Xfin ω ∉ G s := hω
          simp [indG, hω, hG]
      have hmap_j : ∫ ω, indG (Xfin ω) * (ϕ (Z j.1 ω)) ^ 2 ∂P =
          ∫ w : Fin n → Ω × Γ, indG (fun r ↦ (w r).1) * (ϕ (w j)) ^ 2 ∂
            (Measure.pi fun _ : Fin n ↦ μ) := by
        rw [← hpi]
        exact (integral_map hZfin_meas.aemeasurable
          ((hindG_meas.comp (measurable_pi_iff.mpr fun r ↦
            measurable_fst.comp (measurable_pi_apply r))).mul
            ((hϕ_meas.comp (measurable_pi_apply j)).pow_const 2)).aestronglyMeasurable).symm
      rw [← integral_indicator (hH_meas s), hcomp_j, hmap_j, hH_real]
      have hint_p1 : Integrable (fun q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ) ↦
          indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1) *
            (ϕ q.1) ^ 2) (μ.prod ν_rest) :=
        integrable_of_abs_le_const (C := 1)
          ((hindG_meas.comp (measurable_piSplitAt_symm_fst j)).mul
            ((hϕ_meas.comp measurable_fst).pow_const 2)) fun q ↦ by
              rw [abs_mul, abs_sq]
              have h1 := hindG_bound
                (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1)
              have h2 := hϕ_bound q.1
              have h2sq : (ϕ q.1) ^ 2 ≤ 1 := by
                have := abs_le.mp h2; nlinarith [this.1, this.2]
              exact (mul_le_mul h1 h2sq (sq_nonneg _) zero_le_one).trans_eq (mul_one 1)
      have hint_p2 : Integrable (fun q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ) ↦
          indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1))
          (μ.prod ν_rest) :=
        integrable_of_abs_le_const (C := 1) (hindG_meas.comp (measurable_piSplitAt_symm_fst j))
          fun q ↦ hindG_bound _
      have hsplit1 : (fun w : Fin n → Ω × Γ ↦ indG (fun r ↦ (w r).1) * (ϕ (w j)) ^ 2) =
          fun w ↦ (indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm
            (w j, fun r : {i : Fin n // i ≠ j} ↦ w r.1) r).1)) * ϕ (w j) ^ 2 := by
        ext w; congr 1; congr 1; funext r
        exact congrArg (fun f : Fin n → Ω × Γ ↦ (f r).1)
          ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm_apply_apply w).symm
      have hsplit2 : (fun w : Fin n → Ω × Γ ↦ indG (fun r ↦ (w r).1)) =
          fun w ↦ indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm
            (w j, fun r : {i : Fin n // i ≠ j} ↦ w r.1) r).1) := by
        ext w; congr 1; funext r
        exact congrArg (fun f : Fin n → Ω × Γ ↦ (f r).1)
          ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm_apply_apply w).symm
      rw [integral_piSplit_coord μ j (fun z w' ↦
            indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm (z, w') r).1) *
              ϕ z ^ 2) (fun w ↦ congrArg (fun f ↦ f w) hsplit1) hint_p1,
        integral_piSplit_coord μ j (fun z w' ↦
            indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm (z, w') r).1))
            (fun w ↦ congrArg (fun f ↦ f w) hsplit2) hint_p2,
        ← integral_const_mul]
      refine integral_mono hint_p1.integral_prod_right
        (hint_p2.integral_prod_right.const_mul _) fun w' ↦ ?_
      let g_w : Ω → ℝ := fun y ↦ indG (fun r ↦ if hr : r = j then y else (w' ⟨r, hr⟩).1)
      have hg_w_meas : Measurable g_w := hindG_meas.comp (measurable_pi_iff.mpr fun r ↦ by
        by_cases hr : r = j
        · subst hr; simp only [↓reduceDIte]; exact measurable_id
        · simp only [hr, ↓reduceDIte]; exact measurable_const)
      simp_rw [piSplitAt_symm_fst_apply]
      exact hsq hg_w_meas
        (fun y ↦ by
          dsimp [g_w, indG]
          by_cases hy : (fun r ↦ if hr : r = j then y else (w' ⟨r, hr⟩).1) ∈ G s <;>
            simp [hy])
        (fun y ↦ by
          dsimp [g_w, indG]
          by_cases hy : (fun r ↦ if hr : r = j then y else (w' ⟨r, hr⟩).1) ∈ G s <;>
            simp [hy])
    have hoff_term : ∀ j ∈ s, ∀ m ∈ s.erase j, ∫ ω in H s, ξ j ω * ξ m ω ∂P = 0 := by
      intro j _ m hm
      have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
      have hcomp_jm : (H s).indicator (fun ω ↦ ξ j ω * ξ m ω) =
          fun ω ↦ indG (Xfin ω) * ϕ (Z j.1 ω) * ϕ (Z m.1 ω) := by
        ext ω; by_cases hω : ω ∈ H s
        · have hG : Xfin ω ∈ G s := hω
          simp [indG, ξ, hω, hG]
        · have hG : Xfin ω ∉ G s := hω
          simp [indG, hω, hG]
      have hmap_jm : ∫ ω, indG (Xfin ω) * ϕ (Z j.1 ω) * ϕ (Z m.1 ω) ∂P =
          ∫ w : Fin n → Ω × Γ, indG (fun r ↦ (w r).1) * ϕ (w j) * ϕ (w m) ∂
            (Measure.pi fun _ : Fin n ↦ μ) := by
        rw [← hpi]
        exact (integral_map hZfin_meas.aemeasurable
          (((hindG_meas.comp (measurable_pi_iff.mpr fun r ↦
            measurable_fst.comp (measurable_pi_apply r))).mul
            (hϕ_meas.comp (measurable_pi_apply j))).mul
            (hϕ_meas.comp (measurable_pi_apply m))).aestronglyMeasurable).symm
      rw [← integral_indicator (hH_meas s), hcomp_jm, hmap_jm]
      let G_jm : (Ω × Γ) → ({r : Fin n // r ≠ j} → Ω × Γ) → ℝ := fun z w' ↦
        indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm (z, w') r).1) *
          ϕ z * ϕ (w' ⟨m, hmj⟩)
      have hint_p : Integrable
          (fun q : (Ω × Γ) × ({r : Fin n // r ≠ j} → Ω × Γ) ↦ G_jm q.1 q.2)
          (μ.prod (Measure.pi fun _ : {r : Fin n // r ≠ j} ↦ μ)) :=
        integrable_of_abs_le_const (C := 1)
          (((hindG_meas.comp (measurable_piSplitAt_symm_fst j)).mul
            (hϕ_meas.comp measurable_fst)).mul
            (hϕ_meas.comp
              ((measurable_pi_apply (⟨m, hmj⟩ : {r : Fin n // r ≠ j})).comp measurable_snd)))
          fun q ↦ by
            change |indG (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1) *
              ϕ q.1 * ϕ (q.2 ⟨m, hmj⟩)| ≤ 1
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (mul_le_mul
                (hindG_bound (fun r ↦ ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm q r).1))
                (hϕ_bound q.1) (abs_nonneg _) zero_le_one)
              (hϕ_bound (q.2 ⟨m, hmj⟩)) (abs_nonneg _) (by positivity)).trans_eq (by norm_num)
      have hsplit_jm : (fun w : Fin n → Ω × Γ ↦ indG (fun r ↦ (w r).1) * ϕ (w j) * ϕ (w m)) =
          fun w ↦ G_jm (w j) (fun r : {i : Fin n // i ≠ j} ↦ w r.1) := by
        ext w; dsimp [G_jm]; congr 1; congr 1; congr 1; funext r
        exact congrArg (fun f : Fin n → Ω × Γ ↦ (f r).1)
          ((Equiv.piSplitAt j (fun _ : Fin n ↦ Ω × Γ)).symm_apply_apply w).symm
      rw [integral_piSplit_coord μ j G_jm (fun w ↦ congrArg (fun f ↦ f w) hsplit_jm) hint_p]
      have hinner : ∀ w' : {r : Fin n // r ≠ j} → Ω × Γ,
          ∫ z : Ω × Γ, G_jm z w' ∂μ = 0 := fun w' ↦ by
        dsimp [G_jm]; simp_rw [piSplitAt_symm_fst_apply]
        let g_w : Ω → ℝ := fun y ↦
          indG (fun r ↦ if hr : r = j then y else (w' ⟨r, hr⟩).1) * ϕ (w' ⟨m, hmj⟩)
        have hg_w_meas : Measurable g_w := (hindG_meas.comp (measurable_pi_iff.mpr fun r ↦ by
          by_cases hr : r = j
          · subst hr; simp only [↓reduceDIte]; exact measurable_id
          · simp only [hr, ↓reduceDIte]; exact measurable_const)).mul measurable_const
        have hg_w_bound : ∀ y, |g_w y| ≤ 1 := fun y ↦ by
          dsimp [g_w, indG]; rw [abs_mul]
          by_cases hy : (fun r ↦ if hr : r = j then y else (w' ⟨r, hr⟩).1) ∈ G s
          · simpa [hy] using hϕ_bound (w' ⟨m, hmj⟩)
          · simp [hy]
        rw [show (fun z : Ω × Γ ↦
              indG (fun r ↦ if hr : r = j then z.1 else (w' ⟨r, hr⟩).1) *
                ϕ z * ϕ (w' ⟨m, hmj⟩)) = fun z ↦ g_w z.1 * ϕ z by
            ext z; dsimp [g_w]; ring]
        exact horth hg_w_meas hg_w_bound
      simp_rw [hinner, integral_zero]
    have hsq_expand : (fun ω ↦ (∑ j ∈ s, ξ j ω) ^ 2) =
        fun ω ↦ ∑ j ∈ s, ((ξ j ω) ^ 2 + ∑ m ∈ s.erase j, ξ j ω * ξ m ω) := by
      ext ω; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase s (fun m ↦ ξ j ω * ξ m ω) hj, sq]
    have hint_each : ∀ j ∈ s, IntegrableOn (fun ω ↦ (ξ j ω) ^ 2) (H s) P := fun j _ ↦
      (integrable_of_abs_le_const (C := 1) ((hξ_meas j).pow_const 2) fun ω ↦ by
        have hb := abs_le.mp (hξ_bound j ω)
        change |(ξ j ω) ^ 2| ≤ 1; rw [abs_sq]; nlinarith [hb.1, hb.2]).integrableOn
    have hint_off : ∀ j ∈ s, ∀ m ∈ s.erase j,
        IntegrableOn (fun ω ↦ ξ j ω * ξ m ω) (H s) P := fun j _ m _ ↦
      (integrable_of_abs_le_const (C := 1) ((hξ_meas j).mul (hξ_meas m)) fun ω ↦ by
        rw [Pi.mul_apply, abs_mul]; nlinarith [hξ_bound j ω, hξ_bound m ω,
          abs_nonneg (ξ j ω), abs_nonneg (ξ m ω)]).integrableOn
    have hint_sum_on : ∀ (t : Finset (Fin n)) (g : Fin n → E → ℝ),
        (∀ i ∈ t, IntegrableOn (g i) (H s) P) →
        IntegrableOn (fun ω ↦ ∑ i ∈ t, g i ω) (H s) P ∧
          ∫ ω in H s, ∑ i ∈ t, g i ω ∂P = ∑ i ∈ t, ∫ ω in H s, g i ω ∂P := by
      intro t g hg
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t' ha ih =>
        obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
        have hsum_fn : (fun ω ↦ ∑ i ∈ insert a t', g i ω) = fun ω ↦ g a ω + ∑ i ∈ t', g i ω :=
          funext fun ω ↦ Finset.sum_insert ha
        have ha_int := hg a (Finset.mem_insert_self a t')
        rw [hsum_fn]
        exact ⟨ha_int.add ih_int, by rw [integral_add ha_int ih_int, Finset.sum_insert ha, ih_eq]⟩
    have hvar_sum : ∫ ω in H s, (∑ j ∈ s, ξ j ω) ^ 2 ∂P ≤ ((k : ℝ) / 4) * P.real (H s) := by
      rw [hsq_expand, (hint_sum_on s (fun j ω ↦ (ξ j ω) ^ 2 + ∑ m ∈ s.erase j, ξ j ω * ξ m ω)
        fun j hj ↦ (hint_each j hj).add (hint_sum_on (s.erase j) _ (hint_off j hj)).1).2]
      calc ∑ j ∈ s, ∫ ω in H s, ((ξ j ω) ^ 2 + ∑ m ∈ s.erase j, ξ j ω * ξ m ω) ∂P
          = ∑ j ∈ s, (∫ ω in H s, (ξ j ω) ^ 2 ∂P +
              ∑ m ∈ s.erase j, ∫ ω in H s, ξ j ω * ξ m ω ∂P) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨hi_int, hi_eq⟩ := hint_sum_on (s.erase j) _ (hint_off j hj)
            rw [integral_add (hint_each j hj) hi_int, hi_eq]
        _ ≤ ∑ _j ∈ s, ((1 / 4 : ℝ) * P.real (H s)) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.sum_eq_zero (hoff_term j hj), add_zero]
            exact hdiag_term j hj
        _ = ((k : ℝ) / 4) * P.real (H s) := by
            rw [Finset.sum_const, hs_card, nsmul_eq_mul]; ring
    exact hmarkov.trans hvar_sum
  have hdisj_inter : (S_idx : Set (Finset (Fin n))).PairwiseDisjoint fun s ↦ H s ∩ A_err :=
    fun s₁ hs₁ s₂ hs₂ hne ↦ (hH_disj hs₁ hs₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hsum_inter : P.real (B ∩ A_err) = ∑ s ∈ S_idx, P.real (H s ∩ A_err) := by
    rw [hB_union, Set.iUnion₂_inter]
    exact measureReal_biUnion_finset hdisj_inter fun s _ ↦ (hH_meas s).inter hA_meas
  have hsum_H : P.real B = ∑ s ∈ S_idx, P.real (H s) := by
    rw [hB_union]; exact measureReal_biUnion_finset hH_disj fun s _ ↦ hH_meas s
  have htotal : ((k : ℝ) * (ε / 2)) ^ 2 * P.real (B ∩ A_err) ≤ (k : ℝ) / 4 := by
    calc ((k : ℝ) * (ε / 2)) ^ 2 * P.real (B ∩ A_err)
        = ∑ s ∈ S_idx, ((k : ℝ) * (ε / 2)) ^ 2 * P.real (H s ∩ A_err) := by
          rw [hsum_inter, Finset.mul_sum]
      _ ≤ ∑ s ∈ S_idx, ((k : ℝ) / 4) * P.real (H s) := Finset.sum_le_sum hstep_s
      _ = ((k : ℝ) / 4) * P.real B := by rw [← Finset.mul_sum, hsum_H]
      _ ≤ ((k : ℝ) / 4) * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
      _ = (k : ℝ) / 4 := mul_one _
  have hden_pos : 0 < 4 * (k : ℝ) * (ε / 2) ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hscale : 1 = ((k : ℝ) / 4) * (4 / (k : ℝ)) := by field_simp [hk_real_ne]
  have hmul_eq : P.real (B ∩ A_err) * (4 * (k : ℝ) * (ε / 2) ^ 2) =
      (((k : ℝ) * (ε / 2)) ^ 2 * P.real (B ∩ A_err)) * (4 / (k : ℝ)) := by
    field_simp [hk_real_ne]
  rw [hscale, hmul_eq]
  exact mul_le_mul_of_nonneg_right htotal (by positivity)

/-- For an i.i.d. sequence of labeled observations $(X_m, Y_m)$ with continuous class densities
$f_\beta$, positive local mixture density at $\bar{x}$, positive ball mass around $\bar{x}$,
and $k_n \to \infty$ with $k_n / n \to 0$, the $k_n$-nearest neighbor empirical class probability
$\hat{p}(\bar{x}, \alpha; k_n)$ converges in probability to $p(\bar{x}, \alpha)$
(Section 5, Lemma 5). -/
theorem empRelProbKNN_tendsto_in_probability {E Ω Γ : Type*} [MeasurableSpace E]
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [Fintype Γ] [DecidableEq Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ]
    (P : Measure E) [IsProbabilityMeasure P]
    (X : ℕ → E → Ω) (Y : ℕ → E → Γ)
    (hX_meas : ∀ m, Measurable (X m)) (hY_meas : ∀ m, Measurable (Y m))
    (hiid : ProbabilityTheory.iIndepFun (fun m ω ↦ (X m ω, Y m ω)) P)
    (hident : ∀ m, ProbabilityTheory.IdentDistrib
      (fun ω ↦ (X m ω, Y m ω)) (fun ω ↦ (X 0 ω, Y 0 ω)) P P)
    (prior : Γ → ℝ) (f : Γ → Ω → ℝ) (x : Ω) (α : Γ)
    (hprior_nonneg : ∀ β, 0 ≤ prior β)
    (hf_nonneg : ∀ β y, 0 ≤ f β y)
    (hf_cont : ∀ β, Continuous (f β))
    (hdenom_pos : 0 < ∑ β, prior β * f β x)
    (hball_pos : ∀ {δ : ℝ}, 0 < δ → 0 < P.real {ω | dist (X 0 ω) x < δ})
    (hcond : ∀ {A : Set Ω}, MeasurableSet A →
      ∫ ω in {ω | X 0 ω ∈ A}, (if Y 0 ω = α then (1 : ℝ) else 0) ∂P =
        ∫ ω in {ω | X 0 ω ∈ A}, weightedRelClassProb prior f (X 0 ω) α ∂P)
    (k : ℕ → ℕ)
    (hk_top : Tendsto k Filter.atTop Filter.atTop)
    (hk_ratio : Tendsto (fun n ↦ (k n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0))
    (hk_le : ∀ᶠ n in Filter.atTop, k n ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤
      |empRelProbKNN (prefixDataset X Y n ω) x (k n) α -
        weightedRelClassProb prior f x α|})
      Filter.atTop (nhds 0) := by
  classical
  have hcont := continuousAt_weightedRelClassProb prior f x α hf_cont hdenom_pos
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hcont (ε / 2) (half_pos hε)
  have hcont_δ : ∀ y : Ω, dist y x < δ →
      |weightedRelClassProb prior f y α - weightedRelClassProb prior f x α| ≤ ε / 2 := fun y hy ↦
    le_of_lt (by simpa [Real.dist_eq] using hδ_bound hy)
  let U : Set Ω := {y | dist y x < δ}
  have hU_open : IsOpen U :=
    isOpen_lt (Continuous.dist continuous_id continuous_const) continuous_const
  let q : ℝ := P.real {ω | X 0 ω ∈ U}
  have hq_pos : 0 < q := hball_pos hδ_pos
  let W : ℕ → E → ℝ := fun m ω ↦ if X m ω ∈ U then 1 else 0
  have hW_meas : ∀ m, Measurable (W m) := fun m ↦
    measurable_const.ite (hU_open.measurableSet.preimage (hX_meas m)) measurable_const
  have hW_ind_meas : Measurable fun z : Ω × Γ ↦ if z.1 ∈ U then (1 : ℝ) else 0 :=
    measurable_const.ite (hU_open.measurableSet.preimage measurable_fst) measurable_const
  have hW_int : Integrable (W 0) P :=
    integrable_of_abs_le_const (C := 1) (hW_meas 0) fun ω ↦ by dsimp [W]; split_ifs <;> norm_num
  have hW_exp : ∫ ω, W 0 ω ∂P = q := by
    have hind : W 0 = (X 0 ⁻¹' U).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : X 0 ω ∈ U <;> simp [W, hω]
    rw [hind, integral_indicator (hU_open.measurableSet.preimage (hX_meas 0)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]; rfl
  have hslln := ProbabilityTheory.strong_law_ae_real W hW_int
    (fun _ _ hm ↦ (hiid.indepFun hm).comp hW_ind_meas hW_ind_meas)
    (fun m ↦ (hident m).comp hW_ind_meas)
  rw [hW_exp] at hslln
  let B : ℕ → Set E := fun n ↦
    {ω | ∀ j ∈ knnSet (prefixDataset X Y n ω) x (k n), dist (X j.1 ω) x < δ}
  have hB_ae : ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop, ω ∈ B n := by
    have hev_ratio := hk_ratio.eventually (gt_mem_nhds (half_pos hq_pos))
    filter_upwards [hslln] with ω hω
    have hev_avg := hω.eventually (lt_mem_nhds (half_lt_self hq_pos))
    filter_upwards [hk_le, hev_ratio, hev_avg, Filter.eventually_gt_atTop 0] with
      n hkn hrat havg hn_pos
    have hlt_real : (k n : ℝ) < ∑ m ∈ Finset.range n, W m ω :=
      (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn_pos)).mp (hrat.trans havg)
    have hsum_card : ∑ m ∈ Finset.range n, W m ω =
        ((Finset.univ.filter fun j : Fin n ↦ X j.1 ω ∈ U).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [W]; split_ifs <;> simp
    rw [hsum_card, Nat.cast_lt] at hlt_real
    have hcard_lt : (knnSet (prefixDataset X Y n ω) x (k n)).card <
        (Finset.univ.filter fun j : Fin n ↦ X j.1 ω ∈ U).card := by
      rwa [knnSet_card_of_le (prefixDataset X Y n ω) x hkn]
    obtain ⟨m₀, hm₀_mem, hm₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    have hknn_prop := (isKNNSet_def (prefixDataset X Y n ω) x (k n)
      (knnSet (prefixDataset X Y n ω) x (k n))).mp (isKNNSet_knnSet (prefixDataset X Y n ω) x hkn)
    intro j hj
    exact lt_of_le_of_lt (by simpa only [prefixDataset_point] using hknn_prop.2 j hj m₀ hm₀_not)
      (Finset.mem_filter.mp hm₀_mem).2
  have hBc_tendsto : Tendsto (fun n ↦ P.real (B n)ᶜ) Filter.atTop (nhds 0) := by
    have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
      let knnFn : (Fin n → Ω) → Finset (Fin n) := fun v ↦
        knnSet (⟨v, fun _ ↦ ()⟩ : LabeledDataset Ω Unit n) x (k n)
      let Xfin : E → Fin n → Ω := fun ω j ↦ X j.1 ω
      have hXfin_meas : Measurable Xfin := measurable_pi_iff.mpr fun j ↦ hX_meas j.1
      have hknn_eq : ∀ ω, knnSet (prefixDataset X Y n ω) x (k n) = knnFn (Xfin ω) := fun ω ↦
        (knnSet_eq_point (prefixDataset X Y n ω) x (k n)).trans (by congr 1; ext j; simp [Xfin])
      have hrew : B n = ⋃ s : Finset (Fin n),
          (Xfin ⁻¹' {v | knnFn v = s} ∩ ⋂ j ∈ s, {ω | dist (X j.1 ω) x < δ}) := by
        ext ω
        simp only [B, Xfin, knnFn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_preimage, Set.mem_iInter, hknn_eq ω]
        exact ⟨fun h ↦ ⟨knnFn (Xfin ω), rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
      rw [hrew]
      refine MeasurableSet.iUnion fun s ↦
        ((measurableSet_knnSet_eq x (k n) s).preimage hXfin_meas).inter
          (Finset.measurableSet_biInter s fun j _ ↦ hU_open.measurableSet.preimage (hX_meas j.1))
    let F : ℕ → E → ℝ := fun n ↦ (B n)ᶜ.indicator (fun _ ↦ (1 : ℝ))
    have hlim : Tendsto (fun n ↦ ∫ ω, F n ω ∂P) Filter.atTop (nhds (∫ _ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((integrable_const (1 : ℝ)).indicator (hB_meas n).compl).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Filter.Eventually.of_forall fun ω ↦ by
          dsimp [F]; by_cases hω : ω ∈ (B n)ᶜ <;> simp [hω]) ?_
      filter_upwards [hB_ae] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn; dsimp [F]; simp [hn]
    have hF_int : ∀ n, ∫ ω, F n ω ∂P = P.real (B n)ᶜ := fun n ↦ by
      dsimp [F]
      rw [integral_indicator (hB_meas n).compl, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
    simp_rw [hF_int, integral_zero] at hlim; exact hlim
  let A_err : ℕ → Set E := fun n ↦ {ω | ε ≤
    |empRelProbKNN (prefixDataset X Y n ω) x (k n) α - weightedRelClassProb prior f x α|}
  have hvar_tendsto :
      Tendsto (fun n ↦ 1 / (4 * (k n : ℝ) * (ε / 2) ^ 2)) Filter.atTop (nhds 0) := by
    have heq : (fun n ↦ 4 * (k n : ℝ) * (ε / 2) ^ 2) =
        fun n ↦ (k n : ℝ) * (4 * (ε / 2) ^ 2) := funext fun n ↦ by ring
    refine tendsto_const_nhds.div_atTop ?_; rw [heq]
    exact (tendsto_natCast_atTop_atTop.comp hk_top).atTop_mul_const (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hBc_tendsto.add hvar_tendsto)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hk_le, hk_top.eventually_gt_atTop 0] with n hkn hk_pos
  have hsub : A_err n ⊆ (B n)ᶜ ∪ (B n ∩ A_err n) := fun ω hω ↦ by
    by_cases hB : ω ∈ B n <;> [exact Or.inr ⟨hB, hω⟩; exact Or.inl hB]
  calc P.real (A_err n) ≤ P.real ((B n)ᶜ ∪ (B n ∩ A_err n)) := measureReal_mono hsub
    _ ≤ P.real (B n)ᶜ + P.real (B n ∩ A_err n) := measureReal_union_le _ _
    _ ≤ P.real (B n)ᶜ + 1 / (4 * (k n : ℝ) * (ε / 2) ^ 2) := add_le_add_right
        (knnSet_variance_bound P X Y hX_meas hY_meas hiid hident prior f x α
          hprior_nonneg hf_nonneg hf_cont hcond hk_pos hkn hε hcont_δ) _

/-! ### Section 5, Lemma 6: Full-Sample $k$-Nearest Neighbor Limit ($k \to |D|$) -/

/-- When $k = |D| = n$, every $k$-nearest neighbor set covers the entire dataset and
$\widehat{\mathscr{C}_D}(n)$ equals the majority-class proportion
$\max_{\alpha \in \Gamma} |D_\alpha| / |D|$ (Section 5, Lemma 6). -/
theorem empClassificabilityKNN_eq_sup_proportion_at_card {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) :
    empClassificabilityKNN D n = Finset.univ.sup' Finset.univ_nonempty (classProportion D) := by
  classical
  have hknn_univ : ∀ i : Fin n, knnSet D (D.point i) n = Finset.univ := fun i ↦
    Finset.eq_univ_of_card _
      (by simpa [Fintype.card_fin] using knnSet_card_of_le D (D.point i) le_rfl)
  have hprob : ∀ (i : Fin n) (α : Γ), empRelProbKNN D (D.point i) n α = classProportion D α := by
    intro i α; rw [empRelProbKNN_eq_sum, hknn_univ i, classProportion_def, classCount_def]
    have hcard_eq : (Finset.univ.filter fun j ↦ D.label j = α).card =
        (classIndices D α).card := by congr 1; ext j; simp [mem_classIndices_iff]
    simp [hcard_eq]
  have hent : ∀ i : Fin n, empLocalEntropyKNN D (D.point i) n =
      1 - Finset.univ.sup' Finset.univ_nonempty (classProportion D) := fun i ↦ by
    have hfn : empRelProbKNN D (D.point i) n = classProportion D := funext (hprob i)
    have hinv : empInvariantDensityKNN D (D.point i) n =
        constInvariantDensity (empRelProbKNN D (D.point i) n) :=
      funext fun α ↦ empInvariantDensityKNN_def D (D.point i) n α
    rw [empLocalEntropyKNN_def, hinv, hfn]
    exact pointwiseLocalEntropy_constInvariantDensity_eq
      (classProportion_nonneg D) (sum_classProportion_eq_one hn D)
  rw [empClassificabilityKNN_def]
  simp_rw [hent, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]; ring

/-- As $k \to |D|$ within $\{1, \dots, |D|\}$, $\widehat{\mathscr{C}_D}(k)$ converges to the
majority-class proportion $\max_{\alpha \in \Gamma} |D_\alpha| / |D|$ (Section 5, Lemma 6). -/
theorem empClassificabilityKNN_tendsto_sup_proportion {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (hn : 0 < n) (D : LabeledDataset Ω Γ n) :
    Tendsto (empClassificabilityKNN D) (nhdsWithin n (Set.Icc 1 n))
      (nhds (Finset.univ.sup' Finset.univ_nonempty (classProportion D))) := by
  rw [← empClassificabilityKNN_eq_sup_proportion_at_card hn D]
  exact ((continuous_of_discreteTopology (f := empClassificabilityKNN D)).continuousAt).mono_left
    nhdsWithin_le_nhds

/-! ### Section 4 Errata Counterexample: Punctured Neighborhood $D \setminus \{\bar{x}\}$ -/

/-- Punctured $\theta$-neighborhood $\{ j \in \mathrm{Fin}\, n \mid \mathrm{dist}(x_j, \bar{x}) <
\theta \land x_j \ne \bar{x} \}$ corresponding to the literal formula $D \setminus \{\bar{x}\}$
in Section 4 (`Classificability.tex:396`). -/
noncomputable def puncturedThresholdBall {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) : Finset (Fin n) := by
  classical
  exact (thresholdBall D x θ).filter fun j ↦ D.point j ≠ x

lemma mem_puncturedThresholdBall_iff {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (j : Fin n) :
    j ∈ puncturedThresholdBall D x θ ↔ dist (D.point j) x < θ ∧ D.point j ≠ x := by
  classical
  simp [puncturedThresholdBall, mem_thresholdBall_iff]

/-- Empirical local class probability computed over the punctured threshold neighborhood. -/
noncomputable def puncturedEmpRelProb {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) : ℝ := by
  classical
  exact (((puncturedThresholdBall D x θ).filter fun j ↦ D.label j = α).card : ℝ) /
    ((puncturedThresholdBall D x θ).card : ℝ)

lemma puncturedEmpRelProb_def {Ω Γ : Type*} [PseudoMetricSpace Ω] {n : ℕ}
    (D : LabeledDataset Ω Γ n) (x : Ω) (θ : ℝ) (α : Γ) [DecidableEq Γ] :
    puncturedEmpRelProb D x θ α =
      (((puncturedThresholdBall D x θ).filter fun j ↦ D.label j = α).card : ℝ) /
        ((puncturedThresholdBall D x θ).card : ℝ) := by
  classical
  simp only [puncturedEmpRelProb]; congr 3; ext j; simp

/-- Simplified empirical classificability estimator
$1 - \frac{1}{|D|} \sum_{i=1}^n (1 - \max_{\alpha \in \Gamma} \hat{p}_{\mathrm{punct}}(x_i,
\alpha))$ evaluated with punctured threshold neighborhoods. -/
noncomputable def puncturedEmpClassificability {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (θ : ℝ) : ℝ :=
  1 - (∑ i : Fin n,
    (1 - Finset.univ.sup' Finset.univ_nonempty (puncturedEmpRelProb D (D.point i) θ))) / (n : ℝ)

lemma puncturedEmpClassificability_def {Ω Γ : Type*} [PseudoMetricSpace Ω]
    [Fintype Γ] [Nonempty Γ] {n : ℕ} (D : LabeledDataset Ω Γ n) (θ : ℝ) :
    puncturedEmpClassificability D θ =
      1 - (∑ i : Fin n,
        (1 - Finset.univ.sup' Finset.univ_nonempty (puncturedEmpRelProb D (D.point i) θ))) /
        (n : ℝ) := by
  simp only [puncturedEmpClassificability]

/-- Two-point counterexample dataset $D = \{(0, 0), (1, 1)\}$ in $\mathbb{R}$ with two distinct
classes in $\mathrm{Fin}\, 2$. -/
def errataCounterexampleDataset : LabeledDataset ℝ (Fin 2) 2 where
  point := ![0, 1]
  label := ![0, 1]

/-- For $0 < \theta \le 1$, the punctured neighborhood of each point in
`errataCounterexampleDataset` is empty, refuting the claim
$\mathcal{B}(\bar{x}, \epsilon) = \{\bar{x}\}$ in Lemma 3 (`Classificability.tex:501`). -/
theorem puncturedThresholdBall_errataCounterexample_eq_empty (i : Fin 2) {θ : ℝ}
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) :
    puncturedThresholdBall errataCounterexampleDataset
      (errataCounterexampleDataset.point i) θ = ∅ := by
  let _ := hθ_pos
  ext j
  simp only [mem_puncturedThresholdBall_iff, Finset.notMem_empty, iff_false, not_and_or]
  fin_cases i <;> fin_cases j
  · exact Or.inr (by simp [errataCounterexampleDataset])
  · left
    suffices h1 : ¬ dist (1 : ℝ) 0 < θ by simpa [errataCounterexampleDataset] using h1
    simp only [Real.dist_eq, sub_zero, abs_one, not_lt]; exact hθ_le
  · left
    suffices h1 : ¬ dist (0 : ℝ) 1 < θ by simpa [errataCounterexampleDataset] using h1
    simp only [Real.dist_eq, zero_sub, abs_neg, abs_one, not_lt]; exact hθ_le
  · exact Or.inr (by simp [errataCounterexampleDataset])

/-- For all $0 < \theta \le 1$, `puncturedEmpClassificability errataCounterexampleDataset θ = 0`. -/
theorem puncturedEmpClassificability_counterexample {θ : ℝ} (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1) :
    puncturedEmpClassificability errataCounterexampleDataset θ = 0 := by
  rw [puncturedEmpClassificability_def]
  have hprob : ∀ (i : Fin 2) (α : Fin 2),
      puncturedEmpRelProb errataCounterexampleDataset
        (errataCounterexampleDataset.point i) θ α = 0 := fun i α ↦ by
    rw [puncturedEmpRelProb_def,
      puncturedThresholdBall_errataCounterexample_eq_empty i hθ_pos hθ_le]
    simp
  have hsup : ∀ i : Fin 2, Finset.univ.sup' Finset.univ_nonempty
      (puncturedEmpRelProb errataCounterexampleDataset
        (errataCounterexampleDataset.point i) θ) = 0 := fun i ↦ by
    apply le_antisymm
    · exact Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ le_of_eq (hprob i α)
    · exact (hprob i 0) ▸ Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2))
  simp [hsup]

/-- As $\theta \to 0^+$, the punctured empirical classificability on `errataCounterexampleDataset`
converges to $0$ rather than $1$. -/
theorem puncturedEmpClassificability_tendsto_zero :
    Tendsto (puncturedEmpClassificability errataCounterexampleDataset)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      puncturedEmpClassificability errataCounterexampleDataset θ = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    exact puncturedEmpClassificability_counterexample hθ.1 hθ.2.le
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end

end Papers.arxiv_2502_08041
