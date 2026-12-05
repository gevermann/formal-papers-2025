module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.Defs
public import Papers.arxiv_2501_10025.ZeroLowerBoundClass

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Counterexample to the Unanchored Zero-Lower-Bound Extension

Constructs the two-regime estimator `fastStarEstimator` on the fixed star-shaped density class
`zeroLowerStarClass` from `ZeroLowerBoundClass` and proves that it achieves $O(1 / N)$ worst-case
squared-$L_2$ minimax risk at $\epsilon = 0$, whereas $\tau^{*2} \wedge d^2$ scales as
$(s \log 2) / N_s$ (`proposition_zero_lower_bound_counterexample`) under standard Lean axioms.

## Mathematical mechanism

In Proposition 13 of Shrotriya and Neykov (2023), $\mathcal{F}$ is convex, so any
$\alpha$-lower-bounded $f_\alpha \in \mathcal{F}$ serves as a star center yielding uniform
KL-to-$L_2$ upper bounds across $\mathcal{F}$. When $\mathcal{F} \subseteq \mathcal{F}_B^{[0,
\beta]}$ is merely star-shaped around $f_0$ vanishing on $(1/2, 1]$ while $f_\alpha = 1 \in
\mathcal{F}$ is not a star center, $2^s$ disjoint dyadic spikes on $(3/4, 1]$ create local $L_2$
packing entropy $s \log 2$ near $f_0$ (forcing $\tau^{*2} \gtrsim (s \log 2) / N$ along $N_s$),
while support disjointness makes the active spike identifiable from one hit in $(3/4, 1]$ and
yields worst-case squared-$L_2$ minimax risk $O(1 / N)$ across all $f \in \mathcal{F}$.

## Source correspondence and errata

Addresses Proposition `Extending results to zero lower bound` (`main.tex:605-607`), its remark
(`main.tex:611-613`), and Condition 1 (`Condition: L_2 and TV`, `main.tex:128-134`) of
`arXiv:2501.10025v1`. As shown by `proposition_zero_lower_bound_counterexample`, the claimed
minimax lower bound $\max\{\tau^{*2} \wedge d^2, \epsilon \wedge d^2\}$ fails when $f_\alpha$ is
merely an element of $\mathcal{F}$ rather than a star center of $\mathcal{F}$.
-/

public section

namespace Papers.arxiv_2501_10025

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 4. Fast Two-Regime Estimator and `O(1 / N)` Minimax Risk Upper Bound -/

private noncomputable def hitIndicator (A : Set ℝ) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  A.indicator (fun _ ↦ (1 : ℝ)) (x : ℝ)

private noncomputable def hitSum (A : Set ℝ) (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ i : Fin N, hitIndicator A (X i)

private lemma measurable_hitIndicator {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (hitIndicator A) :=
  (measurable_const.indicator hA).comp measurable_subtype_coe

private lemma measurable_hitSum {A : Set ℝ} (hA : MeasurableSet A) (N : ℕ) :
    Measurable (hitSum A N) :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_hitIndicator hA).comp (measurable_pi_apply i)

private lemma hitIndicator_bounds (A : Set ℝ) (x : Set.Icc (0 : ℝ) 1) :
    0 ≤ hitIndicator A x ∧ hitIndicator A x ≤ 1 ∧ hitIndicator A x ^ 2 = hitIndicator A x := by
  by_cases hx : (x : ℝ) ∈ A <;> simp [hitIndicator, hx]

private lemma hitSum_nonneg (A : Set ℝ) (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) :
    0 ≤ hitSum A N X := Finset.sum_nonneg fun i _ ↦ (hitIndicator_bounds A (X i)).1

private lemma hitSum_le_N (A : Set ℝ) (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) :
    hitSum A N X ≤ N :=
  (Finset.sum_le_sum fun i _ ↦ (hitIndicator_bounds A (X i)).2.1).trans_eq (by simp)

private lemma integrable_hitIndicator_eval {A : Set ℝ} (hA : MeasurableSet A) {N : ℕ}
    {P : Measure (Fin N → Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure P] (i : Fin N) :
    Integrable (fun X : Fin N → Set.Icc (0 : ℝ) 1 ↦ hitIndicator A (X i)) P :=
  integrable_of_bounded ((measurable_hitIndicator hA).comp (measurable_pi_apply i)) 1 fun X ↦ by
    rw [abs_of_nonneg (hitIndicator_bounds A (X i)).1]; exact (hitIndicator_bounds A (X i)).2.1

private lemma integrable_hitSum {A : Set ℝ} (hA : MeasurableSet A) {N : ℕ}
    {P : Measure (Fin N → Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure P] :
    Integrable (hitSum A N) P :=
  integrable_of_bounded (measurable_hitSum hA N) N fun X ↦ by
    rw [abs_of_nonneg (hitSum_nonneg A N X)]; exact hitSum_le_N A N X

private lemma integrable_hitSum_sub_sq {A : Set ℝ} (hA : MeasurableSet A) {N : ℕ} (m : ℝ)
    {P : Measure (Fin N → Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure P] :
    Integrable (fun X ↦ (hitSum A N X - m) ^ 2) P :=
  integrable_of_bounded (((measurable_hitSum hA N).sub measurable_const).pow_const 2)
    (((N : ℝ) + |m|) ^ 2) fun X ↦ by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) 2
      rw [abs_of_nonneg (hitSum_nonneg A N X)]; exact hitSum_le_N A N X

private lemma hitSum_eq_zero_or_one_le (A : Set ℝ) (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) :
    hitSum A N X = 0 ∨ 1 ≤ hitSum A N X := by
  by_cases h0 : hitSum A N X = 0
  · exact Or.inl h0
  · refine Or.inr ?_
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin N)), hitIndicator A (X i) ≠ 0 := by
      by_contra! hall; exact h0 (Finset.sum_eq_zero hall)
    obtain ⟨i, hi, hne⟩ := hex
    have hmem : (X i : ℝ) ∈ A := by
      by_contra hnot; exact hne (by dsimp [hitIndicator]; exact Set.indicator_of_notMem hnot _)
    exact (Set.indicator_of_mem hmem (fun _ ↦ (1 : ℝ))) ▸
      Finset.single_le_sum (fun j _ ↦ (hitIndicator_bounds A (X j)).1) hi

private lemma integral_hitIndicator_densityMeasure {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ}
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) :
    (∫ x, hitIndicator A x ∂densityMeasure unitIntervalProbMeasure f) =
      (volume A).toReal * c := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hf.1.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : Set.Icc (0 : ℝ) 1 ↦ (ENNReal.ofReal (f x)).toReal • hitIndicator A x) =
      fun x : Set.Icc (0 : ℝ) 1 ↦ A.indicator (fun _ ↦ c) (x : ℝ) := by
    ext x; rw [ENNReal.toReal_ofReal (hf.2.1 x).1, smul_eq_mul]
    by_cases hx : (x : ℝ) ∈ A <;> simp [hitIndicator, hx, hfc]
  rw [heq, integral_indicator_unitInterval hA hsub c]

private lemma integral_hitIndicator_eval {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ}
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) {N : ℕ} (i : Fin N) :
    (∫ X, hitIndicator A (X i) ∂iidDensityProduct unitIntervalProbMeasure f N) =
      (volume A).toReal * c := by
  have : IsProbabilityMeasure (densityMeasure unitIntervalProbMeasure f) :=
    isProbabilityMeasure_densityMeasure le_rfl hf
  have hmp : MeasurePreserving (Function.eval i)
      (iidDensityProduct unitIntervalProbMeasure f N) (densityMeasure unitIntervalProbMeasure f) :=
    measurePreserving_eval (fun _ : Fin N ↦ densityMeasure unitIntervalProbMeasure f) i
  have hmap := integral_map (μ := iidDensityProduct unitIntervalProbMeasure f N)
    (φ := Function.eval i) (f := hitIndicator A)
    (measurable_pi_apply i).aemeasurable (measurable_hitIndicator hA).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  simpa [Function.eval] using hmap.symm.trans (integral_hitIndicator_densityMeasure hA hsub hf hfc)

private lemma integral_hitSum_eq {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ}
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) (N : ℕ) :
    (∫ X, hitSum A N X ∂iidDensityProduct unitIntervalProbMeasure f N) =
      (N : ℝ) * ((volume A).toReal * c) := by
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_iidDensityProduct le_rfl hf N
  dsimp [hitSum]
  have hsum := integral_finset_sum_real (P := P) Finset.univ
    (fun i (X : Fin N → Set.Icc (0 : ℝ) 1) ↦ hitIndicator A (X i))
    fun i _ ↦ integrable_hitIndicator_eval (P := P) hA i
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      (∫ X, hitIndicator A (X i) ∂P) = (volume A).toReal * c :=
    fun i _ ↦ integral_hitIndicator_eval hA hsub hf hfc i
  exact hsum.trans (by rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul])

private lemma hitSum_ae_zero_of_eq_zero {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2)
    (hf0 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = 0) (N : ℕ) :
    ∀ᵐ X ∂iidDensityProduct unitIntervalProbMeasure f N, hitSum A N X = 0 := by
  have : IsProbabilityMeasure (iidDensityProduct unitIntervalProbMeasure f N) :=
    isProbabilityMeasure_iidDensityProduct le_rfl hf N
  have hint := integral_hitSum_eq hA hsub hf hf0 N; simp only [mul_zero] at hint
  exact (integral_eq_zero_iff_of_nonneg (hitSum_nonneg A N) (integrable_hitSum hA)).mp hint

private lemma prob_hitSum_eq_zero {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ}
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) (N : ℕ) :
    (iidDensityProduct unitIntervalProbMeasure f N).real {X | hitSum A N X = 0} =
      (1 - (volume A).toReal * c) ^ N := by
  let Q := densityMeasure unitIntervalProbMeasure f
  have : IsProbabilityMeasure Q := isProbabilityMeasure_densityMeasure le_rfl hf
  let E : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) ∉ A}
  have hE : MeasurableSet E := (measurable_subtype_coe hA).compl
  have hset : {X : Fin N → Set.Icc (0 : ℝ) 1 | hitSum A N X = 0} =
      Set.pi Set.univ fun _ : Fin N ↦ E := by
    ext X; change hitSum A N X = 0 ↔ ∀ i ∈ Set.univ, X i ∈ E
    rw [show hitSum A N X = 0 ↔ ∀ i ∈ (Finset.univ : Finset (Fin N)),
      hitIndicator A (X i) = 0 from
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ (hitIndicator_bounds A (X i)).1]
    refine ⟨fun h i _ hx ↦ ?_, fun h i _ ↦ Set.indicator_of_notMem (h i trivial) _⟩
    have hi := h i (Finset.mem_univ i)
    dsimp [hitIndicator] at hi; rw [Set.indicator_of_mem hx] at hi; norm_num at hi
  have hQE : Q.real E = 1 - (volume A).toReal * c := by
    have h1 : (∫ x, (hitIndicator A x + E.indicator (fun _ ↦ (1 : ℝ)) x) ∂Q) = 1 := by
      have hsum : (fun x : Set.Icc (0 : ℝ) 1 ↦
          hitIndicator A x + E.indicator (fun _ ↦ (1 : ℝ)) x) = fun _ ↦ (1 : ℝ) := by
        ext x; dsimp [hitIndicator, E]; by_cases hx : (x : ℝ) ∈ A <;> simp [hx]
      rw [hsum]; simp [probReal_univ]
    have hint1 : Integrable (hitIndicator A) Q :=
      integrable_of_bounded (measurable_hitIndicator hA) 1 fun x ↦ by
        rw [abs_of_nonneg (hitIndicator_bounds A x).1]; exact (hitIndicator_bounds A x).2.1
    rw [integral_add hint1 ((integrable_const (1 : ℝ)).indicator hE),
      integral_hitIndicator_densityMeasure hA hsub hf hfc,
      integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] at h1
    linarith
  rw [hset, iidDensityProduct_def, Measure.real_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← Measure.real_def, hQE]

private lemma integral_hitSum_centered_sq {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ}
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) (N : ℕ) :
    (∫ X, (hitSum A N X - (N : ℝ) * ((volume A).toReal * c)) ^ 2
      ∂iidDensityProduct unitIntervalProbMeasure f N) =
      (N : ℝ) * ((volume A).toReal * c) * (1 - (volume A).toReal * c) := by
  set p := (volume A).toReal * c
  have : IsProbabilityMeasure (densityMeasure unitIntervalProbMeasure f) :=
    isProbabilityMeasure_densityMeasure le_rfl hf
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct le_rfl hf N
  let Z : Fin N → (Fin N → Set.Icc (0 : ℝ) 1) → ℝ := fun i X ↦ hitIndicator A (X i) - p
  have hZ_meas : ∀ i, Measurable (Z i) := fun i ↦
    ((measurable_hitIndicator hA).comp (measurable_pi_apply i)).sub measurable_const
  have hZ_indep : iIndepFun Z P :=
    iIndepFun_pi (μ := fun _ : Fin N ↦ densityMeasure unitIntervalProbMeasure f)
      (X := fun _ b ↦ hitIndicator A b - p)
      fun _ ↦ ((measurable_hitIndicator hA).sub measurable_const).aemeasurable
  have hZ_bdd : ∀ i X, |Z i X| ≤ 1 + |p| := fun i X ↦
    (abs_sub _ _).trans (add_le_add (by
      rw [abs_of_nonneg (hitIndicator_bounds A (X i)).1]
      exact (hitIndicator_bounds A (X i)).2.1) le_rfl)
  have hZ_prod_int : ∀ i j, Integrable (fun X ↦ Z i X * Z j X) P := fun i j ↦
    integrable_of_bounded ((hZ_meas i).mul (hZ_meas j)) ((1 + |p|) ^ 2) fun X ↦ by
      rw [abs_mul, sq]; exact mul_le_mul (hZ_bdd i X) (hZ_bdd j X) (abs_nonneg _) (by positivity)
  have hZ_mean : ∀ i, (∫ X, Z i X ∂P) = 0 := fun i ↦ by
    change (∫ X, (hitIndicator A (X i) - p) ∂P) = 0
    rw [integral_sub (integrable_hitIndicator_eval (P := P) hA i) (integrable_const p),
      integral_hitIndicator_eval hA hsub hf hfc i, integral_const, probReal_univ, one_smul]
    dsimp [p]; ring
  have hZ_sq : ∀ i, (∫ X, Z i X * Z i X ∂P) = p * (1 - p) := fun i ↦ by
    have hpt : (fun X ↦ Z i X * Z i X) =
        fun X ↦ (1 - 2 * p) * hitIndicator A (X i) + p ^ 2 := by
      ext X; dsimp [Z]; nlinarith [(hitIndicator_bounds A (X i)).2.2]
    rw [hpt, integral_add ((integrable_hitIndicator_eval (P := P) hA i).const_mul _)
      (integrable_const _), integral_const_mul, integral_hitIndicator_eval hA hsub hf hfc i]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp [p]; ring
  have hexpand : (fun X ↦ (hitSum A N X - (N : ℝ) * p) ^ 2) =
      fun X ↦ ∑ i : Fin N, ∑ j : Fin N, Z i X * Z j X := by
    ext X
    have hsub_eq : hitSum A N X - (N : ℝ) * p = ∑ i : Fin N, Z i X := by
      dsimp [hitSum, Z]; rw [Finset.sum_sub_distrib]; simp
    rw [hsub_eq, sq, Finset.sum_mul_sum]
  change (∫ X, (hitSum A N X - (N : ℝ) * p) ^ 2 ∂P) = (N : ℝ) * p * (1 - p)
  rw [hexpand, integral_finset_sum_real Finset.univ (fun i X ↦ ∑ j : Fin N, Z i X * Z j X)
    fun i _ ↦ integrable_finset_sum_real Finset.univ (fun j X ↦ Z i X * Z j X)
      fun j _ ↦ hZ_prod_int i j]
  have hinner : ∀ i : Fin N, (∫ X, (∑ j : Fin N, Z i X * Z j X) ∂P) = p * (1 - p) := fun i ↦ by
    rw [integral_finset_sum_real Finset.univ (fun j X ↦ Z i X * Z j X) fun j _ ↦ hZ_prod_int i j,
      Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    · exact hZ_sq i
    · rw [(hZ_indep.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable, hZ_mean i, zero_mul]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integral_hitSum_sq_le {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Set.Icc (0 : ℝ) 1) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ ambientDensityClass unitIntervalProbMeasure 0 2) {c : ℝ} (hc0 : 0 ≤ c)
    (hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ A → f x = c) (N : ℕ) :
    (∫ X, hitSum A N X ^ 2 ∂iidDensityProduct unitIntervalProbMeasure f N) ≤
      (N : ℝ) * ((volume A).toReal * c) + ((N : ℝ) * ((volume A).toReal * c)) ^ 2 := by
  set p := (volume A).toReal * c
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct le_rfl hf N
  have hp0 : 0 ≤ p := mul_nonneg ENNReal.toReal_nonneg hc0
  have h1 : Integrable (fun X ↦ (hitSum A N X - (N : ℝ) * p) ^ 2) P :=
    integrable_hitSum_sub_sq hA ((N : ℝ) * p)
  have h2 : Integrable (fun X ↦ (2 * ((N : ℝ) * p)) * hitSum A N X - ((N : ℝ) * p) ^ 2) P :=
    ((integrable_hitSum hA).const_mul _).sub (integrable_const _)
  have hle := integral_le_add_of_le (f := fun X ↦ hitSum A N X ^ 2)
    (by simpa using integrable_hitSum_sub_sq (P := P) hA 0) h1 h2 fun X ↦ by linarith
  rw [integral_hitSum_centered_sq hA hsub hf hfc N,
    integral_sub ((integrable_hitSum hA).const_mul _) (integrable_const _), integral_const_mul,
    integral_hitSum_eq hA hsub hf hfc N, integral_const, probReal_univ, one_smul] at hle
  change (∫ X, hitSum A N X ^ 2 ∂P) ≤ (N : ℝ) * p + ((N : ℝ) * p) ^ 2
  nlinarith [sq_nonneg p]

private noncomputable def midInterval : Set ℝ := Set.Ioc (1 / 2 : ℝ) (3 / 4)

private lemma volume_toReal_midInterval : (volume midInterval).toReal = 1 / 4 := by
  rw [midInterval, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]; norm_num

private abbrev SpikeIdx (N : ℕ) : Type := Σ r : Fin (Nat.log 4 N), Fin (2 ^ (r.1 + 1))

private noncomputable def zeroCenterL2 : L2Member unitIntervalProbMeasure :=
  toL2Member unitIntervalProbMeasure zeroCenterDensity
    (memLp_two_of_mem_ambientDensityClass le_rfl zeroCenterDensity_mem_ambient)

private noncomputable def constOneL2 : L2Member unitIntervalProbMeasure :=
  toL2Member unitIntervalProbMeasure constOneDensity
    (memLp_two_of_mem_ambientDensityClass le_rfl constOneDensity_mem_ambient)

private noncomputable def spikeIdxL2 {N : ℕ} (p : SpikeIdx N) :
    L2Member unitIntervalProbMeasure :=
  toL2Member unitIntervalProbMeasure (spikeDensity (p.1.1 + 1) p.2)
    (memLp_two_of_mem_ambientDensityClass le_rfl
      (spikeDensity_mem_ambient (Nat.succ_pos _) p.2))

private noncomputable def spikeActive (N : ℕ) (p : SpikeIdx N)
    (X : Fin N → Set.Icc (0 : ℝ) 1) : ℝ :=
  if 1 ≤ hitSum (spikeInterval (p.1.1 + 1) p.2) N X then 1 else 0

private noncomputable def spikeThetaHat (N : ℕ) (p : SpikeIdx N)
    (X : Fin N → Set.Icc (0 : ℝ) 1) : ℝ :=
  min (hitSum (spikeInterval (p.1.1 + 1) p.2) N X / (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) 1

private noncomputable def activeTotal (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) : ℝ :=
  ∑ p : SpikeIdx N, spikeActive N p X

/-- Two-regime density estimator on `zeroLowerStarClass` achieving `O(1 / N)` worst-case squared
`L_2` risk by testing empirical hits in `(1/2, 3/4]` before reading off at most one active dyadic
spike in `(3/4, 1]`. -/
noncomputable def fastStarEstimator (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) :
    L2Member unitIntervalProbMeasure :=
  if 1 ≤ hitSum midInterval N X then
    let uHat := min (4 * hitSum midInterval N X / (N : ℝ)) 1
    (1 - uHat) • zeroCenterL2 + uHat • constOneL2
  else if activeTotal N X = 1 then
    zeroCenterL2 + ∑ p : SpikeIdx N,
      (spikeActive N p X * spikeThetaHat N p X) • (spikeIdxL2 p - zeroCenterL2)
  else
    zeroCenterL2

theorem measurable_fastStarEstimator (N : ℕ) : Measurable (fastStarEstimator N) := by
  have hmid : Measurable (hitSum midInterval N) := measurable_hitSum measurableSet_Ioc N
  have hsp : ∀ p : SpikeIdx N, Measurable (hitSum (spikeInterval (p.1.1 + 1) p.2) N) :=
    fun _ ↦ measurable_hitSum (measurableSet_spikeInterval _ _) N
  have hact : ∀ p, Measurable (spikeActive N p) := fun p ↦
    Measurable.ite (measurableSet_le measurable_const (hsp p)) measurable_const measurable_const
  have htheta : ∀ p, Measurable (spikeThetaHat N p) := fun p ↦
    ((hsp p).div_const _).min (measurable_const (a := (1 : ℝ)))
  have htot : Measurable (activeTotal N) := Finset.measurable_sum _ fun p _ ↦ hact p
  have hbr1_cont : Continuous (fun u : ℝ ↦ (1 - u) • zeroCenterL2 + u • constOneL2) := by fun_prop
  have hbr1 := hbr1_cont.measurable.comp
    (((hmid.const_mul 4).div_const (N : ℝ)).min (measurable_const (a := (1 : ℝ))))
  have hsum_cont : ∀ s : Finset (SpikeIdx N), Continuous (fun w : SpikeIdx N → ℝ ↦
      ∑ p ∈ s, w p • (spikeIdxL2 p - zeroCenterL2)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]; exact ((continuous_apply a).smul continuous_const).add ih
  have hbr2_cont : Continuous (fun w : SpikeIdx N → ℝ ↦
      zeroCenterL2 + ∑ p : SpikeIdx N, w p • (spikeIdxL2 p - zeroCenterL2)) :=
    continuous_const.add (hsum_cont Finset.univ)
  have hbr2 := hbr2_cont.measurable.comp
    (measurable_pi_iff.mpr fun p ↦ (hact p).mul (htheta p))
  exact Measurable.ite (measurableSet_le measurable_const hmid) hbr1
    (Measurable.ite (measurableSet_eq_fun htot measurable_const) hbr2 measurable_const)

private lemma exists_unique_active_of_activeTotal_eq_one {N : ℕ}
    {X : Fin N → Set.Icc (0 : ℝ) 1} (htot : activeTotal N X = 1) :
    ∃ p₀ : SpikeIdx N, (∑ p : SpikeIdx N,
      (spikeActive N p X * spikeThetaHat N p X) • (spikeIdxL2 p - zeroCenterL2)) =
      spikeThetaHat N p₀ X • (spikeIdxL2 p₀ - zeroCenterL2) := by
  have hex : ∃ p₀ ∈ (Finset.univ : Finset (SpikeIdx N)), spikeActive N p₀ X ≠ 0 := by
    by_contra! hall; linarith [show activeTotal N X = 0 from Finset.sum_eq_zero hall]
  obtain ⟨p₀, -, hp₀_ne⟩ := hex
  have hp₀_eq : spikeActive N p₀ X = 1 := by
    dsimp [spikeActive] at hp₀_ne ⊢; split_ifs at hp₀_ne ⊢ <;> [rfl; exact (hp₀_ne rfl).elim]
  have hp₀0 : ∀ p : SpikeIdx N, p ≠ p₀ → spikeActive N p X = 0 := fun p hp ↦ by
    have hpair : spikeActive N p₀ X + spikeActive N p X ≤ activeTotal N X := by
      rw [activeTotal, ← Finset.sum_pair (f := fun q ↦ spikeActive N q X) hp.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun q _ ↦ Finset.mem_univ q) fun q _ _ ↦ by
        dsimp [spikeActive]; split_ifs <;> norm_num
    have hnonneg : 0 ≤ spikeActive N p X := by dsimp [spikeActive]; split_ifs <;> norm_num
    linarith
  exact ⟨p₀, by rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ by rw [hp₀0 p hp, zero_mul, zero_smul])
    (fun h ↦ (h (Finset.mem_univ p₀)).elim), hp₀_eq, one_mul]⟩

theorem fastStarEstimator_toFun_mem (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1) :
    (fastStarEstimator N X).toFun ∈ zeroLowerStarClass := by
  dsimp [fastStarEstimator]; split_ifs with hmid htot
  · let uHat := min (4 * hitSum midInterval N X / (N : ℝ)) 1
    exact mem_zeroLowerStarClass_iff.mpr (Or.inl ⟨uHat,
      ⟨le_min (div_nonneg (mul_nonneg (by norm_num) (hitSum_nonneg _ N X)) (Nat.cast_nonneg N))
        zero_le_one, min_le_right _ _⟩, by ext x; rfl⟩)
  · obtain ⟨p₀, hsum⟩ := exists_unique_active_of_activeTotal_eq_one htot
    rw [hsum]
    have hθ0 : 0 ≤ spikeThetaHat N p₀ X := le_min (div_nonneg (hitSum_nonneg _ N X)
      (mul_nonneg (by positivity) (spikeWidth_pos _).le)) zero_le_one
    refine mem_zeroLowerStarClass_iff.mpr (Or.inr ⟨p₀.1.1 + 1, Nat.succ_pos _, p₀.2,
      spikeThetaHat N p₀ X, ⟨hθ0, min_le_right _ _⟩, ?_⟩)
    ext x; simp only [l2Member_toFun_add, l2Member_toFun_smul, l2Member_toFun_sub, zeroCenterL2,
      spikeIdxL2, toL2Member_toFun, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  · exact zeroCenterDensity_mem_zeroLowerStarClass

private lemma dist_fastStarEstimator_sq_le_four (N : ℕ) (X : Fin N → Set.Icc (0 : ℝ) 1)
    {f : Set.Icc (0 : ℝ) 1 → ℝ} (hf : f ∈ zeroLowerStarClass) :
    dist (fastStarEstimator N X)
      (toL2Member unitIntervalProbMeasure f
        (memLp_two_of_mem_ambientDensityClass le_rfl (zeroLowerStarClass_subset hf))) ^ 2 ≤ 4 := by
  rw [dist_l2Member_eq, toL2Member_toFun]
  have hle := l2Norm_sub_le_of_mem_ambientDensityClass
    (zeroLowerStarClass_subset (fastStarEstimator_toFun_mem N X)) (zeroLowerStarClass_subset hf)
  exact (pow_le_pow_left₀ (l2Norm_nonneg _ _) hle 2).trans_eq (by norm_num)

private lemma integrable_dist_sq_fastStarEstimator (N : ℕ) {f : Set.Icc (0 : ℝ) 1 → ℝ}
    (hf : f ∈ zeroLowerStarClass) {P : Measure (Fin N → Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure P] :
    Integrable (fun X ↦ dist (fastStarEstimator N X)
      (toL2Member unitIntervalProbMeasure f
        (memLp_two_of_mem_ambientDensityClass le_rfl (zeroLowerStarClass_subset hf))) ^ 2) P :=
  integrable_of_bounded
    ((((continuous_id.dist continuous_const).pow 2).measurable).comp
      (measurable_fastStarEstimator N)) 4
    fun X ↦ by rw [abs_of_nonneg (sq_nonneg _)]; exact dist_fastStarEstimator_sq_le_four N X hf

private lemma dist_fastStarEstimator_zeroCenter_sq_le_of_mid_zero {N : ℕ}
    {X : Fin N → Set.Icc (0 : ℝ) 1} (hmid : ¬ (1 ≤ hitSum midInterval N X)) :
    dist (fastStarEstimator N X) zeroCenterL2 ^ 2 ≤ ∑ p : SpikeIdx N,
      (hitSum (spikeInterval (p.1.1 + 1) p.2) N X / (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
        ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1)) := by
  dsimp [fastStarEstimator]; rw [ite_eq_right_iff.mpr fun h ↦ (hmid h).elim]
  have hterm0 : ∀ p : SpikeIdx N, 0 ≤
      (hitSum (spikeInterval (p.1.1 + 1) p.2) N X / (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
        ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1)) := fun p ↦
    mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (spikeWidth_pos _).le)
  by_cases htot : activeTotal N X = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h htot).elim]
    obtain ⟨p₀, hsum⟩ := exists_unique_active_of_activeTotal_eq_one htot
    rw [hsum, dist_l2Member_eq]
    have hsub : (zeroCenterL2 + spikeThetaHat N p₀ X • (spikeIdxL2 p₀ - zeroCenterL2)).toFun -
        zeroCenterL2.toFun =
        spikeThetaHat N p₀ X • (spikeDensity (p₀.1.1 + 1) p₀.2 - zeroCenterDensity) := by
      ext x; simp only [l2Member_toFun_add, l2Member_toFun_smul, l2Member_toFun_sub, zeroCenterL2,
        spikeIdxL2, toL2Member_toFun, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]; ring
    have hθ0 : 0 ≤ spikeThetaHat N p₀ X := le_min (div_nonneg (hitSum_nonneg _ N X)
      (mul_nonneg (by positivity) (spikeWidth_pos _).le)) zero_le_one
    rw [hsub, l2Norm_smul, abs_of_nonneg hθ0, mul_pow]
    exact (mul_le_mul (pow_le_pow_left₀ hθ0 (min_le_left _ _) 2)
      (l2Norm_spikeDensity_sub_zeroCenter_sq_le (Nat.succ_pos _) p₀.2)
      (sq_nonneg _) (sq_nonneg _)).trans
      (Finset.single_le_sum (fun p _ ↦ hterm0 p) (Finset.mem_univ p₀))
  · rw [ite_eq_right_iff.mpr fun h ↦ (htot h).elim, dist_self, zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun p _ ↦ hterm0 p

private lemma sq_min_one_sub_le {r θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (min r 1 - θ) ^ 2 ≤ (r - θ) ^ 2 := by
  rcases le_total r 1 with hr | hr <;> [rw [min_eq_left hr]; (rw [min_eq_right hr]; nlinarith)]

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log x = 2 * Real.log (Real.sqrt x) := by
    conv_lhs => rw [(Real.sq_sqrt hx.le).symm]
    rw [Real.log_pow]; ring
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma sum_range_two_pow_le : ∀ M : ℕ,
    (∑ r ∈ Finset.range M, (2 : ℝ) ^ (r + 1)) ≤ 2 * (2 : ℝ) ^ M
  | 0 => by simp
  | M + 1 => by rw [Finset.sum_range_succ, pow_succ (2 : ℝ) M]; linarith [sum_range_two_pow_le M]

private lemma sum_range_half_pow_eq : ∀ M : ℕ,
    (∑ r ∈ Finset.range M, (1 / 2 : ℝ) ^ (r + 3)) + (1 / 2 : ℝ) ^ (M + 2) = 1 / 4
  | 0 => by simp; norm_num
  | M + 1 => by
    rw [Finset.sum_range_succ, show M + 1 + 2 = M + 3 by omega]
    have hsplit : (1 / 2 : ℝ) ^ (M + 2) = 2 * (1 / 2 : ℝ) ^ (M + 3) := by
      rw [show M + 3 = (M + 2) + 1 by omega, pow_succ]; ring
    linarith [sum_range_half_pow_eq M]

private lemma spike_comb_apply_gt_half {s : ℕ} {k : Fin (2 ^ s)} {θ : ℝ}
    {x : Set.Icc (0 : ℝ) 1} (hx : 1 / 2 < (x : ℝ)) :
    (1 - θ) * zeroCenterDensity x + θ * spikeDensity s k x =
      if (x : ℝ) ∈ spikeInterval s k then 2 * θ else 0 := by
  have hx_not : ¬ ((x : ℝ) ≤ 1 / 2) := not_le.mpr hx
  simp only [zeroCenterDensity_apply, spikeDensity_apply, hx_not, ↓reduceIte, mul_zero, zero_add]
  split_ifs <;> ring

private lemma diffuse_comb_apply_gt_half {u : ℝ} {x : Set.Icc (0 : ℝ) 1}
    (hx : 1 / 2 < (x : ℝ)) :
    (1 - u) * zeroCenterDensity x + u * constOneDensity x = u := by
  have hx_not : ¬ ((x : ℝ) ≤ 1 / 2) := not_le.mpr hx
  simp only [zeroCenterDensity_apply, constOneDensity_apply, hx_not, ↓reduceIte]
  ring

private lemma fastStarEstimator_risk_spike {N : ℕ} (hN : 2 ≤ N) {s : ℕ} (hs : 1 ≤ s)
    (k : Fin (2 ^ s)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    let f := (1 - θ) • zeroCenterDensity + θ • spikeDensity s k
    (∫ X, dist (fastStarEstimator N X)
      (toL2Member unitIntervalProbMeasure f
        (memLp_two_of_mem_ambientDensityClass le_rfl
          (zeroLowerStarClass_subset
            (mem_zeroLowerStarClass_iff.mpr (Or.inr ⟨s, hs, k, θ, hθ, rfl⟩))))) ^ 2
      ∂iidDensityProduct unitIntervalProbMeasure f N) ≤ 204 / (N : ℝ) := by
  intro f
  have hf_mem : f ∈ zeroLowerStarClass :=
    mem_zeroLowerStarClass_iff.mpr (Or.inr ⟨s, hs, k, θ, hθ, rfl⟩)
  have hf_amb := zeroLowerStarClass_subset hf_mem
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct le_rfl hf_amb N
  let fL2 := toL2Member unitIntervalProbMeasure f
    (memLp_two_of_mem_ambientDensityClass le_rfl hf_amb)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hmid0 : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ midInterval → f x = 0 := fun x hx ↦ by
    rw [midInterval, Set.mem_Ioc] at hx
    have hx_sp : (x : ℝ) ∉ spikeInterval s k := fun h ↦ by
      linarith [(spikeInterval_subset_Ioc hs k h).1, hx.2]
    dsimp [f]; rw [spike_comb_apply_gt_half hx.1, ite_eq_right_iff.mpr fun h ↦ (hx_sp h).elim]
  have hae_mid : ∀ᵐ X ∂P, hitSum midInterval N X = 0 :=
    hitSum_ae_zero_of_eq_zero measurableSet_Ioc
      (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩) hf_amb hmid0 N
  by_cases hs_hi : Nat.log 4 N < s
  · have hae_sp : ∀ᵐ X ∂P, ∀ p : SpikeIdx N,
        hitSum (spikeInterval (p.1.1 + 1) p.2) N X = 0 := by
      rw [ae_all_iff]; intro p
      have hdisj : Disjoint (spikeInterval (p.1.1 + 1) p.2) (spikeInterval s k) :=
        disjoint_spikeInterval fun heq ↦ by have := (Sigma.mk.inj heq).1; omega
      refine hitSum_ae_zero_of_eq_zero (measurableSet_spikeInterval _ _)
        (spikeInterval_subset_Icc (Nat.succ_pos _) _) hf_amb (fun x hx ↦ ?_) N
      have hx_gt : 1 / 2 < (x : ℝ) := by
        linarith [(spikeInterval_subset_Ioc (Nat.succ_pos _) _ hx).1]
      dsimp [f]; rw [spike_comb_apply_gt_half hx_gt,
        ite_eq_right_iff.mpr fun h ↦ (Set.disjoint_left.mp hdisj hx h).elim]
    have hae_est : ∀ᵐ X ∂P,
        dist (fastStarEstimator N X) fL2 ^ 2 = dist zeroCenterL2 fL2 ^ 2 := by
      filter_upwards [hae_mid, hae_sp] with X hXmid hXsp
      have htot0 : activeTotal N X = 0 := Finset.sum_eq_zero fun p _ ↦ by
        dsimp [spikeActive]; rw [hXsp p]; norm_num
      dsimp [fastStarEstimator]
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]
    rw [integral_congr_ae hae_est, integral_const, probReal_univ, one_smul]
    have hdiff : zeroCenterL2.toFun - fL2.toFun =
        (-θ) • (spikeDensity s k - zeroCenterDensity) := by
      ext x; simp only [zeroCenterL2, fL2, toL2Member_toFun, f, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    rw [dist_l2Member_eq, hdiff, l2Norm_smul, abs_neg, abs_of_nonneg hθ.1, mul_pow]
    have hNlt : (N : ℝ) < (4 : ℝ) ^ (Nat.log 4 N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) N
    have hw_le : spikeWidth s ≤ (1 / 4 : ℝ) / (N : ℝ) :=
      calc
        spikeWidth s ≤ spikeWidth (Nat.log 4 N + 1) := by
          rw [spikeWidth_def, spikeWidth_def]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (1 / 4 : ℝ) / (4 : ℝ) ^ (Nat.log 4 N + 1) := by
          rw [spikeWidth_def, pow_succ', one_div_pow]; ring
        _ ≤ (1 / 4 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_left (by norm_num) hNpos hNlt.le
    calc
      θ ^ 2 * l2Norm unitIntervalProbMeasure (spikeDensity s k - zeroCenterDensity) ^ 2 ≤
          1 * ((9 / 2 : ℝ) * spikeWidth s) :=
        mul_le_mul (by nlinarith [hθ.1, hθ.2]) (l2Norm_spikeDensity_sub_zeroCenter_sq_le hs k)
          (sq_nonneg _) zero_le_one
      _ ≤ 1 * ((9 / 2 : ℝ) * ((1 / 4 : ℝ) / (N : ℝ))) := by gcongr
      _ = (9 / 8 : ℝ) / (N : ℝ) := by ring
      _ ≤ 204 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hNpos.le
  · push Not at hs_hi
    cases s with
    | zero => omega
    | succ r =>
      let p₀ : SpikeIdx N := ⟨⟨r, by omega⟩, k⟩
      have hae_other : ∀ᵐ X ∂P, ∀ p : SpikeIdx N, p ≠ p₀ →
          hitSum (spikeInterval (p.1.1 + 1) p.2) N X = 0 := by
        rw [ae_all_iff]; intro p
        by_cases hp : p = p₀
        · exact ae_of_all _ fun _ hne ↦ (hne hp).elim
        · have hne_sig : (⟨p.1.1 + 1, p.2⟩ : Σ s : ℕ, Fin (2 ^ s)) ≠ ⟨r + 1, k⟩ := fun heq ↦ by
            apply hp; rcases p with ⟨⟨r', hr'⟩, k'⟩
            rcases Sigma.mk.inj heq with ⟨hr_eq, hk_heq⟩
            dsimp at hr_eq
            have hr_eq' : r' = r := Nat.succ.inj hr_eq
            subst hr_eq'; cases eq_of_heq hk_heq; rfl
          have hdisj := disjoint_spikeInterval hne_sig
          refine (hitSum_ae_zero_of_eq_zero (measurableSet_spikeInterval _ _)
            (spikeInterval_subset_Icc (Nat.succ_pos _) _) hf_amb (fun x hx ↦ ?_) N).mono
            fun _ hX _ ↦ hX
          have hx_gt : 1 / 2 < (x : ℝ) := by
            linarith [(spikeInterval_subset_Ioc (Nat.succ_pos _) _ hx).1]
          dsimp [f]; rw [spike_comb_apply_gt_half hx_gt,
            ite_eq_right_iff.mpr fun h ↦ (Set.disjoint_left.mp hdisj hx h).elim]
      have hw_pos : 0 < spikeWidth (r + 1) := spikeWidth_pos (r + 1)
      have hae_bound : ∀ᵐ X ∂P, dist (fastStarEstimator N X) fL2 ^ 2 ≤
          ((9 / 8 : ℝ) / ((N : ℝ) ^ 2 * spikeWidth (r + 1))) *
            (hitSum (spikeInterval (r + 1) k) N X -
              (N : ℝ) * (spikeWidth (r + 1) * (2 * θ))) ^ 2 := by
        filter_upwards [hae_mid, hae_other] with X hXmid hXother
        have hform : fastStarEstimator N X =
            zeroCenterL2 + spikeThetaHat N p₀ X • (spikeIdxL2 p₀ - zeroCenterL2) := by
          dsimp [fastStarEstimator]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
          rcases hitSum_eq_zero_or_one_le (spikeInterval (r + 1) k) N X with h0 | h1
          · have htot0 : activeTotal N X = 0 := Finset.sum_eq_zero fun p _ ↦ by
              by_cases hp : p = p₀
              · subst hp; dsimp [spikeActive, p₀]; rw [h0]; norm_num
              · dsimp [spikeActive]; rw [hXother p hp]; norm_num
            have hθ0 : spikeThetaHat N p₀ X = 0 := by
              dsimp [spikeThetaHat, p₀]; rw [h0, zero_div, min_eq_left zero_le_one]
            rw [ite_eq_right_iff.mpr fun h ↦ by linarith, hθ0, zero_smul, add_zero]
          · have hp₀_act : spikeActive N p₀ X = 1 := by
              dsimp [spikeActive, p₀]; exact ite_eq_left_iff.mpr fun h ↦ (h h1).elim
            have htot1 : activeTotal N X = 1 := by
              rw [activeTotal, Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_)
                (fun h ↦ (h (Finset.mem_univ p₀)).elim), hp₀_act]
              dsimp [spikeActive]; rw [hXother p hp]; norm_num
            rw [ite_eq_left_iff.mpr fun h ↦ (h htot1).elim]; congr 1
            rw [Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_)
              (fun h ↦ (h (Finset.mem_univ p₀)).elim), hp₀_act, one_mul]
            have hact0 : spikeActive N p X = 0 := by
              dsimp [spikeActive]; rw [hXother p hp]; norm_num
            rw [hact0, zero_mul, zero_smul]
        rw [hform, dist_l2Member_eq]
        have hdiff : (zeroCenterL2 + spikeThetaHat N p₀ X • (spikeIdxL2 p₀ - zeroCenterL2)).toFun -
            fL2.toFun =
            (spikeThetaHat N p₀ X - θ) • (spikeDensity (r + 1) k - zeroCenterDensity) := by
          ext x; simp only [l2Member_toFun_add, l2Member_toFun_smul, l2Member_toFun_sub,
            zeroCenterL2, spikeIdxL2, toL2Member_toFun, p₀, fL2, f, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul]; ring
        rw [hdiff, l2Norm_smul, mul_pow, sq_abs]
        exact (mul_le_mul (sq_min_one_sub_le hθ.1 hθ.2)
          (l2Norm_spikeDensity_sub_zeroCenter_sq_le hs k) (sq_nonneg _) (sq_nonneg _)).trans_eq
          (by dsimp [spikeThetaHat, p₀]; field_simp [hNpos.ne', hw_pos.ne']; ring)
      have hfc : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ spikeInterval (r + 1) k → f x = 2 * θ :=
        fun x hx ↦ by
          have hx_gt : 1 / 2 < (x : ℝ) := by linarith [(spikeInterval_subset_Ioc hs k hx).1]
          dsimp [f]; rw [spike_comb_apply_gt_half hx_gt, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
      have hcent_eq := integral_hitSum_centered_sq (measurableSet_spikeInterval (r + 1) k)
        (spikeInterval_subset_Icc hs k) hf_amb hfc N
      rw [volume_toReal_spikeInterval] at hcent_eq
      have hint_le := integral_mono_ae (integrable_dist_sq_fastStarEstimator N hf_mem)
        ((integrable_hitSum_sub_sq (measurableSet_spikeInterval (r + 1) k) _).const_mul _)
        hae_bound
      rw [integral_const_mul, hcent_eq] at hint_le
      have hp_nonneg : 0 ≤ spikeWidth (r + 1) * (2 * θ) :=
        mul_nonneg hw_pos.le (by linarith [hθ.1])
      have hvar_le : (N : ℝ) * (spikeWidth (r + 1) * (2 * θ)) *
          (1 - spikeWidth (r + 1) * (2 * θ)) ≤ 2 * (N : ℝ) * spikeWidth (r + 1) :=
        calc
          (N : ℝ) * (spikeWidth (r + 1) * (2 * θ)) * (1 - spikeWidth (r + 1) * (2 * θ)) ≤
              (N : ℝ) * (spikeWidth (r + 1) * (2 * θ)) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hNpos.le hp_nonneg)
          _ ≤ (N : ℝ) * (spikeWidth (r + 1) * 2) * 1 := by
            have : 2 * θ ≤ 2 := by linarith [hθ.2]
            gcongr
          _ = 2 * (N : ℝ) * spikeWidth (r + 1) := by ring
      calc
        (∫ X, dist (fastStarEstimator N X) fL2 ^ 2 ∂P) ≤
            ((9 / 8 : ℝ) / ((N : ℝ) ^ 2 * spikeWidth (r + 1))) *
              (2 * (N : ℝ) * spikeWidth (r + 1)) :=
          hint_le.trans (mul_le_mul_of_nonneg_left hvar_le (by positivity))
        _ = (9 / 4 : ℝ) / (N : ℝ) := by field_simp [hNpos.ne', hw_pos.ne']; ring
        _ ≤ 204 / (N : ℝ) := div_le_div_of_nonneg_right (by norm_num) hNpos.le

private lemma fastStarEstimator_risk_diffuse {N : ℕ} (hN : 2 ≤ N) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let f := (1 - u) • zeroCenterDensity + u • constOneDensity
    (∫ X, dist (fastStarEstimator N X)
      (toL2Member unitIntervalProbMeasure f
        (memLp_two_of_mem_ambientDensityClass le_rfl
          (zeroLowerStarClass_subset (mem_zeroLowerStarClass_iff.mpr (Or.inl ⟨u, hu, rfl⟩))))) ^ 2
      ∂iidDensityProduct unitIntervalProbMeasure f N) ≤ 204 / (N : ℝ) := by
  intro f
  have hf_mem : f ∈ zeroLowerStarClass := mem_zeroLowerStarClass_iff.mpr (Or.inl ⟨u, hu, rfl⟩)
  have hf_amb := zeroLowerStarClass_subset hf_mem
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct le_rfl hf_amb N
  let fL2 := toL2Member unitIntervalProbMeasure f
    (memLp_two_of_mem_ambientDensityClass le_rfl hf_amb)
  have hNpos : (0 : ℝ) < N := by positivity
  have hf_mid : ∀ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ midInterval → f x = u := fun x hx ↦ by
    rw [midInterval, Set.mem_Ioc] at hx; dsimp [f]; exact diffuse_comb_apply_gt_half hx.1
  have hmid_sub : midInterval ⊆ Set.Icc (0 : ℝ) 1 :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let errMid : (Fin N → Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦
    (16 / (N : ℝ) ^ 2) * (hitSum midInterval N X - (N : ℝ) * ((1 / 4 : ℝ) * u)) ^ 2
  have herr_int : Integrable errMid P :=
    (integrable_hitSum_sub_sq (A := midInterval) measurableSet_Ioc _).const_mul _
  have herr_nonneg : ∀ X, 0 ≤ errMid X := fun X ↦ by dsimp [errMid]; positivity
  have herr_on_hit : ∀ X, 1 ≤ hitSum midInterval N X →
      dist (fastStarEstimator N X) fL2 ^ 2 ≤ errMid X := fun X h1 ↦ by
    have hest : fastStarEstimator N X =
        (1 - min (4 * hitSum midInterval N X / (N : ℝ)) 1) • zeroCenterL2 +
          min (4 * hitSum midInterval N X / (N : ℝ)) 1 • constOneL2 := by
      dsimp [fastStarEstimator]; exact ite_eq_left_iff.mpr fun h ↦ (h h1).elim
    have hdiff : (fastStarEstimator N X).toFun - fL2.toFun =
        (min (4 * hitSum midInterval N X / (N : ℝ)) 1 - u) •
          (constOneDensity - zeroCenterDensity) := by
      rw [hest]; ext x; simp only [l2Member_toFun_add, l2Member_toFun_smul, zeroCenterL2,
        constOneL2, fL2, toL2Member_toFun, f, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]; ring
    rw [dist_l2Member_eq, hdiff, l2Norm_smul, l2Norm_constOne_sub_zeroCenter, mul_one, sq_abs]
    exact (sq_min_one_sub_le hu.1 hu.2).trans_eq (by dsimp [errMid]; field_simp [hNpos.ne']; ring)
  have herr_exp : (∫ X, errMid X ∂P) ≤ 4 / (N : ℝ) := by
    dsimp [errMid]; rw [integral_const_mul]
    have hcent := integral_hitSum_centered_sq (A := midInterval) measurableSet_Ioc hmid_sub
      hf_amb hf_mid N
    rw [volume_toReal_midInterval] at hcent; rw [hcent]
    have hu_prod : (1 / 4 : ℝ) * u * (1 - (1 / 4 : ℝ) * u) ≤ 1 / 4 := by nlinarith [hu.1, hu.2]
    have hvar : (N : ℝ) * ((1 / 4 : ℝ) * u) * (1 - (1 / 4 : ℝ) * u) ≤ (N : ℝ) * (1 / 4) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu_prod hNpos.le
    exact (mul_le_mul_of_nonneg_left hvar (by positivity)).trans_eq
      (by field_simp [hNpos.ne']; ring)
  by_cases hu_hi : 4 * Real.log (N : ℝ) / (N : ℝ) < u
  · let E₀ : Set (Fin N → Set.Icc (0 : ℝ) 1) := {X | hitSum midInterval N X = 0}
    have hE₀ : MeasurableSet E₀ :=
      measurableSet_eq_fun (measurable_hitSum measurableSet_Ioc N) measurable_const
    have hle := integral_le_add_of_le (integrable_dist_sq_fastStarEstimator N hf_mem) herr_int
      ((integrable_const (4 : ℝ)).indicator hE₀) fun X ↦ by
        by_cases h1 : 1 ≤ hitSum midInterval N X
        · have hind0 : 0 ≤ E₀.indicator (fun _ ↦ (4 : ℝ)) X := by
            by_cases hX : X ∈ E₀ <;> simp [hX]
          linarith [herr_on_hit X h1]
        · have hX0 : X ∈ E₀ := by
            rcases hitSum_eq_zero_or_one_le midInterval N X with h0 | hge
            · exact h0
            · exact (h1 hge).elim
          rw [Set.indicator_of_mem hX0]
          linarith [herr_nonneg X, dist_fastStarEstimator_sq_le_four N X hf_mem]
    rw [integral_indicator_const (4 : ℝ) hE₀, smul_eq_mul,
      prob_hitSum_eq_zero (A := midInterval) measurableSet_Ioc hmid_sub hf_amb hf_mid N,
      volume_toReal_midInterval] at hle
    have hexp : (1 - (1 / 4 : ℝ) * u) ^ N ≤ 1 / (N : ℝ) := by
      have h1 : 1 - (1 / 4 : ℝ) * u ≤ Real.exp (-((1 / 4 : ℝ) * u)) := by
        linarith [Real.add_one_le_exp (-((1 / 4 : ℝ) * u))]
      have hpow : (1 - (1 / 4 : ℝ) * u) ^ N ≤ Real.exp (-(N : ℝ) * ((1 / 4 : ℝ) * u)) :=
        (pow_le_pow_left₀ (by linarith [hu.2]) h1 N).trans_eq
          (by rw [← Real.exp_nat_mul]; ring_nf)
      have hNu : Real.log (N : ℝ) < (N : ℝ) * ((1 / 4 : ℝ) * u) := by
        have hlt := (div_lt_iff₀ hNpos).mp hu_hi
        linarith
      exact (hpow.trans (Real.exp_le_exp.mpr
        (show -(N : ℝ) * ((1 / 4 : ℝ) * u) ≤ -Real.log (N : ℝ) by linarith))).trans_eq
        (by rw [Real.exp_neg, Real.exp_log hNpos, one_div])
    have h4 : (1 - (1 / 4 : ℝ) * u) ^ N * 4 ≤ 4 / (N : ℝ) :=
      (mul_le_mul_of_nonneg_right hexp (by norm_num)).trans_eq (by ring)
    have h8 : 4 / (N : ℝ) + 4 / (N : ℝ) ≤ 204 / (N : ℝ) := by
      rw [show 4 / (N : ℝ) + 4 / (N : ℝ) = 8 / (N : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
    linarith
  · push Not at hu_hi
    have hu_sqrt : u ≤ 8 * Real.sqrt (N : ℝ) / (N : ℝ) :=
      calc
        u ≤ 4 * Real.log (N : ℝ) / (N : ℝ) := hu_hi
        _ ≤ 4 * (2 * Real.sqrt (N : ℝ)) / (N : ℝ) := by gcongr; exact log_le_two_mul_sqrt hNpos
        _ = 8 * Real.sqrt (N : ℝ) / (N : ℝ) := by ring
    have hu_sq_le : u ^ 2 ≤ 64 / (N : ℝ) :=
      calc
        u ^ 2 ≤ (8 * Real.sqrt (N : ℝ) / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hu.1 hu_sqrt 2
        _ = 64 * Real.sqrt (N : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
        _ = 64 * (N : ℝ) / (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hNpos.le]
        _ = 64 / (N : ℝ) := by field_simp [hNpos.ne']
    let G : (Fin N → Set.Icc (0 : ℝ) 1) → ℝ := fun X ↦ ∑ p : SpikeIdx N,
      (hitSum (spikeInterval (p.1.1 + 1) p.2) N X / (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
        ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1))
    have hterm_int : ∀ p ∈ (Finset.univ : Finset (SpikeIdx N)), Integrable (fun X ↦
        (hitSum (spikeInterval (p.1.1 + 1) p.2) N X /
          (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
          ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1))) P := fun p _ ↦ by
      have hw := spikeWidth_pos (p.1.1 + 1)
      have hrw : (fun X ↦ (hitSum (spikeInterval (p.1.1 + 1) p.2) N X /
          (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
          ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1))) =
          fun X ↦ ((9 / 8 : ℝ) / ((N : ℝ) ^ 2 * spikeWidth (p.1.1 + 1))) *
            (hitSum (spikeInterval (p.1.1 + 1) p.2) N X - 0) ^ 2 := by
        ext X; field_simp [hNpos.ne', hw.ne']; ring
      rw [hrw]
      exact (integrable_hitSum_sub_sq (measurableSet_spikeInterval _ _) 0).const_mul _
    have hG_int : Integrable G P := integrable_finset_sum_real Finset.univ _ hterm_int
    have hG_exp : (∫ X, G X ∂P) ≤ 36 / (N : ℝ) := by
      dsimp [G]; rw [integral_finset_sum_real Finset.univ _ hterm_int]
      have hterm_le : ∀ p ∈ (Finset.univ : Finset (SpikeIdx N)),
          (∫ X, ((hitSum (spikeInterval (p.1.1 + 1) p.2) N X /
            (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
            ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1))) ∂P) ≤
            (9 / 8 : ℝ) * (u / (N : ℝ) + u ^ 2 * spikeWidth (p.1.1 + 1)) := fun p _ ↦ by
        have hw := spikeWidth_pos (p.1.1 + 1)
        have hfc : ∀ x : Set.Icc (0 : ℝ) 1,
            (x : ℝ) ∈ spikeInterval (p.1.1 + 1) p.2 → f x = u := fun x hx ↦ by
          have hx_gt : 1 / 2 < (x : ℝ) := by
            linarith [(spikeInterval_subset_Ioc (Nat.succ_pos _) _ hx).1]
          dsimp [f]; exact diffuse_comb_apply_gt_half hx_gt
        have hsq_int := integral_hitSum_sq_le (measurableSet_spikeInterval _ _)
          (spikeInterval_subset_Icc (Nat.succ_pos _) _) hf_amb hu.1 hfc N
        rw [volume_toReal_spikeInterval] at hsq_int
        have hrw : (fun X ↦ (hitSum (spikeInterval (p.1.1 + 1) p.2) N X /
            (2 * (N : ℝ) * spikeWidth (p.1.1 + 1))) ^ 2 *
            ((9 / 2 : ℝ) * spikeWidth (p.1.1 + 1))) =
            fun X ↦ ((9 / 8 : ℝ) / ((N : ℝ) ^ 2 * spikeWidth (p.1.1 + 1))) *
              hitSum (spikeInterval (p.1.1 + 1) p.2) N X ^ 2 := by
          ext X; field_simp [hNpos.ne', hw.ne']; ring
        rw [hrw, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left hsq_int (by positivity)).trans_eq
          (by field_simp [hNpos.ne', hw.ne'])
      have hbi : (∑ p : SpikeIdx N,
          (9 / 8 : ℝ) * (u / (N : ℝ) + u ^ 2 * spikeWidth (p.1.1 + 1))) =
          (9 / 8 : ℝ) * ((u / (N : ℝ)) * (∑ r ∈ Finset.range (Nat.log 4 N), (2 : ℝ) ^ (r + 1)) +
            u ^ 2 * (∑ r ∈ Finset.range (Nat.log 4 N),
              (2 : ℝ) ^ (r + 1) * spikeWidth (r + 1))) := by
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [Fin.sum_univ_eq_sum_range
          (fun m ↦ (2 : ℝ) ^ (m + 1) * ((9 / 8 : ℝ) * (u / (N : ℝ) + u ^ 2 * spikeWidth (m + 1)))),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have h2pow_S : (2 : ℝ) ^ Nat.log 4 N ≤ Real.sqrt (N : ℝ) := by
        have h4 : (4 : ℝ) ^ Nat.log 4 N ≤ (N : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
        refine Real.le_sqrt_of_sq_le ?_
        calc
          ((2 : ℝ) ^ Nat.log 4 N) ^ 2 = ((2 : ℝ) ^ 2) ^ Nat.log 4 N := (pow_right_comm 2 2 _).symm
          _ = (4 : ℝ) ^ Nat.log 4 N := by norm_num
          _ ≤ (N : ℝ) := h4
      have hsum1 : (u / (N : ℝ)) * (∑ r ∈ Finset.range (Nat.log 4 N), (2 : ℝ) ^ (r + 1)) ≤
          16 / (N : ℝ) :=
        calc
          (u / (N : ℝ)) * (∑ r ∈ Finset.range (Nat.log 4 N), (2 : ℝ) ^ (r + 1)) ≤
              ((8 * Real.sqrt (N : ℝ) / (N : ℝ)) / (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right hu_sqrt hNpos.le)
              ((sum_range_two_pow_le _).trans (by linarith))
              (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
          _ = 16 * Real.sqrt (N : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
          _ = 16 * (N : ℝ) / (N : ℝ) ^ 2 := by rw [Real.sq_sqrt hNpos.le]
          _ = 16 / (N : ℝ) := by field_simp [hNpos.ne']
      have hsum2 : u ^ 2 * (∑ r ∈ Finset.range (Nat.log 4 N),
          (2 : ℝ) ^ (r + 1) * spikeWidth (r + 1)) ≤ 16 / (N : ℝ) := by
        have hw_sum : (∑ r ∈ Finset.range (Nat.log 4 N),
            (2 : ℝ) ^ (r + 1) * spikeWidth (r + 1)) ≤ 1 / 4 := by
          rw [Finset.sum_congr rfl fun r _ ↦ two_pow_mul_spikeWidth (r + 1)]
          have htail : 0 ≤ (1 / 2 : ℝ) ^ (Nat.log 4 N + 2) := by positivity
          linarith [sum_range_half_pow_eq (Nat.log 4 N)]
        exact (mul_le_mul hu_sq_le hw_sum (Finset.sum_nonneg fun r _ ↦
          mul_nonneg (by positivity) (spikeWidth_pos _).le) (by positivity)).trans_eq (by ring)
      have hsum12 : (9 / 8 : ℝ) *
          ((u / (N : ℝ)) * (∑ r ∈ Finset.range (Nat.log 4 N), (2 : ℝ) ^ (r + 1)) +
            u ^ 2 * (∑ r ∈ Finset.range (Nat.log 4 N),
              (2 : ℝ) ^ (r + 1) * spikeWidth (r + 1))) ≤ 36 / (N : ℝ) := by
        calc
          (9 / 8 : ℝ) *
              ((u / (N : ℝ)) * (∑ r ∈ Finset.range (Nat.log 4 N), (2 : ℝ) ^ (r + 1)) +
                u ^ 2 * (∑ r ∈ Finset.range (Nat.log 4 N),
                  (2 : ℝ) ^ (r + 1) * spikeWidth (r + 1))) ≤
              (9 / 8 : ℝ) * (16 / (N : ℝ) + 16 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (by norm_num)
          _ = 36 / (N : ℝ) := by ring
      exact ((Finset.sum_le_sum hterm_le).trans_eq hbi).trans hsum12
    have h2G_int : Integrable (fun X ↦ 2 * G X + 2 * u ^ 2) P :=
      (hG_int.const_mul 2).add (integrable_const (2 * u ^ 2))
    have hle := integral_le_add_of_le (integrable_dist_sq_fastStarEstimator N hf_mem) herr_int
      h2G_int fun X ↦ by
        by_cases h1 : 1 ≤ hitSum midInterval N X
        · have hG0 : 0 ≤ G X := Finset.sum_nonneg fun p _ ↦
            mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (spikeWidth_pos _).le)
          linarith [herr_on_hit X h1, sq_nonneg u]
        · have htri := dist_triangle (fastStarEstimator N X) zeroCenterL2 fL2
          have hsq2 : dist (fastStarEstimator N X) fL2 ^ 2 ≤
              2 * dist (fastStarEstimator N X) zeroCenterL2 ^ 2 +
                2 * dist zeroCenterL2 fL2 ^ 2 := by
            have := pow_le_pow_left₀ dist_nonneg htri 2
            nlinarith [sq_nonneg
              (dist (fastStarEstimator N X) zeroCenterL2 - dist zeroCenterL2 fL2)]
          have hdf0 : dist zeroCenterL2 fL2 ^ 2 = u ^ 2 := by
            have hsub : zeroCenterL2.toFun - fL2.toFun =
                (-u) • (constOneDensity - zeroCenterDensity) := by
              ext x; simp only [zeroCenterL2, fL2, toL2Member_toFun, f, Pi.sub_apply, Pi.add_apply,
                Pi.smul_apply, smul_eq_mul]; ring
            rw [dist_l2Member_eq, hsub, l2Norm_smul, l2Norm_constOne_sub_zeroCenter, mul_one,
              sq_abs, neg_sq]
          linarith [herr_nonneg X, dist_fastStarEstimator_zeroCenter_sq_le_of_mid_zero h1]
    rw [integral_add (hG_int.const_mul 2) (integrable_const (2 * u ^ 2)), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hle
    have h4 : (16 / (N : ℝ) ^ 2) * ∫ a, (hitSum midInterval N a - (N : ℝ) * (1 / 4 * u)) ^ 2 ∂P ≤
        4 / (N : ℝ) := by
      have heq : (16 / (N : ℝ) ^ 2) *
          ∫ a, (hitSum midInterval N a - (N : ℝ) * (1 / 4 * u)) ^ 2 ∂P = ∫ X, errMid X ∂P := by
        dsimp [errMid]; rw [integral_const_mul]
      exact heq.trans_le herr_exp
    have h2G : ∫ a, 2 * G a ∂P ≤ 2 * (36 / (N : ℝ)) := by
      rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hG_exp zero_le_two
    have hu2 : 2 * u ^ 2 ≤ 2 * (64 / (N : ℝ)) := mul_le_mul_of_nonneg_left hu_sq_le zero_le_two
    calc
      (∫ X, dist (fastStarEstimator N X) fL2 ^ 2 ∂P) ≤
          (16 / (N : ℝ) ^ 2) * ∫ a, (hitSum midInterval N a - (N : ℝ) * (1 / 4 * u)) ^ 2 ∂P +
            (∫ a, 2 * G a ∂P + 2 * u ^ 2) := hle
      _ ≤ 4 / (N : ℝ) + (2 * (36 / (N : ℝ)) + 2 * (64 / (N : ℝ))) :=
        add_le_add h4 (add_le_add h2G hu2)
      _ = 204 / (N : ℝ) := by ring

/-- Across all sample sizes `N ≥ 1`, `fastStarEstimator` bounds the uncorrupted minimax squared
`L_2` risk on `zeroLowerStarClass` by `204 / N`. -/
theorem uncorruptedMinimaxRisk_zeroLowerStarClass_le {N : ℕ} (hN : 1 ≤ N) :
    uncorruptedMinimaxRisk unitIntervalProbMeasure le_rfl zeroLowerStarClass
      zeroLowerStarClass_subset N ≤ ENNReal.ofReal (204 / (N : ℝ)) := by
  rw [uncorruptedMinimaxRisk_def]
  let κ_est := Kernel.deterministic (fastStarEstimator N) (measurable_fastStarEstimator N)
  refine iInf₂_le_of_le κ_est inferInstance (iSup_le fun ⟨f, hf⟩ ↦ ?_)
  let P := iidDensityProduct unitIntervalProbMeasure f N
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_iidDensityProduct le_rfl (zeroLowerStarClass_subset hf) N
  let fL2 := toL2Member unitIntervalProbMeasure f
    (memLp_two_of_mem_ambientDensityClass le_rfl (zeroLowerStarClass_subset hf))
  rw [corruptedKernelRisk_def, Kernel.comp_id,
    Measure.deterministic_comp_eq_map (measurable_fastStarEstimator N),
    lintegral_map (measurable_l2SqLoss _ _) (measurable_fastStarEstimator N)]
  have hloss_int : Integrable (fun X ↦ dist (fastStarEstimator N X) fL2 ^ 2) P :=
    integrable_dist_sq_fastStarEstimator N hf
  change (∫⁻ X, ENNReal.ofReal (dist (fastStarEstimator N X) fL2 ^ 2) ∂P) ≤
    ENNReal.ofReal (204 / (N : ℝ))
  rw [← ofReal_integral_eq_lintegral_ofReal hloss_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hN2 : 2 ≤ N
  · rcases mem_zeroLowerStarClass_iff.mp hf with ⟨u, hu, rfl⟩ | ⟨s, hs, k, θ, hθ, rfl⟩
    · exact fastStarEstimator_risk_diffuse hN2 hu
    · exact fastStarEstimator_risk_spike hN2 hs k hθ
  · obtain rfl : N = 1 := by omega
    exact (integral_mono hloss_int (integrable_const 4) fun X ↦
      dist_fastStarEstimator_sq_le_four 1 X hf).trans (by simp [probReal_univ]; norm_num)

/-! ### 5. Zero-Corruption Equivalence and Main Counterexample Theorem -/

theorem isRandCorrupt_zero_eq_id {B : Type*} [MeasurableSpace B]
    {N : ℕ} {κ : Kernel (Fin N → B) (Fin N → B)} (hκ : IsRandCorrupt N 0 κ) :
    κ = Kernel.id := by
  rcases hκ with ⟨hmarkov, hzero⟩
  ext x s hs
  have : IsProbabilityMeasure (κ x) := hmarkov.isProbabilityMeasure x
  have hset : {y : Fin N → B | Nat.floor ((0 : ℝ) * N) < {i : Fin N | y i ≠ x i}.ncard} =
      ({x} : Set (Fin N → B))ᶜ := by
    ext y; change Nat.floor ((0 : ℝ) * N) < {i : Fin N | y i ≠ x i}.ncard ↔ y ≠ x
    simp only [zero_mul, Nat.floor_zero]
    refine ⟨fun hpos heq ↦ by subst heq; simp at hpos, fun hne ↦ ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨i, hi⟩
  have hcompl_zero : (κ x) ({x} : Set (Fin N → B))ᶜ = 0 := hset ▸ hzero x
  have hsingle_one : (κ x) {x} = 1 := by
    have huniv : (κ x) ({x} ∪ ({x} : Set (Fin N → B))ᶜ) = 1 := by
      rw [Set.union_compl_self]; exact measure_univ
    have hle := measure_union_le (μ := κ x) {x} ({x} : Set (Fin N → B))ᶜ
    rw [huniv, hcompl_zero, add_zero] at hle; exact le_antisymm prob_le_one hle
  rw [Kernel.id_apply, Measure.dirac_apply' x hs]
  by_cases hx : x ∈ s
  · simp only [Set.indicator_of_mem hx, Pi.one_apply]
    exact le_antisymm prob_le_one
      (hsingle_one.symm.trans_le (measure_mono (Set.singleton_subset_iff.mpr hx)))
  · simp only [Set.indicator_of_notMem hx]
    exact le_antisymm ((measure_mono (Set.subset_compl_singleton_iff.mpr hx)).trans
      hcompl_zero.le) bot_le

theorem robustMinimaxRiskRand_zero_eq_uncorruptedMinimaxRisk {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) :
    robustMinimaxRiskRand μ hα F hF N 0 = uncorruptedMinimaxRisk μ hα F hF N := by
  refine le_antisymm ?_ ((uncorruptedMinimaxRisk_le_robustMinimaxRiskDet μ hα F hF N 0).trans
    (robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα F hF N 0))
  rw [robustMinimaxRiskRand_def, uncorruptedMinimaxRisk_def]
  refine iInf₂_mono fun κ_est _ ↦ iSup_mono fun f ↦ iSup₂_le fun κ_c hκ ↦ ?_
  rw [isRandCorrupt_zero_eq_id hκ]

theorem robustMinimaxRiskDet_zero_eq_uncorruptedMinimaxRisk {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure B) [IsProbabilityMeasure μ] {α β : ℝ} (hα : 0 ≤ α)
    (F : Set (B → ℝ)) (hF : F ⊆ ambientDensityClass μ α β) (N : ℕ) :
    robustMinimaxRiskDet μ hα F hF N 0 = uncorruptedMinimaxRisk μ hα F hF N :=
  le_antisymm
    ((robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα F hF N 0).trans_eq
      (robustMinimaxRiskRand_zero_eq_uncorruptedMinimaxRisk μ hα F hF N))
    (uncorruptedMinimaxRisk_le_robustMinimaxRiskDet μ hα F hF N 0)

theorem robustMinimaxRiskRand_zeroLowerStarClass_zero_le {N : ℕ} (hN : 1 ≤ N) :
    robustMinimaxRiskRand unitIntervalProbMeasure le_rfl zeroLowerStarClass
      zeroLowerStarClass_subset N 0 ≤ ENNReal.ofReal (204 / (N : ℝ)) := by
  rw [robustMinimaxRiskRand_zero_eq_uncorruptedMinimaxRisk]
  exact uncorruptedMinimaxRisk_zeroLowerStarClass_le hN

/-- Counterexample to extending the minimax squared-$L_2$ lower bound from uniformly
lower-bounded star-shaped classes to $\mathcal{F}_B^{[0, \beta]}$ under mere membership of an
$\alpha$-lower-bounded density $f_\alpha \in \mathcal{F}$ (without requiring $f_\alpha$ to be a
star center): `zeroLowerStarClass` satisfies every standing and structural hypothesis on `[0, 1]`,
yet for every local-entropy constant `c ≥ 1` and every proposed positive lower-bound constant
`C_lo > 0`, there exists `N ≥ 1` at `ε = 0` where all three minimax risks are strictly smaller
than `C_lo * max (min (tauStar^2) (d^2)) (min 0 (d^2))`. -/
theorem proposition_zero_lower_bound_counterexample :
    zeroLowerStarClass ⊆ ambientDensityClass unitIntervalProbMeasure 0 2 ∧
      zeroCenterDensity ∈ zeroLowerStarClass ∧
      StarConvex ℝ zeroCenterDensity zeroLowerStarClass ∧
      (∃ f_α ∈ zeroLowerStarClass, ∀ x, (1 : ℝ) ≤ f_α x) ∧
      (∀ N : ℕ, 1 ≤ N → ∀ ε : ℝ, ε ≤ 1 / 3 →
        IsConditionOptimal unitIntervalProbMeasure zeroLowerStarClass N ε (1 / 4) 8) ∧
      ∀ c : ℝ, 1 ≤ c → ∀ C_lo : ℝ, 0 < C_lo →
        ∃ N : ℕ, 1 ≤ N ∧
          uncorruptedMinimaxRisk unitIntervalProbMeasure le_rfl zeroLowerStarClass
            zeroLowerStarClass_subset N =
            robustMinimaxRiskRand unitIntervalProbMeasure le_rfl zeroLowerStarClass
              zeroLowerStarClass_subset N 0 ∧
          robustMinimaxRiskDet unitIntervalProbMeasure le_rfl zeroLowerStarClass
            zeroLowerStarClass_subset N 0 =
            robustMinimaxRiskRand unitIntervalProbMeasure le_rfl zeroLowerStarClass
              zeroLowerStarClass_subset N 0 ∧
          robustMinimaxRiskRand unitIntervalProbMeasure le_rfl zeroLowerStarClass
              zeroLowerStarClass_subset N 0 <
            ENNReal.ofReal (C_lo * max
              (min (tauStar unitIntervalProbMeasure zeroLowerStarClass N c ^ 2)
                (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2))
              (min 0 (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2))) := by
  refine ⟨zeroLowerStarClass_subset, zeroCenterDensity_mem_zeroLowerStarClass,
    starConvex_zeroLowerStarClass,
    ⟨constOneDensity, constOneDensity_mem_zeroLowerStarClass, fun x ↦ by
      rw [constOneDensity_apply]⟩,
    fun N hN ε hε ↦ isConditionOptimal_zeroLowerStarClass hN hε, fun c hc C_lo hC_lo ↦ ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : ℕ := max 1 (Nat.floor (408 / (C_lo * Real.log 2)) + 1)
  have hs1 : 1 ≤ s := le_max_left _ _
  let N : ℕ := spikeSampleSize s
  have hN1 : 1 ≤ N := by linarith [two_le_spikeSampleSize hs1]
  have hNpos : (0 : ℝ) < N := by positivity
  refine ⟨N, hN1,
    (robustMinimaxRiskRand_zero_eq_uncorruptedMinimaxRisk _ _ _ _ N).symm,
    (robustMinimaxRiskDet_zero_eq_uncorruptedMinimaxRisk _ _ _ _ N).trans
      (robustMinimaxRiskRand_zero_eq_uncorruptedMinimaxRisk _ _ _ _ N).symm, ?_⟩
  have hs_gt : 408 / (C_lo * Real.log 2) < (s : ℝ) := by
    have hlt : 408 / (C_lo * Real.log 2) <
        ((Nat.floor (408 / (C_lo * Real.log 2)) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    exact hlt.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hmul_gt : 408 < C_lo * (s : ℝ) * Real.log 2 := by
    linarith [(div_lt_iff₀ (mul_pos hC_lo hlog2)).mp hs_gt]
  have hrate_lo : ((s : ℝ) * Real.log 2) / (2 * (N : ℝ)) ≤
      max (min (tauStar unitIntervalProbMeasure zeroLowerStarClass N c ^ 2)
            (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2))
          (min 0 (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2)) :=
    (mul_log_two_div_le_min_tauStar_sq_zeroLowerStarClass hs1 hc).trans (le_max_left _ _)
  have hstrict_real : 204 / (N : ℝ) <
      C_lo * max (min (tauStar unitIntervalProbMeasure zeroLowerStarClass N c ^ 2)
          (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2))
        (min 0 (l2Diam unitIntervalProbMeasure zeroLowerStarClass ^ 2)) :=
    calc
      204 / (N : ℝ) < (C_lo * (s : ℝ) * Real.log 2) / (2 * (N : ℝ)) := by
        rw [div_lt_div_iff₀ hNpos (by positivity)]; nlinarith
      _ = C_lo * (((s : ℝ) * Real.log 2) / (2 * (N : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrate_lo hC_lo.le
  exact (robustMinimaxRiskRand_zeroLowerStarClass_zero_le hN1).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hstrict_real)).mpr
      hstrict_real)

end Papers.arxiv_2501_10025
