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
public import Papers.arxiv_2501_10025.KLEquivalence

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering
import PaperLib.Probability.Concentration.ChernoffKL
import PaperLib.Statistics.HighDimensional.MetricAssouad
import PaperLib.Statistics.HighDimensional.MinimaxRisk
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Distributions.Bernoulli
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Minimax Lower Bounds for Star-Shaped Robust Density Estimation

Formalizes the three minimax lower bounds of Section 2.1 (`Lower bound`) and Appendix A
(`Minimax Lower Bounds`) of `arXiv:2501.10025v1`:

1. Fano's inequality for bounded density classes with mutual information subadditivity
   `mutualInfoSample_le_mul_mutualInfoSingle` and `fano_inequality_density`.
2. General local-metric-entropy minimax lower bound `minimax_lower_bound_general` (and its
   deterministic-corruption lift `minimax_lower_bound_general_det`).
3. Adversarial corruption lower bound `corruption_lower_bound_det`, the two-sided bounds on
   `xiEpsilon` (`xiEpsilon_le_three_mul_sub_mul` and `eps_sq_le_xiEpsilon`), and the optimal
   linear-corruption corollary `corruption_lower_bound_of_conditionOptimal_det`, all proved under
   `0 ≤ α` so they apply directly to `ambientDensityClass μ 0 β`.

## Main declarations

- `avgDensityFin`, `avgDensityFin_mem_ambientDensityClass`, `mutualInfoSingle`,
  `iidMixtureMeasure`, `isProbabilityMeasure_iidMixtureMeasure`, `mutualInfoSample`,
  `mutualInfoSample_le_mul_mutualInfoSingle`, `fano_inequality_density`.
- `minimax_lower_bound_general`, `minimax_lower_bound_general_det`.
- `xiEpsilon_le_three_mul_sub_mul`, `eps_sq_le_xiEpsilon`, `corruptLowerConst`,
  `corruptLowerConst_pos`, `corruption_lower_bound_det`,
  `corruption_lower_bound_of_conditionOptimal_det`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2501.10025v1`):
- Lemma `Fano's inequality` (`main.tex:271-279`): `avgDensityFin`, `mutualInfoSingle`,
  `iidMixtureMeasure`, `mutualInfoSample`, `mutualInfoSample_le_mul_mutualInfoSingle`,
  `fano_inequality_density`.
- Lemma `lowerbound in shrotriya` (`main.tex:312-316`, proof `main.tex:632-648`):
  `minimax_lower_bound_general`, `minimax_lower_bound_general_det`.
- Lemma `new lower bound` (`main.tex:324-330`, proof `main.tex:650-806`):
  `xiEpsilon_le_three_mul_sub_mul`, `eps_sq_le_xiEpsilon`, `corruptLowerConst`,
  `corruption_lower_bound_det`.
- Corollary `corollary for new lower bound` (`main.tex:343-348`):
  `corruption_lower_bound_of_conditionOptimal_det`.

## Formalization Notes

None in this module. All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025

/-! ### 1. Fano's Inequality for Bounded Density Classes -/

section AvgDensity

variable {B : Type*}

/-- Uniform finite average density $\bar{f}(x) := \frac{1}{m} \sum_{j=1}^m f^j(x)$. -/
noncomputable def avgDensityFin {m : ℕ} (f : Fin m → B → ℝ) : B → ℝ :=
  fun x ↦ (1 / (m : ℝ)) * ∑ j : Fin m, f j x

lemma avgDensityFin_def {m : ℕ} (f : Fin m → B → ℝ) :
    avgDensityFin f = fun x ↦ (1 / (m : ℝ)) * ∑ j : Fin m, f j x := by rfl

@[simp]
theorem avgDensityFin_apply {m : ℕ} (f : Fin m → B → ℝ) (x : B) :
    avgDensityFin f x = (1 / (m : ℝ)) * ∑ j : Fin m, f j x := by rfl

end AvgDensity

section FanoLowerBound

variable {B : Type*} [MeasurableSpace B]

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι) {μ : Measure B}
    {g : ι → B → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum_int : Integrable (fun x ↦ ∑ i ∈ s, g i x) μ := by
      have hg' : ∀ i ∈ s, Integrable (g i) μ := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      clear ih ha hg a
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hg' b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hg' i (Finset.mem_insert_of_mem hi))
    rw [integral_add (hg a (Finset.mem_insert_self a s)) hsum_int,
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma lintegral_finset_sum_aux {ι : Type*} (s : Finset ι) {μ : Measure B}
    {g : ι → B → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x, (∑ i ∈ s, g i x) ∂μ = ∑ i ∈ s, ∫⁻ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hg a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- The uniform average of densities in `ambientDensityClass μ α β` lies in
`ambientDensityClass μ α β` when `1 ≤ m`. -/
theorem avgDensityFin_mem_ambientDensityClass {μ : Measure B} {α β : ℝ} {m : ℕ} (hm : 1 ≤ m)
    {f : Fin m → B → ℝ} (hf : ∀ j, f j ∈ ambientDensityClass μ α β) :
    avgDensityFin f ∈ ambientDensityClass μ α β := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ (hf j).1),
    fun x ↦ ?_, ?_⟩
  · simp only [avgDensityFin_apply]
    have hlo : (m : ℝ) * α ≤ ∑ j : Fin m, f j x :=
      (by simp : (m : ℝ) * α = ∑ _j : Fin m, α).trans_le
        (Finset.sum_le_sum fun j _ ↦ ((hf j).2.1 x).1)
    have hhi : ∑ j : Fin m, f j x ≤ (m : ℝ) * β :=
      (Finset.sum_le_sum fun j _ ↦ ((hf j).2.1 x).2).trans_eq (by simp)
    exact ⟨(by field_simp [hm_pos.ne'] : α = (1 / (m : ℝ)) * ((m : ℝ) * α)).trans_le
        (mul_le_mul_of_nonneg_left hlo (by positivity)),
      (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by field_simp [hm_pos.ne'])⟩
  · simp only [avgDensityFin_apply]
    rw [integral_const_mul,
      integral_finset_sum_aux Finset.univ fun j _ ↦ integrable_of_integral_eq_one (hf j).2.2]
    have hsum : ∑ j : Fin m, ∫ x, f j x ∂μ = (m : ℝ) := by simp [fun j ↦ (hf j).2.2]
    rw [hsum]; field_simp [hm_pos.ne']

/-- Single-sample mutual information
$I(X_1; J) := \frac{1}{m} \sum_{j=1}^m d_{\mathrm{KL}}(f^j \| \bar{f})$. -/
noncomputable def mutualInfoSingle {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, densityKLDiv μ (f j) (avgDensityFin f)

lemma mutualInfoSingle_def {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) :
    mutualInfoSingle μ f = (1 / (m : ℝ)) * ∑ j : Fin m, densityKLDiv μ (f j) (avgDensityFin f) := by
  rfl

/-- Uniform `N`-sample mixture measure $\frac{1}{m} \sum_{j=1}^m P_{f^j}^{\otimes N}$. -/
noncomputable def iidMixtureMeasure {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) (N : ℕ) :
    Measure (Fin N → B) :=
  (1 / (m : ℝ≥0∞)) • ∑ j : Fin m, iidDensityProduct μ (f j) N

lemma iidMixtureMeasure_def {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) (N : ℕ) :
    iidMixtureMeasure μ f N = (1 / (m : ℝ≥0∞)) • ∑ j : Fin m, iidDensityProduct μ (f j) N := by
  rfl

private lemma iidMixtureMeasure_eq_uniformMixture {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ)
    (N : ℕ) :
    iidMixtureMeasure μ f N =
      uniformMixture (Finset.univ : Finset (Fin m)) (fun j ↦ iidDensityProduct μ (f j) N) := by
  rw [iidMixtureMeasure_def, uniformMixture_def]; simp [one_div]

/-- The uniform mixture `iidMixtureMeasure μ f N` is a probability measure whenever `1 ≤ m`,
`0 ≤ α`, and every `f j ∈ ambientDensityClass μ α β`. -/
theorem isProbabilityMeasure_iidMixtureMeasure {μ : Measure B} {α β : ℝ} (hα : 0 ≤ α)
    {m : ℕ} (hm : 1 ≤ m) {f : Fin m → B → ℝ} (hf : ∀ j, f j ∈ ambientDensityClass μ α β) (N : ℕ) :
    IsProbabilityMeasure (iidMixtureMeasure μ f N) := by
  rw [iidMixtureMeasure_eq_uniformMixture]
  exact isProbabilityMeasure_uniformMixture
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
    fun j _ ↦ isProbabilityMeasure_iidDensityProduct hα (hf j) N

/-- Full-sample mutual information
$I(\mathbf{X}; J) := \frac{1}{m} \sum_{j=1}^m D_{\mathrm{KL}}(P_{f^j}^{\otimes N} \| \bar{P}_N)$.
-/
noncomputable def mutualInfoSample {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) (N : ℕ) : ℝ :=
  (1 / (m : ℝ)) *
    ∑ j : Fin m, (klDiv (iidDensityProduct μ (f j) N) (iidMixtureMeasure μ f N)).toReal

lemma mutualInfoSample_def {m : ℕ} (μ : Measure B) (f : Fin m → B → ℝ) (N : ℕ) :
    mutualInfoSample μ f N =
      (1 / (m : ℝ)) *
        ∑ j : Fin m, (klDiv (iidDensityProduct μ (f j) N) (iidMixtureMeasure μ f N)).toReal := by
  rfl

/-- Mutual-information subadditivity for i.i.d. mixtures:
$I(\mathbf{X}; J) \le N \cdot I(X_1; J)$. -/
theorem mutualInfoSample_le_mul_mutualInfoSingle {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {m : ℕ} (hm : 1 ≤ m) {f : Fin m → B → ℝ}
    (hf : ∀ j, f j ∈ ambientDensityClass μ α β) (N : ℕ) :
    mutualInfoSample μ f N ≤ (N : ℝ) * mutualInfoSingle μ f := by
  have havg := avgDensityFin_mem_ambientDensityClass hm hf
  have hP : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      IsProbabilityMeasure (iidDensityProduct μ (f j) N) :=
    fun j _ ↦ isProbabilityMeasure_iidDensityProduct hα.le (hf j) N
  have _ : IsProbabilityMeasure (iidDensityProduct μ (avgDensityFin f) N) :=
    isProbabilityMeasure_iidDensityProduct hα.le havg N
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hkl_eq : ∀ j : Fin m,
      klDiv (iidDensityProduct μ (f j) N) (iidDensityProduct μ (avgDensityFin f) N) =
        (N : ℝ≥0∞) * klDiv (densityMeasure μ (f j)) (densityMeasure μ (avgDensityFin f)) :=
    fun j ↦ by
      have := isProbabilityMeasure_densityMeasure hα.le (hf j)
      have := isProbabilityMeasure_densityMeasure hα.le havg
      rw [iidDensityProduct_def, iidDensityProduct_def]
      exact klDiv_pi_fin_const (densityMeasure μ (f j)) (densityMeasure μ (avgDensityFin f)) N
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      klDiv (iidDensityProduct μ (f j) N) (iidDensityProduct μ (avgDensityFin f) N) ≠ ∞ :=
    fun j _ ↦ by
      rw [hkl_eq j]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
        (klDiv_densityMeasure_ne_top hα hαβ (hf j) havg)
  have hcent := avg_klDiv_uniformMixture_self_le hne hP
    (ν := iidDensityProduct μ (avgDensityFin f) N) hfin
  have htoReal : ∀ j : Fin m,
      (klDiv (iidDensityProduct μ (f j) N) (iidDensityProduct μ (avgDensityFin f) N)).toReal =
        (N : ℝ) * densityKLDiv μ (f j) (avgDensityFin f) := fun j ↦ by
    rw [hkl_eq j, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      toReal_klDiv_densityMeasure_eq hα hαβ (hf j) havg]
  rw [mutualInfoSample_def, mutualInfoSingle_def]
  have h1 : (1 / (m : ℝ)) *
      ∑ j : Fin m, (klDiv (iidDensityProduct μ (f j) N) (iidMixtureMeasure μ f N)).toReal =
      (∑ j : Fin m, (klDiv (iidDensityProduct μ (f j) N)
        (uniformMixture (Finset.univ : Finset (Fin m))
          (fun k ↦ iidDensityProduct μ (f k) N))).toReal) /
        ((Finset.univ : Finset (Fin m)).card : ℝ) := by
    simp [iidMixtureMeasure_eq_uniformMixture, div_eq_inv_mul]
  rw [h1]
  refine hcent.trans_eq ?_
  simp only [htoReal, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]; ring

/-- Fano's inequality for bounded density classes: for a `τ`-separated collection
`{f^1, ..., f^m} ⊆ F` (`2 ≤ m`, `0 < τ`), the uncorrupted minimax squared-$L_2$ risk satisfies
`(τ^2 / 4) * (1 - (I(X; J) + log 2) / log m) ≤ uncorruptedMinimaxRisk`. -/
theorem fano_inequality_density {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {m : ℕ} (hm : 2 ≤ m) {f : Fin m → B → ℝ} (hf : ∀ j, f j ∈ F)
    {τ : ℝ} (hτ : 0 < τ) (hsep : ∀ i j, i ≠ j → τ < l2Norm μ (f i - f j)) (N : ℕ) :
    ENNReal.ofReal
        ((τ ^ 2 / 4) * (1 - (mutualInfoSample μ f N + Real.log 2) / Real.log m)) ≤
      uncorruptedMinimaxRisk μ hα.le F hF N := by
  let _ : MeasurableSpace (Fin m) := ⊤
  have _ : MeasurableSingletonClass (Fin m) := ⟨fun _ ↦ trivial⟩
  let Pfin : Kernel (Fin m) (Fin N → B) :=
    Kernel.ofFunOfCountable fun j ↦ iidDensityProduct μ (f j) N
  have _ : IsMarkovKernel Pfin :=
    ⟨fun j ↦ isProbabilityMeasure_iidDensityProduct hα.le (hF (hf j)) N⟩
  let u : Fin m → L2Member μ := fun j ↦
    toL2Member μ (f j) (memLp_two_of_mem_ambientDensityClass hα.le (hF (hf j)))
  let ℓfin : Fin m → L2Member μ → ℝ≥0∞ := fun j y ↦ l2SqLoss μ (u j) y
  have hL : 0 ≤ τ ^ 2 / 4 := by positivity
  have hlossSep : IsPairwiseLossSeparated ℓfin (ENNReal.ofReal (τ ^ 2 / 4))
      ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
    rw [isPairwiseLossSeparated_iff]
    intro i _ j _ hij y
    have hdist : τ < dist (u i) (u j) := by simpa [u, dist_l2Member_eq] using hsep i j hij
    have htri : dist (u i) (u j) ≤ dist y (u i) + dist y (u j) := by
      rw [dist_comm y (u i)]; exact dist_triangle (u i) y (u j)
    have hsq_ge : ∀ r : ℝ, τ / 2 ≤ r → ENNReal.ofReal (τ ^ 2 / 4) ≤ ENNReal.ofReal (r ^ 2) :=
      fun r hr ↦ ENNReal.ofReal_le_ofReal
        ((by ring : τ ^ 2 / 4 = (τ / 2) ^ 2).trans_le (pow_le_pow_left₀ (by positivity) hr 2))
    rcases le_total (dist y (u i)) (dist y (u j)) with h | h
    · exact le_max_of_le_right (hsq_ge _ (by linarith))
    · exact le_max_of_le_left (hsq_ge _ (by linarith))
  have _ := isProbabilityMeasure_iidMixtureMeasure hα.le (by omega) (fun j ↦ hF (hf j)) N
  have hkl_fin : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      klDiv (Pfin j) (iidMixtureMeasure μ f N) ≠ ⊤ := fun j _ ↦ by
    change klDiv (iidDensityProduct μ (f j) N) (iidMixtureMeasure μ f N) ≠ ∞
    rw [iidMixtureMeasure_eq_uniformMixture]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (klDiv_uniformMixture_self_le (Finset.mem_univ j)
        fun k _ ↦ isProbabilityMeasure_iidDensityProduct hα.le (hF (hf k)) N)
  have hfano := fano_minimaxRisk_lower_bound (P := Pfin) (ℓ := ℓfin)
    (S := Finset.univ) (L := τ ^ 2 / 4) (by simpa using hm) hL hlossSep
    (fun j _ ↦ measurable_l2SqLoss μ (u j)) (iidMixtureMeasure μ f N) hkl_fin
  have havg_eq :
      (∑ j : Fin m, (klDiv (Pfin j) (iidMixtureMeasure μ f N)).toReal) /
          ((Finset.univ : Finset (Fin m)).card : ℝ) = mutualInfoSample μ f N := by
    rw [mutualInfoSample_def, Finset.card_univ, Fintype.card_fin]
    change (∑ j : Fin m, (klDiv (iidDensityProduct μ (f j) N)
        (iidMixtureMeasure μ f N)).toReal) / (m : ℝ) = _
    rw [div_eq_inv_mul, one_div]
  refine ((ENNReal.ofReal_le_ofReal ?_).trans hfano).trans ?_
  · rw [havg_eq, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (le_max_left _ 0) hL
  · rw [minimaxRisk_eq_iInf_iSup_estimatorRisk, uncorruptedMinimaxRisk_def]
    refine le_iInf₂ fun κ_est hκ ↦ (iInf₂_le κ_est hκ).trans (iSup_le fun j ↦ ?_)
    have hrisk : estimatorRisk ℓfin Pfin κ_est j =
        corruptedKernelRisk μ hα.le F hF N κ_est Kernel.id ⟨f j, hf j⟩ := by
      rw [estimatorRisk_def, corruptedKernelRisk_def]
      have hcomp : (κ_est ∘ₖ Pfin) j = (κ_est ∘ₖ Kernel.id) ∘ₘ iidDensityProduct μ (f j) N := by
        rw [Kernel.comp_apply, Kernel.comp_id]; rfl
      rw [hcomp]
    rw [hrisk]
    exact le_iSup (fun g : F ↦ corruptedKernelRisk μ hα.le F hF N κ_est Kernel.id g) ⟨f j, hf j⟩

end FanoLowerBound

/-! ### 2. General Local-Metric-Entropy Minimax Lower Bound -/

section LocalEntropyLowerBound

variable {B : Type*} [MeasurableSpace B]

/-- General local-metric-entropy minimax lower bound: if `0 < α ≤ β`, `0 < c`, `0 < τ`, and
$2 N \tau^2 / \alpha + 2 \log 2 < \log \mathcal{M}_{\mathcal{F}}^{\mathrm{loc}}(\tau, c)$,
then $\tau^2 / (8 c^2)$ lower-bounds `uncorruptedMinimaxRisk`. -/
theorem minimax_lower_bound_general {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (N : ℕ)
    (hent : (((2 * (N : ℝ) * τ ^ 2 / α + 2 * Real.log 2) : ℝ) : EReal) <
      localMetricEntropy μ F τ c) :
    ENNReal.ofReal (τ ^ 2 / (8 * c ^ 2)) ≤ uncorruptedMinimaxRisk μ hα.le F hF N := by
  rw [localMetricEntropy_def, coe_lt_enatLog_iff] at hent
  obtain ⟨m, hm1, hm_le, hm_log⟩ := hent
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2log2_lt : 2 * Real.log 2 < Real.log (m : ℝ) := by
    have : 0 ≤ 2 * (N : ℝ) * τ ^ 2 / α := by positivity
    linarith
  have hm_ge2 : 2 ≤ m := by
    by_contra! hm_lt
    obtain rfl : m = 1 := by omega
    simp only [Nat.cast_one, Real.log_one] at h2log2_lt; linarith
  have hm_sub_lt : ((m - 1 : ℕ) : ℕ∞) < localPackingNumber μ F τ c :=
    (by exact_mod_cast (by omega : m - 1 < m) : ((m - 1 : ℕ) : ℕ∞) < (m : ℕ∞)).trans_le hm_le
  rw [localPackingNumber_def, lt_iSup_iff] at hm_sub_lt
  obtain ⟨θ, hθ_lt⟩ := hm_sub_lt
  rw [lt_iSup_iff] at hθ_lt; obtain ⟨hθF, hpack_lt⟩ := hθ_lt
  rw [l2PackingNumber_def, Metric.packingNumber, lt_iSup_iff] at hpack_lt
  obtain ⟨S, hS_lt⟩ := hpack_lt
  rw [lt_iSup_iff] at hS_lt; obtain ⟨hS_sub, hS_lt2⟩ := hS_lt
  rw [lt_iSup_iff] at hS_lt2; obtain ⟨hS_sep, hS_card⟩ := hS_lt2
  have hm_le_card : (m : ℕ∞) ≤ S.encard := by
    cases hcard : S.encard with
    | top => exact le_top
    | coe k =>
      rw [hcard] at hS_card
      exact_mod_cast (by have := ENat.natCast_lt_natCast.mp hS_card; omega : m ≤ k)
  obtain ⟨T, hTS, hTcard⟩ := Set.exists_subset_encard_eq hm_le_card
  have _ : Fintype T := (Set.finite_of_encard_eq_coe hTcard).fintype
  have hTncard : Fintype.card T = m := by
    have h1 : (T.toFinset.card : ℕ∞) = T.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    rw [hTcard] at h1; simpa [Set.toFinset_card] using ENat.natCast_inj.mp h1
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq hTncard).symm
  let f : Fin m → B → ℝ := fun j ↦ (e j).1.toFun
  have hf_mem : ∀ j : Fin m, f j ∈ F := fun j ↦ (hS_sub (hTS (e j).2)).1
  have hf_ball : ∀ j : Fin m, l2Norm μ (f j - θ) ≤ τ := fun j ↦ (hS_sub (hTS (e j).2)).2
  have hf_sep : ∀ i j : Fin m, i ≠ j → τ / c < l2Norm μ (f i - f j) := fun i j hij ↦ by
    have hsep := hS_sep (hTS (e i).2) (hTS (e j).2) fun h ↦ hij (e.injective (Subtype.ext h))
    change ((τ / c).toNNReal : ℝ≥0∞) < edist (e i).1 (e j).1 at hsep
    rw [edist_dist, ENNReal.ofReal_eq_coe_nnreal dist_nonneg, ENNReal.coe_lt_coe,
      ← NNReal.coe_lt_coe, NNReal.coe_mk, Real.coe_toNNReal _ (div_nonneg hτ.le hc.le)] at hsep
    simpa [f, dist_l2Member_eq] using hsep
  have havg_kl : mutualInfoSingle μ f ≤ τ ^ 2 / α := by
    have havg_mem := avgDensityFin_mem_ambientDensityClass hm1 fun j ↦ hF (hf_mem j)
    have hP : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        IsProbabilityMeasure (densityMeasure μ (f j)) :=
      fun j _ ↦ isProbabilityMeasure_densityMeasure hα.le (hF (hf_mem j))
    have _ := isProbabilityMeasure_densityMeasure hα.le (hF hθF)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
    have hmix_eq :
        uniformMixture (Finset.univ : Finset (Fin m)) (fun j ↦ densityMeasure μ (f j)) =
          densityMeasure μ (avgDensityFin f) := by
      ext A hA
      rw [uniformMixture_apply, densityMeasure_def, withDensity_apply _ hA]
      simp only [Finset.card_univ, Fintype.card_fin]
      simp_rw [show ∀ j : Fin m, densityMeasure μ (f j) A = ∫⁻ x in A, ENNReal.ofReal (f j x) ∂μ
        from fun j ↦ by rw [densityMeasure_def, withDensity_apply _ hA]]
      rw [← lintegral_finset_sum_aux Finset.univ fun j _ ↦ (hF (hf_mem j)).1.ennreal_ofReal,
        ← lintegral_const_mul' ((m : ℝ≥0∞)⁻¹) _ (ENNReal.inv_ne_top.mpr (by positivity))]
      refine setLIntegral_congr_fun hA fun x _ ↦ ?_
      rw [avgDensityFin_apply, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hα.le.trans ((hF (hf_mem j)).2.1 x).1]
      congr 1
      rw [one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast (by omega : 0 < m)),
        ENNReal.ofReal_natCast]
    have hcent := avg_klDiv_uniformMixture_self_le hne hP (ν := densityMeasure μ θ)
      fun j _ ↦ klDiv_densityMeasure_ne_top hα hαβ (hF (hf_mem j)) (hF hθF)
    rw [hmix_eq] at hcent
    have hlhs : mutualInfoSingle μ f =
        (∑ j : Fin m,
          (klDiv (densityMeasure μ (f j)) (densityMeasure μ (avgDensityFin f))).toReal) /
          ((Finset.univ : Finset (Fin m)).card : ℝ) := by
      rw [mutualInfoSingle_def, Finset.card_univ, Fintype.card_fin, one_div, div_eq_inv_mul]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦
        (toReal_klDiv_densityMeasure_eq hα hαβ (hF (hf_mem j)) havg_mem).symm)
    rw [hlhs]
    refine hcent.trans ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [Finset.card_univ, Fintype.card_fin, div_le_iff₀ hm_pos]
    calc
      ∑ j : Fin m, (klDiv (densityMeasure μ (f j)) (densityMeasure μ θ)).toReal
          = ∑ j : Fin m, densityKLDiv μ (f j) θ := Finset.sum_congr rfl fun j _ ↦
            toReal_klDiv_densityMeasure_eq hα hαβ (hF (hf_mem j)) (hF hθF)
      _ ≤ ∑ j : Fin m, (1 / α) * l2Norm μ (f j - θ) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ kl_l2_upper hα hαβ (hF (hf_mem j)) (hF hθF)
      _ ≤ ∑ _j : Fin m, τ ^ 2 / α := Finset.sum_le_sum fun j _ ↦
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (l2Norm_nonneg _ _) (hf_ball j) 2) (by positivity)).trans_eq
              (by ring)
      _ = τ ^ 2 / α * (m : ℝ) := by simp [mul_comm]
  have hI_le : mutualInfoSample μ f N ≤ (N : ℝ) * τ ^ 2 / α :=
    ((mutualInfoSample_le_mul_mutualInfoSingle hα hαβ hm1 (fun j ↦ hF (hf_mem j)) N).trans
      (mul_le_mul_of_nonneg_left havg_kl (Nat.cast_nonneg N))).trans_eq (by ring)
  have hlogm_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hfrac : (mutualInfoSample μ f N + Real.log 2) / Real.log (m : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hlogm_pos]
    linarith [show 2 * (N : ℝ) * τ ^ 2 / α = 2 * ((N : ℝ) * τ ^ 2 / α) by ring]
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (fano_inequality_density hα hF hm_ge2 hf_mem (div_pos hτ hc) hf_sep N)
  exact (by ring : τ ^ 2 / (8 * c ^ 2) = ((τ / c) ^ 2 / 4) * (1 / 2)).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Deterministic-corruption lift of `minimax_lower_bound_general`. -/
theorem minimax_lower_bound_general_det {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {c τ ε : ℝ} (hc : 0 < c) (hτ : 0 < τ) (N : ℕ)
    (hent : (((2 * (N : ℝ) * τ ^ 2 / α + 2 * Real.log 2) : ℝ) : EReal) <
      localMetricEntropy μ F τ c) :
    ENNReal.ofReal (τ ^ 2 / (8 * c ^ 2)) ≤ robustMinimaxRiskDet μ hα.le F hF N ε :=
  (minimax_lower_bound_general hα hαβ hF hc hτ N hent).trans
    (uncorruptedMinimaxRisk_le_robustMinimaxRiskDet μ hα.le F hF N ε)

end LocalEntropyLowerBound

/-! ### 3. Adversarial Corruption Lower Bound and Modulus Estimates -/

section CorruptionLowerBound

variable {B : Type*} [MeasurableSpace B]

private lemma probTvDist_ambient_eq {μ : Measure B} [IsProbabilityMeasure μ] {α β : ℝ}
    (hα : 0 ≤ α) {f g : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    (hg : g ∈ ambientDensityClass μ α β) :
    probTvDist (densityMeasure μ f) (densityMeasure μ g) = (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂μ :=
  probTvDist_densityMeasure_eq hf.1 hg.1 (fun x ↦ hα.trans (hf.2.1 x).1)
    (fun x ↦ hα.trans (hg.2.1 x).1) (integrable_of_integral_eq_one hf.2.2)
    (integrable_of_integral_eq_one hg.2.2)

private lemma l2Norm_sq_le_sub_mul_l1 {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f₁ f₂ : B → ℝ}
    (hf₁ : f₁ ∈ ambientDensityClass μ α β) (hf₂ : f₂ ∈ ambientDensityClass μ α β) :
    l2Norm μ (f₁ - f₂) ^ 2 ≤ (β - α) * ∫ x, |f₁ x - f₂ x| ∂μ := by
  rw [l2Norm_sq, ← integral_const_mul]
  refine integral_mono
    ((memLp_two_of_mem_ambientDensityClass hα hf₁).sub
      (memLp_two_of_mem_ambientDensityClass hα hf₂)).integrable_sq
    (((integrable_of_integral_eq_one hf₁.2.2).sub
      (integrable_of_integral_eq_one hf₂.2.2)).abs.const_mul (β - α)) fun x ↦ ?_
  have hx : |f₁ x - f₂ x| ≤ β - α :=
    abs_le.mpr ⟨by linarith [(hf₁.2.1 x).1, (hf₂.2.1 x).2],
      by linarith [(hf₁.2.1 x).2, (hf₂.2.1 x).1]⟩
  simp only [Pi.sub_apply]; rw [← sq_abs (f₁ x - f₂ x), sq]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- Upper bound on the TV-$L_2$ modulus: for `F ⊆ ambientDensityClass μ α β` with `0 ≤ α ≤ β`,
`1 ≤ N`, and `0 ≤ ε ≤ 1 / 3`, `xiEpsilon μ F N ε ≤ 3 * (β - α) * ε`. -/
theorem xiEpsilon_le_three_mul_sub_mul {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3) :
    xiEpsilon μ F N ε ≤ 3 * (β - α) * ε := by
  let ε' := ε - 1 / (N : ℝ)
  set S := {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
    probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤ ε' / (1 - ε') ∧
      r = l2Norm μ (f₁ - f₂) ^ 2}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · rw [xiEpsilon_def]; change sSup S ≤ 3 * (β - α) * ε; rw [hS, Real.sSup_empty]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hαβ)) hε0
  · refine csSup_le hSne ?_
    rintro _ ⟨f₁, hf₁, f₂, hf₂, htv, rfl⟩
    rw [probTvDist_ambient_eq hα (hF hf₁) (hF hf₂)] at htv
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hε'_le : ε' ≤ ε := by dsimp [ε']; linarith [one_div_pos.mpr hNpos]
    have htv' : (1 / 2 : ℝ) * ∫ x, |f₁ x - f₂ x| ∂μ ≤ (3 / 2 : ℝ) * ε :=
      htv.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    nlinarith [l2Norm_sq_le_sub_mul_l1 hα (hF hf₁) (hF hf₂), sub_nonneg.mpr hαβ]

/-- Lower bound on the TV-$L_2$ modulus: on a star-shaped class `F ⊆ ambientDensityClass μ α β`
(`0 ≤ α ≤ β`), whenever `k / N ≤ ε ≤ 1 / 3` (`7 < k`, `1 ≤ N`) and
`ε ≤ (1 / (4 * max 1 (2 * (β - α)))) * max (tvDiam μ F) (l2Diam μ F ^ 2)`, we have
`(144 / 49) * ε ^ 2 ≤ xiEpsilon μ F N ε`. -/
theorem eps_sq_le_xiEpsilon {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} (hN : 1 ≤ N) {k ε : ℝ} (hk : 7 < k)
    (hεk : k / (N : ℝ) ≤ ε) (hε : ε ≤ 1 / 3)
    (hsmall : ε ≤ (1 / (4 * max 1 (2 * (β - α)))) * max (tvDiam μ F) (l2Diam μ F ^ 2)) :
    (144 / 49 : ℝ) * ε ^ 2 ≤ xiEpsilon μ F N ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos (by linarith) hNpos) hεk
  let ε' : ℝ := ε - 1 / (N : ℝ)
  have h1N_le : 1 / (N : ℝ) ≤ ε / 7 := by
    rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 7)]
    linarith [(div_le_iff₀ hNpos).mp hεk]
  have hε'_ge : (6 / 7 : ℝ) * ε ≤ ε' := by dsimp [ε']; linarith
  have hε'_lt1 : ε' < 1 := by dsimp [ε']; linarith [one_div_pos.mpr hNpos]
  have hratio_ge : (6 / 7 : ℝ) * ε ≤ ε' / (1 - ε') :=
    (le_div_iff₀ (sub_pos.mpr hε'_lt1)).mpr (by nlinarith)
  have hmax_pos : (0 : ℝ) < max 1 (2 * (β - α)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have htv_diam_ge : 4 * ε ≤ tvDiam μ F := by
    have h1 : 1 ≤ max 1 (2 * (β - α)) := le_max_left 1 (2 * (β - α))
    have h2 : 2 * (β - α) ≤ max 1 (2 * (β - α)) := le_max_right 1 (2 * (β - α))
    have hdiam_le : max (tvDiam μ F) (l2Diam μ F ^ 2) ≤ max 1 (2 * (β - α)) * tvDiam μ F :=
      max_le (by simpa using mul_le_mul_of_nonneg_right h1 (tvDiam_nonneg μ F))
        ((l2Diam_sq_le_two_mul_sub_mul_tvDiam hα hαβ hF).trans
          (mul_le_mul_of_nonneg_right h2 (tvDiam_nonneg μ F)))
    have hne : (4 * max 1 (2 * (β - α))) ≠ 0 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 4 * max 1 (2 * (β - α)))
    rw [show 4 * max 1 (2 * (β - α)) *
        (1 / (4 * max 1 (2 * (β - α))) * max (tvDiam μ F) (l2Diam μ F ^ 2)) =
        max (tvDiam μ F) (l2Diam μ F ^ 2) by field_simp [hne]] at hmul
    exact le_of_mul_le_mul_left (by nlinarith [hmul, hdiam_le]) hmax_pos
  have hS_ne : {r : ℝ | ∃ f₁ ∈ F, ∃ f₂ ∈ F,
      r = probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂)}.Nonempty :=
    ⟨0, f₀, hf₀, f₀, hf₀, by simp⟩
  obtain ⟨_, ⟨g₁, hg₁, g₂, hg₂, rfl⟩, hgt⟩ :=
    exists_lt_of_lt_csSup hS_ne (by linarith : 2 * ε < tvDiam μ F)
  have _ := isProbabilityMeasure_densityMeasure hα (hF hf₀)
  have _ := isProbabilityMeasure_densityMeasure hα (hF hg₁)
  have _ := isProbabilityMeasure_densityMeasure hα (hF hg₂)
  have htri : probTvDist (densityMeasure μ g₁) (densityMeasure μ g₂) ≤
      probTvDist (densityMeasure μ g₁) (densityMeasure μ f₀) +
        probTvDist (densityMeasure μ g₂) (densityMeasure μ f₀) := by
    simpa [probTvDist_comm (densityMeasure μ f₀) (densityMeasure μ g₂)] using
      probTvDist_triangle (densityMeasure μ g₁) (densityMeasure μ f₀) (densityMeasure μ g₂)
  obtain ⟨g, hgF, hg_gt⟩ :
      ∃ g ∈ F, ε < probTvDist (densityMeasure μ g) (densityMeasure μ f₀) := by
    by_cases h1 : ε < probTvDist (densityMeasure μ g₁) (densityMeasure μ f₀)
    · exact ⟨g₁, hg₁, h1⟩
    · exact ⟨g₂, hg₂, by linarith⟩
  let d : ℝ := probTvDist (densityMeasure μ g) (densityMeasure μ f₀)
  have hd_pos : 0 < d := lt_trans hε_pos hg_gt
  let t : ℝ := ((6 / 7 : ℝ) * ε) / d
  have ht0 : 0 < t := div_pos (by positivity) hd_pos
  have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
  let f₁ : B → ℝ := (1 - t) • f₀ + t • g
  have hf₁F : f₁ ∈ F := hstar hgF (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  have htv_f₁ : probTvDist (densityMeasure μ f₁) (densityMeasure μ f₀) = (6 / 7 : ℝ) * ε := by
    rw [probTvDist_ambient_eq hα (hF hf₁F) (hF hf₀)]
    have hpt : ∀ x, |f₁ x - f₀ x| = t * |g x - f₀ x| := fun x ↦ by
      rw [show f₁ x - f₀ x = t * (g x - f₀ x) by dsimp [f₁]; ring, abs_mul, abs_of_pos ht0]
    simp_rw [hpt]; rw [integral_const_mul]
    rw [show (1 / 2 : ℝ) * (t * ∫ x, |g x - f₀ x| ∂μ) = t * d by
      rw [show d = _ from probTvDist_ambient_eq hα (hF hgF) (hF hf₀)]; ring]
    exact div_mul_cancel₀ _ hd_pos.ne'
  have hl2_ge : (12 / 7 : ℝ) * ε ≤ l2Norm μ (f₁ - f₀) := by
    linarith [probTvDist_densityMeasure_le_half_l2Norm hα (hF hf₁F) (hF hf₀), htv_f₁]
  have hsq : (144 / 49 : ℝ) * ε ^ 2 ≤ l2Norm μ (f₁ - f₀) ^ 2 :=
    (by ring : (144 / 49 : ℝ) * ε ^ 2 = ((12 / 7 : ℝ) * ε) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) hl2_ge 2)
  exact hsq.trans (le_csSup (bddAbove_xiEpsilon_set hF N ε)
    ⟨f₁, hf₁F, f₀, hf₀, htv_f₁.le.trans hratio_ge, rfl⟩)

/-- Explicit universal constant
$\frac{1}{128}\bigl(1 - \frac{e^{-9/10}}{1 - e^{-9/10}}\bigr) > 0$ in the corruption lower bound. -/
noncomputable def corruptLowerConst : ℝ :=
  (1 / 128 : ℝ) * (1 - Real.exp (-9 / 10) / (1 - Real.exp (-9 / 10)))

lemma corruptLowerConst_def :
    corruptLowerConst =
      (1 / 128 : ℝ) * (1 - Real.exp (-9 / 10) / (1 - Real.exp (-9 / 10))) := by rfl

private lemma exp_neg_nine_tenths_lt_half : Real.exp (-9 / 10 : ℝ) < 1 / 2 := by
  have hlog2 : Real.log 2 < 9 / 10 := by linarith [Real.log_two_lt_d9]
  have h1 : (2 : ℝ) < Real.exp (9 / 10 : ℝ) :=
    (Real.exp_log zero_lt_two).symm.trans_lt (Real.exp_lt_exp.mpr hlog2)
  rw [show Real.exp (-9 / 10 : ℝ) = (Real.exp (9 / 10 : ℝ))⁻¹ by
    rw [show (-9 / 10 : ℝ) = -(9 / 10 : ℝ) by ring, Real.exp_neg], one_div]
  exact inv_strictAnti₀ zero_lt_two h1

/-- Positivity of the explicit corruption lower-bound constant `corruptLowerConst`. -/
theorem corruptLowerConst_pos : 0 < corruptLowerConst := by
  rw [corruptLowerConst_def]
  have hlt := exp_neg_nine_tenths_lt_half
  have hdiv : Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  have hsub : 0 < 1 - Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ)) := by linarith
  positivity

private lemma three_tenths_mul_lt_binaryKLDiv {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 3) :
    (3 / 10 : ℝ) * x < binaryKLDiv (2 * x) x := by
  rw [binaryKLDiv_def, mul_div_cancel_right₀ 2 hx0.ne']
  have h1x : 0 < 1 - x := by linarith
  have h12x : 0 < 1 - 2 * x := by linarith
  let u : ℝ := x / (1 - x)
  have hu0 : 0 < u := div_pos hx0 h1x
  have hu_le : u ≤ 1 / 2 := (div_le_iff₀ h1x).mpr (by linarith)
  have h1u : 1 - u = (1 - 2 * x) / (1 - x) := by dsimp [u]; field_simp [h1x.ne']; ring
  have hlog_ge : -u - u ^ 2 ≤ Real.log (1 - u) := by
    let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) + t + t ^ 2
    have hcont : ContinuousOn g (Set.Icc 0 u) :=
      ((continuousOn_const.sub continuousOn_id).log fun t ht ↦ by
        change 1 - t ≠ 0; linarith [ht.2, hu_le]).add continuousOn_id |>.add (continuousOn_pow 2)
    have hderiv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := fun t ht ↦ by
      have h1t : 1 - t ≠ 0 := by linarith [ht.2, hu_le]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      have htot := ((hd1.log h1t).add (hasDerivAt_id' t)).add (by simpa using hasDerivAt_pow 2 t)
      exact (by field_simp [h1t]; ring : (-1) / (1 - t) + 1 + 2 * t = t * (1 - 2 * t) / (1 - t)) ▸
        htot
    have hdiff : DifferentiableOn ℝ g (interior (Set.Icc 0 u)) := fun t ht ↦
      (hderiv t (by simpa [interior_Icc] using ht)).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn g (Set.Icc 0 u) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont hdiff fun t ht ↦ by
        have ht' : t ∈ Set.Ioo 0 u := by simpa [interior_Icc] using ht
        rw [(hderiv t ht').deriv]
        exact div_nonneg (mul_nonneg ht'.1.le (by linarith [ht'.2, hu_le]))
          (by linarith [ht'.2, hu_le])
    have h0u := hmono (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0.le
    simp only [g, sub_zero, Real.log_one, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0u
    linarith
  rw [← h1u]
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbound := mul_le_mul_of_nonneg_left hlog_ge h12x.le
  have hpoly : (3 / 10 : ℝ) * x < 2 * x * Real.log 2 + (1 - 2 * x) * (-u - u ^ 2) := by
    rw [show (1 - 2 * x) * (-u - u ^ 2) = -x * (1 - 2 * x) / (1 - x) ^ 2 by
      dsimp [u]; field_simp [h1x.ne']; ring]
    have hpos_sq : 0 < (1 - x) ^ 2 := sq_pos_of_pos h1x
    have h2 : 0 < (2 * (693 / 1000 : ℝ) - 3 / 10) * (1 - x) ^ 2 - (1 - 2 * x) := by
      have hxsq : x ^ 2 ≤ x / 3 := by nlinarith
      nlinarith
    have hdiv : x * (1 - 2 * x) / (1 - x) ^ 2 < (2 * (693 / 1000 : ℝ) - 3 / 10) * x := by
      rw [div_lt_iff₀ hpos_sq]
      nlinarith [mul_pos hx0 h2]
    have h4 : 2 * x * (693 / 1000 : ℝ) < 2 * x * Real.log 2 := by nlinarith
    rw [show -x * (1 - 2 * x) / (1 - x) ^ 2 = -(x * (1 - 2 * x) / (1 - x) ^ 2) by ring]
    linarith [hdiv, h4]
  linarith

private lemma bernoulli_pi_tail_le_exp_neg_nine_tenths {N : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 3) (hNp : (3 : ℝ) < (N : ℝ) * (p : ℝ)) :
    let ν : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
    ν.real {ω : Fin N → ℕ | 2 * (p : ℝ) * (N : ℝ) < ∑ i : Fin N, (ω i : ℝ)} ≤
      Real.exp (-9 / 10 : ℝ) := by
  intro ν
  let X : Fin N → (Fin N → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ)
  have hindep : iIndepFun X ν := by
    simpa [X, ν, Function.comp_def] using (iIndepFun_eval_pi_bernoulliMeasure (Fin N) p).comp
      (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin N)), AEMeasurable (X i) ν := fun i _ ↦
    (TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin N ↦ p) i).aemeasurable
  have hbdd : ∀ i ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂ν, X i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i _ ↦ by
      have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin N ↦ p) i
      change ∀ᵐ ω ∂ν, ((ω i : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      have hprob : (ν.map fun ω ↦ (ω i : ℝ)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
        rw [hlaw.map_eq, bernoulliMeasure_def, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
          Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl]
        simp
      have hmem : ∀ᵐ x ∂(ν.map fun ω ↦ (ω i : ℝ)), x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hprob
      exact ae_of_ae_map ((Measurable.of_discrete.comp (measurable_pi_apply i)).aemeasurable) hmem
  have hmean : ∑ i ∈ (Finset.univ : Finset (Fin N)), ∫ ω, X i ω ∂ν ≤
      ((Finset.univ : Finset (Fin N)).card : ℝ) * (p : ℝ) := by
    have hterm : ∀ i : Fin N, ∫ ω, X i ω ∂ν = (p : ℝ) := fun i ↦ by
      have hlaw := TauCeti.Probability.hasLaw_cast_eval_bernoulliMeasure (fun _ : Fin N ↦ p) i
      simpa [X, Function.id_def] using
        TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hlaw
    simp [hterm]
  have hch := hindep.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
    (s := Finset.univ) (p := (p : ℝ)) (q := 2 * (p : ℝ))
    hmeas hbdd hp0 (by linarith) hmean (by linarith) (by linarith)
  have hsub : {ω : Fin N → ℕ | 2 * (p : ℝ) * (N : ℝ) < ∑ i : Fin N, (ω i : ℝ)} ⊆
      {ω : Fin N → ℕ | (2 * (p : ℝ)) * ((Finset.univ : Finset (Fin N)).card : ℝ) ≤
        ∑ i ∈ (Finset.univ : Finset (Fin N)), X i ω} :=
    fun ω hω ↦ by simpa [X, Finset.card_univ, Fintype.card_fin] using hω.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    by_contra! hle
    rw [le_antisymm hle (Nat.cast_nonneg N), zero_mul] at hNp; linarith
  have hexp : -((Finset.univ : Finset (Fin N)).card : ℝ) *
      binaryKLDiv (2 * (p : ℝ)) (p : ℝ) ≤ -9 / 10 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    linarith [mul_le_mul_of_nonneg_left (three_tenths_mul_lt_binaryKLDiv hp0 hp1).le hNpos.le]
  exact (measureReal_mono hsub).trans (hch.trans (Real.exp_le_exp.mpr hexp))

private lemma map_corruptCoord_eq_mixture {μ : Measure B} {p : unitInterval}
    {f q : B → ℝ} (hq : Measurable q) (hf0 : ∀ x, 0 ≤ f x) (hq0 : ∀ x, 0 ≤ q x)
    (hPf : IsProbabilityMeasure (densityMeasure μ f))
    (hPq : IsProbabilityMeasure (densityMeasure μ q)) :
    (Ber((1 : ℕ), 0, p).prod ((densityMeasure μ q).prod (densityMeasure μ f))).map
        (fun t : ℕ × B × B ↦ if t.1 = 1 then t.2.1 else t.2.2) =
      densityMeasure μ ((1 - (p : ℝ)) • f + (p : ℝ) • q) := by
  let P := densityMeasure μ f
  let Q := densityMeasure μ q
  let φ : ℕ × B × B → B := fun t ↦ if t.1 = 1 then t.2.1 else t.2.2
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hφ hA, Measure.prod_apply (hφ hA)]
  have hinner : ∀ n : ℕ,
      (Q.prod P) (Prod.mk n ⁻¹' (φ ⁻¹' A)) = if n = 1 then Q A else P A := fun n ↦ by
    by_cases hn : n = 1
    · have hpre : Prod.mk n ⁻¹' (φ ⁻¹' A) = A ×ˢ Set.univ := by ext ⟨z, x⟩; simp [φ, hn]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hn).elim), hpre, Measure.prod_prod, measure_univ,
        mul_one]
    · have hpre : Prod.mk n ⁻¹' (φ ⁻¹' A) = Set.univ ×ˢ A := by ext ⟨z, x⟩; simp [φ, hn]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), hpre, Measure.prod_prod, measure_univ,
        one_mul]
  rw [lintegral_congr hinner, bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
  simp only [↓reduceIte, zero_ne_one]
  rw [densityMeasure_def, withDensity_apply _ hA,
    show Q A = ∫⁻ x in A, ENNReal.ofReal (q x) ∂μ by
      change densityMeasure μ q A = _; rw [densityMeasure_def, withDensity_apply _ hA],
    show P A = ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ by
      change densityMeasure μ f A = _; rw [densityMeasure_def, withDensity_apply _ hA]]
  change (unitInterval.toNNReal p : ℝ≥0∞) * ∫⁻ x in A, ENNReal.ofReal (q x) ∂μ +
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) * ∫⁻ x in A, ENNReal.ofReal (f x) ∂μ = _
  rw [← lintegral_const_mul' (unitInterval.toNNReal p : ℝ≥0∞) _ ENNReal.coe_ne_top,
    ← lintegral_const_mul' (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) _
      ENNReal.coe_ne_top,
    ← lintegral_add_left (hq.ennreal_ofReal.const_mul _)]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have h1p0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_add (mul_nonneg h1p0 (hf0 x)) (mul_nonneg hp0 (hq0 x)),
    ENNReal.ofReal_mul h1p0, ENNReal.ofReal_mul hp0, add_comm (ENNReal.ofReal (1 - (p : ℝ)) * _)]
  congr 2
  · rw [ENNReal.ofReal_eq_coe_nnreal hp0]; congr 1
  · rw [ENNReal.ofReal_eq_coe_nnreal h1p0]; congr 1

private lemma map_corruptVec_eq_iidMixture {μ : Measure B} {N : ℕ} {p : unitInterval}
    {f q : B → ℝ} (hq : Measurable q) (hf0 : ∀ x, 0 ≤ f x) (hq0 : ∀ x, 0 ≤ q x)
    (hPf : IsProbabilityMeasure (densityMeasure μ f))
    (hPq : IsProbabilityMeasure (densityMeasure μ q)) :
    let νB : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
    let νQ : Measure (Fin N → B) := iidDensityProduct μ q N
    let νP : Measure (Fin N → B) := iidDensityProduct μ f N
    (νB.prod (νQ.prod νP)).map
        (fun t : (Fin N → ℕ) × (Fin N → B) × (Fin N → B) ↦
          fun i : Fin N ↦ if t.1 i = 1 then t.2.1 i else t.2.2 i) =
      iidDensityProduct μ ((1 - (p : ℝ)) • f + (p : ℝ) • q) N := by
  intro νB νQ νP
  let μ0 : Measure (ℕ × B × B) :=
    Ber((1 : ℕ), 0, p).prod ((densityMeasure μ q).prod (densityMeasure μ f))
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow B B (Fin N)
  let e2 := MeasurableEquiv.arrowProdEquivProdArrow ℕ (B × B) (Fin N)
  let e := e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e1)
  have hmp1 := measurePreserving_arrowProdEquivProdArrow B B (Fin N)
    (fun _ ↦ densityMeasure μ q) (fun _ ↦ densityMeasure μ f)
  have hmp2 := measurePreserving_arrowProdEquivProdArrow ℕ (B × B) (Fin N)
    (fun _ ↦ Ber((1 : ℕ), 0, p)) (fun _ ↦ (densityMeasure μ q).prod (densityMeasure μ f))
  have hmpe : MeasurePreserving e (Measure.pi fun _ : Fin N ↦ μ0) (νB.prod (νQ.prod νP)) :=
    ((MeasurePreserving.id νB).prod hmp1).comp hmp2
  let ψ : (Fin N → ℕ) × (Fin N → B) × (Fin N → B) → (Fin N → B) :=
    fun t i ↦ if t.1 i = 1 then t.2.1 i else t.2.2 i
  have hψ : Measurable ψ := Measurable.of_eval fun i ↦
    Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  let φ : ℕ × B × B → B := fun t ↦ if t.1 = 1 then t.2.1 else t.2.2
  have hφ : Measurable φ :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  rw [← hmpe.map_eq, Measure.map_map hψ e.measurable, show ψ ∘ e = fun w i ↦ φ (w i) from rfl,
    Measure.pi_map_pi fun _ ↦ hφ.aemeasurable, iidDensityProduct_def]
  exact congrArg Measure.pi (funext fun _ ↦
    map_corruptCoord_eq_mixture (p := p) hq hf0 hq0 hPf hPq)

private lemma exists_matching_corrupt_densities {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f₁ f₂ : B → ℝ}
    (hf₁ : f₁ ∈ ambientDensityClass μ α β) (hf₂ : f₂ ∈ ambientDensityClass μ α β)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ht_pos : 0 < probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂))
    (ht_le : probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤ p / (1 - p)) :
    ∃ q₁ q₂ : B → ℝ,
      Measurable q₁ ∧ Measurable q₂ ∧ (∀ x, 0 ≤ q₁ x) ∧ (∀ x, 0 ≤ q₂ x) ∧
      IsProbabilityMeasure (densityMeasure μ q₁) ∧ IsProbabilityMeasure (densityMeasure μ q₂) ∧
      (1 - p) • f₁ + p • q₁ = (1 - p) • f₂ + p • q₂ := by
  let t : ℝ := probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂)
  have hfi₁ := integrable_of_integral_eq_one hf₁.2.2
  have hfi₂ := integrable_of_integral_eq_one hf₂.2.2
  have ht_eq : t = (1 / 2 : ℝ) * ∫ x, |f₁ x - f₂ x| ∂μ := probTvDist_ambient_eq hα hf₁ hf₂
  have hpos_int : Integrable (fun x ↦ max (f₂ x - f₁ x) 0) μ :=
    (hfi₂.sub hfi₁).sup (integrable_const 0)
  have hneg_int : Integrable (fun x ↦ max (f₁ x - f₂ x) 0) μ :=
    (hfi₁.sub hfi₂).sup (integrable_const 0)
  have hsum_abs : ∀ x, max (f₂ x - f₁ x) 0 + max (f₁ x - f₂ x) 0 = |f₁ x - f₂ x| := fun x ↦ by
    rcases le_total (f₁ x) (f₂ x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have hsub_id : ∀ x, max (f₂ x - f₁ x) 0 - max (f₁ x - f₂ x) 0 = f₂ x - f₁ x := fun x ↦ by
    rcases le_total (f₁ x) (f₂ x) with h | h
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  have hI_sum : (∫ x, max (f₂ x - f₁ x) 0 ∂μ) + (∫ x, max (f₁ x - f₂ x) 0 ∂μ) = 2 * t := by
    rw [← integral_add hpos_int hneg_int]; simp_rw [hsum_abs]; linarith [ht_eq]
  have hI_sub : (∫ x, max (f₂ x - f₁ x) 0 ∂μ) - (∫ x, max (f₁ x - f₂ x) 0 ∂μ) = 0 := by
    rw [← integral_sub hpos_int hneg_int]; simp_rw [hsub_id]
    rw [integral_sub hfi₂ hfi₁, hf₂.2.2, hf₁.2.2, sub_self]
  let lam : ℝ := (1 - p) * t / p
  have hlam0 : 0 ≤ lam := div_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le) ht_pos.le) hp0.le
  have hlam1 : lam ≤ 1 :=
    (div_le_one hp0).mpr (by linarith [(le_div_iff₀ (sub_pos.mpr hp1)).mp ht_le])
  have hmk_prob : ∀ {h : B → ℝ}, Measurable h → Integrable h μ → (∀ x, 0 ≤ h x) →
      ∫ x, h x ∂μ = t →
      let q := fun x ↦ lam * (h x / t) + (1 - lam) * f₁ x
      Measurable q ∧ (∀ x, 0 ≤ q x) ∧ IsProbabilityMeasure (densityMeasure μ q) := by
    intro h hhm hhi hh0 hht q
    have hq_nn : ∀ x, 0 ≤ q x := fun x ↦
      add_nonneg (mul_nonneg hlam0 (div_nonneg (hh0 x) ht_pos.le))
        (mul_nonneg (sub_nonneg.mpr hlam1) (hα.trans (hf₁.2.1 x).1))
    have hq_int : Integrable q μ := ((hhi.div_const t).const_mul lam).add (hfi₁.const_mul (1 - lam))
    have hq_one : ∫ x, q x ∂μ = 1 := by
      dsimp [q]
      rw [integral_add ((hhi.div_const t).const_mul lam) (hfi₁.const_mul (1 - lam)),
        integral_const_mul, integral_div, hht, div_self ht_pos.ne', integral_const_mul, hf₁.2.2]
      ring
    exact ⟨(measurable_const.mul (hhm.div_const t)).add (measurable_const.mul hf₁.1), hq_nn,
      ⟨by rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ hq_nn), hq_one,
        ENNReal.ofReal_one]⟩⟩
  have hpos_one : ∫ x, max (f₂ x - f₁ x) 0 ∂μ = t := by linarith
  have hneg_one : ∫ x, max (f₁ x - f₂ x) 0 ∂μ = t := by linarith
  have hq₁_eq : (fun x ↦ max ((f₂ - f₁) x) 0) = fun x ↦ max (f₂ x - f₁ x) 0 := rfl
  have hq₂_eq : (fun x ↦ max ((f₁ - f₂) x) 0) = fun x ↦ max (f₁ x - f₂ x) 0 := rfl
  obtain ⟨hq₁m, hq₁_nn, hPq₁⟩ := hmk_prob ((hf₂.1.sub hf₁.1).max measurable_const) hpos_int
    (fun _ ↦ le_max_right _ _) hpos_one
  obtain ⟨hq₂m, hq₂_nn, hPq₂⟩ := hmk_prob ((hf₁.1.sub hf₂.1).max measurable_const) hneg_int
    (fun _ ↦ le_max_right _ _) hneg_one
  refine ⟨_, _, hq₁m, hq₂m, hq₁_nn, hq₂_nn, hPq₁, hPq₂, ?_⟩
  ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, lam]
  have hcancel : ∀ r : ℝ, p * ((1 - p) * t / p * (r / t)) = (1 - p) * r := fun r ↦ by
    rw [show p * ((1 - p) * t / p * (r / t)) = (p / p) * (t / t) * ((1 - p) * r) by ring,
      div_self hp0.ne', div_self ht_pos.ne', one_mul, one_mul]
  rw [mul_add, mul_add, hcancel, hcancel]
  have hmul := congrArg ((1 - p) * ·) (hsub_id x)
  linarith

private lemma two_point_det_corrupt_lower_bound {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {N : ℕ} {ε : ℝ} {f₁ f₂ : B → ℝ} (hf₁ : f₁ ∈ F) (hf₂ : f₂ ∈ F)
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) ≤ 1 / 3)
    (hNp : (3 : ℝ) < (N : ℝ) * (p : ℝ))
    (h2pN : 2 * (p : ℝ) * (N : ℝ) = (Nat.floor (ε * (N : ℝ)) : ℝ))
    (ht_pos : 0 < probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂))
    (ht_le : probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤ (p : ℝ) / (1 - (p : ℝ)))
    (κ_est : Kernel (Fin N → B) (L2Member μ)) [IsMarkovKernel κ_est] :
    ENNReal.ofReal
        ((l2Norm μ (f₁ - f₂) ^ 2 / 8) *
          (1 - Real.exp (-9 / 10) / (1 - Real.exp (-9 / 10)))) ≤
      ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
        corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f := by
  obtain ⟨q₁, q₂, hq₁m, hq₂m, hq₁nn, hq₂nn, hPq₁, hPq₂, hmix_eq⟩ :=
    exists_matching_corrupt_densities hα (hF hf₁) (hF hf₂) hp0 (by linarith) ht_pos ht_le
  have hPf₁ := isProbabilityMeasure_densityMeasure hα (hF hf₁)
  have hPf₂ := isProbabilityMeasure_densityMeasure hα (hF hf₂)
  let νB : Measure (Fin N → ℕ) := Measure.pi fun _ : Fin N ↦ Ber((1 : ℕ), 0, p)
  let νQ₁ : Measure (Fin N → B) := iidDensityProduct μ q₁ N
  let νQ₂ : Measure (Fin N → B) := iidDensityProduct μ q₂ N
  have _ : IsProbabilityMeasure νQ₁ := by
    rw [show νQ₁ = Measure.pi fun _ : Fin N ↦ densityMeasure μ q₁ from rfl]; infer_instance
  have _ : IsProbabilityMeasure νQ₂ := by
    rw [show νQ₂ = Measure.pi fun _ : Fin N ↦ densityMeasure μ q₂ from rfl]; infer_instance
  let νP₁ : Measure (Fin N → B) := iidDensityProduct μ f₁ N
  let νP₂ : Measure (Fin N → B) := iidDensityProduct μ f₂ N
  have _ := isProbabilityMeasure_iidDensityProduct hα (hF hf₁) N
  have _ := isProbabilityMeasure_iidDensityProduct hα (hF hf₂) N
  let G : Set (Fin N → ℕ) := {b : Fin N → ℕ | ∑ i : Fin N, (b i : ℝ) ≤ 2 * (p : ℝ) * (N : ℝ)}
  have hG_meas : MeasurableSet G := measurableSet_le
    (Finset.measurable_sum Finset.univ fun i _ ↦
      Measurable.of_discrete.comp (measurable_pi_apply i)) measurable_const
  have hGc_le : νB.real Gᶜ ≤ Real.exp (-9 / 10 : ℝ) := by
    rw [show Gᶜ = {ω : Fin N → ℕ | 2 * (p : ℝ) * (N : ℝ) < ∑ i : Fin N, (ω i : ℝ)} by
      ext ω; simp [G]]
    exact bernoulli_pi_tail_le_exp_neg_nine_tenths hp0 hp1 hNp
  have hG_ge : 1 - Real.exp (-9 / 10 : ℝ) ≤ νB.real G := by
    have h := hGc_le; rw [measureReal_compl hG_meas, probReal_univ] at h; linarith
  have hG_pos : 0 < νB.real G := by linarith [exp_neg_nine_tenths_lt_half]
  let u₁ := toL2Member μ f₁ (memLp_two_of_mem_ambientDensityClass hα (hF hf₁))
  let u₂ := toL2Member μ f₂ (memLp_two_of_mem_ambientDensityClass hα (hF hf₂))
  let L : ℝ := l2Norm μ (f₁ - f₂) ^ 2 / 4
  have hL : 0 ≤ L := by positivity
  let A : Set (L2Member μ) := {y : L2Member μ | l2SqLoss μ u₁ y < ENNReal.ofReal L}
  have hA_meas : MeasurableSet A := measurableSet_lt (measurable_l2SqLoss μ u₁) measurable_const
  have hA_sep : A ⊆ {y : L2Member μ | ENNReal.ofReal L ≤ l2SqLoss μ u₂ y} := fun y hy ↦ by
    change l2SqLoss μ u₁ y < ENNReal.ofReal L at hy
    change ENNReal.ofReal L ≤ l2SqLoss μ u₂ y; rw [l2SqLoss_def] at hy ⊢
    have hlt : dist y u₁ ^ 2 < L := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mp hy
    have hL_eq : L = (l2Norm μ (f₁ - f₂) / 2) ^ 2 := by dsimp [L]; ring
    have hdist1 : dist y u₁ < l2Norm μ (f₁ - f₂) / 2 := by
      rw [hL_eq] at hlt
      exact lt_of_pow_lt_pow_left₀ 2 (div_nonneg (l2Norm_nonneg μ _) zero_le_two) hlt
    have htri : l2Norm μ (f₁ - f₂) ≤ dist y u₁ + dist y u₂ := by
      calc
        l2Norm μ (f₁ - f₂) = dist u₁ u₂ := by
          rw [dist_l2Member_eq, toL2Member_toFun, toL2Member_toFun]
        _ ≤ dist u₁ y + dist y u₂ := dist_triangle u₁ y u₂
        _ = dist y u₁ + dist y u₂ := by rw [dist_comm u₁ y]
    exact ENNReal.ofReal_le_ofReal (by
      rw [hL_eq]; exact pow_le_pow_left₀ (div_nonneg (l2Norm_nonneg μ _) zero_le_two)
        (by linarith) 2)
  let cmap : (Fin N → ℕ) → (Fin N → B) → (Fin N → B) → (Fin N → B) :=
    fun b z x i ↦ if b i = 1 then z i else x i
  have hcmap_det : ∀ b ∈ G, ∀ z : Fin N → B, IsDetCorrupt N ε (cmap b z) := fun b hb z ↦ by
    refine ⟨Measurable.of_eval fun i ↦ ?_, fun x ↦ ?_⟩
    · by_cases hb1 : b i = 1
      · simp only [cmap, hb1, ↓reduceIte]; exact measurable_const
      · simp only [cmap, hb1, ↓reduceIte]; exact measurable_pi_apply i
    · have hsub : {i : Fin N | cmap b z x i ≠ x i} ⊆ {i : Fin N | b i = 1} := fun i hi ↦ by
        by_contra hne; simp only [Set.mem_ofPred_eq, cmap] at hi hne
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hi; exact hi rfl
      have hcard : {i : Fin N | cmap b z x i ≠ x i}.ncard ≤
          (Finset.univ.filter fun i : Fin N ↦ b i = 1).card :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (by
          rw [Set.ncard_eq_toFinset_card']; congr 1; ext i; simp)
      have hsum_eq : ((Finset.univ.filter fun i : Fin N ↦ b i = 1).card : ℝ) ≤
          ∑ i : Fin N, (b i : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_le_sum fun i _ ↦ by split_ifs with h1 <;> simp [h1]
      exact hcard.trans (Nat.cast_le.mp (hsum_eq.trans (hb.trans_eq h2pN)))
  let φA : (Fin N → B) → ℝ≥0∞ := fun y ↦ κ_est y A
  have hφA_meas : Measurable φA := Kernel.measurable_coe κ_est hA_meas
  let ψ : (Fin N → ℕ) × (Fin N → B) × (Fin N → B) → (Fin N → B) := fun t ↦ cmap t.1 t.2.1 t.2.2
  have hψ_meas : Measurable ψ := Measurable.of_eval fun i ↦
    Measurable.ite
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst) measurable_const)
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  have htot_eq :
      (∫⁻ t, φA (ψ t) ∂(νB.prod (νQ₁.prod νP₁))) =
        ∫⁻ t, φA (ψ t) ∂(νB.prod (νQ₂.prod νP₂)) := by
    rw [← lintegral_map hφA_meas hψ_meas, ← lintegral_map hφA_meas hψ_meas,
      map_corruptVec_eq_iidMixture hq₁m (fun x ↦ hα.trans ((hF hf₁).2.1 x).1) hq₁nn hPf₁ hPq₁,
      map_corruptVec_eq_iidMixture hq₂m (fun x ↦ hα.trans ((hF hf₂).2.1 x).1) hq₂nn hPf₂ hPq₂,
      hmix_eq]
  let h₁ : (Fin N → ℕ) × (Fin N → B) → ℝ≥0∞ := fun bz ↦ ∫⁻ x, φA (cmap bz.1 bz.2 x) ∂νP₁
  let h₂ : (Fin N → ℕ) × (Fin N → B) → ℝ≥0∞ := fun bz ↦ ∫⁻ x, φA (cmap bz.1 bz.2 x) ∂νP₂
  have hh_le1 : ∀ (νP : Measure (Fin N → B)) [IsProbabilityMeasure νP]
      (bz : (Fin N → ℕ) × (Fin N → B)),
      (∫⁻ x, φA (cmap bz.1 bz.2 x) ∂νP) ≤ 1 := fun νP _ _ ↦
    (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp)
  set M : ℝ≥0∞ :=
    ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
      corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f
  have hM_ge₁ : ∀ b ∈ G, ∀ z : Fin N → B, ENNReal.ofReal L * (1 - h₁ (b, z)) ≤ M := fun b hb z ↦ by
    have hdet := hcmap_det b hb z
    refine le_trans ?_ (le_iSup_of_le ⟨f₁, hf₁⟩ (le_iSup₂_of_le (cmap b z) hdet le_rfl))
    rw [corruptedKernelRisk_def]
    let μ₁ := (κ_est ∘ₖ Kernel.deterministic (cmap b z) hdet.1) ∘ₘ νP₁
    have hA_val : μ₁ A = h₁ (b, z) := by
      rw [Measure.bind_apply hA_meas (Kernel.aemeasurable _)]
      exact lintegral_congr fun x ↦ by rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
    have hcompl_sub : Aᶜ ⊆ {y : L2Member μ | ENNReal.ofReal L ≤ l2SqLoss μ u₁ y} := fun y hy ↦ by
      change ¬ l2SqLoss μ u₁ y < ENNReal.ofReal L at hy
      exact not_lt.mp hy
    calc
      ENNReal.ofReal L * (1 - h₁ (b, z)) = ENNReal.ofReal L * μ₁ Aᶜ := by
        rw [prob_compl_eq_one_sub hA_meas, hA_val]
      _ ≤ ENNReal.ofReal L * μ₁ {y : L2Member μ | ENNReal.ofReal L ≤ l2SqLoss μ u₁ y} :=
        mul_le_mul_right (measure_mono hcompl_sub) _
      _ ≤ ∫⁻ y, l2SqLoss μ u₁ y ∂μ₁ := mul_meas_ge_le_lintegral (measurable_l2SqLoss μ u₁) _
  have hM_ge₂ : ∀ b ∈ G, ∀ z : Fin N → B, ENNReal.ofReal L * h₂ (b, z) ≤ M := fun b hb z ↦ by
    have hdet := hcmap_det b hb z
    refine le_trans ?_ (le_iSup_of_le ⟨f₂, hf₂⟩ (le_iSup₂_of_le (cmap b z) hdet le_rfl))
    rw [corruptedKernelRisk_def]
    let μ₂ := (κ_est ∘ₖ Kernel.deterministic (cmap b z) hdet.1) ∘ₘ νP₂
    have hA_val : μ₂ A = h₂ (b, z) := by
      rw [Measure.bind_apply hA_meas (Kernel.aemeasurable _)]
      exact lintegral_congr fun x ↦ by rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply]
    exact (by rw [hA_val] : ENNReal.ofReal L * h₂ (b, z) = ENNReal.ofReal L * μ₂ A).trans_le
      ((mul_le_mul_right (measure_mono hA_sep) _).trans
        (mul_meas_ge_le_lintegral (measurable_l2SqLoss μ u₂) _))
  let I₁G : ℝ≥0∞ := ∫⁻ b in G, ∫⁻ z, h₁ (b, z) ∂νQ₁ ∂νB
  let I₂G : ℝ≥0∞ := ∫⁻ b in G, ∫⁻ z, h₂ (b, z) ∂νQ₂ ∂νB
  have hprod_split : ∀ (νQ νP : Measure (Fin N → B)) [IsProbabilityMeasure νQ]
      [IsProbabilityMeasure νP],
      (∫⁻ t, φA (ψ t) ∂(νB.prod (νQ.prod νP))) =
        (∫⁻ b in G, ∫⁻ z, ∫⁻ x, φA (cmap b z x) ∂νP ∂νQ ∂νB) +
          ∫⁻ b in Gᶜ, ∫⁻ z, ∫⁻ x, φA (cmap b z x) ∂νP ∂νQ ∂νB := fun νQ νP _ _ ↦ by
    rw [lintegral_prod (fun t ↦ φA (ψ t)) (hφA_meas.comp hψ_meas).aemeasurable]
    rw [lintegral_congr fun b ↦ lintegral_prod (fun zx ↦ φA (ψ (b, zx)))
      ((hφA_meas.comp hψ_meas).comp (measurable_const.prodMk measurable_id)).aemeasurable]
    exact (lintegral_add_compl _ hG_meas).symm
  have hI_le_meas : ∀ (S : Set (Fin N → ℕ)) (νQ νP : Measure (Fin N → B))
      [IsProbabilityMeasure νQ] [IsProbabilityMeasure νP],
      (∫⁻ b in S, ∫⁻ z, ∫⁻ x, φA (cmap b z x) ∂νP ∂νQ ∂νB) ≤ νB S := fun S νQ νP _ _ ↦ by
    calc
      (∫⁻ b in S, ∫⁻ z, ∫⁻ x, φA (cmap b z x) ∂νP ∂νQ ∂νB)
        ≤ ∫⁻ _ in S, (1 : ℝ≥0∞) ∂νB := lintegral_mono fun b ↦
            (lintegral_mono fun z ↦ hh_le1 νP (b, z)).trans_eq (by simp)
      _ = νB S := by simp
  have hI₁G_le : I₁G ≤ νB G := hI_le_meas G νQ₁ νP₁
  have hI₁G_le_I₂ : I₁G ≤ I₂G + νB Gᶜ := by
    calc
      I₁G ≤ I₁G + ∫⁻ b in Gᶜ, ∫⁻ z, h₁ (b, z) ∂νQ₁ ∂νB := le_self_add
      _ = I₂G + ∫⁻ b in Gᶜ, ∫⁻ z, h₂ (b, z) ∂νQ₂ ∂νB := by
        rw [← hprod_split νQ₁ νP₁, ← hprod_split νQ₂ νP₂, htot_eq]
      _ ≤ I₂G + νB Gᶜ := add_le_add_right (hI_le_meas Gᶜ νQ₂ νP₂) I₂G
  have hmeas_h : ∀ (νP : Measure (Fin N → B)) [IsProbabilityMeasure νP],
      Measurable (fun bz : (Fin N → ℕ) × (Fin N → B) ↦ ∫⁻ x, φA (cmap bz.1 bz.2 x) ∂νP) :=
    fun νP _ ↦ Measurable.lintegral_prod_right' ((hφA_meas.comp hψ_meas).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hmeas_h₁ : Measurable h₁ := hmeas_h νP₁
  have hmeas_h₂ : Measurable h₂ := hmeas_h νP₂
  have hbound₁ : ENNReal.ofReal L * (νB G - I₁G) ≤ νB G * M := by
    have hstep1 :
        (∫⁻ b in G, ∫⁻ z, ENNReal.ofReal L * (1 - h₁ (b, z)) ∂νQ₁ ∂νB) ≤ νB G * M := by
      calc
        (∫⁻ b in G, ∫⁻ z, ENNReal.ofReal L * (1 - h₁ (b, z)) ∂νQ₁ ∂νB)
          ≤ ∫⁻ _ in G, M ∂νB := lintegral_mono_ae (ae_restrict_mem hG_meas |>.mono fun b hbG ↦
              (lintegral_mono fun z ↦ hM_ge₁ b hbG z).trans_eq (by simp))
        _ = νB G * M := by simp [mul_comm]
    have hinner : ∀ b, (∫⁻ z, ENNReal.ofReal L * (1 - h₁ (b, z)) ∂νQ₁) =
        ENNReal.ofReal L * (1 - ∫⁻ z, h₁ (b, z) ∂νQ₁) := fun b ↦ by
      have hm : Measurable fun z ↦ h₁ (b, z) :=
        hmeas_h₁.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      simpa using lintegral_sub (μ := νQ₁) (f := fun _ ↦ (1 : ℝ≥0∞)) (g := fun z ↦ h₁ (b, z)) hm
        (ne_top_of_le_ne_top (by simp) (lintegral_mono fun z ↦ hh_le1 νP₁ (b, z)))
        (ae_of_all _ fun z ↦ hh_le1 νP₁ (b, z))
    simp_rw [hinner] at hstep1
    have hmint : Measurable fun b ↦ ∫⁻ z, h₁ (b, z) ∂νQ₁ := hmeas_h₁.lintegral_prod_right'
    have hout : (∫⁻ b in G, ENNReal.ofReal L * (1 - ∫⁻ z, h₁ (b, z) ∂νQ₁) ∂νB) =
        ENNReal.ofReal L * (νB G - I₁G) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
      simpa [I₁G] using lintegral_sub (μ := νB.restrict G) (f := fun _ ↦ (1 : ℝ≥0∞))
        (g := fun b ↦ ∫⁻ z, h₁ (b, z) ∂νQ₁) hmint
        (ne_top_of_le_ne_top (measure_ne_top νB G) hI₁G_le)
        (ae_of_all _ fun b ↦
          (lintegral_mono fun z ↦ hh_le1 νP₁ (b, z)).trans_eq (by simp))
    exact hout ▸ hstep1
  have hbound₂ : ENNReal.ofReal L * I₂G ≤ νB G * M := by
    have hstep2 : (∫⁻ b in G, ∫⁻ z, ENNReal.ofReal L * h₂ (b, z) ∂νQ₂ ∂νB) ≤ νB G * M := by
      calc
        (∫⁻ b in G, ∫⁻ z, ENNReal.ofReal L * h₂ (b, z) ∂νQ₂ ∂νB)
          ≤ ∫⁻ _ in G, M ∂νB := lintegral_mono_ae (ae_restrict_mem hG_meas |>.mono fun b hbG ↦
              (lintegral_mono fun z ↦ hM_ge₂ b hbG z).trans_eq (by simp))
        _ = νB G * M := by simp [mul_comm]
    have hinner2 : ∀ b, (∫⁻ z, ENNReal.ofReal L * h₂ (b, z) ∂νQ₂) =
        ENNReal.ofReal L * ∫⁻ z, h₂ (b, z) ∂νQ₂ := fun b ↦
      lintegral_const_mul _ (hmeas_h₂.comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner2] at hstep2
    rwa [lintegral_const_mul _ hmeas_h₂.lintegral_prod_right'] at hstep2
  have hsub_le : νB G - νB Gᶜ ≤ (νB G - I₁G) + I₂G :=
    tsub_le_iff_right.mpr (((tsub_add_cancel_of_le hI₁G_le).symm.trans_le
      (add_le_add_right hI₁G_le_I₂ _)).trans_eq (add_assoc _ _ _).symm)
  have hsum_ge : ENNReal.ofReal L * (νB G - νB Gᶜ) ≤ 2 * (νB G * M) :=
    ((mul_le_mul_right hsub_le _).trans_eq (mul_add _ _ _)).trans
      ((add_le_add hbound₁ hbound₂).trans_eq (two_mul _).symm)
  have hνBG_ne0 : νB G ≠ 0 := fun h0 ↦ by
    have : νB.real G = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  have hνBG_ne_top : νB G ≠ ∞ := measure_ne_top νB G
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero two_ne_zero hνBG_ne0)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hνBG_ne_top)).mp ?_
  refine (le_trans ?_ hsum_ge).trans_eq (mul_assoc _ _ _).symm
  rw [show (2 : ℝ≥0∞) * νB G = ENNReal.ofReal (2 * νB.real G) by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ofReal_measureReal hνBG_ne_top],
    show νB G - νB Gᶜ = ENNReal.ofReal (νB.real G - νB.real Gᶜ) by
      rw [← ofReal_measureReal hνBG_ne_top, ← ofReal_measureReal (measure_ne_top νB Gᶜ),
        ENNReal.ofReal_sub _ measureReal_nonneg],
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hL]
  refine ENNReal.ofReal_le_ofReal ?_
  have hratio : νB.real Gᶜ / νB.real G ≤
      Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ)) :=
    (div_le_div_of_nonneg_right hGc_le hG_pos.le).trans
      (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (by linarith [exp_neg_nine_tenths_lt_half]) hG_ge)
  have hfactor : νB.real G * (1 - Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ))) ≤
      νB.real G - νB.real Gᶜ := by
    have := mul_le_mul_of_nonneg_left hratio hG_pos.le
    rw [mul_div_cancel₀ _ hG_pos.ne'] at this; linarith
  exact (by dsimp [L]; ring :
      2 * νB.real G * ((l2Norm μ (f₁ - f₂) ^ 2 / 8) *
        (1 - Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ)))) =
      L * (νB.real G * (1 - Real.exp (-9 / 10 : ℝ) / (1 - Real.exp (-9 / 10 : ℝ))))).trans_le
    (mul_le_mul_of_nonneg_left hfactor hL)

/-- Adversarial corruption minimax lower bound: for a star-shaped density class
`F ⊆ ambientDensityClass μ α β` (`0 ≤ α ≤ β`, `1 ≤ N`, `7 < k`, `k / N ≤ ε ≤ 1 / 3`),
`corruptLowerConst * min (xiEpsilon μ F N ε) (l2Diam μ F ^ 2) ≤ robustMinimaxRiskDet`. -/
theorem corruption_lower_bound_det {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} (hN : 1 ≤ N) {k ε : ℝ} (hk : 7 < k)
    (hεk : k / (N : ℝ) ≤ ε) (hε : ε ≤ 1 / 3) :
    ENNReal.ofReal (corruptLowerConst * min (xiEpsilon μ F N ε) (l2Diam μ F ^ 2)) ≤
      robustMinimaxRiskDet μ hα F hF N ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hεN_gt7 : (7 : ℝ) < ε * (N : ℝ) := lt_of_lt_of_le hk ((div_le_iff₀ hNpos).mp hεk)
  let s₀ : ℕ := Nat.floor (ε * (N : ℝ))
  have hs₀_real : (7 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast (Nat.le_floor (by norm_num; linarith))
  let pVal : ℝ := (s₀ : ℝ) / (2 * (N : ℝ))
  have hp0 : 0 < pVal := by dsimp [pVal]; positivity
  have hp_le_sixth : pVal ≤ 1 / 6 := by
    have hs₀_le : (s₀ : ℝ) ≤ ε * (N : ℝ) := Nat.floor_le (by linarith)
    dsimp [pVal]; rw [div_le_iff₀ (by positivity)]; nlinarith
  let p : unitInterval := ⟨pVal, hp0.le, by linarith⟩
  have hNp : (3 : ℝ) < (N : ℝ) * (p : ℝ) := by
    change (3 : ℝ) < (N : ℝ) * ((s₀ : ℝ) / (2 * (N : ℝ)))
    rw [show (N : ℝ) * ((s₀ : ℝ) / (2 * (N : ℝ))) = (s₀ : ℝ) / 2 by field_simp [hNpos.ne']]
    linarith
  have h2pN : 2 * (p : ℝ) * (N : ℝ) = (s₀ : ℝ) := by
    change 2 * ((s₀ : ℝ) / (2 * (N : ℝ))) * (N : ℝ) = (s₀ : ℝ); field_simp [hNpos.ne']
  let ε' : ℝ := ε - 1 / (N : ℝ)
  have hε'_lt : ε' < (s₀ : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos]; dsimp [ε']
    linarith [Nat.sub_one_lt_floor (ε * (N : ℝ)),
      show (ε - 1 / (N : ℝ)) * (N : ℝ) = ε * (N : ℝ) - 1 by field_simp [hNpos.ne']]
  have h1ε'_ge : (2 / 3 : ℝ) ≤ 1 - ε' := by dsimp [ε']; linarith [one_div_pos.mpr hNpos]
  rw [robustMinimaxRiskDet_def]
  refine le_iInf₂ fun κ_est hκ ↦ ?_
  set m := min (xiEpsilon μ F N ε) (l2Diam μ F ^ 2)
  rcases (le_min (xiEpsilon_nonneg μ F N ε) (sq_nonneg _) : 0 ≤ m).eq_or_lt with hm0 | hm_pos
  · rw [show corruptLowerConst * m = 0 by dsimp [m]; rw [← hm0, mul_zero], ENNReal.ofReal_zero]
    exact zero_le
  · set M := ⨆ (f : F) (c : (Fin N → B) → (Fin N → B)) (hc : IsDetCorrupt N ε c),
      corruptedKernelRisk μ hα F hF N κ_est (Kernel.deterministic c hc.1) f
    have happrox : ∀ r : ℝ, 0 < r → r < m → ENNReal.ofReal (corruptLowerConst * r) ≤ M := by
      intro r hr0 hrm
      have hS_ne : {s : ℝ | ∃ g₁ ∈ F, ∃ g₂ ∈ F,
          probTvDist (densityMeasure μ g₁) (densityMeasure μ g₂) ≤ ε' / (1 - ε') ∧
          s = l2Norm μ (g₁ - g₂) ^ 2}.Nonempty := by
        refine ⟨0, f₀, hf₀, f₀, hf₀, ?_, by simp⟩
        rw [probTvDist_self]
        have : 1 / (N : ℝ) < ε := (div_lt_iff₀ hNpos).mpr (by linarith)
        exact div_nonneg (by dsimp [ε']; linarith) (by linarith)
      obtain ⟨_, ⟨g₁, hg₁, g₂, hg₂, hgtv, rfl⟩, hrs⟩ :=
        exists_lt_of_lt_csSup hS_ne (lt_of_lt_of_le hrm (min_le_left _ _))
      let f₁ : B → ℝ := (3 / 4 : ℝ) • f₀ + (1 / 4 : ℝ) • g₁
      let f₂ : B → ℝ := (3 / 4 : ℝ) • f₀ + (1 / 4 : ℝ) • g₂
      have hf₁ : f₁ ∈ F := hstar hg₁ (by norm_num) (by norm_num) (by norm_num)
      have hf₂ : f₂ ∈ F := hstar hg₂ (by norm_num) (by norm_num) (by norm_num)
      have hdiff : f₁ - f₂ = (1 / 4 : ℝ) • (g₁ - g₂) := by ext x; simp [f₁, f₂]; ring
      have hl2_eq : l2Norm μ (f₁ - f₂) ^ 2 = (1 / 16 : ℝ) * l2Norm μ (g₁ - g₂) ^ 2 := by
        rw [hdiff, l2Norm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), mul_pow]; ring
      have htv_eq : probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) =
          (1 / 4 : ℝ) * probTvDist (densityMeasure μ g₁) (densityMeasure μ g₂) := by
        rw [probTvDist_ambient_eq hα (hF hf₁) (hF hf₂), probTvDist_ambient_eq hα (hF hg₁) (hF hg₂)]
        have hpt : ∀ x, |f₁ x - f₂ x| = (1 / 4 : ℝ) * |g₁ x - g₂ x| := fun x ↦ by
          rw [show f₁ x - f₂ x = (1 / 4 : ℝ) * (g₁ x - g₂ x) by dsimp [f₁, f₂]; ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        simp_rw [hpt]; rw [integral_const_mul]; ring
      have htv_pos : 0 < probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) := by
        have hl2_pos : 0 < l2Norm μ (f₁ - f₂) ^ 2 := by rw [hl2_eq]; linarith
        have hint := l2Norm_sq_le_sub_mul_l1 hα (hF hf₁) (hF hf₂)
        rw [probTvDist_ambient_eq hα (hF hf₁) (hF hf₂)]
        have hba_pos : 0 < β - α := by
          by_contra! hle
          rw [le_antisymm hle (sub_nonneg.mpr hαβ), zero_mul] at hint; linarith
        nlinarith
      have htv_le_p :
          probTvDist (densityMeasure μ f₁) (densityMeasure μ f₂) ≤ (p : ℝ) / (1 - (p : ℝ)) := by
        rw [htv_eq]
        refine (mul_le_mul_of_nonneg_left hgtv (by norm_num)).trans ?_
        have h2 : ε' / (1 - ε') ≤ (3 / 2 : ℝ) * ((s₀ : ℝ) / (N : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]; nlinarith [div_nonneg (Nat.cast_nonneg s₀) hNpos.le]
        have hp_eq : (p : ℝ) = ((s₀ : ℝ) / (N : ℝ)) / 2 := by
          change (s₀ : ℝ) / (2 * (N : ℝ)) = ((s₀ : ℝ) / (N : ℝ)) / 2; ring
        have h4 : (3 / 4 : ℝ) * (p : ℝ) ≤ (p : ℝ) / (1 - (p : ℝ)) := by
          rw [le_div_iff₀ (by change 0 < 1 - pVal; linarith)]; nlinarith [p.2.1]
        linarith
      refine (ENNReal.ofReal_le_ofReal ?_).trans
        (two_point_det_corrupt_lower_bound hα hF hf₁ hf₂ hp0 (by change pVal ≤ _; linarith)
          hNp h2pN htv_pos htv_le_p κ_est)
      have hC := corruptLowerConst_pos
      rw [corruptLowerConst_def] at hC ⊢; rw [hl2_eq]; nlinarith
    by_cases hMtop : M = ∞
    · rw [hMtop]; exact le_top
    · rw [← ENNReal.ofReal_toReal hMtop]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt
      have hCpos := corruptLowerConst_pos
      let r : ℝ := (m + M.toReal / corruptLowerConst) / 2
      have hMdiv_lt : M.toReal / corruptLowerConst < m := (div_lt_iff₀ hCpos).mpr (by linarith)
      have hr0 : 0 < r := by
        have : 0 ≤ M.toReal / corruptLowerConst := div_nonneg ENNReal.toReal_nonneg hCpos.le
        dsimp [r]; linarith
      have hr_le : ENNReal.ofReal (corruptLowerConst * r) ≤ ENNReal.ofReal M.toReal := by
        simpa [ENNReal.ofReal_toReal hMtop] using happrox r hr0 (by dsimp [r]; linarith)
      have hcr_le : corruptLowerConst * r ≤ M.toReal :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hr_le
      have hlt_r : M.toReal / corruptLowerConst < r := by dsimp [r]; linarith
      linarith [(div_lt_iff₀ hCpos).mp hlt_r]

/-- Linear corruption lower bound when `IsConditionOptimal μ F N ε c₀ k` holds
(`k / N ≤ ε ≤ 1 / 3`):
`corruptLowerConst * min c₀ 1 * min ε (l2Diam μ F ^ 2) ≤ robustMinimaxRiskDet`. -/
theorem corruption_lower_bound_of_conditionOptimal_det {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {F : Set (B → ℝ)}
    (hF : F ⊆ ambientDensityClass μ α β) {f₀ : B → ℝ} (hf₀ : f₀ ∈ F)
    (hstar : StarConvex ℝ f₀ F) {N : ℕ} (hN : 1 ≤ N) {ε c₀ k : ℝ}
    (hopt : IsConditionOptimal μ F N ε c₀ k) (hεk : k / (N : ℝ) ≤ ε) (hε : ε ≤ 1 / 3) :
    ENNReal.ofReal (corruptLowerConst * min c₀ 1 * min ε (l2Diam μ F ^ 2)) ≤
      robustMinimaxRiskDet μ hα F hF N ε := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (corruption_lower_bound_det hα hαβ hF hf₀ hstar hN hopt.1 hεk hε)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hε_nn : 0 ≤ ε := (div_pos (by linarith [hopt.1]) hNpos).le.trans hεk
  have hmin_le : min c₀ 1 * min ε (l2Diam μ F ^ 2) ≤ min (xiEpsilon μ F N ε) (l2Diam μ F ^ 2) :=
    le_min
      ((mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hε_nn (sq_nonneg _))
        hopt.2.1.le).trans (hopt.2.2 hεk))
      ((mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hε_nn (sq_nonneg _))
        zero_le_one).trans_eq (one_mul _))
  exact (by ring : corruptLowerConst * min c₀ 1 * min ε (l2Diam μ F ^ 2) =
      corruptLowerConst * (min c₀ 1 * min ε (l2Diam μ F ^ 2))).trans_le
    (mul_le_mul_of_nonneg_left hmin_le corruptLowerConst_pos.le)

end CorruptionLowerBound

end Papers.arxiv_2501_10025
