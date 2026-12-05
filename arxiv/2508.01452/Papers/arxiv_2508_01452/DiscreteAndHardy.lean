module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the regularity of
   generic Hausdorff-type transformations", arXiv:2508.01452, https://arxiv.org/abs/2508.01452,
   DOI: https://doi.org/10.1134/S1995080225616108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01452.Regularity

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count

/-!
# Discrete Hausdorff-Type Operators and Rogosinski Regularity

This module formalizes the discrete regularity corollaries and the continuous Hausdorff
(Rogosinski) operator and regularity theorem, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.01452».discreteMeasure` and
  `Papers.«arxiv-2508.01452».IsRegularDiscreteHausdorff`: weighted Dirac measure on `ℕ` and
  discrete Hausdorff-type regularity predicate with `_def`/`_iff` API and equivalence with
  `IsRegularHausdorff`.
- `Papers.«arxiv-2508.01452».HasDiscreteHausdorffCondI`,
  `Papers.«arxiv-2508.01452».HasDiscreteHausdorffCondII`,
  `Papers.«arxiv-2508.01452».HasDiscreteHausdorffCondIII`, and
  `Papers.«arxiv-2508.01452».HasDiscreteHausdorffCondV`: discrete kernel conditions
  `(i_d)`–`(iii_d)` and `(v_d)` with `_def`/`_iff` characterizations, equivalences with
  `HasHausdorffCond*`, and implications `(v_d) ⇒ (i_d)–(iii_d)`.
- `Papers.«arxiv-2508.01452».discreteHausdorff_isRegular_of_conds`,
  `Papers.«arxiv-2508.01452».isRegularDiscreteHausdorff_iff`,
  `Papers.«arxiv-2508.01452».discreteHausdorff_isRegular_of_condV`,
  `Papers.«arxiv-2508.01452».isRegularDiscreteHausdorff_iff_of_condV`, and
  `Papers.«arxiv-2508.01452».discreteHausdorff_nontrivial_witness`: discrete regularity
  characterizations under `(i_d)`–`(iii_d)` and under `(v_d)`, with a non-degenerate
  joint-hypothesis witness.
- `Papers.«arxiv-2508.01452».hardyMulMap`, `Papers.«arxiv-2508.01452».hardyHausdorffOp`,
  `Papers.«arxiv-2508.01452».hardyHausdorffOpReal`, and
  `Papers.«arxiv-2508.01452».IsRegularHardy`: the continuous Hausdorff (Rogosinski) operator on
  `(0, ∞)` and its operator-level API.
- `Papers.«arxiv-2508.01452».example_hardy`,
  `Papers.«arxiv-2508.01452».rogosinski_isRegular_of_prob_of_zero`,
  `Papers.«arxiv-2508.01452».rogosinski_isRegular_iff`,
  `Papers.«arxiv-2508.01452».rogosinski_isRegular_continuous_iff_of_nontrivial`, and
  `Papers.«arxiv-2508.01452».rogosinski_tendsto_real_iff_of_nontrivial`: verification of the
  general regularity conditions on `[0, 1]`, Rogosinski's regularity theorem, continuous and
  real-line characterizations, and benchmark examples (uniform Lebesgue and Dirac measures).

## Source correspondence

Corresponds to Sections 1–2 of A. R. Mirotin, "On the regularity of generic Hausdorff-type
transformations" (`arXiv:2508.01452v1`):

- `\eqref{hardy}`: `hardyMulMap`, `hardyHausdorffOp`, `hardyHausdorffOpReal`.
- `\ref{th:1}`: `IsRegularHardy`, `rogosinski_isRegular_of_prob_of_zero`,
  `rogosinski_isRegular_iff_of_nontrivial`, `rogosinski_isRegular_iff`,
  `rogosinski_isRegular_continuous_iff_of_nontrivial`,
  `rogosinski_tendsto_real_iff_of_nontrivial`.
- `\ref{cor:discrete1}`: `HasDiscreteHausdorffCondI`, `HasDiscreteHausdorffCondII`,
  `HasDiscreteHausdorffCondIII`, `discreteHausdorff_isRegular_of_conds`,
  `isRegularDiscreteHausdorff_iff_of_nontrivial`, `isRegularDiscreteHausdorff_iff`.
- `\ref{cor:discrete2}`: `HasDiscreteHausdorffCondV`, `discreteHausdorff_isRegular_of_condV`,
  `isRegularDiscreteHausdorff_iff_of_condV_of_nontrivial`,
  `isRegularDiscreteHausdorff_iff_of_condV`, `discreteHausdorff_nontrivial_witness`.
- `\ref{ex:hardy}`: `example_hardy`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_01452

open Filter MeasureTheory Set
open scoped ENNReal Topology

section DiscreteMeasureHelpers

/-- The weighted Dirac measure `∑ n, ENNReal.ofReal (μₙ n) • dirac n` on `ℕ`. -/
noncomputable def discreteMeasure (μₙ : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n

/-- Definitional unfolding of `discreteMeasure`. -/
theorem discreteMeasure_def (μₙ : ℕ → ℝ) :
    discreteMeasure μₙ = Measure.sum fun n : ℕ ↦ ENNReal.ofReal (μₙ n) • Measure.dirac n :=
  rfl

/-- Singleton measure under `discreteMeasure`. -/
@[simp, grind =]
theorem discreteMeasure_singleton (μₙ : ℕ → ℝ) (k : ℕ) :
    discreteMeasure μₙ {k} = ENNReal.ofReal (μₙ k) := by
  rw [discreteMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton k), tsum_eq_single k]
  · simp
  · intro n hn
    simp [Measure.dirac_apply' _ (MeasurableSet.singleton k), hn]

/-- Measure of any subset `E ⊆ ℕ` under `discreteMeasure`. -/
theorem discreteMeasure_apply (μₙ : ℕ → ℝ) (E : Set ℕ) :
    discreteMeasure μₙ E = ∑' n : E, ENNReal.ofReal (μₙ n.1) := by
  rw [← setLIntegral_one, lintegral_countable (fun _ : ℕ ↦ (1 : ℝ≥0∞)) E.to_countable]
  simp

/-- Lebesgue integral over `ℕ` against `discreteMeasure`. -/
theorem lintegral_discreteMeasure (μₙ : ℕ → ℝ) (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂(discreteMeasure μₙ) = ∑' n, ENNReal.ofReal (μₙ n) * g n := by
  rw [lintegral_countable']
  simp [mul_comm]

/-- Set Lebesgue integral over `E ⊆ ℕ` against `discreteMeasure`. -/
theorem setLIntegral_discreteMeasure (μₙ : ℕ → ℝ) (g : ℕ → ℝ≥0∞) (E : Set ℕ) :
    ∫⁻ n in E, g n ∂(discreteMeasure μₙ) = ∑' n : E, ENNReal.ofReal (μₙ n.1) * g n.1 := by
  rw [lintegral_countable g E.to_countable]
  simp [mul_comm]

/-- Finiteness of `discreteMeasure μₙ E` for nonnegative weights `μₙ` is equivalent to summability
of `μₙ` on `E`. -/
theorem discreteMeasure_lt_top_iff_summable {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) (E : Set ℕ) :
    discreteMeasure μₙ E < ∞ ↔ Summable fun n : E ↦ μₙ n.1 := by
  rw [discreteMeasure_apply, lt_top_iff_ne_top]
  let f : E → NNReal := fun n ↦ ⟨μₙ n.1, hμ n.1⟩
  have hf : (fun n : E ↦ ENNReal.ofReal (μₙ n.1)) = fun n : E ↦ (f n : ℝ≥0∞) :=
    funext fun n ↦ ENNReal.ofReal_eq_coe_nnreal (hμ n.1)
  rw [hf, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  rfl

/-- Exact evaluation of `discreteMeasure μₙ E` as `ENNReal.ofReal (∑' n : E, μₙ n.1)` when
`μₙ` is nonnegative and summable on `E`. -/
theorem discreteMeasure_eq_ofReal_tsum {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) {E : Set ℕ}
    (hs : Summable fun n : E ↦ μₙ n.1) :
    discreteMeasure μₙ E = ENNReal.ofReal (∑' n : E, μₙ n.1) := by
  rw [discreteMeasure_apply]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun n : E ↦ hμ n.1) hs).symm

/-- Strict threshold characterization `discreteMeasure μₙ E < ENNReal.ofReal δ` for `0 < δ` and
nonnegative weights `μₙ`. -/
theorem discreteMeasure_lt_ofReal_iff {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) {E : Set ℕ} {δ : ℝ}
    (hδ : 0 < δ) :
    discreteMeasure μₙ E < ENNReal.ofReal δ ↔
      Summable (fun n : E ↦ μₙ n.1) ∧ ∑' n : E, μₙ n.1 < δ := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hs, hlt⟩ ↦ ?_⟩
  · have hs : Summable fun n : E ↦ μₙ n.1 :=
      (discreteMeasure_lt_top_iff_summable hμ E).mp (hlt.trans ENNReal.ofReal_lt_top)
    rw [discreteMeasure_eq_ofReal_tsum hμ hs, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt
    exact ⟨hs, hlt⟩
  · rw [discreteMeasure_eq_ofReal_tsum hμ hs, ENNReal.ofReal_lt_ofReal_iff hδ]
    exact hlt

/-- Bochner integral of `c · x` against `discreteMeasure μₙ` equals `∑' n, μₙ n • c n x` when
the weighted norms are summable. -/
theorem integral_discreteMeasure_eq_tsum {S 𝕜 : Type*} [RCLike 𝕜] (c : ℕ → S → 𝕜)
    {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) (x : S) (hc : Summable fun n ↦ ‖c n x‖ * μₙ n) :
    ∫ n, c n x ∂(discreteMeasure μₙ) = ∑' n, μₙ n • c n x := by
  have hc' : Summable fun n ↦ (ENNReal.ofReal (μₙ n)).toReal * ‖c n x‖ := by
    have h_eq : (fun n ↦ (ENNReal.ofReal (μₙ n)).toReal * ‖c n x‖) =
        fun n ↦ ‖c n x‖ * μₙ n :=
      funext fun n ↦ by rw [ENNReal.toReal_ofReal (hμ n), mul_comm]
    rw [h_eq]
    exact hc
  rw [discreteMeasure_def]
  simpa only [id_eq, ENNReal.toReal_ofReal (hμ _)] using
    integral_sum_dirac_eq_tsum (x := id) (f := fun n ↦ c n x)
      (fun _ ↦ ENNReal.ofReal_ne_top) hc'

/-- Under strictly positive weights `μₙ`, filter agreement with respect to `discreteMeasure μₙ`
means `Filter.map (A n) F = F'` for every `n : ℕ`. -/
theorem agreesWithFilters_discreteMeasure_iff_forall {S S' : Type*} (A : ℕ → S → S')
    {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 < μₙ n) (F : Filter S) (F' : Filter S') :
    AgreesWithFilters A (discreteMeasure μₙ) F F' ↔ ∀ n : ℕ, Filter.map (A n) F = F' := by
  rw [discreteMeasure_def, agreesWithFilters_discreteMeasure_iff]
  exact ⟨fun h n ↦ h n (hμ n), fun h n _ ↦ h n⟩

private lemma summable_and_tsum_le_of_tsum_ofReal_le {ι : Type*} {f : ι → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    {b : ℝ} (hb0 : 0 ≤ b) (h : ∑' i, ENNReal.ofReal (f i) ≤ ENNReal.ofReal b) :
    Summable f ∧ ∑' i, f i ≤ b := by
  let g : ι → NNReal := fun i ↦ ⟨f i, hf0 i⟩
  have hg : (fun i ↦ ENNReal.ofReal (f i)) = fun i ↦ (g i : ℝ≥0∞) :=
    funext fun i ↦ ENNReal.ofReal_eq_coe_nnreal (hf0 i)
  have hne_top : (∑' i, (g i : ℝ≥0∞)) ≠ ∞ := by
    rw [← hg]
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne
  have hs : Summable f := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hne_top
  refine ⟨hs, (ENNReal.ofReal_le_ofReal_iff hb0).mp ?_⟩
  rwa [ENNReal.ofReal_tsum_of_nonneg hf0 hs]

end DiscreteMeasureHelpers

section DiscreteConditions

variable {S S' 𝕜 : Type*} [RCLike 𝕜]

/-- Regularity of a discrete Hausdorff-type operator `discreteHausdorffTypeOp c A μₙ` with
respect to filters `F` on `S`, `F'` on `S'`, and a normed space `V`. -/
def IsRegularDiscreteHausdorff (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] : Prop :=
  ∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
    ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (discreteHausdorffTypeOp c A μₙ f) F (𝓝 l)

/-- Definitional unfolding of `IsRegularDiscreteHausdorff`. -/
theorem isRegularDiscreteHausdorff_def (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularDiscreteHausdorff c A μₙ F F' V =
      (∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
        ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (discreteHausdorffTypeOp c A μₙ f) F (𝓝 l)) :=
  rfl

/-- Characterization of `IsRegularDiscreteHausdorff`. -/
@[simp, grind =]
theorem isRegularDiscreteHausdorff_iff_forall (c : ℕ → S → 𝕜) (A : ℕ → S → S') (μₙ : ℕ → ℝ)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularDiscreteHausdorff c A μₙ F F' V ↔
      ∀ (f : S' → V), (∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) →
        ∀ l : V, Tendsto f F' (𝓝 l) → Tendsto (discreteHausdorffTypeOp c A μₙ f) F (𝓝 l) :=
  Iff.rfl

/-- Equivalence between `IsRegularDiscreteHausdorff` and `IsRegularHausdorff` for
`discreteMeasure μₙ` under nonnegative weights and summable weighted norms. -/
theorem isRegularDiscreteHausdorff_iff_isRegularHausdorff (c : ℕ → S → 𝕜) (A : ℕ → S → S')
    {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n) (hc : ∀ x : S, Summable fun n ↦ ‖c n x‖ * μₙ n)
    (F : Filter S) (F' : Filter S') (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V] :
    IsRegularDiscreteHausdorff c A μₙ F F' V ↔
      IsRegularHausdorff c A (discreteMeasure μₙ) F F' V := by
  have hc' : ∀ x : S, Summable fun n ↦ μₙ n * ‖c n x‖ := fun x ↦ by
    simpa only [mul_comm] using hc x
  rw [discreteMeasure_def, isRegularHausdorff_discreteMeasure_iff c A hμ hc' F F' V,
    isRegularDiscreteHausdorff_iff_forall]

/-- Discrete condition `(i_d)`: the series `∑' n, ‖c n x‖ * μₙ n` converges on `S` to a
bounded function. -/
def HasDiscreteHausdorffCondI (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) : Prop :=
  (∀ x : S, Summable fun n ↦ ‖c n x‖ * μₙ n) ∧
    ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ * μₙ n ≤ M

/-- Definitional unfolding of `HasDiscreteHausdorffCondI`. -/
theorem hasDiscreteHausdorffCondI_def (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondI c μₙ =
      ((∀ x : S, Summable fun n ↦ ‖c n x‖ * μₙ n) ∧
        ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ * μₙ n ≤ M) :=
  rfl

/-- Characterization of `HasDiscreteHausdorffCondI`. -/
@[simp, grind =]
theorem hasDiscreteHausdorffCondI_iff (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondI c μₙ ↔
      (∀ x : S, Summable fun n ↦ ‖c n x‖ * μₙ n) ∧
        ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ * μₙ n ≤ M :=
  Iff.rfl

/-- Equivalence of `HasDiscreteHausdorffCondI` with `HasHausdorffCondIa` for
`discreteMeasure μₙ` under nonnegative weights. -/
theorem hasDiscreteHausdorffCondI_iff_hasHausdorffCondIa (c : ℕ → S → 𝕜) {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) :
    HasDiscreteHausdorffCondI c μₙ ↔ HasHausdorffCondIa c (discreteMeasure μₙ) := by
  rw [hasDiscreteHausdorffCondI_iff, hasHausdorffCondIa_iff_exists]
  have hlint (x : S) : ∫⁻ n, ‖c n x‖ₑ ∂(discreteMeasure μₙ) =
      ∑' n, ENNReal.ofReal (‖c n x‖ * μₙ n) := by
    rw [lintegral_discreteMeasure]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ⟨fun ⟨hs, M, hM⟩ ↦ ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩, fun ⟨M, hM0, hM⟩ ↦ ?_⟩
  · rw [hlint x, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (norm_nonneg _) (hμ n)) (hs x)]
    exact ENNReal.ofReal_le_ofReal ((hM x).trans (le_max_left M 0))
  · have hpair : ∀ x : S,
        (Summable fun n ↦ ‖c n x‖ * μₙ n) ∧ ∑' n, ‖c n x‖ * μₙ n ≤ M := fun x ↦
      summable_and_tsum_le_of_tsum_ofReal_le
        (fun n ↦ mul_nonneg (norm_nonneg _) (hμ n)) hM0 ((hlint x).symm ▸ hM x)
    exact ⟨fun x ↦ (hpair x).1, M, fun x ↦ (hpair x).2⟩

/-- Under strictly positive weights `μₙ`, `HasDiscreteHausdorffCondI` implies the pointwise
uniform bound `HasHausdorffCondIb`. -/
theorem HasDiscreteHausdorffCondI.hasHausdorffCondIb {c : ℕ → S → 𝕜} {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 < μₙ n) (hi : HasDiscreteHausdorffCondI c μₙ) : HasHausdorffCondIb c := by
  rw [hasHausdorffCondIb_iff_exists]
  obtain ⟨hs, M, hM⟩ := hi
  intro n
  refine ⟨M / μₙ n, fun x ↦ (le_div_iff₀ (hμ n)).mpr ?_⟩
  exact ((hs x).le_tsum n fun k _ ↦ mul_nonneg (norm_nonneg _) (hμ k).le).trans (hM x)

/-- Discrete condition `(ii_d)`: for every `ε > 0`, there exist `K ⊆ ℕ` with `μₙ` summable on
`K`, a set `E ∈ F`, and `b < ε` such that on `E`, the tail `∑' n : Kᶜ, ‖c n x‖ * μₙ n` is
summable and bounded by `b`. -/
def HasDiscreteHausdorffCondII (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) (F : Filter S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set ℕ, Summable (fun n : K ↦ μₙ n.1) ∧
    ∃ E ∈ F, ∃ b < ε, ∀ x ∈ E,
      Summable (fun n : ↥(Kᶜ) ↦ ‖c n.1 x‖ * μₙ n.1) ∧
        ∑' n : ↥(Kᶜ), ‖c n.1 x‖ * μₙ n.1 ≤ b

/-- Definitional unfolding of `HasDiscreteHausdorffCondII`. -/
theorem hasDiscreteHausdorffCondII_def (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) (F : Filter S) :
    HasDiscreteHausdorffCondII c μₙ F =
      (∀ ε : ℝ, 0 < ε → ∃ K : Set ℕ, Summable (fun n : K ↦ μₙ n.1) ∧
        ∃ E ∈ F, ∃ b < ε, ∀ x ∈ E,
          Summable (fun n : ↥(Kᶜ) ↦ ‖c n.1 x‖ * μₙ n.1) ∧
            ∑' n : ↥(Kᶜ), ‖c n.1 x‖ * μₙ n.1 ≤ b) :=
  rfl

/-- Characterization of `HasDiscreteHausdorffCondII`. -/
@[simp, grind =]
theorem hasDiscreteHausdorffCondII_iff (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) (F : Filter S) :
    HasDiscreteHausdorffCondII c μₙ F ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set ℕ, Summable (fun n : K ↦ μₙ n.1) ∧
        ∃ E ∈ F, ∃ b < ε, ∀ x ∈ E,
          Summable (fun n : ↥(Kᶜ) ↦ ‖c n.1 x‖ * μₙ n.1) ∧
            ∑' n : ↥(Kᶜ), ‖c n.1 x‖ * μₙ n.1 ≤ b :=
  Iff.rfl

/-- Equivalence of `HasDiscreteHausdorffCondII` with `HasHausdorffCondII` for
`discreteMeasure μₙ` under nonnegative weights. -/
theorem hasDiscreteHausdorffCondII_iff_hasHausdorffCondII (c : ℕ → S → 𝕜) {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) (F : Filter S) :
    HasDiscreteHausdorffCondII c μₙ F ↔ HasHausdorffCondII c (discreteMeasure μₙ) F := by
  have hlint (K : Set ℕ) (x : S) : ∫⁻ n in Kᶜ, ‖c n x‖ₑ ∂(discreteMeasure μₙ) =
      ∑' n : ↥(Kᶜ), ENNReal.ofReal (‖c n.1 x‖ * μₙ n.1) := by
    rw [setLIntegral_discreteMeasure]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hasDiscreteHausdorffCondII_iff, hasHausdorffCondII_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨K, hKs, E, hEF, b, hb, hbound⟩ := h ε hε
    refine ⟨K, (discreteMeasure_lt_top_iff_summable hμ K).mpr hKs, E, hEF, ?_⟩
    refine (iSup₂_le fun x hx ↦ ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hb)
    obtain ⟨hxs, hxle⟩ := hbound x hx
    rw [hlint K x]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n : ↥(Kᶜ) ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) hxs).symm.trans_le
      (ENNReal.ofReal_le_ofReal hxle)
  · obtain ⟨K, hKf, E, hEF, hbound⟩ := h (ε / 2) (half_pos hε)
    refine ⟨K, (discreteMeasure_lt_top_iff_summable hμ K).mp hKf, E, hEF,
      ε / 2, half_lt_self hε, fun x hx ↦ ?_⟩
    exact summable_and_tsum_le_of_tsum_ofReal_le
      (fun n : ↥(Kᶜ) ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) (half_pos hε).le
      ((hlint K x).symm ▸ ((le_iSup₂ x hx).trans hbound.le))

/-- Discrete condition `(iii_d)`: for every `ε > 0`, there is `δ > 0` such that whenever
`μₙ` is summable on `E ⊆ ℕ` with `∑' n : E, μₙ n < δ`, there exists `b < ε` uniformly bounding
`∑' n : E, ‖c n x‖ * μₙ n` across all `x : S`. -/
def HasDiscreteHausdorffCondIII (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ E : Set ℕ, Summable (fun n : E ↦ μₙ n.1) → (∑' n : E, μₙ n.1) < δ →
      ∃ b < ε, ∀ x : S,
        Summable (fun n : E ↦ ‖c n.1 x‖ * μₙ n.1) ∧ ∑' n : E, ‖c n.1 x‖ * μₙ n.1 ≤ b

/-- Definitional unfolding of `HasDiscreteHausdorffCondIII`. -/
theorem hasDiscreteHausdorffCondIII_def (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondIII c μₙ =
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ E : Set ℕ, Summable (fun n : E ↦ μₙ n.1) → (∑' n : E, μₙ n.1) < δ →
          ∃ b < ε, ∀ x : S,
            Summable (fun n : E ↦ ‖c n.1 x‖ * μₙ n.1) ∧ ∑' n : E, ‖c n.1 x‖ * μₙ n.1 ≤ b) :=
  rfl

/-- Characterization of `HasDiscreteHausdorffCondIII`. -/
@[simp, grind =]
theorem hasDiscreteHausdorffCondIII_iff (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondIII c μₙ ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ E : Set ℕ, Summable (fun n : E ↦ μₙ n.1) → (∑' n : E, μₙ n.1) < δ →
          ∃ b < ε, ∀ x : S,
            Summable (fun n : E ↦ ‖c n.1 x‖ * μₙ n.1) ∧ ∑' n : E, ‖c n.1 x‖ * μₙ n.1 ≤ b :=
  Iff.rfl

/-- Equivalence of `HasDiscreteHausdorffCondIII` with `HasHausdorffCondIII` for
`discreteMeasure μₙ` under nonnegative weights. -/
theorem hasDiscreteHausdorffCondIII_iff_hasHausdorffCondIII (c : ℕ → S → 𝕜) {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) :
    HasDiscreteHausdorffCondIII c μₙ ↔ HasHausdorffCondIII c (discreteMeasure μₙ) := by
  have hlint (E : Set ℕ) (x : S) : ∫⁻ n in E, ‖c n x‖ₑ ∂(discreteMeasure μₙ) =
      ∑' n : E, ENNReal.ofReal (‖c n.1 x‖ * μₙ n.1) := by
    rw [setLIntegral_discreteMeasure]
    refine tsum_congr fun n ↦ ?_
    rw [← ofReal_norm, mul_comm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [hasDiscreteHausdorffCondIII_iff, hasHausdorffCondIII_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hE⟩ := h ε hε
    refine ⟨δ, hδ, fun E hEμ ↦ ?_⟩
    obtain ⟨hEs, hElt⟩ := (discreteMeasure_lt_ofReal_iff hμ hδ).mp hEμ
    obtain ⟨b, hb, hbound⟩ := hE E hEs hElt
    refine (iSup_le fun x ↦ ?_).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hb)
    obtain ⟨hxs, hxle⟩ := hbound x
    rw [hlint E x]
    exact (ENNReal.ofReal_tsum_of_nonneg
      (fun n : E ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) hxs).symm.trans_le
      (ENNReal.ofReal_le_ofReal hxle)
  · obtain ⟨δ, hδ, hE⟩ := h (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun E hEs hElt ↦ ⟨ε / 2, half_lt_self hε, fun x ↦ ?_⟩⟩
    have hEμ := hE E ((discreteMeasure_lt_ofReal_iff hμ hδ).mpr ⟨hEs, hElt⟩)
    exact summable_and_tsum_le_of_tsum_ofReal_le
      (fun n : E ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) (half_pos hε).le
      ((hlint E x).symm ▸ ((le_iSup (fun y ↦ ∫⁻ n in E, ‖c n y‖ₑ ∂(discreteMeasure μₙ)) x).trans
        hEμ.le))

/-- Discrete condition `(v_d)`: weights `μₙ` decrease monotonically to `0` and `∑' n, ‖c n x‖`
converges on `S` to a bounded function. -/
def HasDiscreteHausdorffCondV (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) : Prop :=
  Antitone μₙ ∧ Tendsto μₙ atTop (𝓝 0) ∧
    (∀ x : S, Summable fun n ↦ ‖c n x‖) ∧ ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ ≤ M

/-- Definitional unfolding of `HasDiscreteHausdorffCondV`. -/
theorem hasDiscreteHausdorffCondV_def (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondV c μₙ =
      (Antitone μₙ ∧ Tendsto μₙ atTop (𝓝 0) ∧
        (∀ x : S, Summable fun n ↦ ‖c n x‖) ∧ ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ ≤ M) :=
  rfl

/-- Characterization of `HasDiscreteHausdorffCondV`. -/
@[simp, grind =]
theorem hasDiscreteHausdorffCondV_iff (c : ℕ → S → 𝕜) (μₙ : ℕ → ℝ) :
    HasDiscreteHausdorffCondV c μₙ ↔
      Antitone μₙ ∧ Tendsto μₙ atTop (𝓝 0) ∧
        (∀ x : S, Summable fun n ↦ ‖c n x‖) ∧ ∃ M : ℝ, ∀ x : S, ∑' n, ‖c n x‖ ≤ M :=
  Iff.rfl

/-- Implication `(v_d) ⇒ (i_d)` for nonnegative weights `μₙ`. -/
theorem HasDiscreteHausdorffCondV.hasDiscreteHausdorffCondI {c : ℕ → S → 𝕜} {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) (hv : HasDiscreteHausdorffCondV c μₙ) :
    HasDiscreteHausdorffCondI c μₙ := by
  obtain ⟨hanti, _, hsum, M, hM⟩ := hv
  have hs : ∀ x : S, Summable fun n ↦ ‖c n x‖ * μₙ n := fun x ↦
    ((hsum x).mul_right (μₙ 0)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (hμ n))
      fun n ↦ mul_le_mul_of_nonneg_left (hanti (Nat.zero_le n)) (norm_nonneg _)
  refine ⟨hs, M * μₙ 0, fun x ↦ ?_⟩
  calc
    ∑' n, ‖c n x‖ * μₙ n ≤ ∑' n, ‖c n x‖ * μₙ 0 :=
      (hs x).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (hanti (Nat.zero_le n))
        (norm_nonneg _)) ((hsum x).mul_right (μₙ 0))
    _ = (∑' n, ‖c n x‖) * μₙ 0 := tsum_mul_right
    _ ≤ M * μₙ 0 := mul_le_mul_of_nonneg_right (hM x) (hμ 0)

/-- Implication `(v_d) ⇒ (ii_d)` for nonnegative weights `μₙ`. -/
theorem HasDiscreteHausdorffCondV.hasDiscreteHausdorffCondII {c : ℕ → S → 𝕜} {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) (hv : HasDiscreteHausdorffCondV c μₙ) (F : Filter S) :
    HasDiscreteHausdorffCondII c μₙ F := by
  obtain ⟨_, hlim, hsum, M, hM⟩ := hv
  let C : ℝ := max M 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right M 1)
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (ge_mem_nhds (div_pos hε (by positivity : (0 : ℝ) < 2 * C))))
  let K : Set ℕ := (Finset.range N : Set ℕ)
  refine ⟨K, (hasSum_fintype _).summable, univ, Filter.univ_mem, ε / 2, half_lt_self hε,
    fun x _ ↦ ?_⟩
  have htail_le : ∀ n : ↥(Kᶜ), ‖c n.1 x‖ * μₙ n.1 ≤ ‖c n.1 x‖ * (ε / (2 * C)) := fun n ↦
    mul_le_mul_of_nonneg_left
      (hN n.1 (not_lt.mp (by simpa [K] using n.2))) (norm_nonneg _)
  have hsub_sum : Summable fun n : ↥(Kᶜ) ↦ ‖c n.1 x‖ * (ε / (2 * C)) :=
    ((hsum x).subtype (· ∈ (Kᶜ : Set ℕ))).mul_right (ε / (2 * C))
  have hs_tail : Summable fun n : ↥(Kᶜ) ↦ ‖c n.1 x‖ * μₙ n.1 :=
    hsub_sum.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) htail_le
  refine ⟨hs_tail, ?_⟩
  calc
    ∑' n : ↥(Kᶜ), ‖c n.1 x‖ * μₙ n.1
        ≤ ∑' n : ↥(Kᶜ), ‖c n.1 x‖ * (ε / (2 * C)) := hs_tail.tsum_le_tsum htail_le hsub_sum
    _ = (∑' n : ↥(Kᶜ), ‖c n.1 x‖) * (ε / (2 * C)) := tsum_mul_right
    _ ≤ (∑' n, ‖c n x‖) * (ε / (2 * C)) :=
        mul_le_mul_of_nonneg_right
          ((hsum x).tsum_subtype_le (fun n ↦ ‖c n x‖) (Kᶜ : Set ℕ) fun _ ↦ norm_nonneg _)
          (by positivity)
    _ ≤ M * (ε / (2 * C)) := mul_le_mul_of_nonneg_right (hM x) (by positivity)
    _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_right (le_max_left M 1) (by positivity)
    _ = ε / 2 := by field_simp

/-- Implication `(v_d) ⇒ (iii_d)` for nonnegative weights `μₙ`. -/
theorem HasDiscreteHausdorffCondV.hasDiscreteHausdorffCondIII {c : ℕ → S → 𝕜} {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) (hv : HasDiscreteHausdorffCondV c μₙ) :
    HasDiscreteHausdorffCondIII c μₙ := by
  obtain ⟨_, _, hsum, M, hM⟩ := hv
  let C : ℝ := max M 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right M 1)
  intro ε hε
  refine ⟨ε / (2 * C), by positivity, fun E hEs hElt ↦ ?_⟩
  have hC_lt : C * ∑' n : E, μₙ n.1 < ε := by
    calc
      C * ∑' n : E, μₙ n.1 < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hElt hC_pos
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  refine ⟨C * ∑' n : E, μₙ n.1, hC_lt, fun x ↦ ?_⟩
  have hterm : ∀ n : E, ‖c n.1 x‖ * μₙ n.1 ≤ C * μₙ n.1 := fun n ↦ by
    have hle : ‖c n.1 x‖ ≤ C :=
      (((hsum x).le_tsum n.1 fun k _ ↦ norm_nonneg _).trans (hM x)).trans (le_max_left M 1)
    exact mul_le_mul_of_nonneg_right hle (hμ n.1)
  have hs_dom : Summable fun n : E ↦ C * μₙ n.1 := hEs.mul_left C
  have hs_E : Summable fun n : E ↦ ‖c n.1 x‖ * μₙ n.1 :=
    hs_dom.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (hμ n.1)) hterm
  refine ⟨hs_E, ?_⟩
  calc
    ∑' n : E, ‖c n.1 x‖ * μₙ n.1 ≤ ∑' n : E, C * μₙ n.1 :=
      hs_E.tsum_le_tsum hterm hs_dom
    _ = C * ∑' n : E, μₙ n.1 := tsum_mul_left

end DiscreteConditions

section DiscreteRegularityCorollaries

section

variable {S S' 𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
  [CompleteSpace V]

/-- Under nonnegative weights `μₙ` and summability of `n ↦ ‖c n x‖ * μₙ n`, the discrete
constant-one series `∑' n, μₙ n • c n x` agrees with `SequenceSpace.seriesLim`. -/
theorem tsum_discrete_weights_eq_seriesLim (c : ℕ → S → 𝕜) {μₙ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μₙ n)
    (x : S) (hc : Summable fun n ↦ ‖c n x‖ * μₙ n) :
    ∑' n, μₙ n • c n x = SequenceSpace.seriesLim fun n ↦ μₙ n • c n x := by
  have hs : Summable fun n ↦ μₙ n • c n x := Summable.of_norm <| by
    simpa only [norm_smul, Real.norm_of_nonneg (hμ _), mul_comm] using hc
  exact (SequenceSpace.seriesLim_eq_tsum_of_summable hs).symm

/-- Under nonnegative weights `μₙ`, summability of `n ↦ ‖c n x‖ * μₙ n`, and boundedness of
`f`, `discreteHausdorffTypeOp c A μₙ f x` agrees with `SequenceSpace.seriesLim`. -/
theorem discreteHausdorffTypeOp_eq_seriesLim (c : ℕ → S → 𝕜) (A : ℕ → S → S') {μₙ : ℕ → ℝ}
    (hμ : ∀ n, 0 ≤ μₙ n) {f : S' → V} (hf_bdd : ∃ C : ℝ, ∀ y : S', ‖f y‖ ≤ C) (x : S)
    (hc : Summable fun n ↦ ‖c n x‖ * μₙ n) :
    discreteHausdorffTypeOp c A μₙ f x =
      SequenceSpace.seriesLim fun n ↦ μₙ n • (c n x • f (A n x)) := by
  obtain ⟨C, hC⟩ := hf_bdd
  have hs : Summable fun n ↦ μₙ n • (c n x • f (A n x)) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hc.mul_right (max C 0))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (hμ n), mul_left_comm, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hC (A n x)).trans (le_max_left C 0))
      (mul_nonneg (norm_nonneg (c n x)) (hμ n))
  rw [discreteHausdorffTypeOp_apply, SequenceSpace.seriesLim_eq_tsum_of_summable hs]

/-- **Discrete regularity corollary (sufficiency under `(i_d)`–`(iv_d)`)**: if `F` has a countable
base, each `A n` maps `F` to `F'`, weights `μₙ` are positive, and `(i_d)`, `(ii_d)`, `(iii_d)`,
`(iv_d)` hold, then `discreteHausdorffTypeOp c A μₙ` is regular. -/
theorem discreteHausdorff_isRegular_of_conds {c : ℕ → S → 𝕜} {A : ℕ → S → S'} {μₙ : ℕ → ℝ}
    {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hi : HasDiscreteHausdorffCondI c μₙ) (hii : HasDiscreteHausdorffCondII c μₙ F)
    (hiii : HasDiscreteHausdorffCondIII c μₙ)
    (hiv : Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1)) :
    IsRegularDiscreteHausdorff c A μₙ F F' V := by
  have hμ0 : ∀ n, 0 ≤ μₙ n := fun n ↦ (hμ n).le
  rw [isRegularDiscreteHausdorff_iff_isRegularHausdorff c A hμ0 hi.1 F F' V]
  refine hausdorff_isRegular_of_conds
    (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable)
    ((agreesWithFilters_discreteMeasure_iff_forall A hμ F F').mpr hA)
    ((hasDiscreteHausdorffCondI_iff_hasHausdorffCondIa c hμ0).mp hi)
    (hi.hasHausdorffCondIb hμ)
    ((hasDiscreteHausdorffCondII_iff_hasHausdorffCondII c hμ0 F).mp hii)
    ((hasDiscreteHausdorffCondIII_iff_hasHausdorffCondIII c hμ0).mp hiii) ?_
  exact hiv.congr fun x ↦ (integral_discreteMeasure_eq_tsum c hμ0 x (hi.1 x)).symm

/-- **Discrete regularity characterization for any fixed nontrivial Banach space `V`** under
conditions `(i_d)`–`(iii_d)`. -/
theorem isRegularDiscreteHausdorff_iff_of_nontrivial [Nontrivial V] {c : ℕ → S → 𝕜}
    {A : ℕ → S → S'} {μₙ : ℕ → ℝ} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hi : HasDiscreteHausdorffCondI c μₙ) (hii : HasDiscreteHausdorffCondII c μₙ F)
    (hiii : HasDiscreteHausdorffCondIII c μₙ) :
    IsRegularDiscreteHausdorff c A μₙ F F' V ↔
      Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1) := by
  have hμ0 : ∀ n, 0 ≤ μₙ n := fun n ↦ (hμ n).le
  rw [isRegularDiscreteHausdorff_iff_isRegularHausdorff c A hμ0 hi.1 F F' V,
    isRegularHausdorff_iff_tendsto_integral_one_of_nontrivial
      (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable)
      ((agreesWithFilters_discreteMeasure_iff_forall A hμ F F').mpr hA)
      ((hasDiscreteHausdorffCondI_iff_hasHausdorffCondIa c hμ0).mp hi)
      (hi.hasHausdorffCondIb hμ)
      ((hasDiscreteHausdorffCondII_iff_hasHausdorffCondII c hμ0 F).mp hii)
      ((hasDiscreteHausdorffCondIII_iff_hasHausdorffCondIII c hμ0).mp hiii)]
  exact tendsto_congr fun x ↦ integral_discreteMeasure_eq_tsum c hμ0 x (hi.1 x)

/-- **Discrete regularity corollary under condition `(v_d)` (sufficiency)**: if `F` has a
countable base, each `A n` maps `F` to `F'`, weights `μₙ` are positive and satisfy `(v_d)`, and
`(iv_d)` holds, then `discreteHausdorffTypeOp c A μₙ` is regular. -/
theorem discreteHausdorff_isRegular_of_condV {c : ℕ → S → 𝕜} {A : ℕ → S → S'} {μₙ : ℕ → ℝ}
    {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hv : HasDiscreteHausdorffCondV c μₙ)
    (hiv : Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1)) :
    IsRegularDiscreteHausdorff c A μₙ F F' V :=
  have hμ0 : ∀ n, 0 ≤ μₙ n := fun n ↦ (hμ n).le
  discreteHausdorff_isRegular_of_conds hμ hA (hv.hasDiscreteHausdorffCondI hμ0)
    (hv.hasDiscreteHausdorffCondII hμ0 F) (hv.hasDiscreteHausdorffCondIII hμ0) hiv

/-- **Discrete regularity characterization under condition `(v_d)`** for any fixed nontrivial
Banach space `V`. -/
theorem isRegularDiscreteHausdorff_iff_of_condV_of_nontrivial [Nontrivial V] {c : ℕ → S → 𝕜}
    {A : ℕ → S → S'} {μₙ : ℕ → ℝ} {F : Filter S} {F' : Filter S'} [F.IsCountablyGenerated]
    (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hv : HasDiscreteHausdorffCondV c μₙ) :
    IsRegularDiscreteHausdorff c A μₙ F F' V ↔
      Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1) :=
  have hμ0 : ∀ n, 0 ≤ μₙ n := fun n ↦ (hμ n).le
  isRegularDiscreteHausdorff_iff_of_nontrivial hμ hA (hv.hasDiscreteHausdorffCondI hμ0)
    (hv.hasDiscreteHausdorffCondII hμ0 F) (hv.hasDiscreteHausdorffCondIII hμ0)

end

universe u_d in
/-- **Discrete regularity characterization across all Banach spaces `V`** under conditions
`(i_d)`–`(iii_d)`. -/
theorem isRegularDiscreteHausdorff_iff {S S' : Type*} {𝕜 : Type u_d} [RCLike 𝕜]
    {c : ℕ → S → 𝕜} {A : ℕ → S → S'} {μₙ : ℕ → ℝ} {F : Filter S} {F' : Filter S'}
    [F.IsCountablyGenerated] (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hi : HasDiscreteHausdorffCondI c μₙ) (hii : HasDiscreteHausdorffCondII c μₙ F)
    (hiii : HasDiscreteHausdorffCondIII c μₙ) :
    (∀ (V : Type u_d) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularDiscreteHausdorff c A μₙ F F' V) ↔
      Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1) :=
  ⟨fun h ↦ (isRegularDiscreteHausdorff_iff_of_nontrivial hμ hA hi hii hiii).mp (h 𝕜),
    fun hiv _V _ _ _ _ ↦ discreteHausdorff_isRegular_of_conds hμ hA hi hii hiii hiv⟩

universe u_dv in
/-- **Discrete regularity characterization across all Banach spaces `V`** under condition
`(v_d)`. -/
theorem isRegularDiscreteHausdorff_iff_of_condV {S S' : Type*} {𝕜 : Type u_dv} [RCLike 𝕜]
    {c : ℕ → S → 𝕜} {A : ℕ → S → S'} {μₙ : ℕ → ℝ} {F : Filter S} {F' : Filter S'}
    [F.IsCountablyGenerated] (hμ : ∀ n, 0 < μₙ n) (hA : ∀ n : ℕ, Filter.map (A n) F = F')
    (hv : HasDiscreteHausdorffCondV c μₙ) :
    (∀ (V : Type u_dv) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] [CompleteSpace V],
      IsRegularDiscreteHausdorff c A μₙ F F' V) ↔
      Tendsto (fun x ↦ ∑' n, μₙ n • c n x) F (𝓝 1) :=
  ⟨fun h ↦ (isRegularDiscreteHausdorff_iff_of_condV_of_nontrivial hμ hA hv).mp (h 𝕜),
    fun hiv _V _ _ _ _ ↦ discreteHausdorff_isRegular_of_condV hμ hA hv hiv⟩

/-- Non-degenerate joint-hypothesis witness for discrete Hausdorff regularity: on `S = S' = ℝ`
with `F = F' = atTop`, weights `μₙ n = 2⁻¹ ^ n`, shifts `A n x = x + n`, and `x`-dependent
infinite-support kernel `c n x = (3 / 4) * (1 + (1 + x ^ 2)⁻¹) * 2⁻¹ ^ n`, all discrete
regularity conditions `(v_d)` and `(i_d)`–`(iv_d)` hold jointly and `discreteHausdorffTypeOp` is
regular on `ℝ`. -/
theorem discreteHausdorff_nontrivial_witness :
    let μₙ : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ n
    let A : ℕ → ℝ → ℝ := fun n x ↦ x + (n : ℝ)
    let c : ℕ → ℝ → ℝ := fun n x ↦ (3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹) * (2 : ℝ)⁻¹ ^ n
    (∀ n : ℕ, 0 < μₙ n) ∧
      (∀ n : ℕ, Filter.map (A n) atTop = atTop) ∧
      HasDiscreteHausdorffCondV c μₙ ∧
      HasDiscreteHausdorffCondI c μₙ ∧
      HasDiscreteHausdorffCondII c μₙ atTop ∧
      HasDiscreteHausdorffCondIII c μₙ ∧
      Tendsto (fun x : ℝ ↦ ∑' n, μₙ n • c n x) atTop (𝓝 1) ∧
      IsRegularDiscreteHausdorff c A μₙ atTop atTop ℝ := by
  intro μₙ A c
  have hμ_pos : ∀ n : ℕ, 0 < μₙ n := fun n ↦ pow_pos (by norm_num) n
  have hμ0 : ∀ n : ℕ, 0 ≤ μₙ n := fun n ↦ (hμ_pos n).le
  have hA : ∀ n : ℕ, Filter.map (A n) atTop = atTop := fun n ↦ Filter.map_add_atTop_eq (n : ℝ)
  have hanti : Antitone μₙ := fun m n hmn ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hlim : Tendsto μₙ atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgeom2 : Summable fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum2 : (∑' n : ℕ, (2 : ℝ)⁻¹ ^ n) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hc_nonneg : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ c n x := fun n x ↦ by
    dsimp only [c]
    positivity
  have hsum_c : ∀ x : ℝ, Summable fun n ↦ ‖c n x‖ := fun x ↦ by
    have h_eq : (fun n : ℕ ↦ ‖c n x‖) =
        fun n : ℕ ↦ ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹)) * (2 : ℝ)⁻¹ ^ n :=
      funext fun n ↦ Real.norm_of_nonneg (hc_nonneg n x)
    rw [h_eq]
    exact hgeom2.mul_left _
  have htsum_c_eq : ∀ x : ℝ,
      (∑' n : ℕ, ‖c n x‖) = (3 / 2 : ℝ) * (1 + (1 + x ^ 2)⁻¹) := fun x ↦ by
    have h_eq : (fun n : ℕ ↦ ‖c n x‖) =
        fun n : ℕ ↦ ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹)) * (2 : ℝ)⁻¹ ^ n :=
      funext fun n ↦ Real.norm_of_nonneg (hc_nonneg n x)
    rw [h_eq, tsum_mul_left, htsum2]
    ring
  have hbdd_c : ∀ x : ℝ, ∑' n : ℕ, ‖c n x‖ ≤ 3 := fun x ↦ by
    rw [htsum_c_eq x]
    have hinv_le : (1 + x ^ 2)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
    linarith
  have hv : HasDiscreteHausdorffCondV c μₙ := ⟨hanti, hlim, hsum_c, 3, hbdd_c⟩
  have hi : HasDiscreteHausdorffCondI c μₙ := hv.hasDiscreteHausdorffCondI hμ0
  have hii : HasDiscreteHausdorffCondII c μₙ atTop := hv.hasDiscreteHausdorffCondII hμ0 atTop
  have hiii : HasDiscreteHausdorffCondIII c μₙ := hv.hasDiscreteHausdorffCondIII hμ0
  have hgeom4 : Summable fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum4 : (∑' n : ℕ, (4 : ℝ)⁻¹ ^ n) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have h_prod_eq : ∀ x : ℝ,
      (∑' n : ℕ, μₙ n • c n x) = 1 + (1 + x ^ 2)⁻¹ := fun x ↦ by
    have hterm : (fun n : ℕ ↦ μₙ n • c n x) =
        fun n : ℕ ↦ ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹)) * (4 : ℝ)⁻¹ ^ n := by
      ext n
      simp only [μₙ, c, smul_eq_mul]
      have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n = (4 : ℝ)⁻¹ ^ n := by
        rw [← mul_pow]
        norm_num
      calc
        (2 : ℝ)⁻¹ ^ n * ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹) * (2 : ℝ)⁻¹ ^ n)
            = ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹)) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n) := by ring
        _ = ((3 / 4 : ℝ) * (1 + (1 + x ^ 2)⁻¹)) * (4 : ℝ)⁻¹ ^ n := by rw [hpow]
    rw [hterm, tsum_mul_left, htsum4]
    ring
  have hiv : Tendsto (fun x : ℝ ↦ ∑' n, μₙ n • c n x) atTop (𝓝 1) := by
    simp_rw [h_prod_eq]
    have hdenom : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
    have hinv : Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdenom
    simpa only [add_zero] using tendsto_const_nhds.add hinv
  have hreg : IsRegularDiscreteHausdorff c A μₙ atTop atTop ℝ :=
    discreteHausdorff_isRegular_of_condV hμ_pos hA hv hiv
  exact ⟨hμ_pos, hA, hv, hi, hii, hiii, hiv, hreg⟩

end DiscreteRegularityCorollaries

section HardyRogosinski

/-- Dilation map `(u, x) ↦ u * x` from `[0, 1] × (0, ∞)` to `[0, ∞)` for the continuous
Hausdorff (Rogosinski) operator. -/
def hardyMulMap (u : Set.Icc (0 : ℝ) 1) (x : Set.Ioi (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  ⟨u.1 * x.1, mul_nonneg u.2.1 x.2.le⟩

/-- Definitional unfolding of `hardyMulMap`. -/
theorem hardyMulMap_def :
    hardyMulMap = fun u x ↦ (⟨u.1 * x.1, mul_nonneg u.2.1 x.2.le⟩ : Set.Ici (0 : ℝ)) :=
  rfl

/-- Coordinate value of `hardyMulMap u x`. -/
@[simp, grind =]
theorem hardyMulMap_apply (u : Set.Icc (0 : ℝ) 1) (x : Set.Ioi (0 : ℝ)) :
    (hardyMulMap u x).1 = u.1 * x.1 :=
  rfl

/-- Continuity of `u ↦ hardyMulMap u x` for fixed `x ∈ (0, ∞)`. -/
theorem continuous_hardyMulMap_left (x : Set.Ioi (0 : ℝ)) :
    Continuous fun u ↦ hardyMulMap u x :=
  (continuous_subtype_val.mul continuous_const).subtype_mk _

/-- Measurability of `u ↦ hardyMulMap u x` for fixed `x ∈ (0, ∞)`. -/
theorem measurable_hardyMulMap_left (x : Set.Ioi (0 : ℝ)) :
    Measurable fun u ↦ hardyMulMap u x :=
  (continuous_hardyMulMap_left x).measurable

/-- Continuous Hausdorff (Rogosinski) operator `(H_μ f)(x) = ∫ u in [0, 1], f (u * x) ∂μ`
acting on functions `f : Set.Ici (0 : ℝ) → V` for `x ∈ (0, ∞)`. -/
noncomputable def hardyHausdorffOp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Set.Ici (0 : ℝ) → V) (x : Set.Ioi (0 : ℝ)) : V :=
  ∫ u, f (hardyMulMap u x) ∂μ

/-- Definitional unfolding of `hardyHausdorffOp`. -/
theorem hardyHausdorffOp_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Set.Ici (0 : ℝ) → V) :
    hardyHausdorffOp μ f = fun x ↦ ∫ u, f (hardyMulMap u x) ∂μ :=
  rfl

/-- Pointwise evaluation of `hardyHausdorffOp`. -/
@[simp, grind =]
theorem hardyHausdorffOp_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Set.Ici (0 : ℝ) → V) (x : Set.Ioi (0 : ℝ)) :
    hardyHausdorffOp μ f x = ∫ u, f (hardyMulMap u x) ∂μ :=
  rfl

/-- Expression of `hardyHausdorffOp` as a generic `hausdorffTypeOp` with constant kernel `1`. -/
theorem hardyHausdorffOp_eq_hausdorffTypeOp {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Set.Ici (0 : ℝ) → V) (x : Set.Ioi (0 : ℝ)) :
    hardyHausdorffOp μ f x = hausdorffTypeOp (fun _ _ ↦ (1 : 𝕜)) hardyMulMap μ f x := by
  simp only [hardyHausdorffOp_apply, hausdorffTypeOp_apply, one_smul]

/-- Expression of `hardyHausdorffOp` as a broad Hausdorff operator `broadHausdorffOp` with
constant kernel `1`. -/
theorem hardyHausdorffOp_eq_broadHausdorffOp {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : Set.Ici (0 : ℝ) → V) (x : Set.Ioi (0 : ℝ)) :
    hardyHausdorffOp μ f x = broadHausdorffOp (fun _ ↦ (1 : 𝕜)) hardyMulMap μ f x := by
  simp only [hardyHausdorffOp_apply, broadHausdorffOp_apply, one_smul]

/-- Value of `hardyHausdorffOp` on a constant function. -/
theorem hardyHausdorffOp_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (μ : Measure (Set.Icc (0 : ℝ) 1)) (c : V) (x : Set.Ioi (0 : ℝ)) :
    hardyHausdorffOp μ (fun _ ↦ c) x = μ.real Set.univ • c := by
  rw [hardyHausdorffOp_apply, integral_const]

/-- Bochner integrability of the `hardyHausdorffOp` integrand when `μ` is finite, `f` is bounded,
and `u ↦ f (hardyMulMap u x)` is `μ`-a.e. strongly measurable. -/
theorem integrable_hardyHausdorffOp_integrand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] {f : Set.Ici (0 : ℝ) → V}
    {x : Set.Ioi (0 : ℝ)} (hf_bdd : ∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C)
    (hf_meas : AEStronglyMeasurable (fun u ↦ f (hardyMulMap u x)) μ) :
    Integrable (fun u ↦ f (hardyMulMap u x)) μ := by
  simpa only [one_smul] using
    integrable_hausdorffTypeOp_integrand (𝕜 := ℝ) (Φ := fun _ _ ↦ (1 : ℝ))
      (integrable_const (1 : ℝ)) hf_bdd hf_meas

/-- Ambient real-line form of the continuous Hausdorff (Rogosinski) operator
`(H_μ f)(x) = ∫ u in [0, 1], f (u * x) ∂μ` for `f : ℝ → V` and `x : ℝ`. -/
noncomputable def hardyHausdorffOpReal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : ℝ → V) (x : ℝ) : V :=
  ∫ u, f (u.1 * x) ∂μ

/-- Definitional unfolding of `hardyHausdorffOpReal`. -/
theorem hardyHausdorffOpReal_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : ℝ → V) :
    hardyHausdorffOpReal μ f = fun x ↦ ∫ u, f (u.1 * x) ∂μ :=
  rfl

/-- Pointwise evaluation of `hardyHausdorffOpReal`. -/
@[simp, grind =]
theorem hardyHausdorffOpReal_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : ℝ → V) (x : ℝ) :
    hardyHausdorffOpReal μ f x = ∫ u, f (u.1 * x) ∂μ :=
  rfl

/-- Compatibility of `hardyHausdorffOpReal` with `hardyHausdorffOp` on `x ∈ (0, ∞)`. -/
theorem hardyHausdorffOpReal_eq_hardyHausdorffOp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure (Set.Icc (0 : ℝ) 1)) (f : ℝ → V) (x : Set.Ioi (0 : ℝ)) :
    hardyHausdorffOpReal μ f x.1 = hardyHausdorffOp μ (fun y : Set.Ici (0 : ℝ) ↦ f y.1) x :=
  rfl

/-- Regularity of the continuous Hausdorff (Rogosinski) operator `hardyHausdorffOp μ` as
`x → +∞` with respect to a normed space `V`. -/
def IsRegularHardy (μ : Measure (Set.Icc (0 : ℝ) 1)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (f : Set.Ici (0 : ℝ) → V), (∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C) →
    (∀ x : Set.Ioi (0 : ℝ), AEStronglyMeasurable (fun u ↦ f (hardyMulMap u x)) μ) →
    ∀ l : V, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) →
      Tendsto (hardyHausdorffOp μ f) (Filter.comap Subtype.val atTop) (𝓝 l)

/-- Definitional unfolding of `IsRegularHardy`. -/
theorem isRegularHardy_def (μ : Measure (Set.Icc (0 : ℝ) 1)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsRegularHardy μ V =
      (∀ (f : Set.Ici (0 : ℝ) → V), (∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C) →
        (∀ x : Set.Ioi (0 : ℝ), AEStronglyMeasurable (fun u ↦ f (hardyMulMap u x)) μ) →
        ∀ l : V, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) →
          Tendsto (hardyHausdorffOp μ f) (Filter.comap Subtype.val atTop) (𝓝 l)) :=
  rfl

/-- Characterization of `IsRegularHardy`. -/
@[simp, grind =]
theorem isRegularHardy_iff (μ : Measure (Set.Icc (0 : ℝ) 1)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    IsRegularHardy μ V ↔
      ∀ (f : Set.Ici (0 : ℝ) → V), (∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C) →
        (∀ x : Set.Ioi (0 : ℝ), AEStronglyMeasurable (fun u ↦ f (hardyMulMap u x)) μ) →
        ∀ l : V, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) →
          Tendsto (hardyHausdorffOp μ f) (Filter.comap Subtype.val atTop) (𝓝 l) :=
  Iff.rfl

/-- Equivalence between `IsRegularHardy μ V` and `IsRegularHausdorff` for constant kernel `1`
and dilation `hardyMulMap`. -/
theorem isRegularHardy_iff_isRegularHausdorff (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace 𝕜 V] :
    IsRegularHardy μ V ↔
      IsRegularHausdorff (fun _ _ ↦ (1 : 𝕜)) hardyMulMap μ
        (Filter.comap Subtype.val atTop) (Filter.comap Subtype.val atTop) V := by
  simp only [isRegularHardy_iff, isRegularHausdorff_iff]
  refine forall₅_congr fun f _ _ l _ ↦ ?_
  simp only [show hausdorffTypeOp (fun _ _ ↦ (1 : 𝕜)) hardyMulMap μ f = hardyHausdorffOp μ f from
    funext fun x ↦ (hardyHausdorffOp_eq_hausdorffTypeOp μ f x).symm]

private lemma neBot_comap_val_Ioi_atTop :
    (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop).NeBot := by
  refine Filter.comap_neBot fun s hs ↦ ?_
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp hs
  exact ⟨⟨max M 1, zero_lt_one.trans_le (le_max_right M 1)⟩, hM _ (le_max_left M 1)⟩

/-- Verification of kernel condition `(i)` for the constant-one kernel on `[0, 1]` with a finite
measure `μ`. -/
theorem hasHausdorffCondI_hardy (𝕜 : Type*) {S : Type*} [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    HasHausdorffCondI (fun (_ : Set.Icc (0 : ℝ) 1) (_ : S) ↦ (1 : 𝕜)) μ := by
  refine ⟨?_, (hasHausdorffCondIb_iff_exists _).mpr fun _ ↦ ⟨1, fun _ ↦ by simp⟩⟩
  rw [hasHausdorffCondIa_iff]
  simp only [eNorm_one, lintegral_const, one_mul]
  exact (iSup_le fun _ ↦ le_rfl).trans_lt (measure_lt_top μ univ)

/-- Verification of kernel condition `(ii)` for the constant-one kernel on `[0, 1]` with a finite
measure `μ`. -/
theorem hasHausdorffCondII_hardy (𝕜 : Type*) {S : Type*} [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] (F : Filter S) :
    HasHausdorffCondII (fun (_ : Set.Icc (0 : ℝ) 1) (_ : S) ↦ (1 : 𝕜)) μ F :=
  hasHausdorffCondII_of_isFiniteMeasure _ F

/-- Verification of kernel condition `(iii)` for the constant-one kernel on `[0, 1]`. -/
theorem hasHausdorffCondIII_hardy (𝕜 : Type*) {S : Type*} [RCLike 𝕜]
    (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    HasHausdorffCondIII (fun (_ : Set.Icc (0 : ℝ) 1) (_ : S) ↦ (1 : 𝕜)) μ :=
  hasHausdorffCondIII_of_bdd ⟨1, fun _ _ ↦ by simp⟩

/-- Filter agreement characterization for the continuous Hausdorff dilation map `hardyMulMap`. -/
theorem agreesWithFilters_hardy_iff (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    AgreesWithFilters hardyMulMap μ
        (Filter.comap Subtype.val atTop) (Filter.comap Subtype.val atTop) ↔
      μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 :=
  agreesWithFilters_mul_Icc_zero_one_iff μ

/-- Normalization condition `(iv)` for the continuous Hausdorff operator is equivalent to
`μ Set.univ = 1`. -/
theorem tendsto_integral_hardy_iff (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun _ : Set.Ioi (0 : ℝ) ↦ ∫ _ : Set.Icc (0 : ℝ) 1, (1 : 𝕜) ∂μ)
        (Filter.comap Subtype.val atTop) (𝓝 1) ↔
      μ Set.univ = 1 := by
  have hnb : (Filter.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atTop).NeBot :=
    neBot_comap_val_Ioi_atTop
  rw [integral_const, tendsto_const_nhds_iff, ← Algebra.algebraMap_eq_smul_one,
    ← map_one (algebraMap ℝ 𝕜), (algebraMap ℝ 𝕜).injective.eq_iff]
  exact ENNReal.toReal_eq_one_iff (μ Set.univ)

/-- **Continuous Hausdorff example**: for any finite measure `μ` on `[0, 1]` and constant kernel
`Φ ≡ 1`, the source filter has a countable base, conditions `(i)`–`(iii)` hold, filter
agreement holds if and only if `μ {0} = 0`, and condition `(iv)` holds if and only if
`μ Set.univ = 1`. -/
theorem example_hardy (𝕜 : Type*) [RCLike 𝕜] (μ : Measure (Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    let F : Filter (Set.Ioi (0 : ℝ)) := Filter.comap Subtype.val atTop
    let F' : Filter (Set.Ici (0 : ℝ)) := Filter.comap Subtype.val atTop
    let Φ : Set.Icc (0 : ℝ) 1 → Set.Ioi (0 : ℝ) → 𝕜 := fun _ _ ↦ 1
    F.IsCountablyGenerated ∧ HasHausdorffCondI Φ μ ∧ HasHausdorffCondII Φ μ F ∧
      HasHausdorffCondIII Φ μ ∧
      (AgreesWithFilters hardyMulMap μ F F' ↔ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0) ∧
      (Tendsto (fun x ↦ ∫ u, Φ u x ∂μ) F (𝓝 1) ↔ μ Set.univ = 1) :=
  ⟨inferInstance, hasHausdorffCondI_hardy 𝕜 μ, hasHausdorffCondII_hardy 𝕜 μ _,
    hasHausdorffCondIII_hardy 𝕜 μ, agreesWithFilters_hardy_iff μ,
    tendsto_integral_hardy_iff 𝕜 μ⟩

/-- **Rogosinski's regularity theorem (sufficiency)**: if `μ` is a finite measure on `[0, 1]`
satisfying `μ Set.univ = 1` and `μ {0} = 0`, then `hardyHausdorffOp μ` is regular for every
real Banach space `V`. -/
theorem rogosinski_isRegular_of_prob_of_zero {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (h1 : μ Set.univ = 1)
    (h0 : μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] :
    IsRegularHardy μ V := by
  rw [isRegularHardy_iff_isRegularHausdorff ℝ μ V]
  obtain ⟨_, hi, hii, hiii, hagree, hiv⟩ := example_hardy ℝ μ
  exact hausdorff_isRegular_of_conds (fun _ ↦ aestronglyMeasurable_const)
    (hagree.mpr h0) hi.1 hi.2 hii hiii (hiv.mpr h1)

private lemma rogosinski_necessity_of_continuous {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [Nontrivial V]
    (hreg_cont : ∀ (f : Set.Ici (0 : ℝ) → V), Continuous f →
      (∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C) →
      ∀ l : V, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) →
        Tendsto (hardyHausdorffOp μ f) (Filter.comap Subtype.val atTop) (𝓝 l)) :
    μ Set.univ = 1 ∧ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  let F : Filter (Set.Ioi (0 : ℝ)) := Filter.comap Subtype.val atTop
  let F' : Filter (Set.Ici (0 : ℝ)) := Filter.comap Subtype.val atTop
  let z₀ : Set.Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hnb : F.NeBot := neBot_comap_val_Ioi_atTop
  obtain ⟨l, hl⟩ := exists_ne (0 : V)
  have h1 : μ Set.univ = 1 := by
    have hconst := hreg_cont (fun _ ↦ l) continuous_const ⟨‖l‖, fun _ ↦ le_rfl⟩ l
      tendsto_const_nhds
    have hconst' : Tendsto (fun _ : Set.Ioi (0 : ℝ) ↦ μ.real Set.univ • l) F (𝓝 l) :=
      hconst.congr fun x ↦ hardyHausdorffOp_const μ l x
    have hsmul : μ.real Set.univ • l = l := tendsto_const_nhds_iff.mp hconst'
    have hsub : (μ.real Set.univ - 1) • l = 0 := by rw [sub_smul, one_smul, hsmul, sub_self]
    have hreal : μ.real Set.univ = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hl)
    exact (ENNReal.toReal_eq_one_iff (μ Set.univ)).mp hreal
  refine ⟨h1, ?_⟩
  let g : Set.Ici (0 : ℝ) → ℝ := fun y ↦ max (1 - y.1) 0
  have hg_cont : Continuous g :=
    (continuous_const.sub continuous_subtype_val).max continuous_const
  have hg_nonneg : ∀ y : Set.Ici (0 : ℝ), 0 ≤ g y := fun y ↦ le_max_right _ _
  have hg_le_one : ∀ y : Set.Ici (0 : ℝ), g y ≤ 1 := fun y ↦
    max_le (sub_le_self 1 y.2) zero_le_one
  let f : Set.Ici (0 : ℝ) → V := fun y ↦ g y • l
  have hf_cont : Continuous f := hg_cont.smul continuous_const
  have hf_bdd : ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ ‖l‖ := fun y ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hg_nonneg y)]
    exact mul_le_of_le_one_left (norm_nonneg l) (hg_le_one y)
  have hf_tend : Tendsto f F' (𝓝 0) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [Filter.mem_comap.mpr ⟨Set.Ici 1, Filter.Ici_mem_atTop 1, fun _ h ↦ h⟩]
        with y hy
      have hy0 : g y = 0 := max_eq_right (sub_nonpos.mpr hy)
      simp [f, hy0]
  have htf := hreg_cont f hf_cont ⟨‖l‖, hf_bdd⟩ 0 hf_tend
  have hdct : Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ ∫ u, f (hardyMulMap u x) ∂μ) F
      (𝓝 (∫ u, ({z₀} : Set (Set.Icc (0 : ℝ) 1)).indicator (fun _ ↦ l) u ∂μ)) := by
    refine tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun x ↦
        (hf_cont.comp (continuous_hardyMulMap_left x)).aestronglyMeasurable)
      ⟨‖l‖, Eventually.of_forall fun x ↦ ae_of_all _ fun u ↦ hf_bdd (hardyMulMap u x)⟩
      (ae_of_all _ fun u ↦ ?_)
    by_cases hu : u = z₀
    · subst hu
      rw [Set.indicator_singleton, Pi.single_eq_same]
      refine tendsto_const_nhds.congr fun x ↦ ?_
      simp [f, g, hardyMulMap, z₀]
    · rw [Set.indicator_singleton, Pi.single_eq_of_ne hu]
      have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 fun h0 ↦ hu (Subtype.ext h0.symm)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.mem_comap.mpr
        ⟨Set.Ici (1 / u.1), Filter.Ici_mem_atTop (1 / u.1), fun _ h ↦ h⟩] with x hx
      have hmul : 1 ≤ u.1 * x.1 := by
        calc
          1 = u.1 * (1 / u.1) := by field_simp
          _ ≤ u.1 * x.1 := mul_le_mul_of_nonneg_left hx hu_pos.le
      simp [f, g, hardyMulMap, max_eq_right (sub_nonpos.mpr hmul)]
  have hind : ∫ u, ({z₀} : Set (Set.Icc (0 : ℝ) 1)).indicator (fun _ ↦ l) u ∂μ =
      μ.real {z₀} • l := by
    rw [integral_indicator (measurableSet_singleton z₀), setIntegral_const]
  rw [hind] at hdct
  have heq_zero : μ.real {z₀} • l = 0 := tendsto_nhds_unique hdct htf
  have hreal0 : μ.real {z₀} = 0 := (smul_eq_zero.mp heq_zero).resolve_right hl
  exact ((ENNReal.toReal_eq_zero_iff (μ {z₀})).mp hreal0).resolve_right (measure_ne_top μ {z₀})

/-- **Rogosinski's regularity theorem (for any fixed nontrivial Banach space `V`)**:
`hardyHausdorffOp μ` is regular if and only if `μ Set.univ = 1` and `μ {0} = 0`. -/
theorem rogosinski_isRegular_iff_of_nontrivial {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Nontrivial V] :
    IsRegularHardy μ V ↔
      μ Set.univ = 1 ∧ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  refine ⟨fun hreg ↦ rogosinski_necessity_of_continuous (V := V)
      fun f hf_cont hf_bdd l hfl ↦ ?_,
    fun ⟨h1, h0⟩ ↦ rogosinski_isRegular_of_prob_of_zero h1 h0 V⟩
  exact hreg f hf_bdd (fun x ↦ (hf_cont.comp (continuous_hardyMulMap_left x)).aestronglyMeasurable)
    l hfl

/-- **Rogosinski's regularity theorem (strong continuous-test version)**: even regularity
restricted to bounded *continuous* functions `f : [0, ∞) → V` (for any nontrivial Banach space `V`)
is equivalent to `μ Set.univ = 1` and `μ {0} = 0`. -/
theorem rogosinski_isRegular_continuous_iff_of_nontrivial {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Nontrivial V] :
    (∀ (f : Set.Ici (0 : ℝ) → V), Continuous f →
      (∃ C : ℝ, ∀ y : Set.Ici (0 : ℝ), ‖f y‖ ≤ C) →
      ∀ l : V, Tendsto f (Filter.comap Subtype.val atTop) (𝓝 l) →
        Tendsto (hardyHausdorffOp μ f) (Filter.comap Subtype.val atTop) (𝓝 l)) ↔
      μ Set.univ = 1 ∧ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 :=
  ⟨rogosinski_necessity_of_continuous, fun ⟨h1, h0⟩ f hf_cont hf_bdd l hfl ↦
    rogosinski_isRegular_of_prob_of_zero h1 h0 V f hf_bdd
      (fun x ↦ (hf_cont.comp (continuous_hardyMulMap_left x)).aestronglyMeasurable) l hfl⟩

universe u_h in
/-- **Rogosinski's regularity theorem across all Banach spaces `V`**:
`(∀ V, IsRegularHardy μ V) ↔ μ Set.univ = 1 ∧ μ {0} = 0`. -/
theorem rogosinski_isRegular_iff {μ : Measure (Set.Icc (0 : ℝ) 1)} [IsFiniteMeasure μ] :
    (∀ (V : Type u_h) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      IsRegularHardy μ V) ↔
      μ Set.univ = 1 ∧ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 :=
  ⟨fun h ↦ (rogosinski_isRegular_iff_of_nontrivial (ULift.{u_h} ℝ)).mp (h (ULift.{u_h} ℝ)),
    fun ⟨h1, h0⟩ V _ _ _ ↦ rogosinski_isRegular_of_prob_of_zero h1 h0 V⟩

private lemma tendsto_atTop_iff_comap_Ioi {α : Type*} {l : Filter α} (g : ℝ → α) :
    Tendsto g atTop l ↔
      Tendsto (fun x : Set.Ioi (0 : ℝ) ↦ g x.1) (Filter.comap Subtype.val atTop) l := by
  refine ⟨fun hg ↦ hg.comp Filter.tendsto_comap, fun hg s hs ↦ ?_⟩
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp (hg hs)
  obtain ⟨M, hM⟩ := Filter.mem_atTop_sets.mp ht
  refine Filter.mem_atTop_sets.mpr ⟨max M 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right M 1).trans hx)
  exact @hsub ⟨x, hx_pos⟩ (hM x ((le_max_left M 1).trans hx))

/-- Ambient real-line Rogosinski regularity (sufficiency): if `μ Set.univ = 1` and `μ {0} = 0`,
then for any `f : ℝ → V` bounded on `[0, ∞)` with `u ↦ f (u * x)` `μ`-a.e. strongly measurable
for all `x > 0`, `f x → l` as `x → +∞` implies `hardyHausdorffOpReal μ f x → l` as `x → +∞`. -/
theorem rogosinski_tendsto_real_of_prob_of_zero {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (h1 : μ Set.univ = 1)
    (h0 : μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {f : ℝ → V} (hf_bdd : ∃ C : ℝ, ∀ y : ℝ, 0 ≤ y → ‖f y‖ ≤ C)
    (hf_meas : ∀ x : ℝ, 0 < x → AEStronglyMeasurable (fun u : Set.Icc (0 : ℝ) 1 ↦ f (u.1 * x)) μ)
    {l : V} (hfl : Tendsto f atTop (𝓝 l)) :
    Tendsto (hardyHausdorffOpReal μ f) atTop (𝓝 l) := by
  obtain ⟨C, hC⟩ := hf_bdd
  rw [tendsto_atTop_iff_comap_Ioi]
  exact rogosinski_isRegular_of_prob_of_zero h1 h0 V (fun y : Set.Ici (0 : ℝ) ↦ f y.1)
    ⟨C, fun y ↦ hC y.1 y.2⟩ (fun x ↦ hf_meas x.1 x.2) l (hfl.comp Filter.tendsto_comap)

/-- Ambient real-line Rogosinski regularity characterization for any fixed nontrivial Banach
space `V`. -/
theorem rogosinski_tendsto_real_iff_of_nontrivial {μ : Measure (Set.Icc (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [Nontrivial V] :
    (∀ (f : ℝ → V), Continuous f → (∃ C : ℝ, ∀ y : ℝ, 0 ≤ y → ‖f y‖ ≤ C) →
      ∀ l : V, Tendsto f atTop (𝓝 l) → Tendsto (hardyHausdorffOpReal μ f) atTop (𝓝 l)) ↔
      μ Set.univ = 1 ∧ μ {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  refine ⟨fun hreg ↦ rogosinski_necessity_of_continuous (V := V) fun f hf_cont hf_bdd l hfl ↦ ?_,
    fun ⟨h1, h0⟩ f hf_cont hf_bdd l hfl ↦ rogosinski_tendsto_real_of_prob_of_zero h1 h0 hf_bdd
      (fun x _ ↦ (hf_cont.comp (continuous_subtype_val.mul continuous_const)).aestronglyMeasurable)
      hfl⟩
  obtain ⟨C, hC⟩ := hf_bdd
  let g : ℝ → V := fun y ↦ f ⟨max y 0, le_max_right y 0⟩
  have hg_cont : Continuous g := hf_cont.comp ((continuous_id.max continuous_const).subtype_mk _)
  have hg_bdd : ∀ y : ℝ, 0 ≤ y → ‖g y‖ ≤ C := fun y _ ↦ hC _
  have hg_tend : Tendsto g atTop (𝓝 l) := by
    have hcomp : Tendsto (fun y : ℝ ↦ (⟨max y 0, le_max_right y 0⟩ : Set.Ici (0 : ℝ)))
        atTop (Filter.comap Subtype.val atTop) :=
      Filter.tendsto_comap_iff.mpr (Filter.tendsto_atTop_mono (fun y : ℝ ↦ le_max_left y 0)
        tendsto_id)
    exact hfl.comp hcomp
  have hg_hardy := (tendsto_atTop_iff_comap_Ioi (hardyHausdorffOpReal μ g)).mp
    (hreg g hg_cont ⟨C, hg_bdd⟩ l hg_tend)
  refine hg_hardy.congr fun x ↦ ?_
  simp only [hardyHausdorffOpReal_apply, hardyHausdorffOp_apply]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  have hnonneg : 0 ≤ u.1 * x.1 := mul_nonneg u.2.1 x.2.le
  simp only [g, hardyMulMap, max_eq_left hnonneg]

end HardyRogosinski

section Benchmarks

/-- Normalized Lebesgue (uniform) measure on `[0, 1]`, corresponding to the continuous Cesàro
`(C, 1)` mean. -/
noncomputable def uniformIccMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

/-- Total mass of `uniformIccMeasure` on `[0, 1]` is `1`. -/
theorem uniformIccMeasure_univ : uniformIccMeasure Set.univ = 1 := by
  rw [uniformIccMeasure, Measure.comap_apply Subtype.val Subtype.coe_injective
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' volume
    MeasurableSet.univ, Set.image_univ, Subtype.range_coe_subtype]
  change volume (Set.Icc (0 : ℝ) 1) = 1
  rw [Real.volume_Icc]
  norm_num

/-- `uniformIccMeasure` gives zero mass to `{0}`. -/
theorem uniformIccMeasure_singleton_zero :
    uniformIccMeasure {⟨0, left_mem_Icc.mpr zero_le_one⟩} = 0 := by
  rw [uniformIccMeasure, Measure.comap_apply Subtype.val Subtype.coe_injective
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image' volume
    (MeasurableSet.singleton _), Set.image_singleton, Real.volume_singleton]

/-- `uniformIccMeasure` is a finite measure on `[0, 1]`. -/
theorem isFiniteMeasure_uniformIccMeasure : IsFiniteMeasure uniformIccMeasure :=
  ⟨by rw [uniformIccMeasure_univ]; exact ENNReal.one_lt_top⟩

/-- Positive benchmark: the continuous Cesàro `(C, 1)` operator associated with
`uniformIccMeasure` is regular for every real Banach space `V`. -/
theorem isRegularHardy_uniformIccMeasure (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] : IsRegularHardy uniformIccMeasure V := by
  let _ : IsFiniteMeasure uniformIccMeasure := isFiniteMeasure_uniformIccMeasure
  exact rogosinski_isRegular_of_prob_of_zero uniformIccMeasure_univ
    uniformIccMeasure_singleton_zero V

/-- Negative benchmark for `μ {0} = 0`: the Dirac probability measure at `0 ∈ [0, 1]` has total
mass `1`, yet is not Hardy-regular. -/
theorem not_isRegularHardy_dirac_zero :
    ¬ IsRegularHardy (Measure.dirac (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) ℝ := by
  rw [rogosinski_isRegular_iff_of_nontrivial ℝ]
  simp

/-- Negative benchmark for `μ [0, 1] = 1`: `2 • uniformIccMeasure` assigns zero mass to `{0}`, yet
fails normalization and is not Hardy-regular. -/
theorem not_isRegularHardy_two_smul_uniformIccMeasure :
    ¬ IsRegularHardy ((2 : ℝ≥0∞) • uniformIccMeasure) ℝ := by
  have _ : IsFiniteMeasure uniformIccMeasure := isFiniteMeasure_uniformIccMeasure
  have _ : IsFiniteMeasure ((2 : ℝ≥0∞) • uniformIccMeasure) :=
    ⟨by simp [uniformIccMeasure_univ]⟩
  rw [rogosinski_isRegular_iff_of_nontrivial ℝ]
  simp [uniformIccMeasure_univ]

end Benchmarks

end Papers.arxiv_2508_01452
