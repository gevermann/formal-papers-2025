module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   Mehtaab Sawhney, "On random matrices with large corank", arXiv:2510.12933,
   https://arxiv.org/abs/2510.12933. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.DiscreteRandomMatrix.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.LinearAlgebra.Matrix.Rank
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Core Definitions for Random Matrices with Large Corank

Shared objects for *On random matrices with large corank* under standard Lean axioms:

- `lazyRademacherMeasure`, `lazyRademacherRatMeasure`, `lazyRademacherVecLaw`: $p$-lazy Rademacher
  measures on $\mathbb{R}$ and $\mathbb{Q}$, $p = 1/2$ bridge to `rademacherMeasure`, and
  $\mu_p^{\otimes n}$.
- `subspaceProb`, `codimSubspaces`, `thinSubspaces`, `thickSubspaces`, `pmOneZeroFinset`,
  `spannedSubspaces`: $\rho_V$,
  $\mathcal{V} = \mathcal{V}_{\mathrm{thin}} \sqcup \mathcal{V}_{\mathrm{thick}}$, and subspaces
  spanned by $\{-1, 0, 1\}^n$ vectors.
- `matrix_rank_rat_cast_eq`, `matrix_det_eq_zero_iff_rank_lt`: matrix rank over $\mathbb{Q}$
  and $\mathbb{R}$.
- `torusSlice`, `torusCompress`: torus slices $S_\theta$ and repaired compression $\pi_i(S)$.
-/

public section

namespace Papers.arxiv_2510_12933
section LazyRademacher
open MeasureTheory Set
open scoped ENNReal NNReal

/-- The $p$-lazy Rademacher measure $\mu_p = p \delta_1 + p \delta_{-1} + (1 - 2p) \delta_0$ on
$\mathbb{R}$, taking values $1$ and $-1$ with mass $p_+$ each and $0$ with mass $(1 - 2p)_+$. -/
noncomputable def lazyRademacherMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac (-1) +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac 0

lemma lazyRademacherMeasure_def (p : ℝ) :
    lazyRademacherMeasure p =
      ENNReal.ofReal p • Measure.dirac 1 + ENNReal.ofReal p • Measure.dirac (-1) +
        ENNReal.ofReal (1 - 2 * p) • Measure.dirac 0 := by rfl

instance isFiniteMeasure_lazyRademacherMeasure (p : ℝ) :
    IsFiniteMeasure (lazyRademacherMeasure p) := by
  refine ⟨?_⟩
  simp only [lazyRademacherMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

lemma isProbabilityMeasure_lazyRademacherMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsProbabilityMeasure (lazyRademacherMeasure p) := by
  refine ⟨?_⟩
  simp only [lazyRademacherMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 hp0, ← ENNReal.ofReal_add (add_nonneg hp0 hp0) (by linarith),
    show p + p + (1 - 2 * p) = 1 by ring, ENNReal.ofReal_one]

lemma lazyRademacherMeasure_half :
    lazyRademacherMeasure (1 / 2) = TauCeti.Probability.rademacherMeasure := by
  ext s _
  simp [lazyRademacherMeasure, TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply,
    ENNReal.smul_def, add_comm]

@[simp]
lemma lazyRademacherMeasure_singleton (p x : ℝ) :
    lazyRademacherMeasure p {x} =
      if x = 1 ∨ x = -1 then ENNReal.ofReal p
      else if x = 0 then ENNReal.ofReal (1 - 2 * p) else 0 := by
  rw [lazyRademacherMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  rcases eq_or_ne x 1 with rfl | hx1; · norm_num
  rcases eq_or_ne x (-1) with rfl | hxneg; · norm_num
  rcases eq_or_ne x 0 with rfl | hx0; · norm_num
  simp [hx1, hxneg, hx0]

lemma lazyRademacherMeasure_singleton_one (p : ℝ) :
    lazyRademacherMeasure p {1} = ENNReal.ofReal p := by simp
lemma lazyRademacherMeasure_singleton_neg_one (p : ℝ) :
    lazyRademacherMeasure p {-1} = ENNReal.ofReal p := by simp
lemma lazyRademacherMeasure_singleton_zero (p : ℝ) :
    lazyRademacherMeasure p {0} = ENNReal.ofReal (1 - 2 * p) := by simp
lemma lazyRademacherMeasure_singleton_of_ne (p : ℝ) {a : ℝ}
    (ha1 : a ≠ 1) (ha_neg : a ≠ -1) (ha0 : a ≠ 0) :
    lazyRademacherMeasure p {a} = 0 := by simp [ha1, ha_neg, ha0]

lemma lazyRademacherMeasure_real_singleton_one {p : ℝ} (hp0 : 0 ≤ p) :
    (lazyRademacherMeasure p).real {1} = p := by simp [Measure.real, ENNReal.toReal_ofReal hp0]
lemma lazyRademacherMeasure_real_singleton_neg_one {p : ℝ} (hp0 : 0 ≤ p) :
    (lazyRademacherMeasure p).real {-1} = p := by simp [Measure.real, ENNReal.toReal_ofReal hp0]
lemma lazyRademacherMeasure_real_singleton_zero {p : ℝ} (hp1 : p ≤ 1 / 2) :
    (lazyRademacherMeasure p).real {0} = 1 - 2 * p := by
  simp [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * p by linarith)]
lemma lazyRademacherMeasure_real_singleton_of_ne (p : ℝ) {a : ℝ}
    (ha1 : a ≠ 1) (ha_neg : a ≠ -1) (ha0 : a ≠ 0) :
    (lazyRademacherMeasure p).real {a} = 0 := by simp [Measure.real, ha1, ha_neg, ha0]

lemma lazyRademacherMeasure_compl_pmOneZero (p : ℝ) :
    lazyRademacherMeasure p ({(-1 : ℝ), 0, 1} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet (({(-1 : ℝ), 0, 1} : Set ℝ)ᶜ) :=
    ((measurableSet_singleton (-1 : ℝ)).union
      ((measurableSet_singleton 0).union (measurableSet_singleton 1))).compl
  simp [lazyRademacherMeasure, Measure.dirac_apply' _ hm]

lemma maxPointMass_lazyRademacherMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    maxPointMass (lazyRademacherMeasure p) = max p (1 - 2 * p) := by
  have : IsProbabilityMeasure (lazyRademacherMeasure p) :=
    isProbabilityMeasure_lazyRademacherMeasure hp0 hp1
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [maxPointMass_le_iff]
    intro a
    by_cases ha1 : a = 1
    · subst ha1; rw [lazyRademacherMeasure_real_singleton_one hp0]; exact le_max_left _ _
    · by_cases ha_neg : a = -1
      · subst ha_neg; rw [lazyRademacherMeasure_real_singleton_neg_one hp0]; exact le_max_left _ _
      · by_cases ha0 : a = 0
        · subst ha0; rw [lazyRademacherMeasure_real_singleton_zero hp1]; exact le_max_right _ _
        · rw [lazyRademacherMeasure_real_singleton_of_ne p ha1 ha_neg ha0]
          exact le_max_of_le_left hp0
  · simpa [lazyRademacherMeasure_real_singleton_one hp0] using
      measureReal_singleton_le_maxPointMass (lazyRademacherMeasure p) 1
  · simpa [lazyRademacherMeasure_real_singleton_zero hp1] using
      measureReal_singleton_le_maxPointMass (lazyRademacherMeasure p) 0

lemma maxPointMass_lazyRademacherMeasure_eq_one_sub_two_mul {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 3) :
    maxPointMass (lazyRademacherMeasure p) = 1 - 2 * p := by
  rw [maxPointMass_lazyRademacherMeasure hp0 (hp1.trans (by norm_num)),
    max_eq_right (by linarith)]

@[simp]
lemma integrable_lazyRademacherMeasure {E : Type*} [NormedAddCommGroup E] (p : ℝ) (f : ℝ → E) :
    Integrable f (lazyRademacherMeasure p) := by
  rw [lazyRademacherMeasure]
  exact (((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

lemma integral_lazyRademacherMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (f : ℝ → E) :
    ∫ x, f x ∂(lazyRademacherMeasure p) = p • f 1 + p • f (-1) + (1 - 2 * p) • f 0 := by
  have hi (a : ℝ) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [lazyRademacherMeasure, integral_add_measure ((hi 1 p).add_measure (hi (-1) p)) (hi 0 _),
    integral_add_measure (hi 1 p) (hi (-1) p)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * p by linarith)]

/-- The $p$-lazy Rademacher measure on $\mathbb{Q}$, with mass $p_+$ at $\pm 1$ and mass
$(1 - 2p)_+$ at $0$. -/
noncomputable def lazyRademacherRatMeasure (p : ℝ) : Measure ℚ :=
  ENNReal.ofReal p • Measure.dirac (1 : ℚ) + ENNReal.ofReal p • Measure.dirac (-1 : ℚ) +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℚ)

lemma lazyRademacherRatMeasure_def (p : ℝ) :
    lazyRademacherRatMeasure p =
      ENNReal.ofReal p • Measure.dirac (1 : ℚ) + ENNReal.ofReal p • Measure.dirac (-1 : ℚ) +
        ENNReal.ofReal (1 - 2 * p) • Measure.dirac (0 : ℚ) := by rfl

instance isFiniteMeasure_lazyRademacherRatMeasure (p : ℝ) :
    IsFiniteMeasure (lazyRademacherRatMeasure p) := by
  refine ⟨?_⟩
  simp only [lazyRademacherRatMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩

lemma isProbabilityMeasure_lazyRademacherRatMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsProbabilityMeasure (lazyRademacherRatMeasure p) := by
  refine ⟨?_⟩
  simp only [lazyRademacherRatMeasure, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 hp0, ← ENNReal.ofReal_add (add_nonneg hp0 hp0) (by linarith),
    show p + p + (1 - 2 * p) = 1 by ring, ENNReal.ofReal_one]

lemma map_ratCast_lazyRademacherRatMeasure (p : ℝ) :
    (lazyRademacherRatMeasure p).map (Rat.cast : ℚ → ℝ) = lazyRademacherMeasure p := by
  have hm : Measurable (Rat.cast : ℚ → ℝ) := Measurable.of_discrete
  rw [lazyRademacherRatMeasure, lazyRademacherMeasure, Measure.map_add _ _ hm,
    Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, Measure.map_dirac' hm, Measure.map_dirac' hm]
  simp

@[simp]
lemma lazyRademacherRatMeasure_singleton (p : ℝ) (x : ℚ) :
    lazyRademacherRatMeasure p {x} =
      if x = 1 ∨ x = -1 then ENNReal.ofReal p
      else if x = 0 then ENNReal.ofReal (1 - 2 * p) else 0 := by
  rw [lazyRademacherRatMeasure]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton x)]
  rcases eq_or_ne x 1 with rfl | hx1; · norm_num
  rcases eq_or_ne x (-1) with rfl | hxneg; · norm_num
  rcases eq_or_ne x 0 with rfl | hx0; · norm_num
  simp [hx1, hxneg, hx0]

lemma lazyRademacherRatMeasure_singleton_one (p : ℝ) :
    lazyRademacherRatMeasure p {1} = ENNReal.ofReal p := by simp
lemma lazyRademacherRatMeasure_singleton_neg_one (p : ℝ) :
    lazyRademacherRatMeasure p {-1} = ENNReal.ofReal p := by simp
lemma lazyRademacherRatMeasure_singleton_zero (p : ℝ) :
    lazyRademacherRatMeasure p {0} = ENNReal.ofReal (1 - 2 * p) := by simp
lemma lazyRademacherRatMeasure_singleton_of_ne (p : ℝ) {a : ℚ}
    (ha1 : a ≠ 1) (ha_neg : a ≠ -1) (ha0 : a ≠ 0) :
    lazyRademacherRatMeasure p {a} = 0 := by simp [ha1, ha_neg, ha0]

lemma lazyRademacherRatMeasure_real_singleton_one {p : ℝ} (hp0 : 0 ≤ p) :
    (lazyRademacherRatMeasure p).real {1} = p := by simp [Measure.real, ENNReal.toReal_ofReal hp0]
lemma lazyRademacherRatMeasure_real_singleton_neg_one {p : ℝ} (hp0 : 0 ≤ p) :
    (lazyRademacherRatMeasure p).real {-1} = p := by
  simp [Measure.real, ENNReal.toReal_ofReal hp0]
lemma lazyRademacherRatMeasure_real_singleton_zero {p : ℝ} (hp1 : p ≤ 1 / 2) :
    (lazyRademacherRatMeasure p).real {0} = 1 - 2 * p := by
  simp [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * p by linarith)]
lemma lazyRademacherRatMeasure_real_singleton_of_ne (p : ℝ) {a : ℚ}
    (ha1 : a ≠ 1) (ha_neg : a ≠ -1) (ha0 : a ≠ 0) :
    (lazyRademacherRatMeasure p).real {a} = 0 := by simp [Measure.real, ha1, ha_neg, ha0]

lemma lazyRademacherRatMeasure_compl_pmOneZero (p : ℝ) :
    lazyRademacherRatMeasure p ({(-1 : ℚ), 0, 1} : Set ℚ)ᶜ = 0 := by
  simp [lazyRademacherRatMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]

lemma lazyRademacherRatMeasure_half_compl_pmOne :
    lazyRademacherRatMeasure (1 / 2) ({(-1 : ℚ), 1} : Set ℚ)ᶜ = 0 := by
  simp [lazyRademacherRatMeasure, Measure.dirac_apply' _ MeasurableSet.of_discrete]

@[simp]
lemma integrable_lazyRademacherRatMeasure {E : Type*} [NormedAddCommGroup E] (p : ℝ) (f : ℚ → E) :
    Integrable f (lazyRademacherRatMeasure p) := by
  rw [lazyRademacherRatMeasure]
  exact (((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

lemma integral_lazyRademacherRatMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (f : ℚ → E) :
    ∫ x, f x ∂(lazyRademacherRatMeasure p) = p • f 1 + p • f (-1) + (1 - 2 * p) • f 0 := by
  have hi (a : ℚ) (c : ℝ) : Integrable f (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [lazyRademacherRatMeasure, integral_add_measure ((hi 1 p).add_measure (hi (-1) p)) (hi 0 _),
    integral_add_measure (hi 1 p) (hi (-1) p)]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * p by linarith)]

/-- The $n$-fold product measure $\mu_p^{\otimes n}$ on `Fin n → ℚ`. -/
noncomputable def lazyRademacherVecLaw (n : ℕ) (p : ℝ) : Measure (Fin n → ℚ) :=
  Measure.pi (fun _ : Fin n ↦ lazyRademacherRatMeasure p)

lemma lazyRademacherVecLaw_def (n : ℕ) (p : ℝ) :
    lazyRademacherVecLaw n p = Measure.pi (fun _ : Fin n ↦ lazyRademacherRatMeasure p) := by rfl

instance isFiniteMeasure_lazyRademacherVecLaw (n : ℕ) (p : ℝ) :
    IsFiniteMeasure (lazyRademacherVecLaw n p) := by rw [lazyRademacherVecLaw]; infer_instance

lemma isProbabilityMeasure_lazyRademacherVecLaw (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) : IsProbabilityMeasure (lazyRademacherVecLaw n p) := by
  have : IsProbabilityMeasure (lazyRademacherRatMeasure p) :=
    isProbabilityMeasure_lazyRademacherRatMeasure hp0 hp1
  rw [lazyRademacherVecLaw]; infer_instance

lemma lazyRademacherVecLaw_apply_singleton (n : ℕ) (p : ℝ) (x : Fin n → ℚ) :
    lazyRademacherVecLaw n p {x} = ∏ i : Fin n, lazyRademacherRatMeasure p {x i} := by
  have hpi : ({x} : Set (Fin n → ℚ)) = Set.pi Set.univ fun i : Fin n ↦ {x i} := by
    ext y; simp [funext_iff]
  rw [lazyRademacherVecLaw, hpi, Measure.pi_pi]

lemma lazyRademacherVecLaw_real_apply_singleton (n : ℕ) (p : ℝ) (x : Fin n → ℚ) :
    (lazyRademacherVecLaw n p).real {x} =
      ∏ i : Fin n, (lazyRademacherRatMeasure p).real {x i} := by
  simp only [Measure.real, lazyRademacherVecLaw_apply_singleton, ENNReal.toReal_prod]

end LazyRademacher

section Subspaces

open MeasureTheory Set

/-! ### Subspace Probabilities, Thin/Thick Families, and Finite Support -/

/-- The finite set $\{-1, 0, 1\} \subseteq \mathbb{Q}$. -/
def pmOneZeroFinset : Finset ℚ := {-1, 0, 1}
lemma pmOneZeroFinset_def : pmOneZeroFinset = ({-1, 0, 1} : Finset ℚ) := by rfl

@[simp]
lemma mem_pmOneZeroFinset_iff (x : ℚ) :
    x ∈ pmOneZeroFinset ↔ x = -1 ∨ x = 0 ∨ x = 1 := by simp [pmOneZeroFinset]

lemma zero_mem_pmOneZeroFinset : (0 : ℚ) ∈ pmOneZeroFinset := by simp

private lemma lazyRademacherVecLaw_preimage_eval_eq_zero (n : ℕ) (p : ℝ) (i : Fin n)
    {S : Set ℚ} (hS : lazyRademacherRatMeasure p S = 0) :
    lazyRademacherVecLaw n p ((fun x : Fin n → ℚ ↦ x i) ⁻¹' S) = 0 := by
  have hpre : ((fun x : Fin n → ℚ ↦ x i) ⁻¹' S) =
      Set.pi Set.univ (Function.update (fun _ : Fin n ↦ Set.univ) i S) := by
    ext x; simp [Function.update_apply]
  rw [lazyRademacherVecLaw, hpre, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hS])

lemma lazyRademacherVecLaw_compl_pmOneZero (n : ℕ) (p : ℝ) :
    lazyRademacherVecLaw n p {x : Fin n → ℚ | ∀ i, x i ∈ pmOneZeroFinset}ᶜ = 0 := by
  have hsub : {x : Fin n → ℚ | ∀ i, x i ∈ pmOneZeroFinset}ᶜ ⊆
      ⋃ i : Fin n, (fun x : Fin n → ℚ ↦ x i) ⁻¹' ({(-1 : ℚ), 0, 1} : Set ℚ)ᶜ := by
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage] at hx ⊢
    rcases hx with ⟨i, hi⟩
    exact ⟨i, by simpa [pmOneZeroFinset] using hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact lazyRademacherVecLaw_preimage_eval_eq_zero n p i
    (lazyRademacherRatMeasure_compl_pmOneZero p)

lemma ae_mem_pmOneZeroFinset_lazyRademacherVecLaw (n : ℕ) (p : ℝ) :
    ∀ᵐ x ∂(lazyRademacherVecLaw n p), ∀ i, x i ∈ pmOneZeroFinset := by
  rw [ae_iff]; exact lazyRademacherVecLaw_compl_pmOneZero n p

lemma ae_pmOne_lazyRademacherVecLaw_half (n : ℕ) :
    ∀ᵐ x ∂(lazyRademacherVecLaw n (1 / 2)), ∀ i, x i = -1 ∨ x i = 1 := by
  rw [ae_iff]
  have hsub : {a : Fin n → ℚ | ¬∀ i, a i = -1 ∨ a i = 1} ⊆
      ⋃ i : Fin n, (fun x : Fin n → ℚ ↦ x i) ⁻¹' ({(-1 : ℚ), 1} : Set ℚ)ᶜ := by
    intro x hx
    simp only [mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage] at hx ⊢
    rcases hx with ⟨i, hi⟩
    exact ⟨i, by simpa using hi⟩
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact lazyRademacherVecLaw_preimage_eval_eq_zero n (1 / 2) i
    lazyRademacherRatMeasure_half_compl_pmOne

/-- The Rademacher probability $\rho_V = \mathbf{P}_{X \sim \mu_{1/2}^{\otimes n}}[X \in V]$
for a linear subspace $V \subseteq \mathbb{Q}^n$. -/
noncomputable def subspaceProb (n : ℕ) (V : Submodule ℚ (Fin n → ℚ)) : ℝ :=
  (lazyRademacherVecLaw n (1 / 2)).real (V : Set (Fin n → ℚ))

lemma subspaceProb_def (n : ℕ) (V : Submodule ℚ (Fin n → ℚ)) :
    subspaceProb n V = (lazyRademacherVecLaw n (1 / 2)).real (V : Set (Fin n → ℚ)) := by rfl

lemma subspaceProb_nonneg (n : ℕ) (V : Submodule ℚ (Fin n → ℚ)) : 0 ≤ subspaceProb n V :=
  measureReal_nonneg

lemma subspaceProb_le_one (n : ℕ) (V : Submodule ℚ (Fin n → ℚ)) : subspaceProb n V ≤ 1 := by
  have : IsProbabilityMeasure (lazyRademacherVecLaw n (1 / 2)) :=
    isProbabilityMeasure_lazyRademacherVecLaw n (by norm_num) (le_refl _)
  exact measureReal_le_one

/-- The family $\mathcal{V}$ of $(n - k)$-dimensional linear subspaces of $\mathbb{Q}^n$. -/
def codimSubspaces (n k : ℕ) : Set (Submodule ℚ (Fin n → ℚ)) :=
  {V | Module.finrank ℚ V = n - k}

lemma codimSubspaces_def (n k : ℕ) :
    codimSubspaces n k = {V : Submodule ℚ (Fin n → ℚ) | Module.finrank ℚ V = n - k} := by rfl

@[simp]
lemma mem_codimSubspaces_iff (n k : ℕ) (V : Submodule ℚ (Fin n → ℚ)) :
    V ∈ codimSubspaces n k ↔ Module.finrank ℚ V = n - k := by exact Iff.rfl

/-- The family $\mathcal{V}_{\mathrm{thin}}$ of subspaces $V \in \mathcal{V}$ with
$\rho_V \le (1 - p)^{n/2}$. -/
def thinSubspaces (n k : ℕ) (p : ℝ) : Set (Submodule ℚ (Fin n → ℚ)) :=
  {V ∈ codimSubspaces n k | subspaceProb n V ≤ (1 - p) ^ ((n : ℝ) / 2)}

lemma thinSubspaces_def (n k : ℕ) (p : ℝ) :
    thinSubspaces n k p =
      {V ∈ codimSubspaces n k | subspaceProb n V ≤ (1 - p) ^ ((n : ℝ) / 2)} := by rfl

@[simp]
lemma mem_thinSubspaces_iff (n k : ℕ) (p : ℝ) (V : Submodule ℚ (Fin n → ℚ)) :
    V ∈ thinSubspaces n k p ↔
      Module.finrank ℚ V = n - k ∧ subspaceProb n V ≤ (1 - p) ^ ((n : ℝ) / 2) := by
  exact Iff.rfl

/-- The family $\mathcal{V}_{\mathrm{thick}}$ of subspaces $V \in \mathcal{V}$ with
$\rho_V > (1 - p)^{n/2}$. -/
def thickSubspaces (n k : ℕ) (p : ℝ) : Set (Submodule ℚ (Fin n → ℚ)) :=
  {V ∈ codimSubspaces n k | (1 - p) ^ ((n : ℝ) / 2) < subspaceProb n V}

lemma thickSubspaces_def (n k : ℕ) (p : ℝ) :
    thickSubspaces n k p =
      {V ∈ codimSubspaces n k | (1 - p) ^ ((n : ℝ) / 2) < subspaceProb n V} := by rfl

@[simp]
lemma mem_thickSubspaces_iff (n k : ℕ) (p : ℝ) (V : Submodule ℚ (Fin n → ℚ)) :
    V ∈ thickSubspaces n k p ↔
      Module.finrank ℚ V = n - k ∧ (1 - p) ^ ((n : ℝ) / 2) < subspaceProb n V := by
  exact Iff.rfl

lemma codimSubspaces_eq_union_thin_thick (n k : ℕ) (p : ℝ) :
    codimSubspaces n k = thinSubspaces n k p ∪ thickSubspaces n k p := by
  ext V
  simp only [mem_codimSubspaces_iff, mem_union, mem_thinSubspaces_iff, mem_thickSubspaces_iff]
  constructor
  · intro hV
    rcases le_or_gt (subspaceProb n V) ((1 - p) ^ ((n : ℝ) / 2)) with h | h
    · exact Or.inl ⟨hV, h⟩
    · exact Or.inr ⟨hV, h⟩
  · rintro (⟨hV, _⟩ | ⟨hV, _⟩) <;> exact hV

lemma disjoint_thin_thick (n k : ℕ) (p : ℝ) :
    Disjoint (thinSubspaces n k p) (thickSubspaces n k p) :=
  disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.2

/-- The finite set of $(n - k)$-dimensional subspaces of $\mathbb{Q}^n$ spanned by $n$ vectors
with entries in $\{-1, 0, 1\}$. -/
noncomputable def spannedSubspaces (n k : ℕ) : Finset (Submodule ℚ (Fin n → ℚ)) := by
  classical
  exact ((Finset.univ : Finset (Fin n → (Fin n → pmOneZeroFinset))).image
    (fun f ↦ Submodule.span ℚ (Set.range fun i j ↦ (f i j : ℚ)))).filter
    (fun V ↦ Module.finrank ℚ V = n - k)

@[simp]
lemma mem_spannedSubspaces_iff (n k : ℕ) (V : Submodule ℚ (Fin n → ℚ)) :
    V ∈ spannedSubspaces n k ↔
      (∃ f : Fin n → Fin n → ℚ, (∀ i j, f i j ∈ pmOneZeroFinset) ∧
        Submodule.span ℚ (Set.range f) = V) ∧
      Module.finrank ℚ V = n - k := by
  classical
  rw [spannedSubspaces, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, _, hfV⟩, hrank⟩
    exact ⟨⟨fun i j ↦ (f i j : ℚ), fun i j ↦ (f i j).2, hfV⟩, hrank⟩
  · rintro ⟨⟨f, hf, hfV⟩, hrank⟩
    refine ⟨⟨fun i j ↦ ⟨f i j, hf i j⟩, Finset.mem_univ _, ?_⟩, hrank⟩
    simpa using hfV

lemma mem_spannedSubspaces_of_forall_mem {n k : ℕ} {X : Fin n → Fin n → ℚ}
    (hX : ∀ i j, X i j ∈ pmOneZeroFinset)
    (hrank : Module.finrank ℚ (Submodule.span ℚ (Set.range X)) = n - k) :
    Submodule.span ℚ (Set.range X) ∈ spannedSubspaces n k :=
  (mem_spannedSubspaces_iff n k _).mpr ⟨⟨X, hX, rfl⟩, hrank⟩

lemma mem_spannedSubspaces_of_span_subset {n k : ℕ} {S : Set (Fin n → ℚ)}
    (hS : ∀ x ∈ S, ∀ j, x j ∈ pmOneZeroFinset)
    (hrank : Module.finrank ℚ (Submodule.span ℚ S) = n - k) :
    Submodule.span ℚ S ∈ spannedSubspaces n k := by
  classical
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℚ S
  have hfin : Finite b := LinearIndependent.finite hb_li
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Module.finrank ℚ (Submodule.span ℚ S) := by
    rw [← hb_span, linearIndependent_iff_card_eq_finrank_span.mp hb_li, Set.finrank,
      Subtype.range_coe]
  have hcard_le : Fintype.card b ≤ n := hcard ▸ hrank ▸ Nat.sub_le n k
  let e : b ↪ Fin n := (Fintype.equivFin b).toEmbedding.trans (Fin.castLEEmb hcard_le)
  let f : Fin n → Fin n → ℚ := fun i ↦
    if hi : ∃ a : b, e a = i then (Classical.choose hi).1 else 0
  have hf_mem : ∀ i j, f i j ∈ pmOneZeroFinset := fun i j ↦ by
    dsimp [f]
    split_ifs with hi
    · exact hS _ (hb_sub (Classical.choose hi).2) j
    · exact zero_mem_pmOneZeroFinset
  have hf_span : Submodule.span ℚ (Set.range f) = Submodule.span ℚ S := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp [f]
      split_ifs with hi
      · exact Submodule.subset_span (hb_sub (Classical.choose hi).2)
      · exact Submodule.zero_mem _
    · rw [← hb_span]
      refine Submodule.span_le.mpr ?_
      intro x hx
      let a : b := ⟨x, hx⟩
      have hex : ∃ c : b, e c = e a := ⟨a, rfl⟩
      have hfa : f (e a) = x := by
        simp only [f, hex, ↓reduceDIte]
        exact congrArg Subtype.val (e.injective (Classical.choose_spec hex))
      rw [← hfa]
      exact Submodule.subset_span ⟨e a, rfl⟩
  exact (mem_spannedSubspaces_iff n k _).mpr ⟨⟨f, hf_mem, hf_span⟩, hrank⟩

end Subspaces

section MatrixRankBridge

/-! ### Matrix Rank Bridge Between `ℚ` and `ℝ` -/

lemma matrix_rank_rat_cast_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (A.map (Rat.cast : ℚ → ℝ)).rank = A.rank := Matrix.rank_map A (Rat.castHom ℝ)

lemma matrix_det_eq_zero_iff_rank_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.det = 0 ↔ A.rank < n := by
  have hle : A.rank ≤ n := A.rank_le_height
  have hunit : IsUnit A ↔ A.rank = n := by
    rw [Matrix.linearIndependent_col_iff_isUnit.symm, ← Matrix.mulVec_injective_iff,
      ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_fin]
  rw [← not_iff_not, ← ne_eq, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, hunit]
  omega

end MatrixRankBridge

section TorusCompression

open MeasureTheory Set
open scoped Pointwise

/-! ### Torus Slices and Repaired Coordinate Compression -/

/-- Coordinate slice $S_\theta = \{z \in \mathbb{T} \mid \mathrm{update}\,\theta\,i\,z \in S\}$
in direction $i$. -/
def torusSlice {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    (S : Set (UnitAddTorus (Fin k))) : Set UnitAddCircle :=
  {z | Function.update θ i z ∈ S}

lemma torusSlice_def {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    (S : Set (UnitAddTorus (Fin k))) :
    torusSlice i θ S = {z | Function.update θ i z ∈ S} := by rfl

@[simp]
lemma mem_torusSlice_iff {k : ℕ} {i : Fin k} {θ : UnitAddTorus (Fin k)}
    {S : Set (UnitAddTorus (Fin k))} {z : UnitAddCircle} :
    z ∈ torusSlice i θ S ↔ Function.update θ i z ∈ S := by exact Iff.rfl

lemma torusSlice_mono {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    {S T : Set (UnitAddTorus (Fin k))} (hST : S ⊆ T) :
    torusSlice i θ S ⊆ torusSlice i θ T := fun _ hz ↦ hST hz

@[simp]
lemma torusSlice_update_self {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    (z : UnitAddCircle) (S : Set (UnitAddTorus (Fin k))) :
    torusSlice i (Function.update θ i z) S = torusSlice i θ S := by
  ext w; simp [torusSlice]

lemma torusSlice_add_superset {k : ℕ} (i : Fin k) (θ ψ : UnitAddTorus (Fin k))
    (S T : Set (UnitAddTorus (Fin k))) :
    torusSlice i θ S + torusSlice i ψ T ⊆ torusSlice i (θ + ψ) (S + T) := by
  rintro w ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  have hupd : Function.update (θ + ψ) i (z₁ + z₂) =
      Function.update θ i z₁ + Function.update ψ i z₂ := by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [mem_torusSlice_iff, hupd]
  exact Set.add_mem_add hz₁ hz₂

lemma IsClosed.torusSlice {k : ℕ} {i : Fin k} {θ : UnitAddTorus (Fin k)}
    {S : Set (UnitAddTorus (Fin k))} (hS : IsClosed S) :
    IsClosed (torusSlice i θ S) := by
  have hcont : Continuous (fun z : UnitAddCircle ↦ Function.update θ i z) := by
    refine continuous_pi fun j ↦ ?_
    by_cases hj : j = i
    · subst hj
      rw [show (fun z : UnitAddCircle ↦ Function.update θ j z j) = id from
        funext fun z ↦ Function.update_self j z θ]
      exact continuous_id
    · simp [hj, continuous_const]
  exact hS.preimage hcont

lemma torusSlice_pi_of_forall_mem {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    (A : Fin k → Set UnitAddCircle) (h : ∀ j, j ≠ i → θ j ∈ A j) :
    torusSlice i θ (Set.pi Set.univ A) = A i := by
  ext z
  simp only [mem_torusSlice_iff, mem_univ_pi]
  refine ⟨fun hz ↦ by simpa using hz i, fun hz j ↦ ?_⟩
  by_cases hj : j = i
  · subst hj; simpa using hz
  · simpa [hj] using h j hj

lemma torusSlice_pi_eq_empty {k : ℕ} (i : Fin k) (θ : UnitAddTorus (Fin k))
    (A : Fin k → Set UnitAddCircle) {j : Fin k} (hj : j ≠ i) (hθ : θ j ∉ A j) :
    torusSlice i θ (Set.pi Set.univ A) = ∅ := by
  ext z
  simp only [mem_torusSlice_iff, mem_univ_pi, mem_empty_iff_false, iff_false]
  exact fun hz ↦ hθ (by simpa [hj] using hz j)

/-- Repaired coordinate compression $\pi_i(S)$ on $\mathbb{T}^k$: $\theta \in \pi_i(S)$ iff
$S_\theta$ is nonempty and the $[0, 1)$-representative of $\theta_i$ is at most $\mu(S_\theta)$,
avoiding empty-slice boundary mass at $\theta_i = 0$. -/
noncomputable def torusCompress {k : ℕ} (i : Fin k) (S : Set (UnitAddTorus (Fin k))) :
    Set (UnitAddTorus (Fin k)) :=
  {θ | (torusSlice i θ S).Nonempty ∧
    (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S)}

lemma torusCompress_def {k : ℕ} (i : Fin k) (S : Set (UnitAddTorus (Fin k))) :
    torusCompress i S =
      {θ | (torusSlice i θ S).Nonempty ∧
        (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S)} := by rfl

@[simp]
lemma mem_torusCompress_iff {k : ℕ} {i : Fin k} {S : Set (UnitAddTorus (Fin k))}
    {θ : UnitAddTorus (Fin k)} :
    θ ∈ torusCompress i S ↔ (torusSlice i θ S).Nonempty ∧
      (AddCircle.equivIco (1 : ℝ) 0 (θ i) : ℝ) ≤ volume.real (torusSlice i θ S) := by
  exact Iff.rfl

lemma torusCompress_mono {k : ℕ} (i : Fin k) {S T : Set (UnitAddTorus (Fin k))} (hST : S ⊆ T) :
    torusCompress i S ⊆ torusCompress i T := fun θ ⟨hne, hle⟩ ↦
  ⟨hne.mono (torusSlice_mono i θ hST), hle.trans (measureReal_mono (torusSlice_mono i θ hST))⟩
end TorusCompression

end Papers.arxiv_2510_12933
