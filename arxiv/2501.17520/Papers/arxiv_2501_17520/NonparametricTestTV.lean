module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520 (v5), https://arxiv.org/abs/2501.17520v5. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.CoordOps
public import PaperLib.Statistics.TwoSampleTest.PairedSignWilcoxon
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Independence.Conditional

import PaperLib.Probability.Coupling.ProductTV
import PaperLib.Probability.Coupling.KernelTotalVariation
import TauCeti.Probability.Independence.Conditional

/-!
# Finite-Sample Nonparametric Paired Tests and Total-Variation Control (`arXiv:2501.17520v5`)

Formalization of Algorithm 1 (`\label{alg:scpi_wcx}`, lines 1403–1431)
and Theorem 5.1 (`\label{th:wcx_TV}`, Section 5 lines 644–656, Appendix G.3 lines 1434–1462) from
Reyero-Lobo, Neuvial, and Thirion (`arXiv:2501.17520v5`). The non-degenerate single-observation TV
counterexample lives in `NonparametricTestTVCounterexample.lean`, and the bivariate Gaussian witness
lives in `NonparametricTestTVWitness.lean`. See `Papers/arxiv_2501_17520/README.md`
(`## Formalization Notes`).

## Main declarations

- **Paired loss differences and Algorithm 1**: `pairedLossDiff`,
  `algScpiWcxResidual`, `algScpiWcxSample`, `scpiSignOneSidedPValue`, `scpiSignTwoSidedPValue`,
  `scpiWilcoxonOneSidedPValue`, `scpiWilcoxonTwoSidedPValue`, `algScpiWcxSignPValue`,
  `algScpiWcxWilcoxonPValue`.
- **Oracle null calibration**: `isSignFlipInvariant_pairedLossDiff_of_iIndepFun`,
  `oracle_scpiSignOneSidedPValue_le`, `oracle_scpiSignTwoSidedPValue_le`,
  `oracle_scpiWilcoxonOneSidedPValue_le`, `oracle_scpiWilcoxonTwoSidedPValue_le`,
  `binomialHalfTail_mono_left`, `oracle_scpiSignBinomialTail_le`.
- **Total-variation Type-I error bounds**: `probTvDist_prod_pi_eq`,
  `measureReal_le_add_probTvDist_of_hasLaw`, `th_wcx_TV_of_hasLaw`, `th_wcx_TV_sum_of_hasLaw`,
  `th_wcx_TV_single`, `condDistrib_eq_of_condIndepFun`, `th_wcx_TV_condIndepFun`.
-/

public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Paired loss differences and Algorithm 1 -/

section AlgScpiWcx

variable {ι Ω : Type*} {nTest : ℕ}

/-- Paired test loss differences `ℓ(mHat(xTilde i), y i) - ℓ(mHat(x i), y i)`. -/
def pairedLossDiff (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (x xTilde : Fin nTest → EuclideanSpace ℝ ι) (y : Fin nTest → ℝ) : Fin nTest → ℝ :=
  fun i ↦ ℓ (mHat (xTilde i)) (y i) - ℓ (mHat (x i)) (y i)

/-- Definitional equality for `pairedLossDiff`. -/
theorem pairedLossDiff_def (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (x xTilde : Fin nTest → EuclideanSpace ℝ ι) (y : Fin nTest → ℝ) :
    pairedLossDiff ℓ mHat x xTilde y =
      fun i ↦ ℓ (mHat (xTilde i)) (y i) - ℓ (mHat (x i)) (y i) := by rfl

/-- Coordinatewise evaluation of `pairedLossDiff`. -/
@[simp, grind =] theorem pairedLossDiff_apply (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (x xTilde : Fin nTest → EuclideanSpace ℝ ι) (y : Fin nTest → ℝ) (i : Fin nTest) :
    pairedLossDiff ℓ mHat x xTilde y i =
      ℓ (mHat (xTilde i)) (y i) - ℓ (mHat (x i)) (y i) := by rfl

/-- Measurability of `pairedLossDiff`. -/
@[fun_prop] theorem measurable_pairedLossDiff [MeasurableSpace Ω] {ℓ : ℝ → ℝ → ℝ}
    {mHat : EuclideanSpace ℝ ι → ℝ} {x xTilde : Ω → Fin nTest → EuclideanSpace ℝ ι}
    {y : Ω → Fin nTest → ℝ} (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
    (hmHat : Measurable mHat) (hx : Measurable x) (hxTilde : Measurable xTilde)
    (hy : Measurable y) : Measurable fun ω ↦ pairedLossDiff ℓ mHat (x ω) (xTilde ω) (y ω) :=
  measurable_pi_iff.mpr fun i ↦
    (hℓ.comp ((hmHat.comp ((measurable_pi_apply i).comp hxTilde)).prodMk
      ((measurable_pi_apply i).comp hy))).sub
    (hℓ.comp ((hmHat.comp ((measurable_pi_apply i).comp hx)).prodMk
      ((measurable_pi_apply i).comp hy)))

/-- Reassembly form of `pairedLossDiff` given complementary coordinates `xMinus`. -/
theorem pairedLossDiff_reassembleCoord (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (xMinus : Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) (s sTilde y : Fin nTest → ℝ) :
    pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (s i))
        (fun i ↦ reassembleCoord j (xMinus i) (sTilde i)) y =
      fun i ↦ ℓ (mHat (reassembleCoord j (xMinus i) (sTilde i))) (y i) -
        ℓ (mHat (reassembleCoord j (xMinus i) (s i))) (y i) := by rfl

/-- Regression residual `x j - νHat(dropCoord j x)` from Algorithm `\label{alg:SCPI_wcx}`. -/
def algScpiWcxResidual (j : ι) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ := x j - νHat (dropCoord j x)

/-- Measurability of `algScpiWcxResidual`. -/
@[fun_prop] theorem measurable_algScpiWcxResidual (j : ι)
    {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} (hν : Measurable νHat) :
    Measurable (algScpiWcxResidual j νHat) :=
  (measurable_eval_euclideanSpace j).sub (hν.comp (measurable_dropCoord j))

/-- Permuted-residual conditional sample generated in Algorithm `\label{alg:SCPI_wcx}`. -/
noncomputable def algScpiWcxSample (j : ι) (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ)
    (σ : Equiv.Perm (Fin nTest)) (x : Fin nTest → EuclideanSpace ℝ ι) :
    Fin nTest → EuclideanSpace ℝ ι := fun i ↦ cpiSample j νHat (x i) (x (σ i))

/-- Coordinatewise evaluation of `algScpiWcxSample`. -/
@[simp, grind =] theorem algScpiWcxSample_apply (j : ι)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (σ : Equiv.Perm (Fin nTest))
    (x : Fin nTest → EuclideanSpace ℝ ι) (i : Fin nTest) :
    algScpiWcxSample j νHat σ x i = cpiSample j νHat (x i) (x (σ i)) := by rfl

/-- Dropping coordinate `j` from `algScpiWcxSample` recovers `dropCoord j (x i)`. -/
@[grind =] theorem dropCoord_algScpiWcxSample (j : ι)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (σ : Equiv.Perm (Fin nTest))
    (x : Fin nTest → EuclideanSpace ℝ ι) (i : Fin nTest) :
    dropCoord j (algScpiWcxSample j νHat σ x i) = dropCoord j (x i) :=
  dropCoord_cpiSample j νHat (x i) (x (σ i))

/-- Coordinate reassembly of `algScpiWcxSample` using `algScpiWcxResidual`. -/
theorem algScpiWcxSample_eq_reassembleCoord (j : ι)
    (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (σ : Equiv.Perm (Fin nTest))
    (x : Fin nTest → EuclideanSpace ℝ ι) (i : Fin nTest) :
    algScpiWcxSample j νHat σ x i =
      reassembleCoord j (dropCoord j (x i))
        (νHat (dropCoord j (x i)) + algScpiWcxResidual j νHat (x (σ i))) :=
  cpiSample_eq_reassembleCoord j νHat (x i) (x (σ i))

/-- Measurability of `algScpiWcxSample`. -/
@[fun_prop] theorem measurable_algScpiWcxSample (j : ι)
    {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} (hν : Measurable νHat)
    (σ : Equiv.Perm (Fin nTest)) : Measurable (algScpiWcxSample (nTest := nTest) j νHat σ) :=
  measurable_pi_iff.mpr fun i ↦
    (measurable_cpiSample j hν).comp
      (Measurable.prodMk (f := fun x : Fin nTest → EuclideanSpace ℝ ι ↦ x i)
        (measurable_pi_apply i) (measurable_pi_apply (σ i)))

section
variable (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
  (x xTilde : Fin nTest → EuclideanSpace ℝ ι) (y : Fin nTest → ℝ)
/-- One-sided paired Sign test p-value on `pairedLossDiff`. -/
noncomputable def scpiSignOneSidedPValue : ℝ :=
  pairedSignOneSidedPValue (pairedLossDiff ℓ mHat x xTilde y)
/-- Two-sided paired Sign test p-value on `pairedLossDiff`. -/
noncomputable def scpiSignTwoSidedPValue : ℝ :=
  pairedSignTwoSidedPValue (pairedLossDiff ℓ mHat x xTilde y)
/-- One-sided paired Wilcoxon signed-rank p-value on `pairedLossDiff`. -/
noncomputable def scpiWilcoxonOneSidedPValue : ℝ :=
  pairedWilcoxonOneSidedPValue (pairedLossDiff ℓ mHat x xTilde y)
/-- Two-sided paired Wilcoxon signed-rank p-value on `pairedLossDiff`. -/
noncomputable def scpiWilcoxonTwoSidedPValue : ℝ :=
  pairedWilcoxonTwoSidedPValue (pairedLossDiff ℓ mHat x xTilde y)
/-- Definitional equality for `scpiSignOneSidedPValue`. -/
theorem scpiSignOneSidedPValue_def : scpiSignOneSidedPValue ℓ mHat x xTilde y =
    pairedSignOneSidedPValue (pairedLossDiff ℓ mHat x xTilde y) := by rfl
/-- Definitional equality for `scpiSignTwoSidedPValue`. -/
theorem scpiSignTwoSidedPValue_def : scpiSignTwoSidedPValue ℓ mHat x xTilde y =
    pairedSignTwoSidedPValue (pairedLossDiff ℓ mHat x xTilde y) := by rfl
/-- Definitional equality for `scpiWilcoxonOneSidedPValue`. -/
theorem scpiWilcoxonOneSidedPValue_def : scpiWilcoxonOneSidedPValue ℓ mHat x xTilde y =
    pairedWilcoxonOneSidedPValue (pairedLossDiff ℓ mHat x xTilde y) := by rfl
/-- Definitional equality for `scpiWilcoxonTwoSidedPValue`. -/
theorem scpiWilcoxonTwoSidedPValue_def : scpiWilcoxonTwoSidedPValue ℓ mHat x xTilde y =
    pairedWilcoxonTwoSidedPValue (pairedLossDiff ℓ mHat x xTilde y) := by rfl
/-- `scpiSignOneSidedPValue` lies in `[0, 1]`. -/
theorem scpiSignOneSidedPValue_mem_Icc :
    scpiSignOneSidedPValue ℓ mHat x xTilde y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairedSignOneSidedPValue_nonneg _, pairedSignOneSidedPValue_le_one _⟩
/-- `scpiSignTwoSidedPValue` lies in `[0, 1]`. -/
theorem scpiSignTwoSidedPValue_mem_Icc :
    scpiSignTwoSidedPValue ℓ mHat x xTilde y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairedSignTwoSidedPValue_nonneg _, pairedSignTwoSidedPValue_le_one _⟩
/-- `scpiWilcoxonOneSidedPValue` lies in `[0, 1]`. -/
theorem scpiWilcoxonOneSidedPValue_mem_Icc :
    scpiWilcoxonOneSidedPValue ℓ mHat x xTilde y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairedWilcoxonOneSidedPValue_nonneg _, pairedWilcoxonOneSidedPValue_le_one _⟩
/-- `scpiWilcoxonTwoSidedPValue` lies in `[0, 1]`. -/
theorem scpiWilcoxonTwoSidedPValue_mem_Icc :
    scpiWilcoxonTwoSidedPValue ℓ mHat x xTilde y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairedWilcoxonTwoSidedPValue_nonneg _, pairedWilcoxonTwoSidedPValue_le_one _⟩
end

section
variable [MeasurableSpace Ω] {ℓ : ℝ → ℝ → ℝ} {mHat : EuclideanSpace ℝ ι → ℝ}
  {x xTilde : Ω → Fin nTest → EuclideanSpace ℝ ι} {y : Ω → Fin nTest → ℝ}
  (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hmHat : Measurable mHat)
  (hx : Measurable x) (hxTilde : Measurable xTilde) (hy : Measurable y)
include hℓ hmHat hx hxTilde hy
/-- Measurability of `scpiSignOneSidedPValue`. -/
@[fun_prop] theorem measurable_scpiSignOneSidedPValue :
    Measurable fun ω ↦ scpiSignOneSidedPValue ℓ mHat (x ω) (xTilde ω) (y ω) :=
  measurable_pairedSignOneSidedPValue.comp (measurable_pairedLossDiff hℓ hmHat hx hxTilde hy)
/-- Measurability of `scpiSignTwoSidedPValue`. -/
@[fun_prop] theorem measurable_scpiSignTwoSidedPValue :
    Measurable fun ω ↦ scpiSignTwoSidedPValue ℓ mHat (x ω) (xTilde ω) (y ω) :=
  measurable_pairedSignTwoSidedPValue.comp (measurable_pairedLossDiff hℓ hmHat hx hxTilde hy)
/-- Measurability of `scpiWilcoxonOneSidedPValue`. -/
@[fun_prop] theorem measurable_scpiWilcoxonOneSidedPValue :
    Measurable fun ω ↦ scpiWilcoxonOneSidedPValue ℓ mHat (x ω) (xTilde ω) (y ω) :=
  measurable_pairedWilcoxonOneSidedPValue.comp (measurable_pairedLossDiff hℓ hmHat hx hxTilde hy)
/-- Measurability of `scpiWilcoxonTwoSidedPValue`. -/
@[fun_prop] theorem measurable_scpiWilcoxonTwoSidedPValue :
    Measurable fun ω ↦ scpiWilcoxonTwoSidedPValue ℓ mHat (x ω) (xTilde ω) (y ω) :=
  measurable_pairedWilcoxonTwoSidedPValue.comp (measurable_pairedLossDiff hℓ hmHat hx hxTilde hy)
end

section
variable (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
  (νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ) (σ : Equiv.Perm (Fin nTest))
  (x : Fin nTest → EuclideanSpace ℝ ι) (y : Fin nTest → ℝ)
/-- Sign-test p-value returned by Algorithm `\label{alg:SCPI_wcx}` using `algScpiWcxSample`. -/
noncomputable def algScpiWcxSignPValue : ℝ :=
  scpiSignOneSidedPValue ℓ mHat x (algScpiWcxSample j νHat σ x) y
/-- Wilcoxon-test p-value returned by Algorithm `\label{alg:SCPI_wcx}`. -/
noncomputable def algScpiWcxWilcoxonPValue : ℝ :=
  scpiWilcoxonOneSidedPValue ℓ mHat x (algScpiWcxSample j νHat σ x) y
/-- `algScpiWcxSignPValue` lies in `[0, 1]`. -/
theorem algScpiWcxSignPValue_mem_Icc :
    algScpiWcxSignPValue j ℓ mHat νHat σ x y ∈ Set.Icc (0 : ℝ) 1 :=
  scpiSignOneSidedPValue_mem_Icc _ _ _ _ _
/-- `algScpiWcxWilcoxonPValue` lies in `[0, 1]`. -/
theorem algScpiWcxWilcoxonPValue_mem_Icc :
    algScpiWcxWilcoxonPValue j ℓ mHat νHat σ x y ∈ Set.Icc (0 : ℝ) 1 :=
  scpiWilcoxonOneSidedPValue_mem_Icc _ _ _ _ _
end

section
variable [MeasurableSpace Ω] (j : ι) {ℓ : ℝ → ℝ → ℝ} {mHat : EuclideanSpace ℝ ι → ℝ}
  {νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} (σ : Equiv.Perm (Fin nTest))
  {x : Ω → Fin nTest → EuclideanSpace ℝ ι} {y : Ω → Fin nTest → ℝ}
  (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hmHat : Measurable mHat)
  (hν : Measurable νHat) (hx : Measurable x) (hy : Measurable y)
include hℓ hmHat hν hx hy
/-- Measurability of `algScpiWcxSignPValue`. -/
@[fun_prop] theorem measurable_algScpiWcxSignPValue :
    Measurable fun ω ↦ algScpiWcxSignPValue j ℓ mHat νHat σ (x ω) (y ω) :=
  measurable_scpiSignOneSidedPValue hℓ hmHat hx ((measurable_algScpiWcxSample j hν σ).comp hx) hy
/-- Measurability of `algScpiWcxWilcoxonPValue`. -/
@[fun_prop] theorem measurable_algScpiWcxWilcoxonPValue :
    Measurable fun ω ↦ algScpiWcxWilcoxonPValue j ℓ mHat νHat σ (x ω) (y ω) :=
  measurable_scpiWilcoxonOneSidedPValue hℓ hmHat hx
    ((measurable_algScpiWcxSample j hν σ).comp hx) hy
end

end AlgScpiWcx

/-! ### 2. Oracle exchangeability and null calibration -/

section OracleNull

private lemma map_prod_pi_eq_pi_prod (nTest : ℕ) (P Q : Fin nTest → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ((Measure.pi P).prod (Measure.pi Q)).map
      (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.pi fun i ↦ (P i).prod (Q i) := by
  classical
  symm
  refine Measure.pi_eq_generateFrom (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod)
    (fun _ ↦ ⟨fun _ ↦ Set.univ ×ˢ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, rfl⟩,
      fun _ ↦ measure_lt_top _ _, (Set.iUnion_const _).trans Set.univ_prod_univ⟩) fun s hs ↦ ?_
  choose a ha b hb hab using fun i ↦ hs i
  have hpre : (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹'
      Set.univ.pi s = Set.univ.pi a ×ˢ Set.univ.pi b := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod]
    exact ⟨fun h ↦ ⟨fun i ↦ (hab i ▸ h i).1, fun i ↦ (hab i ▸ h i).2⟩,
      fun ⟨h1, h2⟩ i ↦ hab i ▸ ⟨h1 i, h2 i⟩⟩
  have hmeas : Measurable (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi fun i ↦ hab i ▸ (ha i).prod (hb i)),
    hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [← hab i, Measure.prod_prod]

/-- Independent symmetrically coupled pairs yield coordinatewise sign-flip invariance. -/
theorem isSignFlipInvariant_pairedLossDiff_of_iIndepFun {α Ω : Type*} {nTest : ℕ}
    [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure Ω} {X Xtilde : Fin nTest → Ω → α}
    {f : Fin nTest → α → ℝ} (hind : iIndepFun (fun i ω ↦ (X i ω, Xtilde i ω)) μ)
    (hX : ∀ i, Measurable (X i)) (hXtilde : ∀ i, Measurable (Xtilde i))
    (hid : ∀ i, IdentDistrib (fun ω ↦ (Xtilde i ω, X i ω)) (fun ω ↦ (X i ω, Xtilde i ω)) μ μ)
    (hf : ∀ i, Measurable (f i)) :
    IsSignFlipInvariant (fun ω i ↦ f i (Xtilde i ω) - f i (X i ω)) μ := by
  have _ : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  refine isSignFlipInvariant_of_iIndepFun (hind.comp (fun i (p : α × α) ↦ f i p.2 - f i p.1)
      fun i ↦ ((hf i).comp measurable_snd).sub ((hf i).comp measurable_fst))
    (fun i ↦ ((hf i).comp (hXtilde i)).sub ((hf i).comp (hX i))) fun i ↦ ?_
  rw [show (fun ω ↦ -(f i (Xtilde i ω) - f i (X i ω))) =
    (fun p : α × α ↦ f i p.2 - f i p.1) ∘ fun ω ↦ (Xtilde i ω, X i ω) from by ext ω; simp]
  exact ((hid i).comp (((hf i).comp measurable_snd).sub ((hf i).comp measurable_fst))).map_eq

private lemma oracle_isSignFlipInvariant {ι : Type*} {nTest : ℕ} (j : ι)
    (Pstar : Fin nTest → Measure ℝ) [∀ i, IsProbabilityMeasure (Pstar i)]
    (xMinus : Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) (y : Fin nTest → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hmHat : Measurable mHat) :
    IsSignFlipInvariant (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦
        pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
          (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y)
      ((Measure.pi Pstar).prod (Measure.pi Pstar)) := by
  have hm : ∀ i : Fin nTest, Measurable fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦
      (p.1 i, p.2 i) := fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  refine isSignFlipInvariant_pairedLossDiff_of_iIndepFun
    ((iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm i).aemeasurable).mpr ?_)
    (fun i ↦ (measurable_pi_apply i).comp measurable_fst)
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd)
    (fun i ↦ ⟨((hm i).comp measurable_swap).aemeasurable, (hm i).aemeasurable, by
      rw [show (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ (p.2 i, p.1 i)) =
          (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ (p.1 i, p.2 i)) ∘ Prod.swap from rfl,
        ← Measure.map_map (hm i) measurable_swap, Measure.prod_swap]⟩)
    (fun _ ↦ hℓ.comp ((hmHat.comp ((measurable_reassembleCoord j).comp
      (measurable_const.prodMk measurable_id))).prodMk measurable_const))
  rw [map_prod_pi_eq_pi_prod]; congr 1; funext i; refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  rw [Measure.map_apply (hm i) (hs.prod ht), Measure.prod_prod,
    show (fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹' (s ×ˢ t) =
      (Function.eval i ⁻¹' s) ×ˢ (Function.eval i ⁻¹' t) from rfl,
    Measure.prod_prod, (measurePreserving_eval Pstar i).measure_preimage hs.nullMeasurableSet,
    (measurePreserving_eval Pstar i).measure_preimage ht.nullMeasurableSet]

private lemma measurable_oraclePairedLossDiff {ι : Type*} {nTest : ℕ} (j : ι)
    (xMinus : Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) (y : Fin nTest → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
    (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hmHat : Measurable mHat) :
    Measurable fun p : (Fin nTest → ℝ) × (Fin nTest → ℝ) ↦
      pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
        (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y :=
  measurable_pairedLossDiff hℓ hmHat
    (measurable_pi_iff.mpr fun i ↦ (measurable_reassembleCoord j).comp
      (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_fst)))
    (measurable_pi_iff.mpr fun i ↦ (measurable_reassembleCoord j).comp
      (measurable_const.prodMk ((measurable_pi_apply i).comp measurable_snd))) measurable_const

private lemma binomialHalfTail_succ_right (m s : ℕ) :
    binomialHalfTail m s ≤ binomialHalfTail (m + 1) s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [binomialHalfTail_zero_right, binomialHalfTail_zero_right]
  · rw [binomialHalfTail_def, binomialHalfTail_def]
    have hsplit : (∑ k ∈ Finset.Icc s (m + 1), (Nat.choose (m + 1) k : ℝ)) =
        (∑ k ∈ Finset.Icc s (m + 1), (Nat.choose m (k - 1) : ℝ)) +
          ∑ k ∈ Finset.Icc s (m + 1), (Nat.choose m k : ℝ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      obtain ⟨k', rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lt_of_lt_of_le hs (Finset.mem_Icc.mp hk).1))
      simp only [Nat.choose_succ_succ]; push_cast; ring
    have h1 : (∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ)) ≤
        ∑ k ∈ Finset.Icc s (m + 1), (Nat.choose m k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ m))
        fun _ _ _ ↦ Nat.cast_nonneg _
    have h2 : (∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ)) ≤
        ∑ k ∈ Finset.Icc s (m + 1), (Nat.choose m (k - 1) : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq (Finset.sum_image fun a ha b hb hab ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega)
    rw [pow_succ]
    calc (2 : ℝ)⁻¹ ^ m * ∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ)
        = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.Icc s m, (Nat.choose m k : ℝ)) := by ring
      _ ≤ (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ * ∑ k ∈ Finset.Icc s (m + 1), (Nat.choose (m + 1) k : ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Monotonicity of `binomialHalfTail K s` in `K` (`K ≤ n`). -/
theorem binomialHalfTail_mono_left {K n : ℕ} (hKn : K ≤ n) (s : ℕ) :
    binomialHalfTail K s ≤ binomialHalfTail n s := by
  induction hKn with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (binomialHalfTail_succ_right _ s)

section
variable {ι : Type*} {nTest : ℕ} (j : ι) (Pstar : Fin nTest → Measure ℝ)
  [∀ i, IsProbabilityMeasure (Pstar i)] (xMinus : Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j})
  (y : Fin nTest → ℝ) (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ)
  (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2) (hmHat : Measurable mHat) {α : ℝ} (hα : 0 ≤ α)
include hℓ hmHat hα

/-- Oracle null Type-I error control (`≤ α`) for `scpiSignOneSidedPValue`. -/
theorem oracle_scpiSignOneSidedPValue_le : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
    {p | scpiSignOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y ≤ α} ≤ α := by
  simp_rw [scpiSignOneSidedPValue_def]
  exact measureReal_pairedSignOneSidedPValue_le (measurable_oraclePairedLossDiff j xMinus y ℓ mHat
    hℓ hmHat) (oracle_isSignFlipInvariant j Pstar xMinus y ℓ mHat hℓ hmHat) hα

/-- Oracle null Type-I error control (`≤ α`) for `scpiSignTwoSidedPValue`. -/
theorem oracle_scpiSignTwoSidedPValue_le : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
    {p | scpiSignTwoSidedPValue ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y ≤ α} ≤ α := by
  simp_rw [scpiSignTwoSidedPValue_def]
  exact measureReal_pairedSignTwoSidedPValue_le (measurable_oraclePairedLossDiff j xMinus y ℓ mHat
    hℓ hmHat) (oracle_isSignFlipInvariant j Pstar xMinus y ℓ mHat hℓ hmHat) hα

/-- Oracle null Type-I error control (`≤ α`) for `scpiWilcoxonOneSidedPValue`. -/
theorem oracle_scpiWilcoxonOneSidedPValue_le : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
    {p | scpiWilcoxonOneSidedPValue ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y ≤ α} ≤ α := by
  simp_rw [scpiWilcoxonOneSidedPValue_def]
  exact measureReal_pairedWilcoxonOneSidedPValue_le (measurable_oraclePairedLossDiff j xMinus y ℓ
    mHat hℓ hmHat) (oracle_isSignFlipInvariant j Pstar xMinus y ℓ mHat hℓ hmHat) hα

/-- Oracle null Type-I error control (`≤ α`) for `scpiWilcoxonTwoSidedPValue`. -/
theorem oracle_scpiWilcoxonTwoSidedPValue_le : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
    {p | scpiWilcoxonTwoSidedPValue ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y ≤ α} ≤ α := by
  simp_rw [scpiWilcoxonTwoSidedPValue_def]
  exact measureReal_pairedWilcoxonTwoSidedPValue_le (measurable_oraclePairedLossDiff j xMinus y ℓ
    mHat hℓ hmHat) (oracle_isSignFlipInvariant j Pstar xMinus y ℓ mHat hℓ hmHat) hα

/-- Oracle Binomial tail domination matching Appendix G.3 (`q^{1-α}_{Bin(nTest, 0.5)}`). -/
theorem oracle_scpiSignBinomialTail_le : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
    {p | binomialHalfTail nTest (signTestPlus (pairedLossDiff ℓ mHat
      (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
      (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y)) ≤ α} ≤ α := by
  refine (measureReal_mono fun p hp ↦ ?_).trans
    (oracle_scpiSignOneSidedPValue_le j Pstar xMinus y ℓ mHat hℓ hmHat hα)
  have hnz : pairedNonzeroCount (pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i)
      (p.1 i)) (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y) ≤ nTest := by
    rw [pairedNonzeroCount_def]
    exact (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin nTest)
  change scpiSignOneSidedPValue _ _ _ _ _ ≤ α
  rw [scpiSignOneSidedPValue_def, pairedSignOneSidedPValue_def]
  exact (binomialHalfTail_mono_left hnz _).trans hp
end

end OracleNull

/-! ### 3. Total-variation finite-sample bounds -/

section TVBounds

/-- Product TV collapse (Appendix G.3 lines 1444–1446). -/
theorem probTvDist_prod_pi_eq {nTest : ℕ} (Pstar Pprime : Fin nTest → Measure ℝ)
    [∀ i, IsProbabilityMeasure (Pstar i)] [∀ i, IsProbabilityMeasure (Pprime i)] :
    probTvDist ((Measure.pi Pstar).prod (Measure.pi Pprime))
        ((Measure.pi Pstar).prod (Measure.pi Pstar)) =
      probTvDist (Measure.pi Pprime) (Measure.pi Pstar) := by
  rw [← probTvDist_map_eq_of_measurableEquiv MeasurableEquiv.prodComm]
  change probTvDist (((Measure.pi Pstar).prod (Measure.pi Pprime)).map Prod.swap)
      (((Measure.pi Pstar).prod (Measure.pi Pstar)).map Prod.swap) = _
  rw [Measure.prod_swap, Measure.prod_swap,
    ← Measure.compProd_const (μ := Measure.pi Pprime) (ν := Measure.pi Pstar),
    ← Measure.compProd_const (μ := Measure.pi Pstar) (ν := Measure.pi Pstar)]
  exact probTvDist_compProd_left (Measure.pi Pprime) (Measure.pi Pstar) (by simp)
    (Kernel.const _ (Measure.pi Pstar))

/-- Generic total-variation Type-I error transfer under `HasLaw`. -/
theorem measureReal_le_add_probTvDist_of_hasLaw {Ω χ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace χ] {P : Measure Ω} {μStar μPrime : Measure χ}
    [IsProbabilityMeasure μStar] [IsProbabilityMeasure μPrime] {Z : Ω → χ} {φ : χ → ℝ}
    (hLaw : HasLaw Z μPrime P) (hφ : Measurable φ) {α : ℝ}
    (hOracle : μStar.real {x | φ x ≤ α} ≤ α) :
    P.real {ω | φ (Z ω) ≤ α} ≤ α + probTvDist μPrime μStar := by
  have hE : MeasurableSet {x : χ | φ x ≤ α} := measurableSet_le hφ measurable_const
  rw [hLaw.measureReal_eq hE]
  have hdiff := (le_abs_self (μPrime.real {x | φ x ≤ α} - μStar.real {x | φ x ≤ α})).trans
    (abs_measureReal_sub_le_probTvDist μPrime μStar hE)
  linarith

section
variable {ι Ω : Type*} {nTest : ℕ} [MeasurableSpace Ω] {P : Measure Ω}
  (j : ι) {Pstar Pprime : Fin nTest → Measure ℝ} [∀ i, IsProbabilityMeasure (Pstar i)]
  [∀ i, IsProbabilityMeasure (Pprime i)] {xJ xTildeJ' : Ω → Fin nTest → ℝ}
  (hLaw : HasLaw (fun ω ↦ (xJ ω, xTildeJ' ω)) ((Measure.pi Pstar).prod (Measure.pi Pprime)) P)
  (xMinus : Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) (y : Fin nTest → ℝ)
  (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ) (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
  (hmHat : Measurable mHat) {α : ℝ}

include hLaw hℓ hmHat

private lemma th_wcx_TV_aux {pval : (Fin nTest → ℝ) → ℝ} (hpval : Measurable pval)
    (hOracle : ((Measure.pi Pstar).prod (Measure.pi Pstar)).real
      {p | pval (pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (p.1 i))
        (fun i ↦ reassembleCoord j (xMinus i) (p.2 i)) y) ≤ α} ≤ α) :
    P.real {ω | pval (pairedLossDiff ℓ mHat (fun i ↦ reassembleCoord j (xMinus i) (xJ ω i))
      (fun i ↦ reassembleCoord j (xMinus i) (xTildeJ' ω i)) y) ≤ α} ≤
      α + probTvDist (Measure.pi Pprime) (Measure.pi Pstar) := by
  rw [← probTvDist_prod_pi_eq Pstar Pprime]
  exact measureReal_le_add_probTvDist_of_hasLaw hLaw
    (hpval.comp (measurable_oraclePairedLossDiff j xMinus y ℓ mHat hℓ hmHat)) hOracle

/-- Finite-sample TV Type-I error control (`\label{th:wcx_TV}`, Appendix G.3 lines 1446/1461). -/
theorem th_wcx_TV_of_hasLaw (hα : 0 ≤ α) :
    let X := fun ω i ↦ reassembleCoord j (xMinus i) (xJ ω i)
    let XT := fun ω i ↦ reassembleCoord j (xMinus i) (xTildeJ' ω i)
    let tv := probTvDist (Measure.pi Pprime) (Measure.pi Pstar)
    P.real {ω | scpiSignOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiSignTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiWilcoxonTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv := by
  simp only [scpiSignOneSidedPValue_def, scpiSignTwoSidedPValue_def,
    scpiWilcoxonOneSidedPValue_def, scpiWilcoxonTwoSidedPValue_def]
  exact ⟨th_wcx_TV_aux j hLaw xMinus y ℓ mHat hℓ hmHat measurable_pairedSignOneSidedPValue
      (by simpa only [scpiSignOneSidedPValue_def] using
        oracle_scpiSignOneSidedPValue_le j Pstar xMinus y ℓ mHat hℓ hmHat hα),
    th_wcx_TV_aux j hLaw xMinus y ℓ mHat hℓ hmHat measurable_pairedSignTwoSidedPValue
      (by simpa only [scpiSignTwoSidedPValue_def] using
        oracle_scpiSignTwoSidedPValue_le j Pstar xMinus y ℓ mHat hℓ hmHat hα),
    th_wcx_TV_aux j hLaw xMinus y ℓ mHat hℓ hmHat measurable_pairedWilcoxonOneSidedPValue
      (by simpa only [scpiWilcoxonOneSidedPValue_def] using
        oracle_scpiWilcoxonOneSidedPValue_le j Pstar xMinus y ℓ mHat hℓ hmHat hα),
    th_wcx_TV_aux j hLaw xMinus y ℓ mHat hℓ hmHat measurable_pairedWilcoxonTwoSidedPValue
      (by simpa only [scpiWilcoxonTwoSidedPValue_def] using
        oracle_scpiWilcoxonTwoSidedPValue_le j Pstar xMinus y ℓ mHat hℓ hmHat hα)⟩

/-- Additive and Weierstrass product single-coordinate corollaries of `th_wcx_TV_of_hasLaw`. -/
theorem th_wcx_TV_sum_of_hasLaw (hα : 0 ≤ α) :
    let X := fun ω i ↦ reassembleCoord j (xMinus i) (xJ ω i)
    let XT := fun ω i ↦ reassembleCoord j (xMinus i) (xTildeJ' ω i)
    let tvSum := min (1 : ℝ) (∑ i : Fin nTest, probTvDist (Pprime i) (Pstar i))
    let tvProd := 1 - ∏ i : Fin nTest, (1 - probTvDist (Pprime i) (Pstar i))
    (P.real {ω | scpiSignOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvSum ∧
      P.real {ω | scpiSignTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvSum ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvSum ∧
      P.real {ω | scpiWilcoxonTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvSum) ∧
    (P.real {ω | scpiSignOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvProd ∧
      P.real {ω | scpiSignTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvProd ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvProd ∧
      P.real {ω | scpiWilcoxonTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tvProd) := by
  obtain ⟨h1, h2, h3, h4⟩ := th_wcx_TV_of_hasLaw j hLaw xMinus y ℓ mHat hℓ hmHat hα
  have hm := add_le_add (le_refl α) (probTvDist_pi_le_min_one_sum Pprime Pstar)
  have hp := add_le_add (le_refl α) (probTvDist_pi_le_one_sub_prod Pprime Pstar)
  exact ⟨⟨h1.trans hm, h2.trans hm, h3.trans hm, h4.trans hm⟩,
    ⟨h1.trans hp, h2.trans hp, h3.trans hp, h4.trans hp⟩⟩
end

/-- Single-observation (`nTest = 1`) specialization of Theorem `\label{th:wcx_TV}`. -/
theorem th_wcx_TV_single {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (j : ι) {Pstar Pprime : Fin 1 → Measure ℝ} [∀ i, IsProbabilityMeasure (Pstar i)]
    [∀ i, IsProbabilityMeasure (Pprime i)] {xJ xTildeJ' : Ω → Fin 1 → ℝ}
    (hLaw : HasLaw (fun ω ↦ (xJ ω, xTildeJ' ω)) ((Measure.pi Pstar).prod (Measure.pi Pprime)) P)
    (xMinus : Fin 1 → EuclideanSpace ℝ {l : ι // l ≠ j}) (y : Fin 1 → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (mHat : EuclideanSpace ℝ ι → ℝ) (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
    (hmHat : Measurable mHat) {α : ℝ} (hα : 0 ≤ α) :
    let X := fun ω i ↦ reassembleCoord j (xMinus i) (xJ ω i)
    let XT := fun ω i ↦ reassembleCoord j (xMinus i) (xTildeJ' ω i)
    let tv := probTvDist (Pprime 0) (Pstar 0)
    P.real {ω | scpiSignOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiSignTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiWilcoxonOneSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv ∧
    P.real {ω | scpiWilcoxonTwoSidedPValue ℓ mHat (X ω) (XT ω) y ≤ α} ≤ α + tv := by
  obtain ⟨h1, h2, h3, h4⟩ := th_wcx_TV_of_hasLaw j hLaw xMinus y ℓ mHat hℓ hmHat hα
  have hle : probTvDist (Measure.pi Pprime) (Measure.pi Pstar) ≤ probTvDist (Pprime 0) (Pstar 0) :=
    by simpa [Fin.sum_univ_one] using probTvDist_pi_le_sum_probTvDist Pprime Pstar
  have hle' := add_le_add (le_refl α) hle
  exact ⟨h1.trans hle', h2.trans hle', h3.trans hle', h4.trans hle'⟩

/-- Under `X^j ⟂ Y | X^{-j}`, conditioning `X^j` on `(X^{-j}, Y)` factors via `κStar.comap`. -/
theorem condDistrib_eq_of_condIndepFun {ι : Type*} [StandardBorelSpace (EuclideanSpace ℝ ι)]
    (j : ι) (P₀ : Measure (EuclideanSpace ℝ ι × ℝ)) [IsProbabilityMeasure P₀]
    (hCI : (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) ⟂ᵢ[fun z : EuclideanSpace ℝ ι × ℝ ↦
      dropCoord j z.1, (measurable_dropCoord j).comp measurable_fst; P₀]
      (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ)) :
    let κStar : Kernel (EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ :=
      condDistrib (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j)
        (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) P₀
    P₀.map (fun z ↦ ((dropCoord j z.1, z.2), z.1 j)) =
      (P₀.map (fun z ↦ (dropCoord j z.1, z.2))) ⊗ₘ
        (κStar.comap (Prod.fst : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ → _) measurable_fst) := by
  have hX : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ z.1 j) :=
    (measurable_eval_euclideanSpace j).comp measurable_fst
  have hW : Measurable (fun z : EuclideanSpace ℝ ι × ℝ ↦ dropCoord j z.1) :=
    (measurable_dropCoord j).comp measurable_fst
  have hZ : Measurable (Prod.snd : EuclideanSpace ℝ ι × ℝ → ℝ) := measurable_snd
  have h := CondIndepFun.map_prod_eq_compProd_prodMkRight hX hZ hW hCI.symm
  rw [Kernel.prodMkRight] at h
  exact h

private lemma compProd_real_le_of_slice {Base χ : Type*} [MeasurableSpace Base]
    [MeasurableSpace χ] (μBase : Measure Base) [IsProbabilityMeasure μBase] (κ : Kernel Base χ)
    [IsMarkovKernel κ] {E : Set (Base × χ)} (hE : MeasurableSet E) {α : ℝ} (hα : 0 ≤ α)
    (hSlice : ∀ q, (κ q).real (Prod.mk q ⁻¹' E) ≤ α) : (μBase ⊗ₘ κ).real E ≤ α := by
  rw [measureReal_def, Measure.compProd_apply hE]; refine ENNReal.toReal_le_of_le_ofReal hα ?_
  calc ∫⁻ q, κ q (Prod.mk q ⁻¹' E) ∂μBase ≤ ∫⁻ _ : Base, ENNReal.ofReal α ∂μBase :=
        lintegral_mono fun q ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (κ q) (Prod.mk q ⁻¹' E))]
          exact ENNReal.ofReal_le_ofReal (hSlice q)
    _ = ENNReal.ofReal α := by simp

private lemma measurable_condIndep_pairedLossDiff {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ]
    (j : ι) (ℓ : ℝ → ℝ → ℝ) (mHat : Θ → EuclideanSpace ℝ ι → ℝ)
    (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
    (hmHat : Measurable fun p : Θ × EuclideanSpace ℝ ι ↦ mHat p.1 p.2) :
    Measurable fun p : (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)) ×
        ((Fin nTest → ℝ) × (Fin nTest → ℝ)) ↦ pairedLossDiff ℓ (mHat p.1.1)
      (fun i ↦ reassembleCoord j (p.1.2.1 i) (p.2.1 i))
      (fun i ↦ reassembleCoord j (p.1.2.1 i) (p.2.2 i)) p.1.2.2 := by
  let Dom := (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)) ×
    ((Fin nTest → ℝ) × (Fin nTest → ℝ))
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hxm : Measurable fun p : Dom ↦ p.1.2.1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hx1 : Measurable fun p : Dom ↦ reassembleCoord j (p.1.2.1 i) (p.2.1 i) :=
    (measurable_reassembleCoord j).comp
      (hxm.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
  have hx2 : Measurable fun p : Dom ↦ reassembleCoord j (p.1.2.1 i) (p.2.2 i) :=
    (measurable_reassembleCoord j).comp
      (hxm.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hy : Measurable fun p : Dom ↦ p.1.2.2 i :=
    (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  simp_rw [pairedLossDiff_apply]
  exact (hℓ.comp ((hmHat.comp ((measurable_fst.comp measurable_fst).prodMk hx2)).prodMk hy)).sub
    (hℓ.comp ((hmHat.comp ((measurable_fst.comp measurable_fst).prodMk hx1)).prodMk hy))

private noncomputable def condPiStar {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ] {j : ι}
    (κStar : Kernel (EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) :
    Kernel (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ))
      (Fin nTest → ℝ) :=
  (@Kernel.parallelPi (Fin nTest) _ (fun _ ↦ EuclideanSpace ℝ {l : ι // l ≠ j}) (fun _ ↦ ℝ) _ _
    (fun _ ↦ κStar)).comap (fun q i ↦ q.2.1 i)
    (measurable_pi_iff.mpr fun i ↦
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))

private instance instIsMarkovKernelCondPiStar {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ]
    {j : ι} (κStar : Kernel (EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κStar] :
    IsMarkovKernel (condPiStar (Θ := Θ) (nTest := nTest) (j := j) κStar) := by
  unfold condPiStar; infer_instance

private noncomputable def condPiPrime {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ] {j : ι}
    (κPrime : Kernel (Θ × EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) :
    Kernel (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ))
      (Fin nTest → ℝ) :=
  (@Kernel.parallelPi (Fin nTest) _ (fun _ ↦ Θ × EuclideanSpace ℝ {l : ι // l ≠ j}) (fun _ ↦ ℝ)
    _ _ (fun _ ↦ κPrime)).comap (fun q i ↦ (q.1, q.2.1 i))
    (measurable_pi_iff.mpr fun i ↦
      measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))

private instance instIsMarkovKernelCondPiPrime {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ]
    {j : ι} (κPrime : Kernel (Θ × EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κPrime] :
    IsMarkovKernel (condPiPrime (nTest := nTest) (j := j) κPrime) := by
  unfold condPiPrime; infer_instance

private lemma integral_probTvDist_pi_le_sum {ι Θ : Type*} {nTest : ℕ} [MeasurableSpace Θ]
    {j : ι} (κStar : Kernel (EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κStar]
    (κPrime : Kernel (Θ × EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κPrime]
    (μBase : Measure (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)))
    [IsProbabilityMeasure μBase] :
    ∫ q, probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
        (Measure.pi fun i ↦ κStar (q.2.1 i)) ∂μBase ≤
      ∑ i : Fin nTest, ∫ q, probTvDist (κPrime (q.1, q.2.1 i)) (κStar (q.2.1 i)) ∂μBase := by
  let Base := Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)
  have hL : Integrable (fun q : Base ↦ probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
      (Measure.pi fun i ↦ κStar (q.2.1 i))) μBase :=
    Integrable.of_bound ((show (fun q : Base ↦ probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
        (Measure.pi fun i ↦ κStar (q.2.1 i))) = fun q ↦ probTvDist (condPiPrime (j := j) κPrime q)
          (condPiStar (j := j) κStar q) from funext fun q ↦ by
        simp only [condPiPrime, condPiStar, Kernel.comap_apply, Kernel.parallelPi_apply]) ▸
      measurable_probTvDist_kernel (condPiPrime (j := j) κPrime)
        (condPiStar (j := j) κStar)).aestronglyMeasurable 1 (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _)
  have hR : ∀ i : Fin nTest, Integrable (fun q : Base ↦
      probTvDist (κPrime (q.1, q.2.1 i)) (κStar (q.2.1 i))) μBase := fun i ↦
    Integrable.of_bound (measurable_probTvDist_kernel
      (κPrime.comap (fun q : Base ↦ (q.1, q.2.1 i)) (measurable_fst.prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))))
      (κStar.comap (fun q : Base ↦ q.2.1 i) ((measurable_pi_apply i).comp
        (measurable_fst.comp measurable_snd)))).aestronglyMeasurable 1 (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (probTvDist_nonneg _ _)]; exact probTvDist_le_one _ _)
  exact (integral_mono hL (integrable_finsetSum _ fun i _ ↦ hR i)
    fun q ↦ probTvDist_pi_le_sum_probTvDist _ _).trans_eq (integral_finsetSum _ fun i _ ↦ hR i)

/-- Full conditional kernel integration version of Theorem `\label{th:wcx_TV}` over `compProd`. -/
theorem th_wcx_TV_condIndepFun {ι Ω Θ : Type*} {nTest : ℕ} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (j : ι) {P : Measure Ω}
    (κStar : Kernel (EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κStar]
    (κPrime : Kernel (Θ × EuclideanSpace ℝ {l : ι // l ≠ j}) ℝ) [IsMarkovKernel κPrime]
    (μBase : Measure (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)))
    [IsProbabilityMeasure μBase]
    (κJoint : Kernel (Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ))
      ((Fin nTest → ℝ) × (Fin nTest → ℝ)))
    (hκJoint : ∀ q, κJoint q =
      (Measure.pi fun i ↦ κStar (q.2.1 i)).prod (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i)))
    {θ : Ω → Θ} {xMinus : Ω → Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}}
    {y : Ω → Fin nTest → ℝ} {xJ xTildeJ' : Ω → Fin nTest → ℝ}
    (hLaw : HasLaw (fun ω ↦ ((θ ω, xMinus ω, y ω), (xJ ω, xTildeJ' ω))) (μBase ⊗ₘ κJoint) P)
    (ℓ : ℝ → ℝ → ℝ) (mHat : Θ → EuclideanSpace ℝ ι → ℝ)
    (hℓ : Measurable fun p : ℝ × ℝ ↦ ℓ p.1 p.2)
    (hmHat : Measurable fun p : Θ × EuclideanSpace ℝ ι ↦ mHat p.1 p.2) {α : ℝ} (hα : 0 ≤ α) :
    let X := fun ω i ↦ reassembleCoord j (xMinus ω i) (xJ ω i)
    let XT := fun ω i ↦ reassembleCoord j (xMinus ω i) (xTildeJ' ω i)
    let tvInt := ∫ q, probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
      (Measure.pi fun i ↦ κStar (q.2.1 i)) ∂μBase
    let tvSumInt := ∑ i : Fin nTest,
      ∫ q, probTvDist (κPrime (q.1, q.2.1 i)) (κStar (q.2.1 i)) ∂μBase
    (P.real {ω | scpiSignOneSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤ α + tvInt ∧
      P.real {ω | scpiSignTwoSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤ α + tvInt ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤
        α + tvInt ∧
      P.real {ω | scpiWilcoxonTwoSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤
        α + tvInt) ∧
    (P.real {ω | scpiSignOneSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤ α + tvSumInt ∧
      P.real {ω | scpiSignTwoSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤
        α + tvSumInt ∧
      P.real {ω | scpiWilcoxonOneSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤
        α + tvSumInt ∧
      P.real {ω | scpiWilcoxonTwoSidedPValue ℓ (mHat (θ ω)) (X ω) (XT ω) (y ω) ≤ α} ≤
        α + tvSumInt) := by
  let Base := Θ × (Fin nTest → EuclideanSpace ℝ {l : ι // l ≠ j}) × (Fin nTest → ℝ)
  let κStarJoint : Kernel Base ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
    condPiStar (Θ := Θ) (j := j) (nTest := nTest) κStar ×ₖ
      condPiStar (Θ := Θ) (j := j) (nTest := nTest) κStar
  let κPrimeJoint : Kernel Base ((Fin nTest → ℝ) × (Fin nTest → ℝ)) :=
    condPiStar (Θ := Θ) (j := j) (nTest := nTest) κStar ×ₖ
      condPiPrime (j := j) (nTest := nTest) κPrime
  have hκJoint_eq : κJoint = κPrimeJoint := by
    ext q : 1; rw [hκJoint q, Kernel.prod_apply]
    simp only [condPiStar, condPiPrime, Kernel.comap_apply, Kernel.parallelPi_apply]
  have _ : IsMarkovKernel κJoint := hκJoint_eq ▸ inferInstance
  have htv_cp : probTvDist (μBase ⊗ₘ κJoint) (μBase ⊗ₘ κStarJoint) =
      ∫ q, probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
        (Measure.pi fun i ↦ κStar (q.2.1 i)) ∂μBase := by
    rw [hκJoint_eq, probTvDist_compProd_right]; congr 1; funext q
    simp only [κStarJoint, κPrimeJoint, Kernel.prod_apply, condPiStar, condPiPrime,
      Kernel.comap_apply, Kernel.parallelPi_apply]
    exact probTvDist_prod_pi_eq _ _
  have hDiff_meas := measurable_condIndep_pairedLossDiff (nTest := nTest) j ℓ mHat hℓ hmHat
  have hmHat_q : ∀ q : Base, Measurable (mHat q.1) := fun q ↦
    hmHat.comp (measurable_const.prodMk measurable_id)
  have hBound : ∀ (pval : (Fin nTest → ℝ) → ℝ), Measurable pval →
      (∀ q : Base, ((Measure.pi fun i ↦ κStar (q.2.1 i)).prod
        (Measure.pi fun i ↦ κStar (q.2.1 i))).real {r | pval (pairedLossDiff ℓ (mHat q.1)
          (fun i ↦ reassembleCoord j (q.2.1 i) (r.1 i))
          (fun i ↦ reassembleCoord j (q.2.1 i) (r.2 i)) q.2.2) ≤ α} ≤ α) →
      P.real {ω | pval (pairedLossDiff ℓ (mHat (θ ω)) (fun i ↦ reassembleCoord j (xMinus ω i)
        (xJ ω i)) (fun i ↦ reassembleCoord j (xMinus ω i) (xTildeJ' ω i)) (y ω)) ≤ α} ≤
        α + ∫ q, probTvDist (Measure.pi fun i ↦ κPrime (q.1, q.2.1 i))
          (Measure.pi fun i ↦ κStar (q.2.1 i)) ∂μBase := fun pval hpval hSlice ↦ by
    rw [← htv_cp]
    refine measureReal_le_add_probTvDist_of_hasLaw hLaw (hpval.comp hDiff_meas)
      (compProd_real_le_of_slice μBase κStarJoint
        (measurableSet_le (hpval.comp hDiff_meas) measurable_const) hα fun q ↦ ?_)
    simpa only [κStarJoint, Kernel.prod_apply, condPiStar, Kernel.comap_apply,
      Kernel.parallelPi_apply, Set.preimage_ofPred_eq, Function.comp_apply] using hSlice q
  have hb1 := hBound pairedSignOneSidedPValue measurable_pairedSignOneSidedPValue fun q ↦ by
    simpa only [scpiSignOneSidedPValue_def] using oracle_scpiSignOneSidedPValue_le
      j (fun i ↦ κStar (q.2.1 i)) q.2.1 q.2.2 ℓ (mHat q.1) hℓ (hmHat_q q) hα
  have hb2 := hBound pairedSignTwoSidedPValue measurable_pairedSignTwoSidedPValue fun q ↦ by
    simpa only [scpiSignTwoSidedPValue_def] using oracle_scpiSignTwoSidedPValue_le
      j (fun i ↦ κStar (q.2.1 i)) q.2.1 q.2.2 ℓ (mHat q.1) hℓ (hmHat_q q) hα
  have hb3 := hBound pairedWilcoxonOneSidedPValue measurable_pairedWilcoxonOneSidedPValue fun q ↦ by
    simpa only [scpiWilcoxonOneSidedPValue_def] using oracle_scpiWilcoxonOneSidedPValue_le
      j (fun i ↦ κStar (q.2.1 i)) q.2.1 q.2.2 ℓ (mHat q.1) hℓ (hmHat_q q) hα
  have hb4 := hBound pairedWilcoxonTwoSidedPValue measurable_pairedWilcoxonTwoSidedPValue fun q ↦ by
    simpa only [scpiWilcoxonTwoSidedPValue_def] using oracle_scpiWilcoxonTwoSidedPValue_le
      j (fun i ↦ κStar (q.2.1 i)) q.2.1 q.2.2 ℓ (mHat q.1) hℓ (hmHat_q q) hα
  have hSum := add_le_add (le_refl α) (integral_probTvDist_pi_le_sum κStar κPrime μBase)
  simp only [scpiSignOneSidedPValue_def, scpiSignTwoSidedPValue_def,
    scpiWilcoxonOneSidedPValue_def, scpiWilcoxonTwoSidedPValue_def]
  exact ⟨⟨hb1, hb2, hb3, hb4⟩, ⟨hb1.trans hSum, hb2.trans hSum, hb3.trans hSum, hb4.trans hSum⟩⟩

end TVBounds

end Papers.arxiv_2501_17520

end
