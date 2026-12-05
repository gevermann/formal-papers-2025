module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya, Hemant Tyagi, "Matching
   correlated VAR time series", arXiv:2511.18553, https://arxiv.org/abs/2511.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2511_18553.AugmentingCycles
public import Papers.arxiv_2511_18553.CycleMatrix
public import Papers.arxiv_2511_18553.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2511_18553.DeterminantBound

/-!
# Recovery Guarantees for Linear Assignment Matching of Correlated VAR(1) Time Series

This module establishes the first-moment mismatch expectation bound, noiseless exact recovery, and
the three asymptotic recovery regimes (`thm:main_upper_bound`, `lem:error_bound_genA_regime1`,
`lem:error_bound_genA_regime2`, `lem:error_bound_genA_regime3`) for linear assignment matching of
correlated `CVAR(1)` time series under standard Lean axioms, together with a non-degenerate
intended-domain witness and a counterexample witnessing the `lem:det_PtP` source erratum.

## Main declarations

* `Papers.«arxiv-2511.18553».IsCVARData.ae_eq_of_isLAEstimator_of_sigma_zero`,
  `Papers.«arxiv-2511.18553».expected_card_mismatchSet_eq_zero_of_sigma_zero`:
  noiseless (`σ = 0`, `0 < d`) almost-sure exact recovery of `πStar` by any linear assignment
  estimator.
* `Papers.«arxiv-2511.18553».expected_card_mismatchSet_le`,
  `Papers.«arxiv-2511.18553».expected_card_mismatchSet_laEstimator_le`:
  first-moment upper bound on the expected Hamming mismatch count `𝔼[|ε|]` for `0 < σ` and
  `‖AStar‖ < 1`.
* `Papers.«arxiv-2511.18553».sZero`: baseline scaling parameter `2 ^ (1 / d)`.
* `Papers.«arxiv-2511.18553».lem_error_bound_genA_regime1`,
  `Papers.«arxiv-2511.18553».lem_error_bound_genA_regime2`,
  `Papers.«arxiv-2511.18553».lem_error_bound_genA_regime3`:
  perfect recovery (`𝔼[|ε|] → 0`, `|ε| = 0` w.h.p.), constant-order recovery (`𝔼[|ε|] = O(1)`,
  `|ε| ≤ f T` w.h.p. for `f T → ∞`), and sublinear-order recovery bounds.
* `Papers.«arxiv-2511.18553».main_upper_bound`,
  `Papers.«arxiv-2511.18553».laEstimator_main_upper_bound`:
  three-regime recovery theorem (`thm:main_upper_bound`) for arbitrary measurable linear assignment
  estimators and canonically for `laEstimator`.
* `Papers.«arxiv-2511.18553».exampleAStar`,
  `Papers.«arxiv-2511.18553».nonvacuity_main_upper_bound_witness`:
  concrete non-degenerate `2 × 2` non-symmetric `CVAR(1)` witness confirming joint
  satisfiability of all hypotheses of `main_upper_bound`.
* `Papers.«arxiv-2511.18553».det_PtP_formula_counterexample`:
  concrete canonical `3`-cycle counterexample showing why `\label{lem:det_PtP}` requires decreasing
  indices `i_1 > i_2 > ⋯ > i_t` and `i_k - i_{k+1} - 1`.

## Source correspondence

* `introduction.tex`:
  * Section `\label{subsec:corr_var_model}` Remark 2 (`σ = 0` recovery):
    `IsCVARData.ae_eq_of_isLAEstimator_of_sigma_zero`,
    `expected_card_mismatchSet_eq_zero_of_sigma_zero`.
* `analysis.tex`:
  * `\label{eq:first_moment}` (`42–47`): `expected_card_mismatchSet_le`.
  * `\label{lem:det_PtP}` (`827–840`): `det_PtP_formula_counterexample`.
* `problem_setup.tex`:
  * `\label{thm:main_upper_bound}` (`252–287`): `sZero`, `main_upper_bound`,
    `laEstimator_main_upper_bound`.
* `error_bound_working_file.tex`:
  * `\label{lem:error_bound_genA_regime1}` (`7–44`): `lem_error_bound_genA_regime1`.
  * `\label{lem:error_bound_genA_regime2}` (`51–64`): `lem_error_bound_genA_regime2`.
  * `\label{lem:error_bound_genA_regime3}` (`71–102`): `lem_error_bound_genA_regime3`.

## Formalization notes

* Lemma 10 (`analysis.tex:827–840`) omits the
  decreasing order condition `i_1 > i_2 > ⋯ > i_t` and prints `i_k - i_{k-1} - 1` instead of
  `i_k - i_{k+1} - 1`; see `det_PtP_formula_counterexample` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2511_18553

/-! ### 1. Noiseless exact recovery and general first-moment mismatch bound -/

section FirstMoment

private lemma measurableSet_injective_colVec (d T : ℕ) :
    MeasurableSet
      {p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
        Function.Injective (colVec p.1)} := by
  have heq :
      {p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
        Function.Injective (colVec p.1)} =
      ⋂ t₁ : Fin T, ⋂ t₂ : Fin T, ⋂ (_ : t₁ ≠ t₂),
        {p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ |
          colVec p.1 t₁ ≠ colVec p.1 t₂} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ne_eq]
    constructor
    · intro hinj t₁ t₂ hne heq; exact hne (hinj heq)
    · intro h t₁ t₂ heq; by_contra hne; exact h t₁ t₂ hne heq
  rw [heq]
  refine MeasurableSet.iInter fun t₁ ↦ MeasurableSet.iInter fun t₂ ↦
    MeasurableSet.iInter fun _ ↦ ?_
  exact (isClosed_eq ((continuous_colVec t₁).comp continuous_fst)
    ((continuous_colVec t₂).comp continuous_fst)).measurableSet.compl

/-- In positive dimension `0 < d`, columns of `X ω` under `IsCVARData` are almost surely
injective. -/
theorem IsCVARData.ae_injective_colVec {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (hd : 0 < d) {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {σ : ℝ} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar σ μ) :
    ∀ᵐ ω ∂μ, Function.Injective (colVec (X ω)) := by
  let _ : IsProbabilityMeasure μ := hdata.isProbabilityMeasure
  let S : Set (Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ) :=
    {p | Function.Injective (colVec p.1)}
  have hS : MeasurableSet S := measurableSet_injective_colVec d T
  have hcanon : cvarNoiseMeasure d T {ω | cvarObsMap AStar πStar σ ω ∈ S}ᶜ = 0 := by
    have hc : {ω : NoiseSpace d T | cvarObsMap AStar πStar σ ω ∈ S}ᶜ =
        {ω : NoiseSpace d T | ¬ Function.Injective (colVec (cvarObsMap AStar πStar σ ω).1)} :=
      rfl
    rw [hc, ← ae_iff]
    filter_upwards [ae_injective_varTrajectory hd AStar] with ω hω t₁ t₂ ht
    apply hω
    simpa [cvarObsMap_apply] using ht
  rw [ae_iff]
  have hcompl : {ω | ¬ Function.Injective (colVec (X ω))} =
      {ω | (X ω, XSharp ω) ∈ Sᶜ} := rfl
  rw [hcompl, hdata.measure_eq hS.compl]
  exact hcanon

/-- In the noiseless model (`σ = 0`, `0 < d`), almost surely every linear assignment estimator
for `(X ω, XSharp ω)` equals `πStar`. -/
theorem IsCVARData.ae_eq_of_isLAEstimator_of_sigma_zero {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (hd : 0 < d) {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar 0 μ) :
    ∀ᵐ ω ∂μ, ∀ πHat : Equiv.Perm (Fin T),
      IsLAEstimator (X ω) (XSharp ω) πHat → πHat = πStar := by
  filter_upwards [hdata.ae_injective_colVec hd, hdata.ae_unique_perm_of_sigma_zero hd] with
    ω hinj huniq πHat hla
  have hcol : ∀ t : Fin T, colVec (XSharp ω) t = colVec (X ω) (πStar t) :=
    (huniq πStar).mpr rfl
  have hopt := (isLAEstimator_iff_similarityMat (X ω) (XSharp ω) πHat).mp hla πStar
  have hsum_piStar :
      ∑ t : Fin T, similarityMat (X ω) (XSharp ω) t (πStar t) =
        ∑ t : Fin T, ‖colVec (X ω) (πStar t)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [similarityMat_apply, hcol t, real_inner_self_eq_norm_sq]
  have hsum_piHat :
      ∑ t : Fin T, similarityMat (X ω) (XSharp ω) t (πHat t) =
        ∑ t : Fin T, ⟪colVec (X ω) (πStar t), colVec (X ω) (πHat t)⟫_ℝ := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [similarityMat_apply, hcol t]
  have hnorm_eq :
      ∑ t : Fin T, ‖colVec (X ω) (πHat t)‖ ^ 2 =
        ∑ t : Fin T, ‖colVec (X ω) (πStar t)‖ ^ 2 := by
    rw [Equiv.sum_comp πHat (fun u ↦ ‖colVec (X ω) u‖ ^ 2),
      Equiv.sum_comp πStar (fun u ↦ ‖colVec (X ω) u‖ ^ 2)]
  have hsq_sum :
      ∑ t : Fin T, ‖colVec (X ω) (πStar t) - colVec (X ω) (πHat t)‖ ^ 2 ≤ 0 := by
    have hexp :
        ∑ t : Fin T, ‖colVec (X ω) (πStar t) - colVec (X ω) (πHat t)‖ ^ 2 =
          ∑ t : Fin T, ‖colVec (X ω) (πStar t)‖ ^ 2 -
            2 * ∑ t : Fin T, ⟪colVec (X ω) (πStar t), colVec (X ω) (πHat t)⟫_ℝ +
              ∑ t : Fin T, ‖colVec (X ω) (πHat t)‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
    rw [hexp, hnorm_eq, ← hsum_piStar, ← hsum_piHat]
    linarith
  have hsq_zero :
      ∀ t : Fin T, ‖colVec (X ω) (πStar t) - colVec (X ω) (πHat t)‖ ^ 2 = 0 := fun t ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp
      (le_antisymm hsq_sum (Finset.sum_nonneg fun s _ ↦ sq_nonneg _)) t (Finset.mem_univ t)
  apply Equiv.ext
  intro t
  exact (hinj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hsq_zero t))))).symm

/-- In the noiseless model (`σ = 0`, `0 < d`), any linear assignment estimator satisfies
`πHat ω = πStar` almost surely, has expected mismatch count `0`, and recovers `πStar` with
probability `1`. -/
theorem expected_card_mismatchSet_eq_zero_of_sigma_zero {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    (hd : 0 < d) {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {πStar : Equiv.Perm (Fin T)} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar 0 μ) {πHat : Ω → Equiv.Perm (Fin T)}
    (hπ_la : ∀ᵐ ω ∂μ, IsLAEstimator (X ω) (XSharp ω) (πHat ω)) :
    (∀ᵐ ω ∂μ, (mismatchSet (πHat ω) πStar).card = 0) ∧
      (∫ ω, ((mismatchSet (πHat ω) πStar).card : ℝ) ∂μ = 0) ∧
      (μ {ω | (mismatchSet (πHat ω) πStar).card = 0} = 1) := by
  let _ : IsProbabilityMeasure μ := hdata.isProbabilityMeasure
  have hae : ∀ᵐ ω ∂μ, (mismatchSet (πHat ω) πStar).card = 0 := by
    filter_upwards [hdata.ae_eq_of_isLAEstimator_of_sigma_zero hd, hπ_la] with ω huniq hla
    rw [huniq (πHat ω) hla, mismatchSet_self, Finset.card_empty]
  have hint : ∫ ω, ((mismatchSet (πHat ω) πStar).card : ℝ) ∂μ = 0 := by
    rw [integral_congr_ae (hae.mono fun ω hω ↦
      show ((mismatchSet (πHat ω) πStar).card : ℝ) = 0 by simp [hω]), integral_zero]
  have hprob : μ {ω | (mismatchSet (πHat ω) πStar).card = 0} = 1 := by
    rw [← measure_univ (μ := μ)]
    exact measure_congr (hae.mono fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hω⟩)
  exact ⟨hae, hint, hprob⟩

/-- Any `AEMeasurable` permutation estimator `πHat` has integrable Hamming mismatch cardinality
`ω ↦ ((mismatchSet (πHat ω) πStar).card : ℝ)` on a probability space. -/
lemma integrable_card_mismatchSet {Ω : Type*} [MeasurableSpace Ω] {T : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {πHat : Ω → Equiv.Perm (Fin T)}
    (hπ_meas : AEMeasurable πHat μ) (πStar : Equiv.Perm (Fin T)) :
    Integrable (fun ω ↦ ((mismatchSet (πHat ω) πStar).card : ℝ)) μ := by
  refine Integrable.of_bound
    ((measurable_of_finite
      (fun π : Equiv.Perm (Fin T) ↦ ((mismatchSet π πStar).card : ℝ))).comp_aemeasurable
      hπ_meas).aestronglyMeasurable (T : ℝ) ?_
  filter_upwards with ω
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast card_mismatchSet_le (πHat ω) πStar

/-- **First-moment bound** (`analysis.tex:42–47`, `prop:tcycles`, `prop:det_bound`): for `0 < σ` and
`‖AStar‖ < 1`, the expected Hamming mismatch count of any measurable linear assignment estimator is
at most `∑ t ∈ Icc 2 T, T^t * ((1 - ‖AStar‖)^5 / (4 σ^2) + 1) ^ (-(((t - 1) * d : ℕ) : ℝ) / 2)`. -/
theorem expected_card_mismatchSet_le {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ} {AStar : Matrix (Fin d) (Fin d) ℝ}
    {πStar : Equiv.Perm (Fin T)} {σ : ℝ} {μ : Measure Ω} (hσ : 0 < σ) (hA : ‖AStar‖ < 1)
    (hdata : IsCVARData X XSharp AStar πStar σ μ) {πHat : Ω → Equiv.Perm (Fin T)}
    (hπ_meas : AEMeasurable πHat μ)
    (hπ_la : ∀ᵐ ω ∂μ, IsLAEstimator (X ω) (XSharp ω) (πHat ω)) :
    ∫ ω, ((mismatchSet (πHat ω) πStar).card : ℝ) ∂μ ≤
      ∑ t ∈ Finset.Icc 2 T,
        (T : ℝ) ^ t *
          ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
  classical
  let _ : IsProbabilityMeasure μ := hdata.isProbabilityMeasure
  let rhsMat : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ → ℝ := fun p ↦
    ∑ t ∈ Finset.Icc 2 T,
      (t : ℝ) * ((augmentingCyclesOf (similarityMat p.1 (p.2 * permMat πStar)) t).card : ℝ)
  have hrhs_meas : Measurable rhsMat := by
    refine Finset.measurable_sum _ fun t _ ↦ measurable_const.mul ?_
    refine measurable_from_top.comp ((measurable_card_augmentingCyclesOf t T).comp ?_)
    exact measurable_similarityMat.comp
      (measurable_fst.prodMk (continuous_snd.matrix_mul continuous_const).measurable)
  have hrhs_int_cvar : Integrable rhsMat (cvarMeasure AStar πStar σ) := by
    refine Integrable.of_bound hrhs_meas.aestronglyMeasurable
      (∑ t ∈ Finset.Icc 2 T, (T : ℝ) ^ t) ?_
    filter_upwards with p
    have hnn : 0 ≤ rhsMat p := Finset.sum_nonneg fun t _ ↦ by positivity
    rw [Real.norm_of_nonneg hnn]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    exact_mod_cast card_mul_augmentingCyclesOf_le
      (similarityMat p.1 (p.2 * permMat πStar)) ht2
  have hrhs_int_mu : Integrable (fun ω ↦ rhsMat (X ω, XSharp ω)) μ := by
    rw [← hdata.map_eq] at hrhs_int_cvar
    exact (integrable_map_measure hrhs_meas.aestronglyMeasurable hdata.aemeasurable).mp
      hrhs_int_cvar
  have hcard_int : Integrable (fun ω ↦ ((mismatchSet (πHat ω) πStar).card : ℝ)) μ :=
    integrable_card_mismatchSet hπ_meas πStar
  have hle_ae :
      (fun ω ↦ ((mismatchSet (πHat ω) πStar).card : ℝ)) ≤ᵐ[μ]
        (fun ω ↦ rhsMat (X ω, XSharp ω)) := by
    filter_upwards [hπ_la] with ω hω
    dsimp only [rhsMat]
    exact_mod_cast card_mismatchSet_le_sum_augmentingCycles (X ω) (XSharp ω) (πStar := πStar) hω
  have hstep1 :
      ∫ ω, ((mismatchSet (πHat ω) πStar).card : ℝ) ∂μ ≤
        ∫ ω, rhsMat (X ω, XSharp ω) ∂μ :=
    integral_mono_ae hcard_int hrhs_int_mu hle_ae
  have hstep2 :
      ∫ ω, rhsMat (X ω, XSharp ω) ∂μ =
        ∫ ω, rhsMat (cvarObsMap AStar πStar σ ω) ∂cvarNoiseMeasure d T :=
    hdata.integral_eq hrhs_meas.aestronglyMeasurable
  let W' : NoiseSpace d T → Matrix (Fin T) (Fin T) ℝ := fun ω ↦
    similarityMat (trajMatrix (varTrajectory AStar ω.1)) (trajMatrix (cvarPrimeTraj AStar σ ω))
  have hW'_meas : Measurable W' := measurable_similarityMat.comp
    ((measurable_trajMatrix.comp ((measurable_varTrajectory AStar).comp measurable_fst)).prodMk
      (measurable_trajMatrix.comp (continuous_cvarPrimeTraj AStar σ).measurable))
  have hW'_eq : ∀ ω : NoiseSpace d T,
      similarityMat (cvarObsMap AStar πStar σ ω).1
        ((cvarObsMap AStar πStar σ ω).2 * permMat πStar) = W' ω := fun ω ↦ by
    rw [cvarObsMap_apply, trajMatrix_cvarSharpTraj_mul_permMat]
  have hterm_int : ∀ t ∈ Finset.Icc 2 T,
      Integrable (fun ω : NoiseSpace d T ↦
        (t : ℝ) * ((augmentingCyclesOf (W' ω) t).card : ℝ)) (cvarNoiseMeasure d T) :=
    fun t ht ↦ by
      have hm : Measurable fun ω : NoiseSpace d T ↦
          (t : ℝ) * ((augmentingCyclesOf (W' ω) t).card : ℝ) :=
        measurable_const.mul (measurable_from_top.comp
          ((measurable_card_augmentingCyclesOf t T).comp hW'_meas))
      refine Integrable.of_bound hm.aestronglyMeasurable ((T : ℝ) ^ t) ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (by positivity)]
      exact_mod_cast card_mul_augmentingCyclesOf_le (W' ω) (Finset.mem_Icc.mp ht).1
  have hsum_noise :
      ∫ ω, rhsMat (cvarObsMap AStar πStar σ ω) ∂cvarNoiseMeasure d T =
        ∑ t ∈ Finset.Icc 2 T,
          (t : ℝ) * ∫ ω, ((augmentingCyclesOf (W' ω) t).card : ℝ) ∂cvarNoiseMeasure d T := by
    have hrhs_eq :
        (fun ω : NoiseSpace d T ↦ rhsMat (cvarObsMap AStar πStar σ ω)) =
          fun ω ↦ ∑ t ∈ Finset.Icc 2 T,
            (t : ℝ) * ((augmentingCyclesOf (W' ω) t).card : ℝ) := by
      funext ω; simp only [rhsMat, hW'_eq]
    rw [hrhs_eq, integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul]
  refine (hstep1.trans_eq (hstep2.trans hsum_noise)).trans ?_
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
  have hcard_eq : ∀ ω : NoiseSpace d T,
      ((augmentingCyclesOf (W' ω) t).card : ℝ) =
        ∑ c ∈ canonicalCycles t T,
          Set.indicator {ω' : NoiseSpace d T | IsAugmentingCycle (W' ω') c}
            (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [augmentingCyclesOf_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Set.indicator_apply,
      Set.mem_ofPred_eq]
  have hind_int : ∀ c ∈ canonicalCycles t T,
      Integrable (Set.indicator {ω' : NoiseSpace d T | IsAugmentingCycle (W' ω') c}
        (fun _ ↦ (1 : ℝ))) (cvarNoiseMeasure d T) := fun c _ ↦ by
    refine Integrable.indicator (integrable_const _) ?_
    exact (measurableSet_isAugmentingCycle c).preimage hW'_meas
  have hint_card :
      ∫ ω, ((augmentingCyclesOf (W' ω) t).card : ℝ) ∂cvarNoiseMeasure d T =
        ∑ c ∈ canonicalCycles t T,
          (cvarNoiseMeasure d T {ω | IsAugmentingCycle (W' ω) c}).toReal := by
    simp_rw [hcard_eq]
    rw [integral_finsetSum _ hind_int]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmeas_s : MeasurableSet {ω' : NoiseSpace d T | IsAugmentingCycle (W' ω') c} :=
      (measurableSet_isAugmentingCycle c).preimage hW'_meas
    rw [show (fun _ : NoiseSpace d T ↦ (1 : ℝ)) = 1 from rfl,
      integral_indicator_one hmeas_s, Measure.real_def]
  rw [hint_card]
  have hterm_le : ∀ c ∈ canonicalCycles t T,
      (cvarNoiseMeasure d T {ω | IsAugmentingCycle (W' ω) c}).toReal ≤
        ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) :=
    fun c hc_mem ↦ by
      have hc : IsCanonicalCycle (by omega) c :=
        (mem_canonicalCycles_iff_of_le ht2 c).mp hc_mem
      have hprob := measure_isAugmentingCycle_le AStar hσ hA (ht := ht2) hc
      have hdet := det_cycleMatrixL_bound (m := (c ⟨0, by omega⟩).1 + 1) ht2 hA hσ
        hc.injective (fun k ↦ Nat.succ_le_succ (hc.le_zero k))
      rw [← Nat.cast_mul] at hdet
      exact hprob.trans hdet
  have hsum_le :
      (∑ c ∈ canonicalCycles t T,
        (cvarNoiseMeasure d T {ω | IsAugmentingCycle (W' ω) c}).toReal) ≤
      ((canonicalCycles t T).card : ℝ) *
        ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
    calc ∑ c ∈ canonicalCycles t T,
          (cvarNoiseMeasure d T {ω | IsAugmentingCycle (W' ω) c}).toReal
        ≤ ∑ _c ∈ canonicalCycles t T,
            ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((canonicalCycles t T).card : ℝ) *
            ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrhs_nn :
      0 ≤ ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
    have h1A_nn : 0 ≤ 1 - ‖AStar‖ := (sub_pos.mpr hA).le
    exact Real.rpow_nonneg (by positivity) _
  calc (t : ℝ) * ∑ c ∈ canonicalCycles t T,
          (cvarNoiseMeasure d T {ω | IsAugmentingCycle (W' ω) c}).toReal
      ≤ (t : ℝ) * (((canonicalCycles t T).card : ℝ) *
          ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg t)
    _ = ((t * (canonicalCycles t T).card : ℕ) : ℝ) *
          ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
        push_cast; ring
    _ ≤ (T : ℝ) ^ t *
          ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ hrhs_nn
        exact_mod_cast card_mul_canonicalCycles_le ht2

private lemma aemeasurable_laEstimator {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ} {AStar : Matrix (Fin d) (Fin d) ℝ}
    {πStar : Equiv.Perm (Fin T)} {σ : ℝ} {μ : Measure Ω}
    (hdata : IsCVARData X XSharp AStar πStar σ μ) :
    AEMeasurable (fun ω ↦ laEstimator (X ω) (XSharp ω)) μ := by
  have hm : Measurable (fun p : Matrix (Fin d) (Fin T) ℝ × Matrix (Fin d) (Fin T) ℝ ↦
      laEstimator p.1 p.2) := measurable_laEstimator
  have ha : AEMeasurable (fun ω ↦ (X ω, XSharp ω)) μ := hdata.aemeasurable
  have hc := Measurable.comp_aemeasurable hm ha
  change AEMeasurable (fun ω ↦ laEstimator (X ω) (XSharp ω)) μ at hc
  exact hc

/-- Specialization of `expected_card_mismatchSet_le` to the canonical Borel-measurable linear
assignment estimator `laEstimator`. -/
theorem expected_card_mismatchSet_laEstimator_le {Ω : Type*} [MeasurableSpace Ω] {d T : ℕ}
    {X XSharp : Ω → Matrix (Fin d) (Fin T) ℝ} {AStar : Matrix (Fin d) (Fin d) ℝ}
    {πStar : Equiv.Perm (Fin T)} {σ : ℝ} {μ : Measure Ω} (hσ : 0 < σ) (hA : ‖AStar‖ < 1)
    (hdata : IsCVARData X XSharp AStar πStar σ μ) :
    ∫ ω, ((mismatchSet (laEstimator (X ω) (XSharp ω)) πStar).card : ℝ) ∂μ ≤
      ∑ t ∈ Finset.Icc 2 T,
        (T : ℝ) ^ t *
          ((1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1) ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) :=
  expected_card_mismatchSet_le hσ hA hdata
    (πHat := fun ω ↦ laEstimator (X ω) (XSharp ω))
    (aemeasurable_laEstimator hdata)
    (ae_of_all _ fun ω ↦ isLAEstimator_laEstimator (X ω) (XSharp ω))

end FirstMoment

/-! ### 2. Scaling parameter `s₀ = 2^{1/d}`, sum reductions, and Markov bounds -/

section ScalingAndMarkov

/-- Baseline scaling parameter `sZero d = 2 ^ (1 / d)` (`thm:main_upper_bound`). -/
def sZero (d : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / d)

/-- Definitional expansion of `sZero`. -/
lemma sZero_def (d : ℕ) : sZero d = (2 : ℝ) ^ ((1 : ℝ) / d) := by rfl

/-- `sZero d` is always strictly positive. -/
lemma sZero_pos (d : ℕ) : 0 < sZero d := by rw [sZero_def]; positivity

/-- When `0 < d`, `1 < sZero d`. -/
lemma one_lt_sZero {d : ℕ} (hd : 0 < d) : 1 < sZero d := by
  rw [sZero_def]
  exact Real.one_lt_rpow one_lt_two (one_div_pos.mpr (by exact_mod_cast hd))

/-- Power simplification `sZero d ^ x = (2 : ℝ) ^ (x / d)`. -/
@[simp, grind =]
lemma sZero_rpow (d : ℕ) (x : ℝ) : sZero d ^ x = (2 : ℝ) ^ (x / d) := by
  rw [sZero_def, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

private lemma sum_rpow_first_moment_le {d T : ℕ} (hT : 1 ≤ T) {B : ℝ} (hB : 0 < B)
    (hr : (T : ℝ) * B ^ (-(d : ℝ) / 2) ≤ 1 / 2) :
    (∑ t ∈ Finset.Icc 2 T,
      (T : ℝ) ^ t * B ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2)) ≤
      2 * ((T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2)) := by
  let r : ℝ := (T : ℝ) * B ^ (-(d : ℝ) / 2)
  have hr_nn : 0 ≤ r := mul_nonneg (Nat.cast_nonneg T) (Real.rpow_nonneg hB.le _)
  have hterm : ∀ t ∈ Finset.Icc 2 T,
      (T : ℝ) ^ t * B ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) =
        ((T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2)) * r ^ (t - 2) := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hT_pow : (T : ℝ) ^ t = (T : ℝ) ^ 2 * (T : ℝ) ^ (t - 2) := by
      rw [← pow_add, show 2 + (t - 2) = t by omega]
    have hB_pow :
        B ^ (-(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2) =
          B ^ (-(d : ℝ) / 2) * (B ^ (-(d : ℝ) / 2)) ^ (t - 2) := by
      have hexp :
          -(((t - 1 : ℕ) * d : ℕ) : ℝ) / 2 =
            -(d : ℝ) / 2 + ((t - 2 : ℕ) : ℝ) * (-(d : ℝ) / 2) := by
        rw [Nat.cast_mul, show ((t - 1 : ℕ) : ℝ) = 1 + ((t - 2 : ℕ) : ℝ) by
          exact_mod_cast (by omega : t - 1 = 1 + (t - 2))]
        ring
      rw [hexp, Real.rpow_add hB]
      congr 1
      rw [← Real.rpow_natCast (B ^ (-(d : ℝ) / 2)) (t - 2),
        ← Real.rpow_mul hB.le, mul_comm]
    rw [hT_pow, hB_pow, mul_pow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbij : ∑ t ∈ Finset.Icc 2 T, r ^ (t - 2) = ∑ j ∈ Finset.range (T - 1), r ^ j := by
    refine Finset.sum_bij (fun t _ ↦ t - 2)
      (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩)
      (fun _ _ ↦ rfl)
  rw [hbij]
  have hgeom : ∑ j ∈ Finset.range (T - 1), r ^ j ≤ 2 := by
    have hlt : r < 1 := lt_of_le_of_lt hr (by norm_num)
    rw [geom_sum_eq hlt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have h1r : 1 / 2 ≤ 1 - r := by linarith
    have hnum : 1 - r ^ (T - 1) ≤ 1 := sub_le_self 1 (pow_nonneg hr_nn _)
    exact (div_le_div₀ zero_le_one hnum (by positivity) h1r).trans_eq (by norm_num)
  exact (mul_le_mul_of_nonneg_left hgeom
    (mul_nonneg (sq_nonneg (T : ℝ)) (Real.rpow_nonneg hB.le (-(d : ℝ) / 2)))).trans_eq
    (mul_comm _ 2)

private lemma base_ge_of_noise_le {d T : ℕ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} {σ α gT : ℝ} (hσ : 0 < σ)
    (hden : 1 < sZero d ^ gT * (T : ℝ) ^ (α / d))
    (hnoise : σ ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ gT * (T : ℝ) ^ (α / d) - 1))) :
    sZero d ^ gT * (T : ℝ) ^ (α / d) ≤ (1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) + 1 := by
  have hsub_pos : 0 < sZero d ^ gT * (T : ℝ) ^ (α / d) - 1 := sub_pos.mpr hden
  have h4σ_pos : 0 < 4 * σ ^ 2 := by positivity
  have hmul : 4 * σ ^ 2 * (sZero d ^ gT * (T : ℝ) ^ (α / d) - 1) ≤ (1 - ‖AStar‖) ^ 5 := by
    have h1 := (le_div_iff₀ (show 0 < 4 * (sZero d ^ gT * (T : ℝ) ^ (α / d) - 1) by
      positivity)).mp hnoise
    linarith
  have hdiv : sZero d ^ gT * (T : ℝ) ^ (α / d) - 1 ≤ (1 - ‖AStar‖) ^ 5 / (4 * σ ^ 2) :=
    (le_div_iff₀' h4σ_pos).mpr hmul
  linarith

private lemma neg_half_d_pow_rpow_le {d T : ℕ} (hd : 0 < d) (hT : 1 ≤ T)
    {B α gT : ℝ} (hB_ge : sZero d ^ gT * (T : ℝ) ^ (α / d) ≤ B) :
    B ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ (-gT / 2) * (T : ℝ) ^ (-α / 2) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hlow_pos : 0 < sZero d ^ gT * (T : ℝ) ^ (α / d) :=
    mul_pos (Real.rpow_pos_of_pos (sZero_pos d) _) (Real.rpow_pos_of_pos hT_pos _)
  have hexp : -(d : ℝ) / 2 ≤ 0 := by linarith
  have hle := Real.rpow_le_rpow_of_nonpos hlow_pos hB_ge hexp
  refine hle.trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_pos_of_pos (sZero_pos d) _).le (Real.rpow_pos_of_pos hT_pos _).le,
    sZero_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_mul hT_pos.le]
  congr 1 <;> [congr 1; congr 1] <;> field_simp [hd_pos.ne']

private lemma markov_card_mismatch_zero {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)]
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (πStar : ∀ T, Equiv.Perm (Fin T))
    (htend : Tendsto
      (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T))
      atTop (nhds 0)) :
    Tendsto (fun T ↦ μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card = 0}) atTop (nhds 1) := by
  have hne0 :
      Tendsto (fun T ↦ (μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card ≠ 0}).toReal)
        atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun T ↦ ENNReal.toReal_nonneg) fun T ↦ ?_
    have hset :
        {ω | (mismatchSet (πHat T ω) (πStar T)).card ≠ 0} =
          {ω | (1 : ℝ) ≤ ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, Nat.one_le_cast]
      omega
    rw [hset]
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ _))
      (integrable_card_mismatchSet (hπ_meas T) (πStar T)) 1
    simpa [Measure.real_def] using hmk
  have hne0_enn :
      Tendsto (fun T ↦ μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card ≠ 0}) atTop (nhds 0) := by
    have h :
        Tendsto (fun T ↦ ENNReal.ofReal
            (μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card ≠ 0}).toReal)
          atTop (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hne0
    simpa using h.congr fun T ↦ ENNReal.ofReal_toReal (measure_ne_top (μ T) _)
  have hnull : ∀ T, NullMeasurableSet
      {ω | (mismatchSet (πHat T ω) (πStar T)).card = 0} (μ T) := fun T ↦ by
    let S : Set (Equiv.Perm (Fin T)) := {π | (mismatchSet π (πStar T)).card = 0}
    exact (hπ_meas T).nullMeasurableSet_preimage
      (MeasurableSpace.measurableSet_top : MeasurableSet S)
  have heq : (fun T ↦ μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card = 0}) =
      fun T ↦ 1 - μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card ≠ 0} := funext fun T ↦ by
    have hcompl := measure_compl₀ (hnull T).compl (measure_ne_top (μ T) _)
    rw [compl_compl, measure_univ] at hcompl
    exact hcompl
  rw [heq]
  have ht := ENNReal.Tendsto.sub tendsto_const_nhds hne0_enn (Or.inl ENNReal.one_ne_top)
  simpa using ht

private lemma markov_card_mismatch_le_of_isBigO {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {μ : ∀ T, Measure (Ω T)} [∀ T, IsProbabilityMeasure (μ T)]
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (πStar : ∀ T, Equiv.Perm (Fin T))
    (hO : (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
      fun _ ↦ (1 : ℝ))
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun T ↦ μ T {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T})
      atTop (nhds 1) := by
  obtain ⟨C, _, hC⟩ := isBigO_iff'.mp hO
  have hgt_toReal :
      Tendsto (fun T ↦ (μ T {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)}).toReal)
        atTop (nhds 0) := by
    have hCdiv : Tendsto (fun T ↦ C / f T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCdiv
      (Eventually.of_forall fun T ↦ ENNReal.toReal_nonneg) ?_
    filter_upwards [hC, hf.eventually_gt_atTop 0] with T hCT hfT
    have hsub :
        {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)} ⊆
          {ω | f T ≤ ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)} :=
      fun ω (hω : f T < _) ↦ hω.le
    have hm1 : (μ T {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)}).toReal ≤
        (μ T {ω | f T ≤ ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top (μ T) _) (measure_mono hsub)
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ (Nat.cast_nonneg _ : (0 : ℝ) ≤ _))
      (integrable_card_mismatchSet (hπ_meas T) (πStar T)) (f T)
    have hint_le : ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T) ≤ C := by
      rw [Real.norm_of_nonneg (integral_nonneg fun ω ↦ Nat.cast_nonneg _), norm_one,
        mul_one] at hCT
      exact hCT
    have hm2 :
        (μ T {ω | f T ≤ ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)}).toReal ≤ C / f T := by
      rw [le_div_iff₀ hfT, mul_comm]
      exact (by simpa [Measure.real_def] using hmk : f T * _ ≤ _).trans hint_le
    exact hm1.trans hm2
  have hgt_enn :
      Tendsto (fun T ↦ μ T {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)})
        atTop (nhds 0) := by
    have h :
        Tendsto (fun T ↦ ENNReal.ofReal
            (μ T {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)}).toReal)
          atTop (nhds (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgt_toReal
    simpa using h.congr fun T ↦ ENNReal.ofReal_toReal (measure_ne_top (μ T) _)
  have hnull : ∀ T, NullMeasurableSet
      {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T} (μ T) := fun T ↦ by
    let S : Set (Equiv.Perm (Fin T)) := {π | ((mismatchSet π (πStar T)).card : ℝ) ≤ f T}
    exact (hπ_meas T).nullMeasurableSet_preimage
      (MeasurableSpace.measurableSet_top : MeasurableSet S)
  have heq :
      (fun T ↦ μ T {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T}) =
      fun T ↦ 1 - μ T {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)} :=
    funext fun T ↦ by
      have hcompl := measure_compl₀ (hnull T).compl (measure_ne_top (μ T) _)
      rw [compl_compl, measure_univ] at hcompl
      have hsetc : {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T}ᶜ =
          {ω | f T < ((mismatchSet (πHat T ω) (πStar T)).card : ℝ)} := by
        ext ω; simp [not_le]
      rwa [hsetc] at hcompl
  rw [heq]
  have ht := ENNReal.Tendsto.sub tendsto_const_nhds hgt_enn (Or.inl ENNReal.one_ne_top)
  simpa using ht

end ScalingAndMarkov

/-! ### 3. Three recovery regimes (`lem:error_bound_genA_regime1–3` and `thm:main_upper_bound`) -/

section MainUpperBound

/-- **Regime (i): perfect recovery** (`lem:error_bound_genA_regime1`, `thm:main_upper_bound (i)`).
If `‖AStar‖ < 1` and `(σ T)^2 ≤ (1 - ‖AStar‖)^5 / (4 * (sZero d ^ g T * T^(4/d) - 1))`
eventually with `g T → ∞`, then `𝔼[|ε|] → 0` and `ℙ(|ε| = 0) → 1`. -/
theorem lem_error_bound_genA_regime1 {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {d : ℕ} (hd : 0 < d) {X XSharp : ∀ T, Ω T → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} (hA : ‖AStar‖ < 1)
    {πStar : ∀ T, Equiv.Perm (Fin T)} {g σ : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hσ_nn : ∀ᶠ T in atTop, 0 ≤ σ T)
    (hnoise : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1)))
    {μ : ∀ T, Measure (Ω T)} (hdata : ∀ T, IsCVARData (X T) (XSharp T) AStar (πStar T) (σ T) (μ T))
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (hπ_la : ∀ T, ∀ᵐ ω ∂(μ T), IsLAEstimator (X T ω) (XSharp T ω) (πHat T ω)) :
    Tendsto (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) atTop (nhds 0) ∧
      Tendsto (fun T ↦ μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card = 0}) atTop (nhds 1) := by
  let _ : ∀ T, IsProbabilityMeasure (μ T) := fun T ↦ (hdata T).isProbabilityMeasure
  have hexp_tend :
      Tendsto (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T))
        atTop (nhds 0) := by
    have h2pow : Tendsto (fun T ↦ (2 : ℝ) * (2 : ℝ) ^ (-g T / 2)) atTop (nhds 0) := by
      have hneg : Tendsto (fun T ↦ -g T / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hg).atBot_div_const (by norm_num)
      have hpow : Tendsto (fun T ↦ (2 : ℝ) ^ (-g T / 2)) atTop (nhds 0) :=
        (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp hneg
      simpa using hpow.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2pow
      (Eventually.of_forall fun T ↦ integral_nonneg fun ω ↦ Nat.cast_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2, hg.eventually_ge_atTop 2, hσ_nn, hnoise] with
      T hT2 hg2 hσT hnoiseT
    by_cases hσ0 : σ T = 0
    · have hdata0 : IsCVARData (X T) (XSharp T) AStar (πStar T) 0 (μ T) := hσ0 ▸ hdata T
      have hzero := (expected_card_mismatchSet_eq_zero_of_sigma_zero hd hdata0 (hπ_la T)).2.1
      rw [hzero]
      positivity
    · have hσ_pos : 0 < σ T := lt_of_le_of_ne hσT (Ne.symm hσ0)
      have hT1 : 1 ≤ T := by omega
      have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT1
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hs0_gt : 1 < sZero d ^ g T := by
        rw [sZero_rpow]
        exact Real.one_lt_rpow one_lt_two (div_pos (by linarith) hd_pos)
      have hT4_ge : 1 ≤ (T : ℝ) ^ ((4 : ℝ) / d) :=
        Real.one_le_rpow (by exact_mod_cast hT1) (by positivity)
      have hden : 1 < sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) :=
        lt_of_lt_of_le hs0_gt
          (le_mul_of_one_le_right (Real.rpow_pos_of_pos (sZero_pos d) _).le hT4_ge)
      let B : ℝ := (1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hB_ge : sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) ≤ B :=
        base_ge_of_noise_le hσ_pos hden hnoiseT
      have hB_pow := neg_half_d_pow_rpow_le hd hT1 hB_ge
      have hT_rpow : (T : ℝ) ^ (-(4 : ℝ) / 2) = (T : ℝ) ^ (-2 : ℤ) := by
        rw [show (-(4 : ℝ) / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      have hpow2_le : (2 : ℝ) ^ (-g T / 2) ≤ 1 / 2 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hr : (T : ℝ) * B ^ (-(d : ℝ) / 2) ≤ 1 / 2 := by
        calc (T : ℝ) * B ^ (-(d : ℝ) / 2)
            ≤ (T : ℝ) * ((2 : ℝ) ^ (-g T / 2) * (T : ℝ) ^ (-(4 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hB_pow hT_pos.le
          _ = (2 : ℝ) ^ (-g T / 2) * ((T : ℝ) * (T : ℝ) ^ (-2 : ℤ)) := by rw [hT_rpow]; ring
          _ ≤ (1 / 2) * 1 := by
              refine mul_le_mul hpow2_le ?_ (by positivity) (by positivity)
              rw [zpow_neg, zpow_two, mul_inv_le_iff₀ (by positivity)]
              have : (1 : ℝ) ≤ T := by exact_mod_cast hT1
              nlinarith
          _ = 1 / 2 := mul_one _
      have hfirst := expected_card_mismatchSet_le hσ_pos hA (hdata T) (hπ_meas T) (hπ_la T)
      have hsum := sum_rpow_first_moment_le hT1 hB_pos hr
      have hhead : (T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ (-g T / 2) := by
        calc (T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2)
            ≤ (T : ℝ) * (T : ℝ) * ((2 : ℝ) ^ (-g T / 2) * (T : ℝ) ^ (-(4 : ℝ) / 2)) := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hB_pow (by positivity)
          _ = (2 : ℝ) ^ (-g T / 2) * ((T : ℝ) ^ 2 * (T : ℝ) ^ (-2 : ℤ)) := by
              rw [hT_rpow]; ring
          _ = (2 : ℝ) ^ (-g T / 2) := by
              rw [zpow_neg, zpow_two, show (T : ℝ) * (T : ℝ) = (T : ℝ) ^ 2 by ring,
                mul_inv_cancel₀ (pow_ne_zero 2 hT_pos.ne'), mul_one]
      exact hfirst.trans (hsum.trans (mul_le_mul_of_nonneg_left hhead (by norm_num)))
  exact ⟨hexp_tend, markov_card_mismatch_zero hπ_meas πStar hexp_tend⟩

/-- **Regime (ii): constant-order recovery** (`lem:error_bound_genA_regime2`,
`thm:main_upper_bound (ii)`). If `‖AStar‖ < 1` and
`(σ T)^2 ≤ (1 - ‖AStar‖)^5 / (4 * (sZero d ^ g T * T^(4/d) - 1))` eventually with `g =O[atTop] 1`,
then `𝔼[|ε|] = O(1)` and `ℙ(|ε| ≤ f T) → 1` for every `f T → ∞`. -/
theorem lem_error_bound_genA_regime2 {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {d : ℕ} (hd : 0 < d) {X XSharp : ∀ T, Ω T → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} (hA : ‖AStar‖ < 1)
    {πStar : ∀ T, Equiv.Perm (Fin T)} {g σ : ℕ → ℝ} (hg : g =O[atTop] fun _ ↦ (1 : ℝ))
    (hσ_nn : ∀ᶠ T in atTop, 0 ≤ σ T)
    (hnoise : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1)))
    {μ : ∀ T, Measure (Ω T)} (hdata : ∀ T, IsCVARData (X T) (XSharp T) AStar (πStar T) (σ T) (μ T))
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (hπ_la : ∀ T, ∀ᵐ ω ∂(μ T), IsLAEstimator (X T ω) (XSharp T ω) (πHat T ω)) :
    ((fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
        fun _ ↦ (1 : ℝ)) ∧
      (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
        Tendsto (fun T ↦ μ T {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T})
          atTop (nhds 1)) := by
  let _ : ∀ T, IsProbabilityMeasure (μ T) := fun T ↦ (hdata T).isProbabilityMeasure
  have hO :
      (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
        fun _ ↦ (1 : ℝ) := by
    obtain ⟨C, _, hC⟩ := isBigO_iff'.mp hg
    let M : ℝ := 2 * (2 : ℝ) ^ (C / 2)
    refine isBigO_iff.mpr ⟨M, ?_⟩
    have hT_pow :
        Tendsto (fun T : ℕ ↦ (T : ℝ) ^ ((4 : ℝ) / d)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have hT_big : ∀ᶠ T : ℕ in atTop, 2 * (2 : ℝ) ^ (C / 2) ≤ (T : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * (2 : ℝ) ^ (C / 2))
    have hT4_big : ∀ᶠ T : ℕ in atTop, (2 : ℝ) ^ (C / d) < (T : ℝ) ^ ((4 : ℝ) / d) :=
      hT_pow.eventually_gt_atTop ((2 : ℝ) ^ (C / d))
    filter_upwards [eventually_ge_atTop 2, hC, hT_big, hT4_big, hσ_nn, hnoise] with
      T hT2 hCgT hT_ge hT4_gt hσT hnoiseT
    have hg_abs : |g T| ≤ C := by simpa using hCgT
    have hg_low : -C ≤ g T := (abs_le.mp hg_abs).1
    have hg_neg_up : -g T / 2 ≤ C / 2 := by linarith
    have hint_nn : 0 ≤ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T) :=
      integral_nonneg fun ω ↦ Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hint_nn, norm_one, mul_one]
    by_cases hσ0 : σ T = 0
    · have hdata0 : IsCVARData (X T) (XSharp T) AStar (πStar T) 0 (μ T) := hσ0 ▸ hdata T
      rw [(expected_card_mismatchSet_eq_zero_of_sigma_zero hd hdata0 (hπ_la T)).2.1]
      dsimp [M]; positivity
    · have hσ_pos : 0 < σ T := lt_of_le_of_ne hσT (Ne.symm hσ0)
      have hT1 : 1 ≤ T := by omega
      have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT1
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hden : 1 < sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) := by
        rw [sZero_rpow]
        have h1 : (2 : ℝ) ^ (-C / d) ≤ (2 : ℝ) ^ (g T / d) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (div_le_div_of_nonneg_right hg_low hd_pos.le)
        have hmul := mul_lt_mul_of_pos_left hT4_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
          (-C / d))
        have h2eq : (2 : ℝ) ^ (-C / d) * (2 : ℝ) ^ (C / d) = 1 := by
          rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
        rw [h2eq] at hmul
        exact hmul.trans_le (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT_pos.le _))
      let B : ℝ := (1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1
      have hB_pos : 0 < B := by dsimp [B]; positivity
      have hB_ge : sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) ≤ B :=
        base_ge_of_noise_le hσ_pos hden hnoiseT
      have hB_pow := neg_half_d_pow_rpow_le hd hT1 hB_ge
      have hT_rpow : (T : ℝ) ^ (-(4 : ℝ) / 2) = (T : ℝ) ^ (-2 : ℤ) := by
        rw [show (-(4 : ℝ) / 2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
      have hpow2_le : (2 : ℝ) ^ (-g T / 2) ≤ (2 : ℝ) ^ (C / 2) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hg_neg_up
      have hr : (T : ℝ) * B ^ (-(d : ℝ) / 2) ≤ 1 / 2 := by
        calc (T : ℝ) * B ^ (-(d : ℝ) / 2)
            ≤ (T : ℝ) * ((2 : ℝ) ^ (-g T / 2) * (T : ℝ) ^ (-(4 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hB_pow hT_pos.le
          _ = (2 : ℝ) ^ (-g T / 2) * (T : ℝ)⁻¹ := by
              rw [hT_rpow, zpow_neg, zpow_two]
              field_simp [hT_pos.ne']
          _ ≤ (2 : ℝ) ^ (C / 2) * (T : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right hpow2_le (inv_nonneg.mpr hT_pos.le)
          _ ≤ 1 / 2 := by
              rw [← div_eq_mul_inv, div_le_iff₀ hT_pos]
              linarith
      have hfirst := expected_card_mismatchSet_le hσ_pos hA (hdata T) (hπ_meas T) (hπ_la T)
      have hsum := sum_rpow_first_moment_le hT1 hB_pos hr
      have hhead : (T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ (C / 2) := by
        calc (T : ℝ) ^ 2 * B ^ (-(d : ℝ) / 2)
            ≤ (T : ℝ) ^ 2 * ((2 : ℝ) ^ (-g T / 2) * (T : ℝ) ^ (-(4 : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hB_pow (sq_nonneg _)
          _ = (2 : ℝ) ^ (-g T / 2) * ((T : ℝ) ^ 2 * (T : ℝ) ^ (-2 : ℤ)) := by
              rw [hT_rpow]; ring
          _ = (2 : ℝ) ^ (-g T / 2) := by
              rw [zpow_neg, zpow_two, show (T : ℝ) * (T : ℝ) = (T : ℝ) ^ 2 by ring,
                mul_inv_cancel₀ (pow_ne_zero 2 hT_pos.ne'), mul_one]
          _ ≤ (2 : ℝ) ^ (C / 2) := hpow2_le
      exact hfirst.trans (hsum.trans (mul_le_mul_of_nonneg_left hhead (by norm_num)))
  exact ⟨hO, fun f hf ↦ markov_card_mismatch_le_of_isBigO hπ_meas πStar hO hf⟩

/-- **Regime (iii): sublinear-order recovery** (`lem:error_bound_genA_regime3`,
`thm:main_upper_bound (iii)`). If `‖AStar‖ < 1`, `0 < σ T`, and
`(σ T)^2 ≤ (1 - ‖AStar‖)^5 / (4 * (sZero d ^ g T * T^(2/d) - 1))` eventually with `g T → ∞`,
then `𝔼[|ε|] = O(((1 - ‖AStar‖)^5 / (4 * (σ T)^2) + 1) ^ (-d/2) * T^2)`. -/
theorem lem_error_bound_genA_regime3 {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {d : ℕ} (hd : 0 < d) {X XSharp : ∀ T, Ω T → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} (hA : ‖AStar‖ < 1)
    {πStar : ∀ T, Equiv.Perm (Fin T)} {g σ : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hσ_pos : ∀ᶠ T in atTop, 0 < σ T)
    (hnoise : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) - 1)))
    {μ : ∀ T, Measure (Ω T)} (hdata : ∀ T, IsCVARData (X T) (XSharp T) AStar (πStar T) (σ T) (μ T))
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (hπ_la : ∀ T, ∀ᵐ ω ∂(μ T), IsLAEstimator (X T ω) (XSharp T ω) (πHat T ω)) :
    (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
      fun T ↦ ((1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1) ^ (-(d : ℝ) / 2) * (T : ℝ) ^ 2 := by
  let _ : ∀ T, IsProbabilityMeasure (μ T) := fun T ↦ (hdata T).isProbabilityMeasure
  refine isBigO_iff.mpr ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 2, hg.eventually_ge_atTop 2, hσ_pos, hnoise] with
    T hT2 hg2 hσT hnoiseT
  have hT1 : 1 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT1
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hs0_gt : 1 < sZero d ^ g T := by
    rw [sZero_rpow]
    exact Real.one_lt_rpow one_lt_two (div_pos (by linarith) hd_pos)
  have hT2_ge : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / d) :=
    Real.one_le_rpow (by exact_mod_cast hT1) (by positivity)
  have hden : 1 < sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) :=
    lt_of_lt_of_le hs0_gt
      (le_mul_of_one_le_right (Real.rpow_pos_of_pos (sZero_pos d) _).le hT2_ge)
  let B : ℝ := (1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hB_ge : sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) ≤ B :=
    base_ge_of_noise_le hσT hden hnoiseT
  have hB_pow := neg_half_d_pow_rpow_le hd hT1 hB_ge
  have hT_rpow : (T : ℝ) ^ (-(2 : ℝ) / 2) = (T : ℝ)⁻¹ := by
    rw [show (-(2 : ℝ) / 2 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg_one]
  have hpow2_le : (2 : ℝ) ^ (-g T / 2) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hr : (T : ℝ) * B ^ (-(d : ℝ) / 2) ≤ 1 / 2 := by
    calc (T : ℝ) * B ^ (-(d : ℝ) / 2)
        ≤ (T : ℝ) * ((2 : ℝ) ^ (-g T / 2) * (T : ℝ) ^ (-(2 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hB_pow hT_pos.le
      _ = (2 : ℝ) ^ (-g T / 2) * ((T : ℝ) * (T : ℝ)⁻¹) := by rw [hT_rpow]; ring
      _ = (2 : ℝ) ^ (-g T / 2) := by rw [mul_inv_cancel₀ hT_pos.ne', mul_one]
      _ ≤ 1 / 2 := hpow2_le
  have hfirst := expected_card_mismatchSet_le hσT hA (hdata T) (hπ_meas T) (hπ_la T)
  have hsum := sum_rpow_first_moment_le hT1 hB_pos hr
  have hint_nn : 0 ≤ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T) :=
    integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hrhs_nn : 0 ≤ B ^ (-(d : ℝ) / 2) * (T : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg hint_nn, Real.norm_of_nonneg hrhs_nn]
  exact hfirst.trans (hsum.trans_eq (by dsimp [B]; ring))

/-- **Main upper bound** (`thm:main_upper_bound`, `problem_setup.tex:252–287`):
uniform three-regime recovery guarantee for any measurable linear assignment estimator `πHat` under
`CVAR(1, d, T; AStar, πStar, σ)` with `0 < d` and `‖AStar‖ < 1`. -/
theorem main_upper_bound {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {d : ℕ} (hd : 0 < d) {X XSharp : ∀ T, Ω T → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} (hA : ‖AStar‖ < 1)
    {πStar : ∀ T, Equiv.Perm (Fin T)} {σ : ℕ → ℝ}
    {μ : ∀ T, Measure (Ω T)} (hdata : ∀ T, IsCVARData (X T) (XSharp T) AStar (πStar T) (σ T) (μ T))
    {πHat : ∀ T, Ω T → Equiv.Perm (Fin T)} (hπ_meas : ∀ T, AEMeasurable (πHat T) (μ T))
    (hπ_la : ∀ T, ∀ᵐ ω ∂(μ T), IsLAEstimator (X T ω) (XSharp T ω) (πHat T ω)) :
    (∀ g : ℕ → ℝ, Tendsto g atTop atTop → (∀ᶠ T in atTop, 0 ≤ σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1))) →
      Tendsto (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) atTop
        (nhds 0) ∧
      Tendsto (fun T ↦ μ T {ω | (mismatchSet (πHat T ω) (πStar T)).card = 0}) atTop (nhds 1)) ∧
    (∀ g : ℕ → ℝ, g =O[atTop] (fun _ ↦ (1 : ℝ)) → (∀ᶠ T in atTop, 0 ≤ σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1))) →
      ((fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
          fun _ ↦ (1 : ℝ)) ∧
        (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
          Tendsto (fun T ↦ μ T {ω | ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ≤ f T})
            atTop (nhds 1))) ∧
    (∀ g : ℕ → ℝ, Tendsto g atTop atTop → (∀ᶠ T in atTop, 0 < σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) - 1))) →
      (fun T ↦ ∫ ω, ((mismatchSet (πHat T ω) (πStar T)).card : ℝ) ∂(μ T)) =O[atTop]
        fun T ↦ ((1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1) ^ (-(d : ℝ) / 2) * (T : ℝ) ^ 2) :=
  ⟨fun _ hg hσ hn ↦ lem_error_bound_genA_regime1 hd hA hg hσ hn hdata hπ_meas hπ_la,
   fun _ hg hσ hn ↦ lem_error_bound_genA_regime2 hd hA hg hσ hn hdata hπ_meas hπ_la,
   fun _ hg hσ hn ↦ lem_error_bound_genA_regime3 hd hA hg hσ hn hdata hπ_meas hπ_la⟩

/-- **Main upper bound for the canonical linear assignment estimator `laEstimator`**
(`thm:main_upper_bound`, `problem_setup.tex:252–287`). -/
theorem laEstimator_main_upper_bound {Ω : ℕ → Type*} [∀ T, MeasurableSpace (Ω T)]
    {d : ℕ} (hd : 0 < d) {X XSharp : ∀ T, Ω T → Matrix (Fin d) (Fin T) ℝ}
    {AStar : Matrix (Fin d) (Fin d) ℝ} (hA : ‖AStar‖ < 1)
    {πStar : ∀ T, Equiv.Perm (Fin T)} {σ : ℕ → ℝ} {μ : ∀ T, Measure (Ω T)}
    (hdata : ∀ T, IsCVARData (X T) (XSharp T) AStar (πStar T) (σ T) (μ T)) :
    (∀ g : ℕ → ℝ, Tendsto g atTop atTop → (∀ᶠ T in atTop, 0 ≤ σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1))) →
      Tendsto (fun T ↦
          ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card : ℝ) ∂(μ T))
        atTop (nhds 0) ∧
      Tendsto (fun T ↦
          μ T {ω | (mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card = 0})
        atTop (nhds 1)) ∧
    (∀ g : ℕ → ℝ, g =O[atTop] (fun _ ↦ (1 : ℝ)) → (∀ᶠ T in atTop, 0 ≤ σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1))) →
      ((fun T ↦
          ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card : ℝ) ∂(μ T))
          =O[atTop] fun _ ↦ (1 : ℝ)) ∧
        (∀ f : ℕ → ℝ, Tendsto f atTop atTop →
          Tendsto (fun T ↦
              μ T {ω | ((mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card : ℝ) ≤ f T})
            atTop (nhds 1))) ∧
    (∀ g : ℕ → ℝ, Tendsto g atTop atTop → (∀ᶠ T in atTop, 0 < σ T) →
      (∀ᶠ T in atTop,
        (σ T) ^ 2 ≤ (1 - ‖AStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) - 1))) →
      (fun T ↦
          ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card : ℝ) ∂(μ T))
        =O[atTop]
        fun T ↦ ((1 - ‖AStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1) ^ (-(d : ℝ) / 2) * (T : ℝ) ^ 2) :=
  main_upper_bound hd hA hdata
    (πHat := fun T ω ↦ laEstimator (X T ω) (XSharp T ω))
    (fun T ↦ aemeasurable_laEstimator (hdata T))
    (fun T ↦ ae_of_all _ fun ω ↦ isLAEstimator_laEstimator (X T ω) (XSharp T ω))

end MainUpperBound

/-! ### 4. Joint intended-domain non-vacuity witness -/

section NonVacuity

/-- Concrete non-zero, non-scalar, non-symmetric `2 × 2` system matrix `[[1/4, 1/4], [0, 1/4]]`
serving as a non-degenerate intended-domain witness for `CVAR(1)` recovery. -/
def exampleAStar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (1 / 4 : ℝ) else if j = 1 then (1 / 4 : ℝ) else 0

lemma exampleAStar_apply (i j : Fin 2) :
    exampleAStar i j = if i = 0 then (1 / 4 : ℝ) else if j = 1 then (1 / 4 : ℝ) else 0 := by rfl

lemma exampleAStar_ne_zero : exampleAStar ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [exampleAStar_apply] at h00

lemma exampleAStar_not_scalar : ∀ c : ℝ, exampleAStar ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro c h
  have h01 := congrFun (congrFun h 0) 1
  simp [exampleAStar_apply] at h01

lemma l2_opNorm_exampleAStar_pos : 0 < ‖exampleAStar‖ := by
  have h := Matrix.norm_apply_le_l2_opNorm exampleAStar 0 0
  have h00 : ‖exampleAStar 0 0‖ = (1 / 4 : ℝ) := by simp [exampleAStar_apply]
  linarith

lemma l2_opNorm_exampleAStar_lt_one : ‖exampleAStar‖ < 1 := by
  have hle : ‖exampleAStar‖ ≤ 1 / 2 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2) exampleAStar) v‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
      conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
      conv_rhs => rw [mul_pow, PiLp.norm_sq_eq_of_L2]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
      have h00 : exampleAStar 0 0 = 1 / 4 := by rfl
      have h01 : exampleAStar 0 1 = 1 / 4 := by rfl
      have h10 : exampleAStar 1 0 = 0 := by rfl
      have h11 : exampleAStar 1 1 = 1 / 4 := by rfl
      rw [h00, h01, h10, h11]
      nlinarith [sq_nonneg (v 0 - v 1)]
    have hr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg v))] at hr
  linarith

/-- Joint intended-domain non-vacuity check: on `d = 2` with the non-zero, non-scalar,
non-symmetric VAR system matrix `exampleAStar` (`0 < ‖exampleAStar‖ < 1`), nontrivial planted
permutations, canonical noise space `(NoiseSpace 2 T, cvarNoiseMeasure 2 T)`, and strictly positive
noise schedule `σ T > 0`, all hypotheses of `laEstimator_main_upper_bound` across Regimes (i)–(iii)
are jointly satisfied and yield exact asymptotic recovery (`𝔼[|ε|] → 0`, `ℙ(|ε| = 0) → 1`)
together with the Regime (ii) and (iii) bounds. -/
theorem nonvacuity_main_upper_bound_witness :
    let d := 2
    let πStar : ∀ T, Equiv.Perm (Fin T) := fun T ↦
      if hT : 2 ≤ T then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
    let g : ℕ → ℝ := fun T ↦ (T : ℝ)
    let σ : ℕ → ℝ := fun T ↦
      Real.sqrt ((1 - ‖exampleAStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d))))
    let X : ∀ T, NoiseSpace d T → Matrix (Fin d) (Fin T) ℝ := fun T ω ↦
      (cvarObsMap exampleAStar (πStar T) (σ T) ω).1
    let XSharp : ∀ T, NoiseSpace d T → Matrix (Fin d) (Fin T) ℝ := fun T ω ↦
      (cvarObsMap exampleAStar (πStar T) (σ T) ω).2
    (0 < d ∧ exampleAStar ≠ 0 ∧ (∀ c : ℝ, exampleAStar ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      0 < ‖exampleAStar‖ ∧ ‖exampleAStar‖ < 1) ∧
    (∀ᶠ T in atTop, 0 < σ T) ∧
    Tendsto (fun T ↦ ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω))
      (πStar T)).card : ℝ) ∂(cvarNoiseMeasure d T)) atTop (nhds 0) ∧
    Tendsto (fun T ↦ cvarNoiseMeasure d T {ω |
      (mismatchSet (laEstimator (X T ω) (XSharp T ω)) (πStar T)).card = 0}) atTop (nhds 1) ∧
    ((fun T ↦ ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω))
      (πStar T)).card : ℝ) ∂(cvarNoiseMeasure d T)) =O[atTop] fun _ ↦ (1 : ℝ)) ∧
    ((fun T ↦ ∫ ω, ((mismatchSet (laEstimator (X T ω) (XSharp T ω))
      (πStar T)).card : ℝ) ∂(cvarNoiseMeasure d T)) =O[atTop]
      fun T ↦ ((1 - ‖exampleAStar‖) ^ 5 / (4 * (σ T) ^ 2) + 1) ^ (-(d : ℝ) / 2) *
        (T : ℝ) ^ 2) := by
  dsimp only
  let d := 2
  let πStar : ∀ T, Equiv.Perm (Fin T) := fun T ↦
    if hT : 2 ≤ T then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else 1
  let g : ℕ → ℝ := fun T ↦ (T : ℝ)
  let σ : ℕ → ℝ := fun T ↦
    Real.sqrt ((1 - ‖exampleAStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d))))
  let X : ∀ T, NoiseSpace d T → Matrix (Fin d) (Fin T) ℝ := fun T ω ↦
    (cvarObsMap exampleAStar (πStar T) (σ T) ω).1
  let XSharp : ∀ T, NoiseSpace d T → Matrix (Fin d) (Fin T) ℝ := fun T ω ↦
    (cvarObsMap exampleAStar (πStar T) (σ T) ω).2
  have hd : 0 < d := by norm_num
  have hA := l2_opNorm_exampleAStar_lt_one
  have h1A_pos : 0 < 1 - ‖exampleAStar‖ := sub_pos.mpr hA
  have hg : Tendsto g atTop atTop := tendsto_natCast_atTop_atTop
  have hσ_pos : ∀ᶠ T in atTop, 0 < σ T := by
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 1 ≤ T)
    have hnum : 0 < (1 - ‖exampleAStar‖) ^ 5 := pow_pos h1A_pos 5
    have hden : 0 < 4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d)) := by
      have hs := Real.rpow_pos_of_pos (sZero_pos d) (g T)
      have ht := Real.rpow_pos_of_pos hT_pos ((4 : ℝ) / d)
      positivity
    exact Real.sqrt_pos.mpr (div_pos hnum hden)
  have hσ_nn : ∀ᶠ T in atTop, 0 ≤ σ T := hσ_pos.mono fun _ h ↦ h.le
  have hnoise1 : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤
        (1 - ‖exampleAStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1)) := by
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have hs : 1 < sZero d ^ g T := by
      rw [sZero_rpow]
      exact Real.one_lt_rpow one_lt_two (by dsimp [g, d]; positivity)
    have ht : 1 ≤ (T : ℝ) ^ ((4 : ℝ) / d) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ T)) (by positivity)
    have hprod_gt : 1 < sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) :=
      lt_of_lt_of_le hs (le_mul_of_one_le_right (Real.rpow_pos_of_pos (sZero_pos d) _).le ht)
    have hden_pos : 0 < 4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) - 1) := by
      have := sub_pos.mpr hprod_gt
      positivity
    rw [show (σ T) ^ 2 = (1 - ‖exampleAStar‖) ^ 5 /
        (4 * (sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d))) from
      Real.sq_sqrt (div_nonneg (pow_nonneg h1A_pos.le 5) (by positivity))]
    exact div_le_div_of_nonneg_left (pow_nonneg h1A_pos.le 5) hden_pos (by linarith)
  have hnoise3 : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤
        (1 - ‖exampleAStar‖) ^ 5 / (4 * (sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) - 1)) := by
    filter_upwards [hnoise1, eventually_ge_atTop 2] with T h1 hT2
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hT24 : (T : ℝ) ^ ((2 : ℝ) / d) ≤ (T : ℝ) ^ ((4 : ℝ) / d) :=
      Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num [d])
    have hs : 1 < sZero d ^ g T := by
      rw [sZero_rpow]
      exact Real.one_lt_rpow one_lt_two (by dsimp [g, d]; positivity)
    have ht2 : 1 ≤ (T : ℝ) ^ ((2 : ℝ) / d) := Real.one_le_rpow hT1 (by positivity)
    have hprod2 : 1 < sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) :=
      lt_of_lt_of_le hs (le_mul_of_one_le_right (Real.rpow_pos_of_pos (sZero_pos d) _).le ht2)
    have hden2 : 0 < 4 * (sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) - 1) := by linarith
    refine h1.trans (div_le_div_of_nonneg_left (pow_nonneg h1A_pos.le 5) hden2 ?_)
    have hs_pos : 0 ≤ sZero d ^ g T := (Real.rpow_pos_of_pos (sZero_pos d) _).le
    have hmul : sZero d ^ g T * (T : ℝ) ^ ((2 : ℝ) / d) ≤ sZero d ^ g T * (T : ℝ) ^ ((4 : ℝ) / d) :=
      mul_le_mul_of_nonneg_left hT24 hs_pos
    linarith
  have hdata :
      ∀ T, IsCVARData (X T) (XSharp T) exampleAStar (πStar T) (σ T) (cvarNoiseMeasure d T) :=
    fun T ↦ isCVARData_canonical exampleAStar (πStar T) (σ T)
  have hmain := laEstimator_main_upper_bound hd hA hdata
  obtain ⟨h1, h2⟩ := hmain.1 g hg hσ_nn hnoise1
  have hg_one : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun _ ↦ (1 : ℝ)) := isBigO_refl _ _
  have hnoise2 : ∀ᶠ T in atTop,
      (σ T) ^ 2 ≤
        (1 - ‖exampleAStar‖) ^ 5 / (4 * (sZero d ^ (1 : ℝ) * (T : ℝ) ^ ((4 : ℝ) / d) - 1)) := by
    filter_upwards [hnoise1, eventually_ge_atTop 2] with T h1T hT2
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    have hs1 : (1 : ℝ) < sZero d ^ (1 : ℝ) := by simpa using one_lt_sZero hd
    have hsg : sZero d ^ (1 : ℝ) ≤ sZero d ^ g T :=
      Real.rpow_le_rpow_of_exponent_le (one_lt_sZero hd).le
        (by dsimp [g]; exact_mod_cast (by omega : 1 ≤ T))
    have ht : 1 ≤ (T : ℝ) ^ ((4 : ℝ) / d) := Real.one_le_rpow hT1 (by positivity)
    have hden : 0 < 4 * (sZero d ^ (1 : ℝ) * (T : ℝ) ^ ((4 : ℝ) / d) - 1) := by
      have : 1 < sZero d ^ (1 : ℝ) * (T : ℝ) ^ ((4 : ℝ) / d) :=
        lt_of_lt_of_le hs1 (le_mul_of_one_le_right (Real.rpow_pos_of_pos (sZero_pos d) _).le ht)
      linarith
    refine h1T.trans (div_le_div_of_nonneg_left (pow_nonneg h1A_pos.le 5) hden ?_)
    have hmul :=
      mul_le_mul_of_nonneg_right hsg (Real.rpow_nonneg (Nat.cast_nonneg T) ((4 : ℝ) / d))
    linarith
  have hreg2 := (hmain.2.1 (fun _ ↦ (1 : ℝ)) hg_one hσ_nn hnoise2).1
  have hreg3 := hmain.2.2 g hg hσ_pos hnoise3
  exact ⟨⟨hd, exampleAStar_ne_zero, exampleAStar_not_scalar, l2_opNorm_exampleAStar_pos, hA⟩,
    hσ_pos, h1, h2, hreg2, hreg3⟩

end NonVacuity

/-! ### 5. Source erratum counterexample for `lem:det_PtP` -/

section DetPtPCounterexample

/-- Counterexample for `\label{lem:det_PtP}` (`analysis.tex:827–840`)
on a genuine non-zero, norm-strictly-less-than-`1` system matrix `AStar` (`d = 1`) and a canonical
`3`-cycle `C_3 = (3, 1, 2)` (`i_1 = 3`, `i_2 = 1`, `i_3 = 2`, which violates decreasing order
`i_1 > i_2 > i_3`). The true determinant is `det(Pᵀ P) = 1`, whereas:
1. the formula with `i_k - i_{k+1} - 1` (either `ℕ`-truncated or signed `ℤ`-indexed) vanishes
   (`0 ≠ 1`) because `i_2 - i_3 - 1 = -2`;
2. omitting negative/empty factors leaves `(5 / 4) * (5 / 4) = 25 / 16 ≠ 1`; and
3. the literal printed formula with `i_k - i_{k-1} - 1` (`i_0 := 0`) likewise vanishes (`0 ≠ 1`), or
   yields `105 / 64 ≠ 1` if negative factors are omitted. -/
theorem det_PtP_formula_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    let c : Fin 3 → Fin 3 := ![2, 0, 1]
    let r : Fin 3 → ℕ := fun k ↦ (c k).1 + 1
    A ≠ 0 ∧ ‖A‖ < 1 ∧ IsCanonicalCycle (by omega : 0 < 3) c ∧
      (∀ k : Fin 3, 1 ≤ r k ∧ r k ≤ 3) ∧
      ((cycleP A 3 r)ᵀ * cycleP A 3 r).det = 1 ∧
      ((∏ k : Fin 2, (∑ l ∈ Finset.range (r k.castSucc - r k.succ), (A ^ l)ᵀ * A ^ l).det) *
          (∑ l ∈ Finset.range (r (Fin.last 2)), (A ^ l)ᵀ * A ^ l).det) ≠
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det ∧
      ((∏ k : Fin 2, (∑ l ∈ Finset.Icc (0 : ℤ) ((r k.castSucc : ℤ) - (r k.succ : ℤ) - 1),
            (A ^ Int.natAbs l)ᵀ * A ^ Int.natAbs l).det) *
          (∑ l ∈ Finset.range (r (Fin.last 2)), (A ^ l)ᵀ * A ^ l).det) ≠
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det ∧
      ((∑ l ∈ Finset.range (r 0 - r 1), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det) ≠
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det ∧
      ((∑ l ∈ Finset.range (r 0 - 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 1 - r 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det) ≠
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det ∧
      ((∑ l ∈ Finset.range (r 0 - 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det) ≠
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
  let c : Fin 3 → Fin 3 := ![2, 0, 1]
  let r : Fin 3 → ℕ := fun k ↦ (c k).1 + 1
  have hAne : A ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A] at h00
  have hAnorm : ‖A‖ < 1 := by
    have hle : ‖A‖ ≤ 1 / 2 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin 1) (n := Fin 1) A) v‖ ^ 2 ≤
          ((1 / 2 : ℝ) * ‖v‖) ^ 2 := by
        conv_lhs => rw [PiLp.norm_sq_eq_of_L2]
        conv_rhs => rw [mul_pow, PiLp.norm_sq_eq_of_L2]
        simp only [Fin.sum_univ_one, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          A, Matrix.of_apply, Real.norm_eq_abs, sq_abs]
        ring_nf; norm_num
      have hr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg v))] at hr
    linarith
  have hcan : IsCanonicalCycle (by omega : 0 < 3) c := by
    rw [isCanonicalCycle_iff]
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [c]
    · intro k hk
      fin_cases k <;> simp_all [c]
  have hr_bounds : ∀ k : Fin 3, 1 ≤ r k ∧ r k ≤ 3 := fun k ↦ by
    fin_cases k <;> simp [r, c]
  have hdet_one : ((cycleP A 3 r)ᵀ * cycleP A 3 r).det = 1 := by
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hs0 : σ 0 = 0 := by decide
    have hs1 : σ 1 = 2 := by decide
    have hs2 : σ 2 = 1 := by decide
    have hanti : StrictAnti (r ∘ σ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [r, c]
    let Q : Matrix (Fin 3 × Fin 1) (Fin 3 × Fin 1) ℝ :=
      (permMat σ)ᵀ ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
    have hQ_orth : Qᵀ * Q = 1 := by
      dsimp [Q]
      rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, permMat_mul_transpose_self, Matrix.one_mul,
        Matrix.one_kronecker_one]
    have hQ_det : Qᵀ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ_orth, Matrix.det_one]
    have hP := cycleP_comp_perm A 3 r σ
    have hGram : (cycleP A 3 (r ∘ σ))ᵀ * cycleP A 3 (r ∘ σ) =
        Qᵀ * ((cycleP A 3 r)ᵀ * cycleP A 3 r) * Q := by
      rw [hP, Matrix.transpose_mul]; dsimp only [Q]; simp only [Matrix.mul_assoc]
    have hdet_eq : ((cycleP A 3 (r ∘ σ))ᵀ * cycleP A 3 (r ∘ σ)).det =
        ((cycleP A 3 r)ᵀ * cycleP A 3 r).det := by
      rw [hGram, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hQ_det, one_mul]
    rw [← hdet_eq, det_transpose_cycleP_mul_cycleP A hanti (fun k ↦ (hr_bounds (σ k)).1)
      (fun k ↦ (hr_bounds (σ k)).2)]
    have hd0 : (r ∘ σ) (0 : Fin 2).castSucc - (r ∘ σ) (0 : Fin 2).succ = 1 := by
      change r (σ 0) - r (σ 1) = 1
      simp [r, c, hs0, hs1]
    have hd1 : (r ∘ σ) (1 : Fin 2).castSucc - (r ∘ σ) (1 : Fin 2).succ = 1 := by
      change r (σ 1) - r (σ 2) = 1
      simp [r, c, hs1, hs2]
    have hd2 : (r ∘ σ) (Fin.last 2) = 1 := by
      change r (σ 2) = 1
      simp [r, c, hs2]
    rw [Fin.prod_univ_two, hd0, hd1, hd2, Finset.range_one, Finset.sum_singleton, pow_zero,
      Matrix.transpose_one, Matrix.one_mul, Matrix.det_one]
    norm_num
  have hsum2 : (∑ l ∈ Finset.range 2, (A ^ l)ᵀ * A ^ l).det = 5 / 4 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one,
      Matrix.transpose_one, Matrix.one_mul, Matrix.det_fin_one]
    simp [A, Matrix.mul_apply, Function.swap]
    norm_num
  have hsum3 : (∑ l ∈ Finset.range 3, (A ^ l)ᵀ * A ^ l).det = 21 / 16 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      pow_zero, pow_one, pow_two, Matrix.transpose_one, Matrix.one_mul, Matrix.det_fin_one]
    simp [A, Matrix.mul_apply, Function.swap]
    norm_num
  have hzero_nat :
      (∏ k : Fin 2, (∑ l ∈ Finset.range (r k.castSucc - r k.succ), (A ^ l)ᵀ * A ^ l).det) *
          (∑ l ∈ Finset.range (r (Fin.last 2)), (A ^ l)ᵀ * A ^ l).det = 0 := by
    rw [Fin.prod_univ_two]
    have hr12 : r (1 : Fin 2).castSucc - r (1 : Fin 2).succ = 0 := by simp [r, c]
    rw [hr12, Finset.range_zero, Finset.sum_empty, Matrix.det_zero]
    ring
  have hzero_int :
      (∏ k : Fin 2, (∑ l ∈ Finset.Icc (0 : ℤ) ((r k.castSucc : ℤ) - (r k.succ : ℤ) - 1),
            (A ^ Int.natAbs l)ᵀ * A ^ Int.natAbs l).det) *
          (∑ l ∈ Finset.range (r (Fin.last 2)), (A ^ l)ᵀ * A ^ l).det = 0 := by
    rw [Fin.prod_univ_two]
    have hr1 : r (1 : Fin 2).castSucc = 1 := rfl
    have hr2 : r (1 : Fin 2).succ = 2 := rfl
    have hr12 : (r (1 : Fin 2).castSucc : ℤ) - (r (1 : Fin 2).succ : ℤ) - 1 = -2 := by
      rw [hr1, hr2]; norm_num
    rw [hr12, Finset.Icc_eq_empty (a := (0 : ℤ)) (b := (-2 : ℤ)) (by decide), Finset.sum_empty,
      Matrix.det_zero]
    ring
  have hprod_pos1 :
      (∑ l ∈ Finset.range (r 0 - r 1), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det = 25 / 16 := by
    have h01 : r 0 - r 1 = 2 := by simp [r, c]
    have h2 : r 2 = 2 := by simp [r, c]
    rw [h01, h2, hsum2]
    norm_num
  have hzero_prev :
      (∑ l ∈ Finset.range (r 0 - 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 1 - r 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det = 0 := by
    have h10 : r 1 - r 0 = 0 := by simp [r, c]
    rw [h10, Finset.range_zero, Finset.sum_empty, Matrix.det_zero]
    ring
  have hprod_prev :
      (∑ l ∈ Finset.range (r 0 - 0), (A ^ l)ᵀ * A ^ l).det *
          (∑ l ∈ Finset.range (r 2), (A ^ l)ᵀ * A ^ l).det = 105 / 64 := by
    have h0 : r 0 - 0 = 3 := by simp [r, c]
    have h2 : r 2 = 2 := by simp [r, c]
    rw [h0, h2, hsum3, hsum2]
    norm_num
  refine ⟨hAne, hAnorm, hcan, hr_bounds, hdet_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdet_one, hzero_nat]; norm_num
  · rw [hdet_one, hzero_int]; norm_num
  · rw [hdet_one, hprod_pos1]; norm_num
  · rw [hdet_one, hzero_prev]; norm_num
  · rw [hdet_one, hprod_prev]; norm_num

end DetPtPCounterexample

end Papers.arxiv_2511_18553
