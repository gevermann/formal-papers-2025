module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.CountableKestenStigum
public import PaperLib.Probability.BranchingProcess.CountableSubstitution
public import Papers.arxiv_2501_01091.InducedRandomTree
public import Papers.arxiv_2501_01091.Topological

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card

/-!
# Random Spread Models, `0`-Block and `k`-Block Limit Theorems

This module formalizes Section 3 of *Projected Spread Models* (`arXiv:2501.01091v1`) under
standard Lean axioms using `PaperLib.Probability.BranchingProcess.CountableKestenStigum` and
the canonical Ulam–Harris random tree realizations from `RandomTree.lean` and
`InducedRandomTree.lean`:

## Main declarations

* `Papers.arxiv_2501_01091.integral_eq_sum_integral_zero_mul_pow`,
  `condIntegral_single_eq_pow_countable`, `condIntegral_single_eq_pow`,
  `randomTreeMeasure_pure_treePop_zero_eq_single`, `integral_treePop_eq_pow`:
  matrix-power formula `m^{(n)}_{ij} = E(Z_{n,j} | Z_0 = 1_{b_i})`.
* `Papers.arxiv_2501_01091.randSpreadRatio`, `prop_rand_oneSpread`,
  `prop_rand_oneSpread_treePop`: Proposition 3.1 (`L log L`
  normalized growth limit `W` and empirical spread-rate convergence to `w_j` on survival).
* `Papers.arxiv_2501_01091.projectedPop`, `randProjectedWindowRatio`,
  `randProjectedWindowRatio_one`, `thm_random_oneSpread_zeroBlock`,
  `thm_random_oneSpread_zeroBlock_treePop`: Theorem 3.2 (random `1`-spread
  models under `0`-block codes and admissible shell-window averages `IsValidWindowSeq`).
* `Papers.arxiv_2501_01091.integrable_inducedTreePop_one_mul_log`,
  `offspringMeanMatrix_induced_apply`, `inducedProjectedWindowRatio`,
  `inducedProjectedWindowRatio_one`, `ae_surv_inducedTreePop_iff_treePop`,
  `ae_treePop_zero_eq_biUnion_inducedTreePop_zero`, `thm_random_oneSpread_kBlock`,
  `thm_random_oneSpread_kBlock_pure`: Lemma 3.5, closed-form induced mean matrix
  entries for all `k ≥ 1`, and Theorem 3.6 (`k`-block projected random models).
* `Papers.arxiv_2501_01091.ae_surv_of_pos_offspring`, `ae_surv_treePop_of_pos_children`:
  almost-sure non-extinction for processes whose supported offspring patterns never vanish.

## Source correspondence

* `arXiv:2501.01091v1`, Section 3:
  - Expectations `m^{(n)}_{ij}`: `condIntegral_single_eq_pow_countable`,
    `integral_treePop_eq_pow`.
  - Proposition 3.1: `prop_rand_oneSpread`.
  - Section 3.1, Theorem 3.2:
    `projectedPop`, `randProjectedWindowRatio`, `thm_random_oneSpread_zeroBlock`.
  - Section 3.2, Lemma 3.5 and Theorem 3.6:
    `integrable_inducedTreePop_one_mul_log` (complementing
    `condIntegral_inducedTreePop_one_mul_log_le` in `InducedRandomTree.lean`),
    `thm_random_oneSpread_kBlock`.

## Formalization notes

See `README.md#formalization-notes` and `Papers/arxiv_2501_01091/Errata.lean`:
* Primitivity of the offspring mean matrix (`M.IsPrimitive`, resp. `M^{[k+1]}.IsPrimitive`) is
  required in `prop_rand_oneSpread`, `thm_random_oneSpread_zeroBlock`, and
  `thm_random_oneSpread_kBlock` so that the normalized left Perron eigenvector is unique and
  periodic oscillation is excluded (`periodicRandom_counterexample`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_01091

/-! ### 1. Matrix-power formula for expected generation populations -/

section Expectations

private lemma piNat_singleton_measurable {ι : Type*} [Finite ι] (z : ι → ℕ) :
    MeasurableSet ({z} : Set (ι → ℕ)) := by
  rw [show ({z} : Set (ι → ℕ)) = Set.univ.pi fun i ↦ {z i} by ext x; simp [funext_iff]]
  exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (z i)

private lemma ae_of_cond_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {A : Set Ω} {P : Ω → Prop} (hP : ∀ᵐ ω ∂μ, P ω) :
    ∀ᵐ ω ∂(μ[|A]), P ω := by
  rw [ae_iff] at hP ⊢
  change ((μ A)⁻¹ • μ.restrict A) {a | ¬P a} = 0
  have h0 : μ.restrict A {a | ¬P a} = 0 :=
    le_antisymm ((Measure.restrict_le_self {a | ¬P a}).trans_eq hP) zero_le
  simp [h0]

/-- On any integrable-initial multitype substitution process with summable first moments, the
expected generation-`n` population vector satisfies
`E[α n · j] = ∑ i, E[α 0 · i] * (M ^ n) i j`. -/
theorem integral_eq_sum_integral_zero_mul_pow {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (h0 : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) μ) (n : ℕ) (j : ι) :
    ∫ ω, (α n ω j : ℝ) ∂μ =
      ∑ i, (∫ ω, (α 0 ω i : ℝ) ∂μ) * (countableOffspringMeanMatrix p offspring ^ n) i j := by
  have hint_coord (t : ℕ) (l : ι) : Integrable (fun ω ↦ (α t ω l : ℝ)) μ := by
    have hsum_int := integrable_sum_of_integrable_zero_countable hsumm hproc h0 t
    have hm : Measurable (fun ω ↦ (α t ω l : ℝ)) :=
      measurable_from_top.comp
        ((measurable_pi_apply l).comp ((hproc.adapted t).mono (ℱ.le t) le_rfl))
    refine hsum_int.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
  have hstep (t : ℕ) (l : ι) :
      ∫ ω, (α (t + 1) ω l : ℝ) ∂μ =
        ∑ k, (∫ ω, (α t ω k : ℝ) ∂μ) * countableOffspringMeanMatrix p offspring k l := by
    let g : Ω → ℝ :=
      fun ω ↦ ∑' y, (branchStepPMF p offspring (α t ω) y).toReal * (y l : ℝ)
    have hg_eq (ω : Ω) :
        g ω = ∑ k, (α t ω k : ℝ) * countableOffspringMeanMatrix p offspring k l := by
      dsimp only [g]
      rw [tsum_branchStepPMF_mul_coord_countable p offspring hsumm (α t ω) l]
      rfl
    have hg_int : Integrable g μ := by
      rw [show g = fun ω ↦ ∑ k, (α t ω k : ℝ) * countableOffspringMeanMatrix p offspring k l from
        funext hg_eq]
      exact integrable_finsetSum _ fun k _ ↦ (hint_coord t k).mul_const _
    have htower := setIntegral_comp_succ_eq_countable hproc
      (@MeasurableSet.univ _ (ℱ t)) (fun y : ι → ℕ ↦ (y l : ℝ)) (hint_coord (t + 1) l) hg_int
    simp only [Measure.restrict_univ] at htower
    change ∫ ω, (α (t + 1) ω l : ℝ) ∂μ = ∫ ω, g ω ∂μ at htower
    rw [htower, show g = fun ω ↦ ∑ k, (α t ω k : ℝ) *
        countableOffspringMeanMatrix p offspring k l from funext hg_eq,
      integral_finsetSum _ fun k _ ↦ (hint_coord t k).mul_const _]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  induction n generalizing j with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [hstep n j, pow_succ]
    simp_rw [ih, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Conditional expectation identity `E[α n · j | α 0 = Pi.single i₀ 1] = (M ^ n) i₀ j` for
general countable-offspring stochastic substitution processes. -/
theorem condIntegral_single_eq_pow_countable {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    {α : ℕ → Ω → (ι → ℕ)}
    (hsumm : ∀ i j, Summable fun k ↦ (p i k).toReal * (offspring i k j : ℝ))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (i₀ : ι)
    (h0_nz : μ {ω | α 0 ω = Pi.single i₀ 1} ≠ 0) (n : ℕ) (j : ι) :
    ∫ ω, (α n ω j : ℝ) ∂(μ[|{ω | α 0 ω = Pi.single i₀ 1}]) =
      (countableOffspringMeanMatrix p offspring ^ n) i₀ j := by
  let A : Set Ω := {ω | α 0 ω = Pi.single i₀ 1}
  have hA0 : MeasurableSet[ℱ 0] A := (hproc.adapted 0) (piNat_singleton_measurable _)
  have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure h0_nz
  have hproc_cond : IsStochasticSubstitutionProcess ℱ (μ[|A]) p offspring α :=
    isStochasticSubstitutionProcess_cond hproc hA0
  have hae : ∀ᵐ ω ∂(μ[|A]), α 0 ω = Pi.single i₀ 1 :=
    ae_cond_mem (ℱ.le 0 A hA0)
  have h0_sum_ae : (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) =ᵐ[μ[|A]] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hae] with ω hω
    simp [hω, Pi.single_apply]
  have h0_int : Integrable (fun ω ↦ ∑ i, (α 0 ω i : ℝ)) (μ[|A]) :=
    (integrable_const (1 : ℝ)).congr h0_sum_ae.symm
  rw [integral_eq_sum_integral_zero_mul_pow hsumm hproc_cond h0_int n j]
  have hzero_int (i : ι) : ∫ ω, (α 0 ω i : ℝ) ∂(μ[|A]) = if i = i₀ then 1 else 0 := by
    have hi_ae : (fun ω ↦ (α 0 ω i : ℝ)) =ᵐ[μ[|A]] fun _ ↦ if i = i₀ then (1 : ℝ) else 0 := by
      filter_upwards [hae] with ω hω
      simp [hω, Pi.single_apply]
    rw [integral_congr_ae hi_ae, integral_const, probReal_univ, one_smul]
  simp_rw [hzero_int]
  simp

/-- Finite-choice-space specialization of `condIntegral_single_eq_pow_countable` using
`offspringMeanMatrix`. -/
theorem condIntegral_single_eq_pow {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ∀ i, PMF (κ i)}
    {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α) (i₀ : ι)
    (h0_nz : μ {ω | α 0 ω = Pi.single i₀ 1} ≠ 0) (n : ℕ) (j : ι) :
    ∫ ω, (α n ω j : ℝ) ∂(μ[|{ω | α 0 ω = Pi.single i₀ 1}]) =
      (offspringMeanMatrix p offspring ^ n) i₀ j := by
  rw [← countableOffspringMeanMatrix_eq_offspringMeanMatrix p offspring]
  exact condIntegral_single_eq_pow_countable
    (fun _ _ ↦ (hasSum_fintype _).summable) hproc i₀ h0_nz n j

/-- Under `randomTreeMeasure (PMF.pure b₀) p`, the root population event
`{ω | treePop d 0 ω = Pi.single b₀ 1}` has probability `1`. -/
theorem randomTreeMeasure_pure_treePop_zero_eq_single {d : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ : B) :
    randomTreeMeasure (PMF.pure b₀) p {ω | treePop d 0 ω = Pi.single b₀ 1} = 1 := by
  have heq : {ω : RandomTreeSample d B | treePop d 0 ω = Pi.single b₀ 1} =
      (fun ω : RandomTreeSample d B ↦ ω none) ⁻¹' ({⟨b₀⟩} : Set (RootSymbol B)) := by
    ext ω
    simp only [mem_ofPred_eq, treePop_zero_eq_single_iff, rootLabel_def, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨RootSymbol.ext, congrArg RootSymbol.val⟩
  rw [heq, ← Measure.map_apply (measurable_pi_apply none) (measurableSet_singleton _),
    randomTreeMeasure_def, Measure.infinitePi_map_eval, treeCoordMeasure_none, PMF.pure_map,
    PMF.toMeasure_pure, Measure.dirac_apply_of_mem (Set.mem_singleton _)]

/-- Conditioning `randomTreeMeasure (PMF.pure b₀) p` on `{ω | treePop d 0 ω = Pi.single b₀ 1}`
leaves the measure unchanged. -/
theorem cond_randomTreeMeasure_pure_treePop_zero {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ : B) :
    (randomTreeMeasure (PMF.pure b₀) p)[|{ω | treePop d 0 ω = Pi.single b₀ 1}] =
      randomTreeMeasure (PMF.pure b₀) p := by
  let μ := randomTreeMeasure (PMF.pure b₀) p
  let A : Set (RandomTreeSample d B) := {ω | treePop d 0 ω = Pi.single b₀ 1}
  have h1 : μ A = 1 := randomTreeMeasure_pure_treePop_zero_eq_single p b₀
  have hA_ae : ∀ᵐ ω ∂μ, ω ∈ A := by
    rw [ae_iff, show {a : RandomTreeSample d B | a ∉ A} = Aᶜ from rfl, prob_compl_eq_zero_iff]
    · simp [h1]
    · exact (randomTreeFiltration d B).le 0 _
        ((isStochasticSubstitutionProcess_treePop d (PMF.pure b₀) p).adapted 0
          (piNat_singleton_measurable _))
  change (μ A)⁻¹ • μ.restrict A = μ
  rw [h1, inv_one, one_smul, Measure.restrict_eq_self_of_ae_mem hA_ae]

/-- Expectation matrix-power identity `E[Z_{n,j} | Z_0 = 1_{b₀}] = (M ^ n)_{b₀, j}` for the
canonical random `d`-tree `1`-spread process `treePop d`. -/
theorem integral_treePop_eq_pow {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ j : B) (n : ℕ) :
    ∫ ω, (treePop d n ω j : ℝ) ∂(randomTreeMeasure (PMF.pure b₀) p) =
      (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1) ^ n) b₀ j := by
  have hcond := cond_randomTreeMeasure_pure_treePop_zero p b₀
  have hnz : randomTreeMeasure (PMF.pure b₀) p {ω | treePop d 0 ω = Pi.single b₀ 1} ≠ 0 := by
    rw [randomTreeMeasure_pure_treePop_zero_eq_single]; exact one_ne_zero
  have hid := condIntegral_single_eq_pow
    (isStochasticSubstitutionProcess_treePop d (PMF.pure b₀) p) b₀ hnz n j
  rwa [hcond] at hid

end Expectations

/-! ### 2. Spread rate for random `1`-spread models (`prop_randpm 1-spread model`) -/

section PropRandOneSpread

/-- Empirical generation-`n` spread proportion `(α n ω j : ℝ) / ∑ l, (α n ω l : ℝ)` of type `j`
in a random `1`-spread model `α`. -/
@[expose] def randSpreadRatio {Ω B : Type*} [Fintype B] (α : ℕ → Ω → (B → ℕ)) (j : B) (ω : Ω)
    (n : ℕ) : ℝ :=
  (α n ω j : ℝ) / ∑ l : B, (α n ω l : ℝ)

theorem randSpreadRatio_def {Ω B : Type*} [Fintype B] (α : ℕ → Ω → (B → ℕ)) (j : B)
    (ω : Ω) (n : ℕ) :
    randSpreadRatio α j ω n = (α n ω j : ℝ) / ∑ l : B, (α n ω l : ℝ) := rfl

@[simp] theorem randSpreadRatio_apply {Ω B : Type*} [Fintype B] (α : ℕ → Ω → (B → ℕ))
    (j : B) (ω : Ω) (n : ℕ) :
    randSpreadRatio α j ω n = (α n ω j : ℝ) / ∑ l : B, (α n ω l : ℝ) := rfl

/-- **Proposition 3.1** (Section 3, with primitivity
included per `README.md#formalization-notes`): under `L log L` summability, primitivity of `M`,
supercriticality
`1 < M.perronRoot`, and positive normalized left Perron eigenvector `w`:
1. There exists a measurable nonnegative random variable `W` with `(α n ω j : ℝ) / M.perronRoot ^ n`
   converging almost surely to `w j * W ω` for every `j`, and `0 < W ω` almost surely on survival.
2. Almost surely on the survival event (both under `μ` and conditioned on `{ω | α 0 ω = Pi.single
   i₀ 1}` whenever it has nonzero probability), the empirical spread ratios `randSpreadRatio α j ω`
   converge to `w j` and total population diverges to `+∞`. -/
theorem prop_rand_oneSpread {Ω B : Type*} [Fintype B] [DecidableEq B]
    {m0 : MeasurableSpace Ω} {κ : B → Type*} [∀ i, Countable (κ i)]
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (B → ℕ)} {α : ℕ → Ω → (B → ℕ)}
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (countableOffspringMeanMatrix p offspring))
    {w : B → ℝ} (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwM : w ᵥ* countableOffspringMeanMatrix p offspring =
      Matrix.perronRoot (countableOffspringMeanMatrix p offspring) • w) :
    (∃ W : Ω → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n ↦ (α n ω j : ℝ) /
        Matrix.perronRoot (countableOffspringMeanMatrix p offspring) ^ n) atTop
        (𝓝 (w j * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) →
      Tendsto (fun n ↦ ∑ j, (α n ω j : ℝ)) atTop atTop ∧
      ∀ j, Tendsto (fun n ↦ randSpreadRatio α j ω n) atTop (𝓝 (w j))) ∧
    (∀ i₀ : B, μ {ω | α 0 ω = Pi.single i₀ 1} ≠ 0 →
      ∀ᵐ ω ∂(μ[|{ω | α 0 ω = Pi.single i₀ 1}]), (∀ t, ∃ j, 0 < α t ω j) →
        Tendsto (fun n ↦ ∑ j, (α n ω j : ℝ)) atTop atTop ∧
        ∀ j, Tendsto (fun n ↦ randSpreadRatio α j ω n) atTop (𝓝 (w j))) := by
  have hks := ae_tendsto_sum_atTop_and_ratio_of_llogL hllog hproc hprim hρ hw hw_sum hwM
  have hmain : ∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < α t ω j) →
      Tendsto (fun n ↦ ∑ j, (α n ω j : ℝ)) atTop atTop ∧
      ∀ j, Tendsto (fun n ↦ randSpreadRatio α j ω n) atTop (𝓝 (w j)) := hks.2
  exact ⟨hks.1, hmain, fun _ _ ↦ ae_of_cond_ae hmain⟩

/-- Specialization of `prop_rand_oneSpread` to the canonical random `d`-tree `1`-spread model
`treePop d` initiated at `b₀ : B`. -/
theorem prop_rand_oneSpread_treePop {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ : B)
    (hprim : (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)))
    {w : B → ℝ} (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwM : w ᵥ* offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1) =
      Matrix.perronRoot (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)) • w) :
    let μ := randomTreeMeasure (PMF.pure b₀) p
    let M := offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)
    (∃ W : RandomTreeSample d B → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n ↦ (treePop d n ω j : ℝ) / M.perronRoot ^ n) atTop
        (𝓝 (w j * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < treePop d t ω j) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ j, 0 < treePop d t ω j) →
      Tendsto (fun n ↦ ∑ j, (treePop d n ω j : ℝ)) atTop atTop ∧
      ∀ j, Tendsto (fun n ↦ randSpreadRatio (treePop d) j ω n) atTop (𝓝 (w j))) := by
  have heq := countableOffspringMeanMatrix_eq_offspringMeanMatrix
    p (fun _ q ↦ onePatternOffspring q.1)
  have hllog : ∀ i j, Summable fun k : RootedOnePattern d B i ↦
      (p i k).toReal * ((onePatternOffspring k.1 j : ℝ) *
        Real.log (onePatternOffspring k.1 j : ℝ)) := fun _ _ ↦ (hasSum_fintype _).summable
  have hres := prop_rand_oneSpread hllog (isStochasticSubstitutionProcess_treePop d (PMF.pure b₀) p)
    (heq.symm ▸ hprim) (heq.symm ▸ hρ) hw hw_sum (heq.symm ▸ hwM)
  rw [heq] at hres
  exact ⟨hres.1, hres.2.1⟩

end PropRandOneSpread

/-! ### 3. Random `1`-spread models under `0`-block codes (`thm_random 1s0b`) -/

section ZeroBlockRandom

/-- `0`-block projected generation population vector `Z^\Phi_{n, a} = ∑_{Φ i = a} Z_{n, i}`. -/
@[expose] def projectedPop {B A : Type*} [Fintype B] [DecidableEq A] (Φ : B → A) (z : B → ℕ)
    (a : A) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : B ↦ Φ i = a), z i

theorem projectedPop_def {B A : Type*} [Fintype B] [DecidableEq A] (Φ : B → A) (z : B → ℕ) :
    projectedPop Φ z = fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : B ↦ Φ i = a), z i := rfl

@[simp, grind =] theorem projectedPop_apply {B A : Type*} [Fintype B] [DecidableEq A]
    (Φ : B → A) (z : B → ℕ) (a : A) :
    projectedPop Φ z a = ∑ i ∈ Finset.univ.filter (fun i : B ↦ Φ i = a), z i := rfl

/-- Total projected population `∑ a, projectedPop Φ z a` equals total hidden population `∑ i, z i`.
-/
theorem sum_projectedPop_eq {B A : Type*} [Fintype B] [Fintype A] [DecidableEq A]
    (Φ : B → A) (z : B → ℕ) :
    ∑ a : A, projectedPop Φ z a = ∑ i : B, z i := by
  simp only [projectedPop_apply]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Shell-window projected empirical spread ratio
`(∑_{r ∈ [s_n, s_{n+1})} Z^\Phi_{r, a}) / (∑_{r ∈ [s_n, s_{n+1})} ∑_{a'} Z^\Phi_{r, a'})`. -/
@[expose] def randProjectedWindowRatio {Ω B A : Type*} [Fintype B] [Fintype A] [DecidableEq A]
    (Φ : B → A) (α : ℕ → Ω → (B → ℕ)) (kseq : ℕ → ℕ) (a : A) (ω : Ω) (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
      (projectedPop Φ (α r ω) a : ℝ)) /
    (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
      ∑ a' : A, (projectedPop Φ (α r ω) a' : ℝ))

theorem randProjectedWindowRatio_def {Ω B A : Type*} [Fintype B] [Fintype A] [DecidableEq A]
    (Φ : B → A) (α : ℕ → Ω → (B → ℕ)) (kseq : ℕ → ℕ) (a : A) (ω : Ω) (n : ℕ) :
    randProjectedWindowRatio Φ α kseq a ω n =
      (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
          (projectedPop Φ (α r ω) a : ℝ)) /
        (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
          ∑ a' : A, (projectedPop Φ (α r ω) a' : ℝ)) := rfl

/-- When `kseq = fun _ ↦ 1`, `randProjectedWindowRatio` reduces to the single-generation empirical
proportion `Z^\Phi_{n, a} / ∑ a', Z^\Phi_{n, a'}`. -/
@[simp] theorem randProjectedWindowRatio_one {Ω B A : Type*} [Fintype B] [Fintype A]
    [DecidableEq A] (Φ : B → A) (α : ℕ → Ω → (B → ℕ)) (a : A) (ω : Ω) (n : ℕ) :
    randProjectedWindowRatio Φ α (fun _ ↦ 1) a ω n =
      (projectedPop Φ (α n ω) a : ℝ) / ∑ a' : A, (projectedPop Φ (α n ω) a' : ℝ) := by
  have hIco : Finset.Ico (partialSum (fun _ ↦ 1) n) (partialSum (fun _ ↦ 1) (n + 1)) = {n} := by
    rw [partialSum_one, partialSum_one, Nat.Ico_succ_singleton]
  rw [randProjectedWindowRatio_def, hIco, Finset.sum_singleton, Finset.sum_singleton]

private lemma tendsto_sum_finset_prob {α : Type*} (s : Finset α) {f : α → ℕ → ℝ} {g : α → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ∑ x ∈ s, f x n) atTop (𝓝 (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    simp_rw [Finset.sum_insert hxs]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- **Theorem 3.2** (Section 3.1, with primitivity included per
`README.md#formalization-notes`): under `L log L` summability, primitivity of `M`,
`1 < M.perronRoot`, positive
normalized left eigenvector `w`, `0`-block code `Φ : B → A`, and admissible window sequence
`IsValidWindowSeq kseq`, with `u a = ∑_{Φ i = a} w i`:
1. `(projectedPop Φ (α n ω) a : ℝ) / M.perronRoot ^ n → u a * W ω` almost surely, with `0 < W ω`
   almost surely on survival.
2. Almost surely on the survival event (both under `μ` and conditioned on `{ω | α 0 ω = Pi.single
   i₀ 1}` whenever it has nonzero probability), `randProjectedWindowRatio Φ α kseq a ω` converges to
   `u a`. -/
theorem thm_random_oneSpread_zeroBlock {Ω B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] {m0 : MeasurableSpace Ω} {κ : B → Type*}
    [∀ i, Countable (κ i)] {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (B → ℕ)} {α : ℕ → Ω → (B → ℕ)}
    (hllog : ∀ i j,
      Summable fun k ↦ (p i k).toReal * ((offspring i k j : ℝ) * Real.log (offspring i k j : ℝ)))
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hprim : (countableOffspringMeanMatrix p offspring).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (countableOffspringMeanMatrix p offspring))
    {w : B → ℝ} (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwM : w ᵥ* countableOffspringMeanMatrix p offspring =
      Matrix.perronRoot (countableOffspringMeanMatrix p offspring) • w)
    (Φ : B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let u : A → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : B ↦ Φ i = a), w i
    let ρ : ℝ := Matrix.perronRoot (countableOffspringMeanMatrix p offspring)
    (∃ W : Ω → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : A, Tendsto (fun n ↦ (projectedPop Φ (α n ω) a : ℝ) / ρ ^ n) atTop
        (𝓝 (u a * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < α t ω l) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < α t ω l) →
      ∀ a : A, Tendsto (fun n ↦ randProjectedWindowRatio Φ α kseq a ω n) atTop (𝓝 (u a))) ∧
    (∀ i₀ : B, μ {ω | α 0 ω = Pi.single i₀ 1} ≠ 0 →
      ∀ᵐ ω ∂(μ[|{ω | α 0 ω = Pi.single i₀ 1}]), (∀ t, ∃ l, 0 < α t ω l) →
        ∀ a : A, Tendsto (fun n ↦ randProjectedWindowRatio Φ α kseq a ω n) atTop (𝓝 (u a))) := by
  intro u ρ
  obtain ⟨⟨W, hWm, hWnn, hWlim, hWpos⟩, hratio, _⟩ :=
    prop_rand_oneSpread hllog hproc hprim hρ hw hw_sum hwM
  have hproj_pow : ∀ᵐ ω ∂μ, ∀ a : A,
      Tendsto (fun n ↦ (projectedPop Φ (α n ω) a : ℝ) / ρ ^ n) atTop (𝓝 (u a * W ω)) := by
    filter_upwards [hWlim] with ω hω a
    have hsum := tendsto_sum_finset_prob (Finset.univ.filter (fun i : B ↦ Φ i = a))
      fun i _ ↦ hω i
    rw [← Finset.sum_mul] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [ρ]
    simp only [projectedPop_apply, Nat.cast_sum, Finset.sum_div]
  have hproj_win : ∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < α t ω l) →
      ∀ a : A, Tendsto (fun n ↦ randProjectedWindowRatio Φ α kseq a ω n) atTop (𝓝 (u a)) := by
    filter_upwards [hratio] with ω hω hsurv a
    have hden_pos : ∀ r : ℕ, 0 < ∑ a' : A, (projectedPop Φ (α r ω) a' : ℝ) := fun r ↦ by
      rw [← Nat.cast_sum, sum_projectedPop_eq]
      obtain ⟨l, hl⟩ := hsurv r
      exact_mod_cast Nat.lt_of_lt_of_le hl
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l))
    have hgen : Tendsto (fun r ↦ (projectedPop Φ (α r ω) a : ℝ) /
        ∑ a' : A, (projectedPop Φ (α r ω) a' : ℝ)) atTop (𝓝 (u a)) := by
      have hsum := tendsto_sum_finset_prob (Finset.univ.filter (fun i : B ↦ Φ i = a))
        fun i _ ↦ (hω hsurv).2 i
      refine hsum.congr fun r ↦ ?_
      simp only [randSpreadRatio_apply, ← Finset.sum_div, ← Nat.cast_sum]
      rw [sum_projectedPop_eq, projectedPop_apply]
    exact tendsto_windowSum_div_windowSum hden_pos hgen hk
  exact ⟨⟨W, hWm, hWnn, hproj_pow, hWpos⟩, hproj_win, fun _ _ ↦ ae_of_cond_ae hproj_win⟩

/-- Specialization of `thm_random_oneSpread_zeroBlock` to `treePop d` under
`randomTreeMeasure (PMF.pure b₀) p`. -/
theorem thm_random_oneSpread_zeroBlock_treePop {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ : B)
    (hprim : (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)))
    {w : B → ℝ} (hw : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hwM : w ᵥ* offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1) =
      Matrix.perronRoot (offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)) • w)
    (Φ : B → A) {kseq : ℕ → ℕ} (hk : IsValidWindowSeq kseq) :
    let μ := randomTreeMeasure (PMF.pure b₀) p
    let M := offspringMeanMatrix p (fun _ q ↦ onePatternOffspring q.1)
    let u : A → ℝ := fun a ↦ ∑ i ∈ Finset.univ.filter (fun i : B ↦ Φ i = a), w i
    (∃ W : RandomTreeSample d B → ℝ, Measurable W ∧ (∀ ω, 0 ≤ W ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : A, Tendsto (fun n ↦ (projectedPop Φ (treePop d n ω) a : ℝ) / M.perronRoot ^ n)
        atTop (𝓝 (u a * W ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < treePop d t ω l) → 0 < W ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ l, 0 < treePop d t ω l) →
      ∀ a : A, Tendsto (fun n ↦ randProjectedWindowRatio Φ (treePop d) kseq a ω n) atTop
        (𝓝 (u a))) := by
  have heq := countableOffspringMeanMatrix_eq_offspringMeanMatrix
    p (fun _ q ↦ onePatternOffspring q.1)
  have hllog : ∀ i j, Summable fun k : RootedOnePattern d B i ↦
      (p i k).toReal * ((onePatternOffspring k.1 j : ℝ) *
        Real.log (onePatternOffspring k.1 j : ℝ)) := fun _ _ ↦ (hasSum_fintype _).summable
  have hres := thm_random_oneSpread_zeroBlock hllog
    (isStochasticSubstitutionProcess_treePop d (PMF.pure b₀) p) (heq.symm ▸ hprim)
    (heq.symm ▸ hρ) hw hw_sum (heq.symm ▸ hwM) Φ hk
  rw [heq] at hres
  exact ⟨hres.1, hres.2.1⟩

end ZeroBlockRandom

/-! ### 4. Random `1`-spread models under `k`-block codes (`lem: jlogj` and `thm_random 1skb`) -/

section KBlockRandom

private lemma nat_mul_log_nonneg_le {m d : ℕ} (hmd : m ≤ d) :
    0 ≤ (m : ℝ) * Real.log (m : ℝ) ∧ (m : ℝ) * Real.log (m : ℝ) ≤ (d : ℝ) * Real.log (d : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, zero_mul, le_refl, true_and]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      exact mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg hd1)
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hmd_r : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hm1),
      mul_le_mul hmd_r (Real.log_le_log (by linarith) hmd_r)
        (Real.log_nonneg hm1) (Nat.cast_nonneg d)⟩

/-- **Lemma 3.5** (Section 3.2, complementing
`condIntegral_inducedTreePop_one_mul_log_eq` and `condIntegral_inducedTreePop_one_mul_log_le` in
`InducedRandomTree.lean`): for any `1 ≤ k`, `(Z^{[k]}_{1, η₂} * log Z^{[k]}_{1, η₂})` is integrable
under the conditional measure given `inducedTreePop p k 0 = Pi.single η₁ 1`. -/
theorem integrable_inducedTreePop_one_mul_log {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) {k : ℕ} (hk : 1 ≤ k)
    (η₁ η₂ : PotentialPattern p k)
    (h0 : randomTreeMeasure p₀ p {ω | inducedTreePop p k 0 ω = Pi.single η₁ 1} ≠ 0) :
    Integrable (fun ω ↦ (inducedTreePop p k 1 ω η₂ : ℝ) *
        Real.log (inducedTreePop p k 1 ω η₂ : ℝ))
      ((randomTreeMeasure p₀ p)[|{ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}]) := by
  have : IsProbabilityMeasure
      ((randomTreeMeasure p₀ p)[|{ω | inducedTreePop p k 0 ω = Pi.single η₁ 1}]) :=
    cond_isProbabilityMeasure h0
  have hproc := isStochasticSubstitutionProcess_inducedTreePop p₀ p hk
  let f : (PotentialPattern p k → ℕ) → ℝ := fun y ↦ (y η₂ : ℝ) * Real.log (y η₂ : ℝ)
  have hm : Measurable (fun ω ↦ f (inducedTreePop p k 1 ω)) := (measurable_of_countable f).comp
    ((hproc.adapted 1).mono ((inducedTreeFiltration d B k).le 1) le_rfl)
  refine Integrable.of_bound hm.aestronglyMeasurable ((d : ℝ) * Real.log (d : ℝ))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hbd : inducedTreePop p k 1 ω η₂ ≤ d := by
    rw [inducedTreePop_apply]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  obtain ⟨hnn, hle⟩ := nat_mul_log_nonneg_le hbd
  change ‖f (inducedTreePop p k 1 ω)‖ ≤ (d : ℝ) * Real.log (d : ℝ)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private lemma pi_eval_singleton_eq_pmf' {d : ℕ} {B : Type*} [Fintype B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b : B) (q : RootedOnePattern d B b) :
    (Measure.pi fun c ↦ (p c).toMeasure) {f : ∀ c : B, RootedOnePattern d B c | f b = q} =
      p b q := by
  have hpre : {f : ∀ c : B, RootedOnePattern d B c | f b = q} = (Function.eval b) ⁻¹' {q} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply b) (measurableSet_singleton q),
    (measurePreserving_eval (fun c ↦ (p c).toMeasure) b).map_eq,
    (p b).toMeasure_apply_singleton q (measurableSet_singleton q)]

private lemma exists_eq_mul_of_wordLen_succ {d m : ℕ} {g : FreeMonoid (Fin d)}
    (hg : wordLen g = m + 1) :
    ∃ (v : FreeMonoid (Fin d)) (j : Fin d), g = v * FreeMonoid.of j ∧ wordLen v = m := by
  have hne : g.toList ≠ [] := by
    intro h; rw [wordLen_def, h, List.length_nil] at hg; exact Nat.succ_ne_zero m hg.symm
  have hpos : g.toList.length = m + 1 := by rwa [← wordLen_def]
  refine ⟨FreeMonoid.ofList g.toList.dropLast, g.toList.getLast hne,
    FreeMonoid.ext_iff.mpr (by simp [List.dropLast_append_getLast hne]), ?_⟩
  rw [wordLen_ofList, List.length_dropLast, hpos, Nat.add_sub_cancel]

private lemma freeMonoid_mul_of_left_inj {d : ℕ} (i : Fin d) :
    Function.Injective (fun v : FreeMonoid (Fin d) ↦ FreeMonoid.of i * v) := fun _ _ h ↦
  FreeMonoid.ext_iff.mpr (List.append_cancel_left (by
    simpa only [FreeMonoid.toList_mul] using FreeMonoid.ext_iff.mp h))

/-- Explicit marginalization formula for every entry of the induced offspring mean matrix
`offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk)` (`k ≥ 1`),
reducing expectations over `InducedChoice d B k` to products over the `(k - 1)`-shell of child
patterns. -/
theorem offspringMeanMatrix_induced_apply {d k : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (hk : 1 ≤ k)
    (η₁ η₂ : PotentialPattern p k) :
    offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk) η₁ η₂ =
      ∑ i : Fin d,
        if (∀ g ∈ deltaLt d k, η₁.1.label (FreeMonoid.of i * g) = η₂.1.label g) ∧
           (∀ v ∈ sigmaShell d (k - 1), η₁.1.label (FreeMonoid.of i * v) = none →
             ∀ j : Fin d, η₂.1.label (v * FreeMonoid.of j) = none) then
          ∏ v ∈ sigmaShell d (k - 1),
            match η₁.1.label (FreeMonoid.of i * v) with
            | none => 1
            | some b =>
                (p b ⟨TreePattern.ofChildren b (fun j ↦ η₂.1.label (v * FreeMonoid.of j)),
                  TreePattern.ofChildren_root _ _⟩).toReal
        else 0 := by
  rw [offspringMeanMatrix_apply]
  have hcast (ch : InducedChoice d B k) :
      (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) =
        ∑ i : Fin d, if hi : (η₁.1.label (FreeMonoid.of i)).isSome then
          if inducedChildPattern hk η₁.1 ch i hi = η₂.1 then (1 : ℝ) else 0 else 0 := by
    rw [inducedSpreadOffspring_apply, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : (η₁.1.label (FreeMonoid.of i)).isSome
      · simp only [hi, ↓reduceDIte]
        by_cases heq : inducedChildPattern hk η₁.1 ch i hi = η₂.1 <;> simp [heq]
      · simp [hi]
  simp_rw [hcast, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1_mem : (1 : FreeMonoid (Fin d)) ∈ deltaLt d k :=
    mem_deltaLt.mpr (by rw [wordLen_one]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  by_cases hi : (η₁.1.label (FreeMonoid.of i)).isSome
  · simp only [hi, ↓reduceDIte]
    split_ifs with hcond
    · classical
      have hiff (ch : InducedChoice d B k) :
          inducedChildPattern hk η₁.1 ch i hi = η₂.1 ↔
            ∀ (v : FreeMonoid (Fin d)) (hv : v ∈ sigmaShell d (k - 1)) (b : B),
              η₁.1.label (FreeMonoid.of i * v) = some b →
                ch ⟨FreeMonoid.of i * v, mem_sigmaShell.mpr (by
                  rw [wordLen_mul, wordLen_of, mem_sigmaShell.mp hv]; omega)⟩ b =
                  ⟨TreePattern.ofChildren b (fun j ↦ η₂.1.label (v * FreeMonoid.of j)),
                    TreePattern.ofChildren_root _ _⟩ := by
        constructor
        · intro heq v hv b hlab
          refine Subtype.ext (TreePattern.ext_deltaLe fun g hg ↦ ?_)
          rcases (mem_deltaLe.mp hg).lt_or_eq with hlt | heq1
          · rw [wordLen_eq_zero_iff.mp (by omega : wordLen g = 0), TreePattern.label_one,
              TreePattern.label_one, (ch _ b).2, TreePattern.ofChildren_root]
          · obtain ⟨u, j, rfl, hlen⟩ :=
              exists_eq_mul_of_wordLen_succ (by omega : wordLen g = 0 + 1)
            have hu : u = 1 := wordLen_eq_zero_iff.mp hlen
            subst hu
            rw [one_mul, TreePattern.ofChildren_of]
            have hj :=
              congrArg (fun q : TreePattern d k B ↦ q.label (v * FreeMonoid.of j)) heq
            rw [inducedChildPattern_label_mul_of_of_eq hk η₁.1 ch i hi v j
              (by rw [mem_sigmaShell.mp hv]; omega), hlab] at hj
            exact hj
        · intro hch
          refine TreePattern.ext_deltaLe fun g hg ↦ ?_
          rcases (mem_deltaLe.mp hg).lt_or_eq with hlt | heq
          · rw [inducedChildPattern_label_of_lt hk η₁.1 ch i hi hlt]
            exact hcond.1 g (mem_deltaLt.mpr hlt)
          · obtain ⟨v, j, rfl, hlen⟩ :=
              exists_eq_mul_of_wordLen_succ (by omega : wordLen g = (k - 1) + 1)
            have hv : v ∈ sigmaShell d (k - 1) := mem_sigmaShell.mpr hlen
            rw [inducedChildPattern_label_mul_of_of_eq hk η₁.1 ch i hi v j (by omega)]
            cases hlab : η₁.1.label (FreeMonoid.of i * v) with
            | none => exact (hcond.2 v hv hlab j).symm
            | some b =>
              have hq := congrArg
                (fun r : RootedOnePattern d B b ↦ r.1.label (FreeMonoid.of j)) (hch v hv b hlab)
              simpa [TreePattern.ofChildren_of] using hq
      let target (w : ↥(sigmaShell d k)) : Set (∀ b : B, RootedOnePattern d B b) :=
        if hw : ∃ v ∈ sigmaShell d (k - 1), w.1 = FreeMonoid.of i * v then
          let v := Classical.choose hw
          match η₁.1.label (FreeMonoid.of i * v) with
          | none => Set.univ
          | some b =>
              {f | f b = ⟨TreePattern.ofChildren b (fun j ↦ η₂.1.label (v * FreeMonoid.of j)),
                TreePattern.ofChildren_root _ _⟩}
        else Set.univ
      have hev : {ch : InducedChoice d B k | inducedChildPattern hk η₁.1 ch i hi = η₂.1} =
          (Set.univ : Set ↥(sigmaShell d k)).pi target := by
        ext ch
        simp only [mem_ofPred_eq]
        refine (hiff ch).trans ?_
        constructor
        · intro hc w _
          dsimp only [target]
          split_ifs with hw
          · have hv_mem : Classical.choose hw ∈ sigmaShell d (k - 1) :=
              (Classical.choose_spec hw).1
            have hw_eq : w.1 = FreeMonoid.of i * Classical.choose hw :=
              (Classical.choose_spec hw).2
            cases hlab : η₁.1.label (FreeMonoid.of i * Classical.choose hw) with
            | none => exact Set.mem_univ _
            | some b =>
              dsimp only; rw [mem_ofPred_eq]
              have hc_eq := hc (Classical.choose hw) hv_mem b hlab
              have hw_sub : (⟨FreeMonoid.of i * Classical.choose hw, mem_sigmaShell.mpr (by
                  rw [wordLen_mul, wordLen_of, mem_sigmaShell.mp hv_mem]; omega)⟩ :
                    ↥(sigmaShell d k)) = w := Subtype.ext hw_eq.symm
              exact (congrArg (fun x ↦ ch x b) hw_sub.symm).trans hc_eq
          · exact Set.mem_univ _
        · intro hpi v hv b hlab
          have hw_mem : FreeMonoid.of i * v ∈ sigmaShell d k := mem_sigmaShell.mpr (by
            rw [wordLen_mul, wordLen_of, mem_sigmaShell.mp hv]; omega)
          let w : ↥(sigmaShell d k) := ⟨FreeMonoid.of i * v, hw_mem⟩
          have hw_ex : ∃ v' ∈ sigmaShell d (k - 1), w.1 = FreeMonoid.of i * v' := ⟨v, hv, rfl⟩
          have hchoose : Classical.choose hw_ex = v :=
            (freeMonoid_mul_of_left_inj i (Classical.choose_spec hw_ex).2).symm
          have hwt := hpi w (Set.mem_univ w)
          dsimp only [target] at hwt
          simp only [hw_ex, ↓reduceDIte, hchoose, hlab] at hwt
          rw [mem_ofPred_eq] at hwt
          exact hwt
      have hmeas_eq : ∑ ch : InducedChoice d B k,
          (inducedChoicePMF p k ch).toReal *
            (if inducedChildPattern hk η₁.1 ch i hi = η₂.1 then (1 : ℝ) else 0) =
          ((inducedChoicePMF p k).toMeasure
            {ch : InducedChoice d B k | inducedChildPattern hk η₁.1 ch i hi = η₂.1}).toReal := by
        set S : Set (InducedChoice d B k) :=
          {ch | inducedChildPattern hk η₁.1 ch i hi = η₂.1}
        rw [PMF.toMeasure_apply_fintype, ENNReal.toReal_sum (fun ch _ ↦ by
          by_cases h : ch ∈ S
          · rw [Set.indicator_of_mem h]; exact (inducedChoicePMF p k).apply_ne_top ch
          · rw [Set.indicator_of_notMem h]; exact ENNReal.zero_ne_top)]
        refine Finset.sum_congr rfl fun ch _ ↦ ?_
        by_cases h : ch ∈ S
        · have h' : inducedChildPattern hk η₁.1 ch i hi = η₂.1 := h
          rw [Set.indicator_of_mem h]
          simp only [h', ↓reduceIte, mul_one]
        · have h' : inducedChildPattern hk η₁.1 ch i hi ≠ η₂.1 := h
          rw [Set.indicator_of_notMem h]
          simp only [h', ↓reduceIte, mul_zero, ENNReal.toReal_zero]
      rw [hmeas_eq, hev, inducedChoicePMF_toMeasure]
      change ((Measure.pi fun _ ↦ Measure.pi fun b ↦ (p b).toMeasure)
        ((Set.univ : Set ↥(sigmaShell d k)).pi target)).toReal = _
      rw [Measure.pi_pi]
      have hprod_meas :
          (∏ w : ↥(sigmaShell d k), (Measure.pi fun b ↦ (p b).toMeasure) (target w)).toReal =
            ∏ v ∈ sigmaShell d (k - 1),
              match η₁.1.label (FreeMonoid.of i * v) with
              | none => 1
              | some b =>
                  (p b ⟨TreePattern.ofChildren b (fun j ↦ η₂.1.label (v * FreeMonoid.of j)),
                    TreePattern.ofChildren_root _ _⟩).toReal := by
        let f (w : ↥(sigmaShell d k)) : ℝ≥0∞ := (Measure.pi fun b ↦ (p b).toMeasure) (target w)
        let emb : ↥(sigmaShell d (k - 1)) ↪ ↥(sigmaShell d k) :=
          ⟨fun v ↦ ⟨FreeMonoid.of i * v.1, mem_sigmaShell.mpr (by
              rw [wordLen_mul, wordLen_of, mem_sigmaShell.mp v.2]; omega)⟩,
            fun _ _ h ↦ Subtype.ext (freeMonoid_mul_of_left_inj i (congrArg Subtype.val h))⟩
        let S_w : Finset ↥(sigmaShell d k) := Finset.univ.map emb
        have hsub : ∏ w : ↥(sigmaShell d k), f w = ∏ w ∈ S_w, f w := by
          symm
          refine Finset.prod_subset (Finset.subset_univ S_w) fun w _ hw_not ↦ ?_
          have hno : ¬ ∃ v ∈ sigmaShell d (k - 1), w.1 = FreeMonoid.of i * v := by
            rintro ⟨v, hv, hw_eq⟩
            exact hw_not (Finset.mem_map.mpr
              ⟨⟨v, hv⟩, Finset.mem_univ _, Subtype.ext hw_eq.symm⟩)
          dsimp only [f, target]
          simp only [hno, ↓reduceDIte]
          exact measure_univ
        rw [hsub, Finset.prod_map, ENNReal.toReal_prod,
          ← Finset.prod_coe_sort (sigmaShell d (k - 1))]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        have hw_ex : ∃ v' ∈ sigmaShell d (k - 1), (emb v).1 = FreeMonoid.of i * v' :=
          ⟨v.1, v.2, rfl⟩
        have hchoose : Classical.choose hw_ex = v.1 :=
          (freeMonoid_mul_of_left_inj i (Classical.choose_spec hw_ex).2).symm
        dsimp only [f, target]
        simp only [hw_ex, ↓reduceDIte, hchoose, emb]
        cases hlab : η₁.1.label (FreeMonoid.of i * v.1) with
        | none =>
          rw [measure_univ, ENNReal.toReal_one]
        | some b =>
          dsimp only
          exact congrArg ENNReal.toReal (pi_eval_singleton_eq_pmf' p b _)
      exact hprod_meas
    · refine Finset.sum_eq_zero fun ch _ ↦ mul_eq_zero_of_right _ ?_
      split_ifs with heq
      · exfalso; apply hcond
        refine ⟨fun g hg ↦ ?_, fun v hv hlab j ↦ ?_⟩
        · have hg' := congrArg (fun q : TreePattern d k B ↦ q.label g) heq
          rw [inducedChildPattern_label_of_lt hk η₁.1 ch i hi (mem_deltaLt.mp hg)] at hg'
          exact hg'
        · have hj := congrArg (fun q : TreePattern d k B ↦ q.label (v * FreeMonoid.of j)) heq
          rw [inducedChildPattern_label_mul_of_of_eq hk η₁.1 ch i hi v j
            (by rw [mem_sigmaShell.mp hv]; omega), hlab] at hj
          exact hj.symm
      · rfl
  · have hfalse : ¬ ((∀ g ∈ deltaLt d k, η₁.1.label (FreeMonoid.of i * g) = η₂.1.label g) ∧
        (∀ v ∈ sigmaShell d (k - 1), η₁.1.label (FreeMonoid.of i * v) = none →
          ∀ j : Fin d, η₂.1.label (v * FreeMonoid.of j) = none)) := by
      rintro ⟨hg, _⟩
      have h1 := hg 1 h1_mem
      rw [mul_one, TreePattern.label_one] at h1
      simp [h1] at hi
    rw [Finset.sum_eq_zero fun ch _ ↦ by simp [hi]]
    simp only [hfalse, ↓reduceIte]

/-- Shell-window `k`-block projected empirical spread ratio
`(∑_{r ∈ [s_n, s_{n+1})} Z^{[k],\Phi}_{r, a}) / (∑_{r ∈ [s_n, s_{n+1})} ∑_{a'}
Z^{[k],\Phi}_{r, a'})`. -/
@[expose] def inducedProjectedWindowRatio {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (kseq : ℕ → ℕ) (a : A) (ω : RandomTreeSample d B)
    (n : ℕ) : ℝ :=
  (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
      (inducedProjectedTreePop p k Φk r ω a : ℝ)) /
    (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
      ∑ a' : A, (inducedProjectedTreePop p k Φk r ω a' : ℝ))

theorem inducedProjectedWindowRatio_def {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (kseq : ℕ → ℕ) (a : A) (ω : RandomTreeSample d B)
    (n : ℕ) :
    inducedProjectedWindowRatio p k Φk kseq a ω n =
      (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
          (inducedProjectedTreePop p k Φk r ω a : ℝ)) /
        (∑ r ∈ Finset.Ico (partialSum kseq n) (partialSum kseq (n + 1)),
          ∑ a' : A, (inducedProjectedTreePop p k Φk r ω a' : ℝ)) := rfl

/-- When `kseq = fun _ ↦ 1`, `inducedProjectedWindowRatio` reduces to the single-generation ratio
`Z^{[k],\Phi}_{n, a} / ∑ a', Z^{[k],\Phi}_{n, a'}`. -/
@[simp] theorem inducedProjectedWindowRatio_one {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (Φk : TreePattern d k B → A) (a : A) (ω : RandomTreeSample d B) (n : ℕ) :
    inducedProjectedWindowRatio p k Φk (fun _ ↦ 1) a ω n =
      (inducedProjectedTreePop p k Φk n ω a : ℝ) /
        ∑ a' : A, (inducedProjectedTreePop p k Φk n ω a' : ℝ) := by
  have hIco : Finset.Ico (partialSum (fun _ ↦ 1) n) (partialSum (fun _ ↦ 1) (n + 1)) = {n} := by
    rw [partialSum_one, partialSum_one, Nat.Ico_succ_singleton]
  rw [inducedProjectedWindowRatio_def, hIco, Finset.sum_singleton, Finset.sum_singleton]

/-- Almost surely under `randomTreeMeasure p₀ p`, survival of the base process `treePop d` is
equivalent to survival of the induced `k`-pattern process `inducedTreePop p k`. -/
theorem ae_surv_inducedTreePop_iff_treePop {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ) :
    ∀ᵐ ω ∂(randomTreeMeasure p₀ p),
      (∀ t, ∃ η : PotentialPattern p k, 0 < inducedTreePop p k t ω η) ↔
        (∀ t, ∃ b : B, 0 < treePop d t ω b) := by
  filter_upwards [ae_sum_inducedTreePop_eq_sum_treePop p₀ p k] with ω hω
  refine forall_congr' fun t ↦ ?_
  constructor
  · rintro ⟨η, hη⟩
    have hlt : 0 < ∑ b : B, treePop d t ω b := (hω t) ▸
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨η, Finset.mem_univ η, hη⟩
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlt.ne'
    exact ⟨b, Nat.pos_of_ne_zero hb⟩
  · rintro ⟨b, hb⟩
    have hlt : 0 < ∑ η : PotentialPattern p k, inducedTreePop p k t ω η := (hω t).symm ▸
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨b, Finset.mem_univ b, hb⟩
    obtain ⟨η, _, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlt.ne'
    exact ⟨η, Nat.pos_of_ne_zero hη⟩

/-- Almost-sure initial-event decomposition `{treePop d 0 = Pi.single b₀ 1} = ⋃_{η ∈ B^{[k]}_{b₀}}
{inducedTreePop p k 0 = Pi.single η.1 1}` (Section 3.2). -/
theorem ae_treePop_zero_eq_biUnion_inducedTreePop_zero {d : ℕ} {B : Type*} [Fintype B]
    [DecidableEq B] (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b)) (k : ℕ)
    (b₀ : B) :
    ({ω : RandomTreeSample d B | treePop d 0 ω = Pi.single b₀ 1} : Set _) =ᵐ[randomTreeMeasure p₀ p]
      (⋃ η : PotentialPatternAt p k b₀,
        {ω : RandomTreeSample d B | inducedTreePop p k 0 ω = Pi.single η.1 1} : Set _) := by
  exact (ae_treePop_zero_iff_existsUnique_potentialPatternAt p₀ p k).mono fun ω hω ↦ by
    simpa only [mem_ofPred_eq, Set.mem_iUnion] using (hω b₀).2

/-- **Theorem 3.6** (Section 3.2, with primitivity included per
`README.md#formalization-notes`): for `1 ≤ k`, when the induced offspring mean matrix `M^{[k+1]}`
over
`PotentialPattern p k` is primitive with Perron root `ρ^{[k]} > 1` and positive normalized left
eigenvector `w`, under `randomTreeMeasure p₀ p` and for any `k`-block code `Φk : TreePattern d k B
→ A` and admissible window sequence `IsValidWindowSeq kseq` (writing `u a = ∑_{Φk η.1 = a} w η`):
1. There exists a measurable nonnegative random variable `Wk` such that
   `inducedProjectedTreePop p k Φk n ω a / (ρ^{[k]})^n → u a * Wk ω` almost surely, with
   `0 < Wk ω` almost surely on survival of the base process `treePop d`.
2. Almost surely on the base survival event `{∀ t, ∃ b, 0 < treePop d t ω b}` (both under
   `randomTreeMeasure p₀ p` and conditioned on `{ω | treePop d 0 ω = Pi.single b₀ 1}` whenever it
   has nonzero probability), `inducedProjectedWindowRatio p k Φk kseq a ω` converges to `u a`. -/
theorem thm_random_oneSpread_kBlock {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (p₀ : PMF B) (p : ∀ b : B, PMF (RootedOnePattern d B b))
    {k : ℕ} (hk : 1 ≤ k)
    (hprim : (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk)).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk)))
    {w : PotentialPattern p k → ℝ} (hw : ∀ η, 0 < w η) (hw_sum : ∑ η, w η = 1)
    (hwM : w ᵥ* offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk) =
      Matrix.perronRoot (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
        (inducedSpreadOffspring p k hk)) • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk_win : IsValidWindowSeq kseq) :
    let μ := randomTreeMeasure p₀ p
    let Mk := offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk)
    let u : A → ℝ := fun a ↦
      ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern p k ↦ Φk η.1 = a), w η
    (∃ Wk : RandomTreeSample d B → ℝ, Measurable Wk ∧ (∀ ω, 0 ≤ Wk ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : A,
        Tendsto (fun n ↦ (inducedProjectedTreePop p k Φk n ω a : ℝ) / Mk.perronRoot ^ n)
          atTop (𝓝 (u a * Wk ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) → 0 < Wk ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) →
      ∀ a : A, Tendsto (fun n ↦ inducedProjectedWindowRatio p k Φk kseq a ω n) atTop
        (𝓝 (u a))) ∧
    (∀ b₀ : B, μ {ω | treePop d 0 ω = Pi.single b₀ 1} ≠ 0 →
      ∀ᵐ ω ∂(μ[|{ω | treePop d 0 ω = Pi.single b₀ 1}]),
        (∀ t, ∃ b : B, 0 < treePop d t ω b) →
          ∀ a : A, Tendsto (fun n ↦ inducedProjectedWindowRatio p k Φk kseq a ω n) atTop
            (𝓝 (u a))) := by
  intro μ Mk u
  have heq := countableOffspringMeanMatrix_eq_offspringMeanMatrix
    (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk)
  have hllog : ∀ (η₁ η₂ : PotentialPattern p k),
      Summable fun ch : InducedChoice d B k ↦ (inducedChoicePMF p k ch).toReal *
        ((inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ) *
          Real.log (inducedSpreadOffspring p k hk η₁ ch η₂ : ℝ)) :=
    fun _ _ ↦ (hasSum_fintype _).summable
  let Φ : PotentialPattern p k → A := fun η ↦ Φk η.1
  have hpop_eq (n : ℕ) (ω : RandomTreeSample d B) (a : A) :
      inducedProjectedTreePop p k Φk n ω a = projectedPop Φ (inducedTreePop p k n ω) a := by
    rw [inducedProjectedTreePop_apply, projectedPop_apply]
  have hwin_eq (ω : RandomTreeSample d B) (a : A) (n : ℕ) :
      inducedProjectedWindowRatio p k Φk kseq a ω n =
        randProjectedWindowRatio Φ (inducedTreePop p k) kseq a ω n := by
    simp only [inducedProjectedWindowRatio_def, randProjectedWindowRatio_def, hpop_eq]
  have hbase := thm_random_oneSpread_zeroBlock hllog
    (isStochasticSubstitutionProcess_inducedTreePop p₀ p hk)
    (heq.symm ▸ hprim) (heq.symm ▸ hρ) hw hw_sum (heq.symm ▸ hwM) Φ hk_win
  rw [heq] at hbase
  obtain ⟨⟨Wk, hWkm, hWknn, hWklim, hWkpos⟩, hwin, _⟩ := hbase
  have hsurv_iff := ae_surv_inducedTreePop_iff_treePop p₀ p k
  have hWklim_ind : ∀ᵐ ω ∂μ, ∀ a : A,
      Tendsto (fun n ↦ (inducedProjectedTreePop p k Φk n ω a : ℝ) / Mk.perronRoot ^ n)
        atTop (𝓝 (u a * Wk ω)) := by
    filter_upwards [hWklim] with ω hω a
    simpa only [hpop_eq] using hω a
  have hWkpos_base : ∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) → 0 < Wk ω := by
    filter_upwards [hWkpos, hsurv_iff] with ω h1 h2 hsurv
    exact h1 (h2.mpr hsurv)
  have hwin_base : ∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) →
      ∀ a : A, Tendsto (fun n ↦ inducedProjectedWindowRatio p k Φk kseq a ω n) atTop
        (𝓝 (u a)) := by
    filter_upwards [hwin, hsurv_iff] with ω h1 h2 hsurv a
    simpa only [hwin_eq] using h1 (h2.mpr hsurv) a
  exact ⟨⟨Wk, hWkm, hWknn, hWklim_ind, hWkpos_base⟩, hwin_base,
    fun _ _ ↦ ae_of_cond_ae hwin_base⟩

/-- Specialization of `thm_random_oneSpread_kBlock` to `randomTreeMeasure (PMF.pure b₀) p`. -/
theorem thm_random_oneSpread_kBlock_pure {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (b₀ : B) (p : ∀ b : B, PMF (RootedOnePattern d B b))
    {k : ℕ} (hk : 1 ≤ k)
    (hprim : (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk)).IsPrimitive)
    (hρ : 1 < Matrix.perronRoot (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk)))
    {w : PotentialPattern p k → ℝ} (hw : ∀ η, 0 < w η) (hw_sum : ∑ η, w η = 1)
    (hwM : w ᵥ* offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
      (inducedSpreadOffspring p k hk) =
      Matrix.perronRoot (offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k)
        (inducedSpreadOffspring p k hk)) • w)
    (Φk : TreePattern d k B → A) {kseq : ℕ → ℕ} (hk_win : IsValidWindowSeq kseq) :
    let μ := randomTreeMeasure (PMF.pure b₀) p
    let Mk := offspringMeanMatrix (fun _ ↦ inducedChoicePMF p k) (inducedSpreadOffspring p k hk)
    let u : A → ℝ := fun a ↦
      ∑ η ∈ Finset.univ.filter (fun η : PotentialPattern p k ↦ Φk η.1 = a), w η
    (∃ Wk : RandomTreeSample d B → ℝ, Measurable Wk ∧ (∀ ω, 0 ≤ Wk ω) ∧
      (∀ᵐ ω ∂μ, ∀ a : A,
        Tendsto (fun n ↦ (inducedProjectedTreePop p k Φk n ω a : ℝ) / Mk.perronRoot ^ n)
          atTop (𝓝 (u a * Wk ω))) ∧
      (∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) → 0 < Wk ω)) ∧
    (∀ᵐ ω ∂μ, (∀ t, ∃ b : B, 0 < treePop d t ω b) →
      ∀ a : A, Tendsto (fun n ↦ inducedProjectedWindowRatio p k Φk kseq a ω n) atTop
        (𝓝 (u a))) := by
  have h := thm_random_oneSpread_kBlock (PMF.pure b₀) p hk hprim hρ hw hw_sum hwM Φk hk_win
  exact ⟨h.1, h.2.1⟩

end KBlockRandom

/-! ### 5. Almost-sure survival helpers for non-dying offspring laws -/

section Survival

private lemma pos_of_mem_support_branchStepPMF {ι : Type*} [Fintype ι]
    {κ : ι → Type*} {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)}
    (hchild : ∀ i k, p i k ≠ 0 → ∃ j, 0 < offspring i k j)
    {n y : ι → ℕ} (hn : ∃ i, 0 < n i) (hy : y ∈ (branchStepPMF p offspring n).support) :
    ∃ j, 0 < y j := by
  classical
  obtain ⟨i₀, hi₀⟩ := hn
  have hdecomp : n = Pi.single i₀ 1 + (n - Pi.single i₀ 1) := by
    ext i; by_cases h : i = i₀
    · subst h; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne h]
  rw [hdecomp, branchStepPMF_add, branchStepPMF_single_one, addConvPMF_def,
    PMF.mem_support_bind_iff] at hy
  rcases hy with ⟨x, hx, hy⟩
  rw [PMF.mem_support_map_iff] at hx
  rcases hx with ⟨k, hpk, rfl⟩
  rw [PMF.mem_support_map_iff] at hy
  rcases hy with ⟨z, _, rfl⟩
  obtain ⟨j, hj⟩ := hchild i₀ k ((p i₀).mem_support_iff k |>.mp hpk)
  exact ⟨j, by simp only [Pi.add_apply]; omega⟩

/-- Almost-sure survival `{ω | ∀ t, ∃ j, 0 < α t ω j}` whenever the initial state is a.s.
nonempty and every supported offspring vector has at least one child. -/
theorem ae_surv_of_pos_offspring {Ω ι : Type*} [Fintype ι]
    {m0 : MeasurableSpace Ω} {κ : ι → Type*} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {p : ∀ i, PMF (κ i)} {offspring : ∀ i, κ i → (ι → ℕ)} {α : ℕ → Ω → (ι → ℕ)}
    (hproc : IsStochasticSubstitutionProcess ℱ μ p offspring α)
    (hinit : ∀ᵐ ω ∂μ, ∃ i, 0 < α 0 ω i)
    (hchild : ∀ i k, p i k ≠ 0 → ∃ j, 0 < offspring i k j) :
    ∀ᵐ ω ∂μ, ∀ t, ∃ j, 0 < α t ω j := by
  have hae : ∀ᵐ ω ∂μ, ∀ t, α (t + 1) ω ∈ (branchStepPMF p offspring (α t ω)).support :=
    ae_all_iff.mpr (ae_mem_support_branchStepPMF hproc)
  filter_upwards [hinit, hae] with ω h0 hs t
  induction t with
  | zero => exact h0
  | succ t ih => exact pos_of_mem_support_branchStepPMF hchild ih (hs t)

/-- Almost-sure survival for `treePop d` under `randomTreeMeasure (PMF.pure b₀) p` whenever every
supported `1`-pattern has at least one child. -/
theorem ae_surv_treePop_of_pos_children {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (p : ∀ b : B, PMF (RootedOnePattern d B b)) (b₀ : B)
    (hchild : ∀ (b : B) (q : RootedOnePattern d B b), p b q ≠ 0 →
      ∃ i : Fin d, (q.1.label (FreeMonoid.of i)).isSome) :
    ∀ᵐ ω ∂(randomTreeMeasure (PMF.pure b₀) p), ∀ t, ∃ b : B, 0 < treePop d t ω b := by
  refine ae_surv_of_pos_offspring (isStochasticSubstitutionProcess_treePop d (PMF.pure b₀) p)
    ?_ (fun b q hq ↦ ?_)
  · filter_upwards with ω
    exact ⟨rootLabel ω, by rw [treePop_zero, Pi.single_eq_same]; exact zero_lt_one⟩
  · obtain ⟨i, hi⟩ := hchild b q hq
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨c, by
      rw [onePatternOffspring_apply]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hc⟩⟩⟩

end Survival

end Papers.arxiv_2501_01091
