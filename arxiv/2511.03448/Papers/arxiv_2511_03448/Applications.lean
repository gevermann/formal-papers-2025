module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhaval Pujara, Ankur Sinha, "A Review of
   Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements",
   arXiv:2511.03448 (v1), https://arxiv.org/abs/2511.03448v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03448.Formulation
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Bilevel.Decomposition
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Sum

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-!
# Mixed-Integer, Multiobjective, Decomposition, and NAS Formulations (`arXiv:2511.03448v1`)

Formalizes Sections 4, 5, and 6 of Dhaval Pujara and Ankur Sinha, *"A Review of Bilevel
Optimization: Methods, Emerging Applications, and Recent Advancements"* (`arXiv:2511.03448v1`),
under standard Lean axioms on canonical `Optimization.Bilevel` carriers:
- **Section 4**: `EuclideanMixedIntBilevelProgram`, continuous-discrete specialization, continuous
  recovery, upper-relaxation lower bounds, and the Moore–Bard lower-relaxation fathoming
  obstruction (`miblp_lower_relaxation_fathoming_counterexample`).
- **Section 5**: `EuclideanMOBilevelProgram`, scalar recovery,
  fixed-weight semi-vectorial scalarization, and upper-augmented semi-vectorial scalarization
  (`upperAugmentedWeightedBilevel`).
- **Section 6.1**: `EuclideanSingleLevelProgram`,
  `bobdOfPartition`, BOBD single-level/bilevel equivalence, `bobdCubicExample`, and Algorithm 1
  Step-4 hybrid sampled-upper / classical-lower guarantees.
- **Section 6.2 (`eq:start_NAS`–`eq:end_NAS`)**: `NASBilevelProblem`, canonical bilevel embedding,
  upper-domain surjectivity, and finite grid-search existence.

## Main declarations

- `Papers.arxiv_2511_03448.EuclideanMixedIntBilevelProgram`, `continuousDiscreteBilevel`,
  `miblp_upper_relaxation_lower_bound`, `miblp_lower_relaxation_fathoming_counterexample`
- `Papers.arxiv_2511_03448.EuclideanMOBilevelProgram`, `mo_bilevel_inducible_iff_scalar`,
  `mo_bilevel_optimum_iff_scalar`, `upperAugmentedWeightedBilevel`,
  `upperAugmentedWeighted_inducible_maps_to_mo`, `upperAugmentedWeighted_inf_bound`
- `Papers.arxiv_2511_03448.EuclideanSingleLevelProgram`, `bobdOfPartition`, `bobdCubicExample`,
  `bobd_optimisticOptimum_iff_globalMin_of_attained`, `bobd_optimal_value_eq`,
  `IsBOBDSampledBest`, `bobd_algo_exact_recovery_when_sampled`
- `Papers.arxiv_2511_03448.NASBilevelProblem`, `nas_inducibleRegion_upperProj_eq_univ`,
  `nas_grid_search_exists_optimum`, `nas_grid_search_exists_optimum_of_compact_weights`

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.03448v1`):
- Section 4 (`main.tex:413-417`): `EuclideanMixedIntBilevelProgram`, `continuousDiscreteBilevel`,
  `mixedIntReactionSet_eq_reactionSet_of_lowerInt_empty`,
  `mixedIntInducibleRegion_eq_inducibleRegion_of_empty`, `miblp_upper_relaxation_lower_bound`,
  `miblp_lower_relaxation_fathoming_counterexample`.
- Section 5, `\label{def:multi_bilevel}` (`main.tex:418-438`): `EuclideanMOBilevelProgram`,
  `mem_moInducibleRegion_iff_constraints`, `mo_bilevel_inducible_iff_scalar`,
  `mo_bilevel_optimum_iff_scalar`, `mo_weighted_lower_inducible_subset`,
  `mo_weighted_lower_inf_bound`, `upperAugmentedWeightedBilevel`,
  `upperAugmentedWeighted_inducible_maps_to_mo`, `upperAugmentedWeighted_inf_bound`.
- Section 6.1, `\label{algo:BOBD}` (`main.tex:468-552`):
  `EuclideanSingleLevelProgram`, `bobdOfPartition`, `bobdCubicExample`,
  `bobdCubicExample_globalMin_and_bilevel_optimum`, `bobd_inducible_maps_to_singleLevel_feasible`,
  `bobd_globalMin_implies_optimisticOptimum`, `bobd_optimisticOptimum_iff_globalMin_of_attained`,
  `bobd_optimal_value_eq`, `IsBOBDSampledBest`, `bobd_algo_exists_step4_best`,
  `bobd_algo_step4_feasible`, `bobd_algo_step4_best_among_sampled`,
  `bobd_algo_exact_recovery_when_sampled`.
- Section 6.2 (`main.tex:573-656`, `eq:start_NAS`–`eq:end_NAS`): `NASBilevelProblem`,
  `NASBilevelProblem.toBilevelProgram`, `nas_inducibleRegion_upperProj_eq_univ`,
  `nas_inducibleRegion_nonempty`, `nas_grid_search_exists_optimum_of_choiceFn`,
  `nas_grid_search_exists_optimum`, `nas_grid_search_exists_optimum_of_compact_weights`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_03448

open Set Filter Optimization Optimization.Bilevel
open scoped Topology

public section

/-! ### 1. Mixed-Integer Bilevel Optimization -/

/-- A Euclidean mixed-integer bilevel optimization problem on `ℝ^n × ℝ^m` with `P` upper-level and
`Q` lower-level inequality constraints and subset-specified integer coordinate restrictions. -/
abbrev EuclideanMixedIntBilevelProgram (n m P Q : ℕ) : Type :=
  MixedIntBilevelProgram (Fin n) (Fin m) (Fin P) (Fin Q)

section MixedInteger

variable {ιX ιY ιU ιL : Type*}

/-- Continuous-discrete bilevel specialization (`upperInt = ∅`, `lowerInt = Set.univ`). -/
def continuousDiscreteBilevel (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) :
    MixedIntBilevelProgram ιX ιY ιU ιL :=
  { base := base, upperInt := ∅, lowerInt := Set.univ }

theorem continuousDiscreteBilevel_def (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) :
    continuousDiscreteBilevel base =
      { base := base, upperInt := ∅, lowerInt := Set.univ } := by rfl

@[simp] lemma continuousDiscreteBilevel_base (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) :
    (continuousDiscreteBilevel base).base = base := by rfl
@[simp] lemma continuousDiscreteBilevel_upperInt (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) :
    (continuousDiscreteBilevel base).upperInt = ∅ := by rfl
@[simp] lemma continuousDiscreteBilevel_lowerInt (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) :
    (continuousDiscreteBilevel base).lowerInt = Set.univ := by rfl

/-- Inducible-region characterization for a continuous-discrete bilevel program. -/
theorem mem_inducibleRegion_continuousDiscreteBilevel_iff
    (base : BilevelProgram (ιX → ℝ) (ιY → ℝ) ιU ιL) (x : ιX → ℝ) (y : ιY → ℝ) :
    (x, y) ∈ mixedIntInducibleRegion (continuousDiscreteBilevel base) ↔
      (x, y) ∈ base.constraintSet ∧ y ∈ base.lowerFeasibleSet x ∧ y ∈ intPoints ιY ∧
        ∀ z ∈ base.lowerFeasibleSet x, z ∈ intPoints ιY →
          base.lowerObj x y ≤ base.lowerObj x z := by
  simp [mem_mixedIntInducibleRegion_iff, mem_mixedIntReactionSet_iff, mixedIntPoints_univ]

/-- When `prob.lowerInt = ∅`, `mixedIntReactionSet` recovers `prob.base.reactionSet`. -/
theorem mixedIntReactionSet_eq_reactionSet_of_lowerInt_empty
    (prob : MixedIntBilevelProgram ιX ιY ιU ιL) (hL : prob.lowerInt = ∅) (x : ιX → ℝ) :
    mixedIntReactionSet prob x = prob.base.reactionSet x := by
  ext y
  simp [mem_mixedIntReactionSet_iff, BilevelProgram.mem_reactionSet_iff, hL]

/-- When `prob.upperInt = ∅` and `prob.lowerInt = ∅`, `mixedIntInducibleRegion` recovers
`prob.base.inducibleRegion`. -/
theorem mixedIntInducibleRegion_eq_inducibleRegion_of_empty
    (prob : MixedIntBilevelProgram ιX ιY ιU ιL)
    (hU : prob.upperInt = ∅) (hL : prob.lowerInt = ∅) :
    mixedIntInducibleRegion prob = prob.base.inducibleRegion := by
  ext ⟨x, y⟩
  simp [mem_mixedIntInducibleRegion_iff, BilevelProgram.mem_inducibleRegion_iff,
    hU, mixedIntReactionSet_eq_reactionSet_of_lowerInt_empty prob hL]

/-- Relaxing upper-level integrality (`upperInt := ∅`) enlarges the mixed-integer inducible region
and yields a valid lower bound on the MIBLP optimal value. -/
theorem miblp_upper_relaxation_lower_bound (prob : MixedIntBilevelProgram ιX ιY ιU ιL)
    (hne : (mixedIntInducibleRegion prob).Nonempty)
    (hbdd : BddBelow ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ prob.base.upperObj z.1 z.2) ''
      mixedIntInducibleRegion { base := prob.base, upperInt := ∅, lowerInt := prob.lowerInt })) :
    mixedIntInducibleRegion prob ⊆
        mixedIntInducibleRegion { base := prob.base, upperInt := ∅, lowerInt := prob.lowerInt } ∧
      sInf ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ prob.base.upperObj z.1 z.2) ''
        mixedIntInducibleRegion { base := prob.base, upperInt := ∅, lowerInt := prob.lowerInt }) ≤
        sInf ((fun z : (ιX → ℝ) × (ιY → ℝ) ↦ prob.base.upperObj z.1 z.2) ''
          mixedIntInducibleRegion prob) :=
  ⟨mixedIntInducibleRegion_subset_upperRelax prob, sInf_upperRelax_le_sInf_mixedInt prob hne hbdd⟩

/-- **Moore–Bard lower-integrality relaxation fathoming obstruction**: there exists
`prob : EuclideanMixedIntBilevelProgram 1 1 0 3` such that both `prob` and its lower-level
relaxation (`lowerInt := ∅`) have nonempty inducible regions, yet relaxing lower-level integrality
fails to contain `mixedIntInducibleRegion prob` and strictly increases the infimal upper-level
objective value (`0 < 1 / 2`), invalidating standard MILP LP-relaxation fathoming. -/
theorem miblp_lower_relaxation_fathoming_counterexample :
    ∃ prob : EuclideanMixedIntBilevelProgram 1 1 0 3,
      let probRelax : EuclideanMixedIntBilevelProgram 1 1 0 3 :=
        { base := prob.base, upperInt := prob.upperInt, lowerInt := ∅ }
      (mixedIntInducibleRegion prob).Nonempty ∧ (mixedIntInducibleRegion probRelax).Nonempty ∧
      ¬ (mixedIntInducibleRegion prob ⊆ mixedIntInducibleRegion probRelax) ∧
      sInf ((fun z ↦ prob.base.upperObj z.1 z.2) '' mixedIntInducibleRegion prob) <
        sInf ((fun z ↦ prob.base.upperObj z.1 z.2) '' mixedIntInducibleRegion probRelax) := by
  obtain ⟨P₀, hU₀, _, hΨZ, hΨR, hV₀, hVR₀⟩ := exists_lowerRelax_invalid_lowerBound
  let base : EuclideanBilevelProgram 1 1 0 3 :=
    { upperObj := P₀.base.upperObj, lowerObj := P₀.base.lowerObj,
      upperCon := Fin.elim0, lowerCon := P₀.base.lowerCon }
  have hInd (sU sL : Set (Fin 1)) :
      mixedIntInducibleRegion { base := base, upperInt := sU, lowerInt := sL } =
        mixedIntInducibleRegion { base := P₀.base, upperInt := sU, lowerInt := sL } := by
    ext ⟨x, y⟩
    simp [mem_mixedIntInducibleRegion_iff, mem_mixedIntReactionSet_iff,
      BilevelProgram.mem_constraintSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff, base]
  let P₀R : MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3) :=
    { base := P₀.base, upperInt := ∅, lowerInt := ∅ }
  have hz₀ : ((0 : Fin 1 → ℝ), fun _ ↦ (0 : ℝ)) ∈ mixedIntInducibleRegion P₀ := by
    have hy : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈ mixedIntReactionSet P₀ 0 := by simp [hΨZ]
    exact mem_mixedIntInducibleRegion_iff.mpr ⟨P₀.base.mem_constraintSet_iff.mpr
      ⟨fun p ↦ Empty.elim p, P₀.base.mem_lowerFeasibleSet_iff.mp
        (mem_mixedIntReactionSet_iff.mp hy).1⟩, by simp [hU₀], hy⟩
  have hz₁ : ((0 : Fin 1 → ℝ), fun _ ↦ (1 / 2 : ℝ)) ∈ mixedIntInducibleRegion P₀R := by
    have hy : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ mixedIntReactionSet P₀R 0 := by simp [P₀R, hΨR]
    exact mem_mixedIntInducibleRegion_iff.mpr ⟨P₀.base.mem_constraintSet_iff.mpr
      ⟨fun p ↦ Empty.elim p, P₀.base.mem_lowerFeasibleSet_iff.mp
        (mem_mixedIntReactionSet_iff.mp hy).1⟩, by simp [P₀R], hy⟩
  have hz₀_not : ((0 : Fin 1 → ℝ), fun _ ↦ (0 : ℝ)) ∉ mixedIntInducibleRegion P₀R := fun hmem ↦ by
    have hy := (mem_mixedIntInducibleRegion_iff.mp hmem).2.2
    rw [hΨR, Set.mem_singleton_iff] at hy
    exact absurd (congr_fun hy 0) (by norm_num)
  have hImg₀ : ((fun z ↦ P₀.base.upperObj z.1 z.2) '' mixedIntInducibleRegion P₀) = {(0 : ℝ)} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨_, hz₀, hV₀ _ hz₀⟩, by rintro _ ⟨z, hz, rfl⟩; exact hV₀ z hz⟩
  have hImgR : ((fun z ↦ P₀.base.upperObj z.1 z.2) '' mixedIntInducibleRegion P₀R) = {1 / 2} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨_, hz₁, hVR₀ _ hz₁⟩, by rintro _ ⟨z, hz, rfl⟩; exact hVR₀ z hz⟩
  refine ⟨{ base := base, upperInt := P₀.upperInt, lowerInt := P₀.lowerInt }, ?_⟩
  dsimp only
  rw [hInd P₀.upperInt P₀.lowerInt, hInd P₀.upperInt ∅]
  have hP₀ : ({ base := P₀.base, upperInt := P₀.upperInt, lowerInt := P₀.lowerInt } :
      MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3)) = P₀ := rfl
  have hP₀R : ({ base := P₀.base, upperInt := P₀.upperInt, lowerInt := ∅ } :
      MixedIntBilevelProgram (Fin 1) (Fin 1) Empty (Fin 3)) = P₀R := by simp [P₀R, hU₀]
  rw [hP₀, hP₀R]
  refine ⟨⟨_, hz₀⟩, ⟨_, hz₁⟩, fun hsub ↦ hz₀_not (hsub hz₀), ?_⟩
  change sInf ((fun z ↦ P₀.base.upperObj z.1 z.2) '' mixedIntInducibleRegion P₀) <
    sInf ((fun z ↦ P₀.base.upperObj z.1 z.2) '' mixedIntInducibleRegion P₀R)
  rw [hImg₀, hImgR, csInf_singleton, csInf_singleton]; norm_num

end MixedInteger

/-! ### 2. Multiobjective Bilevel Optimization and Semi-Vectorial Scalarization -/

/-- A Euclidean multiobjective bilevel optimization problem on `ℝ^n × ℝ^m` with `s` upper-level
objectives, `t` lower-level objectives, and `P` upper-level and `Q` lower-level constraints. -/
abbrev EuclideanMOBilevelProgram (n m s t P Q : ℕ) : Type :=
  MOBilevelProgram (Fin n → ℝ) (Fin m → ℝ) (Fin s) (Fin t) (Fin P) (Fin Q)

section MultiobjectiveBilevel

variable {U L ιF ιf ιU ιL : Type*} (M : MOBilevelProgram U L ιF ιf ιU ιL)

/-- Characterization of `M.moInducibleRegion` via constraints and Pareto efficiency. -/
theorem mem_moInducibleRegion_iff_constraints (x : U) (y : L) :
    (x, y) ∈ M.moInducibleRegion ↔
      (∀ p, M.upperCon p x y ≤ 0) ∧ (∀ q, M.lowerCon q x y ≤ 0) ∧
        ∀ y', (∀ q, M.lowerCon q x y' ≤ 0) → ¬ M.lowerObj x y' < M.lowerObj x y := by
  simp only [MOBilevelProgram.mem_moInducibleRegion_iff, MOBilevelProgram.mem_constraintSet_iff,
    MOBilevelProgram.mem_paretoReactionSet_iff, Multiobjective.isEfficient_iff,
    MOBilevelProgram.mem_lowerFeasibleSet_iff]
  tauto

/-- Scalar inducible-region recovery on singleton objective index types (`[Unique]`). -/
theorem mo_bilevel_inducible_iff_scalar [Unique ιF] [Unique ιf] (z : U × L) :
    z ∈ M.moInducibleRegion ↔ z ∈ M.toScalarBilevel.inducibleRegion :=
  M.mem_moInducibleRegion_iff_scalar z

/-- Scalar optimistic-optimality recovery on singleton objective index types. -/
theorem mo_bilevel_optimum_iff_scalar [Unique ιF] [Unique ιf] (z : U × L) :
    M.IsOptimisticMOOptimum z ↔ M.toScalarBilevel.IsOptimisticOptimum z :=
  M.isOptimisticMOOptimum_iff_scalar z

section SemiVectorial

variable [Fintype ιf] (i₀ : ιF)

/-- Fixed-weight semi-vectorial scalarization inclusion (`w > 0`). -/
theorem mo_weighted_lower_inducible_subset {w : ιf → ℝ} (hw : ∀ k, 0 < w k) :
    (M.weightedLowerBilevel i₀ w).inducibleRegion ⊆ M.moInducibleRegion :=
  M.weighted_inducibleRegion_subset_mo i₀ hw

/-- Fixed-weight semi-vectorial infimal objective bound (`w > 0`). -/
theorem mo_weighted_lower_inf_bound {w : ιf → ℝ} (hw : ∀ k, 0 < w k)
    (hne : (M.weightedLowerBilevel i₀ w).inducibleRegion.Nonempty)
    (hbdd : BddBelow ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion)) :
    sInf ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion) ≤
      sInf ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) ''
        (M.weightedLowerBilevel i₀ w).inducibleRegion) :=
  M.sInf_mo_le_sInf_weighted i₀ hw hne hbdd

/-- **Upper-augmented semi-vectorial scalarization**: promotes lower-level scalarization weights
`lam : ιf → ℝ` into the upper-level decision vector `(x, lam)` with positivity margin constraints
`ε - lam k ≤ 0` (`ε ≤ lam k`). -/
def upperAugmentedWeightedBilevel (ε : ℝ) :
    BilevelProgram (U × (ιf → ℝ)) L (ιU ⊕ ιf) ιL where
  upperObj := fun xlam y ↦ M.upperObj xlam.1 y i₀
  lowerObj := fun xlam y ↦ Multiobjective.weightedObj xlam.2 (M.lowerObj xlam.1) y
  upperCon := Sum.elim (fun p xlam y ↦ M.upperCon p xlam.1 y) (fun k xlam _ ↦ ε - xlam.2 k)
  lowerCon := fun q xlam y ↦ M.lowerCon q xlam.1 y

theorem upperAugmentedWeightedBilevel_def (ε : ℝ) :
    upperAugmentedWeightedBilevel M i₀ ε =
      { upperObj := fun xlam y ↦ M.upperObj xlam.1 y i₀
        lowerObj := fun xlam y ↦ Multiobjective.weightedObj xlam.2 (M.lowerObj xlam.1) y
        upperCon := Sum.elim (fun p xlam y ↦ M.upperCon p xlam.1 y) (fun k xlam _ ↦ ε - xlam.2 k)
        lowerCon := fun q xlam y ↦ M.lowerCon q xlam.1 y } := by rfl

@[simp] lemma upperAugmentedWeightedBilevel_upperObj (ε : ℝ) (xlam : U × (ιf → ℝ)) (y : L) :
    (upperAugmentedWeightedBilevel M i₀ ε).upperObj xlam y = M.upperObj xlam.1 y i₀ := by rfl
@[simp] lemma upperAugmentedWeightedBilevel_lowerObj (ε : ℝ) (xlam : U × (ιf → ℝ)) (y : L) :
    (upperAugmentedWeightedBilevel M i₀ ε).lowerObj xlam y =
      Multiobjective.weightedObj xlam.2 (M.lowerObj xlam.1) y := by rfl
@[simp] lemma upperAugmentedWeightedBilevel_upperCon_inl (ε : ℝ) (p : ιU)
    (xlam : U × (ιf → ℝ)) (y : L) :
    (upperAugmentedWeightedBilevel M i₀ ε).upperCon (.inl p) xlam y = M.upperCon p xlam.1 y := by
  rfl
@[simp] lemma upperAugmentedWeightedBilevel_upperCon_inr (ε : ℝ) (k : ιf)
    (xlam : U × (ιf → ℝ)) (y : L) :
    (upperAugmentedWeightedBilevel M i₀ ε).upperCon (.inr k) xlam y = ε - xlam.2 k := by rfl
@[simp] lemma upperAugmentedWeightedBilevel_lowerCon (ε : ℝ) (q : ιL)
    (xlam : U × (ιf → ℝ)) (y : L) :
    (upperAugmentedWeightedBilevel M i₀ ε).lowerCon q xlam y = M.lowerCon q xlam.1 y := by rfl

/-- Slice characterization of `upperAugmentedWeightedBilevel` via `M.weightedLowerBilevel`. -/
theorem mem_upperAugmentedWeighted_inducible_iff (ε : ℝ) (x : U) (lam : ιf → ℝ) (y : L) :
    ((x, lam), y) ∈ (upperAugmentedWeightedBilevel M i₀ ε).inducibleRegion ↔
      (∀ k, ε ≤ lam k) ∧ (x, y) ∈ (M.weightedLowerBilevel i₀ lam).inducibleRegion := by
  have hreac : (upperAugmentedWeightedBilevel M i₀ ε).reactionSet (x, lam) =
      (M.weightedLowerBilevel i₀ lam).reactionSet x := by
    ext y'; simp [BilevelProgram.mem_reactionSet_iff, BilevelProgram.mem_lowerFeasibleSet_iff]
  simp only [BilevelProgram.mem_inducibleRegion_iff, BilevelProgram.mem_constraintSet_iff,
    Sum.forall, upperAugmentedWeightedBilevel_upperCon_inl,
    upperAugmentedWeightedBilevel_upperCon_inr, upperAugmentedWeightedBilevel_lowerCon,
    MOBilevelProgram.weightedLowerBilevel_upperCon,
    MOBilevelProgram.weightedLowerBilevel_lowerCon, hreac, sub_nonpos]
  tauto

/-- For `0 < ε`, every inducible point `((x, lam), y)` of `upperAugmentedWeightedBilevel M i₀ ε`
projects to `(x, y) ∈ M.moInducibleRegion`. -/
theorem upperAugmentedWeighted_inducible_maps_to_mo {ε : ℝ} (hε : 0 < ε)
    {x : U} {lam : ιf → ℝ} {y : L}
    (hz : ((x, lam), y) ∈ (upperAugmentedWeightedBilevel M i₀ ε).inducibleRegion) :
    (x, y) ∈ M.moInducibleRegion := by
  rcases (mem_upperAugmentedWeighted_inducible_iff M i₀ ε x lam y).mp hz with ⟨hlam, hzW⟩
  exact M.weighted_inducibleRegion_subset_mo i₀ (fun k ↦ hε.trans_le (hlam k)) hzW

/-- Infimal objective bound for upper-augmented semi-vectorial scalarization (`0 < ε`). -/
theorem upperAugmentedWeighted_inf_bound {ε : ℝ} (hε : 0 < ε)
    (hne : (upperAugmentedWeightedBilevel M i₀ ε).inducibleRegion.Nonempty)
    (hbdd : BddBelow ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion)) :
    sInf ((fun z : U × L ↦ M.upperObj z.1 z.2 i₀) '' M.moInducibleRegion) ≤
      sInf ((fun z : (U × (ιf → ℝ)) × L ↦ M.upperObj z.1.1 z.2 i₀) ''
        (upperAugmentedWeightedBilevel M i₀ ε).inducibleRegion) := by
  refine csInf_le_csInf hbdd (hne.image _) ?_
  rintro _ ⟨⟨⟨x, lam⟩, y⟩, hz, rfl⟩
  exact ⟨(x, y), upperAugmentedWeighted_inducible_maps_to_mo M i₀ hε hz, rfl⟩

end SemiVectorial

end MultiobjectiveBilevel

/-! ### 3. Bilevel Optimization-Based Decomposition (BOBD) -/

/-- A Euclidean inequality-constrained single-level optimization problem on `ℝ^n` with `R`
inequality constraints, represented by canonical `Optimization.NonlinearProgram`. -/
abbrev EuclideanSingleLevelProgram (n R : ℕ) : Type :=
  Optimization.NonlinearProgram (Fin n → ℝ) Empty (Fin R)

section BOBD

section Partition

variable {ιV ιC : Type*} (S : Optimization.NonlinearProgram (ιV → ℝ) Empty ιC)
  (USet : ιV → Prop) (CPlusSet : ιC → Prop) [DecidablePred USet] [DecidablePred CPlusSet]

/-- Canonical BOBD decomposition induced by classifying variable indices via `USet : ιV → Prop`
and constraint indices via `CPlusSet : ιC → Prop` using `Equiv.sumCompl`. -/
def bobdOfPartition :
    BOBDProgram ιV ιC {v // USet v} {v // ¬ USet v} {r // CPlusSet r} {r // ¬ CPlusSet r} :=
  { single := S, varEquiv := Equiv.sumCompl USet, conEquiv := Equiv.sumCompl CPlusSet }

theorem bobdOfPartition_def :
    bobdOfPartition S USet CPlusSet =
      { single := S, varEquiv := Equiv.sumCompl USet, conEquiv := Equiv.sumCompl CPlusSet } := by
  rfl

@[simp] lemma bobdOfPartition_single : (bobdOfPartition S USet CPlusSet).single = S := by rfl
@[simp] lemma bobdOfPartition_varEquiv :
    (bobdOfPartition S USet CPlusSet).varEquiv = Equiv.sumCompl USet := by rfl
@[simp] lemma bobdOfPartition_conEquiv :
    (bobdOfPartition S USet CPlusSet).conEquiv = Equiv.sumCompl CPlusSet := by rfl

end Partition

/-- Disjoint cover identity (`u ∪ l = Set.univ`, `u ∩ l = ∅`) for `bobdOfPartition`. -/
theorem bobdOfPartition_set_partition {ιV : Type*} (USet : ιV → Prop) :
    {v | USet v} ∪ {v | ¬ USet v} = Set.univ ∧ {v | USet v} ∩ {v | ¬ USet v} = ∅ :=
  ⟨Set.union_compl_self {v | USet v}, Set.inter_compl_self {v | USet v}⟩

section BOBDEquivalence

variable {ιV ιC ιU ιL ιCPlus ιCMinus : Type*} (B : BOBDProgram ιV ιC ιU ιL ιCPlus ιCMinus)

/-- Inducible BOBD pairs `(u, l)` assemble via `B.sigma` into single-level feasible vectors. -/
theorem bobd_inducible_maps_to_singleLevel_feasible {u : ιU → ℝ} {l : ιL → ℝ}
    (h : (u, l) ∈ B.toBilevelProgram.inducibleRegion) :
    B.sigma u l ∈ B.single.feasibleSet :=
  B.sigma_mem_feasibleSet_of_mem_inducibleRegion h

/-- Under `B.UpperOnlyConstraints`, global minimizers `xStar ∈ B.single.feasibleSet` of
`B.single.obj` on `B.single.feasibleSet` project to optimistic bilevel optima of
`B.toBilevelProgram`. -/
theorem bobd_globalMin_implies_optimisticOptimum (huo : B.UpperOnlyConstraints)
    {xStar : ιV → ℝ} (hxFeas : xStar ∈ B.single.feasibleSet)
    (hmin : IsMinOn B.single.obj B.single.feasibleSet xStar) :
    B.toBilevelProgram.IsOptimisticOptimum (B.upperProj xStar, B.lowerProj xStar) :=
  B.isOptimisticOptimum_of_isGlobalMin huo hxFeas hmin

/-- Under `B.UpperOnlyConstraints` and lower-slice attainment, optimistic bilevel optimality of
`(uStar, lStar)` is equivalent to global optimality of `B.sigma uStar lStar` for `B.single`. -/
theorem bobd_optimisticOptimum_iff_globalMin_of_attained (huo : B.UpperOnlyConstraints)
    (hatt : ∀ u : ιU → ℝ, (∃ l : ιL → ℝ, B.sigma u l ∈ B.single.feasibleSet) →
      (B.toBilevelProgram.reactionSet u).Nonempty)
    (uStar : ιU → ℝ) (lStar : ιL → ℝ) :
    B.toBilevelProgram.IsOptimisticOptimum (uStar, lStar) ↔
      B.sigma uStar lStar ∈ B.single.feasibleSet ∧
        IsMinOn B.single.obj B.single.feasibleSet (B.sigma uStar lStar) :=
  B.isOptimisticOptimum_iff_isGlobalMin_of_attained huo hatt uStar lStar

/-- Under `B.UpperOnlyConstraints` and lower-slice attainment, the infimal objective values of
`B.single` and `B.toBilevelProgram` coincide. -/
theorem bobd_optimal_value_eq (huo : B.UpperOnlyConstraints)
    (hatt : ∀ u : ιU → ℝ, (∃ l : ιL → ℝ, B.sigma u l ∈ B.single.feasibleSet) →
      (B.toBilevelProgram.reactionSet u).Nonempty)
    (hne : B.single.feasibleSet.Nonempty)
    (hbdd : BddBelow (B.single.obj '' B.single.feasibleSet)) :
    sInf (B.single.obj '' B.single.feasibleSet) =
      sInf ((fun z : (ιU → ℝ) × (ιL → ℝ) ↦ B.toBilevelProgram.upperObj z.1 z.2) ''
        B.toBilevelProgram.inducibleRegion) :=
  B.sInf_single_eq_sInf_bilevel_of_attained huo hatt hne hbdd

/-- Best-candidate selection predicate for a hybrid BOBD solver over a finite sample set
`candidates`. -/
def IsBOBDSampledBest (candidates : Finset ((ιU → ℝ) × (ιL → ℝ)))
    (zBest : (ιU → ℝ) × (ιL → ℝ)) : Prop :=
  zBest ∈ candidates ∧
    ∀ z ∈ candidates, B.single.obj (B.sigma zBest.1 zBest.2) ≤ B.single.obj (B.sigma z.1 z.2)

theorem isBOBDSampledBest_def (candidates : Finset ((ιU → ℝ) × (ιL → ℝ)))
    (zBest : (ιU → ℝ) × (ιL → ℝ)) :
    IsBOBDSampledBest B candidates zBest = (zBest ∈ candidates ∧
      ∀ z ∈ candidates,
        B.single.obj (B.sigma zBest.1 zBest.2) ≤ B.single.obj (B.sigma z.1 z.2)) := by rfl

@[simp] lemma isBOBDSampledBest_iff {candidates : Finset ((ιU → ℝ) × (ιL → ℝ))}
    {zBest : (ιU → ℝ) × (ιL → ℝ)} :
    IsBOBDSampledBest B candidates zBest ↔ zBest ∈ candidates ∧
      ∀ z ∈ candidates,
        B.single.obj (B.sigma zBest.1 zBest.2) ≤ B.single.obj (B.sigma z.1 z.2) := by rfl

/-- Any nonempty finite candidate set admits an objective-minimizing sampled pair `zBest`. -/
theorem bobd_algo_exists_step4_best {candidates : Finset ((ιU → ℝ) × (ιL → ℝ))}
    (hcand_ne : candidates.Nonempty) :
    ∃ zBest, IsBOBDSampledBest B candidates zBest :=
  Finset.exists_min_image candidates (fun z ↦ B.single.obj (B.sigma z.1 z.2)) hcand_ne

/-- When all sampled candidates lie in the BOBD inducible region, any objective-minimizing sampled
pair `zBest` assembles to a feasible single-level point `B.sigma zBest.1 zBest.2`. -/
theorem bobd_algo_step4_feasible {candidates : Finset ((ιU → ℝ) × (ιL → ℝ))}
    (hcand_ind : ∀ z ∈ candidates, z ∈ B.toBilevelProgram.inducibleRegion)
    {zBest : (ιU → ℝ) × (ιL → ℝ)} (hbest : IsBOBDSampledBest B candidates zBest) :
    B.sigma zBest.1 zBest.2 ∈ B.single.feasibleSet :=
  B.sigma_mem_feasibleSet_of_mem_inducibleRegion (hcand_ind zBest hbest.1)

/-- Optimality of `zBest` across all inducible sampled pairs in `candidates`. -/
theorem bobd_algo_step4_best_among_sampled {candidates : Finset ((ιU → ℝ) × (ιL → ℝ))}
    (hcand_ind : ∀ z ∈ candidates, z ∈ B.toBilevelProgram.inducibleRegion)
    {zBest : (ιU → ℝ) × (ιL → ℝ)} (hbest : IsBOBDSampledBest B candidates zBest) :
    zBest ∈ B.toBilevelProgram.inducibleRegion ∧
      ∀ z ∈ candidates,
        B.toBilevelProgram.upperObj zBest.1 zBest.2 ≤ B.toBilevelProgram.upperObj z.1 z.2 :=
  ⟨hcand_ind zBest hbest.1, fun z hz ↦ by
    simpa [BOBDProgram.toBilevelProgram_upperObj] using hbest.2 z hz⟩

/-- Exact global recovery for hybrid BOBD sampling: when `B.UpperOnlyConstraints` holds, each
sampled `(u, l) ∈ candidates` pairs an upper-slice-feasible `u` with an exact lower-level response
`l ∈ B.toBilevelProgram.reactionSet u`, and `candidates` contains `(B.upperProj xStar, l)` for a
global minimizer `xStar ∈ B.single.feasibleSet` of `B.single`, any objective-minimizing sampled
pair `zBest` recovers a global minimizer `B.sigma zBest.1 zBest.2` of `B.single` and an optimistic
optimum of `B.toBilevelProgram`. -/
theorem bobd_algo_exact_recovery_when_sampled {candidates : Finset ((ιU → ℝ) × (ιL → ℝ))}
    (huo : B.UpperOnlyConstraints)
    (hcand : ∀ z ∈ candidates,
      (∃ l₀, B.sigma z.1 l₀ ∈ B.single.feasibleSet) ∧ z.2 ∈ B.toBilevelProgram.reactionSet z.1)
    {zBest : (ιU → ℝ) × (ιL → ℝ)} (hbest : IsBOBDSampledBest B candidates zBest)
    {xStar : ιV → ℝ} (hxFeas : xStar ∈ B.single.feasibleSet)
    (hmin : IsMinOn B.single.obj B.single.feasibleSet xStar)
    {l : ιL → ℝ} (hsamp : (B.upperProj xStar, l) ∈ candidates) :
    (B.sigma zBest.1 zBest.2 ∈ B.single.feasibleSet ∧
        IsMinOn B.single.obj B.single.feasibleSet (B.sigma zBest.1 zBest.2)) ∧
      B.toBilevelProgram.IsOptimisticOptimum zBest := by
  have huo' := B.upperOnlyConstraints_iff.mp huo
  have hmin' := isMinOn_iff.mp hmin
  have hind : ∀ z ∈ candidates, z ∈ B.toBilevelProgram.inducibleRegion := fun z hz ↦ by
    rcases hcand z hz with ⟨⟨l₀, hl₀⟩, hzΨ⟩
    have hl₀Φ := B.toBilevelProgram.mem_constraintSet_iff.mp
      ((B.sigma_mem_feasibleSet_iff z.1 l₀).mp hl₀)
    have hzΩ := B.toBilevelProgram.mem_lowerFeasibleSet_iff.mp
      (B.toBilevelProgram.mem_reactionSet_iff.mp hzΨ).1
    refine B.toBilevelProgram.mem_inducibleRegion_iff.mpr
      ⟨B.toBilevelProgram.mem_constraintSet_iff.mpr ⟨fun rP ↦ ?_, hzΩ⟩, hzΨ⟩
    simpa [BOBDProgram.toBilevelProgram_upperCon, huo' rP z.1 z.2 l₀] using hl₀Φ.1 rP
  have hxStar_eq : B.sigma (B.upperProj xStar) (B.lowerProj xStar) = xStar :=
    B.sigma_upperProj_lowerProj xStar
  have hxStar_lower :
      B.lowerProj xStar ∈ B.toBilevelProgram.lowerFeasibleSet (B.upperProj xStar) :=
    B.toBilevelProgram.mem_lowerFeasibleSet_iff.mpr (B.toBilevelProgram.mem_constraintSet_iff.mp
      ((B.sigma_mem_feasibleSet_iff _ _).mp (hxStar_eq.symm ▸ hxFeas))).2
  have hl_le : B.single.obj (B.sigma (B.upperProj xStar) l) ≤ B.single.obj xStar := by
    have h := (B.toBilevelProgram.mem_reactionSet_iff.mp (hcand _ hsamp).2).2 _ hxStar_lower
    simpa [BOBDProgram.toBilevelProgram_lowerObj, hxStar_eq] using h
  have hzFeas : B.sigma zBest.1 zBest.2 ∈ B.single.feasibleSet :=
    bobd_algo_step4_feasible B hind hbest
  have hglob : IsMinOn B.single.obj B.single.feasibleSet (B.sigma zBest.1 zBest.2) :=
    isMinOn_iff.mpr fun x' hx' ↦ ((hbest.2 _ hsamp).trans hl_le).trans (hmin' x' hx')
  refine ⟨⟨hzFeas, hglob⟩,
    B.toBilevelProgram.isOptimisticOptimum_iff.mpr ⟨hind zBest hbest.1, fun w hwI ↦ ?_⟩⟩
  simpa [BOBDProgram.toBilevelProgram_upperObj] using
    (isMinOn_iff.mp hglob) (B.sigma w.1 w.2)
      (B.sigma_mem_feasibleSet_of_mem_inducibleRegion hwI)

end BOBDEquivalence

/-- The 3-variable nonconvex problem `min x₁ - 2 x₂³ + 4 x₃` subject to `-x₁ - x₃ ≤ -5`,
`x₂² + x₃ ≤ 4`, and `0 ≤ x₁, x₂, x₃ ≤ 10`, decomposed via `bobdOfPartition` with `u = {x₂}`. -/
def bobdCubicExample :
    BOBDProgram (Fin 3) (Fin 8) {v : Fin 3 // v = 1} {v : Fin 3 // ¬ v = 1}
      {r : Fin 8 // r = 0 ∨ r = 1} {r : Fin 8 // ¬ (r = 0 ∨ r = 1)} :=
  bobdOfPartition
    ({ obj := fun x ↦ x 0 - 2 * (x 1) ^ 3 + 4 * x 2
       eqCon := Empty.elim
       ineqCon := fun r x ↦ match r with
         | 0 => x 1 | 1 => 10 - x 1 | 2 => x 0 + x 2 - 5 | 3 => 4 - (x 1) ^ 2 - x 2
         | 4 => x 0 | 5 => 10 - x 0 | 6 => x 2 | 7 => 10 - x 2 } :
      EuclideanSingleLevelProgram 3 8)
    (fun v ↦ v = 1) (fun r ↦ r = 0 ∨ r = 1)

/-- `bobdCubicExample` satisfies `UpperOnlyConstraints`, attains its global minimum `-11` at
`![5, 2, 0]`, and projects to an optimistic bilevel optimum. -/
theorem bobdCubicExample_globalMin_and_bilevel_optimum :
    let xStar : Fin 3 → ℝ := ![5, 2, 0]
    bobdCubicExample.UpperOnlyConstraints ∧ bobdCubicExample.single.obj xStar = -11 ∧
      (xStar ∈ bobdCubicExample.single.feasibleSet ∧
        IsMinOn bobdCubicExample.single.obj bobdCubicExample.single.feasibleSet xStar) ∧
      bobdCubicExample.toBilevelProgram.IsOptimisticOptimum
        (bobdCubicExample.upperProj xStar, bobdCubicExample.lowerProj xStar) := by
  intro xStar
  have huo : bobdCubicExample.UpperOnlyConstraints := by
    rw [BOBDProgram.upperOnlyConstraints_iff]; rintro ⟨r, hr⟩ u l₁ l₂
    rcases hr with rfl | rfl <;>
      simp [bobdCubicExample, BOBDProgram.sigma_apply, Equiv.sumCompl_apply_inl]
  have hval : bobdCubicExample.single.obj xStar = -11 := by norm_num [bobdCubicExample, xStar]
  have hfeas : xStar ∈ bobdCubicExample.single.feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
    refine ⟨fun i ↦ Empty.elim i, fun r ↦ ?_⟩
    fin_cases r <;> norm_num [bobdCubicExample, xStar]
  have hmin : IsMinOn bobdCubicExample.single.obj bobdCubicExample.single.feasibleSet xStar := by
    refine isMinOn_iff.mpr fun x hx ↦ ?_
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff] at hx
    have hc0 := hx.2 0; have hc2 := hx.2 2; have hc3 := hx.2 3; have hc6 := hx.2 6
    simp only [bobdCubicExample, bobdOfPartition_single] at hc0 hc2 hc3 hc6 ⊢
    have hx1_le : x 1 ≤ 2 := by nlinarith [sq_nonneg (x 1 - 2)]
    have hcube : (x 1) ^ 3 ≤ 8 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 1 + 1)]
    norm_num [xStar]; linarith
  exact ⟨huo, hval, ⟨hfeas, hmin⟩,
    bobd_globalMin_implies_optimisticOptimum bobdCubicExample huo hfeas hmin⟩

end BOBD

/-! ### 4. Neural Architecture Search (NAS) via Bilevel Optimization -/

/-- Bilevel formulation of Neural Architecture Search (NAS) with architecture search space
`archSpace`, feasible weight space `weightSpace`, validation loss `valLoss`, and training loss
`trainLoss`. -/
@[ext]
structure NASBilevelProblem (Arch Weight : Type*) where
  /-- Feasible architecture search space `𝒜`. -/
  archSpace : Set Arch
  /-- Feasible model weight space `𝒲`. -/
  weightSpace : Set Weight
  /-- Upper-level validation loss `ℒ_v(A, W)`. -/
  valLoss : Arch → Weight → ℝ
  /-- Lower-level training loss `ℒ_t(A, W)`. -/
  trainLoss : Arch → Weight → ℝ

section NAS

variable {Arch Weight : Type*} (P : NASBilevelProblem Arch Weight)

/-- Canonical unconstrained bilevel embedding of `P` on `↥P.archSpace × ↥P.weightSpace`. -/
def NASBilevelProblem.toBilevelProgram : BilevelProgram ↥P.archSpace ↥P.weightSpace Empty Empty :=
  { upperObj := fun A W ↦ P.valLoss A.1 W.1, lowerObj := fun A W ↦ P.trainLoss A.1 W.1,
    upperCon := Empty.elim, lowerCon := Empty.elim }

theorem NASBilevelProblem.toBilevelProgram_def :
    P.toBilevelProgram =
      { upperObj := fun A W ↦ P.valLoss A.1 W.1, lowerObj := fun A W ↦ P.trainLoss A.1 W.1,
        upperCon := Empty.elim, lowerCon := Empty.elim } := by rfl

@[simp] lemma NASBilevelProblem.toBilevelProgram_upperObj
    (A : ↥P.archSpace) (W : ↥P.weightSpace) :
    P.toBilevelProgram.upperObj A W = P.valLoss A.1 W.1 := by rfl
@[simp] lemma NASBilevelProblem.toBilevelProgram_lowerObj
    (A : ↥P.archSpace) (W : ↥P.weightSpace) :
    P.toBilevelProgram.lowerObj A W = P.trainLoss A.1 W.1 := by rfl
@[simp] lemma NASBilevelProblem.toBilevelProgram_lowerFeasibleSet (A : ↥P.archSpace) :
    P.toBilevelProgram.lowerFeasibleSet A = Set.univ := by
  ext W; simp [BilevelProgram.mem_lowerFeasibleSet_iff]
@[simp] lemma NASBilevelProblem.toBilevelProgram_constraintSet :
    P.toBilevelProgram.constraintSet = Set.univ := by
  ext z; simp [BilevelProgram.mem_constraintSet_iff]

/-- `W ∈ P.toBilevelProgram.reactionSet A` iff `W` minimizes training loss on `P.weightSpace`. -/
theorem NASBilevelProblem.mem_reactionSet_iff {A : ↥P.archSpace} {W : ↥P.weightSpace} :
    W ∈ P.toBilevelProgram.reactionSet A ↔
      ∀ W' ∈ P.weightSpace, P.trainLoss A.1 W.1 ≤ P.trainLoss A.1 W' := by
  simp [BilevelProgram.mem_reactionSet_iff, Subtype.forall]

/-- Under optimal trained weight existence for every `A ∈ P.archSpace`, the upper-level projection
of the NAS inducible region covers `P.archSpace` (`Prod.fst '' I = Set.univ`). -/
theorem nas_inducibleRegion_upperProj_eq_univ
    (hW : ∀ A : ↥P.archSpace, (P.toBilevelProgram.reactionSet A).Nonempty) :
    Prod.fst '' P.toBilevelProgram.inducibleRegion = Set.univ := by
  ext A; simp only [Set.mem_image, Set.mem_univ, iff_true, Prod.exists]
  obtain ⟨W, hWA⟩ := hW A
  exact ⟨A, W, by simp [BilevelProgram.mem_inducibleRegion_iff, hWA], rfl⟩

/-- Nonemptiness of `P.archSpace` and optimal trained weights ensure a nonempty inducible set. -/
theorem nas_inducibleRegion_nonempty (hA_ne : P.archSpace.Nonempty)
    (hW : ∀ A : ↥P.archSpace, (P.toBilevelProgram.reactionSet A).Nonempty) :
    P.toBilevelProgram.inducibleRegion.Nonempty := by
  obtain ⟨a, ha⟩ := hA_ne; obtain ⟨W, hWA⟩ := hW ⟨a, ha⟩
  exact ⟨(⟨a, ha⟩, W), by simp [BilevelProgram.mem_inducibleRegion_iff, hWA]⟩

/-- **Grid-search NAS optimality**: over a finite nonempty architecture space, an optimistic
trained-weight selector `Wstar` (`IsOptimisticChoiceFn`) attains an optimistic NAS optimum. -/
theorem nas_grid_search_exists_optimum_of_choiceFn
    (hA_fin : P.archSpace.Finite) (hA_ne : P.archSpace.Nonempty)
    {Wstar : ↥P.archSpace → ↥P.weightSpace}
    (hchoice : IsOptimisticChoiceFn P.toBilevelProgram Wstar)
    (hopt : ∀ A : ↥P.archSpace, (P.toBilevelProgram.optimisticChoice A).Nonempty) :
    ∃ A₀ : ↥P.archSpace, P.toBilevelProgram.IsOptimisticOptimum (A₀, Wstar A₀) := by
  have : Finite ↥P.archSpace := hA_fin.to_subtype
  obtain ⟨a₀, ha₀⟩ := hA_ne
  have hchoice' := isOptimisticChoiceFn_iff.mp hchoice
  obtain ⟨A₀, -, hmin⟩ := Set.exists_min_image Set.univ
    (fun A : ↥P.archSpace ↦ P.valLoss A.1 (Wstar A).1) Set.finite_univ ⟨⟨a₀, ha₀⟩, trivial⟩
  have hW₀ := (P.toBilevelProgram.mem_optimisticChoice_iff).mp (hchoice' A₀ (hopt A₀))
  refine ⟨A₀, P.toBilevelProgram.isOptimisticOptimum_iff.mpr
    ⟨by simp [BilevelProgram.mem_inducibleRegion_iff, hW₀.1], ?_⟩⟩
  rintro ⟨A, W⟩ hwI
  have hWA := (P.toBilevelProgram.mem_inducibleRegion_iff.mp hwI).2
  exact (hmin A trivial).trans
    (((P.toBilevelProgram.mem_optimisticChoice_iff).mp (hchoice' A (hopt A))).2 W hWA)

/-- **Grid-search NAS existence**: when `P.archSpace` is finite and nonempty and every
`A ∈ P.archSpace` has a nonempty optimistic trained-weight set, `P.toBilevelProgram` admits an
optimistic bilevel optimum. -/
theorem nas_grid_search_exists_optimum
    (hA_fin : P.archSpace.Finite) (hA_ne : P.archSpace.Nonempty)
    (hopt : ∀ A : ↥P.archSpace, (P.toBilevelProgram.optimisticChoice A).Nonempty) :
    ∃ z : ↥P.archSpace × ↥P.weightSpace, P.toBilevelProgram.IsOptimisticOptimum z := by
  let Wstar : ↥P.archSpace → ↥P.weightSpace := fun A ↦ (hopt A).some
  obtain ⟨A₀, hA₀⟩ := nas_grid_search_exists_optimum_of_choiceFn P hA_fin hA_ne
    (isOptimisticChoiceFn_iff.mpr fun A _ ↦ (hopt A).some_mem) hopt
  exact ⟨(A₀, Wstar A₀), hA₀⟩

/-- **Grid-search NAS existence on compact weight spaces**: if `P.archSpace` is finite and
nonempty, `P.weightSpace` is compact and nonempty, and `P.valLoss a`, `P.trainLoss a` are
continuous on `P.weightSpace` for each `a ∈ P.archSpace`, then `P.toBilevelProgram` admits an
optimistic bilevel optimum. -/
theorem nas_grid_search_exists_optimum_of_compact_weights [TopologicalSpace Weight]
    (hA_fin : P.archSpace.Finite) (hA_ne : P.archSpace.Nonempty)
    (hW_comp : IsCompact P.weightSpace) (hW_ne : P.weightSpace.Nonempty)
    (hval : ∀ a ∈ P.archSpace, ContinuousOn (P.valLoss a) P.weightSpace)
    (htrain : ∀ a ∈ P.archSpace, ContinuousOn (P.trainLoss a) P.weightSpace) :
    ∃ z : ↥P.archSpace × ↥P.weightSpace, P.toBilevelProgram.IsOptimisticOptimum z := by
  refine nas_grid_search_exists_optimum P hA_fin hA_ne fun A ↦ ?_
  have : CompactSpace ↥P.weightSpace := isCompact_iff_compactSpace.mp hW_comp
  obtain ⟨w₀, hw₀⟩ := hW_ne
  have hft : Continuous (fun W : ↥P.weightSpace ↦ P.trainLoss A.1 W.1) :=
    (htrain A.1 A.2).comp_continuous continuous_subtype_val fun W ↦ W.2
  have hfv : Continuous (fun W : ↥P.weightSpace ↦ P.valLoss A.1 W.1) :=
    (hval A.1 A.2).comp_continuous continuous_subtype_val fun W ↦ W.2
  obtain ⟨W₀, -, hW₀_min⟩ := isCompact_univ.exists_isMinOn ⟨⟨w₀, hw₀⟩, trivial⟩ hft.continuousOn
  have hΨ_ne : (P.toBilevelProgram.reactionSet A).Nonempty :=
    ⟨W₀, (P.mem_reactionSet_iff).mpr fun w hw ↦ (isMinOn_iff.mp hW₀_min) ⟨w, hw⟩ trivial⟩
  have hΨ_eq : P.toBilevelProgram.reactionSet A =
      ⋂ W' : ↥P.weightSpace,
        {W : ↥P.weightSpace | P.trainLoss A.1 W.1 ≤ P.trainLoss A.1 W'.1} := by
    ext W; simp [BilevelProgram.mem_reactionSet_iff]
  have hΨ_closed : IsClosed (P.toBilevelProgram.reactionSet A) :=
    hΨ_eq ▸ isClosed_iInter fun _ ↦ isClosed_le hft continuous_const
  obtain ⟨Wstar, hWstarΨ, hWstar_min⟩ :=
    hΨ_closed.isCompact.exists_isMinOn hΨ_ne hfv.continuousOn
  exact ⟨Wstar, (P.toBilevelProgram.mem_optimisticChoice_iff).mpr
    ⟨hWstarΨ, isMinOn_iff.mp hWstar_min⟩⟩

end NAS

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuity

/-- Concrete non-vacuity witness for `upperAugmentedWeighted_inducible_maps_to_mo` and
`upperAugmentedWeighted_inf_bound` on a 2-objective lower-level `EuclideanMOBilevelProgram`. -/
theorem nonvacuity_upperAugmentedWeighted_mo :
    ∃ (M : EuclideanMOBilevelProgram 1 1 1 2 1 2)
      (x : Fin 1 → ℝ) (lam : Fin 2 → ℝ) (y : Fin 1 → ℝ),
      ((x, lam), y) ∈ (upperAugmentedWeightedBilevel M 0 (1 / 2)).inducibleRegion ∧
      (x, y) ∈ M.moInducibleRegion ∧
      sInf ((fun z ↦ M.upperObj z.1 z.2 0) '' M.moInducibleRegion) ≤
        sInf ((fun z ↦ M.upperObj z.1.1 z.2 0) ''
          (upperAugmentedWeightedBilevel M 0 (1 / 2)).inducibleRegion) := by
  let M : EuclideanMOBilevelProgram 1 1 1 2 1 2 :=
    { upperObj := fun x y _ ↦ (x 0 - 1 / 2) ^ 2 + (y 0 - 1 / 3) ^ 2
      lowerObj := fun _ y k ↦ match k with | 0 => (y 0) ^ 2 | 1 => (y 0 - 1) ^ 2
      upperCon := fun _ x _ ↦ (x 0) ^ 2 - 1
      lowerCon := fun q _ y ↦ match q with | 0 => -y 0 | 1 => y 0 - 1 }
  let x : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  let y : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hz : ((x, lam), y) ∈ (upperAugmentedWeightedBilevel M 0 (1 / 2)).inducibleRegion := by
    rw [mem_upperAugmentedWeighted_inducible_iff]
    refine ⟨fun _ ↦ by norm_num [lam], ?_⟩
    rw [BilevelProgram.mem_inducibleRegion_iff,
      MOBilevelProgram.weightedLowerBilevel_constraintSet, MOBilevelProgram.mem_constraintSet_iff,
      BilevelProgram.mem_reactionSet_iff, MOBilevelProgram.weightedLowerBilevel_lowerFeasibleSet,
      MOBilevelProgram.mem_lowerFeasibleSet_iff]
    refine ⟨⟨fun _ ↦ by norm_num [M, x], fun q ↦ by fin_cases q <;> norm_num [M, y]⟩,
      fun q ↦ by fin_cases q <;> norm_num [M, y], fun z _ ↦ ?_⟩
    simp only [MOBilevelProgram.weightedLowerBilevel_lowerObj, Multiobjective.weightedObj_fin_two,
      M, lam, y]
    nlinarith [sq_nonneg (z 0 - 1 / 2)]
  have hε : (0 : ℝ) < 1 / 2 := by norm_num
  have hbdd : BddBelow ((fun z ↦ M.upperObj z.1 z.2 0) '' M.moInducibleRegion) := by
    refine ⟨0, ?_⟩; rintro _ ⟨⟨x', y'⟩, -, rfl⟩; dsimp [M]; positivity
  exact ⟨M, x, lam, y, hz, upperAugmentedWeighted_inducible_maps_to_mo M 0 hε hz,
    upperAugmentedWeighted_inf_bound M 0 hε ⟨((x, lam), y), hz⟩ hbdd⟩

/-- Concrete non-vacuity witness for `nas_grid_search_exists_optimum_of_compact_weights` on a
2-architecture quadratic training/validation NAS problem over `[-2, 2]`. -/
theorem nonvacuity_nas_grid_search_compact_weights :
    let P : NASBilevelProblem ℝ ℝ :=
      { archSpace := {(1 : ℝ), 2}, weightSpace := Set.Icc (-2 : ℝ) 2,
        valLoss := fun a w ↦ (w - 1) ^ 2 + (a - 1) ^ 2, trainLoss := fun a w ↦ (w - a) ^ 2 }
    ∃ z : ↥P.archSpace × ↥P.weightSpace, P.toBilevelProgram.IsOptimisticOptimum z := by
  intro P
  refine nas_grid_search_exists_optimum_of_compact_weights P
    (by simp [P]) ⟨1, by simp [P]⟩ isCompact_Icc (Set.nonempty_Icc.mpr (by norm_num))
    (fun a _ ↦ ?_) (fun a _ ↦ ?_)
  · exact (((continuous_id.sub continuous_const).pow 2).add continuous_const).continuousOn
  · exact ((continuous_id.sub continuous_const).pow 2).continuousOn

end NonVacuity

end

end Papers.arxiv_2511_03448
