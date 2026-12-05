module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Alfredo Marín, Justo
   Puerto, "Exact Matrix Seriation through Mathematical Optimization: Stress and
   Effectiveness-Based Models", arXiv:2506.19821, https://arxiv.org/abs/2506.19821. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19821.HomogeneityAndNorm
public import Papers.arxiv_2506_19821.PositionAssignmentL2
public import Papers.arxiv_2506_19821.StressAndEffectivenessHPM
public import Papers.arxiv_2506_19821.TailoredSeriationHPM

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Witnesses and Multi-Model Seriation Benchmark

Concrete witnesses and non-vacuity benchmarks on real matrix carriers for the formulations in
`heatmaps_arxiv.tex` (`arXiv:2506.19821`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Double-indexed entry stress (`eq:stress:lp`, L140–143)**:
  `literalEntryStress_perm_invariant`, `rowSwapStressMatrix`,
  `literalEntryStress_row_swap_counterexample`.
- **Reflexive vs. punctured von Neumann homogeneity (L163–168)**:
  `chessboardTwoMatrix`, `homogeneityMeasure_vonNeumann_chessboard_counterexample`.
- **Matrix range normalization (Section 2, L254)**:
  `signedRangeMatrix`, `paperNormalizeMatrix_counterexample`.
- **Flow conservation direction in Gavish–Graves constraints (`tsp:4a`–`tsp:4b`, L431–432)**:
  `literalGGFeasible_infeasible`.
- **Moore HPM diagonal factor and alternative quadratic form (`tsp:obj12`, L556–574)**:
  `mooreLiteralCounterMatrix`, `literalMooreHPMObjective_unfaithful`,
  `mooreAltCounterMatrix`, `altMooreHPMObjective_unfaithful`.
- **Measure of Effectiveness scaling (`eq:Mcornick`, L171–174, L585–590)**:
  `effectivenessCounterMatrix`, `literalMeasureOfEffectiveness_unfaithful`.
- **Cross-neighborhood auxiliary sign bounds (Section 3.4, L618–628)**:
  `crossSlackMatrix`, `crossSlackRowU`, `crossSlackColU`, `literalCrossTwoHPM_negative_slack`.
- **Gavish–Graves linear tailoring constraints (Section 3.5, L634–644)**:
  `literalTailoredConstraints_counterexamples`.
- **Joint multi-model benchmark**:
  `seriationBenchmarkMatrix`, `seriationBenchmarkMatrix_models_agreement`.
-/

public section

namespace Papers.arxiv_2506_19821

open Finset

/-! ### Shared finite-permutation and matrix evaluation helpers -/

private lemma perm_one_apply {n : ℕ} (k : Fin n) : (1 : Equiv.Perm (Fin n)) k = k := rfl

@[simp]
private lemma perm_symm_one_apply {n : ℕ} (k : Fin n) :
    (1 : Equiv.Perm (Fin n)).symm k = k := rfl

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i := by
  rintro ⟨v, hv⟩; interval_cases v <;> assumption

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  rintro ⟨v, hv⟩; interval_cases v <;> assumption

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩; interval_cases v <;> simp

private lemma fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩; interval_cases v <;> simp

private lemma perm_two_cases (σ : Equiv.Perm (Fin 2)) :
    (σ.symm 0 = 0 ∧ σ.symm 1 = 1) ∨ (σ.symm 0 = 1 ∧ σ.symm 1 = 0) := by
  have h01 : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
  rcases fin_two_cases (σ.symm 0) with h0 | h0 <;>
    rcases fin_two_cases (σ.symm 1) with h1 | h1 <;> simp_all

private lemma perm_three_cases (σ : Equiv.Perm (Fin 3)) :
    (σ.symm 0 = 0 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 2) ∨
      (σ.symm 0 = 0 ∧ σ.symm 1 = 2 ∧ σ.symm 2 = 1) ∨
      (σ.symm 0 = 1 ∧ σ.symm 1 = 0 ∧ σ.symm 2 = 2) ∨
      (σ.symm 0 = 1 ∧ σ.symm 1 = 2 ∧ σ.symm 2 = 0) ∨
      (σ.symm 0 = 2 ∧ σ.symm 1 = 0 ∧ σ.symm 2 = 1) ∨
      (σ.symm 0 = 2 ∧ σ.symm 1 = 1 ∧ σ.symm 2 = 0) := by
  have h01 : σ.symm 0 ≠ σ.symm 1 := σ.symm.injective.ne (by decide)
  have h12 : σ.symm 1 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
  have h02 : σ.symm 0 ≠ σ.symm 2 := σ.symm.injective.ne (by decide)
  rcases fin_three_cases (σ.symm 0) with h0 | h0 | h0 <;>
    rcases fin_three_cases (σ.symm 1) with h1 | h1 | h1 <;>
    rcases fin_three_cases (σ.symm 2) with h2 | h2 | h2 <;> simp_all

private lemma minEntry_eq_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (i₀ : Fin n) (j₀ : Fin m) {v : ℝ} (hv : A i₀ j₀ = v) (hle : ∀ i j, v ≤ A i j) :
    minEntry A = v := by
  refine le_antisymm ((minEntry_le (Fin.pos i₀) (Fin.pos j₀) A i₀ j₀).trans_eq hv) ?_
  rw [minEntry_def]; split_ifs with h
  · exact Finset.le_inf' _ _ fun ij _ ↦ hle ij.1 ij.2
  · exact absurd ⟨Fin.pos i₀, Fin.pos j₀⟩ h

private lemma maxEntry_eq_of_bounds {n m : ℕ} {A : Matrix (Fin n) (Fin m) ℝ}
    (i₀ : Fin n) (j₀ : Fin m) {v : ℝ} (hv : A i₀ j₀ = v) (hle : ∀ i j, A i j ≤ v) :
    maxEntry A = v := by
  refine le_antisymm ?_ (hv.symm.trans_le (le_maxEntry (Fin.pos i₀) (Fin.pos j₀) A i₀ j₀))
  rw [maxEntry_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun ij _ ↦ hle ij.1 ij.2
  · exact absurd ⟨Fin.pos i₀, Fin.pos j₀⟩ h

private lemma permHpmObjective_three_two (wR : Matrix (Fin 3) (Fin 3) ℝ)
    (wC : Matrix (Fin 2) (Fin 2) ℝ) (σr : Equiv.Perm (Fin 3)) (σc : Equiv.Perm (Fin 2)) :
    permHpmObjective wR wC σr σc =
      (wR (σr.symm 0) (σr.symm 1) + wR (σr.symm 1) (σr.symm 2)) +
        wC (σc.symm 0) (σc.symm 1) := by
  rw [permHpmObjective_def, Fin.sum_univ_two, Fin.sum_univ_one]; rfl

private lemma permHpmObjective_two_three (wR : Matrix (Fin 2) (Fin 2) ℝ)
    (wC : Matrix (Fin 3) (Fin 3) ℝ) (σr : Equiv.Perm (Fin 2)) (σc : Equiv.Perm (Fin 3)) :
    permHpmObjective wR wC σr σc =
      wR (σr.symm 0) (σr.symm 1) +
        (wC (σc.symm 0) (σc.symm 1) + wC (σc.symm 1) (σc.symm 2)) := by
  rw [permHpmObjective_def, Fin.sum_univ_one, Fin.sum_univ_two]; rfl

private lemma permHpmObjective_three_three (wR wC : Matrix (Fin 3) (Fin 3) ℝ)
    (σr σc : Equiv.Perm (Fin 3)) :
    permHpmObjective wR wC σr σc =
      (wR (σr.symm 0) (σr.symm 1) + wR (σr.symm 1) (σr.symm 2)) +
        (wC (σc.symm 0) (σc.symm 1) + wC (σc.symm 1) (σc.symm 2)) := by
  rw [permHpmObjective_def, Fin.sum_univ_two, Fin.sum_univ_two]; rfl

private lemma double_sum_ggAdjOfPerm_two_three (f : Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℝ)
    (σr : Equiv.Perm (Fin 2)) (σc : Equiv.Perm (Fin 3)) :
    (∑ i : Fin 2, ∑ k : Fin 2, ∑ j : Fin 3, ∑ l : Fin 3,
      f i k j l * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
      f (σr.symm 0) (σr.symm 1) (σc.symm 0) (σc.symm 1) +
        f (σr.symm 0) (σr.symm 1) (σc.symm 1) (σc.symm 2) := by
  have hin : ∀ i k : Fin 2,
      (∑ j : Fin 3, ∑ l : Fin 3, f i k j l * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
        (f i k (σc.symm 0) (σc.symm 1) + f i k (σc.symm 1) (σc.symm 2)) *
          ggAdjOfPerm σr i k := by
    intro i k
    have heq := sum_mul_ggAdjOfPerm_eq
      (Matrix.of fun j l ↦ f i k j l * ggAdjOfPerm σr i k) σc
    rw [Fin.sum_univ_two] at heq
    change (∑ j : Fin 3, ∑ l : Fin 3, f i k j l * ggAdjOfPerm σr i k * ggAdjOfPerm σc j l) =
      f i k (σc.symm 0) (σc.symm 1) * ggAdjOfPerm σr i k +
        f i k (σc.symm 1) (σc.symm 2) * ggAdjOfPerm σr i k at heq
    rw [heq, add_mul]
  simp_rw [hin]
  have hout := sum_mul_ggAdjOfPerm_eq
    (Matrix.of fun i k ↦ f i k (σc.symm 0) (σc.symm 1) + f i k (σc.symm 1) (σc.symm 2)) σr
  rw [Fin.sum_univ_one] at hout
  exact hout

/-! ### 1. Permutation invariance of double-indexed literal entry stress (`eq:stress:lp`) -/

private lemma literalEntryStress_eq_id {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) (i : Fin n) (j : Fin m) :
    literalEntryStress A N p σr σc i j =
      literalEntryStress A N p 1 1 (σr i) (σc j) := by
  classical
  rw [literalEntryStress_def, literalEntryStress_def]
  refine Finset.sum_bij (fun kl _ ↦ (σr kl.1, σc kl.2)) ?_ ?_ ?_ ?_
  · intro kl hkl; simp [(Finset.mem_filter.mp hkl).2]
  · intro a _ b _ hab
    exact Prod.ext (σr.injective (congrArg Prod.fst hab))
      (σc.injective (congrArg Prod.snd hab))
  · intro kl' hkl'
    have hm : kl' ∈ N (σr i, σc j) := by simpa using (Finset.mem_filter.mp hkl').2
    exact ⟨(σr.symm kl'.1, σc.symm kl'.2), by simp [hm], by simp⟩
  · intro _ _; simp

/-- Summing `literalEntryStress` over all row and column indices yields a quantity independent
of the permutations `(σr, σc)` for every matrix `A`, neighborhood family `N`, and exponent `p`. -/
theorem literalEntryStress_perm_invariant {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (N : Fin n × Fin m → Finset (Fin n × Fin m)) (p : ℝ)
    (σr : Equiv.Perm (Fin n)) (σc : Equiv.Perm (Fin m)) :
    (∑ i : Fin n, ∑ j : Fin m, literalEntryStress A N p σr σc i j) =
      ∑ i : Fin n, ∑ j : Fin m, literalEntryStress A N p 1 1 i j := by
  have hcongr : (∑ i : Fin n, ∑ j : Fin m, literalEntryStress A N p σr σc i j) =
      ∑ i : Fin n, ∑ j : Fin m, literalEntryStress A N p 1 1 (σr i) (σc j) :=
    Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ literalEntryStress_eq_id A N p σr σc i j
  rw [hcongr, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Finset.sum_bij (fun ij _ ↦ (σr ij.1, σc ij.2)) (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ hab ↦ Prod.ext (σr.injective (congrArg Prod.fst hab))
      (σc.injective (congrArg Prod.snd hab)))
    (fun kl _ ↦ ⟨(σr.symm kl.1, σc.symm kl.2), Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

/-- Binary `3 × 2` matrix with separated identical rows `[1, 1]`, `[0, 0]`, `[1, 1]`. -/
def rowSwapStressMatrix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0], ![1, 1]]

lemma rowSwapStressMatrix_def :
    rowSwapStressMatrix = Matrix.of ![![1, 1], ![0, 0], ![1, 1]] := by rfl

@[simp]
lemma rowSwapStressMatrix_apply (i : Fin 3) (j : Fin 2) :
    rowSwapStressMatrix i j = ![![1, 1], ![0, 0], ![1, 1]] i j := by rfl

/-- Swapping rows `1` and `2` of `rowSwapStressMatrix` strictly lowers `totalStress` from `8`
to the minimum value `4`, whereas the global sum of `literalEntryStress` stays constant at `8`. -/
theorem literalEntryStress_row_swap_counterexample :
    (∀ i : Fin 3, ∀ j : Fin 2, rowSwapStressMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      totalStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1
        (Equiv.swap 1 2) 1 = 4 ∧
      totalStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1 1 1 = 8 ∧
      IsOptimalStressSeriation rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1
        (Equiv.swap 1 2) 1 ∧
      (∑ i : Fin 3, ∑ j : Fin 2,
        literalEntryStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1
          (Equiv.swap 1 2) 1 i j) =
        ∑ i : Fin 3, ∑ j : Fin 2,
          literalEntryStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1 1 1 i j := by
  have hswap : totalStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1
      (Equiv.swap 1 2) 1 = 4 := by
    rw [totalStress_vonNeumann_eq_permHpmObjective _ zero_lt_one, permHpmObjective_three_two]
    have h0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
    have h2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
    rw [h0, h1, h2]; simp [vnRowWeight_apply, vnColWeight_apply, Fin.sum_univ_two]; norm_num
  have hid : totalStress rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1 1 1 = 8 := by
    rw [totalStress_vonNeumann_eq_permHpmObjective _ zero_lt_one, permHpmObjective_three_two]
    simp [vnRowWeight_apply, vnColWeight_apply, Fin.sum_univ_two]; norm_num
  refine ⟨?_, hswap, hid, ?_,
    literalEntryStress_perm_invariant rowSwapStressMatrix (vonNeumannNeighborhood 3 2) 1
      (Equiv.swap 1 2) 1⟩
  · refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> simp
  · rw [isOptimalStressSeriation_iff]; intro τr τc
    rw [hswap, totalStress_vonNeumann_eq_permHpmObjective _ zero_lt_one,
      permHpmObjective_three_two]
    have hc0 : vnColWeight rowSwapStressMatrix 1 (τc.symm 0) (τc.symm 1) = 0 := by
      rcases perm_two_cases τc with ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        rw [c0, c1] <;> simp [vnColWeight_apply]
    rw [hc0, add_zero]
    rcases perm_three_cases τr with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ |
      ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ <;> rw [r0, r1, r2] <;>
      simp [vnRowWeight_apply, Fin.sum_univ_two] <;> norm_num

/-! ### 2. Reflexive vs. punctured von Neumann homogeneity on the `2 × 2` chessboard -/

/-- Binary `2 × 2` alternating chessboard matrix `[[0, 1], [1, 0]]`. -/
def chessboardTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

lemma chessboardTwoMatrix_def : chessboardTwoMatrix = Matrix.of ![![0, 1], ![1, 0]] := by rfl

@[simp]
lemma chessboardTwoMatrix_apply (i j : Fin 2) :
    chessboardTwoMatrix i j = ![![0, 1], ![1, 0]] i j := by rfl

/-- On the `2 × 2` chessboard matrix, the reflexive von Neumann homogeneity measure equals
`2 / 3 < 1`, whereas the punctured von Neumann homogeneity measure achieves `1`. -/
theorem homogeneityMeasure_vonNeumann_chessboard_counterexample :
    (∀ i j : Fin 2, chessboardTwoMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      homogeneityMeasure chessboardTwoMatrix (vonNeumannNeighborhood 2 2) 1 = 2 / 3 ∧
      homogeneityMeasure chessboardTwoMatrix (vonNeumannNeighborhood 2 2) 1 < 1 ∧
      homogeneityMeasure chessboardTwoMatrix
        (punctureNeighborhood (vonNeumannNeighborhood 2 2)) 1 = 1 := by
  have hmem : ∀ i j : Fin 2, chessboardTwoMatrix i j ∈ Set.Icc (0 : ℝ) 1 := by
    refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> simp
  let S (k l : Fin 2) : Finset (Fin 2 × Fin 2) :=
    Finset.univ.filter fun q : Fin 2 × Fin 2 ↦
      |(q.1 : ℤ) - (k : ℤ)| + |(q.2 : ℤ) - (l : ℤ)| ≤ 1
  have hvn_eq : ∀ p : Fin 2 × Fin 2, vonNeumannNeighborhood 2 2 p = S p.1 p.2 := by
    intro p; ext q; simp [S, mem_vonNeumannNeighborhood_iff]
  have hrefl : homogeneityMeasure chessboardTwoMatrix (vonNeumannNeighborhood 2 2) 1 = 2 / 3 := by
    rw [homogeneityMeasure_def]; simp_rw [hvn_eq, Real.rpow_one]
    have hcell : ∀ (k l : Fin 2), (1 / ((S k l).card : ℝ)) *
        ∑ kl' ∈ S k l, |chessboardTwoMatrix k l - chessboardTwoMatrix kl'.1 kl'.2| = 2 / 3 := by
      refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_
      · have hs : S 0 0 = {(0, 0), (0, 1), (1, 0)} := by decide
        rw [hs]; norm_num [Finset.sum_insert]
      · have hs : S 0 1 = {(0, 0), (0, 1), (1, 1)} := by decide
        rw [hs]; norm_num [Finset.sum_insert]
      · have hs : S 1 0 = {(0, 0), (1, 0), (1, 1)} := by decide
        rw [hs]; norm_num [Finset.sum_insert]
      · have hs : S 1 1 = {(0, 1), (1, 0), (1, 1)} := by decide
        rw [hs]; norm_num [Finset.sum_insert]
    simp_rw [hcell]; norm_num [Fin.sum_univ_two]
  have hpunc : homogeneityMeasure chessboardTwoMatrix
      (punctureNeighborhood (vonNeumannNeighborhood 2 2)) 1 = 1 := by
    rw [homogeneityMeasure_punctureVN_eq_one_iff (by decide : 1 < 2 * 2)
      chessboardTwoMatrix zero_lt_one hmem]
    refine ⟨0, Or.inl rfl, ?_⟩
    refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> norm_num
  exact ⟨hmem, hrefl, by linarith, hpunc⟩

/-! ### 3. Range of Section 2 normalization on signed matrices -/

/-- Real `2 × 2` matrix with rows `[-1, 1]` and `[0, 1]`, minimum `-1`, and maximum `1`. -/
def signedRangeMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 1], ![0, 1]]

lemma signedRangeMatrix_def : signedRangeMatrix = Matrix.of ![![-1, 1], ![0, 1]] := by rfl

@[simp]
lemma signedRangeMatrix_apply (i j : Fin 2) :
    signedRangeMatrix i j = ![![-1, 1], ![0, 1]] i j := by rfl

/-- On `signedRangeMatrix`, dividing `(a_{ij} - a_{\min})` by `a_{\max}` yields entry `2 ∉ [0, 1]`
at `(0, 1)`, whereas `minmaxNormalizeMatrix` maps all entries into `[0, 1]`. -/
theorem paperNormalizeMatrix_counterexample :
    (∀ i j : Fin 2, signedRangeMatrix i j ∈ Set.Icc (-1 : ℝ) 1) ∧
      paperNormalizeMatrix signedRangeMatrix 0 1 = 2 ∧
      paperNormalizeMatrix signedRangeMatrix 0 1 ∉ Set.Icc (0 : ℝ) 1 ∧
      (∀ i j : Fin 2, minmaxNormalizeMatrix signedRangeMatrix i j ∈ Set.Icc (0 : ℝ) 1) := by
  have hmin : minEntry signedRangeMatrix = -1 := by
    refine minEntry_eq_of_bounds 0 0 (by simp) ?_
    refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> norm_num
  have hmax : maxEntry signedRangeMatrix = 1 := by
    refine maxEntry_eq_of_bounds 0 1 (by simp) ?_
    refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> norm_num
  have hval : paperNormalizeMatrix signedRangeMatrix 0 1 = 2 := by
    rw [paperNormalizeMatrix_apply, hmin, hmax]; norm_num
  refine ⟨?_, hval, ?_, fun i j ↦ minmaxNormalizeMatrix_mem_Icc signedRangeMatrix i j⟩
  · refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> norm_num
  · rw [hval, Set.mem_Icc]; norm_num

/-! ### 4. Infeasibility of literal Gavish–Graves flow conservation (`tsp:4a`–`tsp:4b`) -/

/-- For every dimension `2 ≤ n`, the literal Gavish–Graves system repeating the outgoing flow sum
on both sides has no feasible solution, whereas the repaired system is feasible. -/
theorem literalGGFeasible_infeasible {n : ℕ} (hn : 2 ≤ n) :
    (¬ ∃ z t g, IsLiteralGGFeasible n z t g) ∧ (∃ z t g, IsGGFeasible n z t g) := by
  refine ⟨fun ⟨z, t, g, hlit⟩ ↦ not_isLiteralGGFeasible_of_ne_one (by omega) z t g hlit,
    ⟨ggAdjOfPerm 1, ggLastOfPerm 1, ggFlowOfPerm 1, isGGFeasible_of_perm (by omega) 1⟩⟩

/-! ### 5. Literal and alternative Moore Hamiltonian path objectives (`tsp:obj12`, L573) -/

/-- Real `2 × 3` matrix with entries in `[0, 1]` separating true Moore stress optimality from
`literalMooreHPMObjective`. -/
noncomputable def mooreLiteralCounterMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 / 8, 1, 0], ![1, 1 / 8, 0]]

lemma mooreLiteralCounterMatrix_def :
    mooreLiteralCounterMatrix = Matrix.of ![![1 / 8, 1, 0], ![1, 1 / 8, 0]] := by rfl

@[simp]
lemma mooreLiteralCounterMatrix_apply (i : Fin 2) (j : Fin 3) :
    mooreLiteralCounterMatrix i j = ![![1 / 8, 1, 0], ![1, 1 / 8, 0]] i j := by rfl

private lemma mooreLiteralCounterMatrix_eval (σr : Equiv.Perm (Fin 2))
    (σc : Equiv.Perm (Fin 3)) :
    (totalStress mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1 σr σc = 23 / 2 ∧
      literalMooreHPMObjective mooreLiteralCounterMatrix 1
        (ggAdjOfPerm σr) (ggAdjOfPerm σc) = 83 / 8) ∨
    (totalStress mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1 σr σc = 25 / 2 ∧
      literalMooreHPMObjective mooreLiteralCounterMatrix 1
        (ggAdjOfPerm σr) (ggAdjOfPerm σc) = 41 / 4) := by
  have hts := totalStress_moore_eq mooreLiteralCounterMatrix zero_lt_one σr σc
  rw [hpmObjective_of_perm, permHpmObjective_two_three,
    double_sum_ggAdjOfPerm_two_three] at hts
  have hlit := totalStress_moore_eq_literal_add_diag mooreLiteralCounterMatrix zero_lt_one σr σc
  rw [double_sum_ggAdjOfPerm_two_three] at hlit
  rcases perm_two_cases σr with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
    (rcases perm_three_cases σc with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ |
        ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;>
      (rw [r0, r1, c0, c1, c2] at hts hlit;
        simp only [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
          mooreLiteralCounterMatrix_apply, Real.rpow_one, Fin.sum_univ_two, Fin.sum_univ_three]
          at hts hlit;
        norm_num at hts hlit;
        first | (left; exact ⟨hts, by linarith⟩) | (right; exact ⟨hts, by linarith⟩)))

/-- On `mooreLiteralCounterMatrix`, `(1, 1)` is optimal for `mooreNeighborhood 2 3` (`p = 1`)
while `(1, Equiv.swap 1 2)` is not, yet `(1, Equiv.swap 1 2)` globally minimizes
`literalMooreHPMObjective` over `IsHPMFeasible` and strictly beats `(1, 1)`. -/
theorem literalMooreHPMObjective_unfaithful :
    (∀ i : Fin 2, ∀ j : Fin 3, mooreLiteralCounterMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      IsOptimalStressSeriation mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1 1 1 ∧
      ¬ IsOptimalStressSeriation mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1
          1 (Equiv.swap 1 2) ∧
      literalMooreHPMObjective mooreLiteralCounterMatrix 1
          (ggAdjOfPerm 1) (ggAdjOfPerm (Equiv.swap 1 2)) <
        literalMooreHPMObjective mooreLiteralCounterMatrix 1
          (ggAdjOfPerm 1) (ggAdjOfPerm 1) ∧
      (∀ zR tR gR zC tC gC, IsHPMFeasible zR tR gR zC tC gC →
        literalMooreHPMObjective mooreLiteralCounterMatrix 1
            (ggAdjOfPerm 1) (ggAdjOfPerm (Equiv.swap 1 2)) ≤
          literalMooreHPMObjective mooreLiteralCounterMatrix 1 zR zC) := by
  have hid_ts : totalStress mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1 1 1 = 23 / 2 := by
    rw [totalStress_moore_eq _ zero_lt_one, hpmObjective_of_perm, permHpmObjective_two_three,
      double_sum_ggAdjOfPerm_two_three]
    simp [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hsw_ts : totalStress mooreLiteralCounterMatrix (mooreNeighborhood 2 3) 1
      1 (Equiv.swap 1 2) = 25 / 2 := by
    rw [totalStress_moore_eq _ zero_lt_one, hpmObjective_of_perm, permHpmObjective_two_three,
      double_sum_ggAdjOfPerm_two_three]
    have h0 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 := by decide
    have h1 : (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 := by decide
    have h2 : (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
    rw [h0, h1, h2]
    simp [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hid_lit : literalMooreHPMObjective mooreLiteralCounterMatrix 1
      (ggAdjOfPerm 1) (ggAdjOfPerm 1) = 83 / 8 := by
    rcases mooreLiteralCounterMatrix_eval 1 1 with ⟨_, hl⟩ | ⟨ht, _⟩ <;> linarith
  have hsw_lit : literalMooreHPMObjective mooreLiteralCounterMatrix 1
      (ggAdjOfPerm 1) (ggAdjOfPerm (Equiv.swap 1 2)) = 41 / 4 := by
    rcases mooreLiteralCounterMatrix_eval 1 (Equiv.swap 1 2) with ⟨ht, _⟩ | ⟨_, hl⟩ <;> linarith
  refine ⟨?_, ?_, ?_, by linarith, ?_⟩
  · refine forall_fin_two ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> norm_num
  · rw [isOptimalStressSeriation_iff]; intro τr τc
    rcases mooreLiteralCounterMatrix_eval τr τc with ⟨ht, _⟩ | ⟨ht, _⟩ <;> linarith
  · rw [isOptimalStressSeriation_iff]; intro hopt; linarith [hopt 1 1]
  · intro zR tR gR zC tC gC hfeas
    rw [isHPMFeasible_iff_exists_perm (by decide) (by decide)] at hfeas
    obtain ⟨⟨τr, rfl, -, -⟩, ⟨τc, rfl, -, -⟩⟩ := hfeas
    rcases mooreLiteralCounterMatrix_eval τr τc with ⟨_, hl⟩ | ⟨_, hl⟩ <;> linarith

/-- Real `2 × 3` matrix with entries in `[0, 1]` separating true Moore stress optimality from
`altMooreHPMObjective`. -/
noncomputable def mooreAltCounterMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![1 / 8, 1 / 8, 1 / 8], ![1 / 2, 0, 1]]

lemma mooreAltCounterMatrix_def :
    mooreAltCounterMatrix = Matrix.of ![![1 / 8, 1 / 8, 1 / 8], ![1 / 2, 0, 1]] := by rfl

@[simp]
lemma mooreAltCounterMatrix_apply (i : Fin 2) (j : Fin 3) :
    mooreAltCounterMatrix i j = ![![1 / 8, 1 / 8, 1 / 8], ![1 / 2, 0, 1]] i j := by rfl

private lemma altMooreHPMObjective_two_three (A : Matrix (Fin 2) (Fin 3) ℝ)
    (σr : Equiv.Perm (Fin 2)) (σc : Equiv.Perm (Fin 3)) :
    altMooreHPMObjective A 1 (ggAdjOfPerm σr) (ggAdjOfPerm σc) =
      (|A (σr.symm 0) (σc.symm 0) - A (σr.symm 1) (σc.symm 1)| +
        |A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 0)| +
        |A (σr.symm 0) (σc.symm 0) - A (σr.symm 0) (σc.symm 1)| +
        |A (σr.symm 0) (σc.symm 0) - A (σr.symm 1) (σc.symm 0)|) +
      (|A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 2)| +
        |A (σr.symm 0) (σc.symm 2) - A (σr.symm 1) (σc.symm 1)| +
        |A (σr.symm 0) (σc.symm 1) - A (σr.symm 0) (σc.symm 2)| +
        |A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 1)|) := by
  rw [altMooreHPMObjective_of_perm, Fin.sum_univ_one, Fin.sum_univ_two]
  change (|A (σr.symm 0) (σc.symm 0) - A (σr.symm 1) (σc.symm 1)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 0)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 0) - A (σr.symm 0) (σc.symm 1)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 0) - A (σr.symm 1) (σc.symm 0)| ^ (1 : ℝ)) +
    (|A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 2)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 2) - A (σr.symm 1) (σc.symm 1)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 1) - A (σr.symm 0) (σc.symm 2)| ^ (1 : ℝ) +
      |A (σr.symm 0) (σc.symm 1) - A (σr.symm 1) (σc.symm 1)| ^ (1 : ℝ)) = _
  simp only [Real.rpow_one]

private lemma mooreAltCounterMatrix_bounds (σr : Equiv.Perm (Fin 2))
    (σc : Equiv.Perm (Fin 3)) :
    33 / 4 ≤ totalStress mooreAltCounterMatrix (mooreNeighborhood 2 3) 1 σr σc ∧
      2 ≤ altMooreHPMObjective mooreAltCounterMatrix 1 (ggAdjOfPerm σr) (ggAdjOfPerm σc) := by
  rw [totalStress_moore_eq _ zero_lt_one, hpmObjective_of_perm, permHpmObjective_two_three,
    double_sum_ggAdjOfPerm_two_three, altMooreHPMObjective_two_three]
  rcases perm_two_cases σr with ⟨r0, r1⟩ | ⟨r0, r1⟩ <;>
    (rcases perm_three_cases σc with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ |
        ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;>
      (rw [r0, r1, c0, c1, c2];
        simp [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
          Fin.sum_univ_two, Fin.sum_univ_three]; norm_num))

/-- On `mooreAltCounterMatrix`, `(1, Equiv.swap 0 1)` is optimal for `mooreNeighborhood 2 3`
(`p = 1`) while `(1, 1)` is not, yet `(1, 1)` globally minimizes `altMooreHPMObjective` over
`IsHPMFeasible` and strictly beats `(1, Equiv.swap 0 1)`. -/
theorem altMooreHPMObjective_unfaithful :
    (∀ i : Fin 2, ∀ j : Fin 3, mooreAltCounterMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      IsOptimalStressSeriation mooreAltCounterMatrix (mooreNeighborhood 2 3) 1
        1 (Equiv.swap 0 1) ∧
      ¬ IsOptimalStressSeriation mooreAltCounterMatrix (mooreNeighborhood 2 3) 1 1 1 ∧
      altMooreHPMObjective mooreAltCounterMatrix 1
          (ggAdjOfPerm 1) (ggAdjOfPerm 1) <
        altMooreHPMObjective mooreAltCounterMatrix 1
          (ggAdjOfPerm 1) (ggAdjOfPerm (Equiv.swap 0 1)) ∧
      (∀ zR tR gR zC tC gC, IsHPMFeasible zR tR gR zC tC gC →
        altMooreHPMObjective mooreAltCounterMatrix 1 (ggAdjOfPerm 1) (ggAdjOfPerm 1) ≤
          altMooreHPMObjective mooreAltCounterMatrix 1 zR zC) := by
  have h0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  have hsw_ts : totalStress mooreAltCounterMatrix (mooreNeighborhood 2 3) 1
      1 (Equiv.swap 0 1) = 33 / 4 := by
    rw [totalStress_moore_eq _ zero_lt_one, hpmObjective_of_perm, permHpmObjective_two_three,
      double_sum_ggAdjOfPerm_two_three, h0, h1, h2]
    simp [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hid_ts : totalStress mooreAltCounterMatrix (mooreNeighborhood 2 3) 1 1 1 = 35 / 4 := by
    rw [totalStress_moore_eq _ zero_lt_one, hpmObjective_of_perm, permHpmObjective_two_three,
      double_sum_ggAdjOfPerm_two_three]
    simp [vnRowWeight_apply, vnColWeight_apply, mooreDiagWeight_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  have hid_alt : altMooreHPMObjective mooreAltCounterMatrix 1
      (ggAdjOfPerm 1) (ggAdjOfPerm 1) = 2 := by
    rw [altMooreHPMObjective_two_three]; simp; norm_num
  have hsw_alt : altMooreHPMObjective mooreAltCounterMatrix 1
      (ggAdjOfPerm 1) (ggAdjOfPerm (Equiv.swap 0 1)) = 9 / 4 := by
    rw [altMooreHPMObjective_two_three, h0, h1, h2]; simp; norm_num
  refine ⟨?_, ?_, ?_, by linarith, ?_⟩
  · refine forall_fin_two ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> norm_num
  · rw [isOptimalStressSeriation_iff]; intro τr τc
    linarith [(mooreAltCounterMatrix_bounds τr τc).1]
  · rw [isOptimalStressSeriation_iff]; intro hopt; linarith [hopt 1 (Equiv.swap 0 1)]
  · intro zR tR gR zC tC gC hfeas
    rw [isHPMFeasible_iff_exists_perm (by decide) (by decide)] at hfeas
    obtain ⟨⟨τr, rfl, -, -⟩, ⟨τc, rfl, -, -⟩⟩ := hfeas
    linarith [(mooreAltCounterMatrix_bounds τr τc).2]

/-! ### 6. Asymmetric `1 / 2` factor in `literalMeasureOfEffectiveness` (`eq:Mcornick`) -/

/-- Non-symmetric `3 × 3` matrix with entries in `[0, 1]` separating coordinated
`literalMeasureOfEffectiveness` maximization from `meRowWeight`/`meColWeight` HPM optimality. -/
noncomputable def effectivenessCounterMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 3 / 4, 0], ![0, 0, 0], ![0, 1 / 2, 1]]

lemma effectivenessCounterMatrix_def :
    effectivenessCounterMatrix =
      Matrix.of ![![1, 3 / 4, 0], ![0, 0, 0], ![0, 1 / 2, 1]] := by rfl

@[simp]
lemma effectivenessCounterMatrix_apply (i j : Fin 3) :
    effectivenessCounterMatrix i j =
      ![![1, 3 / 4, 0], ![0, 0, 0], ![0, 1 / 2, 1]] i j := by rfl

private lemma literalMeasureOfEffectiveness_three_eq (A : Matrix (Fin 3) (Fin 3) ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    literalMeasureOfEffectiveness (reorderMatrix A σ σ) =
      2 * (meRowWeight A (σ.symm 0) (σ.symm 1) + meRowWeight A (σ.symm 1) (σ.symm 2)) +
        (meColWeight A (σ.symm 0) (σ.symm 1) + meColWeight A (σ.symm 1) (σ.symm 2)) := by
  set B := reorderMatrix A σ σ
  have hdiff : literalMeasureOfEffectiveness B - measureOfEffectiveness B =
      (1 / 2 : ℝ) * ∑ k : Fin 3, ∑ l : Fin 3,
        B k l * (entryOrZero B ((k : ℤ) + 1) l + entryOrZero B ((k : ℤ) - 1) l) := by
    rw [literalMeasureOfEffectiveness_def, measureOfEffectiveness_def]; ring
  have hvert : (∑ k : Fin 3, ∑ l : Fin 3,
      B k l * (entryOrZero B ((k : ℤ) + 1) l + entryOrZero B ((k : ℤ) - 1) l)) =
      2 * (meRowWeight A (σ.symm 0) (σ.symm 1) + meRowWeight A (σ.symm 1) (σ.symm 2)) := by
    have h0m : entryOrZero B (-1) = fun _ ↦ 0 := by ext l; rw [entryOrZero_def]; simp
    have h3p : entryOrZero B 3 = fun _ ↦ 0 := by ext l; rw [entryOrZero_def]; simp
    have h1 : ∀ l : Fin 3, entryOrZero B 0 (l : ℤ) = B 0 l := fun l ↦ entryOrZero_fin B 0 l
    have h2 : ∀ l : Fin 3, entryOrZero B 1 (l : ℤ) = B 1 l := fun l ↦ entryOrZero_fin B 1 l
    have h3 : ∀ l : Fin 3, entryOrZero B 2 (l : ℤ) = B 2 l := fun l ↦ entryOrZero_fin B 2 l
    rw [Fin.sum_univ_three, meRowWeight_apply, meRowWeight_apply]
    norm_num [h0m, h3p, h1, h2, h3]
    simp only [B, reorderMatrix_apply]
    have hbij : ∀ i k : Fin 3,
        (∑ j : Fin 3, A i j * A k j) = ∑ l : Fin 3, A i (σ.symm l) * A k (σ.symm l) :=
      fun i k ↦ (Equiv.sum_comp σ.symm fun j ↦ A i j * A k j).symm
    rw [hbij, hbij]; simp only [Fin.sum_univ_three]; ring
  have hme := measureOfEffectiveness_reorderMatrix_eq_permHpmObjective A σ σ
  rw [permHpmObjective_three_three] at hme
  linarith

/-- On `effectivenessCounterMatrix`, the identity permutation maximizes coordinated
`measureOfEffectiveness` and `coordHpmObjective` (`5 / 4 > 9 / 8`), whereas `Equiv.swap 0 1`
globally maximizes coordinated `literalMeasureOfEffectiveness` (`3 / 2 > 5 / 4`). -/
theorem literalMeasureOfEffectiveness_unfaithful :
    (∀ i j : Fin 3, effectivenessCounterMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      IsOptimalCoordEffectivenessSeriation effectivenessCounterMatrix 1 ∧
      (∀ z t g, IsCoordHPMFeasible 3 z t g →
        coordHpmObjective (meRowWeight effectivenessCounterMatrix)
            (meColWeight effectivenessCounterMatrix) z ≤
          coordHpmObjective (meRowWeight effectivenessCounterMatrix)
            (meColWeight effectivenessCounterMatrix) (ggAdjOfPerm 1)) ∧
      hpmObjective (meRowWeight effectivenessCounterMatrix)
          (meColWeight effectivenessCounterMatrix)
          (ggAdjOfPerm (Equiv.swap 0 1)) (ggAdjOfPerm (Equiv.swap 0 1)) <
        hpmObjective (meRowWeight effectivenessCounterMatrix)
          (meColWeight effectivenessCounterMatrix) (ggAdjOfPerm 1) (ggAdjOfPerm 1) ∧
      literalMeasureOfEffectiveness (reorderMatrix effectivenessCounterMatrix 1 1) <
        literalMeasureOfEffectiveness
          (reorderMatrix effectivenessCounterMatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) ∧
      (∀ τ : Equiv.Perm (Fin 3),
        literalMeasureOfEffectiveness (reorderMatrix effectivenessCounterMatrix τ τ) ≤
          literalMeasureOfEffectiveness
            (reorderMatrix effectivenessCounterMatrix (Equiv.swap 0 1) (Equiv.swap 0 1))) := by
  have h0 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  have hbounds : ∀ τ : Equiv.Perm (Fin 3),
      permHpmObjective (meRowWeight effectivenessCounterMatrix)
        (meColWeight effectivenessCounterMatrix) τ τ ≤ 5 / 4 ∧
      literalMeasureOfEffectiveness (reorderMatrix effectivenessCounterMatrix τ τ) ≤ 3 / 2 := by
    intro τ
    rw [permHpmObjective_three_three, literalMeasureOfEffectiveness_three_eq]
    rcases perm_three_cases τ with ⟨t0, t1, t2⟩ | ⟨t0, t1, t2⟩ | ⟨t0, t1, t2⟩ |
      ⟨t0, t1, t2⟩ | ⟨t0, t1, t2⟩ | ⟨t0, t1, t2⟩ <;> rw [t0, t1, t2] <;>
      simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three] <;> norm_num
  have hid_hpm : hpmObjective (meRowWeight effectivenessCounterMatrix)
      (meColWeight effectivenessCounterMatrix) (ggAdjOfPerm 1) (ggAdjOfPerm 1) = 5 / 4 := by
    rw [hpmObjective_of_perm, permHpmObjective_three_three]
    simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three]; norm_num
  have hsw_hpm : hpmObjective (meRowWeight effectivenessCounterMatrix)
      (meColWeight effectivenessCounterMatrix)
      (ggAdjOfPerm (Equiv.swap 0 1)) (ggAdjOfPerm (Equiv.swap 0 1)) = 9 / 8 := by
    rw [hpmObjective_of_perm, permHpmObjective_three_three, h0, h1, h2]
    simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three]; norm_num
  have hid_lit : literalMeasureOfEffectiveness
      (reorderMatrix effectivenessCounterMatrix 1 1) = 5 / 4 := by
    rw [literalMeasureOfEffectiveness_three_eq]
    simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three]; norm_num
  have hsw_lit : literalMeasureOfEffectiveness
      (reorderMatrix effectivenessCounterMatrix (Equiv.swap 0 1) (Equiv.swap 0 1)) = 3 / 2 := by
    rw [literalMeasureOfEffectiveness_three_eq, h0, h1, h2]
    simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three]; norm_num
  have hopt_coord : IsOptimalCoordEffectivenessSeriation effectivenessCounterMatrix 1 := by
    rw [isOptimalCoordEffectivenessSeriation_iff]; intro τ
    rw [measureOfEffectiveness_reorderMatrix_eq_permHpmObjective,
      measureOfEffectiveness_reorderMatrix_eq_hpmObjective, hid_hpm]
    exact (hbounds τ).1
  refine ⟨?_, hopt_coord,
    ((isOptimalCoordEffectivenessSeriation_iff_coordHPM (by decide)
      effectivenessCounterMatrix 1).mp hopt_coord).2,
    by linarith, by linarith, fun τ ↦ by linarith [(hbounds τ).2]⟩
  refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> norm_num

/-! ### 7. Negative terminal slack in literal cross-neighborhood HPM constraints (Section 3.4) -/

/-- Binary `3 × 2` matrix with `1` at `(0, 0)` and `0` elsewhere, witnessing negative terminal
slack when nonnegativity of `u^R` and `u^C` is omitted. -/
def crossSlackMatrix : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]

lemma crossSlackMatrix_def : crossSlackMatrix = Matrix.of ![![1, 0], ![0, 0], ![0, 0]] := by rfl

@[simp]
lemma crossSlackMatrix_apply (i : Fin 3) (j : Fin 2) :
    crossSlackMatrix i j = ![![1, 0], ![0, 0], ![0, 0]] i j := by rfl

/-- Row auxiliary vector setting `u^R_2 = -crossDeltaRow crossSlackMatrix 1 2` at the terminal
vertex of the identity path. -/
noncomputable def crossSlackRowU : Fin 3 → ℝ := ![2, 0, -crossDeltaRow crossSlackMatrix 1 2]

lemma crossSlackRowU_def : crossSlackRowU = ![2, 0, -crossDeltaRow crossSlackMatrix 1 2] := by rfl

@[simp]
lemma crossSlackRowU_apply (r : Fin 3) :
    crossSlackRowU r = (![2, 0, -crossDeltaRow crossSlackMatrix 1 2] : Fin 3 → ℝ) r := by rfl

/-- Column auxiliary vector setting `u^C_1 = -crossDeltaCol crossSlackMatrix 1 1` at the terminal
column vertex of the identity path. -/
noncomputable def crossSlackColU : Fin 2 → ℝ := ![0, -crossDeltaCol crossSlackMatrix 1 1]

lemma crossSlackColU_def : crossSlackColU = ![0, -crossDeltaCol crossSlackMatrix 1 1] := by rfl

@[simp]
lemma crossSlackColU_apply (j : Fin 2) :
    crossSlackColU j = (![0, -crossDeltaCol crossSlackMatrix 1 1] : Fin 2 → ℝ) j := by rfl

/-- Without `0 ≤ u^R_r` and `0 ≤ u^C_j`, setting `u^R_2 = -Δ^N_2 = -2 < 0` and
`u^C_1 = -Δ^M_1 = -2 < 0` satisfies `IsLiteralCrossTwoHPMConstraints` while reducing
`crossTwoHPMObjective` to `2 < 6 = minStress = totalStress`. -/
theorem literalCrossTwoHPM_negative_slack :
    (∀ i : Fin 3, ∀ j : Fin 2, crossSlackMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      crossSlackRowU 2 = -crossDeltaRow crossSlackMatrix 1 2 ∧
      crossSlackRowU 2 < 0 ∧
      IsLiteralCrossTwoHPMConstraints crossSlackMatrix 1
        (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1) crossSlackRowU
        (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1) crossSlackColU ∧
      crossTwoHPMObjective crossSlackMatrix 1
          (ggAdjOfPerm 1) crossSlackRowU (ggAdjOfPerm 1) crossSlackColU <
        totalStress crossSlackMatrix (crossTwoNeighborhood 3 2) 1 1 1 ∧
      crossTwoHPMObjective crossSlackMatrix 1
          (ggAdjOfPerm 1) crossSlackRowU (ggAdjOfPerm 1) crossSlackColU <
        minStress crossSlackMatrix (crossTwoNeighborhood 3 2) 1 := by
  have hΔR_le : ∀ r : Fin 3, crossDeltaRow crossSlackMatrix 1 r ≤ 2 := fun r ↦
    (crossDeltaRow_le_iff _ _ _ _).mpr <| by
      revert r; refine forall_fin_three ?_ ?_ ?_ <;>
        refine forall_fin_three ?_ ?_ ?_ <;> simp [crossRowWeight_apply, Fin.sum_univ_two]
  have hΔR : ∀ r : Fin 3, crossDeltaRow crossSlackMatrix 1 r = 2 := by
    have h01 : crossRowWeight crossSlackMatrix 1 0 1 = 2 := by
      simp [crossRowWeight_apply, Fin.sum_univ_two]
    have h10 : crossRowWeight crossSlackMatrix 1 1 0 = 2 := by
      simp [crossRowWeight_apply, Fin.sum_univ_two]
    have h20 : crossRowWeight crossSlackMatrix 1 2 0 = 2 := by
      simp [crossRowWeight_apply, Fin.sum_univ_two]
    refine forall_fin_three
      (le_antisymm (hΔR_le 0)
        (by linarith [crossRowWeight_le_crossDeltaRow crossSlackMatrix 1 0 1]))
      (le_antisymm (hΔR_le 1)
        (by linarith [crossRowWeight_le_crossDeltaRow crossSlackMatrix 1 1 0]))
      (le_antisymm (hΔR_le 2)
        (by linarith [crossRowWeight_le_crossDeltaRow crossSlackMatrix 1 2 0]))
  have hΔC_le : ∀ j : Fin 2, crossDeltaCol crossSlackMatrix 1 j ≤ 2 := fun j ↦
    (crossDeltaCol_le_iff _ _ _ _).mpr <| by
      revert j; refine forall_fin_two ?_ ?_ <;>
        refine forall_fin_two ?_ ?_ <;> simp [crossColWeight_apply, Fin.sum_univ_three]
  have hΔC : ∀ j : Fin 2, crossDeltaCol crossSlackMatrix 1 j = 2 := by
    have h01 : crossColWeight crossSlackMatrix 1 0 1 = 2 := by
      simp [crossColWeight_apply, Fin.sum_univ_three]
    have h10 : crossColWeight crossSlackMatrix 1 1 0 = 2 := by
      simp [crossColWeight_apply, Fin.sum_univ_three]
    refine forall_fin_two
      (le_antisymm (hΔC_le 0)
        (by linarith [crossColWeight_le_crossDeltaCol crossSlackMatrix 1 0 1]))
      (le_antisymm (hΔC_le 1)
        (by linarith [crossColWeight_le_crossDeltaCol crossSlackMatrix 1 1 0]))
  have huR2 : crossSlackRowU 2 = -2 := by simp [hΔR 2]
  have hobj : crossTwoHPMObjective crossSlackMatrix 1
      (ggAdjOfPerm 1) crossSlackRowU (ggAdjOfPerm 1) crossSlackColU = 2 := by
    rw [crossTwoHPMObjective_def, hpmObjective_of_perm, permHpmObjective_three_two,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp [hΔR, hΔC, crossRowWeight_apply, crossColWeight_apply,
      Fin.sum_univ_two, Fin.sum_univ_three]
  have hts_all : ∀ (τr : Equiv.Perm (Fin 3)) (τc : Equiv.Perm (Fin 2)),
      totalStress crossSlackMatrix (crossTwoNeighborhood 3 2) 1 τr τc = 6 := by
    intro τr τc
    rw [totalStress_eq_reordered]
    have hall : ∀ p : Fin 3 × Fin 2, crossTwoNeighborhood 3 2 p =
        Finset.univ.filter fun q : Fin 3 × Fin 2 ↦ q.1 = p.1 ∨ q.2 = p.2 := by
      intro p; ext q
      rw [mem_crossTwoNeighborhood_iff, Finset.mem_filter]
      have h1 : |(q.1 : ℤ) - (p.1 : ℤ)| ≤ 2 := by
        have := q.1.isLt; have := p.1.isLt; rw [abs_le]; constructor <;> omega
      have h2 : |(q.2 : ℤ) - (p.2 : ℤ)| ≤ 2 := by
        have := q.2.isLt; have := p.2.isLt; rw [abs_le]; constructor <;> omega
      simp [h1, h2, or_comm]
    simp_rw [hall, Finset.sum_filter, Fintype.sum_prod_type, Real.rpow_one]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, reorderMatrix_apply]
    rcases perm_three_cases τr with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ |
      ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ <;>
      (rcases perm_two_cases τc with ⟨c0, c1⟩ | ⟨c0, c1⟩ <;>
        (rw [r0, r1, r2, c0, c1]; simp; norm_num))
  have hmin : minStress crossSlackMatrix (crossTwoNeighborhood 3 2) 1 = 6 := by
    obtain ⟨σr, σc, _, hmin_eq⟩ :=
      exists_isOptimalStressSeriation crossSlackMatrix (crossTwoNeighborhood 3 2) 1
    rw [← hmin_eq, hts_all σr σc]
  refine ⟨?_, by simp, by linarith, ?_, by linarith [hts_all 1 1], by linarith⟩
  · refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;> simp
  · rw [isLiteralCrossTwoHPMConstraints_iff, isHPMFeasible_iff]
    refine ⟨⟨isGGFeasible_of_perm (by decide) 1, isGGFeasible_of_perm (by decide) 1⟩, ?_, ?_⟩
    · refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;>
        (rw [hΔR, Fin.sum_univ_three]; simp [hΔR, crossRowWeight_apply, Fin.sum_univ_two])
    · refine forall_fin_two ?_ ?_ <;> refine forall_fin_two ?_ ?_ <;>
        (rw [hΔC, Fin.sum_univ_two]; simp [hΔC, crossColWeight_apply, Fin.sum_univ_three])

/-! ### 8. Literal cluster and position-specification constraints (Section 3.5) -/

/-- On `n = 3` under the identity permutation `σ = 1`:
1. `SatisfiesLiteralClusterBound 3 (ggFlowOfPerm 1) {0, 2} 1` holds (`|1 - 0| = 1 ≤ 1`) even
   though `|σ 0 - σ 2| = 2 > 1` and `SatisfiesClusterBound` is false;
2. Observation `0` has position `σ 0 = 0 ∈ {0}`, yet `SatisfiesLiteralPositionSpec` rejects
   `P = {0}` (`g 0 0 = 0 ≠ 1`) and accepts `P = {1}` (`g 0 1 = 1`) despite `σ 0 ∉ {1}`. -/
theorem literalTailoredConstraints_counterexamples :
    IsGGFeasible 3 (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1) ∧
      SatisfiesLiteralClusterBound 3 (ggFlowOfPerm 1) ({0, 2} : Finset (Fin 3)) 1 ∧
      ¬ SatisfiesClusterBound 3 (ggFlowOfPerm 1) (ggLastOfPerm 1)
          ({0, 2} : Finset (Fin 3)) 1 ∧
      (1 : ℤ) < |(((1 : Equiv.Perm (Fin 3)) 0 : ℤ) - ((1 : Equiv.Perm (Fin 3)) 2 : ℤ))| ∧
      ((1 : Equiv.Perm (Fin 3)) 0 ∈ ({0} : Finset (Fin 3)) ∧
        ¬ SatisfiesLiteralPositionSpec 3 (ggFlowOfPerm 1)
            ({0} : Finset (Fin 3)) ({0} : Finset (Fin 3))) ∧
      (SatisfiesLiteralPositionSpec 3 (ggFlowOfPerm 1)
          ({0} : Finset (Fin 3)) ({1} : Finset (Fin 3)) ∧
        (1 : Equiv.Perm (Fin 3)) 0 ∉ ({1} : Finset (Fin 3))) := by
  refine ⟨isGGFeasible_of_perm (by decide) 1, ?_, ?_, by decide, ⟨by simp, ?_⟩, ⟨?_, by decide⟩⟩
  · rw [satisfiesLiteralClusterBound_iff]
    intro i hi j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      (simp_rw [sum_ggFlowOfPerm_eq, perm_one_apply]; norm_num)
  · rw [satisfiesClusterBound_of_perm_iff]
    intro h; have h02 := h 0 (by simp) 2 (by simp); norm_num at h02
  · rw [satisfiesLiteralPositionSpec_iff]
    intro h; have h0 := h 0 (by simp)
    rw [Finset.sum_singleton, ggFlowOfPerm_apply] at h0; norm_num at h0
  · rw [satisfiesLiteralPositionSpec_iff]
    intro i hi
    rw [Finset.mem_singleton.mp hi, Finset.sum_singleton, ggFlowOfPerm_apply]; norm_num

/-! ### 9. Joint multi-model benchmark on a non-constant `3 × 3` matrix in `[0, 1]` -/

/-- Non-constant symmetric `3 × 3` matrix in `[0, 1]` whose identity ordering simultaneously
optimizes von Neumann `ℓ₁` stress and McCormick's Measure of Effectiveness. -/
noncomputable def seriationBenchmarkMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 0, 0], ![0, 1 / 2, 1 / 2], ![0, 1 / 2, 1]]

lemma seriationBenchmarkMatrix_def :
    seriationBenchmarkMatrix =
      Matrix.of ![![0, 0, 0], ![0, 1 / 2, 1 / 2], ![0, 1 / 2, 1]] := by rfl

@[simp]
lemma seriationBenchmarkMatrix_apply (i j : Fin 3) :
    seriationBenchmarkMatrix i j =
      ![![0, 0, 0], ![0, 1 / 2, 1 / 2], ![0, 1 / 2, 1]] i j := by rfl

/-- Simultaneous inhabitation and objective agreement on `seriationBenchmarkMatrix` across
`minStress`, `IsPAMOptimal`, `IsPAML1Optimal`, `IsPAML2Optimal`, `IsHPMMinOptimal`,
`maxEffectiveness`, and `IsHPMMaxOptimal`. -/
theorem seriationBenchmarkMatrix_models_agreement :
    (∀ i j : Fin 3, seriationBenchmarkMatrix i j ∈ Set.Icc (0 : ℝ) 1) ∧
      minStress seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1 = 6 ∧
      IsPAMOptimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
        (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) ∧
      (∃ z v w θ,
        IsPAML1Optimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
          (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) z v w θ ∧
        pamL1Objective θ = 6) ∧
      IsPAML2Optimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
        (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) seriationBenchmarkMatrix ∧
      IsHPMMinOptimal
        (vnRowWeight seriationBenchmarkMatrix 1) (vnColWeight seriationBenchmarkMatrix 1)
        (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1)
        (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1) ∧
      (maxEffectiveness seriationBenchmarkMatrix = 3 / 2 ∧
        IsHPMMaxOptimal
          (meRowWeight seriationBenchmarkMatrix) (meColWeight seriationBenchmarkMatrix)
          (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1)
          (ggAdjOfPerm 1) (ggLastOfPerm 1) (ggFlowOfPerm 1)) := by
  have hmem : ∀ i j : Fin 3, seriationBenchmarkMatrix i j ∈ Set.Icc (0 : ℝ) 1 := by
    refine forall_fin_three ?_ ?_ ?_ <;> refine forall_fin_three ?_ ?_ ?_ <;> norm_num
  have hid_vn : totalStress seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1 1 1 = 6 := by
    rw [totalStress_vonNeumann_eq_permHpmObjective _ zero_lt_one, permHpmObjective_three_three]
    simp [vnRowWeight_apply, vnColWeight_apply, Fin.sum_univ_three]; norm_num
  have hopt_vn : IsOptimalStressSeriation seriationBenchmarkMatrix
      (vonNeumannNeighborhood 3 3) 1 1 1 := by
    rw [isOptimalStressSeriation_iff]; intro τr τc
    rw [hid_vn, totalStress_vonNeumann_eq_permHpmObjective _ zero_lt_one,
      permHpmObjective_three_three]
    have hrow : 3 ≤ vnRowWeight seriationBenchmarkMatrix 1 (τr.symm 0) (τr.symm 1) +
        vnRowWeight seriationBenchmarkMatrix 1 (τr.symm 1) (τr.symm 2) := by
      rcases perm_three_cases τr with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ |
        ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ <;> rw [r0, r1, r2] <;>
        simp [vnRowWeight_apply, Fin.sum_univ_three] <;> norm_num
    have hcol : 3 ≤ vnColWeight seriationBenchmarkMatrix 1 (τc.symm 0) (τc.symm 1) +
        vnColWeight seriationBenchmarkMatrix 1 (τc.symm 1) (τc.symm 2) := by
      rcases perm_three_cases τc with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ |
        ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> rw [c0, c1, c2] <;>
        simp [vnColWeight_apply, Fin.sum_univ_three] <;> norm_num
    linarith
  have hmin_vn : minStress seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1 = 6 :=
    ((isOptimalStressSeriation_iff_eq_minStress _ _ 1 1 1).mp hopt_vn).symm.trans hid_vn
  have hpam : IsPAMOptimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
      (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) :=
    (isPAMOptimal_assignMatrixOfPerm_iff _ _ 1 1 1).mpr hopt_vn
  have hpam_fe : IsPAMFeasible (assignMatrixOfPerm (1 : Equiv.Perm (Fin 3)))
      (assignMatrixOfPerm (1 : Equiv.Perm (Fin 3))) :=
    (isPAMFeasible_iff _ _).mpr
      ⟨isAssignmentMatrix_assignMatrixOfPerm 1, isAssignmentMatrix_assignMatrixOfPerm 1⟩
  have hpaml1 : ∃ z v w θ,
      IsPAML1Optimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
        (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) z v w θ ∧
      pamL1Objective θ = 6 := by
    obtain ⟨z, v, w, θ, hfeas, heq⟩ := exists_isPAML1Feasible_eq seriationBenchmarkMatrix
      (vonNeumannNeighborhood 3 3) 1 hpam_fe
    rw [pamObjective_assignMatrixOfPerm, hid_vn] at heq
    refine ⟨z, v, w, θ, (isPAML1Optimal_iff_isOptimalStressSeriation _ _ zero_le_one
      _ _ z v w θ).mpr ⟨hfeas, isAssignmentMatrix_assignMatrixOfPerm 1,
        isAssignmentMatrix_assignMatrixOfPerm 1, ?_, ?_⟩, heq⟩
    · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt_vn
    · simpa only [permOfAssignMatrix_assignMatrixOfPerm, hid_vn] using heq
  have hpaml2 : IsPAML2Optimal seriationBenchmarkMatrix (vonNeumannNeighborhood 3 3) 1
      (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) seriationBenchmarkMatrix := by
    refine (isPAML2Optimal_iff_isOptimalStressSeriation hmem (vonNeumannNeighborhood 3 3) 1
      (assignMatrixOfPerm 1) (assignMatrixOfPerm 1) seriationBenchmarkMatrix).mpr
      ⟨isAssignmentMatrix_assignMatrixOfPerm 1, isAssignmentMatrix_assignMatrixOfPerm 1,
        by simp, ?_, ?_⟩
    · simpa only [permOfAssignMatrix_assignMatrixOfPerm] using hopt_vn
    · simp only [permOfAssignMatrix_assignMatrixOfPerm]
      rw [← reorderMatrix_one seriationBenchmarkMatrix, pamL2Objective_reorderMatrix,
        reorderMatrix_one]
  have hhpm_vn :=
    (thm_1_vonNeumann_hpm_equiv (by decide) (by decide) seriationBenchmarkMatrix zero_lt_one
      1 1).mp hopt_vn
  have hid_me : measureOfEffectiveness (reorderMatrix seriationBenchmarkMatrix 1 1) = 3 / 2 := by
    rw [measureOfEffectiveness_reorderMatrix_eq_permHpmObjective, permHpmObjective_three_three]
    simp [meRowWeight_apply, meColWeight_apply, Fin.sum_univ_three]; norm_num
  have hopt_me : IsOptimalEffectivenessSeriation seriationBenchmarkMatrix 1 1 := by
    rw [isOptimalEffectivenessSeriation_iff]; intro τr τc
    rw [hid_me, measureOfEffectiveness_reorderMatrix_eq_permHpmObjective,
      permHpmObjective_three_three]
    have hrow : meRowWeight seriationBenchmarkMatrix (τr.symm 0) (τr.symm 1) +
        meRowWeight seriationBenchmarkMatrix (τr.symm 1) (τr.symm 2) ≤ 3 / 4 := by
      rcases perm_three_cases τr with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ |
        ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ <;> rw [r0, r1, r2] <;>
        simp [meRowWeight_apply, Fin.sum_univ_three] <;> norm_num
    have hcol : meColWeight seriationBenchmarkMatrix (τc.symm 0) (τc.symm 1) +
        meColWeight seriationBenchmarkMatrix (τc.symm 1) (τc.symm 2) ≤ 3 / 4 := by
      rcases perm_three_cases τc with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ |
        ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ <;> rw [c0, c1, c2] <;>
        simp [meColWeight_apply, Fin.sum_univ_three] <;> norm_num
    linarith
  have hmax_me : maxEffectiveness seriationBenchmarkMatrix = 3 / 2 := by
    refine le_antisymm ?_
      (hid_me.symm.trans_le (le_maxEffectiveness seriationBenchmarkMatrix 1 1))
    rw [maxEffectiveness_def]
    exact csSup_le ⟨measureOfEffectiveness (reorderMatrix seriationBenchmarkMatrix 1 1),
      (1, 1), rfl⟩ fun _ ⟨⟨τr, τc⟩, hx⟩ ↦
        hx ▸ ((isOptimalEffectivenessSeriation_iff _ 1 1).mp hopt_me τr τc).trans_eq hid_me
  have hhpm_me :=
    (thm_2_measureOfEffectiveness_hpm_equiv (by decide) (by decide) seriationBenchmarkMatrix
      1 1).mp hopt_me
  exact ⟨hmem, hmin_vn, hpam, hpaml1, hpaml2, hhpm_vn, hmax_me, hhpm_me⟩

end Papers.arxiv_2506_19821
