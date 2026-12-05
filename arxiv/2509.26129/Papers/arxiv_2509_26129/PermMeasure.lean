module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljuben Mutafchiev, "A note on the
   distribution of the sum of lengths of the initial longest increasing sequences in cycles of
   random permutations", arXiv:2509.26129, https://arxiv.org/abs/2509.26129. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26129.Cycles
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform Permutation Probability API, Standardization, and Worked Example

This module provides discrete-probability evaluation lemmas for the canonical uniform permutation
measure `@Equiv.Perm.uniformMeasure (Fin n) ⊤` (equipping `Equiv.Perm (Fin n)` with the discrete
`MeasurableSpace` `⊤` without introducing orphan global instances), defines the standardized
statistic `standardizedSumCycleIlis`, and verifies the worked example
$\tilde{\sigma} = (1, 3, 5, 4, 7, 6, 2) \in S_7$.

## Main declarations

- `Papers.arxiv_2509_26129.isProbabilityMeasure_uniformMeasure_top`,
  `Papers.arxiv_2509_26129.uniformMeasure_top_real_eq`,
  `Papers.arxiv_2509_26129.integral_uniformMeasure_top`,
  `Papers.arxiv_2509_26129.integral_uniformMeasure_top_real`
- `Papers.arxiv_2509_26129.standardizedSumCycleIlis`
- `Papers.arxiv_2509_26129.examplePerm`, `Papers.arxiv_2509_26129.ilisPerm_examplePerm`,
  `Papers.arxiv_2509_26129.lis_examplePerm`,
  `Papers.arxiv_2509_26129.maxCycleIlis_examplePerm`,
  `Papers.arxiv_2509_26129.sumCycleIlis_examplePerm`

## Source correspondence

Section 1 of `IIS_rand_perm.tex` (`arXiv:2509.26129v1`):
- Uniform measure $\mathbb{P}$, expectation $\mathbb{E}$, and `\label{spr}`.

## Formalization Notes

None.
-/

public section

open scoped Nat MeasureTheory

namespace Papers.arxiv_2509_26129

section Probability

/-- The canonical uniform measure `@Equiv.Perm.uniformMeasure (Fin n) ⊤` on `Equiv.Perm (Fin n)`
is a probability measure. -/
theorem isProbabilityMeasure_uniformMeasure_top (n : ℕ) :
    @MeasureTheory.IsProbabilityMeasure (Equiv.Perm (Fin n)) ⊤
      (@Equiv.Perm.uniformMeasure (Fin n) ⊤) := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  exact Equiv.Perm.instIsProbabilityMeasureUniformMeasure (Fin n)

/-- Probability of any event `s` under `@Equiv.Perm.uniformMeasure (Fin n) ⊤` as `#s / n!`. -/
theorem uniformMeasure_top_real_eq (n : ℕ) (s : Set (Equiv.Perm (Fin n))) :
    (@Equiv.Perm.uniformMeasure (Fin n) ⊤).real s =
      ((@Finset.filter (Equiv.Perm (Fin n)) (· ∈ s) (Classical.decPred _)
          Finset.univ).card : ℝ) / (n ! : ℝ) := by
  classical
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  simpa [Fintype.card_perm, Fintype.card_fin] using
    (Equiv.Perm.uniformMeasure_real_setOf (α := Fin n) (· ∈ s))

/-- Expectation of a Banach-space-valued statistic on `Equiv.Perm (Fin n)` under
`@Equiv.Perm.uniformMeasure (Fin n) ⊤`. -/
theorem integral_uniformMeasure_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (g : Equiv.Perm (Fin n) → E) :
    ∫ σ, g σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) =
      (n ! : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin n), g σ := by
  let : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  simpa [Fintype.card_perm, Fintype.card_fin] using
    (Equiv.Perm.integral_uniformMeasure (α := Fin n) g)

/-- Real-valued expectation $\mathbb{E}[g]$ under `@Equiv.Perm.uniformMeasure (Fin n) ⊤` as
$\frac{1}{n!} \sum_{\sigma \in S_n} g(\sigma)$. -/
theorem integral_uniformMeasure_top_real (n : ℕ) (g : Equiv.Perm (Fin n) → ℝ) :
    ∫ σ, g σ ∂(@Equiv.Perm.uniformMeasure (Fin n) ⊤) =
      (∑ σ : Equiv.Perm (Fin n), g σ) / (n ! : ℝ) := by
  rw [integral_uniformMeasure_top, smul_eq_mul, inv_mul_eq_div]

/-- Standardized sum of cycle ILIS lengths
$s_n^\prime(\sigma) := \frac{s_n(\sigma) - e \log n}{\sqrt{3 e \log n}}$ for $\sigma \in S_n$. -/
noncomputable def standardizedSumCycleIlis (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((sumCycleIlis σ : ℝ) - Real.exp 1 * Real.log (n : ℝ)) /
    Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ))

theorem standardizedSumCycleIlis_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    standardizedSumCycleIlis n σ =
      ((sumCycleIlis σ : ℝ) - Real.exp 1 * Real.log (n : ℝ)) /
        Real.sqrt (3 * Real.exp 1 * Real.log (n : ℝ)) := by
  rfl

end Probability

/-! ### Worked example on `Fin 7` -/

section ExamplePerm

/-- The permutation $\tilde{\sigma} = (1, 3, 5, 4, 7, 6, 2) \in S_7$ represented in 0-indexed
`Fin 7` as $(0, 2, 4, 3, 6, 5, 1)$. -/
def examplePerm : Equiv.Perm (Fin 7) where
  toFun := ![0, 2, 4, 3, 6, 5, 1]
  invFun := ![0, 6, 1, 3, 2, 5, 4]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- The initial longest increasing sequence of `examplePerm` has length `3`. -/
theorem ilisPerm_examplePerm : ilisPerm examplePerm = 3 := by
  rw [ilisPerm_def]
  change ilisList [0, 2, 4, 3, 6, 5, 1] = 3
  simp [ilisList_cons_cons]

/-- The longest increasing subsequence of `examplePerm` (`Equiv.Perm.lis examplePerm`) has length
`4`. -/
theorem lis_examplePerm : examplePerm.lis = 4 := by
  apply le_antisymm
  · refine Equiv.Perm.lis_le fun s hmono ↦ ?_
    by_cases h6 : (6 : Fin 7) ∈ s
    · have hs_sub : s ⊆ {0, 6} := by
        intro x hx
        fin_cases x
        · simp
        · exfalso; have hlt : (1 : Fin 7) < 6 := by decide
          have := hmono hx h6 hlt; revert this; decide
        · exfalso; have hlt : (2 : Fin 7) < 6 := by decide
          have := hmono hx h6 hlt; revert this; decide
        · exfalso; have hlt : (3 : Fin 7) < 6 := by decide
          have := hmono hx h6 hlt; revert this; decide
        · exfalso; have hlt : (4 : Fin 7) < 6 := by decide
          have := hmono hx h6 hlt; revert this; decide
        · exfalso; have hlt : (5 : Fin 7) < 6 := by decide
          have := hmono hx h6 hlt; revert this; decide
        · simp
      exact (Finset.card_le_card hs_sub).trans (by decide)
    · have h23 : ¬ ((2 : Fin 7) ∈ s ∧ (3 : Fin 7) ∈ s) := by
        rintro ⟨h2, h3⟩
        have hlt : (2 : Fin 7) < 3 := by decide
        have := hmono h2 h3 hlt; revert this; decide
      have h45 : ¬ ((4 : Fin 7) ∈ s ∧ (5 : Fin 7) ∈ s) := by
        rintro ⟨h4, h5⟩
        have hlt : (4 : Fin 7) < 5 := by decide
        have := hmono h4 h5 hlt; revert this; decide
      let s01 : Finset (Fin 7) := s ∩ {0, 1}
      let s23 : Finset (Fin 7) := s ∩ {2, 3}
      let s45 : Finset (Fin 7) := s ∩ {4, 5}
      have hcov : s ⊆ s01 ∪ (s23 ∪ s45) := by
        intro x hx
        fin_cases x
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact (h6 hx).elim
      have hc01 : s01.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hc23 : s23.card ≤ 1 := by
        by_cases h2 : (2 : Fin 7) ∈ s
        · have h3 : (3 : Fin 7) ∉ s := fun h ↦ h23 ⟨h2, h⟩
          have hsub : s23 ⊆ {2} := by
            intro x hx
            simp only [s23, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with rfl | rfl
            · simp
            · exact (h3 hx.1).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : s23 ⊆ {3} := by
            intro x hx
            simp only [s23, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with rfl | rfl
            · exact (h2 hx.1).elim
            · simp
          exact (Finset.card_le_card hsub).trans (by simp)
      have hc45 : s45.card ≤ 1 := by
        by_cases h4 : (4 : Fin 7) ∈ s
        · have h5 : (5 : Fin 7) ∉ s := fun h ↦ h45 ⟨h4, h⟩
          have hsub : s45 ⊆ {4} := by
            intro x hx
            simp only [s45, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with rfl | rfl
            · simp
            · exact (h5 hx.1).elim
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : s45 ⊆ {5} := by
            intro x hx
            simp only [s45, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx.2 with rfl | rfl
            · exact (h4 hx.1).elim
            · simp
          exact (Finset.card_le_card hsub).trans (by simp)
      calc s.card ≤ (s01 ∪ (s23 ∪ s45)).card := Finset.card_le_card hcov
        _ ≤ s01.card + (s23 ∪ s45).card := Finset.card_union_le _ _
        _ ≤ s01.card + (s23.card + s45.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ 2 + (1 + 1) := by omega
  · rw [Equiv.Perm.le_lis_iff_exists_strictMono]
    refine ⟨![0, 1, 2, 4], ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd h (by decide)
        | decide
    · intro a b h
      fin_cases a <;> fin_cases b
      all_goals first
        | exact absurd h (by decide)
        | exact (by simp only [Function.comp_apply, examplePerm, Equiv.coe_fn_mk]; decide)

private def exampleOrbitTag : Fin 7 → Fin 4 := ![0, 1, 1, 2, 1, 3, 1]

private theorem exampleOrbitTag_comp (x : Fin 7) :
    exampleOrbitTag (examplePerm x) = exampleOrbitTag x := by
  fin_cases x <;> rfl

private theorem sameCycle_examplePerm_iff (x y : Fin 7) :
    examplePerm.SameCycle x y ↔ exampleOrbitTag x = exampleOrbitTag y := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ k ih =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact (exampleOrbitTag_comp x).symm.trans (ih (examplePerm x))
    | pred k ih =>
      have hinv : ∀ z : Fin 7, exampleOrbitTag (examplePerm⁻¹ z) = exampleOrbitTag z :=
        fun z ↦ by fin_cases z <;> rfl
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact (hinv x).symm.trans (ih (examplePerm⁻¹ x))
  · intro h
    have h12 : examplePerm 1 = 2 := rfl
    have h14 : (examplePerm ^ 2) 1 = 4 := by
      rw [pow_two, Equiv.Perm.mul_apply, h12]; rfl
    have h16 : (examplePerm ^ 3) 1 = 6 := by
      rw [pow_succ', Equiv.Perm.mul_apply, h14]; rfl
    have h1x : ∀ z : Fin 7, exampleOrbitTag z = 1 → examplePerm.SameCycle 1 z := by
      intro z hz
      fin_cases z <;> simp [exampleOrbitTag] at hz
      · exact Equiv.Perm.SameCycle.refl _ _
      · exact ⟨1, by simpa using h12⟩
      · exact ⟨2, by simpa using h14⟩
      · exact ⟨3, by simpa using h16⟩
    fin_cases x <;> fin_cases y <;> simp [exampleOrbitTag] at h
    all_goals first
      | exact Equiv.Perm.SameCycle.refl _ _
      | exact (h1x _ rfl).symm.trans (h1x _ rfl)

private theorem cycleOrbit_examplePerm_zero :
    examplePerm.cycleOrbit 0 = {0} := by
  ext x; simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_singleton, sameCycle_examplePerm_iff]
  fin_cases x <;> decide

private theorem cycleOrbit_examplePerm_three :
    examplePerm.cycleOrbit 3 = {3} := by
  ext x; simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_singleton, sameCycle_examplePerm_iff]
  fin_cases x <;> decide

private theorem cycleOrbit_examplePerm_five :
    examplePerm.cycleOrbit 5 = {5} := by
  ext x; simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_singleton, sameCycle_examplePerm_iff]
  fin_cases x <;> decide

private theorem cycleOrbit_examplePerm_one :
    examplePerm.cycleOrbit 1 = {1, 2, 4, 6} := by
  ext x
  simp only [Equiv.Perm.mem_cycleOrbit_iff, Finset.mem_insert, Finset.mem_singleton,
    sameCycle_examplePerm_iff]
  fin_cases x <;> decide

private theorem cycleIlis_examplePerm_zero : cycleIlis examplePerm {0} = 1 := by
  have hne : ({0} : Finset (Fin 7)).Nonempty := Finset.singleton_nonempty 0
  have hmin : cycleMin ({0} : Finset (Fin 7)) hne = 0 := cycleMin_singleton 0 hne
  have hword : cycleWord examplePerm {0} = [0] := by
    rw [cycleWord_of_nonempty examplePerm hne, hmin, Finset.card_singleton]
    rfl
  rw [cycleIlis_def, hword]
  simp

private theorem cycleIlis_examplePerm_three : cycleIlis examplePerm {3} = 1 := by
  have hne : ({3} : Finset (Fin 7)).Nonempty := Finset.singleton_nonempty 3
  have hmin : cycleMin ({3} : Finset (Fin 7)) hne = 3 := cycleMin_singleton 3 hne
  have hword : cycleWord examplePerm {3} = [3] := by
    rw [cycleWord_of_nonempty examplePerm hne, hmin, Finset.card_singleton]
    rfl
  rw [cycleIlis_def, hword]
  simp

private theorem cycleIlis_examplePerm_five : cycleIlis examplePerm {5} = 1 := by
  have hne : ({5} : Finset (Fin 7)).Nonempty := Finset.singleton_nonempty 5
  have hmin : cycleMin ({5} : Finset (Fin 7)) hne = 5 := cycleMin_singleton 5 hne
  have hword : cycleWord examplePerm {5} = [5] := by
    rw [cycleWord_of_nonempty examplePerm hne, hmin, Finset.card_singleton]
    rfl
  rw [cycleIlis_def, hword]
  simp

private theorem cycleIlis_examplePerm_one : cycleIlis examplePerm {1, 2, 4, 6} = 4 := by
  have hne : ({1, 2, 4, 6} : Finset (Fin 7)).Nonempty := by decide
  have hmin : cycleMin ({1, 2, 4, 6} : Finset (Fin 7)) hne = 1 := by
    apply le_antisymm
    · exact cycleMin_le_of_mem hne (by simp)
    · rw [le_cycleMin_iff]
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hword : cycleWord examplePerm {1, 2, 4, 6} = [1, 2, 4, 6] := by
    rw [cycleWord_of_nonempty examplePerm hne, hmin]
    have hcard : ({1, 2, 4, 6} : Finset (Fin 7)).card = 4 := by decide
    rw [hcard]
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    have hi4 : i < 4 := by simpa using hi1
    interval_cases i <;> rfl
  rw [cycleIlis_def, hword]
  simp [ilisList_cons_cons]

private theorem cycleFinsets_examplePerm :
    cycleFinsets examplePerm = {{0}, {1, 2, 4, 6}, {3}, {5}} := by
  ext B
  rw [mem_cycleFinsets_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hB : B = examplePerm.cycleOrbit x := by
      ext y; rw [hx y, Equiv.Perm.mem_cycleOrbit_iff]
    rw [hB]
    fin_cases x
    · simp [cycleOrbit_examplePerm_zero]
    · simp [cycleOrbit_examplePerm_one]
    · have : examplePerm.cycleOrbit 2 = examplePerm.cycleOrbit 1 := by
        ext y; simp [Equiv.Perm.mem_cycleOrbit_iff, sameCycle_examplePerm_iff, exampleOrbitTag]
      simp [this, cycleOrbit_examplePerm_one]
    · simp [cycleOrbit_examplePerm_three]
    · have : examplePerm.cycleOrbit 4 = examplePerm.cycleOrbit 1 := by
        ext y; simp [Equiv.Perm.mem_cycleOrbit_iff, sameCycle_examplePerm_iff, exampleOrbitTag]
      simp [this, cycleOrbit_examplePerm_one]
    · simp [cycleOrbit_examplePerm_five]
    · have : examplePerm.cycleOrbit 6 = examplePerm.cycleOrbit 1 := by
        ext y; simp [Equiv.Perm.mem_cycleOrbit_iff, sameCycle_examplePerm_iff, exampleOrbitTag]
      simp [this, cycleOrbit_examplePerm_one]
  · intro hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl
    · exact ⟨0, fun y ↦ by
        simpa [Equiv.Perm.mem_cycleOrbit_iff] using
          (Finset.ext_iff.mp cycleOrbit_examplePerm_zero y).symm⟩
    · exact ⟨1, fun y ↦ by
        simpa [Equiv.Perm.mem_cycleOrbit_iff] using
          (Finset.ext_iff.mp cycleOrbit_examplePerm_one y).symm⟩
    · exact ⟨3, fun y ↦ by
        simpa [Equiv.Perm.mem_cycleOrbit_iff] using
          (Finset.ext_iff.mp cycleOrbit_examplePerm_three y).symm⟩
    · exact ⟨5, fun y ↦ by
        simpa [Equiv.Perm.mem_cycleOrbit_iff] using
          (Finset.ext_iff.mp cycleOrbit_examplePerm_five y).symm⟩

/-- The maximum cycle ILIS length $\mathcal{L}_7(\tilde{\sigma})$ of `examplePerm` equals `4`. -/
theorem maxCycleIlis_examplePerm : maxCycleIlis examplePerm = 4 := by
  rw [maxCycleIlis_def, cycleFinsets_examplePerm]
  simp [cycleIlis_examplePerm_zero, cycleIlis_examplePerm_one,
    cycleIlis_examplePerm_three, cycleIlis_examplePerm_five]

/-- The sum of cycle ILIS lengths $s_7(\tilde{\sigma})$ of `examplePerm` equals `7`. -/
theorem sumCycleIlis_examplePerm : sumCycleIlis examplePerm = 7 := by
  rw [sumCycleIlis_def, cycleFinsets_examplePerm]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, cycleIlis_examplePerm_zero, cycleIlis_examplePerm_one,
    cycleIlis_examplePerm_three, cycleIlis_examplePerm_five]
  norm_num

end ExamplePerm

end Papers.arxiv_2509_26129
