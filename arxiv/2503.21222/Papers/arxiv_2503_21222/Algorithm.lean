module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: András Czégel, Boglárka G. -Tóth, "A
   Quantum Constraint Generation Framework for Binary Linear Programs", arXiv:2503.21222,
   https://arxiv.org/abs/2503.21222, DOI: https://doi.org/10.1140/epjqt/s40507-025-00364-z.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21222.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constraint Generation Scheme, Violation Scores, and Threshold Regimes

This module formalizes Section 2.3, Algorithm 1 (`\label{alg:congen}`, `main.tex:210-326`),
and Appendix C (`\label{app:tvalue}`, `main.tex:569-580`) of Czégel and G.-Tóth
(`arXiv:2503.21222`):

* sample batches `(X, ω)` with `q = ∑_ℓ ω_ℓ` total shots (`main.tex:215-218`);
* feasibility check `S`, best feasible objective `z = min_{ℓ ∈ S} cᵀ X_ℓ`, and a concrete
  counterexample to the omitted `- b` term in `main.tex:235`;
* violation matrix `V ∈ {0, 1}^{m × s}` and violation scores `ν_j = (1 / q) ∑_ℓ V_{jℓ} ω_ℓ`
  satisfying `ν_j ∈ [0, 1]` (`main.tex:251-265`);
* constraint update formulas `Â⁽ᵏ⁾ = Â⁽ᵏ⁻¹⁾ + diag(τ⁽ᵏ⁾) A` and
  `b̂⁽ᵏ⁾ = b̂⁽ᵏ⁻¹⁾ + diag(τ⁽ᵏ⁾) b` (`main.tex:276-298`), monotonic shrinking of `R^{(k)}`, and
  the `≤ m`-step termination bound for Algorithm 1;
* exact characterizations of all three threshold corner regimes in Appendix C (`t = 0`,
  `0 < t ≤ 1 / q`, and `t = ‖ν‖_∞`, `main.tex:573-577`).
-/

public section

namespace Papers.arxiv_2503_21222

open Matrix Finset

/-! ### Sampling batch representation (Section 2.3.2) -/

/-- A batch of `s` distinct binary samples `X_1, …, X_s ∈ {0, 1}ⁿ` together with their sample
multiplicities `ω = (ω_1, …, ω_s)` (`main.tex:215-218`). -/
@[ext] structure SampleBatch (n s : ℕ) where
  /-- Sample matrix `X`, whose `ℓ`-th column is the `ℓ`-th binary sample `X_ℓ`. -/
  samples : Fin s → (Fin n → Bool)
  /-- Sample multiplicity vector `ω`, giving the count of each sample. -/
  counts : Fin s → ℕ

namespace SampleBatch

variable {n s : ℕ}

/-- Total number of samples `q = ∑_ℓ ω_ℓ` (`main.tex:215`). -/
def totalSamples (B : SampleBatch n s) : ℕ :=
  ∑ l : Fin s, B.counts l

/-- Sum formula for `totalSamples`. -/
theorem totalSamples_eq_sum (B : SampleBatch n s) :
    B.totalSamples = ∑ l : Fin s, B.counts l := by
  rfl

end SampleBatch

/-! ### Feasibility check and violation scores (Sections 2.3.3–2.3.4) -/

namespace BLP

variable {m n s : ℕ}

/-- Set of sample indices feasible for `(BLP)`: `{ℓ | A X_ℓ = b}` (corrected version of
`main.tex:235`, where `- b` is omitted). -/
noncomputable def feasibleSampleIndices (P : BLP m n) (B : SampleBatch n s) : Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun l ↦ P.IsFeasible (B.samples l))

/-- Literal formula printed in `main.tex:235` (`{ℓ | A X_ℓ = 0}`), kept solely to formalize the
omitted-`b` discrepancy counterexample. -/
noncomputable def paperFeasibleSampleIndices (P : BLP m n) (B : SampleBatch n s) :
    Finset (Fin s) := by
  classical
  exact Finset.univ.filter (fun l ↦ P.A *ᵥ toBinary (B.samples l) = 0)

@[simp] theorem mem_feasibleSampleIndices (P : BLP m n) (B : SampleBatch n s) (l : Fin s) :
    l ∈ P.feasibleSampleIndices B ↔ P.IsFeasible (B.samples l) := by
  classical
  simp [feasibleSampleIndices]

@[simp] theorem mem_paperFeasibleSampleIndices (P : BLP m n) (B : SampleBatch n s) (l : Fin s) :
    l ∈ P.paperFeasibleSampleIndices B ↔ P.A *ᵥ toBinary (B.samples l) = 0 := by
  classical
  simp [paperFeasibleSampleIndices]

/-- Best objective value `z = min_{ℓ ∈ S} cᵀ X_ℓ` among feasible samples (`main.tex:241`). -/
noncomputable def bestFeasibleObjective (P : BLP m n) (B : SampleBatch n s)
    (hS : (P.feasibleSampleIndices B).Nonempty) : ℝ :=
  (P.feasibleSampleIndices B).inf' hS (fun l ↦ P.objective (B.samples l))

/-- There exists a feasible sample `X_{ℓ*}` attaining `z = min_{ℓ ∈ S} cᵀ X_ℓ`
(`main.tex:244`). -/
theorem exists_bestFeasibleSample (P : BLP m n) (B : SampleBatch n s)
    (hS : (P.feasibleSampleIndices B).Nonempty) :
    ∃ l ∈ P.feasibleSampleIndices B,
      P.objective (B.samples l) = P.bestFeasibleObjective B hS :=
  Finset.exists_mem_eq_inf' hS (fun l ↦ P.objective (B.samples l))
    |>.imp fun _ h ↦ ⟨h.1, h.2.symm⟩

/-- Violation matrix `V ∈ {0, 1}^{m × s}` with `V_{jℓ} = 1` iff `(A X_ℓ)_j - b_j ≠ 0`
(`main.tex:251-258`). -/
noncomputable def violationMatrix (P : BLP m n) (B : SampleBatch n s) :
    Matrix (Fin m) (Fin s) ℝ := by
  classical
  exact fun j l ↦ if (P.A *ᵥ toBinary (B.samples l)) j - P.b j ≠ 0 then 1 else 0

/-- Total multiplicity of samples violating constraint `j`. -/
noncomputable def violationCount (P : BLP m n) (B : SampleBatch n s) (j : Fin m) : ℕ := by
  classical
  exact ∑ l : Fin s, if (P.A *ᵥ toBinary (B.samples l)) j ≠ P.b j then B.counts l else 0

/-- Normalized violation score `ν_j = (1 / q) ∑_ℓ V_{jℓ} ω_ℓ` (`main.tex:263`). -/
noncomputable def violationScore (P : BLP m n) (B : SampleBatch n s) (j : Fin m) : ℝ :=
  (1 / (B.totalSamples : ℝ)) * ∑ l : Fin s, P.violationMatrix B j l * (B.counts l : ℝ)

/-- `violationScore` equals `violationCount / totalSamples`. -/
theorem violationScore_eq_count_div (P : BLP m n) (B : SampleBatch n s) (j : Fin m) :
    P.violationScore B j = (P.violationCount B j : ℝ) / (B.totalSamples : ℝ) := by
  classical
  rw [violationScore, violationCount, one_div, inv_mul_eq_div]
  congr 1
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases h : (P.A *ᵥ toBinary (B.samples l)) j = P.b j
  · simp [violationMatrix, h]
  · have hsub : (P.A *ᵥ toBinary (B.samples l)) j - P.b j ≠ 0 := sub_ne_zero.mpr h
    simp [violationMatrix, h, hsub]

/-- Violation count of each constraint is bounded above by the total number of samples `q`. -/
theorem violationCount_le_totalSamples (P : BLP m n) (B : SampleBatch n s) (j : Fin m) :
    P.violationCount B j ≤ B.totalSamples := by
  classical
  rw [violationCount, SampleBatch.totalSamples_eq_sum]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

/-- Every violation score is nonnegative (`ν_j ≥ 0`, `main.tex:260`). -/
theorem violationScore_nonneg (P : BLP m n) (B : SampleBatch n s) (j : Fin m) :
    0 ≤ P.violationScore B j := by
  rw [violationScore_eq_count_div]
  positivity

/-- Every violation score is at most `1` (`ν_j ≤ 1`, `main.tex:260`). -/
theorem violationScore_le_one (P : BLP m n) (B : SampleBatch n s) (j : Fin m) :
    P.violationScore B j ≤ 1 := by
  rw [violationScore_eq_count_div]
  by_cases hq : B.totalSamples = 0
  · simp [hq]
  · have hq_pos : (0 : ℝ) < (B.totalSamples : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    rw [div_le_one hq_pos]
    exact_mod_cast P.violationCount_le_totalSamples B j

/-- `ν_j ∈ [0, 1]` for every constraint `j` (`main.tex:260`). -/
theorem violationScore_mem_Icc (P : BLP m n) (B : SampleBatch n s) (j : Fin m) :
    P.violationScore B j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P.violationScore_nonneg B j, P.violationScore_le_one B j⟩

/-- If every sample violates constraint `j` and `q > 0`, then `ν_j = 1`. -/
theorem violationScore_eq_one_of_forall_violated (P : BLP m n) (B : SampleBatch n s)
    (hq : 0 < B.totalSamples) (j : Fin m)
    (hviol : ∀ l : Fin s, (P.A *ᵥ toBinary (B.samples l)) j ≠ P.b j) :
    P.violationScore B j = 1 := by
  classical
  rw [P.violationScore_eq_count_div B j]
  have hcnt : P.violationCount B j = B.totalSamples := by
    rw [violationCount, SampleBatch.totalSamples_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [hviol l]
  rw [hcnt, div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq))]

/-- For `q > 0`, `ν_j = 0` iff every positive-count sample satisfies constraint `j`. -/
theorem violationScore_eq_zero_iff (P : BLP m n) (B : SampleBatch n s)
    (hq : 0 < B.totalSamples) (j : Fin m) :
    P.violationScore B j = 0 ↔
      ∀ l : Fin s, 0 < B.counts l → (P.A *ᵥ toBinary (B.samples l)) j = P.b j := by
  classical
  have hq_ne : (B.totalSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  rw [violationScore_eq_count_div, div_eq_zero_iff]
  simp only [hq_ne, or_false, Nat.cast_eq_zero, violationCount, Finset.sum_eq_zero_iff]
  constructor
  · intro h l hl
    have := h l (Finset.mem_univ l)
    by_contra hne
    simp [hne] at this
    omega
  · intro h l _
    by_cases hne : (P.A *ᵥ toBinary (B.samples l)) j = P.b j
    · simp [hne]
    · have hc : B.counts l = 0 := by
        by_contra hc0
        exact hne (h l (Nat.pos_of_ne_zero hc0))
      simp [hne, hc]

/-- For `q > 0`, `ν = 0` iff every positive-count sample is feasible for `(BLP)`. -/
theorem violationScore_all_zero_iff_all_feasible (P : BLP m n) (B : SampleBatch n s)
    (hq : 0 < B.totalSamples) :
    (∀ j : Fin m, P.violationScore B j = 0) ↔
      ∀ l : Fin s, 0 < B.counts l → P.IsFeasible (B.samples l) := by
  constructor
  · intro h l hl
    rw [isFeasible_iff_forall]
    intro j
    exact (P.violationScore_eq_zero_iff B hq j).mp (h j) l hl
  · intro h j
    rw [P.violationScore_eq_zero_iff B hq j]
    intro l hl
    exact (isFeasible_iff_forall P (B.samples l)).mp (h l hl) j

end BLP

/-- **Section 2.3.3 omitted-`b` counterexample** (`main.tex:235`): for `A = [[1]]`, `b = [1]`,
sample `X_0 = (1)` is BLP-feasible (`A X_0 = b`) yet excluded from `{ℓ | A X_ℓ = 0}`, while
`X_1 = (0)` is BLP-infeasible yet included in `{ℓ | A X_ℓ = 0}`. -/
theorem feasibility_check_missing_b_counterexample :
    ∃ (P : BLP 1 1) (B : SampleBatch 1 2),
      (0 : Fin 2) ∈ P.feasibleSampleIndices B ∧
      (0 : Fin 2) ∉ P.paperFeasibleSampleIndices B ∧
      (1 : Fin 2) ∉ P.feasibleSampleIndices B ∧
      (1 : Fin 2) ∈ P.paperFeasibleSampleIndices B ∧
      P.feasibleSampleIndices B ≠ P.paperFeasibleSampleIndices B := by
  let P : BLP 1 1 := ⟨fun _ ↦ 1, Matrix.of fun _ _ ↦ 1, fun _ ↦ 1⟩
  let B : SampleBatch 1 2 :=
    ⟨fun l ↦ if l = 0 then (fun _ ↦ true) else (fun _ ↦ false), fun _ ↦ 1⟩
  have h0f : P.IsFeasible (B.samples 0) := by
    rw [BLP.isFeasible_iff]
    funext j
    fin_cases j
    simp [P, B, Matrix.mulVec, dotProduct]
  have h0p : P.A *ᵥ toBinary (B.samples 0) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [P, B, Matrix.mulVec, dotProduct] at h0
  have h1f : ¬ P.IsFeasible (B.samples 1) := by
    rw [BLP.isFeasible_iff_forall]
    intro h
    have h0 := h 0
    simp [P, B, Matrix.mulVec, dotProduct] at h0
  have h1p : P.A *ᵥ toBinary (B.samples 1) = 0 := by
    funext j
    fin_cases j
    simp [P, B, Matrix.mulVec, dotProduct]
  refine ⟨P, B, ?_, ?_, ?_, ?_, ?_⟩
  · exact (P.mem_feasibleSampleIndices B 0).mpr h0f
  · rw [P.mem_paperFeasibleSampleIndices]; exact h0p
  · rw [P.mem_feasibleSampleIndices]; exact h1f
  · exact (P.mem_paperFeasibleSampleIndices B 1).mpr h1p
  · intro heq
    have h0mem : (0 : Fin 2) ∈ P.paperFeasibleSampleIndices B :=
      heq ▸ (P.mem_feasibleSampleIndices B 0).mpr h0f
    exact h0p ((P.mem_paperFeasibleSampleIndices B 0).mp h0mem)

/-! ### Constraint updates, Algorithm 1 termination, and Appendix C threshold regimes -/

section ConstraintUpdates

variable {m n s : ℕ}

/-- Remaining (unadded) constraint index set `R = Iᶜ` (`main.tex:279`). -/
def remainingConstraints (I : Finset (Fin m)) : Finset (Fin m) :=
  Iᶜ

@[simp] theorem mem_remainingConstraints (I : Finset (Fin m)) (j : Fin m) :
    j ∈ remainingConstraints I ↔ j ∉ I := by
  simp [remainingConstraints]

/-- Binary constraint selection vector `τ_j = 1` iff `ν_j ≥ t` and `j ∉ I` (`main.tex:283-286`). -/
noncomputable def selectionVector (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) : Fin m → ℝ := by
  classical
  exact fun j ↦ if ν j ≥ t ∧ j ∉ I then 1 else 0

/-- Newly added constraint indices `{j ∉ I | ν_j ≥ t}` (`main.tex:283-286`). -/
noncomputable def addedConstraints (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun j ↦ ν j ≥ t ∧ j ∉ I)

/-- Updated active constraint index set after one constraint-generation step. -/
noncomputable def nextActiveSet (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    Finset (Fin m) :=
  I ∪ addedConstraints I ν t

@[simp] theorem mem_addedConstraints (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    j ∈ addedConstraints I ν t ↔ ν j ≥ t ∧ j ∉ I := by
  classical
  simp [addedConstraints]

@[simp] theorem mem_nextActiveSet (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) (j : Fin m) :
    j ∈ nextActiveSet I ν t ↔ j ∈ I ∨ (ν j ≥ t ∧ j ∉ I) := by
  simp [nextActiveSet]

/-- The active constraint set grows monotonically: `I ⊆ nextActiveSet I ν t`. -/
theorem subset_nextActiveSet (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    I ⊆ nextActiveSet I ν t :=
  Finset.subset_union_left

/-- The remaining constraint set shrinks monotonically. -/
theorem remainingConstraints_nextActiveSet_subset (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    remainingConstraints (nextActiveSet I ν t) ⊆ remainingConstraints I := by
  intro j hj
  rw [mem_remainingConstraints] at hj ⊢
  exact fun hI ↦ hj (subset_nextActiveSet I ν t hI)

/-- Matrix update identity `Â⁽ᵏ⁾ = Â⁽ᵏ⁻¹⁾ + diag(τ⁽ᵏ⁾) A` (`main.tex:291`). -/
theorem selectA_nextActiveSet (P : BLP m n) (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    P.selectA (nextActiveSet I ν t) =
      P.selectA I + Matrix.diagonal (selectionVector I ν t) * P.A := by
  classical
  ext j i
  rw [Matrix.add_apply, Matrix.diagonal_mul]
  by_cases hI : j ∈ I
  · have hnext : j ∈ nextActiveSet I ν t := subset_nextActiveSet I ν t hI
    simp [hI, hnext, selectionVector]
  · by_cases hν : ν j ≥ t
    · have hnext : j ∈ nextActiveSet I ν t := (mem_nextActiveSet I ν t j).mpr (Or.inr ⟨hν, hI⟩)
      simp [hI, hν, hnext, selectionVector]
    · have hnext : j ∉ nextActiveSet I ν t := by
        rw [mem_nextActiveSet]
        tauto
      simp [hI, hν, hnext, selectionVector]

/-- Right-hand side update identity `b̂⁽ᵏ⁾ = b̂⁽ᵏ⁻¹⁾ + diag(τ⁽ᵏ⁾) b` (`main.tex:296`). -/
theorem selectB_nextActiveSet (P : BLP m n) (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ) :
    P.selectB (nextActiveSet I ν t) =
      P.selectB I + Matrix.diagonal (selectionVector I ν t) *ᵥ P.b := by
  classical
  ext j
  rw [Pi.add_apply, Matrix.mulVec_diagonal]
  by_cases hI : j ∈ I
  · have hnext : j ∈ nextActiveSet I ν t := subset_nextActiveSet I ν t hI
    simp [hI, hnext, selectionVector]
  · by_cases hν : ν j ≥ t
    · have hnext : j ∈ nextActiveSet I ν t := (mem_nextActiveSet I ν t j).mpr (Or.inr ⟨hν, hI⟩)
      simp [hI, hν, hnext, selectionVector]
    · have hnext : j ∉ nextActiveSet I ν t := by
        rw [mem_nextActiveSet]
        tauto
      simp [hI, hν, hnext, selectionVector]

/-- Whenever at least one new constraint is selected, the number of remaining constraints
strictly decreases. -/
theorem card_remaining_lt_of_added_nonempty (I : Finset (Fin m)) (ν : Fin m → ℝ) (t : ℝ)
    (hadd : (addedConstraints I ν t).Nonempty) :
    (remainingConstraints (nextActiveSet I ν t)).card < (remainingConstraints I).card := by
  obtain ⟨j₀, hj₀⟩ := hadd
  rw [mem_addedConstraints] at hj₀
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨remainingConstraints_nextActiveSet_subset I ν t, ?_⟩)
  intro heq
  have hj_in : j₀ ∈ remainingConstraints I := (mem_remainingConstraints I j₀).mpr hj₀.2
  rw [← heq, mem_remainingConstraints, mem_nextActiveSet] at hj_in
  exact hj_in (Or.inr hj₀)

/-- **Algorithm 1 finite termination bound** (`main.tex:305-326`): any constraint-generation run
starting from `I 0 = ∅` that adds at least one new constraint whenever `I k ≠ Finset.univ`
reaches the full constraint set `I k = Finset.univ` in at most `m` iterations. -/
theorem constraintGen_reaches_full_within_m (I : ℕ → Finset (Fin m)) (h0 : I 0 = ∅)
    (hstep : ∀ k, I k ≠ Finset.univ → I k ⊂ I (k + 1)) :
    ∃ k ≤ m, I k = Finset.univ := by
  by_contra hno
  push Not at hno
  have hcard : ∀ k ≤ m, k ≤ (I k).card := by
    intro k hk
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have hne : I k ≠ Finset.univ := hno k hk_le
      have hlt : (I k).card < (I (k + 1)).card := Finset.card_lt_card (hstep k hne)
      have ih' := ih hk_le
      omega
  have hm_le : m ≤ (I m).card := hcard m le_rfl
  have hm_card : (I m).card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (I m)
  have heq : I m = Finset.univ :=
    Finset.eq_univ_of_card (I m) (by rw [Fintype.card_fin]; omega)
  exact hno m le_rfl heq

/-! ### Appendix C: Corner values of the threshold `t` (`\label{app:tvalue}`) -/

/-- **Appendix C, case 1 (`t = 0`)** (`main.tex:573`): setting `t = 0` adds all remaining
constraints in a single step, yielding `nextActiveSet I ν 0 = Finset.univ`. -/
theorem addedConstraints_t_eq_zero (P : BLP m n) (B : SampleBatch n s) (I : Finset (Fin m)) :
    addedConstraints I (P.violationScore B) 0 = remainingConstraints I ∧
      nextActiveSet I (P.violationScore B) 0 = Finset.univ := by
  have hadd : addedConstraints I (P.violationScore B) 0 = remainingConstraints I := by
    ext j
    simp [P.violationScore_nonneg B j]
  refine ⟨hadd, ?_⟩
  ext j
  rw [nextActiveSet, hadd, remainingConstraints]
  simp

/-- **Appendix C, case 2 (`0 < t ≤ 1 / q`)** (`main.tex:575`): setting `t` in `(0, 1 / q]`
selects precisely the unadded constraints violated by at least one positive-count sample. -/
theorem mem_addedConstraints_t_small_pos (P : BLP m n) (B : SampleBatch n s)
    (hq : 0 < B.totalSamples) (I : Finset (Fin m)) {t : ℝ} (ht0 : 0 < t)
    (htq : t ≤ 1 / (B.totalSamples : ℝ)) (j : Fin m) :
    j ∈ addedConstraints I (P.violationScore B) t ↔
      j ∈ remainingConstraints I ∧
        ∃ l : Fin s, 0 < B.counts l ∧ (P.A *ᵥ toBinary (B.samples l)) j ≠ P.b j := by
  have hq_pos : (0 : ℝ) < (B.totalSamples : ℝ) := Nat.cast_pos.mpr hq
  rw [mem_addedConstraints, mem_remainingConstraints, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hge
    have hpos : 0 < P.violationScore B j := lt_of_lt_of_le ht0 hge
    have hne : P.violationScore B j ≠ 0 := ne_of_gt hpos
    have hnotall : ¬ ∀ l : Fin s, 0 < B.counts l → (P.A *ᵥ toBinary (B.samples l)) j = P.b j :=
      mt (P.violationScore_eq_zero_iff B hq j).mpr hne
    push Not at hnotall
    exact hnotall
  · rintro ⟨l, hl_pos, hl_viol⟩
    have hcnt_pos : 0 < P.violationCount B j := by
      classical
      rw [BLP.violationCount]
      have hle : (if (P.A *ᵥ toBinary (B.samples l)) j ≠ P.b j then B.counts l else 0) ≤
          ∑ l' : Fin s, if (P.A *ᵥ toBinary (B.samples l')) j ≠ P.b j then B.counts l' else 0 :=
        Finset.single_le_sum
          (f := fun l' : Fin s ↦
            if (P.A *ᵥ toBinary (B.samples l')) j ≠ P.b j then B.counts l' else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
      have hite : (if (P.A *ᵥ toBinary (B.samples l)) j ≠ P.b j then B.counts l else 0) =
          B.counts l := by
        simp [hl_viol]
      rw [hite] at hle
      omega
    have hcnt_ge : (1 : ℝ) ≤ (P.violationCount B j : ℝ) := by
      exact_mod_cast hcnt_pos
    rw [P.violationScore_eq_count_div B j]
    calc
      t ≤ 1 / (B.totalSamples : ℝ) := htq
      _ ≤ (P.violationCount B j : ℝ) / (B.totalSamples : ℝ) :=
        div_le_div_of_nonneg_right hcnt_ge (le_of_lt hq_pos)

/-- Maximum violation score `‖ν‖_∞ = max_j ν_j` (`main.tex:274, 577`). -/
def maxViolationScore (hm : 0 < m) (ν : Fin m → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) ν

/-- **Appendix C, case 3 (`t = ‖ν‖_∞`)** (`main.tex:577`): setting `t = max_j ν_j` selects
precisely the unadded constraints achieving the maximum violation score. -/
theorem mem_addedConstraints_t_eq_max (hm : 0 < m) (I : Finset (Fin m)) (ν : Fin m → ℝ)
    (j : Fin m) :
    j ∈ addedConstraints I ν (maxViolationScore hm ν) ↔
      j ∈ remainingConstraints I ∧ ν j = maxViolationScore hm ν := by
  rw [mem_addedConstraints, mem_remainingConstraints, and_comm]
  refine and_congr_right fun _ ↦ ?_
  have hle : ν j ≤ maxViolationScore hm ν :=
    Finset.le_sup' ν (Finset.mem_univ j)
  constructor
  · intro hge
    exact le_antisymm hle hge
  · intro heq
    exact ge_of_eq heq

/-- When a unique unadded constraint `j₀ ∉ I` achieves `max_j ν_j`, setting `t = max_j ν_j`
adds exactly `{j₀}` (`main.tex:577`). -/
theorem addedConstraints_t_eq_max_singleton (hm : 0 < m) (I : Finset (Fin m)) (ν : Fin m → ℝ)
    (j₀ : Fin m) (hj₀ : j₀ ∈ remainingConstraints I)
    (hmax : ν j₀ = maxViolationScore hm ν)
    (huniq : ∀ j ∈ remainingConstraints I, ν j = maxViolationScore hm ν → j = j₀) :
    addedConstraints I ν (maxViolationScore hm ν) = {j₀} := by
  ext j
  rw [mem_addedConstraints_t_eq_max hm I ν j, Finset.mem_singleton]
  constructor
  · rintro ⟨hjR, hjmax⟩
    exact huniq j hjR hjmax
  · rintro rfl
    exact ⟨hj₀, hmax⟩

end ConstraintUpdates

end Papers.arxiv_2503_21222
