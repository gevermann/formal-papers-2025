module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Robertson, Sanmi Koyejo, "Let's
   Measure Information Step-by-Step: AI-Based Evaluation Beyond Vibes", arXiv:2508.05469 (v4),
   https://arxiv.org/abs/2508.05469. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.FDivergence.MutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2508_05469.EmpiricalType
public import Papers.arxiv_2508_05469.TvdAndChannels

import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Type-Based Hypothesis Tests and Variational TVD-MI Bounds

This module formalizes binary and categorical hypothesis tests acting on finite-sample empirical
joint types (`EmpiricalJointType α β`) or single pairs (`α × β`), their Youden's $J$ statistics
(`TPR + TNR - 1`), single-sample variational upper bounds by normalized total-variation mutual
information (`tvdMutualInfo`), Tsybakov Definition 2.4 Scheffé-separator tightness for single-pair
tests, and a concrete non-vacuity witness on `balancedSymmChannel`.

## Main declarations

* Binary empirical-type tests: `typeTestTpr`, `typeTestTpr_def`, `typeTestTnr`, `typeTestTnr_def`,
  `typeTestYoudenJ`, `typeTestYoudenJ_def`, `typeTestYoudenJ_le_probTvDist_pi_of_measurableSet`,
  `typeTestYoudenJ_le_probTvDist_pi`, `typeTestYoudenJ_le_mul_probTvDist`,
  `typeTestYoudenJ_one_le_probTvDist`, `typeTestYoudenJ_one_le_tvdMutualInfo`,
  `typeTestYoudenJ_one_eq_zero`.
* Categorical empirical-type tests: `typeTestTprIn`, `typeTestTprIn_def`, `typeTestTnrIn`,
  `typeTestTnrIn_def`, `typeTestYoudenJIn`, `typeTestYoudenJIn_def`, `typeTestYoudenJIn_eq`,
  `typeTestYoudenJIn_le_probTvDist_pi`, `typeTestYoudenJIn_le_mul_probTvDist`,
  `typeTestYoudenJIn_one_le_tvdMutualInfo`, `typeTestYoudenJIn_one_eq_zero`.
* Single-pair tests & Scheffé tightness: `pairTestTpr`, `pairTestTpr_def`, `pairTestTnr`,
  `pairTestTnr_def`, `pairTestYoudenJ`, `pairTestYoudenJ_def`, `pairTestYoudenJ_le_tvdMutualInfo`,
  `exists_pairTestYoudenJ_eq_tvdMutualInfo`, `pairTestTprIn`, `pairTestTprIn_def`,
  `pairTestTnrIn`, `pairTestTnrIn_def`, `pairTestYoudenJIn`, `pairTestYoudenJIn_def`,
  `pairTestYoudenJIn_eq`, `pairTestYoudenJIn_le_tvdMutualInfo`,
  `pairTestYoudenJ_nonvacuity_witness`.

## Source correspondence

Formalizes `Lets_Measure.tex` (`arXiv:2508.05469v4`, Eqs. `(3)`–`(4)`).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2508_05469

/-! ### Binary empirical-type hypothesis tests -/

section BinaryTypeTests

/-- True positive rate of a binary type-based hypothesis test `r : EmpiricalJointType α β → Bool`
on `N` i.i.d. draws from the joint distribution `P`. -/
noncomputable def typeTestTpr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) : ℝ :=
  (Measure.pi fun _ : Fin N ↦ P).real {S : Fin N → α × β | r (empiricalJointType S) = true}

/-- Definitional unfolding of `typeTestTpr`. -/
theorem typeTestTpr_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) :
    typeTestTpr P N r =
      (Measure.pi fun _ : Fin N ↦ P).real
        {S : Fin N → α × β | r (empiricalJointType S) = true} := by
  rfl

/-- True negative rate of a binary type-based hypothesis test `r : EmpiricalJointType α β → Bool`
on `N` i.i.d. draws from the product of marginals `P.fst.prod P.snd`. -/
noncomputable def typeTestTnr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) : ℝ :=
  (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd).real
    {S : Fin N → α × β | r (empiricalJointType S) = false}

/-- Definitional unfolding of `typeTestTnr`. -/
theorem typeTestTnr_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) :
    typeTestTnr P N r =
      (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd).real
        {S : Fin N → α × β | r (empiricalJointType S) = false} := by
  rfl

/-- Youden's $J$ statistic `typeTestTpr P N r + typeTestTnr P N r - 1` achieved by a type-based
binary hypothesis test `r` on `N` i.i.d. draws. -/
noncomputable def typeTestYoudenJ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) : ℝ :=
  typeTestTpr P N r + typeTestTnr P N r - 1

/-- Definitional unfolding of `typeTestYoudenJ`. -/
theorem typeTestYoudenJ_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P N r = typeTestTpr P N r + typeTestTnr P N r - 1 := by
  rfl

/-- For any measurable acceptance event of a binary type-based test `r`, `typeTestYoudenJ P N r`
is bounded above by the normalized total-variation distance between the $N$-fold i.i.d. product
measures `P^{⊗ N}` and `(P₁ ⊗ P₂)^{⊗ N}`. -/
theorem typeTestYoudenJ_le_probTvDist_pi_of_measurableSet {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (N : ℕ)
    (r : EmpiricalJointType α β → Bool)
    (hr : MeasurableSet {S : Fin N → α × β | r (empiricalJointType S) = true}) :
    typeTestYoudenJ P N r ≤
      probTvDist (Measure.pi fun _ : Fin N ↦ P)
        (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd) := by
  let E : Set (Fin N → α × β) := {S : Fin N → α × β | r (empiricalJointType S) = true}
  let Ppi : Measure (Fin N → α × β) := Measure.pi fun _ : Fin N ↦ P
  let Qpi : Measure (Fin N → α × β) := Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd
  have hEc : {S : Fin N → α × β | r (empiricalJointType S) = false} = Eᶜ := by
    ext S
    simp [E]
  have hQ : Qpi.real Eᶜ = 1 - Qpi.real E := probReal_compl_eq_one_sub hr
  have hdiff : typeTestYoudenJ P N r = Ppi.real E - Qpi.real E := by
    rw [typeTestYoudenJ_def, typeTestTpr_def, typeTestTnr_def]
    change Ppi.real E + Qpi.real {S : Fin N → α × β | r (empiricalJointType S) = false} - 1 = _
    rw [hEc, hQ]
    ring
  rw [hdiff]
  exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist Ppi Qpi hr)

/-- On countable discrete spaces, `typeTestYoudenJ P N r` is bounded above by the normalized
total-variation distance between the $N$-fold i.i.d. product measures `P^{⊗ N}` and
`(P₁ ⊗ P₂)^{⊗ N}`. -/
theorem typeTestYoudenJ_le_probTvDist_pi {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (N : ℕ)
    (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P N r ≤
      probTvDist (Measure.pi fun _ : Fin N ↦ P)
        (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd) := by
  have := @measurableSingletonClass_pi_fin (α × β) N _ inferInstance
  exact typeTestYoudenJ_le_probTvDist_pi_of_measurableSet P N r
    (Set.to_countable _).measurableSet

/-- On finite spaces with measurable singletons, `typeTestYoudenJ P N r` is at most
`N * probTvDist P (P.fst.prod P.snd)`. -/
theorem typeTestYoudenJ_le_mul_probTvDist {α β : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (N : ℕ)
    (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P N r ≤ (N : ℝ) * probTvDist P (P.fst.prod P.snd) :=
  (typeTestYoudenJ_le_probTvDist_pi P N r).trans (probTvDist_pi_le_mul P (P.fst.prod P.snd) N)

/-- For a single-sample type test (`N = 1`) on countable discrete spaces, `typeTestYoudenJ P 1 r`
is bounded above by `probTvDist P (P.fst.prod P.snd)`. -/
theorem typeTestYoudenJ_one_le_probTvDist {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P 1 r ≤ probTvDist P (P.fst.prod P.snd) := by
  let E' : Set (α × β) := {p : α × β | r (empiricalJointType fun _ : Fin 1 ↦ p) = true}
  let E : Set (Fin 1 → α × β) := {S : Fin 1 → α × β | r (empiricalJointType S) = true}
  have hE' : MeasurableSet E' := (Set.to_countable E').measurableSet
  have hE_pre : E = Function.eval 0 ⁻¹' E' := by
    ext S
    have hS : (fun _ : Fin 1 ↦ S 0) = S := funext fun k ↦ congrArg S (Subsingleton.elim 0 k)
    change r (empiricalJointType S) = true ↔ r (empiricalJointType fun _ : Fin 1 ↦ S 0) = true
    rw [hS]
  have heval (μ : Measure (α × β)) [IsProbabilityMeasure μ] :
      (Measure.pi fun _ : Fin 1 ↦ μ).real E = μ.real E' := by
    rw [hE_pre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0) hE',
      (measurePreserving_eval (fun _ : Fin 1 ↦ μ) 0).map_eq, ← measureReal_def]
  have hEc : {S : Fin 1 → α × β | r (empiricalJointType S) = false} = Eᶜ := by
    ext S
    simp [E]
  have hE_meas : MeasurableSet E := hE_pre ▸ hE'.preimage (measurable_pi_apply 0)
  have hdiff : typeTestYoudenJ P 1 r = P.real E' - (P.fst.prod P.snd).real E' := by
    rw [typeTestYoudenJ_def, typeTestTpr_def, typeTestTnr_def]
    change (Measure.pi fun _ : Fin 1 ↦ P).real E +
        (Measure.pi fun _ : Fin 1 ↦ P.fst.prod P.snd).real
          {S : Fin 1 → α × β | r (empiricalJointType S) = false} - 1 = _
    rw [hEc, probReal_compl_eq_one_sub hE_meas, heval P, heval (P.fst.prod P.snd)]
    ring
  rw [hdiff]
  exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P (P.fst.prod P.snd) hE')

/-- For a single-sample type test (`N = 1`) on countable discrete spaces, `typeTestYoudenJ P 1 r`
is bounded above by `(tvdMutualInfo P).toReal`. -/
theorem typeTestYoudenJ_one_le_tvdMutualInfo {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P 1 r ≤ (tvdMutualInfo P).toReal := by
  rw [tvdMutualInfo_toReal_eq_probTvDist]
  exact typeTestYoudenJ_one_le_probTvDist P r

/-- For sample size `N = 1`, every binary type-based hypothesis test `r` has zero Youden's
$J$ statistic (`typeTestYoudenJ P 1 r = 0`) because all single-pair samples share the same
empirical joint type. -/
theorem typeTestYoudenJ_one_eq_zero {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : EmpiricalJointType α β → Bool) :
    typeTestYoudenJ P 1 r = 0 := by
  have hne : Nonempty (α × β) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : P Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr h, measure_empty]
    have h1 : P Set.univ = 1 := measure_univ
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨p₀⟩ := hne
  let S₀ : Fin 1 → α × β := fun _ ↦ p₀
  have hall : ∀ S : Fin 1 → α × β, empiricalJointType S = empiricalJointType S₀ :=
    fun S ↦ empiricalJointType_finOne_eq S S₀
  cases hr₀ : r (empiricalJointType S₀)
  · have ht : {S : Fin 1 → α × β | r (empiricalJointType S) = true} = ∅ := by
      ext S
      simp [hall S, hr₀]
    have hf : {S : Fin 1 → α × β | r (empiricalJointType S) = false} = Set.univ := by
      ext S
      simp [hall S, hr₀]
    rw [typeTestYoudenJ_def, typeTestTpr_def, typeTestTnr_def, ht, hf, measureReal_empty]
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 1 ↦ P.fst.prod P.snd) :=
      inferInstance
    rw [probReal_univ]
    ring
  · have ht : {S : Fin 1 → α × β | r (empiricalJointType S) = true} = Set.univ := by
      ext S
      simp [hall S, hr₀]
    have hf : {S : Fin 1 → α × β | r (empiricalJointType S) = false} = ∅ := by
      ext S
      simp [hall S, hr₀]
    rw [typeTestYoudenJ_def, typeTestTpr_def, typeTestTnr_def, ht, hf, measureReal_empty]
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 1 ↦ P) := inferInstance
    rw [probReal_univ]
    ring

end BinaryTypeTests

/-! ### Categorical empirical-type hypothesis tests -/

section CategoricalTypeTests

/-- True positive rate of a categorical type-based hypothesis test
`r : EmpiricalJointType α β → C` with acceptance set `A : Set C` on `N` i.i.d. draws from the
joint distribution `P`. -/
noncomputable def typeTestTprIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) : ℝ :=
  (Measure.pi fun _ : Fin N ↦ P).real {S : Fin N → α × β | r (empiricalJointType S) ∈ A}

/-- Definitional unfolding of `typeTestTprIn`. -/
theorem typeTestTprIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestTprIn P N r A =
      (Measure.pi fun _ : Fin N ↦ P).real
        {S : Fin N → α × β | r (empiricalJointType S) ∈ A} := by
  rfl

/-- True negative rate of a categorical type-based hypothesis test
`r : EmpiricalJointType α β → C` with acceptance set `A : Set C` on `N` i.i.d. draws from the
product of marginals `P.fst.prod P.snd`. -/
noncomputable def typeTestTnrIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) : ℝ :=
  (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd).real
    {S : Fin N → α × β | r (empiricalJointType S) ∉ A}

/-- Definitional unfolding of `typeTestTnrIn`. -/
theorem typeTestTnrIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestTnrIn P N r A =
      (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd).real
        {S : Fin N → α × β | r (empiricalJointType S) ∉ A} := by
  rfl

/-- Youden's $J$ statistic `typeTestTprIn P N r A + typeTestTnrIn P N r A - 1` achieved by a
categorical type-based hypothesis test `(r, A)` on `N` i.i.d. draws. -/
noncomputable def typeTestYoudenJIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) : ℝ :=
  typeTestTprIn P N r A + typeTestTnrIn P N r A - 1

/-- Definitional unfolding of `typeTestYoudenJIn`. -/
theorem typeTestYoudenJIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestYoudenJIn P N r A = typeTestTprIn P N r A + typeTestTnrIn P N r A - 1 := by
  rfl

/-- Any categorical type-based hypothesis test `(r, A)` has the same Youden's $J$ statistic as a
binary type-based test `rBool : EmpiricalJointType α β → Bool` indicating membership in `A`. -/
theorem typeTestYoudenJIn_eq {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (N : ℕ) (r : EmpiricalJointType α β → C) (A : Set C) :
    ∃ rBool : EmpiricalJointType α β → Bool,
      (∀ T, rBool T = true ↔ r T ∈ A) ∧
      typeTestYoudenJIn P N r A = typeTestYoudenJ P N rBool := by
  classical
  refine ⟨fun T ↦ decide (r T ∈ A), fun _ ↦ decide_eq_true_iff, ?_⟩
  have ht : {S : Fin N → α × β | decide (r (empiricalJointType S) ∈ A) = true} =
      {S : Fin N → α × β | r (empiricalJointType S) ∈ A} := by
    ext S; simp
  have hf : {S : Fin N → α × β | decide (r (empiricalJointType S) ∈ A) = false} =
      {S : Fin N → α × β | r (empiricalJointType S) ∉ A} := by
    ext S; simp
  rw [typeTestYoudenJIn_def, typeTestTprIn_def, typeTestTnrIn_def,
    typeTestYoudenJ_def, typeTestTpr_def, typeTestTnr_def, ht, hf]

/-- On countable discrete spaces, `typeTestYoudenJIn P N r A` is bounded above by the normalized
total-variation distance between `P^{⊗ N}` and `(P₁ ⊗ P₂)^{⊗ N}`. -/
theorem typeTestYoudenJIn_le_probTvDist_pi {α β C : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (N : ℕ)
    (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestYoudenJIn P N r A ≤
      probTvDist (Measure.pi fun _ : Fin N ↦ P)
        (Measure.pi fun _ : Fin N ↦ P.fst.prod P.snd) := by
  obtain ⟨rBool, _, hEq⟩ := typeTestYoudenJIn_eq P N r A
  rw [hEq]
  exact typeTestYoudenJ_le_probTvDist_pi P N rBool

/-- On finite spaces with measurable singletons, `typeTestYoudenJIn P N r A` is at most
`N * probTvDist P (P.fst.prod P.snd)`. -/
theorem typeTestYoudenJIn_le_mul_probTvDist {α β C : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (N : ℕ)
    (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestYoudenJIn P N r A ≤ (N : ℝ) * probTvDist P (P.fst.prod P.snd) := by
  obtain ⟨rBool, _, hEq⟩ := typeTestYoudenJIn_eq P N r A
  rw [hEq]
  exact typeTestYoudenJ_le_mul_probTvDist P N rBool

/-- For a single-sample categorical type test (`N = 1`) on countable discrete spaces,
`typeTestYoudenJIn P 1 r A` is bounded above by `(tvdMutualInfo P).toReal`. -/
theorem typeTestYoudenJIn_one_le_tvdMutualInfo {α β C : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestYoudenJIn P 1 r A ≤ (tvdMutualInfo P).toReal := by
  obtain ⟨rBool, _, hEq⟩ := typeTestYoudenJIn_eq P 1 r A
  rw [hEq]
  exact typeTestYoudenJ_one_le_tvdMutualInfo P rBool

/-- For sample size `N = 1`, every categorical type-based hypothesis test `(r, A)` has zero
Youden's $J$ statistic (`typeTestYoudenJIn P 1 r A = 0`). -/
theorem typeTestYoudenJIn_one_eq_zero {α β C : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : EmpiricalJointType α β → C) (A : Set C) :
    typeTestYoudenJIn P 1 r A = 0 := by
  obtain ⟨rBool, _, hEq⟩ := typeTestYoudenJIn_eq P 1 r A
  rw [hEq]
  exact typeTestYoudenJ_one_eq_zero P rBool

end CategoricalTypeTests

/-! ### Single-pair hypothesis tests and Scheffé-separator tightness -/

section SinglePairTests

/-- True positive rate of a binary single-pair hypothesis test `r : α × β → Bool` under the
joint distribution `P`. -/
noncomputable def pairTestTpr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) : ℝ :=
  P.real {p : α × β | r p = true}

/-- Definitional unfolding of `pairTestTpr`. -/
theorem pairTestTpr_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) :
    pairTestTpr P r = P.real {p : α × β | r p = true} := by
  rfl

/-- True negative rate of a binary single-pair hypothesis test `r : α × β → Bool` under the
product of marginals `P.fst.prod P.snd`. -/
noncomputable def pairTestTnr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) : ℝ :=
  (P.fst.prod P.snd).real {p : α × β | r p = false}

/-- Definitional unfolding of `pairTestTnr`. -/
theorem pairTestTnr_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) :
    pairTestTnr P r = (P.fst.prod P.snd).real {p : α × β | r p = false} := by
  rfl

/-- Youden's $J$ statistic `pairTestTpr P r + pairTestTnr P r - 1` achieved by a single-pair
binary hypothesis test `r : α × β → Bool`. -/
noncomputable def pairTestYoudenJ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) : ℝ :=
  pairTestTpr P r + pairTestTnr P r - 1

/-- Definitional unfolding of `pairTestYoudenJ`. -/
theorem pairTestYoudenJ_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → Bool) :
    pairTestYoudenJ P r = pairTestTpr P r + pairTestTnr P r - 1 := by
  rfl

/-- On countable discrete spaces, `pairTestYoudenJ P r` is bounded above by
`(tvdMutualInfo P).toReal`. -/
theorem pairTestYoudenJ_le_tvdMutualInfo {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (r : α × β → Bool) :
    pairTestYoudenJ P r ≤ (tvdMutualInfo P).toReal := by
  let E : Set (α × β) := {p : α × β | r p = true}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hEc : {p : α × β | r p = false} = Eᶜ := by
    ext p; simp [E]
  have hdiff : pairTestYoudenJ P r = P.real E - (P.fst.prod P.snd).real E := by
    rw [pairTestYoudenJ_def, pairTestTpr_def, pairTestTnr_def]
    change P.real E + (P.fst.prod P.snd).real {p : α × β | r p = false} - 1 = _
    rw [hEc, probReal_compl_eq_one_sub hE]
    ring
  rw [tvdMutualInfo_toReal_eq_probTvDist, hdiff]
  exact (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist P (P.fst.prod P.snd) hE)

private lemma measureReal_set_eq_tsum_ite {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsFiniteMeasure μ] (S : Set γ)
    [DecidablePred (· ∈ S)] :
    μ.real S = ∑' x : γ, if x ∈ S then μ.real {x} else 0 := by
  have hS : S = ⋃ x : γ, if x ∈ S then ({x} : Set γ) else ∅ := by
    ext y
    simp only [Set.mem_iUnion]
    exact ⟨fun hy ↦ ⟨y, by simp [hy]⟩, fun ⟨x, hx⟩ ↦ by
      split_ifs at hx with hxs; exacts [Set.mem_singleton_iff.mp hx ▸ hxs, False.elim hx]⟩
  have hdisj : Pairwise fun x y : γ ↦
      Disjoint (if x ∈ S then ({x} : Set γ) else ∅) (if y ∈ S then ({y} : Set γ) else ∅) :=
    fun x y hxy ↦ by dsimp only; split_ifs <;> simp [hxy]
  have hm : ∀ x : γ, MeasurableSet (if x ∈ S then ({x} : Set γ) else ∅) := fun x ↦ by
    split_ifs; exacts [measurableSet_singleton x, MeasurableSet.empty]
  have hμ : μ S = ∑' x : γ, if x ∈ S then μ {x} else 0 := by
    conv_lhs => rw [hS]
    rw [measure_iUnion hdisj hm]
    congr 1; ext x; split_ifs <;> simp
  rw [measureReal_def, hμ, ENNReal.tsum_toReal_eq]
  · congr 1; ext x; split_ifs <;> simp [measureReal_def]
  · intro x; split_ifs; exacts [measure_ne_top μ {x}, ENNReal.zero_ne_top]

private lemma summable_ite_measureReal_singleton {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsFiniteMeasure μ] (S : Set γ)
    [DecidablePred (· ∈ S)] :
    Summable fun x : γ ↦ if x ∈ S then μ.real {x} else 0 := by
  have hall : Summable fun x : γ ↦ μ.real {x} :=
    (summable_abs_measureReal_singleton_sub (μ := μ) (ν := 0)).congr fun x ↦ by
      simp [abs_of_nonneg measureReal_nonneg]
  exact hall.of_nonneg_of_le (fun x ↦ by split_ifs; exacts [measureReal_nonneg, le_rfl])
    (fun x ↦ by split_ifs; exacts [le_rfl, measureReal_nonneg])

/-- **Scheffé-separator tightness (Tsybakov Def. 2.4)**: on countable discrete spaces, the
maximum-likelihood threshold test `r p := decide ((P.fst.prod P.snd).real {p} ≤ P.real {p})`
attains equality `pairTestYoudenJ P r = (tvdMutualInfo P).toReal`. -/
theorem exists_pairTestYoudenJ_eq_tvdMutualInfo {α β : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] :
    ∃ r : α × β → Bool, pairTestYoudenJ P r = (tvdMutualInfo P).toReal := by
  classical
  let Q : Measure (α × β) := P.fst.prod P.snd
  let r : α × β → Bool := fun p ↦ decide (Q.real {p} ≤ P.real {p})
  refine ⟨r, ?_⟩
  let E : Set (α × β) := {p : α × β | r p = true}
  have hE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hEc : {p : α × β | r p = false} = Eᶜ := by
    ext p; simp [E]
  have hdiff : pairTestYoudenJ P r = P.real E - Q.real E := by
    rw [pairTestYoudenJ_def, pairTestTpr_def, pairTestTnr_def]
    change P.real E + Q.real {p : α × β | r p = false} - 1 = _
    rw [hEc, probReal_compl_eq_one_sub hE]
    ring
  have hP_E : P.real E = ∑' p : α × β, if p ∈ E then P.real {p} else 0 :=
    measureReal_set_eq_tsum_ite P E
  have hQ_E : Q.real E = ∑' p : α × β, if p ∈ E then Q.real {p} else 0 :=
    measureReal_set_eq_tsum_ite Q E
  have hP_Ec : P.real Eᶜ = ∑' p : α × β, if p ∈ Eᶜ then P.real {p} else 0 :=
    measureReal_set_eq_tsum_ite P Eᶜ
  have hQ_Ec : Q.real Eᶜ = ∑' p : α × β, if p ∈ Eᶜ then Q.real {p} else 0 :=
    measureReal_set_eq_tsum_ite Q Eᶜ
  have hpos_sum : P.real E - Q.real E =
      ∑' p : α × β, if p ∈ E then P.real {p} - Q.real {p} else 0 := by
    rw [hP_E, hQ_E, ← (summable_ite_measureReal_singleton P E).tsum_sub
      (summable_ite_measureReal_singleton Q E)]
    congr 1
    ext p
    split_ifs <;> ring
  have hneg_sum : Q.real Eᶜ - P.real Eᶜ =
      ∑' p : α × β, if p ∈ Eᶜ then Q.real {p} - P.real {p} else 0 := by
    rw [hQ_Ec, hP_Ec, ← (summable_ite_measureReal_singleton Q Eᶜ).tsum_sub
      (summable_ite_measureReal_singleton P Eᶜ)]
    congr 1
    ext p
    split_ifs <;> ring
  have hs1 : Summable fun p : α × β ↦ if p ∈ E then P.real {p} - Q.real {p} else 0 :=
    ((summable_ite_measureReal_singleton P E).sub
      (summable_ite_measureReal_singleton Q E)).congr fun p ↦ by split_ifs <;> ring
  have hs2 : Summable fun p : α × β ↦ if p ∈ Eᶜ then Q.real {p} - P.real {p} else 0 :=
    ((summable_ite_measureReal_singleton Q Eᶜ).sub
      (summable_ite_measureReal_singleton P Eᶜ)).congr fun p ↦ by split_ifs <;> ring
  have hsum_abs : (P.real E - Q.real E) + (Q.real Eᶜ - P.real Eᶜ) =
      ∑' p : α × β, |P.real {p} - Q.real {p}| := by
    rw [hpos_sum, hneg_sum, ← hs1.tsum_add hs2]
    congr 1
    ext p
    by_cases hp : p ∈ E
    · have hle : Q.real {p} ≤ P.real {p} := by
        simpa [E, r] using hp
      simp [hp, abs_of_nonneg (sub_nonneg.mpr hle)]
    · have hlt : P.real {p} < Q.real {p} := by
        simpa [E, r] using hp
      simp [hp, abs_of_neg (sub_neg.mpr hlt)]
  have h2 : (P.real E - Q.real E) + (Q.real Eᶜ - P.real Eᶜ) = 2 * (P.real E - Q.real E) := by
    rw [probReal_compl_eq_one_sub hE, probReal_compl_eq_one_sub hE]
    ring
  rw [tvdMutualInfo_toReal_eq_probTvDist, probTvDist_def, tvDist_eq_tsum_abs_singleton, hdiff]
  change P.real E - Q.real E = (1 / 2 : ℝ) * ∑' p : α × β, |P.real {p} - Q.real {p}|
  linarith

/-- True positive rate of a categorical single-pair hypothesis test `r : α × β → C` with
acceptance set `A : Set C` under the joint distribution `P`. -/
noncomputable def pairTestTprIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) : ℝ :=
  P.real {p : α × β | r p ∈ A}

/-- Definitional unfolding of `pairTestTprIn`. -/
theorem pairTestTprIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) :
    pairTestTprIn P r A = P.real {p : α × β | r p ∈ A} := by
  rfl

/-- True negative rate of a categorical single-pair hypothesis test `r : α × β → C` with
acceptance set `A : Set C` under the product of marginals `P.fst.prod P.snd`. -/
noncomputable def pairTestTnrIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) : ℝ :=
  (P.fst.prod P.snd).real {p : α × β | r p ∉ A}

/-- Definitional unfolding of `pairTestTnrIn`. -/
theorem pairTestTnrIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) :
    pairTestTnrIn P r A = (P.fst.prod P.snd).real {p : α × β | r p ∉ A} := by
  rfl

/-- Youden's $J$ statistic `pairTestTprIn P r A + pairTestTnrIn P r A - 1` achieved by a
single-pair categorical hypothesis test `(r, A)`. -/
noncomputable def pairTestYoudenJIn {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) : ℝ :=
  pairTestTprIn P r A + pairTestTnrIn P r A - 1

/-- Definitional unfolding of `pairTestYoudenJIn`. -/
theorem pairTestYoudenJIn_def {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) :
    pairTestYoudenJIn P r A = pairTestTprIn P r A + pairTestTnrIn P r A - 1 := by
  rfl

/-- Any categorical single-pair hypothesis test `(r, A)` has the same Youden's $J$ statistic as
a binary single-pair test `rBool : α × β → Bool` indicating membership in `A`. -/
theorem pairTestYoudenJIn_eq {α β C : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) (r : α × β → C) (A : Set C) :
    ∃ rBool : α × β → Bool,
      (∀ p, rBool p = true ↔ r p ∈ A) ∧
      pairTestYoudenJIn P r A = pairTestYoudenJ P rBool := by
  classical
  refine ⟨fun p ↦ decide (r p ∈ A), fun _ ↦ decide_eq_true_iff, ?_⟩
  have ht : {p : α × β | decide (r p ∈ A) = true} = {p : α × β | r p ∈ A} := by
    ext p; simp
  have hf : {p : α × β | decide (r p ∈ A) = false} = {p : α × β | r p ∉ A} := by
    ext p; simp
  rw [pairTestYoudenJIn_def, pairTestTprIn_def, pairTestTnrIn_def,
    pairTestYoudenJ_def, pairTestTpr_def, pairTestTnr_def, ht, hf]

/-- On countable discrete spaces, `pairTestYoudenJIn P r A` is bounded above by
`(tvdMutualInfo P).toReal`. -/
theorem pairTestYoudenJIn_le_tvdMutualInfo {α β C : Type*}
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (r : α × β → C) (A : Set C) :
    pairTestYoudenJIn P r A ≤ (tvdMutualInfo P).toReal := by
  obtain ⟨rBool, _, hEq⟩ := pairTestYoudenJIn_eq P r A
  rw [hEq]
  exact pairTestYoudenJ_le_tvdMutualInfo P rBool

end SinglePairTests

/-! ### Concrete non-vacuity witness -/

section NonvacuityWitness

/-- **Concrete non-vacuity witness for single-pair vs. single-sample type tests**: on
`P := balancedSymmChannel` (`3 / 8` diagonal, `1 / 8` off-diagonal) with diagonal test
`r p := decide (p.1 = p.2)`, `P` is a probability measure achieving
`pairTestTpr P r = 3 / 4`, `pairTestTnr P r = 1 / 2`, and
`pairTestYoudenJ P r = 1 / 4 = (tvdMutualInfo P).toReal > 0`, whereas every single-sample
type test (`N = 1`) has `typeTestYoudenJ P 1 (fun _ ↦ true) = 0`. -/
theorem pairTestYoudenJ_nonvacuity_witness :
    let P : Measure (Bool × Bool) := balancedSymmChannel
    let r : Bool × Bool → Bool := fun p ↦ decide (p.1 = p.2)
    IsProbabilityMeasure P ∧
      pairTestTpr P r = 3 / 4 ∧
      pairTestTnr P r = 1 / 2 ∧
      pairTestYoudenJ P r = 1 / 4 ∧
      (tvdMutualInfo P).toReal = 1 / 4 ∧
      pairTestYoudenJ P r = (tvdMutualInfo P).toReal ∧
      0 < pairTestYoudenJ P r ∧
      typeTestYoudenJ P 1 (fun _ ↦ true) = 0 := by
  let P : Measure (Bool × Bool) := balancedSymmChannel
  let r : Bool × Bool → Bool := fun p ↦ decide (p.1 = p.2)
  have htpr : pairTestTpr P r = 3 / 4 := by
    have hset : {p : Bool × Bool | r p = true} =
        ({(true, true)} : Set (Bool × Bool)) ∪ {(false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [r]
    rw [pairTestTpr_def, hset, measureReal_union (by simp) (measurableSet_singleton _)]
    change P.real {(true, true)} + P.real {(false, false)} = 3 / 4
    rw [balancedSymmChannel_real_singleton, balancedSymmChannel_real_singleton]; norm_num
  have htnr : pairTestTnr P r = 1 / 2 := by
    have hset : {p : Bool × Bool | r p = false} =
        ({(true, false)} : Set (Bool × Bool)) ∪ {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [r]
    rw [pairTestTnr_def, hset, measureReal_union (by simp) (measurableSet_singleton _)]
    change (P.fst.prod P.snd).real {(true, false)} +
        (P.fst.prod P.snd).real {(false, true)} = 1 / 2
    rw [balancedSymmChannel_prod_real_singleton, balancedSymmChannel_prod_real_singleton]
    norm_num
  have hj : pairTestYoudenJ P r = 1 / 4 := by
    rw [pairTestYoudenJ_def, htpr, htnr]; norm_num
  have htv : (tvdMutualInfo P).toReal = 1 / 4 := by
    rw [tvdMutualInfo_toReal_eq_probTvDist, balancedSymmChannel_probTvDist]
  exact ⟨inferInstance, htpr, htnr, hj, htv, hj.trans htv.symm, by rw [hj]; norm_num,
    typeTestYoudenJ_one_eq_zero P (fun _ ↦ true)⟩

end NonvacuityWitness

end Papers.arxiv_2508_05469
