module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhichao Chen, Zixu Li, "A cluster theory
   approach from mutation invariants to Diophantine equations", arXiv:2501.09435,
   https://arxiv.org/abs/2501.09435v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09435.RankTwoTables

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive Integer Points of the Markov and Related Mutation Invariants

Formalizes Section 5.1 of Chen--Li, *A cluster theory approach from mutation invariants to
Diophantine equations* (`arXiv:2501.09435`), together with direct proofs under standard Lean axioms
of the cited cluster-orbit and Diophantine results (`[CL24, Lemma 3.9]`, `[Lam16, Theorem 2.3]`,
and `[Aig13, Proposition 2.2]`):

1. **Rational mutation orbits and invariant preservation**: `IsClusterOrbitOf`, `IsAffine22Orbit`,
   `IsAffine14Orbit`, and `IsMarkovClusterOrbit`, single-step mutation formulas for `A(2, -2)`,
   `A(1, -4)`, and the Markov exchange matrix `TauCeti.markovExchangeMatrix`, and invariance of
   the corresponding rational invariants along `TauCeti.ClusterSeed.mutateWord`.
2. **Section 5.1 (Markov and reduced Markov integer points)**: cluster-orbit classification
   `affine22_solutions_from_one_one` (`[CL24, Lemma 3.9]`), Lemma 5.1
   (`exists_reducedMarkov_sol_iff`), cluster-orbit classification
   `markov_solutions_from_one_one_one` (`[Lam16, Theorem 2.3]`), Aigner's Theorem 5.2
   (`exists_markov_sol_iff`), Remark 5.3 (`markov_k_one_iff_div_three`), and pairwise
   coprimality of Markov triples (`markovTriple_pairwise_coprime`, `[Aig13, Proposition 2.2]`).

Section 5.2a (`A(1, -4)` and quadratic residue lemmas) is formalized in `LampeReducedPoints.lean`.
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Cluster Mutation Orbits over `ℚ` and Invariant Preservation -/

section MutationOrbits

/-- Reachability of a rational cluster tuple `x` from `x₀` by iterated seed mutation along a
finite word `w` starting at initial exchange matrix `B`. -/
def IsClusterOrbitOf {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x₀ x : Fin n → ℚ) : Prop :=
  ∃ w : List (Fin n), ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) ℚ).mutateWord w).x = x

theorem isClusterOrbitOf_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x₀ x : Fin n → ℚ) :
    IsClusterOrbitOf B x₀ x ↔
      ∃ w : List (Fin n),
        ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) ℚ).mutateWord w).x = x := Iff.rfl

@[simp, grind =]
theorem isClusterOrbitOf_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) (x₀ x : Fin n → ℚ) :
    IsClusterOrbitOf B x₀ x ↔
      ∃ w : List (Fin n),
        ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) ℚ).mutateWord w).x = x := Iff.rfl

/-- Cluster mutation orbit predicate for `A(2, -2)` (`rankTwoMatrix 2 2`) on `ℚ × ℚ`. -/
def IsAffine22Orbit (x₀ x : ℚ × ℚ) : Prop :=
  IsClusterOrbitOf (rankTwoMatrix 2 2)
    (fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2)
    (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2)

theorem isAffine22Orbit_def (x₀ x : ℚ × ℚ) :
    IsAffine22Orbit x₀ x ↔
      IsClusterOrbitOf (rankTwoMatrix 2 2)
        (fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2)
        (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2) := Iff.rfl

@[simp, grind =]
theorem isAffine22Orbit_iff (x₀ x : ℚ × ℚ) :
    IsAffine22Orbit x₀ x ↔
      ∃ w : List (Fin 2),
        ((⟨fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2,
          rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x =
          (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2) := Iff.rfl

/-- Cluster mutation orbit predicate for `A(1, -4)` (`rankTwoMatrix 1 4`) on `ℚ × ℚ`. -/
def IsAffine14Orbit (x₀ x : ℚ × ℚ) : Prop :=
  IsClusterOrbitOf (rankTwoMatrix 1 4)
    (fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2)
    (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2)

theorem isAffine14Orbit_def (x₀ x : ℚ × ℚ) :
    IsAffine14Orbit x₀ x ↔
      IsClusterOrbitOf (rankTwoMatrix 1 4)
        (fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2)
        (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2) := Iff.rfl

@[simp, grind =]
theorem isAffine14Orbit_iff (x₀ x : ℚ × ℚ) :
    IsAffine14Orbit x₀ x ↔
      ∃ w : List (Fin 2),
        ((⟨fun i : Fin 2 ↦ if i = 0 then x₀.1 else x₀.2,
          rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x =
          (fun i : Fin 2 ↦ if i = 0 then x.1 else x.2) := Iff.rfl

/-- Cluster mutation orbit predicate for the Markov exchange matrix
`TauCeti.markovExchangeMatrix` on `ℚ × ℚ × ℚ`. -/
def IsMarkovClusterOrbit (x₀ x : ℚ × ℚ × ℚ) : Prop :=
  IsClusterOrbitOf TauCeti.markovExchangeMatrix
    (fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2)
    (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2)

theorem isMarkovClusterOrbit_def (x₀ x : ℚ × ℚ × ℚ) :
    IsMarkovClusterOrbit x₀ x ↔
      IsClusterOrbitOf TauCeti.markovExchangeMatrix
        (fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2)
        (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2) := Iff.rfl

@[simp, grind =]
theorem isMarkovClusterOrbit_iff (x₀ x : ℚ × ℚ × ℚ) :
    IsMarkovClusterOrbit x₀ x ↔
      ∃ w : List (Fin 3),
        ((⟨fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2,
          TauCeti.markovExchangeMatrix⟩ :
            TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x =
          (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2) := Iff.rfl

private lemma clusterExchangeBinomial_neg_of_mutate_eq_neg {n : ℕ} {F : Type*} [Field F]
    {B : Matrix (Fin n) (Fin n) ℤ} (hmut : ∀ k : Fin n, matrixMutate B k = -B)
    (x : Fin n → F) (k : Fin n) :
    TauCeti.clusterExchangeBinomial x (-B) k = TauCeti.clusterExchangeBinomial x B k := by
  rw [← hmut k, matrixMutate_def]
  exact TauCeti.clusterExchangeBinomial_matrixMutation_same x B k

private lemma mutateWord_B_eq_or_neg {n : ℕ} {F : Type*} [Field F]
    {B : Matrix (Fin n) (Fin n) ℤ} (hmut : ∀ k : Fin n, matrixMutate B k = -B)
    (x₀ : Fin n → F) (w : List (Fin n)) :
    ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) F).mutateWord w).B = B ∨
      ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) F).mutateWord w).B = -B := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton u k ih =>
    rw [TauCeti.ClusterSeed.mutateWord_concat, TauCeti.ClusterSeed.mutate_B]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (by rw [← matrixMutate_def]; exact hmut k)
    · refine Or.inl ?_
      rw [← matrixMutate_def, matrixMutate_neg, hmut k, neg_neg]

/-- Appending a mutation index `k` updates the cluster tuple using `B` whenever
`matrixMutate B = -B`. -/
theorem mutateWord_concat_x_of_mutate_eq_neg {n : ℕ} {F : Type*} [Field F]
    {B : Matrix (Fin n) (Fin n) ℤ} (hmut : ∀ k : Fin n, matrixMutate B k = -B)
    (x₀ : Fin n → F) (w : List (Fin n)) (k : Fin n) :
    ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) F).mutateWord (w ++ [k])).x =
      TauCeti.clusterTupleMutation
        ((⟨x₀, B⟩ : TauCeti.ClusterSeed (Fin n) F).mutateWord w).x B k := by
  rw [TauCeti.ClusterSeed.mutateWord_concat, TauCeti.ClusterSeed.mutate_x]
  rcases mutateWord_B_eq_or_neg hmut x₀ w with hB | hB
  · rw [hB]
  · ext i
    rw [hB, TauCeti.clusterTupleMutation_apply, TauCeti.clusterTupleMutation_apply]
    split_ifs with hik
    · rw [clusterExchangeBinomial_neg_of_mutate_eq_neg hmut]
    · rfl

private lemma clusterExchangeBinomial_rankTwo_field {F : Type*} [Field F] {m n : ℤ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (x : Fin 2 → F) :
    TauCeti.clusterExchangeBinomial x (rankTwoMatrix m n) 0 = x 1 ^ n.toNat + 1 ∧
      TauCeti.clusterExchangeBinomial x (rankTwoMatrix m n) 1 = x 0 ^ m.toNat + 1 := by
  have hm_neg : m⁻ = 0 := negPart_eq_zero.mpr hm
  have hn_pos : (-n)⁺ = 0 := posPart_eq_zero.mpr (neg_nonpos.mpr hn)
  have hn_neg : (-n)⁻ = n := (negPart_of_nonpos (neg_nonpos.mpr hn)).trans (neg_neg n)
  have hm_pos : m⁺ = m := posPart_of_nonneg hm
  constructor
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hn_pos, hn_neg]; ring
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_two, hm_pos, hm_neg]

/-- Single-step mutation of `rankTwoMatrix 2 2` in direction `0` sends `x` to
`((x 1 ^ 2 + 1) / x 0, x 1)`. -/
theorem affine22_mutate_zero (x : Fin 2 → ℚ) :
    ((⟨x, rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutate 0).x =
      fun i : Fin 2 ↦ if i = 0 then (x 1 ^ 2 + 1) / x 0 else x 1 := by
  have h02 : (0 : ℤ) ≤ 2 := by decide
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp [(clusterExchangeBinomial_rankTwo_field h02 h02 x).1, inv_mul_eq_div]
  · simp

/-- Single-step mutation of `rankTwoMatrix 2 2` in direction `1` sends `x` to
`(x 0, (x 0 ^ 2 + 1) / x 1)`. -/
theorem affine22_mutate_one (x : Fin 2 → ℚ) :
    ((⟨x, rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutate 1).x =
      fun i : Fin 2 ↦ if i = 0 then x 0 else (x 0 ^ 2 + 1) / x 1 := by
  have h02 : (0 : ℤ) ≤ 2 := by decide
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp
  · simp [(clusterExchangeBinomial_rankTwo_field h02 h02 x).2, inv_mul_eq_div]

/-- Single-step mutation of `rankTwoMatrix 1 4` in direction `0` sends `x` to
`((x 1 ^ 4 + 1) / x 0, x 1)`. -/
theorem affine14_mutate_zero (x : Fin 2 → ℚ) :
    ((⟨x, rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutate 0).x =
      fun i : Fin 2 ↦ if i = 0 then (x 1 ^ 4 + 1) / x 0 else x 1 := by
  have h01 : (0 : ℤ) ≤ 1 := by decide
  have h04 : (0 : ℤ) ≤ 4 := by decide
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp [(clusterExchangeBinomial_rankTwo_field h01 h04 x).1, inv_mul_eq_div]
  · simp

/-- Single-step mutation of `rankTwoMatrix 1 4` in direction `1` sends `x` to
`(x 0, (x 0 + 1) / x 1)`. -/
theorem affine14_mutate_one (x : Fin 2 → ℚ) :
    ((⟨x, rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutate 1).x =
      fun i : Fin 2 ↦ if i = 0 then x 0 else (x 0 + 1) / x 1 := by
  have h01 : (0 : ℤ) ≤ 1 := by decide
  have h04 : (0 : ℤ) ≤ 4 := by decide
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp
  · simp [(clusterExchangeBinomial_rankTwo_field h01 h04 x).2, inv_mul_eq_div]

/-- Single-step mutation of `TauCeti.markovExchangeMatrix` in direction `0` computes
`TauCeti.markovMutate₀`. -/
theorem markov_mutate_zero (x : Fin 3 → ℚ) :
    ((⟨x, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 0).x =
      fun i : Fin 3 ↦
        if i = 0 then TauCeti.markovMutate₀ (x 0) (x 1) (x 2)
        else if i = 1 then x 1 else x 2 := by
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, TauCeti.markovMutate₀_def,
      inv_mul_eq_div]
    ring
  · simp
  · simp

/-- Single-step mutation of `TauCeti.markovExchangeMatrix` in direction `1` computes
`TauCeti.markovMutate₁`. -/
theorem markov_mutate_one (x : Fin 3 → ℚ) :
    ((⟨x, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 1).x =
      fun i : Fin 3 ↦
        if i = 0 then x 0
        else if i = 1 then TauCeti.markovMutate₁ (x 0) (x 1) (x 2) else x 2 := by
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, TauCeti.markovMutate₁_def,
      inv_mul_eq_div]
  · simp

/-- Single-step mutation of `TauCeti.markovExchangeMatrix` in direction `2` computes
`TauCeti.markovMutate₂`. -/
theorem markov_mutate_two (x : Fin 3 → ℚ) :
    ((⟨x, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 2).x =
      fun i : Fin 3 ↦
        if i = 0 then x 0 else if i = 1 then x 1
        else TauCeti.markovMutate₂ (x 0) (x 1) (x 2) := by
  ext i
  rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]
  fin_cases i
  · simp
  · simp
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, TauCeti.markovMutate₂_def,
      inv_mul_eq_div]
    ring

private lemma tuple_affine22_zero (x : Fin 2 → ℚ) :
    TauCeti.clusterTupleMutation x (rankTwoMatrix 2 2) 0 =
      fun i : Fin 2 ↦ if i = 0 then (x 1 ^ 2 + 1) / x 0 else x 1 :=
  affine22_mutate_zero x

private lemma tuple_affine22_one (x : Fin 2 → ℚ) :
    TauCeti.clusterTupleMutation x (rankTwoMatrix 2 2) 1 =
      fun i : Fin 2 ↦ if i = 0 then x 0 else (x 0 ^ 2 + 1) / x 1 :=
  affine22_mutate_one x

private lemma tuple_affine14_zero (x : Fin 2 → ℚ) :
    TauCeti.clusterTupleMutation x (rankTwoMatrix 1 4) 0 =
      fun i : Fin 2 ↦ if i = 0 then (x 1 ^ 4 + 1) / x 0 else x 1 :=
  affine14_mutate_zero x

private lemma tuple_affine14_one (x : Fin 2 → ℚ) :
    TauCeti.clusterTupleMutation x (rankTwoMatrix 1 4) 1 =
      fun i : Fin 2 ↦ if i = 0 then x 0 else (x 0 + 1) / x 1 :=
  affine14_mutate_one x

private lemma tuple_markov_zero (x : Fin 3 → ℚ) :
    TauCeti.clusterTupleMutation x TauCeti.markovExchangeMatrix 0 =
      fun i : Fin 3 ↦
        if i = 0 then TauCeti.markovMutate₀ (x 0) (x 1) (x 2)
        else if i = 1 then x 1 else x 2 :=
  markov_mutate_zero x

private lemma tuple_markov_one (x : Fin 3 → ℚ) :
    TauCeti.clusterTupleMutation x TauCeti.markovExchangeMatrix 1 =
      fun i : Fin 3 ↦
        if i = 0 then x 0
        else if i = 1 then TauCeti.markovMutate₁ (x 0) (x 1) (x 2) else x 2 :=
  markov_mutate_one x

private lemma tuple_markov_two (x : Fin 3 → ℚ) :
    TauCeti.clusterTupleMutation x TauCeti.markovExchangeMatrix 2 =
      fun i : Fin 3 ↦
        if i = 0 then x 0 else if i = 1 then x 1
        else TauCeti.markovMutate₂ (x 0) (x 1) (x 2) :=
  markov_mutate_two x

private lemma isAffine22Orbit_step_zero_gen {p q : ℚ × ℚ} (h : IsAffine22Orbit p q) :
    IsAffine22Orbit p ((q.2 ^ 2 + 1) / q.1, q.2) := by
  rw [isAffine22Orbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [0], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (by decide) (by decide)),
    hw, tuple_affine22_zero]
  ext i
  fin_cases i <;> rfl

private lemma isAffine22Orbit_step_one_gen {p q : ℚ × ℚ} (h : IsAffine22Orbit p q) :
    IsAffine22Orbit p (q.1, (q.1 ^ 2 + 1) / q.2) := by
  rw [isAffine22Orbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [1], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (by decide) (by decide)),
    hw, tuple_affine22_one]
  ext i
  fin_cases i <;> rfl

/-- One-step closure of `IsAffine14Orbit` under mutation in direction `0`. -/
theorem isAffine14Orbit_step_zero_gen {p q : ℚ × ℚ} (h : IsAffine14Orbit p q) :
    IsAffine14Orbit p ((q.2 ^ 4 + 1) / q.1, q.2) := by
  rw [isAffine14Orbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [0], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (by decide) (by decide)),
    hw, tuple_affine14_zero]
  ext i
  fin_cases i <;> rfl

/-- One-step closure of `IsAffine14Orbit` under mutation in direction `1`. -/
theorem isAffine14Orbit_step_one_gen {p q : ℚ × ℚ} (h : IsAffine14Orbit p q) :
    IsAffine14Orbit p (q.1, (q.1 + 1) / q.2) := by
  rw [isAffine14Orbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [1], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (by decide) (by decide)),
    hw, tuple_affine14_one]
  ext i
  fin_cases i <;> rfl

private lemma markov_mut_eq_neg (k : Fin 3) :
    matrixMutate TauCeti.markovExchangeMatrix k = -TauCeti.markovExchangeMatrix := by
  rw [matrixMutate_def]
  exact TauCeti.matrixMutation_markovExchangeMatrix k

private lemma isMarkovClusterOrbit_step_zero_gen {p q : ℚ × ℚ × ℚ}
    (h : IsMarkovClusterOrbit p q) :
    IsMarkovClusterOrbit p (TauCeti.markovMutate₀ q.1 q.2.1 q.2.2, q.2.1, q.2.2) := by
  rw [isMarkovClusterOrbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [0], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg markov_mut_eq_neg, hw, tuple_markov_zero]
  ext i
  fin_cases i <;> rfl

private lemma isMarkovClusterOrbit_step_one_gen {p q : ℚ × ℚ × ℚ}
    (h : IsMarkovClusterOrbit p q) :
    IsMarkovClusterOrbit p (q.1, TauCeti.markovMutate₁ q.1 q.2.1 q.2.2, q.2.2) := by
  rw [isMarkovClusterOrbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [1], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg markov_mut_eq_neg, hw, tuple_markov_one]
  ext i
  fin_cases i <;> rfl

private lemma isMarkovClusterOrbit_step_two_gen {p q : ℚ × ℚ × ℚ}
    (h : IsMarkovClusterOrbit p q) :
    IsMarkovClusterOrbit p (q.1, q.2.1, TauCeti.markovMutate₂ q.1 q.2.1 q.2.2) := by
  rw [isMarkovClusterOrbit_iff] at h ⊢
  obtain ⟨w, hw⟩ := h
  refine ⟨w ++ [2], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg markov_mut_eq_neg, hw, tuple_markov_two]
  ext i
  fin_cases i <;> rfl

/-- The `A(2, -2)` rational invariant `(x₁² + x₂² + 1) / (x₁ x₂)` is preserved along any
mutation word from any positive rational initial tuple `x₀`. -/
theorem affine22_invariant_mutateWord {x₀ : Fin 2 → ℚ} (hx₀ : ∀ i, 0 < x₀ i)
    (w : List (Fin 2)) :
    let x := ((⟨x₀, rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    (x 0 ^ 2 + x 1 ^ 2 + 1) / (x 0 * x 1) =
      (x₀ 0 ^ 2 + x₀ 1 ^ 2 + 1) / (x₀ 0 * x₀ 1) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    let s := (⟨x₀, rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord u
    have hs : ∀ i, 0 < s.x i := TauCeti.ClusterSeed.mutateWord_x_pos u hx₀
    have hstep :
        ((⟨x₀, rankTwoMatrix 2 2⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord (u ++ [k])).x =
          TauCeti.clusterTupleMutation s.x (rankTwoMatrix 2 2) k :=
      mutateWord_concat_x_of_mutate_eq_neg
        (matrixMutate_rankTwoMatrix (by decide) (by decide)) x₀ u k
    dsimp only
    rw [hstep]
    have h0ne : s.x 0 ≠ 0 := (hs 0).ne'
    have h1ne : s.x 1 ≠ 0 := (hs 1).ne'
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have hih : (s.x 0 ^ 2 + s.x 1 ^ 2 + 1) / (s.x 0 * s.x 1) =
        (x₀ 0 ^ 2 + x₀ 1 ^ 2 + 1) / (x₀ 0 * x₀ 1) := ih
    match k with
    | 0 =>
      rw [tuple_affine22_zero, ← hih]
      simp only [↓reduceIte, h10]
      field_simp
      ring
    | 1 =>
      rw [tuple_affine22_one, ← hih]
      simp only [↓reduceIte, h10]
      field_simp
      ring

/-- The `A(1, -4)` rational invariant `(x₂⁴ + x₁² + 2x₁ + 1) / (x₁ x₂²)` is preserved along any
mutation word from any positive rational initial tuple `x₀`. -/
theorem affine14_invariant_mutateWord {x₀ : Fin 2 → ℚ} (hx₀ : ∀ i, 0 < x₀ i)
    (w : List (Fin 2)) :
    let x := ((⟨x₀, rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    (x 1 ^ 4 + x 0 ^ 2 + 2 * x 0 + 1) / (x 0 * x 1 ^ 2) =
      (x₀ 1 ^ 4 + x₀ 0 ^ 2 + 2 * x₀ 0 + 1) / (x₀ 0 * x₀ 1 ^ 2) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    let s := (⟨x₀, rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord u
    have hs : ∀ i, 0 < s.x i := TauCeti.ClusterSeed.mutateWord_x_pos u hx₀
    have hstep :
        ((⟨x₀, rankTwoMatrix 1 4⟩ : TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord (u ++ [k])).x =
          TauCeti.clusterTupleMutation s.x (rankTwoMatrix 1 4) k :=
      mutateWord_concat_x_of_mutate_eq_neg
        (matrixMutate_rankTwoMatrix (by decide) (by decide)) x₀ u k
    dsimp only
    rw [hstep]
    have h0ne : s.x 0 ≠ 0 := (hs 0).ne'
    have h1ne : s.x 1 ≠ 0 := (hs 1).ne'
    have h01 : s.x 0 + 1 ≠ 0 := by linarith [hs 0]
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    have hih : (s.x 1 ^ 4 + s.x 0 ^ 2 + 2 * s.x 0 + 1) / (s.x 0 * s.x 1 ^ 2) =
        (x₀ 1 ^ 4 + x₀ 0 ^ 2 + 2 * x₀ 0 + 1) / (x₀ 0 * x₀ 1 ^ 2) := ih
    match k with
    | 0 =>
      rw [tuple_affine14_zero, ← hih]
      simp only [↓reduceIte, h10]
      field_simp
      ring
    | 1 =>
      rw [tuple_affine14_one, ← hih]
      simp only [↓reduceIte, h10]
      field_simp
      ring

/-- The Markov rational invariant `TauCeti.markovInvariant` is preserved along any mutation word
from any positive rational initial tuple `x₀`. -/
theorem markov_invariant_mutateWord {x₀ : Fin 3 → ℚ} (hx₀ : ∀ i, 0 < x₀ i)
    (w : List (Fin 3)) :
    let x :=
      ((⟨x₀, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x
    TauCeti.markovInvariant (x 0) (x 1) (x 2) =
      TauCeti.markovInvariant (x₀ 0) (x₀ 1) (x₀ 2) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    let s :=
      (⟨x₀, TauCeti.markovExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord u
    have hs : ∀ i, 0 < s.x i := TauCeti.ClusterSeed.mutateWord_x_pos u hx₀
    have hstep :
        ((⟨x₀, TauCeti.markovExchangeMatrix⟩ :
          TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord (u ++ [k])).x =
          TauCeti.clusterTupleMutation s.x TauCeti.markovExchangeMatrix k :=
      mutateWord_concat_x_of_mutate_eq_neg markov_mut_eq_neg x₀ u k
    dsimp only
    rw [hstep]
    have h0ne : s.x 0 ≠ 0 := (hs 0).ne'
    have h1ne : s.x 1 ≠ 0 := (hs 1).ne'
    have h2ne : s.x 2 ≠ 0 := (hs 2).ne'
    have h01 : s.x 0 ^ 2 + s.x 1 ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos (hs 0))
      (sq_pos_of_pos (hs 1))).ne'
    have h02 : s.x 0 ^ 2 + s.x 2 ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos (hs 0))
      (sq_pos_of_pos (hs 2))).ne'
    have h12 : s.x 1 ^ 2 + s.x 2 ^ 2 ≠ 0 := (add_pos (sq_pos_of_pos (hs 1))
      (sq_pos_of_pos (hs 2))).ne'
    match k with
    | 0 =>
      rw [tuple_markov_zero]
      exact (TauCeti.markovInvariant_markovMutate₀ h0ne h1ne h2ne h12).trans ih
    | 1 =>
      rw [tuple_markov_one]
      exact (TauCeti.markovInvariant_markovMutate₁ h0ne h1ne h2ne h02).trans ih
    | 2 =>
      rw [tuple_markov_two]
      exact (TauCeti.markovInvariant_markovMutate₂ h0ne h1ne h2ne h01).trans ih

end MutationOrbits

/-! ### 2. Section 5.1: Markov and Reduced Markov Integer Points -/

section Section5_1

/-- Characterization of positive integer solutions to `x₁² + x₂² + 1 = 3 x₁ x₂` as the
`A(2, -2)` cluster mutation orbit of `(1, 1)` (`[CL24, Lemma 3.9]`). -/
theorem affine22_solutions_from_one_one (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    x₁ ^ 2 + x₂ ^ 2 + 1 = 3 * x₁ * x₂ ↔ IsAffine22Orbit (1, 1) (x₁, x₂) := by
  constructor
  · intro heq
    induction hsum : x₁ + x₂ using Nat.strong_induction_on generalizing x₁ x₂ with
    | ind S ih =>
      have heqz : (x₁ : ℤ) ^ 2 + (x₂ : ℤ) ^ 2 + 1 = 3 * (x₁ : ℤ) * (x₂ : ℤ) := by
        exact_mod_cast heq
      rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
      · have hlt_mul : x₂ < 3 * x₁ := by nlinarith
        let x₂' : ℕ := 3 * x₁ - x₂
        have hx₂'_pos : 0 < x₂' := by dsimp [x₂']; omega
        have hx₂'_mul : x₂ * x₂' = x₁ ^ 2 + 1 := by
          have hz : (x₂ : ℤ) * (x₂' : ℤ) = (x₁ : ℤ) ^ 2 + 1 := by
            have hx2'z : (x₂' : ℤ) = 3 * (x₁ : ℤ) - (x₂ : ℤ) := by
              dsimp [x₂']; omega
            rw [hx2'z]
            linear_combination -heqz
          exact_mod_cast hz
        have hx₂'_lt : x₂' < x₂ := by
          by_contra hle
          push Not at hle
          nlinarith
        have heq' : x₁ ^ 2 + x₂' ^ 2 + 1 = 3 * x₁ * x₂' := by
          have hz : (x₁ : ℤ) ^ 2 + (x₂' : ℤ) ^ 2 + 1 = 3 * (x₁ : ℤ) * (x₂' : ℤ) := by
            have hx2'z : (x₂' : ℤ) = 3 * (x₁ : ℤ) - (x₂ : ℤ) := by
              dsimp [x₂']; omega
            rw [hx2'z]
            linear_combination heqz
          exact_mod_cast hz
        have horb' := ih (x₁ + x₂') (by omega) x₁ x₂' hx₁ hx₂'_pos heq' rfl
        have hstep := isAffine22Orbit_step_one_gen horb'
        have hmut : (((x₁ : ℚ) ^ 2 + 1) / (x₂' : ℚ)) = (x₂ : ℚ) := by
          have hx₂'q : (x₂' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₂'_pos.ne'
          rw [div_eq_iff hx₂'q]
          exact_mod_cast hx₂'_mul.symm
        simpa [hmut] using hstep
      · have hx1_eq : x₁ = 1 := by nlinarith
        subst hx1_eq
        rw [isAffine22Orbit_iff]
        refine ⟨[], ?_⟩
        ext i
        fin_cases i <;> simp
      · have hlt_mul : x₁ < 3 * x₂ := by nlinarith
        let x₁' : ℕ := 3 * x₂ - x₁
        have hx₁'_pos : 0 < x₁' := by dsimp [x₁']; omega
        have hx₁'_mul : x₁ * x₁' = x₂ ^ 2 + 1 := by
          have hz : (x₁ : ℤ) * (x₁' : ℤ) = (x₂ : ℤ) ^ 2 + 1 := by
            have hx1'z : (x₁' : ℤ) = 3 * (x₂ : ℤ) - (x₁ : ℤ) := by
              dsimp [x₁']; omega
            rw [hx1'z]
            linear_combination -heqz
          exact_mod_cast hz
        have hx₁'_lt : x₁' < x₁ := by
          by_contra hle
          push Not at hle
          nlinarith
        have heq' : x₁' ^ 2 + x₂ ^ 2 + 1 = 3 * x₁' * x₂ := by
          have hz : (x₁' : ℤ) ^ 2 + (x₂ : ℤ) ^ 2 + 1 = 3 * (x₁' : ℤ) * (x₂ : ℤ) := by
            have hx1'z : (x₁' : ℤ) = 3 * (x₂ : ℤ) - (x₁ : ℤ) := by
              dsimp [x₁']; omega
            rw [hx1'z]
            linear_combination heqz
          exact_mod_cast hz
        have horb' := ih (x₁' + x₂) (by omega) x₁' x₂ hx₁'_pos hx₂ heq' rfl
        have hstep := isAffine22Orbit_step_zero_gen horb'
        have hmut : (((x₂ : ℚ) ^ 2 + 1) / (x₁' : ℚ)) = (x₁ : ℚ) := by
          have hx₁'q : (x₁' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₁'_pos.ne'
          rw [div_eq_iff hx₁'q]
          exact_mod_cast hx₁'_mul.symm
        simpa [hmut] using hstep
  · rw [isAffine22Orbit_iff]
    rintro ⟨w, hw⟩
    have hinv := affine22_invariant_mutateWord
      (x₀ := fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 1)
      (fun i ↦ by fin_cases i <;> exact zero_lt_one) w
    dsimp only at hinv
    rw [hw] at hinv
    have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ↓reduceIte, one_pow, mul_one] at hinv
    have hq1 : (x₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₁.ne'
    have hq2 : (x₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₂.ne'
    have hmul : (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + 1 = 3 * (x₁ : ℚ) * (x₂ : ℚ) := by
      have hdiv := div_eq_iff (mul_ne_zero hq1 hq2) |>.mp hinv
      linear_combination hdiv
    exact_mod_cast hmul

private lemma reducedMarkov_ge_two_of_ge_four {k a b : ℕ} (hk : 4 ≤ k) (ha : 0 < a)
    (hb : 0 < b) (heq : a ^ 2 + b ^ 2 + 1 = k * a * b) : 2 ≤ a ∧ 2 ≤ b := by
  have one_ne : ∀ {y : ℕ}, 1 + y ^ 2 + 1 = k * 1 * y → False := by
    intro y heq1
    let h : ℕ := Int.natAbs (2 * (y : ℤ) - (k : ℤ))
    have hsq : h ^ 2 + 8 = k ^ 2 := by
      have hz : (h : ℤ) ^ 2 = (2 * (y : ℤ) - (k : ℤ)) ^ 2 := Int.natAbs_sq _
      have heqz : (1 : ℤ) + (y : ℤ) ^ 2 + 1 = (k : ℤ) * 1 * (y : ℤ) := by exact_mod_cast heq1
      zify
      linear_combination hz + 4 * heqz
    have hlt : h < k := by nlinarith
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with hm | hm
    · have : (k - 1) ^ 2 + 8 = k ^ 2 := by rw [← hm]; exact hsq
      zify [show 1 ≤ k by omega] at this
      have : 2 * (k : ℤ) = 9 := by linear_combination -this
      omega
    · have : h ≤ k - 2 := by omega
      have : h ^ 2 ≤ (k - 2) ^ 2 := Nat.pow_le_pow_left this 2
      have hk2 : (k - 2) ^ 2 + 8 < k ^ 2 := by zify [show 2 ≤ k by omega]; nlinarith
      omega
  constructor
  · by_contra ha2
    have ha1 : a = 1 := by omega
    rw [ha1, one_pow] at heq
    exact one_ne heq
  · by_contra hb2
    have hb1 : b = 1 := by omega
    rw [hb1, one_pow] at heq
    have heq' : 1 + a ^ 2 + 1 = k * 1 * a := by linarith
    exact one_ne heq'

/-- **Lemma 5.1**: The reduced Markov equation `x₁² + x₂² + 1 = k x₁ x₂` admits a positive
integer solution if and only if `k = 3`. -/
theorem exists_reducedMarkov_sol_iff (k : ℕ) :
    (∃ x₁ x₂ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ x₁ ^ 2 + x₂ ^ 2 + 1 = k * x₁ * x₂) ↔ k = 3 := by
  constructor
  · rintro ⟨a, b, ha, hb, heq⟩
    by_cases hk0 : k = 0
    · subst hk0; simp at heq
    by_cases hk12 : k = 1 ∨ k = 2
    · rcases hk12 with rfl | rfl <;> nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]
    by_cases hk3 : k = 3
    · exact hk3
    have hk4 : 4 ≤ k := by omega
    exfalso
    induction hsum : a + b using Nat.strong_induction_on generalizing a b with
    | ind S ih =>
      have ⟨ha2, hb2⟩ := reducedMarkov_ge_two_of_ge_four hk4 ha hb heq
      have heqz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 = (k : ℤ) * (a : ℤ) * (b : ℤ) := by
        exact_mod_cast heq
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have hlt_mul : b < k * a := by nlinarith
        let b' : ℕ := k * a - b
        have hb'_pos : 0 < b' := by dsimp [b']; omega
        have hb'z : (b' : ℤ) = (k : ℤ) * (a : ℤ) - (b : ℤ) := by dsimp [b']; omega
        have hb'_lt : b' < a := by
          have hmul : ((b : ℤ) - (a : ℤ)) * ((a : ℤ) - (b' : ℤ)) =
              ((k : ℤ) - 2) * (a : ℤ) ^ 2 - 1 := by
            rw [hb'z]
            linear_combination heqz
          have hpos : (0 : ℤ) < ((k : ℤ) - 2) * (a : ℤ) ^ 2 - 1 := by nlinarith
          nlinarith
        have heq' : a ^ 2 + b' ^ 2 + 1 = k * a * b' := by
          have hz : (a : ℤ) ^ 2 + (b' : ℤ) ^ 2 + 1 = (k : ℤ) * (a : ℤ) * (b' : ℤ) := by
            rw [hb'z]
            linear_combination heqz
          exact_mod_cast hz
        exact ih (a + b') (by omega) a b' ha hb'_pos heq' rfl
      · nlinarith
      · have hlt_mul : a < k * b := by nlinarith
        let a' : ℕ := k * b - a
        have ha'_pos : 0 < a' := by dsimp [a']; omega
        have ha'z : (a' : ℤ) = (k : ℤ) * (b : ℤ) - (a : ℤ) := by dsimp [a']; omega
        have ha'_lt : a' < b := by
          have hmul : ((a : ℤ) - (b : ℤ)) * ((b : ℤ) - (a' : ℤ)) =
              ((k : ℤ) - 2) * (b : ℤ) ^ 2 - 1 := by
            rw [ha'z]
            linear_combination heqz
          have hpos : (0 : ℤ) < ((k : ℤ) - 2) * (b : ℤ) ^ 2 - 1 := by nlinarith
          nlinarith
        have heq' : a' ^ 2 + b ^ 2 + 1 = k * a' * b := by
          have hz : (a' : ℤ) ^ 2 + (b : ℤ) ^ 2 + 1 = (k : ℤ) * (a' : ℤ) * (b : ℤ) := by
            rw [ha'z]
            linear_combination heqz
          exact_mod_cast hz
        exact ih (a' + b) (by omega) a' b ha'_pos hb heq' rfl
  · rintro rfl
    exact ⟨1, 1, zero_lt_one, zero_lt_one, by norm_num⟩

private lemma markov_eq_pair_of_le {a c : ℕ} (hc : 0 < c) (hca : c ≤ a)
    (heq : a ^ 2 + a ^ 2 + c ^ 2 = 3 * a * a * c) : a = 1 ∧ c = 1 := by
  by_cases hc1 : c = 1
  · subst hc1
    have ha1 : a = 1 := by nlinarith
    exact ⟨ha1, rfl⟩
  · have hc2 : 2 ≤ c := by omega
    exfalso
    nlinarith

private lemma markov_vieta_descent {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hba : b < a) (hca : c < a) (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) :
    let a' := 3 * b * c - a
    0 < a' ∧ a' < a ∧ a * a' = b ^ 2 + c ^ 2 ∧ a' ^ 2 + b ^ 2 + c ^ 2 = 3 * a' * b * c := by
  have heqz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
    exact_mod_cast heq
  have hlt_mul : a < 3 * b * c := by nlinarith
  let a' := 3 * b * c - a
  have ha'_pos : 0 < a' := by dsimp [a']; omega
  have ha'z : (a' : ℤ) = 3 * (b : ℤ) * (c : ℤ) - (a : ℤ) := by
    dsimp [a']; zify [hlt_mul.le]
  have hprod : a * a' = b ^ 2 + c ^ 2 := by
    have hz : (a : ℤ) * (a' : ℤ) = (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by
      rw [ha'z]
      linear_combination -heqz
    exact_mod_cast hz
  have ha'_lt : a' < a := by
    by_cases hcb : c ≤ b
    · have hmul : ((a : ℤ) - (b : ℤ)) * ((b : ℤ) - (a' : ℤ)) =
          (b : ℤ) ^ 2 * (3 * (c : ℤ) - 2) - (c : ℤ) ^ 2 := by
        rw [ha'z]
        linear_combination heqz
      have hnonneg : (0 : ℤ) ≤ (b : ℤ) ^ 2 * (3 * (c : ℤ) - 2) - (c : ℤ) ^ 2 := by
        by_cases hc1 : c = 1
        · subst hc1; nlinarith
        · have hc2 : 2 ≤ c := by omega
          nlinarith
      nlinarith
    · have hbc : b ≤ c := by omega
      have hmul : ((a : ℤ) - (c : ℤ)) * ((c : ℤ) - (a' : ℤ)) =
          (c : ℤ) ^ 2 * (3 * (b : ℤ) - 2) - (b : ℤ) ^ 2 := by
        rw [ha'z]
        linear_combination heqz
      have hnonneg : (0 : ℤ) ≤ (c : ℤ) ^ 2 * (3 * (b : ℤ) - 2) - (b : ℤ) ^ 2 := by
        by_cases hb1 : b = 1
        · subst hb1; nlinarith
        · have hb2 : 2 ≤ b := by omega
          nlinarith
      nlinarith
  have heq' : a' ^ 2 + b ^ 2 + c ^ 2 = 3 * a' * b * c := by
    have hz : (a' : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a' : ℤ) * (b : ℤ) * (c : ℤ) := by
      rw [ha'z]
      linear_combination heqz
    exact_mod_cast hz
  exact ⟨ha'_pos, ha'_lt, hprod, heq'⟩

/-- Characterization of positive integer Markov triples as the cluster mutation orbit of
`(1, 1, 1)` under `TauCeti.markovExchangeMatrix` (`[Lam16, Theorem 2.3]`). -/
theorem markov_solutions_from_one_one_one (x₁ x₂ x₃ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₃ : 0 < x₃) :
    x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃ ↔
      IsMarkovClusterOrbit (1, 1, 1) (x₁, x₂, x₃) := by
  constructor
  · intro heq
    induction hsum : x₁ + x₂ + x₃ using Nat.strong_induction_on generalizing x₁ x₂ x₃ with
    | ind S ih =>
      by_cases hmax1 : x₂ < x₁ ∧ x₃ < x₁
      · obtain ⟨ha'_pos, ha'_lt, hprod, heq'⟩ :=
          markov_vieta_descent hx₂ hx₃ hmax1.1 hmax1.2 heq
        let x₁' := 3 * x₂ * x₃ - x₁
        have horb' := ih (x₁' + x₂ + x₃) (by omega) x₁' x₂ x₃ ha'_pos hx₂ hx₃ heq' rfl
        have hstep := isMarkovClusterOrbit_step_zero_gen horb'
        have hmut : TauCeti.markovMutate₀ (x₁' : ℚ) (x₂ : ℚ) (x₃ : ℚ) = (x₁ : ℚ) := by
          rw [TauCeti.markovMutate₀_def, div_eq_iff (Nat.cast_ne_zero.mpr ha'_pos.ne')]
          exact_mod_cast hprod.symm
        simpa [hmut] using hstep
      by_cases hmax2 : x₁ < x₂ ∧ x₃ < x₂
      · have heq2 : x₂ ^ 2 + x₁ ^ 2 + x₃ ^ 2 = 3 * x₂ * x₁ * x₃ := by linarith
        obtain ⟨hb'_pos, hb'_lt, hprod, heq'⟩ :=
          markov_vieta_descent hx₁ hx₃ hmax2.1 hmax2.2 heq2
        let x₂' := 3 * x₁ * x₃ - x₂
        have heq'' : x₁ ^ 2 + x₂' ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂' * x₃ := by linarith
        have horb' := ih (x₁ + x₂' + x₃) (by omega) x₁ x₂' x₃ hx₁ hb'_pos hx₃ heq'' rfl
        have hstep := isMarkovClusterOrbit_step_one_gen horb'
        have hmut : TauCeti.markovMutate₁ (x₁ : ℚ) (x₂' : ℚ) (x₃ : ℚ) = (x₂ : ℚ) := by
          rw [TauCeti.markovMutate₁_def, div_eq_iff (Nat.cast_ne_zero.mpr hb'_pos.ne')]
          exact_mod_cast hprod.symm
        simpa [hmut] using hstep
      by_cases hmax3 : x₁ < x₃ ∧ x₂ < x₃
      · have heq3 : x₃ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 3 * x₃ * x₁ * x₂ := by linarith
        obtain ⟨hc'_pos, hc'_lt, hprod, heq'⟩ :=
          markov_vieta_descent hx₁ hx₂ hmax3.1 hmax3.2 heq3
        let x₃' := 3 * x₁ * x₂ - x₃
        have heq'' : x₁ ^ 2 + x₂ ^ 2 + x₃' ^ 2 = 3 * x₁ * x₂ * x₃' := by linarith
        have horb' := ih (x₁ + x₂ + x₃') (by omega) x₁ x₂ x₃' hx₁ hx₂ hc'_pos heq'' rfl
        have hstep := isMarkovClusterOrbit_step_two_gen horb'
        have hmut : TauCeti.markovMutate₂ (x₁ : ℚ) (x₂ : ℚ) (x₃' : ℚ) = (x₃ : ℚ) := by
          rw [TauCeti.markovMutate₂_def, div_eq_iff (Nat.cast_ne_zero.mpr hc'_pos.ne')]
          exact_mod_cast hprod.symm
        simpa [hmut] using hstep
      · have h111 : x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1 := by
          by_cases h1 : x₂ ≤ x₁ ∧ x₃ ≤ x₁
          · have hpair : x₁ = x₂ ∨ x₁ = x₃ := by omega
            rcases hpair with rfl | rfl
            · obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₃ h1.2 heq; exact ⟨rfl, rfl, rfl⟩
            · have heq' : x₁ ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 3 * x₁ * x₁ * x₂ := by linarith
              obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₂ h1.1 heq'; exact ⟨rfl, rfl, rfl⟩
          · by_cases h2 : x₁ ≤ x₂ ∧ x₃ ≤ x₂
            · have hpair : x₂ = x₁ ∨ x₂ = x₃ := by omega
              rcases hpair with rfl | rfl
              · obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₃ h2.2 heq; exact ⟨rfl, rfl, rfl⟩
              · have heq' : x₂ ^ 2 + x₂ ^ 2 + x₁ ^ 2 = 3 * x₂ * x₂ * x₁ := by linarith
                obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₁ h2.1 heq'; exact ⟨rfl, rfl, rfl⟩
            · have h3 : x₁ ≤ x₃ ∧ x₂ ≤ x₃ := by omega
              have hpair : x₃ = x₁ ∨ x₃ = x₂ := by omega
              rcases hpair with rfl | rfl
              · have heq' : x₃ ^ 2 + x₃ ^ 2 + x₂ ^ 2 = 3 * x₃ * x₃ * x₂ := by linarith
                obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₂ h3.2 heq'; exact ⟨rfl, rfl, rfl⟩
              · have heq' : x₃ ^ 2 + x₃ ^ 2 + x₁ ^ 2 = 3 * x₃ * x₃ * x₁ := by linarith
                obtain ⟨rfl, rfl⟩ := markov_eq_pair_of_le hx₁ h3.1 heq'; exact ⟨rfl, rfl, rfl⟩
        rcases h111 with ⟨rfl, rfl, rfl⟩
        rw [isMarkovClusterOrbit_iff]
        refine ⟨[], ?_⟩
        ext i
        fin_cases i <;> simp
  · rw [isMarkovClusterOrbit_iff]
    rintro ⟨w, hw⟩
    have hinv := markov_invariant_mutateWord
      (x₀ := fun i : Fin 3 ↦ if i = 0 then (1 : ℚ) else if i = 1 then 1 else 1)
      (fun i ↦ by fin_cases i <;> exact zero_lt_one) w
    dsimp only at hinv
    rw [hw] at hinv
    have h10 : ¬ ((1 : Fin 3) = 0) := by decide
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    simp only [h10, h20, h21, ↓reduceIte, TauCeti.markovInvariant_def, one_pow,
      mul_one] at hinv
    have hq1 : (x₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₁.ne'
    have hq2 : (x₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₂.ne'
    have hq3 : (x₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₃.ne'
    have hmul : (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 + (x₃ : ℚ) ^ 2 =
        3 * (x₁ : ℚ) * (x₂ : ℚ) * (x₃ : ℚ) := by
      have hdiv := div_eq_iff (mul_ne_zero (mul_ne_zero hq1 hq2) hq3) |>.mp hinv
      linear_combination hdiv
    exact_mod_cast hmul

private lemma no_markov_sol_aux {k : ℕ} (hk : k = 2 ∨ 4 ≤ k)
    (hge2 : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z → 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z) :
    ∀ S a b c : ℕ, a + b + c = S → 0 < a → 0 < b → 0 < c →
      a ^ 2 + b ^ 2 + c ^ 2 = k * a * b * c → False := by
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro a b c hsum ha hb hc heq
    have ⟨a', b', c', hbc, hba, hx_pos, hy_pos, hz_pos, hxyz, hS'⟩ :
        ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
          x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z ∧ x + y + z = a + b + c := by
      by_cases hab : b ≤ a
      · by_cases hac : c ≤ a
        · by_cases hbc' : c ≤ b
          · exact ⟨a, b, c, hbc', hab, ha, hb, hc, heq, rfl⟩
          · exact ⟨a, c, b, by omega, hac, ha, hc, hb, by linarith, by omega⟩
        · exact ⟨c, a, b, hab, by omega, hc, ha, hb, by linarith, by omega⟩
      · by_cases hbc' : c ≤ b
        · by_cases hac : c ≤ a
          · exact ⟨b, a, c, hac, by omega, hb, ha, hc, by linarith, by omega⟩
          · exact ⟨b, c, a, by omega, hbc', hb, hc, ha, by linarith, by omega⟩
        · exact ⟨c, b, a, by omega, by omega, hc, hb, ha, by linarith, by omega⟩
    have ⟨hx2, hy2, hz2⟩ := hge2 a' b' c' hx_pos hy_pos hz_pos hxyz
    have hk_lt : 2 * b' ^ 2 + c' ^ 2 < k * b' ^ 2 * c' := by
      have hkc : 4 ≤ k * c' := by rcases hk with rfl | hk4 <;> nlinarith
      nlinarith
    have hxy_lt : b' < a' := by
      rcases eq_or_lt_of_le hba with rfl | hlt
      · exfalso; linarith
      · exact hlt
    have hlt_mul : a' < k * b' * c' := by nlinarith
    let x' := k * b' * c' - a'
    have hx'_pos : 0 < x' := by dsimp [x']; omega
    have hx'z : (x' : ℤ) = (k : ℤ) * (b' : ℤ) * (c' : ℤ) - (a' : ℤ) := by
      dsimp [x']; zify [hlt_mul.le]
    have hxyzz : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c' : ℤ) ^ 2 =
        (k : ℤ) * (a' : ℤ) * (b' : ℤ) * (c' : ℤ) := by exact_mod_cast hxyz
    have hx'_lt : x' < b' := by
      have hmul : ((a' : ℤ) - (b' : ℤ)) * ((b' : ℤ) - (x' : ℤ)) =
          (k : ℤ) * (b' : ℤ) ^ 2 * (c' : ℤ) - (2 * (b' : ℤ) ^ 2 + (c' : ℤ) ^ 2) := by
        rw [hx'z]
        linear_combination hxyzz
      have hpos : (0 : ℤ) < (k : ℤ) * (b' : ℤ) ^ 2 * (c' : ℤ) -
          (2 * (b' : ℤ) ^ 2 + (c' : ℤ) ^ 2) := by
        have hkltz : (2 * (b' : ℤ) ^ 2 + (c' : ℤ) ^ 2) <
            (k : ℤ) * (b' : ℤ) ^ 2 * (c' : ℤ) := by
          exact_mod_cast hk_lt
        linarith
      have hpos_ab : (0 : ℤ) < (a' : ℤ) - (b' : ℤ) := by
        have hxy_z : (b' : ℤ) < (a' : ℤ) := by exact_mod_cast hxy_lt
        linarith
      have hbx : (0 : ℤ) < (b' : ℤ) - (x' : ℤ) :=
        pos_of_mul_pos_right (hmul.symm ▸ hpos) hpos_ab.le
      exact_mod_cast (by linarith : (x' : ℤ) < (b' : ℤ))
    have heq'' : x' ^ 2 + b' ^ 2 + c' ^ 2 = k * x' * b' * c' := by
      have hz : (x' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c' : ℤ) ^ 2 =
          (k : ℤ) * (x' : ℤ) * (b' : ℤ) * (c' : ℤ) := by
        rw [hx'z]
        linear_combination hxyzz
      exact_mod_cast hz
    have hlt_S : x' + b' + c' < S := by omega
    exact ih (x' + b' + c') hlt_S x' b' c' rfl hx'_pos hy_pos hz_pos heq''

private lemma no_markov_sol_of_k_two_or_ge_four {k : ℕ} (hk : k = 2 ∨ 4 ≤ k) :
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 + c ^ 2 = k * a * b * c := by
  rintro ⟨a, b, c, ha, hb, hc, heq⟩
  have hge2 : ∀ x y z : ℕ, 0 < x → 0 < y → 0 < z →
      x ^ 2 + y ^ 2 + z ^ 2 = k * x * y * z → 2 ≤ x ∧ 2 ≤ y ∧ 2 ≤ z := by
    have hone : ∀ u v w : ℕ, 0 < u → 0 < v → 0 < w →
        u ^ 2 + v ^ 2 + w ^ 2 = k * u * v * w → 2 ≤ u := by
      intro u v w _ hv hw huvw
      by_contra hu2
      have hu1 : u = 1 := by omega
      rw [hu1, one_pow] at huvw
      rcases hk with rfl | hk4
      · nlinarith [sq_nonneg ((v : ℤ) - (w : ℤ))]
      · have hsol : v ^ 2 + w ^ 2 + 1 = k * v * w := by linarith
        have hk3 := (exists_reducedMarkov_sol_iff k).mp ⟨v, w, hv, hw, hsol⟩
        omega
    intro x y z hx hy hz hxyz
    refine ⟨hone x y z hx hy hz hxyz, hone y x z hy hx hz (by linarith),
      hone z x y hz hx hy (by linarith)⟩
  exact no_markov_sol_aux hk hge2 (a + b + c) a b c rfl ha hb hc heq

/-- **Theorem 5.2 (Aigner)**: The generalized Markov equation `x₁² + x₂² + x₃² = k x₁ x₂ x₃`
admits a positive integer solution if and only if `k = 1` or `k = 3`. -/
theorem exists_markov_sol_iff (k : ℕ) :
    (∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
      x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = k * x₁ * x₂ * x₃) ↔ k = 1 ∨ k = 3 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, heq⟩
    by_cases hk0 : k = 0
    · subst hk0; nlinarith
    by_cases hk13 : k = 1 ∨ k = 3
    · exact hk13
    have hk24 : k = 2 ∨ 4 ≤ k := by omega
    exact absurd ⟨a, b, c, ha, hb, hc, heq⟩ (no_markov_sol_of_k_two_or_ge_four hk24)
  · rintro (rfl | rfl)
    · exact ⟨3, 3, 3, by decide, by decide, by decide, by norm_num⟩
    · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num⟩

/-- **Remark 5.3**: Positive integer solutions `(a₁, a₂, a₃)` to `a₁² + a₂² + a₃² = a₁ a₂ a₃`
(`k = 1`) are precisely triples of multiples of `3` whose quotients `(a₁/3, a₂/3, a₃/3)` form a
Markov triple. -/
theorem markov_k_one_iff_div_three (a₁ a₂ a₃ : ℕ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) :
    a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = a₁ * a₂ * a₃ ↔
      3 ∣ a₁ ∧ 3 ∣ a₂ ∧ 3 ∣ a₃ ∧
        (a₁ / 3) ^ 2 + (a₂ / 3) ^ 2 + (a₃ / 3) ^ 2 =
          3 * (a₁ / 3) * (a₂ / 3) * (a₃ / 3) := by
  constructor
  · intro heq
    have hmod : (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) % 3 = (a₁ * a₂ * a₃) % 3 := congrArg (· % 3) heq
    have hmod' : ((a₁ % 3) ^ 2 + (a₂ % 3) ^ 2 + (a₃ % 3) ^ 2) % 3 =
        ((a₁ % 3) * (a₂ % 3) * (a₃ % 3)) % 3 := by
      simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using hmod
    have hr1 : a₁ % 3 < 3 := Nat.mod_lt a₁ (by decide)
    have hr2 : a₂ % 3 < 3 := Nat.mod_lt a₂ (by decide)
    have hr3 : a₃ % 3 < 3 := Nat.mod_lt a₃ (by decide)
    have hzeros : a₁ % 3 = 0 ∧ a₂ % 3 = 0 ∧ a₃ % 3 = 0 := by
      revert hmod'
      interval_cases h1 : a₁ % 3 <;> interval_cases h2 : a₂ % 3 <;>
        interval_cases h3 : a₃ % 3 <;> decide
    have hd1 : 3 ∣ a₁ := Nat.dvd_of_mod_eq_zero hzeros.1
    have hd2 : 3 ∣ a₂ := Nat.dvd_of_mod_eq_zero hzeros.2.1
    have hd3 : 3 ∣ a₃ := Nat.dvd_of_mod_eq_zero hzeros.2.2
    obtain ⟨b₁, rfl⟩ := hd1
    obtain ⟨b₂, rfl⟩ := hd2
    obtain ⟨b₃, rfl⟩ := hd3
    refine ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ?_⟩
    simp only [Nat.mul_div_right _ (by decide : 0 < 3)]
    nlinarith
  · rintro ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, h⟩
    simp only [Nat.mul_div_right _ (by decide : 0 < 3)] at h
    nlinarith

private lemma nat_coprime_add_left_mul_eq {a a' b c : ℕ} (hsum : a + a' = 3 * b * c)
    (hcop : Nat.Coprime a b) : Nat.Coprime a' b := by
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
  have hd_a : p ∣ a := by
    have : p ∣ 3 * b * c := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 3) c
    rw [← hsum] at this
    exact (Nat.dvd_add_left hd1).mp this
  exact hp.not_dvd_one (Nat.dvd_trans (Nat.dvd_gcd hd_a hd2) (by rw [hcop]))

/-- Any positive integer Markov triple `(x₁, x₂, x₃)` consists of pairwise relatively prime
integers (`[Aig13, Proposition 2.2]`). -/
theorem markovTriple_pairwise_coprime (x₁ x₂ x₃ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₃ : 0 < x₃) (h : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃) :
    Nat.Coprime x₁ x₂ ∧ Nat.Coprime x₂ x₃ ∧ Nat.Coprime x₁ x₃ := by
  obtain ⟨w, hw⟩ := (markov_solutions_from_one_one_one x₁ x₂ x₃ hx₁ hx₂ hx₃).mp h
  let x₀ : Fin 3 → ℚ := fun i ↦ if i = 0 then (1 : ℚ) else if i = 1 then 1 else 1
  suffices hcop : ∀ u : List (Fin 3),
      let s := (⟨x₀, TauCeti.markovExchangeMatrix⟩ :
        TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord u
      ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        s.x 0 = a ∧ s.x 1 = b ∧ s.x 2 = c ∧
        a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c ∧
        Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime a c by
    obtain ⟨a, b, c, _, _, _, h0, h1, h2, _, hcop⟩ := hcop w
    have e0 : (x₁ : ℚ) = (a : ℚ) := by
      have := congrFun hw 0
      simp only [Fin.isValue, ↓reduceIte] at this
      exact this.symm.trans h0
    have e1 : (x₂ : ℚ) = (b : ℚ) := by
      have := congrFun hw 1
      have h10 : ¬ ((1 : Fin 3) = 0) := by decide
      simp only [h10, ↓reduceIte] at this
      exact this.symm.trans h1
    have e2 : (x₃ : ℚ) = (c : ℚ) := by
      have := congrFun hw 2
      simp only [Fin.isValue] at this
      exact this.symm.trans h2
    have ha : x₁ = a := Nat.cast_injective e0
    have hb : x₂ = b := Nat.cast_injective e1
    have hc : x₃ = c := Nat.cast_injective e2
    subst ha hb hc
    exact hcop
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_, ?_, ?_,
      by norm_num, by decide, by decide, by decide⟩ <;> rfl
  | append_singleton u k ih =>
    obtain ⟨a, b, c, ha, hb, hc, h0, h1, h2, heq, hab, hbc, hac⟩ := ih
    have hstep := mutateWord_concat_x_of_mutate_eq_neg markov_mut_eq_neg x₀ u k
    have hxeq : ((⟨x₀, TauCeti.markovExchangeMatrix⟩ :
        TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord u).x =
        fun i : Fin 3 ↦ if i = 0 then (a : ℚ) else if i = 1 then (b : ℚ) else (c : ℚ) := by
      ext i; fin_cases i <;> simp [h0, h1, h2]
    dsimp only
    rw [hstep, hxeq]
    have heqz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
      exact_mod_cast heq
    match k with
    | 0 =>
      rw [tuple_markov_zero]
      let a' := 3 * b * c - a
      have hlt : a < 3 * b * c := by nlinarith
      have ha' : 0 < a' := by dsimp [a']; omega
      have hsum : a + a' = 3 * b * c := by dsimp [a']; omega
      have ha'z : (a' : ℤ) = 3 * (b : ℤ) * (c : ℤ) - (a : ℤ) := by
        dsimp [a']; zify [hlt.le]
      have hmut : TauCeti.markovMutate₀ (a : ℚ) (b : ℚ) (c : ℚ) = (a' : ℚ) := by
        rw [TauCeti.markovMutate₀_def, div_eq_iff (Nat.cast_ne_zero.mpr ha.ne')]
        have : (a' : ℚ) * (a : ℚ) = (b : ℚ) ^ 2 + (c : ℚ) ^ 2 := by
          have heqq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 =
              3 * (a : ℚ) * (b : ℚ) * (c : ℚ) := by
            exact_mod_cast heq
          have hsumq : (a : ℚ) + (a' : ℚ) = 3 * (b : ℚ) * (c : ℚ) := by exact_mod_cast hsum
          linear_combination -heqq + (a : ℚ) * hsumq
        exact this.symm
      refine ⟨a', b, c, ha', hb, hc, by simp [hmut], rfl, rfl, ?_, ?_, hbc, ?_⟩
      · have hz : (a' : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a' : ℤ) * (b : ℤ) * (c : ℤ) := by
          rw [ha'z]
          linear_combination heqz
        exact_mod_cast hz
      · exact nat_coprime_add_left_mul_eq hsum hab
      · exact nat_coprime_add_left_mul_eq (by linarith [hsum] : a + a' = 3 * c * b) hac
    | 1 =>
      rw [tuple_markov_one]
      let b' := 3 * a * c - b
      have hlt : b < 3 * a * c := by nlinarith
      have hb' : 0 < b' := by dsimp [b']; omega
      have hsum : b + b' = 3 * a * c := by dsimp [b']; omega
      have hb'z : (b' : ℤ) = 3 * (a : ℤ) * (c : ℤ) - (b : ℤ) := by
        dsimp [b']; zify [hlt.le]
      have hmut : TauCeti.markovMutate₁ (a : ℚ) (b : ℚ) (c : ℚ) = (b' : ℚ) := by
        rw [TauCeti.markovMutate₁_def, div_eq_iff (Nat.cast_ne_zero.mpr hb.ne')]
        have : (b' : ℚ) * (b : ℚ) = (a : ℚ) ^ 2 + (c : ℚ) ^ 2 := by
          have heqq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 =
              3 * (a : ℚ) * (b : ℚ) * (c : ℚ) := by
            exact_mod_cast heq
          have hsumq : (b : ℚ) + (b' : ℚ) = 3 * (a : ℚ) * (c : ℚ) := by exact_mod_cast hsum
          linear_combination -heqq + (b : ℚ) * hsumq
        exact this.symm
      refine ⟨a, b', c, ha, hb', hc, rfl, by simp [hmut], rfl, ?_, ?_, ?_, hac⟩
      · have hz : (a : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * (a : ℤ) * (b' : ℤ) * (c : ℤ) := by
          rw [hb'z]
          linear_combination heqz
        exact_mod_cast hz
      · exact (nat_coprime_add_left_mul_eq hsum hab.symm).symm
      · exact nat_coprime_add_left_mul_eq (by linarith [hsum] : b + b' = 3 * c * a) hbc
    | 2 =>
      rw [tuple_markov_two]
      let c' := 3 * a * b - c
      have hlt : c < 3 * a * b := by nlinarith
      have hc' : 0 < c' := by dsimp [c']; omega
      have hsum : c + c' = 3 * a * b := by dsimp [c']; omega
      have hc'z : (c' : ℤ) = 3 * (a : ℤ) * (b : ℤ) - (c : ℤ) := by
        dsimp [c']; zify [hlt.le]
      have hmut : TauCeti.markovMutate₂ (a : ℚ) (b : ℚ) (c : ℚ) = (c' : ℚ) := by
        rw [TauCeti.markovMutate₂_def, div_eq_iff (Nat.cast_ne_zero.mpr hc.ne')]
        have : (c' : ℚ) * (c : ℚ) = (a : ℚ) ^ 2 + (b : ℚ) ^ 2 := by
          have heqq : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 =
              3 * (a : ℚ) * (b : ℚ) * (c : ℚ) := by
            exact_mod_cast heq
          have hsumq : (c : ℚ) + (c' : ℚ) = 3 * (a : ℚ) * (b : ℚ) := by exact_mod_cast hsum
          linear_combination -heqq + (c : ℚ) * hsumq
        exact this.symm
      refine ⟨a, b, c', ha, hb, hc', rfl, rfl, by simp [hmut], ?_, hab, ?_, ?_⟩
      · have hz : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c' : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (c' : ℤ) := by
          rw [hc'z]
          linear_combination heqz
        exact_mod_cast hz
      · exact (nat_coprime_add_left_mul_eq (by linarith [hsum] : c + c' = 3 * b * a)
          hbc.symm).symm
      · exact (nat_coprime_add_left_mul_eq hsum hac.symm).symm

end Section5_1

end Papers.arxiv_2501_09435
