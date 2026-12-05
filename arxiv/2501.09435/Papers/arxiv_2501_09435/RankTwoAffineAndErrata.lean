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

public import Papers.arxiv_2501_09435.MarkovIntegerPoints
public import Papers.arxiv_2501_09435.RankTwoDiophantine

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4(1)--(4) Equations, Affine Comparison (Remark 4.8), and `README.md#formalization-notes`
Counterexamples

Formalizes the concrete Section 4(1)--(4) finite-type Diophantine equations (finiteness, explicit
positive integer solution sets, and cluster-mutation generation from `(1, 1)`), Remark 4.8
comparing finite type against affine types `A(2, -2)` and `A(1, -4)`, and compiling
standard-Lean-axioms counterexamples for the Section 4 discrepancies in Chen--Li
(`arXiv:2501.09435`).

## Main declarations

- `Papers.«arxiv-2501.09435».finite_pos_solutions_concrete_a1a1`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_concrete_a2`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_concrete_b2`,
  `Papers.«arxiv-2501.09435».finite_pos_solutions_concrete_g2`
- `Papers.«arxiv-2501.09435».concrete_a1a1_solutions_iff`,
  `Papers.«arxiv-2501.09435».concrete_a2_solutions_iff`,
  `Papers.«arxiv-2501.09435».concrete_b2_solutions_iff`,
  `Papers.«arxiv-2501.09435».concrete_g2_solutions_iff`
- `Papers.«arxiv-2501.09435».affine22ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».not_isReductiveLaurent_affine22ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».infinite_pos_solutions_affine22ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».affine22_ne_finiteTypeInvariantLaurent`,
  `Papers.«arxiv-2501.09435».not_isMutationInvariant_affine22_finiteType`,
  `Papers.«arxiv-2501.09435».affine22RatInvariant_ne_symmetric_formula`
- `Papers.«arxiv-2501.09435».affine14ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».not_isReductiveLaurent_affine14ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».infinite_pos_solutions_affine14ConcreteLaurent`,
  `Papers.«arxiv-2501.09435».affine14_ne_finiteTypeInvariantLaurent`,
  `Papers.«arxiv-2501.09435».not_isMutationInvariant_affine14_finiteType`,
  `Papers.«arxiv-2501.09435».affine14RatInvariant_ne_symmetric_formula`
- `Papers.«arxiv-2501.09435».erratum_thm45_a1a1_const`,
  `Papers.«arxiv-2501.09435».erratum_thm45_a1a1_univar`,
  `Papers.«arxiv-2501.09435».erratum_thm45_a1a1_bivar_F`,
  `Papers.«arxiv-2501.09435».erratum_cor46_a2_rat`

## Formalization notes

See `README.md#formalization-notes` for full details on Theorem 4.5 for type `A₁ × A₁`
and Corollary 4.6 over `ℚ_{≥ 0}`.
-/

public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Concrete Section 4(1)--(4) Equations and Remark 4.8 (Affine Comparison) -/
section ConcreteAndRemark48

private lemma zpow_neg_one_rat (x : ℚ) : x ^ (-1 : ℤ) = x⁻¹ := zpow_neg_one x
private lemma zpow_neg_two_rat (x : ℚ) : x ^ (-2 : ℤ) = (x ^ 2)⁻¹ := by norm_num [zpow_neg]
private lemma zpow_two_rat (x : ℚ) : x ^ (2 : ℤ) = x ^ 2 := by norm_cast

private lemma finite_pos_solutions_of_concrete {L : LaurentPoly2}
    (hc : IsReductiveLaurent L ∧ DependsOnX L ∧ DependsOnY L) (C : ℚ) {P : ℕ × ℕ → Prop}
    (himp : ∀ x₁ x₂ : ℕ, 0 < x₁ → 0 < x₂ → P (x₁, x₂) →
      ∀ (hxq : (x₁ : ℚ) ≠ 0) (hyq : (x₂ : ℚ) ≠ 0), laurentEval x₁ x₂ hxq hyq L = C) :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ P p}.Finite :=
  (finite_pos_solutions_of_isReductiveLaurent hc.1 hc.2.1 hc.2.2 C).subset
    fun ⟨x₁, x₂⟩ ⟨hx₁, hx₂, hp⟩ ↦ ⟨hx₁, hx₂, himp x₁ x₂ hx₁ hx₂ hp _ _⟩

/-- **Section 4(1) (`A₁ × A₁`)**: `x₁² x₂ + x₁ x₂² + 2 x₁ + 2 x₂ = 6 x₁ x₂` has finitely many
positive integer solutions. -/
theorem finite_pos_solutions_concrete_a1a1 :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 + 2 * p.1 + 2 * p.2 = 6 * p.1 * p.2}.Finite :=
  finite_pos_solutions_of_concrete concreteLaurent_isReductive.1 6 fun x₁ x₂ _ _ h he1 he2 ↦ by
    have hq : (x₁ : ℚ) ^ 2 * x₂ + x₁ * (x₂ : ℚ) ^ 2 + 2 * x₁ + 2 * x₂ = 6 * x₁ * x₂ := by
      exact_mod_cast h
    rw [a1a1ConcreteLaurent_def]; simp only [map_add, map_mul, map_ofNat, laurentEval_lmon,
      zpow_zero, zpow_one, zpow_neg_one_rat]; field_simp; linarith

/-- **Section 4(2) (`A₂`)**: `x₁² x₂ + x₁ x₂² + x₁² + x₂² + 2 x₁ + 2 x₂ + 1 = 9 x₁ x₂` has finitely
many positive integer solutions. -/
theorem finite_pos_solutions_concrete_a2 :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      p.1 ^ 2 * p.2 + p.1 * p.2 ^ 2 + p.1 ^ 2 + p.2 ^ 2 + 2 * p.1 + 2 * p.2 + 1 =
        9 * p.1 * p.2}.Finite :=
  finite_pos_solutions_of_concrete concreteLaurent_isReductive.2.1 9 fun x₁ x₂ _ _ h he1 he2 ↦ by
    have hq : (x₁ : ℚ) ^ 2 * x₂ + x₁ * (x₂ : ℚ) ^ 2 + (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 2 +
        2 * x₁ + 2 * x₂ + 1 = 9 * x₁ * x₂ := by exact_mod_cast h
    rw [a2ConcreteLaurent_def]; simp only [map_add, map_mul, map_ofNat, laurentEval_lmon,
      zpow_zero, zpow_one, zpow_neg_one_rat]; field_simp; linarith

/-- **Section 4(3) (`B₂`)**: `x₂⁴ + x₁² x₂² + 2 x₂² + x₁² + 2 x₁ + 1 = 8 x₁ x₂²` has finitely many
positive integer solutions. -/
theorem finite_pos_solutions_concrete_b2 :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      p.2 ^ 4 + p.1 ^ 2 * p.2 ^ 2 + 2 * p.2 ^ 2 + p.1 ^ 2 + 2 * p.1 + 1 =
        8 * p.1 * p.2 ^ 2}.Finite :=
  finite_pos_solutions_of_concrete concreteLaurent_isReductive.2.2.1 8 fun x₁ x₂ _ _ h he1 he2 ↦ by
    have hq : (x₂ : ℚ) ^ 4 + (x₁ : ℚ) ^ 2 * (x₂ : ℚ) ^ 2 + 2 * (x₂ : ℚ) ^ 2 +
        (x₁ : ℚ) ^ 2 + 2 * x₁ + 1 = 8 * x₁ * (x₂ : ℚ) ^ 2 := by exact_mod_cast h
    rw [b2ConcreteLaurent_def]; simp only [map_add, map_mul, map_ofNat, laurentEval_lmon,
      zpow_zero, zpow_one, zpow_two_rat, zpow_neg_one_rat, zpow_neg_two_rat]; field_simp; linarith

/-- **Section 4(4) (`G₂`)**: `x₂⁴ + x₁ x₂³ + x₂³ + x₁² x₂ + 2 x₁ x₂ + x₁² + x₂ + 2 x₁ + 1 =
11 x₁ x₂²` has finitely many positive integer solutions. -/
theorem finite_pos_solutions_concrete_g2 :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧
      p.2 ^ 4 + p.1 * p.2 ^ 3 + p.2 ^ 3 + p.1 ^ 2 * p.2 + 2 * p.1 * p.2 + p.1 ^ 2 + p.2 +
        2 * p.1 + 1 = 11 * p.1 * p.2 ^ 2}.Finite :=
  finite_pos_solutions_of_concrete concreteLaurent_isReductive.2.2.2 11
    fun x₁ x₂ _ _ h he1 he2 ↦ by
      have hq : (x₂ : ℚ) ^ 4 + x₁ * (x₂ : ℚ) ^ 3 + (x₂ : ℚ) ^ 3 + (x₁ : ℚ) ^ 2 * x₂ +
          2 * x₁ * x₂ + (x₁ : ℚ) ^ 2 + x₂ + 2 * x₁ + 1 = 11 * x₁ * (x₂ : ℚ) ^ 2 := by
        exact_mod_cast h
      rw [g2ConcreteLaurent_def]; simp only [map_add, map_mul, map_ofNat, laurentEval_lmon,
        zpow_zero, zpow_one, zpow_two_rat, zpow_neg_one_rat, zpow_neg_two_rat]; field_simp; linarith

private def pairQ (a b : ℚ) : Fin 2 → ℚ := fun i ↦ if i = 0 then a else b

private lemma pairQ_zero (a b : ℚ) : pairQ a b 0 = a := rfl
private lemma pairQ_one (a b : ℚ) : pairQ a b 1 = b := rfl

private lemma pairQ_eq_one_one : (fun _ : Fin 2 ↦ (1 : ℚ)) = pairQ 1 1 := by
  ext i; fin_cases i <;> rfl

private lemma pairQ_nat_eq_iff {x₁ x₂ : ℕ} {a b : ℕ} :
    (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) else (x₂ : ℚ)) = pairQ a b →
      (x₁, x₂) = (a, b) := by
  intro h
  have h0 : (x₁ : ℚ) = (a : ℚ) := by simpa [pairQ] using congrFun h 0
  have h1 : (x₂ : ℚ) = (b : ℚ) := by simpa [pairQ] using congrFun h 1
  exact Prod.ext (Nat.cast_injective h0) (Nat.cast_injective h1)

private lemma rankTwo_tuple_mutate {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (x : Fin 2 → ℚ) :
    TauCeti.clusterTupleMutation x (rankTwoMatrix m n) 0 =
      pairQ ((x 1 ^ n.toNat + 1) / x 0) (x 1) ∧
    TauCeti.clusterTupleMutation x (rankTwoMatrix m n) 1 =
      pairQ (x 0) ((x 0 ^ m.toNat + 1) / x 1) := by
  have hm_neg : m⁻ = 0 := negPart_eq_zero.mpr hm
  have hn_pos : (-n)⁺ = 0 := posPart_eq_zero.mpr (neg_nonpos.mpr hn)
  have hn_neg : (-n)⁻ = n := (negPart_of_nonpos (neg_nonpos.mpr hn)).trans (neg_neg n)
  have hm_pos : m⁺ = m := posPart_of_nonneg hm
  constructor
  · ext i; fin_cases i
    · simp [TauCeti.clusterTupleMutation_apply, TauCeti.clusterExchangeBinomial_def,
        TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two,
        hn_pos, hn_neg, inv_mul_eq_div, pairQ]; ring
    · simp [TauCeti.clusterTupleMutation_apply, pairQ]
  · ext i; fin_cases i
    · simp [TauCeti.clusterTupleMutation_apply, pairQ]
    · simp [TauCeti.clusterTupleMutation_apply, TauCeti.clusterExchangeBinomial_def,
        TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two,
        hm_pos, hm_neg, inv_mul_eq_div, pairQ]

private lemma rankTwo_orbit_init {m n : ℕ} :
    IsClusterOrbitOf (rankTwoMatrix m n) (fun _ : Fin 2 ↦ 1) (pairQ 1 1) :=
  (isClusterOrbitOf_iff _ _ _).mpr ⟨[], pairQ_eq_one_one⟩

private lemma rankTwo_orbit_step0 {m n : ℕ} {a b c : ℚ}
    (h : IsClusterOrbitOf (rankTwoMatrix m n) (fun _ : Fin 2 ↦ 1) (pairQ a b))
    (hc : (b ^ n + 1) / a = c) :
    IsClusterOrbitOf (rankTwoMatrix m n) (fun _ : Fin 2 ↦ 1) (pairQ c b) := by
  obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp h
  refine (isClusterOrbitOf_iff _ _ _).mpr ⟨w ++ [0], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (Int.natCast_nonneg m) (Int.natCast_nonneg n)),
    hw, (rankTwo_tuple_mutate (Int.natCast_nonneg m) (Int.natCast_nonneg n) _).1]
  simp only [pairQ_zero, pairQ_one, Int.toNat_natCast, hc]

private lemma rankTwo_orbit_step1 {m n : ℕ} {a b c : ℚ}
    (h : IsClusterOrbitOf (rankTwoMatrix m n) (fun _ : Fin 2 ↦ 1) (pairQ a b))
    (hc : (a ^ m + 1) / b = c) :
    IsClusterOrbitOf (rankTwoMatrix m n) (fun _ : Fin 2 ↦ 1) (pairQ a c) := by
  obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp h
  refine (isClusterOrbitOf_iff _ _ _).mpr ⟨w ++ [1], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix (Int.natCast_nonneg m) (Int.natCast_nonneg n)),
    hw, (rankTwo_tuple_mutate (Int.natCast_nonneg m) (Int.natCast_nonneg n) _).2]
  simp only [pairQ_zero, pairQ_one, Int.toNat_natCast, hc]

private lemma a1a1_orbit_subset (w : List (Fin 2)) :
    let x := ((⟨fun _ : Fin 2 ↦ 1, rankTwoMatrix 0 0⟩ :
      TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    x = pairQ 1 1 ∨ x = pairQ 2 1 ∨ x = pairQ 2 2 ∨ x = pairQ 1 2 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl pairQ_eq_one_one
  | append_singleton u k ih =>
    dsimp only
    rw [mutateWord_concat_x_of_mutate_eq_neg (matrixMutate_rankTwoMatrix le_rfl le_rfl)]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases ih with h | h | h | h <;> rw [h, (rankTwo_tuple_mutate le_rfl le_rfl _).1] <;>
        simp only [pairQ_zero, pairQ_one, show (0 : ℤ).toNat = 0 from rfl, pow_zero] <;> norm_num
    · rcases ih with h | h | h | h <;> rw [h, (rankTwo_tuple_mutate le_rfl le_rfl _).2] <;>
        simp only [pairQ_zero, pairQ_one, show (0 : ℤ).toNat = 0 from rfl, pow_zero] <;> norm_num

/-- **Section 4(1) (`A₁ × A₁`, `[CL24, Lemma 3.1]`)**: the positive integer solutions to
`x₁² x₂ + x₁ x₂² + 2 x₁ + 2 x₂ = 6 x₁ x₂` are precisely `{(1, 1), (2, 1), (2, 2), (1, 2)}`, and
equivalently the `A₁ × A₁` cluster mutation orbit of `(1, 1)`. -/
theorem concrete_a1a1_solutions_iff (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * x₁ + 2 * x₂ = 6 * x₁ * x₂ ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 2) ∨ (x₁, x₂) = (1, 2)) ∧
    (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * x₁ + 2 * x₂ = 6 * x₁ * x₂ ↔
      IsClusterOrbitOf (rankTwoMatrix 0 0) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) else (x₂ : ℚ))) := by
  have hset : x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + 2 * x₁ + 2 * x₂ = 6 * x₁ * x₂ ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 2) ∨ (x₁, x₂) = (1, 2) := by
    constructor
    · intro heq
      have heqz : ((x₁ : ℤ) - 1) * ((x₁ : ℤ) - 2) * x₂ +
          ((x₂ : ℤ) - 1) * ((x₂ : ℤ) - 2) * x₁ = 0 := by
        have h' : (x₁ : ℤ) ^ 2 * x₂ + x₁ * (x₂ : ℤ) ^ 2 + 2 * x₁ + 2 * x₂ = 6 * x₁ * x₂ := by
          exact_mod_cast heq
        linarith [h']
      have h1_nn : (0 : ℤ) ≤ ((x₁ : ℤ) - 1) * ((x₁ : ℤ) - 2) := by
        rcases show x₁ = 1 ∨ x₁ = 2 ∨ 3 ≤ x₁ by omega with rfl | rfl | h3
        · norm_num
        · norm_num
        · nlinarith
      have h2_nn : (0 : ℤ) ≤ ((x₂ : ℤ) - 1) * ((x₂ : ℤ) - 2) := by
        rcases show x₂ = 1 ∨ x₂ = 2 ∨ 3 ≤ x₂ by omega with rfl | rfl | h3
        · norm_num
        · norm_num
        · nlinarith
      have hx1le : x₁ ≤ 2 := by
        by_contra hlt; have : 3 ≤ x₁ := by omega
        nlinarith [(by exact_mod_cast hx₁ : (1 : ℤ) ≤ x₁),
          (by exact_mod_cast hx₂ : (1 : ℤ) ≤ x₂)]
      have hx2le : x₂ ≤ 2 := by
        by_contra hlt; have : 3 ≤ x₂ := by omega
        nlinarith [(by exact_mod_cast hx₁ : (1 : ℤ) ≤ x₁),
          (by exact_mod_cast hx₂ : (1 : ℤ) ≤ x₂)]
      interval_cases x₁ <;> interval_cases x₂ <;> (revert heq; decide)
    · rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  refine ⟨hset, hset.trans ⟨?_, ?_⟩⟩
  · have s0 : IsClusterOrbitOf (rankTwoMatrix 0 0) (fun _ : Fin 2 ↦ 1) (pairQ 1 1) :=
      rankTwo_orbit_init
    have s1 := rankTwo_orbit_step0 s0 (by norm_num : ((1 : ℚ) ^ 0 + 1) / 1 = 2)
    have s2 := rankTwo_orbit_step1 s1 (by norm_num : ((2 : ℚ) ^ 0 + 1) / 1 = 2)
    have s3 := rankTwo_orbit_step0 s2 (by norm_num : ((2 : ℚ) ^ 0 + 1) / 2 = 1)
    rintro (h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact s0 | exact s1 | exact s2 | exact s3
  · intro horb; obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp horb
    rcases a1a1_orbit_subset w with h | h | h | h <;>
      have hp := pairQ_nat_eq_iff (hw.symm.trans h) <;>
      first | exact Or.inl hp | exact Or.inr (Or.inl hp) |
        exact Or.inr (Or.inr (Or.inl hp)) | exact Or.inr (Or.inr (Or.inr hp))

private lemma a2_orbit_subset (w : List (Fin 2)) :
    let x := ((⟨fun _ : Fin 2 ↦ 1, rankTwoMatrix 1 1⟩ :
      TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    x = pairQ 1 1 ∨ x = pairQ 2 1 ∨ x = pairQ 2 3 ∨ x = pairQ 1 2 ∨ x = pairQ 3 2 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl pairQ_eq_one_one
  | append_singleton u k ih =>
    dsimp only
    rw [mutateWord_concat_x_of_mutate_eq_neg (matrixMutate_rankTwoMatrix zero_le_one zero_le_one)]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases ih with h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one zero_le_one _).1] <;>
        simp only [pairQ_zero, pairQ_one, show (1 : ℤ).toNat = 1 from rfl, pow_one] <;> norm_num
    · rcases ih with h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one zero_le_one _).2] <;>
        simp only [pairQ_zero, pairQ_one, show (1 : ℤ).toNat = 1 from rfl, pow_one] <;> norm_num

/-- **Section 4(2) (`A₂`, `[CL24, Lemma 3.3]`)**: the positive integer solutions to
`x₁² x₂ + x₁ x₂² + x₁² + x₂² + 2 x₁ + 2 x₂ + 1 = 9 x₁ x₂` are precisely
`{(1, 1), (2, 1), (2, 3), (1, 2), (3, 2)}`, and equivalently the `A₂` cluster mutation orbit of
`(1, 1)`. -/
theorem concrete_a2_solutions_iff (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * x₁ + 2 * x₂ + 1 = 9 * x₁ * x₂ ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (1, 2) ∨ (x₁, x₂) = (3, 2)) ∧
    (x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * x₁ + 2 * x₂ + 1 = 9 * x₁ * x₂ ↔
      IsClusterOrbitOf (rankTwoMatrix 1 1) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) else (x₂ : ℚ))) := by
  have hset : x₁ ^ 2 * x₂ + x₁ * x₂ ^ 2 + x₁ ^ 2 + x₂ ^ 2 + 2 * x₁ + 2 * x₂ + 1 = 9 * x₁ * x₂ ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (1, 2) ∨ (x₁, x₂) = (3, 2) := by
    constructor
    · intro heq
      have hsum : x₁ + x₂ ≤ 6 := by
        by_contra hlt
        have hz : (x₁ : ℤ) ^ 2 * x₂ + x₁ * (x₂ : ℤ) ^ 2 + x₁ ^ 2 + x₂ ^ 2 +
            2 * x₁ + 2 * x₂ + 1 - 9 * x₁ * x₂ = 0 := by
          have heqz : (x₁ : ℤ) ^ 2 * x₂ + x₁ * (x₂ : ℤ) ^ 2 + x₁ ^ 2 + x₂ ^ 2 +
              2 * x₁ + 2 * x₂ + 1 = 9 * x₁ * x₂ := by exact_mod_cast heq
          linarith
        have h7 : (7 : ℤ) ≤ x₁ + x₂ := by exact_mod_cast Nat.lt_of_not_ge hlt
        have hmul : 0 ≤ (x₁ : ℤ) * x₂ * ((x₁ : ℤ) + x₂ - 7) :=
          mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
        have hpos : 0 < (x₁ : ℤ) * x₂ * ((x₁ : ℤ) + x₂ - 7) + ((x₁ : ℤ) - x₂) ^ 2 +
            2 * x₁ + 2 * x₂ + 1 := by
          nlinarith [sq_nonneg ((x₁ : ℤ) - x₂)]
        linarith
      have hx1 : x₁ ≤ 5 := by omega
      have hx2 : x₂ ≤ 5 := by omega
      interval_cases x₁ <;> interval_cases x₂ <;> (revert heq; decide)
    · rintro (h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  refine ⟨hset, hset.trans ⟨?_, ?_⟩⟩
  · have s0 : IsClusterOrbitOf (rankTwoMatrix 1 1) (fun _ : Fin 2 ↦ 1) (pairQ 1 1) :=
      rankTwo_orbit_init
    have s1 := rankTwo_orbit_step0 s0 (by norm_num : ((1 : ℚ) ^ 1 + 1) / 1 = 2)
    have s2 := rankTwo_orbit_step1 s1 (by norm_num : ((2 : ℚ) ^ 1 + 1) / 1 = 3)
    have s3 := rankTwo_orbit_step1 s0 (by norm_num : ((1 : ℚ) ^ 1 + 1) / 1 = 2)
    have s4 := rankTwo_orbit_step0 s3 (by norm_num : ((2 : ℚ) ^ 1 + 1) / 1 = 3)
    rintro (h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4
  · intro horb; obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp horb
    rcases a2_orbit_subset w with h | h | h | h | h <;>
      have hp := pairQ_nat_eq_iff (hw.symm.trans h) <;>
      first | exact Or.inl hp | exact Or.inr (Or.inl hp) |
        exact Or.inr (Or.inr (Or.inl hp)) | exact Or.inr (Or.inr (Or.inr (Or.inl hp))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr hp)))

private lemma b2_orbit_subset (w : List (Fin 2)) :
    let x := ((⟨fun _ : Fin 2 ↦ 1, rankTwoMatrix 1 2⟩ :
      TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    x = pairQ 1 1 ∨ x = pairQ 2 1 ∨ x = pairQ 2 3 ∨
      x = pairQ 5 3 ∨ x = pairQ 5 2 ∨ x = pairQ 1 2 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl pairQ_eq_one_one
  | append_singleton u k ih =>
    dsimp only
    rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix zero_le_one (by decide : (0 : ℤ) ≤ 2))]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases ih with h | h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one (by decide : (0 : ℤ) ≤ 2) _).1] <;>
        simp only [pairQ_zero, pairQ_one, show (2 : ℤ).toNat = 2 from rfl] <;> norm_num
    · rcases ih with h | h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one (by decide : (0 : ℤ) ≤ 2) _).2] <;>
        simp only [pairQ_zero, pairQ_one, show (1 : ℤ).toNat = 1 from rfl, pow_one] <;> norm_num

/-- **Section 4(3) (`B₂`, `[CL24, Lemma 3.5]`)**: the positive integer solutions to
`x₂⁴ + x₁² x₂² + 2 x₂² + x₁² + 2 x₁ + 1 = 8 x₁ x₂²` are precisely
`{(1, 1), (2, 1), (2, 3), (5, 3), (5, 2), (1, 2)}`, and equivalently the `B₂` cluster mutation
orbit of `(1, 1)`. -/
theorem concrete_b2_solutions_iff (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₂ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + 2 * x₂ ^ 2 + x₁ ^ 2 + 2 * x₁ + 1 = 8 * x₁ * x₂ ^ 2 ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (5, 3) ∨ (x₁, x₂) = (5, 2) ∨ (x₁, x₂) = (1, 2)) ∧
    (x₂ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + 2 * x₂ ^ 2 + x₁ ^ 2 + 2 * x₁ + 1 = 8 * x₁ * x₂ ^ 2 ↔
      IsClusterOrbitOf (rankTwoMatrix 1 2) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) else (x₂ : ℚ))) := by
  have hset : x₂ ^ 4 + x₁ ^ 2 * x₂ ^ 2 + 2 * x₂ ^ 2 + x₁ ^ 2 + 2 * x₁ + 1 = 8 * x₁ * x₂ ^ 2 ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (5, 3) ∨ (x₁, x₂) = (5, 2) ∨ (x₁, x₂) = (1, 2) := by
    constructor
    · intro heq
      have hid : ((x₂ : ℤ) ^ 2 - x₁ - 1) ^ 2 + (x₂ : ℤ) ^ 2 * ((x₁ : ℤ) ^ 2 - 6 * x₁ + 4) = 0 := by
        have heqz : (x₂ : ℤ) ^ 4 + (x₁ : ℤ) ^ 2 * (x₂ : ℤ) ^ 2 + 2 * (x₂ : ℤ) ^ 2 +
            (x₁ : ℤ) ^ 2 + 2 * x₁ + 1 = 8 * x₁ * (x₂ : ℤ) ^ 2 := by exact_mod_cast heq
        linarith
      have hx1 : x₁ ≤ 5 := by
        by_contra hlt
        have h6 : (6 : ℤ) ≤ x₁ := by exact_mod_cast Nat.lt_of_not_ge hlt
        have hx2z : (1 : ℤ) ≤ x₂ := by exact_mod_cast hx₂
        have hq : 4 ≤ (x₁ : ℤ) ^ 2 - 6 * x₁ + 4 := by nlinarith
        have hx2sq : (1 : ℤ) ≤ (x₂ : ℤ) ^ 2 := by nlinarith
        have hpos : 0 < (x₂ : ℤ) ^ 2 * ((x₁ : ℤ) ^ 2 - 6 * x₁ + 4) := by nlinarith
        nlinarith [sq_nonneg ((x₂ : ℤ) ^ 2 - x₁ - 1)]
      have hx2 : x₂ ≤ 3 := by
        by_contra hlt
        have h4 : 4 ≤ x₂ := Nat.lt_of_not_ge hlt
        have hx1z : (x₁ : ℤ) ≤ 5 := by exact_mod_cast hx1
        have h5 : ((x₂ : ℤ) ^ 2 - x₁ - 1) ^ 2 ≤ 5 * (x₂ : ℤ) ^ 2 := by
          have hq : 0 ≤ 5 - (6 * (x₁ : ℤ) - x₁ ^ 2 - 4) := by nlinarith [sq_nonneg ((x₁ : ℤ) - 3)]
          nlinarith [sq_nonneg (x₂ : ℤ)]
        have hdiff : (x₂ : ℤ) ^ 2 - 6 ≤ (x₂ : ℤ) ^ 2 - x₁ - 1 := by omega
        have hgt : 5 * (x₂ : ℤ) ^ 2 < ((x₂ : ℤ) ^ 2 - 6) ^ 2 := by
          rcases show x₂ = 4 ∨ 5 ≤ x₂ by omega with rfl | h5'
          · norm_num
          · have h5z : (5 : ℤ) ≤ x₂ := by exact_mod_cast h5'
            have h17 : 8 ≤ (x₂ : ℤ) ^ 2 - 17 := by nlinarith
            have hsq : 25 ≤ (x₂ : ℤ) ^ 2 := by nlinarith
            have hmul : 200 ≤ (x₂ : ℤ) ^ 2 * ((x₂ : ℤ) ^ 2 - 17) := by nlinarith
            linarith
        have hnonneg : (0 : ℤ) ≤ (x₂ : ℤ) ^ 2 - 6 := by
          have h4z : (4 : ℤ) ≤ x₂ := by exact_mod_cast h4
          nlinarith
        have hsqle : ((x₂ : ℤ) ^ 2 - 6) ^ 2 ≤ ((x₂ : ℤ) ^ 2 - x₁ - 1) ^ 2 := by nlinarith
        linarith
      interval_cases x₁ <;> interval_cases x₂ <;> (revert heq; decide)
    · rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  refine ⟨hset, hset.trans ⟨?_, ?_⟩⟩
  · have s0 : IsClusterOrbitOf (rankTwoMatrix 1 2) (fun _ : Fin 2 ↦ 1) (pairQ 1 1) :=
      rankTwo_orbit_init
    have s1 := rankTwo_orbit_step0 s0 (by norm_num : ((1 : ℚ) ^ 2 + 1) / 1 = 2)
    have s2 := rankTwo_orbit_step1 s1 (by norm_num : ((2 : ℚ) ^ 1 + 1) / 1 = 3)
    have s3 := rankTwo_orbit_step0 s2 (by norm_num : ((3 : ℚ) ^ 2 + 1) / 2 = 5)
    have s4 := rankTwo_orbit_step1 s3 (by norm_num : ((5 : ℚ) ^ 1 + 1) / 3 = 2)
    have s5 := rankTwo_orbit_step0 s4 (by norm_num : ((2 : ℚ) ^ 2 + 1) / 5 = 1)
    rintro (h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact s0 | exact s1 | exact s2 | exact s3 | exact s4 | exact s5
  · intro horb; obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp horb
    rcases b2_orbit_subset w with h | h | h | h | h | h <;>
      have hp := pairQ_nat_eq_iff (hw.symm.trans h) <;>
      first | exact Or.inl hp | exact Or.inr (Or.inl hp) |
        exact Or.inr (Or.inr (Or.inl hp)) | exact Or.inr (Or.inr (Or.inr (Or.inl hp))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))

private lemma g2_orbit_subset (w : List (Fin 2)) :
    let x := ((⟨fun _ : Fin 2 ↦ 1, rankTwoMatrix 1 3⟩ :
      TauCeti.ClusterSeed (Fin 2) ℚ).mutateWord w).x
    x = pairQ 1 1 ∨ x = pairQ 2 1 ∨ x = pairQ 2 3 ∨ x = pairQ 14 3 ∨
      x = pairQ 14 5 ∨ x = pairQ 9 5 ∨ x = pairQ 9 2 ∨ x = pairQ 1 2 := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl pairQ_eq_one_one
  | append_singleton u k ih =>
    dsimp only
    rw [mutateWord_concat_x_of_mutate_eq_neg
      (matrixMutate_rankTwoMatrix zero_le_one (by decide : (0 : ℤ) ≤ 3))]
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases ih with h | h | h | h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one (by decide : (0 : ℤ) ≤ 3) _).1] <;>
        simp only [pairQ_zero, pairQ_one, show (3 : ℤ).toNat = 3 from rfl] <;> norm_num
    · rcases ih with h | h | h | h | h | h | h | h <;>
        rw [h, (rankTwo_tuple_mutate zero_le_one (by decide : (0 : ℤ) ≤ 3) _).2] <;>
        simp only [pairQ_zero, pairQ_one, show (1 : ℤ).toNat = 1 from rfl, pow_one] <;> norm_num

/-- **Section 4(4) (`G₂`, `[CL24, Lemma 3.6]`)**: the positive integer solutions to
`x₂⁴ + x₁ x₂³ + x₂³ + x₁² x₂ + 2 x₁ x₂ + x₁² + x₂ + 2 x₁ + 1 = 11 x₁ x₂²` are precisely
`{(1, 1), (2, 1), (2, 3), (14, 3), (14, 5), (9, 5), (9, 2), (1, 2)}`, and equivalently the `G₂`
cluster mutation orbit of `(1, 1)`. -/
theorem concrete_g2_solutions_iff (x₁ x₂ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    (x₂ ^ 4 + x₁ * x₂ ^ 3 + x₂ ^ 3 + x₁ ^ 2 * x₂ + 2 * x₁ * x₂ +
        x₁ ^ 2 + x₂ + 2 * x₁ + 1 = 11 * x₁ * x₂ ^ 2 ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (14, 3) ∨ (x₁, x₂) = (14, 5) ∨ (x₁, x₂) = (9, 5) ∨
        (x₁, x₂) = (9, 2) ∨ (x₁, x₂) = (1, 2)) ∧
    (x₂ ^ 4 + x₁ * x₂ ^ 3 + x₂ ^ 3 + x₁ ^ 2 * x₂ + 2 * x₁ * x₂ +
        x₁ ^ 2 + x₂ + 2 * x₁ + 1 = 11 * x₁ * x₂ ^ 2 ↔
      IsClusterOrbitOf (rankTwoMatrix 1 3) (fun _ : Fin 2 ↦ 1)
        (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) else (x₂ : ℚ))) := by
  have hset : x₂ ^ 4 + x₁ * x₂ ^ 3 + x₂ ^ 3 + x₁ ^ 2 * x₂ + 2 * x₁ * x₂ +
        x₁ ^ 2 + x₂ + 2 * x₁ + 1 = 11 * x₁ * x₂ ^ 2 ↔
      (x₁, x₂) = (1, 1) ∨ (x₁, x₂) = (2, 1) ∨ (x₁, x₂) = (2, 3) ∨
        (x₁, x₂) = (14, 3) ∨ (x₁, x₂) = (14, 5) ∨ (x₁, x₂) = (9, 5) ∨
        (x₁, x₂) = (9, 2) ∨ (x₁, x₂) = (1, 2) := by
    constructor
    · intro heq
      have heqz : ((x₂ : ℤ) + 1) * (x₁ : ℤ) ^ 2 +
          ((x₂ : ℤ) ^ 3 - 11 * (x₂ : ℤ) ^ 2 + 2 * x₂ + 2) * x₁ +
          ((x₂ : ℤ) ^ 4 + (x₂ : ℤ) ^ 3 + x₂ + 1) = 0 := by
        have h' : (x₂ : ℤ) ^ 4 + x₁ * (x₂ : ℤ) ^ 3 + (x₂ : ℤ) ^ 3 + (x₁ : ℤ) ^ 2 * x₂ +
            2 * x₁ * x₂ + (x₁ : ℤ) ^ 2 + x₂ + 2 * x₁ + 1 = 11 * x₁ * (x₂ : ℤ) ^ 2 := by
          exact_mod_cast heq
        linarith
      have hx2 : x₂ ≤ 10 := by
        by_contra hlt
        have h11 : (11 : ℤ) ≤ x₂ := by exact_mod_cast Nat.lt_of_not_ge hlt
        have hx1z : (1 : ℤ) ≤ x₁ := by exact_mod_cast hx₁
        have hpos1 : 0 < ((x₂ : ℤ) + 1) * (x₁ : ℤ) ^ 2 := by positivity
        have hpos2 : 0 < ((x₂ : ℤ) ^ 3 - 11 * (x₂ : ℤ) ^ 2 + 2 * x₂ + 2) * x₁ := by
          have hc : 0 < (x₂ : ℤ) ^ 3 - 11 * (x₂ : ℤ) ^ 2 + 2 * x₂ + 2 := by nlinarith
          exact mul_pos hc (by linarith)
        have hpos3 : 0 < (x₂ : ℤ) ^ 4 + (x₂ : ℤ) ^ 3 + x₂ + 1 := by positivity
        linarith
      interval_cases x₂ <;> norm_num at heqz
      · have hmul : ((x₁ : ℤ) - 1) * ((x₁ : ℤ) - 2) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · have hx1eq : x₁ = 1 := by omega
          subst hx1eq; decide
        · have hx1eq : x₁ = 2 := by omega
          subst hx1eq; decide
      · have hmul : ((x₁ : ℤ) - 1) * ((x₁ : ℤ) - 9) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · have hx1eq : x₁ = 1 := by omega
          subst hx1eq; decide
        · have hx1eq : x₁ = 9 := by omega
          subst hx1eq; decide
      · have hmul : ((x₁ : ℤ) - 2) * ((x₁ : ℤ) - 14) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · have hx1eq : x₁ = 2 := by omega
          subst hx1eq; decide
        · have hx1eq : x₁ = 14 := by omega
          subst hx1eq; decide
      · have hsq : (5 * (x₁ : ℤ) - 51) ^ 2 = 976 := by linarith
        rcases show 5 * (x₁ : ℤ) - 51 ≤ -32 ∨
            (-31 ≤ 5 * (x₁ : ℤ) - 51 ∧ 5 * (x₁ : ℤ) - 51 ≤ 31) ∨
            32 ≤ 5 * (x₁ : ℤ) - 51 by omega with h | ⟨h1, h2⟩ | h <;> nlinarith
      · have hmul : ((x₁ : ℤ) - 9) * ((x₁ : ℤ) - 14) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h | h
        · have hx1eq : x₁ = 9 := by omega
          subst hx1eq; decide
        · have hx1eq : x₁ = 14 := by omega
          subst hx1eq; decide
      · nlinarith [sq_nonneg ((x₁ : ℤ) - 12), (by exact_mod_cast hx₁ : (1 : ℤ) ≤ x₁)]
      · nlinarith [sq_nonneg (4 * (x₁ : ℤ) - 45)]
      · nlinarith [sq_nonneg (3 * (x₁ : ℤ) - 29)]
      · nlinarith [sq_nonneg (10 * (x₁ : ℤ) - 71)]
      · nlinarith [sq_nonneg (11 * (x₁ : ℤ) - 39)]
    · rintro (h | h | h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;> norm_num
  refine ⟨hset, hset.trans ⟨?_, ?_⟩⟩
  · have s0 : IsClusterOrbitOf (rankTwoMatrix 1 3) (fun _ : Fin 2 ↦ 1) (pairQ 1 1) :=
      rankTwo_orbit_init
    have s1 := rankTwo_orbit_step0 s0 (by norm_num : ((1 : ℚ) ^ 3 + 1) / 1 = 2)
    have s2 := rankTwo_orbit_step1 s1 (by norm_num : ((2 : ℚ) ^ 1 + 1) / 1 = 3)
    have s3 := rankTwo_orbit_step0 s2 (by norm_num : ((3 : ℚ) ^ 3 + 1) / 2 = 14)
    have s4 := rankTwo_orbit_step1 s3 (by norm_num : ((14 : ℚ) ^ 1 + 1) / 3 = 5)
    have s5 := rankTwo_orbit_step0 s4 (by norm_num : ((5 : ℚ) ^ 3 + 1) / 14 = 9)
    have s6 := rankTwo_orbit_step1 s5 (by norm_num : ((9 : ℚ) ^ 1 + 1) / 5 = 2)
    have s7 := rankTwo_orbit_step0 s6 (by norm_num : ((2 : ℚ) ^ 3 + 1) / 9 = 1)
    rintro (h | h | h | h | h | h | h | h) <;> obtain ⟨rfl, rfl⟩ := h <;>
      first | exact s0 | exact s1 | exact s2 | exact s3 |
        exact s4 | exact s5 | exact s6 | exact s7
  · intro horb; obtain ⟨w, hw⟩ := (isClusterOrbitOf_iff _ _ _).mp horb
    rcases g2_orbit_subset w with h | h | h | h | h | h | h | h <;>
      have hp := pairQ_nat_eq_iff (hw.symm.trans h) <;>
      first | exact Or.inl hp | exact Or.inr (Or.inl hp) |
        exact Or.inr (Or.inr (Or.inl hp)) | exact Or.inr (Or.inr (Or.inr (Or.inl hp))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))) |
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))

/-- The affine `A(2, -2)` Laurent invariant `(x₁² + x₂² + 1) / (x₁ x₂)` in `LaurentPoly2`. -/
noncomputable def affine22ConcreteLaurent : LaurentPoly2 :=
  lmon 1 (-1) + lmon (-1) 1 + lmon (-1) (-1)

theorem affine22ConcreteLaurent_def :
    affine22ConcreteLaurent = lmon 1 (-1) + lmon (-1) 1 + lmon (-1) (-1) := by rfl

theorem laurentToRatFun_affine22ConcreteLaurent :
    laurentToRatFun affine22ConcreteLaurent = affine22RatInvariant := by
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  rw [affine22ConcreteLaurent_def, affine22RatInvariant_def]
  simp only [map_add, laurentToRatFun_lmon, zpow_one, zpow_neg_one]; field_simp

theorem not_isReductiveLaurent_affine22ConcreteLaurent :
    ¬ IsReductiveLaurent affine22ConcreteLaurent := by
  classical
  intro hred; obtain ⟨_, p, hp, hp1, hp2, _⟩ := (isReductiveLaurent_iff _).mp hred
  rw [affine22ConcreteLaurent_def] at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h12 | h3
  · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2 <;>
      [rw [mem_support_lmon.mp h1] at hp1 hp2; rw [mem_support_lmon.mp h2] at hp1 hp2] <;> omega
  · rw [mem_support_lmon.mp h3] at hp1 hp2; omega

private lemma infinite_of_strictMono_snd (f : ℕ → ℕ × ℕ)
    (hstep : ∀ n : ℕ, (f n).2 < (f (n + 1)).2) {S : Set (ℕ × ℕ)} (hmem : ∀ n, f n ∈ S) :
    S.Infinite :=
  let hm : StrictMono (fun n ↦ (f n).2) := strictMono_nat_of_lt_succ hstep
  Set.infinite_of_injective_forall_mem (fun _ _ h ↦ hm.injective (congrArg Prod.snd h)) hmem

private def affine22Seq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => let p := affine22Seq n; (p.2, 3 * p.2 - p.1)

private lemma affine22Seq_inv : ∀ n : ℕ,
    0 < (affine22Seq n).1 ∧ (affine22Seq n).1 ≤ (affine22Seq n).2 ∧
      (affine22Seq n).1 ^ 2 + (affine22Seq n).2 ^ 2 + 1 =
        3 * (affine22Seq n).1 * (affine22Seq n).2
  | 0 => by simp [affine22Seq]
  | n + 1 => by
    obtain ⟨hx, hxy, heq⟩ := affine22Seq_inv n; dsimp only [affine22Seq]
    have hle : (affine22Seq n).1 ≤ 3 * (affine22Seq n).2 := by omega
    have heqz : ((affine22Seq n).1 : ℤ) ^ 2 + ((affine22Seq n).2 : ℤ) ^ 2 + 1 =
        3 * (affine22Seq n).1 * (affine22Seq n).2 := by exact_mod_cast heq
    have hnewz : ((affine22Seq n).2 : ℤ) ^ 2 + (3 * ((affine22Seq n).2 : ℤ) -
          (affine22Seq n).1) ^ 2 + 1 =
        3 * (affine22Seq n).2 * (3 * ((affine22Seq n).2 : ℤ) - (affine22Seq n).1) := by
      linear_combination heqz
    exact ⟨lt_of_lt_of_le hx hxy, by omega, by exact_mod_cast (by zify [hle]; exact hnewz :
      (((affine22Seq n).2 ^ 2 + (3 * (affine22Seq n).2 - (affine22Seq n).1) ^ 2 + 1 : ℕ) : ℤ) =
        ((3 * (affine22Seq n).2 * (3 * (affine22Seq n).2 - (affine22Seq n).1) : ℕ) : ℤ))⟩

/-- **Remark 4.8 (`A(2, -2)`)**: `affine22ConcreteLaurent` takes value `3` infinitely often on
`ℕ₊²`. -/
theorem infinite_pos_solutions_affine22ConcreteLaurent :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') affine22ConcreteLaurent = 3}.Infinite := by
  refine infinite_of_strictMono_snd affine22Seq
    (fun n ↦ by obtain ⟨hx, hxy, _⟩ := affine22Seq_inv n; dsimp only [affine22Seq]; omega)
    fun n ↦ ?_
  obtain ⟨hx, hxy, heq⟩ := affine22Seq_inv n
  have hy : 0 < (affine22Seq n).2 := lt_of_lt_of_le hx hxy; refine ⟨hx, hy, ?_⟩
  have hxq : ((affine22Seq n).1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
  have hyq : ((affine22Seq n).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hq : ((affine22Seq n).1 : ℚ) ^ 2 + ((affine22Seq n).2 : ℚ) ^ 2 + 1 =
      3 * (affine22Seq n).1 * (affine22Seq n).2 := by exact_mod_cast heq
  rw [affine22ConcreteLaurent_def]
  simp only [map_add, laurentEval_lmon, zpow_one, zpow_neg_one_rat]; field_simp; linarith

/-- The affine `A(1, -4)` Laurent invariant `(x₂⁴ + x₁² + 2 x₁ + 1) / (x₁ x₂²)` in
`LaurentPoly2`. -/
noncomputable def affine14ConcreteLaurent : LaurentPoly2 :=
  lmon (-1) 2 + lmon 1 (-2) + 2 * lmon 0 (-2) + lmon (-1) (-2)

theorem affine14ConcreteLaurent_def :
    affine14ConcreteLaurent =
      lmon (-1) 2 + lmon 1 (-2) + 2 * lmon 0 (-2) + lmon (-1) (-2) := by rfl

theorem laurentToRatFun_affine14ConcreteLaurent :
    laurentToRatFun affine14ConcreteLaurent = affine14RatInvariant := by
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  rw [affine14ConcreteLaurent_def, affine14RatInvariant_def]
  simp only [map_add, map_mul, map_ofNat, laurentToRatFun_lmon, zpow_zero, zpow_one, zpow_neg_one,
    show ∀ x : RatFun 2, x ^ (2 : ℤ) = x ^ 2 from fun _ ↦ by norm_cast,
    show ∀ x : RatFun 2, x ^ (-2 : ℤ) = (x ^ 2)⁻¹ from fun _ ↦ by norm_num [zpow_neg]]
  field_simp

theorem not_isReductiveLaurent_affine14ConcreteLaurent :
    ¬ IsReductiveLaurent affine14ConcreteLaurent := by
  classical
  intro hred; obtain ⟨_, p, hp, hp1, hp2, _⟩ := (isReductiveLaurent_iff _).mp hred
  rw [affine14ConcreteLaurent_def] at hp
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h123 | h4
  · rcases Finset.mem_union.mp (Finsupp.support_add h123) with h12 | h3
    · rcases Finset.mem_union.mp (Finsupp.support_add h12) with h1 | h2 <;>
        [rw [mem_support_lmon.mp h1] at hp1 hp2; rw [mem_support_lmon.mp h2] at hp1 hp2] <;> omega
    · rw [Finsupp.mem_support_iff] at h3
      change (((2 : ℕ) : LaurentPoly2) * lmon 0 (-2)).coeff p ≠ 0 at h3
      rw [coeff_natCast_mul_lmon] at h3
      split_ifs at h3 with h0 <;> [rw [← h0] at hp1 hp2; exact h3 rfl]; omega
  · rw [mem_support_lmon.mp h4] at hp1 hp2; omega

private lemma nat_dvd_of_sq_dvd_sq {a b : ℕ} (ha : 0 < a) (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  let g := a.gcd b; have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * (b / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have hdiv : (a / g) ^ 2 ∣ (b / g) ^ 2 :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hg 2)).mp (by simpa [← mul_pow, ← ha_eq, ← hb_eq] using h)
  have hd := Nat.dvd_gcd dvd_rfl hdiv
  rw [(Nat.coprime_div_gcd_div_gcd hg).pow 2 2] at hd
  rw [ha_eq, Nat.dvd_one.mp (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd), mul_one]
  exact Nat.gcd_dvd_right a b

private def affine14Seq : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => let (x, y) := affine14Seq n; let x' := 5 * y ^ 2 - 2 - x; (x', (x' + 1) / y)

private lemma affine14Step_inv {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y ^ 2)
    (heq : y ^ 4 + (x + 1) ^ 2 = 5 * x * y ^ 2) :
    let x' := 5 * y ^ 2 - 2 - x; let y' := (x' + 1) / y
    0 < x' ∧ 0 < y' ∧ x' ≤ y' ^ 2 ∧ y' ^ 4 + (x' + 1) ^ 2 = 5 * x' * y' ^ 2 ∧ y < y' := by
  have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y hy; let x' : ℕ := 5 * y ^ 2 - 2 - x
  have hx'z : (x' : ℤ) = 5 * (y : ℤ) ^ 2 - 2 - x := by
    dsimp only [x']; zify [show x ≤ 5 * y ^ 2 - 2 by omega, show 2 ≤ 5 * y ^ 2 by omega]
  have heqz : (y : ℤ) ^ 4 + ((x : ℤ) + 1) ^ 2 = 5 * x * (y : ℤ) ^ 2 := by exact_mod_cast heq
  have hmulz : (x : ℤ) * x' = (y : ℤ) ^ 4 + 1 := by rw [hx'z]; linear_combination -heqz
  have hgt_y2 : y ^ 2 < x' := by
    exact_mod_cast lt_of_mul_lt_mul_left
      (by nlinarith [hmulz, (by exact_mod_cast hxy : (x : ℤ) ≤ y ^ 2)] : (x : ℤ) * y ^ 2 < x * x')
      (Int.natCast_nonneg x)
  have heq'z : (y : ℤ) ^ 4 + ((x' : ℤ) + 1) ^ 2 = 5 * x' * (y : ℤ) ^ 2 := by
    rw [hx'z]; linear_combination heqz
  have hdvd2 : y ^ 2 ∣ (x' + 1) ^ 2 := ⟨5 * x' - y ^ 2, by
    exact_mod_cast (by zify [show y ^ 2 ≤ 5 * x' by nlinarith]; linear_combination -heq'z :
      (y : ℤ) ^ 2 * (5 * x' - y ^ 2 : ℕ) = (x' + 1 : ℕ) ^ 2).symm⟩
  have hyy' : y * ((x' + 1) / y) = x' + 1 := Nat.mul_div_cancel' (nat_dvd_of_sq_dvd_sq hy hdvd2)
  let y' : ℕ := (x' + 1) / y
  have hy'sq : y' ^ 2 = 5 * x' - y ^ 2 := by
    have h1 : (y : ℤ) * y' = x' + 1 := by exact_mod_cast hyy'
    have h0 := (mul_eq_zero.mp (by linear_combination (y * y' + x' + 1) * h1 + heq'z :
      (y : ℤ) ^ 2 * ((y' : ℤ) ^ 2 + (y : ℤ) ^ 2 - 5 * x') = 0)).resolve_left
      (pow_ne_zero 2 (by exact_mod_cast hy.ne'))
    zify [show y ^ 2 ≤ 5 * x' by nlinarith]; linarith
  have hy'gt : y < y' := by_contra fun hle ↦ by have := Nat.pow_le_pow_left (not_lt.mp hle) 2; omega
  have heq'' : y' ^ 4 + (x' + 1) ^ 2 = 5 * x' * y' ^ 2 := by
    have h1 : (y : ℤ) * y' = x' + 1 := by exact_mod_cast hyy'
    have h2 : (y' : ℤ) ^ 2 + (y : ℤ) ^ 2 = 5 * x' := by
      zify [show y ^ 2 ≤ 5 * x' by nlinarith] at hy'sq; linarith
    exact_mod_cast (by linear_combination -(y * y' + x' + 1) * h1 + (y' : ℤ) ^ 2 * h2 :
      (y' : ℤ) ^ 4 + ((x' : ℤ) + 1) ^ 2 = 5 * x' * (y' : ℤ) ^ 2)
  exact ⟨lt_trans (pow_pos hy 2) hgt_y2, lt_trans hy hy'gt, by rw [hy'sq]; omega, heq'', hy'gt⟩

private lemma affine14Seq_inv : ∀ n : ℕ,
    0 < (affine14Seq n).1 ∧ 0 < (affine14Seq n).2 ∧
      (affine14Seq n).1 ≤ (affine14Seq n).2 ^ 2 ∧
      (affine14Seq n).2 ^ 4 + ((affine14Seq n).1 + 1) ^ 2 =
        5 * (affine14Seq n).1 * (affine14Seq n).2 ^ 2
  | 0 => by simp [affine14Seq]
  | n + 1 => by
    obtain ⟨hx, hy, hxy, heq⟩ := affine14Seq_inv n
    have hs := affine14Step_inv hx hy hxy heq
    dsimp only [affine14Seq]; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

/-- **Remark 4.8 (`A(1, -4)`)**: `affine14ConcreteLaurent` takes value `5` infinitely often on
`ℕ₊²`. -/
theorem infinite_pos_solutions_affine14ConcreteLaurent :
    {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
      laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
        (Nat.cast_ne_zero.mpr hx₂.ne') affine14ConcreteLaurent = 5}.Infinite := by
  refine infinite_of_strictMono_snd affine14Seq (fun n ↦ ?_) (fun n ↦ ?_)
  · obtain ⟨hx, hy, hxy, heq⟩ := affine14Seq_inv n; exact (affine14Step_inv hx hy hxy heq).2.2.2.2
  · obtain ⟨hx, hy, _, heq⟩ := affine14Seq_inv n; refine ⟨hx, hy, ?_⟩
    have hxq : ((affine14Seq n).1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
    have hyq : ((affine14Seq n).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
    have hq : ((affine14Seq n).2 : ℚ) ^ 4 + (((affine14Seq n).1 : ℚ) + 1) ^ 2 =
        5 * (affine14Seq n).1 * ((affine14Seq n).2 : ℚ) ^ 2 := by exact_mod_cast heq
    rw [affine14ConcreteLaurent_def]
    simp only [map_add, map_mul, map_ofNat, laurentEval_lmon, zpow_zero, zpow_one,
      zpow_two_rat, zpow_neg_one_rat, zpow_neg_two_rat]; field_simp; linarith

private lemma affine22ConcreteLaurent_ne_algebraMap (c : ℚ) :
    affine22ConcreteLaurent ≠ algebraMap ℚ LaurentPoly2 c := fun h ↦ by
  have hc := congrArg (fun L : LaurentPoly2 ↦ L.coeff (1, -1)) h
  rw [affine22ConcreteLaurent_def, coeff_algebraMap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_lmon, coeff_lmon, coeff_lmon] at hc
  norm_num at hc

private lemma affine14ConcreteLaurent_ne_algebraMap (c : ℚ) :
    affine14ConcreteLaurent ≠ algebraMap ℚ LaurentPoly2 c := fun h ↦ by
  have hc := congrArg (fun L : LaurentPoly2 ↦ L.coeff (-1, 2)) h
  have h2 : (2 : LaurentPoly2) = ((2 : ℕ) : LaurentPoly2) := rfl
  rw [affine14ConcreteLaurent_def, coeff_algebraMap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_lmon, coeff_lmon, coeff_lmon, h2, coeff_natCast_mul_lmon] at hc
  norm_num at hc

/-- **Remark 4.8 (affine vs. finite type, `A(2, -2)`)**: `affine22ConcreteLaurent` (and
`affine22RatInvariant`) cannot arise from the finite-type formula `Φ(F(cᵢ))` of types
`A₁ × A₁`, `A₂`, `B₂`, or `G₂` for any non-constant non-negative `Φ` and `F`. -/
theorem affine22_ne_finiteTypeInvariantLaurent :
    (∀ (Φ : MvPolynomial (Fin 4) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ∧
        affine22RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 10) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent a2LaurentClusters Φ F ∧
        affine22RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 6) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent b2LaurentClusters Φ F ∧
        affine22RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 8) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent g2LaurentClusters Φ F ∧
        affine22RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent a1a1LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine22ConcreteLaurent (heq ▸
        (isReductiveLaurent_a1a1_iff_not_isConst hΦnn hΦnc hΦsym hfnn hfnc).mpr
          fun c hcon ↦ affine22ConcreteLaurent_ne_algebraMap c (heq.trans hcon))
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine22ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent a2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine22ConcreteLaurent
        (heq ▸ isReductiveLaurent_a2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine22ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent b2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine22ConcreteLaurent
        (heq ▸ isReductiveLaurent_b2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine22ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine22ConcreteLaurent ≠ finiteTypeInvariantLaurent g2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine22ConcreteLaurent
        (heq ▸ isReductiveLaurent_g2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine22ConcreteLaurent.trans hrat))⟩

/-- **Remark 4.8 (affine vs. finite type, `A(1, -4)`)**: `affine14ConcreteLaurent` (and
`affine14RatInvariant`) cannot arise from the finite-type formula `Φ(F(cᵢ))` of types
`A₁ × A₁`, `A₂`, `B₂`, or `G₂` for any non-constant non-negative `Φ` and `F`. -/
theorem affine14_ne_finiteTypeInvariantLaurent :
    (∀ (Φ : MvPolynomial (Fin 4) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent a1a1LaurentClusters Φ F ∧
        affine14RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent a1a1LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 10) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent a2LaurentClusters Φ F ∧
        affine14RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent a2LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 6) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent b2LaurentClusters Φ F ∧
        affine14RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent b2LaurentClusters Φ F)) ∧
    (∀ (Φ : MvPolynomial (Fin 8) ℚ), (∀ s, 0 ≤ Φ.coeff s) → (∀ c : ℚ, Φ ≠ MvPolynomial.C c) →
      MvPolynomial.IsSymmetric Φ → ∀ (F : MvPolynomial (Fin 2) ℚ),
      (∀ s, 0 ≤ F.coeff s) → (∀ c : ℚ, F ≠ MvPolynomial.C c) →
      affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent g2LaurentClusters Φ F ∧
        affine14RatInvariant ≠
          laurentToRatFun (finiteTypeInvariantLaurent g2LaurentClusters Φ F)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent a1a1LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine14ConcreteLaurent (heq ▸
        (isReductiveLaurent_a1a1_iff_not_isConst hΦnn hΦnc hΦsym hfnn hfnc).mpr
          fun c hcon ↦ affine14ConcreteLaurent_ne_algebraMap c (heq.trans hcon))
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine14ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent a2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine14ConcreteLaurent
        (heq ▸ isReductiveLaurent_a2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine14ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent b2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine14ConcreteLaurent
        (heq ▸ isReductiveLaurent_b2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine14ConcreteLaurent.trans hrat))⟩
  · intro Φ hΦnn hΦnc hΦsym F hfnn hfnc
    have hne : affine14ConcreteLaurent ≠ finiteTypeInvariantLaurent g2LaurentClusters Φ F :=
      fun heq ↦ not_isReductiveLaurent_affine14ConcreteLaurent
        (heq ▸ isReductiveLaurent_g2 hΦnn hΦnc hΦsym hfnn hfnc)
    exact ⟨hne, fun hrat ↦ hne (laurentToRatFun_injective
      (laurentToRatFun_affine14ConcreteLaurent.trans hrat))⟩

private lemma algebraMap_mvPoly_ne_zero {P : MvPolynomial (Fin 2) ℚ}
    (h : MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ)) P ≠ 0) :
    algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P ≠ 0 := fun h0 ↦ by
  have hP0 : P = 0 := IsFractionRing.to_map_eq_zero_iff.mp h0
  rw [hP0, map_zero] at h; exact h rfl

private lemma initialSeed_rankTwo_mutate_zero {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ((initialSeed (rankTwoMatrix m n)).mutateWord [0]).x 0 =
      (ratVar 1 ^ n.toNat + 1) / ratVar 0 ∧
    ((initialSeed (rankTwoMatrix m n)).mutateWord [0]).x 1 = ratVar 1 := by
  have hn_pos : (-n)⁺ = 0 := posPart_eq_zero.mpr (neg_nonpos.mpr hn)
  have hn_neg : (-n)⁻ = n := (negPart_of_nonpos (neg_nonpos.mpr hn)).trans (neg_neg n)
  have _ := hm
  constructor
  · simp [TauCeti.ClusterSeed.mutateWord_cons, TauCeti.ClusterSeed.mutateWord_nil,
      TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two,
      hn_pos, hn_neg, inv_mul_eq_div]; ring
  · simp [TauCeti.ClusterSeed.mutateWord_cons, TauCeti.ClusterSeed.mutateWord_nil,
      TauCeti.ClusterSeed.mutate_x_of_ne]

private lemma initialSeed_rankTwo_mutate_one {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ((initialSeed (rankTwoMatrix m n)).mutateWord [1]).x 0 = ratVar 0 ∧
    ((initialSeed (rankTwoMatrix m n)).mutateWord [1]).x 1 =
      (ratVar 0 ^ m.toNat + 1) / ratVar 1 := by
  have hm_pos : m⁺ = m := posPart_of_nonneg hm
  have hm_neg : m⁻ = 0 := negPart_eq_zero.mpr hm
  have _ := hn
  constructor
  · simp [TauCeti.ClusterSeed.mutateWord_cons, TauCeti.ClusterSeed.mutateWord_nil,
      TauCeti.ClusterSeed.mutate_x_of_ne]
  · simp [TauCeti.ClusterSeed.mutateWord_cons, TauCeti.ClusterSeed.mutateWord_nil,
      TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
      TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_two,
      hm_pos, hm_neg, inv_mul_eq_div]

private lemma not_isMutationInvariant_affine22_one_n {n : ℤ} (hn : 0 ≤ n) :
    ¬ IsMutationInvariant (rankTwoMatrix 1 n) affine22RatInvariant := by
  intro hinv
  have hall := rankTwoMatrix_allDiagZero zero_le_one hn
  have hmut := ((isMutationInvariant_iff_of_allDiagZero hall affine22RatInvariant).mp hinv).2 [1]
  have hstep := initialSeed_rankTwo_mutate_one zero_le_one hn
  rw [affine22RatInvariant_def, map_div₀, map_add, map_add, map_pow, map_pow, map_one, map_mul,
    seedEval_ratVar, seedEval_ratVar, hstep.1, hstep.2] at hmut
  simp only [show (1 : ℤ).toNat = 1 from rfl, pow_one] at hmut
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  have h01 : ratVar (n := 2) 0 + 1 ≠ 0 := by
    rw [ratVar_def, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)), ← map_add]
    exact algebraMap_mvPoly_ne_zero (by simp)
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + (MvPolynomial.X 0 + 1) ^ 2 +
      MvPolynomial.X 1 ^ 2
  let Q : MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.X 0 + 1) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1)
  have hrat : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P =
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q := by
    simp only [P, Q, map_add, map_mul, map_pow, map_one, ← ratVar_def]
    field_simp at hmut; linear_combination hmut
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (2 : ℚ) else 1))
    (IsFractionRing.injective _ _ hrat)
  have hnum : (2 ^ 2 * 1 ^ 2 + (2 + 1) ^ 2 + 1 ^ 2 : ℚ) = (2 + 1) * (2 ^ 2 + 1 ^ 2 + 1) := by
    simpa [P, Q] using hev
  norm_num at hnum

private lemma not_isMutationInvariant_affine14_le_three {m n : ℤ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hn3 : n ≤ 3) :
    ¬ IsMutationInvariant (rankTwoMatrix m n) affine14RatInvariant := by
  intro hinv
  have hall := rankTwoMatrix_allDiagZero hm hn
  have hmut := ((isMutationInvariant_iff_of_allDiagZero hall affine14RatInvariant).mp hinv).2 [0]
  have hstep := initialSeed_rankTwo_mutate_zero hm hn
  rw [affine14RatInvariant_def, map_div₀, map_add, map_add, map_add, map_pow, map_pow, map_mul,
    map_ofNat, map_one, map_mul, map_pow, seedEval_ratVar, seedEval_ratVar,
    hstep.1, hstep.2] at hmut
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  have h1n : ratVar (n := 2) 1 ^ n.toNat + 1 ≠ 0 := by
    rw [ratVar_def, ← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)),
      ← map_add]
    exact algebraMap_mvPoly_ne_zero (by simp)
  let u : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1 ^ n.toNat + 1
  let P : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 + u ^ 2 +
      2 * MvPolynomial.X 0 * u + MvPolynomial.X 0 ^ 2
  let Q : MvPolynomial (Fin 2) ℚ :=
    u * (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 + 1)
  have hrat : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P =
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q := by
    simp only [P, Q, u, map_add, map_mul, map_pow, map_ofNat, map_one, ← ratVar_def]
    field_simp at hmut; linear_combination hmut
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (1 : ℚ) else 2))
    (IsFractionRing.injective _ _ hrat)
  have hpoly : (1 : ℚ) ^ 2 * 2 ^ 4 + (2 ^ n.toNat + 1) ^ 2 + 2 * 1 * (2 ^ n.toNat + 1) + 1 ^ 2 =
      (2 ^ n.toNat + 1) * (2 ^ 4 + 1 ^ 2 + 2 * 1 + 1) := by simpa [P, Q, u] using hev
  have hnat : n.toNat = 0 ∨ n.toNat = 1 ∨ n.toNat = 2 ∨ n.toNat = 3 := by omega
  rcases hnat with h | h | h | h <;> rw [h] at hpoly <;> norm_num at hpoly

/-- **Remark 4.8 (not mutation invariant of rank-2 finite type, `A(2, -2)`)**:
`affine22RatInvariant` is not a mutation invariant of any finite-type rank-2 cluster algebra
(`A₁ × A₁`, `A₂`, `B₂`, or `G₂`). -/
theorem not_isMutationInvariant_affine22_finiteType :
    ¬ IsMutationInvariant (rankTwoMatrix 0 0) affine22RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 1) affine22RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 2) affine22RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 3) affine22RatInvariant := by
  refine ⟨?_,
    not_isMutationInvariant_affine22_one_n zero_le_one,
    not_isMutationInvariant_affine22_one_n (by decide),
    not_isMutationInvariant_affine22_one_n (by decide)⟩
  intro hinv
  have hall := rankTwoMatrix_allDiagZero le_rfl le_rfl
  have hmut := ((isMutationInvariant_iff_of_allDiagZero hall affine22RatInvariant).mp hinv).2 [0]
  have hstep := initialSeed_rankTwo_mutate_zero le_rfl le_rfl
  rw [affine22RatInvariant_def, map_div₀, map_add, map_add, map_pow, map_pow, map_one, map_mul,
    seedEval_ratVar, seedEval_ratVar, hstep.1, hstep.2] at hmut
  simp only [show (0 : ℤ).toNat = 0 from rfl, pow_zero] at hmut
  have h11 : (1 + 1 : RatFun 2) = 2 := by ring
  have h2ne : (2 : RatFun 2) ≠ 0 := by
    rw [← map_ofNat (algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)) 2]
    exact algebraMap_mvPoly_ne_zero (by simp)
  rw [h11] at hmut
  have hx0 := ratVar_ne_zero (n := 2) 0
  have hx1 := ratVar_ne_zero (n := 2) 1
  let P : MvPolynomial (Fin 2) ℚ :=
    4 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2
  let Q : MvPolynomial (Fin 2) ℚ :=
    2 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1)
  have hrat : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P =
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q := by
    simp only [P, Q, map_add, map_mul, map_pow, map_ofNat, map_one, ← ratVar_def]
    field_simp at hmut; linear_combination hmut
  have hev := congrArg (MvPolynomial.eval (fun i : Fin 2 ↦ if i = 0 then (3 : ℚ) else 2))
    (IsFractionRing.injective _ _ hrat)
  have hnum : (4 + 3 ^ 2 * 2 ^ 2 + 3 ^ 2 : ℚ) = 2 * (3 ^ 2 + 2 ^ 2 + 1) := by
    simpa [P, Q] using hev
  norm_num at hnum

/-- **Remark 4.8 (not mutation invariant of rank-2 finite type, `A(1, -4)`)**:
`affine14RatInvariant` is not a mutation invariant of any finite-type rank-2 cluster algebra
(`A₁ × A₁`, `A₂`, `B₂`, or `G₂`). -/
theorem not_isMutationInvariant_affine14_finiteType :
    ¬ IsMutationInvariant (rankTwoMatrix 0 0) affine14RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 1) affine14RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 2) affine14RatInvariant ∧
    ¬ IsMutationInvariant (rankTwoMatrix 1 3) affine14RatInvariant :=
  ⟨not_isMutationInvariant_affine14_le_three le_rfl le_rfl (by decide),
   not_isMutationInvariant_affine14_le_three zero_le_one zero_le_one (by decide),
   not_isMutationInvariant_affine14_le_three zero_le_one (by decide) (by decide),
   not_isMutationInvariant_affine14_le_three zero_le_one (by decide) (by decide)⟩

/-- **Remark 4.8 (not from general Theorem 4.1 formula, `A(2, -2)`)**:
`affine22RatInvariant` cannot equal `Φ(F(cᵢ))` for any symmetric polynomial `Φ` over `ℚ` and
rational function `F ∈ RatFun 2` of types `A₁ × A₁`, `A₂`, `B₂`, or `G₂`. -/
theorem affine22RatInvariant_ne_symmetric_formula :
    (∀ (Φ : MvPolynomial (Fin 4) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine22RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 4 ↦
          seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 10) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine22RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 10 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 6) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine22RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 6 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
            (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 8) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine22RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 8 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
            (altWord i.val) F) Φ) := by
  have hnc := isLaurentMutationInvariant_affine22.1.1
  have hni := not_isMutationInvariant_affine22_finiteType
  refine ⟨fun Φ F hsym heq ↦ hni.1 ((isMutationInvariant_a1a1_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.1 ((isMutationInvariant_a2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.2.1 ((isMutationInvariant_b2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.2.2 ((isMutationInvariant_g2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩)⟩

/-- **Remark 4.8 (not from general Theorem 4.1 formula, `A(1, -4)`)**:
`affine14RatInvariant` cannot equal `Φ(F(cᵢ))` for any symmetric polynomial `Φ` over `ℚ` and
rational function `F ∈ RatFun 2` of types `A₁ × A₁`, `A₂`, `B₂`, or `G₂`. -/
theorem affine14RatInvariant_ne_symmetric_formula :
    (∀ (Φ : MvPolynomial (Fin 4) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine14RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 4 ↦
          seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 10) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine14RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 10 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 6) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine14RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 6 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
            (altWord i.val) F) Φ) ∧
    (∀ (Φ : MvPolynomial (Fin 8) ℚ) (F : RatFun 2), MvPolynomial.IsSymmetric Φ →
      affine14RatInvariant ≠ MvPolynomial.aeval
        (fun i : Fin 8 ↦
          seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
            (altWord i.val) F) Φ) := by
  have hnc := isLaurentMutationInvariant_affine14.1.1
  have hni := not_isMutationInvariant_affine14_finiteType
  refine ⟨fun Φ F hsym heq ↦ hni.1 ((isMutationInvariant_a1a1_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.1 ((isMutationInvariant_a2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.2.1 ((isMutationInvariant_b2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩),
    fun Φ F hsym heq ↦ hni.2.2.2 ((isMutationInvariant_g2_iff _).mpr ⟨hnc, Φ, F, hsym, heq⟩)⟩

end ConcreteAndRemark48

/-! ### 2. Compiling Counterexamples Documented in `README.md#formalization-notes` -/

section ErrataCounterexamples

private lemma isNonneg_mvPoly_mul {ι : Type*} {P Q : MvPolynomial ι ℚ}
    (hP : ∀ s, 0 ≤ P.coeff s) (hQ : ∀ s, 0 ≤ Q.coeff s) (s : ι →₀ ℕ) :
    0 ≤ (P * Q).coeff s := by
  classical
  rw [MvPolynomial.coeff_mul]; exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hP _) (hQ _)

private lemma isNonneg_mvPoly_X {ι : Type*} (i : ι) (s : ι →₀ ℕ) :
    0 ≤ (MvPolynomial.X i : MvPolynomial ι ℚ).coeff s := by
  classical
  rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num

private lemma mvPoly_ne_C_of_coeff {ι : Type*} (P : MvPolynomial ι ℚ) (s : ι →₀ ℕ)
    (hs : s ≠ 0) (hc : P.coeff s ≠ 0) : ∀ c : ℚ, P ≠ MvPolynomial.C c := by
  classical
  intro c heq; have h0 := congrArg (fun p : MvPolynomial ι ℚ ↦ p.coeff s) heq
  rw [MvPolynomial.coeff_C] at h0; split_ifs at h0 with hs0 <;> [exact hs hs0.symm; exact hc h0]

private lemma mvPoly_X_eq_monomial {ι : Type*} (i : ι) :
    (MvPolynomial.X i : MvPolynomial ι ℚ) = MvPolynomial.monomial (Finsupp.single i 1) 1 := by
  classical
  ext s; rw [MvPolynomial.coeff_X, MvPolynomial.coeff_monomial, eq_comm]

private lemma not_dependsOnY_add {L₁ L₂ : LaurentPoly2}
    (h₁ : ¬ DependsOnY L₁) (h₂ : ¬ DependsOnY L₂) : ¬ DependsOnY (L₁ + L₂) := by
  rw [dependsOnY_iff]; rintro ⟨p, hp, hp2⟩
  rcases Finset.mem_union.mp (Finsupp.support_add hp) with h | h <;>
    [exact h₁ ((dependsOnY_iff _).mpr ⟨p, h, hp2⟩); exact h₂ ((dependsOnY_iff _).mpr ⟨p, h, hp2⟩)]

private lemma not_dependsOnY_mul {L₁ L₂ : LaurentPoly2}
    (h₁ : ¬ DependsOnY L₁) (h₂ : ¬ DependsOnY L₂) : ¬ DependsOnY (L₁ * L₂) := by
  classical
  rw [dependsOnY_iff]; rintro ⟨p, hp, hp2⟩
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hp
  refine hp (Finset.sum_eq_zero fun p₁ hp₁ ↦ Finset.sum_eq_zero fun p₂ hp₂ ↦ ?_)
  dsimp only; split_ifs with heq
  · have h1 : p₁.2 = 0 := by_contra fun hn ↦ h₁ ((dependsOnY_iff _).mpr ⟨p₁, hp₁, hn⟩)
    have h2 : p₂.2 = 0 := by_contra fun hn ↦ h₂ ((dependsOnY_iff _).mpr ⟨p₂, hp₂, hn⟩)
    rw [← heq] at hp2; simp [h1, h2] at hp2
  · rfl

private lemma not_dependsOnY_pow {L : LaurentPoly2} (h : ¬ DependsOnY L) :
    ∀ n : ℕ, ¬ DependsOnY (L ^ n)
  | 0 => by rw [pow_zero, dependsOnY_iff]; rintro ⟨p, hp, hp2⟩
            have hp0 := mem_support_lmon.mp (by simpa [← lmon_zero_zero] using hp)
            simp [hp0] at hp2
  | n + 1 => by rw [pow_succ]; exact not_dependsOnY_mul (not_dependsOnY_pow h n) h

private lemma not_dependsOnY_natCast (n : ℕ) : ¬ DependsOnY (n : LaurentPoly2) := by
  rw [dependsOnY_iff]; rintro ⟨p, hp, hp2⟩
  rw [Finsupp.mem_support_iff, coeff_natCast] at hp
  split_ifs at hp with h0 <;> [exact hp2 (by rw [← h0]); exact hp rfl]

private lemma not_dependsOnY_lmon_zero (a : ℤ) : ¬ DependsOnY (lmon a 0) := by
  rw [dependsOnY_iff]; rintro ⟨p, hp, hp2⟩; rw [mem_support_lmon.mp hp] at hp2; exact hp2 rfl

private noncomputable def phiProd4 : MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

private lemma phiProd4_props :
    (∀ s, 0 ≤ phiProd4.coeff s) ∧ (∀ c : ℚ, phiProd4 ≠ MvPolynomial.C c) ∧
      MvPolynomial.IsSymmetric phiProd4 := by
  have hnn : ∀ s, 0 ≤ phiProd4.coeff s :=
    isNonneg_mvPoly_mul (ι := Fin 4) (isNonneg_mvPoly_mul (ι := Fin 4)
      (isNonneg_mvPoly_mul (ι := Fin 4) (isNonneg_mvPoly_X 0) (isNonneg_mvPoly_X 1))
      (isNonneg_mvPoly_X 2)) (isNonneg_mvPoly_X 3)
  let s : Fin 4 →₀ ℕ :=
    Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  have hm : phiProd4 = MvPolynomial.monomial s 1 := by
    simp only [phiProd4, s, mvPoly_X_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
  refine ⟨hnn, mvPoly_ne_C_of_coeff phiProd4 s (fun h0 ↦ by
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h0; simp [s] at this)
    (by rw [hm, MvPolynomial.coeff_monomial]; norm_num), fun σ ↦ ?_⟩
  rw [show phiProd4 = ∏ i : Fin 4, MvPolynomial.X i by rw [Fin.prod_univ_four]; rfl, map_prod]
  simp_rw [MvPolynomial.rename_X]; exact Equiv.prod_comp σ MvPolynomial.X

private lemma phiSum_props (n : ℕ) [NeZero n] :
    let Φ : MvPolynomial (Fin n) ℚ := ∑ i : Fin n, MvPolynomial.X i
    (∀ s, 0 ≤ Φ.coeff s) ∧ (∀ c : ℚ, Φ ≠ MvPolynomial.C c) ∧ MvPolynomial.IsSymmetric Φ := by
  intro Φ
  exact ⟨fun s ↦ by rw [MvPolynomial.coeff_sum]; exact Finset.sum_nonneg fun i _ ↦
      isNonneg_mvPoly_X i s,
    mvPoly_ne_C_of_coeff Φ (Finsupp.single 0 1) (by simp) (by simp [Φ, MvPolynomial.coeff_X]),
    fun σ ↦ by rw [map_sum]; simp_rw [MvPolynomial.rename_X]; exact Equiv.sum_comp σ _⟩

private lemma fin10_sum_eq (f : Fin 10 → ℚ) :
    ∑ i : Fin 10, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have h10 : (Finset.univ : Finset (Fin 10)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by decide
  rw [h10]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

/-- **Erratum 1a (Theorem 4.5 on `A₁ × A₁`, constant invariant)**:
`Φ = X₀ X₁ X₂ X₃` and `F = X₀ X₁` yield constant `T = 16`, violating reductivity and finiteness. -/
theorem erratum_thm45_a1a1_const :
    let Φ : MvPolynomial (Fin 4) ℚ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
    let F : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
    let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
    (∀ s, 0 ≤ Φ.coeff s) ∧ (∀ c : ℚ, Φ ≠ MvPolynomial.C c) ∧ MvPolynomial.IsSymmetric Φ ∧
      (∀ s, 0 ≤ F.coeff s) ∧ (∀ c : ℚ, F ≠ MvPolynomial.C c) ∧
      T = algebraMap ℚ LaurentPoly2 16 ∧ ¬ IsReductiveLaurent T ∧
      {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
        laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') T =
        laurentEval 1 1 one_ne_zero one_ne_zero T}.Infinite := by
  let Φ := phiProd4; let F : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 * MvPolynomial.X 1
  let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
  obtain ⟨hΦnn, hΦnc, hΦsym⟩ := phiProd4_props
  have hFnn := isNonneg_mvPoly_mul (ι := Fin 2) (isNonneg_mvPoly_X 0) (isNonneg_mvPoly_X 1)
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hFnc : ∀ c : ℚ, F ≠ MvPolynomial.C c := mvPoly_ne_C_of_coeff F s
    (fun h0 ↦ by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0; simp [s] at this)
    (by simp only [F, s, mvPoly_X_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]; norm_num)
  have hT16 : T = algebraMap ℚ LaurentPoly2 16 := by
    simp only [T, finiteTypeInvariantLaurent_apply, Φ, phiProd4, F, map_mul, MvPolynomial.aeval_X,
      eval2Laurent_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, a1a1LaurentClusters_apply]
    calc (lmon 1 0 * lmon 0 1) * (2 * lmon (-1) 0 * lmon 0 1) *
          (2 * lmon (-1) 0 * (2 * lmon 0 (-1))) * (lmon 1 0 * (2 * lmon 0 (-1)))
        = 16 * ((lmon 1 0 * lmon (-1) 0) * (lmon 1 0 * lmon (-1) 0) *
            (lmon 0 1 * lmon 0 (-1)) * (lmon 0 1 * lmon 0 (-1))) := by ring
      _ = 16 := by simp
      _ = algebraMap ℚ LaurentPoly2 16 := (map_ofNat (algebraMap ℚ LaurentPoly2) 16).symm
  have hny : ¬ DependsOnY T := by rw [hT16, map_ofNat]; exact not_dependsOnY_natCast 16
  exact ⟨hΦnn, hΦnc, hΦsym, hFnn, hFnc, hT16,
    fun hred ↦ (isReductiveLaurent_a1a1_iff_not_isConst hΦnn hΦnc hΦsym hFnn hFnc).mp hred 16 hT16,
    infinite_pos_solutions_of_not_dependsOnY hny one_pos one_pos⟩

/-- **Erratum 1b (Theorem 4.5 on `A₁ × A₁`, univariate invariant)**:
`Φ = ∑ i, Xᵢ` and `F = X₀` give reductive `T = 2 x₁ + 4 x₁⁻¹` with infinitely many solutions. -/
theorem erratum_thm45_a1a1_univar :
    let Φ : MvPolynomial (Fin 4) ℚ := ∑ i : Fin 4, MvPolynomial.X i
    let F : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
    (∀ s, 0 ≤ Φ.coeff s) ∧ (∀ c : ℚ, Φ ≠ MvPolynomial.C c) ∧ MvPolynomial.IsSymmetric Φ ∧
      (∀ s, 0 ≤ F.coeff s) ∧ (∀ c : ℚ, F ≠ MvPolynomial.C c) ∧
      T = 2 * lmon 1 0 + 4 * lmon (-1) 0 ∧ IsReductiveLaurent T ∧ ¬ DependsOnY T ∧
      {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
        laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') T =
        laurentEval 1 1 one_ne_zero one_ne_zero T}.Infinite := by
  let Φ : MvPolynomial (Fin 4) ℚ := ∑ i : Fin 4, MvPolynomial.X i
  let F : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
  let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
  obtain ⟨hΦnn, hΦnc, hΦsym⟩ := phiSum_props 4
  have hFnc : ∀ c : ℚ, F ≠ MvPolynomial.C c := mvPoly_ne_C_of_coeff F (Finsupp.single 0 1)
    (by simp) (by simp [F, MvPolynomial.coeff_X])
  have hTeq : T = 2 * lmon 1 0 + 4 * lmon (-1) 0 := by
    simp only [T, finiteTypeInvariantLaurent_apply, Φ, F, Fin.sum_univ_four, map_add,
      MvPolynomial.aeval_X, eval2Laurent_apply, Fin.isValue, ↓reduceIte, a1a1LaurentClusters_apply]
    ring
  have hred : IsReductiveLaurent T := by
    rw [hTeq]
    have h2 : (2 : LaurentPoly2) = ((2 : ℕ) : LaurentPoly2) := rfl
    have h4 : (4 : LaurentPoly2) = ((4 : ℕ) : LaurentPoly2) := rfl
    refine (isReductiveLaurent_iff _).mpr
      ⟨(isNonnegLaurent_natCast_mul_lmon 2 1 0).add (isNonnegLaurent_natCast_mul_lmon 4 (-1) 0),
        (1, 0), Finsupp.mem_support_iff.mpr (by
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h2, h4,
            coeff_natCast_mul_lmon, coeff_natCast_mul_lmon]; norm_num),
        zero_le_one, le_rfl, by decide⟩
  have hny : ¬ DependsOnY T := by
    rw [hTeq]; exact not_dependsOnY_add
      (not_dependsOnY_mul (not_dependsOnY_natCast 2) (not_dependsOnY_lmon_zero 1))
      (not_dependsOnY_mul (not_dependsOnY_natCast 4) (not_dependsOnY_lmon_zero (-1)))
  exact ⟨hΦnn, hΦnc, hΦsym, isNonneg_mvPoly_X 0, hFnc, hTeq, hred, hny,
    infinite_pos_solutions_of_not_dependsOnY hny one_pos one_pos⟩

/-- **Erratum 1c (Theorem 4.5 on `A₁ × A₁`, bivariate `F`)**:
Even when `F = (X₀ + 1) X₁` depends on both variables, `Φ = X₀ X₁ X₂ X₃` yields a non-constant
reductive invariant `T = 4 (x₁ + 3 + 2 x₁⁻¹)²` independent of `x₂`. -/
theorem erratum_thm45_a1a1_bivar_F :
    let Φ : MvPolynomial (Fin 4) ℚ :=
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
    let F : MvPolynomial (Fin 2) ℚ := (MvPolynomial.X 0 + 1) * MvPolynomial.X 1
    let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
    (∀ s, 0 ≤ Φ.coeff s) ∧ (∀ c : ℚ, Φ ≠ MvPolynomial.C c) ∧ MvPolynomial.IsSymmetric Φ ∧
      (∀ s, 0 ≤ F.coeff s) ∧ (∀ c : ℚ, F ≠ MvPolynomial.C c) ∧
      (∃ s ∈ F.support, s 0 ≠ 0) ∧ (∃ s ∈ F.support, s 1 ≠ 0) ∧
      IsReductiveLaurent T ∧ ¬ DependsOnY T ∧
      {p : ℕ × ℕ | ∃ (hx₁ : 0 < p.1) (hx₂ : 0 < p.2),
        laurentEval (p.1 : ℚ) (p.2 : ℚ) (Nat.cast_ne_zero.mpr hx₁.ne')
          (Nat.cast_ne_zero.mpr hx₂.ne') T =
        laurentEval 1 1 one_ne_zero one_ne_zero T}.Infinite := by
  let Φ := phiProd4; let F : MvPolynomial (Fin 2) ℚ := (MvPolynomial.X 0 + 1) * MvPolynomial.X 1
  let T : LaurentPoly2 := finiteTypeInvariantLaurent a1a1LaurentClusters Φ F
  obtain ⟨hΦnn, hΦnc, hΦsym⟩ := phiProd4_props
  have h1nn : ∀ s : Fin 2 →₀ ℕ, 0 ≤ (1 : MvPolynomial (Fin 2) ℚ).coeff s := by
    classical
    intro s; rw [MvPolynomial.coeff_one]; split_ifs <;> norm_num
  have hFnn : ∀ s, 0 ≤ F.coeff s := isNonneg_mvPoly_mul (ι := Fin 2)
    (fun s ↦ add_nonneg (isNonneg_mvPoly_X 0 s) (h1nn s)) (isNonneg_mvPoly_X 1)
  let s₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hFs1 : s₁ ∈ F.support := by
    have hF_form : F =
        MvPolynomial.monomial s₁ 1 + MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      simp only [F, s₁, add_mul, one_mul, mvPoly_X_eq_monomial, MvPolynomial.monomial_mul_monomial,
        mul_one]
    rw [hF_form, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ite_eq_right_iff.mpr fun h ↦ by
        have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [s₁] at this]
    norm_num
  have hFnc : ∀ c : ℚ, F ≠ MvPolynomial.C c := mvPoly_ne_C_of_coeff F s₁
    (fun h0 ↦ by have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0; simp [s₁] at this)
    (MvPolynomial.mem_support_iff.mp hFs1)
  have hTeq : T = 4 * (lmon 1 0 + 3 + 2 * lmon (-1) 0) ^ 2 := by
    simp only [T, finiteTypeInvariantLaurent_apply, Φ, phiProd4, F, map_mul, map_add, map_one,
      MvPolynomial.aeval_X, eval2Laurent_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      a1a1LaurentClusters_apply]
    have h4 : (lmon 0 1 * lmon 0 (-1) : LaurentPoly2) = 1 := by simp
    have hm1 : (lmon 1 0 * lmon (-1) 0 : LaurentPoly2) = 1 := by simp
    calc ((lmon 1 0 + 1) * lmon 0 1) * ((2 * lmon (-1) 0 + 1) * lmon 0 1) *
          ((2 * lmon (-1) 0 + 1) * (2 * lmon 0 (-1))) * ((lmon 1 0 + 1) * (2 * lmon 0 (-1)))
        = 4 * ((lmon 1 0 + 1) * (2 * lmon (-1) 0 + 1)) ^ 2 * (lmon 0 1 * lmon 0 (-1)) ^ 2 := by ring
      _ = 4 * (2 * (lmon 1 0 * lmon (-1) 0) + lmon 1 0 + 2 * lmon (-1) 0 + 1) ^ 2 := by
          rw [h4, one_pow, mul_one]; ring
      _ = 4 * (lmon 1 0 + 3 + 2 * lmon (-1) 0) ^ 2 := by rw [hm1]; ring
  have hred : IsReductiveLaurent T := by
    have h3 : IsNonnegLaurent (3 : LaurentPoly2) := by
      rw [← map_ofNat (algebraMap ℚ LaurentPoly2) 3]
      exact isNonnegLaurent_C (by norm_num)
    have hnn3 := h3.add (isNonnegLaurent_natCast_mul_lmon 2 (-1) 0)
    have hsum : lmon 1 0 + 3 + 2 * lmon (-1) 0 = lmon 1 0 + (3 + 2 * lmon (-1) 0) := by ring
    have hbase : IsReductiveLaurent (lmon 1 0 + 3 + 2 * lmon (-1) 0) :=
      (isReductiveLaurent_iff _).mpr ⟨hsum ▸ (isNonnegLaurent_lmon 1 0).add hnn3, (1, 0),
        hsum ▸ (isNonnegLaurent_lmon 1 0).mem_support_add_left hnn3 (mem_support_lmon.mpr rfl),
        zero_le_one, le_rfl, by decide⟩
    rw [hTeq, show (4 : LaurentPoly2) = algebraMap ℚ LaurentPoly2 4 from
      (map_ofNat (algebraMap ℚ LaurentPoly2) 4).symm, ← Algebra.smul_def]
    exact (hbase.pow 2 (by decide)).smul (by norm_num : (0 : ℚ) < 4)
  have hny : ¬ DependsOnY T := by
    rw [hTeq]; exact not_dependsOnY_mul (not_dependsOnY_natCast 4) (not_dependsOnY_pow
      (not_dependsOnY_add (not_dependsOnY_add (not_dependsOnY_lmon_zero 1)
        (not_dependsOnY_natCast 3)) (not_dependsOnY_mul (not_dependsOnY_natCast 2)
        (not_dependsOnY_lmon_zero (-1)))) 2)
  exact ⟨hΦnn, hΦnc, hΦsym, hFnn, hFnc, ⟨_, hFs1, by simp [s₁]⟩, ⟨_, hFs1, by simp [s₁]⟩,
    hred, hny, infinite_pos_solutions_of_not_dependsOnY hny one_pos one_pos⟩

/-- **Erratum 2 (Corollary 4.6 over `ℚ_{≥ 0}`)**:
For `A₂`, `F = (1/100)(X₀ + X₁)` and `Φ = ∑ i, Xᵢ` satisfy `T(2, 3) = T(1, 1) = 9/25`,
so `min 2 3 = 2 > 1 = ⌊9/25⌋ + 1`. -/
theorem erratum_cor46_a2_rat :
    let F : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (1 / 100 : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1)
    let Φ : MvPolynomial (Fin 10) ℚ := ∑ i : Fin 10, MvPolynomial.X i
    let T : LaurentPoly2 := finiteTypeInvariantLaurent a2LaurentClusters Φ F
    (∀ s, 0 ≤ Φ.coeff s) ∧ (∀ c : ℚ, Φ ≠ MvPolynomial.C c) ∧ MvPolynomial.IsSymmetric Φ ∧
      (∀ s, 0 ≤ F.coeff s) ∧ (∀ c : ℚ, F ≠ MvPolynomial.C c) ∧
      laurentEval (2 : ℚ) (3 : ℚ) (by norm_num) (by norm_num) T =
        laurentEval 1 1 one_ne_zero one_ne_zero T ∧
      ¬ min 2 3 ≤ Nat.floor (laurentEval 1 1 one_ne_zero one_ne_zero T) + 1 := by
  let F : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C (1 / 100 : ℚ) * (MvPolynomial.X 0 + MvPolynomial.X 1)
  let Φ : MvPolynomial (Fin 10) ℚ := ∑ i : Fin 10, MvPolynomial.X i
  let T : LaurentPoly2 := finiteTypeInvariantLaurent a2LaurentClusters Φ F
  obtain ⟨hΦnn, hΦnc, hΦsym⟩ := phiSum_props 10
  have hFnn : ∀ s, 0 ≤ F.coeff s := fun s ↦ by
    rw [MvPolynomial.coeff_C_mul]
    exact mul_nonneg (by norm_num) (add_nonneg (isNonneg_mvPoly_X 0 s) (isNonneg_mvPoly_X 1 s))
  have hne10 : (Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by simp [Finsupp.ext_iff]
  have hFnc : ∀ c : ℚ, F ≠ MvPolynomial.C c := mvPoly_ne_C_of_coeff F (Finsupp.single 0 1)
    (by simp) (by simp [F, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne10])
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have hev : ∀ (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0),
      laurentEval x y hx hy T = (1 / 100 : ℚ) *
        (4 * x + 4 * y + 4 * ((y + 1) / x) + 4 * ((x + 1) / y) + 4 * ((x + y + 1) / (x * y))) := by
    intro x y hx hy
    simp only [T, laurentEval_finiteTypeInvariantLaurent, Φ, MvPolynomial.eval_sum,
      MvPolynomial.eval_X, laurentEval_eval2Laurent, F, map_mul, MvPolynomial.eval_C,
      map_add, Fin.isValue, ↓reduceIte, h10, fin10_sum_eq, a2LaurentClusters_apply,
      map_one, laurentEval_lmon, zpow_zero, zpow_one, zpow_neg_one_rat]
    field_simp; ring
  have hval23 : laurentEval (2 : ℚ) (3 : ℚ) (by norm_num) (by norm_num) T = 9 / 25 := by
    rw [hev]; norm_num
  have hval11 : laurentEval 1 1 one_ne_zero one_ne_zero T = 9 / 25 := by rw [hev]; norm_num
  refine ⟨hΦnn, hΦnc, hΦsym, hFnn, hFnc, hval23.trans hval11.symm, ?_⟩
  rw [hval11]; norm_num [show Nat.floor (9 / 25 : ℚ) = 0 by norm_num]

end ErrataCounterexamples

end Papers.arxiv_2501_09435
