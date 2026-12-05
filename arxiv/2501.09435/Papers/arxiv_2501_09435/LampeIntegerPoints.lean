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

public import Papers.arxiv_2501_09435.LampeReducedPoints

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lampe Cluster Orbit and Positive Integer Points of the Variant Markov Invariant

Formalizes Section 5.2b of Chen--Li, *A cluster theory approach from mutation invariants to
Diophantine equations* (`arXiv:2501.09435`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a direct proof of `[Lam16, Theorem 2.6]`:

1. **Lampe's rank-3 cluster orbit and invariant preservation**: `IsLampeClusterOrbit`,
   single-step mutations `lampe_mutate_zero`, `lampe_mutate_one`, `lampe_mutate_two` for
   `lampeExchangeMatrix`, and `lampe_invariant_mutateWord`.
2. **Orbit classification (`[Lam16, Theorem 2.6]`)**: `lampe_solutions_from_one_one_one`.
3. **Theorem 5.7 / Theorem 1.4 (`exists_lampe_sol_iff`) and Remark 5.8**:
   `x₁² + x₂⁴ + x₃⁴ + 2 x₁ x₂² + 2 x₁ x₃² = k x₁ x₂² x₃²` admits positive integer solutions iff
   `k = 7`, summarized alongside Theorem 5.2 in `markov_and_lampe_integer_points`.

## Main declarations

- `Papers.«arxiv-2501.09435».IsLampeClusterOrbit`
- `Papers.«arxiv-2501.09435».lampe_mutate_zero`, `Papers.«arxiv-2501.09435».lampe_mutate_one`,
  `Papers.«arxiv-2501.09435».lampe_mutate_two`
- `Papers.«arxiv-2501.09435».lampe_invariant_mutateWord`
- `Papers.«arxiv-2501.09435».lampe_solutions_from_one_one_one`
- `Papers.«arxiv-2501.09435».exists_lampe_sol_iff`
- `Papers.«arxiv-2501.09435».markov_and_lampe_integer_points`

## Formalization notes

None (the proof of Theorem 5.7 in the source states `a, b, c ≥ 3` for `k = 1`, which holds after
also ruling out `b = 2` and `c = 2`, included directly in the formalization).
-/

public section

namespace Papers.arxiv_2501_09435

section Section5_2b

/-! ### 1. Lampe Cluster Orbit, Single-Step Mutations, and Invariant Preservation -/

/-- Cluster mutation orbit predicate for Lampe's rank-3 exchange matrix `lampeExchangeMatrix` on
`ℚ × ℚ × ℚ`. -/
def IsLampeClusterOrbit (x₀ x : ℚ × ℚ × ℚ) : Prop :=
  IsClusterOrbitOf lampeExchangeMatrix
    (fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2)
    (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2)

theorem isLampeClusterOrbit_def (x₀ x : ℚ × ℚ × ℚ) :
    IsLampeClusterOrbit x₀ x ↔
      IsClusterOrbitOf lampeExchangeMatrix
        (fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2)
        (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2) := Iff.rfl

@[simp, grind =]
theorem isLampeClusterOrbit_iff (x₀ x : ℚ × ℚ × ℚ) :
    IsLampeClusterOrbit x₀ x ↔
      ∃ w : List (Fin 3),
        ((⟨fun i : Fin 3 ↦ if i = 0 then x₀.1 else if i = 1 then x₀.2.1 else x₀.2.2,
          lampeExchangeMatrix⟩ :
            TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x =
          (fun i : Fin 3 ↦ if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2) := by
  rw [isLampeClusterOrbit_def, isClusterOrbitOf_iff]

/-- Single-step mutation of `lampeExchangeMatrix` in direction `0` sends `(x₀, x₁, x₂)` to
`((x₁⁴ + x₂⁴) / x₀, x₁, x₂)`. -/
theorem lampe_mutate_zero (x : Fin 3 → ℚ) :
    ((⟨x, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 0).x =
      fun i : Fin 3 ↦ if i = 0 then (x 1 ^ 4 + x 2 ^ 4) / x 0 else if i = 1 then x 1 else x 2 := by
  ext i; rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]; fin_cases i
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, lampeExchangeMatrix_apply,
      inv_mul_eq_div]; ring
  · simp
  · simp

/-- Single-step mutation of `lampeExchangeMatrix` in direction `1` sends `(x₀, x₁, x₂)` to
`(x₀, (x₀ + x₂²) / x₁, x₂)`. -/
theorem lampe_mutate_one (x : Fin 3 → ℚ) :
    ((⟨x, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 1).x =
      fun i : Fin 3 ↦ if i = 0 then x 0 else if i = 1 then (x 0 + x 2 ^ 2) / x 1 else x 2 := by
  ext i; rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]; fin_cases i
  · simp
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, lampeExchangeMatrix_apply,
      inv_mul_eq_div]
  · simp

/-- Single-step mutation of `lampeExchangeMatrix` in direction `2` sends `(x₀, x₁, x₂)` to
`(x₀, x₁, (x₀ + x₁²) / x₂)`. -/
theorem lampe_mutate_two (x : Fin 3 → ℚ) :
    ((⟨x, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutate 2).x =
      fun i : Fin 3 ↦ if i = 0 then x 0 else if i = 1 then x 1 else (x 0 + x 1 ^ 2) / x 2 := by
  ext i; rw [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply]; fin_cases i
  · simp
  · simp
  · simp [TauCeti.clusterExchangeBinomial_def, TauCeti.clusterPosMonomial_def,
      TauCeti.clusterNegMonomial_def, Fin.prod_univ_three, lampeExchangeMatrix_apply,
      inv_mul_eq_div]; ring

private lemma lampe_mut_eq_neg (k : Fin 3) :
    matrixMutate lampeExchangeMatrix k = -lampeExchangeMatrix := by
  ext i j; rw [matrixMutate_def, TauCeti.matrixMutation_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

private lemma isLampeClusterOrbit_step_zero_gen {p q : ℚ × ℚ × ℚ}
    (h : IsLampeClusterOrbit p q) :
    IsLampeClusterOrbit p ((q.2.1 ^ 4 + q.2.2 ^ 4) / q.1, q.2.1, q.2.2) := by
  rw [isLampeClusterOrbit_iff] at h ⊢; obtain ⟨w, hw⟩ := h; refine ⟨w ++ [0], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg lampe_mut_eq_neg, hw,
    ← TauCeti.ClusterSeed.mutate_x (s := ⟨_, lampeExchangeMatrix⟩), lampe_mutate_zero]
  ext i; fin_cases i <;> rfl

private lemma isLampeClusterOrbit_step_one_gen {p q : ℚ × ℚ × ℚ}
    (h : IsLampeClusterOrbit p q) :
    IsLampeClusterOrbit p (q.1, (q.1 + q.2.2 ^ 2) / q.2.1, q.2.2) := by
  rw [isLampeClusterOrbit_iff] at h ⊢; obtain ⟨w, hw⟩ := h; refine ⟨w ++ [1], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg lampe_mut_eq_neg, hw,
    ← TauCeti.ClusterSeed.mutate_x (s := ⟨_, lampeExchangeMatrix⟩), lampe_mutate_one]
  ext i; fin_cases i <;> rfl

private lemma isLampeClusterOrbit_step_two_gen {p q : ℚ × ℚ × ℚ}
    (h : IsLampeClusterOrbit p q) :
    IsLampeClusterOrbit p (q.1, q.2.1, (q.1 + q.2.1 ^ 2) / q.2.2) := by
  rw [isLampeClusterOrbit_iff] at h ⊢; obtain ⟨w, hw⟩ := h; refine ⟨w ++ [2], ?_⟩
  rw [mutateWord_concat_x_of_mutate_eq_neg lampe_mut_eq_neg, hw,
    ← TauCeti.ClusterSeed.mutate_x (s := ⟨_, lampeExchangeMatrix⟩), lampe_mutate_two]
  ext i; fin_cases i <;> rfl

/-- The variant Markov rational invariant
`(x₀² + x₁⁴ + x₂⁴ + 2 x₀ x₁² + 2 x₀ x₂²) / (x₀ x₁² x₂²)` is preserved along any mutation word
from any positive rational initial tuple `x₀`. -/
theorem lampe_invariant_mutateWord {x₀ : Fin 3 → ℚ} (hx₀ : ∀ i, 0 < x₀ i)
    (w : List (Fin 3)) :
    let x := ((⟨x₀, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord w).x
    (x 0 ^ 2 + x 1 ^ 4 + x 2 ^ 4 + 2 * x 0 * x 1 ^ 2 + 2 * x 0 * x 2 ^ 2) /
        (x 0 * x 1 ^ 2 * x 2 ^ 2) =
      (x₀ 0 ^ 2 + x₀ 1 ^ 4 + x₀ 2 ^ 4 + 2 * x₀ 0 * x₀ 1 ^ 2 + 2 * x₀ 0 * x₀ 2 ^ 2) /
        (x₀ 0 * x₀ 1 ^ 2 * x₀ 2 ^ 2) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u k ih =>
    let s := (⟨x₀, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord u
    have hs : ∀ i, 0 < s.x i := TauCeti.ClusterSeed.mutateWord_x_pos u hx₀
    have hstep :
        ((⟨x₀, lampeExchangeMatrix⟩ : TauCeti.ClusterSeed (Fin 3) ℚ).mutateWord (u ++ [k])).x =
          TauCeti.clusterTupleMutation s.x lampeExchangeMatrix k :=
      mutateWord_concat_x_of_mutate_eq_neg lampe_mut_eq_neg x₀ u k
    dsimp only; rw [hstep, ← TauCeti.ClusterSeed.mutate_x (s := ⟨s.x, lampeExchangeMatrix⟩)]
    have h0ne : s.x 0 ≠ 0 := (hs 0).ne'
    have h1ne : s.x 1 ≠ 0 := (hs 1).ne'
    have h2ne : s.x 2 ≠ 0 := (hs 2).ne'
    have h14 : s.x 1 ^ 4 + s.x 2 ^ 4 ≠ 0 :=
      (add_pos (pow_pos (hs 1) 4) (pow_pos (hs 2) 4)).ne'
    have h02 : s.x 0 + s.x 2 ^ 2 ≠ 0 := (add_pos (hs 0) (sq_pos_of_pos (hs 2))).ne'
    have h01 : s.x 0 + s.x 1 ^ 2 ≠ 0 := (add_pos (hs 0) (sq_pos_of_pos (hs 1))).ne'
    have h10 : ¬ ((1 : Fin 3) = 0) := by decide
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    have hih :
        (s.x 0 ^ 2 + s.x 1 ^ 4 + s.x 2 ^ 4 + 2 * s.x 0 * s.x 1 ^ 2 +
            2 * s.x 0 * s.x 2 ^ 2) / (s.x 0 * s.x 1 ^ 2 * s.x 2 ^ 2) =
          (x₀ 0 ^ 2 + x₀ 1 ^ 4 + x₀ 2 ^ 4 + 2 * x₀ 0 * x₀ 1 ^ 2 +
              2 * x₀ 0 * x₀ 2 ^ 2) / (x₀ 0 * x₀ 1 ^ 2 * x₀ 2 ^ 2) := ih
    match k with
    | 0 => rw [lampe_mutate_zero, ← hih]; simp only [↓reduceIte, h10, h20, h21]; field_simp; ring
    | 1 => rw [lampe_mutate_one, ← hih]; simp only [↓reduceIte, h10, h20, h21]; field_simp; ring
    | 2 => rw [lampe_mutate_two, ← hih]; simp only [↓reduceIte, h10, h20, h21]; field_simp; ring

/-! ### 2. Vieta Mutation Helpers and `[Lam16, Theorem 2.6]` -/

private lemma lampe_sol_div_one {k a b c : ℕ}
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = k * a * b ^ 2 * c ^ 2) :
    b ∣ a + c ^ 2 := by
  have hsum : (a + c ^ 2) ^ 2 + b ^ 2 * (b ^ 2 + 2 * a) = b ^ 2 * (k * a * c ^ 2) := by linarith
  exact dvd_of_sq_dvd_sq ((Nat.dvd_add_left ⟨b ^ 2 + 2 * a, rfl⟩).mp ⟨k * a * c ^ 2, hsum⟩)

private lemma lampe_step_zero_data {k a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = k * a * b ^ 2 * c ^ 2) :
    let a' := k * b ^ 2 * c ^ 2 - (2 * b ^ 2 + 2 * c ^ 2 + a)
    0 < a' ∧ a * a' = b ^ 4 + c ^ 4 ∧
      a' ^ 2 + b ^ 4 + c ^ 4 + 2 * a' * b ^ 2 + 2 * a' * c ^ 2 = k * a' * b ^ 2 * c ^ 2 ∧
      ((a : ℤ) - (b : ℤ) ^ 2) * ((b : ℤ) ^ 2 - (a' : ℤ)) =
        (k : ℤ) * ((b : ℤ) ^ 2) ^ 2 * (c : ℤ) ^ 2 - 4 * ((b : ℤ) ^ 2) ^ 2 -
          2 * (b : ℤ) ^ 2 * (c : ℤ) ^ 2 - ((c : ℤ) ^ 2) ^ 2 ∧
      ((a : ℤ) - (c : ℤ) ^ 2) * ((c : ℤ) ^ 2 - (a' : ℤ)) =
        (k : ℤ) * ((c : ℤ) ^ 2) ^ 2 * (b : ℤ) ^ 2 - 4 * ((c : ℤ) ^ 2) ^ 2 -
          2 * (c : ℤ) ^ 2 * (b : ℤ) ^ 2 - ((b : ℤ) ^ 2) ^ 2 := by
  have heqz : (a : ℤ) ^ 2 + (b : ℤ) ^ 4 + (c : ℤ) ^ 4 + 2 * (a : ℤ) * (b : ℤ) ^ 2 +
      2 * (a : ℤ) * (c : ℤ) ^ 2 = (k : ℤ) * (a : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 2 := by
    exact_mod_cast heq
  have hlt : 2 * b ^ 2 + 2 * c ^ 2 + a < k * b ^ 2 * c ^ 2 := by
    have hpos : 0 < b ^ 4 + c ^ 4 := by positivity
    nlinarith
  let a' := k * b ^ 2 * c ^ 2 - (2 * b ^ 2 + 2 * c ^ 2 + a)
  have ha'z : (a' : ℤ) = (k : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 2 - 2 * (b : ℤ) ^ 2 -
      2 * (c : ℤ) ^ 2 - (a : ℤ) := by dsimp [a']; zify [hlt.le]; ring
  refine ⟨by omega, ?_, ?_, by rw [ha'z]; linear_combination heqz,
    by rw [ha'z]; linear_combination heqz⟩
  · exact_mod_cast (by rw [ha'z]; linear_combination -heqz :
      (a : ℤ) * (a' : ℤ) = (b : ℤ) ^ 4 + (c : ℤ) ^ 4)
  · exact_mod_cast (by rw [ha'z]; linear_combination heqz :
      (a' : ℤ) ^ 2 + (b : ℤ) ^ 4 + (c : ℤ) ^ 4 + 2 * (a' : ℤ) * (b : ℤ) ^ 2 +
        2 * (a' : ℤ) * (c : ℤ) ^ 2 = (k : ℤ) * (a' : ℤ) * (b : ℤ) ^ 2 * (c : ℤ) ^ 2)

private lemma lampe_step_one_data {k a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = k * a * b ^ 2 * c ^ 2) :
    let b' := (a + c ^ 2) / b
    0 < b' ∧ b * b' = a + c ^ 2 ∧
      a ^ 2 + b' ^ 4 + c ^ 4 + 2 * a * b' ^ 2 + 2 * a * c ^ 2 = k * a * b' ^ 2 * c ^ 2 ∧
      ((b : ℤ) ^ 2 - (a : ℤ)) * ((a : ℤ) - (b' : ℤ) ^ 2) =
        (k : ℤ) * (a : ℤ) ^ 2 * (c : ℤ) ^ 2 - 4 * (a : ℤ) ^ 2 -
          2 * (a : ℤ) * (c : ℤ) ^ 2 - ((c : ℤ) ^ 2) ^ 2 ∧
      ((b : ℤ) ^ 2 - (c : ℤ) ^ 2) * ((c : ℤ) ^ 2 - (b' : ℤ) ^ 2) =
        (k : ℤ) * (a : ℤ) * ((c : ℤ) ^ 2) ^ 2 - 2 * ((c : ℤ) ^ 2) ^ 2 -
          4 * (a : ℤ) * (c : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
  let b' := (a + c ^ 2) / b
  have hb'_mul : b * b' = a + c ^ 2 := Nat.mul_div_cancel' (lampe_sol_div_one heq)
  have hb'_pos : 0 < b' := by nlinarith
  have hsum_b : b ^ 2 + b' ^ 2 + 2 * a = k * a * c ^ 2 := by
    have hmul : b ^ 2 * (b ^ 2 + b' ^ 2 + 2 * a) = b ^ 2 * (k * a * c ^ 2) := by
      calc b ^ 2 * (b ^ 2 + b' ^ 2 + 2 * a) = b ^ 4 + (b * b') ^ 2 + 2 * a * b ^ 2 := by ring
        _ = b ^ 4 + (a + c ^ 2) ^ 2 + 2 * a * b ^ 2 := by rw [hb'_mul]
        _ = b ^ 2 * (k * a * c ^ 2) := by linarith
    exact Nat.eq_of_mul_eq_mul_left (sq_pos_of_pos hb) hmul
  have heq' : a ^ 2 + b' ^ 4 + c ^ 4 + 2 * a * b' ^ 2 + 2 * a * c ^ 2 =
      k * a * b' ^ 2 * c ^ 2 := by
    calc a ^ 2 + b' ^ 4 + c ^ 4 + 2 * a * b' ^ 2 + 2 * a * c ^ 2
        = (b * b') ^ 2 + b' ^ 4 + 2 * a * b' ^ 2 := by rw [hb'_mul]; ring
      _ = b' ^ 2 * (b ^ 2 + b' ^ 2 + 2 * a) := by ring
      _ = k * a * b' ^ 2 * c ^ 2 := by rw [hsum_b]; ring
  have hsumz : (b : ℤ) ^ 2 + (b' : ℤ) ^ 2 + 2 * (a : ℤ) = (k : ℤ) * (a : ℤ) * (c : ℤ) ^ 2 := by
    exact_mod_cast hsum_b
  have hmulz : (b : ℤ) ^ 2 * (b' : ℤ) ^ 2 = ((a : ℤ) + (c : ℤ) ^ 2) ^ 2 := by
    exact_mod_cast (by calc b ^ 2 * b' ^ 2 = (b * b') ^ 2 := by ring
      _ = (a + c ^ 2) ^ 2 := by rw [hb'_mul] : b ^ 2 * b' ^ 2 = (a + c ^ 2) ^ 2)
  exact ⟨hb'_pos, hb'_mul, heq', by linear_combination (a : ℤ) * hsumz - hmulz,
    by linear_combination (c : ℤ) ^ 2 * hsumz - hmulz⟩

private lemma vieta_lt_of_mul_pos {A M A' P : ℤ} (hM : M ≤ A)
    (hmul : (A - M) * (M - A') = P) (hP : 0 < P) : A' < M := by
  have hMA : 0 < A - M := by
    by_contra h0; rw [show A - M = 0 by linarith, zero_mul] at hmul; linarith
  linarith [pos_of_mul_pos_right (hmul.symm ▸ hP) hMA.le]

private lemma lt_of_sq_lt_sq_nat {x y : ℕ} (h : (x : ℤ) ^ 2 < (y : ℤ) ^ 2) : x < y := by
  by_contra hle; push Not at hle
  have hsq : (y : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hle 2
  linarith

private lemma one_le_sq_int {x : ℕ} (hx : 0 < x) : (1 : ℤ) ≤ (x : ℤ) ^ 2 := by
  exact_mod_cast Nat.succ_le_of_lt (sq_pos_of_pos hx)

private lemma vieta_p_pos_seven {X Y : ℤ} (hX : 2 ≤ X) (hY1 : 1 ≤ Y) (hYX : Y ≤ X) :
    0 < 7 * X ^ 2 * Y - 4 * X ^ 2 - 2 * X * Y - Y ^ 2 := by
  rcases eq_or_lt_of_le hY1 with rfl | hY2 <;> nlinarith

private lemma vieta_q_pos_seven {A C : ℤ} (hA : 1 ≤ A) (hAC : A < C) :
    0 < 7 * A * C ^ 2 - 2 * C ^ 2 - 4 * A * C - A ^ 2 := by
  have h7 : C ^ 2 ≤ A * C ^ 2 := le_mul_of_one_le_left (sq_nonneg C) hA; nlinarith

private lemma lampe_descent_lt_seven {a b c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hab : a < b ^ 2) (hcb : c ^ 2 ≤ b ^ 2)
    (hva : ((b : ℤ) ^ 2 - (a : ℤ)) * ((a : ℤ) - ((a + c ^ 2) / b : ℤ) ^ 2) =
      7 * (a : ℤ) ^ 2 * (c : ℤ) ^ 2 - 4 * (a : ℤ) ^ 2 -
        2 * (a : ℤ) * (c : ℤ) ^ 2 - ((c : ℤ) ^ 2) ^ 2)
    (hvc : ((b : ℤ) ^ 2 - (c : ℤ) ^ 2) * ((c : ℤ) ^ 2 - ((a + c ^ 2) / b : ℤ) ^ 2) =
      7 * (a : ℤ) * ((c : ℤ) ^ 2) ^ 2 - 2 * ((c : ℤ) ^ 2) ^ 2 -
        4 * (a : ℤ) * (c : ℤ) ^ 2 - (a : ℤ) ^ 2)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = 7 * a * b ^ 2 * c ^ 2) :
    (a + c ^ 2) / b < b := by
  by_cases hac1 : a = 1 ∧ c = 1
  · rcases hac1 with ⟨rfl, rfl⟩
    have hz : 1 + (b : ℤ) ^ 4 + 1 + 2 * (b : ℤ) ^ 2 + 2 = 7 * (b : ℤ) ^ 2 := by
      exact_mod_cast (by linarith : 1 + b ^ 4 + 1 + 2 * b ^ 2 + 2 = 7 * b ^ 2)
    have hfac : ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 - 4) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfac with h1 | h4
    · have : b ^ 2 = 1 := by exact_mod_cast (by linarith : (b : ℤ) ^ 2 = 1)
      omega
    · have hb4 : b ^ 2 = 4 := by exact_mod_cast (by linarith : (b : ℤ) ^ 2 = 4)
      have hb_eq : b = 2 := by nlinarith only [hb4]
      subst hb_eq; decide
  · by_cases hca : c ^ 2 ≤ a
    · have ha2 : (2 : ℤ) ≤ (a : ℤ) := by
        rcases eq_or_lt_of_le (show 1 ≤ a from ha) with rfl | hgt
        · have hc2 : 2 ≤ c := by omega
          have hsq : 4 ≤ c ^ 2 := by nlinarith only [hc2]
          omega
        · omega
      have hpoly := vieta_p_pos_seven ha2 (one_le_sq_int hc) (by exact_mod_cast hca)
      have hlt_ab : (a : ℤ) < (b : ℤ) ^ 2 := by exact_mod_cast hab
      exact lt_of_sq_lt_sq_nat (lt_trans (vieta_lt_of_mul_pos hlt_ab.le hva hpoly) hlt_ab)
    · have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      have hac : (a : ℤ) < (c : ℤ) ^ 2 := by exact_mod_cast (by omega : a < c ^ 2)
      have hle_cb : (c : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by exact_mod_cast hcb
      exact lt_of_sq_lt_sq_nat (lt_of_lt_of_le (vieta_lt_of_mul_pos hle_cb hvc
        (vieta_q_pos_seven ha1 hac)) hle_cb)

/-- Characterization of positive integer solutions to Lampe's variant Markov equation
`x₁² + x₂⁴ + x₃⁴ + 2 x₁ x₂² + 2 x₁ x₃² = 7 x₁ x₂² x₃²` as the cluster mutation orbit of
`(1, 1, 1)` under `lampeExchangeMatrix` (`[Lam16, Theorem 2.6]`). -/
theorem lampe_solutions_from_one_one_one (x₁ x₂ x₃ : ℕ) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (hx₃ : 0 < x₃) :
    x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
        7 * x₁ * x₂ ^ 2 * x₃ ^ 2 ↔
      IsLampeClusterOrbit (1, 1, 1) (x₁, x₂, x₃) := by
  constructor
  · intro heq
    induction hsum : x₁ + x₂ + x₃ using Nat.strong_induction_on generalizing x₁ x₂ x₃ with
    | ind S ih =>
      by_cases h111 : x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1
      · rcases h111 with ⟨rfl, rfl, rfl⟩
        rw [isLampeClusterOrbit_iff]; refine ⟨[], ?_⟩; ext i; fin_cases i <;> simp
      by_cases hmax1 : x₂ ^ 2 ≤ x₁ ∧ x₃ ^ 2 ≤ x₁
      · obtain ⟨ha'_pos, hprod, heq', hvb, hvc⟩ := lampe_step_zero_data hx₁ hx₂ hx₃ heq
        let x₁' := 7 * x₂ ^ 2 * x₃ ^ 2 - (2 * x₂ ^ 2 + 2 * x₃ ^ 2 + x₁)
        have ha'_lt : x₁' < x₁ := by
          by_cases hbc1 : x₂ = 1 ∧ x₃ = 1
          · rcases hbc1 with ⟨rfl, rfl⟩
            have hx1_ne : x₁ ≠ 1 := fun h ↦ h111 ⟨h, rfl, rfl⟩
            have hz : (x₁ : ℤ) ^ 2 + 4 * (x₁ : ℤ) + 2 = 7 * (x₁ : ℤ) := by
              exact_mod_cast (by linarith : x₁ ^ 2 + 4 * x₁ + 2 = 7 * x₁)
            have hfac : ((x₁ : ℤ) - 1) * ((x₁ : ℤ) - 2) = 0 := by linear_combination hz
            have hx1_eq : x₁ = 2 := by
              rcases mul_eq_zero.mp hfac with h1 | h2
              · exfalso; exact hx1_ne (by exact_mod_cast (by linarith : (x₁ : ℤ) = 1))
              · exact_mod_cast (by linarith : (x₁ : ℤ) = 2)
            subst hx1_eq; dsimp [x₁']; decide
          · by_cases hcb : x₃ ^ 2 ≤ x₂ ^ 2
            · have hb2 : (2 : ℤ) ≤ (x₂ : ℤ) ^ 2 := by
                rcases eq_or_lt_of_le (show 1 ≤ x₂ from hx₂) with rfl | hgt
                · have h3 : 2 ≤ x₃ := by omega
                  have hsq : 4 ≤ x₃ ^ 2 := by nlinarith only [h3]
                  omega
                · exact_mod_cast (by nlinarith only [hgt] : 2 ≤ x₂ ^ 2)
              have hpoly := vieta_p_pos_seven hb2 (one_le_sq_int hx₃) (by exact_mod_cast hcb)
              have hle : (x₂ : ℤ) ^ 2 ≤ (x₁ : ℤ) := by exact_mod_cast hmax1.1
              exact_mod_cast lt_of_lt_of_le (vieta_lt_of_mul_pos hle hvb hpoly) hle
            · have hbc : x₂ ^ 2 ≤ x₃ ^ 2 := by omega
              have h3 : 2 ≤ x₃ := by
                by_contra hlt; have h1 : x₃ = 1 := by omega
                rw [h1] at hcb; simp only [one_pow] at hcb
                have : 1 ≤ x₂ ^ 2 := sq_pos_of_pos hx₂; omega
              have hc2 : (2 : ℤ) ≤ (x₃ : ℤ) ^ 2 := by
                exact_mod_cast (by nlinarith only [h3] : 2 ≤ x₃ ^ 2)
              have hpoly := vieta_p_pos_seven hc2 (one_le_sq_int hx₂) (by exact_mod_cast hbc)
              have hle : (x₃ : ℤ) ^ 2 ≤ (x₁ : ℤ) := by exact_mod_cast hmax1.2
              exact_mod_cast lt_of_lt_of_le (vieta_lt_of_mul_pos hle hvc hpoly) hle
        have horb' := ih (x₁' + x₂ + x₃) (by omega) x₁' x₂ x₃ ha'_pos hx₂ hx₃ heq' rfl
        have hstep := isLampeClusterOrbit_step_zero_gen horb'
        have hmut : ((x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4) / (x₁' : ℚ) = (x₁ : ℚ) := by
          rw [div_eq_iff (Nat.cast_ne_zero.mpr ha'_pos.ne')]; exact_mod_cast hprod.symm
        simpa [hmut] using hstep
      by_cases hmax2 : x₁ < x₂ ^ 2 ∧ x₃ ^ 2 ≤ x₂ ^ 2
      · obtain ⟨hb'_pos, hprod, heq', hva, hvc⟩ := lampe_step_one_data hx₁ hx₂ heq
        let x₂' := (x₁ + x₃ ^ 2) / x₂
        have hb'_lt : x₂' < x₂ :=
          lampe_descent_lt_seven hx₁ hx₃ hmax2.1 hmax2.2 hva hvc heq
        have horb' := ih (x₁ + x₂' + x₃) (by omega) x₁ x₂' x₃ hx₁ hb'_pos hx₃ heq' rfl
        have hstep := isLampeClusterOrbit_step_one_gen horb'
        have hmut : ((x₁ : ℚ) + (x₃ : ℚ) ^ 2) / (x₂' : ℚ) = (x₂ : ℚ) := by
          rw [div_eq_iff (Nat.cast_ne_zero.mpr hb'_pos.ne')]; exact_mod_cast hprod.symm
        simpa [hmut] using hstep
      · have hmax3 : x₁ < x₃ ^ 2 ∧ x₂ ^ 2 < x₃ ^ 2 := by omega
        have heq_s : x₁ ^ 2 + x₃ ^ 4 + x₂ ^ 4 + 2 * x₁ * x₃ ^ 2 + 2 * x₁ * x₂ ^ 2 =
            7 * x₁ * x₃ ^ 2 * x₂ ^ 2 := by linarith
        obtain ⟨hc'_pos, hprod, heq', hva, hvb⟩ := lampe_step_one_data hx₁ hx₃ heq_s
        let x₃' := (x₁ + x₂ ^ 2) / x₃
        have heq'' : x₁ ^ 2 + x₂ ^ 4 + x₃' ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃' ^ 2 =
            7 * x₁ * x₂ ^ 2 * x₃' ^ 2 := by dsimp [x₃']; linarith
        have hc'_lt : x₃' < x₃ :=
          lampe_descent_lt_seven hx₁ hx₂ hmax3.1 hmax3.2.le hva hvb heq_s
        have horb' := ih (x₁ + x₂ + x₃') (by omega) x₁ x₂ x₃' hx₁ hx₂ hc'_pos heq'' rfl
        have hstep := isLampeClusterOrbit_step_two_gen horb'
        have hmut : ((x₁ : ℚ) + (x₂ : ℚ) ^ 2) / (x₃' : ℚ) = (x₃ : ℚ) := by
          rw [div_eq_iff (Nat.cast_ne_zero.mpr hc'_pos.ne')]; exact_mod_cast hprod.symm
        simpa [hmut] using hstep
  · rw [isLampeClusterOrbit_iff]; rintro ⟨w, hw⟩
    have hinv := lampe_invariant_mutateWord
      (x₀ := fun i : Fin 3 ↦ if i = 0 then (1 : ℚ) else if i = 1 then 1 else 1)
      (fun i ↦ by fin_cases i <;> exact zero_lt_one) w
    dsimp only at hinv; rw [hw] at hinv
    have h10 : ¬ ((1 : Fin 3) = 0) := by decide
    have h20 : ¬ ((2 : Fin 3) = 0) := by decide
    have h21 : ¬ ((2 : Fin 3) = 1) := by decide
    simp only [h10, h20, h21, ↓reduceIte, one_pow, mul_one] at hinv
    have hq1 : (x₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₁.ne'
    have hq2 : (x₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₂.ne'
    have hq3 : (x₃ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx₃.ne'
    have hmul : (x₁ : ℚ) ^ 2 + (x₂ : ℚ) ^ 4 + (x₃ : ℚ) ^ 4 +
        2 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 + 2 * (x₁ : ℚ) * (x₃ : ℚ) ^ 2 =
        7 * (x₁ : ℚ) * (x₂ : ℚ) ^ 2 * (x₃ : ℚ) ^ 2 := by
      have hdiv := div_eq_iff
        (mul_ne_zero (mul_ne_zero hq1 (pow_ne_zero 2 hq2)) (pow_ne_zero 2 hq3)) |>.mp hinv
      linear_combination hdiv
    exact_mod_cast hmul

/-! ### 3. Theorem 5.7 / Theorem 1.4 (`exists_lampe_sol_iff`) and Remark 5.8 -/

private lemma lampe_ge_two_of_ne_seven {k x y z : ℕ} (hk : k ≠ 7) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z)
    (heq : x ^ 2 + y ^ 4 + z ^ 4 + 2 * x * y ^ 2 + 2 * x * z ^ 2 = k * x * y ^ 2 * z ^ 2) :
    2 ≤ y ∧ 2 ≤ z := by
  have hone : ∀ u v : ℕ, 0 < u → 0 < v →
      u ^ 2 + v ^ 4 + 1 + 2 * u * v ^ 2 + 2 * u = k * u * v ^ 2 → False := by
    intro u v hu hv huv
    by_cases hk0 : k = 0
    · subst hk0; simp at huv
    by_cases hk12 : k = 1 ∨ k = 2
    · rcases hk12 with rfl | rfl <;> nlinarith
    have hk3 : 3 ≤ k := by omega
    have hred : v ^ 4 + u ^ 2 + 2 * u + 1 = (k - 2) * u * v ^ 2 := by
      have hkz : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by omega
      have hz1 : (u : ℤ) ^ 2 + (v : ℤ) ^ 4 + 1 + 2 * (u : ℤ) * (v : ℤ) ^ 2 + 2 * (u : ℤ) =
          (k : ℤ) * (u : ℤ) * (v : ℤ) ^ 2 := by exact_mod_cast huv
      have hz2 : (v : ℤ) ^ 4 + (u : ℤ) ^ 2 + 2 * (u : ℤ) + 1 =
          ((k : ℤ) - 2) * (u : ℤ) * (v : ℤ) ^ 2 := by linear_combination hz1
      rw [← hkz] at hz2; exact_mod_cast hz2
    have h5 := (exists_reducedLampe_sol_iff (k - 2)).mp ⟨u, v, hu, hv, hred⟩; omega
  refine ⟨by by_contra hy2; rw [show y = 1 by omega] at heq; exact hone x z hx hz (by linarith),
    by by_contra hz2; rw [show z = 1 by omega] at heq; exact hone x y hx hy (by linarith)⟩

private lemma dvd_of_sq_mod_three {x : ℕ} (h : x ^ 2 % 3 = 0) : 3 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.pow_mod] at h
  have := Nat.mod_lt x (by decide : 0 < 3); interval_cases (x % 3) <;> simp_all

private lemma dvd_of_sq_mod_four {x : ℕ} (h : x ^ 2 % 4 = 0) : 2 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.pow_mod] at h
  have := Nat.mod_lt x (by decide : 0 < 4); interval_cases hm : (x % 4) <;> simp_all <;> omega

private lemma dvd_of_sq_mod_five {x : ℕ} (h : x ^ 2 % 5 = 0) : 5 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.pow_mod] at h
  have := Nat.mod_lt x (by decide : 0 < 5); interval_cases (x % 5) <;> simp_all

private lemma dvd_of_sq_mod_six {x : ℕ} (h : x ^ 2 % 6 = 0) : 6 ∣ x := by
  rw [Nat.dvd_iff_mod_eq_zero]; rw [Nat.pow_mod] at h
  have := Nat.mod_lt x (by decide : 0 < 6); interval_cases (x % 6) <;> simp_all

private lemma no_lampe_a_three {m b c : ℕ}
    (hmul : 9 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 6 * b ^ 2 + 6 * c ^ 2 =
      3 * (m * (b ^ 2 * c ^ 2))) : False := by
  have hmod3 : ((b ^ 2) ^ 2 + (c ^ 2) ^ 2) % 3 = 0 := by omega
  have hbc3 : b ^ 2 % 3 = 0 ∧ c ^ 2 % 3 = 0 := by
    rw [Nat.add_mod, Nat.pow_mod (b ^ 2) 2 3, Nat.pow_mod (c ^ 2) 2 3] at hmod3
    rcases sq_mod_three b with b0 | b1 <;> rcases sq_mod_three c with c0 | c1 <;> simp_all
  obtain ⟨b₁, rfl⟩ := dvd_of_sq_mod_three hbc3.1
  obtain ⟨c₁, rfl⟩ := dvd_of_sq_mod_three hbc3.2
  have h27 : 9 + 81 * b₁ ^ 4 + 81 * c₁ ^ 4 + 54 * b₁ ^ 2 + 54 * c₁ ^ 2 =
      243 * (m * (b₁ ^ 2 * c₁ ^ 2)) := by
    calc 9 + 81 * b₁ ^ 4 + 81 * c₁ ^ 4 + 54 * b₁ ^ 2 + 54 * c₁ ^ 2
        = 9 + ((3 * b₁) ^ 2) ^ 2 + ((3 * c₁) ^ 2) ^ 2 + 6 * (3 * b₁) ^ 2 +
            6 * (3 * c₁) ^ 2 := by ring
      _ = 3 * (m * ((3 * b₁) ^ 2 * (3 * c₁) ^ 2)) := hmul
      _ = 243 * (m * (b₁ ^ 2 * c₁ ^ 2)) := by ring
  omega

private lemma lampe_k1_bounds {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = a * b ^ 2 * c ^ 2) :
    7 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c := by
  have ⟨hb2, hc2⟩ := lampe_ge_two_of_ne_seven (by decide : 1 ≠ 7) ha hb hc (by linarith)
  have hne2 : ∀ u v : ℕ, 0 < u →
      u ^ 2 + v ^ 4 + 16 + 2 * u * v ^ 2 + 8 * u = 4 * u * v ^ 2 → False := by
    intro u v hu huv
    have hz : (u : ℤ) ^ 2 + (v : ℤ) ^ 4 + 16 + 2 * (u : ℤ) * (v : ℤ) ^ 2 + 8 * (u : ℤ) =
        4 * (u : ℤ) * (v : ℤ) ^ 2 := by exact_mod_cast huv
    nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ) ^ 2)]
  have hb3 : 3 ≤ b := by
    by_contra hb_lt
    have hbeq : b = 2 := by omega
    rw [hbeq] at heq; exact hne2 a c ha (by linarith)
  have hc3 : 3 ≤ c := by
    by_contra hc_lt
    have hceq : c = 2 := by omega
    rw [hceq] at heq; exact hne2 a b ha (by linarith)
  have ha7 : 7 ≤ a := by
    by_contra ha_lt
    interval_cases a
    · nlinarith [sq_nonneg ((b : ℤ) ^ 2 - (c : ℤ) ^ 2)]
    · nlinarith [sq_nonneg ((b : ℤ) ^ 2 - (c : ℤ) ^ 2)]
    · exact no_lampe_a_three (m := 1) (b := b) (c := c) (by linarith)
    · let q₁ := b ^ 2 / 3
      let q₂ := c ^ 2 / 3
      have hbc3 : b ^ 2 % 3 = 1 ∧ c ^ 2 % 3 = 1 := by
        have h4 : 16 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 8 * b ^ 2 + 8 * c ^ 2 =
            4 * (b ^ 2 * c ^ 2) := by linarith
        rw [(Nat.div_add_mod (b ^ 2) 3).symm, (Nat.div_add_mod (c ^ 2) 3).symm] at h4
        rcases sq_mod_three b with b0 | b1 <;> rcases sq_mod_three c with c0 | c1
        · rw [b0, c0] at h4; ring_nf at h4; omega
        · rw [b0, c1] at h4; ring_nf at h4; omega
        · rw [b1, c0] at h4; ring_nf at h4; omega
        · exact ⟨b1, c1⟩
      have hbs : b ^ 2 = 3 * q₁ + 1 := by omega
      have hct : c ^ 2 = 3 * q₂ + 1 := by omega
      have heqst : 9 * q₁ ^ 2 + 9 * q₂ ^ 2 + 18 * q₁ + 18 * q₂ + 30 = 36 * (q₁ * q₂) := by
        have h4 : 16 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 8 * b ^ 2 + 8 * c ^ 2 =
            4 * (b ^ 2 * c ^ 2) := by linarith
        rw [hbs, hct] at h4; linarith
      omega
    · have hmul5 : 25 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 10 * b ^ 2 + 10 * c ^ 2 =
          5 * (b ^ 2 * c ^ 2) := by linarith
      have hmod5 : ((b ^ 2) ^ 2 + (c ^ 2) ^ 2) % 5 = 0 := by omega
      have hbc5 : b ^ 2 % 5 = 0 ∧ c ^ 2 % 5 = 0 := by
        rw [Nat.add_mod, Nat.pow_mod (b ^ 2) 2 5, Nat.pow_mod (c ^ 2) 2 5] at hmod5
        rcases sq_mod_five b with b0 | b1 | b4 <;>
          rcases sq_mod_five c with c0 | c1 | c4 <;> simp_all
      obtain ⟨b₁, rfl⟩ := dvd_of_sq_mod_five hbc5.1
      obtain ⟨c₁, rfl⟩ := dvd_of_sq_mod_five hbc5.2
      have h125 : 25 + 625 * b₁ ^ 4 + 625 * c₁ ^ 4 + 250 * b₁ ^ 2 + 250 * c₁ ^ 2 =
          3125 * (b₁ ^ 2 * c₁ ^ 2) := by linarith
      omega
    · have hmul6 : 36 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 12 * b ^ 2 + 12 * c ^ 2 =
          6 * (b ^ 2 * c ^ 2) := by linarith
      have hmod6 : ((b ^ 2) ^ 2 + (c ^ 2) ^ 2) % 6 = 0 := by omega
      have hbc6 : (b ^ 2 % 6 = 0 ∧ c ^ 2 % 6 = 0) ∨ (b ^ 2 % 6 = 3 ∧ c ^ 2 % 6 = 3) := by
        rw [Nat.add_mod, Nat.pow_mod (b ^ 2) 2 6, Nat.pow_mod (c ^ 2) 2 6] at hmod6
        rcases sq_mod_six b with b0 | b1 | b3 | b4 <;>
          rcases sq_mod_six c with c0 | c1 | c3 | c4 <;> simp_all
      rcases hbc6 with ⟨hb6, hc6⟩ | ⟨hb6, hc6⟩
      · obtain ⟨b₁, rfl⟩ := dvd_of_sq_mod_six hb6
        obtain ⟨c₁, rfl⟩ := dvd_of_sq_mod_six hc6
        have h216 : 36 + 1296 * b₁ ^ 4 + 1296 * c₁ ^ 4 + 432 * b₁ ^ 2 + 432 * c₁ ^ 2 =
            7776 * (b₁ ^ 2 * c₁ ^ 2) := by linarith
        omega
      · let s := b ^ 2 / 6
        let t := c ^ 2 / 6
        have hst : s ^ 2 + t ^ 2 + 2 = 6 * s * t := by
          rw [show b ^ 2 = 6 * s + 3 by omega, show c ^ 2 = 6 * t + 3 by omega] at hmul6
          linarith
        rw [(Nat.div_add_mod s 2).symm, (Nat.div_add_mod t 2).symm] at hst
        have hs2 : s % 2 < 2 := Nat.mod_lt s (by decide)
        have ht2 : t % 2 < 2 := Nat.mod_lt t (by decide)
        interval_cases (s % 2) <;> interval_cases (t % 2) <;> ring_nf at hst <;> omega
  exact ⟨ha7, hb3, hc3⟩

private lemma lampe_k2_a_ge_four {a b c : ℕ} (ha : 0 < a)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = 2 * a * b ^ 2 * c ^ 2) :
    4 ≤ a := by
  by_contra ha_lt
  interval_cases a
  · nlinarith [sq_nonneg ((b : ℤ) ^ 2 - (c : ℤ) ^ 2)]
  · have hmul4 : 4 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 4 * b ^ 2 + 4 * c ^ 2 =
        4 * (b ^ 2 * c ^ 2) := by linarith
    have hmod4 : ((b ^ 2) ^ 2 + (c ^ 2) ^ 2) % 4 = 0 := by omega
    have hbc4 : b ^ 2 % 4 = 0 ∧ c ^ 2 % 4 = 0 := by
      rw [Nat.add_mod, Nat.pow_mod (b ^ 2) 2 4, Nat.pow_mod (c ^ 2) 2 4] at hmod4
      rcases sq_mod_four b with b0 | b1 <;> rcases sq_mod_four c with c0 | c1 <;> simp_all
    obtain ⟨b₁, rfl⟩ := dvd_of_sq_mod_four hbc4.1
    obtain ⟨c₁, rfl⟩ := dvd_of_sq_mod_four hbc4.2
    have h16 : 4 + 16 * b₁ ^ 4 + 16 * c₁ ^ 4 + 16 * b₁ ^ 2 + 16 * c₁ ^ 2 =
        64 * (b₁ ^ 2 * c₁ ^ 2) := by linarith
    omega
  · exact no_lampe_a_three (m := 2) (b := b) (c := c) (by linarith)

private lemma lampe_k3_a_ge_two {a b c : ℕ} (ha : 0 < a)
    (heq : a ^ 2 + b ^ 4 + c ^ 4 + 2 * a * b ^ 2 + 2 * a * c ^ 2 = 3 * a * b ^ 2 * c ^ 2) :
    2 ≤ a := by
  by_contra ha_lt; rw [show a = 1 by omega] at heq
  have h3 : 1 + (b ^ 2) ^ 2 + (c ^ 2) ^ 2 + 2 * b ^ 2 + 2 * c ^ 2 =
      3 * (b ^ 2 * c ^ 2) := by linarith
  rw [(Nat.div_add_mod (b ^ 2) 3).symm, (Nat.div_add_mod (c ^ 2) 3).symm] at h3
  rcases sq_mod_three b with b0 | b1 <;> rcases sq_mod_three c with c0 | c1
  · rw [b0, c0] at h3; ring_nf at h3; omega
  · rw [b0, c1] at h3; ring_nf at h3; omega
  · rw [b1, c0] at h3; ring_nf at h3; omega
  · rw [b1, c1] at h3; ring_nf at h3; omega

private lemma vieta_p_pos_ne_seven {k X Y : ℤ} (hk1 : 1 ≤ k)
    (hXY : (k = 1 → 9 ≤ Y) ∧ (2 ≤ k → 4 ≤ Y)) (hYX : Y ≤ X) :
    0 < k * X ^ 2 * Y - 4 * X ^ 2 - 2 * X * Y - Y ^ 2 := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have h9 : 9 ≤ Y := hXY.1 rfl
    have hmul : 9 * X ^ 2 ≤ X ^ 2 * Y := by nlinarith only [h9, sq_nonneg X]
    nlinarith only [hmul, hYX, h9]
  · have h4 : 4 ≤ Y := hXY.2 (by omega)
    have hkY : 8 ≤ k * Y := by nlinarith only [hk2, h4]
    have hmul : 8 * X ^ 2 ≤ (k * Y) * X ^ 2 := mul_le_mul_of_nonneg_right hkY (sq_nonneg X)
    nlinarith only [hmul, hYX, h4]

private lemma vieta_q_pos_ne_seven {k A C : ℤ} (hk : 1 ≤ k)
    (hC : 4 ≤ C) (hAC : A < C) (hkA : (k = 1 → 7 ≤ A) ∧ (k = 2 → 4 ≤ A) ∧ (k = 3 → 2 ≤ A) ∧
      (4 ≤ k → 1 ≤ A)) :
    0 < k * A * C ^ 2 - 2 * C ^ 2 - 4 * A * C - A ^ 2 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hA7 : 7 ≤ A := hkA.1 rfl
    have hmul : 7 * C ^ 2 ≤ A * C ^ 2 := mul_le_mul_of_nonneg_right hA7 (sq_nonneg C)
    nlinarith only [hmul, hA7, hAC]
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
  · have hA4 : 4 ≤ A := hkA.2.1 rfl
    have hmul : 4 * C ^ 2 ≤ A * C ^ 2 := mul_le_mul_of_nonneg_right hA4 (sq_nonneg C)
    nlinarith only [hmul, hA4, hAC]
  rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk4
  · have hA2 : 2 ≤ A := hkA.2.2.1 rfl
    have t1 : 0 ≤ 2 * (A - 2) * C ^ 2 := mul_nonneg (by linarith) (sq_nonneg C)
    have t2 : 0 ≤ A * C * (C - 4) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have t3 : 0 < 2 * C ^ 2 - A ^ 2 := by nlinarith only [hA2, hAC]
    linarith
  · have hk4' : 4 ≤ k := by omega
    have hA1 : 1 ≤ A := hkA.2.2.2 hk4'
    have hAC2 : 0 ≤ A * C ^ 2 := mul_nonneg (by linarith) (sq_nonneg C)
    have hkA2 : 4 * A * C ^ 2 ≤ k * A * C ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right hk4' hAC2]
    have t1 : 0 ≤ 2 * (A - 1) * C ^ 2 := mul_nonneg (by linarith) (sq_nonneg C)
    have t2 : 0 ≤ 2 * A * C * (C - 4) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have t3 : 0 < A * (4 * C - A) := by nlinarith only [hA1, hAC]
    linarith

/-- **Theorem 5.7 / Theorem 1.4**: The variant Markov Diophantine equation
`x₁² + x₂⁴ + x₃⁴ + 2 x₁ x₂² + 2 x₁ x₃² = k x₁ x₂² x₃²` admits a positive integer solution if
and only if `k = 7`. -/
theorem exists_lampe_sol_iff (k : ℕ) :
    (∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
      x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
        k * x₁ * x₂ ^ 2 * x₃ ^ 2) ↔ k = 7 := by
  constructor
  · rintro ⟨a₀, b₀, c₀, ha₀, hb₀, hc₀, heq₀⟩
    by_contra hk7
    by_cases hk0 : k = 0
    · subst hk0; simp at heq₀; omega
    have hk1 : (1 : ℤ) ≤ (k : ℤ) := by omega
    induction hsum : a₀ + b₀ + c₀ using Nat.strong_induction_on generalizing a₀ b₀ c₀ with
    | ind S ih =>
      obtain ⟨a, b, c, hcb, ha, hb, hc, heq, hS⟩ :
          ∃ x y z : ℕ, z ≤ y ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
            x ^ 2 + y ^ 4 + z ^ 4 + 2 * x * y ^ 2 + 2 * x * z ^ 2 = k * x * y ^ 2 * z ^ 2 ∧
            x + y + z = a₀ + b₀ + c₀ := by
        by_cases h : c₀ ≤ b₀
        · exact ⟨a₀, b₀, c₀, h, ha₀, hb₀, hc₀, heq₀, rfl⟩
        · exact ⟨a₀, c₀, b₀, by omega, ha₀, hc₀, hb₀, by linarith, by omega⟩
      have ⟨_, hc2⟩ := lampe_ge_two_of_ne_seven hk7 ha hb hc heq
      have hBC_cond : ((k : ℤ) = 1 → (9 : ℤ) ≤ (c : ℤ) ^ 2) ∧
          (2 ≤ (k : ℤ) → (4 : ℤ) ≤ (c : ℤ) ^ 2) := by
        constructor
        · intro hk_eq; have hk_nat : k = 1 := by exact_mod_cast hk_eq
          subst hk_nat
          have h3z : (3 : ℤ) ≤ (c : ℤ) := by
            exact_mod_cast (lampe_k1_bounds ha hb hc (by linarith)).2.2
          nlinarith only [h3z]
        · intro _; have h2z : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc2
          nlinarith only [h2z]
      have hA_cond : ((k : ℤ) = 1 → 7 ≤ (a : ℤ)) ∧ ((k : ℤ) = 2 → 4 ≤ (a : ℤ)) ∧
          ((k : ℤ) = 3 → 2 ≤ (a : ℤ)) ∧ (4 ≤ (k : ℤ) → 1 ≤ (a : ℤ)) := by
        refine ⟨?_, ?_, ?_, fun _ ↦ by exact_mod_cast ha⟩
        · intro hk_eq; have hk_nat : k = 1 := by exact_mod_cast hk_eq
          subst hk_nat; exact_mod_cast (lampe_k1_bounds ha hb hc (by linarith)).1
        · intro hk_eq; have hk_nat : k = 2 := by exact_mod_cast hk_eq
          subst hk_nat; exact_mod_cast lampe_k2_a_ge_four ha heq
        · intro hk_eq; have hk_nat : k = 3 := by exact_mod_cast hk_eq
          subst hk_nat; exact_mod_cast lampe_k3_a_ge_two ha heq
      by_cases hba : b ^ 2 ≤ a
      · obtain ⟨ha'_pos, _, heq', hvieta, _⟩ := lampe_step_zero_data ha hb hc heq
        let a' := k * b ^ 2 * c ^ 2 - (2 * b ^ 2 + 2 * c ^ 2 + a)
        have hpoly := vieta_p_pos_ne_seven hk1 hBC_cond
          (show (c : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 by exact_mod_cast Nat.pow_le_pow_left hcb 2)
        have hle : (b : ℤ) ^ 2 ≤ (a : ℤ) := by exact_mod_cast hba
        have ha'_lt : a' < a := by
          exact_mod_cast lt_of_lt_of_le (vieta_lt_of_mul_pos hle hvieta hpoly) hle
        exact ih (a' + b + c) (by omega) a' b c ha'_pos hb hc heq' rfl
      · have hab : a < b ^ 2 := by omega
        obtain ⟨hb'_pos, _, heq', hva, hvc⟩ := lampe_step_one_data ha hb heq
        let b' := (a + c ^ 2) / b
        have hb'_lt : b' < b := by
          by_cases hca : c ^ 2 ≤ a
          · have hpoly := vieta_p_pos_ne_seven hk1 hBC_cond
              (show (c : ℤ) ^ 2 ≤ (a : ℤ) by exact_mod_cast hca)
            have hlt_ab : (a : ℤ) < (b : ℤ) ^ 2 := by exact_mod_cast hab
            exact lt_of_sq_lt_sq_nat (lt_trans (vieta_lt_of_mul_pos hlt_ab.le hva hpoly) hlt_ab)
          · have h4c : (4 : ℤ) ≤ (c : ℤ) ^ 2 := by
              have h2z : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc2
              nlinarith only [h2z]
            have hpoly := vieta_q_pos_ne_seven hk1 h4c
              (by exact_mod_cast (by omega : a < c ^ 2)) hA_cond
            have hle_cb : (c : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := by
              exact_mod_cast Nat.pow_le_pow_left hcb 2
            exact lt_of_sq_lt_sq_nat (lt_of_lt_of_le (vieta_lt_of_mul_pos hle_cb hvc hpoly) hle_cb)
        exact ih (a + b' + c) (by omega) a b' c ha hb'_pos hc heq' rfl
  · rintro rfl
    exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num⟩

/-- **Remark 5.8**: Combined summary of positive integer points of the Markov and Lampe
mutation invariants (`Theorem 5.2` and `Theorem 5.7`), generalizing `[Aig13]` and
`[Lam16, Theorem 2.3 & Theorem 2.6]`: the Markov equation has positive integer solutions iff
`k = 1` or `k = 3` (all `k = 3` solutions forming the Markov cluster orbit of `(1, 1, 1)`), and
Lampe's variant Markov equation has positive integer solutions iff `k = 7` (all forming the
Lampe cluster orbit of `(1, 1, 1)`). -/
theorem markov_and_lampe_integer_points (k : ℕ) :
    ((∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
        x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = k * x₁ * x₂ * x₃) ↔ k = 1 ∨ k = 3) ∧
      ((∃ x₁ x₂ x₃ : ℕ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < x₃ ∧
        x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
          k * x₁ * x₂ ^ 2 * x₃ ^ 2) ↔ k = 7) ∧
      (∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
        (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = 3 * x₁ * x₂ * x₃ ↔
          IsMarkovClusterOrbit (1, 1, 1) (x₁, x₂, x₃))) ∧
      (∀ x₁ x₂ x₃ : ℕ, 0 < x₁ → 0 < x₂ → 0 < x₃ →
        (x₁ ^ 2 + x₂ ^ 4 + x₃ ^ 4 + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ ^ 2 =
            7 * x₁ * x₂ ^ 2 * x₃ ^ 2 ↔
          IsLampeClusterOrbit (1, 1, 1) (x₁, x₂, x₃))) :=
  ⟨exists_markov_sol_iff k, exists_lampe_sol_iff k,
    markov_solutions_from_one_one_one, lampe_solutions_from_one_one_one⟩

end Section5_2b

end Papers.arxiv_2501_09435
