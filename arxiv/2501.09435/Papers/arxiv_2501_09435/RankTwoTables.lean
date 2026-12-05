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

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2501_09435.SeedEval

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rank-Two Cluster Tables, Finite-Type Invariant Formula, and Affine/Rank-Three Invariants

Formalizes the finite-type rank-2 cluster tables (Section 2.1, Example 2.3 and Table 2),
the symmetric-polynomial classification of finite-type rank-2 mutation invariants (Section 4,
Theorem 4.1 / `[CL24, Theorem 3.1]`), and the affine rank-2 and sign-equivalent rank-3 Laurent
mutation invariants from Sections 2.3 and 5 of Chen--Li, *A cluster theory approach from mutation
invariants to Diophantine equations* (`arXiv:2501.09435`).

## Main declarations

- `Papers.«arxiv-2501.09435».a1a1Clusters`, `Papers.«arxiv-2501.09435».a2Clusters`,
  `Papers.«arxiv-2501.09435».b2Clusters`, `Papers.«arxiv-2501.09435».g2Clusters`
- `Papers.«arxiv-2501.09435».a1a1Clusters_injective`,
  `Papers.«arxiv-2501.09435».a2Clusters_injective`,
  `Papers.«arxiv-2501.09435».b2Clusters_injective`,
  `Papers.«arxiv-2501.09435».g2Clusters_injective`
- `Papers.«arxiv-2501.09435».a1a1Clusters_properties`,
  `Papers.«arxiv-2501.09435».a2Clusters_properties`,
  `Papers.«arxiv-2501.09435».b2Clusters_properties`,
  `Papers.«arxiv-2501.09435».g2Clusters_properties`
- `Papers.«arxiv-2501.09435».isFiniteType_a1a1`, `Papers.«arxiv-2501.09435».isFiniteType_a2`,
  `Papers.«arxiv-2501.09435».isFiniteType_b2`, `Papers.«arxiv-2501.09435».isFiniteType_g2`
- `Papers.«arxiv-2501.09435».altWord`, `Papers.«arxiv-2501.09435».isMutationInvariant_a1a1_iff`,
  `Papers.«arxiv-2501.09435».isMutationInvariant_a2_iff`,
  `Papers.«arxiv-2501.09435».isMutationInvariant_b2_iff`,
  `Papers.«arxiv-2501.09435».isMutationInvariant_g2_iff`
- `Papers.«arxiv-2501.09435».affine22RatInvariant`,
  `Papers.«arxiv-2501.09435».affine14RatInvariant`,
  `Papers.«arxiv-2501.09435».markovRatInvariant`, `Papers.«arxiv-2501.09435».lampeRatInvariant`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_09435

/-! ### 1. Finite-Type Rank-Two Cluster Tables -/

section ClusterTables

/-- Type `A₁ × A₁` cluster table (4 clusters) in `RatFun 2 × RatFun 2`. -/
noncomputable def a1a1Clusters : Fin 4 → RatFun 2 × RatFun 2
  | 0 => (ratVar 0, ratVar 1)
  | 1 => (2 / ratVar 0, ratVar 1)
  | 2 => (2 / ratVar 0, 2 / ratVar 1)
  | 3 => (ratVar 0, 2 / ratVar 1)

/-- Type `A₂` cluster table (10 clusters) in `RatFun 2 × RatFun 2`. -/
noncomputable def a2Clusters : Fin 10 → RatFun 2 × RatFun 2
  | 0 => (ratVar 0, ratVar 1)
  | 1 => ((ratVar 1 + 1) / ratVar 0, ratVar 1)
  | 2 => ((ratVar 1 + 1) / ratVar 0, (ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1))
  | 3 => ((ratVar 0 + 1) / ratVar 1, (ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1))
  | 4 => ((ratVar 0 + 1) / ratVar 1, ratVar 0)
  | 5 => (ratVar 1, ratVar 0)
  | 6 => (ratVar 1, (ratVar 1 + 1) / ratVar 0)
  | 7 => ((ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1), (ratVar 1 + 1) / ratVar 0)
  | 8 => ((ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1), (ratVar 0 + 1) / ratVar 1)
  | 9 => (ratVar 0, (ratVar 0 + 1) / ratVar 1)

/-- Type `B₂` cluster table (6 clusters) in `RatFun 2 × RatFun 2`. -/
noncomputable def b2Clusters : Fin 6 → RatFun 2 × RatFun 2
  | 0 => (ratVar 0, ratVar 1)
  | 1 => ((ratVar 1 ^ 2 + 1) / ratVar 0, ratVar 1)
  | 2 => ((ratVar 1 ^ 2 + 1) / ratVar 0, (ratVar 1 ^ 2 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
  | 3 => ((ratVar 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2),
      (ratVar 1 ^ 2 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
  | 4 => ((ratVar 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2),
      (ratVar 0 + 1) / ratVar 1)
  | 5 => (ratVar 0, (ratVar 0 + 1) / ratVar 1)

/-- Type `G₂` cluster table (8 clusters) in `RatFun 2 × RatFun 2`. -/
noncomputable def g2Clusters : Fin 8 → RatFun 2 × RatFun 2
  | 0 => (ratVar 0, ratVar 1)
  | 1 => ((ratVar 1 ^ 3 + 1) / ratVar 0, ratVar 1)
  | 2 => ((ratVar 1 ^ 3 + 1) / ratVar 0, (ratVar 1 ^ 3 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
  | 3 => ((ratVar 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 + ratVar 0 ^ 3 +
        3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) / (ratVar 0 ^ 2 * ratVar 1 ^ 3),
      (ratVar 1 ^ 3 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
  | 4 => ((ratVar 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 + ratVar 0 ^ 3 +
        3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) / (ratVar 0 ^ 2 * ratVar 1 ^ 3),
      (ratVar 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2))
  | 5 => ((ratVar 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) /
        (ratVar 0 * ratVar 1 ^ 3),
      (ratVar 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2))
  | 6 => ((ratVar 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) /
        (ratVar 0 * ratVar 1 ^ 3), (ratVar 0 + 1) / ratVar 1)
  | 7 => (ratVar 0, (ratVar 0 + 1) / ratVar 1)

theorem a1a1Clusters_apply (i : Fin 4) : a1a1Clusters i = match i with
    | 0 => (ratVar 0, ratVar 1)
    | 1 => (2 / ratVar 0, ratVar 1)
    | 2 => (2 / ratVar 0, 2 / ratVar 1)
    | 3 => (ratVar 0, 2 / ratVar 1) := by fin_cases i <;> rfl

theorem a2Clusters_apply (i : Fin 10) : a2Clusters i = match i with
    | 0 => (ratVar 0, ratVar 1)
    | 1 => ((ratVar 1 + 1) / ratVar 0, ratVar 1)
    | 2 => ((ratVar 1 + 1) / ratVar 0, (ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1))
    | 3 => ((ratVar 0 + 1) / ratVar 1, (ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1))
    | 4 => ((ratVar 0 + 1) / ratVar 1, ratVar 0)
    | 5 => (ratVar 1, ratVar 0)
    | 6 => (ratVar 1, (ratVar 1 + 1) / ratVar 0)
    | 7 => ((ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1), (ratVar 1 + 1) / ratVar 0)
    | 8 => ((ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1), (ratVar 0 + 1) / ratVar 1)
    | 9 => (ratVar 0, (ratVar 0 + 1) / ratVar 1) := by fin_cases i <;> rfl

theorem b2Clusters_apply (i : Fin 6) : b2Clusters i = match i with
    | 0 => (ratVar 0, ratVar 1)
    | 1 => ((ratVar 1 ^ 2 + 1) / ratVar 0, ratVar 1)
    | 2 => ((ratVar 1 ^ 2 + 1) / ratVar 0, (ratVar 1 ^ 2 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
    | 3 => ((ratVar 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2),
        (ratVar 1 ^ 2 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
    | 4 => ((ratVar 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2),
        (ratVar 0 + 1) / ratVar 1)
    | 5 => (ratVar 0, (ratVar 0 + 1) / ratVar 1) := by fin_cases i <;> rfl

theorem g2Clusters_apply (i : Fin 8) : g2Clusters i = match i with
    | 0 => (ratVar 0, ratVar 1)
    | 1 => ((ratVar 1 ^ 3 + 1) / ratVar 0, ratVar 1)
    | 2 => ((ratVar 1 ^ 3 + 1) / ratVar 0, (ratVar 1 ^ 3 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
    | 3 => ((ratVar 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 + ratVar 0 ^ 3 +
          3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) / (ratVar 0 ^ 2 * ratVar 1 ^ 3),
        (ratVar 1 ^ 3 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
    | 4 => ((ratVar 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 + ratVar 0 ^ 3 +
          3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) / (ratVar 0 ^ 2 * ratVar 1 ^ 3),
        (ratVar 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2))
    | 5 => ((ratVar 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) /
          (ratVar 0 * ratVar 1 ^ 3),
        (ratVar 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2))
    | 6 => ((ratVar 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) /
          (ratVar 0 * ratVar 1 ^ 3), (ratVar 0 + 1) / ratVar 1)
    | 7 => (ratVar 0, (ratVar 0 + 1) / ratVar 1) := by fin_cases i <;> rfl

/-- Alternating rank-2 mutation word `0, 1, 0, 1, …` of length `i`. -/
def altWord : ℕ → List (Fin 2)
  | 0 => []
  | i + 1 => altWord i ++ [if Even i then 0 else 1]

private def revAltWord : ℕ → List (Fin 2)
  | 0 => []
  | i + 1 => revAltWord i ++ [if Even i then 1 else 0]

private lemma altWord_length (i : ℕ) : (altWord i).length = i := by
  induction i with | zero => rfl | succ i ih => simp [altWord, ih]

private lemma cons_one_altWord (i : ℕ) : (1 : Fin 2) :: altWord i = revAltWord (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [altWord, revAltWord, ← List.cons_append, ih]
    by_cases he : Even i <;> simp [he, Nat.even_add_one]

private lemma cons_zero_altWord_succ (i : ℕ) :
    (0 : Fin 2) :: altWord (i + 1) = [0, 0] ++ revAltWord i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (0 : Fin 2) :: (altWord (i + 1) ++ [if Even (i + 1) then 0 else 1]) = _
    rw [← List.cons_append, ih, List.append_assoc]
    simp only [revAltWord]
    by_cases he : Even i <;> simp [he, Nat.even_add_one]

private lemma ratFun_poly_ne_zero {d : ℕ} (P : MvPolynomial (Fin d) ℚ)
    (hev : MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℚ)) P ≠ 0) :
    algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) P ≠ 0 := fun h0 ↦ by
  have hP0 : P = 0 := (IsFractionRing.to_map_eq_zero_iff).mp h0
  rw [hP0, map_zero] at hev; exact hev rfl

private lemma ratFun_ne_zero_of_eq {d : ℕ} (x : RatFun d) (P : MvPolynomial (Fin d) ℚ)
    (hx : algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) P = x)
    (hev : MvPolynomial.eval (fun _ : Fin d ↦ (1 : ℚ)) P ≠ 0) : x ≠ 0 :=
  hx ▸ ratFun_poly_ne_zero P hev

/-- Iterated mutation of `rankTwoMatrix m n` (`m, n ≥ 0`) alternates between `± rankTwoMatrix m n`
according to word-length parity. -/
theorem mutateWord_rankTwo_B (m n : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) (w : List (Fin 2)) :
    matrixMutateWord (rankTwoMatrix m n) w =
      if Even w.length then rankTwoMatrix m n else -rankTwoMatrix m n := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton u k ih =>
    rw [matrixMutateWord_concat, ih, List.length_append, List.length_singleton]
    by_cases he : Even u.length <;>
      simp [he, Nat.even_add_one, matrixMutate_rankTwoMatrix hm hn]

private lemma clusterExchangeBinomial_rankTwo {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (x : Fin 2 → RatFun 2) :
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

private lemma even_sub_iff {c j : ℕ} (hc : Even c) (hj : j ≤ c) : Even (c - j) ↔ Even j := by
  obtain ⟨r, rfl⟩ := hc
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · constructor <;> intro _
    · exact ⟨k, rfl⟩
    · exact ⟨r - k, by omega⟩
  · have h1 : ¬ Even (2 * k + 1) := by simp
    have h2 : ¬ Even (r + r - (2 * k + 1)) := by
      have : r + r - (2 * k + 1) = 2 * (r - k - 1) + 1 := by omega
      rw [this]; simp
    simp [h1, h2]

private lemma nat_pred_even {c : ℕ} (hc_even : Even c) (hc_pos : 0 < c) (i : Fin c) :
    let j := if i.val = 0 then c - 1 else i.val - 1
    j < c ∧ (j + 1) % c = i.val ∧ (Even j ↔ ¬ Even i.val) := by
  refine ⟨by split_ifs <;> omega, ?_, ?_⟩
  · split_ifs with h
    · rw [h, Nat.sub_add_cancel hc_pos, Nat.mod_self]
    · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h), Nat.mod_eq_of_lt i.isLt]
  · split_ifs with h
    · rw [h, even_sub_iff hc_even (by omega)]; simp [show ¬ Even 1 by decide]
    · have hieq : i.val = (i.val - 1) + 1 := by omega
      conv_rhs => rw [hieq]
      simp [Nat.even_add_one]

private theorem rankTwo_cycle_properties {c : ℕ} [NeZero c] (hc_even : Even c)
    {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (table : Fin c → RatFun 2 × RatFun 2)
    (ht0 : table 0 = (ratVar 0, ratVar 1))
    (hstep0 : ∀ (i : ℕ) (hi : i < c), Even i →
      ((table ⟨i, hi⟩).2 ^ n.toNat + 1) / (table ⟨i, hi⟩).1 =
        (table ⟨(i + 1) % c, Nat.mod_lt _ (NeZero.pos c)⟩).1 ∧
      (table ⟨i, hi⟩).2 = (table ⟨(i + 1) % c, Nat.mod_lt _ (NeZero.pos c)⟩).2)
    (hstep1 : ∀ (i : ℕ) (hi : i < c), Odd i →
      (table ⟨i, hi⟩).1 = (table ⟨(i + 1) % c, Nat.mod_lt _ (NeZero.pos c)⟩).1 ∧
      ((table ⟨i, hi⟩).1 ^ m.toNat + 1) / (table ⟨i, hi⟩).2 =
        (table ⟨(i + 1) % c, Nat.mod_lt _ (NeZero.pos c)⟩).2) :
    (∀ i : Fin c,
      (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 1) = table i) ∧
    (Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix m n)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord w).x 1)) = Set.range table) ∧
    (∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (table i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (table i).2) = table (1 - i)) ∧
    (∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (table i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (table i).2) = table (-1 - i)) := by
  have hc_pos : 0 < c := NeZero.pos c
  have hc2 : 2 ≤ c := by obtain ⟨r, rfl⟩ := hc_even; omega
  let B := rankTwoMatrix m n; let s₀ := initialSeed B
  have hall := rankTwoMatrix_allDiagZero hm hn
  have hbin_neg : ∀ (x : Fin 2 → RatFun 2) (B' : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2),
      B' = B ∨ B' = -B →
      TauCeti.clusterExchangeBinomial x B' d = TauCeti.clusterExchangeBinomial x B d := by
    rintro x B' d (rfl | rfl) <;> [rfl; exact TauCeti.clusterExchangeBinomial_neg x B d]
  have step_eval : ∀ (s : TauCeti.ClusterSeed (Fin 2) (RatFun 2)) (i : ℕ) (hi : i < c),
      s.B = B ∨ s.B = -B → (s.x 0, s.x 1) = table ⟨i, hi⟩ →
      ((s.mutate (if Even i then 0 else 1)).x 0,
       (s.mutate (if Even i then 0 else 1)).x 1) = table ⟨(i + 1) % c, Nat.mod_lt _ hc_pos⟩ := by
    intro s i hi hB hx
    have hx0 : s.x 0 = (table ⟨i, hi⟩).1 := congrArg Prod.fst hx
    have hx1 : s.x 1 = (table ⟨i, hi⟩).2 := congrArg Prod.snd hx
    obtain ⟨hbin0, hbin1⟩ := clusterExchangeBinomial_rankTwo hm hn s.x
    by_cases he : Even i
    · obtain ⟨h0, h1⟩ := hstep0 i hi he; simp only [he, ↓reduceIte]; apply Prod.ext
      · rw [TauCeti.ClusterSeed.mutate_x_same, hbin_neg _ _ 0 hB, hbin0, hx0, hx1, inv_mul_eq_div]
        exact h0
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (1 : Fin 2) ≠ 0), hx1]; exact h1
    · obtain ⟨h0, h1⟩ := hstep1 i hi (Nat.not_even_iff_odd.mp he); simp only [he, ↓reduceIte]
      apply Prod.ext
      · rw [TauCeti.ClusterSeed.mutate_x_of_ne _ (by decide : (0 : Fin 2) ≠ 1), hx0]; exact h0
      · rw [TauCeti.ClusterSeed.mutate_x_same, hbin_neg _ _ 1 hB, hbin1, hx0, hx1, inv_mul_eq_div]
        exact h1
  have hmain : ∀ (i : ℕ) (hi : i < c),
      ((s₀.mutateWord (altWord i)).x 0, (s₀.mutateWord (altWord i)).x 1) = table ⟨i, hi⟩ := by
    intro i; induction i with
    | zero => intro hi; simpa [altWord, s₀] using ht0.symm
    | succ i ih =>
      intro hi; have hi_lt : i < c := Nat.lt_of_succ_lt hi
      have hB : (s₀.mutateWord (altWord i)).B = B ∨ (s₀.mutateWord (altWord i)).B = -B := by
        rw [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp [B]
      have hst := step_eval (s₀.mutateWord (altWord i)) i hi_lt hB (ih hi_lt)
      simp only [Nat.mod_eq_of_lt hi] at hst
      change ((s₀.mutateWord (altWord i ++ [if Even i then 0 else 1])).x 0,
        (s₀.mutateWord (altWord i ++ [if Even i then 0 else 1])).x 1) = table ⟨i + 1, hi⟩
      rwa [TauCeti.ClusterSeed.mutateWord_concat]
  have hfin_cycle : s₀.mutateWord (altWord c) = s₀ := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, (Nat.sub_add_cancel hc_pos).symm⟩
    have hc'_lt : c' < c' + 1 := Nat.lt_succ_self c'
    have hB : (s₀.mutateWord (altWord c')).B = B ∨ (s₀.mutateWord (altWord c')).B = -B := by
      rw [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp [B]
    have hst := step_eval (s₀.mutateWord (altWord c')) c' hc'_lt hB (hmain c' hc'_lt)
    have hmod0 : (⟨(c' + 1) % (c' + 1), Nat.mod_lt _ hc_pos⟩ : Fin (c' + 1)) = 0 := by
      ext; exact Nat.mod_self _
    rw [hmod0, ht0] at hst; ext j l
    · rw [altWord, TauCeti.ClusterSeed.mutateWord_concat]
      fin_cases j <;> [exact congrArg Prod.fst hst; exact congrArg Prod.snd hst]
    · rw [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn, altWord_length]
      simp [hc_even, B, s₀]
  have hrange : Set.range (fun w : List (Fin 2) ↦
      ((s₀.mutateWord w).x 0, (s₀.mutateWord w).x 1)) = Set.range table := by
    ext p; constructor
    · rintro ⟨w, rfl⟩
      have hreach : ∀ w : List (Fin 2), ∃ i : Fin c,
          ((s₀.mutateWord w).x 0, (s₀.mutateWord w).x 1) = table i := by
        intro w; induction w using List.reverseRecOn with
        | nil => exact ⟨0, ht0.symm⟩
        | append_singleton u k ih =>
          obtain ⟨i, hi⟩ := ih; rw [TauCeti.ClusterSeed.mutateWord_concat]
          have hB : (s₀.mutateWord u).B = B ∨ (s₀.mutateWord u).B = -B := by
            rw [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp [B]
          by_cases hk_match : k = if Even i.val then 0 else 1
          · rw [hk_match]; exact ⟨⟨(i.val + 1) % c, Nat.mod_lt _ hc_pos⟩,
              step_eval (s₀.mutateWord u) i.val i.isLt hB hi⟩
          · obtain ⟨hj_lt, hj_mod, hj_par⟩ := nat_pred_even hc_even hc_pos i
            let jval := if i.val = 0 then c - 1 else i.val - 1
            have hj_k : (if Even jval then (0 : Fin 2) else 1) = k := by
              fin_cases k <;> by_cases he_i : Even i.val <;> simp_all [jval]
            have hBj : (s₀.mutateWord (altWord jval)).B = B ∨
                (s₀.mutateWord (altWord jval)).B = -B := by
              rw [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp [B]
            have hstep_j :=
              step_eval (s₀.mutateWord (altWord jval)) jval hj_lt hBj (hmain jval hj_lt)
            have hji : (⟨(jval + 1) % c, Nat.mod_lt _ hc_pos⟩ : Fin c) = i := Fin.ext hj_mod
            rw [hj_k, hji] at hstep_j
            have hx_eq : (s₀.mutateWord u).x = ((s₀.mutateWord (altWord jval)).mutate k).x := by
              ext idx; fin_cases idx <;>
                [exact (congrArg Prod.fst hi).trans (congrArg Prod.fst hstep_j).symm;
                 exact (congrArg Prod.snd hi).trans (congrArg Prod.snd hstep_j).symm]
            have hmut_inv : (((s₀.mutateWord (altWord jval)).mutate k).mutate k).x =
                (s₀.mutateWord (altWord jval)).x := by
              rw [TauCeti.ClusterSeed.mutate_mutate
                (mutateWord_B_diag_eq_zero hall (altWord jval) k)
                (mutateWord_x_ne_zero hall (altWord jval) k)
                (clusterExchangeBinomial_mutateWord_ne_zero hall (altWord jval) k)]
            have hmut_x : ((s₀.mutateWord u).mutate k).x =
                (((s₀.mutateWord (altWord jval)).mutate k).mutate k).x := by
              ext idx; by_cases hidx : idx = k
              · rw [hidx, TauCeti.ClusterSeed.mutate_x_same, TauCeti.ClusterSeed.mutate_x_same,
                  hx_eq]
                have hBmk : ((s₀.mutateWord (altWord jval)).mutate k).B = B ∨
                    ((s₀.mutateWord (altWord jval)).mutate k).B = -B := by
                  rcases hBj with h1 | h1 <;> rw [TauCeti.ClusterSeed.mutate_B, h1]
                  · exact Or.inr (matrixMutate_rankTwoMatrix hm hn k)
                  · rw [← matrixMutate_def, matrixMutate_neg, matrixMutate_rankTwoMatrix hm hn k,
                      neg_neg]
                    exact Or.inl rfl
                rw [hbin_neg _ _ k hB, hbin_neg _ _ k hBmk]
              · simp [TauCeti.ClusterSeed.mutate_x_of_ne _ hidx, hx_eq]
            exact ⟨⟨jval, hj_lt⟩, by rw [hmut_x, hmut_inv]; exact hmain jval hj_lt⟩
      obtain ⟨i, hi⟩ := hreach w; exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨altWord i.val, hmain i.val i.isLt⟩
  have hrev : ∀ j : ℕ, j ≤ c → s₀.mutateWord (revAltWord j) = s₀.mutateWord (altWord (c - j)) := by
    intro j hj; induction j with
    | zero => simpa [revAltWord, Nat.sub_zero] using hfin_cycle.symm
    | succ j ih =>
      have hc_eq : c - j = (c - (j + 1)) + 1 := by omega
      have hpar : Even j ↔ ¬ Even (c - (j + 1)) := by
        simp [even_sub_iff hc_even (by omega : j + 1 ≤ c), Nat.even_add_one]
      have hk_eq : (if Even j then (1 : Fin 2) else 0) =
          (if Even (c - (j + 1)) then 0 else 1) := by
        by_cases he : Even j
        · simp [he, hpar.mp he]
        · have he' : Even (c - (j + 1)) := by_contra fun hn' ↦ he (hpar.mpr hn')
          simp [he, he']
      rw [revAltWord, TauCeti.ClusterSeed.mutateWord_concat, ih (Nat.le_of_succ_le hj)]
      have hstep : s₀.mutateWord (altWord (c - j)) =
          (s₀.mutateWord (altWord (c - (j + 1)))).mutate
            (if Even (c - (j + 1)) then 0 else 1) := by
        rw [hc_eq, altWord, TauCeti.ClusterSeed.mutateWord_concat]
      rw [hstep, hk_eq, TauCeti.ClusterSeed.mutate_mutate
        (mutateWord_B_diag_eq_zero hall _ _) (mutateWord_x_ne_zero hall _ _)
        (clusterExchangeBinomial_mutateWord_ne_zero hall _ _)]
  have hseed_step : ∀ (k : Fin 2) (w : List (Fin 2)) (idx : Fin 2),
      seedEval hall [k] ((s₀.mutateWord w).x idx) = (s₀.mutateWord (k :: w)).x idx := by
    intro k w idx
    let φ : RatFun 2 →+* RatFun 2 := (seedEval hall [k]).toAlgHom.toRingHom
    have hmap := ringHom_map_mutateWord φ s₀ w idx
    have hseed : (⟨φ ∘ s₀.x, s₀.B⟩ :
        TauCeti.ClusterSeed (Fin 2) (RatFun 2)) = ⟨(s₀.mutate k).x, B⟩ := by
      rw [TauCeti.ClusterSeed.ext_iff]
      exact ⟨funext fun j ↦ seedEval_ratVar hall [k] j, rfl⟩
    rw [hseed] at hmap
    have hneg_seed : s₀.mutate k = ⟨(s₀.mutate k).x, -B⟩ := by
      rw [TauCeti.ClusterSeed.ext_iff]
      exact ⟨rfl, matrixMutate_rankTwoMatrix hm hn k⟩
    have hmut_neg := congrArg (fun s : TauCeti.ClusterSeed (Fin 2) (RatFun 2) ↦ s.x idx)
      (mutateWord_neg_B (s₀.mutate k).x B w)
    change φ ((s₀.mutateWord w).x idx) = _
    rw [TauCeti.ClusterSeed.mutateWord_cons, hmap, ← hmut_neg, ← hneg_seed]
  have h1val : (1 : Fin c).val = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < c)]
  have hperm0 : ∀ i : Fin c,
      (seedEval hall [0] (table i).1, seedEval hall [0] (table i).2) = table (1 - i) := by
    intro i
    rw [← hmain i.val i.isLt, hseed_step 0 (altWord i.val) 0, hseed_step 0 (altWord i.val) 1]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi_eq : i = 0 := Fin.ext hi0; rw [hi_eq, sub_zero, Fin.val_zero]
      change ((s₀.mutateWord (altWord 1)).x 0, (s₀.mutateWord (altWord 1)).x 1) = _
      have h1' : (⟨1, by omega⟩ : Fin c) = 1 := Fin.ext h1val.symm
      rw [← h1']; exact hmain 1 (by omega)
    · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, (Nat.sub_add_cancel hipos).symm⟩
      rw [hi', cons_zero_altWord_succ]
      change ((s₀.mutateWord ([] ++ (0 : Fin 2) :: 0 :: revAltWord i')).x 0,
        (s₀.mutateWord ([] ++ (0 : Fin 2) :: 0 :: revAltWord i')).x 1) = _
      rw [mutateWord_initialSeed_cons_cons hall [] 0 (revAltWord i'), List.nil_append]
      rcases Nat.eq_zero_or_pos i' with rfl | hi'pos
      · have hi1 : i = 1 := Fin.ext (by rw [hi', h1val])
        rw [hi1, sub_self, revAltWord]; simpa [s₀] using ht0.symm
      · rw [hrev i' (by omega)]
        have h1i : 1 - i = ⟨c - i', by omega⟩ := by
          apply add_right_cancel (b := i)
          rw [sub_add_cancel]; ext; rw [Fin.val_add, h1val, hi']
          have : c - i' + (i' + 1) = c + 1 := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h1i]; exact hmain (c - i') (by omega)
  have hperm1 : ∀ i : Fin c,
      (seedEval hall [1] (table i).1, seedEval hall [1] (table i).2) = table (-1 - i) := by
    intro i
    rw [← hmain i.val i.isLt, hseed_step 1 (altWord i.val) 0, hseed_step 1 (altWord i.val) 1,
      cons_one_altWord, hrev (i.val + 1) i.isLt]
    have hm1i : -1 - i = ⟨c - (i.val + 1), by omega⟩ := by
      apply add_right_cancel (b := i + 1)
      have hl : (-1 - i : Fin c) + (i + 1) = 0 := by abel
      rw [hl]; ext; rw [Fin.val_add, Fin.val_add, h1val, Nat.add_mod_mod, Fin.val_zero]
      have : c - (i.val + 1) + (i.val + 1) = c := by omega
      rw [this, Nat.mod_self]
    rw [hm1i]; exact hmain (c - (i.val + 1)) (by omega)
  exact ⟨fun i ↦ hmain i.val i.isLt, hrange, hperm0, hperm1⟩

private lemma cluster_step_cancel {p q : RatFun 2} (hp : p ≠ 0) :
    p / (p / q) = q := by
  rw [div_div_eq_mul_div, mul_comm p q, mul_div_cancel_right₀ _ hp]

private lemma cluster_step_div1 {a b p r s : RatFun 2} {k : ℕ}
    (hb : b ≠ 0) (hp : p ≠ 0) (hs : s ≠ 0)
    (hid : (a ^ k + b ^ k) * s = r * p * b ^ k) :
    ((a / b) ^ k + 1) / p = r / s := by
  have hbk : b ^ k ≠ 0 := pow_ne_zero k hb
  rw [div_eq_div_iff hp hs, div_pow, div_add_one hbk, div_mul_eq_mul_div, div_eq_iff hbk]
  exact hid

private lemma cluster_step_div {a b p q r s : RatFun 2} {k : ℕ}
    (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (hid : ((a ^ k + b ^ k) * q) * s = r * p * b ^ k) :
    ((a / b) ^ k + 1) / (p / q) = r / s := by
  have hbk : b ^ k ≠ 0 := pow_ne_zero k hb
  have hpq : p / q ≠ 0 := div_ne_zero hp hq
  rw [div_eq_div_iff hpq hs, div_pow, div_add_one hbk, div_mul_eq_mul_div, div_eq_iff hbk]
  apply mul_right_cancel₀ hq
  calc (a ^ k + b ^ k) * s * q
      = ((a ^ k + b ^ k) * q) * s := by ring
    _ = r * p * b ^ k := hid
    _ = r * (p * q⁻¹ * q) * b ^ k := by rw [inv_mul_cancel_right₀ hq]
    _ = r * (p / q) * b ^ k * q := by rw [div_eq_mul_inv]; ring

private lemma cluster_step_div_rhs1 {a b p q r : RatFun 2} {k : ℕ}
    (hb : b ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hid : (a ^ k + b ^ k) * q = r * p * b ^ k) :
    ((a / b) ^ k + 1) / (p / q) = r := by
  rw [← div_one r]
  exact cluster_step_div hb hp hq one_ne_zero (by simpa using hid)

private def HasRatVal (v : Fin 2 → ℚ) (z : RatFun 2) (q : ℚ) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℚ, MvPolynomial.eval v Q ≠ 0 ∧
    z = algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) P /
      algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ∧
    MvPolynomial.eval v P / MvPolynomial.eval v Q = q

private lemma ratFun_algMap_ne_zero {v : Fin 2 → ℚ} {Q : MvPolynomial (Fin 2) ℚ}
    (hQ : MvPolynomial.eval v Q ≠ 0) : algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) Q ≠ 0 :=
  fun h0 ↦ hQ (by rw [(IsFractionRing.to_map_eq_zero_iff).mp h0, map_zero])

private lemma HasRatVal.unique {v : Fin 2 → ℚ} {z : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasRatVal v z q₁) (h₂ : HasRatVal v z q₂) : q₁ = q₂ := by
  obtain ⟨P₁, Q₁, hQ₁, hz₁, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, hz₂, rfl⟩ := h₂
  have hrat := (div_eq_div_iff (ratFun_algMap_ne_zero hQ₁) (ratFun_algMap_ne_zero hQ₂)).mp
    (hz₁.symm.trans hz₂)
  rw [← map_mul, ← map_mul] at hrat
  have hev := congrArg (MvPolynomial.eval v) (IsFractionRing.injective _ _ hrat)
  simp only [map_mul] at hev; exact (div_eq_div_iff hQ₁ hQ₂).mpr hev

private lemma hasRatVal_C (v : Fin 2 → ℚ) (c : ℚ) : HasRatVal v (algebraMap ℚ (RatFun 2) c) c :=
  ⟨MvPolynomial.C c, 1, by simp,
    by rw [map_one, div_one, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply],
    by simp⟩

private lemma hasRatVal_ratVar (v : Fin 2 → ℚ) (i : Fin 2) : HasRatVal v (ratVar i) (v i) :=
  ⟨MvPolynomial.X i, 1, by simp, by simp [ratVar_def], by simp⟩

private lemma hasRatVal_add {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasRatVal v z₁ q₁) (h₂ : HasRatVal v z₂ q₂) : HasRatVal v (z₁ + z₂) (q₁ + q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  have := ratFun_algMap_ne_zero hQ₁; have := ratFun_algMap_ne_zero hQ₂
  refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, by simp [hQ₁, hQ₂], ?_, ?_⟩ <;>
    · simp only [map_add, map_mul]; field_simp

private lemma hasRatVal_mul {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasRatVal v z₁ q₁) (h₂ : HasRatVal v z₂ q₂) : HasRatVal v (z₁ * z₂) (q₁ * q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, rfl⟩ := h₂
  exact ⟨P₁ * P₂, Q₁ * Q₂, by simp [hQ₁, hQ₂], by simp only [map_mul]; ring,
    by simp only [map_mul]; ring⟩

private lemma hasRatVal_div {v : Fin 2 → ℚ} {z₁ z₂ : RatFun 2} {q₁ q₂ : ℚ}
    (h₁ : HasRatVal v z₁ q₁) (h₂ : HasRatVal v z₂ q₂) (hq₂ : q₂ ≠ 0) :
    HasRatVal v (z₁ / z₂) (q₁ / q₂) := by
  obtain ⟨P₁, Q₁, hQ₁, rfl, rfl⟩ := h₁; obtain ⟨P₂, Q₂, hQ₂, rfl, hev₂⟩ := h₂
  have hP₂ : MvPolynomial.eval v P₂ ≠ 0 := fun h0 ↦ hq₂ (by rw [← hev₂, h0, zero_div])
  have := ratFun_algMap_ne_zero hQ₁; have := ratFun_algMap_ne_zero hQ₂
  have := ratFun_algMap_ne_zero hP₂
  refine ⟨P₁ * Q₂, Q₁ * P₂, by simp [hQ₁, hP₂], ?_, ?_⟩ <;>
    · simp only [map_mul, ← hev₂]; field_simp

private lemma hasRatVal_pow {v : Fin 2 → ℚ} {z : RatFun 2} {q : ℚ}
    (h : HasRatVal v z q) (k : ℕ) : HasRatVal v (z ^ k) (q ^ k) := by
  obtain ⟨P, Q, hQ, rfl, rfl⟩ := h
  exact ⟨P ^ k, Q ^ k, by simp [hQ], by simp [div_pow], by simp [div_pow]⟩

private lemma hasRatVal_eq {v : Fin 2 → ℚ} {z : RatFun 2} {q₁ q₂ : ℚ}
    (h : HasRatVal v z q₁) (hq : q₁ = q₂) : HasRatVal v z q₂ := hq ▸ h

private lemma table_injective_of_scaled_vals {c : ℕ} (v : Fin 2 → ℚ) (s : ℚ) (hs : s ≠ 0)
    (table : Fin c → RatFun 2 × RatFun 2) (vals : Fin c → ℤ × ℤ)
    (hval : ∀ i : Fin c,
      HasRatVal v (table i).1 ((vals i).1 / s) ∧ HasRatVal v (table i).2 ((vals i).2 / s))
    (hinj : Function.Injective vals) : Function.Injective table := by
  intro i j hij; apply hinj
  have h1 : ((vals i).1 : ℚ) / s = ((vals j).1 : ℚ) / s :=
    (hval i).1.unique (hij ▸ (hval j).1)
  have h2 : ((vals i).2 : ℚ) / s = ((vals j).2 : ℚ) / s :=
    (hval i).2.unique (hij ▸ (hval j).2)
  exact Prod.ext (Int.cast_injective ((div_left_inj₀ hs).mp h1))
    (Int.cast_injective ((div_left_inj₀ hs).mp h2))

/-- Pairwise distinctness of the `4` clusters of type `A₁ × A₁` in `a1a1Clusters`. -/
theorem a1a1Clusters_injective : Function.Injective a1a1Clusters := by
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 5
  have h2 : HasRatVal v 2 2 := by simpa [map_ofNat] using hasRatVal_C v 2
  have hx0 : HasRatVal v (ratVar 0) 2 := hasRatVal_ratVar v 0
  have hx1 : HasRatVal v (ratVar 1) 5 := hasRatVal_ratVar v 1
  have c0 : HasRatVal v (ratVar 0) (((10 : ℤ) : ℚ) / 5) := hasRatVal_eq hx0 (by norm_num)
  have c1 : HasRatVal v (ratVar 1) (((25 : ℤ) : ℚ) / 5) := hasRatVal_eq hx1 (by norm_num)
  have c2 : HasRatVal v (2 / ratVar 0) (((5 : ℤ) : ℚ) / 5) :=
    hasRatVal_eq (hasRatVal_div h2 hx0 (by norm_num)) (by norm_num)
  have c3 : HasRatVal v (2 / ratVar 1) (((2 : ℤ) : ℚ) / 5) :=
    hasRatVal_eq (hasRatVal_div h2 hx1 (by norm_num)) (by norm_num)
  refine table_injective_of_scaled_vals v 5 (by norm_num) a1a1Clusters
    ![(10, 25), (5, 25), (5, 2), (10, 2)] (fun i ↦ ?_) (by decide)
  fin_cases i <;> rw [a1a1Clusters_apply]
  exacts [⟨c0, c1⟩, ⟨c2, c1⟩, ⟨c2, c3⟩, ⟨c0, c3⟩]

/-- Pairwise distinctness of the `10` clusters of type `A₂` in `a2Clusters`. -/
theorem a2Clusters_injective : Function.Injective a2Clusters := by
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 5
  have h1 : HasRatVal v 1 1 := by simpa using hasRatVal_C v 1
  have hx0 : HasRatVal v (ratVar 0) 2 := hasRatVal_ratVar v 0
  have hx1 : HasRatVal v (ratVar 1) 5 := hasRatVal_ratVar v 1
  have c0 : HasRatVal v (ratVar 0) (((10 : ℤ) : ℚ) / 5) := hasRatVal_eq hx0 (by norm_num)
  have c1 : HasRatVal v (ratVar 1) (((25 : ℤ) : ℚ) / 5) := hasRatVal_eq hx1 (by norm_num)
  have ca : HasRatVal v ((ratVar 1 + 1) / ratVar 0) (((15 : ℤ) : ℚ) / 5) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add hx1 h1) hx0 (by norm_num)) (by norm_num)
  have cb : HasRatVal v ((ratVar 0 + ratVar 1 + 1) / (ratVar 0 * ratVar 1)) (((4 : ℤ) : ℚ) / 5) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add hx0 hx1) h1) (hasRatVal_mul hx0 hx1)
      (by norm_num)) (by norm_num)
  have cc : HasRatVal v ((ratVar 0 + 1) / ratVar 1) (((3 : ℤ) : ℚ) / 5) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add hx0 h1) hx1 (by norm_num)) (by norm_num)
  refine table_injective_of_scaled_vals v 5 (by norm_num) a2Clusters
    ![(10, 25), (15, 25), (15, 4), (3, 4), (3, 10), (25, 10), (25, 15), (4, 15), (4, 3), (10, 3)]
    (fun i ↦ ?_) (by decide)
  fin_cases i <;> rw [a2Clusters_apply]
  exacts [⟨c0, c1⟩, ⟨ca, c1⟩, ⟨ca, cb⟩, ⟨cc, cb⟩, ⟨cc, c0⟩,
    ⟨c1, c0⟩, ⟨c1, ca⟩, ⟨cb, ca⟩, ⟨cb, cc⟩, ⟨c0, cc⟩]

/-- Pairwise distinctness of the `6` clusters of type `B₂` in `b2Clusters`. -/
theorem b2Clusters_injective : Function.Injective b2Clusters := by
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 5
  have h1 : HasRatVal v 1 1 := by simpa using hasRatVal_C v 1
  have h2 : HasRatVal v 2 2 := by simpa [map_ofNat] using hasRatVal_C v 2
  have hx0 : HasRatVal v (ratVar 0) 2 := hasRatVal_ratVar v 0
  have hx1 : HasRatVal v (ratVar 1) 5 := hasRatVal_ratVar v 1
  have c0 : HasRatVal v (ratVar 0) (((50 : ℤ) : ℚ) / 25) := hasRatVal_eq hx0 (by norm_num)
  have c1 : HasRatVal v (ratVar 1) (((125 : ℤ) : ℚ) / 25) := hasRatVal_eq hx1 (by norm_num)
  have ca : HasRatVal v ((ratVar 1 ^ 2 + 1) / ratVar 0) (((325 : ℤ) : ℚ) / 25) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_pow hx1 2) h1) hx0 (by norm_num))
      (by norm_num)
  have cb : HasRatVal v ((ratVar 1 ^ 2 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
      (((70 : ℤ) : ℚ) / 25) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_pow hx1 2) hx0) h1)
      (hasRatVal_mul hx0 hx1) (by norm_num)) (by norm_num)
  have cc : HasRatVal v ((ratVar 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) /
      (ratVar 0 * ratVar 1 ^ 2)) (((17 : ℤ) : ℚ) / 25) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_add (hasRatVal_pow hx1 2)
      (hasRatVal_pow hx0 2)) (hasRatVal_mul h2 hx0)) h1) (hasRatVal_mul hx0 (hasRatVal_pow hx1 2))
      (by norm_num)) (by norm_num)
  have cd : HasRatVal v ((ratVar 0 + 1) / ratVar 1) (((15 : ℤ) : ℚ) / 25) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add hx0 h1) hx1 (by norm_num)) (by norm_num)
  refine table_injective_of_scaled_vals v 25 (by norm_num) b2Clusters
    ![(50, 125), (325, 125), (325, 70), (17, 70), (17, 15), (50, 15)] (fun i ↦ ?_) (by decide)
  fin_cases i <;> rw [b2Clusters_apply]
  exacts [⟨c0, c1⟩, ⟨ca, c1⟩, ⟨ca, cb⟩, ⟨cc, cb⟩, ⟨cc, cd⟩, ⟨c0, cd⟩]

/-- Pairwise distinctness of the `8` clusters of type `G₂` in `g2Clusters`. -/
theorem g2Clusters_injective : Function.Injective g2Clusters := by
  let v : Fin 2 → ℚ := fun i ↦ if i = 0 then 2 else 5
  have h1 : HasRatVal v 1 1 := by simpa using hasRatVal_C v 1
  have h2 : HasRatVal v 2 2 := by simpa [map_ofNat] using hasRatVal_C v 2
  have h3 : HasRatVal v 3 3 := by simpa [map_ofNat] using hasRatVal_C v 3
  have hx0 : HasRatVal v (ratVar 0) 2 := hasRatVal_ratVar v 0
  have hx1 : HasRatVal v (ratVar 1) 5 := hasRatVal_ratVar v 1
  have c0 : HasRatVal v (ratVar 0) (((250 : ℤ) : ℚ) / 125) := hasRatVal_eq hx0 (by norm_num)
  have c1 : HasRatVal v (ratVar 1) (((625 : ℤ) : ℚ) / 125) := hasRatVal_eq hx1 (by norm_num)
  have ca : HasRatVal v ((ratVar 1 ^ 3 + 1) / ratVar 0) (((7875 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_pow hx1 3) h1) hx0 (by norm_num))
      (by norm_num)
  have cb : HasRatVal v ((ratVar 1 ^ 3 + ratVar 0 + 1) / (ratVar 0 * ratVar 1))
      (((1600 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_pow hx1 3) hx0) h1)
      (hasRatVal_mul hx0 hx1) (by norm_num)) (by norm_num)
  have cc : HasRatVal v
      ((ratVar 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 + ratVar 0 ^ 3 +
          3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) / (ratVar 0 ^ 2 * ratVar 1 ^ 3))
      (((4163 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_add (hasRatVal_add
      (hasRatVal_add (hasRatVal_add (hasRatVal_pow hx1 6) (hasRatVal_mul (hasRatVal_mul h3 hx0)
        (hasRatVal_pow hx1 3))) (hasRatVal_mul h2 (hasRatVal_pow hx1 3))) (hasRatVal_pow hx0 3))
      (hasRatVal_mul h3 (hasRatVal_pow hx0 2))) (hasRatVal_mul h3 hx0)) h1)
      (hasRatVal_mul (hasRatVal_pow hx0 2) (hasRatVal_pow hx1 3)) (by norm_num)) (by norm_num)
  have cd : HasRatVal v ((ratVar 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) /
      (ratVar 0 * ratVar 1 ^ 2)) (((335 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_add (hasRatVal_pow hx1 3)
      (hasRatVal_pow hx0 2)) (hasRatVal_mul h2 hx0)) h1) (hasRatVal_mul hx0 (hasRatVal_pow hx1 2))
      (by norm_num)) (by norm_num)
  have ce : HasRatVal v ((ratVar 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1) /
      (ratVar 0 * ratVar 1 ^ 3)) (((76 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add (hasRatVal_add (hasRatVal_add (hasRatVal_add
      (hasRatVal_pow hx1 3) (hasRatVal_pow hx0 3)) (hasRatVal_mul h3 (hasRatVal_pow hx0 2)))
      (hasRatVal_mul h3 hx0)) h1) (hasRatVal_mul hx0 (hasRatVal_pow hx1 3)) (by norm_num))
      (by norm_num)
  have cf : HasRatVal v ((ratVar 0 + 1) / ratVar 1) (((75 : ℤ) : ℚ) / 125) :=
    hasRatVal_eq (hasRatVal_div (hasRatVal_add hx0 h1) hx1 (by norm_num)) (by norm_num)
  refine table_injective_of_scaled_vals v 125 (by norm_num) g2Clusters ![(250, 625), (7875, 625),
    (7875, 1600), (4163, 1600), (4163, 335), (76, 335), (76, 75), (250, 75)] (fun i ↦ ?_)
    (by decide)
  fin_cases i <;> rw [g2Clusters_apply]
  exacts [⟨c0, c1⟩, ⟨ca, c1⟩, ⟨ca, cb⟩, ⟨cc, cb⟩, ⟨cc, cd⟩, ⟨ce, cd⟩, ⟨ce, cf⟩, ⟨c0, cf⟩]

/-- Exact enumeration, pairwise distinctness, and one-step mutation permutation properties for the
`4` clusters of type `A₁ × A₁`. -/
theorem a1a1Clusters_properties :
    (∀ i : Fin 4,
      (((initialSeed (rankTwoMatrix 0 0)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix 0 0)).mutateWord (altWord i.val)).x 1) = a1a1Clusters i) ∧
    (Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix 0 0)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix 0 0)).mutateWord w).x 1)) = Set.range a1a1Clusters) ∧
    (∀ i : Fin 4,
      (seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) [0] (a1a1Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) [0] (a1a1Clusters i).2) =
        a1a1Clusters (1 - i)) ∧
    (∀ i : Fin 4,
      (seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) [1] (a1a1Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) [1] (a1a1Clusters i).2) =
        a1a1Clusters (-1 - i)) ∧
    Function.Injective a1a1Clusters := by
  have h2ne : (2 : RatFun 2) ≠ 0 :=
    ratFun_ne_zero_of_eq _ 2 (by simp [map_ofNat]) (by simp)
  have h := rankTwo_cycle_properties (by decide : Even 4) le_rfl le_rfl a1a1Clusters rfl ?_ ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, a1a1Clusters_injective⟩
  · intro i hi he
    rw [Nat.even_iff] at he
    rcases show i = 0 ∨ i = 2 by omega with rfl | rfl <;> dsimp only [a1a1Clusters] <;>
      refine ⟨?_, rfl⟩
    · rw [show (0 : ℤ).toNat = 0 from rfl, pow_zero, one_add_one_eq_two]
    · rw [show (0 : ℤ).toNat = 0 from rfl, pow_zero, one_add_one_eq_two]
      exact cluster_step_cancel h2ne
  · intro i hi ho
    rw [Nat.odd_iff] at ho
    rcases show i = 1 ∨ i = 3 by omega with rfl | rfl <;> dsimp only [a1a1Clusters] <;>
      refine ⟨rfl, ?_⟩
    · rw [show (0 : ℤ).toNat = 0 from rfl, pow_zero, one_add_one_eq_two]
    · rw [show (0 : ℤ).toNat = 0 from rfl, pow_zero, one_add_one_eq_two]
      exact cluster_step_cancel h2ne

/-- Exact enumeration, pairwise distinctness, and one-step mutation permutation properties for the
`10` clusters of type `A₂`. -/
theorem a2Clusters_properties :
    (∀ i : Fin 10,
      (((initialSeed (rankTwoMatrix 1 1)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix 1 1)).mutateWord (altWord i.val)).x 1) = a2Clusters i) ∧
    (Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix 1 1)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix 1 1)).mutateWord w).x 1)) = Set.range a2Clusters) ∧
    (∀ i : Fin 10,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) [0] (a2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) [0] (a2Clusters i).2) =
        a2Clusters (1 - i)) ∧
    (∀ i : Fin 10,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) [1] (a2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) [1] (a2Clusters i).2) =
        a2Clusters (-1 - i)) ∧
    Function.Injective a2Clusters := by
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  have hx0p : ratVar (n := 2) 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + 1) (by simp [ratVar_def]) (by simp)
  have hx1p : ratVar (n := 2) 1 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 + 1) (by simp [ratVar_def]) (by simp)
  have hx01p : ratVar (n := 2) 0 + ratVar 1 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + MvPolynomial.X 1 + 1) (by simp [ratVar_def])
      (by simp; norm_num)
  have h := rankTwo_cycle_properties (by decide : Even 10) zero_le_one zero_le_one a2Clusters rfl ?_
    ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, a2Clusters_injective⟩
  · intro i hi he
    rw [Nat.even_iff] at he
    rcases show i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 by omega with
      rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [a2Clusters] <;> refine ⟨?_, rfl⟩
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 hx1) hx1p hx0 hx1 (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
      exact cluster_step_cancel hx0p
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div1 hx0 hx1 (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div_rhs1 hx1 hx01p (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
  · intro i hi ho
    rw [Nat.odd_iff] at ho
    rcases show i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 ∨ i = 9 by omega with
      rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [a2Clusters] <;> refine ⟨rfl, ?_⟩
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div1 hx0 hx1 (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div_rhs1 hx1 hx01p (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 hx1) hx1p hx0 hx1 (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
      exact cluster_step_cancel hx0p

/-- Exact enumeration, pairwise distinctness, and one-step mutation permutation properties for the
`6` clusters of type `B₂`. -/
theorem b2Clusters_properties :
    (∀ i : Fin 6,
      (((initialSeed (rankTwoMatrix 1 2)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix 1 2)).mutateWord (altWord i.val)).x 1) = b2Clusters i) ∧
    (Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix 1 2)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix 1 2)).mutateWord w).x 1)) = Set.range b2Clusters) ∧
    (∀ i : Fin 6,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
        [0] (b2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
        [0] (b2Clusters i).2) = b2Clusters (1 - i)) ∧
    (∀ i : Fin 6,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
        [1] (b2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
        [1] (b2Clusters i).2) = b2Clusters (-1 - i)) ∧
    Function.Injective b2Clusters := by
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  have hx0p : ratVar (n := 2) 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + 1) (by simp [ratVar_def]) (by simp)
  have hx12 : ratVar (n := 2) 1 ^ 2 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 2 + 1) (by simp [ratVar_def]) (by simp)
  have hmid : ratVar (n := 2) 1 ^ 2 + ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 + 1) (by simp [ratVar_def])
      (by simp; norm_num)
  have hbig : ratVar (n := 2) 1 ^ 2 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 + 1)
      (by simp [ratVar_def, map_ofNat]) (by simp; norm_num)
  have h := rankTwo_cycle_properties (by decide : Even 6) zero_le_one (by decide : (0 : ℤ) ≤ 2)
    b2Clusters rfl ?_ ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, b2Clusters_injective⟩
  · intro i hi he
    rw [Nat.even_iff] at he
    rcases show i = 0 ∨ i = 2 ∨ i = 4 by omega with rfl | rfl | rfl <;>
      dsimp only [b2Clusters] <;> refine ⟨?_, rfl⟩
    · rw [show (2 : ℤ).toNat = 2 from rfl]
    · rw [show (2 : ℤ).toNat = 2 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 hx1) hx12 hx0
        (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) (k := 2) ?_; ring
    · rw [show (2 : ℤ).toNat = 2 from rfl]
      refine cluster_step_div_rhs1 hx1 hbig (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) (k := 2) ?_; ring
  · intro i hi ho
    rw [Nat.odd_iff] at ho
    rcases show i = 1 ∨ i = 3 ∨ i = 5 by omega with rfl | rfl | rfl <;>
      dsimp only [b2Clusters] <;> refine ⟨rfl, ?_⟩
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div1 hx0 hx1 (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) hmid (mul_ne_zero hx0 hx1) hx1
        (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
      exact cluster_step_cancel hx0p

/-- Exact enumeration, pairwise distinctness, and one-step mutation permutation properties for the
`8` clusters of type `G₂`. -/
theorem g2Clusters_properties :
    (∀ i : Fin 8,
      (((initialSeed (rankTwoMatrix 1 3)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix 1 3)).mutateWord (altWord i.val)).x 1) = g2Clusters i) ∧
    (Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix 1 3)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix 1 3)).mutateWord w).x 1)) = Set.range g2Clusters) ∧
    (∀ i : Fin 8,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
        [0] (g2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
        [0] (g2Clusters i).2) = g2Clusters (1 - i)) ∧
    (∀ i : Fin 8,
      (seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
        [1] (g2Clusters i).1,
       seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
        [1] (g2Clusters i).2) = g2Clusters (-1 - i)) ∧
    Function.Injective g2Clusters := by
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  have hx0p : ratVar (n := 2) 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + 1) (by simp [ratVar_def]) (by simp)
  have hx13 : ratVar (n := 2) 1 ^ 3 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 3 + 1) (by simp [ratVar_def]) (by simp)
  have h1 : ratVar (n := 2) 1 ^ 3 + ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 + 1) (by simp [ratVar_def])
      (by simp; norm_num)
  have h2 : ratVar (n := 2) 1 ^ 3 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 + 1)
      (by simp [ratVar_def, map_ofNat]) (by simp; norm_num)
  have h3 : ratVar (n := 2) 1 ^ 6 + 3 * ratVar 0 * ratVar 1 ^ 3 + 2 * ratVar 1 ^ 3 +
      ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 6 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 +
      2 * MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 3 + 3 * MvPolynomial.X 0 ^ 2 +
      3 * MvPolynomial.X 0 + 1) (by simp [ratVar_def, map_ofNat]) (by simp; norm_num)
  have h4 : ratVar (n := 2) 1 ^ 3 + ratVar 0 ^ 3 + 3 * ratVar 0 ^ 2 + 3 * ratVar 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 0 ^ 3 + 3 * MvPolynomial.X 0 ^ 2 +
      3 * MvPolynomial.X 0 + 1) (by simp [ratVar_def, map_ofNat]) (by simp; norm_num)
  have h := rankTwo_cycle_properties (by decide : Even 8) zero_le_one (by decide : (0 : ℤ) ≤ 3)
    g2Clusters rfl ?_ ?_
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, g2Clusters_injective⟩
  · intro i hi he
    rw [Nat.even_iff] at he
    rcases show i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 by omega with rfl | rfl | rfl | rfl <;>
      dsimp only [g2Clusters] <;> refine ⟨?_, rfl⟩
    · rw [show (3 : ℤ).toNat = 3 from rfl]
    · rw [show (3 : ℤ).toNat = 3 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 hx1) hx13 hx0
        (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 3 hx1)) (k := 3) ?_; ring
    · rw [show (3 : ℤ).toNat = 3 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) h3
        (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 3 hx1))
        (mul_ne_zero hx0 (pow_ne_zero 3 hx1)) (k := 3) ?_; ring
    · rw [show (3 : ℤ).toNat = 3 from rfl]
      refine cluster_step_div_rhs1 hx1 h4 (mul_ne_zero hx0 (pow_ne_zero 3 hx1)) (k := 3) ?_; ring
  · intro i hi ho
    rw [Nat.odd_iff] at ho
    rcases show i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 by omega with rfl | rfl | rfl | rfl <;>
      dsimp only [g2Clusters] <;> refine ⟨rfl, ?_⟩
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div1 hx0 hx1 (mul_ne_zero hx0 hx1) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div (mul_ne_zero (pow_ne_zero 2 hx0) (pow_ne_zero 3 hx1)) h1
        (mul_ne_zero hx0 hx1) (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl]
      refine cluster_step_div (mul_ne_zero hx0 (pow_ne_zero 3 hx1)) h2
        (mul_ne_zero hx0 (pow_ne_zero 2 hx1)) hx1 (k := 1) ?_; ring
    · rw [show (1 : ℤ).toNat = 1 from rfl, pow_one]
      exact cluster_step_cancel hx0p

private lemma isFiniteType_of_rankTwo_table {c : ℕ} {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (table : Fin c → RatFun 2 × RatFun 2)
    (hrange : Set.range (fun w : List (Fin 2) ↦
      (((initialSeed (rankTwoMatrix m n)).mutateWord w).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord w).x 1)) = Set.range table) :
    IsFiniteType (rankTwoMatrix m n) := by
  let B := rankTwoMatrix m n
  let φ : TauCeti.ClusterSeed (Fin 2) (RatFun 2) →
      (RatFun 2 × RatFun 2) × Matrix (Fin 2) (Fin 2) ℤ := fun s ↦ ((s.x 0, s.x 1), s.B)
  have hφ_inj : Function.Injective φ := by
    intro s₁ s₂ h
    have hx : (s₁.x 0, s₁.x 1) = (s₂.x 0, s₂.x 1) := congrArg Prod.fst h
    have hB : s₁.B = s₂.B := congrArg Prod.snd h
    ext i j
    · fin_cases i <;> [exact congrArg Prod.fst hx; exact congrArg Prod.snd hx]
    · exact congrFun (congrFun hB i) j
  have hsub : φ '' Set.range (initialSeed B).mutateWord ⊆
      (Set.range table) ×ˢ ({B, -B} : Set (Matrix (Fin 2) (Fin 2) ℤ)) := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← hrange]; exact ⟨w, rfl⟩
    · dsimp only [φ, B]
      simp only [mutateWord_initialSeed_B, mutateWord_rankTwo_B m n hm hn, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      split_ifs <;> simp
  have hfin : ((Set.range table) ×ˢ ({B, -B} : Set (Matrix (Fin 2) (Fin 2) ℤ))).Finite :=
    (Set.finite_range table).prod ((Set.finite_singleton (-B)).insert B)
  exact (hfin.subset hsub).of_finite_image hφ_inj.injOn

/-- Type `A₁ × A₁` is of finite type. -/
theorem isFiniteType_a1a1 : IsFiniteType (rankTwoMatrix 0 0) :=
  isFiniteType_of_rankTwo_table le_rfl le_rfl a1a1Clusters a1a1Clusters_properties.2.1

/-- Type `A₂` is of finite type. -/
theorem isFiniteType_a2 : IsFiniteType (rankTwoMatrix 1 1) :=
  isFiniteType_of_rankTwo_table zero_le_one zero_le_one a2Clusters a2Clusters_properties.2.1

/-- Type `B₂` is of finite type. -/
theorem isFiniteType_b2 : IsFiniteType (rankTwoMatrix 1 2) :=
  isFiniteType_of_rankTwo_table zero_le_one (by decide) b2Clusters b2Clusters_properties.2.1

/-- Type `G₂` is of finite type. -/
theorem isFiniteType_g2 : IsFiniteType (rankTwoMatrix 1 3) :=
  isFiniteType_of_rankTwo_table zero_le_one (by decide) g2Clusters g2Clusters_properties.2.1

end ClusterTables

/-! ### 2. Symmetric-Polynomial Characterization of Rank-Two Finite-Type Mutation Invariants -/

section RankTwoMutationInvariants

private theorem isMutationInvariant_rankTwo_finite_iff {c : ℕ} [NeZero c]
    {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (table : Fin c → RatFun 2 × RatFun 2)
    (hmain : ∀ i : Fin c,
      (((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 0,
       ((initialSeed (rankTwoMatrix m n)).mutateWord (altWord i.val)).x 1) = table i)
    (hperm0 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (table i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [0] (table i).2) = table (1 - i))
    (hperm1 : ∀ i : Fin c,
      (seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (table i).1,
       seedEval (rankTwoMatrix_allDiagZero hm hn) [1] (table i).2) = table (-1 - i))
    (T : RatFun 2) :
    IsMutationInvariant (rankTwoMatrix m n) T ↔
      ¬ IsConstRatFun T ∧
        ∃ (Φ : MvPolynomial (Fin c) ℚ) (F : RatFun 2),
          MvPolynomial.IsSymmetric Φ ∧
          T = MvPolynomial.aeval
            (fun i : Fin c ↦ seedEval (rankTwoMatrix_allDiagZero hm hn) (altWord i.val) F) Φ := by
  have hall := rankTwoMatrix_allDiagZero hm hn
  have hsub : ∀ w : List (Fin 2),
      matrixMutateWord (rankTwoMatrix m n) w = rankTwoMatrix m n ∨
        matrixMutateWord (rankTwoMatrix m n) w = -rankTwoMatrix m n := by
    intro w; rw [mutateWord_rankTwo_B m n hm hn]; split_ifs <;> simp
  have hstep_equiv : ∀ (d : Fin 2) (σ : Equiv.Perm (Fin c)),
      (∀ i : Fin c,
        (seedEval hall [d] (table i).1, seedEval hall [d] (table i).2) = table (σ i)) →
      ∀ (i : Fin c) (F : RatFun 2),
        seedEval hall [d] (seedEval hall (altWord i.val) F) =
          seedEval hall (altWord (σ i).val) F := by
    intro d σ hσ i F
    have heq : (seedEval hall (altWord i.val)).trans (seedEval hall [d]) =
        seedEval hall (altWord (σ i).val) := by
      apply ratFun_algEquiv_ext; intro j
      rw [AlgEquiv.trans_apply, seedEval_ratVar, seedEval_ratVar]
      have hi := hmain i; have hσi := hmain (σ i); have hstep := hσ i
      match j with
      | 0 =>
        have h1 := congrArg Prod.fst hi; have h2 := congrArg Prod.fst hσi
        have h3 := congrArg Prod.fst hstep; dsimp only at h1 h2 h3; rw [h1, h3, ← h2]
      | 1 =>
        have h1 := congrArg Prod.snd hi; have h2 := congrArg Prod.snd hσi
        have h3 := congrArg Prod.snd hstep; dsimp only at h1 h2 h3; rw [h1, h3, ← h2]
    exact DFunLike.congr_fun heq F
  constructor
  · rintro ⟨hnc, _, hinv⟩
    refine ⟨hnc, ∑ i : Fin c, MvPolynomial.C ((c : ℚ)⁻¹) * MvPolynomial.X i, T, ?_, ?_⟩
    · intro σ
      simp only [map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
      exact Equiv.sum_comp σ (fun i ↦ MvPolynomial.C ((c : ℚ)⁻¹) * MvPolynomial.X i)
    · have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
      simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, hinv,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [show (c : RatFun 2) * algebraMap ℚ (RatFun 2) (c : ℚ)⁻¹ = 1 by
        rw [← map_natCast (algebraMap ℚ (RatFun 2)) c, ← map_mul, mul_inv_cancel₀ hc_ne, map_one],
        one_mul]
  · rintro ⟨hnc, Φ, F, hsym, rfl⟩
    rw [isMutationInvariant_iff_oneStep_of_subset_sign hall hsub]
    refine ⟨hnc, fun d ↦ ?_⟩
    let σ₀ : Equiv.Perm (Fin c) := Equiv.subLeft (1 : Fin c)
    let σ₁ : Equiv.Perm (Fin c) := Equiv.subLeft (-1 : Fin c)
    have hact : ∀ (σ : Equiv.Perm (Fin c)),
        (∀ i : Fin c,
          (seedEval hall [d] (table i).1, seedEval hall [d] (table i).2) = table (σ i)) →
        seedEval hall [d] (MvPolynomial.aeval (fun i : Fin c ↦ seedEval hall (altWord i.val) F) Φ) =
          MvPolynomial.aeval (fun i : Fin c ↦ seedEval hall (altWord i.val) F) Φ := by
      intro σ hσ
      have hmap_aeval : ∀ p : MvPolynomial (Fin c) ℚ,
          seedEval hall [d] (MvPolynomial.aeval
            (fun i : Fin c ↦ seedEval hall (altWord i.val) F) p) =
          MvPolynomial.aeval (fun i : Fin c ↦ seedEval hall (altWord (σ i).val) F) p := by
        intro p; induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p j hp => simp only [map_mul, MvPolynomial.aeval_X, hp, hstep_equiv d σ hσ j F]
      rw [hmap_aeval Φ]
      have hren := MvPolynomial.aeval_rename (R := ℚ) σ
        (fun i : Fin c ↦ seedEval hall (altWord i.val) F) Φ
      rw [hsym σ] at hren
      exact hren.symm
    match d with
    | 0 => exact hact σ₀ hperm0
    | 1 => exact hact σ₁ hperm1

/-- Classification of mutation invariants of type `A₁ × A₁`: a rational function `T ∈ RatFun 2` is
a mutation invariant if and only if it is non-constant and of the form
`Φ(F(c₁), …, F(c₄))` for a symmetric polynomial `Φ` over `ℚ` and `F ∈ RatFun 2`. -/
theorem isMutationInvariant_a1a1_iff (T : RatFun 2) :
    IsMutationInvariant (rankTwoMatrix 0 0) T ↔
      ¬ IsConstRatFun T ∧
        ∃ (Φ : MvPolynomial (Fin 4) ℚ) (F : RatFun 2),
          MvPolynomial.IsSymmetric Φ ∧
          T = MvPolynomial.aeval
            (fun i : Fin 4 ↦
              seedEval (rankTwoMatrix_allDiagZero le_rfl le_rfl) (altWord i.val) F) Φ :=
  isMutationInvariant_rankTwo_finite_iff le_rfl le_rfl a1a1Clusters
    a1a1Clusters_properties.1 a1a1Clusters_properties.2.2.1 a1a1Clusters_properties.2.2.2.1 T

/-- Classification of mutation invariants of type `A₂`: a rational function `T ∈ RatFun 2` is a
mutation invariant if and only if it is non-constant and of the form `Φ(F(c₁), …, F(c₁₀))` for a
symmetric polynomial `Φ` over `ℚ` and `F ∈ RatFun 2`. -/
theorem isMutationInvariant_a2_iff (T : RatFun 2) :
    IsMutationInvariant (rankTwoMatrix 1 1) T ↔
      ¬ IsConstRatFun T ∧
        ∃ (Φ : MvPolynomial (Fin 10) ℚ) (F : RatFun 2),
          MvPolynomial.IsSymmetric Φ ∧
          T = MvPolynomial.aeval
            (fun i : Fin 10 ↦
              seedEval (rankTwoMatrix_allDiagZero zero_le_one zero_le_one) (altWord i.val) F) Φ :=
  isMutationInvariant_rankTwo_finite_iff zero_le_one zero_le_one a2Clusters
    a2Clusters_properties.1 a2Clusters_properties.2.2.1 a2Clusters_properties.2.2.2.1 T

/-- Classification of mutation invariants of type `B₂`: a rational function `T ∈ RatFun 2` is a
mutation invariant if and only if it is non-constant and of the form `Φ(F(c₁), …, F(c₆))` for a
symmetric polynomial `Φ` over `ℚ` and `F ∈ RatFun 2`. -/
theorem isMutationInvariant_b2_iff (T : RatFun 2) :
    IsMutationInvariant (rankTwoMatrix 1 2) T ↔
      ¬ IsConstRatFun T ∧
        ∃ (Φ : MvPolynomial (Fin 6) ℚ) (F : RatFun 2),
          MvPolynomial.IsSymmetric Φ ∧
          T = MvPolynomial.aeval
            (fun i : Fin 6 ↦
              seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 2))
                (altWord i.val) F) Φ :=
  isMutationInvariant_rankTwo_finite_iff zero_le_one (by decide) b2Clusters
    b2Clusters_properties.1 b2Clusters_properties.2.2.1 b2Clusters_properties.2.2.2.1 T

/-- Classification of mutation invariants of type `G₂`: a rational function `T ∈ RatFun 2` is a
mutation invariant if and only if it is non-constant and of the form `Φ(F(c₁), …, F(c₈))` for a
symmetric polynomial `Φ` over `ℚ` and `F ∈ RatFun 2`. -/
theorem isMutationInvariant_g2_iff (T : RatFun 2) :
    IsMutationInvariant (rankTwoMatrix 1 3) T ↔
      ¬ IsConstRatFun T ∧
        ∃ (Φ : MvPolynomial (Fin 8) ℚ) (F : RatFun 2),
          MvPolynomial.IsSymmetric Φ ∧
          T = MvPolynomial.aeval
            (fun i : Fin 8 ↦
              seedEval (rankTwoMatrix_allDiagZero zero_le_one (by decide : (0 : ℤ) ≤ 3))
                (altWord i.val) F) Φ :=
  isMutationInvariant_rankTwo_finite_iff zero_le_one (by decide) g2Clusters
    g2Clusters_properties.1 g2Clusters_properties.2.2.1 g2Clusters_properties.2.2.2.1 T

end RankTwoMutationInvariants

/-! ### 3. Affine Rank-Two and Sign-Equivalent Rank-Three Laurent Mutation Invariants -/

section ConcreteInvariants

/-- The affine `A(2, -2)` Laurent mutation invariant `(x₁² + x₂² + 1) / (x₁ x₂)`. -/
noncomputable def affine22RatInvariant : RatFun 2 :=
  (ratVar 0 ^ 2 + ratVar 1 ^ 2 + 1) / (ratVar 0 * ratVar 1)

theorem affine22RatInvariant_def :
    affine22RatInvariant = (ratVar 0 ^ 2 + ratVar 1 ^ 2 + 1) / (ratVar 0 * ratVar 1) := rfl

/-- The affine `A(1, -4)` Laurent mutation invariant `(x₂⁴ + x₁² + 2 x₁ + 1) / (x₁ x₂²)`. -/
noncomputable def affine14RatInvariant : RatFun 2 :=
  (ratVar 1 ^ 4 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2)

theorem affine14RatInvariant_def :
    affine14RatInvariant =
      (ratVar 1 ^ 4 + ratVar 0 ^ 2 + 2 * ratVar 0 + 1) / (ratVar 0 * ratVar 1 ^ 2) := rfl

/-- The Markov Laurent mutation invariant `(x₁² + x₂² + x₃²) / (x₁ x₂ x₃)` in `RatFun 3`. -/
noncomputable def markovRatInvariant : RatFun 3 :=
  TauCeti.markovInvariant (ratVar 0) (ratVar 1) (ratVar 2)

theorem markovRatInvariant_def :
    markovRatInvariant = TauCeti.markovInvariant (ratVar 0) (ratVar 1) (ratVar 2) := rfl

/-- Lampe's rank-3 sign-equivalent exchange matrix `[[0, 1, -1], [-4, 0, 2], [4, -2, 0]]`. -/
def lampeExchangeMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then -1
    else if i = 1 ∧ j = 0 then -4 else if i = 1 ∧ j = 2 then 2
    else if i = 2 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then -2 else 0

theorem lampeExchangeMatrix_def :
    lampeExchangeMatrix = Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then -1
      else if i = 1 ∧ j = 0 then -4 else if i = 1 ∧ j = 2 then 2
      else if i = 2 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then -2 else 0 := rfl

@[simp, grind =]
theorem lampeExchangeMatrix_apply (i j : Fin 3) :
    lampeExchangeMatrix i j =
      if i = 0 ∧ j = 1 then 1 else if i = 0 ∧ j = 2 then -1
      else if i = 1 ∧ j = 0 then -4 else if i = 1 ∧ j = 2 then 2
      else if i = 2 ∧ j = 0 then 4 else if i = 2 ∧ j = 1 then -2 else 0 := rfl

/-- Lampe's variant Markov Laurent mutation invariant
`(x₁² + x₂⁴ + x₃⁴ + 2 x₁ x₂² + 2 x₁ x₃²) / (x₁ x₂² x₃²)` in `RatFun 3`. -/
noncomputable def lampeRatInvariant : RatFun 3 :=
  (ratVar 0 ^ 2 + ratVar 1 ^ 4 + ratVar 2 ^ 4 + 2 * ratVar 0 * ratVar 1 ^ 2 +
    2 * ratVar 0 * ratVar 2 ^ 2) / (ratVar 0 * ratVar 1 ^ 2 * ratVar 2 ^ 2)

theorem lampeRatInvariant_def :
    lampeRatInvariant =
      (ratVar 0 ^ 2 + ratVar 1 ^ 4 + ratVar 2 ^ 4 + 2 * ratVar 0 * ratVar 1 ^ 2 +
        2 * ratVar 0 * ratVar 2 ^ 2) / (ratVar 0 * ratVar 1 ^ 2 * ratVar 2 ^ 2) := rfl

private lemma not_isConstRatFun_of_ne_eval {d : ℕ} (P Q : MvPolynomial (Fin d) ℚ)
    (v₁ v₂ : Fin d → ℚ) (hQ₁ : MvPolynomial.eval v₁ Q ≠ 0)
    (hne : MvPolynomial.eval v₁ P * MvPolynomial.eval v₂ Q ≠
      MvPolynomial.eval v₂ P * MvPolynomial.eval v₁ Q) :
    ¬ IsConstRatFun (algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) P /
      algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) Q) := by
  rintro ⟨q, hq⟩
  have hQ0 : algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) Q ≠ 0 := fun h0 ↦ by
    have : Q = 0 := (IsFractionRing.to_map_eq_zero_iff).mp h0
    rw [this, map_zero] at hQ₁; exact hQ₁ rfl
  have hmul : algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) P =
      algebraMap (MvPolynomial (Fin d) ℚ) (RatFun d) (MvPolynomial.C q * Q) := by
    rw [map_mul]; change _ = algebraMap ℚ (RatFun d) q * _
    rw [hq, div_mul_cancel₀ _ hQ0]
  have hpoly : P = MvPolynomial.C q * Q := IsFractionRing.injective _ _ hmul
  have hev1 := congrArg (MvPolynomial.eval v₁) hpoly
  have hev2 := congrArg (MvPolynomial.eval v₂) hpoly
  simp only [map_mul, MvPolynomial.eval_C] at hev1 hev2
  apply hne; rw [hev1, hev2]; ring

/-- `affine22RatInvariant` is a Laurent mutation invariant of `rankTwoMatrix 2 2`. -/
theorem isLaurentMutationInvariant_affine22 :
    IsLaurentMutationInvariant (rankTwoMatrix 2 2) affine22RatInvariant := by
  have h2 : (0 : ℤ) ≤ 2 := by decide
  have hsign := isSignEquivalent_rankTwoMatrix h2 h2 (by decide)
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  have h02 : ratVar (n := 2) 0 ^ 2 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 ^ 2 + 1) (by simp [ratVar_def]) (by simp)
  have h12 : ratVar (n := 2) 1 ^ 2 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 2 + 1) (by simp [ratVar_def]) (by simp)
  refine ⟨(isMutationInvariant_iff_oneStep_of_isSignEquivalent hsign
      (rankTwoMatrix_diag 2 2) affine22RatInvariant).mpr ⟨?_, ?_⟩, ?_⟩
  · have heq : affine22RatInvariant =
        algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2) (MvPolynomial.X 0 * MvPolynomial.X 1) := by
      simp [affine22RatInvariant, ratVar_def]
    rw [heq]
    exact not_isConstRatFun_of_ne_eval _ _ (fun _ ↦ 1) (fun i ↦ if i = 0 then 3 else 1)
      (by simp) (by simp; norm_num)
  · intro k; rw [affine22RatInvariant, map_div₀, map_add, map_add, map_pow, map_pow, map_one,
      map_mul, seedEval_ratVar, seedEval_ratVar]
    match k with
    | 0 =>
      have hstep : ((initialSeed (rankTwoMatrix 2 2)).mutateWord [0]).x 0 =
          (ratVar 1 ^ 2 + 1) / ratVar 0 ∧
        ((initialSeed (rankTwoMatrix 2 2)).mutateWord [0]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply,
          clusterExchangeBinomial_rankTwo h2 h2, inv_mul_eq_div]
      rw [hstep.1, hstep.2]; field_simp; ring
    | 1 =>
      have hstep : ((initialSeed (rankTwoMatrix 2 2)).mutateWord [1]).x 0 = ratVar 0 ∧
        ((initialSeed (rankTwoMatrix 2 2)).mutateWord [1]).x 1 =
          (ratVar 0 ^ 2 + 1) / ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply,
          clusterExchangeBinomial_rankTwo h2 h2, inv_mul_eq_div]
      rw [hstep.1, hstep.2]; field_simp; ring
  · have hdecomp : affine22RatInvariant =
        ratVar 0 * (ratVar 1)⁻¹ + ratVar 1 * (ratVar 0)⁻¹ + (ratVar 0)⁻¹ * (ratVar 1)⁻¹ := by
      rw [affine22RatInvariant]; field_simp
    rw [hdecomp]
    exact add_mem (add_mem
      (mul_mem (TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ) _ 0)
        (TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ) _ 1))
      (mul_mem (TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ) _ 1)
        (TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ) _ 0)))
      (mul_mem (TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ) _ 0)
        (TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ) _ 1))

/-- `affine14RatInvariant` is a Laurent mutation invariant of `rankTwoMatrix 1 4`. -/
theorem isLaurentMutationInvariant_affine14 :
    IsLaurentMutationInvariant (rankTwoMatrix 1 4) affine14RatInvariant := by
  have h1 : (0 : ℤ) ≤ 1 := by decide
  have h4 : (0 : ℤ) ≤ 4 := by decide
  have hsign := isSignEquivalent_rankTwoMatrix h1 h4 (by decide)
  have hx0 := ratVar_ne_zero (n := 2) 0; have hx1 := ratVar_ne_zero (n := 2) 1
  have h01 : ratVar (n := 2) 0 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + 1) (by simp [ratVar_def]) (by simp)
  have h14 : ratVar (n := 2) 1 ^ 4 + 1 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 4 + 1) (by simp [ratVar_def]) (by simp)
  refine ⟨(isMutationInvariant_iff_oneStep_of_isSignEquivalent hsign
      (rankTwoMatrix_diag 1 4) affine14RatInvariant).mpr ⟨?_, ?_⟩, ?_⟩
  · have heq : affine14RatInvariant =
        algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)
          (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 0 ^ 2 + 2 * MvPolynomial.X 0 + 1) /
        algebraMap (MvPolynomial (Fin 2) ℚ) (RatFun 2)
          (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
      simp [affine14RatInvariant, ratVar_def, map_ofNat]
    rw [heq]
    exact not_isConstRatFun_of_ne_eval _ _ (fun _ ↦ 1) (fun i ↦ if i = 0 then 3 else 1)
      (by simp) (by simp; norm_num)
  · intro k; rw [affine14RatInvariant, map_div₀, map_add, map_add, map_add, map_pow, map_pow,
      map_mul, map_ofNat, map_one, map_mul, map_pow, seedEval_ratVar, seedEval_ratVar]
    match k with
    | 0 =>
      have hstep : ((initialSeed (rankTwoMatrix 1 4)).mutateWord [0]).x 0 =
          (ratVar 1 ^ 4 + 1) / ratVar 0 ∧
        ((initialSeed (rankTwoMatrix 1 4)).mutateWord [0]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply,
          clusterExchangeBinomial_rankTwo h1 h4, inv_mul_eq_div]
      rw [hstep.1, hstep.2]; field_simp; ring
    | 1 =>
      have hstep : ((initialSeed (rankTwoMatrix 1 4)).mutateWord [1]).x 0 = ratVar 0 ∧
        ((initialSeed (rankTwoMatrix 1 4)).mutateWord [1]).x 1 =
          (ratVar 0 + 1) / ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x, TauCeti.clusterTupleMutation_apply,
          clusterExchangeBinomial_rankTwo h1 h4, inv_mul_eq_div]
      rw [hstep.1, hstep.2]; field_simp; ring
  · have hdecomp : affine14RatInvariant =
        ratVar 1 ^ 2 * (ratVar 0)⁻¹ + ratVar 0 * (ratVar 1)⁻¹ ^ 2 +
          2 * (ratVar 1)⁻¹ ^ 2 + (ratVar 0)⁻¹ * (ratVar 1)⁻¹ ^ 2 := by
      rw [affine14RatInvariant]; field_simp
    rw [hdecomp]
    have hx0m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed (rankTwoMatrix 1 4)).x 0
    have hx1m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed (rankTwoMatrix 1 4)).x 1
    have hi0 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed (rankTwoMatrix 1 4)).x 0
    have hi1 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed (rankTwoMatrix 1 4)).x 1
    have h2m : (2 : RatFun 2) ∈
        TauCeti.seedLaurentSubalgebra ℚ (initialSeed (rankTwoMatrix 1 4)).x := by
      simp
    exact add_mem (add_mem (add_mem (mul_mem (pow_mem hx1m 2) hi0) (mul_mem hx0m (pow_mem hi1 2)))
      (mul_mem h2m (pow_mem hi1 2))) (mul_mem hi0 (pow_mem hi1 2))

/-- `markovRatInvariant` is a Laurent mutation invariant of `TauCeti.markovExchangeMatrix`. -/
theorem isLaurentMutationInvariant_markov :
    IsLaurentMutationInvariant TauCeti.markovExchangeMatrix markovRatInvariant := by
  have hsign : IsSignEquivalent TauCeti.markovExchangeMatrix := by
    refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_)
      (fun k ↦ Or.inr (TauCeti.matrixMutation_markovExchangeMatrix k))
      ⟨0, TauCeti.matrixMutation_markovExchangeMatrix 0⟩
    have h01 := congrFun (congrFun h0 0) 1
    rw [TauCeti.markovExchangeMatrix_apply] at h01; revert h01; decide
  have hdiag : ∀ i : Fin 3, TauCeti.markovExchangeMatrix i i = 0 := fun i ↦ by
    fin_cases i <;> decide
  have hx0 := ratVar_ne_zero (n := 3) 0; have hx1 := ratVar_ne_zero (n := 3) 1
  have hx2 := ratVar_ne_zero (n := 3) 2
  have h01 : ratVar (n := 3) 0 ^ 2 + ratVar 1 ^ 2 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
      (by simp [ratVar_def]) (by simp)
  have h02 : ratVar (n := 3) 0 ^ 2 + ratVar 2 ^ 2 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 ^ 2)
      (by simp [ratVar_def]) (by simp)
  have h12 : ratVar (n := 3) 1 ^ 2 + ratVar 2 ^ 2 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2)
      (by simp [ratVar_def]) (by simp)
  refine ⟨(isMutationInvariant_iff_oneStep_of_isSignEquivalent hsign hdiag
      markovRatInvariant).mpr ⟨?_, ?_⟩, ?_⟩
  · have heq : markovRatInvariant =
        algebraMap (MvPolynomial (Fin 3) ℚ) (RatFun 3)
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) /
        algebraMap (MvPolynomial (Fin 3) ℚ) (RatFun 3)
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
      simp [markovRatInvariant, TauCeti.markovInvariant_def, ratVar_def]
    rw [heq]
    exact not_isConstRatFun_of_ne_eval _ _ (fun _ ↦ 1) (fun i ↦ if i = 0 then 3 else 1)
      (by simp) (by simp; norm_num)
  · intro k
    rw [markovRatInvariant, TauCeti.markovInvariant_def, map_div₀, map_add, map_add, map_pow,
      map_pow, map_pow, map_mul, map_mul, seedEval_ratVar, seedEval_ratVar, seedEval_ratVar]
    match k with
    | 0 =>
      have h0 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [0]).x 0 =
          TauCeti.markovMutate₀ (ratVar 0) (ratVar 1) (ratVar 2) := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          TauCeti.markovExchangeMatrix_apply, TauCeti.markovMutate₀_def, inv_mul_eq_div]; ring
      have h1 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [0]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h2 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [0]).x 2 = ratVar 2 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      rw [h0, h1, h2]
      exact TauCeti.markovInvariant_markovMutate₀ hx0 hx1 hx2 h12
    | 1 =>
      have h0 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [1]).x 0 = ratVar 0 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h1 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [1]).x 1 =
          TauCeti.markovMutate₁ (ratVar 0) (ratVar 1) (ratVar 2) := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          TauCeti.markovExchangeMatrix_apply, TauCeti.markovMutate₁_def, inv_mul_eq_div]
      have h2 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [1]).x 2 = ratVar 2 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      rw [h0, h1, h2]
      exact TauCeti.markovInvariant_markovMutate₁ hx0 hx1 hx2 h02
    | 2 =>
      have h0 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [2]).x 0 = ratVar 0 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h1 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [2]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h2 : ((initialSeed TauCeti.markovExchangeMatrix).mutateWord [2]).x 2 =
          TauCeti.markovMutate₂ (ratVar 0) (ratVar 1) (ratVar 2) := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          TauCeti.markovExchangeMatrix_apply, TauCeti.markovMutate₂_def, inv_mul_eq_div]; ring
      rw [h0, h1, h2]
      exact TauCeti.markovInvariant_markovMutate₂ hx0 hx1 hx2 h01
  · have hdecomp : markovRatInvariant =
        ratVar 0 * (ratVar 1)⁻¹ * (ratVar 2)⁻¹ + ratVar 1 * (ratVar 0)⁻¹ * (ratVar 2)⁻¹ +
          ratVar 2 * (ratVar 0)⁻¹ * (ratVar 1)⁻¹ := by
      rw [markovRatInvariant, TauCeti.markovInvariant_def]; field_simp
    rw [hdecomp]
    have hx0m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 0
    have hx1m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 1
    have hx2m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 2
    have hi0 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 0
    have hi1 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 1
    have hi2 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed TauCeti.markovExchangeMatrix).x 2
    exact add_mem (add_mem (mul_mem (mul_mem hx0m hi1) hi2) (mul_mem (mul_mem hx1m hi0) hi2))
      (mul_mem (mul_mem hx2m hi0) hi1)

/-- `lampeRatInvariant` is a Laurent mutation invariant of `lampeExchangeMatrix`. -/
theorem isLaurentMutationInvariant_lampe :
    IsLaurentMutationInvariant lampeExchangeMatrix lampeRatInvariant := by
  have hmut : ∀ k : Fin 3, matrixMutate lampeExchangeMatrix k = -lampeExchangeMatrix := by
    intro k; ext i j; rw [matrixMutate_def, TauCeti.matrixMutation_apply]
    fin_cases k <;> fin_cases i <;> fin_cases j <;> decide
  have hsign : IsSignEquivalent lampeExchangeMatrix := by
    refine isSignEquivalent_of_forall_mutate (fun h0 ↦ ?_) (fun k ↦ Or.inr (hmut k)) ⟨0, hmut 0⟩
    have h01 := congrFun (congrFun h0 0) 1; revert h01; decide
  have hdiag : ∀ i : Fin 3, lampeExchangeMatrix i i = 0 := fun i ↦ by fin_cases i <;> decide
  have hx0 := ratVar_ne_zero (n := 3) 0; have hx1 := ratVar_ne_zero (n := 3) 1
  have hx2 := ratVar_ne_zero (n := 3) 2
  have h24 : ratVar (n := 3) 1 ^ 4 + ratVar 2 ^ 4 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4)
      (by simp [ratVar_def]) (by simp)
  have h02 : ratVar (n := 3) 0 + ratVar 2 ^ 2 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + MvPolynomial.X 2 ^ 2)
      (by simp [ratVar_def]) (by simp)
  have h01 : ratVar (n := 3) 0 + ratVar 1 ^ 2 ≠ 0 :=
    ratFun_ne_zero_of_eq _ (MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2)
      (by simp [ratVar_def]) (by simp)
  refine ⟨(isMutationInvariant_iff_oneStep_of_isSignEquivalent hsign hdiag
      lampeRatInvariant).mpr ⟨?_, ?_⟩, ?_⟩
  · have heq : lampeRatInvariant =
        algebraMap (MvPolynomial (Fin 3) ℚ) (RatFun 3)
          (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 4 + MvPolynomial.X 2 ^ 4 +
            2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 +
            2 * MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2) /
        algebraMap (MvPolynomial (Fin 3) ℚ) (RatFun 3)
          (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2) := by
      simp [lampeRatInvariant, ratVar_def, map_ofNat]
    rw [heq]
    exact not_isConstRatFun_of_ne_eval _ _ (fun _ ↦ 1) (fun i ↦ if i = 0 then 3 else 1)
      (by simp) (by simp; norm_num)
  · intro k
    simp only [lampeRatInvariant_def, map_div₀, map_add, map_mul, map_pow, map_ofNat,
      seedEval_ratVar]
    match k with
    | 0 =>
      have h0 : ((initialSeed lampeExchangeMatrix).mutateWord [0]).x 0 =
          (ratVar 1 ^ 4 + ratVar 2 ^ 4) / ratVar 0 := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          inv_mul_eq_div]
        ring
      have h1 : ((initialSeed lampeExchangeMatrix).mutateWord [0]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h2 : ((initialSeed lampeExchangeMatrix).mutateWord [0]).x 2 = ratVar 2 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      rw [h0, h1, h2]; field_simp; ring
    | 1 =>
      have h0 : ((initialSeed lampeExchangeMatrix).mutateWord [1]).x 0 = ratVar 0 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h1 : ((initialSeed lampeExchangeMatrix).mutateWord [1]).x 1 =
          (ratVar 0 + ratVar 2 ^ 2) / ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          inv_mul_eq_div]
      have h2 : ((initialSeed lampeExchangeMatrix).mutateWord [1]).x 2 = ratVar 2 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      rw [h0, h1, h2]; field_simp; ring
    | 2 =>
      have h0 : ((initialSeed lampeExchangeMatrix).mutateWord [2]).x 0 = ratVar 0 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h1 : ((initialSeed lampeExchangeMatrix).mutateWord [2]).x 1 = ratVar 1 := by
        simp [TauCeti.ClusterSeed.mutate_x_of_ne]
      have h2 : ((initialSeed lampeExchangeMatrix).mutateWord [2]).x 2 =
          (ratVar 0 + ratVar 1 ^ 2) / ratVar 2 := by
        simp [TauCeti.ClusterSeed.mutate_x_same, TauCeti.clusterExchangeBinomial_def,
          TauCeti.clusterPosMonomial_def, TauCeti.clusterNegMonomial_def, Fin.prod_univ_three,
          inv_mul_eq_div]
        ring
      rw [h0, h1, h2]; field_simp; ring
  · have hdecomp : lampeRatInvariant =
        ratVar 0 * (ratVar 1)⁻¹ ^ 2 * (ratVar 2)⁻¹ ^ 2 +
          ratVar 1 ^ 2 * (ratVar 0)⁻¹ * (ratVar 2)⁻¹ ^ 2 +
          ratVar 2 ^ 2 * (ratVar 0)⁻¹ * (ratVar 1)⁻¹ ^ 2 +
          2 * (ratVar 2)⁻¹ ^ 2 + 2 * (ratVar 1)⁻¹ ^ 2 := by
      rw [lampeRatInvariant]; field_simp
    rw [hdecomp]
    have hx0m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 0
    have hx1m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 1
    have hx2m := TauCeti.mem_seedLaurentSubalgebra_self (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 2
    have hi0 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 0
    have hi1 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 1
    have hi2 := TauCeti.inv_mem_seedLaurentSubalgebra (R := ℚ)
      (initialSeed lampeExchangeMatrix).x 2
    have h2m : (2 : RatFun 3) ∈
        TauCeti.seedLaurentSubalgebra ℚ (initialSeed lampeExchangeMatrix).x := by
      simp
    exact add_mem (add_mem (add_mem (add_mem
      (mul_mem (mul_mem hx0m (pow_mem hi1 2)) (pow_mem hi2 2))
      (mul_mem (mul_mem (pow_mem hx1m 2) hi0) (pow_mem hi2 2)))
      (mul_mem (mul_mem (pow_mem hx2m 2) hi0) (pow_mem hi1 2)))
      (mul_mem h2m (pow_mem hi2 2)))
      (mul_mem h2m (pow_mem hi1 2))

end ConcreteInvariants

end Papers.arxiv_2501_09435
