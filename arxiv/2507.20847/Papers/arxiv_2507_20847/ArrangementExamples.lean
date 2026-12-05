/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaithra P, Shushma Rani, R. Venkatesh,
   "Marked multi-colorings and marked chromatic polynomials of hypergraphs and subspace
   arrangements", arXiv:2507.20847 (v2), https://arxiv.org/abs/2507.20847. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2507_20847.ArrangementColoring
public import Papers.arxiv_2507_20847.DefsArrangement
public import Papers.arxiv_2507_20847.DefsHypergraph
public import Papers.arxiv_2507_20847.DefsSeries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Additive-Combinatorics and Clan Arrangement Examples for `arXiv:2507.20847v2`

Formalization of the explicit subspace-arrangement examples in Sections 1 and 6 of
`arXiv:2507.20847v2` on standard Lean axioms:

1. **Sum hyperplane arrangement and Cauchy–Davenport bounds**:
   `sumHyperplaneMat`, `add3Mat`, `markedArrColoringCount_sumHyperplane_eq_card_disjoint`,
   `finsetSum_card_bounds`, `finsetSum_card_bounds_min`, `sumsetFiberCount`,
   `markedArrColoringCount_sumHyperplane_eq_sum`, and `markedArrColoringCount_sumHyperplane_le`.
2. **Explicit `m = (2, 2, m₃)` formula for `x + y = z`**:
   `card_sumset_two_two_eq_three`, `card_sumset_two_two_eq_four`,
   `markedArrColoringCount_add3_two_two`, and `markedArrChromaticPoly_add3_two_two`.
3. **Clan and `S`-marked clan subspace arrangement examples**:
   `clanEx1Mat` (`x₁ - x₂ + x₃ - x₄ = 0`, `m = (2, 2, 1, 2)`, dimension `7`, `11` subspaces),
   `clanEx2Mat` (`x₁ + x₂ + x₃ + x₄ = 0, x₁ = x₃`, `m = (2, 0, 1, 0)`, dimension `3`, `3`
   subspaces), `MarkedClanArrIdx`, `markedClanArrMatrices`, `markedClanArrMatrices_ne_zero`,
   `mem_intMatrixSubspace_markedClanArrMatrices_inl_iff`,
   `mem_intMatrixSubspace_markedClanArrMatrices_inr_iff`,
   `card_markedClanArrIdx_clanEx1_empty` (`S = ∅`, `8` subspaces),
   `card_markedClanArrIdx_clanEx1_univ` (`S = [4]`, `11` subspaces), and
   `card_markedClanArrIdx_clanEx2` (`S = {1, 3}`, `3` subspaces).

## Source correspondence

- `main-myversionupdatedoct26.tex` (`arXiv:2507.20847v2`): Section 1
  (lines 302–312) and Section 6 (Example `numberthyexample` lines 1506–1526, clan definition and
  examples lines 1533–1583).
-/

public section

namespace Papers.arxiv_2507_20847

open scoped Finset Polynomial Pointwise
open HyperplaneArrangement MvPowerSeries

/-! ### Shared Helpers -/

/-- Polynomial identity for `markedArrChromaticPoly` from evaluation on all large primes. -/
theorem markedArrChromaticPoly_eq_of_forall_prime_eval_eq {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} (hne : ∀ s : Fin p, (M s).2 ≠ 0)
    (S : Finset (Fin n)) (m : Fin n → ℕ) {P : Polynomial ℚ} {N₀ : ℕ}
    (hP : ∀ (q : ℕ) [Fact q.Prime], N₀ ≤ q →
      (markedArrColoringCount (ZMod q) M S m : ℚ) = P.eval (q : ℚ)) :
    markedArrChromaticPoly M S m = P := by
  obtain ⟨P₀, hP₀⟩ :=
    exists_threshold_markedArrColoringCount_eq_eval_markedArrChromaticPoly.{0} hne S m
  let K₀ := max N₀ P₀
  let S_inf : Set ℕ := {q : ℕ | q.Prime ∧ K₀ ≤ q}
  have hS_inf : S_inf.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ by
    obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max K₀ (B + 1))
    have hq_le : q ≤ B := hB ⟨hq_prime, le_trans (le_max_left K₀ (B + 1)) hq_ge⟩
    have hB_lt : B + 1 ≤ q := le_trans (le_max_right K₀ (B + 1)) hq_ge
    omega
  refine Polynomial.eq_of_infinite_eval_eq _ P
    ((hS_inf.image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨q, ⟨hq_prime, hqK⟩, rfl⟩
  have _ : Fact q.Prime := ⟨hq_prime⟩
  have hch : P₀ ≤ ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]; exact le_trans (le_max_right N₀ P₀) hqK
  have h1 := hP₀ (ZMod q) hch
  rw [ZMod.card] at h1
  exact h1.symm.trans (hP q (le_trans (le_max_left N₀ P₀) hqK))

/-! ### 1. Sum Hyperplane Arrangement and Cauchy–Davenport Bounds -/

section SumHyperplaneArrangement

/-- Integer defining matrix for the single hyperplane `x₀ + ... + x_{n-1} = x_n` in `ℝ^{n+1}`. -/
def sumHyperplaneMat (n : ℕ) : Fin 1 → Σ r : ℕ, Matrix (Fin r) (Fin (n + 1)) ℤ :=
  fun _ ↦ ⟨1, Matrix.of fun _ j ↦ if j = Fin.last n then -1 else 1⟩

lemma sumHyperplaneMat_def (n : ℕ) :
    sumHyperplaneMat n =
      fun _ ↦ ⟨1, Matrix.of fun _ j ↦ if j = Fin.last n then -1 else 1⟩ := by
  rfl

theorem sumHyperplaneMat_ne_zero (n : ℕ) (s : Fin 1) : (sumHyperplaneMat n s).2 ≠ 0 := by
  rw [sumHyperplaneMat_def]
  intro h0
  have hval := congrFun (congrFun h0 0) (Fin.last n)
  simp at hval

theorem mem_intMatrixSubspace_sumHyperplaneMat_iff (K : Type*) [CommRing K] {n : ℕ}
    (v : Fin (n + 1) → K) :
    v ∈ intMatrixSubspace K (sumHyperplaneMat n 0).2 ↔
      v (Fin.last n) = ∑ i : Fin n, v i.castSucc := by
  rw [sumHyperplaneMat_def, mem_intMatrixSubspace_iff_forall]
  dsimp only
  rw [Fin.forall_fin_one, Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n,
      ((Matrix.of (fun (_ : Fin 1) (j : Fin (n + 1)) ↦
        if j = Fin.last n then (-1 : ℤ) else 1) 0 i.castSucc : ℤ) : K) * v i.castSucc =
      v i.castSucc := fun i ↦ by
    simp [Fin.castSucc_ne_last]
  simp_rw [hcast]
  simp only [Matrix.of_apply, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
  rw [add_neg_eq_zero, eq_comm]

theorem subspaceSupp_sumHyperplaneMat (n : ℕ) :
    subspaceSupp (intMatrixSubspace ℝ (sumHyperplaneMat n 0).2) = Finset.univ := by
  rw [sumHyperplaneMat_def]
  ext j
  simp only [mem_subspaceSupp_intMatrixSubspace_iff, Finset.mem_univ, iff_true]
  refine ⟨0, ?_⟩
  simp only [Matrix.of_apply]
  split_ifs <;> decide

/-- The additive hyperplane `x₀ + x₁ = x₂` in `ℝ³`. -/
abbrev add3Mat : Fin 1 → Σ r : ℕ, Matrix (Fin r) (Fin 3) ℤ := sumHyperplaneMat 2

private lemma mem_finset_sum_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] :
    ∀ {n : ℕ} (A : Fin n → Finset G) (x : G),
      x ∈ ∑ i : Fin n, A i ↔ ∃ f : Fin n → G, (∀ i, f i ∈ A i) ∧ ∑ i, f i = x
  | 0, A, x => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero]
    exact ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hx.symm⟩, fun ⟨_, _, hf⟩ ↦ hf.symm⟩
  | n + 1, A, x => by
    rw [Fin.sum_univ_castSucc, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (mem_finset_sum_iff (fun i : Fin n ↦ A i.castSucc) y).mp hy
      refine ⟨Fin.snoc (α := fun _ ↦ G) f z, fun i ↦ ?_, by simp [Fin.sum_univ_castSucc]⟩
      exact Fin.lastCases (by simpa using hz) (fun j ↦ by simpa using hf j) i
    · rintro ⟨f, hf, rfl⟩
      exact ⟨∑ i : Fin n, f i.castSucc,
        (mem_finset_sum_iff (fun i : Fin n ↦ A i.castSucc) _).mpr
          ⟨fun i ↦ f i.castSucc, fun i ↦ hf i.castSucc, rfl⟩,
        f (Fin.last n), hf (Fin.last n), (Fin.sum_univ_castSucc f).symm⟩

/-- Characterization of unmarked `ZMod q`-colorings of `sumHyperplaneMat n` as tuples of
subsets with `A_n` disjoint from `A₀ + ... + A_{n-1}`. -/
theorem markedArrColoringCount_sumHyperplane_eq_card_disjoint {n : ℕ} (q : ℕ)
    {m : Fin (n + 1) → ℕ} (hm : ∀ i : Fin n, 1 ≤ m i.castSucc) :
    markedArrColoringCount (ZMod q) (sumHyperplaneMat n) ∅ m =
      Nat.card {A : Fin (n + 1) → Finset (ZMod q) //
        (∀ i, (A i).card = m i) ∧ Disjoint (∑ i : Fin n, A i.castSucc) (A (Fin.last n))} := by
  classical
  have hiff : ∀ A : Fin (n + 1) → Finset (ZMod q),
      IsMarkedArrColoring (ZMod q) (sumHyperplaneMat n) ∅ m (fun i ↦ (A i).val) ↔
        (∀ i, (A i).card = m i) ∧ Disjoint (∑ i : Fin n, A i.castSucc) (A (Fin.last n)) := by
    intro A
    rw [isMarkedArrColoring_iff]
    simp only [Finset.notMem_empty, not_false_eq_true, forall_const, Finset.nodup, true_and,
      Finset.card_def]
    refine and_congr_right fun hcard ↦ ?_
    by_cases hlast : m (Fin.last n) = 0
    · have hA0 : A (Fin.last n) = ∅ :=
        Finset.card_eq_zero.mp ((hcard (Fin.last n)).trans hlast)
      have hnsub : ¬ subspaceSupp (intMatrixSubspace ℝ (sumHyperplaneMat n 0).2) ⊆ supp m := by
        rw [subspaceSupp_sumHyperplaneMat]
        intro hsub
        exact (mem_supp_iff.mp (hsub (Finset.mem_univ (Fin.last n)))) hlast
      simp only [hA0, Finset.disjoint_empty_right, iff_true]
      intro s hs; rw [Fin.eq_zero s] at hs; exact (hnsub hs).elim
    · have hsupp : supp m = Finset.univ := by
        ext j; simp only [mem_supp_iff, Finset.mem_univ, iff_true]
        exact Fin.lastCases hlast (fun i ↦ Nat.ne_of_gt (hm i)) j
      rw [Fin.forall_fin_one, subspaceSupp_sumHyperplaneMat, hsupp]
      simp only [Finset.Subset.refl, forall_true_left, Finset.mem_univ, Finset.mem_val,
        mem_intMatrixSubspace_sumHyperplaneMat_iff, Finset.disjoint_left]
      constructor
      · intro hnot x hx_sum hx_last
        obtain ⟨f, hf, rfl⟩ := (mem_finset_sum_iff (fun i : Fin n ↦ A i.castSucc) x).mp hx_sum
        refine hnot ⟨Fin.snoc (α := fun _ ↦ ZMod q) f (∑ i : Fin n, f i), fun j ↦ ?_, by simp⟩
        exact Fin.lastCases (by simpa using hx_last) (fun i ↦ by simpa using hf i) j
      · rintro hdisj ⟨x, hx, hx_eq⟩
        exact hdisj ((mem_finset_sum_iff (fun i : Fin n ↦ A i.castSucc) _).mpr
          ⟨fun i ↦ x i.castSucc, fun i ↦ hx i.castSucc, hx_eq.symm⟩) (hx (Fin.last n))
  let e : {C : Fin (n + 1) → Multiset (ZMod q) //
        IsMarkedArrColoring (ZMod q) (sumHyperplaneMat n) ∅ m C} ≃
      {A : Fin (n + 1) → Finset (ZMod q) //
        (∀ i, (A i).card = m i) ∧ Disjoint (∑ i : Fin n, A i.castSucc) (A (Fin.last n))} :=
    { toFun := fun C ↦
        ⟨fun i ↦ ⟨C.1 i, (isMarkedArrColoring_iff.mp C.2).1 i (Finset.notMem_empty i)⟩,
          (hiff _).mp C.2⟩
      invFun := fun A ↦ ⟨fun i ↦ (A.1 i).val, (hiff A.1).mpr A.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [markedArrColoringCount_def, Nat.card_congr e]

private lemma sum_sub_add_one_le_prod :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (m : Fin n → ℕ), (∀ i, 1 ≤ m i) →
      ∑ i : Fin n, m i - n + 1 ≤ ∏ i : Fin n, m i
  | 0, hn, _, _ => by omega
  | 1, _, m, hm => by have := hm 0; simp; omega
  | k + 2, _, m, hm => by
    have ih := sum_sub_add_one_le_prod (n := k + 1) (by omega)
      (fun i : Fin (k + 1) ↦ m i.castSucc) (fun i ↦ hm i.castSucc)
    have hsum_ge : k + 1 ≤ ∑ i : Fin (k + 1), m i.castSucc :=
      le_trans (by simp) (Finset.sum_le_sum fun i _ ↦ hm i.castSucc)
    have hprod_ge : 1 ≤ ∏ i : Fin (k + 1), m i.castSucc :=
      Finset.one_le_prod fun i _ ↦ hm i.castSucc
    have hlast : 1 ≤ m (Fin.last (k + 1)) := hm (Fin.last (k + 1))
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hprod_ge
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hlast
    have hstep : (∑ i : Fin (k + 1), m i.castSucc) + m (Fin.last (k + 1)) - (k + 2) + 1 ≤
        (∏ i : Fin (k + 1), m i.castSucc) + m (Fin.last (k + 1)) - 1 := by omega
    refine hstep.trans ?_
    rw [ha, hb, show 1 + a + (1 + b) - 1 = 1 + a + b by omega]
    nlinarith

/-- Iterated Cauchy–Davenport lower bound and product upper bound for iterated sumsets in
`ZMod q` with `q` prime. -/
theorem finsetSum_card_bounds {n q : ℕ} [Fact q.Prime] (hn : 1 ≤ n)
    {m : Fin n → ℕ} (hm : ∀ i, 1 ≤ m i) {A : Fin n → Finset (ZMod q)}
    (hA : ∀ i, (A i).card = m i) (hq : ∑ i : Fin n, m i - n + 1 ≤ q) :
    ∑ i : Fin n, m i - n + 1 ≤ (∑ i : Fin n, A i).card ∧
      (∑ i : Fin n, A i).card ≤ ∏ i : Fin n, m i := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have := hm 0
      simp [hA 0]
      omega
    | succ k' =>
      have hsum_prev_ge : k' + 1 ≤ ∑ i : Fin (k' + 1), m i.castSucc :=
        le_trans (by simp) (Finset.sum_le_sum fun i _ ↦ hm i.castSucc)
      have hlast : 1 ≤ m (Fin.last (k' + 1)) := hm (Fin.last (k' + 1))
      have hq_prev : ∑ i : Fin (k' + 1), m i.castSucc - (k' + 1) + 1 ≤ q := by
        rw [Fin.sum_univ_castSucc] at hq; omega
      obtain ⟨hlo, hhi⟩ := ih (by omega) (fun i ↦ hm i.castSucc) (fun i ↦ hA i.castSucc) hq_prev
      set S : Finset (ZMod q) := ∑ i : Fin (k' + 1), A i.castSucc
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hB_ne : (A (Fin.last (k' + 1))).Nonempty := Finset.card_pos.mp (by rw [hA]; omega)
      have hcd := ZMod.cauchy_davenport (Fact.out : q.Prime) hS_ne hB_ne
      rw [Fin.sum_univ_castSucc (f := m), Fin.sum_univ_castSucc (f := A), Fin.prod_univ_castSucc]
      refine ⟨?_, ?_⟩
      · have hle_min : (∑ i : Fin (k' + 1), m i.castSucc + m (Fin.last (k' + 1))) -
            (k' + 1 + 1) + 1 ≤ min q (S.card + (A (Fin.last (k' + 1))).card - 1) := by
          rw [le_min_iff, hA]
          exact ⟨by simpa [Fin.sum_univ_castSucc] using hq, by omega⟩
        exact hle_min.trans hcd
      · calc
          (S + A (Fin.last (k' + 1))).card ≤ S.card * (A (Fin.last (k' + 1))).card :=
            Finset.card_add_le
          _ ≤ (∏ i : Fin (k' + 1), m i.castSucc) * m (Fin.last (k' + 1)) := by
            rw [hA]; exact Nat.mul_le_mul_right _ hhi

/-- General iterated Cauchy–Davenport lower bound `min q (∑ i, m i - n + 1)` and product upper
bound for iterated sumsets in `ZMod q` with `q` prime, without a threshold hypothesis on `q`. -/
theorem finsetSum_card_bounds_min {n q : ℕ} [Fact q.Prime] (hn : 1 ≤ n)
    {m : Fin n → ℕ} (hm : ∀ i, 1 ≤ m i) {A : Fin n → Finset (ZMod q)}
    (hA : ∀ i, (A i).card = m i) :
    min q (∑ i : Fin n, m i - n + 1) ≤ (∑ i : Fin n, A i).card ∧
      (∑ i : Fin n, A i).card ≤ ∏ i : Fin n, m i := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have := hm 0
      simp [hA 0]
      omega
    | succ k' =>
      have hsum_prev_ge : k' + 1 ≤ ∑ i : Fin (k' + 1), m i.castSucc :=
        le_trans (by simp) (Finset.sum_le_sum fun i _ ↦ hm i.castSucc)
      have hlast : 1 ≤ m (Fin.last (k' + 1)) := hm (Fin.last (k' + 1))
      have hq_pos : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
      obtain ⟨hlo, hhi⟩ := ih (by omega) (fun i ↦ hm i.castSucc) (fun i ↦ hA i.castSucc)
      set S : Finset (ZMod q) := ∑ i : Fin (k' + 1), A i.castSucc
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hB_ne : (A (Fin.last (k' + 1))).Nonempty := Finset.card_pos.mp (by rw [hA]; omega)
      have hcd := ZMod.cauchy_davenport (Fact.out : q.Prime) hS_ne hB_ne
      rw [Fin.sum_univ_castSucc (f := m), Fin.sum_univ_castSucc (f := A), Fin.prod_univ_castSucc]
      refine ⟨?_, ?_⟩
      · have hle_min : min q ((∑ i : Fin (k' + 1), m i.castSucc + m (Fin.last (k' + 1))) -
            (k' + 1 + 1) + 1) ≤ min q (S.card + (A (Fin.last (k' + 1))).card - 1) := by
          rw [hA]
          omega
        exact hle_min.trans hcd
      · calc
          (S + A (Fin.last (k' + 1))).card ≤ S.card * (A (Fin.last (k' + 1))).card :=
            Finset.card_add_le
          _ ≤ (∏ i : Fin (k' + 1), m i.castSucc) * m (Fin.last (k' + 1)) := by
            rw [hA]; exact Nat.mul_le_mul_right _ hhi

/-- Fiber count `α_C(q)`: number of tuples `(A₀, ..., A_{n-1})` of subsets of `ZMod q` with
`(A i).card = m i` and `∑ i, A i = C`. -/
noncomputable def sumsetFiberCount {n : ℕ} (q : ℕ) (m : Fin n → ℕ)
    (C : Finset (ZMod q)) : ℕ :=
  Nat.card {A : Fin n → Finset (ZMod q) // (∀ i, (A i).card = m i) ∧ ∑ i : Fin n, A i = C}

lemma sumsetFiberCount_def {n : ℕ} (q : ℕ) (m : Fin n → ℕ) (C : Finset (ZMod q)) :
    sumsetFiberCount q m C =
      Nat.card {A : Fin n → Finset (ZMod q) //
        (∀ i, (A i).card = m i) ∧ ∑ i : Fin n, A i = C} := by
  rfl

private lemma sumsetFiberCount_eq_card_filter {n q : ℕ} [NeZero q] (m : Fin n → ℕ)
    (C : Finset (ZMod q)) :
    sumsetFiberCount q m C =
      ((Fintype.piFinset fun i : Fin n ↦
        (Finset.univ : Finset (ZMod q)).powersetCard (m i)).filter
          fun B ↦ ∑ i : Fin n, B i = C).card := by
  classical
  rw [sumsetFiberCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun ⟨B, hBc, hBs⟩ ↦
        ⟨B, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hBc i⟩, hBs⟩⟩
      invFun := fun ⟨B, hB⟩ ↦
        have h' := Finset.mem_filter.mp hB
        ⟨B, fun i ↦ (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp h'.1 i)).2, h'.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact Cauchy–Davenport fiber decomposition for the sum hyperplane arrangement
`x₀ + ... + x_{n-1} = x_n`. -/
theorem markedArrColoringCount_sumHyperplane_eq_sum {n q : ℕ} [Fact q.Prime] (hn : 1 ≤ n)
    {m : Fin (n + 1) → ℕ} (hm : ∀ i : Fin n, 1 ≤ m i.castSucc)
    (hq : ∑ i : Fin n, m i.castSucc - n + 1 ≤ q) :
    let L := ∑ i : Fin n, m i.castSucc - n + 1
    let M := (∏ i : Fin n, m i.castSucc) - L
    markedArrColoringCount (ZMod q) (sumHyperplaneMat n) ∅ m =
      ∑ r ∈ Finset.range (M + 1),
        ∑ C ∈ (Finset.univ : Finset (ZMod q)).powersetCard (L + r),
          sumsetFiberCount q (fun i ↦ m i.castSucc) C *
            (q - (L + r)).choose (m (Fin.last n)) := by
  classical
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro L M
  rw [markedArrColoringCount_sumHyperplane_eq_card_disjoint q hm]
  let T := Fintype.piFinset fun i : Fin n ↦
    (Finset.univ : Finset (ZMod q)).powersetCard (m i.castSucc)
  let Pairs := T.sigma fun B ↦ (Finset.univ \ ∑ i : Fin n, B i).powersetCard (m (Fin.last n))
  let ePairs : {A : Fin (n + 1) → Finset (ZMod q) //
        (∀ i, (A i).card = m i) ∧ Disjoint (∑ i : Fin n, A i.castSucc) (A (Fin.last n))} ≃
      ↥Pairs :=
    { toFun := fun ⟨A, hc, hd⟩ ↦
        ⟨⟨fun i ↦ A i.castSucc, A (Fin.last n)⟩, Finset.mem_sigma.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc i.castSucc⟩,
          Finset.mem_powersetCard.mpr
            ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_right.mp hd hx⟩,
            hc (Fin.last n)⟩⟩⟩
      invFun := fun ⟨⟨B, D⟩, hBD⟩ ↦
        have h' := Finset.mem_sigma.mp hBD
        have hB := Fintype.mem_piFinset.mp h'.1
        have hD := Finset.mem_powersetCard.mp h'.2
        ⟨Fin.snoc (α := fun _ ↦ Finset (ZMod q)) B D,
          fun i ↦ Fin.lastCases (by simpa using hD.2)
            (fun j ↦ by simpa using (Finset.mem_powersetCard.mp (hB j)).2) i,
          by
            have hsn : ∑ i : Fin n, Fin.snoc (α := fun _ ↦ Finset (ZMod q)) B D i.castSucc =
                ∑ i : Fin n, B i := by simp
            rw [hsn, Fin.snoc_last]
            exact Finset.disjoint_right.mpr fun x hx ↦ (Finset.mem_sdiff.mp (hD.1 hx)).2⟩
      left_inv := fun ⟨A, _, _⟩ ↦ Subtype.ext <| funext fun i ↦
        Fin.lastCases (by simp) (fun j ↦ by simp) i
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Sigma.ext (funext fun _ ↦ by simp) (by simp)) }
  have hcount : Nat.card {A : Fin (n + 1) → Finset (ZMod q) //
        (∀ i, (A i).card = m i) ∧ Disjoint (∑ i : Fin n, A i.castSucc) (A (Fin.last n))} =
      ∑ B ∈ T, (q - (∑ i : Fin n, B i).card).choose (m (Fin.last n)) := by
    rw [Nat.card_congr ePairs, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sigma]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card]
  rw [hcount]
  have hLM : L ≤ ∏ i : Fin n, m i.castSucc :=
    sum_sub_add_one_le_prod hn (fun i ↦ m i.castSucc) hm
  have hmaps_r : ∀ B ∈ T, (∑ i : Fin n, B i).card - L ∈ Finset.range (M + 1) := fun B hB ↦ by
    have hBc : ∀ i : Fin n, (B i).card = m i.castSucc := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
    have hbnd := finsetSum_card_bounds hn hm hBc hq
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let Tr := T.filter fun B ↦ (∑ i : Fin n, B i).card - L = r
  have hmaps_C : ∀ B ∈ Tr, ∑ i : Fin n, B i ∈
      (Finset.univ : Finset (ZMod q)).powersetCard (L + r) := fun B hB ↦ by
    have hB' := Finset.mem_filter.mp hB
    have hBc : ∀ i : Fin n, (B i).card = m i.castSucc := fun i ↦
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hB'.1 i)).2
    have hlo : L ≤ (∑ i : Fin n, B i).card := (finsetSum_card_bounds hn hm hBc hq).1
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_C]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hCcard : C.card = L + r := (Finset.mem_powersetCard.mp hC).2
  have hfilt : Tr.filter (fun B ↦ ∑ i : Fin n, B i = C) =
      T.filter (fun B ↦ ∑ i : Fin n, B i = C) := by
    ext B
    simp only [Tr, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hBT, hBC⟩ ↦ ⟨⟨hBT, by rw [hBC, hCcard]; omega⟩, hBC⟩⟩
  rw [hfilt]
  calc
    ∑ B ∈ T.filter (fun B ↦ ∑ i : Fin n, B i = C),
        (q - (∑ i : Fin n, B i).card).choose (m (Fin.last n))
      = ∑ _B ∈ T.filter (fun B ↦ ∑ i : Fin n, B i = C),
          (q - (L + r)).choose (m (Fin.last n)) := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [(Finset.mem_filter.mp hB).2, hCcard]
    _ = sumsetFiberCount q (fun i ↦ m i.castSucc) C * (q - (L + r)).choose (m (Fin.last n)) := by
        rw [Finset.sum_const, smul_eq_mul, sumsetFiberCount_eq_card_filter]

/-- Overcounting upper bound for the sum hyperplane arrangement `x₀ + ... + x_{n-1} = x_n`. -/
theorem markedArrColoringCount_sumHyperplane_le {n q : ℕ} [Fact q.Prime] (hn : 1 ≤ n)
    {m : Fin (n + 1) → ℕ} (hm : ∀ i : Fin n, 1 ≤ m i.castSucc)
    (hq : ∑ i : Fin n, m i.castSucc - n + 1 ≤ q) :
    let L := ∑ i : Fin n, m i.castSucc - n + 1
    let M := (∏ i : Fin n, m i.castSucc) - L
    markedArrColoringCount (ZMod q) (sumHyperplaneMat n) ∅ m ≤
      ∑ r ∈ Finset.range (M + 1),
        (∏ i : Fin n, q.choose (m i.castSucc)) * (q - (L + r)).choose (m (Fin.last n)) := by
  classical
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  intro L M
  rw [markedArrColoringCount_sumHyperplane_eq_sum hn hm hq]
  let T := Fintype.piFinset fun i : Fin n ↦
    (Finset.univ : Finset (ZMod q)).powersetCard (m i.castSucc)
  have hTcard : T.card = ∏ i : Fin n, q.choose (m i.castSucc) := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  simp_rw [sumsetFiberCount_eq_card_filter]
  have hsum : ∑ C ∈ (Finset.univ : Finset (ZMod q)).powersetCard (L + r),
      (T.filter fun B ↦ ∑ i : Fin n, B i = C).card =
      (T.filter fun B ↦ ∑ i : Fin n, B i ∈
        (Finset.univ : Finset (ZMod q)).powersetCard (L + r)).card := by
    simp_rw [Finset.card_eq_sum_ones]
    have hmaps : ∀ B ∈ T.filter (fun B ↦ ∑ i : Fin n, B i ∈
        (Finset.univ : Finset (ZMod q)).powersetCard (L + r)),
        ∑ i : Fin n, B i ∈ (Finset.univ : Finset (ZMod q)).powersetCard (L + r) :=
      fun _ hB ↦ (Finset.mem_filter.mp hB).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    congr 1
    ext B
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hC⟩, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩⟩
  rw [hsum, ← hTcard]
  exact Finset.card_filter_le _ _

end SumHyperplaneArrangement

/-! ### 2. Explicit `m = (2, 2, m₃)` Formula for `x₀ + x₁ = x₂` -/

section Add3TwoTwoFormula

private lemma two_ne_zero_zmod {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h)
  omega

private lemma card_pair_add_pair_eq_three_iff {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    {a₁ a₂ b₁ b₂ : ZMod q} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (({a₁, a₂} : Finset (ZMod q)) + {b₁, b₂}).card = 3 ↔
      a₂ - a₁ = b₂ - b₁ ∨ a₂ - a₁ = b₁ - b₂ := by
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq3
  have hset : ({a₁, a₂} : Finset (ZMod q)) + {b₁, b₂} =
      {a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} := by
    ext x
    simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨a₁, Or.inl rfl, b₁, Or.inl rfl, rfl⟩
      · exact ⟨a₁, Or.inl rfl, b₂, Or.inr rfl, rfl⟩
      · exact ⟨a₂, Or.inr rfl, b₁, Or.inl rfl, rfl⟩
      · exact ⟨a₂, Or.inr rfl, b₂, Or.inr rfl, rfl⟩
  rw [hset]
  have h12 : a₁ + b₁ ≠ a₁ + b₂ := fun h ↦ hb (add_left_cancel h)
  have h13 : a₁ + b₁ ≠ a₂ + b₁ := fun h ↦ ha (add_right_cancel h)
  have h24 : a₁ + b₂ ≠ a₂ + b₂ := fun h ↦ ha (add_right_cancel h)
  have h34 : a₂ + b₁ ≠ a₂ + b₂ := fun h ↦ hb (add_left_cancel h)
  have hnotboth : ¬ (a₁ + b₁ = a₂ + b₂ ∧ a₁ + b₂ = a₂ + b₁) := by
    rintro ⟨h14, h23⟩
    have hdiff : (2 : ZMod q) * (a₁ - a₂) = 0 := by linear_combination h14 + h23
    exact ha (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2))
  have heq1 : a₁ + b₂ = a₂ + b₁ ↔ a₂ - a₁ = b₂ - b₁ :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  have heq2 : a₁ + b₁ = a₂ + b₂ ↔ a₂ - a₁ = b₁ - b₂ :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  by_cases h14 : a₁ + b₁ = a₂ + b₂
  · have h23 : a₁ + b₂ ≠ a₂ + b₁ := fun h ↦ hnotboth ⟨h14, h⟩
    have hcard : ({a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} : Finset (ZMod q)).card = 3 := by
      rw [Finset.card_insert_of_mem (by simp [h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    exact ⟨fun _ ↦ Or.inr (heq2.mp h14), fun _ ↦ hcard⟩
  · by_cases h23 : a₁ + b₂ = a₂ + b₁
    · have hcard : ({a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} : Finset (ZMod q)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_mem (by simp [h23]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
      exact ⟨fun _ ↦ Or.inl (heq1.mp h23), fun _ ↦ hcard⟩
    · have hcard : ({a₁ + b₁, a₁ + b₂, a₂ + b₁, a₂ + b₂} : Finset (ZMod q)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
      rw [hcard, ← heq1, ← heq2]
      simp [h23, h14]

private lemma card_fiber_sumset_three {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q)
    {A : Finset (ZMod q)} (hA : A.card = 2) :
    (Finset.univ.filter fun B : Finset (ZMod q) ↦ B.card = 2 ∧ (A + B).card = 3).card = q := by
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have h2 : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq3
  obtain ⟨a₁, a₂, ha, rfl⟩ := Finset.card_eq_two.mp hA
  let d : ZMod q := a₂ - a₁
  have hd : d ≠ 0 := sub_ne_zero.mpr ha.symm
  let f : ZMod q → Finset (ZMod q) := fun b ↦ {b, b + d}
  have hf_inj : Function.Injective f := by
    intro b b' hbb'
    dsimp only [f] at hbb'
    have hmem : b ∈ ({b', b' + d} : Finset (ZMod q)) := hbb' ▸ Finset.mem_insert_self b _
    rcases Finset.mem_insert.mp hmem with rfl | h1
    · rfl
    · have hb : b = b' + d := Finset.mem_singleton.mp h1
      have hmem2 : b' ∈ ({b, b + d} : Finset (ZMod q)) := hbb'.symm ▸ Finset.mem_insert_self b' _
      rcases Finset.mem_insert.mp hmem2 with h2' | h2'
      · exact h2'.symm
      · have hb' : b' = b + d := Finset.mem_singleton.mp h2'
        have h2d : (2 : ZMod q) * d = 0 := by linear_combination -hb - hb'
        exact absurd ((mul_eq_zero.mp h2d).resolve_left h2) hd
  have himg : Finset.univ.image f =
      Finset.univ.filter (fun B : Finset (ZMod q) ↦
        B.card = 2 ∧ (({a₁, a₂} : Finset (ZMod q)) + B).card = 3) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro B hB
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      have hne : b ≠ b + d := fun h ↦ hd (by linear_combination -h)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hne, ?_⟩
      rw [card_pair_add_pair_eq_three_iff hq3 ha hne]
      exact Or.inl (by ring)
    · intro B hB
      obtain ⟨_, hBc, hB3⟩ := Finset.mem_filter.mp hB
      obtain ⟨b₁, b₂, hb, rfl⟩ := Finset.card_eq_two.mp hBc
      rw [card_pair_add_pair_eq_three_iff hq3 ha hb] at hB3
      rcases hB3 with h1 | h2
      · refine Finset.mem_image.mpr ⟨b₁, Finset.mem_univ _, ?_⟩
        have hb2 : b₁ + d = b₂ := by dsimp only [d]; linear_combination h1
        simp [f, hb2]
      · refine Finset.mem_image.mpr ⟨b₂, Finset.mem_univ _, ?_⟩
        have hb1 : b₂ + d = b₁ := by dsimp only [d]; linear_combination h2
        rw [Finset.pair_comm]; simp [f, hb1]
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, ZMod.card]

/-- Count `N₃ = q²(q - 1) / 2` of pairs `(A, B)` of `2`-subsets of `ZMod q` with `|A + B| = 3`
for an odd prime `q`. -/
theorem card_sumset_two_two_eq_three {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) :
    (Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
      p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = 3).card = q ^ 2 * (q - 1) / 2 := by
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let S3 := Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
    p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = 3
  have hmaps : ∀ p ∈ S3, p.1 ∈ (Finset.univ : Finset (ZMod q)).powersetCard 2 := fun p hp ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2.1⟩
  calc
    S3.card = ∑ _p ∈ S3, 1 := by simp
    _ = ∑ A ∈ (Finset.univ : Finset (ZMod q)).powersetCard 2,
          (S3.filter fun p ↦ p.1 = A).card := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        simp_rw [Finset.card_eq_sum_ones]
    _ = ∑ _A ∈ (Finset.univ : Finset (ZMod q)).powersetCard 2, q := by
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hA2 : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
        have hfib : (S3.filter fun p ↦ p.1 = A).card =
            (Finset.univ.filter fun B : Finset (ZMod q) ↦ B.card = 2 ∧ (A + B).card = 3).card := by
          refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
            (fun B hB ↦ ?_)
          · have h' := Finset.mem_filter.mp hp
            have h1 := Finset.mem_filter.mp h'.1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.2.1, h'.2 ▸ h1.2.2.2⟩
          · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
          · have h' := Finset.mem_filter.mp hB
            exact ⟨(A, B), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2, h'.2.1, h'.2.2⟩, rfl⟩, rfl⟩
        rw [hfib, card_fiber_sumset_three hq3 hA2]
    _ = q.choose 2 * q := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ = q ^ 2 * (q - 1) / 2 := by
        rw [Nat.choose_two_right, mul_comm,
          ← Nat.mul_div_assoc _ (Nat.even_mul_pred_self q).two_dvd]
        congr 1; ring

/-- Count `N₄ = q²(q - 1)(q - 3) / 4` of pairs `(A, B)` of `2`-subsets of `ZMod q` with
`|A + B| = 4` for an odd prime `q`. -/
theorem card_sumset_two_two_eq_four {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) :
    (Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
      p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = 4).card =
      q ^ 2 * (q - 1) * (q - 3) / 4 := by
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  let S_all := Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
    p.1.card = 2 ∧ p.2.card = 2
  let S3 := Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
    p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = 3
  let S4 := Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
    p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = 4
  have hpart : S_all = S3 ∪ S4 := by
    ext ⟨A, B⟩
    simp only [S_all, S3, S4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hA, hB⟩ ↦ ?_,
      fun h ↦ by rcases h with ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩ <;> exact ⟨hA, hB⟩⟩
    have hcd := ZMod.cauchy_davenport (Fact.out : q.Prime)
      (Finset.card_pos.mp (by omega : 0 < A.card)) (Finset.card_pos.mp (by omega : 0 < B.card))
    have hlo : 3 ≤ (A + B).card := le_trans (by rw [hA, hB]; omega) hcd
    have hhi : (A + B).card ≤ 4 := le_trans Finset.card_add_le (by rw [hA, hB])
    rcases (by omega : (A + B).card = 3 ∨ (A + B).card = 4) with h3 | h4
    · exact Or.inl ⟨hA, hB, h3⟩
    · exact Or.inr ⟨hA, hB, h4⟩
  have hdisj : Disjoint S3 S4 := Finset.disjoint_left.mpr fun p hp3 hp4 ↦ by
    have h3 := (Finset.mem_filter.mp hp3).2.2.2
    have h4 := (Finset.mem_filter.mp hp4).2.2.2
    omega
  have hcard_all : S_all.card = q.choose 2 * q.choose 2 := by
    have hprod : S_all = ((Finset.univ : Finset (ZMod q)).powersetCard 2) ×ˢ
        ((Finset.univ : Finset (ZMod q)).powersetCard 2) := by
      ext ⟨A, B⟩; simp [S_all, Finset.mem_powersetCard]
    rw [hprod, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  have hsum : S3.card + S4.card = q.choose 2 * q.choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hcard_all]
  have h3 : S3.card = q ^ 2 * (q - 1) / 2 := card_sumset_two_two_eq_three hq3
  have hq_odd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h4eq : 4 * S4.card = q ^ 2 * (q - 1) * (q - 3) := by
    have hch : 2 * q.choose 2 = q * (q - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd
    have h2s3 : 2 * S3.card = q ^ 2 * (q - 1) := by
      rw [h3]; exact Nat.mul_div_cancel' (dvd_mul_of_dvd_right (by omega : 2 ∣ q - 1) _)
    have hsq : 4 * (q.choose 2 * q.choose 2) = q ^ 2 * (q - 1) ^ 2 := by
      calc
        4 * (q.choose 2 * q.choose 2) = (2 * q.choose 2) * (2 * q.choose 2) := by ring
        _ = (q * (q - 1)) * (q * (q - 1)) := by rw [hch]
        _ = q ^ 2 * (q - 1) ^ 2 := by ring
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hq3] at hsum h2s3 hsq ⊢
    nlinarith
  rw [← h4eq, Nat.mul_div_right _ (by decide)]

/-- Explicit finite-field counting formula for `x₀ + x₁ = x₂` at `m = (2, 2, m₃)` for every odd
prime `q` and every `m₃ : ℕ`. -/
theorem markedArrColoringCount_add3_two_two {q : ℕ} [Fact q.Prime] (hq3 : 3 ≤ q) (m₃ : ℕ) :
    (markedArrColoringCount (ZMod q) (sumHyperplaneMat 2) ∅ ![2, 2, m₃] : ℚ) =
      (q : ℚ) ^ 2 * (q - 1) / 2 * ((q - 3).choose m₃ : ℚ) +
        (q : ℚ) ^ 2 * (q - 1) * (q - 3) / 4 * ((q - 4).choose m₃ : ℚ) := by
  classical
  have _ : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  have hm : ∀ i : Fin 2, 1 ≤ (![2, 2, m₃] : Fin 3 → ℕ) i.castSucc := fun i ↦ by
    fin_cases i <;> simp
  have hsum_m : ∑ i : Fin 2, (![2, 2, m₃] : Fin 3 → ℕ) i.castSucc = 4 := by
    simp [Fin.sum_univ_two]
  have hprod_m : ∏ i : Fin 2, (![2, 2, m₃] : Fin 3 → ℕ) i.castSucc = 4 := by
    simp [Fin.prod_univ_two]
  have hmain := markedArrColoringCount_sumHyperplane_eq_sum (n := 2) (q := q)
    (m := ![2, 2, m₃]) (by decide) hm (by rw [hsum_m]; omega)
  dsimp only at hmain
  rw [hsum_m, hprod_m] at hmain
  norm_num only at hmain
  rw [show (![2, 2, m₃] : Fin 3 → ℕ) (Fin.last 2) = m₃ from rfl,
    Finset.sum_range_succ, Finset.sum_range_one, ← Finset.sum_mul, ← Finset.sum_mul] at hmain
  simp only [add_zero, show (3 : ℕ) + 1 = 4 from rfl] at hmain
  have hfib : ∀ k : ℕ,
      ∑ C ∈ (Finset.univ : Finset (ZMod q)).powersetCard k,
          sumsetFiberCount q (fun i : Fin 2 ↦ (![2, 2, m₃] : Fin 3 → ℕ) i.castSucc) C =
        (Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
          p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = k).card := by
    intro k
    let S_k := (Finset.univ : Finset (ZMod q)).powersetCard k
    let P_k := Finset.univ.filter fun p : Finset (ZMod q) × Finset (ZMod q) ↦
      p.1.card = 2 ∧ p.2.card = 2 ∧ (p.1 + p.2).card = k
    have hmaps : ∀ p ∈ P_k, p.1 + p.2 ∈ S_k := fun p hp ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hp).2.2.2⟩
    calc
      ∑ C ∈ S_k, sumsetFiberCount q (fun i : Fin 2 ↦ (![2, 2, m₃] : Fin 3 → ℕ) i.castSucc) C
        = ∑ C ∈ S_k, (P_k.filter fun p ↦ p.1 + p.2 = C).card := by
          refine Finset.sum_congr rfl fun C hC ↦ ?_
          rw [sumsetFiberCount_eq_card_filter]
          refine Finset.card_bij (fun B _ ↦ (B 0, B 1)) (fun B hB ↦ ?_) (fun B₁ _ B₂ _ h ↦ ?_)
            (fun p hp ↦ ?_)
          · have h' := Finset.mem_filter.mp hB
            have h0 := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp h'.1 0)).2
            have h1 := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp h'.1 1)).2
            have hs : B 0 + B 1 = C := by simpa [Fin.sum_univ_two] using h'.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h0, h1, hs ▸ (Finset.mem_powersetCard.mp hC).2⟩, hs⟩
          · funext i; fin_cases i
            · exact (Prod.mk.inj h).1
            · exact (Prod.mk.inj h).2
          · have h' := Finset.mem_filter.mp hp
            have h1 := Finset.mem_filter.mp h'.1
            refine ⟨![p.1, p.2],
              Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩, rfl⟩
            · fin_cases i
              · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1.2.1⟩
              · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1.2.2.1⟩
            · simpa [Fin.sum_univ_two] using h'.2
      _ = P_k.card := by
          simp_rw [Finset.card_eq_sum_ones]
          exact Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ 1)
  rw [hfib 3, hfib 4, card_sumset_two_two_eq_three hq3, card_sumset_two_two_eq_four hq3] at hmain
  have hq_odd : q % 2 = 1 := by
    rcases (Fact.out : q.Prime).eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hdvd2 : 2 ∣ q ^ 2 * (q - 1) := dvd_mul_of_dvd_right (by omega : 2 ∣ q - 1) _
  have hdvd4 : 4 ∣ q ^ 2 * (q - 1) * (q - 3) := by
    obtain ⟨a, ha⟩ : 2 ∣ q - 1 := by omega
    obtain ⟨b, hb⟩ : 2 ∣ q - 3 := by omega
    exact ⟨q ^ 2 * a * b, by rw [ha, hb]; ring⟩
  rw [hmain]
  push_cast
  rw [Nat.cast_div hdvd2 (by norm_num), Nat.cast_div hdvd4 (by norm_num)]
  push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 3 ≤ q)]
  rfl

/-- Explicit polynomial formula for `markedArrChromaticPoly (sumHyperplaneMat 2) ∅ ![2, 2, m₃]`. -/
theorem markedArrChromaticPoly_add3_two_two (m₃ : ℕ) :
    markedArrChromaticPoly (sumHyperplaneMat 2) ∅ ![2, 2, m₃] =
      ((1 / 2 : ℚ) • (Polynomial.X ^ 2 * (Polynomial.X - 1)) * binomPoly 3 m₃) +
        ((1 / 4 : ℚ) • (Polynomial.X ^ 2 * (Polynomial.X - 1) * (Polynomial.X - 3)) *
          binomPoly 4 m₃) := by
  refine markedArrChromaticPoly_eq_of_forall_prime_eval_eq (sumHyperplaneMat_ne_zero 2) ∅
    ![2, 2, m₃] (N₀ := 5) fun q _ hq5 ↦ ?_
  rw [markedArrColoringCount_add3_two_two (by omega : 3 ≤ q) m₃]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat,
    smul_eq_mul]
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) from rfl, show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl,
    eval_binomPoly_natCast_sub (by omega : 3 ≤ q),
    eval_binomPoly_natCast_sub (by omega : 4 ≤ q)]
  ring

end Add3TwoTwoFormula

/-! ### 3. Section 6 Clan Subspace Arrangement Examples -/

section ClanExamples

private lemma card_fin_lt_pairs (k : ℕ) :
    Fintype.card {q : Fin k × Fin k // q.1 < q.2} = k.choose 2 := by
  let e : {q : Fin k × Fin k // q.1 < q.2} ≃
      ↥((Finset.univ : Finset (Fin k)).powersetCard 2) :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ ↦
        ⟨{a, b}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab.ne⟩⟩
      invFun := fun ⟨s, hs⟩ ↦
        let hne : s.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; decide)
        let a := s.min' hne
        let b := s.max' hne
        have hab : a ≠ b := fun h ↦ by
          have hs1 : s = {a} := Finset.ext fun x ↦
            ⟨fun hx ↦ Finset.mem_singleton.mpr
              (le_antisymm (h ▸ Finset.le_max' s x hx) (Finset.min'_le s x hx)),
            fun hx ↦ Finset.mem_singleton.mp hx ▸ Finset.min'_mem s hne⟩
          have hc := (Finset.mem_powersetCard.mp hs).2
          rw [hs1, Finset.card_singleton] at hc; omega
        ⟨(a, b), lt_of_le_of_ne (Finset.min'_le s b (Finset.max'_mem s hne)) hab⟩
      left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ Subtype.ext <| Prod.ext
        (by simp [min_eq_left hab.le]) (by simp [max_eq_right hab.le])
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| by
        obtain ⟨x, y, hxy, hsxy⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
        subst hsxy
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · simp [min_eq_left hlt.le, max_eq_right hlt.le]
        · simpa [min_eq_right hgt.le, max_eq_left hgt.le] using Finset.pair_comm y x }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma card_prop_arrow_fin (P : Prop) [Decidable P] (k : ℕ) :
    Fintype.card (P → Fin k) = if P then k else 1 := by
  split_ifs with h
  · exact Fintype.card_congr ⟨fun f ↦ f h, fun x _ ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩ |>.trans
      (Fintype.card_fin k)
  · exact Fintype.card_eq_one_iff.mpr ⟨fun hp ↦ (h hp).elim, fun f ↦ funext fun hp ↦ (h hp).elim⟩

/-- First clan example hyperplane `x₀ - x₁ + x₂ - x₃ = 0` in `ℝ⁴`. -/
def clanEx1Mat : Fin 1 → Σ r : ℕ, Matrix (Fin r) (Fin 4) ℤ :=
  fun _ ↦ ⟨1, Matrix.of fun _ j ↦ ![1, -1, 1, -1] j⟩

lemma clanEx1Mat_def :
    clanEx1Mat = fun _ ↦ ⟨1, Matrix.of fun _ j ↦ ![1, -1, 1, -1] j⟩ := by
  rfl

theorem mem_intMatrixSubspace_clanEx1Mat_iff (K : Type*) [CommRing K] (v : Fin 4 → K) :
    v ∈ intMatrixSubspace K (clanEx1Mat 0).2 ↔ v 0 - v 1 + v 2 - v 3 = 0 := by
  rw [clanEx1Mat_def, mem_intMatrixSubspace_iff_forall]
  dsimp only
  rw [Fin.forall_fin_one, Fin.sum_univ_four]
  simp only [Matrix.of_apply]
  change ((1 : ℤ) : K) * v 0 + ((-1 : ℤ) : K) * v 1 + ((1 : ℤ) : K) * v 2 +
      ((-1 : ℤ) : K) * v 3 = 0 ↔ _
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

theorem subspaceSupp_clanEx1Mat :
    subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat 0).2) = Finset.univ := by
  rw [clanEx1Mat_def]
  ext j
  simp only [mem_subspaceSupp_intMatrixSubspace_iff, Finset.mem_univ, iff_true]
  refine ⟨0, ?_⟩
  fin_cases j <;> decide

theorem clanDim_clanEx1 : clanDim (allOnesPartition ![2, 2, 1, 2]) = 7 := by
  simp [clanDim_allOnesPartition, weight_def, Fin.sum_univ_four]

theorem card_clanArrIdx_clanEx1 :
    Fintype.card (ClanArrIdx clanEx1Mat ![2, 2, 1, 2] (allOnesPartition ![2, 2, 1, 2])) = 11 := by
  classical
  have hsupp : supp (![2, 2, 1, 2] : Fin 4 → ℕ) = Finset.univ := by
    ext j; fin_cases j <;> simp
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have hleft : ∑ i : Fin 4,
      Fintype.card {q : Fin ((allOnesPartition ![2, 2, 1, 2] i).parts.card) ×
        Fin ((allOnesPartition ![2, 2, 1, 2] i).parts.card) // q.1 < q.2} = 3 := by
    simp_rw [card_fin_lt_pairs, allOnesPartition_parts, Multiset.card_replicate]
    rw [Fin.sum_univ_four]; decide
  have hright : ∑ _ : {s : Fin 1 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat s).2) ⊆ supp ![2, 2, 1, 2]},
      Fintype.card ((i : Fin 4) → i ∈ supp ![2, 2, 1, 2] →
        Fin (allOnesPartition ![2, 2, 1, 2] i).parts.card) = 8 := by
    have hs1 : Fintype.card {s : Fin 1 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat s).2) ⊆ supp ![2, 2, 1, 2]} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨0, by rw [subspaceSupp_clanEx1Mat, hsupp]⟩,
        fun ⟨s, _⟩ ↦ Subtype.ext (Fin.eq_zero s)⟩
    have hfun : Fintype.card ((i : Fin 4) → i ∈ supp ![2, 2, 1, 2] →
        Fin (allOnesPartition ![2, 2, 1, 2] i).parts.card) = 8 := by
      rw [Fintype.card_pi]
      simp [card_prop_arrow_fin, allOnesPartition_parts, hsupp, Fin.prod_univ_four]
    rw [Finset.sum_const, Finset.card_univ, hs1, one_smul, hfun]
  rw [hleft, hright]

theorem mem_intMatrixSubspace_clanEx1_inl_iff (i : Fin 4)
    {r s : Fin (allOnesPartition ![2, 2, 1, 2] i).parts.card} (hrs : r < s)
    (v : Fin (clanDim (allOnesPartition ![2, 2, 1, 2])) → ℝ) :
    v ∈ intMatrixSubspace ℝ
        (clanArrMatrices clanEx1Mat ![2, 2, 1, 2] (allOnesPartition ![2, 2, 1, 2])
          (Sum.inl ⟨i, ⟨⟨r, s⟩, hrs⟩⟩)).2 ↔
      v (finSigmaFinEquiv ⟨i, r⟩) = v (finSigmaFinEquiv ⟨i, s⟩) :=
  mem_intMatrixSubspace_clanArrMatrices_inl_iff ℝ clanEx1Mat ![2, 2, 1, 2]
    (allOnesPartition ![2, 2, 1, 2]) i hrs v

theorem mem_intMatrixSubspace_clanEx1_inr_iff
    (hs : subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat 0).2) ⊆ supp ![2, 2, 1, 2])
    (k : (i : Fin 4) → i ∈ supp ![2, 2, 1, 2] →
      Fin (allOnesPartition ![2, 2, 1, 2] i).parts.card)
    (v : Fin (clanDim (allOnesPartition ![2, 2, 1, 2])) → ℝ) :
    v ∈ intMatrixSubspace ℝ
        (clanArrMatrices clanEx1Mat ![2, 2, 1, 2] (allOnesPartition ![2, 2, 1, 2])
          (Sum.inr ⟨⟨0, hs⟩, k⟩)).2 ↔
      v (finSigmaFinEquiv ⟨0, k 0 (by simp)⟩) - v (finSigmaFinEquiv ⟨1, k 1 (by simp)⟩) +
        v (finSigmaFinEquiv ⟨2, k 2 (by simp)⟩) - v (finSigmaFinEquiv ⟨3, k 3 (by simp)⟩) = 0 := by
  rw [mem_intMatrixSubspace_clanArrMatrices_inr_iff, mem_intMatrixSubspace_clanEx1Mat_iff]
  have h0 : (0 : Fin 4) ∈ supp (![2, 2, 1, 2] : Fin 4 → ℕ) := by simp
  have h1 : (1 : Fin 4) ∈ supp (![2, 2, 1, 2] : Fin 4 → ℕ) := by simp
  have h2 : (2 : Fin 4) ∈ supp (![2, 2, 1, 2] : Fin 4 → ℕ) := by simp
  have h3 : (3 : Fin 4) ∈ supp (![2, 2, 1, 2] : Fin 4 → ℕ) := by simp
  simp [h0, h1, h2, h3]

/-- Second clan example arrangement `{x₀ + x₁ + x₂ + x₃ = 0, x₀ = x₂}` in `ℝ⁴`. -/
def clanEx2Mat : Fin 2 → Σ r : ℕ, Matrix (Fin r) (Fin 4) ℤ
  | 0 => ⟨1, Matrix.of fun _ _ ↦ 1⟩
  | 1 => ⟨1, Matrix.of fun _ j ↦ ![1, 0, -1, 0] j⟩

lemma clanEx2Mat_def :
    clanEx2Mat = fun s : Fin 2 ↦
      match s with
      | 0 => ⟨1, Matrix.of fun _ _ ↦ 1⟩
      | 1 => ⟨1, Matrix.of fun _ j ↦ ![1, 0, -1, 0] j⟩ := by
  funext s; fin_cases s <;> rfl

theorem supp_clanEx2 : supp (![2, 0, 1, 0] : Fin 4 → ℕ) = ({0, 2} : Finset (Fin 4)) := by
  ext j; fin_cases j <;> simp

theorem clanDim_clanEx2 : clanDim (allOnesPartition ![2, 0, 1, 0]) = 3 := by
  simp [clanDim_allOnesPartition, weight_def, Fin.sum_univ_four]

theorem not_subspaceSupp_clanEx2Mat_zero_subset :
    ¬ subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat 0).2) ⊆ supp (![2, 0, 1, 0] : Fin 4 → ℕ) := by
  rw [clanEx2Mat_def]
  intro hsub
  have h1 : (1 : Fin 4) ∈ subspaceSupp (intMatrixSubspace ℝ
      (Matrix.of fun (_ : Fin 1) (_ : Fin 4) ↦ (1 : ℤ))) := by
    rw [mem_subspaceSupp_intMatrixSubspace_iff]
    exact ⟨0, by simp⟩
  have h1' := hsub h1
  rw [supp_clanEx2] at h1'
  simp at h1'

theorem subspaceSupp_clanEx2Mat_one_subset :
    subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat 1).2) ⊆ supp (![2, 0, 1, 0] : Fin 4 → ℕ) := by
  rw [clanEx2Mat_def]
  intro j hj
  rw [mem_subspaceSupp_intMatrixSubspace_iff] at hj
  rw [supp_clanEx2]
  obtain ⟨r, hr⟩ := hj
  rw [Fin.eq_zero r] at hr
  fin_cases j <;> simp at hr ⊢

theorem card_clanArrIdx_clanEx2 :
    Fintype.card (ClanArrIdx clanEx2Mat ![2, 0, 1, 0] (allOnesPartition ![2, 0, 1, 0])) = 3 := by
  classical
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have hleft : ∑ i : Fin 4,
      Fintype.card {q : Fin ((allOnesPartition ![2, 0, 1, 0] i).parts.card) ×
        Fin ((allOnesPartition ![2, 0, 1, 0] i).parts.card) // q.1 < q.2} = 1 := by
    simp_rw [card_fin_lt_pairs, allOnesPartition_parts, Multiset.card_replicate]
    rw [Fin.sum_univ_four]; decide
  have hright : ∑ _ : {s : Fin 2 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat s).2) ⊆ supp ![2, 0, 1, 0]},
      Fintype.card ((i : Fin 4) → i ∈ supp ![2, 0, 1, 0] →
        Fin (allOnesPartition ![2, 0, 1, 0] i).parts.card) = 2 := by
    have hs1 : Fintype.card {s : Fin 2 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat s).2) ⊆ supp ![2, 0, 1, 0]} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨1, subspaceSupp_clanEx2Mat_one_subset⟩, ?_⟩
      rintro ⟨s, hs⟩
      fin_cases s
      · exact (not_subspaceSupp_clanEx2Mat_zero_subset hs).elim
      · rfl
    have hfun : Fintype.card ((i : Fin 4) → i ∈ supp ![2, 0, 1, 0] →
        Fin (allOnesPartition ![2, 0, 1, 0] i).parts.card) = 2 := by
      rw [Fintype.card_pi]
      simp_rw [card_prop_arrow_fin, allOnesPartition_parts, Multiset.card_replicate, supp_clanEx2]
      rw [Fin.prod_univ_four]; decide
    rw [Finset.sum_const, Finset.card_univ, hs1, one_smul, hfun]
  rw [hleft, hright]

/-- Index type for subspaces in the `S`-marked `m`-clan arrangement `𝒜(S, m)`:
either diagonal hyperplanes `x_{i, r} = x_{i, s}` (`i ∈ S`, `r < s < m i`) or transversal
subspace lifts `H_{s, k}`. -/
abbrev MarkedClanArrIdx {p n : ℕ} (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    (S : Finset (Fin n)) (m : Fin n → ℕ) : Type :=
  (Σ i : {i : Fin n // i ∈ S}, {q : Fin (m i.1) × Fin (m i.1) // q.1 < q.2}) ⊕
    Σ _ : {s : Fin p // subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m},
      (i : Fin n) → i ∈ supp m → Fin (m i)

/-- Integer defining matrices of the `S`-marked `m`-clan arrangement `𝒜(S, m)` in
`Fin (weight m) → K`. -/
@[expose] noncomputable def markedClanArrMatrices {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ) :
    MarkedClanArrIdx M S m → Σ r : ℕ, Matrix (Fin r) (Fin (weight m)) ℤ
  | Sum.inl ⟨⟨i, _⟩, ⟨⟨r, s⟩, _⟩⟩ =>
    let jr : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, r⟩).cast (weight_def m).symm
    let js : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, s⟩).cast (weight_def m).symm
    ⟨1, Matrix.of fun _ j ↦ (if j = jr then 1 else 0) - (if j = js then 1 else 0)⟩
  | Sum.inr ⟨⟨s, _⟩, k⟩ =>
    ⟨(M s).1, Matrix.of fun row j ↦
      let ⟨i, c⟩ := finSigmaFinEquiv.symm (j.cast (weight_def m))
      if hi : i ∈ supp m then
        if c = k i hi then (M s).2 row i else 0
      else 0⟩

private lemma markedClanCoord_ne {n : ℕ} (m : Fin n → ℕ) (i : Fin n) {r s : Fin (m i)}
    (hrs : r < s) :
    (finSigmaFinEquiv (n := m) ⟨i, r⟩).cast (weight_def m).symm ≠
      (finSigmaFinEquiv (n := m) ⟨i, s⟩).cast (weight_def m).symm := fun heq ↦ by
  have heq' : finSigmaFinEquiv (n := m) ⟨i, r⟩ = finSigmaFinEquiv (n := m) ⟨i, s⟩ :=
    Fin.ext (by simpa using congrArg Fin.val heq)
  exact hrs.ne (eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective heq')).2)

/-- Every defining matrix in `markedClanArrMatrices M S m` is nonzero when every `(M s).2` is
nonzero. -/
theorem markedClanArrMatrices_ne_zero {p n : ℕ}
    {M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} (hne : ∀ s : Fin p, (M s).2 ≠ 0)
    (S : Finset (Fin n)) (m : Fin n → ℕ) (idx : MarkedClanArrIdx M S m) :
    (markedClanArrMatrices M S m idx).2 ≠ 0 := by
  intro h0
  rcases idx with ⟨⟨i, _⟩, ⟨⟨r, s⟩, hrs⟩⟩ | ⟨⟨s, hs⟩, k⟩
  · dsimp only [markedClanArrMatrices] at h0
    let jr : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, r⟩).cast (weight_def m).symm
    let js : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, s⟩).cast (weight_def m).symm
    have hne_idx : jr ≠ js := markedClanCoord_ne m i hrs
    have hv := congrFun (congrFun h0 0) jr
    change (if jr = jr then (1 : ℤ) else 0) - (if jr = js then 1 else 0) = 0 at hv
    simp [hne_idx] at hv
  · dsimp only [markedClanArrMatrices] at h0
    have hnz : ∃ row j, (M s).2 row j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne s (Matrix.ext fun r c ↦ hall r c)
    obtain ⟨row, j, hj⟩ := hnz
    have hj_supp : j ∈ supp m :=
      hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 j).mpr ⟨row, hj⟩)
    let jw : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨j, k j hj_supp⟩).cast (weight_def m).symm
    have hj_val := congrFun (congrFun h0 row) jw
    have hcast : jw.cast (weight_def m) = finSigmaFinEquiv (n := m) ⟨j, k j hj_supp⟩ :=
      Fin.ext rfl
    have hmat : (Matrix.of (fun (row : Fin (M s).1) (j : Fin (weight m)) ↦
        let ⟨i, c⟩ := finSigmaFinEquiv.symm (j.cast (weight_def m))
        if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0) row jw) =
        (M s).2 row j := by
      rw [Matrix.of_apply]
      dsimp only
      rw [hcast, Equiv.symm_apply_apply (finSigmaFinEquiv (n := m)) ⟨j, k j hj_supp⟩]
      simp [hj_supp]
    exact hj (hmat.symm.trans hj_val)

/-- Membership in a diagonal hyperplane `x_{i, r} = x_{i, s}` (`i ∈ S`, `r < s`) of
`markedClanArrMatrices M S m`. -/
theorem mem_intMatrixSubspace_markedClanArrMatrices_inl_iff (K : Type*) [CommRing K] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    (i : Fin n) (hi : i ∈ S) {r s : Fin (m i)} (hrs : r < s) (v : Fin (weight m) → K) :
    v ∈ intMatrixSubspace K
        (markedClanArrMatrices M S m (Sum.inl ⟨⟨i, hi⟩, ⟨⟨r, s⟩, hrs⟩⟩)).2 ↔
      v ((finSigmaFinEquiv (n := m) ⟨i, r⟩).cast (weight_def m).symm) =
        v ((finSigmaFinEquiv (n := m) ⟨i, s⟩).cast (weight_def m).symm) := by
  dsimp only [markedClanArrMatrices]
  rw [mem_intMatrixSubspace_iff_forall, Fin.forall_fin_one]
  let jr : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, r⟩).cast (weight_def m).symm
  let js : Fin (weight m) := (finSigmaFinEquiv (n := m) ⟨i, s⟩).cast (weight_def m).symm
  have hne : jr ≠ js := markedClanCoord_ne m i hrs
  have hsum : ∑ j : Fin (weight m),
      ((Matrix.of (fun (_ : Fin 1) (j : Fin (weight m)) ↦
        (if j = jr then (1 : ℤ) else 0) - (if j = js then 1 else 0)) 0 j : ℤ) : K) * v j =
      v jr - v js := by
    have hterm : ∀ j : Fin (weight m),
        ((Matrix.of (fun (_ : Fin 1) (j : Fin (weight m)) ↦
          (if j = jr then (1 : ℤ) else 0) - (if j = js then 1 else 0)) 0 j : ℤ) : K) * v j =
          (if j = jr then v j else 0) - (if j = js then v j else 0) := fun j ↦ by
      rw [Matrix.of_apply]
      by_cases h1 : j = jr <;> by_cases h2 : j = js
      · exact (hne (h1.symm.trans h2)).elim
      · simp [h1, hne]
      · simp [h2, hne.symm]
      · simp [h1, h2]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum, sub_eq_zero]

/-- Membership in a transversal subspace `H_{s, k}` of `markedClanArrMatrices M S m`. -/
theorem mem_intMatrixSubspace_markedClanArrMatrices_inr_iff (K : Type*) [CommRing K] {p n : ℕ}
    (M : Fin p → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (S : Finset (Fin n)) (m : Fin n → ℕ)
    {s : Fin p} (hs : subspaceSupp (intMatrixSubspace ℝ (M s).2) ⊆ supp m)
    (k : (i : Fin n) → i ∈ supp m → Fin (m i)) (v : Fin (weight m) → K) :
    v ∈ intMatrixSubspace K (markedClanArrMatrices M S m (Sum.inr ⟨⟨s, hs⟩, k⟩)).2 ↔
      (fun i : Fin n ↦
        if hi : i ∈ supp m then
          v ((finSigmaFinEquiv (n := m) ⟨i, k i hi⟩).cast (weight_def m).symm)
        else 0) ∈ intMatrixSubspace K (M s).2 := by
  dsimp only [markedClanArrMatrices]
  rw [mem_intMatrixSubspace_iff_forall, mem_intMatrixSubspace_iff_forall]
  refine forall_congr' fun row ↦ ?_
  let e : Fin (weight m) ≃ Σ i : Fin n, Fin (m i) :=
    (finCongr (weight_def m)).trans (finSigmaFinEquiv (n := m)).symm
  have hlhs : ∑ j : Fin (weight m),
      (((Matrix.of (fun (row : Fin (M s).1) (j : Fin (weight m)) ↦
        let ⟨i, c⟩ := finSigmaFinEquiv.symm (j.cast (weight_def m))
        if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0) row j : ℤ) :
          K) * v j) =
      ∑ q : Σ i : Fin n, Fin (m i),
        (if hi : q.1 ∈ supp m then if q.2 = k q.1 hi then ((M s).2 row q.1 : K) *
          v ((finSigmaFinEquiv (n := m) q).cast (weight_def m).symm) else 0 else 0) := by
    refine Fintype.sum_equiv e _ _ fun j ↦ ?_
    have hej : e j = finSigmaFinEquiv.symm (j.cast (weight_def m)) := rfl
    change (((let ⟨i, c⟩ := finSigmaFinEquiv.symm (j.cast (weight_def m))
      if hi : i ∈ supp m then if c = k i hi then (M s).2 row i else 0 else 0 : ℤ) : K) *
        v j) = _
    rcases hp : finSigmaFinEquiv.symm (j.cast (weight_def m)) with ⟨i, c⟩
    have hjeq : (finSigmaFinEquiv (n := m) ⟨i, c⟩).cast (weight_def m).symm = j := by
      have h1 : finSigmaFinEquiv (n := m) ⟨i, c⟩ = j.cast (weight_def m) := by
        have := congrArg (finSigmaFinEquiv (n := m)) hp
        simpa using this.symm
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    rw [hej, hp]
    dsimp only
    rw [hjeq]
    split_ifs <;> simp
  have heq : (∑ q : Σ i : Fin n, Fin (m i),
        (if hi : q.1 ∈ supp m then if q.2 = k q.1 hi then ((M s).2 row q.1 : K) *
          v ((finSigmaFinEquiv (n := m) q).cast (weight_def m).symm) else 0 else 0)) =
      ∑ i : Fin n, ((M s).2 row i : K) *
        if hi : i ∈ supp m then
          v ((finSigmaFinEquiv (n := m) ⟨i, k i hi⟩).cast (weight_def m).symm)
        else 0 := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ supp m
    · rw [Finset.sum_eq_single (k i hi)]
      · simp [hi]
      · intro c _ hck; simp [hi, hck]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hM0 : (M s).2 row i = 0 := by
        by_contra hnz
        exact hi (hs ((mem_subspaceSupp_intMatrixSubspace_iff (M s).2 i).mpr ⟨row, hnz⟩))
      simp [hi, hM0]
  rw [hlhs, heq]

private lemma card_markedClanEx1_inr_eq_eight :
    ∑ _ : {s : Fin 1 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat s).2) ⊆ supp ![2, 2, 1, 2]},
      Fintype.card ((i : Fin 4) → i ∈ supp ![2, 2, 1, 2] →
        Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i)) = 8 := by
  have hsupp : supp (![2, 2, 1, 2] : Fin 4 → ℕ) = Finset.univ := by
    ext j; fin_cases j <;> simp
  have hs1 : Fintype.card {s : Fin 1 //
      subspaceSupp (intMatrixSubspace ℝ (clanEx1Mat s).2) ⊆ supp ![2, 2, 1, 2]} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, by rw [subspaceSupp_clanEx1Mat, hsupp]⟩,
      fun ⟨s, _⟩ ↦ Subtype.ext (Fin.eq_zero s)⟩
  have hfun : Fintype.card ((i : Fin 4) → i ∈ supp ![2, 2, 1, 2] →
      Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i)) = 8 := by
    rw [Fintype.card_pi]
    simp [card_prop_arrow_fin, hsupp, Fin.prod_univ_four]
  rw [Finset.sum_const, Finset.card_univ, hs1, one_smul, hfun]

/-- Subspace count `8` for the `∅`-marked `(2, 2, 1, 2)`-clan of `x₀ - x₁ + x₂ - x₃ = 0`. -/
theorem card_markedClanArrIdx_clanEx1_empty :
    Fintype.card (MarkedClanArrIdx clanEx1Mat ∅ ![2, 2, 1, 2]) = 8 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have hleft : ∑ i : {i : Fin 4 // i ∈ (∅ : Finset (Fin 4))},
      Fintype.card {q : Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i.1) ×
        Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i.1) // q.1 < q.2} = 0 := by
    simp
  rw [hleft, card_markedClanEx1_inr_eq_eight]

/-- Subspace count `11` for the `[4]`-marked `(2, 2, 1, 2)`-clan of `x₀ - x₁ + x₂ - x₃ = 0`. -/
theorem card_markedClanArrIdx_clanEx1_univ :
    Fintype.card (MarkedClanArrIdx clanEx1Mat Finset.univ ![2, 2, 1, 2]) = 11 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have hleft : ∑ i : {i : Fin 4 // i ∈ (Finset.univ : Finset (Fin 4))},
      Fintype.card {q : Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i.1) ×
        Fin ((![2, 2, 1, 2] : Fin 4 → ℕ) i.1) // q.1 < q.2} = 3 := by
    simp_rw [card_fin_lt_pairs]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.univ : Finset (Fin 4))
      (fun i : Fin 4 ↦ ((![2, 2, 1, 2] : Fin 4 → ℕ) i).choose 2), Fin.sum_univ_four]
    decide
  rw [hleft, card_markedClanEx1_inr_eq_eight]

/-- Subspace count `3` for the `{0, 2}`-marked `(2, 0, 1, 0)`-clan of
`{x₀ + x₁ + x₂ + x₃ = 0, x₀ = x₂}`. -/
theorem card_markedClanArrIdx_clanEx2 :
    Fintype.card (MarkedClanArrIdx clanEx2Mat ({0, 2} : Finset (Fin 4)) ![2, 0, 1, 0]) = 3 := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  have hleft : ∑ i : {i : Fin 4 // i ∈ ({0, 2} : Finset (Fin 4))},
      Fintype.card {q : Fin ((![2, 0, 1, 0] : Fin 4 → ℕ) i.1) ×
        Fin ((![2, 0, 1, 0] : Fin 4 → ℕ) i.1) // q.1 < q.2} = 1 := by
    simp_rw [card_fin_lt_pairs]
    rw [Finset.univ_eq_attach, Finset.sum_attach ({0, 2} : Finset (Fin 4))
      (fun i : Fin 4 ↦ ((![2, 0, 1, 0] : Fin 4 → ℕ) i).choose 2), Finset.sum_pair (by decide)]
    decide
  have hright : ∑ _ : {s : Fin 2 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat s).2) ⊆ supp ![2, 0, 1, 0]},
      Fintype.card ((i : Fin 4) → i ∈ supp ![2, 0, 1, 0] →
        Fin ((![2, 0, 1, 0] : Fin 4 → ℕ) i)) = 2 := by
    have hs1 : Fintype.card {s : Fin 2 //
        subspaceSupp (intMatrixSubspace ℝ (clanEx2Mat s).2) ⊆ supp ![2, 0, 1, 0]} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨1, subspaceSupp_clanEx2Mat_one_subset⟩, ?_⟩
      rintro ⟨s, hs⟩
      fin_cases s
      · exact (not_subspaceSupp_clanEx2Mat_zero_subset hs).elim
      · rfl
    have hfun : Fintype.card ((i : Fin 4) → i ∈ supp ![2, 0, 1, 0] →
        Fin ((![2, 0, 1, 0] : Fin 4 → ℕ) i)) = 2 := by
      rw [Fintype.card_pi]
      simp_rw [card_prop_arrow_fin, supp_clanEx2]
      rw [Fin.prod_univ_four]; decide
    rw [Finset.sum_const, Finset.card_univ, hs1, one_smul, hfun]
  rw [hleft, hright]

end ClanExamples

end Papers.arxiv_2507_20847
