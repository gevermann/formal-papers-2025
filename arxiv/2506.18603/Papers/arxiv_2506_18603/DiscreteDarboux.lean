module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Smirnov, "Darboux formulae for
   linear hyperbolic equations in discrete case", arXiv:2506.18603 (v1),
   https://arxiv.org/abs/2506.18603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18603.DiscreteLaplace
import Mathlib.Tactic

/-!
# Discrete Darboux Expansions and Finite Laplace Series (Section 5, Part 1)

This module formalizes Section 5 (Part 1: Lemmas 1–3 and Theorem 6) of Sergey V. Smirnov,
*"Darboux formulae for linear hyperbolic equations in discrete case"* (`arXiv:2506.18603v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_18603.discreteDarbouxExpansionN`,
  `Papers.arxiv_2506_18603.discreteDarbouxExpansionM`,
  `Papers.arxiv_2506_18603.discreteDarbouxExpansion`: discrete Darboux shift expansions.
- `Papers.arxiv_2506_18603.exists_expansionM_of_hInv_eq_zero`,
  `Papers.arxiv_2506_18603.exists_expansionN_of_kInv_eq_zero`: Lemma 1.
- `Papers.arxiv_2506_18603.exists_hInv_eq_zero_le_of_expansionM`,
  `Papers.arxiv_2506_18603.exists_kInv_eq_zero_le_of_expansionN`: Lemma 2.
- `Papers.arxiv_2506_18603.laplaceForward_general_expansion_of_general_expansion`,
  `Papers.arxiv_2506_18603.laplaceBackward_general_expansion_of_general_expansion`: Lemma 3.
- `Papers.arxiv_2506_18603.exists_general_expansion_of_finite_laplaceSeries`,
  `Papers.arxiv_2506_18603.finite_laplaceSeries_of_expansion`,
  `Papers.arxiv_2506_18603.exact_finite_laplaceSeries_of_minimal_expansion`,
  `Papers.arxiv_2506_18603.theorem6_nonminimal_order_counterexample`: Theorem 6 and minimal
  order sharpness counterexample.
-/

public section

namespace Papers.arxiv_2506_18603

open DiscreteHyperbolicOp

/-! ## 1. Discrete Darboux Expansions -/

/-- Pure-`N` discrete Darboux shift expansion `\sum_{i=0}^s A_{i,n,m} N_{n+i}` (`\ref{yyy}`). -/
@[expose] def discreteDarbouxExpansionN {s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (N : ℤ → ℝ) (n m : ℤ) : ℝ :=
  ∑ i : Fin (s + 1), A i n m * N (n + (i.val : ℤ))

/-- Definitional unfolding of `discreteDarbouxExpansionN`. -/
@[simp, grind =] theorem discreteDarbouxExpansionN_apply {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansionN A N n m =
      ∑ i : Fin (s + 1), A i n m * N (n + (i.val : ℤ)) := rfl

/-- Pure-`M` discrete Darboux shift expansion `\sum_{j=0}^r B_{j,n,m} M_{m+j}` (`\ref{www}`). -/
@[expose] def discreteDarbouxExpansionM {r : ℕ} (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (M : ℤ → ℝ) (n m : ℤ) : ℝ :=
  ∑ j : Fin (r + 1), B j n m * M (m + (j.val : ℤ))

/-- Definitional unfolding of `discreteDarbouxExpansionM`. -/
@[simp, grind =] theorem discreteDarbouxExpansionM_apply {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansionM B M n m =
      ∑ j : Fin (r + 1), B j n m * M (m + (j.val : ℤ)) := rfl

/-- Combined discrete Darboux shift expansion of orders `(s, r)` (`\ref{vvv}`). -/
@[expose] def discreteDarbouxExpansion {r s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) : ℝ :=
  (∑ i : Fin (s + 1), A i n m * N (n + (i.val : ℤ))) +
    (∑ j : Fin (r + 1), B j n m * M (m + (j.val : ℤ)))

/-- Definitional unfolding of `discreteDarbouxExpansion`. -/
@[simp, grind =] theorem discreteDarbouxExpansion_apply {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (N M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansion A B N M n m =
      (∑ i : Fin (s + 1), A i n m * N (n + (i.val : ℤ))) +
        (∑ j : Fin (r + 1), B j n m * M (m + (j.val : ℤ))) := rfl

/-- Decomposition of `discreteDarbouxExpansion` into pure-`N` and pure-`M` parts. -/
theorem discreteDarbouxExpansion_eq_add {r s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansion A B N M n m =
      discreteDarbouxExpansionN A N n m + discreteDarbouxExpansionM B M n m := rfl

/-- Specialization of `discreteDarbouxExpansion` at `N = 0`. -/
theorem discreteDarbouxExpansion_zero_left {r s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansion A B 0 M n m = discreteDarbouxExpansionM B M n m := by
  simp [discreteDarbouxExpansion_apply, discreteDarbouxExpansionM_apply]

/-- Specialization of `discreteDarbouxExpansion` at `M = 0`. -/
theorem discreteDarbouxExpansion_zero_right {r s : ℕ} (A : Fin (s + 1) → ℤ → ℤ → ℝ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    discreteDarbouxExpansion A B N 0 n m = discreteDarbouxExpansionN A N n m := by
  simp [discreteDarbouxExpansion_apply, discreteDarbouxExpansionN_apply]

/-! ## 2. Shift Coefficient Lifts and Action of Darboux Operators -/

/-- Auxiliary coefficient combination shifting a `Fin (k + 1)` expansion by one step. -/
@[expose] def shiftPairCoeff {k : ℕ} (u v : Fin (k + 1) → ℝ) (j : Fin (k + 2)) : ℝ :=
  (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
    (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0)

/-- Definitional unfolding of `shiftPairCoeff`. -/
@[simp, grind =] theorem shiftPairCoeff_apply {k : ℕ} (u v : Fin (k + 1) → ℝ)
    (j : Fin (k + 2)) :
    shiftPairCoeff u v j =
      (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) +
        (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) := rfl

private lemma shiftPairCoeff_zero {k : ℕ} (u v : Fin (k + 1) → ℝ) :
    shiftPairCoeff u v 0 = v 0 := by simp [shiftPairCoeff_apply]

private lemma shiftPairCoeff_last {k : ℕ} (u v : Fin (k + 1) → ℝ) :
    shiftPairCoeff u v (Fin.last (k + 1)) = u (Fin.last k) := by
  simp [shiftPairCoeff_apply, Fin.last]

private lemma sum_shiftPairCoeff {k : ℕ} (u v : Fin (k + 1) → ℝ) (f : ℤ → ℝ) (z : ℤ) :
    (∑ i : Fin (k + 1), u i * f (z + 1 + (i.val : ℤ))) +
      (∑ i : Fin (k + 1), v i * f (z + (i.val : ℤ))) =
      ∑ j : Fin (k + 2), shiftPairCoeff u v j * f (z + (j.val : ℤ)) := by
  have hsplit : (∑ j : Fin (k + 2), shiftPairCoeff u v j * f (z + (j.val : ℤ))) =
      (∑ j : Fin (k + 2),
        (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) * f (z + (j.val : ℤ))) +
      (∑ j : Fin (k + 2),
        (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) * f (z + (j.val : ℤ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [shiftPairCoeff_apply]; ring
  rw [hsplit]
  have hs1 : (∑ j : Fin (k + 2),
      (if 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0) * f (z + (j.val : ℤ))) =
      ∑ i : Fin (k + 1), u i * f (z + 1 + (i.val : ℤ)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_succ, Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Fin.eta, Nat.cast_add,
      Nat.cast_one]
    have harg : z + ((i.val : ℤ) + 1) = z + 1 + (i.val : ℤ) := by ring
    rw [harg]
  have hs2 : (∑ j : Fin (k + 2),
      (if h : j.val < k + 1 then v ⟨j.val, h⟩ else 0) * f (z + (j.val : ℤ))) =
      ∑ i : Fin (k + 1), v i * f (z + (i.val : ℤ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]
  rw [hs1, hs2]

/-- Coefficients obtained by applying `L.forwardDarbouxOp` to an `N`-expansion `A`. -/
@[expose] def forwardShiftCoeffN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (k : Fin (s + 2)) (n m : ℤ) : ℝ :=
  shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n (m - 1) * A i n m) k

/-- Definitional unfolding of `forwardShiftCoeffN`. -/
@[simp, grind =] theorem forwardShiftCoeffN_apply (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (k : Fin (s + 2)) (n m : ℤ) :
    forwardShiftCoeffN L A k n m =
      shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n (m - 1) * A i n m) k := rfl

/-- Zero-order coefficient of `forwardShiftCoeffN`: `b_{n,m-1} A_{0,n,m}`. -/
theorem forwardShiftCoeffN_zero (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    forwardShiftCoeffN L A 0 n m = L.b n (m - 1) * A 0 n m :=
  shiftPairCoeff_zero _ _

/-- Top-order coefficient of `forwardShiftCoeffN`: `A_{s,n+1,m}`. -/
theorem forwardShiftCoeffN_last (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    forwardShiftCoeffN L A (Fin.last (s + 1)) n m = A (Fin.last s) (n + 1) m :=
  shiftPairCoeff_last _ _

/-- Coefficients obtained by applying `L.backwardDarbouxOp` to an `M`-expansion `B`. -/
@[expose] def backwardShiftCoeffM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (k : Fin (r + 2)) (n m : ℤ) : ℝ :=
  shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a (n - 1) m * B j n m) k

/-- Definitional unfolding of `backwardShiftCoeffM`. -/
@[simp, grind =] theorem backwardShiftCoeffM_apply (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (k : Fin (r + 2)) (n m : ℤ) :
    backwardShiftCoeffM L B k n m =
      shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a (n - 1) m * B j n m) k := rfl

/-- Zero-order coefficient of `backwardShiftCoeffM`: `a_{n-1,m} B_{0,n,m}`. -/
theorem backwardShiftCoeffM_zero (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    backwardShiftCoeffM L B 0 n m = L.a (n - 1) m * B 0 n m :=
  shiftPairCoeff_zero _ _

/-- Top-order coefficient of `backwardShiftCoeffM`: `B_{r,n,m+1}`. -/
theorem backwardShiftCoeffM_last (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    backwardShiftCoeffM L B (Fin.last (r + 1)) n m = B (Fin.last r) n (m + 1) :=
  shiftPairCoeff_last _ _

/-- Coefficients obtained by applying `L.forwardDarbouxInvOp` to an `M`-expansion `B`. -/
@[expose] noncomputable def forwardInvShiftCoeffM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (k : Fin (r + 2)) (n m : ℤ) : ℝ :=
  -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ *
    shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a n m * B j n m) k

/-- Definitional unfolding of `forwardInvShiftCoeffM`. -/
@[simp, grind =] theorem forwardInvShiftCoeffM_apply (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (k : Fin (r + 2)) (n m : ℤ) :
    forwardInvShiftCoeffM L B k n m =
      -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ *
        shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a n m * B j n m) k := rfl

/-- Zero-order coefficient of `forwardInvShiftCoeffM`. -/
theorem forwardInvShiftCoeffM_zero (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    forwardInvShiftCoeffM L B 0 n m =
      -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ * (L.a n m * B 0 n m) := by
  rw [forwardInvShiftCoeffM_apply, shiftPairCoeff_zero]

/-- Top-order coefficient of `forwardInvShiftCoeffM`. -/
theorem forwardInvShiftCoeffM_last (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    forwardInvShiftCoeffM L B (Fin.last (r + 1)) n m =
      -(L.a n m * L.b n (m - 1) * L.hInv n m)⁻¹ * B (Fin.last r) n (m + 1) := by
  rw [forwardInvShiftCoeffM_apply, shiftPairCoeff_last]

/-- Coefficients obtained by applying `L.backwardDarbouxInvOp` to an `N`-expansion `A`. -/
@[expose] noncomputable def backwardInvShiftCoeffN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (k : Fin (s + 2)) (n m : ℤ) : ℝ :=
  -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ *
    shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n m * A i n m) k

/-- Definitional unfolding of `backwardInvShiftCoeffN`. -/
@[simp, grind =] theorem backwardInvShiftCoeffN_apply (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (k : Fin (s + 2)) (n m : ℤ) :
    backwardInvShiftCoeffN L A k n m =
      -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ *
        shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n m * A i n m) k := rfl

/-- Zero-order coefficient of `backwardInvShiftCoeffN`. -/
theorem backwardInvShiftCoeffN_zero (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    backwardInvShiftCoeffN L A 0 n m =
      -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ * (L.b n m * A 0 n m) := by
  rw [backwardInvShiftCoeffN_apply, shiftPairCoeff_zero]

/-- Top-order coefficient of `backwardInvShiftCoeffN`. -/
theorem backwardInvShiftCoeffN_last (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (n m : ℤ) :
    backwardInvShiftCoeffN L A (Fin.last (s + 1)) n m =
      -(L.a (n - 1) m * L.b n m * L.kInv n m)⁻¹ * A (Fin.last s) (n + 1) m := by
  rw [backwardInvShiftCoeffN_apply, shiftPairCoeff_last]

private def evalCoeffM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (k : Fin (r + 2)) (n m : ℤ) : ℝ :=
  shiftPairCoeff (fun j ↦ B j (n + 1) (m + 1) + L.b n m * B j n (m + 1))
    (fun j ↦ L.a n m * B j (n + 1) m + L.c n m * B j n m) k

private def evalCoeffN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (k : Fin (s + 2)) (n m : ℤ) : ℝ :=
  shiftPairCoeff (fun i ↦ A i (n + 1) (m + 1) + L.a n m * A i (n + 1) m)
    (fun i ↦ L.b n m * A i n (m + 1) + L.c n m * A i n m) k

/-- Action of `L.forwardDarbouxOp` on a pure-`M` expansion preserves order `r`. -/
theorem forwardDarbouxOp_discreteDarbouxExpansionM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxOp (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM (fun j ↦ L.forwardDarbouxOp (B j)) M n m := by
  simp only [L.forwardDarbouxOp_apply, discreteDarbouxExpansionM_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.forwardDarbouxOp` on a pure-`M` expansion drops order when the top
coefficient is annihilated by `L.forwardDarbouxOp`. -/
theorem forwardDarbouxOp_discreteDarbouxExpansionM_succ (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 2) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ)
    (htop : L.forwardDarbouxOp (B (Fin.last (r + 1))) n m = 0) :
    L.forwardDarbouxOp (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM
        (fun j : Fin (r + 1) ↦ L.forwardDarbouxOp (B j.castSucc)) M n m := by
  rw [forwardDarbouxOp_discreteDarbouxExpansionM, discreteDarbouxExpansionM_apply,
    Fin.sum_univ_castSucc, htop, zero_mul, add_zero, discreteDarbouxExpansionM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.val_castSucc]

/-- Action of `L.forwardDarbouxOp` on a pure-`N` expansion of order `s` raises order to
`s + 1`. -/
theorem forwardDarbouxOp_discreteDarbouxExpansionN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxOp (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN (forwardShiftCoeffN L A) N n m := by
  have hs := sum_shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n (m - 1) * A i n m) N n
  simp only [L.forwardDarbouxOp_apply, discreteDarbouxExpansionN_apply, forwardShiftCoeffN_apply,
    ← hs, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of `L.forwardDarbouxOp` on a full Darboux expansion of orders `(s, r + 1)`. -/
theorem forwardDarbouxOp_discreteDarbouxExpansion_succ (L : DiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 2) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ)
    (htop : L.forwardDarbouxOp (B (Fin.last (r + 1))) n m = 0) :
    L.forwardDarbouxOp (discreteDarbouxExpansion A B N M) n m =
      discreteDarbouxExpansion (forwardShiftCoeffN L A)
        (fun j : Fin (r + 1) ↦ L.forwardDarbouxOp (B j.castSucc)) N M n m := by
  have hlin : L.forwardDarbouxOp (discreteDarbouxExpansion A B N M) n m =
      L.forwardDarbouxOp (discreteDarbouxExpansionN A N) n m +
        L.forwardDarbouxOp (discreteDarbouxExpansionM B M) n m := by
    simp only [L.forwardDarbouxOp_apply, discreteDarbouxExpansion_apply,
      discreteDarbouxExpansionN_apply, discreteDarbouxExpansionM_apply]; ring
  rw [hlin, forwardDarbouxOp_discreteDarbouxExpansionN,
    forwardDarbouxOp_discreteDarbouxExpansionM_succ L B M n m htop,
    discreteDarbouxExpansion_eq_add]

/-- Action of `L.backwardDarbouxOp` on a pure-`N` expansion preserves order `s`. -/
theorem backwardDarbouxOp_discreteDarbouxExpansionN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxOp (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN (fun i ↦ L.backwardDarbouxOp (A i)) N n m := by
  simp only [L.backwardDarbouxOp_apply, discreteDarbouxExpansionN_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of `L.backwardDarbouxOp` on a pure-`N` expansion drops order when the top
coefficient is annihilated by `L.backwardDarbouxOp`. -/
theorem backwardDarbouxOp_discreteDarbouxExpansionN_succ (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 2) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ)
    (htop : L.backwardDarbouxOp (A (Fin.last (s + 1))) n m = 0) :
    L.backwardDarbouxOp (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN
        (fun i : Fin (s + 1) ↦ L.backwardDarbouxOp (A i.castSucc)) N n m := by
  rw [backwardDarbouxOp_discreteDarbouxExpansionN, discreteDarbouxExpansionN_apply,
    Fin.sum_univ_castSucc, htop, zero_mul, add_zero, discreteDarbouxExpansionN_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.val_castSucc]

/-- Action of `L.backwardDarbouxOp` on a pure-`M` expansion of order `r` raises order to `r + 1`.
-/
theorem backwardDarbouxOp_discreteDarbouxExpansionM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxOp (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM (backwardShiftCoeffM L B) M n m := by
  have hs := sum_shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a (n - 1) m * B j n m) M m
  simp only [L.backwardDarbouxOp_apply, discreteDarbouxExpansionM_apply,
    backwardShiftCoeffM_apply, ← hs, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.backwardDarbouxOp` on a full Darboux expansion of orders `(s + 1, r)`. -/
theorem backwardDarbouxOp_discreteDarbouxExpansion_succ (L : DiscreteHyperbolicOp) {r s : ℕ}
    (A : Fin (s + 2) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ) (N M : ℤ → ℝ) (n m : ℤ)
    (htop : L.backwardDarbouxOp (A (Fin.last (s + 1))) n m = 0) :
    L.backwardDarbouxOp (discreteDarbouxExpansion A B N M) n m =
      discreteDarbouxExpansion (fun i : Fin (s + 1) ↦ L.backwardDarbouxOp (A i.castSucc))
        (backwardShiftCoeffM L B) N M n m := by
  have hlin : L.backwardDarbouxOp (discreteDarbouxExpansion A B N M) n m =
      L.backwardDarbouxOp (discreteDarbouxExpansionN A N) n m +
        L.backwardDarbouxOp (discreteDarbouxExpansionM B M) n m := by
    simp only [L.backwardDarbouxOp_apply, discreteDarbouxExpansion_apply,
      discreteDarbouxExpansionN_apply, discreteDarbouxExpansionM_apply]; ring
  rw [hlin, backwardDarbouxOp_discreteDarbouxExpansionN_succ L A N n m htop,
    backwardDarbouxOp_discreteDarbouxExpansionM, discreteDarbouxExpansion_eq_add]

/-- Action of `L.forwardDarbouxInvOp` on a pure-`N` expansion preserves order `s`. -/
theorem forwardDarbouxInvOp_discreteDarbouxExpansionN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxInvOp (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN (fun i ↦ L.forwardDarbouxInvOp (A i)) N n m := by
  simp only [L.forwardDarbouxInvOp_apply, discreteDarbouxExpansionN_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Action of `L.forwardDarbouxInvOp` on a pure-`M` expansion raises order from `r` to `r + 1`. -/
theorem forwardDarbouxInvOp_discreteDarbouxExpansionM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    L.forwardDarbouxInvOp (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM (forwardInvShiftCoeffM L B) M n m := by
  simp only [L.forwardDarbouxInvOp_apply, discreteDarbouxExpansionM_apply,
    forwardInvShiftCoeffM_apply]
  have hs := sum_shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a n m * B j n m) M m
  have hrew : (∑ j : Fin (r + 1), B j n (m + 1) * M (m + 1 + (j.val : ℤ))) +
      L.a n m * (∑ j : Fin (r + 1), B j n m * M (m + (j.val : ℤ))) =
      ∑ j : Fin (r + 2), shiftPairCoeff (fun j ↦ B j n (m + 1)) (fun j ↦ L.a n m * B j n m) j *
        M (m + (j.val : ℤ)) := by
    rw [← hs, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrew, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Action of `L.backwardDarbouxInvOp` on a pure-`M` expansion preserves order `r`. -/
theorem backwardDarbouxInvOp_discreteDarbouxExpansionM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxInvOp (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM (fun j ↦ L.backwardDarbouxInvOp (B j)) M n m := by
  simp only [L.backwardDarbouxInvOp_apply, discreteDarbouxExpansionM_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `L.backwardDarbouxInvOp` on a pure-`N` expansion raises order from `s` to `s + 1`.
-/
theorem backwardDarbouxInvOp_discreteDarbouxExpansionN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    L.backwardDarbouxInvOp (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN (backwardInvShiftCoeffN L A) N n m := by
  simp only [L.backwardDarbouxInvOp_apply, discreteDarbouxExpansionN_apply,
    backwardInvShiftCoeffN_apply]
  have hs := sum_shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n m * A i n m) N n
  have hrew : (∑ i : Fin (s + 1), A i (n + 1) m * N (n + 1 + (i.val : ℤ))) +
      L.b n m * (∑ i : Fin (s + 1), A i n m * N (n + (i.val : ℤ))) =
      ∑ i : Fin (s + 2), shiftPairCoeff (fun i ↦ A i (n + 1) m) (fun i ↦ L.b n m * A i n m) i *
        N (n + (i.val : ℤ)) := by
    rw [← hs, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrew, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma eval_discreteDarbouxExpansionM (L : DiscreteHyperbolicOp) {r : ℕ}
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (M : ℤ → ℝ) (n m : ℤ) :
    L.eval (discreteDarbouxExpansionM B M) n m =
      discreteDarbouxExpansionM (evalCoeffM L B) M n m := by
  simp only [L.eval_apply, discreteDarbouxExpansionM_apply]
  have hs := sum_shiftPairCoeff (fun j ↦ B j (n + 1) (m + 1) + L.b n m * B j n (m + 1))
    (fun j ↦ L.a n m * B j (n + 1) m + L.c n m * B j n m) M m
  change _ = ∑ j : Fin (r + 2), shiftPairCoeff _ _ j * M (m + (j.val : ℤ))
  rw [← hs]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma eval_discreteDarbouxExpansionN (L : DiscreteHyperbolicOp) {s : ℕ}
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (N : ℤ → ℝ) (n m : ℤ) :
    L.eval (discreteDarbouxExpansionN A N) n m =
      discreteDarbouxExpansionN (evalCoeffN L A) N n m := by
  simp only [L.eval_apply, discreteDarbouxExpansionN_apply]
  have hs := sum_shiftPairCoeff (fun i ↦ A i (n + 1) (m + 1) + L.a n m * A i (n + 1) m)
    (fun i ↦ L.b n m * A i n (m + 1) + L.c n m * A i n m) N n
  change _ = ∑ i : Fin (s + 2), shiftPairCoeff _ _ i * N (n + (i.val : ℤ))
  rw [← hs]; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by ring

/-! ## 3. Cascade Shifting and Non-Degeneracy Helpers -/

private lemma laplaceSeriesPos_shift (L₀ : DiscreteHyperbolicOp) (j : ℕ) :
    laplaceSeriesPos L₀ (j + 1) = laplaceSeriesPos L₀.laplaceForward j := by
  induction j with
  | zero => simp [laplaceSeriesPos_zero, laplaceSeriesPos_succ]
  | succ j ih => rw [laplaceSeriesPos_succ L₀ (j + 1), ih, ← laplaceSeriesPos_succ]

private lemma laplaceSeriesNeg_shift (L₀ : DiscreteHyperbolicOp) (j : ℕ) :
    laplaceSeriesNeg L₀ (j + 1) = laplaceSeriesNeg L₀.laplaceBackward j := by
  induction j with
  | zero => simp [laplaceSeriesNeg_zero, laplaceSeriesNeg_succ]
  | succ j ih => rw [laplaceSeriesNeg_succ L₀ (j + 1), ih, ← laplaceSeriesNeg_succ]

private lemma cascadeInvPos_shift (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvPos L₀ (j + 1) ψ =
      L₀.forwardDarbouxInvOp (cascadeInvPos L₀.laplaceForward j ψ) := by
  induction j generalizing ψ with
  | zero => simp only [cascadeInvPos_succ, cascadeInvPos_zero, laplaceSeriesPos_zero]
  | succ j ih =>
    rw [cascadeInvPos_succ, ih ((laplaceSeriesPos L₀ (j + 1)).forwardDarbouxInvOp ψ),
      laplaceSeriesPos_shift L₀ j, ← cascadeInvPos_succ]

private lemma cascadeInvNeg_shift (L₀ : DiscreteHyperbolicOp) (j : ℕ) (ψ : ℤ → ℤ → ℝ) :
    cascadeInvNeg L₀ (j + 1) ψ =
      L₀.backwardDarbouxInvOp (cascadeInvNeg L₀.laplaceBackward j ψ) := by
  induction j generalizing ψ with
  | zero => simp only [cascadeInvNeg_succ, cascadeInvNeg_zero, laplaceSeriesNeg_zero]
  | succ j ih =>
    rw [cascadeInvNeg_succ, ih ((laplaceSeriesNeg L₀ (j + 1)).backwardDarbouxInvOp ψ),
      laplaceSeriesNeg_shift L₀ j, ← cascadeInvNeg_succ]

private lemma laplaceSeriesPos_isNonDegenerate {L₀ : DiscreteHyperbolicOp} {r : ℕ}
    (hL₀ : L₀.IsNonDegenerate) (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    ∀ j ≤ r, (laplaceSeriesPos L₀ j).IsNonDegenerate := by
  intro j hj; induction j with
  | zero => simpa [laplaceSeriesPos_zero] using hL₀
  | succ j ih =>
    rw [laplaceSeriesPos_succ]
    exact laplaceForward_isNonDegenerate (ih (Nat.le_of_succ_le hj)) (hh j hj)

private lemma laplaceSeriesNeg_isNonDegenerate {L₀ : DiscreteHyperbolicOp} {s : ℕ}
    (hL₀ : L₀.IsNonDegenerate) (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    ∀ j ≤ s, (laplaceSeriesNeg L₀ j).IsNonDegenerate := by
  intro j hj; induction j with
  | zero => simpa [laplaceSeriesNeg_zero] using hL₀
  | succ j ih =>
    rw [laplaceSeriesNeg_succ]
    exact laplaceBackward_isNonDegenerate (ih (Nat.le_of_succ_le hj)) (hk j hj)

private lemma cascadeInvNeg_add (L₀ : DiscreteHyperbolicOp) (s : ℕ) (φ₁ φ₂ : ℤ → ℤ → ℝ) :
    cascadeInvNeg L₀ s (φ₁ + φ₂) = cascadeInvNeg L₀ s φ₁ + cascadeInvNeg L₀ s φ₂ := by
  induction s generalizing φ₁ φ₂ with
  | zero => rfl
  | succ j ih =>
    simp only [cascadeInvNeg_succ]
    have hstep : (laplaceSeriesNeg L₀ j).backwardDarbouxInvOp (φ₁ + φ₂) =
        (laplaceSeriesNeg L₀ j).backwardDarbouxInvOp φ₁ +
          (laplaceSeriesNeg L₀ j).backwardDarbouxInvOp φ₂ := by
      ext n m; simp only [backwardDarbouxInvOp_apply, Pi.add_apply]; ring
    rw [hstep, ih]

/-! ## 4. Lemma 1 (`\label{www,yyy}`, lines 443–458) -/

private lemma exists_expansionM_cascadeInvPos_homSolH (L₀ : DiscreteHyperbolicOp) (r : ℕ)
    (hL₀ : L₀.IsNonDegenerate) (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    ∃ B : Fin (r + 1) → ℤ → ℤ → ℝ,
      (∀ n m, B 0 n m ≠ 0) ∧ (∀ n m, B (Fin.last r) n m ≠ 0) ∧
      (∀ M : ℤ → ℝ, cascadeInvPos L₀ r ((laplaceSeriesPos L₀ r).homSolH M) =
        discreteDarbouxExpansionM B M) := by
  induction r generalizing L₀ with
  | zero =>
    let B : Fin 1 → ℤ → ℤ → ℝ := fun _ n m ↦ solveRec1D (fun n' ↦ -L₀.b n' (m - 1)) 1 n
    have hBne : ∀ n m, B 0 n m ≠ 0 := fun n m ↦
      solveRec1D_ne_zero (fun n' ↦ neg_ne_zero.mpr (hL₀.2 n' (m - 1))) one_ne_zero n
    refine ⟨B, hBne, hBne, fun M ↦ ?_⟩; ext n m
    simp [cascadeInvPos_zero, laplaceSeriesPos_zero, discreteDarbouxExpansionM_apply, B]
  | succ r ih =>
    have hh0 : ∀ n m, L₀.hInv n m ≠ 0 := fun n m ↦ hh 0 (Nat.zero_lt_succ r) n m
    obtain ⟨B₁, hB₁0, hB₁last, hB₁eq⟩ := ih L₀.laplaceForward
      (laplaceForward_isNonDegenerate hL₀ hh0) fun j hj n m ↦ by
        rw [← laplaceSeriesPos_shift L₀ j]; exact hh (j + 1) (Nat.succ_lt_succ hj) n m
    have hden : ∀ n m, L₀.a n m * L₀.b n (m - 1) * L₀.hInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL₀.1 n m) (hL₀.2 n (m - 1))) (hh0 n m)
    refine ⟨forwardInvShiftCoeffM L₀ B₁, fun n m ↦ ?_, fun n m ↦ ?_, fun M ↦ ?_⟩
    · rw [forwardInvShiftCoeffM_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hden n m)))
        (mul_ne_zero (hL₀.1 n m) (hB₁0 n m))
    · rw [forwardInvShiftCoeffM_last]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hden n m))) (hB₁last n (m + 1))
    · ext n m; rw [cascadeInvPos_shift, laplaceSeriesPos_shift, hB₁eq M,
        forwardDarbouxInvOp_discreteDarbouxExpansionM]

/-- **Lemma 1 (pure-`M` expansion)**: If `L₀` is non-degenerate, `(laplaceSeriesPos L₀ r).hInv`
vanishes identically, and all earlier `hInv` (`j < r`) vanish nowhere, then `L₀ ψ = 0` admits a
solution family `discreteDarbouxExpansionM B M` with `B (Fin.last r)` and `B 0` nowhere zero. -/
theorem exists_expansionM_of_hInv_eq_zero (L₀ : DiscreteHyperbolicOp) (r : ℕ)
    (hL₀ : L₀.IsNonDegenerate) (hr : ∀ n m, (laplaceSeriesPos L₀ r).hInv n m = 0)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) :
    ∃ B : Fin (r + 1) → ℤ → ℤ → ℝ,
      (∀ n m, B (Fin.last r) n m ≠ 0) ∧ (∀ n m, B 0 n m ≠ 0) ∧
      (∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M)) := by
  obtain ⟨B, hB0, hBlast, hBeq⟩ := exists_expansionM_cascadeInvPos_homSolH L₀ r hL₀ hh
  have hnd := laplaceSeriesPos_isNonDegenerate hL₀ hh
  have hLr := hnd r le_rfl
  have hhTr : ∀ n m, (laplaceSeriesPos L₀ r).hTilde n m = 0 := fun n m ↦
    ((laplaceSeriesPos L₀ r).hInv_eq_zero_iff_hTilde_eq_zero (hLr.1 n m) (hLr.2 n (m - 1))).mp
      (hr n m)
  have hden : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m *
      (laplaceSeriesPos L₀ j).b n (m - 1) * (laplaceSeriesPos L₀ j).hInv n m ≠ 0 :=
    fun j hj n m ↦ mul_ne_zero (mul_ne_zero ((hnd j hj.le).1 n m)
      ((hnd j hj.le).2 n (m - 1))) (hh j hj n m)
  refine ⟨B, hBlast, hB0, fun M ↦ ?_⟩; rw [← hBeq M]
  exact ((laplaceSeriesPos L₀ r).isSolution_homSolH_of_hTilde_eq_zero hLr.2 hhTr M).cascadeInvPos
    hden

private lemma exists_expansionN_cascadeInvNeg_homSolK (L₀ : DiscreteHyperbolicOp) (s : ℕ)
    (hL₀ : L₀.IsNonDegenerate) (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    ∃ A : Fin (s + 1) → ℤ → ℤ → ℝ,
      (∀ n m, A 0 n m ≠ 0) ∧ (∀ n m, A (Fin.last s) n m ≠ 0) ∧
      (∀ N : ℤ → ℝ, cascadeInvNeg L₀ s ((laplaceSeriesNeg L₀ s).homSolK N) =
        discreteDarbouxExpansionN A N) := by
  induction s generalizing L₀ with
  | zero =>
    let A : Fin 1 → ℤ → ℤ → ℝ := fun _ n m ↦ solveRec1D (fun m' ↦ -L₀.a (n - 1) m') 1 m
    have hAne : ∀ n m, A 0 n m ≠ 0 := fun n m ↦
      solveRec1D_ne_zero (fun m' ↦ neg_ne_zero.mpr (hL₀.1 (n - 1) m')) one_ne_zero m
    refine ⟨A, hAne, hAne, fun N ↦ ?_⟩; ext n m
    simp [cascadeInvNeg_zero, laplaceSeriesNeg_zero, discreteDarbouxExpansionN_apply, A]
  | succ s ih =>
    have hk0 : ∀ n m, L₀.kInv n m ≠ 0 := fun n m ↦ hk 0 (Nat.zero_lt_succ s) n m
    obtain ⟨A₁, hA₁0, hA₁last, hA₁eq⟩ := ih L₀.laplaceBackward
      (laplaceBackward_isNonDegenerate hL₀ hk0) fun j hj n m ↦ by
        rw [← laplaceSeriesNeg_shift L₀ j]; exact hk (j + 1) (Nat.succ_lt_succ hj) n m
    have hden : ∀ n m, L₀.a (n - 1) m * L₀.b n m * L₀.kInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL₀.1 (n - 1) m) (hL₀.2 n m)) (hk0 n m)
    refine ⟨backwardInvShiftCoeffN L₀ A₁, fun n m ↦ ?_, fun n m ↦ ?_, fun N ↦ ?_⟩
    · rw [backwardInvShiftCoeffN_zero]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hden n m)))
        (mul_ne_zero (hL₀.2 n m) (hA₁0 n m))
    · rw [backwardInvShiftCoeffN_last]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hden n m))) (hA₁last (n + 1) m)
    · ext n m; rw [cascadeInvNeg_shift, laplaceSeriesNeg_shift, hA₁eq N,
        backwardDarbouxInvOp_discreteDarbouxExpansionN]

/-- **Lemma 1 (pure-`N` expansion)**: If `L₀` is non-degenerate, `(laplaceSeriesNeg L₀ s).kInv`
vanishes identically, and all earlier `kInv` (`j < s`) vanish nowhere, then `L₀ ψ = 0` admits a
solution family `discreteDarbouxExpansionN A N` with `A (Fin.last s)` and `A 0` nowhere zero. -/
theorem exists_expansionN_of_kInv_eq_zero (L₀ : DiscreteHyperbolicOp) (s : ℕ)
    (hL₀ : L₀.IsNonDegenerate) (hs : ∀ n m, (laplaceSeriesNeg L₀ s).kInv n m = 0)
    (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) :
    ∃ A : Fin (s + 1) → ℤ → ℤ → ℝ,
      (∀ n m, A (Fin.last s) n m ≠ 0) ∧ (∀ n m, A 0 n m ≠ 0) ∧
      (∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N)) := by
  obtain ⟨A, hA0, hAlast, hAeq⟩ := exists_expansionN_cascadeInvNeg_homSolK L₀ s hL₀ hk
  have hnd := laplaceSeriesNeg_isNonDegenerate hL₀ hk
  have hLs := hnd s le_rfl
  have hkTs : ∀ n m, (laplaceSeriesNeg L₀ s).kTilde n m = 0 := fun n m ↦
    ((laplaceSeriesNeg L₀ s).kInv_eq_zero_iff_kTilde_eq_zero (hLs.1 (n - 1) m) (hLs.2 n m)).mp
      (hs n m)
  have hden : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).a (n - 1) m *
      (laplaceSeriesNeg L₀ j).b n m * (laplaceSeriesNeg L₀ j).kInv n m ≠ 0 :=
    fun j hj n m ↦ mul_ne_zero (mul_ne_zero ((hnd j hj.le).1 (n - 1) m)
      ((hnd j hj.le).2 n m)) (hk j hj n m)
  refine ⟨A, hAlast, hA0, fun N ↦ ?_⟩; rw [← hAeq N]
  exact ((laplaceSeriesNeg L₀ s).isSolution_homSolK_of_kTilde_eq_zero hLs.1 hkTs N).cascadeInvNeg
    hden

/-! ## 5. Lemma 2 (`\label{le2}`, lines 463–504) -/

private lemma evalCoeffM_eq_zero {L₀ : DiscreteHyperbolicOp} {r : ℕ}
    {B : Fin (r + 1) → ℤ → ℤ → ℝ}
    (hsol : ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M)) :
    ∀ k : Fin (r + 2), ∀ n m : ℤ, evalCoeffM L₀ B k n m = 0 := fun k n m ↦ by
  refine eq_zero_of_sum_shiftM_eq_zero (fun M n' m' ↦ ?_) k n m
  rw [← discreteDarbouxExpansionM_apply, ← eval_discreteDarbouxExpansionM]
  exact hsol M n' m'

private lemma evalCoeffN_eq_zero {L₀ : DiscreteHyperbolicOp} {s : ℕ}
    {A : Fin (s + 1) → ℤ → ℤ → ℝ}
    (hsol : ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N)) :
    ∀ k : Fin (s + 2), ∀ n m : ℤ, evalCoeffN L₀ A k n m = 0 := fun k n m ↦ by
  refine eq_zero_of_sum_shiftN_eq_zero (fun N n' m' ↦ ?_) k n m
  rw [← discreteDarbouxExpansionN_apply, ← eval_discreteDarbouxExpansionN]
  exact hsol N n' m'

private lemma forwardDarbouxOp_last_eq_zero {L₀ : DiscreteHyperbolicOp} {r : ℕ}
    {B : Fin (r + 1) → ℤ → ℤ → ℝ}
    (heval : ∀ k : Fin (r + 2), ∀ n m : ℤ, evalCoeffM L₀ B k n m = 0) (n m : ℤ) :
    L₀.forwardDarbouxOp (B (Fin.last r)) n m = 0 := by
  have h0 := heval (Fin.last (r + 1)) n (m - 1)
  change shiftPairCoeff _ _ (Fin.last (r + 1)) = 0 at h0
  rw [shiftPairCoeff_last] at h0; simpa [L₀.forwardDarbouxOp_apply] using h0

private lemma backwardDarbouxOp_last_eq_zero {L₀ : DiscreteHyperbolicOp} {s : ℕ}
    {A : Fin (s + 1) → ℤ → ℤ → ℝ}
    (heval : ∀ k : Fin (s + 2), ∀ n m : ℤ, evalCoeffN L₀ A k n m = 0) (n m : ℤ) :
    L₀.backwardDarbouxOp (A (Fin.last s)) n m = 0 := by
  have h0 := heval (Fin.last (s + 1)) (n - 1) m
  change shiftPairCoeff _ _ (Fin.last (s + 1)) = 0 at h0
  rw [shiftPairCoeff_last] at h0; simpa [L₀.backwardDarbouxOp_apply] using h0

private lemma forwardDarbouxOp_penult_eq {L₀ : DiscreteHyperbolicOp} {r : ℕ}
    {B : Fin (r + 2) → ℤ → ℤ → ℝ}
    (heval : ∀ k : Fin (r + 3), ∀ n m : ℤ, evalCoeffM L₀ B k n m = 0) (n m : ℤ) :
    L₀.forwardDarbouxOp (B (Fin.last r).castSucc) n m =
      -L₀.hTilde n (m - 1) * B (Fin.last (r + 1)) n (m - 1) := by
  have htop := forwardDarbouxOp_last_eq_zero heval n (m - 1)
  rw [L₀.forwardDarbouxOp_apply] at htop
  have hpen := heval ⟨r + 1, by omega⟩ n (m - 1)
  simp only [evalCoeffM, shiftPairCoeff_apply, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
    sub_add_cancel, Nat.lt_succ_self, ↓reduceDIte] at hpen
  have hcast : (⟨r, by omega⟩ : Fin (r + 2)) = (Fin.last r).castSucc := by ext; simp [Fin.last]
  have hlast : (⟨r + 1, by omega⟩ : Fin (r + 2)) = Fin.last (r + 1) := by ext; simp [Fin.last]
  rw [hcast, hlast] at hpen
  rw [L₀.forwardDarbouxOp_apply, L₀.hTilde_apply]
  have hsub : B (Fin.last (r + 1)) (n + 1) (m - 1) =
      -L₀.b n (m - 1 - 1) * B (Fin.last (r + 1)) n (m - 1) := by linarith
  rw [hsub] at hpen; linarith

private lemma backwardDarbouxOp_penult_eq {L₀ : DiscreteHyperbolicOp} {s : ℕ}
    {A : Fin (s + 2) → ℤ → ℤ → ℝ}
    (heval : ∀ k : Fin (s + 3), ∀ n m : ℤ, evalCoeffN L₀ A k n m = 0) (n m : ℤ) :
    L₀.backwardDarbouxOp (A (Fin.last s).castSucc) n m =
      -L₀.kTilde (n - 1) m * A (Fin.last (s + 1)) (n - 1) m := by
  have htop := backwardDarbouxOp_last_eq_zero heval (n - 1) m
  rw [L₀.backwardDarbouxOp_apply] at htop
  have hpen := heval ⟨s + 1, by omega⟩ (n - 1) m
  simp only [evalCoeffN, shiftPairCoeff_apply, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel,
    sub_add_cancel, Nat.lt_succ_self, ↓reduceDIte] at hpen
  have hcast : (⟨s, by omega⟩ : Fin (s + 2)) = (Fin.last s).castSucc := by ext; simp [Fin.last]
  have hlast : (⟨s + 1, by omega⟩ : Fin (s + 2)) = Fin.last (s + 1) := by ext; simp [Fin.last]
  rw [hcast, hlast] at hpen
  rw [L₀.backwardDarbouxOp_apply, L₀.kTilde_apply]
  have hsub : A (Fin.last (s + 1)) (n - 1) (m + 1) =
      -L₀.a (n - 1 - 1) m * A (Fin.last (s + 1)) (n - 1) m := by linarith
  rw [hsub] at hpen; linarith

/-- **Lemma 2 (positive Laplace series termination)**: If `L₀` is non-degenerate and admits a
solution family `discreteDarbouxExpansionM B M` of order `r` with `B (Fin.last r)` nowhere zero
(and each earlier `hInv` either identically zero or nowhere zero), then `h_p = 0` for some
`p ≤ r`, with `h_j ≠ 0` everywhere for all `j < p`. -/
theorem exists_hInv_eq_zero_le_of_expansionM (L₀ : DiscreteHyperbolicOp) (r : ℕ)
    (B : Fin (r + 1) → ℤ → ℤ → ℝ) (hL₀ : L₀.IsNonDegenerate)
    (hBtop : ∀ n m, B (Fin.last r) n m ≠ 0)
    (hsol : ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M))
    (hh_dich : ∀ j < r,
      (∀ n m, (laplaceSeriesPos L₀ j).hInv n m = 0) ∨
        (∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0)) :
    ∃ p ≤ r,
      (∀ n m, (laplaceSeriesPos L₀ p).hInv n m = 0) ∧
        (∀ j < p, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) := by
  induction r generalizing L₀ with
  | zero =>
    refine ⟨0, le_rfl, fun n m ↦ ?_, fun j hj ↦ by omega⟩
    have hev := evalCoeffM_eq_zero hsol
    have h0 := hev 0 n m
    change shiftPairCoeff _ _ 0 = 0 at h0
    rw [shiftPairCoeff_zero] at h0
    have htop := forwardDarbouxOp_last_eq_zero hev n m
    rw [L₀.forwardDarbouxOp_apply] at htop
    have hsub : B 0 (n + 1) m = -L₀.b n (m - 1) * B 0 n m := by
      have h0' : B (Fin.last 0) (n + 1) m + L₀.b n (m - 1) * B (Fin.last 0) n m = 0 := htop
      change B 0 (n + 1) m + L₀.b n (m - 1) * B 0 n m = 0 at h0'; linarith
    rw [hsub] at h0
    have hmul : L₀.hTilde n m * B 0 n m = 0 := by rw [L₀.hTilde_apply]; linarith
    exact (L₀.hInv_eq_zero_iff_hTilde_eq_zero (hL₀.1 n m) (hL₀.2 n (m - 1))).mpr
      ((mul_eq_zero.mp hmul).resolve_right (hBtop n m))
  | succ r ih =>
    rcases hh_dich 0 (Nat.zero_lt_succ r) with hh0 | hh0
    · exact ⟨0, Nat.zero_le _, hh0, fun j hj ↦ by omega⟩
    · have hhT : ∀ n m, L₀.hTilde n m ≠ 0 := fun n m ↦ by
        rw [L₀.hTilde_eq_mul_hInv (hL₀.1 n m) (hL₀.2 n (m - 1))]
        exact mul_ne_zero (mul_ne_zero (hL₀.1 n m) (hL₀.2 n (m - 1))) (hh0 n m)
      have hev := evalCoeffM_eq_zero hsol
      have htop := forwardDarbouxOp_last_eq_zero hev
      let B₁ : Fin (r + 1) → ℤ → ℤ → ℝ := fun j ↦ L₀.forwardDarbouxOp (B j.castSucc)
      have hB₁top : ∀ n m, B₁ (Fin.last r) n m ≠ 0 := fun n m ↦ by
        change L₀.forwardDarbouxOp (B (Fin.last r).castSucc) n m ≠ 0
        rw [forwardDarbouxOp_penult_eq hev n m]
        exact mul_ne_zero (neg_ne_zero.mpr (hhT n (m - 1))) (hBtop n (m - 1))
      have hsol₁ : ∀ M : ℤ → ℝ, L₀.laplaceForward.IsSolution (discreteDarbouxExpansionM B₁ M) :=
        fun M ↦ by
          have hrew : discreteDarbouxExpansionM B₁ M =
              L₀.forwardDarbouxOp (discreteDarbouxExpansionM B M) := by
            ext n m
            exact (forwardDarbouxOp_discreteDarbouxExpansionM_succ L₀ B M n m (htop n m)).symm
          rw [hrew]; exact (hsol M).forwardDarbouxOp hhT
      have hh₁_dich : ∀ j < r,
          (∀ n m, (laplaceSeriesPos L₀.laplaceForward j).hInv n m = 0) ∨
            (∀ n m, (laplaceSeriesPos L₀.laplaceForward j).hInv n m ≠ 0) := fun j hj ↦ by
        rw [← laplaceSeriesPos_shift L₀ j]; exact hh_dich (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨p, hp, hhp, hlt⟩ :=
        ih L₀.laplaceForward B₁ (laplaceForward_isNonDegenerate hL₀ hh0) hB₁top hsol₁ hh₁_dich
      refine ⟨p + 1, Nat.succ_le_succ hp, ?_, fun j hj ↦ ?_⟩
      · rw [laplaceSeriesPos_shift]; exact hhp
      · cases j with
        | zero => exact hh0
        | succ j => rw [laplaceSeriesPos_shift]; exact hlt j (Nat.lt_of_succ_lt_succ hj)

/-- **Lemma 2 (negative Laplace series termination)**: If `L₀` is non-degenerate and admits a
solution family `discreteDarbouxExpansionN A N` of order `s` with `A (Fin.last s)` nowhere zero
(and each earlier `kInv` either identically zero or nowhere zero), then `k_{-q} = 0` for some
`q ≤ s`, with `k_{-j} ≠ 0` everywhere for all `j < q`. -/
theorem exists_kInv_eq_zero_le_of_expansionN (L₀ : DiscreteHyperbolicOp) (s : ℕ)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (hL₀ : L₀.IsNonDegenerate)
    (hAtop : ∀ n m, A (Fin.last s) n m ≠ 0)
    (hsol : ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N))
    (hk_dich : ∀ j < s,
      (∀ n m, (laplaceSeriesNeg L₀ j).kInv n m = 0) ∨
        (∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0)) :
    ∃ q ≤ s,
      (∀ n m, (laplaceSeriesNeg L₀ q).kInv n m = 0) ∧
        (∀ j < q, ∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0) := by
  induction s generalizing L₀ with
  | zero =>
    refine ⟨0, le_rfl, fun n m ↦ ?_, fun j hj ↦ by omega⟩
    have hev := evalCoeffN_eq_zero hsol
    have h0 := hev 0 n m
    change shiftPairCoeff _ _ 0 = 0 at h0
    rw [shiftPairCoeff_zero] at h0
    have htop := backwardDarbouxOp_last_eq_zero hev n m
    rw [L₀.backwardDarbouxOp_apply] at htop
    have hsub : A 0 n (m + 1) = -L₀.a (n - 1) m * A 0 n m := by
      have h0' : A (Fin.last 0) n (m + 1) + L₀.a (n - 1) m * A (Fin.last 0) n m = 0 := htop
      change A 0 n (m + 1) + L₀.a (n - 1) m * A 0 n m = 0 at h0'; linarith
    rw [hsub] at h0
    have hmul : L₀.kTilde n m * A 0 n m = 0 := by rw [L₀.kTilde_apply]; linarith
    exact (L₀.kInv_eq_zero_iff_kTilde_eq_zero (hL₀.1 (n - 1) m) (hL₀.2 n m)).mpr
      ((mul_eq_zero.mp hmul).resolve_right (hAtop n m))
  | succ s ih =>
    rcases hk_dich 0 (Nat.zero_lt_succ s) with hk0 | hk0
    · exact ⟨0, Nat.zero_le _, hk0, fun j hj ↦ by omega⟩
    · have hkT : ∀ n m, L₀.kTilde n m ≠ 0 := fun n m ↦ by
        rw [L₀.kTilde_eq_mul_kInv (hL₀.1 (n - 1) m) (hL₀.2 n m)]
        exact mul_ne_zero (mul_ne_zero (hL₀.1 (n - 1) m) (hL₀.2 n m)) (hk0 n m)
      have hev := evalCoeffN_eq_zero hsol
      have htop := backwardDarbouxOp_last_eq_zero hev
      let A₁ : Fin (s + 1) → ℤ → ℤ → ℝ := fun i ↦ L₀.backwardDarbouxOp (A i.castSucc)
      have hA₁top : ∀ n m, A₁ (Fin.last s) n m ≠ 0 := fun n m ↦ by
        change L₀.backwardDarbouxOp (A (Fin.last s).castSucc) n m ≠ 0
        rw [backwardDarbouxOp_penult_eq hev n m]
        exact mul_ne_zero (neg_ne_zero.mpr (hkT (n - 1) m)) (hAtop (n - 1) m)
      have hsol₁ : ∀ N : ℤ → ℝ, L₀.laplaceBackward.IsSolution (discreteDarbouxExpansionN A₁ N) :=
        fun N ↦ by
          have hrew : discreteDarbouxExpansionN A₁ N =
              L₀.backwardDarbouxOp (discreteDarbouxExpansionN A N) := by
            ext n m
            exact (backwardDarbouxOp_discreteDarbouxExpansionN_succ L₀ A N n m (htop n m)).symm
          rw [hrew]; exact (hsol N).backwardDarbouxOp hkT
      have hk₁_dich : ∀ j < s,
          (∀ n m, (laplaceSeriesNeg L₀.laplaceBackward j).kInv n m = 0) ∨
            (∀ n m, (laplaceSeriesNeg L₀.laplaceBackward j).kInv n m ≠ 0) := fun j hj ↦ by
        rw [← laplaceSeriesNeg_shift L₀ j]; exact hk_dich (j + 1) (Nat.succ_lt_succ hj)
      obtain ⟨q, hq, hkq, hlt⟩ :=
        ih L₀.laplaceBackward A₁ (laplaceBackward_isNonDegenerate hL₀ hk0) hA₁top hsol₁ hk₁_dich
      refine ⟨q + 1, Nat.succ_le_succ hq, ?_, fun j hj ↦ ?_⟩
      · rw [laplaceSeriesNeg_shift]; exact hkq
      · cases j with
        | zero => exact hk0
        | succ j => rw [laplaceSeriesNeg_shift]; exact hlt j (Nat.lt_of_succ_lt_succ hj)

/-! ## 6. Lemma 3 (`\label{le3,vvv}`, lines 505–563) -/

/-- **Lemma 3 (forward Laplace shift)**: If `L₀` is non-degenerate, `L₀.hInv` vanishes nowhere,
and the general solution of `L₀ ψ = 0` has the form `discreteDarbouxExpansion A B N M` of orders
`(s, r + 1)` with boundary coefficients nowhere zero, then the general solution of
`L₀.laplaceForward φ = 0` has orders `(s + 1, r)` with boundary coefficients nowhere zero. -/
theorem laplaceForward_general_expansion_of_general_expansion
    (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 2) → ℤ → ℤ → ℝ)
    (hL₀ : L₀.IsNonDegenerate) (hh : ∀ n m, L₀.hInv n m ≠ 0)
    (hA0 : ∀ n m, A 0 n m ≠ 0) (hAs : ∀ n m, A (Fin.last s) n m ≠ 0)
    (hB0 : ∀ n m, B 0 n m ≠ 0) (hBr : ∀ n m, B (Fin.last (r + 1)) n m ≠ 0)
    (hgen : ∀ ψ : ℤ → ℤ → ℝ,
      L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) :
    ∃ (Ahat : Fin (s + 2) → ℤ → ℤ → ℝ) (Bhat : Fin (r + 1) → ℤ → ℤ → ℝ),
      (∀ n m, Ahat 0 n m ≠ 0) ∧ (∀ n m, Ahat (Fin.last (s + 1)) n m ≠ 0) ∧
      (∀ n m, Bhat 0 n m ≠ 0) ∧ (∀ n m, Bhat (Fin.last r) n m ≠ 0) ∧
      (∀ φ : ℤ → ℤ → ℝ,
        L₀.laplaceForward.IsSolution φ ↔
          ∃ N M : ℤ → ℝ, φ = discreteDarbouxExpansion Ahat Bhat N M) := by
  have hhT : ∀ n m, L₀.hTilde n m ≠ 0 := fun n m ↦ by
    rw [L₀.hTilde_eq_mul_hInv (hL₀.1 n m) (hL₀.2 n (m - 1))]
    exact mul_ne_zero (mul_ne_zero (hL₀.1 n m) (hL₀.2 n (m - 1))) (hh n m)
  have hsolM : ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M) := fun M ↦ by
    have heq : discreteDarbouxExpansionM B M = discreteDarbouxExpansion A B 0 M := by
      ext n m; exact (discreteDarbouxExpansion_zero_left A B M n m).symm
    rw [heq]; exact (hgen _).mpr ⟨0, M, rfl⟩
  have hev := evalCoeffM_eq_zero hsolM
  have htop := forwardDarbouxOp_last_eq_zero hev
  let Ahat := forwardShiftCoeffN L₀ A
  let Bhat : Fin (r + 1) → ℤ → ℤ → ℝ := fun j ↦ L₀.forwardDarbouxOp (B j.castSucc)
  refine ⟨Ahat, Bhat, fun n m ↦ ?_, fun n m ↦ ?_, fun n m ↦ ?_, fun n m ↦ ?_, fun φ ↦ ?_⟩
  · dsimp only [Ahat]; rw [forwardShiftCoeffN_zero]; exact mul_ne_zero (hL₀.2 n (m - 1)) (hA0 n m)
  · dsimp only [Ahat]; rw [forwardShiftCoeffN_last]; exact hAs (n + 1) m
  · have h0 := hev 0 n m
    change shiftPairCoeff _ _ 0 = 0 at h0
    rw [shiftPairCoeff_zero] at h0
    have hB0eq : L₀.a n m * Bhat 0 n m = -L₀.hTilde n m * B 0 n m := by
      dsimp only [Bhat]; simp only [Fin.castSucc_zero, L₀.forwardDarbouxOp_apply, L₀.hTilde_apply]
      linarith
    exact (mul_ne_zero_iff.mp (hB0eq ▸ mul_ne_zero (neg_ne_zero.mpr (hhT n m)) (hB0 n m))).2
  · change L₀.forwardDarbouxOp (B (Fin.last r).castSucc) n m ≠ 0
    rw [forwardDarbouxOp_penult_eq hev n m]
    exact mul_ne_zero (neg_ne_zero.mpr (hhT n (m - 1))) (hBr n (m - 1))
  · have hden : ∀ n m, L₀.a n m * L₀.b n (m - 1) * L₀.hInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL₀.1 n m) (hL₀.2 n (m - 1))) (hh n m)
    constructor
    · intro hφ
      obtain ⟨N, M, hNM⟩ := (hgen (L₀.forwardDarbouxInvOp φ)).mp (hφ.forwardDarbouxInvOp hden)
      refine ⟨N, M, ?_⟩; ext n m
      rw [← L₀.forwardDarbouxOp_forwardDarbouxInvOp hφ hden n m, hNM]
      exact forwardDarbouxOp_discreteDarbouxExpansion_succ L₀ A B N M n m (htop n m)
    · rintro ⟨N, M, rfl⟩
      have hrew : discreteDarbouxExpansion Ahat Bhat N M =
          L₀.forwardDarbouxOp (discreteDarbouxExpansion A B N M) := by
        ext n m
        exact (forwardDarbouxOp_discreteDarbouxExpansion_succ L₀ A B N M n m (htop n m)).symm
      rw [hrew]; exact ((hgen _).mpr ⟨N, M, rfl⟩).forwardDarbouxOp hhT

/-- **Lemma 3 (backward Laplace shift)**: If `L₀` is non-degenerate, `L₀.kInv` vanishes nowhere,
and the general solution of `L₀ ψ = 0` has the form `discreteDarbouxExpansion A B N M` of orders
`(s + 1, r)` with boundary coefficients nowhere zero, then the general solution of
`L₀.laplaceBackward φ = 0` has orders `(s, r + 1)` with boundary coefficients nowhere zero. -/
theorem laplaceBackward_general_expansion_of_general_expansion
    (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (s + 2) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hL₀ : L₀.IsNonDegenerate) (hk : ∀ n m, L₀.kInv n m ≠ 0)
    (hA0 : ∀ n m, A 0 n m ≠ 0) (hAs : ∀ n m, A (Fin.last (s + 1)) n m ≠ 0)
    (hB0 : ∀ n m, B 0 n m ≠ 0) (hBr : ∀ n m, B (Fin.last r) n m ≠ 0)
    (hgen : ∀ ψ : ℤ → ℤ → ℝ,
      L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) :
    ∃ (Atilde : Fin (s + 1) → ℤ → ℤ → ℝ) (Btilde : Fin (r + 2) → ℤ → ℤ → ℝ),
      (∀ n m, Atilde 0 n m ≠ 0) ∧ (∀ n m, Atilde (Fin.last s) n m ≠ 0) ∧
      (∀ n m, Btilde 0 n m ≠ 0) ∧ (∀ n m, Btilde (Fin.last (r + 1)) n m ≠ 0) ∧
      (∀ φ : ℤ → ℤ → ℝ,
        L₀.laplaceBackward.IsSolution φ ↔
          ∃ N M : ℤ → ℝ, φ = discreteDarbouxExpansion Atilde Btilde N M) := by
  have hkT : ∀ n m, L₀.kTilde n m ≠ 0 := fun n m ↦ by
    rw [L₀.kTilde_eq_mul_kInv (hL₀.1 (n - 1) m) (hL₀.2 n m)]
    exact mul_ne_zero (mul_ne_zero (hL₀.1 (n - 1) m) (hL₀.2 n m)) (hk n m)
  have hsolN : ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N) := fun N ↦ by
    have heq : discreteDarbouxExpansionN A N = discreteDarbouxExpansion A B N 0 := by
      ext n m; exact (discreteDarbouxExpansion_zero_right A B N n m).symm
    rw [heq]; exact (hgen _).mpr ⟨N, 0, rfl⟩
  have hev := evalCoeffN_eq_zero hsolN
  have htop := backwardDarbouxOp_last_eq_zero hev
  let Atilde : Fin (s + 1) → ℤ → ℤ → ℝ := fun i ↦ L₀.backwardDarbouxOp (A i.castSucc)
  let Btilde := backwardShiftCoeffM L₀ B
  refine ⟨Atilde, Btilde, fun n m ↦ ?_, fun n m ↦ ?_, fun n m ↦ ?_, fun n m ↦ ?_, fun φ ↦ ?_⟩
  · have h0 := hev 0 n m
    change shiftPairCoeff _ _ 0 = 0 at h0
    rw [shiftPairCoeff_zero] at h0
    have hA0eq : L₀.b n m * Atilde 0 n m = -L₀.kTilde n m * A 0 n m := by
      dsimp only [Atilde]
      simp only [Fin.castSucc_zero, L₀.backwardDarbouxOp_apply, L₀.kTilde_apply]; linarith
    exact (mul_ne_zero_iff.mp (hA0eq ▸ mul_ne_zero (neg_ne_zero.mpr (hkT n m)) (hA0 n m))).2
  · change L₀.backwardDarbouxOp (A (Fin.last s).castSucc) n m ≠ 0
    rw [backwardDarbouxOp_penult_eq hev n m]
    exact mul_ne_zero (neg_ne_zero.mpr (hkT (n - 1) m)) (hAs (n - 1) m)
  · dsimp only [Btilde]; rw [backwardShiftCoeffM_zero]
    exact mul_ne_zero (hL₀.1 (n - 1) m) (hB0 n m)
  · dsimp only [Btilde]; rw [backwardShiftCoeffM_last]; exact hBr n (m + 1)
  · have hden : ∀ n m, L₀.a (n - 1) m * L₀.b n m * L₀.kInv n m ≠ 0 := fun n m ↦
      mul_ne_zero (mul_ne_zero (hL₀.1 (n - 1) m) (hL₀.2 n m)) (hk n m)
    constructor
    · intro hφ
      obtain ⟨N, M, hNM⟩ := (hgen (L₀.backwardDarbouxInvOp φ)).mp (hφ.backwardDarbouxInvOp hden)
      refine ⟨N, M, ?_⟩; ext n m
      rw [← L₀.backwardDarbouxOp_backwardDarbouxInvOp hφ hden n m, hNM]
      exact backwardDarbouxOp_discreteDarbouxExpansion_succ L₀ A B N M n m (htop n m)
    · rintro ⟨N, M, rfl⟩
      have hrew : discreteDarbouxExpansion Atilde Btilde N M =
          L₀.backwardDarbouxOp (discreteDarbouxExpansion A B N M) := by
        ext n m
        exact (backwardDarbouxOp_discreteDarbouxExpansion_succ L₀ A B N M n m (htop n m)).symm
      rw [hrew]; exact ((hgen _).mpr ⟨N, M, rfl⟩).backwardDarbouxOp hkT

/-! ## 7. Higher-Order 1D Solver and Theorem 6 (`\label{thsol}`, lines 564–600) -/

private noncomputable def solveHigherOrderPos {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) :
    ℕ → ℝ
  | n =>
    if n < k + 1 then 0
    else
      let t := n - (k + 1)
      (f (t : ℤ) - ∑ j : Fin (k + 1),
        C j.castSucc (t : ℤ) * solveHigherOrderPos C f (t + j.val)) /
          C (Fin.last (k + 1)) (t : ℤ)
termination_by n => n

private noncomputable def solveHigherOrderNeg {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) :
    ℕ → ℝ
  | t =>
    (f (Int.negSucc t) - ∑ j : Fin (k + 1),
      C j.succ (Int.negSucc t) *
        (if t ≤ j.val then solveHigherOrderPos C f (j.val - t)
         else solveHigherOrderNeg C f (t - j.val - 1))) /
      C 0 (Int.negSucc t)
termination_by t => t

private noncomputable def solveHigherOrder1D {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ) :
    ℤ → ℝ
  | Int.ofNat n => solveHigherOrderPos C f n
  | Int.negSucc t => solveHigherOrderNeg C f t

private lemma exists_solveHigherOrder1D {k : ℕ} (C : Fin (k + 2) → ℤ → ℝ) (f : ℤ → ℝ)
    (hC0 : ∀ m, C 0 m ≠ 0) (hClast : ∀ m, C (Fin.last (k + 1)) m ≠ 0) :
    ∃ M : ℤ → ℝ, ∀ m : ℤ, ∑ j : Fin (k + 2), C j m * M (m + (j.val : ℤ)) = f m := by
  refine ⟨solveHigherOrder1D C f, fun m ↦ ?_⟩
  cases m with
  | ofNat t =>
    rw [Fin.sum_univ_castSucc]
    have hnot : ¬ t + (k + 1) < k + 1 := by omega
    have hrec : solveHigherOrderPos C f (t + (k + 1)) =
        (f (t : ℤ) - ∑ j : Fin (k + 1),
          C j.castSucc (t : ℤ) * solveHigherOrderPos C f (t + j.val)) /
            C (Fin.last (k + 1)) (t : ℤ) := by
      rw [solveHigherOrderPos]; simp only [hnot, ↓reduceIte, Nat.add_sub_cancel]
    have hsum : (∑ j : Fin (k + 1), C j.castSucc (Int.ofNat t) *
          solveHigherOrder1D C f (Int.ofNat t + (j.castSucc.val : ℤ))) =
        ∑ j : Fin (k + 1), C j.castSucc (t : ℤ) * solveHigherOrderPos C f (t + j.val) :=
      Finset.sum_congr rfl fun j _ ↦ by
        change C j.castSucc (t : ℤ) * solveHigherOrder1D C f (Int.ofNat (t + j.val)) = _; rfl
    change _ + C (Fin.last (k + 1)) (t : ℤ) *
      solveHigherOrder1D C f (Int.ofNat (t + (k + 1))) = f (t : ℤ)
    rw [hsum]; change _ + C (Fin.last (k + 1)) (t : ℤ) * solveHigherOrderPos C f (t + (k + 1)) = _
    rw [hrec]; field_simp [hClast (t : ℤ)]; ring
  | negSucc t =>
    rw [Fin.sum_univ_succ]
    have h0 : solveHigherOrder1D C f (Int.negSucc t + ((0 : Fin (k + 2)).val : ℤ)) =
        solveHigherOrderNeg C f t := by simp only [Fin.val_zero, Int.ofNat_zero, add_zero]; rfl
    have hrec : solveHigherOrderNeg C f t =
        (f (Int.negSucc t) - ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then solveHigherOrderPos C f (j.val - t)
           else solveHigherOrderNeg C f (t - j.val - 1))) / C 0 (Int.negSucc t) := by
      conv_lhs => rw [solveHigherOrderNeg]
    have hsum : (∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          solveHigherOrder1D C f (Int.negSucc t + (j.succ.val : ℤ))) =
        ∑ j : Fin (k + 1), C j.succ (Int.negSucc t) *
          (if t ≤ j.val then solveHigherOrderPos C f (j.val - t)
           else solveHigherOrderNeg C f (t - j.val - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      by_cases h : t ≤ j.val
      · have heq : Int.negSucc t + (j.succ.val : ℤ) = Int.ofNat (j.val - t) := by
          simp only [Fin.val_succ, Int.negSucc_eq, Int.ofNat_eq_natCast]; omega
        rw [heq]; simp [h, solveHigherOrder1D]
      · have heq : Int.negSucc t + (j.succ.val : ℤ) = Int.negSucc (t - j.val - 1) := by
          simp only [Fin.val_succ, Int.negSucc_eq]; omega
        rw [heq]; simp [h, solveHigherOrder1D]
    rw [h0, hrec, hsum]; field_simp [hC0 (Int.negSucc t)]; ring

private lemma cascadeBackward_expansionM (L₀ : DiscreteHyperbolicOp) (s : ℕ)
    (hL₀ : L₀.IsNonDegenerate) (hk : ∀ j < s, ∀ n m, (laplaceSeriesNeg L₀ j).kInv n m ≠ 0)
    {r : ℕ} (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hB0 : ∀ n m, B 0 n m ≠ 0) (hBlast : ∀ n m, B (Fin.last r) n m ≠ 0) :
    ∃ B' : Fin (r + s + 1) → ℤ → ℤ → ℝ,
      (∀ n m, B' 0 n m ≠ 0) ∧ (∀ n m, B' (Fin.last (r + s)) n m ≠ 0) ∧
      (∀ M : ℤ → ℝ, cascadeBackward L₀ s (discreteDarbouxExpansionM B M) =
        discreteDarbouxExpansionM B' M) := by
  induction s with
  | zero => exact ⟨B, hB0, hBlast, fun _ ↦ rfl⟩
  | succ s ih =>
    obtain ⟨Bs, hBs0, hBslast, hBseq⟩ := ih fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hnd := laplaceSeriesNeg_isNonDegenerate hL₀ hk s (Nat.le_succ s)
    let Ls := laplaceSeriesNeg L₀ s
    refine ⟨backwardShiftCoeffM Ls Bs, fun n m ↦ ?_, fun n m ↦ ?_, fun M ↦ ?_⟩
    · rw [backwardShiftCoeffM_zero]; exact mul_ne_zero (hnd.1 (n - 1) m) (hBs0 n m)
    · change backwardShiftCoeffM Ls Bs (Fin.last ((r + s) + 1)) n m ≠ 0
      rw [backwardShiftCoeffM_last]; exact hBslast n (m + 1)
    · ext n m; rw [cascadeBackward_succ, hBseq M]
      exact backwardDarbouxOp_discreteDarbouxExpansionM Ls Bs M n m

private lemma eval_add (L : DiscreteHyperbolicOp) (ψ₁ ψ₂ : ℤ → ℤ → ℝ) (n m : ℤ) :
    L.eval (ψ₁ + ψ₂) n m = L.eval ψ₁ n m + L.eval ψ₂ n m := by
  simp only [L.eval_apply, Pi.add_apply]; ring

/-- **Theorem 6 (forward direction)**: If `L₀` is non-degenerate with finite Laplace series
`(laplaceSeriesPos L₀ r).hInv = 0` and `(laplaceSeriesNeg L₀ s).kInv = 0` and non-vanishing
intermediate Laplace invariants, then the general solution of `L₀ ψ = 0` has the form
`discreteDarbouxExpansion A B N M` with boundary coefficients nowhere vanishing. -/
theorem exists_general_expansion_of_finite_laplaceSeries
    (L₀ : DiscreteHyperbolicOp) (r s : ℕ) (hL₀ : L₀.IsNonDegenerate)
    (hr : ∀ n m, (laplaceSeriesPos L₀ r).hInv n m = 0)
    (hs : ∀ n m, (laplaceSeriesNeg L₀ s).kInv n m = 0)
    (hh : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0)
    (hk : ∀ i < s, ∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0) :
    ∃ (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ),
      (∀ n m, A 0 n m ≠ 0) ∧ (∀ n m, A (Fin.last s) n m ≠ 0) ∧
      (∀ n m, B 0 n m ≠ 0) ∧ (∀ n m, B (Fin.last r) n m ≠ 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ,
        L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) := by
  have hndPos := laplaceSeriesPos_isNonDegenerate hL₀ hh
  have hndNeg := laplaceSeriesNeg_isNonDegenerate hL₀ hk
  have hLr := hndPos r le_rfl; have hLs := hndNeg s le_rfl
  let Lr := laplaceSeriesPos L₀ r; let Ls := laplaceSeriesNeg L₀ s
  have hhTr : ∀ n m, Lr.hTilde n m = 0 := fun n m ↦
    (Lr.hInv_eq_zero_iff_hTilde_eq_zero (hLr.1 n m) (hLr.2 n (m - 1))).mp (hr n m)
  have hkTs : ∀ n m, Ls.kTilde n m = 0 := fun n m ↦
    (Ls.kInv_eq_zero_iff_kTilde_eq_zero (hLs.1 (n - 1) m) (hLs.2 n m)).mp (hs n m)
  have hdenPos : ∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).a n m *
      (laplaceSeriesPos L₀ j).b n (m - 1) * (laplaceSeriesPos L₀ j).hInv n m ≠ 0 :=
    fun j hj n m ↦ mul_ne_zero (mul_ne_zero ((hndPos j hj.le).1 n m)
      ((hndPos j hj.le).2 n (m - 1))) (hh j hj n m)
  have hdenNeg : ∀ i < s, ∀ n m, (laplaceSeriesNeg L₀ i).a (n - 1) m *
      (laplaceSeriesNeg L₀ i).b n m * (laplaceSeriesNeg L₀ i).kInv n m ≠ 0 :=
    fun i hi n m ↦ mul_ne_zero (mul_ne_zero ((hndNeg i hi.le).1 (n - 1) m)
      ((hndNeg i hi.le).2 n m)) (hk i hi n m)
  obtain ⟨B, hB0, hBlast, hBeq⟩ := exists_expansionM_cascadeInvPos_homSolH L₀ r hL₀ hh
  obtain ⟨A, hA0, hAlast, hAeq⟩ := exists_expansionN_cascadeInvNeg_homSolK L₀ s hL₀ hk
  have hBsol : ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M) := fun M ↦ by
    rw [← hBeq M]
    exact (Lr.isSolution_homSolH_of_hTilde_eq_zero hLr.2 hhTr M).cascadeInvPos hdenPos
  have hAsol : ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N) := fun N ↦ by
    rw [← hAeq N]
    exact (Ls.isSolution_homSolK_of_kTilde_eq_zero hLs.1 hkTs N).cascadeInvNeg hdenNeg
  obtain ⟨B', hB'0, hB'last, hB'eq⟩ := cascadeBackward_expansionM L₀ s hL₀ hk B hB0 hBlast
  let C := backwardShiftCoeffM Ls B'
  have hC0 : ∀ m, C 0 0 m ≠ 0 := fun m ↦ by
    dsimp only [C]; rw [backwardShiftCoeffM_zero]; exact mul_ne_zero (hLs.1 (0 - 1) m) (hB'0 0 m)
  have hClast : ∀ m, C (Fin.last (r + s + 1)) 0 m ≠ 0 := fun m ↦ by
    dsimp only [C]; rw [backwardShiftCoeffM_last]; exact hB'last 0 (m + 1)
  refine ⟨A, B, hA0, hAlast, hB0, hBlast, fun ψ ↦ ?_⟩
  constructor
  · intro hψ
    obtain ⟨ψ_s, hψ_s_sol, rfl⟩ := (L₀.isSolution_iff_exists_cascadeInvNeg s hdenNeg ψ).mp hψ
    obtain ⟨N₀, M₀, hψ_s_eq⟩ :=
      (Ls.isSolution_iff_exists_1D_of_kInv_eq_zero hLs hs ψ_s).mp hψ_s_sol
    obtain ⟨M, hM⟩ := exists_solveHigherOrder1D (fun j m ↦ C j 0 m) M₀ hC0 hClast
    let η : ℤ → ℤ → ℝ := discreteDarbouxExpansionM B' M
    have hη_eq : η = cascadeBackward L₀ s (discreteDarbouxExpansionM B M) := (hB'eq M).symm
    have hη_sol : Ls.IsSolution η := by rw [hη_eq]; exact (hBsol M).cascadeBackward hdenNeg
    have hDη_eq : ∀ n m,
        Ls.backwardDarbouxOp η n m = solveRec1D (fun n' ↦ -Ls.b n' m) 1 n * M₀ m := fun n m ↦ by
      have hop : ∀ n' : ℤ, Ls.backwardDarbouxOp η (n' + 1) m =
          -Ls.b n' m * Ls.backwardDarbouxOp η n' m := fun n' ↦ by
        have hev := Ls.eval_eq_opN_backwardDarbouxOp_of_kTilde_eq_zero η (hkTs n' m)
        rw [hη_sol n' m, opN_apply] at hev; linarith
      have hrec := @eq_solveRec1D_of_add_one _ (fun n' ↦ Ls.backwardDarbouxOp η n' m)
        (fun n' ↦ neg_ne_zero.mpr (hLs.2 n' m)) hop n
      rw [hrec, solveRec1D_eq_mul_one, mul_comm]
      have h0m : Ls.backwardDarbouxOp η 0 m = M₀ m := by
        dsimp only [η]; rw [backwardDarbouxOp_discreteDarbouxExpansionM,
          discreteDarbouxExpansionM_apply]; exact hM m
      rw [h0m]
    have hdiff : ∀ n m, Ls.backwardDarbouxOp (ψ_s - η) n m = 0 := fun n m ↦ by
      have hψs_op : Ls.backwardDarbouxOp ψ_s n m =
          solveRec1D (fun n' ↦ -Ls.b n' m) 1 n * M₀ m := by
        rw [hψ_s_eq]
        have hlin : Ls.backwardDarbouxOp (Ls.homSolK N₀ + Ls.inhomSolK
              (fun n' m' ↦ solveRec1D (fun n'' ↦ -Ls.b n'' m') 1 n' * M₀ m')) n m =
            Ls.backwardDarbouxOp (Ls.homSolK N₀) n m + Ls.backwardDarbouxOp (Ls.inhomSolK
              (fun n' m' ↦ solveRec1D (fun n'' ↦ -Ls.b n'' m') 1 n' * M₀ m')) n m := by
          simp only [Ls.backwardDarbouxOp_apply, Pi.add_apply]; ring
        rw [hlin, Ls.backwardDarbouxOp_homSolK hLs.1 N₀ n m,
          Ls.backwardDarbouxOp_inhomSolK hLs.1 _ n m, zero_add]
      have h0 := hDη_eq n m
      simp only [Ls.backwardDarbouxOp_apply, Pi.sub_apply] at hψs_op h0 ⊢; linarith
    obtain ⟨N, hN⟩ := (Ls.backwardDarbouxOp_eq_zero_iff_exists_homSolK hLs.1 (ψ_s - η)).mp hdiff
    have hψs_sum : ψ_s = Ls.homSolK N + η := by
      ext n m; have hnm := congr_fun (congr_fun hN n) m
      simp only [Pi.sub_apply, Pi.add_apply] at hnm ⊢; linarith
    refine ⟨N, M, ?_⟩
    rw [hψs_sum, cascadeInvNeg_add, hAeq N, hη_eq,
      cascadeInvNeg_cascadeBackward (hBsol M) hdenNeg]
    ext n m; simp only [Pi.add_apply, discreteDarbouxExpansion_eq_add]
  · rintro ⟨N, M, rfl⟩ n m
    have heq : discreteDarbouxExpansion A B N M =
        discreteDarbouxExpansionN A N + discreteDarbouxExpansionM B M := by
      ext n' m'; exact discreteDarbouxExpansion_eq_add A B N M n' m'
    rw [heq, eval_add, hAsol N n m, hBsol M n m, add_zero]

/-- **Theorem 6 (general converse)**: If `L₀` is non-degenerate and admits a solution family
`discreteDarbouxExpansion A B N M` of orders `(s, r)` with top coefficients nowhere zero (and
each intermediate `hInv` / `kInv` either identically zero or nowhere zero), then the Laplace
series terminates at some `p ≤ r` and `q ≤ s`. -/
theorem finite_laplaceSeries_of_expansion (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hL₀ : L₀.IsNonDegenerate)
    (hAs : ∀ n m, A (Fin.last s) n m ≠ 0) (hBr : ∀ n m, B (Fin.last r) n m ≠ 0)
    (hsol : ∀ N M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansion A B N M))
    (hh_dich : ∀ j < r,
      (∀ n m, (laplaceSeriesPos L₀ j).hInv n m = 0) ∨
        (∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0))
    (hk_dich : ∀ i < s,
      (∀ n m, (laplaceSeriesNeg L₀ i).kInv n m = 0) ∨
        (∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0)) :
    ∃ p ≤ r, ∃ q ≤ s,
      (∀ n m, (laplaceSeriesPos L₀ p).hInv n m = 0) ∧
      (∀ j < p, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) ∧
      (∀ n m, (laplaceSeriesNeg L₀ q).kInv n m = 0) ∧
      (∀ i < q, ∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0) := by
  have hsolM : ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B M) := fun M ↦ by
    have heq : discreteDarbouxExpansionM B M = discreteDarbouxExpansion A B 0 M := by
      ext n m; exact (discreteDarbouxExpansion_zero_left A B M n m).symm
    rw [heq]; exact hsol 0 M
  have hsolN : ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A N) := fun N ↦ by
    have heq : discreteDarbouxExpansionN A N = discreteDarbouxExpansion A B N 0 := by
      ext n m; exact (discreteDarbouxExpansion_zero_right A B N n m).symm
    rw [heq]; exact hsol N 0
  obtain ⟨p, hp, hhp, hltp⟩ := exists_hInv_eq_zero_le_of_expansionM L₀ r B hL₀ hBr hsolM hh_dich
  obtain ⟨q, hq, hkq, hltq⟩ := exists_kInv_eq_zero_le_of_expansionN L₀ s A hL₀ hAs hsolN hk_dich
  exact ⟨p, hp, q, hq, hhp, hltp, hkq, hltq⟩

/-- **Theorem 6 (minimal-order converse)**: When `(s, r)` is minimal (no pure-`M` expansion of
order `< r` with nonzero top coefficient and no pure-`N` expansion of order `< s` with nonzero
top coefficient solves `L₀ ψ = 0`), the Laplace series terminates at exact indices `r` and `-s`
with all intermediate `h_j` (`j < r`) and `k_{-i}` (`i < s`) nowhere vanishing. -/
theorem exact_finite_laplaceSeries_of_minimal_expansion
    (L₀ : DiscreteHyperbolicOp) (r s : ℕ)
    (A : Fin (s + 1) → ℤ → ℤ → ℝ) (B : Fin (r + 1) → ℤ → ℤ → ℝ)
    (hL₀ : L₀.IsNonDegenerate)
    (hAs : ∀ n m, A (Fin.last s) n m ≠ 0) (hBr : ∀ n m, B (Fin.last r) n m ≠ 0)
    (hsol : ∀ N M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansion A B N M))
    (hminM : ∀ p < r, ∀ B' : Fin (p + 1) → ℤ → ℤ → ℝ,
      (∀ n m, B' (Fin.last p) n m ≠ 0) →
        ¬ ∀ M : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionM B' M))
    (hminN : ∀ q < s, ∀ A' : Fin (q + 1) → ℤ → ℤ → ℝ,
      (∀ n m, A' (Fin.last q) n m ≠ 0) →
        ¬ ∀ N : ℤ → ℝ, L₀.IsSolution (discreteDarbouxExpansionN A' N))
    (hh_dich : ∀ j < r,
      (∀ n m, (laplaceSeriesPos L₀ j).hInv n m = 0) ∨
        (∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0))
    (hk_dich : ∀ i < s,
      (∀ n m, (laplaceSeriesNeg L₀ i).kInv n m = 0) ∨
        (∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0)) :
    (∀ n m, (laplaceSeriesPos L₀ r).hInv n m = 0) ∧
    (∀ j < r, ∀ n m, (laplaceSeriesPos L₀ j).hInv n m ≠ 0) ∧
    (∀ n m, (laplaceSeriesNeg L₀ s).kInv n m = 0) ∧
    (∀ i < s, ∀ n m, (laplaceSeriesNeg L₀ i).kInv n m ≠ 0) := by
  obtain ⟨p, hp, q, hq, hhp, hltp, hkq, hltq⟩ :=
    finite_laplaceSeries_of_expansion L₀ r s A B hL₀ hAs hBr hsol hh_dich hk_dich
  have hpr : p = r := by
    by_contra hne
    obtain ⟨B', hB'top, _, hB'sol⟩ := exists_expansionM_of_hInv_eq_zero L₀ p hL₀ hhp hltp
    exact hminM p (lt_of_le_of_ne hp hne) B' hB'top hB'sol
  have hqs : q = s := by
    by_contra hne
    obtain ⟨A', hA'top, _, hA'sol⟩ := exists_expansionN_of_kInv_eq_zero L₀ q hL₀ hkq hltq
    exact hminN q (lt_of_le_of_ne hq hne) A' hA'top hA'sol
  subst hpr; subst hqs; exact ⟨hhp, hltp, hkq, hltq⟩

/-- Counterexample showing that minimality of the shift orders `(s, r)` is necessary for the exact
index converse of Theorem 6: for `a = -1, b = -1, c = 1`, the general solution has order
`(s, r) = (0, 1)` with all coefficients `1 ≠ 0`, yet `L₀.hInv = 0` everywhere. -/
theorem theorem6_nonminimal_order_counterexample :
    ∃ (L₀ : DiscreteHyperbolicOp) (A : Fin 1 → ℤ → ℤ → ℝ) (B : Fin 2 → ℤ → ℤ → ℝ),
      L₀.IsStrictlyNonDegenerate ∧
      (∀ n m, A 0 n m ≠ 0) ∧ (∀ n m, A (Fin.last 0) n m ≠ 0) ∧
      (∀ n m, B 0 n m ≠ 0) ∧ (∀ n m, B (Fin.last 1) n m ≠ 0) ∧
      (∀ ψ : ℤ → ℤ → ℝ,
        L₀.IsSolution ψ ↔ ∃ N M : ℤ → ℝ, ψ = discreteDarbouxExpansion A B N M) ∧
      (∀ n m, L₀.hInv n m = 0) := by
  let L₀ : DiscreteHyperbolicOp :=
    { a := fun _ _ ↦ -1
      b := fun _ _ ↦ -1
      c := fun _ _ ↦ 1 }
  let A : Fin 1 → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
  let B : Fin 2 → ℤ → ℤ → ℝ := fun _ _ _ ↦ 1
  have hstrict : L₀.IsStrictlyNonDegenerate :=
    ⟨⟨fun _ _ ↦ by norm_num [L₀], fun _ _ ↦ by norm_num [L₀]⟩, fun _ _ ↦ by norm_num [L₀]⟩
  have hexp : ∀ N M : ℤ → ℝ, ∀ n m : ℤ,
      discreteDarbouxExpansion A B N M n m = N n + M m + M (m + 1) := fun N M n m ↦ by
    rw [discreteDarbouxExpansion_apply, Fin.sum_univ_one, Fin.sum_univ_two]
    dsimp only [A, B]; simp; ring
  refine ⟨L₀, A, B, hstrict, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero,
    fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero, fun ψ ↦ ?_, fun _ _ ↦ by
      rw [L₀.hInv_apply]; dsimp only [L₀]; norm_num⟩
  constructor
  · intro hψ
    have hdiff_n : ∀ n m : ℤ, ψ n (m + 1) - ψ n m = ψ 0 (m + 1) - ψ 0 m := fun n m ↦ by
      induction n using Int.induction_on with
      | zero => rfl
      | succ k ih => have hev := hψ (k : ℤ) m; simp only [L₀.eval_apply, L₀] at hev; linarith
      | pred k ih =>
        have hev := hψ (-(k : ℤ) - 1) m
        have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
        simp only [L₀.eval_apply, L₀, hidx] at hev; linarith
    have hsplit : ∀ n m : ℤ, ψ n m = (ψ n 0 - ψ 0 0) + ψ 0 m := fun n m ↦ by
      have hsub : ψ n m - ψ 0 m = ψ n 0 - ψ 0 0 := by
        induction m using Int.induction_on with
        | zero => rfl
        | succ k ih => linarith [hdiff_n n (k : ℤ)]
        | pred k ih =>
          have hstep := hdiff_n n (-(k : ℤ) - 1)
          have hidx : -(k : ℤ) - 1 + 1 = -(k : ℤ) := by omega
          rw [hidx] at hstep; linarith
      linarith
    let N : ℤ → ℝ := fun n ↦ ψ n 0 - ψ 0 0
    let M : ℤ → ℝ := solveInhom1D (fun _ ↦ -1) (fun m' ↦ ψ 0 m')
    refine ⟨N, M, ?_⟩; ext n m; rw [hexp N M n m]
    have hrec := solveInhom1D_add_one (r := fun _ ↦ (-1 : ℝ)) (fun _ ↦ by norm_num)
      (fun m' ↦ ψ 0 m') m
    change M (m + 1) = -1 * M m + ψ 0 m at hrec
    have hnm := hsplit n m; dsimp only [N]; linarith
  · rintro ⟨N, M, rfl⟩ n m
    rw [L₀.eval_apply, hexp N M, hexp N M, hexp N M, hexp N M]; simp only [L₀]; ring

end Papers.arxiv_2506_18603
end
