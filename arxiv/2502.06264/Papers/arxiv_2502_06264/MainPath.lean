module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshi Chen, Manuel Kauers, "Flip Graphs
   for Polynomial Multiplication", arXiv:2502.06264, https://arxiv.org/abs/2502.06264. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06264.LemmasBC

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Existence and Length Bounds for Flip-Graph Paths to Toom–Cook

Proof of Theorem 2 (`\label{mainthm}`, `main.tex:381-392, 573-663`) of Shaoshi Chen and
Manuel Kauers, *Flip Graphs for Polynomial Multiplication* (`arXiv:2502.06264`).

## Main definitions

- `Papers.arxiv_2502_06264.flipBoundRec`: exact constructive flip-count recurrence for
  Theorem 2.

## Main results

- `Papers.arxiv_2502_06264.theorem_main_exact`: constructive path from the standard
  representation to the Toom–Cook representation in at most `flipBoundRec n m` flips and
  exactly `n * m` reductions for all `n, m : ℕ` (avoiding division by zero when
  `x_ℓ^i = x_{n+m}^i`).
- `Papers.arxiv_2502_06264.theorem_main_repaired`: clean symmetric cubic bound
  `n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1)` flips and exact `n * m` reductions
  for all `n, m : ℕ`.
- `Papers.arxiv_2502_06264.theorem_main_literal_of_large`: recovery of the paper's literal
  bound `n * m * (2 * n + 2 * m + 1)` whenever `(n = 0 ∧ m = 0) ∨ (5 ≤ n ∧ 5 ≤ m)`.
- `Papers.arxiv_2502_06264.theorem_main_literal_counterexample`: counterexample showing the
  literal bound fails at `n = 0, m = 1` over `ℚ` with distinct nodes `![0, 1]`.
-/

public section

namespace Papers.arxiv_2502_06264

open scoped TensorProduct
open Polynomial

/-! ### 1. Exact Constructive Flip-Count Recurrence and Closed-Form Bounds -/

section Recurrence

/-- Exact constructive flip-count recurrence for the induction proof of Theorem 2
(`main.tex:652-656` with sharp Lemma B count `n * m + n + m`). -/
def flipBoundRec : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | n, m =>
    if m < n then flipBoundRec m n
    else
      match m with
      | 0 => 0
      | m' + 1 =>
        (n * (m' + 1) + n + (m' + 1)) + flipBoundRec n m' + (n + m') * (2 * n + 1) + 1
termination_by n m => (n + m, if m < n then 1 else 0)
decreasing_by
  · rw [Nat.add_comm m n]
    refine Prod.Lex.right _ ?_
    split_ifs <;> omega
  · exact Prod.Lex.left _ _ (by omega)

/-- Base value `flipBoundRec 0 0 = 0`. -/
@[simp]
theorem flipBoundRec_zero_zero : flipBoundRec 0 0 = 0 := by
  unfold flipBoundRec; rfl

/-- Symmetry of `flipBoundRec`. -/
theorem flipBoundRec_symm (n m : ℕ) : flipBoundRec n m = flipBoundRec m n := by
  rcases n with _ | n <;> rcases m with _ | m
  · rfl
  · conv_rhs => unfold flipBoundRec
    simp
  · conv_lhs => unfold flipBoundRec
    simp
  · by_cases h : m + 1 < n + 1
    · conv_lhs => unfold flipBoundRec
      simp [h]
    · by_cases h' : n + 1 < m + 1
      · conv_rhs => unfold flipBoundRec
        simp [h']
      · have heq : n = m := by omega
        subst heq
        rfl

/-- Recurrence step for `flipBoundRec` when `n ≤ m + 1`. -/
theorem flipBoundRec_step {n m : ℕ} (hnm : n ≤ m + 1) :
    flipBoundRec n (m + 1) =
      (n * (m + 1) + n + (m + 1)) + flipBoundRec n m + (n + m) * (2 * n + 1) + 1 := by
  cases n with
  | zero =>
    conv_lhs => unfold flipBoundRec
    simp
  | succ n' =>
    conv_lhs => unfold flipBoundRec
    have hnot : ¬ (m + 1 < n' + 1) := by omega
    simp [hnot]

/-- Exact closed form of `6 * flipBoundRec n m` when `n ≤ m`. -/
theorem six_mul_flipBoundRec {n m : ℕ} (hnm : n ≤ m) :
    6 * flipBoundRec n m + n ^ 3 =
      12 * n ^ 2 * m + 9 * n * m ^ 2 + 6 * n ^ 2 + 9 * n * m + 6 * m ^ 2 + 7 * n + 6 * m := by
  induction hk : n + m using Nat.strong_induction_on generalizing n m with
  | _ k ih =>
    cases m with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0
      simp
    | succ m' =>
      rw [flipBoundRec_step hnm]
      by_cases hle : n ≤ m'
      · have hprev := ih (n + m') (by omega) hle rfl
        have hstep : 6 * ((n * (m' + 1) + n + (m' + 1)) + flipBoundRec n m' +
            (n + m') * (2 * n + 1) + 1) + n ^ 3 =
            (6 * flipBoundRec n m' + n ^ 3) +
              6 * ((n * (m' + 1) + n + (m' + 1)) + (n + m') * (2 * n + 1) + 1) := by ring
        rw [hstep, hprev]
        ring
      · have heq : n = m' + 1 := by omega
        subst heq
        have hprev : 6 * flipBoundRec m' (m' + 1) + m' ^ 3 =
            12 * m' ^ 2 * (m' + 1) + 9 * m' * (m' + 1) ^ 2 + 6 * m' ^ 2 +
              9 * m' * (m' + 1) + 6 * (m' + 1) ^ 2 + 7 * m' + 6 * (m' + 1) :=
          ih (m' + (m' + 1)) (by omega) (Nat.le_succ m') rfl
        rw [flipBoundRec_symm (m' + 1) m']
        have hstep : 6 * (((m' + 1) * (m' + 1) + (m' + 1) + (m' + 1)) +
            flipBoundRec m' (m' + 1) + ((m' + 1) + m') * (2 * (m' + 1) + 1) + 1) +
            (m' + 1) ^ 3 =
            (6 * flipBoundRec m' (m' + 1) + m' ^ 3) +
              (6 * (((m' + 1) * (m' + 1) + (m' + 1) + (m' + 1)) +
                ((m' + 1) + m') * (2 * (m' + 1) + 1) + 1) + ((m' + 1) ^ 3 - m' ^ 3)) := by
          have : m' ^ 3 ≤ (m' + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ m') 3
          omega
        have hdiff : (m' + 1) ^ 3 - m' ^ 3 = 3 * m' ^ 2 + 3 * m' + 1 := by
          have : (m' + 1) ^ 3 = m' ^ 3 + (3 * m' ^ 2 + 3 * m' + 1) := by ring
          omega
        rw [hstep, hprev, hdiff]
        ring

/-- Clean symmetric cubic upper bound on `flipBoundRec n m` valid for all `n, m : ℕ`. -/
theorem flipBoundRec_le (n m : ℕ) :
    flipBoundRec n m ≤ n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1) := by
  suffices h : ∀ a b : ℕ, a ≤ b →
      flipBoundRec a b ≤ a * b * (2 * a + 2 * b + 1) + a * (a + 1) + b * (b + 1) by
    rcases le_total n m with hnm | hmn
    · exact h n m hnm
    · rw [flipBoundRec_symm]
      calc flipBoundRec m n
        _ ≤ m * n * (2 * m + 2 * n + 1) + m * (m + 1) + n * (n + 1) := h m n hmn
        _ = n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1) := by ring
  intro a b hab
  have h6 := six_mul_flipBoundRec hab
  have hdiff : 6 * flipBoundRec a b + a ^ 3 ≤
      6 * (a * b * (2 * a + 2 * b + 1) + a * (a + 1) + b * (b + 1)) + a ^ 3 := by
    rw [h6]
    rcases a with _ | a'
    · simp; ring_nf; exact le_rfl
    · have hb1 : 1 ≤ b := by omega
      have h1 : 3 * (a' + 1) * b ≤ 3 * (a' + 1) * b ^ 2 := by nlinarith
      have h2 : a' + 1 ≤ (a' + 1) ^ 3 := by nlinarith
      nlinarith
  omega

/-- For `5 ≤ n` and `5 ≤ m` (or `n = 0 ∧ m = 0`), `flipBoundRec n m` satisfies the paper's
literal cubic bound `n * m * (2 * n + 2 * m + 1)` (`main.tex:383`). -/
theorem flipBoundRec_le_literal {n m : ℕ} (h : (n = 0 ∧ m = 0) ∨ (5 ≤ n ∧ 5 ≤ m)) :
    flipBoundRec n m ≤ n * m * (2 * n + 2 * m + 1) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨hn, hm⟩
  · simp
  · suffices hle : ∀ a b : ℕ, 5 ≤ a → a ≤ b →
        flipBoundRec a b ≤ a * b * (2 * a + 2 * b + 1) by
      rcases le_total n m with hnm | hmn
      · exact hle n m hn hnm
      · rw [flipBoundRec_symm]
        calc flipBoundRec m n
          _ ≤ m * n * (2 * m + 2 * n + 1) := hle m n hm hmn
          _ = n * m * (2 * n + 2 * m + 1) := by ring
    intro a b ha hab
    have h6 := six_mul_flipBoundRec hab
    have hkey : 6 * flipBoundRec a b + a ^ 3 ≤ 6 * (a * b * (2 * a + 2 * b + 1)) + a ^ 3 := by
      rw [h6]
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      have heq : 6 * ((5 + a') * (5 + a' + d) * (2 * (5 + a') + 2 * (5 + a' + d) + 1)) +
          (5 + a') ^ 3 =
          (12 * (5 + a') ^ 2 * (5 + a' + d) + 9 * (5 + a') * (5 + a' + d) ^ 2 +
            6 * (5 + a') ^ 2 + 9 * (5 + a') * (5 + a' + d) + 6 * (5 + a' + d) ^ 2 +
            7 * (5 + a') + 6 * (5 + a' + d)) +
          (60 + 137 * a' + 45 * a' ^ 2 + 4 * a' ^ 3 +
            69 * d + 45 * a' * d + 6 * a' ^ 2 * d + 9 * d ^ 2 + 3 * a' * d ^ 2) := by ring
      omega
    omega

end Recurrence

/-! ### 2. Theorem 2 (`\label{mainthm}`, `main.tex:381-392`) -/

section MainTheorem

variable (K : Type*) [Field K]

/-- Telescoping polynomial identity used in undoing the change of variables in Theorem 2
(`main.tex:599-607`): `(y - z) • ∑_{j=0}^{m'} y^j • tildeB(j) = evalVec(y) - evalVec(z)`. -/
private theorem tildeB_telescope (m' : ℕ) (y z : K) :
    (y - z) • (∑ j : Fin (m' + 1), y ^ (j : ℕ) • tildeB K (m' + 1) z j) =
      evalVec K (m' + 1) y - evalVec K (m' + 1) z := by
  apply Subtype.ext
  rw [SetLike.val_smul, Submodule.coe_sum, Submodule.coe_sub]
  simp only [SetLike.val_smul, tildeB_eq_sum, Submodule.coe_sum, coe_mono, evalVec_eq_sum]
  ext k
  change Polynomial.lcoeff K k
      ((y - z) • ∑ j : Fin (m' + 1), y ^ (j : ℕ) •
        ∑ r : Fin (m' + 1 - j.val), z ^ (r : ℕ) • (X ^ (j.val + 1 + r.val) : K[X])) =
    Polynomial.lcoeff K k
      ((∑ i : Fin (m' + 2), y ^ (i : ℕ) • (X ^ (i : ℕ) : K[X])) -
        (∑ i : Fin (m' + 2), z ^ (i : ℕ) • (X ^ (i : ℕ) : K[X])))
  simp only [map_sub, map_smul, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow,
    smul_eq_mul]
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : ∀ j : Fin (m' + 1), ∀ r : Fin (m' + 1 - j.val),
        (if (0 : ℕ) = j.val + 1 + r.val then (1 : K) else 0) = 0 := by
      intro j r; simp [show (0 : ℕ) ≠ j.val + 1 + r.val by omega]
    have h1 : ∀ c : K, (∑ i : Fin (m' + 2),
        c ^ (i : ℕ) * if (0 : ℕ) = (i : ℕ) then (1 : K) else 0) = 1 := by
      intro c
      rw [Fin.sum_univ_succ]
      simp
    simp only [h0, mul_zero, Finset.sum_const_zero, h1, sub_self]
  · by_cases hkm : k ≤ m' + 1
    · let kFin : Fin (m' + 2) := ⟨k, by omega⟩
      have hrhs : (∑ i : Fin (m' + 2), y ^ (i : ℕ) * if k = (i : ℕ) then (1 : K) else 0) -
          (∑ i : Fin (m' + 2), z ^ (i : ℕ) * if k = (i : ℕ) then (1 : K) else 0) =
          y ^ k - z ^ k := by
        rw [Finset.sum_eq_single kFin, Finset.sum_eq_single kFin]
        · simp [kFin]
        · intro i _ hi
          have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
        · intro i _ hi
          have hne : k ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hrhs]
      have hinner : ∀ j : Fin (m' + 1),
          (∑ r : Fin (m' + 1 - j.val),
            z ^ (r : ℕ) * if k = j.val + 1 + r.val then (1 : K) else 0) =
          if j.val < k then z ^ (k - 1 - j.val) else 0 := by
        intro j
        by_cases hjk : j.val < k
        · let r0 : Fin (m' + 1 - j.val) := ⟨k - 1 - j.val, by omega⟩
          rw [Finset.sum_eq_single r0]
          · have heq : k = j.val + 1 + r0.val := by dsimp [r0]; omega
            simp only [← heq, ↓reduceIte, hjk, mul_one]
            rfl
          · intro r _ hr
            have hne : k ≠ j.val + 1 + r.val := fun h ↦ hr (by ext; dsimp [r0]; omega)
            simp [hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · simp only [hjk, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : k ≠ j.val + 1 + r.val := by omega
          simp [hne]
      simp_rw [hinner]
      have hsum_k : (∑ j : Fin (m' + 1),
          y ^ (j : ℕ) * if j.val < k then z ^ (k - 1 - j.val) else 0) =
          ∑ j ∈ Finset.range k, y ^ j * z ^ (k - 1 - j) := by
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun (j : Fin (m' + 1)) _ ↦ j.val)
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h ↦ Fin.ext h)
          (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
          (fun j _ ↦ rfl)
      rw [hsum_k, mul_comm, geom_sum₂_mul y z k]
    · have h0l : ∀ j : Fin (m' + 1), ∀ r : Fin (m' + 1 - j.val),
          (if k = j.val + 1 + r.val then (1 : K) else 0) = 0 := by
        intro j r; simp [show k ≠ j.val + 1 + r.val by omega]
      have h0r : ∀ i : Fin (m' + 2), (if k = (i : ℕ) then (1 : K) else 0) = 0 := by
        intro i; simp [show k ≠ (i : ℕ) by omega]
      simp [h0l, h0r]

private theorem finset_univ_val_map_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    (Finset.univ : Finset β).val = (Finset.univ : Finset α).val.map e := by
  have h : (Finset.univ : Finset β) = Finset.univ.map e.toEmbedding := by
    ext b; simp
  rw [h, Finset.map_val]; rfl

private noncomputable def castPolySpaceComm (m n : ℕ) :
    PolySpace K (m + n) →ₗ[K] PolySpace K (n + m) :=
  (LinearEquiv.ofEq _ _ (by congr 1; rw [add_comm])).toLinearMap

private theorem castPolySpaceComm_mono (m n : ℕ) (k : Fin (m + n + 1)) :
    castPolySpaceComm K m n (mono K (m + n) k) = mono K (n + m) ⟨k.val, by omega⟩ := by
  apply Subtype.ext
  change ((mono K (m + n) k : PolySpace K (m + n)) : K[X]) =
    ((mono K (n + m) ⟨k.val, by omega⟩ : PolySpace K (n + m)) : K[X])
  simp [coe_mono]

private theorem tripleMap_swapUV_polyMulTensor (n m : ℕ) :
    tripleMap LinearMap.id LinearMap.id (castPolySpaceComm K m n)
      (swapUVEquiv K (polyMulTensor K m n)) = polyMulTensor K n m := by
  rw [polyMulTensor_eq_sum, polyMulTensor_eq_sum]
  simp only [map_sum, swapUVEquiv_tmul, tripleMap_tmul, LinearMap.id_apply, castPolySpaceComm_mono]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ext
  simp [addFin_val, Nat.add_comm]

private theorem swap_stdPolyMulRep (n m : ℕ) :
    (((stdPolyMulRep K m n).swapUV K).mapSemilinear
      LinearMap.id LinearMap.id (castPolySpaceComm K m n)).cast K
      (tripleMap_swapUV_polyMulTensor K n m) = stdPolyMulRep K n m := by
  ext
  simp only [TensorRep.cast_terms, TensorRep.mapSemilinear_terms, TensorRep.swapUV_terms,
    stdPolyMulRep_terms, stdPolyMulTerms_eq, Multiset.map_map, Function.comp_def,
    swapUVEquiv_tmul, tripleMap_tmul, LinearMap.id_apply, castPolySpaceComm_mono]
  have hswap : (Finset.univ : Finset (Fin (m + 1) × Fin (n + 1))).val =
      (Finset.univ : Finset (Fin (n + 1) × Fin (m + 1))).val.map Prod.swap :=
    finset_univ_val_map_equiv (Equiv.prodComm (Fin (n + 1)) (Fin (m + 1)))
  rw [hswap, Multiset.map_map]
  refine Multiset.map_congr rfl fun ⟨i, j⟩ _ ↦ ?_
  dsimp [Function.comp_def, Prod.swap]
  congr 2
  ext
  simp [addFin_val, Nat.add_comm]

/-- Swap symmetry for polynomial multiplication representations (`n, m ↔ m, n`). -/
theorem FlipPath.polyMul_swap {n m f r : ℕ} {x : Fin (n + m + 1) → K} (hx : Function.Injective x)
    (p : FlipPath K (stdPolyMulRep K m n)
      (toomCookPolyMulRep K m n (fun k ↦ x ⟨k.val, by omega⟩)
        (fun a b hab ↦ by
          have := hx hab
          exact Fin.ext (by simpa using congrArg Fin.val this))) f r) :
    FlipPath K (stdPolyMulRep K n m) (toomCookPolyMulRep K n m x hx) f r := by
  let x' : Fin (m + n + 1) → K := fun k ↦ x ⟨k.val, by omega⟩
  have hx' : Function.Injective x' := fun a b hab ↦ by
    have := hx hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hcastW_lag : ∀ k : Fin (m + n + 1),
      castPolySpaceComm K m n (lagrangePoly K m n x' hx' k) =
        lagrangePoly K n m x hx ⟨k.val, by omega⟩ := by
    intro k
    apply Subtype.ext
    change ((lagrangePoly K m n x' hx' k : PolySpace K (m + n)) : K[X]) =
      ((lagrangePoly K n m x hx ⟨k.val, by omega⟩ : PolySpace K (n + m)) : K[X])
    rw [coe_lagrangePoly, coe_lagrangePoly]
    dsimp only [Lagrange.basis]
    refine Finset.prod_bij (fun (j : Fin (m + n + 1)) _ ↦ (⟨j.val, by omega⟩ : Fin (n + m + 1)))
      (fun j hj ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro h; exact hj (Fin.ext (by simpa using congrArg Fin.val h)))
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.val, by omega⟩, by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
        intro h; exact hj (Fin.ext (by simpa using congrArg Fin.val h)), by ext; rfl⟩)
      (fun j _ ↦ rfl)
  have hp3 := ((p.swapUV K).mapSemilinear LinearMap.id LinearMap.id (castPolySpaceComm K m n)).cast
    K (tripleMap_swapUV_polyMulTensor K n m)
  have htgt : (((toomCookPolyMulRep K m n x' hx').swapUV K).mapSemilinear
      LinearMap.id LinearMap.id (castPolySpaceComm K m n)).cast K
      (tripleMap_swapUV_polyMulTensor K n m) = toomCookPolyMulRep K n m x hx := by
    ext
    simp only [TensorRep.cast_terms, TensorRep.mapSemilinear_terms, TensorRep.swapUV_terms,
      toomCookPolyMulRep_terms, toomCookPolyMulTerms_eq, Multiset.map_map, Function.comp_def,
      swapUVEquiv_tmul, tripleMap_tmul, LinearMap.id_apply, hcastW_lag]
    let e : Fin (m + n + 1) ≃ Fin (n + m + 1) := finCongr (by omega)
    have hev : (Finset.univ : Finset (Fin (n + m + 1))).val =
        (Finset.univ : Finset (Fin (m + n + 1))).val.map e :=
      finset_univ_val_map_equiv e
    rw [hev, Multiset.map_map]
    refine Multiset.map_congr rfl fun k _ ↦ ?_
    dsimp [Function.comp_def, e, x']
    rfl
  rwa [swap_stdPolyMulRep K n m, htgt] at hp3

/-- Swap symmetry for arbitrary target representations of `polyMulTensor K m n`. -/
theorem FlipPath.polyMul_swap_exists {n m f r : ℕ} {R : TensorRep K (polyMulTensor K m n)}
    (p : FlipPath K (stdPolyMulRep K m n) R f r) :
    ∃ R' : TensorRep K (polyMulTensor K n m),
      FlipPath K (stdPolyMulRep K n m) R' f r ∧ R'.terms.card = R.terms.card := by
  refine ⟨((R.swapUV K).mapSemilinear LinearMap.id LinearMap.id (castPolySpaceComm K m n)).cast K
      (tripleMap_swapUV_polyMulTensor K n m), ?_, by simp⟩
  have hp := ((p.swapUV K).mapSemilinear LinearMap.id LinearMap.id (castPolySpaceComm K m n)).cast
    K (tripleMap_swapUV_polyMulTensor K n m)
  rwa [swap_stdPolyMulRep K n m] at hp

/-- Swap symmetry of `tensorRank (polyMulTensor K n m)`. -/
theorem tensorRank_polyMulTensor_comm (n m : ℕ) :
    tensorRank K (polyMulTensor K n m) = tensorRank K (polyMulTensor K m n) := by
  suffices h : ∀ a b : ℕ,
      tensorRank K (polyMulTensor K a b) ≤ tensorRank K (polyMulTensor K b a) from
    le_antisymm (h n m) (h m n)
  intro a b
  obtain ⟨R, hR⟩ := exists_tensorRep_card_eq_tensorRank K (polyMulTensor K b a)
  let R' : TensorRep K (polyMulTensor K a b) :=
    ((R.swapUV K).mapSemilinear LinearMap.id LinearMap.id (castPolySpaceComm K b a)).cast K
      (tripleMap_swapUV_polyMulTensor K a b)
  calc tensorRank K (polyMulTensor K a b)
    _ ≤ R'.terms.card := tensorRank_le_card K R'
    _ = R.terms.card := by simp [R']
    _ = tensorRank K (polyMulTensor K b a) := hR

/-- Intermediate multiset representation at iteration `t` (`0 ≤ t ≤ n + m'`) in Step 3 of
Theorem 2 (`main.tex:610-630`). -/
private noncomputable def mainStageTerms (n m' : ℕ) (x : Fin (n + (m' + 1) + 1) → K)
    (hx : Function.Injective x) (t : ℕ) : Multiset (PolyMulSpace K n (m' + 1)) :=
  let m := m' + 1
  let z := x (lastIdx n m)
  let c : Fin (n + m + 1) → PolySpace K (n + m) := lagrangePoly K n m x hx
  let Bz : PolySpace K m := evalVec K m z
  let Az : PolySpace K n := evalVec K n z
  ((Az ⊗ₜ[K] Bz ⊗ₜ[K]
    (c (lastIdx n m) +
      ∑ l ∈ (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ t ≤ l.val), c l.castSucc)) ::ₘ
    ((Finset.univ : Finset (Fin n)).val.map fun i ↦
      mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
        (∑ l ∈ (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ t ≤ l.val),
          ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc))) +
  ((((Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < t)).val.map fun l ↦
      evalVec K n (x l.castSucc) ⊗ₜ[K] evalVec K m (x l.castSucc) ⊗ₜ[K] c l.castSucc) +
    (((Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ t ≤ l.val)).val.map fun l ↦
      evalVec K n (x l.castSucc) ⊗ₜ[K] (evalVec K m (x l.castSucc) - Bz) ⊗ₜ[K] c l.castSucc))

/-- Step 3 of Theorem 2: loop `t = 0, …, n + m'` applying `lemma_C_finset_multiset` at each
interpolation node `x_t` (avoiding division by zero when `x_t^{i+1} = x_{n+m}^{i+1}`). -/
private theorem main_step_loop (n m' : ℕ) (x : Fin (n + (m' + 1) + 1) → K)
    (hx : Function.Injective x) :
    ∀ t ≤ n + m', ∃ ft ≤ t * (2 * n + 1),
      FlipPathMultiset K (mainStageTerms K n m' x hx 0) (mainStageTerms K n m' x hx t) ft 0 := by
  classical
  let m := m' + 1
  let z := x (lastIdx n m)
  let c : Fin (n + m + 1) → PolySpace K (n + m) := lagrangePoly K n m x hx
  let Bz : PolySpace K m := evalVec K m z
  let Az : PolySpace K n := evalVec K n z
  intro t ht
  induction t with
  | zero => exact ⟨0, by simp, FlipPathMultiset.refl _⟩
  | succ t' iht =>
    obtain ⟨ft', hft', hp'⟩ := iht (by omega)
    let l0 : Fin (n + m) := ⟨t', by omega⟩
    let y : K := x l0.castSucc
    let tailNext : Finset (Fin (n + m)) :=
      (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ t' + 1 ≤ l.val)
    let tailCur : Finset (Fin (n + m)) :=
      (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ t' ≤ l.val)
    let doneCur : Finset (Fin (n + m)) :=
      (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < t')
    let doneNext : Finset (Fin (n + m)) :=
      (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < t' + 1)
    have hl0_not_next : l0 ∉ tailNext := by simp [tailNext, l0]
    have htailCur_eq : tailCur = insert l0 tailNext := by
      ext l
      simp only [tailCur, tailNext, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff, l0]
      omega
    have hl0_not_done : l0 ∉ doneCur := by simp [doneCur, l0]
    have hdoneNext_eq : doneNext = insert l0 doneCur := by
      ext l
      simp only [doneNext, doneCur, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff, l0]
      omega
    let S : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n ↦ y ^ (i.val + 1) - z ^ (i.val + 1) ≠ 0)
    let Sc : Finset (Fin n) :=
      Finset.univ.filter (fun i : Fin n ↦ ¬ (y ^ (i.val + 1) - z ^ (i.val + 1) ≠ 0))
    let T0 : PolySpace K (n + m) := c (lastIdx n m) + ∑ l ∈ tailNext, c l.castSucc
    let Ti : Fin n → PolySpace K (n + m) := fun i ↦
      (y ^ (i.val + 1) - z ^ (i.val + 1))⁻¹ •
        (∑ l ∈ tailNext, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc)
    have hC := lemma_C_finset_multiset K n m z y (c l0.castSucc) T0 Ti S (by
      intro i hi
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact hi)
    let ctxLine2 : Multiset (PolyMulSpace K n m) :=
      Sc.val.map fun i ↦
        mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
          (∑ l ∈ tailNext, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc)
    let ctxDone : Multiset (PolyMulSpace K n m) :=
      doneCur.val.map fun l ↦
        evalVec K n (x l.castSucc) ⊗ₜ[K] evalVec K m (x l.castSucc) ⊗ₜ[K] c l.castSucc
    let ctxTodo : Multiset (PolyMulSpace K n m) :=
      tailNext.val.map fun l ↦
        evalVec K n (x l.castSucc) ⊗ₜ[K] (evalVec K m (x l.castSucc) - Bz) ⊗ₜ[K] c l.castSucc
    let ctx := ctxLine2 + (ctxDone + ctxTodo)
    have hC_ctx := hC.add_right K ctx
    have hS_scale_src : ∀ i ∈ S,
        mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
          (∑ l ∈ tailCur, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc) =
        ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K]
          (c l0.castSucc + Ti i) := by
      intro i hi
      have hne : y ^ (i.val + 1) - z ^ (i.val + 1) ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [htailCur_eq, Finset.sum_insert hl0_not_next]
      have hfactor : (y ^ (i.val + 1) - z ^ (i.val + 1)) • c l0.castSucc +
          ∑ l ∈ tailNext, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc =
          (y ^ (i.val + 1) - z ^ (i.val + 1)) • (c l0.castSucc + Ti i) := by
        rw [smul_add]
        congr 1
        dsimp only [Ti]
        rw [smul_inv_smul₀ hne]
      change mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
        ((y ^ (i.val + 1) - z ^ (i.val + 1)) • c l0.castSucc + _) = _
      rw [hfactor, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    have hSc_eq : ∀ i ∈ Sc,
        (∑ l ∈ tailCur, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc) =
        (∑ l ∈ tailNext, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc) := by
      intro i hi
      have h0 : y ^ (i.val + 1) - z ^ (i.val + 1) = 0 := by
        simpa [Sc] using hi
      rw [htailCur_eq, Finset.sum_insert hl0_not_next]
      change (y ^ (i.val + 1) - z ^ (i.val + 1)) • c l0.castSucc + _ = _
      rw [h0, zero_smul, zero_add]
    have hS_scale_tgt : ∀ i ∈ S,
        ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K] Ti i =
        mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
          (∑ l ∈ tailNext, ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc) := by
      intro i hi
      have hne : y ^ (i.val + 1) - z ^ (i.val + 1) ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [← TensorProduct.smul_tmul', TensorProduct.smul_tmul]
      dsimp only [Ti]
      rw [smul_inv_smul₀ hne]
    have hpart : (Finset.univ : Finset (Fin n)).val = S.val + Sc.val :=
      (Multiset.filter_add_not (fun i : Fin n ↦ y ^ (i.val + 1) - z ^ (i.val + 1) ≠ 0)
        (Finset.univ : Finset (Fin n)).val).symm
    have hsrc_eq : mainStageTerms K n m' x hx t' =
        ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c l0.castSucc + T0)) ::ₘ
          (evalVec K n y ⊗ₜ[K] (evalVec K m y - Bz) ⊗ₜ[K] c l0.castSucc) ::ₘ
          (S.val.map fun i ↦
            ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
              Bz ⊗ₜ[K] (c l0.castSucc + Ti i))) + ctx := by
      have ht0_eq : c (lastIdx n m) + ∑ l ∈ tailCur, c l.castSucc = c l0.castSucc + T0 := by
        rw [htailCur_eq, Finset.sum_insert hl0_not_next]
        dsimp only [T0]; abel
      have hline2_eq :
          ((Finset.univ : Finset (Fin n)).val.map fun i ↦
            mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
              (∑ l ∈ tailCur,
                ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc)) =
          (S.val.map fun i ↦
            ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K]
              Bz ⊗ₜ[K] (c l0.castSucc + Ti i)) +
          ctxLine2 := by
        rw [hpart, Multiset.map_add]
        congr 1
        · exact Multiset.map_congr rfl fun i hi ↦ hS_scale_src i (Finset.mem_def.mpr hi)
        · refine Multiset.map_congr rfl fun i hi ↦ ?_
          rw [hSc_eq i (Finset.mem_def.mpr hi)]
      have htodo_eq :
          (tailCur.val.map fun l ↦
            evalVec K n (x l.castSucc) ⊗ₜ[K] (evalVec K m (x l.castSucc) - Bz) ⊗ₜ[K]
              c l.castSucc) =
          (evalVec K n y ⊗ₜ[K] (evalVec K m y - Bz) ⊗ₜ[K] c l0.castSucc) ::ₘ ctxTodo := by
        rw [htailCur_eq, Finset.insert_val_of_notMem hl0_not_next, Multiset.map_cons]
      change ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx n m) + ∑ l ∈ tailCur, c l.castSucc)) ::ₘ _) +
        (ctxDone + _) = _
      rw [ht0_eq, hline2_eq, htodo_eq]
      dsimp only [ctx]
      simp only [← Multiset.singleton_add]
      ac_rfl
    have htgt_eq :
        ((Az ⊗ₜ[K] Bz ⊗ₜ[K] T0) ::ₘ
          (evalVec K n y ⊗ₜ[K] evalVec K m y ⊗ₜ[K] c l0.castSucc) ::ₘ
          (S.val.map fun i ↦
            ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K] Ti i)) +
        ctx = mainStageTerms K n m' x hx (t' + 1) := by
      have hline2_eq :
          ((Finset.univ : Finset (Fin n)).val.map fun i ↦
            mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
              (∑ l ∈ tailNext,
                ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc)) =
          (S.val.map fun i ↦
            ((y ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K] Ti i) +
          ctxLine2 := by
        rw [hpart, Multiset.map_add]
        congr 1
        exact (Multiset.map_congr rfl fun i hi ↦ hS_scale_tgt i (Finset.mem_def.mpr hi)).symm
      have hdone_eq :
          (doneNext.val.map fun l ↦
            evalVec K n (x l.castSucc) ⊗ₜ[K] evalVec K m (x l.castSucc) ⊗ₜ[K] c l.castSucc) =
          (evalVec K n y ⊗ₜ[K] evalVec K m y ⊗ₜ[K] c l0.castSucc) ::ₘ ctxDone := by
        rw [hdoneNext_eq, Finset.insert_val_of_notMem hl0_not_done, Multiset.map_cons]
      change _ = ((Az ⊗ₜ[K] Bz ⊗ₜ[K] T0) ::ₘ _) + (_ + ctxTodo)
      rw [hline2_eq, hdone_eq]
      dsimp only [ctx]
      simp only [← Multiset.singleton_add]
      ac_rfl
    rw [← hsrc_eq, htgt_eq] at hC_ctx
    have hScard : S.card ≤ n := by
      simpa using Finset.card_le_univ S
    refine ⟨ft' + (2 * S.card + 1), ?_, ?_⟩
    · calc ft' + (2 * S.card + 1)
        _ ≤ t' * (2 * n + 1) + (2 * n + 1) := by omega
        _ = (t' + 1) * (2 * n + 1) := by ring
    · simpa using hp'.trans K hC_ctx

/-- Step 4 of Theorem 2: final collapse at the last node `lLast = n + m'` in `1` flip and `n`
reductions (`main.tex:631-650`). -/
private theorem main_step_final (n m' : ℕ) (x : Fin (n + (m' + 1) + 1) → K)
    (hx : Function.Injective x) :
    FlipPathMultiset K (mainStageTerms K n m' x hx (n + m'))
      (toomCookPolyMulTerms K n (m' + 1) x hx) 1 n := by
  classical
  let m := m' + 1
  let z := x (lastIdx n m)
  let c : Fin (n + m + 1) → PolySpace K (n + m) := lagrangePoly K n m x hx
  let Bz : PolySpace K m := evalVec K m z
  let Az : PolySpace K n := evalVec K n z
  let lLast : Fin (n + m) := ⟨n + m', by omega⟩
  have htailLast : (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ n + m' ≤ l.val) =
      {lLast} := by
    ext l
    have hl : l.val < n + (m' + 1) := l.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      lLast]
    omega
  have hdoneLast : (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < n + m') =
      Finset.univ.erase lLast := by
    ext l
    have hl : l.val < n + (m' + 1) := l.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    change l.val < n + m' ↔ ¬ l.val = n + m'
    omega
  let yL : K := x lLast.castSucc
  let doneRest : Multiset (PolyMulSpace K n m) :=
    (Finset.univ.erase lLast).val.map fun l ↦
      evalVec K n (x l.castSucc) ⊗ₜ[K] evalVec K m (x l.castSucc) ⊗ₜ[K] c l.castSucc
  have hstageLast : mainStageTerms K n m' x hx (n + m') =
      ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx n m) + c lLast.castSucc)) ::ₘ
        (evalVec K n yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc) ::ₘ
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          ((yL ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K]
            c lLast.castSucc)) + doneRest := by
    change ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx n m) + _)) ::ₘ _) + (_ + _) = _
    rw [htailLast, hdoneLast]
    simp only [Finset.sum_singleton, Finset.singleton_val, Multiset.map_singleton]
    have hmove : ∀ i : Fin n,
        mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
          ((yL ^ (i.val + 1) - z ^ (i.val + 1)) • c lLast.castSucc) =
        ((yL ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K]
          c lLast.castSucc := fun i ↦ by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
    have hmap : ((Finset.univ : Finset (Fin n)).val.map fun i ↦
        mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
          ((yL ^ (i.val + 1) - z ^ (i.val + 1)) • c lLast.castSucc)) =
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          ((yL ^ (i.val + 1) - z ^ (i.val + 1)) • mono K n i.succ) ⊗ₜ[K] Bz ⊗ₜ[K]
            c lLast.castSucc) :=
      Multiset.map_congr rfl fun i _ ↦ hmove i
    rw [hmap]
    change ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx n m) + c lLast.castSucc)) ::ₘ _) +
      (doneRest + {evalVec K n yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc}) = _
    simp only [← Multiset.singleton_add]
    ac_rfl
  have hTC_split : toomCookPolyMulTerms K n m x hx =
      ((Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx n m)) ::ₘ
        (evalVec K n yL ⊗ₜ[K] evalVec K m yL ⊗ₜ[K] c lLast.castSucc) ::ₘ 0) + doneRest := by
    rw [toomCookPolyMulTerms_eq]
    have huniv : (Finset.univ : Finset (Fin (n + m + 1))).val =
        lastIdx n m ::ₘ (Finset.univ : Finset (Fin (n + m))).val.map Fin.castSucc := by
      have h1 : (Finset.univ : Finset (Fin (n + m + 1))) =
          Finset.cons (Fin.last (n + m)) (Finset.univ.map Fin.castSuccEmb)
            (by
              intro h
              rcases Finset.mem_map.mp h with ⟨k, _, hk⟩
              exact Fin.castSucc_ne_last k hk) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_cons, Finset.mem_map, Fin.castSuccEmb_apply,
          true_and, true_iff]
        by_cases hk : k = Fin.last (n + m)
        · exact Or.inl hk
        · exact Or.inr ⟨k.castPred hk, Fin.castSucc_castPred k hk⟩
      rw [h1, Finset.cons_val, Finset.map_val, ← lastIdx_eq_last]
      rfl
    have huniv2 : (Finset.univ : Finset (Fin (n + m))).val =
        lLast ::ₘ (Finset.univ.erase lLast).val := by
      rw [← Finset.insert_val_of_notMem (Finset.notMem_erase lLast _),
        Finset.insert_erase (Finset.mem_univ lLast)]
    rw [huniv, Multiset.map_cons, Multiset.map_map, huniv2, Multiset.map_cons]
    simp only [Function.comp_def, Multiset.cons_add, Multiset.zero_add]
    rfl
  rw [hstageLast, hTC_split]
  cases n with
  | zero =>
    have hAz_eq : Az = evalVec K 0 yL := by
      simp [Az, evalVec_zero_deg]
    rw [hAz_eq]
    have hflip : IsFlipMultiset K
        ((evalVec K 0 yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (evalVec K 0 yL ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx 0 m) + c lLast.castSucc)) ::ₘ 0)
        ((evalVec K 0 yL ⊗ₜ[K] ((evalVec K m yL - Bz) - (-1 : K) • Bz) ⊗ₜ[K]
            c lLast.castSucc) ::ₘ
          (evalVec K 0 yL ⊗ₜ[K] Bz ⊗ₜ[K]
            ((c (lastIdx 0 m) + c lLast.castSucc) + (-1 : K) • c lLast.castSucc)) ::ₘ 0) :=
      IsFlipMultiset.mode1 0 (evalVec K 0 yL) (evalVec K m yL - Bz) Bz
        (c lLast.castSucc) (c (lastIdx 0 m) + c lLast.castSucc) (-1)
    have h1 := (FlipPathMultiset.single_flip K hflip).add_right K doneRest
    have h1v : (evalVec K m yL - Bz) - (-1 : K) • Bz = evalVec K m yL := by
      rw [neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
    have h1w : (c (lastIdx 0 m) + c lLast.castSucc) + (-1 : K) • c lLast.castSucc =
        c (lastIdx 0 m) := by
      rw [neg_smul, one_smul]; abel
    rw [h1v, h1w] at h1
    rw [Multiset.cons_swap (evalVec K 0 yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc),
      Multiset.cons_swap (evalVec K 0 yL ⊗ₜ[K] evalVec K m yL ⊗ₜ[K] c lLast.castSucc)] at h1
    simpa using h1
  | succ n' =>
    have hne : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hred1 := flipPathMultiset_mode1_reduce_finset K (Finset.univ : Finset (Fin (n' + 1)))
      hne (fun i ↦ (yL ^ (i.val + 1) - z ^ (i.val + 1)) • mono K (n' + 1) i.succ)
      Bz (c lLast.castSucc)
    have hsumU : ∑ i : Fin (n' + 1),
        (yL ^ (i.val + 1) - z ^ (i.val + 1)) • mono K (n' + 1) i.succ =
        evalVec K (n' + 1) yL - Az :=
      (evalVec_sub_evalVec K (n' + 1) z yL).symm
    rw [hsumU] at hred1
    have hred1' := (hred1.cons K
        (evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc)).cons K
        (Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx (n' + 1) m) + c lLast.castSucc))
    have hflip : IsFlipMultiset K
        (((evalVec K (n' + 1) yL - Az) ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx (n' + 1) m) + c lLast.castSucc)) ::ₘ
          {evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc})
        ((((evalVec K (n' + 1) yL - Az) - (-1 : K) • Az) ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (Az ⊗ₜ[K] Bz ⊗ₜ[K]
            ((c (lastIdx (n' + 1) m) + c lLast.castSucc) + (-1 : K) • c lLast.castSucc)) ::ₘ
          {evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc}) :=
      IsFlipMultiset.mode2 _ (evalVec K (n' + 1) yL - Az) Az Bz (c lLast.castSucc)
        (c (lastIdx (n' + 1) m) + c lLast.castSucc) (-1)
    have hflip' := FlipPathMultiset.single_flip K hflip
    have hfv : (evalVec K (n' + 1) yL - Az) - (-1 : K) • Az = evalVec K (n' + 1) yL := by
      rw [neg_smul, one_smul, sub_neg_eq_add, sub_add_cancel]
    have hfw : (c (lastIdx (n' + 1) m) + c lLast.castSucc) + (-1 : K) • c lLast.castSucc =
        c (lastIdx (n' + 1) m) := by
      rw [neg_smul, one_smul]; abel
    rw [hfv, hfw] at hflip'
    have hred2 : IsReductionMultiset K
        ((evalVec K (n' + 1) yL ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc) ::ₘ
          {Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)})
        ((evalVec K (n' + 1) yL ⊗ₜ[K] (Bz + (evalVec K m yL - Bz)) ⊗ₜ[K] c lLast.castSucc) ::ₘ
          {Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)}) :=
      IsReductionMultiset.mode2 _ (evalVec K (n' + 1) yL) Bz (evalVec K m yL - Bz)
        (c lLast.castSucc)
    have hred2' := FlipPathMultiset.single_red K hred2
    simp only [add_sub_cancel] at hred2'
    have heq1 :
        ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx (n' + 1) m) + c lLast.castSucc)) ::ₘ
          (evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc) ::ₘ
          {(evalVec K (n' + 1) yL - Az) ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc}) =
        (((evalVec K (n' + 1) yL - Az) ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx (n' + 1) m) + c lLast.castSucc)) ::ₘ
          {evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc}) := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    have heq2 :
        ((evalVec K (n' + 1) yL ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)) ::ₘ
          {evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc}) =
        ((evalVec K (n' + 1) yL ⊗ₜ[K] Bz ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (evalVec K (n' + 1) yL ⊗ₜ[K] (evalVec K m yL - Bz) ⊗ₜ[K] c lLast.castSucc) ::ₘ
          {Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)}) := by
      simp only [← Multiset.singleton_add]
      ac_rfl
    have heq3 :
        ((evalVec K (n' + 1) yL ⊗ₜ[K] evalVec K m yL ⊗ₜ[K] c lLast.castSucc) ::ₘ
          {Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)}) =
        ((Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)) ::ₘ
          (evalVec K (n' + 1) yL ⊗ₜ[K] evalVec K m yL ⊗ₜ[K] c lLast.castSucc) ::ₘ 0) := by
      change (evalVec K (n' + 1) yL ⊗ₜ[K] evalVec K m yL ⊗ₜ[K] c lLast.castSucc) ::ₘ
          (Az ⊗ₜ[K] Bz ⊗ₜ[K] c (lastIdx (n' + 1) m)) ::ₘ 0 = _
      rw [Multiset.cons_swap]
    rw [heq1] at hred1'
    rw [heq2] at hflip'
    rw [heq3] at hred2'
    have hcomb := ((hred1'.trans K hflip').trans K hred2').add_right K doneRest
    have hfl : (0 : ℕ) + 1 + 0 = 1 := rfl
    have hcard_red : ((Finset.univ : Finset (Fin (n' + 1))).card - 1) + 0 + 1 = n' + 1 := by
      simp
    rw [hfl, hcard_red] at hcomb
    exact hcomb

/-- Induction step for Theorem 2 (`main.tex:583-663`): given a path for `(n, m')` at the first
`n + m' + 1` nodes `x_0, …, x_{n+m'}`, construct a path for `(n, m' + 1)` at `x_0, …, x_{n+m'+1}`
adding at most `(n * (m' + 1) + n + (m' + 1)) + (n + m') * (2 * n + 1) + 1` flips and `n`
reductions. -/
private theorem theorem_main_step (n m' : ℕ) (x : Fin (n + (m' + 1) + 1) → K)
    (hx : Function.Injective x) {f_ih : ℕ}
    (hIH : FlipPath K (stdPolyMulRep K n m')
      (toomCookPolyMulRep K n m' (fun l ↦ x l.castSucc) (hx.comp (Fin.castSucc_injective _)))
      f_ih (n * m')) :
    ∃ f ≤ (n * (m' + 1) + n + (m' + 1)) + f_ih + (n + m') * (2 * n + 1) + 1,
      FlipPath K (stdPolyMulRep K n (m' + 1))
        (toomCookPolyMulRep K n (m' + 1) x hx) f (n * (m' + 1)) := by
  classical
  let m := m' + 1
  let z := x (lastIdx n m)
  let c : Fin (n + m + 1) → PolySpace K (n + m) := lagrangePoly K n m x hx
  let x' : Fin (n + m' + 1) → K := fun l ↦ x l.castSucc
  have hx' : Function.Injective x' := hx.comp (Fin.castSucc_injective _)
  let Bz : PolySpace K m := evalVec K m z
  let Az : PolySpace K n := evalVec K n z
  -- Step 1: Lemma B (`n * m + n + m` flips, `0` reductions)
  have hStep1 := lemma_B_multiset K n m x hx
  -- Step 2: Push forward `hIH` along `tripleMap id ψ χ` onto Line 3 of `lemmaBTargetTerms`
  let ψ : PolySpace K m' →ₗ[K] PolySpace K m :=
    (monomialBasis K m').constr K (fun j : Fin (m' + 1) ↦ tildeB K m z j)
  let χ : PolySpace K (n + m') →ₗ[K] PolySpace K (n + m) :=
    (lagrangeBasis K n m' x' hx').constr K
      (fun l : Fin (n + m' + 1) ↦ (x l.castSucc - z) • c l.castSucc)
  have hψ_mono : ∀ j : Fin (m' + 1), ψ (mono K m' j) = tildeB K m z j := by
    intro j
    rw [mono_eq_basis]
    exact Module.Basis.constr_basis _ _ _ _
  have hχ_lag : ∀ l : Fin (n + m' + 1),
      χ (lagrangePoly K n m' x' hx' l) = (x l.castSucc - z) • c l.castSucc := by
    intro l
    rw [← lagrangeBasis_apply K n m' x' hx' l]
    exact Module.Basis.constr_basis _ _ _ _
  have hχ_mono : ∀ (i : Fin (n + 1)) (j : Fin (m' + 1)),
      χ (mono K (n + m') (addFin i j)) =
        ∑ l : Fin (n + m),
          ((x l.castSucc) ^ (i.val + j.val) * (x l.castSucc - z)) • c l.castSucc := by
    intro i j
    rw [← lemma_A K n m' x' hx' i j, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, hχ_lag l, smul_smul]
  have hIH_mapped := (hIH.mapSemilinear LinearMap.id ψ χ).toMultiset K
  let line3Start : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin (n + 1) × Fin m)).val.map fun p ↦
      mono K n p.1 ⊗ₜ[K] tildeB K m z p.2 ⊗ₜ[K]
        (∑ l : Fin (n + m),
          ((x l.castSucc) ^ (p.1.val + p.2.val) * (x l.castSucc - z)) • c l.castSucc)
  let line3End : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin (n + m))).val.map fun l ↦
      evalVec K n (x l.castSucc) ⊗ₜ[K] (evalVec K m (x l.castSucc) - Bz) ⊗ₜ[K] c l.castSucc
  have hmap_src : ((stdPolyMulRep K n m').mapSemilinear LinearMap.id ψ χ).terms = line3Start := by
    simp only [TensorRep.mapSemilinear_terms, stdPolyMulRep_terms, stdPolyMulTerms_eq,
      Multiset.map_map, Function.comp_def, tripleMap_tmul, LinearMap.id_apply, hψ_mono, hχ_mono]
    rfl
  have hmap_tgt : ((toomCookPolyMulRep K n m' x' hx').mapSemilinear LinearMap.id ψ χ).terms =
      line3End := by
    simp only [TensorRep.mapSemilinear_terms, toomCookPolyMulRep_terms, toomCookPolyMulTerms_eq,
      Multiset.map_map, Function.comp_def, tripleMap_tmul, LinearMap.id_apply, hχ_lag]
    refine Multiset.map_congr rfl fun l _ ↦ ?_
    have hψ_eval : ψ (evalVec K m' (x l.castSucc)) =
        ∑ j : Fin (m' + 1), (x l.castSucc) ^ (j : ℕ) • tildeB K m z j := by
      simp only [evalVec_eq_sum, map_sum, map_smul, hψ_mono]
    rw [hψ_eval]
    have hmove : evalVec K n (x l.castSucc) ⊗ₜ[K]
        (∑ j : Fin (m' + 1), (x l.castSucc) ^ (j : ℕ) • tildeB K m z j) ⊗ₜ[K]
        ((x l.castSucc - z) • c l.castSucc) =
        evalVec K n (x l.castSucc) ⊗ₜ[K]
          ((x l.castSucc - z) •
            ∑ j : Fin (m' + 1), (x l.castSucc) ^ (j : ℕ) • tildeB K m z j) ⊗ₜ[K]
          c l.castSucc := by
      rw [← TensorProduct.smul_tmul, TensorProduct.tmul_smul]
    rw [hmove, tildeB_telescope K m' (x l.castSucc) z]
  rw [hmap_src, hmap_tgt] at hIH_mapped
  let t0_init : PolyMulSpace K n m := Az ⊗ₜ[K] Bz ⊗ₜ[K] (∑ l : Fin (n + m + 1), c l)
  let line2_init : Multiset (PolyMulSpace K n m) :=
    (Finset.univ : Finset (Fin n)).val.map fun i ↦
      mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
        (∑ l : Fin (n + m), ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc)
  rw [lemmaBTargetTerms_eq] at hStep1
  have hStep12 : FlipPathMultiset K (stdPolyMulTerms K n m)
      ((t0_init ::ₘ line2_init) + line3End) ((n * m + n + m) + f_ih) (0 + n * m') :=
    hStep1.trans K (hIH_mapped.add_left K (t0_init ::ₘ line2_init))
  have hStage0 : (t0_init ::ₘ line2_init) + line3End = mainStageTerms K n m' x hx 0 := by
    have hfilt_ge : (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ 0 ≤ l.val) =
        Finset.univ := by ext l; simp
    have hfilt_lt : (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < 0) = ∅ := by
      ext l; simp
    have hsum0 : ∑ l : Fin (n + m + 1), c l =
        c (lastIdx n m) + ∑ l : Fin (n + m), c l.castSucc := by
      rw [Fin.sum_univ_castSucc, add_comm (∑ l : Fin (n + m), c l.castSucc)]
      congr 1
      rw [lastIdx_eq_last]
    change ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (∑ l : Fin (n + m + 1), c l)) ::ₘ line2_init) + line3End =
      ((Az ⊗ₜ[K] Bz ⊗ₜ[K] (c (lastIdx n m) +
        ∑ l ∈ (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ 0 ≤ l.val), c l.castSucc)) ::ₘ
        ((Finset.univ : Finset (Fin n)).val.map fun i ↦
          mono K n i.succ ⊗ₜ[K] Bz ⊗ₜ[K]
            (∑ l ∈ (Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ 0 ≤ l.val),
              ((x l.castSucc) ^ (i.val + 1) - z ^ (i.val + 1)) • c l.castSucc))) +
      ((((Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ l.val < 0)).val.map fun l ↦
          evalVec K n (x l.castSucc) ⊗ₜ[K] evalVec K m (x l.castSucc) ⊗ₜ[K] c l.castSucc) +
        (((Finset.univ : Finset (Fin (n + m))).filter (fun l ↦ 0 ≤ l.val)).val.map fun l ↦
          evalVec K n (x l.castSucc) ⊗ₜ[K] (evalVec K m (x l.castSucc) - Bz) ⊗ₜ[K] c l.castSucc))
    rw [hfilt_ge, hfilt_lt, hsum0]
    simp only [Finset.empty_val, Multiset.map_zero, zero_add]
    rfl
  obtain ⟨fLoop, hfLoop, hpLoop⟩ := main_step_loop K n m' x hx (n + m') le_rfl
  have hStep4 := main_step_final K n m' x hx
  rw [hStage0] at hStep12
  have hAll := (hStep12.trans K hpLoop).trans K hStep4
  have hRedEq : 0 + n * m' + 0 + n = n * (m' + 1) := by ring
  rw [hRedEq] at hAll
  refine ⟨(n * m + n + m) + f_ih + fLoop + 1, ?_,
    FlipPathMultiset.toFlipPath K
      (by simpa [stdPolyMulRep_terms, toomCookPolyMulRep_terms] using hAll)⟩
  dsimp only [m]
  omega

/-- Main inductive construction for Theorem 2 (`main.tex:573-663`) achieving at most
`flipBoundRec n m` flips and exact `n * m` reductions for all `n, m : ℕ`. -/
theorem theorem_main_exact (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    ∃ f ≤ flipBoundRec n m,
      FlipPath K (stdPolyMulRep K n m) (toomCookPolyMulRep K n m x hx) f (n * m) := by
  suffices h : ∀ k n m (x : Fin (n + m + 1) → K) (hx : Function.Injective x), n + m = k →
      ∃ f ≤ flipBoundRec n m,
        FlipPath K (stdPolyMulRep K n m) (toomCookPolyMulRep K n m x hx) f (n * m) from
    h (n + m) n m x hx rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n m x hx hk
    by_cases h0 : n = 0 ∧ m = 0
    · rcases h0 with ⟨rfl, rfl⟩
      refine ⟨0, by simp, ?_⟩
      have hEq : stdPolyMulRep K 0 0 = toomCookPolyMulRep K 0 0 x hx := by
        ext
        have hadd : addFin (0 : Fin 1) (0 : Fin 1) = (0 : Fin 1) := by ext; simp
        have h1 : lagrangePoly K 0 0 x hx 0 = mono K 0 0 := by
          have ha := lemma_A K 0 0 x hx 0 0
          rw [hadd] at ha
          simpa using ha
        have hu1 : (Finset.univ : Finset (Fin 1 × Fin 1)) = {(0, 0)} := by
          ext ⟨a, b⟩; fin_cases a; fin_cases b; simp
        have hu2 : (Finset.univ : Finset (Fin 1)) = {0} := by
          ext a; fin_cases a; simp
        rw [stdPolyMulRep_terms, stdPolyMulTerms_eq, toomCookPolyMulRep_terms,
          toomCookPolyMulTerms_eq, hu1, hu2]
        simp [evalVec_zero_deg, h1, hadd]
      rw [hEq]
      exact FlipPath.refl _
    · by_cases hnm : n ≤ m
      · rcases m with _ | m'
        · exfalso; omega
        · obtain ⟨f_ih, hf_ih, hIH⟩ := ih (n + m') (by omega) n m'
            (fun l ↦ x l.castSucc) (hx.comp (Fin.castSucc_injective _)) rfl
          obtain ⟨f, hf, hp⟩ := theorem_main_step K n m' x hx hIH
          refine ⟨f, ?_, hp⟩
          rw [flipBoundRec_step hnm]
          omega
      · rcases n with _ | n'
        · exfalso; omega
        · let xSwap : Fin (m + (n' + 1) + 1) → K := fun l ↦ x ⟨l.val, by omega⟩
          have hxSwap : Function.Injective xSwap := fun a b hab ↦ by
            have := hx hab
            exact Fin.ext (by simpa using congrArg Fin.val this)
          obtain ⟨f_ih, hf_ih, hIH⟩ := ih (m + n') (by omega) m n'
            (fun l ↦ xSwap l.castSucc) (hxSwap.comp (Fin.castSucc_injective _)) rfl
          obtain ⟨f, hf, hp⟩ := theorem_main_step K m n' xSwap hxSwap hIH
          have hp_swapped := FlipPath.polyMul_swap K hx hp
          have hmul : m * (n' + 1) = (n' + 1) * m := Nat.mul_comm _ _
          rw [hmul] at hp_swapped
          refine ⟨f, ?_, hp_swapped⟩
          rw [flipBoundRec_symm (n' + 1) m, flipBoundRec_step (by omega)]
          omega

/-- **Repaired Theorem 2** (`\label{mainthm}`, `main.tex:381-392`): over any field containing at
least `n + m + 1` distinct elements `x_0, …, x_{n+m}`, there is a flip-graph path from the
standard representation of rank `(n + 1)(m + 1)` to the Toom–Cook representation of rank
`n + m + 1` consisting of at most `n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1)`
flips and exactly `n * m` reductions. -/
theorem theorem_main_repaired (n m : ℕ) (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    ∃ f ≤ n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1),
      FlipPath K (stdPolyMulRep K n m) (toomCookPolyMulRep K n m x hx) f (n * m) := by
  obtain ⟨f, hf, hp⟩ := theorem_main_exact K n m x hx
  exact ⟨f, hf.trans (flipBoundRec_le n m), hp⟩

/-- **Large-degree recovery of literal Theorem 2**: whenever `5 ≤ n ∧ 5 ≤ m` (or `n = 0 ∧ m = 0`),
the paper's literal cubic flip bound `n * m * (2 * n + 2 * m + 1)` holds unconditionally. -/
theorem theorem_main_literal_of_large {n m : ℕ} (h : (n = 0 ∧ m = 0) ∨ (5 ≤ n ∧ 5 ≤ m))
    (x : Fin (n + m + 1) → K) (hx : Function.Injective x) :
    ∃ f ≤ n * m * (2 * n + 2 * m + 1),
      FlipPath K (stdPolyMulRep K n m) (toomCookPolyMulRep K n m x hx) f (n * m) := by
  obtain ⟨f, hf, hp⟩ := theorem_main_exact K n m x hx
  exact ⟨f, hf.trans (flipBoundRec_le_literal h), hp⟩

private theorem flipPath_eq_of_zero {T : PolyMulSpace ℚ 0 1}
    {R₁ R₂ : TensorRep ℚ T} (p : FlipPath ℚ R₁ R₂ 0 0) : R₁ = R₂ := by
  cases p
  rfl

/-- **Counterexample to literal Theorem 2** (`main.tex:381-392`): at `n = 0, m = 1` over `ℚ`
with distinct nodes `x = ![0, 1]`, the literal flip bound `n * m * (2 * n + 2 * m + 1)` equals
`0`, yet `stdPolyMulRep ℚ 0 1 ≠ toomCookPolyMulRep ℚ 0 1 x hx`, so no path with `0` flips and
`0` reductions exists. -/
theorem theorem_main_literal_counterexample :
    ∃ (x : Fin 2 → ℚ) (hx : Function.Injective x),
      ∀ f ≤ 0 * 1 * (2 * 0 + 2 * 1 + 1),
        ¬ FlipPath ℚ (stdPolyMulRep ℚ 0 1) (toomCookPolyMulRep ℚ 0 1 x hx) f (0 * 1) := by
  let x : Fin 2 → ℚ := ![0, 1]
  have hx : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [x] at hab ⊢
  refine ⟨x, hx, fun f hf p ↦ ?_⟩
  have hf0 : f = 0 := by omega
  subst hf0
  have h0 : 0 * 1 = 0 := rfl
  rw [h0] at p
  have heq : stdPolyMulRep ℚ 0 1 = toomCookPolyMulRep ℚ 0 1 x hx := flipPath_eq_of_zero p
  let π := lastSliceMap ℚ 0 1 x hx
  let hB := (monomialBasis ℚ 0).tensorProduct (monomialBasis ℚ 1)
  have : FiniteDimensional ℚ (PolySpace ℚ 0 ⊗[ℚ] PolySpace ℚ 1) := Module.Finite.of_basis hB
  have hz : x (lastIdx 0 1) ≠ 0 := by
    have : lastIdx 0 1 = 1 := by ext; simp [lastIdx_val]
    rw [this]; norm_num [x]
  have hstd_fin : Module.finrank ℚ (sliceSpan π (stdPolyMulRep ℚ 0 1).terms) = 2 := by
    simpa using finrank_lastSlice_std ℚ 0 1 x hx hz
  have htc_le : sliceSpan π (toomCookPolyMulRep ℚ 0 1 x hx).terms ≤
      Submodule.span ℚ {evalVec ℚ 0 (x 1) ⊗ₜ[ℚ] evalVec ℚ 1 (x 1)} := by
    rw [sliceSpan_eq_span, Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_ofPred_eq, toomCookPolyMulRep_terms, toomCookPolyMulTerms_eq] at ht
    rcases Multiset.mem_map.mp ht with ⟨k, _, rfl⟩
    rw [lastSliceMap_tmul, Module.Basis.coord_apply, ← lagrangeBasis_apply, Module.Basis.repr_self]
    fin_cases k
    · change (Finsupp.single (0 : Fin 2) (1 : ℚ)) (lastIdx 0 1) • _ ∈ _
      have hne : lastIdx 0 1 ≠ (0 : Fin 2) := by
        intro h; have := congrArg Fin.val h; simp [lastIdx_val] at this
      rw [Finsupp.single_eq_of_ne hne, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hle1 : Module.finrank ℚ (sliceSpan π (toomCookPolyMulRep ℚ 0 1 x hx).terms) ≤ 1 :=
    (Submodule.finrank_mono htc_le).trans (finrank_span_singleton_le_one _)
  rw [heq] at hstd_fin
  omega

end MainTheorem

end Papers.arxiv_2502_06264

end
