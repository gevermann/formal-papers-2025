module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amolak Ratan Kalra, Pulkit Sinha,
   "Stabilizer Ranks, Barnes Wall Lattices and Magic Monotones", arXiv:2503.04101,
   https://arxiv.org/abs/2503.04101, DOI: https://doi.org/10.22331/q-2026-07-29-2179. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04101.CliffordActions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dehaene–De Moor Quadratic-Affine Normal Form for Stabilizer States

This module proves the quadratic-affine normal form for all `n`-qubit stabilizer states and derives
the equal-amplitude, power-of-two support property
`Papers.arxiv_2503_04101.IsStabilizerStateUpToPhase.const_norm_on_support`.
-/

public section

namespace Papers.arxiv_2503_04101

open Cslib.Quantum Matrix Finset
open scoped ComplexOrder

/-! ### Phase Powers, Parity Helpers, and Quadratic-Phase Functions -/

private noncomputable def iPow (z : ZMod 4) : ℂ := Complex.I ^ z.val

private theorem iPow_val (n : ℕ) : iPow (n : ZMod 4) = Complex.I ^ n := by
  rw [iPow, ZMod.val_natCast]
  have h4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]

private theorem iPow_zero : iPow 0 = 1 := by
  simpa using iPow_val 0

private theorem iPow_one : iPow 1 = Complex.I := by
  simpa using iPow_val 1

private theorem iPow_two : iPow 2 = -1 := by
  simpa [Complex.I_sq] using iPow_val 2

private theorem iPow_three : iPow 3 = -Complex.I := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simpa [h3] using iPow_val 3

private theorem norm_iPow (z : ZMod 4) : ‖iPow z‖ = 1 := by
  simp [iPow]

private theorem iPow_add (z₁ z₂ : ZMod 4) : iPow (z₁ + z₂) = iPow z₁ * iPow z₂ := by
  rw [← ZMod.natCast_zmod_val z₁, ← ZMod.natCast_zmod_val z₂, ← Nat.cast_add, iPow_val,
    pow_add, iPow_val, iPow_val]

private theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  match z with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

private theorem zmod4_cases (k : ZMod 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
  match k with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => Or.inr (Or.inr (Or.inr rfl))

private theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private theorem zmod2_sub_eq_add_add (a b c : ZMod 2) : a - b = (a + c - b) + c := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases c with rfl | rfl <;> decide

private theorem zmod2_bool_eq (z : ZMod 2) : (if (z == 1) then (1 : ZMod 2) else 0) = z := by
  rcases zmod2_cases z with rfl | rfl <;> decide

private theorem zmod2_solve (u₁ u₂ u₃ u₄ : ZMod 2) (h : u₂ + (u₁ + u₃) - u₄ = 0) :
    u₁ = u₂ - u₃ + u₄ := by
  rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases u₂ with rfl | rfl <;>
    rcases zmod2_cases u₃ with rfl | rfl <;> rcases zmod2_cases u₄ with rfl | rfl <;>
    first | decide | exact absurd h (by decide)

private theorem zmod2_cancel3 (u₁ u₂ u₃ : ZMod 2) :
    (u₁ - u₃) + ((u₁ - u₂ + u₃) + u₂) = 0 := by
  rcases zmod2_cases u₁ with rfl | rfl <;> rcases zmod2_cases u₂ with rfl | rfl <;>
    rcases zmod2_cases u₃ with rfl | rfl <;> decide

private def bitToZ4 (b : Bool) : ZMod 4 := if b then 1 else 0

private def boolToZ2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun i ↦ if x i then 1 else 0

private def xorFinset {α : Type*} (S : Finset α) (f : α → Bool) : Bool :=
  (∑ i ∈ S, if f i then (1 : ZMod 2) else 0) == 1

private theorem xorFinset_empty {α : Type*} (f : α → Bool) : xorFinset ∅ f = false := by
  simp [xorFinset]

private theorem xorFinset_insert {α : Type*} [DecidableEq α] {k : α} {S : Finset α}
    (hk : k ∉ S) (f : α → Bool) :
    xorFinset (insert k S) f = xor (f k) (xorFinset S f) := by
  simp only [xorFinset, Finset.sum_insert hk]
  generalize (∑ i ∈ S, if f i then (1 : ZMod 2) else 0) = s
  fin_cases s <;> cases f k <;> decide

private theorem xorFinset_singleton {α : Type*} (k : α) (f : α → Bool) :
    xorFinset {k} f = f k := by
  simp only [xorFinset, Finset.sum_singleton]
  cases f k <;> decide

private theorem sum_bool_eq_ite_xorFinset {α : Type*} (S : Finset α) (f : α → Bool) :
    (∑ i ∈ S, if f i then (1 : ZMod 2) else 0) = if xorFinset S f then 1 else 0 :=
  (zmod2_bool_eq _).symm

private theorem two_mul_bitToZ4_xorFinset {α : Type*} (S : Finset α)
    (f : α → Bool) :
    2 * bitToZ4 (xorFinset S f) = ∑ i ∈ S, 2 * bitToZ4 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [xorFinset_empty, bitToZ4]
  | insert k S hk ih =>
    rw [xorFinset_insert hk, Finset.sum_insert hk, ← ih]
    cases f k <;> cases xorFinset S f <;> decide

private def evalPhaseQuad {n : ℕ} (c : ZMod 4) (a : Fin n → ZMod 4) (q : Fin n → Fin n → Bool)
    (x : Fin n → Bool) : ZMod 4 :=
  c + ∑ i, a i * bitToZ4 (x i) +
    2 * ∑ i, ∑ j, if q i j && x i && x j then (1 : ZMod 4) else 0

private def IsPhaseQuad {n : ℕ} (f : (Fin n → Bool) → ZMod 4) : Prop :=
  ∃ c a q, ∀ x, f x = evalPhaseQuad c a q x

private theorem isPhaseQuad_const {n : ℕ} (c : ZMod 4) :
    IsPhaseQuad (fun _ : Fin n → Bool ↦ c) :=
  ⟨c, 0, fun _ _ ↦ false, fun _ ↦ by simp [evalPhaseQuad]⟩

private theorem isPhaseQuad_add {n : ℕ} {f₁ f₂ : (Fin n → Bool) → ZMod 4}
    (h₁ : IsPhaseQuad f₁) (h₂ : IsPhaseQuad f₂) :
    IsPhaseQuad (fun x ↦ f₁ x + f₂ x) := by
  rcases h₁ with ⟨c₁, a₁, q₁, hf₁⟩
  rcases h₂ with ⟨c₂, a₂, q₂, hf₂⟩
  refine ⟨c₁ + c₂, a₁ + a₂, fun i j ↦ xor (q₁ i j) (q₂ i j), fun x ↦ ?_⟩
  dsimp only
  rw [hf₁ x, hf₂ x]
  simp only [evalPhaseQuad, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hq : 2 * (∑ i, ∑ j, if (xor (q₁ i j) (q₂ i j)) && x i && x j then (1 : ZMod 4) else 0) =
      2 * (∑ i, ∑ j, if q₁ i j && x i && x j then (1 : ZMod 4) else 0) +
      2 * (∑ i, ∑ j, if q₂ i j && x i && x j then (1 : ZMod 4) else 0) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases q₁ i j <;> cases q₂ i j <;> cases x i <;> cases x j <;> decide
  rw [hq]
  ring

private theorem isPhaseQuad_smul {n : ℕ} (k : ZMod 4) {f : (Fin n → Bool) → ZMod 4}
    (hf : IsPhaseQuad f) : IsPhaseQuad (fun x ↦ k * f x) := by
  rcases hf with ⟨c, a, q, h⟩
  refine ⟨k * c, fun i ↦ k * a i, fun i j ↦ if k = 1 ∨ k = 3 then q i j else false, fun x ↦ ?_⟩
  dsimp only
  rw [h x]
  simp only [evalPhaseQuad, mul_add, Finset.mul_sum, mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hpt (b₁ b₂ b₃ : Bool) :
      k * (2 * if b₁ && b₂ && b₃ then (1 : ZMod 4) else 0) =
      2 * if (if k = 1 ∨ k = 3 then b₁ else false) && b₂ && b₃ then 1 else 0 := by
    rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  exact hpt (q i j) (x i) (x j)

private theorem isPhaseQuad_two_mul_and {n : ℕ} (j : Fin n) (S : Finset (Fin n)) (d : Bool) :
    IsPhaseQuad (fun x : Fin n → Bool ↦
      2 * bitToZ4 (x j && (xor d (xorFinset S x)))) := by
  induction S using Finset.induction_on with
  | empty =>
    cases d
    · have heq : (fun x : Fin n → Bool ↦ 2 * bitToZ4 (x j && xor false (xorFinset ∅ x))) =
          fun _ ↦ 0 := funext fun x ↦ by simp [xorFinset_empty, bitToZ4]
      rw [heq]; exact isPhaseQuad_const 0
    · refine ⟨0, fun i ↦ if i = j then 2 else 0, fun _ _ ↦ false, fun x ↦ ?_⟩
      simp only [evalPhaseQuad, xorFinset_empty, Bool.xor_false, Bool.and_true, zero_add,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
  | insert k S hk ih =>
    have hsplit : (fun x : Fin n → Bool ↦
        2 * bitToZ4 (x j && xor d (xorFinset (insert k S) x))) =
        fun x ↦ 2 * bitToZ4 (x j && xor d (xorFinset S x)) + 2 * bitToZ4 (x j && x k) := by
      funext x
      rw [xorFinset_insert hk]
      cases x j <;> cases x k <;> cases d <;> cases xorFinset S x <;> decide
    have hjk : IsPhaseQuad (fun x : Fin n → Bool ↦ 2 * bitToZ4 (x j && x k)) := by
      refine ⟨0, 0, fun a b ↦ (a == j) && (b == k), fun x ↦ ?_⟩
      simp only [evalPhaseQuad, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · cases x j <;> cases x k <;> simp [bitToZ4]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsplit]
    exact isPhaseQuad_add ih hjk

/-- Lifting any affine Boolean function `d ⊕ ⨁_{i ∈ S} x_i` to `ZMod 4` is quadratic-phase. -/
private theorem isPhaseQuad_affine_bool {n : ℕ} (S : Finset (Fin n)) (d : Bool) :
    IsPhaseQuad (fun x : Fin n → Bool ↦ bitToZ4 (xor d (xorFinset S x))) := by
  induction S using Finset.induction_on with
  | empty =>
    have heq : (fun x : Fin n → Bool ↦ bitToZ4 (xor d (xorFinset ∅ x))) =
        fun _ ↦ bitToZ4 d := funext fun x ↦ by simp [xorFinset_empty]
    rw [heq]; exact isPhaseQuad_const (bitToZ4 d)
  | insert k S hk ih =>
    have hsplit : (fun x : Fin n → Bool ↦ bitToZ4 (xor d (xorFinset (insert k S) x))) =
        fun x ↦ (bitToZ4 (x k) + bitToZ4 (xor d (xorFinset S x))) +
          2 * bitToZ4 (x k && xor d (xorFinset S x)) := by
      funext x
      rw [xorFinset_insert hk]
      cases x k <;> cases d <;> cases xorFinset S x <;> decide
    have hlin : IsPhaseQuad (fun x : Fin n → Bool ↦ bitToZ4 (x k)) := by
      refine ⟨0, fun i ↦ if i = k then 1 else 0, fun _ _ ↦ false, fun x ↦ ?_⟩
      simp [evalPhaseQuad]
    rw [hsplit]
    exact isPhaseQuad_add (isPhaseQuad_add hlin ih) (isPhaseQuad_two_mul_and k S d)

/-- Any affine `ZMod 2` functional can be expressed as `xor d (xorFinset S x)`. -/
private theorem exists_finset_xor_of_affine {n : ℕ}
    (L : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) (d₀ : ZMod 2) :
    ∃ (S : Finset (Fin n)) (d : Bool), ∀ x : Fin n → Bool,
      (L (boolToZ2 x) + d₀ == 1) = xor d (xorFinset S x) := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ L (Pi.single i 1) = 1
  refine ⟨S, d₀ == 1, fun x ↦ ?_⟩
  have hL : L (boolToZ2 x) = ∑ i ∈ S, (if x i then (1 : ZMod 2) else 0) := by
    have hdecomp : boolToZ2 x = ∑ i : Fin n, (if x i then (1 : ZMod 2) else 0) • Pi.single i 1 := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [boolToZ2]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    conv_lhs => rw [hdecomp]
    rw [map_sum, ← Finset.sum_subset (Finset.filter_subset (fun i ↦ L (Pi.single i 1) = 1)
      Finset.univ)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, smul_eq_mul, (Finset.mem_filter.mp hi).2, mul_one]
    · intro i _ hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h0 : L (Pi.single i 1) = 0 := by
        rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (L (Pi.single i 1)) with h | h
        · exact h
        · exact absurd h hi
      rw [map_smul, h0, smul_zero]
  rw [hL, sum_bool_eq_ite_xorFinset S x]
  fin_cases d₀ <;> cases xorFinset S x <;> decide

/-- Substituting an affine Boolean function `ℓ(x) = d ⊕ ⨁_{k ∈ S} x_k` into coordinate `j`
preserves `IsPhaseQuad`. -/
private theorem isPhaseQuad_subst_update {n : ℕ} {f : (Fin n → Bool) → ZMod 4}
    (hf : IsPhaseQuad f) (j : Fin n) (S : Finset (Fin n)) (d : Bool) :
    IsPhaseQuad (fun x ↦ f (Function.update x j (xor d (xorFinset S x)))) := by
  let ℓ : (Fin n → Bool) → Bool := fun x ↦ xor d (xorFinset S x)
  rcases hf with ⟨c, a, q, hfeq⟩
  have hconst : IsPhaseQuad (fun _ : Fin n → Bool ↦ c) := isPhaseQuad_const c
  have hlin_all : IsPhaseQuad (fun x ↦ ∑ i, a i * bitToZ4 (Function.update x j (ℓ x) i)) := by
    have hterm (i : Fin n) : IsPhaseQuad (fun x ↦ a i * bitToZ4 (Function.update x j (ℓ x) i)) := by
      by_cases hi : i = j
      · subst hi
        simp only [Function.update_self]
        exact isPhaseQuad_smul (a i) (isPhaseQuad_affine_bool S d)
      · simp only [Function.update_of_ne hi]
        refine ⟨0, fun k ↦ if k = i then a i else 0, fun _ _ ↦ false, fun x ↦ ?_⟩
        simp [evalPhaseQuad]
    have hsum : ∀ T : Finset (Fin n),
        IsPhaseQuad (fun x ↦ ∑ i ∈ T, a i * bitToZ4 (Function.update x j (ℓ x) i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using isPhaseQuad_const (n := n) 0
      | insert k T hk ih =>
        have heq : (fun x ↦ ∑ i ∈ insert k T, a i * bitToZ4 (Function.update x j (ℓ x) i)) =
            fun x ↦ a k * bitToZ4 (Function.update x j (ℓ x) k) +
              ∑ i ∈ T, a i * bitToZ4 (Function.update x j (ℓ x) i) :=
          funext fun _ ↦ Finset.sum_insert hk
        rw [heq]; exact isPhaseQuad_add (hterm k) ih
    exact hsum Finset.univ
  have hquad_all : IsPhaseQuad (fun x ↦
      2 * ∑ i, ∑ k, if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
        then (1 : ZMod 4) else 0) := by
    have hpair (i k : Fin n) : IsPhaseQuad (fun x ↦
        2 * if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
          then (1 : ZMod 4) else 0) := by
      by_cases hqik : q i k = false
      · have heq : (fun x ↦ 2 * if q i k && Function.update x j (ℓ x) i &&
            Function.update x j (ℓ x) k then (1 : ZMod 4) else 0) = fun _ ↦ 0 :=
          funext fun _ ↦ by simp [hqik]
        rw [heq]; exact isPhaseQuad_const 0
      · have hqtrue : q i k = true := Bool.eq_true_of_not_eq_false hqik
        simp only [hqtrue, Bool.true_and]
        by_cases hi : i = j <;> by_cases hk : k = j
        · subst i; subst k
          have heq : (fun x ↦ 2 * if Function.update x j (ℓ x) j && Function.update x j (ℓ x) j
              then (1 : ZMod 4) else 0) = fun x ↦ 2 * bitToZ4 (ℓ x) :=
            funext fun _ ↦ by simp only [Function.update_self, Bool.and_self, bitToZ4]
          rw [heq]; exact isPhaseQuad_smul 2 (isPhaseQuad_affine_bool S d)
        · subst i
          have heq : (fun x ↦ 2 * if Function.update x j (ℓ x) j && Function.update x j (ℓ x) k
              then (1 : ZMod 4) else 0) = fun x ↦ 2 * bitToZ4 (x k && ℓ x) :=
            funext fun _ ↦ by simp only [Function.update_self, Function.update_of_ne hk, bitToZ4,
              Bool.and_comm]
          rw [heq]; exact isPhaseQuad_two_mul_and k S d
        · subst k
          have heq : (fun x ↦ 2 * if Function.update x j (ℓ x) i && Function.update x j (ℓ x) j
              then (1 : ZMod 4) else 0) = fun x ↦ 2 * bitToZ4 (x i && ℓ x) :=
            funext fun _ ↦ by simp only [Function.update_self, Function.update_of_ne hi, bitToZ4]
          rw [heq]; exact isPhaseQuad_two_mul_and i S d
        · refine ⟨0, 0, fun a b ↦ (a == i) && (b == k), fun x ↦ ?_⟩
          simp only [evalPhaseQuad, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
            Function.update_of_ne hi, Function.update_of_ne hk]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro a _ ha
            exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
          · intro h; exact absurd (Finset.mem_univ i) h
    have hsum_inner (i : Fin n) : ∀ T : Finset (Fin n), IsPhaseQuad (fun x ↦
        2 * ∑ k ∈ T, if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
          then (1 : ZMod 4) else 0) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using isPhaseQuad_const (n := n) 0
      | insert k T hk ih =>
        have heq : (fun x ↦ 2 * ∑ m ∈ insert k T,
              if q i m && Function.update x j (ℓ x) i && Function.update x j (ℓ x) m
                then (1 : ZMod 4) else 0) =
            fun x ↦ (2 * if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
                then (1 : ZMod 4) else 0) +
              2 * ∑ m ∈ T, if q i m && Function.update x j (ℓ x) i && Function.update x j (ℓ x) m
                then (1 : ZMod 4) else 0 :=
          funext fun _ ↦ by rw [Finset.sum_insert hk, mul_add]
        rw [heq]; exact isPhaseQuad_add (hpair i k) ih
    have hsum_outer : ∀ T : Finset (Fin n), IsPhaseQuad (fun x ↦
        2 * ∑ i ∈ T, ∑ k, if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
          then (1 : ZMod 4) else 0) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using isPhaseQuad_const (n := n) 0
      | insert i T hi ih =>
        have heq : (fun x ↦ 2 * ∑ m ∈ insert i T, ∑ k,
              if q m k && Function.update x j (ℓ x) m && Function.update x j (ℓ x) k
                then (1 : ZMod 4) else 0) =
            fun x ↦ (2 * ∑ k, if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
                then (1 : ZMod 4) else 0) +
              2 * ∑ m ∈ T, ∑ k, if q m k && Function.update x j (ℓ x) m &&
                Function.update x j (ℓ x) k then (1 : ZMod 4) else 0 :=
          funext fun _ ↦ by rw [Finset.sum_insert hi, mul_add]
        rw [heq]; exact isPhaseQuad_add (hsum_inner i Finset.univ) ih
    exact hsum_outer Finset.univ
  have heq : (fun x ↦ f (Function.update x j (ℓ x))) =
      fun x ↦ (c + ∑ i, a i * bitToZ4 (Function.update x j (ℓ x) i)) +
        2 * ∑ i, ∑ k, if q i k && Function.update x j (ℓ x) i && Function.update x j (ℓ x) k
          then (1 : ZMod 4) else 0 :=
    funext fun x ↦ hfeq (Function.update x j (ℓ x))
  rw [heq]
  exact isPhaseQuad_add (isPhaseQuad_add hconst hlin_all) hquad_all

/-! ### Quadratic-Affine Normal Form Preservation under Clifford Generators -/

/-- A state in Dehaene–De Moor quadratic-affine normal form. -/
private def IsQuadAffineState {n : ℕ} (ψ : Qubits n) : Prop :=
  ∃ (x₀ : Fin n → ZMod 2) (V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (ω : ℂ) (f : (Fin n → Bool) → ZMod 4),
    ‖ω‖ = 1 ∧ IsPhaseQuad f ∧
    ∀ x : Fin n → Bool,
      ψ.ofLp x = @ite ℂ (boolToZ2 x - x₀ ∈ V) (Classical.propDecidable _)
        (ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f x)) 0

private theorem isQuadAffineState_ketZero (n : ℕ) : IsQuadAffineState (ketZero n) := by
  classical
  refine ⟨0, ⊥, 1, fun _ ↦ 0, by norm_num, isPhaseQuad_const 0, fun x ↦ ?_⟩
  have hcard : Nat.card (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩, ⟨0⟩⟩
    have ha : (a : Fin n → ZMod 2) = 0 := by
      have h := a.2; rw [Submodule.mem_bot] at h; exact h
    have hb : (b : Fin n → ZMod 2) = 0 := by
      have h := b.2; rw [Submodule.mem_bot] at h; exact h
    rw [ha, hb]
  have hmem : (boolToZ2 x - 0 ∈ (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2))) ↔
      x = fun _ ↦ false := by
    rw [sub_zero, Submodule.mem_bot, funext_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    cases hx : x i <;> simp [boolToZ2, hx]
  rw [ketZero_eq_ket, ket_apply, hcard, Nat.cast_one, Real.sqrt_one, inv_one,
    Complex.ofReal_one, one_mul, iPow_zero, mul_one]
  exact if_congr hmem.symm rfl rfl

private theorem isQuadAffineState_gateS {n : ℕ} (A : Fin 1 ↪ Fin n) {ψ : Qubits n}
    (hψ : IsQuadAffineState ψ) : IsQuadAffineState (unitaryEquiv (place A gateS) ψ) := by
  classical
  rcases hψ with ⟨x₀, V, ω, f, hω, hf, hval⟩
  have hbit : IsPhaseQuad (fun x : Fin n → Bool ↦ bitToZ4 (x (A 0))) := by
    refine ⟨0, fun i ↦ if i = A 0 then 1 else 0, fun _ _ ↦ false, fun x ↦ ?_⟩
    simp [evalPhaseQuad]
  refine ⟨x₀, V, ω, fun x ↦ f x + bitToZ4 (x (A 0)), hω, isPhaseQuad_add hf hbit, fun x ↦ ?_⟩
  rw [unitaryEquiv_place_gateS, hval x]
  by_cases hmem : boolToZ2 x - x₀ ∈ V
  · rw [ite_eq_left hmem, ite_eq_left hmem, iPow_add]
    have hI : iPow (bitToZ4 (x (A 0))) = if x (A 0) then Complex.I else 1 := by
      cases x (A 0) <;> simp [bitToZ4, iPow_zero, iPow_one]
    rw [hI]
    ring
  · rw [ite_eq_right hmem, ite_eq_right hmem, mul_zero]

private theorem isQuadAffineState_gateCX {n : ℕ} (A : Fin 2 ↪ Fin n) {ψ : Qubits n}
    (hψ : IsQuadAffineState ψ) : IsQuadAffineState (unitaryEquiv (place A gateCX) ψ) := by
  classical
  rcases hψ with ⟨x₀, V, ω, f, hω, hf, hval⟩
  have hA01 : A 0 ≠ A 1 := fun h ↦ by have := A.injective h; simp at this
  let T : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2) :=
    LinearEquiv.ofInvolutive
      { toFun := fun v ↦ Function.update v (A 1) (v (A 1) + v (A 0))
        map_add' := fun u v ↦ by
          funext i; by_cases hi : i = A 1 <;> simp [hi]; ring
        map_smul' := fun r v ↦ by
          funext i; by_cases hi : i = A 1 <;> simp [hi]; ring }
      (fun v ↦ by
        funext i
        by_cases hi : i = A 1
        · subst hi
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
            Function.update_of_ne hA01]
          rw [add_assoc, zmod2_add_self, add_zero]
        · simp [hi])
  have hT_apply (v : Fin n → ZMod 2) :
      T v = Function.update v (A 1) (v (A 1) + v (A 0)) := rfl
  have hTbool (x : Fin n → Bool) :
      T (boolToZ2 x) = boolToZ2 (Function.update x (A 1) (xor (x (A 1)) (x (A 0)))) := by
    funext i
    rw [hT_apply]
    by_cases hi : i = A 1
    · subst hi
      simp only [Function.update_self, boolToZ2]
      cases x (A 1) <;> cases x (A 0) <;> decide
    · simp [hi, boolToZ2]
  let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := V.comap T.toLinearMap
  have hcard : Nat.card V' = Nat.card V := by
    refine Nat.card_congr
      { toFun := fun v ↦ ⟨T v.1, v.2⟩
        invFun := fun v ↦ ⟨T.symm v.1, by change T (T.symm v.1) ∈ V; simp [v.2]⟩
        left_inv := fun v ↦ Subtype.ext (T.symm_apply_apply v.1)
        right_inv := fun v ↦ Subtype.ext (T.apply_symm_apply v.1) }
  have hS_phase : IsPhaseQuad (fun x ↦ f (Function.update x (A 1) (xor (x (A 1)) (x (A 0))))) := by
    have hfold : (fun x : Fin n → Bool ↦
          f (Function.update x (A 1) (xor false (xorFinset ({A 0, A 1} : Finset (Fin n)) x)))) =
        fun x ↦ f (Function.update x (A 1) (xor (x (A 1)) (x (A 0)))) := by
      funext x
      congr 2
      rw [xorFinset_insert (by simp [hA01]), xorFinset_singleton]
      cases x (A 0) <;> cases x (A 1) <;> decide
    rw [← hfold]
    exact isPhaseQuad_subst_update hf (A 1) {A 0, A 1} false
  refine ⟨T.symm x₀, V', ω, fun x ↦ f (Function.update x (A 1) (xor (x (A 1)) (x (A 0)))),
    hω, hS_phase, fun x ↦ ?_⟩
  rw [unitaryEquiv_place_gateCX, hval, hcard]
  have hmem : (boolToZ2 (Function.update x (A 1) (xor (x (A 1)) (x (A 0)))) - x₀ ∈ V) ↔
      (boolToZ2 x - T.symm x₀ ∈ V') := by
    rw [← hTbool x]
    change T (boolToZ2 x) - x₀ ∈ V ↔ T (boolToZ2 x - T.symm x₀) ∈ V
    rw [map_sub, T.apply_symm_apply]
  exact if_congr hmem rfl rfl

private theorem exp_I_pi_div_four_eq :
    Complex.exp (Complex.I * (Real.pi / 4)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) := by
  have h1 : Complex.exp (Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hhalf : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [h2]; linarith
  rw [h1, hhalf]; ring

private theorem isQuadAffineState_gateH {n : ℕ} (A : Fin 1 ↪ Fin n) {ψ : Qubits n}
    (hψ : IsQuadAffineState ψ) : IsQuadAffineState (unitaryEquiv (place A gateH) ψ) := by
  classical
  rcases hψ with ⟨x₀, V, ω, f, hω, hf, hval⟩
  let j : Fin n := A 0
  let ej : Fin n → ZMod 2 := Pi.single j 1
  have hZ2_upd_false (x : Fin n → Bool) :
      boolToZ2 (Function.update x j false) =
        if x j then boolToZ2 x + ej else boolToZ2 x := by
    funext i
    by_cases hi : i = j
    · subst hi
      cases hx : x j <;> simp [boolToZ2, ej, hx, zmod2_add_self]
    · cases x j <;> simp [boolToZ2, ej, hi]
  have hZ2_upd_true (x : Fin n → Bool) :
      boolToZ2 (Function.update x j true) =
        if x j then boolToZ2 x else boolToZ2 x + ej := by
    funext i
    by_cases hi : i = j
    · subst hi
      cases hx : x j <;> simp [boolToZ2, ej, hx]
    · cases x j <;> simp [boolToZ2, ej, hi]
  by_cases hej : ej ∈ V
  · -- Case 1: `e_j ∈ V`
    have hmem_f (x : Fin n → Bool) :
        (boolToZ2 (Function.update x j false) - x₀ ∈ V) ↔ (boolToZ2 x - x₀ ∈ V) := by
      rw [hZ2_upd_false]
      cases x j
      · simp
      · simp only [↓reduceIte]
        rw [add_sub_right_comm]
        exact ⟨fun h ↦ by simpa using V.sub_mem h hej, fun h ↦ V.add_mem h hej⟩
    have hmem_t (x : Fin n → Bool) :
        (boolToZ2 (Function.update x j true) - x₀ ∈ V) ↔ (boolToZ2 x - x₀ ∈ V) := by
      rw [hZ2_upd_true]
      cases x j
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [add_sub_right_comm]
        exact ⟨fun h ↦ by simpa using V.sub_mem h hej, fun h ↦ V.add_mem h hej⟩
      · simp
    rcases hf with ⟨c, a, q, hfeq⟩
    let cBit : ZMod 4 := a j + 2 * (if q j j then (1 : ZMod 4) else 0)
    let S_off : Finset (Fin n) :=
      (Finset.univ.erase j).filter fun i ↦ xor (q i j) (q j i)
    let L_off : (Fin n → Bool) → Bool := fun x ↦ xorFinset S_off x
    have hj_not : j ∉ S_off := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
    have hdiff (x : Fin n → Bool) :
        f (Function.update x j true) - f (Function.update x j false) =
          cBit + 2 * bitToZ4 (L_off x) := by
      rw [hfeq, hfeq]
      simp only [evalPhaseQuad]
      have hlin : (∑ i, a i * bitToZ4 (Function.update x j true i)) -
          (∑ i, a i * bitToZ4 (Function.update x j false i)) = a j := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp [bitToZ4]
        · intro i _ hi; simp [Function.update_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hquad :
          2 * (∑ i, ∑ k, if q i k && Function.update x j true i && Function.update x j true k
            then (1 : ZMod 4) else 0) -
          2 * (∑ i, ∑ k, if q i k && Function.update x j false i && Function.update x j false k
            then (1 : ZMod 4) else 0) =
          2 * (if q j j then (1 : ZMod 4) else 0) + 2 * bitToZ4 (L_off x) := by
        rw [two_mul_bitToZ4_xorFinset S_off x, ← mul_sub, ← Finset.sum_sub_distrib]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hrow_j :
            2 * ((∑ k, if q j k && Function.update x j true j && Function.update x j true k
                then (1 : ZMod 4) else 0) -
              (∑ k, if q j k && Function.update x j false j && Function.update x j false k
                then (1 : ZMod 4) else 0)) =
            2 * (if q j j then (1 : ZMod 4) else 0) +
              ∑ k ∈ Finset.univ.erase j, 2 * if q j k && x k then (1 : ZMod 4) else 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add,
            Finset.mul_sum]
          congr 1
          · simp
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            simp [Function.update_of_ne hkj]
        have hrow_other :
            2 * ∑ i ∈ Finset.univ.erase j,
              ((∑ k, if q i k && Function.update x j true i && Function.update x j true k
                then (1 : ZMod 4) else 0) -
              (∑ k, if q i k && Function.update x j false i && Function.update x j false k
                then (1 : ZMod 4) else 0)) =
            ∑ i ∈ Finset.univ.erase j, 2 * if q i j && x i then (1 : ZMod 4) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
          · simp [Function.update_of_ne hij]
          · intro k _ hkj; simp [Function.update_of_ne hij, Function.update_of_ne hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [mul_add, hrow_j, hrow_other, add_assoc]
        congr 1
        rw [← Finset.sum_add_distrib, ← Finset.sum_subset
          (Finset.filter_subset (fun i ↦ xor (q i j) (q j i) = true) (Finset.univ.erase j))]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hxor : xor (q i j) (q j i) = true := (Finset.mem_filter.mp hi).2
          cases h1 : q i j <;> cases h2 : q j i <;> simp [h1, h2] at hxor
          all_goals cases x i <;> decide
        · intro i hi hni
          simp only [Finset.mem_filter, hi, true_and] at hni
          cases h1 : q i j <;> cases h2 : q j i <;> simp [h1, h2] at hni
          all_goals cases x i <;> decide
      have hf_diff :
          (c + ∑ i, a i * bitToZ4 (Function.update x j true i) +
            2 * ∑ i, ∑ k, if q i k && Function.update x j true i && Function.update x j true k
              then (1 : ZMod 4) else 0) -
          (c + ∑ i, a i * bitToZ4 (Function.update x j false i) +
            2 * ∑ i, ∑ k, if q i k && Function.update x j false i && Function.update x j false k
              then (1 : ZMod 4) else 0) =
          ((∑ i, a i * bitToZ4 (Function.update x j true i)) -
            (∑ i, a i * bitToZ4 (Function.update x j false i))) +
          (2 * (∑ i, ∑ k, if q i k && Function.update x j true i && Function.update x j true k
              then (1 : ZMod 4) else 0) -
            2 * (∑ i, ∑ k, if q i k && Function.update x j false i && Function.update x j false k
              then (1 : ZMod 4) else 0)) := by ring
      rw [hf_diff, hlin, hquad]
      simp only [cBit]
      ring
    have hf_false : IsPhaseQuad (fun x ↦ f (Function.update x j false)) := by
      have h0 : (fun x : Fin n → Bool ↦
            f (Function.update x j (xor false (xorFinset (∅ : Finset (Fin n)) x)))) =
          fun x ↦ f (Function.update x j false) :=
        funext fun x ↦ by simp [xorFinset_empty]
      rw [← h0]
      exact isPhaseQuad_subst_update ⟨c, a, q, hfeq⟩ j ∅ false
    have hEven (b0 : Bool) (hcb : cBit = 2 * bitToZ4 b0) :
        IsQuadAffineState (unitaryEquiv (place A gateH) ψ) := by
      let d : ZMod 2 := if b0 then 1 else 0
      let φ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v ↦ v j + ∑ i ∈ S_off, v i
          map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]; ring
          map_smul' := fun r v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]; ring }
      have hφej : φ ej = 1 := by
        have hsum0 : ∑ i ∈ S_off, ej i = 0 := Finset.sum_eq_zero fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi)
          simp [ej, hij]
        simp [φ, ej, hsum0]
      let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := V ⊓ LinearMap.ker φ
      have hcardV : Nat.card V = 2 * Nat.card V' := by
        have hsurj : Function.Surjective (φ.domRestrict V) := by
          intro r; refine ⟨r • ⟨ej, hej⟩, ?_⟩; simp [hφej]
        have hcard_ker : Nat.card (LinearMap.ker (φ.domRestrict V)).toAddSubgroup =
            Nat.card V' := by
          exact Nat.card_congr
            { toFun := fun v ↦ ⟨v.1.1, v.1.2, v.2⟩
              invFun := fun v ↦ ⟨⟨v.1, v.2.1⟩, v.2.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        have hq := LinearMap.quotKerEquivOfSurjective (φ.domRestrict V) hsurj
        have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
          (LinearMap.ker (φ.domRestrict V)).toAddSubgroup
        have hquot : Nat.card (V ⧸ (LinearMap.ker (φ.domRestrict V)).toAddSubgroup) = 2 := by
          change Nat.card (V ⧸ LinearMap.ker (φ.domRestrict V)) = 2
          rw [Nat.card_congr hq.toEquiv, Nat.card_zmod]
        rw [hquot, hcard_ker] at hlag
        exact hlag
      let x₀' : Fin n → ZMod 2 := if φ x₀ = d then x₀ else x₀ + ej
      have hx₀'_diff : x₀' - x₀ ∈ V := by
        dsimp only [x₀']
        split_ifs
        · simp
        · simpa using hej
      have hx₀'_φ : φ x₀' = d := by
        dsimp only [x₀']
        split_ifs with h
        · exact h
        · rw [map_add, hφej]
          rcases zmod2_cases (φ x₀) with hφ0 | hφ0 <;> cases b0 <;>
            simp [d, hφ0, zmod2_add_self] at h ⊢
      refine ⟨x₀', V', ω, fun x ↦ f (Function.update x j false), hω, hf_false, fun x ↦ ?_⟩
      rw [unitaryEquiv_place_gateH, show A 0 = j from rfl, hval, hval]
      simp only [hmem_f x, hmem_t x]
      have hφ_bool : (φ (boolToZ2 x) = d) ↔ (xor (x j) b0 = L_off x) := by
        change (boolToZ2 x j + ∑ i ∈ S_off, boolToZ2 x i = d) ↔ _
        have hS : (∑ i ∈ S_off, boolToZ2 x i) = if L_off x then 1 else 0 :=
          sum_bool_eq_ite_xorFinset S_off x
        rw [hS]
        cases hx : x j <;> cases b0 <;> cases L_off x <;>
          simp [boolToZ2, d, hx, zmod2_add_self]
      have hmemV' : (boolToZ2 x - x₀' ∈ V') ↔ (boolToZ2 x - x₀ ∈ V ∧ xor (x j) b0 = L_off x) := by
        simp only [V', Submodule.mem_inf, LinearMap.mem_ker, map_sub, hx₀'_φ, sub_eq_zero,
          hφ_bool]
        refine and_congr_left fun _ ↦ ?_
        have hsub : boolToZ2 x - x₀' = (boolToZ2 x - x₀) - (x₀' - x₀) := by abel
        rw [hsub]
        exact ⟨fun h ↦ by simpa using V.add_mem h hx₀'_diff, fun h ↦ V.sub_mem h hx₀'_diff⟩
      rw [if_congr hmemV' rfl rfl]
      by_cases hA : boolToZ2 x - x₀ ∈ V
      · simp only [hA, ↓reduceIte, true_and]
        have hi : iPow (f (Function.update x j true)) =
            iPow (f (Function.update x j false)) *
              iPow (2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)) := by
          rw [← iPow_add, ← hcb, ← hdiff x, add_sub_cancel]
        rw [hi]
        have hfac : (1 : ℂ) + (if x j then -1 else 1) *
            iPow (2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)) =
            if xor (x j) b0 = L_off x then 2 else 0 := by
          cases x j <;> cases b0 <;> cases L_off x <;>
            simp [bitToZ4, iPow_add, iPow_zero, iPow_two] <;> ring
        have hcomb :
            ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f (Function.update x j false)) +
              (if x j then -1 else 1) *
                (ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) *
                  (iPow (f (Function.update x j false)) *
                    iPow (2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)))) =
            ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f (Function.update x j false)) *
              (1 + (if x j then -1 else 1) *
                iPow (2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x))) := by ring
        rw [hcomb, hfac]
        split_ifs with heq
        · have hscale : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt (Nat.card V))⁻¹ : ℝ) * 2 =
              (Real.sqrt (Nat.card V'))⁻¹ := by
            rw [hcardV, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
            have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
            have hV'pos : 0 < (Nat.card V' : ℝ) := Nat.cast_pos.mpr Nat.card_pos
            have hV' : Real.sqrt (Nat.card V') ≠ 0 := (Real.sqrt_pos.mpr hV'pos).ne'
            field_simp [h2, hV']
            nlinarith
          have hscaleC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * 2 =
              (((Real.sqrt (Nat.card V'))⁻¹ : ℝ) : ℂ) := by exact_mod_cast hscale
          linear_combination ω * iPow (f (Function.update x j false)) * hscaleC
        · simp
      · simp [hA]
    have hOdd (b0 : Bool) (hcb : cBit = 1 + 2 * bitToZ4 b0) :
        IsQuadAffineState (unitaryEquiv (place A gateH) ψ) := by
      let t : (Fin n → Bool) → Bool := fun x ↦ xor b0 (xorFinset (insert j S_off) x)
      have ht_eq (x : Fin n → Bool) : t x = xor b0 (xor (x j) (L_off x)) := by
        simp [t, L_off, xorFinset_insert hj_not]
      have hphase_t : IsPhaseQuad (fun x ↦ f (Function.update x j false) + 3 * bitToZ4 (t x)) :=
        isPhaseQuad_add hf_false (isPhaseQuad_smul 3 (isPhaseQuad_affine_bool (insert j S_off) b0))
      have hω' : ‖ω * Complex.exp (Complex.I * (Real.pi / 4))‖ = 1 := by
        rw [norm_mul, hω, one_mul, show Complex.I * ((Real.pi : ℂ) / 4) =
          ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      refine ⟨x₀, V, ω * Complex.exp (Complex.I * (Real.pi / 4)),
        fun x ↦ f (Function.update x j false) + 3 * bitToZ4 (t x), hω', hphase_t, fun x ↦ ?_⟩
      rw [unitaryEquiv_place_gateH, show A 0 = j from rfl, hval, hval]
      simp only [hmem_f x, hmem_t x]
      by_cases hA : boolToZ2 x - x₀ ∈ V
      · simp only [hA, ↓reduceIte]
        have hi : iPow (f (Function.update x j true)) =
            iPow (f (Function.update x j false)) *
              iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)) := by
          rw [← iPow_add, ← hcb, ← hdiff x, add_sub_cancel]
        rw [hi]
        have hcomb :
            ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f (Function.update x j false)) +
              (if x j then -1 else 1) *
                (ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) *
                  (iPow (f (Function.update x j false)) *
                    iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)))) =
            ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f (Function.update x j false)) *
              (1 + (if x j then -1 else 1) *
                iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x))) := by ring
        rw [hcomb]
        have hfac : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (1 + (if x j then -1 else 1) * iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x))) =
            Complex.exp (Complex.I * (Real.pi / 4)) * iPow (3 * bitToZ4 (t x)) := by
          rw [exp_I_pi_div_four_eq, ht_eq x, mul_assoc]
          congr 1
          cases b0 <;> cases x j <;> cases L_off x <;>
            simp only [bitToZ4, Bool.false_eq_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
              Bool.not_true, ↓reduceIte, mul_zero, mul_one, add_zero, iPow_add, iPow_zero,
              iPow_one, iPow_two, iPow_three] <;>
            (apply Complex.ext <;> simp)
        calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) *
                iPow (f (Function.update x j false)) *
                (1 + (if x j then -1 else 1) *
                  iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x))))
            = ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) *
                iPow (f (Function.update x j false)) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (1 + (if x j then -1 else 1) *
                    iPow (1 + 2 * bitToZ4 b0 + 2 * bitToZ4 (L_off x)))) := by ring
          _ = ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) *
                iPow (f (Function.update x j false)) *
                (Complex.exp (Complex.I * (Real.pi / 4)) * iPow (3 * bitToZ4 (t x))) := by
              rw [hfac]
          _ = _ := by rw [iPow_add]; ring
      · simp [hA]
    rcases zmod4_cases cBit with hcb | hcb | hcb | hcb
    · exact hEven false (by simpa [bitToZ4] using hcb)
    · exact hOdd false (by simpa [bitToZ4] using hcb)
    · exact hEven true (by simpa [bitToZ4] using hcb)
    · exact hOdd true (by rw [hcb]; decide)
  · -- Case 2: `e_j ∉ V`
    let V' : Submodule (ZMod 2) (Fin n → ZMod 2) := V ⊔ Submodule.span (ZMod 2) {ej}
    have hdisj : Disjoint V (Submodule.span (ZMod 2) {ej}) := by
      rw [Submodule.disjoint_def]
      intro v hv hspan
      rw [Submodule.mem_span_singleton] at hspan
      rcases hspan with ⟨r, rfl⟩
      rcases zmod2_cases r with rfl | rfl
      · simp
      · simp only [one_smul] at hv
        exact absurd hv hej
    have hcardV' : Nat.card V' = 2 * Nat.card V := by
      let e : V × ZMod 2 ≃ V' :=
        { toFun := fun p ↦ ⟨p.1.1 + p.2 • ej, Submodule.add_mem_sup p.1.2
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ej)))⟩
          invFun := fun w ↦
            let h := Submodule.mem_sup.mp w.2
            let hr := Submodule.mem_span_singleton.mp h.choose_spec.2.choose_spec.1
            (⟨h.choose, h.choose_spec.1⟩, hr.choose)
          left_inv := fun ⟨⟨v, hv⟩, r⟩ ↦ by
            have h := Submodule.mem_sup.mp (Submodule.add_mem_sup hv
              (Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton ej))))
            let v₁ := h.choose
            let u₁ := h.choose_spec.2.choose
            have hv₁ : v₁ ∈ V := h.choose_spec.1
            have hu₁ : u₁ ∈ Submodule.span (ZMod 2) {ej} := h.choose_spec.2.choose_spec.1
            have heq : v₁ + u₁ = v + r • ej := h.choose_spec.2.choose_spec.2
            have hr := Submodule.mem_span_singleton.mp hu₁
            have hr_eq : hr.choose • ej = u₁ := hr.choose_spec
            have hsub : v₁ - v = (r - hr.choose) • ej := by
              rw [sub_smul, hr_eq]
              have : v₁ + u₁ - v - u₁ = v + r • ej - v - u₁ := by rw [heq]
              abel_nf at this ⊢
              exact this
            have hmem0 : v₁ - v ∈ V ⊓ Submodule.span (ZMod 2) {ej} :=
              ⟨V.sub_mem hv₁ hv, hsub ▸ Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_singleton ej))⟩
            rw [hdisj.eq_bot, Submodule.mem_bot] at hmem0
            have hv_eq : v₁ = v := sub_eq_zero.mp hmem0
            have hr0 : (r - hr.choose) • ej = 0 := hsub ▸ hmem0
            have hr_eq' : hr.choose = r := by
              have hne : ej ≠ 0 := by
                intro h0; have := congrFun h0 j; simp [ej] at this
              exact (sub_eq_zero.mp ((smul_eq_zero.mp hr0).resolve_right hne)).symm
            exact Prod.ext (Subtype.ext hv_eq) hr_eq'
          right_inv := fun w ↦ by
            apply Subtype.ext
            have h := Submodule.mem_sup.mp w.2
            have hr := Submodule.mem_span_singleton.mp h.choose_spec.2.choose_spec.1
            dsimp only
            rw [hr.choose_spec, h.choose_spec.2.choose_spec.2] }
      rw [← Nat.card_congr e, Nat.card_prod, Nat.card_zmod, mul_comm]
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl V'
    have hV_compl : IsCompl (V ⊔ W) (Submodule.span (ZMod 2) {ej}) := by
      constructor
      · rw [Submodule.disjoint_def]
        intro v hv hspan
        rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, w, hw, rfl⟩
        have hw' : w ∈ V' := by
          have : v₁ + w ∈ V' := Submodule.mem_sup_right hspan
          have hv₁' : v₁ ∈ V' := Submodule.mem_sup_left hv₁
          simpa using V'.sub_mem this hv₁'
        have hw0 : w = 0 := by
          have : w ∈ V' ⊓ W := ⟨hw', hw⟩
          rwa [hW.inf_eq_bot, Submodule.mem_bot] at this
        rw [hw0, add_zero] at hspan ⊢
        have : v₁ ∈ V ⊓ Submodule.span (ZMod 2) {ej} := ⟨hv₁, hspan⟩
        rwa [hdisj.eq_bot, Submodule.mem_bot] at this
      · rw [codisjoint_iff, sup_right_comm]
        exact hW.sup_eq_top
    let proj_ej := Submodule.projectionOnto (Submodule.span (ZMod 2) {ej}) (V ⊔ W)
      hV_compl.symm
    let coord : (Submodule.span (ZMod 2) {ej}) →ₗ[ZMod 2] ZMod 2 :=
      (LinearMap.proj (R := ZMod 2) j).domRestrict (Submodule.span (ZMod 2) {ej})
    let ψ_lin : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := coord.comp proj_ej
    have hψ_V : ∀ v ∈ V, ψ_lin v = 0 := by
      intro v hv
      simp only [ψ_lin, LinearMap.comp_apply]
      have hp : proj_ej v = 0 :=
        Submodule.projectionOnto_apply_right hV_compl.symm ⟨v, Submodule.mem_sup_left hv⟩
      rw [hp, map_zero]
    have hψ_ej : ψ_lin ej = 1 := by
      simp only [ψ_lin, LinearMap.comp_apply]
      have hmem : ej ∈ Submodule.span (ZMod 2) {ej} :=
        Submodule.subset_span (Set.mem_singleton ej)
      have hp : proj_ej ej = ⟨ej, hmem⟩ :=
        Submodule.projectionOnto_apply_left hV_compl.symm ⟨ej, hmem⟩
      rw [hp]
      simp [coord, ej]
    let ψ_off : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ_lin - LinearMap.proj j
    obtain ⟨S_ℓ, d_ℓ, hℓ⟩ := exists_finset_xor_of_affine ψ_off (ψ_lin x₀)
    let ℓ : (Fin n → Bool) → Bool := fun x ↦ xor d_ℓ (xorFinset S_ℓ x)
    have hℓ_spec (x : Fin n → Bool) :
        (if ℓ x then (1 : ZMod 2) else 0) = ψ_off (boolToZ2 x) + ψ_lin x₀ := by
      have h : ℓ x = (ψ_off (boolToZ2 x) + ψ_lin x₀ == 1) := (hℓ x).symm
      rw [h, zmod2_bool_eq]
    have hf' : IsPhaseQuad (fun x ↦
        f (Function.update x j (ℓ x)) + 2 * bitToZ4 (x j && ℓ x)) :=
      isPhaseQuad_add (isPhaseQuad_subst_update hf j S_ℓ d_ℓ) (isPhaseQuad_two_mul_and j S_ℓ d_ℓ)
    refine ⟨x₀, V', ω, fun x ↦ f (Function.update x j (ℓ x)) + 2 * bitToZ4 (x j && ℓ x),
      hω, hf', fun x ↦ ?_⟩
    rw [unitaryEquiv_place_gateH, show A 0 = j from rfl, hval, hval]
    have hscale : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt (Nat.card V))⁻¹ : ℝ) =
        (Real.sqrt (Nat.card V'))⁻¹ := by
      rw [hcardV', Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_inv]
    have hscaleC : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (Nat.card V'))⁻¹ : ℝ) : ℂ) := by exact_mod_cast hscale
    by_cases hmem' : boolToZ2 x - x₀ ∈ V'
    · rw [ite_eq_left hmem']
      rcases Submodule.mem_sup.mp hmem' with ⟨v, hv, u, hu, hvu⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨r, rfl⟩
      have hψ_x : ψ_lin (boolToZ2 x) - ψ_lin x₀ = r := by
        rw [← map_sub, ← hvu, map_add, hψ_V v hv, zero_add, map_smul, hψ_ej, smul_eq_mul, mul_one]
      have hψ_b (b : Bool) :
          boolToZ2 (Function.update x j b) - x₀ ∈ V ↔ b = ℓ x := by
        have hupd : boolToZ2 (Function.update x j b) =
            boolToZ2 x + ((if b then (1 : ZMod 2) else 0) + boolToZ2 x j) • ej := by
          funext i
          by_cases hi : i = j
          · subst hi
            cases b <;> cases hx : x j <;> simp [boolToZ2, ej, hx, zmod2_add_self]
          · simp [boolToZ2, ej, hi]
        constructor
        · intro hbV
          have h0 : ψ_lin (boolToZ2 (Function.update x j b) - x₀) = 0 := hψ_V _ hbV
          rw [map_sub, hupd, map_add, map_smul, hψ_ej, smul_eq_mul, mul_one] at h0
          have h1 : (if b then (1 : ZMod 2) else 0) = ψ_off (boolToZ2 x) + ψ_lin x₀ := by
            have hdef : ψ_off (boolToZ2 x) = ψ_lin (boolToZ2 x) - boolToZ2 x j := rfl
            rw [hdef]
            exact zmod2_solve _ _ _ _ h0
          rw [← hℓ_spec x] at h1
          cases b <;> cases hℓ : ℓ x <;> simp [hℓ] at h1 ⊢
        · rintro rfl
          rw [hupd, add_sub_right_comm, ← hvu, add_assoc]
          have hr_eq : r + ((if ℓ x then (1 : ZMod 2) else 0) + boolToZ2 x j) = 0 := by
            rw [hℓ_spec x, ← hψ_x]
            have hdef : ψ_off (boolToZ2 x) = ψ_lin (boolToZ2 x) - boolToZ2 x j := rfl
            rw [hdef]
            exact zmod2_cancel3 _ _ _
          rw [← add_smul, hr_eq, zero_smul, add_zero]
          exact hv
      cases hℓx : ℓ x
      · have hf_in : boolToZ2 (Function.update x j false) - x₀ ∈ V := (hψ_b false).mpr hℓx.symm
        have ht_out : boolToZ2 (Function.update x j true) - x₀ ∉ V := by
          rw [hψ_b true, hℓx]; decide
        rw [ite_eq_left hf_in, ite_eq_right ht_out, mul_zero, add_zero]
        dsimp only
        rw [hℓx, iPow_add]
        simp only [Bool.and_false, bitToZ4, Bool.false_eq_true, ↓reduceIte, mul_zero, iPow_zero,
          mul_one]
        linear_combination ω * iPow (f (Function.update x j false)) * hscaleC
      · have hf_out : boolToZ2 (Function.update x j false) - x₀ ∉ V := by
          rw [hψ_b false, hℓx]; decide
        have ht_in : boolToZ2 (Function.update x j true) - x₀ ∈ V := (hψ_b true).mpr hℓx.symm
        rw [ite_eq_right hf_out, ite_eq_left ht_in, zero_add]
        dsimp only
        rw [hℓx, iPow_add]
        have hsign : iPow (2 * bitToZ4 (x j && true)) = if x j then -1 else 1 := by
          cases x j <;> simp [bitToZ4, iPow_zero, iPow_two]
        rw [hsign]
        linear_combination (if x j then (-1 : ℂ) else 1) * ω *
          iPow (f (Function.update x j true)) * hscaleC
    · rw [ite_eq_right hmem']
      have hf_out : boolToZ2 (Function.update x j false) - x₀ ∉ V := by
        intro hfV
        apply hmem'
        rw [hZ2_upd_false] at hfV
        cases hx : x j
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hfV
          exact Submodule.mem_sup_left hfV
        · simp only [hx, ↓reduceIte] at hfV
          have heq : boolToZ2 x - x₀ = (boolToZ2 x + ej - x₀) + ej :=
            funext fun i ↦ zmod2_sub_eq_add_add (boolToZ2 x i) (x₀ i) (ej i)
          rw [heq]
          exact Submodule.add_mem_sup hfV (Submodule.subset_span (Set.mem_singleton ej))
      have ht_out : boolToZ2 (Function.update x j true) - x₀ ∉ V := by
        intro htV
        apply hmem'
        rw [hZ2_upd_true] at htV
        cases hx : x j
        · simp only [hx, Bool.false_eq_true, ↓reduceIte] at htV
          have heq : boolToZ2 x - x₀ = (boolToZ2 x + ej - x₀) + ej :=
            funext fun i ↦ zmod2_sub_eq_add_add (boolToZ2 x i) (x₀ i) (ej i)
          rw [heq]
          exact Submodule.add_mem_sup htV (Submodule.subset_span (Set.mem_singleton ej))
        · simp only [hx, ↓reduceIte] at htV
          exact Submodule.mem_sup_left htV
      rw [ite_eq_right hf_out, ite_eq_right ht_out, mul_zero, add_zero, mul_zero]

/-- **Dehaene–De Moor equal-amplitude property of stabilizer states:** every `n`-qubit stabilizer
state (up to phase) has support cardinality `2^k` for some `k ≤ n`, and every nonzero amplitude
has squared magnitude `2^{-k}`. -/
theorem IsStabilizerStateUpToPhase.const_norm_on_support {n : ℕ} {ψ : Qubits n}
    (hψ : IsStabilizerStateUpToPhase ψ) :
    ∃ k : ℕ, k ≤ n ∧
      (Finset.univ.filter fun x : Fin n → Bool ↦ ψ.ofLp x ≠ 0).card = 2 ^ k ∧
      ∀ x : Fin n → Bool, ψ.ofLp x ≠ 0 → ‖ψ.ofLp x‖ ^ 2 = ((2 : ℝ) ^ k)⁻¹ := by
  classical
  rcases (isStabilizerStateUpToPhase_iff ψ).mp hψ with ⟨η, hη, hst_η⟩
  rcases (isStabilizerState_iff (η • ψ)).mp hst_η with ⟨C, hC, hst⟩
  have hqa_st : IsQuadAffineState (η • ψ) := by
    rw [hst]
    exact cliffordGroup_induction (fun A _ h ↦ isQuadAffineState_gateS A h)
      (fun A _ h ↦ isQuadAffineState_gateH A h)
      (fun A _ h ↦ isQuadAffineState_gateCX A h)
      hC (ketZero n) (isQuadAffineState_ketZero n)
  rcases hqa_st with ⟨x₀, V, ω, f, hω, -, hval⟩
  have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; norm_num)
  have hcardV : Nat.card V = 2 ^ Module.finrank (ZMod 2) V := by
    let b := Module.finBasis (ZMod 2) V
    rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hk_le : Module.finrank (ZMod 2) V ≤ n := by
    calc Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) :=
          Submodule.finrank_le V
      _ = n := by simp
  refine ⟨Module.finrank (ZMod 2) V, hk_le, ?_, ?_⟩
  · have hsupp : (Finset.univ.filter fun x : Fin n → Bool ↦ ψ.ofLp x ≠ 0) =
        Finset.univ.filter fun x : Fin n → Bool ↦ boolToZ2 x - x₀ ∈ V := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx := hval x
      rw [PiLp.smul_apply, smul_eq_mul] at hx
      by_cases hmem : boolToZ2 x - x₀ ∈ V
      · rw [ite_eq_left hmem] at hx
        simp only [hmem, iff_true]
        intro h0
        rw [h0, mul_zero] at hx
        have hnz : ω * (((Real.sqrt (Nat.card V))⁻¹ : ℝ) : ℂ) * iPow (f x) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hω]; norm_num)) ?_)
            (norm_ne_zero_iff.mp (by rw [norm_iPow]; norm_num))
          exact_mod_cast (inv_ne_zero (Real.sqrt_pos.mpr
            (Nat.cast_pos.mpr Nat.card_pos)).ne')
        exact hnz hx.symm
      · rw [ite_eq_right hmem] at hx
        simp only [hmem, iff_false, not_not]
        exact (mul_eq_zero.mp hx).resolve_left hη0
    rw [hsupp, ← hcardV]
    let e : {x : Fin n → Bool // boolToZ2 x - x₀ ∈ V} ≃ V :=
      { toFun := fun x ↦ ⟨boolToZ2 x.1 - x₀, x.2⟩
        invFun := fun v ↦
          ⟨fun i ↦ (v.1 + x₀) i == 1, by
            have hbz : boolToZ2 (fun i ↦ (v.1 + x₀) i == 1) = v.1 + x₀ :=
              funext fun i ↦ zmod2_bool_eq ((v.1 + x₀) i)
            rw [hbz, add_sub_cancel_right]
            exact v.2⟩
        left_inv := fun x ↦ by
          apply Subtype.ext; funext i
          simp only [sub_add_cancel, boolToZ2]
          cases x.1 i <;> decide
        right_inv := fun v ↦ by
          apply Subtype.ext; funext i
          have hbz : boolToZ2 (fun i ↦ (v.1 + x₀) i == 1) i = (v.1 + x₀) i :=
            zmod2_bool_eq ((v.1 + x₀) i)
          change boolToZ2 (fun i ↦ (v.1 + x₀) i == 1) i - x₀ i = v.1 i
          rw [hbz, Pi.add_apply, add_sub_cancel_right] }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  · intro x hx
    have hv := hval x
    rw [PiLp.smul_apply, smul_eq_mul] at hv
    have hmem : boolToZ2 x - x₀ ∈ V := by
      by_contra hnot
      rw [ite_eq_right hnot] at hv
      exact hx ((mul_eq_zero.mp hv).resolve_left hη0)
    rw [ite_eq_left hmem] at hv
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hv
    simp only [norm_mul, hη, one_mul, hω, norm_iPow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))] at hnorm
    rw [hnorm, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), hcardV]
    push_cast
    rfl

end Papers.arxiv_2503_04101
