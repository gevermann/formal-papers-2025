/-
Copyright (c) 2026 FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyakka Nakada, Shu Tanaka, "Systematic and
   Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order
   and Dense Interactions", arXiv:2506.08448, https://arxiv.org/abs/2506.08448, DOI:
   https://doi.org/10.7566/JPSJ.94.094801. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QUBO Quadratization of High-Order Interactions

Core definitions and foundational identities for `arXiv:2506.08448` (*Systematic and Efficient
Construction of Quadratic Unconstrained Binary Optimization Forms for High-order and Dense
Interactions*, Hyakka Nakada & Shu Tanaka, JPSJ 94, 094801, 2025).

## Main definitions

- `Papers.arxiv_2506_08448.quboEval`: evaluation of a QUBO matrix `Q` and constant offset `c`
  on binary assignments `x : ι → Bool` (Section 1, Fig. 1).
- `Papers.arxiv_2506_08448.rosenbergPenalty`: Rosenberg's quadratic penalty
  `x * y - 2 * x * z - 2 * y * z + 3 * z` (Section 1).
- `Papers.arxiv_2506_08448.targetObjective`: composite objective `∑ k, c_k f(q_k(x))` (Eq. (1)).
- `Papers.arxiv_2506_08448.relu`: rectified linear unit `R(q) = max 0 q` (Eq. (2)).

## Main results

- `Papers.arxiv_2506_08448.mem_lowDegree_two_iff_exists_qubo`: equivalence between degree-`≤ 2`
  pseudo-Boolean functions (`Cslib.BitString.lowDegree ℝ ι 2`) and QUBO matrix forms `xᵀ Q x + c`.
- `Papers.arxiv_2506_08448.lowDegree_two_eq_signSpan_two`: equivalence between QUBO and Ising
  quadratic forms via the linear map `s_i = 1 - 2 x_i` (Section 1).
- `Papers.arxiv_2506_08448.rosenberg_quadratization_max`: exactness of Rosenberg's quadratic
  product replacement for sufficiently large penalty `λ` (Section 1).
- `Papers.arxiv_2506_08448.bitVal_pow_eq`,
  `Papers.arxiv_2506_08448.eval_multilinearExtension_eq`,
  `Papers.arxiv_2506_08448.exp_sum_bitVal_eq_sum_monomial`, and
  `Papers.arxiv_2506_08448.exp_sum_three_bits`: binary idempotence, multilinear polynomial
  reduction, exact exponential multilinear expansion on `{0, 1}^N`, and the `N = 3` identity
  (Section 1).
- `Papers.arxiv_2506_08448.isGreatest_unitInterval_mul_relu` and
  `Papers.arxiv_2506_08448.isGreatest_bool_mul_relu`: Legendre continuous (Eq. (3)) and binary
  (Eq. (15)) variational representations of ReLU, plus uniqueness of the binary maximizer for
  `q ≠ 0`.
-/

public section

namespace Papers.arxiv_2506_08448

open Cslib.BitString

/-! ### QUBO and Ising forms on `{0, 1}^ι` -/

/-- Evaluation of a QUBO matrix `Q : Matrix ι ι ℝ` with constant offset `c` on a binary vector
`x : ι → Bool`, corresponding to `xᵀ Q x + c` (Section 1, Fig. 1). -/
def quboEval {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → Bool) : ℝ :=
  ∑ i : ι, ∑ j : ι, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j) + c

/-- Matrix-vector form of `quboEval`: `bitPoint x ⬝ᵥ (Q *ᵥ bitPoint x) + c`. -/
theorem quboEval_eq_dotProduct {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (c : ℝ)
    (x : ι → Bool) :
    quboEval Q c x =
      dotProduct (bitPoint (R := ℝ) x) (Q.mulVec (bitPoint (R := ℝ) x)) + c := by
  unfold quboEval
  congr 1
  simp only [dotProduct, Matrix.mulVec, bitPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Binary idempotence on `{0, 1}`: `bitVal ℝ b ^ k = bitVal ℝ b` for all `k ≥ 1`
(Section 1, `main.tex:82`). -/
theorem bitVal_pow_eq (b : Bool) {k : ℕ} (hk : 0 < k) : bitVal ℝ b ^ k = bitVal ℝ b :=
  Cslib.BitString.bitVal_pow (R := ℝ) b hk.ne'

/-- Product of identical binary indicator coordinates reduces linearly: `x_i * x_i = x_i`. -/
@[simp]
theorem bitVal_mul_self (b : Bool) : bitVal ℝ b * bitVal ℝ b = bitVal ℝ b := by
  cases b <;> simp [bitVal]

/-- Every pseudo-Boolean function on `{0, 1}^ι` agrees with its multilinear polynomial
extension (Section 1, `main.tex:82`). -/
theorem eval_multilinearExtension_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    MvPolynomial.eval (fun i ↦ bitVal ℝ (x i)) (multilinearExtension g) = g x :=
  Cslib.BitString.eval_multilinearExtension g x

/-- Helper: sum of functions in `lowDegree ℝ ι D` evaluated pointwise lies in `lowDegree ℝ ι D`. -/
theorem finset_sum_mem_lowDegree {α ι : Type*} {D : ℕ} (s : Finset α)
    (f : α → (ι → Bool) → ℝ) (hf : ∀ i ∈ s, f i ∈ lowDegree ℝ ι D) :
    (fun x : ι → Bool ↦ ∑ i ∈ s, f i x) ∈ lowDegree ℝ ι D := by
  have heq : (fun x : ι → Bool ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    ext x
    simp
  rw [heq]
  exact (lowDegree ℝ ι D).sum_mem hf

/-- Every QUBO evaluation `quboEval Q c` belongs to the degree-`≤ 2` pseudo-Boolean subspace
`Cslib.BitString.lowDegree ℝ ι 2`. -/
theorem quboEval_mem_lowDegree_two {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (c : ℝ) :
    quboEval Q c ∈ lowDegree ℝ ι 2 := by
  have hterm : ∀ i j : ι,
      (fun x : ι → Bool ↦ Q i j * bitVal ℝ (x i) * bitVal ℝ (x j)) ∈ lowDegree ℝ ι 2 := by
    intro i j
    have hmul : (fun x : ι → Bool ↦ bitVal ℝ (x i)) * (fun x : ι → Bool ↦ bitVal ℝ (x j)) ∈
        lowDegree ℝ ι 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl]
      exact mul_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) i) (bitVal_mem_lowDegree (R := ℝ) j)
    have hsmul : Q i j • ((fun x : ι → Bool ↦ bitVal ℝ (x i)) *
        (fun x : ι → Bool ↦ bitVal ℝ (x j))) ∈ lowDegree ℝ ι 2 :=
      (lowDegree ℝ ι 2).smul_mem (Q i j) hmul
    have heq : (fun x : ι → Bool ↦ Q i j * bitVal ℝ (x i) * bitVal ℝ (x j)) =
        Q i j • ((fun x : ι → Bool ↦ bitVal ℝ (x i)) *
          (fun x : ι → Bool ↦ bitVal ℝ (x j))) := by
      ext x
      simp [mul_assoc]
    rw [heq]
    exact hsmul
  have hsum : (fun x : ι → Bool ↦
      ∑ i : ι, ∑ j : ι, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j)) ∈ lowDegree ℝ ι 2 := by
    refine finset_sum_mem_lowDegree Finset.univ _ fun i _ ↦ ?_
    exact finset_sum_mem_lowDegree Finset.univ _ fun j _ ↦ hterm i j
  have hconst : (fun _ : ι → Bool ↦ c) ∈ lowDegree ℝ ι 2 := const_mem_lowDegree (R := ℝ) 2 c
  have heq : quboEval Q c =
      (fun x : ι → Bool ↦ ∑ i : ι, ∑ j : ι, Q i j * bitVal ℝ (x i) * bitVal ℝ (x j)) +
        (fun _ : ι → Bool ↦ c) := rfl
  rw [heq]
  exact (lowDegree ℝ ι 2).add_mem hsum hconst

private theorem monomial_mem_qubo {ι : Type*} [Fintype ι]
    (S : Finset ι) (hS : S.card ≤ 2) :
    ∃ Q : Matrix ι ι ℝ, ∃ c : ℝ, monomial ℝ S = quboEval Q c := by
  classical
  rcases Nat.le_succ_iff.mp hS with hS1 | hS2
  · rcases Nat.le_succ_iff.mp hS1 with hS0 | hS1'
    · have hEmpty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS0)
      refine ⟨0, 1, ?_⟩
      ext x
      simp [hEmpty, monomial_empty, quboEval]
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS1'
      refine ⟨Matrix.of fun a b ↦ if a = i ∧ b = i then 1 else 0, 0, ?_⟩
      ext x
      simp only [monomial_singleton, quboEval, Matrix.of_apply, add_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro a _ hai
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [hai]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · obtain ⟨i, j, _, rfl⟩ := Finset.card_eq_two.mp hS2
    refine ⟨Matrix.of fun a b ↦ if a = i ∧ b = j then 1 else 0, 0, ?_⟩
    ext x
    have hmon : monomial ℝ ({i, j} : Finset ι) x = bitVal ℝ (x i) * bitVal ℝ (x j) := by
      have hpair : ({i, j} : Finset ι) = {i} ∪ {j} := by ext a; simp
      rw [hpair, ← monomial_mul]
      simp [monomial_singleton]
    rw [hmon]
    simp only [quboEval, Matrix.of_apply, add_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-- A pseudo-Boolean function `f : (ι → Bool) → ℝ` has degree `≤ 2` (`lowDegree ℝ ι 2`)
if and only if it admits a QUBO matrix representation `xᵀ Q x + c` (Section 1, Fig. 1). -/
theorem mem_lowDegree_two_iff_exists_qubo {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → ℝ) :
    f ∈ lowDegree ℝ ι 2 ↔ ∃ Q : Matrix ι ι ℝ, ∃ c : ℝ, f = quboEval Q c := by
  constructor
  · intro hf
    have hsub : lowDegree ℝ ι 2 ≤
        Submodule.span ℝ { g : (ι → Bool) → ℝ | ∃ Q c, g = quboEval Q c } := by
      rw [lowDegree, Submodule.span_le]
      rintro g ⟨S, hS, rfl⟩
      exact Submodule.subset_span (monomial_mem_qubo S hS)
    have hf' := hsub hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf'
    · intro g hg; exact hg
    · exact ⟨0, 0, by ext x; simp [quboEval]⟩
    · rintro g₁ g₂ _ _ ⟨Q₁, c₁, rfl⟩ ⟨Q₂, c₂, rfl⟩
      refine ⟨Q₁ + Q₂, c₁ + c₂, ?_⟩
      ext x
      simp only [Pi.add_apply, quboEval, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    · rintro r g _ ⟨Q, c, rfl⟩
      refine ⟨r • Q, r * c, ?_⟩
      ext x
      simp only [Pi.smul_apply, smul_eq_mul, quboEval, Matrix.smul_apply, mul_add,
        Finset.mul_sum, mul_assoc]
  · rintro ⟨Q, c, rfl⟩
    exact quboEval_mem_lowDegree_two Q c

/-- Equivalence between QUBO (`lowDegree ℝ ι 2`) and quadratic Ising Hamiltonians
(`signSpan ℝ ι 2`) via the linear transformation `s_i = 1 - 2 x_i` (Section 1, `main.tex:44`). -/
theorem lowDegree_two_eq_signSpan_two {ι : Type*} :
    lowDegree ℝ ι 2 = signSpan ℝ ι 2 :=
  Cslib.BitString.lowDegree_eq_signSpan (F := ℝ) (ι := ι) 2

/-- Affine membership helper: `c + ∑ i, w_i * x_i` lies in `lowDegree ℝ ι 1`. -/
theorem affine_mem_lowDegree_one {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ) :
    (fun x : ι → Bool ↦ ∑ i : ι, w i * bitVal ℝ (x i) + c) ∈ lowDegree ℝ ι 1 := by
  have hsum : (fun x : ι → Bool ↦ ∑ i : ι, w i * bitVal ℝ (x i)) ∈ lowDegree ℝ ι 1 := by
    refine finset_sum_mem_lowDegree Finset.univ _ fun i _ ↦ ?_
    exact (lowDegree ℝ ι 1).smul_mem (w i) (bitVal_mem_lowDegree (R := ℝ) i)
  have heq : (fun x : ι → Bool ↦ ∑ i : ι, w i * bitVal ℝ (x i) + c) =
      (fun x : ι → Bool ↦ ∑ i : ι, w i * bitVal ℝ (x i)) + (fun _ ↦ c) := rfl
  rw [heq]
  exact (lowDegree ℝ ι 1).add_mem hsum (const_mem_lowDegree (R := ℝ) 1 c)

/-- The square of any degree-`≤ 1` (affine) pseudo-Boolean function is a QUBO (`lowDegree 2`). -/
theorem sq_mem_lowDegree_two {ι : Type*} {g : (ι → Bool) → ℝ}
    (hg : g ∈ lowDegree ℝ ι 1) :
    (fun x : ι → Bool ↦ (g x) ^ 2) ∈ lowDegree ℝ ι 2 := by
  have hmul : g * g ∈ lowDegree ℝ ι 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl]
    exact mul_mem_lowDegree hg hg
  have heq : (fun x : ι → Bool ↦ (g x) ^ 2) = g * g := by
    ext x
    simp [sq]
  rw [heq]
  exact hmul

/-- Product of two degree-`≤ 1` (affine) pseudo-Boolean functions is a QUBO (`lowDegree 2`). -/
theorem mul_mem_lowDegree_two {ι : Type*} {f g : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι 1) (hg : g ∈ lowDegree ℝ ι 1) :
    (fun x : ι → Bool ↦ f x * g x) ∈ lowDegree ℝ ι 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl]
  exact mul_mem_lowDegree hf hg

/-- Pullback of a degree-`≤ D` pseudo-Boolean function along a coordinate map `e : ι → κ`. -/
theorem comp_reindex_mem_lowDegree {ι κ : Type*} {D : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι D) (e : ι → κ) :
    (fun y : κ → Bool ↦ f (fun i ↦ y (e i))) ∈ lowDegree ℝ κ D := by
  classical
  have hmon : ∀ S : Finset ι, S.card ≤ D →
      (fun y : κ → Bool ↦ monomial ℝ S (fun i ↦ y (e i))) ∈ lowDegree ℝ κ D := by
    intro S hS
    have heq : (fun y : κ → Bool ↦ monomial ℝ S (fun i ↦ y (e i))) =
        monomial ℝ (S.image e) := by
      ext y
      simp only [monomial_apply, Finset.mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
    rw [heq]
    exact monomial_mem_lowDegree (Finset.card_image_le.trans hS)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro g ⟨S, hS, rfl⟩
    exact hmon S hS
  · exact (lowDegree ℝ κ D).zero_mem
  · intro g₁ g₂ _ _ hg₁ hg₂
    exact (lowDegree ℝ κ D).add_mem hg₁ hg₂
  · intro r g _ hg
    exact (lowDegree ℝ κ D).smul_mem r hg

/-! ### Rosenberg's quadratization method (Section 1, `main.tex:48-51`) -/

/-- Rosenberg's quadratic penalty function `x y - 2 x z - 2 y z + 3 z` enforcing `z = x ∧ y`
on binary variables `x, y, z ∈ {0, 1}` (Section 1, `main.tex:48`). -/
def rosenbergPenalty (x y z : Bool) : ℝ :=
  bitVal ℝ x * bitVal ℝ y - 2 * bitVal ℝ x * bitVal ℝ z -
    2 * bitVal ℝ y * bitVal ℝ z + 3 * bitVal ℝ z

/-- Rosenberg's penalty is nonnegative on `{0, 1}^3`. -/
theorem rosenbergPenalty_nonneg (x y z : Bool) : 0 ≤ rosenbergPenalty x y z := by
  cases x <;> cases y <;> cases z <;> norm_num [rosenbergPenalty, bitVal]

/-- Rosenberg's penalty vanishes if and only if `z = x && y`. -/
theorem rosenbergPenalty_eq_zero_iff (x y z : Bool) :
    rosenbergPenalty x y z = 0 ↔ z = (x && y) := by
  cases x <;> cases y <;> cases z <;> norm_num [rosenbergPenalty, bitVal]

/-- Whenever the product constraint `z = x && y` is violated, Rosenberg's penalty is at least `1`.
-/
theorem one_le_rosenbergPenalty_of_ne {x y z : Bool} (h : z ≠ (x && y)) :
    1 ≤ rosenbergPenalty x y z := by
  cases x <;> cases y <;> cases z <;> simp_all [rosenbergPenalty, bitVal] <;> norm_num

/-- Exactness of Rosenberg's quadratization for maximization: for any `g : Bool → ℝ` and
`λ ≥ g (!(x && y)) - g (x && y)`, maximizing `g z - λ * rosenbergPenalty x y z` over `z ∈ {0, 1}`
attains the exact value `g (x && y)` (Section 1, `main.tex:48-50`). -/
theorem rosenberg_quadratization_max (g : Bool → ℝ) (x y : Bool) {lam : ℝ}
    (hlam : g (!(x && y)) - g (x && y) ≤ lam) (hlam0 : 0 ≤ lam) :
    IsGreatest (Set.range fun z : Bool ↦ g z - lam * rosenbergPenalty x y z) (g (x && y)) := by
  refine ⟨⟨x && y, ?_⟩, ?_⟩
  · have h0 : rosenbergPenalty x y (x && y) = 0 := (rosenbergPenalty_eq_zero_iff x y _).mpr rfl
    simp [h0]
  · rintro _ ⟨z, rfl⟩
    by_cases hz : z = (x && y)
    · subst hz
      have h0 : rosenbergPenalty x y (x && y) = 0 := (rosenbergPenalty_eq_zero_iff x y _).mpr rfl
      simp [h0]
    · have hz' : z = !(x && y) := by
        cases hxy : (x && y) <;> cases z <;> simp_all
      have h1 : 1 ≤ rosenbergPenalty x y z := one_le_rosenbergPenalty_of_ne hz
      have hmul : lam ≤ lam * rosenbergPenalty x y z := by nlinarith
      rw [hz'] at *
      linarith

/-- Strict penalty enforces uniqueness of the maximizer `z = x && y` in Rosenberg's method. -/
theorem rosenberg_unique_maximizer (g : Bool → ℝ) (x y : Bool) {lam : ℝ}
    (hlam : g (!(x && y)) - g (x && y) < lam) (hlam0 : 0 ≤ lam)
    {z : Bool}
    (hmax : ∀ w : Bool, g w - lam * rosenbergPenalty x y w ≤
      g z - lam * rosenbergPenalty x y z) :
    z = (x && y) := by
  by_contra hne
  have hz' : z = !(x && y) := by
    cases hxy : (x && y) <;> cases z <;> simp_all
  have h1 : 1 ≤ rosenbergPenalty x y z := one_le_rosenbergPenalty_of_ne hne
  have h0 : rosenbergPenalty x y (x && y) = 0 := (rosenbergPenalty_eq_zero_iff x y _).mpr rfl
  have hspec := hmax (x && y)
  rw [h0, mul_zero, sub_zero] at hspec
  have hmul : lam ≤ lam * rosenbergPenalty x y z := by nlinarith
  rw [hz'] at hspec hmul
  linarith

/-! ### Exact multilinear expansion of `exp (∑ x_i)` on `{0, 1}^N` (Section 1, `main.tex:83`) -/

/-- Exact product form of `exp (∑ i, x_i)` on binary vectors `x : ι → Bool`. -/
theorem exp_sum_bitVal_eq_prod {ι : Type*} [Fintype ι] (x : ι → Bool) :
    Real.exp (∑ i : ι, bitVal ℝ (x i)) =
      ∏ i : ι, (1 + (Real.exp 1 - 1) * bitVal ℝ (x i)) := by
  rw [Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases x i <;> simp [bitVal]

/-- Exact exponential multilinear expansion of `exp (∑ i, x_i)` into all `2^N` monomials on
`{0, 1}^N` (Section 1, `main.tex:83-84`). -/
theorem exp_sum_bitVal_eq_sum_monomial {ι : Type*} [Fintype ι] (x : ι → Bool) :
    Real.exp (∑ i : ι, bitVal ℝ (x i)) =
      ∑ S : Finset ι, (Real.exp 1 - 1) ^ S.card * monomial ℝ S x := by
  classical
  rw [exp_sum_bitVal_eq_prod, Finset.prod_one_add]
  have hpow : (Finset.univ : Finset ι).powerset = Finset.univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1

/-- Explicit `N = 3` exponential expansion identity from Section 1 (`main.tex:83`):
`e^(x₁ + x₂ + x₃) = 1 + (e - 1)(x₁ + x₂ + x₃) + (e - 1)^2 (x₁x₂ + x₂x₃ + x₃x₁) + (e - 1)^3 x₁x₂x₃`.
-/
theorem exp_sum_three_bits (x₁ x₂ x₃ : Bool) :
    Real.exp (bitVal ℝ x₁ + bitVal ℝ x₂ + bitVal ℝ x₃) =
      1 + (Real.exp 1 - 1) * (bitVal ℝ x₁ + bitVal ℝ x₂ + bitVal ℝ x₃) +
        (Real.exp 1 - 1) ^ 2 *
          (bitVal ℝ x₁ * bitVal ℝ x₂ + bitVal ℝ x₂ * bitVal ℝ x₃ +
            bitVal ℝ x₃ * bitVal ℝ x₁) +
        (Real.exp 1 - 1) ^ 3 * (bitVal ℝ x₁ * bitVal ℝ x₂ * bitVal ℝ x₃) := by
  have h1 : ∀ b : Bool, Real.exp (bitVal ℝ b) = 1 + (Real.exp 1 - 1) * bitVal ℝ b := by
    intro b; cases b <;> simp [bitVal]
  rw [Real.exp_add, Real.exp_add, h1 x₁, h1 x₂, h1 x₃]
  ring

/-! ### Target objective (Eq. (1)) and ReLU variational identities (Eqs. (2), (3), (15)) -/

/-- Target nonlinear composite objective function `F(x) = ∑_{k=1}^K c_k f(q_k(x))`
(Section 2, Eq. (1), `main.tex:97-100`). -/
def targetObjective {ι : Type*} {K : ℕ} (c : Fin K → ℝ) (f : ℝ → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  ∑ k : Fin K, c k * f (q k x)

/-- Formula for `targetObjective` as a finite sum over `Fin K`. -/
theorem targetObjective_eq {ι : Type*} {K : ℕ} (c : Fin K → ℝ) (f : ℝ → ℝ)
    (q : Fin K → (ι → Bool) → ℝ) (x : ι → Bool) :
    targetObjective c f q x = ∑ k : Fin K, c k * f (q k x) := by rfl

/-- Rectified Linear Unit (ReLU) function `R(q) = max 0 q` (Section 2, Eq. (2),
`main.tex:106-115`). -/
def relu (q : ℝ) : ℝ := max 0 q

/-- Piecewise characterization of `relu`: `R(q) = 0` for `q < 0` and `R(q) = q` for `q ≥ 0`
(Eq. (2)). -/
theorem relu_eq_ite (q : ℝ) : relu q = if q < 0 then 0 else q := by
  unfold relu
  split_ifs with h
  · exact max_eq_left h.le
  · exact max_eq_right (not_lt.mp h)

/-- `relu q` is always nonnegative. -/
@[simp]
theorem relu_nonneg (q : ℝ) : 0 ≤ relu q := le_max_left 0 q

/-- `relu q = q` when `0 ≤ q`. -/
theorem relu_of_nonneg {q : ℝ} (hq : 0 ≤ q) : relu q = q := max_eq_right hq

/-- `relu q = 0` when `q ≤ 0`. -/
theorem relu_of_nonpos {q : ℝ} (hq : q ≤ 0) : relu q = 0 := max_eq_left hq

/-- `relu q = 0` at `q = 0`. -/
@[simp]
theorem relu_zero : relu 0 = 0 := max_self 0

/-- Continuity of `relu`. -/
@[fun_prop]
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- Positive homogeneity of `relu`: `R(A * q) = A * R(q)` for `A ≥ 0`. -/
theorem relu_mul_of_nonneg {A : ℝ} (hA : 0 ≤ A) (q : ℝ) : relu (A * q) = A * relu q := by
  unfold relu
  rw [mul_max_of_nonneg _ _ hA, mul_zero]

/-- Legendre transformation of ReLU (Section 2, Eq. (3), `main.tex:117-120`):
`R(q) = max_{t ∈ [0, 1]} (t * q)`. -/
theorem isGreatest_unitInterval_mul_relu (q : ℝ) :
    IsGreatest ((fun t : ℝ ↦ t * q) '' Set.Icc 0 1) (relu q) := by
  constructor
  · by_cases hq : 0 ≤ q
    · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
      simp [relu_of_nonneg hq]
    · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
      simp [relu_of_nonpos (le_of_not_ge hq)]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases hq : 0 ≤ q
    · rw [relu_of_nonneg hq]
      nlinarith
    · rw [relu_of_nonpos (le_of_not_ge hq)]
      nlinarith

/-- `sSup` form of the Legendre transformation of ReLU (Eq. (3)). -/
theorem relu_eq_sSup_unitInterval (q : ℝ) :
    relu q = sSup ((fun t : ℝ ↦ t * q) '' Set.Icc 0 1) :=
  (isGreatest_unitInterval_mul_relu q).csSup_eq.symm

/-- Binary variational representation of ReLU (Section 3.2, Eq. (15), `main.tex:326-329`):
`R(q) = max_{t ∈ {0, 1}} (t * q)` holds for all `q ∈ ℝ` (in particular for `q ≠ 0`). -/
theorem isGreatest_bool_mul_relu (q : ℝ) :
    IsGreatest (Set.range fun t : Bool ↦ bitVal ℝ t * q) (relu q) := by
  constructor
  · by_cases hq : 0 ≤ q
    · exact ⟨true, by simp [bitVal, relu_of_nonneg hq]⟩
    · exact ⟨false, by simp [bitVal, relu_of_nonpos (le_of_not_ge hq)]⟩
  · rintro _ ⟨t, rfl⟩
    cases t
    · simp [bitVal, relu_nonneg]
    · simp [bitVal, relu]

/-- Explicit two-point maximum form of Eq. (15): `R(q) = max (0 * q) (1 * q)`. -/
theorem relu_eq_max_bool (q : ℝ) :
    relu q = max (bitVal ℝ false * q) (bitVal ℝ true * q) := by
  simp [bitVal, relu]

/-- For `q ≠ 0`, every real maximizer `t` satisfying `t * q = R(q)` (in particular any
maximizer in `[0, 1]`) is automatically binary (`t ∈ {0, 1}`), justifying the elimination of
continuous discretization in Eq. (15) (`main.tex:325-332`). -/
theorem eq_zero_or_one_of_maximizer_unitInterval {q t : ℝ} (hq : q ≠ 0)
    (hmax : t * q = relu q) :
    t = 0 ∨ t = 1 := by
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · left
    rw [relu_of_nonpos hneg.le] at hmax
    have ht0 : t = 0 := by nlinarith
    exact ht0
  · right
    rw [relu_of_nonneg hpos.le] at hmax
    have ht1 : t = 1 := by nlinarith
    exact ht1

end Papers.arxiv_2506_08448
