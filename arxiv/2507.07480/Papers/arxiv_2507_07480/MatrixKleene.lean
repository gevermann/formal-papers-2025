module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Kappé, "On Propositional Program
   Equivalence (extended abstract)", arXiv:2507.07480, https://arxiv.org/abs/2507.07480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2507_07480.Defs
public import Papers.arxiv_2507_07480.KATAxioms

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic

/-!
# Matrix Kleene Star and Conway–Kozen Least Solutions of Linear Systems

Constructs the Kleene star `matrixStar` on finite square matrices over any Mathlib
`KleeneAlgebra` (without registering an orphan global `KleeneAlgebra (Matrix ...)` instance),
proves the Conway–Kozen least-solution theorem for finite linear systems of equations
(`main.tex:345-353`), instantiates it on the Figure 2 automaton system (`main.tex:348-350`),
and proves rectangular matrix bisimulation (`A * X = X * B → A* * X = X * B*`), matrix denesting
(`(M + E)* = (E* * M)* * E*`), and preservation under Kleene algebra homomorphisms.

## Main definitions

- `matrixStar`: Conway–Kozen Kleene star on `Matrix Q Q K` for `[Fintype Q] [DecidableEq Q]`.
- `linearSystemSol`: Canonical least solution `q ↦ ∑ r, matrixStar A q r * d r` to
  `x q = d q + ∑ r, A q r * x r`.

## Main results

- `one_le_matrixStar`, `mul_matrixStar_le`, `matrixStar_mul_le`, `matrixStar_vec_le_of_le`,
  `vec_matrixStar_le_of_le`: All Kleene star axioms for `matrixStar`.
- `linearSystem_leastSolution`: Existence and leastness of solutions to finite linear systems in
  any Kleene algebra (`main.tex:353`).
- `exampleAutomaton_system_leastSolution`: Least solution of the Figure 2 equation system in KAT
  (`main.tex:348-350`).
- `matrixStar_mul_eq_of_comm`: Rectangular bisimulation `A * X = X * B → A* * X = X * B*`.
- `matrixStar_add_eq`: Matrix denesting `(M + E)* = (E* * M)* * E*`.
- `matrixStar_map`: Homomorphism preservation for `matrixStar`.
-/

public section

namespace Papers.arxiv_2507_07480

open scoped Computability

universe u v w

/-! ## Finite-sum order helpers in any Mathlib `IdemSemiring` -/

/-- Finite sum bounded above by a common upper bound in an `IdemSemiring`. -/
theorem sum_le_of_forall_le {ι K : Type*} [IdemSemiring K] (s : Finset ι)
    {f : ι → K} {c : K} (h : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Pointwise monotonicity of finite sums in an `IdemSemiring`. -/
theorem sum_le_sum_idem {ι K : Type*} [IdemSemiring K] (s : Finset ι)
    {f g : ι → K} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_le_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Every summand of a finite sum is `≤` the sum in an `IdemSemiring`. -/
theorem le_sum_of_mem {ι K : Type*} [IdemSemiring K] {s : Finset ι}
    {f : ι → K} {i : ι} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi, add_eq_sup]
  exact le_sup_left

private theorem matrix_mul_le_left {Q R S K : Type*} [Fintype R] [IdemSemiring K]
    {A₁ A₂ : Matrix Q R K} (h : ∀ i j, A₁ i j ≤ A₂ i j) (B : Matrix R S K) (i : Q) (k : S) :
    (A₁ * B) i k ≤ (A₂ * B) i k := by
  simp only [Matrix.mul_apply]
  exact sum_le_sum_idem Finset.univ fun j _ ↦ mul_le_mul_left (h i j) (B j k)

private theorem matrix_mul_le_right {Q R S K : Type*} [Fintype R] [IdemSemiring K]
    (A : Matrix Q R K) {B₁ B₂ : Matrix R S K} (h : ∀ j k, B₁ j k ≤ B₂ j k) (i : Q) (k : S) :
    (A * B₁) i k ≤ (A * B₂) i k := by
  simp only [Matrix.mul_apply]
  exact sum_le_sum_idem Finset.univ fun j _ ↦ mul_le_mul_right (h j k) (A i j)

/-! ## Conway–Kozen recursive Kleene star on `Matrix (Fin n) (Fin n) K` -/

/-- Recursive Conway–Kozen Kleene star on `n × n` matrices over a `KleeneAlgebra`. -/
def matrixStarFin {K : Type*} [KleeneAlgebra K] :
    ∀ {n : ℕ}, Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K
  | 0, _ => fun i _ ↦ Fin.elim0 i
  | _ + 1, M =>
    let a : K := M 0 0
    let b : Fin _ → K := fun j ↦ M 0 j.succ
    let c : Fin _ → K := fun i ↦ M i.succ 0
    let D : Matrix (Fin _) (Fin _) K := fun i j ↦ M i.succ j.succ
    let Ds : Matrix (Fin _) (Fin _) K := matrixStarFin D
    let bDs : Fin _ → K := fun j ↦ ∑ k, b k * Ds k j
    let Dsc : Fin _ → K := fun i ↦ ∑ k, Ds i k * c k
    let f : K := a + ∑ j, bDs j * c j
    let fs : K := f∗
    Fin.cons
      (Fin.cons fs (fun j ↦ fs * bDs j))
      (fun i ↦ Fin.cons (Dsc i * fs) (fun j ↦ Ds i j + Dsc i * fs * bDs j))

private theorem matrixStarFin_zero_zero {K : Type*} [KleeneAlgebra K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    matrixStarFin M 0 0 =
      (M 0 0 + ∑ j : Fin n,
        (∑ k : Fin n, M 0 k.succ * matrixStarFin (fun i j ↦ M i.succ j.succ) k j) *
          M j.succ 0)∗ := rfl

private theorem matrixStarFin_zero_succ {K : Type*} [KleeneAlgebra K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin n) :
    matrixStarFin M 0 j.succ =
      matrixStarFin M 0 0 *
        ∑ k : Fin n, M 0 k.succ * matrixStarFin (fun i j ↦ M i.succ j.succ) k j := rfl

private theorem matrixStarFin_succ_zero {K : Type*} [KleeneAlgebra K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) :
    matrixStarFin M i.succ 0 =
      (∑ k : Fin n, matrixStarFin (fun i j ↦ M i.succ j.succ) i k * M k.succ 0) *
        matrixStarFin M 0 0 := rfl

private theorem matrixStarFin_succ_succ {K : Type*} [KleeneAlgebra K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i j : Fin n) :
    matrixStarFin M i.succ j.succ =
      matrixStarFin (fun i j ↦ M i.succ j.succ) i j +
        (∑ k : Fin n, matrixStarFin (fun i j ↦ M i.succ j.succ) i k * M k.succ 0) *
          matrixStarFin M 0 0 *
          (∑ k : Fin n, M 0 k.succ * matrixStarFin (fun i j ↦ M i.succ j.succ) k j) := rfl

private theorem one_le_matrixStarFin {K : Type*} [KleeneAlgebra K] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (i : Fin n), 1 ≤ matrixStarFin M i i
  | 0, _, i => Fin.elim0 i
  | _ + 1, M, i => by
    refine Fin.cases ?_ ?_ i
    · rw [matrixStarFin_zero_zero]
      exact one_le_kstar
    · intro i'
      rw [matrixStarFin_succ_succ, add_eq_sup]
      exact le_trans (one_le_matrixStarFin (fun r s ↦ M r.succ s.succ) i') le_sup_left

private theorem matrixStarFin_laws {K : Type*} [KleeneAlgebra K] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K),
      (∀ i j, (M * matrixStarFin M) i j ≤ matrixStarFin M i j) ∧
      (∀ i j, (matrixStarFin M * M) i j ≤ matrixStarFin M i j) ∧
      (∀ (x : Fin n → K), (∀ i, ∑ j, M i j * x j ≤ x i) →
        ∀ i, ∑ j, matrixStarFin M i j * x j ≤ x i) ∧
      (∀ (y : Fin n → K), (∀ j, ∑ i, y i * M i j ≤ y j) →
        ∀ j, ∑ i, y i * matrixStarFin M i j ≤ y j)
  | 0, _ => by
    refine ⟨fun i _ ↦ Fin.elim0 i, fun i _ ↦ Fin.elim0 i,
      fun _ _ i ↦ Fin.elim0 i, fun _ _ j ↦ Fin.elim0 j⟩
  | n + 1, M => by
    let a : K := M 0 0
    let b : Fin n → K := fun j ↦ M 0 j.succ
    let c : Fin n → K := fun i ↦ M i.succ 0
    let D : Matrix (Fin n) (Fin n) K := fun i j ↦ M i.succ j.succ
    let Ds : Matrix (Fin n) (Fin n) K := matrixStarFin D
    let bDs : Fin n → K := fun j ↦ ∑ k, b k * Ds k j
    let Dsc : Fin n → K := fun i ↦ ∑ k, Ds i k * c k
    let f : K := a + ∑ j, bDs j * c j
    let fs : K := f∗
    obtain ⟨ih_l, ih_r, ih_vecL, ih_vecR⟩ := matrixStarFin_laws D
    have hD_one : ∀ i, 1 ≤ Ds i i := one_le_matrixStarFin D
    have ha_le_f : a ≤ f := by
      rw [show f = a + ∑ j, bDs j * c j from rfl, add_eq_sup]; exact le_sup_left
    have hsum_le_f : ∑ j, bDs j * c j ≤ f := by
      rw [show f = a + ∑ j, bDs j * c j from rfl, add_eq_sup]; exact le_sup_right
    have hbDs_D : ∀ j, ∑ k, bDs k * D k j ≤ bDs j := by
      intro j
      calc
        ∑ k, (∑ l, b l * Ds l k) * D k j
          = ∑ l, b l * (∑ k, Ds l k * D k j) := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
        _ ≤ ∑ l, b l * Ds l j :=
            sum_le_sum_idem Finset.univ fun l _ ↦ mul_le_mul_right (ih_r l j) (b l)
    have hD_Dsc : ∀ i, ∑ k, D i k * Dsc k ≤ Dsc i := by
      intro i
      calc
        ∑ k, D i k * (∑ l, Ds k l * c l)
          = ∑ l, (∑ k, D i k * Ds k l) * c l := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            exact Finset.sum_comm
        _ ≤ ∑ l, Ds i l * c l :=
            sum_le_sum_idem Finset.univ fun l _ ↦ mul_le_mul_left (ih_l i l) (c l)
    have hb_le_bDs : ∀ j, b j ≤ bDs j := by
      intro j
      calc
        b j = b j * 1 := (mul_one _).symm
        _ ≤ b j * Ds j j := mul_le_mul_right (hD_one j) (b j)
        _ ≤ ∑ k, b k * Ds k j := le_sum_of_mem (f := fun k ↦ b k * Ds k j) (Finset.mem_univ j)
    have hc_le_Dsc : ∀ i, c i ≤ Dsc i := by
      intro i
      calc
        c i = 1 * c i := (one_mul _).symm
        _ ≤ Ds i i * c i := mul_le_mul_left (hD_one i) (c i)
        _ ≤ ∑ k, Ds i k * c k := le_sum_of_mem (f := fun k ↦ Ds i k * c k) (Finset.mem_univ i)
    have hb_Dsc_eq : ∑ j, b j * Dsc j = ∑ j, bDs j * c j := by
      simp only [bDs, Dsc, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hmulL : ∀ i j, (M * matrixStarFin M) i j ≤ matrixStarFin M i j := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · rw [matrixStarFin_zero_zero]
          change a * fs + ∑ k, b k * (Dsc k * fs) ≤ fs
          calc
            a * fs + ∑ k, b k * (Dsc k * fs)
              = (a + ∑ k, b k * Dsc k) * fs := by
                rw [add_mul, Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
            _ = f * fs := by rw [hb_Dsc_eq]
            _ ≤ fs := mul_kstar_le_kstar
        · intro j'
          rw [matrixStarFin_zero_succ]
          change a * (fs * bDs j') + ∑ k, b k * (Ds k j' + Dsc k * fs * bDs j') ≤ fs * bDs j'
          have hsplit : ∑ k, b k * (Ds k j' + Dsc k * fs * bDs j') =
              bDs j' + (∑ k, b k * Dsc k) * (fs * bDs j') := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
            rfl
          rw [hsplit]
          calc
            a * (fs * bDs j') + (bDs j' + (∑ k, b k * Dsc k) * (fs * bDs j'))
              = bDs j' + (a + ∑ k, b k * Dsc k) * (fs * bDs j') := by
                rw [add_mul, add_left_comm]
            _ = 1 * bDs j' + (f * fs) * bDs j' := by
                rw [one_mul, hb_Dsc_eq, mul_assoc]
            _ ≤ fs * bDs j' + fs * bDs j' :=
                add_le_add (mul_le_mul_left one_le_kstar _) (mul_le_mul_left mul_kstar_le_kstar _)
            _ = fs * bDs j' := add_idem _
      · intro i'
        refine Fin.cases ?_ ?_ j
        · rw [matrixStarFin_succ_zero]
          change c i' * fs + ∑ k, D i' k * (Dsc k * fs) ≤ Dsc i' * fs
          calc
            c i' * fs + ∑ k, D i' k * (Dsc k * fs)
              = c i' * fs + (∑ k, D i' k * Dsc k) * fs := by
                rw [Finset.sum_mul]
                congr 1; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
            _ ≤ Dsc i' * fs + Dsc i' * fs :=
                add_le_add (mul_le_mul_left (hc_le_Dsc i') _) (mul_le_mul_left (hD_Dsc i') _)
            _ = Dsc i' * fs := add_idem _
        · intro j'
          rw [matrixStarFin_succ_succ]
          change c i' * (fs * bDs j') + ∑ k, D i' k * (Ds k j' + Dsc k * fs * bDs j') ≤
            Ds i' j' + Dsc i' * fs * bDs j'
          have hsplit : ∑ k, D i' k * (Ds k j' + Dsc k * fs * bDs j') =
              (∑ k, D i' k * Ds k j') + (∑ k, D i' k * Dsc k) * (fs * bDs j') := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          rw [hsplit]
          have h1 : ∑ k, D i' k * Ds k j' ≤ Ds i' j' := ih_l i' j'
          have h2 : c i' * (fs * bDs j') ≤ Dsc i' * fs * bDs j' := by
            rw [mul_assoc]; exact mul_le_mul_left (hc_le_Dsc i') _
          have h3 : (∑ k, D i' k * Dsc k) * (fs * bDs j') ≤ Dsc i' * fs * bDs j' := by
            rw [mul_assoc]; exact mul_le_mul_left (hD_Dsc i') _
          calc
            c i' * (fs * bDs j') + ((∑ k, D i' k * Ds k j') +
                (∑ k, D i' k * Dsc k) * (fs * bDs j'))
              ≤ Dsc i' * fs * bDs j' + (Ds i' j' + Dsc i' * fs * bDs j') :=
                add_le_add h2 (add_le_add h1 h3)
            _ = Ds i' j' + (Dsc i' * fs * bDs j' + Dsc i' * fs * bDs j') := by
                rw [add_left_comm, add_comm (Dsc i' * fs * bDs j')]
            _ = Ds i' j' + Dsc i' * fs * bDs j' := by rw [add_idem]
    have hmulR : ∀ i j, (matrixStarFin M * M) i j ≤ matrixStarFin M i j := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · rw [matrixStarFin_zero_zero]
          change fs * a + ∑ k, (fs * bDs k) * c k ≤ fs
          calc
            fs * a + ∑ k, (fs * bDs k) * c k
              = fs * (a + ∑ k, bDs k * c k) := by
                rw [mul_add, Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
            _ = fs * f := rfl
            _ ≤ fs := kstar_mul_le_kstar
        · intro j'
          rw [matrixStarFin_zero_succ]
          change fs * b j' + ∑ k, (fs * bDs k) * D k j' ≤ fs * bDs j'
          calc
            fs * b j' + ∑ k, (fs * bDs k) * D k j'
              = fs * b j' + fs * (∑ k, bDs k * D k j') := by
                rw [Finset.mul_sum]
                congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
            _ ≤ fs * bDs j' + fs * bDs j' :=
                add_le_add (mul_le_mul_right (hb_le_bDs j') _) (mul_le_mul_right (hbDs_D j') _)
            _ = fs * bDs j' := add_idem _
      · intro i'
        refine Fin.cases ?_ ?_ j
        · rw [matrixStarFin_succ_zero]
          change (Dsc i' * fs) * a + ∑ k, (Ds i' k + Dsc i' * fs * bDs k) * c k ≤ Dsc i' * fs
          have hsplit : ∑ k, (Ds i' k + Dsc i' * fs * bDs k) * c k =
              Dsc i' + (Dsc i' * fs) * (∑ k, bDs k * c k) := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
            rfl
          rw [hsplit]
          calc
            (Dsc i' * fs) * a + (Dsc i' + (Dsc i' * fs) * (∑ k, bDs k * c k))
              = Dsc i' + (Dsc i' * fs) * (a + ∑ k, bDs k * c k) := by
                rw [mul_add, add_left_comm]
            _ = Dsc i' * 1 + Dsc i' * (fs * f) := by rw [mul_one, mul_assoc]
            _ ≤ Dsc i' * fs + Dsc i' * fs :=
                add_le_add (mul_le_mul_right one_le_kstar _) (mul_le_mul_right kstar_mul_le_kstar _)
            _ = Dsc i' * fs := add_idem _
        · intro j'
          rw [matrixStarFin_succ_succ]
          change (Dsc i' * fs) * b j' + ∑ k, (Ds i' k + Dsc i' * fs * bDs k) * D k j' ≤
            Ds i' j' + Dsc i' * fs * bDs j'
          have hsplit : ∑ k, (Ds i' k + Dsc i' * fs * bDs k) * D k j' =
              (∑ k, Ds i' k * D k j') + (Dsc i' * fs) * (∑ k, bDs k * D k j') := by
            simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
          rw [hsplit]
          have h1 : ∑ k, Ds i' k * D k j' ≤ Ds i' j' := ih_r i' j'
          have h2 : (Dsc i' * fs) * b j' ≤ Dsc i' * fs * bDs j' :=
            mul_le_mul_right (hb_le_bDs j') _
          have h3 : (Dsc i' * fs) * (∑ k, bDs k * D k j') ≤ Dsc i' * fs * bDs j' :=
            mul_le_mul_right (hbDs_D j') _
          calc
            (Dsc i' * fs) * b j' + ((∑ k, Ds i' k * D k j') +
                (Dsc i' * fs) * (∑ k, bDs k * D k j'))
              ≤ Dsc i' * fs * bDs j' + (Ds i' j' + Dsc i' * fs * bDs j') :=
                add_le_add h2 (add_le_add h1 h3)
            _ = Ds i' j' + (Dsc i' * fs * bDs j' + Dsc i' * fs * bDs j') := by
                rw [add_left_comm, add_comm (Dsc i' * fs * bDs j')]
            _ = Ds i' j' + Dsc i' * fs * bDs j' := by rw [add_idem]
    have hvecL : ∀ (x : Fin (n + 1) → K), (∀ i, ∑ j, M i j * x j ≤ x i) →
        ∀ i, ∑ j, matrixStarFin M i j * x j ≤ x i := by
      intro x hx
      let x0 : K := x 0
      let x' : Fin n → K := fun i ↦ x i.succ
      have hx0 : a * x0 + ∑ j, b j * x' j ≤ x0 := by
        simpa [Fin.sum_univ_succ, a, b, x0, x'] using hx 0
      have hx' : ∀ i, c i * x0 + ∑ j, D i j * x' j ≤ x' i := fun i ↦ by
        simpa [Fin.sum_univ_succ, c, D, x0, x'] using hx i.succ
      have hDx' : ∀ i, ∑ j, Ds i j * x' j ≤ x' i :=
        ih_vecL x' fun i ↦ le_trans (by rw [add_eq_sup]; exact le_sup_right) (hx' i)
      have hDsc_x0 : ∀ i, Dsc i * x0 ≤ x' i := by
        intro i
        calc
          Dsc i * x0 = ∑ k, Ds i k * (c k * x0) := by
            simp only [Dsc, Finset.sum_mul, mul_assoc]
          _ ≤ ∑ k, Ds i k * x' k :=
            sum_le_sum_idem Finset.univ fun k _ ↦
              mul_le_mul_right (le_trans (by rw [add_eq_sup]; exact le_sup_left) (hx' k)) _
          _ ≤ x' i := hDx' i
      have hbDs_x' : ∑ j, bDs j * x' j ≤ x0 := by
        calc
          ∑ j, (∑ k, b k * Ds k j) * x' j
            = ∑ k, b k * (∑ j, Ds k j * x' j) := by
              simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ ≤ ∑ k, b k * x' k :=
              sum_le_sum_idem Finset.univ fun k _ ↦ mul_le_mul_right (hDx' k) (b k)
          _ ≤ x0 := le_trans (by rw [add_eq_sup]; exact le_sup_right) hx0
      have hfx0 : f * x0 ≤ x0 := by
        rw [show f = a + ∑ j, bDs j * c j from rfl, add_mul, ← hb_Dsc_eq]
        apply add_le
        · exact le_trans (by rw [add_eq_sup]; exact le_sup_left) hx0
        · calc
            (∑ j, b j * Dsc j) * x0 = ∑ j, b j * (Dsc j * x0) := by
              simp only [Finset.sum_mul, mul_assoc]
            _ ≤ ∑ j, b j * x' j :=
              sum_le_sum_idem Finset.univ fun j _ ↦ mul_le_mul_right (hDsc_x0 j) (b j)
            _ ≤ x0 := le_trans (by rw [add_eq_sup]; exact le_sup_right) hx0
      have hfsx0 : fs * x0 ≤ x0 := kstar_mul_le_self hfx0
      intro i
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ i
      · change fs * x0 + ∑ j, (fs * bDs j) * x' j ≤ x0
        have h2 : ∑ j, (fs * bDs j) * x' j ≤ x0 := by
          calc
            ∑ j, (fs * bDs j) * x' j = fs * (∑ j, bDs j * x' j) := by
              simp only [Finset.mul_sum, mul_assoc]
            _ ≤ fs * x0 := mul_le_mul_right hbDs_x' fs
            _ ≤ x0 := hfsx0
        exact add_le hfsx0 h2
      · intro i'
        change (Dsc i' * fs) * x0 + ∑ j, (Ds i' j + Dsc i' * fs * bDs j) * x' j ≤ x' i'
        have hsplit : ∑ j, (Ds i' j + Dsc i' * fs * bDs j) * x' j =
            (∑ j, Ds i' j * x' j) + Dsc i' * (fs * ∑ j, bDs j * x' j) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        rw [hsplit]
        apply add_le
        · calc
            (Dsc i' * fs) * x0 = Dsc i' * (fs * x0) := mul_assoc _ _ _
            _ ≤ Dsc i' * x0 := mul_le_mul_right hfsx0 _
            _ ≤ x' i' := hDsc_x0 i'
        · apply add_le (hDx' i')
          calc
            Dsc i' * (fs * ∑ j, bDs j * x' j) ≤ Dsc i' * (fs * x0) :=
              mul_le_mul_right (mul_le_mul_right hbDs_x' fs) _
            _ ≤ Dsc i' * x0 := mul_le_mul_right hfsx0 _
            _ ≤ x' i' := hDsc_x0 i'
    have hvecR : ∀ (y : Fin (n + 1) → K), (∀ j, ∑ i, y i * M i j ≤ y j) →
        ∀ j, ∑ i, y i * matrixStarFin M i j ≤ y j := by
      intro y hy
      let y0 : K := y 0
      let y' : Fin n → K := fun i ↦ y i.succ
      have hy0 : y0 * a + ∑ i, y' i * c i ≤ y0 := by
        simpa [Fin.sum_univ_succ, a, c, y0, y'] using hy 0
      have hy' : ∀ j, y0 * b j + ∑ i, y' i * D i j ≤ y' j := fun j ↦ by
        simpa [Fin.sum_univ_succ, b, D, y0, y'] using hy j.succ
      have hy'D : ∀ j, ∑ i, y' i * Ds i j ≤ y' j :=
        ih_vecR y' fun j ↦ le_trans (by rw [add_eq_sup]; exact le_sup_right) (hy' j)
      have hy0_bDs : ∀ j, y0 * bDs j ≤ y' j := by
        intro j
        calc
          y0 * bDs j = ∑ k, (y0 * b k) * Ds k j := by
            simp only [bDs, Finset.mul_sum, mul_assoc]
          _ ≤ ∑ k, y' k * Ds k j :=
            sum_le_sum_idem Finset.univ fun k _ ↦
              mul_le_mul_left (le_trans (by rw [add_eq_sup]; exact le_sup_left) (hy' k)) _
          _ ≤ y' j := hy'D j
      have hy'_Dsc : ∑ i, y' i * Dsc i ≤ y0 := by
        calc
          ∑ i, y' i * (∑ k, Ds i k * c k)
            = ∑ k, (∑ i, y' i * Ds i k) * c k := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ ≤ ∑ k, y' k * c k :=
              sum_le_sum_idem Finset.univ fun k _ ↦ mul_le_mul_left (hy'D k) (c k)
          _ ≤ y0 := le_trans (by rw [add_eq_sup]; exact le_sup_right) hy0
      have hy0f : y0 * f ≤ y0 := by
        rw [show f = a + ∑ j, bDs j * c j from rfl, mul_add]
        apply add_le
        · exact le_trans (by rw [add_eq_sup]; exact le_sup_left) hy0
        · calc
            y0 * (∑ j, bDs j * c j) = ∑ j, (y0 * bDs j) * c j := by
              simp only [Finset.mul_sum, mul_assoc]
            _ ≤ ∑ j, y' j * c j :=
              sum_le_sum_idem Finset.univ fun j _ ↦ mul_le_mul_left (hy0_bDs j) (c j)
            _ ≤ y0 := le_trans (by rw [add_eq_sup]; exact le_sup_right) hy0
      have hy0fs : y0 * fs ≤ y0 := mul_kstar_le_self hy0f
      intro j
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ ?_ j
      · change y0 * fs + ∑ i, y' i * (Dsc i * fs) ≤ y0
        have h2 : ∑ i, y' i * (Dsc i * fs) ≤ y0 := by
          calc
            ∑ i, y' i * (Dsc i * fs) = (∑ i, y' i * Dsc i) * fs := by
              simp only [Finset.sum_mul, mul_assoc]
            _ ≤ y0 * fs := mul_le_mul_left hy'_Dsc fs
            _ ≤ y0 := hy0fs
        exact add_le hy0fs h2
      · intro j'
        change y0 * (fs * bDs j') + ∑ i, y' i * (Ds i j' + Dsc i * fs * bDs j') ≤ y' j'
        have hsplit : ∑ i, y' i * (Ds i j' + Dsc i * fs * bDs j') =
            (∑ i, y' i * Ds i j') + ((∑ i, y' i * Dsc i) * fs) * bDs j' := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        rw [hsplit]
        apply add_le
        · calc
            y0 * (fs * bDs j') = (y0 * fs) * bDs j' := (mul_assoc _ _ _).symm
            _ ≤ y0 * bDs j' := mul_le_mul_left hy0fs _
            _ ≤ y' j' := hy0_bDs j'
        · apply add_le (hy'D j')
          calc
            ((∑ i, y' i * Dsc i) * fs) * bDs j' ≤ (y0 * fs) * bDs j' :=
              mul_le_mul_left (mul_le_mul_left hy'_Dsc fs) _
            _ ≤ y0 * bDs j' := mul_le_mul_left hy0fs _
            _ ≤ y' j' := hy0_bDs j'
    exact ⟨hmulL, hmulR, hvecL, hvecR⟩

/-! ## Conway–Kozen Kleene star on arbitrary finite index types `Q` -/

/-- Conway–Kozen Kleene star on `Matrix Q Q K` for any finite type `Q` and Mathlib
`KleeneAlgebra K`. -/
noncomputable def matrixStar {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) : Matrix Q Q K :=
  let e := Fintype.equivFin Q
  fun i j ↦ matrixStarFin (fun a b ↦ M (e.symm a) (e.symm b)) (e i) (e j)

/-- `1 ≤ matrixStar M` (diagonal entries are `≥ 1`). -/
theorem one_le_matrixStar {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (i : Q) : 1 ≤ matrixStar M i i := by
  unfold matrixStar
  exact one_le_matrixStarFin _ _

/-- `M * matrixStar M ≤ matrixStar M` entrywise. -/
theorem mul_matrixStar_le {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (i j : Q) : (M * matrixStar M) i j ≤ matrixStar M i j := by
  let e := Fintype.equivFin Q
  let M' : Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) K :=
    fun a b ↦ M (e.symm a) (e.symm b)
  have hsum : (M * matrixStar M) i j = (M' * matrixStarFin M') (e i) (e j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [matrixStar, M', e]
  rw [hsum]
  exact (matrixStarFin_laws M').1 (e i) (e j)

/-- `matrixStar M * M ≤ matrixStar M` entrywise. -/
theorem matrixStar_mul_le {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (i j : Q) : (matrixStar M * M) i j ≤ matrixStar M i j := by
  let e := Fintype.equivFin Q
  let M' : Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) K :=
    fun a b ↦ M (e.symm a) (e.symm b)
  have hsum : (matrixStar M * M) i j = (matrixStarFin M' * M') (e i) (e j) := by
    rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e.symm]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [matrixStar, M', e]
  rw [hsum]
  exact (matrixStarFin_laws M').2.1 (e i) (e j)

/-- Left star induction for column vectors: if `M * x ≤ x`, then `matrixStar M * x ≤ x`. -/
theorem matrixStar_vec_le_of_le {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (x : Q → K) (hx : ∀ i, ∑ j, M i j * x j ≤ x i) (i : Q) :
    ∑ j, matrixStar M i j * x j ≤ x i := by
  unfold matrixStar
  let e := Fintype.equivFin Q
  let M' : Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) K :=
    fun a b ↦ M (e.symm a) (e.symm b)
  let x' : Fin (Fintype.card Q) → K := fun a ↦ x (e.symm a)
  have hx' : ∀ a, ∑ b, M' a b * x' b ≤ x' a := by
    intro a
    have h := hx (e.symm a)
    rw [← Equiv.sum_comp e.symm] at h
    exact h
  have hres := (matrixStarFin_laws M').2.2.1 x' hx' (e i)
  rw [← Equiv.sum_comp e.symm]
  simpa [M', x', e] using hres

/-- Right star induction for row vectors: if `y * M ≤ y`, then `y * matrixStar M ≤ y`. -/
theorem vec_matrixStar_le_of_le {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (y : Q → K) (hy : ∀ j, ∑ i, y i * M i j ≤ y j) (j : Q) :
    ∑ i, y i * matrixStar M i j ≤ y j := by
  unfold matrixStar
  let e := Fintype.equivFin Q
  let M' : Matrix (Fin (Fintype.card Q)) (Fin (Fintype.card Q)) K :=
    fun a b ↦ M (e.symm a) (e.symm b)
  let y' : Fin (Fintype.card Q) → K := fun a ↦ y (e.symm a)
  have hy' : ∀ b, ∑ a, y' a * M' a b ≤ y' b := by
    intro b
    have h := hy (e.symm b)
    rw [← Equiv.sum_comp e.symm] at h
    exact h
  have hres := (matrixStarFin_laws M').2.2.2 y' hy' (e j)
  rw [← Equiv.sum_comp e.symm]
  simpa [M', y', e] using hres

/-- Entrywise bound `M i j ≤ matrixStar M i j`. -/
theorem le_matrixStar {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (i j : Q) : M i j ≤ matrixStar M i j := by
  calc
    M i j = M i j * 1 := (mul_one _).symm
    _ ≤ M i j * matrixStar M j j := mul_le_mul_right (one_le_matrixStar M j) _
    _ ≤ ∑ k, M i k * matrixStar M k j :=
      le_sum_of_mem (f := fun k ↦ M i k * matrixStar M k j) (Finset.mem_univ j)
    _ ≤ matrixStar M i j := mul_matrixStar_le M i j

/-- Left star induction for rectangular matrices: if `B ≤ C` and `M * C ≤ C`, then
`matrixStar M * B ≤ C`. -/
theorem matrixStar_mul_le_of_le {Q R K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) {B C : Matrix Q R K}
    (hBC : ∀ i j, B i j ≤ C i j) (hMC : ∀ i j, (M * C) i j ≤ C i j) (i : Q) (j : R) :
    (matrixStar M * B) i j ≤ C i j := by
  calc
    (matrixStar M * B) i j ≤ (matrixStar M * C) i j := matrix_mul_le_right _ hBC i j
    _ = ∑ k, matrixStar M i k * C k j := rfl
    _ ≤ C i j := matrixStar_vec_le_of_le M (fun k ↦ C k j) (fun k ↦ hMC k j) i

/-- Right star induction for rectangular matrices: if `B ≤ C` and `C * M ≤ C`, then
`B * matrixStar M ≤ C`. -/
theorem mul_matrixStar_le_of_le {L Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) {B C : Matrix L Q K}
    (hBC : ∀ i j, B i j ≤ C i j) (hCM : ∀ i j, (C * M) i j ≤ C i j) (i : L) (j : Q) :
    (B * matrixStar M) i j ≤ C i j := by
  calc
    (B * matrixStar M) i j ≤ (C * matrixStar M) i j := matrix_mul_le_left hBC _ i j
    _ = ∑ k, C i k * matrixStar M k j := rfl
    _ ≤ C i j := vec_matrixStar_le_of_le M (fun k ↦ C i k) (fun k ↦ hCM i k) j

/-- Entrywise monotonicity of `matrixStar`. -/
theorem matrixStar_mono {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    {M₁ M₂ : Matrix Q Q K} (h : ∀ i j, M₁ i j ≤ M₂ i j) (i j : Q) :
    matrixStar M₁ i j ≤ matrixStar M₂ i j := by
  have h2 : ∀ k, ∑ r, M₁ k r * matrixStar M₂ r j ≤ matrixStar M₂ k j := fun k ↦
    le_trans (matrix_mul_le_left h (matrixStar M₂) k j) (mul_matrixStar_le M₂ k j)
  calc
    matrixStar M₁ i j = matrixStar M₁ i j * 1 := (mul_one _).symm
    _ ≤ matrixStar M₁ i j * matrixStar M₂ j j :=
        mul_le_mul_right (one_le_matrixStar M₂ j) _
    _ ≤ ∑ k, matrixStar M₁ i k * matrixStar M₂ k j :=
        le_sum_of_mem (f := fun k ↦ matrixStar M₁ i k * matrixStar M₂ k j) (Finset.mem_univ j)
    _ ≤ matrixStar M₂ i j := matrixStar_vec_le_of_le M₁ (fun k ↦ matrixStar M₂ k j) h2 i

/-- Idempotence of multiplication for `matrixStar`: `matrixStar M * matrixStar M = matrixStar M`. -/
theorem matrixStar_mul_matrixStar {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) : matrixStar M * matrixStar M = matrixStar M := by
  ext i j
  apply le_antisymm
  · exact matrixStar_vec_le_of_le M (fun k ↦ matrixStar M k j) (fun k ↦ mul_matrixStar_le M k j) i
  · calc
      matrixStar M i j = matrixStar M i j * 1 := (mul_one _).symm
      _ ≤ matrixStar M i j * matrixStar M j j :=
          mul_le_mul_right (one_le_matrixStar M j) _
      _ ≤ ∑ k, matrixStar M i k * matrixStar M k j :=
          le_sum_of_mem (f := fun k ↦ matrixStar M i k * matrixStar M k j) (Finset.mem_univ j)

/-- Left unrolling identity for `matrixStar`: `1 + M * matrixStar M = matrixStar M`. -/
theorem one_add_mul_matrixStar {Q K : Type*} [Fintype Q] [DecidableEq Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) : (1 : Matrix Q Q K) + M * matrixStar M = matrixStar M := by
  ext i j
  apply le_antisymm
  · simp only [Matrix.add_apply, Matrix.one_apply]
    apply add_le
    · by_cases hij : i = j
      · subst hij; simp [one_le_matrixStar]
      · simp [hij]
    · exact mul_matrixStar_le M i j
  · let C : Matrix Q Q K := (1 : Matrix Q Q K) + M * matrixStar M
    have h1 : ∀ k, (if k = j then (1 : K) else 0) ≤ C k j := by
      intro k
      simp only [C, Matrix.add_apply, Matrix.one_apply, add_eq_sup]
      exact le_sup_left
    have hMC : ∀ k, ∑ r, M k r * C r j ≤ C k j := by
      intro k
      have hC_le : ∀ r, C r j ≤ matrixStar M r j := fun r ↦ by
        simp only [C, Matrix.add_apply, Matrix.one_apply]
        apply add_le
        · by_cases hrj : r = j
          · subst hrj; simp [one_le_matrixStar]
          · simp [hrj]
        · exact mul_matrixStar_le M r j
      calc
        ∑ r, M k r * C r j ≤ ∑ r, M k r * matrixStar M r j :=
          sum_le_sum_idem Finset.univ fun r _ ↦ mul_le_mul_right (hC_le r) _
        _ ≤ C k j := by
          simp only [C, Matrix.add_apply, add_eq_sup]
          exact le_sup_right
    calc
      matrixStar M i j = ∑ k, matrixStar M i k * (if k = j then 1 else 0) := by
        simp
      _ ≤ ∑ k, matrixStar M i k * C k j :=
        sum_le_sum_idem Finset.univ fun k _ ↦ mul_le_mul_right (h1 k) _
      _ ≤ C i j := matrixStar_vec_le_of_le M (fun k ↦ C k j) hMC i

/-- Rectangular matrix bisimulation lemma (`main.tex:358`): if `A * X = X * B`, then
`matrixStar A * X = X * matrixStar B`. -/
theorem matrixStar_mul_eq_of_comm {Q₁ Q₂ K : Type*} [Fintype Q₁] [Fintype Q₂] [KleeneAlgebra K]
    {A : Matrix Q₁ Q₁ K} {B : Matrix Q₂ Q₂ K} {X : Matrix Q₁ Q₂ K}
    (h : A * X = X * B) : matrixStar A * X = X * matrixStar B := by
  ext i j
  apply le_antisymm
  · refine matrixStar_mul_le_of_le A ?_ ?_ i j
    · intro r s
      calc
        X r s = X r s * 1 := (mul_one _).symm
        _ ≤ X r s * matrixStar B s s := mul_le_mul_right (one_le_matrixStar B s) _
        _ ≤ ∑ k, X r k * matrixStar B k s :=
          le_sum_of_mem (f := fun k ↦ X r k * matrixStar B k s) (Finset.mem_univ s)
    · intro r s
      rw [← Matrix.mul_assoc, h, Matrix.mul_assoc]
      exact matrix_mul_le_right X (mul_matrixStar_le B) r s
  · refine mul_matrixStar_le_of_le B ?_ ?_ i j
    · intro r s
      calc
        X r s = 1 * X r s := (one_mul _).symm
        _ ≤ matrixStar A r r * X r s := mul_le_mul_left (one_le_matrixStar A r) _
        _ ≤ ∑ k, matrixStar A r k * X k s :=
          le_sum_of_mem (f := fun k ↦ matrixStar A r k * X k s) (Finset.mem_univ r)
    · intro r s
      rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc]
      exact matrix_mul_le_left (matrixStar_mul_le A) X r s

/-- Matrix denesting identity:
`matrixStar (M + E) = matrixStar (matrixStar E * M) * matrixStar E`. -/
theorem matrixStar_add_eq {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M E : Matrix Q Q K) :
    matrixStar (M + E) = matrixStar (matrixStar E * M) * matrixStar E := by
  classical
  let Es := matrixStar E
  let A := Es * M
  let As := matrixStar A
  let RHS := As * Es
  ext i j
  apply le_antisymm
  · have h1 : ∀ k, (if k = j then (1 : K) else 0) ≤ RHS k j := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        simp only [↓reduceIte, RHS, Matrix.mul_apply]
        calc
          (1 : K) = 1 * 1 := (mul_one 1).symm
          _ ≤ As k k * Es k k := mul_le_mul' (one_le_matrixStar A k) (one_le_matrixStar E k)
          _ ≤ ∑ r, As k r * Es r k :=
            le_sum_of_mem (f := fun r ↦ As k r * Es r k) (Finset.mem_univ k)
      · simp [hkj]
    have hMRHS : ∀ r s, (M * RHS) r s ≤ RHS r s := by
      intro r s
      have hM_le_A : ∀ p q, M p q ≤ A p q := fun p q ↦ by
        calc
          M p q = 1 * M p q := (one_mul _).symm
          _ ≤ Es p p * M p q := mul_le_mul_left (one_le_matrixStar E p) _
          _ ≤ ∑ k, Es p k * M k q :=
            le_sum_of_mem (f := fun k ↦ Es p k * M k q) (Finset.mem_univ p)
      calc
        (M * RHS) r s ≤ (A * RHS) r s := matrix_mul_le_left hM_le_A RHS r s
        _ = ((A * As) * Es) r s := by simp only [RHS, Matrix.mul_assoc]
        _ ≤ (As * Es) r s := matrix_mul_le_left (mul_matrixStar_le A) Es r s
    have hERHS : ∀ r s, (E * RHS) r s ≤ RHS r s := by
      intro r s
      have hAs : As = (1 : Matrix Q Q K) + A * As := (one_add_mul_matrixStar A).symm
      have hEA : ∀ p q, (E * A) p q ≤ A p q := fun p q ↦ by
        change (E * (Es * M)) p q ≤ (Es * M) p q
        rw [← Matrix.mul_assoc]
        exact matrix_mul_le_left (mul_matrixStar_le E) M p q
      calc
        (E * RHS) r s = (E * (((1 : Matrix Q Q K) + A * As) * Es)) r s := by
          simp only [RHS]; rw [← hAs]
        _ = (E * Es) r s + (((E * A) * As) * Es) r s := by
          simp only [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.add_apply,
            Matrix.mul_assoc]
        _ ≤ Es r s + ((A * As) * Es) r s :=
          add_le_add (mul_matrixStar_le E r s)
            (matrix_mul_le_left (fun p q ↦ matrix_mul_le_left hEA As p q) Es r s)
        _ ≤ RHS r s + RHS r s := by
          apply add_le_add
          · calc
              Es r s = 1 * Es r s := (one_mul _).symm
              _ ≤ As r r * Es r s := mul_le_mul_left (one_le_matrixStar A r) _
              _ ≤ ∑ k, As r k * Es k s :=
                le_sum_of_mem (f := fun k ↦ As r k * Es k s) (Finset.mem_univ r)
          · exact matrix_mul_le_left (mul_matrixStar_le A) Es r s
        _ = RHS r s := add_idem _
    have hstep : ∀ k, ∑ r, (M + E) k r * RHS r j ≤ RHS k j := by
      intro k
      have : ∑ r, (M + E) k r * RHS r j = (M * RHS) k j + (E * RHS) k j := by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.mul_apply]
      rw [this]
      exact add_le (hMRHS k j) (hERHS k j)
    calc
      matrixStar (M + E) i j = ∑ k, matrixStar (M + E) i k * (if k = j then 1 else 0) := by simp
      _ ≤ ∑ k, matrixStar (M + E) i k * RHS k j :=
        sum_le_sum_idem Finset.univ fun k _ ↦ mul_le_mul_right (h1 k) _
      _ ≤ RHS i j := matrixStar_vec_le_of_le (M + E) (fun k ↦ RHS k j) hstep i
  · let S := matrixStar (M + E)
    have hEs_le_S : ∀ r s, Es r s ≤ S r s :=
      matrixStar_mono fun r s ↦ by
        simp only [Matrix.add_apply, add_eq_sup]; exact le_sup_right
    have hM_le_S : ∀ r s, M r s ≤ S r s := fun r s ↦
      le_trans (by simp only [Matrix.add_apply, add_eq_sup]; exact le_sup_left)
        (le_matrixStar (M + E) r s)
    have hA_le_S : ∀ r s, A r s ≤ S r s := fun r s ↦ by
      calc
        A r s = (Es * M) r s := rfl
        _ ≤ (S * S) r s :=
          le_trans (matrix_mul_le_left hEs_le_S M r s) (matrix_mul_le_right S hM_le_S r s)
        _ = S r s := by rw [matrixStar_mul_matrixStar]
    have hAs_le_S : ∀ r s, As r s ≤ S r s := by
      intro r s
      have hstep : ∀ k, ∑ l, A k l * S l s ≤ S k s := fun k ↦ by
        calc
          ∑ l, A k l * S l s ≤ (S * S) k s := matrix_mul_le_left hA_le_S S k s
          _ = S k s := by rw [matrixStar_mul_matrixStar]
      calc
        As r s = As r s * 1 := (mul_one _).symm
        _ ≤ As r s * S s s := mul_le_mul_right (one_le_matrixStar (M + E) s) _
        _ ≤ ∑ k, As r k * S k s :=
          le_sum_of_mem (f := fun k ↦ As r k * S k s) (Finset.mem_univ s)
        _ ≤ S r s := matrixStar_vec_le_of_le A (fun k ↦ S k s) hstep r
    calc
      RHS i j = (As * Es) i j := rfl
      _ ≤ (S * S) i j :=
        le_trans (matrix_mul_le_left hAs_le_S Es i j) (matrix_mul_le_right S hEs_le_S i j)
      _ = S i j := by rw [matrixStar_mul_matrixStar]

/-! ## Conway–Kozen least solution theorem (`main.tex:345-353`) -/

/-- The canonical least solution `x q = ∑ r, (A* )_{q,r} * d_r` to a finite linear system
`x = d + A * x` in a Kleene algebra (`main.tex:353`). -/
noncomputable def linearSystemSol {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (A : Matrix Q Q K) (d : Q → K) (q : Q) : K :=
  ∑ r, matrixStar A q r * d r

/-- Unfolding equation for `linearSystemSol`. -/
theorem linearSystemSol_eq {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (A : Matrix Q Q K) (d : Q → K) (q : Q) :
    linearSystemSol A d q = ∑ r, matrixStar A q r * d r := by rfl

/-- Left star induction directly for `matrixStar A ≤ R`: if `1 ≤ R i i` and `A * R ≤ R`,
then `matrixStar A ≤ R` entrywise. -/
theorem matrixStar_le_of_mul_le_right {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (A R : Matrix Q Q K) (hone : ∀ i, 1 ≤ R i i)
    (hstep : ∀ i j, (A * R) i j ≤ R i j) (i j : Q) :
    matrixStar A i j ≤ R i j := by
  classical
  have h := matrixStar_mul_le_of_le A (B := (1 : Matrix Q Q K)) (C := R)
    (fun r s ↦ by
      by_cases hrs : r = s
      · subst hrs; simpa [Matrix.one_apply] using hone r
      · simp [hrs])
    hstep i j
  simpa [Matrix.mul_one] using h

/-- `matrixStar M * matrixStar M ≤ matrixStar M` entrywise. -/
theorem matrixStar_mul_matrixStar_le {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (M : Matrix Q Q K) (i j : Q) :
    (matrixStar M * matrixStar M) i j ≤ matrixStar M i j := by
  rw [matrixStar_mul_matrixStar]

/-- Conway–Kozen least solution theorem (`main.tex:353`): for every finite linear system
`x_q = d_q + ∑_r A_{q,r} * x_r` in a `KleeneAlgebra`, `linearSystemSol A d` is a solution and is
pointwise `≤` every pre-solution `y` satisfying `d_q + ∑_r A_{q,r} * y_r ≤ y_q`. -/
theorem linearSystem_leastSolution {Q K : Type*} [Fintype Q] [KleeneAlgebra K]
    (A : Matrix Q Q K) (d : Q → K) :
    (∀ q, d q + ∑ r, A q r * linearSystemSol A d r = linearSystemSol A d q) ∧
    (∀ y : Q → K, (∀ q, d q + ∑ r, A q r * y r ≤ y q) →
      ∀ q, linearSystemSol A d q ≤ y q) := by
  classical
  refine ⟨?_, ?_⟩
  · intro q
    apply le_antisymm
    · apply add_le
      · calc
          d q = 1 * d q := (one_mul _).symm
          _ ≤ matrixStar A q q * d q := mul_le_mul_left (one_le_matrixStar A q) _
          _ ≤ ∑ r, matrixStar A q r * d r :=
            le_sum_of_mem (f := fun r ↦ matrixStar A q r * d r) (Finset.mem_univ q)
      · calc
          ∑ r, A q r * (∑ s, matrixStar A r s * d s)
            = ∑ s, (∑ r, A q r * matrixStar A r s) * d s := by
              simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
          _ ≤ ∑ s, matrixStar A q s * d s :=
            sum_le_sum_idem Finset.univ fun s _ ↦ mul_le_mul_left (mul_matrixStar_le A q s) (d s)
    · have hunroll := congrFun (congrFun (one_add_mul_matrixStar A) q)
      apply le_of_eq
      calc
        linearSystemSol A d q = ∑ s, ((1 : Matrix Q Q K) + A * matrixStar A) q s * d s := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [hunroll s]
        _ = d q + ∑ s, (∑ r, A q r * matrixStar A r s) * d s := by
          simp only [Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, add_mul,
            Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
        _ = d q + ∑ r, A q r * linearSystemSol A d r := by
          congr 1
          simp only [linearSystemSol, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
  · intro y hy q
    have hd : ∀ r, d r ≤ y r := fun r ↦
      le_trans (by rw [add_eq_sup]; exact le_sup_left) (hy r)
    have hAy : ∀ r, ∑ s, A r s * y s ≤ y r := fun r ↦
      le_trans (by rw [add_eq_sup]; exact le_sup_right) (hy r)
    calc
      linearSystemSol A d q = ∑ r, matrixStar A q r * d r := rfl
      _ ≤ ∑ r, matrixStar A q r * y r :=
        sum_le_sum_idem Finset.univ fun r _ ↦ mul_le_mul_right (hd r) _
      _ ≤ y q := matrixStar_vec_le_of_le A y hAy q

/-- Least solution of the 2-variable KAT equation system of Figure 2 (`main.tex:348-350`):
`x₀ = α · p₂ · x₁ + β · p₁ · x₀` and `x₁ = α · p₂ · x₀ + β`. -/
theorem exampleAutomaton_system_leastSolution {T : Type u} {A : Type v}
    (α β : BExp T) (p₁ p₂ : A) :
    ∃ x : Fin 2 → KATQuot T A,
      (KATQuot.ofTest α * KATQuot.ofAct p₂ * x 1 +
          KATQuot.ofTest β * KATQuot.ofAct p₁ * x 0 = x 0 ∧
        KATQuot.ofTest α * KATQuot.ofAct p₂ * x 0 + KATQuot.ofTest β = x 1) ∧
      (∀ y : Fin 2 → KATQuot T A,
        KATQuot.ofTest α * KATQuot.ofAct p₂ * y 1 +
            KATQuot.ofTest β * KATQuot.ofAct p₁ * y 0 ≤ y 0 →
        KATQuot.ofTest α * KATQuot.ofAct p₂ * y 0 + KATQuot.ofTest β ≤ y 1 →
        ∀ i, x i ≤ y i) := by
  let a : KATQuot T A := KATQuot.ofTest α
  let b : KATQuot T A := KATQuot.ofTest β
  let m₁ : KATQuot T A := KATQuot.ofAct p₁
  let m₂ : KATQuot T A := KATQuot.ofAct p₂
  let M : Matrix (Fin 2) (Fin 2) (KATQuot T A) :=
    fun i j ↦
      if i = 0 ∧ j = 0 then b * m₁
      else if i = 0 ∧ j = 1 then a * m₂
      else if i = 1 ∧ j = 0 then a * m₂
      else 0
  let d : Fin 2 → KATQuot T A := fun i ↦ if i = 1 then b else 0
  obtain ⟨hsol, hleast⟩ := linearSystem_leastSolution M d
  refine ⟨linearSystemSol M d, ⟨?_, ?_⟩, ?_⟩
  · have h0 := hsol 0
    rw [Fin.sum_univ_two] at h0
    have hM00 : M 0 0 = b * m₁ := rfl
    have hM01 : M 0 1 = a * m₂ := rfl
    have hd0 : d 0 = 0 := rfl
    rw [hd0, hM00, hM01, zero_add, add_comm] at h0
    exact h0
  · have h1 := hsol 1
    rw [Fin.sum_univ_two] at h1
    have hM10 : M 1 0 = a * m₂ := rfl
    have hM11 : M 1 1 = 0 := rfl
    have hd1 : d 1 = b := rfl
    rw [hd1, hM10, hM11, zero_mul, add_zero, add_comm] at h1
    exact h1
  · intro y hy0 hy1
    refine hleast y fun i ↦ ?_
    fin_cases i
    · change d 0 + ∑ j : Fin 2, M 0 j * y j ≤ y 0
      rw [Fin.sum_univ_two]
      have hM00 : M 0 0 = b * m₁ := rfl
      have hM01 : M 0 1 = a * m₂ := rfl
      have hd0 : d 0 = 0 := rfl
      rw [hd0, hM00, hM01, zero_add, add_comm]
      exact hy0
    · change d 1 + ∑ j : Fin 2, M 1 j * y j ≤ y 1
      rw [Fin.sum_univ_two]
      have hM10 : M 1 0 = a * m₂ := rfl
      have hM11 : M 1 1 = 0 := rfl
      have hd1 : d 1 = b := rfl
      rw [hd1, hM10, hM11, zero_mul, add_zero, add_comm]
      exact hy1

/-! ## Homomorphism preservation of `matrixStar` -/

private theorem map_finset_sum {ι K₁ K₂ : Type*} [KleeneAlgebra K₁] [KleeneAlgebra K₂]
    (φ : K₁ → K₂) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (s : Finset ι) (f : ι → K₁) :
    φ (∑ k ∈ s, f k) = ∑ k ∈ s, φ (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

private theorem matrixStarFin_map {K₁ K₂ : Type*} [KleeneAlgebra K₁] [KleeneAlgebra K₂]
    (φ : K₁ → K₂) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hstar : ∀ x, φ (x∗) = (φ x)∗) :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) K₁) (i j : Fin n),
      φ (matrixStarFin M i j) = matrixStarFin (fun r s ↦ φ (M r s)) i j
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, M, i, j => by
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) K₂ := fun r s ↦ φ (M r s)
    have ihD : ∀ r s : Fin n,
        φ (matrixStarFin (fun p q ↦ M p.succ q.succ) r s) =
          matrixStarFin (fun p q ↦ M₂ p.succ q.succ) r s :=
      fun r s ↦ matrixStarFin_map φ h0 hadd hmul hstar (fun p q ↦ M p.succ q.succ) r s
    have h00 : φ (matrixStarFin M 0 0) = matrixStarFin M₂ 0 0 := by
      rw [matrixStarFin_zero_zero M, matrixStarFin_zero_zero M₂, hstar, hadd,
        map_finset_sum φ h0 hadd]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmul, map_finset_sum φ h0 hadd]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hmul, ihD]
    change φ (matrixStarFin M i j) = matrixStarFin M₂ i j
    refine Fin.cases ?_ ?_ i
    · refine Fin.cases h00 ?_ j
      intro j'
      rw [matrixStarFin_zero_succ M, matrixStarFin_zero_succ M₂, hmul, h00,
        map_finset_sum φ h0 hadd]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hmul, ihD]
    · intro i'
      refine Fin.cases ?_ ?_ j
      · rw [matrixStarFin_succ_zero M, matrixStarFin_succ_zero M₂, hmul, h00,
          map_finset_sum φ h0 hadd]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hmul, ihD]
      · intro j'
        rw [matrixStarFin_succ_succ M, matrixStarFin_succ_succ M₂, hadd, ihD, hmul, hmul, h00,
          map_finset_sum φ h0 hadd, map_finset_sum φ h0 hadd]
        have h1 : (∑ k : Fin n, φ (matrixStarFin (fun p q ↦ M p.succ q.succ) i' k * M k.succ 0)) =
            ∑ k : Fin n, matrixStarFin (fun p q ↦ M₂ p.succ q.succ) i' k * M₂ k.succ 0 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hmul, ihD]
        have h2 : (∑ k : Fin n, φ (M 0 k.succ * matrixStarFin (fun p q ↦ M p.succ q.succ) k j')) =
            ∑ k : Fin n, M₂ 0 k.succ * matrixStarFin (fun p q ↦ M₂ p.succ q.succ) k j' :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hmul, ihD]
        rw [h1, h2]

/-- Any Kleene algebra homomorphism preserves `matrixStar` entrywise. -/
theorem matrixStar_map {Q K₁ K₂ : Type*} [Fintype Q] [KleeneAlgebra K₁] [KleeneAlgebra K₂]
    (φ : K₁ → K₂) (h0 : φ 0 = 0) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hmul : ∀ x y, φ (x * y) = φ x * φ y) (hstar : ∀ x, φ (x∗) = (φ x)∗)
    (M : Matrix Q Q K₁) (i j : Q) :
    φ (matrixStar M i j) = matrixStar (fun r s ↦ φ (M r s)) i j := by
  unfold matrixStar
  exact matrixStarFin_map φ h0 hadd hmul hstar _ _ _

/-- Wrapper type equipping guarded languages `GuardedLang T A` with a Mathlib `KleeneAlgebra`
instance (avoiding any orphan global instance on `Set`). -/
@[ext]
structure GuardedLangAlg (T : Type u) (A : Type v) where
  /-- The underlying guarded language. -/
  carrier : GuardedLang T A

/-- `GuardedLangAlg T A` forms a Mathlib `KleeneAlgebra` under union, fusion product, and
`fusionStar`. -/
instance instKleeneAlgebraGuardedLangAlg {T : Type u} {A : Type v} :
    KleeneAlgebra (GuardedLangAlg T A) :=
  let addFn : GuardedLangAlg T A → GuardedLangAlg T A → GuardedLangAlg T A :=
    fun L₁ L₂ ↦ ⟨L₁.carrier ∪ L₂.carrier⟩
  let mulFn : GuardedLangAlg T A → GuardedLangAlg T A → GuardedLangAlg T A :=
    fun L₁ L₂ ↦ ⟨fusion L₁.carrier L₂.carrier⟩
  let kstarFn : GuardedLangAlg T A → GuardedLangAlg T A :=
    fun L ↦ ⟨fusionStar L.carrier⟩
  let instSR : Semiring (GuardedLangAlg T A) :=
    { add := addFn
      add_assoc := fun a b c ↦ GuardedLangAlg.ext (Set.union_assoc _ _ _)
      zero := ⟨∅⟩
      zero_add := fun a ↦ GuardedLangAlg.ext (Set.empty_union _)
      add_zero := fun a ↦ GuardedLangAlg.ext (Set.union_empty _)
      nsmul := @nsmulRec (GuardedLangAlg T A) ⟨⟨∅⟩⟩ ⟨addFn⟩
      add_comm := fun a b ↦ GuardedLangAlg.ext (Set.union_comm _ _)
      mul := mulFn
      left_distrib := fun a b c ↦ GuardedLangAlg.ext (fusion_union_right _ _ _)
      right_distrib := fun a b c ↦ GuardedLangAlg.ext (fusion_union_left _ _ _)
      zero_mul := fun a ↦ GuardedLangAlg.ext (fusion_empty_left _)
      mul_zero := fun a ↦ GuardedLangAlg.ext (fusion_empty_right _)
      mul_assoc := fun a b c ↦ GuardedLangAlg.ext (fusion_assoc _ _ _)
      one := ⟨guardLangOne⟩
      one_mul := fun a ↦ GuardedLangAlg.ext (fusion_one_left _)
      mul_one := fun a ↦ GuardedLangAlg.ext (fusion_one_right _) }
  let instIS : IdemSemiring (GuardedLangAlg T A) :=
    @IdemSemiring.ofSemiring (GuardedLangAlg T A) instSR fun a ↦
      GuardedLangAlg.ext (Set.union_self _)
  { toIdemSemiring := instIS
    kstar := kstarFn
    one_le_kstar := fun a ↦ GuardedLangAlg.ext <| Set.union_eq_right.mpr fun w hw ↦
      mem_fusionStar.mpr ⟨0, by rw [fusionPow_zero]; exact hw⟩
    mul_kstar_le_kstar := fun a ↦ GuardedLangAlg.ext <| Set.union_eq_right.mpr fun w hw ↦ by
      change w ∈ fusion a.carrier (fusionStar a.carrier) at hw
      change w ∈ fusionStar a.carrier
      rw [← guardLangOne_union_fusion_star]
      exact Or.inr hw
    kstar_mul_le_kstar := fun a ↦ GuardedLangAlg.ext <| Set.union_eq_right.mpr fun w hw ↦ by
      change w ∈ fusion (fusionStar a.carrier) a.carrier at hw
      change w ∈ fusionStar a.carrier
      rw [← guardLangOne_union_star_fusion]
      exact Or.inr hw
    mul_kstar_le_self := fun a b h ↦ by
      have hsub : fusion b.carrier a.carrier ⊆ b.carrier :=
        Set.union_eq_right.mp (congrArg GuardedLangAlg.carrier h)
      apply GuardedLangAlg.ext
      apply Set.union_eq_right.mpr
      change fusion b.carrier (fusionStar a.carrier) ⊆ b.carrier
      rw [fusionStar_eq_iUnion, fusion_iUnion_right]
      intro w hw
      rw [Set.mem_iUnion] at hw
      rcases hw with ⟨n, hn⟩
      induction n generalizing w with
      | zero =>
        rw [fusionPow_zero, fusion_one_right] at hn
        exact hn
      | succ n ih =>
        rw [fusionPow_succ, ← fusion_assoc, mem_fusion] at hn
        rcases hn with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
        exact hsub (mem_fusion.mpr ⟨w₁, ih hw₁, w₂, hw₂, hlast, rfl⟩)
    kstar_mul_le_self := fun a b h ↦ by
      have hsub : fusion a.carrier b.carrier ⊆ b.carrier :=
        Set.union_eq_right.mp (congrArg GuardedLangAlg.carrier h)
      apply GuardedLangAlg.ext
      apply Set.union_eq_right.mpr
      change fusion (fusionStar a.carrier) b.carrier ⊆ b.carrier
      rw [fusionStar_eq_iUnion, fusion_iUnion_left]
      intro w hw
      rw [Set.mem_iUnion] at hw
      rcases hw with ⟨n, hn⟩
      induction n generalizing w with
      | zero =>
        rw [fusionPow_zero, fusion_one_left] at hn
        exact hn
      | succ n ih =>
        rw [← fusionPow_comm, fusion_assoc, mem_fusion] at hn
        rcases hn with ⟨w₁, hw₁, w₂, hw₂, hlast, rfl⟩
        exact hsub (mem_fusion.mpr ⟨w₁, hw₁, w₂, ih hw₂, hlast, rfl⟩) }

/-- Order in `GuardedLangAlg T A` coincides with language inclusion. -/
theorem GuardedLangAlg.le_iff {T : Type u} {A : Type v} {L₁ L₂ : GuardedLangAlg T A} :
    L₁ ≤ L₂ ↔ L₁.carrier ⊆ L₂.carrier := by
  change L₁ + L₂ = L₂ ↔ _
  constructor
  · intro h
    exact Set.union_eq_right.mp (congrArg GuardedLangAlg.carrier h)
  · intro h
    exact GuardedLangAlg.ext (Set.union_eq_right.mpr h)

@[simp] theorem GuardedLangAlg.carrier_zero {T : Type u} {A : Type v} :
    (0 : GuardedLangAlg T A).carrier = ∅ := by rfl

@[simp] theorem GuardedLangAlg.carrier_one {T : Type u} {A : Type v} :
    (1 : GuardedLangAlg T A).carrier = guardLangOne := by rfl

@[simp] theorem GuardedLangAlg.carrier_add {T : Type u} {A : Type v}
    (L₁ L₂ : GuardedLangAlg T A) :
    (L₁ + L₂).carrier = L₁.carrier ∪ L₂.carrier := by rfl

@[simp] theorem GuardedLangAlg.carrier_mul {T : Type u} {A : Type v}
    (L₁ L₂ : GuardedLangAlg T A) :
    (L₁ * L₂).carrier = fusion L₁.carrier L₂.carrier := by rfl

@[simp] theorem GuardedLangAlg.carrier_kstar {T : Type u} {A : Type v}
    (L : GuardedLangAlg T A) :
    (L∗).carrier = fusionStar L.carrier := by rfl

end Papers.arxiv_2507_07480
