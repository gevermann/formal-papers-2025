module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew A Lane, Dan E Browne, "Ordering
   Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas",
   arXiv:2505.04240, https://arxiv.org/abs/2505.04240. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Second-Order Suzuki Product Formulas

Core algebraic and combinatorial definitions for Matthew A Lane and Dan E Browne,
*Ordering Matters: Structure, Accuracy and Gate Cost in Second-Order Suzuki Product Formulas*
(`arXiv:2505.04240`), covering Sections 1–2 (`main.tex`, lines 35–206).

## Main definitions

* `Papers.arxiv_2505_04240.comm`: ring commutator `[A, B] = A * B - B * A`.
* `Papers.arxiv_2505_04240.timeEvol`: unitary time-evolution operator `exp (-i t H)`.
* `Papers.arxiv_2505_04240.lieTrotterStep₂`, `lieTrotterStep`: first-order Lie–Trotter product
  formulas (`eq:lie-trotter`, `main.tex:46-50`).
* `Papers.arxiv_2505_04240.strangStep`, `suzukiS2`: symmetric Strang splitting and standard
  `m`-term second-order Suzuki formula (`eq:simple_suzuki`, `eq:suzuki_step`, `main.tex:62-71`).
* `Papers.arxiv_2505_04240.suzukiWeight`, `suzukiHigherOrder`: higher-order Suzuki reweighting
  factors `p_k` and recursion `S_{2k}` (`eq:suzuki_recursion`, `eq:suzuki_weights`,
  `main.tex:79-86`).
* `Papers.arxiv_2505_04240.StepKind`, `SuzukiTree`: recursive family of shallow/wide
  second-order Suzuki decompositions (`main.tex:112-153`).
* `Papers.arxiv_2505_04240.localCommutatorBound`, `shallowLocalBound`, `wideLocalBound`:
  local commutator error functional from `eq:step_error` (`main.tex:158-163`).
-/

public section

namespace Papers.arxiv_2505_04240

open NormedSpace

/-! ### Commutators and Unitary Time Evolution -/

/-- The associative ring commutator `[A, B] = A * B - B * A`. -/
def comm {𝔸 : Type*} [Ring 𝔸] (A B : 𝔸) : 𝔸 :=
  A * B - B * A

section Commutator

variable {𝔸 : Type*} [Ring 𝔸]

/-- Explicit expansion of `comm A B`. -/
theorem comm_eq (A B : 𝔸) : comm A B = A * B - B * A := by
  rfl

@[simp]
theorem comm_self (A : 𝔸) : comm A A = 0 :=
  sub_self (A * A)

theorem comm_antisymm (A B : 𝔸) : comm A B = -comm B A := by
  simp only [comm, neg_sub]

@[simp]
theorem comm_zero_left (B : 𝔸) : comm 0 B = 0 := by
  simp only [comm, zero_mul, mul_zero, sub_self]

@[simp]
theorem comm_zero_right (A : 𝔸) : comm A 0 = 0 := by
  simp only [comm, mul_zero, zero_mul, sub_self]

theorem comm_add_left (A B C : 𝔸) : comm (A + B) C = comm A C + comm B C := by
  simp only [comm, add_mul, mul_add]
  abel

theorem comm_add_right (A B C : 𝔸) : comm A (B + C) = comm A B + comm A C := by
  simp only [comm, mul_add, add_mul]
  abel

theorem comm_neg_left (A B : 𝔸) : comm (-A) B = -comm A B := by
  simp only [comm, neg_mul, mul_neg, neg_sub, sub_neg_eq_add]
  abel

theorem comm_neg_right (A B : 𝔸) : comm A (-B) = -comm A B := by
  simp only [comm, mul_neg, neg_mul, neg_sub, sub_neg_eq_add]
  abel

theorem comm_smul_left {R : Type*} [CommRing R] [Algebra R 𝔸] (c : R) (A B : 𝔸) :
    comm (c • A) B = c • comm A B := by
  simp only [comm, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem comm_smul_right {R : Type*} [CommRing R] [Algebra R 𝔸] (c : R) (A B : 𝔸) :
    comm A (c • B) = c • comm A B := by
  simp only [comm, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem comm_eq_zero_iff (A B : 𝔸) : comm A B = 0 ↔ Commute A B := by
  simp only [comm, sub_eq_zero, Commute, SemiconjBy]

theorem comm_nested_swap_left (A B : 𝔸) : comm A (comm B A) = -comm A (comm A B) := by
  rw [comm_antisymm B A, comm_neg_right]

theorem comm_nested_swap_right (A B : 𝔸) : comm B (comm B A) = -comm B (comm A B) := by
  rw [comm_antisymm B A, comm_neg_right]

end Commutator

section TimeEvol

variable {𝔸 : Type*} [CStarAlgebra 𝔸]

/-- Quantum time-evolution operator `U(t) = exp (-i t H)` for a Hamiltonian `H` at time `t`. -/
noncomputable def timeEvol (H : 𝔸) (t : ℝ) : 𝔸 :=
  exp ((-Complex.I * (t : ℂ)) • H)

/-- Unfolding identity for `timeEvol`. -/
theorem timeEvol_eq (H : 𝔸) (t : ℝ) : timeEvol H t = exp ((-Complex.I * (t : ℂ)) • H) := by
  rfl

@[simp]
theorem timeEvol_zero (H : 𝔸) : timeEvol H 0 = 1 := by
  simp only [timeEvol, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero]

theorem timeEvol_add (H : 𝔸) (s t : ℝ) :
    timeEvol H (s + t) = timeEvol H s * timeEvol H t := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  simp only [timeEvol]
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • H) ((-Complex.I * (t : ℂ)) • H) :=
    (Commute.refl H).smul_left _ |>.smul_right _
  rw [← exp_add_of_commute hcomm, ← add_smul, Complex.ofReal_add, mul_add]

theorem timeEvol_mul_neg (H : 𝔸) (t : ℝ) : timeEvol H t * timeEvol H (-t) = 1 := by
  rw [← timeEvol_add, add_neg_cancel, timeEvol_zero]

theorem timeEvol_neg_mul (H : 𝔸) (t : ℝ) : timeEvol H (-t) * timeEvol H t = 1 := by
  rw [← timeEvol_add, neg_add_cancel, timeEvol_zero]

/-- If `H` is self-adjoint (Hermitian), then `(-i t) • H` is skew-adjoint. -/
theorem neg_I_mul_real_smul_mem_skewAdjoint {H : 𝔸} (hH : IsSelfAdjoint H) (t : ℝ) :
    ((-Complex.I * (t : ℂ)) • H) ∈ skewAdjoint 𝔸 := by
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq]
  simp only [star_mul', Complex.star_def, star_neg, Complex.conj_I, neg_neg,
    Complex.conj_ofReal, neg_smul, neg_mul]

/-- Unitarity of time evolution `exp (-i t H)` for any self-adjoint Hamiltonian `H`
(`main.tex:42`). -/
theorem timeEvol_mem_unitary {H : 𝔸} (hH : IsSelfAdjoint H) (t : ℝ) :
    timeEvol H t ∈ unitary 𝔸 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  exact exp_mem_unitary_of_mem_skewAdjoint (neg_I_mul_real_smul_mem_skewAdjoint hH t)

theorem star_timeEvol {H : 𝔸} (hH : IsSelfAdjoint H) (t : ℝ) :
    star (timeEvol H t) = timeEvol H (-t) := by
  have hu : timeEvol H t ∈ unitary 𝔸 := timeEvol_mem_unitary hH t
  have h1 : star (timeEvol H t) * timeEvol H t = 1 := hu.1
  calc
    star (timeEvol H t) = star (timeEvol H t) * (timeEvol H t * timeEvol H (-t)) := by
      rw [timeEvol_mul_neg, mul_one]
    _ = (star (timeEvol H t) * timeEvol H t) * timeEvol H (-t) := by rw [mul_assoc]
    _ = timeEvol H (-t) := by rw [h1, one_mul]

theorem timeEvol_pow (H : 𝔸) (t : ℝ) (r : ℕ) :
    timeEvol H t ^ r = timeEvol H (r * t) := by
  induction r with
  | zero => simp [timeEvol_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← timeEvol_add]
    congr 1
    push_cast
    ring

end TimeEvol

/-! ### Standard Product Formulas and Higher-Order Suzuki Recursion (Section 1) -/

section ProductFormulas

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- Two-term first-order Lie–Trotter step `exp (λ A) * exp (λ B)` (`eq:lie-trotter`,
`main.tex:46-48`). -/
noncomputable def lieTrotterStep₂ (A B : 𝔸) (lam : ℂ) : 𝔸 :=
  exp (lam • A) * exp (lam • B)

theorem lieTrotterStep₂_eq (A B : 𝔸) (lam : ℂ) :
    lieTrotterStep₂ A B lam = exp (lam • A) * exp (lam • B) := by
  rfl

@[simp]
theorem lieTrotterStep₂_zero (A B : 𝔸) : lieTrotterStep₂ A B 0 = 1 := by
  simp only [lieTrotterStep₂, zero_smul, exp_zero, mul_one]

/-- Multi-term first-order Lie–Trotter step `∏_{j=1}^m exp (λ H_j)` (`main.tex:50`). -/
noncomputable def lieTrotterStep (terms : List 𝔸) (lam : ℂ) : 𝔸 :=
  (terms.map fun H ↦ exp (lam • H)).prod

@[simp]
theorem lieTrotterStep_nil (lam : ℂ) : lieTrotterStep ([] : List 𝔸) lam = 1 := by
  rfl

@[simp]
theorem lieTrotterStep_cons (H : 𝔸) (terms : List 𝔸) (lam : ℂ) :
    lieTrotterStep (H :: terms) lam = exp (lam • H) * lieTrotterStep terms lam := by
  rfl

@[simp]
theorem lieTrotterStep_zero (terms : List 𝔸) : lieTrotterStep terms 0 = 1 := by
  induction terms with
  | nil => rfl
  | cons H ts ih => simp only [lieTrotterStep_cons, zero_smul, exp_zero, one_mul, ih]

/-- Two-term symmetric Strang splitting / simple second-order Suzuki step
`exp ((λ / 2) A) * exp (λ B) * exp ((λ / 2) A)` (`eq:simple_suzuki`, `main.tex:62-64`). -/
noncomputable def strangStep (A B : 𝔸) (lam : ℂ) : 𝔸 :=
  exp ((lam / 2) • A) * exp (lam • B) * exp ((lam / 2) • A)

theorem strangStep_eq (A B : 𝔸) (lam : ℂ) :
    strangStep A B lam = exp ((lam / 2) • A) * exp (lam • B) * exp ((lam / 2) • A) := by
  rfl

@[simp]
theorem strangStep_zero (A B : 𝔸) : strangStep A B 0 = 1 := by
  simp only [strangStep, zero_div, zero_smul, exp_zero, mul_one]

/-- Time-reversal symmetry of two-term Strang splitting: `S(λ) * S(-λ) = 1`. -/
theorem strangStep_mul_neg [CompleteSpace 𝔸] (A B : 𝔸) (lam : ℂ) :
    strangStep A B lam * strangStep A B (-lam) = 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hA : exp ((lam / 2) • A) * exp ((-(lam / 2)) • A) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  have hB : exp (lam • B) * exp ((-lam) • B) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl B).smul_left _ |>.smul_right _),
      ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  simp only [strangStep, neg_div]
  calc
    exp ((lam / 2) • A) * exp (lam • B) * exp ((lam / 2) • A) *
        (exp (-(lam / 2) • A) * exp ((-lam) • B) * exp (-(lam / 2) • A))
      = exp ((lam / 2) • A) * exp (lam • B) *
          (exp ((lam / 2) • A) * exp (-(lam / 2) • A)) *
          (exp ((-lam) • B) * exp (-(lam / 2) • A)) := by
            simp only [mul_assoc]
    _ = exp ((lam / 2) • A) * (exp (lam • B) * exp ((-lam) • B)) *
          exp (-(lam / 2) • A) := by
            rw [hA, mul_one]
            simp only [mul_assoc]
    _ = exp ((lam / 2) • A) * exp (-(lam / 2) • A) := by
            rw [hB, mul_one]
    _ = 1 := hA

/-- Standard `m`-term second-order Suzuki decomposition `S_2(λ)` (`eq:suzuki_step`,
`main.tex:68-71`):
`(∏_{j=1}^m exp ((λ / 2) H_j)) * (∏_{j=m}^1 exp ((λ / 2) H_j))`. -/
noncomputable def suzukiS2 (terms : List 𝔸) (lam : ℂ) : 𝔸 :=
  (terms.map fun H ↦ exp ((lam / 2) • H)).prod *
    (terms.reverse.map fun H ↦ exp ((lam / 2) • H)).prod

theorem suzukiS2_eq (terms : List 𝔸) (lam : ℂ) :
    suzukiS2 terms lam =
      (terms.map fun H ↦ exp ((lam / 2) • H)).prod *
        (terms.reverse.map fun H ↦ exp ((lam / 2) • H)).prod := by
  rfl

@[simp]
theorem suzukiS2_nil (lam : ℂ) : suzukiS2 ([] : List 𝔸) lam = 1 := by
  simp only [suzukiS2, List.reverse_nil, List.map_nil, List.prod_nil, mul_one]

@[simp]
theorem suzukiS2_singleton [CompleteSpace 𝔸] (H : 𝔸) (lam : ℂ) :
    suzukiS2 [H] lam = exp (lam • H) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  simp only [suzukiS2, List.reverse_singleton, List.map_singleton, List.prod_singleton]
  rw [← exp_add_of_commute ((Commute.refl H).smul_left _ |>.smul_right _),
    ← add_smul, add_halves]

theorem suzukiS2_cons (H : 𝔸) (terms : List 𝔸) (lam : ℂ) :
    suzukiS2 (H :: terms) lam =
      exp ((lam / 2) • H) * suzukiS2 terms lam * exp ((lam / 2) • H) := by
  simp only [suzukiS2, List.map_cons, List.prod_cons, List.reverse_cons,
    List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, mul_assoc]

@[simp]
theorem suzukiS2_zero (terms : List 𝔸) : suzukiS2 terms 0 = 1 := by
  induction terms with
  | nil => exact suzukiS2_nil 0
  | cons H ts ih => simp only [suzukiS2_cons, zero_div, zero_smul, exp_zero, ih, mul_one]

end ProductFormulas

/-- Suzuki reweighting factor `p_k = (4 - 4^{1/(2k - 1)})^{-1}` (`eq:suzuki_weights`,
`main.tex:84-86`), defined for `k ≥ 2`. -/
noncomputable def suzukiWeight (k : ℕ) : ℝ :=
  (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))⁻¹

theorem suzukiWeight_eq (k : ℕ) :
    suzukiWeight k = (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) - 1)))⁻¹ := by
  rfl

/-- Higher-order Suzuki product formula `S_{2k}(λ)` generated recursively from a base
second-order formula `S₂` (`eq:suzuki_recursion`, `main.tex:79-83`).
For `k = 1`, `suzukiHigherOrder S₂ 1 = S₂`; for `k ≥ 2`,
`S_{2k}(λ) = S_{2k-2}(p_k λ)^2 * S_{2k-2}((1 - 4 p_k) λ) * S_{2k-2}(p_k λ)^2`. -/
noncomputable def suzukiHigherOrder {𝔸 : Type*} [Monoid 𝔸] (S₂ : ℂ → 𝔸) : ℕ → ℂ → 𝔸
  | 0, _ => 1
  | 1, lam => S₂ lam
  | k + 2, lam =>
    let p : ℂ := (suzukiWeight (k + 2) : ℂ)
    let prev := suzukiHigherOrder S₂ (k + 1)
    prev (p * lam) ^ 2 * prev ((1 - 4 * p) * lam) * prev (p * lam) ^ 2

@[simp]
theorem suzukiHigherOrder_zero {𝔸 : Type*} [Monoid 𝔸] (S₂ : ℂ → 𝔸) (lam : ℂ) :
    suzukiHigherOrder S₂ 0 lam = 1 := by
  rfl

@[simp]
theorem suzukiHigherOrder_one {𝔸 : Type*} [Monoid 𝔸] (S₂ : ℂ → 𝔸) (lam : ℂ) :
    suzukiHigherOrder S₂ 1 lam = S₂ lam := by
  rfl

theorem suzukiHigherOrder_succ_succ {𝔸 : Type*} [Monoid 𝔸] (S₂ : ℂ → 𝔸) (k : ℕ) (lam : ℂ) :
    suzukiHigherOrder S₂ (k + 2) lam =
      suzukiHigherOrder S₂ (k + 1) ((suzukiWeight (k + 2) : ℂ) * lam) ^ 2 *
        suzukiHigherOrder S₂ (k + 1) ((1 - 4 * (suzukiWeight (k + 2) : ℂ)) * lam) *
        suzukiHigherOrder S₂ (k + 1) ((suzukiWeight (k + 2) : ℂ) * lam) ^ 2 := by
  rfl

/-! ### Recursive Second-Order Suzuki Decompositions (Section 2.1) -/

/-- Step type at each recursive application of the two-term Suzuki formula (`main.tex:140-148`):
* `shallow`: outer (`A`) term (`exp (term/2) * exp rest * exp (term/2)`).
* `wide`: middle (`B`) term (`exp (rest/2) * exp term * exp (rest/2)`). -/
inductive StepKind where
  | shallow
  | wide
  deriving DecidableEq, Repr

/-- Fintype equivalence for `StepKind` (cardinality 2). -/
def stepKindEquivBool : StepKind ≃ Bool where
  toFun
    | .shallow => false
    | .wide => true
  invFun
    | false => .shallow
    | true => .wide
  left_inv
    | .shallow => rfl
    | .wide => rfl
  right_inv
    | false => rfl
    | true => rfl

/-- Recursive second-order Suzuki decomposition tree over term indices `α` (`main.tex:112-153`).
Allows both symmetric decompositions (`left = right` at every `wide` node) and asymmetric
decompositions (`main.tex:133`). -/
inductive SuzukiTree (α : Type*) where
  | leaf (a : α) : SuzukiTree α
  | shallow (a : α) (middle : SuzukiTree α) : SuzukiTree α
  | wide (left : SuzukiTree α) (a : α) (right : SuzukiTree α) : SuzukiTree α
  deriving DecidableEq, Repr

namespace SuzukiTree

/-- A decomposition tree is symmetric if the left and right outer subtrees coincide at every
`wide` step (`main.tex:133`). -/
def IsSymmetric {α : Type*} : SuzukiTree α → Prop
  | leaf _ => True
  | shallow _ m => m.IsSymmetric
  | wide l _ r => l = r ∧ l.IsSymmetric

@[simp]
theorem isSymmetric_leaf {α : Type*} (a : α) : (leaf a).IsSymmetric := by
  trivial

@[simp]
theorem isSymmetric_shallow_iff {α : Type*} (a : α) (m : SuzukiTree α) :
    (shallow a m).IsSymmetric ↔ m.IsSymmetric := by
  rfl

theorem isSymmetric_wide_iff {α : Type*} (l : SuzukiTree α) (a : α) (r : SuzukiTree α) :
    (wide l a r).IsSymmetric ↔ l = r ∧ l.IsSymmetric := by
  rfl

/-- Validity of a recursive Suzuki decomposition tree with respect to a finite set `s` of
Hamiltonian term indices (`main.tex:114-148`): every step extracts an element `a ∈ s` and
decomposes the remaining terms `s.erase a`. -/
def ValidFor {α : Type*} [DecidableEq α] : Finset α → SuzukiTree α → Prop
  | s, leaf a => s = {a}
  | s, shallow a m => a ∈ s ∧ m.ValidFor (s.erase a)
  | s, wide l a r => a ∈ s ∧ l.ValidFor (s.erase a) ∧ r.ValidFor (s.erase a)

@[simp]
theorem validFor_leaf_iff {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (leaf a).ValidFor s ↔ s = {a} := by
  rfl

theorem validFor_shallow_iff {α : Type*} [DecidableEq α] (s : Finset α) (a : α)
    (m : SuzukiTree α) :
    (shallow a m).ValidFor s ↔ a ∈ s ∧ m.ValidFor (s.erase a) := by
  rfl

theorem validFor_wide_iff {α : Type*} [DecidableEq α] (s : Finset α)
    (l : SuzukiTree α) (a : α) (r : SuzukiTree α) :
    (wide l a r).ValidFor s ↔ a ∈ s ∧ l.ValidFor (s.erase a) ∧ r.ValidFor (s.erase a) := by
  rfl

/-- Number of exponential factors (unitary gates) in the decomposition sequence
(`main.tex:135-138`, `255`). -/
def seqLength {α : Type*} : SuzukiTree α → ℕ
  | leaf _ => 1
  | shallow _ m => m.seqLength + 2
  | wide l _ r => l.seqLength + r.seqLength + 1

@[simp]
theorem seqLength_leaf {α : Type*} (a : α) : (leaf a).seqLength = 1 := by
  rfl

@[simp]
theorem seqLength_shallow {α : Type*} (a : α) (m : SuzukiTree α) :
    (shallow a m).seqLength = m.seqLength + 2 := by
  rfl

@[simp]
theorem seqLength_wide {α : Type*} (l : SuzukiTree α) (a : α) (r : SuzukiTree α) :
    (wide l a r).seqLength = l.seqLength + r.seqLength + 1 := by
  rfl

/-- Flattened sequence of `(term, rational weight)` factors at overall scale `c`
(`main.tex:77`, `124-127`). -/
def toSequence {α : Type*} : SuzukiTree α → ℚ → List (α × ℚ)
  | leaf a, c => [(a, c)]
  | shallow a m, c => (a, c / 2) :: (m.toSequence c ++ [(a, c / 2)])
  | wide l a r, c => l.toSequence (c / 2) ++ [(a, c)] ++ r.toSequence (c / 2)

@[simp]
theorem toSequence_leaf {α : Type*} (a : α) (c : ℚ) :
    (leaf a).toSequence c = [(a, c)] := by
  rfl

@[simp]
theorem toSequence_shallow {α : Type*} (a : α) (m : SuzukiTree α) (c : ℚ) :
    (shallow a m).toSequence c = (a, c / 2) :: (m.toSequence c ++ [(a, c / 2)]) := by
  rfl

@[simp]
theorem toSequence_wide {α : Type*} (l : SuzukiTree α) (a : α) (r : SuzukiTree α) (c : ℚ) :
    (wide l a r).toSequence c = l.toSequence (c / 2) ++ [(a, c)] ++ r.toSequence (c / 2) := by
  rfl

/-- Total rational weight assigned to term `x` in the decomposition tree at scale `c`. -/
def weightSum {α : Type*} [DecidableEq α] (x : α) : SuzukiTree α → ℚ → ℚ
  | leaf a, c => if a = x then c else 0
  | shallow a m, c =>
    (if a = x then c / 2 else 0) + m.weightSum x c + (if a = x then c / 2 else 0)
  | wide l a r, c => l.weightSum x (c / 2) + (if a = x then c else 0) + r.weightSum x (c / 2)

@[simp]
theorem weightSum_leaf {α : Type*} [DecidableEq α] (x a : α) (c : ℚ) :
    (leaf a).weightSum x c = if a = x then c else 0 := by
  rfl

@[simp]
theorem weightSum_shallow {α : Type*} [DecidableEq α] (x a : α) (m : SuzukiTree α) (c : ℚ) :
    (shallow a m).weightSum x c =
      (if a = x then c / 2 else 0) + m.weightSum x c + (if a = x then c / 2 else 0) := by
  rfl

@[simp]
theorem weightSum_wide {α : Type*} [DecidableEq α] (x : α)
    (l : SuzukiTree α) (a : α) (r : SuzukiTree α) (c : ℚ) :
    (wide l a r).weightSum x c =
      l.weightSum x (c / 2) + (if a = x then c else 0) + r.weightSum x (c / 2) := by
  rfl

/-- Product-formula evaluation of a `SuzukiTree` on Hamiltonian terms `H : α → 𝔸` at parameter
`lam : ℂ` (typically `lam = -i δt`). -/
noncomputable def eval {α 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) : SuzukiTree α → ℂ → 𝔸
  | leaf a, lam => exp (lam • H a)
  | shallow a m, lam => exp ((lam / 2) • H a) * m.eval H lam * exp ((lam / 2) • H a)
  | wide l a r, lam => l.eval H (lam / 2) * exp (lam • H a) * r.eval H (lam / 2)

@[simp]
theorem eval_leaf {α 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (a : α) (lam : ℂ) :
    (leaf a).eval H lam = exp (lam • H a) := by
  rfl

@[simp]
theorem eval_shallow {α 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (a : α) (m : SuzukiTree α) (lam : ℂ) :
    (shallow a m).eval H lam = exp ((lam / 2) • H a) * m.eval H lam * exp ((lam / 2) • H a) := by
  rfl

@[simp]
theorem eval_wide {α 𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (H : α → 𝔸) (l : SuzukiTree α) (a : α) (r : SuzukiTree α) (lam : ℂ) :
    (wide l a r).eval H lam = l.eval H (lam / 2) * exp (lam • H a) * r.eval H (lam / 2) := by
  rfl

/-- Construct a symmetric `SuzukiTree` from a non-empty term ordering `a :: rest` and a list of
step types `steps` (`main.tex:151`). Extra step types are ignored; missing step types default to
`shallow`. -/
def ofPattern {α : Type*} : (a : α) → List α → List StepKind → SuzukiTree α
  | a, [], _ => leaf a
  | a, b :: rest, [] => shallow a (ofPattern b rest [])
  | a, b :: rest, .shallow :: ks => shallow a (ofPattern b rest ks)
  | a, b :: rest, .wide :: ks =>
    let sub := ofPattern b rest ks
    wide sub a sub

@[simp]
theorem ofPattern_nil {α : Type*} (a : α) (steps : List StepKind) :
    ofPattern a [] steps = leaf a := by
  rfl

@[simp]
theorem ofPattern_cons_nil {α : Type*} (a b : α) (rest : List α) :
    ofPattern a (b :: rest) [] = shallow a (ofPattern b rest []) := by
  rfl

@[simp]
theorem ofPattern_cons_shallow {α : Type*} (a b : α) (rest : List α) (ks : List StepKind) :
    ofPattern a (b :: rest) (.shallow :: ks) = shallow a (ofPattern b rest ks) := by
  rfl

@[simp]
theorem ofPattern_cons_wide {α : Type*} (a b : α) (rest : List α) (ks : List StepKind) :
    ofPattern a (b :: rest) (.wide :: ks) =
      wide (ofPattern b rest ks) a (ofPattern b rest ks) := by
  rfl

/-- All-shallow (Strang splitting) decomposition tree for `a :: rest`. -/
def allShallow {α : Type*} (a : α) (rest : List α) : SuzukiTree α :=
  ofPattern a rest (List.replicate rest.length .shallow)

theorem allShallow_eq {α : Type*} (a : α) (rest : List α) :
    allShallow a rest = ofPattern a rest (List.replicate rest.length .shallow) := by
  rfl

/-- All-wide (maximal sequence length) decomposition tree for `a :: rest`. -/
def allWide {α : Type*} (a : α) (rest : List α) : SuzukiTree α :=
  ofPattern a rest (List.replicate rest.length .wide)

theorem allWide_eq {α : Type*} (a : α) (rest : List α) :
    allWide a rest = ofPattern a rest (List.replicate rest.length .wide) := by
  rfl

/-- Fractional decomposition pattern with `w` leading wide steps followed by shallow steps
(`main.tex:200-206`). -/
def fractionalPattern {α : Type*} (w : ℕ) (a : α) (rest : List α) : SuzukiTree α :=
  ofPattern a rest (List.replicate w .wide)

theorem fractionalPattern_eq {α : Type*} (w : ℕ) (a : α) (rest : List α) :
    fractionalPattern w a rest = ofPattern a rest (List.replicate w .wide) := by
  rfl

/-- The finite set of terms referenced by a `SuzukiTree`. -/
def termSet {α : Type*} [DecidableEq α] : SuzukiTree α → Finset α
  | leaf a => {a}
  | shallow a m => insert a m.termSet
  | wide l a r => insert a (l.termSet ∪ r.termSet)

@[simp]
theorem termSet_leaf {α : Type*} [DecidableEq α] (a : α) : (leaf a).termSet = {a} := by
  rfl

@[simp]
theorem termSet_shallow {α : Type*} [DecidableEq α] (a : α) (m : SuzukiTree α) :
    (shallow a m).termSet = insert a m.termSet := by
  rfl

@[simp]
theorem termSet_wide {α : Type*} [DecidableEq α] (l : SuzukiTree α) (a : α) (r : SuzukiTree α) :
    (wide l a r).termSet = insert a (l.termSet ∪ r.termSet) := by
  rfl

end SuzukiTree

/-! ### Local Commutator Error Functional (Section 2.2, `eq:step_error`) -/

section LocalBounds

variable {α 𝔸 : Type*} [NormedRing 𝔸]

/-- Two-term nested-commutator local error weight from `eq:step_error` (`main.tex:158-161`):
`‖[A, [A, B]]‖ + 2 * ‖[B, [A, B]]‖`.
The sharp Childs–Su–Tran–Wiebe–Zhu constant carries an overall prefactor `1 / 24`; omitting that
constant prefactor preserves the exact ordering between candidate steps. -/
def localCommutatorBound (A B : 𝔸) : ℝ :=
  ‖comm A (comm A B)‖ + 2 * ‖comm B (comm A B)‖

theorem localCommutatorBound_eq (A B : 𝔸) :
    localCommutatorBound A B = ‖comm A (comm A B)‖ + 2 * ‖comm B (comm A B)‖ := by
  rfl

theorem localCommutatorBound_nonneg (A B : 𝔸) : 0 ≤ localCommutatorBound A B := by
  unfold localCommutatorBound
  positivity

/-- Local error bound for extracting term `a` via a `shallow` step (`A = H a`, `B = ∑_{b ≠ a} H b`)
(`main.tex:162-163`). -/
def shallowLocalBound [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) : ℝ :=
  localCommutatorBound (H a) (∑ b ∈ s.erase a, H b)

theorem shallowLocalBound_eq [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) :
    shallowLocalBound H s a = localCommutatorBound (H a) (∑ b ∈ s.erase a, H b) := by
  rfl

/-- Local error bound for extracting term `a` via a `wide` step (`A = ∑_{b ≠ a} H b`, `B = H a`)
(`main.tex:162-163`). -/
def wideLocalBound [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) : ℝ :=
  localCommutatorBound (∑ b ∈ s.erase a, H b) (H a)

theorem wideLocalBound_eq [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) :
    wideLocalBound H s a = localCommutatorBound (∑ b ∈ s.erase a, H b) (H a) := by
  rfl

/-- Local error bound for extracting term `a` using step kind `kind`. -/
def stepLocalBound [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) : StepKind → ℝ
  | .shallow => shallowLocalBound H s a
  | .wide => wideLocalBound H s a

@[simp]
theorem stepLocalBound_shallow [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) :
    stepLocalBound H s a .shallow = shallowLocalBound H s a := by
  rfl

@[simp]
theorem stepLocalBound_wide [DecidableEq α] (H : α → 𝔸) (s : Finset α) (a : α) :
    stepLocalBound H s a .wide = wideLocalBound H s a := by
  rfl

/-- Recursive sharp commutator error constant `C(H, T)` satisfying
`‖exp (-i δt ∑_{x ∈ s} H x) - T.eval H (-i δt)‖ ≤ δt^3 * C(H, T)` for all `δt ≥ 0`. -/
noncomputable def SuzukiTree.errorConstant [DecidableEq α] (H : α → 𝔸) :
    SuzukiTree α → Finset α → ℝ
  | .leaf _, _ => 0
  | .shallow a m, s =>
    (1 / 24 : ℝ) * shallowLocalBound H s a + m.errorConstant H (s.erase a)
  | .wide l a r, s =>
    (1 / 24 : ℝ) * wideLocalBound H s a +
      (1 / 8 : ℝ) * (l.errorConstant H (s.erase a) + r.errorConstant H (s.erase a))

@[simp]
theorem SuzukiTree.errorConstant_leaf [DecidableEq α] (H : α → 𝔸) (a : α) (s : Finset α) :
    (SuzukiTree.leaf a).errorConstant H s = 0 := by
  rfl

@[simp]
theorem SuzukiTree.errorConstant_shallow [DecidableEq α] (H : α → 𝔸) (a : α)
    (m : SuzukiTree α) (s : Finset α) :
    (SuzukiTree.shallow a m).errorConstant H s =
      (1 / 24 : ℝ) * shallowLocalBound H s a + m.errorConstant H (s.erase a) := by
  rfl

@[simp]
theorem SuzukiTree.errorConstant_wide [DecidableEq α] (H : α → 𝔸)
    (l : SuzukiTree α) (a : α) (r : SuzukiTree α) (s : Finset α) :
    (SuzukiTree.wide l a r).errorConstant H s =
      (1 / 24 : ℝ) * wideLocalBound H s a +
        (1 / 8 : ℝ) * (l.errorConstant H (s.erase a) + r.errorConstant H (s.erase a)) := by
  rfl

theorem SuzukiTree.errorConstant_nonneg [DecidableEq α] (H : α → 𝔸)
    (t : SuzukiTree α) (s : Finset α) : 0 ≤ t.errorConstant H s := by
  induction t generalizing s with
  | leaf a => exact le_rfl
  | shallow a m ih =>
    rw [SuzukiTree.errorConstant_shallow]
    have h1 : 0 ≤ shallowLocalBound H s a := localCommutatorBound_nonneg _ _
    have h2 : 0 ≤ m.errorConstant H (s.erase a) := ih (s.erase a)
    positivity
  | wide l a r ihl ihr =>
    rw [SuzukiTree.errorConstant_wide]
    have h1 : 0 ≤ wideLocalBound H s a := localCommutatorBound_nonneg _ _
    have h2 : 0 ≤ l.errorConstant H (s.erase a) := ihl (s.erase a)
    have h3 : 0 ≤ r.errorConstant H (s.erase a) := ihr (s.erase a)
    positivity

end LocalBounds

end Papers.arxiv_2505_04240
