module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Stratified Algebra",
   arXiv:2505.18863 (v1), https://arxiv.org/abs/2505.18863. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_18863.Proportionality3D

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The 6-Parameter 3-Dimensional Linear Stratified Algebra

This module formalizes Sections 2.4–2.7 and Appendix B of Stanislav Semenov, *Stratified Algebra*
(`arXiv:2505.18863v1`): the 6-parameter family of `3 × 3` matrix-generated operations
governed by `(A, B, C, D, E, F) ∈ K⁶`, its structure tensor and non-associativity verification
for `(16, 8, 5, 3, 7, 11)` (16 failing quadruples), the commutator direction vector, the six
exact symbolic expansion identities for the associator and Layered Permutation Symmetry operator,
and Cases 1–5 demonstrating intra-stratum coherence `(SA1)`, universal `S_m` permutation
symmetry `(SA3)`, and bracketing-sensitive transitions `(SA4)`.

## Main declarations

* `Param3`: structure holding the six scalar parameters `A, B, C, D, E, F : K`.
* `param3Matrix`, `param3Mul`, `param3Tensor`: the parametric `3 × 3` matrix, induced product,
  and structure tensor.
* `param3Example`, `param3Example_not_assoc`, `param3Example_mismatch_card`: the benchmark
  parameter tuple `(16, 8, 5, 3, 7, 11)` and the exact count (`16`) of associativity-failing
  index quadruples from Example 2.4 and Appendix B.
* `param3Mul_commutator`: commutator factorization `(a₂ b₁ - a₁ b₂) (C - D, 2E, 2F)ᵀ`.
* `param3Assoc`, `param3LPS`, and `param3Assoc_zero`/`_one`/`_two`, `param3LPS_zero`/`_one`/`_two`:
  the six exact symbolic expansion identities from Section 2.6.
* `param3_case1`, `param3_case2_witness`, `param3_case3_lps`, `param3_case3_assoc_witness`,
  `param3_case4_perm`, `param3_case5_bracketing_witness`: complete formalization of Cases 1–5
  in Section 2.7.

## Source correspondence

* Section 2.4 (Parametric Model & Example 2.4): `Param3`, `param3Matrix`, `param3Mul`,
  `param3Example`, `param3Example_not_assoc`.
* Appendix B (Associativity Check with Parameters): `param3Tensor`, `param3Mul_eq_tensorMul`,
  `param3Example_mismatch_card`.
* Section 2.5 (Commutator Structure): `param3Mul_commutator`, `param3Mul_comm_of_trivial_dir`,
  `param3Mul_comm_of_prop`.
* Section 2.6 (Symbolic Expansion): `param3Assoc`, `param3LPS`, `param3Assoc_zero`,
  `param3Assoc_one`, `param3Assoc_two`, `param3LPS_zero`, `param3LPS_one`, `param3LPS_two`.
* Section 2.7 (Cases 1–5): `param3_case1`, `param3_case2_witness`, `param3_case3_lps`,
  `param3_case3_assoc_witness`, `param3_case4_perm`, `param3_case5_bracketing_witness`.

## Formalization Notes

None (the 6-parameter algebraic identities and concrete counterexamples hold as stated).
-/

@[expose] public section

namespace Papers.arxiv_2505_18863

/-! ### Section 2.4: Parametric `3 × 3` Matrix Model -/

/-- The six scalar parameters `(A, B, C, D, E, F) ∈ K⁶` defining the 3-dimensional parametric
matrix algebra in Section 2.4. -/
@[ext]
structure Param3 (K : Type*) where
  /-- Coefficient `A` in row 0, column 1. -/
  A : K
  /-- Coefficient `B` in row 0, column 2. -/
  B : K
  /-- Coefficient `C` in row 0, column 1. -/
  C : K
  /-- Coefficient `D` in row 0, column 2. -/
  D : K
  /-- Coefficient `E` in row 1. -/
  E : K
  /-- Coefficient `F` in row 2. -/
  F : K

/-- The parametric `3 × 3` matrix `M_a` from Section 2.4. -/
def param3Matrix {K : Type*} [CommRing K] (p : Param3 K) (a : Fin 3 → K) :
    Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![a 0, p.A * a 1 + p.C * a 2, p.B * a 2 + p.D * a 1],
              ![a 1, a 0 + p.E * a 2, -p.E * a 1],
              ![a 2, p.F * a 2, a 0 - p.F * a 1]]

/-- The bilinear product `a * b = M_a · b` induced by `param3Matrix p`. -/
def param3Mul {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) : Fin 3 → K :=
  (param3Matrix p a).mulVec b

@[simp]
theorem param3Mul_zero {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    param3Mul p a b 0 =
      a 0 * b 0 + p.A * a 1 * b 1 + p.B * a 2 * b 2 + p.C * a 2 * b 1 + p.D * a 1 * b 2 := by
  simp [param3Mul, param3Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

@[simp]
theorem param3Mul_one {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    param3Mul p a b 1 = a 1 * b 0 + a 0 * b 1 + p.E * a 2 * b 1 - p.E * a 1 * b 2 := by
  simp [param3Mul, param3Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

@[simp]
theorem param3Mul_two {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    param3Mul p a b 2 = a 2 * b 0 + a 0 * b 2 + p.F * a 2 * b 1 - p.F * a 1 * b 2 := by
  simp [param3Mul, param3Matrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]
  ring

/-- Specializing `(A, B, C, D, E, F) = (1, 1, 1, 1, 1, -1)` recovers `simpleMul`. -/
def param3Simple (K : Type*) [CommRing K] : Param3 K :=
  ⟨1, 1, 1, 1, 1, -1⟩

theorem param3Mul_param3Simple {K : Type*} [CommRing K] (a b : Fin 3 → K) :
    param3Mul (param3Simple K) a b = simpleMul a b := by
  ext k
  fin_cases k <;> simp [param3Simple] <;> ring

/-- The structure tensor `α_{ijk}` of `param3Mul p` (Appendix B). -/
def param3Tensor {K : Type*} [CommRing K] (p : Param3 K) : Fin 3 → Fin 3 → Fin 3 → K :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![0, 1, 0], ![p.A, 0, 0], ![p.D, -p.E, -p.F]],
    ![![0, 0, 1], ![p.C, p.E, p.F], ![p.B, 0, 0]]]

theorem param3Tensor_def {K : Type*} [CommRing K] (p : Param3 K) :
    param3Tensor p =
      ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
        ![![0, 1, 0], ![p.A, 0, 0], ![p.D, -p.E, -p.F]],
        ![![0, 0, 1], ![p.C, p.E, p.F], ![p.B, 0, 0]]] :=
  rfl

/-- `param3Mul p` agrees with `tensorMul (param3Tensor p)`. -/
theorem param3Mul_eq_tensorMul {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    param3Mul p a b = tensorMul (param3Tensor p) a b := by
  ext k
  fin_cases k <;>
    simp [param3Tensor, tensorMul_apply, Fin.sum_univ_three] <;>
    ring

/-! ### Example 2.4 & Appendix B: Non-Associativity for `(16, 8, 5, 3, 7, 11)` -/

/-- The benchmark parameter tuple `(A, B, C, D, E, F) = (16, 8, 5, 3, 7, 11)` from Example 2.4
and Appendix B. -/
def param3Example (K : Type*) [CommRing K] : Param3 K :=
  ⟨16, 8, 5, 3, 7, 11⟩

/-- Over `ℤ` (and hence any characteristic-0 ring), `param3Tensor (param3Example ℤ)` violates
`TensorAssocCond` at `(1, 1, 2, 0)` with contraction values `0 ≠ -145`. -/
theorem param3Example_not_assoc :
    ¬ TensorAssocCond (param3Tensor (param3Example ℤ)) := by
  intro h
  have h1120 := h 1 1 2 0
  simp [param3Example, param3Tensor, Fin.sum_univ_three] at h1120

/-- Appendix B: Over `ℤ`, exactly `16` index quadruples `(i, j, k, l) ∈ (Fin 3)⁴` fail the
structure-tensor associativity identity for `(16, 8, 5, 3, 7, 11)`. -/
theorem param3Example_mismatch_card :
    (Finset.univ.filter fun q : Fin 3 × Fin 3 × Fin 3 × Fin 3 ↦
      ∑ r : Fin 3, param3Tensor (param3Example ℤ) q.1 q.2.1 r *
          param3Tensor (param3Example ℤ) r q.2.2.1 q.2.2.2 ≠
        ∑ s : Fin 3, param3Tensor (param3Example ℤ) q.2.1 q.2.2.1 s *
          param3Tensor (param3Example ℤ) q.1 s q.2.2.2).card = 16 := by
  decide

/-! ### Section 2.5: Commutator Structure and Proportionality Stratification -/

/-- Exact commutator formula from Section 2.5:
`a * b - b * a = (a₂ b₁ - a₁ b₂) (C - D, 2E, 2F)ᵀ`. -/
theorem param3Mul_commutator {K : Type*} [CommRing K] (p : Param3 K) (a b : Fin 3 → K) :
    param3Mul p a b - param3Mul p b a =
      (a 2 * b 1 - a 1 * b 2) • ![p.C - p.D, 2 * p.E, 2 * p.F] := by
  ext k
  fin_cases k <;> simp <;> ring

/-- Case 1 of Section 2.5: when `C = D`, `2E = 0`, and `2F = 0`, `param3Mul p` is globally
commutative. -/
theorem param3Mul_comm_of_trivial_dir {K : Type*} [CommRing K] {p : Param3 K}
    (hCD : p.C = p.D) (hE : 2 * p.E = 0) (hF : 2 * p.F = 0) (a b : Fin 3 → K) :
    param3Mul p a b = param3Mul p b a := by
  rw [← sub_eq_zero, param3Mul_commutator]
  have hv : (![p.C - p.D, 2 * p.E, 2 * p.F] : Fin 3 → K) = 0 := by
    ext k
    fin_cases k <;> simp [sub_eq_zero.mpr hCD, hE, hF]
  rw [hv, smul_zero]

/-- Case 2 of Section 2.5: `param3Mul p` is commutative on every proportionality stratum
`propStratum3 α`. -/
theorem param3Mul_comm_of_prop {K : Type*} [CommRing K] (p : Param3 K) {α : OnePoint K}
    {a b : Fin 3 → K} (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) :
    param3Mul p a b = param3Mul p b a := by
  have hdet : a 2 * b 1 - a 1 * b 2 = 0 := by
    linear_combination -propStratum3_det_eq_zero ha hb
  rw [← sub_eq_zero, param3Mul_commutator, hdet, zero_smul]

/-! ### Section 2.6: Exact Symbolic Expansions for Associator and LPS -/

/-- The associator `\mathrm{Assoc}(a, b, c) := (a * b) * c - a * (b * c)` for `param3Mul p`. -/
def param3Assoc {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) : Fin 3 → K :=
  param3Mul p (param3Mul p a b) c - param3Mul p a (param3Mul p b c)

/-- The Layered Permutation Symmetry operator `\mathrm{LPS}(a, b, c) := (a * b) * c - (a * c) * b`
for `param3Mul p`. -/
def param3LPS {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) : Fin 3 → K :=
  lps (param3Mul p) a b c

/-- First component of `param3Assoc p a b c` (Section 2.6). -/
theorem param3Assoc_zero {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3Assoc p a b c 0 =
      p.A * p.E * ((a 2 * b 1 - a 1 * b 2) * c 1 + a 1 * (b 1 * c 2 - b 2 * c 1)) +
      p.B * p.F * ((a 2 * b 1 - a 1 * b 2) * c 2 + a 2 * (b 1 * c 2 - b 2 * c 1)) +
      p.C * (p.F * (a 2 * b 1 - a 1 * b 2) * c 1 + p.E * a 2 * (b 1 * c 2 - b 2 * c 1)) +
      p.D * (p.E * (a 2 * b 1 - a 1 * b 2) * c 2 + p.F * a 1 * (b 1 * c 2 - b 2 * c 1)) := by
  simp [param3Assoc]
  ring

/-- Second component of `param3Assoc p a b c` (Section 2.6). -/
theorem param3Assoc_one {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3Assoc p a b c 1 =
      p.B * (a 2 * c 1 - a 1 * c 2) * b 2 +
      p.C * (a 2 * b 1 - a 1 * b 2) * c 1 +
      p.D * (b 2 * c 1 - b 1 * c 2) * a 1 +
      p.E ^ 2 * (a 1 * c 2 - a 2 * c 1) * b 2 +
      p.E * p.F * (a 2 * c 1 - a 1 * c 2) * b 1 := by
  simp [param3Assoc]
  ring

/-- Third component of `param3Assoc p a b c` (Section 2.6). -/
theorem param3Assoc_two {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3Assoc p a b c 2 =
      p.A * (a 1 * c 2 - a 2 * c 1) * b 1 +
      p.C * (b 1 * c 2 - b 2 * c 1) * a 2 +
      p.D * (a 1 * b 2 - a 2 * b 1) * c 2 +
      p.F ^ 2 * (a 2 * c 1 - a 1 * c 2) * b 1 +
      p.E * p.F * (a 1 * c 2 - a 2 * c 1) * b 2 := by
  simp [param3Assoc]
  ring

/-- First component of `param3LPS p a b c` (Section 2.6). -/
theorem param3LPS_zero {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3LPS p a b c 0 =
      (b 1 * c 2 - b 2 * c 1) *
        ((p.D - p.C) * a 0 + (p.A * p.E + p.C * p.F) * a 1 + (p.B * p.F + p.D * p.E) * a 2) := by
  simp [param3LPS, lps_def]
  ring

/-- Second component of `param3LPS p a b c` (Section 2.6). -/
theorem param3LPS_one {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3LPS p a b c 1 =
      (b 2 * c 1 - b 1 * c 2) *
        (2 * p.E * a 0 + (p.D - p.E * p.F) * a 1 + (p.B + p.E ^ 2) * a 2) := by
  simp [param3LPS, lps_def]
  ring

/-- Third component of `param3LPS p a b c` (Section 2.6). -/
theorem param3LPS_two {K : Type*} [CommRing K] (p : Param3 K) (a b c : Fin 3 → K) :
    param3LPS p a b c 2 =
      (b 1 * c 2 - b 2 * c 1) *
        (-2 * p.F * a 0 + (p.A + p.F ^ 2) * a 1 + (p.C - p.E * p.F) * a 2) := by
  simp [param3LPS, lps_def]
  ring

/-! ### Section 2.7: Behavior Across Proportionality Classes (Cases 1–5) -/

/-- Every proportionality stratum `propStratum3 α` is closed under `param3Mul p`. -/
theorem param3Mul_mem_propStratum3 {K : Type*} [CommRing K] (p : Param3 K) {α : OnePoint K}
    {a b : Fin 3 → K} (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) :
    param3Mul p a b ∈ propStratum3 α := by
  cases α with
  | infty =>
      rw [mem_propStratum3_infty] at ha hb ⊢
      simp [ha, hb]
  | coe c =>
      rw [mem_propStratum3_coe] at ha hb ⊢
      simp only [param3Mul_one, param3Mul_two, ha, hb]
      ring

/-- **Case 1 (Section 2.7)**: When `a, b, c` lie in the same proportionality stratum
`propStratum3 α`, the stratum is closed and both `Assoc(a, b, c)` and `LPS(a, b, c)` vanish
identically. -/
theorem param3_case1 {K : Type*} [CommRing K] (p : Param3 K) {α : OnePoint K}
    {a b c : Fin 3 → K}
    (ha : a ∈ propStratum3 α) (hb : b ∈ propStratum3 α) (hc : c ∈ propStratum3 α) :
    param3Mul p a b ∈ propStratum3 α ∧
    param3Assoc p a b c = 0 ∧
    param3LPS p a b c = 0 := by
  have hab := propStratum3_det_eq_zero ha hb
  have hbc := propStratum3_det_eq_zero hb hc
  have hac := propStratum3_det_eq_zero ha hc
  have hab' : a 2 * b 1 - a 1 * b 2 = 0 := by linear_combination -hab
  have hbc' : b 2 * c 1 - b 1 * c 2 = 0 := by linear_combination -hbc
  have hac' : a 2 * c 1 - a 1 * c 2 = 0 := by linear_combination -hac
  refine ⟨param3Mul_mem_propStratum3 p ha hb, ?_, ?_⟩
  · ext k
    fin_cases k
    · simp [param3Assoc_zero, hab', hbc]
    · simp [param3Assoc_one, hab', hac, hac', hbc']
    · simp [param3Assoc_two, hab, hac, hac', hbc]
  · ext k
    fin_cases k
    · simp [param3LPS_zero, hbc]
    · simp [param3LPS_one, hbc']
    · simp [param3LPS_two, hbc]

/-- **Case 2 (Section 2.7)**: Vectors from three pairwise distinct off-axis strata have nonzero
pairwise `2 × 2` determinants, and for `param3Example ℚ` exhibit nonzero pairwise commutators,
nonzero `Assoc` and `LPS`, and outputs landing outside all three input strata. -/
theorem param3_case2_witness :
    let p := param3Example ℚ
    let a : Fin 3 → ℚ := ![1, 1, 0]
    let b : Fin 3 → ℚ := ![1, 0, 1]
    let c : Fin 3 → ℚ := ![1, 1, 1]
    a ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧
    b ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    c ∈ propStratum3 ((1 : ℚ) : OnePoint ℚ) ∧
    param3Mul p a b ≠ param3Mul p b a ∧
    param3Mul p b c ≠ param3Mul p c b ∧
    param3Mul p a c ≠ param3Mul p c a ∧
    param3Assoc p a b c ≠ 0 ∧
    param3LPS p a b c ≠ 0 ∧
    param3Mul p (param3Mul p a b) c ∉
      propStratum3 (OnePoint.infty : OnePoint ℚ) ∪ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∪
        propStratum3 ((1 : ℚ) : OnePoint ℚ) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun h 1; simp [param3Example] at this; norm_num at this
  · intro h; have := congr_fun h 1; simp [param3Example] at this; norm_num at this
  · intro h; have := congr_fun h 1; simp [param3Example] at this; norm_num at this
  · intro h; have := congr_fun h 1; simp [param3Assoc, param3Example] at this; norm_num at this
  · intro h
    have := congr_fun h 1
    simp [param3LPS, lps_def, param3Example] at this
    norm_num at this
  · simp only [Set.mem_union, mem_propStratum3_infty, mem_propStratum3_coe, not_or,
      param3Mul_one, param3Mul_two, param3Example, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- **Case 3 (Section 2.7, part 1)**: Whenever `b, c ∈ propStratum3 β`, we have `b * c ∈ V_β` and
`LPS(a, b, c) = 0` unconditionally for every `a : Fin 3 → K`. -/
theorem param3_case3_lps {K : Type*} [CommRing K] (p : Param3 K) {β : OnePoint K}
    (a : Fin 3 → K) {b c : Fin 3 → K} (hb : b ∈ propStratum3 β) (hc : c ∈ propStratum3 β) :
    param3Mul p b c ∈ propStratum3 β ∧ param3LPS p a b c = 0 := by
  have hbc := propStratum3_det_eq_zero hb hc
  have hbc' : b 2 * c 1 - b 1 * c 2 = 0 := by linear_combination -hbc
  refine ⟨param3Mul_mem_propStratum3 p hb hc, ?_⟩
  ext k
  fin_cases k
  · simp [param3LPS_zero, hbc]
  · simp [param3LPS_one, hbc']
  · simp [param3LPS_two, hbc]

/-- **Case 3 (Section 2.7, part 2)**: Concrete realization on `param3Example ℚ` with
`a ∈ V_∞` and `b, c ∈ V_0` showing `Assoc(a, b, c) ≠ 0` and distinct new strata. -/
theorem param3_case3_assoc_witness :
    let p := param3Example ℚ
    let a : Fin 3 → ℚ := ![0, 1, 0]
    let b : Fin 3 → ℚ := ![0, 0, 1]
    let c : Fin 3 → ℚ := ![1, 0, 1]
    a ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧
    b ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    c ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    param3Assoc p a b c ≠ 0 ∧
    param3Mul p (param3Mul p a b) c ∉
      propStratum3 (OnePoint.infty : OnePoint ℚ) ∪ propStratum3 ((0 : ℚ) : OnePoint ℚ) := by
  refine ⟨by simp, by simp, by simp, ?_, ?_⟩
  · intro h; have := congr_fun h 1; simp [param3Assoc, param3Example] at this; norm_num at this
  · simp only [Set.mem_union, mem_propStratum3_infty, mem_propStratum3_coe, not_or,
      param3Mul_one, param3Mul_two, param3Example, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

/-- **Case 4 (Section 2.7)**: Universal `S_m` permutation invariance of left-associated products
`b * a₁ * ⋯ * aₘ` for any `b : Fin 3 → K` and `a : Fin m → Fin 3 → K` lying in a common
proportionality stratum `propStratum3 α`. -/
theorem param3_case4_perm {K : Type*} [CommRing K] (p : Param3 K) {α : OnePoint K}
    (b : Fin 3 → K) {m : ℕ} (a : Fin m → Fin 3 → K)
    (ha : ∀ i : Fin m, a i ∈ propStratum3 α) (σ : Equiv.Perm (Fin m)) :
    leftAssoc (param3Mul p) b (List.ofFn a) = leftAssoc (param3Mul p) b (List.ofFn (a ∘ σ)) := by
  have hlist : ∀ {as bs : List (Fin 3 → K)}, as.Perm bs →
      (∀ x ∈ as, x ∈ propStratum3 α) →
      leftAssoc (param3Mul p) b as = leftAssoc (param3Mul p) b bs := by
    intro as bs hperm
    induction hperm generalizing b with
    | nil => intro _; rfl
    | cons x _ ih =>
        intro has
        exact ih (param3Mul p b x) (fun y hy ↦ has y (List.mem_cons_of_mem x hy))
    | swap x y l =>
        intro has
        have hy : y ∈ propStratum3 α := has y (List.mem_cons_self ..)
        have hx : x ∈ propStratum3 α := has x (List.mem_cons_of_mem y (List.mem_cons_self ..))
        simp only [leftAssoc_cons]
        have hxy : param3Mul p (param3Mul p b y) x = param3Mul p (param3Mul p b x) y :=
          (lps_eq_zero_iff (param3Mul p) b y x).mp (param3_case3_lps p b hy hx).2
        rw [hxy]
    | trans h₁ _ ih₁ ih₂ =>
        intro has
        exact (ih₁ b has).trans (ih₂ b fun y hy ↦ has y (h₁.mem_iff.mpr hy))
  have hperm : (List.ofFn a).Perm (List.ofFn (a ∘ σ)) := by
    simpa [Function.comp_def] using (Equiv.Perm.ofFn_comp_perm σ a).symm
  exact hlist hperm (by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
    exact ha i)

/-- **Case 5 (Section 2.7)**: Bracketing-sensitive transition across multiple strata: for
`a ∈ V_∞` and `b, c, d ∈ V_0` under `param3Example ℚ`, `(a * b) * (c * d) ≠ ((a * b) * c) * d`,
and the two parenthesizations land in distinct strata outside `V_∞ ∪ V_0`. -/
theorem param3_case5_bracketing_witness :
    let p := param3Example ℚ
    let a : Fin 3 → ℚ := ![0, 1, 0]
    let b : Fin 3 → ℚ := ![0, 0, 1]
    let c : Fin 3 → ℚ := ![1, 0, 1]
    let d : Fin 3 → ℚ := ![2, 0, 1]
    a ∈ propStratum3 (OnePoint.infty : OnePoint ℚ) ∧
    b ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    c ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    d ∈ propStratum3 ((0 : ℚ) : OnePoint ℚ) ∧
    param3Mul p (param3Mul p a b) (param3Mul p c d) ≠
      param3Mul p (param3Mul p (param3Mul p a b) c) d ∧
    param3Mul p (param3Mul p a b) (param3Mul p c d) ∉
      propStratum3 (OnePoint.infty : OnePoint ℚ) ∪ propStratum3 ((0 : ℚ) : OnePoint ℚ) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, ?_⟩
  · intro h; have := congr_fun h 1; simp [param3Example] at this; norm_num at this
  · simp only [Set.mem_union, mem_propStratum3_infty, mem_propStratum3_coe, not_or,
      param3Mul_one, param3Mul_two, param3Example, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

end Papers.arxiv_2505_18863
