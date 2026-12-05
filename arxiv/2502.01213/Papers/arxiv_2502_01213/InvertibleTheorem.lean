module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Fadaee, Hoger Ghahramani, Ayyoub
   Majidi, "Characterization of Lie centralizable mappings on B(X)", arXiv:2502.01213,
   https://arxiv.org/abs/2502.01213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01213.ImageTheorem
public import Papers.arxiv_2502_01213.CommutingBresar
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-!
# Characterization at Scalar Multiples of the Identity, Unified Theorem, and Witnesses

This module completes the formalization of Behrooz Fadaee, Hoger Ghahramani, and Ayyoub Majidi,
*Characterization of Lie centralizable mappings on $\mathcal{B}(\mathcal{X})$* (`arXiv:2502.01213`),
under standard Lean axioms.

Combining the zero-product characterization from `ImageTheorem` with the nonzero central scalar
characterization from `CommutingBresar`, we establish the full characterization of additive maps
Lie centralizable at any scalar multiple `ξ • 1` (`ξ : ℂ`), unify it with the non-dense-range
theorem into the single overarching dichotomy of the paper, and exhibit concrete intended-domain
witnesses on both the infinite-dimensional complex Banach space `lp (fun _ : ℕ ↦ ℂ) 2` and the
finite-dimensional operator algebra `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`.

## Main declarations

* `Papers.arxiv_2502_01213.isLieCentralizableAt_smul_one_iff`: characterization of additive
  mappings on `X →L[ℂ] X` (`X` a complex Banach space) Lie centralizable at `ξ • 1` for arbitrary
  `ξ : ℂ`.
* `Papers.arxiv_2502_01213.isLieCentralizableAt_iff_of_closure_range_ne_univ_or_eq_smul_one`:
  unified characterization whenever `W` either fails to have dense range or is a scalar multiple of
  the identity operator `1`.
* `Papers.arxiv_2502_01213.l2RightShift`, `Papers.arxiv_2502_01213.l2LeftShift`,
  `Papers.arxiv_2502_01213.l2LeftShift_mul_l2RightShift`: unilateral right and left shifts on
  `lp (fun _ : ℕ ↦ ℂ) 2` and the one-sided inverse identity `L * R = 1`.
* `Papers.arxiv_2502_01213.isNontrivialIdempotent_l2RightShift_mul_left`: witness that `R * L`
  is a non-trivial idempotent on `lp (fun _ : ℕ ↦ ℂ) 2`.
* `Papers.arxiv_2502_01213.closure_range_two_smul_one_l2`,
  `Papers.arxiv_2502_01213.l2LeftShift_mul_two_smul_right_and_lie_ne_zero`,
  `Papers.arxiv_2502_01213.isLieCentralizableAt_two_smul_one_three_smul_l2`: infinite-dimensional
  witnesses showing `(2 : ℂ) • 1` has dense range (outside the non-dense-range hypothesis), admits
  non-commuting factorizations `L * ((2 : ℂ) • R) = (2 : ℂ) • 1` with `⁅L, (2 : ℂ) • R⁆ ≠ 0`,
  and supports non-zero scalar centralizable maps.
* `Papers.arxiv_2502_01213.conjOffDiagAdd`,
  `Papers.arxiv_2502_01213.isLieCentralizableAt_three_smul_one_conjOffDiagAdd`,
  `Papers.arxiv_2502_01213.not_smul_conjOffDiagAdd`,
  `Papers.arxiv_2502_01213.conjOffDiagAdd_one`,
  `Papers.arxiv_2502_01213.not_mem_span_one_conjOffDiagAdd`,
  `Papers.arxiv_2502_01213.not_complex_linear_conjOffDiagAdd`,
  `Papers.arxiv_2502_01213.not_isLieCentralizer_conjOffDiagAdd`: explicit additive,
  non-`ℂ`-linear operator map on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` that is Lie centralizable at
  `(3 : ℂ) • 1` with genuine nonzero `c = 2`, nonzero `μ`, and is not a global Lie centralizer.

## Source correspondence

* Abstract (`main.tex`, line 72):
  `isLieCentralizableAt_iff_of_closure_range_ne_univ_or_eq_smul_one`.
* Theorem `\label{invertible}` (`main.tex`, lines 101–107 and Section 3, lines 495–505):
  `isLieCentralizableAt_smul_one_iff`.
* Intended-domain witnesses for Theorem `\label{image}`, Corollary `\label{idempotent}`, and
  Theorem `\label{invertible}`: `l2RightShift`, `l2LeftShift`,
  `isNontrivialIdempotent_l2RightShift_mul_left`, `closure_range_two_smul_one_l2`,
  `l2LeftShift_mul_two_smul_right_and_lie_ne_zero`,
  `isLieCentralizableAt_two_smul_one_three_smul_l2`, `conjOffDiagAdd`, and its separation
  lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_01213

/-! ### Full scalar-identity theorem and unified dichotomy -/

section MainTheorems

/-- Characterization of additive Lie centralizable mappings at any scalar multiple `ξ • 1` of the
identity operator on `X →L[ℂ] X` (`X` a complex Banach space): `φ` satisfies condition `(L_{ξ I})`
if and only if `φ A = c • A + μ A` for a scalar `c : ℂ` and an additive map `μ` valued in
`ℂ • 1` satisfying `μ ⁅A, B⁆ = 0` whenever `A * B = ξ • 1`. -/
theorem isLieCentralizableAt_smul_one_iff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (ξ : ℂ) (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt (ξ • (1 : X →L[ℂ] X)) φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = ξ • (1 : X →L[ℂ] X) → μ ⁅A, B⁆ = 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simpa only [zero_smul] using isLieCentralizableAt_zero_iff φ
  · exact isLieCentralizableAt_smul_one_iff_of_ne_zero hξ φ

/-- Unified characterization of additive Lie centralizable mappings at a bounded linear operator
`W : X →L[ℂ] X` on a complex Banach space `X` whenever `W` either has non-dense range or is a
scalar multiple of the identity operator `1`. -/
theorem isLieCentralizableAt_iff_of_closure_range_ne_univ_or_eq_smul_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {W : X →L[ℂ] X}
    (hW : closure (Set.range W) ≠ Set.univ ∨ ∃ ξ : ℂ, W = ξ • (1 : X →L[ℂ] X))
    (φ : (X →L[ℂ] X) →+ (X →L[ℂ] X)) :
    IsLieCentralizableAt W φ ↔
      ∃ (c : ℂ) (μ : (X →L[ℂ] X) →+ Submodule.span ℂ {(1 : X →L[ℂ] X)}),
        (∀ A : X →L[ℂ] X, φ A = c • A + (μ A : X →L[ℂ] X)) ∧
          ∀ A B : X →L[ℂ] X, A * B = W → μ ⁅A, B⁆ = 0 := by
  rcases hW with hW_range | ⟨ξ, rfl⟩
  · exact isLieCentralizableAt_iff_of_closure_range_ne_univ hW_range φ
  · exact isLieCentralizableAt_smul_one_iff ξ φ

end MainTheorems

/-! ### Infinite-dimensional complex Banach-space witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` -/

section L2Witnesses

/-- Unilateral right shift on the complex Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def l2RightShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ match n with | 0 => 0 | n + 1 => x n, by
        have hs : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) := (lp.memℓp x).summable (by norm_num)
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat]
        rw [← summable_nat_add_iff 1]
        simpa using hs⟩
      map_add' := fun x y ↦ by
        refine Subtype.ext (funext fun n ↦ ?_)
        change (match n with | 0 => (0 : ℂ) | n + 1 => (x + y) n) =
          ((match n with | 0 => (0 : ℂ) | n + 1 => x n) +
            (match n with | 0 => (0 : ℂ) | n + 1 => y n))
        cases n with
        | zero => exact (zero_add 0).symm
        | succ k => rfl
      map_smul' := fun c x ↦ by
        refine Subtype.ext (funext fun n ↦ ?_)
        change (match n with | 0 => (0 : ℂ) | n + 1 => (c • x) n) =
          c • (match n with | 0 => (0 : ℂ) | n + 1 => x n)
        cases n with
        | zero => exact (smul_zero c).symm
        | succ k => rfl }
  LinearMap.mkContinuous f 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num) x]
    have hs : Summable fun n : ℕ ↦
        ‖match n with | 0 => (0 : ℂ) | n + 1 => x n‖ ^ (2 : ℝ) := by
      rw [← summable_nat_add_iff 1]
      simpa using (lp.memℓp x).summable (by norm_num)
    have htsum : (∑' n : ℕ, ‖match n with | 0 => (0 : ℂ) | n + 1 => x n‖ ^ (2 : ℝ)) =
        ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
      rw [hs.tsum_eq_zero_add]
      simp
    simpa [f, ENNReal.toReal_ofNat] using htsum.le

/-- Definitional unfolding of `l2RightShift`. -/
theorem l2RightShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2RightShift x n = match n with | 0 => 0 | k + 1 => x k := by
  rfl

/-- Evaluation of `l2RightShift` at coordinate `0`. -/
@[simp, grind =]
theorem l2RightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    l2RightShift x 0 = 0 := by
  rfl

/-- Evaluation of `l2RightShift` at coordinate `n + 1`. -/
@[simp, grind =]
theorem l2RightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2RightShift x (n + 1) = x n := by
  rfl

/-- Unilateral left shift on the complex Hilbert sequence space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
noncomputable def l2LeftShift :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), by
        refine memℓp_gen ?_
        simp only [ENNReal.toReal_ofNat]
        exact ((lp.memℓp x).summable (by norm_num)).comp_injective Nat.succ_injective⟩
      map_add' := fun x y ↦ Subtype.ext (funext fun n ↦ rfl)
      map_smul' := fun c x ↦ Subtype.ext (funext fun n ↦ rfl) }
  LinearMap.mkContinuous f 1 fun x ↦ by
    rw [one_mul]
    refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg x) ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num) x]
    have hs : Summable fun n : ℕ ↦ ‖x n‖ ^ (2 : ℝ) := by
      simpa using (lp.memℓp x).summable (by norm_num)
    have hle : (∑' n : ℕ, ‖x (n + 1)‖ ^ (2 : ℝ)) ≤ ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
      have heq := hs.tsum_eq_zero_add
      have hnonneg : 0 ≤ ‖x 0‖ ^ (2 : ℝ) := by positivity
      linarith [heq]
    simpa [f, ENNReal.toReal_ofNat] using hle

/-- Definitional unfolding of `l2LeftShift`. -/
theorem l2LeftShift_def (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2LeftShift x n = x (n + 1) := by
  rfl

/-- Evaluation of `l2LeftShift` at coordinate `n`. -/
@[simp, grind =]
theorem l2LeftShift_apply (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    l2LeftShift x n = x (n + 1) := by
  rfl

/-- The left shift is a left inverse to the right shift on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem l2LeftShift_mul_l2RightShift :
    l2LeftShift * l2RightShift = 1 := by
  ext x n
  change l2LeftShift (l2RightShift x) n = x n
  simp

/-- The range projection `l2RightShift * l2LeftShift` is a non-trivial idempotent on the
infinite-dimensional complex Banach space `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem isNontrivialIdempotent_l2RightShift_mul_left :
    IsNontrivialIdempotent (l2RightShift * l2LeftShift) := by
  rw [isNontrivialIdempotent_iff]
  refine ⟨?_, ?_, ?_⟩
  · change (l2RightShift * l2LeftShift) * (l2RightShift * l2LeftShift) =
        l2RightShift * l2LeftShift
    calc
      (l2RightShift * l2LeftShift) * (l2RightShift * l2LeftShift) =
          l2RightShift * (l2LeftShift * l2RightShift) * l2LeftShift := by
        simp only [mul_assoc]
      _ = l2RightShift * l2LeftShift := by rw [l2LeftShift_mul_l2RightShift, mul_one]
  · intro h0
    let e1 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
    have h1 := congrArg
      (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e1 1) h0
    change l2RightShift (l2LeftShift e1) 1 = (0 : ℂ) at h1
    simp only [l2RightShift_apply_succ, l2LeftShift_apply] at h1
    have he1 : e1 1 = (1 : ℂ) := by simp [e1]
    rw [he1] at h1
    exact one_ne_zero h1
  · intro h1
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have h0 := congrArg
      (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e0 0) h1
    change l2RightShift (l2LeftShift e0) 0 = e0 0 at h0
    have hlhs : l2RightShift (l2LeftShift e0) 0 = (0 : ℂ) := l2RightShift_apply_zero _
    have hrhs : e0 0 = (1 : ℂ) := by simp [e0]
    rw [hlhs, hrhs] at h0
    exact zero_ne_one h0

/-- The operator `(2 : ℂ) • 1` on `lp (fun _ : ℕ ↦ ℂ) 2` has dense range (in fact, surjective
range), placing it outside the non-dense-range regime while covered by the scalar-identity
theorem. -/
theorem closure_range_two_smul_one_l2 :
    closure (Set.range
      ((2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))) = Set.univ := by
  have hrange : Set.range
      ((2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun y ↦ ⟨(2 : ℂ)⁻¹ • y, ?_⟩
    simp [smul_smul]
  rw [hrange, closure_univ]

/-- On `lp (fun _ : ℕ ↦ ℂ) 2`, the product `l2LeftShift * ((2 : ℂ) • l2RightShift)` equals
`(2 : ℂ) • 1`, yet `⁅l2LeftShift, (2 : ℂ) • l2RightShift⁆ ≠ 0`, showing that the commutator
vanishing condition `μ ⁅A, B⁆ = 0` for `A * B = (2 : ℂ) • 1` is non-vacuous in infinite
dimensions. -/
theorem l2LeftShift_mul_two_smul_right_and_lie_ne_zero :
    l2LeftShift * ((2 : ℂ) • l2RightShift) =
        (2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ⁅l2LeftShift, (2 : ℂ) • l2RightShift⁆ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.mul_smul_comm, l2LeftShift_mul_l2RightShift]
  · intro hlie
    let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
    have h0 := congrArg
      (fun T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 ↦ T e0 0) hlie
    have hlhs : ⁅l2LeftShift, (2 : ℂ) • l2RightShift⁆ e0 0 = (2 : ℂ) := by
      have hcomm : ⁅l2LeftShift, (2 : ℂ) • l2RightShift⁆ =
          (2 : ℂ) • (1 - l2RightShift * l2LeftShift) := by
        rw [Ring.lie_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          l2LeftShift_mul_l2RightShift, smul_sub]
      rw [hcomm]
      change (2 : ℂ) * (e0 0 - l2RightShift (l2LeftShift e0) 0) = (2 : ℂ)
      have he0 : e0 0 = (1 : ℂ) := by simp [e0]
      rw [he0, l2RightShift_apply_zero, sub_zero, mul_one]
    have hrhs : ((0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) e0) 0 = (0 : ℂ) := by
      simp
    rw [hlhs, hrhs] at h0
    norm_num at h0

/-- The scaled identity map `A ↦ (3 : ℂ) • A` on bounded operators on `lp (fun _ : ℕ ↦ ℂ) 2` is
Lie centralizable at `(2 : ℂ) • 1`. -/
theorem isLieCentralizableAt_two_smul_one_three_smul_l2 :
    IsLieCentralizableAt
      ((2 : ℂ) • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      ((3 : ℂ) • AddMonoidHom.id
        (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)) := by
  rw [isLieCentralizableAt_iff_of_closure_range_ne_univ_or_eq_smul_one (Or.inr ⟨2, rfl⟩)]
  refine ⟨3, 0, fun A ↦ ?_, fun _ _ _ ↦ rfl⟩
  simp

end L2Witnesses

/-! ### Non-`ℂ`-linear, nonzero-scalar, nonzero-center witness on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` -/

section NonLinearWitness

/-- Additive, non-`ℂ`-linear operator map on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)` given by
`A ↦ (2 : ℂ) • A + (star (A (0, 1)).1) • 1`. -/
@[expose] noncomputable def conjOffDiagAdd :
    ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) →+ ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) where
  toFun A := (2 : ℂ) • A + (star (A (0, 1)).1) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))
  map_zero' := by simp
  map_add' A B := by
    simp only [add_apply, Prod.fst_add, star_add, smul_add, add_smul]
    abel

/-- Definitional unfolding of `conjOffDiagAdd`. -/
theorem conjOffDiagAdd_def (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    conjOffDiagAdd A = (2 : ℂ) • A + (star (A (0, 1)).1) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
  rfl

/-- Evaluation of `conjOffDiagAdd`. -/
@[simp, grind =]
theorem conjOffDiagAdd_apply (A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :
    conjOffDiagAdd A = (2 : ℂ) • A + (star (A (0, 1)).1) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) :=
  rfl

private lemma clm_mul_eq_one_comm_prod_left {A B : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)}
    (hab : A * B = 1) : B * A = 1 := by
  have hlin : (A.toLinearMap : Module.End ℂ (ℂ × ℂ)) * B.toLinearMap = 1 :=
    LinearMap.ext fun x ↦ DFunLike.congr_fun hab x
  have hlin' : (B.toLinearMap : Module.End ℂ (ℂ × ℂ)) * A.toLinearMap = 1 :=
    mul_eq_one_comm.mp hlin
  exact ContinuousLinearMap.ext fun x ↦ DFunLike.congr_fun hlin' x

/-- The additive map `conjOffDiagAdd` is Lie centralizable at `(3 : ℂ) • 1` on
`(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`. -/
theorem isLieCentralizableAt_three_smul_one_conjOffDiagAdd :
    IsLieCentralizableAt ((3 : ℂ) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))) conjOffDiagAdd := by
  rw [isLieCentralizableAt_smul_one_iff (3 : ℂ) conjOffDiagAdd]
  let μ : ((ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) →+ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} :=
    { toFun := fun A ↦
        ⟨(star (A (0, 1)).1) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)),
          Submodule.mem_span_singleton.mpr ⟨star (A (0, 1)).1, rfl⟩⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun A B ↦ Subtype.ext (by simp [star_add, add_smul]) }
  refine ⟨2, μ, fun A ↦ rfl, fun A B hab ↦ ?_⟩
  have h3inv : ((3 : ℂ)⁻¹ • A) * B = 1 := by
    rw [Algebra.smul_mul_assoc, hab, smul_smul]
    norm_num
  have hcomm : B * ((3 : ℂ)⁻¹ • A) = 1 := clm_mul_eq_one_comm_prod_left h3inv
  have hba : B * A = (3 : ℂ) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
    rw [Algebra.mul_smul_comm] at hcomm
    calc
      B * A = (3 : ℂ) • ((3 : ℂ)⁻¹ • (B * A)) := by
        rw [smul_smul]
        norm_num
      _ = (3 : ℂ) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by rw [hcomm]
  have hlie0 : ⁅A, B⁆ = 0 := by rw [Ring.lie_def, hab, hba, sub_self]
  rw [hlie0, map_zero]

/-- `conjOffDiagAdd` is not a pure scalar multiple `c • ·` on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`, so its
central component `μ` is nonzero. -/
theorem not_smul_conjOffDiagAdd :
    ∀ c : ℂ, ∃ A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ), conjOffDiagAdd A ≠ c • A := by
  intro c
  let A₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  refine ⟨A₀, fun h ↦ ?_⟩
  have hev := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (1, 0)).1) h
  have hA₀_01 : (A₀ (0, 1)).1 = (1 : ℂ) := rfl
  have hA₀_10 : A₀ (1, 0) = (0, 0) := rfl
  simp only [conjOffDiagAdd_apply, add_apply, smul_apply, one_apply_eq_self,
    hA₀_01, star_one, one_smul, hA₀_10, Prod.fst_add, Prod.smul_fst, smul_zero, zero_add] at hev
  norm_num at hev

/-- Evaluation of `conjOffDiagAdd` on the identity operator equals `(2 : ℂ) • 1`. -/
theorem conjOffDiagAdd_one :
    conjOffDiagAdd (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = (2 : ℂ) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
  simp [conjOffDiagAdd_apply]

/-- `conjOffDiagAdd` does not take all values in `ℂ • 1`, showing its linear part `c = 2` is
nonzero. -/
theorem not_mem_span_one_conjOffDiagAdd :
    ∃ A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      conjOffDiagAdd A ∉ Submodule.span ℂ {(1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ))} := by
  let A₁ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  refine ⟨A₁, fun hmem ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨z, hz⟩
  have hev01 := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (0, 1)).2) hz
  have hev10 := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (1, 0)).1) hz
  have hA₁_01 : A₁ (0, 1) = (0, 0) := rfl
  have hA₁_10 : A₁ (1, 0) = (1, 0) := rfl
  simp only [conjOffDiagAdd_apply, add_apply, smul_apply, one_apply_eq_self,
    hA₁_01, hA₁_10, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, star_zero,
    smul_eq_mul] at hev01 hev10
  norm_num at hev01 hev10
  rw [hev01] at hev10
  norm_num at hev10

/-- `conjOffDiagAdd` fails `ℂ`-linearity at `Complex.I`, witnessing that Lie centralizable maps at
scalar multiples of `1` need only be additive and not `ℂ`-linear. -/
theorem not_complex_linear_conjOffDiagAdd :
    ∃ A : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ),
      conjOffDiagAdd (Complex.I • A) ≠ Complex.I • conjOffDiagAdd A := by
  let A₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  refine ⟨A₀, fun h ↦ ?_⟩
  have hev := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (1, 0)).1) h
  have hA₀_01 : (A₀ (0, 1)).1 = (1 : ℂ) := rfl
  have hA₀_10 : A₀ (1, 0) = (0, 0) := rfl
  simp only [conjOffDiagAdd_apply, add_apply, smul_apply, one_apply_eq_self,
    Prod.fst_add, Prod.smul_fst, hA₀_01, smul_eq_mul, mul_one, Complex.star_def, Complex.conj_I,
    hA₀_10, star_one] at hev
  have him := congrArg Complex.im hev
  simp at him
  norm_num at him

/-- `conjOffDiagAdd` is not a global Lie centralizer on `(ℂ × ℂ) →L[ℂ] (ℂ × ℂ)`. -/
theorem not_isLieCentralizer_conjOffDiagAdd : ¬ IsLieCentralizer conjOffDiagAdd := by
  intro h
  let A₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  let B₀ : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
    (ContinuousLinearMap.inr ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hAB := isLieCentralizer_iff.mp h A₀ B₀
  have hlie_eval : (⁅A₀, B₀⁆ (0, 1)).1 = (1 : ℂ) := by
    simp [Ring.lie_def, A₀, B₀]
  have hrhs : ⁅conjOffDiagAdd A₀, B₀⁆ = (2 : ℂ) • ⁅A₀, B₀⁆ := by
    rw [conjOffDiagAdd_apply, Ring.lie_def, add_mul, mul_add, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      Ring.lie_def, smul_sub]
    abel
  have h1 : (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) = 0 := by
    calc
      (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) =
          (star (⁅A₀, B₀⁆ (0, 1)).1) • (1 : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) := by
        rw [hlie_eval, star_one, one_smul]
      _ = conjOffDiagAdd ⁅A₀, B₀⁆ - (2 : ℂ) • ⁅A₀, B₀⁆ := by
        rw [conjOffDiagAdd_apply]
        abel
      _ = ⁅conjOffDiagAdd A₀, B₀⁆ - (2 : ℂ) • ⁅A₀, B₀⁆ := by rw [hAB]
      _ = 0 := by rw [hrhs, sub_self]
  have hev := DFunLike.congr_fun h1 (1, 0)
  simp at hev

end NonLinearWitness

end Papers.arxiv_2502_01213

end
